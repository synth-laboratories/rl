"""Verify archive integrity or rerun a Lean submission against pinned local mathlib."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["--trust=0", "-M3600", "-j2", "-DwarningAsError=true"]


def require(condition: bool, problem: str) -> None:
    if not condition:
        raise ValueError(problem)


def sha(path: Path) -> str:
    require(path.is_file() and not path.is_symlink(), f"Missing or linked file {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_files(folder: Path) -> set[str]:
    manifest = folder / "SHA256SUMS"
    require(not manifest.is_symlink(), "Linked checksum manifest")
    seen: set[str] = set()
    for row in manifest.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  ([a-zA-Z0-9_./-]+)", row)
        if not match:
            raise ValueError("Malformed checksum line")
        expected, name = match.groups()
        file = folder / name
        require(
            file.resolve().is_relative_to(folder)
            and file.resolve() == file
            and not Path(name).is_absolute()
            and name == Path(name).as_posix()
            and name not in seen
            and name != manifest.name,
            f"Unexpected path {name}",
        )
        require(sha(file) == expected, f"Checksum mismatch {name}")
        seen.add(name)
    require(bool(seen), "Empty manifest")
    return seen


def revision(folder: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(folder), "rev-parse", "HEAD"], text=True, timeout=15
    ).strip()


def replay(folder: Path, library: Path, lean: str) -> int:
    record = json.loads((folder / "review/verification.json").read_bytes())
    src = folder / "lean/Solution.lean"
    require(sha(src) == record["source_sha256"], "Proof differs from verification record")
    require(record["command"] == ["lean", *FLAGS, src.name], "Unexpected compiler flags")
    require(record["exit_code"] == 0 and not record["stderr"], "Failed reference run")
    require(revision(library) == record["mathlib"], "Wrong mathlib revision")
    manifest = library / "lake-manifest.json"
    require(sha(manifest) == record["mathlib_manifest_sha256"], "Wrong dependency lock")
    env = dict(os.environ)
    paths = []
    for item in reversed(json.loads(manifest.read_bytes())["packages"]):
        name = item["name"]
        package = library / ".lake/packages" / name
        require(
            revision(package) == item["rev"] == record["package_revisions"][name],
            f"Wrong dependency revision for {name}",
        )
        paths.append(package / ".lake/build/lib/lean")
    paths.append(library / ".lake/build/lib/lean")
    # Lake's cache may omit packages outside the import closure (for example Cli).
    # Lean itself checks that every reachable imported module can be loaded.
    require(paths[-1].is_dir(), "Missing mathlib objects")
    require(not any(p.is_symlink() for p in paths), "Unexpected library link")
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    actual = subprocess.check_output(
        [lean, "--githash"], cwd=src.parent, env=env, text=True, timeout=60
    ).strip()
    require(actual == record["lean"], "Wrong Lean version")
    output = subprocess.run(
        [lean, *FLAGS, src.name],
        cwd=src.parent,
        env=env,
        text=True,
        capture_output=True,
        timeout=1200,
        check=False,
    )
    if output.returncode or output.stderr:
        raise ValueError((output.stderr + output.stdout)[:2400])
    checks = record["checks"]
    require(checks and checks.keys() == record["axioms"].keys(), "Declaration mismatch")
    raw = src.read_text(encoding="utf-8")
    axiom_report: dict[str, list[str]] = {}
    for group in re.split(r"\n(?=')", output.stdout.strip()):
        match = re.fullmatch(r"'([a-zA-Z0-9_.]+)' depends on axioms: \[([^\]]+)\]", group)
        if not match:
            raise ValueError("Unexpected compiler output")
        key, dependencies = match.groups()
        axioms = re.split(r",\s+", dependencies)
        require(key in checks and key not in axiom_report, f"Unexpected declaration {key}")
        require(set(axioms) <= ALLOWED, f"Extra axiom in {key}")
        line = f"\nexample : {checks[key]} := {key}\n#print axioms {key}\n"
        require(line in raw, f"Missing target comparison for {key}")
        axiom_report[key] = axioms
    require(axiom_report == record["axioms"], "Axiom report mismatch")
    return len(axiom_report)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Pinned, built mathlib checkout")
    parser.add_argument("--lean", help="Absolute path to Lean, or lean from PATH by default")
    parser.add_argument("--question", help="Check just this problem ID after archive integrity")
    args = parser.parse_args()
    require(not args.lean or Path(args.lean).is_absolute(), "Use an absolute Lean path")
    names = check_files(ROOT)
    index = json.loads((ROOT / "data/submissions.json").read_bytes())
    require("data/submissions.json" in names and "verify.py" in names, "Incomplete manifest")
    require(len(index) == len({q["id"] for q in index}), "Duplicate submission")
    chosen = [q for q in index if not args.question or q["id"] == args.question]
    require(bool(chosen), "No matching submission")
    checked = 0
    for entry in chosen:
        tag = entry["id"]
        require(re.fullmatch(r"FRL-\d{3}", tag) is not None, "Wrong identifier")
        record = f"questions/{tag}/v{entry['question_revision']}/question.json"
        require(record == entry["question_file"] and record in names, "Missing question")
        require(sha(ROOT / record) == entry["question_sha256"], "Wrong question")
        path = entry["directory"]
        require(path == f"solutions/{entry['id']}/v{entry['version']}", "Invalid directory")
        require(f"{path}/SHA256SUMS" in names, "Missing submission manifest")
        base = ROOT / path
        subset = check_files(base)
        require(
            {f"{path}/{file}" for file in subset} | {f"{path}/SHA256SUMS"}
            == {file for file in names if file.startswith(path + "/")},
            "Unlisted submission files",
        )
        require(json.loads((base / "submission.json").read_bytes()) == entry, "Index mismatch")
        metadata = json.loads((base / "provenance.json").read_bytes())
        require(
            set(metadata["artifact_sha256"]) == subset - {"provenance.json"},
            "Incomplete provenance",
        )
        for file, expected in metadata["artifact_sha256"].items():
            require(sha(base / file) == expected, f"Changed evidence for {tag}")
        receipt = json.loads((base / "review/verification.json").read_bytes())
        require(
            sha(base / "lean/Solution.lean") == receipt["source_sha256"] == entry["source_sha256"],
            "Proof mismatch",
        )
        require(
            entry["theorem"] in receipt["checks"]
            and entry["checked_declarations"] == len(receipt["checks"]),
            "Unexpected declaration record",
        )
        if args.mathlib:
            checked += replay(base, args.mathlib.resolve(), args.lean or "lean")
    print(f"Verified {len(names)} archive files and {len(chosen)} submissions.")
    print(f"Replayed {checked} Lean declarations." if args.mathlib else "Lean replay omitted.")


if __name__ == "__main__":
    main()
