"""Renew the hashes and the index entry of one submission, then the root manifest.

Run from the repository root: python3 -B skills/submit-rl-solution/stamp.py FRL-150 1
It reads solutions/FRL-150/v1/submission.json and never changes a proof or a replay record.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

MANIFEST = "SHA256SUMS"
INDEX = Path("data/submissions.json")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def package(folder: Path) -> None:
    files = sorted(
        p.relative_to(folder).as_posix()
        for p in folder.rglob("*")
        if p.is_file() and p.name != MANIFEST
    )
    path = folder / "provenance.json"
    record = json.loads(path.read_text(encoding="utf-8"))
    record["artifact_sha256"] = {f: sha(folder / f) for f in files if f != path.name}
    text = json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True)
    path.write_text(text + "\n", encoding="utf-8")
    rows = [f"{sha(folder / f)}  {f}\n" for f in files]
    (folder / MANIFEST).write_text("".join(rows), encoding="utf-8")


def index(entry: dict[str, object]) -> None:
    entries = [
        e for e in json.loads(INDEX.read_text(encoding="utf-8")) if e["id"] != entry["id"]
    ]
    entries.append(entry)
    entries.sort(key=lambda e: e["id"])
    rows = [
        "  " + json.dumps(e, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
        for e in entries
    ]
    INDEX.write_text("[\n" + ",\n".join(rows) + "\n]\n", encoding="utf-8")


def root() -> None:
    listed = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard"], text=True, timeout=60
    ).splitlines()
    names = sorted({n for n in listed if n != MANIFEST and Path(n).is_file()})
    Path(MANIFEST).write_text("".join(f"{sha(Path(n))}  {n}\n" for n in names), encoding="utf-8")


def main() -> None:
    if not INDEX.is_file() or not Path("verify.py").is_file():
        raise SystemExit("Run this from the root of a synth-laboratories/rl checkout.")
    if len(sys.argv) == 3:
        folder = Path("solutions") / sys.argv[1] / f"v{sys.argv[2]}"
        package(folder)
        index(json.loads((folder / "submission.json").read_text(encoding="utf-8")))
    elif len(sys.argv) != 1:
        raise SystemExit("Usage: stamp.py [FRL-NNN VERSION]")
    root()


if __name__ == "__main__":
    main()
