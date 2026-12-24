# Literature and Novelty Audit · FRL-145

- **Audit date:** 2026-12-24
- **Question:** FRL-145 v1 (*"Does good coverage make clipped fine-tuning efficient?"*, Edition 2026.9)
- **Disposition:** **No matching prior resolution located as of December 24, 2026.** (Provisional novelty assessment; independent human review and priority confirmation remain pending.)

---

## 1. Primary Source and Closely Related Literature

### Primary Source (`coverageresets`)
- **Audrey Huang, Nan Jiang, Sham M. Kakade, Sadhika Malladi, Akshay Krishnamurthy, and Dylan J. Foster (2026).** *A Theory of Policy Optimization in Post-Training: Coverage Collapse and Reference Resets.* `arXiv:2611.14467v1` (posted November 10, 2026; `https://arxiv.org/pdf/2611.14467v1`).
- **Closest results and exact open gap:**
  - *Section on Training without KL regularization (p. 31)* explicitly poses as an open problem whether ratio clipping alone—without explicit KL regularization or periodic KL reference resets—suffices to make policy optimization coverage-preserving under finite base-policy response coverage $C_0$ (Definition 1.1, p. 4; Eqs. (4), (16), and (176) on pp. 6, 11, and 98).
  - *Theorem 2.1 (p. 5)* proves that exact-gradient REINFORCE at a fixed step size can suffer **coverage collapse** and require exponentially many updates to reach and stay near optimal even when $C_0 = O(1)$ (and that fixed-reference KL regularization alone does not prevent collapse).
  - *Corollary 3.2 (p. 12) and Corollary H.2 (p. 98)* analyze stylized `PPO-Lite` inside the Approximate Policy Mirror Descent (APMD) framework, establishing sample and gradient-step bounds (with clipping staying inactive in the softmax-linear Corollary H.2), **but crucially require an explicit KL penalty to the current policy with periodic reference resets**—which is explicitly excluded by FRL-145's KL-free boundary.
  - Searches across arXiv, OpenReview, and author web pages through December 24, 2026 confirm no subsequent revision or follow-up paper by the authors or others resolving the p. 31 KL-free clipped fine-tuning question.

### Cited Prior Sources (`neuralppoclip` and `closedloopclip`)
1. **Nai-Chieh Huang, Ping-Chun Hsieh, Kuo-Hao Ho, and I-Chen Wu (AAAI 2024; `arXiv:2312.12065v2`).** *PPO-Clip Attains Global Optimality: Towards Deeper Understandings of Clipping.*
   - Connects generalized PPO-Clip to hinge-loss / entropic mirror descent and proves an $O(1/\sqrt{T})$ best-iterate error bound for neural function approximation (Theorem 2, Corollary 1, p. 6).
   - **Exact mismatch with FRL-145:** Uses action-uniform actor data, a two-step policy improvement + regression update, and strong assumptions on how *all iterate distributions* cover comparison policies (Assumption 5, p. 5)—rather than converting base-policy response coverage $C_0$ alone into a last-iterate polynomial sample-and-step guarantee using fresh on-policy batches from $\pi_t$ and raw-reward clipped subgradient ascent alone.
2. **Junwei Su, Mengfan Liu, Yanyong Zhang, and Chuan Wu (2026; `arXiv:2610.10273v1`, posted October 7, 2026).** *A Closed-Loop Non-Asymptotic Convergence Analysis of PPO with Learned Critics and Clipping.*
   - Analyzes PPO-Clip as a closed-loop actor–critic system with nonsmooth ratio clipping and finite-batch rollout reuse, proving $O(T^{-2/5})$ two-time-scale stationarity and critic-tracking guarantees (Theorem 3.1, Corollary 3.3, pp. 7–8) under an assumed population KL budget (Assumption 6, p. 6).
   - **Exact mismatch with FRL-145:** Relies on a learned critic and an assumed population KL budget, and proves stationarity/tracking rather than converting base-policy response coverage $C_0$ into a global value guarantee $J^\star - J(\pi_T) \le \varepsilon$ for raw-reward clipped ascent.

### Additional 2025–2026 PPO-Clip, GRPO, and Softmax Policy Gradient Literature Audited

1. **Qiming Dai, Yin Liu, Junyu Zhang, and Zaiwen Wen (`arXiv:2512.16565`, December 2025).** *Non-Asymptotic Global Convergence of PPO-Clip.*
   - Proves non-asymptotic global linear convergence for deterministic actor-only PPO-Clip under softmax parameterization using non-uniform smoothness and Łojasiewicz inequalities.
   - **Mismatch:** Requires **explicit $f$-divergence (forward or reverse KL) regularization** in the objective (violating FRL-145's KL-free boundary) and analyzes exact deterministic gradients rather than finite-sample stochastic batches under $C_0$.
2. **Qiming Dai, Yin Liu, and Zaiwen Wen (`arXiv:2612.14570`, December 2026).** *High-Probability Global Convergence of Stochastic PPO-Clip with Regularized Policy Objectives.*
   - Establishes high-probability last-iterate bounds for stochastic PPO-Clip in discounted finite MDPs under tabular softmax policies.
   - **Mismatch:** Requires **explicit forward KL or coercive $f$-divergence regularization** in the policy objective (violating FRL-145's KL-free boundary) and operates in the tabular regime rather than $|\mathcal{Y}|$-free softmax-linear function approximation governed by base response coverage $C_0$.
3. **Riccardo Colletti et al. (`arXiv:2606.23932`, June 2026).** *KLip-PPO: A per-sample KL perspective on PPO-Clip.*
   - Establishes an algebraic per-sample gradient identity reinterpreting PPO-Clip as a KL surrogate with an adaptive sample-dependent penalty coefficient, validated empirically on MuJoCo.
   - **Mismatch:** Provides no global convergence or polynomial sample/step complexity theorem under base-policy response coverage $C_0$.
4. **Fisher–Rao PPO (`arXiv:2506.03757`, 2025).** *PPO in the Fisher-Rao geometry.*
   - Replaces the standard clipped objective with a Fisher–Rao geometric surrogate to prove monotonic improvement and sublinear convergence up to compatible function-approximation error.
   - **Mismatch:** Changes the allowed objective (not raw-reward clipped subgradient ascent) and does not prove $C_0$-based global optimality.
5. **Max Qiushi Lin, Jincheng Mei, Matin Aghaei, Michael Lu, Bo Dai, Alekh Agarwal, Dale Schuurmans, Csaba Szepesvári, and Sharan Vaswani (`arXiv:2505.03155`, May 2025, rev. October 2026).** *Rethinking the Global Convergence of Softmax Policy Gradient with Linear Function Approximation: The Case of Multi-Armed Bandits* (`Lin-SPG`).
   - Proves $O(1/T)$ convergence for linear-softmax PG in single-context multi-armed bandits under feature ranking-preservation conditions.
   - **Mismatch:** Single-context MAB without cross-prompt coverage collapse (in contrast to multi-prompt contextual bandits under response coverage $C_0$, where `coverageresets` Theorem 2.1 shows fixed-step softmax PG takes exponentially many updates).
6. **Youssef Mroueh (2025 preprint; ICML 2026).** *Reinforcement Learning with Verifiable Rewards: GRPO's Effective Loss, Dynamics, and Success Amplification.*
   - Shows that group-relative reward normalization in GRPO induces an adaptive weighted contrastive loss and derives fixed-point success-amplification recurrences under mirror/reference KL regularization.
   - **Mismatch:** Uses group advantage normalization and KL/mirror regularization rather than raw-reward KL-free clipped ascent; does not establish polynomial sample/step complexity for global $\varepsilon$-optimality under $C_0$.
7. **2025–2026 RLVR, GRPO, and clipping variants:**
   - **TIC-GRPO (`arXiv:2508.02833`)** studies trajectory-level importance-corrected GRPO and stationarity bounds with group normalization;
   - **DAPO, Dr. GRPO, CISPO, ProRL / ProRL v2** drop or reset KL empirically in LLM RLVR without worst-case global sample-complexity theorems under $C_0$;
   - **RIPO (ICML 2026, *Beyond Euclidean Clipping*)**, **Anchored Policy Optimization (APO, 2026)**, **GBMPO (Yuan, Khandoga, and Sankarapu, *Beyond KL Divergence: Policy Optimization with Flexible Bregman Divergences*, 2025/2026)**, **ZCPO (*When KL Regularization Misfires in Group Policy Optimization*, 2026)**, and **Bouftini and Benzaouia (UAI 2026, *Proximal Policy Optimization Suffices for On-Policy Reinforcement Learning*)** modify the surrogate geometry, add support anchors/Bregman divergences/trajectory stopping, or give empirical / stationarity analyses rather than solving FRL-145.
   - **The Coverage Principle (2025)** and **Elframawy, Helmy, and Jedra (NeurIPS, *Exploration under Softmax Policy Gradients in Bandits*)** study pre-training coverage profiles and empirical bandit exploration without resolving KL-free clipped fine-tuning.
8. **Foundational policy gradient, NPG, PMD, and PPO theory:**
   - **Li, Wei, Chi, Gu, and Chen (COLT 2021)** (*Softmax Policy Gradient Methods Can Take Exponential Time to Converge*), **Agarwal, Kakade, Lee, and Mahajan (JMLR 2021)**, **Mei, Xiao, Szepesvári, and Schuurmans (ICML 2020)**, **Liu, Cai, Yang, and Wang (NeurIPS 2019)** (*Neural PPO*), **Shani, Efroni, and Mannor (AAAI 2020)**, **Holzleitner et al. (2021)**, **Xiao (2022)**, **Lan (2023)**, **Alfano, Yuan, and Rebeschini (NeurIPS 2023)**, **Zhong and Zhang (NeurIPS 2023)** (*Optimistic PPO in Linear MDPs*), and **Lu et al. (RLC 2024)** establish foundational PG/PMD/PPO convergence theory using explicit KL/mirror descent updates, critics, optimistic bonuses, or tabular/iterate-coverage assumptions; none combines zero-oracle deterministic subspace tracking with $\mathcal{F}_t$-adapted scalar-step raw-reward clipped ascent to obtain a $\operatorname{poly}(C_0, d, B_\phi, B_*, \varepsilon^{-1}, \log(1/\delta))$ global last-iterate guarantee without KL regularization.

### Archive and Formal-Proof Registry Check
- Checked `FrontierRL-public/solutions/`: no existing solution directory for `FRL-145`.
- Web searches for `FRL-145`, `SPMSCA`, `Staged Proximal-Mirror Subspace-Tracking`, and Lean 4 formalizations of clipped fine-tuning returned no prior published proof or formalization.

---

## 2. Search Log (2026-12-24)

All 45 targeted web queries below were executed on 2026-12-24 (43 returned full grounded summaries; 2 domain-parameterized queries encountered empty backend summaries and were immediately re-executed using `site:` syntax):

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"2611.14467" OR "A Theory of Policy Optimization in Post-Training: Coverage Collapse and Reference Resets"` | Confirmed `arXiv:2611.14467` (Huang–Jiang–Kakade–Malladi–Krishnamurthy–Foster, Nov 2026), response coverage, coverage collapse in REINFORCE, APMD reference resets, and KL-regularized PPO/GRPO guarantees. |
| 2 | `"Coverage Collapse and Reference Resets" Huang Jiang Kakade Foster` | Confirmed arXiv and author page entries for `2611.14467`; no follow-up resolving KL-free clipped fine-tuning. |
| 3 | `"PPO-Lite" "Training without KL regularization" OR "without KL" coverage collapse` | Confirmed `PPO-NoClip` / `PPO-Lite` discussion in `2611.14467` relies on explicit KL regularization + reference resets; notes clipping alone lacks long-term anchor in standard fixed-schedule training. |
| 4 | `"2610.10273" OR "A Closed-Loop Non-Asymptotic Convergence Analysis of PPO with Learned Critics and Clipping"` | Confirmed Su–Liu–Zhang–Wu (`arXiv:2610.10273v1`), closed-loop actor–critic stationarity & critic tracking ($O(T^{-2/5})$) with learned critics and KL budget; no $C_0$ global value bound. |
| 5 | `"2312.12065" "PPO-Clip Attains Global Optimality" citations OR follow-up 2025 2026` | Identified AAAI 2024 `neuralppoclip` plus Dec 2025 (`arXiv:2512.16565`) and Dec 2026 (`arXiv:2612.14570`) stochastic regularized PPO-Clip follow-ups by Dai–Liu–Wen. |
| 6 | `"PPO-Clip" global convergence sample complexity without KL regularization 2025 2026` | Surfaced `arXiv:2512.16565`, `arXiv:2610.10273`, AAAI 2024 `2312.12065`, and mid-2026 `KLip-PPO`; none resolves FRL-145's KL-free $C_0$ problem. |
| 7 | `"2512.16565" OR "Non-asymptotic global convergence of ppo-clip" Dai Liu Wen` | Verified Dai–Liu–Zhang–Wen (`arXiv:2512.16565`) analyzes deterministic actor-only PPO-Clip with **explicit forward/reverse KL ($f$-divergence) regularization**; violates KL-free boundary. |
| 8 | `"2612.14570" OR "High-Probability Global Convergence of Stochastic PPO-Clip with Regularized Policy Objectives"` | Verified Dai–Liu–Wen (`arXiv:2612.14570`, Dec 2026) analyzes tabular finite-MDP stochastic PPO-Clip with **explicit forward KL / coercive $f$-divergence regularization**; violates KL-free and softmax-linear $|\mathcal{Y}|$-free requirements. |
| 9 | `"KLip-PPO" arXiv 2026` | Verified Colletti et al. (`arXiv:2606.23932`, June 2026) proves an algebraic per-sample KL gradient identity for PPO-Clip with MuJoCo experiments; no sample complexity or $C_0$ global optimality proof. |
| 10 | `"2611.14467" citing OR "2611.14467v2" OR "Huang et al." "coverage collapse" "reference resets" 2026` | Confirmed `2611.14467` coverage collapse / APMD summary across arXiv/alphaXiv; no citing paper resolving p. 31 open question located. |
| 11 | `"coverage collapse" "PPO" OR "GRPO" "without KL" OR "clipped" arXiv 2026` | Surfaced `2611.14467`, RLVR advantage/exploration collapse, Anchored Policy Optimization (APO), and GAPO; no KL-free $C_0$ global value proof. |
| 12 | `"Audrey Huang" OR "Dylan Foster" OR "Nan Jiang" OR "Sham Kakade" "coverage collapse" OR "PPO-Lite" 2026` | Returned `2611.14467` only; no subsequent preprint resolving KL-free clipped fine-tuning. |
| 13 | `"Training without KL regularization" "2611.14467" OR "coverageresets" OR "response coverage"` | Returned `2611.14467` only; confirmed open question remains unresolved in indexed literature. |
| 14 | `"PPO-Clip" "response coverage" OR "coverage-preserving" OR "coverage collapse" 2026` | Confirmed coverage-preserving literature relies on KL reference resets / APMD; no prior KL-free clipped fine-tuning proof under $C_0$. |
| 15 | `"GRPO" "without KL" theoretical convergence OR sample complexity arXiv 2025 2026` | Audited TIC-GRPO (`2508.02833`), Mroueh RLVR-GRPO, *When KL Regularization Misfires in Group Policy Optimization*, and flexible Bregman divergences; all use group normalization/Bregman regularizers or stationarity bounds. |
| 16 | `"clipped" "policy gradient" "contextual bandit" softmax linear convergence sample complexity 2025 2026` | Audited `Lin-SPG`, off-policy contextual bandit clipping vs. signed-log smoothing, and $f$-softargmax; none resolves multi-prompt $C_0$ KL-free clipped fine-tuning. |
| 17 | `"Policy Mirror Descent" "clipping" OR "PPO-Clip" "without KL" 2025 2026` | Confirmed APMD (`PPO-NoClip`/`PPO-Lite`), `2512.16565`, AAAI 2024 `2312.12065`, and APO/RIPO; no prior KL-free $C_0$ resolution. |
| 18 | `"normalized policy gradient" OR "adaptive step size" softmax "coverage" OR "concentrability" bandit 2024 2025 2026` | Audited Lu et al. (RLC 2024), Mei et al. (2024), SPMA, and *Exploration under Softmax Policy Gradients in Bandits* (2026); none addresses raw-reward clipped fine-tuning under $C_0$. |
| 19 | `domain=arxiv.org: "coverage collapse" "policy optimization" OR "clipped" OR "PPO" 2026` | Empty backend summary on domain parameter; re-executed cleanly as query 25 with `site:arxiv.org`. |
| 20 | `domain=openreview.net: "PPO-Clip" OR "coverage collapse" "without KL" OR "response coverage" 2025 2026` | Empty backend summary on domain parameter; re-executed cleanly as query 32 with `site:openreview.net`. |
| 21 | `"When KL Regularization Misfires in Group Policy Optimization" OR "TIC-GRPO" OR "Anchored Policy Optimization" 2025 2026` | Verified ZCPO, TIC-GRPO (trajectory-level importance correction, stationarity bounds), APO (support-constrained Top-K anchor), and HAPO; all distinct from FRL-145. |
| 22 | `"Lin-SPG" OR "Softmax Policy Gradient" "linear function approximation" "bandit" Mei Vaswani 2024 2025 2026` | Verified Lin–Mei–Aghaei–Lu–Dai–Agarwal–Schuurmans–Szepesvári–Vaswani (`arXiv:2505.03155`, rev. Oct 2026): single-context MAB $O(1/T)$ under feature ranking conditions; does not address multi-prompt coverage collapse under $C_0$. |
| 23 | `"PPO-Clip" "linear function approximation" OR "softmax" "contextual bandit" global optimality convergence` | Confirmed AAAI 2024 `2312.12065`, `2512.16565`, and `Lin-SPG`; no KL-free $C_0$ global guarantee located. |
| 24 | `"2611.14467" "open question" OR "open problem" OR "without KL" OR "Corollary H.2" OR "Corollary 3.2"` | Confirmed Corollaries 3.2 and H.2 of `2611.14467` require KL regularization; no follow-up resolving p. 31 open problem found. |
| 25 | `"coverage collapse" "2611.14467" OR "reference resets" OR "PPO-Lite" site:arxiv.org` | Confirmed `arXiv:2611.14467` is the sole arXiv paper on `PPO-Lite` / coverage collapse / reference resets through Dec 2026. |
| 26 | `"PPO-Clip" "without KL" OR "KL-free" convergence OR "sample complexity" site:arxiv.org` | Audited `2610.10273`, `2512.16565`, `2612.14570`, `2606.23932`, and Fisher–Rao PPO (`2506.03757`); none resolves FRL-145. |
| 27 | `"Softmax Policy Gradient Methods Can Take Exponential Time to Converge" "PPO" OR "clipping" OR "coverage" 2025 2026` | Confirmed Li et al. (COLT 2021) exponential lower bound for vanilla softmax PG and its relation to `2611.14467`; no KL-free clipped upper bound under $C_0$ located. |
| 28 | `"Optimistic Proximal Policy Optimization" OR "Neural Proximal Policy Optimization" "clipping" global convergence 2024 2025 2026` | Confirmed AAAI 2024 `2312.12065` and Liu–Cai–Yang–Wang (2019) Neural PPO; both outside FRL-145's KL-free on-policy $C_0$ boundary. |
| 29 | `"DAPO" OR "Dr. GRPO" OR "CISPO" OR "ProRL" "without KL" theoretical sample complexity OR convergence 2025 2026` | Confirmed DAPO, Dr. GRPO, CISPO, and ProRL are empirical RLVR methods without worst-case global polynomial sample-complexity proofs under $C_0$. |
| 30 | `"Reinforcement Learning with Verifiable Rewards" "GRPO" Mroueh OR "coverage" convergence 2025 2026` | Verified Mroueh (ICML 2026) GRPO success-amplification analysis uses group variance normalization + mirror/reference KL; distinct from FRL-145. |
| 31 | `"PPO in the Fisher-Rao geometry" OR "Fisher-Rao" "PPO-Clip" 2026 arXiv` | Verified `arXiv:2506.03757` replaces clipped objective with Fisher–Rao geometric surrogate; outside FRL-145's raw-reward clipped objective. |
| 32 | `"Dylan J. Foster" OR "Akshay Krishnamurthy" OR "Nan Jiang" "December 2026" OR "2612." reinforcement learning policy optimization` | Confirmed no December 2026 follow-up preprint by Foster, Krishnamurthy, or Jiang resolving `2611.14467`'s p. 31 open question. |
| 33 | `"clipped" "importance ratio" OR "importance sampling" "base policy" coverage "polynomial" sample complexity 2025 2026` | Audited CISPO, CTPO, and truncated likelihood ratio concentration (Liang–Jiang–Fu 2025); no resolution of FRL-145 located. |
| 34 | `"subspace tracking" OR "orthogonal projection" "policy gradient" OR "PPO" softmax contextual bandit linear reward` | No prior algorithm combining zero-oracle Gram-determinant subspace tracking with single-sample adaptive raw-reward clipped ascent located. |
| 35 | `"On the Theory of Policy Gradient Methods" Agarwal "PPO-Clip" OR "coverage collapse" OR "response coverage" 2025 2026` | Confirmed Agarwal et al. (JMLR 2021) distribution-mismatch framework and `2611.14467`; no prior resolution of FRL-145. |
| 36 | `"FRL-145" OR "SPMSCA" OR "Staged Proximal-Mirror Subspace-Tracking" OR "clipped fine-tuning" Lean 4` | Confirmed zero prior publications, preprints, or Lean 4 formalizations matching FRL-145 or SPMSCA. |
| 37 | `"Audrey Huang" OR "Sadhika Malladi" OR "Sham M. Kakade" "2611." OR "2612." policy optimization reinforcement learning` | Confirmed `2611.14467` only; no December 2026 follow-up by Huang, Malladi, or Kakade resolving p. 31. |
| 38 | `site:openreview.net "PPO-Clip" OR "coverage collapse" OR "response coverage" 2025 2026` | Audited RIPO (ICML 2026), APO (2026), Su et al. (`2610.10273`), Bouftini–Benzaouia (UAI 2026), and *The Coverage Principle* (2025); none resolves FRL-145. |
| 39 | `"Exploration under Softmax Policy Gradients in Bandits" OR "Policy Optimization with Flexible Bregman Divergences" 2025 2026` | Verified Elframawy–Helmy–Jedra (empirical MAB study) and Yuan–Khandoga–Sankarapu (GBMPO with Bregman divergences); both distinct from FRL-145. |
| 40 | `"Policy Mirror Descent" Lan OR Xiao OR Alfano "clipping" OR "PPO-Clip" OR "coverage" 2023 2024 2025 2026` | Confirmed Alfano–Yuan–Rebeschini (NeurIPS 2023), Lan (2023), and Xiao (2022) require explicit mirror-descent/KL updates or iterate-coverage bounds. |
| 41 | `"Optimistic Proximal Policy Optimization in Linear MDPs" Zhong Zhang OR "Adaptive Trust Region Policy Optimization" Shani Efroni Mannor` | Confirmed Zhong–Zhang (NeurIPS 2023) optimistic linear-MDP PPO and Shani–Efroni–Mannor (AAAI 2020) TRPO; both outside FRL-145's KL-free raw-reward boundary. |
| 42 | `"clipped fine-tuning" OR "clipped importance ratio" "without KL" "global optimality" OR "polynomial" 2026` | Confirmed KL-free RLVR heuristics (CISPO/Ring-Zero) lack global polynomial sample-complexity proofs under $C_0$. |
| 43 | `"The Coverage Principle" "Pre-Training" "Post-Training" OR "Beyond Euclidean Clipping" ICML 2026` | Confirmed *The Coverage Principle* (2025) studies Best-of-N coverage profiles and RIPO (ICML 2026) replaces PPO-Clip with Riemannian isometric updates. |
| 44 | `"Proximal Policy Optimization Suffices for On-Policy Reinforcement Learning" UAI 2026 OR "Holzleitner" PPO convergence` | Confirmed Bouftini–Benzaouia (UAI 2026, trajectory-matching early stopping) and Holzleitner et al. (2021, two-time-scale actor–critic convergence); neither resolves FRL-145. |
| 45 | `"mean reciprocal probability" OR "response coverage" "C_0" "clipped" OR "PPO" bandit 2025 2026` | Confirmed exclusively `arXiv:2611.14467` (Huang et al., Nov 2026); no subsequent work resolving KL-free clipped fine-tuning under $C_0$ located. |
