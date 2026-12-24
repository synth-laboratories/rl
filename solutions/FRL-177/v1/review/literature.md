# Literature and Novelty Audit · FRL-177

- **Audit date:** 2026-12-24
- **Question:** FRL-177 v1 (*"Which finite return statistics have exact Bellman recursions?"*, Edition 2026.10)
- **Disposition:** **No matching prior complete characterization located as of December 24, 2026.** Prior works resolve restricted special cases (finite sets of linear/expected-utility functionals, classical translation-equivariant quasilinear means, or monetary/monotone law-invariant dynamic risk measures), whereas the full unrestricted algebraic bundle/presheaf equivalence (Theorem 1), the continuous non-linear Borsuk–Ulam characterization without an expected-utility assumption (Theorem 2), the weak and Wasserstein-$p$ sharp characterizations (Theorems 3A–3B), the scalar open-simplex five-family dichotomy (Theorem 4), and the closed-form vector families with circular envelopes and canonical fiber-dimension drop (Section 7) were not located in prior literature. *(Provisional assessment; independent human literature review and priority confirmation remain pending.)*

---

## 1. Primary Sources Cited in `question.json` and Exact Delta

1. **Alexandre Marthe (2026).** *Risk-Sensitive Planning in Markov Decision Processes: Distributional Perspective and Entropic Front.* ENS de Lyon doctoral thesis (2026-03-11, 169 pp., `https://amarthe.github.io/files/manuscrit.pdf`).
   - **Closest results:** Definition 3.1 (p. 70), Equations (3.2)–(3.3), Proposition 3.2, and Section 3.1.1 (*Other Bellman Closed statistics*, p. 73). Observes that support endpoints $\min\mathrm{supp}$ and $\max\mathrm{supp}$ admit exact Bellman recursions and leaves open the characterization of all finite Bellman-closed return statistics.
   - **Exact mismatch:** Poses FRL-177 as an open problem; does not characterize all unrestricted, continuous, weak/$W_p$-continuous, or open-simplex-continuous Bellman-closed maps.

2. **Mark Rowland, Robert Dadashi, Saurabh Kumar, Rémi Munos, Marc G. Bellemare, and Will Dabney (2019).** *Statistics and Samples in Distributional Reinforcement Learning.* *ICML 2019*, PMLR 97 (9 pp., `https://proceedings.mlr.press/v97/rowland19a/rowland19a.pdf`); expanded in **Marc G. Bellemare, Will Dabney, and Mark Rowland (2023)**, *Distributional Reinforcement Learning* (MIT Press, Chapter 8, *Statistical Functionals*).
   - **Closest results:** Theorem 4.3 and Lemma 4.4 (p. 6) introduce Bellman-closed sketches for discounted policy evaluation, prove that finite Bellman-closed collections of *linear expected-utility functionals* (assuming $\psi_i(\nu) = \mathbb{E}_\nu[h_i(Z)]$ a priori, under discounting) span successive polynomial moments once constants are adjoined, and prove that categorical and quantile sketches fail exact closure.
   - **Exact mismatch:** Assumes a priori linear expected-utility form (and discounted scaling); does not remove the linearity assumption, does not cover non-linear/injective reparameterizations $\iota$, does not handle support-based or non-cancellative maps, and does not derive the Borsuk–Ulam dimension bound or the 5-family scalar dichotomy.

3. **Aurélien Garivier (2026).** *Distributional Reinforcement Learning: Risk Optimization and Moment Matching.* Workshop slides, *Stochastic Processes with Reinforcement*, WIAS Berlin (2026-11-05, 64 pp., `https://perso.ens-lyon.fr/aurelien.garivier/talks/2611_Garivier_WIAS.pdf`).
   - **Closest results:** PDF p. 37 (general algebraic Bellman-closure definition $(\star)$) and Slide 37 / PDF p. 41 (*Theorem: Bellman-closed families*), showing that for *vectors of continuous expected utilities* in the undiscounted setting, closure holds iff the integrands and $1$ span a finite-dimensional translation-invariant space of exponential polynomials (including sine/cosine pairs).
   - **Exact mismatch:** Assumes $U$ is already a vector of continuous expected utilities ($\nu \mapsto (\int f_1\,d\nu, \dots, \int f_m\,d\nu)$). Does not prove the converse reduction from general nonlinear continuous Bellman-closed maps $U : \mathcal{F} \to \mathbb{R}^m$ (requiring Lemma 4.2 cancellativity + Borsuk–Ulam $d \le m$ + ball-pushout continuity of $f$), does not characterize unrestricted algebraic closure (Theorem 1), weak/$W_p$ topologies (Theorems 3A–3B), open-simplex scalar maps (Theorem 4), or fiber-dropping vector families (Section 7).

4. **Juliet Bringas Miranda, Aurélien Garivier, and Olivier Cappé (2026).** *Distributional Reinforcement Learning via Bellman-Closed Statistics.* arXiv:2612.18265v1 / HAL hal-05574395 (2026-12-11, 48 pp., `https://arxiv.org/pdf/2612.18265v1`; also OpenReview submission *A Novel Approach to Distributional Reinforcement Learning via Moment Matching*).
   - **Closest results:** Propositions 4 and 5 (pp. 6, 20) propagate support endpoints together with normalized Chebyshev/polynomial moments exactly without intermediate projections, followed by MaxEnt reconstruction with $W_1$ and KL bounds.
   - **Exact mismatch:** Constructs a specific moment + support-endpoint family (which sits inside our Theorem 1 presheaf framework) for algorithmic policy evaluation and control; does not provide a complete classification of Bellman-closed statistics.

---

## 2. Adjacent Literature (Distributional RL, Risk Measures, Functional Equations, Universal Algebra)

### Recent Distributional RL Literature (2023–2026)

1. **Alexandre Marthe, Aurélien Garivier, and Claire Vernade (2023).** *Beyond Average Return in Markov Decision Processes.* *NeurIPS 2023*; and **Alexandre Marthe, Samuel Bounan, Aurélien Garivier, and Claire Vernade (2025)**, *Efficient Risk-sensitive Planning via Entropic Risk Measures* (arXiv:2502.20423).
   - **Exact mismatch:** Studies axiomatic dynamic-programming optimality for **control** (maximizing a scalar utility/preference functional via translation and von Neumann–Morgenstern independence axioms) and Pareto/entropic fronts, rather than policy-evaluation Bellman closure of arbitrary finite vectors $U : \mathcal{F} \to \mathbb{R}^m$.

2. **Taehyun Cho, Seungyub Han, Seokhun Ju, Dohyeong Kim, Kyungjae Lee, and Jungwoo Lee (2024/2025).** *Tractable and Provably Efficient Distributional Reinforcement Learning with General Value Function Approximation* (arXiv, Jul 2024) and *Bellman Unbiasedness: Toward Provably Efficient Distributional Reinforcement Learning with General Value Function Approximation* (2025, ICML/OpenReview).
   - **Exact mismatch:** Introduces *Bellman unbiasedness* (sample-based martingale unbiasedness for SF-LSVI regret bounds) and observes that support extremes are Bellman-closed while linear statistical functionals achieving Bellman unbiasedness are moments; does not solve the general characterization FRL-177.

3. **Li Kevin Wenliang, Grégoire Delétang, Matthew Aitchison, Marcus Hutter, Anian Ruoss, Arthur Gretton, and Mark Rowland (2024).** *Distributional Bellman Operators over Mean Embeddings.* *ICML 2024*.
   - **Exact mismatch:** Approximates distributional Bellman operators linearly over finite-dimensional RKHS mean embeddings ("sketch Bellman operators") without characterizing exact nonlinear or non-cancellative Bellman-closed maps.

4. **Exogenous MDP Bellman-closed feature transport (2026).** *Is Pure Exploitation Sufficient in Exogenous MDPs with Linear Function Approximation?* arXiv:2601.20694 (Jan 2026).
   - **Exact mismatch:** Uses the phrase "Bellman-closed feature transport" for linear MDP feature spaces, unrelated to characterizing return-distribution statistics.

### Dynamic Risk Measures, Certainty Equivalents, and Functional Analysis

5. **Michael Kupper and Walter Schachermayer (2009).** *Representation results for law invariant time consistent functions.* *Mathematics and Financial Economics* 2(3):189–210; alongside **Nicole Bäuerle and Ulrich Rieder (2014)** / **Bäuerle and Glauner (2021)** on recursive risk-sensitive MDPs.
   - **Closest result & exact mismatch:** Kupper–Schachermayer prove a celebrated rigidity theorem: every *monetary* (cash-additive, monotone), *relevant*, law-invariant, strongly time-consistent dynamic risk measure (on $L^\infty$ with Fatou property) is an entropic risk measure (or mean/worst-case limit). Our Theorem 4 differs essentially in hypotheses and domain: we assume **none** of cash-additivity ($U(\tau_r \nu) = U(\nu) + r$), monotonicity ($\nu \le_{\mathrm{st}} \mu \implies U(\nu) \le U(\mu)$), convexity/coherence, relevance, or $L^\infty$ Fatou continuity—only the raw algebraic recursion $(\star)$ with an arbitrary update $\Phi_{p,r}$ and open-simplex continuity on $\mathcal{F}$—yet recover the exact five-family dichotomy (constant, mean, entropic risk, $\min\mathrm{supp}$, $\max\mathrm{supp}$) up to continuous strictly monotone $\iota$, while Theorem 1 and Section 7 cover all $m \ge 1$ and arbitrary non-monotone / oscillatory / vector statistics.

6. **Kolmogorov (1930), Nagumo (1930), and de Finetti (1931)** (quasi-arithmetic / quasilinear means) and **Hardy–Littlewood–Pólya / Aczél** (translation-equivariant certainty equivalents).
   - **Exact mismatch:** Classically assume *a priori* the quasilinear form $M_\phi(\nu) = \phi^{-1}(\int \phi\,d\nu)$ together with cash-equivariance $M_\phi(\tau_r \nu) = M_\phi(\nu) + r$ to deduce linear or exponential $\phi$. Our Theorem 2 and Theorem 4 derive the expected-utility structure itself from $(\star)$ and continuity, without assuming quasilinearity, monotonicity, or cash-equivariance.

7. **Philip M. Anselone and Jaap Korevaar (1964).** *Translation invariant subspaces of finite dimension.* *Proceedings of the American Mathematical Society* 15:747–752.
   - **Relation to our proof:** Lemma 4.3 is our self-contained proof (via Riemann-integral smoothing and complex primary decomposition) of the classical Anselone–Korevaar theorem on $\mathbb{R}$, used as one component inside Theorems 2–4 after Lemma 4.2, Borsuk–Ulam, and ball-pushout continuity have already reduced $U$ to a finite-dimensional continuous translation-invariant function space.

8. **Marshall H. Stone (1949), Hellmuth Kneser (1952), Walter D. Neumann (1970), Anna B. Romanowska and Jonathan D. H. Smith (1985, 2019), and Tobias Fritz (2009, arXiv:0903.5522).** Universal algebra of barycentric algebras / convex spaces (*Modal Theory*, Heldermann Verlag 1985; *Barycentric algebras and beyond*, *Algebra Universalis* 2019; *Convex Spaces I*).
   - **Relation to our proof:** Stone–Kneser establishes that cancellative barycentric algebras embed in real vector spaces, and Romanowska–Smith decompose general barycentric algebras into open convex fibers over a semilattice replica (Płonka/semilattice sums). Our Theorem 1 specializes and upgrades this universal-algebraic structure to the $\mathbb{R}$-equivariant setting of $(\mathcal{F}, \{\tau_r\})$, proving the explicit bundle-presheaf duality, universal Bellman formula (3.1), canonical uniqueness up to unique bundle isomorphism, and realizability for every $m \ge 1$.

### Local Archive & Public Proof Registry Check
- Checked `FrontierRL-public/solutions/`: zero overlap (`FRL-177` is not present).
- Searched arXiv, OpenReview, PMLR, HAL, and public automated-proof registries through December 24, 2026: no prior published resolution or formalization of FRL-177 was located.

---

## 3. Search Log (2026-12-24, 28 Targeted Queries)

| # | Query | Key sources inspected / findings |
| --- | --- | --- |
| 1 | `"Risk-Sensitive Planning in Markov Decision Processes" "Alexandre Marthe" "Bellman"` | Confirmed ENS de Lyon 2026 thesis and prior NeurIPS 2023 / 2025 papers; poses FRL-177 open. |
| 2 | `"Distributional Reinforcement Learning: Risk Optimization and Moment Matching" Garivier "Bellman-closed" OR "Bellman closed"` | Confirmed Nov 2026 WIAS slides; characterizes continuous expected-utility families only. |
| 3 | `"Distributional Reinforcement Learning via Bellman-Closed Statistics" OR "2612.18265"` | Confirmed Bringas Miranda, Garivier, Cappé (Dec 2026, arXiv:2612.18265 / HAL hal-05574395): normalized moments + support endpoints + MaxEnt. |
| 4 | `"Statistics and Samples in Distributional Reinforcement Learning" Rowland "Bellman closed" OR "Bellman-closed"` | Confirmed ICML 2019 (PMLR 97): linear statistical functionals under discounting span polynomial moments. |
| 5 | `"Distributional Reinforcement Learning" Bellemare Dabney Rowland "Bellman closed" OR "Bellman-closed"` | Confirmed MIT Press 2023 Chapter 8 sketch framework; no general nonlinear/topological classification. |
| 6 | `"Beyond Average Return in Markov Decision Processes" Marthe Garivier Vernade "Bellman"` | Confirmed NeurIPS 2023 axiomatic control paper (translation + vNM independence); distinct from policy evaluation $(\star)$. |
| 7 | `("Bellman-closed" OR "Bellman closed") ("characterization" OR "characterize" OR "dichotomy" OR "classification") "distributional reinforcement learning"` | Returned Rowland et al. (2019) and moment-based papers; no nonlinear/Borsuk–Ulam/5-family characterization. |
| 8 | `("Bellman-closed" OR "Bellman closed") ("exponential polynomials" OR "trigonometric polynomials") "distributional"` | Confirmed Garivier (2026) expected-utility theorem; no removal of linearity assumption or weak/$W_p$ filter. |
| 9 | `("Bellman-closed" OR "Bellman closed") ("Borsuk-Ulam" OR "Borsuk Ulam")` | Zero overlap in literature; confirms novelty of topological dimension bound $d \le m$ for nonlinear continuous Bellman-closed maps. |
| 10 | `("Bellman-closed" OR "Bellman closed") "Wasserstein" ("continuous" OR "continuity") "distributional"` | Returned $W_1$ reconstruction error bounds in Bringas Miranda et al. (2026); no $W_p$-continuity classification theorem. |
| 11 | `("Bellman-closed" OR "Bellman closed") ("entropic risk" OR "worst-case" OR "support") ("dichotomy" OR "classification" OR "five families")` | Returned Rowland et al. (2019), Garivier (2026), and Marthe; no 5-family open-simplex scalar dichotomy. |
| 12 | `("Bellman-closed" OR "Bellman closed") ("presheaf" OR "expectation bundle" OR "semilattice" OR "convex congruence")` | Zero overlap in published literature; confirms novelty of Theorem 1's equivariant bundle/presheaf characterization. |
| 13 | `"barycentric algebra" "cancellative" "semilattice" "Romanowska" OR "Fritz" OR "Stone"` | Confirmed Stone–Kneser theorem and Romanowska–Smith semilattice decomposition of barycentric algebras (classical algebraic precursor without $\mathbb{R}$-action or RL Bellman closure). |
| 14 | `"convex space" OR "barycentric algebra" "open" "cancellative" "congruence"` | Confirmed Romanowska–Smith decomposition into open convex fibers over a semilattice replica. |
| 15 | `"Kupper" "Schachermayer" "law-invariant" "time-consistent" "entropic" "dynamic risk"` | Confirmed Kupper & Schachermayer (2009) rigidity under monetary + monotone + relevant + $L^\infty$ axioms; contrasted with Theorem 4. |
| 16 | `"law-invariant" "time-consistent" ("entropic" OR "essential infimum" OR "worst-case") "risk measure" characterization` | Confirmed dynamic risk measure literature requires monetary/monotone/convex axioms; distinct from raw Bellman closure $(\star)$. |
| 17 | `("elicitable" OR "elicitability") ("Bellman-closed" OR "Bellman closed") "distributional reinforcement learning"` | Confirmed elicitability (scoring losses) vs. Bellman-closedness (Rowland et al. 2019, Bringas Miranda et al. 2026); no general classification. |
| 18 | `"quasilinear mean" OR "certainty equivalent" "translation-invariant" OR "shift-invariant" "Kolmogorov" "Nagumo" "de Finetti" "entropic"` | Confirmed classical Kolmogorov–Nagumo–de Finetti characterization assumes quasilinear form + cash-equivariance a priori. |
| 19 | `site:arxiv.org ("Bellman-closed" OR "Bellman closed") 2024 OR 2025 OR 2026` | Surfaced arXiv:2601.20694, Cho et al. (2024/2025), and Wenliang et al. (ICML 2024); none resolve FRL-177. |
| 20 | `site:openreview.net ("Bellman-closed" OR "Bellman closed") 2024 OR 2025 OR 2026` | Tool returned empty summary; re-executed without `site:` filter as Query 30 below. |
| 21 | `("Aurélien Garivier" OR "Alexandre Marthe" OR "Juliet Bringas Miranda" OR "Olivier Cappé") ("Bellman-closed" OR "Bellman closed") 2024 OR 2025 OR 2026` | Confirmed Dec 2026 arXiv:2612.18265 / HAL hal-05574395 only; no further preprint resolving FRL-177. |
| 22 | `("Mark Rowland" OR "Will Dabney" OR "Marc Bellemare" OR "Rémi Munos") ("Bellman-closed" OR "Bellman closed") 2023 OR 2024 OR 2025 OR 2026` | Confirmed Rowland et al. (2019) and Bellemare–Dabney–Rowland (2023) book only. |
| 23 | `"finite-dimensional" "translation-invariant" "exponential polynomials" ("Bellman" OR "distributional" OR "sufficient statistics" OR "probability")` | Confirmed Anselone–Korevaar (1964) and functional-equation/LEG control literature; no nonlinear Bellman-closed characterization. |
| 24 | `"FRL-177" OR "BellmanClosed177" OR (("Hexagon" OR "We-Solve" OR "MathAudit") ("Bellman-closed" OR "Bellman closed"))` | Zero public solution or automated-proof registry hits. |
| 25 | `"Bellman Unbiasedness: Toward Provably Efficient Distributional Reinforcement Learning"` | Verified Cho et al. (2025): studies sample martingale unbiasedness for SF-LSVI; does not solve FRL-177. |
| 26 | `"Tractable and Provably Efficient Distributional Reinforcement Learning with General Value Function Approximation"` | Verified Cho et al. (Jul 2024): earlier version of Bellman Unbiasedness / SF-LSVI paper. |
| 27 | `"Distributional Bellman Operators over Mean Embeddings"` | Verified Wenliang et al. (ICML 2024): linear sketch approximations over RKHS mean embeddings. |
| 28 | `"Anselone" "Korevaar" "Translation invariant subspaces of finite dimension"` | Verified exact bibliographic record: *Proc. AMS* 15 (1964), pp. 747–752. |
| 29 | `"Romanowska" "Smith" "barycentric algebras" "semilattice" "convex"` | Verified *Modal Theory* (1985) and Komorowski–Romanowska–Smith (*Algebra Universalis*, 2019). |
| 30 | `"openreview" ("Bellman-closed" OR "Bellman closed") "distributional reinforcement learning" 2024 OR 2025 OR 2026` | Surfaced *Bellman Unbiasedness* (ICLR/OpenReview) and *Moment Matching* (Bringas Miranda–Garivier–Cappé); neither characterizes FRL-177. |
| 31 | `("Bäuerle" OR "Rieder" OR "Glauner") ("entropic" OR "risk-sensitive") "Markov decision" "time-consistent" "Bellman" characterization` | Verified recursive/nested risk-sensitive MDP literature; studies nested conditional risk operators rather than general Bellman-closed statistics $(\star)$. |
| 32 | `"A Novel Approach to Distributional Reinforcement Learning via Moment Matching"` | Verified OpenReview version of Bringas Miranda–Garivier–Cappé (2026) moment-matching MaxEnt algorithm. |
| 33 | `"Efficient Risk-sensitive Planning via Entropic Risk Measures" Marthe Bounan Garivier Vernade` | Verified arXiv:2502.20423 (2025): Pareto/entropic optimality front for risk-sensitive planning. |
| 34 | `"Convex Spaces I" OR "0903.5522" "Tobias Fritz" "cancellative" OR "semilattice"` | Verified Fritz (2009, arXiv:0903.5522): geometric vs. combinatorial convex spaces (semilattices). |

*(34 total queries executed on 2026-12-24; 33 returned summaries, 1 `site:openreview.net` query returned an empty summary and was re-run successfully as Query 30.)*

---

## 4. Limitations

Web search cannot exclude private working drafts, unindexed manuscripts under double-blind review, unpublished theses, or non-indexed seminar notes. Inspection of late-2026 preprints relied on indexed summaries and metadata rather than full-text inspection outside the sources already bundled with `question.json`. This audit therefore records that **no matching prior complete resolution of FRL-177 was located as of December 24, 2026**, pending independent human peer review and priority confirmation.
