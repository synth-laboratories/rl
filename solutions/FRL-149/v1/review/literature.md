# Search record and limits

The 2026 Skalse and Abate journal version was not read in full. The blocked ACM PDF was not read in full either. The following chronological notes distinguish initial metadata screening from later full-text comparisons. Priority remains unestablished.

# FRL-149 literature search

## Scope and bottom line

Live index searches looked for Skalse and Abate's paper and later work potentially answering the stationary-reward realizability question in `manuscript.md`. The indexed citation list and focused title/abstract searches did not identify a demonstrable later answer to its equation (1), universal-slice classification, or discount-window characterization. **This is not a priority or novelty determination:** citing works were screened by indexed metadata/abstracts, not exhaustively checked theorem by theorem in their full texts. The search was made against the live services in this run; their records include material indexed through late 2026, so this report does not assume an earlier cutoff.

## Source and baseline

- Skalse and Abate, *Partial Identifiability in Inverse Reinforcement Learning for Agents with Non-Exponential Discounting*, [arXiv:2412.11155v1](https://arxiv.org/abs/2412.11155v1), 15 December 2024; [AAAI 39(26), 27636–27643 (2025)](https://doi.org/10.1609/aaai.v39i26.34977). The arXiv API returned one version. [OpenAlex work record](https://openalex.org/W4409361645) merges the preprint and publication.
- `manuscript.md` already identifies the preprint appendix's resolute ambiguity condition and stationary-reward obstruction, and distinguishes these from its proposed realizability test. This search did not independently verify every paper-location or mathematical comparison in that file.

## Actual queries and coverage

1. [arXiv API, id_list=2412.11155](https://export.arxiv.org/api/query?id_list=2412.11155): HTTP 200; one record, v1.
2. [OpenAlex DOI lookup](https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2412.11155): HTTP 200; matched AAAI DOI and arXiv identifier; citation count 5.
3. [OpenAlex citing works, cites:W4409361645, per-page=100](https://api.openalex.org/works?filter=cites%3AW4409361645&per-page=100): HTTP 200; count 5, all five returned on the first page. Titles and indexed abstract metadata were screened; see below.
4. OpenAlex searches, first 10 results each: [`"resolute" "non-exponential" "reward"`](https://api.openalex.org/works?search=%22resolute%22%20%22non-exponential%22%20%22reward%22&per-page=10), 3 results (the source and two apparently unrelated works); [`"non-exponential discounting" "inverse reinforcement learning"`](https://api.openalex.org/works?search=%22non-exponential%20discounting%22%20%22inverse%20reinforcement%20learning%22&per-page=10), 23 results (first 10 screened). Searches for `resolute policy non-exponential discounting reward identifiability` and `inverse reinforcement learning non exponential discounting resolute reward` were also run, first 15 results each; broad ranking contained substantial noise.
5. [Crossref bibliographic query, `Skalse Abate resolute reward ambiguity`, rows=5](https://api.crossref.org/works?query.bibliographic=Skalse%20Abate%20resolute%20reward%20ambiguity&rows=5): HTTP 200; broad noisy ranking included the source and a 2026 Skalse–Abate article, [*Partial identifiability and misspecification in inverse reinforcement learning*](https://doi.org/10.1016/j.artint.2026.104525). Its relevance to the precise resolute question was not established by metadata.
6. Semantic Scholar Graph API lookup `paper/ARXIV:2412.11155`, fields `title,year,citationCount,citations.title,citations.year,citations.url`: HTTP 429, rate limited. No Semantic Scholar citation results were obtained; this is not a negative search result.

## OpenAlex citing works: metadata-level screen

All five are indexed as 2026 works. Citations alone do not establish a solution to FRL-149.

- [*Boltzmann Interaction Models with Gibbs Decision Policies in Multi-Agent Delivery Systems*](https://doi.org/10.1145/3774905.3795854): title indicates multi-agent delivery models; no demonstrated answer to the stationary-reward question.
- [*World Models in Pieces: Structural Certification for General Agents*](https://doi.org/10.48550/arxiv.2606.24842): apparently broader agent-certification subject; no demonstrated answer.
- [*A Tractable Continuous-Time Model for Designing Interventions for Time-Inconsistent Agents*](https://doi.org/10.48550/arxiv.2607.02835): related time inconsistency but a continuous-time intervention setting; no demonstrated equivalence to the finite-DAG inverse problem.
- [*Inverse Reinforcement Learning with State-Dependent Foresight for Human Decision-Making*](https://doi.org/10.48550/arxiv.2611.34351): related inverse learning and horizon modeling; metadata alone does not establish a resolute stationary-reward characterization.
- [*Exact Geometry and Identifiability of Inverse Reachability Specifications in MEC-Free Undiscounted MDPs*](https://doi.org/10.5281/zenodo.25654670): indexed abstract concerns terminal reachability specifications and undiscounted MDPs, rather than the same non-exponential resolute score map; no demonstrated answer.

The focused search also returned [*Reinforcement Learning with Non-Exponential Discounting*](https://doi.org/10.48550/arxiv.2209.13413), a 2022 related antecedent, not a later answer.

## Limits and next check

OpenAlex's citation graph can omit references, merge versions imperfectly, or lag; query ranking and abstract indexing can miss differently worded results. Crossref is bibliographic, not a complete full-text citation search. No Google Scholar, Web of Science, Scopus, or successful Semantic Scholar citation search was performed. The cited works and the 2026 Skalse–Abate article warrant full-text theorem/appendix inspection before any stronger novelty assertion. No submission was made.


# FRL-149 full-text follow-up

## Bottom line

The accessible Zenodo full text studies a different inverse problem; its named results do not appear to be the FRL-149 resolute stationary-reward realizability test. The 2026 Skalse–Abate journal article and ACM paper could not be inspected in their published full texts; an entire linked Skalse–Abate preprint was searched, with the version limitation below. This is not a novelty or priority determination.

## Skalse–Abate 2026

[*Partial identifiability and misspecification in inverse reinforcement learning*](https://doi.org/10.1016/j.artint.2026.104525), Artificial Intelligence 356, 104525. [OpenAlex](https://api.openalex.org/works/https://doi.org/10.1016/j.artint.2026.104525) links it to the submitted-version [arXiv:2411.15951 HTML full text](https://arxiv.org/html/2411.15951) and identifies the journal version as CC BY. The HTML table of contents includes sections 3–7 on partial identifiability, reward transformations, behavioral models and misspecification. A case-insensitive search of the extracted complete HTML text found zero occurrences of `resolute` or `non-exponential` (including a one-character separator). This is evidence against an explicit treatment under those terms in that preprint, not proof that an equivalent theorem is absent. The linked preprint is classified as submitted, not published; the 2026 published text and differences between versions were not examined. OpenAlex's structured full-text endpoint returned 401 (API key required).

## ACM citing work

[*Boltzmann Interaction Models with Gibbs Decision Policies in Multi-Agent Delivery Systems*](https://doi.org/10.1145/3774905.3795854), Companion Proceedings of the ACM Web Conference 2026, pp. 1453–1460. [OpenAlex record](https://api.openalex.org/works/https://doi.org/10.1145/3774905.3795854) lists the 2025 paper among its references and labels the published PDF open access. The [ACM PDF](https://dl.acm.org/doi/pdf/10.1145/3774905.3795854) returned HTTP 403 with a Cloudflare challenge; OpenAlex's full-text XML returned 401. Consequently neither the citation context nor its theorems could be checked; the delivery-system title is only metadata, not evidence ruling out overlap. Obtain the PDF through an authorized accessible copy for full-text comparison.

## Zenodo citing work

Seungwon An, [*Exact Geometry and Identifiability of Inverse Reachability Specifications in MEC-Free Undiscounted MDPs*](https://doi.org/10.5281/zenodo.25654671), December 2026; [PDF](https://zenodo.org/api/records/25654671/files/mdp_inverse_reachability_jmlr.pdf/content), 28 pages. The previously listed DOI ending 25654670 is the concept DOI; 25654671 is the inspected version. The PDF was downloaded and text extracted with PDFKit; relevant theorem statements, introduction, discussion, and citation were inspected, not every proof checked independently.

- Pages 1–2 cite Skalse–Abate 2025 as part of broader prior identifiability work, including non-exponential discounting; the complete reference is on p. 28.
- Page 6, Theorem 1 assumes a finite undiscounted absorbing MDP without nonterminal maximal end components and an observed deterministic stationary policy; it characterizes terminal-payoff vectors rationalizing that policy through harmonic hitting-probability inequalities. Pages 7–8, Theorem 2 concerns unique binary terminal target identification and MEC effects. Pages 9–10, Theorem 3 concerns convergence or divergence of discounted IRL cones as exponential γ approaches 1.
- These are related through inverse identifiability and cone geometry, but their observed-policy/terminal-payoff problem is not the same as FRL-149's all-times resolute score shifts generated by a single stationary reward for an arbitrary discount stream. No matching local test, universal-slice classification, or discount-window result was identified in the inspected statements. A shared special case or logically equivalent reformulation has not been ruled out; no theorem-by-theorem derivability proof was attempted.

## Limits

This is targeted follow-up on three records, not an exhaustive full-text or citation search. The ACM paper and published journal article remain unresolved; the Skalse–Abate result is based on search of a linked submitted version, not a theorem-by-theorem comparison. No submission was made.


# FRL-149: full-text check of three citing arXiv works

## Bottom line

The accessible HTML full texts, including displayed appendices and theorem environments, were retrieved and screened against the local test (1), universal-slice classification, and discount-window analysis in `manuscript.md`. No matching theorem was identified in these three papers. This is a targeted comparison, not an exhaustive proof of non-overlap or of priority. Links below refer to the unversioned HTML served in this run; versions were not independently pinned. Search of literal terms is supporting evidence only, not proof of absence of equivalent results.

## 2606.24842 — World Models in Pieces

[Full text](https://arxiv.org/html/2606.24842), §5 and bibliography item Skalse and Abate (2024). The citation accompanies the observation that behavior can constrain a world model less outside transitions exploited with high capability; Theorem 3.3 concerns failure of bounded goal-conditioning and limitations of model recovery, while Theorem 3.2 concerns structural certification. Appendix Theorems D.4 and E.2 develop these results. These concern transition/world-model inference from goal-conditioned behavior, not a characterization of stationary reward shifts in a finite terminating DAG. No resolute score-map analogue of (1), universal-slice result, or discount-window characterization was found. The HTML contains no literal “resolute” or “stationary reward”; its only “non-exponential” occurrence is in the cited title.

## 2607.02835 — A Tractable Continuous-Time Model for Designing Interventions for Time-Inconsistent Agents

[Full text](https://arxiv.org/html/2607.02835), §2, citation [35]. The paper cites Skalse–Abate alongside reinforcement learning with non-exponential discounting and related identifiability, as a possible future connection to its intervention-design framework. Its model is continuous-time progress toward a goal; Theorem 1 characterizes the agent trajectory, Theorems 3 and 5 characterize behavior in its generalized-hyperbolic setting, and Theorems 7–12 address intervention/reward schedules. These are not the finite-DAG inverse stationary-reward realizability problem. No counterpart to (1), the universal-slice classification, or discount-window geometry was identified. Literal searches found no “resolute” or “stationary reward”. Shared study of non-exponential discounting alone does not establish mathematical equivalence.

## 2611.34351 — Inverse Reinforcement Learning with State-Dependent Foresight for Human Decision-Making

[Full text](https://arxiv.org/html/2611.34351), introduction and bibliography Skalse & Abate (2025). The citation supports the general point that multiple reward/planning-process pairs can generate the same behavior. The paper studies inverse reward inference under state-dependent bounded foresight. Its Proposition 1, “Bounded-support weighting is not discount-rescaling,” says a nonnegative bounded-support weighting kernel with positive initial weight cannot equal a positive rescaling of a geometric discount with factor strictly between zero and one. This is related to discount models, but is not the resolute stationary-reward shift test or the universal-slice/window statements. No matching result was identified; literal searches found no “resolute” or “stationary reward”.

## Method and limits

Retrieved each arXiv HTML with HTTP 200, located the source bibliography entry and its citation links, and screened theorem environments and relevant text including appendices. Automated HTML extraction can omit mathematical or differently expressed equivalences; this check does not verify every proof or establish that none of the results implies a special case after translation. The other two OpenAlex citing works and the separately identified 2026 Skalse–Abate article were not checked here. Citation-index coverage and broader literature limitations from `FRL149-literature.md` remain. No submission made.
