# Does finite-candidate TD InfoNCE fitting recover the true successor measure?

FRL-453 · Revision 1 · Open question · Posed 31 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-453.html)

Successor representations › Successor learning · Finite contrastive critic · Occupancy error

A contrastive critic predicts which states a policy will visit. The published proof replaces a random sum by its expectation. Does convergence survive when each update uses a fixed number of candidates in that sum?

## Formulation

Use finite nonempty sets S and A, a known strictly positive transition kernel P, a fixed stationary policy π, a discount γ in (0,1) and known full-support laws d on S×A and ρ on S. Fix an integer N≥2. For x=(s,a) and Y=(Y₁,…,Y_N), set q_f(x,Y)=exp f(x,Y₁)/Σ_i exp f(x,Y_i). Starting from a real table f₀, choose fₖ₊₁ to maximize the expectation of (1−γ)log q_f(x,Y⁺)+γNq_{fₖ}(x′,Y⁻)log q_f(x,Y⁻) over real tables f. Draw x∼d. Given x, draw Y⁺₁ from P(·|x) and its other N−1 candidates independently from ρ. Draw x′=(s′,a′) using P(·|x) and π(·|s′). Draw all N entries of Y⁻ independently from ρ, independently of x′ given x. Both factors in the second term share Y⁻. Define C_f(y|x)=ρ(y)exp f(x,y)/Σ_z ρ(z)exp f(x,z).

$$
\lim_{k\to\infty}\max_{s,a}\|C_{f_k}(\cdot\mid s,a)-\mu^\pi_\gamma(\cdot\mid s,a)\|_1=0
$$

Let μ^π_γ be the law of the state T steps after taking action a in state s and following π thereafter. Independently draw T from the geometric law on {1,2,…} with success probability 1−γ. Does every instance admit a finite maximizer at each iteration, with the displayed limit for every initial table and every sequence of maximizers? Zheng, Salakhutdinov and Eysenbach flag the proof gap in Section 5. This formulation combines their sampled objective in Equation 10 with exact fitting from Appendix A. We specify full support, unrestricted logits, a supplied reference law ρ, independent candidate draws and weights frozen at the previous table. N stays fixed. Row offsets cancel in C_f.

## What the evidence establishes

- **Zheng et al. · May 2024** · [Appendix A, Equations 13–15 and convergence proof, pp. 16–17, p. 17](<https://proceedings.iclr.cc/paper_files/paper/2024/file/d0528732673f7535f457e8109b0cbf06-Paper-Conference.pdf#page=17>) — Replacing sampled normalizers by exact expectations gives a classifier update whose Bellman map is a contraction and whose unique limit is the discounted occupancy measure.
- **Ma & Collins · Oct 2018** · [Theorems 4.1–4.2, pp. 5–6, p. 5](<https://aclanthology.org/D18-1405.pdf#page=5>) — Under full support and realizability, ordinary ranking noise-contrastive estimation recovers a fixed conditional positive distribution using finitely many negatives, up to a context-dependent logit shift. Its fixed-label model has no recursively reweighted candidate batch.
- **van der Laan & Kallus · 28 Jul 2026** · [Theorem 4.2, with Theorem 4.1 on p. 10, p. 12](<https://arxiv.org/pdf/2607.05375v2#page=12>) — A different fitted method for the marginal state-action occupancy ratio gives population KL contraction and empirical error bounds. It fits a global density ratio, so its normalization does not depend on the shared tuple.
- **Ki et al. · 18 Nov 2026** · [Appendix D.7, Remark 3 and subsequent discussion, p. 30](<https://arxiv.org/pdf/2611.24482v1#page=30>) — Assuming the critic already has the correct density ratio up to a row-specific factor, exact log normalization removes that factor and recovers value ordering. The discussion notes that sampled log normalizers can be biased and noisy.

Changing the shared candidate tuple, varying its size through training, or asking for neural or stochastic-optimizer convergence changes the question.

## Source

Chongyi Zheng, Ruslan Salakhutdinov, Benjamin Eysenbach · [Contrastive Difference Predictive Coding](<https://proceedings.iclr.cc/paper_files/paper/2024/file/d0528732673f7535f457e8109b0cbf06-Paper-Conference.pdf#page=9>) · ICLR 2024 · Section 5, Limitations, with Equation 10 on p. 5 and Appendix A on pp. 16–17, p. 9.

[Original formulation · October 2023 preprint, p. 9](<https://arxiv.org/pdf/2310.20141v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-453) · [All questions](../../../README.md)
