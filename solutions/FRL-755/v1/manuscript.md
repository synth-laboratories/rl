# A finite obstruction to pooling linear rankings

**FRL-755 · Research manuscript · Human review pending**

**No.** Pareto optimality, pairwise majority consistency and ranking separability are incompatible on a single 42-dimensional linear domain with 146 alternatives. At most 273 ballots suffice. The proof even allows the rule to see the order in which the votes arrive. For the variant that only asks about a strict majority’s first choice, **yes**. A two-stage counting rule works in polynomial time.

## The question

Ge, Halpern, Micha, Procaccia, Shapira, Vorobeychik and Wu study strict rankings of finitely many feature vectors by one linear functional. Each voter supplies a feasible ranking and the collective ranking must be feasible too. In their [November 2024 version](https://arxiv.org/pdf/2405.14758v2), Definitions 2.1, 2.2, 4.1 and C.1 specify the following requirements.

* **Pareto optimality (PO).** Every unanimous comparison survives.
* **Pairwise majority consistency (PMC).** Whenever every pair has a strict majority and all these comparisons together describe a feasible ranking, return that ranking.
* **Ranking separability.** If two profiles receive the same complete ranking, their concatenation receives it as well.
* **Majority consistency (MC).** If more than half the voters place an alternative first, the output places it first.

Their §5 and Appendix C examine tradeoffs among these axioms for particular rules. The precise universal three-axiom question answered here is the FrontierRL formulation of this research direction. The authors already give a rule satisfying PO and PMC. We use the extra pooling requirement.

## A linear domain that forces a complete row

Take a six-by-six array of real parameters \(x_{ik}\) and six more parameters \(u_i\). Write \(t=\sum_i u_i\). Make one pair of alternatives for each of the following 73 linear forms \(f\).

\[
 t,\qquad x_{ik}-u_i,\qquad x_{ik}\quad(1\le i,k\le 6).
\]

Give each pair a distinct integer index \(b\) from 0 to 72. Its two scores are \(16bt\) and \(16bt+f\). Their coefficient vectors are the fixed features. A positive comparison means that the second score exceeds the first. In the standard part of the domain, all comparisons across different pairs follow the index, the first 37 comparisons are positive, and the last 36 record a binary matrix of signs.

Exactly the matrices with at least one all-positive row are possible in this part. Indeed, \(t>0\) forces some \(u_i>0\). Every \(x_{ik}\) in that row exceeds \(u_i\). Conversely, choose any all-positive row \(i\). Put \(u_i=11\) and every other \(u_j=-2\). Set \(x_{jk}=12\) on positive entries and \(-1\) elsewhere. Then \(t=1\) and each form is nonzero and lies between \(-1\) and \(14\). The blocks are strictly separated. This also proves that no comparisons have been left unspecified.

A **standard vote** is any ranking in this part. A profile of standard votes forces a standard output by PO. We write \(z_i\) for the standard ranking positive on exactly row \(i\). Reversing any feasible ranking is feasible by negating the parameters. The proof uses reversed ballots as well as standard ones.

**Bridge to the formal model.** Lean represents a strict ballot by any regular weight vector that produces it. The sign of each within-block comparison and each cross-block comparison with increasing index determines the whole ranking. Conversely, any rule on feasible rankings would induce a rule on these lists of weights by reading their rankings and returning a representative of the output ranking. Projection to rankings commutes with list concatenation. All three axioms are expressed in signs, so this lift preserves them. On lists outside the size bound choose arbitrary outputs. The contradiction below even allows dependence on the particular weight representatives inside that bound.

## A pair of votes can adjust one whole row

Use signed margins, counting supporters minus opponents. One vote with every entry positive and the reverse of a vote positive on every row except \(i\) contribute \(+2\) throughout row \(i\) and zero to every other comparison. Both rankings are feasible by the construction. Denote this two-vote list by \(B_i\). Its comparisons outside the array cancel, including comparisons across different blocks.

**Lemma.** On any nonempty standard profile \(P\) with every array margin at most \(-2\), a rule meeting the three axioms must choose some \(z_i\), provided the auxiliary profiles below are in its domain.

*Proof.* Let \(s\) be the actual output. It is standard and contains a complete positive row \(i\). Form \(A\) from one ballot \(s\) followed by \(|P|\) copies of \(B_i\). Its strict majority ranking is \(s\), so PMC returns \(s\) on \(A\). Separability requires the same output on \(P+A\). On that profile the margin of each entry in row \(i\) is at least \(-|P|+1+2|P|>0\). Every other array margin is at most \(-2+1<0\). All the fixed comparisons keep their standard direction. PMC now forces \(z_i\). Thus \(s=z_i\). ∎

## Two ways to pool one ordered list

1. Form \(P\) with 13 copies of each \(z_r\), giving 78 votes and margin \(-52\) on every entry. Let the output on \(P\) be \(z_i\).
2. For each column \(k\), form \(Q_k\). For each of the five rows \(r\ne i\), use five \(z_r\) votes and four votes that add to \(z_r\) all entries of row \(i\) except column \(k\). Each profile has 45 votes. Its margins are \(-27\) on all rows \(r\ne i\), \(-45\) at \((i,k)\), and \(-5\) elsewhere in row \(i\).
3. The lemma forces an output consisting of exactly one row. Unanimity at \((i,k)\) excludes row \(i\). Six choices of \(k\) and only five available rows give different \(k,\ell\) with the same output \(z_j\), where \(j\ne i\). Write \(Q=Q_k+Q_\ell\). Separability gives \(z_j\) on \(Q\).
4. Put a list \(C\) between \(P\) and \(Q\). It consists of one \(z_i\) vote, 25 copies of \(B_i\), and 27 copies of \(B_j\). It has 105 ballots. All its fixed margins are \(+1\) in the standard direction.

The array margins are as follows.

| Profile | Row \(i\), columns \(k,\ell\) | Rest of row \(i\) | Row \(j\) | Other rows |
| --- | ---: | ---: | ---: | ---: |
| \(P\) | −52 | −52 | −52 | −52 |
| \(Q\) | −50 | −10 | −54 | −54 |
| \(C\) | +51 | +51 | +53 | −1 |
| \(P+C\) | −1 | −1 | +1 | −53 |
| \(C+Q\) | +1 | +41 | −1 | −55 |

Hence \(P+C\) has feasible strict majority \(z_j\) and \(C+Q\) has feasible strict majority \(z_i\). All comparisons outside the array are strict in the standard direction on both lists. PMC and separability applied to \(P+(C+Q)\) give \(z_i\). Applied to \((P+C)+Q\) they give \(z_j\). The two lists are identical and the rankings disagree. This proves impossibility.

The longest final list has \(78+105+90=273\) ballots. The lemma is used only at sizes 78 and 45 and visits at most \(3\cdot78+1=235\) ballots. The contradiction therefore also rules out a rule defined only through size 273 with pooling required whenever the combined list fits. The domain can be extended to any dimension at least 42 by adding zero features. The result refutes universal existence over dimensions. It leaves the smallest possible dimension and number of alternatives undetermined.

## If a strict majority only needs its first choice

First choose the alternative with the most first-place votes, resolving ties by a fixed order. Among ballots with that alternative first, choose the most frequent complete ranking, again using a fixed order in ties. Return that ranking.

Every returned ranking occurs on a ballot. This gives feasibility and PO. A strict first-place majority wins the first step. If two profiles return the same ranking, they select the same first-place winner. Each first-step count advantage adds, and the tie priority stays fixed. Conditional on that winner, the same addition argument applies to counts of whole rankings. Hence the pooled output is unchanged. Sorting the observed ballots lexicographically and counting equal runs takes polynomial time in their input length. This implements the MC variant without enumerating the feasible rankings.

## Implication for preference learning

A fixed linear reward class can realize each voter’s strict ranking, yet no deterministic aggregation rule can simultaneously preserve unanimous pairwise preferences, implement all feasible strict majorities and pool batches that produced identical rankings. This concerns the collective decision even if all comparisons are noiseless and a perfect optimization oracle is available. It puts no restriction on procedures allowed to abstain, change features at aggregation time or output distributions over rankings.
