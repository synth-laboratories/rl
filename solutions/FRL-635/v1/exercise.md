# Which missing row changes the answer?

An oracle has five rows. A query assigns a score to each row. The oracle returns the highest score. For this exercise assume that equal scores give the same reply. A deterministic learner chooses a first query, reads the reply, then chooses a second query. Before play one uniformly random row is removed.

1. Couple the two rounds with a run on all five rows. Prove that the chance of any change in the replies is at most $2/5$.
2. Give an example attaining the bound with an adaptive second query.
3. Suppose the same two rows are tied for first place on both queries of the full run. What is the chance of a change?
4. Could a learner infer that a row has been removed if it was also told the actual table size?

## Answer key

1. In the full run choose one maximizing row on each query. If neither chosen row is removed, the first maximum survives. The same second query is therefore asked and the second maximum also survives. At most two removed indices can affect the transcript.
2. Name the rows $1$ through $5$. Use score $i$ for row $i$ on the first query. If the answer is five, use score $-i$ on the second. Otherwise repeat the first query. Removing row five changes the first answer and removing row one changes the second. No other deletion matters.
3. Zero. At least one of the two maximizers remains on both queries.
4. Yes. The comparison requires a fixed decision rule with the same side information. In the proof of Theorem 7 the extra row belongs to an auxiliary run, and the learner receives the same nominal advice in both runs.
