# Reading and checking a record

The library is a selective, AI-assisted literature review. Identifiers denote questions. A revision records a change to the question or its evidence. When a record is unchanged, its JSON retains the edition in which that revision appeared. Current downloads label that same record with the current edition. An open label means the review located no matching resolution as of the edition date. A conjecture also has an answer proposed by the authors.

A published solution links to the authors’ paper and specifies the unit of cost and the assumptions that matter. This archive summarizes the argument and cites the theorem. It makes no claim to a new proof, independent formal verification or a model score. Git timestamps record archive changes. The research dates in the records refer to the cited work.

## Reproduce the integrity check

At the root of a checkout, run the following command on macOS or a system with shasum installed.

~~~sh
shasum -a 256 -c SHA256SUMS
~~~

The manifest covers each tracked file other than itself. Individual JSON records contain the SHA-256 digests and links for the exact PDFs reviewed. PDF pages start at one. The original sources and their rights stay with their authors and publishers. This repository distributes editorial summaries, equations and citations.
