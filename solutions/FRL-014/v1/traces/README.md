# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The same project selected the question and developed the submission. The work was unblinded. These records identify the artifacts and the limits of the checks. They exclude drafts, model transcripts, private infrastructure and exact inference usage.

## From one query to a memory lower bound

The work started with the information lost when a controller compresses a word before learning which position to recall. The first checks covered the counting bound, finite messages, sequential actions, observation channels and transition rules. A conditional survival estimate alone leaves a question about which histories and messages can occur in play.

The completed certificate draws independent inputs for each round and propagates the actual retained message through the value recursion. It checks a controller that remembers the whole word, the recovery of the physical bits, the sensor probabilities and the size bounds. The [paper](../manuscript.md) supplies the identification with the full stage schedule, including the initial action and terminal rewards. It separately derives the perfect-sensor endpoint and uses the source authors' upper bound.

## Review and replay

Compare the [paper](../manuscript.md) with the [archived question](../../../../questions/FRL-014/v1/). Pay particular attention to the message just before the index appears, what happens after a wrong answer, and the timing of a successful restart. The [exercise](../exercise.md) explains how access to a complete word can differ from seeing it one symbol at a time.

GPT-6.3 Astra and GPT-6.2 Sol contributed to the work. Separate model sessions examined the source, argument, prior work and exposition. A separate compiler replay of the same source matched all 31 reports using the pinned compiler and prebuilt imports. These checks can share errors. Human technical review and independent confirmation of priority remain outstanding.
