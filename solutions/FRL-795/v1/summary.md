# Replay can favor a learner that sees order

On one-state tasks with hidden boundaries, the latest reward in a mixed replay buffer identifies the current task. A flattened ReLU network trained on that buffer can use the reward's position. An attention stack without positions sees the same multiset for opposite tasks. Under the stated conditions on task length, flip density and prediction movement, the trained ReLU network has strictly smaller time-averaged error on the same sequence.

A separate shift experiment makes the loss of trainability explicit. After learning the first task family, the attention head takes a growing amount of gradient exposure for a fixed improvement on a four-state process. A fresh head needs bounded exposure under the same learning-rate schedule. The manuscript also gives an exact trade-off between allowed prediction movement and tracking error.

These examples refute a universal architecture ranking under the stated FIFO protocol. Task structure and the information available in the context determine which comparison applies.

[Original question](../../../questions/FRL-795/v1/question.json)
