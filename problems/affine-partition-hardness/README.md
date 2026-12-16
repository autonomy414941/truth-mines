# Minimum disjoint binary affine partition

Status: open for external review. See [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). Prior OR–AND–MOD minimization allows overlap; this problem requires disjoint blocks.

Latest outcome: Lean checks the deterministic sparse allocator, including existence of a legal bounded palette value, persistence of completed nonzero XOR constraints, and a cubic upper bound on each bucket from coordinate occurrence frequency at most three. The combined theorem applies to an emitter with an exact preceding support and final-coordinate record. The specialized 962-example checker and the written sparse-encoding proof remain in the draft. Static gate and local kernel audit passed, head 81557e42.

Remaining: instantiate the generic sparse guarantee with the exact XOR-support emitter and join it to the existing end-to-end graph-to-table theorem. The linked complete Lean theorem still gives quartic output length; the cubic end-to-end bound remains a written result. No general circuit claim.
