# Minimum disjoint binary affine partition

Status: open for external review. See [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The related OR–AND–MOD theorem allows overlap; the present model is minimum disjoint partition.

Latest outcome: specialized deterministic compression reduces the explicit truth table from quartic to cubic size in the number of encoded points. Each graph coordinate is present in at most three points; sorting constraints by the last active coordinate yields at most three times the number of pairs and quartets containing one fixed point. Assigning the coordinate image to avoid the corresponding finite list completes the proof. The independent implementation preserved every quartet relation in 962 finite graph examples, also with Python optimization. Static submission check passed; draft head 0003bdf2. The Lean theorem still uses the earlier quartic bound, while the strengthened cubic bound is a written proof.

Remaining: external review of the exact disjoint complexity result and whether to kernel-formalize the sparse cubic refinement. No result on general Boolean circuits is asserted.
