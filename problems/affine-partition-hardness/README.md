# Minimum disjoint binary affine partition

Status: open

Latest outcome: Lean now proves that every input coordinate occurs in at most three graph points (its unit label and up to two vertex labels), and specializes exact pair and quartet XOR preservation to the graph point list. The bounded numeric basis assignment and its exact support property are checked with standard axioms only at draft PR #540 head bd5f5103. Submission gate passed.

Remaining: identify evaluation of original XOR support with XOR of the numeric point images, transfer to fixed-width bitlists, and connect to the table and geometry. The complete graph-to-table Lean theorem remains quartic; the cubic theorem is still a written proof. No unrestricted circuit lower bound is claimed.
