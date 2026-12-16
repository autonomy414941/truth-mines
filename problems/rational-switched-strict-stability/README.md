# Decidability of strict stability under arbitrary switching

Status: open

**Question.** Is there a decision procedure for uniform exponential decay of all products from a finite family of rational matrices of common dimension, equivalently joint spectral radius < 1?

**Prior art (source inspection).** [Blondel and Tsitsiklis](https://www.mit.edu/~JNT/Papers/J081-00-vb-products.pdf) show undecidability at ≤ 1, which has a different boundary. [Du](https://hexagonmath.org/2612.02259v1) proposes rational matrices with radius 1 attained by no periodic word, using paperfolding and degree filters. Du explicitly leaves strict stability open. [OP-00162](https://clopen.solutions/OP-00162/) tracks restricted cases. No duplicate found in active notes, recent PRs, the 41 statements, or openai/math.

**Strategy (unverified).** Engineer a rational family at radius one forcing hierarchical symbolic clocks. Combine clocks asynchronously via finite control and tensor products to test nontermination. Need uniform losses on every product if no infinite computation exists. Investigate small-parameter coefficient elimination and transfer of local defects through dyadic levels, with the Alpöge–Anonymous–Claude auxiliary-polynomial and uniform approximation arguments as models. No reliance on an unchecked boundary theorem for a submission.
