# The double centralizer theorem

Let A be a finite central simple algebra over an arbitrary field K,
and B a simple subalgebra of A. Write C for the ordinary centralizer
of B in A, using the native `Subalgebra.centralizer`. Then C is
simple, dim_K(B) dim_K(C) = dim_K(A), and the centralizer of C in A
is B. No centrality or separability hypothesis on B is made.

The proof uses the genuine embedding bimodule of A for B ⊗ Aᵐᵒᵖ.
The existing tensor-simplicity theorem makes this scalar algebra
simple, even if the center of B is larger than K. A bimodule
endomorphism is left multiplication by its value at 1; commuting with
the B-action identifies this value exactly with C. The regular module
of a simple finite algebra and any nonzero finite module decompose
as sums of one common simple ideal. The native matrix endomorphism
algebra equivalences then establish simplicity of the commutant and
the dimension product formula. Applying the formula again to C and
using inclusion proves the double centralizer assertion.

* `SimpleModuleCommutant.lean`: the endomorphism algebra of any nonzero
  finite module over a finite-dimensional simple algebra is simple,
  and the product of the algebra and endomorphism dimensions equals
  the square of the module dimension.
* `DoubleCentralizer.lean`: `centralizerEndEquiv`, `centralizer_theorem`
  establish the actual centralizer identification and all three parts
  of the theorem.
* `CentralizerConsequences.lean`: `centers_of_centralizers`,
  `centralizer_isCentral`, `centralizerTensorEquiv` (the actual product
  map B ⊗ C ≃ₐ[K] A when B is central), and the two equivalences
  `square_finrank_iff_selfCentralizer` and
  `selfCentralizer_iff_maximalCommutative`. The latter identify the
  square dimension, self-centralizer, and maximal commutative
  subalgebra conditions for a commutative simple subalgebra, hence
  for every embedded field extension. Maximal commutativity is with
  respect to actual commutative subalgebras of A.

References: [Stacks Project, Theorem 11.7.1 (074T)](https://stacks.math.columbia.edu/tag/074T),
[Lemma 11.7.2 (074U)](https://stacks.math.columbia.edu/tag/074U),
and [Lemma 11.7.3 (074V)](https://stacks.math.columbia.edu/tag/074V);
Knapp, *Advanced Algebra*, second edition,
[Theorem 2.43](https://www.math.stonybrook.edu/~aknapp/download/a2-alg-coverandinside.pdf#page=145).

No external dependency is added. The construction uses native
`EmbeddingBimodule`, Mathlib's isotypic module theorem, the native
centralizer of a subalgebra, and the existing Core tensor-simplicity
results.
