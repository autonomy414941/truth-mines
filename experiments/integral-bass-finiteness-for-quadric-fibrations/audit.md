# Proof review and exact controls

## Manuscript review

An independent Claude Opus reviewer read the proof and requested revisions. The two substantive requests concerned the characteristic-two hypothesis in the Clifford decomposition and the use of derived restriction to a Cartier divisor. The revised proof identifies Auel–Bernardara–Bolognesi's field hypothesis and supplies a direct finite-flat proof in vector rank two. It uses \(Lj^*\) in the self-intersection formula and calculates both Tor functors on coherent sheaves. Further revisions specify the smooth strata for the sextic del Pezzo decomposition, the valuation argument for the norm image, the attribution of rational vanishing, and the cokernel in degree zero. A fresh review of the revision returned **ACCEPT** on all seven points.

## Statement-only rederivation

A blind Claude Opus session recovered the reduction of an arbitrary coefficient algebra to Azumaya algebras on smooth affine curves, the reduced-norm calculation in degree zero, and the Cartier direct summand for the pencil, including a singular base locus. It proposed an alternative geometric route for odd-characteristic quadrics using index-two Severi–Brauer varieties and finite coefficients. It identified why splitting-field transfer alone leaves the torsion at primes dividing the index uncontrolled. Its alternative route did not establish the full coefficient theorem. In the manuscript, integral finite generation comes first from arithmetic homology and homological stability. Transfer is used only for subsequent rational vanishing.

A second focused review received only the Azumaya-order assertion and the names of the arithmetic rank and homological stability theorems. It reconstructed the increasing local rank bound, the extension by the reduced-norm image, stabilization, and passage from stable homology to the homotopy of the simple plus space. It confirmed integral finite generation in positive degrees, including at primes dividing the index. The paper uses the division generic fiber supplied by Morita reduction and needs only the existence of the homology stable range.

## Independent computational replay

A separate Claude Opus session received the local length identity and the pencil retraction to check, without the manuscript or the first verifier. It produced two tests using different models from those of the first verifier. Its original program ran successfully under optimized Python. The version in [independent.py](independent.py) retains its two constructions with expanded names and additional negative controls.

- [verify.py](verify.py) computes the length of a right regular cokernel by elimination over a truncated polynomial ring in 240 quaternion examples. It enumerates 160 pencils of plane conics over the fields of orders 2, 3 and 5, including degenerate input, and checks the incidence count. Its controls detect an incorrect norm multiplicity and an omitted projective fiber weight.
- [independent.py](independent.py) enumerates seven matrix cokernels over the integers modulo 16 and counts the first-column submodules separately. An equivariant Čech monomial calculation checks eight twists of the projective bundle relation and the integral retraction. Five controls detect incorrect length, sign, normal line, base twist or missing outer line.

The verifiers use only integer arithmetic and the Python standard library. They check local identities; the finiteness statements in all degrees follow from the proof.
