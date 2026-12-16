Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives sharp minimum abelian realization dimensions and a first-correspondence projection obstruction for a primitive sextic example.

## Latest checkpoint

For stable multiplicity-one rank 2n with n at least four, full signed permutation group, and arbitrary finite height, the dimension minimum for one abelian H^2 is exactly n+1 or 2n. It is n+1 precisely when the full-axis shift sqrt(q) times a normalized K3 root is a Weil integer of Honda–Tate index one after finite extension; otherwise it is 2n. This includes 2n in the ordinary case and n+1 at even maximal height.

The lower bound in the gap uses an equivariant projection of the rational abelian weight space onto the standard signed K3 subrepresentation. With fewer than 2n abelian dimensions, every nonzero projected weight is axial, since any other orbit has at least 4n weights; there is one such orbit of multiplicity one. Exterior-square occurrences force one axial and one neutral projected weight, with axial coefficient one. The unique axial lifts define an equivariant section. Its difference from the K3 subrepresentation must vanish, since the kernel has dimension less than n. Thus the original abelian weights are the actual axial roots together with a scalar normalized root. The upper bound 2n uses half-axis weights, whose local Honda–Tate denominators are at most two; this ensures each root occurs at least twice in dimension 2n, and its square gives the required exterior-square eigenvalue.

The draft was updated with the proof and the static submission gate passed. These are only spectral realizations. The first algebraic correspondence and all higher projection degrees remain open.
