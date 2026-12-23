# Spectral gap amplification for finite open spin chains

Import `TruthMines.Core.OperatorTheory.ManyBody.Detectability.Amplification`.

The entry point is
`TruthMines.Core.OperatorTheory.ManyBody.Detectability.finite_chain_spectral_gap_amplification`.
It proves [Anshu–Arad–Vidick (2016), Theorem 1 and Equation (8)](https://doi.org/10.1103/PhysRevB.93.205142)
for finite open chains. There is one orthogonal penalty projector for each
physical nearest-neighbor bond. These are the existing `SpinOp` operators
with exact `SupportedOn` support in the genuine tensor factors. The input gap
means $\gamma(1-G)\le H$ in matrix order, where `finiteChainGround`
constructs the orthogonal projector $G$ onto the fine kernel. The
`finiteChainGround_projection` and `finiteChainGround_fixed_iff` theorems
give those properties directly on the finite family.

The theorem proves this kernel-relative bound even when the kernel is
zero. In the frustration-free case of the paper there is a nonzero vector
with zero fine energy; the kernel equivalence makes it a coarse ground
state as well. Only in that case is this a bound on the physical gap above
a common zero-energy ground space.

For every even width $r=2q\ge2$, take the genuine windows starting at
$0,q,2q,\ldots$, truncating at the right endpoint. Each new penalty is the
complement of the simultaneous ground projector of the fine terms internal
to its window. The `finiteCoarseTerm_local` theorem verifies that every
penalty is a supported projector on at most $r$ sites. The coarse
Hamiltonian has precisely the kernel of $H$ and
satisfies
$$
\bar H\;\ge\;
\left(\tfrac14-\exp\left[-\tfrac12(r-4)\sqrt{\gamma/2}\right]\right)(1-G).
$$
The paper leaves the right endpoint implicit. Here every nonempty clipped
right window is retained. For $n=7$ and $q=3$, the zero-based windows are
$\{0,\ldots,5\}$, $\{3,\ldots,6\}$, and $\{6\}$. The middle clipped
window retains its three internal bonds; the singleton contributes zero.
For $n=8$ with the same half-width, the last window $\{6,7\}$ has a bond
and is not dropped. Neither example includes an auxiliary left prefix.
This convention covers both even and odd chain lengths and requires no
translation invariance or fixed local dimension.

The fine detectability pass has an energy-drop estimate on the native
matrices. Spatial cancellation inserts a normalized Chebyshev polynomial
of degree $\lfloor r/4\rfloor$ into the coarse pass. The two seam sets have
separation $q$; at maximal depth for even $q$ the outside parity layer does
not seed a seam. The polynomial estimate uses Mathlib functional calculus
and the spectrum of the compressed fine pass. The left auxiliary prefix
from the shifted partition can be used in the cancellation proof but is not
a term in the coarse Hamiltonian: its projector is absorbed by the first
actual window. The converse estimate is then applied to the two actual
coarse layers.

[Cslib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/DetectabilityLemma.html)
formalizes the abstract energy-drop and converse bounds, and
[QICLean](https://sirui-lu.com/QICLean/blueprint/) treats regional replacement
and collapsed layers (section 22.66). This module's headline is the spatial,
overlapping-window exponential gap bound. It does not provide a competing
generic detectability-lemma API, claim a new mathematical result, or claim
higher-dimensional gap amplification.
