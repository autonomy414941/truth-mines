# Overlap decomposition of local Hamiltonian dynamics

**Foundation track:** quantum-many-body-info, k-local Hamiltonian locality.

[physical_overlap_decomposition](../OverlapDecomposition.lean) proves the
finite-volume overlap decomposition of
[Haah, Hastings, Kothari and Low, Lemma 6 / Eq. (6)](https://arxiv.org/pdf/1801.03922#page=9)
for time-dependent nearest-neighbor spin interactions. The four
propagators solve the actual Schrödinger equations of the restricted
Hamiltonians; each is supported on its stated block.

Let \(R\) be a lower bound on the distance between \(A\) and \(C\), let
\(T=t-s\geq0\), let \(D\) bound the graph degree, and let \(J_0\) bound
the per-site interaction strength. Write \(b(r)\) for the sum of
\(\|\Phi_Z(r)\|\) over the supports crossing \(AB|C\). The norm of
\(U_{AB}(t,s)U_B(t,s)^\dagger U_{BC}(t,s)-U_{ABC}(t,s)\) is at most
\[
 \left[2+(D+1)J_0T\,e^{24eJ_0DT}\right]e^{2-R}
                 \int_s^t b(r)\,dr.
\]
The constants do not depend on the number of sites. In the static case,
the integral is \(T\,b\); for fixed time this is the boundary-only
\(O(e^{-R})\,b\) form of Eq. (6).

## Proof

1. [Regions.lean](Regions.lean) connects the physical region-restricted
   interactions to the internal Hamiltonians and splits the source
   boundary budget into the surviving \(B|C\) terms and the direct
   \(A\)-\(C\) terms. The generator identity uses
   \(H_{ABC}-H_{AB}-(H_{BC}-H_B)\), so no zero-site scalar assumption is
   needed.
2. [Evolution.lean](Evolution.lean) differentiates the actual relative
   propagator and the product of the three local propagators. The
   fixed-final-time relative path uses adjoints of propagators whose
   first argument varies, by the proved time reciprocity. It fixes terms
   wholly in \(C\) by actual disjoint tensor support.
3. [Spatial.lean](Spatial.lean) and [Quantitative.lean](Quantitative.lean)
   interchange the sums over terms and sites in the Lieb–Robinson
   estimate. The row bound \(6\) cancels the \(2/12\) coefficient, leaving
   the per-site budget rather than a bulk-size factor. For \(R>2\) the
   direct terms vanish and the nonzero left and right supports are
   separated by \(R-2\); for \(R\leq2\) the elementary boundary-norm
   estimate gives the bound. Integrating the generator difference
   finishes the comparison.

[Qatlib's overlap patching](https://github.com/quantum-atlas-ai/qatlib/blob/main/Qatlib/Papers/LatticeHam18/MainResults/LatticeSimulation/OverlapPatching.lean)
proves a static conditional bound assuming the interaction-picture
comparison and commutation. Here both are consequences of the physical
hypotheses, with the standard time-dependent propagator and explicit
spatial decay.
