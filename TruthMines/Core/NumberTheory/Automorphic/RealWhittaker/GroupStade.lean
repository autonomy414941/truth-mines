module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.QuotientHaarUniqueness
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.EqualGroupStade
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.AdjacentGroupStade
/-! # Stade's archimedean zeta integral on the real general linear groups

The Haar measure on the actual left-unipotent quotient is fixed by the Weil
integration formula. The class-one sections arise from the native Jacquet
integrals and their joint entire continuation, not supplied Whittaker data.
Equal and adjacent rank fields both use opposite generic characters, while
only the equal-rank field carries the Gaussian Schwartz test. -/
@[expose] public noncomputable section
open MeasureTheory
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false

/-- The two actual quotient integrals in Theorem 2.2 of Ishii--Stade.
The native Jacquet realizations are `realWhittaker_entire_continuation` together with
`oppositeWhittaker_chamber` and `oppositeWhittaker_entire`; `realUnipotentQuotientHaar_unique` and
`realUnipotentQuotientHaar_rightTranslation` establish the measure convention.
The gamma product is meromorphic on the full Mellin plane; convergence
of the original integrals is asserted in the pairwise positive range. -/
theorem realGroupStade :
    (∀{n:ℕ}(a b:Fin (n+1)→ℂ),Meromorphic (realRankinFactor a b) ∧
      ∀s:ℂ,pairPositive a b s→Integrable (equalZetaQuotient a b s) (realUnipotentQuotientHaar (n+1)) ∧
        Integrable (equalRankKernel giventalWhittaker a b s) ∧
        (∫q,equalZetaQuotient a b s q ∂realUnipotentQuotientHaar (n+1))=
          2^(n+1)*(∫t,equalRankKernel giventalWhittaker a b s t) ∧
        (∫q,equalZetaQuotient a b s q ∂realUnipotentQuotientHaar (n+1))=realRankinFactor a b s) ∧
    (∀{n:ℕ}(a:Fin (n+1)→ℂ)(b:Fin n→ℂ),Meromorphic (realRankinFactor a b) ∧
      ∀s:ℂ,pairPositive a b s→Integrable (adjacentZetaQuotient a b s) (realUnipotentQuotientHaar n) ∧
        Integrable (adjacentRankKernel giventalWhittaker a b s) ∧
        (∫q,adjacentZetaQuotient a b s q ∂realUnipotentQuotientHaar (n))=
          2^(n)*(∫t,adjacentRankKernel giventalWhittaker a b s t) ∧
        (∫q,adjacentZetaQuotient a b s q ∂realUnipotentQuotientHaar n)=realRankinFactor a b s):=
  ⟨fun a b=>⟨realRankinFactor_meromorphic a b,equalRankGroupStade a b⟩,
   fun a b=>⟨realRankinFactor_meromorphic a b,adjacentRankGroupStade a b⟩⟩

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
