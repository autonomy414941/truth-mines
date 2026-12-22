import CasselsPAdicBarInvariantValueScratch
import CasselsUnramifiedStageTransitionScratch

open CategoryTheory Rep groupCohomology
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedRelativeInvariantScratch
open CasselsUnramifiedStageTransitionScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsPAdicLiftBarOrderScratch
open CasselsPAdicBarInvariantValueScratch CasselsBarH2InvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicInvariantChoicesScratch

section Uniformizer

variable {B : Type} [NormedField B] [IsUltrametricDist B]
variable [IsDiscreteValuationRing (integers B)]

theorem uniformizer_norm_eq {π τ : integers B} (hπ : Irreducible π) (hτ : Irreducible τ) :
    ‖(π : B)‖ = ‖(τ : B)‖ := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_irreducible (integers B) hπ hτ
  have hn : ‖((u : integers B) : B)‖ = 1 := isUnit_iff_norm.1 u.isUnit
  have he := congrArg (fun x : integers B => ‖(x : B)‖) hu
  change ‖(π : B) * ((u : integers B) : B)‖ = ‖(τ : B)‖ at he
  simpa only [norm_mul,hn,mul_one] using he

theorem normalizedOrder_independentUniformizer {π τ : integers B}
    (hπ : Irreducible π) (hτ : Irreducible τ) (a : Bˣ) :
    normalizedOrder π hπ a = normalizedOrder τ hτ a := by
  apply normalizedOrder_eq_of_norm π hπ
  rw [uniformizer_norm_eq hπ hτ]
  exact normalizedOrder_spec τ hτ a

end Uniformizer

private theorem barH2Invariant_congr {G : Type} [Group G] (A : Rep ℤ G)
    (g k : G) (h : g = k) (n : ℕ) [NeZero n] (hg : g^n = 1) (hk : k^n = 1)
    (v w : A →+ ℤ) (hvw : v = w)
    (hv : ∀ s x, v (A.ρ s x) = v x) (hw : ∀ s x, w (A.ρ s x) = w x) :
    barH2Invariant A g n hg v hv = barH2Invariant A k n hk w hw := by
  subst k
  subst w
  rfl

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F] [Finite (res F)]
variable (R : RStage p) [Finite R]

omit [Finite (res F)] in
theorem liftBarOrder_independentUniformizer (π τ : integers F)
    (hπ : Irreducible π) (hτ : Irreducible τ) :
    liftBarOrder p F R π hπ = liftBarOrder p F R τ hτ := by
  let := liftStageDVR p F R
  apply AddMonoidHom.ext
  intro a
  exact normalizedOrder_independentUniformizer (liftUniformizer_irreducible p F R π hπ)
    (liftUniformizer_irreducible p F R τ hτ) a.toMul

/-- At each true unramified stage both choices drop out of the
cohomological invariant: the uniformizer and the absolute Frobenius lift. -/
theorem liftBarInvariant_independent (π τ : integers F)
    (hπ : Irreducible π) (hτ : Irreducible τ) (s t : F.fixingSubgroup)
    (hs : IsGeoFrob s.val (localResCard F)) (ht : IsGeoFrob t.val (localResCard F)) :
    liftBarInvariant p F R π hπ s = liftBarInvariant p F R τ hτ t := by
  let n := liftDegree p F R
  let : NeZero n := ⟨(liftDegree_pos p F R).ne'⟩
  exact barH2Invariant_congr (liftUnitRep p F R)
    (arithmeticLiftGenerator p F R s) (arithmeticLiftGenerator p F R t)
    (arithmeticLiftGenerator_independent p F s t hs ht) n
    (liftArithmeticGenerator_pow p F R s) (liftArithmeticGenerator_pow p F R t)
    (liftBarOrder p F R π hπ) (liftBarOrder p F R τ hτ)
    (liftBarOrder_independentUniformizer p F R π τ hπ hτ)
    (liftBarOrder_invariant p F R π hπ) (liftBarOrder_invariant p F R τ hτ)

#print axioms liftBarInvariant_independent

end CasselsPAdicInvariantChoicesScratch
