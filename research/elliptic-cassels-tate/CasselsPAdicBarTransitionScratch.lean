import CasselsUnramifiedStageTransitionScratch
import CasselsPAdicBarInvariantValueScratch
import CasselsPAdicAbsoluteUnramifiedCoverScratch
import CasselsBarH2InflationScratch

open CategoryTheory Rep groupCohomology IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsUnramifiedStageTransitionScratch CasselsPAdicUnramifiedClassPullbackScratch
open CasselsUnramifiedRelativeInvariantScratch CasselsNativeCyclicBaseChangeScratch
open CasselsPAdicRelativeInflationImagesScratch CasselsPAdicLiftBarOrderScratch
open CasselsPAdicBarInvariantValueScratch CasselsPAdicAbsoluteUnramifiedCoverScratch
open CasselsBarH2InvariantScratch CasselsBarH2InflationScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsH2ActualGaloisTowerScratch CasselsRelativeLocalCharacterScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicBarTransitionScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F]
variable {R S : RStage p} [Finite R] [Finite S] (h : R ≤ S)
variable (π : integers F) (hπ : Irreducible π)

abbrev liftTransitionUnits :
    Additive (relativeResidueLiftStage p F R)ˣ →+ Additive (relativeResidueLiftStage p F S)ˣ :=
  (Units.map (IntermediateField.inclusion (relativeLift_mono p F h)).toRingHom.toMonoidHom).toAdditive

private theorem order_eq_of_common_power {a b : ℝ} {j k : ℤ}
    (hp : 0 < b) (hn : b ≠ 1) (hj : a = b^j) (hk : a = b^k) : j = k :=
  (zpow_right_inj₀ hp hn).1 (hj.symm.trans hk)

private theorem intermediateUnit_inclusion_coe {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {E W : IntermediateField K Ω} (hle : E ≤ W) (u : Eˣ) :
    ((Units.map (IntermediateField.inclusion hle).toRingHom.toMonoidHom u).val : Ω) =
      (u.val : Ω) := rfl

theorem liftBarOrder_inclusion (x : Additive (relativeResidueLiftStage p F R)ˣ) :
    liftBarOrder p F S π hπ (liftTransitionUnits p F h x) = liftBarOrder p F R π hπ x := by
  let b : ℝ := ‖((π : F) : Qpbar p)‖
  have hz : b ≠ 1 := fun h => hπ.not_isUnit (isUnit_iff_norm.2 h)
  have hp : 0 < b := norm_pos_iff.2 (fun h => hπ.ne_zero (Subtype.ext (Subtype.ext h)))
  have hval : ((liftTransitionUnits p F h x).toMul.val : Qpbar p) = (x.toMul.val : Qpbar p) :=
    intermediateUnit_inclusion_coe (relativeLift_mono p F h) x.toMul
  have ht := liftBarOrder_spec p F S π hπ (liftTransitionUnits p F h x)
  have hr := liftBarOrder_spec p F R π hπ x
  exact order_eq_of_common_power hp hz ((congrArg norm hval.symm).trans ht) hr

private theorem barH2Invariant_inflation_of_product {G H : Type} [Group G] [Group H]
    {A : Rep ℤ G} {B : Rep ℤ H} (q : H →* G) (φ : res q A ⟶ B)
    (g : G) (k : H) (hq : q k = g) (n d m : ℕ) [NeZero n] [NeZero d] [NeZero m]
    (hm : m = n*d) (hg : g^n = 1) (hk : k^m = 1)
    (oA : A →+ ℤ) (oB : B →+ ℤ)
    (hiA : ∀ s x, oA (A.ρ s x) = oA x) (hiB : ∀ s x, oB (B.ρ s x) = oB x)
    (hord : ∀ x : A, oB (φ.hom x) = oA x) (a : H2 A) :
    barH2Invariant B k m hk oB hiB (groupCohomology.map q φ 2 a) =
      barH2Invariant A g n hg oA hiA a := by
  subst m
  exact barH2Invariant_inflation q φ g k hq n d hg hk oA oB hiA hiB hord a

private abbrev modelStageRestriction {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    {E W : FiniteGaloisIntermediateField B Ω} (h : E.toIntermediateField ≤ W.toIntermediateField) :
    Gal(W/B) →* Gal(E/B) :=
  letI : Algebra E W := (IntermediateField.inclusion h).toAlgebra
  letI : IsScalarTower B E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgEquiv.restrictNormalHom E

private theorem modelStageRestriction_eq {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    {E W : FiniteGaloisIntermediateField B Ω} (h : E.toIntermediateField ≤ W.toIntermediateField)
    (k : Gal(W/B)) (g : Gal(E/B))
    (hact : ∀ a, IntermediateField.inclusion h (g a) = k (IntermediateField.inclusion h a)) :
    modelStageRestriction h k = g := by
  let : Algebra E W := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower B E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply AlgEquiv.ext
  intro a
  apply (IntermediateField.inclusion h).injective
  exact (k.restrictNormal_commutes E a).trans (hact a).symm

private theorem modelStage_finrank_dvd {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    {E W : FiniteGaloisIntermediateField B Ω} (h : E.toIntermediateField ≤ W.toIntermediateField) :
    Module.finrank B E ∣ Module.finrank B W := by
  let : Algebra E W := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower B E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨Module.finrank E W, (Module.finrank_mul_finrank B E W).symm⟩

private theorem chart_modelStageTransition {B Ω : Type} [Field B] [Field Ω] [Algebra B Ω]
    {E W : FiniteGaloisIntermediateField B Ω} (h : E.toIntermediateField ≤ W.toIntermediateField)
    (g : Gal(E/B)) (k : Gal(W/B)) (hq : modelStageRestriction h k = g)
    (n d m : ℕ) [NeZero n] [NeZero d] [NeZero m]
    (hm : m = n*d) (hg : g^n = 1) (hk : k^m = 1)
    (oE : Additive Eˣ →+ ℤ) (oW : Additive Wˣ →+ ℤ)
    (hiE : ∀ s x, oE ((Rep.ofAlgebraAutOnUnits B E).ρ s x) = oE x)
    (hiW : ∀ s x, oW ((Rep.ofAlgebraAutOnUnits B W).ρ s x) = oW x)
    (hord : ∀ x : Eˣ,
      oW (Additive.ofMul (Units.map (IntermediateField.inclusion h).toRingHom.toMonoidHom x)) =
        oE (Additive.ofMul x)) (a : relativeH2 B E) :
    barH2Invariant (Rep.ofAlgebraAutOnUnits B W) k m hk oW hiW (modelStageTransition h a) =
      barH2Invariant (Rep.ofAlgebraAutOnUnits B E) g n hg oE hiE a := by
  let j := IntermediateField.inclusion h
  let : Algebra E W := j.toAlgebra
  let : IsScalarTower B E W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let q := modelStageRestriction h
  let c := coefficientUnitMap q j.toRingHom
    (fun t x => t.restrictNormal_commutes E x)
  exact barH2Invariant_inflation_of_product q c g k hq n d m hm hg hk
    oE oW hiE hiW (fun x => hord x.toMul) a

include h in
private theorem liftDegree_dvd :
    liftDegree p F R ∣ liftDegree p F S :=
  modelStage_finrank_dvd (E := unramifiedModelStage p F R) (W := unramifiedModelStage p F S)
    (relativeLift_mono p F h)

private theorem modelStageRestriction_arithmetic (s : F.fixingSubgroup) :
    modelStageRestriction (E := unramifiedModelStage p F R) (W := unramifiedModelStage p F S)
      (relativeLift_mono p F h) (arithmeticLiftGenerator p F S s) =
    arithmeticLiftGenerator p F R s := by
  apply modelStageRestriction_eq
  intro x
  have hp := liftTransitionRestriction_commutes p F h (arithmeticLiftGenerator p F S s) x
  rwa [liftTransitionRestriction_arithmeticGenerator p F h s] at hp

/-- The actual unramified bar invariant commutes with the native H²
inflation for an included stage. -/
theorem liftBarInvariant_transition (s : F.fixingSubgroup)
    (a : relativeH2 F (unramifiedModelStage p F R)) :
    liftBarInvariant p F S π hπ s (modelStageTransition (E := unramifiedModelStage p F R)
      (W := unramifiedModelStage p F S) (relativeLift_mono p F h) a) =
      liftBarInvariant p F R π hπ s a := by
  let n := liftDegree p F R
  let m := liftDegree p F S
  let : NeZero n := ⟨(liftDegree_pos p F R).ne'⟩
  let : NeZero m := ⟨(liftDegree_pos p F S).ne'⟩
  obtain ⟨d,hm⟩ : n ∣ m := liftDegree_dvd p F h
  have hd : d ≠ 0 := by
    intro hz
    exact NeZero.ne m (hm.trans (by simp only [hz,mul_zero]))
  let : NeZero d := ⟨hd⟩
  exact chart_modelStageTransition (E := unramifiedModelStage p F R)
    (W := unramifiedModelStage p F S) (relativeLift_mono p F h)
    (arithmeticLiftGenerator p F R s) (arithmeticLiftGenerator p F S s)
    (modelStageRestriction_arithmetic p F h s) n d m hm
    (liftArithmeticGenerator_pow p F R s) (liftArithmeticGenerator_pow p F S s)
    (liftBarOrder p F R π hπ) (liftBarOrder p F S π hπ)
    (liftBarOrder_invariant p F R π hπ) (liftBarOrder_invariant p F S π hπ)
    (fun x => liftBarOrder_inclusion p F h π hπ (Additive.ofMul x)) a

#print axioms liftBarOrder_inclusion
#print axioms liftBarInvariant_transition

end CasselsPAdicBarTransitionScratch
