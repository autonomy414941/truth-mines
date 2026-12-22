module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import TruthMines.Core.InformationTheory.Quantum.ComplementTwirl

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix.Norms.L2Operator
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

noncomputable def retainedExpectation (X : Finset ι) (A : SpinOp d) : SpinOp d :=
  let e := splitSpinSites d X
  spinLift X ((Fintype.card (WordOff d X) : ℂ)⁻¹ • partialTraceRight (Matrix.reindex e e A))

theorem retainedExpectation_supported (X : Finset ι) (A : SpinOp d) :
    SupportedOn X (retainedExpectation X A) := by
  unfold retainedExpectation
  exact ⟨_, rfl⟩

private def offOnCompl (X : Finset ι) : WordOff d X ≃ WordOn d Xᶜ where
  toFun z i := z ⟨i.1, Finset.mem_compl.mp i.2⟩
  invFun z i := z ⟨i.1, Finset.mem_compl.mpr i.2⟩
  left_inv z := by funext i; rfl
  right_inv z := by funext i; rfl

private def onOffCompl (X : Finset ι) : WordOn d X ≃ WordOff d Xᶜ where
  toFun z i := z ⟨i.1, by simpa only [Finset.mem_compl, not_not] using i.2⟩
  invFun z i := z ⟨i.1, by simpa only [Finset.mem_compl, not_not] using i.2⟩
  left_inv z := by funext i; rfl
  right_inv z := by funext i; rfl

private theorem split_compl (X : Finset ι) (x : SpinWord d) :
    splitSpinSites d Xᶜ x =
      (offOnCompl X ((splitSpinSites d X x).2), onOffCompl X ((splitSpinSites d X x).1)) := by
  ext i <;> rfl

private def complLift (X : Finset ι) (W : Kitaev.Op (WordOff d X)) : SpinOp d :=
  Kitaev.inflate ((splitSpinSites d X).trans (Equiv.prodComm _ _)) W

private theorem complLift_unitary (X : Finset ι) (W : Kitaev.Op (WordOff d X))
    (hW : W ∈ Matrix.unitaryGroup (WordOff d X) ℂ) :
    complLift X W ∈ Matrix.unitaryGroup (SpinWord d) ℂ :=
  Kitaev.inflate_unitary _ hW

omit [Fintype ι] in
private theorem complLift_reindex (X : Finset ι) (W : Kitaev.Op (WordOff d X)) :
    complLift X W =
      Matrix.reindex (splitSpinSites d X).symm (splitSpinSites d X).symm
        ((1 : Kitaev.Op (WordOn d X)) ⊗ₖ W) := by
  ext i j
  change W (splitSpinSites d X i).2 (splitSpinSites d X j).2 *
      (1 : Kitaev.Op (WordOn d X)) (splitSpinSites d X i).1 (splitSpinSites d X j).1 =
    (1 : Kitaev.Op (WordOn d X)) (splitSpinSites d X i).1 (splitSpinSites d X j).1 *
      W (splitSpinSites d X i).2 (splitSpinSites d X j).2
  exact mul_comm _ _

private theorem complLift_supported (X : Finset ι) (W : Kitaev.Op (WordOff d X)) :
    SupportedOn Xᶜ (complLift X W) := by
  let f : WordOff d X ≃ WordOn d Xᶜ := offOnCompl X
  refine ⟨Matrix.reindex f f W, ?_⟩
  ext i j
  rw [complLift, spinLift, Kitaev.inflate_apply, Kitaev.inflate_apply,
    split_compl X i, split_compl X j]
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  change (if (splitSpinSites d X i).1 = (splitSpinSites d X j).1 then
    W (splitSpinSites d X i).2 (splitSpinSites d X j).2 else 0) =
    (if onOffCompl X (splitSpinSites d X i).1 = onOffCompl X (splitSpinSites d X j).1 then
      W (f.symm (f (splitSpinSites d X i).2)) (f.symm (f (splitSpinSites d X j).2)) else 0)
  simp

private theorem retainedExpectation_average (hd : ∀ i, 0 < d i)
    (X : Finset ι) (A : SpinOp d) :
    ∃ U : Equiv.Perm (WordOff d X) × (WordOff d X → Bool) → SpinOp d,
      (∀ l, SupportedOn Xᶜ (U l) ∧ U l ∈ Matrix.unitaryGroup (SpinWord d) ℂ) ∧
      retainedExpectation X A =
        (Fintype.card (Equiv.Perm (WordOff d X) × (WordOff d X → Bool)) : ℂ)⁻¹ •
          ∑ l, U l * A * star (U l) := by
  let _ : Nonempty (WordOff d X) := ⟨fun i => ⟨0, hd i.1⟩⟩
  let e := splitSpinSites d X
  let M := Matrix.reindex e e A
  let R := Matrix.reindexRingEquiv ℂ e.symm
  obtain ⟨W, hW, hAvgAll⟩ := exists_complement_twirl (m := WordOn d X) (n := WordOff d X)
  have hAvg := hAvgAll M
  let U := fun l => complLift X (W l)
  refine ⟨U, fun l => ⟨complLift_supported _ _, complLift_unitary _ _ (hW l)⟩, ?_⟩
  have hRA : R M = A := by
    ext i j
    change A (e.symm (e i)) (e.symm (e j)) = A i j
    simp
  have hRW (l) : R ((1 : Kitaev.Op (WordOn d X)) ⊗ₖ W l) = U l :=
    (complLift_reindex X (W l)).symm
  have hStar (B : Matrix (WordOn d X × WordOff d X) (WordOn d X × WordOff d X) ℂ) :
      R (star B) = star (R B) := by
    change Matrix.reindex e.symm e.symm (star B) =
      star (Matrix.reindex e.symm e.symm B)
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  let c := (Fintype.card (Equiv.Perm (WordOff d X) × (WordOff d X → Bool)) : ℂ)⁻¹
  let B := fun l => (1 : Kitaev.Op (WordOn d X)) ⊗ₖ W l
  change R (((Fintype.card (WordOff d X) : ℂ)⁻¹ • partialTraceRight M) ⊗ₖ
      (1 : Kitaev.Op (WordOff d X))) = _
  calc
    _ = R (c • ∑ l, B l * M * star (B l)) := congrArg (fun Z => R Z) hAvg
    _ = c • R (∑ l, B l * M * star (B l)) := rfl
    _ = _ := by
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_mul, hStar, hRW, hRA]

private theorem norm_finite_average_le {κ : Type*} [Fintype κ] [Nonempty κ]
    (f : κ → SpinOp d) {ε : ℝ} (h : ∀ i, ‖f i‖ ≤ ε) :
    ‖(Fintype.card κ : ℂ)⁻¹ • ∑ i, f i‖ ≤ ε := by
  have hcard : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, ε :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i))
        (inv_nonneg.2 hcard.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard.ne', one_mul]

/-- The physical normalized partial trace is an operator-norm contraction. -/
theorem retainedExpectation_norm_le (hd : ∀ i, 0 < d i) (X : Finset ι) (A : SpinOp d) :
    ‖retainedExpectation X A‖ ≤ ‖A‖ := by
  obtain ⟨U, hU, hAvg⟩ := retainedExpectation_average hd X A
  rw [hAvg]
  refine norm_finite_average_le _ fun l => ?_
  simpa only [star_star] using (norm_unitary_conjugate (Unitary.star_mem (hU l).2) A).le

/-- If the observable nearly commutes with every complementary unitary, its
physical normalized partial trace differs from it by no more than that bound. -/
theorem retainedExpectation_error (hd : ∀ i, 0 < d i) (X : Finset ι) (A : SpinOp d)
    {ε : ℝ} (hε : ∀ U : SpinOp d, SupportedOn Xᶜ U →
      U ∈ Matrix.unitaryGroup (SpinWord d) ℂ → ‖⁅A, U⁆‖ ≤ ε) :
    ‖A - retainedExpectation X A‖ ≤ ε := by
  obtain ⟨U, hU, hAvg⟩ := retainedExpectation_average hd X A
  let κ := Equiv.Perm (WordOff d X) × (WordOff d X → Bool)
  have hc : (Fintype.card κ : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0)
  have hdiff : A - retainedExpectation X A =
      (Fintype.card κ : ℂ)⁻¹ • ∑ l, (A - U l * A * star (U l)) := by
    rw [hAvg, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hdiff]
  refine norm_finite_average_le _ fun l => ?_
  have hr : A - U l * A * star (U l) = ⁅A, U l⁆ * star (U l) := by
    change A - U l * A * star (U l) = (A * U l - U l * A) * star (U l)
    rw [sub_mul, mul_assoc A, Unitary.mul_star_self_of_mem (hU l).2, mul_one]
  rw [hr]
  let V : unitary (SpinOp d) := ⟨U l, (hU l).2⟩
  change ‖⁅A, U l⁆ * ((star V : unitary (SpinOp d)) : SpinOp d)‖ ≤ ε
  rw [CStarRing.norm_mul_coe_unitary]
  exact hε (U l) (hU l).1 (hU l).2

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
