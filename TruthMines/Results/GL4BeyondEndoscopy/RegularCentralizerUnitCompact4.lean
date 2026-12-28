-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GoodLocalUnitOrbital4
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
public import Mathlib.Topology.Instances.Matrix

/-! # Compactness of the true integral-unit locus in a regular centralizer

In any proper local field, the normalized sphere of the matrix centralizer
has a positive lower bound for the sum of the non-leading characteristic
coefficient norms. Otherwise a nonzero commuting matrix would be
nilpotent in the reduced (regular semisimple) algebra. Scaling by a
maximal entry bounds all integral matrices in that centralizer, including
the ramified and non-integral-representative cases. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Set Topology
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable {F : Type*} [NormedField F]

local notation "M" => Matrix (Fin 4) (Fin 4)

theorem continuous_charpolyCoeff4 (j : ℕ) :
    Continuous (fun B : M F => B.charpoly.coeff j) := by
  by_cases hj : j ≤ 4
  · let k := 4-j
    have hk : k ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; exact Nat.sub_le _ _
    have hformula : (fun B : M F => B.charpoly.coeff j) =
        fun B => (-1 : F)^k * ∑ s ∈ Finset.univ.powersetCard k,
          (B.submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)).det := by
      funext B
      have h := Matrix.charpoly_coeff_eq_sum_minors B k hk
      rwa [Fintype.card_fin,show 4-k = j by dsimp [k]; omega] at h
    rw [hformula]
    refine continuous_const.mul (continuous_finsetSum _ fun s _ => ?_)
    have hM : Continuous (fun B : M F =>
        B.submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)) :=
      continuous_matrix fun i j => continuous_id.matrix_elem i.val j.val
    exact hM.matrix_det
  · have he : (fun B : M F => B.charpoly.coeff j) = fun _ => 0 := by
      funext B
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
      omega
    rw [he]
    exact continuous_const

/-- All entries are genuinely bounded and at least one has norm one. -/
def normalizedCentralizerSphere4 (A : M F) : Set (M F) :=
  {B | Commute A B} ∩ (⋂ i : Fin 4, ⋂ j : Fin 4, {B | ‖B i j‖ ≤ 1}) ∩
    (⋃ i : Fin 4, ⋃ j : Fin 4, {B | ‖B i j‖ = 1})

theorem mem_normalizedCentralizerSphere4 (A B : M F) :
    B ∈ normalizedCentralizerSphere4 A ↔
      (Commute A B ∧ (∀ i j, ‖B i j‖ ≤ 1)) ∧ (∃ i j, ‖B i j‖ = 1) := by
  simp [normalizedCentralizerSphere4]

theorem normalizedCentralizerSphere4_isCompact [ProperSpace F] (A : M F) :
    IsCompact (normalizedCentralizerSphere4 A) := by
  let box : Set (M F) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall 0 1))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcomm : IsClosed {B : M F | Commute A B} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hle : IsClosed (⋂ i : Fin 4, ⋂ j : Fin 4, {B : M F | ‖B i j‖ ≤ 1}) :=
    isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_id.matrix_elem i j).norm continuous_const
  have heq : IsClosed (⋃ i : Fin 4, ⋃ j : Fin 4, {B : M F | ‖B i j‖ = 1}) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_eq (continuous_id.matrix_elem i j).norm continuous_const
  apply hbox.of_isClosed_subset ((hcomm.inter hle).inter heq)
  intro B hB
  have h := ((mem_normalizedCentralizerSphere4 A B).mp hB).1.2
  apply Set.mem_pi.mpr
  intro i _
  apply Set.mem_pi.mpr
  intro j _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact h i j

def centralizerCoeffNorm4 (B : M F) : ℝ :=
  ∑ j : Fin 4, ‖B.charpoly.coeff j.val‖

theorem centralizerCoeffNorm4_continuous : Continuous (centralizerCoeffNorm4 (F := F)) :=
  continuous_finsetSum _ fun j _ => (continuous_charpolyCoeff4 j.val).norm

theorem centralizerCoeffNorm4_pos (A B : M F) (hA : A.charpoly.Separable)
    (hB : B ∈ normalizedCentralizerSphere4 A) : 0 < centralizerCoeffNorm4 B := by
  obtain ⟨⟨hAB,hbounded⟩,i,j,hentry⟩ := (mem_normalizedCentralizerSphere4 A B).mp hB
  by_contra! hsum
  have hcoeff (k : ℕ) (hk : k < 4) : B.charpoly.coeff k = 0 := by
    apply norm_eq_zero.mp
    have hc : ‖B.charpoly.coeff k‖ ≤ centralizerCoeffNorm4 B :=
      Finset.single_le_sum (fun b _ => norm_nonneg (B.charpoly.coeff b.val))
        (Finset.mem_univ (⟨k,hk⟩ : Fin 4))
    exact le_antisymm (hc.trans hsum) (norm_nonneg _)
  have hpoly : B.charpoly = (X : F[X])^4 := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < 4
    · rw [hcoeff k hk,Polynomial.coeff_X_pow,ite_eq_right hk.ne]
    · by_cases he : k = 4
      · subst k
        rw [show B.charpoly.coeff 4 = 1 by
          simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using B.charpoly_monic.coeff_natDegree,
          Polynomial.coeff_X_pow,ite_eq_left rfl]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show B.charpoly.natDegree < k by
          rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega),
          Polynomial.coeff_X_pow,ite_eq_right he]
  have hpow : B^4 = 0 := by
    have h := Matrix.aeval_self_charpoly B
    rwa [hpoly,map_pow,aeval_X] at h
  rw [commuting_nilpotent_eq_zero4 A B hA hAB hpow,Matrix.zero_apply,norm_zero] at hentry
  norm_num at hentry

/-- A uniform bound for the centralizer's elements with integral
characteristic coefficients. The bound depends only on the original
matrix, and applies without good reduction. -/
theorem exists_bound_integralCentralizer4 [ProperSpace F] (A : M F)
    (hA : A.charpoly.Separable) :
    ∃ R : ℝ, ∀ B : M F, Commute A B → (∀ j, ‖B.charpoly.coeff j‖ ≤ 1) →
      ∀ i j, ‖B i j‖ ≤ R := by
  obtain ⟨d,hd,hmin⟩ := (normalizedCentralizerSphere4_isCompact A).exists_forall_le'
    centralizerCoeffNorm4_continuous.continuousOn (centralizerCoeffNorm4_pos A · hA)
  refine ⟨max 1 (4/d),?_⟩
  intro B hAB hB i j
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => ‖B p.1 p.2‖) Finset.univ_nonempty
  let b := B p.1 p.2
  have hmax (i j : Fin 4) : ‖B i j‖ ≤ ‖b‖ := hp (i,j) (Finset.mem_univ _)
  by_cases hb : ‖b‖ ≤ 1
  · exact (hmax i j).trans (hb.trans (le_max_left _ _))
  have hb1 : 1 < ‖b‖ := lt_of_not_ge hb
  have hb0 : b ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hb1)
  let c := b⁻¹
  let S := c • B
  have hc : ‖c‖ ≤ 1 := by rw [show c = b⁻¹ from rfl,norm_inv]; exact inv_le_one₀ (norm_pos_iff.mpr hb0) |>.mpr hb1.le
  have hS : S ∈ normalizedCentralizerSphere4 A := by
    apply (mem_normalizedCentralizerSphere4 A S).mpr
    refine ⟨⟨?_,?_⟩,p.1,p.2,?_⟩
    · change A*(c • B) = (c • B)*A
      rw [Matrix.mul_smul,Matrix.smul_mul,hAB.eq]
    · intro i j
      change ‖c*B i j‖ ≤ 1
      rw [norm_mul,show ‖c‖ = ‖b‖⁻¹ from norm_inv _]
      exact (mul_le_mul_of_nonneg_left (hmax i j) (by positivity)).trans
        (inv_mul_cancel₀ (norm_pos_iff.mpr hb0).ne').le
    · change ‖b⁻¹*b‖ = 1
      rw [inv_mul_cancel₀ hb0,norm_one]
  have hterm (k : Fin 4) : ‖S.charpoly.coeff k.val‖ ≤ ‖b‖⁻¹ := by
    have hpow : 4-k.val > 0 := Nat.sub_pos_of_lt k.isLt
    have hEq := charpolyCoeff_scaled_four c B (4-k.val) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self k.isLt.le] at hEq
    change ‖(c • B).charpoly.coeff k.val‖ ≤ _
    rw [hEq,norm_mul,norm_pow,← show ‖c‖ = ‖b‖⁻¹ from norm_inv _]
    apply (mul_le_of_le_one_right (by positivity) (hB k.val)).trans
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpow.ne'
    rw [hj,pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg c) (pow_le_one₀ (norm_nonneg c) hc)
  have hsum : centralizerCoeffNorm4 S ≤ 4*‖b‖⁻¹ := by
    calc
      _ ≤ ∑ _ : Fin 4, ‖b‖⁻¹ := Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num
  have hbound : ‖b‖ ≤ 4/d := by
    apply (le_div_iff₀ hd).mpr
    have hh := mul_le_mul_of_nonneg_right ((hmin S hS).trans hsum) (norm_nonneg b)
    rw [mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mpr hb0).ne',mul_one] at hh
    rwa [mul_comm]
  exact (hmax i j).trans (hbound.trans (le_max_right _ _))

end Local

/-- The genuine completed-field representative has separable characteristic polynomial. -/
theorem embedFinitePlaceGL4_separable (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) : (embedFinitePlaceGL4 v γ).val.charpoly.Separable := by
  change (γ.val.map (algebraMap ℚ (Place.fin v).Completion)).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact hγ.separable.map

/-- Compactness of the exact frozen characteristic-coefficient unit locus,
even at the finitely many places of bad reduction. -/
theorem integralCentralizerUnits4_isCompact (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) : IsCompact (integralCentralizerUnits4 v γ) := by
  let F := (Place.fin v).Completion
  let A := (embedFinitePlaceGL4 v γ).val
  let C := localCentralizerGL4 v γ
  let e : C → Matrix (Fin 4) (Fin 4) F := fun t => t.val.val
  let K : Set (Matrix (Fin 4) (Fin 4) F) :=
    {B | Commute A B} ∩ (⋂ j : ℕ, {B | ‖B.charpoly.coeff j‖ ≤ 1}) ∩ {B | ‖B.det‖ = 1}
  have hc : IsClosed K :=
    ( (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)).inter
      (isClosed_iInter fun j => isClosed_le (continuous_charpolyCoeff4 j).norm continuous_const)).inter
      (isClosed_eq continuous_id.matrix_det.norm continuous_const)
  obtain ⟨R,hR⟩ := exists_bound_integralCentralizer4 A (embedFinitePlaceGL4_separable v γ hγ)
  let box : Set (Matrix (Fin 4) (Fin 4) F) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 R
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcompact : IsCompact K := by
    apply hbox.of_isClosed_subset hc
    intro B hB
    have h := hR B hB.1.1 (by simpa only [Set.mem_iInter,Set.mem_ofPred_eq] using hB.1.2)
    apply Set.mem_pi.mpr
    intro i _
    apply Set.mem_pi.mpr
    intro j _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h i j
  have himg : e '' integralCentralizerUnits4 v γ = K := by
    ext B
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨(congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp t.property)).symm,
        Set.mem_iInter.mpr ht.1⟩,ht.2⟩
    · intro hB
      have hdet : ‖B.det‖ = 1 := hB.2
      have hd : IsUnit B.det := isUnit_iff_ne_zero.mpr (by intro h; rw [h,norm_zero] at hdet; exact zero_ne_one hdet)
      obtain ⟨g,rfl⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr hd
      have hg : g ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext hB.1.1.eq.symm)
      have hcoef (j : ℕ) : ‖g.val.charpoly.coeff j‖ ≤ 1 :=
        show g.val ∈ {B : Matrix (Fin 4) (Fin 4) F | ‖B.charpoly.coeff j‖ ≤ 1} from
          Set.mem_iInter.mp hB.1.2 j
      exact ⟨⟨g,hg⟩,⟨hcoef,hB.2⟩,rfl⟩
  have he : IsEmbedding e := (GodementJacquet.matrixVal_isOpenEmbedding v 4).isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : C → FinitePlaceGL 4 v))
  apply he.isCompact_iff.mpr
  rw [himg]
  exact hcompact

/-- The same unit locus is open; its finitely many characteristic
coefficient conditions are open in the nonarchimedean topology. -/
theorem integralCentralizerUnits4_isOpen (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    IsOpen (integralCentralizerUnits4 v γ) := by
  let C := localCentralizerGL4 v γ
  let F := (Place.fin v).Completion
  let e : C → Matrix (Fin 4) (Fin 4) F := fun t => t.val.val
  have he : Continuous e := (GodementJacquet.matrixVal_isOpenEmbedding v 4).continuous.comp continuous_subtype_val
  let S := ⋂ j : Fin 5, (fun t : C => (e t).charpoly.coeff j.val) ⁻¹' ((Place.fin v).subring : Set F)
  let T := (fun t : C => Matrix.GeneralLinearGroup.det t.val) ⁻¹' ((Place.fin v).subgroup : Set Fˣ)
  have hS : IsOpen S := isOpen_iInter_of_finite fun j =>
    (Place.fin v).isOpen_subring.preimage ((continuous_charpolyCoeff4 j.val).comp he)
  have hT : IsOpen T := (Place.fin v).isOpen_subgroup.preimage
    (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val)
  have hEq : integralCentralizerUnits4 v γ = S ∩ T := by
    ext t
    change ((∀ j, ‖t.val.val.charpoly.coeff j‖ ≤ 1) ∧ ‖t.val.val.det‖ = 1) ↔ _
    simp only [S,T,Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
    constructor
    · intro h
      exact ⟨fun j => (Place.mem_subring_fin v _).mpr (h.1 j.val),
        (Place.mem_subgroup_fin v _).mpr h.2⟩
    · intro h
      refine ⟨?_,(Place.mem_subgroup_fin v _).mp h.2⟩
      intro j
      by_cases hj : j < 5
      · exact (Place.mem_subring_fin v _).mp (h.1 ⟨j,hj⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show t.val.val.charpoly.natDegree < j by
          rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; omega),norm_zero]
        norm_num
  rw [hEq]
  exact hS.inter hT

theorem integralCentralizerUnits4_nonempty (v : FinPlace ℚ)
    (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) : (integralCentralizerUnits4 v γ).Nonempty := by
  refine ⟨1,?_⟩
  change (∀ j, ‖(1 : Matrix (Fin 4) (Fin 4) (Place.fin v).Completion).charpoly.coeff j‖ ≤ 1) ∧
    ‖(1 : Matrix (Fin 4) (Fin 4) (Place.fin v).Completion).det‖ = 1
  refine ⟨?_,by rw [Matrix.det_one,norm_one]⟩
  intro j
  let F := (Place.fin v).Completion
  let O := integers F
  have hpoly := Matrix.charpoly_map (1 : Matrix (Fin 4) (Fin 4) O) O.toSubring.subtype
  rw [Matrix.map_one _ (map_zero O.toSubring.subtype) (map_one O.toSubring.subtype)] at hpoly
  rw [hpoly,Polynomial.coeff_map]
  exact (Local.mem_integers.mp ((1 : Matrix (Fin 4) (Fin 4) O).charpoly.coeff j).property)

theorem localCentralizerHaar4_unitMass (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) :
    localCentralizerHaar4 v γ (integralCentralizerUnits4 v γ) = 1 :=
  localCentralizerHaar4_unitMass_compactOpen v γ (integralCentralizerUnits4_isCompact v γ hγ)
    (integralCentralizerUnits4_isOpen v γ) (integralCentralizerUnits4_nonempty v γ)

end TruthMines.Results.GL4BeyondEndoscopy
