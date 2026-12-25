module

public import TruthMines.Results.WeakComplexityRankRealRank.Interval
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Complex.Order

/-!
# A determinant obstruction in interval algebras

For `M` commuting with the projection `pr P` let `chi P M` be the determinant of the block of `M` on
`P`. If `g` is a self-adjoint path of invertible matrices in an interval algebra, then the
determinants of its two ends have the same sign, and so do the determinants of the two blocks on
`P`, because the blocks on `Pᶜ` agree. The coordinate path `2 t - 1` violates this condition, and
the connecting maps preserve the violation since `v + (v + 1)` is odd.
-/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TruthMines.Results.WeakComplexityRankRealRank

/-- The unit interval. -/
local notation "I" => unitInterval

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The determinant of the block of `M` on `P`. -/
def chi (P : K → Bool) (M : Mat K) : ℂ := det (pr P * M + (1 - pr P))

theorem block_mul_block {R : Type*} [Ring R] {p M : R} (hp : p * p = p) (h : p * M = M * p) :
    (p * M + (1 - p)) * ((1 - p) * M + p) = M := by
  have e1 : p * M * p = p * M := by rw [mul_assoc, ← h, ← mul_assoc, hp]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, ← mul_assoc, e1, hp]
  abel

/-- The determinant of a block diagonal matrix. -/
theorem det_eq_chi_mul {P : K → Bool} {M : Mat K} (h : pr P * M = M * pr P) :
    det M = chi P M * det ((1 - pr P) * M + pr P) := by
  rw [chi, ← det_mul, block_mul_block (pr_mul_pr P) h]

theorem isSelfAdjoint_block {P : K → Bool} {M : Mat K} (h : pr P * M = M * pr P)
    (hM : IsSelfAdjoint M) : IsSelfAdjoint (pr P * M + (1 - pr P)) := by
  rw [isSelfAdjoint_iff, star_add, star_mul, star_sub, star_one, star_pr, hM.star_eq, h]

theorem isSelfAdjoint_block' {P : K → Bool} {M : Mat K} (h : pr P * M = M * pr P)
    (hM : IsSelfAdjoint M) : IsSelfAdjoint ((1 - pr P) * M + pr P) := by
  rw [isSelfAdjoint_iff, star_add, star_mul, star_sub, star_one, star_pr, hM.star_eq, mul_sub,
    sub_mul, h, mul_one, one_mul]

theorem det_eq_re {M : Mat K} (hM : IsSelfAdjoint M) : det M = ((det M).re : ℂ) := by
  have h : star (det M) = det M := by
    rw [← det_conjTranspose, ← star_eq_conjTranspose, hM.star_eq]
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- The determinant does not change sign along a path of invertible self-adjoint matrices. -/
theorem det_mul_det_pos {H : I → Mat K} (hc : Continuous H) (hs : ∀ s, IsSelfAdjoint (H s))
    (hu : ∀ s, IsUnit (H s)) : 0 < det (H 0) * det (H 1) := by
  have hf : Continuous fun s => (det (H s)).re := Complex.continuous_re.comp hc.matrix_det
  have hne : ∀ s, (det (H s)).re ≠ 0 := fun s h0 => by
    have h := ((Matrix.isUnit_iff_isUnit_det _).1 (hu s)).ne_zero
    rw [det_eq_re (hs s), h0] at h
    exact h Complex.ofReal_zero
  rw [det_eq_re (hs 0), det_eq_re (hs 1), ← Complex.ofReal_mul, Complex.zero_lt_real]
  by_contra hlt
  have hz : (0 : ℝ) ∈ Set.range fun s => (det (H s)).re := by
    rcases mul_nonpos_iff.1 (not_lt.1 hlt) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨1, h1⟩ ⟨0, h0⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h0⟩ ⟨1, h1⟩
  obtain ⟨s, hs0⟩ := hz
  exact hne s hs0

theorem norm_pr_le (P : K → Bool) : ‖pr P‖ ≤ 1 := by
  rw [pr, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  by_cases h : P k <;> simp [h]

/-- The block determinants of nearby self-adjoint matrices have the same sign when one of the blocks
is a symmetry. -/
theorem chi_mul_chi_pos {P : K → Bool} {M A : Mat K} (hM : IsSelfAdjoint M) (hA : IsSelfAdjoint A)
    (hMP : pr P * M = M * pr P) (hAP : pr P * A = A * pr P) (hA2 : pr P * (A * A) = pr P)
    (hMA : ‖M - A‖ < 1) : 0 < chi P M * chi P A := by
  set p := pr P with hp
  have hpp : p * p = p := pr_mul_pr P
  set U := p * A + (1 - p) with hU
  have hUU : U * U = 1 := by
    have e1 : p * A * p = p * A := by rw [mul_assoc, ← hAP, ← mul_assoc, hpp]
    have e2 : p * A * A = p := by rw [mul_assoc, hA2]
    rw [hU]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, e1, hpp, e2]
    abel
  have hUs : IsSelfAdjoint U := isSelfAdjoint_block hAP hA
  have hUn : ‖U‖ ≤ 1 := by
    have h1 : ‖U‖ * ‖U‖ = ‖(1 : Mat K)‖ := by
      rw [← CStarRing.norm_star_mul_self, hUs.star_eq, hUU]
    have h2 : ‖(1 : Mat K)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by simp
    nlinarith [norm_nonneg U]
  let H : I → Mat K := fun s => p * ((1 - (s : ℝ) : ℝ) • M + (s : ℝ) • A) + (1 - p)
  have hc : Continuous H := by fun_prop
  have h01 := det_mul_det_pos (H := H) hc (fun s => ?_) (fun s => ?_)
  · simpa [H, chi] using h01
  · refine isSelfAdjoint_block ?_ ?_
    · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hMP, hAP]
    · exact (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hM).add
        (IsSelfAdjoint.smul (IsSelfAdjoint.all _) hA)
  · have e1 : H s - U = (1 - (s : ℝ) : ℝ) • (p * (M - A)) := by
      simp only [H, hU, mul_add, mul_smul_comm, mul_sub, smul_sub, sub_smul, one_smul]
      abel
    have e2 : ‖(H s - U) * U‖ < 1 := by
      have h1 : ‖p * (M - A)‖ < 1 :=
        lt_of_le_of_lt ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_pr_le P))) hMA
      have h2 : ‖H s - U‖ < 1 := by
        rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])) h1
      exact lt_of_le_of_lt ((norm_mul_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hUn)) h2
    have e3 : IsUnit (1 - -((H s - U) * U)) :=
      isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
    have e4 : H s = (1 - -((H s - U) * U)) * U := by
      rw [sub_neg_eq_add, sub_mul, hUU, add_sub_cancel, mul_assoc, hUU, mul_one]
    rw [e4]
    exact e3.mul ⟨⟨U, U, hUU, hUU⟩, rfl⟩

theorem chi_false (M : Mat K) : chi (fun _ : K => false) M = 1 := by simp [chi, pr_false]

theorem chi_tw (W : Equiv.Perm K) (P : K → Bool) (M : Mat K) :
    chi (P ∘ W) (tw W M) = chi P M := by
  rw [chi, ← tw_pr, ← map_mul, ← map_one (tw W), ← map_sub, ← map_add]
  exact det_submatrix_equiv_self W _

theorem chi_bd (W : Equiv.Perm K) (P : K → Bool) (v : ℕ) (M : Slot v → Mat K) :
    chi (nextSet W P v) (bd M) = ∏ σ, chi (slotSet W P v σ) (M σ) := by
  rw [chi, pr_nextSet, ← map_mul, ← map_one bd, ← map_sub, ← map_add]
  exact det_blockDiagonal _

/-- The end blocks on `P` are symmetries whose determinants have opposite signs. -/
def OppositeEnds (W : Equiv.Perm K) (P : K → Bool) (a : C(I, Mat K)) : Prop :=
  pr P * (a 0 * a 0) = pr P ∧ pr P * (tw W (a 1) * tw W (a 1)) = pr P ∧
    chi P (a 0) * chi P (tw W (a 1)) = -1

/-- The connecting maps preserve the sign condition. -/
theorem OppositeEnds.connect {W : Equiv.Perm K} {P : K → Bool} {a : C(I, Mat K)}
    (h : OppositeEnds W P a) (v : ℕ) :
    OppositeEnds (nextPerm W v) (nextSet W P v) (connect v a) := by
  obtain ⟨h0, h1, h2⟩ := h
  have k0 : pr (P ∘ (W⁻¹ : Equiv.Perm K)) * (a 1 * a 1) = pr (P ∘ (W⁻¹ : Equiv.Perm K)) := by
    have := congrArg (tw W⁻¹) h1
    rwa [map_mul, map_mul, tw_inv_tw, tw_pr] at this
  have k1 : pr (P ∘ (W⁻¹ : Equiv.Perm K)) * (tw W⁻¹ (a 0) * tw W⁻¹ (a 0)) =
      pr (P ∘ (W⁻¹ : Equiv.Perm K)) := by
    rw [← tw_pr, ← map_mul, ← map_mul, h0]
  have k2 : chi (P ∘ (W⁻¹ : Equiv.Perm K)) (a 1) * chi (P ∘ (W⁻¹ : Equiv.Perm K)) (tw W⁻¹ (a 0)) =
      -1 := by
    rw [chi_tw, ← tw_inv_tw W (a 1), chi_tw, mul_comm, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [connect_apply, pr_nextSet, ← map_mul, ← map_mul]
    refine congrArg bd (funext ?_)
    rintro ⟨i | j, _ | _⟩ <;>
      simp only [Pi.mul_apply, slotSet, slotPath_false_zero, slotPath_inr_true_zero, pr_false,
        zero_mul, h0, k0]
  · rw [connect_apply, tw_bd, pr_nextSet, ← map_mul, ← map_mul]
    refine congrArg bd (funext ?_)
    rintro ⟨i | j, _ | _⟩ <;>
      simp only [Pi.mul_apply, slotSet, slotPerm, Equiv.coe_fn_mk, slotTwist, slotPath_true_one,
        slotPath_inr_false_one, pr_false, zero_mul, h1, k1]
  · rw [connect_apply, connect_apply, tw_bd, chi_bd, chi_bd, ← Finset.prod_mul_distrib,
      Fintype.prod_prod_type, Fintype.prod_sum_type]
    simp only [Fintype.prod_bool, slotSet, slotPerm, Equiv.coe_fn_mk, slotTwist,
      slotPath_true_one, slotPath_inr_false_one, slotPath_false_zero, slotPath_inr_true_zero,
      chi_false, h2, k2, one_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_add, show v + 1 + v = 2 * v + 1 by ring]
    exact Odd.neg_one_pow ⟨v, rfl⟩

/-- A self-adjoint path of invertible matrices in the interval algebra is not close to a path with
`OppositeEnds`. -/
theorem OppositeEnds.not_close {W : Equiv.Perm K} {P : K → Bool} {a g : C(I, Mat K)}
    (h : OppositeEnds W P a) (ha : a ∈ intervalAlgebra W P) (hg : g ∈ intervalAlgebra W P)
    (has : IsSelfAdjoint a) (hgs : IsSelfAdjoint g) (hu : ∀ s, IsUnit (g s))
    (h0 : ‖g 0 - a 0‖ < 1) (h1 : ‖tw W (g 1) - tw W (a 1)‖ < 1) : False := by
  obtain ⟨s0, s1, s2⟩ := h
  obtain ⟨a0, a1, -⟩ := mem_endAlgebra.1 (mem_intervalAlgebra.1 ha)
  obtain ⟨g0, g1, g2⟩ := mem_endAlgebra.1 (mem_intervalAlgebra.1 hg)
  have hev : ∀ {f : C(I, Mat K)}, IsSelfAdjoint f → ∀ s, IsSelfAdjoint (f s) := fun hf s =>
    isSelfAdjoint_iff.2 (DFunLike.congr_fun hf.star_eq s)
  have p0 := chi_mul_chi_pos (hev hgs 0) (hev has 0) g0 a0 s0 h0
  have p1 := chi_mul_chi_pos ((hev hgs 1).map (tw W)) ((hev has 1).map (tw W)) g1 a1 s1 h1
  have p2 := det_mul_det_pos g.continuous (hev hgs) hu
  set δ := det ((1 - pr P) * g 0 + pr P) with hδ
  have e0 : det (g 0) = chi P (g 0) * δ := det_eq_chi_mul g0
  have e1 : det (g 1) = chi P (tw W (g 1)) * δ := by
    rw [hδ, g2, ← det_eq_chi_mul g1]
    exact (det_submatrix_equiv_self W _).symm
  have hδ0 : δ ≠ 0 := fun h => by
    rw [e0, h, mul_zero, zero_mul] at p2
    exact lt_irrefl _ p2
  have p3 : 0 < δ * δ := by
    have hsa := isSelfAdjoint_block' g0 (hev hgs 0)
    refine det_mul_det_pos (H := fun _ => (1 - pr P) * g 0 + pr P) continuous_const
      (fun _ => hsa) fun _ => ?_
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hδ0)
  have p4 := mul_pos (mul_pos p0 p1) p3
  have e2 : chi P (g 0) * chi P (a 0) * (chi P (tw W (g 1)) * chi P (tw W (a 1))) * (δ * δ) =
      -(det (g 0) * det (g 1)) := by
    rw [e0, e1]
    linear_combination (chi P (g 0) * chi P (tw W (g 1)) * δ * δ) * s2
  rw [e2] at p4
  exact lt_asymm p2 (neg_pos.1 p4)

end TruthMines.Results.WeakComplexityRankRealRank
