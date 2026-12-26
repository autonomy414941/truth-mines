module

public import TruthMines.Results.BinarySidon.Correlation

/-!
# A Rayleigh maximum on a cone of invariant positive semidefinite matrices
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ} {W A B : Cube n}

structure Feasible (W A : Cube n) : Prop where
  fixed : Fixed A
  psd : A.PosSemidef
  supported : W * A = A

theorem Feasible.smul (ha : Feasible W A) {t : ℝ} (ht : 0 ≤ t) : Feasible W (t • A) :=
  ⟨ha.fixed.smul t, ha.psd.smul ht, by rw [mul_smul_comm, ha.supported]⟩

theorem Feasible.add (ha : Feasible W A) (hb : Feasible W B) : Feasible W (A+B) :=
  ⟨ha.fixed.add hb.fixed, ha.psd.add hb.psd, by rw [mul_add, ha.supported, hb.supported]⟩

theorem compress_feasible (hw : Proj W) (hf : Fixed W) (ha : A.PosSemidef)
    (hi : Fixed A) : Feasible W (W * A * W) :=
  ⟨(hf.mul hi).mul hf, hw.psd ha, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw.idem]⟩

theorem compact_feasible (W : Cube n) :
    IsCompact {A : Cube n | Feasible W A ∧ mass A = 1} := by
  have hc : IsClosed {A : Cube n | Fixed A} := by
    simp only [Fixed, Set.ofPred_forall]
    exact isClosed_iInter fun σ ↦ isClosed_eq
      (continuous_id.matrix_submatrix (shuffle σ) (shuffle σ)) continuous_id
  have hm : Continuous (mass : Cube n → ℝ) :=
    (continuous_id.matrix_transpose.mul continuous_id).matrix_trace
  have hf : IsClosed {A : Cube n | Feasible W A} := by
    have e : {A : Cube n | Feasible W A} = {A | Fixed A} ∩
        {A | A.PosSemidef} ∩ {A | W * A = A} := by
      ext A
      exact ⟨fun h ↦ ⟨⟨h.fixed,h.psd⟩,h.supported⟩,fun h ↦ ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [e]
    exact (hc.inter posSemidef_is_closed).inter
      (isClosed_eq (continuous_const.mul continuous_id) continuous_id)
  have hk : IsCompact {A : Cube n | ∀ i j, A i j ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  apply hk.of_isClosed_subset (hf.inter (isClosed_eq hm continuous_const))
  intro A h i j
  have h1 : A i j ^ 2 ≤ 1 := by
    rw [← h.2, mass_eq]
    exact (single_le_sum (f := fun k ↦ A i k ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i))
  exact ⟨by nlinarith [sq_nonneg (A i j + 1)], by nlinarith [sq_nonneg (A i j - 1)]⟩

theorem unit_feasible (ha : Feasible W A) (hm : 0 < mass A) :
    ∃ t : ℝ, 0 < t ∧ Feasible W (t • A) ∧ mass (t • A) = 1 := by
  have ht := sqrt_pos.2 (inv_pos.mpr hm)
  refine ⟨_, ht, ha.smul ht.le, ?_⟩
  rw [mass_smul, sq_sqrt (inv_pos.mpr hm).le, inv_mul_cancel₀ hm.ne']

theorem rayleigh_max (ha : Feasible W A) (hm : 0 < mass A) :
    ∃ X : Cube n, Feasible W X ∧ mass X = 1 ∧
      ∀ B, Feasible W B → pair B (tilt B) ≤ pair X (tilt X) * mass B := by
  obtain ⟨t, _, ht, he⟩ := unit_feasible ha hm
  have hc : Continuous (tilt : Cube n → Cube n) :=
    continuous_matrix fun i j ↦ continuous_const.mul (continuous_id.matrix_elem i j)
  have hp : Continuous (fun X : Cube n ↦ pair X (tilt X)) :=
    (continuous_id.matrix_transpose.mul hc).matrix_trace
  obtain ⟨X, ⟨hx, hx'⟩, hmax⟩ := (compact_feasible W).exists_isMaxOn
    ⟨t • A, ht, he⟩ hp.continuousOn
  refine ⟨X, hx, hx', fun B hb ↦ ?_⟩
  rcases (mass_nonneg B).eq_or_lt with h | h
  · rw [mass_zero.mp h.symm]
    simp [pair, mass]
  obtain ⟨s, hs, hsb, hs1⟩ := unit_feasible hb h
  have hle : pair (s • B) (tilt (s • B)) ≤ pair X (tilt X) := hmax ⟨hsb, hs1⟩
  rw [tilt_smul, pair_smul, pair_smul_right, ← mul_assoc, ← sq] at hle
  rw [mass_smul] at hs1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [mul_left_comm _ (pair _ _), hs1, mul_one]
  exact hle

end TruthMines.Results.BinarySidon
