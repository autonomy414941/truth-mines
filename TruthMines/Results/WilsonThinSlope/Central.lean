module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.HighLead
public import TruthMines.Results.WilsonThinSlope.BulkBounds


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def centerA (n : ℕ) (k : X) : Block :=
  inv (rayA 1 (‖k‖/n) (direction k))

def low (n : ℕ) (k : X) := sandwich (wave n k 0) (centerA n k)

def gradient (k : X) := grad ‖k‖ k

lemma fine_central (n : ℕ) (k : X) : fine n k 0 = (‖k‖/n) • direction k := by
  rw [div_eq_inv_mul, ← smul_smul, radial_direction]
  ext i
  simp [fine, PiLp.smul_apply, div_eq_inv_mul]

lemma wave_central (n : ℕ) (k : X) (i : Axis) :
    wave n k 0 i = series i n ‖k‖ (k i) 0 := by
  rw [wave, wire_dft, alias_coord]
  rfl

lemma center_ray {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    (1,‖k‖/n,direction k) ∈ rayBox := by
  have h₁ : ‖k‖/n ≤ ‖k‖ :=
    div_le_self (norm_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨by norm_num,⟨by positivity,by linarith [norm_zone hk, Real.pi_pos]⟩,
    direction_unit h0,?_⟩
  rw [← fine_central]
  exact fine_mem hn hk (zero_alias n)

lemma grad_ray {k : X} (h0 : k ≠ 0) : gradient k = rayG ‖k‖ (direction k) := by
  rw [← grad_rescale (norm_ne_zero_iff.mpr h0), radial_direction]
  rfl

lemma zero_ray {u : X} (hu : ‖u‖ = 1) : (1,0,u) ∈ rayBox := by
  refine ⟨by norm_num, ⟨le_rfl, by positivity⟩,hu,?_⟩
  intro i
  simp
  positivity

lemma central_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      ‖centerA n k‖ ≤ C ∧ ‖flatCov (direction k)‖ ≤ C ∧
      ‖gradient k‖ ≤ C ∧ ‖flatG (direction k)‖ ≤ C ∧
      ‖centerA n k - flatCov (direction k)‖ ≤ C * ‖k‖ ∧
      ‖gradient k - flatG (direction k)‖ ≤ C * ‖k‖ := by
  obtain ⟨C,hC,H⟩ := ray_estimates
  refine ⟨C,hC,fun n hn k hk h0 => ?_⟩
  have h := H _ _ _ (center_ray hn hk h0)
  have h₁ := H _ _ _ (ray_member hk h0)
  have h₂ := H _ _ _ (zero_ray (direction_unit h0))
  rw [rayA_limit (direction_unit h0), flatA_inv, rayG_limit] at h₂
  rw [grad_ray h0]
  refine ⟨h.1,h₂.1,h₁.2.1,h₂.2.1,h.2.2.2.1.trans ?_,h₁.2.2.2.2.1⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_self (norm_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n))) hC.le

lemma wave_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone,
      ‖wave n k 0 - baseWire‖ ≤ C * ‖k‖ := by
  obtain ⟨C,hC,F⟩ := wire_origin
  refine ⟨C,hC,fun n hn k hk => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, wave_central]
  exact (F i n hn _ (norm_range hk) _ (coord_abs k i)).1

end

end TruthMines.Results.WilsonThinSlope
