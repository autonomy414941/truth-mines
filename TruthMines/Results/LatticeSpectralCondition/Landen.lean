module

public import TruthMines.Results.LatticeSpectralCondition.Disk

/-!
# Descent for the normalized Joukowski coordinate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

/-- The polynomial test is inherited by a quadratic map along a descending
Landen transformation. A counterexample is recorded with its normalized
Joukowski coordinate s, so that no division at z = 0 is needed. -/
structure Violation (t : ℝ) (z s : ℂ) : Prop where
  pos : 0 < t
  lt : t < 1
  test : PolynomialTest z (t^2)
  balance : (t : ℂ)*(1+z)^2 = s*(2*(1+(t : ℂ)^2)*z)
  bad : ‖s‖ < 1

variable {t r : ℝ} {z s : ℂ}

private theorem rational_identity (t r z s f : ℂ)
    (h : t*(1+z)^2 = s*(2*(1+t^2)*z))
    (he : t^2*(1+r^2) = 2*r) (hf : f*(1-t*s) = t-s) :
    r*((1-r*z)^2 + (r-z)^2)^2 = f^2*(2*(1+r^2)*((r-z)*(1-r*z))^2) := by
  have h1 : t*((1-r*z)^2+(r-z)^2) = 2*(1+r^2)*(1+t^2)*z*(s-t) := by
    linear_combination (1+r^2)*h + 2*t*z*he
  have h2 : 2*((r-z)*(1-r*z)) = 2*(1+r^2)*(1+t^2)*z*(t*s-1) := by
    linear_combination t*(1+r^2)*h - (1+z^2)*he
  have h3 : t*((1-r*z)^2+(r-z)^2) = 2*((r-z)*(1-r*z))*f := by
    rw [h1, h2]
    linear_combination 2*(1+r^2)*(1+t^2)*z*hf
  have h4 := congrArg (fun x : ℂ => x^2) h3
  linear_combination ((1+r^2)*h4 - ((1-r*z)^2+(r-z)^2)^2*he) / 2

theorem Violation.norm_le (h : Violation t z s) : ‖z‖ ≤ t := by
  exact le_of_sq_le_sq (h.test.bound (pow_pos h.pos _)) h.pos.le

theorem Violation.descend (h : Violation t z s) :
    ∃ r : ℝ, r ≤ t^2 ∧ Violation r ((flipDisk r z)^2) ((flipDisk t s)^2) := by
  have ht := h.pos
  have ht' := h.lt
  have ht2 : t^2 < 1 := by nlinarith
  let g (x : ℝ) := 2*x - t^2*(1+x^2)
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (show ContinuousOn g _ from by unfold g; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) from by unfold g; constructor <;> nlinarith)
  dsimp [g] at he
  have he' : t^2*(1+r^2) = 2*r := by linarith
  have hr2 : r ≤ t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith) (sq_nonneg t)]
  have hr1 := hr2.trans_lt ht2
  have hz := h.norm_le.trans ht'.le
  have hs := h.bad
  refine ⟨r, hr2, by nlinarith [show 0 ≤ t^2*r^2 by positivity], hr1,
    h.test.landen hr hr1 ht2 he' hz, ?_, ?_⟩
  · have hd := flip_den hr ((mul_le_of_le_one_right hr hz).trans_lt hr1)
    have hd' := flip_den ht.le ((mul_le_of_le_one_right ht.le hs.le).trans_lt ht')
    have hid := rational_identity t r z s (flipDisk t s) h.balance (by exact_mod_cast he')
      (div_mul_cancel₀ _ hd')
    rw [show flipDisk r z = ((r : ℂ) - z) / (1 - (r : ℂ)*z) from rfl]
    field_simp
    convert hid using 1
    ring
  · rw [norm_pow]
    have hh := flip_defect ht.le ht' hs.le
    have hp : 0 < (1 - t^2) * (1 - ‖s‖^2) :=
      mul_pos (by linarith) (by nlinarith [norm_nonneg s])
    exact sub_pos.mp (pos_of_mul_pos_left (hh.symm ▸ hp) (sq_nonneg _))

end TruthMines.LatticeSpectralCondition
