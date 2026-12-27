module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeIntertwine

/-!
# The pole weights for nonzero even modes and the clamped zero mode
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def pole (s : ℝ) := C s + Z
def heavy (s : ℝ) (k : ℕ) := pole s ^ (k+2) * pole (-s)^k

lemma D_pole (s : ℝ) : D (pole s) = 1 := by simp [pole]

lemma pole_pow (s : ℝ) (n : ℕ) : pole s * D (pole s ^ n) = (n : A) * pole s ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D_mul, D_pole, Nat.cast_succ]
    linear_combination pole s * ih

lemma pole_pair {s : ℝ} (hs : s = 1 ∨ s = -1) : pole s * pole (-s) = -radial := by
  rcases hs with rfl | rfl <;> simp [pole, radial] <;> ring

lemma pole_invR {s : ℝ} (hs : s = 1 ∨ s = -1) : pole s * pole (-s) * invR = -1 := by
  have hi : radial * invR = 1 := recip_cancel _
  rw [pole_pair hs]
  linear_combination -hi

lemma pole_nonzero {s : ℝ} (hs : s = 1 ∨ s = -1) : Nonzero (pole s) := by
  intro z
  have hz := congrArg (ev z) (pole_pair hs)
  rw [map_mul, map_neg] at hz
  exact left_ne_zero_of_mul (hz ▸ neg_ne_zero.mpr (radial_ne z))

lemma heavy_nonzero {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) : Nonzero (heavy s k) := by
  have ht : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  intro z
  simp only [heavy, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ (pole_nonzero hs z)) (pow_ne_zero _ (pole_nonzero ht z))

lemma heavy_shift {s m : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) :
    pole s * L (plain m) (heavy s k) = (2*(k:A)+4) * heavy s k := by
  have ht : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hc : pole (-s) * pole s * plain m = ((k:A)+2)*pole (-s) - k*pole s := by
    rw [mul_comm (pole (-s)), plain, drift, hm]
    push_cast
    have he := pole_invR hs
    calc
      _ = (-(Z+Z) - C ((-s : ℂ)*(2*k+2))) * (pole s * pole (-s) * invR) := by ring
      _ = _ := by
        rw [he]
        simp [pole, map_ofNat]
        ring
  apply cancel_section (pole_nonzero ht)
  have ha := pole_pow s (k+2)
  have hb := pole_pow (-s) k
  push_cast at ha
  rw [L, heavy, D_mul]
  linear_combination pole (-s) * pole (-s)^k * ha +
    pole s * pole s^(k+2) * hb + (pole s^(k+2) * pole (-s)^k) * hc

theorem polar_weights {s m : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hm : m = -s*(2*k+2)) :
    Weights m (heavy s k) (heavy (-s) k) (pole s ^ (2*k+4)) (pole s ^ (2*k)) := by
  refine ⟨heavy_nonzero hs k, ?_, ?_⟩
  · have h₁ := pole_pow s (2*k+4)
    have h₂ := heavy_shift hs k hm
    push_cast at h₁
    apply cancel_section (pole_nonzero hs)
    linear_combination heavy s k * h₁ - pole s^(2*k+4) * h₂
  · have hi : (pole s * pole (-s) * invR)^2 = 1 := by rw [pole_invR hs]; norm_num
    simp only [heavy, neg_neg, pow_add, two_mul k]
    linear_combination pole s^k * pole s^2 * pole (-s)^k * pole s^k * pole s^k * hi

lemma clamped_weights : Weights 0 radial radial (radial^2) 1 := by
  have hi : radial * invR = 1 := recip_cancel _
  refine ⟨radial_ne, ?_, ?_⟩
  · have hr : D radial = -(Z+Z) := by simp [radial]
    rw [L, plain, drift, Complex.ofReal_zero, map_zero, zero_mul, sub_zero,
      pow_two, D_mul, hr]
    linear_combination (Z+Z) * radial^2 * hi
  · have he := congrArg (fun a : A => a^2) hi
    linear_combination radial * he

end TruthMines.SubextremalKerrHorizonGluing.Latitude
