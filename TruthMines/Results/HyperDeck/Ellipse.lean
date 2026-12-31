module

public import TruthMines.Results.AverageTrace.Disk
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Growth of the damped exponential on an ellipse

The tangency condition forces the squared norm of the logarithm to be
at most its negative real part. On circles of radii 1-t and 1/(1-t),
this offsets the first order displacement of the Joukowski map.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real
open scoped ComplexConjugate

variable {δ t q : ℝ} {w u z : ℂ}

open AverageTrace

lemma log_bounds (hz : Disk 0 δ 1 z) (hd : δ ≤ 1/4) :
    z ≠ 0 ∧ ‖Complex.log z‖ ≤ 1 ∧ ‖Complex.log z‖^2 ≤ -(Complex.log z).re := by
  have he := hz.angle
  rw [Nat.cast_one,one_mul,norm_sub_rev] at he
  have hs := hz.unit le_rfl
  have hh := he.trans (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hs))
  have hl : ‖z-1‖ ≤ 1/2 := by nlinarith [norm_nonneg z]
  have hn : z ≠ 0 := by rintro rfl; norm_num at hl
  have ht := Complex.norm_log_one_add_half_le_self hl
  rw [add_sub_cancel] at ht
  refine ⟨hn,by linarith,?_⟩
  rw [Complex.log_re]
  nlinarith only [log_le_sub_one_of_pos (norm_pos_iff.mpr hn),hh,hs,
    pow_le_pow_left₀ (norm_nonneg _) ht 2]

def point (w : ℂ) := w+w⁻¹+2

lemma radii (ht : 0 < t) (ht' : t ≤ 1/2) (hq : q = 1-t ∨ q = (1-t)⁻¹) :
    0 < q ∧ |q-1| ≤ 2*t ∧ |q⁻¹-1| ≤ 2*t ∧ |q+q⁻¹-2| ≤ 2*t^2 := by
  have ha : 0 < 1-t := by linarith
  have hh : |1-t-1| ≤ 2*t := by rw [abs_le]; constructor <;> linarith
  have he : |(1-t)⁻¹-1| ≤ 2*t := by
    rw [show (1-t)⁻¹-1 = t/(1-t) by field_simp; ring,
      abs_of_pos (by positivity),div_le_iff₀ ha]
    nlinarith
  have hx : |1-t+(1-t)⁻¹-2| ≤ 2*t^2 := by
    rw [show 1-t+(1-t)⁻¹-2 = t^2/(1-t) by field_simp; ring,
      abs_of_pos (by positivity),div_le_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]
  rcases hq with rfl | rfl
  · exact ⟨ha,hh,he,hx⟩
  rw [inv_inv,add_comm]
  exact ⟨inv_pos.mpr ha,he,hh,hx⟩

lemma distance (hu : ‖u‖ = 1) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hq : q = 1-t ∨ q = (1-t)⁻¹) :
    ‖point (q*u) - (↑(‖1+u‖^2):ℂ)‖ ≤ 4*t*‖1+u‖ + 2*t^2 := by
  obtain ⟨_,h₁,h₂,h₃⟩ := radii ht ht' hq
  have he : (↑(‖1+u‖^2):ℂ) = u+conj u+2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_add,map_one]
    have h := Complex.mul_conj u
    rw [Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one] at h
    linear_combination h
  have hh : point (q*u) - (↑(‖1+u‖^2):ℂ) =
      (↑(q-1):ℂ)*(1+u)+(↑(q⁻¹-1):ℂ)*conj (1+u)-(↑(q+q⁻¹-2):ℂ) := by
    rw [he,point,mul_inv,Complex.inv_eq_conj hu,map_add,map_one]
    push_cast
    ring
  rw [hh]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (1+u)),
      mul_le_mul_of_nonneg_right h₂ (norm_nonneg (1+u))]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h₃

lemma growth (hz : Disk 0 δ 1 z) (hd : δ ≤ 1/4) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hw : ‖w‖ = 1-t ∨ ‖w‖ = (1-t)⁻¹) :
    (Complex.log z * point w).re ≤ 6*t^2 := by
  obtain ⟨_,hc,he⟩ := log_bounds hz hd
  have hw' := (radii ht ht' hw).1
  let u := NormedSpace.normalize w
  have hh := distance (NormedSpace.norm_normalize (norm_pos_iff.mp hw')) ht ht' hw
  have hn : (‖w‖ : ℂ) * NormedSpace.normalize w = w := by
    simpa only [Complex.real_smul] using NormedSpace.norm_smul_normalize w
  rw [hn] at hh
  let x := ‖1+u‖
  let y := ‖Complex.log z‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have h₁ : (Complex.log z * (point w - (↑(x^2):ℂ))).re ≤ y*(4*t*x+2*t^2) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hh hy
  rw [mul_sub,Complex.sub_re,Complex.mul_re _ (↑(x^2):ℂ),Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero] at h₁
  change y^2 ≤ _ at he
  change y ≤ 1 at hc
  linarith only [h₁,mul_le_mul_of_nonneg_right he (sq_nonneg x),
    mul_le_mul_of_nonneg_right hc (sq_nonneg t),sq_nonneg (y*x-2*t)]

end

end TruthMines.Results.HyperDeck
