module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# One-sided Euler estimates on the closed latitude interval
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


abbrev segment := Icc (-1 : ℝ) 1
abbrev inside := Ioo (-1 : ℝ) 1
abbrev Fn := ℝ → ℂ
abbrev Regular (f : Fn) := ContDiffOn ℝ (⊤ : ℕ∞) f segment
abbrev slope (f : Fn) := derivWithin f segment

lemma derivative {f : Fn} (hf : Regular f) {x : ℝ} (hx : x ∈ inside) :
    HasDerivAt f (slope f x) x :=
  ((hf.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- The sign identifies the endpoint at which the leading coefficient vanishes. -/
def euler (s : ℝ) (n : ℕ) (f : Fn) : Fn :=
  fun z => (s+z) • slope f z + (n : ℝ) • f z

lemma euler_regular {f : Fn} (hf : Regular f) (s : ℝ) (n : ℕ) : Regular (euler s n f) :=
  ((contDiffOn_const.add contDiffOn_id).smul
    (hf.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp))).add
      ((contDiffOn_const (c := (n : ℝ))).smul hf)

private lemma euler_inner (x y : ℂ) (b a t : ℝ) (ha : 0 ≤ a)
    (h : ‖t • y + a • x‖ ≤ a * b) :
    a * (‖x‖ ^ 2 - b ^ 2) + 2 * t * ⟪x, y⟫ ≤ 0 := by
  have hi := (real_inner_le_norm x (t • y + a • x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x))
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hi
  nlinarith [mul_nonneg ha (sq_nonneg (‖x‖ - b))]

/-- Multiplying by the vanishing weight avoids differentiating a norm at zero. -/
theorem euler_bound {f : Fn} (hf : Regular f) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z ∈ inside, ‖euler s (n+1) f z‖ ≤ ((n + 1 : ℕ) : ℝ) * B) :
    ∀ z ∈ inside, ‖f z‖ ≤ B := by
  let g := fun t : ℝ => (1+s*t)^(n+1) * (‖f t‖^2 - B^2)
  have hc : ContinuousOn g segment :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow _).mul
      ((hf.continuousOn.norm.pow _).sub continuousOn_const)
  have hd (t : ℝ) (ht : t ∈ inside) : DifferentiableAt ℝ g t ∧ s * deriv g t ≤ 0 := by
    have h₁ : HasDerivAt (fun x : ℝ => 1+s*x) s t := by
      simpa using (((hasDerivAt_id' t).const_mul s).const_add 1)
    have h₂ := (h₁.pow (n+1)).mul ((derivative hf ht).norm_sq.sub_const (B^2))
    have h₃ : 0 < 1+s*t := by rcases hs with rfl | rfl <;> linarith [ht.1, ht.2]
    have hi := euler_inner (f t) (slope f t) B ((n+1 : ℕ) : ℝ) (s+t)
      (by positivity) (h t ht)
    refine ⟨h₂.differentiableAt, ?_⟩
    unfold g
    erw [h₂.deriv]
    simp only [Nat.add_sub_cancel, Pi.pow_apply, pow_succ _ n]
    rcases hs with rfl | rfl <;>
      convert mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h₃.le n) hi using 1 <;> ring
  have hd' : DifferentiableOn ℝ g (interior segment) := by
    rw [interior_Icc]
    exact fun t ht => (hd t ht).1.differentiableWithinAt
  intro z hz
  have hpos : 0 < 1+s*z := by rcases hs with rfl | rfl <;> linarith [hz.1, hz.2]
  have hle : g z ≤ 0 := by
    rcases hs with rfl | rfl
    · have ha := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hd' (by
        rw [interior_Icc]
        exact fun t ht => by simpa using (hd t ht).2)
      simpa [g] using ha (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hz) hz.1.le
    · have ha := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hd' (by
        rw [interior_Icc]
        exact fun t ht => by simpa using (hd t ht).2)
      simpa [g] using ha (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr (by norm_num)) hz.2.le
  have hv := nonpos_of_mul_nonpos_right hle (pow_pos hpos (n+1))
  nlinarith [norm_nonneg (f z)]

end TruthMines.SubextremalKerrHorizonGluing.Latitude
