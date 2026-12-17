import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# 2D Quadratic (`Q2` / Diagonal `P2`) Interpolation, Lebesgue Constants, and Peano `$C^3$` Bounds

Formalizes:
1. 1D quadratic Lagrange interpolation `lagrange1D` on `[x₀ - h, x₀ + h]` with exact Lebesgue
   constant `5 / 4` and rational `$C^3$` error bound `(13 / 200) * h^3 * M₃` (using the algebraic
   SOS bound `|z (1 - z²)| ≤ 39 / 100` on `[-1, 1]`, avoiding square roots).
2. 2D tensor-product `Q2` interpolation `interpQ2` on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]` with
   exact Lebesgue constant `25 / 16` and rational `$C^3$` error bound
   `(13 / 200) * h^3 * (M3x + (5 / 4) * M3y)`.
3. 2D split-diagonal 6-node `P2` interpolation `interpTriP2` on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`
   with exact Lebesgue constant `5 / 3`.
-/

set_option autoImplicit false

open scoped BigOperators
open Set

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Section 1: 1D Quadratic Lagrange Interpolation (`lagrange1D`) -/

/-- 1D quadratic Lagrange basis on nodes `{-1, 0, 1}` (`i = 0 ↦ -1`, `i = 1 ↦ 0`, `i = 2 ↦ 1`). -/
def lagrange1DBasis (i : Fin 3) (z : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (1 / 2 : ℝ) * z * (z - 1)
  | ⟨1, _⟩ => 1 - z ^ 2
  | ⟨2, _⟩ => (1 / 2 : ℝ) * z * (z + 1)

/-- Node offset in `{-1, 0, 1}` for `i : Fin 3`. -/
def nodeOff3 (i : Fin 3) : ℝ :=
  match i with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

lemma lagrange1DBasis_sum (z : ℝ) :
    ∑ i : Fin 3, lagrange1DBasis i z = 1 := by
  rw [Fin.sum_univ_three]
  simp [lagrange1DBasis]
  ring

lemma lagrange1DBasis_abs_sum_le {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∑ i : Fin 3, |lagrange1DBasis i z| ≤ 5 / 4 := by
  rw [Fin.sum_univ_three]
  simp only [lagrange1DBasis]
  have h1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  rw [abs_of_nonneg h1]
  by_cases hz0 : 0 ≤ z
  · have h0 : (1 / 2 : ℝ) * z * (z - 1) ≤ 0 := by nlinarith [hz0, hz.2]
    have h2 : 0 ≤ (1 / 2 : ℝ) * z * (z + 1) := by nlinarith [hz0]
    rw [abs_of_nonpos h0, abs_of_nonneg h2]
    nlinarith [sq_nonneg (z - 1 / 2)]
  · push Not at hz0
    have h0 : 0 ≤ (1 / 2 : ℝ) * z * (z - 1) := by nlinarith [hz0, hz.1]
    have h2 : (1 / 2 : ℝ) * z * (z + 1) ≤ 0 := by nlinarith [hz0, hz.1]
    rw [abs_of_nonneg h0, abs_of_nonpos h2]
    nlinarith [sq_nonneg (z + 1 / 2)]

/-- 1D quadratic Lagrange interpolant of `f` on `[x₀ - h, x₀ + h]` at `x₀ + z * h`. -/
def lagrange1D (f : ℝ → ℝ) (x₀ h z : ℝ) : ℝ :=
  ∑ i : Fin 3, lagrange1DBasis i z * f (x₀ + nodeOff3 i * h)

lemma lagrange1D_expand (f : ℝ → ℝ) (x₀ h z : ℝ) :
    lagrange1D f x₀ h z =
      (1 / 2 : ℝ) * z * (z - 1) * f (x₀ - h) +
      (1 - z ^ 2) * f x₀ +
      (1 / 2 : ℝ) * z * (z + 1) * f (x₀ + h) := by
  unfold lagrange1D
  rw [Fin.sum_univ_three]
  simp [lagrange1DBasis, nodeOff3, sub_eq_add_neg]

lemma lagrange1D_at_neg_one (f : ℝ → ℝ) (x₀ h : ℝ) :
    lagrange1D f x₀ h (-1) = f (x₀ - h) := by
  rw [lagrange1D_expand]; ring

lemma lagrange1D_at_zero (f : ℝ → ℝ) (x₀ h : ℝ) :
    lagrange1D f x₀ h 0 = f x₀ := by
  rw [lagrange1D_expand]; ring

lemma lagrange1D_at_one (f : ℝ → ℝ) (x₀ h : ℝ) :
    lagrange1D f x₀ h 1 = f (x₀ + h) := by
  rw [lagrange1D_expand]; ring

lemma abs_lagrange1D_sub_le {f g : ℝ → ℝ} {x₀ h z E : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hE : 0 ≤ E)
    (hnode : ∀ i : Fin 3, |f (x₀ + nodeOff3 i * h) - g (x₀ + nodeOff3 i * h)| ≤ E) :
    |lagrange1D f x₀ h z - lagrange1D g x₀ h z| ≤ (5 / 4 : ℝ) * E := by
  have hsub : lagrange1D f x₀ h z - lagrange1D g x₀ h z =
      ∑ i : Fin 3, lagrange1DBasis i z * (f (x₀ + nodeOff3 i * h) - g (x₀ + nodeOff3 i * h)) := by
    unfold lagrange1D
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  calc |∑ i : Fin 3, lagrange1DBasis i z * (f (x₀ + nodeOff3 i * h) - g (x₀ + nodeOff3 i * h))|
      ≤ ∑ i : Fin 3, |lagrange1DBasis i z * (f (x₀ + nodeOff3 i * h) - g (x₀ + nodeOff3 i * h))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 3, |lagrange1DBasis i z| * |f (x₀ + nodeOff3 i * h) - g (x₀ + nodeOff3 i * h)| := by
        simp_rw [abs_mul]
    _ ≤ ∑ i : Fin 3, |lagrange1DBasis i z| * E :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hnode i) (abs_nonneg _)
    _ = (∑ i : Fin 3, |lagrange1DBasis i z|) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ (5 / 4 : ℝ) * E := mul_le_mul_of_nonneg_right (lagrange1DBasis_abs_sum_le hz) hE

/-- Algebraic SOS bound `|z * (z^2 - 1)| ≤ 39 / 100` on `[-1, 1]`. -/
lemma abs_cubic_nodal_le {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |z * (z ^ 2 - 1)| ≤ 39 / 100 := by
  have hsq : (z * (z ^ 2 - 1)) ^ 2 ≤ (39 / 100 : ℝ) ^ 2 := by
    have h4 : 0 ≤ 4 - 3 * z ^ 2 := by nlinarith [hz.1, hz.2]
    have h427 : (z * (z ^ 2 - 1)) ^ 2 ≤ 4 / 27 := by
      have hid : 4 / 27 - (z * (z ^ 2 - 1)) ^ 2 = (1 / 27 : ℝ) * (3 * z ^ 2 - 1) ^ 2 * (4 - 3 * z ^ 2) := by
        ring
      have hnn : 0 ≤ (1 / 27 : ℝ) * (3 * z ^ 2 - 1) ^ 2 * (4 - 3 * z ^ 2) := by
        positivity
      linarith
    linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Three-step Rolle's theorem: if `φ` vanishes at 4 strictly ordered points `a < b < c < d`
and has derivatives `φ'`, `φ''`, `φ'''` on `[a, d]`, then `∃ ξ ∈ Ioo a d, φ''' ξ = 0`. -/
private lemma exists_deriv3_eq_zero_of_four_zeros
    {φ φ' φ'' φ''' : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hφ_cont : ContinuousOn φ (Icc a d))
    (hφ' : ∀ x ∈ Ioo a d, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Icc a d))
    (hφ'' : ∀ x ∈ Ioo a d, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Icc a d))
    (hφ''' : ∀ x ∈ Ioo a d, HasDerivAt φ'' (φ''' x) x)
    (ha : φ a = 0) (hb : φ b = 0) (hc : φ c = 0) (hd : φ d = 0) :
    ∃ ξ ∈ Ioo a d, φ''' ξ = 0 := by
  have h1 : ∃ u₁ ∈ Ioo a b, φ' u₁ = 0 := by
    obtain ⟨u₁, hu₁, hdu₁⟩ := exists_deriv_eq_zero hab
      (hφ_cont.mono (Icc_subset_Icc le_rfl (by linarith))) (by rw [ha, hb])
    exact ⟨u₁, hu₁, (hφ' u₁ ⟨hu₁.1, by linarith [hu₁.2]⟩).deriv ▸ hdu₁⟩
  have h2 : ∃ u₂ ∈ Ioo b c, φ' u₂ = 0 := by
    obtain ⟨u₂, hu₂, hdu₂⟩ := exists_deriv_eq_zero hbc
      (hφ_cont.mono (Icc_subset_Icc hab.le hcd.le)) (by rw [hb, hc])
    exact ⟨u₂, hu₂, (hφ' u₂ ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩).deriv ▸ hdu₂⟩
  have h3 : ∃ u₃ ∈ Ioo c d, φ' u₃ = 0 := by
    obtain ⟨u₃, hu₃, hdu₃⟩ := exists_deriv_eq_zero hcd
      (hφ_cont.mono (Icc_subset_Icc (by linarith) le_rfl)) (by rw [hc, hd])
    exact ⟨u₃, hu₃, (hφ' u₃ ⟨by linarith [hu₃.1], hu₃.2⟩).deriv ▸ hdu₃⟩
  rcases h1 with ⟨u₁, hu₁, hφ'u₁⟩
  rcases h2 with ⟨u₂, hu₂, hφ'u₂⟩
  rcases h3 with ⟨u₃, hu₃, hφ'u₃⟩
  have hu12 : u₁ < u₂ := lt_trans hu₁.2 hu₂.1
  have hu23 : u₂ < u₃ := lt_trans hu₂.2 hu₃.1
  have h4 : ∃ v₁ ∈ Ioo u₁ u₂, φ'' v₁ = 0 := by
    obtain ⟨v₁, hv₁, hdv₁⟩ := exists_deriv_eq_zero hu12
      (hφ'_cont.mono (Icc_subset_Icc hu₁.1.le (by linarith [hu₂.2]))) (by rw [hφ'u₁, hφ'u₂])
    exact ⟨v₁, hv₁, (hφ'' v₁ ⟨by linarith [hu₁.1, hv₁.1], by linarith [hu₂.2, hv₁.2]⟩).deriv ▸ hdv₁⟩
  have h5 : ∃ v₂ ∈ Ioo u₂ u₃, φ'' v₂ = 0 := by
    obtain ⟨v₂, hv₂, hdv₂⟩ := exists_deriv_eq_zero hu23
      (hφ'_cont.mono (Icc_subset_Icc (by linarith [hu₂.1]) hu₃.2.le)) (by rw [hφ'u₂, hφ'u₃])
    exact ⟨v₂, hv₂, (hφ'' v₂ ⟨by linarith [hu₂.1, hv₂.1], by linarith [hu₃.2, hv₂.2]⟩).deriv ▸ hdv₂⟩
  rcases h4 with ⟨v₁, hv₁, hφ''v₁⟩
  rcases h5 with ⟨v₂, hv₂, hφ''v₂⟩
  have hv12 : v₁ < v₂ := lt_trans hv₁.2 hv₂.1
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_zero hv12
    (hφ''_cont.mono (Icc_subset_Icc (by linarith [hu₁.1, hv₁.1]) (by linarith [hu₃.2, hv₂.2])))
    (by rw [hφ''v₁, hφ''v₂])
  have hξ_in : ξ ∈ Ioo a d := ⟨by linarith [hu₁.1, hv₁.1, hξ.1], by linarith [hu₃.2, hv₂.2, hξ.2]⟩
  exact ⟨ξ, hξ_in, (hφ''' ξ hξ_in).deriv ▸ hdξ⟩

/-- Exact 1D Cauchy remainder bound for quadratic Lagrange interpolation on `[x₀ - h, x₀ + h]`:
if `f` has derivatives `f'`, `f''`, `f'''` on `[x₀ - h, x₀ + h]` with `|f'''| ≤ M₃`, then
`|f (x₀ + z * h) - lagrange1D f x₀ h z| ≤ (13 / 200) * h ^ 3 * M₃` for all `z ∈ [-1, 1]`. -/
theorem abs_sub_lagrange1D_le {f f' f'' f''' : ℝ → ℝ} {x₀ h z M₃ : ℝ}
    (hh : 0 < h) (hz : z ∈ Icc (-1 : ℝ) 1) (hM₃ : 0 ≤ M₃)
    (hf_cont : ContinuousOn f (Icc (x₀ - h) (x₀ + h)))
    (hf' : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (x₀ - h) (x₀ + h)))
    (hf'' : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (x₀ - h) (x₀ + h)))
    (hf''' : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt f'' (f''' t) t)
    (hbound : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), |f''' t| ≤ M₃) :
    |f (x₀ + z * h) - lagrange1D f x₀ h z| ≤ (13 / 200 : ℝ) * h ^ 3 * M₃ := by
  by_cases hz_node : z = -1 ∨ z = 0 ∨ z = 1
  · rcases hz_node with rfl | rfl | rfl
    · rw [lagrange1D_at_neg_one]; simp [sub_eq_add_neg]; positivity
    · rw [lagrange1D_at_zero]; simp; positivity
    · rw [lagrange1D_at_one]; simp; positivity
  · push Not at hz_node
    rcases hz_node with ⟨hz_m1, hz_0, hz_1⟩
    set x := x₀ + z * h
    set ω_x := (x - (x₀ - h)) * (x - x₀) * (x - (x₀ + h))
    have hω_eq : ω_x = h ^ 3 * (z * (z ^ 2 - 1)) := by dsimp [ω_x, x]; ring
    have hω_ne : ω_x ≠ 0 := by
      rw [hω_eq]
      refine mul_ne_zero (pow_ne_zero 3 hh.ne') ?_
      refine mul_ne_zero hz_0 ?_
      intro hsq
      have : (z - 1) * (z + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hz_1 (by linarith)
      · exact hz_m1 (by linarith)
    set K : ℝ := (f x - lagrange1D f x₀ h z) / ω_x
    -- Define φ(t) = f(t) - P(t) - K * (t - (x₀ - h)) * (t - x₀) * (t - (x₀ + h))
    let P : ℝ → ℝ := fun t => lagrange1D f x₀ h ((t - x₀) / h)
    let ω : ℝ → ℝ := fun t => (t - (x₀ - h)) * (t - x₀) * (t - (x₀ + h))
    let φ : ℝ → ℝ := fun t => f t - P t - K * ω t
    -- Explicit coefficients of P(t) = c₀ + c₁*(t - x₀) + c₂*(t - x₀)^2
    let c₀ : ℝ := f x₀
    let c₁ : ℝ := (f (x₀ + h) - f (x₀ - h)) / (2 * h)
    let c₂ : ℝ := (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / (2 * h ^ 2)
    have hP_eq : ∀ t : ℝ, P t = c₀ + c₁ * (t - x₀) + c₂ * (t - x₀) ^ 2 := by
      intro t
      dsimp only [P, c₀, c₁, c₂]
      rw [lagrange1D_expand]
      field_simp [hh.ne']
      ring
    let P' : ℝ → ℝ := fun t => c₁ + 2 * c₂ * (t - x₀)
    let P'' : ℝ → ℝ := fun _ => 2 * c₂
    let ω' : ℝ → ℝ := fun t => 3 * (t - x₀) ^ 2 - h ^ 2
    let ω'' : ℝ → ℝ := fun t => 6 * (t - x₀)
    have hω_poly : ∀ t : ℝ, ω t = (t - x₀) ^ 3 - h ^ 2 * (t - x₀) := by
      intro t; dsimp [ω]; ring
    have hP_d1 : ∀ t : ℝ, HasDerivAt P (P' t) t := by
      intro t
      have h1 : HasDerivAt (fun s => c₀ + c₁ * (s - x₀) + c₂ * (s - x₀) ^ 2) (P' t) t := by
        have hs : HasDerivAt (fun s => s - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
        have hsq : HasDerivAt (fun s => (s - x₀) ^ 2) (2 * (t - x₀) ^ (2 - 1) * 1) t := hs.pow 2
        have hlin : HasDerivAt (fun s => c₁ * (s - x₀)) (c₁ * 1) t := hs.const_mul c₁
        have hq : HasDerivAt (fun s => c₂ * (s - x₀) ^ 2) (c₂ * (2 * (t - x₀) ^ (2 - 1) * 1)) t :=
          hsq.const_mul c₂
        convert ((hasDerivAt_const t c₀).add hlin).add hq using 1
        dsimp [P']; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hP_eq)
    have hP_d2 : ∀ t : ℝ, HasDerivAt P' (P'' t) t := by
      intro t
      have hs : HasDerivAt (fun s => s - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      convert (hasDerivAt_const t c₁).add (hs.const_mul (2 * c₂)) using 1
      dsimp [P'']; ring
    have hP_d3 : ∀ t : ℝ, HasDerivAt P'' 0 t := fun t => hasDerivAt_const t (2 * c₂)
    have hω_d1 : ∀ t : ℝ, HasDerivAt ω (ω' t) t := by
      intro t
      have h1 : HasDerivAt (fun s => (s - x₀) ^ 3 - h ^ 2 * (s - x₀)) (ω' t) t := by
        have hs : HasDerivAt (fun s => s - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
        convert (hs.pow 3).sub (hs.const_mul (h ^ 2)) using 1
        dsimp [ω']; ring
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hω_poly)
    have hω_d2 : ∀ t : ℝ, HasDerivAt ω' (ω'' t) t := by
      intro t
      have hs : HasDerivAt (fun s => s - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      convert ((hs.pow 2).const_mul 3).sub (hasDerivAt_const t (h ^ 2)) using 1
      dsimp [ω'']; ring
    have hω_d3 : ∀ t : ℝ, HasDerivAt ω'' 6 t := by
      intro t
      have hs : HasDerivAt (fun s => s - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      convert hs.const_mul 6 using 1; ring
    let φ' : ℝ → ℝ := fun t => f' t - P' t - K * ω' t
    let φ'' : ℝ → ℝ := fun t => f'' t - P'' t - K * ω'' t
    let φ''' : ℝ → ℝ := fun t => f''' t - 6 * K
    have hφ_cont : ContinuousOn φ (Icc (x₀ - h) (x₀ + h)) := by
      refine (hf_cont.sub ?_).sub (continuousOn_const.mul ?_)
      · exact (continuous_iff_continuousAt.mpr fun t => (hP_d1 t).continuousAt).continuousOn
      · exact (continuous_iff_continuousAt.mpr fun t => (hω_d1 t).continuousAt).continuousOn
    have hφ'_cont : ContinuousOn φ' (Icc (x₀ - h) (x₀ + h)) := by
      refine (hf'_cont.sub ?_).sub (continuousOn_const.mul ?_)
      · exact (continuous_iff_continuousAt.mpr fun t => (hP_d2 t).continuousAt).continuousOn
      · exact (continuous_iff_continuousAt.mpr fun t => (hω_d2 t).continuousAt).continuousOn
    have hφ''_cont : ContinuousOn φ'' (Icc (x₀ - h) (x₀ + h)) := by
      refine (hf''_cont.sub ?_).sub (continuousOn_const.mul ?_)
      · exact (continuous_iff_continuousAt.mpr fun t => (hP_d3 t).continuousAt).continuousOn
      · exact (continuous_iff_continuousAt.mpr fun t => (hω_d3 t).continuousAt).continuousOn
    have hφ_d1 : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt φ (φ' t) t := fun t ht =>
      ((hf' t ht).sub (hP_d1 t)).sub ((hω_d1 t).const_mul K)
    have hφ_d2 : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt φ' (φ'' t) t := fun t ht =>
      ((hf'' t ht).sub (hP_d2 t)).sub ((hω_d2 t).const_mul K)
    have hφ_d3 : ∀ t ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt φ'' (φ''' t) t := fun t ht => by
      have heq : φ''' t = f''' t - 0 - K * 6 := by dsimp [φ''']; ring
      rw [heq]
      exact ((hf''' t ht).sub (hP_d3 t)).sub ((hω_d3 t).const_mul K)
    have hφ_m1 : φ (x₀ - h) = 0 := by
      dsimp only [φ, P, ω]
      have hz1 : (x₀ - h - x₀) / h = -1 := by field_simp [hh.ne']; ring
      rw [hz1, lagrange1D_at_neg_one]; ring
    have hφ_0 : φ x₀ = 0 := by
      dsimp only [φ, P, ω]
      have hz0 : (x₀ - x₀) / h = 0 := by simp
      rw [hz0, lagrange1D_at_zero]; ring
    have hφ_1 : φ (x₀ + h) = 0 := by
      dsimp only [φ, P, ω]
      have hz2 : (x₀ + h - x₀) / h = 1 := by field_simp [hh.ne']; ring
      rw [hz2, lagrange1D_at_one]; ring
    have hφ_x : φ x = 0 := by
      dsimp only [φ, P, ω, K]
      have hzx : (x - x₀) / h = z := by dsimp [x]; field_simp [hh.ne']; ring
      rw [hzx]
      change f x - lagrange1D f x₀ h z - (f x - lagrange1D f x₀ h z) / ω_x * ω_x = 0
      rw [div_mul_cancel₀ _ hω_ne, sub_self]
    -- Split on whether x < x₀ or x₀ < x to apply 3-step Rolle
    have hex : ∃ ξ ∈ Ioo (x₀ - h) (x₀ + h), φ''' ξ = 0 := by
      have hz_lt1 : z < 1 := lt_of_le_of_ne hz.2 hz_1
      have hz_gtm1 : -1 < z := lt_of_le_of_ne hz.1 hz_m1.symm
      by_cases hx0 : z < 0
      · exact exists_deriv3_eq_zero_of_four_zeros
          (by dsimp [x]; nlinarith) (by dsimp [x]; nlinarith) (by linarith)
          hφ_cont hφ_d1 hφ'_cont hφ_d2 hφ''_cont hφ_d3 hφ_m1 hφ_x hφ_0 hφ_1
      · have hx0' : 0 < z := lt_of_le_of_ne (not_lt.mp hx0) hz_0.symm
        exact exists_deriv3_eq_zero_of_four_zeros
          (by linarith) (by dsimp [x]; nlinarith) (by dsimp [x]; nlinarith)
          hφ_cont hφ_d1 hφ'_cont hφ_d2 hφ''_cont hφ_d3 hφ_m1 hφ_0 hφ_x hφ_1
    rcases hex with ⟨ξ, hξ, hφ'''ξ⟩
    have hK_eq : K = f''' ξ / 6 := by
      dsimp only [φ'''] at hφ'''ξ; linarith
    have hdiff : f x - lagrange1D f x₀ h z = K * ω_x := by
      dsimp only [K]; rw [div_mul_cancel₀ _ hω_ne]
    rw [hdiff, hK_eq, hω_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_mul, abs_of_pos (pow_pos hh 3)]
    have hbξ : |f''' ξ| ≤ M₃ := hbound ξ hξ
    have hnod := abs_cubic_nodal_le hz
    have hprod : |f''' ξ| / 6 * (h ^ 3 * |z * (z ^ 2 - 1)|) ≤
        M₃ / 6 * (h ^ 3 * (39 / 100)) := by
      refine mul_le_mul (div_le_div_of_nonneg_right hbξ (by norm_num))
        (mul_le_mul_of_nonneg_left hnod (pow_pos hh 3).le)
        (by positivity) (by positivity)
    linarith

/-! ## Section 2: 2D Tensor-Product `Q2` Interpolation (`interpQ2`) -/

/-- 2D tensor-product `Q2` interpolant of `f` on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`. -/
def interpQ2 (f : ℝ → ℝ → ℝ) (x₀ y₀ h zx zy : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    lagrange1DBasis i zx * lagrange1DBasis j zy *
      f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)

lemma interpQ2_eq_iter (f : ℝ → ℝ → ℝ) (x₀ y₀ h zx zy : ℝ) :
    interpQ2 f x₀ y₀ h zx zy =
      lagrange1D (fun x => lagrange1D (fun y => f x y) y₀ h zy) x₀ h zx := by
  unfold interpQ2 lagrange1D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact `25 / 16` Lebesgue bound for 2D `Q2` interpolation. -/
theorem abs_interpQ2_sub_le {f g : ℝ → ℝ → ℝ} {x₀ y₀ h zx zy E : ℝ}
    (hzx : zx ∈ Icc (-1 : ℝ) 1) (hzy : zy ∈ Icc (-1 : ℝ) 1) (hE : 0 ≤ E)
    (hnode : ∀ i j : Fin 3,
      |f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h) -
        g (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)| ≤ E) :
    |interpQ2 f x₀ y₀ h zx zy - interpQ2 g x₀ y₀ h zx zy| ≤ (25 / 16 : ℝ) * E := by
  rw [interpQ2_eq_iter, interpQ2_eq_iter]
  have hinner : ∀ i : Fin 3,
      |lagrange1D (fun y => f (x₀ + nodeOff3 i * h) y) y₀ h zy -
        lagrange1D (fun y => g (x₀ + nodeOff3 i * h) y) y₀ h zy| ≤ (5 / 4 : ℝ) * E :=
    fun i => abs_lagrange1D_sub_le hzy hE (fun j => hnode i j)
  have houter := abs_lagrange1D_sub_le
    (f := fun x => lagrange1D (fun y => f x y) y₀ h zy)
    (g := fun x => lagrange1D (fun y => g x y) y₀ h zy)
    (x₀ := x₀) (h := h) hzx (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) * E) hinner
  linarith

/-- Exact 2D `Q2` `$C^3$` error bound:
`|f(x₀ + zx*h, y₀ + zy*h) - interpQ2 f x₀ y₀ h zx zy| ≤ (13 / 200) * h^3 * (M3x + (5 / 4) * M3y)`. -/
theorem abs_sub_interpQ2_le {f : ℝ → ℝ → ℝ} {x₀ y₀ h zx zy M3x M3y : ℝ}
    (hh : 0 < h) (hzx : zx ∈ Icc (-1 : ℝ) 1) (hM3y : 0 ≤ M3y)
    (h1Dx : |f (x₀ + zx * h) (y₀ + zy * h) -
        lagrange1D (fun x => f x (y₀ + zy * h)) x₀ h zx| ≤ (13 / 200 : ℝ) * h ^ 3 * M3x)
    (h1Dy : ∀ i : Fin 3,
        |f (x₀ + nodeOff3 i * h) (y₀ + zy * h) -
          lagrange1D (fun y => f (x₀ + nodeOff3 i * h) y) y₀ h zy| ≤
            (13 / 200 : ℝ) * h ^ 3 * M3y) :
    |f (x₀ + zx * h) (y₀ + zy * h) - interpQ2 f x₀ y₀ h zx zy| ≤
      (13 / 200 : ℝ) * h ^ 3 * (M3x + (5 / 4 : ℝ) * M3y) := by
  rw [interpQ2_eq_iter]
  have h2 := abs_lagrange1D_sub_le
    (f := fun x => f x (y₀ + zy * h))
    (g := fun x => lagrange1D (fun y => f x y) y₀ h zy)
    (x₀ := x₀) (h := h) hzx
    (by positivity : (0 : ℝ) ≤ (13 / 200 : ℝ) * h ^ 3 * M3y) h1Dy
  have htri :
      |f (x₀ + zx * h) (y₀ + zy * h) -
          lagrange1D (fun x => lagrange1D (fun y => f x y) y₀ h zy) x₀ h zx| ≤
        |f (x₀ + zx * h) (y₀ + zy * h) -
          lagrange1D (fun x => f x (y₀ + zy * h)) x₀ h zx| +
        |lagrange1D (fun x => f x (y₀ + zy * h)) x₀ h zx -
          lagrange1D (fun x => lagrange1D (fun y => f x y) y₀ h zy) x₀ h zx| := by
    have heq : f (x₀ + zx * h) (y₀ + zy * h) -
          lagrange1D (fun x => lagrange1D (fun y => f x y) y₀ h zy) x₀ h zx =
        (f (x₀ + zx * h) (y₀ + zy * h) - lagrange1D (fun x => f x (y₀ + zy * h)) x₀ h zx) +
        (lagrange1D (fun x => f x (y₀ + zy * h)) x₀ h zx -
          lagrange1D (fun x => lagrange1D (fun y => f x y) y₀ h zy) x₀ h zx) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith

/-! ## Section 3: 2D Split-Diagonal 6-Node `P2` Interpolation (`interpTriP2`) -/

/-- 6-node `P2` triangle basis evaluated at barycentric coordinates `(l₁, l₂, l₃)` (`l₁ + l₂ + l₃ = 1`).
Returns the sum of `|N_k|` bound `≤ 5 / 3` on the standard simplex. -/
lemma p2Triangle_lebesgue_le {l₁ l₂ l₃ : ℝ}
    (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂) (h3 : 0 ≤ l₃) (hsum : l₁ + l₂ + l₃ = 1) :
    |l₁ * (2 * l₁ - 1)| + |l₂ * (2 * l₂ - 1)| + |l₃ * (2 * l₃ - 1)| +
      |4 * l₁ * l₂| + |4 * l₂ * l₃| + |4 * l₃ * l₁| ≤ 5 / 3 := by
  rw [abs_of_nonneg (by positivity : 0 ≤ 4 * l₁ * l₂),
    abs_of_nonneg (by positivity : 0 ≤ 4 * l₂ * l₃),
    abs_of_nonneg (by positivity : 0 ≤ 4 * l₃ * l₁)]
  -- Each |l_i (2 l_i - 1)| = l_i (1 - 2 l_i) if l_i ≤ 1/2, else l_i (2 l_i - 1).
  -- At most one of l₁, l₂, l₃ can exceed 1/2.
  by_cases c1 : l₁ ≤ 1 / 2 <;> by_cases c2 : l₂ ≤ 1 / 2 <;> by_cases c3 : l₃ ≤ 1 / 2
  · rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
    -- Sum = (l1+l2+l3) - 2(l1^2+l2^2+l3^2) + 4(l1 l2 + l2 l3 + l3 l1)
    --     = 1 + 2(l1+l2+l3)^2 - 4(l1^2+l2^2+l3^2) = 3 - 4(l1^2+l2^2+l3^2)
    --     <= 3 - 4/3 = 5/3 since 3(l1^2+l2^2+l3^2) >= (l1+l2+l3)^2 = 1!
    nlinarith [sq_nonneg (l₁ - l₂), sq_nonneg (l₂ - l₃), sq_nonneg (l₃ - l₁)]
  · push Not at c3
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]
    -- Sum = 1 + 4 l3^2 - 2 l3 - 2(l1^2+l2^2) + 4(l1 l2 + l2 l3 + l3 l1)
    --     = 1 + 2 l3 (2 l3 - 1) - 2(l1 - l2)^2 + 4 l3 (1 - l3) = 1 + 2 l3 - 2(l1 - l2)^2?
    -- Wait: check at l3 = 1, l1 = l2 = 0: sum = 1 <= 5/3!
    -- Simplify: -(l1(2l1-1)) - (l2(2l2-1)) + l3(2l3-1) + 4(l1 l2 + l2 l3 + l3 l1)
    --   = 1 - 2 l3 + 2 l3^2 - 2(l1-l2)^2 + 4 l3(1-l3) = 1 + 2 l3(1 - l3) - 2(l1-l2)^2 <= 1 + 1/2 = 3/2 <= 5/3!
    nlinarith [sq_nonneg (l₁ - l₂), sq_nonneg (l₃ - 1 / 2)]
  · push Not at c2
    rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]
    nlinarith [sq_nonneg (l₁ - l₃), sq_nonneg (l₂ - 1 / 2)]
  · linarith
  · push Not at c1
    rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
    nlinarith [sq_nonneg (l₂ - l₃), sq_nonneg (l₁ - 1 / 2)]
  · linarith
  · linarith
  · linarith

/-- Split-diagonal 6-node `P2` basis on `[-1, 1]^2`, matching `eval_tri_9` in the reference verifier. -/
noncomputable def triP2Basis (i j : Fin 3) (zx zy : ℝ) : ℝ :=
  if zy ≤ zx then
    let l₁ := (1 - zx) / 2
    let l₂ := (zx - zy) / 2
    let l₃ := (1 + zy) / 2
    match i.val, j.val with
    | 0, 0 => l₁ * (2 * l₁ - 1)
    | 2, 2 => l₃ * (2 * l₃ - 1)
    | 1, 1 => 4 * l₁ * l₃
    | 2, 0 => l₂ * (2 * l₂ - 1)
    | 1, 0 => 4 * l₁ * l₂
    | 2, 1 => 4 * l₂ * l₃
    | _, _ => 0
  else
    let l₁ := (1 - zy) / 2
    let l₂ := (zy - zx) / 2
    let l₃ := (1 + zx) / 2
    match i.val, j.val with
    | 0, 0 => l₁ * (2 * l₁ - 1)
    | 2, 2 => l₃ * (2 * l₃ - 1)
    | 1, 1 => 4 * l₁ * l₃
    | 0, 2 => l₂ * (2 * l₂ - 1)
    | 0, 1 => 4 * l₁ * l₂
    | 1, 2 => 4 * l₂ * l₃
    | _, _ => 0

/-- 2D split-diagonal `P2` interpolant on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`. -/
noncomputable def interpTriP2 (f : ℝ → ℝ → ℝ) (x₀ y₀ h zx zy : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    triP2Basis i j zx zy * f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)

lemma triP2Basis_abs_sum_le {zx zy : ℝ} (hzx : zx ∈ Icc (-1 : ℝ) 1) (hzy : zy ∈ Icc (-1 : ℝ) 1) :
    ∑ i : Fin 3, ∑ j : Fin 3, |triP2Basis i j zx zy| ≤ 5 / 3 := by
  simp only [Fin.sum_univ_three]
  by_cases hle : zy ≤ zx
  · simp only [triP2Basis, hle, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, abs_zero,
      add_zero]
    have h := p2Triangle_lebesgue_le
      (l₁ := (1 - zx) / 2) (l₂ := (zx - zy) / 2) (l₃ := (1 + zy) / 2)
      (by linarith [hzx.2]) (by linarith) (by linarith [hzy.1]) (by ring)
    have hcomm : 4 * ((1 + zy) / 2) * ((1 - zx) / 2) = 4 * ((1 - zx) / 2) * ((1 + zy) / 2) := by ring
    rw [hcomm] at h
    linarith
  · simp only [triP2Basis, hle, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, abs_zero,
      add_zero, zero_add]
    have h := p2Triangle_lebesgue_le
      (l₁ := (1 - zy) / 2) (l₂ := (zy - zx) / 2) (l₃ := (1 + zx) / 2)
      (by linarith [hzy.2]) (by linarith) (by linarith [hzx.1]) (by ring)
    have hcomm : 4 * ((1 + zx) / 2) * ((1 - zy) / 2) = 4 * ((1 - zy) / 2) * ((1 + zx) / 2) := by ring
    rw [hcomm] at h
    linarith

/-- Exact `5 / 3` Lebesgue bound for 2D split-diagonal `P2` interpolation. -/
theorem abs_interpTriP2_sub_le {f g : ℝ → ℝ → ℝ} {x₀ y₀ h zx zy E : ℝ}
    (hzx : zx ∈ Icc (-1 : ℝ) 1) (hzy : zy ∈ Icc (-1 : ℝ) 1) (hE : 0 ≤ E)
    (hnode : ∀ i j : Fin 3,
      |f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h) -
        g (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)| ≤ E) :
    |interpTriP2 f x₀ y₀ h zx zy - interpTriP2 g x₀ y₀ h zx zy| ≤ (5 / 3 : ℝ) * E := by
  have hsub : interpTriP2 f x₀ y₀ h zx zy - interpTriP2 g x₀ y₀ h zx zy =
      ∑ i : Fin 3, ∑ j : Fin 3,
        triP2Basis i j zx zy *
          (f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h) -
            g (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)) := by
    unfold interpTriP2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]
  calc |∑ i : Fin 3, ∑ j : Fin 3, triP2Basis i j zx zy *
          (f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h) -
            g (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h))|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |triP2Basis i j zx zy| *
          |f (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h) -
            g (x₀ + nodeOff3 i * h) (y₀ + nodeOff3 j * h)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |triP2Basis i j zx zy| * E :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hnode i j) (abs_nonneg _)
    _ = (∑ i : Fin 3, ∑ j : Fin 3, |triP2Basis i j zx zy|) * E := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (5 / 3 : ℝ) * E := mul_le_mul_of_nonneg_right (triP2Basis_abs_sum_le hzx hzy) hE

end

end TruthMines.UnconditionalPrimeGaps
