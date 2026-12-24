module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sharp affine time bound for a regular optical expansion
This step of the null focusing theorem is its real-variable comparison. -/
@[expose] public section
open Set
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics

/-- On every closed interval on which an initially contracting four-dimensional
null expansion stays regular and obeys the optical differential inequality,
the affine length is strictly smaller than the focal bound. Derivatives at
the endpoints are only one-sided. -/
theorem affine_length_lt_of_optical_inequality {a b : ℝ} (hab : a ≤ b)
    {θ d : ℝ → ℝ} (hd : ∀ s ∈ Icc a b, HasDerivWithinAt θ (d s) (Icc a b) s)
    (hineq : ∀ s ∈ interior (Icc a b), d s ≤ -(θ s ^ 2) / 2) (ha : θ a < 0) :
    b - a < -(2 / θ a) := by
  have hda : ∀ s ∈ interior (Icc a b), HasDerivAt θ (d s) s :=
    fun s hs => (hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  have hm : AntitoneOn θ (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s hs => (hd s hs).continuousWithinAt
    · exact fun s hs => (hda s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hda s hs).deriv]
      linarith [hineq s hs, sq_nonneg (θ s)]
  have hneg : ∀ s ∈ Icc a b, θ s < 0 :=
    fun s hs => lt_of_le_of_lt (hm (left_mem_Icc.mpr hab) hs hs.1) ha
  have hinv : ∀ s ∈ interior (Icc a b), HasDerivAt θ⁻¹ (-d s / θ s ^ 2) s :=
    fun s hs => (hda s hs).inv (hneg s (interior_subset hs)).ne
  have hrate : ∀ s ∈ interior (Icc a b), (1 / 2 : ℝ) ≤ deriv θ⁻¹ s := by
    intro s hs
    rw [(hinv s hs).deriv]
    apply (le_div_iff₀ (sq_pos_of_ne_zero (hneg s (interior_subset hs)).ne)).mpr
    linarith [hineq s hs]
  have hdiff := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := θ⁻¹) (fun s hs => ((hd s hs).inv (hneg s hs).ne).continuousWithinAt)
    (fun s hs => (hinv s hs).differentiableAt.differentiableWithinAt) hrate
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  change 1 / 2 * (b - a) ≤ (θ b)⁻¹ - (θ a)⁻¹ at hdiff
  rw [div_eq_mul_inv]
  linarith [inv_lt_zero.mpr (hneg b (right_mem_Icc.mpr hab))]

end TruthMines.Core.Geometry.Lorentzian.NullOptics
