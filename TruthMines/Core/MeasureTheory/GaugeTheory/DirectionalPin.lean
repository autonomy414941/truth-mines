module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Directional factor-two pins and the hidden-link bound

In unit quaternion coordinates a directional pin averages one even
transverse link and the two odd neighbors transported into its frame.
The local estimate below can be summed over an arbitrary collection
of triples.  The cyclic version retains the coarse plaquette term and
uses independent isometries to identify adjacent frames.

The second estimate replaces both incident kinetic terms by a common
shift, with an explicit angular price.  It avoids division by the
magnitude of the pin, even when that magnitude is zero.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit-sphere Wilson cost for two carried links. -/
def loss (x y : E) : ℝ := 1 - ⟪x,y⟫

/-- Average of the even link and the two odd neighbors. -/
def mean (a u v : E) : E := (1/4 : ℝ) • ((2 : ℝ) • a + u + v)

/-- Classical cost of the two legs and one pin at relative strength η. -/
def energy (η : ℝ) (a u v V : E) : ℝ :=
  loss a u + loss a v + η * (‖mean a u v‖ - ⟪V,mean a u v⟫)

theorem loss_nonneg {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : 0 ≤ loss x y :=
  sub_nonneg.mpr (real_inner_le_one_of_norm_eq_one hx hy)

theorem twice_loss {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 * loss x y = ‖x-y‖^2 := by
  rw [norm_sub_sq_real, hx, hy, loss]
  ring

private theorem linear {x y : E} (hx : ‖x‖ ≤ 1) : ⟪x,y⟫ ≤ ‖y‖ :=
  (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

/-- Each triple pays twice for its even link and once for each odd neighbor. -/
theorem local_floor {η : ℝ} {a u v V : E} (hη : 4 ≤ η)
    (ha : ‖a‖ = 1) (hV : ‖V‖ = 1) :
    2 * loss V a + loss V u + loss V v ≤ energy η a u v V := by
  have h := linear (y := mean a u v) ha.le
  have h' := mul_le_mul_of_nonneg_right hη
    (sub_nonneg.mpr (linear (y := mean a u v) hV.le))
  simp only [energy, loss, mean, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, ha] at h h' ⊢
  linarith

theorem odd_payments {V W u : E} (hV : ‖V‖ = 1) (hW : ‖W‖ = 1) (hu : ‖u‖ = 1) :
    loss V u + loss W u =
      loss V W / 2 + ‖u - (1/2 : ℝ) • (V+W)‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, inner_add_right, norm_smul,
    mul_pow, norm_add_sq_real, hu, hV, hW, Real.norm_eq_abs, abs_of_pos (by norm_num),
    real_inner_comm V u, real_inner_comm W u]
  unfold loss
  ring

/-- A periodic row in arbitrary local frames.  The operator T i carries the
link at the next coarse site to the frame at i. -/
theorem row_floor {ι : Type*} [Fintype ι] (s : Equiv.Perm ι)
    (T : ι → E ≃ₗᵢ[ℝ] E) (a u V : ι → E) {η : ℝ} (hη : 4 ≤ η)
    (ha : ∀ i, ‖a i‖ = 1) (hu : ∀ i, ‖u i‖ = 1) (hV : ∀ i, ‖V i‖ = 1) :
    (∑ i, (loss (V i) (T i (V (s i))) / 2 + ‖V i - a i‖^2 +
       ‖u i - (1/2 : ℝ) • (V i + T i (V (s i)))‖^2)) ≤
    ∑ i, energy η (a i) (u i) ((T (s.symm i)).symm (u (s.symm i))) (V i) := by
  let tail := fun i => loss (V i) ((T (s.symm i)).symm (u (s.symm i)))
  have he (i : ι) : tail (s i) = loss (T i (V (s i))) (u i) := by
    simp only [tail, s.symm_apply_apply, loss]
    have h := (T i).inner_map_map (V (s i)) ((T i).symm (u i))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h]
  calc
    _ = ∑ i, ((2 * loss (V i) (a i) + loss (V i) (u i)) + tail (s i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he, twice_loss (hV i) (ha i)]
      linarith [odd_payments (hV i) (show ‖T i (V (s i))‖ = 1 by simp [hV]) (hu i)]
    _ = ∑ i, ((2 * loss (V i) (a i) + loss (V i) (u i)) + tail i) := by
      simp only [Finset.sum_add_distrib, Equiv.sum_comp s tail]
    _ ≤ _ := Finset.sum_le_sum fun i _ => local_floor hη (ha i) (hV i)

/-- Linear minorant parameter for the norm of the average. -/
def dual (a V : E) (r : ℝ) := (1/2 : ℝ) • (a + (2-r) • V)

theorem dual_norm {a V : E} {r : ℝ} (ha : ‖a‖ = 1) (hV : ‖V‖ = 1)
    (hl : (1+⟪a,V⟫)/2 ≤ r) (hr : r ≤ 1) : ‖dual a V r‖ ≤ 1 := by
  have h : 0 ≤ 2-r := by linarith
  have ht : ‖dual a V r‖^2 ≤ 1 := by
    rw [dual, norm_smul, mul_pow, norm_add_sq_real, real_inner_smul_right,
      norm_smul, hV, ha, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h, abs_of_pos (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hl h, sq_nonneg (1-r)]
  nlinarith [sq_nonneg (‖dual a V r‖-1)]

/-- Simultaneous shift of the two Wilson kinetic factors. -/
theorem shifted_legs {a u v V : E} {r : ℝ} (ha : ‖a‖ = 1) (hV : ‖V‖ = 1)
    (hl : (1+⟪a,V⟫)/2 ≤ r) (hr : r ≤ 1) :
    2 * (1-r*⟪V,a⟫) + (1-r*⟪V,u⟫) + (1-r*⟪V,v⟫) ≤
      energy 8 a u v V := by
  have h := linear (y := mean a u v) (dual_norm ha hV hl hr)
  simp only [energy, dual, mean, loss, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha] at h ⊢
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectionalPin
