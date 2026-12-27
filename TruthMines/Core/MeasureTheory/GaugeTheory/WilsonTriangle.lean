module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalTriangle
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExitGeometry

/-!
# The three-slab decision on a Wilson near cube

There are two distinct uses. For actual Wilson powers the trial-vector
estimate feeds the excitation route directly. An auxiliary pair can
instead have an indefinite self-adjoint slab. It needs a bound on the
operator norm from the long partition function and a comparison on the
two partition functions with the common volume term removed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open scoped InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open SlabTriangle WilsonShapeTwo WilsonThermal WilsonTransfer

namespace WilsonShapeTwo

variable {N s : ℕ} [NeZero s] {β : ℝ}

/-- A single centered cubic estimate on the original Wilson transfer,
using any normalized physical vector at this spatial size. -/
theorem near_three_trial (hβ : 0 ≤ β)
    {e : gaugeFixed (S := axes (4*s) (4*s) (4*s)) (N := N)}
    (he : ‖e‖ = 1)
    (hc : centered (spatialPhysicalWilsonTransfer β ^ s) e
      (box N β (3*s) (4*s) (4*s) (4*s)) ≤
      0.00255 * trial (spatialPhysicalWilsonTransfer β ^ s) e ^ 3) :
    seam N β (3*s) ≤ 0.03 := by
  let T := transfer N (axes (4*s) (4*s) (4*s)) hβ
  apply near3.mode hβ
  exact T.triangle_mode_of_eq he (by norm_num : (0:ℝ) ≤ 0.00255)
    (op_eq N (axes (4*s) (4*s) (4*s)) hβ)
    (to_box N (3*s) (4*s) (4*s) (4*s) hβ) hc

end WilsonShapeTwo

namespace WilsonSlabExit

/-- Data needed from one common auxiliary transfer. The sixth-power
bound allows using the trace of the sixth power. It is also possible
to certify a smaller value of l from an independent estimate. -/
structure Triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : Pair) (T : H →L[ℂ] H) (e : H) (l : ℝ) : Prop where
  unit : ‖e‖ = 1
  symm : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ
  norm : ∀ v, ‖T v‖ ≤ l * ‖v‖
  long : l^6 ≤ Q.big

namespace Triangle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q P : Pair} {T : H →L[ℂ] H} {e : H} {l x f : ℝ}

theorem nonneg (h : Triangle Q T e l) : 0 ≤ l := by
  simpa only [h.unit, mul_one] using (norm_nonneg _).trans (h.norm e)

theorem short_ratio (h : Triangle Q T e l) (ht : Q.small ≤ (1+x)*l^3) :
    Q.small^2 / Q.big ≤ (1+x)^2 := by
  rw [div_le_iff₀ Q.b]
  have hp := pow_le_pow_left₀ Q.s.le ht 2
  rw [mul_pow, ← pow_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left h.long (sq_nonneg _))

theorem ratio (h : Triangle Q T e l) (hx : 0 ≤ x)
    (hc : centered T e Q.small ≤ x * trial T e ^ 3) :
    Q.small^2 / Q.big ≤ (1+x)^2 :=
  h.short_ratio (trace_le h.unit h.symm (rayleigh_of_norm h.norm) hx hc)

theorem matched (hm : Match P Q f) (hr : Q.small^2 / Q.big ≤ (1+x)^2) :
    P.small^2 / P.big ≤ (1+x)^2 * Real.exp f := by
  have h := Real.exp_le_exp.mpr hm.transport
  unfold Pair.excess at h
  rw [Real.exp_add, Real.exp_log (div_pos (pow_pos P.s _) P.b),
    Real.exp_log (div_pos (pow_pos Q.s _) Q.b)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)

open WilsonBallBridge.Geometry

theorem near_three_of_match {N s : ℕ} [NeZero s] {β : ℝ} (hβ : 0 ≤ β)
    (hm : Match ((adjacent 3 0.00255).pair N β s) Q f)
    (hr : Q.small^2 / Q.big ≤ (1+x)^2)
    (hb : (1+x)^2 * Real.exp f ≤ (1+0.00255)^2) :
    seam N β (3*s) ≤ 0.03 :=
  near3.close hβ ((matched hm hr).trans hb)

theorem near_three {N s : ℕ} [NeZero s] {β : ℝ} (hβ : 0 ≤ β)
    (hm : Match ((adjacent 3 0.00255).pair N β s) Q f)
    (h : Triangle Q T e l) (hx : 0 ≤ x)
    (hc : centered T e Q.small ≤ x * trial T e ^ 3)
    (hb : (1+x)^2 * Real.exp f ≤ (1+0.00255)^2) :
    seam N β (3*s) ≤ 0.03 :=
  near_three_of_match hβ hm (h.ratio hx hc) hb

end Triangle

end WilsonSlabExit

end TruthMines.Core.MeasureTheory.GaugeTheory
