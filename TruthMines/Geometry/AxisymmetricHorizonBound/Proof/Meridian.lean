module

public import TruthMines.Geometry.AxisymmetricHorizonBound.Statement
import TruthMines.Geometry.AxisymmetricHorizonBound.Proof.Squares
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set

namespace TruthMines.Geometry.AxisymmetricHorizonBound

variable {a Λ : ℝ} {X P H u E B : ℝ → ℝ}

def density (a : ℝ) (X H E B : ℝ → ℝ) (s : ℝ) : ℝ :=
  -a * X s * H s + E s * deriv B s - B s * deriv E s

def current (a Λ k : ℝ) (X P u E B : ℝ → ℝ) :=
  flux a Λ k (E 1) (B 1) X (traceTerm X P u) E B

theorem continuous_density {s : ℝ} (hx : ContDiffAt ℝ 2 X s)
    (hh : ContDiffAt ℝ 1 H s) (he : ContDiffAt ℝ 1 E s) (hb : ContDiffAt ℝ 1 B s) :
    ContinuousAt (density a X H E B) s := by
  have ce := (he.derivWithin (m := 0) le_rfl).continuousAt
  have cb := (hb.derivWithin (m := 0) le_rfl).continuousAt
  exact ((((continuousAt_const.mul hx.continuousAt).mul hh.continuousAt).add
    (he.continuousAt.mul cb)).sub (hb.continuousAt.mul ce))

/-- The pointwise bound throughout the open meridian. -/
theorem current_bound (k : ℝ) {s : ℝ} (hx : ContDiffAt ℝ 2 X s)
    (hp : ContDiffAt ℝ 1 P s) (he : ContDiffAt ℝ 1 E s) (hb : ContDiffAt ℝ 1 B s)
    (hu : ContDiffAt ℝ 2 u s) (hpos : 0 < u s) (hX : 0 < X s)
    (hl : 0 ≤ jacobi a Λ X P H E B u s) :
    2 * k * density a X H E B s ≤ deriv (current a Λ k X P u E B) s := by
  have dx := (hx.differentiableAt (by decide)).hasDerivAt
  have dl := trace_derivative hx hp hu hpos
  have df := flux_derivative a Λ k (E 1) (B 1) dx.differentiableAt dl.differentiableAt
    he.differentiableAt_one hb.differentiableAt_one
  unfold jacobi at hl
  rw [(dx.fun_mul (twice hu).hasDerivAt).deriv,
      (dx.fun_mul hp.differentiableAt_one.hasDerivAt).deriv] at hl
  have hr := reduce_jacobi a Λ (X s) (deriv X s) (deriv (deriv X) s)
    (P s) (deriv P s) (H s) (deriv E s) (deriv B s)
    (u s) (deriv u s) (deriv (deriv u) s) hpos hl
  unfold current density
  rw [df.deriv, dl.deriv, show -a * X s * H s = X s * (-a * H s) by ring]
  exact rate_bound a Λ k (E 1) (B 1) s (X s) (deriv X s) _ (E s)
    (deriv E s) (B s) (deriv B s) _ (-a * H s) hX.le hr

open MeasureTheory

theorem integrate_meridian
    (hx : Sphere a X)
    (hreg : ∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 P s ∧ ContDiffAt ℝ 1 H s ∧
      ContDiffAt ℝ 1 E s ∧ ContDiffAt ℝ 1 B s)
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 u s ∧ 0 < u s ∧
       0 ≤ jacobi a Λ X P H E B u s) (k : ℝ) :
    2 * k * (4 * momentum a X H E B) ≤
      current a Λ k X P u E B 1 - current a Λ k X P u E B (-1) := by
  have hc : ∀ s ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (current a Λ k X P u E B) s := by
    intro s hs
    obtain ⟨hp, -, he, hb⟩ := hreg s hs
    obtain ⟨hsu, hpos, -⟩ := hu s hs
    have sx := hx.2.1 s hs
    exact (flux_derivative a Λ k (E 1) (B 1) (sx.differentiableAt (by decide))
      (trace_derivative sx hp hsu hpos).differentiableAt
      he.differentiableAt_one hb.differentiableAt_one).differentiableAt
  have hg : ContinuousOn (fun s => 2 * k * density a X H E B s) (Icc (-1 : ℝ) 1) := by
    intro s hs
    obtain ⟨-, hh, he, hb⟩ := hreg s hs
    exact (continuousAt_const.mul (continuous_density (a := a)
      (hx.2.1 s hs) hh he hb)).continuousWithinAt
  have hm : 4 * momentum a X H E B = ∫ s in (-1 : ℝ)..1, density a X H E B s := by
    unfold momentum density
    ring
  rw [hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g' := deriv (current a Λ k X P u E B)) (by norm_num)
    (fun s hs => (hc s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hc s (Ioo_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt)
    (hg.integrableOn_Icc) ?_
  intro s hs
  have hi := Ioo_subset_Icc_self hs
  obtain ⟨hp, -, he, hb⟩ := hreg s hi
  obtain ⟨hsu, hpos, hl⟩ := hu s hi
  exact current_bound k (hx.2.1 s hi) hp he hb hsu hpos (hx.2.2.1 s hs) hl

/-! ## The two poles and optimization -/

/-- The integral boundary condition uses both elementary flatness conditions. -/
theorem jump (hx : Sphere a X) (hE : E (-1) = -E 1) (hB : B (-1) = -B 1)
    (P u : ℝ → ℝ) (k Λ : ℝ) :
    current a Λ k X P u E B 1 - current a Λ k X P u E B (-1) =
      2 * ((a - Λ * a ^ 2 - (E 1 ^ 2 + B 1 ^ 2)) +
        k ^ 2 * (a - Λ * a ^ 2 / 3 + (E 1 ^ 2 + B 1 ^ 2))) := by
  obtain ⟨-, -, -, xl, xr, dl, dr⟩ := hx
  unfold current flux traceTerm
  rw [xl, xr, dl, dr, hE, hB]
  ring

theorem minimize (a Λ q J : ℝ) (ha : 0 < a) (hq : 0 ≤ q)
    (h : ∀ k : ℝ, 2 * k * (4 * J) ≤
      2 * ((a - Λ * a ^ 2 - q) + k ^ 2 * (a - Λ * a ^ 2 / 3 + q))) :
    4 * J ^ 2 + q ^ 2 ≤
      a ^ 2 * ((1 - Λ * a) * (1 - Λ * a / 3) - 2 * Λ * q / 3) := by
  let A := a - Λ * a ^ 2 - q
  let B := a - Λ * a ^ 2 / 3 + q
  have hb : 0 < B := by
    unfold B
    linarith only [ha, hq, h 0]
  have hi : 4 * J ^ 2 ≤ A * B := by
    have ht : 2 * (2 * J / B) * (4 * J) ≤ 2 * (A + (2 * J / B) ^ 2 * B) := h _
    field_simp at ht
    linarith only [ht]
  unfold A B at hi
  linarith only [hi]

public theorem area_angular_momentum_charge_proof : Claim.area_angular_momentum_charge := by
  intro a Λ X P H E B hx hr hE hB hs
  obtain ⟨u, hu⟩ := hs
  refine minimize a Λ (E 1 ^ 2 + B 1 ^ 2) (momentum a X H E B) hx.1
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro k
  exact (integrate_meridian hx hr hu k).trans_eq (jump hx hE hB P u k Λ)

end TruthMines.Geometry.AxisymmetricHorizonBound
end
