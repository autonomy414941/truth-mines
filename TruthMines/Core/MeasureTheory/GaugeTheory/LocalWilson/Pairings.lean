module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-link resampling in the reflected form

Dividing the measure by the six incident factors restores translation
invariance at a link. This gives the insertion identity against any
reflected future function, without requiring independence of infinite halves.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson

open _root_.MeasureTheory
open scoped Matrix

variable {N : ℕ}

namespace Edge

variable (e : Edge) {μ : Measure (LinkField (SUN N))} [IsProbabilityMeasure μ]
    (W : C(LinkField (SUN N), ℂ)) (hn : ∀ ω, W ω ≠ 0)

private theorem untouched (F : futureObservables (SUN N)) (u : LinkField (SUN N)) (v : SUN N) :
    F.val (reflection (Function.update u e.upper v)) = F.val (reflection u) := by
  obtain ⟨b, hb⟩ := F.property.2
  apply hb
  intro a ha _
  have ho (p : LinkZ4) (hp : p.1 0 ≤ 0) : p ≠ e.upper := by
    rintro rfl
    simp at hp
  have h₁ : (reflectSite a.1, a.2) ≠ e.upper := ho _ (by simp [reflectSite, ha])
  have h₂ : (timeSite (-1) (reflectSite a.1), a.2) ≠ e.upper := ho _ (by
    simp only [timeSite, reflectSite, Function.update_self]
    omega)
  simp only [reflection, Function.update_of_ne h₁, Function.update_of_ne h₂]

/-- The single-link invariance identity implies equality of all OS pairings
before projecting the insertion onto gauge invariants. -/
theorem integral_resample
    (hr : ∀ (r : SUN N) (G : C(LinkField (SUN N), ℂ)),
      (∫ ω, (W ω)⁻¹ * G (Function.update ω e.upper (r * ω e.upper)) ∂μ) =
        ∫ ω, (W ω)⁻¹ * G ω ∂μ)
    (F : futureObservables (SUN N)) (B : C(LinkField (SUN N), ℂ)) :
    (∫ ω, star (F.val (reflection ω)) * e.resample W hn B ω ∂μ) =
      ∫ ω, star (F.val (reflection ω)) * B ω ∂μ := by
  let G : C(LinkField (SUN N), ℂ) :=
    ⟨fun ω => W ω * (star (F.val (reflection ω)) * B ω),
      W.continuous.mul ((F.val.continuous.comp continuous_reflection).star.mul B.continuous)⟩
  let f (ω : LinkField (SUN N)) (r : SUN N) : ℂ :=
    (W ω)⁻¹ * G (Function.update ω e.upper (r * ω e.upper))
  have hc : Continuous (Function.uncurry f) := by
    have h : Continuous fun p : LinkField (SUN N) × SUN N =>
        Function.update p.1 e.upper (p.2 * p.1 e.upper) :=
      (continuous_update e.upper).comp
        (continuous_fst.prodMk (continuous_snd.mul ((continuous_apply e.upper).comp continuous_fst)))
    exact ((W.continuous.inv₀ hn).comp continuous_fst).mul (G.continuous.comp h)
  have hh (ω : LinkField (SUN N)) :
      star (F.val (reflection ω)) * e.resample W hn B ω = ∫ r, f ω r ∂sunHaar N := by
    change _ = ∫ r, (W ω)⁻¹ * G (Function.update ω e.upper (r * ω e.upper)) ∂sunHaar N
    rw [integral_const_mul, integral_mul_right_eq_self (fun v => G (Function.update ω e.upper v))]
    simp only [resample, ContinuousMap.coe_mk, G, untouched]
    rw [mul_left_comm]
    simp_rw [mul_left_comm (W (Function.update ω e.upper _)) (star (F.val (reflection ω))),
      integral_const_mul]
  simp_rw [hh]
  rw [integral_integral_swap (f := f)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold f
  simp_rw [hr]
  simp [G, hn]

end Edge

end TruthMines.Core.MeasureTheory.GaugeTheory.LocalWilson
