module

public import TruthMines.Results.MatchedSpinEnds.SeparateOrders
import Mathlib.Tactic.Ring

/-! A line preserved by the mixed curvature forces a definite sixth-order coefficient. -/
@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology
namespace TruthMines.Results.MatchedSpinEnds

variable {m n : ℕ} {A : Law m n} {g : Action m n} {r : Ray m n}

theorem Natural.obstruction (h : Natural A g) (hr : r.Regular)
    {y₁ y₂ R : ℝ → ℂ} (h₁ : HasDerivAt y₁ 0 0) (h₂ : HasDerivAt y₂ 0 0)
    (hR : ContinuousAt R 0)
    (he : ∃ᶠ s in 𝓝[>] (0:ℝ), Ray.lastRow A r y₁ y₂ R s = 0) :
    R 0 / 2 + topResponse A (r.w 0) = 0 := by
  let u := fun s => y₁ s * crossTerm A r 1 s + y₂ s * crossTerm A r 2 s
  let v := fun s => R s / 2 + (mainTerm A r s + error A r 0 s) +
    (y₁ s * error A r 1 s + y₂ s * error A r 2 s)
  have hu : HasDerivAt u 0 0 := by
    simpa [u] using (h₁.fun_mul (h.cross_flat hr 1)).fun_add
      (h₂.fun_mul (h.cross_flat hr 2))
  have hv : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (R 0 / 2 + topResponse A (r.w 0))) := by
    have ha := h.main_limit hr
    have hb := h.err_small hr (k := 0) (by decide)
    have hc := h.err_small hr (k := 1) (by decide)
    have hd := h.err_small hr (k := 2) (by decide)
    have hh := ((hR.continuousWithinAt.tendsto.div_const 2).add (ha.add hb)).add
      ((h₁.continuousAt.continuousWithinAt.tendsto.mul hc).add
        (h₂.continuousAt.continuousWithinAt.tendsto.mul hd))
    simpa [v] using hh
  apply separate hu hv
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  apply (he.and_eventually hp).mono
  rintro s ⟨hs,hp'⟩
  rw [Ray.lastRow, h.main_eq hp', h.cross_eq hp' r (k := 1) (Or.inl rfl),
    h.cross_eq hp' r (k := 2) (Or.inr rfl)] at hs
  rw [← hs]
  unfold u v
  ring

end TruthMines.Results.MatchedSpinEnds
