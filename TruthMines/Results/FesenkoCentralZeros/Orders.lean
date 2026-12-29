module

public import TruthMines.Results.FesenkoCentralZeros.UnitOrder

/-!
# Vanishing of the complete first calculation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField Complex TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]

theorem vanishing {f g : ℂ → ℂ} {n : ℕ} (hg : AnalyticAt ℂ g 1)
    (he : ∀ᶠ s in 𝓝 (1 : ℂ), f s = (s-1)^n * g s) :
    AnalyticAt ℂ f 1 ∧ ↑n ≤ analyticOrderAt f 1 := by
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ (s-1)^n * g s) 1 :=
    ((analyticAt_id.sub analyticAt_const).pow n).mul hg
  have hf := ha.congr (EventuallyEq.symm he)
  exact ⟨hf, (natCast_le_analyticOrderAt hf).mpr ⟨g, hg, he⟩⟩

private theorem clear_poles {H V G : ℂ → ℂ} {l p : ℕ} (hp : p < l)
    (hh : AnalyticAt ℂ H 1) (ho : ↑l ≤ analyticOrderAt H 1)
    (hG : AnalyticAt ℂ G 1)
    (hf : ∀ᶠ s in 𝓝 (1 : ℂ), V s = G s / (s-1)^p) :
    ↑(l-p) ≤ analyticOrderAt (H * V) 1 := by
  obtain ⟨R, hr, he⟩ := (natCast_le_analyticOrderAt hh).mp ho
  refine (vanishing (hr.mul hG) ?_).2
  filter_upwards [he, hf] with s hs hs'
  rw [Pi.mul_apply, hs, hs', smul_eq_mul, Pi.mul_apply]
  by_cases h : s = 1
  · simp [h, zero_pow (show l ≠ 0 by omega), zero_pow (show l-p ≠ 0 by omega)]
  have hb : (s-1)^p ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
  conv_lhs => rw [show l = l-p+p by omega, pow_add]
  rw [← mul_div_assoc, div_eq_iff hb]
  ring

theorem first_orders {l h m J : ℕ} {q : Fin J → ℕ} {F : ℂ → ℂ}
    {c : ℝ} (hc : 0 < c) (hq : ∀ i, 1 < q i)
    (hf : AnalyticAt ℂ F 1) (hm : analyticOrderAt F 1 = m)
    (hh : AnalyticAt ℂ (horizontal K h) 1) (ho : ↑l ≤ analyticOrderAt (horizontal K h) 1) :
    let p := 2*(J+m+1)
    (p < l + 2*NumberField.Units.rank K →
      ↑(l + 2*NumberField.Units.rank K - p) ≤
        analyticOrderAt (horizontal K h * vertical K c q F) 1) := by
  obtain ⟨G, hg, _, he⟩ := vertical_poles K hc hq hf hm
  intro p hp
  let S := fun s : ℂ ↦ meromorphicZeta (poleCleared K) (s-1)
  have e : horizontal K h * vertical K c q F =
      (horizontal K h * S^2) * unitCorrected K c q F := by
    ext1 s
    simp only [Pi.mul_apply, Pi.pow_apply, vertical, S]
    ring
  rw [e]
  have hs := shifted_analytic K
  refine clear_poles hp (hh.mul (hs.pow 2)) ?_ hg he
  rw [analyticOrderAt_mul hh (hs.pow 2), analyticOrderAt_pow hs, two_smul, Nat.cast_add,
    two_mul, Nat.cast_add]
  exact add_le_add ho (add_le_add (shifted_order K) (shifted_order K))

end TruthMines.Results.FesenkoCentralZeros
