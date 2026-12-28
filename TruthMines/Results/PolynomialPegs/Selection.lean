module

public import TruthMines.Results.PolynomialPegs.Fade
public import TruthMines.Results.PolynomialPegs.Recurrent

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}

/-- The relative tolerance depends only on the two weights and the
permitted deviation from constant radius, even if the bounded errors in
time are very large. -/
theorem findPattern (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hr : 0 < ρ) (hr' : ρ < 1) :
    ∀ᶠ μ in 𝓝[<] (1 : ℝ), ∀ {f : ℝ → ℝ} (T : ℝ) {k : ℝ}, Slow f → 0 < k →
      Nonempty (Pattern f p q ρ T k μ) := by
  obtain ⟨R,hR,hR',hgentle⟩ := gentle_case hp hq hs hr hr'
  filter_upwards [near_one (g := id) continuous_id hR',
    recurrent_case hp hq hs hr hR hR'] with μ hμ hrec
  intro f T k h hk
  by_cases hg : ∀ H > 0, ∀ᶠ t in atTop, R*f t ≤ f (t+H)
  · obtain ⟨P⟩ := hgentle T h hk hg
    exact P.relax h hp hq (le_of_lt hμ)
  push Not at hg
  obtain ⟨H,_,hH⟩ := hg
  refine hrec T h ⟨H,fun t => ?_⟩
  obtain ⟨z,hz,hz'⟩ := (hH.and_eventually (eventually_ge_atTop t)).exists
  exact ⟨z,hz',hz.le⟩

end TruthMines.PolynomialPegs
