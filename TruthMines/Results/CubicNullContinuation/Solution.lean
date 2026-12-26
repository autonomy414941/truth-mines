/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Statement
import TruthMines.Results.CubicNullContinuation.Vanishing

open Filter Topology
namespace TruthMines.Results.CubicNullContinuation

/-- The cubic case occurs for a Lorentzian symbol having no normal variation
to third order at the torus. -/
private noncomputable def quartic : Matrix2 :=
  let s := radial * radial * radial * radial
  ⟨cst 1+s, cst 0, s-cst 1⟩

private theorem quartic_symbol (p : Point) (hp : 0 < p.1) (he : p.1 ≤ 1/2) :
    ev p quartic.a * ev p quartic.c - (ev p quartic.b)^2 < 0 ∧
    ∀ x y, bend quartic (cst 0) p x y = 4*p.1^3*(x^2+y^2) := by
  constructor
  · simp only [quartic, map_add, map_sub, map_mul, ev_cst, ev_radial]
    rw [sub_lt_iff_lt_add]
    have h4 : p.1^4 ≤ (1/2:ℝ)^4 := pow_le_pow_left₀ hp.le he 4
    have hn : p.1*p.1*p.1*p.1-1 < 0 := by linarith
    exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hn) (by positivity)
  · intro x y
    simp only [bend, quartic, dr, diff_add, diff_sub, diff_cst, diff_mul, diff_radial,
      val_ev, map_add, map_mul, map_sub, map_zero, ev_cst, ev_radial, er]
    ring

public theorem continuation : Claim.continuation := by
  intro n l g d v w u z R δ C hR hδ _ hq he hf
  obtain ⟨a,B,ha,haR,hCB,hc⟩ := common_strip g d v w hR hδ C hq
  have hu (i : Fin n) : Flat (u i) := fun p hp => (hf p hp.le).1 i
  have hz (j : Fin l) : Flat (z j) := fun p hp => (hf p hp.le).2 j
  have main (r : ℝ) (hr : 0 < r) (hra : r ≤ a) (k : ℕ) (hk : B ≤ k) :
      avg r (radialFlux k g d u z) ≤ 0 := by
    apply flux_nonpos _ (sideFlux k d v u (gx g ∘ u) z)
      (sideFlux k d w u (gy g ∘ u) z) hr (total_flat k g d hu hz) k
    intro p hp hpr
    exact system_pointwise (hc k hk p hp (hpr.trans hra))
      (he p hp (hpr.trans (hra.trans haR))) (hCB.trans hk)
  have zero_u (i : Fin n) (q : Point) (hq : q.1 < a) : (u i).val q = 0 := by
    by_cases hp : 0 < q.1
    · exact wave_zero (main _ hp hq.le) i q.2.1 q.2.2
    · exact (hf q (not_lt.mp hp)).1 i
  refine ⟨a/2, by positivity, ?_⟩
  rintro ⟨r,x,y⟩ hr
  change r ≤ a/2 at hr
  have hra : r < a := by linarith
  by_cases hp : 0 < r
  · have hloc (i : Fin n) (s t : ℝ) :
        (u i).val =ᶠ[𝓝 (r,s,t)] (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hra)] with q hqa
      exact zero_u i q hqa
    exact ⟨fun i => zero_u i _ hra,
      fun j => transport_zero hp (main r hp hra.le) hloc j x y⟩
  · exact hf (r,x,y) (not_lt.mp hp)

end TruthMines.Results.CubicNullContinuation
