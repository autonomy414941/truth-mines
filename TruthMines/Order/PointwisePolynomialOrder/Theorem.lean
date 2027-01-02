module

public import TruthMines.Order.PointwisePolynomialOrder.Statement
import TruthMines.Order.PointwisePolynomialOrder.Proof.DiskOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proofs of Nonuniversality of the Pointwise Order on Positive-Coefficient Polynomials
-/

open Finset Polynomial
open scoped Classical

namespace TruthMines.Order.PointwisePolynomialOrder

public theorem unbounded : Claim.unbounded := by
  intro s t hs F h M hM hb
  obtain ⟨w⟩ := witnesses h
  obtain ⟨u, hut, a, ha, hu⟩ := w.interior
  have hx := hs.trans (w.inside (a 0)).1
  have ht := (hx.trans (hu 0)).trans_lt hut
  have h₁ : u / t < 1 := (div_lt_one ht).mpr hut
  have h₂ : 0 < w.gap (a 0) / (M + M) := div_pos (w.positive _) (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h₂ h₁
  rw [lt_div_iff₀ (by positivity)] at hn
  obtain ⟨A, B, z, hc, hg, hz⟩ := w.oscillate a ha hu n
  have hp : Bounded (F A - F B) t (M + M) := by
    intro v hv
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hb A _ hv) (hb B _ hv))
  have hr := root_bound hx (hu 0) hut z hp
    (fun y hy => ⟨⟨hs.trans (hz y hy).1.1, (hz y hy).1.2⟩, (hz y hy).2⟩)
  rw [hc] at hr
  exact hn.not_ge ((hg.trans (le_abs_self _)).trans hr)

public theorem no_embedding : Claim.no_embedding := by
  intro s t hs hst F hf h
  let M := (F (large ∅)).eval t
  apply unbounded hs h (|M| + 1) (by positivity)
  intro a v hv
  have he : (F a).eval t ≤ M := (h _ _).mp (le_top a) t ⟨hst.le, le_rfl⟩
  exact (on_circle _ (hf a) t v hv).trans
    (he.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

public theorem not_universal : Claim.not_universal := by
  intro s t hs hst h
  obtain ⟨F, hF, hr⟩ := h Test
  refine no_embedding hs hst F (fun a i => ?_) hr
  rcases hF a i with h₀ | h₁ | ⟨q, hq, hc⟩
  · exact h₀.ge
  · exact zero_le_one.trans h₁.ge
  rw [hc]
  exact_mod_cast (show (0 : ℚ) ≤ q by linarith)

end TruthMines.Order.PointwisePolynomialOrder
