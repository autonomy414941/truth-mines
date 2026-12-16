module

public import TruthMines.PolynomialOrder.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.PolynomialOrder

/-!
# Nonuniversality of the pointwise order on positive-coefficient polynomials

This answers problem (1) in the polynomial paragraph of Section 10 of
Luchnikov, Wittebol and Zuiddam (arXiv:2512.05357). A single countable
partial order fails to embed even with arbitrary nonnegative real
coefficients and an arbitrary nondegenerate interval in the nonnegative
half-line.
-/

/-- In any polynomial representation of the test order, the values on
the complex circle of radius t must be unbounded. -/
theorem unbounded {s t : ℝ} (hs : 0 ≤ s) {F : Test → ℝ[X]} (h : Realizes s t F)
    (M : ℝ) (hM : 0 < M) (hb : ∀ a, Bounded (F a) t M) : False := by
  obtain ⟨w⟩ := witnesses h
  obtain ⟨u,hut,a,ha,hu⟩ := w.interior
  have hx := hs.trans (w.inside (a 0)).1
  have ht := (hx.trans (hu 0)).trans_lt hut
  have h₁ : u/t < 1 := (div_lt_one ht).mpr hut
  have h₂ : 0 < w.gap (a 0) / (M+M) := div_pos (w.positive _) (by positivity)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h₂ h₁
  rw [lt_div_iff₀ (by positivity)] at hn
  obtain ⟨A,B,z,hc,hg,hz⟩ := w.oscillate a ha hu n
  have hp : Bounded (F A - F B) t (M+M) := by
    intro v hv
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hb A _ hv) (hb B _ hv))
  have hr := root_bound hx (hu 0) hut z hp
    (fun y hy => ⟨⟨hs.trans (hz y hy).1.1,(hz y hy).1.2⟩,(hz y hy).2⟩)
  rw [hc] at hr
  exact hn.not_ge ((hg.trans (le_abs_self _)).trans hr)

/-- No representation even if the coefficients can be arbitrarily
small nonnegative reals and there is no a priori bound on the degrees. -/
theorem no_embedding {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (F : Test → ℝ[X])
    (hf : ∀ a i, 0 ≤ (F a).coeff i) : ¬ Realizes s t F := by
  intro h
  let M := (F (large ∅)).eval t
  apply unbounded hs h (|M|+1) (by positivity)
  intro a v hv
  have he : (F a).eval t ≤ M := (h _ _).mp (le_top a) t ⟨hst.le,le_rfl⟩
  exact (on_circle _ (hf a) t v hv).trans
    (he.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

/-- The precise coefficient set proposed for the graph construction. -/
def Allowed (c : ℝ) : Prop := c = 0 ∨ c = 1 ∨ ∃ q : ℚ, 2 ≤ q ∧ c = q

/-- Countable universality of a pointwise polynomial order on [s,t]. -/
def Universal (s t : ℝ) (C : ℝ → Prop) : Prop :=
  ∀ (α : Type) [Preorder α] [Countable α], ∃ f : α → ℝ[X],
    (∀ a i, C ((f a).coeff i)) ∧
    ∀ a b, a ≤ b ↔ ∀ x ∈ Set.Icc s t, (f a).eval x ≤ (f b).eval x

/-- Negative answer to the polynomial universality question on every
spectral interval, in fact for every 0 ≤ s < t. -/
theorem not_universal {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ¬ Universal s t Allowed := by
  intro h
  obtain ⟨F,hF,hr⟩ := h Test
  refine no_embedding hs hst F (fun a i => ?_) hr
  rcases hF a i with h₀|h₁|⟨q,hq,hc⟩
  · exact h₀.ge
  · exact zero_le_one.trans h₁.ge
  rw [hc]
  exact_mod_cast (show (0 : ℚ) ≤ q by linarith)

end TruthMines.PolynomialOrder
