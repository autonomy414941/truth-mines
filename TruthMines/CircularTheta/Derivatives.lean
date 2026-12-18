module

public import TruthMines.CircularTheta.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.CircularTheta

/-!
# Polak's one-sided derivative conjecture

For rational r = q/p > 2 the Lovász theta number of the circular
confusability graph at r has left derivative +∞ and right derivative 0.
The final statement uses arbitrary reduced fractions on both sides.
-/

namespace Grid
variable (g : Grid)

theorem left (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : Grid, 0 < g.arg - H.arg → g.arg - H.arg < δ →
      A < (theta g.p g.q - theta H.p H.q) / (g.arg - H.arg) := by
  let B := max A 0 + 1
  have hB : 0 < B := by unfold B; linarith [le_max_right A 0]
  have hA : A < B := by unfold B; linarith [le_max_left A 0]
  have hq : (0 : ℝ) < g.q := by exact_mod_cast g.hq
  obtain ⟨N,hN⟩ := g.left_rate (show 0 < B * (2*g.q) by positivity)
  obtain ⟨δ,hδ,hs⟩ := g.at_scale N hq 1 (.inl rfl)
  refine ⟨δ,hδ,fun H ht ht' => hA.trans_le ?_⟩
  obtain ⟨G,hl,hn,hu,hd,h₁,h₂⟩ := hs _ ht ht'
  rw [one_mul] at hu
  have hQ : (0 : ℝ) < G.q := by exact_mod_cast G.hq
  have he := g.arg_left G hd
  have hh : H.arg ≤ G.arg := by
    have := (div_le_iff₀' hQ).mpr h₁
    linarith
  have hm := H.mono G hh
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ hQ
  rw [mul_left_comm]
  exact ((mul_le_mul_of_nonneg_left h₂ hB.le).trans (hN G hl hn hu hd)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) hQ.le)

theorem right {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : Grid, 0 < H.arg - g.arg → H.arg - g.arg < δ →
      0 ≤ (theta H.p H.q - theta g.p g.q) / (H.arg - g.arg) ∧
      (theta H.p H.q - theta g.p g.q) / (H.arg - g.arg) < ε := by
  have hp : (0 : ℝ) < g.p := by exact_mod_cast g.hp
  let B := 1 / (2 * (g.p : ℝ))
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨N,hN⟩ := g.right_rate (show 0 < ε/2 * B by positivity)
  obtain ⟨δ,hδ,hs⟩ := g.at_scale N hB (-1) (.inr rfl)
  refine ⟨δ,hδ,fun H ht ht' => ⟨div_nonneg (sub_nonneg.mpr (g.mono H (by linarith))) ht.le,
    lt_of_le_of_lt ?_ (half_lt_self hε)⟩⟩
  obtain ⟨G,hl,hn,hu,hd,h₁,h₂⟩ := hs _ ht ht'
  rw [neg_one_mul] at hu
  have hd' : (g.q : ℤ)*G.p + 1 = (g.p : ℤ)*G.q := by omega
  have hQ : (0 : ℝ) < G.q := by exact_mod_cast G.hq
  have he := g.arg_right G hd'
  have hh : H.arg ≤ G.arg := by
    rw [show 2*B = 1 / (g.p : ℝ) by dsimp [B]; field_simp] at h₂
    have := (le_div_iff₀' hQ).mpr h₂
    linarith
  have hm := H.mono G hh
  rw [div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ hQ
  rw [mul_left_comm _ (ε/2)]
  exact ((mul_le_mul_of_nonneg_left (sub_le_sub_right hm (theta g.p g.q)) hQ.le).trans
    (hN G hl hn hu hd')).trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ε/2))

end Grid

/-- Polak's conjecture (thesis, p. 120), in the epsilon-delta formulation
on the rational domain. Here p is the distance threshold, q the size of
the cycle, and q/p the argument of the theta function. -/
theorem polak_derivatives (p q : ℕ) (hp : 0 < p) (h : 2*p < q) (hc : p.Coprime q) :
    (∀ A : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ P Q : ℕ, 0 < P → 2*P < Q → P.Coprime Q →
        0 < (q : ℝ)/p - (Q : ℝ)/P → (q : ℝ)/p - (Q : ℝ)/P < δ →
        A < (theta p q - theta P Q) / ((q : ℝ)/p - (Q : ℝ)/P)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ P Q : ℕ, 0 < P → 2*P < Q → P.Coprime Q →
        0 < (Q : ℝ)/P - (q : ℝ)/p → (Q : ℝ)/P - (q : ℝ)/p < δ →
        0 ≤ (theta P Q - theta p q) / ((Q : ℝ)/P - (q : ℝ)/p) ∧
        (theta P Q - theta p q) / ((Q : ℝ)/P - (q : ℝ)/p) < ε) := by
  obtain ⟨g,rfl,rfl⟩ := Grid.ofCoprime p q hp h hc
  constructor
  · intro A
    obtain ⟨δ,hd,hs⟩ := g.left A
    refine ⟨δ, hd, fun P Q hP hQ hC => ?_⟩
    obtain ⟨G,rfl,rfl⟩ := Grid.ofCoprime P Q hP hQ hC
    exact hs G
  intro ε hε
  obtain ⟨δ,hd,hs⟩ := g.right hε
  refine ⟨δ, hd, fun P Q hP hQ hC => ?_⟩
  obtain ⟨G,rfl,rfl⟩ := Grid.ofCoprime P Q hP hQ hC
  exact hs G

end TruthMines.CircularTheta
