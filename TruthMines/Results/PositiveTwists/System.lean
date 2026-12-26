module

public import TruthMines.Results.PositiveTwists.Reassemble

/-! # One system of genuine finite Euler factors for the entire twist family -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

structure System (Q : Quadratic ℓ) (E : Signs ℓ) (G : Idx ℓ → ℂ → ℂ)
    (move : Bool) (a : ℝ) (V : Nat.Primes → Multiset ℂ) (Y : Idx ℓ → ℂ → ℂ) : Prop where
  divisor : E.rows.Reflected move a Y
  growth : ∀ i, Rows.Relative (G i) (Y i)
  initial : ∀ i : Idx ℓ, ∀ s : ℂ, 1 < s.re →
    Absolute (i.1.term V i.2 s) ∧
      sourceL Q i s * Y i (s-1/2) = exp (G i (s-1/2)) *
        exp (∑' p, ∑' n, i.1.term V i.2 s p n)

variable {Q : Quadratic ℓ} {E : Signs ℓ} {S : Cutoff b ℓ R}
variable {G Y : Idx ℓ → ℂ → ℂ} {scale a : ℝ} {move : Bool}
variable {v : Free b → Nat.Primes → ℂ × ℂ}

theorem system_of_realization (h : E.rows.Realization G (Blocks.row Q S.primes)
    (remainder Q S t) move a (v t) Y) :
    System Q E G move a (S.values Q.sign v t) Y := by
  refine ⟨h.divisor, h.growth, ?_⟩
  intro i s hs
  refine ⟨term_abs Q S i v t hs, ?_⟩
  have hz : 1/8 < (s-1/2).re := by rw [sub_re, div_ofNat_re, one_re]; linarith
  have he := recover Q S i v t (z := s-1/2) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at he
  rw [h.initial i _ hz, mul_left_comm, he]

open Blocks

/-- The threshold for this step depends only on the degree, character and
root number system. No prescribed divisor or forbidden set has been chosen. -/
theorem systems (hb : 7 ≤ b) (Q : Quadratic ℓ) (E : Signs ℓ) :
    ∀ᶠ L : ℝ in atTop, ∀ G, E.rows.Arch L (E.rows.budget 3000) G →
      ∀ a : ℝ, 0 < a → a ≤ 1/10 → ∀ Z : Nat.Primes → Set ℂ, (∀ p, (Z p).Countable) →
      ∀ move : Bool, ∃ V Y, Parameters b Z V ∧ System Q E G move a V Y := by
  obtain ⟨S⟩ := cutoff_exists hb ℓ (E.rows.radius_ge (B := 1) le_rfl)
  obtain ⟨K,hK⟩ := envelope Q S
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (loss ℓ S.primes),
    eventually_ge_atTop ((∑' p, major ℓ K p) * (1 + E.rows.radius 1))]
    with L hL hm ht
  intro G hG a ha hu Z hZ move
  have h : E.rows.Data L 3000 1 (row Q S.primes) (col Q S.primes) (kernel Q S.primes)
      (remainder Q S) (loss ℓ S.primes) (major ℓ K) :=
    ⟨modes Q _ E S.special, kernels Q _ E, hK.errors E, hL, hm, ht⟩
  obtain ⟨x,Y,hx,hy⟩ := h.interpolate hG move ha hu
  obtain ⟨t,he⟩ := S.parameters hx Q.signs Z hZ
  exact ⟨_, Y t, he, system_of_realization (v := x) (hy t)⟩

end Local

end TruthMines.Results.PositiveTwists
