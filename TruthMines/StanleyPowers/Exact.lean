module

public import TruthMines.StanleyPowers.Layers
public import TruthMines.StanleyPowers.Powers

/-!
# Koszul lower bounds for monomial ideals and their quotients

For positive support T in the old variables and E in the new variables,
subtract one from each positive exponent to obtain u and v. At the basis
element (s,y) put back those units on s and y. The exterior degree is
|T| + |E| - (|s| + |y|). The differential on the quotient only needs to
be evaluated at the surviving coordinates.
-/

@[expose] public section

namespace TruthMines.StanleyPowers

open Finset Core.Combinatorics StanleyIdeal MaximumDualVC.Parity

variable {W : Type} [DecidableEq W]

def OutsideExact (D : Finset Bool → Set (Finset W)) (T : Finset W)
    (E : Finset Bool) (k : ℕ) : Prop :=
  ∀ f : Chain W,
    (∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k + 1 → s ∉ D y → total f y s = 0) →
      ∃ g : Chain W, ∀ y ⊆ E, ∀ s ⊆ T, s.card + y.card = k → s ∉ D y → total g y s = f y s

theorem outside_exact {D : Finset Bool → Set (Finset W)} {T : Finset W}
    {E : Finset Bool} {k : ℕ} (h : PairExact D T E (k + 1))
    (hall : PairExact (fun _ => Set.univ) T E k) : OutsideExact D T E k := by
  intro f hf
  obtain ⟨p, hp, he⟩ := h (total f) hf (fun y _ s _ _ => total_total f y s)
  have hc : ClosedAt T E k (f + p) := by
    intro y hy s hs hl
    rw [total_add, he y hy s hs hl, twice]
  obtain ⟨g, _, hg⟩ := hall (f + p) (fun _ _ _ _ _ hn => (hn trivial).elim) hc
  refine ⟨g, fun y hy s hs hl hn => ?_⟩
  rw [hg y hy s hs hl, Pi.add_apply, Pi.add_apply, hp y hy s hs (by omega) hn, add_zero]

variable [Fintype W]

def strand (I : Set (Vars W → ℕ)) (u : W → ℕ) (v : Bool → ℕ) (y : Finset Bool) :
    Set (Finset W) :=
  {s | pack (u + flag s) (v false + flag y false) (v true + flag y true) ∈ I}

def IdealDepth (I : Set (Vars W → ℕ)) (r : ℕ) : Prop :=
  ∀ (T : Finset W) (E : Finset Bool) (u : W → ℕ) (v : Bool → ℕ),
    supp u ⊆ T → supp v ⊆ E → ∀ k : ℕ,
    k + Fintype.card W + 2 < T.card + E.card + r → PairExact (strand I u v) T E k

def QuotientDepth (I : Set (Vars W → ℕ)) (r : ℕ) : Prop :=
  ∀ (T : Finset W) (E : Finset Bool) (u : W → ℕ) (v : Bool → ℕ),
    supp u ⊆ T → supp v ⊆ E → ∀ k : ℕ,
    k + Fintype.card W + 2 < T.card + E.card + r → OutsideExact (strand I u v) T E k

omit [Fintype W] in
theorem full_exact {T : Finset W} {j : ℕ} (hj : j < T.card) :
    Vanishes Set.univ T j := by
  intro f _ hf
  obtain ⟨i, hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hj)
  refine ⟨contract i f, fun _ _ _ h => (h trivial).elim, ?_⟩
  exact fun s hs he => contract_eq fun hn =>
    hf _ (insert_subset_iff.mpr ⟨hi,hs⟩) (by rw [card_insert_of_notMem hn, he])

theorem quotient_depth {I : Set (Vars W → ℕ)} {r : ℕ} (h : IdealDepth I (r+1))
    (hr : r + 1 ≤ Fintype.card W) : QuotientDepth I r := by
  intro T E u v hu hv k hk
  apply outside_exact (h T E u v hu hv _ (by omega))
  apply from_layers (fun _ _ _ _ _ _ _ => trivial)
  intro y _ j hj
  have he := card_le_univ E
  rw [Fintype.card_bool] at he
  exact full_exact (by omega)

end TruthMines.StanleyPowers
