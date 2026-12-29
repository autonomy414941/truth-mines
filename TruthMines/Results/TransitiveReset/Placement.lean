module

public import TruthMines.Results.TransitiveReset.Statement
public import TruthMines.Core.Automata.PermutationWords.Placement.Average

/-!
# Placing two members of a fixed set in a dense target

Uniform averaging over the full group would achieve the required
intersection with no length bound. Eliminating supports achieves a
one-unit approximation to that mean using a subquadratic length
budget. The group diameter does not occur.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.TransitiveReset

private lemma impossible {n r y C K : ℕ}
    (hn : 0 < n) (hy : y ≤ n) (hr : 0 < r) (h : 2*n ≤ r*y)
    (hc : K^2 < C)
    (he : (C:ℚ) * ((r-1:ℕ):ℚ) ≤ C*r*((n-y:ℕ):ℚ)/n + K*K) : False := by
  have hn' : (0:ℚ) < n := by positivity
  rw [Nat.cast_sub hr,Nat.cast_one,Nat.cast_sub hy,← sub_le_iff_le_add,le_div_iff₀ hn'] at he
  have hh : (2:ℚ)*n ≤ r*(y:ℚ) := by exact_mod_cast h
  have hk : (K:ℚ)^2 < C := by exact_mod_cast hc
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) C),
    mul_lt_mul_of_pos_right hk hn']

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {F S : Finset Q} {q : ℕ}

/-- The intersection has size at least two whenever the full-group
mean is at least two, at the indicated finite scale. -/
theorem placement (G : Permutes A) (hc : A.IsStronglyConnected)
    (hq : 0 < q) (hn : threshold #F q ≤ Fintype.card Q)
    (h : 2 * Fintype.card Q ≤ #F * #S) :
    ∃ w, q * w.length ≤ Fintype.card Q ^ 2 ∧ 2 ≤ #(A.image F w ∩ S) := by
  let n := Fintype.card Q
  let r := #F
  let K := 2^r
  let D := saving r q
  let C := rate r
  let B := C*r
  have hn' : 0 < n := Fintype.card_pos
  have hr : 0 < r := Nat.pos_of_mul_pos_right ((Nat.mul_pos (by decide : 0 < 2) hn').trans_le h)
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < D := by unfold D saving; positivity
  have hc' : 0 < C := Nat.succ_pos _
  have hb : 0 < B := Nat.mul_pos hc' hr
  obtain ⟨a,ha,hl,hgap⟩ := gap A F r K B D le_rfl
  obtain ⟨t,s,H⟩ := groups G hc le_rfl ha hgap
  have hu : finalSize K B D (B*a) K ≤ step r K B D a := Nat.le_add_left _ _
  have hw : D*finalSize K B D (B*a) K ≤ n :=
    (Nat.mul_le_mul_left _ (hu.trans hl)).trans hn
  have hs : #s ≤ K := (card_le_card H.within).trans (card_powerset F).le
  have H' := H.initial_costs G hc S C (le_refl r)
  rw [show C*r*(Fintype.card Q*a) = n*(B*a) from by change B*(n*a)=_; ring] at H'
  have htime : q*(K*window n D) ≤ n^2 := by
    have hu : window n D * (3*K*q) ≤ 3*n^2 := Nat.div_mul_le_self (3*n^2) D
    linarith only [hu]
  by_contra! hno
  have ht : Floor A s (missCost t S C) (K*window n D) ((C:ℚ)*((r-1:ℕ):ℚ)) := by
    intro w hw'
    rw [H.total_misses G]
    have hi := hno w ((Nat.mul_le_mul_left _ hw').trans htime)
    have hh := card_sdiff_add_card_inter (A.image F w) S
    rw [G.card] at hh
    have hmiss : r-1 ≤ #(A.image F w \ S) := by unfold r; omega
    exact_mod_cast Nat.mul_le_mul_left C hmiss
  have hle : (C:ℚ)*((r-1:ℕ):ℚ) ≤ (B:ℚ) := by
    exact_mod_cast Nat.mul_le_mul_left C (Nat.sub_le r 1)
  have he := floor_le G hk hb hd (Nat.mul_pos hb ha) hw (Nat.mul_le_mul_left n hu)
    hs le_rfl H' H.family (credit_nonneg t S C) hle ht
  rw [H.credit_sum] at he
  exact impossible (K := K) (C := C) hn' (card_le_univ S) hr h (Nat.lt_succ_self _)
    (he.trans (add_le_add le_rfl (by exact_mod_cast Nat.mul_le_mul_right K hs)))

end TruthMines.Results.TransitiveReset
