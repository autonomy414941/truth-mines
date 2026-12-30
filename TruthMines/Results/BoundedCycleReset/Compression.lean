module

public import TruthMines.Results.BoundedCycleReset.Rendezvous
public import TruthMines.Core.Automata.LetterCycles.Basic
public import TruthMines.Core.Automata.Compression

/-!
# Compressing an arbitrary large subset

Entering the cycles either compresses the subset or leaves many of
its points on one cycle. Use a fiber guaranteed to be large on that
specific cycle and rotate to get a collision.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [Nonempty ι]
    {A : Automaton Q α} {c : α} {X : ι → Finset Q} {R k N : ℕ}

lemma Scale.square (h : Scale R k N) : k^2 ≤ N/k := by
  have he : 3 ≤ exponent R := by
    have hu := level_mono R (i := 1) h.rpos
    have hv := next_large R 1
    change next R 1 ≤ exponent R at hu
    omega
  rw [Nat.le_div_iff_mul_le h.pos,← pow_succ]
  exact (Nat.pow_le_pow_right h.pos he).trans h.lo

omit [Fintype Q] in
private lemma occupied (S : Finset Q) (X : ι → Finset Q)
    (hx : ∀ x ∈ S, ∃ i, x ∈ X i) :
    ∃ i, #S ≤ Fintype.card ι * #(S ∩ X i) := by
  classical
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => #(S ∩ X j)) univ_nonempty
  have hsub : S ⊆ univ.biUnion (fun j => S ∩ X j) := by
    intro x h
    obtain ⟨j,hj⟩ := hx x h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨h,hj⟩⟩
  refine ⟨i,(card_le_card hsub).trans (card_biUnion_le.trans ?_)⟩
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum hi

private lemma enough {n t s r : ℕ} (h : Scale R k N) (hn : n ≤ N)
    (hr : r ≤ R) (hs : N/k < s) (ht : s ≤ r*t) :
    n ≤ k^2*t := by
  have hu : N < s*k := (Nat.div_lt_iff_lt_mul h.pos).mp hs
  have hl := ht.trans (Nat.mul_le_mul_right _ (hr.trans h.rle))
  exact hn.trans (hu.le.trans ((Nat.mul_le_mul_right _ hl).trans (by ring_nf; exact le_rfl)))

/-- The length budget for a single strict rank decrease above N/k. -/
def price (R k N : ℕ) := (2*R+6)*N*(N/k)

lemma Decomposition.compress (H : Decomposition A c X) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (h : Scale R k N) (hn : Fintype.card Q ≤ N)
    (hr : Fintype.card ι ≤ R) (S : Finset Q) (hS : N/k < #S) :
    ∃ w, w.length ≤ price R k N ∧ #(A.image S w) < #S := by
  let v := List.replicate (Fintype.card Q) c
  let T := A.image S v
  have hv : v.length = Fintype.card Q := List.length_replicate ..
  have hl : 2*Fintype.card Q + width Q ι * (N/k+N/k) ≤ price R k N := by
    have h₁ : Fintype.card Q ≤ N*(N/k) := hn.trans (Nat.le_mul_of_pos_right _ h.time)
    have h₂ : width Q ι ≤ (R+2)*N := Nat.mul_le_mul (Nat.add_le_add_right hr _) hn
    unfold price
    linarith only [h₁,Nat.mul_le_mul_right (N/k+N/k) h₂]
  by_cases hh : #T < #S
  · exact ⟨v,by omega,hh⟩
  have he : #T = #S := le_antisymm (A.card_image_le S v) (by omega)
  have ht (x) (hx : x ∈ T) : ∃ i, x ∈ X i := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact H.cover y
  obtain ⟨j,hj⟩ := occupied T X ht
  have hk : k^2 < Fintype.card Q := lt_of_le_of_lt h.square (hS.trans_le (card_le_univ S))
  obtain ⟨w,y,hw,hy⟩ := H.rendezvous hc hs h hr hn hk j
  have hu := enough h hn hr (s := #T) (by omega) hj
  have hd : #(X j) < #(T ∩ X j) * #(X j ∩ A.preimage {y} w) := by
    apply Nat.lt_of_mul_lt_mul_left
    exact hy.trans_le ((Nat.mul_le_mul_right _ hu).trans (by rw [mul_assoc]))
  obtain ⟨z,hz,hz'⟩ := rotate (H.cycle j) (S := T) (y := y) (w := w) hd
  refine ⟨v++z,by rw [List.length_append]; omega,?_⟩
  rw [Automaton.image_append,← he]
  exact hz'

end TruthMines.Results.BoundedCycleReset
