module

public import TruthMines.Results.TransitiveReset.Neighbors
public import Mathlib.Tactic.Positivity

/-!
# A linear rendezvous bound at fixed defect and multiplicity

Steer an existing fiber to a state with many cheap partners. At
least one partner is present if the number of partners exceeds the
defect of the word so far. Budgeting singular letters separately is
what keeps the next defect small.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.TransitiveReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s d r : ℕ}

private lemma many (h : Transitive A) (hs : A.IsSynchronizing)
    (hn : s+1 ≤ Fintype.card Q) :
    ∃ x, s < #(shortRow A s (Fintype.card Q*s) x) := by
  by_contra! hle
  have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty Q›
  have hh : row A s x ⊆ shortRow A s (Fintype.card Q*s) x := fun _ hy => shorten hle hy
  exact Nat.not_succ_le_self s ((Transitive.degree h hs x hn).trans ((card_le_card hh).trans (hle x)))

private lemma extend (h : Transitive A) (hs : A.IsSynchronizing) (hd : Defect A d)
    (hn : (d+3)*s ≤ Fintype.card Q) (hp : 0 < s) {w : List α} {y : Q}
    (hw : w.length ≤ Fintype.card Q*s) (hc : price A w ≤ s) :
    ∃ (v : List α) (z : Q), v.length ≤ Fintype.card Q*((d+3)*s) ∧
      price A v ≤ (d+3)*s ∧ #(A.preimage {y} w) < #(A.preimage {z} v) := by
  let b := d*s+1
  let n := Fintype.card Q
  have hb : s+1+b ≤ (d+3)*s := by unfold b; linarith
  obtain ⟨x,hx⟩ := many h hs (show b+1 ≤ Fintype.card Q from by omega)
  obtain ⟨u,hu,he⟩ := (forward A).exists_word_le_pred_card h y x
  let v := w ++ u.map Subtype.val
  have hv : price A v ≤ s := by unfold v; rwa [price_append,free,add_zero]
  let R := shortRow A b (n*b) x
  let U := A.image univ v
  have hh : 1 < #(R ∩ U) := by
    have hm : n ≤ #U + d*s :=
      (hd.omitted v).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d hv) _)
    have ht : #R + #U ≤ n + #(R ∩ U) := by
      rw [← card_union_add_card_inter]
      exact Nat.add_le_add_right (card_le_univ _) _
    change d*s+1 < #R at hx
    omega
  have hz : ∃ z ∈ R ∩ U, z ≠ x := by
    by_contra! hz
    exact hh.not_ge (card_le_one.mpr (fun z hz' t ht => (hz z hz').trans (hz t ht).symm))
  obtain ⟨z,hz,hne⟩ := hz
  obtain ⟨t,ht,ht',ht''⟩ := mem_shortRow.mp (mem_inter.mp hz).1
  obtain ⟨a,_,ha⟩ := A.mem_image.mp (mem_inter.mp hz).2
  have hxy (p : Q) (hp : p ∈ A.preimage {y} w) : A.eval p v = x := by
    have hy := mem_singleton.mp (A.mem_preimage.mp hp)
    unfold v
    rwa [Automaton.eval_append,hy,forward_eval]
  refine ⟨v++t,A.eval x t,?_,?_,card_lt_card ?_⟩
  · have hl : v.length ≤ n*s+n := by
      unfold v
      rw [List.length_append,List.length_map]
      exact Nat.add_le_add hw (hu.trans (Nat.sub_le ..))
    rw [List.length_append]
    refine (Nat.add_le_add hl ht).trans ?_
    change n*s+n+n*b ≤ n*((d+3)*s)
    linarith only [Nat.mul_le_mul_left n hb]
  · rw [price_append]
    exact (Nat.add_le_add hv ht').trans (by omega)
  refine ⟨fun p hp => A.mem_preimage.mpr (mem_singleton.mpr ?_),fun hsub => ?_⟩
  · rw [Automaton.eval_append,hxy p hp]
  exact hne (ha.symm.trans (hxy a (hsub (A.mem_preimage.mpr (mem_singleton.mpr
    (by rw [Automaton.eval_append,ha,ht'']))))))

/-- For fixed r and d, r states merge using boundedly many
singular letters and linearly many letters in all. -/
theorem fiber [Nonempty Q] (h : Transitive A) (hs : A.IsSynchronizing) (hd : Defect A d)
    (hn : (d+3)^r ≤ Fintype.card Q) :
    ∃ (w : List α) (y : Q), w.length ≤ Fintype.card Q*(d+3)^r ∧
      price A w ≤ (d+3)^r ∧ r+1 ≤ #(A.preimage {y} w) := by
  induction r with
  | zero =>
    obtain ⟨x⟩ := ‹Nonempty Q›
    exact ⟨[],x,Nat.zero_le _,Nat.zero_le _,card_pos.mpr
      ⟨x,A.mem_preimage.mpr (mem_singleton.mpr rfl)⟩⟩
  | succ r ih =>
    rw [pow_succ'] at hn ⊢
    obtain ⟨w,y,hw,hc,hr⟩ := ih ((Nat.le_mul_of_pos_left _ (by omega : 0 < d+3)).trans hn)
    obtain ⟨v,z,hv,hv',hz⟩ := extend (y := y) h hs hd hn (by positivity) hw hc
    exact ⟨v,z,hv,hv',hr.trans_lt hz⟩

end TruthMines.Results.TransitiveReset
