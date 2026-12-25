module

public import TruthMines.Results.BooleanMinors.Realize

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

variable {k b n : ℕ}

theorem height_bound (d : ℕ) (hk : Odd k) :
    ∃ n, ∀ f : Op (Domain d n), Low (d+1) f → Good (width d n) n f → Sym k f := by
  classical
  by_contra! h
  have hh (n : ℕ) : Nonempty (Run d k n) := by
    obtain ⟨f,hd,hg,hm⟩ := h n
    exact exists_run f hd hm hg
  have hk0 : 0 < k := by obtain ⟨a,ha⟩ := hk; omega
  exact Family.impossible (fun n => Classical.choice (hh n)) hk ⟨0,hk0⟩

omit [Fintype I] [Fintype J] in
theorem Low.minor {f : Op I} (h : Low d f) (p : I → J) :
    Low d (fun x => f (x ∘ p)) := h.map _ (by intros; rfl)

theorem no_rich (d : ℕ) (hk : Odd k) :
    ∃ b n, ∀ (I : Type) (f : Op I), Low (d+1) f → ¬ Sym k f → ¬ Rich f b n := by
  obtain ⟨n,hn⟩ := height_bound d hk
  refine ⟨width d n,n,fun I f hd hns hr => ?_⟩
  obtain ⟨p,hp⟩ := hr
  obtain ⟨q,hq⟩ := hn _ (hd.minor p) hp
  exact hns ⟨q ∘ p,hq⟩

def Marks (f : Op I) (b n : ℕ) (S : Finset I) : Prop :=
  ∀ m < n,
    (Rich f b m → ∃ p, Hit f b m p ∧ live p ⊆ S) ∧
    (¬Rich f b (m+1) → ∀ p, Hit f b m p → ∃ i ∈ live p, i ∈ S)

def budget (d b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => budget d b n + (cost b n d + b * cost b n d)

theorem mark {f : Op I} (hd : Low (d+1) f) (b n) :
    ∃ S, S.card ≤ budget d b n ∧ Marks f b n S := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp [budget],fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨S,hs,hh⟩ := ih
    have e : ∃ T : Finset I, T.card ≤ cost b n d ∧
        (Rich f b n → ∃ p, Hit f b n p ∧ live p ⊆ T) := by
      by_cases h : Rich f b n
      · obtain ⟨p,hp⟩ := h.hit
        obtain ⟨q,hq,_,hc⟩ := hp.compress hd
        exact ⟨_,hc,fun _ => ⟨q,hq,Subset.rfl⟩⟩
      exact ⟨∅,by simp,fun x => (h x).elim⟩
    obtain ⟨T,ht,hT⟩ := e
    have e' : ∃ U : Finset I, U.card ≤ b * cost b n d ∧
        (¬ Rich f b (n+1) → ∀ p, Hit f b n p → ∃ i ∈ live p, i ∈ U) := by
      by_cases h : Rich f b (n+1)
      · exact ⟨∅,by simp,fun x => (x h).elim⟩
      obtain ⟨U,hu,hU⟩ := cover hd h
      exact ⟨U,hu,fun _ => hU⟩
    obtain ⟨T',ht',hT'⟩ := e'
    refine ⟨S ∪ (T ∪ T'), ?_,?_⟩
    · rw [budget]
      exact (card_union_le _ _).trans (Nat.add_le_add hs
        ((card_union_le _ _).trans (Nat.add_le_add ht ht')))
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with a|rfl
    · constructor
      · intro h
        obtain ⟨p,hp,hx⟩ := (hh m a).1 h
        exact ⟨p,hp,fun i hi => mem_union.mpr (Or.inl (hx hi))⟩
      · intro h p hp
        obtain ⟨i,hi,hu⟩ := (hh m a).2 h p hp
        exact ⟨i,hi,mem_union.mpr (Or.inl hu)⟩
    constructor
    · intro h
      obtain ⟨p,hp,hx⟩ := hT h
      exact ⟨p,hp,fun i hi => mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (hx hi))))⟩
    intro h p hp
    obtain ⟨i,hi,hu⟩ := hT' h p hp
    exact ⟨i,hi,mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hu)))⟩

end TruthMines.Results.BooleanMinors
