module

public import TruthMines.BooleanMinors.Height

@[expose] public noncomputable section

namespace TruthMines.BooleanMinors
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

variable {b n : ℕ}

theorem Marks.transport {f : Op I} {g : Op J} {S : Finset I} {T : Finset J}
    (hs : Marks f b n S) (ht : Marks g b n T) (p : I → J)
    (hg : ∀ x, g x = f (x ∘ p)) (hd : ∀ i ∈ S, p i ∉ T)
    {m : ℕ} (hm : m < n) (hr : Rich g b m) : Rich f b (m+1) := by
  obtain ⟨q,⟨u,hu,hq⟩,ht'⟩ := (ht m hm).1 hr
  by_contra hn
  have he : Hit f b m (q ∘ p) := by
    refine ⟨u,hu,fun x t => ?_⟩
    rw [← hq x t,hg]; rfl
  obtain ⟨i,hi,hi'⟩ := (hs m hm).2 hn (q ∘ p) he
  exact hd i hi' (ht' ((live_iff _ _).mpr ((live_iff (q ∘ p) i).mp hi)))

abbrev Lists := ∀ n : ℕ, Op (Fin n) → Finset (Fin n)

def Bounded (L : Lists) (b : ℕ) := ∀ n f, (L n f).card ≤ b

/-- Some adjacent arrow of every length-n chain hits the next list. -/
def Overlap (L : Lists) (n : ℕ) (a : ℕ → ℕ) (f : ∀ i, Op (Fin (a i)))
    (p : ∀ i, Fin (a i) → Fin (a (i+1))) : Prop :=
  ∃ i < n, ∃ u ∈ L (a i) (f i), p i u ∈ L (a (i+1)) (f (i+1))

def Chain (n : ℕ) (a : ℕ → ℕ) (f : ∀ i, Op (Fin (a i)))
    (p : ∀ i, Fin (a i) → Fin (a (i+1))) : Prop :=
  ∀ i < n, ∀ x, f (i+1) x = f i (x ∘ p i)

/-- Uniform in the operation, the minion, and the arities. Only the first
operation of the chain needs to be tested. -/
theorem bounded_degree_lists (d : ℕ) {k : ℕ} (hk : Odd k) :
    ∃ B N : ℕ, 0 < N ∧ ∃ L : Lists, Bounded L B ∧
      ∀ a f p, Chain N a f p → Low (d+1) (f 0) → ¬ Sym k (f 0) → Overlap L N a f p := by
  classical
  obtain ⟨b,n,hn⟩ := no_rich d hk
  let N := n+1
  have h (m : ℕ) (f : Op (Fin m)) :
      ∃ S, S.card ≤ budget d b N ∧ (Low (d+1) f → Marks f b N S) := by
    by_cases h : Low (d+1) f
    · obtain ⟨S,hs,hh⟩ := mark h b N
      exact ⟨S,hs,fun _ => hh⟩
    exact ⟨∅,by simp,fun x => (h x).elim⟩
  choose L hb hL using h
  refine ⟨_,N,Nat.succ_pos _,L,hb,?_⟩
  intro a f p hc hd hs
  have hg (i) (hi : i ≤ N) : Low (d+1) (f i) := by
    induction i with
    | zero => exact hd
    | succ i ih =>
      rw [funext (hc i hi)]
      exact (ih (by omega)).minor _
  by_contra ho
  have he (m i : ℕ) (hm : i+m ≤ N) : Rich (f i) b m := by
    induction m generalizing i with
    | zero => exact rich_zero _ _
    | succ m ih =>
      have hi : i < N := by omega
      refine (hL _ _ (hg i hi.le)).transport (hL _ _ (hg (i+1) hi)) (p i) (hc i hi)
        ?_ (by omega : m < N) (ih (i+1) (by omega))
      exact fun u hu hv => ho ⟨i,hi,u,hu,hv⟩
  exact hn _ _ hd hs (he n 0 (by unfold N; omega))

end TruthMines.BooleanMinors
