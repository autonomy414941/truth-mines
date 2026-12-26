module

public import TruthMines.Results.EulerianRotation.Sum
public import TruthMines.Results.EulerianRotation.Growth

/-!
# Why shrinkage cannot save time

Upon shrinking from d, even if the new position lies on the other
path, the suffix has already paid for arrival at d plus one step.
At the next growth the two possible landing sites are adjacent, so
that one step pays for the worst possible change of entry site.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.EulerianRotation

variable {n u d : ℕ} [NeZero n] {s z : ZMod n} {w : List Bool} {k : ℤ}

private def Account (s : ZMod n) (u : ℕ) (z : ZMod n) (w : List Bool) : Prop :=
  (∃ d t, d < n ∧ Fiber s z w t d ∧ (d ≤ 1 ∨ arrival n u (d+1)+1 ≤ (w.length:ℤ))) ∨
  (∃ d k, 2 ≤ d ∧ d < n ∧ onPath n u (residue n u d) k ∧ PathFiber s u z w k d ∧
    arrival n u d + spent u (residue n u d) k ≤ (w.length:ℤ)) ∨
  arrival n u n ≤ (w.length:ℤ)

private lemma land (h : Parameters s u) (hn : d ≤ n) (hk : lands u k)
    (H : PathFiber s u z w k d)
    (ht : arrival n u d + spent u (residue n u d) k ≤ (w.length:ℤ)) :
    Account s u z w := by
  rcases hn.eq_or_lt with rfl|hl
  · have := spent_nonneg u (residue d u d) k
    exact .inr (.inr (by omega))
  by_cases hs : d ≤ 1
  · exact .inl ⟨_,_,hl,H,.inl hs⟩
  exact .inr (.inl ⟨d,k,by omega,hl,entry_path h.size hk,H,ht⟩)

private lemma spare (h : Parameters s u) (hn : d < n) {t : ZMod n} (H : Fiber s z w t d)
    (ht : d ≤ 1 ∨ arrival n u (d+1)+1 ≤ (w.length:ℤ)) (b : Bool) :
    Account s u z (b::w) := by
  rcases free_step h hn H b with ⟨i,a,hi,ha⟩|⟨j,hj,hg⟩
  · refine .inl ⟨i,a,by omega,ha,?_⟩
    have := arrival_le n h.pos (by omega : i+1 ≤ d+1)
    rw [List.length_cons]
    omega
  apply land h (d := d+1) hn hj hg
  rw [List.length_cons]
  rcases ht with hs|hp
  · rcases hs.eq_or_lt with rfl|he
    · rw [arrival_two h,h.two,spent_two hj]
      omega
    rw [show d+1 = 1 by omega,show arrival n u 1 = 0 by simp [arrival]]
    have := spent_lands hj (residue n u 1)
    omega
  have := spent_lands hj (residue n u (d+1))
  omega

private lemma step (h : Parameters s u) (H : Account s u z w) (b : Bool) :
    Account s u z (b::w) := by
  rcases H with ⟨_,_,hn,H,ht⟩|⟨d,k,hd,hn,hp,H,ht⟩|ht
  · exact spare h hn H ht b
  · by_cases he : atEnd n u (residue n u d) k
    · rcases (ends h hd hn hp he H).2 b with hg|⟨a,hs⟩
      · have hh := spent_end h.pos h.size (h.positive (by omega) hn) (h.ne_one hd hn) he
        apply land h (d := d+1) hn (entry_lands ..) hg
        rw [spent_entry,arrival_step n u (by omega),List.length_cons]
        omega
      refine .inl ⟨d-1,a,by omega,hs,.inr ?_⟩
      have := spent_nonneg u (residue n u d) k
      rw [show d-1+1 = d by omega,List.length_cons]
      omega
    obtain ⟨hp',H'⟩ := travel h (by omega) hn hp he H b
    refine .inr (.inl ⟨d,_,hd,hn,hp',H',?_⟩)
    have := spent_step u (residue n u d) k (!b)
    rw [List.length_cons]
    omega
  right
  right
  rw [List.length_cons]
  omega

theorem lower (h : Parameters s u) (hw : (rot s).IsResetWord w) :
    arrival n u n ≤ (w.length:ℤ) := by
  obtain ⟨z,hz⟩ := hw
  have ha (v : List Bool) : Account s u z v := by
    induction v with
    | nil =>
      obtain ⟨t,ht⟩ := h.start_any z
      have := h.size
      exact .inl ⟨1,t,by omega,ht,.inl le_rfl⟩
    | cons b v ih => exact step h ih b
  rcases ha w with ⟨_,_,hn,H,_⟩|⟨_,_,_,hn,_,H,_⟩|ht
  · exact (H.not_full hn hz).elim
  · exact (Fiber.not_full H hn hz).elim
  exact ht

end TruthMines.Results.EulerianRotation
