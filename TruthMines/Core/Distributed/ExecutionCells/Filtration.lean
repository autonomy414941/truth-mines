module

public import TruthMines.Core.Distributed.ExecutionCells.Chains

/-!
# Removing one level at a time

All chains used here have finite support, even when there are infinitely
many levels or pieces. In a single level we separate pieces by checking
the faces on generators. Corrections can have arbitrary support at
lower levels.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {X : Type} {D : X → Ch X} {P L B : X → Prop}

theorem On.of_add {Q : X → Prop} {z w : Ch X}
    (h : On P (z + w)) (hu : On Q w) : On (fun x => P x ∨ Q x) z := by
  have H := (h.mono (Q := fun x => P x ∨ Q x) fun _ hx => .inl hx).add
    (hu.mono fun _ hx => .inr hx)
  rwa [cancel_right] at H

namespace Move

/-- Separate the pieces at a level. The boundary of a generator outside
the target cannot enter a different piece without entering the target. -/
theorem split (aux : ∀ x, P x → B x → On B (D x))
    (step : ∀ a, P a → ¬ B a →
    ∃ J : X → Prop, J a ∧
      (∀ x, P x → On (fun y => B y ∨ (¬ B x ∧ (J x ↔ J y))) (D x)) ∧
      Move D (fun x => P x ∧ ¬ B x ∧ J x) L B) :
    Move D P L B := by
  classical
  intro z hz hb
  obtain ⟨s,hs⟩ := hz.finite
  clear hz
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [hs.eq_zero fun _ h => notMem_empty _ h.2]
    exact ⟨0,.zero,by rw [zero_bind, zero_add]; exact .zero⟩
  | @insert a s ha ih =>
    by_cases e : P a ∧ ¬ B a
    · obtain ⟨J,haJ,hd,solve⟩ := step a e.1 e.2
      let F x := ¬ B x ∧ J x
      let u := keep F z
      let v := z + u
      have hu : On (fun x => P x ∧ F x) u :=
        (hs.kept F).mono fun _ h => ⟨h.1.1,h.2⟩
      have hv : On (fun x => (P x ∧ x ∈ s) ∧ ¬ F x) v := by
        apply (hs.rest F).mono
        intro x hx
        refine ⟨⟨hx.1.1,(mem_insert.mp hx.1.2).resolve_left ?_⟩,hx.2⟩
        rintro rfl
        exact hx.2 ⟨e.2,haJ⟩
      have du : On (fun y => B y ∨ F y) (bind u D) := by
        apply hu.subst
        intro x hx
        apply (hd x hx.1).mono
        intro y hy
        by_cases ey : B y
        · exact .inl ey
        exact .inr ⟨ey, ((hy.resolve_left ey).2.mp hx.2.2)⟩
      have dv : On (fun y => ¬ F y) (bind v D) := by
        apply hv.subst
        intro x hx
        exact (hd x hx.1.1).mono fun _ hy ⟨hn,hj⟩ =>
          hx.2 ⟨(hy.resolve_left hn).1,(hy.resolve_left hn).2.mpr hj⟩
      have dum : On B (bind u D) := by
        have eq : bind u D + bind v D = bind z D := by
          unfold v
          rw [add_bind,add_comm (bind z D),cancel_left]
        have h := (On.of_add (eq.symm ▸ hb : On B (bind u D + bind v D)) dv)
        exact (du.both h).mono fun _ y => y.1.resolve_right fun h' => y.2.elim h'.1 (· h')
      obtain ⟨w,hw,hw'⟩ := solve u hu dum
      obtain ⟨r,hr,hr'⟩ := ih (z := v) (hb.add dum) (hv.mono fun _ h => h.1)
      refine ⟨w + r,hw.add hr,?_⟩
      have hh := hr'.add hw'
      unfold v at hh
      rw [add_assoc z u, add_assoc z, add_add_add_comm u (bind r D) u, cancel, zero_add, add_comm (bind r D)] at hh
      rw [add_bind]
      simpa only [add_assoc, cancel_left] using hh
    · have h1 := hs.kept (fun x => x = a)
      have h2 := hs.rest (fun x => x = a)
      have h3 : On B (keep (fun x => x = a) z) := by
        apply h1.mono
        rintro x ⟨⟨hp,_⟩,rfl⟩
        exact of_not_not fun hn => e ⟨hp,hn⟩
      have db := h1.subst (F := D) (R := B) fun x hx => aux x hx.1.1
        (by rw [hx.2]; exact of_not_not fun hn => e ⟨hx.2 ▸ hx.1.1,hn⟩)
      obtain ⟨w,hw,hw'⟩ := ih (z + keep (fun x => x = a) z) (hb.add db) (h2.mono fun _ h =>
        ⟨h.1.1,(mem_insert.mp h.1.2).resolve_left h.2⟩)
      refine ⟨w,hw,?_⟩
      have hh := hw'.add h3
      rw [add_assoc z,add_assoc z,add_right_comm _ (bind w D),cancel,zero_add] at hh
      exact hh

/-- Peel from the maximum level down. The dimension bounds on the
original chain and on each primitive are included in P and L. -/
theorem levels (rank : X → ℕ)
    (dl : ∀ x, L x → On P (D x)) (dd : ∀ x, L x → bind (D x) D = 0)
    (step : ∀ r, Move D (fun x => P x ∧ (B x ∨ rank x ≤ r)) L
      (fun x => B x ∨ rank x < r)) : Move D P L B := by
  intro z hz hdz
  obtain ⟨s,hs⟩ := hz.finite
  have bound : ∃ n, On (fun x => P x ∧ (B x ∨ rank x < n)) z := by
    refine ⟨(∑ x ∈ s, rank x) + 1, hs.mono fun x hx => ⟨hx.1, .inr ?_⟩⟩
    classical
    rw [← sum_erase_add _ _ hx.2]
    omega
  obtain ⟨n,hn⟩ := bound
  clear hs s
  induction n generalizing z with
  | zero =>
    exact ⟨0,.zero,by rw [zero_bind,add_zero]; exact hn.mono fun _ h =>
      h.2.resolve_right (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨v,hv,hv'⟩ := step n z (hn.mono fun _ h =>
      ⟨h.1,h.2.imp_right Nat.le_of_lt_succ⟩) (hdz.mono fun _ h => .inl h)
    have h := hz.add (hv.subst dl)
    have b : On B (bind (z + bind v D) D) := by
      rw [add_bind, bind_bind, hv.vanish dd, add_zero]
      exact hdz
    obtain ⟨w,hw,hw'⟩ := ih _ h b (h.both hv')
    exact ⟨v + w, hv.add hw, by rwa [add_bind, ← add_assoc]⟩

/-- A convenience form combining the two decompositions. -/
theorem pieces (rank : X → ℕ)
    (dl : ∀ x, L x → On P (D x)) (dd : ∀ x, L x → bind (D x) D = 0)
    (stable : ∀ x, P x → On (fun y => B y ∨ (¬ B x ∧ rank y ≤ rank x)) (D x))
    (step : ∀ a, P a → ¬ B a →
      ∃ J : X → Prop, J a ∧
        (∀ x, P x → On (fun y => rank y = rank x → ¬ B x → ¬ B y → (J x ↔ J y)) (D x)) ∧
        Move D (fun x => P x ∧ ¬ B x ∧ rank x = rank a ∧ J x) L
          (fun y => B y ∨ rank y < rank a)) : Move D P L B := by
  apply levels rank dl dd
  intro r
  apply split
  · intro x hx hb
    apply (stable x hx.1).mono
    exact fun _ hy => hy.imp_right fun h => lt_of_le_of_lt h.2 (hb.resolve_left h.1)
  intro a ha hb
  obtain ⟨J,haJ,hs,sol⟩ := step a ha.1 fun h => hb (.inl h)
  obtain rfl : rank a = r := le_antisymm (ha.2.resolve_left fun h => hb (.inl h))
    (not_lt.mp fun h => hb (.inr h))
  refine ⟨J,haJ,?_,?_⟩
  · intro x hx
    apply ((stable x hx.1).both (hs x hx.1)).mono
    intro y hy
    by_cases h : B y ∨ rank y < rank a
    · exact .inl h
    obtain ⟨hn,he⟩ := not_or.mp h
    obtain ⟨hu,hl⟩ := hy.1.resolve_left hn
    have := hx.2.resolve_left hu
    refine .inr ⟨not_or.mpr ⟨hu,by omega⟩,hy.2 (by omega) hu hn⟩
  intro z hz hd
  refine sol z (hz.mono ?_) hd
  rintro x ⟨⟨hp,hx⟩,hn,hj⟩
  obtain ⟨hb,hl⟩ := not_or.mp hn
  exact ⟨hp,hb,le_antisymm (hx.resolve_left hb) (not_lt.mp hl),hj⟩

end Move

end TruthMines.Core.Distributed.ExecutionCells.Space
