module

public import TruthMines.Results.OddCycleCapacity.Frequency

/-! A partially released block. In place of a full split, one left
label can make the entire right block available for reuse. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

variable {k m d e x y : ℕ}

namespace Block

abbrev normal (A : Block k (m+1) d) (B : Block k (2*m) e) :=
  A.split B (fun _ _ => False) (fun _ _ => False)

def shifted (x : ℕ) (b : Fin 2) := x + (2 - 2*b.val)

variable (A : Block k (m+1) d) (B : Block k (2*m) e)

def release (x : ℕ) (b : Fin 2) (s : Prop) : Family k (d+e) :=
  if s then (A.table (shifted x b)).prod (Family.pure (Pattern.blank k e))
  else (A.normal B).table x

theorem shift_valid (hx : Valid m x) (b : Fin 2) : Valid (m+1) (shifted x b) := by
  unfold Valid shifted at *
  omega

theorem release_half (hx : Valid m x) (b : Fin 2) (s : Prop) :
    (A.release B x b s).mass = 1/2 := by
  unfold release
  split
  · simp [A.half _ (shift_valid hx b)]
  · exact (A.normal B).half x hx

theorem release_cost {C D : ℝ} (ha : A.Bound C) (hb : B.Bound D)
    (hx : Valid m x) (b : Fin 2) (s : Prop) :
    (A.release B x b s).cost ≤ C + D - if s then D else 0 := by
  unfold release
  split
  · simpa using ha _ (shift_valid hx b)
  · rw [sub_zero]
    exact bound_split ha hb _ _ _ hx

theorem release_within (hx : Valid m x) (b : Fin 2) (s : Prop) :
    ∀ i j, i ≠ j → ((A.release B x b s).pat i).Sep ((A.release B x b s).pat j) := by
  unfold release
  by_cases hh : s
  · rw [ite_eq_left hh]
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    apply Pattern.Sep.left
    apply A.within _ (shift_valid hx b)
    intro he
    change i = j at he
    subst j
    have hu : u = v := Subsingleton.elim _ _
    subst v
    exact h rfl
  · rw [ite_eq_right hh]
    exact (A.normal B).within x hx

theorem release_hit (hx : Valid m x) (he : End m x) (b : Fin 2) {s : Prop} (hs : ¬s) :
    ∀ i, ((A.release B x b s).pat i).Hit := by
  rw [release, ite_eq_right hs]
  exact (A.normal B).expose _ hx he

private theorem slot (hx : Valid m x) (b : Fin 2) (s : Prop) :
    ∀ i, ∃ z, Valid (m+1) z ∧ (z = x ∨ z = x+2) ∧ (s → z = shifted x b) ∧
      ∃ j, ∃ q : Pattern k e, ((A.release B x b s).pat i).val =
        (((A.table z).pat j).cat q).val := by
  unfold release
  by_cases hh : s
  · rw [ite_eq_left hh]
    rintro ⟨j,u⟩
    exact ⟨_, shift_valid hx b, by unfold shifted; omega, fun _ => rfl,
      j, Pattern.blank k e, rfl⟩
  · rw [ite_eq_right hh]
    rintro ⟨c,j,u⟩
    exact ⟨_, hx.left c, by unfold L; omega, fun h => (hh h).elim,
      j, (B.table _).pat u, rfl⟩

/-- On an increasing pair of input labels, a shortcut to the lower
slot at the first must persist at the second. A shortcut to the upper
slot at the second must already be present at the first. -/
theorem release_next (hx : Valid m x) (hy : Valid m y) (h : x+1 = y)
    (b c : Fin 2) (s t : Prop)
    (hl : s → b.val = 1 → t ∧ c.val = 1)
    (hu : t → c.val = 0 → s ∧ b.val = 0) :
    ∀ i j, ((A.release B x b s).pat i).Sep ((A.release B y c t).pat j) := by
  by_cases hn : ¬s ∧ ¬t
  · rw [release, release, ite_eq_right hn.1, ite_eq_right hn.2]
    exact (A.normal B).across _ _ hx hy (Or.inl h)
  intro i j
  obtain ⟨z,hz,hz',hs,u,p,ep⟩ := slot A B hx b s i
  obtain ⟨w,hw,hw',ht,v,q,eq⟩ := slot A B hy c t j
  have hn' : Next z w := by
    unfold shifted at hs ht
    unfold Next
    by_cases h₁ : s
    · have hzs := hs h₁
      by_cases hb : b.val = 1
      · obtain ⟨h₂,hc⟩ := hl h₁ hb
        have hwt := ht h₂
        omega
      · omega
    · have h₂ : t := by by_contra ht'; exact hn ⟨h₁, ht'⟩
      have hwt := ht h₂
      have hc : c.val ≠ 0 := fun hc => h₁ (hu h₂ hc).1
      omega
  unfold Pattern.Sep
  rw [ep, eq]
  exact (A.across _ _ hz hw hn' u v).left p q

end Block
end TruthMines.Results.OddCycleCapacity
