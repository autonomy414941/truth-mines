module

public import TruthMines.Results.CycleBlowup.Rows

/-! Start with two rows, then pay k colors per additional row. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.CycleBlowup


variable {V : Type} {E : V → V → Prop} {m k L : ℕ} {N : ℕ → ℕ → Prop} {A : V → ℕ → ℕ → ℕ}

theorem sweep (R : Rows E N m k L A) (j i r : ℕ) (hi : i+j = L)
    (hr : m+j*k ≤ r) : Paint E (Good N m A (i+1)) r := by
  induction j generalizing i r with
  | zero =>
    have : i = L := by omega
    subst i
    exact ⟨fun _ => 0, fun x hx => (R.impossible x hx).elim,
      fun x _ hx => (R.impossible x hx).elim⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hr
    exact advance R (by omega) (by omega) (ih (i+1) (r-k) (by omega) (by omega))

theorem start (R : Rows E N m k L A) (hL : 1 ≤ L) (hk : (L-1)*k ≤ m) :
    Paint E (fun _ => True) (2*m+k) := by
  have sub := sweep R (L-1) 1 (2*m) (by omega) (by omega)
  obtain ⟨p,hp,hn⟩ := R.parent 0 hL
  have ep : p = 0 := by omega
  subst p
  let f (x : V) (j : ℕ) := if j < m then A x 0 j else A x 1 (j-m)
  have both : ∀ x y, E x y → Agree (2*m) (f x) (f y) := by
    intro x y he j l hj hl e
    unfold f at e
    split at e <;> split at e
    · exact R.same x y he 0 (by omega) _ _ (by omega) (by omega) e
    · exact (R.next x y he 0 1 hn j (by omega) (l-m) (by omega) e).elim
    · exact (R.next y x (R.sym x y he) 0 1 hn l (by omega) (j-m) (by omega) e.symm).elim
    · have := R.same x y he 1 hL (j-m) (l-m) (by omega) (by omega) e
      omega
  have stop : ∀ x, True → ¬Good N m A 2 x → ∃ j, j < 2*m ∧
      ∀ y, True → E x y → Avoid (2*m) (f y) (f x j) := by
    intro x _ hn
    by_cases h : Clean N m (A x) 0
    · have bad : ¬Clean N m (A x) 1 := by
        intro h'
        apply hn
        intro i hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact h
        · exact h'
      obtain ⟨j,hj,hb⟩ := broken R hL bad
      refine ⟨j+m, by omega, ?_⟩
      intro y _ he l hl e
      have := both x y he (j+m) l (by omega) hl e
      subst l
      exact hb y he j hj (by simpa [f, show ¬j+m < m by omega] using e)
    · obtain ⟨j,hj,hb⟩ := broken R (show 0 ≤ L by omega) h
      refine ⟨j, by omega, ?_⟩
      intro y _ he l hl e
      have := both x y he j l (by omega) hl e
      subst l
      exact hb y he j hj (by simpa [f, hj] using e)
  refine extend R.sym f ?_ (fun x y _ _ => both x y) stop (le_refl _) (by simpa using sub)
  intro x _ j hj
  unfold f
  split
  · exact R.lt x 0 (by omega) j (by omega)
  · exact R.lt x 1 hL (j-m) (by omega)

end TruthMines.Results.CycleBlowup
