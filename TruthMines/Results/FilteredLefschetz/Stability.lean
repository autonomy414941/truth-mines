module

public import TruthMines.Results.FilteredLefschetz.Statement
import TruthMines.Results.FilteredLefschetz.Powers
import TruthMines.Results.FilteredLefschetz.Homology
import TruthMines.Results.FilteredLefschetz.Lowering

/-! A row-lowering step is stationary after the first homology. -/

public section

namespace TruthMines.Results.FilteredLefschetz

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


namespace Next

variable {P Q : Page A} {r : ℕ} {d : A →+ A} (h : Next P Q r d)

include h

theorem row_eq (hb : P.Bounded) (hp : P.Hard) (hr : 0 < r) : Q.row = P.row := by
  funext j
  apply SetLike.ext
  intro x
  rw [h.cycles]
  exact ⟨And.left, fun hx => ⟨hx, h.diff.vanish hb hp hp hr hx⟩⟩

theorem bd_eq (hb : P.Bounded) (hp : P.Hard) (hr : 0 < r) : Q.bd = P.bd := by
  funext j
  apply SetLike.ext
  intro x
  refine ⟨?_, h.oldBoundaries⟩
  intro hx
  obtain ⟨y, hy, he⟩ := (h.boundaries j x).mp hx
  exact P.addBack he (P.bdAt (h.diff.vanish hb hp hp hr hy) (by omega))

theorem stable (hb : P.Bounded) (hp : P.Hard) (hr : 0 < r) : Q = P := by
  have h₁ := h.row_eq hb hp hr
  have h₂ := h.bd_eq hb hp hr
  have h₃ := h.op
  cases Q
  cases P
  dsimp only at h₁ h₂ h₃
  subst_vars
  rfl

end Next

namespace Tower

variable (T : Tower A)

theorem bounded (hb : (T.page 0).Bounded) (r : ℕ) : (T.page r).Bounded := by
  induction r with
  | zero => exact hb
  | succ r ih => exact (T.step r).bounded ih

theorem hard (hb : (T.page 0).Bounded) (hp : (T.page 0).Hard) (r : ℕ) :
    (T.page r).Hard := by
  induction r with
  | zero => exact hp
  | succ r ih =>
    by_cases hr : r = 0
    · subst r
      exact (T.step 0).homology hp
    · rw [(T.step r).stable (T.bounded hb r) ih (Nat.pos_of_ne_zero hr)]
      exact ih

theorem vanish (hb : (T.page 0).Bounded) (hp : (T.page 0).Hard)
    (r : ℕ) (hr : 0 < r) {j : ℤ} {x : A} (hx : x ∈ (T.page r).row j) :
    T.d r x ∈ (T.page r).bd (j - r) :=
  (T.step r).diff.vanish (T.bounded hb r) (T.hard hb hp r) (T.hard hb hp r) hr hx

theorem stable (hb : (T.page 0).Bounded) (hp : (T.page 0).Hard) (r : ℕ) :
    T.page (r+1) = T.page 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact ((T.step (r+1)).stable (T.bounded hb _) (T.hard hb hp _) (by omega)).trans ih

end Tower

end TruthMines.Results.FilteredLefschetz
