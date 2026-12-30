module

public import TruthMines.Results.FilteredLefschetz.Statement


/-! Powers, injectivity toward the opposite row and primitive reduction. -/

public section

namespace TruthMines.Results.FilteredLefschetz

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


namespace Page

variable (P : Page A) {j k : ℤ} {x y : A}

theorem rowAt (hx : x ∈ P.row j) (e : j = k) : x ∈ P.row k := e ▸ hx

theorem bdAt (hx : x ∈ P.bd j) (e : j = k) : x ∈ P.bd k := e ▸ hx

theorem addBack (h : x - y ∈ P.bd j) (hy : y ∈ P.bd j) : x ∈ P.bd j := by
  simpa only [sub_add_cancel] using (P.bd j).add_mem h hy

theorem takeOut (hx : x ∈ P.bd j) (h : x - y ∈ P.bd j) : y ∈ P.bd j := by
  simpa only [sub_sub_cancel] using (P.bd j).sub_mem hx h

theorem up_zero (x : A) : P.up 0 x = x := rfl

theorem up_succ (n : ℕ) (x : A) : P.up (n+1) x = P.L (P.up n x) := rfl

theorem up_add (m n : ℕ) (x : A) : P.up (m+n) x = P.up m (P.up n x) := by
  induction m with
  | zero => rw [Nat.zero_add, up_zero]
  | succ m ih => rw [Nat.succ_add, up_succ, ih, up_succ]

theorem up_L (n : ℕ) (x : A) : P.up n (P.L x) = P.up (n+1) x := by
  exact (P.up_add n 1 x).symm

theorem upRow (n : ℕ) (hx : x ∈ P.row j) : P.up n x ∈ P.row (j + 2 * n) := by
  induction n with
  | zero => exact P.rowAt hx (by omega)
  | succ n ih => exact P.rowAt (P.raiseRow ih) (by omega)

theorem upBd (n : ℕ) (hx : x ∈ P.bd j) : P.up n x ∈ P.bd (j + 2 * n) := by
  induction n with
  | zero => exact P.bdAt hx (by omega)
  | succ n ih => exact P.bdAt (P.raiseBd ih) (by omega)

variable {P}

theorem Hard.short (h : P.Hard) {n k : ℕ} (hkn : k ≤ n)
    (hx : x ∈ P.row (-n : ℤ)) (hk : P.up k x ∈ P.bd (-(n : ℤ) + 2 * k)) :
    x ∈ P.bd (-n : ℤ) := by
  apply h.cancel n hx
  have he := P.upBd (n-k) hk
  rw [← P.up_add, Nat.sub_add_cancel hkn] at he
  exact P.bdAt he (by omega)

theorem Hard.primitive (h : P.Hard) (n : ℕ) (hx : x ∈ P.row (-n : ℤ)) :
    ∃ y ∈ P.row (-(n : ℤ) - 2), P.up (n+1) (x - P.L y) ∈ P.bd ((n : ℤ) + 2) := by
  have he : P.up (n+1) x ∈ P.row ((n+2 : ℕ) : ℤ) :=
    P.rowAt (P.upRow (n+1) hx) (by omega)
  obtain ⟨y, hy, hr⟩ := h.onto (n+2) he
  refine ⟨y, P.rowAt hy (by omega), ?_⟩
  rw [map_sub, P.up_L]
  exact P.bdAt hr (by omega)

end Page

namespace Compatible

variable {P : Page A} {Q : Page B} {r : ℕ} {f : A →+ B}
  (h : Compatible P Q r f) {j : ℤ} {x : A}

include h

theorem powers (n : ℕ) (hx : x ∈ P.row j) :
    f (P.up n x) - Q.up n (f x) ∈ Q.bd (j + 2 * n - r) := by
  induction n with
  | zero =>
    rw [P.up_zero, Q.up_zero, sub_self]
    exact (Q.bd _).zero_mem
  | succ n ih =>
    have h₁ := h.commute (P.upRow n hx)
    have h₂ := Q.raiseBd ih
    rw [map_sub] at h₂
    rw [P.up_succ, Q.up_succ, ← sub_add_sub_cancel _ (Q.L (f (P.up n x)))]
    exact (Q.bd _).add_mem (Q.bdAt h₁ (by omega)) (Q.bdAt h₂ (by omega))

theorem transfer (n : ℕ) (hx : x ∈ P.row j)
    (he : P.up n x ∈ P.bd (j + 2 * n)) : Q.up n (f x) ∈ Q.bd (j + 2 * n - r) :=
  Q.takeOut (h.bounds he) (h.powers n hx)

theorem propagate (n : ℕ) (hx : x ∈ P.row j)
    (he : f x ∈ Q.bd (j - r)) : f (P.up n x) ∈ Q.bd (j + 2 * n - r) :=
  Q.addBack (h.powers n hx) (Q.bdAt (Q.upBd n he) (by omega))

end Compatible

end TruthMines.Results.FilteredLefschetz
