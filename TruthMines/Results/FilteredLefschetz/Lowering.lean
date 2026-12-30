module

public import TruthMines.Results.FilteredLefschetz.Statement
import TruthMines.Results.FilteredLefschetz.Powers

/-! Vanishing of strictly lowering operators commuting with Lefschetz on classes. -/

public section

namespace TruthMines.Results.FilteredLefschetz

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]


namespace Compatible

variable {P : Page A} {Q : Page B} {r : ℕ} {f : A →+ B}
  (h : Compatible P Q r f) {x : A}

include h

theorem killPrimitive (hq : Q.Hard) (hr : 0 < r) (n : ℕ) (hx : x ∈ P.row (-n : ℤ))
    (he : P.up (n+1) x ∈ P.bd ((n : ℤ) + 2)) : f x ∈ Q.bd (-(n : ℤ) - r) := by
  have ht := h.transfer (n+1) hx (P.bdAt he (by omega))
  have hz : f x ∈ Q.bd (-((n+r : ℕ) : ℤ)) :=
    hq.short (n := n+r) (k := n+1) (by omega) (Q.rowAt (h.rows hx) (by omega))
      (Q.bdAt ht (by omega))
  exact Q.bdAt hz (by omega)

theorem descend (hp : P.Hard) (hq : Q.Hard) (hr : 0 < r) (n : ℕ)
    (hx : x ∈ P.row (-n : ℤ))
    (ih : ∀ y ∈ P.row (-(n : ℤ) - 2), f y ∈ Q.bd (-(n : ℤ) - 2 - r)) :
    f x ∈ Q.bd (-(n : ℤ) - r) := by
  obtain ⟨y, hy, he⟩ := hp.primitive n hx
  have hz : x - P.L y ∈ P.row (-n : ℤ) :=
    (P.row _).sub_mem hx (P.rowAt (P.raiseRow hy) (by omega))
  have ht := h.killPrimitive hq hr n hz he
  rw [map_sub] at ht
  exact Q.addBack ht (Q.bdAt (h.propagate 1 hy (ih y hy)) (by omega))

theorem negative (hb : P.Bounded) (hp : P.Hard) (hq : Q.Hard) (hr : 0 < r)
    (n : ℕ) (hx : x ∈ P.row (-n : ℤ)) : f x ∈ Q.bd (-(n : ℤ) - r) := by
  obtain ⟨b, hb⟩ := hb
  have aux : ∀ t i : ℕ, -(i : ℤ) < b + t →
      ∀ z ∈ P.row (-i : ℤ), f z ∈ Q.bd (-(i : ℤ) - r) := by
    intro t
    induction t with
    | zero =>
      intro i hi z hz
      exact h.bounds (hb _ (by omega) hz)
    | succ t ih =>
      intro i hi z hz
      apply h.descend hp hq hr i hz
      intro y hy
      exact Q.bdAt (ih (i+2) (by omega) y (P.rowAt hy (by omega))) (by omega)
  exact aux (-(n : ℤ) - b + 1).toNat n (by omega) x hx

theorem positive (hb : P.Bounded) (hp : P.Hard) (hq : Q.Hard) (hr : 0 < r)
    (n : ℕ) (hx : x ∈ P.row n) : f x ∈ Q.bd ((n : ℤ) - r) := by
  obtain ⟨y, hy, he⟩ := hp.onto n hx
  have ht := h.bounds he
  rw [map_sub] at ht
  exact Q.addBack ht (Q.bdAt (h.propagate n hy (h.negative hb hp hq hr n hy)) (by omega))

theorem vanish (hb : P.Bounded) (hp : P.Hard) (hq : Q.Hard) (hr : 0 < r)
    {j : ℤ} (hx : x ∈ P.row j) : f x ∈ Q.bd (j - r) := by
  by_cases hj : j ≤ 0
  · exact Q.bdAt (h.negative hb hp hq hr (-j).toNat (P.rowAt hx (by omega))) (by omega)
  · exact Q.bdAt (h.positive hb hp hq hr j.toNat (P.rowAt hx (by omega))) (by omega)

end Compatible

end TruthMines.Results.FilteredLefschetz
