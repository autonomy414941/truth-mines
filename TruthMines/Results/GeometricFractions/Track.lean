module

public import TruthMines.Results.GeometricFractions.Descent

/-!
# Following prime relations along the orbit

Choose one primitive relation at each sufficiently late stage. After
discarding another finite prefix, all active partial derivatives are
already nonzero at the origin.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial
open PowerSeries (order)

variable {I K : Type} [Field K] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

def tip (P : Form I K) (i : I) := (P.coeff (Finsupp.single i 1)).coeff 0

def Regular (o : Orbit I K) (d : I → ℕ) (n : ℕ) (P : Form I K) :=
  Holds (o.y n) d P ∧ Prime P ∧ ∀ i, 0 < d i → tip P i ≠ 0

structure Track (o : Orbit I K) (d : I → ℕ) where
  tight : Tight o.y d
  p : ℕ → Form I K
  regular : ∀ᶠ n in atTop, Regular o d n (p n)

theorem tip_eq (o : Orbit I K) (n : ℕ) (P : Form I K) (i : I) :
    tip P i = PowerSeries.constantCoeff (read (o.y n) (pderiv i P)) := by
  rw [read_zero _ (o.origin n),coeff_pderiv]
  simp [tip]

variable [CharZero K] [Fintype I]

theorem track_exists (ht : Tight o.y d) (hp : Holds (o.y n) d P) (hi : 0 < d i) :
    Nonempty (Track o d) := by
  have hex (m : ℕ) : ∃ Q, n ≤ m → Holds (o.y m) d Q ∧ Prime Q := by
    by_cases hm : n ≤ m
    · suffices ∃ Q, Holds (o.y m) d Q ∧ Prime Q by
        obtain ⟨Q,hq⟩ := this
        exact ⟨Q,fun _ => hq⟩
      induction m, hm using Nat.le_induction with
      | base => exact exists_prime hp
      | succ m hm ih =>
        obtain ⟨Q,hq,_⟩ := ih
        exact Orbit.next ht hq hi
    · exact ⟨0,fun h => (hm h).elim⟩
  choose p h using hex
  refine ⟨ht,p,?_⟩
  have hh : ∀ᶠ m in atTop, ∀ j, 0 < d j → tip (p m) j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < d j
    · let f m := read (o.y m) (pderiv j (p m))
      have he : ∀ᶠ m in atTop, (order (f m)).toNat = 0 := by
        refine eventually_zero_of_halves _ o.q o.grow ?_
        filter_upwards [eventually_ge_atTop n] with m hm
        exact Orbit.shrink ht (h m hm).1 (h (m+1) (by omega)).1 (h (m+1) (by omega)).2 hj
      filter_upwards [he,eventually_ge_atTop n] with m hm hn _
      have hx := PowerSeries.coeff_order (show f m ≠ 0 from ht.partial_ne (h m hn).1 hj)
      rw [hm,PowerSeries.coeff_zero_eq_constantCoeff] at hx
      rw [tip_eq o m]
      exact hx
    · exact Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [hh,eventually_ge_atTop n] with m hm hn
  exact ⟨(h m hn).1,(h m hn).2,hm⟩

end TruthMines.GeometricFractions
