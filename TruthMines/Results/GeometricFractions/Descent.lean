module

public import TruthMines.Results.GeometricFractions.Orbit

/-!
# Descent of gradient orders

If a partial derivative first appears at degree k, its section of
index k modulo q has a nonzero coefficient at degree k / q. Changing
coordinates preserves its order and dropping scalar factors can only
reduce it further.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial
open PowerSeries (order)

variable {I K : Type} [Field K] [Fintype I] {o : Orbit I K}
    {n k : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

private theorem order_eq {x : K⟦X⟧} (h : PowerSeries.constantCoeff x ≠ 0) : order x = 0 := by
  have he := PowerSeries.order_le 0 (show PowerSeries.coeff 0 x ≠ 0 by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff])
  simpa using he

theorem Orbit.descent (hp : Holds (o.y n) d P)
    (hi : PowerSeries.coeff k (read (o.y n) (pderiv i P)) ≠ 0) :
    order (read (o.y (n+1)) (pderiv i (o.transfer n (k % o.q n) d P))) ≤ ↑(k / o.q n) := by
  have hr := Nat.mod_lt k (o.pos n)
  have he := congrArg order (transfer_partial hp hr i)
  rw [PowerSeries.order_mul,PowerSeries.order_mul,order_eq (o.factor_zero n d),zero_add] at he
  refine (le_add_self).trans (he.le.trans (PowerSeries.order_le _ ?_))
  rwa [split_partial (o.pos n) (o.w n) hr, Nat.div_add_mod, ← o.scale]

theorem Orbit.next [CharZero K] (ht : Tight o.y d) (hp : Holds (o.y n) d P)
    (hi : 0 < d i) : ∃ Q, Holds (o.y (n+1)) d Q ∧ Prime Q := by
  have hx := PowerSeries.coeff_order (ht.partial_ne hp hi)
  have he := Orbit.descent hp hx
  refine exists_prime (P := o.transfer n ((order (read (o.y n) (pderiv i P))).toNat % o.q n) d P)
    ⟨?_,transfer_zero hp (Nat.mod_lt _ (o.pos n)),o.transfer_box _ _ hp.2.2⟩
  intro hz
  rw [hz,map_zero,map_zero,PowerSeries.order_zero] at he
  exact (ENat.natCast_lt_top _).not_ge he

theorem Orbit.shrink [CharZero K] (ht : Tight o.y d) (hp : Holds (o.y n) d P)
    (hq : Holds (o.y (n+1)) d Q) (hpr : Prime Q) (hi : 0 < d i) :
    (order (read (o.y (n+1)) (pderiv i Q))).toNat ≤
      (order (read (o.y n) (pderiv i P))).toNat / o.q n := by
  let k := (order (read (o.y n) (pderiv i P))).toNat
  have he := Orbit.descent hp (PowerSeries.coeff_order (ht.partial_ne hp hi))
  obtain ⟨c,hc⟩ := ht.factor _ _ hq hpr _ (o.transfer_box n (k % o.q n) hp.2.2)
    (transfer_zero hp (Nat.mod_lt _ (o.pos n)))
  rw [hc,pderiv_C_mul,map_mul,PowerSeries.order_mul] at he
  exact ENat.toNat_le_of_le_natCast (le_add_self.trans he)

theorem eventually_zero_of_halves (a q : ℕ → ℕ) (hq : ∀ n, 2 ≤ q n)
    (h : ∀ᶠ n in atTop, a (n+1) ≤ a n / q n) : ∀ᶠ n in atTop, a n = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hx : ∃ k, ∃ n ≥ N, a n = k := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.find_spec hx
  have hz : a n = 0 := by
    by_contra! hne
    have hm := Nat.find_min' hx ⟨n+1,by omega,rfl⟩
    exact (he.le.trans hm).not_gt ((hN n hn).trans_lt
      (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (hq n)))
  refine eventually_atTop.2 ⟨n,fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact hz
  | succ m hm ih =>
    have hh := hN m (hn.trans hm)
    simpa [ih] using hh

end TruthMines.GeometricFractions
