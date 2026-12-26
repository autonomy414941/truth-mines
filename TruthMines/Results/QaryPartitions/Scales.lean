module

public import TruthMines.Results.HypercubePartitions.Scales
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Fitting the symbols and both label coordinates

At scale H = q^k a group has (H+q−2)/(q−1) symbols. The number of
groups in each block is large but bounded as the length tends to
infinity. This keeps both the zero-column and the rounding losses small.
-/

public section

namespace TruthMines.Results.QaryPartitions

open TruthMines.Results.HypercubePartitions

open Filter

private theorem scale {q L : ℕ} (hq : 1 < q) (hl : 0 < L) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ k : ℕ, A ≤ q^k ∧ L ≤ X/(q^k+(q-2)) ∧ X/(q^k+(q-2)) < q*(2*L) := by
  have pos : 0 < 2*L := by omega
  filter_upwards [eventually_ge_atTop ((q*(A+q))* (2*L))] with X hx
  have large := (Nat.le_div_iff_mul_le pos).mpr hx
  let k := Nat.log q (X/(2*L))
  have small : 0 < q*(A+q) := by positivity
  have below : q^k ≤ X/(2*L) := Nat.pow_log_le_self _ (small.trans_le large).ne'
  have above : X/(2*L) < q*q^k := by
    simpa [k,pow_succ'] using Nat.lt_pow_succ_log_self hq (X/(2*L))
  have room := Nat.lt_of_mul_lt_mul_left (large.trans_lt above)
  have wp : 0 < q^k + (q-2) := by positivity
  refine ⟨k,by omega, (Nat.le_div_iff_mul_le wp).mpr ?_, (Nat.div_lt_iff_lt_mul wp).mpr ?_⟩
  · apply le_trans _ ((Nat.le_div_iff_mul_le pos).mp below)
    calc
      _ ≤ L*(q^k+q^k) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
      _ = _ := by ring
  · exact ((Nat.div_lt_iff_lt_mul pos).mp above).trans_le
      ((le_of_eq (by ring : q*q^k*(2*L) = q*(2*L)*q^k)).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

private theorem loss {m x y z k : ℕ} (h : m^k*x ≤ (m+1)^k*y) (l : m*y ≤ (m+1)*z) :
    m^(k+1)*x ≤ (m+1)^(k+1)*z := by
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
  apply (Nat.mul_le_mul_left m h).trans
  rw [mul_left_comm,mul_left_comm (m+1)]
  exact Nat.mul_le_mul_left _ l

private theorem multiple {m x y : ℕ} (h : m*x ≤ (m+1)*y) (k : ℕ) :
    m*(k*x) ≤ (m+1)*(k*y) := by
  rw [mul_left_comm,mul_left_comm (m+1)]
  exact Nat.mul_le_mul_left _ h

theorem fit_symbols {d m b q : ℕ} (hd : 0 < d) (hm : 0 < m) (hb : m < b) (hq : 1 < q)
    (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p k l t : ℕ, p.Prime ∧ 0 < l ∧ p*l ≤ q^k ∧
      t.Prime ∧ d ≤ t ∧ b*t ≤ p^2*l ∧ d*((p+1)*(q^k+(q-2))) ≤ n*(q-1) ∧
      m^6*((n+r)*(q-1)) ≤ (m+1)^6*(d*(b-1)*t) := by
  obtain ⟨B,hB⟩ := prime_supply hm d
  let L := B+1
  let A := (m+B)*(q*(2*L)*b) + m*(q-2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scale hq (show 0 < L by omega) A)
  filter_upwards [eventually_ge_atTop ((N + m*(d+r*(q-1)))*d)] with n hn
  let X := n*(q-1)/d
  have big : N + m*(d+r*(q-1)) ≤ X := (Nat.le_div_iff_mul_le hd).mpr
    (hn.trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨k,hk,hlo,hhi⟩ := hN X (by omega)
  let H := q^k
  let W := H+(q-2)
  have wp : 0 < W := by unfold W H; positivity
  let Y := X/W
  have yb : B+1 ≤ Y := hlo
  obtain ⟨p,hp,_,py,yp⟩ := hB (Y-1) (by omega)
  have pp := hp.pos
  have pl : p ≤ q*(2*L) := py.trans ((Nat.sub_le _ _).trans hhi.le)
  let u := H/(p*b)
  have bp : 0 < b := by omega
  have pb : 0 < p*b := by positivity
  have ul : m+B ≤ u := (Nat.le_div_iff_mul_le pb).mpr
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b pl)).trans
      ((Nat.le_add_right _ _).trans hk))
  have vol : B ≤ p^2*u :=
    (show B ≤ u by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨t,ht,dt,tv,vt⟩ := hB _ vol
  have up : 0 < u := by omega
  refine ⟨p,k,b*u,t,hp,by positivity,by rw [←mul_assoc]; exact Nat.mul_div_le _ _,
    ht,dt,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left b tv).trans_eq (by ring)
  · apply le_trans _ (Nat.mul_div_le (n*(q-1)) d)
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le wp).mp (show p+1 ≤ Y by omega))
  have a : m*((n+r)*(q-1)) ≤ (m+1)*(d*X) := by
    have slack : m*(d+r*(q-1)) ≤ d*X :=
      (show m*(d+r*(q-1)) ≤ X by omega).trans (Nat.le_mul_of_pos_left _ hd)
    have h : (n+r)*(q-1) ≤ d*X + (d+r*(q-1)) := by
      have h : n*(q-1) < d*(X+1) := Nat.lt_mul_div_succ _ hd
      rw [mul_add,mul_one] at h
      rw [add_mul]
      omega
    exact (Nat.mul_le_mul_left m h).trans (by rw [mul_add,add_mul,one_mul];omega)
  have c : m*X ≤ (m+1)*(p*W) := by
    rw [show Y-1+2 = Y+1 by omega] at yp
    have h : X ≤ (Y+1)*W := by rw [mul_comm];exact (Nat.lt_mul_div_succ _ wp).le
    exact (Nat.mul_le_mul_left m h).trans (by
      rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ yp)
  have w : m*W ≤ (m+1)*H := by
    have : m*(q-2) ≤ H := (Nat.le_add_left _ _).trans hk
    unfold W
    rw [mul_add,add_mul,one_mul]
    omega
  have pack : m*(p*H) ≤ (m+1)*(b*(p^2*u)) := by
    have h : m*(u+1) ≤ (m+1)*u := by rw [mul_add,add_mul,one_mul,mul_one];omega
    calc
      _ ≤ m*(p*(p*b*(u+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ H pb).le)
      _ = (b*p^2)*(m*(u+1)) := by ring
      _ ≤ (b*p^2)*((m+1)*u) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have prime : m*(p^2*u) ≤ (m+1)*t := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans vt
  have last : m*(b*t) ≤ (m+1)*((b-1)*t) := by
    have h : m*b ≤ (m+1)*(b-1) := by
      conv_lhs => rw [show b=b-1+1 by omega,mul_add,mul_one]
      rw [add_mul,one_mul]; omega
    rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ h
  have start : m^1*((n+r)*(q-1)) ≤ (m+1)^1*(d*X) := by simpa using a
  rw [mul_assoc d]
  exact loss (loss (loss (loss (loss start (multiple c d)) (multiple (multiple w p) d))
    (multiple pack d)) (multiple (multiple prime b) d)) (multiple last d)

end TruthMines.Results.QaryPartitions
