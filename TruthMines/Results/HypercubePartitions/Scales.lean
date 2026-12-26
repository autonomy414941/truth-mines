module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting

/-!
# Fitting the blocks to an arbitrary length

Keep the plane order large but bounded as the length tends to infinity.
A dyadic scale provides enough room for the free coordinate. A second
prime supplies the interpolation alphabet.
-/

public section

namespace TruthMines.Results.HypercubePartitions

open Filter Chebyshev TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology

private theorem close_prime {a : ℕ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ p ≤ n ∧ a*n ≤ (a+1)*p := by
  let c : ℝ := a / (↑a+1)
  have cp : 0 < c := by unfold c; positivity
  have cl : c < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : Tendsto (fun n : ℕ => θ (c*n) / n) atTop (𝓝 c) := by
    have h := (theta_ratio.comp (tendsto_natCast_atTop_atTop.const_mul_atTop cp)).mul_const c
    rw [one_mul] at h
    convert h using 1
    ext n
    simp only [Function.comp_apply, div_mul_eq_div_div, div_mul_eq_mul_div]
    field_simp
  have h₂ : Tendsto (fun n : ℕ => θ n / n) atTop (𝓝 1) :=
    theta_ratio.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually_lt h₂ cl, eventually_gt_atTop 0] with n hn hn'
  have lt : θ (c*n) < θ n := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ))).mp hn
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE_log] at lt
  by_contra! h
  have eq : ⌊c*n⌋₊.primesLE = n.primesLE := by
    ext p
    simp only [Nat.mem_primesLE]
    refine ⟨fun ⟨le, hp⟩ => ⟨le.trans ?_, hp⟩, fun ⟨le, hp⟩ => ⟨?_, hp⟩⟩
    · apply Nat.floor_le_of_le
      simpa using mul_le_mul_of_nonneg_right cl.le (by positivity : 0 ≤ (n : ℝ))
    · apply Nat.le_floor
      dsimp [c]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast (h p hp le).le
  rw [eq] at lt
  exact lt_irrefl _ lt

/-- Primes just below every sufficiently large bound with a fixed lower cutoff. -/
theorem prime_supply {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ∃ B : ℕ, ∀ n ≥ B, ∃ p, p.Prime ∧ d ≤ p ∧ p ≤ n ∧ m*(n+2) ≤ (m+1)*p := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (close_prime (show 0 < 2*m by omega))
  refine ⟨B + (2*m+1)*(d+4*m), fun n hn => ?_⟩
  obtain ⟨p,hp,pn,h⟩ := hB n (by omega)
  have big : d+4*m ≤ p :=
    Nat.le_of_mul_le_mul_left (le_trans (show (2*m+1)*(d+4*m) ≤ n by omega)
      ((Nat.le_mul_of_pos_left n (by omega : 0 < 2*m)).trans h)) (by omega)
  refine ⟨p, hp, by omega, pn, ?_⟩
  rw [mul_assoc, add_mul, one_mul, mul_assoc] at h
  rw [mul_add, add_mul, one_mul]
  omega

/-- For X large choose H = 2^k with L ≤ X/H < 2L and H ≥ A. -/
private theorem dyadic_scale {L : ℕ} (hL : 0 < L) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ k : ℕ, A ≤ 2^k ∧ L ≤ X/2^k ∧ X/2^k < 2*L := by
  filter_upwards [eventually_ge_atTop ((2*A+1)*L)] with X hx
  have large := (Nat.le_div_iff_mul_le hL).mpr hx
  let k := Nat.log 2 (X/L)
  have below : 2^k ≤ X/L := Nat.pow_log_le_self _ (by omega)
  have above : X/L < 2^k*2 := by
    simpa [k, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X/L)
  refine ⟨k, by omega, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hL).mp below
  · exact ((Nat.div_lt_iff_lt_mul hL).mp above).trans_eq (by ring)

/-- Fit d blocks of essentially q bits apiece and incur at most four
loss factors of (m+1)/m, including the additive margin r. -/
theorem fit_blocks {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p k l q : ℕ, p.Prime ∧ 0 < l ∧ p*l ≤ 2^k ∧
      q.Prime ∧ d ≤ q ∧ q ≤ p^2*l ∧ d*((p+1)*2^k) ≤ n ∧
      m^4*(n+r) ≤ (m+1)^4*(d*q) := by
  obtain ⟨B,hB⟩ := prime_supply hm d
  let L := B+1
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (dyadic_scale (show 0 < L by omega) ((m+B)*(2*L)))
  filter_upwards [eventually_ge_atTop ((N + m*(d+r))*d)] with n hn
  let X := n/d
  have big : N + m*(d+r) ≤ X := (Nat.le_div_iff_mul_le hd).mpr hn
  obtain ⟨k,hk,hlo,hhi⟩ := hN X (by omega)
  let H := 2^k
  have hH : 0 < H := by unfold H; positivity
  let Y := X/H
  have yb : B+1 ≤ Y := hlo
  obtain ⟨p,hp,_,py,yp⟩ := hB (Y-1) (by omega)
  have pp := hp.pos
  have pl : p ≤ 2*L := py.trans ((Nat.sub_le _ _).trans hhi.le)
  let l := H/p
  have ll : m+B ≤ l := (Nat.le_div_iff_mul_le pp).mpr ((Nat.mul_le_mul_left _ pl).trans hk)
  have vol : B ≤ p^2*l :=
    (show B ≤ l by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨q,hq,dq,qv,vq⟩ := hB _ vol
  refine ⟨p,k,l,q,hp,by omega, Nat.mul_div_le H p,hq,dq,qv,?_,?_⟩
  · apply le_trans _ (Nat.mul_div_le n d)
    exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hH).mp (show p+1 ≤ Y by omega))
  have a : m*(n+r) ≤ (m+1)*(d*X) := by
    have slack : m*(d+r) ≤ d*X :=
      (show m*(d+r) ≤ X by omega).trans (Nat.le_mul_of_pos_left _ hd)
    have h : n+r ≤ d*X + (d+r) := by
      have h : n < d*(X+1) := Nat.lt_mul_div_succ _ hd
      rw [mul_add, mul_one] at h
      omega
    exact (Nat.mul_le_mul_left m h).trans (by rw [mul_add, add_mul, one_mul]; omega)
  have b : m*X ≤ (m+1)*(p*H) := by
    rw [show Y-1+2 = Y+1 by omega] at yp
    have h : X ≤ (Y+1)*H := by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hH).le
    exact (Nat.mul_le_mul_left m h).trans (by
      rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ yp)
  have c : m*(p*H) ≤ (m+1)*(p^2*l) := by
    have h : m*(l+1) ≤ (m+1)*l := by rw [mul_add, add_mul, one_mul, mul_one]; omega
    calc
      _ ≤ m*(p*(p*(l+1))) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ H pp).le)
      _ = p^2*(m*(l+1)) := by ring
      _ ≤ p^2*((m+1)*l) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  calc
    _ = m^3*(m*(n+r)) := by ring
    _ ≤ m^3*((m+1)*(d*X)) := Nat.mul_le_mul_left _ a
    _ = m^2*(m+1)*d*(m*X) := by ring
    _ ≤ m^2*(m+1)*d*((m+1)*(p*H)) := Nat.mul_le_mul_left _ b
    _ = m*(m+1)^2*d*(m*(p*H)) := by ring
    _ ≤ m*(m+1)^2*d*((m+1)*(p^2*l)) := Nat.mul_le_mul_left _ c
    _ = (m+1)^3*d*(m*(p^2*l)) := by ring
    _ ≤ (m+1)^3*d*((m+1)*q) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans vq)
    _ = _ := by ring

end TruthMines.Results.HypercubePartitions
