module

public import TruthMines.Results.ProgressionColors.Nested
public import TruthMines.Results.ProgressionColors.Mixing
public import TruthMines.Results.ProgressionColors.Centres
public import TruthMines.Results.ProgressionColors.CentreBounds

/-! # Dimensions and small costs for the thin-shell construction -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors

open Real Filter

variable {j t k m n D q p a b d : ℕ}

abbrev Palette (j k m p t a b d : ℕ) :=
  PairPalette 1024 (5*k+1) m (4^m) (2^(400*j)) (2^(10^11*k)) (32*(401*j)) p t a b d k

structure Params (j t k m n D q p a b d : ℕ) : Prop where
  hj : 1 ≤ j
  ht : t = 4^j
  hk : k = t^11
  hm : m = t^10
  hn : n = 10^8*k^2
  hD : D = m*n
  hq : q = 1+6*4^k
  hp : p = 10^8*t^21
  ha : a = 32*(16*t^4)*(10^4*t^16)
  hb : b = 32*(16*t^4)*(10^6*j*t^5)
  hd : d = 10^8*t^20

/-- Common hypotheses for the shell sampling and sign matrices. -/
structure Shell (j t k m n D q p : ℕ) : Prop where
  hj : 1 ≤ j
  ht : t = 4^j
  hm : t^7 ≤ m
  hmk : m ≤ k
  hk : k ≤ t^11
  hn : n = 10^8*k^2
  hD : D = m*n
  hq : q = 1+6*4^k
  hp : n = p*t

namespace Shell

variable (h : Shell j t k m n D q p)
include h

theorem basic :
    4 ≤ t ∧ j ≤ t ∧ 800*j ≤ m ∧ m ≤ k ∧ 1024 ≤ k ∧
    1024 ≤ n ∧ n = p*t ∧ n ≤ D ∧ k ≤ D ∧ D ≤ 10^8*k^4 ∧
    D ≤ 2^(100*j) ∧ 2^(100*j) ≤ 2^k := by
  have hj := h.hj
  have h4 : 4 ≤ t := by rw [h.ht]; simpa using Nat.pow_le_pow_right (by decide : 0<4) hj
  have hjt : j ≤ t := by
    rw [h.ht]
    exact (Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_left (by decide) j)
  have hm : 800*j ≤ m := by
    refine le_trans ?_ h.hm
    rw [pow_succ]
    exact Nat.mul_le_mul ((by norm_num : 800 ≤ 4^6).trans (Nat.pow_le_pow_left h4 _)) hjt
  have hmk := h.hmk
  have hk : 1024 ≤ k := by
    exact (by norm_num : 1024 ≤ 4^7).trans ((Nat.pow_le_pow_left h4 7).trans (h.hm.trans hmk))
  have hkn : k ≤ n := by
    rw [h.hn]
    exact (Nat.le_self_pow (by decide : (2:ℕ)≠0) k).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hn := h.hp
  have hnD : n ≤ D := by rw [h.hD]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hd : D ≤ 10^8*k^4 := by
    rw [h.hD,h.hn,show 10^8*k^4 = k^2*(10^8*k^2) by ring]
    exact Nat.mul_le_mul_right _ (hmk.trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) k))
  have hd' : D ≤ 2^(100*j) := by
    have hu : D ≤ 10^8*t^33 := by
      rw [h.hD,h.hn,show 10^8*t^33 = t^11*(10^8*(t^11)^2) by ring]
      exact Nat.mul_le_mul (hmk.trans h.hk) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.hk 2))
    apply hu.trans
    apply (Nat.mul_le_mul_right _ (by norm_num : 10^8 ≤ 2^27)).trans
    rw [h.ht,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨h4,hjt,hm,hmk,hk,hkn.trans' hk,hn,hnD,hkn.trans hnD,hd,hd',
    Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem base :
    Odd q ∧ 4^k ≤ q ∧ q ≤ 7*4^k ∧ q ≤ 2^(3*k) ∧ q*D ≤ 2^(4*k) ∧ D^2*k*q ≤ 4^(5*k) := by
  obtain ⟨_,_,_,_,hk,_,_,_,hkD,_,hd,hd'⟩ := h.basic
  have hD := hd.trans hd'
  have hu : q ≤ 7*4^k := by
    rw [h.hq]
    have : 0 < (4:ℕ)^k := by positivity
    omega
  have hq : q ≤ 2^(3*k) := by
    apply hu.trans
    apply (Nat.mul_le_mul_right _ (by norm_num : 7 ≤ 2^3)).trans
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hqD := Nat.mul_le_mul hq hD
  rw [←pow_add, show 3*k+k=4*k by omega] at hqD
  refine ⟨⟨3*4^k,by rw [h.hq];omega⟩,by rw [h.hq];omega,hu,hq,hqD,?_⟩
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (hkD.trans hD)) hq).trans
  rw [←pow_mul,←pow_add,←pow_add,show (4:ℕ)=2^2 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem errors :
    6*(k:ℝ)*D + 2 ≤ exp ((m:ℝ)/2) ∧
    q^D < 2^(2^(400*j)) ∧
    (((5*k+1:ℕ):ℝ)*((k*D:ℕ):ℝ))*exp (-((32*(401*j):ℕ):ℝ)/32) < 1 := by
  obtain ⟨_,_,hm,_,hk,_,_,_,hkD,_,hd,_⟩ := h.basic
  have hj := h.hj
  have h8 : 8*D^3 ≤ 2^(400*j) := by
    apply (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hd 3)).trans
    rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hE : (2:ℝ)^(400*j) ≤ exp (400*j) := by
    have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]) (400*j)
    rw [←exp_nat_mul,mul_one] at this
    simpa using this
  have hpow : D^2 ≤ D^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb : 6*k*D+2 ≤ 8*D^3 := by
    have hd2 : 1 ≤ D^2 := one_le_pow₀ (by omega)
    nlinarith
  refine ⟨?_,?_,?_⟩
  · have hm' : (800:ℝ)*j ≤ m := by exact_mod_cast hm
    exact (show 6*(k:ℝ)*D+2 ≤ 2^(400*j) by exact_mod_cast hb.trans h8).trans
      (hE.trans (exp_le_exp.mpr (by linarith)))
  · have hu := Nat.pow_le_pow_left h.base.2.2.2.1 D
    rw [← pow_mul] at hu
    exact hu.trans_lt (Nat.pow_lt_pow_right (by decide) (by rw [mul_assoc] at hb ⊢; omega))
  · have hJ : (5*k+1)*(k*D) ≤ 8*D^3 := by
      calc
        _ ≤ (8*D)*(D*D) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hkD)
        _ = _ := by ring
    have hJ' : (((5*k+1:ℕ):ℝ)*((k*D:ℕ):ℝ)) ≤ 2^(400*j) := by exact_mod_cast hJ.trans h8
    apply (mul_le_mul_of_nonneg_right (hJ'.trans hE) (exp_pos _).le).trans_lt
    rw [←exp_add,exp_lt_one_iff]
    push_cast
    linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]

end Shell

namespace Params

variable (h : Params j t k m n D q p a b d)
include h

theorem shell : Shell j t k m n D q p := by
  have ht : 0 < t := by rw [h.ht]; positivity
  exact ⟨h.hj,h.ht,by rw [h.hm]; gcongr; decide,by rw [h.hm,h.hk]; gcongr; decide,
    h.hk.le,h.hn,h.hD,h.hq,by rw [h.hn,h.hp,h.hk]; ring⟩

theorem basic :
    4 ≤ t ∧ j ≤ t ∧ 800*j ≤ m ∧ m ≤ k ∧ 1024 ≤ k ∧
    1024 ≤ n ∧ n = p*t ∧ n ≤ D ∧ k ≤ D ∧ D ≤ 10^8*k^4 ∧
    D ≤ 2^(100*j) ∧ 2^(100*j) ≤ 2^k := h.shell.basic

theorem base :
    Odd q ∧ 4^k ≤ q ∧ q ≤ 7*4^k ∧ q ≤ 2^(3*k) ∧ q*D ≤ 2^(4*k) ∧ D^2*k*q ≤ 4^(5*k) := h.shell.base

theorem errors :
    6*(k:ℝ)*D + 2 ≤ exp ((m:ℝ)/2) ∧
    q^D < 2^(2^(400*j)) ∧
    (((5*k+1:ℕ):ℝ)*((k*D:ℕ):ℝ))*exp (-((32*(401*j):ℕ):ℝ)/32) < 1 := h.shell.errors

end Params
end TruthMines.Results.ProgressionColors
