module

public import TruthMines.Results.ShortLaw.Runs

/-!
# Cycles with separated ends for every sufficiently long power
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P K q z x y : ℕ} {I : Span}

def cutoff (P K : ℕ) := (4*K+2)*(K*P)

structure Fits (P : ℕ) (I : Span) (q : ℕ) : Prop where
  pos : 0 < P
  dvd : P ∣ q
  left : 3*P < I.len % q
  right : I.len % q + 3*P < q

theorem Fits.long (h : Fits P I q) : I.lo + 3*P < I.hi := by
  have ha := (h.left.trans_le (Nat.mod_le I.len q))
  unfold Span.len at ha; omega

theorem Fits.qpos (h : Fits P I q) : 0 < q := by have := h.right; omega

theorem choose_wheel (hp : 0 < P) (hk : 4 ≤ K) (hi : cutoff P K ≤ I.len) :
    ∃ q, Fits P I q ∧ K*q ≤ I.len := by
  let b := I.len / (K*P)
  have he : 4*K+2 ≤ b := (Nat.le_div_iff_mul_le (by positivity)).mpr hi
  let q := (b-1)*P
  have hh : (4*K+1)*P ≤ q := Nat.mul_le_mul_right P (by omega)
  have hkp : 4*P ≤ K*P := Nat.mul_le_mul_right _ hk
  let r := I.len % (K*P)
  have hr : r < K*P := Nat.mod_lt _ (by positivity)
  have hd : I.len = r+K*P+K*q := by
    have hg : K*P + K*q = K*P*b := by
      unfold q
      calc
        _ = K*P*((b-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]
    rw [add_assoc,hg]
    exact (Nat.mod_add_div _ _).symm
  have hv : r + K*P + 3*P < q := by
    rw [add_mul, one_mul,mul_assoc] at hh
    omega
  have hm : I.len % q = r+K*P := by
    rw [hd,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  exact ⟨q,⟨hp,dvd_mul_left _ _,by rw [hm]; omega,by rw [hm]; omega⟩,by omega⟩

def ph (I : Span) (q x : ℕ) := (x-I.lo)%q

theorem Fits.step (h : Fits P I q) (hx : I.lo ≤ x) :
    ph I q (x+1) = ph I q x + 1 ∨ (ph I q x + 1 = q ∧ ph I q (x+1) = 0) := by
  have hl := Nat.mod_lt (x-I.lo) h.qpos
  unfold ph
  rw [show x+1-I.lo = x-I.lo+1 by omega, Nat.add_mod, Nat.mod_eq_of_lt
    (show 1 < q by have := h.right; have := h.pos; omega)]
  by_cases hn : (x-I.lo)%q+1 < q
  · left; rw [Nat.mod_eq_of_lt hn]
  · right
    rw [show (x-I.lo)%q+1 = q by omega, Nat.mod_self]
    simp

theorem phase_label {w : Tape} (h : Fits P I q) (f : Flat w P I)
    (hx : I.lo ≤ x) (hx' : x < I.hi) (hy : I.lo ≤ y) (hy' : y < I.hi)
    (he : ph I q x = ph I q y) : w x = w y := by
  have hmod := Nat.ModEq.of_dvd h.dvd (show x-I.lo ≡ y-I.lo [MOD q] from he)
  have hd := hmod.add_left I.lo
  rw [Nat.add_sub_of_le hx, Nat.add_sub_of_le hy] at hd
  exact f.eq hx hx' hy hy' hd

end TruthMines.Results.ShortLaw
