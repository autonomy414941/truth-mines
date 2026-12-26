module

public import TruthMines.Results.CycleSeparation.Estimate
public import TruthMines.Results.CycleSeparation.Powers
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Iterating the coefficient improvement on all large odd widths -/

@[expose] public noncomputable section

open Finset
open scoped Classical
open TruthMines.Results.TriangularCapacity
namespace TruthMines.Results.CycleSeparation

def Achieves (c : ℝ) (n : ℕ) : Prop :=
  ∃ r : ℝ, Full (Fin n) r ∧ (n : ℝ)/2 - c/n ≤ r

def Uniform (c : ℝ) : Prop := ∃ K : ℕ, ∀ n ≥ K, n%2 = 1 → Achieves c n

variable {c : ℝ} {K n N : ℕ}

private theorem at_power {I : Type} [Fintype I] (hI : Fintype.card I = 1048576)
    (ih : ∀ m ≥ K, m%2 = 1 → Achieves c m)
    (hc : 0 ≤ c) (lc : c ≤ 128) (k : ℕ) (hk : 60 ≤ k)
    (eq : N = 2^k) (big : K+805306375 ≤ N) :
    Full (Fin (N+1)) (gain N c) := by
  obtain ⟨P⟩ := powers hI k hk
  let a := P.rule
  let m := Fintype.card a.Labels
  have hn : 8 * Fintype.card P.G = N := P.size.trans eq.symm
  have h : m + 805306375 = N := (label_deficit a hI).trans hn
  have odd : m%2 = 1 := by omega
  obtain ⟨r,hr,good⟩ := ih m (by omega) odd
  have nn : (2 : ℝ)^60 ≤ N := by
    exact_mod_cast (show 2^60 ≤ N by rw [eq]; exact Nat.pow_le_pow_right (by decide) hk)
  have size : (8 : ℝ)*Fintype.card P.G = N := by exact_mod_cast hn
  have lt := smaller (m := m) nn (by exact_mod_cast h) lc
  have core : Full a.Labels (m/2 - loss N c) :=
    Rate.weaken (hr.equiv (Fintype.equivFin _).symm) lt.1
      ((sub_le_sub_left lt.2 _).trans good)
  have applied := a.single_rate (gain_one nn lc) (copy_rate hI) core
    (by rw [size]; exact estimate nn hc lc)
  rw [hn] at applied
  exact applied

private theorem pad (h : Full (Fin (N+1)) (gain N c)) (hc : 0 ≤ c)
    (lo : N+1 ≤ n) (hi : n ≤ 2*N) (hn : n%2 = 1) (ev : N%2 = 0) :
    Achieves (next c) n := by
  let t := (n-(N+1))/2
  have ht : N+1+t*2 = n := by unfold t; omega
  have card : Fintype.card (Fin (N+1) ⊕ Fin t × Bool) = n := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    exact ht
  have ext := h.add (paired (I := Fin t))
  refine ⟨_,ext.equiv (Fintype.equivFinOfCardEq card),?_⟩
  rw [Fintype.card_fin]
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have tp : (N : ℝ) + 1 + t*2 = n := by exact_mod_cast ht
  have hi' : (n : ℝ) ≤ 2*N := by exact_mod_cast hi
  have bound : next c/(2*(N+1 : ℝ)) ≤ next c/n :=
    div_le_div_of_nonneg_left (by unfold next; linarith) np (by linarith)
  unfold gain
  linarith

theorem improve (hc : 0 ≤ c) (lc : c ≤ 128) (h : Uniform c) : Uniform (next c) := by
  obtain ⟨K,ih⟩ := h
  refine ⟨2*(K+805306375+2^60),fun n hn odd => ?_⟩
  let k := Nat.log 2 (n-1)
  let N := 2^k
  have lo : N ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have hi : n ≤ 2*N := by
    have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-1)
    change n-1 < 2^(k+1) at u
    rw [pow_succ] at u
    unfold N
    omega
  have hk : 60 ≤ k := by
    by_contra! h
    have le : N ≤ 2^59 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ev : N%2 = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    unfold N
    rw [hj,pow_succ]
    omega
  have large : K + 805306375 ≤ N :=
    (Nat.le_add_right _ (2^60)).trans
      (Nat.le_of_mul_le_mul_left (hn.trans hi) (by decide))
  have P := at_power (I := Fin 1048576) (N := N) (Fintype.card_fin _) ih hc lc k hk
    rfl large
  exact pad (N := N) P hc (by omega) hi odd ev

private def coeff (k : ℕ) : ℝ := 11/10 + (128-11/10)*(2/3)^k

private theorem iteration (k : ℕ) :
    0 ≤ coeff k ∧ coeff k ≤ 128 ∧ Uniform (coeff k) := by
  induction k with
  | zero =>
    rw [show coeff 0 = 128 by norm_num [coeff]]
    exact ⟨by norm_num,le_rfl,0,fun n _ _ => rate_lower n⟩
  | succ k ih =>
    rw [show coeff (k+1) = next (coeff k) by unfold coeff next; rw [pow_succ]; ring]
    obtain ⟨lo,hi,h⟩ := ih
    exact ⟨by unfold next; linarith,by unfold next; linarith,improve lo hi h⟩

theorem eventual_lower : Uniform (23/20) := by
  obtain ⟨K,h⟩ := (iteration 20).2.2
  refine ⟨K, fun n hn odd => ?_⟩
  obtain ⟨r,hr,hc⟩ := h n hn odd
  have u : coeff 20 ≤ 23/20 := by norm_num [coeff]
  exact ⟨r,hr,(sub_le_sub_left (div_le_div_of_nonneg_right u (Nat.cast_nonneg n)) _).trans hc⟩

end TruthMines.Results.CycleSeparation
