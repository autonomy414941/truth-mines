module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Ring

/-! # Divided-power polynomials and a constant differential system

A sequence `p` of vectors with support in [0,N] represents the polynomial
∑ pᵢ Xⁱ / i!.  The jet at zero of exp(XA)p is obtained by iterating d/dX + A.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def Bounded (N : ℕ) (p : ℕ → V) : Prop := ∀ n, N < n → p n = 0

def shift : End ℚ (ℕ → V) where
  toFun p n := p (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (A : End ℚ V) : End ℚ (ℕ → V) where
  toFun p n := A (p n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def D (A : End ℚ V) : End ℚ (ℕ → V) := shift + act A

variable (A : End ℚ V) (p : ℕ → V)

lemma D_apply (n : ℕ) : D A p n = p (n+1) + A (p n) := rfl

lemma pow_shift (k n : ℕ) : (shift ^ k) p n = p (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', End.mul_apply]
    change (shift ^ k) p (n+1) = _
    rw [ih, show n+1+k=n+k.succ by omega]

lemma pow_act (k n : ℕ) : (act A ^ k) p n = (A ^ k) (p n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ' A, End.mul_apply, End.mul_apply, ← ih]
    rfl

lemma D_pow (k n : ℕ) : (D A ^ k) p n =
    ∑ m ∈ range (k+1), (k.choose m : ℚ) • (A ^ (k-m)) (p (n+m)) := by
  have hc : Commute (shift (V := V)) (act A) := rfl
  rw [D, hc.add_pow, LinearMap.sum_apply, sum_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply, Pi.smul_apply, End.mul_apply,
    pow_shift, pow_act, Nat.cast_smul_eq_nsmul]

lemma Bounded.pow {N : ℕ} {p : ℕ → V} (hp : Bounded N p) (A : End ℚ V) (k : ℕ) :
    Bounded N ((D A ^ k) p) := by
  intro n hn
  rw [D_pow]
  exact sum_eq_zero fun m _ => by rw [hp (n+m) (by omega), map_zero, smul_zero]

lemma Bounded.jet {N : ℕ} {p : ℕ → V} (hp : Bounded N p) (A : End ℚ V) (k : ℕ) :
    (D A ^ k) p 0 =
      ∑ m : Fin (N+1), (k.choose m.val : ℚ) • (A ^ (k-m.val)) (p m.val) := by
  rw [D_pow]
  simp only [zero_add]
  let f (m : ℕ) := (k.choose m : ℚ) • (A ^ (k-m)) (p m)
  change ∑ m ∈ range (k+1), f m = ∑ m : Fin (N+1), f m
  rw [Fin.sum_univ_eq_sum_range]
  rcases le_total k N with h | h
  · exact sum_subset (range_mono (Nat.succ_le_succ h)) fun m _ hm => by
      simp only [mem_range, not_lt] at hm
      simp [f, Nat.choose_eq_zero_of_lt (by omega : k < m)]
  · symm
    exact sum_subset (range_mono (Nat.succ_le_succ h)) fun m _ hm => by
      simp only [mem_range, not_lt] at hm
      simp [f, hp m (by omega)]

def value (N : ℕ) (a : ℚ) : (ℕ → V) →ₗ[ℚ] V where
  toFun q := ∑ m ∈ range (N+1), (a^m / m ! : ℚ) • q m
  map_add' _ _ := by simp [smul_add, sum_add_distrib]
  map_smul' r q := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma value_apply (N : ℕ) (a : ℚ) (q : ℕ → V) :
    value N a q = ∑ m ∈ range (N+1), (a^m / m ! : ℚ) • q m := rfl

@[simp] lemma value_zero (N : ℕ) (q : ℕ → V) : value N 0 q = q 0 := by
  rw [value_apply, sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro n _ hn
    simp [zero_pow hn]

lemma value_D_pow (N : ℕ) (a : ℚ) (k : ℕ) :
    value N a ((D A ^ k) p) =
      ∑ m ∈ range (k+1),
        (k.choose m : ℚ) • (A ^ (k-m)) (value N a ((shift ^ m) p)) := by
  simp only [value_apply, D_pow, pow_shift, map_sum, map_smul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma D_pow_map (T : V →ₗ[ℚ] W) (B : End ℚ W)
    (h : ∀ v, T (A v) = B (T v)) (k n : ℕ) :
    T ((D A ^ k) p n) = (D B ^ k) (T ∘ p) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ' (D B), End.mul_apply, End.mul_apply, D_apply, D_apply,
      map_add, h, ih, ih]

lemma value_map (N : ℕ) (a : ℚ) (T : V →ₗ[ℚ] W) :
    T (value N a p) = value N a (T ∘ p) := by
  simp [value_apply]

end TruthMines.ExponentialSubspace
