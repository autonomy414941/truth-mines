module

public import TruthMines.Results.IntegerCapacity.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TruthMines.Results.FractionLattices.Rounding

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.IntegerCapacity

open TruthMines.Results.FractionLattices

variable {k a x y n p q : ℕ}

private theorem distance (hk : 2 ≤ k) (hy : y ≤ k*a)
    (h : Step k x y ∨ x = 0 ∧ y = k*a) :
    ∃ z : ℤ, (a : ℤ) ≤ (a : ℤ) * (y - (x : ℤ)) - (↑(k*a+1 : ℕ) : ℤ) * z ∧
      (a : ℤ) * (y - (x : ℤ)) - (↑(k*a+1 : ℕ) : ℤ) * z ≤ (↑(k*a+1 : ℕ) : ℤ) - a ∨
      (a : ℤ) * (y - (x : ℤ)) - (↑(k*a+1 : ℕ) : ℤ) * z = -(a : ℤ) := by
  rcases h with (h | ⟨u, r, hr, hr', he⟩) | ⟨rfl, rfl⟩
  · refine ⟨0, Or.inl ⟨?_, ?_⟩⟩
    · simp [h]
    · have hka : 2*a ≤ k*a := Nat.mul_le_mul_right _ hk
      simp only [h, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one, mul_zero, sub_zero]
      omega
  · have hu : u < a := by
      by_contra! h'
      have := Nat.mul_le_mul_left k h'
      omega
    refine ⟨u, Or.inl ⟨?_, ?_⟩⟩ <;> rw [he] <;> push_cast
    · have h1 : (2 : ℤ)*a ≤ (r : ℤ)*a := by exact_mod_cast Nat.mul_le_mul_right a hr
      have h2 : (u : ℤ) < a := by exact_mod_cast hu
      linarith
    · have h1 : ((r : ℤ)+1)*a ≤ (k : ℤ)*a := by exact_mod_cast Nat.mul_le_mul_right a hr'
      linarith [Int.natCast_nonneg u]
  · refine ⟨a, Or.inr ?_⟩
    push_cast
    ring

def point (hp : 0 < p) (a n x : ℕ) (hn : 0 < n) : Fin p :=
  ⟨p * (a*x % n) / n, (Nat.div_lt_iff_lt_mul hn).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn) hp)⟩

private theorem floor_bounds (hp : 0 < p) (a x : ℕ) (hn : 0 < n) :
    ∃ r : ℤ,
      (n : ℤ) * ((point hp a n x hn).val + p*r) ≤ (p : ℤ) * a * x ∧
      (p : ℤ) * a * x < (n : ℤ) * ((point hp a n x hn).val + p*r + 1) := by
  refine ⟨↑(a*x/n), ?_⟩
  have he : (n : ℤ) * ↑(a*x/n) + ↑(a*x%n) = (a : ℤ) * x := by
    exact_mod_cast Nat.div_add_mod (a*x) n
  have hl : (n : ℤ) * (point hp a n x hn).val ≤ (p : ℤ) * ↑(a*x%n) := by
    exact_mod_cast Nat.mul_div_le (p * (a*x%n)) n
  have hu : (p : ℤ) * ↑(a*x%n) < (n : ℤ) * ((point hp a n x hn).val + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (p * (a*x%n)) hn
  constructor <;> linarith only [hl, hu, congrArg (fun z => (p : ℤ) * z) he]

private theorem far (hp : 0 < p) (hn : 0 < n)
    (h : n*q ≤ p*a) (z : ℤ)
    (hl : (a : ℤ) ≤ (a : ℤ) * (y - (x : ℤ)) - n*z)
    (hu : (a : ℤ) * (y - (x : ℤ)) - n*z ≤ n - (a : ℤ)) :
    ¬ Near q (point hp a n y hn) (point hp a n x hn) := by
  obtain ⟨s, hx, hx'⟩ := floor_bounds hp a x hn
  obtain ⟨t, hy, hy'⟩ := floor_bounds hp a y hn
  have h' : (n : ℤ) * q ≤ (p : ℤ) * a := by exact_mod_cast h
  have hp' : (0 : ℤ) ≤ p := Int.natCast_nonneg _
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let D := ((point hp a n y hn).val : ℤ) - (point hp a n x hn).val + p * (t - s - z)
  have hlo : (q : ℤ) ≤ D := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp he) hn'.le
    unfold D at hh
    linarith only [hh, h', hx, hy', mul_le_mul_of_nonneg_left hl hp']
  have hhi : D ≤ (p : ℤ) - q := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp he) hn'.le
    unfold D at hh
    linarith only [hh, h', hx', hy, mul_le_mul_of_nonneg_left hu hp']
  rintro ⟨j, hj⟩
  obtain ⟨hjl, hju⟩ := abs_lt.mp hj
  unfold D at hlo hhi
  by_cases hh : t - s - z + j ≤ 0
  · linarith only [hlo, hju, mul_nonpos_of_nonneg_of_nonpos hp' hh]
  · have h1 : (1 : ℤ) ≤ t - s - z + j := by omega
    linarith only [hhi, hjl, mul_le_mul_of_nonneg_left h1 hp']

def letter (hp : 0 < p) (k a x : ℕ) : Fin p := point hp a (k*a+1) x (by omega)

theorem letter_far (hk : 2 ≤ k) (hp : 0 < p)
    (h : (k*a+1)*q ≤ p*a) (hy : y ≤ k*a)
    (he : Step k x y ∨ x = 0 ∧ y = k*a) :
    ¬ Near q (letter hp k a y) (letter hp k a x) := by
  obtain ⟨z, (⟨hl, hu⟩ | heq)⟩ := distance hk hy he
  · exact far (x := x) (y := y) hp (by omega) h z hl hu
  · intro hn
    apply far (x := y) (y := x) hp (by omega) h (-z) _ _ hn.symm
    · linarith only [heq]
    · have hh : (2 : ℤ)*a ≤ ↑(k*a+1 : ℕ) := by
        exact_mod_cast (Nat.mul_le_mul_right a hk).trans (Nat.le_succ _)
      linarith only [heq, hh]

end TruthMines.Results.IntegerCapacity
