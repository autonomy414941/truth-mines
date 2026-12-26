module

public import TruthMines.Results.SevenTermProgressions.Binning
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unequal-width quadratic test

Use Lewis's four widths 60, 40, 44, 40 in units of 1/180. Two consecutive
third differences of the remainders add to zero. If the first one were
positive, extrapolating in both directions would force the labels at
positions 1 and 5 to be zero. The resulting parity at position 3 makes
its interval too short.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions.QuadraticTest

def Bounds (p n y : ℤ) : Prop :=
  0 ≤ y ∧ 3*y < p ∧ (n%4 ≠ 0 → 180*y < 44*p) ∧ (n%2 ≠ 0 → 9*y < 2*p)

def Valid (p x : ℤ) : Prop := Bounds p (4*x / p) (4*x % p)

variable {p x : ℤ} {y n f : Seq}

private theorem alternate (hp : 0 < p) (h : ∀ i < 7, Bounds p (n i) (y i))
    (he : ∀ i < 4, d3 y i + p*d3 n i = 0) (i : ℕ) (hi : i < 3) :
    d3 n i + d3 n (i+1) = 0 := by
  have ha (j : ℕ) (hj : j < 7) : 0 ≤ y j ∧ 3*y j < p :=
    ⟨(h j hj).1, (h j hj).2.1⟩
  have H := ha i (by omega)
  have I := ha (i+1) (by omega)
  have J := ha (i+3) (by omega)
  have K := ha (i+4) (by omega)
  have b : -p < d3 y i + d3 y (i+1) ∧ d3 y i + d3 y (i+1) < p := by
    norm_num [d3, Nat.add_assoc]
    omega
  have a := he i (by omega)
  have c := he (i+1) (by omega)
  rcases lt_trichotomy (d3 n i + d3 n (i+1)) 0 with l | e | g
  · have l' : d3 n i + d3 n (i+1) ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left l' hp.le]
  · exact e
  · have g' : 1 ≤ d3 n i + d3 n (i+1) := by omega
    linarith [mul_le_mul_of_nonneg_left g' hp.le]

private theorem exclude (h : ∀ i < 7, Bounds p (n i) (y i))
    (h₁ : d3 n 1 = 1) (h₂ : d3 n 2 = -1)
    (e₀ : d3 y 0 = p) (e₁ : d3 y 1 = -p) (e₂ : d3 y 2 = p) (e₃ : d3 y 3 = -p) :
    False := by
  have H0 := h 0 (by decide)
  have H1 := h 1 (by decide)
  have H2 := h 2 (by decide)
  have H3 := h 3 (by decide)
  have H4 := h 4 (by decide)
  have H5 := h 5 (by decide)
  have H6 := h 6 (by decide)
  norm_num [d3] at e₀ e₁ e₂ e₃ h₁ h₂
  have a : n 1 % 4 = 0 := by
    by_contra hn
    linarith only [e₀, e₁, e₂, H0.1, H2.1, H5.2.1, H1.2.2.1 hn]
  have b : n 5 % 4 = 0 := by
    by_contra hn
    linarith only [e₁, e₂, e₃, H6.1, H4.1, H1.2.1, H5.2.2.1 hn]
  have c : n 3 % 2 ≠ 0 := by omega
  linarith only [e₁, H2.1, H4.1, H1.2.1, H3.2.2.2 c]

private theorem dichotomy (hp : 0 < p) (h : ∀ i < 7, Bounds p (n i) (y i))
    (he : ∀ i < 4, d3 y i + p*d3 n i = 0) :
    -d3 y 0 ≥ p ∨ Quadratic y := by
  have h₀ := alternate hp h he 0 (by decide)
  have h₁ := alternate hp h he 1 (by decide)
  have h₂ := alternate hp h he 2 (by decide)
  norm_num at h₀ h₁ h₂
  have e₀ := he 0 (by decide)
  have e₁ := he 1 (by decide)
  have e₂ := he 2 (by decide)
  have e₃ := he 3 (by decide)
  have ub : d3 y 0 < 2*p := by
    norm_num [d3]
    linarith only [(h 0 (by decide)).1, (h 1 (by decide)).2.1, (h 2 (by decide)).1,
      (h 3 (by decide)).2.1, hp]
  have lo : -1 ≤ d3 n 0 := by
    by_contra hn
    have hh : d3 n 0 ≤ -2 := by omega
    linarith [mul_le_mul_of_nonneg_left hh hp.le]
  rcases lt_trichotomy (d3 n 0) 0 with l | eq | g
  · have a : d3 n 0 = -1 := by omega
    have b : d3 n 1 = 1 := by omega
    have c : d3 n 2 = -1 := by omega
    have d : d3 n 3 = 1 := by omega
    rw [a] at e₀
    rw [b] at e₁
    rw [c] at e₂
    rw [d] at e₃
    exact (exclude h b c (by linarith) (by linarith) (by linarith) (by linarith)).elim
  · right
    intro i hi
    have hz : d3 n i = 0 := by
      interval_cases i <;> omega
    simpa [hz] using he i hi
  · left
    have hh : 1 ≤ d3 n 0 := by omega
    linarith [mul_le_mul_of_nonneg_left hh hp.le]

def weight (p : ℤ) (i : ℕ) (x : ℤ) : ℤ :=
  match i with
  | 0 => 4*x % p
  | 1 => -3*(4*x % p)
  | 2 => 3*(4*x % p)
  | 3 => -(4*x % p)
  | _ => 0

theorem bound (hp : 0 < p) (h : Valid p x) (i : ℕ) (hi : i < 7) :
    -20*p ≤ weight p i x ∧ weight p i x ≤ 20*p := by
  have lo := h.1
  have up := h.2.1
  interval_cases i <;> norm_num [weight] <;> omega

theorem balance (p x : ℤ) : ∑ i ∈ range 7, weight p i x = 0 := by
  norm_num [sum_range_succ, weight]

theorem detect (hp : 0 < p) (hf : Quadratic f) (hv : ∀ i < 7, Valid p (f i)) :
    0 ≤ (∑ i ∈ range 7, weight p i (f i)) ∧
    (p ≤ 60000 * (∑ i ∈ range 7, weight p i (f i)) ∨ Quadratic (fun i => (4*f i) % p)) := by
  let y : Seq := fun i => 4*f i % p
  let n : Seq := fun i => 4*f i / p
  have he (i : ℕ) (hi : i < 4) : d3 y i + p*d3 n i = 0 := by
    have hh (j : ℕ) : y j + p*n j = 4*f j := Int.emod_add_mul_ediv _ _
    have h := hf i hi
    unfold d3 at h ⊢
    linear_combination -(hh i) + 3*hh (i+1) - 3*hh (i+2) + hh (i+3) + 4*h
  have eq : (∑ i ∈ range 7, weight p i (f i)) = -d3 y 0 := by
    norm_num [weight, d3, sum_range_succ, y]
    ring
  rw [eq]
  rcases dichotomy (n := n) (y := y) hp hv he with h | h
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by rw [h 0 (by decide)]; simp, Or.inr h⟩

def testQuadratic : RowTest Quadratic 4 where
  valid := Valid
  weight := weight
  bound := bound
  balance := fun _ _ => balance _ _
  detect := detect

end TruthMines.Results.SevenTermProgressions.QuadraticTest
