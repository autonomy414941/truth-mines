module

public import TruthMines.Results.SevenTermProgressions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Excluding both orientations of a quadratic carry

T and U are measured in units of 1/36 and 1/64 of a turn, with common
denominator p. Translating the fourth U interval is essential in the
case where the middle odd value falls short of the last strip.
-/

@[expose] public section

namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

def High (p u : ℤ) := (-4*p ≤ u ∧ u < 0) ∨ (12*p ≤ u ∧ u < 16*p)

def Cell (p t u : ℤ) :=
  (0 ≤ t ∧ t < p ∧ 0 ≤ u ∧ u < 9*p) ∨
  (p ≤ t ∧ t < 4*p ∧ 0 ≤ u ∧ u < 12*p) ∨
  (4*p ≤ t ∧ t < 8*p ∧ 0 ≤ u ∧ u < 16*p) ∨
  (8*p ≤ t ∧ t < 9*p ∧ 6*p ≤ u ∧ u < 22*p) ∨
  (9*p ≤ t ∧ t < 12*p ∧ High p u)

def Short (p x : ℤ) := x = 0 ∨ x = p ∨ x = -p

variable {p a b c d e f u v w x y z : ℤ}

theorem Cell.bounds (h : Cell p a u) : (0 ≤ a ∧ a < 12*p) ∧ -4*p ≤ u ∧ u < 22*p := by
  unfold Cell High at h
  omega

private theorem first_low (hu : 0 ≤ u ∧ u < 9*p) (hv : 6*p ≤ v ∧ v < 22*p)
    (hw : 0 ≤ w ∧ w < 9*p) (hx : High p x) (hy : 0 ≤ y ∧ y < 16*p) (hz : High p z)
    (l : Short (64*p) (-u+3*v-3*w+x)) (m : Short (64*p) (-v+3*w-3*x+y))
    (r : Short (64*p) (-w+3*x-3*y+z)) : False := by
  unfold High at hx hz
  unfold Short at l m r
  omega

private theorem middle_low (hu : 0 ≤ u ∧ u < 16*p) (hv : High p v)
    (hw : 0 ≤ w ∧ w < 9*p) (hx : 6*p ≤ x ∧ x < 22*p) (hy : 0 ≤ y ∧ y < 9*p)
    (hz : High p z) (l : Short (64*p) (-u+3*v-3*w+x))
    (m : Short (64*p) (-v+3*w-3*x+y)) (r : Short (64*p) (-w+3*x-3*y+z)) : False := by
  unfold High at hv hz
  unfold Short at l m r
  omega

private theorem both_high (hu : 0 ≤ u ∧ u < 16*p) (hv : High p v)
    (hw : 0 ≤ w ∧ w < 12*p) (hx : High p x) (hy : 0 ≤ y ∧ y < 12*p)
    (l : Short (64*p) (-u+3*v-3*w+x)) (m : Short (64*p) (-v+3*w-3*x+y)) :
    False := by
  unfold High at hv hx
  unfold Short at l m
  omega

private theorem positive (ha : Cell p a u) (hb : Cell p b v) (hc : Cell p c w)
    (hd : Cell p d x) (he : Cell p e y) (hf : Cell p f z)
    (A : -a+3*b-3*c+d = 36*p) (B : -b+3*c-3*d+e = -(36*p))
    (C : -c+3*d-3*e+f = 36*p)
    (l : Short (64*p) (-u+3*v-3*w+x)) (m : Short (64*p) (-v+3*w-3*x+y))
    (r : Short (64*p) (-w+3*x-3*y+z)) : False := by
  have ra := ha.bounds.1
  have rb := hb.bounds.1
  have rc := hc.bounds.1
  have rd := hd.bounds.1
  have re := he.bounds.1
  have rf := hf.bounds.1
  have a8 : a < 8*p := by linarith
  have c4 : c < 4*p := by linarith
  have e4 : e < 4*p := by linarith
  by_cases h : b < 9*p
  · have H : a < p ∧ 8*p ≤ b ∧ c < p ∧ 9*p ≤ d ∧ 9*p ≤ f := by
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    exact first_low (by unfold Cell at ha; unfold High at *; omega) (by unfold Cell at hb; unfold High at *; omega)
      (by unfold Cell at hc; unfold High at *; omega) (by unfold Cell at hd; unfold High at *; omega)
      (by unfold Cell at he; unfold High at *; omega) (by unfold Cell at hf; unfold High at *; omega) l m r
  by_cases k : d < 9*p
  · have H : c < p ∧ 8*p ≤ d ∧ e < p ∧ 9*p ≤ f := by
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact middle_low (by unfold Cell at ha; unfold High at *; omega) (by unfold Cell at hb; unfold High at *; omega)
      (by unfold Cell at hc; unfold High at *; omega) (by unfold Cell at hd; unfold High at *; omega)
      (by unfold Cell at he; unfold High at *; omega) (by unfold Cell at hf; unfold High at *; omega) l m r
  exact both_high (by unfold Cell at ha; unfold High at *; omega) (by unfold Cell at hb; unfold High at *; omega)
    (by unfold Cell at hc; unfold High at *; omega) (by unfold Cell at hd; unfold High at *; omega)
    (by unfold Cell at he; unfold High at *; omega) l m

def Quad (g : Seq) : Prop := ∀ i < 3, d3 g i = 0

def Circle (p : ℤ) (g : Seq) : Prop := ∀ i < 3, p ∣ d3 g i

theorem short_of_dvd (hp : 0 < p) (h : p ∣ a) (lo : -(2*p) < a) (hi : a < 2*p) :
    Short p a := by
  obtain ⟨k, rfl⟩ := h
  have l : -1 ≤ k := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hp.le]
  have r : k ≤ 1 := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hp.le]
  interval_cases k <;> simp [Short]

theorem zero_of_dvd (h : p ∣ a) (lo : -p < a) (hi : a < p) : a = 0 := by
  by_contra e
  have hd : p ∣ |a| := by
    rcases le_total 0 a with ha|ha
    · rwa [abs_of_nonneg ha]
    rw [abs_of_nonpos ha]
    exact Int.dvd_neg.mpr h
  have hh := Int.le_of_dvd (abs_pos.mpr e) hd
  exact (not_lt.mpr hh) (abs_lt.mpr ⟨lo,hi⟩)

variable {T U : Seq}

theorem first_lifts (hp : 0 < p) (h : ∀ i < 6, Cell p (T i) (U i))
    (ht : Circle (36*p) T) (hu : Circle (64*p) U) : Quad T := by
  have bound (i : ℕ) (hi : i < 6) := (h i hi).bounds
  have alt (i : ℕ) (hi : i < 2) : d3 T i + d3 T (i+1) = 0 := by
    have e := Int.dvd_add (ht i (by omega)) (ht (i+1) (by omega))
    have h₀ := bound i (by omega)
    have h₁ := bound (i+1) (by omega)
    have h₃ := bound (i+3) (by omega)
    have h₄ := bound (i+4) (by omega)
    apply zero_of_dvd e <;> norm_num [d3, Nat.add_assoc] <;> omega
  have L (i : ℕ) (hi : i < 3) : Short (64*p) (d3 U i) := by
    have h₀ := bound i (by omega)
    have h₁ := bound (i+1) (by omega)
    have h₂ := bound (i+2) (by omega)
    have h₃ := bound (i+3) (by omega)
    apply short_of_dvd (by omega) (hu i hi) <;> unfold d3 <;> omega
  have h₀ := bound 0 (by decide)
  have h₁ := bound 1 (by decide)
  have h₂ := bound 2 (by decide)
  have h₃ := bound 3 (by decide)
  have g : Short (36*p) (d3 T 0) := by
    apply short_of_dvd (by omega) (ht 0 (by decide)) <;> norm_num [d3] <;> omega
  have a₀ := alt 0 (by decide)
  have a₁ := alt 1 (by decide)
  have l := L 0 (by decide)
  have m := L 1 (by decide)
  have r := L 2 (by decide)
  norm_num [d3] at g a₀ a₁ l m r
  rcases g with g|g|g
  · intro i hi
    interval_cases i <;> norm_num [d3] <;> omega
  · exact (positive (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
      (h 4 (by decide)) (h 5 (by decide)) g (by omega) (by omega) l m r).elim
  · unfold Short at l m r
    exact (positive (h 5 (by decide)) (h 4 (by decide)) (h 3 (by decide)) (h 2 (by decide))
      (h 1 (by decide)) (h 0 (by decide)) (by omega) (by omega) (by omega)
      (by unfold Short; omega) (by unfold Short; omega) (by unfold Short; omega)).elim

/-- All six values lie in one window shorter than a quarter-turn. -/
theorem arc {l : ℤ} (h : ∀ i < 6, l ≤ T i ∧ 4*(T i-l) < p)
    (ht : Circle p T) : Quad T := by
  intro i hi
  have a := h i (by omega)
  have b := h (i+1) (by omega)
  have c := h (i+2) (by omega)
  have d := h (i+3) (by omega)
  apply zero_of_dvd (ht i hi) <;> unfold d3 <;> omega

/-- Subtract one full turn from the quadrupled second coordinate on
the upper component of the split strip. -/
def shift (p t u : ℤ) : ℤ := if 9*p ≤ t ∧ 12*p ≤ u then 1 else 0

theorem second_lifts (h : ∀ i < 6, Cell p (T i) (U i))
    (hu : Circle (64*p) U)
    (hs : ∀ i < 6, ∀ b : ℤ, T i < b*p ↔ T 0 < b*p) :
    Quad (fun i => 4*U i - 64*p*shift p (T i) (U i)) := by
  by_cases k : T 0 < 9*p
  · have H : Quad U := by
      by_cases m : T 0 < 8*p
      · apply arc (l := 0) _ hu
        intro i hi
        have hi' := (hs i hi 8).mpr m
        have e := h i hi
        unfold Cell at e
        omega
      · apply arc (l := 6*p) _ hu
        intro i hi
        have hi' := hs i hi 8
        have hi'' := hs i hi 9
        have e := h i hi
        unfold Cell at e
        omega
    have z (i : ℕ) (hi : i < 6) : shift p (T i) (U i) = 0 :=
      ite_eq_right (fun e => (not_lt.mpr e.1) ((hs i hi 9).mpr k))
    intro i hi
    simp only [d3, z i (by omega), z (i+1) (by omega), z (i+2) (by omega),
      z (i+3) (by omega)]
    have q := H i hi
    unfold d3 at q
    linarith only [q]
  · apply arc (p := 64*p) (l := -(16*p))
    · intro i hi
      have hi' := hs i hi 9
      have e := h i hi
      unfold Cell High at e
      unfold shift
      split <;> simp <;> omega
    · intro i hi
      obtain ⟨b,hb⟩ := hu i hi
      let g := fun j => shift p (T j) (U j)
      refine ⟨4*b - d3 g i, ?_⟩
      unfold d3 at hb ⊢
      dsimp only [g]
      linear_combination 4 * hb

end TruthMines.Results.SixTermProgressions
