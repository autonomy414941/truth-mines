module

public import TruthMines.EvenSums.Fourier

/-!
# Factoring two marked slots out of the signed Fourier product
-/

@[expose] public section

noncomputable section

namespace TruthMines.EvenSums

open Finset Function Real
open scoped Classical

open scoped ComplexConjugate

variable {A : Type} [Fintype A] {a s : ℕ} {i j : Slots s}

def rest (i j : Slots s) := (univ.erase i).erase j

theorem split_prod {R : Type} [CommMonoid R] (h : i ≠ j) (p : Slots s → R) :
    ∏ k, p k = p i * p j * ∏ k ∈ rest i j, p k := by
  rw [mul_assoc, rest, mul_prod_erase _ p (mem_erase.mpr ⟨h.symm, mem_univ j⟩),
    mul_prod_erase _ p (mem_univ i)]

theorem rest_card (h : i ≠ j) : (rest i j).card = 2*s-2 := by
  rw [rest, card_erase_of_mem (mem_erase.mpr ⟨h.symm, mem_univ j⟩),
    card_erase_of_mem (mem_univ i), card_univ, card_slots]
  omega

def remaining (i j : Slots s) (z : ℂ) := ∏ k ∈ rest i j, phase k.1 z

theorem remaining_norm (h : i ≠ j) (z : ℂ) :
    ‖remaining i j z‖ = ‖z‖^(2*s-2) := by
  simp only [remaining, norm_prod, norm_phase, prod_const, rest_card h]

theorem factor_pair (h : i ≠ j) (z : A → ℂ) (w : A → ℝ) :
    ∑ u : Tuple s A, ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k, phase k.1 (z (u k))) =
    (∑ x, (w x : ℂ) * phase i.1 (z x)) * (∑ x, (w x : ℂ) * phase j.1 (z x)) *
      remaining i j (∑ x, z x) := by
  let p (k : Slots s) (x : A) :=
    if k = i ∨ k = j then (w x : ℂ) * phase k.1 (z x) else phase k.1 (z x)
  have he (k : Slots s) (hk : k ∈ rest i j) (x : A) : p k x = phase k.1 (z x) := by
    simp only [rest, mem_erase] at hk
    simp [p, hk.1, hk.2.1]
  have hv (u : Tuple s A) : ((w (u i) * w (u j) : ℝ) : ℂ) * (∏ k, phase k.1 (z (u k))) =
      ∏ k, p k (u k) := by
    rw [split_prod h, split_prod h (fun k ↦ p k (u k)),
      prod_congr (s₁ := rest i j) rfl (fun k hk ↦ he k hk (u k))]
    simp only [p, Complex.ofReal_mul, true_or, or_true, ite_true]
    ring
  simp_rw [hv]
  rw [← Fintype.prod_sum p, split_prod h]
  have hr : ∏ k ∈ rest i j, ∑ x, p k x = remaining i j (∑ x, z x) := by
    apply prod_congr rfl
    intro k hk
    simp_rw [he k hk]
    unfold phase
    split <;> simp
  rw [hr]
  simp [p]

theorem two_slots (h : i ≠ j) (f : A → Word a) (t : Points s a) (w : A → ℝ) :
    ∑ u, ((w (u i) * w (u j) : ℝ) : ℂ) * term f t u =
    (∑ x, (w x : ℂ) * factor f t i x) * (∑ x, (w x : ℂ) * factor f t j x) *
      remaining i j (amp f t) :=
  factor_pair h (fun x ↦ char (f x) t) w

def marked (f : A → Word a) (w : A → ℝ) (t : Points s a) :=
  ∑ x, (w x : ℂ) * char (f x) t

theorem marked_phase (f : A → Word a) (w : A → ℝ) (t : Points s a) (i : Slots s) :
    ∑ x, (w x : ℂ) * factor f t i x = phase i.1 (marked f w t) := by
  unfold factor phase marked
  split <;> simp

theorem pair_formula (h : i ≠ j) (f : A → Word a) (w : A → ℝ) :
    volume s a * ∑ u ∈ hits s f, w (u i) * w (u j) =
    ∑ t : Points s a, (phase i.1 (marked f w t) * phase j.1 (marked f w t) *
      remaining i j (amp f t)).re := by
  rw [weighted f (fun u ↦ w (u i) * w (u j))]
  simp_rw [two_slots h, marked_phase]

end TruthMines.EvenSums
