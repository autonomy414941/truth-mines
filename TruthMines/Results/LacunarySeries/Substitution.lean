module

public import TruthMines.Results.LacunarySeries.Isolation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Squarefree coefficients after substitution

The new variables are indexed by normalized exponents. Each has a constant
direction vector across the family of derivatives. The coefficient of a
squarefree monomial depends only on the directions corresponding to its
variables, so the truncation window can be different at each step.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open MvPolynomial
open scoped Classical

variable {κ R L : Type} [CommRing R] [Field L]

/-- Substitute a family of polynomials in the exponent labels. -/
def substLabels (φ : R →+* L) (Y : κ → MvPolynomial ℝ L) :
    MvPolynomial κ R →+* MvPolynomial ℝ L := eval₂Hom (C.comp φ) Y

@[simp] theorem substLabels_C (φ : R →+* L) (Y : κ → MvPolynomial ℝ L) (a : R) :
    substLabels φ Y (C a) = C (φ a) := eval₂Hom_C _ _ _

@[simp] theorem substLabels_X (φ : R →+* L) (Y : κ → MvPolynomial ℝ L) (i : κ) :
    substLabels φ Y (X i) = Y i := eval₂Hom_X' _ _ _

/-- Which directions of an affine substitution will be read. -/
structure Directions (y : κ → L) (v : ℝ → κ → L) (B : Multiset ℝ)
    (Y : κ → MvPolynomial ℝ L) : Prop where
  constant : ∀ i, constantCoeff (Y i) = y i
  direction : ∀ r ∈ B, ∀ i, pderiv r (Y i) = C (v r i)

variable {y : κ → L} {v : ℝ → κ → L} {B : Multiset ℝ} {Y Z : κ → MvPolynomial ℝ L}

theorem Directions.subset {D : Multiset ℝ} (h : Directions y v B Y) (hle : D ⊆ B) :
    Directions y v D Y :=
  ⟨h.constant, fun r hr => h.direction r (hle hr)⟩

theorem Directions.zero (h : Directions y v B Y) (φ : R →+* L) (p : MvPolynomial κ R) :
    (substLabels φ Y p).coeff 0 = eval₂Hom φ y p := by
  have he : constantCoeff.comp (substLabels φ Y) = eval₂Hom φ y := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp [h.constant]
  exact DFunLike.congr_fun he p

variable [Fintype κ]

theorem Directions.chain (h : Directions y v B Y) {r : ℝ} (hr : r ∈ B)
    (φ : R →+* L) (p : MvPolynomial κ R) :
    pderiv r (substLabels φ Y p) = ∑ i, C (v r i) * substLabels φ Y (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX (j : κ) : pderiv j (R := R) (X i) = if j = i then 1 else 0 := by
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, pderiv_X_of_ne (Ne.symm hj)]
    simp only [map_mul, substLabels_X, pderiv_mul, hp, h.direction r hr, hX, map_add,
      apply_ite (substLabels φ Y), map_one, map_zero, mul_add, Finset.sum_add_distrib,
      ← mul_assoc, ← Finset.sum_mul]
    simp [mul_comm]

theorem Directions.peel_count {r : ℝ} (h : Directions y v (r ::ₘ B) Y)
    (φ : R →+* L) (p : MvPolynomial κ R) :
    (substLabels φ Y p).coeff (r ::ₘ B).toFinsupp * (B.count r + 1 : L) =
      ∑ i, v r i * (substLabels φ Y (pderiv i p)).coeff B.toFinsupp := by
  have he : (r ::ₘ B).toFinsupp = B.toFinsupp + Finsupp.single r 1 := by
    rw [← Multiset.toFinsupp_singleton, ← Multiset.toFinsupp_add, add_comm, Multiset.singleton_add]
  have hw := coeff_pderiv (i := r) (substLabels φ Y p) B.toFinsupp
  rw [h.chain (Multiset.mem_cons_self _ _) φ, coeff_sum] at hw
  simp only [Multiset.toFinsupp_apply, coeff_C_mul] at hw
  rw [he, hw]

theorem Directions.peel {r : ℝ} (h : Directions y v (r ::ₘ B) Y) (hr : r ∉ B)
    (φ : R →+* L) (p : MvPolynomial κ R) :
    (substLabels φ Y p).coeff (r ::ₘ B).toFinsupp =
      ∑ i, v r i * (substLabels φ Y (pderiv i p)).coeff B.toFinsupp := by
  simpa only [Multiset.count_eq_zero.mpr hr, Nat.cast_zero, zero_add, mul_one]
    using h.peel_count φ p

theorem Directions.congr_any [CharZero L] (hY : Directions y v B Y) (hZ : Directions y v B Z)
    (φ : R →+* L) (p : MvPolynomial κ R) :
    (substLabels φ Y p).coeff B.toFinsupp = (substLabels φ Z p).coeff B.toFinsupp := by
  induction B using Multiset.induction_on generalizing p with
  | empty => rw [Multiset.toFinsupp_zero, hY.zero, hZ.zero]
  | cons r B ih =>
    apply mul_right_cancel₀ (show (B.count r + 1 : L) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (B.count r))
    rw [hY.peel_count, hZ.peel_count]
    have hsub : B ⊆ r ::ₘ B := fun a ha => Multiset.mem_cons_of_mem ha
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (v r i * ·) (ih (hY.subset hsub) (hZ.subset hsub) (pderiv i p))

theorem Directions.congr (hb : B.Nodup) (hY : Directions y v B Y) (hZ : Directions y v B Z)
    (φ : R →+* L) (p : MvPolynomial κ R) :
    (substLabels φ Y p).coeff B.toFinsupp = (substLabels φ Z p).coeff B.toFinsupp := by
  induction B using Multiset.induction_on generalizing p with
  | empty => rw [Multiset.toFinsupp_zero, hY.zero, hZ.zero]
  | cons r B ih =>
    obtain ⟨hr, hB⟩ := Multiset.nodup_cons.mp hb
    rw [hY.peel hr, hZ.peel hr]
    have hsub : B ⊆ r ::ₘ B := fun a ha => Multiset.mem_cons_of_mem ha
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (v r i * ·) (ih hB (hY.subset hsub) (hZ.subset hsub) (pderiv i p))

/-- The window and the substitution may both depend on the monomial tested. -/
def Vanishes (φ : R →+* L) (y : κ → L) (v : ℝ → κ → L)
    (p : MvPolynomial κ R) (B : Multiset ℝ) : Prop :=
  ∃ Y, Directions y v B Y ∧ (substLabels φ Y p).coeff B.toFinsupp = 0

end TruthMines.LacunarySeries
