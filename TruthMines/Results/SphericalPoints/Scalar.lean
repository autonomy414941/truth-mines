module

public import TruthMines.Results.SphericalPoints.Equation
public import TruthMines.Results.SphericalPoints.Frame

/-!
# Integral models of rational binary forms
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {R S : Type*} [CommRing R] [CommRing S]

lemma hom_map (σ : R →+* S) (n : ℕ) (f : R[X]) (u : R × R) :
    hom n (f.map σ) (σ u.1,σ u.2) = σ (hom n f u) := by
  simp [hom, coeff_map, map_sum]

lemma slice_map (σ : R →+* S) (n : ℕ) (f : R[X]) (u v : R × R) :
    slice n (f.map σ) (σ u.1,σ u.2) (σ v.1,σ v.2) = (slice n f u v).map σ := by
  simp only [slice, line, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, coeff_map]

lemma hom_C (a : R) (n : ℕ) (f : R[X]) (u : R × R) :
    hom n (C a * f) u = a * hom n f u := by
  simp only [hom, coeff_C_mul, mul_sum, mul_assoc]

lemma slice_C (a : R) (n : ℕ) (f : R[X]) (u v : R × R) :
    slice n (C a * f) u v = C a * slice n f u v := by
  simp only [slice, coeff_C_mul, map_mul, mul_sum, mul_assoc]

theorem clear_form (d : ℕ) (f : ℚ[X]) (h : ∀ i, Clears d (f.coeff i)) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
  choose z hz using h
  refine ⟨∑ i ∈ range (f.natDegree+1), C (z i)*X^i, ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom, ← hz, map_mul, mul_assoc,
    ← mul_sum, ← as_sum_range_C_mul_X_pow]

lemma slice_model {d : ℕ} {f : ℚ[X]} {G : ℤ[X]}
    (h : G.map (Int.castRingHom ℚ) = C (d : ℚ) * f)
    (n : ℕ) (u v : ℤ × ℤ) :
    (slice n G u v).map (Int.castRingHom ℚ) =
      C (d : ℚ) * slice n f (liftVec ℚ u) (liftVec ℚ v) := by
  rw [← slice_map, h, slice_C]
  rfl

lemma hom_model {d : ℕ} {f : ℚ[X]} {G : ℤ[X]}
    (h : G.map (Int.castRingHom ℚ) = C (d : ℚ) * f)
    (n : ℕ) (u : ℤ × ℤ) :
    (hom n G u : ℤ) = (d : ℚ) * hom n f (liftVec ℚ u) := by
  change Int.castRingHom ℚ (hom n G u) = _
  rw [← hom_map, h, hom_C]
  rfl

end SphericalPoints
