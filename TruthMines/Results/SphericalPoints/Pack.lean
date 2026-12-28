module

public import TruthMines.Results.SphericalPoints.Scalar

/-!
# Polynomial families over a ring of functions

Specialization at a parameter is a ring homomorphism, so operations
such as change of basis and taking a resultant may be performed in
the subring before specializing.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {ι R : Type*} [CommRing R] (T : Subring (ι → R))

def specialize (t : ι) : T →+* R := (atPoint t).comp T.subtype

def pack (n : ℕ) (f : ι → R[X]) (hf : ∀ i, (fun t => (f t).coeff i) ∈ T) : T[X] :=
  ∑ i ∈ range (n+1), C (⟨_,hf i⟩ : T)*X^i

lemma pack_map (n : ℕ) (f : ι → R[X]) (hf : ∀ i, (fun t => (f t).coeff i) ∈ T)
    (hd : ∀ t, (f t).natDegree ≤ n) (t : ι) :
    (pack T n f hf).map (specialize T t) = f t := by
  rw [pack, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  exact ((f t).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd t))).symm

lemma specialize_coeff (p : T[X]) (k : ℕ) :
    (fun t => (p.map (specialize T t)).coeff k) ∈ T := by
  simp only [coeff_map]
  exact (p.coeff k).property

lemma pack_slice (n : ℕ) (f : ι → R[X]) (hf : ∀ i, (fun t => (f t).coeff i) ∈ T)
    (hd : ∀ t, (f t).natDegree ≤ n) (u v : T × T) (k : ℕ) :
    (fun t => (slice n (f t) (u.1.val t,u.2.val t) (v.1.val t,v.2.val t)).coeff k) ∈ T := by
  have h := specialize_coeff T (slice n (pack T n f hf) u v) k
  simp only [← slice_map, pack_map T n f hf hd] at h
  exact h

end SphericalPoints
