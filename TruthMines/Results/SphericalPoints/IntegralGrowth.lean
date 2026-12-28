module

public import TruthMines.Results.SphericalPoints.Pack

/-!
# Integral families of polynomial growth
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {ι : Type*}

def castFunctions (ι : Type*) : (ι → ℤ) →+* (ι → ℝ) where
  toFun f t := f t
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' f g := by ext; simp
  map_mul' f g := by ext; simp

def Budget.ints (w : Budget ι) := w.growth.comap (castFunctions ι)

lemma Budget.ints_mem (w : Budget ι) (f : ι → ℤ) :
    f ∈ w.ints ↔ ∃ k : ℕ, ∀ t, |(f t : ℝ)| ≤ w t ^ k := Iff.rfl

lemma Budget.const_int (w : Budget ι) (z : ℤ) : (fun _ => z) ∈ w.ints :=
  w.bounded |(z : ℝ)| (fun _ => le_rfl)

lemma pack_degree {R : Type*} [CommRing R] (T : Subring (ι → R)) (n : ℕ)
    (f : ι → R[X]) (hf : ∀ i, (fun t => (f t).coeff i) ∈ T) :
    (pack T n f hf).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact (natDegree_X_pow_le i).trans (Nat.le_of_lt_succ (mem_range.mp hi))

lemma Budget.coeffs (w : Budget ι) (p : w.ints[X]) :
    ∃ k : ℕ, ∀ t i, |((p.map (specialize w.ints t)).coeff i : ℝ)| ≤ w t ^ k := by
  let f (i : Fin (p.natDegree + 1)) (t : ι) := ((p.map (specialize w.ints t)).coeff i : ℝ)
  obtain ⟨k,hk⟩ := w.uniform f (fun i => specialize_coeff w.ints p i)
  refine ⟨k,fun t i => ?_⟩
  rcases le_or_gt i p.natDegree with hi|hi
  · exact hk ⟨i,Nat.lt_succ_of_le hi⟩ t
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt hi),
      Int.cast_zero, abs_zero]
    exact pow_nonneg (w.pos t).le _

end SphericalPoints
