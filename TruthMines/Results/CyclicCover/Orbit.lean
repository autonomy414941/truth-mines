module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Splitting a finite extension into its Frobenius coordinates.
The inverse transform uses the trace-dual basis. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
noncomputable section

variable {F K C : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field C] [Algebra F C] {L : ℕ}

def shift (F : Type) [Field F] [Fintype F] [Algebra F K] (t : ℕ) : K →ₐ[F] K :=
  FiniteField.frobeniusAlgHom F K ^ t

omit [Fintype K] in
theorem shift_apply (t : ℕ) (z : K) :
    shift F t z = z ^ (Fintype.card F ^ t) := by
  simp [shift, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

omit [Fintype K] in
theorem shift_add (a t : ℕ) (z : K) :
    shift F (t+a) z = shift F t (shift F a z) := by
  rw [shift, pow_add, AlgHom.mul_apply]
  rfl

theorem shift_mod (hL : finrank F K = L) (t : ℕ) :
    shift F (K := K) (t % L) = shift F t := by
  simpa only [shift, FiniteField.orderOf_frobeniusAlgHom, hL] using
    pow_mod_orderOf (FiniteField.frobeniusAlgHom F K) t

def orbit (b : Basis (Fin L) F K) (φ : K →ₐ[F] C) (v : Fin L → C) (t : ℕ) : C :=
  ∑ j, φ (shift F t (b j)) * v j

theorem orbit_mod (hL : finrank F K = L) (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    (v : Fin L → C) (t : ℕ) : orbit b φ v (t % L) = orbit b φ v t := by
  simp only [orbit, shift_mod hL]

theorem orbit_inverse (hL : finrank F K = L) (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    (v : Fin L → C) (i : Fin L) :
    (∑ t : Fin L, φ (shift F t.val (b.traceDual i)) * orbit b φ v t.val) = v i := by
  have hh (j : Fin L) :
      (∑ t : Fin L, φ (shift F t.val (b.traceDual i)) * φ (shift F t.val (b j))) =
        if j = i then 1 else 0 := by
    have ht := congrArg φ (FiniteField.algebraMap_trace_eq_sum_pow F K (b.traceDual i * b j))
    rw [b.trace_traceDual_mul, hL, Nat.card_eq_fintype_card, ← Fin.sum_univ_eq_sum_range] at ht
    simpa [shift_apply, mul_pow, map_sum, apply_ite] using ht.symm
  simp only [orbit, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, hh]

theorem orbit_bijective (hL : finrank F K = L) (b : Basis (Fin L) F K) (φ : K →ₐ[F] C)
    : Function.Bijective (fun v t => orbit b φ v (t : Fin L).val) := by
  let f : (Fin L → C) →ₗ[C] (Fin L → C) := {
    toFun := fun v t => orbit b φ v t.val
    map_add' := by
      intro u v
      ext t
      simp [orbit,mul_add,sum_add_distrib]
    map_smul' := by
      intro c u
      ext t
      simp [orbit,mul_left_comm,mul_sum]
  }
  have hi : Function.Injective f := by
    intro u v huv
    funext i
    rw [← orbit_inverse hL b φ u i, ← orbit_inverse hL b φ v i]
    exact sum_congr rfl fun t _ => congrArg (_ * ·) (congrFun huv t)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

end
end TruthMines.Results.CyclicCover
