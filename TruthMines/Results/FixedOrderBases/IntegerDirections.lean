module

public import TruthMines.Results.FixedOrderBases.Circuit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Integral realizations of the circuit -/

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I R : Type} [Fintype I] [Fintype T] {h : ℕ}

def columns (v : T → R → ℤ) (f : R ↪ T) : Matrix R R ℤ :=
  Matrix.of fun i j => v (f j) i

theorem clear_vector [Fintype R] (x : R → ℚ) :
    ∃ (d : ℚˣ) (z : R → ℤ), (fun i => (z i : ℚ)) = d • x := by
  let D := ∏ i, (x i).den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (x i).den_ne_zero
  have h (i : R) : (x i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
  choose k hk using h
  refine ⟨Units.mk0 (D : ℚ) (by exact_mod_cast hd), fun i => (x i).num * k i, ?_⟩
  ext i
  change (((x i).num * (k i : ℤ) : ℤ) : ℚ) = (D : ℚ) * x i
  rw [Int.cast_mul, Int.cast_natCast, hk i, Nat.cast_mul, ← Rat.mul_den_eq_num]
  ring

lemma det_of_q_independent [Fintype R] [DecidableEq R] (M : Matrix R R ℤ)
    (hi : LinearIndependent ℚ (fun j i => (M i j : ℚ))) : M.det ≠ 0 := by
  let f := Int.castRingHom ℚ
  have hh : IsUnit (f.mapMatrix M).det :=
    (isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hi)
  rw [← RingHom.map_det] at hh
  exact fun he => hh.ne_zero (by rw [he, map_zero])

/-- Every h columns invert, although every required incidence kills
the corresponding linear form. -/
theorem circuit_directions (e : I ↪ Fin h) (r : I) {P : I → Finset T}
    (hp : Critical h P)
    (hstrong : 2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i) :
    ∃ z : T → Fin h → ℤ, (∀ l i, l ∈ P i → form e r i (z l) = 0) ∧
      ∀ f : Fin h ↪ T, (columns z f).det ≠ 0 := by
  obtain ⟨v, hv, hi⟩ := representatives _ (circuit_room e r hp hstrong)
  choose d z hz using fun l => clear_vector (v l)
  refine ⟨z, ?_, ?_⟩
  · intro l i hl
    have hu : (fun a => (z l a : ℚ)) ∈ allowed e r P l := by
      rw [hz]
      exact (allowed e r P l).smul_mem (d l : ℚ) (hv l)
    have ht := hu i hl
    unfold form at ht ⊢
    by_cases hi : i = r <;> simp only [hi, ↓reduceIte] at ht ⊢ <;> exact_mod_cast ht
  · intro f
    apply det_of_q_independent
    have he : (fun j i => ((columns z f) i j : ℚ)) = (d ∘ f) • (v ∘ f) :=
      funext fun j => hz (f j)
    rw [he]
    exact (hi f).units_smul (d ∘ f)

end TruthMines.Results.FixedOrderBases
