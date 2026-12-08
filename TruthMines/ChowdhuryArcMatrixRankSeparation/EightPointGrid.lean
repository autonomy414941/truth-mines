module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Obstruction
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Eight-point grids over extensions of the field with three elements

Use eight points of the affine grid `a + d θ`, for `a,d ∈ 𝔽₃`. The coefficient
of the four complementary indices in the kernel vector is the second elementary
symmetric function of their nodes. Its three coefficients in the power basis
are computed inside the prime field.
-/

@[expose] public section

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

open Finset

private abbrev K₃ := ZMod 3

private def intercept (i : Fin 8) : K₃ := (i.val % 3 : ℕ)
private def slope (i : Fin 8) : K₃ := (i.val / 3 : ℕ)

private def pairs (C : Finset (Fin 8)) (f : Fin 8 → Fin 8 → K₃) : K₃ :=
  ∑ i ∈ Cᶜ, ∑ j ∈ Cᶜ, if i < j then f i j else 0

private def c₀ (C : Finset (Fin 8)) : K₃ := pairs C (fun i j => intercept i * intercept j)
private def c₁ (C : Finset (Fin 8)) : K₃ :=
  pairs C (fun i j => intercept i * slope j + slope i * intercept j)
private def c₂ (C : Finset (Fin 8)) : K₃ := pairs C (fun i j => slope i * slope j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem grid_support : ∀ C : Finset (Fin 8), C.card = 4 →
    c₀ C ≠ 0 ∨ c₁ C ≠ 0 ∨ c₂ C ≠ 0 := by decide +kernel

private def coeffSum (S : Finset (Fin 8)) (f : Fin 8 → K₃) : K₃ := ∑ i ∈ Sᶜ, f i

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem grid_moments : ∀ S : Finset (Fin 8), S.card = 3 →
    coeffSum S (fun i => c₀ (insert i S)) = 0 ∧
    coeffSum S (fun i => c₁ (insert i S)) = 0 ∧
    coeffSum S (fun i => c₂ (insert i S)) = 0 ∧
    coeffSum S (fun i => intercept i * c₀ (insert i S)) = 0 ∧
    coeffSum S (fun i => intercept i * c₁ (insert i S) + slope i * c₀ (insert i S)) = 0 ∧
    coeffSum S (fun i => intercept i * c₂ (insert i S) + slope i * c₁ (insert i S)) = 0 ∧
    coeffSum S (fun i => slope i * c₂ (insert i S)) = 0 := by decide +kernel

private theorem grid_labels : Function.Injective (fun i : Fin 8 => (intercept i, slope i)) := by
  decide +kernel

open scoped Matrix in
private theorem triple_eq_zero {F : Type*} [Field F] [Algebra K₃ F] {θ : F}
    (hli : LinearIndependent K₃ (fun i : Fin 3 => θ ^ i.val)) (u v w : K₃)
    (h : algebraMap K₃ F u + algebraMap K₃ F v * θ + algebraMap K₃ F w * θ^2 = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let c : Fin 3 → K₃ := ![u, v, w]
  have hh : ∑ i : Fin 3, c i • θ ^ i.val = 0 := by
    simpa [c, Fin.sum_univ_succ, Algebra.smul_def, add_assoc] using h
  have hz := Fintype.linearIndependent_iff.mp hli c hh
  exact ⟨hz 0, hz 1, hz 2⟩

private theorem eval_sum {F : Type*} [Field F] (φ : K₃ →+* F) (θ : F)
    (S : Finset (Fin 8)) (a b c d : Fin 8 → K₃)
    (ha : coeffSum S a = 0) (hb : coeffSum S b = 0)
    (hc : coeffSum S c = 0) (hd : coeffSum S d = 0) :
    ∑ i ∈ Sᶜ, (φ (a i) + φ (b i) * θ + φ (c i) * θ^2 + φ (d i) * θ^3) = 0 := by
  simp only [coeffSum] at ha hb hc hd
  simp only [sum_add_distrib, ← Finset.sum_mul, ← map_sum, ha, hb, hc, hd,
    map_zero, zero_mul, add_zero]

/-- In every finite field of characteristic three with more than nine elements, there are
eight distinct nodes and a vector with full support on four-sets that kills both moments. -/
theorem eight_point_grid_kernel (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 9 < Nat.card F) :
    ∃ (t : Fin 8 → F) (w : Finset (Fin 8) → F), Function.Injective t ∧
      (∀ C : Finset (Fin 8), C.card = 4 → w C ≠ 0) ∧
      ∀ (j : Fin 2) (S : Finset (Fin 8)), S.card + 1 = 4 →
        ∑ i ∈ Sᶜ, t i ^ j.val * w (insert i S) = 0 := by
  classical
  let := ZMod.algebra F 3
  let B := Field.powerBasisOfFiniteOfSeparable K₃ F
  have hd : 3 ≤ B.dim := by
    by_contra! hl
    have hsmall : Module.finrank K₃ F ≤ 2 := by rw [B.finrank]; omega
    have hcard : Nat.card F = 3 ^ Module.finrank K₃ F := by
      rw [Module.natCard_eq_pow_finrank (K := K₃), Nat.card_eq_fintype_card, ZMod.card]
    have hle := Nat.pow_le_pow_right (n := 3) (by decide) hsmall
    omega
  let θ := B.gen
  have hli : LinearIndependent K₃ (fun i : Fin 3 => θ ^ i.val) := by
    simpa [Function.comp_def, B.basis_eq_pow, θ] using
      B.basis.linearIndependent.comp (Fin.castLEEmb hd) (Fin.castLEEmb hd).injective
  let φ := algebraMap K₃ F
  let t (i : Fin 8) := φ (intercept i) + φ (slope i) * θ
  let w (C : Finset (Fin 8)) := φ (c₀ C) + φ (c₁ C) * θ + φ (c₂ C) * θ^2
  refine ⟨t, w, ?_, ?_, ?_⟩
  · intro i j hij
    have h := triple_eq_zero hli (intercept i - intercept j) (slope i - slope j) 0 (by
      simp only [map_sub, map_zero, zero_mul, add_zero]
      change φ (intercept i) + φ (slope i) * θ = φ (intercept j) + φ (slope j) * θ at hij
      change φ (intercept i) - φ (intercept j) + (φ (slope i) - φ (slope j)) * θ = 0
      linear_combination hij)
    exact grid_labels (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1))
  · intro C hC hz
    have h := triple_eq_zero hli (c₀ C) (c₁ C) (c₂ C) hz
    rcases grid_support C hC with hne | hne | hne
    · exact hne h.1
    · exact hne h.2.1
    · exact hne h.2.2
  · intro j S hS
    obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := grid_moments S (by omega)
    fin_cases j
    · simpa [w] using eval_sum φ θ S _ _ _ (fun _ => 0) ha hb hc (by simp [coeffSum])
    · have h := eval_sum φ θ S _ _ _ _ hd he hf hg
      simp only [pow_one]
      refine Eq.trans (sum_congr rfl (fun i _ => ?_)) h
      simp only [t, w, map_add, map_mul]
      ring

open TruthMines.ArcMatrix Matrix in
/-- An eight-point arc with no coordinate unit over each characteristic-three field of
order at least 27. The entries of its lifted matrix are the original determinants. -/
theorem eight_point_no_unit_of_large_char_three (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 9 < Nat.card F) :
    ∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      ∀ C : Row 8 4, Pi.single C 1 ∉ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨t, w, ht, hw, hm⟩ := eight_point_grid_kernel F hq
  refine ⟨rectVandermonde t 1 5, normalRationalCurve_isArc (by decide) ?_, ?_⟩
  · intro i j hij
    simpa using sub_ne_zero.mpr (ht.ne hij.symm)
  · intro C
    exact affine_unit_not_mem ht C w (hw C.val C.property) hm

end TruthMines.ChowdhuryArcMatrixRankSeparation
