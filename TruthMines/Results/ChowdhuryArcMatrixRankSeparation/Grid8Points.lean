module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Obstruction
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

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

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

private def quadNonzero (a b c d : Fin 8) : Bool :=
  let f0 (x y : Fin 8) := (x.val % 3) * (y.val % 3)
  let f1 (x y : Fin 8) := (x.val % 3) * (y.val / 3) + (x.val / 3) * (y.val % 3)
  let f2 (x y : Fin 8) := (x.val / 3) * (y.val / 3)
  let s0 := (f0 a b + f0 a c + f0 a d + f0 b c + f0 b d + f0 c d) % 3
  let s1 := (f1 a b + f1 a c + f1 a d + f1 b c + f1 b d + f1 c d) % 3
  let s2 := (f2 a b + f2 a c + f2 a d + f2 b c + f2 b d + f2 c d) % 3
  s0 != 0 || s1 != 0 || s2 != 0

private theorem quadNonzero_all :
    (List.finRange 8).all (fun a =>
    (List.finRange 8).all (fun b => !(a < b) ||
    (List.finRange 8).all (fun c => !(b < c) ||
    (List.finRange 8).all (fun d => !(c < d) || quadNonzero a b c d)))) = true := by
  decide

private theorem pairs_of_card_four (C : Finset (Fin 8)) (hD : Cᶜ.card = 4)
    (f : Fin 8 → Fin 8 → K₃) :
    let e := Cᶜ.orderEmbOfFin hD
    pairs C f =
      f (e 0) (e 1) + f (e 0) (e 2) + f (e 0) (e 3) +
      f (e 1) (e 2) + f (e 1) (e 3) + f (e 2) (e 3) := by
  intro e
  have himg : Cᶜ = univ.image e := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact hx'
    · rintro ⟨i, rfl⟩
      exact orderEmbOfFin_mem Cᶜ hD i
  unfold pairs
  rw [himg, sum_image (fun _ _ _ _ h => e.injective h)]
  simp only [sum_image (fun _ _ _ _ h => e.injective h), e.lt_iff_lt]
  simp only [Fin.sum_univ_four]
  simp [add_assoc]

private theorem grid_support (C : Finset (Fin 8)) (hC : C.card = 4) :
    c₀ C ≠ 0 ∨ c₁ C ≠ 0 ∨ c₂ C ≠ 0 := by
  have hD : Cᶜ.card = 4 := by simp [card_compl, hC]
  let e := Cᶜ.orderEmbOfFin hD
  have hq : quadNonzero (e 0) (e 1) (e 2) (e 3) = true := by
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    have h23 : e 2 < e 3 := e.strictMono (by decide)
    have ha := List.all_eq_true.mp quadNonzero_all (e 0) (List.mem_finRange _)
    have hb := List.all_eq_true.mp ha (e 1) (List.mem_finRange _)
    simp only [h01, decide_true, Bool.not_true, Bool.false_or] at hb
    have hc := List.all_eq_true.mp hb (e 2) (List.mem_finRange _)
    simp only [h12, decide_true, Bool.not_true, Bool.false_or] at hc
    have hd := List.all_eq_true.mp hc (e 3) (List.mem_finRange _)
    simpa only [h23, decide_true, Bool.not_true, Bool.false_or] using hd
  have h0 : c₀ C =
      intercept (e 0) * intercept (e 1) + intercept (e 0) * intercept (e 2) +
      intercept (e 0) * intercept (e 3) + intercept (e 1) * intercept (e 2) +
      intercept (e 1) * intercept (e 3) + intercept (e 2) * intercept (e 3) :=
    pairs_of_card_four C hD (fun i j => intercept i * intercept j)
  have h1 : c₁ C =
      (intercept (e 0) * slope (e 1) + slope (e 0) * intercept (e 1)) +
      (intercept (e 0) * slope (e 2) + slope (e 0) * intercept (e 2)) +
      (intercept (e 0) * slope (e 3) + slope (e 0) * intercept (e 3)) +
      (intercept (e 1) * slope (e 2) + slope (e 1) * intercept (e 2)) +
      (intercept (e 1) * slope (e 3) + slope (e 1) * intercept (e 3)) +
      (intercept (e 2) * slope (e 3) + slope (e 2) * intercept (e 3)) :=
    pairs_of_card_four C hD (fun i j => intercept i * slope j + slope i * intercept j)
  have h2 : c₂ C =
      slope (e 0) * slope (e 1) + slope (e 0) * slope (e 2) +
      slope (e 0) * slope (e 3) + slope (e 1) * slope (e 2) +
      slope (e 1) * slope (e 3) + slope (e 2) * slope (e 3) :=
    pairs_of_card_four C hD (fun i j => slope i * slope j)
  have cast_ne {n : ℕ} (hn : n % 3 ≠ 0) : (n : K₃) ≠ 0 := by
    intro hz
    exact hn (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n 3).mp hz))
  simp only [quadNonzero, Bool.or_eq_true, bne_iff_ne, ne_eq] at hq
  rcases hq with (h | h) | h
  · left
    have hc0 : c₀ C = ↑((e 0).val % 3 * ((e 1).val % 3) + (e 0).val % 3 * ((e 2).val % 3) +
        (e 0).val % 3 * ((e 3).val % 3) + (e 1).val % 3 * ((e 2).val % 3) +
        (e 1).val % 3 * ((e 3).val % 3) + (e 2).val % 3 * ((e 3).val % 3)) := by
      rw [h0]; simp only [intercept, Nat.cast_add, Nat.cast_mul]
    rw [hc0]; exact cast_ne h
  · right; left
    have hc1 : c₁ C = ↑((e 0).val % 3 * ((e 1).val / 3) + (e 0).val / 3 * ((e 1).val % 3) +
        ((e 0).val % 3 * ((e 2).val / 3) + (e 0).val / 3 * ((e 2).val % 3)) +
        ((e 0).val % 3 * ((e 3).val / 3) + (e 0).val / 3 * ((e 3).val % 3)) +
        ((e 1).val % 3 * ((e 2).val / 3) + (e 1).val / 3 * ((e 2).val % 3)) +
        ((e 1).val % 3 * ((e 3).val / 3) + (e 1).val / 3 * ((e 3).val % 3)) +
        ((e 2).val % 3 * ((e 3).val / 3) + (e 2).val / 3 * ((e 3).val % 3))) := by
      rw [h1]; simp only [intercept, slope, Nat.cast_add, Nat.cast_mul]
    rw [hc1]; exact cast_ne h
  · right; right
    have hc2 : c₂ C = ↑((e 0).val / 3 * ((e 1).val / 3) + (e 0).val / 3 * ((e 2).val / 3) +
        (e 0).val / 3 * ((e 3).val / 3) + (e 1).val / 3 * ((e 2).val / 3) +
        (e 1).val / 3 * ((e 3).val / 3) + (e 2).val / 3 * ((e 3).val / 3)) := by
      rw [h2]; simp only [slope, Nat.cast_add, Nat.cast_mul]
    rw [hc2]; exact cast_ne h

private theorem grid_labels : Function.Injective (fun i : Fin 8 => (intercept i, slope i)) := by
  decide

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

private theorem e2_moments_char3 {F : Type*} [Field F] [CharP F 3] (t : Fin 8 → F)
    (S : Finset (Fin 8)) (hS : S.card = 3) :
    let w (C : Finset (Fin 8)) : F := ∑ a ∈ Cᶜ, ∑ b ∈ Cᶜ, if a < b then t a * t b else 0
    (∑ i ∈ Sᶜ, w (insert i S) = 0) ∧ (∑ i ∈ Sᶜ, t i * w (insert i S) = 0) := by
  intro w
  let U := Sᶜ
  have hU : U.card = 5 := by simp [U, card_compl, hS]
  have hcompl (i : Fin 8) : (insert i S)ᶜ = U.erase i := by
    ext x; simp [U]
  have h3 : ((3 : ℕ) : F) = 0 := CharP.cast_eq_zero F 3
  have h3' : (3 : F) = 0 := by simpa using h3
  have hw_erase (i : Fin 8) :
      w (insert i S) = ∑ a ∈ U, ∑ b ∈ U, if a ≠ i ∧ b ≠ i ∧ a < b then t a * t b else 0 := by
    simp only [w, hcompl]
    have hfilt : U.erase i = U.filter (· ≠ i) := by ext x; simp [and_comm]
    rw [hfilt, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases hai : a = i
    · subst hai; simp
    · simp only [ne_eq, hai, not_false_eq_true, ↓reduceIte, true_and]
      rw [sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hbi : b = i <;> simp [hbi]
  constructor
  · calc ∑ i ∈ U, w (insert i S)
        = ∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if a ≠ i ∧ b ≠ i ∧ a < b then t a * t b else 0 :=
          sum_congr rfl fun i _ => hw_erase i
      _ = ∑ a ∈ U, ∑ i ∈ U, ∑ b ∈ U, if a ≠ i ∧ b ≠ i ∧ a < b then t a * t b else 0 := sum_comm
      _ = ∑ a ∈ U, ∑ b ∈ U, ∑ i ∈ U, if a ≠ i ∧ b ≠ i ∧ a < b then t a * t b else 0 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a ∈ U, ∑ b ∈ U, 0 := by
          refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
          by_cases hab : a < b
          · have hfilt : U.filter (fun i => a ≠ i ∧ b ≠ i) = (U.erase a).erase b := by
              ext i
              simp only [mem_filter, mem_erase, ne_eq]
              exact ⟨fun ⟨hi, h1, h2⟩ => ⟨Ne.symm h2, Ne.symm h1, hi⟩,
                     fun ⟨h2, h1, hi⟩ => ⟨hi, Ne.symm h1, Ne.symm h2⟩⟩
            have hcard : ((U.erase a).erase b).card = 3 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne', hb⟩), card_erase_of_mem ha, hU]
            have hsum : (∑ i ∈ U, if a ≠ i ∧ b ≠ i ∧ a < b then t a * t b else 0) =
                ((U.filter (fun i => a ≠ i ∧ b ≠ i)).card : F) * (t a * t b) := by
              simp only [hab, and_true, ← sum_filter, sum_const, nsmul_eq_mul]
            rw [hsum, hfilt, hcard, h3, zero_mul]
          · simp [hab]
      _ = 0 := by simp
  · let T : F := ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, if x < y ∧ y < z then t x * t y * t z else 0
    have hsplit (i a b : Fin 8) :
        (if a ≠ i ∧ b ≠ i ∧ a < b then t i * (t a * t b) else 0) =
        (if i < a ∧ a < b then t i * t a * t b else 0) +
        (if a < i ∧ i < b then t a * t i * t b else 0) +
        (if a < b ∧ b < i then t a * t b * t i else 0) := by
      split_ifs <;> first | (exfalso; simp only [ne_eq, Fin.lt_def, Fin.ext_iff] at *; omega) | ring
    have hsum1 :
        (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if i < a ∧ a < b then t i * t a * t b else 0) = T := rfl
    have hsum2 :
        (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if a < i ∧ i < b then t a * t i * t b else 0) = T := by
      rw [sum_comm]
    have hsum3 :
        (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if a < b ∧ b < i then t a * t b * t i else 0) = T := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    calc ∑ i ∈ U, t i * w (insert i S)
        = ∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U,
            if a ≠ i ∧ b ≠ i ∧ a < b then t i * (t a * t b) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [hw_erase, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
      _ = (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if i < a ∧ a < b then t i * t a * t b else 0) +
          (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if a < i ∧ i < b then t a * t i * t b else 0) +
          (∑ i ∈ U, ∑ a ∈ U, ∑ b ∈ U, if a < b ∧ b < i then t a * t b * t i else 0) := by
          simp only [hsplit, sum_add_distrib]
      _ = T + T + T := by rw [hsum1, hsum2, hsum3]
      _ = (3 : F) * T := by ring
      _ = 0 := by rw [h3', zero_mul]

/-- In every finite field of characteristic three with more than nine elements, there are
eight distinct nodes and a vector with full support on four-sets that kills both moments. -/
theorem arc8_grid_kernel (F : Type*) [Field F] [Finite F] [CharP F 3]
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
  let w (C : Finset (Fin 8)) := ∑ i ∈ Cᶜ, ∑ j ∈ Cᶜ, if i < j then t i * t j else 0
  have hw_eq (C : Finset (Fin 8)) : w C = φ (c₀ C) + φ (c₁ C) * θ + φ (c₂ C) * θ^2 := by
    simp only [w, c₀, c₁, c₂, pairs, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [t, map_add, map_mul]; ring
    · simp
  refine ⟨t, w, ?_, ?_, ?_⟩
  · intro i j hij
    have h := triple_eq_zero hli (intercept i - intercept j) (slope i - slope j) 0 (by
      simp only [map_sub, map_zero, zero_mul, add_zero]
      change φ (intercept i) + φ (slope i) * θ = φ (intercept j) + φ (slope j) * θ at hij
      change φ (intercept i) - φ (intercept j) + (φ (slope i) - φ (slope j)) * θ = 0
      linear_combination hij)
    exact grid_labels (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1))
  · intro C hC hz
    rw [hw_eq] at hz
    have h := triple_eq_zero hli (c₀ C) (c₁ C) (c₂ C) hz
    rcases grid_support C hC with hne | hne | hne
    · exact hne h.1
    · exact hne h.2.1
    · exact hne h.2.2
  · intro j S hS
    obtain ⟨hm0, hm1⟩ := e2_moments_char3 t S (by omega)
    fin_cases j
    · simpa [w] using hm0
    · simpa [w] using hm1

open TruthMines.Core.LinearAlgebra.ArcMatrix Matrix in
/-- An eight-point arc with no coordinate unit over each characteristic-three field of
order at least 27. The entries of its lifted matrix are the original determinants. -/
theorem arc8_no_unit_of_large_field_char_3 (F : Type*) [Field F] [Finite F] [CharP F 3]
    (hq : 9 < Nat.card F) :
    ∃ v : Matrix (Fin 8) (Fin 5) F, IsArc v ∧
      ∀ C : Row 8 4, Pi.single C 1 ∉ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨t, w, ht, hw, hm⟩ := arc8_grid_kernel F hq
  refine ⟨rectVandermonde t 1 5, normalRationalCurve_isArc (by decide) ?_, ?_⟩
  · intro i j hij
    simpa using sub_ne_zero.mpr (ht.ne hij.symm)
  · intro C
    exact affine_unit_not_mem ht C w (hw C.val C.property) hm

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
