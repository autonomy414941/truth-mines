-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/CharsP.lean. Use the primitive characters of HybridDensity.
module

public import TruthMines.Results.TwistPatterns.Reflection.Boundary
public import TruthMines.Results.TwistPatterns.Statement
public import Mathlib.NumberTheory.MulChar.Lemmas

@[expose] public section
noncomputable section

open Complex DirichletCharacter
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

open TruthMines.Results.HybridDensity

def charsP : Chars Twist where
  bar := dual
  bar_bar i := by
    obtain ⟨q, hq, χ, hχ⟩ := i
    simp only [dual]
    congr 1
    exact inv_inv χ
  val i n := i.χ n
  val_norm i n := i.χ.norm_le_one _
  val_bar i n := by
    have : NeZero i.q := ⟨i.pos.ne'⟩
    change i.χ⁻¹ n = conj (i.χ n)
    rw [← MulChar.star_apply', RCLike.star_def]
  q i := i.q
  q_ge i := by exact_mod_cast i.pos

lemma val_inv (i : Twist) (n : ℕ) : i.χ⁻¹ n = conj (i.χ n) := by
  have : NeZero i.q := ⟨i.pos.ne'⟩
  rw [← MulChar.star_apply', RCLike.star_def]

instance neZeroQQ (i j : Twist) : NeZero (i.q * j.q) := ⟨Nat.mul_ne_zero i.pos.ne' j.pos.ne'⟩

def psiC (i j : Twist) : DirichletCharacter ℂ (i.q * j.q) :=
  changeLevel (dvd_mul_right i.q j.q) i.χ * changeLevel (dvd_mul_left j.q i.q) j.χ⁻¹

lemma char_zero_of_not_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (h : ¬ n.Coprime q) :
    χ n = 0 :=
  MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

lemma psiC_apply (i j : Twist) (n : ℕ) : psiC i j n = i.χ n * conj (j.χ n) := by
  have : NeZero i.q := ⟨i.pos.ne'⟩
  have : NeZero j.q := ⟨j.pos.ne'⟩
  rw [psiC, MulChar.mul_apply]
  by_cases h : n.Coprime (i.q * j.q)
  · have e1 := changeLevel_eq_cast_of_dvd' i.χ (dvd_mul_right i.q j.q)
      (Nat.isCoprime_iff_coprime.2 h)
    have e2 := changeLevel_eq_cast_of_dvd' j.χ⁻¹ (dvd_mul_left j.q i.q)
      (Nat.isCoprime_iff_coprime.2 h)
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2, val_inv]
  · rw [char_zero_of_not_coprime _ h, zero_mul]
    rw [Nat.coprime_mul_iff_right, not_and_or] at h
    rcases h with h | h
    · rw [char_zero_of_not_coprime _ h, zero_mul]
    · rw [char_zero_of_not_coprime _ h, _root_.map_zero, mul_zero]

lemma psiC_ne_one {i j : Twist} (h : i ≠ j) : psiC i j ≠ 1 := by
  intro h1
  apply h
  rw [psiC] at h1
  have e : changeLevel (dvd_mul_right i.q j.q) i.χ = changeLevel (dvd_mul_left j.q i.q) j.χ := by
    have := eq_inv_of_mul_eq_one_left h1
    rwa [map_inv, inv_inv] at this
  have hc : i.q = j.q := by
    have h2 := congrArg conductor e
    rwa [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).1 i.primitive,
      (isPrimitive_def _).1 j.primitive] at h2
  obtain ⟨q, hq, χ, hχ⟩ := i
  obtain ⟨q', hq', ν, hν⟩ := j
  simp only at hc
  subst hc
  have : NeZero (q * q) := ⟨Nat.mul_ne_zero hq.ne' hq.ne'⟩
  have := changeLevel_injective (dvd_mul_right q q) e
  subst this
  rfl

lemma psiC_eq_one (i j : Twist) : psiC i j = 1 ↔ i = j := by
  refine ⟨fun h => Classical.byContradiction fun hn => psiC_ne_one hn h, ?_⟩
  rintro rfl
  unfold psiC
  rw [map_inv, mul_inv_cancel]

lemma psiC_norm (i j : Twist) (n : ℕ) : ‖psiC i j n‖ ≤ 1 :=
  (psiC i j).norm_le_one _

end TruthMines.Results.TwistPatterns.Reflection
