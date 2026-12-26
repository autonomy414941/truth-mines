-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Artin/ArtinGamma.lean. Conductor summability for arbitrary displacements.
module

public import TruthMines.Results.TwistPatterns.Characters
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

@[expose] public section
noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
open TruthMines.Results.HybridDensity

lemma primChar_inj :
    Function.Injective (fun i : Twist => (⟨i.q, i.χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)) := by
  rintro ⟨q, hq, χ, hχ⟩ ⟨q', hq', χ', hχ'⟩ h
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [heq_iff_eq] at h2
  subst h2
  rfl

lemma card_dirichlet_le (q : ℕ) [NeZero q] [Fintype (DirichletCharacter ℂ q)] :
    Fintype.card (DirichletCharacter ℂ q) ≤ q := by
  have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  exact Nat.totient_le q

def qpw (a : ℝ) (x : Σ q : ℕ, DirichletCharacter ℂ q) : ℝ := (x.1 : ℝ) ^ (-a)

lemma qpw_nonneg (a : ℝ) (x : Σ q : ℕ, DirichletCharacter ℂ q) : 0 ≤ qpw a x :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma qpw_fiber {a : ℝ} (ha : 2 < a) (q : ℕ) :
    Summable fun y : DirichletCharacter ℂ q => qpw a ⟨q, y⟩ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : (fun y : DirichletCharacter ℂ 0 => qpw a ⟨0, y⟩) = fun _ => 0 := funext fun y => by
      simp only [qpw, Nat.cast_zero]
      exact Real.zero_rpow (by linarith)
    rw [this]
    exact summable_zero
  · have : NeZero q := ⟨hq.ne'⟩
    exact Summable.of_finite

lemma qpw_tsum_le {a : ℝ} (ha : 2 < a) (q : ℕ) :
    ∑' y : DirichletCharacter ℂ q, qpw a ⟨q, y⟩ ≤ (q : ℝ) ^ (1 - a) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 : (0 : ℝ) ^ (-a) = 0 := Real.zero_rpow (by linarith)
    have h1 : (0 : ℝ) ^ (1 - a) = 0 := Real.zero_rpow (by linarith)
    simp only [qpw, Nat.cast_zero, h0, tsum_zero, h1, le_refl]
  · have : NeZero q := ⟨hq.ne'⟩
    have := Fintype.ofFinite (DirichletCharacter ℂ q)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [qpw]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
      exact_mod_cast card_dirichlet_le q
    calc (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (q : ℝ) ^ (-a) ≤ q * (q : ℝ) ^ (-a) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hq0.le _)
      _ = (q : ℝ) ^ (1 - a) := by
          rw [sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]

lemma qpw_summable {a : ℝ} (ha : 2 < a) : Summable (qpw a) := by
  rw [summable_sigma_of_nonneg (qpw_nonneg a)]
  exact ⟨qpw_fiber ha, Summable.of_nonneg_of_le (fun q => tsum_nonneg fun _ => qpw_nonneg a _)
    (qpw_tsum_le ha) (Real.summable_nat_rpow.mpr (by linarith : 1 - a < -1))⟩

theorem summable_primChar {a : ℝ} (ha : 2 < a) :
    Summable (fun i : Twist => (i.q : ℝ) ^ (-a)) := by
  have h : Summable (qpw a ∘ fun i : Twist => (⟨i.q, i.χ⟩ : Σ q : ℕ, DirichletCharacter ℂ q)) :=
    Summable.comp_injective (f := qpw a) (qpw_summable ha) primChar_inj
  exact h

lemma q_one (i : Twist) : (1 : ℝ) ≤ i.q := charsP.q_ge i

lemma q_pos (i : Twist) : (0 : ℝ) < i.q := lt_of_lt_of_le zero_lt_one (q_one i)

/-- A summable majorant for the widths of the prescribed displacements,
including the extra logarithm of the conductor from the regular kernel. -/
def wt (i : Twist) : ℝ := (1 + Real.log i.q) / (i.q : ℝ) ^ 4

lemma wt_nonneg (i : Twist) : 0 ≤ wt i :=
  div_nonneg (add_nonneg zero_le_one (Real.log_nonneg (q_one i))) (by positivity)

lemma wt_summable : Summable wt := by
  refine Summable.of_nonneg_of_le wt_nonneg (fun i => ?_)
    (summable_primChar (a := 3) (by norm_num))
  have hq := q_pos i
  have hn : (i.q : ℝ) ^ (-(3 : ℝ)) = ((i.q : ℝ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hq.le]
    norm_cast
  rw [wt, hn, div_le_iff₀ (by positivity)]
  have he : ((i.q : ℝ) ^ 3)⁻¹ * (i.q : ℝ) ^ 4 = i.q := by field_simp
  rw [he]
  linarith [Real.log_le_sub_one_of_pos hq]

def W : ℝ := ∑' i, wt i

lemma W_nonneg : 0 ≤ W := tsum_nonneg wt_nonneg

end TruthMines.Results.TwistPatterns.Reflection
