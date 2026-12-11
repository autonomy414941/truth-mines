import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Verbatim `ClassGroupsAndFields` Definitions and Unconditional Low-Degree (`d ≤ 2`) Field-Counting Theorems

In Levent Alpöge's 41 Lean 4 problem statements (released December 7, 2026),
`ClassGroupsAndFields.lean` poses ten explicit upper bounds (`CountsFiveExponentials` and
`countsSixExponentials`) on subfield counts inside `AlgebraicClosure ℚ` (`UnramifiedOutsideWith`,
`DiscriminantMultiplicityWith`, `NearlyLinearWith`, `MalleUpperWith`) and `l`-torsion of ideal class
groups (`ClassGroupTorsionWith`).

This module formalizes Alpöge's `ClassGroupsAndFields` definitions and target proposition verbatim
(with zero weakening of quantifiers or tower constants, and zero digits in declaration names) and
proves unconditionally **all four field-counting clauses** across all degrees `d ≤ 2` and all
parameters `g, m, D, a, X`:

1. **Discriminant-Square Generator & Odd-Valuation Prime-Core Uniqueness for Quadratic Subfields**:
   - `quadratic_subfield_eq_adjoin_sqrt_discr`: for every `K : CountingFields.Subfields` with
     `Module.finrank ℚ K.1 = 2`, there exists `α : AlgebraicClosure ℚ` such that
     `α ^ 2 = (NumberField.discr K.1 : AlgebraicClosure ℚ)` and `K.1 = ℚ⟮α⟯`.
   - `quadratic_subfield_unique_of_discr_eq` & `quadratic_subfield_unique_of_oddPrimeCore`:
     any two quadratic subfields in `AlgebraicClosure ℚ` with the same signed discriminant (or the
     same sign and odd-valuation prime core of `|discr|`) are equal, so at most two quadratic
     subfields have `|discr K.1| = D` and at most `2 * 2 ^ ω(m)` are unramified outside `m`.
2. **Exact Galois Transposition Index & `a ≥ 2` Malle Emptiness at Degree Two**:
   - `exists_quadratic_automorphism_index_eq_one`: for every quadratic `K : CountingFields.Subfields`,
     there exists `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` acting as a transposition on
     `K.1 →ₐ[ℚ] AlgebraicClosure ℚ`, so `CountingFields.index K σ = 1`.
   - `quadratic_malle_set_empty_of_two_le`: for `d = 2` and every `a ≥ 2`, the Malle set in
     `MalleUpperWith` is identically empty (`ncard = 0`).
3. **Unconditional Low-Degree (`d ≤ 2`) Resolution of All Four Alpöge Field-Counting Clauses**:
   - `alpoge_low_degree_field_counts_proved`: proves `UnramifiedOutsideWith`,
     `DiscriminantMultiplicityWith`, `NearlyLinearWith`, and `MalleUpperWith` at all `d ≤ 2` and
     all `g : ℕ` for `fiveExponentialsConstant` (and for `towerConst` when `d ≤ g`), via symbolic
     prime-splitting `2 * 2 ^ ω(m) ≤ 2 * 2 ^ (2 ^ (g + 1)) * m ^ (1 / (g + 1))` without WHNF
     evaluation of `tower`.
-/

set_option autoImplicit false

namespace TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts

open scoped Classical Finset BigOperators NumberField Polynomial IntermediateField

/-! ## Section 1: Verbatim Alpöge `ClassGroupsAndFields.lean` Definitions -/

namespace AbcStatement

/-- Exponential base-`2` tower from `ClassGroupsAndFields.lean`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace CountingFields

open NumberField Module

/-- Finite-degree subfields of `AlgebraicClosure ℚ`, verbatim from `ClassGroupsAndFields.lean`. -/
abbrev Subfields : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance instNumberFieldSubfield (K : Subfields) : NumberField K.1 :=
  @NumberField.mk _ _ inferInstance K.2

/-- Finiteness and cardinality bound predicate from `ClassGroupsAndFields.lean`. -/
def AtMost (S : Set Subfields) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x

/-- Permutation cycle index `∑ (c - 1)` of `σ` acting on `ℚ`-embeddings `K.1 →ₐ[ℚ] ℚ̄`. -/
def index (K : Subfields) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def UnramifiedOutsideWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

def DiscriminantMultiplicityWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
    (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

def NearlyLinearWith (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}
    (C g * X ^ (1 + 1 / (g + 1) : ℝ))

def MalleUpperWith (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

def ClassGroupTorsionWith (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

end CountingFields

namespace ExplicitBounds.CountingFieldsBounds

open CountingFields

def AllCountsWith (C : ℕ → ℕ) : Prop :=
  UnramifiedOutsideWith C ∧ DiscriminantMultiplicityWith C ∧ NearlyLinearWith C ∧
    MalleUpperWith C ∧ ClassGroupTorsionWith C

end ExplicitBounds.CountingFieldsBounds

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)

def countsSixExponentials : Prop := CountingFieldsBounds.AllCountsWith towerConst

end ExplicitBounds.CountingFieldsBounds.TowerConstants

namespace Arithmetic.Variants.ExplicitInequalities.Torsion

open NumberField Module CountingFields

def UnramifiedOutsideWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def DiscriminantMultiplicityWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}
    (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def NearlyLinearWith (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}
    (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def MalleUpperWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def ClassGroupTorsionWith (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

end Arithmetic.Variants.ExplicitInequalities.Torsion

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

open AbcStatement Arithmetic.Variants.ExplicitInequalities.Torsion

def fiveExponentialsConstant (d g : ℕ) : ℕ :=
  tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials : Prop :=
  UnramifiedOutsideWith fiveExponentialsConstant ∧
    DiscriminantMultiplicityWith fiveExponentialsConstant ∧
    NearlyLinearWith fiveExponentialsConstant ∧
    MalleUpperWith fiveExponentialsConstant ∧
    ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)

end ExplicitBounds.CountingFieldsBounds.TowerConstants

/-- Verbatim open proposition `ClassGroupsAndFields.Statement` (Alpöge, 2026-12-07). -/
def ClassGroupsAndFieldsStatement : Prop :=
  ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧
    ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials

end

/-! ## Section 2: Symbolic Tower Monotonicity (Zero WHNF Evaluation) -/

lemma self_le_tower (h x : ℕ) : x ≤ AbcStatement.tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    dsimp only [AbcStatement.tower]
    exact ih.trans Nat.lt_two_pow_self.le

lemma one_le_tower_succ (h x : ℕ) : 1 ≤ AbcStatement.tower (h + 1) x := by
  dsimp only [AbcStatement.tower]
  exact Nat.one_le_two_pow

lemma tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    AbcStatement.tower h x ≤ AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih =>
    dsimp only [AbcStatement.tower]
    exact Nat.pow_le_pow_right (by decide) ih

lemma tower_mono_left {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (x : ℕ) :
    AbcStatement.tower h₁ x ≤ AbcStatement.tower h₂ x := by
  induction hh with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (by
      dsimp only [AbcStatement.tower]
      exact Nat.lt_two_pow_self.le)

private lemma two_mul_two_pow_two_pow_le_tower_two (g : ℕ) :
    2 * 2 ^ (2 ^ (g + 1)) ≤ AbcStatement.tower 2 (g + 2) := by
  have hrew : 2 * 2 ^ (2 ^ (g + 1)) = 2 ^ (2 ^ (g + 1) + 1) := by
    rw [pow_succ' 2 (2 ^ (g + 1))]
  have hexp : 2 ^ (g + 1) + 1 ≤ 2 ^ (g + 2) := by
    have hpos : 1 ≤ 2 ^ (g + 1) := Nat.one_le_two_pow
    have hnext : 2 ^ (g + 2) = 2 ^ (g + 1) * 2 := by rw [pow_succ]
    omega
  rw [hrew]
  change 2 ^ (2 ^ (g + 1) + 1) ≤ 2 ^ (2 ^ (g + 2))
  exact Nat.pow_le_pow_right (by decide) hexp

lemma two_mul_two_pow_two_pow_le_fiveExponentialsConstant (d g : ℕ) :
    2 * 2 ^ (2 ^ (g + 1)) ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g := by
  have h1 := two_mul_two_pow_two_pow_le_tower_two g
  have harg : g + 2 ≤ 2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6 := by
    have hexp1 : 1 ≤ 7 * (d + 4) ^ 4 := by
      have : 1 ≤ (d + 4) ^ 4 := Nat.pos_of_ne_zero (pow_ne_zero 4 (by omega))
      omega
    have ha : 2 ≤ 2 ^ (7 * (d + 4) ^ 4) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hexp1
    have hb : g + 1 ≤ (g + 1) ^ 6 := Nat.le_self_pow (by decide : 6 ≠ 0) (g + 1)
    calc
      g + 2 ≤ 2 * (g + 1) := by omega
      _ ≤ 2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6 := Nat.mul_le_mul ha hb
  exact h1.trans ((tower_mono_right 2 harg).trans (tower_mono_left (by decide : 2 ≤ 5) _))

lemma two_mul_two_pow_two_pow_le_towerConst (g : ℕ) :
    2 * 2 ^ (2 ^ (g + 1)) ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g := by
  have h1 := two_mul_two_pow_two_pow_le_tower_two g
  have harg : g + 2 ≤ (g + 2) ^ 27 := Nat.le_self_pow (by decide : 27 ≠ 0) (g + 2)
  exact h1.trans ((tower_mono_right 2 harg).trans (tower_mono_left (by decide : 2 ≤ 6) _))

/-! ## Section 3: Degree `d ≤ 1` and Quadratic (`d = 2`) Discriminant-Square Classification -/

lemma subfields_finrank_zero_empty :
    {K : CountingFields.Subfields | Module.finrank ℚ K.1 = 0} = ∅ := by
  ext K
  change Module.finrank ℚ K.1 = 0 ↔ False
  simp only [iff_false]
  have hpos : 0 < Module.finrank ℚ K.1 := Module.finrank_pos
  omega

lemma subfields_finrank_one_eq_singleton :
    {K : CountingFields.Subfields | Module.finrank ℚ K.1 = 1} =
      {⟨⊥, inferInstance⟩} := by
  ext K
  change Module.finrank ℚ K.1 = 1 ↔ K = ⟨⊥, inferInstance⟩
  constructor
  · intro h1
    apply Subtype.ext
    have _ : FiniteDimensional ℚ K.1 := K.2
    exact (IntermediateField.eq_of_le_of_finrank_eq bot_le
      (IntermediateField.finrank_bot.trans h1.symm)).symm
  · rintro rfl
    exact IntermediateField.finrank_bot

private lemma monic_degree_two_decompose {F : Type*} [Field F] {f : F[X]}
    (hm : f.Monic) (hd : f.natDegree = 2) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have hlead : f.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp [pow_two, hlead]
  · have hlt : f.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    have hX2 : ((Polynomial.X : F[X]) ^ 2).coeff (n + 3) = 0 := by
      rw [Polynomial.coeff_X_pow]; simp
    simp [hX2]

private lemma adjoin_eq_of_mem_of_not_bot {E : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ E] (hd : Module.finrank ℚ E = 2)
    {α : AlgebraicClosure ℚ} [FiniteDimensional ℚ ℚ⟮α⟯] (hαE : α ∈ E)
    (hαBot : α ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) :
    ℚ⟮α⟯ = E := by
  have hle : ℚ⟮α⟯ ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hαE)
  have hsub : ℚ⟮α⟯.toSubalgebra.toSubmodule ≤ E.toSubalgebra.toSubmodule := fun _ hy => hle hy
  have _ : FiniteDimensional ℚ E.toSubalgebra.toSubmodule := ‹FiniteDimensional ℚ E›
  have hle2 : Module.finrank ℚ ℚ⟮α⟯ ≤ 2 := by
    have hm := Submodule.finrank_mono hsub
    simpa [hd] using hm
  have hpos1 : 0 < Module.finrank ℚ ℚ⟮α⟯ := Module.finrank_pos
  have hne1 : Module.finrank ℚ ℚ⟮α⟯ ≠ 1 := by
    intro h1
    have hEqBot : (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ℚ⟮α⟯ :=
      IntermediateField.eq_of_le_of_finrank_eq bot_le (IntermediateField.finrank_bot.trans h1.symm)
    have hIn : α ∈ ℚ⟮α⟯ := IntermediateField.mem_adjoin_simple_self ℚ α
    rw [← hEqBot] at hIn
    exact hαBot hIn
  have hfr2 : Module.finrank ℚ ℚ⟮α⟯ = 2 := by omega
  exact IntermediateField.eq_of_le_of_finrank_eq hle (hfr2.trans hd.symm)

/-- Every quadratic subfield `K : CountingFields.Subfields` (`finrank ℚ K.1 = 2`) is generated over
`ℚ` by a square root of its integer discriminant `NumberField.discr K.1` inside
`AlgebraicClosure ℚ`. -/
theorem quadratic_subfield_eq_adjoin_sqrt_discr (K : CountingFields.Subfields)
    (hd : Module.finrank ℚ K.1 = 2) :
    ∃ α : AlgebraicClosure ℚ,
      α ^ 2 = (NumberField.discr K.1 : AlgebraicClosure ℚ) ∧ K.1 = ℚ⟮α⟯ := by
  have _ : FiniteDimensional ℚ K.1 := K.2
  have hKneBot : K.1 ≠ ⊥ := by
    intro hEq
    have h1 : Module.finrank ℚ K.1 = 1 := by
      rw [hEq]; exact IntermediateField.finrank_bot
    omega
  have hex : ∃ x ∈ K.1, x ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    by_contra hall
    apply hKneBot
    refine le_antisymm (fun x hxK => ?_) bot_le
    by_contra hxNot
    exact hall ⟨x, hxK, hxNot⟩
  rcases hex with ⟨x, hxK, hxNotBot⟩
  let x_K : K.1 := ⟨x, hxK⟩
  have hxK_not_rat : ∀ q : ℚ, x_K ≠ algebraMap ℚ K.1 q := by
    intro q hEq
    apply hxNotBot
    rw [IntermediateField.mem_bot]
    refine ⟨q, ?_⟩
    have hval := congrArg Subtype.val hEq
    simpa using hval.symm
  have hx_int : IsIntegral ℚ x_K := Algebra.IsIntegral.isIntegral x_K
  have hAdjTop : (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) = ⊤ := by
    have hmul := Module.finrank_mul_finrank ℚ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) K.1
    have hpos1 : 0 < Module.finrank ℚ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) := Module.finrank_pos
    have hpos2 : 0 < Module.finrank (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) K.1 := Module.finrank_pos
    have hne1 : Module.finrank ℚ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) ≠ 1 := by
      intro h1
      have hEqBot : (⊥ : IntermediateField ℚ K.1) = ℚ⟮x_K⟯ :=
        IntermediateField.eq_of_le_of_finrank_eq bot_le
          (IntermediateField.finrank_bot.trans h1.symm)
      have hIn : x_K ∈ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) :=
        IntermediateField.mem_adjoin_simple_self ℚ x_K
      rw [← hEqBot, IntermediateField.mem_bot] at hIn
      rcases hIn with ⟨q, hq⟩
      exact hxK_not_rat q hq.symm
    have hfr2 : Module.finrank ℚ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) = 2 := by
      rw [hd] at hmul
      have : Module.finrank ℚ (ℚ⟮x_K⟯ : IntermediateField ℚ K.1) ≤ 2 := by nlinarith
      omega
    exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (hfr2.trans (by simpa using hd.symm))
  have hdeg_min : (minpoly ℚ x_K).natDegree = 2 := by
    have hfr := IntermediateField.adjoin.finrank hx_int
    rw [hAdjTop] at hfr
    have htop2 : Module.finrank ℚ (⊤ : IntermediateField ℚ K.1) = 2 := by simpa using hd
    omega
  set p : ℚ := (minpoly ℚ x_K).coeff 1
  set q : ℚ := (minpoly ℚ x_K).coeff 0
  have hmin_eq : minpoly ℚ x_K = Polynomial.C q + Polynomial.C p * Polynomial.X + Polynomial.X ^ 2 :=
    monic_degree_two_decompose (minpoly.monic hx_int) hdeg_min
  have heval0 : algebraMap ℚ K.1 q + algebraMap ℚ K.1 p * x_K + x_K ^ 2 = 0 := by
    have ha := minpoly.aeval ℚ x_K
    rw [hmin_eq] at ha
    simpa [map_add, map_mul, map_pow] using ha
  let γ : K.1 := 2 * x_K + algebraMap ℚ K.1 p
  set r : ℚ := p ^ 2 - 4 * q
  have hγ_sq : γ ^ 2 = algebraMap ℚ K.1 r := by
    dsimp only [γ, r]
    rw [map_sub, map_pow, map_mul]
    have h4 : (algebraMap ℚ K.1) 4 = 4 := by norm_num
    rw [h4]
    linear_combination 4 * heval0
  have hγ_not_rat : ∀ s : ℚ, γ ≠ algebraMap ℚ K.1 s := by
    intro s hs
    apply hxK_not_rat ((s - p) / 2)
    rw [map_div₀, map_sub, show (algebraMap ℚ K.1) 2 = 2 by norm_num]
    dsimp only [γ] at hs
    have h2ne : (2 : K.1) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne
    calc
      2 * x_K = (2 * x_K + algebraMap ℚ K.1 p) - algebraMap ℚ K.1 p := by ring
      _ = algebraMap ℚ K.1 s - algebraMap ℚ K.1 p := by rw [hs]
      _ = 2 * ((algebraMap ℚ K.1 s - algebraMap ℚ K.1 p) / 2) := by
          rw [mul_div_cancel₀ _ h2ne]
  have hLin : LinearIndependent ℚ ![(1 : K.1), γ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1ne
      apply hγ_not_rat (-c 0 / c 1)
      have hsmul : algebraMap ℚ K.1 (c 0) + algebraMap ℚ K.1 (c 1) * γ = 0 := by
        simpa [Algebra.smul_def] using hc
      have hmul : algebraMap ℚ K.1 (c 1) * γ = -algebraMap ℚ K.1 (c 0) := by
        linear_combination hsmul
      have hc1K : algebraMap ℚ K.1 (c 1) ≠ 0 := by simpa using h1ne
      rw [map_div₀, map_neg, eq_div_iff hc1K, mul_comm]
      exact hmul
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc
      exact hc.resolve_right one_ne_zero
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  let b_γ : Module.Basis (Fin 2) ℚ K.1 :=
    basisOfLinearIndependentOfCardEqFinrank hLin (by simp [hd])
  have hb0 : b_γ 0 = 1 := by simp [b_γ]
  have hb1 : b_γ 1 = γ := by simp [b_γ]
  have htr1 : Algebra.trace ℚ K.1 1 = 2 := by
    have := Algebra.trace_algebraMap (R := ℚ) (S := K.1) (1 : ℚ)
    rw [map_one] at this
    simpa [hd] using this
  have htr_γ2 : Algebra.trace ℚ K.1 (γ ^ 2) = 2 * r := by
    rw [hγ_sq, Algebra.trace_algebraMap, hd]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have htr_γ : Algebra.trace ℚ K.1 γ = 0 := by
    rw [Algebra.trace_eq_matrix_trace b_γ, Matrix.trace_fin_two]
    have hr0 : Algebra.leftMulMatrix b_γ γ 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      have hdecomp : γ * b_γ 0 = (0 : ℚ) • b_γ 0 + (1 : ℚ) • b_γ 1 := by
        rw [hb0, hb1]; simp
      rw [hdecomp, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
      simp
    have hr1 : Algebra.leftMulMatrix b_γ γ 1 1 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      have hdecomp : γ * b_γ 1 = r • b_γ 0 + (0 : ℚ) • b_γ 1 := by
        rw [hb0, hb1, ← sq, hγ_sq, Algebra.smul_def]; simp
      rw [hdecomp, map_add, map_smul, map_smul, b_γ.repr_self, b_γ.repr_self]
      simp
    rw [hr0, hr1, add_zero]
  have hdiscr_γ : Algebra.discr ℚ b_γ = 4 * r := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1,
      mul_one, one_mul, ← sq, htr_γ, htr_γ2]
    rw [one_pow, htr1]; ring
  have hr_rank : Module.finrank ℤ (𝓞 K.1) = 2 :=
    (NumberField.RingOfIntegers.rank K.1).trans hd
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K.1) ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, hr_rank])
  let b_int : Module.Basis (Fin 2) ℚ K.1 := (NumberField.integralBasis K.1).reindex eIdx
  have hdiscr_int : Algebra.discr ℚ b_int = (NumberField.discr K.1 : ℚ) := by
    dsimp only [b_int]
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have hrel : Algebra.discr ℚ b_γ = (b_int.toMatrix b_γ).det ^ 2 * (NumberField.discr K.1 : ℚ) := by
    have hv := Algebra.discr_of_matrix_vecMul (A := ℚ) (B := K.1) b_int (b_int.toMatrix b_γ)
    rw [Module.Basis.toMatrix_map_vecMul, hdiscr_int] at hv
    exact hv
  set c : ℚ := (b_int.toMatrix b_γ).det
  have hr_nz : r ≠ 0 := by
    intro hr0
    rw [hr0, map_zero] at hγ_sq
    exact hγ_not_rat 0 (by simpa using eq_zero_of_pow_eq_zero hγ_sq)
  have hc_nz : c ≠ 0 := by
    intro hc0
    rw [hdiscr_γ, hc0, zero_pow (by decide), zero_mul] at hrel
    exact (mul_ne_zero (by norm_num) hr_nz) hrel
  let α_K : K.1 := algebraMap ℚ K.1 (2 / c) * γ
  have hαK_sq : α_K ^ 2 = (NumberField.discr K.1 : K.1) := by
    dsimp only [α_K]
    rw [mul_pow, hγ_sq, ← map_pow, ← map_mul]
    have hrat_eq : (2 / c) ^ 2 * r = (NumberField.discr K.1 : ℚ) := by
      rw [hdiscr_γ] at hrel
      field_simp [hc_nz]
      linarith
    rw [hrat_eq, map_intCast]
  have hα_not_bot : (α_K : AlgebraicClosure ℚ) ∉ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
    intro hmem
    rcases IntermediateField.mem_bot.mp hmem with ⟨s, hs⟩
    apply hγ_not_rat (c / 2 * s)
    have hsK : α_K = algebraMap ℚ K.1 s := Subtype.ext hs.symm
    dsimp only [α_K] at hsK
    have hcalc : γ = algebraMap ℚ K.1 (c / 2) * (algebraMap ℚ K.1 (2 / c) * γ) := by
      rw [← mul_assoc, ← map_mul]
      have h1 : (c / 2) * (2 / c) = (1 : ℚ) := by field_simp [hc_nz]
      rw [h1, map_one, one_mul]
    rw [hcalc, hsK, ← map_mul]
  refine ⟨(α_K : AlgebraicClosure ℚ), ?_, ?_⟩
  · exact_mod_cast hαK_sq
  · have hα_alg : IsAlgebraic ℚ (α_K : AlgebraicClosure ℚ) :=
      Algebra.IsAlgebraic.isAlgebraic (α_K : AlgebraicClosure ℚ)
    have _ : FiniteDimensional ℚ ℚ⟮(α_K : AlgebraicClosure ℚ)⟯ :=
      IntermediateField.adjoin.finiteDimensional hα_alg.isIntegral
    exact (adjoin_eq_of_mem_of_not_bot hd α_K.2 hα_not_bot).symm

/-! ## Section 4: Uniqueness of Quadratic Subfields & Exact Galois Transposition Index -/

private lemma adjoin_neg_eq (α : AlgebraicClosure ℚ) :
    (ℚ⟮-α⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ℚ⟮α⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-α))

/-- Signed discriminant uniquely determines a quadratic subfield inside `AlgebraicClosure ℚ`. -/
theorem quadratic_subfield_unique_of_discr_eq {K₁ K₂ : CountingFields.Subfields}
    (hd₁ : Module.finrank ℚ K₁.1 = 2) (hd₂ : Module.finrank ℚ K₂.1 = 2)
    (hdiscr : NumberField.discr K₁.1 = NumberField.discr K₂.1) :
    K₁ = K₂ := by
  obtain ⟨α₁, hsq₁, hK₁⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₁ hd₁
  obtain ⟨α₂, hsq₂, hK₂⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₂ hd₂
  have hsq_eq : α₂ ^ 2 = α₁ ^ 2 := by rw [hsq₂, ← hdiscr, ← hsq₁]
  apply Subtype.ext
  rw [hK₁, hK₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with rfl | rfl
  · rfl
  · exact (adjoin_neg_eq α₁).symm

/-- Odd-valuation prime core `∏_{p ∈ n.primeFactors, Odd (v_p(n))} p` of a natural number `n`. -/
def oddPrimeCore (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

lemma exists_sq_mul_oddPrimeCore {n : ℕ} (hn : n ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ n = oddPrimeCore n * t ^ 2 := by
  let t : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have ht_pos : 0 < t :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨t, ht_pos, ?_⟩
  have hself : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  dsimp only [oddPrimeCore, t]
  conv_lhs => rw [← hself]
  have hcore :
      (∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p) =
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p => Odd (n.factorization p)) (fun p => p ^ (n.factorization p % 2))]
    have h1 :
        (∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)),
            p ^ (n.factorization p % 2)) =
          ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hodd := (Finset.mem_filter.mp hp).2
      rw [Nat.odd_iff.mp hodd, pow_one]
    have h2 :
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ Odd (n.factorization p)),
            p ^ (n.factorization p % 2)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      have hev : n.factorization p % 2 = 0 := by
        rw [Nat.odd_iff] at hnot; omega
      rw [hev, pow_zero]
    rw [h1, h2, mul_one]
  rw [hcore, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- Sign and odd-valuation prime core of `discr K.1` uniquely determine a quadratic subfield
inside `AlgebraicClosure ℚ`. -/
theorem quadratic_subfield_unique_of_oddPrimeCore {K₁ K₂ : CountingFields.Subfields}
    (hd₁ : Module.finrank ℚ K₁.1 = 2) (hd₂ : Module.finrank ℚ K₂.1 = 2)
    (hsign : (NumberField.discr K₁.1).sign = (NumberField.discr K₂.1).sign)
    (hcore : (NumberField.discr K₁.1).natAbs.primeFactors.filter
        (fun p => Odd ((NumberField.discr K₁.1).natAbs.factorization p)) =
      (NumberField.discr K₂.1).natAbs.primeFactors.filter
        (fun p => Odd ((NumberField.discr K₂.1).natAbs.factorization p))) :
    K₁ = K₂ := by
  obtain ⟨α₁, hsq₁, hK₁⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₁ hd₁
  obtain ⟨α₂, hsq₂, hK₂⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K₂ hd₂
  have hnz₁ : (NumberField.discr K₁.1).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K₁.1)
  have hnz₂ : (NumberField.discr K₂.1).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K₂.1)
  obtain ⟨t₁, ht₁_pos, ht₁_eq⟩ := exists_sq_mul_oddPrimeCore hnz₁
  obtain ⟨t₂, ht₂_pos, ht₂_eq⟩ := exists_sq_mul_oddPrimeCore hnz₂
  have hcore_val : oddPrimeCore (NumberField.discr K₁.1).natAbs =
      oddPrimeCore (NumberField.discr K₂.1).natAbs := by
    dsimp only [oddPrimeCore]
    rw [hcore]
  let s_int : ℤ := (NumberField.discr K₁.1).sign *
    (oddPrimeCore (NumberField.discr K₁.1).natAbs : ℤ)
  have hD₁ : NumberField.discr K₁.1 = s_int * (t₁ : ℤ) ^ 2 := by
    have hs1 := (Int.sign_mul_natAbs (NumberField.discr K₁.1)).symm
    conv_lhs => rw [hs1, ht₁_eq]
    dsimp only [s_int]; push_cast; ring
  have hD₂ : NumberField.discr K₂.1 = s_int * (t₂ : ℤ) ^ 2 := by
    have hs2 := (Int.sign_mul_natAbs (NumberField.discr K₂.1)).symm
    conv_lhs => rw [hs2, ht₂_eq]
    dsimp only [s_int]
    rw [hsign, hcore_val]; push_cast; ring
  let β₁ : AlgebraicClosure ℚ := (t₁ : AlgebraicClosure ℚ)⁻¹ * α₁
  let β₂ : AlgebraicClosure ℚ := (t₂ : AlgebraicClosure ℚ)⁻¹ * α₂
  have ht₁_ne : (t₁ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast ht₁_pos.ne'
  have ht₂_ne : (t₂ : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast ht₂_pos.ne'
  have hβ₁_sq : β₁ ^ 2 = (s_int : AlgebraicClosure ℚ) := by
    dsimp only [β₁]
    rw [mul_pow, hsq₁, hD₁]; push_cast; field_simp [ht₁_ne]
  have hβ₂_sq : β₂ ^ 2 = (s_int : AlgebraicClosure ℚ) := by
    dsimp only [β₂]
    rw [mul_pow, hsq₂, hD₂]; push_cast; field_simp [ht₂_ne]
  have hadj_scale : ∀ (t : ℕ), 0 < t → ∀ (α : AlgebraicClosure ℚ),
      (ℚ⟮(t : AlgebraicClosure ℚ)⁻¹ * α⟯ : IntermediateField ℚ (AlgebraicClosure ℚ)) = ℚ⟮α⟯ := by
    intro t ht α
    have htF : (t : AlgebraicClosure ℚ) ≠ 0 := by exact_mod_cast ht.ne'
    have ht_mem : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)), (t : AlgebraicClosure ℚ) ∈ L :=
      fun L => natCast_mem L t
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact mul_mem (inv_mem (ht_mem _)) (IntermediateField.mem_adjoin_simple_self ℚ α)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hmul := mul_mem (ht_mem _)
        (IntermediateField.mem_adjoin_simple_self ℚ ((t : AlgebraicClosure ℚ)⁻¹ * α))
      rwa [← mul_assoc, mul_inv_cancel₀ htF, one_mul] at hmul
  apply Subtype.ext
  rw [hK₁, hK₂, ← hadj_scale t₁ ht₁_pos α₁, ← hadj_scale t₂ ht₂_pos α₂]
  have hβ_eq : β₂ ^ 2 = β₁ ^ 2 := by rw [hβ₂_sq, hβ₁_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_eq with hEq | hNeg
  · change ℚ⟮β₁⟯ = ℚ⟮β₂⟯; rw [hEq]
  · change ℚ⟮β₁⟯ = ℚ⟮β₂⟯; rw [hNeg, adjoin_neg_eq]

/-- Every quadratic subfield `K : CountingFields.Subfields` (`finrank ℚ K.1 = 2`) admits an
automorphism `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ` acting with cycle index `1` on
`K.1 →ₐ[ℚ] AlgebraicClosure ℚ`. -/
theorem exists_quadratic_automorphism_index_eq_one (K : CountingFields.Subfields)
    (hd : Module.finrank ℚ K.1 = 2) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, CountingFields.index K σ = 1 := by
  have _ : FiniteDimensional ℚ K.1 := K.2
  obtain ⟨α, hα_sq, hK_eq⟩ := quadratic_subfield_eq_adjoin_sqrt_discr K hd
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hα_sq
    have : NumberField.discr K.1 = 0 := by exact_mod_cast hα_sq.symm
    exact NumberField.discr_ne_zero K.1 this
  have hα_not_rat : ∀ q : ℚ, α ≠ algebraMap ℚ (AlgebraicClosure ℚ) q := by
    intro q hq
    have hbot : K.1 = ⊥ := by
      rw [hK_eq, hq]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.mem_bot.mpr ⟨q, rfl⟩
      · exact bot_le
    have hfr1 : Module.finrank ℚ K.1 = 1 := by rw [hbot]; exact IntermediateField.finrank_bot
    omega
  -- Minimal polynomial of α and -α are both X^2 - C (discr K.1 : ℚ)
  let f : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (NumberField.discr K.1 : ℚ)
  have hf_monic : f.Monic := by
    dsimp only [f]
    exact Polynomial.monic_X_pow_sub_C _ (by decide)
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]
    exact Polynomial.natDegree_X_pow_sub_C
  have hf_aeval_pos : Polynomial.aeval α f = 0 := by
    dsimp only [f]
    simp [map_sub, map_pow, hα_sq]
  have hf_aeval_neg : Polynomial.aeval (-α) f = 0 := by
    dsimp only [f]
    simp [map_sub, map_pow, hα_sq]
  have hα_int : IsIntegral ℚ α := ⟨f, hf_monic, hf_aeval_pos⟩
  have hmin_dvd : minpoly ℚ α ∣ f := minpoly.dvd ℚ α hf_aeval_pos
  have hmin_deg : (minpoly ℚ α).natDegree = 2 := by
    have hfr := IntermediateField.adjoin.finrank hα_int
    rw [← hK_eq] at hfr
    omega
  have hmin_eq_f : minpoly ℚ α = f :=
    ((Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_int) hf_monic hmin_dvd
      (by omega)).symm)
  have hmin_neg_dvd : minpoly ℚ (-α) ∣ f := minpoly.dvd ℚ (-α) hf_aeval_neg
  have hneg_int : IsIntegral ℚ (-α) := ⟨f, hf_monic, hf_aeval_neg⟩
  have hmin_neg_deg : (minpoly ℚ (-α)).natDegree = 2 := by
    have hfr := IntermediateField.adjoin.finrank hneg_int
    rw [adjoin_neg_eq, ← hK_eq] at hfr
    omega
  have hmin_neg_eq_f : minpoly ℚ (-α) = f :=
    ((Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hneg_int) hf_monic hmin_neg_dvd
      (by omega)).symm)
  have hmin_eq : minpoly ℚ (-α) = minpoly ℚ α := hmin_neg_eq_f.trans hmin_eq_f.symm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := AlgebraicClosure ℚ)).mp hmin_eq
  refine ⟨σ, ?_⟩
  -- Compute cycleType of π := AlgEquiv.arrowCongr AlgEquiv.refl σ on E := (K.1 →ₐ[ℚ] ℚ̄)
  let E := K.1 →ₐ[ℚ] AlgebraicClosure ℚ
  let π : Equiv.Perm E := AlgEquiv.arrowCongr AlgEquiv.refl σ
  have hcardE : Fintype.card E = 2 := by
    rw [AlgHom.card ℚ K.1 (AlgebraicClosure ℚ), hd]
  have hα_mem : α ∈ K.1 := by
    rw [hK_eq]; exact IntermediateField.mem_adjoin_simple_self ℚ α
  let ι₀ : E := K.1.val
  have hπ_ne : π ι₀ ≠ ι₀ := by
    intro hEq
    have hval := congrArg (fun φ : E => φ ⟨α, hα_mem⟩) hEq
    have hlhs : (π ι₀) ⟨α, hα_mem⟩ = -α := by
      change σ α = -α
      exact hσ
    have hrhs : ι₀ ⟨α, hα_mem⟩ = α := rfl
    rw [hlhs, hrhs] at hval
    apply hα_ne0
    have h20 : (2 : AlgebraicClosure ℚ) * α = 0 := by linear_combination -hval
    exact (mul_eq_zero.mp h20).resolve_left (by norm_num)
  have hπ_eq_swap : π = Equiv.swap ι₀ (π ι₀) := by
    have hUniv : (Finset.univ : Finset E) = {ι₀, π ι₀} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _) ?_
      rw [Finset.card_univ, hcardE, Finset.card_pair hπ_ne.symm]
    apply Equiv.ext
    intro φ
    have hφ_mem : φ ∈ ({ι₀, π ι₀} : Finset E) := hUniv ▸ Finset.mem_univ φ
    rcases Finset.mem_insert.mp hφ_mem with rfl | hsingleton
    · rw [Equiv.swap_apply_left]
    · rw [Finset.mem_singleton.mp hsingleton, Equiv.swap_apply_right]
      have hπ2_mem : π (π ι₀) ∈ ({ι₀, π ι₀} : Finset E) := hUniv ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp hπ2_mem with h0 | h1
      · exact h0
      · exfalso
        exact hπ_ne (π.injective (Finset.mem_singleton.mp h1))
  dsimp only [CountingFields.index]
  change (Multiset.map (· - 1) π.cycleType).sum = 1
  have hcyc : π.cycleType = {2} := by
    rw [hπ_eq_swap, (Equiv.Perm.isCycle_swap hπ_ne.symm).cycleType,
      Equiv.Perm.support_swap hπ_ne.symm, Finset.card_pair hπ_ne.symm]
  rw [hcyc]
  simp

/-- At degree `d = 2` and every `a ≥ 2`, the Malle set in `MalleUpperWith` is identically empty. -/
theorem quadratic_malle_set_empty_of_two_le {a : ℕ} (ha : 2 ≤ a) (X : ℝ) :
    {K : CountingFields.Subfields |
      Module.finrank ℚ K.1 = 2 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
        ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ} = ∅ := by
  ext K
  change (Module.finrank ℚ K.1 = 2 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
    ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ) ↔ False
  simp only [iff_false, not_and]
  intro hd _ hall
  obtain ⟨σ, hσ⟩ := exists_quadratic_automorphism_index_eq_one K hd
  rcases hall σ with h0 | hge
  · omega
  · omega

/-! ## Section 5: Unconditional Low-Degree (`d ≤ 2`) Proofs of All Four Alpöge Counting Clauses -/

private lemma two_pow_primeFactors_le_const_mul_rpow (g m : ℕ) (hm : 0 < m) :
    (2 * 2 ^ m.primeFactors.card : ℝ) ≤
      (2 * 2 ^ (2 ^ (g + 1)) : ℝ) * (m : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
  let P_small := m.primeFactors.filter (· < 2 ^ (g + 1))
  let P_large := m.primeFactors.filter (fun p => ¬ p < 2 ^ (g + 1))
  have hcard_split : m.primeFactors.card = P_small.card + P_large.card :=
    (Finset.card_filter_add_card_filter_not (· < 2 ^ (g + 1))).symm
  have hsmall_le : P_small.card ≤ 2 ^ (g + 1) := by
    have hsub : P_small ⊆ Finset.range (2 ^ (g + 1)) := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hsmall_pow : 2 ^ P_small.card ≤ 2 ^ (2 ^ (g + 1)) :=
    Nat.pow_le_pow_right (by decide) hsmall_le
  have hlarge_pow_nat : (2 ^ P_large.card) ^ (g + 1) ≤ m := by
    have hprod_dvd : (∏ p ∈ P_large, p) ∣ m := by
      have hsub : P_large ⊆ m.primeFactors := Finset.filter_subset _ _
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
    have hprod_le : (∏ p ∈ P_large, p) ≤ m := Nat.le_of_dvd hm hprod_dvd
    have hpow_le_prod : (2 ^ (g + 1)) ^ P_large.card ≤ ∏ p ∈ P_large, p := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      omega
    calc
      (2 ^ P_large.card) ^ (g + 1) = (2 ^ (g + 1)) ^ P_large.card := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ∏ p ∈ P_large, p := hpow_le_prod
      _ ≤ m := hprod_le
  have hg1_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hlarge_real : ((2 : ℝ) ^ P_large.card) ≤ (m : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
    have hcast : (((2 : ℝ) ^ P_large.card) ^ (g + 1)) ≤ (m : ℝ) := by
      exact_mod_cast hlarge_pow_nat
    have hrpow := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1))
    have hcancel : (((2 : ℝ) ^ P_large.card) ^ (g + 1)) ^ (1 / ((g : ℝ) + 1)) =
        (2 : ℝ) ^ P_large.card := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ P_large.card) (g + 1),
        ← Real.rpow_mul (by positivity)]
      have hmul1 : ((g + 1 : ℕ) : ℝ) * (1 / ((g : ℝ) + 1)) = 1 := by
        push_cast; exact mul_one_div_cancel hg1_pos.ne'
      rw [hmul1, Real.rpow_one]
    rwa [hcancel] at hrpow
  rw [hcard_split, pow_add]
  calc
    2 * ((2 : ℝ) ^ P_small.card * (2 : ℝ) ^ P_large.card)
      = (2 * (2 : ℝ) ^ P_small.card) * (2 : ℝ) ^ P_large.card := by ring
    _ ≤ (2 * (2 : ℝ) ^ (2 ^ (g + 1))) * (m : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
        refine mul_le_mul ?_ hlarge_real (by positivity) (by positivity)
        have hsp : ((2 : ℝ) ^ P_small.card) ≤ (2 : ℝ) ^ (2 ^ (g + 1)) := by
          exact_mod_cast hsmall_pow
        linarith

lemma quadratic_unramifiedOutside_atMost (g m : ℕ) (hm : 0 < m) :
    CountingFields.AtMost
      {K : CountingFields.Subfields |
        Module.finrank ℚ K.1 = 2 ∧
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
      ((2 * 2 ^ (2 ^ (g + 1)) : ℝ) * (m : ℝ) ^ (1 / ((g : ℝ) + 1))) := by
  let S := {K : CountingFields.Subfields |
    Module.finrank ℚ K.1 = 2 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
  let Target := Bool × ↥(m.primeFactors.powerset)
  have hcardT : Fintype.card Target = 2 * 2 ^ m.primeFactors.card := by
    simp [Target]
  let f : S → Target := fun K =>
    (decide ((NumberField.discr K.1.1).sign = 1),
      ⟨(NumberField.discr K.1.1).natAbs.primeFactors.filter
        (fun p => Odd ((NumberField.discr K.1.1).natAbs.factorization p)), by
        rw [Finset.mem_powerset]
        intro p hp
        have hp_pf := (Finset.mem_filter.mp hp).1
        have hp_prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd_abs : p ∣ (NumberField.discr K.1.1).natAbs :=
          Nat.dvd_of_mem_primeFactors hp_pf
        have hp_dvd_Z : (p : ℤ) ∣ NumberField.discr K.1.1 :=
          Int.natCast_dvd.mpr hp_dvd_abs
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, K.2.2 p hp_prime hp_dvd_Z, hm.ne'⟩⟩)
  have hf_inj : Function.Injective f := by
    intro K₁ K₂ hEq
    have hbool : decide ((NumberField.discr K₁.1.1).sign = 1) =
        decide ((NumberField.discr K₂.1.1).sign = 1) := congrArg Prod.fst hEq
    have hset : (NumberField.discr K₁.1.1).natAbs.primeFactors.filter
          (fun p => Odd ((NumberField.discr K₁.1.1).natAbs.factorization p)) =
        (NumberField.discr K₂.1.1).natAbs.primeFactors.filter
          (fun p => Odd ((NumberField.discr K₂.1.1).natAbs.factorization p)) :=
      congrArg (fun x : Target => x.2.1) hEq
    have hsign_pm : ∀ (K : CountingFields.Subfields),
        (NumberField.discr K.1).sign = 1 ∨ (NumberField.discr K.1).sign = -1 := by
      intro K
      have hnz := NumberField.discr_ne_zero K.1
      rcases lt_trichotomy (NumberField.discr K.1) 0 with hlt | h0 | hgt
      · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
      · exact False.elim (hnz h0)
      · exact Or.inl (Int.sign_eq_one_of_pos hgt)
    have hsign_eq : (NumberField.discr K₁.1.1).sign = (NumberField.discr K₂.1.1).sign := by
      rcases hsign_pm K₁.1 with h1 | h1 <;> rcases hsign_pm K₂.1 with h2 | h2
      · rw [h1, h2]
      · simp [h1, h2] at hbool
      · simp [h1, h2] at hbool
      · rw [h1, h2]
    apply Subtype.ext
    exact quadratic_subfield_unique_of_oddPrimeCore K₁.2.1 K₂.2.1 hsign_eq hset
  have _ : Finite S := Finite.of_injective f hf_inj
  have hS_fin : S.Finite := Set.toFinite S
  refine ⟨hS_fin, ?_⟩
  have hncard : S.ncard ≤ 2 * 2 ^ m.primeFactors.card := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective f hf_inj).trans
      ((Nat.card_eq_fintype_card (α := Target)).trans hcardT).le
  exact (by exact_mod_cast hncard : (S.ncard : ℝ) ≤ (2 * 2 ^ m.primeFactors.card : ℝ)).trans
    (two_pow_primeFactors_le_const_mul_rpow g m hm)

lemma quadratic_discriminantMultiplicity_atMost (D : ℕ) :
    CountingFields.AtMost
      {K : CountingFields.Subfields |
        Module.finrank ℚ K.1 = 2 ∧ (NumberField.discr K.1).natAbs = D}
      2 := by
  let S := {K : CountingFields.Subfields |
    Module.finrank ℚ K.1 = 2 ∧ (NumberField.discr K.1).natAbs = D}
  let f : S → Bool := fun K => decide (NumberField.discr K.1.1 = (D : ℤ))
  have hf_inj : Function.Injective f := by
    intro K₁ K₂ hEq
    have hpm : ∀ K : S, NumberField.discr K.1.1 = (D : ℤ) ∨ NumberField.discr K.1.1 = -(D : ℤ) := by
      intro K
      have habs : |NumberField.discr K.1.1| = (D : ℤ) := by
        rw [← Int.natCast_natAbs, K.2.2]
      exact (abs_eq (by positivity : (0 : ℤ) ≤ (D : ℤ))).mp habs
    have hdiscr_eq : NumberField.discr K₁.1.1 = NumberField.discr K₂.1.1 := by
      rcases hpm K₁ with h1 | h1 <;> rcases hpm K₂ with h2 | h2
      · rw [h1, h2]
      · dsimp only [f] at hEq
        by_cases hD0 : (D : ℤ) = -(D : ℤ)
        · linarith
        · simp [h1, h2, Ne.symm hD0] at hEq
      · dsimp only [f] at hEq
        by_cases hD0 : (D : ℤ) = -(D : ℤ)
        · linarith
        · simp [h1, h2, Ne.symm hD0] at hEq
      · rw [h1, h2]
    apply Subtype.ext
    exact quadratic_subfield_unique_of_discr_eq K₁.2.1 K₂.2.1 hdiscr_eq
  have _ : Finite S := Finite.of_injective f hf_inj
  refine ⟨Set.toFinite S, ?_⟩
  have hle2 : S.ncard ≤ 2 := by
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective f hf_inj).trans
      ((Nat.card_eq_fintype_card (α := Bool)).trans_le (by decide))
  exact_mod_cast hle2

lemma quadratic_nearlyLinear_atMost {X : ℝ} (hX : 1 ≤ X) :
    CountingFields.AtMost
      {K : CountingFields.Subfields |
        Module.finrank ℚ K.1 = 2 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
      (2 * X) := by
  let N : ℕ := Nat.floor X
  let S := {K : CountingFields.Subfields |
    Module.finrank ℚ K.1 = 2 ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
  let Target := Bool × Fin N
  have hN_pos : 0 < N := Nat.floor_pos.mpr hX
  let f : S → Target := fun K =>
    let D := (NumberField.discr K.1.1).natAbs
    have hD_pos : 1 ≤ D :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K.1.1))
    have hD_le_X : (D : ℝ) ≤ X := by
      have : (D : ℝ) = |(NumberField.discr K.1.1 : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [this]; exact K.2.2
    have hD_le_N : D ≤ N := Nat.le_floor hD_le_X
    (decide (0 < NumberField.discr K.1.1), ⟨D - 1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro K₁ K₂ hEq
    have h1_pos : 1 ≤ (NumberField.discr K₁.1.1).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K₁.1.1))
    have h2_pos : 1 ≤ (NumberField.discr K₂.1.1).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K₂.1.1))
    have hsub : (NumberField.discr K₁.1.1).natAbs - 1 = (NumberField.discr K₂.1.1).natAbs - 1 :=
      congrArg (fun u : Target => u.2.1) hEq
    have habs_eq : (NumberField.discr K₁.1.1).natAbs = (NumberField.discr K₂.1.1).natAbs := by
      omega
    have hsign_b : decide (0 < NumberField.discr K₁.1.1) = decide (0 < NumberField.discr K₂.1.1) :=
      congrArg Prod.fst hEq
    have hnz1 := NumberField.discr_ne_zero K₁.1.1
    have hnz2 := NumberField.discr_ne_zero K₂.1.1
    have hdiscr_eq : NumberField.discr K₁.1.1 = NumberField.discr K₂.1.1 := by
      by_cases hp1 : 0 < NumberField.discr K₁.1.1 <;> by_cases hp2 : 0 < NumberField.discr K₂.1.1
      · have e1 : NumberField.discr K₁.1.1 = ((NumberField.discr K₁.1.1).natAbs : ℤ) :=
          (Int.natAbs_of_nonneg hp1.le).symm
        have e2 : NumberField.discr K₂.1.1 = ((NumberField.discr K₂.1.1).natAbs : ℤ) :=
          (Int.natAbs_of_nonneg hp2.le).symm
        rw [e1, e2, habs_eq]
      · simp [hp1, hp2] at hsign_b
      · simp [hp1, hp2] at hsign_b
      · have hn1 : NumberField.discr K₁.1.1 < 0 := lt_of_le_of_ne (not_lt.mp hp1) hnz1
        have hn2 : NumberField.discr K₂.1.1 < 0 := lt_of_le_of_ne (not_lt.mp hp2) hnz2
        have e1 : -NumberField.discr K₁.1.1 = ((NumberField.discr K₁.1.1).natAbs : ℤ) := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
        have e2 : -NumberField.discr K₂.1.1 = ((NumberField.discr K₂.1.1).natAbs : ℤ) := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
        linarith [congrArg (Nat.cast : ℕ → ℤ) habs_eq]
    apply Subtype.ext
    exact quadratic_subfield_unique_of_discr_eq K₁.2.1 K₂.2.1 hdiscr_eq
  have _ : Finite S := Finite.of_injective f hf_inj
  refine ⟨Set.toFinite S, ?_⟩
  have hcard : S.ncard ≤ 2 * N := by
    rw [← Nat.card_coe_set_eq]
    calc
      Nat.card S ≤ Nat.card Target := Nat.card_le_card_of_injective f hf_inj
      _ = Fintype.card Target := Nat.card_eq_fintype_card
      _ = 2 * N := by simp [Target]
  have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hcast : (S.ncard : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hcard
  linarith

private lemma atMost_subset {S T : Set CountingFields.Subfields} {x y : ℝ}
    (hT : CountingFields.AtMost T x) (hsub : S ⊆ T) (hxy : x ≤ y) :
    CountingFields.AtMost S y :=
  ⟨hT.1.subset hsub,
    ((by exact_mod_cast Set.ncard_le_ncard hsub hT.1 : (S.ncard : ℝ) ≤ (T.ncard : ℝ)).trans
      hT.2).trans hxy⟩

private lemma atMost_empty {x : ℝ} (hx : 0 ≤ x) :
    CountingFields.AtMost (∅ : Set CountingFields.Subfields) x := by
  refine ⟨Set.finite_empty, ?_⟩
  simpa using hx

private lemma atMost_singleton (K₀ : CountingFields.Subfields) {x : ℝ} (hx : 1 ≤ x) :
    CountingFields.AtMost ({K₀} : Set CountingFields.Subfields) x := by
  refine ⟨Set.finite_singleton K₀, ?_⟩
  simpa using hx

/-- **Unconditional Low-Degree (`d ≤ 2`) Resolution of All Four Field-Counting Clauses of Alpöge's
`CountsFiveExponentials` and `countsSixExponentials`**:
For every `d ≤ 2`, every `g : ℕ`, every `m, D, a > 0`, and every `X ≥ 1`, all four subfield-counting
inequalities hold with Alpöge's exact `fiveExponentialsConstant d g` (and with `towerConst g`
whenever `d ≤ g`). -/
theorem alpoge_low_degree_field_counts_proved :
    (∀ d ≤ 2, ∀ g m : ℕ, 0 < m →
      CountingFields.AtMost
        {K | Module.finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
        ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
          (m : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ d ≤ 2, ∀ g D : ℕ, 0 < D →
      CountingFields.AtMost
        {K | Module.finrank ℚ K.1 = d ∧ (NumberField.discr K.1).natAbs = D}
        ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
          (D : ℝ) ^ (1 / (g + 1 : ℝ)))) ∧
    (∀ d ≤ 2, ∀ (g : ℕ) (X : ℝ), 1 ≤ X →
      CountingFields.AtMost
        {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
        ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
          X ^ (1 + 1 / (g + 1 : ℝ)))) ∧
    (∀ d ≤ 2, ∀ a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
      CountingFields.AtMost
        {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
          ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ}
        ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g : ℝ) *
          X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))) ∧
    (∀ g d : ℕ, d ≤ 2 → d ≤ g →
      (∀ m : ℕ, 0 < m →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
          ((ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) *
            (m : ℝ) ^ (1 / (g + 1) : ℝ))) ∧
      (∀ D : ℕ, 0 < D →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ (NumberField.discr K.1).natAbs = D}
          ((ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) *
            (D : ℝ) ^ (1 / (g + 1) : ℝ))) ∧
      (∀ X : ℝ, 1 ≤ X →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
          ((ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) *
            X ^ (1 + 1 / (g + 1) : ℝ))) ∧
      (∀ a : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ}
          ((ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) *
            X ^ (1 / (a : ℝ) + 1 / (g + 1))))) := by
  have hUnif : ∀ (C : ℕ) (d g : ℕ), 2 * 2 ^ (2 ^ (g + 1)) ≤ C → d ≤ 2 →
      (∀ m : ℕ, 0 < m →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K.1 → p ∣ m}
          ((C : ℝ) * (m : ℝ) ^ (1 / ((g : ℝ) + 1)))) ∧
      (∀ D : ℕ, 0 < D →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ (NumberField.discr K.1).natAbs = D}
          ((C : ℝ) * (D : ℝ) ^ (1 / ((g : ℝ) + 1)))) ∧
      (∀ X : ℝ, 1 ≤ X →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X}
          ((C : ℝ) * X ^ (1 + 1 / ((g : ℝ) + 1)))) ∧
      (∀ a : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
        CountingFields.AtMost
          {K | Module.finrank ℚ K.1 = d ∧ |(NumberField.discr K.1 : ℝ)| ≤ X ∧
            ∀ σ, CountingFields.index K σ = 0 ∨ a ≤ CountingFields.index K σ}
          ((C : ℝ) * X ^ (1 / (a : ℝ) + 1 / ((g : ℝ) + 1)))) := by
    intro C d g hC hd
    have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by
      have : 2 ≤ 2 * 2 ^ (2 ^ (g + 1)) := by
        have : 1 ≤ 2 ^ (2 ^ (g + 1)) := Nat.one_le_two_pow
        omega
      exact_mod_cast this.trans hC
    have hC_ge_pow : (2 * 2 ^ (2 ^ (g + 1)) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have h_d01 : ∀ {P : CountingFields.Subfields → Prop} {B : ℝ},
        1 ≤ B → d ≤ 1 →
        CountingFields.AtMost {K | Module.finrank ℚ K.1 = d ∧ P K} B := by
      intro P B hB hd1
      have hd_cases : d = 0 ∨ d = 1 := by omega
      rcases hd_cases with rfl | rfl
      · refine atMost_subset (atMost_empty (by linarith)) ?_ le_rfl
        intro K hK
        rw [← subfields_finrank_zero_empty]
        exact hK.1
      · refine atMost_subset (atMost_singleton ⟨⊥, inferInstance⟩ hB) ?_ le_rfl
        intro K hK
        rw [← subfields_finrank_one_eq_singleton]
        exact hK.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
        Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
      by_cases hd1 : d ≤ 1
      · exact h_d01 (by nlinarith) hd1
      · have hd2 : d = 2 := by omega
        subst hd2
        have hQ := quadratic_unramifiedOutside_atMost g m hm
        exact ⟨hQ.1, hQ.2.trans (mul_le_mul_of_nonneg_right hC_ge_pow (by positivity))⟩
    · intro D hD
      have hD1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
        Real.one_le_rpow (by exact_mod_cast hD) (by positivity)
      by_cases hd1 : d ≤ 1
      · exact h_d01 (by nlinarith) hd1
      · have hd2 : d = 2 := by omega
        subst hd2
        have hQ := quadratic_discriminantMultiplicity_atMost D
        exact ⟨hQ.1, hQ.2.trans (by nlinarith)⟩
    · intro X hX
      have hXr : X ≤ X ^ (1 + 1 / ((g : ℝ) + 1)) := by
        conv_lhs => rw [← Real.rpow_one X]
        exact Real.rpow_le_rpow_of_exponent_le hX (by
          have : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
          linarith)
      by_cases hd1 : d ≤ 1
      · exact h_d01 (by nlinarith) hd1
      · have hd2 : d = 2 := by omega
        subst hd2
        have hQ := quadratic_nearlyLinear_atMost hX
        exact ⟨hQ.1, hQ.2.trans (by nlinarith)⟩
    · intro a ha X hX
      have hX_pos : (1 : ℝ) ≤ X ^ (1 / (a : ℝ) + 1 / ((g : ℝ) + 1)) :=
        Real.one_le_rpow hX (by positivity)
      by_cases hd1 : d ≤ 1
      · exact h_d01 (by nlinarith) hd1
      · have hd2 : d = 2 := by omega
        subst hd2
        by_cases ha1 : a = 1
        · subst ha1
          have hXr : X ≤ X ^ (1 / (1 : ℝ) + 1 / ((g : ℝ) + 1)) := by
            conv_lhs => rw [← Real.rpow_one X]
            exact Real.rpow_le_rpow_of_exponent_le hX (by
              have : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
              linarith)
          exact atMost_subset (quadratic_nearlyLinear_atMost hX)
            (fun _ hK => ⟨hK.1, hK.2.1⟩) (by nlinarith)
        · have ha2 : 2 ≤ a := by omega
          rw [quadratic_malle_set_empty_of_two_le ha2 X]
          exact atMost_empty (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd g m hm
    exact (hUnif _ d g (two_mul_two_pow_two_pow_le_fiveExponentialsConstant d g) hd).1 m hm
  · intro d hd g D hD
    exact (hUnif _ d g (two_mul_two_pow_two_pow_le_fiveExponentialsConstant d g) hd).2.1 D hD
  · intro d hd g X hX
    exact (hUnif _ d g (two_mul_two_pow_two_pow_le_fiveExponentialsConstant d g) hd).2.2.1 X hX
  · intro d hd a g ha X hX
    exact (hUnif _ d g (two_mul_two_pow_two_pow_le_fiveExponentialsConstant d g) hd).2.2.2 a ha X hX
  · intro g d hd _
    have h4 := hUnif _ d g (two_mul_two_pow_two_pow_le_towerConst g) hd
    simpa only [Nat.cast_add, Nat.cast_one] using h4

end TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts
