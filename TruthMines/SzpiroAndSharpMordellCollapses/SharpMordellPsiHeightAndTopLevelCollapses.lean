/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# `SharpMordellConjecture` `nestedBound` Computability, Unconditional `Pair.conductor` Non-Negativity, Concrete `Type 1` Released-Declaration Top-Level Collapse, and Conditional Fixed-Conductor Unboundedness Lemma

This module formalizes and analyzes the smooth-curve `PsiHeight`, formal-disc `discHeight`,
and Ackermann/`nestedBound` architecture from Levent Alpöge's December 7, 2026
`SharpMordellConjecture.lean` (lines 1–787):

1. **Unconditional Computability of `MilnorWood.nestedBound` & Ackermann Schedule Domination
   (`computable_alpogeNestedBound`, `computable_alpogeNestedBound_22`,
   `computable_alpogeNestedBound_23`, `ack_nineteen_le_alpogeNestedBound`)**:
   Proves by `Computable.nat_rec` and `computable₂_ack` that `alpogeJump` preserves `Computable`
   and `alpogeNestedBound n` is `Computable` for **every** `n : ℕ` (discharging both
   `Computable (nestedBound 22)` in `MilnorWood.PointHeightDiagonal` and
   `Computable (nestedBound 23)` in `MilnorWood.PairHeightDiagonal` unconditionally), and proves
   `ack 19 (s + 5) ≤ alpogeNestedBound n s` for all `n, s : ℕ`.
2. **Unconditional Non-Negativity of `SmoothCurve.Pair.conductor`
   (`alpogePairConductor_nonneg`)**:
   Proves `0 ≤ alpogePairConductor F bad` across **every** number field `F` and **every** subset
   `bad : Set (HeightOneSpectrum (𝓞 F))` (without assuming `FiniteBad`).
3. **Universe-Polymorphic 19-to-7 `PsiHeight`/`discHeight` Equivalence & Concrete `Type 1`
   Instantiation on the Released Geometric Declarations
   (`AlpogeSmoothCurveSystem.{u, v}`, `sharpMordellCoreSeven_iff_fullNineteen`,
   `releasedSmoothCurveSystem`, `releasedCoreSeven_iff_originalHeightSuite`,
   `releasedStatement_iff_reducedRemainder`)**:
   Makes `AlpogeSmoothCurveSystem.{u, v}` universe-polymorphic so that `Pair F : Type 1` and
   `WeilFamily : Type 1` instantiate directly on the verbatim released `Scheme.{0}` declarations of
   `SharpMordellConjecture.lean`. Decomposes `SplittingProperties` into its degree-determination
   half `ReleasedSplittingDegreePart` and splitting-extension existence half
   `ReleasedSplittingExtensionExistence`, proves that the 7-clause released smooth-curve core
   `Complete ∧ ReleasedSplittingDegreePart ∧ FiniteBad ∧ WeilOfDiscs ∧ DiscsOfWeil ∧ Least ∧
    DiscMordell (fun s => ack 19 (s + 5))`
   is unconditionally equivalent (`↔`) to all of `ExplicitInequalities`, `SharpInequality`,
   `Comparisons`, `ExplicitConstantsForm`, `SharpMordellWith (fun s => ack 19 (s + 5))`,
   `DiscMordell (fun s => ack 19 (s + 5))`, `WeilOfDiscs`, `SharpMordell`,
   `SharpMordellDisc (fun s => ack 19 (s + 5))`, and `ReleasedSplittingDegreePart`, and proves the
   full top-level `SharpMordellReleased.Statement ↔ ReleasedStatementRemainder` equivalence
   (eliminating 13 atomic conjuncts while explicitly retaining
   `ReleasedSplittingExtensionExistence` in the remainder).
4. **Conditional Fixed-Conductor Unbounded-Sequence Lemma at `(γ = 1, deg Δ = 0)`
   (`AlpogeSmoothCurveSystem.not_sharpMordell_at_euler_boundary_three`,
   `released_conditional_sharpMordell_at_one_one`,
   `released_conditional_sharpMordellAll_at_one_one`)**:
   Conditional on supplying a height function `h` (together with `IsPsiHeight 1 1 h` for an
   unrestricted `SharpMordell` analogue or `IsHeightOfPsi 1 1 h` for `SharpMordellAll`) and a
   fixed-conductor sequence of `(γ = 1, deg Δ = 0)` pairs over `F₀` on which `h` is unbounded,
   no linear conductor bound `h F₀ P ≤ (1 + ε) * P.conductor + C` holds. Neither the height
   identification (`IsPsiHeight 1 1 h` / `IsHeightOfPsi 1 1 h`) nor construction of the geometric
   sequence is established here, so this lemma is strictly conditional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.SzpiroAndSharpMordellCollapses

open scoped BigOperators Classical
open IsDedekindDomain Module NumberField

/-! ## 1. Computability and domination of `VojtaInequality.EffectiveForm.jump` & `nestedBound` -/

/-- Verbatim `VojtaInequality.EffectiveForm.jump` (`SharpMordellConjecture.lean` line 10). -/
def alpogeJump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

/-- Verbatim `MilnorWood.nestedBound` (`SharpMordellConjecture.lean` line 71). -/
def alpogeNestedBound (n : ℕ) : ℕ → ℕ :=
  alpogeJump^[n] (fun b => ack (4 * b + 21) (b + 5))

/-- Iteration `(k, b) ↦ G^[k] b` is `Computable₂` whenever `G : ℕ → ℕ` is `Computable`. -/
theorem computable₂_iterate_of_computable {G : ℕ → ℕ} (hG : Computable G) :
    Computable₂ (fun k b : ℕ => G^[k] b) := by
  have hrec : Computable (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ IH => G (p, 0, IH).2.2) p.1) :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  exact hrec.of_eq fun ⟨k, b⟩ => by
    induction k with
    | zero => rfl
    | succ m ih =>
        dsimp at ih ⊢
        rw [ih, ← Function.iterate_succ_apply' G m b, Function.iterate_succ_apply G m b]

/-- `alpogeJump` preserves `Computable`. -/
theorem computable_alpogeJump {G : ℕ → ℕ} (hG : Computable G) :
    Computable (alpogeJump G) := by
  have hIter := computable₂_iterate_of_computable hG
  have h99 : Computable (fun b : ℕ => G^[99] b) :=
    hIter.comp (Computable.const 99) Computable.id
  exact hIter.comp h99 Computable.id

/-- **Unconditional Computability of `alpogeNestedBound n` for All `n : ℕ`**. -/
theorem computable_alpogeNestedBound (n : ℕ) : Computable (alpogeNestedBound n) := by
  induction n with
  | zero =>
      change Computable (fun b : ℕ => ack (4 * b + 21) (b + 5))
      have h1 : Computable (fun b : ℕ => 4 * b + 21) :=
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
          (Primrec.const 21)).to_comp
      have h2 : Computable (fun b : ℕ => b + 5) :=
        (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
      exact computable₂_ack.comp h1 h2
  | succ k ih =>
      have hstep : alpogeNestedBound (k + 1) = alpogeJump (alpogeNestedBound k) := by
        unfold alpogeNestedBound
        exact Function.iterate_succ_apply' alpogeJump k _
      rw [hstep]
      exact computable_alpogeJump ih

/-- Unconditional settlement of the `Computable (nestedBound 22)` conjunct in
`SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal` (line 73). -/
theorem computable_alpogeNestedBound_22 : Computable (alpogeNestedBound 22) :=
  computable_alpogeNestedBound 22

/-- Unconditional settlement of the `Computable (nestedBound 23)` conjunct in
`SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal` (line 225). -/
theorem computable_alpogeNestedBound_23 : Computable (alpogeNestedBound 23) :=
  computable_alpogeNestedBound 23

private theorem id_le_iterate_of_id_le {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) :
    ∀ k b : ℕ, b ≤ G^[k] b := by
  intro k
  induction k with
  | zero => intro b; rfl
  | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact le_trans (ih b) (hG _)

private theorem self_le_alpogeJump_of_succ_le {G : ℕ → ℕ} (hG : ∀ x, x + 1 ≤ G x) (b : ℕ) :
    G b ≤ alpogeJump G b := by
  have hG_le : ∀ x, x ≤ G x := fun x => Nat.le_of_succ_le (hG x)
  have h1 : 1 ≤ G^[99] b := by
    rw [show (99 : ℕ) = 98 + 1 from rfl, Function.iterate_succ_apply' G 98 b]
    exact le_trans (by omega : 1 ≤ G^[98] b + 1) (hG (G^[98] b))
  let m : ℕ := G^[99] b - 1
  have hm : G^[99] b = m + 1 := (Nat.sub_add_cancel h1).symm
  unfold alpogeJump
  rw [hm, Function.iterate_succ_apply G m b]
  exact id_le_iterate_of_id_le hG_le m (G b)

private theorem succ_le_alpogeNestedBound (k : ℕ) : ∀ x : ℕ, x + 1 ≤ alpogeNestedBound k x := by
  induction k with
  | zero =>
      intro x
      change x + 1 ≤ ack (4 * x + 21) (x + 5)
      have hlt : x + 5 < ack (4 * x + 21) (x + 5) := lt_ack_right (4 * x + 21) (x + 5)
      omega
  | succ m ih =>
      intro x
      have hstep : alpogeNestedBound (m + 1) x = alpogeJump (alpogeNestedBound m) x :=
        congrFun (Function.iterate_succ_apply' alpogeJump m _) x
      rw [hstep]
      exact le_trans (ih x) (self_le_alpogeJump_of_succ_le ih x)

private theorem alpogeNestedBound_zero_le (n s : ℕ) :
    alpogeNestedBound 0 s ≤ alpogeNestedBound n s := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hstep : alpogeNestedBound (k + 1) s = alpogeJump (alpogeNestedBound k) s :=
        congrFun (Function.iterate_succ_apply' alpogeJump k _) s
      rw [hstep]
      exact le_trans ih (self_le_alpogeJump_of_succ_le (succ_le_alpogeNestedBound k) s)

/-- Exact schedule domination `ack 19 (s + 5) ≤ alpogeNestedBound n s` across all `(n, s : ℕ)`
(in particular `ack 19 (s + 5) ≤ alpogeNestedBound 24 s`). -/
theorem ack_nineteen_le_alpogeNestedBound (n s : ℕ) :
    ack 19 (s + 5) ≤ alpogeNestedBound n s :=
  le_trans (ack_mono_left (s + 5) (by omega : 19 ≤ 4 * s + 21)) (alpogeNestedBound_zero_le n s)

/-! ## 2. Verbatim `SmoothCurve.Pair.conductor` and unconditional non-negativity -/

/-- Verbatim `SmoothCurve.Pair.conductor` (`SharpMordellConjecture.lean` line 621). -/
noncomputable def alpogePairConductor (F : Type) [Field F] [NumberField F]
    (bad : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  ((∑ᶠ l ∈ bad, Real.log (Ideal.absNorm l.asIdeal)) + Real.log |(NumberField.discr F : ℝ)|) /
    (Module.finrank ℚ F : ℝ)

/-- **`alpogePairConductor F bad` is Unconditionally Non-Negative**:
holds for **every** number field `F` and **every** `bad : Set (HeightOneSpectrum (𝓞 F))` (even
without assuming `bad.Finite`). -/
theorem alpogePairConductor_nonneg (F : Type) [Field F] [NumberField F]
    (bad : Set (HeightOneSpectrum (𝓞 F))) :
    0 ≤ alpogePairConductor F bad := by
  unfold alpogePairConductor
  refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · refine finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_nonneg ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp l.ne_bot)
  · refine Real.log_nonneg ?_
    have hge1 : (1 : ℤ) ≤ |NumberField.discr F| :=
      Int.one_le_abs (NumberField.discr_ne_zero F)
    exact_mod_cast hge1

/-! ## 3. Universe-polymorphic `AlpogeSmoothCurveSystem.{u, v}` & 19-to-7 collapse -/

universe u v

/-- Universe-polymorphic smooth-curve pointed-pair and `WeilFamily` height interface capturing the
top-level definitions of `SharpMordellConjecture.lean` (lines 578–787). Setting `u = 1, v = 1`
accommodates the released `Scheme.{0}`-backed declarations `Pair F : Type 1` and
`WeilFamily : Type 1` directly (`releasedSmoothCurveSystem` below). -/
structure AlpogeSmoothCurveSystem : Type (max (u + 1) (v + 1)) where
  Pair : ∀ (F : Type) [Field F] [NumberField F], Type u
  genus : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℕ
  degree : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℕ
  bad : ∀ {F : Type} [Field F] [NumberField F], Pair F → Set (HeightOneSpectrum (𝓞 F))
  DiscLe : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → Prop
  WeilFamily : Type v
  FiniteModuli : WeilFamily → ℕ → Prop
  HasHeight : WeilFamily → ℕ → ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → Prop

namespace AlpogeSmoothCurveSystem

variable (S : AlpogeSmoothCurveSystem.{u, v})

/-- Universe-polymorphic `PairFunction` (`Type 1` when `u = 0` or `u = 1`, matching
`SharpMordellConjecture.lean` line 604). -/
abbrev PairFunction : Type (max 1 u) :=
  ∀ (F : Type) [Field F] [NumberField F], S.Pair F → ℝ

/-- Verbatim `Pair.conductor` (`SharpMordellConjecture.lean` line 621). -/
noncomputable def conductor {F : Type} [Field F] [NumberField F] (P : S.Pair F) : ℝ :=
  alpogePairConductor F (S.bad P)

/-- Degree-determination consequence on an existing height witness (`SharpMordellConjecture.lean`
lines 578 and 606: `HasHeight` carries `σ : P.Split E m`, and the first conjunct of
`SplittingProperties` forces `m = P.degree`). -/
def SplittingDegreeLaw : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (Φ : S.WeilFamily) (m : ℕ) (w : ℝ),
    S.HasHeight Φ m P w → S.degree P = m

/-- Verbatim `FiniteBad` (`SharpMordellConjecture.lean` line 624). -/
def FiniteBad : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F), (S.bad P).Finite

/-- Uncurried `WeilFamily` form of `IsPsiHeight` (`SharpMordellConjecture.lean` line 612). -/
def IsPsiHeight (γ n : ℕ) (h : S.PairFunction) : Prop :=
  ∃ (Φ : S.WeilFamily) (c : ℝ),
    S.FiniteModuli Φ (n - 1) ∧
    ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F),
      S.genus P = γ → S.degree P = n - 1 →
      ∃ w : ℝ, S.HasHeight Φ (n - 1) P w ∧ |h F P - w| ≤ c

/-- Verbatim `SharpMordell` (`SharpMordellConjecture.lean` line 626). -/
def SharpMordell : Prop :=
  ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, S.IsPsiHeight γ n h →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ r →
      ∀ P : S.Pair F, S.genus P = γ → S.degree P = n - 1 →
        h F P ≤ (1 + ε) * S.conductor P + C

/-- Uncurried `WeilFamily` form of `WeilOfDiscs` (`SharpMordellConjecture.lean` line 647). -/
def WeilOfDiscs : Prop :=
  ∀ (g m : ℕ), 2 < 2 * g + m → ∀ Φ : S.WeilFamily,
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (w : ℝ),
      S.genus P = g → S.HasHeight Φ m P w → ∀ h : ℝ, S.DiscLe P h → w ≤ h + c

/-- Uncurried `WeilFamily` form of `DiscsOfWeil` (`SharpMordellConjecture.lean` line 649). -/
def DiscsOfWeil : Prop :=
  ∀ (g m : ℕ), 2 < 2 * g + m → ∀ Φ : S.WeilFamily,
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (w : ℝ),
      S.genus P = g → S.HasHeight Φ m P w → S.DiscLe P (w + c)

/-- Verbatim `DiscMordell` (`SharpMordellConjecture.lean` line 651). -/
def DiscMordell (G : ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : S.Pair F),
    Module.finrank ℚ F ≤ s → S.genus P + S.degree P ≤ s →
      S.DiscLe P ((1 + 1 / ((s : ℝ) + 1)) * S.conductor P + G s)

/-- Verbatim `SharpMordellWith` (`SharpMordellConjecture.lean` line 654). -/
def SharpMordellWith (G : ℕ → ℕ) : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, S.IsPsiHeight γ n h → ∃ c : ℝ,
    ∀ (s : ℕ) (F : Type) [Field F] [NumberField F],
      Module.finrank ℚ F ≤ s → γ + n ≤ s + 1 →
      ∀ P : S.Pair F, S.genus P = γ → S.degree P = n - 1 →
        h F P ≤ (1 + 1 / ((s : ℝ) + 1)) * S.conductor P + G s + c

/-- Verbatim `Complete` (`SharpMordellConjecture.lean` line 696). -/
def Complete : Prop :=
  ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → S.WeilFamily),
    ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F),
      S.genus P = g → S.degree P = m → ∃ (i : Fin N) (w : ℝ), S.HasHeight (Φ i) m P w

/-- Verbatim `IsHeightOfPsi` (`SharpMordellConjecture.lean` line 700). -/
def IsHeightOfPsi (γ n : ℕ) (h : S.PairFunction) : Prop :=
  ∀ Φ : S.WeilFamily, ∃ c : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (w : ℝ),
      S.genus P = γ → S.HasHeight Φ (n - 1) P w → |h F P - w| ≤ c

/-- Verbatim `PsiExists` (`SharpMordellConjecture.lean` line 703). -/
def PsiExists : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h : S.PairFunction, S.IsHeightOfPsi γ n h ∧
    ∀ h' : S.PairFunction, S.IsHeightOfPsi γ n h' ↔
      ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F),
        S.genus P = γ → S.degree P = n - 1 → |h' F P - h F P| ≤ c

/-- Verbatim `SharpMordellAll` (`SharpMordellConjecture.lean` line 707). -/
def SharpMordellAll : Prop :=
  ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, S.IsHeightOfPsi γ n h →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ r →
      ∀ P : S.Pair F, S.genus P = γ → S.degree P = n - 1 →
        h F P ≤ (1 + ε) * S.conductor P + C

/-- Verbatim `Comparable` (`SharpMordellConjecture.lean` line 711). -/
def Comparable : Prop :=
  ∀ (Φ Φ' : S.WeilFamily) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (w w' : ℝ),
      S.genus P = g → S.HasHeight Φ m P w → S.HasHeight Φ' m P w' → w ≤ w' + c

/-- Verbatim `SharpMordellAllWith` (`SharpMordellConjecture.lean` line 715). -/
def SharpMordellAllWith (G : ℕ → ℕ) : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, S.IsHeightOfPsi γ n h → ∃ c : ℝ,
    ∀ (s : ℕ) (F : Type) [Field F] [NumberField F],
      Module.finrank ℚ F ≤ s → γ + n ≤ s + 1 →
      ∀ P : S.Pair F, S.genus P = γ → S.degree P = n - 1 →
        h F P ≤ (1 + 1 / ((s : ℝ) + 1)) * S.conductor P + G s + c

/-- Verbatim `PsiOfOne` (`SharpMordellConjecture.lean` line 719). -/
def PsiOfOne : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, S.IsPsiHeight γ n h → S.IsHeightOfPsi γ n h

/-- Verbatim `discHeight` (`SharpMordellConjecture.lean` line 725). -/
noncomputable def discHeight : S.PairFunction :=
  fun _ _ _ P => sInf {h : ℝ | S.DiscLe P h}

/-- Verbatim `DiscIsPsi` (`SharpMordellConjecture.lean` line 727). -/
def DiscIsPsi : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → S.IsHeightOfPsi γ n S.discHeight

/-- Verbatim `SharpMordellDisc` (`SharpMordellConjecture.lean` line 729). -/
def SharpMordellDisc (G : ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : S.Pair F),
    Module.finrank ℚ F ≤ s → 2 < 2 * S.genus P + S.degree P → S.genus P + S.degree P ≤ s →
      S.discHeight F P ≤ (1 + 1 / ((s : ℝ) + 1)) * S.conductor P + G s

/-- Verbatim `SharpMordellExplicit` (`SharpMordellConjecture.lean` line 736). -/
def SharpMordellExplicit (G : ℕ → ℕ) : Prop :=
  ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → S.IsHeightOfPsi γ n S.discHeight ∧
    ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * ((s : ℝ) + 1) →
      ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ r →
        ∀ P : S.Pair F, S.genus P = γ → S.degree P = n - 1 →
          S.discHeight F P ≤ (1 + ε) * S.conductor P + G s

/-- Verbatim `Least` (`SharpMordellConjecture.lean` line 749). -/
def Least : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F),
    2 < 2 * S.genus P + S.degree P → IsGLB {h : ℝ | S.DiscLe P h} (S.discHeight F P)

/-- **Deduction 1 (`WeilOfDiscs ∧ DiscsOfWeil ∧ Least → DiscIsPsi`)**:
formal-disc two-sided comparison + GLB property proves `discHeight` is a universal `Psi` height
under `SplittingDegreeLaw`. -/
theorem weilOfDiscs_discsOfWeil_least_imp_discIsPsi
    (hsplit : S.SplittingDegreeLaw) (hWD : S.WeilOfDiscs) (hDW : S.DiscsOfWeil)
    (hLeast : S.Least) :
    S.DiscIsPsi := by
  intro γ n hn1 h3 Φ
  have h2 : 2 < 2 * γ + (n - 1) := by omega
  obtain ⟨c₁, hc₁⟩ := hWD γ (n - 1) h2 Φ
  obtain ⟨c₂, hc₂⟩ := hDW γ (n - 1) h2 Φ
  refine ⟨max |c₁| |c₂|, ?_⟩
  intro F _ _ P w hgen hHas
  have hdeg : S.degree P = n - 1 := hsplit F P Φ (n - 1) w hHas
  have h2P : 2 < 2 * S.genus P + S.degree P := by rw [hgen, hdeg]; exact h2
  have hglb : IsGLB {h : ℝ | S.DiscLe P h} (S.discHeight F P) := hLeast F P h2P
  have hupper_mem : w + c₂ ∈ {h : ℝ | S.DiscLe P h} := hc₂ F P w hgen hHas
  have hdisc_le : S.discHeight F P ≤ w + c₂ := hglb.1 hupper_mem
  have hlb : w - c₁ ∈ lowerBounds {h : ℝ | S.DiscLe P h} := by
    intro h hh
    have hw_le := hc₁ F P w hgen hHas h hh
    linarith
  have hw_sub_le : w - c₁ ≤ S.discHeight F P := hglb.2 hlb
  rw [abs_le]
  have hc₁_le : c₁ ≤ max |c₁| |c₂| := le_trans (le_abs_self c₁) (le_max_left _ _)
  have hc₂_le : c₂ ≤ max |c₁| |c₂| := le_trans (le_abs_self c₂) (le_max_right _ _)
  constructor <;> linarith

/-- **Deduction 2 (`DiscIsPsi ∧ SplittingDegreeLaw → Comparable`)**. -/
theorem discIsPsi_imp_comparable
    (hsplit : S.SplittingDegreeLaw) (hDiscPsi : S.DiscIsPsi) :
    S.Comparable := by
  intro Φ Φ' g m h2
  have hn1 : 1 ≤ m + 1 := by omega
  have h3 : 3 < 2 * g + (m + 1) := by omega
  obtain ⟨c₁, hc₁⟩ := hDiscPsi g (m + 1) hn1 h3 Φ
  obtain ⟨c₂, hc₂⟩ := hDiscPsi g (m + 1) hn1 h3 Φ'
  refine ⟨c₁ + c₂, ?_⟩
  intro F _ _ P w w' hgen hHas hHas'
  have _ := hsplit F P Φ m w hHas
  have hb₁ : |S.discHeight F P - w| ≤ c₁ := hc₁ F P w hgen (by simpa using hHas)
  have hb₂ : |S.discHeight F P - w'| ≤ c₂ := hc₂ F P w' hgen (by simpa using hHas')
  rw [abs_le] at hb₁ hb₂
  linarith

/-- **Deduction 3 (`Comparable ∧ SplittingDegreeLaw → PsiOfOne`)**. -/
theorem comparable_and_splitting_imp_psiOfOne
    (hcomp : S.Comparable) (hsplit : S.SplittingDegreeLaw) :
    S.PsiOfOne := by
  intro γ n hn1 h3 h ⟨Φ₀, c₀, _, hΦ₀⟩ Φ
  have h2 : 2 < 2 * γ + (n - 1) := by omega
  obtain ⟨c₁, hc₁⟩ := hcomp Φ Φ₀ γ (n - 1) h2
  obtain ⟨c₂, hc₂⟩ := hcomp Φ₀ Φ γ (n - 1) h2
  refine ⟨c₀ + max |c₁| |c₂|, ?_⟩
  intro F _ _ P w hgen hHas
  have hdeg : S.degree P = n - 1 := hsplit F P Φ (n - 1) w hHas
  obtain ⟨w₀, hHas₀, hw₀⟩ := hΦ₀ F P hgen hdeg
  have hle₁ : w ≤ w₀ + c₁ := hc₁ F P w w₀ hgen hHas hHas₀
  have hle₂ : w₀ ≤ w + c₂ := hc₂ F P w₀ w hgen hHas₀ hHas
  have hc₁_le : c₁ ≤ max |c₁| |c₂| := le_trans (le_abs_self c₁) (le_max_left _ _)
  have hc₂_le : c₂ ≤ max |c₁| |c₂| := le_trans (le_abs_self c₂) (le_max_right _ _)
  rw [abs_le] at hw₀ ⊢
  constructor <;> linarith

/-- **Deduction 4 (`DiscIsPsi ∧ Complete ∧ SplittingDegreeLaw → PsiExists`)**:
with `discHeight` as canonical witness, characterizes `IsHeightOfPsi γ n h'` up to `O(1)`. -/
theorem discIsPsi_complete_splitting_imp_psiExists
    (hDiscPsi : S.DiscIsPsi) (hComp : S.Complete) (hsplit : S.SplittingDegreeLaw) :
    S.PsiExists := by
  intro γ n hn1 h3
  have h2 : 2 < 2 * γ + (n - 1) := by omega
  refine ⟨S.discHeight, hDiscPsi γ n hn1 h3, fun h' => ⟨?_, ?_⟩⟩
  · intro hh'
    obtain ⟨N, Φ, hcover⟩ := hComp γ (n - 1) h2
    choose c_d hc_d using fun i : Fin N => hDiscPsi γ n hn1 h3 (Φ i)
    choose c_h hc_h using fun i : Fin N => hh' (Φ i)
    let C_tot : ℝ := ∑ i : Fin N, (|c_d i| + |c_h i|)
    refine ⟨C_tot, ?_⟩
    intro F _ _ P hgen hdeg
    obtain ⟨i₀, w₀, hHas₀⟩ := hcover F P hgen hdeg
    have hd₀ := hc_d i₀ F P w₀ hgen hHas₀
    have hh₀ := hc_h i₀ F P w₀ hgen hHas₀
    have hterm_le : |c_d i₀| + |c_h i₀| ≤ C_tot :=
      Finset.single_le_sum (f := fun i : Fin N => |c_d i| + |c_h i|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ i₀)
    have hcd_le : c_d i₀ ≤ |c_d i₀| := le_abs_self _
    have hch_le : c_h i₀ ≤ |c_h i₀| := le_abs_self _
    rw [abs_le] at hd₀ hh₀ ⊢
    constructor <;> linarith
  · rintro ⟨c₀, hc₀⟩ Φ
    obtain ⟨c_Φ, hc_Φ⟩ := hDiscPsi γ n hn1 h3 Φ
    refine ⟨c₀ + c_Φ, ?_⟩
    intro F _ _ P w hgen hHas
    have hdeg : S.degree P = n - 1 := hsplit F P Φ (n - 1) w hHas
    have hdiff := hc₀ F P hgen hdeg
    have hd := hc_Φ F P w hgen hHas
    rw [abs_le] at hdiff hd ⊢
    constructor <;> linarith

/-- **Deduction 5 (`DiscMordell G ∧ Least → SharpMordellDisc G`)**. -/
theorem discMordell_and_least_imp_sharpMordellDisc
    {G : ℕ → ℕ} (hDM : S.DiscMordell G) (hLeast : S.Least) :
    S.SharpMordellDisc G := by
  intro s F _ _ P hfin h2 hgs
  exact (hLeast F P h2).1 (hDM s F P hfin hgs)

/-- Monotonicity of `SharpMordellDisc` in the growth function `G`. -/
theorem sharpMordellDisc_mono {G₁ G₂ : ℕ → ℕ} (hle : ∀ s, G₁ s ≤ G₂ s)
    (h₁ : S.SharpMordellDisc G₁) : S.SharpMordellDisc G₂ := by
  intro s F _ _ P hfin h2 hgs
  have hb := h₁ s F P hfin h2 hgs
  have hG : (G₁ s : ℝ) ≤ (G₂ s : ℝ) := by exact_mod_cast hle s
  linarith

/-- **Deduction 6 (`DiscIsPsi ∧ SharpMordellDisc G → SharpMordellExplicit G`)**:
uses unconditional non-negativity `0 ≤ S.conductor P` (`alpogePairConductor_nonneg`). -/
theorem discIsPsi_and_sharpMordellDisc_imp_sharpMordellExplicit
    {G : ℕ → ℕ} (hDiscPsi : S.DiscIsPsi) (hSMD : S.SharpMordellDisc G) :
    S.SharpMordellExplicit G := by
  intro γ n hn1 h3
  refine ⟨hDiscPsi γ n hn1 h3, ?_⟩
  intro r s ε hrs hγns hεs F _ _ hfinr P hgen hdeg
  have hfin_s : Module.finrank ℚ F ≤ s := le_trans hfinr hrs
  have h2P : 2 < 2 * S.genus P + S.degree P := by rw [hgen, hdeg]; omega
  have hgsP : S.genus P + S.degree P ≤ s := by rw [hgen, hdeg]; omega
  have hdisc := hSMD s F P hfin_s h2P hgsP
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hinv_le : 1 / ((s : ℝ) + 1) ≤ ε := (div_le_iff₀ hs1_pos).mpr hεs
  have hcond_nn : 0 ≤ S.conductor P := alpogePairConductor_nonneg F (S.bad P)
  have hmul_le : (1 + 1 / ((s : ℝ) + 1)) * S.conductor P ≤ (1 + ε) * S.conductor P :=
    mul_le_mul_of_nonneg_right (by linarith) hcond_nn
  linarith

/-- **Deduction 7 (`DiscIsPsi ∧ Complete ∧ SplittingDegreeLaw ∧ SharpMordellDisc G → SharpMordellAllWith G`)**. -/
theorem discIsPsi_complete_splitting_sharpMordellDisc_imp_sharpMordellAllWith
    {G : ℕ → ℕ} (hDiscPsi : S.DiscIsPsi) (hComp : S.Complete)
    (hsplit : S.SplittingDegreeLaw) (hSMD : S.SharpMordellDisc G) :
    S.SharpMordellAllWith G := by
  have hPsiEx := S.discIsPsi_complete_splitting_imp_psiExists hDiscPsi hComp hsplit
  intro γ n hn1 h3 h hh
  obtain ⟨h₀, _, hh₀_iff⟩ := hPsiEx γ n hn1 h3
  obtain ⟨c_h, hc_h⟩ := (hh₀_iff h).mp hh
  obtain ⟨c_d, hc_d⟩ := (hh₀_iff S.discHeight).mp (hDiscPsi γ n hn1 h3)
  refine ⟨c_h + c_d, ?_⟩
  intro s F _ _ hfin hγns P hgen hdeg
  have h2P : 2 < 2 * S.genus P + S.degree P := by rw [hgen, hdeg]; omega
  have hgsP : S.genus P + S.degree P ≤ s := by rw [hgen, hdeg]; omega
  have hdisc := hSMD s F P hfin h2P hgsP
  have hb₁ := hc_h F P hgen hdeg
  have hb₂ := hc_d F P hgen hdeg
  rw [abs_le] at hb₁ hb₂
  linarith

/-- Monotonicity of `SharpMordellAllWith` in the growth function `G`. -/
theorem sharpMordellAllWith_mono {G₁ G₂ : ℕ → ℕ} (hle : ∀ s, G₁ s ≤ G₂ s)
    (h₁ : S.SharpMordellAllWith G₁) : S.SharpMordellAllWith G₂ := by
  intro γ n hn1 h3 h hh
  obtain ⟨c, hc⟩ := h₁ γ n hn1 h3 h hh
  refine ⟨c, fun s F _ _ hfin hγns P hgen hdeg => ?_⟩
  have hb := hc s F hfin hγns P hgen hdeg
  have hG : (G₁ s : ℝ) ≤ (G₂ s : ℝ) := by exact_mod_cast hle s
  linarith

/-- **Deduction 8 (`SharpMordellAllWith G → SharpMordellAll` for Every `G : ℕ → ℕ`)**. -/
theorem sharpMordellAllWith_imp_sharpMordellAll
    {G : ℕ → ℕ} (hAllWith : S.SharpMordellAllWith G) :
    S.SharpMordellAll := by
  intro γ n r hn1 _ h3 ε hε h hh
  obtain ⟨c, hc⟩ := hAllWith γ n hn1 h3 h hh
  let s : ℕ := max r (max (γ + n) (Nat.ceil (1 / ε)))
  refine ⟨(G s : ℝ) + c, ?_⟩
  intro F _ _ hfinr P hgen hdeg
  have hrs : r ≤ s := le_max_left _ _
  have hγns : γ + n ≤ s + 1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right r _)) (Nat.le_succ s)
  have hb := hc s F (le_trans hfinr hrs) hγns P hgen hdeg
  have hceil_le : (Nat.ceil (1 / ε) : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast le_trans (le_max_right (γ + n) _) (le_max_right r _)
  have hinv_ε_lt : 1 / ε < (s : ℝ) + 1 := by
    have hle := Nat.le_ceil (1 / ε)
    linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have h1_lt : 1 < ε * ((s : ℝ) + 1) := by
    have hmul := mul_lt_mul_of_pos_left hinv_ε_lt hε
    rwa [mul_one_div_cancel (ne_of_gt hε)] at hmul
  have hinv_le : 1 / ((s : ℝ) + 1) ≤ ε :=
    le_of_lt ((div_lt_iff₀ hs1_pos).mpr h1_lt)
  have hcond_nn : 0 ≤ S.conductor P := alpogePairConductor_nonneg F (S.bad P)
  have hmul_le : (1 + 1 / ((s : ℝ) + 1)) * S.conductor P ≤ (1 + ε) * S.conductor P :=
    mul_le_mul_of_nonneg_right (by linarith) hcond_nn
  linarith

/-- **Deduction 9 (`PsiOfOne ∧ SharpMordellAll → SharpMordell`)**. -/
theorem psiOfOne_and_sharpMordellAll_imp_sharpMordell
    (hPsi1 : S.PsiOfOne) (hAll : S.SharpMordellAll) :
    S.SharpMordell :=
  fun γ n r hn1 hr1 h3 ε hε h hh => hAll γ n r hn1 hr1 h3 ε hε h (hPsi1 γ n hn1 h3 h hh)

/-- **Deduction 10 (`PsiOfOne ∧ SharpMordellAllWith G → SharpMordellWith G`)**. -/
theorem psiOfOne_and_sharpMordellAllWith_imp_sharpMordellWith
    {G : ℕ → ℕ} (hPsi1 : S.PsiOfOne) (hAllWith : S.SharpMordellAllWith G) :
    S.SharpMordellWith G :=
  fun γ n hn1 h3 h hh => hAllWith γ n hn1 h3 h (hPsi1 γ n hn1 h3 h hh)

/-- The 7-clause smooth-curve height core of `SharpMordellConjecture`. -/
def SharpMordellCoreSeven : Prop :=
  S.Complete ∧ S.SplittingDegreeLaw ∧ S.FiniteBad ∧ S.WeilOfDiscs ∧ S.DiscsOfWeil ∧ S.Least ∧
    S.DiscMordell (fun s => ack 19 (s + 5))

/-- The full 19-clause smooth-curve `PsiHeight` & `discHeight` suite of `SharpMordellConjecture`. -/
def SharpMordellFullNineteen : Prop :=
  S.SharpMordellExplicit (fun s => ack 19 (s + 5)) ∧
  S.SharpMordellAllWith (fun s => ack 19 (s + 5)) ∧
  S.PsiExists ∧ S.SharpMordellAll ∧ S.FiniteBad ∧
  S.Complete ∧ S.Comparable ∧ S.PsiOfOne ∧ S.SharpMordellAllWith (alpogeNestedBound 24) ∧
  S.DiscIsPsi ∧ S.SharpMordellDisc (alpogeNestedBound 24) ∧ S.DiscsOfWeil ∧ S.Least ∧
  S.SharpMordellWith (fun s => ack 19 (s + 5)) ∧ S.DiscMordell (fun s => ack 19 (s + 5)) ∧
  S.WeilOfDiscs ∧ S.SharpMordell ∧ S.SplittingDegreeLaw ∧
  S.SharpMordellDisc (fun s => ack 19 (s + 5))

/-- **Universe-Polymorphic Non-Weakening 19-to-7 Collapse**:
eliminates twelve `PsiHeight` and `discHeight` clauses across arbitrary universes `(u, v)`. -/
theorem sharpMordellCoreSeven_iff_fullNineteen :
    S.SharpMordellCoreSeven ↔ S.SharpMordellFullNineteen := by
  constructor
  · rintro ⟨hComp, hSplit, hFinBad, hWD, hDW, hLeast, hDM19⟩
    have hDiscPsi : S.DiscIsPsi :=
      S.weilOfDiscs_discsOfWeil_least_imp_discIsPsi hSplit hWD hDW hLeast
    have hComparable : S.Comparable := S.discIsPsi_imp_comparable hSplit hDiscPsi
    have hPsi1 : S.PsiOfOne := S.comparable_and_splitting_imp_psiOfOne hComparable hSplit
    have hPsiEx : S.PsiExists :=
      S.discIsPsi_complete_splitting_imp_psiExists hDiscPsi hComp hSplit
    have hSMD19 : S.SharpMordellDisc (fun s => ack 19 (s + 5)) :=
      S.discMordell_and_least_imp_sharpMordellDisc hDM19 hLeast
    have hSMD24 : S.SharpMordellDisc (alpogeNestedBound 24) :=
      S.sharpMordellDisc_mono (ack_nineteen_le_alpogeNestedBound 24) hSMD19
    have hSME19 : S.SharpMordellExplicit (fun s => ack 19 (s + 5)) :=
      S.discIsPsi_and_sharpMordellDisc_imp_sharpMordellExplicit hDiscPsi hSMD19
    have hSMAW19 : S.SharpMordellAllWith (fun s => ack 19 (s + 5)) :=
      S.discIsPsi_complete_splitting_sharpMordellDisc_imp_sharpMordellAllWith
        hDiscPsi hComp hSplit hSMD19
    have hSMAW24 : S.SharpMordellAllWith (alpogeNestedBound 24) :=
      S.sharpMordellAllWith_mono (ack_nineteen_le_alpogeNestedBound 24) hSMAW19
    have hSMA : S.SharpMordellAll := S.sharpMordellAllWith_imp_sharpMordellAll hSMAW19
    have hSMW19 : S.SharpMordellWith (fun s => ack 19 (s + 5)) :=
      S.psiOfOne_and_sharpMordellAllWith_imp_sharpMordellWith hPsi1 hSMAW19
    have hSM : S.SharpMordell := S.psiOfOne_and_sharpMordellAll_imp_sharpMordell hPsi1 hSMA
    exact ⟨hSME19, hSMAW19, hPsiEx, hSMA, hFinBad, hComp, hComparable, hPsi1, hSMAW24,
      hDiscPsi, hSMD24, hDW, hLeast, hSMW19, hDM19, hWD, hSM, hSplit, hSMD19⟩
  · rintro ⟨_, _, _, _, hFinBad, hComp, _, _, _, _, _, hDW, hLeast, _, hDM19, hWD, _, hSplit, _⟩
    exact ⟨hComp, hSplit, hFinBad, hWD, hDW, hLeast, hDM19⟩

/-! ## 4. Conditional fixed-conductor unbounded-sequence lemma (abstract system) -/

/-- **Conditional Fixed-Conductor Unbounded-Sequence Lemma**:
*Conditional* on supplying a `PairFunction` `h` and a sequence `P_seq : ℕ → S.Pair F₀` of
`(genus = 1, degree = 0)` pairs sharing a fixed bad-reduction locus `bad₀` along which `h F₀` is
unbounded above, no linear conductor bound `h F₀ P ≤ (1 + ε) * S.conductor P + C` holds at
`(genus = 1, degree = 0)`. (For `SharpMordell` or `SharpMordellAll`, applying this lemma to a
geometric example additionally requires establishing `S.IsPsiHeight 1 1 h` or
`S.IsHeightOfPsi 1 1 h`, which is not proved here.) -/
theorem not_sharpMordell_at_euler_boundary_three
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (bad₀ : Set (HeightOneSpectrum (𝓞 F₀)))
    (P_seq : ℕ → S.Pair F₀)
    (hgen : ∀ k, S.genus (P_seq k) = 1)
    (hdeg : ∀ k, S.degree (P_seq k) = 0)
    (hbad : ∀ k, S.bad (P_seq k) = bad₀)
    (h : S.PairFunction)
    (hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < h F₀ (P_seq k))
    (ε : ℝ) (C : ℝ) :
    ¬ (∀ P : S.Pair F₀, S.genus P = 1 → S.degree P = 0 →
        h F₀ P ≤ (1 + ε) * S.conductor P + C) := by
  intro hbound
  let B₀ : ℝ := (1 + ε) * alpogePairConductor F₀ bad₀ + C
  obtain ⟨k, hk⟩ := hunbdd B₀
  have hle := hbound (P_seq k) (hgen k) (hdeg k)
  unfold conductor at hle
  rw [hbad k] at hle
  dsimp [B₀] at hk
  linarith

end AlpogeSmoothCurveSystem

/-! ## 5. Verbatim released `SharpMordellConjecture` declarations (`Type 1`) & concrete instantiation -/



namespace SharpMordellReleased

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic.MilnorWood

section
variable {F : Type} [Field F] [NumberField F]

def primeSum (S : Set (FinitePlace F)) : ℝ := ∑ᶠ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

def diffHeight {d : ℕ} (y : Fin d → F) : ℝ := logHeight fun p : Fin d × Fin d => y p.1 - y p.2

end

end Arithmetic.MilnorWood

end

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E]

def IsPointedCurve (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1

def GoodReduction (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ n, w ((ι f).coeff n) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def HeightLe (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def PointHeightAt (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve g A → (∀ w ∉ S, GoodReduction g A w.1) →
    HeightLe g A ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

end Arithmetic.MilnorWood

end

namespace Arithmetic.MilnorWood

def nestedBound (n : ℕ) : ℕ → ℕ := VojtaInequality.EffectiveForm.jump^[n] fun b => ack (4 * b + 21) (b + 5)

def PointHeightDiagonal : Prop := Computable (nestedBound 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)

end Arithmetic.MilnorWood

noncomputable section

open NumberField Module MeasureTheory
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F : Type} [Field F]

def IsPluriform (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧
  η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def IsIntegralForm (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :=
  ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
    O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m

def HasUnitMass (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (σ : F →+* ℂ) : Prop := ∃ φ a b : A, b ≠ 0 ∧
  b.1 * η = a.1 * LaurentSeries.derivative F φ.1 ^ m ∧
    ∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T}, ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1

def FormsLe [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPluriform m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
    (∀ v, IsPluriform m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def extend (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : Subalgebra E E⸨X⸩ :=
  Algebra.adjoin E ((fun y : F⸨X⸩ => y.map (algebraMap F E)) '' A)

end Arithmetic.MilnorWood

end

noncomputable section

open NumberField Height Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

variable {k}

def regularOff (j : K →ₐ[k] k⸨X⸩) : Subalgebra k k⸨X⸩ := Algebra.adjoin k
  (j '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P})

end

end Arithmetic.MilnorWood

end

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsMarkedDisc (g : ℕ) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1

def MarkedReduction (g : ℕ) (χ : Fin n → A →ₐ[F] F) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    ∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1

def MarkedHeightLe (g : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def MarkedHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)), IsPointedCurve g A →
    Function.Injective χ → (∀ w ∉ S, MarkedReduction g χ w.1) →
      MarkedHeightLe g χ ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

end Arithmetic.MilnorWood

end

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsDivisorDisc (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1

def DivisorReduction (g : ℕ) (I : Ideal A) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def DivisorHeightLe (g : ℕ) (I : Ideal A) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def DivisorHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A) (S : Finset (FinitePlace F)), IsPointedCurve g A → I ≠ ⊥ → I.IsRadical →
    finrank F (A ⧸ I) = n → (∀ w ∉ S, DivisorReduction g I w.1) →
      DivisorHeightLe g I ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def PairHeightWith (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt g n s (1 / (s + 1)) (G s) ∧ DivisorHeightAt g n s (1 / (s + 1)) (G s)

def PairHeightDiagonal : Prop := Computable (nestedBound 23) ∧ PairHeightWith (nestedBound 23)

end Arithmetic.MilnorWood

end

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsPolarForm (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def PolarFormsLe [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPolarForm m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass m A (η v) σ) →
    (∀ v, IsPolarForm m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def SamePoints (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : extend A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)

end Arithmetic.MilnorWood

end

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def Point.centre {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)

def HasGoodReduction (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

open NumberField IsDedekindDomain

def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring

end SmoothCurve
end Arithmetic

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module IntermediateField NumberField
open scoped LaurentSeries

def IsExpansion {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing x.centre

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain
open scoped LaurentSeries

def HeightWith (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.genus = g → IsExpansion x j → C.IsGoodOutside S → ∀ m : ℕ, 0 < m →
    FormsLe m (extend (regularOff j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def VanishesAt {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def HasEtaleReduction (C : SmoothCurve F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : SmoothCurve F
  x : C.Point
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.centre ∉ Δ

namespace Pair
variable (P : Pair F)

def degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def IsGoodAt (O : ValuationSubring F) : Prop := P.C.HasEtaleReduction (insert P.x.centre P.Δ) O

def IsIdeal (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y f)

def IsPolynomial (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

end Pair

def IsValue {C : SmoothCurve F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.Point) (χ : regularOff j →ₐ[F] F) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → VanishesAt y.centre (f - algebraMap F _ (χ a))

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

section
variable {F : Type} [Field F] [NumberField F]

def Pair.IsGoodOutside (P : Pair F) (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsGoodAt (l.valuation F).valuationSubring

def bound (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

end

def DiscHeightAt (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.Point)
  j S, finrank ℚ F ≤ r → C.genus = g → IsExpansion x j → C.IsGoodOutside S →
    HeightLe g (regularOff j) (bound S (1 + ε) (1 + ε) B)

def PairHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) j I S,
  finrank ℚ F ≤ r → P.C.genus = g → P.degree = n → IsExpansion P.x j → P.IsIdeal j I → P.IsGoodOutside S →
    DivisorHeightLe g I (bound S (1 + ε) (1 + ε) B)

def PoleHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.Point) (χ : Fin n → regularOff j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus = g → IsExpansion P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).centre) →
  (∀ i, IsValue j (y i) (χ i)) → P.IsGoodOutside S → ∃ χ' : Fin n → extend (regularOff j) E →ₐ[E] E, SamePoints χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.IsPolynomial u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S → diffHeight α / finrank F E ≤ bound S a b B

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power k m (u⁻¹ • D k K u)

end

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn F m (localRing y)

def mass (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def IsParameter (x : C.Point) (t : C.field) : Prop := ∀ f, VanishesAt x.centre f ↔ ∃ a ∈ localRing x.centre, f = t * a

def IsSection (x : C.Point) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • power F m (D F _ t) ∈ C.pluriforms T m ∧ VanishesAt x.centre (s - algebraMap F _ a) ∧ a ≠ 0

def CanonicalLe [NumberField F] (x : C.Point) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  IsParameter x t → (∀ v, IsSection x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass σ m (s v) t ≤ 1) →
  (∀ v, IsSection x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def CanonicalHeightWith (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point) S,
  finrank ℚ F ≤ r → P.C.genus = g → P.Δ.card = n → P.degree = n → IsBaseChange p → p x'.centre = P.x.centre →
  P.IsGoodOutside S → ∀ m : ℕ, 0 < m → CanonicalLe x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)

def IsNodal (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsUnitAt (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing y ∧ f⁻¹ ∈ localRing y

def Value {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def IsFrame {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ localRing y) ∧ ∃ i, IsUnitAt y (u * s i)

def IsImage {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, Value p (u * s i) (a i)

def IsPresentation {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, IsFrame y s u ∧ IsFrame y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def IsNodalChart (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), IsDualising δ ∧ IsNodal δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure NodalFamily : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [properBase : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  chart : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)

namespace NodalFamily
attribute [instance] integral proper properBase connected

end NodalFamily

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def IsAmple {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ IsUnitAt y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ localRing z ∧ (IsUnitAt z (s / c z ^ m) → z ∈ O)

structure PointedFamily : Type 1 extends NodalFamily where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  equation : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, IsUnitAt w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.Split {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurve E
  p : C.X ⟶ P.C.X
  x : C.Point
  y : Fin n → C.Point
  change : IsBaseChange p
  point : p x.centre = P.x.centre
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).centre

def ForSplits (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.Split E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split E n) S,
    finrank ℚ F ≤ d → P.C.genus = g → P.IsGoodOutside S → Q σ S

namespace PointedFamily
attribute [instance] closed etale
variable (Φ : PointedFamily)

def log (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def FiniteModuli (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K) (x : C.Point) (y : Fin n → C.Point),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).centre ∈ Set.range Φ.z}.Finite

def HeightAt {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := ForSplits g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → IsImage (σ.x.1 ≫ i) s a → IsImage (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end PointedFamily

def PointedHeight (g n : ℕ) : Prop := ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), IsAmple Φ.π Φ.log → Φ.FiniteModuli n → 0 < k →
    IsPresentation Φ.log s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.HeightAt s r k g n d ε B

def SplittingProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.Split E n → n = P.degree) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.Split E' P.degree)

def DivisorFormsAt (g n d : ℕ) (ε B : ℝ) : Prop := ForSplits g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

end Arithmetic.SmoothCurve

end

namespace Arithmetic.SmoothCurve
open Module NumberField Height

def DivisorForms : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (MilnorWood.nestedBound 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (MilnorWood.nestedBound 23 s + 4 * s)

end Arithmetic.SmoothCurve

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PairFunction : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def PointedFamily.HasHeight (Φ : PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.Split E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ IsImage (σ.x.1 ≫ i) s a ∧ IsImage (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def IsPsiHeight (γ n : ℕ) (h : PairFunction) : Prop := ∃ (Φ : PointedFamily) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), IsAmple Φ.π Φ.log ∧
    Φ.FiniteModuli (n - 1) ∧ 0 < k ∧ IsPresentation Φ.log s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = γ → P.degree = n - 1 → ∃ w, Φ.HasHeight s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.bad {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.IsGoodAt (l.valuation F).valuationSubring}

def Pair.conductor {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.bad, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def FiniteBad : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.bad.Finite

def SharpMordell : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsPsiHeight γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C

def PsiFibre : Prop := ∃ h, IsPsiHeight 0 4 h

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

def Pair.DiscLe {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.IsPolynomial u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)

def ForHeights (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    IsAmple Φ.π Φ.log → 0 < k → IsPresentation Φ.log s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.genus = g → Φ.HasHeight s r k n P w → Q P w c

def WeilOfDiscs : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => ∀ h, P.DiscLe h → w ≤ h + c

def DiscsOfWeil : Prop := ∀ g n, 2 < 2 * g + n → ForHeights g n fun P w c => P.DiscLe (w + c)

def DiscMordell (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.genus + P.degree ≤ s → P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + G s)

def SharpMordellWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c

end Arithmetic.SmoothCurve

end

namespace Arithmetic.SmoothCurve
open MilnorWood

def HeightAckermannBounds : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def CanonicalAckermannBounds : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def DivisorAckermannBounds : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

end Arithmetic.SmoothCurve

noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

structure WeilFamily : Type 1 extends PointedFamily where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  ample : IsAmple π toPointedFamily.log
  pos : 0 < k
  presentation : IsPresentation toPointedFamily.log s r k

def Complete : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.genus = g → P.degree = m → ∃ i w, (Φ i).HasHeight (Φ i).s (Φ i).r (Φ i).k m P w

def IsHeightOfPsi (γ n : ℕ) (h : PairFunction) : Prop := ∀ Φ : WeilFamily, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.genus = γ → Φ.HasHeight Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def PsiExists : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, IsHeightOfPsi γ n h ∧ ∀ h', IsHeightOfPsi γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = γ → P.degree = n - 1 → |h' F P - h F P| ≤ c

def SharpMordellAll : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsHeightOfPsi γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 →
    h F P ≤ (1 + ε) * P.conductor + C

def Comparable : Prop := ∀ (Φ Φ' : WeilFamily) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.genus = g → Φ.HasHeight Φ.s Φ.r Φ.k m P w →
    Φ'.HasHeight Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def SharpMordellAllWith (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsHeightOfPsi γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.genus = γ →
    P.degree = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s + c

def PsiOfOne : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, IsPsiHeight γ n h → IsHeightOfPsi γ n h

end Arithmetic.SmoothCurve

end

noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def discHeight : PairFunction := fun _ _ _ P => sInf {h | P.DiscLe h}

def DiscIsPsi : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight

def SharpMordellDisc (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus + P.degree → P.C.genus + P.degree ≤ s →
    discHeight F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s

end Arithmetic.SmoothCurve

end

namespace Arithmetic.SmoothCurve
open Module NumberField

def SharpMordellExplicit (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree = n - 1 → discHeight F P ≤ (1 + ε) * P.conductor + G s

end Arithmetic.SmoothCurve

def ExplicitInequalities : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellExplicit fun s => ack 19 (s + 5)) ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith fun s => ack 19 (s + 5)

def SharpInequality : Prop :=
  Arithmetic.SmoothCurve.PsiExists ∧ Arithmetic.SmoothCurve.SharpMordellAll ∧ Arithmetic.SmoothCurve.FiniteBad

def Comparisons : Prop :=
  Arithmetic.SmoothCurve.Complete ∧ Arithmetic.SmoothCurve.Comparable ∧ Arithmetic.SmoothCurve.PsiOfOne ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith (Arithmetic.MilnorWood.nestedBound 24)

def Least : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Arithmetic.SmoothCurve.Pair F),
  2 < 2 * P.C.genus + P.degree → IsGLB {h | P.DiscLe h} (Arithmetic.SmoothCurve.discHeight F P)

def ExplicitConstantsForm : Prop :=
  Arithmetic.SmoothCurve.DiscIsPsi ∧ Arithmetic.SmoothCurve.SharpMordellDisc (Arithmetic.MilnorWood.nestedBound 24) ∧
    Arithmetic.SmoothCurve.DiscsOfWeil ∧ Least

def AckermannBounds : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellWith fun s => ack 19 (s + 5)) ∧
  (Arithmetic.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧
  Arithmetic.SmoothCurve.HeightAckermannBounds ∧ Arithmetic.SmoothCurve.CanonicalAckermannBounds ∧ Arithmetic.SmoothCurve.DivisorAckermannBounds

def AuxiliaryInequalities : Prop :=
  Arithmetic.SmoothCurve.WeilOfDiscs ∧ Arithmetic.SmoothCurve.PsiFibre ∧ Arithmetic.SmoothCurve.SharpMordell

def Families : Prop :=
  (∀ g n : ℕ, 2 < 2 * g + n → Arithmetic.SmoothCurve.PointedHeight g n) ∧
  Arithmetic.SmoothCurve.DivisorForms ∧
  Arithmetic.SmoothCurve.SplittingProperties

def Rings : Prop :=
  Arithmetic.MilnorWood.PointHeightDiagonal ∧ Arithmetic.MilnorWood.PairHeightDiagonal

def Statement : Prop :=
  ExplicitInequalities ∧ SharpInequality ∧ Comparisons ∧ ExplicitConstantsForm ∧ AckermannBounds ∧ AuxiliaryInequalities ∧ Families ∧ Rings


end SharpMordellReleased

section ReleasedInstantiation

open SharpMordellReleased
open SharpMordellReleased.Arithmetic
open SharpMordellReleased.Arithmetic.SmoothCurve

/-- Concrete `AlpogeSmoothCurveSystem.{1, 1}` instantiated directly on Levent Alpöge's released
`Scheme.{0}`-backed geometric declarations `SmoothCurve.Pair F : Type 1` and
`SmoothCurve.WeilFamily : Type 1`. -/
noncomputable def releasedSmoothCurveSystem : AlpogeSmoothCurveSystem.{1, 1} where
  Pair := fun F _ _ => SharpMordellReleased.Arithmetic.SmoothCurve.Pair F
  genus := fun P => P.C.genus
  degree := fun P => P.degree
  bad := fun P => P.bad
  DiscLe := fun P h => P.DiscLe h
  WeilFamily := SharpMordellReleased.Arithmetic.SmoothCurve.WeilFamily
  FiniteModuli := fun Φ m => Φ.toPointedFamily.FiniteModuli m
  HasHeight := fun Φ m _ _ _ P w => Φ.toPointedFamily.HasHeight Φ.s Φ.r Φ.k m P w

/-- First conjunct of `SmoothCurve.SplittingProperties` (`SharpMordellConjecture.lean` line 578):
every `P.Split E n` has `n = P.degree`. -/
def ReleasedSplittingDegreePart : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (P : SharpMordellReleased.Arithmetic.SmoothCurve.Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ),
      P.Split E n → n = P.degree

/-- Second conjunct of `SmoothCurve.SplittingProperties` (`SharpMordellConjecture.lean` line 578):
every `Pair F` and base extension `E / F` admits a further number-field tower `E' / E / F`
carrying a `P.Split E' P.degree`. Kept explicitly in `ReleasedStatementRemainder` because
`SplittingDegreeLaw` only constrains the degree of an already-given height witness. -/
def ReleasedSplittingExtensionExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (P : SharpMordellReleased.Arithmetic.SmoothCurve.Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E],
      ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
        (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'),
        Nonempty (P.Split E' P.degree)

/-- Exact decomposition of the released `SplittingProperties` into its degree-determination half
and its splitting-extension existence half. -/
theorem releasedSplittingProperties_iff :
    SharpMordellReleased.Arithmetic.SmoothCurve.SplittingProperties ↔
      ReleasedSplittingDegreePart ∧ ReleasedSplittingExtensionExistence := by
  constructor
  · intro h
    exact ⟨fun F _ _ P E _ _ _ n hσ => (h F P E).1 n hσ,
      fun F _ _ P E _ _ _ => (h F P E).2⟩
  · rintro ⟨hdeg, hext⟩ F _ _ P E _ _ _
    exact ⟨hdeg F P E, hext F P E⟩

/-- `ReleasedSplittingDegreePart` implies `releasedSmoothCurveSystem.SplittingDegreeLaw` by
extracting the `σ : P.Split E m` witness inside `PointedFamily.HasHeight`. -/
theorem releasedSplittingDegreePart_imp_splittingDegreeLaw
    (hdeg : ReleasedSplittingDegreePart) :
    releasedSmoothCurveSystem.SplittingDegreeLaw := by
  intro F _ _ P Φ m w hHas
  rcases hHas with ⟨E, hFieldE, hNFE, hAlgFE, σ, _⟩
  exact (@hdeg F _ _ P E hFieldE hNFE hAlgFE m σ).symm

/-- Currying/uncurrying equivalence between `releasedSmoothCurveSystem.IsPsiHeight` (quantifying
over packed `WeilFamily : Type 1`) and the released `SmoothCurve.IsPsiHeight`
(`SharpMordellConjecture.lean` line 612). -/
theorem releasedSystem_isPsiHeight_iff (γ n : ℕ)
    (h : SharpMordellReleased.Arithmetic.SmoothCurve.PairFunction) :
    releasedSmoothCurveSystem.IsPsiHeight γ n h ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.IsPsiHeight γ n h := by
  constructor
  · rintro ⟨Φ, c, hfin, hcov⟩
    exact ⟨Φ.toPointedFamily, Φ.ν, Φ.ν', Φ.s, Φ.r, Φ.k, c,
      Φ.ample, hfin, Φ.pos, Φ.presentation, hcov⟩
  · rintro ⟨Φ, ν, ν', s, r, k, c, hample, hfin, hpos, hpres, hcov⟩
    exact ⟨{ toPointedFamily := Φ, ν := ν, ν' := ν', s := s, r := r, k := k,
             ample := hample, pos := hpos, presentation := hpres }, c, hfin, hcov⟩

/-- Equivalence between `releasedSmoothCurveSystem.WeilOfDiscs` and the released
`SmoothCurve.WeilOfDiscs` (`SharpMordellConjecture.lean` line 647). -/
theorem releasedSystem_weilOfDiscs_iff :
    releasedSmoothCurveSystem.WeilOfDiscs ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.WeilOfDiscs := by
  constructor
  · intro h g m h2 Φ ν ν' s r k hample hpos hpres
    exact h g m h2 { toPointedFamily := Φ, ν := ν, ν' := ν', s := s, r := r, k := k,
                     ample := hample, pos := hpos, presentation := hpres }
  · intro h g m h2 Φ
    exact h g m h2 Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

/-- Equivalence between `releasedSmoothCurveSystem.DiscsOfWeil` and the released
`SmoothCurve.DiscsOfWeil` (`SharpMordellConjecture.lean` line 649). -/
theorem releasedSystem_discsOfWeil_iff :
    releasedSmoothCurveSystem.DiscsOfWeil ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.DiscsOfWeil := by
  constructor
  · intro h g m h2 Φ ν ν' s r k hample hpos hpres
    exact h g m h2 { toPointedFamily := Φ, ν := ν, ν' := ν', s := s, r := r, k := k,
                     ample := hample, pos := hpos, presentation := hpres }
  · intro h g m h2 Φ
    exact h g m h2 Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

/-- Equivalence between `releasedSmoothCurveSystem.SharpMordell` and the released
`SmoothCurve.SharpMordell` (`SharpMordellConjecture.lean` line 626). -/
theorem releasedSystem_sharpMordell_iff :
    releasedSmoothCurveSystem.SharpMordell ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordell := by
  constructor
  · intro h γ n r hn1 hr1 h3 ε hε fn hfn
    exact h γ n r hn1 hr1 h3 ε hε fn ((releasedSystem_isPsiHeight_iff γ n fn).mpr hfn)
  · intro h γ n r hn1 hr1 h3 ε hε fn hfn
    exact h γ n r hn1 hr1 h3 ε hε fn ((releasedSystem_isPsiHeight_iff γ n fn).mp hfn)

/-- Equivalence between `releasedSmoothCurveSystem.SharpMordellWith G` and the released
`SmoothCurve.SharpMordellWith G` (`SharpMordellConjecture.lean` line 654). -/
theorem releasedSystem_sharpMordellWith_iff (G : ℕ → ℕ) :
    releasedSmoothCurveSystem.SharpMordellWith G ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordellWith G := by
  constructor
  · intro h γ n hn1 h3 fn hfn
    exact h γ n hn1 h3 fn ((releasedSystem_isPsiHeight_iff γ n fn).mpr hfn)
  · intro h γ n hn1 h3 fn hfn
    exact h γ n hn1 h3 fn ((releasedSystem_isPsiHeight_iff γ n fn).mp hfn)

/-- Equivalence between `releasedSmoothCurveSystem.PsiOfOne` and the released
`SmoothCurve.PsiOfOne` (`SharpMordellConjecture.lean` line 719). -/
theorem releasedSystem_psiOfOne_iff :
    releasedSmoothCurveSystem.PsiOfOne ↔
      SharpMordellReleased.Arithmetic.SmoothCurve.PsiOfOne := by
  constructor
  · intro h γ n hn1 h3 fn hfn
    exact h γ n hn1 h3 fn ((releasedSystem_isPsiHeight_iff γ n fn).mpr hfn)
  · intro h γ n hn1 h3 fn hfn
    exact h γ n hn1 h3 fn ((releasedSystem_isPsiHeight_iff γ n fn).mp hfn)

/-- The 7-clause released smooth-curve height core instantiated directly on Alpöge's `Type 1`
declarations `SmoothCurve.Pair` and `SmoothCurve.WeilFamily` (using only the degree-determination
half `ReleasedSplittingDegreePart` of `SplittingProperties`). -/
def ReleasedSmoothCurveCoreSeven : Prop :=
  SharpMordellReleased.Arithmetic.SmoothCurve.Complete ∧
  ReleasedSplittingDegreePart ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.FiniteBad ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.WeilOfDiscs ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.DiscsOfWeil ∧
  SharpMordellReleased.Least ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.DiscMordell (fun s => ack 19 (s + 5))

/-- The exact suite of released original top-level sections and smooth-curve height conjuncts
implied by (and equivalent to) `ReleasedSmoothCurveCoreSeven`:
- **all** of `ExplicitInequalities` (`SharpMordellExplicit (ack 19 (· + 5))` and
  `SharpMordellAllWith (ack 19 (· + 5))`),
- **all** of `SharpInequality` (`PsiExists`, `SharpMordellAll`, and `FiniteBad`),
- **all** of `Comparisons` (`Complete`, `Comparable`, `PsiOfOne`, and
  `SharpMordellAllWith (nestedBound 24)`),
- **all** of `ExplicitConstantsForm` (`DiscIsPsi`, `SharpMordellDisc (nestedBound 24)`,
  `DiscsOfWeil`, and `Least`),
- `SharpMordellWith (fun s => ack 19 (s + 5))` and `DiscMordell (fun s => ack 19 (s + 5))`
  (the first two conjuncts of `AckermannBounds`),
- `WeilOfDiscs` and `SharpMordell` (two of the three conjuncts of `AuxiliaryInequalities`),
- `SharpMordellDisc (fun s => ack 19 (s + 5))` and `ReleasedSplittingDegreePart`. -/
def ReleasedOriginalHeightSuite : Prop :=
  SharpMordellReleased.ExplicitInequalities ∧
  SharpMordellReleased.SharpInequality ∧
  SharpMordellReleased.Comparisons ∧
  SharpMordellReleased.ExplicitConstantsForm ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordellWith (fun s => ack 19 (s + 5)) ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.DiscMordell (fun s => ack 19 (s + 5)) ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.WeilOfDiscs ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordell ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordellDisc (fun s => ack 19 (s + 5)) ∧
  ReleasedSplittingDegreePart

/-- **Concrete `Type 1` Instantiation of the 19-to-7 Equivalence on Released Declarations**:
`ReleasedSmoothCurveCoreSeven` is unconditionally equivalent (`↔`) to `ReleasedOriginalHeightSuite`
on Alpöge's released `SmoothCurve.Pair F : Type 1` and `SmoothCurve.WeilFamily : Type 1`. -/
theorem releasedCoreSeven_iff_originalHeightSuite :
    ReleasedSmoothCurveCoreSeven ↔ ReleasedOriginalHeightSuite := by
  constructor
  · rintro ⟨hComp, hSplitDeg, hFinBad, hWD, hDW, hLeast, hDM19⟩
    have hCoreSys : releasedSmoothCurveSystem.SharpMordellCoreSeven :=
      ⟨hComp,
       releasedSplittingDegreePart_imp_splittingDegreeLaw hSplitDeg,
       hFinBad,
       releasedSystem_weilOfDiscs_iff.mpr hWD,
       releasedSystem_discsOfWeil_iff.mpr hDW,
       hLeast,
       hDM19⟩
    obtain ⟨hSME19, hSMAW19, hPsiEx, hSMA, _, _, hComparable, hPsi1Sys, hSMAW24,
      hDiscPsi, hSMD24, _, _, hSMW19Sys, _, _, hSMSys, _, hSMD19⟩ :=
      releasedSmoothCurveSystem.sharpMordellCoreSeven_iff_fullNineteen.mp hCoreSys
    have hPsi1 : SharpMordellReleased.Arithmetic.SmoothCurve.PsiOfOne :=
      releasedSystem_psiOfOne_iff.mp hPsi1Sys
    have hSMW19 :
        SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordellWith (fun s => ack 19 (s + 5)) :=
      (releasedSystem_sharpMordellWith_iff _).mp hSMW19Sys
    have hSM : SharpMordellReleased.Arithmetic.SmoothCurve.SharpMordell :=
      releasedSystem_sharpMordell_iff.mp hSMSys
    exact ⟨⟨hSME19, hSMAW19⟩,
      ⟨hPsiEx, hSMA, hFinBad⟩,
      ⟨hComp, hComparable, hPsi1, hSMAW24⟩,
      ⟨hDiscPsi, hSMD24, hDW, hLeast⟩,
      hSMW19, hDM19, hWD, hSM, hSMD19, hSplitDeg⟩
  · rintro ⟨_, ⟨_, _, hFinBad⟩, ⟨hComp, _, _, _⟩, ⟨_, _, hDW, hLeast⟩,
      _, hDM19, hWD, _, _, hSplitDeg⟩
    exact ⟨hComp, hSplitDeg, hFinBad, hWD, hDW, hLeast, hDM19⟩

/-- Non-weakened reduced remainder of the full released `SharpMordellConjecture.Statement`
(`SharpMordellConjecture.lean` line 781), explicitly retaining the splitting-extension existence
half `ReleasedSplittingExtensionExistence` of `SplittingProperties` alongside
`ReleasedSmoothCurveCoreSeven`, `PsiFibre`, the lower-level curve/family Ackermann clauses, and the
arithmetic clauses of `Rings` (with both `Computable (nestedBound 22)` and
`Computable (nestedBound 23)` unconditionally discharged). -/
def ReleasedStatementRemainder : Prop :=
  ReleasedSmoothCurveCoreSeven ∧
  ReleasedSplittingExtensionExistence ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.PsiFibre ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.HeightAckermannBounds ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.CanonicalAckermannBounds ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.DivisorAckermannBounds ∧
  (∀ g n : ℕ, 2 < 2 * g + n → SharpMordellReleased.Arithmetic.SmoothCurve.PointedHeight g n) ∧
  SharpMordellReleased.Arithmetic.SmoothCurve.DivisorForms ∧
  (∀ s g : ℕ, 0 < g → g ≤ s →
    SharpMordellReleased.Arithmetic.MilnorWood.PointHeightAt g s (1 / (s + 1))
      (SharpMordellReleased.Arithmetic.MilnorWood.nestedBound 22 s)) ∧
  SharpMordellReleased.Arithmetic.MilnorWood.PairHeightWith
    (SharpMordellReleased.Arithmetic.MilnorWood.nestedBound 23)

/-- **Full Top-Level Released `SharpMordellConjecture.Statement` Equivalence**:
proves `SharpMordellReleased.Statement ↔ ReleasedStatementRemainder`, eliminating 13 atomic
conjuncts of the released 8-section `Statement` (all of `ExplicitInequalities`, the derived
conjuncts of `SharpInequality`, `Comparisons`, `ExplicitConstantsForm`, `SharpMordellWith`,
`SharpMordell`, and both `Computable (nestedBound 22)` and `Computable (nestedBound 23)` in
`Rings`) while keeping `ReleasedSplittingExtensionExistence` in the remainder. -/
theorem releasedStatement_iff_reducedRemainder :
    SharpMordellReleased.Statement ↔ ReleasedStatementRemainder := by
  constructor
  · rintro ⟨_, ⟨_, _, hFinBad⟩, ⟨hComp, _, _, _⟩, ⟨_, _, hDW, hLeast⟩,
      ⟨_, hDM19, hHAB, hCAB, hDAB⟩, ⟨hWD, hPsiFibre, _⟩,
      ⟨hPH, hDF, hSplitProp⟩, ⟨⟨_, hPtDiag⟩, ⟨_, hPairDiag⟩⟩⟩
    obtain ⟨hSplitDeg, hSplitExt⟩ := releasedSplittingProperties_iff.mp hSplitProp
    exact ⟨⟨hComp, hSplitDeg, hFinBad, hWD, hDW, hLeast, hDM19⟩,
      hSplitExt, hPsiFibre, hHAB, hCAB, hDAB, hPH, hDF, hPtDiag, hPairDiag⟩
  · rintro ⟨hCore, hSplitExt, hPsiFibre, hHAB, hCAB, hDAB, hPH, hDF, hPtDiag, hPairDiag⟩
    obtain ⟨hExpIneq, hSharpIneq, hCompSec, hExpConst, hSMW19, hDM19, hWD, hSM, _, hSplitDeg⟩ :=
      releasedCoreSeven_iff_originalHeightSuite.mp hCore
    have hSplitProp : SharpMordellReleased.Arithmetic.SmoothCurve.SplittingProperties :=
      releasedSplittingProperties_iff.mpr ⟨hSplitDeg, hSplitExt⟩
    have hComp22 : Computable (SharpMordellReleased.Arithmetic.MilnorWood.nestedBound 22) :=
      computable_alpogeNestedBound_22
    have hComp23 : Computable (SharpMordellReleased.Arithmetic.MilnorWood.nestedBound 23) :=
      computable_alpogeNestedBound_23
    exact ⟨hExpIneq, hSharpIneq, hCompSec, hExpConst,
      ⟨hSMW19, hDM19, hHAB, hCAB, hDAB⟩,
      ⟨hWD, hPsiFibre, hSM⟩,
      ⟨hPH, hDF, hSplitProp⟩,
      ⟨⟨hComp22, hPtDiag⟩, ⟨hComp23, hPairDiag⟩⟩⟩

/-- **Conditional Fixed-Conductor Unboundedness Lemma for Released `IsPsiHeight 1 1`**:
*Conditional* on supplying a `h : SmoothCurve.PairFunction` satisfying the released height
predicate `SmoothCurve.IsPsiHeight 1 1 h` together with a fixed-conductor sequence
`P_seq : ℕ → SmoothCurve.Pair F₀` of `(genus = 1, degree = 0)` pairs along which `h F₀` is
unbounded, an unrestricted `(γ = 1, n = 1)` analogue of `SmoothCurve.SharpMordell` cannot hold.
(Neither `IsPsiHeight 1 1 h` nor the sequence `P_seq` is constructed here.) -/
theorem released_conditional_sharpMordell_at_one_one
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (bad₀ : Set (HeightOneSpectrum (𝓞 F₀)))
    (P_seq : ℕ → SharpMordellReleased.Arithmetic.SmoothCurve.Pair F₀)
    (hgen : ∀ k, (P_seq k).C.genus = 1)
    (hdeg : ∀ k, (P_seq k).degree = 0)
    (hbad : ∀ k, (P_seq k).bad = bad₀)
    (h : SharpMordellReleased.Arithmetic.SmoothCurve.PairFunction)
    (hpsi : SharpMordellReleased.Arithmetic.SmoothCurve.IsPsiHeight 1 1 h)
    (hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < h F₀ (P_seq k))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ (∀ h', SharpMordellReleased.Arithmetic.SmoothCurve.IsPsiHeight 1 1 h' →
        ∃ C : ℝ, ∀ P : SharpMordellReleased.Arithmetic.SmoothCurve.Pair F₀,
          P.C.genus = 1 → P.degree = 0 → h' F₀ P ≤ (1 + ε) * P.conductor + C) := by
  intro hall
  have _ := hε
  obtain ⟨C, hC⟩ := hall h hpsi
  exact releasedSmoothCurveSystem.not_sharpMordell_at_euler_boundary_three
    F₀ bad₀ P_seq hgen hdeg hbad h hunbdd ε C hC

/-- **Conditional Fixed-Conductor Unboundedness Lemma for Released `IsHeightOfPsi 1 1`**:
*Conditional* on supplying `h : SmoothCurve.PairFunction` satisfying the released height predicate
`SmoothCurve.IsHeightOfPsi 1 1 h` together with a fixed-conductor sequence
`P_seq : ℕ → SmoothCurve.Pair F₀` of `(genus = 1, degree = 0)` pairs along which `h F₀` is
unbounded, an unrestricted `(γ = 1, n = 1)` analogue of `SmoothCurve.SharpMordellAll` cannot hold.
(Neither `IsHeightOfPsi 1 1 h` nor the sequence `P_seq` is constructed here.) -/
theorem released_conditional_sharpMordellAll_at_one_one
    (F₀ : Type) [Field F₀] [NumberField F₀]
    (bad₀ : Set (HeightOneSpectrum (𝓞 F₀)))
    (P_seq : ℕ → SharpMordellReleased.Arithmetic.SmoothCurve.Pair F₀)
    (hgen : ∀ k, (P_seq k).C.genus = 1)
    (hdeg : ∀ k, (P_seq k).degree = 0)
    (hbad : ∀ k, (P_seq k).bad = bad₀)
    (h : SharpMordellReleased.Arithmetic.SmoothCurve.PairFunction)
    (hpsi : SharpMordellReleased.Arithmetic.SmoothCurve.IsHeightOfPsi 1 1 h)
    (hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < h F₀ (P_seq k))
    (ε : ℝ) (hε : 0 < ε) :
    ¬ (∀ h', SharpMordellReleased.Arithmetic.SmoothCurve.IsHeightOfPsi 1 1 h' →
        ∃ C : ℝ, ∀ P : SharpMordellReleased.Arithmetic.SmoothCurve.Pair F₀,
          P.C.genus = 1 → P.degree = 0 → h' F₀ P ≤ (1 + ε) * P.conductor + C) := by
  intro hall
  have _ := hε
  obtain ⟨C, hC⟩ := hall h hpsi
  exact releasedSmoothCurveSystem.not_sharpMordell_at_euler_boundary_three
    F₀ bad₀ P_seq hgen hdeg hbad h hunbdd ε C hC

end ReleasedInstantiation

end TruthMines.SzpiroAndSharpMordellCollapses
