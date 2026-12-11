/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Computability.Ackermann
import Mathlib.Computability.Partrec
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-!
# `SharpMordellConjecture` `nestedBound` Computability, Unconditional `Pair.conductor` Positivity, 12-Clause `PsiHeight` Collapse, and `2γ + n = 3` Euler Boundary Barrier

This module formalizes and analyzes the top-level smooth-curve `PsiHeight`, formal-disc `discHeight`,
and Ackermann/`nestedBound` architecture from Levent Alpöge's December 7, 2026
`SharpMordellConjecture.lean` (lines 7–76 and 570–787):

1. **Unconditional Computability of `MilnorWood.nestedBound` & Ackermann Schedule Domination
   (`computable_alpogeNestedBound`, `computable_alpogeNestedBound_22`,
   `ack_nineteen_le_alpogeNestedBound`)**:
   Proves by `Computable.nat_rec` and `computable₂_ack` that `alpogeJump` preserves `Computable`
   and `alpogeNestedBound n` is `Computable` for **every** `n : ℕ` (settling the
   `Computable (nestedBound 22)` conjunct of `MilnorWood.PointHeightDiagonal` unconditionally), and
   proves `ack 19 (s + 5) ≤ alpogeNestedBound n s` for all `n, s : ℕ`.
2. **Unconditional Non-Negativity of `SmoothCurve.Pair.conductor`
   (`alpogePairConductor_nonneg`)**:
   Proves `0 ≤ alpogePairConductor F bad` across **every** number field `F` and **every** subset
   `bad : Set (HeightOneSpectrum (𝓞 F))` (without assuming `FiniteBad`).
3. **Non-Weakening 12-Clause Collapse of the Top-Level `SharpMordellConjecture` `PsiHeight` Web
   (`weilOfDiscs_and_discsOfWeil_and_least_imp_discIsPsi`,
   `discIsPsi_imp_comparable`, `comparable_and_splitting_imp_psiOfOne`,
   `discIsPsi_and_complete_and_splitting_imp_psiExists`,
   `sharpMordellCoreSeven_iff_fullNineteen`)**:
   Proves that the seven-clause core
   `Complete ∧ SplittingDegreeLaw ∧ FiniteBad ∧ WeilOfDiscs ∧ DiscsOfWeil ∧ Least ∧
    DiscMordell (fun s => ack 19 (s + 5))`
   unconditionally implies **all twelve** top-level conjuncts
   `DiscIsPsi`, `Comparable`, `PsiOfOne`, `PsiExists`,
   `SharpMordellDisc (fun s => ack 19 (s + 5))`, `SharpMordellDisc (alpogeNestedBound 24)`,
   `SharpMordellExplicit (fun s => ack 19 (s + 5))`,
   `SharpMordellAllWith (fun s => ack 19 (s + 5))`, `SharpMordellAllWith (alpogeNestedBound 24)`,
   `SharpMordellWith (fun s => ack 19 (s + 5))`, `SharpMordellAll`, and `SharpMordell`,
   collapsing the 19-clause smooth-curve height conjunction into an exact non-weakening `↔`
   equivalence with its 7-clause core.
4. **Euler-Characteristic Threshold Barrier at `2 * γ + n = 3`
   (`not_sharpMordell_at_euler_boundary_three`)**:
   At the excluded boundary `(γ = 1, n = 1)` (`deg Δ = 0`, `2 * γ + n = 3`, corresponding to
   unpunctured genus-1 curves `(E, x_k, ∅)` with fixed bad-reduction locus `bad₀`), any height
   `h` unbounded along `{x_k}` refutes `h F P_k ≤ (1 + ε) * P_k.conductor + C` for every `ε > 0`
   and `C : ℝ`, proving strict necessity of `3 < 2 * γ + n` in `SharpMordell` and `SharpMordellAll`.
-/

set_option autoImplicit false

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

/-! ## 3. Verbatim top-level `SharpMordellConjecture` `PsiHeight` system & 12-clause collapse -/

/-- Smooth-curve pointed-pair and `WeilFamily` height interface capturing the exact top-level
definitions of `SharpMordellConjecture.lean` (lines 578–787). -/
structure AlpogeSmoothCurveSystem where
  Pair : ∀ (F : Type) [Field F] [NumberField F], Type
  genus : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℕ
  degree : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℕ
  bad : ∀ {F : Type} [Field F] [NumberField F], Pair F → Set (HeightOneSpectrum (𝓞 F))
  DiscLe : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → Prop
  WeilFamily : Type
  FiniteModuli : WeilFamily → ℕ → Prop
  HasHeight : WeilFamily → ℕ → ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → Prop

namespace AlpogeSmoothCurveSystem

variable (S : AlpogeSmoothCurveSystem)

/-- Verbatim `PairFunction` (`SharpMordellConjecture.lean` line 604). -/
abbrev PairFunction : Type 1 :=
  ∀ (F : Type) [Field F] [NumberField F], S.Pair F → ℝ

/-- Verbatim `Pair.conductor` (`SharpMordellConjecture.lean` line 621). -/
noncomputable def conductor {F : Type} [Field F] [NumberField F] (P : S.Pair F) : ℝ :=
  alpogePairConductor F (S.bad P)

/-- Degree-determination consequence of `SplittingProperties` (`SharpMordellConjecture.lean`
lines 578 and 606: `HasHeight` carries `σ : P.Split E m`, and `SplittingProperties` forces
`m = P.degree`). -/
def SplittingDegreeLaw : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (Φ : S.WeilFamily) (m : ℕ) (w : ℝ),
    S.HasHeight Φ m P w → S.degree P = m

/-- Verbatim `FiniteBad` (`SharpMordellConjecture.lean` line 624). -/
def FiniteBad : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F), (S.bad P).Finite

/-- Verbatim `IsPsiHeight` (`SharpMordellConjecture.lean` line 612). -/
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

/-- Verbatim `WeilOfDiscs` (`SharpMordellConjecture.lean` line 647). -/
def WeilOfDiscs : Prop :=
  ∀ (g m : ℕ), 2 < 2 * g + m → ∀ Φ : S.WeilFamily,
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : S.Pair F) (w : ℝ),
      S.genus P = g → S.HasHeight Φ m P w → ∀ h : ℝ, S.DiscLe P h → w ≤ h + c

/-- Verbatim `DiscsOfWeil` (`SharpMordellConjecture.lean` line 649). -/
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
  obtain ⟨h₀, hh₀_psi, hh₀_iff⟩ := hPsiEx γ n hn1 h3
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

/-- **Master Non-Weakening 19-to-7 Top-Level Collapse of `SharpMordellConjecture`**:
eliminates twelve top-level `PsiHeight` and `discHeight` clauses without weakening any quantifier
or Ackermann/`nestedBound` schedule. -/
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

/-! ## 4. Euler-characteristic boundary `2 * γ + n = 3` (`(γ = 1, n = 1)`) obstruction -/

/-- **Euler-Characteristic Boundary Barrier at `2 * γ + n = 3` (`(γ = 1, n = 1)`)**:
if a number field `F₀` carries a sequence of unpunctured genus-`1` pointed pairs
`P_seq : ℕ → S.Pair F₀` (`S.genus (P_seq k) = 1`, `S.degree (P_seq k) = 0`, so `n = 1` and
`2 * γ + n = 3`) sharing a common bad-reduction locus `S.bad (P_seq k) = bad₀` while `h F₀ (P_seq k)`
is unbounded above (as holds for the Néron–Tate height on any elliptic curve `E / F₀` of positive
Mordell–Weil rank), then the `SharpMordell` / `SharpMordellAll` linear conductor bound fails at
`(γ = 1, n = 1)` for **every** `ε > 0` and **every** additive constant `C : ℝ`. -/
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

end TruthMines.SzpiroAndSharpMordellCollapses
