/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LaurentSeries

/-!
# Divisor Formal-Disc Heights, Mordell-Regime `diffHeight` Collapse, Character-Ideal Equivalence, and All-Genus Hyperelliptic Formal-Disc Subalgebras

Continuing the pure-kernel analysis of Levent Alpöge's `SharpMordellConjecture.lean` (December 2026
41-file statement release), this module investigates the **marked/divisor formal-disc height**
layer (`MilnorWood.diffHeight`, `IsMarkedDisc`, `MarkedHeightLe`, `IsDivisorDisc`,
`DivisorHeightLe`, and `SmoothCurve.Pair.DiscLe`, lines 27, 144–198, and 638–651) together with
all-genus (`g ≥ 1`) odd-degree hyperelliptic formal-disc subalgebras:

1. **`diffHeight` collapse for `d ≤ 1` (`alpogeDiffHeight_eq_zero_of_le_one`)**:
   In `SmoothCurve.Pair.DiscLe` (lines 638–642), the first clause is guarded by `P.IsPolynomial u f`
   (which requires `F⟮u⟯ = ⊤`, i.e., genus `0`, and therefore holds vacuously on positive-genus
   curves even for `h = -1`) and otherwise bounds `diffHeight α ≤ finrank ℚ E * h` where
   `diffHeight y = logHeight (fun p : Fin d × Fin d => y p.1 - y p.2)`.
   Whenever `d ≤ 1`, `alpogeDiffHeight y = 0` identically (`0 ≤ h` whenever `P.IsPolynomial u f` is
   inhabited in genus `0`, while at positive genus the `P.IsPolynomial u f` guard is vacuous and
   `DivisorHeightLe` in Clause 2 is the active carrier of arithmetic point height).
2. **Non-weakening forgetting & `F`-rational character-ideal equivalence
   (`formalMarkedHeightLe_imp_formalHeightLe`, `formalDivisorHeightLe_imp_formalHeightLe`,
   `characterIdeal_ne_bot_isRadical_finrank_one`,
   `formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe`)**:
   Every witness of `FormalDivisorHeightLe g I h` or `FormalMarkedHeightLe g χ h` induces a witness
   of `FormalHeightLe g A h`. Moreover, for every `F`-algebra character `φ : A →ₐ[F] F` on any
   non-constant `A ⊂ F⸨X⸩`, `I = characterIdeal φ` satisfies `I ≠ ⊥`, `I.IsRadical`, and
   `Module.finrank F (A ⧸ I) = 1`, and `FormalDivisorHeightLe g I h` is **unconditionally
   equivalent (`↔`)** to `FormalMarkedHeightLe g ![φ] h`.
3. **All-genus (`g ≥ 1`) odd-degree hyperelliptic Picard formal-disc subalgebras & `(2, 2g+1)`
   singular-divisor collapse (`hyperellipticSubalgebra`, `weierstrassGapSet_hyperellipticSubalgebra`,
   `hyperellipticZero_singularOrigin_formalDivisorHeightLe_all`)**:
   For **every** genus `g ≥ 1`, field `F`, and coefficient tuple `a : Fin (2 * g + 1) → F`, Picard
   iteration solves `y_hyp^2 = x_hyp^(2g+1) + ∑_{j < 2g+1} a_j x_hyp^j` in `F⸨X⸩` with exact
   hyperelliptic Weierstrass gap set `{1, 3, 5, ..., 2g - 1}` (`encard = g`). At `a = 0`
   (`y^2 = x^(2g+1)`), even with a radical non-zero codimension-1 divisor ideal `I_0 = ker φ_{(0,0)}`
   supported at the singular origin `(0, 0)`, `FormalDivisorHeightLe g I_0 h` still holds for
   **every** `h : ℝ` (`¬ BddBelow`), demonstrating the failure of any finite lower bound on
   `FormalDivisorHeightLe g` at the singular origin across hyperelliptic gap patterns
   `{1, 3, ..., 2g - 1}` (in contrast to the finite lower bound restored at smooth points `x₀ ≠ 0`
   on the same cubic `y^2 = x^3`).
-/

set_option autoImplicit false

namespace TruthMines.DivisorDiscWeilHyperelliptic

open scoped BigOperators LaurentSeries Matrix NumberField Polynomial PowerSeries
open Height Module NumberField

/-! ## 1. Verbatim `MilnorWood` divisor/marked formal-disc predicates and `diffHeight` collapse -/

/-- Alpöge's `MilnorWood.diffHeight` (`SharpMordellConjecture.lean` line 27). -/
noncomputable def alpogeDiffHeight {F : Type*} [Field F] [Height.AdmissibleAbsValues F]
    {d : ℕ} (y : Fin d → F) : ℝ :=
  Height.logHeight fun p : Fin d × Fin d => y p.1 - y p.2

/-- **Tuple `diffHeight` Collapse (`d ≤ 1`)**: whenever `d ≤ 1`, `alpogeDiffHeight y = 0` identically. -/
theorem alpogeDiffHeight_eq_zero_of_le_one {F : Type*} [Field F] [Height.AdmissibleAbsValues F]
    {d : ℕ} (hd : d ≤ 1) (y : Fin d → F) :
    alpogeDiffHeight y = 0 := by
  unfold alpogeDiffHeight
  have hzero : (fun p : Fin d × Fin d => y p.1 - y p.2) = 0 := by
    ext p
    have h1 := p.1.2
    have h2 := p.2.2
    have hp : p.1 = p.2 := Fin.ext (by omega)
    simp [hp]
  rw [hzero, Height.logHeight_zero]

/-- Weierstrass gap set `{k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}`. -/
def weierstrassGapSet {F : Type*} [Field F] (A : Subalgebra F F⸨X⸩) : Set ℕ :=
  {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}

/-- Valuation-theoretic core of `MilnorWood.IsPointedCurve g A` (`SharpMordellConjecture.lean`
line 44) with `Algebra.Smooth F A` separated out. -/
def IsWeierstrassPointedSubalgebra {F : Type*} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ (weierstrassGapSet A).encard = (g : ENat)

/-- Alpöge's `MilnorWood.IsDisc` (`SharpMordellConjecture.lean` lines 47–50). -/
def FormalIsDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) {A : Subalgebra F F⸨X⸩}
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n : ℤ, v (f.coeff n) ≤ 1

/-- Alpöge's `MilnorWood.HeightLe` (`SharpMordellConjecture.lean` lines 56–60). -/
def FormalHeightLe {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDisc g v.1 ι (μ v)) ∧
    (∀ w : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDisc g w.1 ι (ν w)) ∧
    {w : FinitePlace E | w (ν w) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h

/-- Alpöge's `MilnorWood.IsMarkedDisc` (`SharpMordellConjecture.lean` lines 144–147). -/
def FormalIsMarkedDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) {n : ℕ} {A : Subalgebra F F⸨X⸩}
    (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩),
    f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m : ℤ, v (f.coeff m) ≤ 1) ∧
    ∀ i : Fin n, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1

/-- Alpöge's `MilnorWood.MarkedHeightLe` (`SharpMordellConjecture.lean` lines 154–158). -/
def FormalMarkedHeightLe {F : Type} [Field F] (g : ℕ) {n : ℕ} {A : Subalgebra F F⸨X⸩}
    (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsMarkedDisc g χ v.1 ι (μ v)) ∧
    (∀ w : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsMarkedDisc g χ w.1 ι (ν w)) ∧
    {w : FinitePlace E | w (ν w) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h

/-- Alpöge's `MilnorWood.IsDivisorDisc` (`SharpMordellConjecture.lean` lines 178–181). -/
def FormalIsDivisorDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) {n : ℕ} {A : Subalgebra F F⸨X⸩}
    (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧
    (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩),
    f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m : ℤ, v (f.coeff m) ≤ 1) ∧
    ∀ i : Fin n, v (c.sum fun a e => e * χ i a) ≤ 1

/-- Alpöge's `MilnorWood.DivisorHeightLe` (`SharpMordellConjecture.lean` lines 188–193), which is
invoked directly by the positive-genus clause of `SmoothCurve.Pair.DiscLe` (line 642). -/
def FormalDivisorHeightLe {F : Type} [Field F] (g : ℕ) {A : Subalgebra F F⸨X⸩}
    (I : Ideal A) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (χ : Fin (Module.finrank F (A ⧸ I)) → A →ₐ[F] E)
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDivisorDisc g χ v.1 ι (μ v)) ∧
    (∀ w : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsDivisorDisc g χ w.1 ι (ν w)) ∧
    {w : FinitePlace E | w (ν w) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h

/-! ## 2. Laurent algebra-map helpers, forgetting monotonicity, and character-ideal equivalence -/

theorem algebraMap_laurent_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (r : F) (n : ℤ) :
    (algebraMap F E⸨X⸩ r).coeff n = if n = 0 then algebraMap F E r else 0 := by
  change (HahnSeries.ofPowerSeries ℤ E (algebraMap F (PowerSeries E) r)).coeff n = _
  rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem algebraMap_laurent_self_coeff {F : Type*} [Field F] (r : F) (n : ℤ) :
    (algebraMap F F⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  simpa using algebraMap_laurent_coeff (F := F) (E := F) r n

theorem laurent_smul_eq_algebraMap_mul {E : Type*} [Field E] (c : E) (f : E⸨X⸩) :
    c • f = algebraMap E E⸨X⸩ c * f := by
  have hC : algebraMap E E⸨X⸩ c = HahnSeries.single 0 c := by
    ext m
    rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]
    split_ifs <;> rfl
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, hC, mul_comm (HahnSeries.single 0 c) f,
    HahnSeries.coeff_mul_single_zero, mul_comm]

private theorem finsupp_sum_mem_span_range {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) (c : A →₀ E) :
    (c.sum fun a e => e • ι a) ∈ Submodule.span E (Set.range ι) := by
  rw [Finsupp.sum]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem formalIsMarkedDisc_imp_formalIsDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : FormalIsMarkedDisc g χ v ι μ) :
    FormalIsDisc g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, rfl, hord, hlc, hle, _⟩ := h.2.2 k hk
  exact ⟨_, finsupp_sum_mem_span_range ι c, hord, hlc, hle⟩

theorem formalIsDivisorDisc_imp_formalIsDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] E}
    {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : FormalIsDivisorDisc g χ v ι μ) :
    FormalIsDisc g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, rfl, hord, hlc, hle, _⟩ := h.2.2 k hk
  exact ⟨_, finsupp_sum_mem_span_range ι c, hord, hlc, hle⟩

theorem formalMarkedHeightLe_imp_formalHeightLe {F : Type} [Field F]
    {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {h : ℝ}
    (hM : FormalMarkedHeightLe g χ h) :
    FormalHeightLe g A h := by
  rcases hM with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin, hsum⟩
  refine ⟨E, hFE, hNFE, hAlg, μ, ν, ?_, ?_, hfin, hsum⟩
  · intro v; obtain ⟨ι, hv⟩ := harch v; exact ⟨ι, formalIsMarkedDisc_imp_formalIsDisc hv⟩
  · intro w; obtain ⟨ι, hw⟩ := hnonarch w; exact ⟨ι, formalIsMarkedDisc_imp_formalIsDisc hw⟩

theorem formalDivisorHeightLe_imp_formalHeightLe {F : Type} [Field F]
    {g : ℕ} {A : Subalgebra F F⸨X⸩} {I : Ideal A} {h : ℝ}
    (hD : FormalDivisorHeightLe g I h) :
    FormalHeightLe g A h := by
  rcases hD with ⟨E, hFE, hNFE, hAlg, _, μ, ν, _, _, harch, hnonarch, hfin, hsum⟩
  refine ⟨E, hFE, hNFE, hAlg, μ, ν, ?_, ?_, hfin, hsum⟩
  · intro v; obtain ⟨ι, hv⟩ := harch v; exact ⟨ι, formalIsDivisorDisc_imp_formalIsDisc hv⟩
  · intro w; obtain ⟨ι, hw⟩ := hnonarch w; exact ⟨ι, formalIsDivisorDisc_imp_formalIsDisc hw⟩

/-- Kernel ideal `ker φ ⊂ A` of an `F`-algebra character `φ : A →ₐ[F] F`. -/
noncomputable def characterIdeal {F : Type*} [Field F] {A : Subalgebra F F⸨X⸩}
    (φ : A →ₐ[F] F) : Ideal A :=
  RingHom.ker φ.toRingHom

theorem mem_characterIdeal_iff {F : Type*} [Field F] {A : Subalgebra F F⸨X⸩}
    (φ : A →ₐ[F] F) (a : A) :
    a ∈ characterIdeal φ ↔ φ a = 0 :=
  Iff.rfl

/-- Every `F`-algebra character `φ : A →ₐ[F] F` on a non-constant Laurent subalgebra `A ⊂ F⸨X⸩`
defines a non-zero radical ideal `characterIdeal φ` of codimension `1` (`finrank F (A ⧸ I) = 1`),
satisfying every hypothesis of `MilnorWood.DivisorHeightAt g 1`. -/
theorem characterIdeal_ne_bot_isRadical_finrank_one {F : Type*} [Field F]
    {A : Subalgebra F F⸨X⸩} (φ : A →ₐ[F] F)
    (hnonconst : ∃ u ∈ A, u.order < 0) :
    characterIdeal φ ≠ ⊥ ∧
      (characterIdeal φ).IsRadical ∧
      Module.finrank F (A ⧸ characterIdeal φ) = 1 := by
  have halg_ord : ∀ r : F, (algebraMap F F⸨X⸩ r).order = 0 := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · have heq : algebraMap F F⸨X⸩ r = HahnSeries.single 0 r := by
        ext n
        rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]
        split_ifs <;> rfl
      rw [heq, HahnSeries.order_single hr]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, huA, hu_ord⟩ := hnonconst
    let uA : A := ⟨u, huA⟩
    let wA : A := uA - algebraMap F A (φ uA)
    have hw_mem : wA ∈ characterIdeal φ := by
      rw [mem_characterIdeal_iff, map_sub, AlgHom.commutes]
      simp
    have hw_ne : wA ≠ 0 := by
      intro h0
      have hval : uA.1 = (algebraMap F A (φ uA)).1 :=
        sub_eq_zero.mp (congrArg Subtype.val h0)
      have hord_eq : u.order = (algebraMap F F⸨X⸩ (φ uA)).order := congrArg HahnSeries.order hval
      rw [halg_ord] at hord_eq
      omega
    intro hbot
    rw [hbot, Ideal.mem_bot] at hw_mem
    exact hw_ne hw_mem
  · intro x hx
    rcases hx with ⟨m, hm⟩
    rw [mem_characterIdeal_iff] at hm ⊢
    rw [map_pow] at hm
    exact eq_zero_of_pow_eq_zero hm
  · have hker_lift : ∀ a ∈ characterIdeal φ, φ.toRingHom a = 0 :=
      fun a h => (mem_characterIdeal_iff φ a).mp h
    let liftMap : (A ⧸ characterIdeal φ) →ₗ[F] F :=
      { toFun := fun q => Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift q
        map_add' := fun x y =>
          (Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift).map_add x y
        map_smul' := fun r x => by
          induction x using Quotient.inductionOn' with
          | h a =>
              change Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift
                  (Ideal.Quotient.mk (characterIdeal φ) (r • a)) =
                r * Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift
                  (Ideal.Quotient.mk (characterIdeal φ) a)
              rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
              change φ (r • a) = r * φ a
              rw [Algebra.smul_def, map_mul, φ.commutes, Algebra.algebraMap_self_apply] }
    have hbij : Function.Bijective liftMap := by
      refine ⟨?_, fun r => ?_⟩
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn' with
        | h a₁ =>
          induction q₂ using Quotient.inductionOn' with
          | h a₂ =>
            change Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift
                (Ideal.Quotient.mk (characterIdeal φ) a₁) =
              Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift
                (Ideal.Quotient.mk (characterIdeal φ) a₂) at hq
            rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hq
            change Ideal.Quotient.mk (characterIdeal φ) a₁ =
              Ideal.Quotient.mk (characterIdeal φ) a₂
            rw [Ideal.Quotient.eq]
            change φ (a₁ - a₂) = 0
            change φ a₁ = φ a₂ at hq
            rw [map_sub, hq, sub_self]
      · refine ⟨Ideal.Quotient.mk (characterIdeal φ) (algebraMap F A r), ?_⟩
        change Ideal.Quotient.lift (characterIdeal φ) φ.toRingHom hker_lift
          (Ideal.Quotient.mk (characterIdeal φ) (algebraMap F A r)) = r
        rw [Ideal.Quotient.lift_mk]
        exact φ.commutes r
    let e : (A ⧸ characterIdeal φ) ≃ₗ[F] F := LinearEquiv.ofBijective liftMap hbij
    rw [e.finrank_eq, Module.finrank_self]

private theorem divisorDisc_to_markedDisc_witness
    {F : Type} [Field F] (g : ℕ) {A : Subalgebra F F⸨X⸩}
    (φ : A →ₐ[F] F) (hdim : Module.finrank F (A ⧸ characterIdeal φ) = 1)
    (E : Type) [Field E] [Algebra F E]
    (χ : Fin (Module.finrank F (A ⧸ characterIdeal φ)) → A →ₐ[F] E)
    (hker : ∀ i, ∀ f ∈ characterIdeal φ, χ i f = 0)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
    (hd : FormalIsDivisorDisc g χ v ι μ) :
    FormalIsMarkedDisc g ![φ] v ι μ := by
  let i₀ : Fin (Module.finrank F (A ⧸ characterIdeal φ)) := (finCongr hdim).symm 0
  have hχ_eq : ∀ a : A, χ i₀ a = algebraMap F E (φ a) := by
    intro a
    have hmem : a - algebraMap F A (φ a) ∈ characterIdeal φ := by
      rw [mem_characterIdeal_iff, map_sub, AlgHom.commutes]; simp
    have hzero : χ i₀ (a - algebraMap F A (φ a)) = 0 := hker i₀ _ hmem
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at hzero
    exact hzero
  refine ⟨hd.1, hd.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, hord, hlc, hle, heval⟩ := hd.2.2 k hk
  refine ⟨c, f, hf, hord, hlc, hle, fun j => ?_⟩
  fin_cases j
  have hsum_eq : (c.sum fun a e => e * algebraMap F E (φ a)) =
      (c.sum fun a e => e * χ i₀ a) := by
    refine Finsupp.sum_congr fun a _ => ?_
    rw [hχ_eq a]
  simpa [hsum_eq] using heval i₀

private theorem markedHeight_to_divisorHeight_witness
    {F : Type} [Field F] (g : ℕ) {A : Subalgebra F F⸨X⸩}
    (φ : A →ₐ[F] F) (hdim : Module.finrank F (A ⧸ characterIdeal φ) = 1) {h : ℝ}
    (E : Type) [Field E] [NumberField E] [Algebra F E]
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E)
    (harch : ∀ v : InfinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsMarkedDisc g ![φ] v.1 ι (μ v))
    (hnonarch : ∀ w : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, FormalIsMarkedDisc g ![φ] w.1 ι (ν w))
    (hfin : {w : FinitePlace E | w (ν w) ≠ 1}.Finite)
    (hsum : -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h) :
    FormalDivisorHeightLe g (characterIdeal φ) h := by
  let eFin : Fin (Module.finrank F (A ⧸ characterIdeal φ)) ≃ Fin 1 := finCongr hdim
  let χ₀ : A →ₐ[F] E := (Algebra.ofId F E).comp φ
  let χ : Fin (Module.finrank F (A ⧸ characterIdeal φ)) → A →ₐ[F] E := fun _ => χ₀
  have hinj : Function.Injective χ := fun i₁ i₂ _ =>
    eFin.injective (Subsingleton.elim (eFin i₁) (eFin i₂))
  have hker : ∀ i, ∀ f ∈ characterIdeal φ, χ i f = 0 := by
    intro _ f hf
    change algebraMap F E (φ f) = 0
    rw [(mem_characterIdeal_iff φ f).mp hf, map_zero]
  refine ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, hinj, hker, ?_, ?_, hfin, hsum⟩
  · intro v
    obtain ⟨ι, hμ, hlead, hspan⟩ := harch v
    refine ⟨ι, hμ, hlead, fun k hk => ?_⟩
    obtain ⟨c, f, hf, hord, hlc, hle, heval⟩ := hspan k hk
    exact ⟨c, f, hf, hord, hlc, hle, fun _ => heval 0⟩
  · intro w
    obtain ⟨ι, hν, hlead, hspan⟩ := hnonarch w
    refine ⟨ι, hν, hlead, fun k hk => ?_⟩
    obtain ⟨c, f, hf, hord, hlc, hle, heval⟩ := hspan k hk
    exact ⟨c, f, hf, hord, hlc, hle, fun _ => heval 0⟩

/-- **Exact Equivalence between `FormalDivisorHeightLe` and `FormalMarkedHeightLe` at `F`-Rational Points**:
for every `F`-algebra character `φ : A →ₐ[F] F` on any non-constant `A ⊂ F⸨X⸩` and every `h : ℝ`,
`FormalDivisorHeightLe g (characterIdeal φ) h ↔ FormalMarkedHeightLe g ![φ] h`. -/
theorem formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe
    {F : Type} [Field F] (g : ℕ) {A : Subalgebra F F⸨X⸩}
    (φ : A →ₐ[F] F) (hnonconst : ∃ u ∈ A, u.order < 0) (h : ℝ) :
    FormalDivisorHeightLe g (characterIdeal φ) h ↔ FormalMarkedHeightLe g ![φ] h := by
  obtain ⟨_, _, hdim⟩ := characterIdeal_ne_bot_isRadical_finrank_one φ hnonconst
  constructor
  · rintro ⟨E, hFE, hNFE, hAlg, χ, μ, ν, _, hker, harch, hnonarch, hfin, hsum⟩
    refine ⟨E, hFE, hNFE, hAlg, μ, ν, ?_, ?_, hfin, hsum⟩
    · intro v
      obtain ⟨ι, hv⟩ := harch v
      exact ⟨ι, @divisorDisc_to_markedDisc_witness F _ g A φ hdim E hFE hAlg χ hker v.1 ι (μ v) hv⟩
    · intro w
      obtain ⟨ι, hw⟩ := hnonarch w
      exact ⟨ι, @divisorDisc_to_markedDisc_witness F _ g A φ hdim E hFE hAlg χ hker w.1 ι (ν w) hw⟩
  · rintro ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin, hsum⟩
    exact @markedHeight_to_divisorHeight_witness F _ g A φ hdim h E hFE hNFE hAlg μ ν
      harch hnonarch hfin hsum

/-! ## 3. All-genus (`g ≥ 1`) odd-degree hyperelliptic Picard formal-disc subalgebras -/

section HyperellipticPicard

variable {F : Type*} [Field F]

/-- Monic degree-`(2g + 1)` hyperelliptic right-hand polynomial
`X^(2g+1) + ∑_{j : Fin (2g+1)} a_j X^j ∈ F[X]`. -/
noncomputable def hyperellipticPoly (g : ℕ) (a : Fin (2 * g + 1) → F) : F[X] :=
  Polynomial.X ^ (2 * g + 1) +
    ∑ j : Fin (2 * g + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

/-- Contracting Picard operator `S ↦ X^2 (1 + ∑_{j < 2g+1} a_j S^(2g + 1 - j))` in `PowerSeries F`. -/
noncomputable def hypStep (g : ℕ) (a : Fin (2 * g + 1) → F) (S : PowerSeries F) : PowerSeries F :=
  PowerSeries.X ^ 2 *
    (1 + ∑ j : Fin (2 * g + 1),
      algebraMap F (PowerSeries F) (a j) * S ^ (2 * g + 1 - (j : ℕ)))

noncomputable def hypIter (g : ℕ) (a : Fin (2 * g + 1) → F) : ℕ → PowerSeries F
  | 0 => 0
  | k + 1 => hypStep g a (hypIter g a k)

private theorem ps_coeff_pow_congr_le {A B : PowerSeries F} {N : ℕ}
    (h : ∀ i ≤ N, PowerSeries.coeff i A = PowerSeries.coeff i B) :
    ∀ (m : ℕ) (i : ℕ), i ≤ N → PowerSeries.coeff i (A ^ m) = PowerSeries.coeff i (B ^ m)
  | 0, _, _ => rfl
  | m + 1, i, hi => by
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_eq : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ps_coeff_pow_congr_le h m p.1 (by omega), h p.2 (by omega)]

private theorem hypStep_congr_lt (g : ℕ) (a : Fin (2 * g + 1) → F) {A B : PowerSeries F} {N : ℕ}
    (h : ∀ i ≤ N, PowerSeries.coeff i A = PowerSeries.coeff i B) :
    ∀ d ≤ N + 2, PowerSeries.coeff d (hypStep g a A) = PowerSeries.coeff d (hypStep g a B) := by
  intro d hd
  unfold hypStep
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h2
  · have hsub : d - 2 ≤ N := by omega
    simp only [map_add, map_sum, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ps_coeff_pow_congr_le h (2 * g + 1 - (j : ℕ)) (d - 2) hsub]
  · rfl

private theorem hypIter_stabilize (g : ℕ) (a : Fin (2 * g + 1) → F) :
    ∀ (k m d : ℕ), d ≤ k →
      PowerSeries.coeff d (hypIter g a (k + m)) = PowerSeries.coeff d (hypIter g a k)
  | 0, 0, _, _ => rfl
  | 0, m + 1, d, hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      unfold hypIter hypStep
      rw [PowerSeries.coeff_X_pow_mul', map_zero]
      simp
  | k + 1, m, d, hd => by
      have ih : ∀ i ≤ k,
          PowerSeries.coeff i (hypIter g a (k + m)) = PowerSeries.coeff i (hypIter g a k) :=
        fun i hi => hypIter_stabilize g a k m i hi
      simpa [hypIter, Nat.succ_add] using hypStep_congr_lt g a ih d (by omega)

noncomputable def hypInvXPowerSeries (g : ℕ) (a : Fin (2 * g + 1) → F) : PowerSeries F :=
  PowerSeries.mk fun d => PowerSeries.coeff d (hypIter g a (d + 1))

theorem hypInvXPowerSeries_fixedPoint (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hypInvXPowerSeries g a = hypStep g a (hypInvXPowerSeries g a) := by
  ext d
  have hmk : ∀ i, PowerSeries.coeff i (hypInvXPowerSeries g a) =
      PowerSeries.coeff i (hypIter g a (i + 1)) :=
    fun i => PowerSeries.coeff_mk i _
  rw [hmk d]
  have hag : ∀ i ≤ d,
      PowerSeries.coeff i (hypInvXPowerSeries g a) =
        PowerSeries.coeff i (hypIter g a (d + 1)) := by
    intro i hi
    rw [hmk i]
    have h := hypIter_stabilize g a (i + 1) (d - i) i (by omega)
    have hadd : i + 1 + (d - i) = d + 1 := by omega
    rw [hadd] at h
    exact h.symm
  rw [hypStep_congr_lt g a hag d (by omega)]
  simpa [hypIter] using (hypIter_stabilize g a (d + 1) 1 d (by omega)).symm

/-- Formal Laurent parameter `t = X ∈ F⸨X⸩`. -/
noncomputable def hypUniformizer (F : Type*) [Field F] : F⸨X⸩ :=
  HahnSeries.single 1 (1 : F)

noncomputable def hypInvX (g : ℕ) (a : Fin (2 * g + 1) → F) : F⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ F (hypInvXPowerSeries g a)

theorem hypInvX_fixedPoint (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hypInvX g a =
      (hypUniformizer F) ^ 2 *
        (1 + ∑ j : Fin (2 * g + 1),
          algebraMap F F⸨X⸩ (a j) * (hypInvX g a) ^ (2 * g + 1 - (j : ℕ))) := by
  have hfp := congrArg (HahnSeries.ofPowerSeries ℤ F) (hypInvXPowerSeries_fixedPoint g a)
  unfold hypInvX hypUniformizer
  have hX : HahnSeries.ofPowerSeries ℤ F PowerSeries.X = HahnSeries.single 1 (1 : F) :=
    HahnSeries.ofPowerSeries_X
  unfold hypStep at hfp
  simp only [map_mul, map_add, map_one, map_pow, map_sum, hX] at hfp
  exact hfp

theorem hypInvX_order_and_leadingCoeff (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hypInvX g a ≠ 0 ∧ (hypInvX g a).order = 2 ∧ (hypInvX g a).leadingCoeff = 1 := by
  let uPS : PowerSeries F :=
    1 + ∑ j : Fin (2 * g + 1),
      algebraMap F (PowerSeries F) (a j) * (hypInvXPowerSeries g a) ^ (2 * g + 1 - (j : ℕ))
  have hs_c0 : PowerSeries.constantCoeff (hypInvXPowerSeries g a) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hypInvXPowerSeries_fixedPoint]
    unfold hypStep
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have hu_c0 : PowerSeries.constantCoeff uPS = 1 := by
    dsimp [uPS]
    rw [map_add, map_one, map_sum]
    have hsum0 : (∑ x : Fin (2 * g + 1),
        PowerSeries.constantCoeff
          (PowerSeries.C (a x) *
            (hypInvXPowerSeries g a) ^ (2 * g + 1 - (x : ℕ)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpos : 2 * g + 1 - (j : ℕ) ≠ 0 := by have := j.2; omega
      rw [map_mul, map_pow, hs_c0, zero_pow hpos, mul_zero]
    rw [hsum0, add_zero]
  let uL : F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F uPS
  have huL_eq : hypInvX g a = (hypUniformizer F) ^ 2 * uL := by
    have hfp := hypInvX_fixedPoint g a
    have hmap : uL = 1 + ∑ j : Fin (2 * g + 1),
        algebraMap F F⸨X⸩ (a j) * (hypInvX g a) ^ (2 * g + 1 - (j : ℕ)) := by
      dsimp [uL, uPS, hypInvX]
      simp only [map_add, map_one, map_sum, map_mul, map_pow]
      rfl
    rwa [← hmap] at hfp
  have huL_c0 : uL.coeff 0 = 1 := by
    change (HahnSeries.ofPowerSeries ℤ F uPS).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, hu_c0]
  have huL_neg : ∀ n < (0 : ℤ), uL.coeff n = 0 := by
    intro n hn
    dsimp [uL, HahnSeries.ofPowerSeries]
    exact HahnSeries.embDomain_of_notMem_range (by
      rintro ⟨k, hk⟩
      change (k : ℤ) = n at hk
      omega)
  have huL_ord : uL.order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (huL_c0 ▸ one_ne_zero)
    · by_contra hlt
      push Not at hlt
      have huL_ne : uL ≠ 0 := fun h0 => one_ne_zero (by rw [← huL_c0, h0]; rfl)
      exact huL_ne (HahnSeries.coeff_order_eq_zero.mp (huL_neg _ hlt))
  have huL_lc : uL.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, huL_ord, huL_c0]
  have ht2_eq : (hypUniformizer F) ^ 2 = HahnSeries.single 2 (1 : F) := by
    unfold hypUniformizer
    rw [pow_two, HahnSeries.single_mul_single, one_mul]
    norm_num
  have ht2_ord : ((hypUniformizer F) ^ 2).order = 2 := by
    rw [ht2_eq, HahnSeries.order_single one_ne_zero]
  have ht2_lc : ((hypUniformizer F) ^ 2).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ht2_ord, ht2_eq, HahnSeries.coeff_single_same]
  rw [huL_eq]
  have hlc : ((hypUniformizer F) ^ 2 * uL).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_mul, ht2_lc, huL_lc, mul_one]
  refine ⟨HahnSeries.leadingCoeff_ne_zero.mp (by rw [hlc]; exact one_ne_zero), ?_, hlc⟩
  rw [HahnSeries.order_mul_of_ne_zero (by rw [ht2_lc, huL_lc, mul_one]; exact one_ne_zero),
    ht2_ord, huL_ord, add_zero]

/-- Formal-disc hyperelliptic `x`-coordinate `x_hyp = s⁻¹ ∈ F⸨X⸩` (`order = -2`, `lc = 1`). -/
noncomputable def hyperellipticX (g : ℕ) (a : Fin (2 * g + 1) → F) : F⸨X⸩ :=
  (hypInvX g a)⁻¹

/-- Formal-disc hyperelliptic `y`-coordinate `y_hyp = t⁻¹ s^{-g} ∈ F⸨X⸩`
(`order = -(2g + 1)`, `lc = 1`). -/
noncomputable def hyperellipticY (g : ℕ) (a : Fin (2 * g + 1) → F) : F⸨X⸩ :=
  (hypUniformizer F)⁻¹ * ((hypInvX g a)⁻¹) ^ g

theorem hyperellipticX_order_and_leadingCoeff (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hyperellipticX g a ≠ 0 ∧ (hyperellipticX g a).order = -2 ∧
      (hyperellipticX g a).leadingCoeff = 1 := by
  obtain ⟨hs_ne, hs_ord, hs_lc⟩ := hypInvX_order_and_leadingCoeff g a
  have hx_ne : hyperellipticX g a ≠ 0 := inv_ne_zero hs_ne
  have hmul : hypInvX g a * hyperellipticX g a = 1 := mul_inv_cancel₀ hs_ne
  have hlc : (hyperellipticX g a).leadingCoeff = 1 := by
    have h1 := congrArg HahnSeries.leadingCoeff hmul
    rw [HahnSeries.leadingCoeff_mul, hs_lc, one_mul, HahnSeries.leadingCoeff_one] at h1
    exact h1
  have hord : (hyperellipticX g a).order = -2 := by
    have h1 := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul_of_ne_zero (by rw [hs_lc, hlc, mul_one]; exact one_ne_zero),
      hs_ord, HahnSeries.order_one] at h1
    omega
  exact ⟨hx_ne, hord, hlc⟩

theorem hyperellipticY_order_and_leadingCoeff (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hyperellipticY g a ≠ 0 ∧ (hyperellipticY g a).order = -((2 * g + 1 : ℕ) : ℤ) ∧
      (hyperellipticY g a).leadingCoeff = 1 := by
  obtain ⟨hx_ne, hx_ord, hx_lc⟩ := hyperellipticX_order_and_leadingCoeff g a
  have ht_ne : hypUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ht_ord : (hypUniformizer F).order = 1 := HahnSeries.order_single one_ne_zero
  have ht_lc : (hypUniformizer F).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ht_ord]
    unfold hypUniformizer
    exact HahnSeries.coeff_single_same 1 (1 : F)
  have hti_ne : (hypUniformizer F)⁻¹ ≠ 0 := inv_ne_zero ht_ne
  have htmul : hypUniformizer F * (hypUniformizer F)⁻¹ = 1 := mul_inv_cancel₀ ht_ne
  have hti_lc : ((hypUniformizer F)⁻¹).leadingCoeff = 1 := by
    have h1 := congrArg HahnSeries.leadingCoeff htmul
    rw [HahnSeries.leadingCoeff_mul, ht_lc, one_mul, HahnSeries.leadingCoeff_one] at h1
    exact h1
  have hti_ord : ((hypUniformizer F)⁻¹).order = -1 := by
    have h1 := congrArg HahnSeries.order htmul
    rw [HahnSeries.order_mul_of_ne_zero (by rw [ht_lc, hti_lc, mul_one]; exact one_ne_zero),
      ht_ord, HahnSeries.order_one] at h1
    omega
  have hxpow : ∀ m : ℕ,
      ((hyperellipticX g a) ^ m).order = -(2 * (m : ℤ)) ∧
        ((hyperellipticX g a) ^ m).leadingCoeff = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        refine ⟨?_, ?_⟩
        · rw [HahnSeries.order_mul_of_ne_zero (by rw [ih.2, hx_lc, mul_one]; exact one_ne_zero),
            ih.1, hx_ord]
          push_cast; ring
        · rw [HahnSeries.leadingCoeff_mul, ih.2, hx_lc, mul_one]
  have hy_eq : hyperellipticY g a = (hypUniformizer F)⁻¹ * (hyperellipticX g a) ^ g := rfl
  rw [hy_eq]
  refine ⟨mul_ne_zero hti_ne (pow_ne_zero g hx_ne), ?_, ?_⟩
  · rw [HahnSeries.order_mul_of_ne_zero (by rw [hti_lc, (hxpow g).2, mul_one]; exact one_ne_zero),
      hti_ord, (hxpow g).1]
    push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hti_lc, (hxpow g).2, mul_one]

/-- `(hyperellipticX g a, hyperellipticY g a)` solves the odd-degree hyperelliptic Weierstrass
equation `y^2 = P(x)` in `F⸨X⸩` for **every** genus `g ≥ 0`. -/
theorem hyperellipticY_sq_eq (g : ℕ) (a : Fin (2 * g + 1) → F) :
    (hyperellipticY g a) ^ 2 =
      Polynomial.aeval (hyperellipticX g a) (hyperellipticPoly g a) := by
  obtain ⟨hs_ne, _, _⟩ := hypInvX_order_and_leadingCoeff g a
  have ht_ne : hypUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hfp := hypInvX_fixedPoint g a
  unfold hyperellipticY hyperellipticX hyperellipticPoly
  simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hts : hypUniformizer F * (hypUniformizer F)⁻¹ = 1 := mul_inv_cancel₀ ht_ne
  have hss : hypInvX g a * (hypInvX g a)⁻¹ = 1 := mul_inv_cancel₀ hs_ne
  have hfac_ne : (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht_ne) (pow_ne_zero (2 * g + 1) hs_ne)
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left hfac_ne
  have hlhs : (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) *
      ((hypUniformizer F)⁻¹ * ((hypInvX g a)⁻¹) ^ g) ^ 2 = hypInvX g a := by
    have hpow2g : (hypInvX g a) ^ (2 * g + 1) = (hypInvX g a) ^ (2 * g) * hypInvX g a := by
      rw [pow_succ]
    have hinv2g : (((hypInvX g a)⁻¹) ^ g) ^ 2 = ((hypInvX g a)⁻¹) ^ (2 * g) := by
      rw [← pow_mul, mul_comm]
    calc
      (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) *
          ((hypUniformizer F)⁻¹ * ((hypInvX g a)⁻¹) ^ g) ^ 2
          = (hypUniformizer F * (hypUniformizer F)⁻¹) ^ 2 *
              ((hypInvX g a) ^ (2 * g) * (((hypInvX g a)⁻¹) ^ g) ^ 2) * hypInvX g a := by
            rw [hpow2g]; ring
      _ = (hypUniformizer F * (hypUniformizer F)⁻¹) ^ 2 *
            (hypInvX g a * (hypInvX g a)⁻¹) ^ (2 * g) * hypInvX g a := by
            rw [hinv2g, ← mul_pow]
      _ = hypInvX g a := by rw [hts, hss]; ring
  have hrhs1 : (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) *
      ((hypInvX g a)⁻¹) ^ (2 * g + 1) = (hypUniformizer F) ^ 2 := by
    rw [mul_assoc, ← mul_pow, hss, one_pow, mul_one]
  have hrhs_sum : (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) *
      (∑ x : Fin (2 * g + 1), algebraMap F F⸨X⸩ (a x) * ((hypInvX g a)⁻¹) ^ (x : ℕ)) =
      (hypUniformizer F) ^ 2 *
        (∑ x : Fin (2 * g + 1),
          algebraMap F F⸨X⸩ (a x) * (hypInvX g a) ^ (2 * g + 1 - (x : ℕ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow_split : (hypInvX g a) ^ (2 * g + 1) =
        (hypInvX g a) ^ (2 * g + 1 - (j : ℕ)) * (hypInvX g a) ^ (j : ℕ) := by
      rw [← pow_add]
      congr 1
      have := j.2
      omega
    calc
      (hypUniformizer F) ^ 2 * (hypInvX g a) ^ (2 * g + 1) *
          (algebraMap F F⸨X⸩ (a j) * ((hypInvX g a)⁻¹) ^ (j : ℕ))
          = (hypUniformizer F) ^ 2 *
              (algebraMap F F⸨X⸩ (a j) * (hypInvX g a) ^ (2 * g + 1 - (j : ℕ)) *
                ((hypInvX g a) ^ (j : ℕ) * ((hypInvX g a)⁻¹) ^ (j : ℕ))) := by
            rw [hpow_split]; ring
      _ = (hypUniformizer F) ^ 2 *
            (algebraMap F F⸨X⸩ (a j) * (hypInvX g a) ^ (2 * g + 1 - (j : ℕ))) := by
            rw [← mul_pow, hss, one_pow, mul_one]
  rw [mul_sub, mul_add, hlhs, hrhs1, hrhs_sum]
  conv_lhs =>
    enter [1]
    rw [hfp]
  ring

/-- The formal-disc odd-degree hyperelliptic subalgebra
`A_{g, a} = {P(x_hyp) + Q(x_hyp) y_hyp | P, Q ∈ F[X]} ⊂ F⸨X⸩` of genus `g`. -/
noncomputable def hyperellipticSubalgebra (g : ℕ) (a : Fin (2 * g + 1) → F) :
    Subalgebra F F⸨X⸩ where
  carrier := {f : F⸨X⸩ | ∃ P Q : F[X],
    f = Polynomial.aeval (hyperellipticX g a) P +
      Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a}
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    obtain ⟨P₁, Q₁, rfl⟩ := hf₁
    obtain ⟨P₂, Q₂, rfl⟩ := hf₂
    refine ⟨P₁ * P₂ + Q₁ * Q₂ * hyperellipticPoly g a, P₁ * Q₂ + Q₁ * P₂, ?_⟩
    simp only [map_add, map_mul]
    rw [← hyperellipticY_sq_eq g a]
    ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    obtain ⟨P₁, Q₁, rfl⟩ := hf₁
    obtain ⟨P₂, Q₂, rfl⟩ := hf₂
    refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
    simp only [map_add]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' r := ⟨Polynomial.C r, 0, by simp⟩

theorem hyperellipticX_mem (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hyperellipticX g a ∈ hyperellipticSubalgebra g a :=
  ⟨Polynomial.X, 0, by simp⟩

theorem hyperellipticY_mem (g : ℕ) (a : Fin (2 * g + 1) → F) :
    hyperellipticY g a ∈ hyperellipticSubalgebra g a :=
  ⟨0, 1, by simp⟩

theorem order_add_of_order_lt {K : Type*} [Field K] {u w : K⸨X⸩}
    (hu : u ≠ 0) (hlt : u.order < w.order) :
    u + w ≠ 0 ∧ (u + w).order = u.order ∧ (u + w).leadingCoeff = u.leadingCoeff := by
  have hu_c : u.coeff u.order ≠ 0 := fun h0 => hu (HahnSeries.coeff_order_eq_zero.mp h0)
  have hw_c : w.coeff u.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hsum_c : (u + w).coeff u.order = u.coeff u.order := by
    rw [HahnSeries.coeff_add, hw_c, add_zero]
  have hsum_ne : u + w ≠ 0 := by
    rintro h0; rw [h0] at hsum_c; exact hu_c hsum_c.symm
  have hord : (u + w).order = u.order := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hsum_c ▸ hu_c)
    · by_contra hgt
      push Not at hgt
      have h1 : u.coeff (u + w).order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hgt
      have h2 : w.coeff (u + w).order = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (lt_trans hgt hlt)
      have h3 : (u + w).coeff (u + w).order = 0 := by
        rw [HahnSeries.coeff_add, h1, h2, add_zero]
      exact hsum_ne (HahnSeries.coeff_order_eq_zero.mp h3)
  refine ⟨hsum_ne, hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord, hsum_c, ← HahnSeries.leadingCoeff_eq]

theorem aeval_order_neg_two {E : Type*} [Field E] {X₁ : E⸨X⸩}
    (hX_ord : X₁.order = -2) {P : E[X]} (hP : P ≠ 0) :
    Polynomial.aeval X₁ P ≠ 0 ∧
      (Polynomial.aeval X₁ P).order = -(2 * (P.natDegree : ℤ)) ∧
      (Polynomial.aeval X₁ P).leadingCoeff = P.leadingCoeff * X₁.leadingCoeff ^ P.natDegree := by
  have hX_lc : X₁.leadingCoeff ≠ 0 := by
    have hX_ne : X₁ ≠ 0 := by rintro rfl; simp at hX_ord
    exact HahnSeries.leadingCoeff_ne_zero.mpr hX_ne
  have hpow : ∀ d : ℕ,
      (X₁ ^ d).order = -(2 * (d : ℤ)) ∧ (X₁ ^ d).leadingCoeff = X₁.leadingCoeff ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_⟩
        · rw [HahnSeries.order_mul_of_ne_zero (by rw [ih.2]; exact mul_ne_zero (pow_ne_zero d hX_lc) hX_lc),
            ih.1, hX_ord]
          push_cast; ring
        · rw [HahnSeries.leadingCoeff_mul, ih.2]
  have hmain : ∀ n : ℕ, ∀ Q : E[X], Q.natDegree ≤ n → Q ≠ 0 →
      Polynomial.aeval X₁ Q ≠ 0 ∧
        (Polynomial.aeval X₁ Q).order = -(2 * (Q.natDegree : ℤ)) ∧
        (Polynomial.aeval X₁ Q).leadingCoeff =
          Q.leadingCoeff * X₁.leadingCoeff ^ Q.natDegree := by
    intro n
    induction n with
    | zero =>
        intro Q hQdeg hQne
        have hd0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQdeg
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
        have hc : c ≠ 0 := fun h0 => hQne (by simp [h0])
        have hCa_eq : algebraMap E E⸨X⸩ c = HahnSeries.single 0 c := by
          ext k; rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]; split_ifs <;> rfl
        have hCa_ord : (algebraMap E E⸨X⸩ c).order = 0 := by
          rw [hCa_eq, HahnSeries.order_single hc]
        have hCa_lc : (algebraMap E E⸨X⸩ c).leadingCoeff = c := by
          rw [HahnSeries.leadingCoeff_eq, hCa_ord, hCa_eq, HahnSeries.coeff_single_same]
        simp only [Polynomial.aeval_C, Polynomial.natDegree_C, Nat.cast_zero, mul_zero,
          neg_zero, pow_zero, mul_one, Polynomial.leadingCoeff_C]
        exact ⟨HahnSeries.leadingCoeff_ne_zero.mp (by rw [hCa_lc]; exact hc), hCa_ord, hCa_lc⟩
    | succ n ih =>
        intro Q hQdeg hQne
        by_cases hle : Q.natDegree ≤ n
        · exact ih Q hle hQne
        · have hd : Q.natDegree = n + 1 := by omega
          let a₀ := Q.leadingCoeff
          have ha : a₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
          let M : E[X] := Polynomial.C a₀ * Polynomial.X ^ (n + 1)
          let R : E[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i
          have hQ_split : Q = M + R := by
            have hsum := Q.as_sum_range_C_mul_X_pow' (by omega : Q.natDegree < n + 2)
            rw [Finset.sum_range_succ] at hsum
            have hcd : Q.coeff (n + 1) = a₀ := by dsimp [a₀]; rw [← hd, Polynomial.coeff_natDegree]
            rw [hcd] at hsum
            dsimp [M, R]; rw [add_comm]; exact hsum
          have hR_deg : R.natDegree ≤ n := by
            dsimp [R]
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le n, fun i hi => ?_⟩
            rw [Finset.mem_range] at hi
            exact (Polynomial.natDegree_C_mul_X_pow_le (Q.coeff i) i).trans (by omega)
          have hCa_eq : algebraMap E E⸨X⸩ a₀ = HahnSeries.single 0 a₀ := by
            ext k; rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]; split_ifs <;> rfl
          have hCa_ord : (algebraMap E E⸨X⸩ a₀).order = 0 := by
            rw [hCa_eq, HahnSeries.order_single ha]
          have hCa_lc : (algebraMap E E⸨X⸩ a₀).leadingCoeff = a₀ := by
            rw [HahnSeries.leadingCoeff_eq, hCa_ord, hCa_eq, HahnSeries.coeff_single_same]
          have hM_eval : Polynomial.aeval X₁ M = algebraMap E E⸨X⸩ a₀ * X₁ ^ (n + 1) := by
            dsimp [M]; simp [map_mul, map_pow]
          have hM_ord : (Polynomial.aeval X₁ M).order = -(2 * ((n + 1 : ℕ) : ℤ)) := by
            rw [hM_eval,
              HahnSeries.order_mul_of_ne_zero
                (by rw [hCa_lc, (hpow (n + 1)).2]; exact mul_ne_zero ha (pow_ne_zero (n + 1) hX_lc)),
              hCa_ord, (hpow (n + 1)).1, zero_add]
          have hM_lc : (Polynomial.aeval X₁ M).leadingCoeff = a₀ * X₁.leadingCoeff ^ (n + 1) := by
            rw [hM_eval, HahnSeries.leadingCoeff_mul, hCa_lc, (hpow (n + 1)).2]
          have hM_ne : Polynomial.aeval X₁ M ≠ 0 :=
            HahnSeries.leadingCoeff_ne_zero.mp
              (by rw [hM_lc]; exact mul_ne_zero ha (pow_ne_zero (n + 1) hX_lc))
          by_cases hR : R = 0
          · have hQM : Polynomial.aeval X₁ Q = Polynomial.aeval X₁ M := by
              rw [hQ_split, hR, add_zero]
            rw [hQM, hd]
            exact ⟨hM_ne, hM_ord, hM_lc⟩
          · obtain ⟨_, hR_ord, _⟩ := ih R hR_deg hR
            have hlt_ord : (Polynomial.aeval X₁ M).order < (Polynomial.aeval X₁ R).order := by
              rw [hM_ord, hR_ord]; omega
            obtain ⟨hsum_ne, hsum_ord, hsum_lc⟩ := order_add_of_order_lt hM_ne hlt_ord
            have hQ_eval : Polynomial.aeval X₁ Q =
                Polynomial.aeval X₁ M + Polynomial.aeval X₁ R := by
              rw [hQ_split, map_add]
            rw [hQ_eval, hd]
            exact ⟨hsum_ne, hsum_ord.trans hM_ord, hsum_lc.trans hM_lc⟩
  exact hmain P.natDegree P le_rfl hP

/-- **Even/Odd Pole-Order Uniqueness**: for any Laurent pair `(X₁, Y₁)` with `X₁.order = -2` and
`Y₁.order = -(2g + 1)`, `P(X₁) + Q(X₁) Y₁ = 0 ↔ P = 0 ∧ Q = 0`. -/
theorem even_odd_laurent_representation_eq_zero_iff {E : Type*} [Field E]
    {g : ℕ} {X₁ Y₁ : E⸨X⸩}
    (hX_ord : X₁.order = -2) (hY_ord : Y₁.order = -((2 * g + 1 : ℕ) : ℤ))
    (P Q : E[X]) :
    Polynomial.aeval X₁ P + Polynomial.aeval X₁ Q * Y₁ = 0 ↔ P = 0 ∧ Q = 0 := by
  have hY_ne : Y₁ ≠ 0 := by
    rintro rfl
    rw [HahnSeries.order_zero] at hY_ord
    omega
  constructor
  · intro hsum
    by_contra hnot
    have hPQ : P ≠ 0 ∨ Q ≠ 0 := by
      by_cases hP : P = 0
      · exact Or.inr (fun hQ => hnot ⟨hP, hQ⟩)
      · exact Or.inl hP
    rcases hPQ with hP | hQ
    · obtain ⟨hPe_ne, hPe_ord, _⟩ := aeval_order_neg_two hX_ord hP
      by_cases hQ0 : Q = 0
      · rw [hQ0, map_zero, zero_mul, add_zero] at hsum
        exact hPe_ne hsum
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hX_ord hQ0
        have hQY_ord : (Polynomial.aeval X₁ Q * Y₁).order =
            -(2 * (Q.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
                (HahnSeries.leadingCoeff_ne_zero.mpr hY_ne)),
            hQe_ord, hY_ord]
          ring
        have heq_neg : Polynomial.aeval X₁ P = -(Polynomial.aeval X₁ Q * Y₁) :=
          eq_neg_of_add_eq_zero_left hsum
        have hord_eq := congrArg HahnSeries.order heq_neg
        rw [HahnSeries.order_neg, hPe_ord, hQY_ord] at hord_eq
        omega
    · by_cases hP0 : P = 0
      · obtain ⟨hQe_ne, _, _⟩ := aeval_order_neg_two hX_ord hQ
        rw [hP0, map_zero, zero_add] at hsum
        exact mul_ne_zero hQe_ne hY_ne hsum
      · obtain ⟨_, hPe_ord, _⟩ := aeval_order_neg_two hX_ord hP0
        obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hX_ord hQ
        have hQY_ord : (Polynomial.aeval X₁ Q * Y₁).order =
            -(2 * (Q.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
                (HahnSeries.leadingCoeff_ne_zero.mpr hY_ne)),
            hQe_ord, hY_ord]
          ring
        have heq_neg : Polynomial.aeval X₁ P = -(Polynomial.aeval X₁ Q * Y₁) :=
          eq_neg_of_add_eq_zero_left hsum
        have hord_eq := congrArg HahnSeries.order heq_neg
        rw [HahnSeries.order_neg, hPe_ord, hQY_ord] at hord_eq
        omega
  · rintro ⟨rfl, rfl⟩
    simp

theorem hyperelliptic_representation_unique (g : ℕ) (a : Fin (2 * g + 1) → F)
    {P₁ Q₁ P₂ Q₂ : F[X]}
    (heq : Polynomial.aeval (hyperellipticX g a) P₁ +
        Polynomial.aeval (hyperellipticX g a) Q₁ * hyperellipticY g a =
      Polynomial.aeval (hyperellipticX g a) P₂ +
        Polynomial.aeval (hyperellipticX g a) Q₂ * hyperellipticY g a) :
    P₁ = P₂ ∧ Q₁ = Q₂ := by
  obtain ⟨_, hx_ord, _⟩ := hyperellipticX_order_and_leadingCoeff g a
  obtain ⟨_, hy_ord, _⟩ := hyperellipticY_order_and_leadingCoeff g a
  have hsub : Polynomial.aeval (hyperellipticX g a) (P₁ - P₂) +
      Polynomial.aeval (hyperellipticX g a) (Q₁ - Q₂) * hyperellipticY g a = 0 := by
    simp only [map_sub]
    linear_combination heq
  obtain ⟨hP, hQ⟩ :=
    (even_odd_laurent_representation_eq_zero_iff hx_ord hy_ord (P₁ - P₂) (Q₁ - Q₂)).mp hsub
  exact ⟨sub_eq_zero.mp hP, sub_eq_zero.mp hQ⟩

/-- **Exact Weierstrass Gap Set of `hyperellipticSubalgebra g a` for All Genera `g ≥ 0`**:
`weierstrassGapSet (hyperellipticSubalgebra g a) = {2 * i + 1 | i < g}`. -/
theorem weierstrassGapSet_hyperellipticSubalgebra (g : ℕ) (a : Fin (2 * g + 1) → F) :
    weierstrassGapSet (hyperellipticSubalgebra g a) =
      (fun i : Fin g => 2 * (i : ℕ) + 1) '' Set.univ := by
  obtain ⟨_, hx_ord, _⟩ := hyperellipticX_order_and_leadingCoeff g a
  obtain ⟨hy_ne, hy_ord, hy_lc⟩ := hyperellipticY_order_and_leadingCoeff g a
  ext k
  simp only [weierstrassGapSet, Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
  constructor
  · intro hgap
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso
      let f : F⸨X⸩ := (hyperellipticX g a) ^ m
      have hf_mem : f ∈ hyperellipticSubalgebra g a :=
        (hyperellipticSubalgebra g a).pow_mem (hyperellipticX_mem g a) m
      have hXm_ne : (Polynomial.X : F[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hord := (aeval_order_neg_two hx_ord hXm_ne).2.1
      simp only [map_pow, Polynomial.aeval_X, Polynomial.natDegree_X_pow] at hord
      have hf_ord : f.order = -((m + m : ℕ) : ℤ) := by dsimp [f]; omega
      exact hgap f hf_mem hf_ord
    · by_cases hlt : m < g
      · exact ⟨⟨m, hlt⟩, rfl⟩
      · exfalso
        let d := m - g
        let f : F⸨X⸩ := (hyperellipticX g a) ^ d * hyperellipticY g a
        have hf_mem : f ∈ hyperellipticSubalgebra g a :=
          (hyperellipticSubalgebra g a).mul_mem
            ((hyperellipticSubalgebra g a).pow_mem (hyperellipticX_mem g a) d)
            (hyperellipticY_mem g a)
        have hXd_ne : (Polynomial.X : F[X]) ^ d ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
        have hpow := aeval_order_neg_two hx_ord hXd_ne
        simp only [map_pow, Polynomial.aeval_X, Polynomial.natDegree_X_pow] at hpow
        have hf_ord : f.order = -((2 * m + 1 : ℕ) : ℤ) := by
          dsimp [f]
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hpow.1)
                (by rw [hy_lc]; exact one_ne_zero)),
            hpow.2.1, hy_ord]
          omega
        exact hgap f hf_mem hf_ord
  · rintro ⟨i, rfl⟩ f ⟨P, Q, rfl⟩ hord
    have hi_lt : (i : ℕ) < g := i.2
    by_cases hP : P = 0
    · by_cases hQ : Q = 0
      · rw [hP, hQ, map_zero, zero_mul, add_zero, HahnSeries.order_zero] at hord
        omega
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        rw [hP, map_zero, zero_add,
          HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
              (by rw [hy_lc]; exact one_ne_zero)),
          hQe_ord, hy_ord] at hord
        omega
    · obtain ⟨hPe_ne, hPe_ord, _⟩ := aeval_order_neg_two hx_ord hP
      by_cases hQ : Q = 0
      · rw [hQ, map_zero, zero_mul, add_zero, hPe_ord] at hord
        omega
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        have hQy_ord : (Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a).order =
            -(2 * (Q.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
                (by rw [hy_lc]; exact one_ne_zero)),
            hQe_ord, hy_ord]
          ring
        have hQy_ne : Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a ≠ 0 :=
          mul_ne_zero hQe_ne hy_ne
        rcases lt_trichotomy (Polynomial.aeval (hyperellipticX g a) P).order
            (Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a).order with hlt | heq | hgt
        · rw [(order_add_of_order_lt hPe_ne hlt).2.1, hPe_ord] at hord; omega
        · rw [hPe_ord, hQy_ord] at heq; omega
        · rw [add_comm, (order_add_of_order_lt hQy_ne hgt).2.1, hQy_ord] at hord; omega

/-- For **every** genus `g : ℕ` and **every** `a : Fin (2g + 1) → F`, `hyperellipticSubalgebra g a`
satisfies `IsWeierstrassPointedSubalgebra g`. -/
theorem hyperellipticSubalgebra_isWeierstrassPointedSubalgebra
    (g : ℕ) (a : Fin (2 * g + 1) → F) :
    IsWeierstrassPointedSubalgebra g (hyperellipticSubalgebra g a) := by
  obtain ⟨_, hx_ord, _⟩ := hyperellipticX_order_and_leadingCoeff g a
  obtain ⟨hy_ne, hy_ord, hy_lc⟩ := hyperellipticY_order_and_leadingCoeff g a
  refine ⟨?_, ?_⟩
  · rintro f ⟨P, Q, rfl⟩
    by_cases hP : P = 0
    · by_cases hQ : Q = 0
      · simp [hP, hQ]
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        rw [hP, map_zero, zero_add,
          HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
              (by rw [hy_lc]; exact one_ne_zero)),
          hQe_ord, hy_ord]
        omega
    · obtain ⟨hPe_ne, hPe_ord, _⟩ := aeval_order_neg_two hx_ord hP
      by_cases hQ : Q = 0
      · rw [hQ, map_zero, zero_mul, add_zero, hPe_ord]; omega
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        have hQy_ord : (Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a).order =
            -(2 * (Q.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
                (by rw [hy_lc]; exact one_ne_zero)),
            hQe_ord, hy_ord]
          ring
        have hQy_ne : Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a ≠ 0 :=
          mul_ne_zero hQe_ne hy_ne
        rcases lt_trichotomy (Polynomial.aeval (hyperellipticX g a) P).order
            (Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a).order with hlt | heq | hgt
        · rw [(order_add_of_order_lt hPe_ne hlt).2.1, hPe_ord]; omega
        · rw [hPe_ord, hQy_ord] at heq; omega
        · rw [add_comm, (order_add_of_order_lt hQy_ne hgt).2.1, hQy_ord]; omega
  · rw [weierstrassGapSet_hyperellipticSubalgebra]
    have hinj : Function.Injective (fun i : Fin g => 2 * (i : ℕ) + 1) := by
      intro i₁ i₂ h
      dsimp at h
      exact Fin.ext (by omega)
    have hfinset : ((Finset.univ.image (fun i : Fin g => 2 * (i : ℕ) + 1) : Finset ℕ) : Set ℕ) =
        (fun i : Fin g => 2 * (i : ℕ) + 1) '' Set.univ := by
      rw [Finset.coe_image, Finset.coe_univ]
    rw [← hfinset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_fin]

private noncomputable def hypCoords (g : ℕ) (a : Fin (2 * g + 1) → F)
    (f : hyperellipticSubalgebra g a) : F[X] × F[X] :=
  (Classical.choose f.2, Classical.choose (Classical.choose_spec f.2))

private theorem hypCoords_spec (g : ℕ) (a : Fin (2 * g + 1) → F)
    (f : hyperellipticSubalgebra g a) :
    f.1 = Polynomial.aeval (hyperellipticX g a) (hypCoords g a f).1 +
      Polynomial.aeval (hyperellipticX g a) (hypCoords g a f).2 * hyperellipticY g a :=
  Classical.choose_spec (Classical.choose_spec f.2)

private theorem hypCoords_eq (g : ℕ) (a : Fin (2 * g + 1) → F)
    (f : hyperellipticSubalgebra g a) {P Q : F[X]}
    (hf : f.1 = Polynomial.aeval (hyperellipticX g a) P +
      Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a) :
    hypCoords g a f = (P, Q) := by
  obtain ⟨h1, h2⟩ := hyperelliptic_representation_unique g a ((hypCoords_spec g a f).symm.trans hf)
  exact Prod.ext h1 h2

/-- Point evaluation `F`-algebra character `A_{g, a} →ₐ[F] F` attached to any affine point
`(x₀, y₀) ∈ F × F` satisfying `y₀^2 = P(x₀)`. -/
noncomputable def hyperellipticPointAlgHom {g : ℕ} {a : Fin (2 * g + 1) → F}
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)) :
    hyperellipticSubalgebra g a →ₐ[F] F where
  toFun f :=
    Polynomial.aeval x₀ (hypCoords g a f).1 + Polynomial.aeval x₀ (hypCoords g a f).2 * y₀
  map_one' := by
    have h := hypCoords_eq g a 1 (P := 1) (Q := 0) (by simp)
    rw [h]; simp
  map_mul' f₁ f₂ := by
    have h₁ := hypCoords_spec g a f₁
    have h₂ := hypCoords_spec g a f₂
    have hmul : (f₁ * f₂).1 =
        Polynomial.aeval (hyperellipticX g a)
          ((hypCoords g a f₁).1 * (hypCoords g a f₂).1 +
            (hypCoords g a f₁).2 * (hypCoords g a f₂).2 * hyperellipticPoly g a) +
        Polynomial.aeval (hyperellipticX g a)
          ((hypCoords g a f₁).1 * (hypCoords g a f₂).2 +
            (hypCoords g a f₁).2 * (hypCoords g a f₂).1) * hyperellipticY g a := by
      change f₁.1 * f₂.1 = _
      rw [h₁, h₂]; simp only [map_add, map_mul, ← hyperellipticY_sq_eq g a]; ring
    rw [hypCoords_eq g a (f₁ * f₂) hmul]
    simp only [map_add, map_mul, ← hpt]; ring
  map_zero' := by
    have h := hypCoords_eq g a 0 (P := 0) (Q := 0) (by simp)
    rw [h]; simp
  map_add' f₁ f₂ := by
    have h₁ := hypCoords_spec g a f₁
    have h₂ := hypCoords_spec g a f₂
    have hadd : (f₁ + f₂).1 =
        Polynomial.aeval (hyperellipticX g a) ((hypCoords g a f₁).1 + (hypCoords g a f₂).1) +
        Polynomial.aeval (hyperellipticX g a) ((hypCoords g a f₁).2 + (hypCoords g a f₂).2) *
          hyperellipticY g a := by
      change f₁.1 + f₂.1 = _
      rw [h₁, h₂]; simp only [map_add]; ring
    rw [hypCoords_eq g a (f₁ + f₂) hadd]
    simp only [map_add]; ring
  commutes' r := by
    have h := hypCoords_eq g a (algebraMap F (hyperellipticSubalgebra g a) r)
      (P := Polynomial.C r) (Q := 0) (by simp)
    rw [h]; simp

theorem hyperellipticPointAlgHom_apply_aeval {g : ℕ} {a : Fin (2 * g + 1) → F}
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
    (P Q : F[X]) (f : hyperellipticSubalgebra g a)
    (hf : f.1 = Polynomial.aeval (hyperellipticX g a) P +
      Polynomial.aeval (hyperellipticX g a) Q * hyperellipticY g a) :
    hyperellipticPointAlgHom hpt f =
      Polynomial.aeval x₀ P + Polynomial.aeval x₀ Q * y₀ := by
  change Polynomial.aeval x₀ (hypCoords g a f).1 +
      Polynomial.aeval x₀ (hypCoords g a f).2 * y₀ = _
  rw [hypCoords_eq g a f hf]

theorem hyperellipticPointAlgHom_apply_X {g : ℕ} {a : Fin (2 * g + 1) → F}
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)) :
    hyperellipticPointAlgHom hpt ⟨hyperellipticX g a, hyperellipticX_mem g a⟩ = x₀ := by
  rw [hyperellipticPointAlgHom_apply_aeval hpt Polynomial.X 0 _ (by simp)]
  simp

theorem hyperellipticPointAlgHom_apply_Y {g : ℕ} {a : Fin (2 * g + 1) → F}
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)) :
    hyperellipticPointAlgHom hpt ⟨hyperellipticY g a, hyperellipticY_mem g a⟩ = y₀ := by
  rw [hyperellipticPointAlgHom_apply_aeval hpt 0 1 _ (by simp)]
  simp

end HyperellipticPicard

/-! ## 4. All-genus `(2, 2g+1)` hyperelliptic singular-divisor collapse on `FormalDivisorHeightLe g` -/

private noncomputable def laurentScaleFun {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (_hμ : μ ≠ 0) (f : F⸨X⸩) : E⸨X⸩ where
  coeff n := μ ^ n * algebraMap F E (f.coeff n)
  isPWO_support' := by
    refine f.isPWO_support.mono ?_
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    exact fun h0 => hn (by simp [h0])

@[simp]
private theorem laurentScaleFun_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) (n : ℤ) :
    (laurentScaleFun hμ f).coeff n = μ ^ n * algebraMap F E (f.coeff n) := rfl

private theorem laurentScaleFun_support {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleFun hμ f).support = f.support := by
  ext n
  simp only [HahnSeries.mem_support, laurentScaleFun_coeff]
  constructor
  · exact fun h h0 => h (by simp [h0])
  · intro h
    exact mul_ne_zero (zpow_ne_zero n hμ) (by simpa using h)

/-- Exact `F`-algebra scaling homomorphism `f(X) ↦ ∑_n μ^n (algebraMap F E f_n) X^n`. -/
noncomputable def laurentScaleAlgHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) : F⸨X⸩ →ₐ[F] E⸨X⸩ where
  toFun := laurentScaleFun hμ
  map_one' := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  map_mul' x y := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun ij _ => ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y]
    · intro _ _ _ _ h; exact h
    · intro ij hij
      refine ⟨ij, ?_, rfl⟩
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y] at hij
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij.2.2, zpow_add₀ hμ, map_mul]
      ring
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [HahnSeries.coeff_add, map_add, mul_add]
  commutes' r := by
    ext n
    rw [laurentScaleFun_coeff, algebraMap_laurent_self_coeff, algebraMap_laurent_coeff]
    split_ifs with hn
    · subst hn; simp
    · simp

theorem laurentScaleAlgHom_order {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsf : laurentScaleAlgHom (F := F) hμ f ≠ 0 := by
      intro h0
      apply hf
      rw [← HahnSeries.support_eq_empty_iff, ← laurentScaleFun_support hμ f]
      exact HahnSeries.support_eq_empty_iff.mpr h0
    apply le_antisymm
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      have hne : f.coeff f.order ≠ 0 := fun h0 => hf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ f.order * algebraMap F E (f.coeff f.order) ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ hμ) (by simpa using hne)
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      let g := laurentScaleAlgHom (F := F) hμ f
      have hne : g.coeff g.order ≠ 0 := fun h0 => hsf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ g.order * algebraMap F E (f.coeff g.order) ≠ 0 at hne
      intro h0
      rw [h0, map_zero, mul_zero] at hne
      exact hne rfl

theorem laurentScaleAlgHom_leadingCoeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).leadingCoeff =
      μ ^ f.order * algebraMap F E f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, laurentScaleAlgHom_order hμ f]
  rfl

theorem hyperellipticZero_X_Y_eq {F : Type*} [Field F] (g : ℕ) :
    hyperellipticX g (0 : Fin (2 * g + 1) → F) = HahnSeries.single (-2) (1 : F) ∧
      hyperellipticY g (0 : Fin (2 * g + 1) → F) =
        HahnSeries.single (-((2 * g + 1 : ℕ) : ℤ)) (1 : F) := by
  have hiter : ∀ k : ℕ, 1 ≤ k →
      hypIter g (0 : Fin (2 * g + 1) → F) k = PowerSeries.X ^ 2 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
        unfold hypIter hypStep
        simp
  have hps : hypInvXPowerSeries g (0 : Fin (2 * g + 1) → F) = PowerSeries.X ^ 2 := by
    ext d
    rw [hypInvXPowerSeries, PowerSeries.coeff_mk, hiter (d + 1) (by omega)]
  have hs : hypInvX g (0 : Fin (2 * g + 1) → F) = HahnSeries.single 2 (1 : F) := by
    unfold hypInvX
    rw [hps, map_pow, HahnSeries.ofPowerSeries_X, pow_two, HahnSeries.single_mul_single, mul_one]
    norm_num
  have hx : hyperellipticX g (0 : Fin (2 * g + 1) → F) = HahnSeries.single (-2) (1 : F) := by
    unfold hyperellipticX
    rw [hs, HahnSeries.inv_single, inv_one]
  refine ⟨hx, ?_⟩
  unfold hyperellipticY hypUniformizer
  change (HahnSeries.single 1 (1 : F))⁻¹ * (hyperellipticX g (0 : Fin (2 * g + 1) → F)) ^ g = _
  rw [hx, HahnSeries.inv_single, inv_one]
  have hpow : ∀ m : ℕ, (HahnSeries.single (-2 : ℤ) (1 : F)) ^ m =
      HahnSeries.single (-(2 * (m : ℤ))) (1 : F) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
        apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F)); omega
  rw [hpow g, HahnSeries.single_mul_single, one_mul]
  apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F)); omega

theorem hyperellipticZero_origin_isPoint {F : Type*} [Field F] (g : ℕ) :
    (0 : F) ^ 2 = Polynomial.aeval (0 : F) (hyperellipticPoly g (0 : Fin (2 * g + 1) → F)) := by
  unfold hyperellipticPoly
  simp [zero_pow (by omega : 2 * g + 1 ≠ 0)]

/-- **All-Genus `(2, 2g + 1)` Hyperelliptic Cusp Singular-Divisor Collapse**:
for **every** positive genus `g ≥ 1` and **every** number field `F`, on the singular `(2, 2g + 1)`
hyperelliptic Weierstrass subalgebra `A_0 = hyperellipticSubalgebra g 0` (`y^2 = x^(2g+1)`, which
has the genuine hyperelliptic gap set `{1, 3, ..., 2g - 1}`), the radical non-zero codimension-1
divisor ideal `I_0 = characterIdeal (hyperellipticPointAlgHom (0, 0))` satisfies
`FormalDivisorHeightLe g I_0 h` (and hence `FormalHeightLe g A_0 h`) for **every** `h : ℝ`
(`¬ BddBelow`). This establishes the failure of any finite lower bound on `FormalDivisorHeightLe g`
at the singular origin across hyperelliptic gap patterns `{1, 3, ..., 2g - 1}` (contrasting with the
finite lower bound restored at smooth points `x₀ ≠ 0` on `y^2 = x^3`). -/
theorem hyperellipticZero_singularOrigin_formalDivisorHeightLe_all
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g) (h : ℝ) :
    let φ₀ := hyperellipticPointAlgHom (hyperellipticZero_origin_isPoint (F := F) g)
    FormalDivisorHeightLe g (characterIdeal φ₀) h := by
  intro φ₀
  have hnonconst : ∃ u ∈ hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F), u.order < 0 := by
    refine ⟨hyperellipticX g 0, hyperellipticX_mem g 0, ?_⟩
    rw [(hyperellipticX_order_and_leadingCoeff (F := F) g 0).2.1]
    norm_num
  rw [formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe g φ₀ hnonconst h]
  obtain ⟨hx_eq, hy_eq⟩ := hyperellipticZero_X_Y_eq (F := F) g
  have hφ_X : φ₀ ⟨hyperellipticX g 0, hyperellipticX_mem g 0⟩ = 0 :=
    hyperellipticPointAlgHom_apply_X _
  have hφ_Y : φ₀ ⟨hyperellipticY g 0, hyperellipticY_mem g 0⟩ = 0 :=
    hyperellipticPointAlgHom_apply_Y _
  have hmon : ∀ k : ℕ, 2 * g ≤ k →
      ∃ u : hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F),
        u.1 = HahnSeries.single (-(k : ℤ)) (1 : F) ∧ φ₀ u = 0 := by
    intro k hk
    let xA : hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F) :=
      ⟨hyperellipticX g 0, hyperellipticX_mem g 0⟩
    let yA : hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F) :=
      ⟨hyperellipticY g 0, hyperellipticY_mem g 0⟩
    have hxpow : ∀ m : ℕ, (xA ^ m).1 = HahnSeries.single (-(2 * (m : ℤ))) (1 : F) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          change (xA ^ m).1 * xA.1 = _
          rw [ih]
          change HahnSeries.single (-(2 * (m : ℤ))) (1 : F) * hyperellipticX g 0 = _
          rw [hx_eq, HahnSeries.single_mul_single, one_mul]
          apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F)); omega
    rcases Nat.even_or_odd k with ⟨m, hk_eq⟩ | ⟨m, hk_eq⟩
    · subst hk_eq
      have hm_pos : 1 ≤ m := by omega
      refine ⟨xA ^ m, ?_, ?_⟩
      · rw [hxpow m]; apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F)); omega
      · rw [map_pow, hφ_X, zero_pow (by omega)]
    · subst hk_eq
      have hm_ge : g ≤ m := by omega
      refine ⟨xA ^ (m - g) * yA, ?_, ?_⟩
      · change (xA ^ (m - g)).1 * hyperellipticY g 0 = _
        rw [hxpow (m - g), hy_eq, HahnSeries.single_mul_single, one_mul]
        apply congrArg (fun z : ℤ => HahnSeries.single z (1 : F)); omega
      · rw [map_mul, hφ_Y, mul_zero]
  have hlocal : ∀ (v : AbsoluteValue F ℝ) {μ : F} (hμ : μ ≠ 0),
      FormalIsMarkedDisc g ![φ₀] v
        ((laurentScaleAlgHom (F := F) (E := F) hμ).comp (hyperellipticSubalgebra g 0).val) μ := by
    intro v μ hμ
    refine ⟨hμ, fun f => ?_, fun k hk => ?_⟩
    · exact ⟨laurentScaleAlgHom_order (F := F) (E := F) hμ f.1,
        laurentScaleAlgHom_leadingCoeff (F := F) (E := F) hμ f.1⟩
    · obtain ⟨u, hu_val, hu_φ⟩ := hmon k hk.1
      let ι := (laurentScaleAlgHom (F := F) (E := F) hμ).comp
        (hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F)).val
      let c : hyperellipticSubalgebra g (0 : Fin (2 * g + 1) → F) →₀ F :=
        Finsupp.single u (μ ^ (k : ℤ))
      have hι_u : ι u = HahnSeries.single (-(k : ℤ)) (μ ^ (-(k : ℤ))) := by
        ext n
        change μ ^ n * algebraMap F F (u.1.coeff n) = _
        rw [Algebra.algebraMap_self_apply, hu_val, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs with hn
        · subst hn; simp
        · simp
      have hf_eq : (c.sum fun a e => e • ι a) = HahnSeries.single (-(k : ℤ)) (1 : F) := by
        dsimp [c]
        rw [Finsupp.sum_single_index (by simp), hι_u]
        ext n
        rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs with hn
        · rw [← zpow_add₀ hμ]; simp
        · simp
      refine ⟨c, HahnSeries.single (-(k : ℤ)) (1 : F), hf_eq.symm,
        HahnSeries.order_single one_ne_zero, ?_, ?_, ?_⟩
      · rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero,
          HahnSeries.coeff_single_same]
      · intro m
        rw [HahnSeries.coeff_single]
        split_ifs
        · rw [v.map_one]
        · rw [v.map_zero]; exact zero_le_one
      · intro i
        fin_cases i
        dsimp [c]
        rw [Finsupp.sum_single_index (by simp)]
        simp [hu_φ]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -h < (m : ℝ) * Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (-h / Real.log 2)
    exact ⟨m, (div_lt_iff₀ hlog2).mp hm⟩
  let μ₀ : F := ((2 : F) ^ m)
  have hμ₀_ne : μ₀ ≠ 0 := pow_ne_zero m (by norm_num)
  refine ⟨F, inferInstance, inferInstance, Algebra.id F,
    fun _ => μ₀, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨_, hlocal v.1 hμ₀_ne⟩
  · intro w
    exact ⟨_, hlocal w.1 one_ne_zero⟩
  · simp
  · have hfin_zero : (∑ᶠ w : FinitePlace F, Real.log (w (1 : F))) = 0 := by simp
    have hinf_val : ∀ v : InfinitePlace F, v μ₀ = (2 : ℝ) ^ m := by
      intro v
      dsimp [μ₀]
      rw [map_pow, ← InfinitePlace.norm_embedding_eq, map_ofNat, Complex.norm_ofNat]
    simp_rw [hfin_zero, add_zero, hinf_val, Real.log_pow, ← Finset.sum_mul]
    have hdeg_pos : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      have : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
      exact_mod_cast this
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := F)
    change -((∑ v : InfinitePlace F, (v.mult : ℝ)) * ((m : ℝ) * Real.log 2)) ≤
      (Module.finrank F F : ℝ) * h
    have hself' : (Module.finrank F F : ℝ) = 1 := by
      exact_mod_cast (Module.finrank_self F)
    rw [hmult, hself', one_mul]
    by_cases hh : 0 ≤ h
    · have hnn : 0 ≤ (Module.finrank ℚ F : ℝ) * ((m : ℝ) * Real.log 2) :=
        mul_nonneg (by positivity)
          (mul_nonneg (Nat.cast_nonneg m) (le_of_lt (Real.log_pos (by norm_num))))
      linarith
    · push Not at hh
      have hpos_nh : 0 < -h := by linarith
      have h1 : -h ≤ (Module.finrank ℚ F : ℝ) * (-h) :=
        le_mul_of_one_le_left (le_of_lt hpos_nh) hdeg_pos
      have h2 : (Module.finrank ℚ F : ℝ) * (-h) ≤
          (Module.finrank ℚ F : ℝ) * ((m : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (le_of_lt hm) (by positivity)
      linarith

theorem hyperellipticZero_singularOrigin_not_bddBelow
    (F : Type) [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g) :
    let φ₀ := hyperellipticPointAlgHom (hyperellipticZero_origin_isPoint (F := F) g)
    ¬ BddBelow {h : ℝ | FormalDivisorHeightLe g (characterIdeal φ₀) h} := by
  intro φ₀ ⟨B, hB⟩
  have hmem : B - 1 ∈ {h : ℝ | FormalDivisorHeightLe g (characterIdeal φ₀) h} :=
    hyperellipticZero_singularOrigin_formalDivisorHeightLe_all hg (B - 1)
  have hle := hB hmem
  linarith

end TruthMines.DivisorDiscWeilHyperelliptic
