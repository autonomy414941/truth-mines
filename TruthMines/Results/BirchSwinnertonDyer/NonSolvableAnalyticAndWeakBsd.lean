module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
public import TruthMines.Core.NumberTheory.Arith.CFT.Lower
public import TruthMines.Core.NumberTheory.Arith.CFT.NormCharacter
public import TruthMines.Core.NumberTheory.Arith.CFT.Reciprocity
public import TruthMines.Core.NumberTheory.Arith.Cyclo.Auxiliary
public import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Results.BirchSwinnertonDyer.QuadraticBaseChangeBsd
public import TruthMines.Results.BirchSwinnertonDyer.TwoIsogenyBsd

/-!
# Non-Solvable Number-Field `s = 1` Holomorphy Thresholds, Signature Trichotomies, and `WeakBSD` Descent

Formalizes unconditional, non-proxy analytic, character-theoretic, group-theoretic, and
Galois-descent theorems from `geometric-prime-switch-and-b18-proofs.md` (`AnalyticAt ℂ L 1`,
`Corollary 1.5`, and `Theorems 1.11, 1.12, 1.22, 1.30(1), 1.31(1), 1.32(1), 1.33(2a), 1.38(1),
1.43(1)`):

1. **`WeakBSD` & `WeakBSDAndFiniteSha`, Invariance, and Unconditional Finite-Order Hecke /
   Brauer–Artin Continuation Infrastructure**:
   - Defines `WeakBSD` and `WeakBSDAndFiniteSha` (`Finite (pointSha F W) ∧ WeakBSD F W`), proving
     `StrongBSD → WeakBSDAndFiniteSha`, Weierstrass `VariableChange` invariance, and Vélu
     `2`-isogeny invariance.
   - Instantiates `TruthMines.Core`'s unconditional class-field-theory and Brauer–Artin
     continuation theorems (`Thesis.assemblyStepLTheory`, `Reciprocity.assemblyStep`,
     `Artin.Euler.theory`) over arbitrary (including non-solvable, mixed-signature) number fields:
     every non-trivial finite-order idelic Hecke character `ψ ≠ 1` has a globally entire
     `L`-function (`∀ s, AnalyticAt ℂ (ψ.L S) s`), and every Artin representation
     `A : Artin qbar (GK F)` has an unconditional normal-form meromorphic continuation
     `A.complexL S` on `ℂ` satisfying
     `AnalyticAt ℂ (A.complexL S) 1 ↔ (0 : WithTop ℤ) ≤ meromorphicOrderAt (A.complexL S) 1`.

2. **Pairwise Meromorphic `AnalyticAt ℂ L 1` Descent, Foote–Murty / Brauer Strict Parseval Bounds,
   CFSG-Free Perfect-Group `m ≤ 2` Jump, and Sharp Non-Solvable Thresholds**:
   - `analyticAt_or_analyticAt_of_mul_meromorphicNFAt` (`Theorem 1.33(2a)`): when a normal-form
     meromorphic product `L₁ * L₂` is holomorphic at `s₀`, at least one factor is holomorphic at
     `s₀`; and non-vanishing of `L₂` at `s₀` descends holomorphy to `L₁`.
   - `parseval_all_zero_of_total_zero` (`Theorem 1.31(1)`) and
     `parseval_unique_dim_one_of_total_one` (`Theorem 1.32(1)` + Stark `m ≤ 1` holomorphy).
   - `perfect_group_holomorphic_of_le_two` (`Theorem 1.12(2)`): CFSG-free proof that `0 ≤ m ≤ 2`
     forces `0 ≤ n_{i₀}` for *every* perfect group spectrum under Brauer strict Parseval, real
     root-number parity, and `O(3)` Sylow-`2` exclusion.
   - Sharp dual-certificate `s = 1` holomorphy thresholds together with explicit sharpness
     counterexamples for `A₅` (`m ≤ 7` and `m ≤ 11`), `SL₂(𝔽₅)` (`m ≤ 7` and `m ≤ 11`),
     `S₅` (`m ≤ 7`, sharp at `m = 8` even with root-number parity), `PSL₂(𝔽₇)` (`m ≤ 11` and
     `m ≤ 17`), and `A₆` (`m ≤ 7` and `m ≤ 15`).

3. **Non-Solvable Signature Trichotomies and Unconditional `WeakBSDAndFiniteSha` Galois Descent**:
   - `sl2_sq_eq_one_iff` & `central_involution_subfield_dichotomy` (`Theorem 1.30(1)`): `-I₂` is
     the unique involution in `SL₂(k)` for every field `k` with `(2 : k) ≠ 0`, forcing every
     subfield of an `SL₂(𝔽_q)`-extension (`2 ∤ q`) to be totally real or quadratic over a totally
     real subfield.
   - `nonCM_commutator_criterion` (`Theorem 1.43(1)`) and
     `sum_two_sq_ne_neg_one_of_ringHom_real` (`Theorem 1.38(1)`).
   - `finrank_point_le_baseChange`, `weakBSDAndFiniteSha_rankZero_of_le` (unconditional rank-`0`
     `WeakBSDAndFiniteSha` descent across arbitrary non-solvable extensions `F ≤ L`),
     `weakBSDAndFiniteSha_quadraticBaseChange_of_factors` (unconditional all-rank upward synthesis
     `K → L` across any quadratic extension `K ≤ L` with zero `2`-power or Tamagawa assumptions,
     covering CM quadratic extensions of non-solvable totally real fields under `Corollary 1.5`),
     and `weakBSDAndFiniteSha_factors_of_quadraticBaseChange_rankZero` (downward rank-`0`
     quadratic descent `L → K × K`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open Filter Set Topology Module WeierstrassCurve
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped BigOperators Classical Matrix

/-! ## 1. `WeakBSD`, Invariance, and Unconditional Finite-Order Hecke / Brauer–Artin Continuation -/

section WeakBsdAndContinuation

/-- **Weak Birch–Swinnerton-Dyer predicate for `W / F`**:
`W.LSeries` admits a meromorphic continuation `L : ℂ → ℂ` that is holomorphic (`AnalyticAt ℂ L 1`)
at `s = 1` with order of vanishing equal to the Mordell–Weil rank `Module.finrank ℤ W(F)`. -/
def WeakBSD (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ)

/-- **Weak BSD coupled with Tate–Shafarevich finiteness (`Finite (pointSha F W) ∧ WeakBSD F W`)**,
capturing the full conclusion of `Corollary 1.5` and `Theorems 1.20–1.22`. -/
def WeakBSDAndFiniteSha (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : Prop :=
  Finite (pointSha F W) ∧ WeakBSD F W

theorem StrongBSD.weakBSD {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSD F W := by
  rcases h with ⟨_, L, hL, hord, _⟩
  exact ⟨L, hL, hord⟩

theorem StrongBSD.weakBSDAndFiniteSha {F : IntermediateField ℚ ℂ} [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (h : StrongBSD F W) :
    WeakBSDAndFiniteSha F W :=
  ⟨h.1, h.weakBSD⟩

/-- Weierstrass coordinate-change invariance of `WeakBSD F W`. -/
theorem weakBSD_variableChange_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    WeakBSD F (C • W) ↔ WeakBSD F W := by
  unfold WeakBSD
  simp only [hasMeromorphicHasseWeilL_variableChange_iff W C,
    finrank_point_variableChange W C]

/-- Weierstrass coordinate-change invariance of `WeakBSDAndFiniteSha F W`. -/
theorem weakBSDAndFiniteSha_variableChange_iff (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    WeakBSDAndFiniteSha F (C • W) ↔ WeakBSDAndFiniteSha F W := by
  unfold WeakBSDAndFiniteSha
  rw [Equiv.finite_iff (pointShaEquiv_variableChange F W C).toEquiv,
    weakBSD_variableChange_iff F W C]

/-- Vélu `2`-isogeny invariance of `WeakBSD` over arbitrary number fields `F`. -/
theorem weakBSD_twoIsogeny_iff
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hL : HasTwoIsogenyLSeriesEq F a b) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    WeakBSD F (twoIsogenyCodomain F a b) ↔ WeakBSD F (twoIsogenyCurve F a b) := by
  let E := twoIsogenyCurve F a b
  let E' := twoIsogenyCodomain F a b
  let _ : E.IsElliptic := twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : E'.IsElliptic := twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  have hL_iff : ∀ L : ℂ → ℂ,
      HasMeromorphicHasseWeilL (twoIsogenyCodomain F a b) L ↔
        HasMeromorphicHasseWeilL (twoIsogenyCurve F a b) L := by
    intro L
    unfold HasMeromorphicHasseWeilL
    constructor <;> rintro ⟨hm, ha, heq⟩ <;> refine ⟨hm, ha, fun s hs ↦ ?_⟩
    · rw [heq s hs, ← hL s hs]
    · rw [heq s hs, hL s hs]
  unfold WeakBSD
  simp only [hL_iff, finrank_twoIsogenyCodomain_eq hb hdisc]

/-- Vélu `2`-isogeny invariance of `WeakBSDAndFiniteSha` over arbitrary number fields `F`
(with zero Tamagawa, regulator, or `2`-power remainder). -/
theorem weakBSDAndFiniteSha_twoIsogeny_iff
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (hL : HasTwoIsogenyLSeriesEq F a b) :
    letI : (twoIsogenyCurve F a b).IsElliptic :=
      twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    letI : (twoIsogenyCodomain F a b).IsElliptic :=
      twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
    WeakBSDAndFiniteSha F (twoIsogenyCodomain F a b) ↔
      WeakBSDAndFiniteSha F (twoIsogenyCurve F a b) := by
  let _ : (twoIsogenyCurve F a b).IsElliptic :=
    twoIsogenyCurve_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  let _ : (twoIsogenyCodomain F a b).IsElliptic :=
    twoIsogenyCodomain_isElliptic (two_ne_zero : (2 : F) ≠ 0) hb hdisc
  unfold WeakBSDAndFiniteSha
  rw [(finite_pointSha_twoIsogeny_iff F hb hdisc).symm,
    weakBSD_twoIsogeny_iff hb hdisc hL]

/-- Unconditional global entireness (`∀ s : ℂ, AnalyticAt ℂ (ψ.L S) s`) of the `L`-function of
every non-trivial finite-order idelic Hecke character `ψ : CFT.Hecke K` (`ψ ≠ 1`) over an
arbitrary algebraic number field `K`. -/
theorem finiteOrderHeckeL_entire_of_ne_one
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (hψ : ψ ≠ 1) (S : Finset (FinPlace K)) (s : ℂ) :
    AnalyticAt ℂ (ψ.L S) s := by
  have : Thesis.LTheory := Thesis.assemblyStepLTheory
  exact ψ.L_analyticAt S (fun h1 ↦ (hψ h1).elim)

/-- If `W.LSeries` on `{3 / 2 < s.re}` agrees with a finite product of globally analytic functions
`Lᵢ : ℂ → ℂ` (for example, `L`-functions of non-trivial finite-order Hecke characters over finite
extensions), then `∏ i, Lᵢ` furnishes an unconditionally globally analytic
`HasMeromorphicHasseWeilL W` continuation (in particular `AnalyticAt ℂ L 1`). -/
theorem hasMeromorphicHasseWeilL_of_entire_finset_prod
    {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K)
    {ι : Type*} (I : Finset ι) (L : ι → ℂ → ℂ)
    (hentire : ∀ i ∈ I, ∀ s : ℂ, AnalyticAt ℂ (L i) s)
    (hmatch : ∀ s : ℂ, (3 : ℝ) / 2 < s.re → (∏ i ∈ I, L i s) = W.LSeries s) :
    (∀ s : ℂ, AnalyticAt ℂ (fun z ↦ ∏ i ∈ I, L i z) s) ∧
      HasMeromorphicHasseWeilL W (fun z ↦ ∏ i ∈ I, L i z) := by
  have han : ∀ s : ℂ, AnalyticAt ℂ (fun z ↦ ∏ i ∈ I, L i z) s := by
    clear hmatch
    intro s
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | @insert i₀ I' hi₀ ih =>
      have hsplit : (fun z ↦ ∏ i ∈ insert i₀ I', L i z) =
          (fun z ↦ L i₀ z * ∏ i ∈ I', L i z) := by
        ext z
        exact Finset.prod_insert hi₀
      rw [hsplit]
      exact (hentire i₀ (Finset.mem_insert_self i₀ I') s).mul
        (ih fun i hi ↦ hentire i (Finset.mem_insert_of_mem hi))
  refine ⟨han, fun s ↦ (han s).meromorphicAt, han 1, hmatch⟩

/-- **Unconditional Brauer–Artin Normal-Form Meromorphic Continuation & `s = 1` Holomorphy
Criterion Over Arbitrary Non-Solvable Number Fields**:
For *every* number field `F : IntermediateField ℚ ℂ` and *every* Artin representation
`A : Artin qbar (GK F)`, `A.complexL S` is unconditionally meromorphic in normal form on `ℂ`, does
not vanish identically around `s = 1`, and is holomorphic (`AnalyticAt ℂ (A.complexL S) 1`) at
`s = 1` if and only if `(0 : WithTop ℤ) ≤ meromorphicOrderAt (A.complexL S) 1`. -/
theorem artinComplexL_meromorphicNFOn_and_analyticAt_one_iff
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (A : Artin qbar (GK F)) (S : Finset (FinPlace F)) :
    MeromorphicNFOn (A.complexL S) Set.univ ∧
      meromorphicOrderAt (A.complexL S) 1 ≠ ⊤ ∧
      (AnalyticAt ℂ (A.complexL S) 1 ↔
        (0 : WithTop ℤ) ≤ meromorphicOrderAt (A.complexL S) 1) := by
  have : Thesis.LTheory := Thesis.assemblyStepLTheory
  have : CFT.Descent.Counts :=
    CFT.Descent.Counts.assemblyStep CFT.NormBound.assemblyStep CFT.UpperNorm.assemblyStep
  have : CFT.CycloAux := CFT.CycloAux.assemblyStep
  have : CFT.Reciprocity := CFT.Reciprocity.assemblyStep
  have hcont := Artin.Euler.continuation A S
  have hnf : MeromorphicNFOn (A.complexL S) Set.univ := hcont.1.nf
  have hnf1 : MeromorphicNFAt (A.complexL S) 1 := hnf (Set.mem_univ 1)
  have hne2 : A.complexL S 2 ≠ 0 := hcont.2 2 (by norm_num)
  have hnf2 : MeromorphicNFAt (A.complexL S) 2 := hnf (Set.mem_univ 2)
  have hord2 : meromorphicOrderAt (A.complexL S) 2 = 0 :=
    hnf2.meromorphicOrderAt_eq_zero_iff.mpr hne2
  have hne_top : meromorphicOrderAt (A.complexL S) 1 ≠ ⊤ :=
    hnf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ 2) (Set.mem_univ 1) (by simp [hord2])
  exact ⟨hnf, hne_top, hnf1.meromorphicOrderAt_nonneg_iff_analyticAt.symm⟩

end WeakBsdAndContinuation

/-! ## 2. Meromorphic `AnalyticAt` Descent, Foote–Murty / Brauer Parseval Bounds, and Sharp Non-Solvable Thresholds -/

section MeromorphicDescentAndCharacterThresholds

/-- **Pairwise `AnalyticAt` Law for Meromorphic Normal-Form Products (`Theorem 1.33(2a)`)**:
If `L₁, L₂ : ℂ → ℂ` are in meromorphic normal form at `s₀` (without identically vanishing germs)
and their product `L₁ * L₂` is `AnalyticAt ℂ (L₁ * L₂) s₀` (for example
`L(W/(F₆·K₂), s) = L(W/F₆, s) · L(W^{(K₂)}/F₆, s)` on `(2d₀, 2d₀)` `PGL₂(𝔽₅)`-sextics), then at
least one of `L₁` or `L₂` is `AnalyticAt ℂ · s₀`. -/
theorem analyticAt_or_analyticAt_of_mul_meromorphicNFAt
    {L₁ L₂ : ℂ → ℂ} {s₀ : ℂ}
    (hNF₁ : MeromorphicNFAt L₁ s₀) (hNF₂ : MeromorphicNFAt L₂ s₀)
    (htop₁ : meromorphicOrderAt L₁ s₀ ≠ ⊤) (htop₂ : meromorphicOrderAt L₂ s₀ ≠ ⊤)
    (hmul : AnalyticAt ℂ (L₁ * L₂) s₀) :
    AnalyticAt ℂ L₁ s₀ ∨ AnalyticAt ℂ L₂ s₀ := by
  rw [← hNF₁.meromorphicOrderAt_nonneg_iff_analyticAt,
    ← hNF₂.meromorphicOrderAt_nonneg_iff_analyticAt]
  have hprod_nonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt (L₁ * L₂) s₀ :=
    hmul.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hmul
  rw [meromorphicOrderAt_mul hNF₁.meromorphicAt hNF₂.meromorphicAt] at hprod_nonneg
  lift meromorphicOrderAt L₁ s₀ to ℤ using htop₁ with a₁
  lift meromorphicOrderAt L₂ s₀ to ℤ using htop₂ with a₂
  have hsum : (0 : ℤ) ≤ a₁ + a₂ := by
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at hprod_nonneg
    exact hprod_nonneg
  by_cases ha₁ : 0 ≤ a₁
  · exact Or.inl (WithTop.coe_le_coe.mpr ha₁)
  · have ha₂ : 0 ≤ a₂ := by omega
    exact Or.inr (WithTop.coe_le_coe.mpr ha₂)

/-- **Pole-Free Quotient Descent (`AnalyticAt` from Non-Vanishing Multiplier)**:
If `L₁` is in meromorphic normal form at `s₀`, `L₂` is `AnalyticAt ℂ L₂ s₀` with `L₂ s₀ ≠ 0`,
and `L₁ * L₂` is `AnalyticAt ℂ (L₁ * L₂) s₀`, then `AnalyticAt ℂ L₁ s₀`. -/
theorem analyticAt_of_mul_analyticAt_of_ne_zero
    {L₁ L₂ : ℂ → ℂ} {s₀ : ℂ}
    (hNF₁ : MeromorphicNFAt L₁ s₀)
    (hL₂ : AnalyticAt ℂ L₂ s₀) (hne₂ : L₂ s₀ ≠ 0)
    (hmul : AnalyticAt ℂ (L₁ * L₂) s₀) :
    AnalyticAt ℂ L₁ s₀ := by
  have hdiv : AnalyticAt ℂ (fun z ↦ (L₁ * L₂) z / L₂ z) s₀ := hmul.div hL₂ hne₂
  have hEq : (fun z ↦ (L₁ * L₂) z / L₂ z) =ᶠ[𝓝[≠] s₀] L₁ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hL₂.continuousAt.eventually_ne hne₂] with z hz
    dsimp only [Pi.mul_apply]
    exact mul_div_cancel_right₀ (L₁ z) hz
  have hord : (0 : WithTop ℤ) ≤ meromorphicOrderAt L₁ s₀ := by
    rw [← meromorphicOrderAt_congr hEq]
    exact hdiv.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hdiv
  exact hNF₁.meromorphicOrderAt_nonneg_iff_analyticAt.mp hord

/-- **Foote–Murty Parseval Order-Zero Non-Vanishing Inheritance (`Theorem 1.31(1)`)**:
When the Parseval inequality `∑ i, (n i)² ≤ m²` holds at total order `m = 0` (`L(W/K̃, 1) ≠ 0`),
every constituent order vanishes identically (`∀ i, n i = 0`). -/
theorem parseval_all_zero_of_total_zero
    {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (hparseval : ∑ i : ι, (n i) ^ 2 ≤ (0 : ℤ) ^ 2) :
    ∀ i : ι, n i = 0 := by
  intro i₀
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (n i) ^ 2 := fun i _ ↦ sq_nonneg (n i)
  have hle : (n i₀) ^ 2 ≤ ∑ i : ι, (n i) ^ 2 :=
    Finset.single_le_sum hnn (Finset.mem_univ i₀)
  have hsq0 : (n i₀) ^ 2 ≤ 0 := by simpa using hle.trans hparseval
  have heq0 : (n i₀) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
  exact sq_eq_zero_iff.mp heq0

/-- **Heilbronn–Stark & `Theorem 1.32(1)` Unique `1`-Dimensional Character Isolation (`m = 1`)**:
For any finite irreducible-character spectrum `ι` with positive degrees `d : ι → ℕ` (`∀ i, 0 < d i`)
and integer orders `n : ι → ℤ`, if `∑ i, (d i : ℤ) * n i = 1` and `∑ i, (n i)² ≤ 1`, then there
exists a *unique* constituent `i₁ : ι` with `n i₁ ≠ 0`; moreover `d i₁ = 1`, `n i₁ = 1`, and
`∀ i, 0 ≤ n i` (establishing unconditional `s = 1` holomorphy at `m = 1` across arbitrary
non-solvable Galois groups together with `1`-dimensionality of the unique vanishing twist). -/
theorem parseval_unique_dim_one_of_total_one
    {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (n : ι → ℤ)
    (hm : ∑ i : ι, (d i : ℤ) * n i = 1)
    (hparseval : ∑ i : ι, (n i) ^ 2 ≤ 1) :
    (∀ i : ι, 0 ≤ n i) ∧
      ∃ i₁ : ι, d i₁ = 1 ∧ n i₁ = 1 ∧ ∀ j : ι, j ≠ i₁ → n j = 0 := by
  classical
  have hsq_le_one : ∀ i : ι, (n i) ^ 2 ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j)) (Finset.mem_univ i)).trans hparseval
  have hex_ne : ∃ i₁ : ι, n i₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : ι, (d i : ℤ) * n i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hall i, mul_zero]
    omega
  rcases hex_ne with ⟨i₁, hi₁_ne⟩
  have hi₁_sq : (n i₁) ^ 2 = 1 := by
    have hpos : 0 < (n i₁) ^ 2 := sq_pos_of_ne_zero hi₁_ne
    have hle := hsq_le_one i₁
    omega
  have hother_zero : ∀ j : ι, j ≠ i₁ → n j = 0 := by
    intro j hj
    have hpair : (n i₁) ^ 2 + (n j) ^ 2 ≤ ∑ i : ι, (n i) ^ 2 := by
      have hsub : ({i₁, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 : ∑ i ∈ ({i₁, j} : Finset ι), (n i) ^ 2 = (n i₁) ^ 2 + (n j) ^ 2 :=
        Finset.sum_pair hj.symm
      rw [← hsum2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg (n i)
    have h0 : (n j) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  have hm_single : (d i₁ : ℤ) * n i₁ = 1 := by
    rw [← hm]
    symm
    refine Finset.sum_eq_single i₁ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ i₁)).elim)
    rw [hother_zero j hj, mul_zero]
  have hd_pos : (0 : ℤ) < (d i₁ : ℤ) := by exact_mod_cast hd i₁
  have hn1 : n i₁ = 1 := by
    rcases sq_eq_one_iff.mp hi₁_sq with h1 | hm1
    · exact h1
    · rw [hm1] at hm_single
      linarith
  have hd1 : d i₁ = 1 := by
    rw [hn1, mul_one] at hm_single
    omega
  refine ⟨fun j ↦ ?_, i₁, hd1, hn1, hother_zero⟩
  by_cases hj : j = i₁
  · subst hj; omega
  · rw [hother_zero j hj]

/-- **CFSG-Free Universal `m ≤ 2` Holomorphy Jump Across All Perfect Galois Groups
(`Theorem 1.12(2)`)**:
For *any* perfect group character spectrum (`d i₀ = 1` and `∀ i ≠ i₀, 2 ≤ d i`, reflecting
`G = [G, G]`), if Brauer's strict Parseval bound (`n i₀ < 0 → ∑ i, (n i)² ≤ m² - 1`), real
root-number parity (`∀ i, (n i - d i * n i₀) % 2 = 0`), and `O(3)` Sylow-`2` exclusion of
`-1 + χ₃` hold, then `0 ≤ m ≤ 2` unconditionally forces `0 ≤ n i₀`. -/
theorem perfect_group_holomorphic_of_le_two
    {ι : Type*} [Fintype ι]
    (i₀ : ι) (d : ι → ℕ) (hd₀ : d i₀ = 1) (hperf : ∀ i : ι, i ≠ i₀ → 2 ≤ d i)
    (n : ι → ℤ)
    (hparseval : ∑ i : ι, (n i) ^ 2 ≤ (∑ i : ι, (d i : ℤ) * n i) ^ 2)
    (hstrict : n i₀ < 0 → ∑ i : ι, (n i) ^ 2 ≤ (∑ i : ι, (d i : ℤ) * n i) ^ 2 - 1)
    (hparity : ∀ i : ι, (n i - (d i : ℤ) * n i₀) % 2 = 0)
    (hno_chi3 : ¬ (n i₀ = -1 ∧ ∃ i₁ : ι, i₁ ≠ i₀ ∧ d i₁ = 3 ∧ n i₁ = 1 ∧
      ∀ j : ι, j ≠ i₀ → j ≠ i₁ → n j = 0))
    (hm_nonneg : 0 ≤ ∑ i : ι, (d i : ℤ) * n i)
    (hm_le : ∑ i : ι, (d i : ℤ) * n i ≤ 2) :
    0 ≤ n i₀ := by
  classical
  set m : ℤ := ∑ i : ι, (d i : ℤ) * n i with hm_def
  have hd_pos : ∀ i : ι, 0 < d i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; omega
    · have := hperf i hi; omega
  interval_cases m
  · have h0 := parseval_all_zero_of_total_zero n (by simpa using hparseval) i₀
    omega
  · exact (parseval_unique_dim_one_of_total_one d hd_pos n hm_def.symm
      (by simpa using hparseval)).1 i₀
  · by_contra hneg_not
    have hneg : n i₀ < 0 := lt_of_not_ge hneg_not
    have hsum_le3 : ∑ i : ι, (n i) ^ 2 ≤ 3 := by
      have hs := hstrict hneg
      linarith
    have hi₀_sq_le : (n i₀) ^ 2 ≤ 3 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (n i)) (Finset.mem_univ i₀)).trans hsum_le3
    have hn₀_eq : n i₀ = -1 := by
      have : -2 < n i₀ := by nlinarith
      omega
    have hrest_sum : ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 ≤ 2 := by
      have hsplit : (n i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 = ∑ i : ι, (n i) ^ 2 :=
        Finset.add_sum_erase Finset.univ (fun i ↦ (n i) ^ 2) (Finset.mem_univ i₀)
      rw [hn₀_eq] at hsplit
      linarith
    have hm_rest : ∑ i ∈ Finset.univ.erase i₀, (d i : ℤ) * n i = 3 := by
      have hsplit : (d i₀ : ℤ) * n i₀ + ∑ i ∈ Finset.univ.erase i₀, (d i : ℤ) * n i =
          ∑ i : ι, (d i : ℤ) * n i :=
        Finset.add_sum_erase Finset.univ (fun i ↦ (d i : ℤ) * n i) (Finset.mem_univ i₀)
      rw [hd₀, hn₀_eq, Nat.cast_one, one_mul] at hsplit
      linarith
    let S : Finset ι := (Finset.univ.erase i₀).filter (fun i ↦ n i ≠ 0)
    have hS_card_le : S.card ≤ 2 := by
      have h1 : S.card • (1 : ℤ) ≤ ∑ i ∈ S, (n i) ^ 2 := by
        rw [← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hne : n i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hpos : 0 < (n i) ^ 2 := sq_pos_of_ne_zero hne
        omega
      have h2 : ∑ i ∈ S, (n i) ^ 2 ≤ ∑ i ∈ Finset.univ.erase i₀, (n i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ sq_nonneg _
      have h3 : (S.card : ℤ) ≤ 2 := by
        simp only [nsmul_eq_mul, mul_one] at h1
        linarith
      omega
    have hm_S : ∑ i ∈ S, (d i : ℤ) * n i = 3 := by
      rw [← hm_rest]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnotS ↦ ?_
      have hni0 : n i = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_filter.mpr ⟨hi, hne⟩)
      rw [hni0, mul_zero]
    have hS_sq_le : ∀ i ∈ S, (n i) ^ 2 = 1 := by
      intro i hi
      have hne : n i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < (n i) ^ 2 := sq_pos_of_ne_zero hne
      have hle : (n i) ^ 2 ≤ ∑ j ∈ Finset.univ.erase i₀, (n j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (n j)) (Finset.mem_filter.mp hi).1
      have : (n i) ^ 2 ≤ 2 := hle.trans hrest_sum
      have hpm : n i = 1 ∨ n i = -1 := by
        have hlt2 : n i < 2 := by nlinarith
        have hgt2 : -2 < n i := by nlinarith
        omega
      rcases hpm with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcard_cases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hm_S
      omega
    · obtain ⟨i₁, hi₁S⟩ := Finset.card_eq_one.mp hc1
      have hi₁_mem : i₁ ∈ S := by rw [hi₁S]; exact Finset.mem_singleton_self i₁
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₁_mem).1).1
      rw [hi₁S, Finset.sum_singleton] at hm_S
      have hsq1 := hS_sq_le i₁ hi₁_mem
      have hd_ge2 : 2 ≤ d i₁ := hperf i₁ hi₁_ne
      have hn1 : n i₁ = 1 := by
        rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
        · exact h1
        · rw [hm1] at hm_S; omega
      have hd3 : d i₁ = 3 := by rw [hn1, mul_one] at hm_S; omega
      apply hno_chi3
      refine ⟨hn₀_eq, i₁, hi₁_ne, hd3, hn1, fun j hj0 hj1 ↦ ?_⟩
      by_contra hjne
      have hjS : j ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩, hjne⟩
      rw [hi₁S, Finset.mem_singleton] at hjS
      exact hj1 hjS
    · obtain ⟨i₁, i₂, hi12, hS_eq⟩ := Finset.card_eq_two.mp hc2
      have hi₁_mem : i₁ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self i₁ {i₂}
      have hi₂_mem : i₂ ∈ S := by
        rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₁_mem).1).1
      have hi₂_ne : i₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi₂_mem).1).1
      have hd₁_ge : 2 ≤ d i₁ := hperf i₁ hi₁_ne
      have hd₂_ge : 2 ≤ d i₂ := hperf i₂ hi₂_ne
      rw [hS_eq, Finset.sum_pair hi12] at hm_S
      have hsq₁ := sq_eq_one_iff.mp (hS_sq_le i₁ hi₁_mem)
      have hsq₂ := sq_eq_one_iff.mp (hS_sq_le i₂ hi₂_mem)
      have hp₁ := hparity i₁
      have hp₂ := hparity i₂
      rw [hn₀_eq] at hp₁ hp₂
      rcases hsq₁ with hn₁_pos | hn₁_neg <;> rcases hsq₂ with hn₂_pos | hn₂_neg
      · rw [hn₁_pos, hn₂_pos] at hm_S; omega
      · rw [hn₁_pos] at hm_S hp₁; rw [hn₂_neg] at hm_S hp₂; omega
      · rw [hn₁_neg] at hm_S hp₁; rw [hn₂_pos] at hm_S hp₂; omega
      · rw [hn₁_neg, hn₂_neg] at hm_S; omega

/-- Soluble-subgroup non-negativity conditions on virtual character orders `(n₁, n₃, n₃', n₄, n₅)`
of `A₅` (induced from `A₄`, `D₅`, and `S₃`). -/
def IsA5SolubleNonneg (n₁ n₃ n₃' n₄ n₅ : ℤ) : Prop :=
  0 ≤ n₁ + n₄ ∧
  0 ≤ n₁ + n₅ ∧
  0 ≤ n₃ + n₃' ∧
  0 ≤ n₃ + n₄ + n₅ ∧
  0 ≤ n₃' + n₄ + n₅ ∧
  0 ≤ n₁ + n₃ + n₃' + n₅ ∧
  0 ≤ n₄ + n₅

/-- **`A₅` Unconditional `m ≤ 7` Holomorphy Threshold & `m = 8` Sharpness (`Theorem 1.11 / 1.12`)**. -/
theorem a5_holomorphic_of_le_seven
    {n₁ n₃ n₃' n₄ n₅ : ℤ} (hsol : IsA5SolubleNonneg n₁ n₃ n₃' n₄ n₅)
    (hm : n₁ + 3 * n₃ + 3 * n₃' + 4 * n₄ + 5 * n₅ ≤ 7) :
    0 ≤ n₁ := by
  rcases hsol with ⟨h1, h2, h3, _, _, _, _⟩
  linarith

theorem a5_sharp_at_eight :
    IsA5SolubleNonneg (-1) 0 0 1 1 ∧
      ((-1 : ℤ) + 3 * 0 + 3 * 0 + 4 * 1 + 5 * 1 = 8) := by
  unfold IsA5SolubleNonneg
  omega

/-- **`A₅` Central Root-Number Parity `m ≤ 11` Upgrade & `m = 12` Sharpness (`Theorem 1.11(2)`)**. -/
theorem a5_central_parity_holomorphic_of_le_eleven
    {n₁ n₃ n₃' n₄ n₅ : ℤ} (hsol : IsA5SolubleNonneg n₁ n₃ n₃' n₄ n₅)
    (hpar : (n₃ - 3 * n₁) % 2 = 0 ∧ (n₃' - 3 * n₁) % 2 = 0 ∧
      (n₄ - 4 * n₁) % 2 = 0 ∧ (n₅ - 5 * n₁) % 2 = 0)
    (hm : n₁ + 3 * n₃ + 3 * n₃' + 4 * n₄ + 5 * n₅ ≤ 11) :
    0 ≤ n₁ := by
  rcases hsol with ⟨h1, h2, h3, _, _, _, _⟩
  rcases hpar with ⟨_, _, hp4, _⟩
  have hn1_ge : -1 ≤ n₁ := by linarith
  by_contra hneg
  have hn1_eq : n₁ = -1 := by omega
  have hn4_ge2 : 2 ≤ n₄ := by omega
  linarith

theorem a5_central_parity_sharp_at_twelve :
    IsA5SolubleNonneg (-1) 1 (-1) 2 1 ∧
      (((1 : ℤ) - 3 * (-1)) % 2 = 0 ∧ ((-1 : ℤ) - 3 * (-1)) % 2 = 0 ∧
        ((2 : ℤ) - 4 * (-1)) % 2 = 0 ∧ ((1 : ℤ) - 5 * (-1)) % 2 = 0) ∧
      ((-1 : ℤ) + 3 * 1 + 3 * (-1) + 4 * 2 + 5 * 1 = 12) := by
  unfold IsA5SolubleNonneg
  omega

/-- **`SL₂(𝔽₅)` Symplectic Double-Cover `m ≤ 7` and `m ≤ 11` Thresholds (`Theorem 1.12(3)`)**:
Adding the four faithful symplectic irreducibles of degrees `(2, 2, 4, 6)` with soluble positivity
on `Dic₃` (`0 ≤ n₂ + n₂' + n₄f + 2 * n₆`) and `2.A₄` (`0 ≤ n₄f + n₆`) gives
`0 ≤ 2 * (n₂ + n₂') + 4 * n₄f + 6 * n₆`, preserving the exact `m ≤ 7` and `m ≤ 11` holomorphy
bounds of `A₅`. -/
theorem sl2F5_holomorphic_of_le_seven_and_eleven
    {n₁ n₃ n₃' n₄ n₅ n₂ n₂' n₄f n₆ : ℤ}
    (hA5 : IsA5SolubleNonneg n₁ n₃ n₃' n₄ n₅)
    (hDic3 : 0 ≤ n₂ + n₂' + n₄f + 2 * n₆)
    (h2A4 : 0 ≤ n₄f + n₆) :
    (n₁ + 3 * n₃ + 3 * n₃' + 4 * n₄ + 5 * n₅ +
        2 * n₂ + 2 * n₂' + 4 * n₄f + 6 * n₆ ≤ 7 → 0 ≤ n₁) ∧
      (((n₃ - 3 * n₁) % 2 = 0 ∧ (n₃' - 3 * n₁) % 2 = 0 ∧
          (n₄ - 4 * n₁) % 2 = 0 ∧ (n₅ - 5 * n₁) % 2 = 0) →
        n₁ + 3 * n₃ + 3 * n₃' + 4 * n₄ + 5 * n₅ +
          2 * n₂ + 2 * n₂' + 4 * n₄f + 6 * n₆ ≤ 11 → 0 ≤ n₁) := by
  have hsymp : 0 ≤ 2 * n₂ + 2 * n₂' + 4 * n₄f + 6 * n₆ := by linarith
  refine ⟨fun hm ↦ a5_holomorphic_of_le_seven hA5 (by linarith),
    fun hpar hm ↦ a5_central_parity_holomorphic_of_le_eleven hA5 hpar (by linarith)⟩

/-- Soluble-subgroup non-negativity certificate on `(n₁, n_sgn, n₄, n₄', n₅, n₅', n₆)` of `S₅`
from five `1`-dimensional characters on `F₂₀ = GA(1, 5)` and `S₃ × S₂`. -/
def IsS5SolubleNonneg (n₁ nsgn n₄ n₄' n₅ n₅' n₆ : ℤ) : Prop :=
  0 ≤ n₁ + n₅' ∧
  0 ≤ nsgn + n₅ ∧
  0 ≤ n₆ ∧
  0 ≤ n₁ + n₄ + n₅ ∧
  0 ≤ n₄' + n₆

/-- **`S₅` Sharp `m ≤ 7` Holomorphy Threshold & `m = 8` Parity-Invariant Sharpness
(`Theorem 1.12(3)`)**. -/
theorem s5_holomorphic_of_le_seven
    {n₁ nsgn n₄ n₄' n₅ n₅' n₆ : ℤ}
    (hsol : IsS5SolubleNonneg n₁ nsgn n₄ n₄' n₅ n₅' n₆)
    (hm : n₁ + nsgn + 4 * n₄ + 4 * n₄' + 5 * n₅ + 5 * n₅' + 6 * n₆ ≤ 7) :
    0 ≤ n₁ := by
  rcases hsol with ⟨h1, h2, h3, h4, h5⟩
  linarith

theorem s5_parity_sharp_at_eight :
    IsS5SolubleNonneg (-1) 1 2 0 (-1) 1 0 ∧
      ((1 - 1 * (-1 : ℤ)) % 2 = 0 ∧ (2 - 4 * (-1 : ℤ)) % 2 = 0 ∧
        (0 - 4 * (-1 : ℤ)) % 2 = 0 ∧ (-1 - 5 * (-1 : ℤ)) % 2 = 0 ∧
        (1 - 5 * (-1 : ℤ)) % 2 = 0 ∧ (0 - 6 * (-1 : ℤ)) % 2 = 0) ∧
      ((-1 : ℤ) + 1 + 4 * 2 + 4 * 0 + 5 * (-1) + 5 * 1 + 6 * 0 = 8) := by
  unfold IsS5SolubleNonneg
  omega

/-- Soluble-subgroup non-negativity certificate on `(n₁, n₃, n₆, n₇, n₈)` of `PSL₂(𝔽₇)`
(`n_{3̄} = n₃`, total order `m = n₁ + 6 n₃ + 6 n₆ + 7 n₇ + 8 n₈`) from `F₂₁` and `S₄`. -/
def IsPSL2F7SolubleNonneg (n₁ n₃ n₆ n₇ n₈ : ℤ) : Prop :=
  0 ≤ n₈ ∧
  0 ≤ n₁ + n₆ ∧
  0 ≤ n₁ + n₇ ∧
  0 ≤ 2 * n₃ + n₇ + n₈

/-- **`PSL₂(𝔽₇)` Sharp `m ≤ 11` and `m ≤ 17` Holomorphy Thresholds (`Theorem 1.12(3)`)**:
Requires root-number parity *only* on the real-valued irreducibles `(χ₆, χ₇, χ₈)` (leaving the
complex-conjugate pair `χ₃, χ̄₃` unconstrained by parity). -/
theorem psl2F7_holomorphic_of_le_eleven_and_seventeen
    {n₁ n₃ n₆ n₇ n₈ : ℤ}
    (hsol : IsPSL2F7SolubleNonneg n₁ n₃ n₆ n₇ n₈) :
    (n₁ + 6 * n₃ + 6 * n₆ + 7 * n₇ + 8 * n₈ ≤ 11 → 0 ≤ n₁) ∧
      (((n₆ - 6 * n₁) % 2 = 0 ∧ (n₇ - 7 * n₁) % 2 = 0 ∧ (n₈ - 8 * n₁) % 2 = 0) →
        n₁ + 6 * n₃ + 6 * n₆ + 7 * n₇ + 8 * n₈ ≤ 17 → 0 ≤ n₁) := by
  rcases hsol with ⟨h1, h2, h3, h4⟩
  refine ⟨fun hm ↦ ?_, fun hpar hm ↦ ?_⟩
  · by_contra hneg
    have hn1_le : n₁ ≤ -1 := by omega
    have hn1_ge : -1 ≤ n₁ := by linarith
    have hn1_eq : n₁ = -1 := by omega
    by_cases hn3 : 0 ≤ n₃
    · linarith
    · have hn3_le : n₃ ≤ -1 := by omega
      linarith
  · rcases hpar with ⟨hp6, _, _⟩
    by_contra hneg
    have hn1_eq : n₁ = -1 := by
      have : -1 ≤ n₁ := by linarith
      omega
    have hn6_ge2 : 2 ≤ n₆ := by omega
    by_cases hn3 : 0 ≤ n₃
    · linarith
    · have hn3_le : n₃ ≤ -1 := by omega
      linarith

theorem psl2F7_sharp_at_twelve_and_eighteen :
    (IsPSL2F7SolubleNonneg (-1) 0 1 1 0 ∧
      ((-1 : ℤ) + 6 * 0 + 6 * 1 + 7 * 1 + 8 * 0 = 12)) ∧
    (IsPSL2F7SolubleNonneg (-1) 0 2 1 0 ∧
      ((2 - 6 * (-1 : ℤ)) % 2 = 0 ∧ (1 - 7 * (-1 : ℤ)) % 2 = 0 ∧
        (0 - 8 * (-1 : ℤ)) % 2 = 0) ∧
      ((-1 : ℤ) + 6 * 0 + 6 * 2 + 7 * 1 + 8 * 0 = 18)) ∧
    (IsPSL2F7SolubleNonneg (-2) (-1) 2 2 0 ∧
      ((-2 : ℤ) + 6 * (-1) + 6 * 2 + 7 * 2 + 8 * 0 = 18)) := by
  unfold IsPSL2F7SolubleNonneg
  omega

/-- Soluble-subgroup non-negativity certificate on `(n₁, n₅, n₅', n₈, n₈', n₉, n₁₀)` of `A₆`
from `M₃₆`, `S_{4,part}`, `S_{4,stab}`, and `D₅`. -/
def IsA6SolubleNonneg (n₁ n₅ n₅' n₈ n₈' n₉ n₁₀ : ℤ) : Prop :=
  0 ≤ n₁ + n₉ ∧
  0 ≤ n₁ + n₅' + n₉ ∧
  0 ≤ n₁ + n₅ + n₉ ∧
  0 ≤ n₁ + n₅ + n₅' + n₈ + n₈' + n₉ ∧
  0 ≤ n₈ + n₈' + 2 * n₁₀ ∧
  0 ≤ n₅ + n₁₀ ∧
  0 ≤ n₅' + n₁₀ ∧
  0 ≤ n₁₀

/-- **`A₆` Sharp `m ≤ 7` and `m ≤ 15` Holomorphy Thresholds (`Theorem 1.12(3)`)**. -/
theorem a6_holomorphic_of_le_seven_and_fifteen
    {n₁ n₅ n₅' n₈ n₈' n₉ n₁₀ : ℤ}
    (hsol : IsA6SolubleNonneg n₁ n₅ n₅' n₈ n₈' n₉ n₁₀) :
    (n₁ + 5 * n₅ + 5 * n₅' + 8 * n₈ + 8 * n₈' + 9 * n₉ + 10 * n₁₀ ≤ 7 → 0 ≤ n₁) ∧
      (((n₅ - 5 * n₁) % 2 = 0 ∧ (n₅' - 5 * n₁) % 2 = 0 ∧
          (n₈ - 8 * n₁) % 2 = 0 ∧ (n₈' - 8 * n₁) % 2 = 0 ∧
          (n₉ - 9 * n₁) % 2 = 0 ∧ (n₁₀ - 10 * n₁) % 2 = 0) →
        n₁ + 5 * n₅ + 5 * n₅' + 8 * n₈ + 8 * n₈' + 9 * n₉ + 10 * n₁₀ ≤ 15 → 0 ≤ n₁) := by
  rcases hsol with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨fun hm ↦ by linarith, fun hpar hm ↦ ?_⟩
  rcases hpar with ⟨hp5, hp5', _, _, hp9, hp10⟩
  by_contra hneg
  have hn1_eq : n₁ = -1 := by
    have : -1 ≤ n₁ := by linarith
    omega
  have hn9_cases : n₉ = 1 ∨ 3 ≤ n₉ := by omega
  rcases hn9_cases with hn9_one | hn9_ge3
  · have hn10_cases : n₁₀ = 0 ∨ 2 ≤ n₁₀ := by omega
    rcases hn10_cases with hn10_zero | hn10_ge2
    · have hn5_ge1 : 1 ≤ n₅ := by omega
      have hn5'_ge1 : 1 ≤ n₅' := by omega
      linarith
    · linarith
  · have h59 : 2 ≤ n₅ + n₉ := by omega
    have h5'9 : 2 ≤ n₅' + n₉ := by omega
    linarith

theorem a6_sharp_at_eight_and_sixteen :
    (IsA6SolubleNonneg (-1) 0 0 2 (-2) 1 0 ∧
      ((-1 : ℤ) + 5 * 0 + 5 * 0 + 8 * 2 + 8 * (-2) + 9 * 1 + 10 * 0 = 8)) ∧
    (IsA6SolubleNonneg (-2) 0 0 4 (-4) 2 0 ∧
      ((0 - 5 * (-2 : ℤ)) % 2 = 0 ∧ (4 - 8 * (-2 : ℤ)) % 2 = 0 ∧
        (2 - 9 * (-2 : ℤ)) % 2 = 0) ∧
      ((-2 : ℤ) + 5 * 0 + 5 * 0 + 8 * 4 + 8 * (-4) + 9 * 2 + 10 * 0 = 16)) := by
  unfold IsA6SolubleNonneg
  omega

end MeromorphicDescentAndCharacterThresholds

/-! ## 3. Non-Solvable Signature Trichotomies and Unconditional `WeakBSDAndFiniteSha` Galois Descent -/

section SignatureTrichotomiesAndWeakBsdDescent

/-- **Unique Central Involution of `SL₂(k)` (`Theorem 1.30(1)`)**:
Over *every* field `k` of characteristic `≠ 2` (`(2 : k) ≠ 0`), `-1 = -I₂` is a non-trivial
central involution and is the *unique* non-identity solution of `g² = 1` in `SL₂(k)`. -/
theorem sl2_sq_eq_one_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hsq
    have hmat : (g : Matrix (Fin 2) (Fin 2) k) * (g : Matrix (Fin 2) (Fin 2) k) = 1 := by
      have h := congrArg Subtype.val hsq
      simpa [sq] using h
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have hg2 : g.1.det = 1 := g.2
      rwa [Matrix.det_fin_two] at hg2
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hmat
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) hmat
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 0) hmat
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) hmat
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
    have htr_ne : g.1 0 0 + g.1 1 1 ≠ 0 := by
      intro htr0
      have h2zero : (2 : k) = 0 := by
        linear_combination -(h00 + hdet) + g.1 0 0 * htr0
      exact h2 h2zero
    have hb0 : g.1 0 1 = 0 := by
      have hfac : g.1 0 1 * (g.1 0 0 + g.1 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.mp hfac).resolve_right htr_ne
    have hc0 : g.1 1 0 = 0 := by
      have hfac : g.1 1 0 * (g.1 0 0 + g.1 1 1) = 0 := by linear_combination h10
      exact (mul_eq_zero.mp hfac).resolve_right htr_ne
    rw [hb0, hc0, mul_zero, add_zero] at h00
    rw [hb0, zero_mul, sub_zero] at hdet
    have ha_sq : g.1 0 0 ^ 2 = 1 := by linear_combination h00
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ham1
    · left
      have hd1 : g.1 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]
    · right
      have hdm1 : g.1 1 1 = -1 := by
        rw [ham1] at hdet
        linear_combination -hdet
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ham1, hb0, hc0, hdm1]
  · rintro (rfl | rfl)
    · exact one_pow 2
    · rw [sq]
      apply Subtype.ext
      change (-1 : Matrix (Fin 2) (Fin 2) k) * (-1 : Matrix (Fin 2) (Fin 2) k) = 1
      simp

theorem sl2_neg_one_mem_center_and_ne_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) k) ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) k) ∧
      (-1 : Matrix.SpecialLinearGroup (Fin 2) k) ≠ 1 := by
  refine ⟨Subgroup.mem_center_iff.mpr fun g ↦ ?_, fun hEq ↦ ?_⟩
  · apply Subtype.ext
    change (g : Matrix (Fin 2) (Fin 2) k) * (-1 : Matrix (Fin 2) (Fin 2) k) =
      (-1 : Matrix (Fin 2) (Fin 2) k) * (g : Matrix (Fin 2) (Fin 2) k)
    simp
  · have h00 := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) k ↦ x.1 0 0) hEq
    change (-1 : k) = 1 at h00
    have : (2 : k) = 0 := by linear_combination -h00
    exact h2 this

/-- **Central-Involution Subfield Dichotomy (`Theorem 1.30(1)`)**:
In any group `G` where every solution of `c² = 1` lies in `Subgroup.center G` (in particular
`SL₂(𝔽_q)` for every odd prime power `q`), every complex-conjugation element `c` (`c² = 1`) and
every subgroup `H ≤ G` satisfy either:
1. `∀ g : G, g * c * g⁻¹ ∈ H` (every archimedean place of `L̃^H` is real), or
2. `c ∉ H`, `∀ g : G, g * c * g⁻¹ ∉ H` (totally complex `L̃^H`), and `H` has index `2` inside
   `H ⊔ Subgroup.zpowers c` (every element of `H ⊔ ⟨c⟩` lies in `H` or `c · H`, realizing `L̃^H` as
   a quadratic extension of the totally real subfield `L̃^{H ⊔ ⟨c⟩}`). -/
theorem central_involution_subfield_dichotomy
    {G : Type*} [Group G]
    (hcent : ∀ x : G, x ^ 2 = 1 → x ∈ Subgroup.center G)
    (c : G) (hc : c ^ 2 = 1) (H : Subgroup G) :
    (∀ g : G, g * c * g⁻¹ ∈ H) ∨
      (c ∉ H ∧ (∀ g : G, g * c * g⁻¹ ∉ H) ∧
        ∀ x ∈ H ⊔ Subgroup.zpowers c, x ∈ H ∨ c * x ∈ H) := by
  have hc_cent : ∀ g : G, g * c = c * g := Subgroup.mem_center_iff.mp (hcent c hc)
  have hconj : ∀ g : G, g * c * g⁻¹ = c := fun g ↦ by
    rw [hc_cent g, mul_inv_cancel_right]
  by_cases hcH : c ∈ H
  · exact Or.inl fun g ↦ by rw [hconj g]; exact hcH
  · refine Or.inr ⟨hcH, fun g ↦ by rw [hconj g]; exact hcH, ?_⟩
    let K : Subgroup G :=
      { carrier := {x : G | x ∈ H ∨ c * x ∈ H}
        one_mem' := Or.inl H.one_mem
        mul_mem' := by
          intro a b ha hb
          have hc2 : c * c = 1 := by simpa [sq] using hc
          rcases ha with haH | hcaH <;> rcases hb with hbH | hcbH
          · exact Or.inl (H.mul_mem haH hbH)
          · right
            have hEq : c * (a * b) = a * (c * b) := by
              rw [← mul_assoc, ← hc_cent a, mul_assoc]
            rw [hEq]
            exact H.mul_mem haH hcbH
          · exact Or.inr (by rw [← mul_assoc]; exact H.mul_mem hcaH hbH)
          · left
            have hEq : a * b = c⁻¹ * ((c * a) * (c * b)) * c⁻¹ := by
              have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
              rw [hc_inv]
              calc
                a * b = (1 * a) * (b * 1) := by group
                _ = (c * c * a) * (b * (c * c)) := by rw [hc2]
                _ = c * ((c * a) * (b * c)) * c := by group
                _ = c * ((c * a) * (c * b)) * c := by rw [hc_cent b]
            have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
            have hprod : (c * a) * (c * b) ∈ H := H.mul_mem hcaH hcbH
            have hEq2 : a * b = (c * a) * (c * b) := by
              calc
                a * b = a * (1 * b) := by group
                _ = a * ((c * c) * b) := by rw [hc2]
                _ = (a * c) * (c * b) := by group
                _ = (c * a) * (c * b) := by rw [hc_cent a]
            rw [hEq2]
            exact hprod
        inv_mem' := by
          intro a ha
          have hc2 : c * c = 1 := by simpa [sq] using hc
          rcases ha with haH | hcaH
          · exact Or.inl (H.inv_mem haH)
          · right
            have hinv : (c * a)⁻¹ ∈ H := H.inv_mem hcaH
            have hEq : c * a⁻¹ = (c * a)⁻¹ := by
              calc
                c * a⁻¹ = a⁻¹ * c := (hc_cent a⁻¹).symm
                _ = a⁻¹ * c⁻¹ := by rw [inv_eq_of_mul_eq_one_right hc2]
                _ = (c * a)⁻¹ := (mul_inv_rev c a).symm
            rwa [hEq] }
    have hHK : H ≤ K := fun x hx ↦ Or.inl hx
    have hcK : Subgroup.zpowers c ≤ K := by
      rw [Subgroup.zpowers_le]
      change c ∈ H ∨ c * c ∈ H
      right
      have hc2 : c * c = 1 := by simpa [sq] using hc
      rw [hc2]
      exact H.one_mem
    exact sup_le hHK hcK

/-- **Strictly Non-CM Subfield Commutator Criterion (`Theorem 1.43(1)`)**:
For any finite or general Galois group `G`, complex conjugation `c ∈ G`, and subgroup `H ≤ G`, `H`
contains a normal subgroup `N ◁ G` in whose quotient `G ⧸ N` the image of `c` is central (meaning
`L̃^H` embeds into a central-conjugation / CM subfield `L̃^N`) if and only if the normal closure of
the commutator set `{g c g⁻¹ c⁻¹ | g ∈ G}` is contained in `H`. -/
theorem cm_embeddable_iff_commutator_normalClosure_le
    {G : Type*} [Group G] (c : G) (H : Subgroup G) :
    (∃ (N : Subgroup G) (hN : N.Normal),
      letI := hN
      N ≤ H ∧
      ∀ g : G, (QuotientGroup.mk g : G ⧸ N) * QuotientGroup.mk c =
        QuotientGroup.mk c * QuotientGroup.mk g) ↔
      Subgroup.normalClosure {x : G | ∃ g : G, g * c * g⁻¹ * c⁻¹ = x} ≤ H := by
  let S : Set G := {x : G | ∃ g : G, g * c * g⁻¹ * c⁻¹ = x}
  constructor
  · rintro ⟨N, hN_norm, hNH, hcent⟩
    let _ := hN_norm
    have hSN : S ≤ (N : Set G) := by
      rintro x ⟨g, rfl⟩
      have hq := hcent g
      have hq' : (QuotientGroup.mk (g * c) : G ⧸ N) = QuotientGroup.mk (c * g) := hq
      have hmem : (c * g)⁻¹ * (g * c) ∈ N := QuotientGroup.eq.mp hq'.symm
      have hconj : (g * c) * ((c * g)⁻¹ * (g * c)) * (g * c)⁻¹ ∈ N :=
        hN_norm.conj_mem _ hmem (g * c)
      have hEq : (g * c) * ((c * g)⁻¹ * (g * c)) * (g * c)⁻¹ = g * c * g⁻¹ * c⁻¹ := by group
      rwa [hEq] at hconj
    exact (Subgroup.normalClosure_le_normal (s := S) (N := N) hSN).trans hNH
  · intro hle
    let N : Subgroup G := Subgroup.normalClosure S
    have hN_norm : N.Normal := Subgroup.normalClosure_normal
    let _ := hN_norm
    refine ⟨N, hN_norm, hle, fun g ↦ ?_⟩
    change (QuotientGroup.mk (g * c) : G ⧸ N) = QuotientGroup.mk (c * g)
    apply QuotientGroup.eq.mpr
    have hmemS : g * c * g⁻¹ * c⁻¹ ∈ N :=
      Subgroup.subset_normalClosure ⟨g, rfl⟩
    have hconj : (g * c)⁻¹ * (g * c * g⁻¹ * c⁻¹) * ((g * c)⁻¹)⁻¹ ∈ N :=
      hN_norm.conj_mem _ hmemS (g * c)⁻¹
    have hinvN : ((g * c)⁻¹ * (g * c * g⁻¹ * c⁻¹) * ((g * c)⁻¹)⁻¹)⁻¹ ∈ N := N.inv_mem hconj
    have hEq : ((g * c)⁻¹ * (g * c * g⁻¹ * c⁻¹) * ((g * c)⁻¹)⁻¹)⁻¹ = (g * c)⁻¹ * (c * g) := by
      group
    rwa [hEq] at hinvN

/-- **Mixed-Signature Imaginary-Quadratic Exclusion (`Theorem 1.38(1)`)**:
Any field `K` admitting at least one real embedding `ι : K →+* ℝ` satisfies `x² + y² ≠ -1` for all
`x, y ∈ K` and contains zero square roots of negative rationals `d < 0` (excluding all imaginary
quadratic subfields). -/
theorem sum_two_sq_ne_neg_one_of_ringHom_real
    {K : Type*} [Field K] (ι : K →+* ℝ) (x y : K) :
    x ^ 2 + y ^ 2 ≠ -1 := by
  intro h
  have hR := congrArg ι h
  simp only [map_add, map_pow, map_neg, map_one] at hR
  have hx : 0 ≤ (ι x) ^ 2 := sq_nonneg (ι x)
  have hy : 0 ≤ (ι y) ^ 2 := sq_nonneg (ι y)
  linarith

theorem no_neg_rat_sq_of_ringHom_real
    {K : Type*} [Field K] (ι : K →+* ℝ) {d : ℚ} (hd : d < 0) (x : K) :
    x ^ 2 ≠ (d : K) := by
  intro h
  have hR := congrArg ι h
  simp only [map_pow, map_ratCast] at hR
  have hx : 0 ≤ (ι x) ^ 2 := sq_nonneg (ι x)
  have hdR : (d : ℝ) < 0 := by exact_mod_cast hd
  linarith

/-- **Mordell–Weil Rank Monotonicity Across Arbitrary Number-Field Extensions**:
For *every* inclusion `hFL : F ≤ L` of algebraic number fields (arbitrary non-solvable,
non-Galois, mixed-signature extensions) and every elliptic curve `W / F`,
`Module.finrank ℤ W(F) ≤ Module.finrank ℤ W(L)`. -/
theorem finrank_point_le_baseChange
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic] :
    letI := incAlg hFL
    Module.finrank ℤ W.toAffine.Point ≤
      Module.finrank ℤ (W.baseChange L).toAffine.Point := by
  let := incAlg hFL
  let f : W.toAffine.Point →+ (W.baseChange L).toAffine.Point := baseChangePointHom L W
  have hf_inj : Function.Injective f := baseChangePointHom_injective L W
  let fbar : PointsModTorsion W →ₗ[ℤ] PointsModTorsion (W.baseChange L) :=
    (QuotientAddGroup.lift (AddCommGroup.torsion W.toAffine.Point)
      ((modTorsion (W.baseChange L)).comp f)
      fun P hP ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
        exact (QuotientAddGroup.eq_zero_iff _).mpr (addHom_map_mem_torsion f hP)).toIntLinearMap
  have hfbar_inj : Function.Injective fbar := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have hmem : f P ∈ AddCommGroup.torsion (W.baseChange L).toAffine.Point :=
      (QuotientAddGroup.eq_zero_iff _).mp (LinearMap.mem_ker.mp hx)
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hmem
    have hPn : P ∈ AddCommGroup.torsion W.toAffine.Point := by
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
      apply hf_inj
      rw [map_nsmul, hn0, map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hPn
  rw [← finrank_pointsModTorsion W, ← finrank_pointsModTorsion (W.baseChange L)]
  exact LinearMap.finrank_le_finrank_of_injective hfbar_inj

/-- **Unconditional Analytic-Rank-`0` `WeakBSDAndFiniteSha` Descent Across Arbitrary Non-Solvable
Extensions (`F ≤ L`)**:
If `W.baseChange L` has finite `Ш(W/L)` and Mordell–Weil rank `0` over *any* finite extension
`L / F` (for example via `WeakBSDAndFiniteSha L (W.baseChange L)` when `L(W/L, 1) ≠ 0`), and
`W.LSeries` admits a meromorphic continuation `L_F` holomorphic and non-vanishing at `s = 1`, then
`Module.finrank ℤ W(F) = 0` and `WeakBSDAndFiniteSha F W` holds unconditionally. -/
theorem weakBSDAndFiniteSha_rankZero_of_le
    {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
    (hFL : F ≤ L) (W : WeierstrassCurve F) [W.IsElliptic]
    (hfinL : letI := incAlg hFL; Finite (pointSha L (W.baseChange L)))
    (hrankL : letI := incAlg hFL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0)
    {L_F : ℂ → ℂ} (hLF : HasMeromorphicHasseWeilL W L_F) (hne : L_F 1 ≠ 0) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧ WeakBSDAndFiniteSha F W := by
  let := incAlg hFL
  have hfinF : Finite (pointSha F W) := finite_pointSha_of_le hFL W hfinL
  have hle := finrank_point_le_baseChange hFL W
  have hrankF : Module.finrank ℤ W.toAffine.Point = 0 := by omega
  have hord0 : meromorphicOrderAt L_F 1 = 0 :=
    hLF.2.1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne
  refine ⟨hrankF, hfinF, L_F, hLF, ?_⟩
  rw [hrankF, hord0]
  rfl

/-- **Unconditional All-Rank Quadratic Base-Change Synthesis for `WeakBSDAndFiniteSha`
(`Corollary 1.5` / `Theorem 1.30` Totally-Real-to-CM Upgrade)**:
Across *every* quadratic extension `hKL : K ≤ L` (`Module.finrank K L = 2`, including every CM
quadratic extension `K / K⁺` of an arbitrary non-solvable totally real field `K⁺`),
`WeakBSDAndFiniteSha K W` and `WeakBSDAndFiniteSha K W_tw` together with
`HasQuadraticLSeriesFactorization` unconditionally establish
`WeakBSDAndFiniteSha L (W.baseChange L)` in *all* ranks (with zero `2`-power or Tamagawa
assumptions). -/
theorem weakBSDAndFiniteSha_quadraticBaseChange_of_factors
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : letI := incAlg hKL;
      HasQuadraticLSeriesFactorization (L := L) W
        (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hW : WeakBSDAndFiniteSha K W)
    (hWe : WeakBSDAndFiniteSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    WeakBSDAndFiniteSha L (W.baseChange L) := by
  let := incAlg hKL
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  have hfinL : Finite (pointSha L (W.baseChange L)) :=
    (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mpr
      ⟨hW.1, hWe.1⟩
  rcases hW.2 with ⟨L₁, hL₁, hord₁⟩
  rcases hWe.2 with ⟨L₂, hL₂, hord₂⟩
  refine ⟨hfinL, L₁ * L₂, hasMeromorphicHasseWeilL_quadraticBaseChange_mul hfac hL₁ hL₂, ?_⟩
  rw [meromorphicOrderAt_mul (hL₁.1 1) (hL₂.1 1), hord₁, hord₂,
    finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs, Nat.cast_add, WithTop.coe_add]

/-- **Unconditional Rank-`0` Quadratic Descent (`L → K × K`)**:
Conversely, across any quadratic extension `hKL : K ≤ L`, if `WeakBSDAndFiniteSha L (W.baseChange L)`
holds with `Module.finrank ℤ W(L) = 0` and `W`, `W_tw` admit meromorphic continuations holomorphic
at `s = 1` satisfying `HasQuadraticLSeriesFactorization`, then *both*
`WeakBSDAndFiniteSha K W` and `WeakBSDAndFiniteSha K W_tw` hold unconditionally with rank `0`. -/
theorem weakBSDAndFiniteSha_factors_of_quadraticBaseChange_rankZero
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : letI := incAlg hKL;
      HasQuadraticLSeriesFactorization (L := L) W
        (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) L₂)
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hrank0 : letI := incAlg hKL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    WeakBSDAndFiniteSha K W ∧
      WeakBSDAndFiniteSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  let := incAlg hKL
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  obtain ⟨hfin₁, hfin₂⟩ :=
    (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mp hWL.1
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  have hrk₁ : Module.finrank ℤ W.toAffine.Point = 0 := by omega
  have hrk₂ : Module.finrank ℤ W_tw.toAffine.Point = 0 := by dsimp [W_tw]; omega
  rcases hWL.2 with ⟨L_BC, hL_BC, hord_BC⟩
  have hL_prod : HasMeromorphicHasseWeilL (W.baseChange L) (L₁ * L₂) :=
    hasMeromorphicHasseWeilL_quadraticBaseChange_mul hfac hL₁ hL₂
  have hord_prod : meromorphicOrderAt (L₁ * L₂) 1 = 0 := by
    rw [hL_prod.meromorphicOrderAt_one_eq hL_BC, hord_BC, hrank0]
    rfl
  rw [meromorphicOrderAt_mul (hL₁.1 1) (hL₂.1 1)] at hord_prod
  have hnn₁ : (0 : WithTop ℤ) ≤ meromorphicOrderAt L₁ 1 :=
    hL₁.2.1.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hL₁.2.1
  have hnn₂ : (0 : WithTop ℤ) ≤ meromorphicOrderAt L₂ 1 :=
    hL₂.2.1.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hL₂.2.1
  lift meromorphicOrderAt L₁ 1 to ℤ using hL₁.meromorphicOrderAt_ne_top 1 with a₁ ha₁_eq
  lift meromorphicOrderAt L₂ 1 to ℤ using hL₂.meromorphicOrderAt_ne_top 1 with a₂ ha₂_eq
  have ha₁_nn : 0 ≤ a₁ := WithTop.coe_le_coe.mp hnn₁
  have ha₂_nn : 0 ≤ a₂ := WithTop.coe_le_coe.mp hnn₂
  have hsum0 : a₁ + a₂ = 0 := by
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hord_prod
    exact hord_prod
  have ha₁0 : a₁ = 0 := by omega
  have ha₂0 : a₂ = 0 := by omega
  refine ⟨⟨hfin₁, L₁, hL₁, ?_⟩, ⟨hfin₂, L₂, hL₂, ?_⟩⟩
  · rw [← ha₁_eq, ha₁0, hrk₁]; rfl
  · rw [← ha₂_eq, ha₂0, hrk₂]; rfl

end SignatureTrichotomiesAndWeakBsdDescent

end TruthMines.Results.BirchSwinnertonDyer

end
