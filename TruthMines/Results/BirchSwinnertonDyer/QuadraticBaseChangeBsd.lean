module

public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange
public import TruthMines.Results.BirchSwinnertonDyer.AnalyticGerm
public import TruthMines.Results.BirchSwinnertonDyer.ModelInvariance

/-!
# Quadratic Base-Change Compatibility of `StrongBSD` and Regulator-Free Invariant Ratio

Formalizes the quadratic base-change compatibility laws for `StrongBSD` across any quadratic
extension `L / K` of algebraic number fields (`Module.finrank K L = 2`) for an elliptic curve
`W / K` with short Weierstrass model `C • W = shortWeierstrassCurve A B` and quadratic twist
`W_tw = shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)`:

1. **Analytic Continuation & Order/Leading-Coefficient Factorization**:
   Whenever `(W.baseChange L).LSeries` factors on `{3 / 2 < s.re}` as `W.LSeries * W_tw.LSeries`
   (`HasQuadraticLSeriesFactorization`), meromorphic continuations `L₁` of `W.LSeries` and `L₂` of
   `W_tw.LSeries` multiply to a meromorphic continuation `L₁ * L₂` of `(W.baseChange L).LSeries`
   holomorphic at `s = 1`, with additive vanishing order and multiplicative trailing coefficient.
2. **Weak BSD Inheritance (`weakBSD_quadraticBaseChange_of_strongBSD`)**:
   Combining `finrank_quadratic_baseChange` (`rk_ℤ W(L) = rk_ℤ W(K) + rk_ℤ W_tw(K)`) with (1),
   `StrongBSD K W` and `StrongBSD K W_tw` unconditionally imply the Weak BSD rank equality
   `meromorphicOrderAt (L₁ * L₂) 1 = Module.finrank ℤ (W.baseChange L).toAffine.Point` over `L`.
3. **Regulator-Free Kramer–Dokchitser Equivalence (`strongBSD_quadraticBaseChange_iff_regulatorFree`)**:
   Using canonical germ uniqueness (`AnalyticGerm.lean`) together with
   `mordellWeilRegulator_quadratic_baseChange` (`4 ^ k * Reg(W/L) = 2 ^ ρ * Reg(W/K) * Reg(W_tw/K)`)
   and `mordellWeilRegulator_pos` to cancel the transcendental Néron–Tate regulators
   `Reg(W/K) * Reg(W_tw/K) > 0`, `StrongBSD L (W.baseChange L)` reduces under `StrongBSD K W` and
   `StrongBSD K W_tw` to `Finite (pointSha L (W.baseChange L))` and an explicit regulator-free
   period–Sha–Tamagawa–torsion identity (together with an existential `k ≤ rk_ℤ W(L)` version
   `strongBSD_quadraticBaseChange_iff_exists_regulatorFree` requiring no external index witness).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BirchSwinnertonDyer

open MeasureTheory Module WeierstrassCurve
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- Factorization of Mathlib's Hasse–Weil `L`-series `(W.baseChange L).LSeries` on the Hasse
half-plane `{3 / 2 < s.re}` as the product of `W.LSeries` and `W_twist.LSeries`. -/
def HasQuadraticLSeriesFactorization {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (W W_twist : WeierstrassCurve K) : Prop :=
  ∀ s : ℂ, (3 : ℝ) / 2 < s.re →
    (W.baseChange L).LSeries s = W.LSeries s * W_twist.LSeries s

/-- Product meromorphic continuation across a quadratic base change. -/
theorem hasMeromorphicHasseWeilL_quadraticBaseChange_mul
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {W W_twist : WeierstrassCurve K} {L₁ L₂ : ℂ → ℂ}
    (hfac : HasQuadraticLSeriesFactorization (L := L) W W_twist)
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL W_twist L₂) :
    HasMeromorphicHasseWeilL (W.baseChange L) (L₁ * L₂) := by
  refine ⟨fun z ↦ (hL₁.1 z).mul (hL₂.1 z), hL₁.2.1.mul hL₂.2.1, fun s hs ↦ ?_⟩
  simp only [Pi.mul_apply, hfac s hs, hL₁.2.2 s hs, hL₂.2.2 s hs]

section AlgebraicQuadraticExtension

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [Algebra K L]

/-- **Weak BSD Rank Inheritance & Leading-Term Factorization Under Quadratic Base Change**:
Given `L / K` quadratic (`finrank K L = 2`), `C • W = shortWeierstrassCurve A B`, quadratic twist
`W_tw = shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)`, and `HasQuadraticLSeriesFactorization`,
`StrongBSD K W` and `StrongBSD K W_tw` yield a meromorphic continuation `L_BC` of
`(W.baseChange L).LSeries` holomorphic at `s = 1` with vanishing order equal to `rk_ℤ W(L)` and
leading Taylor coefficient `bsdLeadingTerm K W * bsdLeadingTerm K W_tw`. -/
theorem weakBSD_quadraticBaseChange_of_strongBSD
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : HasQuadraticLSeriesFactorization (L := L) W
      (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    ∃ L_BC : ℂ → ℂ,
      HasMeromorphicHasseWeilL (W.baseChange L) L_BC ∧
      meromorphicOrderAt L_BC 1 =
        ((Module.finrank ℤ (W.baseChange L).toAffine.Point : ℤ) : WithTop ℤ) ∧
      meromorphicTrailingCoeffAt L_BC 1 =
        (((bsdLeadingTerm K W *
          bsdLeadingTerm K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) : ℝ)) : ℂ) := by
  obtain ⟨_, L₁, hL₁, hord₁, hlead₁⟩ := hW
  obtain ⟨_, L₂, hL₂, hord₂, hlead₂⟩ := hWe
  refine ⟨L₁ * L₂, hasMeromorphicHasseWeilL_quadraticBaseChange_mul hfac hL₁ hL₂, ?_, ?_⟩
  · rw [meromorphicOrderAt_mul (hL₁.1 1) (hL₂.1 1), hord₁, hord₂,
      finrank_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs]
    push_cast
    rfl
  · rw [(hL₁.1 1).meromorphicTrailingCoeffAt_mul (hL₂.1 1), hlead₁, hlead₂]
    push_cast
    rfl

/-- **Exact Leading-Term Product Criterion for Quadratic Base-Change `StrongBSD`**:
Under `HasQuadraticLSeriesFactorization`, `StrongBSD K W`, and `StrongBSD K W_tw`,
`StrongBSD L (W.baseChange L)` holds if and only if `Ш(W/L)` is finite and
`bsdLeadingTerm L (W.baseChange L) = bsdLeadingTerm K W * bsdLeadingTerm K W_tw`. -/
theorem strongBSD_quadraticBaseChange_iff_leadingTerm_mul
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : HasQuadraticLSeriesFactorization (L := L) W
      (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    StrongBSD L (W.baseChange L) ↔
      Finite (pointSha L (W.baseChange L)) ∧
      bsdLeadingTerm L (W.baseChange L) =
        bsdLeadingTerm K W *
          bsdLeadingTerm K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  obtain ⟨L_BC, hL_BC, hord_BC, hlead_BC⟩ :=
    weakBSD_quadraticBaseChange_of_strongBSD d g W C A B e hm he s hs0 hsg hs hfac hW hWe
  constructor
  · rintro ⟨hfin, L', hL', _, hlead'⟩
    refine ⟨hfin, Complex.ofReal_injective ?_⟩
    rw [← hlead', hL'.meromorphicTrailingCoeffAt_one_eq hL_BC, hlead_BC]
  · rintro ⟨hfin, hbsd_eq⟩
    exact ⟨hfin, L_BC, hL_BC, hord_BC, by rw [hbsd_eq, hlead_BC]⟩

/-- **Regulator-Free Kramer–Dokchitser Equivalence for Quadratic Base-Change `StrongBSD`**:
Canceling the strictly positive Néron–Tate regulators `Reg(W/K) * Reg(W_tw/K) > 0` via
`4 ^ k * Reg(W/L) = 2 ^ ρ * Reg(W/K) * Reg(W_tw/K)` (`mordellWeilRegulator_quadratic_baseChange`),
`StrongBSD L (W.baseChange L)` is equivalent (under `StrongBSD K W`, `StrongBSD K W_tw`, and
`HasQuadraticLSeriesFactorization`) to `Finite (pointSha L (W.baseChange L))` together with an
explicit identity involving only `#Ш`, normalized adelic Tamagawa volumes, torsion cardinalities,
and the `2`-power Mordell–Weil sublattice index `4 ^ k / 2 ^ ρ`. -/
theorem strongBSD_quadraticBaseChange_iff_regulatorFree
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : HasQuadraticLSeriesFactorization (L := L) W
      (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    {k : ℕ}
    (hk_reg :
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    StrongBSD L (W.baseChange L) ↔
      Finite (pointSha L (W.baseChange L)) ∧
      ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
        (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
        (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
        ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
      (4 : ℝ) ^ k *
        (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
        (((Nat.card (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) : ℝ) *
          (adelicTamagawaMeasure (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))
            Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion
            (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) : ℝ) ^ 2)) := by
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  rw [strongBSD_quadraticBaseChange_iff_leadingTerm_mul d g W C A B e hm he s hs0 hsg hs
    hfac hW hWe]
  refine and_congr_right fun _ ↦ ?_
  have h4k_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hreg_ne : mordellWeilRegulator W * mordellWeilRegulator W_tw ≠ 0 :=
    mul_ne_zero (mordellWeilRegulator_pos W).ne' (mordellWeilRegulator_pos W_tw).ne'
  unfold bsdLeadingTerm
  change
    (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
      (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal *
      mordellWeilRegulator (W.baseChange L) /
      ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
    ((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal *
        mordellWeilRegulator W /
        ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
      ((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal *
        mordellWeilRegulator W_tw /
        ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2)) ↔
    ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
      (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
      (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
      ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
    (4 : ℝ) ^ k *
      (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
        ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
      (((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal) /
        ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))
  constructor
  · intro heq
    have hmul := congrArg (fun x : ℝ ↦ (4 : ℝ) ^ k * x) heq
    have hlhs :
        (4 : ℝ) ^ k *
          ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal *
            mordellWeilRegulator (W.baseChange L) /
            ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2)) =
        (((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
          (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
          (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2)) *
          (mordellWeilRegulator W * mordellWeilRegulator W_tw) := by
      have h1 :
          (4 : ℝ) ^ k *
            ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
              (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal *
              mordellWeilRegulator (W.baseChange L)) =
          ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
            (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
            (mordellWeilRegulator W * mordellWeilRegulator W_tw) := by
        calc (4 : ℝ) ^ k *
              ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
                (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal *
                mordellWeilRegulator (W.baseChange L))
            = ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
                (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
                ((4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L)) := by ring
          _ = ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
                (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
                (2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
                  mordellWeilRegulator W * mordellWeilRegulator W_tw) := by rw [hk_reg]
          _ = ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
                (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
                (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
                (mordellWeilRegulator W * mordellWeilRegulator W_tw) := by ring
      rw [← mul_div_assoc, h1, mul_div_right_comm]
    have hrhs :
        (4 : ℝ) ^ k *
          (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal *
              mordellWeilRegulator W /
              ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
            ((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal *
              mordellWeilRegulator W_tw /
              ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) =
        ((4 : ℝ) ^ k *
          (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
          (((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) *
          (mordellWeilRegulator W * mordellWeilRegulator W_tw) := by ring
    rw [hlhs, hrhs] at hmul
    exact mul_right_cancel₀ hreg_ne hmul
  · intro hrf
    apply mul_left_cancel₀ h4k_ne
    have hmul := congrArg (fun x : ℝ ↦ x * (mordellWeilRegulator W * mordellWeilRegulator W_tw)) hrf
    calc (4 : ℝ) ^ k *
          ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal *
            mordellWeilRegulator (W.baseChange L) /
            ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2))
        = ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
            ((4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L)) /
            ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) := by
          ring
      _ = ((Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
            (2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
              mordellWeilRegulator W * mordellWeilRegulator W_tw) /
            ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) := by
          rw [hk_reg]
      _ = (((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
            (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2)) *
            (mordellWeilRegulator W * mordellWeilRegulator W_tw) := by ring
      _ = ((4 : ℝ) ^ k *
            (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
              ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
            (((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal) /
              ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) *
            (mordellWeilRegulator W * mordellWeilRegulator W_tw) := hmul
      _ = (4 : ℝ) ^ k *
            (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal *
                mordellWeilRegulator W /
                ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
              ((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal *
                mordellWeilRegulator W_tw /
                ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) := by
          ring

/-- Existential-index corollary combining `mordellWeilRegulator_quadratic_baseChange` directly with
`strongBSD_quadraticBaseChange_iff_regulatorFree`. -/
theorem exists_index_strongBSD_quadraticBaseChange_iff_regulatorFree
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hfac : HasQuadraticLSeriesFactorization (L := L) W
      (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    ∃ k ≤ Module.finrank ℤ (W.baseChange L).toAffine.Point,
      (StrongBSD L (W.baseChange L) ↔
        Finite (pointSha L (W.baseChange L)) ∧
        ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
          (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
          (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
        (4 : ℝ) ^ k *
          (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
          (((Nat.card (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) : ℝ) *
            (adelicTamagawaMeasure (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))
              Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion
              (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) : ℝ) ^ 2))) := by
  have _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  obtain ⟨k, hk_le, hk_reg⟩ :=
    mordellWeilRegulator_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  exact ⟨k, hk_le, strongBSD_quadraticBaseChange_iff_regulatorFree
    d g W C A B e hm he s hs0 hsg hs hfac hW hWe hk_reg⟩

end AlgebraicQuadraticExtension

end TruthMines.Results.BirchSwinnertonDyer
