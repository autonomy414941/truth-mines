module

public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange
public import TruthMines.Results.BirchSwinnertonDyer.AnalyticGerm
public import TruthMines.Results.BirchSwinnertonDyer.ModelInvariance
public import TruthMines.Results.BirchSwinnertonDyer.ShaBaseChange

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
   `exists_index_strongBSD_quadraticBaseChange_iff_regulatorFree`).
4. **Unconditional `Ш`-Finiteness Elimination & Odd-`#Ш`-Cancelled `2`-Power Tamagawa–Torsion Equivalence**:
   Across any subfield quadratic extension `hKL : K ≤ L`, `ShaBaseChange.lean` discharges
   `Finite (pointSha L (W.baseChange L))` unconditionally from `StrongBSD K W` and
   `StrongBSD K W_tw` (`finite_pointSha_quadraticBaseChange_of_strongBSD`,
   `strongBSD_quadraticBaseChange_iff_regulatorFree_of_le`) and cancels `#Ш(W/K) * #Ш(W_tw/K) > 0`
   via `2 ^ a * #Ш(W/L) = 2 ^ b * (#Ш(W/K) * #Ш(W_tw/K))`, reducing `StrongBSD L (W.baseChange L)`
   to a pure `2`-power ratio of adelic Tamagawa volumes and torsion cardinalities
   (`strongBSD_quadraticBaseChange_iff_tamagawaTorsion_of_le`,
   `exists_two_pow_strongBSD_quadraticBaseChange_iff_tamagawaTorsion_of_le`).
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
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) ∧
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
  exact ⟨k, hk_le, hk_reg, strongBSD_quadraticBaseChange_iff_regulatorFree
    d g W C A B e hm he s hs0 hsg hs hfac hW hWe hk_reg⟩

end AlgebraicQuadraticExtension

section UnconditionalShaSubfieldQuadraticExtension

/-- **Unconditional `Ш`-Finiteness Inheritance Under Quadratic Base Change**:
Across any quadratic subfield extension `hKL : K ≤ L` (`Module.finrank K L = 2`), `StrongBSD K W`
and `StrongBSD K W_tw` unconditionally establish `Finite (pointSha L (W.baseChange L))` (without
requiring `HasQuadraticLSeriesFactorization`). -/
theorem finite_pointSha_quadraticBaseChange_of_strongBSD
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B)
    (he : e ≠ 0) (s : L) (hs0 : s ≠ 0) (hsg : g s = -s)
    (hs : letI := incAlg hKL; s ^ 2 = algebraMap K L e)
    [(shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).IsElliptic]
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    Finite (pointSha L (W.baseChange L)) :=
  (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s hs0 hsg hs).mpr
    ⟨hW.1, hWe.1⟩

/-- **`Ш`-Finiteness-Free Leading-Term Product Criterion for Quadratic Base-Change `StrongBSD`**:
Across any quadratic extension `hKL : K ≤ L` (`Module.finrank K L = 2`), `Finite (pointSha L (W.baseChange L))`
is discharged automatically from `StrongBSD K W` and `StrongBSD K W_tw`, so `StrongBSD L (W.baseChange L)`
is equivalent solely to `bsdLeadingTerm L (W.baseChange L) = bsdLeadingTerm K W * bsdLeadingTerm K W_tw`. -/
theorem strongBSD_quadraticBaseChange_iff_leadingTerm_mul_of_le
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
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    StrongBSD L (W.baseChange L) ↔
      bsdLeadingTerm L (W.baseChange L) =
        bsdLeadingTerm K W *
          bsdLeadingTerm K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) := by
  let := incAlg hKL
  have hfinL : Finite (pointSha L (W.baseChange L)) :=
    finite_pointSha_quadraticBaseChange_of_strongBSD hKL d g W C A B e hm he s hs0 hsg hs hW hWe
  rw [strongBSD_quadraticBaseChange_iff_leadingTerm_mul d g W C A B e hm he s hs0 hsg hs
    hfac hW hWe]
  exact ⟨And.right, fun h ↦ ⟨hfinL, h⟩⟩

/-- **`Ш`-Finiteness-Free & Regulator-Free Equivalence for Quadratic Base-Change `StrongBSD`**:
Discharges `Finite (pointSha L (W.baseChange L))` unconditionally via `ShaBaseChange` and cancels
the Néron–Tate regulators `Reg(W/K) * Reg(W_tw/K) > 0`. -/
theorem strongBSD_quadraticBaseChange_iff_regulatorFree_of_le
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
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    {k : ℕ}
    (hk_reg : letI := incAlg hKL;
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    StrongBSD L (W.baseChange L) ↔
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
  let := incAlg hKL
  have hfinL : Finite (pointSha L (W.baseChange L)) :=
    finite_pointSha_quadraticBaseChange_of_strongBSD hKL d g W C A B e hm he s hs0 hsg hs hW hWe
  rw [strongBSD_quadraticBaseChange_iff_regulatorFree d g W C A B e hm he s hs0 hsg hs
    hfac hW hWe hk_reg]
  exact ⟨And.right, fun h ↦ ⟨hfinL, h⟩⟩

/-- Unconditional existential-index `Ш`-finiteness-free & regulator-free criterion for
`StrongBSD L (W.baseChange L)` across `hKL : K ≤ L`. -/
theorem exists_index_strongBSD_quadraticBaseChange_iff_regulatorFree_of_le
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
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    ∃ k ≤ Module.finrank ℤ (W.baseChange L).toAffine.Point,
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) ∧
      (StrongBSD L (W.baseChange L) ↔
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
  let := incAlg hKL
  have _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  obtain ⟨k, hk_le, hk_reg⟩ :=
    mordellWeilRegulator_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  exact ⟨k, hk_le, hk_reg, strongBSD_quadraticBaseChange_iff_regulatorFree_of_le
    hKL d g W C A B e hm he s hs0 hsg hs hfac hW hWe hk_reg⟩

/-- **Regulator-Free & Odd-`#Ш`-Cancelled Tamagawa–Torsion `2`-Power Equivalence**:
Combining `mordellWeilRegulator_quadratic_baseChange` with `exists_two_pow_card_pointSha_quadraticBaseChange`
(`2 ^ a * #Ш(W/L) = 2 ^ b * (#Ш(W/K) * #Ш(W_tw/K))`) cancels both the Néron–Tate regulators and
`#Ш(W/K) * #Ш(W_tw/K) > 0` (eliminating all odd-primary `#Ш` factors identically), reducing
`StrongBSD L (W.baseChange L)` purely to a `2`-power ratio of adelic Tamagawa volumes and torsion. -/
theorem strongBSD_quadraticBaseChange_iff_tamagawaTorsion_of_le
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
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    {k a b : ℕ}
    (hk_reg : letI := incAlg hKL;
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))
    (hsha : letI := incAlg hKL;
      2 ^ a * Nat.card (pointSha L (W.baseChange L)) =
        2 ^ b * (Nat.card (pointSha K W) *
          Nat.card (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))))) :
    letI := incAlg hKL
    StrongBSD L (W.baseChange L) ↔
      ((2 : ℝ) ^ (b + Module.finrank ℤ (W.baseChange L).toAffine.Point) *
        (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
        ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
      (2 : ℝ) ^ (a + 2 * k) *
        ((adelicTamagawaMeasure W Set.univ).toReal /
          ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
        ((adelicTamagawaMeasure (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) Set.univ).toReal /
          ((Nat.card (AddCommGroup.torsion
            (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) : ℝ) ^ 2)) := by
  let := incAlg hKL
  let W_tw := shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)
  rw [strongBSD_quadraticBaseChange_iff_regulatorFree_of_le hKL d g W C A B e hm he s hs0 hsg hs
    hfac hW hWe hk_reg]
  have _ : Finite (pointSha K W) := hW.1
  have _ : Finite (pointSha K W_tw) := hWe.1
  have _ : Nonempty (pointSha K W) := ⟨0⟩
  have _ : Nonempty (pointSha K W_tw) := ⟨0⟩
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have hshaK_ne : (Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsha_R :
      (2 : ℝ) ^ a * (Nat.card (pointSha L (W.baseChange L)) : ℝ) =
        (2 : ℝ) ^ b * ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by
    exact_mod_cast hsha
  have h4k : (2 : ℝ) ^ a * (4 : ℝ) ^ k = (2 : ℝ) ^ (a + 2 * k) := by
    rw [pow_add, pow_mul]
    norm_num
  have h2br : (2 : ℝ) ^ b * (2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point =
      (2 : ℝ) ^ (b + Module.finrank ℤ (W.baseChange L).toAffine.Point) :=
    (pow_add (2 : ℝ) b _).symm
  have hlhs_factor :
      (2 : ℝ) ^ a *
        (((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
          (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
          (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2)) =
      (((2 : ℝ) ^ (b + Module.finrank ℤ (W.baseChange L).toAffine.Point) *
        (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
        ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2)) *
        ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by
    have hnum :
        (2 : ℝ) ^ a *
          ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
            (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
            (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) =
        ((2 : ℝ) ^ (b + Module.finrank ℤ (W.baseChange L).toAffine.Point) *
          (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
          ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by
      calc (2 : ℝ) ^ a *
            ((2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
              (Nat.card (pointSha L (W.baseChange L)) : ℝ) *
              (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal)
          = ((2 : ℝ) ^ a * (Nat.card (pointSha L (W.baseChange L)) : ℝ)) *
              (2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
              (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal := by ring
        _ = ((2 : ℝ) ^ b * ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ))) *
              (2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point *
              (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal := by rw [hsha_R]
        _ = (((2 : ℝ) ^ b * (2 : ℝ) ^ Module.finrank ℤ (W.baseChange L).toAffine.Point) *
              (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) *
              ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by ring
        _ = _ := by rw [h2br]
    rw [← mul_div_assoc, hnum, mul_div_right_comm]
  have hrhs_factor :
      (2 : ℝ) ^ a *
        ((4 : ℝ) ^ k *
          (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
          (((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal) /
            ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) =
      ((2 : ℝ) ^ (a + 2 * k) *
        ((adelicTamagawaMeasure W Set.univ).toReal /
          ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
        ((adelicTamagawaMeasure W_tw Set.univ).toReal /
          ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) *
        ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by
    calc (2 : ℝ) ^ a *
          ((4 : ℝ) ^ k *
            (((Nat.card (pointSha K W) : ℝ) * (adelicTamagawaMeasure W Set.univ).toReal) /
              ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
            (((Nat.card (pointSha K W_tw) : ℝ) * (adelicTamagawaMeasure W_tw Set.univ).toReal) /
              ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2)))
        = (((2 : ℝ) ^ a * (4 : ℝ) ^ k) *
            ((adelicTamagawaMeasure W Set.univ).toReal /
              ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
            ((adelicTamagawaMeasure W_tw Set.univ).toReal /
              ((Nat.card (AddCommGroup.torsion W_tw.toAffine.Point) : ℝ) ^ 2))) *
            ((Nat.card (pointSha K W) : ℝ) * (Nat.card (pointSha K W_tw) : ℝ)) := by ring
      _ = _ := by rw [h4k]
  constructor
  · intro heq
    have hmul := congrArg (fun x : ℝ ↦ (2 : ℝ) ^ a * x) heq
    rw [hlhs_factor, hrhs_factor] at hmul
    exact mul_right_cancel₀ hshaK_ne hmul
  · intro htt
    apply mul_left_cancel₀ h2a_ne
    rw [hlhs_factor, hrhs_factor]
    exact congrArg (fun x : ℝ ↦ x * ((Nat.card (pointSha K W) : ℝ) *
      (Nat.card (pointSha K W_tw) : ℝ))) htt

/-- Existential `2`-power Tamagawa–torsion equivalence for `StrongBSD L (W.baseChange L)` across
`hKL : K ≤ L`, simultaneously eliminating both the Néron–Tate regulators and `#Ш`. -/
theorem exists_two_pow_strongBSD_quadraticBaseChange_iff_tamagawaTorsion_of_le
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
    (hW : StrongBSD K W)
    (hWe : StrongBSD K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))) :
    letI := incAlg hKL
    ∃ k ≤ Module.finrank ℤ (W.baseChange L).toAffine.Point, ∃ a b : ℕ,
      (4 : ℝ) ^ k * mordellWeilRegulator (W.baseChange L) =
        2 ^ Module.finrank ℤ (W.baseChange L).toAffine.Point * mordellWeilRegulator W *
          mordellWeilRegulator (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)) ∧
      2 ^ a * Nat.card (pointSha L (W.baseChange L)) =
        2 ^ b * (Nat.card (pointSha K W) *
          Nat.card (pointSha K (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)))) ∧
      (StrongBSD L (W.baseChange L) ↔
        ((2 : ℝ) ^ (b + Module.finrank ℤ (W.baseChange L).toAffine.Point) *
          (adelicTamagawaMeasure (W.baseChange L) Set.univ).toReal) /
          ((Nat.card (AddCommGroup.torsion (W.baseChange L).toAffine.Point) : ℝ) ^ 2) =
        (2 : ℝ) ^ (a + 2 * k) *
          ((adelicTamagawaMeasure W Set.univ).toReal /
            ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) *
          ((adelicTamagawaMeasure (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B))
            Set.univ).toReal /
            ((Nat.card (AddCommGroup.torsion
              (shortWeierstrassCurve (e ^ 2 * A) (e ^ 3 * B)).toAffine.Point) : ℝ) ^ 2))) := by
  let := incAlg hKL
  have _ : (shortWeierstrassCurve A B).IsElliptic := hm ▸ (inferInstance : (C • W).IsElliptic)
  obtain ⟨k, hk_le, hk_reg⟩ :=
    mordellWeilRegulator_quadratic_baseChange d g W C A B e hm he s hs0 hsg hs
  obtain ⟨a, b, hsha⟩ :=
    exists_two_pow_card_pointSha_quadraticBaseChange hKL d g W C A B e hm he s hs0 hsg hs
      hW.1 hWe.1
  exact ⟨k, hk_le, a, b, hk_reg, hsha, strongBSD_quadraticBaseChange_iff_tamagawaTorsion_of_le
    hKL d g W C A B e hm he s hs0 hsg hs hfac hW hWe hk_reg hsha⟩

end UnconditionalShaSubfieldQuadraticExtension

end TruthMines.Results.BirchSwinnertonDyer
