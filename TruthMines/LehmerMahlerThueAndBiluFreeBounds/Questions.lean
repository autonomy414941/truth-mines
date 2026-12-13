import TruthMines.Frontier
import TruthMines.LehmerMahlerThueAndBiluFreeBounds.ThueSingleClassGrowth
import TruthMines.LehmerMahlerThueAndBiluFreeBounds.OddBoundaryDoubledLifts
import TruthMines.LehmerMahlerThueAndBiluFreeBounds.CompleteBiluFreeSingleClass
import TruthMines.LehmerMahlerThueAndBiluFreeBounds.PigeonholeTwoClassPowerBounds

/-!
# Named Questions and Frontier for Thue-Pigeonhole and Bilu-Free Mahler Measure Bounds

This module registers the settled pure-kernel theorems and open quantitative frontier conjectures
for Mahler measures of monic reciprocal irreducible non-cyclotomic integer polynomials under
single-class (`𝒫_{m, r}`) and two-class alternating (`𝒫_{m, a, b}`) interior-coefficient
congruences, advancing Piyush Kumar Jha and R. Thangadurai, *On Lehmer's Problem*
(`arXiv:2610.33631v1`, October 24, 2026) and Peter Borwein, Edward Dobrowolski, and
Michael J. Mossinghoff, *Lehmer's problem for polynomials with odd coefficients*
(*Annals of Mathematics* **166** (2007), 347–366).

## Settled questions
* `ThueSingleClassUnboundedDeltaGrowthTheorem` (**proved**): breaks the `3 / 2` ceiling of
  Jha–Thangadurai `Corollary 1.1` (which caps `c_{r, m} ≤ 3 / 2` across `δ(m, r) ≥ 3` with
  `2 δ(m, r) < m`) via Thue's 2D pigeonhole congruence and a linear-growth comparison polynomial
  lower bound (`M(P) ≥ |c₀| - 1`), proving the cap-free power law
  `M(P) ≥ (m / (4 ⌊√m⌋))^(4 / 5) ≥ (√m / 4)^(4 / 5)` whenever `m ≥ 17` and
  `δ(m, r) > ⌊√m⌋`, and the modulus-independent lower envelope
  `M(P) ≥ min(max(2, δ - 2), (√(2δ) / 4)^(4 / 5))` across `m ≥ 17` and `δ(m, r) ≥ 3`
  (whose content is asymptotic: `(√(2δ) / 4)^(4 / 5) ≤ 1` for `3 ≤ δ ≤ 8` where `M(P) > 1` is
  trivial, exceeds `1` for `δ ≥ 9`, and diverges as `Ω(δ^(2 / 5)) → +∞` as `δ(m, r) → +∞`; by
  contrast, Jha–Thangadurai `Theorem 1.4` shows `inf_{P ∈ 𝒫_{m, r}} M(P) = O(δ)` across every
  even degree `d ≥ 2`).
* `OddBoundaryDoubledPowerLawTheorem` (**proved**): replaces Jha–Thangadurai `Corollary 1.1`
  along the odd-modulus boundary `m = 2δ + 1 ≥ 7` (`r ∈ {δ + 1, δ + 2}`, where `Corollary 1.1`
  stays below `1.00000138` for all `δ ≥ 3` and tends to `1` as `δ → ∞`, giving `≈ 1.0000005225` at
  `m = 7` and `≈ 1.0000006863` at `m = 9`) with the cap-free growing power law
  `((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and `((2δ + 1) / 6)^(4 / 5) ≤ M(P)` across all `δ ≥ 3`.
* `CompleteBiluFreeSingleClassAndMod3RecordTheorem` (**proved**): improves Jha–Thangadurai
  `Theorem 1.2` and `Theorem 6.2` at `(m, r) = (3, 2)` from `(3√3 / 4)^(2 / 9) ≈ 1.059862` to
  `(3 / 2)^(2 / 5) ≈ 1.17607902` (`(3 / 2)^d ≤ M(P)^(2d + 2)`) via a non-reciprocal triple-lift
  SOS upper bound halving the squared unit-torus bound from `432` to `216`, constructs a
  closed-form elementary resultant constant `biluFreeSingleClassConstant m r > 1` across every
  modulus `m ≥ 2` and every residue `r ∈ ℤ` (re-proving the qualitative gap of Jha–Thangadurai
  `Theorem 1.1` with explicit constants), and proves strict domination over the two-term
  `Corollary 1.1` upper envelope `exp(jhaThangaduraiEtaEnvelope m δ) = exp(min(log(3 / 2), Δ / 40))`
  across all `2 ≤ δ(m, r)` with `2 δ(m, r) < m` (`biluFreeSingleClassConstant` is a
  `Corollary 1.1`-dominating formula rather than a pointwise best-known record across specialized
  classes such as `m = 5, δ = 2` or `r = 3, m ≥ 11` in Jha–Thangadurai Theorems 1.2, 5.1, and 6.1,
  or `(m, r) ∈ {(7, 3), (7, 6)}` in `TruthMines.LehmerMahlerCongruenceBounds`).
* `ThreeDimensionalPigeonholeTwoClassPowerLawTheorem` (**proved**): replaces the non-effective
  Bilu equidistribution argument of Jha–Thangadurai `Theorem 1.3` across all high-residue
  two-class alternating families `𝒫_{m, a, b}` (`m ≥ 217`) via a 3D simultaneous pigeonhole lift
  (`K = ⌊m^(2 / 3)⌋`), establishing `M(P) ≥ min(max(2, δ_a - 1), (m / (6 K))^(2 / 3)) > 1`
  whenever `max(δ_a, δ_b) > K` and the cap-free unbounded power law
  `M(P) ≥ (m / (6 K))^(2 / 3) ≥ (m^(1 / 3) / 6)^(2 / 3) → +∞` whenever `δ_a > K`.

## Open frontier questions (posed in this package)
* `LinearDeltaGrowthSingleClassMahlerConjecture` (new question posed here): whether the universal
  **lower bound** `inf_{P ∈ 𝒫_{m, r}} M(P)` grows linearly in `δ(m, r)` (`M(P) ≥ c · δ(m, r)` for
  an absolute constant `c > 0` across all `m ≥ 2` and `δ(m, r) ≥ 1`). On the upper-bound side,
  Jha–Thangadurai `Theorem 1.4` already constructs monic irreducible reciprocal non-cyclotomic
  polynomials of arbitrary even degree `d ≥ 2` with `A - 1 < M(P) < A` (taking `A = δ + 1` and
  `m ≥ 2δ` gives `P ∈ 𝒫_{m, δ + 1}` with `δ(m, δ + 1) = δ` and `δ < M(P) < δ + 1 = O(δ)` in every
  even degree `d ≥ 2`, while `d = 2, A = δ - 1` under `X ↦ -X` gives
  `δ - 2 < M(X^2 - (δ - 1) X + 1) < δ - 1`). On the lower-bound side, however, `Ω(δ)` growth
  (`M(P) ≥ δ - 2`) is proved only for degree `d = 2`, leaving the `[2 / 5, 1]` lower-bound
  growth-exponent interval between our all-degree Thue-pigeonhole bound `Ω(δ^(2 / 5))` and the
  known `O(δ)` upper bound open once degrees `d ≥ 4` are included.
* `SubPigeonholeTwoClassPowerGrowthConjecture` (new question posed here): whether explicit
  power-law growth `M(P) ≥ c · (twoClassMaxDelta m a b)^α` (`c, α > 0`) holds across all
  degree-`≥ 4` polynomials in `𝒫_{m, a, b}` below the 3D simultaneous pigeonhole barrier
  `twoClassMaxDelta m a b > ⌊m^(2 / 3)⌋`.
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial
open TruthMines.LehmerMahlerCongruenceBounds

namespace TruthMines.LehmerMahlerThueAndBiluFreeBounds

/-! ## Settled questions -/

/-- Thue 2D-pigeonhole unbounded `δ(m, r)`-growth theorem breaking the `3 / 2` ceiling of
Jha–Thangadurai `Corollary 1.1` (`2 δ(m, r) < m`), giving the high-`δ` cap-free power law
`(√m / 4)^(4 / 5) ≤ M(P)` (`δ > ⌊√m⌋`) and the asymptotic `δ`-growth lower bound
`min(max(2, δ - 2), (√(2δ) / 4)^(4 / 5)) ≤ M(P)` (`> 1` for `δ ≥ 9` and `→ +∞` as `δ → +∞`). -/
@[open_question, search_keys "2610.33631" "Jha Thangadurai" "Corollary 1.1" "Thue pigeonhole" "Mahler measure growth"]
def ThueSingleClassUnboundedDeltaGrowthTheorem : Prop :=
  (∀ (m : ℕ) (r : ℤ) (P : ℤ[X]),
    17 ≤ m → Nat.sqrt m < singleClassDelta m r → InSingleResidueClass (m : ℤ) r P →
      ((m : ℝ) / (4 * (Nat.sqrt m : ℝ))) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P ∧
        (Real.sqrt (m : ℝ) / 4) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (m : ℕ) (r : ℤ) (P : ℤ[X]),
    17 ≤ m → 3 ≤ singleClassDelta m r → InSingleResidueClass (m : ℤ) r P →
      min (max (2 : ℝ) ((singleClassDelta m r : ℝ) - 2))
        ((Real.sqrt (2 * (singleClassDelta m r : ℝ)) / 4) ^ ((4 : ℝ) / 5)) ≤
          intMahlerMeasure P)

theorem thueSingleClassUnboundedDeltaGrowthTheorem_proved :
    ThueSingleClassUnboundedDeltaGrowthTheorem :=
  ⟨fun _ _ _ hm hδ hP ↦ thue_single_class_high_delta_mahler_bound hm hδ hP,
   fun _ _ _ hm hδ3 hP ↦ (thue_single_class_unbounded_delta_growth hm hδ3 hP).2⟩

/-- Cap-free odd-modulus boundary doubled-lift power law `((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and
`((2δ + 1) / 6)^(4 / 5) ≤ M(P)` across all `δ ≥ 3` (`m = 2δ + 1 ≥ 7, r ∈ {δ + 1, δ + 2}`). -/
@[open_question, search_keys "2610.33631" "odd modulus boundary" "doubled lift" "Mahler measure"]
def OddBoundaryDoubledPowerLawTheorem : Prop :=
  ∀ (δ : ℕ) (P : ℤ[X]), 3 ≤ δ →
    (InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 1) P ∨
      InSingleResidueClass ((2 * δ + 1 : ℕ) : ℤ) ((δ : ℤ) + 2) P) →
      (((2 * (δ : ℝ) + 1) / 6) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (P.natDegree + 1)) ∧
        (((2 * (δ : ℝ) + 1) / 6) ^ ((4 : ℝ) / 5) ≤ intMahlerMeasure P)

theorem oddBoundaryDoubledPowerLawTheorem_proved :
    OddBoundaryDoubledPowerLawTheorem :=
  fun _ _ hδ hP ↦ hP.elim (odd_boundary_pos_doubled_mahler_bound hδ)
    (odd_boundary_neg_doubled_mahler_bound hδ)

/-- Non-reciprocal triple-lift sharpening `(3 / 2)^(2 / 5) ≤ M(P)` at `(m, r) = (3, 2)` (improving
Jha–Thangadurai `Theorem 1.2` and `Theorem 6.2`'s `(3√3 / 4)^(2 / 9)`), closed-form elementary
resultant constants `biluFreeSingleClassConstant m r > 1` across all `m ≥ 2` and `r ∈ ℤ`
(re-proving the qualitative gap of `Theorem 1.1`), and strict domination over the two-term
`Corollary 1.1` upper envelope `exp(jhaThangaduraiEtaEnvelope m δ)` across all `2 ≤ δ(m, r)` with
`2 δ(m, r) < m`. -/
@[open_question, search_keys "2610.33631" "Theorem 1.1" "Theorem 6.2" "Bilu equidistribution" "modulus 3"]
def CompleteBiluFreeSingleClassAndMod3RecordTheorem : Prop :=
  (∀ P : ℤ[X], InSingleResidueClass 3 2 P →
    ((3 : ℝ) / 2) ^ P.natDegree ≤ (intMahlerMeasure P) ^ (2 * P.natDegree + 2) ∧
      ((3 : ℝ) / 2) ^ ((2 : ℝ) / 5) ≤ intMahlerMeasure P) ∧
  (∀ (m : ℕ) (r : ℤ), 2 ≤ m →
    1 < biluFreeSingleClassConstant m r ∧
      (∀ P : ℤ[X], InSingleResidueClass (m : ℤ) r P →
        biluFreeSingleClassConstant m r ≤ intMahlerMeasure P)) ∧
  (∀ (m : ℕ) (r : ℤ), 2 ≤ singleClassDelta m r → 2 * singleClassDelta m r < m →
    Real.exp (jhaThangaduraiEtaEnvelope m (singleClassDelta m r)) <
      biluFreeSingleClassConstant m r)

theorem completeBiluFreeSingleClassAndMod3RecordTheorem_proved :
    CompleteBiluFreeSingleClassAndMod3RecordTheorem :=
  ⟨fun _ hP ↦ single_class_2_mod_3_nonreciprocal_mahler_bound hP,
   fun _ r hm ↦ biluFreeSingleClassConstant_gt_one_and_le_mahlerMeasure hm r,
   fun _ _ hδ2 h2δ ↦ jhaThangaduraiCorollary11_lt_biluFreeSingleClassConstant hδ2 h2δ⟩

/-- Explicit Bilu-free 3D-pigeonhole Mahler measure lower bound and unbounded power-law growth
`(m / (6 ⌊m^(2 / 3)⌋))^(2 / 3) ≤ M(P)` across all high-residue two-class alternating families
`𝒫_{m, a, b}` (`m ≥ 217`), making Jha–Thangadurai `Theorem 1.3` unconditionally effective and
unbounded in that regime. -/
@[open_question, search_keys "2610.33631" "Theorem 1.3" "two residue classes" "simultaneous pigeonhole" "Mahler measure"]
def ThreeDimensionalPigeonholeTwoClassPowerLawTheorem : Prop :=
  (∀ (m : ℕ) (a b : ℤ), 217 ≤ m → twoClassPigeonholeStep m < twoClassMaxDelta m a b →
    let c := min (max (2 : ℝ) ((twoClassOddDelta m a : ℝ) - 1))
      (((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3))
    1 < c ∧ (∀ P : ℤ[X], InAlternatingResidueClass (m : ℤ) a b P → c ≤ intMahlerMeasure P)) ∧
  (∀ (m : ℕ) (a b : ℤ) (P : ℤ[X]),
    217 ≤ m → twoClassPigeonholeStep m < twoClassOddDelta m a →
      InAlternatingResidueClass (m : ℤ) a b P →
        ((m : ℝ) / (6 * (twoClassPigeonholeStep m : ℝ))) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P ∧
          (((m : ℝ) ^ ((1 : ℝ) / 3)) / 6) ^ ((2 : ℝ) / 3) ≤ intMahlerMeasure P)

theorem threeDimensionalPigeonholeTwoClassPowerLawTheorem_proved :
    ThreeDimensionalPigeonholeTwoClassPowerLawTheorem :=
  ⟨fun _ _ _ hm hδ ↦ pigeonhole_two_class_general_mahler_bound hm hδ,
   fun _ _ _ _ hm hδ hP ↦ pigeonhole_two_class_unbounded_power_law hm hδ hP⟩

/-! ## Open frontier questions (posed in this package) -/

/-- **Linear `δ(m, r)`-Growth Lower-Bound Question for Single-Class Mahler Measures** (new open
question posed in this package):
Does there exist an absolute constant `c > 0` such that `intMahlerMeasure P ≥ c · δ(m, r)` for
every modulus `m ≥ 2`, residue `r ∈ ℤ` with `1 ≤ singleClassDelta m r`, and `P ∈ 𝒫_{m, r}`?
On the upper-bound side, Jha and Thangadurai (`Theorem 1.4`) already establish `A - 1 < M(P) < A`
for monic irreducible reciprocal non-cyclotomic integer polynomials of arbitrary even degree
`d ≥ 2` (so setting `A = δ + 1` with `m ≥ 2δ` produces higher-degree polynomials `P ∈ 𝒫_{m, δ + 1}`
satisfying `δ < M(P) < δ + 1 = O(δ)` in every even degree `d ≥ 2`). On the lower-bound side, linear
growth `M(P) ≥ δ - 2` is proved only at degree `d = 2`, leaving the `[2 / 5, 1]` lower-bound
growth-exponent interval above our Thue-pigeonhole bound `Ω(δ^(2 / 5))` open across even degrees
`d ≥ 4`. -/
@[open_question, search_keys "Mahler measure" "residue class growth" "Lehmer's problem" "asymptotic exponent"]
def LinearDeltaGrowthSingleClassMahlerConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (r : ℤ) (P : ℤ[X]),
      2 ≤ m → 1 ≤ singleClassDelta m r → InSingleResidueClass (m : ℤ) r P →
        c * (singleClassDelta m r : ℝ) ≤ intMahlerMeasure P

/-- **Sub-Pigeonhole Power-Growth Question for Two-Class Alternating Families** (new open question
posed in this package):
Do there exist absolute constants `c > 0` and `α > 0` that bound `intMahlerMeasure P ≥ c · (twoClassMaxDelta m a b)^α`
across every degree-`≥ 4` polynomial `P ∈ 𝒫_{m, a, b}` (`m ≥ 2`, `3 ≤ twoClassMaxDelta m a b`),
extending explicit power-law growth below the 3D simultaneous pigeonhole threshold
`twoClassMaxDelta m a b > ⌊m^(2 / 3)⌋`? -/
@[open_question, search_keys "2610.33631" "alternating residue classes" "Mahler measure growth" "pigeonhole barrier"]
def SubPigeonholeTwoClassPowerGrowthConjecture : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
    ∀ (m : ℕ) (a b : ℤ) (P : ℤ[X]),
      2 ≤ m → 3 ≤ twoClassMaxDelta m a b →
        InAlternatingResidueClass (m : ℤ) a b P → 4 ≤ P.natDegree →
          c * (twoClassMaxDelta m a b : ℝ) ^ α ≤ intMahlerMeasure P

#frontier

end TruthMines.LehmerMahlerThueAndBiluFreeBounds
