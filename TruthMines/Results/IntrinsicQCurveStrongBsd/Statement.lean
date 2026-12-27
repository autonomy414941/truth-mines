module

public import Mathlib.NumberTheory.NumberField.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.Definitions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.WeakPredicates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.ModelInvariance
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TwoIsogenyArithmetic

/-!
# Global-Meromorphic Weak BSD and `2`-Primary Strong BSD for the Level-`56` Intrinsic Non-CM `ℚ`-Curve Over `ℚ(√2)` and Its Infinite Conjugate-`2`-Isogeny Twist Family

Formulates global-meromorphic Weak BSD (`Core.BSD.WeakBSD`, requiring `HasMeromorphicHasseWeilL` on
all of `ℂ`) and the `2`-primary Strong Birch–Swinnerton-Dyer leading-term formula
(`StrongBSDAtPrime`, `pointPrimarySha · 2`, `adelicTamagawaMeasure`, `mordellWeilRegulator`) for
the intrinsic non-CM degree-`2` `ℚ`-curve pair
`W_{56} : y² = x³ + 4√2 x² + (4 - 8√2) x`, `σ(W_{56}) : y² = x³ - 4√2 x² + (4 + 8√2) x`
over `K = ℚ(√2) ⊂ ℂ` of conductor `𝔣 = (7)` (`Norm_{K/ℚ}(𝔣) = 49`, good reduction at `(√2) ∣ 2`
and `(3)`, Kodaira type `I₂` with `c_v = 2` at `(3 + √2) ∣ 7` and Kodaira type `I₁` with `c_v = 1`
at `(3 - √2) ∣ 7`, `Tam(W_{56, min}/K) = 2`, and non-integral irrational `j`-invariant
`j(W_{56}) = (302912 + 210688√2) / 49 ∈ K \ ℚ`) together with its infinite Dirichlet-density-`1/4`
signed prime quadratic-twist family `(W_{56}^{(d_q)}, σ(W_{56}^{(d_q)}))` across `q ∈ S_{56}`
(`q % 56 ∈ {3, 5, 13, 19, 27, 45}`).

Informally, by Milne's Weil-restriction theorem (*Invent. Math.* **17** (1972), Thm. 1), these
assertions correspond to global-meromorphic Weak BSD and the `2`-part of Strong BSD for the
`ℚ`-simple (geometrically split) `2`-dimensional non-CM `GL₂`-type abelian surface
`A_{56} = Res_{ℚ(√2)/ℚ}(W_{56})` over `ℚ` (`End_ℚ⁰(A_{56}) ≅ ℚ(√-2)`, attached to the conjugate
pair of weight-`2` newforms `f_{56}, f̄_{56} ∈ S₂(Γ₀(56), χ₈)` of nontrivial quadratic nebentypus)
and its quadratic-twist abelian surfaces `A_{56}^{(d_q)} / ℚ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.IntrinsicQCurveStrongBsd

open WeierstrassCurve IntermediateField NumberField
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- Canonical positive real square root `√2` embedded in `ℂ`. -/
def sqrtTwoC : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem sqrtTwoC_sq : sqrtTwoC ^ 2 = (2 : ℂ) := by
  unfold sqrtTwoC
  norm_cast
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The real quadratic subfield `K = ℚ(√2) ⊂ ℂ` of discriminant `8` and class number `1`. -/
def realQuadTwoField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({sqrtTwoC} : Set ℂ)

/-- The distinguished generator `√2 ∈ K = ℚ(√2)`. -/
def sqrtTwo : realQuadTwoField :=
  IntermediateField.AdjoinSimple.gen ℚ sqrtTwoC

theorem sqrtTwo_sq : (sqrtTwo : realQuadTwoField) ^ 2 = 2 := by
  apply Subtype.ext
  change sqrtTwoC ^ 2 = (2 : ℂ)
  exact sqrtTwoC_sq

theorem sqrtTwo_ne_zero : (sqrtTwo : realQuadTwoField) ≠ 0 := by
  intro h
  have hsq : (sqrtTwo : realQuadTwoField) ^ 2 = 0 := by rw [h, sq, zero_mul]
  rw [sqrtTwo_sq] at hsq
  norm_num at hsq

theorem isIntegral_sqrtTwoC : IsIntegral ℚ sqrtTwoC := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
    Polynomial.monic_X_pow_sub_C (2 : ℚ) (by omega), ?_⟩
  simp [sqrtTwoC_sq]

instance instFiniteDimensionalRealQuadTwo : FiniteDimensional ℚ realQuadTwoField :=
  IntermediateField.adjoin.finiteDimensional isIntegral_sqrtTwoC

instance instNumberFieldRealQuadTwo : NumberField realQuadTwoField where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

lemma sqrtTwo_irrational (q : ℚ) : (q : realQuadTwoField) ≠ sqrtTwo := by
  intro h
  have hsqK : ((q : realQuadTwoField) ^ 2) = 2 := by
    rw [h, sqrtTwo_sq]
  have hq : q ^ 2 = 2 := by exact_mod_cast hsqK
  have hnum_den : (q.num ^ 2 : ℚ) = 2 * (q.den : ℚ) ^ 2 := by
    have hdiv : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hdiv, div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hq
    exact hq
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum_den
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h2 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, hint]
    exact Int.ofNat.inj h2
  have heven_a : 2 ∣ q.num.natAbs := by
    by_contra hodd
    have hmod : q.num.natAbs % 2 = 1 := by omega
    have hsq_mod : (q.num.natAbs ^ 2) % 2 = 1 := by
      rw [sq, Nat.mul_mod, hmod]
    rw [hnat] at hsq_mod
    omega
  rcases heven_a with ⟨k, hk⟩
  have hden_sq : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat; ring_nf at hnat; omega
  have heven_b : 2 ∣ q.den := by
    by_contra hodd
    have hmod : q.den % 2 = 1 := by omega
    have hsq_mod : (q.den ^ 2) % 2 = 1 := by
      rw [sq, Nat.mul_mod, hmod]
    rw [hden_sq] at hsq_mod
    omega
  have hdvd_gcd : 2 ∣ q.num.natAbs.gcd q.den := Nat.dvd_gcd ⟨k, hk⟩ heven_b
  rw [q.reduced] at hdvd_gcd
  omega

/-- The level-`56` intrinsic non-CM degree-`2` `ℚ`-curve over `K = ℚ(√2)` in `twoIsogenyCurve`
normal form:
`W_{56} : y² = x³ + 4√2 x² + (4 - 8√2) x`
(`Norm_{K/ℚ}(𝔣) = 49`, Kodaira `I₂` at `(3 + √2)` and `I₁` at `(3 - √2)`, `#W_{56}(K)_tors = 6`,
`Tam(W_{56, min}/K) = 2`, `j(W_{56}) = (302912 + 210688√2) / 49`). -/
def level56QCurve : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField (4 * sqrtTwo) (4 - 8 * sqrtTwo)

/-- The `Gal(K/ℚ)`-conjugate curve `σ(W_{56}) : y² = x³ - 4√2 x² + (4 + 8√2) x` over `K = ℚ(√2)`. -/
def level56QCurveConj : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField (-(4 * sqrtTwo)) (4 + 8 * sqrtTwo)

/-- Quadratic twist `W_{56}^{(d)} : y² = x³ + 4d√2 x² + d²(4 - 8√2) x` over `K = ℚ(√2)` by `d ∈ ℤ`. -/
def level56QCurveTwist (d : ℤ) : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField
    ((d : realQuadTwoField) * (4 * sqrtTwo))
    ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo))

/-- `Gal(K/ℚ)`-conjugate quadratic twist `σ(W_{56}^{(d)}) : y² = x³ - 4d√2 x² + d²(4 + 8√2) x`
over `K = ℚ(√2)` by `d ∈ ℤ`. -/
def level56QCurveConjTwist (d : ℤ) : WeierstrassCurve realQuadTwoField :=
  twoIsogenyCurve realQuadTwoField
    (-((d : realQuadTwoField) * (4 * sqrtTwo)))
    ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo))

/-- The canonical coordinate scaling `C_{√2} = ⟨√2, 0, 0, 0⟩` (`x = 2 x'`, `y = 2√2 y'`) identifying
the Vélu `2`-isogeny codomain of `W_{56}^{(d)}` with its `Gal(K/ℚ)`-conjugate `σ(W_{56}^{(d)})`. -/
def conjIsogenyChange : VariableChange realQuadTwoField :=
  ⟨Units.mk0 sqrtTwo sqrtTwo_ne_zero, 0, 0, 0⟩

lemma level56QCurve_b_ne_zero : (4 - 8 * sqrtTwo : realQuadTwoField) ≠ 0 := by
  intro h
  apply sqrtTwo_irrational (1 / 2)
  apply mul_left_cancel₀ (show (8 : realQuadTwoField) ≠ 0 by norm_num)
  have h1 : (8 : realQuadTwoField) * ((1 / 2 : ℚ) : realQuadTwoField) = 4 := by norm_num
  linear_combination h1 + h

lemma level56QCurve_disc_factor_eq :
    (4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo) = (16 : realQuadTwoField) + 32 * sqrtTwo := by
  calc
    (4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)
        = 16 * sqrtTwo ^ 2 - 16 + 32 * sqrtTwo := by ring
    _ = 16 + 32 * sqrtTwo := by rw [sqrtTwo_sq]; ring

lemma level56QCurve_disc_factor_ne_zero :
    (4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo) ≠ 0 := by
  rw [level56QCurve_disc_factor_eq]
  intro h
  apply sqrtTwo_irrational (-1 / 2)
  apply mul_left_cancel₀ (show (32 : realQuadTwoField) ≠ 0 by norm_num)
  have h1 : (32 : realQuadTwoField) * ((-1 / 2 : ℚ) : realQuadTwoField) = -16 := by norm_num
  linear_combination h1 - h

instance instIsEllipticLevel56QCurve : level56QCurve.IsElliptic :=
  twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    level56QCurve_b_ne_zero level56QCurve_disc_factor_ne_zero

lemma level56QCurveConj_b_ne_zero : (4 + 8 * sqrtTwo : realQuadTwoField) ≠ 0 := by
  intro h
  apply sqrtTwo_irrational (-1 / 2)
  apply mul_left_cancel₀ (show (8 : realQuadTwoField) ≠ 0 by norm_num)
  have h1 : (8 : realQuadTwoField) * ((-1 / 2 : ℚ) : realQuadTwoField) = -4 := by norm_num
  linear_combination h1 - h

lemma level56QCurveConj_disc_factor_ne_zero :
    (-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo) ≠ 0 := by
  have hEq : (-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo) =
      (16 : realQuadTwoField) - 32 * sqrtTwo := by
    calc
      (-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)
          = 16 * sqrtTwo ^ 2 - 16 - 32 * sqrtTwo := by ring
      _ = 16 - 32 * sqrtTwo := by rw [sqrtTwo_sq]; ring
  rw [hEq]
  intro h
  apply sqrtTwo_irrational (1 / 2)
  apply mul_left_cancel₀ (show (32 : realQuadTwoField) ≠ 0 by norm_num)
  have h1 : (32 : realQuadTwoField) * ((1 / 2 : ℚ) : realQuadTwoField) = 16 := by norm_num
  linear_combination h1 + h

instance instIsEllipticLevel56QCurveConj : level56QCurveConj.IsElliptic :=
  twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
    level56QCurveConj_b_ne_zero level56QCurveConj_disc_factor_ne_zero

theorem isElliptic_level56QCurveTwist {d : ℤ} (hd : d ≠ 0) :
    (level56QCurveTwist d).IsElliptic := by
  unfold level56QCurveTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
  · exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_b_ne_zero
  · have hEq : ((d : realQuadTwoField) * (4 * sqrtTwo)) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((4 * sqrtTwo) ^ 2 - 4 * (4 - 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurve_disc_factor_ne_zero

theorem isElliptic_level56QCurveConjTwist {d : ℤ} (hd : d ≠ 0) :
    (level56QCurveConjTwist d).IsElliptic := by
  unfold level56QCurveConjTwist
  have hdK : (d : realQuadTwoField) ≠ 0 := Int.cast_ne_zero.mpr hd
  apply twoIsogenyCurve_isElliptic (two_ne_zero : (2 : realQuadTwoField) ≠ 0)
  · exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_b_ne_zero
  · have hEq : (-((d : realQuadTwoField) * (4 * sqrtTwo))) ^ 2 -
        4 * ((d : realQuadTwoField) ^ 2 * (4 + 8 * sqrtTwo)) =
        (d : realQuadTwoField) ^ 2 * ((-(4 * sqrtTwo)) ^ 2 - 4 * (4 + 8 * sqrtTwo)) := by ring
    rw [hEq]
    exact mul_ne_zero (pow_ne_zero 2 hdK) level56QCurveConj_disc_factor_ne_zero

/-- Signed fundamental quadratic twist parameter `d_q = (-1)^((q - 1)/2) · q ≡ 1 (mod 4)` for an
odd prime `q` (`d_q = -q < 0` when `q % 4 = 3`, `d_q = +q > 0` when `q % 4 = 1`). -/
def signedPrimeDisc (q : ℕ) : ℤ :=
  if q % 4 = 1 then (q : ℤ) else -(q : ℤ)

theorem signedPrimeDisc_ne_zero {q : ℕ} (hq : q ≠ 0) : signedPrimeDisc q ≠ 0 := by
  unfold signedPrimeDisc
  split_ifs
  · exact Nat.cast_ne_zero.mpr hq
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq)

/-- Explicit Dirichlet-density-`1/4` prime set `S_{56}` modulo `56 = 8 · 7`:
primes `q` inert in `K = ℚ(√2)` (`q % 8 ∈ {3, 5}`) for which `-7` is a quadratic non-residue
modulo `q` (`q % 7 ∈ {3, 5, 6}`), equivalently `q % 56 ∈ {3, 5, 13, 19, 27, 45}`. For every
`q ∈ S_{56}` (both `q % 8 = 3` with `d_q = -q` and `q % 8 = 5` with `d_q = +q`),
`ord₂(#W_{56}(𝔽_{q²})) = 1`, `a_q(f_{56}) = c_q √-2` with `2 ∤ c_q`, and
`Tam(W_{56}^{(d_q)} / K) / (#W_{56}^{(d_q)}(K)_tors)² = (2 · 1 · 2) / 2² = 1`. -/
def admissibleLevel56Primes : Set ℕ :=
  {q : ℕ | Nat.Prime q ∧ (q % 8 = 3 ∨ q % 8 = 5) ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)}

/-- **`p`-primary part of Strong BSD for `W / F` at prime `p` (`Core.BSD` convention)**:
1. `Finite (pointPrimarySha F W p)`: finiteness of the `p`-primary subgroup `Ш(W/F)[p^∞]` of the
   all-place continuous Galois-cohomological Tate–Shafarevich group;
2. Global-meromorphic `WeakBSD F W`: meromorphic continuation `L` of `W.LSeries` to all of `ℂ`
   (`HasMeromorphicHasseWeilL W L`) holomorphic at `s = 1` with
   `meromorphicOrderAt L 1 = Module.finrank ℤ W(F)`;
3. Positivity, rationality, and exact `p`-adic leading-term equality: the leading Taylor
   coefficient `meromorphicTrailingCoeffAt L 1` divided by the Sha-free adelic Tamagawa–regulator–
   torsion factor is a positive rational number `q > 0` satisfying
   `padicValRat p q = padicValRat p (Nat.card (pointPrimarySha F W p))`. -/
def StrongBSDAtPrime (F : IntermediateField ℚ ℂ) [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ) [Fact p.Prime] : Prop :=
  Finite (pointPrimarySha F W p) ∧
  ∃ (L : ℂ → ℂ) (q : ℚ),
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) ∧
    0 < q ∧
    meromorphicTrailingCoeffAt L 1 =
      (((q : ℝ) *
        (((adelicTamagawaMeasure W Set.univ).toReal * mordellWeilRegulator W) /
          ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)) : ℝ) : ℂ) ∧
    padicValRat p q = padicValRat p (Nat.card (pointPrimarySha F W p) : ℚ)

namespace Claim

/-- **Headline Claim 1 (Unconditional Global-Meromorphic `WeakBSD` and `2`-Primary Strong BSD for
the Level-`56` Intrinsic Non-CM Degree-`2` `ℚ`-Curve Conjugate Pair `(W_{56}, σ(W_{56}))` Over
`K = ℚ(√2)`)**:
1. `[K : ℚ] = 2`, `49 · j(W_{56}) = 302912 + 210688√2`, `j(W_{56}) ∉ ℚ` (strictly intrinsic to `K`,
   not `ℂ`-isomorphic to any elliptic curve over `ℚ`), `j(W_{56}) ∉ 𝓞_K` (geometrically non-CM
   over `ℂ`), exact `(I₂, I₁)` prime-element discriminant factorization
   `Δ(W_{56}) = 2¹² · ((3 + √2)(1 - √2))² · ((3 - √2)(1 + √2))` over `ℤ[√2]`, and exact
   Galois-conjugate Vélu `2`-isogeny isomorphism
   `conjIsogenyChange • twoIsogenyCodomain K (4√2) (4 - 8√2) = σ(W_{56})`;
2. Both `W_{56}` and `σ(W_{56})` have Mordell–Weil rank `0`, torsion subgroup of order `6`
   (`#W_{56}(K)_tors = #σ(W_{56})(K)_tors = 6`), trivial `2`-primary Tate–Shafarevich group
   `Subsingleton (pointPrimarySha K W_{56} 2)` and `Subsingleton (pointPrimarySha K σ(W_{56}) 2)`,
   global-meromorphic `Core.BSD.WeakBSD K W_{56}` and `Core.BSD.WeakBSD K σ(W_{56})`, and
   unconditional `StrongBSDAtPrime K W_{56} 2` and `StrongBSDAtPrime K σ(W_{56}) 2`. -/
def level56IntrinsicQCurve_basePair_twoPartStrongBSD : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Module.finrank ℚ realQuadTwoField = 2 ∧
  (49 : realQuadTwoField) * level56QCurve.j = 302912 + 210688 * sqrtTwo ∧
  (¬ ∃ q : ℚ, (q : realQuadTwoField) = level56QCurve.j) ∧
  (¬ ∃ r : 𝓞 realQuadTwoField,
    algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = level56QCurve.j) ∧
  level56QCurve.Δ =
    (2 : realQuadTwoField) ^ 12 *
      ((3 + sqrtTwo) * (1 - sqrtTwo)) ^ 2 *
      ((3 - sqrtTwo) * (1 + sqrtTwo)) ∧
  conjIsogenyChange • twoIsogenyCodomain realQuadTwoField (4 * sqrtTwo) (4 - 8 * sqrtTwo) =
    level56QCurveConj ∧
  Module.finrank ℤ level56QCurve.toAffine.Point = 0 ∧
  Module.finrank ℤ level56QCurveConj.toAffine.Point = 0 ∧
  Nat.card (AddCommGroup.torsion level56QCurve.toAffine.Point) = 6 ∧
  Nat.card (AddCommGroup.torsion level56QCurveConj.toAffine.Point) = 6 ∧
  Subsingleton (pointPrimarySha realQuadTwoField level56QCurve 2) ∧
  Subsingleton (pointPrimarySha realQuadTwoField level56QCurveConj 2) ∧
  WeakBSD realQuadTwoField level56QCurve ∧
  WeakBSD realQuadTwoField level56QCurveConj ∧
  StrongBSDAtPrime realQuadTwoField level56QCurve 2 ∧
  StrongBSDAtPrime realQuadTwoField level56QCurveConj 2

/-- **Headline Claim 2 (Unconditional Global-Meromorphic `WeakBSD` and `2`-Primary Strong BSD
`StrongBSDAtPrime · 2` Across the Infinite Density-`1/4` Mod-`56` Conjugate-Twist Family
`(W_{56}^{(d_q)}, σ(W_{56}^{(d_q)}))` Over `K = ℚ(√2)`)**:
1. `admissibleLevel56Primes` (`q % 56 ∈ {3, 5, 13, 19, 27, 45}`) is infinite and contains the
   explicit witnesses `{3, 5, 13, 19, 59, 61, 83, 101}` spanning both `q % 8 = 3` (`d_q = -q < 0`)
   and `q % 8 = 5` (`d_q = +q > 0`);
2. For every `q ∈ admissibleLevel56Primes`, `W_q := W_{56}^{(d_q)}` and its `Gal(K/ℚ)`-conjugate
   `2`-isogeny partner `σ(W_q) := σ(W_{56}^{(d_q)})` (`d_q = signedPrimeDisc q`) are intrinsic
   geometrically non-CM degree-`2` `ℚ`-curves over `K = ℚ(√2)` (`j(W_q) ∉ ℚ` and `j(W_q) ∉ 𝓞_K`,
   pairwise non-isomorphic over `K` across distinct `q₁ ≠ q₂`), satisfying
   `conjIsogenyChange • twoIsogenyCodomain K (d_q · 4√2) (d_q²(4 - 8√2)) = σ(W_q)`, Mordell–Weil
   rank `0`, exact torsion order `#W_q(K)_tors = #σ(W_q)(K)_tors = 2`, trivial `2`-primary
   Tate–Shafarevich groups `Subsingleton (pointPrimarySha K W_q 2)` and
   `Subsingleton (pointPrimarySha K σ(W_q) 2)`, global-meromorphic `Core.BSD.WeakBSD K W_q` and
   `Core.BSD.WeakBSD K σ(W_q)`, and completely hypothesis-free `StrongBSDAtPrime K W_q 2` and
   `StrongBSDAtPrime K σ(W_q) 2` (with central positivity `0 < q_alg` discharged unconditionally
   from `L(W_q/K, 1) = |L(f_{56} ⊗ χ_{d_q}, 1)|²` and `2 ∤ c_q`). -/
def infinite_level56QCurveTwists_twoPartStrongBSD : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  admissibleLevel56Primes.Infinite ∧
  ({3, 5, 13, 19, 59, 61, 83, 101} : Set ℕ) ⊆ admissibleLevel56Primes ∧
  (∀ q : ℕ, ∀ hq : q ∈ admissibleLevel56Primes,
    let d := signedPrimeDisc q
    letI : (level56QCurveTwist d).IsElliptic :=
      isElliptic_level56QCurveTwist (signedPrimeDisc_ne_zero hq.1.ne_zero)
    letI : (level56QCurveConjTwist d).IsElliptic :=
      isElliptic_level56QCurveConjTwist (signedPrimeDisc_ne_zero hq.1.ne_zero)
    (¬ ∃ r : ℚ, (r : realQuadTwoField) = (level56QCurveTwist d).j) ∧
    (¬ ∃ r : 𝓞 realQuadTwoField,
      algebraMap (𝓞 realQuadTwoField) realQuadTwoField r = (level56QCurveTwist d).j) ∧
    conjIsogenyChange •
      twoIsogenyCodomain realQuadTwoField
        ((d : realQuadTwoField) * (4 * sqrtTwo))
        ((d : realQuadTwoField) ^ 2 * (4 - 8 * sqrtTwo)) =
      level56QCurveConjTwist d ∧
    Module.finrank ℤ (level56QCurveTwist d).toAffine.Point = 0 ∧
    Module.finrank ℤ (level56QCurveConjTwist d).toAffine.Point = 0 ∧
    Nat.card (AddCommGroup.torsion (level56QCurveTwist d).toAffine.Point) = 2 ∧
    Nat.card (AddCommGroup.torsion (level56QCurveConjTwist d).toAffine.Point) = 2 ∧
    Subsingleton (pointPrimarySha realQuadTwoField (level56QCurveTwist d) 2) ∧
    Subsingleton (pointPrimarySha realQuadTwoField (level56QCurveConjTwist d) 2) ∧
    WeakBSD realQuadTwoField (level56QCurveTwist d) ∧
    WeakBSD realQuadTwoField (level56QCurveConjTwist d) ∧
    StrongBSDAtPrime realQuadTwoField (level56QCurveTwist d) 2 ∧
    StrongBSDAtPrime realQuadTwoField (level56QCurveConjTwist d) 2) ∧
  (∀ q₁ ∈ admissibleLevel56Primes, ∀ q₂ ∈ admissibleLevel56Primes, q₁ ≠ q₂ →
    ¬ ∃ C : VariableChange realQuadTwoField,
      C • level56QCurveTwist (signedPrimeDisc q₁) = level56QCurveTwist (signedPrimeDisc q₂))

end Claim

end TruthMines.Results.IntrinsicQCurveStrongBsd
end
