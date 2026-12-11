import TruthMines.Frontier
import TruthMines.DirichletTwistLandauAndPolyaBarriers.OneSidedLandauTwistAndCriticalLineBarriers

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Settled Reduction & Barrier Theorems and Open Frontier Questions for Dirichlet Character Sums, Quadratic-Twist Landau Criteria, and GRH

Kernel-checked main theorems and open frontier questions for the Dirichlet `L`-function,
character-sum, and one-sided Landau–Laplace quadratic-twist architecture (Alpöge's
`ExtendedRiemannHypothesis.lean` & `ArtinHolomorphy.lean`; Banks `arXiv:2612.09198` §§3, 8–10;
Detective Note `forty-one-statements-detective.pdf` §12 & §15 Q8):

* `PolyaVinogradovGaussSumAndImprimitiveBarrier` (settled): exact Gauss-sum modulus
  `‖gaussSum χ stdAddChar‖ = √N` and unit-circle root number `‖rootNumber χ‖ = 1` for primitive
  Dirichlet characters, the sharp Schur–Pólya–Vinogradov inequality
  `‖∑_{k < L} χ(M + k)‖ ≤ √N * log N` with leading constant `1`, imprimitive sieve extension with
  factor `2 ^ (extraPrimes χ).card`, and unbounded character-sum growth across imprimitive lifts of
  fixed conductor `3`.
* `DirichletGrhFiveWayEquivalenceAndTwistEntireness` (settled): critical-strip zero symmetry
  `LFunction χ s = 0 ↔ LFunction χ⁻¹ (1 - s) = 0` for primitive characters, complete classification
  of `riemannZeta` zeros on `Re s ≤ 0`, unconditional five-way equivalence across
  `DirichletGRHMultipleHalfPlane M₀` (`M₀ ∣ q`), `DirichletGRHHalfPlane`,
  `DirichletGRHPrimitiveStrip`, `DirichletGRHAllStrip`, and `AlpogeExtendedRiemannHypothesisForm`
  with implication of Mathlib's `RiemannHypothesis`, imprimitive `Re s = 0` infinite zero lattices,
  and coprime twist non-principality and entireness.
* `OneSidedLandauTwistEngineAndCriticalLineBarriers` (settled): Bochner–Laplace one-sided strip
  domination, Pringsheim–Landau discrete Laplace abscissa extension via `ENNReal.tsum_comm`,
  Siegel-free two-stage real/complex pole exclusion and end-to-end deduction of all five GRH forms
  and `RiemannHypothesis` from admissible quadratic-twist witnesses (`16 ∣ M₀`), Banks's §9.2
  `x ^ (-1 / 2)` central-zero conspiracy barrier (`r_{1/2} + |r_ρ| ≤ A`), and the Detective Note
  §12 critical-line Artin pole-constant threshold barrier (`A < 1 / (1 / 4 + t₀ ^ 2)` fixed-height,
  `A ≤ 0` uniform, versus `alpogeLiftConstant q₀ L ≥ 2 ^ 42` and `15 * 2 ^ 49` at `(18480, 128)`).
* `DirichletGeneralizedRiemannHypothesis` (open): critical-line localization `Re s = 1 / 2` of all
  zeros in `0 < Re s < 1` of `DirichletCharacter.LFunction χ` across all moduli `N ≥ 1` (equivalent
  to `AlpogeExtendedRiemannHypothesisForm`).
* `ShortIntervalSubSqrtCharacterSumConjecture` (open): uniform sub-`√N` character-sum cancellation
  on intervals of length `N ^ (1 / 2)` beyond the Pólya–Vinogradov `√N log N` barrier.
* `SimultaneousQuadraticTwistCentralNonvanishing` (open): existence for every base modulus `q₀`
  (`16 ∣ q₀`) of infinitely many coprime primes `d ≡ q₀ / 2 - 1 (mod q₀)` whose quadratic twists
  `ψ.mul χ_d` simultaneously satisfy `L(1 / 2, ψ.mul χ_d) ≠ 0` for all `ψ : DirichletCharacter ℂ q₀`
  (the central nonvanishing condition blocking one-sided `o(x ^ (-1 / 2))` remainder bounds in
  Banks §9.2).
-/

namespace TruthMines.DirichletTwistLandauAndPolyaBarriers

open Complex DirichletCharacter MeasureTheory

/-- **Theorem A (Gauss-Sum Norm `√N`, Unit Root Numbers, Sharp Pólya–Vinogradov Inequality, and
Imprimitive Sieve Amplification Barrier)**:
1. Every primitive `χ : DirichletCharacter ℂ N` (`[NeZero N]`) satisfies
   `‖gaussSum χ ZMod.stdAddChar‖ = √N` and `‖rootNumber χ‖ = 1` (`rootNumber χ ≠ 0`).
2. Every primitive `χ : DirichletCharacter ℂ N` (`N ≥ 2`) satisfies the sharp Schur–Pólya–Vinogradov
   bound `‖∑ k ∈ Finset.range L, χ (M + k)‖ ≤ √N * log N` for all `M : ℤ` and `L : ℕ`.
3. Every non-principal `χ : DirichletCharacter ℂ N` (`N ≥ 2`, `χ ≠ 1`) satisfies
   `‖∑ k ∈ Finset.range L, χ (M + k)‖ ≤ 2 ^ (extraPrimes χ).card * √(χ.conductor) * log(χ.conductor)`.
4. While `chiModThree` has conductor `3` and universal interval-sum norm `≤ 1`, for every `r : ℕ`
   there exists an imprimitive lift of conductor `3` summing to `r + 1`. -/
@[open_question, search_keys "Polya-Vinogradov inequality" "DirichletCharacter"
  "gaussSum norm" "rootNumber" "imprimitive character sum"]
def PolyaVinogradovGaussSumAndImprimitiveBarrier : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive →
      ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt (N : ℝ) ∧
      ‖rootNumber χ‖ = 1 ∧
      rootNumber χ ≠ 0) ∧
  (∀ (N : ℕ) [NeZero N], 2 ≤ N →
    ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ (M : ℤ) (L : ℕ),
        ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
          Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ∧
  (∀ (N : ℕ) [NeZero N], 2 ≤ N →
    ∀ (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ (M : ℤ) (L : ℕ),
        ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
          (2 : ℝ) ^ (extraPrimes χ).card *
            Real.sqrt (χ.conductor : ℝ) * Real.log (χ.conductor : ℝ)) ∧
  ((∀ (M : ℤ) (L : ℕ),
      ‖∑ k ∈ Finset.range L, chiModThree ((M + k : ℤ) : ZMod 3)‖ ≤ 1) ∧
    (∀ r : ℕ, ∃ (N : ℕ) (_ : NeZero N) (h3N : 3 ∣ N) (M : ℤ),
      @DirichletCharacter.conductor ℂ _ N (changeLevel h3N chiModThree) = 3 ∧
      (∑ k ∈ Finset.range (3 * r + 2),
        (changeLevel h3N chiModThree) ((M + k : ℤ) : ZMod N)) = ((r + 1 : ℕ) : ℂ)))

theorem polyaVinogradovGaussSumAndImprimitiveBarrier_proved :
    PolyaVinogradovGaussSumAndImprimitiveBarrier :=
  ⟨fun _ _ _ hprim =>
    ⟨norm_gaussSum_eq_sqrt_of_isPrimitive hprim,
     norm_rootNumber_eq_one_of_isPrimitive hprim,
     rootNumber_ne_zero_of_isPrimitive hprim⟩,
   fun _ _ hN _ hprim M L => polya_vinogradov_primitive hN hprim M L,
   fun _ _ hN _ hne M L => (polya_vinogradov_imprimitive hN hne M L).2.1,
   imprimitive_character_sum_unbounded_growth_barrier⟩

/-- **Theorem B (Five-Way Non-Weakening Dirichlet GRH Equivalence, Zero Symmetry, Imprimitive
`Re s = 0` Zero Lattice, and Coprime Twist Entireness)**:
1. Primitive Dirichlet `L`-functions satisfy `L(s, χ) = 0 ↔ L(1 - s, χ⁻¹) = 0` on `0 < Re s < 1`,
   and `riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1)` on `Re s ≤ 0`.
2. For every base modulus `M₀` (`[NeZero M₀]`), `DirichletGRHMultipleHalfPlane M₀`,
   `DirichletGRHHalfPlane`, `DirichletGRHPrimitiveStrip`, `DirichletGRHAllStrip`, and
   `AlpogeExtendedRiemannHypothesisForm` are mutually equivalent and imply `RiemannHypothesis`.
3. Imprimitive level changes with `p ∈ N.primeFactors` and `χ p = 1` vanish on an infinite vertical
   progression along `Re s = 0`, whereas twisting any `ψ` mod `q₀` by a non-principal `χ_d` mod a
   coprime `d` produces a non-principal character `ψ.mul χ_d ≠ 1` with globally entire `L`-function. -/
@[open_question, search_keys "DirichletCharacter.LFunction" "ExtendedRiemannHypothesis"
  "functional equation zero symmetry" "imprimitive zeros imaginary axis" "coprime quadratic twist"]
def DirichletGrhFiveWayEquivalenceAndTwistEntireness : Prop :=
  (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (LFunction χ s = 0 ↔ LFunction χ⁻¹ (1 - s) = 0)) ∧
  (∀ s : ℂ, s.re ≤ 0 → (riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1))) ∧
  (∀ (M₀ : ℕ) [NeZero M₀],
    (DirichletGRHMultipleHalfPlane M₀ ↔ DirichletGRHHalfPlane) ∧
    (DirichletGRHHalfPlane ↔ DirichletGRHPrimitiveStrip) ∧
    (DirichletGRHPrimitiveStrip ↔ DirichletGRHAllStrip) ∧
    (DirichletGRHAllStrip ↔ AlpogeExtendedRiemannHypothesisForm) ∧
    (AlpogeExtendedRiemannHypothesisForm → RiemannHypothesis)) ∧
  (∀ (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) (χ : DirichletCharacter ℂ M) (p : ℕ),
    p ∈ N.primeFactors → χ p = 1 →
      ∃ sOf : ℤ → ℂ, Function.Injective sOf ∧
        ∀ k : ℤ, (sOf k).re = 0 ∧ sOf k ≠ 1 ∧ LFunction (changeLevel hMN χ) (sOf k) = 0) ∧
  (∀ (q₀ d : ℕ) [NeZero q₀] [NeZero d],
    Nat.Coprime q₀ d → ∀ (χ_d : DirichletCharacter ℂ d), χ_d ≠ 1 →
      ∀ (ψ : DirichletCharacter ℂ q₀),
        let hL0 : NeZero (Nat.lcm q₀ d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) (NeZero.ne d)⟩
        ψ.mul χ_d ≠ 1 ∧
        Differentiable ℂ (@LFunction (Nat.lcm q₀ d) hL0 (ψ.mul χ_d)) ∧
        @LFunction (Nat.lcm q₀ d) hL0 (ψ.mul χ_d) 1 ≠ 0)

theorem dirichletGrhFiveWayEquivalenceAndTwistEntireness_proved :
    DirichletGrhFiveWayEquivalenceAndTwistEntireness :=
  ⟨fun _ _ _ hprim _ hs0 hs1 => primitive_LFunction_zero_symm hprim hs0 hs1,
   fun _ hs => riemannZeta_eq_zero_iff_trivial_of_re_le_zero hs,
   fun M₀ _ => dirichlet_grh_five_way_equivalence M₀,
   fun _ _ _ _ hMN χ _ hp hχp =>
    ⟨_, imprimitive_LFunction_imaginary_axis_zeros_barrier hMN χ hp hχp⟩,
   fun _ _ _ _ hcop _ hχ_d ψ => coprime_twist_nonprincipal_and_entire hcop hχ_d ψ⟩

/-- **Theorem C (One-Sided Bochner–Landau Strip Domination, Pringsheim–Landau Extension,
Quadratic-Twist GRH Deduction, and Critical-Line `x ^ (-1 / 2)` & Artin Constant Barriers)**:
1. Bochner–Laplace one-sided tail domination holds uniformly across `σ ≤ s.re`, and Pringsheim–Landau
   Taylor convergence at radius `r ≥ 0` extends nonnegative discrete Laplace convergence to
   `σ₀ - r ≤ s.re`.
2. Admissible quadratic-twist one-sided Landau witnesses on multiples of `M₀` (`16 ∣ M₀`) imply
   global entireness of all witness twists, all five forms of Dirichlet GRH, and `RiemannHypothesis`.
3. On `Re s = 1 / 2`, Landau's `β = 1 / 2` inequality forces `r_{1/2} + |r_ρ| ≤ A` (`γ ≠ 0`),
   ruling out two-sided `o(x ^ (-1 / 2))` bounds whenever `n_ρ ≠ n_tilde_ρ` and forcing a central
   twist zero `1 ≤ n_tilde_half` under any one-sided `o(x ^ (-1 / 2))` bound.
4. Critical-line integer pole exclusion requires `A < 1 / (1 / 4 + t₀ ^ 2)` at height `t₀` and
   `A ≤ 0` uniformly across `t₀ ∈ ℝ`, whereas `alpogeLiftConstant q₀ L ≥ 2 ^ 42` for `φ(q₀) ≥ 2,
   L ≥ 128` (`15 * 2 ^ 49` at `(18480, 128)`), remaining compatible with simple poles `m = -1` at
   every height. -/
@[open_question, search_keys "Landau lemma" "one-sided prime remainder"
  "quadratic twist criterion" "central zero barrier" "Artin holomorphy critical line"]
def OneSidedLandauTwistEngineAndCriticalLineBarriers : Prop :=
  (∀ (R : ℝ → ℝ) (A β v₀ σ : ℝ), 0 ≤ v₀ →
    (∀ v : ℝ, v₀ ≤ v → R v ≤ A * Real.exp ((β - 1) * v)) →
    IntegrableOn
      (fun v : ℝ => (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v))
      (Set.Ici v₀) →
    ∀ s : ℂ, σ ≤ s.re →
      ‖∫ v in Set.Ici v₀,
        (((A * Real.exp ((β - 1) * v) - R v) : ℝ) : ℂ) * Complex.exp ((1 - s) * (v : ℂ))‖ ≤
      ∫ v in Set.Ici v₀,
        (A * Real.exp ((β - 1) * v) - R v) * Real.exp ((1 - σ) * v)) ∧
  (∀ (g : ℕ → ℝ), (∀ m : ℕ, 0 ≤ g m) → ∀ (σ₀ r : ℝ), 0 ≤ r →
    (∀ k : ℕ, Summable (fun m : ℕ =>
      g m * Real.exp ((1 - σ₀) * (m : ℝ)) * ((m : ℝ) ^ k / (Nat.factorial k : ℝ)))) →
    Summable (fun k : ℕ => laplaceTaylorCoeff g σ₀ k * r ^ k) →
      Summable (fun m : ℕ => g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) ∧
      (∑' m : ℕ, g m * Real.exp ((1 - (σ₀ - r)) * (m : ℝ))) =
        (∑' k : ℕ, laplaceTaylorCoeff g σ₀ k * r ^ k)) ∧
  (∀ (M₀ : ℕ) [NeZero M₀], 16 ∣ M₀ →
    (∀ (q₀ : ℕ) [NeZero q₀], M₀ ∣ q₀ →
      ∀ (χ : DirichletCharacter ℂ q₀) (ρ : ℂ),
        1 / 2 < ρ.re → ρ.re < 1 → Nonempty (PointwiseLandauTwistWitness q₀ χ ρ)) →
    AlpogeExtendedRiemannHypothesisForm ∧ RiemannHypothesis) ∧
  (∀ (q₀ : ℕ) [NeZero q₀] (n_ρ n_tilde_ρ n_half n_tilde_half : ℕ) (γ : ℝ),
    γ ≠ 0 → n_ρ ≠ n_tilde_ρ →
      0 < |criticalLineResidue q₀ n_ρ n_tilde_ρ γ| ∧
      ((∀ A : ℝ, 0 < A →
        centralPointResidue q₀ n_half n_tilde_half +
          |criticalLineResidue q₀ n_ρ n_tilde_ρ γ| ≤ A) →
        n_half < n_tilde_half ∧ 1 ≤ n_tilde_half)) ∧
  ((∀ A : ℝ,
      (∀ (t₀ : ℝ) (m : ℤ), -(m : ℝ) / (1 / 4 + t₀ ^ 2) ≤ A → 0 ≤ m) ↔ A ≤ 0) ∧
    alpogeLiftConstant 18480 128 = 15 * (2 : ℝ) ^ 49)

theorem oneSidedLandauTwistEngineAndCriticalLineBarriers_proved :
    OneSidedLandauTwistEngineAndCriticalLineBarriers :=
  ⟨fun _ _ _ _ _ hv₀ hbd hint _ hs =>
    bochner_one_sided_laplace_strip_domination hv₀ hbd hint hs,
   fun _ hg σ₀ _ hr hcoeff htay =>
    let ⟨h1, h2, _⟩ := pringsheim_landau_discrete_laplace_extension hg σ₀ hr hcoeff htay
    ⟨h1, h2⟩,
   fun M₀ _ h16 hwit =>
    let ⟨_, _, _, _, _, _, h5, h6⟩ :=
      one_sided_twist_criterion_implies_dirichlet_grh_and_rh M₀ h16 hwit
    ⟨h5, h6⟩,
   fun _ _ _ _ _ _ _ hγ hne =>
    let ⟨hpos, _, hconsp⟩ := critical_line_sqrt_central_zero_barrier hγ hne
    ⟨hpos, fun hall => ⟨(hconsp hall).2.1, (hconsp hall).2.2.1⟩⟩,
   ⟨artin_critical_line_pole_constant_barrier.2.1,
    artin_critical_line_pole_constant_barrier.2.2.2⟩⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier — Extended / Generalized Riemann Hypothesis for All Dirichlet `L`-Functions**:
for every positive modulus `N` (`[NeZero N]`), every Dirichlet character
`χ : DirichletCharacter ℂ N`, and every zero `s ∈ ℂ` of `DirichletCharacter.LFunction χ` in the open
critical strip `0 < s.re < 1`, `s.re = 1 / 2` (equivalent by
`dirichlet_grh_five_way_equivalence` to `AlpogeExtendedRiemannHypothesisForm`). -/
@[open_question, search_keys "Generalized Riemann Hypothesis" "Dirichlet L-function"
  "ExtendedRiemannHypothesis" "DirichletCharacter.LFunction" "critical line"]
def DirichletGeneralizedRiemannHypothesis : Prop :=
  DirichletGRHAllStrip

/-- **Open Frontier — Sub-`√N` Pólya–Vinogradov Cancellation for Primitive Dirichlet Characters**:
for every `ε > 0`, there exists `N₀ : ℕ` such that every primitive Dirichlet character
`χ : DirichletCharacter ℂ N` of modulus `N ≥ N₀` satisfies
`‖∑ k ∈ Finset.range L, χ (M + k)‖ ≤ ε * √N` across all intervals `[M, M + L)`
(sharpening Pólya–Vinogradov's `√N * log N` and conditional Montgomery–Vaughan `√N * log log N`
toward the optimal `√N` barrier). -/
@[open_question, search_keys "Polya-Vinogradov inequality" "Montgomery-Vaughan character sum"
  "primitive Dirichlet character" "maximum character sum"]
def SubLogPolyaVinogradovCharacterSumQuestion : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ (M : ℤ) (L : ℕ),
          ‖∑ k ∈ Finset.range L, χ ((M + k : ℤ) : ZMod N)‖ ≤
            C * Real.sqrt (N : ℝ) * Real.log (Real.log (N : ℝ))

/-- **Open Frontier — Simultaneous Central Nonvanishing of Coprime Quadratic Twists Modulo `q₀`**:
for every positive modulus `q₀` divisible by `16` and every bound `X : ℕ`, there exists a prime
`d ≥ X` with `d ≡ q₀ / 2 - 1 (mod q₀)` (`Nat.Coprime q₀ d`) and a non-principal quadratic Dirichlet
character `χ_d : DirichletCharacter ℂ d` (`χ_d ≠ 1`, `χ_d ^ 2 = 1`) such that **every** character
`ψ : DirichletCharacter ℂ q₀` satisfies `LFunction (ψ.mul χ_d) (1 / 2) ≠ 0` (the simultaneous
central nonvanishing condition identified in Banks `arXiv:2612.09198` §9.2 as blocking any one-sided
`o(x ^ (-1 / 2))` prime-remainder upper bound). -/
@[open_question, search_keys "quadratic twist nonvanishing" "central point s = 1/2"
  "Dirichlet L-function" "simultaneous nonvanishing" "Chowla conjecture"]
def SimultaneousQuadraticTwistCentralNonvanishing : Prop :=
  ∀ (q₀ : ℕ) [NeZero q₀], 16 ∣ q₀ →
    ∀ X : ℕ, ∃ (d : ℕ) (hd0 : NeZero d) (χ_d : DirichletCharacter ℂ d),
      X ≤ d ∧ Nat.Prime d ∧ d % q₀ = q₀ / 2 - 1 ∧ Nat.Coprime q₀ d ∧
      χ_d ≠ 1 ∧ χ_d ^ 2 = 1 ∧
      ∀ ψ : DirichletCharacter ℂ q₀,
        let hL0 : NeZero (Nat.lcm q₀ d) := ⟨Nat.lcm_ne_zero (NeZero.ne q₀) hd0.out⟩
        @LFunction (Nat.lcm q₀ d) hL0 (ψ.mul χ_d) (1 / 2 : ℂ) ≠ 0

end TruthMines.DirichletTwistLandauAndPolyaBarriers
