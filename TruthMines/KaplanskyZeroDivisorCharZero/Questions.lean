import TruthMines.Frontier
import TruthMines.KaplanskyZeroDivisorCharZero.HantzscheWendtCrossedProductDomain

/-!
# Named Questions, Settled Obstructions, and Frontier Reductions for Kaplansky's Zero-Divisor Conjecture in Characteristic Zero

Registers formally verified structural barriers, non-weakening reductions, and unconditional domain
theorems for `MonoidAlgebra R G` (`R` of characteristic zero / strictly ordered, `G` torsion-free),
together with the remaining open frontier questions following the 2021–2026 refutations of
Kaplansky's unit conjecture (Gardam 2021, 2023) and positive-characteristic zero-divisor conjecture
(OpenAI Sep 2026; Ivanov `arXiv:2610.17662`; Mghirbi–Douglas `arXiv:2611.04599`):

## Settled obstructions, domain theorems, and reductions

* `AllDegreeKrylovHankelTraceComplementarityBarrier`:
  For any group `G`, strictly ordered field `K`, and nonzero `α, β ∈ K[G]` with `α * β = 0`,
  `1 ≤ ‖1 - P(α* α)‖₂² + ‖1 - Q(β β*)‖₂²` across all degrees and polynomials `P, Q` with zero
  constant term.
* `KrylovL2DensityImpliesKaplanskyCharZero`:
  If for every torsion-free group `G`, nonzero `α ∈ ℚ[G]`, and `ε > 0` there exists a zero-constant
  Krylov polynomial `P(A) = ∑_{i=0}^{d-1} c_i A^{i+1}` (`A = α* α`) with `‖1 - P(A)‖₂² < ε`, then
  Kaplansky's characteristic-zero zero-divisor conjecture (`NoZeroDivisors (MonoidAlgebra ℚ G)` and
  `NoZeroDivisors (MonoidAlgebra ℤ G)`) holds unconditionally for all torsion-free groups `G`.
* `UniformModulusMultiplicativeEnergyObstruction`:
  Any nonzero uniform-modulus zero-divisor pair on finite supports `S, T ⊆ G` over a strictly
  ordered commutative ring satisfies `|S|² E^×(T) + |T|² E^×(S) ≤ E^×(S) E^×(T)`, forbidding
  uniform-modulus zero-divisors whenever either support is a multiplicative Sidon set.
* `SimultaneousAllPrimePrimitiveZeroDivisorBarrier`:
  Any nonzero zero-divisor pair in `ℚ[G]` descends to a single fixed pair `(α₀, β₀) ∈ ℤ[G]²` whose
  mod-`p` reductions remain nonzero zero-divisors in `(ZMod p)[G]` simultaneously for all primes `p`.
* `HantzscheWendtCharZeroDomainAndUnitBarrier`:
  The Hantzsche–Wendt / Promislow flat 3-manifold group `P` is torsion-free, non-indicable
  (`Hom(P, ℤ) = {1}`), and fails unique products (`¬ HasUniqueProducts`), yet `ℤ[P]` and `ℚ[P]` have
  no nonzero zero-divisors (`NoZeroDivisors`), and every integral unit `u ∈ (ℤ[P])ˣ` satisfies
  `quatNorm (hwQuatRingHom u) = 1`.

## Open frontier questions

* `KaplanskyZeroDivisorConjectureCharZero`:
  Does `NoZeroDivisors (MonoidAlgebra ℚ G)` hold for every torsion-free group `G`?
* `KrylovL2DensityTorsionFreeQuestion`:
  Does `1` lie in the `ℓ²`-closure of `(α* α) · ℚ[α* α]` for every nonzero `α ∈ ℚ[G]` on every
  torsion-free group `G`?
* `HigmanIntegralUnitConjectureHantzscheWendt`:
  Is every integral unit `u ∈ (ℤ[P])ˣ` of the Hantzsche–Wendt / Promislow group ring trivial (`±g`)?
-/

set_option autoImplicit false

namespace TruthMines.KaplanskyZeroDivisorCharZero

/-! ## Open frontier questions -/

/-- **Kaplansky's Zero-Divisor Conjecture in Characteristic Zero**:
For every torsion-free group `G : Type` (`[Group G]`, `IsTorsionFreeGroup G`), does the rational
group algebra `MonoidAlgebra ℚ G` (equivalently the integral group ring `MonoidAlgebra ℤ G` by
`noZeroDivisors_rat_iff_noZeroDivisors_int`) satisfy `NoZeroDivisors`? -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "characteristic zero" "torsion-free group algebra" "MonoidAlgebra"]
def KaplanskyZeroDivisorConjectureCharZero : Prop :=
  ∀ (G : Type) [Group G], IsTorsionFreeGroup G → NoZeroDivisors (MonoidAlgebra ℚ G)

/-- **Positive-Degree Krylov `ℓ²`-Density Question on Torsion-Free Rational Group Algebras**:
For every torsion-free group `G : Type` (`[Group G]`, `IsTorsionFreeGroup G`), every nonzero
`α : MonoidAlgebra ℚ G`, and every rational `ε > 0`, do there exist `d : ℕ` and `c : ℕ → ℚ`
such that `groupRingEnergy (1 - krylovSum c d (leftGram α)) < ε`? -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "Atiyah L2 Betti" "Krylov approximation" "von Neumann trace"]
def KrylovL2DensityTorsionFreeQuestion : Prop :=
  ∀ (G : Type) [Group G], IsTorsionFreeGroup G →
    ∀ (α : MonoidAlgebra ℚ G), α ≠ 0 →
      ∀ (ε : ℚ), 0 < ε →
        ∃ (d : ℕ) (c : ℕ → ℚ),
          groupRingEnergy (1 - krylovSum c d (leftGram α)) < ε

/-- **Higman's Integral Unit Question for the Hantzsche–Wendt / Promislow Group `ℤ[P]`**:
Is every unit `u : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ` of the integral group ring `ℤ[P]`
trivial (`IsTrivialUnit u`, i.e. `±g` for some `g ∈ P`)? (While Gardam 2021, 2023 constructed
nontrivial units in `𝔽₂[P]` and `ℤ[ζ₈][P] ⊂ ℂ[P]`, the integral unit question for `ℤ[P]` and
`ℚ[P]` remains open; see Tabei `arXiv:2608.02982`.) -/
@[open_question, search_keys "Higman unit conjecture" "Promislow group" "Hantzsche-Wendt group" "integral group ring units"]
def HigmanIntegralUnitConjectureHantzscheWendt : Prop :=
  ∀ u : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ, IsTrivialUnit u

/-! ## Settled obstructions, reductions, and domain theorems -/

/-- **All-Degree Krylov–Hankel Trace Complementarity Barrier**:
In `MonoidAlgebra ℚ G` for any group `G`, any nonzero zero-divisor pair `α * β = 0` satisfies
`1 ≤ ‖1 - P(α* α)‖₂² + ‖1 - Q(β β*)‖₂²` for all degrees `dA, dB` and coefficient sequences `cA, cB`. -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "von Neumann trace" "Krylov subspace" "Hankel barrier"]
def AllDegreeKrylovHankelTraceComplementarityBarrier : Prop :=
  ∀ (G : Type) [Group G] (α β : MonoidAlgebra ℚ G),
    α ≠ 0 → β ≠ 0 → α * β = 0 →
    ∀ (cA cB : ℕ → ℚ) (dA dB : ℕ),
      (1 : ℚ) ≤ groupRingEnergy (1 - krylovSum cA dA (leftGram α)) +
        groupRingEnergy (1 - krylovSum cB dB (rightGram β))

theorem allDegreeKrylovHankelTraceComplementarityBarrier_proved :
    AllDegreeKrylovHankelTraceComplementarityBarrier :=
  fun _ _ _ _ _ _ hαβ cA cB dA dB =>
    allDegree_krylov_complementarity_field hαβ cA cB dA dB

/-- **Strict Reduction of Characteristic-Zero Kaplansky Zero-Divisor Conjecture to Krylov `ℓ²`-Density**:
`KrylovL2DensityTorsionFreeQuestion` unconditionally implies `KaplanskyZeroDivisorConjectureCharZero`. -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "Krylov L2 density" "Atiyah conjecture reduction"]
def KrylovL2DensityImpliesKaplanskyCharZero : Prop :=
  KrylovL2DensityTorsionFreeQuestion → KaplanskyZeroDivisorConjectureCharZero

theorem krylovL2DensityImpliesKaplanskyCharZero_proved :
    KrylovL2DensityImpliesKaplanskyCharZero := by
  intro hKrylov G _ hTF
  refine ⟨fun {α β} hαβ => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hα, hβ⟩
  have hEβ_pos : 0 < groupRingEnergy β := groupRingEnergy_pos_of_ne_zero hβ
  have hRB_ne : rightGram β ≠ 0 := by
    intro h0
    exact hβ ((mul_star_self_eq_zero_iff β).mp h0)
  have hERB_pos : 0 < groupRingEnergy (rightGram β) := groupRingEnergy_pos_of_ne_zero hRB_ne
  let ε : ℚ := groupRingEnergy β ^ 2 / groupRingEnergy (rightGram β)
  have hε_pos : 0 < ε := div_pos (pow_pos hEβ_pos 2) hERB_pos
  obtain ⟨d, c, hlt⟩ := hKrylov G hTF α hα ε hε_pos
  have hle := oneSided_krylov_annihilation_bound (s := (1 : ℚ)) hαβ c d
  simp only [one_mul, map_one] at hle
  have hstrict :
      groupRingEnergy (rightGram β) * groupRingEnergy (1 - krylovSum c d (leftGram α)) <
        groupRingEnergy β ^ 2 := by
    calc groupRingEnergy (rightGram β) * groupRingEnergy (1 - krylovSum c d (leftGram α))
        < groupRingEnergy (rightGram β) * ε :=
          mul_lt_mul_of_pos_left hlt hERB_pos
      _ = groupRingEnergy β ^ 2 :=
          mul_div_cancel₀ _ (ne_of_gt hERB_pos)
  linarith

/-- **Uniform-Modulus Multiplicative-Energy Signed-Lift Obstruction**:
Any nonzero uniform-modulus zero-divisor pair `α * β = 0` in `MonoidAlgebra ℤ G` satisfies
`|S|² E^×(T) + |T|² E^×(S) ≤ E^×(S) E^×(T)` for `S = supp(α)` and `T = supp(β)`. -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "multiplicative energy" "Sidon set" "signed graph lift"]
def UniformModulusMultiplicativeEnergyObstruction : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (α β : MonoidAlgebra ℤ G) (cα cβ : ℤ),
    α ≠ 0 → β ≠ 0 → α * β = 0 →
    0 < cα → 0 < cβ →
    (∀ s ∈ α.coeff.support, |α.coeff s| = cα) →
    (∀ t ∈ β.coeff.support, |β.coeff t| = cβ) →
    α.coeff.support.card ^ 2 * mulEnergy β.coeff.support +
        β.coeff.support.card ^ 2 * mulEnergy α.coeff.support ≤
      mulEnergy α.coeff.support * mulEnergy β.coeff.support

theorem uniformModulusMultiplicativeEnergyObstruction_proved :
    UniformModulusMultiplicativeEnergyObstruction :=
  fun _ _ _ _ _ _ _ hα hβ hαβ hcα hcβ hunifα hunifβ =>
    uniformModulus_mulEnergy_obstruction hα hβ hαβ hcα hcβ hunifα hunifβ

/-- **Simultaneous All-Prime Primitive Annihilation Barrier**:
Every nonzero zero-divisor pair in `ℚ[G]` descends to a single fixed pair `(α₀, β₀) ∈ ℤ[G]²` whose
reductions modulo `p` remain both nonzero zero-divisors in `(ZMod p)[G]` simultaneously for all
primes `p`. -/
@[open_question, search_keys "Kaplansky zero-divisor conjecture" "characteristic zero" "mod p reduction" "Ivanov 2026"]
def SimultaneousAllPrimePrimitiveZeroDivisorBarrier : Prop :=
  ∀ (G : Type) [Group G] (α β : MonoidAlgebra ℚ G),
    α ≠ 0 → β ≠ 0 → α * β = 0 →
    ∃ α₀ β₀ : MonoidAlgebra ℤ G,
      α₀ ≠ 0 ∧ β₀ ≠ 0 ∧ α₀ * β₀ = 0 ∧
      ∀ (p : ℕ), Nat.Prime p →
        let π := mapCoeffsRingHom (Int.castRingHom (ZMod p))
        π α₀ ≠ 0 ∧ π β₀ ≠ 0 ∧ π α₀ * π β₀ = 0

theorem simultaneousAllPrimePrimitiveZeroDivisorBarrier_proved :
    SimultaneousAllPrimePrimitiveZeroDivisorBarrier :=
  fun _ _ _ _ hα hβ hαβ => exists_simultaneous_allPrime_zeroDivisors_of_rat hα hβ hαβ

/-- **Characteristic-Zero Domain Theorem and Integral Unit Norm Law for the Hantzsche–Wendt Group**:
The Hantzsche–Wendt / Promislow group `P` is torsion-free, non-indicable (`Hom(P, ℤ) = {1}`), and
fails unique products (`¬ HasUniqueProducts`), yet both `ℤ[P]` and `ℚ[P]` have no nonzero
zero-divisors (`NoZeroDivisors`), and every integral unit `u ∈ (ℤ[P])ˣ` has Lipschitz quaternion
norm `1`. -/
@[open_question, search_keys "Hantzsche-Wendt group" "Promislow group" "Gardam unit counterexample" "Kaplansky zero-divisor conjecture"]
def HantzscheWendtCharZeroDomainAndUnitBarrier : Prop :=
  IsTorsionFreeGroup HantzscheWendtGroup ∧
    ¬ HasUniqueProducts HantzscheWendtGroup ∧
    (∀ φ : HantzscheWendtGroup →* Multiplicative ℤ, ∀ g : HantzscheWendtGroup, φ g = 1) ∧
    NoZeroDivisors (MonoidAlgebra ℤ HantzscheWendtGroup) ∧
    NoZeroDivisors (MonoidAlgebra ℚ HantzscheWendtGroup) ∧
    (∀ u : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ,
      quatNorm (hwQuatRingHom (u : MonoidAlgebra ℤ HantzscheWendtGroup)) = 1)

theorem hantzscheWendtCharZeroDomainAndUnitBarrier_proved :
    HantzscheWendtCharZeroDomainAndUnitBarrier :=
  ⟨hantzscheWendtGroup_isTorsionFree,
   hantzscheWendtGroup_not_hasUniqueProducts,
   hantzscheWendtGroup_trivial_hom_to_int,
   hantzscheWendt_int_noZeroDivisors,
   hantzscheWendt_rat_noZeroDivisors,
   higman_unit_lipschitz_norm_eq_one⟩

end TruthMines.KaplanskyZeroDivisorCharZero
