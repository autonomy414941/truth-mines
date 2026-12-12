import Mathlib.Algebra.BigOperators.Finprod
import TruthMines.Frontier
import TruthMines.ArtinRegularCofactorUnconditional.UnconditionalArtinRegularCofactorAndGRH

/-!
# Named Questions and Frontier for `ArtinRegularCofactorUnconditional`

Registers the three verified local-to-global regular-representation Euler-product, cofactor, and
critical-line Artin GRH theorems resolving `ArtinRegularCofactorFactorization` from
`TruthMines.ArtinGRHStepanovBarriers`, together with the open non-real zero-simplicity conjecture
for irreducible Artin `L`-functions over `ℚ` (Murty–Perelli 1999).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinRegularCofactorUnconditional

open NumberField IsDedekindDomain
open scoped Topology BigOperators

/-! ## Settled questions -/

/-- All-prime ramified local Artin Euler-factor formula and `Re(s) > 1` `NumberField.dedekindZeta`
Euler-product convergence (`HasProd`) for Galois-tower coset permutation representations
`cosetPermRep (L ≃ₐ[K] L) Gal(L/M)` and the left-regular representation
`TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)`. -/
@[open_question, search_keys "ArtinHolomorphy" "DedekindZeta" "EulerProduct"]
def AllPrimeRamifiedCosetAndRegularEulerProduct : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] {s : ℂ}, 1 < s.re →
    HasProd
      (fun w : HeightOneSpectrum (𝓞 F) =>
        (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta F s)) ∧
  (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)),
    IsEulerFactor
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L))
      v
      (fun z =>
        ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) //
            w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal},
          (1 - z ^ (w.1.asIdeal.inertiaDeg (𝓞 K))))) ∧
  (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (P_reg : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, IsEulerFactor
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)) v (P_reg v)) →
    ∀ {s : ℂ}, 1 < s.re →
      HasProd
        (fun v : HeightOneSpectrum (𝓞 K) =>
          (P_reg v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (NumberField.dedekindZeta L s))

theorem allPrimeRamifiedCosetAndRegularEulerProduct_proved :
    AllPrimeRamifiedCosetAndRegularEulerProduct := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ s hs
    exact hasProd_dedekindZeta_eulerProduct F hs
  · intro K L _ _ _ _ _ _ v
    exact isEulerFactor_regularRep_all_primes (K := K) (L := L) v
  · intro K L _ _ _ _ _ _ P_reg hP_reg s hs
    exact hasProd_dedekindZeta_regularRep (K := K) (L := L) P_reg hP_reg hs

/-- Unconditional discharge of `TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization`
from `ArtinConjecture`, yielding the cofactor-free two-premise deduction
`ExtendedRiemannHypothesisStatement → ArtinConjecture → ArtinGeneralizedRiemannHypothesisConjecture`,
closed half-plane `Re(s) ≥ 1` non-vanishing, and `ℕ`-valued complex Taylor-order additivity
`analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt f s₀ +
analyticOrderNatAt g s₀`. -/
@[open_question, search_keys "ExtendedRiemannHypothesis" "ArtinHolomorphy"]
def UnconditionalArtinRegularCofactorAndCriticalLineGRH : Prop :=
  (TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture →
    TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization) ∧
  (TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement →
    TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture →
      TruthMines.ArtinGRHStepanovBarriers.ArtinGeneralizedRiemannHypothesisConjecture) ∧
  (TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement →
    TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture →
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [Nontrivial V],
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    ∃ (f g Z_K Z_L : ℂ → ℂ),
      Differentiable ℂ f ∧ Differentiable ℂ g ∧
      Differentiable ℂ Z_K ∧ Differentiable ℂ Z_L ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s)) ∧
      (∀ s : ℂ, 1 < s.re → Z_K s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → Z_L s = (s - 1) * NumberField.dedekindZeta L s) ∧
      (∀ s : ℂ, Z_L s = Z_K s * (f s * g s)) ∧
      (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
      (∀ s₀ : ℂ,
        analyticOrderNatAt Z_L s₀ =
          analyticOrderNatAt Z_K s₀ + analyticOrderNatAt f s₀ +
            analyticOrderNatAt g s₀))

theorem unconditionalArtinRegularCofactorAndCriticalLineGRH_proved :
    UnconditionalArtinRegularCofactorAndCriticalLineGRH :=
  ⟨artinConjecture_implies_artinRegularCofactorFactorization,
   erh_and_artin_implies_artin_grh_unconditional,
   fun hERH hArtin K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnontriv =>
     erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity
       hERH hArtin K L V ρ hirr hnontriv⟩

/-- Critical-line intermediate-subfield Dedekind-zeta quotient factorization `Z_M s = Z_K s * F_M s`
and complex Taylor vanishing-order monotonicity `analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀`
across any Galois-closed number-field tower `K → M → L` under `ERH ∧ ArtinConjecture`. -/
@[open_question, search_keys "ExtendedRiemannHypothesis" "ArtinHolomorphy" "DedekindZeta"]
def GaloisTowerSubfieldZetaCriticalLineAndOrderMonotonicity : Prop :=
  TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement →
    TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture →
    ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsGalois K L],
    ∃ (F_M Z_K Z_M : ℂ → ℂ),
      Differentiable ℂ F_M ∧ Differentiable ℂ Z_K ∧ Differentiable ℂ Z_M ∧
      (∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta M s = NumberField.dedekindZeta K s * F_M s) ∧
      (∀ s : ℂ, 1 < s.re → Z_K s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → Z_M s = (s - 1) * NumberField.dedekindZeta M s) ∧
      (∀ s : ℂ, Z_M s = Z_K s * F_M s) ∧
      (∀ s : ℂ, 0 < s.re → F_M s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 ≤ s.re → F_M s ≠ 0) ∧
      (∀ s₀ : ℂ,
        analyticOrderNatAt Z_M s₀ =
          analyticOrderNatAt Z_K s₀ + analyticOrderNatAt F_M s₀ ∧
        analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀)

theorem galoisTowerSubfieldZetaCriticalLineAndOrderMonotonicity_proved :
    GaloisTowerSubfieldZetaCriticalLineAndOrderMonotonicity := by
  intro hERH hArtin K M L _ _ _ _ _ _ _ _ _ _ _
  exact erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity
    hERH hArtin K M L

/-! ## Open next questions in the vein -/

/-- **Non-Real Critical-Strip Zero Simplicity Conjecture for Irreducible Artin `L`-Functions over `ℚ`**
(Murty–Perelli 1999, *The pair correlation of zeros of functions in the Selberg class*,
Amer. J. Math. 121(2), 283–299):
whereas symplectic Artin representations over `ℚ` with root number `-1` can vanish at the real
central point `s₀ = 1 / 2` (Armitage 1972) and base-changed representations over `K ≠ ℚ` can split
in the Selberg class, every nontrivial finite-dimensional irreducible complex representation `ρ` of
`Gal(L/ℚ)` is conjectured to admit an entire Artin completion `f : ℂ → ℂ` whose non-real zeros in
the critical strip (`0 < s₀.re ∧ s₀.re < 1 ∧ s₀.im ≠ 0`) all lie on `s₀.re = 1 / 2` and are simple
(`analyticOrderNatAt f s₀ ≤ 1`). -/
@[open_question, search_keys "ArtinHolomorphy" "ExtendedRiemannHypothesis" "SimpleZeros"]
def RationalArtinNonrealZeroSimplicityConjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : HeightOneSpectrum (𝓞 ℚ) =>
            (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s)) ∧
      (∀ s₀ : ℂ, 0 < s₀.re → s₀.re < 1 → s₀.im ≠ 0 →
        (f s₀ = 0 → s₀.re = 1 / 2) ∧ analyticOrderNatAt f s₀ ≤ 1)

end TruthMines.ArtinRegularCofactorUnconditional
