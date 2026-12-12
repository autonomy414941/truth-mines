import TruthMines.Frontier
import TruthMines.ArtinDedekindGramBarriers.ArtinEulerFactorWellDefined
import TruthMines.ArtinDedekindGramBarriers.MackeyAndHeilbronnThresholds
import TruthMines.ArtinDedekindGramBarriers.GaloisGramAndIcosahedralBarriers
import TruthMines.ArtinDedekindGramBarriers.IcosahedralMonomialConeClassification

/-!
# Named Questions and Frontier for Artin/Dedekind Holomorphy and Galois Gram Determinant Barriers

Registers:
- the settled unconditional existence, uniqueness, and canonical-product equivalence for local Artin
  Euler factors (`ArtinLocalEulerFactorWellDefinedAndCanonical`),
- the settled Mackey compositum invariant-dimension inequality (`MackeyCompositumInvariantMultiplicity`)
  and the Heilbronn–Stark character-order bounds together with the non-vacuous virtual-character
  lattice order-functional bridge (`HeilbronnStarkCriticalLineAndSimpleZeroReduction`),
- the settled full subgroup and linear-character classification of the `A₅ = alternatingGroup (Fin 5)`
  monomial cone (Booker's 7-generator equivalence and exact 17-row induced-character classification
  over all `H : Subgroup (alternatingGroup (Fin 5))` and `φ : H →* ℂˣ`), the logarithmic `ℚ`-norm
  product-formula Galois-orbit factorization for Galois-covariant isotypic Gram determinants, and
  the resulting `ord ζ_L = 4` conjugate pole–zero dipole obstruction
  `Θ_blind = -χ_{3a} + χ_{3b} + χ₄` (`IcosahedralGaloisGramThresholdAndDipoleBarrier`), and
- the open global `L`-function conjectures (`ArtinConjecture`, `ExtendedRiemannHypothesisStatement`,
  `DedekindQuotient`, and `DedekindCompositum`) from Alpöge's 7 December 2026 statement archive.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinDedekindGramBarriers

open IsDedekindDomain

/-! ## Settled reductions and threshold / obstruction theorems -/

/-- **Unconditional existence, uniqueness, and canonical-product equivalence for local Artin Euler
factors** (`ArtinHolomorphy.lean`): at every height-one prime `v` of `𝓞 K` (ramified or unramified)
in a Galois extension `L/K` of number fields, the local Artin Euler polynomial `IsEulerFactor ρ v P`
exists and is uniquely determined, reducing Alpöge's `ArtinConjecture` without weakening to entire
continuation of the single canonical Euler product. -/
@[open_question, search_keys "ArtinHolomorphy" "IsEulerFactor" "artinConjecture_iff_canonicalHolomorphy"]
def ArtinLocalEulerFactorWellDefinedAndCanonical : Prop :=
  (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (NumberField.RingOfIntegers K)),
    (∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    (∀ P₁ P₂ : ℂ → ℂ, IsEulerFactor ρ v P₁ → IsEulerFactor ρ v P₂ → P₁ = P₂)) ∧
  (ArtinConjecture ↔
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd
          (fun v : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
            (canonicalEulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s))

theorem artinLocalEulerFactorWellDefinedAndCanonical_proved :
    ArtinLocalEulerFactorWellDefinedAndCanonical :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ ρ v =>
    ⟨exists_isEulerFactor ρ v, fun _ _ h₁ h₂ => isEulerFactor_unique ρ v h₁ h₂⟩,
   artinConjecture_iff_canonicalHolomorphy⟩

/-- **Mackey compositum invariant-dimension inequality and exact quotient deficit**
(Detective Note §12, p. 15, behind `DedekindConjecture.Compositum`): for every finite-dimensional
group representation `ρ` over a field `F` and subgroups `H₁, H₂ ≤ G`,
`dim V^{H₁} + dim V^{H₂} ≤ dim V^{H₁ ∩ H₂} + dim V^{⟨H₁, H₂⟩}`, with equality iff
`V^{H₁} + V^{H₂} = V^{H₁ ∩ H₂}`. -/
@[open_question, search_keys "DedekindConjecture" "compositum_invariants_finrank_le" "Mackey invariant multiplicity"]
def MackeyCompositumInvariantMultiplicity : Prop :=
  ∀ (F G V : Type) [Field F] [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (H₁ H₂ : Subgroup G),
    Module.finrank F (subgroupInvariants ρ H₁) + Module.finrank F (subgroupInvariants ρ H₂) ≤
      Module.finrank F (subgroupInvariants ρ (H₁ ⊓ H₂)) +
        Module.finrank F (subgroupInvariants ρ (H₁ ⊔ H₂)) ∧
    (Module.finrank F (subgroupInvariants ρ H₁) + Module.finrank F (subgroupInvariants ρ H₂) =
      Module.finrank F (subgroupInvariants ρ (H₁ ⊓ H₂)) +
        Module.finrank F (subgroupInvariants ρ (H₁ ⊔ H₂)) ↔
      subgroupInvariants ρ H₁ ⊔ subgroupInvariants ρ H₂ = subgroupInvariants ρ (H₁ ⊓ H₂))

theorem mackeyCompositumInvariantMultiplicity_proved : MackeyCompositumInvariantMultiplicity :=
  fun _ _ _ _ _ _ _ _ ρ H₁ H₂ =>
    ⟨compositum_invariants_finrank_le ρ H₁ H₂, compositum_invariants_finrank_eq_iff ρ H₁ H₂⟩

/-- **Virtual-character lattice order-functional bridge, non-vacuous simple-zero realizability,
Heilbronn `L²` inequality, and Stark simple-zero character-order rigidity**:
1. On the integral virtual-character lattice `virtualCharacterLattice sys = Span_ℤ {χ_i : i ∈ ι}`
   (unlike the divisible ambient space `G → ℂ`, on which every `(G → ℂ) →+ ℤ` vanishes), every
   integer order assignment `n : ι → ℤ` extends uniquely to an additive functional
   `ord : virtualCharacterLattice sys →+ ℤ`, Burnside completeness `∑_i d_i^2 = |G|` identifies
   `ord (regularVirtualChar sys hburn)` with
   `heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i))`, and any trivial character
   `i₀ ∈ ι` (`∀ g, sys.χ i₀ g = 1`) yields an explicit cyclic-Hecke-nonnegative functional `ord`
   with `ord (regularVirtualChar sys hburn) = 1`.
2. Every integer vector `n : ι → ℤ` satisfying `IsCyclicHeckeNonneg sys n` obeys
   `∑_i n_i^2 ≤ (heilbronnZetaOrder sys n)^2`, vanishes identically when
   `heilbronnZetaOrder sys n = 0`, and satisfies `∀ i, 0 ≤ n i` with a unique 1-dimensional carrier
   when `heilbronnZetaOrder sys n = 1`. (External analytic applications to Artin `L`-functions at
   `s₀ ≠ 1` combine these character-order theorems with meromorphic continuation, Artin
   factorization of `ζ_L`, and Brauer–Hecke cyclic holomorphy.) -/
@[open_question, search_keys "Heilbronn virtual character" "Stark simple zero character order" "heilbronn_sq_sum_le_zetaOrder_sq"]
def HeilbronnStarkCriticalLineAndSimpleZeroReduction : Prop :=
  (∀ (G ι : Type) [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι),
    (∀ n : ι → ℤ, ∃! ord : virtualCharacterLattice sys →+ ℤ,
      ∀ i : ι, ord (irrepVirtualChar sys i) = n i) ∧
    ∀ hburn : (∑ i : ι, (sys.d i) ^ 2) = Fintype.card G,
      (∀ ord : virtualCharacterLattice sys →+ ℤ,
        ord (regularVirtualChar sys hburn) =
          heilbronnZetaOrder sys (fun i => ord (irrepVirtualChar sys i))) ∧
      (∃ (ord : virtualCharacterLattice sys →+ ℤ) (i₀ : ι),
        ord (irrepVirtualChar sys i₀) = 1 ∧ 0 < ord (regularVirtualChar sys hburn)) ∧
      (∀ i₀ : ι, (∀ g : G, sys.χ i₀ g = 1) →
        ∃ ord : virtualCharacterLattice sys →+ ℤ,
          IsCyclicHeckeNonneg sys (fun i => ord (irrepVirtualChar sys i)) ∧
          ord (regularVirtualChar sys hburn) = 1 ∧
          ord (irrepVirtualChar sys i₀) = 1)) ∧
  (∀ (G ι : Type) [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (sys : OrthonormalCharacterSystem G ι) (n : ι → ℤ),
    IsCyclicHeckeNonneg sys n →
    (∑ i : ι, (n i) ^ 2 ≤ (heilbronnZetaOrder sys n) ^ 2) ∧
    (heilbronnZetaOrder sys n = 0 → ∀ i : ι, n i = 0) ∧
    (heilbronnZetaOrder sys n = 1 →
      (∀ i : ι, 0 ≤ n i) ∧
      ∃ i₀ : ι, n i₀ = 1 ∧ sys.d i₀ = 1 ∧ ∀ j : ι, j ≠ i₀ → n j = 0))

theorem heilbronnStarkCriticalLineAndSimpleZeroReduction_proved :
    HeilbronnStarkCriticalLineAndSimpleZeroReduction :=
  ⟨fun _ _ _ _ _ _ _ sys =>
    ⟨existsUnique_virtualCharacterOrd sys,
     fun hburn =>
      ⟨ord_regularVirtualChar_eq_heilbronnZetaOrder sys hburn,
       exists_virtualCharacterOrd_regular_pos sys hburn,
       fun i₀ htriv => exists_virtualCharacterOrd_simple_zero sys hburn i₀ htriv⟩⟩,
   fun _ _ _ _ _ _ sys n hcyc =>
    ⟨heilbronn_sq_sum_le_zetaOrder_sq sys n hcyc,
     heilbronn_all_zero_of_zetaOrder_eq_zero sys n hcyc,
     stark_simple_zero_holomorphy sys n hcyc⟩⟩

/-- **Complete `A₅` subgroup monomial-cone characterization, logarithmic `ℚ`-norm orbit-sum
factorization, and the `ord ζ_L = 4` conjugate dipole barrier**:
1. Across all subgroups `H : Subgroup (alternatingGroup (Fin 5))` and linear characters
   `φ : H →* ℂˣ`, the induced-character multiplicity vectors `a5InducedMultiplicity H φ` coincide
   exactly with the 17 rows of `a5MonomialMult`, and non-negativity across all `(H, φ)` is
   equivalent both to `IsA5MonomialNonneg` and to Booker's 7 generators `{16, 15, 14, 13, 8, 9, 11}`.
2. For any Galois-covariant positive archimedean Gram family `H i τ = B (τ • i)` with order main
   term `log (B j) = α * n j`, the logarithmic `ℚ`-norm `log (∏_τ H i τ)` equals
   `α * galoisOrbitOrderSum n i`, so every non-negative combination of such `ℚ`-norm product-formula
   bounds collapses to a `Γ`-invariant weight.
3. On `alternatingGroup (Fin 5)`, non-negativity across all `(H, φ)` excludes poles for
   `heilbronnZetaOrder ≤ 2`, adding `ℚ`-rational Galois-orbit non-negativity excludes poles for
   `heilbronnZetaOrder ≤ 3`, and at `heilbronnZetaOrder = 4` the conjugate dipole
   `![0, -1, 1, 1, 0]` (`Θ_blind = -χ_{3a} + χ_{3b} + χ₄`) satisfies non-negativity for every
   `H : Subgroup (alternatingGroup (Fin 5))` and `φ : H →* ℂˣ` and all `ℚ`-rational Galois-orbit
   sums while carrying `n_blind 1 = -1 < 0`. -/
@[open_question, search_keys "Galois Gram determinant barrier" "Booker A5 monomial cone" "a5_all_subgroups_galois_dipole_barrier_at_zetaOrder_four"]
def IcosahedralGaloisGramThresholdAndDipoleBarrier : Prop :=
  (∀ n : Fin 5 → ℤ,
    (IsA5MonomialNonneg n ↔
      ∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
        0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re) ∧
    (IsA5MonomialNonneg n ↔
      ∀ j : Fin 7, 0 ≤ ∑ i : Fin 5, a5MonomialMult (a5BookerGenerators j) i * n i)) ∧
  (∀ (Γ ι : Type) [Group Γ] [Fintype Γ] [MulAction Γ ι]
    (H : ι → Γ → ℝ) (B : ι → ℝ), (∀ j : ι, 0 < B j) →
    (∀ (i : ι) (τ : Γ), H i τ = B (τ • i)) →
    ∀ (α : ℝ) (n : ι → ℤ), (∀ j : ι, Real.log (B j) = α * (n j : ℝ)) →
    ∀ i : ι, Real.log (∏ τ : Γ, H i τ) = α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ)) ∧
  (∀ n : Fin 5 → ℤ,
    (∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re) →
    heilbronnZetaOrder a5CharacterSystem n ≤ 2 → ∀ i : Fin 5, 0 ≤ n i) ∧
  (∀ n : Fin 5 → ℤ,
    (∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n i : ℂ)).re) →
    IsA5RationalOrbitNonneg n →
    heilbronnZetaOrder a5CharacterSystem n ≤ 3 → ∀ i : Fin 5, 0 ≤ n i) ∧
  (∃ n_blind : Fin 5 → ℤ,
    heilbronnZetaOrder a5CharacterSystem n_blind = 4 ∧
    (∀ (H : Subgroup (alternatingGroup (Fin 5))) (φ : H →* ℂˣ),
      0 ≤ (∑ i : Fin 5, a5InducedMultiplicity H φ i * (n_blind i : ℂ)).re) ∧
    IsA5RationalOrbitNonneg n_blind ∧
    n_blind 1 = -1)

theorem icosahedralGaloisGramThresholdAndDipoleBarrier_proved :
    IcosahedralGaloisGramThresholdAndDipoleBarrier :=
  ⟨fun n =>
    ⟨isA5MonomialNonneg_iff_forall_subgroup_linearChar n,
     isA5MonomialNonneg_iff_bookerGenerators n⟩,
   fun _ _ _ _ _ H B hB hcov α n hlog i =>
     qNormLogProduct_eq_galoisOrbitOrderSum H B hB hcov α n hlog i,
   a5_all_subgroups_monomial_eliminates_poles_le_two,
   a5_all_subgroups_monomial_and_orbit_eliminates_poles_le_three,
   ⟨![0, -1, 1, 1, 0], a5_all_subgroups_galois_dipole_barrier_at_zetaOrder_four⟩⟩

/-! ## Open global `L`-function conjectures from Alpöge's 7 December 2026 archive -/

/-- **Extended Riemann Hypothesis for all number fields** (`ExtendedRiemannHypothesis.lean`):
for every number field `F`, `(s - 1) ζ_F(s)` extends to an entire function whose zeros in
`Re s > 0` all lie on the critical line `Re s = 1 / 2`. -/
@[open_question, search_keys "Extended Riemann Hypothesis" "dedekindZeta" "ExtendedRiemannHypothesis"]
def AlpogeExtendedRiemannHypothesis : Prop :=
  ExtendedRiemannHypothesisStatement

/-- **Artin's Holomorphy Conjecture** (`ArtinHolomorphy.lean`): for every Galois extension `L/K`
of number fields and every non-trivial irreducible finite-dimensional complex representation `ρ` of
`Gal(L/K)`, the Artin `L`-function extends to an entire function on `ℂ`. -/
@[open_question, search_keys "Artin holomorphy conjecture" "ArtinConjecture" "IsEulerFactor"]
def AlpogeArtinHolomorphyConjecture : Prop :=
  ArtinConjecture

/-- **Dedekind's Conjecture and Compositum Zeta Quotient Conjecture** (`DedekindConjecture.lean`):
`ζ_K / ζ_k` is entire for every extension `K/k` of number fields, and
`ζ_{K M} ζ_{K ∩ M} / (ζ_K ζ_M)` is entire for every pair of number fields `K, M` inside `ℚ̄`. -/
@[open_question, search_keys "Dedekind conjecture" "dedekindZeta quotient" "DedekindConjecture"]
def AlpogeDedekindConjecture : Prop :=
  DedekindConjectureStatement

end TruthMines.ArtinDedekindGramBarriers
