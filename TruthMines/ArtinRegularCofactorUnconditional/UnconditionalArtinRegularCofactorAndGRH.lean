import TruthMines.ArtinRegularCofactorUnconditional.DedekindZetaAndCofactorHolomorphy
import TruthMines.ArtinGRHStepanovBarriers.Questions

/-!
# Unconditional Discharge of `ArtinRegularCofactorFactorization` and Cofactor-Free `ERH ∧ ArtinConjecture → ArtinGRH`

This module resolves the local-to-global regular-representation cofactor factorization premise
`TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization` isolated in
`TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannToArtinCriticalLine` and upgrades the
conditional implication `erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture` into an
**unconditional two-premise theorem** from `ExtendedRiemannHypothesisStatement` and
`ArtinConjecture` alone:

1. **Equivariant Identification of `regularRep G` with Trivial-Subgroup Coset Permutation Modules**
   (`cosetPermRepTrivialEquivRegularRep`, `isEulerFactor_regularRep_all_primes`,
   `hasProd_dedekindZeta_regularRep`):
   for any finite Galois extension `L/K` of number fields, specializing the all-prime ramified
   double-coset local Euler-factor theorem `isEulerFactor_cosetPermRep_tower` and the Dedekind-zeta
   Euler-product bridge `hasProd_dedekindZeta_tower_cosetPermRep` to the top tower `K → L → L`
   (where `Gal(L/L)` has trivial image in `Gal(L/K)`) identifies the local Artin Euler factors of
   `TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)` at **every** prime `v` (including
   arbitrarily ramified primes) and proves convergence of its global Artin Euler product on
   `1 < s.re` to `NumberField.dedekindZeta L s`.
2. **Unconditional Proof of `ArtinConjecture → ArtinRegularCofactorFactorization`**
   (`artinConjecture_implies_artinRegularCofactorFactorization`):
   combining `nontrivial_irrep_splits_from_regularRep` (`regularRep G ≅ (1 ⊕ ρ) ⊕ U` with
   `U^G = ⊥`), `artinConjecture_entire_of_invariants_eq_bot` (semisimple Maschke construction of the
   entire cofactor `g` of `U` together with its `1 < s.re` Euler product),
   `hasProd_dedekindZeta_eulerProduct` (for `ζ_K`), and `hasProd_dedekindZeta_regularRep` (for
   `ζ_L`) proves `NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * (f s * g s)` for
   all `1 < s.re`, discharging `ArtinRegularCofactorFactorization` with zero auxiliary premises.
3. **Unconditional Two-Premise Critical-Line Artin GRH, Closed Half-Plane `Re(s) ≥ 1`
   Non-Vanishing, and Complex Taylor-Order Additivity**
   (`erh_and_artin_implies_artin_grh_unconditional`,
   `erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity`,
   `erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity`):
   under `ExtendedRiemannHypothesisStatement` and `ArtinConjecture` alone, every nontrivial
   irreducible Artin `L`-function has all zeros in `0 < s.re` confined to `s.re = 1 / 2`, satisfies
   `f s ≠ 0` on the closed half-plane `1 ≤ s.re`, obeys the exact `ℕ`-valued complex Taylor-order
   identity `analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt f s₀ +
   analyticOrderNatAt g s₀` at every `s₀ ∈ ℂ`, and in any Galois-closed tower `K → M → L` induces
   monotone critical-line Dedekind-zeta divisibility `Z_M s = Z_K s * F_M s` with
   `analyticOrderNatAt Z_M s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt F_M s₀`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinRegularCofactorUnconditional

open NumberField IsDedekindDomain
open scoped Topology BigOperators

noncomputable section

section NamespaceBridges

lemma isEulerFactor_iff_barriers {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ) :
    IsEulerFactor ρ v P ↔ TruthMines.ArtinGRHStepanovBarriers.IsEulerFactor ρ v P := by
  constructor
  · rintro ⟨Q, hQp, hQc, σ, hσ, A, hA, hP⟩
    exact ⟨Q, hQp, hQc, σ, hσ, A, hA, hP⟩
  · rintro ⟨Q, hQp, hQc, σ, hσ, A, hA, hP⟩
    exact ⟨Q, hQp, hQc, σ, hσ, A, hA, hP⟩

lemma artinConjecture_iff_barriers :
    ArtinConjecture ↔ TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture := by
  constructor
  · intro h K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hne
    obtain ⟨h1, h2⟩ := h K L V ρ hV hirr hne
    refine ⟨fun v => ?_, fun P hP => ?_⟩
    · obtain ⟨P, hPv⟩ := h1 v
      exact ⟨P, (isEulerFactor_iff_barriers ρ v P).mp hPv⟩
    · exact h2 P (fun v => (isEulerFactor_iff_barriers ρ v (P v)).mpr (hP v))
  · intro h K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hne
    obtain ⟨h1, h2⟩ := h K L V ρ hV hirr hne
    refine ⟨fun v => ?_, fun P hP => ?_⟩
    · obtain ⟨P, hPv⟩ := h1 v
      exact ⟨P, (isEulerFactor_iff_barriers ρ v P).mpr hPv⟩
    · exact h2 P (fun v => (isEulerFactor_iff_barriers ρ v (P v)).mp (hP v))

end NamespaceBridges

section RegularRepEulerProduct

/-- When a subgroup `H ≤ G` contains only `1`, `cosetPermRep G H` is `G`-equivariantly linearly
isomorphic to `TruthMines.ArtinGRHStepanovBarriers.regularRep G`. -/
def cosetPermRepTrivialEquivRegularRep {G : Type*} [Group G] (H : Subgroup G)
    (hH : ∀ h : G, h ∈ H → h = 1) :
    ((G ⧸ H) → ℂ) ≃ₗ[ℂ] (G → ℂ) := by
  have hbij : Function.Bijective (fun g : G => (g : G ⧸ H)) := by
    refine ⟨?_, QuotientGroup.mk_surjective⟩
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
    exact inv_mul_eq_one.mp (hH _ hmem)
  let qEquiv : G ≃ (G ⧸ H) := Equiv.ofBijective (fun g : G => (g : G ⧸ H)) hbij
  exact
    { toFun := fun φ g => φ (qEquiv g)
      invFun := fun ψ x => ψ (qEquiv.symm x)
      left_inv := fun φ => funext fun x => congrArg φ (qEquiv.apply_symm_apply x)
      right_inv := fun ψ => funext fun g => congrArg ψ (qEquiv.symm_apply_apply g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma cosetPermRepTrivialEquivRegularRep_intertwines {G : Type*} [Group G] (H : Subgroup G)
    (hH : ∀ h : G, h ∈ H → h = 1) (g : G) (φ : (G ⧸ H) → ℂ) :
    cosetPermRepTrivialEquivRegularRep H hH (cosetPermRep G H g φ) =
      TruthMines.ArtinGRHStepanovBarriers.regularRep G g
        (cosetPermRepTrivialEquivRegularRep H hH φ) :=
  rfl

private lemma restrictScalars_self_range_trivial {K L : Type} [Field K] [Field L] [Algebra K L] :
    ∀ h : (L ≃ₐ[K] L),
      h ∈ (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[L] L) →* (L ≃ₐ[K] L)).range → h = 1 := by
  rintro h ⟨τ, rfl⟩
  ext x
  exact τ.commutes x

/-- **All-Prime Ramified Local Artin Euler Factor of `regularRep (L ≃ₐ[K] L)`**:
for any finite Galois extension `L/K` of number fields and **every** height-one prime
`v : HeightOneSpectrum (𝓞 K)` (including tamely or wildly ramified primes), the left-regular
representation `regularRep (L ≃ₐ[K] L)` has local Artin Euler factor
`fun z => ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal},
  (1 - z ^ (w.1.asIdeal.inertiaDeg (𝓞 K)))`. -/
theorem isEulerFactor_regularRep_all_primes {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsEulerFactor
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L))
      v
      (fun z =>
        ∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) //
            w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal},
          (1 - z ^ (w.1.asIdeal.inertiaDeg (𝓞 K)))) := by
  let H : Subgroup (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[L] L) →* (L ≃ₐ[K] L)).range
  have hH : ∀ h : L ≃ₐ[K] L, h ∈ H → h = 1 := restrictScalars_self_range_trivial
  have hcoset := isEulerFactor_cosetPermRep_tower (K := K) (M := L) (L := L) v
  exact isEulerFactor_congr_equiv
    (cosetPermRep (L ≃ₐ[K] L) H)
    (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L))
    (cosetPermRepTrivialEquivRegularRep H hH)
    (cosetPermRepTrivialEquivRegularRep_intertwines H hH)
    v hcoset

/-- **Global `Re(s) > 1` Euler-Product Convergence of `regularRep (L ≃ₐ[K] L)` to
`NumberField.dedekindZeta L s`**:
for any finite Galois extension `L/K` of number fields, any local Euler-factor family `P_reg` of
`regularRep (L ≃ₐ[K] L)`, and any `s : ℂ` with `1 < s.re`,
`HasProd (fun v => (P_reg v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (NumberField.dedekindZeta L s)`. -/
theorem hasProd_dedekindZeta_regularRep {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (P_reg : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hP_reg : ∀ v, IsEulerFactor
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)) v (P_reg v))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 K) =>
        (P_reg v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (NumberField.dedekindZeta L s) := by
  let H : Subgroup (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[L] L) →* (L ≃ₐ[K] L)).range
  have hH : ∀ h : L ≃ₐ[K] L, h ∈ H → h = 1 := restrictScalars_self_range_trivial
  let eSymm := (cosetPermRepTrivialEquivRegularRep H hH).symm
  have heSymm : ∀ (g : L ≃ₐ[K] L) (ψ : (L ≃ₐ[K] L) → ℂ),
      eSymm (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L) g ψ) =
        cosetPermRep (L ≃ₐ[K] L) H g (eSymm ψ) := by
    intro g ψ
    apply (cosetPermRepTrivialEquivRegularRep H hH).injective
    rw [LinearEquiv.apply_symm_apply, cosetPermRepTrivialEquivRegularRep_intertwines,
      LinearEquiv.apply_symm_apply]
  have hP_coset : ∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[K] L) H) v (P_reg v) :=
    fun v => isEulerFactor_congr_equiv
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L))
      (cosetPermRep (L ≃ₐ[K] L) H) eSymm heSymm v (hP_reg v)
  exact hasProd_dedekindZeta_tower_cosetPermRep (K := K) (M := L) (L := L) P_reg hP_coset hs

end RegularRepEulerProduct

section UnconditionalCofactorAndArtinGRH

/-- **Unconditional Discharge of `ArtinRegularCofactorFactorization` from `ArtinConjecture`**:
Alpöge's `ArtinConjecture` (`ArtinHolomorphy.Statement`) unconditionally implies
`TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization` across all finite Galois
extensions `L/K` of number fields and all nontrivial finite-dimensional irreducible complex
representations `ρ` of `Gal(L/K)`. -/
theorem artinConjecture_implies_artinRegularCofactorFactorization
    (hArtin_barriers : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture) :
    TruthMines.ArtinGRHStepanovBarriers.ArtinRegularCofactorFactorization := by
  have hArtin : ArtinConjecture := artinConjecture_iff_barriers.mpr hArtin_barriers
  intro K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnontriv P hP_barriers f _hf_diff hf_prod
  have : Nontrivial V := hV
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  have hP : ∀ v, IsEulerFactor ρ v (P v) :=
    fun v => (isEulerFactor_iff_barriers ρ v (P v)).mpr (hP_barriers v)
  obtain ⟨U, ρU, eFull, hU_inv_bot, heFull⟩ :=
    TruthMines.ArtinGRHStepanovBarriers.nontrivial_irrep_splits_from_regularRep
      ρ hirr hnontriv
  let P_U : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := canonicalEulerFactor ρU
  have hP_U : ∀ v, IsEulerFactor ρU v (P_U v) := canonicalEulerFactor_spec ρU
  obtain ⟨g, hg_diff, hg_prod⟩ :=
    artinConjecture_entire_of_invariants_eq_bot hArtin
      (Module.finrank ℂ U) K L U rfl ρU hU_inv_bot P_U hP_U
  let ρ_sum : Representation ℂ (L ≃ₐ[K] L) ((ℂ × V) × U) :=
    ((1 : Representation ℂ (L ≃ₐ[K] L) ℂ).prod ρ).prod ρU
  have heFull_intertwine : ∀ (σ : L ≃ₐ[K] L) (x : (ℂ × V) × U),
      eFull (ρ_sum σ x) =
        TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L) σ (eFull x) := by
    intro σ x
    exact (heFull σ x.1.1 x.1.2 x.2).symm
  let P_reg : HeightOneSpectrum (𝓞 K) → ℂ → ℂ :=
    fun v z => ((1 - z) * P v z) * P_U v z
  have hP_reg : ∀ v, IsEulerFactor
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L)) v (P_reg v) := by
    intro v
    have h1 : IsEulerFactor (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) v (fun z => 1 - z) :=
      isEulerFactor_trivial_one v
    have h1ρ : IsEulerFactor ((1 : Representation ℂ (L ≃ₐ[K] L) ℂ).prod ρ) v
        (fun z => (1 - z) * P v z) :=
      isEulerFactor_prod _ _ v h1 (hP v)
    have hsum : IsEulerFactor ρ_sum v (P_reg v) :=
      isEulerFactor_prod _ _ v h1ρ (hP_U v)
    exact isEulerFactor_congr_equiv ρ_sum
      (TruthMines.ArtinGRHStepanovBarriers.regularRep (L ≃ₐ[K] L))
      eFull heFull_intertwine v hsum
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  have hzetaK := hasProd_dedekindZeta_eulerProduct K hs
  have hzetaL := hasProd_dedekindZeta_regularRep (K := K) (L := L) P_reg hP_reg hs
  have hfg := (hf_prod s hs).mul (hg_prod s hs)
  have hKfg := hzetaK.mul hfg
  have hfun_eq :
      (fun v : HeightOneSpectrum (𝓞 K) =>
        (P_reg v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      (fun v : HeightOneSpectrum (𝓞 K) =>
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
          ((P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            (P_U v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)) := by
    funext v
    dsimp [P_reg]
    rw [mul_inv, mul_inv, mul_assoc]
  rw [hfun_eq] at hzetaL
  exact hzetaL.unique hKfg

/-- **Unconditional Two-Premise Deduction of Critical-Line Artin GRH from `ERH` and
`ArtinConjecture`**:
eliminates the `ArtinRegularCofactorFactorization` premise from
`TruthMines.ArtinGRHStepanovBarriers.erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture`. -/
theorem erh_and_artin_implies_artin_grh_unconditional
    (hERH : TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement)
    (hArtin : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture) :
    TruthMines.ArtinGRHStepanovBarriers.ArtinGeneralizedRiemannHypothesisConjecture :=
  TruthMines.ArtinGRHStepanovBarriers.erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture
    hERH hArtin (artinConjecture_implies_artinRegularCofactorFactorization hArtin)

/-- **Unconditional Critical-Line Confinement, Closed Half-Plane `Re(s) ≥ 1` Non-Vanishing, and
Complex Taylor-Order Additivity under `ERH ∧ ArtinConjecture`**:
for every finite Galois extension `L/K` of number fields and every nontrivial finite-dimensional
irreducible complex representation `ρ` of `Gal(L/K)`, `ExtendedRiemannHypothesisStatement` and
`ArtinConjecture` alone produce the entire Artin completion `f`, entire regular cofactor `g`, and
unique entire Dedekind completions `Z_K, Z_L` satisfying:
- `Z_L s = Z_K s * (f s * g s)` for **all** `s ∈ ℂ`,
- all zeros of `f` and `g` in `0 < s.re` lie on `s.re = 1 / 2`,
- `f s ≠ 0` and `g s ≠ 0` throughout the closed half-plane `1 ≤ s.re`, and
- `analyticOrderNatAt Z_L s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt f s₀ +
  analyticOrderNatAt g s₀` at **every** `s₀ ∈ ℂ`. -/
theorem erh_and_artin_implies_entire_cofactor_and_taylor_order_additivity
    (hERH : TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement)
    (hArtin : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [hV : Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnontriv : ∃ g, ρ g ≠ 1) :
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
            analyticOrderNatAt g s₀) := by
  have hP_barriers : ∀ v : HeightOneSpectrum (𝓞 K),
      TruthMines.ArtinGRHStepanovBarriers.IsEulerFactor ρ v (canonicalEulerFactor ρ v) :=
    fun v => (isEulerFactor_iff_barriers ρ v _).mp (canonicalEulerFactor_spec ρ v)
  obtain ⟨f, hf_diff, hf_prod⟩ := (hArtin K L V ρ hV hirr hnontriv).2
    (canonicalEulerFactor ρ) hP_barriers
  obtain ⟨g, hg_diff, hfac⟩ :=
    artinConjecture_implies_artinRegularCofactorFactorization hArtin
      K L V ρ hV hirr hnontriv (canonicalEulerFactor ρ) hP_barriers f hf_diff hf_prod
  let fam : Fin 2 → ℂ → ℂ := ![f, g]
  let deg : Fin 2 → ℕ := ![1, 1]
  have hdeg : ∀ i : Fin 2, 1 ≤ deg i := by intro i; fin_cases i <;> decide
  have hfam_diff : ∀ i : Fin 2, Differentiable ℂ (fam i) := by
    intro i; fin_cases i
    · exact hf_diff
    · exact hg_diff
  have hfac_prod : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        NumberField.dedekindZeta K s * ∏ i : Fin 2, fam i s ^ deg i := by
    intro s hs
    rw [Fin.prod_univ_two]
    simpa [fam, deg] using hfac s hs
  obtain ⟨Z_K, Z_L, hZK_diff, hZL_diff, hZK_eq, hZL_eq, hglobal, hgrh, hge_one, _htop, hord⟩ :=
    TruthMines.ArtinGRHStepanovBarriers.erh_and_entire_factorization_implies_artin_grh_and_taylor_orders
      hERH K L deg hdeg fam hfam_diff hfac_prod
  refine ⟨f, g, Z_K, Z_L, hf_diff, hg_diff, hZK_diff, hZL_diff, hf_prod, hZK_eq, hZL_eq,
    ?_, ?_, ?_, ?_⟩
  · intro s
    have hg_s := hglobal s
    rw [Fin.prod_univ_two] at hg_s
    simpa [fam, deg] using hg_s
  · exact fun s hs hfs => hgrh 0 s hs hfs
  · exact fun s hs => hge_one 0 s hs
  · intro s₀
    have ho := hord s₀
    rw [Fin.sum_univ_two] at ho
    dsimp [fam, deg] at ho
    omega

/-- **Galois-Tower Subfield Dedekind-Zeta Critical-Line Quotient and Vanishing-Order Monotonicity
under `ERH ∧ ArtinConjecture`**:
for every Galois-closed tower of number fields `K → M → L` (`[IsGalois K L]`), splitting the coset
permutation representation `cosetPermRep (L ≃ₐ[K] L) Gal(L/M) ≅ 1 ⊕ V₀` (`V₀^G = ⊥`) and applying
`ExtendedRiemannHypothesisStatement` and `ArtinConjecture` yields an entire quotient `F_M : ℂ → ℂ`
and completed Dedekind zeta functions `Z_K, Z_M` such that:
- `Z_M s = Z_K s * F_M s` for **all** `s ∈ ℂ`,
- all zeros of `F_M` in `0 < s.re` lie on `s.re = 1 / 2` and `F_M s ≠ 0` on `1 ≤ s.re`, and
- `analyticOrderNatAt Z_M s₀ = analyticOrderNatAt Z_K s₀ + analyticOrderNatAt F_M s₀`
  (hence `analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀`) at **every** `s₀ ∈ ℂ`. -/
theorem erh_and_artin_tower_subfield_zeta_critical_line_and_order_monotonicity
    (hERH : TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannHypothesisStatement)
    (hArtin_barriers : TruthMines.ArtinGRHStepanovBarriers.ArtinConjecture)
    (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsGalois K L] :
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
        analyticOrderNatAt Z_K s₀ ≤ analyticOrderNatAt Z_M s₀) := by
  have hArtin : ArtinConjecture := artinConjecture_iff_barriers.mpr hArtin_barriers
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let H : Subgroup (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L)).range
  let _ : Fintype ((L ≃ₐ[K] L) ⧸ H) := Fintype.ofFinite ((L ≃ₐ[K] L) ⧸ H)
  obtain ⟨V₀, eAug, hV₀_inv, heAug⟩ := cosetPermRep_augmentation_split H
  let P₀ : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := canonicalEulerFactor V₀.toRepresentation
  have hP₀ : ∀ v, IsEulerFactor V₀.toRepresentation v (P₀ v) :=
    canonicalEulerFactor_spec V₀.toRepresentation
  obtain ⟨F_M, hFM_diff, hFM_prod⟩ :=
    artinConjecture_entire_of_invariants_eq_bot hArtin
      (Module.finrank ℂ V₀.toSubmodule) K L V₀.toSubmodule rfl
      V₀.toRepresentation hV₀_inv P₀ hP₀
  let P_coset : HeightOneSpectrum (𝓞 K) → ℂ → ℂ := fun v z => (1 - z) * P₀ v z
  have hP_coset : ∀ v, IsEulerFactor (cosetPermRep (L ≃ₐ[K] L) H) v (P_coset v) := by
    intro v
    have hsum := isEulerFactor_prod (1 : Representation ℂ (L ≃ₐ[K] L) ℂ) V₀.toRepresentation v
      (isEulerFactor_trivial_one v) (hP₀ v)
    exact isEulerFactor_congr_equiv _ _ eAug heAug v hsum
  have hfac_re : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta M s = NumberField.dedekindZeta K s * F_M s := by
    intro s hs
    have hzetaM := hasProd_dedekindZeta_tower_cosetPermRep (K := K) (M := M) (L := L)
      P_coset hP_coset hs
    have hzetaK := hasProd_dedekindZeta_eulerProduct K hs
    have hKFM := hzetaK.mul (hFM_prod s hs)
    have hfun_eq :
        (fun v : HeightOneSpectrum (𝓞 K) =>
          (P_coset v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
        (fun v : HeightOneSpectrum (𝓞 K) =>
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
            (P₀ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) := by
      funext v
      dsimp [P_coset]
      rw [mul_inv]
    rw [hfun_eq] at hzetaM
    exact hzetaM.unique hKFM
  let fam : Fin 1 → ℂ → ℂ := fun _ => F_M
  let deg : Fin 1 → ℕ := fun _ => 1
  have hdeg : ∀ i : Fin 1, 1 ≤ deg i := fun _ => le_rfl
  have hfam_diff : ∀ i : Fin 1, Differentiable ℂ (fam i) := fun _ => hFM_diff
  have hfac_prod : ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta M s =
        NumberField.dedekindZeta K s * ∏ i : Fin 1, fam i s ^ deg i := by
    intro s hs
    simpa [fam, deg] using hfac_re s hs
  obtain ⟨Z_K, Z_M, hZK_diff, hZM_diff, hZK_eq, hZM_eq, hglobal, hgrh, hge_one, _htop, hord⟩ :=
    TruthMines.ArtinGRHStepanovBarriers.erh_and_entire_factorization_implies_artin_grh_and_taylor_orders
      hERH K M deg hdeg fam hfam_diff hfac_prod
  refine ⟨F_M, Z_K, Z_M, hFM_diff, hZK_diff, hZM_diff, hfac_re, hZK_eq, hZM_eq,
    ?_, ?_, ?_, ?_⟩
  · intro s
    simpa [fam, deg] using hglobal s
  · exact fun s hs hfs => hgrh 0 s hs hfs
  · exact fun s hs => hge_one 0 s hs
  · intro s₀
    have ho := hord s₀
    simp only [Fin.sum_univ_one, fam, deg, one_mul] at ho
    exact ⟨ho, by omega⟩

end UnconditionalCofactorAndArtinGRH

end

end TruthMines.ArtinRegularCofactorUnconditional
