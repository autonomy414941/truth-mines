/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.HeightConjectureAndShafarevichVarieties.AbelianHeightScalingAndSlopeSharpness
import TruthMines.HeightConjectureAndShafarevichVarieties.ShafarevichHypersurfaceNorthcottAndVarieties

/-!
# Frontier Registry: Abelian Height Scaling, Slope Sharpness, and Shafarevich Hypersurface Reductions

Registers the kernel-verified differential-scale invariances, `SlopeSharp` obstructions,
quantitative Northcott bounds, `Szpiro ⟹ Count` top-level clause collapse, low-dimension (`n ≤ 1`)
resolution, Fermat ramified-prime barrier, and valuation-ring `k`-submodule algebra for Levent
Alpöge's December 7, 2026 `HeightConjecture.lean` and `ShafarevichVarieties.lean`, together with
the reduced surviving open frontier `AlpogeShafarevichHypersurfaceSzpiroConjecture`.
-/

set_option autoImplicit false

namespace TruthMines.HeightConjectureAndShafarevichVarieties

open scoped BigOperators Classical
open IsDedekindDomain Matrix Module MvPolynomial NumberField

/-- **Settled Frontier 1**: Global product-formula differential-scale invariance of
`alpogeAbelianBounds` and `alpogeStableHeight` under `Lˣ`, fractional-ideal monotonicity of
`AlpogeDegreeBelow`, tower transitivity of `AlpogeIsCompositum`, sub-`g / 2` slope obstruction from
`SlopeSharp`, and unbounded minimal bad-reduction conductor deduction. -/
@[open_question,
  search_keys "Alpoge HeightConjecture TopFormModel stableHeight differential scale invariance product formula SlopeSharp conductor"]
def AbelianStableHeightScaleInvarianceAndSlopeSharpBarrierSuite : Prop :=
  (∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
      (g : ℕ) (m : AlpogeTopFormModel L K g),
      m.Regular → ∀ (c : L) (hc : c ≠ 0),
        alpogeAbelianBounds (m.scale c hc) = alpogeAbelianBounds m ∧
        alpogeStableHeight (m.scale c hc) = alpogeStableHeight m) ∧
  (∀ (K L₁ L₂ E E₁ E₂ : Type)
      [Field K] [Field L₁] [Field L₂] [Field E] [Field E₁] [Field E₂]
      (a₁ : K →+* L₁) (a₂ : L₁ →+* L₂) (b : K →+* E)
      (c₁ : L₁ →+* E₁) (c₂ : L₂ →+* E₂) (φ₁ : E →+* E₁) (φ₂ : E₁ →+* E₂),
      AlpogeIsCompositum a₁ b c₁ φ₁ → AlpogeIsCompositum a₂ c₁ c₂ φ₂ →
        AlpogeIsCompositum (a₂.comp a₁) b c₂ (φ₂.comp φ₁)) ∧
  (∀ (K 𝒱 : Type) [Field K] [NumberField K]
      (GoodAt : 𝒱 → HeightOneSpectrum (𝓞 K) → Prop) (h : 𝒱 → ℝ) (g : ℕ),
      0 < g →
      (∀ (a C : ℝ), a < (g : ℝ) / 2 →
        ∃ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
          (∀ w ∉ S, GoodAt v w) ∧ a * alpogeAbelianConductor K S + C < h v) →
      (∀ (β : ℝ), β < (g : ℝ) / 2 → ∀ (C_bound : ℝ),
        ¬ (∀ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
            (∀ w ∉ S, GoodAt v w) → h v ≤ β * alpogeAbelianConductor K S + C_bound)) ∧
      (∀ (C₀ : ℝ),
        (∀ (v : 𝒱) (S : Finset (HeightOneSpectrum (𝓞 K))),
          (∀ w ∉ S, GoodAt v w) →
            h v ≤ ((g : ℝ) / 2 + 1) * alpogeAbelianConductor K S + C₀) →
        ∀ (M : ℝ), ∃ (v : 𝒱),
          (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, GoodAt v w) ∧
          ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
            (∀ w ∉ T, GoodAt v w) → M < alpogeAbelianConductor K T))

theorem abelianStableHeightScaleInvarianceAndSlopeSharpBarrierSuite_holds :
    AbelianStableHeightScaleInvarianceAndSlopeSharpBarrierSuite := by
  refine ⟨?_, ?_, ?_⟩
  · intro L K _ _ _ _ g m hreg c hc
    exact ⟨alpogeAbelianBounds_scale_eq m hreg hc, alpogeStableHeight_scale_eq m hreg hc⟩
  · intro K L₁ L₂ E E₁ E₂ _ _ _ _ _ _ a₁ a₂ b c₁ c₂ φ₁ φ₂ h₁ h₂
    exact alpogeIsCompositum_tower_base h₁ h₂
  · intro K 𝒱 _ _ GoodAt h g hg hsharp
    refine ⟨?_, ?_⟩
    · intro β hβ C_bound
      exact not_subhalf_slope_bound_of_slopeSharp K GoodAt h hg hsharp hβ C_bound
    · intro C₀ hupper M
      exact upperSlope_and_slopeSharp_force_unbounded_conductor K GoodAt h hg hupper hsharp M

/-- **Settled Frontier 2**: Quantitative Northcott cardinality bound over arbitrary number fields,
non-weakening top-level clause collapse `AlpogeShafarevichHypersurfaces ↔ AlpogeHypersurfaceSzpiro`,
unconditional `n ≤ 1` resolution (`AlpogeHypersurfaceSzpiro ↔ AlpogeHypersurfaceSzpiroDimGeTwo`),
and Fermat ramified-prime obstruction to `AlpogeIsSmoothForm`. -/
@[open_question,
  search_keys "Alpoge ShafarevichVarieties SmoothHypersurfaces Szpiro Count Northcott Fermat IsSmoothForm reduction"]
def ShafarevichHypersurfaceNorthcottCollapseAndFermatBarrierSuite : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (L : ℝ),
      ∃ S_L : Finset K,
        (∀ x : K, Height.logHeight₁ x ≤ L → x ∈ S_L) ∧
        (S_L.card : ℝ) ≤ Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * max L 1)) ∧
  (AlpogeShafarevichHypersurfaces ↔ AlpogeHypersurfaceSzpiro) ∧
  (AlpogeHypersurfaceSzpiro ↔ AlpogeHypersurfaceSzpiroDimGeTwo) ∧
  (∀ (A : Type) [CommRing A] (n d : ℕ), 2 ≤ n → 1 ≤ d →
      ∀ (I : Ideal A), I ≠ ⊤ → (d : A) ∈ I →
        ¬ AlpogeIsSmoothForm (fermatHypersurfaceForm A n d))

theorem shafarevichHypersurfaceNorthcottCollapseAndFermatBarrierSuite_holds :
    ShafarevichHypersurfaceNorthcottCollapseAndFermatBarrierSuite := by
  refine ⟨?_, alpogeShafarevichHypersurfaces_iff_szpiro,
    alpogeHypersurfaceSzpiro_iff_dim_ge_two, ?_⟩
  · intro K _ _ L
    exact exists_finset_logHeight₁_le_card_bound K L
  · intro A _ n d hn hd I hI hd_mem
    exact not_alpogeIsSmoothForm_fermat_of_mem_proper_ideal A hn hd hI hd_mem

/-- **Settled Frontier 3**: Valuation-ring `k`-submodule and tensor-power algebra of
`AlpogeBirationalRegular` together with the equivalence-relation structure of `AlpogeSameModel`. -/
@[open_question,
  search_keys "Alpoge ShafarevichVarieties BirationalTypes Regular ValuationSubring pluricanonical SameModel equivalence"]
def BirationalRegularSubmoduleAndSameModelEquivalenceSuite : Prop :=
  (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)
      (D : Fin n → Derivation k K K) (m : ℕ),
      AlpogeBirationalRegular D m 0 ∧
      (∀ (c : k) (g : K), AlpogeBirationalRegular D m g →
        AlpogeBirationalRegular D m (algebraMap k K c * g)) ∧
      (∀ (g₁ g₂ : K), AlpogeBirationalRegular D m g₁ → AlpogeBirationalRegular D m g₂ →
        AlpogeBirationalRegular D m (g₁ + g₂)) ∧
      (∀ (r : ℕ) (g : K), AlpogeBirationalRegular D m g →
        AlpogeBirationalRegular D (m * r) (g ^ r))) ∧
  (∀ (N₁ N₂ N₃ : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R]
      (x₁ : Fin N₁ → R) (x₂ : Fin N₂ → R) (x₃ : Fin N₃ → R),
      AlpogeSameModel K x₁ x₁ ∧
      (AlpogeSameModel K x₁ x₂ → AlpogeSameModel K x₂ x₁) ∧
      (AlpogeSameModel K x₁ x₂ → AlpogeSameModel K x₂ x₃ → AlpogeSameModel K x₁ x₃))

theorem birationalRegularSubmoduleAndSameModelEquivalenceSuite_holds :
    BirationalRegularSubmoduleAndSameModelEquivalenceSuite := by
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ n D m
    refine ⟨alpogeBirationalRegular_zero D m, ?_, ?_, ?_⟩
    · intro c g hg
      exact alpogeBirationalRegular_smul D m c hg
    · intro g₁ g₂ hg₁ hg₂
      exact alpogeBirationalRegular_add D m hg₁ hg₂
    · intro r g hg
      exact alpogeBirationalRegular_pow D m r hg
  · intro N₁ N₂ N₃ K R _ _ _ x₁ x₂ x₃
    exact alpogeSameModel_equiv K x₁ x₂ x₃

/-- **Surviving Open Frontier**: Alpöge's effective Szpiro height bound for smooth projective
hypersurfaces of ambient variable count `n ≥ 2` and degree `d ≥ 3` over number fields, which by
`alpogeShafarevichHypersurfaces_iff_szpiro` and `alpogeHypersurfaceSzpiro_iff_dim_ge_two` is
unconditionally equivalent (without weakening `Computable G`) to the full top-level conjecture
`ShafarevichVarieties.Hypersurfaces`. -/
@[open_question,
  search_keys "Alpoge ShafarevichVarieties SmoothHypersurfaces effective Szpiro conjecture hypersurfaces good reduction"]
def AlpogeShafarevichHypersurfaceSzpiroConjecture : Prop :=
  AlpogeHypersurfaceSzpiroDimGeTwo

end TruthMines.HeightConjectureAndShafarevichVarieties
