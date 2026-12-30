/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteClaimAssembly
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawGaugeAndIsotropy
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteFejerComparison
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveModelHessianBound
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveModelLimitComparison
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteIsotropicWilsonLaw
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteIsotropicStaggeredLaw

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Filter Topology
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem fejerUpperComparison : FejerUpperComparison := by
  intro S hQ
  exact ⟨fejerMomentumPlaquetteZ4_nonneg_of_quadratic S (fun supp c ↦ (hQ supp c).1),
    fejerMomentumPlaquetteZ4_upper_eventually S (fun supp c ↦ (hQ supp c).2)⟩

private theorem fejerLowerComparison : FejerLowerComparison := by
  intro S z _ hQ
  exact fejerMomentumPlaquetteZ4_lower_eventually S z hQ

/-- The frozen all-coupling Wilson screening and fixed-spacing infinite-volume
plaquette probability measure statement. -/
public theorem wilson_chiral_critical_global_screening_and_infinite_volume :
    Claim.wilson_chiral_critical_global_screening_and_infinite_volume := by
  constructor
  · apply wilsonFiniteAssembly
    intro K hK L inst hL Nf hNf κ e ξ he hξ hIso
    exact wilsonPlaquette_isotropic_consequences K hK hL Nf κ e ξ he hξ
      (fun σ ↦ wilsonPlaquetteProbability_perm K hK hL Nf κ e ξ he hξ hIso σ)
  · intro Nf hNf K L inst hK hBox κ e ξ hpar
    have hk (n : ℕ) (i : Fin 4) := (hBox n i).1
    have hl (n : ℕ) (i : Fin 4) := (hBox n i).2
    refine wilsonThermodynamicAssembly Nf hNf K L hK hBox κ e ξ hpar ?_ ?_ fejerUpperComparison fejerLowerComparison ?_
    · intro n α
      exact wilsonPlaquetteProbability_reflect (K n) (hk n) (hl n) Nf (κ n) (e n) (ξ n) (hpar n).1 (hpar n).2 α
    · intro n hIso σ
      exact wilsonPlaquetteProbability_perm (K n) (hk n) (hl n) Nf (κ n) (e n) (ξ n) (hpar n).1 (hpar n).2 hIso σ
    · apply wilsonMassiveFiniteLimitBounds Nf K L hK hBox κ e ξ hpar
      intro κmax hκ0 hκmax n hn δ hδ c
      exact wilsonMassiveExpectedHessian_regularized_le (K n) (hk n) (hl n)
        (κ n) κmax hn hκmax Nf (e n) (hpar n).1 δ hδ c

/-- The frozen all-nonnegative-mass staggered screening and fixed-spacing
infinite-volume plaquette probability measure statement. -/
public theorem staggered_chiral_limit_global_screening_and_infinite_volume :
    Claim.staggered_chiral_limit_global_screening_and_infinite_volume := by
  constructor
  · apply staggeredFiniteAssembly
    intro K hK L inst hL Nf hNf m e ξ hm he hξ hIso
    have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
    exact staggeredPlaquette_isotropic_consequences K hK hL hEven Nf hNf m e ξ hm he hξ
      (fun σ ↦ staggeredPlaquetteProbability_perm K hK hL hEven Nf hNf m e ξ hm he hξ hIso σ)
  · intro Nf hNf K L inst hK hBox m e ξ hpar
    have hk (n : ℕ) (i : Fin 4) := (hBox n i).1
    have hl (n : ℕ) (i : Fin 4) := (hBox n i).2
    have hEven (n : ℕ) (i : Fin 4) : 2∣L n i := ⟨2*K n i,by rw [hl]; omega⟩
    refine staggeredThermodynamicAssembly Nf hNf K L hK hBox m e ξ hpar ?_ ?_ fejerUpperComparison fejerLowerComparison ?_
    · intro n α
      exact staggeredPlaquetteProbability_reflect (K n) (hk n) (hl n) (hEven n) Nf hNf
        (m n) (e n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 α
    · intro n hIso σ
      exact staggeredPlaquetteProbability_perm (K n) (hk n) (hl n) (hEven n) Nf hNf
        (m n) (e n) (ξ n) (hpar n).1 (hpar n).2.1 (hpar n).2.2 hIso σ
    · apply staggeredMassiveFiniteLimitBounds Nf hNf K L hK hBox m e ξ hpar
      intro mmin hmmin n hn δ hδ c
      exact staggeredMassiveExpectedHessian_regularized_le (K n) (hk n) (hl n)
        (m n) mmin hmmin hn Nf hNf (e n) (hpar n).2.1 δ hδ c

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
