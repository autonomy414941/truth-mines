/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PhysicalPlaneWave

/-!
# Identification of the genuine Bloch block and curl symbols

The ordered physical paths are evaluated before averaging. The
sixteen-alias inverse contributes exactly 1/4 to a coarse blocked
link; the stiffness-16 Hessian thus has exactly the factor two in the
existing genuine 49-chord quadratic form.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]

theorem pathProbability_complex (p : BlockPath) :
    (pathProbability p:ℂ)=(pathNumerator p.1:ℂ)/6144 := by
  simp [pathProbability]

private theorem waveAverage_eq (z : FourierLink) :
    (∑ p : BlockPath,(pathProbability p:ℂ)*shiftMonomial z p.1)=
      actualAverageLaurent z := by
  unfold actualAverageLaurent
  simp only [Fintype.sum_prod_type,pathProbability_complex]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro o _
  ring

private theorem waveConnector_eq (z : FourierLink) (j : Axis) :
    (∑ p : BlockPath,(pathProbability p:ℂ)*
      (stepSign (p.1 j):ℂ)*shiftMonomial z (pathPrefix p.1 p.2 j))=
      actualPathLaurent z j := by
  unfold actualPathLaurent
  simp only [Fintype.sum_prod_type,pathProbability_complex,Int.cast_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro o _
  ring

theorem waveBlocking_average (z v : FourierLink) (hz : ∀ i,‖z i‖=1) (μ : Axis) :
    (∑ p : BlockPath,(pathProbability p:ℂ)*waveSignedWord z v (blockingWord p.1 p.2 μ))=
      genuinePathBlock z v μ := by
  simp_rw [wave_blockingWord z v hz]
  simp only [mul_add,Finset.sum_add_distrib]
  have h₁ : (∑ p : BlockPath,(pathProbability p:ℂ)*
      (shiftMonomial z p.1*(1+z μ)*v μ))=
      actualAverageLaurent z*(1+z μ)*v μ := by
    rw [← waveAverage_eq,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have h₂ : (∑ p : BlockPath,(pathProbability p:ℂ)*
      ((1-z μ^2)*(∑ j,(stepSign (p.1 j):ℂ)*shiftMonomial z (pathPrefix p.1 p.2 j)*v j)))=
      (1-z μ^2)*(∑ j,actualPathLaurent z j*v j) := by
    simp_rw [← waveConnector_eq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [mul_add] at h₁
  rw [h₁,h₂]
  unfold genuinePathBlock coarseGradient
  rw [genuineAverageLaurent_eq]
  simp_rw [genuinePathLaurent_eq]
  ring

def curlAlias (z : FourierLink) (u : FourierCell) (r : Plane) : Vertex→ℂ :=
  fun l=>fineGradient (aliasPhase z l) r.val.1*u l r.val.2-
    fineGradient (aliasPhase z l) r.val.2*u l r.val.1

def blockValue (f : FineLink K→ℂ) (c : Site4D K) (μ : Axis) : ℂ :=
  ∑ p : BlockPath,(pathProbability p:ℂ)*signedWord K f c (blockingWord p.1 p.2 μ)

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem mode_plaquette (ψ : CellChar K) (z : FourierLink) (hz : ∀ i,‖z i‖=1)
    (hs : ∀ i,z i^2=ψ (coarseAxis K i)) (u : FourierCell)
    (c : Site4D K) (v : Vertex) (r : Plane) :
    signedWord K (modeField K ψ (aliasInverse z u)) c (plaquetteWord v r)=
      ψ c*scalarAliasInverse z (curlAlias z u r) v := by
  rw [mode_signedWord K ψ z hz hs,scalarAliasInverse_eq]
  simp_rw [wave_plaquette _ _ (aliasPhase_unit hz _)]
  unfold curlAlias
  ring

omit [∀ (i : Fin 4), NeZero (K i)] in
theorem mode_blockValue (ψ : CellChar K) (z : FourierLink) (hz : ∀ i,‖z i‖=1)
    (hs : ∀ i,z i^2=ψ (coarseAxis K i)) (u : FourierCell)
    (c : Site4D K) (μ : Axis) :
    blockValue K (modeField K ψ (aliasInverse z u)) c μ=
      ψ c*(1/4:ℂ)*genuineCellBlock z u μ := by
  unfold blockValue genuineCellBlock
  simp_rw [mode_signedWord K ψ z hz hs u c,Finset.sum_apply]
  have he (p : BlockPath) (l : Vertex) :
      (pathProbability p:ℂ)*(ψ c*(1/4:ℂ)*
        waveSignedWord (aliasPhase z l) (u l) (blockingWord p.1 p.2 μ))=
        ψ c*(1/4:ℂ)*((pathProbability p:ℂ)*
          waveSignedWord (aliasPhase z l) (u l) (blockingWord p.1 p.2 μ)) := by ring
  simp_rw [Finset.mul_sum,he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum,waveBlocking_average _ _ (aliasPhase_unit hz l)]

theorem curlAlias_energy (z : FourierLink) (hz : ∀ i,‖z i‖=1) (u : FourierCell) :
    (∑ v : Vertex,∑ r : Plane,Complex.normSq (scalarAliasInverse z (curlAlias z u r) v))=
      cellCurl z u := by
  rw [Finset.sum_comm]
  simp_rw [scalarAliasInverse_energy hz]
  rw [Finset.sum_comm]
  unfold cellCurl fourierCurlEnergy curlAlias
  rfl

theorem blockAlias_energy (z : FourierLink) (u : FourierCell) :
    (∑ μ : Axis,32*Complex.normSq ((1/4:ℂ)*genuineCellBlock z u μ))=
      2*fourierEnergy (genuineCellBlock z u) := by
  unfold fourierEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Complex.normSq_mul]
  norm_num [Complex.normSq_apply]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
