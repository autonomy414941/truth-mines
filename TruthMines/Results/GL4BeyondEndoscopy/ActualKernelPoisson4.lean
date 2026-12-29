-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.FiberPoisson4

/-! # Exact Poisson summation and uniform Fourier decay of the frozen quartic AFE kernel -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ
local notation "Z3" => Fin 3→ℤ

/-- All genuine chart Fourier transforms can be integrated and summed,
with a common rapid bound uniform over the arithmetic index. -/
theorem exists_actualKernelPoissonData4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (p k : ℕ) (hp : p.Prime) (ε : ℤ) (he : |(ε:ℝ)|=1) (α : ℝ) (hα : 0<α) (hα' : α<1) (L : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (m : ℕ),0<m→
      (∀ ξ : V3,Integrable (fun x : V3=>smoothedAFEKernel4 f p k m ε α x*
        Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ)))) ∧
      (∀ ξ : V3,‖smoothedAFEFourier4 f p k m ε α ξ‖≤C*(m:ℝ)^(-(L:ℝ))*∏ i : Fin 3,(1+(ξ i)^2)⁻¹) ∧
      ∀ (M : ℕ) (hM : 0<M) (a : Fin 3→Fin M),
      (∑' n : Z3,smoothedAFEKernel4 f p k m ε α (residueAffine4 M a (fun i=>(n i:ℝ))))=
        (((M:ℂ)^3)⁻¹)*(∑' n : Z3,residueFourierPhase4 M a n*smoothedAFEFourier4 f p k m ε α (fun i=>(n i:ℝ)/(M:ℝ))) := by
  have hc : (ε:ℝ)≠0 := abs_pos.mp (by rw [he]; norm_num)
  obtain ⟨K,hK,R,hR,B,hB,hKs,hXs,hJ⟩ := exists_afeChart4_uniformJets f hf p k hp (ε:ℝ) hc he α hα hα' 6 L
  obtain ⟨C,hC,hCb⟩ := quarticFourier_uniformJetBound4 R hR
  let C₀ := 13*(volume : Measure U4).real K*C*B
  refine ⟨C₀,by unfold C₀; positivity,fun m hm=>?_⟩
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  let D := B*(m:ℝ)^(-(L:ℝ))
  have hD : 0≤D := by unfold D; positivity
  let G (j : Fin 13) (x : V3) (u : U4) := afeChart4 f p k 8 (ε:ℝ) hc m α j x u
  let F (j : Fin 13) (x : V3) := ∫ u,G j x u
  have hM (j : Fin 13) : Measurable (Function.uncurry (G j)) := measurable_afeChart4_joint f hf p k 8 hp _ hc m α hmR hα hα' j
  have hS (j : Fin 13) (u : U4) : ContDiff ℝ (⊤:ℕ∞) (fun x=>G j x u) :=
    afeChart4_contDiff f hf p k 8 hp (by decide) _ hc m α hmR hα hα' j u
  have hKz (j : Fin 13) (x : V3) (u : U4) (hu : u∉K) : G j x u=0 := hKs m hmR j x u hu
  have hXz (j : Fin 13) (x : V3) (u : U4) (hx : ∃ i,R < |x i|) : G j x u=0 := hXs m hmR j x u hx
  have hJb (j : Fin 13) : ∀ i≤6,∀ x u,‖iteratedFDeriv ℝ i (fun y=>G j y u) x‖≤D :=
    fun i hi x u=>hJ m hmR i hi j x u
  have h0 (j : Fin 13) (x : V3) (u : U4) : ‖G j x u‖≤D := by simpa only [norm_iteratedFDeriv_zero] using hJb j 0 (by omega) x u
  have hF (x : V3) : smoothedAFEKernel4 f p k m ε α x=∑ j,F j x :=
    smoothedAFEKernel4_chartSum f hf p k 8 m hp (by decide) hm ε he hc α x
  have hI (j : Fin 13) (ξ : V3) : Integrable (fun x : V3=>F j x*
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*((∑ i,x i*ξ i:ℝ):ℂ))) :=
    (fiberIntegral_Fourier4 (G j) (hM j) K hK.measurableSet hK.measure_lt_top.ne R hR (hKz j) (hXz j) D hD (h0 j) ξ).1
  have hFourier (ξ : V3) : smoothedAFEFourier4 f p k m ε α ξ=∑ j,quarticFourier4 (F j) ξ := by
    unfold smoothedAFEFourier4 quarticFourier4
    simp_rw [hF,Finset.sum_mul]
    exact integral_finset_sum _ (fun j _=>hI j ξ)
  have hFb (j : Fin 13) (ξ : V3) : ‖quarticFourier4 (F j) ξ‖≤(volume : Measure U4).real K*C*D*∏ i : Fin 3,(1+(ξ i)^2)⁻¹ :=
    fiberIntegral_Fourier_bound4 (G j) (hM j) K hK.measurableSet hK.measure_lt_top.ne R hR (hKz j) (hXz j) (hS j)
      D hD (hJb j) C hC hCb ξ
  refine ⟨fun ξ=>?_,fun ξ=>?_,fun M hM' a=>?_⟩
  · simp_rw [hF,Finset.sum_mul]
    exact integrable_finset_sum _ (fun j _=>hI j ξ)
  · rw [hFourier]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j : Fin 13,(volume : Measure U4).real K*C*D*∏ i : Fin 3,(1+(ξ i)^2)⁻¹ := Finset.sum_le_sum fun j _=>hFb j ξ
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; unfold C₀ D; push_cast; ring
  · let x (n : Z3) := residueAffine4 M a (fun i=>(n i:ℝ))
    let ξ (n : Z3) : V3 := fun i=>(n i:ℝ)/(M:ℝ)
    let P := residueFourierPhase4 M a
    have hLsum (j : Fin 13) : Summable (fun n : Z3=>F j (x n)) := by
      apply summable_of_hasFiniteSupport
      apply (finite_residueBox4 R M hM' a).subset
      intro n hn
      by_contra hh
      have hh' : ∃ i,R < |x n i| := by by_contra! hh'; exact hh hh'
      exact hn (by unfold F; simp [hXz j _ _ hh'])
    have hRsum (j : Fin 13) : Summable (fun n : Z3=>P n*quarticFourier4 (F j) (ξ n)) := by
      refine Summable.of_norm_bounded (latticeFourierMajorant4_summable.mul_left ((volume : Measure U4).real K*C*D*(M:ℝ)^6)) fun n=>?_
      rw [norm_mul,residueFourierPhase4_norm,one_mul]
      apply (hFb j (ξ n)).trans
      calc
        _ ≤ (volume : Measure U4).real K*C*D*((M:ℝ)^6*latticeFourierMajorant4 n) :=
          mul_le_mul_of_nonneg_left (scaledFourierMajorant4_le M hM' n) (by positivity)
        _ = _ := by ring
    have hP (j : Fin 13) := fiberPoissonCoset4 (μ:=volume) (G j) (hM j) K hK.measurableSet hK.measure_lt_top.ne R hR
      (hKz j) (hXz j) (hS j) D hD (hJb j) M hM' a
    simp_rw [hF,hFourier,Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun j _=>hLsum j),Summable.tsum_finsetSum (fun j _=>hRsum j),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>hP j

end TruthMines.Results.GL4BeyondEndoscopy
