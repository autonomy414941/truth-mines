import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeBoundarySupportProbe

noncomputable section
open Set Function Complex MeasureTheory Filter
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPhysicalFlatVolume OSWForwardTubeBoundarySupport WightmanLightConeProbe BorchersSchwartzProbe

namespace OSWForwardTubeSupportCovariance

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The native Euclidean Fourier transform under a symmetric,
volume-preserving linear change of all the variables. -/
theorem fourier_pull_symm (B : E≃L[ℝ]E) (hB : MeasurePreserving B)
    (hSym : ∀ x y,inner ℝ (B x) y=inner ℝ x (B y)) (q : 𝓢(E,ℂ)) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B.symm q) : 𝓢(E,ℂ)) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B (𝓕 q) := by
  ext x
  change 𝓕 ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B.symm q):E→ℂ) x =
    𝓕 (q:E→ℂ) (B x)
  rw [Real.fourier_eq',Real.fourier_eq']
  let f (y : E) := Complex.exp (↑(-2*Real.pi*inner ℝ y x)*I) • q (B.symm y)
  change (∫ y : E,f y) = _
  calc
    _ = ∫ y : E,f (B y) := (hB.integral_comp B.toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm
    _ = _ := by simp only [f,hSym,B.symm_apply_apply]

/-- Covariance of the original distribution under the corresponding pullback
moves every point in its Fourier support, without identifying support
with an unproved minimal-support test statement. -/
theorem fourier_support_covariant (D : 𝓢(E,ℂ)→L[ℂ]ℂ) (B : E≃L[ℝ]E)
    (hB : MeasurePreserving B) (hSym : ∀ x y,inner ℝ (B x) y=inner ℝ x (B y))
    (hD : ∀ q,D (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B q)=D q)
    {p : E} (hp : p∈Distribution.dsupport (fun q : 𝓢(E,ℂ)=>D (𝓕 q))) :
    B p∈Distribution.dsupport (fun q : 𝓢(E,ℂ)=>D (𝓕 q)) := by
  by_contra h
  obtain ⟨V,hV,hVo,hVp⟩ := (Distribution.notMem_dsupport_iff (B p)).mp h
  have hU : Distribution.IsVanishingOn (fun q : 𝓢(E,ℂ)=>D (𝓕 q)) (B ⁻¹' V) := by
    intro q hq
    let q' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B.symm q
    have hq' : tsupport (q':E→ℂ) ⊆ V := by
      change tsupport ((q:E→ℂ) ∘ (B.symm.toHomeomorph:E→E)) ⊆ V
      rw [tsupport_comp_eq_preimage (q:E→ℂ) B.symm.toHomeomorph]
      intro y hy
      have hy' : B (B.symm y)∈V := hq hy
      simpa only [B.apply_symm_apply] using hy'
    have hv := hV q' hq'
    change D (𝓕 q')=0 at hv
    rw [show (𝓕 q')=SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B (𝓕 q) from
      fourier_pull_symm B hB hSym q,hD] at hv
    exact hv
  exact ((Distribution.mem_dsupport_iff_not_isVanishingOn p).mp hp) _
    hVp (hVo.preimage B.continuous) hU

end General

def blockLift (n : ℕ) (A : Euclidean4≃L[ℝ]Euclidean4) : Flat n≃L[ℝ]Flat n :=
  ((flat n).symm.trans (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n=>A))).trans (flat n)

@[simp] theorem blockLift_slot (n : ℕ) (A : Euclidean4≃L[ℝ]Euclidean4) (p : Flat n)
    (i : Fin n) :
    (flat n).symm (blockLift n A p) i = A ((flat n).symm p i) := by
  simp [blockLift]

theorem flat_inner_sum (n : ℕ) (p q : Flat n) :
    inner ℝ p q=∑ i : Fin n, inner ℝ ((flat n).symm p i) ((flat n).symm q i) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.inner_apply]
  rfl

theorem blockLift_symmetric (n : ℕ) (A : Euclidean4≃L[ℝ]Euclidean4)
    (hA : ∀ x y,inner ℝ (A x) y=inner ℝ x (A y)) (p q : Flat n) :
    inner ℝ (blockLift n A p) q=inner ℝ p (blockLift n A q) := by
  simp only [flat_inner_sum,blockLift_slot,hA]

theorem blockLift_preserves_volume (n : ℕ) (A : Euclidean4≃L[ℝ]Euclidean4)
    (hA : MeasurePreserving A) : MeasurePreserving (blockLift n A) := by
  let B := (flat n).toHomeomorph.toMeasurableEquiv
  have hB : MeasurePreserving B := flat_preserves_actual_volume n
  have hC : MeasurePreserving (fun x : Tuples n => fun i => A (x i)) :=
    volume_preserving_pi (fun _ : Fin n=>hA)
  exact hB.comp (hC.comp hB.symm)

/-- Real Poincare covariance now acts on the Fourier spectrum of the
genuine full joint Wightman distribution, simultaneously on all slots. -/
theorem flat_fourier_support_boost {W : ScalarFamily} (hW : WInvariant W) (k : ℕ)
    (u : Spatial) (hu : dot u u=1) (r : ℝ) (hr : 0<r) {p : Flat (k+1)}
    (hp : p∈Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q))) :
    blockLift (k+1) (boost u hu r hr.ne').toContinuousLinearEquiv p ∈
      Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q)) := by
  let g := properBoost u hu r hr
  let A := (boost u hu r hr.ne').toContinuousLinearEquiv
  let B := blockLift (k+1) A
  have hB := blockLift_preserves_volume (k+1) A (preserveVolume A (boost_det u hu r hr.ne'))
  have hSym := blockLift_symmetric (k+1) A (boost_symmetric u hu r hr.ne')
  apply fourier_support_covariant (flatBoundary W k) B hB hSym ?_ hp
  intro q
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1)) q
  have he :
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B q) =
      affineGrade (g⁻¹ : ProperPoincare) (k+1) f := by
    ext x
    rw [affineGrade_apply]
    simp only [f,SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply]
    rfl
  change W (k+1) (fun _=>PUnit.unit)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (k+1))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B q)) =
      W (k+1) (fun _=>PUnit.unit) f
  rw [he]
  exact hW g⁻¹ (k+1) f

#print axioms fourier_support_covariant
#print axioms flat_fourier_support_boost
end OSWForwardTubeSupportCovariance
