/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanOrbitJets
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CompactSmoothIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ArchimedeanRowFourier

/-! # Compact smooth orbit families and their Fourier jets

A compactly supported family of smooth vectors in the actual open
matrix chart has a compactly supported smooth family of each identity
jet. Its Banach-valued Fourier transform consists of smooth vectors
whose identity jets are precisely the Fourier transforms of the jets.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Function
open scoped ContDiff SchwartzMap FourierTransform ComplexInnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {A V E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (ρ : Aˣ→*(E→L[ℂ] E))
local notation "Ω" => unitAlgebraDomain A

omit [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] [CompleteSpace E] in
theorem unitOrbit_smul (c : ℂ) (x : E) (a : A) :
    unitOrbit ρ (c•x) a=c•unitOrbit ρ x a := by
  by_cases ha : IsUnit a
  · simp only [unitOrbit,dite_eq_left ha,map_smul]
  · simp only [unitOrbit,dite_eq_right ha,smul_zero]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] in
theorem unitOrbit_integral {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f : Z→E) (hf : Integrable f μ) (a : A) :
    unitOrbit ρ (∫ z,f z ∂μ) a=∫ z,unitOrbit ρ (f z) a ∂μ := by
  by_cases ha : IsUnit a
  · simp only [unitOrbit,dite_eq_left ha]
    exact ((ρ ha.unit).integral_comp_comm hf).symm
  · simp only [unitOrbit,dite_eq_right ha,integral_zero]

/-- The family of orbit functions is smooth in the genuine real unit
chart and in the row variables together. -/
def SmoothCompactOrbitFamily (w : 𝓢(V,E)) : Prop :=
  HasCompactSupport (w : V→E) ∧
    ContDiffOn ℝ ∞ (fun p : A×V=>unitOrbit ρ (w p.2) p.1) (Ω×ˢuniv)

/-- A smooth section on a single open row chart can be cut off there
and transported into a compact smooth family of actual vectors. -/
theorem exists_smoothCompactOrbitFamily
    (x : E) (hx : SmoothUnitVector ρ x)
    (φ : V→ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {o : Set V} (ho : IsOpen o) (hφo : tsupport φ⊆o)
    (b : V→Aˣ) (hb : ContDiffOn ℝ ∞ (fun y=>(b y:A)) o) :
    ∃ w : 𝓢(V,E),SmoothCompactOrbitFamily ρ w ∧
      ∀ y,w y=φ y • ρ (b y) x := by
  let w₀ (y : V) := φ y • ρ (b y) x
  let F (p : A×V) := φ p.2 • unitOrbit ρ x (p.1*(b p.2:A))
  have hFc : ContDiffOn ℝ ∞ F (Ω×ˢo) :=
    (hφ.comp contDiff_snd).contDiffOn.smul
      (hx.comp (contDiffOn_fst.mul (hb.comp contDiffOn_snd
        (fun p hp=>hp.2))) (fun p hp=>hp.1.mul (b p.2).isUnit))
  have hFall : ContDiffOn ℝ ∞ F (Ω×ˢuniv) := by
    intro p hp
    by_cases hpo : p.2∈o
    · exact (hFc.contDiffAt ((Units.isOpen.prod ho).mem_nhds ⟨hp.1,hpo⟩)).contDiffWithinAt
    · have hn : p.2∉tsupport φ := fun h=>hpo (hφo h)
      have he : F=ᶠ[𝓝 p] (fun _=>(0:E)) := by
        filter_upwards [(continuous_snd.continuousAt (x:=p)).eventually
          (isClosed_closure.isOpen_compl.mem_nhds hn)] with q hq
        change φ q.2 • unitOrbit ρ x (q.1*(b q.2:A))=0
        have hφ0 : φ q.2=0 := notMem_support.mp (fun h=>hq (subset_closure h))
        rw [hφ0,zero_smul]
      exact ((contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq he).contDiffWithinAt
  have hw : w₀=(fun y=>F (1,y)) := by
    funext y
    simp [w₀,F]
  have hwd : ContDiff ℝ ∞ w₀ := by
    rw [hw,←contDiffOn_univ]
    exact hFall.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _=>⟨isUnit_one,mem_univ _⟩)
  have hwc : HasCompactSupport w₀ :=
    hφc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy=>by
        by_contra hn
        exact hy (by simp [w₀,notMem_support.mp (fun h=>hn (subset_closure h))])) isClosed_closure)
  let w := hwc.toSchwartzMap hwd
  refine ⟨w,⟨hwc,?_⟩,fun _=>rfl⟩
  apply hFall.congr
  intro p hp
  change unitOrbit ρ (φ p.2 • ρ (b p.2) x) p.1=F p
  rw [unitOrbit_smul,←unitOrbit_mul_right]

/-- The actual identity jets of a compact smooth family are Schwartz
families with values in the native continuous multilinear spaces. -/
theorem exists_schwartz_identityJet (w : 𝓢(V,E)) (hw : SmoothCompactOrbitFamily ρ w)
    (m : ℕ) :
    ∃ J : 𝓢(V,A [×m]→L[ℝ] E),
      ∀ y,J y=iteratedFDeriv ℝ m (unitOrbit ρ (w y)) 1 := by
  let j (y : V) := iteratedFDeriv ℝ m (unitOrbit ρ (w y)) 1
  let F (p : A×V) := unitOrbit ρ (w p.2) p.1
  let L : ((A×V) [×m]→L[ℝ] E)→L[ℝ](A [×m]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m=>ContinuousLinearMap.inl ℝ A V)
  have hjy (y : V) : j y=L (iteratedFDeriv ℝ m F (1,y)) :=
    iteratedFDeriv_section_prod Units.isOpen F hw.2 m 1 isUnit_one y
  have hJd : ContDiff ℝ ∞ j := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hp : (1,y)∈Ω×ˢ(univ : Set V) := ⟨isUnit_one,mem_univ _⟩
    have h := (hw.2.contDiffAt ((Units.isOpen.prod isOpen_univ).mem_nhds hp)).iteratedFDeriv_right
      (m:=∞) (i:=m) (by simp)
    rw [show j=(fun z=>L (iteratedFDeriv ℝ m F (1,z))) from funext hjy]
    exact L.contDiff.contDiffAt.comp y (h.comp y (contDiff_const.prodMk contDiff_id).contDiffAt)
  have hJc : HasCompactSupport j := by
    apply hw.1.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro y hy
    by_contra hn
    have hw0 : w y=0 := notMem_support.mp (fun h=>hn (subset_closure h))
    have he : unitOrbit ρ (w y)=(fun _=>(0:E)) := by
      funext a
      rw [hw0,unitOrbit]
      split <;> simp
    apply hy
    change iteratedFDeriv ℝ m (unitOrbit ρ (w y)) 1=0
    rw [he]
    cases m with
    | zero => ext t; simp
    | succ m => rw [iteratedFDeriv_const_of_ne (by simp)]; rfl
  exact ⟨hJc.toSchwartzMap hJd,fun _=>rfl⟩

/-- In the actual Banach representation, Fourier transforming a compact
smooth orbit family takes the same Fourier transform of every identity
jet. This follows from genuine dominated differentiation, not a
commutation hypothesis on an unbounded infinitesimal operator. -/
theorem smoothUnitVector_fourier_identityJet
    (w : 𝓢(V,E)) (hw : SmoothCompactOrbitFamily ρ w)
    (u : V) :
    SmoothUnitVector ρ ((𝓕 w) u) ∧
      ∀ m (J : 𝓢(V,A [×m]→L[ℝ] E)),
        (∀ y,J y=iteratedFDeriv ℝ m (unitOrbit ρ (w y)) 1)→
        iteratedFDeriv ℝ m (unitOrbit ρ ((𝓕 w) u)) 1=(𝓕 J) u := by
  let p (y : V) : ℂ := Complex.exp (↑(-2*Real.pi*inner ℝ y u)*Complex.I)
  let F (a : A×V) := p a.2 • unitOrbit ρ (w a.2) a.1
  have hp : ContDiff ℝ ∞ p := by
    have hinner : ContDiff ℝ ∞ (fun y : V=>inner ℝ y u) := by
      rw [show (fun y : V=>inner ℝ y u)=(innerSL ℝ u : V→ℝ) by
        funext y; exact real_inner_comm _ _]
      exact (innerSL ℝ u).contDiff
    have hreal : ContDiff ℝ ∞ (fun y : V=>-2*Real.pi*inner ℝ y u) :=
      contDiff_const.mul hinner
    exact (Complex.contDiff_exp (𝕜:=ℝ) (n:=∞)).comp
      ((Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const)
  have hF : ContDiffOn ℝ ∞ F (Ω×ˢ(univ : Set V)) :=
    (hp.comp contDiff_snd).contDiffOn.smul hw.2
  have hzero (a : A) (_ : a∈Ω) (y : V) (hy : y∉tsupport (w:V→E)) :
      F (a,y)=0 := by
    have hw0 : w y=0 := notMem_support.mp (fun h=>hy (subset_closure h))
    simp only [F,hw0,unitOrbit]
    split <;> simp
  obtain ⟨hs,hjet⟩ := smooth_integral_compactSupport (μ:=volume)
    Units.isOpen F hF id continuous_id hw.1 hzero
  have hp1 (y : V) : ‖p y‖=1 := by
    unfold p
    rw [Complex.norm_exp]
    simp
  have hEq : unitOrbit ρ ((𝓕 w) u)=(fun a=>∫ y,F (a,y)) := by
    funext a
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    have hi : Integrable (fun y=>p y • w y) :=
      w.integrable.mono (hp.continuous.smul w.continuous).aestronglyMeasurable
        (Eventually.of_forall fun y=>by rw [norm_smul,hp1,one_mul])
    change unitOrbit ρ (∫ y,p y•w y) a=_
    rw [unitOrbit_integral ρ _ hi]
    exact integral_congr_ae (Eventually.of_forall fun y=>unitOrbit_smul ρ (p y) (w y) a)
  refine ⟨?_,?_⟩
  · unfold SmoothUnitVector
    rw [hEq]
    exact hs
  intro m J hJ
  apply ContinuousMultilinearMap.ext
  intro t
  have hj := hjet m 1 isUnit_one t
  change iteratedFDeriv ℝ m (fun a=>∫ y,F (a,y)) 1 t=
    ∫ y,iteratedFDeriv ℝ m (fun a=>F (a,y)) 1 t at hj
  rw [hEq,hj,SchwartzMap.fourier_coe,Real.fourier_eq']
  have hi : Integrable (fun y=>p y • J y) :=
    J.integrable.mono (hp.continuous.smul J.continuous).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw [norm_smul,hp1,one_mul])
  rw [show (∫ v,Complex.exp (↑(-2 * Real.pi * inner ℝ v u) * Complex.I) • J v) =
    ∫ y,p y•J y from rfl,ContinuousMultilinearMap.integral_apply hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    change iteratedFDeriv ℝ m (fun a=>p y•unitOrbit ρ (w y) a) 1 t=(p y•J y) t
    rw [hJ y]
    have hfd : ContDiffAt ℝ m (unitOrbit ρ (w y)) (1:A) :=
      (((hw.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun a ha=>⟨ha,mem_univ _⟩)).contDiffAt (Units.isOpen.mem_nhds isUnit_one)).of_le
        (by simp))
    rw [iteratedFDeriv_const_smul_apply' hfd]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
