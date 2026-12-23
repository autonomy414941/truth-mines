import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedExponentialProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeLocalityProbe

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardTubePolarMargin OSWForwardTubeJointMomentum OSWForwardTubeBoundarySupport
open OSWForwardTubeConeMask OSWForwardTubeMaskedExponential OSWForwardTubeLocality

namespace OSWForwardTubeActualKernel

set_option synthInstance.maxHeartbeats 100000

abbrev ComplexFlat (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin 4)

def imaginary (n : ℕ) (z : ComplexFlat n) : Flat n :=
  WithLp.toLp 2 fun j => (z j).im

theorem continuous_imaginary (n : ℕ) : Continuous (imaginary n) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 4 => ℝ)).symm.continuous.comp
  exact continuous_pi fun j => Complex.continuous_im.comp
    (PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _ : Fin n × Fin 4=>ℂ) j).continuous

/-- The intrinsic forward tube: every adjacent imaginary separation
lies in the interior of the actual physical forward light cone. -/
def forwardTube (k : ℕ) : Set (ComplexFlat (k+1)) :=
  {z | ForwardImaginary k (imaginary (k+1) z)}

theorem forwardTube_open (k : ℕ) : IsOpen (forwardTube k) := by
  have hsp : Continuous (spatialPart : Euclidean4→SpatialGap) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.continuous.comp
      (continuous_pi fun j=>(PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) j.succ).continuous)
  have hf (j : Fin k) : Continuous (fun z : ComplexFlat (k+1) =>
      (flat (k+1)).symm (imaginary (k+1) z) j.succ-(flat (k+1)).symm (imaginary (k+1) z) j.castSucc) := by
    let g := (flat (k+1)).symm ∘ imaginary (k+1)
    have hg : Continuous g := (flat (k+1)).symm.continuous.comp (continuous_imaginary _)
    exact ((continuous_apply j.succ).comp hg).sub ((continuous_apply j.castSucc).comp hg)
  rw [show forwardTube k = ⋂ j : Fin k,
        {z | StrictFuture ((flat (k+1)).symm (imaginary (k+1) z) j.succ-
          (flat (k+1)).symm (imaginary (k+1) z) j.castSucc)} by
      ext z; simp [forwardTube,ForwardImaginary]]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (hsp.comp (hf j)).norm ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) 0).continuous.comp (hf j))

def phaseLinear (n : ℕ) : ComplexFlat n →L[ℂ] (Flat n→L[ℝ]ℂ) :=
  ((((2*Real.pi:ℝ):ℂ)*I) : ℂ) •
    ∑ j : Fin n × Fin 4,
      (PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _ : Fin n × Fin 4=>ℂ) j).smulRight
        (Complex.ofRealCLM.comp (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin n × Fin 4=>ℝ) j))

theorem phaseLinear_apply (n : ℕ) (z : ComplexFlat n) (p : Flat n) :
    phaseLinear n z p = (((2*Real.pi:ℝ):ℂ)*I)*∑ j, (p j:ℂ)*z j := by
  simp [phaseLinear,mul_comm]

theorem phaseLinear_re (n : ℕ) (z : ComplexFlat n) (p : Flat n) :
    (phaseLinear n z p).re = -(2*Real.pi)*inner ℝ p (imaginary n z) := by
  rw [phaseLinear_apply,PiLp.inner_apply]
  simp [Complex.mul_re,Complex.mul_im,imaginary,mul_comm, mul_left_comm]

/-- Parts of the mask which depend neither on the point nor its neighborhood. -/
structure ConeMask (k : ℕ) where
  χ : Flat (k+1) → ℂ
  U : Set (Flat (k+1))
  smoothGrowth : χ.HasTemperateGrowth
  openU : IsOpen U
  includesSpectrum : absoluteSpectrum k ⊆ U
  oneOn : EqOn χ (fun _=>1) U

structure AdmissibleMask {k : ℕ} (z : ComplexFlat (k+1)) extends ConeMask k where
  a : ℝ
  b : ℝ
  a_pos : 0<a
  decays : ∀ p ∈ tsupport χ, (phaseLinear (k+1) z p).re≤ b-a*‖p‖

theorem exists_locally_uniform_tube_mask {k : ℕ} {z : ComplexFlat (k+1)}
    (hz : z∈forwardTube k) :
    ∃ (M : ConeMask k) (a b : ℝ) (V : Set (ComplexFlat (k+1))), 0<a ∧ IsOpen V ∧ z∈V ∧
      ∀ w∈V, ∀ p∈tsupport M.χ, (phaseLinear (k+1) w p).re≤ b-a*‖p‖ := by
  obtain ⟨δ,hδ,hS⟩ := absoluteSpectrum_uniform_margin hz
  obtain ⟨χ,U,hχ,hU,hSU,h₁,hdec⟩ := exists_cone_mask _ hδ hS
  let M : ConeMask k := ⟨χ,U,hχ,hU,hSU,h₁⟩
  let a := Real.pi*δ/2
  have ha : 0<a := by dsimp [a]; positivity
  let V := (phaseLinear (k+1)) ⁻¹' Metric.ball (phaseLinear (k+1) z) a
  have hV : IsOpen V := Metric.isOpen_ball.preimage (phaseLinear (k+1)).continuous
  refine ⟨M,a,2*Real.pi,V,ha,hV,Metric.mem_ball_self ha,?_⟩
  intro w hw p hp
  have hn : ‖phaseLinear (k+1) w - phaseLinear (k+1) z‖<a := by
    simpa only [V,mem_preimage,Metric.mem_ball,dist_eq_norm] using hw
  ·
    have hwp : (phaseLinear (k+1) w p - phaseLinear (k+1) z p).re ≤ a*‖p‖ := by
      calc
        _ ≤ ‖phaseLinear (k+1) w p-phaseLinear (k+1) z p‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ ≤ ‖phaseLinear (k+1) w-phaseLinear (k+1) z‖*‖p‖ :=
          (phaseLinear (k+1) w-phaseLinear (k+1) z).le_opNorm p
        _ ≤ a*‖p‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
    have hzp : (phaseLinear (k+1) z p).re ≤ 2*Real.pi-(Real.pi*δ)*‖p‖ := by
      rw [phaseLinear_re]
      have he := mul_le_mul_of_nonneg_left (hdec p hp) (show 0≤2*Real.pi by positivity)
      nlinarith only [he]
    rw [Complex.sub_re] at hwp
    dsimp [a] at *
    linarith

def AdmissibleMask.test {k : ℕ} {z : ComplexFlat (k+1)} (M : AdmissibleMask z) : 𝓢(Flat (k+1),ℂ) :=
  maskedExponential M.smoothGrowth (phaseLinear (k+1) z) M.a_pos M.b M.decays

theorem nonempty_admissibleMask {k : ℕ} {z : ComplexFlat (k+1)} (hz : z∈forwardTube k) :
    Nonempty (AdmissibleMask (k:=k) z) := by
  obtain ⟨M,a,b,V,ha,_,hzV,h⟩ := exists_locally_uniform_tube_mask hz
  exact ⟨⟨M,a,b,ha,h _ hzV⟩⟩

theorem compare_admissibleMask {k : ℕ} {z : ComplexFlat (k+1)}
    (D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hD : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>D f) ⊆ absoluteSpectrum k)
    (M N : AdmissibleMask (k:=k) z) : D M.test=D N.test := by
  apply tempered_congr_near_support D (M.openU.inter N.openU)
    (fun x hx=>⟨M.includesSpectrum (hD hx),N.includesSpectrum (hD hx)⟩)
  intro p hp
  change M.χ p*Complex.exp (phaseLinear (k+1) z p)=N.χ p*Complex.exp (phaseLinear (k+1) z p)
  rw [M.oneOn hp.1,N.oneOn hp.2]

/-- The value of a single distributional Fourier–Laplace continuation,
with no momentum cutoff in the result. -/
def forwardLaplace {k : ℕ} (D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (z : ComplexFlat (k+1)) : ℂ := by
  classical
  exact if h : z∈forwardTube k then D (Classical.choice (nonempty_admissibleMask h)).test else 0

theorem forwardLaplace_eq {k : ℕ} {z : ComplexFlat (k+1)}
    (D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ)
    (hD : Distribution.dsupport (fun f : 𝓢(Flat (k+1),ℂ)=>D f) ⊆ absoluteSpectrum k)
    (hz : z∈forwardTube k) (M : AdmissibleMask (k:=k) z) : forwardLaplace D z=D M.test := by
  classical
  rw [forwardLaplace,dite_eq_left hz]
  exact compare_admissibleMask D hD _ _

#print axioms phaseLinear_re
#print axioms exists_locally_uniform_tube_mask
#print axioms compare_admissibleMask
#print axioms forwardLaplace_eq
end OSWForwardTubeActualKernel
