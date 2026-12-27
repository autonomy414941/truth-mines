/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiChain3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- Native angular phase as a continuous linear map, preserving the actual
integer torus frequencies. -/
def phaseAngle (m : Fin 2 → ℤ) : Vec3 →L[ℝ] ℝ :=
  (m 0:ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3) +
    (m 1:ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)

def phaseFactor (m : Fin 2 → ℤ) (z : Vec3) : ℂ :=
  Complex.exp ((phaseAngle m z:ℂ)*Complex.I)

def nativeWave (m : Fin 2 → ℤ) (F : ℝ → ℂ) (z : Vec3) : ℝ :=
  (F (z 0)*phaseFactor m z).re

theorem phaseFactor_norm (m : Fin 2 → ℤ) (z : Vec3) : ‖phaseFactor m z‖=1 := by
  simp [phaseFactor,Complex.norm_exp,Complex.mul_re]

theorem phaseAngle_eq (m : Fin 2 → ℤ) (z : Vec3) :
    phaseAngle m z=(m 0:ℝ)*z 1+(m 1:ℝ)*z 2 := by
  simp [phaseAngle,EuclideanSpace.proj]

theorem nativeWave_periodic (m : Fin 2 → ℤ) (F : ℝ → ℂ) : IsPeriodicT2_3 (nativeWave m F) := by
  intro r φ₁ φ₂
  have h1 : phaseFactor m (mkVec3 r (φ₁+2*Real.pi) φ₂)=phaseFactor m (mkVec3 r φ₁ φ₂) := by
    unfold phaseFactor
    rw [phaseAngle_eq,phaseAngle_eq]
    change Complex.exp (((m 0:ℝ)*(φ₁+2*Real.pi)+(m 1:ℝ)*φ₂:ℝ)*Complex.I)=
      Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*φ₂:ℝ)*Complex.I)
    push_cast
    rw [show (((m 0:ℂ)*((φ₁:ℂ)+2*Real.pi)+(m 1:ℂ)*φ₂))*Complex.I=
      ((m 0:ℂ)*φ₁+(m 1:ℂ)*φ₂)*Complex.I+(m 0:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have h2 : phaseFactor m (mkVec3 r φ₁ (φ₂+2*Real.pi))=phaseFactor m (mkVec3 r φ₁ φ₂) := by
    unfold phaseFactor
    rw [phaseAngle_eq,phaseAngle_eq]
    change Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*(φ₂+2*Real.pi):ℝ)*Complex.I)=
      Complex.exp (((m 0:ℝ)*φ₁+(m 1:ℝ)*φ₂:ℝ)*Complex.I)
    push_cast
    rw [show (((m 0:ℂ)*φ₁+(m 1:ℂ)*((φ₂:ℂ)+2*Real.pi)))*Complex.I=
      ((m 0:ℂ)*φ₁+(m 1:ℂ)*φ₂)*Complex.I+(m 1:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  constructor
  · unfold nativeWave
    rw [h1]
    rfl
  · unfold nativeWave
    rw [h2]
    rfl

theorem nativeWave_contDiffAt (m : Fin 2 → ℤ) {F : ℝ → ℂ} {z : Vec3}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (nativeWave m F) z := by
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => w 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) (phaseFactor m) z := by
    unfold phaseFactor
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (phaseAngle m w:ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (phaseAngle m).contDiff.contDiffAt
    exact (hc.mul contDiffAt_const).cexp
  exact Complex.reCLM.contDiff.contDiffAt.comp z ((hF.comp z hP).mul hA)

/-- Take a native coordinate derivative by differentiating the genuine
complex Fourier lift before taking the real part. -/
def wavePartial (m : Fin 2 → ℤ) (i : Fin 3) (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((basisVec3 i) 0:ℂ)*deriv F r + (phaseAngle m (basisVec3 i):ℂ)*Complex.I*F r

theorem nativeWave_pderiv (m : Fin 2 → ℤ) (i : Fin 3) {F : ℝ → ℂ} {z : Vec3}
    (hF : DifferentiableAt ℝ F (z 0)) :
    pderiv3 i (nativeWave m F) z=nativeWave m (wavePartial m i F) z := by
  let P : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)
  have hF' : HasDerivAt F (deriv F (P z)) (P z) := by
    rw [show P z=z 0 from rfl]
    exact hF.hasDerivAt
  have h1 := hF'.hasFDerivAt.comp z P.hasFDerivAt
  have h2a := Complex.ofRealCLM.hasFDerivAt.comp z (phaseAngle m).hasFDerivAt
  have h2 := (h2a.mul_const Complex.I).cexp
  have h3 := Complex.reCLM.hasFDerivAt.comp z (h1.mul h2)
  have h4 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) h3.fderiv
  change fderiv ℝ (nativeWave m F) z (basisVec3 i)=_ at h4
  change fderiv ℝ (nativeWave m F) z (basisVec3 i)=_
  rw [h4]
  simp [nativeWave,wavePartial,phaseFactor,P,Algebra.smul_def]
  ring_nf

theorem wavePartial_zero (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 0 F=deriv F := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_one (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 1 F=fun r => (m 0:ℂ)*Complex.I*F r := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_two (m : Fin 2 → ℤ) (F : ℝ → ℂ) :
    wavePartial m 2 F=fun r => (m 1:ℂ)*Complex.I*F r := by
  funext r
  simp [wavePartial,phaseAngle_eq,basisVec3,EuclideanSpace.single]

theorem wavePartial_smooth (m : Fin 2 → ℤ) (i : Fin 3) {F : ℝ → ℂ} {r : ℝ}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F r) : ContDiffAt ℝ (⊤ : ℕ∞) (wavePartial m i F) r := by
  unfold wavePartial
  exact (contDiffAt_const.mul (hF.derivWithin (by simp))).add (contDiffAt_const.mul hF)

theorem nativeWave_pderiv2 (m : Fin 2 → ℤ) (i j : Fin 3)
    {F : ℝ → ℂ} {z : Vec3}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    pderiv3 i (pderiv3 j (nativeWave m F)) z =
      nativeWave m (wavePartial m i (wavePartial m j F)) z := by
  have hF1 : ContDiffAt ℝ 1 F (z 0) := hF.of_le (by simp)
  have hloc := hF1.eventually (by simp)
  have hp : pderiv3 j (nativeWave m F)=ᶠ[𝓝 z] nativeWave m (wavePartial m j F) := by
    have hP : Continuous (fun w : Vec3 => w 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hP.continuousAt.tendsto.eventually hloc] with w hw
    exact nativeWave_pderiv m j (hw.differentiableAt (by simp))
  have heq : pderiv3 i (pderiv3 j (nativeWave m F)) z=
      pderiv3 i (nativeWave m (wavePartial m j F)) z := by
    change fderiv ℝ _ _ _=fderiv ℝ _ _ _
    rw [hp.fderiv_eq]
  rw [heq]
  exact nativeWave_pderiv m i ((wavePartial_smooth m j hF).differentiableAt (by simp))

/-- Exact radial ordinary differential expression of the original frozen
operator on integer Fourier mode (m). -/
def radialOperator (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  (M.a r*r^2:ℝ)*(deriv (deriv F) r)+
    2*Complex.I*(((M.Ω₁+r*M.b₁ r)*(m 0:ℝ)+(M.Ω₂+r*M.b₂ r)*(m 1:ℝ)):ℝ)*deriv F r+
    (M.c₀ r*r:ℝ)*deriv F r-
    (∑ i : Fin 2, ∑ j : Fin 2, (M.γInv r i j*(m i:ℝ)*(m j:ℝ):ℝ))*F r

theorem nativeWave_applyP0 (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ)
    {F : ℝ → ℂ} {z : Vec3} (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (z 0)) :
    M.applyP0 (nativeWave m F) z=nativeWave m (radialOperator M m F) z := by
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [Fin.sum_univ_two,Fin.isValue]
  rw [nativeWave_pderiv2 m 0 0 hF,nativeWave_pderiv2 m 1 0 hF,
    nativeWave_pderiv2 m 2 0 hF,
    nativeWave_pderiv2 m (0:Fin 2).succ (0:Fin 2).succ hF,
    nativeWave_pderiv2 m (0:Fin 2).succ (1:Fin 2).succ hF,
    nativeWave_pderiv2 m (1:Fin 2).succ (0:Fin 2).succ hF,
    nativeWave_pderiv2 m (1:Fin 2).succ (1:Fin 2).succ hF,
    nativeWave_pderiv m 0 (hF.differentiableAt (by simp))]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,show (1:Fin 2).succ=(2:Fin 3) by decide,
    wavePartial_zero,wavePartial_one,wavePartial_two]
  simp [radialOperator,nativeWave,Fin.sum_univ_two,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

namespace NativeExactMode

variable {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}

def radial (F : NativeExactMode M m a b A) (r : ℝ) : ℂ := F.f (-Real.log r)

def wave (F : NativeExactMode M m a b A) : Vec3 → ℝ := nativeWave m F.radial

theorem wave_periodic (F : NativeExactMode M m a b A) : IsPeriodicT2_3 F.wave :=
  nativeWave_periodic m F.radial

theorem radial_smooth (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ht : -Real.log r∈Ioo a b) :
    ContDiffAt ℝ (⊤ : ℕ∞) F.radial r :=
  (F.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp r
    ((Real.contDiffAt_log.mpr hr.ne').neg)

theorem wave_smooth (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ht : -Real.log (z 0)∈Ioo a b) :
    ContDiffAt ℝ (⊤ : ℕ∞) F.wave z :=
  nativeWave_contDiffAt m (F.radial_smooth hr ht)

theorem radial_deriv (F : NativeExactMode M m a b A) {r : ℝ} (hr : 0<r) :
    deriv F.radial r= -(deriv F.f (-Real.log r))/(r:ℂ) := by
  have hl := (Real.hasDerivAt_log hr.ne').neg
  have h := (F.df (-Real.log r)).scomp r hl
  change HasDerivAt F.radial _ r at h
  rw [h.deriv,(F.df (-Real.log r)).deriv]
  simp [Algebra.smul_def,div_eq_mul_inv]
  ring

theorem radial_second (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ht : -Real.log r∈Ioo a b) :
    deriv (deriv F.radial) r =
      (deriv (deriv F.f) (-Real.log r)+deriv F.f (-Real.log r))/(r:ℂ)^2 := by
  let t := -Real.log r
  have hl := (Real.hasDerivAt_log hr.ne').neg
  have hd : HasDerivAt (deriv F.f) (deriv (deriv F.f) t) t := by
    have h := F.ode t ht
    rw [h.deriv]; exact h
  have hcomp := hd.scomp r hl
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).inv hrC
  have h := (hcomp.neg.mul hinv)
  have heq : (fun s => -(deriv F.f (-Real.log s))*(s:ℂ)⁻¹)=ᶠ[𝓝 r] deriv F.radial := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [F.radial_deriv hs,div_eq_mul_inv]
  change HasDerivAt (fun s => -(deriv F.f (-Real.log s))*(s:ℂ)⁻¹) _ r at h
  have h' := h.congr_of_eventuallyEq heq.symm
  rw [h'.deriv]
  simp [Algebra.smul_def,t]
  field_simp [hrC]

theorem radialOperator_zero (F : NativeExactMode M m a b A) {r : ℝ}
    (hr : 0<r) (ha : M.a r≠0) (ht : -Real.log r∈Ioo a b) :
    radialOperator M m F.radial r=0 := by
  let t := -Real.log r
  have he1 : Real.exp (-t)=r := by dsimp [t]; rw [neg_neg,Real.exp_log hr]
  have he2 : Real.exp t=1/r := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hr,one_div]
  have hODE := (F.ode t ht).deriv
  unfold nativeRadialDrift DegenerateHorizonModelOpData.cylDrift
    DegenerateHorizonModelOpData.cylQuad at hODE
  rw [he1,he2] at hODE
  unfold radialOperator
  rw [F.radial_second hr ht,F.radial_deriv hr]
  change _=0
  rw [show -Real.log r=t from rfl, hODE]
  simp only [radial,t,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_intCast,Complex.ofReal_one]
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have haC : (M.a r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha
  field_simp [hrC,haC]
  ring

theorem wave_solves (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0)
    (ha : M.a (z 0)≠0) (ht : -Real.log (z 0)∈Ioo a b) :
    M.applyP0 F.wave z=0 := by
  rw [wave,nativeWave_applyP0 M m (F.radial_smooth hr ht)]
  simp [nativeWave,F.radialOperator_zero hr ha ht]

end NativeExactMode

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
