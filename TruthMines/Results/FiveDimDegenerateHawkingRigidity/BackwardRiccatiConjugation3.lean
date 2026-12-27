/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiPatchModes3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

theorem native_pderiv_add {f g : Vec3→ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 3) :
    pderiv3 i (fun y => f y+g y) z=pderiv3 i f z+pderiv3 i g z := by
  unfold pderiv3 Core.Geometry.Lorentzian.Coordinate.partialAlong
  change fderiv ℝ (f+g) z (basisVec3 i)=_
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem native_pderiv_mul {f g : Vec3→ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 3) :
    pderiv3 i (fun y => f y*g y) z=f z*pderiv3 i g z+pderiv3 i f z*g z := by
  unfold pderiv3 Core.Geometry.Lorentzian.Coordinate.partialAlong
  change fderiv ℝ (f*g) z (basisVec3 i)=_
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm]

theorem native_pderiv_congr {f g : Vec3→ℝ} {z : Vec3} (h : f=ᶠ[𝓝 z]g) (i : Fin 3) :
    pderiv3 i f z=pderiv3 i g z :=
  congrArg (fun L => L (basisVec3 i)) (h.fderiv_eq (𝕜 := ℝ))

theorem native_applyP0_add (M : DegenerateHorizonModelOpData) {U : Set Vec3} (hU : IsOpen U)
    {f g : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {z : Vec3} (hz : z∈U) :
    M.applyP0 (fun y => f y+g y) z=M.applyP0 f z+M.applyP0 g z := by
  have hp (i : Fin 3) {w : Vec3} (hw : w∈U) :=
    native_pderiv_add ((hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
      ((hg.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)) i
  have hpp (i j : Fin 3) : pderiv3 i (pderiv3 j (fun y => f y+g y)) z=
      pderiv3 i (pderiv3 j f) z+pderiv3 i (pderiv3 j g) z := by
    rw [native_pderiv_congr (g := fun y => pderiv3 j f y+pderiv3 j g y) (z := z)
      (by filter_upwards [hU.mem_nhds hz] with w hw using hp j hw) i]
    exact native_pderiv_add
      (((contDiffOn_pderiv3 hU hf j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (((contDiffOn_pderiv3 hU hg j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) i
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [Fin.sum_univ_two,hpp,hp 0 hz]
  ring

theorem native_carre_add_left (M : DegenerateHorizonModelOpData) {f g h : Vec3→ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    M.carreDuChamp (fun y => f y+g y) h z=M.carreDuChamp f h z+M.carreDuChamp g h z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [Fin.sum_univ_two,native_pderiv_add hf hg]
  ring

theorem native_carre_add_right (M : DegenerateHorizonModelOpData) {f g h : Vec3→ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    M.carreDuChamp h (fun y => f y+g y) z=M.carreDuChamp h f z+M.carreDuChamp h g z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [Fin.sum_univ_two,native_pderiv_add hf hg]
  ring

theorem native_carre_mul_left (M : DegenerateHorizonModelOpData) {f g h : Vec3→ℝ} {z : Vec3}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    M.carreDuChamp (fun y => f y*g y) h z=f z*M.carreDuChamp g h z+g z*M.carreDuChamp f h z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [Fin.sum_univ_two,native_pderiv_mul hf hg]
  ring

theorem native_radial_pderiv {f : ℝ→ℝ} {c : ℝ} {z : Vec3}
    (hf : HasDerivAt f c (z 0)) (i : Fin 3) :
    pderiv3 i (fun y => f (y 0)) z=if i=0 then c else 0 := by
  have h := hf.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).hasFDerivAt
  unfold pderiv3 Core.Geometry.Lorentzian.Coordinate.partialAlong
  change fderiv ℝ (f ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3))) z (basisVec3 i)=_
  rw [h.fderiv]
  fin_cases i <;> simp [ContinuousLinearMap.comp_apply,basisVec3,EuclideanSpace.proj,EuclideanSpace.single]

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

/-- Physical logarithmic radial derivative of the exact dominant
amplitude. It is moderate even when the amplitude is superexponentially
small. -/
def amplitudeRate (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  -((C.aligned (majorIndex right n)).g (-Real.log (z 0))).re/(z 0)

theorem amplitudeRate_symbol (C : NativeModeChain M) (right : Bool) :
    SmoothSymbol (C.patchTube right) (C.amplitudeRate right) := by
  have hU := C.patchTube_open right
  have hg : SmoothSymbol (C.patchBand right) (fun n => (C.aligned (majorIndex right n)).g) := by
    cases right
    · exact C.logDerivative_symbol.restrict (C.patchBand_sub false)
    · exact C.logDerivative_symbol.shift (C.patchBand_sub_succ true)
  have hr := C.lift_time_symbol (C.patchBand_open right) (C.patchBand_sub right) (fun _ => zero_le_one) hg
  have hre := SmoothSymbol.clm hU hr Complex.reCLM
  have hi := SmoothSymbol.comp (V := C.radialBand) (f := fun (_:ℕ) (z:Vec3) => z 0)
    (g := fun (_:ℕ) (r:ℝ) => r⁻¹) hU (fun _ => isOpen_Ioo) C.radial_inv_symbol
    (C.tube_projection_symbol (C.patchBand_sub right))
    (fun n _z hz => C.tube_radialBand (C.patchBand_sub right) n hz)
  refine SmoothSymbol.congr hU (SmoothSymbol.mul hU hre.neg hi) ?_
  intro n z _hz
  unfold amplitudeRate
  simp [div_eq_mul_inv]

theorem majorAmplitude_pderiv (C : NativeModeChain M) (right : Bool) (n : ℕ) {z : Vec3}
    (hz : z∈C.patchTube right n) (i : Fin 3) :
    pderiv3 i (C.majorAmplitude right n) z=
      if i=0 then C.majorAmplitude right n z*C.amplitudeRate right n z else 0 := by
  let f := fun r => ‖(C.aligned (majorIndex right n)).f (-Real.log r)‖
  have h := ((C.aligned (majorIndex right n)).amplitude_deriv (-Real.log (z 0))).scomp (z 0)
    (Real.hasDerivAt_log hz.2.ne').neg
  have h' : HasDerivAt f (C.majorAmplitude right n z*C.amplitudeRate right n z) (z 0) := by
    change HasDerivAt f _ (z 0) at h
    convert h using 1
    simp only [majorAmplitude,amplitudeRate,div_eq_mul_inv,smul_eq_mul]
    ring
  exact native_radial_pderiv h' i

theorem amplitudeRate_angular (C : NativeModeChain M) (right : Bool) (n : ℕ) {z : Vec3}
    (hz : z∈C.patchTube right n) {i : Fin 3} (hi : i≠0) :
    pderiv3 i (C.amplitudeRate right n) z=0 := by
  let f := fun r => -((C.aligned (majorIndex right n)).g (-Real.log r)).re/r
  have ht := C.patchBand_sub_major right n hz.1
  have hg := (C.aligned (majorIndex right n)).smooth_g.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => -Real.log r) (z 0) := (Real.contDiffAt_log.mpr hz.2.ne').neg
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) f (z 0) :=
    ((Complex.reCLM.contDiff.contDiffAt.comp (z 0) (hg.comp (z 0) hlog)).neg).div contDiffAt_id hz.2.ne'
  change pderiv3 i (fun z => f (z 0)) z=0
  rw [native_radial_pderiv (hs.differentiableAt (by simp)).hasDerivAt i]
  simp [hi]

theorem majorAmplitude_second (C : NativeModeChain M) (right : Bool) (n : ℕ) {z : Vec3}
    (hz : z∈C.patchTube right n) (i : Fin 3) :
    pderiv3 i (pderiv3 0 (C.majorAmplitude right n)) z=
      if i=0 then C.majorAmplitude right n z*
        ((C.amplitudeRate right n z)^2+pderiv3 0 (C.amplitudeRate right n) z) else 0 := by
  let A := C.majorAmplitude right n
  let q := C.amplitudeRate right n
  have hU := C.patchTube_open right n
  have hA := ((C.majorAmplitude_smooth right n).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hq := (((C.amplitudeRate_symbol right).1 n).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hEq : pderiv3 0 A=ᶠ[𝓝 z]fun y => A y*q y := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact by simpa using C.majorAmplitude_pderiv right n hy 0
  rw [native_pderiv_congr hEq i,native_pderiv_mul hA hq,C.majorAmplitude_pderiv right n hz i]
  by_cases hi : i=0
  · subst i
    simp only [ite_true]
    ring
  · simp [hi,C.amplitudeRate_angular right n hz hi]

/-- The first-order term from conjugating by the true radial amplitude. -/
def amplitudeCross (C : NativeModeChain M) (right : Bool) (n : ℕ) (f : Vec3→ℝ) (z : Vec3) : ℝ :=
  C.amplitudeRate right n z*(M.a (z 0)*(z 0)^2*pderiv3 0 f z+
    (M.Ω₁+z 0*M.b₁ (z 0))*pderiv3 1 f z+
    (M.Ω₂+z 0*M.b₂ (z 0))*pderiv3 2 f z)

def amplitudePotential (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  M.a (z 0)*(z 0)^2*((C.amplitudeRate right n z)^2+pderiv3 0 (C.amplitudeRate right n) z)+
    M.c₀ (z 0)*z 0*C.amplitudeRate right n z

def conjugatedOperator (C : NativeModeChain M) (right : Bool) (n : ℕ) (f : Vec3→ℝ) (z : Vec3) : ℝ :=
  M.applyP0 f z+2*C.amplitudeCross right n f z+C.amplitudePotential right n z*f z

theorem amplitudeCross_identity (C : NativeModeChain M) (right : Bool) (n : ℕ) (f : Vec3→ℝ)
    {z : Vec3} (hz : z∈C.patchTube right n) :
    M.carreDuChamp (C.majorAmplitude right n) f z=
      C.majorAmplitude right n z*C.amplitudeCross right n f z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp amplitudeCross
  simp only [Fin.sum_univ_two,C.majorAmplitude_pderiv right n hz]
  norm_num
  ring

theorem amplitudePotential_identity (C : NativeModeChain M) (right : Bool) (n : ℕ) {z : Vec3}
    (hz : z∈C.patchTube right n) :
    M.applyP0 (C.majorAmplitude right n) z=
      C.majorAmplitude right n z*C.amplitudePotential right n z := by
  have hU := C.patchTube_open right n
  have hzero (i : Fin 2) (j : Fin 3) :
      pderiv3 j (pderiv3 i.succ (C.majorAmplitude right n)) z=0 := by
    have hEq : pderiv3 i.succ (C.majorAmplitude right n)=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [C.majorAmplitude_pderiv right n hy]
      simp
    rw [native_pderiv_congr hEq j]
    unfold pderiv3 Core.Geometry.Lorentzian.Coordinate.partialAlong
    simp
  unfold DegenerateHorizonModelOpData.applyP0 amplitudePotential
  simp only [C.majorAmplitude_second right n hz,C.majorAmplitude_pderiv right n hz,hzero]
  norm_num
  ring

theorem conjugatedOperator_identity (C : NativeModeChain M) (right : Bool) (n : ℕ)
    {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (C.patchTube right n))
    {z : Vec3} (hz : z∈C.patchTube right n) :
    M.applyP0 (fun y => C.majorAmplitude right n y*f y) z=
      C.majorAmplitude right n z*C.conjugatedOperator right n f z := by
  rw [M.applyP0_mul (C.patchTube_open right n)
    (fun y hy => (C.capRadius_native
      ⟨(C.tube_radial_small (C.patchBand_sub right) n hy).1.le,
        (C.tube_radial_small (C.patchBand_sub right) n hy).2.le⟩).1)
    (C.majorAmplitude_smooth right n) hf hz,C.amplitudeCross_identity right n f hz,
    C.amplitudePotential_identity right n hz]
  unfold conjugatedOperator
  ring

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
