/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiFlatJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

namespace NativeExactMode

variable {M : DegenerateHorizonModelOpData} {m : Fin 2 → ℤ} {a b A : ℝ}

theorem amplitude_deriv (F : NativeExactMode M m a b A) (t : ℝ) :
    HasDerivAt (fun s => ‖F.f s‖) (‖F.f t‖*(F.g t).re) t := by
  have hfun := funext (F.amplitude t)
  rw [hfun]
  have hc : Continuous (fun x => (F.g x).re) := Complex.continuous_re.comp F.continuous_g
  have h := ((hc.integral_hasStrictDerivAt t t).hasDerivAt.exp).const_mul ‖F.f t‖
  simpa using h

/-- Unit complex phase of a nonvanishing mode. Its derivative depends only
on the imaginary logarithmic rate, so no reciprocal exponentially small
amplitude is needed for any derivative estimate. -/
def unitPhase (F : NativeExactMode M m a b A) (t : ℝ) : ℂ := F.f t/(‖F.f t‖:ℂ)

theorem unitPhase_norm (F : NativeExactMode M m a b A) (t : ℝ) : ‖F.unitPhase t‖=1 := by
  rw [unitPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (F.nonzero_f t))]

theorem unitPhase_smooth (F : NativeExactMode M m a b A) :
    ContDiffOn ℝ (⊤ : ℕ∞) F.unitPhase (Ioo a b) := by
  intro t ht
  have h := F.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hn := ContDiffAt.norm ℂ h (F.nonzero_f t)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (‖F.f s‖:ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hn
  unfold unitPhase
  simpa only [div_eq_mul_inv] using
    (h.mul (hc.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (F.nonzero_f t))))).contDiffWithinAt

theorem relative_deriv {m' : Fin 2 → ℤ} {a' b' A' : ℝ}
    (F : NativeExactMode M m a b A) (G : NativeExactMode M m' a' b' A') (t : ℝ) :
    HasDerivAt (fun s => F.f s/(‖G.f s‖:ℂ))
      ((F.f t/(‖G.f t‖:ℂ))*(F.g t-((G.g t).re:ℂ))) t := by
  have hnorm' : HasDerivAt (fun s => (‖G.f s‖:ℂ))
      ((‖G.f t‖:ℂ)*((G.g t).re:ℂ)) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (G.amplitude_deriv t)
    change HasDerivAt (fun s => (‖G.f s‖:ℂ)) _ t at h
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul] using h
  have hne : (‖G.f t‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.nonzero_f t))
  have h := (F.df t).div hnorm' hne
  convert h using 1
  field_simp [hne]

theorem unitPhase_deriv (F : NativeExactMode M m a b A) (t : ℝ) :
    HasDerivAt F.unitPhase (F.unitPhase t*(Complex.I*((F.g t).im:ℂ))) t := by
  have h := F.relative_deriv F t
  have hG : F.g t-((F.g t).re:ℂ)=Complex.I*((F.g t).im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hG] at h
  exact h

/-- Radial phase, of modulus one at every positive physical radius. -/
def unitRadial (F : NativeExactMode M m a b A) (r : ℝ) : ℂ := F.unitPhase (-Real.log r)

def unitWave (F : NativeExactMode M m a b A) : Vec3→ℝ := nativeWave m F.unitRadial

theorem unitRadial_deriv (F : NativeExactMode M m a b A) {r : ℝ} (hr : 0<r) :
    HasDerivAt F.unitRadial (-(F.unitRadial r*(Complex.I*((F.g (-Real.log r)).im:ℂ)))/(r:ℂ)) r := by
  have h := (F.unitPhase_deriv (-Real.log r)).scomp r (Real.hasDerivAt_log hr.ne').neg
  change HasDerivAt F.unitRadial _ r at h
  convert h using 1
  simp [unitRadial,Algebra.smul_def,div_eq_mul_inv]
  ring

theorem unitRadial_norm (F : NativeExactMode M m a b A) (r : ℝ) :
    ‖F.unitRadial r‖=1 := F.unitPhase_norm _

theorem unitWave_periodic (F : NativeExactMode M m a b A) : IsPeriodicT2_3 F.unitWave :=
  nativeWave_periodic m _

theorem unitWave_smooth (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ht : -Real.log (z 0)∈Ioo a b) : ContDiffAt ℝ (⊤ : ℕ∞) F.unitWave z := by
  apply nativeWave_contDiffAt m
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => -Real.log r) (z 0) := (Real.contDiffAt_log.mpr hr.ne').neg
  exact (F.unitPhase_smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).comp (z 0) hl

theorem unitWave_norm_phase (F : NativeExactMode M m a b A) (z : Vec3) :
    ‖F.unitRadial (z 0)*phaseFactor m z‖=1 := by
  rw [norm_mul,F.unitRadial_norm,phaseFactor_norm,one_mul]

theorem unitWave_pderiv_zero (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 0 F.unitWave z=(F.g (-Real.log (z 0))).im/(z 0)*
      (F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 0 (F.unitRadial_deriv hr).differentiableAt,wavePartial_zero]
  unfold nativeWave
  rw [(F.unitRadial_deriv hr).deriv]
  simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  field_simp [hr.ne']

theorem unitWave_pderiv_one (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 1 F.unitWave z= -(m 0:ℝ)*(F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 1 (F.unitRadial_deriv hr).differentiableAt,wavePartial_one]
  simp [nativeWave,Complex.mul_re,Complex.mul_im]
  ring

theorem unitWave_pderiv_two (F : NativeExactMode M m a b A) {z : Vec3} (hr : 0<z 0) :
    pderiv3 2 F.unitWave z= -(m 1:ℝ)*(F.unitRadial (z 0)*phaseFactor m z).im := by
  rw [unitWave,nativeWave_pderiv m 2 (F.unitRadial_deriv hr).differentiableAt,wavePartial_two]
  simp [nativeWave,Complex.mul_re,Complex.mul_im]
  ring

/-- Exact principal symbol identity at the dominant unit phase. In the
nodal region its positive term is precisely the actual squared native gap. -/
theorem unitWave_carre (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ha : M.a (z 0)≠0) :
    let t := -Real.log (z 0)
    let η := (F.g t).im
    let D := M.cylDrift (m 0) (m 1) t
    let Q := M.cylQuad (m 0) (m 1) t
    M.carreDuChamp F.unitWave F.unitWave z =
      M.a (z 0)*(F.unitRadial (z 0)*phaseFactor m z).im^2*((η-D)^2+Q-D^2) := by
  intro t η D Q
  have he1 : Real.exp (-t)=z 0 := by dsimp [t]; rw [neg_neg,Real.exp_log hr]
  have he2 : Real.exp t=1/(z 0) := by dsimp [t]; rw [Real.exp_neg,Real.exp_log hr,one_div]
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [Fin.sum_univ_two,Fin.isValue,
    show (0:Fin 2).succ=(1:Fin 3) by decide,show (1:Fin 2).succ=(2:Fin 3) by decide]
  rw [F.unitWave_pderiv_zero hr,F.unitWave_pderiv_one hr,F.unitWave_pderiv_two hr]
  dsimp [D,Q,DegenerateHorizonModelOpData.cylDrift,DegenerateHorizonModelOpData.cylQuad]
  rw [he1,he2]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hr.ne',ha]
  ring

theorem unitWave_nodal_gap (F : NativeExactMode M m a b A) {z : Vec3}
    (hr : 0<z 0) (ha : 0<M.a (z 0))
    (hgap : 0<nativeGap M m (-Real.log (z 0))) (hnod : |F.unitWave z|≤3/4) :
    (7/16:ℝ)*M.a (z 0)*(nativeGap M m (-Real.log (z 0)))^2≤
      M.carreDuChamp F.unitWave F.unitWave z := by
  let p := F.unitRadial (z 0)*phaseFactor m z
  let t := -Real.log (z 0)
  have hnorm := F.unitWave_norm_phase z
  have hnq : p.re^2+p.im^2=1 := by
    change ‖p‖=1 at hnorm
    have h := Complex.normSq_eq_norm_sq p
    rw [hnorm] at h
    simpa [Complex.normSq_apply,pow_two] using h
  have hn : |p.re|≤3/4 := hnod
  have hp : 7/16≤p.im^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg p.re) hn 2
    rw [sq_abs] at h
    nlinarith
  have hgpos : 0<M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sqrt_pos.mp hgap
  have hg : (nativeGap M m t)^2=M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 :=
    Real.sq_sqrt hgpos.le
  rw [F.unitWave_carre hr ha.ne',show -Real.log (z 0)=t from rfl,hg]
  change (7/16:ℝ)*M.a (z 0)*_≤M.a (z 0)*p.im^2*_
  calc
    _ ≤ M.a (z 0)*p.im^2*(M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2) := by
      rw [mul_comm (7/16:ℝ) (M.a (z 0))]
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [sq_nonneg ((F.g t).im-M.cylDrift (m 0) (m 1) t)]

end NativeExactMode

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
