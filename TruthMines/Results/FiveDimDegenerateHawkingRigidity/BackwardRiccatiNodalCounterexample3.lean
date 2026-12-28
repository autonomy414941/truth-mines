/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiGlobalJets3
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.RecordMinimizerSaturatedCarleman3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- A nonvanishing complex radial factor in a nonzero integer Fourier
mode has a nonzero real value on the actual torus. -/
theorem nativeWave_nontrivial (m : Fin 2→ℤ) (hm : m 0≠0 ∨ m 1≠0)
    (f : ℝ→ℂ) (r : ℝ) (hf : f r≠0) :
    ∃ a b : ℝ, nativeWave m f (mkVec3 r a b)≠0 := by
  by_cases h : (f r).re≠0
  · refine ⟨0,0,?_⟩
    unfold nativeWave phaseFactor
    rw [phaseAngle_eq]
    simp [h]
  · have hi : (f r).im≠0 := by
      intro hz
      apply hf
      apply Complex.ext
      · simpa using not_ne_iff.mp h
      · simpa using hz
    rcases hm with hm|hm
    · let a := Real.pi/(2*(m 0:ℝ))
      refine ⟨a,0,?_⟩
      have ha : phaseAngle m (mkVec3 r a 0)=Real.pi/2 := by
        rw [phaseAngle_eq]
        change (m 0:ℝ)*a+(m 1:ℝ)*0=_
        dsimp [a]
        field_simp [show (m 0:ℝ)≠0 by exact_mod_cast hm]
        ring
      unfold nativeWave phaseFactor
      rw [ha]
      change ((f r)*Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)).re≠0
      push_cast
      rw [Complex.exp_pi_div_two_mul_I,Complex.mul_re]
      simpa using hi
    · let b := Real.pi/(2*(m 1:ℝ))
      refine ⟨0,b,?_⟩
      have hb : phaseAngle m (mkVec3 r 0 b)=Real.pi/2 := by
        rw [phaseAngle_eq]
        change (m 0:ℝ)*0+(m 1:ℝ)*b=_
        dsimp [b]
        field_simp [show (m 1:ℝ)≠0 by exact_mod_cast hm]
        ring
      unfold nativeWave phaseFactor
      rw [hb]
      change ((f r)*Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)).re≠0
      push_cast
      rw [Complex.exp_pi_div_two_mul_I,Complex.mul_re]
      simpa using hi

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem assembled_nontrivial (C : NativeModeChain M) {ε : ℝ} (hε : 0<ε) :
    ∃ z∈modelPosSlab3 ε, C.assembledU z≠0 := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((-Real.log ε-C.t 0+C.L/2)/C.L)
  let n := j+1
  let t := C.t n-C.L/2
  have hmul := (div_lt_iff₀ C.L_pos).mp hj
  have hj' : (j:ℝ)≤(n:ℝ) := by exact_mod_cast (Nat.le_succ j)
  have ht : -Real.log ε<t := by
    dsimp [t]
    rw [C.time_eq n]
    linarith [mul_le_mul_of_nonneg_right hj' C.L_pos.le]
  let r := Real.exp (-t)
  have hr0 : 0<r := Real.exp_pos _
  have hrε : r<ε := by
    dsimp [r]
    rw [← Real.exp_log hε]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ht' : -Real.log r=t := by dsimp [r]; rw [Real.log_exp,neg_neg]
  have hn : 0<n := by dsimp [n]; omega
  obtain ⟨a,b,hab⟩ := nativeWave_nontrivial (C.m n) (C.nonzero_mode n)
    (C.aligned n).radial r ((C.aligned n).nonzero_f (-Real.log r))
  let z := mkVec3 r a b
  have hz : z∈C.middleTube n := by
    refine ⟨?_,hr0⟩
    change C.t n-C.L+3*C.h/4< -Real.log r ∧ -Real.log r<C.t n-3*C.h/4
    rw [ht']
    dsimp [t]
    exact ⟨by linarith [C.h_small,C.h_pos],by linarith [C.h_small,C.h_pos]⟩
  refine ⟨z,⟨hr0,hrε⟩,?_⟩
  rw [(C.assembled_eq_middle n hn hz).1]
  exact hab

/-- A complete real smooth, flat, periodic counterexample for every
actual native mode chain. No external coefficient or mode existence
hypotheses remain beyond that chain, which was constructed separately
for every supercritical operator and the critical model. -/
theorem exists_flat_real_counterexample (C : NativeModeChain M) :
    ∃ r₂∈Ioc (0:ℝ) M.r₀, ∃ (U W : Vec3→ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) U (modelSlab3 r₂) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W (modelSlab3 r₂) ∧
      IsPeriodicT2_3 U ∧ IsPeriodicT2_3 W ∧
      (∀ z : Vec3, z∈modelSlab3 r₂ → z 0≤0 → U z=0 ∧ W z=0) ∧
      (∀ z∈modelPosSlab3 r₂, M.applyP0 U z+W z*U z=0) ∧
      (∀ ε∈Ioc (0:ℝ) r₂, ∃ z∈modelPosSlab3 ε,U z≠0) := by
  obtain ⟨N₀,hG₀⟩ := C.patchGood_exists false
  obtain ⟨N₁,hG₁⟩ := C.patchGood_exists true
  let N := max 3 (max N₀ N₁)
  have hN : 3≤N := le_max_left _ _
  have hG₀' : C.GoodPatch false N := fun n hn => hG₀ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hG₁' : C.GoodPatch true N := fun n hn => hG₁ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  let r₂ := C.tailRadius N
  have hr := C.tailRadius_mem N
  have hloc (z : Vec3) (hz : z∈modelPosSlab3 r₂) := C.assembled_local_exact hG₀' hG₁' hz
  have hjet k := C.assembled_all_jets hN hG₀' hG₁' k
  have hUjet (k : ℕ) : ∃ B≥0, ∀ z∈modelPosSlab3 r₂,
      ‖iteratedFDeriv ℝ k C.assembledU z‖≤B*(z 0)^2 := by
    obtain ⟨B,hB,h⟩ := hjet k
    exact ⟨B,hB,fun z hz => (h z hz).1⟩
  have hWjet (k : ℕ) : ∃ B≥0, ∀ z∈modelPosSlab3 r₂,
      ‖iteratedFDeriv ℝ k C.assembledW z‖≤B*(z 0)^2 := by
    obtain ⟨B,hB,h⟩ := hjet k
    exact ⟨B,hB,fun z hz => (h z hz).2⟩
  have hu := smooth_flat_zero_extension hr.1 C.assembledU
    (fun z hz => (hloc z hz).1.contDiffWithinAt) (fun z hz => (C.assembled_zero hz).1) hUjet
  have hw := smooth_flat_zero_extension hr.1 C.assembledW
    (fun z hz => (hloc z hz).2.1.contDiffWithinAt) (fun z hz => (C.assembled_zero hz).2) hWjet
  exact ⟨r₂,hr,C.assembledU,C.assembledW,hu,hw,C.assembled_periodic.1,C.assembled_periodic.2,
    fun _ _ hz => C.assembled_zero hz,fun z hz => (hloc z hz).2.2,
    fun _ hε => C.assembled_nontrivial hε.1⟩

end NativeModeChain
end BackwardRiccati

/-- Complete supercritical and critical local breakdown, together with
the established unconditional subcritical result on the frozen model. -/
theorem sharp_twist_ratio_degenerate_horizon_unique_continuation_dichotomy_proof :
    Claim.sharp_twist_ratio_degenerate_horizon_unique_continuation_dichotomy := by
  refine ⟨subcritical_model_unique_continuation3,?_,?_⟩
  · intro M hM
    obtain ⟨C⟩ := BackwardRiccati.supercritical_native_chain M hM
    exact C.exists_flat_real_counterexample
  · intro Ω₁ Ω₂ hΩ
    let M := BackwardRiccati.criticalModel3 Ω₁ Ω₂ hΩ
    obtain ⟨C⟩ := BackwardRiccati.critical_native_chain Ω₁ Ω₂ hΩ
    obtain ⟨r₂,hr,U,W,hU,hW,hUp,hWp,hzero,hP,hne⟩ := C.exists_flat_real_counterexample
    exact ⟨M,r₂,hr,U,W,rfl,rfl,BackwardRiccati.criticalModel3_twist Ω₁ Ω₂ hΩ,hU,hW,hUp,hWp,hzero,hP,hne⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
