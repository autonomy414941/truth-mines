/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiPhysicalJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati


namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

def lateTimeBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  if 3≤n then C.timeBand n else ∅

theorem lateTimeBand_open (C : NativeModeChain M) (n : ℕ) :
    IsOpen (C.lateTimeBand n) := by
  unfold lateTimeBand; split <;> simp [C.isOpen_timeBand]

theorem lateTimeBand_subset (C : NativeModeChain M) (n : ℕ) : C.lateTimeBand n⊆C.timeBand n := by
  unfold lateTimeBand; split <;> simp

def amplitudeWeight (C : NativeModeChain M) (n : ℕ) : ℝ :=
  Real.exp (-(C.κ*C.L/(2*C.ρ^2))*C.S n)

theorem amplitudeWeight_pos (C : NativeModeChain M) (n : ℕ) : 0<C.amplitudeWeight n := Real.exp_pos _

/-- Actual relative synchronization gives superexponential decay on the
whole moving support interval, including its negative-time overlap. -/
theorem aligned_late_amplitude (C : NativeModeChain M) (k : ℕ) {t : ℝ}
    (ht : t∈C.timeBand (k+3)) :
    ‖(C.aligned (k+3)).f t‖≤‖(C.aligned 0).f (C.t 0)‖*C.amplitudeWeight (k+3) := by
  have hT1 := C.time_succ (k+1)
  have hT2 := C.time_succ (k+2)
  have hS1 := C.scale_succ (k+1)
  have hS2 := C.scale_succ (k+2)
  have hs : C.S (k+3)=C.ρ^2*C.S (k+1) := by rw [hS2,hS1]; ring
  have hT : C.t (k+3)-C.L=C.t (k+2) := by linarith
  have hW : C.amplitudeWeight (k+3)=Real.exp (-(C.κ/2)*C.S (k+1)*C.L) := by
    unfold amplitudeWeight
    congr 1
    rw [hs]
    field_simp [show C.ρ≠0 by linarith [C.ρ_gt] ]
  have hnorm2 := C.aligned_center_superDecay (k+1)
  have hnorm1 := C.aligned_center_superDecay k
  have hpow : C.S (k+1)≤C.S (k+2) := by
    rw [hS1]
    exact le_mul_of_one_le_left (C.scale_pos _).le C.ρ_gt.le
  change C.t (k+3)-C.L-C.h<t ∧ t<C.t (k+3)+C.h at ht
  rw [hW]
  by_cases ht1 : C.t (k+2)≤t
  · have hd := C.aligned_decay (k+3) (x := C.t (k+2)) (y := t)
      (by linarith [hT2,C.h_pos]) ht.2.le ht1
    have hle : Real.exp (-(C.κ/2)*C.S (k+3)*(t-C.t (k+2)))≤1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [C.κ_pos]) (C.scale_pos _).le) (sub_nonneg.mpr ht1)
    have hh := hd.trans (mul_le_of_le_one_right (norm_nonneg _) hle)
    rw [← C.aligned_sync (k+2)] at hh
    refine hh.trans (hnorm2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)))
    have hprod : 0≤C.κ/2*C.L := mul_nonneg (div_nonneg C.κ_pos.le (by norm_num)) C.L_pos.le
    have hmul := mul_le_mul_of_nonneg_left hpow hprod
    nlinarith
  · have hlt := lt_of_not_ge ht1
    have hband : t∈Icc (C.t (k+2)-C.h) (C.t (k+2)) := ⟨by linarith [ht.1],hlt.le⟩
    have hdom := (C.aligned_dominance (k+2)).1 t hband
    have he1 : Real.exp (-(C.κ/2)*C.S (k+2)*(C.t (k+2)-t))≤1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [C.κ_pos]) (C.scale_pos _).le) (sub_nonneg.mpr hlt.le)
    have hdom' := hdom.trans (mul_le_of_le_one_right (norm_nonneg _) he1)
    have hd := C.aligned_decay (k+2) (x := C.t (k+1)) (y := t)
      (by linarith [hT1,C.h_pos]) (by linarith [hlt,C.h_pos]) (by linarith [hband.1,hT1,C.h_small,C.h_pos])
    have he2 : Real.exp (-(C.κ/2)*C.S (k+2)*(t-C.t (k+1)))≤1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [C.κ_pos]) (C.scale_pos _).le)
        (by linarith [hband.1,hT1,C.h_small,C.h_pos])
    have hh := hd.trans (mul_le_of_le_one_right (norm_nonneg _) he2)
    rw [← C.aligned_sync (k+1)] at hh
    exact hdom'.trans (hh.trans hnorm1)

theorem aligned_late_jets (C : NativeModeChain M) :
    JetBound C.lateTimeBand (fun n => (C.aligned n).f) C.amplitudeWeight := by
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (C.aligned n).f (C.lateTimeBand n) :=
    fun n => ((C.aligned n).smooth_f).mono (C.lateTimeBand_subset n)
  have hg := C.logDerivative_symbol.restrict C.lateTimeBand_subset
  apply JetBound.linear_ode C.lateTimeBand_open hs hg.1
    (fun n t _ => ((C.aligned n).df t).deriv) _ hg.2 (fun n => (C.amplitudeWeight_pos n).le)
  let B := 1+‖(C.aligned 0).f (C.t 0)‖
  refine ⟨B,1,by dsimp [B]; linarith [norm_nonneg ((C.aligned 0).f (C.t 0))],le_rfl,?_⟩
  intro n t ht j hj
  have hi : j=0 := by omega
  subst j
  simp only [norm_iteratedFDeriv_zero,one_pow,mul_one]
  have hn : 3≤n := by
    by_contra hn
    simp [lateTimeBand,hn] at ht
  have hnt : n-3+3=n := Nat.sub_add_cancel hn
  have ht' : t∈C.timeBand (n-3+3) := by rw [hnt]; exact C.lateTimeBand_subset n ht
  have hb := C.aligned_late_amplitude (n-3) ht'
  rw [hnt] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (C.amplitudeWeight_pos n).le)

theorem amplitude_late_jets (C : NativeModeChain M) :
    JetBound C.lateTimeBand (fun n t => ‖(C.aligned n).f t‖) C.amplitudeWeight := by
  let f := fun n t => (‖(C.aligned n).f t‖:ℂ)
  have hU := C.lateTimeBand_open
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (C.lateTimeBand n) := by
    intro n t ht
    have ht' := C.lateTimeBand_subset n ht
    have hf := (C.aligned n).smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht')
    have hn := ContDiffAt.norm ℂ hf ((C.aligned n).nonzero_f t)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t hn).contDiffWithinAt
  have hg := SmoothSymbol.clm hU (C.logDerivative_symbol.restrict C.lateTimeBand_subset) Complex.reCLM
  have hgc := SmoothSymbol.clm hU hg Complex.ofRealCLM
  have hD : ∀ n t, t∈C.lateTimeBand n → deriv (f n) t=f n t*((C.aligned n).g t).re := by
    intro n t ht
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((C.aligned n).amplitude_deriv t)
    change HasDerivAt (f n) _ t at h
    simpa [f,Complex.ofReal_mul] using h.deriv
  have hbase : JetBoundUpTo C.lateTimeBand f C.amplitudeWeight 0 := by
    obtain ⟨B,P,hB,hP,hbound⟩ := C.aligned_late_jets 0
    refine ⟨B,P,hB,hP,?_⟩
    intro n t ht j hj
    have hi : j=0 := by omega
    subst j
    simpa [f,norm_iteratedFDeriv_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      using hbound n t ht 0 le_rfl
  have h := JetBound.linear_ode hU hs hgc.1 hD hbase hgc.2 (fun n => (C.amplitudeWeight_pos n).le)
  simpa [f] using JetBound.clm h Complex.reCLM hU hs (fun n => (C.amplitudeWeight_pos n).le)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
