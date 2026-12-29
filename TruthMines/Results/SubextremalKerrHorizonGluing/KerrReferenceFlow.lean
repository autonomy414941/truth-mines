module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseVariation

/-!
# Actual vacuum reference at the stationary Kerr horizon

The cubic Kerr collar represents exact two-jets. Instead of treating
its higher Taylor coefficients as a vacuum solution of every normal
constraint, solve the vacuum hierarchy from its genuine initial cut.
The existing two-jet matching theorem identifies the relevant fields
of this reference solution on the whole pulse strip.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable (b : ℝ) (hb : |b|<1) (c : Bool)

def referenceInitial : VacuumJetInitialData4 :=
  let J := unitKerrVacJet b hb c
  { Ω₀ := J.Ω₀, g22 := J.g22, g23 := J.g23, g33 := J.g33
    b12_init := J.b12,b13_init := J.b13,k22_init := J.k22,k23_init := J.k23,k33_init := J.k33
    w1_init := J.w1,h22_init := J.h22,h23_init := J.h23,w2_init := J.w2 }

def referenceFlow : DoubleNullJetData4 :=
  Collar.flow (Collar.center c) 1 (referenceInitial b hb c)

lemma strip_subset : strip⊆cylH4 0 2 := by
  intro z hz
  exact ⟨⟨lt_trans (by norm_num) hz.1.1,lt_trans hz.1.2 (by norm_num)⟩,hz.2⟩

private lemma referencePositive :
    ∀ z∈cylH4 0 2, 0<(unitKerrVacJet b hb c).Ω₀ z ∧ 0<(unitKerrVacJet b hb c).g22 z ∧
      0<(unitKerrVacJet b hb c).g22 z*(unitKerrVacJet b hb c).g33 z-
      ((unitKerrVacJet b hb c).g23 z)^2 := by
  intro z _
  obtain ⟨hl,hm,hn⟩ := unitKerrVacJet_g_eq b hb c z
  rw [unitKerrVacJet_Ω₀_eq,hl,hm,hn,unitKerrHor_det_eq]
  exact ⟨Real.exp_pos _,unitKerrHorG22_pos b _,unitKerrHorDet_pos b _⟩

private lemma referenceStage0 :
    solveVacuumStage0 (referenceInitial b hb c)=(unitKerrVacJet b hb c).toStage0 := by
  have hΩ : ∀ z,(unitKerrVacJet b hb c).Ω₀ (projH4 z)=(unitKerrVacJet b hb c).Ω₀ z := by
    intro z; rw [unitKerrVacJet_Ω₀_eq,unitKerrVacJet_Ω₀_eq,kerrExpWeight_projH4]
  have hg : ∀ z,(unitKerrVacJet b hb c).g22 (projH4 z)=(unitKerrVacJet b hb c).g22 z ∧
      (unitKerrVacJet b hb c).g23 (projH4 z)=(unitKerrVacJet b hb c).g23 z ∧
      (unitKerrVacJet b hb c).g33 (projH4 z)=(unitKerrVacJet b hb c).g33 z := by
    intro z
    have h := unitKerrVacJet_g_eq b hb c (projH4 z)
    obtain ⟨hl,hm,hn⟩ := unitKerrVacJet_g_eq b hb c z
    simpa only [projH4_two,projH4_three,← hl,← hm,← hn] using h
  unfold solveVacuumStage0 referenceInitial stage0JetData4 DoubleNullJetData4.toStage0
  congr
  · exact funext hΩ
  · exact funext fun z=>(hg z).1
  · exact funext fun z=>(hg z).2.1
  · exact funext fun z=>(hg z).2.2

theorem referenceFlow_realizes :
    Realizes (Collar.center c) 3 1 (referenceInitial b hb c) (referenceFlow b hb c) := by
  let J := unitKerrVacJet b hb c
  have hc := (unitKerrVacJet_forall_nat_cd b hb c 16).of_le (r₁:=20) le_rfl
  have hreg : VacuumJetInitialContDiffOn4 (3+17) (1/2) (3/2)
      (restrictInitial (referenceInitial b hb c)) := by
    exact ⟨cd_projH4 (hc.hΩ₀.mono strip_subset),cd_projH4 (hc.hg22.mono strip_subset),
      cd_projH4 (hc.hg23.mono strip_subset),cd_projH4 (hc.hg33.mono strip_subset),
      cd_projH4 (hc.hb12.mono strip_subset),cd_projH4 (hc.hb13.mono strip_subset),
      cd_projH4 (hc.hk22.mono strip_subset),cd_projH4 (hc.hk23.mono strip_subset),
      cd_projH4 (hc.hk33.mono strip_subset),cd_projH4 (hc.hw1.mono strip_subset),
      cd_projH4 (hc.hh22.mono strip_subset),cd_projH4 (hc.hh23.mono strip_subset),
      cd_projH4 (hc.hw2.mono strip_subset)⟩
  have hpos : Positive (Collar.center c) (restrictInitial (referenceInitial b hb c)) := by
    exact ⟨fun z hz=>(referencePositive b hb c _ (strip_subset (projH4_mem_cylH4.mpr hz))).1,
      fun z hz=>(referencePositive b hb c _ (strip_subset (projH4_mem_cylH4.mpr hz))).2.1,
      fun z hz=>(referencePositive b hb c _ (strip_subset (projH4_mem_cylH4.mpr hz))).2.2⟩
  have hy : Ray (Collar.center c) (referenceInitial b hb c) := by
    intro z hz hz0
    rw [referenceStage0 b hb c]
    have hc2 := (unitKerrVacJet_forall_nat_cd b hb c 0).of_le (r₁:=2) (by omega)
    rw [ricci4_toStage0_one_one_eq hc2
      (fun w hw=>(referencePositive b hb c w hw).1)
      (fun w hw=>(referencePositive b hb c w hw).2.1)
      (fun w hw=>(referencePositive b hb c w hw).2.2) (strip_subset hz) hz0]
    have hw := (contDiffOn_unitKerrStatW1Init b hb c).of_le
      (show (((3+11:ℕ):ℕ∞):WithTop ℕ∞)≤smoothOrder from by simp [smoothOrder])
    have he := doubleNullCubicCollarJet4_ricci_zero_on_H (unitKerrSliceData b hb c)
      hw (w2_init:=fun _=>0) contDiffOn_const (strip_subset hz) hz0 1 1
    exact he
  exact realize_flow (P:=Collar.center c) (r:=3) (by norm_num)
    (by norm_num [Collar.center]) _ hreg hpos hy

theorem referenceFlow_stage6 :
    JetDataEqOnStage6_4 strip (referenceFlow b hb c) (unitKerrVacJet b hb c) := by
  have h := referenceFlow_realizes b hb c
  let J := unitKerrVacJet b hb c
  have hw := (contDiffOn_unitKerrStatW1Init b hb c).of_le
    (show (((3+11:ℕ):ℕ∞):WithTop ℕ∞)≤smoothOrder from by simp [smoothOrder])
  have he : doubleNullCubicCollarJet4 (unitKerrSliceData b hb c) hw (fun _=>0)=J := by
    unfold J unitKerrVacJet doubleNullCubicCollarJet4 collarW2 collarQ3
    rfl
  have hseed (z:Vec4) (hz:z∈strip) :
      (referenceFlow b hb c).Ω₀ z=J.Ω₀ z ∧
      (referenceFlow b hb c).g22 z=J.g22 z ∧
      (referenceFlow b hb c).g23 z=J.g23 z ∧
      (referenceFlow b hb c).g33 z=J.g33 z := by
    have p := (contDiffOn_doubleNullCubicCollar4 (unitKerrSliceData b hb c)
      hw (w2_init:=fun _=>0) contDiffOn_const).2.2 z (strip_subset hz)
    rw [he] at p
    exact ⟨(h.seed z).1.trans p.1,(h.seed z).2.1.trans p.2.1,
      (h.seed z).2.2.1.trans p.2.2.1,(h.seed z).2.2.2.trans p.2.2.2.1⟩
  have hm := doubleNullCubicCollar_twoJet_match (k:=3) (by norm_num)
    (v_lo':=1/2) (v_hi':=3/2) (δ:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (unitKerrSliceData b hb c) hw
    (w2_init:=fun _=>0) contDiffOn_const h.cd h.lapse h.xx h.det h.proj h.ricci
    (fun z hz hz0=>⟨h.normal z hz hz0 2 2,h.normal z hz hz0 2 3,h.normal z hz hz0 0 1⟩)
    (by rw [he]; simpa only [show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)+1/2=3/2 by norm_num] using hseed)
    (by
      rw [he]
      intro z hz hz0 hz1
      have hz' : z∈(Collar.center c).face := ⟨by
        simpa only [Collar.center,show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)+1/2=3/2 by norm_num] using hz,hz0⟩
      exact cut_trace_of_equal (h.start z hz' hz1))
  rw [he] at hm
  simpa only [show (1:ℝ)-1/2=1/2 by norm_num,show (1:ℝ)+1/2=3/2 by norm_num] using hm.2.1

/-- Agreement of the nine freely prescribed transverse fields on the cut. -/
def sameIncoming (I : VacuumJetInitialData4) (J : DoubleNullJetData4) (z : Vec4) : Prop :=
  I.b12_init z=J.b12 z ∧ I.b13_init z=J.b13 z ∧
  I.k22_init z=J.k22 z ∧ I.k23_init z=J.k23 z ∧ I.k33_init z=J.k33 z ∧
  I.w1_init z=J.w1 z ∧ I.h22_init z=J.h22 z ∧ I.h23_init z=J.h23 z ∧ I.w2_init z=J.w2 z

end TruthMines.SubextremalKerrHorizonGluing.Correction
