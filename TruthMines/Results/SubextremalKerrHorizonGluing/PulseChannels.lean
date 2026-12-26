module

public import TruthMines.Results.SubextremalKerrHorizonGluing.IncidentField

/-!
# Compact incident shear and lapse channels
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- The torsion is fixed outside the pulse, and the freely propagated
transverse data agree with the background at the left. -/
structure Supported (F : ℝ → DoubleNullJetData4) : Prop where
  shift : ∀ z ∈ strip, z 0 = 0 → 1/8 ≤ |z 1-1| →
    variation (fun x => stage1P2 (F x)) z = 0 ∧ variation (fun x => stage1P3 (F x)) z = 0
  start : ∀ z ∈ strip, z 0 = 0 → z 1 ≤ 7/8 →
    (∀ i, variation (fun x => K (F x) i) z = 0) ∧ variation (fun x => (F x).w1) z = 0

structure ShearPulse (b : ℝ) (hb : |b| < 1) (c : Bool)
    (F : ℝ → DoubleNullJetData4) (f : Waveform) (l m n : Pt2 → ℝ) : Prop
    extends Experiment F (unitKerrVacJet b hb c), Supported F where
  noLapse : ∀ w ∈ strip, w 0 = 0 → variation (fun x => (F x).Ω₀) w = 0
  xx : Incident 0 f l (fun x => (F x).g22)
  xy : Incident 0 f m (fun x => (F x).g23)
  yy : Incident 0 f n (fun x => (F x).g33)

structure LapsePulse (b : ℝ) (hb : |b| < 1) (c : Bool)
    (F : ℝ → DoubleNullJetData4) (l : Pt2 → ℝ) : Prop
    extends Experiment F (unitKerrVacJet b hb c), Supported F where
  signal : Incident (unitKerrKappa b/2) (Waveform.first (unitKerrKappa b)) (fun p => 1/2 * l p)
    (fun x => (F x).Ω₀)
  xx : ∀ w ∈ strip, w 0 = 0 → variation (fun x => (F x).g22) w = 0
  xy : ∀ w ∈ strip, w 0 = 0 → variation (fun x => (F x).g23) w = 0
  yy : ∀ w ∈ strip, w 0 = 0 → variation (fun x => (F x).g33) w = 0

variable {b : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F G : ℝ → DoubleNullJetData4} {f : Waveform} {l m n : Pt2 → ℝ}

lemma Supported.closed (h : Supported F) (κ : ℝ) (ho : Central o) :
    Closed κ o (fun x => stage1P2 (F x)) ∧ Closed κ o (fun x => stage1P3 (F x)) := by
  have hs (z : Vec4) (hz : Central z) (t : ℝ) (ht : |t| = 1/4) :=
    h.shift (boost κ t z) (orbit_mem κ hz.near.self_of_nhds.1
      (by rw [spanT,uIcc_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4)]; exact abs_le.mp ht.le))
      (by simp [boost_apply,hz.face]) (by
        simp only [boost_apply,mkVec4_one]
        have h' := abs_lt.mp hz.close
        rcases le_total 0 t with hp | hn
        · rw [abs_of_nonneg hp] at ht
          exact le_trans (by linarith) (le_abs_self _)
        · rw [abs_of_nonpos hn] at ht
          exact le_trans (by linarith) (neg_le_abs _))
  constructor
  · filter_upwards [ho.around] with z hz h₀
    exact ⟨(hs z (hz h₀) _ (by norm_num : |-(1/4:ℝ)| = 1/4)).1,
      (hs z (hz h₀) _ (by norm_num : |(1/4:ℝ)| = 1/4)).1⟩
  · filter_upwards [ho.around] with z hz h₀
    exact ⟨(hs z (hz h₀) _ (by norm_num : |-(1/4:ℝ)| = 1/4)).2,
      (hs z (hz h₀) _ (by norm_num : |(1/4:ℝ)| = 1/4)).2⟩

lemma Supported.initial_data (h : Supported F) (κ : ℝ) (ho : Central o) :
    (∀ i, variation (fun x => K (F x) i) (boost κ (-(1/4)) o) = 0) ∧
      variation (fun x => (F x).w1) (boost κ (-(1/4)) o) = 0 :=
  h.start _ (orbit_mem κ ho.near.self_of_nhds.1 left_mem_uIcc)
    (by simp [boost_apply,ho.face]) (by
      simp only [boost_apply,mkVec4_one]
      linarith [(abs_lt.mp ho.close).2])

lemma ShearPulse.off_resonance (h : ShearPulse b hb c F f l m n) (ho : Central o)
    {μ : ℝ} (hf : f.L μ = 0) :
    Anchored (unitKerrKappa b) μ o F (unitKerrVacJet b hb c) zeroJetData4 := by
  have a := h.kerr b hb c ho.toCenter
  obtain ⟨hl,hr⟩ := h.closed (unitKerrKappa b) ho
  exact ⟨⟨a,a.lapse.silent ho h.noLapse μ,a.g22.unforced ho h.xx hf,
    a.g23.unforced ho h.xy hf,a.g33.unforced ho h.yy hf⟩,rfl,hl,hr⟩

lemma ShearPulse.first (h : ShearPulse b hb c F (Waveform.first (unitKerrKappa b)) l m n)
    (ho : Central o) :
    Anchored (unitKerrKappa b) (-unitKerrKappa b) o F (unitKerrVacJet b hb c)
      (qShearSym2InitJet b l m n) := by
  have a := h.kerr b hb c ho.toCenter
  obtain ⟨hl,hr⟩ := h.closed (unitKerrKappa b) ho
  refine ⟨⟨a,a.lapse.silent ho h.noLapse _,?_,?_,?_⟩,rfl,hl,hr⟩
  · simpa only [qShearSym2InitJet,kerrExpWeight,neg_one_mul,zero_add,Waveform.first_mass,mul_one]
      using a.g22.incident ho h.xx (-unitKerrKappa b)
  · simpa only [qShearSym2InitJet,kerrExpWeight,neg_one_mul,zero_add,Waveform.first_mass,mul_one]
      using a.g23.incident ho h.xy (-unitKerrKappa b)
  · simpa only [qShearSym2InitJet,kerrExpWeight,neg_one_mul,zero_add,Waveform.first_mass,mul_one]
      using a.g33.incident ho h.yy (-unitKerrKappa b)

lemma ShearPulse.second (h : ShearPulse b hb c F (Waveform.second (unitKerrKappa b)) l m n)
    (ho : Central o) :
    Anchored (unitKerrKappa b) (-2*unitKerrKappa b) o F (unitKerrVacJet b hb c)
      (pSubInitJet b l m n) := by
  have a := h.kerr b hb c ho.toCenter
  obtain ⟨hl,hr⟩ := h.closed (unitKerrKappa b) ho
  refine ⟨⟨a,a.lapse.silent ho h.noLapse _,?_,?_,?_⟩,rfl,hl,hr⟩
  · apply (a.g22.incident ho h.xx (-2*unitKerrKappa b)).response
    intro z
    rw [Waveform.second_mass (unitKerrKappa_pos hb),zero_add,mul_comm _ (unitKerrKappa b)]
    rfl
  · apply (a.g23.incident ho h.xy (-2*unitKerrKappa b)).response
    intro z
    rw [Waveform.second_mass (unitKerrKappa_pos hb),zero_add,mul_comm _ (unitKerrKappa b)]
    rfl
  · apply (a.g33.incident ho h.yy (-2*unitKerrKappa b)).response
    intro z
    rw [Waveform.second_mass (unitKerrKappa_pos hb),zero_add,mul_comm _ (unitKerrKappa b)]
    rfl

lemma LapsePulse.first (h : LapsePulse b hb c F l) (ho : Central o) :
    Anchored (unitKerrKappa b) (-unitKerrKappa b) o F (unitKerrVacJet b hb c)
      (qShearOmegaInitJet b l) := by
  have a := h.kerr b hb c ho.toCenter
  obtain ⟨hl,hr⟩ := h.closed (unitKerrKappa b) ho
  refine ⟨⟨a,?_,a.g22.silent ho h.xx _,a.g23.silent ho h.xy _,a.g33.silent ho h.yy _⟩,rfl,hl,hr⟩
  apply (a.lapse.incident ho h.signal (-unitKerrKappa b)).response
  intro z
  rw [Waveform.first_mass]
  simp only [qShearOmegaInitJet,kerrExpWeight]
  rw [show unitKerrKappa b/2 + -unitKerrKappa b = -1/2*unitKerrKappa b by ring]
  ring


end TruthMines.SubextremalKerrHorizonGluing.Pulse
