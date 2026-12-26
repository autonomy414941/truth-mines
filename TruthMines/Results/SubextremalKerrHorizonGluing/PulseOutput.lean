module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseChannels

/-!
# Terminal measurements for compact pulses in the nonlinear hierarchy
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


structure SecondChannel (b : ℝ) (hb : |b| < 1) (c : Bool)
    (F : ℝ → DoubleNullJetData4) (l m n : Pt2 → ℝ) : Prop
    extends ShearPulse b hb c F (Waveform.second (unitKerrKappa b)) l m n where
  lower : ∀ z ∈ strip, z 0 = 0 → z 1 ≤ 7/8 → ∀ i, variation (fun x => H (F x) i) z = 0
  combine : ∃ G : ℝ → DoubleNullJetData4, Experiment G (unitKerrVacJet b hb c) ∧
    ∀ r : ℝ, ∃ L : ℝ → DoubleNullJetData4,
      ShearPulse b hb c L (Waveform.combined (unitKerrKappa b) r) l m n ∧
      ∀ i z, z ∈ strip → z 0 = 0 →
        variation (fun x => K (L x) i) z =
          variation (fun x => K (F x) i) z + r^2 * variation (fun x => K (G x) i) z

variable {b : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F G : ℝ → DoubleNullJetData4} {f : Waveform} {l m n : Pt2 → ℝ}

lemma SecondChannel.quiet (h : SecondChannel b hb c F l m n) (ho : Central o) :
    Quiet (unitKerrKappa b) o F := by
  obtain ⟨G,hG,hL⟩ := h.combine
  apply Pencil.quiet (G := G) (b := b) (hb := hb) (c := c) ho.toCenter
  filter_upwards [ho.around] with z hz h₀
  have hc := hz h₀
  obtain ⟨hk,hw⟩ := h.initial_data (unitKerrKappa b) hc
  refine ⟨h.off_resonance hc (Waveform.second_null _), hG.kerr b hb c hc.toCenter,
    hk,hw,Eventually.of_forall fun r => ?_⟩
  obtain ⟨L,he,hi⟩ := hL r
  exact ⟨L,he.off_resonance hc (Waveform.combined_null _ _),fun i t ht =>
    hi i _ (orbit_mem _ hc.near.self_of_nhds.1 ht) (by simp [boost_apply,h₀])⟩

def output (F : ℝ → DoubleNullJetData4) (p : Pt2) (M : DoubleNullJetData4 → Fin 3 → Vec4 → ℝ)
    (i : Fin 3) := variation (fun x => M (F x) i) (mkVec4 0 (5/4) p.1 p.2)

lemma right_cut (κ : ℝ) (p : Pt2) :
    boost κ (1/4) (slicePt4 p) = mkVec4 0 (5/4) p.1 p.2 := by
  rw [boost_apply]
  norm_num

lemma at_cut {p : Pt2} (hp : 0 < normSq2 p) (hi : normSq2 p < 4) :
    Central (slicePt4 p) :=
  ⟨⟨slicePt4_zero _,by norm_num,hi,hp⟩,by norm_num⟩

variable {p : Pt2}

theorem ShearPulse.output_k (h : ShearPulse b hb c F (Waveform.first (unitKerrKappa b)) l m n)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) (i : Fin 3) :
    output F p K i = kerrF2Sym2Pointwise b hb c l m n i p := by
  have ho := at_cut hp hi
  have he := ((h.first ho).first_terminal i).self_of_nhds ho.face
  rw [(h.initial_data _ ho).1 i,sub_zero,right_cut] at he
  exact he

theorem LapsePulse.output_k (h : LapsePulse b hb c F l)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) (i : Fin 3) :
    output F p K i = kerrF2OmegaPointwise b hb c l i p := by
  have ho := at_cut hp hi
  have he := ((h.first ho).first_terminal i).self_of_nhds ho.face
  rw [(h.initial_data _ ho).1 i,sub_zero,right_cut] at he
  exact he

theorem SecondChannel.output_k (h : SecondChannel b hb c F l m n)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) (i : Fin 3) : output F p K i = 0 := by
  have ho := at_cut hp hi
  have he := ((h.quiet ho).k i).self_of_nhds ho.face
  rw [right_cut] at he
  exact he.2

theorem SecondChannel.output_w (h : SecondChannel b hb c F l m n)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) :
    variation (fun x => (F x).w1) (mkVec4 0 (5/4) p.1 p.2) = 0 := by
  have ho := at_cut hp hi
  have he := (h.quiet ho).w.self_of_nhds ho.face
  rw [right_cut] at he
  exact he.2

theorem SecondChannel.output_h (h : SecondChannel b hb c F l m n)
    (hp : 0 < normSq2 p) (hi : normSq2 p < 4) (i : Fin 3) :
    output F p H i = kerrF5Pointwise b hb c l m n i p := by
  have ho := at_cut hp hi
  have he := second_pointwise (h.second ho) (h.quiet ho) i
  have hh := h.lower _ (orbit_mem (unitKerrKappa b) ho.near.self_of_nhds.1 left_mem_uIcc)
    (by simp [boost_apply]) (by norm_num [boost_apply]) i
  rw [hh,sub_zero,right_cut] at he
  exact he


end TruthMines.SubextremalKerrHorizonGluing.Pulse
