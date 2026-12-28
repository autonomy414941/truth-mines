module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseWaveform
public import TruthMines.Results.SubextremalKerrHorizonGluing.IntermediateCancellation

/-!
# Two compact pulses and their terminal measurements
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Normalized temporal profiles for the two correction channels -/

namespace Waveform

def shifted (f : Waveform) (κ : ℝ) := f.diff.add (f.scale κ)

lemma L_shifted (f : Waveform) (κ a : ℝ) : (f.shifted κ).L a = (a+κ) * f.L a := by
  rw [shifted,L_add,L_scale,L_diff,add_mul]

def first (κ : ℝ) := seed.scale (seed.L (-κ))⁻¹

def factor (κ : ℝ) : ℝ := (κ * (first κ).L (-2*κ))⁻¹

def second (κ : ℝ) := (((first κ).shifted κ).shifted κ).scale (factor κ)

def reference (κ : ℝ) := (first κ).scale (-factor κ)

def combined (κ r : ℝ) := (second κ).add ((reference κ).scale (r^2))

lemma first_pos (κ a : ℝ) : 0 < (first κ).L a := by
  rw [first,L_scale]
  exact mul_pos (inv_pos.mpr (seed_pos _)) (seed_pos _)

lemma first_mass (κ : ℝ) : (first κ).L (-κ) = 1 := by
  rw [first,L_scale,inv_mul_cancel₀ (seed_pos _).ne']

lemma second_mass {κ : ℝ} (hk : 0 < κ) : (second κ).L (-2*κ) = κ := by
  rw [second,L_scale,L_shifted,L_shifted,factor]
  have h₁ := (first_pos κ (-2*κ)).ne'
  have h₂ := mul_ne_zero hk.ne' h₁
  rw [show (-2*κ+κ) * ((-2*κ+κ) * (first κ).L (-2*κ)) =
    (κ * (first κ).L (-2*κ)) * κ by ring,← mul_assoc,inv_mul_cancel₀ h₂,one_mul]

lemma second_null (κ : ℝ) : (second κ).L (-κ) = 0 := by
  simp [second,L_scale,L_shifted]

lemma combined_null (κ r : ℝ) : (combined κ r).L (r-κ) = 0 := by
  simp only [combined,second,reference,L_add,L_scale,L_shifted]
  ring

lemma combined_apply (κ r t : ℝ) :
    combined κ r t = second κ t + r^2 * reference κ t := rfl

end Waveform

/-! ## Moment of a compact incident field on the interior of the pulse window -/

section IncidentField

structure Central (o : Vec4) : Prop extends Center o where
  close : |o 1 - 1| < 1/8

variable {o z : Vec4} {κ μ d : ℝ} {G : Family} {g : Vec4 → ℝ}
    {f : Waveform} {p : Pt2 → ℝ}

lemma Central.near_time (h : Central o) : ∀ᶠ z in 𝓝 o, |z 1 - 1| < 1/8 :=
  (((coordCLM4 1).continuous.sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds h.close))

lemma Central.around (h : Central o) : ∀ᶠ z in 𝓝 o, z 0 = 0 → Central z := by
  filter_upwards [h.near_time,h.near_face] with z hz hc h₀
  exact ⟨hc h₀,hz⟩

def Incident (d : ℝ) (f : Waveform) (p : Pt2 → ℝ) (G : Family) : Prop :=
  ∀ w ∈ strip, w 0 = 0 → variation G w =
    Real.exp (d*(w 1-1)) * f (w 1-1) * p (w 2,w 3)

lemma Incident.measure (h : Incident d f p G) (hz : Central z) (κ μ : ℝ) :
    moment κ (d+μ) G z =
      Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3) := by
  let s := z 1-1
  calc
    _ = Real.exp (d*s) * (∫ t in (-(1/4):ℝ)..1/4,
        Real.exp (-μ*t)*f (t+s)) * p (z 2,z 3) := by
      rw [moment,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [trace,h _ (orbit_mem κ hz.near.self_of_nhds.1 ht)
        (by simp [boost_apply,hz.face])]
      simp only [boost_apply,mkVec4_one,mkVec4_two,mkVec4_three,
        show z 1 + t - 1 = t+s by dsimp [s]; ring]
      have he : Real.exp (-(d+μ)*t) * Real.exp (d*(t+s)) =
          Real.exp (d*s) * Real.exp (-μ*t) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      simp only [← mul_assoc,he]
    _ = _ := by
      rw [f.L_translate μ s hz.close,← mul_assoc,← Real.exp_add,add_mul]

lemma Reading.incident (a : Reading κ o d G g) (ho : Central o) (h : Incident d f p G)
    (μ : ℝ) :
    Pair κ μ o 3 d G g (fun z => Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3)) := by
  have hs := (a.pair μ).extend ho.face a.proj (v :=
    fun z => Real.exp ((d+μ)*(z 1-1)) * f.L μ * p (z 2,z 3))
    (ho.around.mono fun _ hz hz' => h.measure (hz hz') κ μ)
  exact hs.response fun z => by simp

lemma Reading.unforced (a : Reading κ o d G g) (ho : Central o) (h : Incident d f p G)
    (hz : f.L μ = 0) :
    Pair κ μ o 3 d G g (fun _ => 0) := by
  simpa only [hz,mul_zero,zero_mul] using a.incident ho h μ

lemma Reading.silent (a : Reading κ o d G g) (ho : Central o)
    (hz : ∀ w ∈ strip, w 0 = 0 → variation G w = 0) (μ : ℝ) :
    Pair κ μ o 3 d G g (fun _ => 0) := by
  have he : Incident d Waveform.seed (fun _ => 0) G := by
    intro w hw h₀
    rw [hz w hw h₀,mul_zero]
  simpa only [mul_zero] using a.incident ho he μ

end IncidentField

/-! ## Compact incident shear and lapse channels -/

section PulseChannels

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

end PulseChannels

/-! ## Terminal measurements for compact pulses in the nonlinear hierarchy -/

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
