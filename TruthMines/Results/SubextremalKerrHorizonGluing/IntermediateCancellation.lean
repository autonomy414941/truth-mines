module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SecondResonance
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseBalance

/-!
# Cancellation of the intermediate response
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Absence of a measured forcing at zero incidence -/

section ZeroIncidence

variable {b μ : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F : ℝ → DoubleNullJetData4} {V : DoubleNullJetData4}

lemma dR_zero (J : DoubleNullJetData4) (i j : Fin 4) (z : Vec4) :
    dR J zeroJetData4 i j z = 0 := by
  have he : linJetMetric4 J zeroJetData4 = 0 := funext (linJetMetric4_zero J)
  rw [dR,he]
  simp [linRicci4,linRiemann4,linChristoffel4,linInv4,christoffelB4,pderiv4_const]

lemma linR_zero (J : DoubleNullJetData4) (z : Vec4) (i j : Fin 4) :
    linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J zeroJetData4) z i j = 0 :=
  dR_zero J i j z

lemma first_zero (μ b : ℝ) (hb : |b| < 1) (c : Bool) :
    linStage1Step μ b hb c zeroJetData4 = zeroJetData4 := by
  have he := linR_zero (unitKerrVacJet b hb c).toStage0
  simp only [zeroJetData4] at he
  simp [linStage1Step,zeroJetData4,he,pderiv4_const]

lemma second_zero (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) (i : Fin 3) :
    linStage2RHS b hb c zeroJetData4 z i = 0 := by
  have he : ∀ a b c : ℝ, ∀ i j, linStage2MatEntry a b c 0 0 0 i j = 0 := by
    intro a b c i j
    fin_cases i <;> fin_cases j <;> simp [linStage2MatEntry]
  have hr := linR_zero (unitKerrVacJet b hb c).toStage1
  simp only [zeroJetData4] at hr
  simp [linStage2RHS,zeroJetData4,linStage2Mat4,pderiv4_const,he,hr]

lemma Anchored.measure_zero (a : Anchored (unitKerrKappa b) μ o F (unitKerrVacJet b hb c)
    zeroJetData4) (hm : μ ≠ 0) (i : Fin 3) :
    moment (unitKerrKappa b) (unitKerrKappa b+μ) (pd 1 (fun x => K (F x) i)) o = 0 := by
  rw [(a.measure hm i).self_of_nhds a.center.face,first_zero,second_zero]

end ZeroIncidence

/-! ## A quadratic cancellation in the moment parameter -/

section DoubleMoment

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma moment_continuous (h : Regular κ z (n+1) F) :
    ContinuousAt (fun r => moment κ r F z) 0 := by
  let U := fun q : ℝ × ℝ => trace κ q.1 F z q.2
  have hs : ∀ t ∈ spanT, ContDiffAt ℝ 1 U (0,t) := by
    intro t ht
    have hm := (trace_smooth 0 h ht).of_le (m := 1) (by simp)
    have hh := hm.comp (f := fun q : ℝ × ℝ => (z,q.2)) ((0:ℝ),t)
      (contDiffAt_const.prodMk contDiffAt_snd)
    simp only [trace,neg_zero,zero_mul,Real.exp_zero,one_mul,Function.comp_def] at hh
    exact (show ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.exp (-q.1*q.2)) (0,t)
      by fun_prop).mul hh
  exact (Parametric.integral_derivative hs).1.continuousAt

lemma moment_add_mul (h : Regular κ z n F) (k : Regular κ z m G) {L : Family} {c : ℝ}
    (he : ∀ t ∈ spanT, variation L (boost κ t z) =
      variation F (boost κ t z) + c * variation G (boost κ t z)) (d : ℝ) :
    moment κ d L z = moment κ d F z + c * moment κ d G z := by
  rw [moment,moment,moment,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (trace_integrable _ h) ((trace_integrable _ k).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [trace,he t ht]
  ring

/-- Vary the control direction by r² while shifting the resonance by r.
This avoids differentiating any angular coefficient in the spectral parameter. -/
theorem double_cancel (h₀ : z 0 = 0) (hf : Regular κ z 3 F) (hg : Regular κ z 3 G)
    (hl : variation F (boost κ (-(1/4)) z) = 0)
    (ha : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ L : Family, Regular κ z 3 L ∧ moment κ r (pd 1 L) z = 0 ∧
      ∀ t ∈ spanT, variation L (boost κ t z) =
        variation F (boost κ t z) + r^2 * variation G (boost κ t z)) :
    variation F (boost κ (1/4) z) = 0 ∧ moment κ 0 F z = 0 := by
  have lp : (-(1/4):ℝ) ∈ spanT := left_mem_uIcc
  have rp : (1/4:ℝ) ∈ spanT := right_mem_uIcc
  have eq : ∀ᶠ r in 𝓝 (0:ℝ),
      0 - r * (moment κ r F z + r^2 * moment κ r G z) =
        Real.exp (-r * (1/4)) * (variation F (boost κ (1/4) z) +
          r^2 * variation G (boost κ (1/4) z)) -
        Real.exp (-r * (-(1/4))) * (r^2 * variation G (boost κ (-(1/4)) z)) := by
    filter_upwards [ha] with r hr
    obtain ⟨L,hL,hp,he⟩ := hr
    have hb := balance r (n := 2) hL h₀
    rwa [hp,moment_add_mul hf hg he,trace,trace,he _ lp,he _ rp,hl,zero_add] at hb
  have hT : variation F (boost κ (1/4) z) = 0 := by
    simpa using eq.self_of_nhds.symm
  refine ⟨hT,?_⟩
  let p := fun r : ℝ => moment κ r F z + r^2 * moment κ r G z +
    Real.exp (-r * (1/4)) * r * variation G (boost κ (1/4) z) -
    Real.exp (-r * (-(1/4))) * r * variation G (boost κ (-(1/4)) z)
  have hp : ContinuousAt p 0 := by
    have h₁ := moment_continuous (n := 2) hf
    have h₂ := moment_continuous (n := 2) hg
    unfold p
    fun_prop
  have hz : p =ᶠ[𝓝[≠] (0:ℝ)] fun _ => 0 := by
    filter_upwards [eq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hn
    apply mul_left_cancel₀ (show r ≠ 0 from hn)
    rw [hT] at hr
    unfold p
    linear_combination -hr
  have he : p 0 = 0 := tendsto_nhds_unique
    (hp.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hz.symm)
  simpa [p] using he

end DoubleMoment

/-! ## Quadratic cancellation excludes the intermediate boundary terms -/

/-- The second channel and a reference direction can be combined so that
the incident moment vanishes exactly at every frequency near resonance. -/
structure Pencil (b : ℝ) (hb : |b| < 1) (c : Bool) (o : Vec4)
    (F G : ℝ → DoubleNullJetData4) : Prop where
  main : Anchored (unitKerrKappa b) (-unitKerrKappa b) o F (unitKerrVacJet b hb c) zeroJetData4
  ref : Arc (unitKerrKappa b) o G (unitKerrVacJet b hb c)
  k₀ : ∀ i, variation (fun x => K (F x) i) (boost (unitKerrKappa b) (-(1/4)) o) = 0
  w₀ : variation (fun x => (F x).w1) (boost (unitKerrKappa b) (-(1/4)) o) = 0
  combine : ∀ᶠ r in 𝓝 (0:ℝ), ∃ L : ℝ → DoubleNullJetData4,
    Anchored (unitKerrKappa b) (r-unitKerrKappa b) o L (unitKerrVacJet b hb c) zeroJetData4 ∧
    ∀ i t, t ∈ spanT →
      variation (fun x => K (L x) i) (boost (unitKerrKappa b) t o) =
        variation (fun x => K (F x) i) (boost (unitKerrKappa b) t o) +
        r^2 * variation (fun x => K (G x) i) (boost (unitKerrKappa b) t o)

variable {b : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F G : ℝ → DoubleNullJetData4}

lemma Pencil.cancel (h : Pencil b hb c o F G) (i : Fin 3) :
    variation (fun x => K (F x) i) (boost (unitKerrKappa b) (1/4) o) = 0 ∧
    moment (unitKerrKappa b) 0 (fun x => K (F x) i) o = 0 := by
  apply double_cancel h.main.center.face (h.main.k i).reg (h.ref.k i).reg (h.k₀ i)
  filter_upwards [h.combine,gt_mem_nhds (unitKerrKappa_pos hb)] with r hr hr'
  obtain ⟨L,a,hs⟩ := hr
  refine ⟨fun x => K (L x) i,(a.k i).reg,?_,hs i⟩
  have hv := a.measure_zero (sub_ne_zero.mpr hr'.ne) i
  rwa [show unitKerrKappa b + (r-unitKerrKappa b) = r by ring] at hv

theorem Pencil.quiet (h : Center o)
    (a : ∀ᶠ z in 𝓝 o, z 0 = 0 → Pencil b hb c z F G) :
    Quiet (unitKerrKappa b) o F := by
  have h0 := a.self_of_nhds h.face
  have hm := neg_ne_zero.mpr (unitKerrKappa_pos hb).ne'
  have hk (i : Fin 3) :
      Pair (unitKerrKappa b) (-unitKerrKappa b) o 3 (unitKerrKappa b)
        (fun x => K (F x) i) (K (unitKerrVacJet b hb c) i) (fun _ => 0) := by
    have hi := h0.main.k i
    apply (hi.pair (-unitKerrKappa b)).extend h.face hi.proj (v := fun _ => 0)
    filter_upwards [a] with z hz h₀
    rw [add_neg_cancel]
    exact ((hz h₀).cancel i).2
  have h₁ := h0.main.first hm
  rw [first_zero] at h₁
  have h₂ : Profile (unitKerrKappa b) (-unitKerrKappa b) o 3
      (fun x => (F x).toStage2) (unitKerrVacJet b hb c).toStage2 zeroJetData4 :=
    ⟨h₁.lapse,h₁.g22,h₁.g23,h₁.g33,h₁.b12,h₁.b13,hk 0,hk 1,hk 2,Pair.zero,
      Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩
  constructor
  · intro i
    filter_upwards [a] with z hz h₀
    exact ⟨(hz h₀).k₀ i,((hz h₀).cancel i).1⟩
  · filter_upwards [a,h0.main.lapse_terminal h₂] with z hz hw h₀
    exact ⟨(hz h₀).w₀,by rw [hw h₀,(hz h₀).w₀,dR_zero,mul_zero,add_zero]⟩

end TruthMines.SubextremalKerrHorizonGluing.Pulse
