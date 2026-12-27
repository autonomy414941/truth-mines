module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineEndpointGauge
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMassHomothety

/-! Positive normal gauges form the exact coordinate-composition law; compatible vacuum data give the physical bridge. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness Collar Correction

lemma gaugeJet_comp {c d : ℝ} (hc : 0<c) (hd : 0<d)
    {f g : ℝ→ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hp : ∀ t,0<deriv f t) (hq : ∀ t,0<deriv g t) (J : DoubleNullJetData4) :
    gaugeJet c f (gaugeJet d g J)=gaugeJet (c*d) (g ∘ f) J := by
  have hder (v : ℝ) : deriv (g ∘ f) v=deriv g (f v)*deriv f v :=
    (((hg (f v)).hasDerivAt).comp v (hf v).hasDerivAt).deriv
  have hmap (z : Vec4) : generatorChange g (generatorChange f z)=generatorChange (g ∘ f) z := by
    ext i;fin_cases i<;>simp [generatorChange,Function.comp_def]
  have hS (z : Vec4) : Real.sqrt (deriv g (f (z 1))*deriv f (z 1))=
      Real.sqrt (deriv g (f (z 1)))*Real.sqrt (deriv f (z 1)) :=
    Real.sqrt_mul (hq _).le _
  apply doubleNullJetData4_ext_fields <;> funext z <;>
    simp only [gaugeJet,generatorJet,scaleUJetData4,generatorChange_one,hmap,hder,hS,Real.sqrt_mul hc.le] <;> ring

lemma lengthScale_gaugeJet (σ c : ℝ) (f : ℝ→ℝ) (J : DoubleNullJetData4) :
    lengthScaleJet σ (gaugeJet c f J)=gaugeJet c f (lengthScaleJet σ J) := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [gaugeJet,generatorJet,scaleUJetData4,lengthScaleJet] <;> ring

lemma scaleU_comp (c d : ℝ) (hc : 0<c) (J : DoubleNullJetData4) :
    scaleUJetData4 c (scaleUJetData4 d J)=scaleUJetData4 (c*d) J := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [scaleUJetData4,Real.sqrt_mul hc.le] <;> ring

lemma scaleU_lengthScale (c σ : ℝ) (J : DoubleNullJetData4) :
    scaleUJetData4 c (lengthScaleJet σ J)=lengthScaleJet σ (scaleUJetData4 c J) := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [lengthScaleJet,scaleUJetData4] <;> ring

lemma gaugeJet_id (c : ℝ) (J : DoubleNullJetData4) :
    gaugeJet c id J=scaleUJetData4 c J := by
  have h (v : ℝ) : deriv id v=1 := (hasDerivAt_id v).deriv
  have he (z : Vec4) : generatorChange id z=z := by ext i;fin_cases i<;>simp
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [gaugeJet,generatorJet,h,he]

theorem Correction.Compatible.bridge {l u v₁ v₃ : ℝ} {k : ℕ} {J : Bool→DoubleNullJetData4}
    (h : Compatible l u J) (hE : ∀ c,Einstein (⟨c,l,u⟩:Patch) k (J c))
    (hl : l<v₁) (hv : v₁<v₃) (hu : v₃<u) :
    TruthMines.Results.SubextremalKerrHorizonGluing.CharacteristicVacuumBridge4 k v₁ v₃
      (fun c=>jetDoubleNullMetric4 (J c)) (fun c=>jetDoubleNullDomain4 l u (J c)) := by
  apply characteristicVacuumBridge4_of_vacuum_jets hl hv hu
    (fun c=>(hE c).cd) (fun c=>(hE c).lapse) (fun c=>(hE c).xx) (fun c=>(hE c).det)
  · intro z hzN hn hzS
    have hzA := mem_annulusCylH4_of_stereoTransition4_mem hzN.1 hn hzS.1
    have hp : ∀ w∈annulusCylH4 l u (1/4),projH4 w∈annulusCylH4 l u (1/4) :=
      fun w hw=>⟨projH4_mem_cylH4.mpr hw.1,by simpa using hw.2⟩
    exact (pullback_stereoTransition4_jetDoubleNullMetric4_eq (J false) hn).trans
      (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hp h.stereo z hzA).symm
  · intro c z hz
    have hzC:=hz.1
    have he := (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4
      (fun _ hz=>projH4_mem_cylH4.mpr hz) (h.turn c) z hzC).symm
    have hz' : z∈jetDoubleNullDomain4 l u (halfTurnJetData4 (J c)) := by
      refine ⟨hzC,?_,?_⟩
      · change 0<jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 2
        rw [he];exact hz.2.1
      · change 0<jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 2*
          jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 3 3-(jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 3)^2
        rw [he];exact hz.2.2
    exact ⟨mem_jetDoubleNullDomain4_halfTurnJetData4.mp hz',
      (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq (J c) z).trans he⟩
  · exact fun c=>(hE c).ricci
  · exact fun c=>(hE c).cov

end TruthMines.SubextremalKerrHorizonGluing
