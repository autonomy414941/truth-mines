module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralPotentialCovector

/-!
# The closed quiet cap, including its boundary

Continuity on the actual regular chart extends the zero force
from the open quiet cap to its boundary. The intrinsic scalar
amplitudes also vanish there, so their quadratic budgets and
the scalar-potential differential vanish.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

lemma normSq2_smul_real (t : ℝ) (p : Pt2) : normSq2 (t•p)=t^2*normSq2 p := by
  simp [normSq2,smul_eq_mul]
  ring

lemma closed_cap_zero {f : Pt2→ℝ} (hf : ContinuousOn f {p | normSq2 p≤1/4})
    (he : ∀ p,normSq2 p<1/4→f p=0) {p : Pt2} (hp : normSq2 p≤1/4) : f p=0 := by
  have hMaps : ∀ t∈Icc (0:ℝ) 1,normSq2 (t•p)≤1/4 := by
    intro t ht
    rw [normSq2_smul_real]
    have h := (sq_le_sq₀ ht.1 (by norm_num : (0:ℝ)≤1)).mpr ht.2
    calc
      _≤t^2*(1/4) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _≤1/4 := by nlinarith
  have hMaps' : ∀ t∈Ioo (0:ℝ) 1,normSq2 (t•p)<1/4 := by
    intro t ht
    rw [normSq2_smul_real]
    have h := (sq_lt_sq₀ ht.1.le (by norm_num : (0:ℝ)≤1)).mpr ht.2
    calc
      _≤t^2*(1/4) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _<1/4 := by nlinarith
  have hc : ContinuousOn (fun t : ℝ=>f (t•p)) (Icc 0 1) :=
    hf.comp (continuous_id.smul continuous_const).continuousOn hMaps
  have hz : EqOn (fun t : ℝ=>f (t•p)) (fun _=>0) (Ioo 0 1) := fun t ht=>he _ (hMaps' t ht)
  have he' : EqOn (fun t : ℝ=>f (t•p)) (fun _=>0) (Icc 0 1) :=
    hz.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0:ℝ)≠1)])
  simpa using he' (show (1:ℝ)∈Icc 0 1 by norm_num)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace SphereWindow

variable (W : SphereWindow X s)

lemma amplitude_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.amplitude (!W.source) x p=0 :=
  closed_cap_zero (W.amplitude_C2 _ x).continuous.continuousOn (W.quietA x) hp

lemma quadrature_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.quadrature (!W.source) x p=0 :=
  closed_cap_zero (W.quadrature_C2 _ x).continuous.continuousOn (W.quietB x) hp

theorem budget_quiet_closed (x : X) {p : Pt2} (hp : normSq2 p≤1/4) :
    W.costAt (!W.source) x p=0 ∧ W.potentialAt (!W.source) x p=0 ∧
      dScalar (W.potentialAt (!W.source) x) p=0 := by
  let c := !W.source
  have hA := W.amplitude_quiet_closed x hp
  have hB := W.quadrature_quiet_closed x hp
  constructor
  · rw [costAt,hA,hB,Waveform.cost_mix,Waveform.bill]
    ring
  constructor
  · simp [potentialAt,hA,hB]
  · have he : W.potentialAt c x=(fun q=>scalarFlux W.f W.center (W.amplitude c x) q+
        scalarFlux W.g W.center (W.quadrature c x) q) := rfl
    have ha : DifferentiableAt ℝ (scalarFlux W.f W.center (W.amplitude c x)) p := by
      have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp W.center*Waveform.flux W.f W.f/2) p := differentiableAt_const _
      have hd : DifferentiableAt ℝ (fun q=>W.amplitude c x q^2) p := ((W.amplitude_C2 c x).differentiable (by norm_num) p).pow 2
      unfold scalarFlux
      convert hc.fun_mul hd using 1
      funext q; ring
    have hb : DifferentiableAt ℝ (scalarFlux W.g W.center (W.quadrature c x)) p := by
      have hc : DifferentiableAt ℝ (fun _ : Pt2=>Real.exp W.center*Waveform.flux W.g W.g/2) p := differentiableAt_const _
      have hd : DifferentiableAt ℝ (fun q=>W.quadrature c x q^2) p := ((W.quadrature_C2 c x).differentiable (by norm_num) p).pow 2
      unfold scalarFlux
      convert hc.fun_mul hd using 1
      funext q; ring
    change dScalar (W.potentialAt c x) p=0
    rw [he,dScalar_add ha hb]
    ext <;> simp [dScalar,scalarFlux_x (W.amplitude_C2 c x),scalarFlux_y (W.amplitude_C2 c x),
      scalarFlux_x (W.quadrature_C2 c x),scalarFlux_y (W.quadrature_C2 c x),c,hA,hB]

end SphereWindow

namespace WindowPack

variable (pack : WindowPack X s n)

theorem quiet_force_closed {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (x : X) (j : Fin n)
    (hB : (pack.centralBase a C (!(pack.W j).source) x).Chart (cylH4 lo hi))
    (hlog : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).logD 1 w=
      pack.expense (!(pack.W j).source) x w)
    (htr : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).tr 1 w=1)
    {p : Pt2} (hp : normSq2 p≤1/4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi)
    {t : ℝ} (ht : t∈uIcc (-(1/4):ℝ) (1/4)) :
    pack.instantForce a C (!(pack.W j).source) x 2 (windowPoint (pack.W j).center t p)=0 ∧
      pack.instantForce a C (!(pack.W j).source) x 3 (windowPoint (pack.W j).center t p)=0 := by
  let c := !(pack.W j).source
  let o := (pack.W j).center
  have hcont : Continuous (fun q : Pt2=>windowPoint o t q) := by
    have he : (fun q : Pt2=>windowPoint o t q)=(fun q=>mkVec4 0 (o+t) 0 0+
        q.1•basisVec4 2+q.2•basisVec4 3) := by
      funext q; ext i; fin_cases i <;> simp [windowPoint,basisVec4_apply]
    rw [he]
    exact (continuous_const.add (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
  have ht' : |(windowPoint o t p) 1-(pack.W j).center|≤1/4 := by
    rw [uIcc_of_le (by norm_num : -(1/4:ℝ)≤1/4)] at ht
    simpa [windowPoint,o] using abs_le.mpr ht
  have hD : Continuous density := Real.continuous_exp.comp (coordCLM4 1).continuous
  have hc (i : Fin 4) : ContinuousOn (fun q=>pack.instantForce a C c x i (windowPoint o t q))
      {q | normSq2 q≤1/4} :=
    (hB.force_continuous htr (fun z _=>pack.metricField_pos c x z) i hD.continuousOn).comp
      hcont.continuousOn (fun q hq=>windowPoint_mem (by
        change normSq2 q≤1/4 at hq
        linarith : normSq2 q<4) hl hr ht)
  have hq (q : Pt2) (hq' : normSq2 q<1/4) :=
    pack.quiet_other_force x j hB hlog (windowPoint_mem (by linarith : normSq2 q<4) hl hr ht)
      (by simpa [windowPoint,o] using ht') (by simpa [windowPoint,angle] using hq')
  exact ⟨closed_cap_zero (hc 2) (fun q h=> (hq q h).1) hp,
    closed_cap_zero (hc 3) (fun q h=>(hq q h).2) hp⟩

theorem nonGradient_quiet_closed {a : X→ℝ} {C : Bool→Data X} {lo hi : ℝ} (x : X) (j : Fin n)
    (hB : (pack.centralBase a C (!(pack.W j).source) x).Chart (cylH4 lo hi))
    (hlog : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).logD 1 w=
      pack.expense (!(pack.W j).source) x w)
    (htr : ∀ w∈cylH4 lo hi,(pack.centralBase a C (!(pack.W j).source) x).tr 1 w=1)
    {p : Pt2} (hp : normSq2 p≤1/4)
    (hl : lo<(pack.W j).center-1/4) (hr : (pack.W j).center+1/4<hi) :
    pack.nonGradient a C (!(pack.W j).source) x j p=0 := by
  have he (t : ℝ) (ht : t∈uIcc (-(1/4):ℝ) (1/4)) := pack.quiet_force_closed x j hB hlog htr hp hl hr ht
  have hm : pack.momentPair a C (!(pack.W j).source) x j p=0 := by
    unfold momentPair windowMoment
    apply Prod.ext
    · change (∫ t in (-(1/4):ℝ)..1/4,pack.instantForce a C (!(pack.W j).source) x 2 (windowPoint (pack.W j).center t p))=0
      rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).1)]
      simp
    · change (∫ t in (-(1/4):ℝ)..1/4,pack.instantForce a C (!(pack.W j).source) x 3 (windowPoint (pack.W j).center t p))=0
      rw [intervalIntegral.integral_congr (fun t ht=>(he t ht).2)]
      simp
  rw [nonGradient,hm,((pack.W j).budget_quiet_closed x hp).2.2,sub_zero]

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
