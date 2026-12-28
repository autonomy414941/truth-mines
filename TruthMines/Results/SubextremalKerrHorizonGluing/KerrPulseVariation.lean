module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseRadius

/-!
# The nonlinear Kerr pulse and its differential
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))

/-! ## The Kerr pulse metric, its determinant and projection onto the null hypersurface -/

def pulseMetric (x : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  (pulseRadius b hb s c R x z 0)^2*pulseAngular b hb s c R x i z

lemma rawArea_lower :
    Lower (Collar.center c) (area
      (fun x : Correction.State X s=>rawAngular b hb s c R x 0)
      (fun x=>rawAngular b hb s c R x 1) (fun x=>rawAngular b hb s c R x 2)) := by
  have h₁ := rawAngular_rep (X:=X) b hb s c R 0
  have h₂ := rawAngular_rep (X:=X) b hb s c R 1
  have h₃ := rawAngular_rep (X:=X) b hb s c R 2
  obtain ⟨d,hd,hm⟩ := referenceDet_margin b c
  apply ((h₁.mul h₃).sub h₂.squared).lower_of_base (by norm_num [Collar.center]) hd
  intro z hz
  exact (hm z hz).trans_eq (rawArea_zero (X:=X) b hb s c R z).symm

lemma pulseAngular_det :
    ∀ᶠ x : Correction.State X s in 𝓝 0,
      ∀ z∈cylH4 (1/2) (3/2),
        pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-
          (pulseAngular b hb s c R x 1 z)^2=referenceDet b z := by
  filter_upwards [near_iff.mp (rawArea_lower (X:=X) b hb s c R).pos] with x hp
  intro z hz
  have hp' : 0<rawAngular b hb s c R x 0 z*rawAngular b hb s c R x 2 z-
      (rawAngular b hb s c R x 1 z)^2 := by
    simpa only [area,rawAngular_proj] using hp _ (Patch.project (P:=Collar.center c) hz)
  exact normalizeAngular_det (unitKerrHorDet_pos b (angle z)) hp'

lemma pulseMetric_proj :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ i z,pulseMetric b hb s c R x i (projH4 z)=
      pulseMetric b hb s c R x i z := by
  filter_upwards [pulseRadius_solution (X:=X) b hb s c R] with x h i z
  rw [pulseMetric,pulseMetric,h.projected,pulseAngular_proj]

/-!
## True nonlinear incident responses

The prescribed linear pulse directions are the first variations of the
actual vacuum seed. Determinant normalization and the backwards
Raychaudhuri solution create no unwanted linear trace in these
directions.
-/

lemma firstAngular_smul (t : ℝ) (w : Correction.State X s)
    (i : Fin 3) {p : Pt2} (hp : normSq2 p<4) :
    firstAngular b hb s c (t•w) i p=t*firstAngular b hb s c w i p := by
  unfold firstAngular
  rw [← eval_planeCLM _ c i _ hp,← eval_planeCLM _ c i _ hp]
  simp [map_smul,smul_eq_mul]

lemma lastAngular_smul (t : ℝ) (w : Correction.State X s)
    (i : Fin 3) {p : Pt2} (hp : normSq2 p<4) :
    lastAngular b hb s c (t•w) i p=t*lastAngular b hb s c w i p := by
  unfold lastAngular
  rw [← eval_planeCLM _ c i _ hp,← eval_planeCLM _ c i _ hp]
  simp [map_smul,smul_eq_mul]

lemma referenceAngular_smul (t : ℝ) (w : Correction.State X s)
    (i : Fin 3) {p : Pt2} (hp : normSq2 p<4) :
    referenceAngular b hb s c R (t•w) i p=t*referenceAngular b hb s c R w i p := by
  unfold referenceAngular
  rw [← eval_planeCLM _ c i _ hp,← eval_planeCLM _ c i _ hp]
  simp [map_smul,smul_eq_mul]

lemma lapseAngular_smul (t : ℝ) (w : Correction.State X s) (p : Pt2) :
    lapseAngular b hb s c (t•w) p=t*lapseAngular b hb s c w p := by
  simp [lapseAngular,map_smul,smul_eq_mul]

def angularDirection (w : Correction.State X s) (i : Fin 3) (z : Vec4) :=
  Waveform.first (unitKerrKappa b) (z 1-1)*firstAngular b hb s c w i (angle z)+
  Waveform.second (unitKerrKappa b) (z 1-1)*lastAngular b hb s c w i (angle z)+
  Waveform.reference (unitKerrKappa b) (z 1-1)*referenceAngular b hb s c R w i (angle z)

lemma rawAngular_deriv (w : Correction.State X s) (i : Fin 3) {z : Vec4}
    (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>rawAngular b hb s c R (t•w) i z) (angularDirection b hb s c R w i z) 0 := by
  have hp : normSq2 (angle z)<4 := by simpa only [normSq2,angle] using hz.2
  have h : HasDerivAt (fun t : ℝ=>referenceComponent b i (angle z)+t*angularDirection b hb s c R w i z)
      (angularDirection b hb s c R w i z) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (angularDirection b hb s c R w i z)).const_add
      (referenceComponent b i (angle z))
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t=>by
    simp only [rawAngular,firstAngular_smul b hb s c t w i hp,
      lastAngular_smul b hb s c t w i hp,referenceAngular_smul b hb s c R t w i hp,angularDirection]
    ring

private lemma trace_from_inverse (b : ℝ) (p : Pt2) (u v w : ℝ)
    (h : unitKerrHorInv22 b p*u+2*unitKerrHorInv23 b p*v+unitKerrHorInv33 b p*w=0) :
    unitKerrHorG33 b p*u+unitKerrHorG22 b p*w-2*unitKerrHorG23 b p*v=0 := by
  unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33 at h
  field_simp [(unitKerrHorDet_pos b p).ne'] at h
  linear_combination h

lemma angularDirection_trace (w : Correction.State X s) {z : Vec4} (hz : z∈strip) :
    rawAngular b hb s c R (0:Correction.State X s) 2 z*angularDirection b hb s c R w 0 z+
    rawAngular b hb s c R (0:Correction.State X s) 0 z*angularDirection b hb s c R w 2 z-
    2*rawAngular b hb s c R (0:Correction.State X s) 1 z*angularDirection b hb s c R w 1 z=0 := by
  let p := angle z
  have hp : normSq2 p<4 := by simpa only [p,normSq2,angle] using hz.2
  have ha := shearTrace_zero b hb s c hp w.2.1.1
  have hd := shearTrace_zero b hb s c hp w.2.2
  have hk := shearTrace_zero b hb s c hp (R w.1)
  have hA := trace_from_inverse b p (firstAngular b hb s c w 0 p)
    (firstAngular b hb s c w 1 p) (firstAngular b hb s c w 2 p) ha
  have hD := trace_from_inverse b p (lastAngular b hb s c w 0 p)
    (lastAngular b hb s c w 1 p) (lastAngular b hb s c w 2 p) hd
  have hR := trace_from_inverse b p (referenceAngular b hb s c R w 0 p)
    (referenceAngular b hb s c R w 1 p) (referenceAngular b hb s c R w 2 p) hk
  simp only [rawAngular_zero]
  change unitKerrHorG33 b p*angularDirection b hb s c R w 0 z+
    unitKerrHorG22 b p*angularDirection b hb s c R w 2 z-
    2*unitKerrHorG23 b p*angularDirection b hb s c R w 1 z=0
  unfold angularDirection p at *
  linear_combination (Waveform.first (unitKerrKappa b) (z 1-1))*hA+
    (Waveform.second (unitKerrKappa b) (z 1-1))*hD+
    (Waveform.reference (unitKerrKappa b) (z 1-1))*hR

lemma pulseAngular_deriv (w : Correction.State X s) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>pulseAngular b hb s c R (t•w) i z)
      (angularDirection b hb s c R w i z) 0 := by
  let l := fun t : ℝ=>rawAngular b hb s c R (t•w) 0 z
  let m := fun t : ℝ=>rawAngular b hb s c R (t•w) 1 z
  let n := fun t : ℝ=>rawAngular b hb s c R (t•w) 2 z
  have he : l 0*n 0-m 0^2=referenceDet b z := by
    simpa [l,m,n,area,zero_smul] using rawArea_zero (X:=X) b hb s c R z
  have ht : n 0*angularDirection b hb s c R w 0 z+l 0*angularDirection b hb s c R w 2 z-
      2*m 0*angularDirection b hb s c R w 1 z=0 := by
    simpa [l,m,n] using angularDirection_trace b hb s c R w hz
  have hr := normalizeAngular_deriv_of_tracefree
    (rawAngular_deriv b hb s c R w 0 hz) (rawAngular_deriv b hb s c R w 1 hz)
    (rawAngular_deriv b hb s c R w 2 hz) (show 0<l 0*n 0-m 0^2 by
      rw [he]; exact unitKerrHorDet_pos b (angle z)) ht i
  have he' : (fun t=>normalizeAngular (l 0*n 0-m 0^2) (l t) (m t) (n t) i) =
      (fun t=>pulseAngular b hb s c R (t•w) i z) := by
    funext t
    rw [he]
    rfl
  rw [he'] at hr
  fin_cases i <;> exact hr

lemma pulseLapse_deriv (w : Correction.State X s) (z : Vec4) :
    HasDerivAt (fun t : ℝ=>pulseLapse b hb s c (t•w) z)
      (Real.exp (unitKerrKappa b/2*(z 1-1))*
        ((1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z))) 0 := by
  let k := unitKerrKappa b/2*(z 1-1)
  let d := (1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z)
  have h : HasDerivAt (fun t=>Real.exp (k+t*d)) (Real.exp k*d) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const d).const_add k).exp
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t=>by
    simp only [pulseLapse,k,d,lapseAngular_smul]
    congr 1
    ring

/-- Along every genuine small Kerr control, the backward optical
radius and expansion have zero first variation at the stationary
background. This does not assert constancy of the nonlinear family. -/
theorem pulseRadius_variation_zero (hs : 1≤s) (w : Correction.State X s)
    {z : Vec4} (hz : z∈strip) (i : Fin 2) :
    variation (fun t q=>pulseRadius b hb s c R (t•w) q i) z=0 := by
  let Ω := pulseLapse b hb s c (X:=X)
  let L := fun x : Correction.State X s=>pulseAngular b hb s c R x 0
  let M := fun x : Correction.State X s=>pulseAngular b hb s c R x 1
  let N := fun x : Correction.State X s=>pulseAngular b hb s c R x 2
  let Y := pulseRadius b hb s c R (X:=X)
  have hc := pulseCoeff (X:=X) b hb s c R
  have hy := pulseRadius_solution (X:=X) b hb s c R
  have hy0 (q : Vec4) (hq : q∈strip) : Y 0 q 1=0 := by
    rw [show Y 0 q=pulseRadius b hb s c R (0:Correction.State X s) q from rfl,
      pulseRadius_zero b hb s c R hq]
    rfl
  have hΩp (q : Vec4) (hq : q∈strip) : 0<Ω 0 q := by
    have hp := (near_iff.mp hc.pos.pos).self_of_nhds _ (Patch.project (P:=Collar.center c) hq)
    simpa only [Ω,pulseLapse_proj] using hp
  have hdet (q : Vec4) (hq : q∈strip) : 0<L 0 q*N 0 q-M 0 q^2 := by
    have hd := (near_iff.mp hc.det.pos).self_of_nhds _ (Patch.project (P:=Collar.center c) hq)
    simpa only [area,L,M,N,pulseAngular_proj] using hd
  have hΩj := ((hc.lapse.lower (r:=2) (by omega)).smoothStrip
    (Eventually.of_forall fun x q _=>pulseLapse_proj b hb s c x q) w)
  have hLj := ((hc.xx.lower (r:=2) (by omega)).smoothStrip
    (Eventually.of_forall fun x q _=>pulseAngular_proj b hb s c R x 0 q) w)
  have hMj := ((hc.xy.lower (r:=2) (by omega)).smoothStrip
    (Eventually.of_forall fun x q _=>pulseAngular_proj b hb s c R x 1 q) w)
  have hNj := ((hc.yy.lower (r:=2) (by omega)).smoothStrip
    (Eventually.of_forall fun x q _=>pulseAngular_proj b hb s c R x 2 q) w)
  have hYj (j : Fin 2) :=
    (((pulseRadius_rep (X:=X) b hb s c R) j).lower (r:=2) (by omega)).smoothStrip
      (hy.mono fun _ h q _=>congrFun (h.projected q) j) w
  have hA : ContinuousOn (radiusMatrix (Ω 0) (L 0) (M 0) (N 0)) strip := by
    apply (radiusMatrix_reg (r:=0)
      (a:=1/2) (b:=3/2) ?_ ?_ ?_ ?_ hΩp hdet).continuousOn
    · simpa [Ω,pulseLapse_proj,Collar.center] using (hc.lapse.smooth (k:=1) (by omega)).self_of_nhds
    · simpa [L,pulseAngular_proj,Collar.center] using (hc.xx.smooth (k:=1) (by omega)).self_of_nhds
    · simpa [M,pulseAngular_proj,Collar.center] using (hc.xy.smooth (k:=1) (by omega)).self_of_nhds
    · simpa [N,pulseAngular_proj,Collar.center] using (hc.yy.smooth (k:=1) (by omega)).self_of_nhds
  have hsol := (Collar.along w).eventually hy
  have hz' : radiusVariation (fun t=>Y (t•w)) z=0 :=
    radiusVariation_zero (a:=1/2) (b:=3/2) (t:=5/4) (r:=s+2) (Ω:=fun t=>Ω (t•w)) (l:=fun t=>L (t•w))
      (m:=fun t=>M (t•w)) (n:=fun t=>N (t•w)) (Y:=fun t=>Y (t•w))
      (by norm_num : (5/4:ℝ)∈Ioo (1/2) (3/2)) hsol
      (fun q hq=>(hΩj q hq).of_le (by norm_num))
      (fun q hq=>(hLj q hq).of_le (by norm_num))
      (fun q hq=>(hMj q hq).of_le (by norm_num))
      (fun q hq=>(hNj q hq).of_le (by norm_num))
      (fun q hq j=>(hYj j q hq).of_le (by norm_num))
      (by simpa only [zero_smul] using hΩp) (by simpa only [zero_smul] using hdet)
      (fun q _=>by simpa only [zero_smul,L] using pulseAngular_base_deriv (X:=X) b hb s c R 0 q)
      (fun q _=>by simpa only [zero_smul,M] using pulseAngular_base_deriv (X:=X) b hb s c R 1 q)
      (fun q _=>by simpa only [zero_smul,N] using pulseAngular_base_deriv (X:=X) b hb s c R 2 q)
      (by simpa only [zero_smul] using hy0) (by simpa only [zero_smul] using hA) z hz
  exact congrFun hz' i

/-- The full intrinsic metric has the desired tracefree incident
derivative: the squared area radius contributes no first variation. -/
theorem pulseMetric_deriv (hs : 1≤s) (w : Correction.State X s)
    (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>pulseMetric b hb s c R (t•w) i z)
      (angularDirection b hb s c R w i z) 0 := by
  have hy := pulseRadius_solution (X:=X) b hb s c R
  have hj := (((pulseRadius_rep (X:=X) b hb s c R) 0).lower (r:=2) (by omega)).smoothStrip
    (hy.mono fun _ h q _=>congrFun (h.projected q) 0) w z hz
  have hY := variation_spec (hj.differentiableAt (by norm_num))
  rw [pulseRadius_variation_zero b hb s c R hs w hz 0] at hY
  have hY0 : pulseRadius b hb s c R ((0:ℝ)•w) z 0=1 := by
    rw [zero_smul,pulseRadius_zero b hb s c R hz]
    rfl
  have h := (hY.pow 2).fun_mul (pulseAngular_deriv b hb s c R w i hz)
  have hY0' : pulseRadius b hb s c R (0:Correction.State X s) z 0=1 := by
    simpa only [zero_smul] using hY0
  simpa [pulseMetric,hY0'] using h

lemma angularDirection_off (w : Correction.State X s) (i : Fin 3) (z : Vec4)
    (hz : (1/16:ℝ) < |z 1-1|) :
    angularDirection b hb s c R w i z=0 := by
  simp [angularDirection,(Waveform.first _).off _ hz,(Waveform.second _).off _ hz,
    (Waveform.reference _).off _ hz]

end TruthMines.SubextremalKerrHorizonGluing.Correction
