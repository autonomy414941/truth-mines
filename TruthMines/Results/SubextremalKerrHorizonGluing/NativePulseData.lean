module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeQuietSupport
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalCorrection

/-! The exact central and affine construction supplies the three physical endpoint channels. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)
variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem native_shearPulse (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool)
    (hL : w.2.1.2=0) (f : Waveform) (A : Fin 3→Pt2→ℝ)
    (hA : ∀ i z,z∈strip→angularDirection b hb s c R w i z=f (z 1-1)*A i (angle z)) :
    ShearPulse b hb c (shots (E.nativeHistory D C) w c) f (A 0) (A 1) (A 2) := by
  let F:=shots (E.nativeHistory D C) w c
  refine ⟨E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c,
    E.native_supported D C hM ha₁ hr₁ hμ ha ha0 hs w hw c,?_,?_,?_,?_⟩
  · intro z hz _
    rw [E.native_lapse_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c hz]
    simp [lapseAngular,hL]
  all_goals
    intro z hz _
    first
    | exact (E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 0 hz).trans (by simpa [angle] using hA 0 z hz)
    | exact (E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 hz).trans (by simpa [angle] using hA 1 z hz)
    | exact (E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 hz).trans (by simpa [angle] using hA 2 z hz)

omit hM ha₁ hr₁ hμ ha ha0 hs in
def referenceDir (j : Potentials (s+8)→L[ℝ] X) (u : Potentials (s+8)) : State X s :=
  (j u,0)

omit hM ha₁ hr₁ hμ ha ha0 hs in
lemma along_direction (j : Potentials (s+8)→L[ℝ] X)
    (hA : ∀ v q,a (j v,q)=0) {w : State X s} (h : ∃ u,w.1=j u) :
    ∀ t : ℝ,a (t•w)=0 := by
  obtain ⟨u,hu⟩:=h
  intro t
  have he : t•w=(j (t•u),t•w.2) := by
    apply Prod.ext
    · change t•w.1=j (t•u)
      rw [hu,map_smul]
    · rfl
  rw [he,hA]

omit hM ha₁ hr₁ hμ ha ha0 in
lemma angularPlane_direction (c : Bool) (w : State X s) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    angularDirection b hb s c R w i z =
      Waveform.first (unitKerrKappa b) (z 1-1)*eval (by omega) c (angle z) (planeCLM (s+6) c i (shear b hb s w.2.1.1))+
      Waveform.second (unitKerrKappa b) (z 1-1)*eval (by omega) c (angle z) (planeCLM (s+6) c i (shear b hb s w.2.2))+
      Waveform.reference (unitKerrKappa b) (z 1-1)*eval (by omega) c (angle z) (planeCLM (s+6) c i (shear b hb s (R w.1))) := by
  have hp : normSq2 (angle z)<4:=by simpa [angle,normSq2] using hz.2
  unfold angularDirection firstAngular lastAngular referenceAngular
  rw [eval_planeCLM _ c i _ hp,eval_planeCLM _ c i _ hp,eval_planeCLM _ c i _ hp]

theorem native_pulseData (j : Potentials (s+8)→L[ℝ] X) (hR : ∀ u,R (j u)=u)
    (hA : ∀ v q,a (j v,q)=0) :
    PulseData b hb s (E.nativeHistory D C) := by
  have hPlane (c : Bool) (u : Potentials (s+8)) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
      eval (by omega) c (angle z) (planeCLM (s+6) c i (shear b hb s u))=
        plane (by omega) (shear b hb s u) c i (angle z) :=
    eval_planeCLM _ c i _ (by simpa [angle,normSq2] using hz.2)
  have hdir (w : State X s) (h : ∃ u,w.1=j u):=along_direction (a:=a) j hA h
  have hsdir (u : Potentials (s+8)) : ∀ t : ℝ,a (t•viaS X s u)=0 :=
    hdir _ ⟨0,by simp [viaS]⟩
  have hgdir (u : SphereEvenH (s+6)) : ∀ t : ℝ,a (t•viaG X s u)=0 :=
    hdir _ ⟨0,by simp [viaG]⟩
  have hpdir (u : Potentials (s+8)) : ∀ t : ℝ,a (t•viaP X s u)=0 :=
    hdir _ ⟨0,by simp [viaP]⟩
  constructor
  · intro u c
    apply E.native_shearPulse D C hM ha₁ hr₁ hμ ha ha0 hs (viaS X s u) (hsdir u) c rfl
    intro i z hz
    rw [angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ i hz]
    simp [viaS,hPlane c u i hz]
  · intro u c
    let w:=viaG X s u
    let F:=shots (E.nativeHistory D C) w c
    refine ⟨E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c,
      E.native_supported D C hM ha₁ hr₁ hμ ha ha0 hs w (hgdir u) c,?_,?_,?_,?_⟩
    · intro z hz _
      rw [E.native_lapse_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c hz]
      simp [lapseAngular,w,viaG,angle]
      <;> ring
    · intro z hz _
      change variation (fun t=>metricOf (shots (E.nativeHistory D C) w c t) 0) z=0
      rw [E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 0 hz,
        angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ _ hz]
      simp [w,viaG]
    · intro z hz _
      change variation (fun t=>metricOf (shots (E.nativeHistory D C) w c t) 1) z=0
      rw [E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 hz,
        angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ _ hz]
      simp [w,viaG]
    · intro z hz _
      change variation (fun t=>metricOf (shots (E.nativeHistory D C) w c t) 2) z=0
      rw [E.native_metric_variation D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 hz,
        angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ _ hz]
      simp [w,viaG]
  · intro u c
    let w:=viaP X s u
    let F:=shots (E.nativeHistory D C) w c
    have hP : ShearPulse b hb c F (Waveform.second (unitKerrKappa b))
        (plane (by omega) (shear b hb s u) c 0) (plane (by omega) (shear b hb s u) c 1)
        (plane (by omega) (shear b hb s u) c 2) := by
      apply E.native_shearPulse D C hM ha₁ hr₁ hμ ha ha0 hs w (hpdir u) c rfl
      intro i z hz
      rw [angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ i hz]
      simp [w,viaP,hPlane c u i hz]
    refine ⟨hP,fun z hz _ hq=> (E.native_start_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w (hpdir u) c hz hq).2.2,?_⟩
    let v:=referenceDir j u
    refine ⟨shots (E.nativeHistory D C) v c,E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs v c,fun r=>?_⟩
    let q:=w+r^2•v
    have hq : ∀ t : ℝ,a (t•q)=0:=hdir q ⟨r^2•u,by simp [q,w,v,viaP,referenceDir,map_smul]⟩
    have hL : q.2.1.2=0 := by simp [q,w,v,viaP,referenceDir]
    refine ⟨shots (E.nativeHistory D C) q c,?_,fun i z hz _=>E.native_K_linear D C hM ha₁ hr₁ hμ ha ha0 hs w v (r^2) c i hz⟩
    apply E.native_shearPulse D C hM ha₁ hr₁ hμ ha ha0 hs q hq c hL
    intro i z hz
    rw [angularPlane_direction (b:=b) (hb:=hb) (R:=R) hs c _ i hz]
    simp [q,w,v,viaP,referenceDir,map_smul,smul_eq_mul,hR,Waveform.combined_apply,hPlane c u i hz]
    <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
