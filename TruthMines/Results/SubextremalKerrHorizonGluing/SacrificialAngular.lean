module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialWindows
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrAngularCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralRay

/-!
# Small positive, determinant-preserving sacrificial Kerr shapes
-/

@[expose] public section
noncomputable section

open Filter Set Topology Finset
open scoped ContDiff BigOperators

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

def sacPatch (c : Bool) : Patch := ⟨c,17,21⟩

def sacRaw {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ) (c : Bool) (ε : ℝ) (z : Vec4) :
    Fin 3→ℝ :=
  (fun i=>referenceComponent b i (angle z))+pack.shape c ε z-roundMetric (angle z)

def sacAngular {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ) (c : Bool) (ε : ℝ) (i : Fin 3) (z : Vec4) :=
  normalizeAngular (referenceDet b z) (sacRaw pack b c ε z 0) (sacRaw pack b c ε z 1)
    (sacRaw pack b c ε z 2) i

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

lemma sacRaw_base (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    (c : Bool) (z : Vec4) :
    sacRaw pack b c 0 z=(fun i=>referenceComponent b i (angle z)) := by
  have hh (i : Fin 2) : (pack.W i).shape c 0 z=roundMetric (angle z) := by
    rw [SphereWindow.shape,show (pack.W i).rho c 0 z=0 by
      simp [SphereWindow.rho,SphereWindow.amplitude,SphereWindow.quadrature,(h i).1,(h i).2],
      windowShape_zero]
  simp [sacRaw,WindowPack.shape,hh]

lemma sacRaw_rep (c : Bool) (i : Fin 3) :
    Rep (sacPatch c) s (fun ε z=>sacRaw pack b c ε z i) := by
  have h : Rep (sacPatch c) s (fun (_:ℝ) z=>referenceComponent b i (angle z)) := by
    simpa using ((CutRep.const (X:=ℝ) (b:=c) (s:=s) 1).coeff
      (referenceComponent_smooth b i)).slab (sacPatch c) rfl
  exact (h.add (pack.shape_rep (sacPatch c) i)).sub (roundMetric_rep (sacPatch c) i)

lemma sacRaw_proj (c : Bool) (ε : ℝ) (z : Vec4) :
    sacRaw pack b c ε (projH4 z)=sacRaw pack b c ε z := by
  rw [sacRaw,sacRaw,pack.shape_proj]
  simp [angle]

lemma sacAngular_proj (c : Bool) (ε : ℝ) (i : Fin 3) (z : Vec4) :
    sacAngular pack b c ε i (projH4 z)=sacAngular pack b c ε i z := by
  rw [sacAngular,sacAngular,sacRaw_proj]
  simp [referenceDet,angle]

lemma sacDet_rep (c : Bool) :
    Rep (sacPatch c) s (fun (_:ℝ) z=>referenceDet b z) := by
  have h (i : Fin 3) : Rep (sacPatch c) s (fun (_:ℝ) z=>referenceComponent b i (angle z)) := by
    simpa using ((CutRep.const (X:=ℝ) (b:=c) (s:=s) 1).coeff
      (referenceComponent_smooth b i)).slab (sacPatch c) rfl
  exact (((h 0).mul (h 2)).sub (h 1).squared).congr
    (Eventually.of_forall fun q=>unitKerrHor_det_eq b (angle q.2))

lemma sac_chart_margin {f : Pt2→ℝ} (hf : Continuous f) (hp : ∀ p,0<f p) :
    ∃ d>0,∀ p,normSq2 p<4→2*d≤f p := by
  let K := Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2
  have hn : K.Nonempty := ⟨(0,0),by norm_num [K]⟩
  obtain ⟨p,hpK,hmin⟩ := ((isCompact_Icc : IsCompact (Icc (-2:ℝ) 2)).prod
    (isCompact_Icc : IsCompact (Icc (-2:ℝ) 2))).exists_isMinOn hn hf.continuousOn
  refine ⟨f p/2,half_pos (hp p),?_⟩
  intro q hq
  have hqK : q∈K := mem_box2_of_normSq2_le_four hq.le
  linarith [show f p≤f q from hmin hqK]

lemma sacRaw_area_base (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    (c : Bool) (z : Vec4) :
    angularDet (sacRaw pack b c 0 z)=referenceDet b z := by
  rw [sacRaw_base pack b h]
  exact unitKerrHor_det_eq b (angle z)

lemma sacRaw_margin (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    (c : Bool) :
    ∃ d>0,∀ z∈(sacPatch c).face,2*d≤sacRaw pack b c 0 z 0 := by
  obtain ⟨d,hd,hp⟩ := sac_chart_margin (contDiff_unitKerrHorG b).1.continuous (unitKerrHorG22_pos b)
  exact ⟨d,hd,fun z hz=>by rw [sacRaw_base pack b h]; exact hp _ hz.1.2⟩

lemma sacDet_margin (c : Bool) :
    ∃ d>0,∀ z∈(sacPatch c).face,2*d≤referenceDet b z := by
  obtain ⟨h₁,h₂,h₃⟩ := contDiff_unitKerrHorG b
  have hc : Continuous (unitKerrHorDet b) := by
    rw [show unitKerrHorDet b=fun p=>unitKerrHorG22 b p*unitKerrHorG33 b p-(unitKerrHorG23 b p)^2
      from funext fun p=>(unitKerrHor_det_eq b p).symm]
    exact (h₁.continuous.mul h₃.continuous).sub (h₂.continuous.pow 2)
  obtain ⟨d,hd,h⟩ := sac_chart_margin hc (unitKerrHorDet_pos b)
  exact ⟨d,hd,fun z hz=>h (angle z) hz.1.2⟩

lemma sacRaw_lower (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    (c : Bool) :
    Lower (sacPatch c) (fun ε z=>angularDet (sacRaw pack b c ε z)) := by
  have hr : Rep (sacPatch c) s (fun ε z=>angularDet (sacRaw pack b c ε z)) :=
    ((sacRaw_rep pack b c 0).mul (sacRaw_rep pack b c 2)).sub (sacRaw_rep pack b c 1).squared
  obtain ⟨d,hd,hp⟩ := sacDet_margin b c
  exact hr.lower_of_base (by norm_num [sacPatch]) hd
    (fun z hz=>by rw [sacRaw_area_base pack b h c]; exact hp z hz)

lemma sacDet_lower (c : Bool) :
    Lower (sacPatch c) (fun (_:ℝ) z=>referenceDet b z) := by
  obtain ⟨d,hd,hp⟩ := sacDet_margin b c
  exact (sacDet_rep (s:=0) b c).lower_of_base (by norm_num [sacPatch]) hd hp

theorem sacAngular_seed {Ω : Collar.Field ℝ}
    (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) (c : Bool)
    (hΩ : Rep (sacPatch c) s Ω) (hΩp : Lower (sacPatch c) Ω) :
    Seed (sacPatch c) s Ω (fun ε=>sacAngular pack b c ε 0)
      (fun ε=>sacAngular pack b c ε 1) (fun ε=>sacAngular pack b c ε 2) := by
  obtain ⟨d,hd,hL⟩ := sacRaw_margin pack b h c
  exact normalizedAngular_seed (by norm_num [sacPatch]) hΩ hΩp
    (sacDet_rep b c) (sacRaw_rep pack b c 0) (sacRaw_rep pack b c 1)
    (sacRaw_rep pack b c 2) (sacDet_lower b c) (sacRaw_lower pack b h c) hd
    (fun z _=>(sacRaw_area_base pack b h c z).symm) hL

lemma sacAngular_base (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    (c : Bool) (i : Fin 3) (z : Vec4) :
    sacAngular pack b c 0 i z=referenceComponent b i (angle z) := by
  unfold sacAngular
  rw [sacRaw_base pack b h]
  have hd := unitKerrHor_det_eq b (angle z)
  change unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
    (unitKerrHorG23 b (angle z))^2=referenceDet b z at hd
  rw [← hd]
  change normalizeAngular (unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
      (unitKerrHorG23 b (angle z))^2) (unitKerrHorG22 b (angle z))
      (unitKerrHorG23 b (angle z)) (unitKerrHorG33 b (angle z)) i=_
  rw [normalizeAngular_self (hd.symm ▸ unitKerrHorDet_pos b (angle z))]
  fin_cases i <;> rfl

lemma sacAngular_quiet (c : Bool) (ε : ℝ) (i : Fin 3) {z : Vec4}
    (hz : ∀ j,1/16 < |z 1-(pack.W j).center|) :
    sacAngular pack b c ε i z=referenceComponent b i (angle z) := by
  have hraw : sacRaw pack b c ε z=fun i=>referenceComponent b i (angle z) := by
    simp [sacRaw,pack.shape_round c ε hz]
  unfold sacAngular
  rw [hraw]
  have hd := unitKerrHor_det_eq b (angle z)
  change unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
    (unitKerrHorG23 b (angle z))^2=referenceDet b z at hd
  rw [← hd]
  change normalizeAngular (unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
      (unitKerrHorG23 b (angle z))^2) (unitKerrHorG22 b (angle z))
      (unitKerrHorG23 b (angle z)) (unitKerrHorG33 b (angle z)) i=_
  rw [normalizeAngular_self (hd.symm ▸ unitKerrHorDet_pos b (angle z))]
  fin_cases i <;> rfl

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
