module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseRadius
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseExperiment

/-!
# Vacuum transport from a moving affine entrance cut

The late affine pulse is solved from arbitrary incoming transverse
data, with its lower characteristic geometry fixed by the optical
solution. At the central parameter zero, the incoming data at V=0
are the actual polynomial Kerr jet and uniqueness identifies the
reference on the whole interval.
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

def affineInitial (B : Correction.State X s→VacuumJetInitialData4)
    (x : Correction.State X s) : VacuumJetInitialData4 :=
  { B x with
    Ω₀ := affineLapse b hb s c x
    g22 := affineMetric b hb s c R x 0
    g23 := affineMetric b hb s c R x 1
    g33 := affineMetric b hb s c R x 2 }

structure AffineIncoming (B : Correction.State X s→VacuumJetInitialData4) : Prop where
  b12 : Order (affinePatch b c) (s+1) 1 (fun x => (B x).b12_init)
  b13 : Order (affinePatch b c) (s+1) 1 (fun x => (B x).b13_init)
  k22 : Order (affinePatch b c) (s+1) 2 (fun x => (B x).k22_init)
  k23 : Order (affinePatch b c) (s+1) 2 (fun x => (B x).k23_init)
  k33 : Order (affinePatch b c) (s+1) 2 (fun x => (B x).k33_init)
  w1 : Order (affinePatch b c) (s+1) 2 (fun x => (B x).w1_init)
  h22 : Order (affinePatch b c) (s+1) 4 (fun x => (B x).h22_init)
  h23 : Order (affinePatch b c) (s+1) 4 (fun x => (B x).h23_init)
  w2 : Order (affinePatch b c) (s+1) 4 (fun x => (B x).w2_init)

lemma AffineIncoming.initial {B : Correction.State X s→VacuumJetInitialData4}
    (h : AffineIncoming b s c B) :
    Initial (affinePatch b c) (s+1) (affineInitial b hb s c R B) :=
  ⟨affineMetric_seed b hb s c R,h.b12,h.b13,h.k22,h.k23,h.k33,h.w1,h.h22,h.h23,h.w2⟩

lemma affineInitial_ray (B : Correction.State X s→VacuumJetInitialData4) :
    ∀ᶠ x in 𝓝 0,Ray (affinePatch b c) (affineInitial b hb s c R B x) := by
  filter_upwards [affineMetric_ray (X:=X) b hb s c R,affineMetric_proj (X:=X) b hb s c R] with x h hp
  simpa only [Ray,solveVacuumStage0,affineInitial,affineLapse_proj,hp] using h

def affineFlow (B : Correction.State X s→VacuumJetInitialData4)
    (a : Correction.State X s→ℝ)
    (x : Correction.State X s) : DoubleNullJetData4 :=
  Collar.flow (affinePatch b c) (a x) (affineInitial b hb s c R B x)

theorem affineFlow_spec {B : Correction.State X s→VacuumJetInitialData4}
    (h : AffineIncoming b s c B) {a : Correction.State X s→ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : a 0∈Ioo (affinePatch b c).lo (affinePatch b c).hi)
    (r : ℕ) (hr : 3≤r) (hs : r+21≤s+1) :
    History (affinePatch b c) (s+1) (affineFlow b hb s c R B a) ∧
    ∀ᶠ x in 𝓝 0,Realizes (affinePatch b c) r (a x) (affineInitial b hb s c R B x)
      (affineFlow b hb s c R B a x) :=
  (h.initial b hb s c R).realize hr hs ha ha₀ (affineInitial_ray b hb s c R B)

lemma affineMetric_zero (i : Fin 3) {z : Vec4}
    (hz : z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi) :
    affineMetric b hb s c R (0:Correction.State X s) i z=referenceComponent b i (angle z) := by
  rw [affineMetric,affineRadius_zero b hb s c R hz,affineAngular_zero]
  norm_num

theorem affineFlow_base {B : Correction.State X s→VacuumJetInitialData4}
    (h : AffineIncoming b s c B) {a : Correction.State X s→ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : a 0=0) (hs : 24≤s+1)
    (hB : ∀ z∈(affinePatch b c).face,z 1=0→sameIncoming (B 0) (affineKerr6 b hb c) z) :
    JetDataEqOnStage6_4 (cylH4 (affinePatch b c).lo (affinePatch b c).hi)
      (affineFlow b hb s c R B a 0) (affineKerr6 b hb c) := by
  let P := affinePatch b c
  let F:=affineFlow b hb s c R B a 0
  let J:=affineKerr6 b hb c
  have h0 : (0:ℝ)∈Ioo P.lo P.hi := ⟨by norm_num [P,affinePatch,affinePulsePatch],Real.exp_pos _⟩
  have h1 : (1:ℝ)∈Ioo P.lo P.hi := by
    refine ⟨by norm_num [P,affinePatch,affinePulsePatch],?_⟩
    change 1<Real.exp (unitKerrKappa b*(3/2-1))
    exact Real.one_lt_exp_iff.mpr (by have hκ:=unitKerrKappa_pos hb; linarith)
  have hF := ((affineFlow_spec b hb s c R h ha (ha₀.symm ▸ h0) 3 le_rfl hs).2).self_of_nhds
  have hJ := affineKerr6_cd b hb c 3 P.lo P.hi
  have hpos (w : Vec4) (_ : w∈cylH4 P.lo P.hi) :=
    affineKerr_positive b hb c (affineKerrW2 b hb c) w
  have hseed (z : Vec4) (hz : z∈cylH4 P.lo P.hi) :
      F.Ω₀ z=J.Ω₀ z ∧ F.g22 z=J.g22 z ∧ F.g23 z=J.g23 z ∧ F.g33 z=J.g33 z := by
    have hz' : projH4 z∈cylH4 P.lo P.hi := projH4_mem_cylH4.mpr hz
    obtain ⟨h0,h1,h2,h3⟩ := hF.seed z
    have hc : (unitKerrVacJet b hb c).Ω₀ (affineCut z)=1 := by
      rw [unitKerrVacJet_Ω₀_eq]
      simp [kerrExpWeight,affineCut]
    obtain ⟨hl,hm,hn⟩ := unitKerrVacJet_g_eq b hb c (affineCut z)
    refine ⟨?_,?_,?_,?_⟩
    · simpa [F,J,affineInitial,affineKerr6,affineStationary,hc] using h0
    · change F.g22 z=(unitKerrVacJet b hb c).g22 (affineCut z)
      rw [hl]
      simpa [F,affineInitial,affineMetric_zero b hb s c R 0 hz',referenceComponent,angle,affineCut] using h1
    · change F.g23 z=(unitKerrVacJet b hb c).g23 (affineCut z)
      rw [hm]
      simpa [F,affineInitial,affineMetric_zero b hb s c R 1 hz',referenceComponent,angle,affineCut] using h2
    · change F.g33 z=(unitKerrVacJet b hb c).g33 (affineCut z)
      rw [hn]
      simpa [F,affineInitial,affineMetric_zero b hb s c R 2 hz',referenceComponent,angle,affineCut] using h3
  refine unique_doubleNullJet_toStage6_on_ray_open (W:=cylH4 P.lo P.hi) (v₀:=0)
    (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
    (fun _ hz _ ht=>rayToZ4_mem_cylH4 h0 ht hz) hF.cd hJ hF.lapse hF.xx hF.det
    (fun w hw=>(hpos w hw).1) (fun w hw=>(hpos w hw).2.1) (fun w hw=>(hpos w hw).2.2)
    hF.proj (affineStationary_proj _ _ _ _) hseed ?_ hF.ricci
    (fun w hw hw0=>(affineKerr6_vacuum b hb c h1 hw hw0).1)
    (fun w hw hw0=>⟨hF.normal w hw hw0 2 2,hF.normal w hw hw0 2 3,hF.normal w hw hw0 0 1⟩)
    (fun w hw hw0=>?_)
  · intro z hz hz0 hz1
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hF.start z ⟨hz,hz0⟩ (hz1.trans ha₀.symm)
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hB z ⟨hz,hz0⟩ hz1
    exact ⟨a1.trans b1,a2.trans b2,a3.trans b3,a4.trans b4,a5.trans b5,
      a6.trans b6,a7.trans b7,a8.trans b8,a9.trans b9⟩
  · have h := affineKerr6_vacuum b hb c h1 hw hw0
    exact ⟨h.2.1 2 2 (by decide) (by decide),h.2.1 2 3 (by decide) (by decide),h.2.2⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction
