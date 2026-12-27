module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-!
# Experimental curves in the solved vacuum family

The central comparison uses genuine vacuum evolution on both sides.
In particular the background is not assumed to satisfy the
unrepresented third-jet constraints of the Taylor polynomial.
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

def sameIncoming (I : VacuumJetInitialData4) (J : DoubleNullJetData4) (z : Vec4) : Prop :=
  I.b12_init z=J.b12 z ∧ I.b13_init z=J.b13 z ∧
  I.k22_init z=J.k22 z ∧ I.k23_init z=J.k23 z ∧ I.k33_init z=J.k33 z ∧
  I.w1_init z=J.w1 z ∧ I.h22_init z=J.h22 z ∧ I.h23_init z=J.h23 z ∧ I.w2_init z=J.w2 z

lemma pulseMetric_zero (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    pulseMetric b hb s c R (0:Correction.State X s) i z=referenceComponent b i (angle z) := by
  rw [pulseMetric,pulseRadius_zero b hb s c R hz,pulseAngular_zero]
  norm_num

theorem pulseFlow_base {B : Correction.State X s→VacuumJetInitialData4}
    (h : Incoming s c B) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2))
    (hs : 24≤s+1)
    (hB : ∀ z∈(Collar.center c).face,z 1=a→sameIncoming (B 0) (unitKerrVacJet b hb c) z) :
    JetDataEqOnStage5_4 strip (pulseFlow b hb s c R B a 0) (unitKerrVacJet b hb c) := by
  let F := pulseFlow b hb s c R B a 0
  let J := referenceFlow b hb c
  let K₀ := unitKerrVacJet b hb c
  have hF := ((pulseFlow_spec b hb s c R h ha 3 le_rfl hs).2).self_of_nhds
  have hJ := referenceFlow_realizes b hb c
  have hK := referenceFlow_stage6 b hb c
  have hseed (z : Vec4) (hz : z∈strip) :
      F.Ω₀ z=J.Ω₀ z ∧ F.g22 z=J.g22 z ∧ F.g23 z=J.g23 z ∧ F.g33 z=J.g33 z := by
    have hz' : projH4 z∈strip := projH4_mem_cylH4.mpr hz
    obtain ⟨h0,h1,h2,h3⟩ := hF.seed z
    obtain ⟨e0,e1,e2,e3,_⟩ := hK z hz
    obtain ⟨g1,g2,g3⟩ := unitKerrVacJet_g_eq b hb c z
    rw [show J.Ω₀ z=kerrExpWeight b (1/2) z from e0.trans (unitKerrVacJet_Ω₀_eq b hb c z)]
    simp only [pulseInitial,pulseLapse_zero,kerrExpWeight_projH4] at h0
    simp only [pulseInitial,pulseMetric_zero b hb s c R _ hz',referenceComponent,
      angle,projH4_two,projH4_three] at h1 h2 h3
    exact ⟨h0,h1.trans (e1.trans g1).symm,h2.trans (e2.trans g2).symm,
      h3.trans (e3.trans g3).symm⟩
  have hinit (z : Vec4) (hz : z∈strip) (hz0 : z 0=0) (hz1 : z 1=a) :
      F.b12 z=J.b12 z ∧ F.b13 z=J.b13 z ∧
      F.k22 z=J.k22 z ∧ F.k23 z=J.k23 z ∧ F.k33 z=J.k33 z ∧
      F.w1 z=J.w1 z ∧ F.h22 z=J.h22 z ∧ F.h23 z=J.h23 z ∧ F.w2 z=J.w2 z := by
    have hz' : z∈(Collar.center c).face := ⟨hz,hz0⟩
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hF.start z hz' hz1
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hB z hz' hz1
    obtain ⟨_,_,_,_,e1,e2,e3,e4,e5,e6,_,_,e7,e8,_,e9⟩ := hK z hz
    exact ⟨a1.trans (b1.trans e1.symm),a2.trans (b2.trans e2.symm),
      a3.trans (b3.trans e3.symm),a4.trans (b4.trans e4.symm),a5.trans (b5.trans e5.symm),
      a6.trans (b6.trans e6.symm),a7.trans (b7.trans e7.symm),a8.trans (b8.trans e8.symm),
      a9.trans (b9.trans e9.symm)⟩
  have he := unique_doubleNullJet_toStage6_on_ray_open (W:=strip) (v₀:=a)
    (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
    (fun _ hz _ ht=>rayToZ4_mem_cylH4 ha ht hz)
    hF.cd hJ.cd hF.lapse hF.xx hF.det hJ.lapse hJ.xx hJ.det hF.proj hJ.proj
    hseed hinit hF.ricci hJ.ricci
    (fun z hz hz0=>⟨hF.normal z hz hz0 2 2,hF.normal z hz hz0 2 3,hF.normal z hz hz0 0 1⟩)
    (fun z hz hz0=>⟨hJ.normal z hz hz0 2 2,hJ.normal z hz hz0 2 3,hJ.normal z hz hz0 0 1⟩)
  intro z hz
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,_⟩ := he z hz
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,_⟩ := hK z hz
  exact ⟨a0.trans b0,a1.trans b1,a2.trans b2,a3.trans b3,a4.trans b4,a5.trans b5,
    a6.trans b6,a7.trans b7,a8.trans b8,a9.trans b9,a10.trans b10,a11.trans b11,
    a12.trans b12,a13.trans b13,a14.trans b14⟩

theorem pulseFlow_experiment {B : Correction.State X s→VacuumJetInitialData4}
    (h : Incoming s c B) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2)) (hs : 24≤s+1)
    (hB : ∀ z∈(Collar.center c).face,z 1=a→sameIncoming (B 0) (unitKerrVacJet b hb c) z)
    (w : Correction.State X s) :
    Experiment (Collar.ray (pulseFlow b hb s c R B a) w) (unitKerrVacJet b hb c) := by
  have hsp := pulseFlow_spec b hb s c R h ha 3 le_rfl hs
  exact hsp.1.experiment (by omega) (hsp.2.mono fun _ hh=>hh.toEinstein) (by omega)
    (pulseFlow_base b hb s c R h ha hs hB) w

end TruthMines.SubextremalKerrHorizonGluing.Correction
