module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrShiftSupport

/-!
# Compact incident data for the actual Teukolsky correction family

The optical and angular first variations vanish off the compact
waveforms. Their trace is zero on the stationary Kerr background.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))
variable {B : Correction.State X s→VacuumJetInitialData4} {a : ℝ}
variable (h : Incoming s c B) (ha : a∈Ioo (1/2:ℝ) (3/2)) (hs : 24≤s+1)

lemma angularDirection_off (w : Correction.State X s) (i : Fin 3) (z : Vec4)
    (hz : (1/16:ℝ) < |z 1-1|) :
    angularDirection b hb s c R w i z=0 := by
  simp [angularDirection,(Waveform.first _).off _ hz,(Waveform.second _).off _ hz,
    (Waveform.reference _).off _ hz]

include h ha hs

theorem pulseFlow_compactSeed
    (hB : ∀ z∈(Collar.center c).face,z 1=a→sameIncoming (B 0) (unitKerrVacJet b hb c) z)
    (w : Correction.State X s) :
    CompactSeedVariation (Collar.ray (pulseFlow b hb s c R B a) w) := by
  let F := Collar.ray (pulseFlow b hb s c R B a) w
  have hx {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g22) z=angularDirection b hb s c R w 0 z :=
    pulseFlow_metric_variation b hb s c R h ha hs w 0 hz
  have hy {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g23) z=angularDirection b hb s c R w 1 z :=
    pulseFlow_metric_variation b hb s c R h ha hs w 1 hz
  have hz' {z : Vec4} (hz : z∈strip) :
      variation (fun t=>(F t).g33) z=angularDirection b hb s c R w 2 z :=
    pulseFlow_metric_variation b hb s c R h ha hs w 2 hz
  constructor
  · intro z hz
    obtain ⟨_,e1,e2,e3,_⟩ := pulseFlow_base b hb s c R h ha hs hB z hz
    obtain ⟨f1,f2,f3⟩ := unitKerrVacJet_g_eq b hb c z
    have h₀ : F 0=pulseFlow b hb s c R B a 0 := by simp [F,Collar.ray]
    change (F 0).g33 z*variation (fun t=>(F t).g22) z+
      (F 0).g22 z*variation (fun t=>(F t).g33) z-
      2*(F 0).g23 z*variation (fun t=>(F t).g23) z=0
    rw [hx hz,hy hz,hz' hz,h₀,e1,e2,e3,f1,f2,f3]
    simpa [rawAngular_zero,referenceComponent,angle] using
      angularDirection_trace b hb s c R w hz
  · intro z hz hq
    change variation (fun t=>(F t).Ω₀) z=0 ∧ variation (fun t=>(F t).g22) z=0 ∧
      variation (fun t=>(F t).g23) z=0 ∧ variation (fun t=>(F t).g33) z=0
    rw [hx hz,hy hz,hz' hz,angularDirection_off b hb s c R w _ _ hq,
      angularDirection_off b hb s c R w _ _ hq,angularDirection_off b hb s c R w _ _ hq]
    have he := pulseFlow_lapse_variation b hb s c R h ha hs w hz
    change variation (fun t=>(F t).Ω₀) z=_ at he
    rw [he,(Waveform.first _).off _ hq]
    simp

end TruthMines.SubextremalKerrHorizonGluing.Correction
