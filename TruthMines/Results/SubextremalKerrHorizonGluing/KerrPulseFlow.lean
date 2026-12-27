module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseVariation

/-!
# Vacuum transport of the controlled Kerr ray

The incoming transverse data are independent inputs at the first cut.
All outgoing coefficients are the constructed determinant-normalized
pulse and the actual backward Raychaudhuri solution.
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

/-- Only the freely specified transverse initial fields are inherited
from the incoming solution. No angular metric or lapse is inherited. -/
def pulseInitial (B : Correction.State X s→VacuumJetInitialData4)
    (x : Correction.State X s) : VacuumJetInitialData4 :=
  { B x with
    Ω₀ := pulseLapse b hb s c x
    g22 := pulseMetric b hb s c R x 0
    g23 := pulseMetric b hb s c R x 1
    g33 := pulseMetric b hb s c R x 2 }

structure Incoming (B : Correction.State X s→VacuumJetInitialData4) : Prop where
  b12 : Order (Collar.center c) (s+1) 1 (fun x => (B x).b12_init)
  b13 : Order (Collar.center c) (s+1) 1 (fun x => (B x).b13_init)
  k22 : Order (Collar.center c) (s+1) 2 (fun x => (B x).k22_init)
  k23 : Order (Collar.center c) (s+1) 2 (fun x => (B x).k23_init)
  k33 : Order (Collar.center c) (s+1) 2 (fun x => (B x).k33_init)
  w1 : Order (Collar.center c) (s+1) 2 (fun x => (B x).w1_init)
  h22 : Order (Collar.center c) (s+1) 4 (fun x => (B x).h22_init)
  h23 : Order (Collar.center c) (s+1) 4 (fun x => (B x).h23_init)
  w2 : Order (Collar.center c) (s+1) 4 (fun x => (B x).w2_init)

lemma Incoming.initial {B : Correction.State X s→VacuumJetInitialData4}
    (h : Incoming s c B) :
    Initial (Collar.center c) (s+1) (pulseInitial b hb s c R B) :=
  ⟨pulseMetric_seed b hb s c R,h.b12,h.b13,h.k22,h.k23,h.k33,h.w1,h.h22,h.h23,h.w2⟩

lemma pulseMetric_proj :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ i z,pulseMetric b hb s c R x i (projH4 z)=
      pulseMetric b hb s c R x i z := by
  filter_upwards [pulseRadius_solution (X:=X) b hb s c R] with x h i z
  rw [pulseMetric,pulseMetric,h.projected,pulseAngular_proj]

lemma pulseInitial_ray (B : Correction.State X s→VacuumJetInitialData4) :
    ∀ᶠ x in 𝓝 0,Ray (Collar.center c) (pulseInitial b hb s c R B x) := by
  filter_upwards [pulseMetric_ray (X:=X) b hb s c R,pulseMetric_proj (X:=X) b hb s c R] with x h hp
  simpa only [Ray,Collar.center,solveVacuumStage0,pulseInitial,pulseLapse_proj,hp] using h

def pulseFlow (B : Correction.State X s→VacuumJetInitialData4) (a : ℝ)
    (x : Correction.State X s) : DoubleNullJetData4 :=
  Collar.flow (Collar.center c) a (pulseInitial b hb s c R B x)

lemma pulseFlow_spec {B : Correction.State X s→VacuumJetInitialData4}
    (h : Incoming s c B) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2))
    (r : ℕ) (hr : 3≤r) (hs : r+21≤s+1) :
    History (Collar.center c) (s+1) (pulseFlow b hb s c R B a) ∧
    ∀ᶠ x in 𝓝 0,Realizes (Collar.center c) r a (pulseInitial b hb s c R B x)
      (pulseFlow b hb s c R B a x) :=
  (h.initial b hb s c R).realize hr hs contDiff_const ha (pulseInitial_ray b hb s c R B)

end TruthMines.SubextremalKerrHorizonGluing.Correction
