module
public import TruthMines.Results.MyersPerryRigidity.TimeInvariance
public import TruthMines.Results.MyersPerryRigidity.Continuation

/-! The gauge alone does not imply stationarity. For stationary solutions
of the geometric ODEs, all wave and transport fields and their coordinate
derivatives inherit the symmetry. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian

namespace TimeInvariant

variable {U : Set Vec5} {m A : Sym2Field5} {Z L : VecField5}

theorem component {α : Type*} {f : Vec5 → α} (hf : TimeInvariant U f)
    (φ : α → ℝ) : TimeInvariant U (fun x => φ (f x)) :=
  fun x hx t => congrArg φ (hf x hx t)

theorem deformation (hm : TimeInvariant U m) (hz : TimeInvariant U Z) (ho : IsOpen U) :
    TimeInvariant U (lieDerivMetric5 Z m) := by
  intro x hx t
  have hp (i j k : I) := (hm.component (fun a => a j k)).pd ho i x hx t
  have hq (i j : I) := (hz.component (fun a => a j)).pd ho i x hx t
  funext i j
  simp only [lieDerivMetric5,hp,hq,hm x hx t,hz x hx t]

theorem cov_sym (hm : TimeInvariant U m) (ha : TimeInvariant U A) (ho : IsOpen U) :
    TimeInvariant U (covDerivSym2_5 m A) := by
  intro x hx t
  have hp (i j k : I) := (ha.component (fun a => a j k)).pd ho i x hx t
  funext i j k
  simp only [covDerivSym2_5,hp,hm.gamma ho x hx t,ha x hx t]

theorem cov_one {B : Vec5 → I → I → ℝ} (hm : TimeInvariant U m) (hb : TimeInvariant U B)
    (ho : IsOpen U) : TimeInvariant U (covDeriv11_5 m B) := by
  intro x hx t
  have hp (i j k : I) := (hb.component (fun a => a j k)).pd ho i x hx t
  funext i j k
  simp only [covDeriv11_5,hp,hm.gamma ho x hx t,hb x hx t]

theorem cov_two {P : Vec5 → I → I → I → ℝ} (hm : TimeInvariant U m) (hp : TimeInvariant U P)
    (ho : IsOpen U) : TimeInvariant U (covDeriv12_5 m P) := by
  intro x hx t
  have hq (i j k l : I) := (hp.component (fun a => a j k l)).pd ho i x hx t
  funext i j k l
  simp only [covDeriv12_5,hq,hm.gamma ho x hx t,hp x hx t]

theorem curvature (hm : TimeInvariant U m) (ho : IsOpen U) : TimeInvariant U (riemann5 m) := by
  intro x hx t
  have hg := hm.gamma ho
  have hp (i j k l : I) := (hg.component (fun a => a j k l)).pd ho i x hx t
  funext i j k l
  simp only [riemann5,Coordinate.riemann,hp,hg x hx t]

theorem deformB (hm : TimeInvariant U m) (hz : TimeInvariant U Z) (ha : TimeInvariant U A)
    (ho : IsOpen U) : TimeInvariant U (ikDeformB5 m Z A) := by
  intro x hx t
  funext i j
  simp only [ikDeformB5,hm x hx t,hm.deformation hz ho x hx t,ha x hx t]

theorem curvatureField (hm : TimeInvariant U m) (hz : TimeInvariant U Z)
    (ha : TimeInvariant U A) (ho : IsOpen U) (j : WaveSlot) :
    TimeInvariant U (waveField m Z A j) := by
  intro x hx t
  have hr := hm.curvature ho
  have hp (i j k l b : I) := (hr.component (fun a => a j k l b)).pd ho i x hx t
  have hq (i j : I) := (hz.component (fun a => a j)).pd ho i x hx t
  simp only [waveField,ikModifiedCurvature5,lieDerivRiemann5,hp,hq,hz x hx t,
    hm.deformB hz ha ho x hx t,hr x hx t]

theorem transportFields (hm : TimeInvariant U m) (hz : TimeInvariant U Z)
    (hl : TimeInvariant U L) (ha : TimeInvariant U A) (ho : IsOpen U) (j : TransportSlot) :
    TimeInvariant U (transportField m Z L A j) := by
  have hb := hm.deformB hz ha ho
  have hc := hm.cov_one hb ho
  have hd : TimeInvariant U (ikDeformBdot5 m Z L A) := by
    intro x hx t
    funext i k
    simp only [ikDeformBdot5,hl x hx t,hc x hx t]
  have hp : TimeInvariant U (ikCurlP5 m Z A) := by
    intro x hx t
    funext i k l
    simp only [ikCurlP5,hm x hx t,hm.cov_sym (hm.deformation hz ho) ho x hx t,
      hm.cov_sym ha ho x hx t]
  rcases j with ⟨_|a,⟨i,k⟩|⟨i,k⟩|⟨i,k,l⟩⟩
  · exact hb.component fun b => b i k
  · exact hd.component fun b => b i k
  · exact hp.component fun b => b i k l
  · exact hc.component fun b => b a i k
  · exact (hm.cov_one hd ho).component fun b => b a i k
  · exact (hm.cov_two hp ho).component fun b => b a i k l

end TimeInvariant

/-- The ODE construction must supply the three invariances. They are
deliberately separate from the gauge hypotheses used by the PDE identities. -/
theorem Gauge.stationaryFields {g : MetricField} {V : Set E} {U : Set Vec5}
    {Z L : VecField5} {A : Sym2Field5} (h : StationaryVacuum g V) (hi : U ⊆ coords ⁻¹' V)
    (d : Gauge (g ∘ coords) U Z L A)
    (hz : stationaryOn Z U) (hl : stationaryOn L U) (ha : TimeInvariant U A) :
    (∀ i, TimeInvariant U (waveField (g ∘ coords) Z A i)) ∧
    (∀ i j, TimeInvariant U (pderiv5 j (waveField (g ∘ coords) Z A i))) ∧
    (∀ i, TimeInvariant U (transportField (g ∘ coords) Z L A i)) := by
  have hm := TimeInvariant.metric h hi
  have hw := hm.curvatureField hz ha d.openSet
  exact ⟨hw,fun i => (hw i).pd d.openSet,hm.transportFields hz hl ha d.openSet⟩

end TruthMines.Results.MyersPerryRigidity
