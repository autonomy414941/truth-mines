module
public import TruthMines.Results.MyersPerryRigidity.RadialTravel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform characteristics with transported data bounded by one at launch. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
open Congruence
namespace Crossing

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {L X : VecField5} {F : Vec5 × Y → Y} {R a : ℝ} {U : Set Vec5} {u : Vec5 → Y}

structure Coeff (F : Vec5 × Y → Y) (U : Set Vec5) : Prop where
  smooth : ContDiffOn ℝ ∞ F (U ×ˢ univ)
  stable : ∀ x ∈ U, ∀ t y, F (translate t x,y) = F (x,y)

structure Data (u : Vec5 → Y) (U : Set Vec5) : Prop where
  smooth : ContDiffOn ℝ ∞ u U
  stable : TimeInvariant U u

def solves (X : VecField5) (F : Vec5 × Y → Y) (u : Vec5 → Y) (U : Set Vec5) : Prop :=
  ∀ x ∈ U, fderiv ℝ u x (X x) = F (x,u x)

def system (X : VecField5) (F : Vec5 × Y → Y) (z : Vec5 × Y) := (X z.1,F z)

theorem Coeff.invariant (hF : Coeff F (zone R a)) (h : Outward X R a) :
    Flow.Invariant (system X F) (zone R a ×ˢ univ) := by
  refine ⟨⟨(open_zone _ _).prod isOpen_univ,
    (h.smooth.comp contDiffOn_fst (fun _ hx => hx.1)).prodMk hF.smooth⟩,
    fun s _ hp => ⟨Sweep.translated hp.1 s,mem_univ _⟩,?_⟩
  intro p hp t
  simp only [system,Flow.shiftPhase,h.stable _ hp.1,hF.stable _ hp.1]

theorem base_solution {J : Set ℝ} {f : ℝ → Vec5 × Y}
    (hf : Flow.solution (system X F) (U ×ˢ univ) f J) :
    Flow.solution X U (fun t => (f t).1) J := by
  intro t ht
  exact ⟨(ContinuousLinearMap.fst ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _ (hf t ht).1,
    (hf t ht).2.1⟩

def box (R b : ℝ) (Y : Type) [NormedAddCommGroup Y] :=
  zone R (5*b) ×ˢ Metric.closedBall (0:Y) 1

structure Table (X : VecField5) (F : Vec5 × Y → Y) (R a : ℝ) where
  width : ℝ
  pos : 0 < width
  small : 5*width < a
  path : ℝ × Vec5 × Y → Vec5 × Y
  smooth : ContDiffOn ℝ ∞ path (Ioo (-(5*width)) (5*width) ×ˢ box R width Y)
  initial : ∀ p ∈ box R width Y, path (0,p) = p
  ode : ∀ p ∈ box R width Y, Flow.solution (system X F) (zone R a ×ˢ univ)
    (fun t => path (t,p)) (Ioo (-(5*width)) (5*width))
  shift : ∀ t s p, path (t,Flow.shiftPhase s p) = Flow.shiftPhase s (path (t,p))

theorem table [FiniteDimensional ℝ Y] (h : Outward X R a) (hF : Coeff F (zone R a)) :
    Nonempty (Table X F R a) := by
  let _ := FiniteDimensional.complete ℝ Y
  have hk := (Section.compact_level R).prod (isCompact_closedBall (0:Y) 1)
  have hi : Section.level R ×ˢ Metric.closedBall (0:Y) 1 ⊆ zone R a ×ˢ (univ : Set Y) :=
    fun _ hx => ⟨center h.pos hx.1.2,mem_univ _⟩
  obtain ⟨τ,W,hτ,ho,hw,⟨D⟩⟩ := (hF.invariant h).near hk hi
  obtain ⟨V,B,hV,_,hv,hB,hm⟩ := generalized_tube_lemma (Section.compact_level R)
    (isCompact_closedBall (0:Y) 1) ho hw
  obtain ⟨δ,hδ,hz⟩ := Radial.contains hV hv
  let b := min a (min τ δ) / 6
  have hb : 0 < b := by have := h.pos; unfold b; positivity
  have ha : 5*b < a := by linarith [show 6*b ≤ a by unfold b; linarith [min_le_left a (min τ δ)]]
  have h₁ : 5*b ≤ τ := by unfold b; linarith [(min_le_right a (min τ δ)).trans (min_le_left _ _)]
  have h₂ : 5*b ≤ δ := by unfold b; linarith [(min_le_right a (min τ δ)).trans (min_le_right _ _)]
  have hs : Ioo (-(5*b)) (5*b) ⊆ Ioo (-τ) τ := Ioo_subset_Ioo (neg_le_neg h₁) h₁
  have hq : box R b Y ⊆ Flow.resetPhase ⁻¹' W := fun p hp =>
    hm (show Flow.resetPhase p ∈ V ×ˢ B from ⟨hz p.1 (Radial.sub h₂ hp.1),hB hp.2⟩)
  exact ⟨b,hb,ha,fun q => D.flow q.1 q.2,
    D.smooth.mono (fun _ hx => ⟨hs hx.1,hq hx.2⟩),
    fun _ hx => D.initial _ (hq hx),fun _ hx t ht => D.ode _ (hq hx) t (hs ht),
    fun t s p => D.equivariant s t p⟩

end Crossing

end TruthMines.Results.MyersPerryRigidity
