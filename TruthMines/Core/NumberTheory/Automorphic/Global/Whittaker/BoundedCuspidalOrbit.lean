/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.BoundedCuspidalRealization

/-! # Continuous supremum-norm cuspidal realizations
The right-continuous vectors in a bounded cusp constituent form an
isometric Banach representation. Its Petersson image consists of actual
continuous automorphic forms, not merely equivalence classes.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology _root_.MeasureTheory
open scoped Classical BoundedContinuousFunction ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section ContinuousVectors
variable {J E : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (ρ : J→*(E→L[ℂ] E))

/-- The continuous vectors of an isometric Banach representation. -/
def continuousOrbitSubmodule : Submodule ℂ E where
  carrier := {x | Continuous fun g => ρ g x}
  zero_mem' := by
    change Continuous fun g : J => ρ g 0
    simpa only [map_zero] using (continuous_const : Continuous fun _ : J => (0:E))
  add_mem' := by
    intro x y hx hy
    change Continuous fun g : J => ρ g (x+y)
    change Continuous (fun g : J=>ρ g x) at hx
    change Continuous (fun g : J=>ρ g y) at hy
    rw [show (fun g : J=>ρ g (x+y))=(fun g=>ρ g x)+(fun g=>ρ g y) by
      funext g; exact map_add (ρ g) x y]
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    change Continuous fun g : J => ρ g (c•x)
    change Continuous (fun g : J=>ρ g x) at hx
    rw [show (fun g : J=>ρ g (c•x))=(fun _ : J=>c)•(fun g=>ρ g x) by
      funext g; exact map_smul (ρ g) c x]
    exact continuous_const.smul hx

omit [IsTopologicalGroup J] in
theorem isClosed_continuousOrbitSubmodule (hnorm : ∀ g x, ‖ρ g x‖=‖x‖) :
    IsClosed (continuousOrbitSubmodule ρ : Set E) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Continuous fun g : J => ρ g x
  apply continuous_iff_continuousAt.mpr
  intro g₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  change Continuous (fun g : J=>ρ g y) at hy
  have hd (g : J) (u v : E) : dist (ρ g u) (ρ g v) = dist u v := by
    simp only [dist_eq_norm,←map_sub,hnorm]
  filter_upwards [Metric.tendsto_nhds.mp (hy.continuousAt (x:=g₀)) (ε/3)
    (by positivity)] with g hg
  calc
    dist (ρ g x) (ρ g₀ x) ≤ dist (ρ g x) (ρ g y) +
        dist (ρ g y) (ρ g₀ y) + dist (ρ g₀ y) (ρ g₀ x) := by
      calc
        _ ≤ dist (ρ g x) (ρ g y) + dist (ρ g y) (ρ g₀ x) := dist_triangle _ _ _
        _ ≤ _ := by
          rw [add_assoc]
          exact add_le_add_right (dist_triangle (ρ g y) (ρ g₀ y) (ρ g₀ x)) _
    _ = dist x y + dist (ρ g y) (ρ g₀ y) + dist y x := by rw [hd,hd]
    _ < ε := by rw [dist_comm y x]; linarith

def continuousOrbitClosed (hnorm : ∀ g x, ‖ρ g x‖=‖x‖) : ClosedSubmodule ℂ E :=
  ⟨continuousOrbitSubmodule ρ,isClosed_continuousOrbitSubmodule ρ hnorm⟩

theorem continuousOrbit_stable (hnorm : ∀ g x, ‖ρ g x‖=‖x‖)
    (h : J) (x : E) (hx : x ∈ continuousOrbitClosed ρ hnorm) :
    ρ h x ∈ continuousOrbitClosed ρ hnorm := by
  change Continuous fun g : J => ρ g (ρ h x)
  change Continuous (fun g : J=>ρ g x) at hx
  have hc : Continuous fun g : J => ρ (g*h) x :=
    hx.comp (continuous_id.mul continuous_const : Continuous fun g : J=>g*h)
  rw [show (fun g : J=>ρ g (ρ h x))=(fun g=>ρ (g*h) x) by
    funext g; rw [map_mul]; rfl]
  exact hc

end ContinuousVectors

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
variable (χ : Multiplicative ℝ→*Circle)

def boundedFixedSubmodule : Submodule ℂ (boundedCusp n K) where
  carrier := {f | ∀ g t, f.val (g*splitCenter (K:=K) n t) =
    (χ (Multiplicative.ofAdd t):ℂ)*f.val g}
  zero_mem' := by intro g t; change 0 = _*0; simp
  add_mem' := by
    intro a b ha hb g t
    change a.val _ + b.val _ = _*(a.val g+b.val g)
    rw [ha g t,hb g t,mul_add]
  smul_mem' := by
    intro c a ha g t
    change c*a.val _ = _*(c*a.val g)
    rw [ha g t]; ring

theorem isClosed_boundedFixedSubmodule :
    IsClosed (boundedFixedSubmodule (K:=K) (n:=n) χ : Set (boundedCusp n K)) := by
  have he : (boundedFixedSubmodule (K:=K) (n:=n) χ : Set (boundedCusp n K)) =
      ⋂ (g : G) (t : ℝ), {f : boundedCusp n K | f.val (g*splitCenter n t) =
        (χ (Multiplicative.ofAdd t):ℂ)*f.val g} := by
    ext f
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  refine isClosed_iInter fun g=>isClosed_iInter fun t=>isClosed_eq
    ((BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ (g*splitCenter n t)).continuous.comp
      continuous_subtype_val)
    (continuous_const.mul ((BoundedContinuousFunction.evalCLM (β:=ℂ) ℂ g).continuous.comp
      continuous_subtype_val))

def boundedFixed : ClosedSubmodule ℂ (boundedCusp n K) :=
  ⟨boundedFixedSubmodule χ,isClosed_boundedFixedSubmodule χ⟩

variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
variable (hn : 0<n)

/-- Bounded right-continuous cusp functions of one fixed split character
whose Petersson classes belong to the actual chosen constituent. -/
def boundedConstituent (S : ClosedSubmodule ℂ (cuspHilbert μ)) :
    ClosedSubmodule ℂ (boundedCusp n K) :=
  (boundedFixed χ ⊓ ClosedSubmodule.comap (boundedCuspToPetersson μ) S) ⊓
    continuousOrbitClosed (boundedCuspRightAction n K) norm_boundedCuspRightAction

def boundedConstituentToActual (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (f : boundedConstituent χ μ S) : squareCuspWithCharacter χ μ :=
  ⟨boundedCuspToSquareCusp μ f.val,f.property.1.1⟩

set_option maxHeartbeats 900000 in
theorem boundedCuspToPetersson_intertwines_fixed (f : boundedCusp n K)
    (hf : f∈boundedFixed χ) (g : G) :
    boundedCuspToPetersson μ (boundedCuspRightAction n K g f) =
      cuspHilbertAction μ hn χ g (boundedCuspToPetersson μ f) := by
  let φ : squareCuspWithCharacter χ μ := ⟨boundedCuspToSquareCusp μ f,hf⟩
  obtain ⟨h,hh,he⟩ := cuspHilbertAction_intertwines hn χ μ φ g
  have hEq : boundedCuspToSquareCusp μ (boundedCuspRightAction n K g f)=h.val := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hh x).symm
  calc
    _ = cuspidalPeterssonVector χ μ h := Subtype.ext (congrArg (cuspToL2 μ) hEq)
    _ = _ := he

theorem boundedConstituent_stable (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : ∀ g x, x∈S→cuspHilbertAction μ hn χ g x∈S)
    (g : G) (f : boundedCusp n K) (hf : f∈boundedConstituent χ μ S) :
    boundedCuspRightAction n K g f∈boundedConstituent χ μ S := by
  refine ⟨⟨?_,?_⟩,continuousOrbit_stable _ norm_boundedCuspRightAction g f hf.2⟩
  · intro x t
    change f.val ((x*splitCenter n t)*g) = _*f.val (x*g)
    rw [mul_assoc, splitCenter_central n t g,←mul_assoc]
    exact hf.1.1 (x*g) t
  · change boundedCuspToPetersson μ (boundedCuspRightAction n K g f) ∈ S
    rw [boundedCuspToPetersson_intertwines_fixed χ μ hn f hf.1.1 g]
    exact hS g _ hf.1.2

def boundedConstituentAction (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : ∀ g x, x∈S→cuspHilbertAction μ hn χ g x∈S) :
    G→*(boundedConstituent χ μ S→L[ℂ] boundedConstituent χ μ S) :=
  closedAction (boundedCuspRightAction n K) (boundedConstituent χ μ S)
    (boundedConstituent_stable χ μ hn S hS)

theorem boundedConstituentAction_strongContinuous (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : ∀ g x, x∈S→cuspHilbertAction μ hn χ g x∈S)
    (f : boundedConstituent χ μ S) :
    Continuous fun g=>boundedConstituentAction χ μ hn S hS g f := by
  have hc := f.property.2
  change Continuous (fun g : G=>boundedCuspRightAction n K g f.val) at hc
  exact hc.subtype_mk _

theorem norm_boundedConstituentAction (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : ∀ g x, x∈S→cuspHilbertAction μ hn χ g x∈S)
    (g : G) (f : boundedConstituent χ μ S) :
    ‖boundedConstituentAction χ μ hn S hS g f‖=‖f‖ :=
  norm_boundedCuspRightAction g f.val

end TruthMines.Core.NumberTheory.Automorphic.Global
end
