module
public import TruthMines.Results.MyersPerryRigidity.RegularPrincipal
public import TruthMines.Core.Analysis.ODE.SmoothFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spatial differential of a complete flow along a given orbit.
Use the shared variational equation on an arbitrary bounded interval. -/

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
open TruthMines.Core.Analysis.ODE
namespace Flow

variable {Z : VecField5} {U : Set Vec5} {F : ℝ → VecField5}

structure Solves (Z : VecField5) (U : Set Vec5) (F : ℝ → VecField5) : Prop where
  openSet : IsOpen U
  smooth : ContDiffOn ℝ ∞ Z U
  maps : ∀ t, MapsTo (F t) U U
  initial : ∀ x ∈ U, F 0 x = x
  ode : ∀ x ∈ U, ∀ t, HasDerivAt (fun s => F s x) (Z (F t x)) t

theorem Solves.variational (d : Solves Z U F) {x : Vec5} (hx : x ∈ U) (t : ℝ) :
    let Y : ℝ → Vec5 →L[ℝ] Vec5 := fun t => fderiv ℝ (F t) x
    Y 0 = ContinuousLinearMap.id ℝ Vec5 ∧
    HasDerivAt Y ((fderiv ℝ Z (F t x)).comp (Y t)) t := by
  let I := Ioo (min 0 t - 1) (max 0 t + 1)
  have hi : (0:ℝ) ∈ I := ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  have ht : t ∈ I := ⟨(sub_lt_self _ one_pos).trans_le (min_le_right _ _),
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  let V := (univ : Set ℝ) ×ˢ U ×ˢ (univ : Set ℝ)
  let π := (ContinuousLinearMap.fst ℝ Vec5 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Vec5 × ℝ))
  have hV : IsOpen V := isOpen_univ.prod (d.openSet.prod isOpen_univ)
  have hv : ContDiffOn ℝ 1 (Z ∘ π) V :=
    (d.smooth.of_le (by simp)).comp π.contDiff.contDiffOn (fun _ hy => hy.2.1)
  let Φ : ℝ → ℝ → Vec5 → ℝ → Vec5 := fun s s₀ y _ => F (s-s₀) y
  have hm {s s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s ∈ I) (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) : (s,Φ s s₀ y p,p) ∈ V :=
    ⟨mem_univ _,d.maps _ hy,mem_univ _⟩
  have he {s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) : Φ s₀ s₀ y p = y := by simp [Φ,d.initial _ hy]
  have hd {s s₀ : ℝ} {y : Vec5} {p : ℝ} (_ : s ∈ I) (_ : s₀ ∈ I)
      (hy : y ∈ U) (_ : p ∈ univ) :
      HasDerivAt (fun z => Φ z s₀ y p) ((Z ∘ π) (s,Φ s s₀ y p,p)) s := by
    simpa [Φ,π,Function.comp_def] using (d.ode y hy (s-s₀)).scomp s ((hasDerivAt_id' s).sub_const s₀)
  have H := hasDerivAt_fderiv_x_flow (Φ := Φ) hV hv d.openSet isOpen_univ hi hx
    (mem_univ (0:ℝ)) hm he hd ht
  simp only [Φ,sub_zero] at H
  have hZ := (d.smooth.contDiffAt (d.openSet.mem_nhds (d.maps t hx))).differentiableAt
    (by simp)
  rw [fderiv_comp _ (g := Z) (f := π) hZ (π.differentiableAt),π.fderiv] at H
  exact H

end Flow

end TruthMines.Results.MyersPerryRigidity
