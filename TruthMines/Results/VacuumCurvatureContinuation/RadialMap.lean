module

public import TruthMines.Results.VacuumCurvatureContinuation.Spray
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # A canonical radial map independent of cutoffs -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

theorem identical {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → D} {x y : ℝ → D}
    (hx : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt x (f (x s)) s ∧ ContDiffAt ℝ ∞ f (x s))
    (hy : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt y (f (y s)) s ∧ ContDiffAt ℝ ∞ f (y s))
    (h : x 0 = y 0) : EqOn x y (Icc 0 1) := by
  have cx : ContinuousOn x (Icc 0 1) := fun s hs =>
    (hx s hs).1.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (Icc 0 1) := fun s hs =>
    (hy s hs).1.continuousAt.continuousWithinAt
  let K := x '' Icc 0 1 ∪ y '' Icc 0 1
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  have hd : ∀ z ∈ K, ContDiffAt ℝ ∞ f z := by
    rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · exact (hx s hs).2
    exact (hy s hs).2
  have hl : LocallyLipschitzOn K f := by
    intro z hz
    obtain ⟨C,S,hS,hc⟩ := ((hd z hz).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C,S,mem_nhdsWithin_of_mem_nhds hS,hc⟩
  obtain ⟨C,hc⟩ := hl.exists_lipschitzOnWith_of_compact hk
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hc) cx (fun s hs => (hx s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs => .inl ⟨s,Ico_subset_Icc_self hs,rfl⟩) cy
    (fun s hs => (hy s (Ico_subset_Icc_self hs)).1.hasDerivWithinAt)
    (fun s hs => .inr ⟨s,Ico_subset_Icc_self hs,rfl⟩) h

variable {g : Tensor} {E : Tetrad} {u : V}

def Family.good (f : Family g E) (u : V) :=
  ∀ s ∈ Icc (0:ℝ) 1, (f.Z (s,u),shot u) ∈ f.D

theorem Family.good_open {f : Family g E} (h : f.good u) :
    ∀ᶠ v in 𝓝 u, f.good v := by
  have ho := f.opens.preimage (f.smooth.continuous.prodMk (shot.continuous.comp continuous_snd))
  obtain ⟨U,W,_,hw,hs,hu,hh⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (isCompact_singleton (x := u)) ho
    (by rintro ⟨s,v⟩ ⟨ht,hv⟩; obtain rfl : v = u := hv; exact h s ht)
  filter_upwards [hw.mem_nhds (hu rfl : u ∈ W)] with v hv
  exact fun s ht => @hh (s,v) ⟨hs ht,hv⟩

theorem regular_shot {x : State} (h : x.1 ∈ regular g E) (u : V) :
    ContDiffAt ℝ ∞ (fun z => spray g E (z,shot u)) x :=
  (smooth_spray (z := (x,shot u)) h).comp (f := fun z : State => (z,shot u)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem Family.unique {f : Family g E} (h : f.good u) {y : ℝ → State}
    (hy : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt y (spray g E (y s,shot u)) s ∧
      (y s).1 ∈ regular g E) (h0 : y 0 = initial u) :
    EqOn (fun s => f.Z (s,u)) y (Icc 0 1) :=
  identical (f := fun z => spray g E (z,shot u))
    (fun s hs => ⟨f.rate _ _ (h s hs),regular_shot (f.reg _ (h s hs)) u⟩)
    (fun s hs => ⟨(hy s hs).1,regular_shot (hy s hs).2 u⟩) ((f.start _).trans h0.symm)

open Classical in
def radial (g : Tensor) (E : Tetrad) (u : V) : V :=
  if h : ∃ f : Family g E, f.good u then (h.choose.Z (1,u)).1 else 0

theorem Family.radial_eq {f : Family g E} (h : f.good u) :
    radial g E u = (f.Z (1,u)).1 := by
  have he : ∃ f : Family g E, f.good u := ⟨f,h⟩
  rw [radial,dite_eq_left he]
  exact congrArg Prod.fst (Family.unique he.choose_spec (y := fun s => f.Z (s,u))
    (fun s hs => ⟨f.rate _ _ (h s hs),f.reg _ (h s hs)⟩) (f.start _) (right_mem_Icc.mpr zero_le_one))

theorem Family.local_eq {f : Family g E} (h : f.good u) :
    radial g E =ᶠ[𝓝 u] fun v => (f.Z (1,v)).1 :=
  (Family.good_open h).mono fun _ hv => Family.radial_eq hv

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
