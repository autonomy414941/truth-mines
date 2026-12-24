module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FamilyOnBand

/-!
# The simultaneous analytic transition on finitely many overlaps
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι]

abbrev Loops (ι : Type) := ι → L
abbrev Ends (ι : Type) := ι → L × L → L
abbrev Germ (ι : Type) := ι → ℂ × ℂ → ℂ

def atIndex (i : ι) : (Loops ι × Loops ι) →L[ℂ] L × L :=
  let e : Loops ι →L[ℂ] L := ContinuousLinearMap.proj i
  (e.comp (ContinuousLinearMap.fst ℂ _ _)).prod (e.comp (ContinuousLinearMap.snd ℂ _ _))

def assemble (H : Ends ι) (x : Loops ι × Loops ι) : Loops ι :=
  fun i => H i (atIndex i x)

def vector (r : ℂ) : Loops ι := fun _ => ringPoint r

def Axes (h g : Germ ι) (H G : Ends ι) (r : ℂ) : Prop :=
  ∀ i, Axis (h i) (g i) (H i) (G i) (ringPoint r)

variable {h g : Germ ι} {H G : Ends ι} {r : ℂ}

theorem axes (he : ∀ i, Normalized (h i) (g i)) :
    ∃ H G, ∀ᶠ r in 𝓝 0, Axes h g H G r := by
  choose H G hG using fun i => center_loops (he i)
  have hc : Tendsto ringPoint (𝓝 0) (𝓝 0) := by
    have hv : Continuous ringPoint := by unfold ringPoint;fun_prop
    simpa [ringPoint] using hv.continuousAt.tendsto (x:=0)
  exact ⟨H,G,eventually_all.mpr fun i => hc.eventually (hG i)⟩

omit [Fintype ι] in
theorem unit_vector (hr : r ≠ 0) : IsUnit (vector (ι:=ι) r) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (ringUnit hr)
  exact isUnit_iff_exists_inv.mpr ⟨fun _ => b,funext fun _ => hb⟩

theorem assembled (ha : ∀ i, AnalyticAt ℂ (H i) (ringPoint r,0)) :
    AnalyticAt ℂ (assemble H) (vector r,0) := by
  exact AnalyticAt.pi (f:=fun i x => H i (atIndex i x))
    fun i => (ha i).comp (f:=atIndex i) ((atIndex i).analyticAt _)

theorem differential (ha : ∀ i, AnalyticAt ℂ (H i) (ringPoint r,0))
    (v : Loops ι × Loops ι) (i : ι) :
    fderiv ℂ (assemble H) (vector r,0) v i =
      fderiv ℂ (H i) (ringPoint r,0) (v.1 i,v.2 i) := by
  let d := fun j => (fderiv ℂ (H j) (ringPoint r,0)).comp (atIndex j)
  have hd : HasFDerivAt (assemble H) (ContinuousLinearMap.pi d) (vector r,0) :=
    hasFDerivAt_pi.mpr fun j =>
      (ha j).differentiableAt.hasFDerivAt.comp (vector r,0) (atIndex j).hasFDerivAt
  rw [hd.fderiv]
  rfl

variable (c : Axes h g H G r)
include c

theorem top_differential (x y : Loops ι) :
    fderiv ℂ (assemble H) (vector r,0) (x,y) =
      x + fderiv ℂ (assemble H) (vector r,0) (0,y) := by
  rw [show (x,y) = (x,(0:Loops ι)) + (0,y) by simp, map_add]
  congr 1
  funext i
  rw [differential (fun j => (c j).left.1)]
  exact (c i).d₁ _

theorem bottom_differential (x y : Loops ι) :
    fderiv ℂ (assemble G) (vector r,0) (x,y) = vector r * y := by
  funext i
  rw [differential (fun j => (c j).right.1)]
  exact (c i).d₂ _ _

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
