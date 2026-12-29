module
public import TruthMines.Results.MyersPerryRigidity.FrameAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-dimensional inverse function argument for correcting the velocity component. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

/-- The auxiliary equation is solved with the parameter retained.
Only continuity of the resulting choice at the given base point is needed. -/
theorem correct_parameter {Q B : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (f : Q × B → Q) {b : B} (hf : ContDiffAt ℝ ∞ f (0,b)) (he : f (0,b) = 0)
    (h : ∀ w, HasDerivAt (fun t : ℝ => f (t • w,b)) w 0) :
    ∃ g : B → Q, Tendsto g (𝓝 b) (𝓝 0) ∧ ∀ᶠ y in 𝓝 b, f (g y,y) = 0 := by
  let _ := FiniteDimensional.complete ℝ (Q × B)
  let F := fun p : Q × B => (f p,p.2)
  have hc : ContDiffAt ℝ ∞ F (0,b) := hf.prodMk contDiffAt_snd
  let L := fderiv ℝ F (0,b)
  have hd : HasFDerivAt F L (0,b) := (hc.differentiableAt (by simp)).hasFDerivAt
  have hl (w : Q) : L (w,0) = (w,0) := by
    have hv : HasDerivAt (fun t : ℝ => (t • w,b)) (w,0) 0 :=
      (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const w :
        HasDerivAt (fun t : ℝ => t • w) w 0).prodMk (hasDerivAt_const 0 b)
    have hd' : HasFDerivAt F L ((fun t : ℝ => (t • w,b)) 0) := by simpa using hd
    have hh := hd'.comp_hasDerivAt 0 hv
    exact hh.unique ((h w).prodMk (hasDerivAt_const 0 b))
  have hb (q : Q × B) : (L q).2 = q.2 := by
    have hu := hd.snd
    have hv : HasFDerivAt (fun p : Q × B => (F p).2)
        (ContinuousLinearMap.snd ℝ Q B) (0,b) := (ContinuousLinearMap.snd ℝ Q B).hasFDerivAt
    exact DFunLike.congr_fun (hu.unique hv) q
  have hj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨w,v⟩ hw
    have hv : v = 0 := (hb (w,v)).symm.trans (congrArg Prod.snd hw)
    subst v
    exact (hl w).symm.trans hw
  have bij : Function.Bijective L.toLinearMap :=
    ⟨hj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hj⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv
  have hL : HasFDerivAt F (e : (Q × B) →L[ℝ] Q × B) (0,b) := hd
  have hs := hc.hasStrictFDerivAt' hL (by simp)
  let H := hs.localInverse F _ _
  have ht : Tendsto (fun y : B => ((0:Q),y)) (𝓝 b) (𝓝 (F (0,b))) := by
    rw [show F (0,b) = (0,b) from Prod.ext he rfl]
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨fun y => (H (0,y)).1,continuousAt_fst.tendsto.comp (hs.localInverse_tendsto.comp ht),?_⟩
  filter_upwards [ht.eventually hs.eventually_right_inverse] with y hy
  have hy' : (H (0,y)).2 = y := congrArg Prod.snd hy
  exact (congrArg (fun z => f ((H (0,y)).1,z)) hy'.symm).trans (congrArg Prod.fst hy)

theorem correction {D : Tube} {p : D.region} {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (σ : Q →ₗ[ℝ] fields D) (P : Frame →L[ℝ] Q)
    (hp : ∀ w, P (jet (σ w).val p) = w) :
    ∃ g : Frame → Q, Tendsto g (𝓝 (base p)) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 (base p), P (move (expMap σ (g y)) y - base p) = 0 := by
  let f := fun q : Q × Frame => P (move (expMap σ q.1) q.2 - base p)
  apply correct_parameter f
  · have ho : IsOpen ((univ : Set Q) ×ˢ frames D) :=
      isOpen_univ.prod (D.open_region.preimage continuous_fst)
    have hc := (smooth_move σ).contDiffAt (ho.mem_nhds
      (show ((0:Q),base p) ∈ univ ×ˢ frames D from ⟨mem_univ _,p.property⟩))
    exact P.contDiff.contDiffAt.comp _ (hc.sub contDiffAt_const)
  · simp only [f,move_zero σ p.property,sub_self,map_zero]
  · intro w
    have h := (line_rate σ p.property w).sub_const (base p)
    have he := P.hasFDerivAt.comp_hasDerivAt 0 h
    rw [hp] at he
    exact he

end Returns

end TruthMines.Results.MyersPerryRigidity
