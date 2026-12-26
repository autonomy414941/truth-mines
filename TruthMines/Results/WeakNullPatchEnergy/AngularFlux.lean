module

public import TruthMines.Results.WeakNullPatchEnergy.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Angular transport on a coordinate square -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {r : ℝ} {F : Event → ℝ} {v u : ℝ}

lemma disc_prod (r : ℝ) : disc r = seg r ×ˢ seg r := by
  ext x
  rw [disc_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    max_le_iff, mem_prod, seg_iff, seg_iff]

lemma dx_line {x y : ℝ} (h : DifferentiableAt ℝ F (v,(x,y),u)) :
    HasDerivAt (fun t => F (v,(t,y),u)) (fderiv ℝ F (v,(x,y),u) (ang ex)) x :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun s => (v,(s,y),u)) x
    ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)))

lemma dy_line {x y : ℝ} (h : DifferentiableAt ℝ F (v,(x,y),u)) :
    HasDerivAt (fun t => F (v,(x,t),u)) (fderiv ℝ F (v,(x,y),u) (ang ey)) y :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun s => (v,(x,s),u)) y
    ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)))

lemma partial_cont (hf : ∀ x ∈ disc r, ContDiffAt ℝ ∞ F (v,x,u)) (i : Plane) :
    ContinuousOn (fun x => fderiv ℝ F (v,x,u) (ang i)) (disc r) := by
  intro x hx
  exact ((((hf _ hx).fderiv_right (m := ∞) (by simp)).continuousAt.comp
    (f := fun x => (v,x,u)) (ang_deriv v x u).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt

lemma integral_dx (hr : 0 < r)
    (hf : ∀ x ∈ disc r, ContDiffAt ℝ ∞ F (v,x,u)) :
    (∫ x in disc r, fderiv ℝ F (v,x,u) (ang ex)) =
      ∫ y in seg r, F (v,(r,y),u) - F (v,(-r,y),u) := by
  let A (x y : ℝ) := fderiv ℝ F (v,(x,y),u) (ang ex)
  have hc : ContinuousOn (uncurry A) (seg r ×ˢ seg r) := by
    rw [← disc_prod]
    exact partial_cont hf ex
  rw [disc_prod]
  refine (compact_fubini (seg_compact _) (seg_compact _) hc).trans
    ((compact_swap (seg_compact _) (seg_compact _) hc).trans ?_)
  apply setIntegral_congr_fun (seg_compact _).measurableSet
  intro y hy
  apply FTC (f := fun t => F (v,(t,y),u)) (neg_le_self hr.le) _ (fixed_right hc hy)
  intro x hx
  exact dx_line ((hf _ ((disc_prod r).symm ▸ (show (x,y) ∈ seg r ×ˢ seg r from ⟨hx,hy⟩))
    ).differentiableAt (by simp))

lemma integral_dy (hr : 0 < r)
    (hf : ∀ x ∈ disc r, ContDiffAt ℝ ∞ F (v,x,u)) :
    (∫ x in disc r, fderiv ℝ F (v,x,u) (ang ey)) =
      ∫ x in seg r, F (v,(x,r),u) - F (v,(x,-r),u) := by
  let A (x y : ℝ) := fderiv ℝ F (v,(x,y),u) (ang ey)
  have hc : ContinuousOn (uncurry A) (seg r ×ˢ seg r) := by
    rw [← disc_prod]
    exact partial_cont hf ey
  rw [disc_prod]
  refine (compact_fubini (seg_compact _) (seg_compact _) hc).trans ?_
  apply setIntegral_congr_fun (seg_compact _).measurableSet
  intro x hx
  apply FTC (f := fun t => F (v,(x,t),u)) (neg_le_self hr.le) _ (fixed_left hc hx)
  intro y hy
  exact dy_line ((hf _ ((disc_prod r).symm ▸ (show (x,y) ∈ seg r ×ˢ seg r from ⟨hx,hy⟩))
    ).differentiableAt (by simp))

/-- The coordinate fluxes of angular transport. -/
def bx (g : Optical) (F : Event → ℝ) (p : Event) := (g.b p).1 * F p
def byFlux (g : Optical) (F : Event → ℝ) (p : Event) := (g.b p).2 * F p

def bDiv (g : Optical) (p : Event) :=
  (fderiv ℝ g.b p (ang ex)).1 + (fderiv ℝ g.b p (ang ey)).2
def dv (F : Event → ℝ) (p : Event) := fderiv ℝ F p (1,0,0)
def advect (g : Optical) (F : Event → ℝ) (p : Event) :=
  dv F p + fderiv ℝ (bx g F) p (ang ex) + fderiv ℝ (byFlux g F) p (ang ey)

lemma advect_eq {g : Optical} {p : Event}
    (hg : g.RegularAt p) (hf : DifferentiableAt ℝ F p) :
    advect g F p = fderiv ℝ F p (g.L p) + bDiv g p * F p := by
  have hb := (hg.shift.differentiableAt (by simp)).hasFDerivAt
  have h1 := DFunLike.congr_fun (hb.fst.fun_mul hf.hasFDerivAt).fderiv (ang ex)
  have h2 := DFunLike.congr_fun (hb.snd.fun_mul hf.hasFDerivAt).fderiv (ang ey)
  have hl : g.L p = (1,0,0) + (g.b p).1 • ang ex + (g.b p).2 • ang ey := by
    ext <;> simp [L,ang,ex,ey]
  unfold advect bx byFlux dv bDiv
  rw [h1,h2,hl]
  simp
  ring

lemma div_bound {g : Optical} {p : Event} {C H : ℝ} (hg : g.BoundedAt C H p) :
    |bDiv g p| ≤ 2*C := by
  have h1 := (norm_fst_le _).trans (hg.db ex)
  have h2 := (norm_snd_le _).trans (hg.db ey)
  rw [norm_ex, mul_one, Real.norm_eq_abs] at h1
  rw [norm_ey, mul_one, Real.norm_eq_abs] at h2
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
end TruthMines.Results.WeakNullPatchEnergy

