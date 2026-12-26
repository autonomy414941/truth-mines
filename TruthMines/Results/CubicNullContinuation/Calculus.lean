/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
open scoped ContDiff
namespace TruthMines.Results.CubicNullContinuation

def cst (t : ℝ) : Profile := algebraMap ℝ fields t

def ev (p : Point) : Profile →+* ℝ where
  toFun u := u.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem val_ev (u : Profile) (p : Point) : u.val p = ev p u := rfl

@[simp] theorem ev_cst (p : Point) (t : ℝ) : ev p (cst t) = t := rfl

@[simp] theorem ev_radial (p : Point) : ev p radial = p.1 := rfl

theorem reg (u : Profile) : ContDiff ℝ ∞ u.val := u.property.1

theorem reg' (u : Profile) (p : Point) : DifferentiableAt ℝ u.val p :=
  (reg u).differentiable (by simp) p

theorem diff_add (v : Point) (u w : Profile) :
    diff v (u + w) = diff v u + diff v w := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (u.val+w.val) p v = _
  rw [fderiv_add (reg' u p) (reg' w p)]
  rfl

theorem diff_sub (v : Point) (u w : Profile) :
    diff v (u - w) = diff v u - diff v w := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (u.val-w.val) p v = _
  rw [fderiv_sub (reg' u p) (reg' w p)]
  rfl

theorem diff_mul (v : Point) (u w : Profile) :
    diff v (u * w) = u * diff v w + w * diff v u := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (u.val*w.val) p v = _
  rw [fderiv_mul (reg' u p) (reg' w p)]
  rfl

theorem diff_cst (v : Point) (t : ℝ) : diff v (cst t) = 0 := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (fun _ : Point => t) p v = 0
  simp

theorem diff_zero (v : Point) : diff v 0 = 0 := diff_cst v 0

theorem diff_radial (v : Point) : diff v radial = cst v.1 := by
  apply Subtype.ext
  funext p
  change fderiv ℝ Prod.fst p v = v.1
  rw [fderiv_fst]
  rfl

theorem diff_sum {ι : Type} (v : Point) (s : Finset ι) (u : ι → Profile) :
    diff v (∑ i ∈ s, u i) = ∑ i ∈ s, diff v (u i) := by
  let A : Profile →+ Profile := ⟨⟨diff v, diff_zero v⟩, diff_add v⟩
  exact map_sum A u s

theorem second (v w : Point) (u : Profile) (p : Point) :
    ev p (diff v (diff w u)) = fderiv ℝ (fderiv ℝ u.val) p v w := by
  have h : DifferentiableAt ℝ (fderiv ℝ u.val) p :=
    ((reg u).fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  change fderiv ℝ (fun x => fderiv ℝ u.val x w) p v = _
  rw [fderiv_clm_apply h (differentiableAt_const w)]
  simp

theorem diff_comm (v w : Point) (u : Profile) :
    diff v (diff w u) = diff w (diff v u) := by
  apply Subtype.ext
  funext p
  simp only [val_ev, second]
  exact (reg u).contDiffAt.isSymmSndFDerivAt (by simp) v w

end TruthMines.Results.CubicNullContinuation
