/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverSectors
public import TruthMines.Core.InformationTheory.UniformExpectation
public import Mathlib.Tactic.Linarith

/-! # Diagonal-direction comparison and disappearance of flux variance

On the actual six independent wrapping fluxes, the first two direction
labels share only plane 23, while directions zero and two share only
plane 13. Finite Jensen and the independent uniform product establish
the quantitative comparison. Unlike N-fold degeneracy alone, this
forces a common constant. The physical L² comparison inputs are explicit.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open TruthMines.Core.InformationTheory.UniformAverage
open scoped BigOperators Classical

abbrev Triple (A : Type*) := A × A × A
abbrev SixFlux (A : Type*) := Triple A × Triple A

variable {A : Type} [Fintype A] [Nonempty A]

private theorem mean_sq_le {B : Type} [Fintype B] [Nonempty B] (f : B → ℝ) :
    (avg f)^2 ≤ avg (fun i => f i^2) := by
  simpa [avg_const] using Finset.expect_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset B) f (fun _ => (1:ℝ))

private theorem avg_square_center {B : Type} [Fintype B] [Nonempty B]
    (f : B → ℝ) (m : ℝ) :
    avg (fun i => (f i - m)^2) =
      avg (fun i => f i^2) - 2*m*avg f + m^2 := by
  have he (i : B) : (f i-m)^2 = f i^2 - (2*m)*f i + m^2 := by ring
  simp_rw [he,avg_add,avg_sub,avg_const_mul,avg_const]

/-- The mean is the best constant in uniform squared error. -/
theorem avg_variance_le_any_constant {B : Type} [Fintype B] [Nonempty B]
    (f : B → ℝ) (m : ℝ) :
    avg (fun i => (f i-avg f)^2) ≤ avg (fun i => (f i-m)^2) := by
  rw [avg_square_center,avg_square_center]
  nlinarith [sq_nonneg (avg f-m)]

/-- Place the first three magnetic coordinates (12,13,23) in the first
triple; the second triple is (01,02,03). -/
def direction0 (x : SixFlux A) : Triple A := x.1
def direction1 (x : SixFlux A) : Triple A := (x.2.2.1,x.2.2.2,x.1.2.2)
def direction2 (x : SixFlux A) : Triple A := (x.2.1,x.2.2.2,x.1.2.1)

/-- Two independent direction comparisons force a single constant.
Explicit finite uniform moments are used throughout. -/
theorem diagonal_flux_variance (f0 f1 f2 : Triple A → ℝ) {ε1 ε2 : ℝ}
    (h01 : avg (fun x : SixFlux A => (f0 (direction0 x)-f1 (direction1 x))^2) ≤ ε1)
    (h02 : avg (fun x : SixFlux A => (f0 (direction0 x)-f2 (direction2 x))^2) ≤ ε2) :
    avg (fun x : Triple A => (f0 x-avg f0)^2) ≤ 6*ε1+4*ε2 := by
  let g1 : A → ℝ := fun c => avg (fun y : Triple A => f1 (y.2.1,y.2.2,c))
  let g2 : A → ℝ := fun b => avg (fun y : Triple A => f2 (y.1,y.2.2,b))
  have hg1 : avg (fun x : Triple A => (f0 x-g1 x.2.2)^2) ≤ ε1 := by
    rw [avg_prod] at h01
    refine le_trans ?_ h01
    apply avg_mono
    intro x
    have h := mean_sq_le (fun y : Triple A => f0 x-f1 (y.2.1,y.2.2,x.2.2))
    rw [avg_sub,avg_const] at h
    exact h
  have hg2 : avg (fun x : Triple A => (f0 x-g2 x.2.1)^2) ≤ ε2 := by
    rw [avg_prod] at h02
    refine le_trans ?_ h02
    apply avg_mono
    intro x
    have h := mean_sq_le (fun y : Triple A => f0 x-f2 (y.1,y.2.2,x.2.1))
    rw [avg_sub,avg_const] at h
    exact h
  have hg12 : avg (fun x : Triple A => (g1 x.2.2-g2 x.2.1)^2) ≤ 2*(ε1+ε2) := by
    refine (avg_mono (fun x : Triple A => show (g1 x.2.2-g2 x.2.1)^2 ≤
      2*(f0 x-g1 x.2.2)^2 + 2*(f0 x-g2 x.2.1)^2 by nlinarith [sq_nonneg (2*f0 x-g1 x.2.2-g2 x.2.1)])).trans ?_
    rw [avg_add,avg_const_mul,avg_const_mul]
    linarith
  let m := avg g2
  have hm : avg (fun x : Triple A => (g1 x.2.2-m)^2) ≤ 2*(ε1+ε2) := by
    refine le_trans ?_ hg12
    simp_rw [avg_prod]
    simp only [avg_const]
    rw [avg_comm (fun b c : A => (g1 c-g2 b)^2)]
    apply avg_mono
    intro c
    have h := mean_sq_le (fun b : A => g1 c-g2 b)
    rw [avg_sub,avg_const] at h
    simpa [m,avg_const] using h
  have hconst : avg (fun x : Triple A => (f0 x-m)^2) ≤ 6*ε1+4*ε2 := by
    refine (avg_mono (fun x : Triple A => show (f0 x-m)^2 ≤
      2*(f0 x-g1 x.2.2)^2 + 2*(g1 x.2.2-m)^2 by nlinarith [sq_nonneg (f0 x-2*g1 x.2.2+m)])).trans ?_
    rw [avg_add,avg_const_mul,avg_const_mul]
    linarith
  exact (avg_variance_le_any_constant f0 m).trans hconst

open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes)
open TruthMines.Results.YangMills4DMassGap.CenterCover (FluxLabel)

def p01 : PlaneAxes := ⟨(0,1),by decide⟩
def p02 : PlaneAxes := ⟨(0,2),by decide⟩
def p03 : PlaneAxes := ⟨(0,3),by decide⟩
def p12 : PlaneAxes := ⟨(1,2),by decide⟩
def p13 : PlaneAxes := ⟨(1,3),by decide⟩
def p23 : PlaneAxes := ⟨(2,3),by decide⟩

private theorem plane_enum : ∀ p : PlaneAxes,
    p=p01 ∨ p=p02 ∨ p=p03 ∨ p=p12 ∨ p=p13 ∨ p=p23 := by decide

/-- The actual six plane coordinates of the central cohomology, with the
three direction-zero magnetic coordinates grouped in the first factor. -/
def fluxSixEquiv : (PlaneAxes → A) ≃ SixFlux A where
  toFun ω := ((ω p12,ω p13,ω p23),(ω p01,ω p02,ω p03))
  invFun x p := if p=p01 then x.2.1 else if p=p02 then x.2.2.1 else
    if p=p03 then x.2.2.2 else if p=p12 then x.1.1 else
      if p=p13 then x.1.2.1 else x.1.2.2
  left_inv ω := by
    funext p
    rcases plane_enum p with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [p01,p02,p03,p12,p13,p23]
  right_inv x := by
    rcases x with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
    simp [p01,p02,p03,p12,p13,p23]

/-- Identical comparison for actual six-plane flux labels; the uniform law
is exactly the original finite type's average. -/
theorem actual_flux_variance (f0 f1 f2 : Triple A → ℝ) {ε1 ε2 : ℝ}
    (h01 : avg (fun ω : PlaneAxes → A =>
      (f0 (direction0 (fluxSixEquiv ω))-f1 (direction1 (fluxSixEquiv ω)))^2) ≤ ε1)
    (h02 : avg (fun ω : PlaneAxes → A =>
      (f0 (direction0 (fluxSixEquiv ω))-f2 (direction2 (fluxSixEquiv ω)))^2) ≤ ε2) :
    avg (fun x : Triple A => (f0 x-avg f0)^2) ≤ 6*ε1+4*ε2 := by
  apply diagonal_flux_variance f0 f1 f2
  · have he := avg_equiv (fluxSixEquiv (A:=A))
      (fun ω => (f0 (direction0 (fluxSixEquiv ω))-f1 (direction1 (fluxSixEquiv ω)))^2)
      (fun x => (f0 (direction0 x)-f1 (direction1 x))^2) (fun _ => rfl)
    exact he.symm.le.trans h01
  · have he := avg_equiv (fluxSixEquiv (A:=A))
      (fun ω => (f0 (direction0 (fluxSixEquiv ω))-f2 (direction2 (fluxSixEquiv ω)))^2)
      (fun x => (f0 (direction0 x)-f2 (direction2 x))^2) (fun _ => rfl)
    exact he.symm.le.trans h02

end TruthMines.Results.YangMills4DMassGap.DressedFlux
