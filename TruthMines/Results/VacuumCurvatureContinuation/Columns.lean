module

public import TruthMines.Results.VacuumCurvatureContinuation.Compensation

/-! # Arrays as linear maps on column and coordinate spaces -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open Average
namespace Frame

def e (a : Idx) : Col := Pi.single a 1
def d (μ : Idx) : V := EuclideanSpace.single μ 1
def read (i : Idx) : Col →L[ℝ] ℝ := ContinuousLinearMap.proj i
def columns (B : Idx → Col) : End := ∑ i, (read i).smulRight (B i)
def directions (B : Idx → End) : V →L[ℝ] End :=
  ∑ i, (EuclideanSpace.proj i).smulRight (B i)

@[simp] theorem e_at (a i : Idx) : e a i = if i = a then 1 else 0 := Pi.single_apply _ _ _
@[simp] theorem d_at (μ i : Idx) : d μ i = if i = μ then 1 else 0 := by
  simp [d,PiLp.single_apply]
@[simp] theorem e_len (a : Idx) : ‖e a‖ = 1 := by simp [e, Pi.norm_single]
@[simp] theorem d_len (μ : Idx) : ‖d μ‖ = 1 := by simp [d]

theorem expand (w : Col) : ∑ i, w i • e i = w := by
  ext i
  simp [Finset.sum_apply]

theorem decompose (v : V) : ∑ i, v i • d i = v := by
  ext i
  simp

theorem columns_apply (B : Idx → Col) (w : Col) (i : Idx) :
    columns B w i = ∑ a, w a * B a i := by
  simp [columns,Finset.sum_apply,read]

@[simp] theorem columns_e (B : Idx → Col) (a : Idx) : columns B (e a) = B a := by
  ext i
  simp [columns_apply]

@[simp] theorem directions_d (B : Idx → End) (μ : Idx) : directions B (d μ) = B μ := by
  simp [directions,ite_smul]

theorem column_ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B : Col →L[ℝ] Y} (hh : ∀ a, A (e a) = B (e a)) : A = B := by
  apply ContinuousLinearMap.ext
  intro w
  rw [← expand w,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,map_smul,hh]

theorem smooth_columns {B : V → Idx → Col} {p : V} {m : WithTop ℕ∞}
    (h : ∀ a i, ContDiffAt ℝ m (fun q => B q a i) p) :
    ContDiffAt ℝ m (fun q => columns (B q)) p := by
  apply ContDiffAt.sum
  intro a _
  exact (ContinuousLinearMap.smulRightL ℝ Col Col (read a)).contDiff.contDiffAt.comp p
    (contDiffAt_pi.mpr (h a))

theorem smooth_term {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : V →L[ℝ] ℝ) {B : V → Y} {p : V} {m : WithTop ℕ∞}
    (h : ContDiffAt ℝ m B p) : ContDiffAt ℝ m (fun q => L.smulRight (B q)) p :=
  (ContinuousLinearMap.smulRightL ℝ V Y L).contDiff.contDiffAt.comp p h

theorem smooth_directions {B : V → Idx → End} {p : V} {m : WithTop ℕ∞}
    (h : ∀ a, ContDiffAt ℝ m (fun q => B q a) p) :
    ContDiffAt ℝ m (fun q => directions (B q)) p := by
  apply ContDiffAt.sum
  intro a _
  exact smooth_term (Y := End) (EuclideanSpace.proj a) (h a)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
