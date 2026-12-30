module

public import TruthMines.Results.RadialProjections.Axes

/-!
# Normals at two different angular scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

abbrev Index (n m : ℕ) := Fin (m^2) × Labels n m

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

lemma index_count (n m : ℕ) : Fintype.card (Index n m) = m^(n+2) := by
  simp [Index,Labels,pow_add,mul_comm]

def slope (i : Index n m) := (i.1.val:ℝ) / (m:ℝ)^2

def spine (i : Index n m) : Space (n+2) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ => ℝ) 0 (grid i.2)

def normal (i : Index n m) : Space (n+2) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ => ℝ) 1 <|
    Fin.cons (α := fun _ => ℝ) (slope i) fun l => ((i.2 l).val:ℝ) / m

@[simp] lemma spine_coord (i : Index n m) : coord (spine i) = 0 := by simp [axial,spine]
@[simp] lemma spine_level (i : Index n m) : level (spine i) = 1 := by
  simp [equatorial,spine,grid]
@[simp] lemma normal_coord (i : Index n m) : coord (normal i) = 1 := by simp [axial,normal]
@[simp] lemma normal_level (i : Index n m) : level (normal i) = slope i := by
  simp [equatorial,normal]

lemma spine_tail (i : Index n m) (l : Fin n) :
    spine i l.succ.succ = ((i.2 l).val:ℝ) / m := by simp [spine,grid]
lemma normal_tail (i : Index n m) (l : Fin n) :
    normal i l.succ.succ = ((i.2 l).val:ℝ) / m := by simp [normal]

lemma same_spine (he : i.2 = j.2) : spine i = spine j := by simp [spine,he]

lemma normal_difference (he : i.2 = j.2) :
    normal i - normal j = (slope i - slope j) • pole n := by
  ext l
  cases l using Fin.cases with
  | zero => simp [normal,pole]
  | succ l =>
    cases l using Fin.cases with
    | zero => simp [normal,pole]
    | succ l =>
      have hn : l.succ.succ ≠ 1 := by intro hf; have := congrArg Fin.val hf; simp at this
      simp [normal,pole,he,hn]

lemma norm_box (x : Space (n+2)) (hx : ∀ l, ‖x l‖ ≤ 1) : ‖x‖ ≤ √(n+2:ℕ) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin (n+2), (1:ℝ) :=
      sum_le_sum fun l _ => pow_le_one₀ (norm_nonneg _) (hx l)
    _ = _ := by simp

lemma fin_ratio (i : Fin m) : ‖(i.val:ℝ) / m‖ ≤ 1 := by
  have he : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ he.le (by positivity)

lemma is_normal (i : Index n m) : Normal (normal i) := by
  refine ⟨normal_coord i,norm_box _ (fun l => ?_)⟩
  cases l using Fin.cases with
  | zero => rw [← axial,normal_coord,norm_one]
  | succ l =>
    cases l using Fin.cases with
    | zero => simpa [equatorial,normal,slope] using fin_ratio i.1
    | succ l => rw [normal_tail]; exact fin_ratio _

lemma spine_bound (i : Index n m) : ‖spine i‖ ≤ √(n+2:ℕ) := by
  refine norm_box _ fun l => ?_
  cases l using Fin.cases with
  | zero => rw [← axial,spine_coord,norm_zero]; norm_num
  | succ l =>
    cases l using Fin.cases with
    | zero => rw [← equatorial,spine_level,norm_one]
    | succ l => rw [spine_tail]; exact fin_ratio _

end TruthMines.RadialProjections
