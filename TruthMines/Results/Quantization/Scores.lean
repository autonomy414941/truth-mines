module

public import TruthMines.Results.Quantization.Marginal

/-!
# Gaussian smoothing of the maximum

Conditional on the original scores y the added noises are independent standard
normals. 'win' integrates the probability that a label is top. 'joint' is a
density for a tie at the top after offsetting two specified scores.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def others (i : ι) := Finset.univ.erase i

def rest (i j : ι) := (others i).erase j

def wall (S : Finset ι) (y : ι → ℝ) (t : ℝ) := ∏ k ∈ S, Phi (t - y k)

def win (y : ι → ℝ) (i : ι) :=
  ∫ u, wall (others i) y (u+y i) ∂normal

def factor (y : ι → ℝ) (i j : ι) (v w u : ℝ) :=
  bell (u+y i+v-(y j+w)) * wall (rest i j) y (u+y i+v)

def joint (y : ι → ℝ) (i j : ι) (v w : ℝ) :=
  ∫ u, factor y i j v w u ∂normal

def tie (y : ι → ℝ) (i j : ι) := joint y i j 0 0

@[simp] theorem mem_others {i j : ι} : j ∈ others i ↔ j ≠ i := by simp [others]

@[simp] theorem mem_rest {i j k : ι} : k ∈ rest i j ↔ k ≠ j ∧ k ≠ i := by
  simp [rest]

theorem rest_comm (i j : ι) : rest i j = rest j i := by ext; simp [and_comm]

variable {X : Type*} [TopologicalSpace X]

omit [Fintype ι] [DecidableEq ι] in
theorem wall_pos (S : Finset ι) (y : ι → ℝ) (t : ℝ) : 0 < wall S y t :=
  Finset.prod_pos fun _ _ => Phi_pos _

omit [Fintype ι] in
theorem wall_le (S : Finset ι) (y : ι → ℝ) (t : ℝ) : wall S y t ≤ 1 :=
  by
    classical
    unfold wall
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [prod_insert hk]
      exact unit_mul (Phi_le _) (Finset.prod_pos fun _ _ => Phi_pos _).le ih

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] theorem continuous_wall (S : Finset ι) {y : X → ι → ℝ} {t : X → ℝ}
    (hy : Continuous y) (ht : Continuous t) : Continuous (fun x => wall S (y x) (t x)) := by
  unfold wall
  fun_prop

omit [Fintype ι] in
theorem wall_weight (S : Finset ι) {y : X → ι → ℝ} {t : X → ℝ}
    (hy : Continuous y) (ht : Continuous t) : UnitWeight (fun x => wall S (y x) (t x)) :=
  ⟨continuous_wall _ hy ht, fun _ => wall_pos .., fun _ => wall_le ..⟩

theorem wall_split {i j : ι} (h : i ≠ j) (y : ι → ℝ) (t : ℝ) :
    wall (others i) y t = Phi (t-y j) * wall (rest i j) y t :=
  (mul_prod_erase (others i) (fun k => Phi (t-y k)) (mem_others.mpr h.symm)).symm

theorem win_weight (i : ι) : UnitWeight (fun y => win y i) :=
  UnitWeight.marginal (g := fun y u => wall (others i) y (u+y i)) normal
    (fun _ => wall_weight _ continuous_const (by fun_prop)) (fun _ => by fun_prop)

@[fun_prop] theorem continuous_win (i : ι) : Continuous (fun y => win y i) :=
  (win_weight i).cont

theorem factor_pos (y : ι → ℝ) (i j : ι) (v w u : ℝ) : 0 < factor y i j v w u :=
  mul_pos (bell_pos _) (wall_pos ..)

theorem factor_le (y : ι → ℝ) (i j : ι) (v w u : ℝ) : factor y i j v w u ≤ 1 :=
  unit_mul (bell_le _) (wall_pos ..).le (wall_le ..)

@[fun_prop] theorem continuous_factor (i j : ι) {y : X → ι → ℝ} {v w u : X → ℝ}
    (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) (hu : Continuous u) :
    Continuous (fun x => factor (y x) i j (v x) (w x) (u x)) := by
  unfold factor
  fun_prop

theorem factor_weight (y : ι → ℝ) (i j : ι) (v w : ℝ) : UnitWeight (factor y i j v w) :=
  ⟨continuous_factor i j continuous_const continuous_const continuous_const continuous_id,
    factor_pos y i j v w, factor_le y i j v w⟩

theorem joint_weight [FirstCountableTopology X] (i j : ι) {y : X → ι → ℝ} {v w : X → ℝ}
    (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) :
    UnitWeight (fun x => joint (y x) i j (v x) (w x)) :=
  UnitWeight.marginal (g := fun x => factor (y x) i j (v x) (w x)) normal
    (fun _ => factor_weight ..) (fun _ => continuous_factor _ _ hy hv hw continuous_const)

@[fun_prop] theorem continuous_joint [FirstCountableTopology X] (i j : ι)
    {y : X → ι → ℝ} {v w : X → ℝ} (hy : Continuous y) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun x => joint (y x) i j (v x) (w x)) :=
  (joint_weight _ _ hy hv hw).cont

theorem tie_weight (i j : ι) : UnitWeight (fun y => tie y i j) :=
  joint_weight i j continuous_id continuous_const continuous_const

@[fun_prop] theorem continuous_tie (i j : ι) : Continuous (fun y => tie y i j) :=
  (tie_weight i j).cont

theorem joint_formula (y : ι → ℝ) (i j : ι) (v w : ℝ) :
    joint y i j v w = ∫ t, bell (t-(y i+v)) * bell (t-(y j+w)) * wall (rest i j) y t := by
  unfold joint
  rw [normal_integral, ← integral_add_right_eq_self (fun t =>
    bell (t-(y i+v)) * bell (t-(y j+w)) * wall (rest i j) y t) (y i+v)]
  simp [factor, mul_assoc, add_assoc]

theorem joint_symm (y : ι → ℝ) (i j : ι) (v w : ℝ) :
    joint y i j v w = joint y j i w v := by
  rw [joint_formula, joint_formula, rest_comm]
  exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; rw [mul_comm (bell _) (bell _)])


end TruthMines.Results.Quantization
