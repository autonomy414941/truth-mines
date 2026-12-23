/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Principal congruence neighborhoods of finite-place matrix groups

These are the entrywise balls about the identity in the already embedded
integer group. The radius is real, so no choice of uniformizer is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix Metric Filter NumberField Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Mv" => Matrix (Fin n) (Fin n) Fv

/-- Every entry of an integral matrix unit is bounded by one. -/
theorem finitePlaceIntegralEntryNorm {g : Gv} (hg : g ∈ Kv) (i j : Fin n) :
    ‖g.val i j‖ ≤ 1 := by
  change g ∈ integralSubgroup n (Place.fin v).subring at hg
  rw [integralSubgroup_eq_matrix_units, Submonoid.mem_units_iff] at hg
  exact Local.mem_integers.mp (hg.1 i j)

/-- Entrywise bounds are multiplicative for a matrix product over the
ultrametric completion, with no factor depending on the rank. -/
theorem finitePlace_norm_matrixMul_entry_le
    {I J L : Type*} [Fintype J] {A : Matrix I J Fv} {B : Matrix J L Fv}
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : ∀ i j, ‖A i j‖ ≤ r) (hB : ∀ j k, ‖B j k‖ ≤ s)
    (i : I) (k : L) :
    ‖(A * B) i k‖ ≤ r * s := by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs)
    (fun j _ => by rw [norm_mul]; exact mul_le_mul (hA i j) (hB j k) (norm_nonneg _) hr)

private theorem mul_sub_one_matrix (g h : Gv) :
    (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) := by
  rw [Units.val_mul, sub_mul, one_mul]
  abel

private theorem inv_sub_one_matrix (g : Gv) :
    g⁻¹.val - 1 = -(g⁻¹.val * (g.val - 1)) := by
  rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_sub]

/-- The principal congruence subgroup at a positive entrywise radius.
The discrete-depth kernel `reduceIntegralGroupAtDepth` in
Shintani/Congruence/Norm uses the integral subgroup and an integer depth;
this version works in the ambient group with an arbitrary positive radius. -/
def finitePlacePrincipalCongruence {r : ℝ} (hr : 0 < r) : OpenSubgroup Gv := by
  let H : Subgroup Gv :=
    { carrier := {g | g ∈ Kv ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ r}
      one_mem' := ⟨(finitePlaceIntegralSubgroup n v).one_mem, fun _ _ => by simpa using hr.le⟩
      mul_mem' := by
        rintro g h ⟨hg, hga⟩ ⟨hh, hha⟩
        refine ⟨(finitePlaceIntegralSubgroup n v).mul_mem hg hh, fun i j => ?_⟩
        rw [mul_sub_one_matrix, Matrix.add_apply]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans
        exact max_le ((finitePlace_norm_matrixMul_entry_le v hr.le zero_le_one hga
          (finitePlaceIntegralEntryNorm v hh) i j).trans (by rw [mul_one])) (hha i j)
      inv_mem' := by
        rintro g ⟨hg, hga⟩
        have hi := (finitePlaceIntegralSubgroup n v).inv_mem hg
        refine ⟨hi, fun i j => ?_⟩
        rw [inv_sub_one_matrix, Matrix.neg_apply, norm_neg]
        exact (finitePlace_norm_matrixMul_entry_le v zero_le_one hr.le
          (finitePlaceIntegralEntryNorm v hi) hga i j).trans (by rw [one_mul]) }
  refine ⟨H, ?_⟩
  have hset : (H : Set Gv) = (Kv : Set Gv) ∩ ⋂ i : Fin n, ⋂ j : Fin n,
      (fun g : Gv => (g.val - 1) i j) ⁻¹' closedBall (0 : Fv) r := by
    ext g
    simp [H, dist_zero_right]
  change IsOpen (H : Set Gv)
  rw [hset]
  refine (finitePlaceIntegralSubgroup_isOpen n v).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  apply (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage
  have hv : Continuous (fun g : Gv => (g.val : Mv)) := Units.continuous_val
  have he : Continuous (fun M : Mv => M i j) := (continuous_apply j).comp (continuous_apply i)
  exact (he.comp hv).sub continuous_const

@[simp] theorem mem_finitePlacePrincipalCongruence {r : ℝ} (hr : 0 < r) (g : Gv) :
    g ∈ finitePlacePrincipalCongruence v hr ↔ g ∈ Kv ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ r :=
  Iff.rfl

/-- An entrywise level is compact in the actual group. -/
theorem finitePlacePrincipalCongruence_isCompact {r : ℝ} (hr : 0 < r) :
    IsCompact (finitePlacePrincipalCongruence (n := n) v hr : Set Gv) := by
  let J := finitePlacePrincipalCongruence (n := n) v hr
  exact (finitePlaceIntegralSubgroup_isCompact n v).of_isClosed_subset
    (J.toSubgroup.isClosed_of_isOpen J.isOpen)
    (fun g hg => ((mem_finitePlacePrincipalCongruence v hr g).1 hg).1)

/-- Principal congruence levels of radius below one are cofinal at the
identity in the actual matrix-unit topology. -/
theorem exists_finitePlacePrincipalCongruence_subset {S : Set Gv} (hS : S ∈ 𝓝 1) :
    ∃ (r : ℝ) (hr : 0 < r), r < 1 ∧ (finitePlacePrincipalCongruence (n := n) v hr : Set Gv) ⊆ S := by
  let f : Gv → Fin n → Fin n → Fv := fun g => g.val
  have hf : IsEmbedding f := generalLinearGroup_val_isEmbedding (F := Fv) n
  rw [hf.isInducing.nhds_eq_comap, Filter.mem_comap] at hS
  obtain ⟨T, hT, hsub⟩ := hS
  obtain ⟨d, hd, hdSub⟩ := Metric.mem_nhds_iff.1 hT
  let r : ℝ := min (d / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  refine ⟨r, hr, (min_le_right _ _).trans_lt (by norm_num), fun g hg => ?_⟩
  apply hsub
  apply hdSub
  change dist (f g) (f 1) < d
  refine (dist_pi_lt_iff hd).2 fun i => (dist_pi_lt_iff hd).2 fun j => ?_
  change dist (g.val i j) ((1 : Mv) i j) < d
  rw [dist_eq_norm]
  exact (((mem_finitePlacePrincipalCongruence v hr g).1 hg).2 i j).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hd))


/-- Principal congruence is stable under conjugation by the integer group. -/
theorem finitePlacePrincipalCongruence_conj {r : ℝ} (hr : 0 < r)
    {k g : Gv} (hk : k ∈ Kv) (hg : g ∈ finitePlacePrincipalCongruence v hr) :
    k * g * k⁻¹ ∈ finitePlacePrincipalCongruence v hr := by
  obtain ⟨hgK, hgr⟩ := (mem_finitePlacePrincipalCongruence v hr g).1 hg
  have hki := (finitePlaceIntegralSubgroup n v).inv_mem hk
  refine (mem_finitePlacePrincipalCongruence v hr _).2
    ⟨(finitePlaceIntegralSubgroup n v).mul_mem
      ((finitePlaceIntegralSubgroup n v).mul_mem hk hgK) hki, fun i j => ?_⟩
  have hprod (i j : Fin n) : ‖(k.val * (g.val - 1)) i j‖ ≤ r :=
    (finitePlace_norm_matrixMul_entry_le v zero_le_one hr.le
      (finitePlaceIntegralEntryNorm v hk) hgr i j).trans (by rw [one_mul])
  have hEq : (k * g * k⁻¹).val - 1 = (k.val * (g.val - 1)) * k⁻¹.val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, mul_one, sub_mul, k.mul_inv]
  rw [hEq]
  exact (finitePlace_norm_matrixMul_entry_le v hr.le zero_le_one
    hprod (finitePlaceIntegralEntryNorm v hki) i j).trans (by rw [mul_one])

end TruthMines.Core.NumberTheory.Automorphic
