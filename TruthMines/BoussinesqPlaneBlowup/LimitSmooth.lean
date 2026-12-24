import TruthMines.BoussinesqPlaneBlowup.LimitSlice

/-!
# Limits of smooth vectors

A sequence of smooth vectors whose increments are summable together with all repeated derivatives
converges to a smooth vector, and the derivatives converge as well.
-/

set_option autoImplicit false

open Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]

/-- The three coordinates of a translation. -/
noncomputable def shiftCoord (i : Fin 3) : Shifts →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  else if i = 1 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem abs_shiftCoord_le (i : Fin 3) (v : Shifts) : |shiftCoord i v| ≤ ‖v‖ := by
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  fin_cases i
  · exact norm_fst_le v
  · exact (norm_fst_le v.2).trans h2
  · exact (norm_snd_le v.2).trans h2

theorem shifts_eq (v : Shifts) : v = ∑ i, shiftCoord i v • ax i := by
  rw [Fin.sum_univ_three]
  change v = v.1 • ((1, 0, 0) : Shifts) + v.2.1 • ((0, 1, 0) : Shifts) +
    v.2.2 • ((0, 0, 1) : Shifts)
  ext <;> simp

/-- The derivative of an orbit in terms of the coordinate derivatives. -/
theorem fderiv_orb_eq {x : B} (hx : IsSmooth x) (v : Shifts) : fderiv ℝ (orb x) v =
    ∑ i, ContinuousLinearMap.smulRightL ℝ Shifts B (shiftCoord i) (orb (dir (ax i) x) v) := by
  refine ContinuousLinearMap.ext fun e => ?_
  have h1 : ∀ e, fderiv ℝ (orb x) v e = orb (dir e x) v := fun e => by rw [hx.orb_dir]
  conv_lhs => rw [shifts_eq e, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h1]; rfl

/-- The sum of the norms of all coordinate derivatives of a given order. -/
noncomputable def dirsNorm : ℕ → B → ℝ
  | 0, x => ‖x‖
  | n + 1, x => ∑ i, dirsNorm n (dir (ax i) x)

theorem norm_iteratedFDeriv_orb_le (n : ℕ) {x : B} (hx : IsSmooth x) (v : Shifts) :
    ‖iteratedFDeriv ℝ n (orb x) v‖ ≤ dirsNorm n x := by
  induction n generalizing x with
  | zero => rw [norm_iteratedFDeriv_zero, norm_orb]; exact le_rfl
  | succ n ih =>
    refine (limit_iteratedFDeriv_succ_le
      (fun i => ContinuousLinearMap.smulRightL ℝ Shifts B (shiftCoord i)) (fun i => ?_)
      (fun i => hx.dir (ax i)) (fderiv_orb_eq hx) n v).trans
      (Finset.sum_le_sum fun i _ => ih (hx.dir (ax i)))
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖shiftCoord i w • c‖ ≤ _
    rw [norm_smul, one_mul, mul_comm]
    gcongr; exact abs_shiftCoord_le i w

theorem summable_dirsNorm {y : ℕ → B} (h : ∀ w, Summable fun j => ‖dirs w (y j)‖) (n : ℕ)
    (w : List (Fin 3)) : Summable fun j => dirsNorm n (dirs w (y j)) := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih => exact summable_sum fun i _ => ih (i :: w)

/-- **Limits of smooth vectors.** Summable increments of all repeated derivatives give a smooth
limit, and first derivatives converge. -/
theorem exists_smooth_limit [CompleteSpace B] {x : ℕ → B} (hx : ∀ j, IsSmooth (x j))
    (h : ∀ w, Summable fun j => ‖dirs w (x (j + 1) - x j)‖) :
    ∃ y, IsSmooth y ∧ Tendsto x atTop (𝓝 y) ∧
      ∀ e, Tendsto (fun j => dir e (x j)) atTop (𝓝 (dir e y)) := by
  set d : ℕ → B := fun j => x (j + 1) - x j with hd
  have hds : ∀ j, IsSmooth (d j) := fun j => (hx (j + 1)).sub (hx j)
  have hn : ∀ n, Summable fun j => dirsNorm n (d j) := fun n => summable_dirsNorm h n []
  have h0 : Summable d := .of_norm (hn 0)
  have hsum : IsSmooth (∑' j, d j) := by
    rw [IsSmooth, orb_tsum h0]
    exact contDiff_tsum (N := ⊤) hds (fun n _ => hn n)
      fun n j v _ => norm_iteratedFDeriv_orb_le n (hds j) v
  have hpart : ∀ n, x n = x 0 + ∑ j ∈ Finset.range n, d j := fun n => by
    rw [Finset.sum_range_sub]; abel
  have hb : ∀ j v, ‖fderiv ℝ (orb (d j)) v‖ ≤ dirsNorm 1 (d j) := fun j v => by
    rw [← norm_iteratedFDeriv_one]; exact norm_iteratedFDeriv_orb_le 1 (hds j) v
  have hdt : ∀ e, Summable (fun j => dir e (d j)) ∧ dir e (∑' j, d j) = ∑' j, dir e (d j) := by
    intro e
    have h1 := hasFDerivAt_tsum (hn 1) (fun j v => (hds j).hasFDerivAt v) hb (x₀ := 0)
      (by simpa only [orb_zero] using h0) 0
    have h2 : Summable fun j => fderiv ℝ (orb (d j)) 0 := .of_norm_bounded (hn 1) fun j => hb j 0
    refine ⟨(ContinuousLinearMap.apply ℝ B e).summable h2, ?_⟩
    rw [dir_eq (by rw [orb_tsum h0]; exact h1)]
    exact (ContinuousLinearMap.apply ℝ B e).map_tsum h2
  refine ⟨x 0 + ∑' j, d j, (hx 0).add hsum, ?_, fun e => ?_⟩
  · refine (tendsto_const_nhds.add h0.hasSum.tendsto_sum_nat).congr fun n => (hpart n).symm
  · have h3 : ∀ n, dir e (x n) = dir e (x 0) + ∑ j ∈ Finset.range n, dir e (d j) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← dir_add (hx n) (hds n)]
        exact congrArg (dir e) (add_sub_cancel (x n) (x (n + 1))).symm
    rw [dir_add (hx 0) hsum, (hdt e).2]
    exact (tendsto_const_nhds.add (hdt e).1.hasSum.tendsto_sum_nat).congr fun n => (h3 n).symm

end TruthMines.BoussinesqPlaneBlowup
