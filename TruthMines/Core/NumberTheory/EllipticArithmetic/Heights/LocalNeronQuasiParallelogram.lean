module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
import Mathlib.Tactic.LinearCombination

/-!
# The exact local Néron quasi-parallelogram law

The genuine symmetric pair map intertwines two applications of the
quadratic addition–subtraction lift with homogeneous doubling in each
argument. Uniform radius bounds connect its normalized even and odd
orbits, giving the exact logarithmic correction of Silverman C.18.1(iii′).
-/

@[expose] public section

set_option autoImplicit false

open Filter WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.TateKummer
open scoped Classical Matrix Topology

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

variable {K : Type*} [Field K]

private def pairRep (X Y : Fin 2 → K) : Fin 3 → K :=
  ![X 0 * Y 0, X 0 * Y 1 + X 1 * Y 0, X 1 * Y 1]

private theorem addSubEval_square (W : WeierstrassCurve K) (X Y : Fin 2 → K) :
    addSubEval W (addSubEval W (pairRep X Y)) =
      pairRep (duplicationLift W X) (duplicationLift W Y) := by
  ext i : 1
  fin_cases i <;> simp [addSubEval, pairRep, duplicationLift_eq, WeierstrassCurve.addSubMap]
  · linear_combination
      (X 1 * Y 1 * (X 0 * Y 1 - X 1 * Y 0) ^ 2 * (X 0 * Y 0)) * W.b_relation
  · linear_combination
      (X 1 * Y 1 * (X 0 * Y 1 - X 1 * Y 0) ^ 2 * (X 0 * Y 1 + X 1 * Y 0)) *
        W.b_relation
  · linear_combination
      (X 1 * Y 1 * (X 0 * Y 1 - X 1 * Y 0) ^ 2 * (X 1 * Y 1)) * W.b_relation

private theorem addSubEval_smul (W : WeierstrassCurve K) (a : K) (Z : Fin 3 → K) :
    addSubEval W (a • Z) = a ^ 2 • addSubEval W Z := by
  ext i : 1
  fin_cases i <;> simp [addSubEval, WeierstrassCurve.addSubMap] <;> ring

private theorem pairRep_comm (X Y : Fin 2 → K) : pairRep X Y = pairRep Y X := by
  ext i : 1
  fin_cases i <;> simp [pairRep] <;> ring

private theorem radius_pairRep (v : AbsoluteValue K ℝ) (X Y : Fin 2 → K) :
    radius v X * radius v Y ≤ 2 * radius v (pairRep X Y) ∧
      radius v (pairRep X Y) ≤ 2 * (radius v X * radius v Y) := by
  have hsup (i : Fin 3) (U V : Fin 2 → K) :
      v (pairRep U V i) ≤ radius v (pairRep U V) := by
    unfold radius
    exact Finite.le_ciSup (fun j : Fin 3 ↦ v (pairRep U V j)) i
  have hc (U V : Fin 2 → K) (hV : v (V 0) ≤ v (V 1)) :
      v (U 0) * v (V 1) ≤ 2 * radius v (pairRep U V) := by
    have h₂ : v (U 1) * v (V 1) ≤ radius v (pairRep U V) := by
      simpa [pairRep, v.map_mul] using hsup 2 U V
    have h₁ : v (U 0 * V 1 + U 1 * V 0) ≤ radius v (pairRep U V) := by
      simpa [pairRep] using hsup 1 U V
    have hProd : v (U 1) * v (V 0) ≤ v (U 1) * v (V 1) :=
      mul_le_mul_of_nonneg_left hV (v.nonneg _)
    have hSum : v (U 0) * v (V 1) ≤
        v (U 0 * V 1 + U 1 * V 0) + v (U 1) * v (V 0) := by
      rw [← v.map_mul, ← v.map_mul]
      have he := v.add_le (U 0 * V 1 + U 1 * V 0) (-(U 1 * V 0))
      simpa only [add_neg_cancel_right, v.map_neg] using he
    linarith
  have hLow : radius v X * radius v Y ≤ 2 * radius v (pairRep X Y) := by
    rw [radius_fin_two, radius_fin_two]
    by_cases hX : v (X 1) ≤ v (X 0) <;> by_cases hY : v (Y 1) ≤ v (Y 0)
    · rw [max_eq_left hX, max_eq_left hY]
      have h := hsup 0 X Y
      change v (X 0 * Y 0) ≤ radius v (pairRep X Y) at h
      have h₀ := (v.nonneg (X 0 * Y 0)).trans h
      rw [v.map_mul] at h
      linarith
    · rw [max_eq_left hX, max_eq_right (le_of_not_ge hY)]
      exact hc X Y (le_of_not_ge hY)
    · rw [max_eq_right (le_of_not_ge hX), max_eq_left hY, mul_comm, pairRep_comm]
      exact hc Y X (le_of_not_ge hX)
    · rw [max_eq_right (le_of_not_ge hX), max_eq_right (le_of_not_ge hY)]
      have h := hsup 2 X Y
      change v (X 1 * Y 1) ≤ radius v (pairRep X Y) at h
      have h₀ := (v.nonneg (X 1 * Y 1)).trans h
      rw [v.map_mul] at h
      linarith
  refine ⟨hLow, ?_⟩
  have hUpper (i j : Fin 2) : v (X i) * v (Y j) ≤ radius v X * radius v Y := by
    apply mul_le_mul
    · exact Finite.le_ciSup (fun j : Fin 2 ↦ v (X j)) i
    · exact Finite.le_ciSup (fun i : Fin 2 ↦ v (Y i)) j
    · exact v.nonneg _
    · exact (v.nonneg (X 0)).trans (Finite.le_ciSup (fun j : Fin 2 ↦ v (X j)) (0 : Fin 2))
  have hNonneg := (v.nonneg (X 0 * Y 0)).trans (by simpa [v.map_mul] using hUpper 0 0)
  refine ciSup_le (fun i ↦ ?_)
  fin_cases i
  · change v (X 0 * Y 0) ≤ 2 * (radius v X * radius v Y)
    rw [v.map_mul]
    linarith [hUpper 0 0]
  · change v (X 0 * Y 1 + X 1 * Y 0) ≤ 2 * (radius v X * radius v Y)
    have h := v.add_le (X 0 * Y 1) (X 1 * Y 0)
    simp only [v.map_mul] at h
    linarith [hUpper 0 1, hUpper 1 0]
  · change v (X 1 * Y 1) ≤ 2 * (radius v X * radius v Y)
    rw [v.map_mul]
    linarith [hUpper 1 1]

private theorem iterate_addSubEval_even (W : WeierstrassCurve K) (n : ℕ) (X Y : Fin 2 → K) :
    (addSubEval W)^[2 * n] (pairRep X Y) =
      pairRep ((duplicationLift W)^[n] X) ((duplicationLift W)^[n] Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply, ih]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      addSubEval_square W ((duplicationLift W)^[n] X) ((duplicationLift W)^[n] Y)

private theorem pairRep_eq_sym2x (W : WeierstrassCurve K) (P Q : W.toAffine.Point) :
    pairRep P.xRep Q.xRep = P.sym2x Q := by
  rw [Affine.Point.sym2x_eq]
  rfl

private theorem xRep_one_eq_one (W : WeierstrassCurve K) {P : W.toAffine.Point} (hP : P ≠ 0) :
    P.xRep 1 = 1 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some => rfl

private theorem addSubEval_exact_some (W : WeierstrassCurve K) [DecidableEq K]
    {x y z w : K} (hP : W.toAffine.Nonsingular x y) (hQ : W.toAffine.Nonsingular z w)
    (hAdd : Affine.Point.some x y hP + Affine.Point.some z w hQ ≠ 0)
    (hSub : Affine.Point.some x y hP - Affine.Point.some z w hQ ≠ 0) :
    let P := Affine.Point.some x y hP
    let Q := Affine.Point.some z w hQ
    (x - z) ≠ 0 ∧
      addSubEval W (pairRep P.xRep Q.xRep) =
        (x - z) ^ 2 • pairRep (P + Q).xRep (P - Q).xRep := by
  let P := Affine.Point.some x y hP
  let Q := Affine.Point.some z w hQ
  change (x - z) ≠ 0 ∧
    addSubEval W (pairRep P.xRep Q.xRep) =
      (x - z) ^ 2 • pairRep (P + Q).xRep (P - Q).xRep
  rw [pairRep_eq_sym2x, pairRep_eq_sym2x]
  obtain ⟨a, ha, he⟩ := P.sym2x_add_sub_eq_addSubMap_sym2x Q
  have hc : (addSubEval W (P.sym2x Q)) 2 = (x - z) ^ 2 :=
    congrFun (Affine.Point.addSubMap_sym2x_some_some hP hQ) (2 : Fin 3)
  have hs : ((P + Q).sym2x (P - Q)) 2 = 1 := by
    rw [← pairRep_eq_sym2x]
    change (P + Q).xRep 1 * (P - Q).xRep 1 = 1
    rw [xRep_one_eq_one W hAdd, xRep_one_eq_one W hSub, mul_one]
  have hsc := congrFun he (2 : Fin 3)
  change a * ((P + Q).sym2x (P - Q)) 2 = (addSubEval W (P.sym2x Q)) 2 at hsc
  rw [hs, hc, mul_one] at hsc
  exact ⟨fun h ↦ ha (hsc.trans (by simp [h])), hsc ▸ he.symm⟩

private theorem iterate_duplicationLift_eq_smul {W : WeierstrassCurve K} [DecidableEq K]
    (P : W.toAffine.Point) (n : ℕ) :
    ∃ a : K, a ≠ 0 ∧ (duplicationLift W)^[n] P.xRep = a • ((2 ^ n : ℕ) • P).xRep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, haEq⟩ := ih
    obtain ⟨b, hb, hbEq⟩ := duplicationLift_eq_smul_xRep ((2 ^ n : ℕ) • P)
    refine ⟨a ^ 4 * b, mul_ne_zero (pow_ne_zero 4 ha) hb, ?_⟩
    rw [Function.iterate_succ_apply', haEq, duplicationLift_smul, hbEq, smul_smul]
    rw [show ((2 : ℕ) • ((2 ^ n : ℕ) • P)) = (2 ^ (n + 1) : ℕ) • P by
      rw [smul_smul, pow_succ']]

private def orbitFactor (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n

private def orbitLog (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (n : ℕ) : ℝ := orbitFactor n * Real.log (radius v ((duplicationLift W)^[n] P.xRep))

private theorem orbitLog_tendsto (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P : W.toAffine.Point) :
    Tendsto (orbitLog v W P) atTop (𝓝 (2 * localNumberFieldNeronTateHeight v W P)) := by
  have hStep (n : ℕ) :
      orbitLog v W P (n + 1) = orbitLog v W P n + localTateSeriesTerm v W P n := by
    have hRep := iterate_duplicationLift_eq_smul P n
    have hRatio := logDuplicationRatio_eq_of_scaled_representative v W ((2 ^ n : ℕ) • P) hRep
    simp only [orbitLog, orbitFactor, localTateSeriesTerm, hRatio,
      Function.iterate_succ_apply', pow_succ]
    ring
  have hSum (n : ℕ) : orbitLog v W P n =
      Real.log (radius v P.xRep) + ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j := by
    induction n with
    | zero => simp [orbitLog, orbitFactor]
    | succ n ih => rw [hStep, ih, Finset.sum_range_succ, add_assoc]
  change Tendsto (fun n ↦ orbitLog v W P n) atTop (𝓝 (2 * localNumberFieldNeronTateHeight v W P))
  simp_rw [hSum]
  have hLimit := (summable_localTateSeriesTerm v W P).hasSum.tendsto_sum_nat
  have hc : Tendsto (fun _ : ℕ ↦ Real.log (radius v P.xRep)) atTop
      (𝓝 (Real.log (radius v P.xRep))) := tendsto_const_nhds
  have hEq : 2 * localNumberFieldNeronTateHeight v W P =
      Real.log (radius v P.xRep) + ∑' j, localTateSeriesTerm v W P j := by
    unfold localNumberFieldNeronTateHeight
    change (2 : ℝ) * ((1 / 2 : ℝ) * (Real.log (radius v P.xRep) +
      ∑' j, localTateSeriesTerm v W P j)) = _
    ring
  rw [hEq]
  exact hc.add hLimit

private theorem iterate_duplicationLift_xRep_ne_zero (W : WeierstrassCurve K) (P : W.toAffine.Point) (n : ℕ) :
    (duplicationLift W)^[n] P.xRep ≠ 0 := by
  obtain ⟨a, ha, he⟩ := iterate_duplicationLift_eq_smul P n
  rw [he]
  exact smul_ne_zero ha ((2 ^ n : ℕ) • P).xRep_ne_zero

private theorem bound_log_pair_difference (v : AbsoluteValue K ℝ) {X Y : Fin 2 → K}
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    |Real.log (radius v (pairRep X Y)) - (Real.log (radius v X) + Real.log (radius v Y))| ≤
      Real.log 2 := by
  have hXp := radius_pos v hX
  have hYp := radius_pos v hY
  have hXY := mul_pos hXp hYp
  obtain ⟨hlo, hhi⟩ := radius_pairRep v X Y
  have hSp : 0 < radius v (pairRep X Y) := by linarith [hXY.trans_le hlo]
  have hlo' := Real.log_le_log hXY hlo
  have hhi' := Real.log_le_log hSp hhi
  rw [Real.log_mul hXp.ne' hYp.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hSp.ne'] at hlo'
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXY.ne', Real.log_mul hXp.ne' hYp.ne'] at hhi'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem iterate_addSubEval_smul (W : WeierstrassCurve K) (a : K) (Z : Fin 3 → K) (n : ℕ) :
    (addSubEval W)^[n] (a • Z) = a ^ (2 ^ n) • (addSubEval W)^[n] Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ n Z, ih, addSubEval_smul,
      ← pow_mul, pow_succ]

private theorem scaled_error_tendsto_zero {g : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, |g n| ≤ C) :
    Tendsto (fun n ↦ orbitFactor n * g n) atTop (𝓝 0) := by
  have hp : Tendsto orbitFactor atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun n ↦ orbitFactor n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const C
  refine Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)
  filter_upwards [hu.eventually (Iio_mem_nhds hε)] with n hn
  have hNonneg : 0 ≤ orbitFactor n := by unfold orbitFactor; positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hNonneg]
  exact (mul_le_mul_of_nonneg_left (hC n) hNonneg).trans_lt hn

private def pairEvenLog (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) (n : ℕ) : ℝ :=
  orbitFactor n * Real.log (radius v
    ((addSubEval W)^[2 * n] (pairRep P.xRep Q.xRep)))

private theorem pairEvenLog_tendsto (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P Q : W.toAffine.Point) :
    Tendsto (pairEvenLog v W P Q) atTop
      (𝓝 (2 * localNumberFieldNeronTateHeight v W P + 2 * localNumberFieldNeronTateHeight v W Q)) := by
  let e (n : ℕ) := Real.log (radius v
    (pairRep ((duplicationLift W)^[n] P.xRep) ((duplicationLift W)^[n] Q.xRep))) -
      (Real.log (radius v ((duplicationLift W)^[n] P.xRep)) +
        Real.log (radius v ((duplicationLift W)^[n] Q.xRep)))
  have he : Tendsto (fun n ↦ orbitFactor n * e n) atTop (𝓝 0) :=
    scaled_error_tendsto_zero (fun n ↦
      bound_log_pair_difference v (iterate_duplicationLift_xRep_ne_zero W P n)
        (iterate_duplicationLift_xRep_ne_zero W Q n))
  have hEq : pairEvenLog v W P Q = fun n ↦
      (orbitLog v W P n + orbitLog v W Q n) + orbitFactor n * e n := by
    funext n
    unfold pairEvenLog orbitLog e
    rw [iterate_addSubEval_even]
    ring
  rw [hEq]
  simpa only [add_zero] using ((orbitLog_tendsto v W P).add (orbitLog_tendsto v W Q)).add he

private theorem radius_pairRep_pos (v : AbsoluteValue K ℝ) {X Y : Fin 2 → K}
    (hX : X ≠ 0) (hY : Y ≠ 0) : 0 < radius v (pairRep X Y) := by
  have hp := mul_pos (radius_pos v hX) (radius_pos v hY)
  have h := (radius_pairRep v X Y).1
  linarith

private def pairOddLog (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) (n : ℕ) : ℝ :=
  orbitFactor n * Real.log (radius v
    (addSubEval W ((addSubEval W)^[2 * n] (pairRep P.xRep Q.xRep))))

private theorem log_addSubEval_error_le (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    {C : ℝ} (hC : 0 < C) {Z : Fin 3 → K} (hZ : Z ≠ 0)
    (hlo : radius v Z ^ 2 / C ≤ radius v (addSubEval W Z))
    (hhi : radius v (addSubEval W Z) ≤ C * radius v Z ^ 2) :
    |Real.log (radius v (addSubEval W Z)) - 2 * Real.log (radius v Z)| ≤ Real.log C := by
  have hr := radius_pos v hZ
  have hquot : 0 < radius v Z ^ 2 / C := div_pos (pow_pos hr 2) hC
  have hlo' := Real.log_le_log hquot hlo
  have hhi' := Real.log_le_log (hquot.trans_le hlo) hhi
  rw [Real.log_div (pow_ne_zero 2 hr.ne') hC.ne', Real.log_pow] at hlo'
  rw [Real.log_mul hC.ne' (pow_ne_zero 2 hr.ne'), Real.log_pow] at hhi'
  norm_num at hlo' hhi'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pairOddLog_tendsto (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P Q : W.toAffine.Point) :
    Tendsto (pairOddLog v W P Q) atTop
      (𝓝 (2 * (2 * localNumberFieldNeronTateHeight v W P + 2 * localNumberFieldNeronTateHeight v W Q))) := by
  obtain ⟨C, hC, hB⟩ := radius_addSubEval_bounded v W
  let Z (n : ℕ) := (addSubEval W)^[2 * n] (pairRep P.xRep Q.xRep)
  let e (n : ℕ) := Real.log (radius v (addSubEval W (Z n))) - 2 * Real.log (radius v (Z n))
  have hNZ (n : ℕ) : Z n ≠ 0 := by
    have hPos : 0 < radius v (Z n) := by
      unfold Z
      rw [iterate_addSubEval_even]
      exact radius_pairRep_pos v (iterate_duplicationLift_xRep_ne_zero W P n)
        (iterate_duplicationLift_xRep_ne_zero W Q n)
    intro hZ
    rw [hZ] at hPos
    simp [radius] at hPos
  have he : Tendsto (fun n ↦ orbitFactor n * e n) atTop (𝓝 0) :=
    scaled_error_tendsto_zero (fun n ↦ log_addSubEval_error_le v W (zero_lt_one.trans_le hC)
      (hNZ n) (hB (Z n) (hNZ n)).1 (hB (Z n) (hNZ n)).2)
  have hEq : pairOddLog v W P Q = fun n ↦
      2 * pairEvenLog v W P Q n + orbitFactor n * e n := by
    funext n
    unfold pairOddLog pairEvenLog e Z
    ring
  rw [hEq]
  simpa only [add_zero] using ((pairEvenLog_tendsto v W P Q).const_mul 2).add he

private theorem localNeronHeight_quasiParallelogram_affine
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    {x y z w : K} (hP : W.toAffine.Nonsingular x y) (hQ : W.toAffine.Nonsingular z w)
    (hAdd : Affine.Point.some x y hP + Affine.Point.some z w hQ ≠ 0)
    (hSub : Affine.Point.some x y hP - Affine.Point.some z w hQ ≠ 0) :
    let P := Affine.Point.some x y hP
    let Q := Affine.Point.some z w hQ
    localNeronHeight v W ⟨P + Q, hAdd⟩ + localNeronHeight v W ⟨P - Q, hSub⟩ =
      2 * localNeronHeight v W ⟨P, by simp [P]⟩ + 2 * localNeronHeight v W ⟨Q, by simp [Q]⟩ -
        Real.log (v (x - z)) + Real.log (v W.Δ) / 6 := by
  let P := Affine.Point.some x y hP
  let Q := Affine.Point.some z w hQ
  let L := localNumberFieldNeronTateHeight v W
  obtain ⟨hd, hInit⟩ := addSubEval_exact_some W hP hQ hAdd hSub
  change addSubEval W (pairRep P.xRep Q.xRep) =
    (x - z) ^ 2 • pairRep (P + Q).xRep (P - Q).xRep at hInit
  have hScale (n : ℕ) : pairOddLog v W P Q n =
      2 * Real.log (v (x - z)) + pairEvenLog v W (P + Q) (P - Q) n := by
    let Z := pairRep (P + Q).xRep (P - Q).xRep
    have hC : (x - z) ^ 2 ≠ 0 := pow_ne_zero _ hd
    have hPos : 0 < radius v ((addSubEval W)^[2 * n] Z) := by
      dsimp [Z]
      rw [iterate_addSubEval_even]
      exact radius_pairRep_pos v (iterate_duplicationLift_xRep_ne_zero W (P + Q) n)
        (iterate_duplicationLift_xRep_ne_zero W (P - Q) n)
    have hPow : ((2 ^ (2 * n) : ℕ) : ℝ) = (4 : ℝ) ^ n := by
      rw [pow_mul, Nat.cast_pow]
      norm_num
    have hTerm : Real.log (v ((x - z) ^ 2)) = 2 * Real.log (v (x - z)) := by
      simp only [v.map_pow, Real.log_pow, Nat.cast_ofNat]
    have hFactor : orbitFactor n * (4 : ℝ) ^ n = 1 := by
      rw [orbitFactor, ← mul_pow]
      norm_num
    have hIter :
        addSubEval W ((addSubEval W)^[2 * n] (pairRep P.xRep Q.xRep)) =
          (addSubEval W)^[2 * n] (addSubEval W (pairRep P.xRep Q.xRep)) := by
      exact (Function.iterate_succ_apply' (addSubEval W) (2 * n) (pairRep P.xRep Q.xRep)).symm.trans
        (Function.iterate_succ_apply (addSubEval W) (2 * n) (pairRep P.xRep Q.xRep))
    unfold pairOddLog pairEvenLog
    rw [hIter, hInit, iterate_addSubEval_smul, radius_smul,
      Real.log_mul (v.ne_zero_iff.mpr (pow_ne_zero _ hC)) hPos.ne']
    have hLogPower : Real.log (v (((x - z) ^ 2) ^ (2 ^ (2 * n) : ℕ))) =
        (4 : ℝ) ^ n * (2 * Real.log (v (x - z))) := by
      rw [v.map_pow ((x - z) ^ 2) (2 ^ (2 * n) : ℕ), Real.log_pow, hPow, hTerm]
    rw [hLogPower, mul_add, ← mul_assoc, hFactor, one_mul]
  have ht₁ := pairOddLog_tendsto v W P Q
  have ht₂ : Tendsto (pairOddLog v W P Q) atTop
      (𝓝 (2 * Real.log (v (x - z)) + (2 * L (P + Q) + 2 * L (P - Q)))) := by
    dsimp [L]
    refine ((pairEvenLog_tendsto v W (P + Q) (P - Q)).const_add
      (2 * Real.log (v (x - z)))).congr' (Eventually.of_forall fun n ↦ (hScale n).symm)
  have he := tendsto_nhds_unique ht₁ ht₂
  change 2 * (2 * L P + 2 * L Q) = 2 * Real.log (v (x - z)) +
    (2 * L (P + Q) + 2 * L (P - Q)) at he
  change (L (P + Q) - Real.log (v W.Δ) / 12) +
      (L (P - Q) - Real.log (v W.Δ) / 12) =
    2 * (L P - Real.log (v W.Δ) / 12) + 2 * (L Q - Real.log (v W.Δ) / 12) -
      Real.log (v (x - z)) + Real.log (v W.Δ) / 6
  linarith

/-- The exact local quasi-parallelogram law in Silverman, *The Arithmetic
of Elliptic Curves*, C.18, Proposition 18.1(iii′). The sign convention is
the real logarithm of the absolute value, i.e. minus Silverman's valuation.
All points are the genuine Weierstrass points. -/
theorem localNeronHeight_quasiParallelogram
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq K]
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hAdd : P + Q ≠ 0) (hSub : P - Q ≠ 0) :
    localNeronHeight v W ⟨P + Q, hAdd⟩ + localNeronHeight v W ⟨P - Q, hSub⟩ =
      2 * localNeronHeight v W ⟨P, hP⟩ + 2 * localNeronHeight v W ⟨Q, hQ⟩ -
        Real.log (v (P.xRep 0 - Q.xRep 0)) + Real.log (v W.Δ) / 6 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hP' =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z w hQ' => exact localNeronHeight_quasiParallelogram_affine v W hP' hQ' hAdd hSub

end TruthMines.Core.NumberTheory.EllipticArithmetic

end

end
