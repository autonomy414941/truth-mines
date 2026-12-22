module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.Force
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Existence and uniqueness of the genuine finite Wilson link ODE

An ambient Lipschitz cutoff yields solutions; orthonormality and the
determinant are preserved by the left logarithmic evolution, so that
the auxiliary cutoff equals the true force throughout each trajectory.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

open Matrix Set Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology

noncomputable section

open Set Metric
open scoped NNReal

private def flowCutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) (x : E) : ℝ :=
  max 0 (min 1 ((R : ℝ) + 1 - ‖x‖))

private theorem flowCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) (x : E) :
    0 ≤ flowCutoff R x := le_max_left _ _

private theorem flowCutoff_le_one {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) (x : E) :
    flowCutoff R x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

private theorem flowCutoff_eq_one {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) {x : E}
    (hx : ‖x‖ ≤ (R : ℝ)) : flowCutoff R x = 1 := by
  have h : (1 : ℝ) ≤ (R : ℝ) + 1 - ‖x‖ := by linarith
  simp [flowCutoff, min_eq_left h]

private theorem flowCutoff_eq_zero {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) {x : E}
    (hx : (R : ℝ) + 1 ≤ ‖x‖) : flowCutoff R x = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

private theorem flowCutoff_lipschitz {E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) :
    LipschitzWith 1 (flowCutoff (E := E) R) := by
  have h : LipschitzWith 1 (fun x : E => (R : ℝ) + 1 - ‖x‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, norm_sub_rev x y]
    have he : ((R : ℝ) + 1 - ‖x‖) - ((R : ℝ) + 1 - ‖y‖) = ‖y‖ - ‖x‖ := by ring
    rw [he]
    exact abs_norm_sub_norm_le _ _
  exact (h.const_min 1).const_max 0

private theorem cutoff_field_global_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (R K C : ℝ≥0)
    (hL : LipschitzOnWith K v (closedBall (0 : E) ((R : ℝ) + 1)))
    (hC : ∀ x ∈ closedBall (0 : E) ((R : ℝ) + 1), ‖v x‖ ≤ C) :
    (∀ x, ‖flowCutoff R x • v x‖ ≤ C) ∧
      LipschitzWith (K + C) (fun x => flowCutoff R x • v x) := by
  let ρ := flowCutoff (E := E) R
  let w (x : E) := ρ x • v x
  let B := closedBall (0 : E) ((R : ℝ) + 1)
  have hρnorm (x : E) : ‖ρ x‖ ≤ 1 := by
    change ‖flowCutoff R x‖ ≤ 1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (flowCutoff_nonneg R x)] using flowCutoff_le_one R x
  have hz {x : E} (hx : x ∉ B) : ρ x = 0 := by
    exact flowCutoff_eq_zero R (le_of_lt (lt_of_not_ge (fun h => hx (by simpa [B] using h))))
  have hwz {x : E} (hx : x ∉ B) : w x = 0 := by
    simp only [w, hz hx, zero_smul]
  have hρdist (x y : E) : ‖ρ x - ρ y‖ ≤ dist x y := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using (flowCutoff_lipschitz R).dist_le_mul x y
  have hwBound (x : E) : ‖w x‖ ≤ C := by
    by_cases hx : x ∈ B
    · change ‖ρ x • v x‖ ≤ C
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hρnorm x)).trans (hC x hx)
    · simp [hwz hx]
  have hcross (x y : E) (hx : x ∈ B) (hy : y ∉ B) :
      dist (w x) (w y) ≤ (C : ℝ) * dist x y := by
    have hh : ‖ρ x‖ ≤ dist x y := by simpa only [hz hy, sub_zero] using hρdist x y
    rw [hwz hy, dist_zero_right]
    change ‖ρ x • v x‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hC x hx) hh (norm_nonneg _) (NNReal.coe_nonneg _)
  refine ⟨hwBound, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (w x) (w y) ≤ (↑(K + C) : ℝ) * dist x y
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · have hd : ‖v x - v y‖ ≤ (K : ℝ) * dist x y := by
        simpa only [← dist_eq_norm] using hL.dist_le_mul x hx y hy
      have heq : w x - w y = ρ x • (v x - v y) + (ρ x - ρ y) • v y := by
        dsimp only [w]
        module
      rw [dist_eq_norm (w x) (w y), heq]
      calc
        _ ≤ ‖ρ x • (v x - v y)‖ + ‖(ρ x - ρ y) • v y‖ := norm_add_le _ _
        _ = ‖ρ x‖ * ‖v x - v y‖ + ‖ρ x - ρ y‖ * ‖v y‖ := by simp only [norm_smul]
        _ ≤ (K : ℝ) * dist x y + (C : ℝ) * dist x y :=
          add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hρnorm x)).trans hd)
            ((mul_comm _ _).le.trans (mul_le_mul (hC y hy) (hρdist x y) (norm_nonneg _) (NNReal.coe_nonneg _)))
        _ = _ := by rw [NNReal.coe_add, add_mul]
    · exact (hcross x y hx hy).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  · by_cases hy : y ∈ B
    · rw [dist_comm (w x) (w y), dist_comm x y]
      exact (hcross y x hy hx).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
    · rw [hwz hx, hwz hy, dist_self]
      positivity


private theorem hasLipschitzFlow_on_timeBox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) (K C T r : ℝ≥0) (hL : LipschitzWith K v)
    (hC : ∀ x, ‖v x‖ ≤ C) (x₀ : E) :
    ∃ F : E → ℝ → E,
      (∀ x ∈ closedBall x₀ r, F x 0 = x ∧
        ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ),
          HasDerivWithinAt (F x) (v (F x t)) (Icc (-(T : ℝ)) (T : ℝ)) t) ∧
      ∃ K' : ℝ≥0, ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ),
        LipschitzOnWith K' (F · t) (closedBall x₀ r) := by
  let t₀ : Set.Icc (-(T : ℝ)) (T : ℝ) := ⟨0, by simp⟩
  have h : IsPicardLindelof (fun _ => v) t₀ x₀ (C * T + r) r C K := by
    refine ⟨fun _ _ => hL.lipschitzOnWith, fun _ _ => continuous_const.continuousOn, ?_, ?_⟩
    · exact fun _ _ x _ => hC x
    · change (C : ℝ) * max ((T : ℝ) - 0) (0 - (-(T : ℝ))) ≤ (C : ℝ) * T + r - r
      simp
  exact h.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith


section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eval_neg_charpolyRev (Z : Matrix ι ι ℂ) (t : ℂ) :
    ((-Z).charpolyRev).eval t = (1 + t • Z).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, sub_neg_eq_add] <;> ring

private theorem hasDerivAt_det_one_add_complex_smul (Z : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • Z).det) Z.trace 0 := by
  have hx : ((-Z).charpolyRev).derivative.eval 0 = Z.trace := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  simpa only [eval_neg_charpolyRev, hx] using ((-Z).charpolyRev).hasDerivAt 0

private theorem differentiable_matrixDet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Differentiable ℝ (Matrix.det : Matrix ι ι ℂ → ℂ) := by
  have hEq : (Matrix.det : Matrix ι ι ℂ → ℂ) = fun A => ∑ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i :=
    funext Matrix.det_apply'
  rw [hEq]
  fun_prop


private theorem hasDerivAt_det_one_add_real_smul (Z : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ => (1 + t • Z).det) Z.trace 0 := by
  have h : HasDerivAt (fun t : ℂ => (1 + t • Z).det) Z.trace ((0 : ℝ) : ℂ) := by
    simpa using hasDerivAt_det_one_add_complex_smul Z
  simpa [Complex.real_smul] using h.comp_ofReal

private theorem fderiv_matrixDet_apply_mul (Z U : Matrix ι ι ℂ) :
    fderiv ℝ (fun X : Matrix ι ι ℂ => X.det) U (Z * U) = Z.trace * U.det := by
  let q (t : ℝ) := (1 + t • Z) * U
  have hq : HasDerivAt q (Z * U) 0 := by
    have heq : q = fun t : ℝ => U + t • (Z * U) := by
      funext t
      simp only [q, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [heq]
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    change HasDerivAt ((fun _ : ℝ => U i j) + fun t : ℝ => t • (Z * U) i j) ((Z * U) i j) 0
    simpa only [zero_add, one_smul, id_eq, Pi.add_apply] using
      (hasDerivAt_const (0 : ℝ) (U i j)).add ((hasDerivAt_id (0 : ℝ)).smul_const ((Z * U) i j))
  have hq0 : q 0 = U := by simp [q]
  let d := fderiv ℝ (fun X : Matrix ι ι ℂ => X.det) U
  have hDU : HasFDerivAt (fun X : Matrix ι ι ℂ => X.det) d (q 0) := by
    rw [hq0]
    exact (differentiable_matrixDet ι U).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => (q t).det) (d (Z * U)) 0 := hDU.comp_hasDerivAt 0 hq
  have ht : HasDerivAt (fun t : ℝ => (q t).det) (Z.trace * U.det) 0 := by
    simpa only [q, det_mul] using (hasDerivAt_det_one_add_real_smul Z).mul_const U.det
  exact hd.unique ht

private theorem hasDerivWithinAt_det_mul_curve
    {U : ℝ → Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ} {Z : Matrix ι ι ℂ}
    (hU : HasDerivWithinAt U (Z * U t) s t) :
    HasDerivWithinAt (fun r => (U r).det) (Z.trace * (U t).det) s t := by
  rw [← fderiv_matrixDet_apply_mul Z (U t)]
  exact (differentiable_matrixDet ι (U t)).hasFDerivAt.comp_hasDerivWithinAt t hU



omit [DecidableEq ι] in
private theorem hasDerivWithinAt_matrix_conjTranspose
    {U : ℝ → Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ} {V : Matrix ι ι ℂ}
    (hU : HasDerivWithinAt U V s t) :
    HasDerivWithinAt (fun r => (U r)ᴴ) Vᴴ s t := by
  apply hasDerivWithinAt_pi.2
  intro i
  apply hasDerivWithinAt_pi.2
  intro j
  have h : HasDerivWithinAt (fun r => U r j i) (V j i) s t :=
    hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hU j) i
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt t h

omit [DecidableEq ι] in
private theorem hasDerivWithinAt_matrix_mul
    {U V : ℝ → Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ} {U' V' : Matrix ι ι ℂ}
    (hU : HasDerivWithinAt U U' s t) (hV : HasDerivWithinAt V V' s t) :
    HasDerivWithinAt (fun r => U r * V r) (U' * V t + U t * V') s t := by
  apply hasDerivWithinAt_pi.2
  intro i
  apply hasDerivWithinAt_pi.2
  intro j
  have h1 (k : ι) : HasDerivWithinAt (fun r => U r i k) (U' i k) s t :=
    hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hU i) k
  have h2 (k : ι) : HasDerivWithinAt (fun r => V r k j) (V' k j) s t :=
    hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 hV k) j
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, Pi.mul_apply] using
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ => (h1 k).mul (h2 k))

omit [DecidableEq ι] in
private theorem hasDerivWithinAt_gram_eq_zero
    {U : ℝ → Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ} {Z : Matrix ι ι ℂ}
    (hU : HasDerivWithinAt U (Z * U t) s t) (hz : Zᴴ = -Z) :
    HasDerivWithinAt (fun r => (U r)ᴴ * U r) 0 s t := by
  simpa only [conjTranspose_mul, hz, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel] using
    hasDerivWithinAt_matrix_mul (hasDerivWithinAt_matrix_conjTranspose hU) hU

private theorem const_of_hasDerivWithinAt_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {g : ℝ → E} (hg : ∀ t ∈ s, HasDerivWithinAt g 0 s t) {r t : ℝ}
    (hr : r ∈ s) (ht : t ∈ s) : g r = g t := by
  refine hs.is_const_of_fderivWithin_eq_zero (fun x hx => (hg x hx).differentiableWithinAt)
    (fun x hx => ?_) hr ht
  simp [(hg x hx).hasFDerivWithinAt.fderivWithin (hu x hx)]

private theorem specialUnitary_preserved_by_left_log_ode
    {s : Set ℝ} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (U Z : ℝ → Matrix ι ι ℂ)
    (hU : ∀ t ∈ s, HasDerivWithinAt U (Z t * U t) s t)
    (hZ : ∀ t ∈ s, (Z t)ᴴ = -Z t ∧ (Z t).trace = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : U t₀ ∈ Matrix.specialUnitaryGroup ι ℂ) :
    ∀ t ∈ s, U t ∈ Matrix.specialUnitaryGroup ι ℂ := by
  intro t ht
  obtain ⟨hu₀, hd₀⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h₀
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change (U t)ᴴ * U t = 1
    calc
      _ = (U t₀)ᴴ * U t₀ :=
        const_of_hasDerivWithinAt_zero hs hu
          (fun r hr => hasDerivWithinAt_gram_eq_zero (hU r hr) (hZ r hr).1) ht ht₀
      _ = _ := Matrix.mem_unitaryGroup_iff'.mp hu₀
  · calc
      (U t).det = (U t₀).det :=
        const_of_hasDerivWithinAt_zero hs hu
          (fun r hr => by simpa only [(hZ r hr).2, zero_mul] using hasDerivWithinAt_det_mul_curve (hU r hr))
          ht ht₀
      _ = _ := hd₀


end


private theorem contDiff_bounds_on_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {v : E → E} (hv : ContDiff ℝ 1 v) (R : ℝ) :
    ∃ K C : ℝ≥0, LipschitzOnWith K v (closedBall (0 : E) R) ∧
      ∀ x ∈ closedBall (0 : E) R, ‖v x‖ ≤ C := by
  have hc := isCompact_closedBall (0 : E) R
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hv.continuous.continuousOn
  have hD := hv.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hD.continuousOn
  refine ⟨Real.toNNReal K, Real.toNNReal C, ?_, ?_⟩
  · apply (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x _ => hv.differentiable (by simp) x
    · intro x hx
      exact_mod_cast (hK x hx).trans (Real.le_coe_toNNReal K)
  · exact fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)

theorem unitaryMatrixConfig_norm_le_one {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (A : WilsonMatrixConfig N L)
    (hA : ∀ e, A e ∈ Matrix.unitaryGroup (Fin N) ℂ) : ‖A‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro e
  exact (Matrix.norm_le_iff zero_le_one).2 (entry_norm_bound_of_unitary (hA e))

/-- Actual solutions on every symmetric finite time interval, with Lipschitz dependence on their unitary initial data. -/
theorem exists_actualWilsonFlow_on_timeBox {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (β : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    ∃ F : WilsonMatrixConfig N L → ℝ → WilsonMatrixConfig N L,
      (∀ U : GaugeConfig N L, let A : WilsonMatrixConfig N L := fun e => (U e).1
        F A 0 = A ∧
          ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ),
            (∀ e, F A t e ∈ SUN N) ∧
              HasDerivWithinAt (F A) (wilsonFlowVectorField β (F A t))
                (Icc (-(T : ℝ)) (T : ℝ)) t) ∧
      ∃ K : ℝ≥0, ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ),
        LipschitzOnWith K (F · t) (closedBall 0 1) := by
  let v := wilsonFlowVectorField (N := N) (L := L) β
  let w (A : WilsonMatrixConfig N L) := flowCutoff 1 A • v A
  have hv : ContDiff ℝ 1 v := contDiff_wilsonFlowVectorField β
  obtain ⟨K, C, hL, hC⟩ := contDiff_bounds_on_closedBall hv 2
  have ⟨hW, hLip⟩ := cutoff_field_global_bounds v 1 K C
    (by simpa only [NNReal.coe_one, one_add_one_eq_two] using hL)
    (by simpa only [NNReal.coe_one, one_add_one_eq_two] using hC)
  obtain ⟨F, hF, K', hK'⟩ := hasLipschitzFlow_on_timeBox w (K + C) C T 1 hLip hW 0
  refine ⟨F, ?_, K', hK'⟩
  intro U
  let A : WilsonMatrixConfig N L := fun e => (U e).1
  have hu : ‖A‖ ≤ 1 :=
    unitaryMatrixConfig_norm_le_one A (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1)
  obtain ⟨h0, hd⟩ := hF A (by simpa using hu)
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have ht₀ : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := by simp
  have hG (e : Link4D L) : ∀ t ∈ Icc (-(T : ℝ)) (T : ℝ), F A t e ∈ SUN N := by
    let Z t := flowCutoff 1 (F A t) • wilsonLeftLogForce β (F A t) e
    have hd' (t) (ht : t ∈ Icc (-(T : ℝ)) (T : ℝ)) :
        HasDerivWithinAt (fun r => F A r e) (Z t * F A t e)
          (Icc (-(T : ℝ)) (T : ℝ)) t := by
      apply hasDerivWithinAt_pi.2
      intro i
      apply hasDerivWithinAt_pi.2
      intro j
      simpa only [Z, w, v, wilsonFlowVectorField, Pi.smul_apply, Matrix.smul_mul] using
        hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hd t ht) e) i) j
    have hZ (t : ℝ) : (Z t)ᴴ = -(Z t) ∧ (Z t).trace = 0 := by
      obtain ⟨h1, h2⟩ := wilsonLeftLogForce_in_LieAlgebra hN β (F A t) e
      simp [Z, conjTranspose_smul, h1, h2, smul_neg]
    apply specialUnitary_preserved_by_left_log_ode (convex_Icc _ _) (uniqueDiffOn_Icc (neg_lt_self hT'))
      (fun r => F A r e) Z hd' (fun r _ => hZ r) ht₀
    rw [h0]
    exact (U e).2
  refine ⟨h0, fun t ht => ⟨fun e => hG e t ht, ?_⟩⟩
  have htA : ‖F A t‖ ≤ 1 := unitaryMatrixConfig_norm_le_one (F A t)
    (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (hG e t ht)).1)
  apply hasDerivWithinAt_pi.2
  intro e
  apply hasDerivWithinAt_pi.2
  intro i
  apply hasDerivWithinAt_pi.2
  intro j
  simpa only [w, flowCutoff_eq_one 1 htA, one_smul, v] using
    hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hd t ht) e) i) j

theorem wilsonFlow_unique_on_timeBox {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {T : ℝ} (hT : 0 < T) {F G : ℝ → WilsonMatrixConfig N L}
    (hF : ∀ t ∈ Icc (-T) T, (∀ e, F t e ∈ SUN N) ∧
      HasDerivWithinAt F (wilsonFlowVectorField β (F t)) (Icc (-T) T) t)
    (hG : ∀ t ∈ Icc (-T) T, (∀ e, G t e ∈ SUN N) ∧
      HasDerivWithinAt G (wilsonFlowVectorField β (G t)) (Icc (-T) T) t)
    (h0 : F 0 = G 0) : EqOn F G (Icc (-T) T) := by
  let v := wilsonFlowVectorField (N := N) (L := L) β
  have hv : ContDiff ℝ 1 v := contDiff_wilsonFlowVectorField β
  obtain ⟨K, C, hL, hC⟩ := contDiff_bounds_on_closedBall hv 2
  have sub0 : Icc 0 T ⊆ Icc (-T) T :=
    fun _ ht => ⟨le_trans (by linarith) ht.1, ht.2⟩
  have sub1 : Icc (-T) 0 ⊆ Icc (-T) T :=
    fun _ ht => ⟨ht.1, le_trans ht.2 hT.le⟩
  have hcF : ContinuousOn F (Icc (-T) T) := fun t ht => (hF t ht).2.continuousWithinAt
  have hcG : ContinuousOn G (Icc (-T) T) := fun t ht => (hG t ht).2.continuousWithinAt
  have hbf (t : ℝ) (ht : t ∈ Icc (-T) T) : F t ∈ closedBall (0 : WilsonMatrixConfig N L) 2 := by
    rw [mem_closedBall, dist_zero_right]
    exact (unitaryMatrixConfig_norm_le_one _ (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp
      ((hF t ht).1 e)).1)).trans (by norm_num)
  have hbg (t : ℝ) (ht : t ∈ Icc (-T) T) : G t ∈ closedBall (0 : WilsonMatrixConfig N L) 2 := by
    rw [mem_closedBall, dist_zero_right]
    exact (unitaryMatrixConfig_norm_le_one _ (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp
      ((hG t ht).1 e)).1)).trans (by norm_num)
  have hRight : EqOn F G (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => closedBall 0 2)
      (fun _ _ => hL) (hcF.mono sub0) ?_ (fun t ht => hbf t (sub0 ⟨ht.1,ht.2.le⟩))
      (hcG.mono sub0) ?_ (fun t ht => hbg t (sub0 ⟨ht.1,ht.2.le⟩)) h0
    · intro t ht
      exact ((hF t (sub0 ⟨ht.1,ht.2.le⟩)).2.hasDerivAt
        (Icc_mem_nhds (lt_of_lt_of_le (by linarith) ht.1) ht.2)).hasDerivWithinAt
    · intro t ht
      exact ((hG t (sub0 ⟨ht.1,ht.2.le⟩)).2.hasDerivAt
        (Icc_mem_nhds (lt_of_lt_of_le (by linarith) ht.1) ht.2)).hasDerivWithinAt
  have hLeft : EqOn F G (Icc (-T) 0) := by
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => v) (s := fun _ => closedBall 0 2)
      (fun _ _ => hL) (hcF.mono sub1) ?_ (fun t ht => hbf t (sub1 ⟨ht.1.le,ht.2⟩))
      (hcG.mono sub1) ?_ (fun t ht => hbg t (sub1 ⟨ht.1.le,ht.2⟩)) h0
    · intro t ht
      exact ((hF t (sub1 ⟨ht.1.le,ht.2⟩)).2.hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_lt hT))).hasDerivWithinAt
    · intro t ht
      exact ((hG t (sub1 ⟨ht.1.le,ht.2⟩)).2.hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_lt hT))).hasDerivWithinAt
  intro t ht
  by_cases h : 0 ≤ t
  · exact hRight ⟨h, ht.2⟩
  · exact hLeft ⟨ht.1, le_of_not_ge h⟩

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
