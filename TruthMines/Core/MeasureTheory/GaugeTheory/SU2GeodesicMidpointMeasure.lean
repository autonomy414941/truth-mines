module

public import TruthMines.Core.MeasureTheory.SphereMeasure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.BalancedTubeBlockSpin
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonChessboard

/-!
# Euclidean Unit-Ball `SU(2)` Haar Integration, Geodesic-Midpoint Pushforward, and Quantitative Partition-Function & Peierls Bounds

Formalizes the classical quaternion `S³ ≅ SU(2)` normalized Haar measure representation
(H. Weyl, *The Classical Groups*, Princeton University Press, 1939, Chapter VII; B. Simon,
*Representations of Finite and Compact Groups*, AMS Graduate Studies in Mathematics **10**, 1996,
Section IX.1; M. Creutz, *Quarks, Gluons and Lattices*, Cambridge University Press, 1983,
Chapter 8, Eqs. (8.26)–(8.27)), derives from it the Euclidean unit-3-ball pushforward formula under
the geodesic square-root parametrization `Ξ = (su2OfUnitBall u)²` paired with `su2GeodesicMidpoint`
and its finite-product extension for `periodicAxisCoarseWeight` (`BalancedTubeBlockSpin.lean`), and
combines the resulting two-sided geodesic-ball Haar volume bounds (asymptotically sharp as `r → 0`)
with maximal-tree gauge fixing (`TreeGaugeFixing.lean`, after M. Creutz, *Phys. Rev. D* **15**
(1977), 1128–1136, Section II, and E. Seiler, *Lecture Notes in Physics* **159**, Springer, 1982,
Section 2.a, Lemma 2.1) and the periodic chessboard multi-slab inequality (`WilsonChessboard.lean`,
after J. Fröhlich, R. Israel, E. H. Lieb, and B. Simon, *Commun. Math. Phys.* **62** (1978),
Section 4, Theorem 4.1, and J. Glimm and A. Jaffe, *Quantum Physics*, 2nd ed., Springer, 1987,
Section 10.6) to obtain explicit `SU(2)` Wilson partition-function lower bounds and self-contained
multi-slab Peierls tail bounds:

1. **Euclidean Unit-Ball `SU(2)` Haar Measure & Product Balanced-Tube Coarse-Weight Pushforward
   (`su2UnitBallMeasure`, `sunHaar_two_eq_map_sq_su2OfUnitBall`,
   `integral_sunHaar_two_eq_unitBall_integral`,
   `transverseDetailHaar_two_eq_map_pi_sq_su2OfUnitBall`, `reconstructPeriodicAxisUnitBallCfg`,
   `periodicAxisCoarseWeight_su2GeodesicMidpoint_eq_unitBall_integral`)**:
   - The squaring map `u ↦ (su2OfUnitBall u)²` pushes the weighted Lebesgue probability measure
     `su2UnitBallMeasure` (`(4 / π²) √(1 - ‖u‖²) du` on
     `Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`) forward to the normalized Haar probability
     measure `sunHaar 2`, with `su2GeodesicMidpoint ((su2OfUnitBall u)²) = su2OfUnitBall u` and
     `1 - Re Tr ((su2OfUnitBall u)²) / 2 = 2 ‖u‖²`, and pushes the finite product measure
     `Measure.pi (fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure)` forward to
     `transverseDetailHaar 2 L μ₀ M`, reducing
     `periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V` directly to a product unit-3-ball
     integral over `reconstructPeriodicAxisUnitBallCfg μ₀ M V u`.
2. **Two-Sided Explicit `SU(2)` Geodesic-Ball Haar Volume Bounds (`sunHaar_two_defectBall_bounds`)**:
   - For every `r ∈ [0, 1]` (asymptotically sharp as `r → 0`),
     `(16 / (3 * π)) * √(1 - r²) * r³ ≤ (sunHaar 2).real { Ξ | 1 - Re Tr Ξ / 2 ≤ 2 r² } ≤
       (16 / (3 * π)) * r³`.
3. **Maximal-Tree Gauge-Fixed `SU(2)` Partition-Function Lower Bound & Self-Contained Multi-Slab
   Chessboard Peierls Tail Bound (`su2_partitionFunction_ge_of_defectBall`,
   `su2_wilsonMeasure_forall_temporalSlabDefect_ge_pow_le`)**:
   - Combining `TreeGaugeFixing.partitionFunction_eq_chordHaar_integral` on `maximalAxialCombTree L`
     (`3 |Site4D L| + 1` chord links) with unitary Frobenius plaquette telescoping and
     `sunHaar_two_defectBall_bounds` yields an explicit all-`β ≥ 0`, all-`r ∈ [0, 1]` lower bound on
     `partitionFunction 2 L β`, discharging `(partitionFunction 2 L β)⁻¹` in
     `WilsonChessboard.wilsonMeasure_forall_temporalSlabDefect_ge_pow_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ENNReal

/-! ## Section 1: Quaternion `ℝ⁴` Realization of `SU(2)` and Unit-3-Ball Haar Pushforward -/

private def quatMat (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) + Complex.I * (q 3 : ℂ), (q 2 : ℂ) + Complex.I * (q 1 : ℂ);
    -(q 2 : ℂ) + Complex.I * (q 1 : ℂ), (q 0 : ℂ) - Complex.I * (q 3 : ℂ)]

private def quatOfMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 0 1).im, (M 0 1).re, (M 0 0).im]

private def quatNormSq (q : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (q i) ^ 2

private theorem quatNormSq_eq (q : Fin 4 → ℝ) :
    quatNormSq q = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
  simp only [quatNormSq, Fin.sum_univ_four]

private theorem quatMat_mul_conjTranspose (q : Fin 4 → ℝ) :
    quatMat q * (quatMat q)ᴴ = (quatNormSq q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [quatNormSq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [sq] <;> ring

private theorem det_quatMat (q : Fin 4 → ℝ) :
    (quatMat q).det = (quatNormSq q : ℂ) := by
  rw [quatNormSq_eq, Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;> simp [sq] <;> ring

private theorem quatMat_quatOfMat_su2 (g : SUN 2) :
    quatMat (quatOfMat g.1) = g.1 := by
  rcases su2_entries_conj g with ⟨h11, h10⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatOfMat, h11, h10] <;>
    apply Complex.ext <;> simp

private theorem quatMat_mem_SUN_of_normSq_eq_one {q : Fin 4 → ℝ} (hq : quatNormSq q = 1) :
    quatMat q ∈ SUN 2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      quatMat_mul_conjTranspose, hq]
    simp
  · rw [det_quatMat, hq]
    simp

/-- Upper-hemisphere quaternion parametrization of `SU(2)` on the open Euclidean unit 3-ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`:
maps `u` with `‖u‖ < 1` to `√(1 - ‖u‖²) I₂ + i (u₀ σ₁ + u₁ σ₂ + u₂ σ₃) ∈ SUN 2`, and returns
`1` for `1 ≤ ‖u‖`. -/
noncomputable def su2OfUnitBall (u : EuclideanSpace ℝ (Fin 3)) : SUN 2 :=
  if h : ‖u‖ < 1 then
    let u₀ : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
    ⟨!![(u₀ : ℂ) + Complex.I * (u.ofLp 2 : ℂ), (u.ofLp 1 : ℂ) + Complex.I * (u.ofLp 0 : ℂ);
        -(u.ofLp 1 : ℂ) + Complex.I * (u.ofLp 0 : ℂ), (u₀ : ℂ) - Complex.I * (u.ofLp 2 : ℂ)], by
      let q : Fin 4 → ℝ := ![u₀, u.ofLp 0, u.ofLp 1, u.ofLp 2]
      change quatMat q ∈ SUN 2
      refine quatMat_mem_SUN_of_normSq_eq_one ?_
      have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      have hsum : (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 = ‖u‖ ^ 2 := by
        rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three]
      rw [quatNormSq_eq]
      change (Real.sqrt (1 - ‖u‖ ^ 2)) ^ 2 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 = 1
      rw [Real.sq_sqrt (by linarith)]
      linarith⟩
  else 1

private theorem su2OfUnitBall_val_of_lt
    {u : EuclideanSpace ℝ (Fin 3)} (h : ‖u‖ < 1) :
    (su2OfUnitBall u).1 =
      quatMat ![Real.sqrt (1 - ‖u‖ ^ 2), u.ofLp 0, u.ofLp 1, u.ofLp 2] := by
  simp [su2OfUnitBall, h, quatMat]

private theorem continuous_quatMat : Continuous quatMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 3)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 2)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 2)).neg.add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 3)))

/-- Measurability of the native quaternion unit-ball parametrization. -/
theorem measurable_su2OfUnitBall : Measurable su2OfUnitBall := by
  let B3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB3_open : IsOpen B3 := Metric.isOpen_ball
  let raw : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun u =>
    ![Real.sqrt (1 - ‖u‖ ^ 2), u.ofLp 0, u.ofLp 1, u.ofLp 2]
  have hraw0 : Continuous (fun u : EuclideanSpace ℝ (Fin 3) => Real.sqrt (1 - ‖u‖ ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))
  have hraw_cont : Continuous raw := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hraw0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hcont_on : ContinuousOn su2OfUnitBall B3 := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : B3 => (su2OfUnitBall x.1).1)
    have hpt : (fun x : B3 => (su2OfUnitBall x.1).1) =
        fun x : B3 => quatMat (raw x.1) := by
      funext ⟨u, hu⟩
      have hlt : ‖u‖ < 1 := by simpa [B3, Metric.mem_ball, dist_zero_right] using hu
      exact su2OfUnitBall_val_of_lt hlt
    rw [hpt]
    exact continuous_quatMat.comp (hraw_cont.comp continuous_subtype_val)
  refine measurable_of_isOpen fun V hV => ?_
  have hsplit : su2OfUnitBall ⁻¹' V =
      (B3 ∩ su2OfUnitBall ⁻¹' V) ∪ (B3ᶜ ∩ su2OfUnitBall ⁻¹' V) := by
    ext u
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hsplit]
  refine MeasurableSet.union (hcont_on.isOpen_inter_preimage hB3_open hV).measurableSet ?_
  by_cases h1 : (1 : SUN 2) ∈ V
  · have hcompl : B3ᶜ ∩ su2OfUnitBall ⁻¹' V = B3ᶜ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, B3,
        Metric.mem_ball, dist_zero_right, and_iff_left_iff_imp]
      intro hge
      simp [su2OfUnitBall, hge, h1]
    rw [hcompl]
    exact hB3_open.measurableSet.compl
  · have hcompl : B3ᶜ ∩ su2OfUnitBall ⁻¹' V = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and, B3, Metric.mem_ball, dist_zero_right]
      intro hge
      simp [su2OfUnitBall, hge, h1]
    rw [hcompl]
    exact MeasurableSet.empty

/-- On the open unit 3-ball `Metric.ball 0 1`, `su2GeodesicMidpoint` is a left inverse to squaring
`u ↦ (su2OfUnitBall u) ^ 2`, and the normalized plaquette defect of `(su2OfUnitBall u) ^ 2` equals
`2 * ‖u‖ ^ 2`. -/
theorem su2GeodesicMidpoint_sq_su2OfUnitBall
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    su2GeodesicMidpoint ((su2OfUnitBall u) ^ 2) = su2OfUnitBall u ∧
      1 - (((su2OfUnitBall u) ^ 2).1.trace.re) / 2 = 2 * ‖u‖ ^ 2 := by
  have hlt : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hu2_lt : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  have hsum : (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 = ‖u‖ ^ 2 := by
    rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three]
  set u₀ : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by linarith)
  have hu₀_sq : u₀ ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt (by linarith)
  let U := su2OfUnitBall u
  have hU_val : U.1 = quatMat ![u₀, u.ofLp 0, u.ofLp 1, u.ofLp 2] :=
    su2OfUnitBall_val_of_lt hlt
  have hsq_entries : (U ^ 2).1 =
      quatMat ![2 * u₀ ^ 2 - 1, 2 * u₀ * u.ofLp 0, 2 * u₀ * u.ofLp 1, 2 * u₀ * u.ofLp 2] := by
    rw [sq]
    change U.1 * U.1 = _
    rw [hU_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply Complex.ext <;> simp [sq] <;>
      nlinarith [hsum, hu₀_sq]
  have htr : ((U ^ 2).1.trace.re) = 2 * (2 * u₀ ^ 2 - 1) := by
    rw [hsq_entries]
    simp [quatMat, Matrix.trace, Fin.sum_univ_two, sq]
    ring
  have h2add : 2 + ((U ^ 2).1.trace.re) = (2 * u₀) ^ 2 := by
    rw [htr]; ring
  have hpos2 : 0 < 2 + ((U ^ 2).1.trace.re) := by
    rw [h2add]; positivity
  refine ⟨?_, ?_⟩
  · have hnot : ¬(2 + ((U ^ 2).1.trace.re) ≤ 0) := not_le_of_gt hpos2
    ext i j
    change (su2GeodesicMidpoint (U ^ 2)).1 i j = U.1 i j
    simp only [su2GeodesicMidpoint, hnot, ↓reduceDIte]
    have hsqrt : Real.sqrt (2 + ((U ^ 2).1.trace.re)) = 2 * u₀ := by
      rw [h2add, Real.sqrt_sq (by linarith)]
    rw [hsqrt, hsq_entries, hU_val]
    have hne : (2 * u₀ : ℝ) ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [quatMat] <;>
      apply Complex.ext <;> simp [sq] <;> field_simp [hne]
  · rw [htr, hu₀_sq]
    ring

/-! ### Step 1A: `4`-Ball Orthogonal Equivariance and `sunHaar 2` Characterization -/

private theorem quatMat_qmul_swap (p q : EuclideanSpace ℝ (Fin 4)) :
    quatMat (TruthMines.QuaternionRotation.qmul q p).ofLp =
      quatMat p.ofLp * quatMat q.ofLp := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, TruthMines.QuaternionRotation.qmul, TruthMines.QuaternionRotation.mk4,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

private noncomputable def quatVecOfSU2 (g : SUN 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (quatOfMat g.1)

private theorem norm_quatVecOfSU2 (g : SUN 2) :
    ‖quatVecOfSU2 g‖ = 1 := by
  have hdet_g : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hsqC : ((‖quatVecOfSU2 g‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum]
    change (quatNormSq (quatOfMat g.1) : ℂ) = 1
    rw [← det_quatMat, quatMat_quatOfMat_su2, hdet_g]
  have hsq : ‖quatVecOfSU2 g‖ ^ 2 = 1 := by exact_mod_cast hsqC
  nlinarith [norm_nonneg (quatVecOfSU2 g)]

private noncomputable def su2LeftIsometry (g : SUN 2) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  TruthMines.QuaternionRotation.rightMulIsometry (quatVecOfSU2 g) (norm_quatVecOfSU2 g)

private noncomputable def su2RadialProj (q : EuclideanSpace ℝ (Fin 4)) : SUN 2 :=
  if h : q = 0 then 1
  else
    ⟨quatMat ((‖q‖⁻¹ • q).ofLp), quatMat_mem_SUN_of_normSq_eq_one (by
      have hnorm : ‖‖q‖⁻¹ • q‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      change ∑ i : Fin 4, ((‖q‖⁻¹ • q).ofLp i) ^ 2 = 1
      rw [← TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, hnorm, one_pow])⟩

private theorem measurable_su2RadialProj : Measurable su2RadialProj := by
  let U0 : Set (EuclideanSpace ℝ (Fin 4)) := {0}ᶜ
  have hU0_open : IsOpen U0 := isOpen_compl_singleton
  have hcont_on : ContinuousOn su2RadialProj U0 := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun x : U0 => (su2RadialProj x.1).1)
    have hpt : (fun x : U0 => (su2RadialProj x.1).1) =
        fun x : U0 => quatMat ((‖x.1‖⁻¹ • x.1).ofLp) := by
      funext ⟨q, hq⟩
      have hne : q ≠ 0 := by simpa [U0] using hq
      simp [su2RadialProj, hne]
    rw [hpt]
    have hne_norm : ∀ x : U0, ‖x.1‖ ≠ 0 :=
      fun ⟨q, hq⟩ => norm_ne_zero_iff.mpr (by simpa [U0] using hq)
    have hsmul_cont : Continuous (fun x : U0 => ‖x.1‖⁻¹ • x.1) :=
      ((continuous_norm.comp continuous_subtype_val).inv₀ hne_norm).smul continuous_subtype_val
    exact continuous_quatMat.comp ((PiLp.continuous_ofLp 2 _).comp hsmul_cont)
  refine measurable_of_isOpen fun V hV => ?_
  have hsplit : su2RadialProj ⁻¹' V =
      (U0 ∩ su2RadialProj ⁻¹' V) ∪ ({0} ∩ su2RadialProj ⁻¹' V) := by
    ext q
    by_cases hq : q = 0 <;> simp [U0, hq]
  rw [hsplit]
  refine MeasurableSet.union (hcont_on.isOpen_inter_preimage hU0_open hV).measurableSet ?_
  by_cases h1 : (1 : SUN 2) ∈ V
  · have heq : ({0} : Set (EuclideanSpace ℝ (Fin 4))) ∩ su2RadialProj ⁻¹' V = {0} := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
        and_iff_left_iff_imp]
      rintro rfl; simp [su2RadialProj, h1]
    rw [heq]; exact measurableSet_singleton 0
  · have heq : ({0} : Set (EuclideanSpace ℝ (Fin 4))) ∩ su2RadialProj ⁻¹' V = ∅ := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; simp [su2RadialProj, h1]
    rw [heq]; exact MeasurableSet.empty

private theorem su2RadialProj_su2LeftIsometry (g : SUN 2)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0) :
    su2RadialProj (su2LeftIsometry g q) = g * su2RadialProj q := by
  have hnorm : ‖su2LeftIsometry g q‖ = ‖q‖ := (su2LeftIsometry g).norm_map q
  have hne' : su2LeftIsometry g q ≠ 0 := by
    intro h0
    have : ‖q‖ = 0 := by rw [← hnorm, h0, norm_zero]
    exact hq (norm_eq_zero.mp this)
  ext i j
  change (su2RadialProj (su2LeftIsometry g q)).1 i j = (g.1 * (su2RadialProj q).1) i j
  simp only [su2RadialProj, hq, hne', ↓reduceDIte, hnorm]
  rw [← (su2LeftIsometry g).map_smul]
  change (quatMat (TruthMines.QuaternionRotation.qmul (‖q‖⁻¹ • q) (quatVecOfSU2 g)).ofLp) i j =
    (g.1 * quatMat ((‖q‖⁻¹ • q).ofLp)) i j
  rw [quatMat_qmul_swap, show quatMat (quatVecOfSU2 g).ofLp = g.1 from quatMat_quatOfMat_su2 g]

private theorem sunHaar_two_eq_map_ball4 :
    sunHaar 2 =
      (ENNReal.ofReal (2 / Real.pi ^ 2) •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).map su2RadialProj := by
  let B4 : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 1
  let ν : Measure (EuclideanSpace ℝ (Fin 4)) := ENNReal.ofReal (2 / Real.pi ^ 2) • volume.restrict B4
  let μ4 : Measure (SUN 2) := ν.map su2RadialProj
  have hν_univ : ν Set.univ = 1 := by
    change ENNReal.ofReal (2 / Real.pi ^ 2) * (volume.restrict B4) Set.univ = 1
    rw [Measure.restrict_apply_univ,
      ← Measure.addHaar_closedBall_eq_addHaar_ball,
      TruthMines.QuaternionRotation.volume_closedBall_four_one 0,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have h1 : (2 / Real.pi ^ 2) * (Real.pi ^ 2 / 2) = 1 := by field_simp [hpi]
    rw [h1, ENNReal.ofReal_one]
  have hμ4_univ : μ4 Set.univ = 1 := by
    rw [Measure.map_apply measurable_su2RadialProj MeasurableSet.univ, Set.preimage_univ, hν_univ]
  have : IsProbabilityMeasure μ4 := ⟨hμ4_univ⟩
  have hleft : Measure.IsMulLeftInvariant μ4 := by
    refine ⟨fun g => ?_⟩
    dsimp only [μ4]
    rw [Measure.map_map (measurable_const_mul g) measurable_su2RadialProj]
    have hmp_B4 : (volume.restrict B4).map (su2LeftIsometry g) = volume.restrict B4 := by
      ext S hS
      rw [Measure.map_apply (su2LeftIsometry g).continuous.measurable hS,
        Measure.restrict_apply hS,
        Measure.restrict_apply ((su2LeftIsometry g).continuous.measurable hS)]
      have hpre : (su2LeftIsometry g) ⁻¹' S ∩ B4 = (su2LeftIsometry g) ⁻¹' (S ∩ B4) := by
        ext q
        simp [B4, Metric.mem_ball, dist_zero_right]
      rw [hpre]
      exact (su2LeftIsometry g).measurePreserving.measure_preimage
        (hS.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
    have hν_map : ν.map (su2LeftIsometry g) = ν := by
      dsimp only [ν]
      rw [Measure.map_smul _ (su2LeftIsometry g).continuous.aemeasurable, hmp_B4]
    conv_rhs => rw [← hν_map]
    rw [Measure.map_map measurable_su2RadialProj (su2LeftIsometry g).continuous.measurable]
    have hzero : ν {0} = 0 := by
      change ENNReal.ofReal (2 / Real.pi ^ 2) * (volume.restrict B4) {0} = 0
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      have h0 : volume ({0} ∩ B4) = 0 :=
        measure_mono_null Set.inter_subset_left (measure_singleton 0)
      rw [h0, mul_zero]
    have hae : ∀ᵐ q ∂ν, su2RadialProj (su2LeftIsometry g q) = g * su2RadialProj q := by
      have hsub : { q : EuclideanSpace ℝ (Fin 4) |
          ¬(su2RadialProj (su2LeftIsometry g q) = g * su2RadialProj q) } ⊆ {0} := by
        intro q hnot
        by_contra hne
        exact hnot (su2RadialProj_su2LeftIsometry g hne)
      exact measure_mono_null hsub hzero
    exact Measure.map_congr (hae.mono fun _ h => h.symm)
  have : Measure.IsMulLeftInvariant μ4 := hleft
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ4 (sunHaar 2)
  have hC1 : (Measure.haarScalarFactor μ4 (sunHaar 2) : ℝ≥0∞) = 1 := by
    have hu := congrArg (fun m : Measure (SUN 2) => m Set.univ) hsmul
    simpa [hμ4_univ, sunHaar_univ 2] using hu.symm
  calc
    sunHaar 2 = (1 : ℝ≥0∞) • sunHaar 2 := (one_smul _ _).symm
    _ = (Measure.haarScalarFactor μ4 (sunHaar 2) : ℝ≥0∞) • sunHaar 2 := by rw [hC1]
    _ = μ4 := hsmul.symm


/-- Quaternion coordinates on the actual unit three-sphere, in the
matrix convention used by the radial SU(2) construction. -/
noncomputable def su2SphereCoordinate (g : SUN 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![(g.1 0 0).re, (g.1 0 1).im, (g.1 0 1).re, (g.1 0 0).im], by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_quatVecOfSU2 g⟩

theorem su2SphereCoordinate_apply (g : SUN 2) (i : Fin 4) :
    (su2SphereCoordinate g).1 i =
      (![(g.1 0 0).re, (g.1 0 1).im, (g.1 0 1).re, (g.1 0 0).im] : Fin 4 → ℝ) i := rfl

theorem continuous_su2SphereCoordinate : Continuous su2SphereCoordinate := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : SUN 2 => quatVecOfSU2 g)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h00 : Continuous (fun g : SUN 2 => g.1 0 0) :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  have h01 : Continuous (fun g : SUN 2 => g.1 0 1) :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  fin_cases i
  · exact Complex.continuous_re.comp h00
  · exact Complex.continuous_im.comp h01
  · exact Complex.continuous_re.comp h01
  · exact Complex.continuous_im.comp h00

private noncomputable def su2FromSphere
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : SUN 2 :=
  su2RadialProj q.1

private theorem measurable_su2FromSphere : Measurable su2FromSphere :=
  measurable_su2RadialProj.comp measurable_subtype_coe

private theorem su2SphereCoordinate_fromSphere
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    su2SphereCoordinate (su2FromSphere q) = q := by
  have hnorm : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.2
  have hne : (q : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h
    simp [h] at hnorm
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  change quatOfMat (su2RadialProj q.1).1 i = q.1.ofLp i
  simp only [su2RadialProj, hne, ↓reduceDIte, hnorm, inv_one, one_smul]
  fin_cases i <;> simp [quatOfMat, quatMat]

private theorem su2FromSphere_coordinate (g : SUN 2) :
    su2FromSphere (su2SphereCoordinate g) = g := by
  have hn := norm_quatVecOfSU2 g
  have hg : quatVecOfSU2 g ≠ 0 := by intro h; simp [h] at hn
  apply Subtype.ext
  change (su2RadialProj (quatVecOfSU2 g)).1 = g.1
  simp only [su2RadialProj, hg, ↓reduceDIte, hn, inv_one, one_smul]
  exact quatMat_quatOfMat_su2 g

/-- Native SU(2) Haar is the actual Euclidean uniform sphere probability in
quaternion coordinates. The existing left-isometry and radial projection
identities transport the full normalized measure, not just a trace marginal. -/
theorem sunHaar_two_map_sphereCoordinate :
    (sunHaar 2).map su2SphereCoordinate =
      TruthMines.Core.MeasureTheory.SphereMeasure.uniformSphere (EuclideanSpace ℝ (Fin 4)) := by
  let ν := TruthMines.Core.MeasureTheory.SphereMeasure.uniformSphere (EuclideanSpace ℝ (Fin 4))
  let μ := ν.map su2FromSphere
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.map_apply measurable_su2FromSphere MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : Measure.IsMulLeftInvariant μ := by
    refine ⟨fun g => ?_⟩
    dsimp only [μ]
    rw [Measure.map_map (measurable_const_mul g) measurable_su2FromSphere]
    let U := su2LeftIsometry g
    have hmap : ν.map (TruthMines.Core.MeasureTheory.SphereMeasure.sphereMap U) = ν :=
      TruthMines.Core.MeasureTheory.SphereMeasure.map_uniformSphere U
    conv_rhs => rw [← hmap]
    have hmeas := (TruthMines.Core.MeasureTheory.SphereMeasure.continuous_sphereMap U).measurable
    rw [Measure.map_map measurable_su2FromSphere hmeas]
    congr 1
    funext x
    symm
    exact su2RadialProj_su2LeftIsometry g (by
      intro h
      have hn : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using x.2
      simp [h] at hn)
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ (sunHaar 2)
  have hC1 : (Measure.haarScalarFactor μ (sunHaar 2) : ℝ≥0∞) = 1 := by
    have hu := congrArg (fun m : Measure (SUN 2) => m Set.univ) hsmul
    simpa [hμ_univ, sunHaar_univ 2] using hu.symm
  have he : μ = sunHaar 2 := calc
    μ = (Measure.haarScalarFactor μ (sunHaar 2) : ℝ≥0∞) • sunHaar 2 := hsmul
    _ = _ := by rw [hC1, one_smul]
  rw [← he, show μ = ν.map su2FromSphere by rfl,
    Measure.map_map continuous_su2SphereCoordinate.measurable measurable_su2FromSphere,
    show su2SphereCoordinate ∘ su2FromSphere = id by
      funext x
      exact su2SphereCoordinate_fromSphere x,
    Measure.map_id]

/-! ### Step 1B: `4D` Polar-Squaring Diffeomorphism and Unit-3-Ball Haar Measure Identity -/

private def polarSqRad (p : Fin 4 → ℝ) : ℝ :=
  (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2

private noncomputable def polarSqSqrt (p : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (1 - polarSqRad p)

private def polarSqDom : Set (Fin 4 → ℝ) :=
  { p : Fin 4 → ℝ | 0 < p 0 ∧ p 0 < 1 ∧ polarSqRad p < 1 }

private noncomputable def polarSqMap (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * (1 - 2 * polarSqRad p),
    2 * p 0 * polarSqSqrt p * p 1,
    2 * p 0 * polarSqSqrt p * p 2,
    2 * p 0 * polarSqSqrt p * p 3]

private theorem isOpen_polarSqDom : IsOpen polarSqDom := by
  have hrad_cont : Continuous polarSqRad :=
    ((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2) |>.add ((continuous_apply 3).pow 2)
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_lt hrad_cont continuous_const))

@[simp]
private theorem vec4_val_zero {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 0 = a := rfl

@[simp]
private theorem vec4_val_one {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 1 = b := rfl

@[simp]
private theorem vec4_val_two {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 2 = c := rfl

@[simp]
private theorem vec4_val_three {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

@[simp]
private theorem vec4_mk_zero {α : Type*} (a b c d : α) (h : 0 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨0, h⟩ = a := rfl

@[simp]
private theorem vec4_mk_one {α : Type*} (a b c d : α) (h : 1 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨1, h⟩ = b := rfl

@[simp]
private theorem vec4_mk_two {α : Type*} (a b c d : α) (h : 2 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨2, h⟩ = c := rfl

@[simp]
private theorem vec4_mk_three {α : Type*} (a b c d : α) (h : 3 < 4) :
    (![a, b, c, d] : Fin 4 → α) ⟨3, h⟩ = d := rfl

private theorem quatNormSq_polarSqMap {p : Fin 4 → ℝ} (hp : p ∈ polarSqDom) :
    quatNormSq (polarSqMap p) = (p 0) ^ 2 := by
  have hrad_lt : polarSqRad p < 1 := hp.2.2
  have hs2 : (polarSqSqrt p) ^ 2 = 1 - polarSqRad p := Real.sq_sqrt (by linarith)
  have hrad_eq : (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 = polarSqRad p := rfl
  rw [quatNormSq_eq]
  simp only [polarSqMap, vec4_val_zero, vec4_val_one, vec4_val_two, vec4_val_three]
  calc
    (p 0 * (1 - 2 * polarSqRad p)) ^ 2 + (2 * p 0 * polarSqSqrt p * p 1) ^ 2 +
        (2 * p 0 * polarSqSqrt p * p 2) ^ 2 + (2 * p 0 * polarSqSqrt p * p 3) ^ 2 =
      (p 0) ^ 2 * ((1 - 2 * polarSqRad p) ^ 2 +
        4 * (polarSqSqrt p) ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2)) := by ring
    _ = (p 0) ^ 2 := by rw [hs2, hrad_eq]; ring

private theorem injOn_polarSqMap : Set.InjOn polarSqMap polarSqDom := by
  intro p hp q hq hEq
  have hp0_pos : 0 < p 0 := hp.1
  have hq0_pos : 0 < q 0 := hq.1
  have hnorm : (p 0) ^ 2 = (q 0) ^ 2 := by
    rw [← quatNormSq_polarSqMap hp, ← quatNormSq_polarSqMap hq, hEq]
  have h0 : p 0 = q 0 := by nlinarith
  have hc0 := congrFun hEq 0
  dsimp only [polarSqMap] at hc0
  rw [h0] at hc0
  have hrad : polarSqRad p = polarSqRad q := by
    have hq0_ne : q 0 ≠ 0 := ne_of_gt hq0_pos
    have h1 : 1 - 2 * polarSqRad p = 1 - 2 * polarSqRad q := mul_left_cancel₀ hq0_ne hc0
    linarith
  have hsqrt : polarSqSqrt p = polarSqSqrt q := by simp [polarSqSqrt, hrad]
  have hs_pos : 0 < polarSqSqrt q := Real.sqrt_pos.mpr (by linarith [hq.2.2])
  have hfac_ne : 2 * q 0 * polarSqSqrt q ≠ 0 := by positivity
  have hc1 := congrFun hEq 1
  have hc2 := congrFun hEq 2
  have hc3 := congrFun hEq 3
  dsimp only [polarSqMap] at hc1 hc2 hc3
  rw [h0, hsqrt] at hc1 hc2 hc3
  have h1 : p 1 = q 1 := mul_left_cancel₀ hfac_ne hc1
  have h2 : p 2 = q 2 := mul_left_cancel₀ hfac_ne hc2
  have h3 : p 3 = q 3 := mul_left_cancel₀ hfac_ne hc3
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem polarSqMap_image_subset :
    polarSqMap '' polarSqDom ⊆ { q : Fin 4 → ℝ | quatNormSq q < 1 } := by
  rintro _ ⟨p, hp, rfl⟩
  change quatNormSq (polarSqMap p) < 1
  rw [quatNormSq_polarSqMap hp]
  nlinarith [hp.1, hp.2.1]

private theorem ball4_diff_polarSqMap_subset_hyperplane :
    { q : Fin 4 → ℝ | quatNormSq q < 1 } \ (polarSqMap '' polarSqDom) ⊆
      { q : Fin 4 → ℝ | q 1 = 0 } := by
  intro q ⟨hq_ball, hq_not⟩
  change quatNormSq q < 1 at hq_ball
  change q 1 = 0
  by_contra hq1_ne
  have hrad_pos : 0 < (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
    have hq1_sq : 0 < (q 1) ^ 2 := sq_pos_of_ne_zero hq1_ne
    nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  have hnorm_pos : 0 < quatNormSq q := by
    rw [quatNormSq_eq]; nlinarith [sq_nonneg (q 0)]
  set r : ℝ := Real.sqrt (quatNormSq q)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  have hr_sq : r ^ 2 = quatNormSq q := Real.sq_sqrt hnorm_pos.le
  have hr_lt : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by rw [hr_sq, one_pow]; exact hq_ball
    nlinarith [hr_pos]
  have hq0_sq_lt : (q 0) ^ 2 < r ^ 2 := by
    rw [hr_sq, quatNormSq_eq]; linarith
  have hq0_gt : -r < q 0 := by
    by_contra hle
    have : r ^ 2 ≤ (q 0) ^ 2 := by nlinarith [hr_pos]
    linarith
  have hq0_lt : q 0 < r := by
    by_contra hle
    have : r ^ 2 ≤ (q 0) ^ 2 := by nlinarith [hr_pos]
    linarith
  have hs_arg_pos : 0 < (1 + q 0 / r) / 2 := by
    have : -1 < q 0 / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
    linarith
  set s : ℝ := Real.sqrt ((1 + q 0 / r) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg_pos
  have hs_sq : s ^ 2 = (1 + q 0 / r) / 2 := Real.sq_sqrt hs_arg_pos.le
  let p : Fin 4 → ℝ :=
    ![r, q 1 / (2 * r * s), q 2 / (2 * r * s), q 3 / (2 * r * s)]
  have hp_rad : polarSqRad p = (1 - q 0 / r) / 2 := by
    change (q 1 / (2 * r * s)) ^ 2 + (q 2 / (2 * r * s)) ^ 2 + (q 3 / (2 * r * s)) ^ 2 =
      (1 - q 0 / r) / 2
    have hsum3 : (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 = r ^ 2 - (q 0) ^ 2 := by
      rw [hr_sq, quatNormSq_eq]; ring
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have h1 : (q 1 / (2 * r * s)) ^ 2 + (q 2 / (2 * r * s)) ^ 2 + (q 3 / (2 * r * s)) ^ 2 =
        ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) / (4 * r ^ 2 * s ^ 2) := by
      field_simp [hr_ne, hs_ne]; ring
    rw [h1, hsum3, hs_sq]
    have hplus_ne : r + q 0 ≠ 0 := by linarith
    field_simp [hr_ne, hplus_ne]
    ring
  have hp_dom : p ∈ polarSqDom := by
    refine ⟨hr_pos, hr_lt, ?_⟩
    rw [hp_rad]
    have : -1 < q 0 / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
    linarith
  have hp_sqrt : polarSqSqrt p = s := by
    unfold polarSqSqrt
    rw [hp_rad]
    have : 1 - (1 - q 0 / r) / 2 = (1 + q 0 / r) / 2 := by ring
    rw [this]
  refine hq_not ⟨p, hp_dom, ?_⟩
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  ext i
  fin_cases i
  · change p 0 * (1 - 2 * polarSqRad p) = q 0
    rw [hp_rad]
    simp only [p, vec4_val_zero]
    field_simp [hr_ne]
    ring
  · change 2 * p 0 * polarSqSqrt p * p 1 = q 1
    rw [hp_sqrt]
    simp only [p, vec4_val_zero, vec4_val_one]
    field_simp [hr_ne, hs_ne]
  · change 2 * p 0 * polarSqSqrt p * p 2 = q 2
    rw [hp_sqrt]
    simp only [p, vec4_val_zero, vec4_val_two]
    field_simp [hr_ne, hs_ne]
  · change 2 * p 0 * polarSqSqrt p * p 3 = q 3
    rw [hp_sqrt]
    simp only [p, vec4_val_zero, vec4_val_three]
    field_simp [hr_ne, hs_ne]

private noncomputable def polarSqFDeriv (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  let π := fun k : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k
  let s := polarSqSqrt p
  let dRad : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (2 * p 1) • π 1 + (2 * p 2) • π 2 + (2 * p 3) • π 3
  let dSqrt : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (-(2 * s)⁻¹) • dRad
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => (1 - 2 * polarSqRad p) • π 0 - (2 * p 0) • dRad
    | 1 => (2 * s * p 1) • π 0 + (2 * p 0 * p 1) • dSqrt + (2 * p 0 * s) • π 1
    | 2 => (2 * s * p 2) • π 0 + (2 * p 0 * p 2) • dSqrt + (2 * p 0 * s) • π 2
    | 3 => (2 * s * p 3) • π 0 + (2 * p 0 * p 3) • dSqrt + (2 * p 0 * s) • π 3

private theorem hasFDerivAt_polarSqMap {p : Fin 4 → ℝ} (hp : p ∈ polarSqDom) :
    HasFDerivAt polarSqMap (polarSqFDeriv p) p := by
  let π := fun k : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k
  have hπ : ∀ k : Fin 4, HasFDerivAt (fun q : Fin 4 → ℝ => q k) (π k) p :=
    fun k => (π k).hasFDerivAt
  have hsq_coord : ∀ k : Fin 4, HasFDerivAt (fun q : Fin 4 → ℝ => (q k) ^ 2) ((2 * p k) • π k) p := by
    intro k
    convert (hπ k).pow 2 using 1
    ext v; simp
  let dRad : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (2 * p 1) • π 1 + (2 * p 2) • π 2 + (2 * p 3) • π 3
  have hRad : HasFDerivAt polarSqRad dRad p := by
    unfold polarSqRad
    exact ((hsq_coord 1).add (hsq_coord 2)).add (hsq_coord 3)
  have h1m_ne : 1 - polarSqRad p ≠ 0 := ne_of_gt (by linarith [hp.2.2])
  let dSqrt : (Fin 4 → ℝ) →L[ℝ] ℝ := (-(2 * polarSqSqrt p)⁻¹) • dRad
  have hSqrt : HasFDerivAt polarSqSqrt dSqrt p := by
    have hsub : HasFDerivAt (fun q : Fin 4 → ℝ => 1 - polarSqRad q) (-dRad) p := by
      convert (hasFDerivAt_const (1 : ℝ) p).sub hRad using 2
      simp
    have hsq' : HasFDerivAt polarSqSqrt
        (((1 / (2 * Real.sqrt (1 - polarSqRad p))) : ℝ) • (-dRad)) p :=
      hsub.sqrt h1m_ne
    have hd_eq : dSqrt = (((1 / (2 * Real.sqrt (1 - polarSqRad p))) : ℝ) • (-dRad)) := by
      ext v
      change -(2 * polarSqSqrt p)⁻¹ * dRad v = (1 / (2 * polarSqSqrt p)) * (-dRad v)
      rw [one_div]
      ring
    rwa [hd_eq]
  have hgoal : ∀ i : Fin 4, HasFDerivAt (fun q : Fin 4 → ℝ => polarSqMap q i)
      ((ContinuousLinearMap.proj i).comp (polarSqFDeriv p)) p := by
    intro i
    fin_cases i
    · change HasFDerivAt (fun q : Fin 4 → ℝ => q 0 * (1 - 2 * polarSqRad q))
        ((1 - 2 * polarSqRad p) • π 0 - (2 * p 0) • dRad) p
      have h1m2 : HasFDerivAt (fun q : Fin 4 → ℝ => 1 - 2 * polarSqRad q) (-((2 : ℝ) • dRad)) p := by
        convert (hasFDerivAt_const (1 : ℝ) p).sub (hRad.const_mul (2 : ℝ)) using 2
        simp
      convert (hπ 0).mul h1m2 using 1
      ext v; simp; ring
    · change HasFDerivAt (fun q : Fin 4 → ℝ => (2 * q 0 * polarSqSqrt q) * q 1)
        ((2 * polarSqSqrt p * p 1) • π 0 + (2 * p 0 * p 1) • dSqrt +
          (2 * p 0 * polarSqSqrt p) • π 1) p
      have h2q0 : HasFDerivAt (fun q => 2 * q 0) ((2 : ℝ) • π 0) p := (hπ 0).const_mul 2
      have hprod1 := h2q0.mul hSqrt
      convert hprod1.mul (hπ 1) using 1
      ext v; simp; ring
    · change HasFDerivAt (fun q : Fin 4 → ℝ => (2 * q 0 * polarSqSqrt q) * q 2)
        ((2 * polarSqSqrt p * p 2) • π 0 + (2 * p 0 * p 2) • dSqrt +
          (2 * p 0 * polarSqSqrt p) • π 2) p
      have h2q0 : HasFDerivAt (fun q => 2 * q 0) ((2 : ℝ) • π 0) p := (hπ 0).const_mul 2
      have hprod1 := h2q0.mul hSqrt
      convert hprod1.mul (hπ 2) using 1
      ext v; simp; ring
    · change HasFDerivAt (fun q : Fin 4 → ℝ => (2 * q 0 * polarSqSqrt q) * q 3)
        ((2 * polarSqSqrt p * p 3) • π 0 + (2 * p 0 * p 3) • dSqrt +
          (2 * p 0 * polarSqSqrt p) • π 3) p
      have h2q0 : HasFDerivAt (fun q => 2 * q 0) ((2 : ℝ) • π 0) p := (hπ 0).const_mul 2
      have hprod1 := h2q0.mul hSqrt
      convert hprod1.mul (hπ 3) using 1
      ext v; simp; ring
  simpa [polarSqFDeriv] using hasFDerivAt_pi.mpr hgoal

private theorem abs_det_polarSqFDeriv {p : Fin 4 → ℝ} (hp : p ∈ polarSqDom) :
    |(polarSqFDeriv p).det| = 8 * (p 0) ^ 3 * polarSqSqrt p := by
  set r : ℝ := p 0
  set u1 : ℝ := p 1
  set u2 : ℝ := p 2
  set u3 : ℝ := p 3
  set s : ℝ := polarSqSqrt p
  have hr_pos : 0 < r := hp.1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hp.2.2])
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs2 : s ^ 2 = 1 - (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := Real.sq_sqrt (by linarith [hp.2.2])
  let b4 : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Pi.basisFun ℝ (Fin 4)
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix b4 b4 (polarSqFDeriv p : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hdet_eq : (polarSqFDeriv p).det = M.det := by
    change LinearMap.det (polarSqFDeriv p : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = M.det
    exact (LinearMap.det_toMatrix b4 _).symm
  have hsM_det : (s • M).det = s ^ 4 * M.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  let Nmat : Matrix (Fin 4) (Fin 4) ℝ :=
    !![s * (1 - 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)), -4 * r * s * u1, -4 * r * s * u2, -4 * r * s * u3;
       2 * s ^ 2 * u1, 2 * r * (s ^ 2 - u1 ^ 2), -2 * r * u1 * u2, -2 * r * u1 * u3;
       2 * s ^ 2 * u2, -2 * r * u2 * u1, 2 * r * (s ^ 2 - u2 ^ 2), -2 * r * u2 * u3;
       2 * s ^ 2 * u3, -2 * r * u3 * u1, -2 * r * u3 * u2, 2 * r * (s ^ 2 - u3 ^ 2)]
  have hsM_eq : s • M = Nmat := by
    ext i j
    have hMij : M i j = (polarSqFDeriv p (Pi.single j 1)) i := by
      simp [M, b4]
    change s * M i j = Nmat i j
    rw [hMij]
    have hs_ne' : polarSqSqrt p ≠ 0 := hs_ne
    fin_cases i <;> fin_cases j <;>
      dsimp only [polarSqFDeriv, polarSqRad, Nmat, r, u1, u2, u3, s] <;>
      simp only [ContinuousLinearMap.pi_apply, _root_.add_apply, _root_.sub_apply,
        _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.of_apply, Pi.single, Function.update, eq_rec_constant,
        inv_eq_one_div, vec4_mk_zero, vec4_mk_one, vec4_mk_two, vec4_mk_three] <;>
      dsimp <;> field_simp [hs_ne'] <;> ring
  have hN_det : Nmat.det = 8 * r ^ 3 * s * (s ^ 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num [Fin.lt_def]
    dsimp only [Nmat]
    simp only [Matrix.of_apply, vec4_val_zero, vec4_val_one, vec4_val_two, vec4_val_three]
    rw [hs2]
    ring
  have hM_det : M.det = 8 * r ^ 3 * s := by
    have h1 : s ^ 4 * M.det = s ^ 4 * (8 * r ^ 3 * s) := by
      rw [← hsM_det, hsM_eq, hN_det]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 4 hs_ne) h1
  rw [hdet_eq, hM_det, abs_of_pos (by positivity)]

private theorem su2RadialProj_polarSqMap {p : Fin 4 → ℝ} (hp : p ∈ polarSqDom) :
    su2RadialProj (WithLp.toLp 2 (polarSqMap p)) =
      (su2OfUnitBall (WithLp.toLp 2 (Fin.tail p))) ^ 2 := by
  let q := WithLp.toLp 2 (polarSqMap p)
  let u := WithLp.toLp 2 (Fin.tail p)
  have hp0_pos : 0 < p 0 := hp.1
  have hq_norm : ‖q‖ = p 0 := by
    have hsq : ‖q‖ ^ 2 = (p 0) ^ 2 := by
      rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum]
      exact quatNormSq_polarSqMap hp
    nlinarith [norm_nonneg q]
  have hq_ne : q ≠ 0 := by
    intro h0
    have : ‖q‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hu_norm_sq : ‖u‖ ^ 2 = polarSqRad p := by
    rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three]
    simp [u, Fin.tail, polarSqRad]
  have hu_lt : ‖u‖ < 1 := by
    have : ‖u‖ ^ 2 < 1 ^ 2 := by rw [hu_norm_sq, one_pow]; exact hp.2.2
    nlinarith [norm_nonneg u]
  have hs_eq : Real.sqrt (1 - ‖u‖ ^ 2) = polarSqSqrt p := by
    simp [polarSqSqrt, hu_norm_sq]
  have hs_sq : (polarSqSqrt p) ^ 2 = 1 - polarSqRad p := Real.sq_sqrt (by linarith [hp.2.2])
  rw [sq]
  ext i j
  change (su2RadialProj q).1 i j = ((su2OfUnitBall u).1 * (su2OfUnitBall u).1) i j
  simp only [su2RadialProj, hq_ne, ↓reduceDIte, hq_norm]
  change (quatMat (((p 0)⁻¹ • q).ofLp)) i j = ((su2OfUnitBall u).1 * (su2OfUnitBall u).1) i j
  have hU_eq : (su2OfUnitBall u).1 =
      quatMat ![polarSqSqrt p, p 1, p 2, p 3] := by
    rw [su2OfUnitBall_val_of_lt hu_lt, hs_eq]
    rfl
  rw [hU_eq]
  have hp0_ne : p 0 ≠ 0 := ne_of_gt hp0_pos
  have hrad_def : polarSqRad p = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, q, polarSqMap, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> field_simp [hp0_ne] <;>
    nlinarith [hs_sq, hrad_def]

private theorem lintegral_Ioo_eight_mul_cube :
    (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (8 * r ^ 3) ∂volume) = ENNReal.ofReal 2 := by
  have hcont : Continuous (fun r : ℝ => 8 * r ^ 3) := continuous_const.mul (continuous_id.pow 3)
  have hint_on : IntegrableOn (fun r : ℝ => 8 * r ^ 3) (Set.Ioo (0 : ℝ) 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (0 : ℝ) ≤ 8 * r ^ 3 := by
    intro r hr; positivity [hr.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hftc : (∫ r in (0 : ℝ)..1, 8 * r ^ 3) = (2 * (1 : ℝ) ^ 4) - (2 * (0 : ℝ) ^ 4) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => 2 * r ^ 4) (f' := fun r : ℝ => 8 * r ^ 3)
      (fun r _ => ?_) (hcont.intervalIntegrable 0 1)
    convert (hasDerivAt_pow 4 r).const_mul (2 : ℝ) using 1
    ring
  rw [hftc]
  norm_num

/-- Weighted Lebesgue probability measure `(4 / π²) √(1 - ‖u‖²) du` on the open Euclidean unit
3-ball `Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`, whose pushforward under
`u ↦ (su2OfUnitBall u) ^ 2` equals `sunHaar 2`. -/
noncomputable def su2UnitBallMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (volume.restrict (Metric.ball 0 1)).withDensity
    (fun u => ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2)))

/-- **Exact Euclidean Unit-3-Ball Pushforward Characterization of `sunHaar 2`**
(Weyl, *The Classical Groups*, Ch. VII; Simon, *Representations of Finite and Compact Groups*,
§IX.1):
Normalized Haar measure `sunHaar 2` on `SU(2)` equals the pushforward under
`u ↦ (su2OfUnitBall u) ^ 2` of `su2UnitBallMeasure` (`(4 / π²) √(1 - ‖u‖²) du` on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1`). -/
theorem sunHaar_two_eq_map_sq_su2OfUnitBall :
    sunHaar 2 = su2UnitBallMeasure.map (fun u => (su2OfUnitBall u) ^ 2) := by
  dsimp only [su2UnitBallMeasure]
  have hsq_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => (su2OfUnitBall u) ^ 2) :=
    measurable_su2OfUnitBall.pow_const 2
  have hdens_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))).measurable
  ext S hS
  rw [sunHaar_two_eq_map_ball4,
    Measure.map_apply measurable_su2RadialProj hS,
    Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hsq_meas hS]
  let B4 : Set (EuclideanSpace ℝ (Fin 4)) := Metric.ball 0 1
  let B4_flat : Set (Fin 4 → ℝ) := { q : Fin 4 → ℝ | quatNormSq q < 1 }
  have hB4_flat_open : IsOpen B4_flat :=
    isOpen_lt (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  have hB4_pre : (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ⁻¹' B4 = B4_flat := by
    ext q
    simp only [Set.mem_preimage, B4, Metric.mem_ball, dist_zero_right]
    change ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))‖ < 1 ↔ quatNormSq q < 1
    constructor
    · intro hlt
      have : ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))]
      rwa [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum] at this
    · intro hlt
      have hsq : ‖(WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 1 ^ 2 := by
        rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, one_pow]; exact hlt
      nlinarith [norm_nonneg (WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 4))]
  let fFlat : (Fin 4 → ℝ) → SUN 2 := fun q => su2RadialProj (WithLp.toLp 2 q)
  have hfFlat_meas : Measurable fFlat :=
    measurable_su2RadialProj.comp (PiLp.continuous_toLp 2 _).measurable
  have hstep1 : (volume.restrict B4) (su2RadialProj ⁻¹' S) =
      ∫⁻ q in B4_flat, S.indicator 1 (fFlat q) ∂volume := by
    have hpre_inter : (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) ⁻¹'
        (su2RadialProj ⁻¹' S ∩ B4) = fFlat ⁻¹' S ∩ B4_flat := by
      rw [Set.preimage_inter, hB4_pre]; rfl
    rw [Measure.restrict_apply (measurable_su2RadialProj hS),
      ← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
        ((measurable_su2RadialProj hS).inter Metric.isOpen_ball.measurableSet).nullMeasurableSet,
      hpre_inter,
      ← Measure.restrict_apply (hfFlat_meas hS),
      ← lintegral_indicator_one (hfFlat_meas hS)]
    refine setLIntegral_congr_fun hB4_flat_open.measurableSet fun q _ => ?_
    by_cases hq : fFlat q ∈ S <;> simp [hq]
  rw [hstep1]
  have hfderiv_dom : ∀ p ∈ polarSqDom,
      HasFDerivWithinAt polarSqMap (polarSqFDeriv p) polarSqDom p :=
    fun p hp => (hasFDerivAt_polarSqMap hp).hasFDerivWithinAt
  have himg_meas : MeasurableSet (polarSqMap '' polarSqDom) :=
    measurable_image_of_fderivWithin isOpen_polarSqDom.measurableSet hfderiv_dom injOn_polarSqMap
  have hnull_diff : volume (B4_flat \ (polarSqMap '' polarSqDom)) = 0 :=
    measure_mono_null ball4_diff_polarSqMap_subset_hyperplane
      (Measure.pi_hyperplane (μ := fun _ : Fin 4 => (volume : Measure ℝ)) (1 : Fin 4) (0 : ℝ))
  have hstep2 : (∫⁻ q in B4_flat, S.indicator 1 (fFlat q) ∂volume) =
      ∫⁻ q in polarSqMap '' polarSqDom,
        S.indicator 1 (fFlat q) ∂volume := by
    have hAE : (polarSqMap '' polarSqDom : Set (Fin 4 → ℝ)) =ᵐ[volume] B4_flat :=
      ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr polarSqMap_image_subset ▸
        Subset.rfl) measure_empty, hnull_diff⟩
    exact (setLIntegral_congr hAE).symm
  rw [hstep2,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      isOpen_polarSqDom.measurableSet hfderiv_dom injOn_polarSqMap
      (fun q => S.indicator 1 (fFlat q))]
  have hcongr_dom : ∀ p ∈ polarSqDom,
      ENNReal.ofReal |(polarSqFDeriv p).det| *
        S.indicator 1 (fFlat (polarSqMap p)) =
      ENNReal.ofReal (8 * (p 0) ^ 3) *
        (ENNReal.ofReal (polarSqSqrt p) *
          S.indicator 1 ((su2OfUnitBall (WithLp.toLp 2 (Fin.tail p))) ^ 2)) := by
    intro p hp
    have hp0 : 0 < p 0 := hp.1
    dsimp only [fFlat]
    rw [abs_det_polarSqFDeriv hp, su2RadialProj_polarSqMap hp,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (p 0) ^ 3), mul_assoc]
  rw [setLIntegral_congr_fun isOpen_polarSqDom.measurableSet hcongr_dom]
  -- Split Fin 4 → ℝ into ℝ × (Fin 3 → ℝ) at index 0
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp_split := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let B3_flat : Set (Fin 3 → ℝ) := { v : Fin 3 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 < 1 }
  have hB3_flat_open : IsOpen B3_flat :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add
      ((continuous_apply 2).pow 2)) continuous_const
  have heSplit_pre : polarSqDom = eSplit ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B3_flat) := by
    ext p
    have hfst : (eSplit p).1 = p 0 := rfl
    have hsnd : (eSplit p).2 = Fin.tail p := rfl
    change (0 < p 0 ∧ p 0 < 1 ∧ (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 < 1) ↔
      (0 < (eSplit p).1 ∧ (eSplit p).1 < 1) ∧
        ((eSplit p).2 0) ^ 2 + ((eSplit p).2 1) ^ 2 + ((eSplit p).2 2) ^ 2 < 1
    rw [hfst, hsnd]
    dsimp only [Fin.tail]
    tauto
  let gR : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (8 * r ^ 3)
  let gV : (Fin 3 → ℝ) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (Real.sqrt (1 - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2))) *
      S.indicator 1 ((su2OfUnitBall (WithLp.toLp 2 v)) ^ 2)
  have hgR_meas : Measurable gR :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_id.pow 3)).measurable
  have hgV_meas : Measurable gV :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.comp
        (continuous_const.sub
          (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add
            ((continuous_apply 2).pow 2)))).measurable).mul
      ((measurable_const.indicator hS).comp
        (hsq_meas.comp (PiLp.continuous_toLp 2 _).measurable))
  let Fprod : ℝ × (Fin 3 → ℝ) → ℝ≥0∞ := fun rv => gR rv.1 * gV rv.2
  have hFprod_meas : Measurable Fprod :=
    (hgR_meas.comp measurable_fst).mul (hgV_meas.comp measurable_snd)
  have hstep3 : (∫⁻ p in polarSqDom,
      ENNReal.ofReal (8 * (p 0) ^ 3) *
        (ENNReal.ofReal (polarSqSqrt p) *
          S.indicator 1 ((su2OfUnitBall (WithLp.toLp 2 (Fin.tail p))) ^ 2)) ∂volume) =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, gR r ∂volume) *
        (∫⁻ v in B3_flat, gV v ∂volume) := by
    have hcomp : ∀ p : Fin 4 → ℝ,
        polarSqDom.indicator (fun p =>
          ENNReal.ofReal (8 * (p 0) ^ 3) *
            (ENNReal.ofReal (polarSqSqrt p) *
              S.indicator 1 ((su2OfUnitBall (WithLp.toLp 2 (Fin.tail p))) ^ 2))) p =
        ((Set.Ioo (0 : ℝ) 1 ×ˢ B3_flat).indicator Fprod) (eSplit p) := by
      intro p
      have htail : Fin.tail p = (eSplit p).2 := rfl
      have hhead : p 0 = (eSplit p).1 := rfl
      have hsqrt_eq : polarSqSqrt p =
          Real.sqrt (1 - (((eSplit p).2 0) ^ 2 + ((eSplit p).2 1) ^ 2 + ((eSplit p).2 2) ^ 2)) := by
        simp [polarSqSqrt, polarSqRad, ← htail, Fin.tail]
      by_cases hp : p ∈ polarSqDom
      · have hrv : eSplit p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ B3_flat := by rwa [heSplit_pre] at hp
        simp [hp, hrv, Fprod, gR, gV, hhead, htail, hsqrt_eq]
      · have hrv : eSplit p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ B3_flat := by rwa [heSplit_pre] at hp
        simp [hp, hrv]
    rw [← lintegral_indicator isOpen_polarSqDom.measurableSet,
      show (∫⁻ p, polarSqDom.indicator _ p ∂volume) =
        ∫⁻ p, ((Set.Ioo (0 : ℝ) 1 ×ˢ B3_flat).indicator Fprod) (eSplit p) ∂volume
        from lintegral_congr hcomp,
      hmp_split.lintegral_comp
        (hFprod_meas.indicator (measurableSet_Ioo.prod hB3_flat_open.measurableSet)),
      lintegral_indicator (measurableSet_Ioo.prod hB3_flat_open.measurableSet),
      Measure.volume_eq_prod,
      ← Measure.prod_restrict,
      lintegral_prod_mul hgR_meas.aemeasurable hgV_meas.aemeasurable]
  rw [hstep3, lintegral_Ioo_eight_mul_cube, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2),
    show (2 / Real.pi ^ 2) * 2 = 4 / Real.pi ^ 2 by ring]
  -- Push B3_flat to Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 via WithLp.toLp 2
  let B3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB3_pre : B3_flat = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' B3 := by
    ext v
    simp only [Set.mem_preimage, B3, Metric.mem_ball, dist_zero_right]
    change (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 < 1 ↔
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ < 1
    constructor
    · intro hlt
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < 1 ^ 2 := by
        rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three, one_pow]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))]
    · intro hlt
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))]
      rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three] at hsq
      linarith
  let hU : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (Real.sqrt (1 - ‖u‖ ^ 2)) * S.indicator 1 ((su2OfUnitBall u) ^ 2)
  have hhU_meas : Measurable hU :=
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).measurable).mul
      ((measurable_const.indicator hS).comp hsq_meas)
  have hB3_eq : (∫⁻ v in B3_flat, gV v ∂volume) = ∫⁻ u in B3, hU u ∂volume := by
    rw [← lintegral_indicator hB3_flat_open.measurableSet,
      ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    have hpt : ∀ v : Fin 3 → ℝ,
        B3_flat.indicator gV v = (B3.indicator hU) (WithLp.toLp 2 v) := by
      intro v
      have hn : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
          (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
        rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three]
      by_cases hv : v ∈ B3_flat
      · have hu : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) ∈ B3 := by
          rwa [hB3_pre] at hv
        simp [hv, hu, gV, hU, hn]
      · have hu : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) ∉ B3 := by
          rwa [hB3_pre] at hv
        simp [hv, hu]
    rw [lintegral_congr hpt,
      (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp
        (hhU_meas.indicator Metric.isOpen_ball.measurableSet)]
  rw [hB3_eq]
  calc
    ENNReal.ofReal (4 / Real.pi ^ 2) * ∫⁻ u in B3, hU u ∂volume =
        ∫⁻ u in B3, ENNReal.ofReal (4 / Real.pi ^ 2) * hU u ∂volume :=
      (lintegral_const_mul _ hhU_meas).symm
    _ = ∫⁻ u in B3, ((fun u => (su2OfUnitBall u) ^ 2) ⁻¹' S).indicator
          (fun u => ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))) u ∂volume := by
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
      dsimp only [hU]
      by_cases huS : (su2OfUnitBall u) ^ 2 ∈ S
      · simp [huS, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / Real.pi ^ 2)]
      · simp [huS]
    _ = ∫⁻ u in B3 ∩ (fun u => (su2OfUnitBall u) ^ 2) ⁻¹' S,
          ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2)) ∂volume := by
      rw [lintegral_indicator (hsq_meas hS), Measure.restrict_restrict (hsq_meas hS),
        Set.inter_comm]
    _ = ((volume.restrict B3).withDensity
          (fun u => ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))))
          ((fun u => (su2OfUnitBall u) ^ 2) ⁻¹' S) := by
      rw [withDensity_apply _ (hsq_meas hS), Measure.restrict_restrict (hsq_meas hS),
        Set.inter_comm]

/-- **Banach-Valued `SU(2)` Euclidean Unit-3-Ball Haar Integration Formula**:
For every Banach space `E` and every `sunHaar 2`-a.e. strongly measurable function
`F : SUN 2 → E`,
`∫ Ξ : SUN 2, F Ξ ∂(sunHaar 2) =
  (4 / π²) • ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
    √(1 - ‖u‖²) • F ((su2OfUnitBall u)²) ∂volume`. -/
theorem integral_sunHaar_two_eq_unitBall_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : SUN 2 → E} (hF : AEStronglyMeasurable F (sunHaar 2)) :
    ∫ Ξ : SUN 2, F Ξ ∂(sunHaar 2) =
      (4 / Real.pi ^ 2) •
        ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Real.sqrt (1 - ‖u‖ ^ 2) • F ((su2OfUnitBall u) ^ 2) ∂volume := by
  let B3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u =>
    (4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2)
  have hρ_nn : ∀ u, 0 ≤ ρ u := fun u => by positivity
  have hρ_meas : Measurable ρ :=
    (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))).measurable
  have hsq_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => (su2OfUnitBall u) ^ 2) :=
    measurable_su2OfUnitBall.pow_const 2
  have hFm : AEStronglyMeasurable F
      (su2UnitBallMeasure.map (fun u => (su2OfUnitBall u) ^ 2)) := by
    rwa [← sunHaar_two_eq_map_sq_su2OfUnitBall]
  have hρ_enn_meas : Measurable (fun u => ENNReal.ofReal (ρ u)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  rw [sunHaar_two_eq_map_sq_su2OfUnitBall,
    integral_map hsq_meas.aemeasurable hFm]
  dsimp only [su2UnitBallMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hρ_enn_meas
      (ae_of_all _ fun u => ENNReal.ofReal_lt_top)]
  have hcongr : ∀ u : EuclideanSpace ℝ (Fin 3),
      (ENNReal.ofReal (ρ u)).toReal • F ((su2OfUnitBall u) ^ 2) =
        (4 / Real.pi ^ 2) • (Real.sqrt (1 - ‖u‖ ^ 2) • F ((su2OfUnitBall u) ^ 2)) := by
    intro u
    rw [ENNReal.toReal_ofReal (hρ_nn u), smul_smul]
  simp_rw [hcongr, integral_smul]

instance instIsProbabilityMeasureSu2UnitBallMeasure :
    IsProbabilityMeasure su2UnitBallMeasure := by
  refine ⟨?_⟩
  have hsq_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => (su2OfUnitBall u) ^ 2) :=
    measurable_su2OfUnitBall.pow_const 2
  have hmap : su2UnitBallMeasure.map (fun u => (su2OfUnitBall u) ^ 2) = sunHaar 2 :=
    sunHaar_two_eq_map_sq_su2OfUnitBall.symm
  have huniv := congrArg (fun μ : Measure (SUN 2) => μ Set.univ) hmap
  rw [Measure.map_apply hsq_meas MeasurableSet.univ, Set.preimage_univ, sunHaar_univ 2] at huniv
  exact huniv

/-- **Product Euclidean Unit-3-Ball Pushforward for Balanced-Tube Detail Haar Measure**:
For every 4D periodic torus `L`, coarsening axis `μ₀`, and coarse extent `M ≥ 1`, pushing the
finite product measure `Measure.pi (fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure)`
forward coordinatewise under `u ↦ (fun e => (su2OfUnitBall (u e)) ^ 2)` recovers
`transverseDetailHaar 2 L μ₀ M`. -/
theorem transverseDetailHaar_two_eq_map_pi_sq_su2OfUnitBall
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (μ₀ : Fin 4) (M : ℕ) [NeZero M] :
    transverseDetailHaar 2 L μ₀ M =
      (Measure.pi fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure).map
        (fun u e => (su2OfUnitBall (u e)) ^ 2) := by
  have hmp : MeasurePreserving
      (fun (u : TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)) e =>
        (su2OfUnitBall (u e)) ^ 2)
      (Measure.pi fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure)
      (transverseDetailHaar 2 L μ₀ M) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      ⟨measurable_su2OfUnitBall.pow_const 2, sunHaar_two_eq_map_sq_su2OfUnitBall.symm⟩
  exact hmp.map_eq.symm

/-- Fine `SU(2)` 4D gauge configuration reconstructed directly from a coarse configuration `V` and
Euclidean unit-3-ball detail vectors `u : TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)`,
setting intra-pair forest links to `1`, odd longitudinal chords to `V (y, μ₀)`, even transverse
wires to `(su2OfUnitBall (u e))⁻¹ * V e`, and odd transverse wires to `su2OfUnitBall (u e) * V e`. -/
noncomputable def reconstructPeriodicAxisUnitBallCfg {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (V : GaugeConfig 2 (halveAxisDim L μ₀ M))
    (u : TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)) : GaugeConfig 2 L :=
  forestChordEmbed (evenIntraPairForest L μ₀) fun ec =>
    let y := projectCoarseSite μ₀ M ec.1.1
    if hμ : ec.1.2 = μ₀ then
      V (y, μ₀)
    else if (ec.1.1 μ₀).val % 2 = 0 then
      (su2OfUnitBall (u ⟨(y, ec.1.2), hμ⟩))⁻¹ * V (y, ec.1.2)
    else
      su2OfUnitBall (u ⟨(y, ec.1.2), hμ⟩) * V (y, ec.1.2)

private theorem reconstructPeriodicAxisCfg_eq_unitBallCfg_of_mem_ball
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (V : GaugeConfig 2 (halveAxisDim L μ₀ M))
    {u : TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ e : TransverseCoarseLink L μ₀ M, u e ∈ Metric.ball 0 1) :
    reconstructPeriodicAxisCfg su2GeodesicMidpoint μ₀ M V
      (fun e => (su2OfUnitBall (u e)) ^ 2) =
      reconstructPeriodicAxisUnitBallCfg μ₀ M V u := by
  funext e
  by_cases hmem : e ∈ evenIntraPairForest L μ₀
  · rw [reconstructPeriodicAxisCfg, reconstructPeriodicAxisUnitBallCfg,
      forestChordEmbed_mem _ _ hmem, forestChordEmbed_mem _ _ hmem]
  · rw [reconstructPeriodicAxisCfg, reconstructPeriodicAxisUnitBallCfg,
      forestChordEmbed_notMem _ _ hmem, forestChordEmbed_notMem _ _ hmem]
    dsimp only [reconstructAxisChordCfg]
    by_cases hμ : e.2 = μ₀
    · simp only [hμ, ↓reduceDIte]
    · simp only [hμ, ↓reduceDIte]
      have hmid :
          su2GeodesicMidpoint
              ((su2OfUnitBall (u ⟨(projectCoarseSite μ₀ M e.1, e.2), hμ⟩)) ^ 2) =
            su2OfUnitBall (u ⟨(projectCoarseSite μ₀ M e.1, e.2), hμ⟩) :=
        (su2GeodesicMidpoint_sq_su2OfUnitBall
          (hu ⟨(projectCoarseSite μ₀ M e.1, e.2), hμ⟩)).1
      by_cases hp : (e.1 μ₀).val % 2 = 0
      · simp only [hp, ↓reduceIte]
        rw [hmid]
      · simp only [hp, ↓reduceIte]
        rw [hmid, pow_two]
        set g : SUN 2 := su2OfUnitBall (u ⟨(projectCoarseSite μ₀ M e.1, e.2), hμ⟩)
        calc
          (g * g) * (g⁻¹ * V (projectCoarseSite μ₀ M e.1, e.2)) =
              g * (g * g⁻¹) * V (projectCoarseSite μ₀ M e.1, e.2) := by
            simp only [mul_assoc]
          _ = g * V (projectCoarseSite μ₀ M e.1, e.2) := by
            rw [mul_inv_cancel, mul_one]

/-- **Product Euclidean Unit-3-Ball Integral Representation of `periodicAxisCoarseWeight`**:
On any 4D periodic `SU(2)` torus `L`, the 1-axis balanced-tube coarse effective Boltzmann weight
`periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V` equals the product integral over
`Measure.pi (fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure)` of
`boltzmannWeight β (reconstructPeriodicAxisUnitBallCfg μ₀ M V u)`. -/
theorem periodicAxisCoarseWeight_su2GeodesicMidpoint_eq_unitBall_integral
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (μ₀ : Fin 4) (M : ℕ) [NeZero M]
    (β : ℝ) (V : GaugeConfig 2 (halveAxisDim L μ₀ M)) :
    periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V =
      ∫ u : TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3),
        boltzmannWeight β (reconstructPeriodicAxisUnitBallCfg μ₀ M V u)
        ∂(Measure.pi fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure) := by
  let μ_pi : Measure (TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)) :=
    Measure.pi fun _ => su2UnitBallMeasure
  let sqPi : (TransverseCoarseLink L μ₀ M → EuclideanSpace ℝ (Fin 3)) →
      (TransverseCoarseLink L μ₀ M → SUN 2) :=
    fun u e => (su2OfUnitBall (u e)) ^ 2
  have hsqPi_meas : Measurable sqPi :=
    measurable_pi_iff.mpr fun e =>
      (measurable_su2OfUnitBall.pow_const 2).comp (measurable_pi_apply e)
  have hB_meas : Measurable (fun Ξ : TransverseCoarseLink L μ₀ M → SUN 2 =>
      boltzmannWeight β (reconstructPeriodicAxisCfg su2GeodesicMidpoint μ₀ M V Ξ)) :=
    (continuous_boltzmannWeight β).measurable.comp
      (measurable_reconstructPeriodicAxisCfg su2GeodesicMidpoint measurable_su2GeodesicMidpoint
        μ₀ M V)
  unfold periodicAxisCoarseWeight
  have hB_aesm : AEStronglyMeasurable
      (fun Ξ : TransverseCoarseLink L μ₀ M → SUN 2 =>
        boltzmannWeight β (reconstructPeriodicAxisCfg su2GeodesicMidpoint μ₀ M V Ξ))
      (μ_pi.map sqPi) := by
    rw [← transverseDetailHaar_two_eq_map_pi_sq_su2OfUnitBall L μ₀ M]
    exact hB_meas.aestronglyMeasurable
  rw [transverseDetailHaar_two_eq_map_pi_sq_su2OfUnitBall L μ₀ M,
    integral_map hsqPi_meas.aemeasurable hB_aesm]
  have hball_null : su2UnitBallMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ = 0 := by
    dsimp only [su2UnitBallMeasure]
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hae_ball : ∀ᵐ u ∂μ_pi,
      ∀ e : TransverseCoarseLink L μ₀ M, u e ∈ Metric.ball 0 1 := by
    rw [Filter.eventually_all]
    intro e
    have hmp_ev := MeasureTheory.measurePreserving_eval
      (fun _ : TransverseCoarseLink L μ₀ M => su2UnitBallMeasure) e
    rw [ae_iff]
    change μ_pi ((fun u => u e) ⁻¹' (Metric.ball 0 1)ᶜ) = 0
    rw [hmp_ev.measure_preimage Metric.isOpen_ball.measurableSet.compl.nullMeasurableSet]
    exact hball_null
  refine integral_congr_ae (hae_ball.mono fun u hu => ?_)
  exact congrArg (boltzmannWeight β)
    (reconstructPeriodicAxisCfg_eq_unitBallCfg_of_mem_ball μ₀ M V hu)

/-! ## Section 2: Two-Sided Explicit `SU(2)` Geodesic-Ball Haar Volume Bounds -/

private theorem continuous_su2Defect :
    Continuous (fun Ξ : SUN 2 => 1 - (Ξ.1.trace.re) / 2) := by
  have htr : (fun Ξ : SUN 2 => Ξ.1.trace.re) =
      fun Ξ : SUN 2 => (Ξ.1 0 0).re + (Ξ.1 1 1).re := by
    funext Ξ
    simp [Matrix.trace_fin_two]
  have hentry : ∀ i : Fin 2, Continuous (fun Ξ : SUN 2 => (Ξ.1 i i).re) := fun i =>
    Complex.continuous_re.comp ((continuous_apply_apply i i).comp continuous_subtype_val)
  have htr_cont : Continuous (fun Ξ : SUN 2 => Ξ.1.trace.re) := by
    rw [htr]
    exact (hentry 0).add (hentry 1)
  exact continuous_const.sub (htr_cont.div_const 2)

private theorem measurableSet_su2DefectBall (r : ℝ) :
    MeasurableSet { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } :=
  (isClosed_le continuous_su2Defect continuous_const).measurableSet

/-- **Two-Sided Explicit `SU(2)` Geodesic-Ball Haar Volume Bounds**:
For every `r ∈ [0, 1]`, the normalized `SU(2)` Haar measure of the closed defect ball
`{ Ξ ∈ SU(2) | 1 - Re Tr(Ξ) / 2 ≤ 2 r² }` satisfies the two-sided bounds (asymptotically sharp as
`r → 0`)
`(16 / (3 * π)) * √(1 - r²) * r³ ≤ (sunHaar 2).real { Ξ | 1 - Re Tr(Ξ) / 2 ≤ 2 r² } ≤
  (16 / (3 * π)) * r³`. -/
theorem sunHaar_two_defectBall_bounds {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3 ≤
        (sunHaar 2).real { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } ∧
      (sunHaar 2).real { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } ≤
        (16 / (3 * Real.pi)) * r ^ 3 := by
  let S : Set (SUN 2) := { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
  have hS_meas : MeasurableSet S := measurableSet_su2DefectBall r
  let B3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let sqMap : EuclideanSpace ℝ (Fin 3) → SUN 2 := fun u => (su2OfUnitBall u) ^ 2
  have hsq_meas : Measurable sqMap := measurable_su2OfUnitBall.pow_const 2
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun u =>
    ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖u‖ ^ 2))
  have hpre_eq : B3 ∩ sqMap ⁻¹' S = B3 ∩ Metric.closedBall 0 r := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage,
      Metric.mem_closedBall, dist_zero_right]
    refine and_congr_right fun hu => ?_
    change 1 - (((su2OfUnitBall u) ^ 2).1.trace.re) / 2 ≤ 2 * r ^ 2 ↔ ‖u‖ ≤ r
    rw [(su2GeodesicMidpoint_sq_su2OfUnitBall hu).2]
    constructor
    · intro hle
      by_contra hgt
      have hgt' : r < ‖u‖ := lt_of_not_ge hgt
      have : r ^ 2 < ‖u‖ ^ 2 := by nlinarith [hr₀]
      linarith
    · intro hle
      have : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
      linarith
  have hhaar_eq : (sunHaar 2) S = ∫⁻ u in (B3 ∩ Metric.closedBall 0 r), ρ u ∂volume := by
    rw [sunHaar_two_eq_map_sq_su2OfUnitBall,
      Measure.map_apply hsq_meas hS_meas]
    dsimp only [su2UnitBallMeasure]
    rw [withDensity_apply _ (hsq_meas hS_meas),
      Measure.restrict_restrict (hsq_meas hS_meas),
      Set.inter_comm, hpre_eq]
  have hE_meas : MeasurableSet (B3 ∩ Metric.closedBall 0 r) :=
    Metric.isOpen_ball.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Lower bound in ℝ≥0∞
  have hlow_enn :
      ENNReal.ofReal ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) ≤ (sunHaar 2) S := by
    rw [hhaar_eq]
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ B3 ∩ Metric.closedBall 0 r := by
      intro u hu
      simp only [Metric.mem_ball, dist_zero_right] at hu
      refine ⟨?_, ?_⟩
      · simp [B3, Metric.mem_ball, dist_zero_right]; linarith
      · simp [Metric.mem_closedBall, dist_zero_right]; linarith
    have hconst_le : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - r ^ 2)) ≤ ρ u := by
      intro u hu
      simp only [Metric.mem_ball, dist_zero_right] at hu
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      have : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
      linarith
    calc
      ENNReal.ofReal ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) =
          ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - r ^ 2)) *
            ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hpi_ne]
        ring
      _ = ∫⁻ _u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
            ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - r ^ 2)) ∂volume := by
        rw [setLIntegral_const, EuclideanSpace.volume_ball_fin_three,
          ← ENNReal.ofReal_pow hr₀ 3, ← ENNReal.ofReal_mul (pow_nonneg hr₀ 3)]
        congr 2
        ring
      _ ≤ ∫⁻ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, ρ u ∂volume :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hconst_le
      _ ≤ ∫⁻ u in (B3 ∩ Metric.closedBall 0 r), ρ u ∂volume :=
        lintegral_mono_set hsub
  -- Upper bound in ℝ≥0∞
  have hhigh_enn :
      (sunHaar 2) S ≤ ENNReal.ofReal ((16 / (3 * Real.pi)) * r ^ 3) := by
    rw [hhaar_eq]
    have hle_const : ∀ u ∈ B3 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
        ρ u ≤ ENNReal.ofReal (4 / Real.pi ^ 2) := by
      intro u _
      refine ENNReal.ofReal_le_ofReal ?_
      have hs1 : Real.sqrt (1 - ‖u‖ ^ 2) ≤ 1 :=
        Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖u‖])
      nlinarith [Real.pi_pos, show (0 : ℝ) ≤ 4 / Real.pi ^ 2 by positivity]
    calc
      (∫⁻ u in (B3 ∩ Metric.closedBall 0 r), ρ u ∂volume) ≤
          ∫⁻ _u in (B3 ∩ Metric.closedBall 0 r), ENNReal.ofReal (4 / Real.pi ^ 2) ∂volume :=
        setLIntegral_mono' hE_meas hle_const
      _ ≤ ∫⁻ _u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
            ENNReal.ofReal (4 / Real.pi ^ 2) ∂volume :=
        lintegral_mono_set Set.inter_subset_right
      _ = ENNReal.ofReal (4 / Real.pi ^ 2) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) :=
        setLIntegral_const _ _
      _ = ENNReal.ofReal ((16 / (3 * Real.pi)) * r ^ 3) := by
        rw [TruthMines.QuaternionRotation.volume_closedBall_three 0 hr₀,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / Real.pi ^ 2)]
        congr 1
        field_simp [hpi_ne]
        ring
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono (measure_ne_top (sunHaar 2) S) hlow_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-! ## Section 3: Maximal-Tree Gauge-Fixed `SU(2)` Partition-Function Lower Bound and Self-Contained Multi-Slab Chessboard Peierls Tail Bound -/

private theorem card_plaquette4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
  let e : Plaquette4D L ≃ Site4D L × { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have h6 : Fintype.card { μν : Fin 4 × Fin 4 // μν.1 < μν.2 } = 6 := by decide
  rw [Fintype.card_congr e, Fintype.card_prod, h6, mul_comm]

private theorem card_chordLinkSub_maximalAxialCombTree
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (ChordLinkSub (maximalAxialCombTree L)) =
      3 * Fintype.card (Site4D L) + 1 := by
  let T := maximalAxialCombTree L
  have hsite_pos : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hlink : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hcompl : Fintype.card (ChordLinkSub T) =
      Fintype.card (Link4D L) - Fintype.card (ForestLinkSub T) :=
    Fintype.card_subtype_compl (InForest T)
  have heq : Fintype.card (ForestLinkSub T) = T.card := by
    convert Fintype.card_coe T
    rfl
  rw [hcompl, hlink, heq, card_maximalAxialCombTree L]
  omega

/-- **Maximal-Tree Gauge-Fixed `SU(2)` Wilson Partition-Function Lower Bound**:
On any finite 4D torus `L` (`∀ μ, NeZero (L μ)`), for every `β ≥ 0` and every `r ∈ [0, 1]`,
fixing the coordinate-ordered maximal axial spanning tree `maximalAxialCombTree L` (`|Site4D L| - 1`
links) to `1` via `TreeGaugeFixing.partitionFunction_eq_chordHaar_integral` and restricting the
`3 |Site4D L| + 1` surviving chord links to the geodesic defect ball
`{ Ξ ∈ SU(2) | 1 - Re Tr(Ξ) / 2 ≤ 2 r² }` yields the explicit lower bound
`exp (- 192 β |Site4D L| r²) * ((16 / (3 π)) * √(1 - r²) * r³) ^ (3 |Site4D L| + 1) ≤
  partitionFunction 2 L β`. -/
theorem su2_partitionFunction_ge_of_defectBall
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Real.exp (- (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2)) *
        ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) ^
          (3 * Fintype.card (Site4D L) + 1) ≤
      partitionFunction 2 L β := by
  let T := maximalAxialCombTree L
  let B : Set (SUN 2) := { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
  let Ω : Set (ChordLinkSub T → SUN 2) := Set.univ.pi fun _ => B
  have hΩ_meas : MeasurableSet Ω :=
    MeasurableSet.univ_pi fun _ => measurableSet_su2DefectBall r
  let c₀ : ℝ := Real.exp (- (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2))
  have hc₀_nn : 0 ≤ c₀ := (Real.exp_pos _).le
  rw [partitionFunction_eq_chordHaar_integral 2 L (isRankedForest_maximalAxialCombTree L) β]
  have hB_int : Integrable (fun uC : ChordLinkSub T → SUN 2 =>
      boltzmannWeight β (forestChordEmbed T uC)) (chordHaar 2 T) :=
    ((continuous_boltzmannWeight β).comp (continuous_forestChordEmbed T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (Ω.indicator fun _ => c₀) (chordHaar 2 T) :=
    (integrable_const c₀).indicator hΩ_meas
  have hpt : ∀ uC : ChordLinkSub T → SUN 2,
      Ω.indicator (fun _ => c₀) uC ≤ boltzmannWeight β (forestChordEmbed T uC) := by
    intro uC
    by_cases huC : uC ∈ Ω
    · rw [Set.indicator_of_mem huC]
      unfold boltzmannWeight
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hlink_le : ∀ e : Link4D L,
          1 - (((forestChordEmbed T uC e).1.trace.re) / 2) ≤ 2 * r ^ 2 := by
        intro e
        by_cases he : e ∈ T
        · rw [forestChordEmbed_mem T uC he]
          have htr1 : ((1 : SUN 2).1.trace.re) = 2 := by
            change ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2
            simp
          rw [htr1]
          nlinarith
        · rw [forestChordEmbed_notMem T uC he]
          exact huC ⟨e, he⟩ (Set.mem_univ _)
      have hlink_hs : ∀ e : Link4D L,
          TruthMines.Core.hsNormSq (((forestChordEmbed T uC e : SUN 2) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1) ≤ 8 * r ^ 2 := by
        intro e
        have hdef_e := hlink_le e
        have hunit_e := TruthMines.Core.unitary_hsNormSq_sub_one_eq_two_mul_defect
          (Matrix.mem_specialUnitaryGroup_iff.mp (forestChordEmbed T uC e).2).1
        rw [hunit_e]
        push_cast
        linarith
      have hplaq_le : ∀ p : Plaquette4D L,
          1 - (((plaquetteHolonomy (forestChordEmbed T uC) p).1.trace.re) / 2) ≤ 32 * r ^ 2 := by
        intro p
        have h4 := TruthMines.Core.hsNormSq_fourLink_holonomy_sub_one_le
          (hlink_hs (p.1.1, p.1.2.1))
          (hlink_hs (shiftSite p.1.1 p.1.2.1, p.1.2.2))
          (hlink_hs (shiftSite p.1.1 p.1.2.2, p.1.2.1))
          (hlink_hs (p.1.1, p.1.2.2))
        have hhol : TruthMines.Core.hsNormSq
            (((plaquetteHolonomy (forestChordEmbed T uC) p : SUN 2) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1) ≤ 16 * (8 * r ^ 2) := by
          simpa only [plaquetteHolonomy] using h4
        rw [TruthMines.Core.unitary_hsNormSq_sub_one_eq_two_mul_defect
          (Matrix.mem_specialUnitaryGroup_iff.mp
            (plaquetteHolonomy (forestChordEmbed T uC) p).2).1] at hhol
        push_cast at hhol
        linarith
      have hsum_le : (∑ p : Plaquette4D L,
          (1 - (((plaquetteHolonomy (forestChordEmbed T uC) p).1.trace.re) / (2 : ℝ)))) ≤
          192 * (Fintype.card (Site4D L) : ℝ) * r ^ 2 := by
        calc
          (∑ p : Plaquette4D L,
              (1 - (((plaquetteHolonomy (forestChordEmbed T uC) p).1.trace.re) / (2 : ℝ)))) ≤
              ∑ _p : Plaquette4D L, (32 * r ^ 2) :=
            Finset.sum_le_sum fun p _ => hplaq_le p
          _ = (Fintype.card (Plaquette4D L) : ℝ) * (32 * r ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = 192 * (Fintype.card (Site4D L) : ℝ) * r ^ 2 := by
            rw [card_plaquette4D L]
            push_cast
            ring
      unfold wilsonAction
      calc
        β * ∑ p : Plaquette4D L,
            (1 - (((plaquetteHolonomy (forestChordEmbed T uC) p).1.trace.re) / ((2 : ℕ) : ℝ))) ≤
            β * (192 * (Fintype.card (Site4D L) : ℝ) * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa using hsum_le) hβ
        _ = 192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2 := by ring
    · rw [Set.indicator_of_notMem huC]
      exact (boltzmannWeight_pos β _).le
  have hint_le : c₀ * (chordHaar 2 T).real Ω ≤
      ∫ uC : ChordLinkSub T → SUN 2,
        boltzmannWeight β (forestChordEmbed T uC) ∂(chordHaar 2 T) := by
    have hind_eq : (∫ uC, Ω.indicator (fun _ => c₀) uC ∂(chordHaar 2 T)) =
        c₀ * (chordHaar 2 T).real Ω := by
      rw [integral_indicator_const _ hΩ_meas, smul_eq_mul, mul_comm]
    rw [← hind_eq]
    exact integral_mono hind_int hB_int hpt
  have hΩ_real : (chordHaar 2 T).real Ω =
      ((sunHaar 2).real B) ^ (3 * Fintype.card (Site4D L) + 1) := by
    unfold Measure.real chordHaar
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      card_chordLinkSub_maximalAxialCombTree L, ENNReal.toReal_pow]
  refine le_trans ?_ hint_le
  rw [hΩ_real]
  refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
  exact pow_le_pow_left₀ (by positivity) (sunHaar_two_defectBall_bounds hr₀ hr₁).1 _

/-- **Self-Contained Quantitative Multi-Slab Chessboard Peierls Tail Bound for 4D `SU(2)` Wilson
Lattice Gauge Theory**:
On any 4D periodic torus `L` with even temporal extent `L 0 = 2 * M` (`M ≥ 1`), for every `β ≥ 0`,
every radius `r ∈ (0, 1)`, every threshold `δ : ℝ`, and every subset `S` of temporal indices,
combining `WilsonChessboard.wilsonMeasure_forall_temporalSlabDefect_ge_pow_le` with
`su2_partitionFunction_ge_of_defectBall` eliminates `(partitionFunction 2 L β)⁻¹` and yields an
explicit all-parameter exponential upper bound on the simultaneous slab-excitation probability. -/
theorem su2_wilsonMeasure_forall_temporalSlabDefect_ge_pow_le
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : ℕ} [NeZero M] (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (δ : ℝ) (S : Finset (ZMod (L 0))) :
    ((wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ t ∈ S, δ ≤ temporalSlabDefect t U }) ^ (2 * M) ≤
      (Real.exp (- (β * δ))) ^ (2 * M * S.card) *
        (Real.exp (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2) *
          (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^
            (3 * Fintype.card (Site4D L) + 1)) ^ S.card := by
  have hchess := wilsonMeasure_forall_temporalSlabDefect_ge_pow_le
    (by decide : 1 ≤ 2) L heven hβ δ S
  refine hchess.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
  refine pow_le_pow_left₀ (inv_nonneg.mpr (partitionFunction_pos 2 L β).le) ?_ S.card
  have hZ_ge := su2_partitionFunction_ge_of_defectBall L hβ hr₀.le hr₁.le
  have h1m_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hball_pos : 0 < (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3 := by
    have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1m_pos
    positivity
  have hlow_pos :
      0 < Real.exp (- (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2)) *
        ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) ^
          (3 * Fintype.card (Site4D L) + 1) :=
    mul_pos (Real.exp_pos _) (pow_pos hball_pos _)
  have hinv_le : (partitionFunction 2 L β)⁻¹ ≤
      (Real.exp (- (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2)) *
        ((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3) ^
          (3 * Fintype.card (Site4D L) + 1))⁻¹ :=
    inv_anti₀ hlow_pos hZ_ge
  refine hinv_le.trans (le_of_eq ?_)
  rw [mul_inv, Real.exp_neg, inv_inv, inv_pow]

end TruthMines.Core.MeasureTheory.GaugeTheory
