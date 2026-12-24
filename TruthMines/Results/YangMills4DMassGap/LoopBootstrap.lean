/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Hopf
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Results.YangMills4DMassGap.Statement

/-!
# Route-3 Foundations: `SU(2)` Single-Trace Loop Closure, Mandelstam Corridors & Periodic-Doubling Loop Derivative

Machine-checked algebraic, measure-theoretic, and spectral foundations for the independent
connected Wilson-loop Schwinger–Dyson & reflection-positivity bootstrap route (`route-loop-bootstrap`)
toward `Claim.yangMills4DMassGapSU2`:

1. **Exact `SU(2)` (`SUN 2`) Single-Trace Closure & Trace-Subtraction Vanishing**:
   - `sun2_add_inv_eq_trace_smul_one`: `B.1 + (B⁻¹).1 = B.1.trace • 1` for all `B : SUN 2`.
   - `sun2_trace_im_eq_zero`, `sun2_trace_inv_eq`, `sun2_trace_sub_inv_eq_zero`: real-valuedness of
     `SU(2)` traces and identical vanishing `(B.1 - (B⁻¹).1).trace = 0` (eliminating multi-trace
     trace-subtraction terms in `SU(2)` Lüscher Wilson gradient flow).
   - `sun2_trace_mul_add_trace_mul_inv`, `su2HalfTrace_mandelstam_corridor`, `su2HalfTrace_sq_eq`:
     exact linear single-trace closure `Tr(A B) + Tr(A B⁻¹) = Tr(A) Tr(B)`, Mandelstam corridor
     representation of arbitrary two-loop products, and Chebyshev / Peter–Weyl square identity
     `su2HalfTrace A ^ 2 = (1 + su2HalfTrace (A ^ 2)) / 2`.
2. **Periodic-Torus Two-Point & Connected `0++` Single-Trace Reduction**:
   - `mandelstam_corridor_twoPoint_wilsonMeasure` and `mandelstam_corridor_cov_wilsonMeasure`:
     every two-loop correlation and connected `0++` covariance under `wilsonMeasure 2 L β` reduces
     identically to single-trace Mandelstam corridor expectations.
3. **Constant-1 Periodic-Doubling Transfer-Purity Bound & Plaquette-Difference Coupling Derivative**:
   - `excited_ratio_pow_le_periodicDoubling_defect`: every excited eigenvalue ratio `λ_j / λ_{i₀}`
     (`j ≠ i₀`) of `spatialPhysicalWilsonTransfer` satisfies
     `(λ_j / λ_{i₀}) ^ p ≤ Z(p, S; β) ^ 2 / Z(2p, S; β) - 1`.
   - `hasDerivAt_partitionFunction` and `hasDerivAt_log_periodicDoubling_ratio_su2`: exact `β`-derivative
     of `log (Z(p, S; β) ^ 2 / Z(2p, S; β))` in terms of the single-plaquette Wilson-loop expectation
     difference between `(p, S)` and `(2p, S)`, with exact bulk plaquette-count cancellation.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.LoopBootstrap

open Filter Set MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology

/-! ## 1. Exact `SU(2)` (`SUN 2`) Single-Trace Closure & Trace Identities -/

/-- For every `B ∈ SU(2)`, `2 × 2` adjugate-unitary inversion gives `B + B⁻¹ = (Tr B) I₂`. -/
theorem sun2_add_inv_eq_trace_smul_one (B : SUN 2) :
    B.1 + (B⁻¹).1 = B.1.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp B.2
  have hmul : (B⁻¹).1 * B.1 = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel B)
  have hdet2 : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  let adjB : Matrix (Fin 2) (Fin 2) ℂ := !![B.1 1 1, -B.1 0 1; -B.1 1 0, B.1 0 0]
  have hadj_mul : B.1 * adjB = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjB, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination hdet2
  have hinv_eq_adj : (B⁻¹).1 = adjB := by
    calc (B⁻¹).1 = (B⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (B⁻¹).1 * (B.1 * adjB) := by rw [hadj_mul]
      _ = ((B⁻¹).1 * B.1) * adjB := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * adjB := by rw [hmul]
      _ = adjB := Matrix.one_mul _
  rw [hinv_eq_adj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjB, Matrix.trace, Fin.sum_univ_two, add_comm]

theorem sun2_trace_inv_eq (B : SUN 2) : (B⁻¹).1.trace = B.1.trace := by
  have h := congrArg Matrix.trace (sun2_add_inv_eq_trace_smul_one B)
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linear_combination h

theorem sun2_trace_sub_inv_eq_zero (B : SUN 2) : (B.1 - (B⁻¹).1).trace = 0 := by
  rw [Matrix.trace_sub, sun2_trace_inv_eq, sub_self]

theorem sun2_trace_eq_star (B : SUN 2) : star B.1.trace = B.1.trace := by
  have hinv : (B⁻¹).1 = star B.1 := rfl
  calc star B.1.trace = (star B.1).trace := (Matrix.trace_star B.1).symm
    _ = (B⁻¹).1.trace := by rw [← hinv]
    _ = B.1.trace := sun2_trace_inv_eq B

theorem sun2_trace_im_eq_zero (B : SUN 2) : B.1.trace.im = 0 :=
  Complex.conj_eq_iff_im.mp (sun2_trace_eq_star B)

theorem sun2_trace_eq_ofReal_re (B : SUN 2) : B.1.trace = (B.1.trace.re : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using sun2_trace_im_eq_zero B

/-- Exact `SU(2)` single-trace fusion identity: `Tr(A B) + Tr(A B⁻¹) = Tr(A) Tr(B)`. -/
theorem sun2_trace_mul_add_trace_mul_inv (A B : SUN 2) :
    (A.1 * B.1).trace + (A.1 * (B⁻¹).1).trace = A.1.trace * B.1.trace := by
  calc (A.1 * B.1).trace + (A.1 * (B⁻¹).1).trace
      = (A.1 * (B.1 + (B⁻¹).1)).trace := by rw [Matrix.mul_add, Matrix.trace_add]
    _ = (A.1 * (B.1.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
        rw [sun2_add_inv_eq_trace_smul_one]
    _ = A.1.trace * B.1.trace := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Normalized real half-trace `u₀(g) := Re Tr(g) / 2 ∈ [-1, 1]` on `SU(2)`. -/
noncomputable def su2HalfTrace (g : SUN 2) : ℝ := g.1.trace.re / 2

theorem continuous_su2HalfTrace : Continuous su2HalfTrace := by
  unfold su2HalfTrace
  have hc : Continuous (fun g : SUN 2 => g.1.trace.re) := by
    rw [show (fun g : SUN 2 => g.1.trace.re) = fun g => ∑ i : Fin 2, (g.1 i i).re from
      funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ =>
      Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  exact hc.div_const 2

theorem abs_su2HalfTrace_le_one (g : SUN 2) : |su2HalfTrace g| ≤ 1 := by
  unfold su2HalfTrace
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp g.2).1)
  linarith

theorem su2HalfTrace_one : su2HalfTrace (1 : SUN 2) = 1 := by
  unfold su2HalfTrace
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re) / 2 = 1
  simp [Matrix.trace_one]

theorem su2HalfTrace_inv (g : SUN 2) : su2HalfTrace g⁻¹ = su2HalfTrace g := by
  unfold su2HalfTrace
  rw [sun2_trace_inv_eq]

theorem su2HalfTrace_conj (P g : SUN 2) : su2HalfTrace (P * g * P⁻¹) = su2HalfTrace g := by
  unfold su2HalfTrace
  have htr : ((P * g * P⁻¹).1).trace = g.1.trace := by
    change (P.1 * g.1 * (P⁻¹).1).trace = g.1.trace
    rw [Matrix.trace_mul_comm (P.1 * g.1) (P⁻¹).1, ← Matrix.mul_assoc]
    have hmul : (P⁻¹).1 * P.1 = 1 := congrArg Subtype.val (inv_mul_cancel P)
    rw [hmul, Matrix.one_mul]
  rw [htr]

theorem su2HalfTrace_mul_eq (A B : SUN 2) :
    su2HalfTrace A * su2HalfTrace B =
      (su2HalfTrace (A * B) + su2HalfTrace (A * B⁻¹)) / 2 := by
  have hC := sun2_trace_mul_add_trace_mul_inv A B
  rw [sun2_trace_eq_ofReal_re A, sun2_trace_eq_ofReal_re B] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  unfold su2HalfTrace
  change A.1.trace.re / 2 * (B.1.trace.re / 2) =
    ((A.1 * B.1).trace.re / 2 + (A.1 * (B⁻¹).1).trace.re / 2) / 2
  linarith

/-- Exact Mandelstam single-trace corridor identity: for any closed holonomies `A, B ∈ SU(2)` and
any connecting corridor holonomy `P ∈ SU(2)`, `u₀(A) u₀(B)` equals the average of the two
single-trace figure-dumbbell loops `A P B P⁻¹` and `A P B⁻¹ P⁻¹`. -/
theorem su2HalfTrace_mandelstam_corridor (A B P : SUN 2) :
    su2HalfTrace A * su2HalfTrace B =
      (su2HalfTrace (A * P * B * P⁻¹) + su2HalfTrace (A * P * B⁻¹ * P⁻¹)) / 2 := by
  have h1 : A * P * B * P⁻¹ = A * (P * B * P⁻¹) := by simp [mul_assoc]
  have h2 : A * P * B⁻¹ * P⁻¹ = A * (P * B * P⁻¹)⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rw [h1, h2, ← su2HalfTrace_mul_eq A (P * B * P⁻¹), su2HalfTrace_conj P B]

/-- Chebyshev / Peter–Weyl single-trace square identity `u₀(A)² = (1 + u₀(A²)) / 2`. -/
theorem su2HalfTrace_sq_eq (A : SUN 2) :
    su2HalfTrace A ^ 2 = (1 + su2HalfTrace (A ^ 2)) / 2 := by
  rw [sq, su2HalfTrace_mul_eq A A, ← sq, mul_inv_cancel, su2HalfTrace_one, add_comm]

/-! ## 2. Periodic-Torus Two-Point & Connected `0++` Single-Trace Reduction -/

theorem mandelstam_corridor_twoPoint_wilsonMeasure {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {A B P : GaugeConfig 2 L → SUN 2}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) :
    ∫ U, su2HalfTrace (A U) * su2HalfTrace (B U) ∂(wilsonMeasure 2 L β) =
      ((∫ U, su2HalfTrace (A U * P U * B U * (P U)⁻¹) ∂(wilsonMeasure 2 L β)) +
       (∫ U, su2HalfTrace (A U * P U * (B U)⁻¹ * (P U)⁻¹) ∂(wilsonMeasure 2 L β))) / 2 := by
  have hInt1 : Integrable (fun U => su2HalfTrace (A U * P U * B U * (P U)⁻¹))
      (wilsonMeasure 2 L β) :=
    (continuous_su2HalfTrace.comp (((hA.mul hP).mul hB).mul hP.inv)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hInt2 : Integrable (fun U => su2HalfTrace (A U * P U * (B U)⁻¹ * (P U)⁻¹))
      (wilsonMeasure 2 L β) :=
    (continuous_su2HalfTrace.comp (((hA.mul hP).mul hB.inv).mul hP.inv)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc ∫ U, su2HalfTrace (A U) * su2HalfTrace (B U) ∂(wilsonMeasure 2 L β)
      = ∫ U, (su2HalfTrace (A U * P U * B U * (P U)⁻¹) +
          su2HalfTrace (A U * P U * (B U)⁻¹ * (P U)⁻¹)) / 2 ∂(wilsonMeasure 2 L β) := by
        refine integral_congr_ae (ae_of_all _ fun U => su2HalfTrace_mandelstam_corridor (A U) (B U) (P U))
    _ = _ := by rw [integral_div, integral_add hInt1 hInt2]

theorem mandelstam_corridor_cov_wilsonMeasure {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {A B P : GaugeConfig 2 L → SUN 2}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) :
    (∫ U, su2HalfTrace (A U) * su2HalfTrace (B U) ∂(wilsonMeasure 2 L β)) -
      (∫ U, su2HalfTrace (A U) ∂(wilsonMeasure 2 L β)) *
        (∫ U, su2HalfTrace (B U) ∂(wilsonMeasure 2 L β)) =
      ((∫ U, su2HalfTrace (A U * P U * B U * (P U)⁻¹) ∂(wilsonMeasure 2 L β)) +
       (∫ U, su2HalfTrace (A U * P U * (B U)⁻¹ * (P U)⁻¹) ∂(wilsonMeasure 2 L β))) / 2 -
      (∫ U, su2HalfTrace (A U) ∂(wilsonMeasure 2 L β)) *
        (∫ U, su2HalfTrace (B U) ∂(wilsonMeasure 2 L β)) := by
  rw [mandelstam_corridor_twoPoint_wilsonMeasure β hA hB hP]

/-! ## 3. Constant-1 Periodic-Doubling Transfer-Purity Bound & Plaquette-Difference Derivative -/

/-- For any positive-definite maximum mode `i₀` of `WilsonThermal.transfer N S hβ`, every excited
eigenvalue ratio `λ_j / λ_{i₀}` (`j ≠ i₀`) satisfies the constant-1 periodic-doubling bound
`(λ_j / λ_{i₀}) ^ p ≤ Z(p, S; β) ^ 2 / Z(2p, S; β) - 1`. -/
theorem excited_ratio_pow_le_periodicDoubling_defect
    (N : ℕ) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] {β : ℝ} (hβ : 0 ≤ β)
    (p : ℕ) [NeZero p] :
    let T := WilsonThermal.transfer N S hβ
    ∀ {i₀ : T.Index}, 0 < T.value i₀ → (∀ k, T.value k ≤ T.value i₀) →
      ∀ {j : T.Index}, j ≠ i₀ →
        (T.value j / T.value i₀) ^ p ≤
          partitionFunction N (Fin.cons p S) β ^ 2 /
            partitionFunction N (Fin.cons (2 * p) S) β - 1 := by
  intro T i₀ hi₀ hmax j hjne
  have hp_pos : 0 < p := NeZero.pos p
  have h2p_pos : 0 < 2 * p := Nat.mul_pos two_pos hp_pos
  haveI : NeZero (2 * p) := ⟨h2p_pos.ne'⟩
  have hsum_p : Summable (fun k : T.Index => (T.value k) ^ p) := T.summable p hp_pos
  have hsum_2p : Summable (fun k : T.Index => (T.value k) ^ (2 * p)) := T.summable (2 * p) h2p_pos
  let r : T.Index → ℝ := fun k => if k = i₀ then 0 else (T.value k / T.value i₀) ^ p
  have hr_nn : ∀ k, 0 ≤ r k := fun k => by
    dsimp [r]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (T.nonneg k) hi₀.le) p
  have hr_le_one : ∀ k, r k ≤ 1 := fun k => by
    dsimp [r]; split_ifs
    · norm_num
    · exact pow_le_one₀ (div_nonneg (T.nonneg k) hi₀.le) ((div_le_one hi₀).mpr (hmax k))
  have hsum_rp : Summable (fun k : T.Index => (T.value k / T.value i₀) ^ p) := by
    simpa [div_pow, div_eq_mul_inv] using hsum_p.mul_right (((T.value i₀) ^ p)⁻¹)
  have hsum_r2p : Summable (fun k : T.Index => (T.value k / T.value i₀) ^ (2 * p)) := by
    simpa [div_pow, div_eq_mul_inv] using hsum_2p.mul_right (((T.value i₀) ^ (2 * p))⁻¹)
  have hsum_r : Summable r := hsum_rp.of_nonneg_of_le hr_nn fun k => by
    dsimp [r]; split_ifs
    · exact pow_nonneg (div_nonneg (T.nonneg k) hi₀.le) p
    · exact le_rfl
  have hsum_r_sq : Summable (fun k => (r k) ^ 2) := hsum_r2p.of_nonneg_of_le (fun _ => sq_nonneg _)
    fun k => by
      dsimp [r]; split_ifs
      · exact pow_nonneg (div_nonneg (T.nonneg k) hi₀.le) (2 * p)
      · rw [← pow_mul, mul_comm p 2]
  have hZp_eq : partitionFunction N (Fin.cons p S) β =
      (T.value i₀) ^ p * (1 + ∑' k, r k) := by
    rw [← WilsonThermal.Z_eq N S hβ p]
    have hsplit := hsum_p.tsum_eq_add_tsum_ite i₀
    have hZdef : T.Z p = ∑' k, (T.value k) ^ p := rfl
    rw [hZdef, hsplit]
    have hite : (fun k : T.Index => if k = i₀ then (0 : ℝ) else (T.value k) ^ p) =
        fun k => (T.value i₀) ^ p * r k := by
      funext k; dsimp [r]; split_ifs
      · simp
      · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero p hi₀.ne')]
    rw [hite, tsum_mul_left]
    ring
  have hZ2p_eq : partitionFunction N (Fin.cons (2 * p) S) β =
      (T.value i₀) ^ (2 * p) * (1 + ∑' k, (r k) ^ 2) := by
    rw [← WilsonThermal.Z_eq N S hβ (2 * p)]
    have hsplit := hsum_2p.tsum_eq_add_tsum_ite i₀
    have hZdef : T.Z (2 * p) = ∑' k, (T.value k) ^ (2 * p) := rfl
    rw [hZdef, hsplit]
    have hite : (fun k : T.Index => if k = i₀ then (0 : ℝ) else (T.value k) ^ (2 * p)) =
        fun k => (T.value i₀) ^ (2 * p) * (r k) ^ 2 := by
      funext k; dsimp [r]; split_ifs
      · simp
      · rw [← pow_mul, mul_comm p 2, div_pow, mul_div_cancel₀ _ (pow_ne_zero (2 * p) hi₀.ne')]
    rw [hite, tsum_mul_left]
    ring
  let A : ℝ := ∑' k, r k
  let B : ℝ := ∑' k, (r k) ^ 2
  have hA_nn : 0 ≤ A := tsum_nonneg hr_nn
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => sq_nonneg _
  have hB_le_A : B ≤ A := hsum_r_sq.tsum_le_tsum (fun k => by
    nlinarith [hr_nn k, hr_le_one k]) hsum_r
  have hrj_le_A : (T.value j / T.value i₀) ^ p ≤ A := by
    have hrj : (T.value j / T.value i₀) ^ p = r j := by simp [r, hjne]
    rw [hrj]
    exact hsum_r.le_tsum j hr_nn
  have hpow2 : ((T.value i₀) ^ p) ^ 2 = (T.value i₀) ^ (2 * p) := by
    rw [← pow_mul, mul_comm p 2]
  have hc_pos : 0 < (T.value i₀) ^ (2 * p) := pow_pos hi₀ (2 * p)
  rw [hZp_eq, hZ2p_eq, mul_pow, hpow2, mul_div_mul_left _ _ hc_pos.ne']
  have hdenom : 0 < 1 + B := by linarith
  have hA_le : A ≤ (1 + A) ^ 2 / (1 + B) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hdenom]
    nlinarith
  exact hrj_le_A.trans hA_le

/-- Unscaled geometric Wilson plaquette-defect sum `s(U) := ∑_p (1 - Re Tr(U_p) / N)`. -/
noncomputable def unscaledWilsonAction {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem wilsonAction_eq_mul_unscaled {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U = β * unscaledWilsonAction U := rfl

theorem continuous_unscaledWilsonAction {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (unscaledWilsonAction (N := N) (L := L)) := by
  unfold unscaledWilsonAction
  refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
  have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re) := by
    rw [show (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re) =
      fun U => ∑ i : Fin N, ((plaquetteHolonomy U p).1 i i).re from
        funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ =>
      Complex.continuous_re.comp ((continuous_plaquetteHolonomy p).subtype_val.matrix_elem i i)
  exact htr.div_const _

/-- Exact coupling derivative of the finite-volume periodic Wilson partition function:
`d/dβ Z_N(L; β) = -Z_N(L; β) * ⟨s(U)⟩_{N, L, β}`. -/
theorem hasDerivAt_partitionFunction (N : ℕ) (hN : 1 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β₀ : ℝ) :
    HasDerivAt (fun β : ℝ => partitionFunction N L β)
      (-partitionFunction N L β₀ *
        ∫ U : GaugeConfig N L, unscaledWilsonAction U ∂(wilsonMeasure N L β₀)) β₀ := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := 2 * (Fintype.card (Plaquette4D L) : ℝ)
  have hs_abs : ∀ U : GaugeConfig N L, |unscaledWilsonAction U| ≤ M := fun U => by
    unfold unscaledWilsonAction
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p : Plaquette4D L,
        |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 2 := fun p => by
      have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
      have hdiv : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hNr]
        exact (div_le_one hNr).mpr habs
      rw [abs_le] at hdiv ⊢
      constructor <;> linarith
    calc ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)|
        ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := Finset.sum_le_sum fun p _ => hterm p
      _ = M := by simp [M, mul_comm]
  let bound : GaugeConfig N L → ℝ := fun _ => M * Real.exp ((|β₀| + 1) * M)
  have hF_meas : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable
      (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
    Eventually.of_forall fun β => (continuous_boltzmannWeight β).aestronglyMeasurable
  have hF_int : Integrable (fun U : GaugeConfig N L => boltzmannWeight β₀ U) (configHaar N L) :=
    (continuous_boltzmannWeight β₀).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun U : GaugeConfig N L => -unscaledWilsonAction U * boltzmannWeight β₀ U)
      (configHaar N L) :=
    (continuous_unscaledWilsonAction.neg.mul (continuous_boltzmannWeight β₀)).aestronglyMeasurable
  have h_ball : Metric.ball β₀ 1 ∈ 𝓝 β₀ := Metric.ball_mem_nhds β₀ zero_lt_one
  have h_bound : ∀ᵐ U ∂(configHaar N L), ∀ β ∈ Metric.ball β₀ 1,
      ‖-unscaledWilsonAction U * boltzmannWeight β U‖ ≤ bound U := by
    refine ae_of_all _ fun U β hβ => ?_
    have hβ_abs : |β| ≤ |β₀| + 1 := by
      have hd : |β - β₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hβ
      linarith [abs_sub_abs_le_abs_sub β β₀]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (boltzmannWeight_pos β U)]
    have hexp : boltzmannWeight β U ≤ Real.exp ((|β₀| + 1) * M) := by
      unfold boltzmannWeight
      rw [wilsonAction_eq_mul_unscaled]
      apply Real.exp_le_exp.mpr
      have h1 : -(β * unscaledWilsonAction U) ≤ |β| * |unscaledWilsonAction U| := by
        rw [← abs_mul]; exact neg_le_abs _
      have hM_nn : 0 ≤ M := by positivity
      exact h1.trans (mul_le_mul hβ_abs (hs_abs U) (abs_nonneg _) (by positivity))
    exact mul_le_mul (hs_abs U) hexp (boltzmannWeight_pos β U).le (by positivity)
  have h_bound_int : Integrable bound (configHaar N L) := integrable_const _
  have h_diff : ∀ᵐ U ∂(configHaar N L), ∀ β ∈ Metric.ball β₀ 1,
      HasDerivAt (fun β' : ℝ => boltzmannWeight β' U)
        (-unscaledWilsonAction U * boltzmannWeight β U) β := by
    refine ae_of_all _ fun U β _ => ?_
    unfold boltzmannWeight
    simp_rw [wilsonAction_eq_mul_unscaled]
    have hlin : HasDerivAt (fun β' : ℝ => -(β' * unscaledWilsonAction U))
        (-unscaledWilsonAction U) β := by
      simpa using ((hasDerivAt_id β).mul_const (unscaledWilsonAction U)).neg
    simpa [mul_comm] using hlin.exp
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    h_ball hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  have hrew : (∫ U : GaugeConfig N L, -unscaledWilsonAction U * boltzmannWeight β₀ U
      ∂(configHaar N L)) =
      -partitionFunction N L β₀ *
        ∫ U : GaugeConfig N L, unscaledWilsonAction U ∂(wilsonMeasure N L β₀) := by
    rw [integral_wilsonMeasure, wilsonExpectation]
    have hZ : partitionFunction N L β₀ ≠ 0 := (partitionFunction_pos N L β₀).ne'
    have hint : (∫ U : GaugeConfig N L, -unscaledWilsonAction U * boltzmannWeight β₀ U
        ∂(configHaar N L)) =
        -(∫ U : GaugeConfig N L, unscaledWilsonAction U * boltzmannWeight β₀ U
          ∂(configHaar N L)) := by
      simp_rw [neg_mul]
      exact integral_neg _
    rw [hint]
    field_simp [hZ]
  simpa only [partitionFunction, hrew] using hmain

private theorem card_plaquette4D_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * ∏ μ : Fin 4, L μ := by
  have hplanes : Fintype.card { p : Fin 4 × Fin 4 // p.1 < p.2 } = 6 := by decide
  have heq : Plaquette4D L ≃ Site4D L × { p : Fin 4 × Fin 4 // p.1 < p.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, hplanes, mul_comm]
  congr 1
  unfold Site4D
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun μ _ => ZMod.card (L μ)

theorem integral_unscaledWilsonAction_su2_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    (∫ U : GaugeConfig 2 L, unscaledWilsonAction U ∂(wilsonMeasure 2 L β)) =
      (6 * ∏ μ : Fin 4, (L μ : ℝ)) -
        ∑ q : Plaquette4D L,
          ∫ U : GaugeConfig 2 L, su2HalfTrace (plaquetteHolonomy U q) ∂(wilsonMeasure 2 L β) := by
  have hInt : ∀ q : Plaquette4D L,
      Integrable (fun U : GaugeConfig 2 L => 1 - su2HalfTrace (plaquetteHolonomy U q))
        (wilsonMeasure 2 L β) := fun q =>
    (continuous_const.sub (continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy q)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIntH : ∀ q : Plaquette4D L,
      Integrable (fun U : GaugeConfig 2 L => su2HalfTrace (plaquetteHolonomy U q))
        (wilsonMeasure 2 L β) := fun q =>
    (continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy q))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold unscaledWilsonAction
  change (∫ U : GaugeConfig 2 L, ∑ q : Plaquette4D L,
      (1 - su2HalfTrace (plaquetteHolonomy U q)) ∂(wilsonMeasure 2 L β)) = _
  rw [integral_finset_sum _ fun q _ => hInt q]
  have hterm : ∀ q : Plaquette4D L,
      (∫ U : GaugeConfig 2 L, (1 - su2HalfTrace (plaquetteHolonomy U q)) ∂(wilsonMeasure 2 L β)) =
        1 - ∫ U : GaugeConfig 2 L, su2HalfTrace (plaquetteHolonomy U q) ∂(wilsonMeasure 2 L β) := by
    intro q
    rw [integral_sub (integrable_const 1) (hIntH q), integral_const]
    simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_plaquette4D_eq L, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]

/-- Exact coupling derivative of the `SU(2)` periodic-doubling log-ratio
`log (Z(p, S; β) ^ 2 / Z(2p, S; β))` in terms of single-plaquette Wilson-loop expectations,
with identical cancellation of the `12 p |S|` bulk plaquette count. -/
theorem hasDerivAt_log_periodicDoubling_ratio_su2
    (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (p : ℕ) [NeZero p] (β₀ : ℝ) :
    letI : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne p)⟩
    let L₁ : Fin 4 → ℕ := Fin.cons p S
    let L₂ : Fin 4 → ℕ := Fin.cons (2 * p) S
    letI : ∀ μ, NeZero (L₁ μ) := fun μ => Fin.cases inferInstance (fun k => inferInstance) μ
    letI : ∀ μ, NeZero (L₂ μ) := fun μ => Fin.cases inferInstance (fun k => inferInstance) μ
    HasDerivAt
      (fun β : ℝ => Real.log (partitionFunction 2 L₁ β ^ 2 / partitionFunction 2 L₂ β))
      (2 * (∑ q : Plaquette4D L₁,
          ∫ U : GaugeConfig 2 L₁, su2HalfTrace (plaquetteHolonomy U q) ∂(wilsonMeasure 2 L₁ β₀)) -
       (∑ q : Plaquette4D L₂,
          ∫ U : GaugeConfig 2 L₂, su2HalfTrace (plaquetteHolonomy U q) ∂(wilsonMeasure 2 L₂ β₀)))
      β₀ := by
  letI : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne p)⟩
  let L₁ : Fin 4 → ℕ := Fin.cons p S
  let L₂ : Fin 4 → ℕ := Fin.cons (2 * p) S
  letI : ∀ μ, NeZero (L₁ μ) := fun μ => Fin.cases inferInstance (fun k => inferInstance) μ
  letI : ∀ μ, NeZero (L₂ μ) := fun μ => Fin.cases inferInstance (fun k => inferInstance) μ
  have hZ₁_pos : 0 < partitionFunction 2 L₁ β₀ := partitionFunction_pos 2 L₁ β₀
  have hZ₂_pos : 0 < partitionFunction 2 L₂ β₀ := partitionFunction_pos 2 L₂ β₀
  have hd₁ := hasDerivAt_partitionFunction 2 (by decide) L₁ β₀
  have hd₂ := hasDerivAt_partitionFunction 2 (by decide) L₂ β₀
  have hlog₁ : HasDerivAt (fun β => Real.log (partitionFunction 2 L₁ β))
      (-(∫ U : GaugeConfig 2 L₁, unscaledWilsonAction U ∂(wilsonMeasure 2 L₁ β₀))) β₀ := by
    convert hd₁.log hZ₁_pos.ne' using 1
    field_simp [hZ₁_pos.ne']
  have hlog₂ : HasDerivAt (fun β => Real.log (partitionFunction 2 L₂ β))
      (-(∫ U : GaugeConfig 2 L₂, unscaledWilsonAction U ∂(wilsonMeasure 2 L₂ β₀))) β₀ := by
    convert hd₂.log hZ₂_pos.ne' using 1
    field_simp [hZ₂_pos.ne']
  have hcomb := (hlog₁.const_mul 2).sub hlog₂
  have hfun : (fun β : ℝ => 2 * Real.log (partitionFunction 2 L₁ β) -
      Real.log (partitionFunction 2 L₂ β)) =ᶠ[𝓝 β₀]
      (fun β : ℝ => Real.log (partitionFunction 2 L₁ β ^ 2 / partitionFunction 2 L₂ β)) := by
    refine Eventually.of_forall fun β => ?_
    have hp₁ : 0 < partitionFunction 2 L₁ β := partitionFunction_pos 2 L₁ β
    have hp₂ : 0 < partitionFunction 2 L₂ β := partitionFunction_pos 2 L₂ β
    rw [Real.log_div (pow_ne_zero 2 hp₁.ne') hp₂.ne', Real.log_pow, Nat.cast_ofNat]
  have hderiv := hcomb.congr_of_eventuallyEq hfun.symm
  convert hderiv using 1
  rw [integral_unscaledWilsonAction_su2_eq L₁ β₀, integral_unscaledWilsonAction_su2_eq L₂ β₀]
  have hprod₁ : (∏ μ : Fin 4, (L₁ μ : ℝ)) = (p : ℝ) * ∏ k : Fin 3, (S k : ℝ) := by
    simp [L₁, Fin.prod_univ_succ]
  have hprod₂ : (∏ μ : Fin 4, (L₂ μ : ℝ)) = ((2 * p : ℕ) : ℝ) * ∏ k : Fin 3, (S k : ℝ) := by
    simp [L₂, Fin.prod_univ_succ]
  rw [hprod₁, hprod₂]
  push_cast
  ring

end TruthMines.Results.YangMills4DMassGap.LoopBootstrap
