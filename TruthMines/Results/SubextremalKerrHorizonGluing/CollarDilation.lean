module

public import TruthMines.Results.SubextremalKerrHorizonGluing.HorizonCollar

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ### The normal dilation and its exact pullback on jet data -/

/-- Transverse `u`-dilation `(u, v, X, Y) ↦ (λ u, v, X, Y)` fixing `{u = 0}` pointwise. -/
def uDilation4 (lam : ℝ) (z : Vec4) : Vec4 :=
  mkVec4 (lam * z 0) (z 1) (z 2) (z 3)

/-- Continuous linear map representation of `uDilation4 lam : Vec4 →L[ℝ] Vec4`. -/
def uDilation4CLM (lam : ℝ) : Vec4 →L[ℝ] Vec4 :=
  (lam • coordCLM4 0).smulRight (basisVec4 0) +
  (coordCLM4 1).smulRight (basisVec4 1) +
  (coordCLM4 2).smulRight (basisVec4 2) +
  (coordCLM4 3).smulRight (basisVec4 3)

@[simp] lemma uDilation4CLM_apply (lam : ℝ) (z : Vec4) :
    uDilation4CLM lam z = uDilation4 lam z := by
  ext i; fin_cases i <;> simp [uDilation4CLM, uDilation4, basisVec4_apply, coordCLM4]

lemma uDilation4_eq_coe_clm (lam : ℝ) :
    uDilation4 lam = ⇑(uDilation4CLM lam) := by
  ext z i; rw [uDilation4CLM_apply]

lemma contDiff_uDilation4 {n : WithTop ℕ∞} (lam : ℝ) :
    ContDiff ℝ n (uDilation4 lam) := by
  rw [uDilation4_eq_coe_clm]; exact (uDilation4CLM lam).contDiff

@[simp] lemma uDilation4_zero_coord (lam : ℝ) (z : Vec4) :
    uDilation4 lam z 0 = lam * z 0 := by
  simp [uDilation4]

@[simp] lemma uDilation4_one_coord (lam : ℝ) (z : Vec4) :
    uDilation4 lam z 1 = z 1 := by
  simp [uDilation4]

@[simp] lemma uDilation4_two_coord (lam : ℝ) (z : Vec4) :
    uDilation4 lam z 2 = z 2 := by
  simp [uDilation4]

@[simp] lemma uDilation4_three_coord (lam : ℝ) (z : Vec4) :
    uDilation4 lam z 3 = z 3 := by
  simp [uDilation4]

lemma uDilation4_at_zero (lam : ℝ) {z : Vec4} (hz0 : z 0 = 0) :
    uDilation4 lam z = z := by
  ext i; fin_cases i <;> simp [uDilation4, hz0]

@[simp] lemma projH4_uDilation4 (lam : ℝ) (z : Vec4) :
    projH4 (uDilation4 lam z) = projH4 z := by
  ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply, uDilation4]

@[simp] lemma uDilation4_mem_cylH4 {lam v_lo v_hi : ℝ} {z : Vec4} :
    uDilation4 lam z ∈ cylH4 v_lo v_hi ↔ z ∈ cylH4 v_lo v_hi := by
  simp [cylH4, uDilation4]

lemma jacobianMat4_uDilation4 (lam : ℝ) (z : Vec4) :
    jacobianMat4 (uDilation4 lam) z =
      !![lam, 0, 0, 0;
         0,   1, 0, 0;
         0,   0, 1, 0;
         0,   0, 0, 1] := by
  have hd0 : ∀ j : Fin 4,
      pderiv4 j (fun w : Vec4 => lam * w 0) z = lam * pderiv4 j (fun w : Vec4 => w 0) z :=
    fun j => by
      rw [pderiv4_mul (differentiableAt_const lam) (differentiableAt_coord4 0 z) j,
        pderiv4_const, zero_mul, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, uDilation4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
    (try rw [hd0]) <;>
    simp [pderiv4_coord]

lemma det_jacobianMat4_uDilation4 (lam : ℝ) (z : Vec4) :
    (jacobianMat4 (uDilation4 lam) z).det = lam := by
  have hdiag : jacobianMat4 (uDilation4 lam) z = Matrix.diagonal ![lam, 1, 1, 1] := by
    rw [jacobianMat4_uDilation4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hdiag, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- Weight-homogeneous `u`-rescaling of all 19 fields of `DoubleNullJetData4` under `u ↦ λ u`
(`λ > 0`): `Ω₀` scales by `√λ`, `g_{AB}` has weight `0`, `(b1, k, w1)` have weight `1`,
`(b2, h, w2)` have weight `2`, and `(b3, tau3)` have weight `3`. -/
def scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := Real.sqrt lam * J.Ω₀ z
  g22  z := J.g22 z
  g23  z := J.g23 z
  g33  z := J.g33 z
  b12  z := lam * J.b12 z
  b13  z := lam * J.b13 z
  k22  z := lam * J.k22 z
  k23  z := lam * J.k23 z
  k33  z := lam * J.k33 z
  w1   z := lam * J.w1 z
  b22  z := lam ^ 2 * J.b22 z
  b23  z := lam ^ 2 * J.b23 z
  h22  z := lam ^ 2 * J.h22 z
  h23  z := lam ^ 2 * J.h23 z
  h33  z := lam ^ 2 * J.h33 z
  w2   z := lam ^ 2 * J.w2 z
  b32  z := lam ^ 3 * J.b32 z
  b33  z := lam ^ 3 * J.b33 z
  tau3 z := lam ^ 3 * J.tau3 z

lemma contDiffOn_scaleUJetData4 {r : ℕ} {v_lo v_hi : ℝ} (lam : ℝ)
    {J : DoubleNullJetData4} (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi (scaleUJetData4 lam J) :=
  ⟨contDiffOn_const.mul hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33,
   contDiffOn_const.mul hJ.hb12, contDiffOn_const.mul hJ.hb13,
   contDiffOn_const.mul hJ.hk22, contDiffOn_const.mul hJ.hk23, contDiffOn_const.mul hJ.hk33,
   contDiffOn_const.mul hJ.hw1,
   contDiffOn_const.mul hJ.hb22, contDiffOn_const.mul hJ.hb23,
   contDiffOn_const.mul hJ.hh22, contDiffOn_const.mul hJ.hh23, contDiffOn_const.mul hJ.hh33,
   contDiffOn_const.mul hJ.hw2,
   contDiffOn_const.mul hJ.hb32, contDiffOn_const.mul hJ.hb33, contDiffOn_const.mul hJ.htau3⟩

lemma projInvOn_scaleUJetData4 {S : Set Vec4} (lam : ℝ) {J : DoubleNullJetData4}
    (hJ : JetDataProjInvOn4 S J) :
    JetDataProjInvOn4 S (scaleUJetData4 lam J) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    hJ z hz
  dsimp [scaleUJetData4]
  exact ⟨by rw [h1], h2, h3, h4, by rw [h5], by rw [h6], by rw [h7], by rw [h8], by rw [h9],
    by rw [h10], by rw [h11], by rw [h12], by rw [h13], by rw [h14], by rw [h15], by rw [h16],
    by rw [h17], by rw [h18], by rw [h19]⟩

@[simp] lemma jetGamma22_scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma22 (scaleUJetData4 lam J) z = jetGamma22 J (uDilation4 lam z) := by
  simp [jetGamma22, scaleUJetData4]; ring

@[simp] lemma jetGamma23_scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma23 (scaleUJetData4 lam J) z = jetGamma23 J (uDilation4 lam z) := by
  simp [jetGamma23, scaleUJetData4]; ring

@[simp] lemma jetGamma33_scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetGamma33 (scaleUJetData4 lam J) z = jetGamma33 J (uDilation4 lam z) := by
  simp [jetGamma33, scaleUJetData4]; ring

@[simp] lemma jetBeta2_scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetBeta2 (scaleUJetData4 lam J) z = jetBeta2 J (uDilation4 lam z) := by
  simp [jetBeta2, scaleUJetData4]; ring

@[simp] lemma jetBeta3_scaleUJetData4 (lam : ℝ) (J : DoubleNullJetData4) (z : Vec4) :
    jetBeta3 (scaleUJetData4 lam J) z = jetBeta3 J (uDilation4 lam z) := by
  simp [jetBeta3, scaleUJetData4]; ring

@[simp] lemma mem_jetDoubleNullDomain4_scaleUJetData4 {v_lo v_hi : ℝ} (lam : ℝ)
    (J : DoubleNullJetData4) (z : Vec4) :
    z ∈ jetDoubleNullDomain4 v_lo v_hi (scaleUJetData4 lam J) ↔
      uDilation4 lam z ∈ jetDoubleNullDomain4 v_lo v_hi J := by
  simp [jetDoubleNullDomain4]

/-- **Exact `u`-Dilation Pullback Identity**:
For every `lam ≥ 0`, pulling back `jetDoubleNullMetric4 J` along `uDilation4 lam` yields
`jetDoubleNullMetric4 (scaleUJetData4 lam J)` pointwise everywhere on `ℝ⁴`. -/
theorem pullback_uDilation4_jetDoubleNullMetric4 {lam : ℝ} (hlam : 0 ≤ lam)
    (J : DoubleNullJetData4) (z : Vec4) :
    pullbackSym2_4 (uDilation4 lam) (jetDoubleNullMetric4 J) z =
      jetDoubleNullMetric4 (scaleUJetData4 lam J) z := by
  have hsq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam
  have hΩ_sq : (jetOmega4 (scaleUJetData4 lam J) z) ^ 2 =
      lam * (jetOmega4 J (uDilation4 lam z)) ^ 2 := by
    unfold jetOmega4
    simp only [scaleUJetData4, projH4_uDilation4, uDilation4_zero_coord]
    have hexp : z 0 * (lam * J.w1 (projH4 z)) + 1 / 2 * z 0 ^ 2 * (lam ^ 2 * J.w2 (projH4 z)) =
        lam * z 0 * J.w1 (projH4 z) + 1 / 2 * (lam * z 0) ^ 2 * J.w2 (projH4 z) := by ring
    rw [hexp, mul_pow, mul_pow, hsq]; ring
  ext i j
  dsimp [pullbackSym2_4]
  rw [jacobianMat4_uDilation4]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      jetDoubleNullMetric4, doubleNullMetric4,
      jetGamma22_scaleUJetData4, jetGamma23_scaleUJetData4, jetGamma33_scaleUJetData4,
      jetBeta2_scaleUJetData4, jetBeta3_scaleUJetData4, hΩ_sq] <;>
    ring

end TruthMines.SubextremalKerrHorizonGluing
