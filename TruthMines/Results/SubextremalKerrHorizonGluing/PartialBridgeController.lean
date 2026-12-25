module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrDoubleNullEnds
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereSobolev

/-!
# `u`-Dilation Collar Scaling, Kerr Horizon Satisfiability Witness, and Explicit Partial Bridge

Establishes three core building blocks connecting the initial Boyer–Lindquist collar end (`v = v₁`)
to the damped subextremal Kerr horizon neck (`[v_a, v_b]`):

1. **Exact `u`-Dilation Scaling (`uDilation4`, `uDilation4CLM`, `scaleUJetData4`)**:
   Under `D_λ(u, v, X, Y) = (λ u, v, X, Y)` (`λ > 0`), `pullbackSym2_4 (D_λ) (jetDoubleNullMetric4 J)`
   equals `jetDoubleNullMetric4 (scaleUJetData4 λ J)` identically on `ℝ⁴`, while composing `Φ₁` on
   the right with `D_λ` preserves `MapsStartToBoyerLindquistSphere4` and transfers
   `MatchesMetricTwoJetAlong4` for arbitrary initial lapse scaling `√λ > 0`.
2. **Exact Subextremal Kerr Event-Horizon Satisfiability Witness
   (`kerrHorizon_characteristicVacuumBridge4`)**:
   Explicitly constructs a global two-chart `C^k` (`k ≥ 4`) 4D Lorentzian double-null characteristic
   vacuum bridge (`CharacteristicVacuumBridge4 k v₁ v₃`) on the stationary subextremal rotating Kerr
   event horizon (`0 < M_f`, `|a_f| < M_f`) matching the Kerr spacetime metric two-jet at `v = v₃`.
3. **Unit-Determinant Conformal Stage-0 Calculus, Exterior Boyer–Lindquist Outgoing Expansion
   (Down to Flat 4D Minkowski `M₁ = a₁ = 0`), and Closed-Form Algebraic Raychaudhuri Solver**:
   Parameterizes positive-definite unit-determinant conformal sphere metrics `(c₁, c₂) ↔ m_{AB}`,
   proves strict positivity of `∂_v(det g_BL)` at `v = v₁` down to flat Minkowski `M₁ = a₁ = 0`,
   and proves the closed-form algebraic Raychaudhuri formula for `Ω₀(v, x)` whenever `∂_v φ > 0`,
   together with smooth two-chart balancing bumps `(a_N, a_S)` with strictly positive radicands.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. Exact `u`-Dilation Scaling (`uDilation4`, `scaleUJetData4`) and Collar Two-Jet Transfer -/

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

lemma uDilation4_stereoTransition4 (lam : ℝ) (z : Vec4) :
    stereoTransition4 (uDilation4 lam z) = uDilation4 lam (stereoTransition4 z) := by
  ext i; fin_cases i <;> simp [stereoTransition4, uDilation4]

lemma uDilation4_halfTurnPolar4 (lam : ℝ) (z : Vec4) :
    halfTurnPolar4 (uDilation4 lam z) = uDilation4 lam (halfTurnPolar4 z) := by
  ext i; fin_cases i <;> simp [halfTurnPolar4, uDilation4]

lemma uDilation4_comp (lam₁ lam₂ : ℝ) (z : Vec4) :
    uDilation4 lam₁ (uDilation4 lam₂ z) = uDilation4 (lam₁ * lam₂) z := by
  ext i; fin_cases i <;> simp [uDilation4, mul_assoc]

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

lemma jacobianMat4_comp_uDilation4 {Φ : Vec4 → Vec4} {z : Vec4} (lam : ℝ)
    (hΦ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun w => Φ w μ) (uDilation4 lam z)) :
    jacobianMat4 (fun w => Φ (uDilation4 lam w)) z =
      jacobianMat4 Φ (uDilation4 lam z) * jacobianMat4 (uDilation4 lam) z := by
  ext μ j
  dsimp [jacobianMat4]
  rw [pderiv4_comp_vec4 (f := fun y => Φ y μ) (Φ := uDilation4 lam) (hΦ μ)
    ((contDiff_uDilation4 (n := 1) lam).differentiable one_ne_zero z) j,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rfl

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

/-- Composing an initial Boyer–Lindquist collar diffeomorphism `Φ₁` on the right with
`uDilation4 lam` (`lam > 0`) preserves `MapsStartToBoyerLindquistSphere4` identically. -/
theorem mapsStartToBoyerLindquistSphere4_comp_uDilation4 {v₁ vK₁ r₁ lam : ℝ}
    {Φ₁ : Bool → Vec4 → Vec4}
    (hdiff : ∀ (b : Bool) (X Y : ℝ), X ^ 2 + Y ^ 2 < 4 →
      ∀ μ : Fin 4, DifferentiableAt ℝ (fun w => Φ₁ b w μ) (mkVec4 0 v₁ X Y))
    (hmaps : MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ Φ₁) :
    MapsStartToBoyerLindquistSphere4 v₁ vK₁ r₁ (fun b w => Φ₁ b (uDilation4 lam w)) := by
  intro b X Y hXY
  let z := mkVec4 0 v₁ X Y
  have hz0 : z 0 = 0 := by simp [z]
  have hdz : uDilation4 lam z = z := uDilation4_at_zero lam hz0
  obtain ⟨hΦz, hJ11⟩ := hmaps b X Y hXY
  refine ⟨?_, ?_⟩
  · show Φ₁ b (uDilation4 lam z) = mkVec4 vK₁ r₁ X Y
    rw [hdz]; exact hΦz
  · show 0 < jacobianMat4 (fun w => Φ₁ b (uDilation4 lam w)) z 1 1
    rw [jacobianMat4_comp_uDilation4 lam (by rw [hdz]; exact hdiff b X Y hXY),
      hdz, jacobianMat4_uDilation4]
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using hJ11

/-- Pointwise pullback associativity `pullbackSym2_4 (Φ ∘ D_λ) g_K = pullbackSym2_4 D_λ (pullbackSym2_4 Φ g_K)`. -/
lemma pullbackSym2_4_comp_uDilation4 {Φ : Vec4 → Vec4} {g_K : Sym2Field4} {z : Vec4} (lam : ℝ)
    (hΦ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun w => Φ w μ) (uDilation4 lam z)) :
    pullbackSym2_4 (fun w => Φ (uDilation4 lam w)) g_K z =
      pullbackSym2_4 (uDilation4 lam) (pullbackSym2_4 Φ g_K) z := by
  simp only [pullbackSym2_4, jacobianMat4_comp_uDilation4 lam hΦ, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- **Two-Jet Collar Matching Transfer Under `uDilation4 lam` (`lam > 0`)**:
If `g_orig` matches `g_target` along `|v - v₀| < δ` via `Φ`, and `g_bridge` agrees on an open
neighborhood of the collar with `pullbackSym2_4 (uDilation4 lam) g_orig` (for example when
`g_orig = jetDoubleNullMetric4 J₁` and `g_bridge` matches `scaleUJetData4 lam J₁` to Stage 6!),
then `g_bridge` matches `g_target` along `|v - v₀| < δ` via `fun b w => Φ b (uDilation4 lam w)`. -/
theorem matchesMetricTwoJetAlong4_comp_uDilation4 {k : ℕ} {v₀ δ lam : ℝ}
    (hlam : 0 < lam)
    {g_orig g_bridge g_target : Bool → Sym2Field4}
    {U_orig U_bridge U_target : Bool → Set Vec4}
    {Φ : Bool → Vec4 → Vec4}
    (hM : MatchesMetricTwoJetAlong4 k v₀ δ g_orig g_target U_orig U_target Φ)
    (hU_bridge_open : ∀ b : Bool, IsOpen (U_bridge b))
    (hcollar_bridge : ∀ b : Bool,
      {z : Vec4 | z 0 = 0 ∧ |z 1 - v₀| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < 4} ⊆ U_bridge b)
    (hg_orig_cd : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiffOn ℝ 2 (fun w => g_orig b w μ ν) (U_orig b))
    (hg_target_cd : ∀ (b : Bool) (μ ν : Fin 4),
      ContDiffOn ℝ 2 (fun y => g_target b y μ ν) (U_target b))
    (hk2 : 3 ≤ k)
    (hjet_bridge : ∀ (b : Bool), ∀ z : Vec4,
      z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => g_bridge b w μ ν) z =
          iteratedFDeriv ℝ j
            (fun w => pullbackSym2_4 (uDilation4 lam) (g_orig b) w μ ν) z) :
    MatchesMetricTwoJetAlong4 k v₀ δ g_bridge g_target U_bridge U_target
      (fun b w => Φ b (uDilation4 lam w)) where
  delta_pos := hM.delta_pos
  collar_subset := hcollar_bridge
  open_nbhd_diffeo b := by
    obtain ⟨W, hW_open, hW_col, hW_sub, hΦ_cd, hΦ_maps, hΦ_det⟩ := hM.open_nbhd_diffeo b
    let W' := U_bridge b ∩ ((uDilation4 lam) ⁻¹' W)
    have hW'_open : IsOpen W' :=
      (hU_bridge_open b).inter (hW_open.preimage (contDiff_uDilation4 (n := 1) lam).continuous)
    refine ⟨W', hW'_open, ?_, inter_subset_left, ?_, ?_, ?_⟩
    · intro z hz
      refine ⟨hcollar_bridge b hz, ?_⟩
      show uDilation4 lam z ∈ W
      rw [uDilation4_at_zero lam hz.1]
      exact hW_col hz
    · exact hΦ_cd.comp (contDiff_uDilation4 lam).contDiffOn fun _ hw => hw.2
    · exact fun w hw => hΦ_maps hw.2
    · intro z hz
      have hΦ_diff : ∀ μ : Fin 4,
          DifferentiableAt ℝ (fun w => Φ b w μ) (uDilation4 lam z) := fun μ => by
        have h1 : (1 : WithTop ℕ∞) ≤ ((k : ℕ∞) : WithTop ℕ∞) :=
          WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
        exact (((coordCLM4 μ).contDiff.comp_contDiffOn (hΦ_cd.of_le h1)).contDiffAt
          (hW_open.mem_nhds hz.2)).differentiableAt one_ne_zero
      rw [jacobianMat4_comp_uDilation4 lam hΦ_diff, Matrix.det_mul, det_jacobianMat4_uDilation4]
      exact mul_pos (hΦ_det _ hz.2) hlam
  transition_intertwine z hz0 hzv hz14 hz4 := by
    have hst0 : (stereoTransition4 z) 0 = 0 := by simp [stereoTransition4, hz0]
    rw [uDilation4_at_zero lam hst0, uDilation4_at_zero lam hz0]
    exact hM.transition_intertwine z hz0 hzv hz14 hz4
  twoJet_eq b z hz0 hzv hz4 j hj μ ν := by
    rw [hjet_bridge b z hz0 hzv hz4 j hj μ ν]
    obtain ⟨W, hW_open, hW_col, hW_sub, hΦ_cd, hΦ_maps, _⟩ := hM.open_nbhd_diffeo b
    have hz_col : z ∈ {w : Vec4 | w 0 = 0 ∧ |w 1 - v₀| < δ ∧ (w 2) ^ 2 + (w 3) ^ 2 < 4} :=
      ⟨hz0, hzv, hz4⟩
    have hz_W : z ∈ W := hW_col hz_col
    have hdz : uDilation4 lam z = z := uDilation4_at_zero lam hz0
    let W_pre := ⇑(uDilation4CLM lam) ⁻¹' W
    have hW_pre_open : IsOpen W_pre :=
      hW_open.preimage (uDilation4CLM lam).continuous
    have hz_pre : z ∈ W_pre := by
      show uDilation4CLM lam z ∈ W
      rw [uDilation4CLM_apply, hdz]; exact hz_W
    have h3_le_k : (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((k : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk2)
    have hpb_Φ_cd : ∀ p q : Fin 4,
        ContDiffOn ℝ 2 (fun y => pullbackSym2_4 (Φ b) (g_target b) y p q) W :=
      fun p q => contDiffOn_pullbackSym2_4_nat 2 hW_open (hΦ_cd.of_le h3_le_k) hΦ_maps
        (hg_target_cd b) p q
    -- Pointwise on `W_pre`, `pullbackSym2_4 (Φ b ∘ D_λ) (g_target b)` equals
    -- `pullbackSym2_4 D_λ (pullbackSym2_4 (Φ b) (g_target b))`:
    have hev_pb :
        (fun w => pullbackSym2_4 (fun u => Φ b (uDilation4 lam u)) (g_target b) w μ ν) =ᶠ[𝓝 z]
        (fun w => pullbackSym2_4 (uDilation4 lam) (pullbackSym2_4 (Φ b) (g_target b)) w μ ν) := by
      filter_upwards [hW_pre_open.mem_nhds hz_pre] with w hw
      have hw_W : uDilation4 lam w ∈ W := by
        have hw' : uDilation4CLM lam w ∈ W := hw
        rwa [uDilation4CLM_apply] at hw'
      have hΦ_diff : ∀ α : Fin 4,
          DifferentiableAt ℝ (fun u => Φ b u α) (uDilation4 lam w) := fun α =>
        (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd.of_le h3_le_k)).contDiffAt
          (hW_open.mem_nhds hw_W)).differentiableAt (by decide)
      exact congr_fun (congr_fun (pullbackSym2_4_comp_uDilation4 lam hΦ_diff) μ) ν
    rw [(hev_pb.iteratedFDeriv ℝ j).eq_of_nhds]
    -- Furthermore, `pullbackSym2_4 (uDilation4 lam) H w μ ν` is a constant linear combination
    -- of `(H ∘ uDilation4CLM lam) w p q`!
    let c_scale : Fin 4 → ℝ := ![lam, 1, 1, 1]
    have hpb_D : ∀ (H : Sym2Field4) (w : Vec4),
        pullbackSym2_4 (uDilation4 lam) H w μ ν =
          (c_scale μ * c_scale ν) * H (uDilation4CLM lam w) μ ν := by
      intro H w
      rw [uDilation4CLM_apply]
      dsimp [pullbackSym2_4]
      rw [jacobianMat4_uDilation4]
      fin_cases μ <;> fin_cases ν <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, c_scale] <;> ring
    simp_rw [hpb_D]
    have hUz : W ∈ 𝓝 z := hW_open.mem_nhds hz_W
    have hcd1_on : ContDiffOn ℝ 2 (fun y => (c_scale μ * c_scale ν) * g_orig b y μ ν) W :=
      contDiffOn_const.mul ((hg_orig_cd b μ ν).mono hW_sub)
    have hcd2_on : ContDiffOn ℝ 2
        (fun y => (c_scale μ * c_scale ν) * pullbackSym2_4 (Φ b) (g_target b) y μ ν) W :=
      contDiffOn_const.mul (hpb_Φ_cd μ ν)
    have hj2 : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    have hrew1 :
        iteratedFDeriv ℝ j
          (fun w => (c_scale μ * c_scale ν) * g_orig b (uDilation4CLM lam w) μ ν) z =
        (iteratedFDerivWithin ℝ j
          (fun y => (c_scale μ * c_scale ν) * g_orig b y μ ν) W (uDilation4CLM lam z)).compContinuousLinearMap
          (fun _ => uDilation4CLM lam) := by
      rw [← iteratedFDerivWithin_of_isOpen j hW_pre_open hz_pre]
      exact (uDilation4CLM lam).iteratedFDerivWithin_comp_right hcd1_on
        hW_open.uniqueDiffOn hW_pre_open.uniqueDiffOn hz_pre hj2
    have hrew2 :
        iteratedFDeriv ℝ j
          (fun w => (c_scale μ * c_scale ν) *
            pullbackSym2_4 (Φ b) (g_target b) (uDilation4CLM lam w) μ ν) z =
        (iteratedFDerivWithin ℝ j
          (fun y => (c_scale μ * c_scale ν) * pullbackSym2_4 (Φ b) (g_target b) y μ ν) W
            (uDilation4CLM lam z)).compContinuousLinearMap
          (fun _ => uDilation4CLM lam) := by
      rw [← iteratedFDerivWithin_of_isOpen j hW_pre_open hz_pre]
      exact (uDilation4CLM lam).iteratedFDerivWithin_comp_right hcd2_on
        hW_open.uniqueDiffOn hW_pre_open.uniqueDiffOn hz_pre hj2
    rw [hrew1, hrew2, uDilation4CLM_apply, hdz,
      iteratedFDerivWithin_of_isOpen j hW_open hz_W,
      iteratedFDerivWithin_of_isOpen j hW_open hz_W]
    congr 1
    change iteratedFDeriv ℝ j ((c_scale μ * c_scale ν) • fun y => g_orig b y μ ν) z =
      iteratedFDeriv ℝ j ((c_scale μ * c_scale ν) •
        fun y => pullbackSym2_4 (Φ b) (g_target b) y μ ν) z
    have hc1_at : ContDiffAt ℝ (j : ℕ∞) (fun y => g_orig b y μ ν) z :=
      (((hg_orig_cd b μ ν).mono hW_sub).contDiffAt hUz).of_le hj2
    have hc2_at : ContDiffAt ℝ (j : ℕ∞) (fun y => pullbackSym2_4 (Φ b) (g_target b) y μ ν) z :=
      ((hpb_Φ_cd μ ν).contDiffAt hUz).of_le hj2
    ext m
    rw [iteratedFDeriv_const_smul_apply hc1_at, iteratedFDeriv_const_smul_apply hc2_at,
      hM.twoJet_eq b z hz0 hzv hz4 j hj μ ν]

/-! ### 2. Stage-0 `Ric_{1 1}` Invariance and Subextremal Kerr Event-Horizon Satisfiability Witness -/

/-- For any `C²` double-null jet `J` on `cylH4 v_lo v_hi`, `ricci4 (jetDoubleNullMetric4 J) z 1 1`
at `{z 0 = 0}` depends exclusively on the Stage-0 tangential fields `(Ω₀, g22, g23, g33)`
(`J.toStage0`). -/
theorem ricci4_toStage0_one_one_eq {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet0_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 =
      ricci4 (jetDoubleNullMetric4 J) z 1 1 := by
  have h10 := (ricci4_jet_toStage1_sub_toStage0 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0).1
  have h21 := ricci4_jet_toStage2_sub_toStage1 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0
    (μ := 1) (ν := 1) (by decide) (by decide)
  have h21_zero : stage2RicOp J J.k22 J.k23 J.k33 z 1 1 = 0 := by
    simp [stage2RicOp]
  rw [h21_zero] at h21
  have h32 := (ricci4_jet_toStage3_sub_toStage2 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0).1
    (μ := 1) (ν := 1) (by decide) (by decide)
  have hJ3 := ricci4_jet_sub_toStage3 hJ hΩ₀_pos hg22_pos hdet0_pos hz hz0 1 1
  simp only [Fin.isValue, Fin.reduceEq, and_self, or_self, ↓reduceIte] at hJ3
  linarith

/-- Along `{u = 0}`, the cubic collar jet `J = doubleNullCubicCollarJet4 hS hw1 w2_init` built from
any vacuum `OutgoingNullSliceData4` satisfies `ricci4 (jetDoubleNullMetric4 J) z μ ν = 0` for all
`μ, ν : Fin 4` (and in particular `ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 1 = 0`). -/
theorem doubleNullCubicCollarJet4_ricci_zero_on_H {v_lo v_hi v₀ κ : ℝ} {U_K : Set Vec4}
    {g_K : Sym2Field4} {Φ₀ : Vec4 → Vec4}
    (hS : OutgoingNullSliceData4 v_lo v_hi v₀ κ U_K g_K Φ₀)
    {w1_init w2_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 v_lo v_hi))
    (hw2 : ContDiffOn ℝ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) w2_init (cylH4 v_lo v_hi))
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) (μ ν : Fin 4) :
    ricci4 (jetDoubleNullMetric4 (doubleNullCubicCollarJet4 hS hw1 w2_init)) z μ ν = 0 := by
  let Φ := doubleNullCubicCollarPhi4 hS hw1 w2_init
  let J := doubleNullCubicCollarJet4 hS hw1 w2_init
  obtain ⟨hΦ_cd7, hJ_cd7, _⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hopen_cyl := isOpen_cylH4 v_lo v_hi
  have hJ_2 : JetDataContDiffOn4 2 v_lo v_hi J := hJ_cd7.of_le (by omega)
  have hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w := fun w _ =>
    collarOmega0_pos v₀ κ (projH4 w)
  have hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w := fun w hw =>
    hS.g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2 :=
    fun w hw => hS.det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  obtain ⟨hΦz, _, _, hdetΦz, hosc0, hosc1, hosc2, _⟩ :=
    doubleNullCubicCollar_osculation_at hS hw1 hw2 hz hz0
  -- Open neighborhood of `z` on which `Φ w ∈ U_K` and `det DΦ(w) > 0`:
  have h3_le_7 : (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
  have hΦ_3 : ContDiffOn ℝ 3 Φ (cylH4 v_lo v_hi) := hΦ_cd7.of_le h3_le_7
  let Ω_Φ := {w ∈ cylH4 v_lo v_hi | Φ w ∈ U_K}
  have hΩ_Φ_open : IsOpen Ω_Φ :=
    isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_3.continuousOn
  have hz_Ω : z ∈ Ω_Φ := ⟨hz, by dsimp only [Φ]; rw [hΦz]; exact hS.Φ₀_maps hz⟩
  let h_t := pullbackSym2_4 Φ g_K
  have hht_cd2 : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun w => h_t w a b) Ω_Φ := fun a b =>
    contDiffOn_pullbackSym2_4_nat 2 hΩ_Φ_open
      ((hΦ_cd7.of_le h3_le_7).mono fun _ hw => hw.1)
      (fun _ hw => hw.2) (fun α β => hS.gK_cd 2 α β) a b
  have hM_cd2 : ∀ a b : Fin 4,
      ContDiffOn ℝ 2 (fun w => jetDoubleNullMetric4 J w a b) (cylH4 v_lo v_hi) :=
    fun a b => contDiffOn_jetDoubleNullMetric4 hJ_2 a b
  -- Since `(h_t - M)` and its first two `u`-derivatives vanish along `{w ∈ Ω_Φ | w 0 = 0}`, all
  -- coordinate partial derivatives up to order 2 at `z` agree!
  have hjet2 : MetricJet2EqAt4 (jetDoubleNullMetric4 J) h_t z := by
    have h0_all : ∀ (a b : Fin 4), ∀ w ∈ Ω_Φ, w 0 = 0 →
        jetDoubleNullMetric4 J w a b = h_t w a b := fun a b w hw hw0 =>
      ((doubleNullCubicCollar_osculation_at hS hw1 hw2 hw.1 hw0).2.2.2.2.1 a b).symm
    have h1_u_all : ∀ (a b : Fin 4), ∀ w ∈ Ω_Φ, w 0 = 0 →
        pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b) w =
          pderiv4 0 (fun u => h_t u a b) w := fun a b w hw hw0 =>
      ((doubleNullCubicCollar_osculation_at hS hw1 hw2 hw.1 hw0).2.2.2.2.2.1 a b).symm
    have h2_uu_all : ∀ (a b : Fin 4),
        pderiv4 0 (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z =
          pderiv4 0 (pderiv4 0 (fun u => h_t u a b)) z := fun a b => (hosc2 a b).symm
    refine ⟨Matrix.ext fun a b => h0_all a b z hz_Ω hz0, ?_, ?_⟩
    · intro k a b
      by_cases hk0 : k = 0
      · subst hk0; exact h1_u_all a b z hz_Ω hz0
      · exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h0_all a b) hz_Ω hz0
          (((hM_cd2 a b).mono fun _ hw => hw.1).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω) |>.differentiableAt (by decide))
          ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω) |>.differentiableAt (by decide))
          hk0
    · intro k l a b
      by_cases hl0 : l = 0
      · subst hl0
        by_cases hk0 : k = 0
        · subst hk0; exact h2_uu_all a b
        · have hd1 : DifferentiableAt ℝ (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h1_u_all a b) hz_Ω hz0 hd1 hd2 hk0
      · -- Differentiate `pderiv4 l` first; if `k = 0`, commute `pderiv4 0 (pderiv4 l ·)` to `pderiv4 l (pderiv4 0 ·)`!
        by_cases hk0 : k = 0
        · subst hk0
          rw [pderiv4_comm 0 l ((hM_cd2 a b).contDiffAt (hopen_cyl.mem_nhds hz)),
              pderiv4_comm 0 l ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω))]
          have hd1 : DifferentiableAt ℝ (pderiv4 0 (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 0 (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 0 hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h1_u_all a b) hz_Ω hz0 hd1 hd2 hl0
        · have h1_l : ∀ w ∈ Ω_Φ, w 0 = 0 →
              pderiv4 l (fun u => jetDoubleNullMetric4 J u a b) w =
                pderiv4 l (fun u => h_t u a b) w := fun w hw hw0 =>
            pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open (h0_all a b) hw hw0
              (((hM_cd2 a b).mono fun _ hu => hu.1).contDiffAt (hΩ_Φ_open.mem_nhds hw) |>.differentiableAt (by decide))
              ((hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hw) |>.differentiableAt (by decide))
              hl0
          have hd1 : DifferentiableAt ℝ (pderiv4 l (fun u => jetDoubleNullMetric4 J u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 l hopen_cyl (hM_cd2 a b) |>.contDiffAt
              (hopen_cyl.mem_nhds hz)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (pderiv4 l (fun u => h_t u a b)) z :=
            (contDiffOn_pderiv4_of_open 1 l hΩ_Φ_open (hht_cd2 a b) |>.contDiffAt
              (hΩ_Φ_open.mem_nhds hz_Ω)).differentiableAt one_ne_zero
          exact pderiv4_eq_on_H_of_eq_on_H hΩ_Φ_open h1_l hz_Ω hz0 hd1 hd2 hk0
  have hdet_M : (jetDoubleNullMetric4 J z).det ≠ 0 :=
    det_jetDoubleNullMetric4_ne_zero hΩ_pos
      (mem_jetDoubleNullDomain4_of_zero hz hz0 (hg22_pos z hz) (hdet_pos z hz))
  rw [ricci4_eq_of_jet2_eq
    (fun a b => (hM_cd2 a b).contDiffAt (hopen_cyl.mem_nhds hz))
    (fun a b => (hht_cd2 a b).contDiffAt (hΩ_Φ_open.mem_nhds hz_Ω))
    hdet_M hjet2 μ ν]
  rw [ricci4_pullback_on hΩ_Φ_open hS.isOpen_UK (fun _ hw => hw.2)
    (hΦ_3.mono fun _ hw => hw.1) (fun α β => hS.gK_cd 2 α β) hS.gK_symm hz_Ω
    (isUnit_iff_ne_zero.mpr (ne_of_gt hdetΦz))
    (isUnit_iff_ne_zero.mpr (hS.gK_det _ hz_Ω.2)) μ ν]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  rw [hS.gK_ric (Φ z) hz_Ω.2 α β, zero_mul, zero_mul]

/-- **Subextremal Kerr Event-Horizon Satisfiability Witness (`kerrHorizon_characteristicVacuumBridge4`)**:
For every regularity `k ≥ 4`, every interval `[v₁, v₃]` (`v₁ < v₃`), every collar half-width
`0 < δ ≤ 1 / 2`, and every subextremal Kerr black hole `(M_f, a_f)` (`0 < M_f`, `|a_f| ≤ M_f`,
in particular all subextremal spins `|a_f| < M_f`), the exact stationary Kerr event horizon in
double-null gauge produces a global two-chart `C^k` 4D Lorentzian double-null characteristic vacuum
bridge `CharacteristicVacuumBridge4 k v₁ v₃` satisfying both `MatchesMetricTwoJetAlong4 k v₃ δ` and
`MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f`. -/
theorem kerrHorizon_characteristicVacuumBridge4 {k : ℕ} (hk : 4 ≤ k)
    {v₁ v₃ δ M_f a_f : ℝ} (hv₁₃ : v₁ < v₃) (hδ : 0 < δ)
    (hM : 0 < M_f) (ha : |a_f| ≤ M_f) :
    ∃ (g : Bool → Sym2Field4) (U : Bool → Set Vec4) (Φ₃ : Bool → Vec4 → Vec4),
      CharacteristicVacuumBridge4 k v₁ v₃ g U ∧
      MatchesMetricTwoJetAlong4 k v₃ δ g
        (fun b => kerrIngoingPolarMetric4 b M_f a_f) U
        (fun _ => kerrPositiveRadiusDomain4) Φ₃ ∧
      MapsEndToSubextremalKerrHorizon4 v₃ δ M_f a_f Φ₃ := by
  let v_lo := min v₁ (v₃ - δ) - 1
  let v_hi := v₃ + δ + 1
  have hv_lo_v1 : v_lo < v₁ := by dsimp [v_lo]; linarith [min_le_left v₁ (v₃ - δ)]
  have hv_lo_δ : v_lo ≤ v₃ - δ := by dsimp [v_lo]; linarith [min_le_right v₁ (v₃ - δ)]
  have hv_hi_δ : v₃ + δ ≤ v_hi := by dsimp [v_hi]; linarith
  have hv3_hi : v₃ < v_hi := by dsimp [v_hi]; linarith
  have hv₃_mem : v₃ ∈ Ioo v_lo v_hi := ⟨by linarith, by linarith⟩
  -- Build the end collar jet `J_end` at high regularity `k' = k + 17` (`C^{k + 21}`):
  have hk' : 3 ≤ k + 17 := by omega
  have hspec_end := horizonCollarEnd_spec (k := k + 17) hk'
    (v_lo := v_lo) (v_hi := v_hi) (v_lo' := v_lo) (v_hi' := v_hi) (v₃ := v₃) (δ := δ)
    hδ hv_lo_δ hv_hi_δ hv_lo_δ hv_hi_δ hM ha
    (w1_init := fun _ _ => 0) (w2_init := fun _ _ => 0)
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  dsimp only at hspec_end
  let hS := fun b => horizonOutgoingSliceData4 hv₃_mem hM ha b
  let Φ₃ := fun b => doubleNullCubicCollarPhi4 (r := k + 17) (hS b)
    (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)
  let J_end := fun b => doubleNullCubicCollarJet4 (r := k + 17) (hS b)
    (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)
  obtain ⟨hcd_end, hht_end, hst_end, hmaps_end, _⟩ := hspec_end
  -- Package `J_end b` as `VacuumJetInitialData4` of class `C^{k + 17}` on `cylH4 v_lo v_hi`:
  let I_H : Bool → VacuumJetInitialData4 := fun b =>
    { Ω₀       := (J_end b).Ω₀
      g22      := (J_end b).g22
      g23      := (J_end b).g23
      g33      := (J_end b).g33
      b12_init := (J_end b).b12
      b13_init := (J_end b).b13
      k22_init := (J_end b).k22
      k23_init := (J_end b).k23
      k33_init := (J_end b).k33
      w1_init  := (J_end b).w1
      h22_init := (J_end b).h22
      h23_init := (J_end b).h23
      w2_init  := (J_end b).w2 }
  have hI_cd : ∀ b : Bool, VacuumJetInitialContDiffOn4 (k + 17) v_lo v_hi (I_H b) := fun b => by
    have hJe := (hcd_end b).2.1.of_le (by omega : k + 17 ≤ k + 17 + 4)
    exact ⟨hJe.hΩ₀, hJe.hg22, hJe.hg23, hJe.hg33, hJe.hb12, hJe.hb13,
      hJe.hk22, hJe.hk23, hJe.hk33, hJe.hw1, hJe.hh22, hJe.hh23, hJe.hw2⟩
  have hΩ_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (I_H b).Ω₀ w := fun _ w _ =>
    collarOmega0_pos v₃ (kerrSurfaceGravity M_f a_f) (projH4 w)
  have hg22_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (I_H b).g22 w := fun b w hw =>
    (hS b).g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hdet_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi,
      0 < (I_H b).g22 w * (I_H b).g33 w - ((I_H b).g23 w) ^ 2 := fun b w hw =>
    (hS b).det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
  have hRay : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ricci4 (jetDoubleNullMetric4 (solveVacuumStage0 (I_H b))) w 1 1 = 0 := by
    intro b w hw hw0
    have hJe_2 : JetDataContDiffOn4 2 v_lo v_hi (J_end b) :=
      (hcd_end b).2.1.of_le (by omega)
    have hst0_eq : solveVacuumStage0 (I_H b) = (J_end b).toStage0 := by
      dsimp [solveVacuumStage0, stage0JetData4, I_H, J_end, doubleNullCubicCollarJet4,
        DoubleNullJetData4.toStage0]
      congr <;> ext z <;> simp [collarG22, collarG23, collarG33, projH4_idem]
    rw [hst0_eq, ricci4_toStage0_one_one_eq hJe_2 (hΩ_pos b) (hg22_pos b) (hdet_pos b) hw hw0]
    exact doubleNullCubicCollarJet4_ricci_zero_on_H (hS b)
      (w1_init := fun _ => 0) (w2_init := fun _ => 0)
      contDiffOn_const contDiffOn_const hw hw0 1 1
  let J_vac := fun b => solveDoubleNullVacuumJet hv₃_mem (I_H b) (hI_cd b)
    (hΩ_pos b) (hg22_pos b) (hdet_pos b)
  have hvac_spec := fun b => solveDoubleNullVacuumJet_spec (by omega : 3 ≤ k) hv₃_mem
    (I_H b) (hI_cd b) (hΩ_pos b) (hg22_pos b) (hdet_pos b) (hRay b)
  have hJ_k : ∀ b : Bool, JetDataContDiffOn4 k v_lo v_hi (J_vac b) := fun b => (hvac_spec b).1
  have hJ_3 : ∀ b : Bool, JetDataContDiffOn4 3 v_lo v_hi (J_vac b) := fun b =>
    (hJ_k b).of_le (by omega)
  have hΩ_v : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J_vac b).Ω₀ w := fun b w hw => by
    rw [((hvac_spec b).2.1 w).1]; exact hΩ_pos b _ (projH4_mem_cylH4.mpr hw)
  have hg22_v : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J_vac b).g22 w := fun b w hw => by
    rw [((hvac_spec b).2.1 w).2.1]; exact hg22_pos b _ (projH4_mem_cylH4.mpr hw)
  have hdet_v : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi,
      0 < (J_vac b).g22 w * (J_vac b).g33 w - ((J_vac b).g23 w) ^ 2 := fun b w hw => by
    obtain ⟨_, e2, e3, e4⟩ := (hvac_spec b).2.1 w
    rw [e2, e3, e4]; exact hdet_pos b _ (projH4_mem_cylH4.mpr hw)
  have hproj_v : ∀ b : Bool, JetDataProjInvOn4 (cylH4 v_lo v_hi) (J_vac b) := fun b w _ => by
    obtain ⟨e1, e2, e3, e4⟩ := (hvac_spec b).2.1 w
    obtain ⟨e1', e2', e3', e4'⟩ := (hvac_spec b).2.1 (projH4 w)
    rw [projH4_idem] at e1' e2' e3' e4'
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ :=
      (hvac_spec b).2.2.1 w
    exact ⟨e1'.trans e1.symm, e2'.trans e2.symm, e3'.trans e3.symm, e4'.trans e4.symm,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩
  have hRic_v : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J_vac b)) z μ ν = 0 :=
    fun b => (hvac_spec b).2.2.2.2.1
  have hcov_v : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ α μ ν : Fin 4, covDerivRicci4 (jetDoubleNullMetric4 (J_vac b)) z α μ ν = 0 :=
    fun b => (hvac_spec b).2.2.2.2.2
  have hdRic_v : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 (J_vac b)) u μ ν) z = 0 := by
    intro b z hz hz0 μ ν
    have hc := hcov_v b z hz hz0 0 μ ν
    unfold covDerivRicci4 at hc
    simp only [hRic_v b z hz hz0, mul_zero, Finset.sum_const_zero, sub_zero] at hc
    exact hc
  have hst0_agree : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi,
      (J_vac b).Ω₀ w = (J_end b).Ω₀ w ∧ (J_vac b).g22 w = (J_end b).g22 w ∧
      (J_vac b).g23 w = (J_end b).g23 w ∧ (J_vac b).g33 w = (J_end b).g33 w := by
    intro b w hw
    obtain ⟨e1, e2, e3, e4⟩ := (hvac_spec b).2.1 w
    obtain ⟨p1, p2, p3, p4, _⟩ := (hcd_end b).2.2 w hw
    exact ⟨e1.trans p1, e2.trans p2, e3.trans p3, e4.trans p4⟩
  have hinit_agree : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₃ →
      (J_vac b).b12 w = (J_end b).b12 w ∧ (J_vac b).b13 w = (J_end b).b13 w ∧
      (J_vac b).k22 w = (J_end b).k22 w ∧ (J_vac b).k23 w = (J_end b).k23 w ∧
      (J_vac b).k33 w = (J_end b).k33 w ∧ (J_vac b).w1 w = (J_end b).w1 w ∧
      (J_vac b).h22 w = (J_end b).h22 w ∧ (J_vac b).h23 w = (J_end b).h23 w ∧
      (J_vac b).w2 w = (J_end b).w2 w :=
    fun b w hw hw0 hw1 => (hvac_spec b).2.2.2.1 w hw hw0 hw1
  -- Half-turn invariance and North-South transition compatibility of `J_vac`:
  have hhalf_v : ∀ (b : Bool), ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J_vac b),
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J_vac b) ∧
      pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 (J_vac b)) z =
        jetDoubleNullMetric4 (J_vac b) z := fun b =>
    (halfTurnPolar4_invariant_of_vacuum_jet hv₃_mem (hJ_3 b) (hΩ_v b) (hg22_v b) (hdet_v b)
      (hproj_v b)
      (fun w hw => by
        have hw' := halfTurnPolar4_mem_cylH4.mpr hw
        obtain ⟨a1, a2, a3, a4⟩ := hst0_agree b w hw
        obtain ⟨b1, b2, b3, b4⟩ := hst0_agree b (halfTurnPolar4 w) hw'
        obtain ⟨c1, c2, c3, c4⟩ := (hht_end b).1 w hw
        exact ⟨b1.trans (c1.trans a1.symm), b2.trans (c2.trans a2.symm),
          b3.trans (c3.trans a3.symm), b4.trans (c4.trans a4.symm)⟩)
      (fun w hw hw0 hw1 => by
        have hw' := halfTurnPolar4_mem_cylH4.mpr hw
        have hw'0 : (halfTurnPolar4 w) 0 = 0 := by simp [halfTurnPolar4, hw0]
        have hw'1 : (halfTurnPolar4 w) 1 = v₃ := by simp [halfTurnPolar4, hw1]
        have hi := hinit_agree b w hw hw0 hw1
        have hi' := hinit_agree b (halfTurnPolar4 w) hw' hw'0 hw'1
        have ht := (hht_end b).2 w hw hw0 hw1
        exact ⟨by linarith [hi.1, hi'.1, ht.1],
               by linarith [hi.2.1, hi'.2.1, ht.2.1],
               by linarith [hi.2.2.1, hi'.2.2.1, ht.2.2.1],
               by linarith [hi.2.2.2.1, hi'.2.2.2.1, ht.2.2.2.1],
               by linarith [hi.2.2.2.2.1, hi'.2.2.2.2.1, ht.2.2.2.2.1],
               by linarith [hi.2.2.2.2.2.1, hi'.2.2.2.2.2.1, ht.2.2.2.2.2.1],
               by linarith [hi.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.1],
               by linarith [hi.2.2.2.2.2.2.2.1, hi'.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1],
               by linarith [hi.2.2.2.2.2.2.2.2, hi'.2.2.2.2.2.2.2.2, ht.2.2.2.2.2.2.2.2]⟩)
      (hRic_v b) (hdRic_v b)).2
  -- By `doubleNullCubicCollar_twoJet_match`, `J_vac b` and `J_end b` agree in all 16 Stage-6 fields
  -- (including `h33`!) on `cylH4 (v₃ - δ) (v₃ + δ)`:
  have heq6 : ∀ b : Bool, JetDataEqOnStage6_4 (cylH4 (v₃ - δ) (v₃ + δ)) (J_vac b) (J_end b) :=
    fun b =>
      (doubleNullCubicCollar_twoJet_match (k := k + 17) hk'
        hδ hv_lo_δ hv_hi_δ hv_lo_δ hv_hi_δ (hS b)
        (w1_init := fun _ => 0) (w2_init := fun _ => 0)
        contDiffOn_const contDiffOn_const
        (hJ_3 b) (hΩ_v b) (hg22_v b) (hdet_v b) (hproj_v b)
        (hRic_v b)
        (fun w hw hw0 => ⟨hdRic_v b w hw hw0 2 2, hdRic_v b w hw hw0 2 3, hdRic_v b w hw hw0 0 1⟩)
        (fun w hw => hst0_agree b w ⟨⟨lt_of_le_of_lt hv_lo_δ hw.1.1,
          lt_of_lt_of_le hw.1.2 hv_hi_δ⟩, hw.2⟩)
        (fun w hw hw0 hw1 => hinit_agree b w ⟨⟨lt_of_le_of_lt hv_lo_δ hw.1.1,
          lt_of_lt_of_le hw.1.2 hv_hi_δ⟩, hw.2⟩ hw0 hw1)).2.1
  have htrans_v : ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J_vac true),
      (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J_vac false) →
      pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 (J_vac false)) z =
        jetDoubleNullMetric4 (J_vac true) z :=
    (stereoTransition4_compat_of_vacuum_jets hv₃_mem (hJ_3 true) (hJ_3 false)
      (hΩ_v true) (hg22_v true) (hdet_v true) (hΩ_v false) (hg22_v false) (hdet_v false)
      (hproj_v true) (hproj_v false)
      (fun w hw => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        obtain ⟨a1, a2, a3, a4⟩ := hst0_agree true w hw_c
        obtain ⟨b1, b2, b3, b4⟩ := hst0_agree false (stereoTransition4 w) hSw_c
        obtain ⟨c1, c2, c3, c4⟩ := hst_end.1 w hw
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
          at c1 c2 c3 c4 ⊢
        refine ⟨a1.trans (c1.trans b1.symm),
                a2.trans (c2.trans (by rw [b2, b3, b4])),
                a3.trans (c3.trans (by rw [b2, b3, b4])),
                a4.trans (c4.trans (by rw [b2, b3, b4]))⟩)
      (fun w hw hw0 hw1 => by
        have hw_c := hw.1
        have hSw_c := (stereoTransition4_mem_cylH4_of_annulus hw).1
        have hSw_δ : stereoTransition4 w ∈ cylH4 (v₃ - δ) (v₃ + δ) :=
          ⟨⟨by simp [stereoTransition4, hw1]; linarith,
            by simp [stereoTransition4, hw1]; linarith⟩, hSw_c.2⟩
        have hiN := hinit_agree true w hw_c hw0 hw1
        obtain ⟨_, _, _, _, e5, e6, e7, e8, e9, e10, _, _, e13, e14, e15, e16⟩ :=
          heq6 false (stereoTransition4 w) hSw_δ
        have hst := hst_end.2 w hw hw0 hw1
        dsimp [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3] at hst ⊢
        refine ⟨hiN.1.trans (hst.1.trans (by rw [e5, e6])),
                hiN.2.1.trans (hst.2.1.trans (by rw [e5, e6])),
                hiN.2.2.1.trans (hst.2.2.1.trans (by rw [e7, e8, e9])),
                hiN.2.2.2.1.trans (hst.2.2.2.1.trans (by rw [e7, e8, e9])),
                hiN.2.2.2.2.1.trans (hst.2.2.2.2.1.trans (by rw [e7, e8, e9])),
                hiN.2.2.2.2.2.1.trans (hst.2.2.2.2.2.1.trans e10.symm),
                hiN.2.2.2.2.2.2.1.trans (hst.2.2.2.2.2.2.1.trans (by rw [e13, e14, e15])),
                hiN.2.2.2.2.2.2.2.1.trans (hst.2.2.2.2.2.2.2.1.trans (by rw [e13, e14, e15])),
                hiN.2.2.2.2.2.2.2.2.trans (hst.2.2.2.2.2.2.2.2.trans e16.symm)⟩)
      (hRic_v true) (hRic_v false) (hdRic_v true) (hdRic_v false)).2
  -- Obtain `MatchesMetricTwoJetAlong4 k v₃ δ` at regularity `k` (`3 ≤ k`):
  have hspec_end_k := horizonCollarEnd_spec (k := k) (by omega : 3 ≤ k)
    (v_lo := v_lo) (v_hi := v_hi) (v_lo' := v_lo) (v_hi' := v_hi) (v₃ := v₃) (δ := δ)
    hδ hv_lo_δ hv_hi_δ hv_lo_δ hv_hi_δ hM ha
    (w1_init := fun _ _ => 0) (w2_init := fun _ _ => 0)
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  dsimp only at hspec_end_k
  have hmatch_k : MatchesMetricTwoJetAlong4 k v₃ δ
      (fun b => jetDoubleNullMetric4 (J_vac b))
      (fun b => kerrIngoingPolarMetric4 b M_f a_f)
      (fun b => jetDoubleNullDomain4 v_lo v_hi (J_vac b))
      (fun _ => kerrPositiveRadiusDomain4)
      (fun b => doubleNullCubicCollarPhi4 (r := k) (hS b)
        (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0)) :=
    hspec_end_k.2.2.2.2
      hJ_3 hΩ_v hg22_v hdet_v hproj_v hRic_v
      (fun b w hw hw0 => ⟨hdRic_v b w hw hw0 2 2, hdRic_v b w hw hw0 2 3, hdRic_v b w hw hw0 0 1⟩)
      (fun b w hw => hst0_agree b w ⟨⟨lt_of_le_of_lt hv_lo_δ hw.1.1,
        lt_of_lt_of_le hw.1.2 hv_hi_δ⟩, hw.2⟩)
      (fun b w hw hw0 hw1 => hinit_agree b w ⟨⟨lt_of_le_of_lt hv_lo_δ hw.1.1,
        lt_of_lt_of_le hw.1.2 hv_hi_δ⟩, hw.2⟩ hw0 hw1)
  refine ⟨fun b => jetDoubleNullMetric4 (J_vac b),
    fun b => jetDoubleNullDomain4 v_lo v_hi (J_vac b),
    fun b => doubleNullCubicCollarPhi4 (r := k) (hS b)
      (w1_init := fun _ => 0) contDiffOn_const (fun _ => 0),
    characteristicVacuumBridge4_of_vacuum_jets hv_lo_v1 hv₁₃ hv3_hi
      hJ_k hΩ_v hg22_v hdet_v htrans_v hhalf_v hRic_v hcov_v,
    hmatch_k,
    hspec_end_k.2.2.2.1⟩

/-! ### 3. Unit-Determinant Sphere Calculus, Algebraic Raychaudhuri Solver, and Horizon Deceleration -/

/-! #### 3.1 Unit-Determinant Conformal Sphere Metric Parameterization and Cholesky Shear Pulses -/

lemma pderiv4_hasDerivAt {f : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ => f (z + t • basisVec4 μ)) (pderiv4 μ f z) 0 := by
  have hz0 : z + (0 : ℝ) • basisVec4 μ = z := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • basisVec4 μ) := by
    rw [hz0]; exact hf.hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_shift_basisVec4 z μ 0)

lemma pderiv4_div {f g : Vec4 → ℝ} {z : Vec4}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hg0 : g z ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun w => f w / g w) z =
      (pderiv4 μ f z * g z - f z * pderiv4 μ g z) / (g z) ^ 2 :=
  pderiv4_div_of_ne hf hg hg0 μ

/-- Round unit-sphere area density `4 / (1 + X² + Y²)²` lifted to `Vec4` via `(z 2, z 3)`. -/
def roundWeight4 (z : Vec4) : ℝ :=
  roundAreaWeight2 (z 2, z 3)

lemma roundWeight4_pos (z : Vec4) : 0 < roundWeight4 z :=
  roundAreaWeight2_pos (z 2, z 3)

lemma roundWeight4_ne_zero (z : Vec4) : roundWeight4 z ≠ 0 :=
  ne_of_gt (roundWeight4_pos z)

@[simp] lemma roundWeight4_projH4 (z : Vec4) : roundWeight4 (projH4 z) = roundWeight4 z := by
  simp [roundWeight4, projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]

@[simp] lemma roundWeight4_halfTurnPolar4 (z : Vec4) :
    roundWeight4 (halfTurnPolar4 z) = roundWeight4 z := by
  simp [roundWeight4, roundAreaWeight2, normSq2, halfTurnPolar4]

lemma contDiff_roundWeight4 {n : WithTop ℕ∞} : ContDiff ℝ n roundWeight4 := by
  have h2 : ContDiff ℝ n (fun z : Vec4 => (z 2, z 3)) :=
    (coordCLM4 2).contDiff.prodMk (coordCLM4 3).contDiff
  have htop : ContDiff ℝ (⊤ : WithTop ℕ∞) roundAreaWeight2 := by
    unfold roundAreaWeight2 normSq2
    refine contDiff_const.div ((contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).pow 2) ?_
    intro p; positivity
  exact (htop.of_le le_top).comp h2

/-- `(2, 2)` component of the unit-round-determinant sphere metric parameterized by `(c₁, c₂) : Vec4 → ℝ`. -/
def unitDetM22 (c₁ c₂ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  roundWeight4 z * (Real.sqrt (1 + (c₁ z) ^ 2 + (c₂ z) ^ 2) + c₁ z)

/-- `(2, 3)` component of the unit-round-determinant sphere metric parameterized by `(c₁, c₂) : Vec4 → ℝ`. -/
def unitDetM23 (c₂ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  roundWeight4 z * c₂ z

/-- `(3, 3)` component of the unit-round-determinant sphere metric parameterized by `(c₁, c₂) : Vec4 → ℝ`. -/
def unitDetM33 (c₁ c₂ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  roundWeight4 z * (Real.sqrt (1 + (c₁ z) ^ 2 + (c₂ z) ^ 2) - c₁ z)

lemma unitDetM22_pos (c₁ c₂ : Vec4 → ℝ) (z : Vec4) : 0 < unitDetM22 c₁ c₂ z := by
  unfold unitDetM22
  refine mul_pos (roundWeight4_pos z) ?_
  have hlt : |c₁ z| < Real.sqrt (1 + (c₁ z) ^ 2 + (c₂ z) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg (c₂ z)])
  linarith [neg_abs_le (c₁ z)]

lemma unitDetM_det_eq (c₁ c₂ : Vec4 → ℝ) (z : Vec4) :
    unitDetM22 c₁ c₂ z * unitDetM33 c₁ c₂ z - (unitDetM23 c₂ z) ^ 2 = (roundWeight4 z) ^ 2 := by
  unfold unitDetM22 unitDetM23 unitDetM33
  have hsq : (Real.sqrt (1 + (c₁ z) ^ 2 + (c₂ z) ^ 2)) ^ 2 = 1 + (c₁ z) ^ 2 + (c₂ z) ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hsq]

lemma unitDetM_det_pos (c₁ c₂ : Vec4 → ℝ) (z : Vec4) :
    0 < unitDetM22 c₁ c₂ z * unitDetM33 c₁ c₂ z - (unitDetM23 c₂ z) ^ 2 := by
  rw [unitDetM_det_eq]; exact sq_pos_of_pos (roundWeight4_pos z)

lemma contDiffOn_unitDetM {n : WithTop ℕ∞} {S : Set Vec4} {c₁ c₂ : Vec4 → ℝ}
    (hc₁ : ContDiffOn ℝ n c₁ S) (hc₂ : ContDiffOn ℝ n c₂ S) :
    ContDiffOn ℝ n (unitDetM22 c₁ c₂) S ∧
    ContDiffOn ℝ n (unitDetM23 c₂) S ∧
    ContDiffOn ℝ n (unitDetM33 c₁ c₂) S := by
  have hrad : ContDiffOn ℝ n (fun z => 1 + (c₁ z) ^ 2 + (c₂ z) ^ 2) S :=
    (contDiffOn_const.add (hc₁.pow 2)).add (hc₂.pow 2)
  have hsq : ContDiffOn ℝ n (fun z => Real.sqrt (1 + (c₁ z) ^ 2 + (c₂ z) ^ 2)) S :=
    hrad.sqrt fun z _ => by positivity
  have hrw : ContDiffOn ℝ n roundWeight4 S := contDiff_roundWeight4.contDiffOn
  exact ⟨hrw.mul (hsq.add hc₁), hrw.mul hc₂, hrw.mul (hsq.sub hc₁)⟩

/-- Because `unitDetM` has `v`-independent determinant `(roundWeight4 z)²`, its longitudinal
determinant derivative `m33 * ∂_v m22 + m22 * ∂_v m33 - 2 * m23 * ∂_v m23` vanishes identically. -/
lemma unitDetM_v_det_zero {S : Set Vec4} (hS : IsOpen S) {c₁ c₂ : Vec4 → ℝ}
    (hc₁ : ContDiffOn ℝ 1 c₁ S) (hc₂ : ContDiffOn ℝ 1 c₂ S) {z : Vec4} (hz : z ∈ S) :
    unitDetM33 c₁ c₂ z * pderiv4 1 (unitDetM22 c₁ c₂) z +
      unitDetM22 c₁ c₂ z * pderiv4 1 (unitDetM33 c₁ c₂) z -
      2 * unitDetM23 c₂ z * pderiv4 1 (unitDetM23 c₂) z = 0 := by
  obtain ⟨hm22, hm23, hm33⟩ := contDiffOn_unitDetM hc₁ hc₂
  have hd22 : DifferentiableAt ℝ (unitDetM22 c₁ c₂) z :=
    (hm22.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hd23 : DifferentiableAt ℝ (unitDetM23 c₂) z :=
    (hm23.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hd33 : DifferentiableAt ℝ (unitDetM33 c₁ c₂) z :=
    (hm33.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hdet_deriv :
      pderiv4 1 (fun w => unitDetM22 c₁ c₂ w * unitDetM33 c₁ c₂ w - (unitDetM23 c₂ w) ^ 2) z =
      unitDetM33 c₁ c₂ z * pderiv4 1 (unitDetM22 c₁ c₂) z +
        unitDetM22 c₁ c₂ z * pderiv4 1 (unitDetM33 c₁ c₂) z -
        2 * unitDetM23 c₂ z * pderiv4 1 (unitDetM23 c₂) z := by
    have hsq23 : (fun w => (unitDetM23 c₂ w) ^ 2) = fun w => unitDetM23 c₂ w * unitDetM23 c₂ w := by
      ext w; ring
    rw [pderiv4_sub (hd22.fun_mul hd33) (by rw [hsq23]; exact hd23.fun_mul hd23) 1,
      pderiv4_mul hd22 hd33 1]
    have hp23 : pderiv4 1 (fun w => (unitDetM23 c₂ w) ^ 2) z =
        2 * unitDetM23 c₂ z * pderiv4 1 (unitDetM23 c₂) z := by
      rw [hsq23, pderiv4_mul hd23 hd23 1]; ring
    rw [hp23]; ring
  have hconst_v :
      pderiv4 1 (fun w => unitDetM22 c₁ c₂ w * unitDetM33 c₁ c₂ w - (unitDetM23 c₂ w) ^ 2) z = 0 := by
    simp_rw [unitDetM_det_eq]
    have hdrw : DifferentiableAt ℝ (fun w : Vec4 => (roundWeight4 w) ^ 2) z :=
      ((contDiff_roundWeight4 (n := 1)).pow 2).differentiable one_ne_zero z
    refine pderiv4_eq_of_hasDerivAt hdrw ?_
    have hsh : (fun t : ℝ => (roundWeight4 (z + t • basisVec4 1)) ^ 2) =
        fun _ : ℝ => (roundWeight4 z) ^ 2 := by
      ext t; simp [roundWeight4, basisVec4_apply]
    rw [hsh]; exact hasDerivAt_const 0 _
  linarith

/-- Conformal area radius `φ = ((g22 * g33 - g23²) / roundWeight4²)^(1/4)` of any positive-definite
2-sphere metric `(g22, g23, g33)`. -/
def metricConformalPhi (g22 g23 g33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  Real.sqrt (Real.sqrt (g22 z * g33 z - (g23 z) ^ 2) / roundWeight4 z)

/-- First unit-determinant conformal coordinate `c₁ = (g22 - g33) / (2 * √(g22 * g33 - g23²))`. -/
def metricUnitDetC1 (g22 g23 g33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (g22 z - g33 z) / (2 * Real.sqrt (g22 z * g33 z - (g23 z) ^ 2))

/-- Second unit-determinant conformal coordinate `c₂ = g23 / √(g22 * g33 - g23²)`. -/
def metricUnitDetC2 (g22 g23 g33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  g23 z / Real.sqrt (g22 z * g33 z - (g23 z) ^ 2)

lemma metricConformalPhi_pos {g22 g23 g33 : Vec4 → ℝ} {z : Vec4}
    (hdet : 0 < g22 z * g33 z - (g23 z) ^ 2) :
    0 < metricConformalPhi g22 g23 g33 z :=
  Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hdet) (roundWeight4_pos z))

lemma metricConformalPhi_sq {g22 g23 g33 : Vec4 → ℝ} {z : Vec4}
    (_hdet : 0 ≤ g22 z * g33 z - (g23 z) ^ 2) :
    (metricConformalPhi g22 g23 g33 z) ^ 2 =
      Real.sqrt (g22 z * g33 z - (g23 z) ^ 2) / roundWeight4 z :=
  Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (le_of_lt (roundWeight4_pos z)))

/-- Exact reconstruction `g_{AB} = φ² * unitDetM_{AB}(c₁, c₂)` for every positive-definite
2-sphere metric `(g22, g23, g33)` (`g22 > 0`, `g22 * g33 - g23² > 0`). -/
theorem metricConformal_unitDetM_reconstruct {g22 g23 g33 : Vec4 → ℝ} {z : Vec4}
    (hg22 : 0 < g22 z) (hdet : 0 < g22 z * g33 z - (g23 z) ^ 2) :
    let φ := metricConformalPhi g22 g23 g33 z
    φ ^ 2 * unitDetM22 (metricUnitDetC1 g22 g23 g33) (metricUnitDetC2 g22 g23 g33) z = g22 z ∧
    φ ^ 2 * unitDetM23 (metricUnitDetC2 g22 g23 g33) z = g23 z ∧
    φ ^ 2 * unitDetM33 (metricUnitDetC1 g22 g23 g33) (metricUnitDetC2 g22 g23 g33) z = g33 z := by
  have hg33 : 0 < g33 z := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg22) hle, sq_nonneg (g23 z), hdet]
  set sqD := Real.sqrt (g22 z * g33 z - (g23 z) ^ 2)
  have hsqD_pos : 0 < sqD := Real.sqrt_pos.mpr hdet
  have hsqD_ne : sqD ≠ 0 := ne_of_gt hsqD_pos
  have hsqD_sq : sqD ^ 2 = g22 z * g33 z - (g23 z) ^ 2 := Real.sq_sqrt (le_of_lt hdet)
  have hrw_ne : roundWeight4 z ≠ 0 := roundWeight4_ne_zero z
  have hφ_sq : (metricConformalPhi g22 g23 g33 z) ^ 2 = sqD / roundWeight4 z :=
    metricConformalPhi_sq (le_of_lt hdet)
  have hrad_eq :
      1 + (metricUnitDetC1 g22 g23 g33 z) ^ 2 + (metricUnitDetC2 g22 g23 g33 z) ^ 2 =
        ((g22 z + g33 z) / (2 * sqD)) ^ 2 := by
    dsimp [metricUnitDetC1, metricUnitDetC2]
    change 1 + ((g22 z - g33 z) / (2 * sqD)) ^ 2 + (g23 z / sqD) ^ 2 = _
    apply sub_eq_zero.mp
    field_simp [hsqD_ne]
    nlinarith [hsqD_sq]
  have hsqrt_rad :
      Real.sqrt (1 + (metricUnitDetC1 g22 g23 g33 z) ^ 2 + (metricUnitDetC2 g22 g23 g33 z) ^ 2) =
        (g22 z + g33 z) / (2 * sqD) := by
    rw [hrad_eq, Real.sqrt_sq (by positivity)]
  dsimp only
  rw [hφ_sq]
  unfold unitDetM22 unitDetM23 unitDetM33
  rw [hsqrt_rad]
  dsimp [metricUnitDetC1, metricUnitDetC2]
  change sqD / roundWeight4 z * (roundWeight4 z * ((g22 z + g33 z) / (2 * sqD) + (g22 z - g33 z) / (2 * sqD))) = g22 z ∧
    sqD / roundWeight4 z * (roundWeight4 z * (g23 z / sqD)) = g23 z ∧
    sqD / roundWeight4 z * (roundWeight4 z * ((g22 z + g33 z) / (2 * sqD) - (g22 z - g33 z) / (2 * sqD))) = g33 z
  refine ⟨by field_simp [hrw_ne, hsqD_ne]; ring,
          by field_simp [hrw_ne, hsqD_ne],
          by field_simp [hrw_ne, hsqD_ne]; ring⟩

lemma contDiffOn_metricConformal_unitDet {n : WithTop ℕ∞} {S : Set Vec4}
    {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ContDiffOn ℝ n g22 S) (hg23 : ContDiffOn ℝ n g23 S) (hg33 : ContDiffOn ℝ n g33 S)
    (hdet : ∀ z ∈ S, 0 < g22 z * g33 z - (g23 z) ^ 2) :
    ContDiffOn ℝ n (metricConformalPhi g22 g23 g33) S ∧
    ContDiffOn ℝ n (metricUnitDetC1 g22 g23 g33) S ∧
    ContDiffOn ℝ n (metricUnitDetC2 g22 g23 g33) S := by
  have hD : ContDiffOn ℝ n (fun z => g22 z * g33 z - (g23 z) ^ 2) S :=
    (hg22.mul hg33).sub (hg23.pow 2)
  have hsqD : ContDiffOn ℝ n (fun z => Real.sqrt (g22 z * g33 z - (g23 z) ^ 2)) S :=
    hD.sqrt fun z hz => ne_of_gt (hdet z hz)
  have hrw : ContDiffOn ℝ n roundWeight4 S := contDiff_roundWeight4.contDiffOn
  refine ⟨?_, ?_, ?_⟩
  · exact (hsqD.div hrw fun z _ => roundWeight4_ne_zero z).sqrt fun z hz =>
      ne_of_gt (div_pos (Real.sqrt_pos.mpr (hdet z hz)) (roundWeight4_pos z))
  · exact (hg22.sub hg33).div (contDiffOn_const.mul hsqD) fun z hz =>
      mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hdet z hz)))
  · exact hg23.div hsqD fun z hz => ne_of_gt (Real.sqrt_pos.mpr (hdet z hz))

/-- Square-root-free Cholesky hyperbolic shear deformation `(m22, m23, m33) ↦ L₀ diag(e^ρ, e^{-ρ}) L₀ᵀ`
preserving any positive-definite base sphere metric `(m0_22, m0_23, m0_33)` at `ρ = 0`, preserving
its determinant identically for all `ρ`, and producing exact purely quadratic shear norm
`sphereMetricVShearSq4 = 2 * (∂_v ρ)²` whenever `(m0_22, m0_23, m0_33)` is `v`-independent. -/
def choleskyShearM22 (m0_22 ρ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  m0_22 z * Real.exp (ρ z)

def choleskyShearM23 (m0_23 ρ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  m0_23 z * Real.exp (ρ z)

def choleskyShearM33 (m0_22 m0_23 m0_33 ρ : Vec4 → ℝ) (z : Vec4) : ℝ :=
  ((m0_23 z) ^ 2 * Real.exp (ρ z) +
    (m0_22 z * m0_33 z - (m0_23 z) ^ 2) * Real.exp (-ρ z)) / m0_22 z

@[simp] lemma choleskyShear_at_zero {m0_22 m0_23 m0_33 ρ : Vec4 → ℝ} {z : Vec4}
    (hm22 : m0_22 z ≠ 0) (hρ : ρ z = 0) :
    choleskyShearM22 m0_22 ρ z = m0_22 z ∧
    choleskyShearM23 m0_23 ρ z = m0_23 z ∧
    choleskyShearM33 m0_22 m0_23 m0_33 ρ z = m0_33 z := by
  simp only [choleskyShearM22, choleskyShearM23, choleskyShearM33, hρ, neg_zero,
    Real.exp_zero, mul_one, true_and]
  field_simp [hm22]; ring

lemma choleskyShearM22_pos {m0_22 : Vec4 → ℝ} (ρ : Vec4 → ℝ) {z : Vec4} (h : 0 < m0_22 z) :
    0 < choleskyShearM22 m0_22 ρ z :=
  mul_pos h (Real.exp_pos _)

lemma choleskyShear_det_eq {m0_22 m0_23 m0_33 ρ : Vec4 → ℝ} {z : Vec4} (hm22 : m0_22 z ≠ 0) :
    choleskyShearM22 m0_22 ρ z * choleskyShearM33 m0_22 m0_23 m0_33 ρ z -
      (choleskyShearM23 m0_23 ρ z) ^ 2 =
    m0_22 z * m0_33 z - (m0_23 z) ^ 2 := by
  unfold choleskyShearM22 choleskyShearM23 choleskyShearM33
  have hexp : Real.exp (ρ z) * Real.exp (-ρ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hm22]
  linear_combination (m0_22 z * m0_33 z - (m0_23 z) ^ 2) * hexp

lemma contDiffOn_choleskyShear {n : WithTop ℕ∞} {S : Set Vec4}
    {m0_22 m0_23 m0_33 ρ : Vec4 → ℝ}
    (h22 : ContDiffOn ℝ n m0_22 S) (h23 : ContDiffOn ℝ n m0_23 S)
    (h33 : ContDiffOn ℝ n m0_33 S) (hρ : ContDiffOn ℝ n ρ S)
    (h22_pos : ∀ z ∈ S, 0 < m0_22 z) :
    ContDiffOn ℝ n (choleskyShearM22 m0_22 ρ) S ∧
    ContDiffOn ℝ n (choleskyShearM23 m0_23 ρ) S ∧
    ContDiffOn ℝ n (choleskyShearM33 m0_22 m0_23 m0_33 ρ) S :=
  ⟨h22.mul hρ.exp, h23.mul hρ.exp,
   (((h23.pow 2).mul hρ.exp).add (((h22.mul h33).sub (h23.pow 2)).mul hρ.neg.exp)).div h22
     fun z hz => ne_of_gt (h22_pos z hz)⟩

/-- For any `v`-independent positive-definite base sphere metric `(m0_22, m0_23, m0_33)`
(`pderiv4 1 m0_AB = 0`), `choleskyShear` has vanishing longitudinal determinant derivative and
exact purely quadratic shear norm `sphereMetricVShearSq4 = 2 * (pderiv4 1 ρ z)²`. -/
theorem sphereMetricVShearSq4_choleskyShear {S : Set Vec4} (hS : IsOpen S)
    {m0_22 m0_23 m0_33 ρ : Vec4 → ℝ}
    (h22_cd : ContDiffOn ℝ 1 m0_22 S) (h23_cd : ContDiffOn ℝ 1 m0_23 S)
    (h33_cd : ContDiffOn ℝ 1 m0_33 S) (hρ_cd : ContDiffOn ℝ 1 ρ S)
    (h22_pos : ∀ w ∈ S, 0 < m0_22 w)
    (hdet_pos : ∀ w ∈ S, 0 < m0_22 w * m0_33 w - (m0_23 w) ^ 2)
    {z : Vec4} (hz : z ∈ S)
    (hv22 : pderiv4 1 m0_22 z = 0) (hv23 : pderiv4 1 m0_23 z = 0)
    (hv33 : pderiv4 1 m0_33 z = 0) :
    (let m22 := choleskyShearM22 m0_22 ρ
     let m23 := choleskyShearM23 m0_23 ρ
     let m33 := choleskyShearM33 m0_22 m0_23 m0_33 ρ
     m33 z * pderiv4 1 m22 z + m22 z * pderiv4 1 m33 z - 2 * m23 z * pderiv4 1 m23 z = 0 ∧
     sphereMetricVShearSq4 m22 m23 m33 z = 2 * (pderiv4 1 ρ z) ^ 2) := by
  have hd22 : DifferentiableAt ℝ m0_22 z :=
    (h22_cd.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hd23 : DifferentiableAt ℝ m0_23 z :=
    (h23_cd.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hd33 : DifferentiableAt ℝ m0_33 z :=
    (h33_cd.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have hdρ : DifferentiableAt ℝ ρ z :=
    (hρ_cd.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  have ha_ne : m0_22 z ≠ 0 := ne_of_gt (h22_pos z hz)
  have hd0_ne : m0_22 z * m0_33 z - (m0_23 z) ^ 2 ≠ 0 := ne_of_gt (hdet_pos z hz)
  have hexp_p : pderiv4 1 (fun w => Real.exp (ρ w)) z = Real.exp (ρ z) * pderiv4 1 ρ z := by
    refine pderiv4_eq_of_hasDerivAt hdρ.exp ?_
    simpa [mul_comm] using (pderiv4_hasDerivAt hdρ 1).exp
  have hexp_m : pderiv4 1 (fun w => Real.exp (-ρ w)) z = -Real.exp (-ρ z) * pderiv4 1 ρ z := by
    refine pderiv4_eq_of_hasDerivAt hdρ.neg.exp ?_
    simpa [mul_comm] using (pderiv4_hasDerivAt hdρ 1).neg.exp
  have hpm22 : pderiv4 1 (choleskyShearM22 m0_22 ρ) z =
      m0_22 z * Real.exp (ρ z) * pderiv4 1 ρ z := by
    unfold choleskyShearM22
    rw [pderiv4_mul hd22 hdρ.exp 1, hv22, hexp_p]; ring
  have hpm23 : pderiv4 1 (choleskyShearM23 m0_23 ρ) z =
      m0_23 z * Real.exp (ρ z) * pderiv4 1 ρ z := by
    unfold choleskyShearM23
    rw [pderiv4_mul hd23 hdρ.exp 1, hv23, hexp_p]; ring
  have hpm33 : pderiv4 1 (choleskyShearM33 m0_22 m0_23 m0_33 ρ) z =
      ((m0_23 z) ^ 2 * Real.exp (ρ z) -
        (m0_22 z * m0_33 z - (m0_23 z) ^ 2) * Real.exp (-ρ z)) / m0_22 z * pderiv4 1 ρ z := by
    unfold choleskyShearM33
    have hsq23_eq : (fun w => (m0_23 w) ^ 2) = fun w => m0_23 w * m0_23 w := by ext w; ring
    have hd_sq23 : DifferentiableAt ℝ (fun w => (m0_23 w) ^ 2) z := by
      rw [hsq23_eq]; exact hd23.fun_mul hd23
    have hp_sq23 : pderiv4 1 (fun w => (m0_23 w) ^ 2) z = 0 := by
      rw [hsq23_eq, pderiv4_mul hd23 hd23 1, hv23]; ring
    have hd_d0 : DifferentiableAt ℝ (fun w => m0_22 w * m0_33 w - (m0_23 w) ^ 2) z :=
      (hd22.fun_mul hd33).fun_sub hd_sq23
    have hp_d0 : pderiv4 1 (fun w => m0_22 w * m0_33 w - (m0_23 w) ^ 2) z = 0 := by
      rw [pderiv4_sub (hd22.fun_mul hd33) hd_sq23 1, pderiv4_mul hd22 hd33 1,
        hv22, hv33, hp_sq23]; ring
    have hd_eneg : DifferentiableAt ℝ (fun w => Real.exp (-ρ w)) z := hdρ.fun_neg.exp
    have hd_num : DifferentiableAt ℝ
        (fun w => (m0_23 w) ^ 2 * Real.exp (ρ w) +
          (m0_22 w * m0_33 w - (m0_23 w) ^ 2) * Real.exp (-ρ w)) z :=
      (hd_sq23.fun_mul hdρ.exp).fun_add (hd_d0.fun_mul hd_eneg)
    rw [pderiv4_div hd_num hd22 ha_ne 1, hv22, mul_zero, sub_zero,
      pderiv4_add (hd_sq23.fun_mul hdρ.exp) (hd_d0.fun_mul hd_eneg) 1,
      pderiv4_mul hd_sq23 hdρ.exp 1, pderiv4_mul hd_d0 hd_eneg 1,
      hp_sq23, hp_d0, hexp_p, hexp_m]
    field_simp [ha_ne]; ring
  have hexp_prod : Real.exp (ρ z) * Real.exp (-ρ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only
  have hdet_ch := choleskyShear_det_eq (m0_22 := m0_22) (m0_23 := m0_23) (m0_33 := m0_33)
    (ρ := ρ) ha_ne
  refine ⟨?_, ?_⟩
  · rw [hpm22, hpm23, hpm33]
    unfold choleskyShearM22 choleskyShearM23 choleskyShearM33
    field_simp [ha_ne]
    ring
  · unfold sphereMetricVShearSq4
    rw [hdet_ch, hpm22, hpm23, hpm33]
    unfold choleskyShearM22 choleskyShearM23 choleskyShearM33
    rw [Real.exp_neg]
    apply sub_eq_zero.mp
    field_simp [ha_ne, hd0_ne, Real.exp_ne_zero (ρ z)]
    ring

/-! #### 3.2 Closed-Form Algebraic Raychaudhuri Solver (`raychaudhuriAlgebraicOmega0`) -/

/-- Raychaudhuri shear integrand `(1 / 16) * (|∂_v m|_m² * φ / ∂_v φ)` along `{u = 0}`. -/
def raychaudhuriShearIntegrand4 (φ m22 m23 m33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (1 / 16 : ℝ) * (sphereMetricVShearSq4 m22 m23 m33 z * φ z / pderiv4 1 φ z)

/-- **Closed-Form Algebraic Raychaudhuri Lapse Solver (`raychaudhuriAlgebraicOmega0`)**:
Whenever `∂_v φ > 0` and `∂_v(det m) = 0`, setting
`Ω₀(z) = C_init(initSlice4 v₀ z) * √(∂_v φ(projH4 z)) * exp(∫_{v₀}^{(projH4 z)_1} (1/16) |∂_v m|_m² φ / ∂_v φ)`
solves the Stage-0 Raychaudhuri constraint `ricci4 (jetDoubleNullMetric4 J₀) z 1 1 = 0` identically
everywhere on `{z ∈ cylH4 v_lo v_hi | z 0 = 0}` with zero loss of `v`-regularity beyond `∂_v φ` and `∂_v m`. -/
def raychaudhuriAlgebraicOmega0 (v₀ : ℝ) (C_init φ m22 m23 m33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let p := projH4 z
  C_init (initSlice4 v₀ p) *
    Real.sqrt (pderiv4 1 φ p) *
    Real.exp (∫ s in v₀..(p 1), raychaudhuriShearIntegrand4 φ m22 m23 m33 (mkVec4 0 s (p 2) (p 3)))

lemma raychaudhuriAlgebraicOmega0_projH4 (v₀ : ℝ) (C_init φ m22 m23 m33 : Vec4 → ℝ) (z : Vec4) :
    raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33 (projH4 z) =
      raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33 z := by
  simp [raychaudhuriAlgebraicOmega0, projH4_idem]

lemma raychaudhuriAlgebraicOmega0_pos {v_lo v_hi : ℝ} (v₀ : ℝ)
    {C_init φ : Vec4 → ℝ} (m22 m23 m33 : Vec4 → ℝ)
    (hC_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < C_init (initSlice4 v₀ (projH4 w)))
    (hdφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < pderiv4 1 φ w)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) :
    0 < raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33 z := by
  unfold raychaudhuriAlgebraicOmega0
  exact mul_pos
    (mul_pos (hC_pos z hz) (Real.sqrt_pos.mpr (hdφ_pos _ (projH4_mem_cylH4.mpr hz))))
    (Real.exp_pos _)

lemma raychaudhuriAlgebraicOmega0_at_v0 {v₀ : ℝ}
    {C_init φ m22 m23 m33 : Vec4 → ℝ} {z : Vec4} (hz0 : z 0 = 0) (hz1 : z 1 = v₀) :
    raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33 z =
      C_init z * Real.sqrt (pderiv4 1 φ z) := by
  have hp : projH4 z = z := projH4_eq_self hz0
  have hi : initSlice4 v₀ z = z := by
    rw [initSlice4_eq_mkVec4]
    ext i; fin_cases i <;> simp [hz0, hz1]
  dsimp only [raychaudhuriAlgebraicOmega0]
  rw [hp, hi, hz1, intervalIntegral.integral_same, Real.exp_zero, mul_one]

theorem contDiffOn_raychaudhuriShearIntegrand4 (r : ℕ) {v_lo v_hi : ℝ}
    {φ m22 m23 m33 : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) φ (cylH4 v_lo v_hi))
    (hm22 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m22 (cylH4 v_lo v_hi))
    (hm23 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m23 (cylH4 v_lo v_hi))
    (hm33 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m33 (cylH4 v_lo v_hi))
    (hdφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < pderiv4 1 φ w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (raychaudhuriShearIntegrand4 φ m22 m23 m33) (cylH4 v_lo v_hi) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hle : ((r : ℕ∞) : WithTop ℕ∞) ≤ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    norm_cast; omega
  have hdφ_cd := contDiffOn_pderiv4_of_open r 1 hopen hφ
  have hdm22_cd := contDiffOn_pderiv4_of_open r 1 hopen hm22
  have hdm23_cd := contDiffOn_pderiv4_of_open r 1 hopen hm23
  have hdm33_cd := contDiffOn_pderiv4_of_open r 1 hopen hm33
  have hm22_r := hm22.of_le hle
  have hm23_r := hm23.of_le hle
  have hm33_r := hm33.of_le hle
  have hdet_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun w => m22 w * m33 w - (m23 w) ^ 2) (cylH4 v_lo v_hi) :=
    (hm22_r.mul hm33_r).sub (hm23_r.pow 2)
  have hdet_ne : ∀ w ∈ cylH4 v_lo v_hi, m22 w * m33 w - (m23 w) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdetm_pos w hw)
  have hA22 := ((hm33_r.mul hdm22_cd).sub (hm23_r.mul hdm23_cd)).div hdet_cd hdet_ne
  have hA23 := ((hm33_r.mul hdm23_cd).sub (hm23_r.mul hdm33_cd)).div hdet_cd hdet_ne
  have hA32 := ((hm23_r.neg.mul hdm22_cd).add (hm22_r.mul hdm23_cd)).div hdet_cd hdet_ne
  have hA33 := ((hm23_r.neg.mul hdm23_cd).add (hm22_r.mul hdm33_cd)).div hdet_cd hdet_ne
  have hSh_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (sphereMetricVShearSq4 m22 m23 m33) (cylH4 v_lo v_hi) :=
    ((hA22.pow 2).add ((contDiffOn_const.mul hA23).mul hA32)).add (hA33.pow 2)
  exact contDiffOn_const.mul
    ((hSh_cd.mul (hφ.of_le hle)).div hdφ_cd fun w hw => ne_of_gt (hdφ_pos w hw))

theorem contDiffOn_raychaudhuriAlgebraicOmega0 (r : ℕ) {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {C_init φ m22 m23 m33 : Vec4 → ℝ}
    (hC : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) C_init (cylH4 v_lo v_hi))
    (hφ : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) φ (cylH4 v_lo v_hi))
    (hm22 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m22 (cylH4 v_lo v_hi))
    (hm23 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m23 (cylH4 v_lo v_hi))
    (hm33 : ContDiffOn ℝ (((r + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) m33 (cylH4 v_lo v_hi))
    (hdφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < pderiv4 1 φ w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33) (cylH4 v_lo v_hi) := by
  have hopen := isOpen_cylH4 v_lo v_hi
  have hC_comp : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => C_init (initSlice4 v₀ (projH4 z))) (cylH4 v_lo v_hi) :=
    hC.comp ((contDiff_initSlice4 v₀).comp contDiff_projH4).contDiffOn
      fun z hz => initSlice4_mem_cylH4 hv₀ (projH4_mem_cylH4.mpr hz)
  have hdφ_cd := contDiffOn_pderiv4_of_open r 1 hopen hφ
  have hsq_comp : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => Real.sqrt (pderiv4 1 φ (projH4 z))) (cylH4 v_lo v_hi) :=
    (hdφ_cd.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz).sqrt
      fun z hz => ne_of_gt (hdφ_pos _ (projH4_mem_cylH4.mpr hz))
  have hint_cd := contDiffOn_v_integral hv₀
    (contDiffOn_raychaudhuriShearIntegrand4 r hφ hm22 hm23 hm33 hdφ_pos hdetm_pos)
  have hexp_comp : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => Real.exp (∫ s in v₀..((projH4 z) 1),
        raychaudhuriShearIntegrand4 φ m22 m23 m33 (mkVec4 0 s ((projH4 z) 2) ((projH4 z) 3))))
      (cylH4 v_lo v_hi) :=
    (hint_cd.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz).exp
  exact (hC_comp.mul hsq_comp).mul hexp_comp

/-- **Exact Stage-0 Raychaudhuri Satisfaction (`ricci4 ... 1 1 = 0`)**:
For `Ω₀ = raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33`, the Stage-0 double-null metric
`jetDoubleNullMetric4 (stage0JetData4 Ω₀ (φ² m22) (φ² m23) (φ² m33))` satisfies
`ricci4 g z 1 1 = 0` identically for every `z ∈ cylH4 v_lo v_hi` with `z 0 = 0`. -/
theorem ricci4_stage0_one_one_raychaudhuriAlgebraicOmega0_eq_zero {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {C_init φ m22 m23 m33 : Vec4 → ℝ}
    (hC_cd : ContDiffOn ℝ 2 C_init (cylH4 v_lo v_hi))
    (hφ_cd : ContDiffOn ℝ 3 φ (cylH4 v_lo v_hi))
    (hm22_cd : ContDiffOn ℝ 3 m22 (cylH4 v_lo v_hi))
    (hm23_cd : ContDiffOn ℝ 3 m23 (cylH4 v_lo v_hi))
    (hm33_cd : ContDiffOn ℝ 3 m33 (cylH4 v_lo v_hi))
    (hC_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < C_init (initSlice4 v₀ (projH4 w)))
    (hφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < φ w)
    (hdφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < pderiv4 1 φ w)
    (hm22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2)
    (hdetm_v : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      m33 w * pderiv4 1 m22 w + m22 w * pderiv4 1 m33 w - 2 * m23 w * pderiv4 1 m23 w = 0)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    let Ω₀ := raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33
    let g22 := fun w => (φ w) ^ 2 * m22 w
    let g23 := fun w => (φ w) ^ 2 * m23 w
    let g33 := fun w => (φ w) ^ 2 * m33 w
    ricci4 (jetDoubleNullMetric4 (stage0JetData4 Ω₀ g22 g23 g33)) z 1 1 = 0 := by
  intro Ω₀ g22 g23 g33
  have hopen := isOpen_cylH4 v_lo v_hi
  have h2_le_3 : (2 : WithTop ℕ∞) ≤ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
  have hΩ_cd2 : ContDiffOn ℝ 2 Ω₀ (cylH4 v_lo v_hi) :=
    contDiffOn_raychaudhuriAlgebraicOmega0 2 hv₀ hC_cd hφ_cd hm22_cd hm23_cd hm33_cd
      hdφ_pos hdetm_pos
  have hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < Ω₀ w := fun w hw =>
    raychaudhuriAlgebraicOmega0_pos v₀ m22 m23 m33 hC_pos hdφ_pos hw
  rw [ricci4_stage0_one_one hΩ_cd2 (hφ_cd.of_le h2_le_3) (hm22_cd.of_le h2_le_3)
    (hm23_cd.of_le h2_le_3) (hm33_cd.of_le h2_le_3) hΩ_pos hφ_pos hm22_pos hdetm_pos hdetm_v hz hz0]
  -- Evaluate `pderiv4 1 Ω₀ z` at `{z 0 = 0}`:
  -- Note `Ω₀ w` agrees along `t ↦ z + t • basisVec4 1` with the un-projected product since `z 0 = 0`!
  have hpz : projH4 z = z := projH4_eq_self hz0
  let F_int : Vec4 → ℝ := fun w =>
    ∫ s in v₀..(w 1), raychaudhuriShearIntegrand4 φ m22 m23 m33 (mkVec4 0 s (w 2) (w 3))
  have hI_cd1 := contDiffOn_raychaudhuriShearIntegrand4 1
    (hφ_cd.of_le (by norm_cast)) (hm22_cd.of_le (by norm_cast))
    (hm23_cd.of_le (by norm_cast)) (hm33_cd.of_le (by norm_cast))
    hdφ_pos hdetm_pos
  have hF_cd1 : ContDiffOn ℝ 1 F_int (cylH4 v_lo v_hi) :=
    contDiffOn_v_integral hv₀ hI_cd1
  have hF_diff : DifferentiableAt ℝ F_int z :=
    (hF_cd1.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
  have hpF : pderiv4 1 F_int z = raychaudhuriShearIntegrand4 φ m22 m23 m33 z := by
    rw [pderiv4_one_v_integral hv₀ hI_cd1.continuousOn hz hF_diff, hpz]
  have hdφ_cd2 := contDiffOn_pderiv4_of_open 2 1 hopen hφ_cd
  have hdφ_diff : DifferentiableAt ℝ (pderiv4 1 φ) z :=
    (hdφ_cd2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by decide)
  have hΩ_diff : DifferentiableAt ℝ Ω₀ z :=
    (hΩ_cd2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by decide)
  let C₀ : ℝ := C_init (initSlice4 v₀ z)
  have hC₀_ne : C₀ ≠ 0 := ne_of_gt (by simpa [C₀, hpz] using hC_pos z hz)
  have hsq_pos : 0 < Real.sqrt (pderiv4 1 φ z) := Real.sqrt_pos.mpr (hdφ_pos z hz)
  have hsq_ne : Real.sqrt (pderiv4 1 φ z) ≠ 0 := ne_of_gt hsq_pos
  have hdφ_ne : pderiv4 1 φ z ≠ 0 := ne_of_gt (hdφ_pos z hz)
  have hexp_ne : Real.exp (F_int z) ≠ 0 := Real.exp_ne_zero _
  have hΩ_z : Ω₀ z = C₀ * Real.sqrt (pderiv4 1 φ z) * Real.exp (F_int z) := by
    simp [Ω₀, raychaudhuriAlgebraicOmega0, hpz, C₀, F_int]
  have hpΩ : pderiv4 1 Ω₀ z =
      C₀ * (pderiv4 1 (pderiv4 1 φ) z / (2 * Real.sqrt (pderiv4 1 φ z))) * Real.exp (F_int z) +
      C₀ * Real.sqrt (pderiv4 1 φ z) * (Real.exp (F_int z) * pderiv4 1 F_int z) := by
    refine pderiv4_eq_of_hasDerivAt hΩ_diff ?_
    have hline : ∀ t : ℝ, Ω₀ (z + t • basisVec4 1) =
        C₀ * Real.sqrt (pderiv4 1 φ (z + t • basisVec4 1)) * Real.exp (F_int (z + t • basisVec4 1)) := by
      intro t
      have hp_t : projH4 (z + t • basisVec4 1) = z + t • basisVec4 1 :=
        projH4_eq_self (by simp [hz0, basisVec4_apply])
      have hi_t : initSlice4 v₀ (z + t • basisVec4 1) = initSlice4 v₀ z := by
        simp [initSlice4_eq_mkVec4, basisVec4_apply]
      simp [Ω₀, raychaudhuriAlgebraicOmega0, hp_t, hi_t, C₀, F_int]
    have hd_sq_t : HasDerivAt (fun t : ℝ => Real.sqrt (pderiv4 1 φ (z + t • basisVec4 1)))
        (pderiv4 1 (pderiv4 1 φ) z / (2 * Real.sqrt (pderiv4 1 φ z))) 0 := by
      have hz_add : z + (0 : ℝ) • basisVec4 1 = z := by simp
      have hdφ_ne0 : pderiv4 1 φ (z + (0 : ℝ) • basisVec4 1) ≠ 0 := by rw [hz_add]; exact hdφ_ne
      have h1 := (pderiv4_hasDerivAt hdφ_diff 1).sqrt hdφ_ne0
      rwa [hz_add] at h1
    have hd_exp_t : HasDerivAt (fun t : ℝ => Real.exp (F_int (z + t • basisVec4 1)))
        (Real.exp (F_int z) * pderiv4 1 F_int z) 0 := by
      have hz_add : z + (0 : ℝ) • basisVec4 1 = z := by simp
      have h1 := (pderiv4_hasDerivAt hF_diff 1).exp
      rw [hz_add] at h1
      simpa [mul_comm] using h1
    have hz_add : z + (0 : ℝ) • basisVec4 1 = z := by simp
    have hd_prod : HasDerivAt
        (fun t : ℝ => (C₀ * Real.sqrt (pderiv4 1 φ (z + t • basisVec4 1))) *
          Real.exp (F_int (z + t • basisVec4 1)))
        (C₀ * (pderiv4 1 (pderiv4 1 φ) z / (2 * Real.sqrt (pderiv4 1 φ z))) * Real.exp (F_int z) +
          C₀ * Real.sqrt (pderiv4 1 φ z) * (Real.exp (F_int z) * pderiv4 1 F_int z)) 0 := by
      have h1 := (hd_sq_t.const_mul C₀).mul hd_exp_t
      rw [hz_add] at h1
      exact h1
    have hline_fn : (fun t : ℝ => Ω₀ (z + t • basisVec4 1)) =
        fun t : ℝ => (C₀ * Real.sqrt (pderiv4 1 φ (z + t • basisVec4 1))) *
          Real.exp (F_int (z + t • basisVec4 1)) := funext hline
    rwa [hline_fn]
  have hsq_sq : (Real.sqrt (pderiv4 1 φ z)) ^ 2 = pderiv4 1 φ z :=
    Real.sq_sqrt (le_of_lt (hdφ_pos z hz))
  rw [hpΩ, hΩ_z, hpF]
  unfold raychaudhuriShearIntegrand4
  have hinner_zero :
      pderiv4 1 (pderiv4 1 φ) z -
        2 * (C₀ * (pderiv4 1 (pderiv4 1 φ) z / (2 * Real.sqrt (pderiv4 1 φ z))) * Real.exp (F_int z) +
          C₀ * Real.sqrt (pderiv4 1 φ z) *
            (Real.exp (F_int z) *
              (1 / 16 * (sphereMetricVShearSq4 m22 m23 m33 z * φ z / pderiv4 1 φ z)))) /
          (C₀ * Real.sqrt (pderiv4 1 φ z) * Real.exp (F_int z)) * pderiv4 1 φ z +
        1 / 8 * sphereMetricVShearSq4 m22 m23 m33 z * φ z = 0 := by
    field_simp [hC₀_ne, hsq_ne, hexp_ne, hdφ_ne]
    rw [hsq_sq]
    ring
  rw [hinner_zero, mul_zero]

/-- **Collar Uniqueness of the Algebraic Raychaudhuri Solver**:
If an existing `projH4`-invariant Stage-0 lapse `Ω_orig > 0` on `cylH4 v_lo v_hi` (`v₀ ∈ (v_lo, v_hi)`)
already satisfies `ricci4 (jetDoubleNullMetric4 (stage0JetData4 Ω_orig (φ² m22) (φ² m23) (φ² m33))) w 1 1 = 0`
along `{w 0 = 0}`, then choosing `C_init w := Ω_orig w / √(∂_v φ w)` makes
`raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33` coincide **pointwise everywhere** on
`cylH4 v_lo v_hi` with `Ω_orig`! -/
theorem raychaudhuriAlgebraicOmega0_eq_of_ricci_one_one_zero {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {Ω_orig φ m22 m23 m33 : Vec4 → ℝ}
    (hΩ_cd : ContDiffOn ℝ 2 Ω_orig (cylH4 v_lo v_hi))
    (hφ_cd : ContDiffOn ℝ 3 φ (cylH4 v_lo v_hi))
    (hm22_cd : ContDiffOn ℝ 3 m22 (cylH4 v_lo v_hi))
    (hm23_cd : ContDiffOn ℝ 3 m23 (cylH4 v_lo v_hi))
    (hm33_cd : ContDiffOn ℝ 3 m33 (cylH4 v_lo v_hi))
    (hΩ_proj : ∀ w ∈ cylH4 v_lo v_hi, Ω_orig (projH4 w) = Ω_orig w)
    (hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < Ω_orig w)
    (hφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < φ w)
    (hdφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < pderiv4 1 φ w)
    (hm22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2)
    (hdetm_v : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      m33 w * pderiv4 1 m22 w + m22 w * pderiv4 1 m33 w - 2 * m23 w * pderiv4 1 m23 w = 0)
    (hRic : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ricci4 (jetDoubleNullMetric4
        (stage0JetData4 Ω_orig (fun u => (φ u) ^ 2 * m22 u)
          (fun u => (φ u) ^ 2 * m23 u) (fun u => (φ u) ^ 2 * m33 u))) w 1 1 = 0) :
    let C_init := fun w => Ω_orig w / Real.sqrt (pderiv4 1 φ w)
    ∀ z ∈ cylH4 v_lo v_hi,
      raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33 z = Ω_orig z := by
  intro C_init z hz
  have hopen := isOpen_cylH4 v_lo v_hi
  have h2_le_3 : (2 : WithTop ℕ∞) ≤ (((2 + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
  have hdφ_cd2 := contDiffOn_pderiv4_of_open 2 1 hopen hφ_cd
  have hC_cd2 : ContDiffOn ℝ 2 C_init (cylH4 v_lo v_hi) :=
    hΩ_cd.div (hdφ_cd2.sqrt fun w hw => ne_of_gt (hdφ_pos w hw))
      fun w hw => ne_of_gt (Real.sqrt_pos.mpr (hdφ_pos w hw))
  have hC_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < C_init (initSlice4 v₀ (projH4 w)) := fun w hw => by
    have hi := initSlice4_mem_cylH4 hv₀ (projH4_mem_cylH4.mpr hw)
    exact div_pos (hΩ_pos _ hi) (Real.sqrt_pos.mpr (hdφ_pos _ hi))
  let Ω_alg := raychaudhuriAlgebraicOmega0 v₀ C_init φ m22 m23 m33
  have hΩ_alg_cd2 : ContDiffOn ℝ 2 Ω_alg (cylH4 v_lo v_hi) :=
    contDiffOn_raychaudhuriAlgebraicOmega0 2 hv₀ hC_cd2 hφ_cd hm22_cd hm23_cd hm33_cd
      hdφ_pos hdetm_pos
  -- Reduce to `p = projH4 z` (`p 0 = 0`):
  rw [← raychaudhuriAlgebraicOmega0_projH4, ← hΩ_proj z hz]
  set p := projH4 z
  have hp_mem : p ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hz
  have hp0 : p 0 = 0 := by simp [p, projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  -- Along the 1D ray `s ∈ (v_lo, v_hi) ↦ γ(s) = mkVec4 0 s (p 2) (p 3)`, the ratio
  -- `Q(s) := Ω_alg (γ s) / Ω_orig (γ s)` has derivative `0` everywhere on `(v_lo, v_hi)` and `Q(v₀) = 1`!
  let γ : ℝ → Vec4 := fun s => mkVec4 0 s (p 2) (p 3)
  have hγ_mem : ∀ s ∈ Ioo v_lo v_hi, γ s ∈ cylH4 v_lo v_hi := fun s hs => ⟨hs, hp_mem.2⟩
  have hγ_0 : ∀ s : ℝ, (γ s) 0 = 0 := fun s => by simp [γ]
  have hγ_p : γ (p 1) = p := by ext i; fin_cases i <;> simp [γ, hp0]
  let Q : ℝ → ℝ := fun s => Ω_alg (γ s) / Ω_orig (γ s)
  have hQ_v0 : Q v₀ = 1 := by
    dsimp only [Q, Ω_alg]
    have hm0 := hγ_mem v₀ hv₀
    rw [raychaudhuriAlgebraicOmega0_at_v0 (hγ_0 v₀) (by simp [γ])]
    dsimp [C_init]
    have hsq_ne : Real.sqrt (pderiv4 1 φ (γ v₀)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hdφ_pos _ hm0))
    have hΩ0_ne : Ω_orig (γ v₀) ≠ 0 := ne_of_gt (hΩ_pos _ hm0)
    field_simp [hsq_ne, hΩ0_ne]
  have hQ_deriv : ∀ s ∈ Ioo v_lo v_hi, HasDerivAt Q 0 s := by
    intro s hs
    have hw := hγ_mem s hs
    have hw0 := hγ_0 s
    -- Both `Ω_orig` and `Ω_alg` solve `ricci4 ... 1 1 = 0` at `γ s`, so `pderiv4 1 Ω_alg / Ω_alg = pderiv4 1 Ω_orig / Ω_orig`!
    have hR_orig := hRic (γ s) hw hw0
    rw [ricci4_stage0_one_one hΩ_cd (hφ_cd.of_le h2_le_3) (hm22_cd.of_le h2_le_3)
      (hm23_cd.of_le h2_le_3) (hm33_cd.of_le h2_le_3) hΩ_pos hφ_pos hm22_pos hdetm_pos hdetm_v hw hw0]
      at hR_orig
    have hR_alg := ricci4_stage0_one_one_raychaudhuriAlgebraicOmega0_eq_zero hv₀ hC_cd2
      hφ_cd hm22_cd hm23_cd hm33_cd hC_pos hφ_pos hdφ_pos hm22_pos hdetm_pos hdetm_v hw hw0
    dsimp only at hR_alg
    change ricci4 (jetDoubleNullMetric4
        (stage0JetData4 Ω_alg (fun w => φ w ^ 2 * m22 w)
          (fun w => φ w ^ 2 * m23 w) (fun w => φ w ^ 2 * m33 w))) (γ s) 1 1 = 0 at hR_alg
    rw [ricci4_stage0_one_one hΩ_alg_cd2 (hφ_cd.of_le h2_le_3) (hm22_cd.of_le h2_le_3)
      (hm23_cd.of_le h2_le_3) (hm33_cd.of_le h2_le_3)
      (fun u hu => raychaudhuriAlgebraicOmega0_pos v₀ m22 m23 m33 hC_pos hdφ_pos hu)
      hφ_pos hm22_pos hdetm_pos hdetm_v hw hw0] at hR_alg
    have hpref_ne : -(2 / φ (γ s)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero two_ne_zero (ne_of_gt (hφ_pos _ hw)))
    have heq_orig := (mul_eq_zero.mp hR_orig).resolve_left hpref_ne
    have heq_alg := (mul_eq_zero.mp hR_alg).resolve_left hpref_ne
    have hdφ_ne : pderiv4 1 φ (γ s) ≠ 0 := ne_of_gt (hdφ_pos _ hw)
    have hlog_eq : 2 * pderiv4 1 Ω_alg (γ s) / Ω_alg (γ s) =
        2 * pderiv4 1 Ω_orig (γ s) / Ω_orig (γ s) :=
      mul_right_cancel₀ hdφ_ne (by linarith)
    have hΩo_ne : Ω_orig (γ s) ≠ 0 := ne_of_gt (hΩ_pos _ hw)
    have hΩa_ne : Ω_alg (γ s) ≠ 0 :=
      ne_of_gt (raychaudhuriAlgebraicOmega0_pos v₀ m22 m23 m33 hC_pos hdφ_pos hw)
    have hcross : pderiv4 1 Ω_alg (γ s) * Ω_orig (γ s) - Ω_alg (γ s) * pderiv4 1 Ω_orig (γ s) = 0 := by
      have h1 : (2 * pderiv4 1 Ω_alg (γ s) / Ω_alg (γ s)) * (Ω_alg (γ s) * Ω_orig (γ s)) =
          (2 * pderiv4 1 Ω_orig (γ s) / Ω_orig (γ s)) * (Ω_alg (γ s) * Ω_orig (γ s)) := by
        rw [hlog_eq]
      field_simp [hΩo_ne, hΩa_ne] at h1
      linarith
    have hd_alg : DifferentiableAt ℝ Ω_alg (γ s) :=
      (hΩ_alg_cd2.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by decide)
    have hd_orig : DifferentiableAt ℝ Ω_orig (γ s) :=
      (hΩ_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by decide)
    have hγ_sh : ∀ t : ℝ, γ (s + t) = γ s + t • basisVec4 1 := by
      intro t; ext i; fin_cases i <;> simp [γ, basisVec4_apply]
    let sh : ℝ → ℝ := fun τ => τ - s
    have hsub_d : HasDerivAt sh 1 s := by
      simpa [sh] using (hasDerivAt_id s).sub_const s
    have hsh_s : sh s = 0 := sub_self s
    have hda_s : HasDerivAt (fun τ => Ω_alg (γ τ)) (pderiv4 1 Ω_alg (γ s)) s := by
      have h0 : HasDerivAt (fun t => Ω_alg (γ s + t • basisVec4 1))
          (pderiv4 1 Ω_alg (γ s)) (sh s) := by
        rw [hsh_s]; exact pderiv4_hasDerivAt hd_alg 1
      have hcomp := HasDerivAt.comp s h0 hsub_d
      have hfn : ((fun t => Ω_alg (γ s + t • basisVec4 1)) ∘ sh) =
          fun τ => Ω_alg (γ τ) := by
        ext τ; dsimp [sh]; rw [← hγ_sh (τ - s), add_sub_cancel]
      rwa [hfn, mul_one] at hcomp
    have hdo_s : HasDerivAt (fun τ => Ω_orig (γ τ)) (pderiv4 1 Ω_orig (γ s)) s := by
      have h0 : HasDerivAt (fun t => Ω_orig (γ s + t • basisVec4 1))
          (pderiv4 1 Ω_orig (γ s)) (sh s) := by
        rw [hsh_s]; exact pderiv4_hasDerivAt hd_orig 1
      have hcomp := HasDerivAt.comp s h0 hsub_d
      have hfn : ((fun t => Ω_orig (γ s + t • basisVec4 1)) ∘ sh) =
          fun τ => Ω_orig (γ τ) := by
        ext τ; dsimp [sh]; rw [← hγ_sh (τ - s), add_sub_cancel]
      rwa [hfn, mul_one] at hcomp
    have hdq := hda_s.div hdo_s hΩo_ne
    rw [hcross, zero_div] at hdq
    exact hdq
  have hQ_const : Q (p 1) = Q v₀ :=
    (convex_Ioo v_lo v_hi).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hQ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs]
        ext; simp [(hQ_deriv s hs).hasFDerivAt.fderiv])
      hp_mem.1 hv₀
  rw [hQ_v0] at hQ_const
  dsimp [Q] at hQ_const
  rw [hγ_p] at hQ_const
  exact (div_eq_one_iff_eq (ne_of_gt (hΩ_pos p hp_mem))).mp hQ_const

/-! #### 3.3 Two-Chart Partition Weights, Smooth Square-Root Step, and Horizon Deceleration Layer -/

/-- Smooth `C^∞` bump on `[0, 1]` equal to `1` at `s = 1 / 2`, non-negative everywhere, and
vanishing identically for `s ≤ 0` and `s ≥ 1`. -/
def bumpHalf01 (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s) * Real.smoothTransition (2 * (1 - s))

lemma contDiff_bumpHalf01 {n : ℕ∞} : ContDiff ℝ n bumpHalf01 := by
  unfold bumpHalf01
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma bumpHalf01_nonneg (s : ℝ) : 0 ≤ bumpHalf01 s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bumpHalf01_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : bumpHalf01 s = 0 := by
  unfold bumpHalf01
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma bumpHalf01_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : bumpHalf01 s = 0 := by
  unfold bumpHalf01
  have h0 : Real.smoothTransition (2 * (1 - s)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, mul_zero]

lemma bumpHalf01_half : bumpHalf01 (1 / 2 : ℝ) = 1 := by
  unfold bumpHalf01
  have h1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  rw [h1, h2, Real.smoothTransition.one_of_one_le le_rfl, mul_one]

/-- Integral of `(bumpHalf01 t)²` over `[0, 1]`, strictly positive. -/
def stepSq01Mass : ℝ :=
  ∫ t in (0 : ℝ)..1, (bumpHalf01 t) ^ 2

lemma stepSq01Mass_pos : 0 < stepSq01Mass := by
  unfold stepSq01Mass
  have hcont : Continuous fun t : ℝ => (bumpHalf01 t) ^ 2 :=
    (contDiff_bumpHalf01 (n := 1)).continuous.pow 2
  have hopen : IsOpen {t : ℝ | (1 / 2 : ℝ) < (bumpHalf01 t) ^ 2} :=
    isOpen_lt continuous_const hcont
  have hmem : (1 / 2 : ℝ) ∈ {t : ℝ | (1 / 2 : ℝ) < (bumpHalf01 t) ^ 2} := by
    show (1 / 2 : ℝ) < (bumpHalf01 (1 / 2 : ℝ)) ^ 2
    rw [bumpHalf01_half]; norm_num
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen (1 / 2 : ℝ) hmem
  let r := min (ε / 2) (1 / 4 : ℝ)
  have hr_pos : 0 < r := lt_min (half_pos hε_pos) (by norm_num)
  have hr_le : r ≤ (1 / 4 : ℝ) := min_le_right (ε / 2) (1 / 4 : ℝ)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left (ε / 2) (1 / 4 : ℝ)) (half_lt_self hε_pos)
  let a := (1 / 2 : ℝ) - r
  let b := (1 / 2 : ℝ) + r
  have h0a : 0 ≤ a := by change 0 ≤ (1 / 2 : ℝ) - r; linarith
  have hab : a ≤ b := by change (1 / 2 : ℝ) - r ≤ (1 / 2 : ℝ) + r; linarith
  have hb1 : b ≤ 1 := by change (1 / 2 : ℝ) + r ≤ 1; linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b 1)
  have hI1 : 0 ≤ ∫ t in (0 : ℝ)..a, (bumpHalf01 t) ^ 2 :=
    intervalIntegral.integral_nonneg h0a fun t _ => sq_nonneg _
  have hI3 : 0 ≤ ∫ t in b..(1 : ℝ), (bumpHalf01 t) ^ 2 :=
    intervalIntegral.integral_nonneg hb1 fun t _ => sq_nonneg _
  have hI2 : r ≤ ∫ t in a..b, (bumpHalf01 t) ^ 2 := by
    have hconst : (∫ _ in a..b, (1 / 2 : ℝ)) = r := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      change ((1 / 2 : ℝ) + r - ((1 / 2 : ℝ) - r)) * (1 / 2 : ℝ) = r
      ring
    rw [← hconst]
    have hcont_half : Continuous (fun _ : ℝ => (1 / 2 : ℝ)) := continuous_const
    refine intervalIntegral.integral_mono_on hab
      (hcont_half.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b) fun t ht => ?_
    have ht1 : (1 / 2 : ℝ) - r ≤ t := ht.1
    have ht2 : t ≤ (1 / 2 : ℝ) + r := ht.2
    have hdist : dist t (1 / 2 : ℝ) < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact le_of_lt (hball hdist)
  linarith

/-- Smooth `C^∞` monotone step function `stepSq01 s = ∫_0^s (bumpHalf01 t)² dt` whose derivative is
the exact square `(bumpHalf01 s)²` of a `C^∞` function across all of `ℝ`. -/
def stepSq01 (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (bumpHalf01 t) ^ 2

lemma hasDerivAt_stepSq01 (s : ℝ) : HasDerivAt stepSq01 ((bumpHalf01 s) ^ 2) s := by
  have hcont : Continuous fun t : ℝ => (bumpHalf01 t) ^ 2 :=
    (contDiff_bumpHalf01 (n := 1)).continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

lemma contDiff_stepSq01 {n : ℕ∞} : ContDiff ℝ n stepSq01 := by
  have hinf : ContDiff ℝ ∞ stepSq01 :=
    contDiff_infty_iff_deriv.mpr
      ⟨fun s => (hasDerivAt_stepSq01 s).differentiableAt, by
        rw [show deriv stepSq01 = fun s => (bumpHalf01 s) ^ 2 from
          funext fun s => (hasDerivAt_stepSq01 s).deriv]
        exact (contDiff_bumpHalf01 (n := ⊤)).pow 2⟩
  exact hinf.of_le (by exact_mod_cast (le_top : n ≤ ⊤))

lemma stepSq01_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : stepSq01 s = 0 := by
  unfold stepSq01
  rw [intervalIntegral.integral_symm, neg_eq_zero]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    dsimp only
    rw [bumpHalf01_eq_zero_of_le_zero ht.2]; norm_num),
    intervalIntegral.integral_zero]

lemma stepSq01_eq_mass_of_one_le {s : ℝ} (hs : 1 ≤ s) : stepSq01 s = stepSq01Mass := by
  unfold stepSq01 stepSq01Mass
  have hcont : Continuous fun t : ℝ => (bumpHalf01 t) ^ 2 :=
    (contDiff_bumpHalf01 (n := 1)).continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 s)]
  have htail : (∫ t in (1 : ℝ)..s, (bumpHalf01 t) ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (by
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      dsimp only
      rw [bumpHalf01_eq_zero_of_one_le ht.1]; norm_num),
      intervalIntegral.integral_zero]
  rw [htail, add_zero]

lemma stepSq01_nonneg (s : ℝ) : 0 ≤ stepSq01 s := by
  by_cases hs : s ≤ 0
  · rw [stepSq01_eq_zero_of_nonpos hs]
  · push Not at hs
    unfold stepSq01
    exact intervalIntegral.integral_nonneg (le_of_lt hs) fun t _ => sq_nonneg _

lemma stepSq01_le_mass (s : ℝ) : stepSq01 s ≤ stepSq01Mass := by
  by_cases hs1 : 1 ≤ s
  · rw [stepSq01_eq_mass_of_one_le hs1]
  · push Not at hs1
    by_cases hs0 : s ≤ 0
    · rw [stepSq01_eq_zero_of_nonpos hs0]; exact le_of_lt stepSq01Mass_pos
    · push Not at hs0
      have hcont : Continuous fun t : ℝ => (bumpHalf01 t) ^ 2 :=
        (contDiff_bumpHalf01 (n := 1)).continuous.pow 2
      unfold stepSq01 stepSq01Mass
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s 1)]
      have hrem : 0 ≤ ∫ t in s..(1 : ℝ), (bumpHalf01 t) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hs1) fun t _ => sq_nonneg _
      linarith

/-- Two-chart partition weights `ψ_same(b, z), ψ_other(b, z)` on `S²`:
in North chart (`b = true`), `ψ_N = psiStereo2 (z 2, z 3)` and `ψ_S = 1 - psiStereo2 (z 2, z 3)`;
in South chart (`b = false`), `ψ_N = 1 - psiStereo2 (z 2, z 3)` and `ψ_S = psiStereo2 (z 2, z 3)`. -/
def chartWeightN (isNorth : Bool) (z : Vec4) : ℝ :=
  if isNorth then psiStereo2 (z 2, z 3) else 1 - psiStereo2 (z 2, z 3)

def chartWeightS (isNorth : Bool) (z : Vec4) : ℝ :=
  if isNorth then 1 - psiStereo2 (z 2, z 3) else psiStereo2 (z 2, z 3)

lemma chartWeightN_add_chartWeightS (b : Bool) (z : Vec4) :
    chartWeightN b z + chartWeightS b z = 1 := by
  cases b <;> simp [chartWeightN, chartWeightS]

lemma chartWeight_sq_sum_ge_half (b : Bool) (z : Vec4) :
    (1 / 2 : ℝ) ≤ (chartWeightN b z) ^ 2 + (chartWeightS b z) ^ 2 := by
  cases b <;> dsimp [chartWeightN, chartWeightS] <;>
    nlinarith [sq_nonneg (psiStereo2 (z 2, z 3) - (1 / 2 : ℝ))]

lemma contDiff_chartWeightN {n : ℕ∞} (b : Bool) :
    ContDiff ℝ n (chartWeightN b) := by
  have hpsi_n : ContDiff ℝ n psiStereo2 :=
    contDiff_psiStereo2.of_le (by exact_mod_cast (le_top : n ≤ ⊤))
  have hp : ContDiff ℝ n (fun z : Vec4 => (z 2, z 3)) :=
    (coordCLM4 2).contDiff.prodMk (coordCLM4 3).contDiff
  unfold chartWeightN
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact contDiff_const.sub (hpsi_n.comp hp)
  · exact hpsi_n.comp hp

lemma contDiff_chartWeightS {n : ℕ∞} (b : Bool) :
    ContDiff ℝ n (chartWeightS b) := by
  have h : chartWeightS b = fun z => 1 - chartWeightN b z := by
    ext z; linarith [chartWeightN_add_chartWeightS b z]
  rw [h]; exact contDiff_const.sub (contDiff_chartWeightN b)

lemma chartWeightN_stereoTransition4 {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    chartWeightN false (stereoTransition4 z) = chartWeightN true z := by
  dsimp [chartWeightN]
  have hp : normSq2 (z 2, z 3) ≠ 0 := hz
  have hst : (stereoTransition4 z 2, stereoTransition4 z 3) = stereoTransition2 (z 2, z 3) := by
    simp [stereoTransition4, stereoTransition2, normSq2]
  rw [hst]
  linarith [psiStereo2_partition hp]

lemma chartWeightS_stereoTransition4 {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    chartWeightS false (stereoTransition4 z) = chartWeightS true z := by
  linarith [chartWeightN_add_chartWeightS false (stereoTransition4 z),
    chartWeightN_add_chartWeightS true z, chartWeightN_stereoTransition4 hz]

@[simp] lemma chartWeightN_halfTurnPolar4 (b : Bool) (z : Vec4) :
    chartWeightN b (halfTurnPolar4 z) = chartWeightN b z := by
  cases b <;> simp [chartWeightN, psiStereo2, normSq2, halfTurnPolar4]

@[simp] lemma chartWeightS_halfTurnPolar4 (b : Bool) (z : Vec4) :
    chartWeightS b (halfTurnPolar4 z) = chartWeightS b z := by
  cases b <;> simp [chartWeightS, psiStereo2, normSq2, halfTurnPolar4]

lemma chartWeightN_eq_zero_of_ge_two {z : Vec4} (hz : 2 ≤ (z 2) ^ 2 + (z 3) ^ 2) :
    chartWeightN true z = 0 :=
  psiStereo2_eq_zero_of_ge hz

lemma chartWeightS_eq_zero_of_ge_two {z : Vec4} (hz : 2 ≤ (z 2) ^ 2 + (z 3) ^ 2) :
    chartWeightS false z = 0 :=
  psiStereo2_eq_zero_of_ge hz

/-- **Two-Chart Balancing Bump Identity**:
For any positive deficit `L(z) > 0` and positive chart integrals `I_N(z) > 0`, `I_S(z) > 0`, setting
`a_N = chartWeightN b z * √(L / ((w_N² + w_S²) * I_N))` and
`a_S = chartWeightS b z * √(L / ((w_N² + w_S²) * I_S))` yields strictly positive radicands and
exact algebraic balance `a_N² * I_N + a_S² * I_S = L`. -/
lemma twoChart_balancing_sq_sum (b : Bool) (z : Vec4) {L I_N I_S : ℝ}
    (hL : 0 ≤ L) (hIN : 0 < I_N) (hIS : 0 < I_S) :
    let W2 := (chartWeightN b z) ^ 2 + (chartWeightS b z) ^ 2
    let a_N := chartWeightN b z * Real.sqrt (L / (W2 * I_N))
    let a_S := chartWeightS b z * Real.sqrt (L / (W2 * I_S))
    a_N ^ 2 * I_N + a_S ^ 2 * I_S = L := by
  have hW2 : 0 < (chartWeightN b z) ^ 2 + (chartWeightS b z) ^ 2 :=
    lt_of_lt_of_le (by norm_num) (chartWeight_sq_sum_ge_half b z)
  dsimp only
  rw [mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hL (mul_nonneg (le_of_lt hW2) (le_of_lt hIN))),
      Real.sq_sqrt (div_nonneg hL (mul_nonneg (le_of_lt hW2) (le_of_lt hIS)))]
  have hW2_ne : (chartWeightN b z) ^ 2 + (chartWeightS b z) ^ 2 ≠ 0 := ne_of_gt hW2
  have hIN_ne : I_N ≠ 0 := ne_of_gt hIN
  have hIS_ne : I_S ≠ 0 := ne_of_gt hIS
  field_simp [hW2_ne, hIN_ne, hIS_ne]

/-! #### 3.4 Exterior Boyer–Lindquist Outgoing Expansion Positivity (`M₁ ≥ 0`, `|a₁| ≤ M₁`, `r₁ > r_+`) -/

/-- Exact 2×2 angular determinant of `kerrIngoingPolarMetric4` at any `(v_K, r, X, Y)` (`r > 0`):
`g_{22} g_{33} - g_{23}² = (roundWeight4 z)² * kerrBL_A M a r (stereoY isNorth X Y)`. -/
lemma kerrIngoingPolarMetric4_angular_det (isNorth : Bool) {M r : ℝ}
    (_hM : 0 ≤ M) (hr : 0 < r) (a vK X Y : ℝ) :
    kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 2 2 *
      kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 3 3 -
      (kerrIngoingPolarMetric4 isNorth M a (mkVec4 vK r X Y) 2 3) ^ 2 =
      (4 / (1 + (X ^ 2 + Y ^ 2)) ^ 2) ^ 2 * kerrBL_A M a r (stereoY isNorth X Y) := by
  let y0 := mkVec4 vK r X Y
  let g := kerrIngoingPolarMetric4 isNorth M a y0
  change g 2 2 * g 3 3 - (g 2 3) ^ 2 = _
  set y := stereoY isNorth X Y
  have hSig_pos : 0 < kerrSigma a r y := by
    unfold kerrSigma; nlinarith [sq_pos_of_pos hr, sq_nonneg (a * y)]
  have hSig_ne : kerrSigma a r y ≠ 0 := ne_of_gt hSig_pos
  set p := 1 + (X ^ 2 + Y ^ 2)
  have hp_ne : p ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  let D := kerrIngoingPolarData4 M a
  let Q := if isNorth then D.Qpos r y else D.Qneg r y
  have hg22 : g 2 2 = (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  have hg23 : g 2 3 = (8 * X * Y / p ^ 3) * Q := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  have hg33 : g 3 3 = (4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q) := by
    simp [g, y0, y, p, D, Q, kerrIngoingPolarMetric4, stereoSym2OfPolarData4, kerrIngoingPolarData4]
  rw [hg22, hg23, hg33]
  have hdet_alg :
      (4 / p ^ 2) * (D.H33 r y + (2 * X ^ 2 / p) * Q) *
        ((4 / p ^ 2) * (D.H33 r y + (2 * Y ^ 2 / p) * Q)) -
        ((8 * X * Y / p ^ 3) * Q) ^ 2 =
      (4 / p ^ 2) ^ 2 * D.H33 r y * (D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q) := by
    field_simp [hp_ne]; ring
  rw [hdet_alg]
  have h2r2_Q : (2 * (X ^ 2 + Y ^ 2) / p) * Q =
      -((1 - y ^ 2) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := by
    cases isNorth
    · have h1py : 2 * (X ^ 2 + Y ^ 2) / p = 1 + y := by
        dsimp [y, stereoY, poleSign, p]; field_simp [hp_ne]; ring
      have hQf : Q = -((1 - y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := rfl
      rw [h1py, hQf]; ring
    · have h1my : 2 * (X ^ 2 + Y ^ 2) / p = 1 - y := by
        dsimp [y, stereoY, poleSign, p]; field_simp [hp_ne]; ring
      have hQt : Q = -((1 + y) * a ^ 2 * (kerrSigma a r y + 2 * M * r)) / kerrSigma a r y := rfl
      rw [h1my, hQt]; ring
  have hsum_Sig : D.H33 r y + (2 * (X ^ 2 + Y ^ 2) / p) * Q = kerrSigma a r y := by
    rw [h2r2_Q]
    dsimp [D, kerrIngoingPolarData4]
    have hA_eq := kerrBL_A_eq M a r y
    have hA_def : ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) =
        kerrBL_A M a r y := rfl
    rw [hA_def, hA_eq]
    have hSig_def : r ^ 2 + a ^ 2 - a ^ 2 * (1 - y ^ 2) = kerrSigma a r y := by
      unfold kerrSigma; ring
    field_simp [hSig_ne]
    linear_combination kerrSigma a r y * hSig_def
  rw [hsum_Sig]
  dsimp [D, kerrIngoingPolarData4]
  have hA_def : ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * (1 - y ^ 2)) =
      kerrBL_A M a r y := rfl
  rw [hA_def]
  field_simp [hSig_ne]

/-- Strict radial monotonicity `∂_r (kerrBL_A M₁ a₁ r y) ≥ 4 r³ > 0` for all `0 ≤ M₁`, `r > 0`,
and `y² ≤ 1` (including flat 4D Minkowski `M₁ = a₁ = 0` and Schwarzschild `a₁ = 0`). -/
lemma hasDerivAt_kerrBL_A_r_pos (M₁ a₁ r y : ℝ) :
    HasDerivAt (fun ρ => kerrBL_A M₁ a₁ ρ y)
      (4 * r ^ 3 + 2 * r * a₁ ^ 2 * (1 + y ^ 2) + 2 * M₁ * a₁ ^ 2 * (1 - y ^ 2)) r := by
  have hpoly : (fun ρ => kerrBL_A M₁ a₁ ρ y) =
      fun ρ => ρ ^ 4 + a₁ ^ 2 * (1 + y ^ 2) * ρ ^ 2 + 2 * M₁ * a₁ ^ 2 * (1 - y ^ 2) * ρ +
        a₁ ^ 4 * y ^ 2 := by
    ext ρ; unfold kerrBL_A kerrDelta; ring
  rw [hpoly]
  have hd4 : HasDerivAt (fun ρ : ℝ => ρ ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hd2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hd1 : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id r
  convert (((hd4.add (hd2.const_mul (a₁ ^ 2 * (1 + y ^ 2)))).add
    (hd1.const_mul (2 * M₁ * a₁ ^ 2 * (1 - y ^ 2)))).add_const (a₁ ^ 4 * y ^ 2)) using 1
  ring

private def blCollarDmin (M₁ a₁ r₁ : ℝ) : ℝ :=
  let Δ₁ := kerrDelta M₁ a₁ r₁
  let A_max : ℝ := (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * Δ₁ + 1
  let rdot_min : ℝ := Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt A_max)
  rdot_min * (4 / 25 : ℝ) ^ 2 * (4 * r₁ ^ 3)

private lemma blCollarDmin_pos {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) :
    0 < blCollarDmin M₁ a₁ r₁ := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  have hΔ₁_pos : 0 < kerrDelta M₁ a₁ r₁ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  have hA_max_pos : 0 < (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1 := by positivity
  have hrdot_min_pos :
      0 < kerrDelta M₁ a₁ r₁ /
        (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt ((r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1)) :=
    div_pos hΔ₁_pos (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_max_pos])
  unfold blCollarDmin
  exact mul_pos (mul_pos hrdot_min_pos (by norm_num)) (by positivity)

private lemma bilinForm4_basisVec4 (M0 : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4) :
    bilinForm4 M0 (basisVec4 A) (basisVec4 B) = M0 A B := by
  unfold bilinForm4
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_four, basisVec4_apply]

private lemma sum_bilin_deriv_basisVec4
    (fd G0 : Fin 4 → Fin 4 → ℝ) (dVA dVB : Fin 4 → ℝ) (A B : Fin 4) :
    fd A B + (∑ μ : Fin 4, G0 μ B * dVA μ) + (∑ ν : Fin 4, G0 A ν * dVB ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((fd μ ν * basisVec4 A μ + G0 μ ν * dVA μ) * basisVec4 B ν +
          G0 μ ν * basisVec4 A μ * dVB ν) := by
  fin_cases A <;> fin_cases B <;>
    simp [Fin.sum_univ_four, basisVec4_apply] <;> ring

private lemma blCollarDelta0_deriv_algebra
    (X Y a₁ pd qv hv r22 r23 r33 rd rdp phd phdp : ℝ) (hpd : pd ≠ 0) :
    let g12 := (4 * a₁ * Y) / pd ^ 2
    let g13 := (-4 * a₁ * X) / pd ^ 2
    let g22 := (4 / pd ^ 2) * (hv + (2 * X ^ 2 / pd) * qv)
    let g23 := (8 * X * Y / pd ^ 3) * qv
    let g33 := (4 / pd ^ 2) * (hv + (2 * Y ^ 2 / pd) * qv)
    let d22 := (rd * r22 + phd * ((4 / pd ^ 2) * (-4 * X * Y / pd * qv))) +
      (g12 * (2 * X * rdp) + g22 * (-2 * X * Y * phdp) + g23 * (phd + 2 * X ^ 2 * phdp)) +
      (g12 * (2 * X * rdp) + g22 * (-2 * X * Y * phdp) + g23 * (phd + 2 * X ^ 2 * phdp))
    let d23 := (rd * r23 + phd * ((8 * (X ^ 2 - Y ^ 2) / pd ^ 3) * qv)) +
      (g13 * (2 * X * rdp) + g23 * (-2 * X * Y * phdp) + g33 * (phd + 2 * X ^ 2 * phdp)) +
      (g12 * (2 * Y * rdp) + g22 * (-phd - 2 * Y ^ 2 * phdp) + g23 * (2 * X * Y * phdp))
    let d33 := (rd * r33 + phd * ((4 / pd ^ 2) * (4 * X * Y / pd * qv))) +
      (g13 * (2 * Y * rdp) + g23 * (-phd - 2 * Y ^ 2 * phdp) + g33 * (2 * X * Y * phdp)) +
      (g13 * (2 * Y * rdp) + g23 * (-phd - 2 * Y ^ 2 * phdp) + g33 * (2 * X * Y * phdp))
    rd * (g33 * r22 + g22 * r33 - 2 * g23 * r23) =
      (d22 * g33 + g22 * d33) - (d23 * g23 + g23 * d23) := by
  intro g12 g13 g22 g23 g33 d22 d23 d33
  dsimp only [g12, g13, g22, g23, g33, d22, d23, d33]
  field_simp [hpd]
  ring

private lemma kerrIngoingPolarMetric4_fderiv_azim_and_rad
    (b : Bool) {M₁ r₁ : ℝ} (hM₁ : 0 ≤ M₁) (hr_pos : 0 < r₁) (a₁ vK₁ X Y : ℝ)
    (hgK_diff : ∀ μ ν : Fin 4,
      DifferentiableAt ℝ (fun y => kerrIngoingPolarMetric4 b M₁ a₁ y μ ν)
        (mkVec4 vK₁ r₁ X Y)) :
    let g_K := kerrIngoingPolarMetric4 b M₁ a₁
    let y₀ := mkVec4 vK₁ r₁ X Y
    let p_den : ℝ := 1 + (X ^ 2 + Y ^ 2)
    let y_val : ℝ := stereoY b X Y
    let D_kerr := kerrIngoingPolarData4 M₁ a₁
    let H_val : ℝ := D_kerr.H33 r₁ y_val
    let Q_val : ℝ := if b then D_kerr.Qpos r₁ y_val else D_kerr.Qneg r₁ y_val
    (g_K y₀ 1 2 = (4 * a₁ * Y) / p_den ^ 2 ∧
     g_K y₀ 2 1 = (4 * a₁ * Y) / p_den ^ 2 ∧
     g_K y₀ 1 3 = (-4 * a₁ * X) / p_den ^ 2 ∧
     g_K y₀ 3 1 = (-4 * a₁ * X) / p_den ^ 2 ∧
     g_K y₀ 2 2 = (4 / p_den ^ 2) * (H_val + (2 * X ^ 2 / p_den) * Q_val) ∧
     g_K y₀ 2 3 = (8 * X * Y / p_den ^ 3) * Q_val ∧
     g_K y₀ 3 2 = (8 * X * Y / p_den ^ 3) * Q_val ∧
     g_K y₀ 3 3 = (4 / p_den ^ 2) * (H_val + (2 * Y ^ 2 / p_den) * Q_val)) ∧
    (fderiv ℝ (fun y => g_K y 2 2) y₀ (mkVec4 1 0 (-Y) X) =
        (4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val) ∧
     fderiv ℝ (fun y => g_K y 2 3) y₀ (mkVec4 1 0 (-Y) X) =
        (8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val ∧
     fderiv ℝ (fun y => g_K y 3 3) y₀ (mkVec4 1 0 (-Y) X) =
        (4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val)) ∧
    (∀ A B : Fin 4, fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 0) = 0) ∧
    (g_K y₀ 3 3 * fderiv ℝ (fun y => g_K y 2 2) y₀ (basisVec4 1) +
       g_K y₀ 2 2 * fderiv ℝ (fun y => g_K y 3 3) y₀ (basisVec4 1) -
       2 * g_K y₀ 2 3 * fderiv ℝ (fun y => g_K y 2 3) y₀ (basisVec4 1) =
     (4 / p_den ^ 2) ^ 2 *
       (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
         2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) := by
  intro g_K y₀ p_den y_val D_kerr H_val Q_val
  have h_entries :
      g_K y₀ 1 2 = (4 * a₁ * Y) / p_den ^ 2 ∧
      g_K y₀ 2 1 = (4 * a₁ * Y) / p_den ^ 2 ∧
      g_K y₀ 1 3 = (-4 * a₁ * X) / p_den ^ 2 ∧
      g_K y₀ 3 1 = (-4 * a₁ * X) / p_den ^ 2 ∧
      g_K y₀ 2 2 = (4 / p_den ^ 2) * (H_val + (2 * X ^ 2 / p_den) * Q_val) ∧
      g_K y₀ 2 3 = (8 * X * Y / p_den ^ 3) * Q_val ∧
      g_K y₀ 3 2 = (8 * X * Y / p_den ^ 3) * Q_val ∧
      g_K y₀ 3 3 = (4 / p_den ^ 2) * (H_val + (2 * Y ^ 2 / p_den) * Q_val) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [g_K, y₀, y_val, p_den, D_kerr, H_val, Q_val, kerrIngoingPolarMetric4,
        stereoSym2OfPolarData4]
      simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      simp [kerrIngoingPolarData4]
      try ring
  let rot : ℝ → Vec4 := fun θ =>
    mkVec4 (vK₁ + θ) r₁ (X * Real.cos θ - Y * Real.sin θ) (X * Real.sin θ + Y * Real.cos θ)
  have hrot_0 : rot 0 = y₀ := by ext i; fin_cases i <;> simp [rot, y₀]
  have hrot_r2 : ∀ θ : ℝ, (rot θ 2) ^ 2 + (rot θ 3) ^ 2 = X ^ 2 + Y ^ 2 := fun θ => by
    dsimp [rot]
    linear_combination (X ^ 2 + Y ^ 2) * Real.cos_sq_add_sin_sq θ
  have hu_rot : HasDerivAt (fun θ : ℝ => X * Real.cos θ - Y * Real.sin θ) (-Y) 0 := by
    have hd : HasDerivAt (fun θ : ℝ => X * Real.cos θ - Y * Real.sin θ)
        (X * -Real.sin 0 - Y * Real.cos 0) 0 :=
      ((Real.hasDerivAt_cos 0).const_mul X).sub ((Real.hasDerivAt_sin 0).const_mul Y)
    simpa using hd
  have hv_rot : HasDerivAt (fun θ : ℝ => X * Real.sin θ + Y * Real.cos θ) X 0 := by
    have hd : HasDerivAt (fun θ : ℝ => X * Real.sin θ + Y * Real.cos θ)
        (X * Real.cos 0 + Y * -Real.sin 0) 0 :=
      ((Real.hasDerivAt_sin 0).const_mul X).add ((Real.hasDerivAt_cos 0).const_mul Y)
    simpa using hd
  have hrot_deriv : HasDerivAt rot (mkVec4 1 0 (-Y) X) 0 := by
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    change HasDerivAt (fun θ : ℝ => eLp ![vK₁ + θ, r₁, X * Real.cos θ - Y * Real.sin θ,
      X * Real.sin θ + Y * Real.cos θ]) (eLp ![1, 0, -Y, X]) 0
    refine eLp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons]
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add vK₁
    · exact hasDerivAt_const 0 r₁
    · exact hu_rot
    · exact hv_rot
  have hfderiv_azim :
      fderiv ℝ (fun y => g_K y 2 2) y₀ (mkVec4 1 0 (-Y) X) = (4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val) ∧
      fderiv ℝ (fun y => g_K y 2 3) y₀ (mkVec4 1 0 (-Y) X) = (8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val ∧
      fderiv ℝ (fun y => g_K y 3 3) y₀ (mkVec4 1 0 (-Y) X) = (4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val) := by
    have hy_rot : ∀ θ : ℝ, stereoY b (rot θ 2) (rot θ 3) = y_val := fun θ => by
      dsimp [y_val, stereoY]; rw [hrot_r2 θ]
    have hp_rot : ∀ θ : ℝ, 1 + ((rot θ 2) ^ 2 + (rot θ 3) ^ 2) = p_den := fun θ => by
      dsimp [p_den]; rw [hrot_r2 θ]
    refine ⟨?_, ?_, ?_⟩
    · have hg_at : HasFDerivAt (fun y => g_K y 2 2) (fderiv ℝ (fun y => g_K y 2 2) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 2 2).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 2 2) =
          fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.cos θ - Y * Real.sin θ) ^ 2 / p_den) * Q_val) := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, H_val, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.cos θ - Y * Real.sin θ) ^ 2 / p_den) * Q_val))
          ((4 / p_den ^ 2) * (-4 * X * Y / p_den * Q_val)) 0 := by
        have hsq : HasDerivAt (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) ^ 2) (-2 * X * Y) 0 := by
          have h1 : HasDerivAt
              (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) *
                (X * Real.cos θ - Y * Real.sin θ))
              (-2 * X * Y) 0 := by
            convert hu_rot.mul hu_rot using 1; simp; ring
          have hsq_eq : (fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) ^ 2) =
              fun θ : ℝ => (X * Real.cos θ - Y * Real.sin θ) *
                (X * Real.cos θ - Y * Real.sin θ) := by ext θ; ring
          rw [hsq_eq]; exact h1
        have hfull := (((hsq.const_mul 2).div_const p_den).mul_const Q_val).const_add H_val
          |>.const_mul (4 / p_den ^ 2)
        convert hfull using 1; ring
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
    · have hg_at : HasFDerivAt (fun y => g_K y 2 3) (fderiv ℝ (fun y => g_K y 2 3) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 2 3).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 2 3) =
          fun θ : ℝ => (8 * (X * Real.cos θ - Y * Real.sin θ) *
            (X * Real.sin θ + Y * Real.cos θ) / p_den ^ 3) * Q_val := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (8 * (X * Real.cos θ - Y * Real.sin θ) *
            (X * Real.sin θ + Y * Real.cos θ) / p_den ^ 3) * Q_val)
          ((8 * (X ^ 2 - Y ^ 2) / p_den ^ 3) * Q_val) 0 := by
        have hprod : HasDerivAt
            (fun θ : ℝ => 8 * (X * Real.cos θ - Y * Real.sin θ) *
              (X * Real.sin θ + Y * Real.cos θ))
            (8 * (X ^ 2 - Y ^ 2)) 0 := by
          have h1 := (hu_rot.const_mul 8).mul hv_rot
          convert h1 using 1; simp; ring
        have hfull := (hprod.div_const (p_den ^ 3)).mul_const Q_val
        convert hfull using 1
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
    · have hg_at : HasFDerivAt (fun y => g_K y 3 3) (fderiv ℝ (fun y => g_K y 3 3) y₀) (rot 0) := by
        rw [hrot_0]; exact (hgK_diff 3 3).hasFDerivAt
      have hc := hg_at.comp_hasDerivAt (0 : ℝ) hrot_deriv
      have hfn : (fun θ : ℝ => g_K (rot θ) 3 3) =
          fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.sin θ + Y * Real.cos θ) ^ 2 / p_den) * Q_val) := by
        ext θ
        dsimp only [g_K, kerrIngoingPolarMetric4, stereoSym2OfPolarData4]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        have hr1 : rot θ 1 = r₁ := by simp [rot]
        rw [hr1, hy_rot θ, hp_rot θ]
        cases b <;> dsimp [rot, H_val, Q_val, D_kerr, kerrIngoingPolarData4] <;> ring
      have hd_explicit : HasDerivAt
          (fun θ : ℝ => (4 / p_den ^ 2) *
            (H_val + (2 * (X * Real.sin θ + Y * Real.cos θ) ^ 2 / p_den) * Q_val))
          ((4 / p_den ^ 2) * (4 * X * Y / p_den * Q_val)) 0 := by
        have hsq : HasDerivAt (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) ^ 2) (2 * X * Y) 0 := by
          have h1 : HasDerivAt
              (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) *
                (X * Real.sin θ + Y * Real.cos θ))
              (2 * X * Y) 0 := by
            convert hv_rot.mul hv_rot using 1; simp; ring
          have hsq_eq : (fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) ^ 2) =
              fun θ : ℝ => (X * Real.sin θ + Y * Real.cos θ) *
                (X * Real.sin θ + Y * Real.cos θ) := by ext θ; ring
          rw [hsq_eq]; exact h1
        have hfull := (((hsq.const_mul 2).div_const p_den).mul_const Q_val).const_add H_val
          |>.const_mul (4 / p_den ^ 2)
        convert hfull using 1; ring
      rw [Function.comp_def, hfn] at hc
      exact hc.unique hd_explicit
  have hfderiv_v0 : ∀ A B : Fin 4,
      fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 0) = 0 := fun A B => by
    have hsh : HasDerivAt (fun t : ℝ => y₀ + t • basisVec4 0) (basisVec4 0) 0 :=
      hasDerivAt_shift_basisVec4 y₀ 0 0
    have hy0_sh : y₀ + (0 : ℝ) • basisVec4 0 = y₀ := by simp
    have hg_at : HasFDerivAt (fun y => g_K y A B) (fderiv ℝ (fun y => g_K y A B) y₀)
        (y₀ + (0 : ℝ) • basisVec4 0) := by
      rw [hy0_sh]; exact (hgK_diff A B).hasFDerivAt
    have hc := hg_at.comp_hasDerivAt (0 : ℝ) hsh
    have hconst : (fun t : ℝ => g_K (y₀ + t • basisVec4 0) A B) =
        fun _ => g_K y₀ A B := by
      ext t
      fin_cases A <;> fin_cases B <;>
        simp [g_K, y₀, basisVec4_apply, kerrIngoingPolarMetric4, stereoSym2OfPolarData4,
          kerrIngoingPolarData4, stereoY]
    rw [Function.comp_def, hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  let r_deriv : Fin 4 → Fin 4 → ℝ := fun A B =>
    fderiv ℝ (fun y => g_K y A B) y₀ (basisVec4 1)
  have hdet_r_deriv :
      g_K y₀ 3 3 * r_deriv 2 2 + g_K y₀ 2 2 * r_deriv 3 3 -
        2 * g_K y₀ 2 3 * r_deriv 2 3 =
      (4 / p_den ^ 2) ^ 2 *
        (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
          2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) := by
    let rad : ℝ → Vec4 := fun ρ => y₀ + (ρ - r₁) • basisVec4 1
    have hrad_r1 : rad r₁ = y₀ := by simp [rad]
    have hrad_eq : ∀ ρ : ℝ, rad ρ = mkVec4 vK₁ ρ X Y := fun ρ => by
      ext i; fin_cases i <;> simp [rad, y₀, basisVec4_apply]
    have hrad_d : HasDerivAt rad (basisVec4 1) r₁ := by
      have h1 : HasDerivAt (fun ρ : ℝ => ρ - r₁) 1 r₁ := by
        simpa using (hasDerivAt_id r₁).sub_const r₁
      have h2 : HasDerivAt rad (0 + (1 : ℝ) • basisVec4 1) r₁ :=
        (hasDerivAt_const r₁ y₀).add (h1.smul_const (basisVec4 1))
      rwa [zero_add, one_smul] at h2
    have hcomp_rad : ∀ A B : Fin 4,
        HasDerivAt (fun ρ : ℝ => g_K (rad ρ) A B) (r_deriv A B) r₁ := fun A B => by
      dsimp [r_deriv]
      have hg_at : HasFDerivAt (fun y => g_K y A B) (fderiv ℝ (fun y => g_K y A B) y₀) (rad r₁) := by
        rw [hrad_r1]; exact (hgK_diff A B).hasFDerivAt
      exact hg_at.comp_hasDerivAt r₁ hrad_d
    have hd_lhs : HasDerivAt
        (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2)
        ((r_deriv 2 2 * g_K (rad r₁) 3 3 + g_K (rad r₁) 2 2 * r_deriv 3 3) -
          (r_deriv 2 3 * g_K (rad r₁) 2 3 + g_K (rad r₁) 2 3 * r_deriv 2 3)) r₁ := by
      have h1 : HasDerivAt
          (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 -
            g_K (rad ρ) 2 3 * g_K (rad ρ) 2 3)
          ((r_deriv 2 2 * g_K (rad r₁) 3 3 + g_K (rad r₁) 2 2 * r_deriv 3 3) -
            (r_deriv 2 3 * g_K (rad r₁) 2 3 + g_K (rad r₁) 2 3 * r_deriv 2 3)) r₁ :=
        ((hcomp_rad 2 2).mul (hcomp_rad 3 3)).sub ((hcomp_rad 2 3).mul (hcomp_rad 2 3))
      have hfn_sq : (fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2) =
          fun ρ : ℝ => g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 -
            g_K (rad ρ) 2 3 * g_K (rad ρ) 2 3 := by ext ρ; ring
      rw [hfn_sq]; exact h1
    have hev_det : (fun ρ : ℝ =>
        g_K (rad ρ) 2 2 * g_K (rad ρ) 3 3 - (g_K (rad ρ) 2 3) ^ 2) =ᶠ[𝓝 r₁]
        fun ρ : ℝ => (4 / p_den ^ 2) ^ 2 * kerrBL_A M₁ a₁ ρ y_val := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with ρ hρ
      rw [hrad_eq ρ]
      exact kerrIngoingPolarMetric4_angular_det b hM₁ hρ a₁ vK₁ X Y
    have hd_rhs : HasDerivAt (fun ρ : ℝ => (4 / p_den ^ 2) ^ 2 * kerrBL_A M₁ a₁ ρ y_val)
        ((4 / p_den ^ 2) ^ 2 *
          (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
            2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) r₁ :=
      (hasDerivAt_kerrBL_A_r_pos M₁ a₁ r₁ y_val).const_mul _
    have heq := (hd_lhs.congr_of_eventuallyEq hev_det.symm).unique hd_rhs
    rw [hrad_r1] at heq
    linarith
  exact ⟨h_entries, hfderiv_azim, hfderiv_v0, hdet_r_deriv⟩

private lemma blCollarDelta0_pderiv1_ge {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hS₀ : ∀ isNorth : Bool,
      OutgoingNullSliceData4 (v₁ - δ₀) (v₁ + δ₀) v₁ 0
        kerrPositiveRadiusDomain4
        (kerrIngoingPolarMetric4 isNorth M₁ a₁)
        (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁))
    (hv1_₀ : ∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀), w 1 = v₁ →
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
      sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
        blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3))
    (b : Bool) (X Y : ℝ) (hXY : X ^ 2 + Y ^ 2 < 4) :
    blCollarDmin M₁ a₁ r₁ ≤
      pderiv4 1 (collarDelta0 (kerrIngoingPolarMetric4 b M₁ a₁)
        (blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁)) (mkVec4 0 v₁ X Y) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec_ode⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ_base : ℝ := min δ₀ (δ_ode / 4)
  have hδ_base_pos : 0 < δ_base := lt_min hδ₀_pos (by linarith)
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  have hsub_base : cylH4 (v₁ - δ_base) (v₁ + δ_base) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith [min_le_left δ₀ (δ_ode / 4)]) hw.1.1,
      lt_of_lt_of_le hw.1.2 (by linarith [min_le_left δ₀ (δ_ode / 4)])⟩, hw.2⟩
  let Δ₁ := kerrDelta M₁ a₁ r₁
  have hΔ₁_pos : 0 < Δ₁ := kerrDelta_pos_of_gt_outerHorizonRadius hM₁ ha₁ hr₁
  let A_max : ℝ := (r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * Δ₁ + 1
  have hA_max_pos : 0 < A_max := by dsimp [A_max]; positivity
  let rdot_min : ℝ := Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt A_max)
  have hrdot_min_pos : 0 < rdot_min :=
    div_pos hΔ₁_pos (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_max_pos])
  let D_min : ℝ := blCollarDmin M₁ a₁ r₁
  suffices D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y) from this
  show D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y)
  have _ : True := trivial
  exact (by
    let z := mkVec4 0 v₁ X Y
    have hz_base : z ∈ cylH4 (v₁ - δ_base) (v₁ + δ_base) :=
      ⟨⟨by show v₁ - δ_base < v₁; linarith, by show v₁ < v₁ + δ_base; linarith⟩,
       by simpa [z] using hXY⟩
    have hz₀ : z ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := hsub_base hz_base
    have hz0 : z 0 = 0 := by simp [z]
    have hz1 : z 1 = v₁ := by simp [z]
    have h2δ : 2 * δ_base ≤ δ_ode := by linarith [min_le_right δ₀ (δ_ode / 4)]
    obtain ⟨hV1_z, hV2_z, hV3_z⟩ :=
      (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ_base_pos h2δ (hspec_ode b) z hz_base hz1
    have hΦ_z : Φ₀ b z = mkVec4 vK₁ r₁ X Y := (hv1_₀ b z hz₀ hz1).1
    -- Express `blOutgoingRdot` and `blOutgoingPhidot` as `C^∞` functions of `r2 = X² + Y²`:
    let yOfR2 : ℝ → ℝ := fun s => poleSign b * (1 - s) / (1 + s)
    let AOfR2 : ℝ → ℝ := fun s => kerrBL_A M₁ a₁ r₁ (yOfR2 s)
    let rdotOfR2 : ℝ → ℝ := fun s => Δ₁ / (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (AOfR2 s))
    let phidotOfR2 : ℝ → ℝ := fun s =>
      (2 * M₁ * a₁ * r₁ + a₁ * kerrSigma a₁ r₁ (yOfR2 s) * rdotOfR2 s) / AOfR2 s
    have hy_r2 : ∀ u v : ℝ, yOfR2 (u ^ 2 + v ^ 2) = stereoY b u v := fun u v => rfl
    have hrd_r2 : ∀ u v : ℝ, rdotOfR2 (u ^ 2 + v ^ 2) = blOutgoingRdot b M₁ a₁ r₁ u v :=
      fun u v => rfl
    have hphd_r2 : ∀ u v : ℝ, phidotOfR2 (u ^ 2 + v ^ 2) = blOutgoingPhidot b M₁ a₁ r₁ u v :=
      fun u v => rfl
    let s₀ : ℝ := X ^ 2 + Y ^ 2
    have hs₀_pos : -1 < s₀ := by dsimp [s₀]; linarith [sq_nonneg X, sq_nonneg Y]
    have hy_diff : DifferentiableAt ℝ yOfR2 s₀ := by
      dsimp [yOfR2]
      exact ((differentiableAt_const _).mul ((differentiableAt_const 1).sub differentiableAt_id)).div
        ((differentiableAt_const 1).add differentiableAt_id) (by linarith)
    have hA_s₀_pos : 0 < AOfR2 s₀ := by
      change 0 < kerrBL_A M₁ a₁ r₁ (yOfR2 (X ^ 2 + Y ^ 2))
      rw [hy_r2]; exact kerrBL_A_pos b hM₁ hr_pos a₁ X Y
    have hA_diff : DifferentiableAt ℝ AOfR2 s₀ := by
      dsimp [AOfR2, kerrBL_A]
      exact (differentiableAt_const _).sub
        ((differentiableAt_const _).mul ((differentiableAt_const 1).sub (hy_diff.pow 2)))
    have hrd_diff : DifferentiableAt ℝ rdotOfR2 s₀ := by
      dsimp [rdotOfR2]
      refine (differentiableAt_const Δ₁).div
        ((differentiableAt_const _).add (hA_diff.sqrt (ne_of_gt hA_s₀_pos))) ?_
      exact ne_of_gt (by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a₁, Real.sqrt_pos.mpr hA_s₀_pos])
    have hphd_diff : DifferentiableAt ℝ phidotOfR2 s₀ := by
      dsimp [phidotOfR2, kerrSigma]
      exact ((differentiableAt_const _).add
        (((differentiableAt_const _).mul
          ((differentiableAt_const _).add ((differentiableAt_const _).mul (hy_diff.pow 2)))).mul
          hrd_diff)).div hA_diff (ne_of_gt hA_s₀_pos)
    let rd_p := deriv rdotOfR2 s₀
    let phd := phidotOfR2 s₀
    let phd_p := deriv phidotOfR2 s₀
    let rd := rdotOfR2 s₀
    -- Compute `pderiv4 1 (sliceTangentVec4 (Φ₀ b) A · μ) z` (`A ∈ {2, 3}`) via `pderiv4_comm`:
    have hopen_₀ := isOpen_cylH4 (v₁ - δ₀) (v₁ + δ₀)
    have hΦ_cd3 : ContDiffOn ℝ 3 (Φ₀ b) (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := (hS₀ b).Φ₀_cd 3
    have hV_eq_pd : ∀ (A : Fin 4), A ≠ 0 → ∀ w : Vec4, ∀ μ : Fin 4,
        sliceTangentVec4 (Φ₀ b) A w μ = pderiv4 A (fun u => Φ₀ b u μ) (projH4 w) :=
      fun _ _ _ _ => rfl
    have hp1_V : ∀ (A : Fin 4), A = 2 ∨ A = 3 → ∀ μ : Fin 4,
        pderiv4 1 (fun w => sliceTangentVec4 (Φ₀ b) A w μ) z =
          pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z := by
      intro A hA μ
      have hA0 : A ≠ 0 := by rcases hA with rfl | rfl <;> decide
      have hev_V : (fun w => sliceTangentVec4 (Φ₀ b) A w μ) =ᶠ[𝓝 z]
          fun w => pderiv4 A (fun u => Φ₀ b u μ) (projH4 w) := Filter.EventuallyEq.rfl
      have hΦ_proj : ∀ u : Vec4, Φ₀ b (projH4 u) = Φ₀ b u :=
        blSlicePhi0_projH4 b M₁ a₁ v₁ vK₁ r₁
      have hev_noproj : (fun w => pderiv4 A (fun u => Φ₀ b u μ) (projH4 w)) =ᶠ[𝓝 z]
          fun w => pderiv4 A (fun u => Φ₀ b u μ) w := by
        filter_upwards [hopen_₀.mem_nhds hz₀] with w hw
        have hd_pw : DifferentiableAt ℝ (fun u => Φ₀ b u μ) (projH4 w) :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
            (hopen_₀.mem_nhds (projH4_mem_cylH4.mpr hw))).differentiableAt (by decide)
        have hcomp := pderiv4_comp_projH4_ne_zero (f := fun u => Φ₀ b u μ) hd_pw hA0
        have hfn_eq : (fun u => Φ₀ b (projH4 u) μ) = fun u => Φ₀ b u μ := by
          ext u; rw [hΦ_proj u]
        rw [hfn_eq] at hcomp
        exact hcomp.symm
      have hcomm : pderiv4 1 (fun w => pderiv4 A (fun u => Φ₀ b u μ) w) z =
          pderiv4 A (pderiv4 1 (fun u => Φ₀ b u μ)) z :=
        pderiv4_comm 1 A (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
          (hopen_₀.mem_nhds hz₀) |>.of_le (by norm_num))
      dsimp only [sliceTangentVec4]
      rw [pderiv4_eq_of_eventuallyEq hev_noproj 1, hcomm]
      -- Along `t ↦ z + t • basisVec4 A`, `(z + t • basisVec4 A) 1 = v₁`, so `pderiv4 1 (Φ₀ b · μ)`
      -- agrees with `blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ`!
      have hA1 : A ≠ 1 := by rcases hA with rfl | rfl <;> decide
      have hd_lhs : DifferentiableAt ℝ (pderiv4 1 (fun u => Φ₀ b u μ)) z :=
        (contDiffOn_pderiv4_of_open 1 1 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num)) |>.contDiffAt
          (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      have hd_rhs : DifferentiableAt ℝ (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z :=
        (((coordCLM4 μ).contDiff.comp (contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁)).comp
          (((coordCLM4 2).contDiff).prodMk (coordCLM4 3).contDiff)).differentiable one_ne_zero z
      refine pderiv4_eq_of_hasDerivAt hd_lhs ?_
      have hev_t : (fun t : ℝ => pderiv4 1 (fun u => Φ₀ b u μ) (z + t • basisVec4 A)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 A) 2)
            ((z + t • basisVec4 A) 3) μ := by
        have hcont_line : ContinuousAt (fun t : ℝ => z + t • basisVec4 A) 0 :=
          (hasDerivAt_shift_basisVec4 z A 0).continuousAt
        have hz_nhds : cylH4 (v₁ - δ₀) (v₁ + δ₀) ∈ 𝓝 (z + (0 : ℝ) • basisVec4 A) := by
          simpa using hopen_₀.mem_nhds hz₀
        filter_upwards [hcont_line hz_nhds] with t ht
        have ht0 : (z + t • basisVec4 A) 0 = 0 := by simp [z, basisVec4_apply, hA0.symm]
        have ht1 : (z + t • basisVec4 A) 1 = v₁ := by simp [z, basisVec4_apply, hA1.symm]
        have hV1_t := (hv1_₀ b (z + t • basisVec4 A) ht ht1).2
        have hpt : projH4 (z + t • basisVec4 A) = z + t • basisVec4 A := projH4_eq_self ht0
        have hμ := congr_arg (fun v : Vec4 => v μ) hV1_t
        simpa [sliceTangentVec4, hpt] using hμ
      exact (pderiv4_hasDerivAt hd_rhs A).congr_of_eventuallyEq hev_t
    -- Explicit partial derivatives of `blOutgoingNullVec4`:
    have hr2_X : HasDerivAt (fun t : ℝ => (X + t) ^ 2 + Y ^ 2) (2 * X) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add X).pow 2).add_const (Y ^ 2)
    have hr2_Y : HasDerivAt (fun t : ℝ => X ^ 2 + (Y + t) ^ 2) (2 * Y) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add Y).pow 2).const_add (X ^ 2)
    have hd_L_diff : ∀ μ : Fin 4,
        DifferentiableAt ℝ (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z :=
      fun μ =>
        (((coordCLM4 μ).contDiff.comp (contDiff_blOutgoingNullVec4 (n := 1) b hM₁ hr_pos a₁)).comp
          (((coordCLM4 2).contDiff).prodMk (coordCLM4 3).contDiff)).differentiable one_ne_zero z
    have hs0_X : (X + (0 : ℝ)) ^ 2 + Y ^ 2 = s₀ := by simp [s₀]
    have hs0_Y : X ^ 2 + (Y + (0 : ℝ)) ^ 2 = s₀ := by simp [s₀]
    have hrd_X : HasDerivAt (fun t : ℝ => rdotOfR2 ((X + t) ^ 2 + Y ^ 2)) (2 * X * rd_p) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_X]; exact hrd_diff.hasDerivAt) hr2_X
      simpa [Function.comp_def, rd_p, mul_comm] using hc
    have hphd_X : HasDerivAt (fun t : ℝ => phidotOfR2 ((X + t) ^ 2 + Y ^ 2)) (phd_p * (2 * X)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_X]; exact hphd_diff.hasDerivAt) hr2_X
      simpa [Function.comp_def, phd_p] using hc
    have hrd_Y : HasDerivAt (fun t : ℝ => rdotOfR2 (X ^ 2 + (Y + t) ^ 2)) (2 * Y * rd_p) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_Y]; exact hrd_diff.hasDerivAt) hr2_Y
      simpa [Function.comp_def, rd_p, mul_comm] using hc
    have hphd_Y : HasDerivAt (fun t : ℝ => phidotOfR2 (X ^ 2 + (Y + t) ^ 2)) (phd_p * (2 * Y)) 0 := by
      have hc := HasDerivAt.comp (0 : ℝ) (by rw [hs0_Y]; exact hphd_diff.hasDerivAt) hr2_Y
      simpa [Function.comp_def, phd_p] using hc
    have hpd2_L :
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 0) z = 0 ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 1) z = 2 * X * rd_p ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 2) z = -2 * X * Y * phd_p ∧
        pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 3) z =
          phd + 2 * X ^ 2 * phd_p := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 0) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 0) = fun _ => 1 := by ext t; simp [blOutgoingNullVec4]
        rw [hfn]; exact hasDerivAt_const 0 1
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 1) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 1) =
            fun t => rdotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hrd_r2, z, basisVec4_apply]
        rw [hfn]; exact hrd_X
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 2) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 2) =
            fun t => -Y * phidotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have hc := hphd_X.const_mul (-Y)
        convert hc using 1; ring
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 3) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 2) 2)
            ((z + t • basisVec4 2) 3) 3) =
            fun t => (X + t) * phidotOfR2 ((X + t) ^ 2 + Y ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => X + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add X
        have hc : HasDerivAt (fun t : ℝ => (X + t) * phidotOfR2 ((X + t) ^ 2 + Y ^ 2))
            (1 * phidotOfR2 ((X + (0 : ℝ)) ^ 2 + Y ^ 2) + (X + (0 : ℝ)) * (phd_p * (2 * X))) 0 :=
          h1.mul hphd_X
        rw [hs0_X] at hc
        convert hc using 1; dsimp [phd]; ring
    have hpd3_L :
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 0) z = 0 ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 1) z = 2 * Y * rd_p ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 2) z =
          -phd - 2 * Y ^ 2 * phd_p ∧
        pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) 3) z =
          2 * X * Y * phd_p := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 0) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 0) = fun _ => 1 := by ext t; simp [blOutgoingNullVec4]
        rw [hfn]; exact hasDerivAt_const 0 1
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 1) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 1) =
            fun t => rdotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hrd_r2, z, basisVec4_apply]
        rw [hfn]; exact hrd_Y
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 2) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 2) =
            fun t => -(Y + t) * phidotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have h1 : HasDerivAt (fun t : ℝ => -(Y + t)) (-1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add Y).neg
        have hc : HasDerivAt (fun t : ℝ => -(Y + t) * phidotOfR2 (X ^ 2 + (Y + t) ^ 2))
            ((-1) * phidotOfR2 (X ^ 2 + (Y + (0 : ℝ)) ^ 2) + -(Y + (0 : ℝ)) * (phd_p * (2 * Y))) 0 :=
          h1.mul hphd_Y
        rw [hs0_Y] at hc
        convert hc using 1; dsimp [phd]; ring
      · refine pderiv4_eq_of_hasDerivAt (hd_L_diff 3) ?_
        have hfn : (fun t : ℝ => blOutgoingNullVec4 b M₁ a₁ r₁ ((z + t • basisVec4 3) 2)
            ((z + t • basisVec4 3) 3) 3) =
            fun t => X * phidotOfR2 (X ^ 2 + (Y + t) ^ 2) := by
          ext t; simp [blOutgoingNullVec4, ← hphd_r2, z, basisVec4_apply]; ring
        rw [hfn]
        have hc := hphd_Y.const_mul X
        convert hc using 1; ring
    -- Now differentiate `collarDelta0 (g_K b) (Φ₀ b)` along `t ↦ z + t • basisVec4 1` at `t = 0`!
    -- Split `collarDelta0` at `w = z + t • basisVec4 1` via `M_AB(t) = ∑_{μ,ν} g_K(Φ₀(w))_{μ ν} V_A(w)_μ V_B(w)_ν`:
    let y₀ := mkVec4 vK₁ r₁ X Y
    have hy₀_pos : y₀ ∈ kerrPositiveRadiusDomain4 := hr_pos
    have hgK_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => g_K b y μ ν) y₀ := fun μ ν =>
      (((hS₀ b).gK_cd 1 μ ν).contDiffAt
        (isOpen_kerrPositiveRadiusDomain4.mem_nhds hy₀_pos)).differentiableAt one_ne_zero
    have hΦ_t : HasDerivAt (fun t : ℝ => Φ₀ b (z + t • basisVec4 1))
        (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) 0 := by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      have hcoord : ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => Φ₀ b (z + t • basisVec4 1) μ)
            (blOutgoingNullVec4 b M₁ a₁ r₁ X Y μ) 0 := fun μ => by
        have hdμ : DifferentiableAt ℝ (fun w => Φ₀ b w μ) z :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).contDiffAt
            (hopen_₀.mem_nhds hz₀)).differentiableAt (by decide)
        have h1 := pderiv4_hasDerivAt hdμ 1
        have hp_z : projH4 z = z := projH4_eq_self hz0
        have hv1μ := congr_arg (fun v : Vec4 => v μ) hV1_z
        dsimp [sliceTangentVec4] at hv1μ
        rw [hp_z] at hv1μ
        rwa [hv1μ] at h1
      change HasDerivAt (fun t : ℝ => eLp fun μ => Φ₀ b (z + t • basisVec4 1) μ)
        (eLp fun μ => blOutgoingNullVec4 b M₁ a₁ r₁ X Y μ) 0
      exact eLp.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.mpr hcoord)
    have hV2_t : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1) μ)
          (pderiv4 2 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun μ => by
      have hV2_cd : ContDiffOn ℝ 1 (fun w => sliceTangentVec4 (Φ₀ b) 2 w μ)
          (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
        change ContDiffOn ℝ 1 (fun w => pderiv4 2 (fun u => Φ₀ b u μ) (projH4 w)) _
        exact (contDiffOn_pderiv4_of_open 1 2 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num))).comp
          contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
      have hd := (hV2_cd.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      rw [← hp1_V 2 (Or.inl rfl) μ]
      exact pderiv4_hasDerivAt hd 1
    have hV3_t : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1) μ)
          (pderiv4 3 (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun μ => by
      have hV3_cd : ContDiffOn ℝ 1 (fun w => sliceTangentVec4 (Φ₀ b) 3 w μ)
          (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
        change ContDiffOn ℝ 1 (fun w => pderiv4 3 (fun u => Φ₀ b u μ) (projH4 w)) _
        exact (contDiffOn_pderiv4_of_open 1 3 hopen_₀
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd3).of_le (by norm_num))).comp
          contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
      have hd := (hV3_cd.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
      rw [← hp1_V 3 (Or.inr rfl) μ]
      exact pderiv4_hasDerivAt hd 1
    -- Call factored-out metric derivative helper:
    let p_den : ℝ := 1 + (X ^ 2 + Y ^ 2)
    have hp_den_ne : p_den ≠ 0 := one_add_sq_add_sq_ne_zero X Y
    let y_val : ℝ := stereoY b X Y
    let D_kerr := kerrIngoingPolarData4 M₁ a₁
    let H_val : ℝ := D_kerr.H33 r₁ y_val
    let Q_val : ℝ := if b then D_kerr.Qpos r₁ y_val else D_kerr.Qneg r₁ y_val
    let r_deriv : Fin 4 → Fin 4 → ℝ := fun A B =>
      fderiv ℝ (fun y => g_K b y A B) y₀ (basisVec4 1)
    obtain ⟨⟨hg12, hg21, hg13, hg31, hg22, hg23, hg32, hg33⟩,
        hfderiv_azim, hfderiv_v0, hdet_r_deriv⟩ :=
      kerrIngoingPolarMetric4_fderiv_azim_and_rad b hM₁ hr_pos a₁ vK₁ X Y hgK_diff
    -- Decompose `L₀ = blOutgoingNullVec4 b M₁ a₁ r₁ X Y` as
    -- `(1 - phd) • basisVec4 0 + rd • basisVec4 1 + phd • mkVec4 1 0 (-Y) X`:
    have hL0_decomp :
        blOutgoingNullVec4 b M₁ a₁ r₁ X Y =
          (1 - phd) • basisVec4 0 + rd • basisVec4 1 + phd • mkVec4 1 0 (-Y) X := by
      have hrd_eq : blOutgoingRdot b M₁ a₁ r₁ X Y = rd := (hrd_r2 X Y).symm
      have hphd_eq : blOutgoingPhidot b M₁ a₁ r₁ X Y = phd := (hphd_r2 X Y).symm
      ext i; fin_cases i <;>
        simp [blOutgoingNullVec4, hrd_eq, hphd_eq, basisVec4_apply]
    -- Compute `HasDerivAt` of `collarG22`, `collarG23`, `collarG33` along `t ↦ z + t • basisVec4 1` at `0`:
    have hz_sh0 : z + (0 : ℝ) • basisVec4 1 = z := by simp
    have hΦ_at0 : Φ₀ b (z + (0 : ℝ) • basisVec4 1) = y₀ := by rw [hz_sh0, hΦ_z]
    have hG_deriv : ∀ (A B : Fin 4),
        (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
        HasDerivAt
          (fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1)))
          (fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) +
            (∑ μ : Fin 4, g_K b y₀ μ B *
              pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) +
            (∑ ν : Fin 4, g_K b y₀ A ν *
              pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) 0 := by
      intro A B hA hB
      have hV_at : ∀ C : Fin 4, C = 2 ∨ C = 3 →
          sliceTangentVec4 (Φ₀ b) C z = basisVec4 C := fun C hC => by
        rcases hC with rfl | rfl
        · exact hV2_z
        · exact hV3_z
      have hV_hd : ∀ (C : Fin 4), C = 2 ∨ C = 3 → ∀ μ : Fin 4,
          HasDerivAt (fun t : ℝ => sliceTangentVec4 (Φ₀ b) C (z + t • basisVec4 1) μ)
            (pderiv4 C (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) 0 := fun C hC => by
        rcases hC with rfl | rfl
        · exact hV2_t
        · exact hV3_t
      have hfn_eq :
          (fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1))) =
          fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
            (g_K b (Φ₀ b (z + t • basisVec4 1)) μ ν *
              sliceTangentVec4 (Φ₀ b) A (z + t • basisVec4 1) μ) *
              sliceTangentVec4 (Φ₀ b) B (z + t • basisVec4 1) ν := by
        ext t
        have hpt : projH4 (z + t • basisVec4 1) = z + t • basisVec4 1 :=
          projH4_eq_self (by simp [z, basisVec4_apply])
        simp [slicePair4, bilinForm4, hpt, Finset.mul_sum, mul_assoc]
      rw [hfn_eq]
      have hsum_hd := HasDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) => by
          have hg_at : HasFDerivAt (fun y => g_K b y μ ν) (fderiv ℝ (fun y => g_K b y μ ν) y₀)
              (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) := by
            rw [hΦ_at0]; exact (hgK_diff μ ν).hasFDerivAt
          have hg_t : HasDerivAt (fun t : ℝ => g_K b (Φ₀ b (z + t • basisVec4 1)) μ ν)
              (fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y)) 0 := by
            have hc := hg_at.comp_hasDerivAt (0 : ℝ) hΦ_t
            rwa [Function.comp_def] at hc
          exact (hg_t.fun_mul (hV_hd A hA μ)).fun_mul (hV_hd B hB ν)
      have hg_at0 : ∀ μ ν : Fin 4, g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν = g_K b y₀ μ ν :=
        fun μ ν => by rw [hΦ_at0]
      have hVA_at0 : ∀ μ : Fin 4,
          sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ = basisVec4 A μ :=
        fun μ => by rw [hz_sh0, hV_at A hA]
      have hVB_at0 : ∀ ν : Fin 4,
          sliceTangentVec4 (Φ₀ b) B (z + (0 : ℝ) • basisVec4 1) ν = basisVec4 B ν :=
        fun ν => by rw [hz_sh0, hV_at B hB]
      have hderiv_eq :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (((fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) *
                sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ +
              g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν *
                pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) *
                sliceTangentVec4 (Φ₀ b) B (z + (0 : ℝ) • basisVec4 1) ν) +
              (g_K b (Φ₀ b (z + (0 : ℝ) • basisVec4 1)) μ ν *
                sliceTangentVec4 (Φ₀ b) A (z + (0 : ℝ) • basisVec4 1) μ) *
                pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) =
          (fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) +
            (∑ μ : Fin 4, g_K b y₀ μ B *
              pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z) +
            (∑ ν : Fin 4, g_K b y₀ A ν *
              pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)) := by
        refine (Eq.trans (sum_bilin_deriv_basisVec4
          (fun μ ν => fderiv ℝ (fun y => g_K b y μ ν) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y))
          (g_K b y₀)
          (fun μ => pderiv4 A (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) μ) z)
          (fun ν => pderiv4 B (fun w => blOutgoingNullVec4 b M₁ a₁ r₁ (w 2) (w 3) ν) z)
          A B) ?_).symm
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hg_at0 μ ν, hVA_at0 μ, hVB_at0 ν]
      rwa [hderiv_eq] at hsum_hd
    -- Combine into `HasDerivAt` of `collarDelta0 (g_K b) (Φ₀ b)` along `t ↦ z + t • basisVec4 1`:
    have hd22 := hG_deriv 2 2 (Or.inl rfl) (Or.inl rfl)
    have hd23 := hG_deriv 2 3 (Or.inl rfl) (Or.inr rfl)
    have hd33 := hG_deriv 3 3 (Or.inr rfl) (Or.inr rfl)
    have hval_G : ∀ A B : Fin 4, (A = 2 ∨ A = 3) → (B = 2 ∨ B = 3) →
        slicePair4 (g_K b) (Φ₀ b) z (sliceTangentVec4 (Φ₀ b) A z) (sliceTangentVec4 (Φ₀ b) B z) =
          g_K b y₀ A B := by
      intro A B hA hB
      have hpz : projH4 z = z := projH4_eq_self hz0
      have hΦ_y0 : Φ₀ b z = y₀ := hΦ_z
      have hVA : sliceTangentVec4 (Φ₀ b) A z = basisVec4 A := by
        rcases hA with rfl | rfl; exact hV2_z; exact hV3_z
      have hVB : sliceTangentVec4 (Φ₀ b) B z = basisVec4 B := by
        rcases hB with rfl | rfl; exact hV2_z; exact hV3_z
      unfold slicePair4
      rw [hpz, hΦ_y0, hVA, hVB]
      exact bilinForm4_basisVec4 (g_K b y₀) A B
    have hd_Delta_t :
        HasDerivAt (fun t : ℝ => collarDelta0 (g_K b) (Φ₀ b) (z + t • basisVec4 1))
          (rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2))) 0 := by
      have hfn_D : (fun t : ℝ => collarDelta0 (g_K b) (Φ₀ b) (z + t • basisVec4 1)) =
          fun t : ℝ =>
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1)) *
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) -
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) *
            slicePair4 (g_K b) (Φ₀ b) (z + t • basisVec4 1)
              (sliceTangentVec4 (Φ₀ b) 2 (z + t • basisVec4 1))
              (sliceTangentVec4 (Φ₀ b) 3 (z + t • basisVec4 1)) := by
        ext t
        have hpt : projH4 (z + t • basisVec4 1) = z + t • basisVec4 1 :=
          projH4_eq_self (by simp [z, basisVec4_apply])
        simp only [collarDelta0, collarG22, collarG23, collarG33, hpt, sq]
      rw [hfn_D]
      have hd_comb := ((hd22.fun_mul hd33).sub (hd23.fun_mul hd23))
      have hfd_exp : ∀ A B : Fin 4,
          fderiv ℝ (fun y => g_K b y A B) y₀ (blOutgoingNullVec4 b M₁ a₁ r₁ X Y) =
            rd * r_deriv A B + phd * fderiv ℝ (fun y => g_K b y A B) y₀ (mkVec4 1 0 (-Y) X) := by
        intro A B
        rw [hL0_decomp, map_add, map_add, map_smul, map_smul, map_smul, hfderiv_v0 A B]
        dsimp only [r_deriv]
        simp only [smul_eq_mul, mul_zero, zero_add]
      have hG22_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 2 2 := by
        rw [hz_sh0]; exact hval_G 2 2 (Or.inl rfl) (Or.inl rfl)
      have hG23_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 2 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 2 3 := by
        rw [hz_sh0]; exact hval_G 2 3 (Or.inl rfl) (Or.inr rfl)
      have hG33_0 : slicePair4 (g_K b) (Φ₀ b) (z + (0 : ℝ) • basisVec4 1)
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1))
          (sliceTangentVec4 (Φ₀ b) 3 (z + (0 : ℝ) • basisVec4 1)) = g_K b y₀ 3 3 := by
        rw [hz_sh0]; exact hval_G 3 3 (Or.inr rfl) (Or.inr rfl)
      rw [hG22_0, hG23_0, hG33_0] at hd_comb
      convert hd_comb using 1
      have hrd_det :
          rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) =
          rd * (g_K b y₀ 3 3 * r_deriv 2 2 + g_K b y₀ 2 2 * r_deriv 3 3 -
            2 * g_K b y₀ 2 3 * r_deriv 2 3) := by
        rw [mul_assoc, ← hdet_r_deriv]
      dsimp only [g_K, y₀, p_den, y_val, D_kerr, H_val, Q_val, r_deriv] at hrd_det hfd_exp ⊢
      rw [hrd_det, hfd_exp 2 2, hfd_exp 2 3, hfd_exp 3 3,
          hfderiv_azim.1, hfderiv_azim.2.1, hfderiv_azim.2.2]
      simp only [Fin.sum_univ_four, hpd2_L.1, hpd2_L.2.1, hpd2_L.2.2.1, hpd2_L.2.2.2,
        hpd3_L.1, hpd3_L.2.1, hpd3_L.2.2.1, hpd3_L.2.2.2, mul_zero, zero_add]
      rw [hg12, hg21, hg13, hg31, hg22, hg23, hg32, hg33]
      exact blCollarDelta0_deriv_algebra X Y a₁ p_den Q_val H_val
        (r_deriv 2 2) (r_deriv 2 3) (r_deriv 3 3) rd rd_p phd phd_p hp_den_ne
    have hD_cd1 : ContDiffOn ℝ 1 (collarDelta0 (g_K b) (Φ₀ b)) (cylH4 (v₁ - δ₀) (v₁ + δ₀)) := by
      have hJ_cd := (contDiffOn_doubleNullCubicCollar4 (r := 3) (hS₀ b)
        (w1_init := fun _ => 0) (w2_init := fun _ => 0) contDiffOn_const contDiffOn_const).2.1.of_le
        (by omega : 1 ≤ 3 + 4)
      exact (hJ_cd.hg22.mul hJ_cd.hg33).sub (hJ_cd.hg23.pow 2)
    have hD_diff : DifferentiableAt ℝ (collarDelta0 (g_K b) (Φ₀ b)) z :=
      (hD_cd1.contDiffAt (hopen_₀.mem_nhds hz₀)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_hasDerivAt hD_diff hd_Delta_t]
    have hy2_le : y_val ^ 2 ≤ 1 := stereoY_sq_le_one b X Y
    have hy2_nn : 0 ≤ y_val ^ 2 := sq_nonneg y_val
    have hA_le_max : AOfR2 s₀ ≤ A_max := by
      change kerrBL_A M₁ a₁ r₁ y_val ≤ A_max
      unfold kerrBL_A A_max
      have h_sub_nn : 0 ≤ a₁ ^ 2 * kerrDelta M₁ a₁ r₁ * (1 - y_val ^ 2) :=
        mul_nonneg (mul_nonneg (sq_nonneg a₁) (le_of_lt hΔ₁_pos)) (by linarith only [hy2_le])
      have h_add_nn : 0 ≤ a₁ ^ 2 * Δ₁ := mul_nonneg (sq_nonneg a₁) (le_of_lt hΔ₁_pos)
      linarith only [h_sub_nn, h_add_nn]
    have hrd_ge : rdot_min ≤ rd := by
      dsimp only [rdot_min, rd, rdotOfR2]
      have hden_pos : 0 < r₁ ^ 2 + a₁ ^ 2 + Real.sqrt (AOfR2 s₀) :=
        add_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr_pos) (sq_nonneg a₁))
          (Real.sqrt_pos.mpr hA_s₀_pos)
      have hsqrt_le : Real.sqrt (AOfR2 s₀) ≤ Real.sqrt A_max := Real.sqrt_le_sqrt hA_le_max
      refine div_le_div_of_nonneg_left (le_of_lt hΔ₁_pos) hden_pos ?_
      linarith only [hsqrt_le]
    have hp_le_5 : p_den ≤ 5 := by change 1 + (X ^ 2 + Y ^ 2) ≤ 5; linarith only [hXY]
    have hp_pos : 0 < p_den := by
      have hx2 : 0 ≤ X ^ 2 := sq_nonneg X
      have hy2 : 0 ≤ Y ^ 2 := sq_nonneg Y
      change 0 < 1 + (X ^ 2 + Y ^ 2); linarith only [hx2, hy2]
    have hp2_le_25 : p_den ^ 2 ≤ 25 := by
      calc p_den ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (le_of_lt hp_pos) hp_le_5 2
        _ = 25 := by norm_num
    have h4p2_ge : (4 / 25 : ℝ) ≤ 4 / p_den ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp_pos) hp2_le_25
    have h4p2_sq_ge : (4 / 25 : ℝ) ^ 2 ≤ (4 / p_den ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h4p2_ge 2
    have hpoly_ge : 4 * r₁ ^ 3 ≤
        4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) + 2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2) := by
      have h1 : 0 ≤ 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hr_pos)) (sq_nonneg a₁))
          (by linarith only [hy2_nn])
      have h2 : 0 ≤ 2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₁) (sq_nonneg a₁))
          (by linarith only [hy2_le])
      linarith only [h1, h2]
    dsimp only [D_min, blCollarDmin, rdot_min, A_max, Δ₁]
    calc (kerrDelta M₁ a₁ r₁ /
          (r₁ ^ 2 + a₁ ^ 2 + Real.sqrt ((r₁ ^ 2 + a₁ ^ 2) ^ 2 + a₁ ^ 2 * kerrDelta M₁ a₁ r₁ + 1))) *
          (4 / 25 : ℝ) ^ 2 * (4 * r₁ ^ 3)
        ≤ rd * (4 / p_den ^ 2) ^ 2 * (4 * r₁ ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrd_ge h4p2_sq_ge (by norm_num) (le_trans (le_of_lt hrdot_min_pos) hrd_ge))
            (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hr_pos) 3))
      _ ≤ rd * (4 / p_den ^ 2) ^ 2 *
            (4 * r₁ ^ 3 + 2 * r₁ * a₁ ^ 2 * (1 + y_val ^ 2) +
              2 * M₁ * a₁ ^ 2 * (1 - y_val ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoly_ge
            (mul_nonneg (le_trans (le_of_lt hrdot_min_pos) hrd_ge) (sq_nonneg _)))

/-- **Strict Outgoing Area-Expansion Positivity Along the Exterior Boyer–Lindquist Collar
(`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`, Down to Flat Minkowski `M₁ = a₁ = 0`)**:
Produces a uniform collar half-width `0 < δ_exp` on which `blSlicePhi0` satisfies all hypotheses of
`boyerLindquistCollarEnd_spec` AND the conformal area radius
`φ_BL b := metricConformalPhi (collarG22 ...) (collarG23 ...) (collarG33 ...)` satisfies a uniform
positive expansion lower bound `c_exp ≤ pderiv4 1 (φ_BL b) w` across `cylH4 (v₁ - δ_exp) (v₁ + δ_exp)`
for both stereographic charts `b : Bool`. -/
theorem exists_boyerLindquistExpandingCollarData4 {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁)
    (v₁ vK₁ : ℝ) :
    ∃ (δ₁ c_exp : ℝ), 0 < δ₁ ∧ 0 < c_exp ∧
      (∀ isNorth : Bool,
        OutgoingNullSliceData4 (v₁ - δ₁) (v₁ + δ₁) v₁ 0
          kerrPositiveRadiusDomain4
          (kerrIngoingPolarMetric4 isNorth M₁ a₁)
          (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        halfTurnPolar4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (halfTurnPolar4 w)) ∧
      (∀ w ∈ annulusCylH4 (v₁ - δ₁) (v₁ + δ₁) (1 / 4 : ℝ),
        (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 2) ^ 2 +
          (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w 3) ^ 2 ≠ 0 ∧
        stereoTransition4 (blSlicePhi0 true M₁ a₁ v₁ vK₁ r₁ w) =
          blSlicePhi0 false M₁ a₁ v₁ vK₁ r₁ (stereoTransition4 w)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁), w 1 = v₁ →
        blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w = mkVec4 vK₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) 1 w =
          blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3)) ∧
      (∀ (isNorth : Bool), ∀ w ∈ cylH4 (v₁ - δ₁) (v₁ + δ₁),
        let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
        let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
        c_exp ≤ pderiv4 1 (metricConformalPhi (collarG22 g_K Φ₀) (collarG23 g_K Φ₀)
          (collarG33 g_K Φ₀)) w) := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  obtain ⟨δ₀, hδ₀_pos, hS₀, hht₀, hst₀, hv1_₀⟩ :=
    exists_boyerLindquistOutgoingSliceData4 hM₁ ha₁ hr₁ v₁ vK₁
  obtain ⟨δ_ode, hδ_ode_pos, hspec_ode⟩ := exists_blGeodDelta hM₁ ha₁ hr₁ vK₁
  let δ_base : ℝ := min δ₀ (δ_ode / 4)
  have hδ_base_pos : 0 < δ_base := lt_min hδ₀_pos (by linarith)
  let g_K := fun b => kerrIngoingPolarMetric4 b M₁ a₁
  let Φ₀ := fun b => blSlicePhi0 b M₁ a₁ v₁ vK₁ r₁
  let φ_BL := fun b =>
    metricConformalPhi (collarG22 (g_K b) (Φ₀ b)) (collarG23 (g_K b) (Φ₀ b))
      (collarG33 (g_K b) (Φ₀ b))
  have hsub_base : cylH4 (v₁ - δ_base) (v₁ + δ_base) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith [min_le_left δ₀ (δ_ode / 4)]) hw.1.1,
      lt_of_lt_of_le hw.1.2 (by linarith [min_le_left δ₀ (δ_ode / 4)])⟩, hw.2⟩
  let D_min : ℝ := blCollarDmin M₁ a₁ r₁
  have hD_min_pos : 0 < D_min := blCollarDmin_pos hM₁ ha₁ hr₁
  have hpDelta_at_v1_open : ∀ (b : Bool) (X Y : ℝ), X ^ 2 + Y ^ 2 < 4 →
      D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (mkVec4 0 v₁ X Y) :=
    fun b X Y hXY => blCollarDelta0_pderiv1_ge hM₁ ha₁ hr₁ v₁ vK₁ hδ₀_pos hS₀ hv1_₀ b X Y hXY
  -- Step 2: Relate `pderiv4 1 (φ_BL b)` to `pderiv4 1 (collarDelta0)` on `cylH4 (v₁ - δ₀) (v₁ + δ₀)`,
  -- and use compactness of `{XY | XY.1² + XY.2² ≤ 4}` via `exists_blGeodDelta` to extract uniform `δ₁ > 0` and `c_exp > 0`!
  -- Notice `Φ₀ b` is `ContDiffAt ℝ ⊤` at EVERY `z₀ = mkVec4 0 v₁ X Y` with `X² + Y² ≤ 4`!
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- Upper bound on `φ_BL` at `v = v₁` (`X² + Y² ≤ 4`):
  -- At `z₀ = mkVec4 0 v₁ X Y`, `collarDelta0 = (4 / p²)² * kerrBL_A ≤ (4 / p²)² * A_max = roundWeight4² * A_max`,
  -- so `φ_BL(z₀) ≤ A_max^(1/4)`! Set `c_exp := D_min / (16 * (4 ^ 2) * (Real.sqrt A_max + 1) ^ 2)`?
  -- Even simpler: `pderiv4 1 (φ_BL b)` is continuous at EVERY `z₀ = mkVec4 0 v₁ X Y` (`X² + Y² ≤ 4`) AND strictly positive at `z₀`!
  have hφ_pos_and_cont_v1 : ∀ (b : Bool) (XY : ℝ × ℝ), XY ∈ K_disk →
      ∃ (r_xy c_xy : ℝ), 0 < r_xy ∧ r_xy ≤ δ_base ∧ 0 < c_xy ∧
        ∀ u : Vec4, |u 1 - v₁| < r_xy → dist (u 2, u 3) XY < r_xy →
          c_xy ≤ pderiv4 1 (φ_BL b) u := by
    intro b XY hXY
    let z₀ := mkVec4 0 v₁ XY.1 XY.2
    have hz₀_0 : z₀ 0 = 0 := by simp [z₀]
    have hz₀_1 : z₀ 1 = v₁ := by simp [z₀]
    have hp₀_cd := (hspec_ode b (0, XY.1, XY.2) (by simp [hδ_ode_pos]) hXY).1
    have hΦ_z₀ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (Φ₀ b) z₀ :=
      (contDiffAt_blSlicePhi0_and_Vel b M₁ a₁ v₁ vK₁ r₁ (by simpa [z₀] using hp₀_cd)).1
    -- `Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 ∈ kerrPositiveRadiusDomain4`:
    have hΦ_val : Φ₀ b z₀ = mkVec4 vK₁ r₁ XY.1 XY.2 :=
      (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).1 z₀ hz₀_1
    have hΦ_mem : Φ₀ b z₀ ∈ kerrPositiveRadiusDomain4 := by rw [hΦ_val]; exact hr_pos
    -- Smoothness of `collarG22, collarG23, collarG33` at `z₀`:
    have hV_cd : ∀ j : Fin 4, ContDiffAt ℝ 2 (sliceTangentVec4 (Φ₀ b) j) z₀ := fun j => by
      let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
      change ContDiffAt ℝ 2 (fun w => eLp fun i => pderiv4 j (fun u => Φ₀ b u i) (projH4 w)) z₀
      refine eLp.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
      have h1 : ContDiffAt ℝ 2 (pderiv4 j (fun u => Φ₀ b u i)) (projH4 z₀) := by
        rw [projH4_eq_self hz₀_0]
        exact contDiffAt_pderiv4 (n := 2) j
          (((coordCLM4 i).contDiff.contDiffAt.comp z₀ hΦ_z₀).of_le
            (le_top : ((3 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)) (by norm_num)
      exact h1.comp z₀ contDiff_projH4.contDiffAt
    have hg_comp_cd : ∀ μ ν : Fin 4,
        ContDiffAt ℝ 2 (fun w => g_K b (Φ₀ b (projH4 w)) μ ν) z₀ := fun μ ν => by
      have hg_at : ContDiffAt ℝ 2 (fun y => g_K b y μ ν) (Φ₀ b (projH4 z₀)) := by
        rw [projH4_eq_self hz₀_0]
        exact ((hS₀ b).gK_cd 2 μ ν).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds hΦ_mem)
      have hΦp_at : ContDiffAt ℝ 2 (fun w => Φ₀ b (projH4 w)) z₀ := by
        have h1 : ContDiffAt ℝ 2 (Φ₀ b) (projH4 z₀) := by
          rw [projH4_eq_self hz₀_0]
          exact hΦ_z₀.of_le le_top
        exact h1.comp z₀ contDiff_projH4.contDiffAt
      exact hg_at.comp z₀ hΦp_at
    have hsp_cd : ∀ j l : Fin 4,
        ContDiffAt ℝ 2 (fun w => slicePair4 (g_K b) (Φ₀ b) (projH4 w)
          (sliceTangentVec4 (Φ₀ b) j (projH4 w)) (sliceTangentVec4 (Φ₀ b) l (projH4 w))) z₀ := by
      intro j l
      have hfn : (fun w => slicePair4 (g_K b) (Φ₀ b) (projH4 w)
            (sliceTangentVec4 (Φ₀ b) j (projH4 w)) (sliceTangentVec4 (Φ₀ b) l (projH4 w))) =
          fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
            (g_K b (Φ₀ b (projH4 w)) μ ν * sliceTangentVec4 (Φ₀ b) j w μ) *
              sliceTangentVec4 (Φ₀ b) l w ν := by
        ext w
        simp [slicePair4, bilinForm4, projH4_idem, sliceTangentVec4_projH4,
          Finset.mul_sum, mul_assoc]
      rw [hfn]
      exact ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
        ((hg_comp_cd μ ν).mul (((coordCLM4 μ).contDiff.contDiffAt).comp z₀ (hV_cd j))).mul
          (((coordCLM4 ν).contDiff.contDiffAt).comp z₀ (hV_cd l))
    have hD_cd2 : ContDiffAt ℝ 2 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
      ((hsp_cd 2 2).mul (hsp_cd 3 3)).sub ((hsp_cd 2 3).pow 2)
    -- Positivity of `collarDelta0 (g_K b) (Φ₀ b) z₀` via `z_c = mkVec4 0 v₁ (c X) (c Y)` (`c → 1⁻`):
    let z_seq : ℝ → Vec4 := fun c => mkVec4 0 v₁ (c * XY.1) (c * XY.2)
    have hseq_tend : Filter.Tendsto z_seq (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
      have hc : Continuous z_seq := by
        let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
        change Continuous (fun c : ℝ => eLp ![0, v₁, c * XY.1, c * XY.2])
        refine eLp.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp <;> fun_prop
      have h1 : z_seq 1 = z₀ := by ext i; fin_cases i <;> simp [z_seq, z₀]
      rw [← h1]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hD_ge_seq : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        (4 / 25 : ℝ) ^ 2 * r₁ ^ 4 ≤ collarDelta0 (g_K b) (Φ₀ b) (z_seq c) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
      have hc_lt4 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4 := by
        have hXY4 : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
        by_cases h0 : XY.1 ^ 2 + XY.2 ^ 2 = 0
        · have h1 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
          rw [h1, h0, mul_zero]; norm_num
        · have hpos : 0 < XY.1 ^ 2 + XY.2 ^ 2 :=
            lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          nlinarith [mul_lt_mul_of_pos_right hc2 hpos, hXY4]
      have hzc_mem : z_seq c ∈ cylH4 (v₁ - δ_base) (v₁ + δ_base) :=
        ⟨⟨by show v₁ - δ_base < v₁; linarith, by show v₁ < v₁ + δ_base; linarith⟩,
         by simpa [z_seq] using hc_lt4⟩
      have hzc_0 : z_seq c ∈ cylH4 (v₁ - δ₀) (v₁ + δ₀) := hsub_base hzc_mem
      have h2δ : 2 * δ_base ≤ δ_ode := by linarith [min_le_right δ₀ (δ_ode / 4)]
      obtain ⟨_, hV2_c, hV3_c⟩ :=
        (blSlicePhi0_at_v1 b hM₁ hr_pos a₁ v₁ vK₁).2 hδ_base_pos h2δ (hspec_ode b)
          (z_seq c) hzc_mem (by simp [z_seq])
      have hΦ_c : Φ₀ b (z_seq c) = mkVec4 vK₁ r₁ (c * XY.1) (c * XY.2) :=
        (hv1_₀ b (z_seq c) hzc_0 (by simp [z_seq])).1
      have hp_c : projH4 (z_seq c) = z_seq c := projH4_eq_self (by simp [z_seq])
      have hG_c :
          collarDelta0 (g_K b) (Φ₀ b) (z_seq c) =
            (4 / (1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2)) ^ 2) ^ 2 *
              kerrBL_A M₁ a₁ r₁ (stereoY b (c * XY.1) (c * XY.2)) := by
        unfold collarDelta0 collarG22 collarG23 collarG33 slicePair4 bilinForm4
        dsimp only [Φ₀, g_K] at hΦ_c ⊢
        simp only [hp_c, hΦ_c, hV2_c, hV3_c, Fin.sum_univ_four, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
        exact kerrIngoingPolarMetric4_angular_det b hM₁ hr_pos a₁ vK₁ (c * XY.1) (c * XY.2)
      rw [hG_c]
      have hA_ge := kerrBL_A_ge_pow4 b hM₁ (le_of_lt hr_pos) a₁ (c * XY.1) (c * XY.2)
      have hp_le5 : 1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2) ≤ 5 := by linarith
      have hp_pos : 0 < 1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2) := by positivity
      have h4_ge : (4 / 25 : ℝ) ≤ 4 / (1 + ((c * XY.1) ^ 2 + (c * XY.2) ^ 2)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp_pos) (by nlinarith)
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h4_ge 2) hA_ge (by positivity)
        (sq_nonneg _)
    have hD_z0_pos : 0 < collarDelta0 (g_K b) (Φ₀ b) z₀ := by
      have hle := ge_of_tendsto (hD_cd2.continuousAt.tendsto.comp hseq_tend) hD_ge_seq
      exact lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hr_pos 4)) hle
    have hpD_ge_seq : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) (z_seq c) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
      have hc_lt4 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 < 4 := by
        have hXY4 : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
        by_cases h0 : XY.1 ^ 2 + XY.2 ^ 2 = 0
        · have h1 : (c * XY.1) ^ 2 + (c * XY.2) ^ 2 = c ^ 2 * (XY.1 ^ 2 + XY.2 ^ 2) := by ring
          rw [h1, h0, mul_zero]; norm_num
        · have hpos : 0 < XY.1 ^ 2 + XY.2 ^ 2 :=
            lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0)
          have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2]
          nlinarith [mul_lt_mul_of_pos_right hc2 hpos, hXY4]
      exact hpDelta_at_v1_open b (c * XY.1) (c * XY.2) hc_lt4
    have hpD_cont : ContinuousAt (pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b))) z₀ :=
      (contDiffAt_pderiv4 (n := 1) 1 hD_cd2 (by norm_num)).continuousAt
    have hpD_z0 : D_min ≤ pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
      ge_of_tendsto (hpD_cont.tendsto.comp hseq_tend) hpD_ge_seq
    -- Therefore `φ_BL b` is `ContDiffAt ℝ 2` at `z₀` and `pderiv4 1 (φ_BL b) z₀ > 0`!
    have hφ_cd2 : ContDiffAt ℝ 2 (φ_BL b) z₀ := by
      dsimp [φ_BL, metricConformalPhi]
      have hsq1 : ContDiffAt ℝ 2 (fun w => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) w)) z₀ :=
        hD_cd2.sqrt (ne_of_gt hD_z0_pos)
      have hquot : ContDiffAt ℝ 2
          (fun w => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) w) / roundWeight4 w) z₀ :=
        hsq1.div (contDiff_roundWeight4 (n := 2)).contDiffAt (roundWeight4_ne_zero z₀)
      exact hquot.sqrt (ne_of_gt (div_pos (Real.sqrt_pos.mpr hD_z0_pos) (roundWeight4_pos z₀)))
    have hpφ_pos : 0 < pderiv4 1 (φ_BL b) z₀ := by
      have hdD : DifferentiableAt ℝ (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
        hD_cd2.differentiableAt (by norm_num)
      have hdφ : DifferentiableAt ℝ (φ_BL b) z₀ := hφ_cd2.differentiableAt (by norm_num)
      have hz₀_add : z₀ + (0 : ℝ) • basisVec4 1 = z₀ := by simp
      have hD_ne0 : collarDelta0 (g_K b) (Φ₀ b) (z₀ + (0 : ℝ) • basisVec4 1) ≠ 0 := by
        rw [hz₀_add]; exact ne_of_gt hD_z0_pos
      have hsq_t : HasDerivAt
          (fun t : ℝ => Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + t • basisVec4 1)) /
            roundWeight4 z₀)
          (pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ /
            (2 * Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) z₀)) / roundWeight4 z₀) 0 := by
        have h1 := ((pderiv4_hasDerivAt hdD 1).sqrt hD_ne0).div_const (roundWeight4 z₀)
        rwa [hz₀_add] at h1
      have hrw_t : ∀ t : ℝ, roundWeight4 (z₀ + t • basisVec4 1) = roundWeight4 z₀ := fun t => by
        simp [roundWeight4, basisVec4_apply]
      have hφ_t : HasDerivAt (fun t : ℝ => φ_BL b (z₀ + t • basisVec4 1))
          ((pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ /
            (2 * Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) z₀)) / roundWeight4 z₀) /
            (2 * φ_BL b z₀)) 0 := by
        have hfn : (fun t : ℝ => φ_BL b (z₀ + t • basisVec4 1)) =
            fun t : ℝ => Real.sqrt (Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + t • basisVec4 1)) /
              roundWeight4 z₀) := by
          ext t; simp [φ_BL, metricConformalPhi, collarDelta0, hrw_t t]
        rw [hfn]
        have hq_ne0 : Real.sqrt (collarDelta0 (g_K b) (Φ₀ b) (z₀ + (0 : ℝ) • basisVec4 1)) /
            roundWeight4 z₀ ≠ 0 := by
          rw [hz₀_add]
          exact ne_of_gt (div_pos (Real.sqrt_pos.mpr hD_z0_pos) (roundWeight4_pos z₀))
        have h1 := hsq_t.sqrt hq_ne0
        rw [hz₀_add] at h1
        exact h1
      rw [pderiv4_eq_of_hasDerivAt hdφ hφ_t]
      have hφ_z0_pos : 0 < φ_BL b z₀ := metricConformalPhi_pos hD_z0_pos
      have hpD_pos : 0 < pderiv4 1 (collarDelta0 (g_K b) (Φ₀ b)) z₀ :=
        lt_of_lt_of_le hD_min_pos hpD_z0
      exact div_pos
        (div_pos (div_pos hpD_pos (mul_pos two_pos (Real.sqrt_pos.mpr hD_z0_pos)))
          (roundWeight4_pos z₀))
        (mul_pos two_pos hφ_z0_pos)
    -- Continuity of `pderiv4 1 (φ_BL b)` at `z₀` gives a `Vec4` ball around `z₀`, lifted to `projH4`!
    have hpφ_cont : ContinuousAt (pderiv4 1 (φ_BL b)) z₀ :=
      (contDiffAt_pderiv4 (n := 1) 1 hφ_cd2 (by norm_num)).continuousAt
    let c_xy : ℝ := pderiv4 1 (φ_BL b) z₀ / 2
    have hc_pos : 0 < c_xy := half_pos hpφ_pos
    have hev_ball := hpφ_cont (isOpen_lt continuous_const continuous_id |>.mem_nhds
      (show c_xy < pderiv4 1 (φ_BL b) z₀ by dsimp [c_xy]; linarith))
    obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hev_ball
    let r_xy := min (r₀ / 3) δ_base
    have hr_xy_pos : 0 < r_xy := lt_min (by linarith) hδ_base_pos
    refine ⟨r_xy, c_xy, hr_xy_pos, min_le_right _ _, hc_pos, fun u hτ hxy => ?_⟩
    -- Note `φ_BL b (projH4 u) = φ_BL b u` everywhere!
    have hφ_proj : ∀ w : Vec4, φ_BL b (projH4 w) = φ_BL b w := fun w => by
      simp [φ_BL, metricConformalPhi, collarG22, collarG23, collarG33, projH4_idem]
    have hp1_proj : pderiv4 1 (φ_BL b) u = pderiv4 1 (φ_BL b) (projH4 u) := by
      have hcomp_eq : φ_BL b = (φ_BL b) ∘ projH4CLM := funext fun w => (hφ_proj w).symm
      by_cases hd : DifferentiableAt ℝ (φ_BL b) (projH4 u)
      · unfold pderiv4
        have hd_clm : DifferentiableAt ℝ (φ_BL b) (projH4CLM u) := hd
        conv_lhs => rw [hcomp_eq]
        rw [fderiv_comp u hd_clm projH4CLM.differentiableAt, ContinuousLinearMap.fderiv,
          ContinuousLinearMap.comp_apply, projH4CLM_basisVec4_ne_zero (by decide)]
        rfl
      · have hnd_u : ¬ DifferentiableAt ℝ (φ_BL b) u := fun hdu => hd <| by
          have htr : φ_BL b = fun w => φ_BL b (w + (u 0) • basisVec4 0) := by
            ext w
            rw [← hφ_proj w, ← hφ_proj (w + (u 0) • basisVec4 0)]
            have hp_eq : projH4 (w + (u 0) • basisVec4 0) = projH4 w := by
              ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
            rw [hp_eq]
          have hu_eq : projH4 u + (u 0) • basisVec4 0 = u := by
            ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
          have hd_add : DifferentiableAt ℝ (fun w : Vec4 => w + (u 0) • basisVec4 0) (projH4 u) :=
            differentiableAt_id.add (differentiableAt_const _)
          have hdu' : DifferentiableAt ℝ (φ_BL b) (projH4 u + (u 0) • basisVec4 0) := by
            rwa [hu_eq]
          have hcomp_d := DifferentiableAt.comp (projH4 u) hdu' hd_add
          rw [Function.comp_def, ← htr] at hcomp_d
          exact hcomp_d
        unfold pderiv4
        rw [fderiv_zero_of_not_differentiableAt hnd_u, fderiv_zero_of_not_differentiableAt hd]
    rw [hp1_proj]
    have hdist_pu : dist (projH4 u) z₀ < r₀ := by
      rw [dist_eq_norm, PiLp.norm_eq_of_L2]
      have hle_r : r_xy ≤ r₀ / 3 := min_le_left _ _
      have hxy_1 : |u 2 - XY.1| < r_xy := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hxy)
      have hxy_2 : |u 3 - XY.2| < r_xy := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hxy)
      have hsq : ∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2 < (3 * r_xy) ^ 2 := by
        have hp0 : (projH4 u) 0 = 0 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp1 : (projH4 u) 1 = u 1 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp2 : (projH4 u) 2 = u 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hp3 : (projH4 u) 3 = u 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
        have hsum_eq :
            ∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2 =
            (u 1 - v₁) ^ 2 + (u 2 - XY.1) ^ 2 + (u 3 - XY.2) ^ 2 := by
          simp [Fin.sum_univ_four, hp0, hp1, hp2, hp3, z₀, sq_abs]
        rw [hsum_eq]
        have h1_sq : (u 1 - v₁) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        have h2_sq : (u 2 - XY.1) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        have h3_sq : (u 3 - XY.2) ^ 2 < r_xy ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_xy_pos])
        nlinarith
      calc Real.sqrt (∑ i : Fin 4, ‖(projH4 u - z₀) i‖ ^ 2)
          < Real.sqrt ((3 * r_xy) ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq
        _ = 3 * r_xy := Real.sqrt_sq (by linarith)
        _ ≤ r₀ := by linarith
    exact le_of_lt (hball hdist_pu)
  -- Finite subcover over compact `K_disk` across both `b ∈ {true, false}`:
  choose r_pt c_pt hr_pt_pos hr_pt_le hc_pt_pos hpt_spec using fun XY : {q : ℝ × ℝ // q ∈ K_disk} =>
    show ∃ (r c : ℝ), 0 < r ∧ r ≤ δ_base ∧ 0 < c ∧
        ∀ (b : Bool) (u : Vec4), |u 1 - v₁| < r → dist (u 2, u 3) XY.1 < r →
          c ≤ pderiv4 1 (φ_BL b) u from by
      obtain ⟨rT, cT, hrT, hrT_le, hcT, hT⟩ := hφ_pos_and_cont_v1 true XY.1 XY.2
      obtain ⟨rF, cF, hrF, hrF_le, hcF, hF⟩ := hφ_pos_and_cont_v1 false XY.1 XY.2
      refine ⟨min rT rF, min cT cF, lt_min hrT hrF, le_trans (min_le_left _ _) hrT_le,
        lt_min hcT hcF, fun b u hτ hxy => ?_⟩
      cases b
      · exact le_trans (min_le_right _ _)
          (hF u (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hxy (min_le_right _ _)))
      · exact le_trans (min_le_left _ _)
          (hT u (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hxy (min_le_left _ _)))
  let ball_sub : (ℝ × ℝ) → Set (ℝ × ℝ) := fun XY =>
    if h : XY ∈ K_disk then Metric.ball XY (r_pt ⟨XY, h⟩) else Set.univ
  obtain ⟨t_fin, ht_sub, hcover⟩ :=
    hK_comp.elim_nhds_subcover ball_sub fun XY hXY => by
      dsimp [ball_sub]; rw [dite_eq_left_of_eq_true (eq_true hXY)]
      exact Metric.ball_mem_nhds XY (hr_pt_pos ⟨XY, hXY⟩)
  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hcover h0_mem)
    exact ⟨x, hx⟩
  let r_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then r_pt ⟨XY, h⟩ else δ_base
  let c_on_fin : (ℝ × ℝ) → ℝ := fun XY => if h : XY ∈ K_disk then c_pt ⟨XY, h⟩ else 1
  let δ₁ : ℝ := t_fin.inf' ht_ne r_on_fin
  let c_exp : ℝ := t_fin.inf' ht_ne c_on_fin
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hr_pt_pos _
  have hc_exp_pos : 0 < c_exp := (Finset.lt_inf'_iff ht_ne).mpr fun XY hXY => by
    dsimp [c_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY hXY))]; exact hc_pt_pos _
  have hδ₁_le_base : δ₁ ≤ δ_base := by
    rcases ht_ne with ⟨XY₀, hXY₀⟩
    refine le_trans (Finset.inf'_le r_on_fin hXY₀) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true (ht_sub XY₀ hXY₀))]; exact hr_pt_le _
  have hδ₁_le_₀ : δ₁ ≤ δ₀ := le_trans hδ₁_le_base (min_le_left _ _)
  have hsub₁ : cylH4 (v₁ - δ₁) (v₁ + δ₁) ⊆ cylH4 (v₁ - δ₀) (v₁ + δ₀) := fun w hw =>
    ⟨⟨lt_of_le_of_lt (by linarith) hw.1.1, lt_of_lt_of_le hw.1.2 (by linarith)⟩, hw.2⟩
  refine ⟨δ₁, c_exp, hδ₁_pos, hc_exp_pos,
    fun b =>
      { v₀_mem := ⟨by linarith, by linarith⟩
        isOpen_UK := isOpen_kerrPositiveRadiusDomain4
        convex_UK := (hS₀ b).convex_UK
        gK_cd := (hS₀ b).gK_cd
        gK_symm := (hS₀ b).gK_symm
        gK_det := (hS₀ b).gK_det
        gK_ric := (hS₀ b).gK_ric
        Φ₀_proj := (hS₀ b).Φ₀_proj
        Φ₀_cd := fun s => ((hS₀ b).Φ₀_cd s).mono hsub₁
        Φ₀_maps := fun _ hw => (hS₀ b).Φ₀_maps (hsub₁ hw)
        null_11 := fun w hw => (hS₀ b).null_11 w (hsub₁ hw)
        null_12 := fun w hw => (hS₀ b).null_12 w (hsub₁ hw)
        null_13 := fun w hw => (hS₀ b).null_13 w (hsub₁ hw)
        g22_pos := fun w hw => (hS₀ b).g22_pos w (hsub₁ hw)
        det0_pos := fun w hw => (hS₀ b).det0_pos w (hsub₁ hw)
        cr_pos := fun w hw => (hS₀ b).cr_pos w (hsub₁ hw)
        orient_pos := fun w hw => (hS₀ b).orient_pos w (hsub₁ hw)
        covAccel := fun w hw hw0 => (hS₀ b).covAccel w (hsub₁ hw) hw0 },
    fun b w hw => hht₀ b w (hsub₁ hw),
    fun w hw => hst₀ w ⟨hsub₁ hw.1, hw.2⟩,
    fun b w hw hw1 => hv1_₀ b w (hsub₁ hw) hw1,
    fun b w hw => ?_⟩
  have hXY_K : (w 2, w 3) ∈ K_disk := le_of_lt hw.2
  obtain ⟨XY₀, hXY₀_fin, hmem_ball⟩ := Set.mem_iUnion₂.mp (hcover hXY_K)
  have hXY₀_K : XY₀ ∈ K_disk := ht_sub XY₀ hXY₀_fin
  dsimp [ball_sub] at hmem_ball
  rw [dite_eq_left_of_eq_true (eq_true hXY₀_K), Metric.mem_ball] at hmem_ball
  have hr_ge : δ₁ ≤ r_pt ⟨XY₀, hXY₀_K⟩ := by
    refine le_trans (Finset.inf'_le r_on_fin hXY₀_fin) ?_
    dsimp [r_on_fin]; rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)]
  have hc_le : c_exp ≤ c_pt ⟨XY₀, hXY₀_K⟩ := by
    refine le_trans (Finset.inf'_le c_on_fin hXY₀_fin) ?_
    dsimp [c_on_fin]; rw [dite_eq_left_of_eq_true (eq_true hXY₀_K)]
  have hτ : |w 1 - v₁| < r_pt ⟨XY₀, hXY₀_K⟩ := by
    rw [abs_lt]; exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
  exact le_trans hc_le (hpt_spec ⟨XY₀, hXY₀_K⟩ b w hτ hmem_ball)

end TruthMines.SubextremalKerrHorizonGluing
