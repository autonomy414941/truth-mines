module

public import TruthMines.SubextremalKerrHorizonGluing.KerrDoubleNullEnds
public import TruthMines.SubextremalKerrHorizonGluing.SphereSobolev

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

end TruthMines.SubextremalKerrHorizonGluing
