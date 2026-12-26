module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 3.3 Off-Hypersurface `halfTurnPolar4` Invariance and `stereoTransition4` Compatibility -/

/-- Shared `u`-invariant diffeomorphism pullback transfer for `ricci4 = 0` and `∂_u ricci4 = 0`
along `{w ∈ U' | w 0 = 0}`. Applies uniformly to `halfTurnPolar4` and `stereoTransition4`. -/
lemma ricci4_and_pderiv4_zero_of_pullback_on_H
    {Φ : Vec4 → Vec4} {g g' : Sym2Field4} {U' U : Set Vec4}
    (hU' : IsOpen U') (hU : IsOpen U) (hmaps : MapsTo Φ U' U)
    (hΦ_cd : ContDiffOn ℝ 3 Φ U')
    (hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 Φ y).det)
    (hΦ_shift0 : ∀ y : Vec4, ∀ t : ℝ, Φ (y + t • basisVec4 0) = Φ y + t • basisVec4 0)
    (hJ_shift0 : ∀ y ∈ U', ∀ t : ℝ, y + t • basisVec4 0 ∈ U' →
      jacobianMat4 Φ (y + t • basisVec4 0) = jacobianMat4 Φ y)
    (hΦ_zero : ∀ y ∈ U', y 0 = 0 → (Φ y) 0 = 0)
    (hg_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => g z p q) U)
    (hg'_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun z => g' z p q) U')
    (hg_symm : ∀ z ∈ U, (g z).IsSymm)
    (hg_det : ∀ z ∈ U, (g z).det ≠ 0)
    (hg'_det : ∀ y ∈ U', (g' y).det ≠ 0)
    (hpb : ∀ y ∈ U', g' y = pullbackSym2_4 Φ g y)
    (hRic : ∀ z ∈ U, z 0 = 0 → ∀ p q : Fin 4, ricci4 g z p q = 0)
    (hdRic : ∀ z ∈ U, z 0 = 0 → ∀ p q : Fin 4, pderiv4 0 (fun u => ricci4 g u p q) z = 0)
    {w : Vec4} (hw : w ∈ U') (hw0 : w 0 = 0) (μ ν : Fin 4) :
    ricci4 g' w μ ν = 0 ∧ pderiv4 0 (fun y => ricci4 g' y μ ν) w = 0 := by
  have hg_cd2 : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) U :=
    fun p q => (hg_cd p q).of_le (by norm_num)
  have hric_eq_pb : ∀ y ∈ U', ∀ a b : Fin 4,
      ricci4 g' y a b =
        ∑ p : Fin 4, ∑ q : Fin 4,
          ricci4 g (Φ y) p q * jacobianMat4 Φ y p a * jacobianMat4 Φ y q b := by
    intro y hy a b
    rw [(ricci4_and_pderiv4_eq_on_open hU' hpb).1 y hy a b]
    exact ricci4_pullback_on hU' hU hmaps hΦ_cd hg_cd2 hg_symm hy (hJ_unit y hy)
      (isUnit_iff_ne_zero.mpr (hg_det (Φ y) (hmaps hy))) a b
  have hΦw_mem : Φ w ∈ U := hmaps hw
  have hΦw0 : (Φ w) 0 = 0 := hΦ_zero w hw hw0
  have h0_val : ricci4 g' w μ ν = 0 := by
    rw [hric_eq_pb w hw μ ν]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [hRic (Φ w) hΦw_mem hΦw0 p q, zero_mul, zero_mul]
  have hd_g' : DifferentiableAt ℝ (fun y => ricci4 g' y μ ν) w :=
    ((contDiffOn_ricci4_nat 1 hU' hg'_cd hg'_det μ ν).contDiffAt
      (hU'.mem_nhds hw)).differentiableAt one_ne_zero
  have hline_cont : ContinuousAt (fun t : ℝ => w + t • basisVec4 0) 0 :=
    (hasDerivAt_shift_basisVec4 w 0 0).continuousAt
  have hmem0 : w + (0 : ℝ) • basisVec4 0 ∈ U' := by simpa using hw
  have hev_line : (fun t : ℝ => ricci4 g' (w + t • basisVec4 0) μ ν) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν) := by
    filter_upwards [hline_cont.preimage_mem_nhds (hU'.mem_nhds hmem0)] with t ht
    rw [hric_eq_pb _ ht μ ν, hΦ_shift0 w t, hJ_shift0 w hw t ht]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsum_deriv : HasDerivAt
      (fun t : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)) 0 0 := by
    have hpq : ∀ p q : Fin 4, HasDerivAt
        (fun t : ℝ => ricci4 g (Φ w + t • basisVec4 0) p q *
          (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)) 0 0 := by
      intro p q
      have hd_pq : DifferentiableAt ℝ (fun z => ricci4 g z p q) (Φ w) :=
        ((contDiffOn_ricci4_nat 1 hU hg_cd hg_det p q).contDiffAt
          (hU.mem_nhds hΦw_mem)).differentiableAt one_ne_zero
      have hfd_at : HasFDerivAt (fun z => ricci4 g z p q)
          (fderiv ℝ (fun z => ricci4 g z p q) (Φ w)) (Φ w + (0 : ℝ) • basisVec4 0) := by
        simpa using hd_pq.hasFDerivAt
      have hcomp := hfd_at.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ w) 0 0)
      change HasDerivAt (fun t : ℝ => ricci4 g (Φ w + t • basisVec4 0) p q)
        (pderiv4 0 (fun z => ricci4 g z p q) (Φ w)) 0 at hcomp
      rw [hdRic (Φ w) hΦw_mem hΦw0 p q] at hcomp
      simpa using hcomp.mul_const (jacobianMat4 Φ w p μ * jacobianMat4 Φ w q ν)
    have hs := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hpq p q
    simpa using hs
  exact ⟨h0_val,
    pderiv4_eq_of_hasDerivAt hd_g' (hsum_deriv.congr_of_eventuallyEq hev_line)⟩

/-- Continuous linear realization of `halfTurnPolar4 : (u, v, X, Y) ↦ (u, v, -X, -Y)`. -/
def halfTurnPolar4CLM : Vec4 →L[ℝ] Vec4 :=
  (coordCLM4 0).smulRight (basisVec4 0) +
  (coordCLM4 1).smulRight (basisVec4 1) -
  (coordCLM4 2).smulRight (basisVec4 2) -
  (coordCLM4 3).smulRight (basisVec4 3)

lemma halfTurnPolar4_eq_clm : halfTurnPolar4 = ⇑halfTurnPolar4CLM := by
  ext z i
  fin_cases i <;>
    simp [halfTurnPolar4, halfTurnPolar4CLM, coordCLM4_apply, mkVec4, basisVec4_apply]

lemma contDiff_halfTurnPolar4 {r : WithTop ℕ∞} : ContDiff ℝ r halfTurnPolar4 := by
  rw [halfTurnPolar4_eq_clm]
  exact halfTurnPolar4CLM.contDiff

lemma halfTurnPolar4_shift_basis0 (z : Vec4) (t : ℝ) :
    halfTurnPolar4 (z + t • basisVec4 0) = halfTurnPolar4 z + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [halfTurnPolar4, basisVec4_apply]

@[simp] lemma projH4_halfTurnPolar4 (z : Vec4) :
    projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, halfTurnPolar4]

lemma rayToZ4_halfTurnPolar4 (v₀ s : ℝ) (z : Vec4) :
    rayToZ4 v₀ s (halfTurnPolar4 z) = halfTurnPolar4 (rayToZ4 v₀ s z) := by
  ext i; fin_cases i <;> simp [rayToZ4_eq_mkVec4, halfTurnPolar4]

@[simp] lemma halfTurnPolar4_mem_cylH4 {v_lo v_hi : ℝ} {z : Vec4} :
    halfTurnPolar4 z ∈ cylH4 v_lo v_hi ↔ z ∈ cylH4 v_lo v_hi := by
  simp [cylH4, halfTurnPolar4]

lemma jacobianMat4_halfTurnPolar4 (z : Vec4) :
    jacobianMat4 halfTurnPolar4 z =
      !![1, 0,  0,  0;
         0, 1,  0,  0;
         0, 0, -1,  0;
         0, 0,  0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobianMat4, halfTurnPolar4, pderiv4_neg, pderiv4_coord]

lemma det_jacobianMat4_halfTurnPolar4 (z : Vec4) :
    (jacobianMat4 halfTurnPolar4 z).det = 1 := by
  rw [jacobianMat4_halfTurnPolar4 z, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]

/-- Exact transformation of `DoubleNullJetData4` under `halfTurnPolar4`. -/
def halfTurnJetData4 (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J.Ω₀ (halfTurnPolar4 z)
  g22  z := J.g22 (halfTurnPolar4 z)
  g23  z := J.g23 (halfTurnPolar4 z)
  g33  z := J.g33 (halfTurnPolar4 z)
  b12  z := -J.b12 (halfTurnPolar4 z)
  b13  z := -J.b13 (halfTurnPolar4 z)
  k22  z := J.k22 (halfTurnPolar4 z)
  k23  z := J.k23 (halfTurnPolar4 z)
  k33  z := J.k33 (halfTurnPolar4 z)
  w1   z := J.w1 (halfTurnPolar4 z)
  b22  z := -J.b22 (halfTurnPolar4 z)
  b23  z := -J.b23 (halfTurnPolar4 z)
  h22  z := J.h22 (halfTurnPolar4 z)
  h23  z := J.h23 (halfTurnPolar4 z)
  h33  z := J.h33 (halfTurnPolar4 z)
  w2   z := J.w2 (halfTurnPolar4 z)
  b32  z := -J.b32 (halfTurnPolar4 z)
  b33  z := -J.b33 (halfTurnPolar4 z)
  tau3 z := J.tau3 (halfTurnPolar4 z)

/-- Exact global off-hypersurface pullback identity for `halfTurnPolar4` on `jetDoubleNullMetric4`. -/
lemma pullback_halfTurnPolar4_jetDoubleNullMetric4_eq (J : DoubleNullJetData4) (z : Vec4) :
    pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) z =
      jetDoubleNullMetric4 (halfTurnJetData4 J) z := by
  have hz0 : (halfTurnPolar4 z) 0 = z 0 := by simp [halfTurnPolar4]
  have hp : projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := projH4_halfTurnPolar4 z
  have hΩ : jetOmega4 (halfTurnJetData4 J) z = jetOmega4 J (halfTurnPolar4 z) := by
    simp [jetOmega4, halfTurnJetData4, hz0, hp]
  have hβ2 : jetBeta2 (halfTurnJetData4 J) z = -jetBeta2 J (halfTurnPolar4 z) := by
    simp [jetBeta2, halfTurnJetData4, hz0, hp]; ring
  have hβ3 : jetBeta3 (halfTurnJetData4 J) z = -jetBeta3 J (halfTurnPolar4 z) := by
    simp [jetBeta3, halfTurnJetData4, hz0, hp]; ring
  have hγ22 : jetGamma22 (halfTurnJetData4 J) z = jetGamma22 J (halfTurnPolar4 z) := by
    simp [jetGamma22, halfTurnJetData4, hz0, hp]
  have hγ23 : jetGamma23 (halfTurnJetData4 J) z = jetGamma23 J (halfTurnPolar4 z) := by
    simp [jetGamma23, halfTurnJetData4, hz0, hp]
  have hγ33 : jetGamma33 (halfTurnJetData4 J) z = jetGamma33 J (halfTurnPolar4 z) := by
    simp [jetGamma33, halfTurnJetData4, hz0, hp]
  unfold pullbackSym2_4 jetDoubleNullMetric4
  rw [jacobianMat4_halfTurnPolar4 z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleNullMetric4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, hΩ, hβ2, hβ3, hγ22, hγ23, hγ33] <;>
    ring

lemma mem_jetDoubleNullDomain4_halfTurnJetData4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    {z : Vec4} :
    z ∈ jetDoubleNullDomain4 v_lo v_hi (halfTurnJetData4 J) ↔
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi J := by
  have hz0 : (halfTurnPolar4 z) 0 = z 0 := by simp [halfTurnPolar4]
  have hp : projH4 (halfTurnPolar4 z) = halfTurnPolar4 (projH4 z) := projH4_halfTurnPolar4 z
  simp only [jetDoubleNullDomain4, mem_ofPred_eq, halfTurnPolar4_mem_cylH4,
    jetGamma22, jetGamma23, jetGamma33, halfTurnJetData4, hz0, hp]

lemma halfTurnJetData4_contDiffOn4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    JetDataContDiffOn4 r v_lo v_hi (halfTurnJetData4 J) := by
  have hm : MapsTo halfTurnPolar4 (cylH4 v_lo v_hi) (cylH4 v_lo v_hi) :=
    fun _ hz => halfTurnPolar4_mem_cylH4.mpr hz
  have hc : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) halfTurnPolar4 (cylH4 v_lo v_hi) :=
    contDiff_halfTurnPolar4.contDiffOn
  exact ⟨hJ.hΩ₀.comp hc hm, hJ.hg22.comp hc hm, hJ.hg23.comp hc hm, hJ.hg33.comp hc hm,
    (hJ.hb12.comp hc hm).neg, (hJ.hb13.comp hc hm).neg,
    hJ.hk22.comp hc hm, hJ.hk23.comp hc hm, hJ.hk33.comp hc hm,
    hJ.hw1.comp hc hm,
    (hJ.hb22.comp hc hm).neg, (hJ.hb23.comp hc hm).neg,
    hJ.hh22.comp hc hm, hJ.hh23.comp hc hm, hJ.hh33.comp hc hm,
    hJ.hw2.comp hc hm,
    (hJ.hb32.comp hc hm).neg, (hJ.hb33.comp hc hm).neg,
    hJ.htau3.comp hc hm⟩

lemma halfTurnJetData4_projInvOn4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hproj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J) :
    JetDataProjInvOn4 (cylH4 v_lo v_hi) (halfTurnJetData4 J) := by
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    hproj (halfTurnPolar4 w) (halfTurnPolar4_mem_cylH4.mpr hw)
  simp only [halfTurnJetData4, ← projH4_halfTurnPolar4]
  exact ⟨h1, h2, h3, h4, congr_arg Neg.neg h5, congr_arg Neg.neg h6,
    h7, h8, h9, h10, congr_arg Neg.neg h11, congr_arg Neg.neg h12,
    h13, h14, h15, h16, congr_arg Neg.neg h17, congr_arg Neg.neg h18, h19⟩

/-- **Global Off-Hypersurface `halfTurnPolar4` (`R_π`) Invariance of Vacuum Double-Null Jets**:
If a `C^3` vacuum double-null jet `J` on `cylH4 v_lo v_hi` has `halfTurnPolar4`-invariant Stage-0
data on `cylH4 v_lo v_hi` and `halfTurnPolar4`-covariant initial data at `{u = 0, v = v₀}`, then
all 19 fields of `halfTurnJetData4 J` agree with `J` on `cylH4 v_lo v_hi`, and
`jetDoubleNullDomain4 v_lo v_hi J` and `jetDoubleNullMetric4 J` are `halfTurnPolar4`-invariant. -/
theorem halfTurnPolar4_invariant_of_vacuum_jet {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {J : DoubleNullJetData4}
    (hJ_3 : JetDataContDiffOn4 3 v_lo v_hi J)
    (hΩ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ w)
    (hg22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w)
    (hdet_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2)
    (hproj : JetDataProjInvOn4 (cylH4 v_lo v_hi) J)
    (hstage0 : ∀ w ∈ cylH4 v_lo v_hi,
      J.Ω₀ (halfTurnPolar4 w) = J.Ω₀ w ∧ J.g22 (halfTurnPolar4 w) = J.g22 w ∧
      J.g23 (halfTurnPolar4 w) = J.g23 w ∧ J.g33 (halfTurnPolar4 w) = J.g33 w)
    (hinit : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → w 1 = v₀ →
      -J.b12 (halfTurnPolar4 w) = J.b12 w ∧ -J.b13 (halfTurnPolar4 w) = J.b13 w ∧
      J.k22 (halfTurnPolar4 w) = J.k22 w ∧ J.k23 (halfTurnPolar4 w) = J.k23 w ∧
      J.k33 (halfTurnPolar4 w) = J.k33 w ∧
      J.w1 (halfTurnPolar4 w) = J.w1 w ∧
      J.h22 (halfTurnPolar4 w) = J.h22 w ∧ J.h23 (halfTurnPolar4 w) = J.h23 w ∧
      J.w2 (halfTurnPolar4 w) = J.w2 w)
    (hRic : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J) w μ ν = 0)
    (hdRic : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J) u μ ν) w = 0) :
    JetDataEqOn4 (cylH4 v_lo v_hi) (halfTurnJetData4 J) J ∧
    (∀ z ∈ jetDoubleNullDomain4 v_lo v_hi J,
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi J ∧
      pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) z = jetDoubleNullMetric4 J z) := by
  let J' := halfTurnJetData4 J
  have hJ'_3 : JetDataContDiffOn4 3 v_lo v_hi J' := halfTurnJetData4_contDiffOn4 hJ_3
  have hΩ'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.Ω₀ w :=
    fun w hw => hΩ_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  have hg22'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.g22 w :=
    fun w hw => hg22_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  have hdet'_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J'.g22 w * J'.g33 w - (J'.g23 w) ^ 2 :=
    fun w hw => hdet_pos _ (halfTurnPolar4_mem_cylH4.mpr hw)
  let U := jetDoubleNullDomain4 v_lo v_hi J
  let U' := jetDoubleNullDomain4 v_lo v_hi J'
  have hU_open : IsOpen U := isOpen_jetDoubleNullDomain4 hJ_3
  have hU'_open : IsOpen U' := isOpen_jetDoubleNullDomain4 hJ'_3
  have hpb_curv : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J') w μ ν = 0 ∧
      pderiv4 0 (fun y => ricci4 (jetDoubleNullMetric4 J') y μ ν) w = 0 := by
    intro w hw hw0 μ ν
    have hw_U' : w ∈ U' :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22'_pos w hw) (hdet'_pos w hw)
    exact ricci4_and_pderiv4_zero_of_pullback_on_H hU'_open hU_open
      (fun y hy => mem_jetDoubleNullDomain4_halfTurnJetData4.mp hy)
      contDiff_halfTurnPolar4.contDiffOn
      (fun y _ => by rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one)
      halfTurnPolar4_shift_basis0
      (fun y _ t _ => by simp only [jacobianMat4_halfTurnPolar4])
      (fun y _ hy0 => by simp [halfTurnPolar4, hy0])
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ_3 p q).mono fun _ hu => hu.1)
      (fun p q => (contDiffOn_jetDoubleNullMetric4 hJ'_3 p q).mono fun _ hu => hu.1)
      (fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩ_pos z hz).isSymm)
      (fun _ hz => det_jetDoubleNullMetric4_ne_zero hΩ_pos hz)
      (fun _ hy => det_jetDoubleNullMetric4_ne_zero hΩ'_pos hy)
      (fun y _ => (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J y).symm)
      (fun z hz hz0 p q => hRic z hz.1 hz0 p q)
      (fun z hz hz0 p q => hdRic z hz.1 hz0 p q)
      hw_U' hw0 μ ν
  have heq : JetDataEqOn4 (cylH4 v_lo v_hi) J' J :=
    unique_doubleNullJet_on_ray_open (isOpen_cylH4 v_lo v_hi) Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀ hs hz)
      hJ'_3 hJ_3 hΩ'_pos hg22'_pos hdet'_pos hΩ_pos hg22_pos hdet_pos
      (halfTurnJetData4_projInvOn4 hproj) hproj
      hstage0 hinit
      (fun w hw hw0 μ ν => (hpb_curv w hw hw0 μ ν).1)
      hRic
      (fun w hw hw0 μ ν => (hpb_curv w hw hw0 μ ν).2)
      hdRic
  have hmet : ∀ z ∈ cylH4 v_lo v_hi,
      jetDoubleNullMetric4 J' z = jetDoubleNullMetric4 J z :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hu => projH4_mem_cylH4.mpr hu) heq
  refine ⟨heq, fun z hz => ?_⟩
  have hzc : z ∈ cylH4 v_lo v_hi := hz.1
  have hγ_eq := hmet z hzc
  have hz_U' : z ∈ U' := by
    refine ⟨hzc, ?_, ?_⟩
    · change 0 < jetDoubleNullMetric4 J' z 2 2
      rw [hγ_eq]; exact hz.2.1
    · change 0 < jetDoubleNullMetric4 J' z 2 2 * jetDoubleNullMetric4 J' z 3 3 -
          (jetDoubleNullMetric4 J' z 2 3) ^ 2
      rw [hγ_eq]; exact hz.2.2
  exact ⟨mem_jetDoubleNullDomain4_halfTurnJetData4.mp hz_U',
    (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq J z).trans hγ_eq⟩

/-- Open outer annulus cylinder `{z ∈ cylH4 v_lo v_hi | r_min < X² + Y²}`. -/
def annulusCylH4 (v_lo v_hi r_min : ℝ) : Set Vec4 :=
  {z ∈ cylH4 v_lo v_hi | r_min < (z 2) ^ 2 + (z 3) ^ 2}

lemma isOpen_annulusCylH4 (v_lo v_hi r_min : ℝ) :
    IsOpen (annulusCylH4 v_lo v_hi r_min) :=
  (isOpen_cylH4 v_lo v_hi).inter
    (isOpen_lt continuous_const
      (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)))

lemma stereoTransition4_sq_sum {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 =
      1 / ((z 2) ^ 2 + (z 3) ^ 2) := by
  simp only [stereoTransition4, mkVec4_two, mkVec4_three]
  field_simp [hz]

lemma stereoTransition4_mem_cylH4_of_annulus {v_lo v_hi : ℝ} {z : Vec4}
    (hz : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) :
    stereoTransition4 z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := by
  obtain ⟨⟨hv, hlt4⟩, hgt⟩ := hz
  have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by linarith
  have hne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq := stereoTransition4_sq_sum hne
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [stereoTransition4] using hv
  · rw [hsq, div_lt_iff₀ hpos]; linarith
  · rw [hsq, lt_div_iff₀ hpos]; linarith

lemma mem_annulusCylH4_of_stereoTransition4_mem {v_lo v_hi : ℝ} {z : Vec4}
    (hz : z ∈ cylH4 v_lo v_hi) (hne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0)
    (hS : stereoTransition4 z ∈ cylH4 v_lo v_hi) :
    z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) := by
  have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hne.symm
  have hlt4_S : (stereoTransition4 z 2) ^ 2 + (stereoTransition4 z 3) ^ 2 < 4 := hS.2
  rw [stereoTransition4_sq_sum hne, div_lt_iff₀ hpos] at hlt4_S
  exact ⟨hz, by linarith⟩

lemma contDiffOn_stereoTransition4 {r : WithTop ℕ∞} :
    ContDiffOn ℝ r stereoTransition4 {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0} := by
  let U : Set Vec4 := {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 ≠ 0}
  have heq : stereoTransition4 = fun z : Vec4 =>
      z 0 • basisVec4 0 + z 1 • basisVec4 1 +
        (z 2 / ((z 2) ^ 2 + (z 3) ^ 2)) • basisVec4 2 +
        (z 3 / ((z 2) ^ 2 + (z 3) ^ 2)) • basisVec4 3 := by
    ext z i; fin_cases i <;> simp [stereoTransition4, mkVec4, basisVec4_apply]
  rw [heq]
  have hc0 := contDiffOn_coord4 (n := r) 0 U
  have hc1 := contDiffOn_coord4 (n := r) 1 U
  have hc2 := contDiffOn_coord4 (n := r) 2 U
  have hc3 := contDiffOn_coord4 (n := r) 3 U
  have hρ := (hc2.pow 2).add (hc3.pow 2)
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    ((hc2.div hρ fun _ hz => hz).smul contDiffOn_const)).add
    ((hc3.div hρ fun _ hz => hz).smul contDiffOn_const)

lemma stereoTransition4_shift_basis0 (z : Vec4) (t : ℝ) :
    stereoTransition4 (z + t • basisVec4 0) = stereoTransition4 z + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [stereoTransition4, basisVec4_apply]

@[simp] lemma projH4_stereoTransition4 (z : Vec4) :
    projH4 (stereoTransition4 z) = stereoTransition4 (projH4 z) := by
  ext i; fin_cases i <;> simp [projH4_eq_mkVec4, stereoTransition4]

lemma det_jacobianMat4_stereoTransition4 {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    (jacobianMat4 stereoTransition4 z).det = -1 / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 := by
  rw [jacobianMat4_stereoTransition4 hz, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
  field_simp [hz]
  ring

def stereoJac22 (z : Vec4) : ℝ :=
  ((z 3) ^ 2 - (z 2) ^ 2) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoJac23 (z : Vec4) : ℝ :=
  -2 * (z 2) * (z 3) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoJac33 (z : Vec4) : ℝ :=
  ((z 2) ^ 2 - (z 3) ^ 2) / ((z 2) ^ 2 + (z 3) ^ 2) ^ 2

def stereoInvJac22 (z : Vec4) : ℝ :=
  (z 3) ^ 2 - (z 2) ^ 2

def stereoInvJac23 (z : Vec4) : ℝ :=
  -2 * (z 2) * (z 3)

def stereoInvJac33 (z : Vec4) : ℝ :=
  (z 2) ^ 2 - (z 3) ^ 2

def stereoPullSym22 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  (stereoJac22 z) ^ 2 * t22 sz + 2 * stereoJac22 z * stereoJac23 z * t23 sz +
    (stereoJac23 z) ^ 2 * t33 sz

def stereoPullSym23 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoJac22 z * stereoJac23 z * t22 sz +
    (stereoJac22 z * stereoJac33 z + (stereoJac23 z) ^ 2) * t23 sz +
    stereoJac23 z * stereoJac33 z * t33 sz

def stereoPullSym33 (t22 t23 t33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  (stereoJac23 z) ^ 2 * t22 sz + 2 * stereoJac23 z * stereoJac33 z * t23 sz +
    (stereoJac33 z) ^ 2 * t33 sz

def stereoPullVec2 (v2 v3 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoInvJac22 z * v2 sz + stereoInvJac23 z * v3 sz

def stereoPullVec3 (v2 v3 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let sz := stereoTransition4 z
  stereoInvJac23 z * v2 sz + stereoInvJac33 z * v3 sz

/-- Exact transformation of South-chart `DoubleNullJetData4` under `stereoTransition4` into the
North chart on `{X² + Y² ≠ 0}`. -/
def stereoPullbackJetData4 (J_S : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   z := J_S.Ω₀ (stereoTransition4 z)
  g22    := stereoPullSym22 J_S.g22 J_S.g23 J_S.g33
  g23    := stereoPullSym23 J_S.g22 J_S.g23 J_S.g33
  g33    := stereoPullSym33 J_S.g22 J_S.g23 J_S.g33
  b12    := stereoPullVec2 J_S.b12 J_S.b13
  b13    := stereoPullVec3 J_S.b12 J_S.b13
  k22    := stereoPullSym22 J_S.k22 J_S.k23 J_S.k33
  k23    := stereoPullSym23 J_S.k22 J_S.k23 J_S.k33
  k33    := stereoPullSym33 J_S.k22 J_S.k23 J_S.k33
  w1   z := J_S.w1 (stereoTransition4 z)
  b22    := stereoPullVec2 J_S.b22 J_S.b23
  b23    := stereoPullVec3 J_S.b22 J_S.b23
  h22    := stereoPullSym22 J_S.h22 J_S.h23 J_S.h33
  h23    := stereoPullSym23 J_S.h22 J_S.h23 J_S.h33
  h33    := stereoPullSym33 J_S.h22 J_S.h23 J_S.h33
  w2   z := J_S.w2 (stereoTransition4 z)
  b32    := stereoPullVec2 J_S.b32 J_S.b33
  b33    := stereoPullVec3 J_S.b32 J_S.b33
  tau3 z := J_S.tau3 (stereoTransition4 z)

/-- Exact off-hypersurface North-South pullback identity for `jetDoubleNullMetric4` on
`{(z 2)² + (z 3)² ≠ 0}`. -/
lemma pullback_stereoTransition4_jetDoubleNullMetric4_eq (J_S : DoubleNullJetData4)
    {z : Vec4} (hz : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0) :
    pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z =
      jetDoubleNullMetric4 (stereoPullbackJetData4 J_S) z := by
  let J' := stereoPullbackJetData4 J_S
  let sz := stereoTransition4 z
  have hz0 : sz 0 = z 0 := by simp [sz, stereoTransition4]
  have hp : projH4 sz = stereoTransition4 (projH4 z) := projH4_stereoTransition4 z
  have hjac_p : stereoJac22 (projH4 z) = stereoJac22 z ∧
      stereoJac23 (projH4 z) = stereoJac23 z ∧
      stereoJac33 (projH4 z) = stereoJac33 z ∧
      stereoInvJac22 (projH4 z) = stereoInvJac22 z ∧
      stereoInvJac23 (projH4 z) = stereoInvJac23 z ∧
      stereoInvJac33 (projH4 z) = stereoInvJac33 z := by
    simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
  obtain ⟨hm22p, hm23p, hm33p, hn22p, hn23p, hn33p⟩ := hjac_p
  have hΩ : jetOmega4 J' z = jetOmega4 J_S sz := by
    simp [J', sz, jetOmega4, stereoPullbackJetData4, hz0, hp]
  have hβ2 : jetBeta2 J' z =
      stereoInvJac22 z * jetBeta2 J_S sz + stereoInvJac23 z * jetBeta3 J_S sz := by
    simp only [J', sz, jetBeta2, jetBeta3, stereoPullbackJetData4,
      stereoPullVec2, hz0, hp, hn22p, hn23p]
    ring
  have hβ3 : jetBeta3 J' z =
      stereoInvJac23 z * jetBeta2 J_S sz + stereoInvJac33 z * jetBeta3 J_S sz := by
    simp only [J', sz, jetBeta2, jetBeta3, stereoPullbackJetData4,
      stereoPullVec3, hz0, hp, hn23p, hn33p]
    ring
  have hγ22 : jetGamma22 J' z =
      (stereoJac22 z) ^ 2 * jetGamma22 J_S sz +
        2 * stereoJac22 z * stereoJac23 z * jetGamma23 J_S sz +
        (stereoJac23 z) ^ 2 * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym22, hz0, hp, hm22p, hm23p]
    ring
  have hγ23 : jetGamma23 J' z =
      stereoJac22 z * stereoJac23 z * jetGamma22 J_S sz +
        (stereoJac22 z * stereoJac33 z + (stereoJac23 z) ^ 2) * jetGamma23 J_S sz +
        stereoJac23 z * stereoJac33 z * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym23, hz0, hp, hm22p, hm23p, hm33p]
    ring
  have hγ33 : jetGamma33 J' z =
      (stereoJac23 z) ^ 2 * jetGamma22 J_S sz +
        2 * stereoJac23 z * stereoJac33 z * jetGamma23 J_S sz +
        (stereoJac33 z) ^ 2 * jetGamma33 J_S sz := by
    simp only [J', sz, jetGamma22, jetGamma23, jetGamma33, stereoPullbackJetData4,
      stereoPullSym33, hz0, hp, hm23p, hm33p]
    ring
  have hmn1 : stereoJac22 z * stereoInvJac22 z + stereoJac23 z * stereoInvJac23 z = 1 := by
    unfold stereoJac22 stereoJac23 stereoInvJac22 stereoInvJac23
    field_simp [hz]; ring
  have hmn2 : stereoJac22 z * stereoInvJac23 z + stereoJac23 z * stereoInvJac33 z = 0 := by
    unfold stereoJac22 stereoJac23 stereoInvJac23 stereoInvJac33
    field_simp [hz]; ring
  have hmn3 : stereoJac23 z * stereoInvJac22 z + stereoJac33 z * stereoInvJac23 z = 0 := by
    unfold stereoJac23 stereoJac33 stereoInvJac22 stereoInvJac23
    field_simp [hz]; ring
  have hmn4 : stereoJac23 z * stereoInvJac23 z + stereoJac33 z * stereoInvJac33 z = 1 := by
    unfold stereoJac23 stereoJac33 stereoInvJac23 stereoInvJac33
    field_simp [hz]; ring
  have hs2 : -(jetGamma22 J' z * jetBeta2 J' z + jetGamma23 J' z * jetBeta3 J' z) =
      stereoJac22 z * (-(jetGamma22 J_S sz * jetBeta2 J_S sz + jetGamma23 J_S sz * jetBeta3 J_S sz)) +
      stereoJac23 z * (-(jetGamma23 J_S sz * jetBeta2 J_S sz + jetGamma33 J_S sz * jetBeta3 J_S sz)) := by
    rw [hγ22, hγ23, hβ2, hβ3]
    linear_combination
      -(stereoJac22 z * jetGamma22 J_S sz + stereoJac23 z * jetGamma23 J_S sz) *
        jetBeta2 J_S sz * hmn1 -
      (stereoJac22 z * jetGamma22 J_S sz + stereoJac23 z * jetGamma23 J_S sz) *
        jetBeta3 J_S sz * hmn2 -
      (stereoJac22 z * jetGamma23 J_S sz + stereoJac23 z * jetGamma33 J_S sz) *
        jetBeta2 J_S sz * hmn3 -
      (stereoJac22 z * jetGamma23 J_S sz + stereoJac23 z * jetGamma33 J_S sz) *
        jetBeta3 J_S sz * hmn4
  have hs3 : -(jetGamma23 J' z * jetBeta2 J' z + jetGamma33 J' z * jetBeta3 J' z) =
      stereoJac23 z * (-(jetGamma22 J_S sz * jetBeta2 J_S sz + jetGamma23 J_S sz * jetBeta3 J_S sz)) +
      stereoJac33 z * (-(jetGamma23 J_S sz * jetBeta2 J_S sz + jetGamma33 J_S sz * jetBeta3 J_S sz)) := by
    rw [hγ23, hγ33, hβ2, hβ3]
    linear_combination
      -(stereoJac23 z * jetGamma22 J_S sz + stereoJac33 z * jetGamma23 J_S sz) *
        jetBeta2 J_S sz * hmn1 -
      (stereoJac23 z * jetGamma22 J_S sz + stereoJac33 z * jetGamma23 J_S sz) *
        jetBeta3 J_S sz * hmn2 -
      (stereoJac23 z * jetGamma23 J_S sz + stereoJac33 z * jetGamma33 J_S sz) *
        jetBeta2 J_S sz * hmn3 -
      (stereoJac23 z * jetGamma23 J_S sz + stereoJac33 z * jetGamma33 J_S sz) *
        jetBeta3 J_S sz * hmn4
  have hg11 : jetGamma22 J' z * (jetBeta2 J' z) ^ 2 +
      2 * jetGamma23 J' z * jetBeta2 J' z * jetBeta3 J' z +
      jetGamma33 J' z * (jetBeta3 J' z) ^ 2 =
      jetGamma22 J_S sz * (jetBeta2 J_S sz) ^ 2 +
        2 * jetGamma23 J_S sz * jetBeta2 J_S sz * jetBeta3 J_S sz +
        jetGamma33 J_S sz * (jetBeta3 J_S sz) ^ 2 := by
    have hq2 : stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z = jetBeta2 J_S sz := by
      rw [hβ2, hβ3]
      linear_combination (jetBeta2 J_S sz) * hmn1 + (jetBeta3 J_S sz) * hmn2
    have hq3 : stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z = jetBeta3 J_S sz := by
      rw [hβ2, hβ3]
      linear_combination (jetBeta2 J_S sz) * hmn3 + (jetBeta3 J_S sz) * hmn4
    calc jetGamma22 J' z * (jetBeta2 J' z) ^ 2 +
          2 * jetGamma23 J' z * jetBeta2 J' z * jetBeta3 J' z +
          jetGamma33 J' z * (jetBeta3 J' z) ^ 2
        = jetGamma22 J_S sz * (stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z) ^ 2 +
            2 * jetGamma23 J_S sz *
              (stereoJac22 z * jetBeta2 J' z + stereoJac23 z * jetBeta3 J' z) *
              (stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z) +
            jetGamma33 J_S sz * (stereoJac23 z * jetBeta2 J' z + stereoJac33 z * jetBeta3 J' z) ^ 2 := by
          rw [hγ22, hγ23, hγ33]; ring
      _ = _ := by rw [hq2, hq3]
  have hjac_eq : jacobianMat4 stereoTransition4 z =
      !![1, 0, 0,              0;
         0, 1, 0,              0;
         0, 0, stereoJac22 z,  stereoJac23 z;
         0, 0, stereoJac23 z,  stereoJac33 z] := by
    simpa [stereoJac22, stereoJac23, stereoJac33] using jacobianMat4_stereoTransition4 hz
  change (jacobianMat4 stereoTransition4 z)ᵀ * jetDoubleNullMetric4 J_S sz *
    jacobianMat4 stereoTransition4 z = jetDoubleNullMetric4 J' z
  unfold jetDoubleNullMetric4
  rw [hjac_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [doubleNullMetric4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    (try rw [hΩ]) <;> (try rw [hg11]) <;> (try rw [hs2]) <;> (try rw [hs3]) <;>
    (try rw [hγ22]) <;> (try rw [hγ23]) <;> (try rw [hγ33]) <;>
    ring

private lemma contDiffOn_stereoPullback_fields {r : ℕ} {v_lo v_hi : ℝ}
    {J_S : DoubleNullJetData4} (hJ_S : JetDataContDiffOn4 r v_lo v_hi J_S) :
    let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
    let J' := stereoPullbackJetData4 J_S
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b12 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b13 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.k33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.w1 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h22 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h23 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.h33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.w2 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b32 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.b33 Ua ∧
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J'.tau3 Ua := by
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hρ_ne : ∀ z ∈ Ua, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
    fun z hz => ne_of_gt (by linarith [hz.2])
  have hρ2_ne : ∀ z ∈ Ua, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hρ_ne z hz)
  have hS_cd : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoTransition4 Ua :=
    contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz
  have hS_maps : MapsTo stereoTransition4 Ua (cylH4 v_lo v_hi) :=
    fun z hz => (stereoTransition4_mem_cylH4_of_annulus hz).1
  have hc2 := contDiffOn_coord4 (n := ((r : ℕ∞) : WithTop ℕ∞)) 2 Ua
  have hc3 := contDiffOn_coord4 (n := ((r : ℕ∞) : WithTop ℕ∞)) 3 Ua
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hm22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac22 Ua :=
    ((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne
  have hm23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac23 Ua :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne
  have hm33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoJac33 Ua :=
    ((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne
  have hn22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac22 Ua :=
    (hc3.pow 2).sub (hc2.pow 2)
  have hn23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac23 Ua :=
    ((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3
  have hn33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) stereoInvJac33 Ua :=
    (hc2.pow 2).sub (hc3.pow 2)
  have hvec : ∀ {v2 v3 : Vec4 → ℝ},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) v2 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) v3 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullVec2 v2 v3) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullVec3 v2 v3) Ua := by
    intro v2 v3 hv2 hv3
    have hs2 := hv2.comp hS_cd hS_maps
    have hs3 := hv3.comp hS_cd hS_maps
    exact ⟨(hn22.mul hs2).add (hn23.mul hs3), (hn23.mul hs2).add (hn33.mul hs3)⟩
  have hsym : ∀ {t22 t23 t33 : Vec4 → ℝ},
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t22 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t23 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) t33 (cylH4 v_lo v_hi) →
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym22 t22 t23 t33) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym23 t22 t23 t33) Ua ∧
      ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (stereoPullSym33 t22 t23 t33) Ua := by
    intro t22 t23 t33 ht22 ht23 ht33
    have hs22 := ht22.comp hS_cd hS_maps
    have hs23 := ht23.comp hS_cd hS_maps
    have hs33 := ht33.comp hS_cd hS_maps
    refine ⟨(((hm22.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm22).mul hm23).mul hs23)).add
              ((hm23.pow 2).mul hs33),
            (((hm22.mul hm23).mul hs22).add
              (((hm22.mul hm33).add (hm23.pow 2)).mul hs23)).add
              ((hm23.mul hm33).mul hs33),
            (((hm23.pow 2).mul hs22).add
              ((((contDiffOn_const (c := (2 : ℝ))).mul hm23).mul hm33).mul hs23)).add
              ((hm33.pow 2).mul hs33)⟩
  obtain ⟨hb12, hb13⟩ := hvec hJ_S.hb12 hJ_S.hb13
  obtain ⟨hk22, hk23, hk33⟩ := hsym hJ_S.hk22 hJ_S.hk23 hJ_S.hk33
  obtain ⟨hb22, hb23⟩ := hvec hJ_S.hb22 hJ_S.hb23
  obtain ⟨hh22, hh23, hh33⟩ := hsym hJ_S.hh22 hJ_S.hh23 hJ_S.hh33
  obtain ⟨hb32, hb33⟩ := hvec hJ_S.hb32 hJ_S.hb33
  exact ⟨hb12, hb13, hk22, hk23, hk33, hJ_S.hw1.comp hS_cd hS_maps,
    hb22, hb23, hh22, hh23, hh33, hJ_S.hw2.comp hS_cd hS_maps,
    hb32, hb33, hJ_S.htau3.comp hS_cd hS_maps⟩

private lemma contDiffOn_radialBlend {r : ℕ} {v_lo v_hi a r₁ : ℝ}
    (ha : (1 / 4 : ℝ) < a) (har : a < r₁)
    {fN fS : Vec4 → ℝ}
    (hfN : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) fN (cylH4 v_lo v_hi))
    (hfS : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) fS (annulusCylH4 v_lo v_hi (1 / 4 : ℝ))) :
    let ψ : Vec4 → ℝ := fun z =>
      Real.smoothTransition ((((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a))
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => (1 - ψ z) * fN z + ψ z * fS z)
      (cylH4 v_lo v_hi) := by
  intro ψ
  have hψ_cd : ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞) ψ := by
    have harg : ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞)
        (fun z : Vec4 => (((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a)) :=
      ((((contDiff_coord4 2).pow 2).add ((contDiff_coord4 3).pow 2)).sub contDiff_const).div_const
        (r₁ - a)
    exact (Real.smoothTransition.contDiff (n := (r : ℕ∞))).comp harg
  let U_in : Set Vec4 := {z ∈ cylH4 v_lo v_hi | (z 2) ^ 2 + (z 3) ^ 2 < a}
  have hU_in_open : IsOpen U_in :=
    (isOpen_cylH4 v_lo v_hi).inter
      (isOpen_lt (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
        continuous_const)
  let Ua := annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hUa_open : IsOpen Ua := isOpen_annulusCylH4 v_lo v_hi (1 / 4 : ℝ)
  have hF_Ua : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => (1 - ψ z) * fN z + ψ z * fS z) Ua :=
    ((contDiffOn_const.sub hψ_cd.contDiffOn).mul (hfN.mono fun _ hz => hz.1)).add
      (hψ_cd.contDiffOn.mul hfS)
  have hF_in : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => (1 - ψ z) * fN z + ψ z * fS z) U_in := by
    refine (hfN.mono fun _ hz => hz.1).congr fun z hz => ?_
    have hle : (((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith [har])
    have hψ0 : ψ z = 0 := Real.smoothTransition.zero_of_nonpos hle
    simp [hψ0]
  intro z hz
  by_cases hlt : (z 2) ^ 2 + (z 3) ^ 2 < a
  · exact ((hF_in.contDiffAt (hU_in_open.mem_nhds ⟨hz, hlt⟩)).contDiffWithinAt)
  · have hgt : (1 / 4 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2 := by linarith
    exact ((hF_Ua.contDiffAt (hUa_open.mem_nhds ⟨hz, hgt⟩)).contDiffWithinAt)

/-- **Global Off-Hypersurface North-South `stereoTransition4` Compatibility of Vacuum Jets**:
If `J_N, J_S` are `C^3` vacuum double-null jets on `cylH4 v_lo v_hi` (`v₀ ∈ Ioo v_lo v_hi`) with
chart-compatible Stage-0 data on the equatorial overlap `annulusCylH4 v_lo v_hi (1 / 4)` and
chart-compatible single-sphere initial data at `{u = 0, v = v₀}`, then all 19 fields of `J_N` and
`stereoPullbackJetData4 J_S` coincide across `annulusCylH4 v_lo v_hi (1 / 4)`, and
`pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z = jetDoubleNullMetric4 J_N z` holds
everywhere on `{z ∈ jetDoubleNullDomain4 v_lo v_hi J_N | X² + Y² ≠ 0 ∧ stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi J_S}`. -/
theorem stereoTransition4_compat_of_vacuum_jets {v_lo v_hi v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo v_lo v_hi)
    {J_N J_S : DoubleNullJetData4}
    (hJN_3 : JetDataContDiffOn4 3 v_lo v_hi J_N)
    (hJS_3 : JetDataContDiffOn4 3 v_lo v_hi J_S)
    (hΩN_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.Ω₀ w)
    (hg22N_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.g22 w)
    (hdetN_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_N.g22 w * J_N.g33 w - (J_N.g23 w) ^ 2)
    (hΩS_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.Ω₀ w)
    (hg22S_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.g22 w)
    (hdetS_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_S.g22 w * J_S.g33 w - (J_S.g23 w) ^ 2)
    (hprojN : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_N)
    (hprojS : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_S)
    (hstage0 : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      let J' := stereoPullbackJetData4 J_S
      J_N.Ω₀ w = J'.Ω₀ w ∧ J_N.g22 w = J'.g22 w ∧
      J_N.g23 w = J'.g23 w ∧ J_N.g33 w = J'.g33 w)
    (hinit : ∀ w ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ), w 0 = 0 → w 1 = v₀ →
      let J' := stereoPullbackJetData4 J_S
      J_N.b12 w = J'.b12 w ∧ J_N.b13 w = J'.b13 w ∧
      J_N.k22 w = J'.k22 w ∧ J_N.k23 w = J'.k23 w ∧ J_N.k33 w = J'.k33 w ∧
      J_N.w1 w = J'.w1 w ∧
      J_N.h22 w = J'.h22 w ∧ J_N.h23 w = J'.h23 w ∧
      J_N.w2 w = J'.w2 w)
    (hRicN : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_N) w μ ν = 0)
    (hRicS : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_S) w μ ν = 0)
    (hdRicN : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_N) u μ ν) w = 0)
    (hdRicS : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_S) u μ ν) w = 0) :
    JetDataEqOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J_N (stereoPullbackJetData4 J_S) ∧
    (∀ z ∈ jetDoubleNullDomain4 v_lo v_hi J_N,
      (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi J_S →
      pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) z =
        jetDoubleNullMetric4 J_N z) := by
  let J' := stereoPullbackJetData4 J_S
  have hproj' : JetDataProjInvOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J' := by
    intro w hw
    have hSw := (stereoTransition4_mem_cylH4_of_annulus hw).1
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
      hprojS (stereoTransition4 w) hSw
    have hp : stereoTransition4 (projH4 w) = projH4 (stereoTransition4 w) :=
      (projH4_stereoTransition4 w).symm
    have hjac : stereoJac22 (projH4 w) = stereoJac22 w ∧
        stereoJac23 (projH4 w) = stereoJac23 w ∧
        stereoJac33 (projH4 w) = stereoJac33 w ∧
        stereoInvJac22 (projH4 w) = stereoInvJac22 w ∧
        stereoInvJac23 (projH4 w) = stereoInvJac23 w ∧
        stereoInvJac33 (projH4 w) = stereoInvJac33 w := by
      simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
    obtain ⟨jm22, jm23, jm33, jn22, jn23, jn33⟩ := hjac
    simp only [J', stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
      stereoPullVec2, stereoPullVec3, hp, jm22, jm23, jm33, jn22, jn23, jn33,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
    trivial
  obtain ⟨hS_b12, hS_b13, hS_k22, hS_k23, hS_k33, hS_w1, hS_b22, hS_b23,
    hS_h22, hS_h23, hS_h33, hS_w2, hS_b32, hS_b33, hS_tau3⟩ :=
    contDiffOn_stereoPullback_fields hJS_3
  have heq_ann : JetDataEqOn4 (annulusCylH4 v_lo v_hi (1 / 4 : ℝ)) J_N J' := by
    intro z₀ hz₀
    set ρ₀ := (z₀ 2) ^ 2 + (z₀ 3) ^ 2
    have hρ₀_gt : (1 / 4 : ℝ) < ρ₀ := hz₀.2
    let a : ℝ := (1 / 4 : ℝ) + (ρ₀ - 1 / 4) / 3
    let r₁ : ℝ := (1 / 4 : ℝ) + 2 * (ρ₀ - 1 / 4) / 3
    have ha : (1 / 4 : ℝ) < a := by dsimp [a]; linarith
    have har : a < r₁ := by dsimp [a, r₁]; linarith
    have hr₁_lt : r₁ < ρ₀ := by dsimp [r₁]; linarith
    let ψ : Vec4 → ℝ := fun z =>
      Real.smoothTransition ((((z 2) ^ 2 + (z 3) ^ 2) - a) / (r₁ - a))
    have hψ_proj : ∀ z : Vec4, ψ (projH4 z) = ψ z := fun z => by simp [ψ]
    let J_tilde : DoubleNullJetData4 :=
      { Ω₀   := J_N.Ω₀
        g22  := J_N.g22
        g23  := J_N.g23
        g33  := J_N.g33
        b12  := fun z => (1 - ψ z) * J_N.b12 z + ψ z * J'.b12 z
        b13  := fun z => (1 - ψ z) * J_N.b13 z + ψ z * J'.b13 z
        k22  := fun z => (1 - ψ z) * J_N.k22 z + ψ z * J'.k22 z
        k23  := fun z => (1 - ψ z) * J_N.k23 z + ψ z * J'.k23 z
        k33  := fun z => (1 - ψ z) * J_N.k33 z + ψ z * J'.k33 z
        w1   := fun z => (1 - ψ z) * J_N.w1 z + ψ z * J'.w1 z
        b22  := fun z => (1 - ψ z) * J_N.b22 z + ψ z * J'.b22 z
        b23  := fun z => (1 - ψ z) * J_N.b23 z + ψ z * J'.b23 z
        h22  := fun z => (1 - ψ z) * J_N.h22 z + ψ z * J'.h22 z
        h23  := fun z => (1 - ψ z) * J_N.h23 z + ψ z * J'.h23 z
        h33  := fun z => (1 - ψ z) * J_N.h33 z + ψ z * J'.h33 z
        w2   := fun z => (1 - ψ z) * J_N.w2 z + ψ z * J'.w2 z
        b32  := fun z => (1 - ψ z) * J_N.b32 z + ψ z * J'.b32 z
        b33  := fun z => (1 - ψ z) * J_N.b33 z + ψ z * J'.b33 z
        tau3 := fun z => (1 - ψ z) * J_N.tau3 z + ψ z * J'.tau3 z }
    have hJt_3 : JetDataContDiffOn4 3 v_lo v_hi J_tilde :=
      ⟨hJN_3.hΩ₀, hJN_3.hg22, hJN_3.hg23, hJN_3.hg33,
       contDiffOn_radialBlend ha har hJN_3.hb12 hS_b12,
       contDiffOn_radialBlend ha har hJN_3.hb13 hS_b13,
       contDiffOn_radialBlend ha har hJN_3.hk22 hS_k22,
       contDiffOn_radialBlend ha har hJN_3.hk23 hS_k23,
       contDiffOn_radialBlend ha har hJN_3.hk33 hS_k33,
       contDiffOn_radialBlend ha har hJN_3.hw1 hS_w1,
       contDiffOn_radialBlend ha har hJN_3.hb22 hS_b22,
       contDiffOn_radialBlend ha har hJN_3.hb23 hS_b23,
       contDiffOn_radialBlend ha har hJN_3.hh22 hS_h22,
       contDiffOn_radialBlend ha har hJN_3.hh23 hS_h23,
       contDiffOn_radialBlend ha har hJN_3.hh33 hS_h33,
       contDiffOn_radialBlend ha har hJN_3.hw2 hS_w2,
       contDiffOn_radialBlend ha har hJN_3.hb32 hS_b32,
       contDiffOn_radialBlend ha har hJN_3.hb33 hS_b33,
       contDiffOn_radialBlend ha har hJN_3.htau3 hS_tau3⟩
    let W : Set Vec4 := annulusCylH4 v_lo v_hi r₁
    have hW_open : IsOpen W := isOpen_annulusCylH4 v_lo v_hi r₁
    have hW_sub : W ⊆ cylH4 v_lo v_hi := fun _ hw => hw.1
    have hW_ann : W ⊆ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
      fun _ hw => ⟨hw.1, by linarith [hw.2, ha, har]⟩
    have hW_proj : ∀ u ∈ W, projH4 u ∈ W :=
      fun u hu => ⟨projH4_mem_cylH4.mpr hu.1, by simpa using hu.2⟩
    have hW_ray : ∀ z ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, rayToZ4 v₀ s z ∈ W :=
      fun z hz s hs => ⟨rayToZ4_mem_cylH4 hv₀ hs hz.1, by simpa [rayToZ4_eq_mkVec4] using hz.2⟩
    have hψ_one : ∀ w ∈ W, ψ w = 1 := by
      intro w hw
      apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by linarith [har])]
      linarith [hw.2]
    have hJt_eq_J' : JetDataEqOn4 W J_tilde J' := by
      intro w hw
      obtain ⟨hs1, hs2, hs3, hs4⟩ : J_N.Ω₀ w = J'.Ω₀ w ∧ J_N.g22 w = J'.g22 w ∧
          J_N.g23 w = J'.g23 w ∧ J_N.g33 w = J'.g33 w := hstage0 w (hW_ann hw)
      have h1 := hψ_one w hw
      simp [J_tilde, h1, hs1, hs2, hs3, hs4]
    have hmet_Jt : ∀ u ∈ W,
        jetDoubleNullMetric4 J_tilde u =
          pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) u := by
      intro u hu
      have hne : (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 := ne_of_gt (by linarith [hu.2, ha, har])
      exact (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj hJt_eq_J' u hu).trans
        (pullback_stereoTransition4_jetDoubleNullMetric4_eq J_S hne).symm
    -- Transfer `Ric = 0` and `∂_u Ric = 0` to `J_tilde` on `{w ∈ W | w 0 = 0}`:
    let U_S := jetDoubleNullDomain4 v_lo v_hi J_S
    have hUS_open : IsOpen U_S := isOpen_jetDoubleNullDomain4 hJS_3
    let U_t := W ∩ jetDoubleNullDomain4 v_lo v_hi J_tilde ∩
      (stereoTransition4 ⁻¹' U_S)
    have hUt_open : IsOpen U_t := by
      have h1 : IsOpen (W ∩ jetDoubleNullDomain4 v_lo v_hi J_tilde) :=
        hW_open.inter (isOpen_jetDoubleNullDomain4 hJt_3)
      have hcont_S : ContinuousOn stereoTransition4 W :=
        (contDiffOn_stereoTransition4 (r := 0)).continuousOn.mono
          fun u hu => ne_of_gt (by linarith [hu.2, ha, har])
      exact (hcont_S.mono inter_subset_left).isOpen_inter_preimage h1 hUS_open
    have hΩt_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_tilde.Ω₀ w := hΩN_pos
    have hg22t_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_tilde.g22 w := hg22N_pos
    have hdett_pos : ∀ w ∈ cylH4 v_lo v_hi,
        0 < J_tilde.g22 w * J_tilde.g33 w - (J_tilde.g23 w) ^ 2 := hdetN_pos
    have hcurv_Jt : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
        ricci4 (jetDoubleNullMetric4 J_tilde) w μ ν = 0 ∧
        pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_tilde) u μ ν) w = 0 := by
      intro w hw hw0 μ ν
      have hwc := hW_sub hw
      have hw_Sw : stereoTransition4 w ∈ cylH4 v_lo v_hi :=
        (stereoTransition4_mem_cylH4_of_annulus (hW_ann hw)).1
      have hw_Sw0 : (stereoTransition4 w) 0 = 0 := by simp [stereoTransition4, hw0]
      have hw_Ut : w ∈ U_t :=
        ⟨⟨hw, mem_jetDoubleNullDomain4_of_zero hwc hw0 (hg22t_pos w hwc) (hdett_pos w hwc)⟩,
         mem_jetDoubleNullDomain4_of_zero hw_Sw hw_Sw0
           (hg22S_pos _ hw_Sw) (hdetS_pos _ hw_Sw)⟩
      exact ricci4_and_pderiv4_zero_of_pullback_on_H hUt_open hUS_open
        (fun y hy => hy.2)
        (contDiffOn_stereoTransition4.mono
          fun y hy => ne_of_gt (by linarith [hy.1.1.2, ha, har]))
        (fun y hy => by
          have hne : (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [hy.1.1.2, ha, har])
          rw [det_jacobianMat4_stereoTransition4 hne]
          exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 2 hne)))
        stereoTransition4_shift_basis0
        (fun y hy t ht => by
          have hne1 : ((y + t • basisVec4 0) 2) ^ 2 + ((y + t • basisVec4 0) 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [ht.1.1.2, ha, har])
          have hne2 : (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 :=
            ne_of_gt (by linarith [hy.1.1.2, ha, har])
          rw [jacobianMat4_stereoTransition4 hne1, jacobianMat4_stereoTransition4 hne2]
          simp [basisVec4_apply])
        (fun y _ hy0 => by simp [stereoTransition4, hy0])
        (fun p q => (contDiffOn_jetDoubleNullMetric4 hJS_3 p q).mono fun _ hu => hu.1)
        (fun p q => (contDiffOn_jetDoubleNullMetric4 hJt_3 p q).mono fun _ hu => hu.1.2.1)
        (fun z hz => (isLorentzian_jetDoubleNullMetric4 hΩS_pos z hz).isSymm)
        (fun _ hz => det_jetDoubleNullMetric4_ne_zero hΩS_pos hz)
        (fun _ hy => det_jetDoubleNullMetric4_ne_zero hΩt_pos hy.1.2)
        (fun y hy => hmet_Jt y hy.1.1)
        (fun z hz hz0 p q => hRicS z hz.1 hz0 p q)
        (fun z hz hz0 p q => hdRicS z hz.1 hz0 p q)
        hw_Ut hw0 μ ν
    have hproj_Jt : JetDataProjInvOn4 W J_tilde := by
      intro w hw
      obtain ⟨h1, h2, h3, h4, _⟩ := hprojN w (hW_sub hw)
      obtain ⟨_, _, _, _, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19⟩ :=
        hproj' w (hW_ann hw)
      have h1w := hψ_one w hw
      have h1p := hψ_one (projH4 w) (hW_proj w hw)
      simp only [J_tilde, h1w, h1p, sub_self, zero_mul, one_mul, zero_add]
      exact ⟨h1, h2, h3, h4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16,
        p17, p18, p19⟩
    have heq_W : JetDataEqOn4 W J_N J_tilde :=
      unique_doubleNullJet_on_ray_open hW_open hW_sub hW_proj hW_ray
        hJN_3 hJt_3 hΩN_pos hg22N_pos hdetN_pos hΩt_pos hg22t_pos hdett_pos
        (fun w hw => hprojN w (hW_sub hw)) hproj_Jt
        (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
        (fun w hw hw0 hw1 => by
          have h1 := hψ_one w hw
          simp only [J_tilde, h1, sub_self, zero_mul, one_mul, zero_add]
          exact hinit w (hW_ann hw) hw0 hw1)
        (fun w hw hw0 μ ν => hRicN w (hW_sub hw) hw0 μ ν)
        (fun w hw hw0 μ ν => (hcurv_Jt w hw hw0 μ ν).1)
        (fun w hw hw0 μ ν => hdRicN w (hW_sub hw) hw0 μ ν)
        (fun w hw hw0 μ ν => (hcurv_Jt w hw hw0 μ ν).2)
    have hz₀_W : z₀ ∈ W := ⟨hz₀.1, hr₁_lt⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
      heq_W z₀ hz₀_W
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
      hJt_eq_J' z₀ hz₀_W
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4,
      a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10,
      a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14, a15.trans b15, a16.trans b16,
      a17.trans b17, a18.trans b18, a19.trans b19⟩
  refine ⟨heq_ann, fun z hz_N hne hz_S => ?_⟩
  have hz_ann : z ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
    mem_annulusCylH4_of_stereoTransition4_mem hz_N.1 hne hz_S.1
  have hann_proj : ∀ u ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ),
      projH4 u ∈ annulusCylH4 v_lo v_hi (1 / 4 : ℝ) :=
    fun u hu => ⟨projH4_mem_cylH4.mpr hu.1, by simpa using hu.2⟩
  exact (pullback_stereoTransition4_jetDoubleNullMetric4_eq J_S hne).trans
    (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hann_proj heq_ann z hz_ann).symm

/-- Packages a two-chart pair `J : Bool → DoubleNullJetData4` of `C^k` (`k ≥ 1`) vacuum double-null
jets on `cylH4 v_lo v_hi` (`v_lo < v₁ < v₃ < v_hi`) satisfying `stereoTransition4` compatibility
and `halfTurnPolar4` invariance into `CharacteristicVacuumBridge4 k v₁ v₃`. -/
theorem characteristicVacuumBridge4_of_vacuum_jets {k : ℕ} {v_lo v₁ v₃ v_hi : ℝ}
    (hv_lo : v_lo < v₁) (hv₁₃ : v₁ < v₃) (hv_hi : v₃ < v_hi)
    {J : Bool → DoubleNullJetData4}
    (hJ_k : ∀ b : Bool, JetDataContDiffOn4 k v_lo v_hi (J b))
    (hΩ_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J b).Ω₀ w)
    (hg22_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi, 0 < (J b).g22 w)
    (hdet_pos : ∀ (b : Bool), ∀ w ∈ cylH4 v_lo v_hi,
      0 < (J b).g22 w * (J b).g33 w - ((J b).g23 w) ^ 2)
    (htrans : ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J true),
      (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
      stereoTransition4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J false) →
      pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 (J false)) z =
        jetDoubleNullMetric4 (J true) z)
    (hhalf : ∀ (b : Bool), ∀ z ∈ jetDoubleNullDomain4 v_lo v_hi (J b),
      halfTurnPolar4 z ∈ jetDoubleNullDomain4 v_lo v_hi (J b) ∧
      pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 (J b)) z =
        jetDoubleNullMetric4 (J b) z)
    (hRic : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 (J b)) z μ ν = 0)
    (hcov : ∀ (b : Bool), ∀ z ∈ cylH4 v_lo v_hi, z 0 = 0 →
      ∀ α μ ν : Fin 4, covDerivRicci4 (jetDoubleNullMetric4 (J b)) z α μ ν = 0) :
    CharacteristicVacuumBridge4 k v₁ v₃
      (fun b => jetDoubleNullMetric4 (J b))
      (fun b => jetDoubleNullDomain4 v_lo v_hi (J b)) where
  lt_ends := hv₁₃
  isOpen_domain b := isOpen_jetDoubleNullDomain4 (hJ_k b)
  contains_chart b z hz := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    have hzc : z ∈ cylH4 v_lo v_hi := ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩
    exact mem_jetDoubleNullDomain4_of_zero hzc hz0 (hg22_pos b z hzc) (hdet_pos b z hzc)
  contDiff b μ ν :=
    (contDiffOn_jetDoubleNullMetric4 (hJ_k b) μ ν).mono fun _ hz => hz.1
  lorentzian b z hz := signature_of_legacy (isLorentzian_jetDoubleNullMetric4 (hΩ_pos b) z hz)
  double_null_u b z hz := by
    have hΩ : jetOmega4 (J b) z ≠ 0 :=
      ne_of_gt (mul_pos (hΩ_pos b (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _))
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · exact (doubleNullMetric4_double_null_u (β2 := jetBeta2 (J b)) (β3 := jetBeta3 (J b))
        (γ22 := jetGamma22 (J b)) (γ23 := jetGamma23 (J b)) (γ33 := jetGamma33 (J b)) hΩ).2.2.2
    · unfold jetDoubleNullMetric4
      rw [inv_doubleNullMetric4 hΩ hz.2.2.ne']
      rfl
  double_null_on_H b z _ hz0 := by
    have hb2 : jetBeta2 (J b) z = 0 := by simp [jetBeta2, hz0]
    have hb3 : jetBeta3 (J b) z = 0 := by simp [jetBeta3, hz0]
    exact doubleNullMetric4_double_null_on_H hb2 hb3
  transition_compat := htrans
  halfTurn_invariant := hhalf
  ricci_zero_on_H b z hz μ ν := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    exact hRic b z ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩ hz0 μ ν
  covDerivRicci_zero_on_H b z hz α μ ν := by
    obtain ⟨hz0, ⟨hv1, hv3⟩, hρ⟩ := hz
    exact hcov b z ⟨⟨lt_of_lt_of_le hv_lo hv1, lt_of_le_of_lt hv3 hv_hi⟩, hρ⟩ hz0 α μ ν

/-! #### 3.4 Exact 4D Spacetime Metric Two-Jet (`iteratedFDeriv ℝ j`, `j ≤ 2`) Collar Matching -/

private lemma coord0_cube_factor_mul {F₁ F₀ dF G₁ G₀ dG : Vec4 → ℝ} {Ω : Set Vec4}
    (hdF : ContDiffOn ℝ 2 dF Ω) (hdG : ContDiffOn ℝ 2 dG Ω)
    (hG₁ : ContDiffOn ℝ 2 G₁ Ω) (hF₀ : ContDiffOn ℝ 2 F₀ Ω)
    (hF : ∀ w ∈ Ω, F₁ w - F₀ w = (w 0) ^ 3 * dF w)
    (hG : ∀ w ∈ Ω, G₁ w - G₀ w = (w 0) ^ 3 * dG w) :
    ∃ R : Vec4 → ℝ, ContDiffOn ℝ 2 R Ω ∧
      ∀ w ∈ Ω, F₁ w * G₁ w - F₀ w * G₀ w = (w 0) ^ 3 * R w :=
  ⟨fun w => dF w * G₁ w + F₀ w * dG w,
   (hdF.mul hG₁).add (hF₀.mul hdG),
   fun w hw => by
     have h1 : F₁ w = F₀ w + (w 0) ^ 3 * dF w := by linarith [hF w hw]
     have h2 : G₁ w = G₀ w + (w 0) ^ 3 * dG w := by linarith [hG w hw]
     calc F₁ w * G₁ w - F₀ w * G₀ w
         = (F₁ w - F₀ w) * G₁ w + F₀ w * (G₁ w - G₀ w) := by ring
       _ = (w 0) ^ 3 * (dF w * G₁ w + F₀ w * dG w) := by rw [hF w hw, hG w hw]; ring⟩

/-- Truncating `J` to `J.toStage6` alters `jetDoubleNullMetric4` only at order `O(u³)`, so all
4D spacetime Fréchet derivatives `iteratedFDeriv ℝ j` (`j ≤ 2`) along `{z 0 = 0}` coincide. -/
lemma iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq {v_lo v_hi : ℝ}
    {J : DoubleNullJetData4} (hJ : JetDataContDiffOn4 2 v_lo v_hi J)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    {j : ℕ} (hj : j ≤ 2) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J w μ ν) z =
      iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J.toStage6 w μ ν) z := by
  let Ω := cylH4 v_lo v_hi
  have hΩ_open : IsOpen Ω := isOpen_cylH4 v_lo v_hi
  have hJ6 : JetDataContDiffOn4 2 v_lo v_hi J.toStage6 :=
    ⟨hJ.hΩ₀, hJ.hg22, hJ.hg23, hJ.hg33, hJ.hb12, hJ.hb13, hJ.hk22, hJ.hk23, hJ.hk33,
     hJ.hw1, hJ.hb22, hJ.hb23, hJ.hh22, hJ.hh23, hJ.hh33, hJ.hw2,
     contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have cdp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 (fun w => f (projH4 w)) Ω :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  let hu : ContDiffOn ℝ 2 (fun w : Vec4 => (w 0 : ℝ)) Ω := contDiffOn_coord4 0 Ω
  let dγ22 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g22 (projH4 w)
  let dγ23 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g23 (projH4 w)
  let dγ33 : Vec4 → ℝ := fun w => (1 / 12 : ℝ) * J.tau3 (projH4 w) * J.g33 (projH4 w)
  let dβ2  : Vec4 → ℝ := fun w => (1 / 6 : ℝ) * J.b32 (projH4 w)
  let dβ3  : Vec4 → ℝ := fun w => (1 / 6 : ℝ) * J.b33 (projH4 w)
  have hdγ22 : ContDiffOn ℝ 2 dγ22 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg22)
  have hdγ23 : ContDiffOn ℝ 2 dγ23 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg23)
  have hdγ33 : ContDiffOn ℝ 2 dγ33 Ω := (contDiffOn_const.mul (cdp hJ.htau3)).mul (cdp hJ.hg33)
  have hdβ2  : ContDiffOn ℝ 2 dβ2 Ω  := contDiffOn_const.mul (cdp hJ.hb32)
  have hdβ3  : ContDiffOn ℝ 2 dβ3 Ω  := contDiffOn_const.mul (cdp hJ.hb33)
  have hγ22_1 : ContDiffOn ℝ 2 (jetGamma22 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 2 2
  have hγ23_1 : ContDiffOn ℝ 2 (jetGamma23 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 2 3
  have hγ33_1 : ContDiffOn ℝ 2 (jetGamma33 J) Ω := contDiffOn_jetDoubleNullMetric4 hJ 3 3
  have hγ22_0 : ContDiffOn ℝ 2 (jetGamma22 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 2 2
  have hγ23_0 : ContDiffOn ℝ 2 (jetGamma23 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 2 3
  have hγ33_0 : ContDiffOn ℝ 2 (jetGamma33 J.toStage6) Ω := contDiffOn_jetDoubleNullMetric4 hJ6 3 3
  have hβ2_1 : ContDiffOn ℝ 2 (jetBeta2 J) Ω :=
    ((hu.mul (cdp hJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (cdp hJ.hb32))
  have hβ3_1 : ContDiffOn ℝ 2 (jetBeta3 J) Ω :=
    ((hu.mul (cdp hJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (cdp hJ.hb33))
  have hβ2_0 : ContDiffOn ℝ 2 (jetBeta2 J.toStage6) Ω :=
    ((hu.mul (cdp hJ.hb12)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul contDiffOn_const)
  have hβ3_0 : ContDiffOn ℝ 2 (jetBeta3 J.toStage6) Ω :=
    ((hu.mul (cdp hJ.hb13)).add ((contDiffOn_const.mul (hu.pow 2)).mul (cdp hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul contDiffOn_const)
  have hsub_γ22 : ∀ w ∈ Ω, jetGamma22 J w - jetGamma22 J.toStage6 w = (w 0) ^ 3 * dγ22 w := by
    intro w _; simp [jetGamma22, DoubleNullJetData4.toStage6, dγ22]; ring
  have hsub_γ23 : ∀ w ∈ Ω, jetGamma23 J w - jetGamma23 J.toStage6 w = (w 0) ^ 3 * dγ23 w := by
    intro w _; simp [jetGamma23, DoubleNullJetData4.toStage6, dγ23]; ring
  have hsub_γ33 : ∀ w ∈ Ω, jetGamma33 J w - jetGamma33 J.toStage6 w = (w 0) ^ 3 * dγ33 w := by
    intro w _; simp [jetGamma33, DoubleNullJetData4.toStage6, dγ33]; ring
  have hsub_β2 : ∀ w ∈ Ω, jetBeta2 J w - jetBeta2 J.toStage6 w = (w 0) ^ 3 * dβ2 w := by
    intro w _; simp [jetBeta2, DoubleNullJetData4.toStage6, dβ2]; ring
  have hsub_β3 : ∀ w ∈ Ω, jetBeta3 J w - jetBeta3 J.toStage6 w = (w 0) ^ 3 * dβ3 w := by
    intro w _; simp [jetBeta3, DoubleNullJetData4.toStage6, dβ3]; ring
  obtain ⟨R22_2, hR22_2_cd, hR22_2⟩ :=
    coord0_cube_factor_mul hdγ22 hdβ2 hβ2_1 hγ22_0 hsub_γ22 hsub_β2
  obtain ⟨R23_3, hR23_3_cd, hR23_3⟩ :=
    coord0_cube_factor_mul hdγ23 hdβ3 hβ3_1 hγ23_0 hsub_γ23 hsub_β3
  obtain ⟨R23_2, hR23_2_cd, hR23_2⟩ :=
    coord0_cube_factor_mul hdγ23 hdβ2 hβ2_1 hγ23_0 hsub_γ23 hsub_β2
  obtain ⟨R33_3, hR33_3_cd, hR33_3⟩ :=
    coord0_cube_factor_mul hdγ33 hdβ3 hβ3_1 hγ33_0 hsub_γ33 hsub_β3
  obtain ⟨R_t1, hRt1_cd, hRt1⟩ :=
    coord0_cube_factor_mul hR22_2_cd hdβ2 hβ2_1 (hγ22_0.mul hβ2_0) hR22_2 hsub_β2
  obtain ⟨R_t2, hRt2_cd, hRt2⟩ :=
    coord0_cube_factor_mul hR23_2_cd hdβ3 hβ3_1 (hγ23_0.mul hβ2_0) hR23_2 hsub_β3
  obtain ⟨R_t3, hRt3_cd, hRt3⟩ :=
    coord0_cube_factor_mul hR33_3_cd hdβ3 hβ3_1 (hγ33_0.mul hβ3_0) hR33_3 hsub_β3
  have hFactor : ∃ Rem : Vec4 → ℝ, ContDiffOn ℝ 2 Rem Ω ∧
      ∀ w ∈ Ω, jetDoubleNullMetric4 J w μ ν - jetDoubleNullMetric4 J.toStage6 w μ ν =
        (w 0) ^ 3 * Rem w := by
    fin_cases μ <;> fin_cases ν <;>
      simp only [jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun w _ => by
        simp [jetOmega4, DoubleNullJetData4.toStage6]⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun w _ => by
        simp [jetOmega4, DoubleNullJetData4.toStage6]⟩
    · refine ⟨fun w => R_t1 w + 2 * R_t2 w + R_t3 w,
        ((hRt1_cd.add (contDiffOn_const.mul hRt2_cd)).add hRt3_cd),
        fun w hw => ?_⟩
      have e1 := hRt1 w hw
      have e2 := hRt2 w hw
      have e3 := hRt3 w hw
      linear_combination e1 + 2 * e2 + e3
    · refine ⟨fun w => -(R22_2 w + R23_3 w), (hR22_2_cd.add hR23_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR22_2 w hw) - (hR23_3 w hw)
    · refine ⟨fun w => -(R23_2 w + R33_3 w), (hR23_2_cd.add hR33_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR23_2 w hw) - (hR33_3 w hw)
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · refine ⟨fun w => -(R22_2 w + R23_3 w), (hR22_2_cd.add hR23_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR22_2 w hw) - (hR23_3 w hw)
    · exact ⟨dγ22, hdγ22, hsub_γ22⟩
    · exact ⟨dγ23, hdγ23, hsub_γ23⟩
    · exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩
    · refine ⟨fun w => -(R23_2 w + R33_3 w), (hR23_2_cd.add hR33_3_cd).neg, fun w hw => ?_⟩
      linear_combination -(hR23_2 w hw) - (hR33_3 w hw)
    · exact ⟨dγ23, hdγ23, hsub_γ23⟩
    · exact ⟨dγ33, hdγ33, hsub_γ33⟩
  obtain ⟨Rem, hRem_cd, hRem_eq⟩ := hFactor
  exact iteratedFDeriv_eq_of_sub_coord0_cube hΩ_open
    (contDiffOn_jetDoubleNullMetric4 hJ μ ν)
    (contDiffOn_jetDoubleNullMetric4 hJ6 μ ν)
    hRem_cd hRem_eq hz hz0 hj

/-- Agreement of the 16 two-jet (`toStage6`) fields on a `projH4`-closed open set `W` implies
equality of `iteratedFDeriv ℝ j` (`j ≤ 2`) of `jetDoubleNullMetric4 J₁` and
`jetDoubleNullMetric4 J₂` along `{z ∈ W | z 0 = 0}`. -/
lemma iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open {v_lo v_hi : ℝ}
    {W : Set Vec4} (hW_open : IsOpen W) (hW_sub : W ⊆ cylH4 v_lo v_hi)
    (hW_proj : ∀ u ∈ W, projH4 u ∈ W)
    {J₁ J₂ : DoubleNullJetData4}
    (hJ₁ : JetDataContDiffOn4 2 v_lo v_hi J₁)
    (hJ₂ : JetDataContDiffOn4 2 v_lo v_hi J₂)
    (heq6 : JetDataEqOnStage6_4 W J₁ J₂)
    {z : Vec4} (hz : z ∈ W) (hz0 : z 0 = 0)
    {j : ℕ} (hj : j ≤ 2) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J₁ w μ ν) z =
      iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J₂ w μ ν) z := by
  have hmet6 : ∀ u ∈ W,
      jetDoubleNullMetric4 J₁.toStage6 u = jetDoubleNullMetric4 J₂.toStage6 u :=
    jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hW_proj fun w hw => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := heq6 w hw
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, rfl, rfl, rfl⟩
  have hev : (fun w => jetDoubleNullMetric4 J₁.toStage6 w μ ν) =ᶠ[𝓝 z]
      fun w => jetDoubleNullMetric4 J₂.toStage6 w μ ν := by
    filter_upwards [hW_open.mem_nhds hz] with u hu using congr_fun (congr_fun (hmet6 u hu) μ) ν
  rw [iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq hJ₁ (hW_sub hz) hz0 hj μ ν,
    (hev.iteratedFDeriv ℝ j).self_of_nhds,
    ← iteratedFDeriv_jetDoubleNullMetric4_toStage6_eq hJ₂ (hW_sub hz) hz0 hj μ ν]

private lemma pderiv4_coord0_pow_step (m : ℕ) {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {Rem : Vec4 → ℝ} (hRem : ContDiffOn ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) Rem Ω)
    {F : Vec4 → ℝ} (hF : ∀ w ∈ Ω, F w = (w 0) ^ (m + 2) * Rem w) (μ : Fin 4) :
    ∃ G : Vec4 → ℝ,
      ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω ∧
      ∀ w ∈ Ω, pderiv4 μ F w = (w 0) ^ (m + 1) * G w := by
  let G : Vec4 → ℝ := fun w =>
    (if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) + w 0 * pderiv4 μ Rem w
  have hp : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (pderiv4 μ Rem) Ω :=
    contDiffOn_pderiv4_of_open m μ hΩ hRem
  have h1 : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞)
      (fun w : Vec4 => if μ = 0 then ((m + 2 : ℝ) * Rem w) else 0) Ω := by
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      exact contDiffOn_const.mul
        (hRem.of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (Nat.le_succ m))))
    · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
  have hG_cd : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) G Ω :=
    h1.add ((contDiff_coord4 0).contDiffOn.mul hp)
  refine ⟨G, hG_cd, fun w hw => ?_⟩
  have hev : F =ᶠ[𝓝 w] fun u : Vec4 => (u 0) ^ (m + 2) * Rem u := by
    filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
  rw [pderiv4_eq_of_eventuallyEq hev μ]
  have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 0) ^ (m + 2)) w :=
    (differentiableAt_coord4 0 w).pow (m + 2)
  have hd_rem : DifferentiableAt ℝ Rem w :=
    (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hp0 : pderiv4 μ (fun u : Vec4 => (u 0) ^ (m + 2)) w =
      if μ = 0 then ((m + 2 : ℝ) * (w 0) ^ (m + 1)) else 0 := by
    refine pderiv4_eq_of_hasDerivAt hd_pow ?_
    have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 0) ^ (m + 2)) =
        fun t : ℝ => (w 0 + t * (if μ = 0 then 1 else 0)) ^ (m + 2) := by
      ext t; fin_cases μ <;> simp [basisVec4_apply]
    rw [hsh]
    split_ifs with hμ
    · have hlin : HasDerivAt (fun t : ℝ => w 0 + t * 1) 1 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 0)).congr_deriv (by ring)
      exact (hlin.pow (m + 2)).congr_deriv (by push_cast; ring)
    · simp only [mul_zero, add_zero]
      exact hasDerivAt_const (0 : ℝ) ((w 0) ^ (m + 2))
  rw [pderiv4_mul hd_pow hd_rem μ, hp0]
  dsimp only [G]
  split_ifs <;> ring

/-- If `h₁ w p q - h₂ w p q = (w 0)^4 * Rem p q w` on an open set `Ω` with `Rem p q` of class `C^3`
on `Ω` and `h₁, h₂` of class `C^3` on `Ω`, then `MetricJet3EqAt4 h₁ h₂ z` holds at every `z ∈ Ω`
with `z 0 = 0`. -/
lemma metricJet3EqAt4_of_sub_coord0_pow4 {h₁ h₂ : Sym2Field4}
    {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) Ω)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) Ω)
    (hRem : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hsub : ∀ p q : Fin 4, ∀ w ∈ Ω, h₁ w p q - h₂ w p q = (w 0) ^ 4 * Rem p q w)
    {z : Vec4} (hz : z ∈ Ω) (hz0 : z 0 = 0) :
    MetricJet3EqAt4 h₁ h₂ z := by
  have h0 : h₁ z = h₂ z := by
    ext p q
    have h := hsub p q z hz
    rw [hz0] at h; linarith
  have h1 : ∀ c p q : Fin 4,
      pderiv4 c (fun w => h₁ w p q) z = pderiv4 c (fun w => h₂ w p q) z := by
    intro c p q
    obtain ⟨G1, _, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    have hd1 : DifferentiableAt ℝ (fun w => h₁ w p q) z :=
      ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun w => h₂ w p q) z :=
      ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hv := hG1 z hz
    rw [pderiv4_sub hd1 hd2 c] at hv
    simp [hz0] at hv
    linarith
  have h2 : ∀ b c p q : Fin 4,
      pderiv4 b (pderiv4 c (fun w => h₁ w p q)) z =
        pderiv4 b (pderiv4 c (fun w => h₂ w p q)) z := by
    intro b c p q
    obtain ⟨G1, hG1_cd, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    obtain ⟨G2, _, hG2⟩ := pderiv4_coord0_pow_step 1 hΩ hG1_cd hG1 b
    have hev : pderiv4 c (fun w => h₁ w p q - h₂ w p q) =ᶠ[𝓝 z]
        fun w => pderiv4 c (fun u => h₁ u p q) w - pderiv4 c (fun u => h₂ u p q) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact pderiv4_sub
        (((hc₁ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num))
        (((hc₂ p q).contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)) c
    have hd1 : DifferentiableAt ℝ (pderiv4 c (fun u => h₁ u p q)) z :=
      (contDiffAt_pderiv4 (n := 1) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (pderiv4 c (fun u => h₂ u p q)) z :=
      (contDiffAt_pderiv4 (n := 1) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hv := hG2 z hz
    rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_sub hd1 hd2 b] at hv
    simp [hz0] at hv
    linarith
  have h3 : ∀ a b c p q : Fin 4,
      pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₁ w p q))) z =
        pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₂ w p q))) z := by
    intro a b c p q
    obtain ⟨G1, hG1_cd, hG1⟩ := pderiv4_coord0_pow_step 2 hΩ (hRem p q) (hsub p q) c
    obtain ⟨G2, hG2_cd, hG2⟩ := pderiv4_coord0_pow_step 1 hΩ hG1_cd hG1 b
    obtain ⟨G3, _, hG3⟩ := pderiv4_coord0_pow_step 0 hΩ hG2_cd hG2 a
    have hev2 : pderiv4 b (pderiv4 c (fun w => h₁ w p q - h₂ w p q)) =ᶠ[𝓝 z]
        fun w => pderiv4 b (pderiv4 c (fun u => h₁ u p q)) w -
          pderiv4 b (pderiv4 c (fun u => h₂ u p q)) w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      have hev1 : pderiv4 c (fun u => h₁ u p q - h₂ u p q) =ᶠ[𝓝 w]
          fun u => pderiv4 c (fun y => h₁ y p q) u - pderiv4 c (fun y => h₂ y p q) u := by
        filter_upwards [hΩ.mem_nhds hw] with u hu
        exact pderiv4_sub
          (((hc₁ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num))
          (((hc₂ p q).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by norm_num)) c
      rw [pderiv4_eq_of_eventuallyEq hev1 b]
      exact pderiv4_sub
        ((contDiffAt_pderiv4 (n := 1) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero)
        ((contDiffAt_pderiv4 (n := 1) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hw))
          (by norm_num)).differentiableAt one_ne_zero) b
    have hd1 : DifferentiableAt ℝ (pderiv4 b (pderiv4 c (fun u => h₁ u p q))) z :=
      (contDiffAt_pderiv4 (n := 1) b
        (contDiffAt_pderiv4 (n := 2) c ((hc₁ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (pderiv4 b (pderiv4 c (fun u => h₂ u p q))) z :=
      (contDiffAt_pderiv4 (n := 1) b
        (contDiffAt_pderiv4 (n := 2) c ((hc₂ p q).contDiffAt (hΩ.mem_nhds hz)) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have hv := hG3 z hz
    rw [pderiv4_eq_of_eventuallyEq hev2 a, pderiv4_sub hd1 hd2 a] at hv
    simp [hz0] at hv
    linarith
  exact ⟨⟨h0, h1, h2⟩, h3⟩

/-- **Master Collar Two-Jet Matching Theorem (`j ≤ 2` Fréchet Derivatives)**:
Suppose `0 < δ`, `v_lo ≤ v₀ - δ`, `v₀ + δ ≤ v_hi`, `J_bridge` is a `C^3` vacuum double-null jet on
`cylH4 v_lo v_hi`, `J_end` is a `C^3` `u`-independent double-null jet on the collar cylinder
`cylH4 (v₀ - δ) (v₀ + δ)` that osculates a `C^3` vacuum target metric `h_target` (`ricci4 = 0` on
open `Ω ⊇ {u = 0, |v - v₀| < δ, X² + Y² < 4}`) to order `O(u⁴)`, and `J_bridge` and `J_end` share
Stage-0 on the collar cylinder and share the 9 initial fields `(b12, b13, k22, k23, k33, w1, h22, h23, w2)`
at `{u = 0, v = v₀}`. Then all 16 two-jet fields (`toStage6`) of `J_bridge` and `J_end` coincide
on `cylH4 (v₀ - δ) (v₀ + δ)`, and `iteratedFDeriv ℝ j (jetDoubleNullMetric4 J_bridge · μ ν) z =
iteratedFDeriv ℝ j (h_target · μ ν) z` holds for all `j ≤ 2`, `μ, ν ∈ Fin 4`, and all `z` on the
collar `{u = 0, |v - v₀| < δ, X² + Y² < 4}`. -/
theorem twoJet_collar_match_of_vacuum_doubleNull {v_lo v_hi v₀ δ : ℝ}
    (hδ : 0 < δ) (hlo : v_lo ≤ v₀ - δ) (hhi : v₀ + δ ≤ v_hi)
    {J_bridge J_end : DoubleNullJetData4}
    (hJb_3 : JetDataContDiffOn4 3 v_lo v_hi J_bridge)
    (hJe_3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_end)
    (hΩb_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.Ω₀ w)
    (hg22b_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < J_bridge.g22 w)
    (hdetb_pos : ∀ w ∈ cylH4 v_lo v_hi,
      0 < J_bridge.g22 w * J_bridge.g33 w - (J_bridge.g23 w) ^ 2)
    (hproj_b : JetDataProjInvOn4 (cylH4 v_lo v_hi) J_bridge)
    (hproj_e : JetDataProjInvOn4 (cylH4 (v₀ - δ) (v₀ + δ)) J_end)
    (hRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      ∀ μ ν : Fin 4, ricci4 (jetDoubleNullMetric4 J_bridge) w μ ν = 0)
    (hdRic_b : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 2) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 2 3) w = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_bridge) u 0 1) w = 0)
    (hstage0 : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ),
      J_bridge.Ω₀ w = J_end.Ω₀ w ∧ J_bridge.g22 w = J_end.g22 w ∧
      J_bridge.g23 w = J_end.g23 w ∧ J_bridge.g33 w = J_end.g33 w)
    (hinit : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w 1 = v₀ →
      J_bridge.b12 w = J_end.b12 w ∧ J_bridge.b13 w = J_end.b13 w ∧
      J_bridge.k22 w = J_end.k22 w ∧ J_bridge.k23 w = J_end.k23 w ∧
      J_bridge.k33 w = J_end.k33 w ∧
      J_bridge.w1 w = J_end.w1 w ∧
      J_bridge.h22 w = J_end.h22 w ∧ J_bridge.h23 w = J_end.h23 w ∧
      J_bridge.w2 w = J_end.w2 w)
    {h_target : Sym2Field4} {Rem : Fin 4 → Fin 4 → Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ_open : IsOpen Ω)
    (hcollar_Ω : ∀ w ∈ cylH4 (v₀ - δ) (v₀ + δ), w 0 = 0 → w ∈ Ω)
    (hht_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h_target w p q) Ω)
    (hht_det : ∀ w ∈ Ω, (h_target w).det ≠ 0)
    (hht_ric : ∀ w ∈ Ω, ∀ μ ν : Fin 4, ricci4 h_target w μ ν = 0)
    (hRem_cd : ∀ p q : Fin 4, ContDiffOn ℝ 3 (Rem p q) Ω)
    (hoscul : ∀ p q : Fin 4, ∀ w ∈ Ω,
      h_target w p q - jetDoubleNullMetric4 J_end w p q = (w 0) ^ 4 * Rem p q w) :
    JetDataEqOnStage6_4 (cylH4 (v₀ - δ) (v₀ + δ)) J_bridge J_end ∧
    (∀ z : Vec4, z 0 = 0 → |z 1 - v₀| < δ → (z 2) ^ 2 + (z 3) ^ 2 < 4 →
      ∀ (j : ℕ), j ≤ 2 → ∀ μ ν : Fin 4,
        iteratedFDeriv ℝ j (fun w => jetDoubleNullMetric4 J_bridge w μ ν) z =
          iteratedFDeriv ℝ j (fun w => h_target w μ ν) z) := by
  let W := cylH4 (v₀ - δ) (v₀ + δ)
  have hW_open : IsOpen W := isOpen_cylH4 (v₀ - δ) (v₀ + δ)
  have hW_sub : W ⊆ cylH4 v_lo v_hi := fun w hw =>
    ⟨⟨lt_of_le_of_lt hlo hw.1.1, lt_of_lt_of_le hw.1.2 hhi⟩, hw.2⟩
  have hv₀_W : v₀ ∈ Ioo (v₀ - δ) (v₀ + δ) := ⟨by linarith, by linarith⟩
  have hJb_W3 : JetDataContDiffOn4 3 (v₀ - δ) (v₀ + δ) J_bridge :=
    ⟨hJb_3.hΩ₀.mono hW_sub, hJb_3.hg22.mono hW_sub, hJb_3.hg23.mono hW_sub, hJb_3.hg33.mono hW_sub,
     hJb_3.hb12.mono hW_sub, hJb_3.hb13.mono hW_sub,
     hJb_3.hk22.mono hW_sub, hJb_3.hk23.mono hW_sub, hJb_3.hk33.mono hW_sub,
     hJb_3.hw1.mono hW_sub, hJb_3.hb22.mono hW_sub, hJb_3.hb23.mono hW_sub,
     hJb_3.hh22.mono hW_sub, hJb_3.hh23.mono hW_sub, hJb_3.hh33.mono hW_sub,
     hJb_3.hw2.mono hW_sub, hJb_3.hb32.mono hW_sub, hJb_3.hb33.mono hW_sub,
     hJb_3.htau3.mono hW_sub⟩
  have hΩe_pos : ∀ w ∈ W, 0 < J_end.Ω₀ w := fun w hw =>
    (hstage0 w hw).1 ▸ hΩb_pos w (hW_sub hw)
  have hg22e_pos : ∀ w ∈ W, 0 < J_end.g22 w := fun w hw =>
    (hstage0 w hw).2.1 ▸ hg22b_pos w (hW_sub hw)
  have hdete_pos : ∀ w ∈ W, 0 < J_end.g22 w * J_end.g33 w - (J_end.g23 w) ^ 2 := fun w hw => by
    obtain ⟨_, h2, h3, h4⟩ := hstage0 w hw
    rw [← h2, ← h3, ← h4]
    exact hdetb_pos w (hW_sub hw)
  let U_e := jetDoubleNullDomain4 (v₀ - δ) (v₀ + δ) J_end
  have hUe_open : IsOpen U_e := isOpen_jetDoubleNullDomain4 hJe_3
  have hcurv_e : ∀ w ∈ W, w 0 = 0 → ∀ μ ν : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_end) w μ ν = 0 ∧
      pderiv4 0 (fun u => ricci4 (jetDoubleNullMetric4 J_end) u μ ν) w = 0 := by
    intro w hw hw0 μ ν
    have hw_Ω : w ∈ Ω := hcollar_Ω w hw hw0
    have hw_Ue : w ∈ U_e :=
      mem_jetDoubleNullDomain4_of_zero hw hw0 (hg22e_pos w hw) (hdete_pos w hw)
    let Ω' := Ω ∩ U_e
    have hΩ'_open : IsOpen Ω' := hΩ_open.inter hUe_open
    have hw_Ω' : w ∈ Ω' := ⟨hw_Ω, hw_Ue⟩
    have hje_cd : ∀ p q : Fin 4,
        ContDiffOn ℝ 3 (fun u => jetDoubleNullMetric4 J_end u p q) U_e :=
      fun p q => (contDiffOn_jetDoubleNullMetric4 hJe_3 p q).mono fun _ hu => hu.1
    have hjet3 : MetricJet3EqAt4 h_target (jetDoubleNullMetric4 J_end) w :=
      metricJet3EqAt4_of_sub_coord0_pow4 hΩ'_open
        (fun p q => (hht_cd p q).mono inter_subset_left)
        (fun p q => (hje_cd p q).mono inter_subset_right)
        (fun p q => (hRem_cd p q).mono inter_subset_left)
        (fun p q u hu => hoscul p q u hu.1)
        hw_Ω' hw0
    have hric_eq := ricci4_eq_of_jet2_eq
      (fun p q => ((hht_cd p q).contDiffAt (hΩ_open.mem_nhds hw_Ω)).of_le (by norm_num))
      (fun p q => ((hje_cd p q).contDiffAt (hUe_open.mem_nhds hw_Ue)).of_le (by norm_num))
      (hht_det w hw_Ω) hjet3.1 μ ν
    have hpric_eq := pderiv4_ricci4_eq_of_jet3_eq hΩ_open hUe_open hw_Ω hw_Ue
      hht_cd hje_cd hht_det (fun _ hu => det_jetDoubleNullMetric4_ne_zero hΩe_pos hu)
      hjet3 0 μ ν
    have hht_pric0 : pderiv4 0 (fun u => ricci4 h_target u μ ν) w = 0 := by
      have hev : (fun u => ricci4 h_target u μ ν) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_open.mem_nhds hw_Ω] with u hu using hht_ric u hu μ ν
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    exact ⟨hric_eq.symm.trans (hht_ric w hw_Ω μ ν), hpric_eq.symm.trans hht_pric0⟩
  have heq6 : JetDataEqOnStage6_4 W J_bridge J_end :=
    unique_doubleNullJet_toStage6_on_ray_open hW_open Subset.rfl
      (fun _ hu => projH4_mem_cylH4.mpr hu)
      (fun _ hz _ hs => rayToZ4_mem_cylH4 hv₀_W hs hz)
      hJb_W3 hJe_3
      (fun w hw => hΩb_pos w (hW_sub hw))
      (fun w hw => hg22b_pos w (hW_sub hw))
      (fun w hw => hdetb_pos w (hW_sub hw))
      hΩe_pos hg22e_pos hdete_pos
      (fun w hw => hproj_b w (hW_sub hw)) hproj_e
      hstage0 hinit
      (fun w hw hw0 μ ν => hRic_b w (hW_sub hw) hw0 μ ν)
      (fun w hw hw0 μ ν => (hcurv_e w hw hw0 μ ν).1)
      (fun w hw hw0 => hdRic_b w (hW_sub hw) hw0)
      (fun w hw hw0 => ⟨(hcurv_e w hw hw0 2 2).2, (hcurv_e w hw hw0 2 3).2,
        (hcurv_e w hw hw0 0 1).2⟩)
  refine ⟨heq6, fun z hz0 hzv hzρ j hj μ ν => ?_⟩
  have hz_W : z ∈ W := by
    have habs := abs_lt.mp hzv
    exact ⟨⟨by linarith, by linarith⟩, hzρ⟩
  have h1 := iteratedFDeriv_jetDoubleNullMetric4_eq_of_stage6_on_open
    hW_open Subset.rfl (fun _ hu => projH4_mem_cylH4.mpr hu)
    (hJb_W3.of_le (by norm_num)) (hJe_3.of_le (by norm_num)) heq6 hz_W hz0 hj μ ν
  let Ω' := Ω ∩ W
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter hW_open
  have hz_Ω' : z ∈ Ω' := ⟨hcollar_Ω z hz_W hz0, hz_W⟩
  have h2 := iteratedFDeriv_eq_of_sub_coord0_cube hΩ'_open
    (((hht_cd μ ν).of_le (by norm_num)).mono inter_subset_left)
    ((contDiffOn_jetDoubleNullMetric4 (hJe_3.of_le (by norm_num)) μ ν).mono inter_subset_right)
    ((contDiffOn_coord4 0 Ω').mul (((hRem_cd μ ν).of_le (by norm_num)).mono inter_subset_left))
    (fun w hw => by rw [hoscul μ ν w hw.1]; ring)
    hz_Ω' hz0 hj
  exact h1.trans h2.symm

end TruthMines.SubextremalKerrHorizonGluing
