module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CurvatureJets

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 3. Parameterized 3-Jet Double-Null Metric and Stage-by-Stage Perturbation Identities -/

/-- Tangential background 0-jet data `(Ω₀, g22, g23, g33)` and transverse `u`-jet coefficients
`(b₁, k₁, w₁, b₂, h₂, w₂, b₃, τ₃)` for a 4D double-null metric along `{u = 0}`.
Every field is automatically composed with `projH4` inside `jetDoubleNullMetric4`, so its
`u`-independence is definitional. -/
structure DoubleNullJetData4 where
  Ω₀   : Vec4 → ℝ
  g22  : Vec4 → ℝ
  g23  : Vec4 → ℝ
  g33  : Vec4 → ℝ
  b12  : Vec4 → ℝ := fun _ => 0
  b13  : Vec4 → ℝ := fun _ => 0
  k22  : Vec4 → ℝ := fun _ => 0
  k23  : Vec4 → ℝ := fun _ => 0
  k33  : Vec4 → ℝ := fun _ => 0
  w1   : Vec4 → ℝ := fun _ => 0
  b22  : Vec4 → ℝ := fun _ => 0
  b23  : Vec4 → ℝ := fun _ => 0
  h22  : Vec4 → ℝ := fun _ => 0
  h23  : Vec4 → ℝ := fun _ => 0
  h33  : Vec4 → ℝ := fun _ => 0
  w2   : Vec4 → ℝ := fun _ => 0
  b32  : Vec4 → ℝ := fun _ => 0
  b33  : Vec4 → ℝ := fun _ => 0
  tau3 : Vec4 → ℝ := fun _ => 0

def jetOmega4 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.Ω₀ p * Real.exp (u * J.w1 p + (1 / 2 : ℝ) * u ^ 2 * J.w2 p)

def jetBeta2 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  u * J.b12 p + (1 / 2 : ℝ) * u ^ 2 * J.b22 p + (1 / 6 : ℝ) * u ^ 3 * J.b32 p

def jetBeta3 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  u * J.b13 p + (1 / 2 : ℝ) * u ^ 2 * J.b23 p + (1 / 6 : ℝ) * u ^ 3 * J.b33 p

def jetGamma22 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g22 p + u * J.k22 p + (1 / 2 : ℝ) * u ^ 2 * J.h22 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g22 p

def jetGamma23 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g23 p + u * J.k23 p + (1 / 2 : ℝ) * u ^ 2 * J.h23 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g23 p

def jetGamma33 (J : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  J.g33 p + u * J.k33 p + (1 / 2 : ℝ) * u ^ 2 * J.h33 p +
    (1 / 12 : ℝ) * u ^ 3 * J.tau3 p * J.g33 p

/-- 4D Lorentzian double-null metric associated to `J : DoubleNullJetData4`. -/
def jetDoubleNullMetric4 (J : DoubleNullJetData4) : Sym2Field4 :=
  doubleNullMetric4 (jetOmega4 J) (jetBeta2 J) (jetBeta3 J)
    (jetGamma22 J) (jetGamma23 J) (jetGamma33 J)

/-- Open 4D neighborhood of `{u = 0} ∩ cylH4 v_lo v_hi` on which the transverse `2 × 2` metric
`jetGamma` remains strictly positive-definite. -/
def jetDoubleNullDomain4 (v_lo v_hi : ℝ) (J : DoubleNullJetData4) : Set Vec4 :=
  {z ∈ cylH4 v_lo v_hi |
    0 < jetGamma22 J z ∧
    0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2}

/-- Bundled `C^r` regularity of all 19 coefficient fields of `J : DoubleNullJetData4` on `cylH4`. -/
structure JetDataContDiffOn4 (r : ℕ) (v_lo v_hi : ℝ) (J : DoubleNullJetData4) : Prop where
  hΩ₀   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.Ω₀ (cylH4 v_lo v_hi)
  hg22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g22 (cylH4 v_lo v_hi)
  hg23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g23 (cylH4 v_lo v_hi)
  hg33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.g33 (cylH4 v_lo v_hi)
  hb12  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b12 (cylH4 v_lo v_hi)
  hb13  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b13 (cylH4 v_lo v_hi)
  hk22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k22 (cylH4 v_lo v_hi)
  hk23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k23 (cylH4 v_lo v_hi)
  hk33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.k33 (cylH4 v_lo v_hi)
  hw1   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.w1 (cylH4 v_lo v_hi)
  hb22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b22 (cylH4 v_lo v_hi)
  hb23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b23 (cylH4 v_lo v_hi)
  hh22  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h22 (cylH4 v_lo v_hi)
  hh23  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h23 (cylH4 v_lo v_hi)
  hh33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.h33 (cylH4 v_lo v_hi)
  hw2   : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.w2 (cylH4 v_lo v_hi)
  hb32  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b32 (cylH4 v_lo v_hi)
  hb33  : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.b33 (cylH4 v_lo v_hi)
  htau3 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) J.tau3 (cylH4 v_lo v_hi)

lemma JetDataContDiffOn4.of_le {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {v_lo v_hi : ℝ}
    {J : DoubleNullJetData4} (hJ : JetDataContDiffOn4 r₂ v_lo v_hi J) :
    JetDataContDiffOn4 r₁ v_lo v_hi J := by
  have h : ((r₁ : ℕ∞) : WithTop ℕ∞) ≤ ((r₂ : ℕ∞) : WithTop ℕ∞) := by norm_cast
  exact ⟨hJ.hΩ₀.of_le h, hJ.hg22.of_le h, hJ.hg23.of_le h, hJ.hg33.of_le h,
    hJ.hb12.of_le h, hJ.hb13.of_le h, hJ.hk22.of_le h, hJ.hk23.of_le h, hJ.hk33.of_le h,
    hJ.hw1.of_le h, hJ.hb22.of_le h, hJ.hb23.of_le h,
    hJ.hh22.of_le h, hJ.hh23.of_le h, hJ.hh33.of_le h,
    hJ.hw2.of_le h, hJ.hb32.of_le h, hJ.hb33.of_le h, hJ.htau3.of_le h⟩

lemma contDiffOn_comp_projH4 {r : ℕ} {v_lo v_hi : ℝ} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) f (cylH4 v_lo v_hi)) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z => f (projH4 z)) (cylH4 v_lo v_hi) :=
  hf.comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz

lemma contDiffOn_jetDoubleNullMetric4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) (μ ν : Fin 4) :
    ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞)
      (fun z => jetDoubleNullMetric4 J z μ ν) (cylH4 v_lo v_hi) := by
  have hu : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (fun z : Vec4 => (z 0 : ℝ)) (cylH4 v_lo v_hi) :=
    contDiffOn_coord4 0 _
  have hΩ : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetOmega4 J) (cylH4 v_lo v_hi) := by
    unfold jetOmega4
    exact (contDiffOn_comp_projH4 hJ.hΩ₀).mul
      (((hu.mul (contDiffOn_comp_projH4 hJ.hw1)).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2))).exp)
  have hβ2 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetBeta2 J) (cylH4 v_lo v_hi) := by
    unfold jetBeta2
    exact ((hu.mul (contDiffOn_comp_projH4 hJ.hb12)).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb22))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.hb32))
  have hβ3 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetBeta3 J) (cylH4 v_lo v_hi) := by
    unfold jetBeta3
    exact ((hu.mul (contDiffOn_comp_projH4 hJ.hb13)).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hb23))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.hb33))
  have hγ22 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma22 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma22
    exact (((contDiffOn_comp_projH4 hJ.hg22).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk22))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh22))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg22))
  have hγ23 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma23 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma23
    exact (((contDiffOn_comp_projH4 hJ.hg23).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk23))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh23))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg23))
  have hγ33 : ContDiffOn ℝ ((r : ℕ∞) : WithTop ℕ∞) (jetGamma33 J) (cylH4 v_lo v_hi) := by
    unfold jetGamma33
    exact (((contDiffOn_comp_projH4 hJ.hg33).add
      (hu.mul (contDiffOn_comp_projH4 hJ.hk33))).add
      ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hh33))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (contDiffOn_comp_projH4 hJ.htau3)).mul
        (contDiffOn_comp_projH4 hJ.hg33))
  exact contDiffOn_doubleNullMetric4 hΩ hβ2 hβ3 hγ22 hγ23 hγ33 μ ν

lemma isOpen_jetDoubleNullDomain4 {r : ℕ} {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 r v_lo v_hi J) :
    IsOpen (jetDoubleNullDomain4 v_lo v_hi J) := by
  have hc22 : ContinuousOn (jetGamma22 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 2 2).continuousOn
  have hc23 : ContinuousOn (jetGamma23 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 2 3).continuousOn
  have hc33 : ContinuousOn (jetGamma33 J) (cylH4 v_lo v_hi) :=
    (contDiffOn_jetDoubleNullMetric4 hJ 3 3).continuousOn
  have hcdet : ContinuousOn
      (fun z => jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2) (cylH4 v_lo v_hi) :=
    (hc22.mul hc33).sub (hc23.pow 2)
  have h1 : IsOpen {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z} :=
    hc22.isOpen_inter_preimage (isOpen_cylH4 v_lo v_hi) isOpen_Ioi
  have h2 : IsOpen {z ∈ cylH4 v_lo v_hi |
      0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2} :=
    hcdet.isOpen_inter_preimage (isOpen_cylH4 v_lo v_hi) isOpen_Ioi
  have heq : jetDoubleNullDomain4 v_lo v_hi J =
      {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z} ∩
      {z ∈ cylH4 v_lo v_hi | 0 < jetGamma22 J z * jetGamma33 J z - (jetGamma23 J z) ^ 2} := by
    ext z; simp only [jetDoubleNullDomain4, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [heq]
  exact h1.inter h2

lemma mem_jetDoubleNullDomain4_of_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0)
    (hg22 : 0 < J.g22 z) (hdet0 : 0 < J.g22 z * J.g33 z - (J.g23 z) ^ 2) :
    z ∈ jetDoubleNullDomain4 v_lo v_hi J := by
  have hp : projH4 z = z := projH4_eq_self hz0
  refine ⟨hz, ?_, ?_⟩ <;> simp [jetGamma22, jetGamma23, jetGamma33, hz0, hp, hg22, hdet0]

lemma jetDoubleNullMetric4_at_zero (J : DoubleNullJetData4) {z : Vec4} (hz0 : z 0 = 0) :
    jetDoubleNullMetric4 J z =
      doubleNullMetric4 (fun _ => J.Ω₀ z) (fun _ => 0) (fun _ => 0)
        (fun _ => J.g22 z) (fun _ => J.g23 z) (fun _ => J.g33 z) z := by
  have hp : projH4 z = z := projH4_eq_self hz0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4, hz0, hp]

lemma isLorentzian_jetDoubleNullMetric4 {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hΩ₀ : ∀ z ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ z) :
    IsLorentzianMetric4 (jetDoubleNullMetric4 J) (jetDoubleNullDomain4 v_lo v_hi J) := by
  intro z hz
  have hΩ_pos : 0 < jetOmega4 J z := by
    unfold jetOmega4
    exact mul_pos (hΩ₀ (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _)
  exact isLorentzianMatrix4_doubleNullMetric4 (ne_of_gt hΩ_pos) hz.2.1 hz.2.2

lemma det_jetDoubleNullMetric4_ne_zero {v_lo v_hi : ℝ} {J : DoubleNullJetData4}
    (hΩ₀ : ∀ z ∈ cylH4 v_lo v_hi, 0 < J.Ω₀ z)
    {z : Vec4} (hz : z ∈ jetDoubleNullDomain4 v_lo v_hi J) :
    (jetDoubleNullMetric4 J z).det ≠ 0 := by
  have hΩ_pos : 0 < jetOmega4 J z := by
    unfold jetOmega4
    exact mul_pos (hΩ₀ (projH4 z) (projH4_mem_cylH4.mpr hz.1)) (Real.exp_pos _)
  have hinv := inv_doubleNullMetric4
    (Ω := jetOmega4 J) (β2 := jetBeta2 J) (β3 := jetBeta3 J)
    (γ22 := jetGamma22 J) (γ23 := jetGamma23 J) (γ33 := jetGamma33 J)
    (z := z) (ne_of_gt hΩ_pos) (ne_of_gt hz.2.2)
  change (jetDoubleNullMetric4 J z)⁻¹ = _ at hinv
  intro hdet
  have h0 : (jetDoubleNullMetric4 J z)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _
    (fun hu => (isUnit_iff_ne_zero.mp hu) hdet)
  rw [h0] at hinv
  have h01 := congr_fun (congr_fun hinv 0) 1
  simp only [Matrix.zero_apply, doubleNullInvMat4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue] at h01
  have hpos : 0 < 1 / (2 * jetOmega4 J z ^ 2) := by positivity
  linarith

/-! #### Stage 0: Raychaudhuri identity for `Ric_{11}` of the `u`-independent base metric -/

/-- `u`-independent Stage-0 double-null metric data `(Ω₀, g22, g23, g33)` with all transverse
`u`-jet coefficients equal to zero. -/
def stage0JetData4 (Ω₀ g22 g23 g33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { Ω₀ := Ω₀, g22 := g22, g23 := g23, g33 := g33 }

/-- Shear norm squared `|∂_v m|_m² = tr((m⁻¹ ∂_v m)²)` of a `2 × 2` sphere metric `m`. -/
def sphereMetricVShearSq4 (m22 m23 m33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  let detm := m22 z * m33 z - (m23 z) ^ 2
  let dm22 := pderiv4 1 m22 z
  let dm23 := pderiv4 1 m23 z
  let dm33 := pderiv4 1 m33 z
  let A22 := (m33 z * dm22 - m23 z * dm23) / detm
  let A23 := (m33 z * dm23 - m23 z * dm33) / detm
  let A32 := (-m23 z * dm22 + m22 z * dm23) / detm
  let A33 := (-m23 z * dm23 + m22 z * dm33) / detm
  A22 ^ 2 + 2 * A23 * A32 + A33 ^ 2

/-- **Stage-0 Raychaudhuri Identity**:
For `g = jetDoubleNullMetric4 (stage0JetData4 Ω₀ g22 g23 g33)` with conformal decomposition
`g_{AB} = φ² m_{AB}` satisfying `pderiv4 1 (m22 * m33 - m23²) = 0` on `cylH4 v_lo v_hi`,
`ricci4 g z 1 1` at every `z ∈ cylH4 v_lo v_hi` with `z 0 = 0` equals
`-(2 / φ z) * (∂_v² φ z - (2 ∂_v Ω₀ z / Ω₀ z) ∂_v φ z + (1 / 8) |∂_v m|_m² z * φ z)`. -/
theorem ricci4_stage0_one_one {v_lo v_hi : ℝ}
    {Ω₀ φ m22 m23 m33 : Vec4 → ℝ}
    (hΩ₀_cd : ContDiffOn ℝ 2 Ω₀ (cylH4 v_lo v_hi))
    (hφ_cd : ContDiffOn ℝ 2 φ (cylH4 v_lo v_hi))
    (hm22_cd : ContDiffOn ℝ 2 m22 (cylH4 v_lo v_hi))
    (hm23_cd : ContDiffOn ℝ 2 m23 (cylH4 v_lo v_hi))
    (hm33_cd : ContDiffOn ℝ 2 m33 (cylH4 v_lo v_hi))
    (hΩ₀_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < Ω₀ w)
    (hφ_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < φ w)
    (hm22_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w)
    (hdetm_pos : ∀ w ∈ cylH4 v_lo v_hi, 0 < m22 w * m33 w - (m23 w) ^ 2)
    (hdetm_v : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      m33 w * pderiv4 1 m22 w + m22 w * pderiv4 1 m33 w - 2 * m23 w * pderiv4 1 m23 w = 0)
    {z : Vec4} (hz : z ∈ cylH4 v_lo v_hi) (hz0 : z 0 = 0) :
    let g22 := fun w => (φ w) ^ 2 * m22 w
    let g23 := fun w => (φ w) ^ 2 * m23 w
    let g33 := fun w => (φ w) ^ 2 * m33 w
    let g := jetDoubleNullMetric4 (stage0JetData4 Ω₀ g22 g23 g33)
    ricci4 g z 1 1 =
      -(2 / φ z) *
        (pderiv4 1 (pderiv4 1 φ) z -
          (2 * pderiv4 1 Ω₀ z / Ω₀ z) * pderiv4 1 φ z +
          (1 / 8 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z * φ z) := by
  intro g22 g23 g33 g
  let J0 := stage0JetData4 Ω₀ g22 g23 g33
  have hg22_cd : ContDiffOn ℝ 2 g22 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm22_cd
  have hg23_cd : ContDiffOn ℝ 2 g23 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm23_cd
  have hg33_cd : ContDiffOn ℝ 2 g33 (cylH4 v_lo v_hi) := (hφ_cd.pow 2).mul hm33_cd
  -- Notice `g` is defined and nondegenerate on the ENTIRE cylinder `cylH4 v_lo v_hi`!
  have hg_eq : ∀ w : Vec4,
      g w = doubleNullMetric4 (fun u => Ω₀ (projH4 u)) (fun _ => 0) (fun _ => 0)
        (fun u => g22 (projH4 u)) (fun u => g23 (projH4 u)) (fun u => g33 (projH4 u)) w := by
    intro w
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, jetDoubleNullMetric4, stage0JetData4, jetOmega4, jetBeta2, jetBeta3,
        jetGamma22, jetGamma23, jetGamma33, doubleNullMetric4]
  have hopen := isOpen_cylH4 v_lo v_hi
  have hinv_all : ∀ w ∈ cylH4 v_lo v_hi,
      (g w)⁻¹ = doubleNullInvMat4 (fun u => Ω₀ (projH4 u)) (fun _ => 0) (fun _ => 0)
        (fun u => g22 (projH4 u)) (fun u => g23 (projH4 u)) (fun u => g33 (projH4 u)) w := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hΩp : Ω₀ (projH4 w) ≠ 0 := ne_of_gt (hΩ₀_pos _ hp)
    have hdetp : g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 ≠ 0 := by
      have h1 : g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 =
          (φ (projH4 w)) ^ 4 * (m22 (projH4 w) * m33 (projH4 w) - (m23 (projH4 w)) ^ 2) := by
        dsimp [g22, g23, g33]; ring
      rw [h1]
      exact ne_of_gt (mul_pos (pow_pos (hφ_pos _ hp) 4) (hdetm_pos _ hp))
    rw [hg_eq w]
    exact inv_doubleNullMetric4 hΩp hdetp
  -- Evaluate the exact Christoffel symbols of `g` needed for `ricci4 g z 1 1` on `cylH4`:
  have hΓ_11 : ∀ (σ : Fin 4), ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w σ 1 1 =
        if σ = 1 then 2 * pderiv4 1 Ω₀ (projH4 w) / Ω₀ (projH4 w) else 0 := by
    intro σ w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hΩ_d : DifferentiableAt ℝ Ω₀ (projH4 w) :=
      (hΩ₀_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hΩ_c_d : DifferentiableAt ℝ (fun u => Ω₀ (projH4 u)) w :=
      hΩ_d.comp w projH4CLM.differentiableAt
    have hΩp_ne : Ω₀ (projH4 w) ≠ 0 := ne_of_gt (hΩ₀_pos _ hp)
    unfold christoffel4
    rw [hinv_all w hw]
    have hg11_0 : ∀ ρ : Fin 4, pderiv4 ρ (fun u => g u 1 1) w = 0 := fun ρ => by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg12_0 : pderiv4 1 (fun u => g u 1 2) w = 0 := by
      have hfn : (fun u => g u 1 2) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg13_0 : pderiv4 1 (fun u => g u 1 3) w = 0 := by
      have hfn : (fun u => g u 1 3) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg10 : pderiv4 1 (fun u => g u 1 0) w = -4 * Ω₀ (projH4 w) * pderiv4 1 Ω₀ (projH4 w) := by
      have hfn : (fun u => g u 1 0) = fun u => (-2 : ℝ) * (Ω₀ (projH4 u) * Ω₀ (projH4 u)) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]; ring
      rw [hfn, pderiv4_const_mul (hΩ_c_d.fun_mul hΩ_c_d) (-2) 1,
        pderiv4_mul hΩ_c_d hΩ_c_d 1, pderiv4_comp_projH4_ne_zero hΩ_d (by decide)]
      ring
    fin_cases σ <;>
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hg11_0, hg12_0, hg13_0, hg10, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    field_simp [hΩp_ne]; ring
  have hΓ_001 : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 0 0 1 = 0 ∧ christoffel4 g w 0 1 0 = 0 := by
    intro w hw
    have hsym_Γ : christoffel4 g w 0 1 0 = christoffel4 g w 0 0 1 := by
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have h01_eq : (fun u => g u 1 0) = fun u => g u 0 1 := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [h01_eq]; ring
    suffices h0 : christoffel4 g w 0 0 1 = 0 by exact ⟨h0, hsym_Γ.trans h0⟩
    unfold christoffel4
    rw [hinv_all w hw]
    have hp0_11 : pderiv4 0 (fun u => g u 1 1) w = 0 := by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg01_eq : pderiv4 1 (fun u => g u 1 0) w = pderiv4 1 (fun u => g u 0 1) w := by
      have hfn : (fun u => g u 1 0) = fun u => g u 0 1 := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]
    simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, hp0_11, hg01_eq, mul_zero, zero_mul, add_zero, zero_add, sub_self]
  -- Evaluate the `2 × 2` shape operator `χ^A_B = christoffel4 g w A 1 B = christoffel4 g w A B 1`
  let χ22 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (g33 p * pderiv4 1 g22 p - g23 p * pderiv4 1 g23 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ23 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (g33 p * pderiv4 1 g23 p - g23 p * pderiv4 1 g33 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ32 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (-g23 p * pderiv4 1 g22 p + g22 p * pderiv4 1 g23 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  let χ33 : Vec4 → ℝ := fun w =>
    let p := projH4 w
    (-g23 p * pderiv4 1 g23 p + g22 p * pderiv4 1 g33 p) /
      (2 * (g22 p * g33 p - (g23 p) ^ 2))
  have hΓ_AB : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 2 1 2 = χ22 w ∧ christoffel4 g w 2 2 1 = χ22 w ∧
      christoffel4 g w 2 1 3 = χ23 w ∧ christoffel4 g w 2 3 1 = χ23 w ∧
      christoffel4 g w 3 1 2 = χ32 w ∧ christoffel4 g w 3 2 1 = χ32 w ∧
      christoffel4 g w 3 1 3 = χ33 w ∧ christoffel4 g w 3 3 1 = χ33 w := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    have hd22 : DifferentiableAt ℝ g22 (projH4 w) :=
      (hg22_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hd23 : DifferentiableAt ℝ g23 (projH4 w) :=
      (hg23_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hd33 : DifferentiableAt ℝ g33 (projH4 w) :=
      (hg33_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    have hg1A : ∀ (m : Fin 4) (A : Fin 4), A = 2 ∨ A = 3 →
        pderiv4 m (fun u => g u 1 A) w = 0 ∧ pderiv4 m (fun u => g u A 1) w = 0 := by
      intro m A hA
      rcases hA with rfl | rfl
      · constructor
        · have hfn : (fun u => g u 1 2) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
        · have hfn : (fun u => g u 2 1) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
      · constructor
        · have hfn : (fun u => g u 1 3) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
        · have hfn : (fun u => g u 3 1) = fun _ : Vec4 => (0 : ℝ) := by
            ext u; rw [hg_eq u]; simp [doubleNullMetric4]
          rw [hfn, pderiv4_const]
    have hp22 : pderiv4 1 (fun u => g u 2 2) w = pderiv4 1 g22 (projH4 w) := by
      have hfn : (fun u => g u 2 2) = fun u => g22 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd22 (by decide)
    have hp23 : pderiv4 1 (fun u => g u 2 3) w = pderiv4 1 g23 (projH4 w) := by
      have hfn : (fun u => g u 2 3) = fun u => g23 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd23 (by decide)
    have hp32 : pderiv4 1 (fun u => g u 3 2) w = pderiv4 1 g23 (projH4 w) := by
      have hfn : (fun u => g u 3 2) = fun u => g23 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd23 (by decide)
    have hp33 : pderiv4 1 (fun u => g u 3 3) w = pderiv4 1 g33 (projH4 w) := by
      have hfn : (fun u => g u 3 3) = fun u => g33 (projH4 u) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn]; exact pderiv4_comp_projH4_ne_zero hd33 (by decide)
    set detp := g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2 with hdetp_def
    have hdetp : detp ≠ 0 := by
      have h1 : detp =
          (φ (projH4 w)) ^ 4 * (m22 (projH4 w) * m33 (projH4 w) - (m23 (projH4 w)) ^ 2) := by
        dsimp [detp, g22, g23, g33]; ring
      rw [h1]
      exact ne_of_gt (mul_pos (pow_pos (hφ_pos _ hp) 4) (hdetm_pos _ hp))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold christoffel4
      rw [hinv_all w hw]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, (hg1A 2 2 (Or.inl rfl)).1, (hg1A 2 2 (Or.inl rfl)).2,
        (hg1A 3 2 (Or.inl rfl)).1, (hg1A 3 2 (Or.inl rfl)).2,
        (hg1A 2 3 (Or.inr rfl)).1, (hg1A 2 3 (Or.inr rfl)).2,
        (hg1A 3 3 (Or.inr rfl)).1, (hg1A 3 3 (Or.inr rfl)).2,
        hp22, hp23, hp32, hp33,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      dsimp only [χ22, χ23, χ32, χ33]
      rw [← hdetp_def]
      apply sub_eq_zero.mp; field_simp [hdetp]; ring
  -- Also `christoffel4 g w 0 1 A = christoffel4 g w 0 A 1 = 0` for `A ∈ {2, 3}`:
  have hΓ_0A : ∀ w ∈ cylH4 v_lo v_hi,
      christoffel4 g w 0 1 2 = 0 ∧ christoffel4 g w 0 2 1 = 0 ∧
      christoffel4 g w 0 1 3 = 0 ∧ christoffel4 g w 0 3 1 = 0 := by
    intro w hw
    have hg11_0 : ∀ m : Fin 4, pderiv4 m (fun u => g u 1 1) w = 0 := fun m => by
      have hfn : (fun u => g u 1 1) = fun _ => (0 : ℝ) := by
        ext u; rw [hg_eq u]; simp [doubleNullMetric4]
      rw [hfn, pderiv4_const]
    have hg12_0 : pderiv4 1 (fun u => g u 1 2) w = 0 ∧ pderiv4 1 (fun u => g u 2 1) w = 0 := by
      constructor
      · have hfn : (fun u => g u 1 2) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g u 2 1) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
    have hg13_0 : pderiv4 1 (fun u => g u 1 3) w = 0 ∧ pderiv4 1 (fun u => g u 3 1) w = 0 := by
      constructor
      · have hfn : (fun u => g u 1 3) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
      · have hfn : (fun u => g u 3 1) = fun _ : Vec4 => (0 : ℝ) := by
          ext u; rw [hg_eq u]; simp [doubleNullMetric4]
        rw [hfn, pderiv4_const]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold christoffel4
      rw [hinv_all w hw]
      simp only [Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, hg11_0, hg12_0.1, hg12_0.2, hg13_0.1, hg13_0.2,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  -- Evaluate `tr(χ) = χ22 w + χ33 w = 2 * pderiv4 1 φ (projH4 w) / φ (projH4 w)` on `cylH4`!
  have hdp_g : ∀ w ∈ cylH4 v_lo v_hi, w 0 = 0 →
      pderiv4 1 g22 w = 2 * φ w * pderiv4 1 φ w * m22 w + (φ w) ^ 2 * pderiv4 1 m22 w ∧
      pderiv4 1 g23 w = 2 * φ w * pderiv4 1 φ w * m23 w + (φ w) ^ 2 * pderiv4 1 m23 w ∧
      pderiv4 1 g33 w = 2 * φ w * pderiv4 1 φ w * m33 w + (φ w) ^ 2 * pderiv4 1 m33 w := by
    intro w hw _
    have hdφ : DifferentiableAt ℝ φ w :=
      (hφ_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm22 : DifferentiableAt ℝ m22 w :=
      (hm22_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm23 : DifferentiableAt ℝ m23 w :=
      (hm23_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdm33 : DifferentiableAt ℝ m33 w :=
      (hm33_cd.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by norm_num)
    have hdφ2 : DifferentiableAt ℝ (fun u => (φ u) ^ 2) w := by
      simpa [sq] using hdφ.fun_mul hdφ
    have hφ2 : pderiv4 1 (fun u => (φ u) ^ 2) w = 2 * φ w * pderiv4 1 φ w := by
      have hsq : (fun u => (φ u) ^ 2) = fun u => φ u * φ u := by ext u; ring
      rw [hsq, pderiv4_mul hdφ hdφ 1]; ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [g22]; rw [pderiv4_mul hdφ2 hdm22 1, hφ2]
    · dsimp only [g23]; rw [pderiv4_mul hdφ2 hdm23 1, hφ2]
    · dsimp only [g33]; rw [pderiv4_mul hdφ2 hdm33 1, hφ2]
  have htr_χ : ∀ w ∈ cylH4 v_lo v_hi,
      χ22 w + χ33 w = 2 * pderiv4 1 φ (projH4 w) / φ (projH4 w) := by
    intro w hw
    let p := projH4 w
    have hp : p ∈ cylH4 v_lo v_hi := projH4_mem_cylH4.mpr hw
    have hp0 : p 0 = 0 := projH4_zero w
    obtain ⟨hd22, hd23, hd33⟩ := hdp_g p hp hp0
    have hφ_ne : φ p ≠ 0 := ne_of_gt (hφ_pos p hp)
    have hdetm_ne : m22 p * m33 p - (m23 p) ^ 2 ≠ 0 := ne_of_gt (hdetm_pos p hp)
    have hdet_g : g22 p * g33 p - (g23 p) ^ 2 = (φ p) ^ 4 * (m22 p * m33 p - (m23 p) ^ 2) := by
      dsimp [g22, g23, g33]; ring
    have hdet_g_ne : 2 * ((φ p) ^ 4 * (m22 p * m33 p - (m23 p) ^ 2)) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 4 hφ_ne) hdetm_ne)
    have hdm_tr := hdetm_v p hp hp0
    change χ22 w + χ33 w = 2 * pderiv4 1 φ p / φ p
    dsimp only [χ22, χ33]
    change (g33 p * pderiv4 1 g22 p - g23 p * pderiv4 1 g23 p) / (2 * (g22 p * g33 p - g23 p ^ 2)) +
      (-g23 p * pderiv4 1 g23 p + g22 p * pderiv4 1 g33 p) / (2 * (g22 p * g33 p - g23 p ^ 2)) =
      2 * pderiv4 1 φ p / φ p
    rw [hdet_g, hd22, hd23, hd33, ← add_div, div_eq_div_iff hdet_g_ne hφ_ne]
    dsimp only [g22, g23, g33]
    linear_combination (φ p) ^ 5 * hdm_tr
  -- Evaluate `χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2` at `z` (`z 0 = 0`):
  have hpz_eq : projH4 z = z := projH4_eq_self hz0
  have hsq_χ : χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2 =
      2 * (pderiv4 1 φ z / φ z) ^ 2 + (1 / 4 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z := by
    obtain ⟨hd22, hd23, hd33⟩ := hdp_g z hz hz0
    have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
    have hm22_ne : m22 z ≠ 0 := ne_of_gt (hm22_pos z hz)
    set detm := m22 z * m33 z - (m23 z) ^ 2 with hdetm_def
    have hdetm_ne : detm ≠ 0 := ne_of_gt (hdetm_pos z hz)
    have hdet_g : g22 z * g33 z - (g23 z) ^ 2 = (φ z) ^ 4 * detm := by
      dsimp [g22, g23, g33, detm]; ring
    have hdm33 : pderiv4 1 m33 z =
        (2 * m23 z * pderiv4 1 m23 z - m33 z * pderiv4 1 m22 z) / m22 z := by
      have htr := hdetm_v z hz hz0
      apply eq_div_of_mul_eq hm22_ne
      linarith
    dsimp only [χ22, χ23, χ32, χ33, sphereMetricVShearSq4]
    rw [hpz_eq, hdet_g, ← hdetm_def, hd22, hd23, hd33]
    dsimp only [g22, g23, g33]
    rw [hdm33]
    apply sub_eq_zero.mp
    field_simp [hφ_ne, hm22_ne, hdetm_ne]
    rw [hdetm_def]
    ring
  -- Now evaluate `ricci4 g z 1 1` cleanly term by term (`σ = 0, 1, 2, 3`):
  unfold ricci4 riemann4
  rw [Fin.sum_univ_four]
  -- `σ = 0` term vanishes:
  have hterm0 : pderiv4 0 (fun w => christoffel4 g w 0 1 1) z -
      pderiv4 1 (fun w => christoffel4 g w 0 0 1) z +
      ∑ lam : Fin 4,
        (christoffel4 g z 0 0 lam * christoffel4 g z lam 1 1 -
          christoffel4 g z 0 1 lam * christoffel4 g z lam 0 1) = 0 := by
    have hev00 : (fun w => christoffel4 g w 0 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simpa using hΓ_11 0 w hw
    have hev01 : (fun w => christoffel4 g w 0 0 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (hΓ_001 w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev00 0, pderiv4_eq_of_eventuallyEq hev01 1,
      pderiv4_const, pderiv4_const, sub_self, zero_add]
    rw [Fin.sum_univ_four,
      hΓ_11 0 z hz, hΓ_11 2 z hz, hΓ_11 3 z hz,
      (hΓ_001 z hz).1, (hΓ_001 z hz).2,
      (hΓ_0A z hz).1, (hΓ_0A z hz).2.2.1]
    simp
  -- `σ = 1` term vanishes (`∂_1 Γ^1_{1 1} - ∂_1 Γ^1_{1 1} + Γ^1_{1 1}^2 - Γ^1_{1 1}^2 = 0`):
  have hterm1 : pderiv4 1 (fun w => christoffel4 g w 1 1 1) z -
      pderiv4 1 (fun w => christoffel4 g w 1 1 1) z +
      ∑ lam : Fin 4,
        (christoffel4 g z 1 1 lam * christoffel4 g z lam 1 1 -
          christoffel4 g z 1 1 lam * christoffel4 g z lam 1 1) = 0 := by
    simp
  -- `pderiv4 2 (Γ^2_{1 1}) z = 0` and `pderiv4 3 (Γ^3_{1 1}) z = 0`:
  have hp2_11 : pderiv4 2 (fun w => christoffel4 g w 2 1 1) z = 0 := by
    have hev : (fun w => christoffel4 g w 2 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simpa using hΓ_11 2 w hw
    rw [pderiv4_eq_of_eventuallyEq hev 2, pderiv4_const]
  have hp3_11 : pderiv4 3 (fun w => christoffel4 g w 3 1 1) z = 0 := by
    have hev : (fun w => christoffel4 g w 3 1 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simpa using hΓ_11 3 w hw
    rw [pderiv4_eq_of_eventuallyEq hev 3, pderiv4_const]
  -- Sum of `pderiv4 1 Γ^2_{2 1} + pderiv4 1 Γ^3_{3 1}` equals `pderiv4 1 (2 ∂_v φ / φ) z`:
  have hJ0_cd : JetDataContDiffOn4 2 v_lo v_hi J0 := by
    refine ⟨hΩ₀_cd, hg22_cd, hg23_cd, hg33_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact contDiffOn_const
  have hU0_open := isOpen_jetDoubleNullDomain4 hJ0_cd
  have hz_U0 : z ∈ jetDoubleNullDomain4 v_lo v_hi J0 := by
    refine mem_jetDoubleNullDomain4_of_zero hz hz0
      (mul_pos (pow_pos (hφ_pos z hz) 2) (hm22_pos z hz)) ?_
    dsimp only [J0, stage0JetData4]
    have h1 : g22 z * g33 z - (g23 z) ^ 2 = (φ z) ^ 4 * (m22 z * m33 z - (m23 z) ^ 2) := by
      dsimp [g22, g23, g33]; ring
    rw [h1]; exact mul_pos (pow_pos (hφ_pos z hz) 4) (hdetm_pos z hz)
  have hd_χ22 : DifferentiableAt ℝ (fun w => christoffel4 g w 2 2 1) z := by
    have hΓ_cd := contDiffOn_christoffel4_nat 1 hU0_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ0_cd a b).mono fun _ hw => hw.1)
      (fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) 2 2 1
    exact (hΓ_cd.contDiffAt (hU0_open.mem_nhds hz_U0)).differentiableAt one_ne_zero
  have hd_χ33 : DifferentiableAt ℝ (fun w => christoffel4 g w 3 3 1) z := by
    have hΓ_cd := contDiffOn_christoffel4_nat 1 hU0_open
      (fun a b => (contDiffOn_jetDoubleNullMetric4 hJ0_cd a b).mono fun _ hw => hw.1)
      (fun w hw => det_jetDoubleNullMetric4_ne_zero hΩ₀_pos hw) 3 3 1
    exact (hΓ_cd.contDiffAt (hU0_open.mem_nhds hz_U0)).differentiableAt one_ne_zero
  have hp1_tr : pderiv4 1 (fun w => christoffel4 g w 2 2 1) z +
      pderiv4 1 (fun w => christoffel4 g w 3 3 1) z =
      2 * pderiv4 1 (pderiv4 1 φ) z / φ z - 2 * (pderiv4 1 φ z / φ z) ^ 2 := by
    rw [← pderiv4_add hd_χ22 hd_χ33 1]
    have hev_tr : (fun w => christoffel4 g w 2 2 1 + christoffel4 g w 3 3 1) =ᶠ[𝓝 z]
        fun w => (fun u => (2 * pderiv4 1 φ u) * (φ u)⁻¹) (projH4 w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [(hΓ_AB w hw).2.1, (hΓ_AB w hw).2.2.2.2.2.2.2, htr_χ w hw, div_eq_mul_inv]
    rw [pderiv4_eq_of_eventuallyEq hev_tr 1]
    have hdφ : DifferentiableAt ℝ φ z :=
      (hφ_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
    have hdpφ : DifferentiableAt ℝ (pderiv4 1 φ) z :=
      (contDiffAt_pderiv4 (n := 1) 1 (hφ_cd.contDiffAt (hopen.mem_nhds hz))
        (by norm_num)).differentiableAt one_ne_zero
    have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
    have hdp2 : DifferentiableAt ℝ (fun u => 2 * pderiv4 1 φ u) z := hdpφ.const_mul 2
    have hinvφ : DifferentiableAt ℝ (fun u => (φ u)⁻¹) z := hdφ.inv hφ_ne
    have hquot_d : DifferentiableAt ℝ (fun u => (2 * pderiv4 1 φ u) * (φ u)⁻¹) (projH4 z) := by
      rw [hpz_eq]; exact hdp2.fun_mul hinvφ
    rw [pderiv4_comp_projH4_ne_zero hquot_d (by decide), hpz_eq,
      pderiv4_mul hdp2 hinvφ 1,
      pderiv4_const_mul hdpφ 2 1, pderiv4_inv_of_ne hdφ hφ_ne 1]
    field_simp [hφ_ne]; ring
  rw [hterm0, hterm1, zero_add, zero_add, hp2_11, hp3_11]
  simp only [Fin.sum_univ_four,
    hΓ_11 0 z hz, hΓ_11 1 z hz, hΓ_11 2 z hz, hΓ_11 3 z hz,
    (hΓ_0A z hz).2.1, (hΓ_0A z hz).2.2.2,
    (hΓ_AB z hz).1, (hΓ_AB z hz).2.1, (hΓ_AB z hz).2.2.1, (hΓ_AB z hz).2.2.2.1,
    (hΓ_AB z hz).2.2.2.2.1, (hΓ_AB z hz).2.2.2.2.2.1,
    (hΓ_AB z hz).2.2.2.2.2.2.1, (hΓ_AB z hz).2.2.2.2.2.2.2,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  have htr_z : χ22 z + χ33 z = 2 * pderiv4 1 φ z / φ z := by
    simpa [hpz_eq] using htr_χ z hz
  have hφ_ne : φ z ≠ 0 := ne_of_gt (hφ_pos z hz)
  have hΩ_ne : Ω₀ z ≠ 0 := ne_of_gt (hΩ₀_pos z hz)
  rw [hpz_eq]
  calc
    (0 - pderiv4 1 (fun z => christoffel4 g z 2 2 1) z +
        (χ22 z * (2 * pderiv4 1 Ω₀ z / Ω₀ z) + (0 - χ22 z * χ22 z) + (0 - χ23 z * χ32 z))) +
      (0 - pderiv4 1 (fun z => christoffel4 g z 3 3 1) z +
        (χ33 z * (2 * pderiv4 1 Ω₀ z / Ω₀ z) + (0 - χ32 z * χ23 z) + (0 - χ33 z * χ33 z)))
      = -(pderiv4 1 (fun w => christoffel4 g w 2 2 1) z +
            pderiv4 1 (fun w => christoffel4 g w 3 3 1) z) +
          (2 * pderiv4 1 Ω₀ z / Ω₀ z) * (χ22 z + χ33 z) -
          (χ22 z ^ 2 + 2 * χ23 z * χ32 z + χ33 z ^ 2) := by ring
    _ = -(2 / φ z) *
          (pderiv4 1 (pderiv4 1 φ) z -
            (2 * pderiv4 1 Ω₀ z / Ω₀ z) * pderiv4 1 φ z +
            (1 / 8 : ℝ) * sphereMetricVShearSq4 m22 m23 m33 z * φ z) := by
          rw [hp1_tr, htr_z, hsq_χ]
          field_simp [hφ_ne, hΩ_ne]
          ring

/-! #### `C³` Twice-Contracted Second Bianchi Identity and Null-Hypersurface Transverse Constraints -/

lemma covDerivRicci4_eq_ricciDerivative (h : Sym2Field4) (x : Vec4) (α μ ν : Fin 4) :
    covDerivRicci4 h x α μ ν =
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h x μ α ν := by
  unfold covDerivRicci4 TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative
  rw [Finset.sum_add_distrib]
  ring

lemma pderiv4_sub_const_coord4 (α m : Fin 4) (x u : Vec4) :
    pderiv4 m (fun w : Vec4 => w α - x α) u = if α = m then 1 else 0 := by
  have hd : HasFDerivAt (fun w : Vec4 => coordCLM4 α w - x α) (coordCLM4 α) u :=
    (coordCLM4 α).hasFDerivAt.sub_const (x α)
  change fderiv ℝ (fun w : Vec4 => coordCLM4 α w - x α) u (basisVec4 m) = _
  rw [hd.fderiv]
  fin_cases α <;> fin_cases m <;> simp [coordCLM4, basisVec4_apply]

/-- Pointwise agreement of 0-, 1-, 2-, and 3-jets at `x` implies equality of `ricciDerivative`
(and `covDerivRicci4`) at `x` for any `C³` metrics nondegenerate near `x`. -/
private lemma ricciDerivative_eq_of_jet3_eq {h₁ h₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc₁ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₁ w p q) U)
    (hc₂ : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h₂ w p q) U)
    (hdet₁ : ∀ w ∈ U, (h₁ w).det ≠ 0)
    (hdet₂ : ∀ w ∈ U, (h₂ w).det ≠ 0)
    {x : Vec4} (hx : x ∈ U)
    (h0 : h₁ x = h₂ x)
    (h1 : ∀ a p q : Fin 4, pderiv4 a (fun w => h₁ w p q) x = pderiv4 a (fun w => h₂ w p q) x)
    (h2 : ∀ a b p q : Fin 4,
      pderiv4 a (pderiv4 b (fun w => h₁ w p q)) x =
        pderiv4 a (pderiv4 b (fun w => h₂ w p q)) x)
    (h3 : ∀ a b c p q : Fin 4,
      pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₁ w p q))) x =
        pderiv4 a (pderiv4 b (pderiv4 c (fun w => h₂ w p q))) x)
    (b i k : Fin 4) :
    TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h₁ x b i k =
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h₂ x b i k := by
  have hj2 : MetricJet2EqAt4 h₁ h₂ x := ⟨h0, h1, h2⟩
  have hΓ_eq : ∀ σ p q : Fin 4, christoffel4 h₁ x σ p q = christoffel4 h₂ x σ p q :=
    christoffel4_eq_of_jet2_eq hj2
  have hca₁ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₁ w p q) x :=
    fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hx)
  have hca₂ : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h₂ w p q) x :=
    fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hx)
  have hric_eq : ∀ p q : Fin 4, ricci4 h₁ x p q = ricci4 h₂ x p q :=
    ricci4_eq_of_jet2_eq
      (fun r s => (hca₁ r s).of_le (by norm_num))
      (fun r s => (hca₂ r s).of_le (by norm_num))
      (hdet₁ x hx) hj2
  have hpΓ_eq : ∀ α σ p q : Fin 4,
      pderiv4 α (fun w => christoffel4 h₁ w σ p q) x =
        pderiv4 α (fun w => christoffel4 h₂ w σ p q) x :=
    fun α σ p q => pderiv4_christoffel4_eq_of_jet2_eq
      (fun r s => (hca₁ r s).of_le (by norm_num))
      (fun r s => (hca₂ r s).of_le (by norm_num))
      (hdet₁ x hx) hj2 α σ p q
  have hΓ₁_cd : ∀ σ p q : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₁ w σ p q) U :=
    fun σ p q => contDiffOn_christoffel4_nat 2 hU hc₁ hdet₁ σ p q
  have hΓ₂_cd : ∀ σ p q : Fin 4, ContDiffOn ℝ 2 (fun w => christoffel4 h₂ w σ p q) U :=
    fun σ p q => contDiffOn_christoffel4_nat 2 hU hc₂ hdet₂ σ p q
  have hp2Γ_eq : ∀ α β σ a c : Fin 4,
      pderiv4 α (pderiv4 β (fun w => christoffel4 h₁ w σ a c)) x =
        pderiv4 α (pderiv4 β (fun w => christoffel4 h₂ w σ a c)) x := by
    intro α β σ a c
    let C₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₁ u c ρ) w + pderiv4 c (fun u => h₁ u a ρ) w -
        pderiv4 ρ (fun u => h₁ u a c) w
    let C₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 a (fun u => h₂ u c ρ) w + pderiv4 c (fun u => h₂ u a ρ) w -
        pderiv4 ρ (fun u => h₂ u a c) w
    let DC₁ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 β (pderiv4 a (fun u => h₁ u c ρ)) w +
        pderiv4 β (pderiv4 c (fun u => h₁ u a ρ)) w -
        pderiv4 β (pderiv4 ρ (fun u => h₁ u a c)) w
    let DC₂ : Fin 4 → Vec4 → ℝ := fun ρ w =>
      pderiv4 β (pderiv4 a (fun u => h₂ u c ρ)) w +
        pderiv4 β (pderiv4 c (fun u => h₂ u a ρ)) w -
        pderiv4 β (pderiv4 ρ (fun u => h₂ u a c)) w
    have hev₁ : pderiv4 β (fun w => christoffel4 h₁ w σ a c) =ᶠ[𝓝 x]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ) w * C₁ ρ w + (h₁ w)⁻¹ σ ρ * DC₁ ρ w) := by
      filter_upwards [hU.mem_nhds hx] with w hw
      have hcw : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun u => h₁ u p q) w :=
        fun p q => (hc₁ p q).contDiffAt (hU.mem_nhds hw)
      have hdw : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) w :=
        fun p q => (hcw p q).differentiableAt (by norm_num)
      have huw : IsUnit (h₁ w).det := isUnit_iff_ne_zero.mpr (hdet₁ w hw)
      have dinvw : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ σ ρ) w :=
        fun ρ => differentiableAt_matrix_inv_entry4 hdw huw σ ρ
      have d1w : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) w :=
        fun m p q => (contDiffAt_pderiv4 (n := 1) m (hcw p q) (by norm_num)).differentiableAt one_ne_zero
      unfold christoffel4
      rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) (1 / 2 : ℝ) β]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) β]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c)) β,
        pderiv4_sub ((d1w a c ρ).fun_add (d1w c a ρ)) (d1w ρ a c) β,
        pderiv4_add (d1w a c ρ) (d1w c a ρ) β]
    have hev₂ : pderiv4 β (fun w => christoffel4 h₂ w σ a c) =ᶠ[𝓝 x]
        fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ) w * C₂ ρ w + (h₂ w)⁻¹ σ ρ * DC₂ ρ w) := by
      filter_upwards [hU.mem_nhds hx] with w hw
      have hcw : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun u => h₂ u p q) w :=
        fun p q => (hc₂ p q).contDiffAt (hU.mem_nhds hw)
      have hdw : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) w :=
        fun p q => (hcw p q).differentiableAt (by norm_num)
      have huw : IsUnit (h₂ w).det := isUnit_iff_ne_zero.mpr (hdet₂ w hw)
      have dinvw : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ σ ρ) w :=
        fun ρ => differentiableAt_matrix_inv_entry4 hdw huw σ ρ
      have d1w : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) w :=
        fun m p q => (contDiffAt_pderiv4 (n := 1) m (hcw p q) (by norm_num)).differentiableAt one_ne_zero
      unfold christoffel4
      rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) (1 / 2 : ℝ) β]
      congr 1
      rw [pderiv4_sum Finset.univ (fun ρ _ =>
          (dinvw ρ).fun_mul (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c))) β]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_mul (dinvw ρ) (((d1w a c ρ).fun_add (d1w c a ρ)).fun_sub (d1w ρ a c)) β,
        pderiv4_sub ((d1w a c ρ).fun_add (d1w c a ρ)) (d1w ρ a c) β,
        pderiv4_add (d1w a c ρ) (d1w c a ρ) β]
    have hd₁ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₁ u p q) x :=
      fun p q => (hca₁ p q).differentiableAt (by norm_num)
    have hd₂ : ∀ p q : Fin 4, DifferentiableAt ℝ (fun u => h₂ u p q) x :=
      fun p q => (hca₂ p q).differentiableAt (by norm_num)
    have hu₁ : IsUnit (h₁ x).det := isUnit_iff_ne_zero.mpr (hdet₁ x hx)
    have hu₂ : IsUnit (h₂ x).det := isUnit_iff_ne_zero.mpr (hdet₂ x hx)
    have dinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ σ ρ) x :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₁ hu₁ σ ρ
    have dinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ σ ρ) x :=
      fun ρ => differentiableAt_matrix_inv_entry4 hd₂ hu₂ σ ρ
    have dpinv₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ)) x :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₁ p q).of_le (by norm_num)) (hdet₁ x hx) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have dpinv₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ)) x :=
      fun ρ => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_matrix_inv_entry4 (n := 2)
          (fun p q => (hca₂ p q).of_le (by norm_num)) (hdet₂ x hx) σ ρ)
        (by norm_num)).differentiableAt one_ne_zero
    have d1_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₁ u p q)) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₁ p q) (by norm_num)).differentiableAt one_ne_zero
    have d1_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 m (fun u => h₂ u p q)) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) m (hca₂ p q) (by norm_num)).differentiableAt one_ne_zero
    have d2_1 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 β (pderiv4 m (fun u => h₁ u p q))) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_pderiv4 (n := 2) m (hca₁ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have d2_2 : ∀ m p q : Fin 4, DifferentiableAt ℝ (pderiv4 β (pderiv4 m (fun u => h₂ u p q))) x :=
      fun m p q => (contDiffAt_pderiv4 (n := 1) β
        (contDiffAt_pderiv4 (n := 2) m (hca₂ p q) (by norm_num))
        (by norm_num)).differentiableAt one_ne_zero
    have dC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₁ ρ) x :=
      fun ρ => ((d1_1 a c ρ).fun_add (d1_1 c a ρ)).fun_sub (d1_1 ρ a c)
    have dC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (C₂ ρ) x :=
      fun ρ => ((d1_2 a c ρ).fun_add (d1_2 c a ρ)).fun_sub (d1_2 ρ a c)
    have dDC₁ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₁ ρ) x :=
      fun ρ => ((d2_1 a c ρ).fun_add (d2_1 c a ρ)).fun_sub (d2_1 ρ a c)
    have dDC₂ : ∀ ρ : Fin 4, DifferentiableAt ℝ (DC₂ ρ) x :=
      fun ρ => ((d2_2 a c ρ).fun_add (d2_2 c a ρ)).fun_sub (d2_2 ρ a c)
    rw [pderiv4_eq_of_eventuallyEq hev₁ α, pderiv4_eq_of_eventuallyEq hev₂ α,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) (1 / 2 : ℝ) α,
      pderiv4_const_mul (DifferentiableAt.fun_sum fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) (1 / 2 : ℝ) α]
    congr 1
    rw [pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₁ ρ).fun_mul (dC₁ ρ)).fun_add ((dinv₁ ρ).fun_mul (dDC₁ ρ))) α,
      pderiv4_sum Finset.univ (fun ρ _ =>
        ((dpinv₂ ρ).fun_mul (dC₂ ρ)).fun_add ((dinv₂ ρ).fun_mul (dDC₂ ρ))) α]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((dpinv₁ ρ).fun_mul (dC₁ ρ)) ((dinv₁ ρ).fun_mul (dDC₁ ρ)) α,
      pderiv4_add ((dpinv₂ ρ).fun_mul (dC₂ ρ)) ((dinv₂ ρ).fun_mul (dDC₂ ρ)) α,
      pderiv4_mul (dpinv₁ ρ) (dC₁ ρ) α, pderiv4_mul (dpinv₂ ρ) (dC₂ ρ) α,
      pderiv4_mul (dinv₁ ρ) (dDC₁ ρ) α, pderiv4_mul (dinv₂ ρ) (dDC₂ ρ) α]
    have hpi_eq : ∀ m r s : Fin 4,
        pderiv4 m (fun u => (h₁ u)⁻¹ r s) x = pderiv4 m (fun u => (h₂ u)⁻¹ r s) x := fun m r s => by
      rw [pderiv4_matrix_inv_entry4 hu₁ hd₁ m r s, pderiv4_matrix_inv_entry4 hu₂ hd₂ m r s]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [h0, h1 m p q]
    have hp2i_eq : pderiv4 α (pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ)) x =
        pderiv4 α (pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ)) x := by
      have hevi₁ : pderiv4 β (fun u => (h₁ u)⁻¹ σ ρ) =ᶠ[𝓝 x]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₁ u)⁻¹ σ p * pderiv4 β (fun y => h₁ y p q) u * (h₁ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hx] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₁ u hu))
          (fun p q => (((hc₁ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) β σ ρ
      have hevi₂ : pderiv4 β (fun u => (h₂ u)⁻¹ σ ρ) =ᶠ[𝓝 x]
          fun u => - ∑ p : Fin 4, ∑ q : Fin 4,
            (h₂ u)⁻¹ σ p * pderiv4 β (fun y => h₂ y p q) u * (h₂ u)⁻¹ q ρ := by
        filter_upwards [hU.mem_nhds hx] with u hu
        exact pderiv4_matrix_inv_entry4 (isUnit_iff_ne_zero.mpr (hdet₂ u hu))
          (fun p q => (((hc₂ p q).contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num))) β σ ρ
      rw [pderiv4_eq_of_eventuallyEq hevi₁ α, pderiv4_eq_of_eventuallyEq hevi₂ α,
        pderiv4_neg, pderiv4_neg]
      congr 1
      have di₁ : ∀ r s : Fin 4, DifferentiableAt ℝ (fun u => (h₁ u)⁻¹ r s) x :=
        fun r s => differentiableAt_matrix_inv_entry4 hd₁ hu₁ r s
      have di₂ : ∀ r s : Fin 4, DifferentiableAt ℝ (fun u => (h₂ u)⁻¹ r s) x :=
        fun r s => differentiableAt_matrix_inv_entry4 hd₂ hu₂ r s
      rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₁ σ p).fun_mul (d1_1 β p q)).fun_mul (di₁ q ρ)) α,
        pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
          ((di₂ σ p).fun_mul (d1_2 β p q)).fun_mul (di₂ q ρ)) α]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pderiv4_sum Finset.univ (fun q _ => ((di₁ σ p).fun_mul (d1_1 β p q)).fun_mul (di₁ q ρ)) α,
        pderiv4_sum Finset.univ (fun q _ => ((di₂ σ p).fun_mul (d1_2 β p q)).fun_mul (di₂ q ρ)) α]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv4_mul ((di₁ σ p).fun_mul (d1_1 β p q)) (di₁ q ρ) α,
        pderiv4_mul ((di₂ σ p).fun_mul (d1_2 β p q)) (di₂ q ρ) α,
        pderiv4_mul (di₁ σ p) (d1_1 β p q) α, pderiv4_mul (di₂ σ p) (d1_2 β p q) α,
        hpi_eq α σ p, hpi_eq α q ρ, h0, h1 β p q, h2 α β p q]
    have hC_eq : C₁ ρ x = C₂ ρ x := by
      dsimp [C₁, C₂]; rw [h1 a c ρ, h1 c a ρ, h1 ρ a c]
    have hDC_eq : DC₁ ρ x = DC₂ ρ x := by
      dsimp [DC₁, DC₂]; rw [h2 β a c ρ, h2 β c a ρ, h2 β ρ a c]
    have hpC_eq : pderiv4 α (C₁ ρ) x = pderiv4 α (C₂ ρ) x := by
      dsimp [C₁, C₂]
      rw [pderiv4_sub ((d1_1 a c ρ).fun_add (d1_1 c a ρ)) (d1_1 ρ a c) α,
        pderiv4_sub ((d1_2 a c ρ).fun_add (d1_2 c a ρ)) (d1_2 ρ a c) α,
        pderiv4_add (d1_1 a c ρ) (d1_1 c a ρ) α, pderiv4_add (d1_2 a c ρ) (d1_2 c a ρ) α,
        h2 α a c ρ, h2 α c a ρ, h2 α ρ a c]
    have hpDC_eq : pderiv4 α (DC₁ ρ) x = pderiv4 α (DC₂ ρ) x := by
      dsimp [DC₁, DC₂]
      rw [pderiv4_sub ((d2_1 a c ρ).fun_add (d2_1 c a ρ)) (d2_1 ρ a c) α,
        pderiv4_sub ((d2_2 a c ρ).fun_add (d2_2 c a ρ)) (d2_2 ρ a c) α,
        pderiv4_add (d2_1 a c ρ) (d2_1 c a ρ) α, pderiv4_add (d2_2 a c ρ) (d2_2 c a ρ) α,
        h3 α β a c ρ, h3 α β c a ρ, h3 α β ρ a c]
    rw [hp2i_eq, hC_eq, hpi_eq β σ ρ, hpC_eq, hpi_eq α σ ρ, hDC_eq, h0, hpDC_eq]
  have hdΓ₁ : ∀ σ p q : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₁ w σ p q) x :=
    fun σ p q => ((hΓ₁_cd σ p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hdΓ₂ : ∀ σ p q : Fin 4, DifferentiableAt ℝ (fun w => christoffel4 h₂ w σ p q) x :=
    fun σ p q => ((hΓ₂_cd σ p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hdpΓ₁ : ∀ α σ p q : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₁ w σ p q)) x :=
    fun α σ p q => (contDiffAt_pderiv4 (n := 1) α ((hΓ₁_cd σ p q).contDiffAt (hU.mem_nhds hx))
      (by norm_num)).differentiableAt one_ne_zero
  have hdpΓ₂ : ∀ α σ p q : Fin 4,
      DifferentiableAt ℝ (pderiv4 α (fun w => christoffel4 h₂ w σ p q)) x :=
    fun α σ p q => (contDiffAt_pderiv4 (n := 1) α ((hΓ₂_cd σ p q).contDiffAt (hU.mem_nhds hx))
      (by norm_num)).differentiableAt one_ne_zero
  have hpric_eq : pderiv4 i (fun z => ricci4 h₁ z b k) x =
      pderiv4 i (fun z => ricci4 h₂ z b k) x := by
    unfold ricci4 riemann4
    have dq₁ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₁ w σ σ lam * christoffel4 h₁ w lam k b -
            christoffel4 h₁ w σ k lam * christoffel4 h₁ w lam σ b)) x := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b)).fun_sub
          ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)))
    have dq₂ : ∀ σ : Fin 4, DifferentiableAt ℝ
        (fun w => ∑ lam : Fin 4,
          (christoffel4 h₂ w σ σ lam * christoffel4 h₂ w lam k b -
            christoffel4 h₂ w σ k lam * christoffel4 h₂ w lam σ b)) x := fun σ =>
      DifferentiableAt.fun_sum fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b)).fun_sub
          ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)))
    rw [pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₁ σ σ k b).fun_sub (hdpΓ₁ k σ σ b)).fun_add (dq₁ σ))) i,
      pderiv4_sum Finset.univ (fun σ _ =>
        (((hdpΓ₂ σ σ k b).fun_sub (hdpΓ₂ k σ σ b)).fun_add (dq₂ σ))) i]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_add ((hdpΓ₁ σ σ k b).fun_sub (hdpΓ₁ k σ σ b)) (dq₁ σ) i,
      pderiv4_add ((hdpΓ₂ σ σ k b).fun_sub (hdpΓ₂ k σ σ b)) (dq₂ σ) i,
      pderiv4_sub (hdpΓ₁ σ σ k b) (hdpΓ₁ k σ σ b) i,
      pderiv4_sub (hdpΓ₂ σ σ k b) (hdpΓ₂ k σ σ b) i,
      hp2Γ_eq i σ σ k b, hp2Γ_eq i k σ σ b,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b)).fun_sub
          ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)))) i,
      pderiv4_sum Finset.univ (fun lam _ =>
        (((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b)).fun_sub
          ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)))) i]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv4_sub ((hdΓ₁ σ σ lam).fun_mul (hdΓ₁ lam k b))
        ((hdΓ₁ σ k lam).fun_mul (hdΓ₁ lam σ b)) i,
      pderiv4_sub ((hdΓ₂ σ σ lam).fun_mul (hdΓ₂ lam k b))
        ((hdΓ₂ σ k lam).fun_mul (hdΓ₂ lam σ b)) i,
      pderiv4_mul (hdΓ₁ σ σ lam) (hdΓ₁ lam k b) i,
      pderiv4_mul (hdΓ₂ σ σ lam) (hdΓ₂ lam k b) i,
      pderiv4_mul (hdΓ₁ σ k lam) (hdΓ₁ lam σ b) i,
      pderiv4_mul (hdΓ₂ σ k lam) (hdΓ₂ lam σ b) i,
      hΓ_eq σ σ lam, hΓ_eq lam k b, hΓ_eq σ k lam, hΓ_eq lam σ b,
      hpΓ_eq i σ σ lam, hpΓ_eq i lam k b, hpΓ_eq i σ k lam, hpΓ_eq i lam σ b]
  unfold TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative
  rw [hpric_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hΓ_eq s i b, hΓ_eq s i k, hric_eq s k, hric_eq b s]

/-- **`C³` Twice-Contracted Second Bianchi Identity in Coordinates**:
Transfers `HarmonicGauge.twice_contracted_native` from `C^∞` to `C³` symmetric nondegenerate
metrics at any point `x ∈ O` by osculating `h` at `x` with its symmetric degree-3 Taylor
polynomial `h_poly` (which is `C^∞` everywhere and nondegenerate on an open neighborhood of `x`). -/
theorem twice_contracted_native_c3 {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀ a b : Fin 4, ContDiffOn ℝ 3 (fun z => h z a b) O)
    (sy : ∀ z ∈ O, (h z).IsSymm) (det : ∀ z ∈ O, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ O) (j : Fin 4) :
    2 * (∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x i b j) =
      ∑ b : Fin 4, ∑ i : Fin 4, ((h x)⁻¹) b i * covDerivRicci4 h x j b i := by
  let d : Fin 4 → Vec4 → ℝ := fun α w => w α - x α
  have hd_cd : ∀ (r : WithTop ℕ∞) (α : Fin 4), ContDiff ℝ r (d α) :=
    fun r α => (coordCLM4 α).contDiff.sub contDiff_const
  have hd_diff : ∀ (α : Fin 4) (u : Vec4), DifferentiableAt ℝ (d α) u :=
    fun α u => (hd_cd (1 : ℕ) α).differentiable one_ne_zero u
  let c0 : Fin 4 → Fin 4 → ℝ := fun p q => h x p q
  let c1 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α p q => pderiv4 α (fun w => h w p q) x
  let c2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β p q => pderiv4 α (pderiv4 β (fun w => h w p q)) x
  let c3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β γ p q => pderiv4 α (pderiv4 β (pderiv4 γ (fun w => h w p q))) x
  have hca : ∀ p q : Fin 4, ContDiffAt ℝ 3 (fun w => h w p q) x :=
    fun p q => (sm p q).contDiffAt (op.mem_nhds hx)
  -- Symmetry of `c0, c1, c2, c3` in `(p, q)` and in derivative slots `(α, β, γ)`:
  have hc0_pq : ∀ p q : Fin 4, c0 q p = c0 p q :=
    fun p q => congr_fun (congr_fun (sy x hx) p) q
  have h_pq_ev : ∀ p q : Fin 4, (fun w => h w q p) =ᶠ[𝓝 x] fun w => h w p q := fun p q => by
    filter_upwards [op.mem_nhds hx] with w hw using congr_fun (congr_fun (sy w hw) p) q
  have hc1_pq : ∀ α p q : Fin 4, c1 α q p = c1 α p q :=
    fun α p q => pderiv4_eq_of_eventuallyEq (h_pq_ev p q) α
  have hc2_pq : ∀ α β p q : Fin 4, c2 α β q p = c2 α β p q := fun α β p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ β
    filter_upwards [op.mem_nhds hw] with u hu using congr_fun (congr_fun (sy u hu) p) q
  have hc3_pq : ∀ α β γ p q : Fin 4, c3 α β γ q p = c3 α β γ p q := fun α β γ p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    refine pderiv4_eq_of_eventuallyEq ?_ β
    filter_upwards [op.mem_nhds hw] with u hu
    refine pderiv4_eq_of_eventuallyEq ?_ γ
    filter_upwards [op.mem_nhds hu] with y hy using congr_fun (congr_fun (sy y hy) p) q
  have hc2_sym : ∀ α β p q : Fin 4, c2 β α p q = c2 α β p q :=
    fun α β p q => pderiv4_comm β α ((hca p q).of_le (by norm_num))
  have hc3_12 : ∀ α β γ p q : Fin 4, c3 β α γ p q = c3 α β γ p q := fun α β γ p q =>
    pderiv4_comm β α (contDiffAt_pderiv4 (n := 2) γ (hca p q) (by norm_num))
  have hc3_23 : ∀ α β γ p q : Fin 4, c3 α γ β p q = c3 α β γ p q := fun α β γ p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ α
    filter_upwards [op.mem_nhds hx] with w hw
    exact pderiv4_comm γ β (((sm p q).contDiffAt (op.mem_nhds hw)).of_le (by norm_num))
  -- Define the degree-3 Taylor polynomial metric `P`:
  let P : Sym2Field4 := fun w => Matrix.of fun p q =>
    c0 p q + (∑ α : Fin 4, c1 α p q * d α w) +
      (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) +
      (1 / 6 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        c3 α β γ p q * (d α w * d β w * d γ w))
  have hP_sym : ∀ w : Vec4, (P w).IsSymm := fun w => by
    ext p q
    simp only [P, Matrix.transpose_apply, Matrix.of_apply, hc0_pq p q]
    have hs1 : (∑ α : Fin 4, c1 α q p * d α w) = ∑ α : Fin 4, c1 α p q * d α w :=
      Finset.sum_congr rfl fun α _ => by rw [hc1_pq α p q]
    have hs2 : (∑ α : Fin 4, ∑ β : Fin 4, c2 α β q p * (d α w * d β w)) =
        ∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hc2_pq α β p q]
    have hs3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ q p * (d α w * d β w * d γ w)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun γ _ => by rw [hc3_pq α β γ p q]
    rw [hs1, hs2, hs3]
  have hP_smooth : ∀ p q : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun w => P w p q) := fun p q => by
    simp only [P, Matrix.of_apply]
    refine ((contDiff_const.add (ContDiff.sum fun α _ => contDiff_const.mul (hd_cd _ α))).add
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        contDiff_const.mul ((hd_cd _ α).mul (hd_cd _ β))))).add
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        ContDiff.sum fun γ _ =>
          contDiff_const.mul (((hd_cd _ α).mul (hd_cd _ β)).mul (hd_cd _ γ))))
  -- Evaluate 1st, 2nd, and 3rd partial derivatives of `P` globally on `Vec4`:
  have hp1_P : ∀ (m p q : Fin 4) (u : Vec4),
      pderiv4 m (fun w => P w p q) u =
        c1 m p q + (∑ α : Fin 4, c2 m α p q * d α u) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u)) := by
    intro m p q u
    have hfn : (fun w => P w p q) = fun w =>
        c0 p q + (∑ α : Fin 4, c1 α p q * d α w) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) +
          (1 / 6 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            c3 α β γ p q * (d α w * d β w * d γ w)) := rfl
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c1 α p q * d α w) u :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α u).const_mul _
    have ds2 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul _
    have ds3 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          c3 α β γ p q * (d α w * d β w * d γ w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul _
    rw [hfn,
      pderiv4_add (((differentiableAt_const _).fun_add ds1).fun_add (ds2.const_mul _))
        (ds3.const_mul _) m,
      pderiv4_add ((differentiableAt_const _).fun_add ds1) (ds2.const_mul _) m,
      pderiv4_add (differentiableAt_const _) ds1 m,
      pderiv4_const, zero_add,
      pderiv4_const_mul ds2 (1 / 2 : ℝ) m,
      pderiv4_const_mul ds3 (1 / 6 : ℝ) m,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α u).const_mul (c1 α p q)) m,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c2 α β p q)) m,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
    have ht1 : (∑ α : Fin 4, pderiv4 m (fun w => c1 α p q * d α w) u) = c1 m p q := by
      have hcongr : ∀ α : Fin 4,
          pderiv4 m (fun w => c1 α p q * d α w) u = if α = m then c1 m p q else 0 := fun α => by
        rw [pderiv4_const_mul (hd_diff α u) (c1 α p q) m]
        dsimp [d]
        rw [pderiv4_sub_const_coord4 α m x u]
        split_ifs with hα
        · subst hα; ring
        · ring
      simp [hcongr]
    have ht2 : (1 / 2 : ℝ) *
        (∑ α : Fin 4, pderiv4 m (fun w => ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u) =
        ∑ α : Fin 4, c2 m α p q * d α u := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m (fun w => ∑ β : Fin 4, c2 α β p q * (d α w * d β w)) u =
            (if α = m then ∑ β : Fin 4, c2 m β p q * d β u else 0) + c2 α m p q * d α u := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ =>
          ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c2 α β p q)) m]
        have hterm : ∀ β : Fin 4,
            pderiv4 m (fun w => c2 α β p q * (d α w * d β w)) u =
              (if α = m then c2 m β p q * d β u else 0) +
                (if β = m then c2 α m p q * d α u else 0) := fun β => by
          rw [pderiv4_const_mul ((hd_diff α u).fun_mul (hd_diff β u)) (c2 α β p q) m,
            pderiv4_mul (hd_diff α u) (hd_diff β u) m]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m x u, pderiv4_sub_const_coord4 β m x u]
          by_cases hα : α = m <;> by_cases hβ : β = m
          · simp [hα, hβ]; ring
          · simp [hα, hβ]
          · simp [hα, hβ]
          · simp [hα, hβ]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hα : α = m <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hsum_r : (∑ α : Fin 4, c2 α m p q * d α u) = ∑ α : Fin 4, c2 m α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc2_sym m α p q]
      simp [hsum_r]
      ring
    have ht3 : (1 / 6 : ℝ) *
        (∑ α : Fin 4, pderiv4 m
          (fun w => ∑ β : Fin 4, ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w)) u) =
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u)) := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m (fun w => ∑ β : Fin 4, ∑ γ : Fin 4,
            c3 α β γ p q * (d α w * d β w * d γ w)) u =
          (if α = m then ∑ β : Fin 4, ∑ γ : Fin 4, c3 m β γ p q * (d β u * d γ u) else 0) +
            (∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u)) +
            (∑ β : Fin 4, c3 α β m p q * (d α u * d β u)) := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ => DifferentiableAt.fun_sum fun γ _ =>
          (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
        have hinner2 : ∀ β : Fin 4,
            pderiv4 m (fun w => ∑ γ : Fin 4, c3 α β γ p q * (d α w * d β w * d γ w)) u =
            (if α = m then ∑ γ : Fin 4, c3 m β γ p q * (d β u * d γ u) else 0) +
              (if β = m then ∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u) else 0) +
              c3 α β m p q * (d α u * d β u) := by
          intro β
          rw [pderiv4_sum Finset.univ (fun γ _ =>
            (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u)).const_mul (c3 α β γ p q)) m]
          have hterm : ∀ γ : Fin 4,
              pderiv4 m (fun w => c3 α β γ p q * (d α w * d β w * d γ w)) u =
              (if α = m then c3 m β γ p q * (d β u * d γ u) else 0) +
                (if β = m then c3 α m γ p q * (d α u * d γ u) else 0) +
                (if γ = m then c3 α β m p q * (d α u * d β u) else 0) := fun γ => by
            rw [pderiv4_const_mul (((hd_diff α u).fun_mul (hd_diff β u)).fun_mul (hd_diff γ u))
                (c3 α β γ p q) m,
              pderiv4_mul ((hd_diff α u).fun_mul (hd_diff β u)) (hd_diff γ u) m,
              pderiv4_mul (hd_diff α u) (hd_diff β u) m]
            dsimp [d]
            rw [pderiv4_sub_const_coord4 α m x u, pderiv4_sub_const_coord4 β m x u,
              pderiv4_sub_const_coord4 γ m x u]
            by_cases hα : α = m <;> by_cases hβ : β = m <;> by_cases hγ : γ = m <;>
              simp [hα, hβ, hγ] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · congr 1
            · by_cases hα : α = m <;> simp [hα]
            · by_cases hβ : β = m <;> simp [hβ]
          · simp
        simp_rw [hinner2, Finset.sum_add_distrib]
        congr 1
        congr 1
        · by_cases hα : α = m <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hs_mid : (∑ α : Fin 4, ∑ γ : Fin 4, c3 α m γ p q * (d α u * d γ u)) =
          ∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hc3_12 m α β p q]
      have hs_last : (∑ α : Fin 4, ∑ β : Fin 4, c3 α β m p q * (d α u * d β u)) =
          ∑ α : Fin 4, ∑ β : Fin 4, c3 m α β p q * (d α u * d β u) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
          rw [hc3_23 α m β p q, hc3_12 m α β p q]
      simp [hs_mid, hs_last]
      ring
    rw [ht1, ht2, ht3]
  have hp2_P : ∀ (m₁ m₂ p q : Fin 4) (u : Vec4),
      pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q)) u =
        c2 m₁ m₂ p q + ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u := by
    intro m₁ m₂ p q u
    have hfn : pderiv4 m₂ (fun w => P w p q) = fun w =>
        c1 m₂ p q + (∑ α : Fin 4, c2 m₂ α p q * d α w) +
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) := by
      ext w; exact hp1_P m₂ p q w
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c2 m₂ α p q * d α w) u :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α u).const_mul _
    have ds2 : DifferentiableAt ℝ
        (fun w => ∑ α : Fin 4, ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u :=
      DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul _
    rw [hfn,
      pderiv4_add ((differentiableAt_const _).fun_add ds1) (ds2.const_mul _) m₁,
      pderiv4_add (differentiableAt_const _) ds1 m₁,
      pderiv4_const, zero_add,
      pderiv4_const_mul ds2 (1 / 2 : ℝ) m₁,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α u).const_mul (c2 m₂ α p q)) m₁,
      pderiv4_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c3 m₂ α β p q)) m₁]
    have ht1 : (∑ α : Fin 4, pderiv4 m₁ (fun w => c2 m₂ α p q * d α w) u) = c2 m₁ m₂ p q := by
      have hcongr : ∀ α : Fin 4,
          pderiv4 m₁ (fun w => c2 m₂ α p q * d α w) u = if α = m₁ then c2 m₂ m₁ p q else 0 :=
        fun α => by
          rw [pderiv4_const_mul (hd_diff α u) (c2 m₂ α p q) m₁]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m₁ x u]
          split_ifs with hα
          · subst hα; ring
          · ring
      simp [hcongr, hc2_sym m₁ m₂ p q]
    have ht2 : (1 / 2 : ℝ) *
        (∑ α : Fin 4, pderiv4 m₁ (fun w => ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u) =
        ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u := by
      have hinner : ∀ α : Fin 4,
          pderiv4 m₁ (fun w => ∑ β : Fin 4, c3 m₂ α β p q * (d α w * d β w)) u =
            (if α = m₁ then ∑ β : Fin 4, c3 m₂ m₁ β p q * d β u else 0) +
              c3 m₂ α m₁ p q * d α u := by
        intro α
        rw [pderiv4_sum Finset.univ (fun β _ =>
          ((hd_diff α u).fun_mul (hd_diff β u)).const_mul (c3 m₂ α β p q)) m₁]
        have hterm : ∀ β : Fin 4,
            pderiv4 m₁ (fun w => c3 m₂ α β p q * (d α w * d β w)) u =
              (if α = m₁ then c3 m₂ m₁ β p q * d β u else 0) +
                (if β = m₁ then c3 m₂ α m₁ p q * d α u else 0) := fun β => by
          rw [pderiv4_const_mul ((hd_diff α u).fun_mul (hd_diff β u)) (c3 m₂ α β p q) m₁,
            pderiv4_mul (hd_diff α u) (hd_diff β u) m₁]
          dsimp [d]
          rw [pderiv4_sub_const_coord4 α m₁ x u, pderiv4_sub_const_coord4 β m₁ x u]
          by_cases hα : α = m₁ <;> by_cases hβ : β = m₁
          · simp [hα, hβ]; ring
          · simp [hα, hβ]
          · simp [hα, hβ]
          · simp [hα, hβ]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · by_cases hα : α = m₁ <;> simp [hα]
        · simp
      simp_rw [hinner, Finset.sum_add_distrib]
      have hs1 : (∑ β : Fin 4, c3 m₂ m₁ β p q * d β u) =
          ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc3_12 m₁ m₂ α p q]
      have hs2 : (∑ α : Fin 4, c3 m₂ α m₁ p q * d α u) =
          ∑ α : Fin 4, c3 m₁ m₂ α p q * d α u :=
        Finset.sum_congr rfl fun α _ => by rw [hc3_23 m₂ m₁ α p q, hc3_12 m₁ m₂ α p q]
      simp [hs1, hs2]
      ring
    rw [ht1, ht2]
  have hp3_P : ∀ (m₀ m₁ m₂ p q : Fin 4),
      pderiv4 m₀ (pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q))) x = c3 m₀ m₁ m₂ p q := by
    intro m₀ m₁ m₂ p q
    have hfn : pderiv4 m₁ (pderiv4 m₂ (fun w => P w p q)) = fun w =>
        c2 m₁ m₂ p q + ∑ α : Fin 4, c3 m₁ m₂ α p q * d α w := by
      ext w; exact hp2_P m₁ m₂ p q w
    have ds1 : DifferentiableAt ℝ (fun w => ∑ α : Fin 4, c3 m₁ m₂ α p q * d α w) x :=
      DifferentiableAt.fun_sum fun α _ => (hd_diff α x).const_mul _
    rw [hfn, pderiv4_add (differentiableAt_const _) ds1 m₀, pderiv4_const, zero_add,
      pderiv4_sum Finset.univ (fun α _ => (hd_diff α x).const_mul (c3 m₁ m₂ α p q)) m₀]
    have hcongr : ∀ α : Fin 4,
        pderiv4 m₀ (fun w => c3 m₁ m₂ α p q * d α w) x =
          if α = m₀ then c3 m₁ m₂ m₀ p q else 0 := fun α => by
      rw [pderiv4_const_mul (hd_diff α x) (c3 m₁ m₂ α p q) m₀]
      dsimp [d]
      rw [pderiv4_sub_const_coord4 α m₀ x x]
      split_ifs with hα
      · subst hα; ring
      · ring
    simp [hcongr, hc3_23 m₁ m₀ m₂ p q, hc3_12 m₀ m₁ m₂ p q]
  -- Check `P x = h x` and open nondegenerate intersection neighborhood `O' = O ∩ {w | (P w).det ≠ 0}`:
  have hdx : ∀ α : Fin 4, d α x = 0 := fun α => sub_self (x α)
  have hPx : P x = h x := by
    ext p q
    simp [P, c0, hdx]
  have hP_cont : Continuous (fun w : Vec4 => (P w).det) := by
    have hmat_cont : Continuous P :=
      continuous_matrix fun p q => (hP_smooth p q).continuous
    exact hmat_cont.matrix_det
  let O_P : Set Vec4 := {w : Vec4 | (P w).det ≠ 0}
  have hOP_open : IsOpen O_P := isOpen_ne.preimage hP_cont
  have hx_OP : x ∈ O_P := by
    change (P x).det ≠ 0
    rw [hPx]; exact det x hx
  -- Apply `HarmonicGauge.twice_contracted_native` to `P` on `O_P` at `x`:
  have hbianchi_P :=
    TruthMines.BlackHoleUniqueness.HarmonicGauge.twice_contracted_native hOP_open
      (fun a b => (hP_smooth a b).contDiffOn)
      (fun w _ => hP_sym w)
      (fun w hw => hw)
      hx_OP j
  -- Transfer from `P` to `h` on `O ∩ O_P` at `x` using `ricciDerivative_eq_of_jet3_eq`:
  have hO'_open : IsOpen (O ∩ O_P) := op.inter hOP_open
  have hx_O' : x ∈ O ∩ O_P := ⟨hx, hx_OP⟩
  have hdr_eq : ∀ b i k : Fin 4,
      TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative h x b i k =
        TruthMines.BlackHoleUniqueness.DifferentialBianchi4.ricciDerivative P x b i k := by
    intro b i k
    exact ricciDerivative_eq_of_jet3_eq hO'_open
      (fun p q => (sm p q).mono inter_subset_left)
      (fun p q => ((hP_smooth p q).of_le (by simp)).contDiffOn)
      (fun w hw => det w hw.1)
      (fun w hw => hw.2)
      hx_O'
      hPx.symm
      (fun a p q => by simp [hp1_P a p q x, hdx, c1])
      (fun a c p q => by simp [hp2_P a c p q x, hdx, c2])
      (fun a c e p q => (hp3_P a c e p q).symm)
      b i k
  simp_rw [covDerivRicci4_eq_ricciDerivative, hdr_eq, ← hPx]
  exact hbianchi_P

/-- **Null-Hypersurface Transverse Bianchi Constraints**:
If a `C³` symmetric nondegenerate metric `h` on an open set `U` satisfies `ricci4 h w μ ν = 0` at
all points `w ∈ U` with `w 0 = 0`, and `h z = doubleNullMetric4 Ω₀ 0 0 g22 g23 g33 z` at `z ∈ U`
(`z 0 = 0`) with `Ω₀ ≠ 0` and `g22 * g33 - g23² ≠ 0`, then at `z`:
1. `covDerivRicci4 h z α μ ν = (if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0)`,
2. `pderiv4 0 (fun w => ricci4 h w 1 1) z = 0`,
3. `pderiv4 0 (fun w => ricci4 h w 1 2) z = 0` and `pderiv4 0 (fun w => ricci4 h w 1 3) z = 0`,
4. `g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z - 2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z + g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0`. -/
theorem pderiv4_zero_ricci4_bianchi_on_H {h : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U)
    (hc : ∀ p q : Fin 4, ContDiffOn ℝ 3 (fun w => h w p q) U)
    (hsym : ∀ w ∈ U, (h w).IsSymm)
    (hdet : ∀ w ∈ U, (h w).det ≠ 0)
    (hric0 : ∀ w ∈ U, w 0 = 0 → ∀ μ ν : Fin 4, ricci4 h w μ ν = 0)
    {z : Vec4} (hz : z ∈ U) (hz0 : z 0 = 0)
    {Ω₀ g22 g23 g33 : ℝ} (hΩ₀ : Ω₀ ≠ 0) (hdet0 : g22 * g33 - g23 ^ 2 ≠ 0)
    (hh_z : h z = doubleNullMetric4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) z) :
    (∀ α μ ν : Fin 4,
      covDerivRicci4 h z α μ ν =
        if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0) ∧
    pderiv4 0 (fun w => ricci4 h w 1 1) z = 0 ∧
    pderiv4 0 (fun w => ricci4 h w 1 2) z = 0 ∧
    pderiv4 0 (fun w => ricci4 h w 1 3) z = 0 ∧
    g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
      2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
      g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0 := by
  have hric_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun w => ricci4 h w μ ν) U :=
    fun μ ν => contDiffOn_ricci4_nat 1 hU hc hdet μ ν
  have hcov : ∀ α μ ν : Fin 4,
      covDerivRicci4 h z α μ ν =
        if α = 0 then pderiv4 0 (fun w => ricci4 h w μ ν) z else 0 := by
    intro α μ ν
    unfold covDerivRicci4
    simp only [hric0 z hz hz0, mul_zero, Finset.sum_const_zero, sub_zero]
    by_cases hα : α = 0
    · subst hα; simp
    · simp only [hα, ↓reduceIte]
      have hd : DifferentiableAt ℝ (fun w => ricci4 h w μ ν) z :=
        ((hric_cd μ ν).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have heq := pderiv4_eq_on_H_of_eq_on_H hU
        (fun w hw hw0 => hric0 w hw hw0 μ ν) hz hz0 hd (differentiableAt_const 0) hα
      rwa [pderiv4_const] at heq
  have hinv_z : (h z)⁻¹ = doubleNullInvMat4 (fun _ => Ω₀) (fun _ => 0) (fun _ => 0)
      (fun _ => g22) (fun _ => g23) (fun _ => g33) 0 := by
    rw [hh_z, inv_doubleNullMetric4 hΩ₀ hdet0]; rfl
  have hdR_sym : ∀ μ ν : Fin 4,
      pderiv4 0 (fun w => ricci4 h w ν μ) z = pderiv4 0 (fun w => ricci4 h w μ ν) z := by
    intro μ ν
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hU.mem_nhds hz] with w hw
    exact ricci4_symm_on hU (fun p q => (hc p q).of_le (by norm_num)) hsym hdet hw ν μ
  have hB0 := twice_contracted_native_c3 hU hc hsym hdet hz 0
  have hB1 := twice_contracted_native_c3 hU hc hsym hdet hz 1
  have hB2 := twice_contracted_native_c3 hU hc hsym hdet hz 2
  have hB3 := twice_contracted_native_c3 hU hc hsym hdet hz 3
  simp only [hcov, hinv_z, Fin.sum_univ_four, doubleNullInvMat4, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    at hB0 hB1 hB2 hB3
  rw [hdR_sym 0 1, hdR_sym 2 3] at hB0
  have h11 : pderiv4 0 (fun w => ricci4 h w 1 1) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB1
    field_simp [hΩ₀] at hmul
    linarith
  have h12 : pderiv4 0 (fun w => ricci4 h w 1 2) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB2
    field_simp [hΩ₀] at hmul
    linarith
  have h13 : pderiv4 0 (fun w => ricci4 h w 1 3) z = 0 := by
    have hmul := congr_arg (fun t => Ω₀ ^ 2 * t) hB3
    field_simp [hΩ₀] at hmul
    linarith
  have htr : g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
      2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
      g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z = 0 := by
    have hmul := congr_arg (fun t => (g22 * g33 - g23 ^ 2) * Ω₀ ^ 2 * t) hB0
    field_simp [hΩ₀, hdet0] at hmul
    have hlin : Ω₀ ^ 2 *
        (g33 * pderiv4 0 (fun w => ricci4 h w 2 2) z -
          2 * g23 * pderiv4 0 (fun w => ricci4 h w 2 3) z +
          g22 * pderiv4 0 (fun w => ricci4 h w 3 3) z) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (pow_ne_zero 2 hΩ₀)
  exact ⟨hcov, h11, h12, h13, htr⟩

end TruthMines.SubextremalKerrHorizonGluing
