module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullJetData
public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereIntegration

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ### Solving the Raychaudhuri equation for the lapse -/

/-! #### Conformal area radius -/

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

/-- Conformal area radius `φ = ((g22 * g33 - g23²) / roundWeight4²)^(1/4)` of any positive-definite
2-sphere metric `(g22, g23, g33)`. -/
def metricConformalPhi (g22 g23 g33 : Vec4 → ℝ) (z : Vec4) : ℝ :=
  Real.sqrt (Real.sqrt (g22 z * g33 z - (g23 z) ^ 2) / roundWeight4 z)

lemma metricConformalPhi_pos {g22 g23 g33 : Vec4 → ℝ} {z : Vec4}
    (hdet : 0 < g22 z * g33 z - (g23 z) ^ 2) :
    0 < metricConformalPhi g22 g23 g33 z :=
  Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hdet) (roundWeight4_pos z))

lemma metricConformalPhi_sq {g22 g23 g33 : Vec4 → ℝ} {z : Vec4}
    (_hdet : 0 ≤ g22 z * g33 z - (g23 z) ^ 2) :
    (metricConformalPhi g22 g23 g33 z) ^ 2 =
      Real.sqrt (g22 z * g33 z - (g23 z) ^ 2) / roundWeight4 z :=
  Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (le_of_lt (roundWeight4_pos z)))

/-! #### Algebraic lapse and its uniqueness -/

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

/-! #### A smooth bump on the unit interval -/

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

end TruthMines.SubextremalKerrHorizonGluing
