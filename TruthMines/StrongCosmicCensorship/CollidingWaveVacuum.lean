module

public import TruthMines.StrongCosmicCensorship.CollidingWaveKernel

/-!
# Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves and Exact Future Sobolev Spectra

Construction and complete `C⁰ ∩ W^{1,p}_{loc}` future extendibility/inextendibility classification
of the four-dimensional pure Einstein vacuum (`IsVacuum`) colliding-plane-wave family
`collidingVacuumMetric4 p_star α h` on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`:

* **Section 1 (`collidingVacuumMetric4_isVacuum`)**: Exact 4D pure Einstein vacuum (`Ric = 0`)
  verification via the symmetric Euler–Poisson–Darboux wave equation and null constraints, together
  with the coordinate comparison `collidingVacuumField_eq_collidingWaveMetric4`.
* **Section 2 (`collidingVacuum_riemannBivector_ker_trivial`,
  `collidingVacuum_no_curvatureKernel_tangent`)**: Full rank-`6` Riemann bivector operator at
  `collidingRefPoint4 = (0, -1/2, 0, 0)`, ruling out all special Lorentz holonomy subalgebras and
  all non-vanishing parallel / curvature-kernel tangent vectors.
* **Section 3 (`collidingTidalGaugeSpec4`, `not_isFutureC0W1pLocExtendible4_collidingVacuum`)**:
  Optical double-null tidal gauge (`v_optColl`, `u_affColl u = √(2 + u)`) and supercritical/critical
  future `C⁰ ∩ W^{1,p}_{loc}` inextendibility via Main Theorem I.
* **Section 4 (`collidingEvenReflectionSpec4`, `futureSobolevSpectrum4_collidingVacuum_Ico`,
  `futureSobolevSpectrum4_collidingVacuum_Icc`, `futureSobolevSpectrum4_collidingVacuum_Icc_two`)**:
  Two-sided even-reflection `C⁰ ∩ W^{1,p}_{loc}` extension across `{w = 0}` onto
  `extHorizonDomain4 1`, realizing exact half-open future Sobolev spectra `[1, p_*)` for all
  `p_* ∈ (2, ∞)` and exact closed future Sobolev spectra `[1, p_*]` for all `p_* ∈ [2, ∞)`
  (including critical `[1, 2]`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

private lemma vec4_at_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_at_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_at_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_at_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-! ## Section 1: Pure-Vacuum Colliding-Wave Metric Data and `IsVacuum` -/

/-- Logarithmic transverse area half-exponent `σ_coll(u, v) = (1/2) log(3 + u + v)`. -/
def sigmaColl (u v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (3 + u + v)

lemma contDiffOn_sigmaColl :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sigmaColl p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).log
      fun p hp => by dsimp; have h1 : -1 < p.1 := hp.1; have h2 : -3 / 2 < p.2 := hp.2.1; linarith)

lemma continuousOn_sigmaColl :
    ContinuousOn (fun p : ℝ × ℝ => sigmaColl p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul
    (((continuousOn_const.add continuousOn_fst).add continuousOn_snd).log
      fun p hp => by dsimp; have h1 : -1 < p.1 := hp.1; have h2 : -1 ≤ p.2 := hp.2.1; linarith)

lemma hasDerivAt_sigmaColl_u {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => sigmaColl t v) (1 / (2 * (3 + u + v))) u := by
  unfold sigmaColl
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hlin : HasDerivAt (fun t => 3 + t + v) 1 u :=
    (((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
      (hasDerivAt_const u v)).congr_deriv (by ring)
  have hd := (hlin.log hU_pos.ne').const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (3 + t + v)) _ u at hd
  exact hd.congr_deriv (by field_simp [hU_pos.ne'])

lemma hasDerivAt_sigmaColl_v {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (sigmaColl u) (1 / (2 * (3 + u + v))) v := by
  unfold sigmaColl
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hlin : HasDerivAt (fun s => 3 + u + s) 1 v :=
    ((hasDerivAt_const v (3 + u)).add (hasDerivAt_id v)).congr_deriv (by ring)
  have hd := (hlin.log hU_pos.ne').const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (3 + u + s)) _ v at hd
  exact hd.congr_deriv (by field_simp [hU_pos.ne'])

lemma hasDerivAt_dsigmaColl_uu {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => 1 / (2 * (3 + t + v))) (-1 / (2 * (3 + u + v) ^ 2)) u := by
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hlin : HasDerivAt (fun t => 2 * (3 + t + v)) 2 u :=
    ((((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
      (hasDerivAt_const u v)).const_mul 2).congr_deriv (by ring)
  have hinv := hlin.inv (by positivity)
  have heq : (fun t => 1 / (2 * (3 + t + v))) = fun t => (2 * (3 + t + v))⁻¹ := by
    ext t; ring
  rw [heq]
  exact hinv.congr_deriv (by field_simp [hU_pos.ne'])

lemma hasDerivAt_dsigmaColl_uv {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun s => 1 / (2 * (3 + u + s))) (-1 / (2 * (3 + u + v) ^ 2)) v := by
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hlin : HasDerivAt (fun s => 2 * (3 + u + s)) 2 v :=
    (((hasDerivAt_const v (3 + u)).add (hasDerivAt_id v)).const_mul 2).congr_deriv (by ring)
  have hinv := hlin.inv (by positivity)
  have heq : (fun s => 1 / (2 * (3 + u + s))) = fun s => (2 * (3 + u + s))⁻¹ := by
    ext s; ring
  rw [heq]
  exact hinv.congr_deriv (by field_simp [hU_pos.ne'])

lemma horizonProd_subset_epdDomain2 :
    Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆ epdDomain2 :=
  fun _ hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩

/-- Exponential diagonal double-null data for the unified pure-vacuum colliding-plane-wave family
`g = -4 e^{2 η(u, v)} du dv + (3 + u + v)(e^{-2 ψ(u, v)} dx² + e^{2 ψ(u, v)} dy²)`
on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`. -/
def collidingVacuumExpData4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    ExpDiagDoubleNullData4 where
  η := etaEpd p_star α
  f₁ u v := sigmaColl u v - psiEpd p_star α u v
  f₂ u v := sigmaColl u v + psiEpd p_star α u v
  hη_smooth := (contDiffOn_etaEpd h).mono horizonProd_subset_epdDomain2
  hf₁_smooth := (contDiffOn_sigmaColl.sub (contDiffOn_psiEpd h)).mono horizonProd_subset_epdDomain2
  hf₂_smooth := (contDiffOn_sigmaColl.add (contDiffOn_psiEpd h)).mono horizonProd_subset_epdDomain2

/-- Intrinsic smooth pure-vacuum Lorentzian metric `g_{p_*, α}` on `futureHorizonDomain4`. -/
def collidingVacuumMetric4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    LorentzianMetric I₄ futureHorizonDomain4 :=
  (collidingVacuumExpData4 p_star α h).toDiag.metric

/-- Global time orientation `T = ∂_u + ∂_v` on `(futureHorizonDomain4, collidingVacuumMetric4)`. -/
def collidingVacuumTimeOrient4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    TimeOrientation4 (collidingVacuumMetric4 p_star α h) :=
  (collidingVacuumExpData4 p_star α h).toDiag.timeOrient

/-- Exact coordinate comparison with `collidingWaveMetric4` (`Defs.lean`): up to the trivial
constant shift `η ↦ η + (1/2) log 2` (`-4 e^{2η} = -2 e^{2(η + (1/2) log 2)}`) and sign convention
`ψ ↦ -ψ`, `collidingVacuumExpData4` has the exact Szekeres colliding-wave coordinate matrix. -/
lemma collidingVacuumField_eq_collidingWaveMetric4
    (p_star α : ℝ) (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    (collidingVacuumExpData4 p_star α h).toDiag.field z =
      collidingWaveMetric4
        (fun u v => etaEpd p_star α u v + (1 / 2 : ℝ) * Real.log 2)
        (fun u v => -psiEpd p_star α u v) z := by
  have hU_pos : 0 < 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
  unfold DiagDoubleNullData4.field ExpDiagDoubleNullData4.toDiag diagDoubleNullField4
    diagDoubleNullMat4 collidingVacuumExpData4 collidingWaveMetric4 sigmaColl
  dsimp only
  have h01 : -2 * Real.exp (2 * etaEpd p_star α (z 0) (z 1)) =
      -Real.exp (2 * (etaEpd p_star α (z 0) (z 1) + 1 / 2 * Real.log 2)) := by
    rw [mul_add, Real.exp_add]
    have : 2 * (1 / 2 * Real.log 2) = Real.log 2 := by ring
    rw [this, Real.exp_log (by norm_num)]
    ring
  have h22 : Real.exp (2 * (1 / 2 * Real.log (3 + z 0 + z 1) - psiEpd p_star α (z 0) (z 1))) =
      (3 + z 0 + z 1) * Real.exp (2 * -psiEpd p_star α (z 0) (z 1)) := by
    have : 2 * (1 / 2 * Real.log (3 + z 0 + z 1) - psiEpd p_star α (z 0) (z 1)) =
        Real.log (3 + z 0 + z 1) + 2 * -psiEpd p_star α (z 0) (z 1) := by ring
    rw [this, Real.exp_add, Real.exp_log hU_pos]
  have h33 : Real.exp (2 * (1 / 2 * Real.log (3 + z 0 + z 1) + psiEpd p_star α (z 0) (z 1))) =
      (3 + z 0 + z 1) * Real.exp (-2 * -psiEpd p_star α (z 0) (z 1)) := by
    have : 2 * (1 / 2 * Real.log (3 + z 0 + z 1) + psiEpd p_star α (z 0) (z 1)) =
        Real.log (3 + z 0 + z 1) + (-2 * -psiEpd p_star α (z 0) (z 1)) := by ring
    rw [this, Real.exp_add, Real.exp_log hU_pos]
  rw [h01, h22, h33]

section CollidingCoordPartials

private lemma pderiv4_comp_coords01 (ϕ : ℝ → ℝ → ℝ) (z : Vec4)
    (hϕ : DifferentiableAt ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (z 0, z 1)) :
    pderiv4 0 (fun w : Vec4 => ϕ (w 0) (w 1)) z = deriv (fun t => ϕ t (z 1)) (z 0) ∧
    pderiv4 1 (fun w : Vec4 => ϕ (w 0) (w 1)) z = deriv (ϕ (z 0)) (z 1) := by
  let proj01 : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 0).prod (coordCLM4 1)
  have hp_eq : proj01 z = (z 0, z 1) := by ext <;> simp [proj01, coordCLM4_apply]
  have hϕ' : HasFDerivAt (fun p : ℝ × ℝ => ϕ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (z 0, z 1)) (proj01 z) := by
    rw [hp_eq]; exact hϕ.hasFDerivAt
  have hcomp0 := hϕ'.comp z proj01.hasFDerivAt
  have hfeq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ proj01) = (fun w : Vec4 => ϕ (w 0) (w 1)) := by
    ext w; simp [proj01, coordCLM4_apply]
  rw [hfeq] at hcomp0
  have hcomp := hcomp0
  have hdu := (hϕ.hasFDerivAt).comp_hasDerivAt (z 0)
    ((hasDerivAt_id (z 0)).prodMk (hasDerivAt_const (z 0) (z 1)))
  have hdu_eq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ fun t : ℝ => (id t, z 1)) =
      (fun t : ℝ => ϕ t (z 1)) := rfl
  rw [hdu_eq] at hdu
  have hdv := (hϕ.hasFDerivAt).comp_hasDerivAt (z 1)
    ((hasDerivAt_const (z 1) (z 0)).prodMk (hasDerivAt_id (z 1)))
  have hdv_eq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ Prod.mk (z 0)) = ϕ (z 0) := rfl
  rw [hdv_eq] at hdv
  refine ⟨?_, ?_⟩
  · unfold pderiv4
    have hπ0 : proj01 (basisVec4 0) = (1, 0) := by
      ext <;> simp [proj01, coordCLM4_apply, basisVec4_apply]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hπ0, ← hdu.deriv]
  · unfold pderiv4
    have hπ1 : proj01 (basisVec4 1) = (0, 1) := by
      ext <;> simp [proj01, coordCLM4_apply, basisVec4_apply]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hπ1, ← hdv.deriv]

lemma collidingVacuumExpData4_partials {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    let E := collidingVacuumExpData4 p_star α h
    let u := z 0
    let v := z 1
    let U := 3 + u + v
    pderiv4 0 E.η4 z = -1 / (4 * U) + U * (dpsiEpd_u p_star α u v) ^ 2 ∧
    pderiv4 1 E.η4 z = -1 / (4 * U) + U * (dpsiEpd_v p_star α u v) ^ 2 ∧
    pderiv4 0 (pderiv4 1 E.η4) z =
      1 / (4 * U ^ 2) - dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v ∧
    pderiv4 0 E.f₁4 z = 1 / (2 * U) - dpsiEpd_u p_star α u v ∧
    pderiv4 0 E.f₂4 z = 1 / (2 * U) + dpsiEpd_u p_star α u v ∧
    pderiv4 1 E.f₁4 z = 1 / (2 * U) - dpsiEpd_v p_star α u v ∧
    pderiv4 1 E.f₂4 z = 1 / (2 * U) + dpsiEpd_v p_star α u v ∧
    pderiv4 0 (pderiv4 0 E.f₁4) z = -1 / (2 * U ^ 2) - d2psiEpd_uu p_star α u v ∧
    pderiv4 0 (pderiv4 0 E.f₂4) z = -1 / (2 * U ^ 2) + d2psiEpd_uu p_star α u v ∧
    pderiv4 0 (pderiv4 1 E.f₁4) z = -1 / (2 * U ^ 2) - d2psiEpd_uv p_star α u v ∧
    pderiv4 0 (pderiv4 1 E.f₂4) z = -1 / (2 * U ^ 2) + d2psiEpd_uv p_star α u v ∧
    pderiv4 1 (pderiv4 1 E.f₁4) z = -1 / (2 * U ^ 2) - d2psiEpd_vv p_star α u v ∧
    pderiv4 1 (pderiv4 1 E.f₂4) z = -1 / (2 * U ^ 2) + d2psiEpd_vv p_star α u v := by
  intro E u v U
  have hmem_epd : ∀ w ∈ (futureHorizonDomain4 : Set Vec4), (w 0, w 1) ∈ epdDomain2 :=
    fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
  have hz_epd := hmem_epd z hz
  -- First partials at every w ∈ futureHorizonDomain4
  have hη_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.η4 w = -1 / (4 * (3 + w 0 + w 1)) + P_epd p_star α (w 0) (w 1) ∧
      pderiv4 1 E.η4 w = -1 / (4 * (3 + w 0 + w 1)) + Q_epd p_star α (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := ((contDiffOn_etaEpd h).contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01 (etaEpd p_star α) w hdiff
    exact ⟨hp0.trans (hasDerivAt_etaEpd_u h hw_epd.1 (Or.inl hw_epd.2)).deriv,
      hp1.trans (hasDerivAt_etaEpd_v h hw_epd.1 hw_epd.2).deriv⟩
  have hf₁_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.f₁4 w = 1 / (2 * (3 + w 0 + w 1)) - dpsiEpd_u p_star α (w 0) (w 1) ∧
      pderiv4 1 E.f₁4 w = 1 / (2 * (3 + w 0 + w 1)) - dpsiEpd_v p_star α (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := ((contDiffOn_sigmaColl.sub (contDiffOn_psiEpd h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01 (fun u v => sigmaColl u v - psiEpd p_star α u v) w hdiff
    have hd0 := (hasDerivAt_sigmaColl_u hw_epd.1 hw_epd.2).sub
      (hasDerivAt_psiEpd_u h hw_epd.1 hw_epd.2)
    have hd1 := (hasDerivAt_sigmaColl_v hw_epd.1 hw_epd.2).sub
      (hasDerivAt_psiEpd_v h hw_epd.1 hw_epd.2)
    exact ⟨hp0.trans hd0.deriv, hp1.trans hd1.deriv⟩
  have hf₂_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.f₂4 w = 1 / (2 * (3 + w 0 + w 1)) + dpsiEpd_u p_star α (w 0) (w 1) ∧
      pderiv4 1 E.f₂4 w = 1 / (2 * (3 + w 0 + w 1)) + dpsiEpd_v p_star α (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := ((contDiffOn_sigmaColl.add (contDiffOn_psiEpd h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01 (fun u v => sigmaColl u v + psiEpd p_star α u v) w hdiff
    have hd0 := (hasDerivAt_sigmaColl_u hw_epd.1 hw_epd.2).add
      (hasDerivAt_psiEpd_u h hw_epd.1 hw_epd.2)
    have hd1 := (hasDerivAt_sigmaColl_v hw_epd.1 hw_epd.2).add
      (hasDerivAt_psiEpd_v h hw_epd.1 hw_epd.2)
    exact ⟨hp0.trans hd0.deriv, hp1.trans hd1.deriv⟩
  -- Smoothness of 1/(2(3+p.1+p.2)) and -1/(4(3+p.1+p.2)) on epdDomain2
  have hinv2_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 1 / (2 * (3 + p.1 + p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd))
      (fun p hp => by dsimp; have h1 : -1 < p.1 := hp.1; have h2 : -3 / 2 < p.2 := hp.2.1; linarith)
  have hinv4_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -1 / (4 * (3 + p.1 + p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd))
      (fun p hp => by dsimp; have h1 : -1 < p.1 := hp.1; have h2 : -3 / 2 < p.2 := hp.2.1; linarith)
  -- Second partial pderiv4 0 (pderiv4 1 E.η4) z
  have hη01 : pderiv4 0 (pderiv4 1 E.η4) z =
      1 / (4 * U ^ 2) - dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v := by
    have hev : pderiv4 1 E.η4 =ᶠ[𝓝 z]
        fun w : Vec4 => -1 / (4 * (3 + w 0 + w 1)) + Q_epd p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hη_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv4_sm.add (contDiffOn_Q_epd h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => -1 / (4 * (3 + u + v)) + Q_epd p_star α u v) z hdiff).1]
    have hev_u : (fun t => -1 / (4 * (3 + t + v)) + Q_epd p_star α t v) =ᶠ[𝓝 u]
        fun t => deriv (etaEpd p_star α t) v := by
      filter_upwards [isOpen_Ioi.mem_nhds hz_epd.1] with t ht
      exact (hasDerivAt_etaEpd_v h ht hz_epd.2).deriv.symm
    rw [hev_u.deriv_eq]
    exact (hasDerivAt_detaEpd_vu h hz_epd.1 hz_epd.2).deriv
  -- Second partials of f₁4 and f₂4
  have hf₁00 : pderiv4 0 (pderiv4 0 E.f₁4) z =
      -1 / (2 * U ^ 2) - d2psiEpd_uu p_star α u v := by
    have hev : pderiv4 0 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) - dpsiEpd_u p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_sm.sub (contDiffOn_dpsiEpd_u h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) - dpsiEpd_u p_star α u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaColl_uu hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiEpd_uu h hz_epd.1 hz_epd.2)).deriv
  have hf₂00 : pderiv4 0 (pderiv4 0 E.f₂4) z =
      -1 / (2 * U ^ 2) + d2psiEpd_uu p_star α u v := by
    have hev : pderiv4 0 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) + dpsiEpd_u p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_sm.add (contDiffOn_dpsiEpd_u h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) + dpsiEpd_u p_star α u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaColl_uu hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiEpd_uu h hz_epd.1 hz_epd.2)).deriv
  have hf₁01 : pderiv4 0 (pderiv4 1 E.f₁4) z =
      -1 / (2 * U ^ 2) - d2psiEpd_uv p_star α u v := by
    have hev : pderiv4 1 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) - dpsiEpd_v p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_sm.sub (contDiffOn_dpsiEpd_v h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) - dpsiEpd_v p_star α u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaColl_uu hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiEpd_vu h hz_epd.1 hz_epd.2)).deriv
  have hf₂01 : pderiv4 0 (pderiv4 1 E.f₂4) z =
      -1 / (2 * U ^ 2) + d2psiEpd_uv p_star α u v := by
    have hev : pderiv4 1 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) + dpsiEpd_v p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_sm.add (contDiffOn_dpsiEpd_v h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) + dpsiEpd_v p_star α u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaColl_uu hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiEpd_vu h hz_epd.1 hz_epd.2)).deriv
  have hf₁11 : pderiv4 1 (pderiv4 1 E.f₁4) z =
      -1 / (2 * U ^ 2) - d2psiEpd_vv p_star α u v := by
    have hev : pderiv4 1 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) - dpsiEpd_v p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 1]
    have hdiff := (((hinv2_sm.sub (contDiffOn_dpsiEpd_v h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) - dpsiEpd_v p_star α u v) z hdiff).2]
    exact ((hasDerivAt_dsigmaColl_uv hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiEpd_vv h hz_epd.1 hz_epd.2)).deriv
  have hf₂11 : pderiv4 1 (pderiv4 1 E.f₂4) z =
      -1 / (2 * U ^ 2) + d2psiEpd_vv p_star α u v := by
    have hev : pderiv4 1 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 + w 1)) + dpsiEpd_v p_star α (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 1]
    have hdiff := (((hinv2_sm.add (contDiffOn_dpsiEpd_v h)).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01 (fun u v => 1 / (2 * (3 + u + v)) + dpsiEpd_v p_star α u v) z hdiff).2]
    exact ((hasDerivAt_dsigmaColl_uv hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiEpd_vv h hz_epd.1 hz_epd.2)).deriv
  exact ⟨(hη_p z hz).1, (hη_p z hz).2, hη01,
    (hf₁_p z hz).1, (hf₂_p z hz).1, (hf₁_p z hz).2, (hf₂_p z hz).2,
    hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩

end CollidingCoordPartials

/-- Every member of the Euler–Poisson–Darboux colliding-plane-wave family
`(futureHorizonDomain4, collidingVacuumMetric4 p_star α h)` is an exact four-dimensional pure
Einstein vacuum spacetime (`Ric = 0`). -/
theorem collidingVacuumMetric4_isVacuum (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    (collidingVacuumMetric4 p_star α h).IsVacuum := by
  unfold collidingVacuumMetric4
  rw [ExpDiagDoubleNullData4.isVacuum_iff_ricciVal_zero]
  intro z hz
  obtain ⟨hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩ :=
    collidingVacuumExpData4_partials h hz
  have hU_pos : 0 < 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
  have hU_ne : 3 + z 0 + z 1 ≠ 0 := hU_pos.ne'
  have hw := psiEpd_wave_eq h hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩
  have hd2_uv : d2psiEpd_uv p_star α (z 0) (z 1) =
      -(dpsiEpd_u p_star α (z 0) (z 1) + dpsiEpd_v p_star α (z 0) (z 1)) /
        (2 * (3 + z 0 + z 1)) := by
    rw [eq_div_iff (by positivity)]
    linarith [hw]
  unfold ExpDiagDoubleNullData4.ricciVal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_0, hη0, hf₁0, hf₂0, hf₁00, hf₂00]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1,
      hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁01, hf₂01]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_1, hη1, hf₁1, hf₂1, hf₁11, hf₂11]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_2, hf₁0, hf₂0, hf₁1, hf₂1, hf₁01, hd2_uv]
    have hexp_ne : Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hU_ne, hexp_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_3, hf₁0, hf₂0, hf₁1, hf₂1, hf₂01, hd2_uv]
    have hexp_ne : Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hU_ne, hexp_ne]; ring

/-! ## Section 2: Full Rank-6 Riemann Bivector Operator and Non-Special Lorentz Holonomy -/

/-- Reference interior point `z₀ = (0, -1/2, 0, 0) ∈ futureHorizonDomain4` where the `6 × 6`
Riemann bivector operator is proved to have full rank `6` (`ker ℛ_{z₀} = {0}`). -/
def collidingRefPoint4 : Vec4 :=
  mkVec4 0 (-1 / 2) 0 0

@[simp] lemma collidingRefPoint4_0 : collidingRefPoint4 0 = 0 := by
  simp [collidingRefPoint4, mkVec4]

@[simp] lemma collidingRefPoint4_1 : collidingRefPoint4 1 = -1 / 2 := by
  simp [collidingRefPoint4, mkVec4]

lemma collidingRefPoint4_mem : collidingRefPoint4 ∈ (futureHorizonDomain4 : Set Vec4) := by
  change -1 < collidingRefPoint4 0 ∧ -1 < collidingRefPoint4 1 ∧ collidingRefPoint4 1 < 0
  rw [collidingRefPoint4_0, collidingRefPoint4_1]
  norm_num

/-- Exact semi-orthonormal curvature identities on `futureHorizonDomain4` for
`collidingVacuumExpData4 p_star α h`. -/
lemma collidingVacuum_orthRiemann_identities {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (vp : ℝ) (hvp : vp ≠ 0) :
    let E := collidingVacuumExpData4 p_star α h
    let u := z 0
    let v := z 1
    let U := 3 + u + v
    let K_cr := 1 / (4 * U ^ 2) - dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v
    E.orthRiemann0101 z = K_cr / Real.exp (2 * E.η4 z) ∧
    E.orthRiemann2323 z = -K_cr / Real.exp (2 * E.η4 z) ∧
    E.orthRiemann0212 z = K_cr / (2 * Real.exp (2 * E.η4 z)) ∧
    E.orthRiemann0313 z = K_cr / (2 * Real.exp (2 * E.η4 z)) ∧
    E.orthRiemann0303 vp z =
      (vp ^ 2 / (4 * (Real.exp (2 * E.η4 z)) ^ 2)) *
        (d2psiEpd_uu p_star α u v + (3 / (2 * U)) * dpsiEpd_u p_star α u v -
          2 * U * (dpsiEpd_u p_star α u v) ^ 3) ∧
    E.orthRiemann0202 vp z = -E.orthRiemann0303 vp z ∧
    E.orthRiemann1313 vp z =
      (d2psiEpd_vv p_star α u v + (3 / (2 * U)) * dpsiEpd_v p_star α u v -
        2 * U * (dpsiEpd_v p_star α u v) ^ 3) / vp ^ 2 ∧
    E.orthRiemann1212 vp z = -E.orthRiemann1313 vp z := by
  intro E u v U K_cr
  obtain ⟨hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩ :=
    collidingVacuumExpData4_partials h hz
  have hU_ne : U ≠ 0 := by dsimp [U, u, v]; linarith [hz.1, hz.2.1]
  have heη_ne : Real.exp (2 * E.η4 z) ≠ 0 := (Real.exp_pos _).ne'
  have hw := psiEpd_wave_eq h hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩
  have hd2_uv : d2psiEpd_uv p_star α u v =
      -(dpsiEpd_u p_star α u v + dpsiEpd_v p_star α u v) / (2 * U) := by
    rw [eq_div_iff (by dsimp [U, u, v]; linarith [hz.1, hz.2.1])]
    dsimp [U, u, v]; linarith [hw]
  dsimp only [K_cr, U, u, v] at hU_ne hd2_uv ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ExpDiagDoubleNullData4.orthRiemann0101
    rw [hη01]
  · unfold ExpDiagDoubleNullData4.orthRiemann2323
    rw [hf₁0, hf₂0, hf₁1, hf₂1]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0212
    rw [hf₁01, hf₁0, hf₁1]
    rw [hd2_uv]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0313
    rw [hf₂01, hf₂0, hf₂1]
    rw [hd2_uv]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0303
    rw [hf₂00, hf₂0, hη0]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0202 ExpDiagDoubleNullData4.orthRiemann0303
    rw [hf₁00, hf₁0, hf₂00, hf₂0, hη0]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann1313
    rw [hf₂11, hf₂1, hη1]
    field_simp [hU_ne, hvp]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann1212 ExpDiagDoubleNullData4.orthRiemann1313
    rw [hf₁11, hf₁1, hf₂11, hf₂1, hη1]
    field_simp [hU_ne, hvp]; ring

/-- Coarse bound `epdInt (epdWeight p_star α) a b 0 (-1/2) ≤ 8` whenever `a ≤ 0` and
`-5/2 ≤ b ≤ 0`. -/
private lemma epdInt_refPoint_le_eight {p_star α a b : ℝ} (h : ValidEpdParams p_star α)
    (ha : a ≤ 0) (hb0 : b ≤ 0) (hb5 : -5 / 2 ≤ b) :
    epdInt (epdWeight p_star α) a b 0 (-1 / 2) ≤ 8 := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨lt_of_le_of_lt
      ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).measure_lt_top⟩
  have hpt : ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      epdWeight p_star α c * (3 + 0 + c) ^ a * (c - (-1 / 2 : ℝ)) ^ b ≤ 8 := by
    intro c hc
    have hw1 := epdWeight_le_one h c
    have hUa : (3 + (0 : ℝ) + c) ^ a ≤ 1 := by
      simpa using rpow_anti_of_nonpos zero_lt_one (by linarith [hc.1]) ha
    have hVb : (c - (-1 / 2 : ℝ)) ^ b ≤ 8 := by
      have h1 : (c - (-1 / 2 : ℝ)) ^ b ≤ (1 / 2 : ℝ) ^ b :=
        rpow_anti_of_nonpos (by norm_num) (by linarith [hc.1]) hb0
      have h2 : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb5
      have h3 : (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) ≤ 8 := by
        have : (-5 / 2 : ℝ) ≥ -3 := by norm_num
        calc (1 / 2 : ℝ) ^ (-5 / 2 : ℝ)
            ≤ (1 / 2 : ℝ) ^ (-((3 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast; norm_num)
          _ = 8 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
      exact h1.trans (h2.trans h3)
    calc epdWeight p_star α c * (3 + 0 + c) ^ a * (c - (-1 / 2 : ℝ)) ^ b
        ≤ 1 * 1 * 8 :=
          mul_le_mul (mul_le_mul hw1 hUa (Real.rpow_nonneg (by linarith [hc.1]) _) zero_le_one)
            hVb (Real.rpow_nonneg (by linarith [hc.1]) _) (by norm_num)
      _ = 8 := by norm_num
  have hf_int : IntegrableOn
      (fun c => epdWeight p_star α c * (3 + 0 + c) ^ a * (c - (-1 / 2 : ℝ)) ^ b)
      (Set.Ioo 0 1) volume := by
    refine (integrable_const (8 : ℝ)).mono'
      ((((measurable_epdWeight p_star α).mul
        ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c)
        (Real.rpow_nonneg (by linarith [hc.1]) _))
        (Real.rpow_nonneg (by linarith [hc.1]) _))]
    exact hpt c hc
  calc epdInt (epdWeight p_star α) a b 0 (-1 / 2)
      ≤ ∫ _c in Set.Ioo (0 : ℝ) 1, (8 : ℝ) :=
        setIntegral_mono_on hf_int (integrable_const 8) isOpen_Ioo.measurableSet hpt
    _ = 8 := by simp [Measure.real, Real.volume_Ioo]

/-- All four semi-orthonormal block determinants of the `6 × 6` Riemann bivector matrix at
`collidingRefPoint4 = (0, -1/2, 0, 0)` are strictly non-zero. -/
lemma collidingVacuum_refPoint_blockDets_nonzero {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    let E := collidingVacuumExpData4 p_star α h
    let z₀ := collidingRefPoint4
    0 < E.orthRiemann0101 z₀ ∧
    E.orthRiemann2323 z₀ < 0 ∧
    E.orthRiemann0202 1 z₀ * E.orthRiemann1212 1 z₀ - (E.orthRiemann0212 z₀) ^ 2 < 0 ∧
    E.orthRiemann0303 1 z₀ * E.orthRiemann1313 1 z₀ - (E.orthRiemann0313 z₀) ^ 2 < 0 := by
  intro E z₀
  obtain ⟨h0101, h2323, h0212, h0313, h0303, h0202, h1313, h1212⟩ :=
    collidingVacuum_orthRiemann_identities h collidingRefPoint4_mem 1 one_ne_zero
  have hu0 : z₀ 0 = 0 := collidingRefPoint4_0
  have hv0 : z₀ 1 = -1 / 2 := collidingRefPoint4_1
  have hU_val : 3 + z₀ 0 + z₀ 1 = 5 / 2 := by rw [hu0, hv0]; norm_num
  have hdu_neg : dpsiEpd_u p_star α 0 (-1 / 2) < 0 :=
    dpsiEpd_u_neg h (by norm_num) ⟨by norm_num, by norm_num⟩
  have hdv_pos : 0 < dpsiEpd_v p_star α 0 (-1 / 2) :=
    dpsiEpd_v_pos h (by norm_num) ⟨by norm_num, by norm_num⟩
  have hK_ge : 1 / 25 ≤
      1 / (4 * (3 + z₀ 0 + z₀ 1) ^ 2) -
        dpsiEpd_u p_star α (z₀ 0) (z₀ 1) * dpsiEpd_v p_star α (z₀ 0) (z₀ 1) := by
    rw [hU_val, hu0, hv0]
    have hprod_neg : dpsiEpd_u p_star α 0 (-1 / 2) * dpsiEpd_v p_star α 0 (-1 / 2) < 0 :=
      mul_neg_of_neg_of_pos hdu_neg hdv_pos
    linarith [show (1 : ℝ) / (4 * (5 / 2) ^ 2) = 1 / 25 by norm_num]
  have heη_pos : 0 < Real.exp (2 * E.η4 z₀) := Real.exp_pos _
  have hR0101_pos : 0 < E.orthRiemann0101 z₀ := by
    rw [h0101]; exact div_pos (lt_of_lt_of_le (by norm_num) hK_ge) heη_pos
  have hR2323_neg : E.orthRiemann2323 z₀ < 0 := by
    rw [h2323]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_lt_of_le (by norm_num) hK_ge)) heη_pos
  -- Coarse upper bound at (0, -1/2) using aEpd ≤ 1/1000 and epdInt ≤ 8
  have ha_pos := (aEpd_pos h).le
  have ha_th := aEpd_le_thousandth p_star
  have hdu_abs : |dpsiEpd_u p_star α 0 (-1 / 2)| ≤ 4 / 1000 := by
    unfold dpsiEpd_u
    have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) 0 (-1 / 2) :=
      (epdInt_pos h (-3 / 2) (-1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdInt_refPoint_le_eight h (by norm_num) (by norm_num) (by norm_num)
      (a := -3 / 2) (b := -1 / 2)
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
    nlinarith only [ha_pos, ha_th, hI_nn, hI_le]
  have hdv_abs : |dpsiEpd_v p_star α 0 (-1 / 2)| ≤ 4 / 1000 := by
    unfold dpsiEpd_v
    have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) 0 (-1 / 2) :=
      (epdInt_pos h (-1 / 2) (-3 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdInt_refPoint_le_eight h (by norm_num) (by norm_num) (by norm_num)
      (a := -1 / 2) (b := -3 / 2)
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
    nlinarith only [ha_pos, ha_th, hI_nn, hI_le]
  have hd2u_abs : |d2psiEpd_uu p_star α 0 (-1 / 2)| ≤ 6 / 1000 := by
    unfold d2psiEpd_uu
    have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-5 / 2) (-1 / 2) 0 (-1 / 2) :=
      (epdInt_pos h (-5 / 2) (-1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdInt_refPoint_le_eight h (by norm_num) (by norm_num) (by norm_num)
      (a := -5 / 2) (b := -1 / 2)
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
    nlinarith only [ha_pos, ha_th, hI_nn, hI_le]
  have hd2v_abs : |d2psiEpd_vv p_star α 0 (-1 / 2)| ≤ 6 / 1000 := by
    unfold d2psiEpd_vv
    have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) 0 (-1 / 2) :=
      (epdInt_pos h (-1 / 2) (-5 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdInt_refPoint_le_eight h (by norm_num) (by norm_num) (by norm_num)
      (a := -1 / 2) (b := -5 / 2)
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
    nlinarith only [ha_pos, ha_th, hI_nn, hI_le]
  have hcomb_u : |d2psiEpd_uu p_star α (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 + z₀ 1))) * dpsiEpd_u p_star α (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 + z₀ 1) * (dpsiEpd_u p_star α (z₀ 0) (z₀ 1)) ^ 3| ≤ 1 / 100 := by
    rw [hU_val, hu0, hv0]
    have htri : ∀ x y w : ℝ, |x + y - w| ≤ |x| + |y| + |w| := fun x y w => by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (abs_add_le _ _) (le_refl _))
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / (2 * (5 / 2))),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (5 / 2))]
    have hcub : |dpsiEpd_u p_star α 0 (-1 / 2)| ^ 3 ≤ (4 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hdu_abs 3
    linarith only [hd2u_abs, hdu_abs, hcub]
  have hcomb_v : |d2psiEpd_vv p_star α (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 + z₀ 1))) * dpsiEpd_v p_star α (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 + z₀ 1) * (dpsiEpd_v p_star α (z₀ 0) (z₀ 1)) ^ 3| ≤ 1 / 100 := by
    rw [hU_val, hu0, hv0]
    have htri : ∀ x y w : ℝ, |x + y - w| ≤ |x| + |y| + |w| := fun x y w => by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (abs_add_le _ _) (le_refl _))
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / (2 * (5 / 2))),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (5 / 2))]
    have hcub : |dpsiEpd_v p_star α 0 (-1 / 2)| ^ 3 ≤ (4 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hdv_abs 3
    linarith only [hd2v_abs, hdv_abs, hcub]
  have hdet3_neg : E.orthRiemann0303 1 z₀ * E.orthRiemann1313 1 z₀ - (E.orthRiemann0313 z₀) ^ 2 < 0 := by
    let S_u := d2psiEpd_uu p_star α (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 + z₀ 1))) * dpsiEpd_u p_star α (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 + z₀ 1) * (dpsiEpd_u p_star α (z₀ 0) (z₀ 1)) ^ 3
    let S_v := d2psiEpd_vv p_star α (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 + z₀ 1))) * dpsiEpd_v p_star α (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 + z₀ 1) * (dpsiEpd_v p_star α (z₀ 0) (z₀ 1)) ^ 3
    let K_cr := 1 / (4 * (3 + z₀ 0 + z₀ 1) ^ 2) -
      dpsiEpd_u p_star α (z₀ 0) (z₀ 1) * dpsiEpd_v p_star α (z₀ 0) (z₀ 1)
    have hprod_le : S_u * S_v ≤ 1 / 10000 := by
      have h1 : S_u * S_v ≤ |S_u * S_v| := le_abs_self _
      rw [abs_mul] at h1
      calc S_u * S_v ≤ |S_u| * |S_v| := h1
        _ ≤ (1 / 100 : ℝ) * (1 / 100) :=
            mul_le_mul hcomb_u hcomb_v (abs_nonneg _) (by norm_num)
        _ = 1 / 10000 := by norm_num
    have hK_sq : (1 / 625 : ℝ) ≤ K_cr ^ 2 := by
      calc (1 / 625 : ℝ) = (1 / 25 : ℝ) ^ 2 := by norm_num
        _ ≤ K_cr ^ 2 := pow_le_pow_left₀ (by norm_num) hK_ge 2
    have hdiff_neg : S_u * S_v - K_cr ^ 2 < 0 :=
      lt_of_le_of_lt (sub_le_sub hprod_le hK_sq) (by norm_num)
    rw [h0303, h1313, h0313]
    have halg : (1 ^ 2 / (4 * Real.exp (2 * E.η4 z₀) ^ 2) * S_u) * (S_v / 1 ^ 2) -
        (K_cr / (2 * Real.exp (2 * E.η4 z₀))) ^ 2 =
        (S_u * S_v - K_cr ^ 2) / (4 * Real.exp (2 * E.η4 z₀) ^ 2) := by
      field_simp [heη_pos.ne']; ring
    rw [halg]
    exact div_neg_of_neg_of_pos hdiff_neg (by positivity)
  have hdet2_neg : E.orthRiemann0202 1 z₀ * E.orthRiemann1212 1 z₀ - (E.orthRiemann0212 z₀) ^ 2 < 0 := by
    rw [h0202, h1212, neg_mul_neg, h0212, ← h0313]
    exact hdet3_neg
  exact ⟨hR0101_pos, hR2323_neg, hdet2_neg, hdet3_neg⟩

private lemma two_by_two_zero_of_det_ne_zero {a b c x y : ℝ}
    (hdet : a * c - b ^ 2 ≠ 0) (h1 : a * x + b * y = 0) (h2 : b * x + c * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * c - b ^ 2) * x = 0 := by
    calc (a * c - b ^ 2) * x = c * (a * x + b * y) - b * (b * x + c * y) := by ring
      _ = c * 0 - b * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hy : (a * c - b ^ 2) * y = 0 := by
    calc (a * c - b ^ 2) * y = a * (b * x + c * y) - b * (a * x + b * y) := by ring
      _ = a * 0 - b * 0 := by rw [h1, h2]
      _ = 0 := by ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- **Full Rank-6 Riemann Bivector Operator (`det M₆ ≠ 0`, Non-Special Lorentz Holonomy):**
At `collidingRefPoint4 = (0, -1/2, 0, 0) ∈ futureHorizonDomain4`, the lowered Riemann curvature
bivector operator `B ↦ (a, b) ↦ ∑_{c, d} R_{abcd}(z₀) B^{cd}` of `collidingVacuumExpData4 p_star α h`
has trivial kernel on the `6`-dimensional space of skew-symmetric `4 × 4` bivectors `B`.
Equivalently, the curvature endomorphisms at `z₀` span the entire `6`-dimensional Lorentz Lie
algebra `𝔰𝔬(1, 3)` (excluding all special Lorentz holonomy subalgebras such as pp-wave `sim(2)`
holonomy). -/
theorem collidingVacuum_riemannBivector_ker_trivial
    {p_star α : ℝ} (h : ValidEpdParams p_star α)
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hskew : ∀ c d : Fin 4, B d c = -B c d)
    (hker : ∀ a b : Fin 4,
      ∑ c : Fin 4, ∑ d : Fin 4,
        loweredRiemann4 (collidingVacuumExpData4 p_star α h).toDiag.field
          collidingRefPoint4 a b c d * B c d = 0) :
    B = 0 := by
  let E := collidingVacuumExpData4 p_star α h
  let z₀ := collidingRefPoint4
  obtain ⟨hR0101, hR2323, hdet2, hdet3⟩ := collidingVacuum_refPoint_blockDets_nonzero h
  have hdiag : ∀ i : Fin 4, B i i = 0 := fun i => by linarith [hskew i i]
  have hb10 : B 1 0 = -B 0 1 := hskew 0 1
  have hb20 : B 2 0 = -B 0 2 := hskew 0 2
  have hb30 : B 3 0 = -B 0 3 := hskew 0 3
  have hb21 : B 2 1 = -B 1 2 := hskew 1 2
  have hb31 : B 3 1 = -B 1 3 := hskew 1 3
  have hb32 : B 3 2 = -B 2 3 := hskew 2 3
  have hw_eq : ∀ a b : Fin 4,
      ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannWedgeVal 1 z₀ a b c d * B c d = 0 := by
    intro a b
    rw [← hker a b]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [E.loweredRiemann4_eq_wedge collidingRefPoint4_mem one_ne_zero]
  have heη_ne : Real.exp (2 * E.η4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  have hef₁_ne : Real.exp (E.f₁4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  have hef₂_ne : Real.exp (E.f₂4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  -- 1. Block (0, 1): B 0 1 = 0
  have hB01 : B 0 1 = 0 := by
    have eq01 := hw_eq 0 1
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec4_at_2, vec4_at_3,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq01
    have hfac : 8 * (Real.exp (2 * E.η4 z₀)) ^ 2 * E.orthRiemann0101 z₀ * B 0 1 = 0 := by
      linarith [eq01]
    have hcoeff_ne : 8 * (Real.exp (2 * E.η4 z₀)) ^ 2 * E.orthRiemann0101 z₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 heη_ne)) hR0101.ne'
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff_ne
  -- 2. Block (2, 3): B 2 3 = 0
  have hB23 : B 2 3 = 0 := by
    have eq23 := hw_eq 2 3
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec4_at_2, vec4_at_3,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq23
    have hfac : 2 * (Real.exp (E.f₁4 z₀)) ^ 2 * (Real.exp (E.f₂4 z₀)) ^ 2 *
        E.orthRiemann2323 z₀ * B 2 3 = 0 := by
      linarith [eq23]
    have hcoeff_ne : 2 * (Real.exp (E.f₁4 z₀)) ^ 2 * (Real.exp (E.f₂4 z₀)) ^ 2 *
        E.orthRiemann2323 z₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hef₁_ne))
        (pow_ne_zero 2 hef₂_ne)) hR2323.ne
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff_ne
  -- 3. 2×2 Block {(0, 2), (1, 2)}: B 0 2 = 0 ∧ B 1 2 = 0
  have hB02_12 : B 0 2 = 0 ∧ B 1 2 = 0 := by
    have eq02 := hw_eq 0 2
    have eq12 := hw_eq 1 2
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec4_at_2, vec4_at_3,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq02 eq12
    let x := -2 * Real.exp (2 * E.η4 z₀) * B 0 2
    let y := B 1 2
    have sys1 : (-2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₁4 z₀)) ^ 2) *
        (2 * (E.orthRiemann0202 1 z₀ * x + E.orthRiemann0212 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq02]
    have sys2 : (Real.exp (E.f₁4 z₀)) ^ 2 *
        (2 * (E.orthRiemann0212 z₀ * x + E.orthRiemann1212 1 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq12]
    have h1 : E.orthRiemann0202 1 z₀ * x + E.orthRiemann0212 z₀ * y = 0 := by
      have hc : -2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₁4 z₀)) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) heη_ne) (pow_ne_zero 2 hef₁_ne)
      have := (mul_eq_zero.mp sys1).resolve_left hc
      linarith
    have h2 : E.orthRiemann0212 z₀ * x + E.orthRiemann1212 1 z₀ * y = 0 := by
      have hc : (Real.exp (E.f₁4 z₀)) ^ 2 ≠ 0 := pow_ne_zero 2 hef₁_ne
      have := (mul_eq_zero.mp sys2).resolve_left hc
      linarith
    obtain ⟨hx0, hy0⟩ := two_by_two_zero_of_det_ne_zero hdet2.ne h1 h2
    have hB02 : B 0 2 = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (mul_ne_zero (by norm_num) heη_ne)
    exact ⟨hB02, hy0⟩
  -- 4. 2×2 Block {(0, 3), (1, 3)}: B 0 3 = 0 ∧ B 1 3 = 0
  have hB03_13 : B 0 3 = 0 ∧ B 1 3 = 0 := by
    have eq03 := hw_eq 0 3
    have eq13 := hw_eq 1 3
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      vec4_at_2, vec4_at_3,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq03 eq13
    let x := -2 * Real.exp (2 * E.η4 z₀) * B 0 3
    let y := B 1 3
    have sys1 : (-2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₂4 z₀)) ^ 2) *
        (2 * (E.orthRiemann0303 1 z₀ * x + E.orthRiemann0313 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq03]
    have sys2 : (Real.exp (E.f₂4 z₀)) ^ 2 *
        (2 * (E.orthRiemann0313 z₀ * x + E.orthRiemann1313 1 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq13]
    have h1 : E.orthRiemann0303 1 z₀ * x + E.orthRiemann0313 z₀ * y = 0 := by
      have hc : -2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₂4 z₀)) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) heη_ne) (pow_ne_zero 2 hef₂_ne)
      have := (mul_eq_zero.mp sys1).resolve_left hc
      linarith
    have h2 : E.orthRiemann0313 z₀ * x + E.orthRiemann1313 1 z₀ * y = 0 := by
      have hc : (Real.exp (E.f₂4 z₀)) ^ 2 ≠ 0 := pow_ne_zero 2 hef₂_ne
      have := (mul_eq_zero.mp sys2).resolve_left hc
      linarith
    obtain ⟨hx0, hy0⟩ := two_by_two_zero_of_det_ne_zero hdet3.ne h1 h2
    have hB03 : B 0 3 = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (mul_ne_zero (by norm_num) heη_ne)
    exact ⟨hB03, hy0⟩
  ext c d
  fin_cases c <;> fin_cases d <;>
    simp [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hb10, hb20, hb30, hb21, hb31, hb32,
      hB01, hB23, hB02_12.1, hB02_12.2, hB03_13.1, hB03_13.2]

/-- Intrinsic tangent curvature-kernel triviality at
`p₀ = ⟨collidingRefPoint4, collidingRefPoint4_mem⟩`: no non-zero tangent vector `v` at `p₀` is
annihilated by all curvature operators `R(a, b)` of `collidingVacuumMetric4 p_star α h`.
In particular, `(futureHorizonDomain4, collidingVacuumMetric4 p_star α h)` admits no non-vanishing
parallel vector field (sharply distinguishing it from all pp-waves and Rosen plane waves). -/
private def toTan4 (q : futureHorizonDomain4) (x : Vec4) : TangentSpace I₄ q := x

theorem collidingVacuum_no_curvatureKernel_tangent
    {p_star α : ℝ} (h : ValidEpdParams p_star α)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : (collidingVacuumMetric4 p_star α h).toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0)
    (v : TangentSpace I₄ (⟨collidingRefPoint4, collidingRefPoint4_mem⟩ : futureHorizonDomain4))
    (hv_ker : ∀ a b : TangentSpace I₄ (⟨collidingRefPoint4, collidingRefPoint4_mem⟩ : futureHorizonDomain4),
      curvatureTensor D
        (leviCivita_contMDiffOn (collidingVacuumMetric4 p_star α h).toPseudoRiemannianMetric D hg ht)
        ht ⟨collidingRefPoint4, collidingRefPoint4_mem⟩ a b v = 0) :
    v = 0 := by
  let E := collidingVacuumExpData4 p_star α h
  let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
  let hs := leviCivita_contMDiffOn E.toDiag.metric.toPseudoRiemannianMetric D hg ht
  let w₀ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (-(2 * Real.exp (2 * E.η4 (q : Vec4)) / 1)) • ExpDiagDoubleNullData4.openCoord1Form4 0 q
  let dV : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (1 : ℝ) • ExpDiagDoubleNullData4.openCoord1Form4 1 q
  let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₁4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 2 q
  let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₂4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 3 q
  have hw₀_ev : ∀ i : Fin 4,
      w₀ p₀ (toTan4 p₀ (basisVec4 i)) =
        (![-(2 * Real.exp (2 * E.η4 collidingRefPoint4) / 1), 0, 0, 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [w₀, toTan4, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2, vec4_at_3, p₀]
  have hdV_ev : ∀ i : Fin 4,
      dV p₀ (toTan4 p₀ (basisVec4 i)) = (![0, 1, 0, 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [dV, toTan4, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2, vec4_at_3]
  have he₁_ev : ∀ i : Fin 4,
      e₁ p₀ (toTan4 p₀ (basisVec4 i)) =
        (![0, 0, Real.exp (E.f₁4 collidingRefPoint4), 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [e₁, toTan4, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2, vec4_at_3, p₀]
  have he₂_ev : ∀ i : Fin 4,
      e₂ p₀ (toTan4 p₀ (basisVec4 i)) =
        (![0, 0, 0, Real.exp (E.f₂4 collidingRefPoint4)] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [e₂, toTan4, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2, vec4_at_3, p₀]
  have hbasis_eq : ∀ a b c d : Fin 4,
      (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
        (toTan4 p₀ (basisVec4 a))
        (toTan4 p₀ (basisVec4 b))
        (toTan4 p₀ (basisVec4 c))
        (toTan4 p₀ (basisVec4 d)) =
      loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d := by
    intro a b c d
    rw [E.loweredRiemann_open_eq_wedge D hg ht p₀ one_ne_zero
          (w₀ := w₀) (dV := dV) (e₁ := e₁) (e₂ := e₂) rfl rfl rfl rfl,
      E.loweredRiemann4_eq_wedge collidingRefPoint4_mem one_ne_zero]
    dsimp only [ExpDiagDoubleNullData4.loweredRiemannWedgeVal, intrinsicWedge2Form4,
      wedgeBivector4]
    rw [hw₀_ev a, hw₀_ev b, hw₀_ev c, hw₀_ev d,
      hdV_ev a, hdV_ev b, hdV_ev c, hdV_ev d,
      he₁_ev a, he₁_ev b, he₁_ev c, he₁_ev d,
      he₂_ev a, he₂_ev b, he₂_ev c, he₂_ev d]
    have hp₀_coe : (p₀ : Vec4) = collidingRefPoint4 := rfl
    rw [hp₀_coe]
    ring
  let v4 : Vec4 := v
  have hB_zero : ∀ w : Vec4,
      Matrix.of (fun c d : Fin 4 => v4 c * w d - w c * v4 d) = 0 := by
    intro w
    apply collidingVacuum_riemannBivector_ker_trivial h
    · intro c d; simp [Matrix.of_apply]; ring
    · intro a b
      have hv_exp : v = ∑ c : Fin 4, v4 c • toTan4 p₀ (basisVec4 c) := by
        apply PiLp.ext; intro i
        change v4 i = (∑ c : Fin 4, v4 c • basisVec4 c) i
        fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      let w_tan : TangentSpace I₄ p₀ := w
      have hw_exp : w_tan = ∑ d : Fin 4, w d • toTan4 p₀ (basisVec4 d) := by
        apply PiLp.ext; intro i
        change w i = (∑ d : Fin 4, w d • basisVec4 d) i
        fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      have hvw_zero : (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
          (toTan4 p₀ (basisVec4 a)) (toTan4 p₀ (basisVec4 b)) v w_tan = 0 := by
        rw [loweredRiemann_eval, hv_ker _ _, map_zero, zero_apply]
      have hwv_zero : (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
          (toTan4 p₀ (basisVec4 a)) (toTan4 p₀ (basisVec4 b)) w_tan v = 0 := by
        rw [loweredRiemann_eval,
          curvatureTensor_metric_skew E.toDiag.metric.toPseudoRiemannianMetric D hg hs ht p₀,
          hv_ker _ _, map_zero, zero_apply, neg_zero]
      let R4 := loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀
      have hexp1 : R4.eval (toTan4 p₀ (basisVec4 a)) (toTan4 p₀ (basisVec4 b)) v w_tan =
          ∑ c : Fin 4, ∑ d : Fin 4,
            v4 c * w d * loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d := by
        conv_lhs => rw [hv_exp, hw_exp]
        simp only [R4, loweredRiemann_eval, Fin.sum_univ_four,
          map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        have hb0 := fun c d => hbasis_eq a b c d
        simp only [loweredRiemann_eval] at hb0
        simp only [hb0]
        ring
      have hexp2 : R4.eval (toTan4 p₀ (basisVec4 a)) (toTan4 p₀ (basisVec4 b)) w_tan v =
          ∑ c : Fin 4, ∑ d : Fin 4,
            w c * v4 d * loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d := by
        conv_lhs => rw [hw_exp, hv_exp]
        simp only [R4, loweredRiemann_eval, Fin.sum_univ_four,
          map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        have hb0 := fun c d => hbasis_eq a b c d
        simp only [loweredRiemann_eval] at hb0
        simp only [hb0]
        ring
      have hdiff : ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d *
            (v4 c * w d - w c * v4 d) =
          (∑ c : Fin 4, ∑ d : Fin 4,
            v4 c * w d * loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d) -
          (∑ c : Fin 4, ∑ d : Fin 4,
            w c * v4 d * loweredRiemann4 E.toDiag.field collidingRefPoint4 a b c d) := by
        simp only [Fin.sum_univ_four]; ring
      simp only [Matrix.of_apply]
      rw [hdiff, ← hexp1, ← hexp2, hvw_zero, hwv_zero, sub_zero]
  apply PiLp.ext; intro i
  change v4 i = 0
  fin_cases i
  · have h01 := congrFun (congrFun (hB_zero (basisVec4 1)) 0) 1
    simpa [Matrix.of_apply, basisVec4_apply] using h01
  · have h10 := congrFun (congrFun (hB_zero (basisVec4 0)) 1) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h10
  · have h20 := congrFun (congrFun (hB_zero (basisVec4 0)) 2) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h20
  · have h30 := congrFun (congrFun (hB_zero (basisVec4 0)) 3) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h30

/-! ## Section 3: Optical Double-Null Tidal Gauge and Supercritical / Critical Blow-Up -/

/-- Anchor lapse density `g_{0, \text{coll}}(s) = \exp(2 \eta(0, s))` on `[-1, 0]`. -/
def g0Coll (p_star α s : ℝ) : ℝ :=
  Real.exp (2 * etaEpd p_star α 0 s)

lemma g0Coll_pos (p_star α s : ℝ) : 0 < g0Coll p_star α s :=
  Real.exp_pos _

lemma continuousOn_g0Coll {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (g0Coll p_star α) (Set.Icc (-1) 0) := by
  have hslice : ContinuousOn (fun s : ℝ => ((0 : ℝ), s)) (Set.Icc (-1) 0) :=
    continuousOn_const.prodMk continuousOn_id
  have hη : ContinuousOn (fun s : ℝ => etaEpd p_star α 0 s) (Set.Icc (-1) 0) :=
    (continuousOn_etaEpd h).comp (f := fun s : ℝ => ((0 : ℝ), s)) hslice
      (fun _s hs => ⟨by norm_num, hs⟩)
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hη)

lemma contDiffOn_g0Coll {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (g0Coll p_star α) (Set.Ioo (-3 / 2) 0) := by
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => ((0 : ℝ), s)) (Set.Ioo (-3 / 2) 0) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hη : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => etaEpd p_star α 0 s) (Set.Ioo (-3 / 2) 0) :=
    (contDiffOn_etaEpd h).comp hslice (fun _s hs => ⟨by norm_num, hs⟩)
  exact (contDiffOn_const.mul hη).exp

lemma exists_g0Coll_bounds {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ∃ m_raw M_raw : ℝ, 0 < m_raw ∧ m_raw ≤ M_raw ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 0, m_raw ≤ g0Coll p_star α s ∧ g0Coll p_star α s ≤ M_raw := by
  have hne : (Set.Icc (-1 : ℝ) 0).Nonempty := ⟨0, by norm_num, le_rfl⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_g0Coll h)
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuousOn_g0Coll h)
  refine ⟨g0Coll p_star α s_min, g0Coll p_star α s_max, g0Coll_pos _ _ _,
    hs_min hs_max_mem, fun s hs => ⟨hs_min hs, hs_max hs⟩⟩

/-- Normalization constant `V_{\text{raw}} = \int_{-1}^0 \exp(2 \eta(0, s))\,ds > 0`. -/
def V_rawColl (p_star α : ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..0, g0Coll p_star α s

lemma V_rawColl_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 < V_rawColl p_star α := by
  obtain ⟨m_raw, _, hm_pos, _, hbd⟩ := exists_g0Coll_bounds h
  have hint : IntervalIntegrable (g0Coll p_star α) volume (-1) 0 :=
    (continuousOn_g0Coll h).intervalIntegrable_of_Icc (by norm_num)
  have hle : (∫ _s in (-1 : ℝ)..0, m_raw) ≤ V_rawColl p_star α :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const) hint
      (fun s hs => (hbd s hs).1)
  have hconst : (∫ _s in (-1 : ℝ)..0, m_raw) = m_raw := by simp
  linarith

/-- Normalized optical coordinate `v_{\text{opt}}(v) \in [-1, 0]` solving
`v_{\text{opt}}(-1) = -1`, `v_{\text{opt}}(0) = 0`, and
`v_{\text{opt}}'(v) = \exp(2 \eta(0, v)) / V_{\text{raw}}` on `(-1, 0)`. -/
def v_optColl (p_star α v : ℝ) : ℝ :=
  -(∫ s in v..0, g0Coll p_star α s) / V_rawColl p_star α

lemma v_optColl_bot {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    v_optColl p_star α (-1) = -1 := by
  unfold v_optColl V_rawColl
  have hpos := V_rawColl_pos h
  unfold V_rawColl at hpos
  field_simp [hpos.ne']

lemma v_optColl_top (p_star α : ℝ) :
    v_optColl p_star α 0 = 0 := by
  simp [v_optColl]

lemma v_optColl_eq_sub_half {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    v_optColl p_star α v =
      ((∫ s in (-1 / 2 : ℝ)..v, g0Coll p_star α s) -
        (∫ s in (-1 / 2 : ℝ)..0, g0Coll p_star α s)) / V_rawColl p_star α := by
  have hcont := continuousOn_g0Coll h
  have hint1 : IntervalIntegrable (g0Coll p_star α) volume (-1 / 2) v :=
    hcont.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hv) |>.intervalIntegrable
  have hint2 : IntervalIntegrable (g0Coll p_star α) volume v 0 :=
    hcont.mono (Set.uIcc_subset_Icc hv ⟨by norm_num, le_rfl⟩) |>.intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  unfold v_optColl
  congr 1
  linarith

lemma continuousOn_v_optColl {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (v_optColl p_star α) (Set.Icc (-1) 0) := by
  obtain ⟨_, M_raw, hm_pos, hmM, hbd⟩ := exists_g0Coll_bounds h
  have hM_pos : 0 < M_raw := lt_of_lt_of_le hm_pos hmM
  have hprim : ContinuousOn (fun v : ℝ => ∫ s in (-1 / 2 : ℝ)..v, g0Coll p_star α s)
      (Set.Icc (-1) 0) := by
    rw [Metric.continuousOn_iff]
    intro v₀ hv₀ ε hε
    refine ⟨ε / M_raw, div_pos hε hM_pos, fun v hv hdist => ?_⟩
    have hcont := continuousOn_g0Coll h
    have hint1 : IntervalIntegrable (g0Coll p_star α) volume (-1 / 2) v₀ :=
      hcont.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hv₀) |>.intervalIntegrable
    have hint2 : IntervalIntegrable (g0Coll p_star α) volume v₀ v :=
      hcont.mono (Set.uIcc_subset_Icc hv₀ hv) |>.intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hdiff : (∫ s in (-1 / 2 : ℝ)..v, g0Coll p_star α s) -
        (∫ s in (-1 / 2 : ℝ)..v₀, g0Coll p_star α s) =
        ∫ s in v₀..v, g0Coll p_star α s := by linarith
    rw [Real.dist_eq, hdiff]
    have hsub : Set.uIoc v₀ v ⊆ Set.Icc (-1) 0 :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hv₀ hv)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M_raw) (f := g0Coll p_star α) (a := v₀) (b := v) fun s hs => by
        rw [Real.norm_eq_abs, abs_of_pos (g0Coll_pos _ _ _)]
        exact (hbd s (hsub hs)).2
    rw [Real.norm_eq_abs] at hnorm
    rw [Real.dist_eq] at hdist
    calc |∫ s in v₀..v, g0Coll p_star α s|
        ≤ M_raw * |v - v₀| := hnorm
      _ < M_raw * (ε / M_raw) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hfn : ContinuousOn
      (fun v : ℝ => ((∫ s in (-1 / 2 : ℝ)..v, g0Coll p_star α s) -
        (∫ s in (-1 / 2 : ℝ)..0, g0Coll p_star α s)) / V_rawColl p_star α)
      (Set.Icc (-1) 0) :=
    (hprim.sub continuousOn_const).div_const _
  exact hfn.congr fun v hv => v_optColl_eq_sub_half h hv

lemma hasDerivAt_v_optColl {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (v_optColl p_star α) (g0Coll p_star α v / V_rawColl p_star α) v := by
  have hcont := continuousOn_g0Coll h
  have hint : IntervalIntegrable (g0Coll p_star α) volume (-1 / 2) v :=
    hcont.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩)
      |>.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (g0Coll p_star α) (𝓝 v) volume :=
    (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv
  have hcontAt : ContinuousAt (g0Coll p_star α) v :=
    hcont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) Set.Ioo_subset_Icc_self)
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hd_sub := (hd_int.sub_const (∫ s in (-1 / 2 : ℝ)..0, g0Coll p_star α s)).div_const
    (V_rawColl p_star α)
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
  exact v_optColl_eq_sub_half h ⟨hs.1.le, hs.2.le⟩

lemma contDiffOn_v_optColl {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (v_optColl p_star α) (Set.Ioo (-1) 0) := by
  have hdiffOn : DifferentiableOn ℝ (v_optColl p_star α) (Set.Ioo (-1) 0) :=
    fun v hv => (hasDerivAt_v_optColl h hv).differentiableAt.differentiableWithinAt
  have hderiv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => g0Coll p_star α v / V_rawColl p_star α) (Set.Ioo (-1) 0) :=
    ((contDiffOn_g0Coll h).mono fun _s hs => ⟨by linarith [hs.1], hs.2⟩).div_const _
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    push_cast
    rw [contDiffOn_zero]
    exact (continuousOn_v_optColl h).mono Set.Ioo_subset_Icc_self
  | succ k _ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hdiffOn, fun hk => by simp at hk, ?_⟩
    exact (hderiv_sm.of_le (WithTop.coe_le_coe.mpr le_top)).congr fun v hv => (hasDerivAt_v_optColl h hv).deriv

lemma deriv2_v_optColl {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (deriv (v_optColl p_star α)) v =
      2 * deriv (etaEpd p_star α 0) v * deriv (v_optColl p_star α) v := by
  have hev : deriv (v_optColl p_star α) =ᶠ[𝓝 v]
      fun s => Real.exp (2 * etaEpd p_star α 0 s) / V_rawColl p_star α := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact (hasDerivAt_v_optColl h hs).deriv
  rw [hev.deriv_eq]
  have hd_η : HasDerivAt (etaEpd p_star α 0) (deriv (etaEpd p_star α 0) v) v :=
    (hasDerivAt_etaEpd_v h (by norm_num : (-1 : ℝ) < 0) ⟨by linarith [hv.1], hv.2⟩).deriv ▸
      (hasDerivAt_etaEpd_v h (by norm_num : (-1 : ℝ) < 0) ⟨by linarith [hv.1], hv.2⟩)
  have hd_exp : HasDerivAt (fun s => Real.exp (2 * etaEpd p_star α 0 s) / V_rawColl p_star α)
      (2 * deriv (etaEpd p_star α 0) v *
        (Real.exp (2 * etaEpd p_star α 0 v) / V_rawColl p_star α)) v := by
    have h1 := ((hd_η.const_mul 2).exp).div_const (V_rawColl p_star α)
    exact h1.congr_deriv (by ring)
  rw [hd_exp.deriv, (hasDerivAt_v_optColl h hv).deriv]
  rfl

lemma exists_v_optColl_bounds {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ∃ m_0 M_0 : ℝ, 0 < m_0 ∧ m_0 ≤ M_0 ∧
      ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
        v_optColl p_star α v ∈ Set.Ioo (-1 : ℝ) 0 ∧
        m_0 ≤ deriv (v_optColl p_star α) v ∧
        deriv (v_optColl p_star α) v ≤ M_0 ∧
        m_0 * (-v) ≤ -v_optColl p_star α v ∧
        -v_optColl p_star α v ≤ M_0 * (-v) := by
  obtain ⟨m_raw, M_raw, hm_pos, hmM, hbd⟩ := exists_g0Coll_bounds h
  have hV_pos := V_rawColl_pos h
  refine ⟨m_raw / V_rawColl p_star α, M_raw / V_rawColl p_star α,
    div_pos hm_pos hV_pos, div_le_div_of_nonneg_right hmM hV_pos.le, ?_⟩
  intro v hv
  have hvp_eq := (hasDerivAt_v_optColl h hv).deriv
  have hv_cc : v ∈ Set.Icc (-1 : ℝ) 0 := ⟨hv.1.le, hv.2.le⟩
  have hm_le : m_raw / V_rawColl p_star α ≤ deriv (v_optColl p_star α) v := by
    rw [hvp_eq]; exact div_le_div_of_nonneg_right (hbd v hv_cc).1 hV_pos.le
  have hM_ge : deriv (v_optColl p_star α) v ≤ M_raw / V_rawColl p_star α := by
    rw [hvp_eq]; exact div_le_div_of_nonneg_right (hbd v hv_cc).2 hV_pos.le
  have hint_g : IntervalIntegrable (g0Coll p_star α) volume v 0 :=
    (continuousOn_g0Coll h).mono (Set.uIcc_subset_Icc hv_cc ⟨by norm_num, le_rfl⟩)
      |>.intervalIntegrable
  have hint_low : m_raw * (-v) ≤ ∫ s in v..0, g0Coll p_star α s := by
    have h1 := intervalIntegral.integral_mono_on hv.2.le intervalIntegrable_const hint_g
      (fun s hs => (hbd s ⟨le_trans hv.1.le hs.1, hs.2⟩).1)
    simp at h1; nlinarith [h1]
  have hint_high : (∫ s in v..0, g0Coll p_star α s) ≤ M_raw * (-v) := by
    have h1 := intervalIntegral.integral_mono_on hv.2.le hint_g intervalIntegrable_const
      (fun s hs => (hbd s ⟨le_trans hv.1.le hs.1, hs.2⟩).2)
    simp at h1; nlinarith [h1]
  have hneg_eq : -v_optColl p_star α v = (∫ s in v..0, g0Coll p_star α s) / V_rawColl p_star α := by
    unfold v_optColl; ring
  have hlow_v : (m_raw / V_rawColl p_star α) * (-v) ≤ -v_optColl p_star α v := by
    rw [hneg_eq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hint_low hV_pos.le
  have hhigh_v : -v_optColl p_star α v ≤ (M_raw / V_rawColl p_star α) * (-v) := by
    rw [hneg_eq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hint_high hV_pos.le
  have hsm : StrictMonoOn (v_optColl p_star α) (Set.Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 0) (continuousOn_v_optColl h) ?_
    intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_v_optColl h hs).deriv]
    exact div_pos (g0Coll_pos _ _ _) hV_pos
  have hrange : v_optColl p_star α v ∈ Set.Ioo (-1 : ℝ) 0 := by
    refine ⟨?_, ?_⟩
    · rw [← v_optColl_bot h]
      exact hsm ⟨le_rfl, by norm_num⟩ hv_cc hv.1
    · rw [← v_optColl_top p_star α]
      exact hsm hv_cc ⟨by norm_num, le_rfl⟩ hv.2
  exact ⟨hrange, hm_le, hM_ge, hlow_v, hhigh_v⟩

/-- Chosen positive lower derivative bound `m_0 > 0` for `v_optColl p_star α` on `(-1, 0)`. -/
def m0Coll (p_star α : ℝ) (h : ValidEpdParams p_star α) : ℝ :=
  Classical.choose (exists_v_optColl_bounds h)

/-- Chosen positive upper derivative bound `M_0 ≥ m_0` for `v_optColl p_star α` on `(-1, 0)`. -/
def M0Coll (p_star α : ℝ) (h : ValidEpdParams p_star α) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_v_optColl_bounds h))

lemma m0Coll_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 < m0Coll p_star α h :=
  (Classical.choose_spec (Classical.choose_spec (exists_v_optColl_bounds h))).1

lemma m0Coll_le_M0Coll {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    m0Coll p_star α h ≤ M0Coll p_star α h :=
  (Classical.choose_spec (Classical.choose_spec (exists_v_optColl_bounds h))).2.1

lemma M0Coll_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 < M0Coll p_star α h :=
  lt_of_lt_of_le (m0Coll_pos h) (m0Coll_le_M0Coll h)

lemma v_optColl_bounds_spec {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    v_optColl p_star α v ∈ Set.Ioo (-1 : ℝ) 0 ∧
    m0Coll p_star α h ≤ deriv (v_optColl p_star α) v ∧
    deriv (v_optColl p_star α) v ≤ M0Coll p_star α h ∧
    m0Coll p_star α h * (-v) ≤ -v_optColl p_star α v ∧
    -v_optColl p_star α v ≤ M0Coll p_star α h * (-v) :=
  (Classical.choose_spec (Classical.choose_spec (exists_v_optColl_bounds h))).2.2 v hv

/-- Elementary integral bound `∫_{t ∈ [a, b]} (2 + t)⁻¹² dt ≤ 1` for `-1 < a ≤ b`. -/
private lemma integral_inv_two_add_sq_le_one {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) :
    (∫ t in a..b, ((2 + t)⁻¹) ^ 2) ≤ 1 := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => -(2 + s)⁻¹) (((2 + t)⁻¹) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hpos : 0 < 2 + t := by linarith [ht.1]
    have hlin : HasDerivAt (fun s : ℝ => 2 + s) 1 t :=
      ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 := (hlin.inv hpos.ne').neg
    exact h1.congr_deriv (by field_simp [hpos.ne'])
  have hint : IntervalIntegrable (fun t : ℝ => ((2 + t)⁻¹) ^ 2) volume a b := by
    refine (ContinuousOn.pow (continuousOn_const.add continuousOn_id |>.inv₀ ?_) 2)
      |>.intervalIntegrable
    intro t ht
    dsimp
    rw [Set.uIcc_of_le hab] at ht
    linarith [ha, ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha_pos : 1 < 2 + a := by linarith
  have hb_pos : 0 < 2 + b := by linarith
  have ha_inv : (2 + a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_pos
  have hb_inv : 0 < (2 + b)⁻¹ := inv_pos.mpr hb_pos
  linarith

/-- Global upper bound `etaEpd u v - etaEpd 0 v ≤ 2` across all `(u, v) ∈ (-1, +∞) × [-1, 0]`. -/
lemma etaEpd_sub_zero_le_two {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    etaEpd p_star α u v - etaEpd p_star α 0 v ≤ 2 := by
  have hdiff : etaEpd p_star α u v - etaEpd p_star α 0 v =
      -(1 / 4 : ℝ) * Real.log (3 + u + v) + (1 / 4 : ℝ) * Real.log (3 + 0 + v) +
        (∫ t in (0 : ℝ)..u, P_epd p_star α t v) := by
    unfold etaEpd
    rw [intervalIntegral.integral_same]
    ring
  rw [hdiff]
  have hU_gt1 : 1 < 3 + u + v := by linarith [hv.1]
  have hlog1 : -(1 / 4 : ℝ) * Real.log (3 + u + v) ≤ 0 := by
    have := Real.log_pos hU_gt1; linarith
  have hlog2 : (1 / 4 : ℝ) * Real.log (3 + 0 + v) ≤ 1 := by
    have hpos : 0 < 3 + 0 + v := by linarith [hv.1]
    have hle_exp : 3 + 0 + v ≤ Real.exp 4 := by
      have h5 : (5 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp 4; linarith
      linarith [hv.2]
    have hlog_le : Real.log (3 + 0 + v) ≤ 4 :=
      (Real.log_le_log hpos hle_exp).trans_eq (Real.log_exp 4)
    calc (1 / 4 : ℝ) * Real.log (3 + 0 + v)
        ≤ (1 / 4 : ℝ) * 4 := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ = 1 := by norm_num
  have hP_int_le : (∫ t in (0 : ℝ)..u, P_epd p_star α t v) ≤ 1 := by
    have hP_cont : ContinuousOn (fun t : ℝ => P_epd p_star α t v) (Set.Ioi (-1)) :=
      (continuousOn_P_epd h).comp (f := fun t : ℝ => (t, v))
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hv⟩)
    rcases le_or_gt u 0 with hu0 | hu_pos
    · rw [← neg_neg (∫ t in (0 : ℝ)..u, P_epd p_star α t v),
        ← intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ t in u..0, P_epd p_star α t v := by
        refine intervalIntegral.integral_nonneg hu0 fun t ht => ?_
        unfold P_epd
        exact mul_nonneg (by linarith [hu, ht.1, hv.1]) (sq_nonneg _)
      linarith
    · have hint_P : IntervalIntegrable (fun t => P_epd p_star α t v) volume 0 u :=
        (hP_cont.mono fun t ht => by
          change -1 < t; rw [Set.uIcc_of_le hu_pos.le] at ht; linarith [ht.1]).intervalIntegrable
      have hint_dom1 : IntervalIntegrable (fun t : ℝ => ((2 + t)⁻¹) ^ 2) volume 0 u := by
        refine (ContinuousOn.pow (continuousOn_const.add continuousOn_id |>.inv₀ ?_) 2)
          |>.intervalIntegrable
        intro t ht; dsimp; rw [Set.uIcc_of_le hu_pos.le] at ht; linarith [ht.1]
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) u, P_epd p_star α t v ≤ ((2 + t)⁻¹) ^ 2 := by
        intro t ht
        unfold P_epd
        have hU_le : 3 + t + v ≤ 2 * (2 + t) := by linarith [hv.2, ht.1]
        have hdu := dpsiEpd_u_abs_le h (by linarith [ht.1]) hv
        have ha_le : aEpd p_star ≤ 1 / 2 := (aEpd_le_thousandth p_star).trans (by norm_num)
        have hdu_sq : (dpsiEpd_u p_star α t v) ^ 2 ≤ (1 / 4 : ℝ) * (2 + t) ^ (-3 : ℝ) := by
          have h1 : |dpsiEpd_u p_star α t v| ≤ (1 / 2 : ℝ) * (2 + t) ^ (-3 / 2 : ℝ) :=
            hdu.trans (mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg (by linarith [ht.1]) _))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow, ← Real.rpow_natCast ((2 + t) ^ (-3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by linarith [ht.1])] at h2
          exact h2.trans_eq (by norm_num)
        calc (3 + t + v) * (dpsiEpd_u p_star α t v) ^ 2
            ≤ (2 * (2 + t)) * ((1 / 4 : ℝ) * (2 + t) ^ (-3 : ℝ)) :=
              mul_le_mul hU_le hdu_sq (sq_nonneg _) (by linarith [ht.1])
          _ = (1 / 2 : ℝ) * ((2 + t) ^ (1 : ℝ) * (2 + t) ^ (-3 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 2 : ℝ) * ((2 + t)⁻¹) ^ 2 := by
              rw [← Real.rpow_add (by linarith [ht.1])]
              have : (1 : ℝ) + -3 = -((2 : ℕ) : ℝ) := by push_cast; ring
              rw [this, Real.rpow_neg (by linarith [ht.1]), Real.rpow_natCast, inv_pow]
          _ ≤ ((2 + t)⁻¹) ^ 2 := by nlinarith [sq_nonneg (2 + t)⁻¹]
      exact (intervalIntegral.integral_mono_on hu_pos.le hint_P hint_dom1 hpt).trans
        (integral_inv_two_add_sq_le_one (by norm_num) hu_pos.le)
  linarith only [hlog1, hlog2, hP_int_le]

/-- Reverse lapse difference bound `etaEpd 0 v - etaEpd u v ≤ 3 + u` across all
`(u, v) ∈ (-1, +∞) × [-1, 0]`. -/
lemma etaEpd_zero_sub_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    etaEpd p_star α 0 v - etaEpd p_star α u v ≤ 3 + u := by
  have hdiff : etaEpd p_star α 0 v - etaEpd p_star α u v =
      (1 / 4 : ℝ) * Real.log (3 + u + v) - (1 / 4 : ℝ) * Real.log (3 + 0 + v) -
        (∫ t in (0 : ℝ)..u, P_epd p_star α t v) := by
    unfold etaEpd
    rw [intervalIntegral.integral_same]
    ring
  rw [hdiff]
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hlog1 : (1 / 4 : ℝ) * Real.log (3 + u + v) ≤ 2 + u := by
    have h1 : Real.log (3 + u + v) ≤ 3 + u + v := Real.log_le_self hU_pos.le
    have h2 : (1 / 4 : ℝ) * Real.log (3 + u + v) ≤ (1 / 4 : ℝ) * (3 + u + v) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith [hv.2]
  have hlog2 : 0 ≤ (1 / 4 : ℝ) * Real.log (3 + 0 + v) := by
    have : 1 ≤ 3 + 0 + v := by linarith [hv.1]
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have hP_int_ge : -1 ≤ ∫ t in (0 : ℝ)..u, P_epd p_star α t v := by
    have hP_cont : ContinuousOn (fun t : ℝ => P_epd p_star α t v) (Set.Ioi (-1)) :=
      (continuousOn_P_epd h).comp (f := fun t : ℝ => (t, v))
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hv⟩)
    rcases le_or_gt 0 u with hu0 | hu_neg
    · have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, P_epd p_star α t v := by
        refine intervalIntegral.integral_nonneg hu0 fun t ht => ?_
        unfold P_epd
        exact mul_nonneg (by linarith [ht.1, hv.1]) (sq_nonneg _)
      linarith
    · rw [← neg_neg (∫ t in (0 : ℝ)..u, P_epd p_star α t v),
        ← intervalIntegral.integral_symm]
      have hint_P : IntervalIntegrable (fun t => P_epd p_star α t v) volume u 0 :=
        (hP_cont.mono fun t ht => by
          change -1 < t; rw [Set.uIcc_of_le hu_neg.le] at ht; linarith [hu, ht.1]).intervalIntegrable
      have hint_dom1 : IntervalIntegrable (fun t : ℝ => ((2 + t)⁻¹) ^ 2) volume u 0 := by
        refine (ContinuousOn.pow (continuousOn_const.add continuousOn_id |>.inv₀ ?_) 2)
          |>.intervalIntegrable
        intro t ht; dsimp; rw [Set.uIcc_of_le hu_neg.le] at ht; linarith [hu, ht.1]
      have hpt : ∀ t ∈ Set.Icc u (0 : ℝ), P_epd p_star α t v ≤ ((2 + t)⁻¹) ^ 2 := by
        intro t ht
        unfold P_epd
        have hU_le : 3 + t + v ≤ 2 * (2 + t) := by linarith [hu, ht.1, hv.2]
        have hdu := dpsiEpd_u_abs_le h (by linarith [hu, ht.1]) hv
        have ha_le : aEpd p_star ≤ 1 / 2 := (aEpd_le_thousandth p_star).trans (by norm_num)
        have hdu_sq : (dpsiEpd_u p_star α t v) ^ 2 ≤ (1 / 4 : ℝ) * (2 + t) ^ (-3 : ℝ) := by
          have h1 : |dpsiEpd_u p_star α t v| ≤ (1 / 2 : ℝ) * (2 + t) ^ (-3 / 2 : ℝ) :=
            hdu.trans (mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg (by linarith [hu, ht.1]) _))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow, ← Real.rpow_natCast ((2 + t) ^ (-3 / 2 : ℝ)) 2,
            ← Real.rpow_mul (by linarith [hu, ht.1])] at h2
          exact h2.trans_eq (by norm_num)
        calc (3 + t + v) * (dpsiEpd_u p_star α t v) ^ 2
            ≤ (2 * (2 + t)) * ((1 / 4 : ℝ) * (2 + t) ^ (-3 : ℝ)) :=
              mul_le_mul hU_le hdu_sq (sq_nonneg _) (by linarith [hu, ht.1])
          _ = (1 / 2 : ℝ) * ((2 + t) ^ (1 : ℝ) * (2 + t) ^ (-3 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 2 : ℝ) * ((2 + t)⁻¹) ^ 2 := by
              rw [← Real.rpow_add (by linarith [hu, ht.1])]
              have : (1 : ℝ) + -3 = -((2 : ℕ) : ℝ) := by push_cast; ring
              rw [this, Real.rpow_neg (by linarith [hu, ht.1]), Real.rpow_natCast, inv_pow]
          _ ≤ ((2 + t)⁻¹) ^ 2 := by nlinarith [sq_nonneg (2 + t)⁻¹]
      have hle1 := (intervalIntegral.integral_mono_on hu_neg.le hint_P hint_dom1 hpt).trans
        (integral_inv_two_add_sq_le_one hu hu_neg.le)
      linarith
  linarith only [hlog1, hlog2, hP_int_ge]

/-- Global uniform-in-`u` bound on `|∂_v η(u, v) - ∂_v η(0, v)|` across all `u > -1` and
`v ∈ (-1, 0)`. -/
lemma abs_deriv_etaEpd_v_sub_zero_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    |deriv (etaEpd p_star α u) v - deriv (etaEpd p_star α 0) v| ≤
      1 + (1 + 2 * p_star) * epdEnv p_star α (-v) := by
  let a : ℝ := min 0 u
  let b : ℝ := max 0 u
  have ha : -1 < a := lt_min (by norm_num) hu
  have hab : a ≤ b := min_le_max
  let g : ℝ → ℝ := fun t => deriv (etaEpd p_star α t) v
  let g' : ℝ → ℝ := fun t =>
    1 / (4 * (3 + t + v) ^ 2) - dpsiEpd_u p_star α t v * dpsiEpd_v p_star α t v
  have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_detaEpd_vu h (lt_of_lt_of_le ha ht.1) hv_epd
  have hg'_cont : ContinuousOn g' (Set.Ioi (-1)) := by
    have hslice : ContinuousOn (fun t : ℝ => (t, v)) (Set.Ioi (-1)) :=
      continuousOn_id.prodMk continuousOn_const
    have h1 : ContinuousOn (fun t : ℝ => 1 / (4 * (3 + t + v) ^ 2)) (Set.Ioi (-1)) :=
      continuousOn_const.div
        (continuousOn_const.mul
          (((continuousOn_const.add continuousOn_id).add continuousOn_const).pow 2))
        (fun t ht => by
          dsimp
          have ht' : -1 < t := ht
          have hU' : 0 < 3 + t + v := by linarith [hv.1]
          exact (by positivity : 0 < 4 * (3 + t + v) ^ 2).ne')
    have h2 : ContinuousOn (fun t : ℝ => dpsiEpd_u p_star α t v) (Set.Ioi (-1)) :=
      (contDiffOn_dpsiEpd_u h).continuousOn.comp (f := fun t : ℝ => (t, v)) hslice
        (fun t ht => ⟨ht, hv_epd⟩)
    have h3 : ContinuousOn (fun t : ℝ => dpsiEpd_v p_star α t v) (Set.Ioi (-1)) :=
      (contDiffOn_dpsiEpd_v h).continuousOn.comp (f := fun t : ℝ => (t, v)) hslice
        (fun t ht => ⟨ht, hv_epd⟩)
    exact h1.sub (h2.mul h3)
  have hint_g' : IntervalIntegrable g' volume a b :=
    (hg'_cont.mono fun t ht => by
      rw [Set.uIcc_of_le hab] at ht; exact lt_of_lt_of_le ha ht.1).intervalIntegrable
  let C_v : ℝ := 1 + (1 + 2 * p_star) * epdEnv p_star α (-v)
  have hC_nn : 0 ≤ C_v := by
    dsimp [C_v]; positivity [h.hp_pos, epdEnv_nonneg p_star α (-v)]
  have hpt : ∀ t ∈ Set.Icc a b, |g' t| ≤ C_v * ((2 + t)⁻¹) ^ 2 := by
    intro t ht
    have ht_gt : -1 < t := lt_of_lt_of_le ha ht.1
    have ht2 : 1 < 2 + t := by linarith
    have hU_ge : 2 + t ≤ 3 + t + v := by linarith [hv.1]
    have hterm1 : |1 / (4 * (3 + t + v) ^ 2)| ≤ ((2 + t)⁻¹) ^ 2 := by
      have hU_pos' : 0 < 3 + t + v := by linarith
      rw [abs_of_pos (by positivity)]
      have hsq : (2 + t) ^ 2 ≤ 4 * (3 + t + v) ^ 2 := by nlinarith
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) hsq
    have hdu := (dpsiEpd_u_abs_le h ht_gt ⟨hv.1.le, hv.2.le⟩).trans
      (mul_le_mul_of_nonneg_right ((aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1))
        (Real.rpow_nonneg (by linarith) _))
    rw [one_mul] at hdu
    have hdv_pos := (dpsiEpd_v_pos h ht_gt hv_epd).le
    have hdv := dpsiEpd_v_le h ht_gt hv
    have ha_half : aEpd p_star / 2 ≤ 1 := by linarith [aEpd_le_thousandth p_star]
    have hU_rpow : (3 + t + v) ^ (-1 / 2 : ℝ) ≤ (2 + t) ^ (-1 / 2 : ℝ) :=
      rpow_anti_of_nonpos (by linarith) hU_ge (by norm_num)
    have hdv_le2 : |dpsiEpd_v p_star α t v| ≤
        (1 + 2 * p_star) * (2 + t) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v) := by
      rw [abs_of_nonneg hdv_pos]
      calc dpsiEpd_v p_star α t v
          ≤ (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + t + v) ^ (-1 / 2 : ℝ) *
              epdEnv p_star α (-v) := hdv
        _ ≤ 1 * (1 + 2 * p_star) * (2 + t) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v) := by
            refine mul_le_mul_of_nonneg_right ?_ (epdEnv_nonneg _ _ _)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right ha_half (by positivity [h.hp_pos]))
              hU_rpow (Real.rpow_nonneg (by linarith) _) (by positivity [h.hp_pos])
        _ = (1 + 2 * p_star) * (2 + t) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v) := by ring
    have hprod : |dpsiEpd_u p_star α t v * dpsiEpd_v p_star α t v| ≤
        ((1 + 2 * p_star) * epdEnv p_star α (-v)) * ((2 + t)⁻¹) ^ 2 := by
      rw [abs_mul]
      calc |dpsiEpd_u p_star α t v| * |dpsiEpd_v p_star α t v|
          ≤ (2 + t) ^ (-3 / 2 : ℝ) *
              ((1 + 2 * p_star) * (2 + t) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v)) :=
            mul_le_mul hdu hdv_le2 (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
        _ = ((1 + 2 * p_star) * epdEnv p_star α (-v)) *
              ((2 + t) ^ (-3 / 2 : ℝ) * (2 + t) ^ (-1 / 2 : ℝ)) := by ring
        _ = ((1 + 2 * p_star) * epdEnv p_star α (-v)) * ((2 + t)⁻¹) ^ 2 := by
            rw [← Real.rpow_add (by linarith)]
            have : (-3 / 2 : ℝ) + -1 / 2 = -((2 : ℕ) : ℝ) := by push_cast; ring
            rw [this, Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
    have htri : |g' t| ≤ |1 / (4 * (3 + t + v) ^ 2)| +
        |dpsiEpd_u p_star α t v * dpsiEpd_v p_star α t v| := by
      dsimp [g']
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    calc |g' t| ≤ ((2 + t)⁻¹) ^ 2 +
          ((1 + 2 * p_star) * epdEnv p_star α (-v)) * ((2 + t)⁻¹) ^ 2 :=
        htri.trans (add_le_add hterm1 hprod)
      _ = C_v * ((2 + t)⁻¹) ^ 2 := by dsimp [C_v]; ring
  have hsub_eq : |g u - g 0| = |g b - g a| := by
    rcases le_total 0 u with h0u | hu0
    · simp [a, b, min_eq_left h0u, max_eq_right h0u]
    · simp [a, b, min_eq_right hu0, max_eq_left hu0, abs_sub_comm]
  rw [hsub_eq, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g']
  have hint_abs : IntervalIntegrable (fun t => |g' t|) volume a b := hint_g'.norm
  have hint_dom : IntervalIntegrable (fun t => C_v * ((2 + t)⁻¹) ^ 2) volume a b := by
    refine ((ContinuousOn.pow (continuousOn_const.add continuousOn_id |>.inv₀ ?_) 2).const_mul C_v)
      |>.intervalIntegrable
    intro t ht; dsimp; rw [Set.uIcc_of_le hab] at ht; linarith [ha, ht.1]
  have h1 : |∫ t in a..b, g' t| ≤ ∫ t in a..b, |g' t| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : (∫ t in a..b, |g' t|) ≤ ∫ t in a..b, C_v * ((2 + t)⁻¹) ^ 2 :=
    intervalIntegral.integral_mono_on hab hint_abs hint_dom hpt
  rw [intervalIntegral.integral_const_mul] at h2
  calc |∫ t in a..b, g' t| ≤ C_v * ∫ t in a..b, ((2 + t)⁻¹) ^ 2 := h1.trans h2
    _ ≤ C_v * 1 := mul_le_mul_of_nonneg_left (integral_inv_two_add_sq_le_one ha hab) hC_nn
    _ = C_v := mul_one C_v

/-- Outgoing affine-like coordinate `u_{\text{aff}}(u) = \sqrt{2 + u}` on `(-1, +\infty)`. -/
def u_affColl (u : ℝ) : ℝ :=
  Real.sqrt (2 + u)

lemma contDiffOn_u_affColl : ContDiffOn ℝ (⊤ : ℕ∞) u_affColl (Set.Ioi (-1)) :=
  (contDiffOn_const.add contDiffOn_id).sqrt fun u hu => by
    change (2 : ℝ) + u ≠ 0; have : -1 < u := hu; linarith

lemma hasDerivAt_u_affColl {u : ℝ} (hu : -1 < u) :
    HasDerivAt u_affColl (1 / (2 * Real.sqrt (2 + u))) u := by
  unfold u_affColl
  have hlin : HasDerivAt (fun t => 2 + t) 1 u :=
    ((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)).congr_deriv (by ring)
  exact (hlin.sqrt (by linarith)).congr_deriv (by ring)

lemma deriv2_u_affColl {u : ℝ} (hu : -1 < u) :
    deriv (deriv u_affColl) u = -1 / (4 * (2 + u) * Real.sqrt (2 + u)) := by
  have hev : deriv u_affColl =ᶠ[𝓝 u] fun t => (2 * Real.sqrt (2 + t))⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    rw [(hasDerivAt_u_affColl ht).deriv, one_div]
  rw [hev.deriv_eq]
  have hs_pos : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr (by linarith)
  have hu2_ne : (2 + u : ℝ) ≠ 0 := by linarith
  have hd_den : HasDerivAt (fun t => 2 * Real.sqrt (2 + t)) (1 / Real.sqrt (2 + u)) u := by
    have h1 := (hasDerivAt_u_affColl hu).const_mul 2
    change HasDerivAt (fun t => 2 * Real.sqrt (2 + t)) _ u at h1
    exact h1.congr_deriv (by field_simp [hs_pos.ne'])
  have hinv := hd_den.inv (by positivity)
  have hsq : (Real.sqrt (2 + u)) ^ 2 = 2 + u := Real.sq_sqrt (by linarith)
  refine (hinv.congr_deriv ?_).deriv
  field_simp [hs_pos.ne', hu2_ne]
  rw [hsq]; ring

/-- Envelope `envVColl(V) = 1 + epdEnv(-V) ∈ L²(-1, 0) ∩ L¹(-1, 0)` in the optical coordinate `V`. -/
def envVColl (p_star α V : ℝ) : ℝ :=
  1 + epdEnv p_star α (-V)

lemma measurable_envVColl (p_star α : ℝ) : Measurable (envVColl p_star α) :=
  measurable_const.add ((measurable_epdEnv p_star α).comp measurable_neg)

lemma envVColl_nonneg (p_star α V : ℝ) : 0 ≤ envVColl p_star α V :=
  add_nonneg zero_le_one (epdEnv_nonneg p_star α (-V))

lemma memLp_envVColl_two {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    MemLp (envVColl p_star α) (ENNReal.ofReal 2) (volume.restrict (Set.Ioo (-1) 0)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨lt_of_le_of_lt
      ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 0)).measure_lt_top⟩
  exact (memLp_const (1 : ℝ)).add (memLp_neg_epdEnv_Ioo_two h le_rfl)

lemma integrable_envVColl {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    Integrable (envVColl p_star α) (volume.restrict (Set.Ioo (-1) 0)) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) :=
    ⟨lt_of_le_of_lt
      ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 0)).measure_lt_top⟩
  exact (memLp_envVColl_two h).integrable (by norm_num)

lemma epdEnv_le_of_neg_le_mul {p_star α M_0 v V : ℝ} (h : ValidEpdParams p_star α)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) (hV : V ∈ Set.Ioo (-1 : ℝ) 0)
    (hhigh : -V ≤ M_0 * (-v)) :
    epdEnv p_star α (-v) ≤ (max 1 M_0) ^ (1 / p_star) * epdEnv p_star α (-V) := by
  let K_M : ℝ := max 1 M_0
  have hK1 : 1 ≤ K_M := le_max_left 1 M_0
  have hK_pos : 0 < K_M := lt_of_lt_of_le zero_lt_one hK1
  have hnv : 0 < -v := by linarith [hv.2]
  have hnV : 0 < -V := by linarith [hV.2]
  have hdiv_le : (-V) / K_M ≤ -v := by
    rw [div_le_iff₀ hK_pos]
    exact hhigh.trans (by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 M_0) hnv.le
      linarith)
  have hdiv_mem : (-V) / K_M ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hnV hK_pos, (div_lt_iff₀ hK_pos).mpr (by linarith [hV.1, hK1])⟩
  have hnv_mem : -v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hnv, by linarith [hv.1]⟩
  calc epdEnv p_star α (-v)
      ≤ epdEnv p_star α ((-V) / K_M) := antitoneOn_epdEnv h hdiv_mem hnv_mem hdiv_le
    _ ≤ K_M ^ (1 / p_star) * epdEnv p_star α (-V) := epdEnv_div_le h hnV hK1

private lemma linear_env_step_bound {c1 c2 P K E1 E2 : ℝ}
    (hc2 : 0 ≤ c2) (hc12 : c1 ≤ c2)
    (hP : 0 ≤ P) (hK : 1 ≤ K) (hE2 : 0 ≤ E2) (hcmp : E1 ≤ K * E2) :
    c1 + c2 * P * E1 ≤ c2 * (1 + P) * K * (1 + E2) := by
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK
  have h1 : c1 ≤ c2 * K := by
    calc c1 ≤ c2 := hc12
      _ = c2 * 1 := (mul_one c2).symm
      _ ≤ c2 * K := mul_le_mul_of_nonneg_left hK hc2
  have h2 : c2 * P * E1 ≤ c2 * P * K * E2 := by
    calc c2 * P * E1 = (c2 * P) * E1 := by ring
      _ ≤ (c2 * P) * (K * E2) := mul_le_mul_of_nonneg_left hcmp (mul_nonneg hc2 hP)
      _ = c2 * P * K * E2 := by ring
  have h3 : 0 ≤ c2 * P * K + c2 * K * E2 :=
    add_nonneg (mul_nonneg (mul_nonneg hc2 hP) hK_nn) (mul_nonneg (mul_nonneg hc2 hK_nn) hE2)
  have hexp : c2 * (1 + P) * K * (1 + E2) =
      c2 * K + c2 * P * K * E2 + (c2 * P * K + c2 * K * E2) := by ring
  linarith only [h1, h2, h3, hexp]

private lemma linear_env_step_bound_one {P K E1 E2 : ℝ}
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hE2 : 0 ≤ E2) (hcmp : E1 ≤ K * E2) :
    1 + P * E1 ≤ (1 + P * K) * (1 + E2) := by
  have h1 : P * E1 ≤ P * K * E2 := by
    calc P * E1 ≤ P * (K * E2) := mul_le_mul_of_nonneg_left hcmp hP
      _ = P * K * E2 := by ring
  have h2 : 0 ≤ E2 + P * K := add_nonneg hE2 (mul_nonneg hP hK)
  have hexp : (1 + P * K) * (1 + E2) = 1 + P * K * E2 + (E2 + P * K) := by ring
  linarith only [h1, h2, hexp]

/-- Amplitude constant `CHColl` scaling the optical ray-ODE envelope `envVColl`. -/
def CHColl (p_star α : ℝ) (h : ValidEpdParams p_star α) : ℝ :=
  ((4 + 4 * (1 + 2 * p_star)) / m0Coll p_star α h) *
    (max 1 (M0Coll p_star α h)) ^ (1 / p_star)

lemma CHColl_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 < CHColl p_star α h := by
  unfold CHColl
  have hm := m0Coll_pos h
  have hK : 0 < max 1 (M0Coll p_star α h) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrp : 0 < (max 1 (M0Coll p_star α h)) ^ (1 / p_star) := Real.rpow_pos_of_pos hK _
  positivity [h.hp_pos]

lemma colliding_f_u_sum_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
      |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z| ≤
      1 / (3 + z 0 + z 1) + 2 * aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ) := by
  obtain ⟨_, _, _, hf₁0, hf₂0, _, _, _, _, _, _, _, _⟩ := collidingVacuumExpData4_partials h hz
  rw [hf₁0, hf₂0]
  have hU_pos : 0 < 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
  have h1 : |1 / (2 * (3 + z 0 + z 1)) - dpsiEpd_u p_star α (z 0) (z 1)| ≤
      1 / (2 * (3 + z 0 + z 1)) + |dpsiEpd_u p_star α (z 0) (z 1)| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos (by positivity)])
  have h2 : |1 / (2 * (3 + z 0 + z 1)) + dpsiEpd_u p_star α (z 0) (z 1)| ≤
      1 / (2 * (3 + z 0 + z 1)) + |dpsiEpd_u p_star α (z 0) (z 1)| :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)])
  have hdu := dpsiEpd_u_abs_le h hz.1 ⟨hz.2.1.le, hz.2.2.le⟩
  have hhalf : 1 / (2 * (3 + z 0 + z 1)) + 1 / (2 * (3 + z 0 + z 1)) =
      1 / (3 + z 0 + z 1) := by field_simp [hU_pos.ne']; ring
  linarith only [h1, h2, hdu, hhalf]

lemma colliding_f_v_sum_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
      |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z| ≤
      1 + 2 * (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by
  obtain ⟨_, _, _, _, _, hf₁1, hf₂1, _, _, _, _, _, _⟩ := collidingVacuumExpData4_partials h hz
  rw [hf₁1, hf₂1]
  have hU_gt1 : 1 < 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
  have hhalf_le : 1 / (2 * (3 + z 0 + z 1)) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
  have h1 : |1 / (2 * (3 + z 0 + z 1)) - dpsiEpd_v p_star α (z 0) (z 1)| ≤
      1 / 2 + |dpsiEpd_v p_star α (z 0) (z 1)| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos (by positivity)]; linarith only [hhalf_le])
  have h2 : |1 / (2 * (3 + z 0 + z 1)) + dpsiEpd_v p_star α (z 0) (z 1)| ≤
      1 / 2 + |dpsiEpd_v p_star α (z 0) (z 1)| :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)]; linarith only [hhalf_le])
  have hdv_pos := (dpsiEpd_v_pos h hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩).le
  have hdv := dpsiEpd_v_le h hz.1 ⟨hz.2.1, hz.2.2⟩
  have hU_rpow : (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one hU_gt1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have ha_half : aEpd p_star / 2 ≤ 1 := by linarith [aEpd_le_thousandth p_star]
  have hdv_le1 : |dpsiEpd_v p_star α (z 0) (z 1)| ≤
      (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by
    rw [abs_of_nonneg hdv_pos]
    calc dpsiEpd_v p_star α (z 0) (z 1)
        ≤ (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) *
            epdEnv p_star α (-z 1) := hdv
      _ ≤ 1 * (1 + 2 * p_star) * 1 * epdEnv p_star α (-z 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (epdEnv_nonneg _ _ _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right ha_half (by positivity [h.hp_pos]))
            hU_rpow (Real.rpow_nonneg (by linarith) _) (by positivity [h.hp_pos])
      _ = (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by ring
  linarith only [h1, h2, hdv_le1]

lemma colliding_ray_Uu_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    |deriv (deriv u_affColl) (z 0) -
        2 * pderiv4 0 (collidingVacuumExpData4 p_star α h).η4 z * deriv u_affColl (z 0)| /
      (deriv u_affColl (z 0)) ^ 2 ≤ 9 / (u_affColl (z 0)) ^ 2 := by
  obtain ⟨hη0, _, _, _, _, _, _, _, _, _, _, _, _⟩ := collidingVacuumExpData4_partials h hz
  have hu : -1 < z 0 := hz.1
  have hu2 : 1 < 2 + z 0 := by linarith
  have hU : 2 + z 0 ≤ 3 + z 0 + z 1 := by linarith [hz.2.1]
  have hU_pos : 0 < 3 + z 0 + z 1 := by linarith
  have hs_pos : 0 < Real.sqrt (2 + z 0) := Real.sqrt_pos.mpr (by linarith)
  have hs_ge1 : 1 ≤ Real.sqrt (2 + z 0) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu2.le
  have hsq_s : (Real.sqrt (2 + z 0)) ^ 2 = 2 + z 0 := Real.sq_sqrt (by linarith)
  rw [deriv2_u_affColl hu, (hasDerivAt_u_affColl hu).deriv, hη0]
  unfold u_affColl
  rw [hsq_s]
  have halg : (-1 / (4 * (2 + z 0) * Real.sqrt (2 + z 0)) -
      2 * (-1 / (4 * (3 + z 0 + z 1)) + (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2) *
        (1 / (2 * Real.sqrt (2 + z 0)))) =
      (-(1 + z 1) / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0))) -
        ((3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)) := by
    field_simp [hU_pos.ne', hs_pos.ne', (show (2 + z 0 : ℝ) ≠ 0 by linarith)]
    ring
  have hden_eq : (1 / (2 * Real.sqrt (2 + z 0))) ^ 2 = 1 / (4 * (2 + z 0)) := by
    rw [div_pow, one_pow, mul_pow, hsq_s]; norm_num
  rw [halg, hden_eq]
  have hquot : |-(1 + z 1) / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) -
      (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)| /
      (1 / (4 * (2 + z 0))) ≤
      |(1 + z 1)| / ((3 + z 0 + z 1) * Real.sqrt (2 + z 0)) +
        4 * (2 + z 0) * (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 /
          Real.sqrt (2 + z 0) := by
    have hpos4 : 0 < 4 * (2 + z 0) := by linarith
    rw [div_div_eq_mul_div, div_one, mul_comm _ (4 * (2 + z 0))]
    have htri : |-(1 + z 1) / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) -
        (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)| ≤
        |(1 + z 1)| / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) +
          (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0) := by
      have hden4_pos : 0 < 4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hU_pos) (by linarith)) hs_pos
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_div, abs_neg, abs_of_pos hden4_pos,
        abs_of_nonneg (div_nonneg (mul_nonneg hU_pos.le (sq_nonneg _)) hs_pos.le)]
    calc (4 * (2 + z 0)) *
          |-(1 + z 1) / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) -
            (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)|
        ≤ (4 * (2 + z 0)) *
          (|(1 + z 1)| / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) +
            (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)) :=
          mul_le_mul_of_nonneg_left htri hpos4.le
      _ = |(1 + z 1)| / ((3 + z 0 + z 1) * Real.sqrt (2 + z 0)) +
          4 * (2 + z 0) * (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 /
            Real.sqrt (2 + z 0) := by
          field_simp [hU_pos.ne', hs_pos.ne', (show (2 + z 0 : ℝ) ≠ 0 by linarith)]
  have hq1 : |(1 + z 1)| / ((3 + z 0 + z 1) * Real.sqrt (2 + z 0)) ≤ 1 / (2 + z 0) := by
    have habs1 : |1 + z 1| ≤ 1 := by
      rw [abs_of_pos (by linarith [hz.2.1])]; linarith [hz.2.2]
    calc |1 + z 1| / ((3 + z 0 + z 1) * Real.sqrt (2 + z 0))
        ≤ 1 / ((3 + z 0 + z 1) * Real.sqrt (2 + z 0)) :=
          div_le_div_of_nonneg_right habs1 (by positivity)
      _ ≤ 1 / (2 + z 0) :=
          one_div_le_one_div_of_le (by linarith) (by nlinarith only [hU, hs_ge1, hu2])
  have hq2 : 4 * (2 + z 0) * (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 /
      Real.sqrt (2 + z 0) ≤ 8 / (2 + z 0) := by
    have hdu := (dpsiEpd_u_abs_le h hu ⟨hz.2.1.le, hz.2.2.le⟩).trans
      (mul_le_mul_of_nonneg_right ((aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1))
        (Real.rpow_nonneg (by linarith) _))
    rw [one_mul] at hdu
    have hdu_sq : dpsiEpd_u p_star α (z 0) (z 1) ^ 2 ≤ 1 / (2 + z 0) ^ 3 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hdu 2
      rw [sq_abs, ← Real.rpow_natCast ((2 + z 0) ^ (-3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by linarith)] at h2
      have : (-3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by linarith), Real.rpow_natCast, ← one_div] at h2
      exact h2
    have hU2 : 3 + z 0 + z 1 ≤ 2 * (2 + z 0) := by linarith [hz.2.2, hu2]
    calc 4 * (2 + z 0) * (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 /
          Real.sqrt (2 + z 0)
        ≤ 4 * (2 + z 0) * (2 * (2 + z 0)) * (1 / (2 + z 0) ^ 3) / 1 := by
          have h4_pos : 0 < 4 * (2 + z 0) := by linarith
          refine div_le_div₀ (by positivity) ?_ zero_lt_one hs_ge1
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hU2 h4_pos.le)
            hdu_sq (sq_nonneg _) (by positivity)
      _ = 8 / (2 + z 0) := by
          field_simp [(show (2 + z 0 : ℝ) ≠ 0 by linarith)]; ring
  calc |-(1 + z 1) / (4 * (3 + z 0 + z 1) * (2 + z 0) * Real.sqrt (2 + z 0)) -
        (3 + z 0 + z 1) * dpsiEpd_u p_star α (z 0) (z 1) ^ 2 / Real.sqrt (2 + z 0)| /
        (1 / (4 * (2 + z 0)))
      ≤ 1 / (2 + z 0) + 8 / (2 + z 0) := hquot.trans (add_le_add hq1 hq2)
    _ = 9 / (2 + z 0) := by ring

lemma colliding_ray_Vu_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    2 * (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
      deriv u_affColl (z 0) ≤ 12 := by
  have hu : -1 < z 0 := hz.1
  have hu2 : 1 < 2 + z 0 := by linarith
  have hU : 2 + z 0 ≤ 3 + z 0 + z 1 := by linarith [hz.2.1]
  have hs_pos : 0 < Real.sqrt (2 + z 0) := Real.sqrt_pos.mpr (by linarith)
  have hs_ge1 : 1 ≤ Real.sqrt (2 + z 0) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu2.le
  have hsq_s : (Real.sqrt (2 + z 0)) ^ 2 = 2 + z 0 := Real.sq_sqrt (by linarith)
  rw [(hasDerivAt_u_affColl hu).deriv]
  have hf := colliding_f_u_sum_le h hz
  have ha1 : aEpd p_star ≤ 1 := (aEpd_le_thousandth p_star).trans (by norm_num)
  have hrpow_le : (2 + z 0) ^ (-3 / 2 : ℝ) ≤ 1 / (2 + z 0) := by
    have : (2 + z 0) ^ (-3 / 2 : ℝ) ≤ (2 + z 0) ^ (-((1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu2.le (by push_cast; norm_num)
    rwa [Real.rpow_neg (by linarith), Real.rpow_natCast, pow_one, ← one_div] at this
  have hf2 : |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
      |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z| ≤ 3 / (2 + z 0) := by
    have h1 : 1 / (3 + z 0 + z 1) ≤ 1 / (2 + z 0) :=
      one_div_le_one_div_of_le (by linarith) hU
    have h2 : 2 * aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ) ≤ 2 / (2 + z 0) := by
      calc 2 * aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ)
          ≤ 2 * 1 * (1 / (2 + z 0)) :=
            mul_le_mul (by linarith only [ha1]) hrpow_le
              (Real.rpow_nonneg (by linarith) _) (by norm_num)
        _ = 2 / (2 + z 0) := by ring
    calc |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|
        ≤ 1 / (2 + z 0) + 2 / (2 + z 0) := hf.trans (add_le_add h1 h2)
      _ = 3 / (2 + z 0) := by ring
  calc 2 * (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
        (1 / (2 * Real.sqrt (2 + z 0)))
      ≤ 2 * (3 / (2 + z 0)) / (1 / (2 * Real.sqrt (2 + z 0))) :=
        div_le_div_of_nonneg_right (by linarith only [hf2]) (by positivity)
    _ = 12 * (Real.sqrt (2 + z 0) / (2 + z 0)) := by
        field_simp [hs_pos.ne', (show (2 + z 0 : ℝ) ≠ 0 by linarith)]; ring
    _ = 12 / Real.sqrt (2 + z 0) := by
        field_simp [hs_pos.ne', (show (2 + z 0 : ℝ) ≠ 0 by linarith)]; linarith only [hsq_s]
    _ ≤ 12 := div_le_self (by norm_num) hs_ge1

lemma colliding_ray_Uv_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    2 * (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
      deriv (v_optColl p_star α) (z 1) ≤
      CHColl p_star α h * envVColl p_star α (v_optColl p_star α (z 1)) := by
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  obtain ⟨hV_mem, hm_le, _, _, hhigh⟩ := v_optColl_bounds_spec h hv
  have hm_0_pos := m0Coll_pos h
  have hKM_ge1 : 1 ≤ max 1 (M0Coll p_star α h) := le_max_left _ _
  have hKM_rpow_ge1 : 1 ≤ (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
    Real.one_le_rpow hKM_ge1 (one_div_nonneg.mpr h.hp_pos.le)
  have hf := colliding_f_v_sum_le h hz
  have hE_cmp := epdEnv_le_of_neg_le_mul h hv hV_mem hhigh
  calc 2 * (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
        deriv (v_optColl p_star α) (z 1)
      ≤ 2 * (1 + 2 * (1 + 2 * p_star) * epdEnv p_star α (-z 1)) / m0Coll p_star α h :=
        div_le_div₀ (by positivity [h.hp_pos, epdEnv_nonneg p_star α (-z 1)])
          (by linarith only [hf]) hm_0_pos hm_le
    _ ≤ CHColl p_star α h * envVColl p_star α (v_optColl p_star α (z 1)) := by
        unfold CHColl envVColl
        rw [div_le_iff₀ hm_0_pos]
        have hrhs : (4 + 4 * (1 + 2 * p_star)) / m0Coll p_star α h *
            (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
            (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) * m0Coll p_star α h =
            (4 + 4 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
              (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := by
          field_simp [hm_0_pos.ne']
        rw [hrhs]
        have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
        have hE_nn : 0 ≤ epdEnv p_star α (-v_optColl p_star α (z 1)) := epdEnv_nonneg _ _ _
        have hstep := linear_env_step_bound (c1 := 2) (c2 := 4)
          (by norm_num) (by norm_num) hp_nn hKM_rpow_ge1 hE_nn hE_cmp
        calc 2 * (1 + 2 * (1 + 2 * p_star) * epdEnv p_star α (-z 1))
            = 2 + 4 * (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by ring
          _ ≤ 4 * (1 + (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
                (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := hstep
          _ = (4 + 4 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
                (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := by ring

lemma colliding_ray_Vv_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    |deriv (deriv (v_optColl p_star α)) (z 1) -
        2 * pderiv4 1 (collidingVacuumExpData4 p_star α h).η4 z *
          deriv (v_optColl p_star α) (z 1)| /
      (deriv (v_optColl p_star α) (z 1)) ^ 2 ≤
      CHColl p_star α h * envVColl p_star α (v_optColl p_star α (z 1)) := by
  have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
  obtain ⟨hV_mem, hm_le, _, _, hhigh⟩ := v_optColl_bounds_spec h hv
  have hm_0_pos := m0Coll_pos h
  have hvp_pos : 0 < deriv (v_optColl p_star α) (z 1) := lt_of_lt_of_le hm_0_pos hm_le
  have hKM_ge1 : 1 ≤ max 1 (M0Coll p_star α h) := le_max_left _ _
  have hKM_rpow_ge1 : 1 ≤ (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
    Real.one_le_rpow hKM_ge1 (one_div_nonneg.mpr h.hp_pos.le)
  obtain ⟨_, hη1, _, _, _, _, _, _, _, _, _, _, _⟩ := collidingVacuumExpData4_partials h hz
  have hη1_eq : pderiv4 1 (collidingVacuumExpData4 p_star α h).η4 z =
      deriv (etaEpd p_star α (z 0)) (z 1) :=
    hη1.trans (hasDerivAt_etaEpd_v h hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩).deriv.symm
  rw [deriv2_v_optColl h hv, hη1_eq]
  have hsimp : |2 * deriv (etaEpd p_star α 0) (z 1) * deriv (v_optColl p_star α) (z 1) -
      2 * deriv (etaEpd p_star α (z 0)) (z 1) * deriv (v_optColl p_star α) (z 1)| /
      (deriv (v_optColl p_star α) (z 1)) ^ 2 =
      2 * |deriv (etaEpd p_star α (z 0)) (z 1) - deriv (etaEpd p_star α 0) (z 1)| /
        deriv (v_optColl p_star α) (z 1) := by
    have hfac : 2 * deriv (etaEpd p_star α 0) (z 1) * deriv (v_optColl p_star α) (z 1) -
        2 * deriv (etaEpd p_star α (z 0)) (z 1) * deriv (v_optColl p_star α) (z 1) =
        -(2 * (deriv (etaEpd p_star α (z 0)) (z 1) - deriv (etaEpd p_star α 0) (z 1)) *
          deriv (v_optColl p_star α) (z 1)) := by ring
    rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hvp_pos, sq]
    field_simp [hvp_pos.ne']
  rw [hsimp]
  have hdiff_le := abs_deriv_etaEpd_v_sub_zero_le h hz.1 hv
  have hE_cmp := epdEnv_le_of_neg_le_mul h hv hV_mem hhigh
  calc 2 * |deriv (etaEpd p_star α (z 0)) (z 1) - deriv (etaEpd p_star α 0) (z 1)| /
        deriv (v_optColl p_star α) (z 1)
      ≤ 2 * (1 + (1 + 2 * p_star) * epdEnv p_star α (-z 1)) / m0Coll p_star α h :=
        div_le_div₀ (by positivity [h.hp_pos, epdEnv_nonneg p_star α (-z 1)])
          (by linarith only [hdiff_le]) hm_0_pos hm_le
    _ ≤ CHColl p_star α h * envVColl p_star α (v_optColl p_star α (z 1)) := by
        unfold CHColl envVColl
        rw [div_le_iff₀ hm_0_pos]
        have hrhs : (4 + 4 * (1 + 2 * p_star)) / m0Coll p_star α h *
            (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
            (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) * m0Coll p_star α h =
            (4 + 4 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
              (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := by
          field_simp [hm_0_pos.ne']
        rw [hrhs]
        have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
        have hE_nn : 0 ≤ epdEnv p_star α (-v_optColl p_star α (z 1)) := epdEnv_nonneg _ _ _
        have hstep := linear_env_step_bound (c1 := 2) (c2 := 4)
          (by norm_num) (by norm_num) hp_nn hKM_rpow_ge1 hE_nn hE_cmp
        have hle2 : 2 * (1 + (1 + 2 * p_star) * epdEnv p_star α (-z 1)) ≤
            2 + 4 * (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by
          have : 0 ≤ (1 + 2 * p_star) * epdEnv p_star α (-z 1) :=
            mul_nonneg hp_nn (epdEnv_nonneg _ _ _)
          linarith only [this]
        calc 2 * (1 + (1 + 2 * p_star) * epdEnv p_star α (-z 1))
            ≤ 2 + 4 * (1 + 2 * p_star) * epdEnv p_star α (-z 1) := hle2
          _ ≤ 4 * (1 + (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
                (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := hstep
          _ = (4 + 4 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
                (1 + epdEnv p_star α (-v_optColl p_star α (z 1))) := by ring

lemma colliding_inv_exp_eta_le {p_star α U₂ : ℝ} (h : ValidEpdParams p_star α)
    {m_raw : ℝ} (hm_raw_pos : 0 < m_raw)
    (hg0_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 0, m_raw ≤ g0Coll p_star α s)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4))
    (hu_le : 2 + z 0 ≤ U₂ ^ 2) :
    1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≤
      Real.exp (2 * (1 + U₂ ^ 2)) / m_raw := by
  have hexp_eq : 1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) =
      Real.exp (2 * (etaEpd p_star α 0 (z 1) - etaEpd p_star α (z 0) (z 1))) /
        g0Coll p_star α (z 1) := by
    unfold g0Coll
    change 1 / Real.exp (2 * etaEpd p_star α (z 0) (z 1)) = _
    rw [div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne', one_mul, ← Real.exp_add]
    congr 1; ring
  rw [hexp_eq]
  have hη_rev := etaEpd_zero_sub_le h hz.1 ⟨hz.2.1.le, hz.2.2.le⟩
  have hexp_le : Real.exp (2 * (etaEpd p_star α 0 (z 1) - etaEpd p_star α (z 0) (z 1))) ≤
      Real.exp (2 * (1 + U₂ ^ 2)) := Real.exp_le_exp.mpr (by linarith only [hη_rev, hu_le])
  exact div_le_div₀ (Real.exp_pos _).le hexp_le hm_raw_pos
    (hg0_bd (z 1) ⟨hz.2.1.le, hz.2.2.le⟩)

/-- Complete `TidalGaugeSpec4` for `collidingVacuumExpData4 p_star α h` across all
`ValidEpdParams p_star α`. -/
def collidingTidalGaugeSpec4 (p_star α q_conn : ℝ) (h : ValidEpdParams p_star α)
    (hq2 : q_conn ≤ 2) :
    ExpDiagDoubleNullData4.TidalGaugeSpec4 (collidingVacuumExpData4 p_star α h) q_conn where
  V_max := 1
  hV_max_pos := zero_lt_one
  v_opt := v_optColl p_star α
  u_aff := u_affColl
  hv_opt_smooth := contDiffOn_v_optColl h
  hu_aff_smooth := contDiffOn_u_affColl
  hv_opt_range v hv := (v_optColl_bounds_spec h hv).1
  hv_opt_deriv_pos v hv := lt_of_lt_of_le (m0Coll_pos h) (v_optColl_bounds_spec h hv).2.1
  hv_opt_tendsto_zero := by
    have hc := (continuousOn_v_optColl h).continuousWithinAt
      (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0)
    have hmem : Set.Icc (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (-1), isOpen_Ioi, (by norm_num : (-1 : ℝ) < 0),
        fun _v hv => ⟨hv.1.le, le_of_lt hv.2⟩⟩
    have ht : Filter.Tendsto (v_optColl p_star α) (𝓝[<] (0 : ℝ))
        (𝓝 (v_optColl p_star α 0)) := hc.mono_of_mem_nhdsWithin hmem
    rwa [v_optColl_top] at ht
  hu_aff_pos u hu := Real.sqrt_pos.mpr (by linarith)
  hu_aff_deriv_pos u hu := by
    rw [(hasDerivAt_u_affColl hu).deriv]
    have : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr (by linarith)
    positivity
  hu_aff_tendsto_top := by
    unfold u_affColl
    exact Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_left _ 2 Filter.tendsto_id)
  Φ_lapse U := 4 * V_rawColl p_star α * Real.exp 4 * U
  hΦ_cont := continuous_const.mul continuous_id
  hlam_le z hz := by
    have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
    have hV_pos := V_rawColl_pos h
    have hs_pos : 0 < Real.sqrt (2 + z 0) := Real.sqrt_pos.mpr (by linarith [hz.1])
    rw [(hasDerivAt_v_optColl h hv).deriv, (hasDerivAt_u_affColl hz.1).deriv]
    unfold g0Coll u_affColl
    have hη_le := etaEpd_sub_zero_le_two h hz.1 ⟨hz.2.1.le, hz.2.2.le⟩
    have hexp_eq : Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) =
        Real.exp (2 * etaEpd p_star α 0 (z 1)) *
          Real.exp (2 * (etaEpd p_star α (z 0) (z 1) - etaEpd p_star α 0 (z 1))) := by
      change Real.exp (2 * etaEpd p_star α (z 0) (z 1)) = _
      rw [← Real.exp_add]; congr 1; ring
    have hexp0_ne : Real.exp (2 * etaEpd p_star α 0 (z 1)) ≠ 0 := (Real.exp_pos _).ne'
    rw [hexp_eq]
    have halg : 2 * (Real.exp (2 * etaEpd p_star α 0 (z 1)) *
        Real.exp (2 * (etaEpd p_star α (z 0) (z 1) - etaEpd p_star α 0 (z 1)))) /
        (Real.exp (2 * etaEpd p_star α 0 (z 1)) / V_rawColl p_star α *
          (1 / (2 * Real.sqrt (2 + z 0)))) =
        4 * V_rawColl p_star α *
          Real.exp (2 * (etaEpd p_star α (z 0) (z 1) - etaEpd p_star α 0 (z 1))) *
          Real.sqrt (2 + z 0) := by
      field_simp [hexp0_ne, hV_pos.ne', hs_pos.ne']; ring
    rw [halg]
    have hexp_le : Real.exp (2 * (etaEpd p_star α (z 0) (z 1) - etaEpd p_star α 0 (z 1))) ≤
        Real.exp 4 := Real.exp_le_exp.mpr (by linarith only [hη_le])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hs_pos.le
  H_opt V := CHColl p_star α h * envVColl p_star α V
  C_opt := 12
  hH_opt_meas := measurable_const.mul (measurable_envVColl p_star α)
  hH_opt_nn V := mul_nonneg (CHColl_pos h).le (envVColl_nonneg p_star α V)
  hH_opt_int := (integrable_envVColl h).const_mul (CHColl p_star α h)
  hC_opt_nn := by norm_num
  hray_U_v _ hz := colliding_ray_Uv_le h hz
  hray_U_u z hz := (colliding_ray_Uu_le h hz).trans
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  hray_V_v _ hz := colliding_ray_Vv_le h hz
  hray_V_u _ hz := colliding_ray_Vu_le h hz
  H_conn := envVColl p_star α
  hH_conn_meas := measurable_envVColl p_star α
  hH_conn_nn := envVColl_nonneg p_star α
  hH_conn_lq := by
    let : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 0)) := ⟨by simp⟩
    exact (memLp_envVColl_two h).mono_exponent (ENNReal.ofReal_le_ofReal hq2)
  hconn_band_scalar U₁ U₂ _hU₁ _hU₁₂ := by
    obtain ⟨m_raw, _, hm_raw_pos, _, hg0_bd⟩ := exists_g0Coll_bounds h
    have hKM_rpow_pos : 0 < (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have hKM_rpow_ge1 : 1 ≤ (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
      Real.one_le_rpow (le_max_left _ _) (one_div_nonneg.mpr h.hp_pos.le)
    have hCH := CHColl_pos h
    have hM0 := M0Coll_pos h
    let inv_exp_max : ℝ := Real.exp (2 * (1 + U₂ ^ 2)) / m_raw
    have hinv_max_pos : 0 < inv_exp_max := div_pos (Real.exp_pos _) hm_raw_pos
    refine ⟨CHColl p_star α h + (3 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max + 9 +
      (1 / 2 : ℝ) * inv_exp_max * (1 + 2 * (1 + 2 * p_star)) *
        (max 1 (M0Coll p_star α h)) ^ (1 / p_star) +
      6 + CHColl p_star α h, by positivity [h.hp_pos], fun z hz hU_mem => ?_⟩
    unfold ExpDiagDoubleNullData4.connCoeffSum
    have hu : -1 < z 0 := hz.1
    have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
    obtain ⟨hV_mem, hm_le, hM_ge, _, hhigh⟩ := v_optColl_bounds_spec h hv
    have hu_le : 2 + z 0 ≤ U₂ ^ 2 := by
      have h1 : Real.sqrt (2 + z 0) ≤ U₂ := hU_mem.2
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by linarith)] at h2
    have hinv_exp : 1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≤ inv_exp_max :=
      colliding_inv_exp_eta_le h hm_raw_pos (fun s hs => (hg0_bd s hs).1) hz hu_le
    have henv_nn : 0 ≤ envVColl p_star α (v_optColl p_star α (z 1)) :=
      envVColl_nonneg _ _ _
    have henv_le_one_add : envVColl p_star α (v_optColl p_star α (z 1)) ≤
        1 + envVColl p_star α (v_optColl p_star α (z 1)) := by linarith only [henv_nn]
    have hone_le_one_add : 1 ≤ 1 + envVColl p_star α (v_optColl p_star α (z 1)) := by
      linarith only [henv_nn]
    have ht1 := (colliding_ray_Vv_le h hz).trans
      (mul_le_mul_of_nonneg_left henv_le_one_add hCH.le)
    have hf_u3 : |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z| ≤ 3 := by
      have hf := colliding_f_u_sum_le h hz
      have hU1 : 1 ≤ 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
      have h1 : 1 / (3 + z 0 + z 1) ≤ 1 := div_le_one_of_le₀ hU1 (by linarith)
      have h2 : (2 + z 0) ^ (-3 / 2 : ℝ) ≤ 1 := by
        simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0) (by norm_num)
      have ha1 : aEpd p_star ≤ 1 := (aEpd_le_thousandth p_star).trans (by norm_num)
      have h2a : 2 * aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ) ≤ 2 := by
        calc 2 * aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ)
            ≤ 2 * 1 * 1 := mul_le_mul (by linarith only [ha1]) h2
              (Real.rpow_nonneg (by linarith) _) (by norm_num)
          _ = 2 := by norm_num
      linarith only [hf, h1, h2a]
    have ht2 : ((1 / 2 : ℝ) * deriv (v_optColl p_star α) (z 1) /
        Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) *
        (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) ≤
        ((3 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max) *
          (1 + envVColl p_star α (v_optColl p_star α (z 1))) := by
      have hvp_nn : 0 ≤ deriv (v_optColl p_star α) (z 1) :=
        (lt_of_lt_of_le (m0Coll_pos h) hm_le).le
      have h1 : (1 / 2 : ℝ) * deriv (v_optColl p_star α) (z 1) /
          Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≤
          (1 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM_ge (by norm_num)) hinv_exp
          (by positivity) (by positivity)
      have h2 : ((1 / 2 : ℝ) * deriv (v_optColl p_star α) (z 1) /
          Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) *
          (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
            |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) ≤
          (3 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max := by
        calc ((1 / 2 : ℝ) * deriv (v_optColl p_star α) (z 1) /
              Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) *
              (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
                |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|)
            ≤ ((1 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max) * 3 :=
              mul_le_mul h1 hf_u3 (by positivity) (by positivity)
          _ = (3 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max := by ring
      exact h2.trans (le_mul_of_one_le_right (by positivity) hone_le_one_add)
    have ht3 : |deriv (deriv u_affColl) (z 0) -
        2 * pderiv4 0 (collidingVacuumExpData4 p_star α h).η4 z * deriv u_affColl (z 0)| /
        (deriv u_affColl (z 0)) ^ 2 ≤
        9 * (1 + envVColl p_star α (v_optColl p_star α (z 1))) := by
      have hu_sq : 1 ≤ (u_affColl (z 0)) ^ 2 := by
        unfold u_affColl; rw [Real.sq_sqrt (by linarith)]; linarith
      exact ((colliding_ray_Uu_le h hz).trans (div_le_self (by norm_num) hu_sq)).trans
        (le_mul_of_one_le_right (by norm_num) hone_le_one_add)
    have ht4 : ((1 / 2 : ℝ) * deriv u_affColl (z 0) /
        Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) *
        (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) ≤
        ((1 / 2 : ℝ) * inv_exp_max * (1 + 2 * (1 + 2 * p_star)) *
          (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
          (1 + envVColl p_star α (v_optColl p_star α (z 1))) := by
      have hs_ge1 : 1 ≤ Real.sqrt (2 + z 0) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hup_pos : 0 < deriv u_affColl (z 0) := by
        rw [(hasDerivAt_u_affColl hu).deriv]; positivity
      have hup_le1 : deriv u_affColl (z 0) ≤ 1 := by
        rw [(hasDerivAt_u_affColl hu).deriv]
        exact div_le_one_of_le₀ (by linarith only [hs_ge1]) (by positivity)
      have h1 : (1 / 2 : ℝ) * deriv u_affColl (z 0) /
          Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≤
          (1 / 2 : ℝ) * inv_exp_max := by
        rw [div_eq_mul_one_div]
        calc (1 / 2 : ℝ) * deriv u_affColl (z 0) *
              (1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z))
            ≤ (1 / 2 : ℝ) * 1 * inv_exp_max :=
              mul_le_mul (by linarith only [hup_le1]) hinv_exp (by positivity) (by norm_num)
          _ = (1 / 2 : ℝ) * inv_exp_max := by ring
      have hf_v := colliding_f_v_sum_le h hz
      have hE_cmp := epdEnv_le_of_neg_le_mul h hv hV_mem hhigh
      have hf_v2 : |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z| ≤
          (1 + 2 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
            envVColl p_star α (v_optColl p_star α (z 1)) := by
        unfold envVColl
        have hp_nn : 0 ≤ 2 * (1 + 2 * p_star) := by positivity [h.hp_pos]
        have hE_nn : 0 ≤ epdEnv p_star α (-v_optColl p_star α (z 1)) := epdEnv_nonneg _ _ _
        have hstep := linear_env_step_bound (c1 := 1) (c2 := 1) (P := 2 * (1 + 2 * p_star))
          zero_le_one le_rfl hp_nn hKM_rpow_ge1 hE_nn hE_cmp
        exact hf_v.trans (by simpa only [one_mul] using hstep)
      calc ((1 / 2 : ℝ) * deriv u_affColl (z 0) /
            Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) *
            (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
              |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|)
          ≤ ((1 / 2 : ℝ) * inv_exp_max) *
              ((1 + 2 * (1 + 2 * p_star)) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star) *
                envVColl p_star α (v_optColl p_star α (z 1))) :=
            mul_le_mul h1 hf_v2 (by positivity) (by positivity)
        _ = ((1 / 2 : ℝ) * inv_exp_max * (1 + 2 * (1 + 2 * p_star)) *
              (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
              envVColl p_star α (v_optColl p_star α (z 1)) := by ring
        _ ≤ ((1 / 2 : ℝ) * inv_exp_max * (1 + 2 * (1 + 2 * p_star)) *
              (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
              (1 + envVColl p_star α (v_optColl p_star α (z 1))) :=
            mul_le_mul_of_nonneg_left henv_le_one_add (by positivity [h.hp_pos])
    have ht5 : (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
        deriv u_affColl (z 0) ≤
        6 * (1 + envVColl p_star α (v_optColl p_star α (z 1))) := by
      have h1 := colliding_ray_Vu_le h hz
      rw [mul_div_assoc] at h1
      have h2 : (|pderiv4 0 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 0 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
          deriv u_affColl (z 0) ≤ 6 := by linarith only [h1]
      exact h2.trans (le_mul_of_one_le_right (by norm_num) hone_le_one_add)
    have ht6 : (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
        |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
        deriv (v_optColl p_star α) (z 1) ≤
        CHColl p_star α h * (1 + envVColl p_star α (v_optColl p_star α (z 1))) := by
      have h1 := colliding_ray_Uv_le h hz
      rw [mul_div_assoc] at h1
      have hnn : 0 ≤ (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
          deriv (v_optColl p_star α) (z 1) :=
        div_nonneg (by positivity) (lt_of_lt_of_le (m0Coll_pos h) hm_le).le
      have h2 : (|pderiv4 1 (collidingVacuumExpData4 p_star α h).f₁4 z| +
          |pderiv4 1 (collidingVacuumExpData4 p_star α h).f₂4 z|) /
          deriv (v_optColl p_star α) (z 1) ≤
          CHColl p_star α h * envVColl p_star α (v_optColl p_star α (z 1)) := by
        linarith only [h1, hnn]
      exact h2.trans (mul_le_mul_of_nonneg_left henv_le_one_add hCH.le)
    calc _ ≤ CHColl p_star α h * (1 + envVColl p_star α (v_optColl p_star α (z 1))) +
          ((3 / 2 : ℝ) * M0Coll p_star α h * inv_exp_max) *
            (1 + envVColl p_star α (v_optColl p_star α (z 1))) +
          9 * (1 + envVColl p_star α (v_optColl p_star α (z 1))) +
          ((1 / 2 : ℝ) * inv_exp_max * (1 + 2 * (1 + 2 * p_star)) *
            (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
            (1 + envVColl p_star α (v_optColl p_star α (z 1))) +
          6 * (1 + envVColl p_star α (v_optColl p_star α (z 1))) +
          CHColl p_star α h * (1 + envVColl p_star α (v_optColl p_star α (z 1))) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5) ht6
      _ = _ := by ring
  hricci11 z hz := by
    have hvac := (ExpDiagDoubleNullData4.isVacuum_iff_ricciVal_zero
      (collidingVacuumExpData4 p_star α h)).mp (collidingVacuumMetric4_isVacuum p_star α h) z hz
    exact hvac.2.2.1
  R_low := epdRlowClamped p_star α 1
  hR_low_cont := continuousOn_epdRlowClamped p_star α zero_lt_one
  hR_low_nn := epdRlowClamped_nonneg p_star α zero_lt_one
  H_rem := envVColl p_star α
  hH_rem_meas := measurable_envVColl p_star α
  hH_rem_nn := envVColl_nonneg p_star α
  hH_rem_int := integrable_envVColl h
  hR_band_scalar U₁ U₂ _hU₁ _hU₁₂ := by
    obtain ⟨m_raw, _, hm_raw_pos, _, hg0_bd⟩ := exists_g0Coll_bounds h
    have hm_0_pos := m0Coll_pos h
    have hM_0_pos := M0Coll_pos h
    have hKM_rpow_pos : 0 < (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have hKM_rpow_ge1 : 1 ≤ (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
      Real.one_le_rpow (le_max_left _ _) (one_div_nonneg.mpr h.hp_pos.le)
    let inv_exp_max : ℝ := Real.exp (2 * (1 + U₂ ^ 2)) / m_raw
    have hinv_max_pos : 0 < inv_exp_max := div_pos (Real.exp_pos _) hm_raw_pos
    have hK₀_pos : 0 < 1 + Real.log (max 1 (M0Coll p_star α h / (1 + 1))) / 4 := by
      have : 0 ≤ Real.log (max 1 (M0Coll p_star α h / (1 + 1))) :=
        Real.log_nonneg (le_max_left _ _)
      linarith
    let c_cl : ℝ := (m0Coll p_star α h) ^ (1 + 1 / p_star) *
      (1 + Real.log (max 1 (M0Coll p_star α h / (1 + 1))) / 4) ^ (-α)
    have hc_cl_pos : 0 < c_cl :=
      mul_pos (Real.rpow_pos_of_pos hm_0_pos _) (Real.rpow_pos_of_pos hK₀_pos _)
    let c_low_band : ℝ :=
      ((aEpd p_star * Real.sqrt 3 / 256) * (1 + U₂ ^ 2) ^ (-1 / 2 : ℝ) /
        (M0Coll p_star α h) ^ 2) * c_cl
    have hc_low_pos : 0 < c_low_band := by
      have ha_pos := aEpd_pos h
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hU2_rpow : 0 < (1 + U₂ ^ 2) ^ (-1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      dsimp [c_low_band]; positivity
    let C_rem_band : ℝ :=
      3 * inv_exp_max * (1 + (1 + 2 * p_star) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) +
        ((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 2) * (5 + 4 * (1 + U₂ ^ 2))
    refine ⟨c_low_band, C_rem_band, hc_low_pos, by dsimp [C_rem_band]; positivity [h.hp_pos],
      fun z hz hU_mem => ?_⟩
    intro vp
    have hu : -1 < z 0 := hz.1
    have hv : z 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hz.2.1, hz.2.2⟩
    obtain ⟨hV_mem, hm_le, hM_ge, hlow, hhigh⟩ := v_optColl_bounds_spec h hv
    have hvp_pos : 0 < vp := lt_of_lt_of_le hm_0_pos hm_le
    obtain ⟨h0101, h2323, h0212, h0313, h0303, h0202, h1313, _⟩ :=
      collidingVacuum_orthRiemann_identities h hz vp hvp_pos.ne'
    have hu_le : 2 + z 0 ≤ U₂ ^ 2 := by
      have h1 : Real.sqrt (2 + z 0) ≤ U₂ := hU_mem.2
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by linarith)] at h2
    have hU_le : 3 + z 0 + z 1 ≤ 1 + U₂ ^ 2 := by linarith only [hu_le, hz.2.2]
    have hU_gt1 : 1 < 3 + z 0 + z 1 := by linarith [hz.1, hz.2.1]
    refine ⟨?_, ?_⟩
    · rw [h1313]
      have hcub := psiEpd_cubic_le_half_d2v h hu hv
      have hdv_pos := dpsiEpd_v_pos h hu ⟨by linarith [hv.1], hv.2⟩
      have hmid_pos : 0 < (3 / (2 * (3 + z 0 + z 1))) * dpsiEpd_v p_star α (z 0) (z 1) :=
        mul_pos (by positivity) hdv_pos
      have hd2_ge := d2psiEpd_vv_ge h hu hv
      have hnum_ge : (1 / 2 : ℝ) * d2psiEpd_vv p_star α (z 0) (z 1) ≤
          d2psiEpd_vv p_star α (z 0) (z 1) +
            (3 / (2 * (3 + z 0 + z 1))) * dpsiEpd_v p_star α (z 0) (z 1) -
            2 * (3 + z 0 + z 1) * (dpsiEpd_v p_star α (z 0) (z 1)) ^ 3 := by
        linarith only [hcub, hmid_pos]
      have hU_rpow : (1 + U₂ ^ 2) ^ (-1 / 2 : ℝ) ≤ (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) :=
        rpow_anti_of_nonpos (by linarith only [hU_gt1]) hU_le (by norm_num)
      have hcl_cmp : c_cl * epdRlowClamped p_star α 1 (v_optColl p_star α (z 1)) ≤
          (-z 1)⁻¹ * epdEnv p_star α (-z 1) :=
        epdRlowClamped_le_inv_mul_epdEnv h zero_lt_one hm_0_pos hM_0_pos hv hV_mem hlow hhigh
      have hvp_sq : vp ^ 2 ≤ (M0Coll p_star α h) ^ 2 := pow_le_pow_left₀ hvp_pos.le hM_ge 2
      calc c_low_band * epdRlowClamped p_star α 1 (v_optColl p_star α (z 1))
          = ((aEpd p_star * Real.sqrt 3 / 256) * (1 + U₂ ^ 2) ^ (-1 / 2 : ℝ) *
              (c_cl * epdRlowClamped p_star α 1 (v_optColl p_star α (z 1)))) /
              (M0Coll p_star α h) ^ 2 := by
            dsimp [c_low_band]; ring
        _ ≤ ((aEpd p_star * Real.sqrt 3 / 256) * (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) *
              ((-z 1)⁻¹ * epdEnv p_star α (-z 1))) / vp ^ 2 := by
            refine div_le_div₀ ?_ ?_ (pow_pos hvp_pos 2) hvp_sq
            · exact mul_nonneg (mul_nonneg (by positivity [aEpd_pos h])
                (Real.rpow_nonneg (by linarith only [hU_gt1]) _))
                (mul_nonneg (inv_nonneg.mpr (by linarith [hv.2])) (epdEnv_nonneg _ _ _))
            · exact mul_le_mul
                (mul_le_mul_of_nonneg_left hU_rpow (by positivity [aEpd_pos h]))
                hcl_cmp
                (mul_nonneg hc_cl_pos.le (epdRlowClamped_nonneg p_star α zero_lt_one _))
                (mul_nonneg (by positivity [aEpd_pos h])
                  (Real.rpow_nonneg (by linarith only [hU_gt1]) _))
        _ ≤ ((1 / 2 : ℝ) * d2psiEpd_vv p_star α (z 0) (z 1)) / vp ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg vp)
            have hhalf_d2 : (aEpd p_star * Real.sqrt 3 / 256) * (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) *
                ((-z 1)⁻¹ * epdEnv p_star α (-z 1)) =
                (1 / 2 : ℝ) * ((aEpd p_star * Real.sqrt 3 / 128) *
                  (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) * ((-z 1)⁻¹ * epdEnv p_star α (-z 1))) := by
              ring
            rw [hhalf_d2]
            exact mul_le_mul_of_nonneg_left hd2_ge (by norm_num)
        _ ≤ (d2psiEpd_vv p_star α (z 0) (z 1) +
              (3 / (2 * (3 + z 0 + z 1))) * dpsiEpd_v p_star α (z 0) (z 1) -
              2 * (3 + z 0 + z 1) * (dpsiEpd_v p_star α (z 0) (z 1)) ^ 3) / vp ^ 2 :=
            div_le_div_of_nonneg_right hnum_ge (sq_nonneg vp)
    · have hinv_exp : 1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z) ≤ inv_exp_max :=
        colliding_inv_exp_eta_le h hm_raw_pos (fun s hs => (hg0_bd s hs).1) hz hu_le
      let K_cr := 1 / (4 * (3 + z 0 + z 1) ^ 2) -
        dpsiEpd_u p_star α (z 0) (z 1) * dpsiEpd_v p_star α (z 0) (z 1)
      have h4K : |(collidingVacuumExpData4 p_star α h).orthRiemann0101 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann2323 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann0212 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann0313 z| =
          3 * |K_cr| * (1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) := by
        have hK_def : 1 / (4 * (3 + z 0 + z 1) ^ 2) -
            dpsiEpd_u p_star α (z 0) (z 1) * dpsiEpd_v p_star α (z 0) (z 1) = K_cr := rfl
        rw [h0101, h2323, h0212, h0313, hK_def]
        generalize K_cr = Kv
        simp only [abs_div, abs_neg, abs_mul,
          abs_of_pos (Real.exp_pos (2 * (collidingVacuumExpData4 p_star α h).η4 z)),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        field_simp [(Real.exp_pos (2 * (collidingVacuumExpData4 p_star α h).η4 z)).ne']; ring
      have hdu : |dpsiEpd_u p_star α (z 0) (z 1)| ≤ 1 := by
        have hd := dpsiEpd_u_abs_le h hu ⟨hz.2.1.le, hz.2.2.le⟩
        have hrp : (2 + z 0) ^ (-3 / 2 : ℝ) ≤ 1 := by
          simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0) (by norm_num)
        have ha1 := (aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)
        calc |dpsiEpd_u p_star α (z 0) (z 1)|
            ≤ aEpd p_star * (2 + z 0) ^ (-3 / 2 : ℝ) := hd
          _ ≤ 1 * 1 := mul_le_mul ha1 hrp (Real.rpow_nonneg (by linarith) _) zero_le_one
          _ = 1 := one_mul 1
      have hK_le : |K_cr| ≤
          (1 + (1 + 2 * p_star) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
            envVColl p_star α (v_optColl p_star α (z 1)) := by
        have htri : |K_cr| ≤ 1 / (4 * (3 + z 0 + z 1) ^ 2) +
            |dpsiEpd_u p_star α (z 0) (z 1)| * |dpsiEpd_v p_star α (z 0) (z 1)| := by
          dsimp [K_cr]
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans
            (by rw [abs_neg, abs_mul, abs_of_pos (by positivity)])
        have h1 : 1 / (4 * (3 + z 0 + z 1) ^ 2) ≤ 1 :=
          div_le_one_of_le₀ (by nlinarith only [hU_gt1]) (by positivity)
        have hdv_pos := (dpsiEpd_v_pos h hu ⟨by linarith [hv.1], hv.2⟩).le
        have hdv := dpsiEpd_v_le h hu hv
        have hU_rpow : (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) ≤ 1 := by
          simpa using rpow_anti_of_nonpos zero_lt_one hU_gt1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        have ha_half : aEpd p_star / 2 ≤ 1 := by linarith [aEpd_le_thousandth p_star]
        have hdv_le1 : |dpsiEpd_v p_star α (z 0) (z 1)| ≤
            (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by
          rw [abs_of_nonneg hdv_pos]
          calc dpsiEpd_v p_star α (z 0) (z 1)
              ≤ (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + z 0 + z 1) ^ (-1 / 2 : ℝ) *
                  epdEnv p_star α (-z 1) := hdv
            _ ≤ 1 * (1 + 2 * p_star) * 1 * epdEnv p_star α (-z 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (epdEnv_nonneg _ _ _)
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_right ha_half (by positivity [h.hp_pos]))
                  hU_rpow (Real.rpow_nonneg (by linarith only [hU_gt1]) _)
                  (by positivity [h.hp_pos])
            _ = (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by ring
        have hE_cmp := epdEnv_le_of_neg_le_mul h hv hV_mem hhigh
        have hprod_le : |dpsiEpd_u p_star α (z 0) (z 1)| * |dpsiEpd_v p_star α (z 0) (z 1)| ≤
            (1 + 2 * p_star) * epdEnv p_star α (-z 1) := by
          simpa using mul_le_mul hdu hdv_le1 (abs_nonneg _) zero_le_one
        unfold envVColl
        have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
        have hE_nn : 0 ≤ epdEnv p_star α (-v_optColl p_star α (z 1)) := epdEnv_nonneg _ _ _
        have hstep := linear_env_step_bound_one hp_nn hKM_rpow_pos.le hE_nn hE_cmp
        exact (htri.trans (add_le_add h1 hprod_le)).trans hstep
      have h4K_le : |(collidingVacuumExpData4 p_star α h).orthRiemann0101 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann2323 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann0212 z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann0313 z| ≤
          (3 * inv_exp_max *
            (1 + (1 + 2 * p_star) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star))) *
            envVColl p_star α (v_optColl p_star α (z 1)) := by
        rw [h4K]
        calc 3 * |K_cr| * (1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z))
            ≤ 3 * ((1 + (1 + 2 * p_star) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star)) *
                envVColl p_star α (v_optColl p_star α (z 1))) * inv_exp_max :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hinv_exp
                (by positivity) (by positivity [h.hp_pos, envVColl_nonneg p_star α (v_optColl p_star α (z 1))])
          _ = (3 * inv_exp_max *
                (1 + (1 + 2 * p_star) * (max 1 (M0Coll p_star α h)) ^ (1 / p_star))) *
                envVColl p_star α (v_optColl p_star α (z 1)) := by ring
      have h2R03 : |(collidingVacuumExpData4 p_star α h).orthRiemann0202 vp z| +
          |(collidingVacuumExpData4 p_star α h).orthRiemann0303 vp z| ≤
          (((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 2) * (5 + 4 * (1 + U₂ ^ 2))) *
            envVColl p_star α (v_optColl p_star α (z 1)) := by
        rw [h0202, abs_neg, ← two_mul, h0303, abs_mul,
          abs_of_pos (div_pos (pow_pos hvp_pos 2) (by positivity))]
        have hfac_le : vp ^ 2 / (4 * (Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) ^ 2) ≤
            (M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 4 := by
          have h1 : vp ^ 2 ≤ (M0Coll p_star α h) ^ 2 := pow_le_pow_left₀ hvp_pos.le hM_ge 2
          have h2 : (1 / Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) ^ 2 ≤ inv_exp_max ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv_exp 2
          rw [one_div_pow] at h2
          calc vp ^ 2 / (4 * (Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) ^ 2)
              = (vp ^ 2 * (1 / (Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) ^ 2)) / 4 := by ring
            _ ≤ ((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2) / 4 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul h1 h2 (by positivity) (sq_nonneg _)) (by norm_num)
        have hd2u : |d2psiEpd_uu p_star α (z 0) (z 1)| ≤ 2 := by
          have hd := d2psiEpd_uu_abs_le h hu ⟨hz.2.1.le, hz.2.2.le⟩
          have hrp : (2 + z 0) ^ (-5 / 2 : ℝ) ≤ 1 := by
            simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + z 0) (by norm_num)
          have ha1 := (aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)
          calc |d2psiEpd_uu p_star α (z 0) (z 1)|
              ≤ (3 * aEpd p_star / 2) * (2 + z 0) ^ (-5 / 2 : ℝ) := hd
            _ ≤ 2 * 1 := mul_le_mul (by linarith only [ha1]) hrp
                (Real.rpow_nonneg (by linarith) _) (by norm_num)
            _ = 2 := mul_one 2
        have hSu_le : |d2psiEpd_uu p_star α (z 0) (z 1) +
            (3 / (2 * (3 + z 0 + z 1))) * dpsiEpd_u p_star α (z 0) (z 1) -
            2 * (3 + z 0 + z 1) * (dpsiEpd_u p_star α (z 0) (z 1)) ^ 3| ≤
            5 + 4 * (1 + U₂ ^ 2) := by
          have htri : ∀ x y w : ℝ, |x + y - w| ≤ |x| + |y| + |w| := fun x y w => by
            rw [sub_eq_add_neg]
            exact (abs_add_le _ _).trans
              (by rw [abs_neg]; exact add_le_add (abs_add_le _ _) (le_refl _))
          refine (htri _ _ _).trans ?_
          rw [abs_mul, abs_mul, abs_pow,
            abs_of_pos (show 0 < 3 / (2 * (3 + z 0 + z 1)) by positivity),
            abs_of_pos (show 0 < 2 * (3 + z 0 + z 1) by linarith only [hU_gt1])]
          have hm1 : (3 / (2 * (3 + z 0 + z 1))) * |dpsiEpd_u p_star α (z 0) (z 1)| ≤ 3 := by
            calc (3 / (2 * (3 + z 0 + z 1))) * |dpsiEpd_u p_star α (z 0) (z 1)|
                ≤ 3 * 1 := mul_le_mul (div_le_self (by norm_num) (by linarith only [hU_gt1]))
                  hdu (abs_nonneg _) (by norm_num)
              _ = 3 := mul_one 3
          have hcub1 : |dpsiEpd_u p_star α (z 0) (z 1)| ^ 3 ≤ 1 := by
            simpa using pow_le_pow_left₀ (abs_nonneg _) hdu 3
          have hm2 : 2 * (3 + z 0 + z 1) * |dpsiEpd_u p_star α (z 0) (z 1)| ^ 3 ≤
              2 * (1 + U₂ ^ 2) := by
            calc 2 * (3 + z 0 + z 1) * |dpsiEpd_u p_star α (z 0) (z 1)| ^ 3
                ≤ (2 * (1 + U₂ ^ 2)) * 1 :=
                  mul_le_mul (by linarith only [hU_le]) hcub1 (by positivity) (by positivity)
              _ = 2 * (1 + U₂ ^ 2) := mul_one _
          have hpos_U2 : 0 ≤ 1 + U₂ ^ 2 := by positivity
          linarith only [hd2u, hm1, hm2, hpos_U2]
        have henv_ge1 : 1 ≤ envVColl p_star α (v_optColl p_star α (z 1)) := by
          unfold envVColl; linarith [epdEnv_nonneg p_star α (-v_optColl p_star α (z 1))]
        calc 2 * ((vp ^ 2 / (4 * (Real.exp (2 * (collidingVacuumExpData4 p_star α h).η4 z)) ^ 2)) *
              |d2psiEpd_uu p_star α (z 0) (z 1) +
                (3 / (2 * (3 + z 0 + z 1))) * dpsiEpd_u p_star α (z 0) (z 1) -
                2 * (3 + z 0 + z 1) * (dpsiEpd_u p_star α (z 0) (z 1)) ^ 3|)
            ≤ 2 * (((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 4) * (5 + 4 * (1 + U₂ ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hfac_le hSu_le (abs_nonneg _) (by positivity)) (by norm_num)
          _ = (((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 2) * (5 + 4 * (1 + U₂ ^ 2))) * 1 := by
              ring
          _ ≤ (((M0Coll p_star α h) ^ 2 * inv_exp_max ^ 2 / 2) * (5 + 4 * (1 + U₂ ^ 2))) *
              envVColl p_star α (v_optColl p_star α (z 1)) :=
              mul_le_mul_of_nonneg_left henv_ge1 (by positivity)
      calc |(collidingVacuumExpData4 p_star α h).orthRiemann0101 z| +
            |(collidingVacuumExpData4 p_star α h).orthRiemann0202 vp z| +
            |(collidingVacuumExpData4 p_star α h).orthRiemann0303 vp z| +
            |(collidingVacuumExpData4 p_star α h).orthRiemann2323 z| +
            |(collidingVacuumExpData4 p_star α h).orthRiemann0212 z| +
            |(collidingVacuumExpData4 p_star α h).orthRiemann0313 z|
          = (|(collidingVacuumExpData4 p_star α h).orthRiemann0101 z| +
              |(collidingVacuumExpData4 p_star α h).orthRiemann2323 z| +
              |(collidingVacuumExpData4 p_star α h).orthRiemann0212 z| +
              |(collidingVacuumExpData4 p_star α h).orthRiemann0313 z|) +
            (|(collidingVacuumExpData4 p_star α h).orthRiemann0202 vp z| +
              |(collidingVacuumExpData4 p_star α h).orthRiemann0303 vp z|) := by ring
        _ ≤ _ := add_le_add h4K_le h2R03
        _ = C_rem_band * envVColl p_star α (v_optColl p_star α (z 1)) := by
            dsimp [C_rem_band]; ring

/-- Supercritical and critical future `C⁰ ∩ W^{1,p}_{loc}` inextendibility for the
colliding-plane-wave pure-vacuum family across all `2 < p` satisfying
`(α = 0 ∧ p_star ≤ p)` or `p_star < p`. -/
theorem not_isFutureC0W1pLocExtendible4_collidingVacuum
    {p_star α p : ℝ} (h : ValidEpdParams p_star α)
    (hp_cond : (α = 0 ∧ p_star ≤ p) ∨ p_star < p) :
    ¬ IsFutureC0W1pLocExtendible4
        (collidingVacuumMetric4 p_star α h) (collidingVacuumTimeOrient4 p_star α h) p := by
  have hp_gt2 : 2 < p := by
    rcases hp_cond with ⟨hα0, hle⟩ | hlt
    · rcases h with ⟨hp_gt, _⟩ | ⟨hp_ge, hα_eq⟩
      · exact lt_of_lt_of_le hp_gt hle
      · exfalso
        have : (0 : ℝ) < 2 / p_star := div_pos zero_lt_two (lt_of_lt_of_le zero_lt_two hp_ge)
        linarith
    · exact lt_of_le_of_lt h.hp_ge2 hlt
  have hq2 : p / (p - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine (collidingVacuumExpData4 p_star α h).not_isFutureC0W1pLocExtendible4_of_spec
    (collidingTidalGaugeSpec4 p_star α (p / (p - 1)) h hq2) hp_gt2 ?_
  intro δ hδ
  have hV_eq : (collidingTidalGaugeSpec4 p_star α (p / (p - 1)) h hq2).V_max = 1 := rfl
  have hR_eq : (collidingTidalGaugeSpec4 p_star α (p / (p - 1)) h hq2).R_low =
      epdRlowClamped p_star α 1 := rfl
  rw [hV_eq] at hδ
  rw [hR_eq]
  exact not_memLp_integral_epdRlowClamped h zero_lt_one hp_cond
    (by rwa [min_self])

/-! ## Section 4: Horizon Even-Reflection Extension and Main Theorem III -/

/-- Horizon coordinate change `W_{\text{emb}}(u, v) = v_{\text{opt}}(v)` (`V_{\max} = 1`,
independent of `u`) mapping `futureHorizonDomain4` onto the lower half
`(-1, +\infty)_u \times (-1, 0)_w \times \mathbb{R}^2` of `extHorizonDomain4 1`. -/
def collidingHorizonCoordChange4 (p_star α : ℝ) (h : ValidEpdParams p_star α) :
    HorizonCoordChange4 1 where
  hV_max := zero_lt_one
  W_emb _u v := v_optColl p_star α v
  hW_cont := (continuousOn_v_optColl h).comp (f := Prod.snd) continuousOn_snd (fun _q hq => hq.2)
  hW_smooth := (contDiffOn_v_optColl h).comp contDiffOn_snd (fun _q hq => hq.2)
  hW_bot _ _ := v_optColl_bot h
  hW_top _ _ := v_optColl_top p_star α
  hW_deriv_pos _ _ _v hv := lt_of_lt_of_le (m0Coll_pos h) (v_optColl_bounds_spec h hv).2.1

/-- One-dimensional inverse horizon coordinate `v_{\text{inv}}(w) \in [-1, 0]` solving
`v_{\text{opt}}(v_{\text{inv}}(w)) = w`. -/
def v_invColl (p_star α : ℝ) (h : ValidEpdParams p_star α) (w : ℝ) : ℝ :=
  (collidingHorizonCoordChange4 p_star α h).V_inv 0 w

lemma v_invColl_eq_V_inv {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u w : ℝ} (hu : -1 < u) (hw : w ∈ Set.Icc (-1 : ℝ) 0) :
    (collidingHorizonCoordChange4 p_star α h).V_inv u w = v_invColl p_star α h w := by
  let C := collidingHorizonCoordChange4 p_star α h
  have h1 := C.V_inv_mem_Icc hu hw
  have h2 := C.V_inv_mem_Icc (by norm_num : (-1 : ℝ) < 0) hw
  have heq1 : v_optColl p_star α (C.V_inv u w) = w := C.W_emb_V_inv hu hw
  have heq2 : v_optColl p_star α (C.V_inv 0 w) = w := C.W_emb_V_inv (by norm_num) hw
  exact (C.strictMonoOn_u hu).injOn h1 h2 (heq1.trans heq2.symm)

lemma v_invColl_mem_Icc {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 0) :
    v_invColl p_star α h w ∈ Set.Icc (-1 : ℝ) 0 :=
  (collidingHorizonCoordChange4 p_star α h).V_inv_mem_Icc (by norm_num) hw

lemma v_invColl_mem_Ioo {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    v_invColl p_star α h w ∈ Set.Ioo (-1 : ℝ) 0 :=
  (collidingHorizonCoordChange4 p_star α h).V_inv_mem_Ioo (by norm_num) hw

lemma v_optColl_v_invColl {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 0) :
    v_optColl p_star α (v_invColl p_star α h w) = w :=
  (collidingHorizonCoordChange4 p_star α h).W_emb_V_inv (by norm_num) hw

lemma v_invColl_v_optColl {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    v_invColl p_star α h (v_optColl p_star α v) = v :=
  (collidingHorizonCoordChange4 p_star α h).V_inv_W_emb (by norm_num) hv

lemma continuousOn_v_invColl {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (v_invColl p_star α h) (Set.Icc (-1) 0) :=
  (collidingHorizonCoordChange4 p_star α h).continuousOn_V_inv.comp
    (f := fun w : ℝ => ((0 : ℝ), w))
    (continuousOn_const.prodMk continuousOn_id)
    (fun _w hw => ⟨by norm_num, hw⟩)

lemma contDiffOn_v_invColl {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (v_invColl p_star α h) (Set.Ioo (-1) 0) :=
  (collidingHorizonCoordChange4 p_star α h).contDiffOn_V_inv.comp
    (contDiffOn_const.prodMk contDiffOn_id)
    (fun _w hw => ⟨by norm_num, hw⟩)

lemma deriv_v_invColl {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (v_invColl p_star α h) w =
      1 / deriv (v_optColl p_star α) (v_invColl p_star α h w) :=
  (collidingHorizonCoordChange4 p_star α h).deriv_V_inv_w (by norm_num) hw

lemma abs_deriv_v_invColl_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    |deriv (v_invColl p_star α h) w| ≤ 1 / m0Coll p_star α h := by
  have hv : v_invColl p_star α h w ∈ Set.Ioo (-1 : ℝ) 0 := v_invColl_mem_Ioo h hw
  have hm_le := (v_optColl_bounds_spec h hv).2.1
  have hm_pos := m0Coll_pos h
  rw [deriv_v_invColl h hw, abs_of_pos (one_div_pos.mpr (lt_of_lt_of_le hm_pos hm_le))]
  exact one_div_le_one_div_of_le hm_pos hm_le

lemma epdEnv_v_invColl_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    epdEnv p_star α (-v_invColl p_star α h w) ≤
      (max 1 (M0Coll p_star α h)) ^ (1 / p_star) * epdEnv p_star α (-w) := by
  have hv : v_invColl p_star α h w ∈ Set.Ioo (-1 : ℝ) 0 := v_invColl_mem_Ioo h hw
  have hhigh := (v_optColl_bounds_spec h hv).2.2.2.2
  rw [v_optColl_v_invColl h ⟨hw.1.le, hw.2.le⟩] at hhigh
  exact epdEnv_le_of_neg_le_mul h hv hw hhigh

/-- Unified `ReflectedHalfCoeffSpec4 1 (epdEnv p_star α)` builder for any positive exponential
composite `(u, w) ↦ c₀ * exp(2 * Φ(u, v_invColl w))`. -/
lemma reflectedHalfCoeffSpec4_exp_v_invColl
    {p_star α : ℝ} (h : ValidEpdParams p_star α)
    (c₀ : ℝ) {Φ : ℝ → ℝ → ℝ}
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0))
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0))
    (hΦ_bd : ∀ u₁ u₂ : ℝ, -1 < u₁ → u₁ ≤ u₂ →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
          |deriv (fun t => Φ t v) u| ≤ C₁ * (1 + epdEnv p_star α (-v)) ∧
          |deriv (Φ u) v| ≤ C₁ * (1 + epdEnv p_star α (-v))) :
    ReflectedHalfCoeffSpec4 1 (epdEnv p_star α)
      (fun u w => c₀ * Real.exp (2 * Φ u (v_invColl p_star α h w))) := by
  let H : ℝ → ℝ → ℝ := fun u w => c₀ * Real.exp (2 * Φ u (v_invColl p_star α h w))
  have hmap_cc : ContinuousOn (fun q : ℝ × ℝ => (q.1, v_invColl p_star α h q.2))
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_fst.prodMk
      ((continuousOn_v_invColl h).comp (f := Prod.snd) continuousOn_snd (fun _q hq => hq.2))
  have hH_cont_cc : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul
          (hΦ_cont.comp (f := fun q : ℝ × ℝ => (q.1, v_invColl p_star α h q.2)) hmap_cc
            (fun _q hq => ⟨hq.1, v_invColl_mem_Icc h hq.2⟩))))
  have hmap_oo : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.1, v_invColl p_star α h q.2))
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    contDiffOn_fst.prodMk
      ((contDiffOn_v_invColl h).comp contDiffOn_snd (fun _q hq => hq.2))
  have hH_sm_oo : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => H q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    contDiffOn_const.mul
      ((contDiffOn_const.mul
        (hΦ_sm.comp hmap_oo (fun _q hq => ⟨hq.1, v_invColl_mem_Ioo h hq.2⟩))).exp)
  refine
    { h_cont := hH_cont_cc.mono (Set.prod_mono_right Set.Ioc_subset_Icc_self)
      h_c1 := hH_sm_oo.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
      h_bound := fun u₁ u₂ w_max hu₁ hu₁₂ _hw₀ hw_lt => ?_ }
  obtain ⟨C₁, hC₁_nn, hC₁_bd⟩ := hΦ_bd u₁ u₂ hu₁ hu₁₂
  let K_box : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
  have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K_box.Nonempty := ⟨(u₁, 0), ⟨le_rfl, hu₁₂⟩, ⟨by norm_num, le_rfl⟩⟩
  have hK_sub : K_box ⊆ Set.Ioi (-1) ×ˢ Set.Icc (-1) 0 :=
    fun q hq => ⟨lt_of_lt_of_le hu₁ hq.1.1, hq.2⟩
  obtain ⟨q_max, _hq_mem, hq_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne ((continuous_abs.comp_continuousOn hH_cont_cc).mono hK_sub)
  let M_H : ℝ := |H q_max.1 q_max.2|
  have hMH_nn : 0 ≤ M_H := abs_nonneg _
  have hm_pos := m0Coll_pos h
  have hKM_ge1 : 1 ≤ (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
    Real.one_le_rpow (le_max_left _ _) (one_div_nonneg.mpr h.hp_pos.le)
  let C_scale : ℝ := max 1 (1 / m0Coll p_star α h)
  have hCs_ge1 : 1 ≤ C_scale := le_max_left _ _
  have hCs_ge_inv : 1 / m0Coll p_star α h ≤ C_scale := le_max_right _ _
  have hKM_pos : 0 < (max 1 (M0Coll p_star α h)) ^ (1 / p_star) :=
    lt_of_lt_of_le zero_lt_one hKM_ge1
  have hCs_pos : 0 < C_scale := lt_of_lt_of_le zero_lt_one hCs_ge1
  let C_box : ℝ := 2 * M_H * C₁ * C_scale * (max 1 (M0Coll p_star α h)) ^ (1 / p_star)
  refine ⟨C_box, by dsimp [C_box]; positivity, fun u hu w hw => ?_⟩
  have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
  have hw_oo : w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨lt_trans (neg_lt_neg hw_lt) hw.1, hw.2⟩
  let v := v_invColl p_star α h w
  have hv_oo : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invColl_mem_Ioo h hw_oo
  have hH_le : |H u w| ≤ M_H :=
    @hq_max (u, w) ⟨hu, ⟨hw_oo.1.le, hw_oo.2.le⟩⟩
  obtain ⟨hdΦ_u, hdΦ_v⟩ := hC₁_bd u hu v hv_oo
  have hΦ_diffAt : DifferentiableAt ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (u, v) :=
    (hΦ_sm.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds
      (show (u, v) ∈ _ from ⟨hu_gt, hv_oo⟩))).differentiableAt (by simp)
  have hΦ_u_diff : DifferentiableAt ℝ (fun t : ℝ => Φ t v) u := by
    have hc := hΦ_diffAt.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
    have heq : ((fun p : ℝ × ℝ => Φ p.1 p.2) ∘ fun t : ℝ => (id t, v)) = (fun t : ℝ => Φ t v) := rfl
    rw [heq] at hc
    exact hc.differentiableAt
  have hΦ_v_diff : DifferentiableAt ℝ (Φ u) v := by
    have hc := hΦ_diffAt.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
    have heq : ((fun p : ℝ × ℝ => Φ p.1 p.2) ∘ Prod.mk u) = Φ u := rfl
    rw [heq] at hc
    exact hc.differentiableAt
  have hvinv_diff : DifferentiableAt ℝ (v_invColl p_star α h) w :=
    ((contDiffOn_v_invColl h).contDiffAt (isOpen_Ioo.mem_nhds hw_oo)).differentiableAt (by simp)
  -- Env comparison: 1 + epdEnv (-v) ≤ K_M^(1/p_star) * (1 + epdEnv (-w))
  have henv_cmp : 1 + epdEnv p_star α (-v) ≤
      (max 1 (M0Coll p_star α h)) ^ (1 / p_star) * (1 + epdEnv p_star α (-w)) := by
    have hE := epdEnv_v_invColl_le h hw_oo
    linarith only [hE, hKM_ge1]
  refine ⟨?_, ?_⟩
  · -- u-derivative of H(t, w)
    change |deriv (fun t : ℝ => H t w) u| ≤ _
    have hd_u : HasDerivAt (fun t : ℝ => H t w)
        (H u w * (2 * deriv (fun t => Φ t v) u)) u := by
      dsimp only [H]
      have h1 := ((hΦ_u_diff.hasDerivAt.const_mul 2).exp).const_mul c₀
      exact h1.congr_deriv (by ring)
    have habs_u : |H u w * (2 * deriv (fun t => Φ t v) u)| =
        |H u w| * (2 * |deriv (fun t => Φ t v) u|) := by
      rw [abs_mul (H u w), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hd_u.deriv, habs_u]
    calc |H u w| * (2 * |deriv (fun t => Φ t v) u|)
        ≤ M_H * (2 * (C₁ * (1 + epdEnv p_star α (-v)))) :=
          mul_le_mul hH_le (mul_le_mul_of_nonneg_left hdΦ_u (by norm_num))
            (by positivity) hMH_nn
      _ = (2 * M_H * C₁) * (1 + epdEnv p_star α (-v)) := by ring
      _ ≤ (2 * M_H * C₁ * C_scale) *
            ((max 1 (M0Coll p_star α h)) ^ (1 / p_star) * (1 + epdEnv p_star α (-w))) :=
          mul_le_mul (le_mul_of_one_le_right (by positivity) hCs_ge1) henv_cmp
            (by positivity [epdEnv_nonneg p_star α (-v)])
            (by positivity)
      _ = C_box * (1 + epdEnv p_star α (-w)) := by dsimp [C_box]; ring
  · -- w-derivative of H(u, s)
    change |deriv (H u) w| ≤ _
    have hd_comp : HasDerivAt (fun s : ℝ => Φ u (v_invColl p_star α h s))
        (deriv (Φ u) v * deriv (v_invColl p_star α h) w) w :=
      hΦ_v_diff.hasDerivAt.comp w hvinv_diff.hasDerivAt
    have hd_w : HasDerivAt (H u)
        (H u w * (2 * (deriv (Φ u) v * deriv (v_invColl p_star α h) w))) w := by
      dsimp only [H]
      have h1 := ((hd_comp.const_mul 2).exp).const_mul c₀
      exact h1.congr_deriv (by ring)
    have habs_w : |H u w * (2 * (deriv (Φ u) v * deriv (v_invColl p_star α h) w))| =
        |H u w| * (2 * (|deriv (Φ u) v| * |deriv (v_invColl p_star α h) w|)) := by
      rw [abs_mul (H u w), abs_mul 2, abs_mul (deriv (Φ u) v), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hd_w.deriv, habs_w]
    have hvinv_le : |deriv (v_invColl p_star α h) w| ≤ C_scale :=
      (abs_deriv_v_invColl_le h hw_oo).trans hCs_ge_inv
    calc |H u w| * (2 * (|deriv (Φ u) v| * |deriv (v_invColl p_star α h) w|))
        ≤ M_H * (2 * ((C₁ * (1 + epdEnv p_star α (-v))) * C_scale)) :=
          mul_le_mul hH_le
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hdΦ_v hvinv_le (abs_nonneg _)
                (mul_nonneg hC₁_nn (by positivity [epdEnv_nonneg p_star α (-v)])))
              (by norm_num))
            (by positivity) hMH_nn
      _ = (2 * M_H * C₁ * C_scale) * (1 + epdEnv p_star α (-v)) := by ring
      _ ≤ (2 * M_H * C₁ * C_scale) *
            ((max 1 (M0Coll p_star α h)) ^ (1 / p_star) * (1 + epdEnv p_star α (-w))) :=
          mul_le_mul_of_nonneg_left henv_cmp
            (by positivity)
      _ = C_box * (1 + epdEnv p_star α (-w)) := by dsimp [C_box]; ring

/-- Complete `EvenReflectionExtensionSpec4` for `(collidingVacuumExpData4 p_star α h).toDiag`
whenever `1 ≤ p` and `p < p_star ∨ (α = 2 / p_star ∧ p = p_star)`. -/
def collidingEvenReflectionSpec4 (p_star α p : ℝ) (h : ValidEpdParams p_star α)
    (hp1 : 1 ≤ p) (hp_ext : p < p_star ∨ (α = 2 / p_star ∧ p = p_star)) :
    EvenReflectionExtensionSpec4 (collidingVacuumExpData4 p_star α h).toDiag p := by
  have hE_Lp : MemLp (epdEnv p_star α) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 1)) := by
    rcases hp_ext with hp_lt | ⟨rfl, rfl⟩
    · exact memLp_epdEnv_Ioo_of_lt h zero_lt_one (lt_of_lt_of_le zero_lt_one hp1) hp_lt
    · exact memLp_epdEnv_Ioo_crit h.hp_ge2
  have hE_anti : AntitoneOn (epdEnv p_star α) (Set.Ioo 0 1) :=
    antitoneOn_epdEnv h
  -- 1. ReflectedHalfCoeffSpec4 for A_half
  have hA_spec : ReflectedHalfCoeffSpec4 1 (epdEnv p_star α)
      (fun u w => V_rawColl p_star α *
        Real.exp (2 * (etaEpd p_star α u (v_invColl p_star α h w) -
          etaEpd p_star α 0 (v_invColl p_star α h w)))) := by
    refine reflectedHalfCoeffSpec4_exp_v_invColl h (V_rawColl p_star α)
      (Φ := fun u v => etaEpd p_star α u v - etaEpd p_star α 0 v) ?_ ?_ ?_
    · exact (continuousOn_etaEpd h).sub
        ((continuousOn_etaEpd h).comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2))
          (continuousOn_const.prodMk continuousOn_snd) (fun _q hq => ⟨by norm_num, hq.2⟩))
    · exact ((contDiffOn_etaEpd h).mono horizonProd_subset_epdDomain2).sub
        ((contDiffOn_etaEpd h).comp (contDiffOn_const.prodMk contDiffOn_snd)
          (fun _q hq => ⟨by norm_num, by linarith [hq.2.1], hq.2.2⟩))
    · intro u₁ u₂ hu₁ _hu₁₂
      refine ⟨4 + |u₂| + (1 + 2 * p_star), by positivity [h.hp_pos], fun u hu v hv => ?_⟩
      have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
      have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
      have hE_nn : 0 ≤ epdEnv p_star α (-v) := epdEnv_nonneg _ _ _
      refine ⟨?_, ?_⟩
      · have hd_u : HasDerivAt (fun t => etaEpd p_star α t v - etaEpd p_star α 0 v)
            (-1 / (4 * (3 + u + v)) + P_epd p_star α u v) u :=
          (hasDerivAt_etaEpd_u h hu_gt (Or.inl hv_epd)).sub_const _
        rw [hd_u.deriv]
        have hU_gt1 : 1 < 3 + u + v := by linarith [hu_gt, hv.1]
        have h1 : |-1 / (4 * (3 + u + v))| ≤ 1 := by
          rw [neg_div, abs_neg, abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        have hdu : |dpsiEpd_u p_star α u v| ≤ 1 := by
          have hd := dpsiEpd_u_abs_le h hu_gt ⟨hv.1.le, hv.2.le⟩
          have hrp : (2 + u) ^ (-3 / 2 : ℝ) ≤ 1 := by
            simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + u) (by norm_num)
          have ha1 := (aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)
          calc |dpsiEpd_u p_star α u v| ≤ aEpd p_star * (2 + u) ^ (-3 / 2 : ℝ) := hd
            _ ≤ 1 * 1 := mul_le_mul ha1 hrp (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ = 1 := one_mul 1
        have hP_le : |P_epd p_star α u v| ≤ 3 + |u₂| := by
          unfold P_epd
          rw [abs_mul, abs_of_pos (by linarith), abs_pow]
          have hsq1 : |dpsiEpd_u p_star α u v| ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (abs_nonneg _) hdu 2
          have hu_le_abs : u ≤ |u₂| := hu.2.trans (le_abs_self u₂)
          calc (3 + u + v) * |dpsiEpd_u p_star α u v| ^ 2
              ≤ (3 + |u₂|) * 1 := mul_le_mul (by linarith [hv.2]) hsq1 (sq_nonneg _) (by positivity)
            _ = 3 + |u₂| := mul_one _
        have hsum : |-1 / (4 * (3 + u + v)) + P_epd p_star α u v| ≤ 4 + |u₂| :=
          (abs_add_le _ _).trans (by linarith only [h1, hP_le])
        have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
        have hbase_le : 4 + |u₂| ≤ 4 + |u₂| + (1 + 2 * p_star) := by linarith only [hp_nn]
        exact hsum.trans (hbase_le.trans
          (le_mul_of_one_le_right (by positivity [h.hp_pos]) (by linarith only [hE_nn])))
      · have hd_v : HasDerivAt (fun s => etaEpd p_star α u s - etaEpd p_star α 0 s)
            (deriv (etaEpd p_star α u) v - deriv (etaEpd p_star α 0) v) v := by
          have h1 := hasDerivAt_etaEpd_v h hu_gt hv_epd
          have h2 := hasDerivAt_etaEpd_v h (by norm_num : (-1 : ℝ) < 0) hv_epd
          rw [h1.deriv, h2.deriv]
          exact h1.sub h2
        rw [hd_v.deriv]
        have hdiff_le := abs_deriv_etaEpd_v_sub_zero_le h hu_gt hv
        have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
        have habs_nn : 0 ≤ |u₂| := abs_nonneg u₂
        calc |deriv (etaEpd p_star α u) v - deriv (etaEpd p_star α 0) v|
            ≤ 1 + (1 + 2 * p_star) * epdEnv p_star α (-v) := hdiff_le
          _ ≤ (4 + |u₂| + (1 + 2 * p_star)) * (1 + epdEnv p_star α (-v)) := by
              nlinarith only [hp_nn, habs_nn, hE_nn]
  -- 2. Unified ReflectedHalfCoeffSpec4 for F₁_half (sgn = -1) and F₂_half (sgn = 1)
  have hF_spec : ∀ sgn : ℝ, |sgn| = 1 →
      ReflectedHalfCoeffSpec4 1 (epdEnv p_star α)
        (fun u w => Real.exp (2 * (sigmaColl u (v_invColl p_star α h w) +
          sgn * psiEpd p_star α u (v_invColl p_star α h w)))) := by
    intro sgn hsgn
    have hspec1 := reflectedHalfCoeffSpec4_exp_v_invColl h 1
      (Φ := fun u v => sigmaColl u v + sgn * psiEpd p_star α u v) ?_ ?_ ?_
    · simpa only [one_mul] using hspec1
    · exact continuousOn_sigmaColl.add (continuousOn_const.mul (continuousOn_psiEpd h))
    · exact (contDiffOn_sigmaColl.add
        (contDiffOn_const.mul (contDiffOn_psiEpd h))).mono horizonProd_subset_epdDomain2
    · intro u₁ u₂ hu₁ _hu₁₂
      refine ⟨2 + (1 + 2 * p_star), by positivity [h.hp_pos], fun u hu v hv => ?_⟩
      have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
      have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
      have hU_gt1 : 1 < 3 + u + v := by linarith [hu_gt, hv.1]
      have hE_nn : 0 ≤ epdEnv p_star α (-v) := epdEnv_nonneg _ _ _
      have hp_nn : 0 ≤ 1 + 2 * p_star := by positivity [h.hp_pos]
      have hhalf_le : |1 / (2 * (3 + u + v))| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      refine ⟨?_, ?_⟩
      · have hd_u : HasDerivAt (fun t => sigmaColl t v + sgn * psiEpd p_star α t v)
            (1 / (2 * (3 + u + v)) + sgn * dpsiEpd_u p_star α u v) u :=
          (hasDerivAt_sigmaColl_u hu_gt hv_epd).add
            ((hasDerivAt_psiEpd_u h hu_gt hv_epd).const_mul sgn)
        rw [hd_u.deriv]
        have hdu : |dpsiEpd_u p_star α u v| ≤ 1 := by
          have hd := dpsiEpd_u_abs_le h hu_gt ⟨hv.1.le, hv.2.le⟩
          have hrp : (2 + u) ^ (-3 / 2 : ℝ) ≤ 1 := by
            simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + u) (by norm_num)
          have ha1 := (aEpd_le_thousandth p_star).trans (by norm_num : (1 / 1000 : ℝ) ≤ 1)
          calc |dpsiEpd_u p_star α u v| ≤ aEpd p_star * (2 + u) ^ (-3 / 2 : ℝ) := hd
            _ ≤ 1 * 1 := mul_le_mul ha1 hrp (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ = 1 := one_mul 1
        have htri : |1 / (2 * (3 + u + v)) + sgn * dpsiEpd_u p_star α u v| ≤ 2 := by
          calc |1 / (2 * (3 + u + v)) + sgn * dpsiEpd_u p_star α u v|
              ≤ |1 / (2 * (3 + u + v))| + |sgn * dpsiEpd_u p_star α u v| := abs_add_le _ _
            _ = |1 / (2 * (3 + u + v))| + |dpsiEpd_u p_star α u v| := by rw [abs_mul, hsgn, one_mul]
            _ ≤ 1 + 1 := add_le_add hhalf_le hdu
            _ = 2 := by norm_num
        nlinarith only [htri, hp_nn, hE_nn]
      · have hd_v : HasDerivAt (fun s => sigmaColl u s + sgn * psiEpd p_star α u s)
            (1 / (2 * (3 + u + v)) + sgn * dpsiEpd_v p_star α u v) v :=
          (hasDerivAt_sigmaColl_v hu_gt hv_epd).add
            ((hasDerivAt_psiEpd_v h hu_gt hv_epd).const_mul sgn)
        rw [hd_v.deriv]
        have hdv_pos := (dpsiEpd_v_pos h hu_gt hv_epd).le
        have hdv := dpsiEpd_v_le h hu_gt hv
        have hU_rpow : (3 + u + v) ^ (-1 / 2 : ℝ) ≤ 1 := by
          simpa using rpow_anti_of_nonpos zero_lt_one hU_gt1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        have ha_half : aEpd p_star / 2 ≤ 1 := by linarith [aEpd_le_thousandth p_star]
        have hdv_le1 : |dpsiEpd_v p_star α u v| ≤ (1 + 2 * p_star) * epdEnv p_star α (-v) := by
          rw [abs_of_nonneg hdv_pos]
          calc dpsiEpd_v p_star α u v
              ≤ (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) *
                  epdEnv p_star α (-v) := hdv
            _ ≤ 1 * (1 + 2 * p_star) * 1 * epdEnv p_star α (-v) := by
                refine mul_le_mul_of_nonneg_right ?_ hE_nn
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_right ha_half hp_nn)
                  hU_rpow (Real.rpow_nonneg (by linarith only [hU_gt1]) _) (by linarith only [hp_nn])
            _ = (1 + 2 * p_star) * epdEnv p_star α (-v) := by ring
        have htri : |1 / (2 * (3 + u + v)) + sgn * dpsiEpd_v p_star α u v| ≤
            1 + (1 + 2 * p_star) * epdEnv p_star α (-v) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, hsgn, one_mul]
          exact add_le_add hhalf_le hdv_le1
        nlinarith only [htri, hp_nn, hE_nn]
  exact
    { hp1 := hp1
      V_max := 1
      coord := collidingHorizonCoordChange4 p_star α h
      s₀_half := fun _ _ => 0
      A_half := fun u w => V_rawColl p_star α *
        Real.exp (2 * (etaEpd p_star α u (v_invColl p_star α h w) -
          etaEpd p_star α 0 (v_invColl p_star α h w)))
      F₁_half := fun u w => Real.exp (2 * (sigmaColl u (v_invColl p_star α h w) -
        psiEpd p_star α u (v_invColl p_star α h w)))
      F₂_half := fun u w => Real.exp (2 * (sigmaColl u (v_invColl p_star α h w) +
        psiEpd p_star α u (v_invColl p_star α h w)))
      E_dom := epdEnv p_star α
      hE_meas := measurable_epdEnv p_star α
      hE_nonneg := fun r _hr => epdEnv_nonneg p_star α r
      hE_anti := hE_anti
      hE_Lp := hE_Lp
      hs₀_spec := reflectedHalfCoeffSpec4_zero 1 (epdEnv p_star α)
      hA_spec := hA_spec
      hF₁_spec := by
        convert hF_spec (-1) (by norm_num) using 1
        ext u w; ring_nf
      hF₂_spec := by
        convert hF_spec 1 (by norm_num) using 1
        ext u w; ring_nf
      hA_half_pos := fun _ _ _ _ => mul_pos (V_rawColl_pos h) (Real.exp_pos _)
      hF₁_half_pos := fun _ _ _ _ => Real.exp_pos _
      hF₂_half_pos := fun _ _ _ _ => Real.exp_pos _
      hisom_uu := fun u _ v _ => by
        change (0 : ℝ) = _ * deriv (fun _t : ℝ => v_optColl p_star α v) u
        rw [deriv_const]; ring
      hisom_uv := fun u _ v hv => by
        have hinv : v_invColl p_star α h (v_optColl p_star α v) = v :=
          v_invColl_v_optColl h ⟨hv.1.le, hv.2.le⟩
        change V_rawColl p_star α *
            Real.exp (2 * (etaEpd p_star α u (v_invColl p_star α h (v_optColl p_star α v)) -
              etaEpd p_star α 0 (v_invColl p_star α h (v_optColl p_star α v)))) *
            deriv (v_optColl p_star α) v =
            Real.exp (2 * etaEpd p_star α u v)
        rw [hinv, (hasDerivAt_v_optColl h hv).deriv]
        unfold g0Coll
        have hV_ne := (V_rawColl_pos h).ne'
        field_simp [hV_ne]
        rw [← Real.exp_add]
        congr 1; ring
      hisom_11 := fun u _ v hv => by
        have hinv : v_invColl p_star α h (v_optColl p_star α v) = v :=
          v_invColl_v_optColl h ⟨hv.1.le, hv.2.le⟩
        change Real.exp (2 * (sigmaColl u (v_invColl p_star α h (v_optColl p_star α v)) -
            psiEpd p_star α u (v_invColl p_star α h (v_optColl p_star α v)))) =
          Real.exp (2 * (sigmaColl u v - psiEpd p_star α u v))
        rw [hinv]
      hisom_22 := fun u _ v hv => by
        have hinv : v_invColl p_star α h (v_optColl p_star α v) = v :=
          v_invColl_v_optColl h ⟨hv.1.le, hv.2.le⟩
        change Real.exp (2 * (sigmaColl u (v_invColl p_star α h (v_optColl p_star α v)) +
            psiEpd p_star α u (v_invColl p_star α h (v_optColl p_star α v)))) =
          Real.exp (2 * (sigmaColl u v + psiEpd p_star α u v))
        rw [hinv] }

/-- Future `C⁰ ∩ W^{1,p}_{loc}` extendibility for the colliding-plane-wave pure-vacuum family across
all `1 ≤ p` satisfying `p < p_star` or `(α = 2 / p_star ∧ p = p_star)`. -/
theorem isFutureC0W1pLocExtendible4_collidingVacuum
    {p_star α p : ℝ} (h : ValidEpdParams p_star α)
    (hp1 : 1 ≤ p) (hp_ext : p < p_star ∨ (α = 2 / p_star ∧ p = p_star)) :
    IsFutureC0W1pLocExtendible4
      (collidingVacuumMetric4 p_star α h) (collidingVacuumTimeOrient4 p_star α h) p :=
  isFutureC0W1pLocExtendible4_of_evenReflection
    (collidingEvenReflectionSpec4 p_star α p h hp1 hp_ext)

/-- **Main Theorem III-A (Half-Open Future Sobolev Spectrum `[1, p_*)` for Non-Special-Holonomy
4D Pure Vacuum Colliding Plane Waves):**
For every critical threshold `p_* ∈ (2, ∞)`, setting `α = 0` (`h : ValidEpdParams p_star 0`) gives a
four-dimensional pure Einstein vacuum colliding-plane-wave spacetime
`(futureHorizonDomain4, collidingVacuumMetric4 p_star 0 h, collidingVacuumTimeOrient4 p_star 0 h)`
with full rank-`6` Riemann bivector operator at `collidingRefPoint4` (hence admitting no
non-vanishing parallel or curvature-kernel tangent vector, excluding all pp-wave / special Lorentz
holonomy models) and exact future continuous Sobolev extension spectrum `[1, p_*)`. -/
theorem futureSobolevSpectrum4_collidingVacuum_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let h : ValidEpdParams p_star 0 := Or.inl ⟨hp_star, rfl⟩
    (collidingVacuumMetric4 p_star 0 h).IsVacuum ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 p_star 0 h) (collidingVacuumTimeOrient4 p_star 0 h) =
      Set.Ico 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 p_star 0 h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) := by
  intro h
  refine ⟨collidingVacuumMetric4_isVacuum p_star 0 h, ?_,
    fun B hskew hker => collidingVacuum_riemannBivector_ker_trivial h B hskew hker⟩
  ext p
  simp only [futureSobolevSpectrum4, Set.mem_Ico]
  change (1 ≤ p ∧ IsFutureC0W1pLocExtendible4 _ _ p) ↔ _
  constructor
  · rintro ⟨hp1, hext⟩
    refine ⟨hp1, ?_⟩
    by_contra hnot_lt
    push Not at hnot_lt
    exact not_isFutureC0W1pLocExtendible4_collidingVacuum h (Or.inl ⟨rfl, hnot_lt⟩) hext
  · rintro ⟨hp1, hp_lt⟩
    exact ⟨hp1, isFutureC0W1pLocExtendible4_collidingVacuum h hp1 (Or.inl hp_lt)⟩

/-- **Main Theorem III-B (Closed Future Sobolev Spectrum `[1, p_*]` Including Critical `[1, 2]` for
Non-Special-Holonomy 4D Pure Vacuum Colliding Plane Waves):**
For every critical threshold `p_* ∈ [2, ∞)` (including the critical Christodoulou Strong Cosmic
Censorship exponent `p_* = 2`), setting `α = 2 / p_*` (`h : ValidEpdParams p_star (2 / p_star)`)
gives a four-dimensional pure Einstein vacuum colliding-plane-wave spacetime
`(futureHorizonDomain4, collidingVacuumMetric4 p_star (2 / p_star) h, collidingVacuumTimeOrient4 p_star (2 / p_star) h)`
with full rank-`6` Riemann bivector operator at `collidingRefPoint4` and exact closed future
continuous Sobolev extension spectrum `[1, p_*]`. -/
theorem futureSobolevSpectrum4_collidingVacuum_Icc
    (p_star : ℝ) (hp_star : 2 ≤ p_star) :
    let h : ValidEpdParams p_star (2 / p_star) := Or.inr ⟨hp_star, rfl⟩
    (collidingVacuumMetric4 p_star (2 / p_star) h).IsVacuum ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 p_star (2 / p_star) h)
      (collidingVacuumTimeOrient4 p_star (2 / p_star) h) =
      Set.Icc 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 p_star (2 / p_star) h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) := by
  intro h
  refine ⟨collidingVacuumMetric4_isVacuum p_star (2 / p_star) h, ?_,
    fun B hskew hker => collidingVacuum_riemannBivector_ker_trivial h B hskew hker⟩
  ext p
  simp only [futureSobolevSpectrum4, Set.mem_Icc]
  change (1 ≤ p ∧ IsFutureC0W1pLocExtendible4 _ _ p) ↔ _
  constructor
  · rintro ⟨hp1, hext⟩
    refine ⟨hp1, ?_⟩
    by_contra hnot_le
    push Not at hnot_le
    exact not_isFutureC0W1pLocExtendible4_collidingVacuum h (Or.inr hnot_le) hext
  · rintro ⟨hp1, hp_le⟩
    rcases lt_or_eq_of_le hp_le with hp_lt | rfl
    · exact ⟨hp1, isFutureC0W1pLocExtendible4_collidingVacuum h hp1 (Or.inl hp_lt)⟩
    · exact ⟨hp1, isFutureC0W1pLocExtendible4_collidingVacuum h hp1 (Or.inr ⟨rfl, rfl⟩)⟩

/-- Critical `p_* = 2` specialization of Main Theorem III-B: there exists a four-dimensional pure
Einstein vacuum colliding-plane-wave spacetime with full rank-`6` Riemann bivector operator (zero
parallel / curvature-kernel tangent vectors) whose future continuous Sobolev extension spectrum is
the exact closed critical interval `[1, 2]` — future `C⁰ ∩ W^{1,2}_{loc}` extendible across its
horizon yet future `C⁰ ∩ W^{1,p}_{loc}` inextendible for every `p > 2`. -/
theorem futureSobolevSpectrum4_collidingVacuum_Icc_two :
    let h : ValidEpdParams 2 1 := Or.inr ⟨le_rfl, by norm_num⟩
    (collidingVacuumMetric4 2 1 h).IsVacuum ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 2 1 h) (collidingVacuumTimeOrient4 2 1 h) =
      Set.Icc 1 2 ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 2 1 h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) := by
  intro h
  refine ⟨collidingVacuumMetric4_isVacuum 2 1 h, ?_,
    fun B hskew hker => collidingVacuum_riemannBivector_ker_trivial h B hskew hker⟩
  ext p
  simp only [futureSobolevSpectrum4, Set.mem_Icc]
  change (1 ≤ p ∧ IsFutureC0W1pLocExtendible4 _ _ p) ↔ _
  constructor
  · rintro ⟨hp1, hext⟩
    refine ⟨hp1, ?_⟩
    by_contra hnot_le
    push Not at hnot_le
    exact not_isFutureC0W1pLocExtendible4_collidingVacuum h (Or.inr hnot_le) hext
  · rintro ⟨hp1, hp_le⟩
    rcases lt_or_eq_of_le hp_le with hp_lt | rfl
    · exact ⟨hp1, isFutureC0W1pLocExtendible4_collidingVacuum h hp1 (Or.inl hp_lt)⟩
    · exact ⟨hp1, isFutureC0W1pLocExtendible4_collidingVacuum h hp1 (Or.inr ⟨by norm_num, rfl⟩)⟩

end TruthMines.StrongCosmicCensorship
