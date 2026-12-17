module

public import TruthMines.YangMills4DMassGap.GeneralObservableCoercivity
public import TruthMines.YangMills4DMassGap.TwoSliceAndReferenceScaleBridge

/-!
# 4D Hypercubic `S₄` Symmetry, Spatial OS Reflection Positivity, 4D Susceptibility Bridge, and IR Rung-`j` Coercivity

Establishes three foundational, non-perturbative all-`SU(N)` (`N ≥ 2`) advances on 4D periodic
Wilson lattice gauge theory:

1. **Full 4D Hypercubic Axis-Permutation Symmetry (`S₄ = Equiv.Perm (Fin 4)`)**:
   - Defines `permuteDim`, `permuteSiteEquiv`, `permuteLinkEquiv`, `permutePlaquetteEquiv`, and
     `pullPermute` for any spacetime axis permutation `σ : Equiv.Perm (Fin 4)`.
   - Proves exact Haar measure preservation (`measurePreserving_pullPermute`), Wilson action
     invariance (`wilsonAction_pullPermute`), partition-function equality
     (`partitionFunction_permuteDim`), and exact expectation / covariance / variance invariance
     (`wilsonExpectation_pullPermute`, `wilsonCovariance_pullPermute`, `wilsonVariance_pullPermute`).

2. **Spatial-Direction OS Reflection Positivity (`μ ∈ Fin 4`) & 4D-to-3D Susceptibility Bridge**:
   - Transports site-plane and mid-plane link OS reflection positivity along `Equiv.swap 0 μ` to
     every spacetime direction `μ : Fin 4` (`axisConnectedCorrelator_nonneg_and_unit_logConvex`),
     proving `0 ≤ C_O^{(μ)}(r)`, unit-step log-convexity `C_O^{(μ)}(r)^2 ≤ C_O^{(μ)}(r-1) C_O^{(μ)}(r+1)`,
     and half-torus monotonicity `C_O^{(μ)}(r₂) ≤ C_O^{(μ)}(r₁)` along every spatial axis `μ = 1, 2, 3`.
   - Defines the `S₄`-covariant `μ`-hyperplane plaquette sum `axisHyperplanePlaquetteSum μ r` and
     proves exact 4D axis-isotropy (`hypercubic_axisConnectedCorrelator_eq_temporal`) on symmetric
     4D tori `L ν = L₀`, together with the exact 4D-to-3D susceptibility identity and bounds
     (`hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds`):
     `χ_{4D} = ∑_{r < 2M} C^{(0)}(r)`, `C^{(0)}(0) ≤ χ_{4D} ≤ (2M) C^{(0)}(0)`, and the geometric
     ceiling `χ_{4D} ≤ C^{(0)}(0) / (1 - q)` under exponential correlator decay `C^{(0)}(r) ≤ C^{(0)}(0) q^r`.

3. **Universal Multi-Link Casimir-Kernel Coercivity & Extensive `1 / V₃`-Free IR Rung-`j` (`T_j O`) Bounds**:
   - Proves `wilsonExpectation_dsCasimirKernel_eq_zero`, single-link covariance coercivity
     `linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div` for **arbitrary continuous observables `F`**,
     and multi-link pairwise-plaquette-disjoint linear scaling
     `pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div` (requiring **no** `C²` or Casimir
     eigenfunction hypothesis on `F`).
   - Applies this to **time-evolved IR states `T_j O = blockFoldedTransfer M k β j O`** (`j ≥ 1`,
     `blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div`), and establishes spatial
     translation commutation `blockFoldedTransfer_configTranslate_spatial` to cancel the `1 / V₃`
     spatial-volume factor across all intermediate rungs `j < M`
     (`blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant`):
     `((L 1 * L 2 * L 3 : ℝ) / 9) * (Cov_β(T_j O, dsCasimirKernel β e_j)^2 / (288 (N² - 1) β²)) ≤ Δ_j`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Full 4D Hypercubic Axis-Permutation Symmetry (`S₄ = Equiv.Perm (Fin 4)`) -/

/-- Torus side-length tuple with spacetime axes permuted by `σ : Equiv.Perm (Fin 4)`. -/
abbrev permuteDim (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L (σ.symm μ)

instance instNeZeroPermuteDim {L : Fin 4 → ℕ} [h : ∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    NeZero (permuteDim σ L μ) :=
  h (σ.symm μ)

/-- Coordinate equivalence `Site4D L ≃ Site4D (permuteDim σ L)` induced by `σ : Equiv.Perm (Fin 4)`. -/
def permuteSiteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Site4D L ≃ Site4D (permuteDim σ L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) σ

/-- Link equivalence `Link4D L ≃ Link4D (permuteDim σ L)` induced by `σ : Equiv.Perm (Fin 4)`. -/
def permuteLinkEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Link4D L ≃ Link4D (permuteDim σ L) :=
  Equiv.prodCongr (permuteSiteEquiv σ L) σ

/-- Pullback measurable equivalence `GaugeConfig N (permuteDim σ L) ≃ᵐ GaugeConfig N L`. -/
noncomputable def pullPermute (N : ℕ) (L : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    GaugeConfig N (permuteDim σ L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (permuteLinkEquiv σ L).symm

theorem pullPermute_apply {N : ℕ} {L : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (U' : GaugeConfig N (permuteDim σ L)) (x : Site4D L) (μ : Fin 4) :
    pullPermute N L σ U' (x, μ) = U' (permuteSiteEquiv σ L x, σ μ) := by
  simp only [pullPermute, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, permuteLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

theorem continuous_pullPermute (N : ℕ) (L : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    Continuous (pullPermute N L σ) := by
  refine continuous_pi fun e => ?_
  rcases e with ⟨x, μ⟩
  have h : (fun U' : GaugeConfig N (permuteDim σ L) => pullPermute N L σ U' (x, μ)) =
      fun U' => U' (permuteSiteEquiv σ L x, σ μ) := by
    funext U'; exact pullPermute_apply σ U' x μ
  rw [h]
  exact continuous_apply _

theorem measurePreserving_pullPermute (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (pullPermute N L σ)
      (configHaar N (permuteDim σ L)) (configHaar N L) :=
  measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) (permuteLinkEquiv σ L).symm

theorem permuteSiteEquiv_apply {L : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (x : Site4D L) (ν : Fin 4) :
    permuteSiteEquiv σ L x ν = x (σ.symm ν) := rfl

theorem permuteSiteEquiv_shiftSite {L : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (x : Site4D L) (μ : Fin 4) :
    permuteSiteEquiv σ L (shiftSite x μ) =
      shiftSite (permuteSiteEquiv σ L x) (σ μ) := by
  funext ν
  simp only [permuteSiteEquiv_apply, shiftSite]
  by_cases h : ν = σ μ
  · subst h
    rw [Function.update_self]
    have hgen : ∀ (a : Fin 4), a = μ → Function.update x μ (x μ + 1) a = x a + 1 := by
      rintro a rfl
      exact Function.update_self a (x a + 1) x
    exact hgen (σ.symm (σ μ)) (σ.symm_apply_apply μ)
  · have h' : σ.symm ν ≠ μ := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
    rw [Function.update_of_ne h', Function.update_of_ne h]
    rfl

/-- Unordered-pair permutation on ordered coordinate pairs `μ < ν` in `Fin 4`. -/
def permutePlaqPairFun (σ : Equiv.Perm (Fin 4))
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
  ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)), by
    have hne : σ q.1.1 ≠ σ q.1.2 := fun h => ne_of_lt q.2 (σ.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hlt]
    · simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hgt]⟩

/-- Plaquette equivalence `Plaquette4D L ≃ Plaquette4D (permuteDim σ L)` induced by `σ`. -/
def permutePlaquetteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (permuteDim σ L) where
  toFun p :=
    let q' := permutePlaqPairFun σ ⟨p.1.2, p.2⟩
    ⟨(permuteSiteEquiv σ L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := permutePlaqPairFun σ.symm ⟨p'.1.2, p'.2⟩
    ⟨((permuteSiteEquiv σ L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hlt⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    change (min (σ.symm (min (σ μ) (σ ν))) (σ.symm (max (σ μ) (σ ν))),
            max (σ.symm (min (σ μ) (σ ν))) (σ.symm (max (σ μ) (σ ν)))) = (μ, ν)
    have hne : σ μ ≠ σ ν := fun h => ne_of_lt hlt (σ.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
        min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
        min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  right_inv p' := by
    rcases p' with ⟨⟨x', ⟨μ', ν'⟩⟩, hlt⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    change (min (σ (min (σ.symm μ') (σ.symm ν'))) (σ (max (σ.symm μ') (σ.symm ν'))),
            max (σ (min (σ.symm μ') (σ.symm ν'))) (σ (max (σ.symm μ') (σ.symm ν')))) = (μ', ν')
    have hne : σ.symm μ' ≠ σ.symm ν' := fun h => ne_of_lt hlt (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
        min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
        min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]

theorem re_trace_plaquetteHolonomy_pullPermute {N : ℕ} {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (U' : GaugeConfig N (permuteDim σ L)) (p : Plaquette4D L) :
    (plaquetteHolonomy (pullPermute N L σ U') p).1.trace.re =
      (plaquetteHolonomy U' (permutePlaquetteEquiv σ L p)).1.trace.re := by
  have hne : σ p.1.2.1 ≠ σ p.1.2.2 := fun h => ne_of_lt p.2 (σ.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hhol : plaquetteHolonomy (pullPermute N L σ U') p =
        plaquetteHolonomy U' (permutePlaquetteEquiv σ L p) := by
      unfold plaquetteHolonomy
      rw [pullPermute_apply, pullPermute_apply, pullPermute_apply, pullPermute_apply,
        permuteSiteEquiv_shiftSite, permuteSiteEquiv_shiftSite]
      have hp1 : (permutePlaquetteEquiv σ L p).1.1 = permuteSiteEquiv σ L p.1.1 := rfl
      have hp2 : (permutePlaquetteEquiv σ L p).1.2.1 = σ p.1.2.1 :=
        min_eq_left (le_of_lt hlt)
      have hp3 : (permutePlaquetteEquiv σ L p).1.2.2 = σ p.1.2.2 :=
        max_eq_right (le_of_lt hlt)
      rw [hp1, hp2, hp3]
    rw [hhol]
  · have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := by
      intro W
      rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have hhol : plaquetteHolonomy (pullPermute N L σ U') p =
        (plaquetteHolonomy U' (permutePlaquetteEquiv σ L p))⁻¹ := by
      unfold plaquetteHolonomy
      rw [pullPermute_apply, pullPermute_apply, pullPermute_apply, pullPermute_apply,
        permuteSiteEquiv_shiftSite, permuteSiteEquiv_shiftSite]
      have hp1 : (permutePlaquetteEquiv σ L p).1.1 = permuteSiteEquiv σ L p.1.1 := rfl
      have hp2 : (permutePlaquetteEquiv σ L p).1.2.1 = σ p.1.2.2 :=
        min_eq_right (le_of_lt hgt)
      have hp3 : (permutePlaquetteEquiv σ L p).1.2.2 = σ p.1.2.1 :=
        max_eq_left (le_of_lt hgt)
      rw [hp1, hp2, hp3]
      group
    rw [hhol, hinv_re]

theorem wilsonAction_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ) (U' : GaugeConfig N (permuteDim σ L)) :
    wilsonAction β (pullPermute N L σ U') = wilsonAction β U' := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [re_trace_plaquetteHolonomy_pullPermute σ U']
  exact Fintype.sum_equiv (permutePlaquetteEquiv σ L) _ _ (fun _ => rfl)

theorem partitionFunction_permuteDim (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ) :
    partitionFunction N L β = partitionFunction N (permuteDim σ L) β := by
  unfold partitionFunction
  rw [← (measurePreserving_pullPermute N L σ).integral_comp' (boltzmannWeight β)]
  congr 1
  funext U'
  unfold boltzmannWeight
  rw [wilsonAction_pullPermute]

theorem wilsonExpectation_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N (permuteDim σ L) β (fun U' => f (pullPermute N L σ U')) =
      wilsonExpectation N L β f := by
  unfold wilsonExpectation
  rw [← partitionFunction_permuteDim N L σ β]
  congr 1
  rw [← (measurePreserving_pullPermute N L σ).integral_comp' (fun U => f U * boltzmannWeight β U)]
  congr 1
  funext U'
  unfold boltzmannWeight
  rw [wilsonAction_pullPermute]

theorem wilsonCovariance_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ) (f g : GaugeConfig N L → ℝ) :
    wilsonCovariance N (permuteDim σ L) β
        (fun U' => f (pullPermute N L σ U')) (fun U' => g (pullPermute N L σ U')) =
      wilsonCovariance N L β f g := by
  unfold wilsonCovariance
  rw [wilsonExpectation_pullPermute σ β f, wilsonExpectation_pullPermute σ β g]
  exact wilsonExpectation_pullPermute σ β
    (fun U => (f U - wilsonExpectation N L β f) * (g U - wilsonExpectation N L β g))

theorem wilsonVariance_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonVariance N (permuteDim σ L) β (fun U' => f (pullPermute N L σ U')) =
      wilsonVariance N L β f := by
  unfold wilsonVariance
  rw [wilsonExpectation_pullPermute σ β f]
  exact wilsonExpectation_pullPermute σ β
    (fun U => (f U - wilsonExpectation N L β f) ^ 2)

theorem gaugeTransform_pullPermute {N : ℕ} {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (g' : Site4D (permuteDim σ L) → SUN N)
    (U' : GaugeConfig N (permuteDim σ L)) :
    pullPermute N L σ (gaugeTransform g' U') =
      gaugeTransform (fun x => g' (permuteSiteEquiv σ L x)) (pullPermute N L σ U') := by
  funext ⟨x, μ⟩
  rw [pullPermute_apply, gaugeTransform, gaugeTransform, pullPermute_apply,
    permuteSiteEquiv_shiftSite]

/-! ## Section 2: Spatial-Direction OS Reflection Positivity & 4D-to-3D Susceptibility Bridge -/

/-- Translate a 4D lattice site along spacetime axis `μ` by `r : ZMod (L μ)`. -/
def axisShiftSite {L : Fin 4 → ℕ} (μ : Fin 4) (r : ZMod (L μ)) (x : Site4D L) : Site4D L :=
  fun ν => if h : ν = μ then h ▸ (x μ + r) else x ν

/-- Link equivalence translating along axis `μ` by `r`. -/
def axisShiftLinkEquiv (L : Fin 4 → ℕ) (μ : Fin 4) (r : ZMod (L μ)) : Link4D L ≃ Link4D L where
  toFun e := (axisShiftSite μ r e.1, e.2)
  invFun e := (axisShiftSite μ (-r) e.1, e.2)
  left_inv e := by
    rcases e with ⟨x, ν⟩
    ext1
    · funext ρ
      unfold axisShiftSite
      by_cases h : ρ = μ
      · subst h; simp
      · simp [h]
    · rfl
  right_inv e := by
    rcases e with ⟨x, ν⟩
    ext1
    · funext ρ
      unfold axisShiftSite
      by_cases h : ρ = μ
      · subst h; simp
      · simp [h]
    · rfl

/-- Pullback of a gauge configuration under translation by `r` along axis `μ`. -/
noncomputable def axisShiftConfig {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4) (r : ZMod (L μ)) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (axisShiftLinkEquiv L μ r).symm

theorem axisShiftConfig_apply {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4) (r : ZMod (L μ))
    (U : GaugeConfig N L) (x : Site4D L) (ν : Fin 4) :
    axisShiftConfig μ r U (x, ν) = U (axisShiftSite μ r x, ν) := by
  simp only [axisShiftConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, axisShiftLinkEquiv, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

/-- Observable depending only on links lying inside the `x μ = 0` 3D hyperplane orthogonal to `μ`. -/
def IsAxisZeroSliceObservable {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4)
    (O : GaugeConfig N L → ℝ) : Prop :=
  ∀ U₁ U₂ : GaugeConfig N L,
    (∀ (x : Site4D L) (ν : Fin 4), x μ = 0 → ν ≠ μ → U₁ (x, ν) = U₂ (x, ν)) →
    O U₁ = O U₂

/-- Connected correlator along spacetime axis `μ` at separation `r : ℕ`. -/
noncomputable def axisConnectedCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (β : ℝ) (O : GaugeConfig N L → ℝ) (r : ℕ) : ℝ :=
  wilsonCovariance N L β O (fun U => O (axisShiftConfig μ (r : ZMod (L μ)) U))

private theorem axisShiftSite_zero_eq_timeShiftSite {L : Fin 4 → ℕ} (r : ZMod (L 0)) (x : Site4D L) :
    axisShiftSite (0 : Fin 4) r x = timeShiftSite r x := by
  funext ν
  unfold axisShiftSite timeShiftSite
  by_cases h : ν = 0
  · subst h; rfl
  · simp [h]

theorem axisConnectedCorrelator_zero_eq_slice {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (β : ℝ) (O : GaugeConfig N L → ℝ) (r : ℕ) :
    axisConnectedCorrelator N L 0 β O r = sliceConnectedCorrelator N L β O r := by
  unfold axisConnectedCorrelator sliceConnectedCorrelator wilsonCovariance
  have hcfg : ∀ U : GaugeConfig N L,
      axisShiftConfig (0 : Fin 4) (r : ZMod (L 0)) U = timeShiftConfig (r : ZMod (L 0)) U := by
    intro U
    funext ⟨x, ν⟩
    rw [axisShiftConfig_apply, timeShiftConfig_apply, axisShiftSite_zero_eq_timeShiftSite]
  simp_rw [hcfg, wilsonExpectation_timeShiftConfig]

private theorem pullPermute_swap0_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (r : ℕ) (U' : GaugeConfig N (permuteDim (Equiv.swap (0 : Fin 4) μ) L)) :
    pullPermute N L (Equiv.swap (0 : Fin 4) μ)
        (timeShiftConfig (r : ZMod (permuteDim (Equiv.swap (0 : Fin 4) μ) L 0)) U') =
      axisShiftConfig μ (r : ZMod (L μ))
        (pullPermute N L (Equiv.swap (0 : Fin 4) μ) U') := by
  let σ := Equiv.swap (0 : Fin 4) μ
  have hσ0 : σ.symm 0 = μ := by simp [σ]
  funext ⟨x, ν⟩
  rw [pullPermute_apply, timeShiftConfig_apply, axisShiftConfig_apply, pullPermute_apply]
  congr 1
  ext1
  · funext ρ
    simp only [timeShiftSite, permuteSiteEquiv_apply, axisShiftSite]
    by_cases hρ : ρ = 0
    · subst hρ
      rw [Function.update_self]
      have hsite : (if h : σ.symm 0 = μ then h ▸ (x μ + (r : ZMod (L μ))) else x (σ.symm 0)) =
          hσ0 ▸ (x μ + (r : ZMod (L μ))) := dite_eq_left_iff.mpr fun h => absurd hσ0 h
      rw [hsite]
      change x (σ.symm 0) + (r : ZMod (L (σ.symm 0))) = hσ0 ▸ (x μ + (r : ZMod (L μ)))
      cases hσ0
      rfl
    · have hne : σ.symm ρ ≠ μ := by
        intro heq
        apply hρ
        calc ρ = σ (σ.symm ρ) := (σ.apply_symm_apply ρ).symm
          _ = σ μ := by rw [heq]
          _ = 0 := by simp [σ]
      rw [Function.update_of_ne hρ]
      exact (dite_eq_right_iff.mpr fun h => absurd h hne).symm
  · rfl

/-- **Spatial-Direction OS Reflection Positivity, Log-Convexity & Monotonicity (`μ ∈ Fin 4`)**:
For any spacetime axis `μ : Fin 4` with even side length `L μ = 2 * M` (`2 ≤ M`), any coupling
`β ≥ 0`, and any continuous gauge-invariant `μ`-hyperplane observable `O`, the connected
correlator `C_O^{(μ)}(r)` along axis `μ` satisfies:
1. `0 ≤ C_O^{(μ)}(r)` for all `r : ℕ`,
2. unit-step log-convexity `C_O^{(μ)}(r)^2 ≤ C_O^{(μ)}(r - 1) * C_O^{(μ)}(r + 1)` (`1 ≤ r ≤ M`),
3. half-torus monotonicity `C_O^{(μ)}(r₂) ≤ C_O^{(μ)}(r₁)` (`r₁ ≤ r₂ ≤ M`),
4. global domination `C_O^{(μ)}(r) ≤ C_O^{(μ)}(0)` for all `r : ℕ`. -/
theorem axisConnectedCorrelator_nonneg_and_unit_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (μ : Fin 4) {M : ℕ}
    (heven : L μ = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsAxisZeroSliceObservable μ O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    (∀ r : ℕ, 0 ≤ axisConnectedCorrelator N L μ β O r) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ M →
      (axisConnectedCorrelator N L μ β O r) ^ 2 ≤
        axisConnectedCorrelator N L μ β O (r - 1) *
          axisConnectedCorrelator N L μ β O (r + 1)) ∧
    (∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ≤ M →
      axisConnectedCorrelator N L μ β O r₂ ≤ axisConnectedCorrelator N L μ β O r₁) ∧
    (∀ r : ℕ, axisConnectedCorrelator N L μ β O r ≤ axisConnectedCorrelator N L μ β O 0) := by
  let σ := Equiv.swap (0 : Fin 4) μ
  let L' := permuteDim σ L
  have heven' : L' 0 = 2 * M := by
    change L (σ.symm 0) = 2 * M
    simpa [σ] using heven
  let O' : GaugeConfig N L' → ℝ := fun U' => O (pullPermute N L σ U')
  have hO'_cont : Continuous O' := hO_cont.comp (continuous_pullPermute N L σ)
  have hO'_gauge : ∀ (g' : Site4D L' → SUN N) (U' : GaugeConfig N L'),
      O' (gaugeTransform g' U') = O' U' := by
    intro g' U'
    dsimp only [O']
    rw [gaugeTransform_pullPermute]
    exact hO_gauge _ _
  have hO'_zero : IsZeroSliceSpatialObservable O' := by
    intro U₁' U₂' hagree
    apply hO
    intro x ν hxμ hνμ
    rw [pullPermute_apply, pullPermute_apply]
    have hx' : permuteSiteEquiv σ L x 0 = 0 := by
      change x (σ.symm 0) = 0
      have hsym : σ.symm 0 = μ := by simp [σ]
      cases hsym
      exact hxμ
    have hν' : σ ν ≠ 0 := by
      intro h0
      apply hνμ
      calc ν = σ.symm (σ ν) := (σ.symm_apply_apply ν).symm
        _ = σ.symm 0 := by rw [h0]
        _ = μ := by simp [σ]
    exact hagree (permuteSiteEquiv σ L x, σ ν) hν' hx'
  have hcorr_eq : ∀ r : ℕ,
      axisConnectedCorrelator N L μ β O r = sliceConnectedCorrelator N L' β O' r := by
    intro r
    unfold axisConnectedCorrelator sliceConnectedCorrelator
    rw [← wilsonCovariance_pullPermute σ β O (fun U => O (axisShiftConfig μ (r : ZMod (L μ)) U))]
    have hshift : (fun U' : GaugeConfig N L' =>
        O (axisShiftConfig μ (r : ZMod (L μ)) (pullPermute N L σ U'))) =
        fun U' => O' (timeShiftConfig (r : ZMod (L' 0)) U') := by
      funext U'
      dsimp only [O']
      rw [← pullPermute_swap0_timeShiftConfig μ r U']
    change wilsonCovariance N L' β O'
      (fun U' => O (axisShiftConfig μ (r : ZMod (L μ)) (pullPermute N L σ U'))) = _
    rw [hshift]
    unfold wilsonCovariance
    rw [wilsonExpectation_timeShiftConfig β (r : ZMod (L' 0)) O']
  have hnn : ∀ r : ℕ, 0 ≤ axisConnectedCorrelator N L μ β O r := fun r => by
    rw [hcorr_eq r]
    exact sliceConnectedCorrelator_nonneg_all_times heven' hM2 hβ hO'_zero hO'_gauge hO'_cont r
  have hlc : ∀ r : ℕ, 1 ≤ r → r ≤ M →
      (axisConnectedCorrelator N L μ β O r) ^ 2 ≤
        axisConnectedCorrelator N L μ β O (r - 1) *
          axisConnectedCorrelator N L μ β O (r + 1) := fun r h1 hM => by
    rw [hcorr_eq r, hcorr_eq (r - 1), hcorr_eq (r + 1)]
    exact sliceConnectedCorrelator_unit_logConvex heven' hM2 hβ hO'_zero hO'_gauge hO'_cont h1 hM
  have hanti : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ≤ M →
      axisConnectedCorrelator N L μ β O r₂ ≤ axisConnectedCorrelator N L μ β O r₁ :=
    fun r₁ r₂ h12 h2M => by
      rw [hcorr_eq r₁, hcorr_eq r₂]
      exact sliceConnectedCorrelator_unit_antitone heven' hM2 hβ hO'_zero hO'_gauge hO'_cont h12 h2M
  have hdom : ∀ r : ℕ, axisConnectedCorrelator N L μ β O r ≤ axisConnectedCorrelator N L μ β O 0 := by
    intro r
    rw [hcorr_eq r, hcorr_eq 0]
    have h2M_pos : 0 < 2 * M := by omega
    have hmod : sliceConnectedCorrelator N L' β O' r =
        sliceConnectedCorrelator N L' β O' (r % (2 * M)) := by
      have haux : ∀ q : ℕ,
          sliceConnectedCorrelator N L' β O' (r % (2 * M) + (2 * M) * q) =
            sliceConnectedCorrelator N L' β O' (r % (2 * M)) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, ← Nat.add_assoc, ← heven',
            sliceConnectedCorrelator_add_period β O', heven']
          exact ih
      conv_lhs => rw [← Nat.mod_add_div r (2 * M)]
      exact haux (r / (2 * M))
    rw [hmod]
    have hlt : r % (2 * M) < 2 * M := Nat.mod_lt r h2M_pos
    by_cases hle : r % (2 * M) ≤ M
    · exact sliceConnectedCorrelator_unit_antitone heven' hM2 hβ hO'_zero hO'_gauge hO'_cont
        (Nat.zero_le _) hle
    · rw [← sliceConnectedCorrelator_reflect_period heven' β hO'_zero (τ := r % (2 * M)) (by omega)]
      exact sliceConnectedCorrelator_unit_antitone heven' hM2 hβ hO'_zero hO'_gauge hO'_cont
        (Nat.zero_le _) (by omega)
  exact ⟨hnn, hlc, hanti, hdom⟩

/-- Sum of `Re Tr(U_p) / N` over all plaquettes lying strictly inside the 3D hyperplane `x μ = r`
(orthogonal to axis `μ`). This observable is `O_h`-symmetric, `C`-even, locally `SU(N)` gauge-invariant,
and `S₄`-covariant across all four spacetime directions `μ : Fin 4`. -/
noncomputable def axisHyperplanePlaquetteSum {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (r : ZMod (L μ)) (U : GaugeConfig N L) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Site4D L => x μ = r),
    ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 ∧ q.1 ≠ μ ∧ q.2 ≠ μ },
      (plaquetteHolonomy U ⟨(x, q.1), q.2.1⟩).1.trace.re / (N : ℝ)

theorem continuous_axisHyperplanePlaquetteSum {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (r : ZMod (L μ)) :
    Continuous (axisHyperplanePlaquetteSum (N := N) (L := L) μ r) := by
  unfold axisHyperplanePlaquetteSum
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun q _ => ?_
  have htr : Continuous (fun U : GaugeConfig N L =>
      (plaquetteHolonomy U ⟨(x, q.1), q.2.1⟩).1.trace.re) := by
    have hp : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U ⟨(x, q.1), q.2.1⟩).1) :=
      continuous_subtype_val.comp (continuous_plaquetteHolonomy _)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hp
  exact htr.div_const (N : ℝ)

theorem axisHyperplanePlaquetteSum_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (μ : Fin 4) (r : ZMod (L μ)) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    axisHyperplanePlaquetteSum μ r (gaugeTransform g U) =
      axisHyperplanePlaquetteSum μ r U := by
  unfold axisHyperplanePlaquetteSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem isAxisZeroSliceObservable_axisHyperplanePlaquetteSum {N : ℕ} {L : Fin 4 → ℕ}
    [∀ ν, NeZero (L ν)] (μ : Fin 4) :
    IsAxisZeroSliceObservable μ (axisHyperplanePlaquetteSum (N := N) (L := L) μ 0) := by
  intro U₁ U₂ hagree
  unfold axisHyperplanePlaquetteSum
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun q _ => ?_
  have hx0 : x μ = 0 := (Finset.mem_filter.mp hx).2
  have hq1 : q.1.1 ≠ μ := q.2.2.1
  have hq2 : q.1.2 ≠ μ := q.2.2.2
  have hs1 : shiftSite x q.1.1 μ = 0 := by
    unfold shiftSite; rw [Function.update_of_ne (Ne.symm hq1)]; exact hx0
  have hs2 : shiftSite x q.1.2 μ = 0 := by
    unfold shiftSite; rw [Function.update_of_ne (Ne.symm hq2)]; exact hx0
  have hhol : plaquetteHolonomy U₁ ⟨(x, q.1), q.2.1⟩ = plaquetteHolonomy U₂ ⟨(x, q.1), q.2.1⟩ := by
    unfold plaquetteHolonomy
    rw [hagree x q.1.1 hx0 hq1, hagree (shiftSite x q.1.1) q.1.2 hs1 hq2,
      hagree (shiftSite x q.1.2) q.1.1 hs2 hq1, hagree x q.1.2 hx0 hq2]
  rw [hhol]

private theorem axisHyperplanePlaquetteSum_timeShift {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    axisHyperplanePlaquetteSum (0 : Fin 4) 0 (timeShiftConfig τ U) =
      axisHyperplanePlaquetteSum (0 : Fin 4) τ U := by
  unfold axisHyperplanePlaquetteSum
  refine Finset.sum_bij (fun x _ => timeShiftSite τ x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by simp [timeShiftSite, hx.2]⟩
  · intro x₁ _ x₂ _ h
    funext ν
    have hν := congrFun h ν
    unfold timeShiftSite at hν
    by_cases h0 : ν = 0
    · subst h0; simpa using hν
    · simpa [h0] using hν
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨timeShiftSite (-τ) y, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [timeShiftSite, hy.2]⟩
    · rw [timeShiftSite_add, add_neg_cancel, timeShiftSite_zero]
  · intro x _
    refine Finset.sum_congr rfl fun q _ => ?_
    have hhol : plaquetteHolonomy (timeShiftConfig τ U) ⟨(x, q.1), q.2.1⟩ =
        plaquetteHolonomy U ⟨(timeShiftSite τ x, q.1), q.2.1⟩ := by
      unfold plaquetteHolonomy
      rw [timeShiftConfig_apply, timeShiftConfig_apply, timeShiftConfig_apply, timeShiftConfig_apply,
        timeShiftSite_shiftSite, timeShiftSite_shiftSite]
    rw [hhol]

theorem axisHyperplanePlaquetteSum_pullPermute {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) (U' : GaugeConfig N (permuteDim σ L)) :
    axisHyperplanePlaquetteSum μ 0 (pullPermute N L σ U') =
      axisHyperplanePlaquetteSum (σ μ) 0 U' := by
  unfold axisHyperplanePlaquetteSum
  refine Finset.sum_bij (fun x _ => permuteSiteEquiv σ L x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change x (σ.symm (σ μ)) = 0
    rw [Equiv.symm_apply_apply]
    exact hx.2
  · intro x₁ _ x₂ _ h
    exact (permuteSiteEquiv σ L).injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨(permuteSiteEquiv σ L).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : permuteSiteEquiv σ L ((permuteSiteEquiv σ L).symm y) (σ μ) = 0 := by
      rw [Equiv.apply_symm_apply]; exact hy.2
    change ((permuteSiteEquiv σ L).symm y) (σ.symm (σ μ)) = 0 at h1
    rwa [Equiv.symm_apply_apply] at h1
  · intro x _
    let eQ : { q : Fin 4 × Fin 4 // q.1 < q.2 ∧ q.1 ≠ μ ∧ q.2 ≠ μ } ≃
        { q : Fin 4 × Fin 4 // q.1 < q.2 ∧ q.1 ≠ σ μ ∧ q.2 ≠ σ μ } :=
      { toFun := fun q =>
          let q' := permutePlaqPairFun σ ⟨q.1, q.2.1⟩
          ⟨q'.1, q'.2, by
            have h1 : σ q.1.1 ≠ σ μ := fun h => q.2.2.1 (σ.injective h)
            have h2 : σ q.1.2 ≠ σ μ := fun h => q.2.2.2 (σ.injective h)
            dsimp only [q', permutePlaqPairFun]
            rcases min_choice (σ q.1.1) (σ q.1.2) with hm | hm <;> rw [hm] <;> assumption,
            by
            have h1 : σ q.1.1 ≠ σ μ := fun h => q.2.2.1 (σ.injective h)
            have h2 : σ q.1.2 ≠ σ μ := fun h => q.2.2.2 (σ.injective h)
            dsimp only [q', permutePlaqPairFun]
            rcases max_choice (σ q.1.1) (σ q.1.2) with hm | hm <;> rw [hm] <;> assumption⟩
        invFun := fun q' =>
          let q := permutePlaqPairFun σ.symm ⟨q'.1, q'.2.1⟩
          ⟨q.1, q.2, by
            have h1 : σ.symm q'.1.1 ≠ μ := fun h =>
              q'.2.2.1 (by calc q'.1.1 = σ (σ.symm q'.1.1) := (σ.apply_symm_apply _).symm
                _ = σ μ := by rw [h])
            have h2 : σ.symm q'.1.2 ≠ μ := fun h =>
              q'.2.2.2 (by calc q'.1.2 = σ (σ.symm q'.1.2) := (σ.apply_symm_apply _).symm
                _ = σ μ := by rw [h])
            dsimp only [q, permutePlaqPairFun]
            rcases min_choice (σ.symm q'.1.1) (σ.symm q'.1.2) with hm | hm <;> rw [hm] <;> assumption,
            by
            have h1 : σ.symm q'.1.1 ≠ μ := fun h =>
              q'.2.2.1 (by calc q'.1.1 = σ (σ.symm q'.1.1) := (σ.apply_symm_apply _).symm
                _ = σ μ := by rw [h])
            have h2 : σ.symm q'.1.2 ≠ μ := fun h =>
              q'.2.2.2 (by calc q'.1.2 = σ (σ.symm q'.1.2) := (σ.apply_symm_apply _).symm
                _ = σ μ := by rw [h])
            dsimp only [q, permutePlaqPairFun]
            rcases max_choice (σ.symm q'.1.1) (σ.symm q'.1.2) with hm | hm <;> rw [hm] <;> assumption⟩
        left_inv := fun q => by
          rcases q with ⟨⟨a, b⟩, hlt, ha, hb⟩
          apply Subtype.ext
          change (min (σ.symm (min (σ a) (σ b))) (σ.symm (max (σ a) (σ b))),
                  max (σ.symm (min (σ a) (σ b))) (σ.symm (max (σ a) (σ b)))) = (a, b)
          have hne : σ a ≠ σ b := fun h => ne_of_lt hlt (σ.injective h)
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
              min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
              min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
        right_inv := fun q' => by
          rcases q' with ⟨⟨a, b⟩, hlt, ha, hb⟩
          apply Subtype.ext
          change (min (σ (min (σ.symm a) (σ.symm b))) (σ (max (σ.symm a) (σ.symm b))),
                  max (σ (min (σ.symm a) (σ.symm b))) (σ (max (σ.symm a) (σ.symm b)))) = (a, b)
          have hne : σ.symm a ≠ σ.symm b := fun h => ne_of_lt hlt (σ.symm.injective h)
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
              min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
              min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] }
    refine Fintype.sum_equiv eQ _ _ fun q => ?_
    congr 1
    exact re_trace_plaquetteHolonomy_pullPermute σ U' ⟨(x, q.1), q.2.1⟩

/-- **Exact 4D Hypercubic Axis-Isotropy of Hyperplane Plaquette Correlators**:
On a symmetric 4D periodic torus (`L ν = L₀` for all `ν : Fin 4`), the connected hyperplane-plaquette
correlator along any spatial direction `μ = 1, 2, 3` equals the temporal (`μ = 0`) connected
correlator identically for all `β : ℝ` and all separations `r : ℕ`. -/
theorem hypercubic_axisConnectedCorrelator_eq_temporal {N L₀ : ℕ} [NeZero L₀]
    (μ : Fin 4) (β : ℝ) (r : ℕ) :
    axisConnectedCorrelator N (fun _ => L₀) μ β
        (axisHyperplanePlaquetteSum μ 0) r =
      sliceConnectedCorrelator N (fun _ => L₀) β
        (axisHyperplanePlaquetteSum 0 0) r := by
  let L : Fin 4 → ℕ := fun _ => L₀
  let σ := Equiv.swap (0 : Fin 4) μ
  have hσμ : σ μ = 0 := Equiv.swap_apply_right 0 μ
  unfold axisConnectedCorrelator sliceConnectedCorrelator
  rw [← wilsonCovariance_pullPermute (L := L) σ β
    (axisHyperplanePlaquetteSum μ 0)
    (fun U => axisHyperplanePlaquetteSum μ 0 (axisShiftConfig μ (r : ZMod (L μ)) U))]
  have h1 : (fun U' : GaugeConfig N L =>
      axisHyperplanePlaquetteSum μ 0 (pullPermute N L σ U')) =
      axisHyperplanePlaquetteSum 0 0 := by
    funext U'
    have h := axisHyperplanePlaquetteSum_pullPermute (L := L) σ μ U'
    rw [hσμ] at h
    exact h
  have h2 : (fun U' : GaugeConfig N L =>
      axisHyperplanePlaquetteSum μ 0
        (axisShiftConfig μ (r : ZMod (L μ)) (pullPermute N L σ U'))) =
      fun U' => axisHyperplanePlaquetteSum 0 0 (timeShiftConfig (r : ZMod (L 0)) U') := by
    funext U'
    rw [← pullPermute_swap0_timeShiftConfig (L := L) μ r U']
    have h := axisHyperplanePlaquetteSum_pullPermute (L := L) σ μ
      (timeShiftConfig (r : ZMod (L 0)) U')
    rw [hσμ] at h
    exact h
  change wilsonCovariance N L β
    (fun U' => axisHyperplanePlaquetteSum μ 0 (pullPermute N L σ U'))
    (fun U' => axisHyperplanePlaquetteSum μ 0
      (axisShiftConfig μ (r : ZMod (L μ)) (pullPermute N L σ U'))) = _
  rw [h1, h2]
  unfold wilsonCovariance
  rw [wilsonExpectation_timeShiftConfig β (r : ZMod (L 0)) (axisHyperplanePlaquetteSum 0 0)]

/-- **Exact 4D-to-3D Susceptibility Identity and OS-Positivity Bounds**:
For any 4D periodic torus with even temporal extent `L 0 = 2 * M` (`2 ≤ M`) and `β ≥ 0`, let
`O(U) := axisHyperplanePlaquetteSum 0 0 U` and `S_tot(U) := ∑ r : ZMod (L 0), axisHyperplanePlaquetteSum 0 r U`.
Then the 4D temporal-summed susceptibility `χ_{4D} := Var_β(S_tot) / (2 * M)` satisfies:
1. Exact identity: `χ_{4D} = ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O r`.
2. OS positivity lower & upper bounds: `C_O(0) ≤ χ_{4D} ≤ (2 * M) * C_O(0)`.
3. Geometric susceptibility ceiling: if `∀ r < 2 * M, C_O(r) ≤ C_O(0) * q ^ r` with `0 ≤ q < 1`,
   then `χ_{4D} ≤ C_O(0) / (1 - q)`. -/
theorem hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds {N : ℕ}
    {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) :
    let O : GaugeConfig N L → ℝ := axisHyperplanePlaquetteSum 0 0
    let S_tot : GaugeConfig N L → ℝ := fun U => ∑ r : ZMod (L 0), axisHyperplanePlaquetteSum 0 r U
    let χ4D : ℝ := wilsonVariance N L β S_tot / (L 0 : ℝ)
    χ4D = ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O r ∧
    sliceConnectedCorrelator N L β O 0 ≤ χ4D ∧
    χ4D ≤ (2 * M : ℝ) * sliceConnectedCorrelator N L β O 0 ∧
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      (∀ r < 2 * M, sliceConnectedCorrelator N L β O r ≤
        sliceConnectedCorrelator N L β O 0 * q ^ r) →
      χ4D ≤ sliceConnectedCorrelator N L β O 0 / (1 - q)) := by
  intro O S_tot χ4D
  have hO_cont : Continuous O := continuous_axisHyperplanePlaquetteSum 0 0
  have hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U :=
    axisHyperplanePlaquetteSum_gaugeTransform 0 0
  have hO_zero : IsZeroSliceSpatialObservable O := by
    intro U₁ U₂ hagree
    exact isAxisZeroSliceObservable_axisHyperplanePlaquetteSum 0 U₁ U₂
      (fun x ν hx0 hν0 => hagree (x, ν) hν0 hx0)
  have hL0_pos : (0 : ℝ) < (L 0 : ℝ) := by
    have : 0 < L 0 := NeZero.pos (L 0)
    exact_mod_cast this
  have hS_eq : ∀ U : GaugeConfig N L,
      S_tot U = ∑ r : ZMod (L 0), O (timeShiftConfig r U) := by
    intro U
    dsimp only [S_tot, O]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (axisHyperplanePlaquetteSum_timeShift r U).symm
  have hE_sum : ∀ (s : Finset (ZMod (L 0))) (F : ZMod (L 0) → GaugeConfig N L → ℝ),
      (∀ i ∈ s, Continuous (F i)) →
      wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
        ∑ i ∈ s, wilsonExpectation N L β (F i) := by
    intro s F hFc
    classical
    induction s using Finset.induction_on with
    | empty => simp [wilsonExpectation]
    | insert a s ha ih =>
      have hsum_eq : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hsum_eq, wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
        (continuous_finsetSum _ fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]
  have hcov_shift : ∀ r₁ r₂ : ZMod (L 0),
      wilsonCovariance N L β (fun U => O (timeShiftConfig r₁ U))
          (fun U => O (timeShiftConfig r₂ U)) =
        wilsonCovariance N L β O (fun U => O (timeShiftConfig (r₂ - r₁) U)) := by
    intro r₁ r₂
    unfold wilsonCovariance
    rw [wilsonExpectation_timeShiftConfig β r₁ O,
      wilsonExpectation_timeShiftConfig β r₂ O,
      wilsonExpectation_timeShiftConfig β (r₂ - r₁) O]
    rw [← wilsonExpectation_timeShiftConfig β (-r₁)
      (fun U => (O (timeShiftConfig r₁ U) - wilsonExpectation N L β O) *
        (O (timeShiftConfig r₂ U) - wilsonExpectation N L β O))]
    apply congrArg (wilsonExpectation N L β)
    funext U
    rw [timeShiftConfig_add, timeShiftConfig_add]
    simp [sub_eq_add_neg, add_comm, timeShiftConfig_zero]
  have hE_S : wilsonExpectation N L β S_tot =
      ∑ r : ZMod (L 0), wilsonExpectation N L β (fun U => O (timeShiftConfig r U)) := by
    have hfun : S_tot = fun U => ∑ r : ZMod (L 0), O (timeShiftConfig r U) := funext hS_eq
    rw [hfun]
    exact hE_sum Finset.univ _ (fun r _ => hO_cont.comp (continuous_timeShiftConfig r))
  let dO : ZMod (L 0) → GaugeConfig N L → ℝ := fun r U =>
    O (timeShiftConfig r U) - wilsonExpectation N L β (fun V => O (timeShiftConfig r V))
  have hdO_cont : ∀ r : ZMod (L 0), Continuous (dO r) := fun r =>
    (hO_cont.comp (continuous_timeShiftConfig r)).sub continuous_const
  have hvar_sum : wilsonVariance N L β S_tot =
      ∑ r₁ : ZMod (L 0), ∑ r₂ : ZMod (L 0),
        wilsonCovariance N L β (fun U => O (timeShiftConfig r₁ U))
          (fun U => O (timeShiftConfig r₂ U)) := by
    unfold wilsonVariance wilsonCovariance
    have hdiff_eq : ∀ U : GaugeConfig N L,
        S_tot U - wilsonExpectation N L β S_tot = ∑ r : ZMod (L 0), dO r U := by
      intro U
      rw [hS_eq U, hE_S, Finset.sum_sub_distrib]
    have hsq_eq : (fun U => (S_tot U - wilsonExpectation N L β S_tot) ^ 2) =
        fun U => ∑ r₁ : ZMod (L 0), ∑ r₂ : ZMod (L 0), dO r₁ U * dO r₂ U := by
      funext U
      rw [sq, hdiff_eq U, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hsq_eq]
    rw [hE_sum Finset.univ (fun r₁ U => ∑ r₂ : ZMod (L 0), dO r₁ U * dO r₂ U)
      (fun r₁ _ => continuous_finsetSum _ fun r₂ _ => (hdO_cont r₁).mul (hdO_cont r₂))]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    exact hE_sum Finset.univ (fun r₂ U => dO r₁ U * dO r₂ U)
      (fun r₂ _ => (hdO_cont r₁).mul (hdO_cont r₂))
  have hchi_eq : χ4D = ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O r := by
    dsimp only [χ4D]
    rw [hvar_sum]
    have hinner : ∀ r₁ : ZMod (L 0),
        (∑ r₂ : ZMod (L 0),
          wilsonCovariance N L β (fun U => O (timeShiftConfig r₁ U))
            (fun U => O (timeShiftConfig r₂ U))) =
          ∑ r : ZMod (L 0),
            wilsonCovariance N L β O (fun U => O (timeShiftConfig r U)) := by
      intro r₁
      simp_rw [hcov_shift r₁]
      exact Fintype.sum_equiv (Equiv.subRight r₁) _ _ (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hL0_pos)]
    refine Finset.sum_bij (fun (r : ZMod (L 0)) _ => r.val) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_range, ← heven]
      exact ZMod.val_lt r
    · intro r₁ _ r₂ _ h
      exact ZMod.val_injective (L 0) h
    · intro n hn
      rw [Finset.mem_range, ← heven] at hn
      exact ⟨(n : ZMod (L 0)), Finset.mem_univ _, ZMod.val_natCast_of_lt hn⟩
    · intro r _
      unfold sliceConnectedCorrelator wilsonCovariance
      rw [ZMod.natCast_zmod_val, wilsonExpectation_timeShiftConfig β r O]
  have hC_nn : ∀ r : ℕ, 0 ≤ sliceConnectedCorrelator N L β O r :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO_zero hO_gauge hO_cont
  have hC_le0 : ∀ r : ℕ, sliceConnectedCorrelator N L β O r ≤
      sliceConnectedCorrelator N L β O 0 := by
    have hax := (axisConnectedCorrelator_nonneg_and_unit_logConvex (μ := 0) heven hM2 hβ
      (isAxisZeroSliceObservable_axisHyperplanePlaquetteSum 0) hO_gauge hO_cont).2.2.2
    intro r
    simpa [axisConnectedCorrelator_zero_eq_slice] using hax r
  have hlb : sliceConnectedCorrelator N L β O 0 ≤ χ4D := by
    rw [hchi_eq]
    have hmem : 0 ∈ Finset.range (2 * M) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (fun r _ => hC_nn r) hmem
  have hub : χ4D ≤ (2 * M : ℝ) * sliceConnectedCorrelator N L β O 0 := by
    rw [hchi_eq]
    calc ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O r
        ≤ ∑ _r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O 0 :=
          Finset.sum_le_sum fun r _ => hC_le0 r
      _ = (2 * M : ℝ) * sliceConnectedCorrelator N L β O 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  refine ⟨hchi_eq, hlb, hub, ?_⟩
  intro q hq0 hq1 hdec
  rw [hchi_eq]
  have h1mq_pos : 0 < 1 - q := by linarith
  have hgeom : ∑ r ∈ Finset.range (2 * M), q ^ r ≤ 1 / (1 - q) := by
    have hsum : (1 - q) * ∑ r ∈ Finset.range (2 * M), q ^ r = 1 - q ^ (2 * M) := by
      have h := mul_geom_sum q (2 * M)
      linarith
    have hqpow_nn : 0 ≤ q ^ (2 * M) := pow_nonneg hq0 (2 * M)
    rw [le_div_iff₀ h1mq_pos]
    linarith
  calc ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O r
      ≤ ∑ r ∈ Finset.range (2 * M), sliceConnectedCorrelator N L β O 0 * q ^ r :=
        Finset.sum_le_sum fun r hr => hdec r (Finset.mem_range.mp hr)
    _ = sliceConnectedCorrelator N L β O 0 * ∑ r ∈ Finset.range (2 * M), q ^ r := by
        rw [← Finset.mul_sum]
    _ ≤ sliceConnectedCorrelator N L β O 0 * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (hC_nn 0)
    _ = sliceConnectedCorrelator N L β O 0 / (1 - q) := by ring

/-! ## Section 3: Universal Multi-Link Casimir-Kernel Coercivity & Extensive IR Rung-`j` (`T_j O`) Bounds -/

private theorem wilsonExpectation_sub_p24 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U - g U) =
      wilsonExpectation N L β f - wilsonExpectation N L β g := by
  have hpt : (fun U => f U - g U) = fun U => f U + (-1 : ℝ) * g U := by funext U; ring
  have hneg : Continuous (fun U => (-1 : ℝ) * g U) := continuous_const.mul hg
  rw [hpt, wilsonExpectation_add β (f := f) (g := fun U => (-1 : ℝ) * g U) hf hneg,
    wilsonExpectation_const_mul β (-1 : ℝ) g]
  ring

private theorem wilsonExpectation_finset_sum_p24 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {ι : Type*} (s : Finset ι) (β : ℝ) (F : ι → GaugeConfig N L → ℝ)
    (hFc : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation N L β (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wilsonExpectation]
  | insert a s ha ih =>
    have hsum_eq : (fun U => ∑ i ∈ insert a s, F i U) =
        fun U => F a U + ∑ i ∈ s, F i U := by
      funext U; exact Finset.sum_insert ha
    rw [hsum_eq, wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
      (continuous_finsetSum _ fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]

private theorem continuous_actionFirstVar_p24 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ B U) := by
  unfold actionFirstVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

private theorem continuous_actionSecondVar_p24 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ B U) := by
  unfold actionSecondVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

/-- Exact vanishing of the universal `𝔰𝔲(N)` Dyson–Schwinger Casimir kernel expectation:
`⟨dsCasimirKernel β e₀⟩_{N, L, β} = 0` for all `N ≥ 1`, `β : ℝ`, `e₀ : Link4D L`. -/
theorem wilsonExpectation_dsCasimirKernel_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L) :
    wilsonExpectation N L β (dsCasimirKernel (N := N) (L := L) β e₀) = 0 := by
  unfold dsCasimirKernel
  rw [wilsonExpectation_finset_sum_p24 Finset.univ β
    (fun α U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
      actionSecondVar β e₀ (suGenerator N α) U)
    (fun α _ => ((continuous_actionFirstVar_p24 β e₀ (suGenerator N α)).pow 2).sub
      (continuous_actionSecondVar_p24 β e₀ (suGenerator N α)))]
  refine Finset.sum_eq_zero fun α _ => ?_
  have h1 : Continuous (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) :=
    (continuous_actionFirstVar_p24 β e₀ (suGenerator N α)).pow 2
  have h2 : Continuous (fun U => actionSecondVar β e₀ (suGenerator N α) U) :=
    continuous_actionSecondVar_p24 β e₀ (suGenerator N α)
  rw [wilsonExpectation_sub_p24 β (f := fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2)
    (g := fun U => actionSecondVar β e₀ (suGenerator N α) U) h1 h2]
  have hds := wilsonExpectation_sq_firstVar_eq_secondVar (N := N) (L := L) hL β e₀
    (B := suGenerator N α) (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α)
  linarith

/-- **Universal Single-Link Covariance Coercivity for Arbitrary Continuous Observables**:
For ANY continuous observable `F : GaugeConfig N L → ℝ` (no `C²` hypothesis required),
`(Cov_β(F, dsCasimirKernel β e₀))² / (288 (N² - 1) β²) ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`. -/
theorem linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (wilsonCovariance N L β F (dsCasimirKernel β e₀)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hcov_eq : wilsonCovariance N L β F (dsCasimirKernel β e₀) =
      wilsonExpectation N L β
        (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) := by
    unfold wilsonCovariance
    rw [wilsonExpectation_dsCasimirKernel_eq_zero hN1 hL β e₀]
    have hsplit1 : (fun U => (F U - wilsonExpectation N L β F) * (dsCasimirKernel β e₀ U - 0)) =
        fun U => F U * dsCasimirKernel β e₀ U -
          wilsonExpectation N L β F * dsCasimirKernel β e₀ U := by
      funext U; ring
    have hsplit2 : (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) =
        fun U => F U * dsCasimirKernel β e₀ U -
          linkGibbsUpdate e₀ β F U * dsCasimirKernel β e₀ U := by
      funext U; ring
    have hFc : Continuous (fun U => F U * dsCasimirKernel β e₀ U) :=
      hF.mul (continuous_dsCasimirKernel β e₀)
    have hCc : Continuous (fun U : GaugeConfig N L => wilsonExpectation N L β F * dsCasimirKernel β e₀ U) :=
      continuous_const.mul (continuous_dsCasimirKernel β e₀)
    have hUc : Continuous (fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e₀ U) :=
      (continuous_linkGibbsUpdate e₀ β hF).mul (continuous_dsCasimirKernel β e₀)
    rw [hsplit1, hsplit2,
      wilsonExpectation_sub_p24 β (f := fun U => F U * dsCasimirKernel β e₀ U)
        (g := fun U => wilsonExpectation N L β F * dsCasimirKernel β e₀ U) hFc hCc,
      wilsonExpectation_sub_p24 β (f := fun U => F U * dsCasimirKernel β e₀ U)
        (g := fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e₀ U) hFc hUc,
      wilsonExpectation_const_mul β (wilsonExpectation N L β F) (dsCasimirKernel β e₀),
      wilsonExpectation_dsCasimirKernel_eq_zero hN1 hL β e₀, mul_zero,
      wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero hN1 hL β e₀
        (continuous_linkGibbsUpdate e₀ β hF)
        (fun U V => linkGibbsUpdate_update_self e₀ β F U V)]
  rw [hcov_eq]
  exact linkGibbsUpdate_fluct_ge_dsCasimirKernel_inner_sq_div hN hL hβ e₀ hF

/-- `dsCasimirKernel β e₁` is independent of `U e₀` whenever `sharedIncidentPlaquettes e₀ e₁ = ∅`. -/
theorem dsCasimirKernel_update_eq_of_sharedIncidentPlaquettes_empty
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {e₀ e₁ : Link4D L}
    (hdisj : sharedIncidentPlaquettes e₀ e₁ = ∅)
    (U : GaugeConfig N L) (V : SUN N) :
    dsCasimirKernel β e₁ (Function.update U e₀ V) = dsCasimirKernel β e₁ U := by
  have hroot : ∀ p ∈ incidentPlaquettes e₁,
      rootedIncidentHolonomy (Function.update U e₀ V) e₁ p =
        rootedIncidentHolonomy U e₁ p := by
    intro p hp
    have hnot : e₀ ∉ boundaryFinset p := by
      intro hmem
      have hsh : p ∈ sharedIncidentPlaquettes e₀ e₁ := by
        unfold sharedIncidentPlaquettes incidentPlaquettes at hp ⊢
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩, hp.2⟩
      rw [hdisj] at hsh
      exact Finset.notMem_empty p hsh
    have hupd_ne : ∀ e ∈ boundaryFinset p, Function.update U e₀ V e = U e := by
      intro e he
      have hne : e ≠ e₀ := fun heq => hnot (heq ▸ he)
      exact Function.update_of_ne hne V U
    have h1 : (p.1.1, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have h2 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have h3 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    have h4 : (p.1.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    unfold rootedIncidentHolonomy
    split_ifs <;> rw [hupd_ne _ h1, hupd_ne _ h2, hupd_ne _ h3, hupd_ne _ h4]
  unfold dsCasimirKernel actionFirstVar actionSecondVar
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsum1 :
      (∑ p ∈ incidentPlaquettes e₁,
        (suGenerator N α * (rootedIncidentHolonomy (Function.update U e₀ V) e₁ p).1).trace.im) =
      (∑ p ∈ incidentPlaquettes e₁,
        (suGenerator N α * (rootedIncidentHolonomy U e₁ p).1).trace.im) :=
    Finset.sum_congr rfl fun p hp => by rw [hroot p hp]
  have hsum2 :
      (∑ p ∈ incidentPlaquettes e₁,
        ((suGenerator N α) ^ 2 * (rootedIncidentHolonomy (Function.update U e₀ V) e₁ p).1).trace.re) =
      (∑ p ∈ incidentPlaquettes e₁,
        ((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₁ p).1).trace.re) :=
    Finset.sum_congr rfl fun p hp => by rw [hroot p hp]
  rw [hsum1, hsum2]

/-- **Universal Multi-Link Casimir-Kernel Coercivity for Arbitrary Continuous Observables**:
For ANY continuous observable `F : GaugeConfig N L → ℝ` (including time-evolved IR states `T_j O`
at any rung `j ≥ 1`) and ANY pairwise plaquette-disjoint list `es : List (Link4D L)`,
`∑_{e ∈ es} (Cov_β(F, dsCasimirKernel β e))² / (288 (N² - 1) β²) ≤ pastLinkGibbsFluctSum N L es β F`. -/
theorem pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β)
    (es : List (Link4D L))
    (hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅)
    (hnd : es.Nodup)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (es.map (fun e =>
      (wilsonCovariance N L β F (dsCasimirKernel β e)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum ≤
      pastLinkGibbsFluctSum N L es β F := by
  have hN1 : 1 ≤ N := by omega
  induction es generalizing F with
  | nil =>
    simp [pastLinkGibbsFluctSum]
  | cons e₀ rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨he₀_not_mem, hnd_rest⟩
    have hdisj_rest : ∀ e₁ ∈ rest, ∀ e₂ ∈ rest, e₁ ≠ e₂ →
        sharedIncidentPlaquettes e₁ e₂ = ∅ :=
      fun e₁ h1 e₂ h2 hne =>
        hdisj e₁ (List.mem_cons_of_mem e₀ h1) e₂ (List.mem_cons_of_mem e₀ h2) hne
    have hhead : (wilsonCovariance N L β F (dsCasimirKernel β e₀)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
        wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) :=
      linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div hN hL hβ e₀ hF
    have htail_ih := ih hdisj_rest hnd_rest (continuous_linkGibbsUpdate e₀ β hF)
    have hcov_pres : ∀ e ∈ rest,
        wilsonCovariance N L β (linkGibbsUpdate e₀ β F) (dsCasimirKernel β e) =
          wilsonCovariance N L β F (dsCasimirKernel β e) := by
      intro e he
      have hne : e₀ ≠ e := fun h => he₀_not_mem (h ▸ he)
      have hsh : sharedIncidentPlaquettes e₀ e = ∅ :=
        hdisj e₀ List.mem_cons_self e (List.mem_cons_of_mem e₀ he) hne
      unfold wilsonCovariance
      rw [wilsonExpectation_dsCasimirKernel_eq_zero hN1 hL β e]
      have hL1 : (fun U => (linkGibbsUpdate e₀ β F U - wilsonExpectation N L β (linkGibbsUpdate e₀ β F)) *
            (dsCasimirKernel β e U - 0)) =
          fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e U -
            wilsonExpectation N L β (linkGibbsUpdate e₀ β F) * dsCasimirKernel β e U := by
        funext U; ring
      have hR1 : (fun U => (F U - wilsonExpectation N L β F) * (dsCasimirKernel β e U - 0)) =
          fun U => F U * dsCasimirKernel β e U -
            wilsonExpectation N L β F * dsCasimirKernel β e U := by
        funext U; ring
      have hUc : Continuous (fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e U) :=
        (continuous_linkGibbsUpdate e₀ β hF).mul (continuous_dsCasimirKernel β e)
      have hC1 : Continuous (fun U : GaugeConfig N L => wilsonExpectation N L β (linkGibbsUpdate e₀ β F) * dsCasimirKernel β e U) :=
        continuous_const.mul (continuous_dsCasimirKernel β e)
      have hFc : Continuous (fun U : GaugeConfig N L => F U * dsCasimirKernel β e U) :=
        hF.mul (continuous_dsCasimirKernel β e)
      have hC2 : Continuous (fun U : GaugeConfig N L => wilsonExpectation N L β F * dsCasimirKernel β e U) :=
        continuous_const.mul (continuous_dsCasimirKernel β e)
      rw [hL1, hR1,
        wilsonExpectation_sub_p24 β (f := fun U => linkGibbsUpdate e₀ β F U * dsCasimirKernel β e U)
          (g := fun U => wilsonExpectation N L β (linkGibbsUpdate e₀ β F) * dsCasimirKernel β e U) hUc hC1,
        wilsonExpectation_sub_p24 β (f := fun U => F U * dsCasimirKernel β e U)
          (g := fun U => wilsonExpectation N L β F * dsCasimirKernel β e U) hFc hC2,
        wilsonExpectation_const_mul β _ (dsCasimirKernel β e),
        wilsonExpectation_const_mul β _ (dsCasimirKernel β e),
        wilsonExpectation_dsCasimirKernel_eq_zero hN1 hL β e, mul_zero, mul_zero, sub_zero, sub_zero]
      exact wilsonExpectation_linkGibbsUpdate_mul e₀ β hF (continuous_dsCasimirKernel β e)
        (fun U V => dsCasimirKernel_update_eq_of_sharedIncidentPlaquettes_empty β hsh U V)
    have hmap_eq : rest.map (fun e =>
        (wilsonCovariance N L β (linkGibbsUpdate e₀ β F) (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
        rest.map (fun e =>
          (wilsonCovariance N L β F (dsCasimirKernel β e)) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
      refine List.map_congr_left fun e he => ?_
      rw [hcov_pres e he]
    rw [hmap_eq] at htail_ih
    simp only [List.map_cons, List.sum_cons, pastLinkGibbsFluctSum]
    linarith

/-- **Time-Evolved IR Rung-`j` Fluctuation Lower Bound via Universal Casimir Kernel**:
For any continuous observable `h` measurable on `IsPastFoldedLink M k`, any rung `j < ℓ`
(`k + ℓ ≤ M`, `L 0 = 2 * M`), and any pairwise plaquette-disjoint list `es` of links in
`IsPastFoldedLink M (k + j)`, the rung-`j` conditional-transfer loss
`Δ_j = ⟨(T_j h - T_{j+1} h)²⟩_β` obeys:
`∑_{e ∈ es} (Cov_β(T_j h, dsCasimirKernel β e))² / (288 (N² - 1) β²) ≤ Δ_j`. -/
theorem blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {M k ℓ : ℕ} (heven : L 0 = 2 * M) (hkℓ : k + ℓ ≤ M)
    {β : ℝ} (hβ : 0 < β)
    {h : GaugeConfig N L → ℝ} (hh_cont : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M k e → U₁ e = U₂ e) → h U₁ = h U₂)
    {j : ℕ} (hj : j < ℓ)
    (es : List (Link4D L))
    (hes_past : ∀ e ∈ es, IsPastFoldedLink M (k + j) e)
    (hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅)
    (hnd : es.Nodup) :
    let T : ℕ → GaugeConfig N L → ℝ := fun r => blockFoldedTransfer M k β r h
    (es.map (fun e =>
      (wilsonCovariance N L β (T j) (dsCasimirKernel β e)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum ≤
      wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) := by
  intro T
  have hT_cont : Continuous (T j) := by
    dsimp only [T]
    clear hj hes_past hdisj hnd
    induction j with
    | zero => exact hh_cont
    | succ r ih => exact continuous_foldedTransfer M (k + r) β ih
  have hfluct_le : pastLinkGibbsFluctSum N L es β (T j) ≤
      wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) := by
    have hiter := (blockFoldedTransfer_iterated_rungLoss_product heven hkℓ β hh_cont hh_past
      (fun r => if r = j then es else [])
      (fun r _ e he => by
        by_cases hr : r = j
        · subst hr; simpa using hes_past e (by simpa using he)
        · simp [hr] at he)).2.1 j hj
    simpa using hiter
  exact le_trans
    (pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hL hβ es hdisj hnd hT_cont)
    hfluct_le

/-- 4D lattice site translation `x ↦ x + z`. -/
def siteTranslate {L : Fin 4 → ℕ} (z x : Site4D L) : Site4D L :=
  fun μ => x μ + z μ

/-- 4D lattice link translation `(x, μ) ↦ (x + z, μ)`. -/
def linkTranslateEquiv (L : Fin 4 → ℕ) (z : Site4D L) : Link4D L ≃ Link4D L where
  toFun e := (siteTranslate z e.1, e.2)
  invFun e := (siteTranslate (-z) e.1, e.2)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    ext1
    · funext ν; simp [siteTranslate]
    · rfl
  right_inv e := by
    rcases e with ⟨x, μ⟩
    ext1
    · funext ν; simp [siteTranslate]
    · rfl

/-- 4D lattice plaquette translation `p ↦ p + z`. -/
def plaquetteTranslateEquiv (L : Fin 4 → ℕ) (z : Site4D L) :
    Plaquette4D L ≃ Plaquette4D L where
  toFun p := ⟨(siteTranslate z p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(siteTranslate (-z) p.1.1, p.1.2), p.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, q⟩, h⟩
    ext1
    refine Prod.ext ?_ rfl
    funext ν; simp [siteTranslate]
  right_inv p := by
    rcases p with ⟨⟨x, q⟩, h⟩
    ext1
    refine Prod.ext ?_ rfl
    funext ν; simp [siteTranslate]

/-- Pullback of a gauge configuration under 4D lattice translation by `z : Site4D L`. -/
noncomputable def configTranslate {N : ℕ} {L : Fin 4 → ℕ} (z : Site4D L) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (linkTranslateEquiv L z).symm

theorem configTranslate_apply {N : ℕ} {L : Fin 4 → ℕ} (z : Site4D L)
    (U : GaugeConfig N L) (x : Site4D L) (μ : Fin 4) :
    configTranslate z U (x, μ) = U (siteTranslate z x, μ) := by
  simp only [configTranslate, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, linkTranslateEquiv, Equiv.coe_fn_mk, eqRec_eq_cast, cast_eq]

private theorem shiftSite_siteTranslate {L : Fin 4 → ℕ} (z x : Site4D L) (ρ : Fin 4) :
    shiftSite (siteTranslate z x) ρ = siteTranslate z (shiftSite x ρ) := by
  funext ν
  unfold shiftSite siteTranslate
  by_cases h : ν = ρ
  · subst h
    rw [Function.update_self, Function.update_self]
    ring
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem plaquetteHolonomy_configTranslate {N : ℕ} {L : Fin 4 → ℕ} (z : Site4D L)
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (configTranslate z U) p =
      plaquetteHolonomy U (plaquetteTranslateEquiv L z p) := by
  unfold plaquetteHolonomy
  rw [configTranslate_apply, configTranslate_apply, configTranslate_apply, configTranslate_apply]
  change U (siteTranslate z p.1.1, p.1.2.1) *
      U (siteTranslate z (shiftSite p.1.1 p.1.2.1), p.1.2.2) *
      (U (siteTranslate z (shiftSite p.1.1 p.1.2.2), p.1.2.1))⁻¹ *
      (U (siteTranslate z p.1.1, p.1.2.2))⁻¹ =
    U (siteTranslate z p.1.1, p.1.2.1) *
      U (shiftSite (siteTranslate z p.1.1) p.1.2.1, p.1.2.2) *
      (U (shiftSite (siteTranslate z p.1.1) p.1.2.2, p.1.2.1))⁻¹ *
      (U (siteTranslate z p.1.1, p.1.2.2))⁻¹
  rw [shiftSite_siteTranslate, shiftSite_siteTranslate]

theorem wilsonAction_configTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (configTranslate z U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_configTranslate]
  exact Fintype.sum_equiv (plaquetteTranslateEquiv L z) _ _ (fun _ => rfl)

theorem wilsonExpectation_configTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => f (configTranslate z U)) =
      wilsonExpectation N L β f := by
  have hmp : MeasurePreserving (configTranslate (N := N) z) (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) (linkTranslateEquiv L z).symm
  have hboltz : ∀ U : GaugeConfig N L,
      boltzmannWeight β (configTranslate z U) = boltzmannWeight β U := fun U => by
    unfold boltzmannWeight; rw [wilsonAction_configTranslate]
  unfold wilsonExpectation
  congr 1
  have hfun : (fun U : GaugeConfig N L => f (configTranslate z U) * boltzmannWeight β U) =
      fun U => (fun W => f W * boltzmannWeight β W) (configTranslate z U) := by
    funext U; simp only [hboltz]
  rw [hfun]
  exact hmp.integral_comp' (fun W => f W * boltzmannWeight β W)

theorem wilsonCovariance_configTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (β : ℝ) (f g : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun U => f (configTranslate z U)) (fun U => g (configTranslate z U)) =
      wilsonCovariance N L β f g := by
  unfold wilsonCovariance
  rw [wilsonExpectation_configTranslate z β f, wilsonExpectation_configTranslate z β g]
  exact wilsonExpectation_configTranslate z β
    (fun U => (f U - wilsonExpectation N L β f) * (g U - wilsonExpectation N L β g))

private theorem siteTranslate_inj {L : Fin 4 → ℕ} (z : Site4D L) :
    Function.Injective (siteTranslate z) := by
  intro a b h
  funext ν
  have hν := congrFun h ν
  simpa [siteTranslate] using hν

private theorem dsCasimirKernel_configTranslate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (z : Site4D L) (β : ℝ) (e₀ : Link4D L) (U : GaugeConfig N L) :
    dsCasimirKernel β e₀ (configTranslate z U) =
      dsCasimirKernel β (linkTranslateEquiv L z e₀) U := by
  have hmem_iff : ∀ p : Plaquette4D L,
      p ∈ incidentPlaquettes e₀ ↔
        plaquetteTranslateEquiv L z p ∈ incidentPlaquettes (linkTranslateEquiv L z e₀) := by
    intro p
    unfold incidentPlaquettes boundaryFinset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha]
      fin_cases a <;>
        simp [plaquetteBoundaryLinks, plaquetteTranslateEquiv, linkTranslateEquiv,
          shiftSite_siteTranslate]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply (linkTranslateEquiv L z).injective
      rw [← ha]
      fin_cases a <;>
        simp [plaquetteBoundaryLinks, plaquetteTranslateEquiv, linkTranslateEquiv,
          shiftSite_siteTranslate]
  have hroot : ∀ p : Plaquette4D L,
      rootedIncidentHolonomy (configTranslate z U) e₀ p =
        rootedIncidentHolonomy U (linkTranslateEquiv L z e₀) (plaquetteTranslateEquiv L z p) := by
    intro p
    have hlink_inj : ∀ a b : Link4D L,
        linkTranslateEquiv L z a = linkTranslateEquiv L z b ↔ a = b :=
      fun _ _ => (linkTranslateEquiv L z).injective.eq_iff
    have h1 : (e₀ = (p.1.1, p.1.2.1)) ↔
        (linkTranslateEquiv L z e₀ = ((plaquetteTranslateEquiv L z p).1.1,
          (plaquetteTranslateEquiv L z p).1.2.1)) := by
      simpa [linkTranslateEquiv, plaquetteTranslateEquiv] using (hlink_inj e₀ (p.1.1, p.1.2.1)).symm
    have h2 : (e₀ = (shiftSite p.1.1 p.1.2.1, p.1.2.2)) ↔
        (linkTranslateEquiv L z e₀ = (shiftSite (plaquetteTranslateEquiv L z p).1.1
          (plaquetteTranslateEquiv L z p).1.2.1,
          (plaquetteTranslateEquiv L z p).1.2.2)) := by
      simpa [linkTranslateEquiv, plaquetteTranslateEquiv, shiftSite_siteTranslate] using
        (hlink_inj e₀ (shiftSite p.1.1 p.1.2.1, p.1.2.2)).symm
    have h3 : (e₀ = (shiftSite p.1.1 p.1.2.2, p.1.2.1)) ↔
        (linkTranslateEquiv L z e₀ = (shiftSite (plaquetteTranslateEquiv L z p).1.1
          (plaquetteTranslateEquiv L z p).1.2.2,
          (plaquetteTranslateEquiv L z p).1.2.1)) := by
      simpa [linkTranslateEquiv, plaquetteTranslateEquiv, shiftSite_siteTranslate] using
        (hlink_inj e₀ (shiftSite p.1.1 p.1.2.2, p.1.2.1)).symm
    unfold rootedIncidentHolonomy
    simp only [h1, h2, h3]
    split_ifs <;>
      simp only [plaquetteTranslateEquiv, Equiv.coe_fn_mk, configTranslate_apply,
        shiftSite_siteTranslate]
  unfold dsCasimirKernel actionFirstVar actionSecondVar
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsum1 :
      (∑ p ∈ incidentPlaquettes e₀,
        (suGenerator N α * (rootedIncidentHolonomy (configTranslate z U) e₀ p).1).trace.im) =
      (∑ p' ∈ incidentPlaquettes (linkTranslateEquiv L z e₀),
        (suGenerator N α * (rootedIncidentHolonomy U (linkTranslateEquiv L z e₀) p').1).trace.im) := by
    refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L z p)
      (fun p hp => (hmem_iff p).mp hp)
      (fun p₁ _ p₂ _ h => (plaquetteTranslateEquiv L z).injective h)
      (fun p' hp' => ⟨(plaquetteTranslateEquiv L z).symm p',
        (hmem_iff _).mpr (by simpa using hp'), Equiv.apply_symm_apply _ p'⟩)
      (fun p _ => by rw [hroot p])
  have hsum2 :
      (∑ p ∈ incidentPlaquettes e₀,
        ((suGenerator N α) ^ 2 * (rootedIncidentHolonomy (configTranslate z U) e₀ p).1).trace.re) =
      (∑ p' ∈ incidentPlaquettes (linkTranslateEquiv L z e₀),
        ((suGenerator N α) ^ 2 *
          (rootedIncidentHolonomy U (linkTranslateEquiv L z e₀) p').1).trace.re) := by
    refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L z p)
      (fun p hp => (hmem_iff p).mp hp)
      (fun p₁ _ p₂ _ h => (plaquetteTranslateEquiv L z).injective h)
      (fun p' hp' => ⟨(plaquetteTranslateEquiv L z).symm p',
        (hmem_iff _).mpr (by simpa using hp'), Equiv.apply_symm_apply _ p'⟩)
      (fun p _ => by rw [hroot p])
  rw [hsum1, hsum2]

/-- Purely spatial translation (`z 0 = 0`) commutes with `foldedTransfer M k β`. -/
theorem foldedTransfer_configTranslate_spatial {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) {z : Site4D L} (hz0 : z 0 = 0)
    (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    foldedTransfer M k β (fun V => F (configTranslate z V)) U =
      foldedTransfer M k β F (configTranslate z U) := by
  have hpast_iff : ∀ e : Link4D L,
      IsPastFoldedLink M k (linkTranslateEquiv L z e) ↔ IsPastFoldedLink M k e := by
    intro ⟨x, μ⟩
    unfold IsPastFoldedLink linkTranslateEquiv
    simp only [Equiv.coe_fn_mk, siteTranslate, hz0, add_zero]
  have hpastPlaq_iff : ∀ p : Plaquette4D L,
      IsPastPlaquette M k (plaquetteTranslateEquiv L z p) ↔ IsPastPlaquette M k p := by
    intro p
    unfold IsPastPlaquette plaquetteTranslateEquiv
    simp only [Equiv.coe_fn_mk, siteTranslate, hz0, add_zero]
  have hrungPlaq_iff : ∀ p : Plaquette4D L,
      IsRungPlaquette M k (plaquetteTranslateEquiv L z p) ↔ IsRungPlaquette M k p := by
    intro p
    unfold IsRungPlaquette plaquetteTranslateEquiv
    simp only [Equiv.coe_fn_mk, siteTranslate, hz0, add_zero]
  have hactPast : ∀ V : GaugeConfig N L,
      actionPast M k β (configTranslate z V) = actionPast M k β V := by
    intro V
    unfold actionPast
    apply congrArg (β * ·)
    refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L z p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (hpastPlaq_iff p).mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      exact (plaquetteTranslateEquiv L z).injective h
    · intro p' hp'
      rw [Finset.mem_filter] at hp'
      refine ⟨(plaquetteTranslateEquiv L z).symm p', ?_, Equiv.apply_symm_apply _ p'⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hpastPlaq_iff _).mp (by simpa using hp'.2)⟩
    · intro p _
      rw [plaquetteHolonomy_configTranslate]
  have hactRung : ∀ V : GaugeConfig N L,
      actionRung M k β (configTranslate z V) = actionRung M k β V := by
    intro V
    unfold actionRung
    apply congrArg (β * ·)
    refine Finset.sum_bij (fun p _ => plaquetteTranslateEquiv L z p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (hrungPlaq_iff p).mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      exact (plaquetteTranslateEquiv L z).injective h
    · intro p' hp'
      rw [Finset.mem_filter] at hp'
      refine ⟨(plaquetteTranslateEquiv L z).symm p', ?_, Equiv.apply_symm_apply _ p'⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hrungPlaq_iff _).mp (by simpa using hp'.2)⟩
    · intro p _
      rw [plaquetteHolonomy_configTranslate]
  let ePast : PastSub M k L ≃ PastSub M k L :=
    Equiv.subtypeEquiv (linkTranslateEquiv L z) (fun e => (hpast_iff e).symm)
  let Φ : (PastSub M k L → SUN N) ≃ᵐ (PastSub M k L → SUN N) :=
    MeasurableEquiv.piCongrLeft (fun _ => SUN N) ePast.symm
  have hmp : MeasurePreserving Φ (pastHaar M k N L) (pastHaar M k N L) :=
    measurePreserving_piCongrLeft (fun _ => sunHaar N) ePast.symm
  have hmerge_past : ∀ (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N)
      (e : Link4D L) (he : IsPastFoldedLink M k e),
      mergeFoldedCfg uP uC e = uP ⟨e, he⟩ := by
    intro uP uC e he
    have h1 := congrFun (congrArg Prod.fst ((foldedSplitEquiv M k N L).apply_symm_apply (uP, uC))) ⟨e, he⟩
    exact h1
  have hmerge_comp : ∀ (uP : PastSub M k L → SUN N) (uC : CompSub M k L → SUN N)
      (e : Link4D L) (he : ¬IsPastFoldedLink M k e),
      mergeFoldedCfg uP uC e = uC ⟨e, he⟩ := by
    intro uP uC e he
    have h1 := congrFun (congrArg Prod.snd ((foldedSplitEquiv M k N L).apply_symm_apply (uP, uC))) ⟨e, he⟩
    exact h1
  have hpastOnly : ∀ uP : PastSub M k L → SUN N,
      pastOnlyCfg (Φ uP) = configTranslate z (pastOnlyCfg uP) := by
    intro uP
    funext ⟨x, μ⟩
    rw [configTranslate_apply]
    by_cases hp : IsPastFoldedLink M k (x, μ)
    · have hp' : IsPastFoldedLink M k (siteTranslate z x, μ) := (hpast_iff (x, μ)).mpr hp
      change mergeFoldedCfg (Φ uP) (fun _ => 1) (x, μ) =
        mergeFoldedCfg uP (fun _ => 1) (siteTranslate z x, μ)
      rw [hmerge_past _ _ _ hp, hmerge_past _ _ _ hp']
      simp only [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.symm_symm,
        eqRec_eq_cast, cast_eq]
      rfl
    · have hp' : ¬IsPastFoldedLink M k (siteTranslate z x, μ) := fun h => hp ((hpast_iff (x, μ)).mp h)
      change mergeFoldedCfg (Φ uP) (fun _ => 1) (x, μ) =
        mergeFoldedCfg uP (fun _ => 1) (siteTranslate z x, μ)
      rw [hmerge_comp _ _ _ hp, hmerge_comp _ _ _ hp']
  have hmerge : ∀ uP : PastSub M k L → SUN N,
      mergeFoldedCfg (Φ uP) (extractCompCfg (configTranslate z U)) =
        configTranslate z (mergeFoldedCfg uP (extractCompCfg U)) := by
    intro uP
    funext ⟨x, μ⟩
    rw [configTranslate_apply]
    by_cases hp : IsPastFoldedLink M k (x, μ)
    · have hp' : IsPastFoldedLink M k (siteTranslate z x, μ) := (hpast_iff (x, μ)).mpr hp
      rw [hmerge_past _ _ _ hp, hmerge_past _ _ _ hp']
      simp only [Φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Equiv.symm_symm,
        eqRec_eq_cast, cast_eq]
      rfl
    · have hp' : ¬IsPastFoldedLink M k (siteTranslate z x, μ) := fun h => hp ((hpast_iff (x, μ)).mp h)
      rw [hmerge_comp _ _ _ hp, hmerge_comp _ _ _ hp']
      exact configTranslate_apply z U x μ
  have hrung : ∀ uP : PastSub M k L → SUN N,
      rungKernel M k β (Φ uP) (extractCompCfg (configTranslate z U)) =
        rungKernel M k β uP (extractCompCfg U) := by
    intro uP
    unfold rungKernel
    rw [hpastOnly uP, hmerge uP, hactPast, hactRung]
  unfold foldedTransfer rungDenom
  have hnum_fun : (fun uP => F (configTranslate z (pastOnlyCfg uP)) *
        rungKernel M k β uP (extractCompCfg U)) =
      fun uP => (fun vP => F (pastOnlyCfg vP) *
        rungKernel M k β vP (extractCompCfg (configTranslate z U))) (Φ uP) := by
    funext uP
    dsimp only
    rw [hpastOnly uP, hrung uP]
  have hden_fun : (fun uP => rungKernel M k β uP (extractCompCfg U)) =
      fun uP => (fun vP => rungKernel M k β vP (extractCompCfg (configTranslate z U))) (Φ uP) := by
    funext uP
    exact (hrung uP).symm
  rw [hnum_fun, hden_fun,
    hmp.integral_comp' (fun vP =>
      F (pastOnlyCfg vP) * rungKernel M k β vP (extractCompCfg (configTranslate z U))),
    hmp.integral_comp' (fun vP =>
      rungKernel M k β vP (extractCompCfg (configTranslate z U)))]

/-- Purely spatial translation (`z 0 = 0`) commutes with `blockFoldedTransfer M k β j`. -/
theorem blockFoldedTransfer_configTranslate_spatial {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k j : ℕ) (β : ℝ) {z : Site4D L} (hz0 : z 0 = 0)
    (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockFoldedTransfer M k β j (fun V => F (configTranslate z V)) U =
      blockFoldedTransfer M k β j F (configTranslate z U) := by
  induction j generalizing U with
  | zero => rfl
  | succ r ih =>
    simp only [blockFoldedTransfer]
    have hfun : blockFoldedTransfer M k β r (fun V => F (configTranslate z V)) =
        fun V => blockFoldedTransfer M k β r F (configTranslate z V) := funext ih
    rw [hfun]
    exact foldedTransfer_configTranslate_spatial M (k + r) β hz0 _ U

/-- **Extensive `1 / V₃`-Free IR Rung-`j` Coercivity for Spatially Translation-Invariant Observables**:
For any continuous observable `h` measurable on `IsPastFoldedLink M 0` and invariant under purely
spatial translations (`z 0 = 0`), any rung `j < M` (`L 0 = 2 * M`, `2 ≤ L μ`), letting
`e_j := (fun μ => if h : μ = 0 then h ▸ (j : ZMod (L 0)) else 0, 2)` be the base spatial link at time `j`,
the explicit pairwise plaquette-disjoint spatial boundary sublattice of size `≥ (L 1 * L 2 * L 3) / 9`
gives the `1 / V₃`-free lower bound on the rung-`j` conditional-transfer loss
`Δ_j = ⟨(T_j h - T_{j+1} h)²⟩_β`:
`((L 1 * L 2 * L 3 : ℝ) / 9) * ((Cov_β(T_j h, dsCasimirKernel β e_j))² / (288 (N² - 1) β²)) ≤ Δ_j`. -/
theorem blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {M : ℕ} (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 < β)
    {h : GaugeConfig N L → ℝ} (hh_cont : Continuous h)
    (hh_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → h U₁ = h U₂)
    (hh_sp : ∀ (z : Site4D L), z 0 = 0 → ∀ U : GaugeConfig N L, h (configTranslate z U) = h U)
    {j : ℕ} (hj : j < M) :
    let T : ℕ → GaugeConfig N L → ℝ := fun r => blockFoldedTransfer M 0 β r h
    let e_j : Link4D L := (fun μ => if hμ : μ = 0 then hμ ▸ (j : ZMod (L 0)) else 0, 2)
    ((L 1 * L 2 * L 3 : ℝ) / 9) *
        ((wilsonCovariance N L β (T j) (dsCasimirKernel β e_j)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      wilsonExpectation N L β (fun U => (T j U - T (j + 1) U) ^ 2) := by
  intro T e_j
  let n1 : ℕ := L 1 / 2
  let n2 : ℕ := L 2
  let n3 : ℕ := L 3 / 2
  let siteOf : Fin n1 × Fin n2 × Fin n3 → Site4D L := fun ⟨a, b, c⟩ μ =>
    match μ with
    | ⟨0, _⟩ => (j : ZMod (L 0))
    | ⟨1, _⟩ => ((2 * a.1 : ℕ) : ZMod (L 1))
    | ⟨2, _⟩ => ((b.1 : ℕ) : ZMod (L 2))
    | ⟨3, _⟩ => ((2 * c.1 : ℕ) : ZMod (L 3))
  let linkOf : Fin n1 × Fin n2 × Fin n3 → Link4D L := fun idx => (siteOf idx, 2)
  let idxList : List (Fin n1 × Fin n2 × Fin n3) := (Finset.univ : Finset (Fin n1 × Fin n2 × Fin n3)).toList
  let es : List (Link4D L) := idxList.map linkOf
  have hlinkOf_inj : Function.Injective linkOf := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq
    have hs := congrArg Prod.fst heq
    have h1 := congrFun hs 1
    have h2 := congrFun hs 2
    have h3 := congrFun hs 3
    have ha : a₁ = a₂ := by
      apply Fin.ext
      have h1v := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1v
      omega
    have hb : b₁ = b₂ := by
      apply Fin.ext
      have h2v := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt b₁.2, ZMod.val_natCast_of_lt b₂.2] at h2v
      exact h2v
    have hc : c₁ = c₂ := by
      apply Fin.ext
      have h3v := congrArg ZMod.val h3
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h3v
      omega
    subst ha; subst hb; subst hc; rfl
  have hnd : es.Nodup := (Finset.nodup_toList _).map hlinkOf_inj
  have hes_past : ∀ e ∈ es, IsPastFoldedLink M (0 + j) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
    have hj_val : ((j : ZMod (L 0))).val = j := ZMod.val_natCast_of_lt (by omega)
    show (siteOf idx 0).val ≤ 0 + j ∨ 2 * M - (0 + j) ≤ (siteOf idx 0).val
    left
    change ((j : ZMod (L 0))).val ≤ 0 + j
    omega
  have hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅ := by
    intro e₁ he₁ e₂ he₂ hne
    rcases List.mem_map.mp he₁ with ⟨⟨a₁, b₁, c₁⟩, _, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨⟨a₂, b₂, c₂⟩, _, rfl⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    unfold sharedIncidentPlaquettes incidentPlaquettes at hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    have hm1 : linkOf (a₁, b₁, c₁) ∈ boundaryFinset p := hp.1.2
    have hm2 : linkOf (a₂, b₂, c₂) ∈ boundaryFinset p := hp.2
    have hmem_cases : ∀ {e : Link4D L}, e ∈ boundaryFinset p →
        (e.1 = p.1.1 ∧ e.2 = p.1.2.1) ∨
        (e.1 = shiftSite p.1.1 p.1.2.1 ∧ e.2 = p.1.2.2) ∨
        (e.1 = shiftSite p.1.1 p.1.2.2 ∧ e.2 = p.1.2.1) ∨
        (e.1 = p.1.1 ∧ e.2 = p.1.2.2) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
      fin_cases idx
      · left; exact ⟨(congrArg Prod.fst hidx).symm, (congrArg Prod.snd hidx).symm⟩
      · right; left; exact ⟨(congrArg Prod.fst hidx).symm, (congrArg Prod.snd hidx).symm⟩
      · right; right; left; exact ⟨(congrArg Prod.fst hidx).symm, (congrArg Prod.snd hidx).symm⟩
      · right; right; right; exact ⟨(congrArg Prod.fst hidx).symm, (congrArg Prod.snd hidx).symm⟩
    replace hm1 := hmem_cases hm1
    replace hm2 := hmem_cases hm2
    have hdiff_one_impossible : ∀ {m : ℕ} [NeZero m] {u v : Fin (m / 2)},
        ((2 * u.1 : ℕ) : ZMod m) + 1 ≠ ((2 * v.1 : ℕ) : ZMod m) := by
      intro m _ u v heq
      have hu : 2 * u.1 + 1 < m := by omega
      have hv : 2 * v.1 < m := by omega
      have heq' : ((2 * u.1 + 1 : ℕ) : ZMod m) = ((2 * v.1 : ℕ) : ZMod m) := by
        rw [Nat.cast_add, Nat.cast_one]; exact heq
      have hval := congrArg ZMod.val heq'
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
      omega
    have hsite_diff : ∀ {ρ : Fin 4}, ρ ≠ 2 →
        siteOf (a₁, b₁, c₁) ≠ shiftSite (siteOf (a₂, b₂, c₂)) ρ := by
      intro ρ hρ hseq
      have hρv := congrFun hseq ρ
      fin_cases ρ
      · have h1 : (1 : ZMod (L 0)) = 0 := by
          have : (j : ZMod (L 0)) = (j : ZMod (L 0)) + 1 := by
            simpa [siteOf, shiftSite] using hρv
          linear_combination -this
        have : Fact (1 < L 0) := ⟨by have hL0 := hL 0; omega⟩
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_one, ZMod.val_zero] at hval
        omega
      · have h1 : ((2 * a₂.1 : ℕ) : ZMod (L 1)) + 1 = ((2 * a₁.1 : ℕ) : ZMod (L 1)) := by
          simpa [siteOf, shiftSite] using hρv.symm
        exact hdiff_one_impossible h1
      · exact hρ rfl
      · have h3 : ((2 * c₂.1 : ℕ) : ZMod (L 3)) + 1 = ((2 * c₁.1 : ℕ) : ZMod (L 3)) := by
          simpa [siteOf, shiftSite] using hρv.symm
        exact hdiff_one_impossible h3
    have hsite_diff_sym : ∀ {ρ : Fin 4}, ρ ≠ 2 →
        siteOf (a₂, b₂, c₂) ≠ shiftSite (siteOf (a₁, b₁, c₁)) ρ := by
      intro ρ hρ hseq
      have hρv := congrFun hseq ρ
      fin_cases ρ
      · have h1 : (1 : ZMod (L 0)) = 0 := by
          have : (j : ZMod (L 0)) = (j : ZMod (L 0)) + 1 := by
            simpa [siteOf, shiftSite] using hρv
          linear_combination -this
        have : Fact (1 < L 0) := ⟨by have hL0 := hL 0; omega⟩
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_one, ZMod.val_zero] at hval
        omega
      · have h1 : ((2 * a₁.1 : ℕ) : ZMod (L 1)) + 1 = ((2 * a₂.1 : ℕ) : ZMod (L 1)) := by
          simpa [siteOf, shiftSite] using hρv.symm
        exact hdiff_one_impossible h1
      · exact hρ rfl
      · have h3 : ((2 * c₁.1 : ℕ) : ZMod (L 3)) + 1 = ((2 * c₂.1 : ℕ) : ZMod (L 3)) := by
          simpa [siteOf, shiftSite] using hρv.symm
        exact hdiff_one_impossible h3
    have hplt : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2
    rcases hm1 with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩ <;>
    rcases hm2 with ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩ | ⟨hs2, hd2⟩
    · exact hne (Prod.ext (hs1.trans hs2.symm) rfl)
    · exact hplt (hd1.symm.trans hd2)
    · exact hsite_diff_sym (fun h => hplt (hd1.symm.trans h.symm)) (hs2.trans (by rw [← hs1]))
    · exact hplt (hd1.symm.trans hd2)
    · exact hplt (hd2.symm.trans hd1)
    · exact hne (Prod.ext (hs1.trans hs2.symm) rfl)
    · exact hplt (hd2.symm.trans hd1)
    · exact hsite_diff (fun h => hplt (h.trans hd1)) (hs1.trans (by rw [← hs2]))
    · exact hsite_diff (fun h => hplt (hd2.symm.trans h.symm)) (hs1.trans (by rw [← hs2]))
    · exact hplt (hd1.symm.trans hd2)
    · exact hne (Prod.ext (hs1.trans hs2.symm) rfl)
    · exact hplt (hd1.symm.trans hd2)
    · exact hplt (hd2.symm.trans hd1)
    · exact hsite_diff_sym (fun h => hplt (h.trans hd2)) (hs2.trans (by rw [← hs1]))
    · exact hplt (hd2.symm.trans hd1)
    · exact hne (Prod.ext (hs1.trans hs2.symm) rfl)
  have hcov_const : ∀ e ∈ es,
      wilsonCovariance N L β (T j) (dsCasimirKernel β e) =
        wilsonCovariance N L β (T j) (dsCasimirKernel β e_j) := by
    intro e he
    rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
    let z : Site4D L := fun μ => if μ = 0 then 0 else siteOf idx μ
    have hz0 : z 0 = 0 := rfl
    have he_eq : linkTranslateEquiv L z e_j = linkOf idx := by
      ext1
      · funext μ
        fin_cases μ
        · show (j : ZMod (L 0)) + 0 = (j : ZMod (L 0)); simp
        · show 0 + siteOf idx 1 = siteOf idx 1; simp
        · show 0 + siteOf idx 2 = siteOf idx 2; simp
        · show 0 + siteOf idx 3 = siteOf idx 3; simp
      · rfl
    rw [← he_eq]
    have hT_inv : ∀ U : GaugeConfig N L, T j (configTranslate z U) = T j U := by
      intro U
      dsimp only [T]
      rw [← blockFoldedTransfer_configTranslate_spatial M 0 j β hz0 h U]
      have hf : (fun V => h (configTranslate z V)) = h := funext (hh_sp z hz0)
      rw [hf]
    have hcov_tr := wilsonCovariance_configTranslate z β (T j) (dsCasimirKernel β e_j)
    have h1 : (fun U => T j (configTranslate z U)) = T j := funext hT_inv
    have h2 : (fun U : GaugeConfig N L => dsCasimirKernel β e_j (configTranslate z U)) =
        dsCasimirKernel β (linkTranslateEquiv L z e_j) :=
      funext (dsCasimirKernel_configTranslate (N := N) z β e_j)
    rw [h1, h2] at hcov_tr
    exact hcov_tr
  have hbound := blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div
    hN hL heven (by omega : 0 + M ≤ M) hβ hh_cont hh_past hj es hes_past hdisj hnd
  have hsum_eq :
      (es.map (fun e =>
        (wilsonCovariance N L β (T j) (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum =
      (es.length : ℝ) *
        ((wilsonCovariance N L β (T j) (dsCasimirKernel β e_j)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
    have hmap : es.map (fun e =>
        (wilsonCovariance N L β (T j) (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
        List.replicate es.length
          ((wilsonCovariance N L β (T j) (dsCasimirKernel β e_j)) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp
      · simp only [List.getElem_map, List.getElem_replicate]
        rw [hcov_const _ (List.getElem_mem _)]
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
  dsimp only at hbound
  rw [hsum_eq] at hbound
  have hlen : es.length = n1 * n2 * n3 := by
    simp only [es, idxList, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]
  have hvol_le : L 1 * L 2 * L 3 ≤ 9 * es.length := by
    rw [hlen]
    have h1 : L 1 ≤ 3 * n1 := by have hL1 := hL 1; omega
    have h3 : L 3 ≤ 3 * n3 := by have hL3 := hL 3; omega
    calc L 1 * L 2 * L 3 ≤ (3 * n1) * n2 * (3 * n3) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
      _ = 9 * (n1 * n2 * n3) := by ring
  have hvol_div : (L 1 * L 2 * L 3 : ℝ) / 9 ≤ (es.length : ℝ) := by
    have hR : (L 1 * L 2 * L 3 : ℝ) ≤ 9 * (es.length : ℝ) := by exact_mod_cast hvol_le
    linarith
  have hterm_nn : 0 ≤ (wilsonCovariance N L β (T j) (dsCasimirKernel β e_j)) ^ 2 /
      (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    positivity
  exact le_trans (mul_le_mul_of_nonneg_right hvol_div hterm_nn) hbound

end TruthMines.YangMills4DMassGap
