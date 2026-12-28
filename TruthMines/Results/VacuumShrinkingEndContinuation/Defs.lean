module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Statement.Defs

public import TruthMines.Results.VacuumTrappedSurfaces.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Four-Dimensional Maximal Vacuum Developments and Shrinking-Cone Windows

Core coordinate-free and chart-level geometric definitions for scale-invariant local continuation
at a candidate naked-singularity shrinking end in four-dimensional pure Einstein vacuum
(`Ric^{(4)}(g) = 0`, signature `(-, +, +, +)`):

1. **4D Lorentzian Einstein vacuum calculus on `ℝ^{1+3}`** (`SpacetimePt4`, `Sym2Field4`,
   `IsLorentzianMetric4`, `christoffel4`, `riemann4`, `riemannCov4`, `ricci4`, `kretschmann4`,
   `SatisfiesEinsteinVacuum4`).
2. **Canonical `3 + 1` ADM decomposition and observer Riemannian geometry** (`admSpatialBlock4`,
   `admShiftVec4`, `admLapseSq4`, `admLapse4`, `admObserverVec4`, `admObserverCovec4`,
   `observerRiemannianMetric4`, `observerRiemannianInv4`, `covDerivVec4`,
   `observerDeformationNormSq4`, `observerDeformationNorm4`), with exact algebraic reconstruction
   and inverse-metric identities.
3. **Smooth oriented time-oriented 4D vacuum developments and geometric maximality**
   (`SmoothOrientedAtlas4`, `IsCompatibleOrientedChart4`, `VacuumDevelopment4`,
   `IsFutureCausalSegment4`, `HasFutureCausalCurve4`, `inCausalFutureOfSet4`, `IsAcausalSet4`,
   `IsInextendibleCausalCurve4`, `IsSmoothEmbeddedSpacelikeHypersurface4`,
   `IsTimeOrientedIsometricEmbedding4`, `IsMaximalVacuumDevelopment4`), formulated with genuine
   smooth oriented transition atlases and locally Lipschitz causal curves and with **zero**
   postulated PDE estimates, continuation hypotheses, or domain-of-dependence axioms.
4. **Punctured shrinking-cone windows and scale-invariant logarithmic deformation average**
   (`shrinkingCone4`, `coneBaseMargin4`, `ShrinkingVacuumEndWindow4`, `windowDeformationMax4`,
   `HasSmallLogDeformationAvg4`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Four-dimensional Lorentzian Einstein vacuum calculus on `ℝ^{1+3}` -/




@[simp]
lemma mkSpacetimePt4_zero (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x 0 = t := rfl

@[simp]
lemma mkSpacetimePt4_succ (t : ℝ) (x : Vec3) (i : Fin 3) :
    mkSpacetimePt4 t x ⟨i.val + 1, by omega⟩ = x i := by
  simp [mkSpacetimePt4]

@[simp]
lemma spatialPart4_apply (p : SpacetimePt4) (i : Fin 3) :
    spatialPart4 p i = p ⟨i.val + 1, by omega⟩ := rfl

@[simp]
lemma spatialPart4_mkSpacetimePt4 (t : ℝ) (x : Vec3) :
    spatialPart4 (mkSpacetimePt4 t x) = x := by
  ext i; simp

@[simp]
lemma mkSpacetimePt4_eta (p : SpacetimePt4) :
    mkSpacetimePt4 (p 0) (spatialPart4 p) = p := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    exact mkSpacetimePt4_zero (p 0) (spatialPart4 p)
  · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
    let i : Fin 3 := ⟨μ.val - 1, by omega⟩
    have hμi : μ = ⟨i.val + 1, by omega⟩ := by
      ext
      dsimp [i]
      omega
    rw [hμi, mkSpacetimePt4_succ]
    rfl


@[simp]
lemma spatialIdx4_ne_zero (i : Fin 3) : spatialIdx4 i ≠ 0 := by
  intro h
  have : i.val + 1 = 0 := congrArg Fin.val h
  omega


/-- Continuous linear `μ`-th coordinate projection `p ↦ p μ` on `SpacetimePt4`. -/
def coordCLM4 (μ : Fin 4) : SpacetimePt4 →L[ℝ] ℝ :=
  EuclideanSpace.proj μ



/-- Standard 4D Minkowski metric `η = diag(-1, +1, +1, +1)` in signature `(-, +, +, +)`. -/
def minkowskiMetric4 : Sym2Field4 :=
  fun _ => Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1




/-- Fully covariant 4D Riemann tensor `R_{τσαβ}(p) = g_{τρ}(p) R^ρ_{σαβ}(p)`. -/
def riemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, g4 p τ ρ * riemann4 g4 p ρ σ α β


/-- 4D Kretschmann curvature scalar `K(p) = R_{τσαβ} R^{τσαβ}`. -/
def kretschmann4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    ∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
      (g4 p)⁻¹ τ τ' * (g4 p)⁻¹ σ σ' * (g4 p)⁻¹ α α' * (g4 p)⁻¹ β β' *
        riemannCov4 g4 p τ σ α β * riemannCov4 g4 p τ' σ' α' β'


/-! ### 2. Canonical `3 + 1` ADM decomposition and observer Riemannian geometry -/













/-- Exact ADM reconstruction of `g4 p` from `(admLapse4 g4 p, admSpatialBlock4 g4 p, admShiftVec4 g4 p)`:
`g = -n² dt² + h_{ij} (dx^i + β^i dt)(dx^j + β^j dt)`. -/
lemma adm_metric_reconstruction4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn : 0 ≤ admLapseSq4 g4 p) :
    g4 p 0 0 = -(admLapse4 g4 p) ^ 2 +
        dotProduct (fun i => admShiftVec4 g4 p i)
          ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i)) ∧
    (∀ i : Fin 3,
      g4 p 0 (spatialIdx4 i) =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i ∧
      g4 p (spatialIdx4 i) 0 =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i) ∧
    (∀ i j : Fin 3, g4 p (spatialIdx4 i) (spatialIdx4 j) = admSpatialBlock4 g4 p i j) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · rw [admLapse4, Real.sq_sqrt hn, admLapseSq4]
    ring
  · intro i
    have hmul :
        (admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j) = admTimeSpaceVec4 g4 p := by
      have hdet : IsUnit (admSpatialBlock4 g4 p).det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
      change (admSpatialBlock4 g4 p).mulVec
        ((admSpatialBlock4 g4 p)⁻¹.mulVec (admTimeSpaceVec4 g4 p)) = admTimeSpaceVec4 g4 p
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h0i : g4 p 0 (spatialIdx4 i) =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i := by
      rw [hmul]; rfl
    refine ⟨h0i, ?_⟩
    have hsym_entry : g4 p (spatialIdx4 i) 0 = g4 p 0 (spatialIdx4 i) := by
      have := congrFun (congrFun hsym.eq 0) (spatialIdx4 i)
      simpa [Matrix.transpose_apply] using this
    rw [hsym_entry, h0i]

/-- Lowered observer covector identity `T^♭ = (-n, 0, 0, 0) = -n dt` and unit normalization
`g(T, T) = -1` whenever `g` is symmetric, `h` is positive definite, and `n > 0`. -/
lemma admObserverCovec4_eq_and_unit (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn : 0 < admLapse4 g4 p) :
    (∀ μ : Fin 4, admObserverCovec4 g4 p μ = if μ = 0 then -admLapse4 g4 p else 0) ∧
    dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (admObserverVec4 g4 p)) = -1 := by
  have hn_ne : admLapse4 g4 p ≠ 0 := hn.ne'
  have hsq_nonneg : 0 ≤ admLapseSq4 g4 p := by
    by_contra hlt
    have hlt' : admLapseSq4 g4 p ≤ 0 := le_of_not_ge hlt
    exact hn_ne (Real.sqrt_eq_zero_of_nonpos hlt')
  obtain ⟨hg00, hg0i, hgab⟩ := adm_metric_reconstruction4 g4 p hsym hh hsq_nonneg
  have hT0 : admObserverVec4 g4 p 0 = (admLapse4 g4 p)⁻¹ := rfl
  have hT1 : admObserverVec4 g4 p 1 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 0 := rfl
  have hT2 : admObserverVec4 g4 p 2 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 1 := rfl
  have hT3 : admObserverVec4 g4 p 3 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 2 := rfl
  have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have hcov0 : admObserverCovec4 g4 p 0 = -admLapse4 g4 p := by
    have hmul0 : admObserverCovec4 g4 p 0 =
        g4 p 0 0 * admObserverVec4 g4 p 0 +
        g4 p 0 (spatialIdx4 0) * admObserverVec4 g4 p 1 +
        g4 p 0 (spatialIdx4 1) * admObserverVec4 g4 p 2 +
        g4 p 0 (spatialIdx4 2) * admObserverVec4 g4 p 3 := by
      unfold admObserverCovec4 Matrix.mulVec dotProduct
      rw [Fin.sum_univ_four, hs0, hs1, hs2]
    have hdot_expand :
        dotProduct (fun i => admShiftVec4 g4 p i)
          ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i)) =
        admShiftVec4 g4 p 0 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 0) +
        admShiftVec4 g4 p 1 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 1) +
        admShiftVec4 g4 p 2 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 2) := by
      unfold dotProduct
      rw [Fin.sum_univ_three]
    rw [hmul0, hT0, hT1, hT2, hT3, hg00, hdot_expand, (hg0i 0).1, (hg0i 1).1, (hg0i 2).1]
    field_simp [hn_ne]
    ring
  have hcovi : ∀ i : Fin 3, admObserverCovec4 g4 p (spatialIdx4 i) = 0 := by
    intro i
    have hmuli : admObserverCovec4 g4 p (spatialIdx4 i) =
        g4 p (spatialIdx4 i) 0 * admObserverVec4 g4 p 0 +
        g4 p (spatialIdx4 i) (spatialIdx4 0) * admObserverVec4 g4 p 1 +
        g4 p (spatialIdx4 i) (spatialIdx4 1) * admObserverVec4 g4 p 2 +
        g4 p (spatialIdx4 i) (spatialIdx4 2) * admObserverVec4 g4 p 3 := by
      unfold admObserverCovec4 Matrix.mulVec dotProduct
      rw [Fin.sum_univ_four, hs0, hs1, hs2]
    have hmv :
        (admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j) i =
        admSpatialBlock4 g4 p i 0 * admShiftVec4 g4 p 0 +
        admSpatialBlock4 g4 p i 1 * admShiftVec4 g4 p 1 +
        admSpatialBlock4 g4 p i 2 * admShiftVec4 g4 p 2 := by
      unfold Matrix.mulVec dotProduct
      rw [Fin.sum_univ_three]
    rw [hmuli, hT0, hT1, hT2, hT3, (hg0i i).2, hmv, hgab i 0, hgab i 1, hgab i 2]
    field_simp [hn_ne]
    ring
  have hcov : ∀ μ : Fin 4, admObserverCovec4 g4 p μ = if μ = 0 then -admLapse4 g4 p else 0 := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simp [hcov0]
    · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
      let i : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
      rw [ite_eq_right_iff.mpr fun h => (hμ h).elim, hμi, hcovi i]
  refine ⟨hcov, ?_⟩
  change dotProduct (admObserverVec4 g4 p) (admObserverCovec4 g4 p) = -1
  unfold dotProduct
  rw [Fin.sum_univ_four, hcov 0, hcov 1, hcov 2, hcov 3, hT0]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [↓reduceIte, h1, h2, h3, mul_zero, add_zero]
  field_simp [hn_ne]

/-! ### 3. Smooth oriented time-oriented 4D vacuum developments and geometric maximality -/
















/-! ### 4. Punctured shrinking-cone windows and scale-invariant logarithmic deformation average -/






/-- Scale-invariant logarithmic deformation ratio
`𝒜_R(r) = (∫_r^R τ H(-τ)² dτ) / log(R / r)` for `0 < r < R`. -/
def logDeformationRatio4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R : ℝ) (Φ : SpacetimePt4 → M) (r : ℝ) : ℝ :=
  (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) / Real.log (R / r)

/-- Specification-fidelity check: equivalence between `HasSmallLogDeformationAvg4` and the
extended-real `limsup_{r ↓ 0}` smallness condition
`limsup_{r → 0⁺} ((∫_r^R τ H(-τ)² dτ / log(R / r)) : EReal) < (ε² : EReal)` for any `R > 0`. -/
lemma hasSmallLogDeformationAvg4_iff_limsup_lt {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R : ℝ} (hR : 0 < R) (Φ : SpacetimePt4 → M) (ε : ℝ) :
    HasSmallLogDeformationAvg4 dev R Φ ε ↔
      Filter.limsup (fun r : ℝ => (logDeformationRatio4 dev R Φ r : EReal)) (𝓝[>] (0 : ℝ)) <
        (ε ^ 2 : ℝ) := by
  constructor
  · rintro ⟨θ, hθ, r₀, hr₀_pos, hr₀_le, hbound⟩
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (logDeformationRatio4 dev R Φ r : EReal) ≤ (θ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
      have hr_lt_R : r < R := lt_of_lt_of_le hr.2 hr₀_le
      have hdiv_gt : 1 < R / r := (one_lt_div hr.1).mpr hr_lt_R
      have hlog_pos : 0 < Real.log (R / r) := Real.log_pos hdiv_gt
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr (hbound r hr.1 hr.2))
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) hev)
      (EReal.coe_lt_coe_iff.mpr hθ)
  · intro hlim
    obtain ⟨y, hy_gt, hy_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlim
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (logDeformationRatio4 dev R Φ r : EReal) < (y : EReal) :=
      Filter.eventually_lt_of_limsup_lt hy_gt (by isBoundedDefault)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨y, EReal.coe_lt_coe_iff.mp hy_lt, min δ R, lt_min hδ_pos hR, min_le_right δ R, ?_⟩
    intro r hr_pos hr_lt
    have hr_lt_δ : r < δ := lt_of_lt_of_le hr_lt (min_le_left δ R)
    have hr_lt_R : r < R := lt_of_lt_of_le hr_lt (min_le_right δ R)
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr_lt_δ
    have hlt_y : logDeformationRatio4 dev R Φ r < y :=
      EReal.coe_lt_coe_iff.mp (hδ hdist hr_pos)
    have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)
    exact ((div_lt_iff₀ hlog_pos).mp hlt_y).le

end TruthMines.VacuumShrinkingEndContinuation
end
