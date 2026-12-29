module

public import TruthMines.Results.VacuumShrinkingEndContinuation.CommutedEnergy

/-!
# 4D Vacuum `L⁴` Curl Current and Short-Slab Rank-1 Closure (`LowOrderClosure.lean`)

Establishes the regularization-free 4D Einstein vacuum `L⁴` curl integration-by-parts identity
and the short-slab `L⁴` and rank-1 commuted curvature energy closures `(3)–(4)` (Proof I of the
blueprint):

1. **Smooth Contravariant 4D Vacuum `L⁴` Curl Current**:
   Defines `W^λ = 8 |F₀|_{G_T}² K^λ` with `K^λ = ∑_α (G_T⁻¹)^{λα} ⟨S_α, B⟩_{G_T}`, where
   `S_{αβγ} = ∑_δ R_{αβγδ} T^δ` and `B_{βγ} = (∇_β T^♭)_γ`. In `∑_λ (∇_λ K)^λ`, every coordinate
   Christoffel symbol cancels identically, while the principal term combines antisymmetry
   `S_{αβγ} = -S_{βαγ}`, `covCurl_observerDeformation_eq_curvProj4`
   (`(∇_λ B)_{β'γ'} - (∇_{β'} B)_{λγ'} = S_{λβ'γ'}`), and the 4D vacuum identity
   `riemannCov4_normSq_eq_four_mul_curvProj4` (`|F₀|_{G_T}² = 4 |S|_{G_T}²`) to produce `+|F₀|_{G_T}⁴`.
2. **Short-Slab `L⁴` Closure `(3)` and Rank-1 Commuted Energy Closure `(4)`**:
   Integrating `√(-det g) W^λ` on `[t_a, t_b] × B̄(0, -t)` and combining with
   `sliceCurvL34_sphere_trace_le` and `sliceCurvL34_short_slab_sup_le` **(2)** proves
   `sliceCurvL4_short_slab_le` **(3)** (`Y ≤ 1500000 Λ¹⁷ η (X + A / l)`) and
   `sliceCurvEnergy4_one_short_slab_le` **(4)**
   (`w₁(t) ≤ (1 + C_slab1(Λ) η) w₁(t_a) + C_slab1(Λ) η (A / l)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology TruthMines.VacuumTrappedSurfaces
open scoped Matrix ContDiff

namespace TruthMines.VacuumShrinkingEndContinuation

/-! ### 1. Tensorial building blocks for the smooth 4D vacuum `L⁴` curl current -/

/-- Lowered observer `1`-form `u^♭` packaged as a `(0, 1)` tensor field `uCovecGen4 g4 u p I = u^♭_{I 0}`. -/
def uCovecGen4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ) : GenTensorField4 1 :=
  fun p I => loweredVecField4 g4 u p (I 0)

/-- Covariant observer deformation `B_{αβ} = (∇_α u^♭)_β` packaged as a `(0, 2)` tensor field. -/
def obsDeformGen4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ) : GenTensorField4 2 :=
  fun p I => covDerivCovec4 g4 (loweredVecField4 g4 u) p (I 0) (I 1)

/-- Observer-projected Riemann curvature `S_{αβγ} = ∑_δ R_{αβγδ} u^δ` packaged as a `(0, 3)` tensor field. -/
def obsCurvProjGen4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ) : GenTensorField4 3 :=
  fun p I => observerCurvProj4 g4 p (u p) (I 0) (I 1) (I 2)

/-- For a unit timelike observer `u` (`g(u, u) = -1`), `|u^♭|_{G_u} = 1`. -/
lemma uCovecGen4_norm_eq_one {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    genObserverNormSq4 g4 p (u p) (uCovecGen4 g4 u p) = 1 ∧
    genObserverNorm4 g4 p (u p) (uCovecGen4 g4 u p) = 1 := by
  have hsym := hlor.symm p hp
  have hgsym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ :=
    fun μ ν => congrFun (congrFun hsym.eq ν) μ
  have hginv : g4 p * (g4 p)⁻¹ = 1 := (g4_mul_inv_of_lorentzian hlor hp).1
  have hsq : genObserverNormSq4 g4 p (u p) (uCovecGen4 g4 u p) = 1 := by
    unfold genObserverNormSq4 genObserverInner4 uCovecGen4 loweredVecField4
    dsimp only [genMatrixInner4]
    have hmul_id : ∀ ρ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4, g4 p α ρ * (g4 p)⁻¹ α β * g4 p β σ) = g4 p ρ σ := by
      intro ρ σ
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, g4 p α ρ * (g4 p)⁻¹ α β * g4 p β σ) =
          ∑ β : Fin 4, ((g4 p * (g4 p)⁻¹) ρ β) * g4 p β σ := by
        calc ∑ α : Fin 4, ∑ β : Fin 4, g4 p α ρ * (g4 p)⁻¹ α β * g4 p β σ
            = ∑ α : Fin 4, ∑ β : Fin 4, g4 p ρ α * (g4 p)⁻¹ α β * g4 p β σ :=
                Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
                  rw [hgsym α ρ]
          _ = ∑ β : Fin 4, ((g4 p * (g4 p)⁻¹) ρ β) * g4 p β σ := by
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [h1, hginv]
      simp [Matrix.one_apply]
    have hu_dot : (∑ α : Fin 4, ∑ ρ : Fin 4, g4 p α ρ * u p ρ * u p α) = -1 := by
      have : (∑ α : Fin 4, ∑ ρ : Fin 4, g4 p α ρ * u p ρ * u p α) =
          dotProduct (u p) ((g4 p).mulVec (u p)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [this, hunit]
    trans (∑ ρ : Fin 4, ∑ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4, g4 p α ρ * (g4 p)⁻¹ α β * g4 p β σ) * (u p ρ * u p σ) +
      2 * (∑ α : Fin 4, ∑ ρ : Fin 4, g4 p α ρ * u p ρ * u p α) ^ 2)
    · unfold unitObserverInv4
      simp only [Matrix.of_apply, Fin.sum_univ_four, Fin.cons_zero]
      ring
    · simp_rw [hmul_id, hu_dot]
      have hquad : (∑ ρ : Fin 4, ∑ σ : Fin 4, g4 p ρ σ * (u p ρ * u p σ)) =
          dotProduct (u p) ((g4 p).mulVec (u p)) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [hquad, hunit]
      norm_num
  refine ⟨hsq, ?_⟩
  unfold genObserverNorm4
  rw [hsq, Real.sqrt_one]

/-- `covDerivGen4` of `uCovecGen4 g4 u` equals `obsDeformGen4 g4 u` identically. -/
lemma covDerivGen4_uCovecGen4_eq (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) :
    covDerivGen4 g4 (uCovecGen4 g4 u) p = obsDeformGen4 g4 u p := by
  ext I
  have hI : I = Fin.cons (I 0) (Fin.cons (I 1) Fin.elim0) := by
    ext m; fin_cases m <;> rfl
  rw [hI, covDerivGen4_cons]
  simp only [uCovecGen4, obsDeformGen4, covDerivCovec4, Fin.sum_univ_one, Fin.cons_zero,
    Fin.cons_one]
  rfl

/-- Exact `G_u`-norm identity `|obsDeformGen4 g4 u|_{G_u} = |∇u|_{G_u}`. -/
lemma obsDeformGen4_norm_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hu : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => u q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    genObserverNormSq4 g4 p (u p) (obsDeformGen4 g4 u p) =
      (unitObserverDeformationNorm4 g4 u p) ^ 2 ∧
    genObserverNorm4 g4 p (u p) (obsDeformGen4 g4 u p) =
      unitObserverDeformationNorm4 g4 u p := by
  have heq := (observerDeformationNormSq_eq_covecNormSq4 hU hg4 hlor hu hp hunit).symm
  have hlhs : genObserverNormSq4 g4 p (u p) (obsDeformGen4 g4 u p) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        unitObserverInv4 g4 p (u p) α β *
          unitObserverInv4 g4 p (u p) γ δ *
          covDerivCovec4 g4 (loweredVecField4 g4 u) p α γ *
          covDerivCovec4 g4 (loweredVecField4 g4 u) p β δ := by
    unfold genObserverNormSq4 genObserverInner4 obsDeformGen4
    dsimp only [genMatrixInner4]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    change unitObserverInv4 g4 p (u p) α β *
        (unitObserverInv4 g4 p (u p) γ δ *
          (covDerivCovec4 g4 (loweredVecField4 g4 u) p α γ *
            covDerivCovec4 g4 (loweredVecField4 g4 u) p β δ)) = _
    ring
  rw [hlhs, heq]
  have hnn : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      unitObserverInv4 g4 p (u p) α β *
        unitObserverMetric4 g4 p (u p) μ ν *
        covDerivVec4 g4 u p α μ *
        covDerivVec4 g4 u p β ν := by
    rw [← heq, ← hlhs]
    exact genObserverNormSq4_nonneg hlor hp hunit (obsDeformGen4 g4 u p)
  refine ⟨?_, ?_⟩
  · unfold unitObserverDeformationNorm4
    exact (Real.sq_sqrt hnn).symm
  · unfold genObserverNorm4 unitObserverDeformationNorm4
    rw [hlhs, heq]

/-- `covDerivGen4` of `obsDeformGen4 g4 u` agrees with `covDeriv2Tensor4`. -/
lemma covDerivGen4_obsDeformGen4_eq (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam β γ : Fin 4) :
    covDerivGen4 g4 (obsDeformGen4 g4 u) p
      (Fin.cons lam (Fin.cons β (Fin.cons γ Fin.elim0))) =
      covDeriv2Tensor4 g4 (covDerivCovec4 g4 (loweredVecField4 g4 u)) p lam β γ := by
  rw [covDerivGen4_cons]
  let J : Fin 2 → Fin 4 := Fin.cons β (Fin.cons γ Fin.elim0)
  have h0 : ∀ κ : Fin 4,
      obsDeformGen4 g4 u p (Function.update J 0 κ) =
        covDerivCovec4 g4 (loweredVecField4 g4 u) p κ γ := fun _ => rfl
  have h1 : ∀ κ : Fin 4,
      obsDeformGen4 g4 u p (Function.update J 1 κ) =
        covDerivCovec4 g4 (loweredVecField4 g4 u) p β κ := fun _ => rfl
  change pderivE4 lam (fun q => obsDeformGen4 g4 u q J) p -
      ∑ k : Fin 2, ∑ κ : Fin 4, christoffel4 g4 p κ lam (J k) *
        obsDeformGen4 g4 u p (Function.update J k κ) = _
  rw [Fin.sum_univ_two]
  simp_rw [h0, h1]
  unfold covDeriv2Tensor4 obsDeformGen4
  dsimp only [J]
  simp only [Fin.cons_zero, Fin.cons_one, Finset.sum_add_distrib]

/-- Skew-symmetry of `obsCurvProjGen4` in its first two slots: `S_{αβγ} = - S_{βαγ}`. -/
lemma obsCurvProjGen4_skew {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U) (u : SpacetimePt4 → Fin 4 → ℝ)
    {p : SpacetimePt4} (hp : p ∈ U) (α β γ : Fin 4) :
    obsCurvProjGen4 g4 u p (Fin.cons α (Fin.cons β (Fin.cons γ Fin.elim0))) =
      - obsCurvProjGen4 g4 u p (Fin.cons β (Fin.cons α (Fin.cons γ Fin.elim0))) := by
  change observerCurvProj4 g4 p (u p) α β γ = - observerCurvProj4 g4 p (u p) β α γ
  unfold observerCurvProj4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [riemannCov4_skew_left hU hg4 hlor hp α β γ δ]
  ring

/-- Exact 4D vacuum norm reconstruction for `obsCurvProjGen4`:
`|S|_{G_u}² = curvProjObserverNormSq4 = (1 / 4) |F₀|_{G_u}²` and `|S|_{G_u} = (1 / 2) |F₀|_{G_u}`. -/
lemma obsCurvProjGen4_norm_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    (u : SpacetimePt4 → Fin 4 → ℝ) {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
      curvProjObserverNormSq4 g4 p (u p) ∧
    genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) =
      4 * genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) ∧
    genObserverNorm4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
      ((1 : ℝ) / 2) * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
  have hS : genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
      curvProjObserverNormSq4 g4 p (u p) := by
    unfold genObserverNormSq4 genObserverInner4 obsCurvProjGen4 curvProjObserverNormSq4
    dsimp only [genMatrixInner4]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
    change unitObserverInv4 g4 p (u p) α α' *
        (unitObserverInv4 g4 p (u p) β β' *
          (unitObserverInv4 g4 p (u p) γ γ' *
            (observerCurvProj4 g4 p (u p) α β γ * observerCurvProj4 g4 p (u p) α' β' γ'))) = _
    ring
  have hF0 : genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) =
      riemannObserverNormSq4 g4 p (u p) := by
    unfold genObserverNormSq4 genObserverInner4 iteratedCovRiemannGen4 riemannGen4
      riemannObserverNormSq4
    dsimp only [genMatrixInner4]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ =>
      Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun δ' _ => ?_
    change unitObserverInv4 g4 p (u p) α α' *
        (unitObserverInv4 g4 p (u p) β β' *
          (unitObserverInv4 g4 p (u p) γ γ' *
            (unitObserverInv4 g4 p (u p) δ δ' *
              (riemannCov4 g4 p α β γ δ * riemannCov4 g4 p α' β' γ' δ')))) = _
    ring
  have h4 := riemannCov4_normSq_eq_four_mul_curvProj4 hU hg4 hvac hp hunit
  have hrel : genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) =
      4 * genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) := by
    rw [hF0, h4, hS]
  refine ⟨hS, hrel, ?_⟩
  unfold genObserverNorm4
  rw [hrel, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-- Cyclic 5-slot permutation `(0, 1, 2, 3, 4) ↦ (2, 3, 4, 0, 1)` placing slot `3` of `F₀` and
slot `0` of `u^♭` in the head pair `(0, 1)` for `traceHead2Gen4`. -/
def curvProjTraceEquiv4 : Fin (4 + 1) ≃ Fin (3 + 2) where
  toFun := ![2, 3, 4, 0, 1]
  invFun := ![3, 4, 0, 1, 2]
  left_inv := fun m => by fin_cases m <;> rfl
  right_inv := fun m => by fin_cases m <;> rfl

/-- Exact representation of `obsCurvProjGen4 g4 u` on `U` via `traceHead2Gen4`, `reindexGen4`, and
`tensorProdGen4 (iteratedCovRiemannGen4 g4 0) (uCovecGen4 g4 u)`. -/
lemma obsCurvProjGen4_eq_traceHead2_on {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) (u : SpacetimePt4 → Fin 4 → ℝ)
    {q : SpacetimePt4} (hq : q ∈ U) :
    obsCurvProjGen4 g4 u q =
      traceHead2Gen4 g4
        (reindexGen4 curvProjTraceEquiv4
          (tensorProdGen4 (iteratedCovRiemannGen4 g4 0) (uCovecGen4 g4 u))) q := by
  have hId := (g4_mul_inv_of_lorentzian hlor hq).2.1
  ext I
  unfold obsCurvProjGen4 observerCurvProj4 traceHead2Gen4 traceHead2Val4 reindexGen4
    reindexVal4 tensorProdGen4 tensorProdVal4 iteratedCovRiemannGen4 riemannGen4 uCovecGen4
    loweredVecField4
  have hidx0 : ∀ (δ ε : Fin 4),
      (Fin.cons δ (Fin.cons ε I) : Fin 5 → Fin 4) (curvProjTraceEquiv4 (Fin.castAdd 1 0)) = I 0 :=
    fun _ _ => rfl
  have hidx1 : ∀ (δ ε : Fin 4),
      (Fin.cons δ (Fin.cons ε I) : Fin 5 → Fin 4) (curvProjTraceEquiv4 (Fin.castAdd 1 1)) = I 1 :=
    fun _ _ => rfl
  have hidx2 : ∀ (δ ε : Fin 4),
      (Fin.cons δ (Fin.cons ε I) : Fin 5 → Fin 4) (curvProjTraceEquiv4 (Fin.castAdd 1 2)) = I 2 :=
    fun _ _ => rfl
  have hidx3 : ∀ (δ ε : Fin 4),
      (Fin.cons δ (Fin.cons ε I) : Fin 5 → Fin 4) (curvProjTraceEquiv4 (Fin.castAdd 1 3)) = δ :=
    fun _ _ => rfl
  have hidx4 : ∀ (δ ε : Fin 4),
      (Fin.cons δ (Fin.cons ε I) : Fin 5 → Fin 4) (curvProjTraceEquiv4 (Fin.natAdd 4 0)) = ε :=
    fun _ _ => rfl
  dsimp only [Function.comp]
  simp_rw [hidx0, hidx1, hidx2, hidx3, hidx4]
  have hdelta : ∀ δ : Fin 4,
      (∑ ε : Fin 4, (g4 q)⁻¹ δ ε * ∑ ρ : Fin 4, g4 q ε ρ * u q ρ) = u q δ := by
    intro δ
    have h1 : (∑ ε : Fin 4, (g4 q)⁻¹ δ ε * ∑ ρ : Fin 4, g4 q ε ρ * u q ρ) =
        ∑ ρ : Fin 4, ((g4 q)⁻¹ * g4 q) δ ρ * u q ρ := by
      simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    rw [h1, hId]
    simp [Matrix.one_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← hdelta δ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ε _ => by ring

/-- Covariant derivative bound `|∇S|_{G_u} ≤ 2 |F₁|_{G_u} + 2 |∇u|_{G_u} |F₀|_{G_u}` obtained from
`obsCurvProjGen4_eq_traceHead2_on` and the metric/product compatibility of `covDerivGen4`. -/
lemma covDerivGen4_obsCurvProjGen4_norm_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hu : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun q => u q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    genObserverNorm4 g4 p (u p) (covDerivGen4 g4 (obsCurvProjGen4 g4 u) p) ≤
      2 * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p) +
      2 * unitObserverDeformationNorm4 g4 u p *
        genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  have hu_don : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => u q μ) U :=
    fun μ => (hu μ).differentiableOn one_ne_zero
  have hF0_cd : ∀ I : Fin 4 → Fin 4, ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 0 q I) U :=
    contDiffOn_iteratedCovRiemannGen4 hU hlor 0 1 hg4
  have hF0_diff : ∀ I : Fin 4 → Fin 4, DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 0 q I) p :=
    fun I => differentiableAt_of_contDiffOn hU (le_refl 1) (hF0_cd I) hp
  have huCov_diff : ∀ I : Fin 1 → Fin 4, DifferentiableAt ℝ (fun q => uCovecGen4 g4 u q I) p := by
    intro I
    unfold uCovecGen4 loweredVecField4
    refine DifferentiableAt.fun_sum fun ρ _ => ?_
    exact (differentiableAt_of_contDiffOn hU (le_refl 1) (hg4_1 (I 0) ρ) hp).fun_mul
      (differentiableAt_of_contDiffOn hU (le_refl 1) (hu ρ) hp)
  let P : GenTensorField4 (4 + 1) :=
    tensorProdGen4 (iteratedCovRiemannGen4 g4 0) (uCovecGen4 g4 u)
  let PR : GenTensorField4 (3 + 2) := reindexGen4 curvProjTraceEquiv4 P
  have hPR_diff : ∀ I : Fin (3 + 2) → Fin 4, DifferentiableAt ℝ (fun q => PR q I) p := by
    intro I
    dsimp [PR, reindexGen4, reindexVal4, P, tensorProdGen4, tensorProdVal4]
    exact (hF0_diff _).fun_mul (huCov_diff _)
  have hev : obsCurvProjGen4 g4 u =ᶠ[nhds p] traceHead2Gen4 g4 PR := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact obsCurvProjGen4_eq_traceHead2_on hlor u hq
  have hcov_eq : covDerivGen4 g4 (obsCurvProjGen4 g4 u) p =
      covDerivGen4 g4 (traceHead2Gen4 g4 PR) p := by
    have hFp := hev.self_of_nhds
    ext I
    unfold covDerivGen4
    have hpJ : (fun q => obsCurvProjGen4 g4 u q (Fin.tail I)) =ᶠ[nhds p]
        (fun q => traceHead2Gen4 g4 PR q (Fin.tail I)) :=
      hev.mono fun q hq => congrFun hq (Fin.tail I)
    have hpd : pderivE4 (I 0) (fun q => obsCurvProjGen4 g4 u q (Fin.tail I)) p =
        pderivE4 (I 0) (fun q => traceHead2Gen4 g4 PR q (Fin.tail I)) p := by
      unfold pderivE4; rw [hpJ.fderiv_eq]
    rw [hpd, hFp]
  rw [hcov_eq, covDerivGen4_traceHead2Gen4 hU hg4_1 hlor hp hPR_diff]
  calc genObserverNorm4 g4 p (u p)
        (traceHead2Val4 (fun α β => (g4 p)⁻¹ α β)
          (reindexVal4 (swap012Equiv4 3) (covDerivGen4 g4 PR p)))
      ≤ 2 * genObserverNorm4 g4 p (u p)
          (reindexVal4 (swap012Equiv4 3) (covDerivGen4 g4 PR p)) :=
        genObserverNorm4_traceHead2Val4_le hlor hp hunit _
    _ = 2 * genObserverNorm4 g4 p (u p) (covDerivGen4 g4 PR p) := by
        rw [genObserverNorm4_reindexVal4 hlor hp hunit]
    _ = 2 * genObserverNorm4 g4 p (u p) (covDerivGen4 g4 P p) := by
        dsimp [PR]
        rw [covDerivGen4_reindexGen4, genObserverNorm4_reindexVal4 hlor hp hunit]
    _ ≤ 2 * (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p) *
              genObserverNorm4 g4 p (u p) (uCovecGen4 g4 u p) +
            genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) *
              genObserverNorm4 g4 p (u p) (obsDeformGen4 g4 u p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        dsimp [P]
        rw [covDerivGen4_tensorProdGen4 g4 hF0_diff huCov_diff]
        calc genObserverNorm4 g4 p (u p) _
            ≤ genObserverNorm4 g4 p (u p)
                (reindexVal4 (tensorDerivLeftEquiv4 4 1)
                  (tensorProdGen4 (covDerivGen4 g4 (iteratedCovRiemannGen4 g4 0))
                    (uCovecGen4 g4 u) p)) +
              genObserverNorm4 g4 p (u p)
                (reindexVal4 (tensorDerivRightEquiv4 4 1)
                  (tensorProdGen4 (iteratedCovRiemannGen4 g4 0)
                    (covDerivGen4 g4 (uCovecGen4 g4 u)) p)) :=
              genObserverNorm4_add_le hlor hp hunit _ _
          _ = genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p) *
                genObserverNorm4 g4 p (u p) (uCovecGen4 g4 u p) +
              genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) *
                genObserverNorm4 g4 p (u p) (obsDeformGen4 g4 u p) := by
              rw [genObserverNorm4_reindexVal4 hlor hp hunit,
                  genObserverNorm4_reindexVal4 hlor hp hunit]
              dsimp [tensorProdGen4]
              rw [genObserverNorm4_tensorProdVal4 hlor hp hunit,
                  genObserverNorm4_tensorProdVal4 hlor hp hunit,
                  covDerivGen4_uCovecGen4_eq]
              rfl
    _ = 2 * genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p) +
        2 * unitObserverDeformationNorm4 g4 u p *
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
        rw [(uCovecGen4_norm_eq_one hlor hp hunit).2,
            (obsDeformGen4_norm_eq hU hg4_1 hlor hu_don hp hunit).2]
        ring

/-- Observer-metric trace bound `|traceHead2 G_u⁻¹ T|_{G_u} ≤ 2 |T|_{G_u}` at arbitrary rank. -/
lemma genObserverNorm4_traceHead2_unitObserverInv4_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    {u : Fin 4 → ℝ} (hunit : dotProduct u ((g4 p).mulVec u) = -1)
    {r : ℕ} (T : GenTensorVal4 (r + 2)) :
    genObserverNorm4 g4 p u (traceHead2Val4 (fun α β => unitObserverInv4 g4 p u α β) T) ≤
      2 * genObserverNorm4 g4 p u T := by
  obtain ⟨E, _, _, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p u α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hframe_tr : ∀ K : Fin r → Fin 4,
      genFrameTransform4 Em (traceHead2Val4 (fun α β => unitObserverInv4 g4 p u α β) T) K =
        ∑ a : Fin 4, genFrameTransform4 Em T (Fin.cons a (Fin.cons a K)) := by
    intro K
    unfold traceHead2Val4
    rw [genFrameTransform4_finset_sum]
    simp_rw [genFrameTransform4_finset_sum, genFrameTransform4_smul, hH]
    trans (∑ a : Fin 4,
        (∑ α : Fin 4, Em α a *
          (∑ β : Fin 4, Em β a *
            genFrameTransform4 Em (fun J => T (Fin.cons α (Fin.cons β J))) K)))
    · simp only [Fin.sum_univ_four]; ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [genFrameTransform4_cons]
      rfl
  have hsq_le :
      genObserverNormSq4 g4 p u
        (traceHead2Val4 (fun α β => unitObserverInv4 g4 p u α β) T) ≤
      4 * genObserverNormSq4 g4 p u T := by
    unfold genObserverNormSq4 genObserverInner4
    rw [genMatrixInner4_eq_frame_sum _ Em hH (traceHead2Val4 _ T) (traceHead2Val4 _ T),
        genMatrixInner4_eq_frame_sum _ Em hH T T]
    have hrhs_split :
        (∑ K' : Fin (r + 2) → Fin 4,
          genFrameTransform4 Em T K' * genFrameTransform4 Em T K') =
        ∑ K : Fin r → Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) *
            genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) := by
      rw [sum_fin_fun_succ4]
      have h1 : ∀ a : Fin 4,
          (∑ J : Fin (r + 1) → Fin 4,
            genFrameTransform4 Em T (Fin.cons a J) * genFrameTransform4 Em T (Fin.cons a J)) =
          ∑ K : Fin r → Fin 4, ∑ b : Fin 4,
            genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) *
              genFrameTransform4 Em T (Fin.cons a (Fin.cons b K)) := by
        intro a
        rw [sum_fin_fun_succ4, Finset.sum_comm]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hrhs_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    rw [hframe_tr K]
    let M : Fin 4 → Fin 4 → ℝ := fun a b => genFrameTransform4 Em T (Fin.cons a (Fin.cons b K))
    have hdiag_le : (∑ a : Fin 4, M a a) ^ 2 ≤ 4 * ∑ a : Fin 4, (M a a) ^ 2 := by
      have h1 : 4 * (∑ a : Fin 4, (M a a) ^ 2) - (∑ a : Fin 4, M a a) ^ 2 =
          (M 0 0 - M 1 1) ^ 2 + (M 0 0 - M 2 2) ^ 2 + (M 0 0 - M 3 3) ^ 2 +
          (M 1 1 - M 2 2) ^ 2 + (M 1 1 - M 3 3) ^ 2 + (M 2 2 - M 3 3) ^ 2 := by
        simp only [Fin.sum_univ_four]; ring
      have h2 : 0 ≤ (M 0 0 - M 1 1) ^ 2 + (M 0 0 - M 2 2) ^ 2 + (M 0 0 - M 3 3) ^ 2 +
          (M 1 1 - M 2 2) ^ 2 + (M 1 1 - M 3 3) ^ 2 + (M 2 2 - M 3 3) ^ 2 := by positivity
      linarith
    have hoff_le : (∑ a : Fin 4, (M a a) ^ 2) ≤ ∑ a : Fin 4, ∑ b : Fin 4, M a b * M a b := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [sq]
      exact Finset.single_le_sum (fun b _ => mul_self_nonneg (M a b)) (Finset.mem_univ a)
    calc (∑ a : Fin 4, M a a) * (∑ a : Fin 4, M a a)
        = (∑ a : Fin 4, M a a) ^ 2 := (sq _).symm
      _ ≤ 4 * ∑ a : Fin 4, (M a a) ^ 2 := hdiag_le
      _ ≤ 4 * ∑ a : Fin 4, ∑ b : Fin 4, M a b * M a b :=
          mul_le_mul_of_nonneg_left hoff_le (by norm_num)
  unfold genObserverNorm4
  calc Real.sqrt (genObserverNormSq4 g4 p u
        (traceHead2Val4 (fun α β => unitObserverInv4 g4 p u α β) T))
      ≤ Real.sqrt (4 * genObserverNormSq4 g4 p u T) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt 4 * Real.sqrt (genObserverNormSq4 g4 p u T) :=
          Real.sqrt_mul (by norm_num) _
    _ = 2 * Real.sqrt (genObserverNormSq4 g4 p u T) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 2. Smooth 4D Vacuum `L⁴` Curl Current `W^λ = 8 |F₀|_{G_u}² K^λ` and Exact Christoffel-Free Divergence -/

/-- `Fin 4` Cauchy–Schwarz inequality `(∑_a x_a y_a)² ≤ (∑_a x_a²) (∑_a y_a²)`. -/
private lemma fin4_cauchy_schwarz_sq (x y : Fin 4 → ℝ) :
    (∑ a : Fin 4, x a * y a) ^ 2 ≤ (∑ a : Fin 4, (x a) ^ 2) * (∑ a : Fin 4, (y a) ^ 2) := by
  have h1 : (∑ a : Fin 4, (x a) ^ 2) * (∑ a : Fin 4, (y a) ^ 2) - (∑ a : Fin 4, x a * y a) ^ 2 =
      (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 0 * y 3 - x 3 * y 0) ^ 2 +
      (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 + (x 2 * y 3 - x 3 * y 2) ^ 2 := by
    simp only [Fin.sum_univ_four]; ring
  have h2 : 0 ≤
      (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 0 * y 3 - x 3 * y 0) ^ 2 +
      (x 1 * y 2 - x 2 * y 1) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 + (x 2 * y 3 - x 3 * y 2) ^ 2 := by
    positivity
  linarith

private lemma fin4_cauchy_schwarz (x y : Fin 4 → ℝ) :
    |∑ a : Fin 4, x a * y a| ≤
      Real.sqrt (∑ a : Fin 4, (x a) ^ 2) * Real.sqrt (∑ a : Fin 4, (y a) ^ 2) := by
  have hnn1 : 0 ≤ ∑ a : Fin 4, (x a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (x a)
  have hnn2 : 0 ≤ ∑ a : Fin 4, (y a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg (y a)
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul hnn1]
  exact Real.sqrt_le_sqrt (fin4_cauchy_schwarz_sq x y)

/-- Curl-IBP `1`-form `ω_α(p) = ⟨S_α(p), B(p)⟩_{G_u}` (`r = 2`). -/
def curlIBPCovec4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (α : Fin 4) : ℝ :=
  genObserverInner4 g4 p (u p)
    (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
    (obsDeformGen4 g4 u p)

/-- Contravariant curl-IBP vector `K^λ(p) = ∑_α (G_u⁻¹)^{λα} ω_α(p)`. -/
def curlIBPVec4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam : Fin 4) : ℝ :=
  ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α * curlIBPCovec4 g4 u p α

/-- Smooth (`C^∞`, regularization-free) 4D vacuum `L⁴` curl current
`W^λ(p) = 8 |F₀(p)|_{G_u}² K^λ(p)`. -/
def l4CurlCurrent4 (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (lam : Fin 4) : ℝ :=
  8 * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) *
    curlIBPVec4 g4 u p lam

/-- `G_u`-norm and pairing bounds for `curlIBPCovec4`, `curlIBPVec4`, and `l4CurlCurrent4`:
* `√(Kᵀ G_u K) ≤ (1 / 2) |∇u|_{G_u} |F₀|_{G_u}`,
* `|∑_α z^α ω_α| ≤ (1 / 2) √(zᵀ G_u z) |∇u|_{G_u} |F₀|_{G_u}`,
* `√(Wᵀ G_u W) ≤ 4 |∇u|_{G_u} |F₀|_{G_u}³`. -/
lemma curlIBPVec4_and_l4CurlCurrent4_norm_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hu : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => u q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    let G_u := unitObserverMetric4 g4 p (u p)
    let K := curlIBPVec4 g4 u p
    let W := l4CurlCurrent4 g4 u p
    Real.sqrt (dotProduct K (G_u.mulVec K)) ≤
      ((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
        genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) ∧
    (∀ z : Fin 4 → ℝ,
      |∑ α : Fin 4, z α * curlIBPCovec4 g4 u p α| ≤
        ((1 : ℝ) / 2) * Real.sqrt (dotProduct z (G_u.mulVec z)) *
          unitObserverDeformationNorm4 g4 u p *
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ∧
    Real.sqrt (dotProduct W (G_u.mulVec W)) ≤
      4 * unitObserverDeformationNorm4 g4 u p *
        (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 3 := by
  intro G_u K W
  have hlor := hvac.lorentzian
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  obtain ⟨E, _, _, hEEt, hEtGE, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  have hsymG : G_u.IsSymm := by
    ext α β
    have hs : g4 p α β = g4 p β α := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hlor.symm p hp).eq β) α
    simp only [G_u, unitObserverMetric4, Matrix.transpose_apply, Matrix.of_apply]
    rw [hs]
    ring
  have hG_inv_mul : unitObserverInv4 g4 p (u p) * G_u = 1 := by
    calc unitObserverInv4 g4 p (u p) * G_u
        = (E * Eᵀ) * G_u := by rw [← hEEt]
      _ = 1 := by
          have hdetE : IsUnit E.det := by
            have hd : (Eᵀ * G_u * E).det = 1 := by rw [hEtGE, Matrix.det_one]
            rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
            exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul, zero_mul] at hd; norm_num at hd
          have hmulE : ((E * Eᵀ) * G_u) * E = E := by
            calc ((E * Eᵀ) * G_u) * E = E * (Eᵀ * G_u * E) := by simp only [Matrix.mul_assoc]
              _ = E * 1 := by rw [hEtGE]
              _ = E := Matrix.mul_one E
          calc (E * Eᵀ) * G_u
              = ((E * Eᵀ) * G_u) * (E * E⁻¹) := by
                  rw [Matrix.mul_nonsing_inv E hdetE, Matrix.mul_one]
            _ = (((E * Eᵀ) * G_u) * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
            _ = E * E⁻¹ := by rw [hmulE]
            _ = 1 := Matrix.mul_nonsing_inv E hdetE
  let om_f : Fin 4 → ℝ := fun a => ∑ α : Fin 4, Em α a * curlIBPCovec4 g4 u p α
  have hK_quad : dotProduct K (G_u.mulVec K) = ∑ a : Fin 4, (om_f a) ^ 2 := by
    have hGK : G_u.mulVec K = curlIBPCovec4 g4 u p := by
      have hG_mul_inv : G_u * unitObserverInv4 g4 p (u p) = 1 := by
        have ht := congrArg Matrix.transpose hG_inv_mul
        rw [Matrix.transpose_mul, hsymG.eq,
            (unitObserverInv4_isSymm (hlor.symm p hp) (u p)).eq, Matrix.transpose_one] at ht
        exact ht
      have hK_mulVec : K = (unitObserverInv4 g4 p (u p)).mulVec (curlIBPCovec4 g4 u p) := by
        ext lam; rfl
      rw [hK_mulVec, Matrix.mulVec_mulVec, hG_mul_inv, Matrix.one_mulVec]
    rw [hGK]
    dsimp [K, om_f]
    unfold curlIBPVec4
    simp_rw [hH]
    simp only [dotProduct, Fin.sum_univ_four]
    ring
  -- Bound `∑_a (om_f a)² ≤ |S|_{G_u}² |B|_{G_u}²`.
  let S_a : Fin 4 → GenTensorVal4 2 := fun a J =>
    ∑ α : Fin 4, Em α a * obsCurvProjGen4 g4 u p (Fin.cons α J)
  have hom_eq : ∀ a : Fin 4,
      om_f a = genObserverInner4 g4 p (u p) (S_a a) (obsDeformGen4 g4 u p) := by
    intro a
    dsimp [om_f, S_a]
    unfold curlIBPCovec4
    rw [genObserverInner4_finset_sum_left]
    exact Finset.sum_congr rfl fun α _ => (genObserverInner4_smul_left _ _ _ _ _ _).symm
  have hSa_sum :
      (∑ a : Fin 4, genObserverNormSq4 g4 p (u p) (S_a a)) =
        genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) := by
    have h1 : ∀ a : Fin 4,
        genObserverNormSq4 g4 p (u p) (S_a a) =
          ∑ α : Fin 4, ∑ α' : Fin 4, Em α a * Em α' a *
            genObserverInner4 g4 p (u p)
              (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
              (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := by
      intro a
      unfold genObserverNormSq4
      dsimp [S_a]
      rw [genObserverInner4_finset_sum_left]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [genObserverInner4_smul_left,
          genObserverInner4_finset_sum_right _ (hlor.symm p hp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [genObserverInner4_smul_right (hlor.symm p hp)]
      ring
    have hrhs :
        genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
          ∑ α : Fin 4, ∑ α' : Fin 4, (∑ a : Fin 4, Em α a * Em α' a) *
            genObserverInner4 g4 p (u p)
              (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
              (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := by
      change (∑ α : Fin 4, ∑ α' : Fin 4, unitObserverInv4 g4 p (u p) α α' *
        genObserverInner4 g4 p (u p)
          (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
          (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J'))) = _
      simp_rw [hH]
    simp_rw [h1, hrhs]
    obtain ⟨M', hM'⟩ : ∃ M' : Fin 4 → Fin 4 → ℝ,
        M' = fun α α' =>
          genObserverInner4 g4 p (u p)
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := ⟨_, rfl⟩
    have hMap : ∀ α α', genObserverInner4 g4 p (u p)
        (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
        (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) = M' α α' :=
      fun α α' => congrFun (congrFun hM'.symm α) α'
    simp_rw [hMap]
    simp only [Fin.sum_univ_four]; ring
  have hom_sq_le :
      (∑ a : Fin 4, (om_f a) ^ 2) ≤
        (((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
          genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 2 := by
    have hpt : ∀ a : Fin 4,
        (om_f a) ^ 2 ≤
          genObserverNormSq4 g4 p (u p) (S_a a) *
            genObserverNormSq4 g4 p (u p) (obsDeformGen4 g4 u p) := by
      intro a
      rw [hom_eq a, ← sq_abs]
      have hcs := abs_genObserverInner4_le hlor hp hunit (S_a a) (obsDeformGen4 g4 u p)
      have hm := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      unfold genObserverNorm4 at hm
      rwa [mul_pow, Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit _),
           Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit _)] at hm
    calc ∑ a : Fin 4, (om_f a) ^ 2
        ≤ ∑ a : Fin 4, genObserverNormSq4 g4 p (u p) (S_a a) *
            genObserverNormSq4 g4 p (u p) (obsDeformGen4 g4 u p) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) *
            genObserverNormSq4 g4 p (u p) (obsDeformGen4 g4 u p) := by
          rw [← Finset.sum_mul, hSa_sum]
      _ = (((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 2 := by
          have hSn := (obsCurvProjGen4_norm_eq hU hg4 hvac u hp hunit).2.2
          have hBn := (obsDeformGen4_norm_eq hU hg4_1 hlor hu hp hunit).1
          have hSsq : genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
              (genObserverNorm4 g4 p (u p) (obsCurvProjGen4 g4 u p)) ^ 2 := by
            unfold genObserverNorm4
            exact (Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit _)).symm
          rw [hSsq, hSn, hBn]; ring
  have hrhs_nn : 0 ≤ ((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
      genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (genObserverNorm4_nonneg _ _ _ _)
  have hK_norm : Real.sqrt (dotProduct K (G_u.mulVec K)) ≤
      ((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
        genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
    rw [hK_quad, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hom_sq_le
  refine ⟨hK_norm, ?_, ?_⟩
  · intro z
    let z_f : Fin 4 → ℝ := fun a => ((Eᵀ * G_u).mulVec z) a
    have hz_id : ∀ α : Fin 4, z α = ∑ a : Fin 4, Em α a * z_f a := by
      intro α
      have h1 : E.mulVec ((Eᵀ * G_u).mulVec z) = z := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hEEt, hG_inv_mul, Matrix.one_mulVec]
      have h2 := congrFun h1 α
      dsimp [z_f, Em] at h2 ⊢
      simpa [Matrix.mulVec, dotProduct] using h2.symm
    have hpair : (∑ α : Fin 4, z α * curlIBPCovec4 g4 u p α) = ∑ a : Fin 4, z_f a * om_f a := by
      simp_rw [hz_id]
      dsimp [om_f]
      simp only [Fin.sum_univ_four]; ring
    have hzf_sq : (∑ a : Fin 4, (z_f a) ^ 2) = dotProduct z (G_u.mulVec z) := by
      have hBtB : (Eᵀ * G_u)ᵀ * (Eᵀ * G_u) = G_u := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsymG.eq]
        calc G_u * E * (Eᵀ * G_u) = G_u * ((E * Eᵀ) * G_u) := by simp only [Matrix.mul_assoc]
          _ = G_u * (unitObserverInv4 g4 p (u p) * G_u) := by rw [hEEt]
          _ = G_u * 1 := by rw [hG_inv_mul]
          _ = G_u := Matrix.mul_one G_u
      calc ∑ a : Fin 4, (z_f a) ^ 2
          = ∑ a : Fin 4, (((Eᵀ * G_u).mulVec z) a) * (((Eᵀ * G_u).mulVec z) a) :=
              Finset.sum_congr rfl fun a _ => sq _
        _ = dotProduct z ((((Eᵀ * G_u)ᵀ * (Eᵀ * G_u))).mulVec z) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_four]
              ring
        _ = dotProduct z (G_u.mulVec z) := by rw [hBtB]
    rw [hpair]
    calc |∑ a : Fin 4, z_f a * om_f a|
        ≤ Real.sqrt (∑ a : Fin 4, (z_f a) ^ 2) * Real.sqrt (∑ a : Fin 4, (om_f a) ^ 2) :=
          fin4_cauchy_schwarz z_f om_f
      _ = Real.sqrt (dotProduct z (G_u.mulVec z)) * Real.sqrt (dotProduct K (G_u.mulVec K)) := by
          rw [hzf_sq, hK_quad]
      _ ≤ Real.sqrt (dotProduct z (G_u.mulVec z)) *
            (((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
              genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) :=
          mul_le_mul_of_nonneg_left hK_norm (Real.sqrt_nonneg _)
      _ = _ := by ring
  · have hS0_nn := genObserverNormSq4_nonneg hlor hp hunit (iteratedCovRiemannGen4 g4 0 p)
    let c : ℝ := 8 * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)
    have hc_nn : 0 ≤ c := mul_nonneg (by norm_num) hS0_nn
    have hW_quad : dotProduct W (G_u.mulVec W) = c ^ 2 * dotProduct K (G_u.mulVec K) := by
      dsimp [W, c, K]
      unfold l4CurlCurrent4
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    rw [hW_quad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
    have hc_eq : c = 8 * (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 2 := by
      dsimp [c]; unfold genObserverNorm4; rw [Real.sq_sqrt hS0_nn]
    calc c * Real.sqrt (dotProduct K (G_u.mulVec K))
        ≤ c * (((1 : ℝ) / 2) * unitObserverDeformationNorm4 g4 u p *
            genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) :=
          mul_le_mul_of_nonneg_left hK_norm hc_nn
      _ = 4 * unitObserverDeformationNorm4 g4 u p *
            (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 3 := by
          rw [hc_eq]; ring

/-- Linearity of `observerInnerDrift4` in its first tensor argument over a finite weighted sum. -/
private lemma observerInnerDrift4_finset_sum_left {ι : Type*} (s : Finset ι)
    (g4 : Sym2Field4) (u : SpacetimePt4 → Fin 4 → ℝ) (p : SpacetimePt4) (lam : Fin 4)
    (c : ι → ℝ) :
    ∀ {r : ℕ} (A : ι → GenTensorVal4 r) (B : GenTensorVal4 r),
      (∑ i ∈ s, c i * observerInnerDrift4 g4 u p lam (A i) B) =
        observerInnerDrift4 g4 u p lam (fun I => ∑ i ∈ s, c i * A i I) B
  | 0, _, _ => by simp [observerInnerDrift4]
  | _ + 1, A, B => by
      simp_rw [observerInnerDrift4_succ, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [genObserverInner4_finset_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [genObserverInner4_smul_left]
        ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [← observerInnerDrift4_finset_sum_left s g4 u p lam c
          (fun i J => A i (Fin.cons α J)) (fun J' => B (Fin.cons α' J')), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact Christoffel-free expansion of `∑_λ (∇_λ K)^λ` and principal curl evaluation
`P_curl = (1 / 8) |F₀|_{G_u}²` in 4D Einstein vacuum. -/
private lemma curlIBPVec4_covDiv_decomp {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hu : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => u q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    let E_divS : ℝ :=
      ∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
        genObserverInner4 g4 p (u p)
          (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
          (obsDeformGen4 g4 u p)
    let E_deform : ℝ :=
      2 * (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam) *
            (∑ α : Fin 4, u p α * curlIBPCovec4 g4 u p α) +
      2 * ∑ α : Fin 4, (∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) *
            curlIBPCovec4 g4 u p α
    let E_drift : ℝ :=
      ∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
        observerInnerDrift4 g4 u p lam
          (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
          (obsDeformGen4 g4 u p)
    (∑ lam : Fin 4, covDerivVec4 g4 (curlIBPVec4 g4 u) p lam lam) =
      ((1 : ℝ) / 8) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) +
        E_divS + E_deform + E_drift := by
  intro E_divS E_deform E_drift
  have hlor := hvac.lorentzian
  have hsym := hlor.symm p hp
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  have hu_1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun q => u q μ) U :=
    fun μ => (hu μ).of_le (by decide)
  have hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p :=
    fun μ => differentiableAt_of_contDiffOn hU (le_refl 1) (hu_1 μ) hp
  have hF0_cd : ∀ I : Fin 4 → Fin 4, ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 0 q I) U :=
    contDiffOn_iteratedCovRiemannGen4 hU hlor 0 1 hg4
  have hF0_diff : ∀ I : Fin 4 → Fin 4,
      DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 0 q I) p :=
    fun I => differentiableAt_of_contDiffOn hU (le_refl 1) (hF0_cd I) hp
  have hS_diff : ∀ I : Fin 3 → Fin 4, DifferentiableAt ℝ (fun q => obsCurvProjGen4 g4 u q I) p := by
    intro I
    unfold obsCurvProjGen4 observerCurvProj4
    refine DifferentiableAt.fun_sum fun δ _ => ?_
    exact (hF0_diff ![I 0, I 1, I 2, δ]).fun_mul (hu_diff δ)
  have hB_diff : ∀ J : Fin 2 → Fin 4, DifferentiableAt ℝ (fun q => obsDeformGen4 g4 u q J) p := by
    intro J
    have hom_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => loweredVecField4 g4 u q μ) U := fun μ =>
      ContDiffOn.sum fun ρ _ => ((hg4 μ ρ).of_le (by decide)).mul (hu ρ)
    have hΓ_cd := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
    have hB_cd : ContDiffOn ℝ 1 (fun q => obsDeformGen4 g4 u q J) U := by
      unfold obsDeformGen4 covDerivCovec4
      refine (contDiffOn_pderivE4 hU (n := 1) (hom_cd (J 1)) (J 0)).sub
        (ContDiffOn.sum fun ρ _ => ?_)
      exact ((hΓ_cd ρ (J 0) (J 1)).of_le (by decide)).mul ((hom_cd ρ).of_le (by decide))
    exact differentiableAt_of_contDiffOn hU (le_refl 1) hB_cd hp
  have hom_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun q => curlIBPCovec4 g4 u q α) p :=
    fun α => differentiableAt_genObserverInner4 hU hg4_1 hlor hp hu_diff
      (fun J => hS_diff (Fin.cons α J)) hB_diff
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg4_1 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hGinv_diff : ∀ lam α : Fin 4,
      DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) lam α) p := fun lam α =>
    (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd lam α) hp).fun_add
      (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff lam)).fun_mul (hu_diff α))
  let P_curl : ℝ :=
    ∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
      genObserverInner4 g4 p (u p)
        (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
        (fun J' => covDerivGen4 g4 (obsDeformGen4 g4 u) p (Fin.cons lam J'))
  have hK_div :
      (∑ lam : Fin 4, covDerivVec4 g4 (curlIBPVec4 g4 u) p lam lam) =
        P_curl + E_divS + E_deform + E_drift := by
    have hpd_K : ∀ lam : Fin 4,
        pderivE4 lam (fun q => curlIBPVec4 g4 u q lam) p =
          ∑ α : Fin 4,
            (pderivE4 lam (fun q => unitObserverInv4 g4 q (u q) lam α) p *
               curlIBPCovec4 g4 u p α +
             unitObserverInv4 g4 p (u p) lam α *
               pderivE4 lam (fun q => curlIBPCovec4 g4 u q α) p) := by
      intro lam
      unfold curlIBPVec4
      rw [pderivE4_finset_sum Finset.univ fun α _ => (hGinv_diff lam α).fun_mul (hom_diff α)]
      exact Finset.sum_congr rfl fun α _ => pderivE4_mul (hGinv_diff lam α) (hom_diff α) lam
    have hslice_S : ∀ lam α : Fin 4, ∀ J : Fin 2 → Fin 4,
        covDerivGen4 g4 (fun q J' => obsCurvProjGen4 g4 u q (Fin.cons α J')) p (Fin.cons lam J) =
          covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)) +
            ∑ κ : Fin 4, christoffel4 g4 p κ lam α * obsCurvProjGen4 g4 u p (Fin.cons κ J) := by
      intro lam α J
      rw [covDerivGen4_cons, covDerivGen4_cons, Fin.sum_univ_three, Fin.sum_univ_two]
      have hu0 : ∀ κ : Fin 4,
          Function.update (Fin.cons α J : Fin 3 → Fin 4) 0 κ = (Fin.cons κ J : Fin 3 → Fin 4) := by
        intro κ; ext m; fin_cases m <;> rfl
      have hu1 : ∀ κ : Fin 4,
          Function.update (Fin.cons α J : Fin 3 → Fin 4) 1 κ =
            (Fin.cons α (Function.update J 0 κ) : Fin 3 → Fin 4) := by
        intro κ; ext m; fin_cases m <;> rfl
      have hu2 : ∀ κ : Fin 4,
          Function.update (Fin.cons α J : Fin 3 → Fin 4) 2 κ =
            (Fin.cons α (Function.update J 1 κ) : Fin 3 → Fin 4) := by
        intro κ; ext m; fin_cases m <;> rfl
      have hc0 : (Fin.cons α J : Fin 3 → Fin 4) 0 = α := rfl
      have hc1 : (Fin.cons α J : Fin 3 → Fin 4) 1 = J 0 := rfl
      have hc2 : (Fin.cons α J : Fin 3 → Fin 4) 2 = J 1 := rfl
      simp_rw [hu0, hu1, hu2, hc0, hc1, hc2]
      ring
    have hpd_om : ∀ lam α : Fin 4,
        pderivE4 lam (fun q => curlIBPCovec4 g4 u q α) p =
          (genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
            (obsDeformGen4 g4 u p) +
          (∑ κ : Fin 4, christoffel4 g4 p κ lam α * curlIBPCovec4 g4 u p κ) +
          genObserverInner4 g4 p (u p)
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (obsDeformGen4 g4 u) p (Fin.cons lam J'))) +
          observerInnerDrift4 g4 u p lam
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (obsDeformGen4 g4 u p) := by
      intro lam α
      change pderivE4 lam (fun q => genObserverInner4 g4 q (u q)
        (fun J => obsCurvProjGen4 g4 u q (Fin.cons α J)) (obsDeformGen4 g4 u q)) p = _
      rw [pderivE4_genObserverInner4_eq hU hg4_1 hlor hp hu_diff lam
            (fun J => hS_diff (Fin.cons α J)) hB_diff]
      have hsl : genObserverInner4 g4 p (u p)
          (fun J => covDerivGen4 g4 (fun q J' => obsCurvProjGen4 g4 u q (Fin.cons α J')) p
            (Fin.cons lam J))
          (obsDeformGen4 g4 u p) =
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
            (obsDeformGen4 g4 u p) +
          ∑ κ : Fin 4, christoffel4 g4 p κ lam α * curlIBPCovec4 g4 u p κ := by
        have hfn : (fun J => covDerivGen4 g4
            (fun q J' => obsCurvProjGen4 g4 u q (Fin.cons α J')) p (Fin.cons lam J)) =
            fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)) +
              ∑ κ : Fin 4, christoffel4 g4 p κ lam α * obsCurvProjGen4 g4 u p (Fin.cons κ J) := by
          ext J; exact hslice_S lam α J
        rw [hfn, genObserverInner4_add_left, genObserverInner4_finset_sum_left]
        congr 1
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [genObserverInner4_smul_left]
        rfl
      rw [hsl]
    obtain ⟨IS, hIS⟩ : ∃ IS : Fin 4 → Fin 4 → ℝ,
        IS = fun lam α =>
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
            (obsDeformGen4 g4 u p) := ⟨_, rfl⟩
    obtain ⟨IB, hIB⟩ : ∃ IB : Fin 4 → Fin 4 → ℝ,
        IB = fun lam α =>
          genObserverInner4 g4 p (u p)
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (obsDeformGen4 g4 u) p (Fin.cons lam J')) := ⟨_, rfl⟩
    obtain ⟨ID, hID⟩ : ∃ ID : Fin 4 → Fin 4 → ℝ,
        ID = fun lam α =>
          observerInnerDrift4 g4 u p lam
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (obsDeformGen4 g4 u p) := ⟨_, rfl⟩
    have hIS_ap : ∀ lam α, genObserverInner4 g4 p (u p)
        (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
        (obsDeformGen4 g4 u p) = IS lam α := fun lam α => congrFun (congrFun hIS.symm lam) α
    have hIB_ap : ∀ lam α, genObserverInner4 g4 p (u p)
        (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
        (fun J' => covDerivGen4 g4 (obsDeformGen4 g4 u) p (Fin.cons lam J')) = IB lam α :=
      fun lam α => congrFun (congrFun hIB.symm lam) α
    have hID_ap : ∀ lam α, observerInnerDrift4 g4 u p lam
        (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
        (obsDeformGen4 g4 u p) = ID lam α := fun lam α => congrFun (congrFun hID.symm lam) α
    obtain ⟨Ginv, hGinv⟩ : ∃ Ginv : Fin 4 → Fin 4 → ℝ,
        Ginv = fun a b => unitObserverInv4 g4 p (u p) a b := ⟨_, rfl⟩
    have hGinv_ap : ∀ a b : Fin 4, unitObserverInv4 g4 p (u p) a b = Ginv a b :=
      fun a b => congrFun (congrFun hGinv.symm a) b
    obtain ⟨du, hdu⟩ : ∃ du : Fin 4 → Fin 4 → ℝ,
        du = fun lam α => covDerivVec4 g4 u p lam α := ⟨_, rfl⟩
    have hdu_ap : ∀ lam α : Fin 4, covDerivVec4 g4 u p lam α = du lam α :=
      fun lam α => congrFun (congrFun hdu.symm lam) α
    obtain ⟨om, hom⟩ : ∃ om : Fin 4 → ℝ, om = curlIBPCovec4 g4 u p := ⟨_, rfl⟩
    have hom_ap : ∀ α : Fin 4, curlIBPCovec4 g4 u p α = om α :=
      fun α => congrFun hom.symm α
    obtain ⟨Γ0, hΓ0⟩ : ∃ Γ0 : Fin 4 → Fin 4 → Fin 4 → ℝ, Γ0 = christoffel4 g4 p := ⟨_, rfl⟩
    have hΓ0_ap : ∀ a b c : Fin 4, christoffel4 g4 p a b c = Γ0 a b c :=
      fun a b c => congrFun (congrFun (congrFun hΓ0.symm a) b) c
    obtain ⟨u0, hu0⟩ : ∃ u0 : Fin 4 → ℝ, u0 = u p := ⟨_, rfl⟩
    have hu0_ap : ∀ α : Fin 4, u p α = u0 α := fun α => congrFun hu0.symm α
    have hlhs_step : ∀ lam : Fin 4,
        covDerivVec4 g4 (curlIBPVec4 g4 u) p lam lam =
        (∑ α : Fin 4,
          (((2 * du lam lam * u0 α + 2 * u0 lam * du lam α) -
              (∑ μ : Fin 4, Ginv lam μ * Γ0 α lam μ) -
              (∑ ν : Fin 4, Ginv ν α * Γ0 lam lam ν)) *
             om α +
           Ginv lam α *
             ((IS lam α + (∑ κ : Fin 4, Γ0 κ lam α * om κ) +
                 IB lam α) + ID lam α))) +
          ∑ ν : Fin 4, Γ0 lam lam ν *
            (∑ α : Fin 4, Ginv ν α * om α) := by
      intro lam
      change pderivE4 lam (fun q => curlIBPVec4 g4 u q lam) p +
        ∑ ν : Fin 4, christoffel4 g4 p lam lam ν * curlIBPVec4 g4 u p ν = _
      rw [hpd_K lam]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [pderivE4_unitObserverInv4_eq hU hg4_1 hlor hp hu_diff lam lam α,
            hpd_om lam α, hIS_ap lam α, hIB_ap lam α, hID_ap lam α]
        simp_rw [hGinv_ap, hdu_ap, hom_ap, hΓ0_ap, hu0_ap]
      · refine Finset.sum_congr rfl fun ν _ => ?_
        unfold curlIBPVec4
        simp_rw [hGinv_ap, hom_ap, hΓ0_ap]
    simp_rw [hlhs_step]
    dsimp only [P_curl, E_divS, E_deform, E_drift]
    have hrhs_step :
        (∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
          genObserverInner4 g4 p (u p)
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (fun J' => covDerivGen4 g4 (obsDeformGen4 g4 u) p (Fin.cons lam J'))) +
        (∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
          genObserverInner4 g4 p (u p)
            (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
            (obsDeformGen4 g4 u p)) +
        (2 * (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam) *
            (∑ α : Fin 4, u p α * curlIBPCovec4 g4 u p α) +
         2 * ∑ α : Fin 4,
            (∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) *
            curlIBPCovec4 g4 u p α) +
        (∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
          observerInnerDrift4 g4 u p lam
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (obsDeformGen4 g4 u p)) =
        (∑ lam : Fin 4, ∑ α : Fin 4, Ginv lam α * IB lam α) +
        (∑ lam : Fin 4, ∑ α : Fin 4, Ginv lam α * IS lam α) +
        (2 * (∑ lam : Fin 4, du lam lam) *
            (∑ α : Fin 4, u0 α * om α) +
         2 * ∑ α : Fin 4,
            (∑ lam : Fin 4, u0 lam * du lam α) *
            om α) +
        (∑ lam : Fin 4, ∑ α : Fin 4, Ginv lam α * ID lam α) := by
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hGinv_ap lam α, hIB_ap lam α]
      · refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hGinv_ap lam α, hIS_ap lam α]
      · simp_rw [hdu_ap, hom_ap, hu0_ap]
      · refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hGinv_ap lam α, hID_ap lam α]
    rw [hrhs_step]
    have hper_lam : ∀ lam : Fin 4,
        (∑ α : Fin 4,
          (((2 * du lam lam * u0 α + 2 * u0 lam * du lam α) -
              (∑ μ : Fin 4, Ginv lam μ * Γ0 α lam μ) -
              (∑ ν : Fin 4, Ginv ν α * Γ0 lam lam ν)) *
             om α +
           Ginv lam α *
             ((IS lam α + (∑ κ : Fin 4, Γ0 κ lam α * om κ) +
                 IB lam α) + ID lam α))) +
          ∑ ν : Fin 4, Γ0 lam lam ν *
            (∑ α : Fin 4, Ginv ν α * om α) =
        (∑ α : Fin 4, Ginv lam α * IB lam α) +
        (∑ α : Fin 4, Ginv lam α * IS lam α) +
        (2 * du lam lam * (∑ α : Fin 4, u0 α * om α) +
         ∑ α : Fin 4, 2 * u0 lam * du lam α * om α) +
        (∑ α : Fin 4, Ginv lam α * ID lam α) := by
      intro lam
      have hc1 : (∑ α : Fin 4, (∑ μ : Fin 4, Ginv lam μ * Γ0 α lam μ) * om α) =
          ∑ α : Fin 4, Ginv lam α * (∑ κ : Fin 4, Γ0 κ lam α * om κ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun κ _ => by ring
      have hc2 : (∑ α : Fin 4, (∑ ν : Fin 4, Ginv ν α * Γ0 lam lam ν) * om α) =
          ∑ ν : Fin 4, Γ0 lam lam ν * (∑ α : Fin 4, Ginv ν α * om α) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
      have hexp :
          (∑ α : Fin 4,
            (((2 * du lam lam * u0 α + 2 * u0 lam * du lam α) -
                (∑ μ : Fin 4, Ginv lam μ * Γ0 α lam μ) -
                (∑ ν : Fin 4, Ginv ν α * Γ0 lam lam ν)) *
               om α +
             Ginv lam α *
               ((IS lam α + (∑ κ : Fin 4, Γ0 κ lam α * om κ) +
                   IB lam α) + ID lam α))) =
          (∑ α : Fin 4, 2 * du lam lam * (u0 α * om α)) +
          (∑ α : Fin 4, 2 * u0 lam * du lam α * om α) -
          (∑ α : Fin 4, (∑ μ : Fin 4, Ginv lam μ * Γ0 α lam μ) * om α) -
          (∑ α : Fin 4, (∑ ν : Fin 4, Ginv ν α * Γ0 lam lam ν) * om α) +
          (∑ α : Fin 4, Ginv lam α * IS lam α) +
          (∑ α : Fin 4, Ginv lam α * (∑ κ : Fin 4, Γ0 κ lam α * om κ)) +
          (∑ α : Fin 4, Ginv lam α * IB lam α) +
          (∑ α : Fin 4, Ginv lam α * ID lam α) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hexp, ← Finset.mul_sum, hc1, hc2]
      ring
    simp_rw [hper_lam]
    have hdeform_sum :
        (∑ lam : Fin 4, (2 * du lam lam * (∑ α : Fin 4, u0 α * om α) +
          ∑ α : Fin 4, 2 * u0 lam * du lam α * om α)) =
        2 * (∑ lam : Fin 4, du lam lam) * (∑ α : Fin 4, u0 α * om α) +
        2 * ∑ α : Fin 4, (∑ lam : Fin 4, u0 lam * du lam α) * om α := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, ← Finset.mul_sum]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => by ring
    simp only [Finset.sum_add_distrib, hdeform_sum]
  have hP_curl :
      P_curl = ((1 : ℝ) / 8) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) := by
    have hG_sym : ∀ a b : Fin 4, unitObserverInv4 g4 p (u p) a b = unitObserverInv4 g4 p (u p) b a :=
      fun a b => congrFun (congrFun (unitObserverInv4_isSymm hsym (u p)).eq b) a
    let B2 := covDerivCovec4 g4 (loweredVecField4 g4 u)
    have hP_exp : P_curl =
        ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
          unitObserverInv4 g4 p (u p) lam α *
            unitObserverInv4 g4 p (u p) β β' *
            unitObserverInv4 g4 p (u p) γ γ' *
            observerCurvProj4 g4 p (u p) α β γ *
            covDeriv2Tensor4 g4 B2 p lam β' γ' := by
      dsimp only [P_curl]
      unfold genObserverInner4
      dsimp only [genMatrixInner4]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
      rw [covDerivGen4_obsDeformGen4_eq]
      change unitObserverInv4 g4 p (u p) lam α *
          (unitObserverInv4 g4 p (u p) β β' *
            (unitObserverInv4 g4 p (u p) γ γ' *
              (observerCurvProj4 g4 p (u p) α β γ *
                covDeriv2Tensor4 g4 B2 p lam β' γ'))) = _
      ring
    have hP_swap : P_curl =
        - ∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
            unitObserverInv4 g4 p (u p) lam α *
              unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' *
              observerCurvProj4 g4 p (u p) α β γ *
              covDeriv2Tensor4 g4 B2 p β' lam γ' := by
      rw [hP_exp, ← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      let P2 := Fin 4 × Fin 4
      let P4 := P2 × P2
      have hL2 : ∀ f : P2 → ℝ, (∑ x : Fin 4, ∑ y : Fin 4, f (x, y)) = ∑ q : P2, f q :=
        fun _ => (Fintype.sum_prod_type _).symm
      let f1 : P4 → ℝ := fun q =>
        ∑ γ : Fin 4, ∑ γ' : Fin 4,
          unitObserverInv4 g4 p (u p) q.1.1 q.1.2 *
            unitObserverInv4 g4 p (u p) q.2.1 q.2.2 *
            unitObserverInv4 g4 p (u p) γ γ' *
            observerCurvProj4 g4 p (u p) q.1.2 q.2.1 γ *
            covDeriv2Tensor4 g4 B2 p q.1.1 q.2.2 γ'
      let f2 : P4 → ℝ := fun q =>
        ∑ γ : Fin 4, ∑ γ' : Fin 4,
          - (unitObserverInv4 g4 p (u p) q.1.1 q.1.2 *
              unitObserverInv4 g4 p (u p) q.2.1 q.2.2 *
              unitObserverInv4 g4 p (u p) γ γ' *
              observerCurvProj4 g4 p (u p) q.1.2 q.2.1 γ *
              covDeriv2Tensor4 g4 B2 p q.2.2 q.1.1 γ')
      have hsum : ∀ F : P4 → ℝ,
          (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, F ((lam, α), (β, β'))) =
            ∑ q : P4, F q := by
        intro F
        trans (∑ p1 : P2, ∑ p2 : P2, F (p1, p2))
        · rw [← hL2]
          exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ =>
            hL2 (fun p2 : P2 => F ((lam, α), p2))
        · exact (Fintype.sum_prod_type F).symm
      change (∑ lam, ∑ α, ∑ β, ∑ β', f1 ((lam, α), (β, β'))) =
        ∑ lam, ∑ α, ∑ β, ∑ β', f2 ((lam, α), (β, β'))
      rw [hsum f1, hsum f2]
      let eSwap : P4 ≃ P4 :=
        { toFun := fun ⟨⟨lam, α⟩, ⟨β, β'⟩⟩ => ⟨⟨β', β⟩, ⟨α, lam⟩⟩
          invFun := fun ⟨⟨lam, α⟩, ⟨β, β'⟩⟩ => ⟨⟨β', β⟩, ⟨α, lam⟩⟩
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← Equiv.sum_comp eSwap]
      refine Finset.sum_congr rfl fun ⟨⟨lam, α⟩, ⟨β, β'⟩⟩ _ => ?_
      dsimp [eSwap, f1, f2]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => ?_
      have hskew : observerCurvProj4 g4 p (u p) β α γ = - observerCurvProj4 g4 p (u p) α β γ :=
        obsCurvProjGen4_skew hU hg4 hlor u hp β α γ
      rw [hG_sym β' β, hG_sym α lam, hskew]
      ring
    have h2P : 2 * P_curl = curvProjObserverNormSq4 g4 p (u p) := by
      have hadd : 2 * P_curl =
          (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
            unitObserverInv4 g4 p (u p) lam α *
              unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' *
              observerCurvProj4 g4 p (u p) α β γ *
              covDeriv2Tensor4 g4 B2 p lam β' γ') -
          (∑ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
            unitObserverInv4 g4 p (u p) lam α *
              unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' *
              observerCurvProj4 g4 p (u p) α β γ *
              covDeriv2Tensor4 g4 B2 p β' lam γ') := by
        linarith [hP_exp, hP_swap]
      rw [hadd, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      unfold curvProjObserverNormSq4
      refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ' _ => Finset.sum_congr rfl fun γ _ => ?_
      have hcurl := covCurl_observerDeformation_eq_curvProj4 hU hg4 hlor hu hp lam β' γ'
      dsimp only [B2] at hcurl ⊢
      rw [hG_sym β' β, hG_sym γ' γ]
      calc unitObserverInv4 g4 p (u p) lam α * unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' * observerCurvProj4 g4 p (u p) α β γ *
              covDeriv2Tensor4 g4 B2 p lam β' γ' -
            unitObserverInv4 g4 p (u p) lam α * unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' * observerCurvProj4 g4 p (u p) α β γ *
              covDeriv2Tensor4 g4 B2 p β' lam γ'
          = unitObserverInv4 g4 p (u p) lam α * unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' * observerCurvProj4 g4 p (u p) α β γ *
              (covDeriv2Tensor4 g4 B2 p lam β' γ' - covDeriv2Tensor4 g4 B2 p β' lam γ') := by ring
        _ = unitObserverInv4 g4 p (u p) lam α * unitObserverInv4 g4 p (u p) β β' *
              unitObserverInv4 g4 p (u p) γ γ' *
              observerCurvProj4 g4 p (u p) lam β' γ' *
              observerCurvProj4 g4 p (u p) α β γ := by
              rw [hcurl]; ring
    obtain ⟨hS1, hS2, _⟩ := obsCurvProjGen4_norm_eq hU hg4 hvac u hp hunit
    linarith
  rw [hK_div, hP_curl]

/-- **Exact Christoffel-Free 4D Vacuum `L⁴` Curl Divergence Inequality**:
On any open `C³` 4D Einstein vacuum domain `(U, g4)` and for any `C²` unit timelike observer field
`u` on `U` (`g(u, u) = -1`), the smooth current `W^λ = l4CurlCurrent4 g4 u` satisfies
`|F₀(p)|_{G_u}⁴ ≤ ∑_λ (∇_λ W)^λ(p) + 40 |∇u(p)|_{G_u} |F₀(p)|_{G_u}² |F₁(p)|_{G_u}
                  + 152 |∇u(p)|_{G_u}² |F₀(p)|_{G_u}³`. -/
theorem vacuum4_l4_curl_covDiv_le {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {u : SpacetimePt4 → Fin 4 → ℝ} (hu : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => u q μ) U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hunit : dotProduct (u p) ((g4 p).mulVec (u p)) = -1) :
    (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 4 ≤
      (∑ lam : Fin 4, covDerivVec4 g4 (l4CurlCurrent4 g4 u) p lam lam) +
      40 * unitObserverDeformationNorm4 g4 u p *
        (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 2 *
        genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p) +
      152 * (unitObserverDeformationNorm4 g4 u p) ^ 2 *
        (genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)) ^ 3 := by
  have hlor := hvac.lorentzian
  have hsym := hlor.symm p hp
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  have hu_1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun q => u q μ) U :=
    fun μ => (hu μ).of_le (by decide)
  have hu_don : ∀ μ : Fin 4, DifferentiableOn ℝ (fun q => u q μ) U :=
    fun μ => (hu_1 μ).differentiableOn one_ne_zero
  have hu_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun q => u q μ) p :=
    fun μ => differentiableAt_of_contDiffOn hU (le_refl 1) (hu_1 μ) hp
  have hF0_cd : ∀ I : Fin 4 → Fin 4, ContDiffOn ℝ 1 (fun q => iteratedCovRiemannGen4 g4 0 q I) U :=
    contDiffOn_iteratedCovRiemannGen4 hU hlor 0 1 hg4
  have hF0_diff : ∀ I : Fin 4 → Fin 4,
      DifferentiableAt ℝ (fun q => iteratedCovRiemannGen4 g4 0 q I) p :=
    fun I => differentiableAt_of_contDiffOn hU (le_refl 1) (hF0_cd I) hp
  have hS_diff : ∀ I : Fin 3 → Fin 4, DifferentiableAt ℝ (fun q => obsCurvProjGen4 g4 u q I) p := by
    intro I
    unfold obsCurvProjGen4 observerCurvProj4
    refine DifferentiableAt.fun_sum fun δ _ => ?_
    exact (hF0_diff ![I 0, I 1, I 2, δ]).fun_mul (hu_diff δ)
  have hB_diff : ∀ J : Fin 2 → Fin 4, DifferentiableAt ℝ (fun q => obsDeformGen4 g4 u q J) p := by
    intro J
    have hom_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun q => loweredVecField4 g4 u q μ) U := fun μ =>
      ContDiffOn.sum fun ρ _ => ((hg4 μ ρ).of_le (by decide)).mul (hu ρ)
    have hΓ_cd := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).1
    have hB_cd : ContDiffOn ℝ 1 (fun q => obsDeformGen4 g4 u q J) U := by
      unfold obsDeformGen4 covDerivCovec4
      refine (contDiffOn_pderivE4 hU (n := 1) (hom_cd (J 1)) (J 0)).sub
        (ContDiffOn.sum fun ρ _ => ?_)
      exact ((hΓ_cd ρ (J 0) (J 1)).of_le (by decide)).mul ((hom_cd ρ).of_le (by decide))
    exact differentiableAt_of_contDiffOn hU (le_refl 1) hB_cd hp
  have hom_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun q => curlIBPCovec4 g4 u q α) p :=
    fun α => differentiableAt_genObserverInner4 hU hg4_1 hlor hp hu_diff
      (fun J => hS_diff (Fin.cons α J)) hB_diff
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun q => (g4 q)⁻¹ a b) U :=
    contDiffOn_inv_matrix4 hg4_1 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hGinv_diff : ∀ lam α : Fin 4,
      DifferentiableAt ℝ (fun q => unitObserverInv4 g4 q (u q) lam α) p := fun lam α =>
    (differentiableAt_of_contDiffOn hU (le_refl 1) (hinv_cd lam α) hp).fun_add
      (((differentiableAt_const (2 : ℝ)).fun_mul (hu_diff lam)).fun_mul (hu_diff α))
  have hK_diff : ∀ lam : Fin 4, DifferentiableAt ℝ (fun q => curlIBPVec4 g4 u q lam) p :=
    fun lam => DifferentiableAt.fun_sum fun α _ => (hGinv_diff lam α).fun_mul (hom_diff α)
  have hS0_diff : DifferentiableAt ℝ
      (fun q => genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) p :=
    differentiableAt_genObserverInner4 hU hg4_1 hlor hp hu_diff hF0_diff hF0_diff
  have hW_div :
      (∑ lam : Fin 4, covDerivVec4 g4 (l4CurlCurrent4 g4 u) p lam lam) =
        8 * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) *
          (∑ lam : Fin 4, covDerivVec4 g4 (curlIBPVec4 g4 u) p lam lam) +
        8 * ∑ lam : Fin 4, curlIBPVec4 g4 u p lam *
          pderivE4 lam (fun q => genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) p := by
    have hpt : ∀ lam : Fin 4,
        pderivE4 lam (fun q => l4CurlCurrent4 g4 u q lam) p =
          8 * pderivE4 lam
                (fun q => genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) p *
              curlIBPVec4 g4 u p lam +
          8 * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) *
              pderivE4 lam (fun q => curlIBPVec4 g4 u q lam) p := by
      intro lam
      change pderivE4 lam (fun q =>
        ((8 : ℝ) * genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) *
          curlIBPVec4 g4 u q lam) p = _
      rw [pderivE4_mul ((differentiableAt_const (8 : ℝ)).fun_mul hS0_diff) (hK_diff lam) lam,
          pderivE4_const_mul]
    unfold covDerivVec4
    simp_rw [hpt]
    unfold l4CurlCurrent4
    simp only [Fin.sum_univ_four]
    ring
  let E_divS : ℝ :=
    ∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
      genObserverInner4 g4 p (u p)
        (fun J => covDerivGen4 g4 (obsCurvProjGen4 g4 u) p (Fin.cons lam (Fin.cons α J)))
        (obsDeformGen4 g4 u p)
  let E_deform : ℝ :=
    2 * (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam) *
          (∑ α : Fin 4, u p α * curlIBPCovec4 g4 u p α) +
    2 * ∑ α : Fin 4, (∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) *
          curlIBPCovec4 g4 u p α
  let E_drift : ℝ :=
    ∑ lam : Fin 4, ∑ α : Fin 4, unitObserverInv4 g4 p (u p) lam α *
      observerInnerDrift4 g4 u p lam
        (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
        (obsDeformGen4 g4 u p)
  have hK_decomp :
      (∑ lam : Fin 4, covDerivVec4 g4 (curlIBPVec4 g4 u) p lam lam) =
        ((1 : ℝ) / 8) * genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) +
          E_divS + E_deform + E_drift :=
    curlIBPVec4_covDiv_decomp hU hg4 hvac hu hp hunit
  -- 4. Bound the four lower-order error terms `E_divS`, `E_deform`, `E_drift`, and `K · ∂(|F₀|²)`.
  let F₀ : ℝ := genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p)
  let F₁ : ℝ := genObserverNorm4 g4 p (u p) (iteratedCovRiemannGen4 g4 1 p)
  let D_u : ℝ := unitObserverDeformationNorm4 g4 u p
  have hF₀_nn : 0 ≤ F₀ := genObserverNorm4_nonneg _ _ _ _
  have hF₁_nn : 0 ≤ F₁ := genObserverNorm4_nonneg _ _ _ _
  have hDu_nn : 0 ≤ D_u := Real.sqrt_nonneg _
  have hS0_eq_sq : genObserverNormSq4 g4 p (u p) (iteratedCovRiemannGen4 g4 0 p) = F₀ ^ 2 := by
    dsimp [F₀]; unfold genObserverNorm4
    exact (Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit _)).symm
  obtain ⟨hK_norm, hom_pair, _⟩ :=
    curlIBPVec4_and_l4CurlCurrent4_norm_le hU hg4 hvac hu_don hp hunit
  -- 4a. `|E_divS| ≤ 4 D_u F₁ + 4 D_u² F₀`.
  have hE_divS_le : |E_divS| ≤ 4 * D_u * F₁ + 4 * D_u ^ 2 * F₀ := by
    have hrewrite : E_divS =
        genObserverInner4 g4 p (u p)
          (traceHead2Val4 (fun lam α => unitObserverInv4 g4 p (u p) lam α)
            (covDerivGen4 g4 (obsCurvProjGen4 g4 u) p))
          (obsDeformGen4 g4 u p) := by
      unfold traceHead2Val4
      rw [genObserverInner4_finset_sum_left]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [genObserverInner4_finset_sum_left]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [genObserverInner4_smul_left]
    rw [hrewrite]
    calc |genObserverInner4 g4 p (u p) _ _|
        ≤ genObserverNorm4 g4 p (u p)
            (traceHead2Val4 (fun lam α => unitObserverInv4 g4 p (u p) lam α)
              (covDerivGen4 g4 (obsCurvProjGen4 g4 u) p)) *
          genObserverNorm4 g4 p (u p) (obsDeformGen4 g4 u p) :=
          abs_genObserverInner4_le hlor hp hunit _ _
      _ ≤ (2 * (2 * F₁ + 2 * D_u * F₀)) * D_u := by
          refine mul_le_mul ?_
            (le_of_eq (obsDeformGen4_norm_eq hU hg4_1 hlor hu_don hp hunit).2)
            (genObserverNorm4_nonneg _ _ _ _) (by positivity)
          exact le_trans (genObserverNorm4_traceHead2_unitObserverInv4_le hlor hp hunit _)
            (mul_le_mul_of_nonneg_left
              (covDerivGen4_obsCurvProjGen4_norm_le hU hg4 hlor hu_1 hp hunit) (by norm_num))
      _ = 4 * D_u * F₁ + 4 * D_u ^ 2 * F₀ := by ring
  -- Adapted frame `E` for `E_deform` and `E_drift`.
  obtain ⟨E, _, hE_col0, hEEt, _, _, _⟩ := exists_adaptedLorentzianFrame4 hlor hp hunit
  let Em : Fin 4 → Fin 4 → ℝ := fun α a => E α a
  have hH : ∀ α β : Fin 4, unitObserverInv4 g4 p (u p) α β = ∑ a : Fin 4, Em α a * Em β a := by
    intro α β
    simpa [Em, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt.symm α) β
  let G_u := unitObserverMetric4 g4 p (u p)
  let w_a : Fin 4 → Fin 4 → ℝ := fun a μ => ∑ lam : Fin 4, Em lam a * covDerivVec4 g4 u p lam μ
  have hwa_sum :
      (∑ a : Fin 4, dotProduct (w_a a) (G_u.mulVec (w_a a))) = D_u ^ 2 := by
    have hsum_raw :
        (∑ a : Fin 4, dotProduct (w_a a) (G_u.mulVec (w_a a))) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            unitObserverInv4 g4 p (u p) α β * G_u μ ν *
              covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν := by
      dsimp [w_a]
      simp_rw [hH]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
    have hnn_D : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        unitObserverInv4 g4 p (u p) α β * G_u μ ν *
          covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν := by
      rw [← hsum_raw]
      exact Finset.sum_nonneg fun a _ =>
        unitObserverMetric4_quad_nonneg hlor hp hunit (w_a a)
    dsimp [D_u]
    unfold unitObserverDeformationNorm4
    change _ = (Real.sqrt (∑ α, ∑ β, ∑ μ, ∑ ν,
      unitObserverInv4 g4 p (u p) α β * G_u μ ν *
        covDerivVec4 g4 u p α μ * covDerivVec4 g4 u p β ν)) ^ 2
    rw [Real.sq_sqrt hnn_D, hsum_raw]
  -- 4b. `|E_deform| ≤ 3 D_u² F₀`.
  have hE_deform_le : |E_deform| ≤ 3 * D_u ^ 2 * F₀ := by
    have hu_Gnorm : Real.sqrt (dotProduct (u p) (G_u.mulVec (u p))) = 1 := by
      have h1 : dotProduct (u p) (G_u.mulVec (u p)) =
          dotProduct (u p) ((g4 p).mulVec (u p)) +
            2 * (dotProduct (u p) ((g4 p).mulVec (u p))) ^ 2 := by
        dsimp [G_u]; unfold unitObserverMetric4 unitObserverCovec4
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]; ring
      rw [h1, hunit]; norm_num
    have hw0_eq : (fun α => ∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) = w_a 0 := by
      ext α; dsimp [w_a, Em]; simp_rw [hE_col0]
    have hw0_Gnorm : Real.sqrt (dotProduct (w_a 0) (G_u.mulVec (w_a 0))) ≤ D_u := by
      rw [← Real.sqrt_sq hDu_nn, ← hwa_sum]
      refine Real.sqrt_le_sqrt ?_
      exact Finset.single_le_sum
        (fun a _ => unitObserverMetric4_quad_nonneg hlor hp hunit (w_a a))
        (Finset.mem_univ (0 : Fin 4))
    have hdiv_u := abs_covDiv_unitObserver_le hlor hp hunit
    have hp1 := hom_pair (u p)
    rw [hu_Gnorm, mul_one] at hp1
    have hp2 := hom_pair (w_a 0)
    have hterm1 : |2 * (∑ lam : Fin 4, covDerivVec4 g4 u p lam lam) *
        (∑ α : Fin 4, u p α * curlIBPCovec4 g4 u p α)| ≤ 2 * D_u ^ 2 * F₀ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |∑ lam : Fin 4, covDerivVec4 g4 u p lam lam| *
            |∑ α : Fin 4, u p α * curlIBPCovec4 g4 u p α|
          ≤ 2 * (2 * D_u) * (((1 : ℝ) / 2) * D_u * F₀) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv_u (by norm_num)) hp1
                (abs_nonneg _) (by positivity)
        _ = 2 * D_u ^ 2 * F₀ := by ring
    have hterm2 : |2 * ∑ α : Fin 4, (∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) *
        curlIBPCovec4 g4 u p α| ≤ D_u ^ 2 * F₀ := by
      have hfn : (∑ α : Fin 4, (∑ lam : Fin 4, u p lam * covDerivVec4 g4 u p lam α) *
          curlIBPCovec4 g4 u p α) = ∑ α : Fin 4, w_a 0 α * curlIBPCovec4 g4 u p α := by
        exact Finset.sum_congr rfl fun α _ => by rw [congrFun hw0_eq α]
      rw [hfn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |∑ α : Fin 4, w_a 0 α * curlIBPCovec4 g4 u p α|
          ≤ 2 * (((1 : ℝ) / 2) * Real.sqrt (dotProduct (w_a 0) (G_u.mulVec (w_a 0))) * D_u * F₀) :=
            mul_le_mul_of_nonneg_left hp2 (by norm_num)
        _ ≤ 2 * (((1 : ℝ) / 2) * D_u * D_u * F₀) := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw0_Gnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)) hDu_nn)
              hF₀_nn
            exact mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = D_u ^ 2 * F₀ := by ring
    dsimp [E_deform]
    exact le_trans (abs_add_le _ _) (by linarith)
  -- 4c. `|E_drift| ≤ 4 D_u² F₀`.
  have hE_drift_le : |E_drift| ≤ 4 * D_u ^ 2 * F₀ := by
    let S_a : Fin 4 → GenTensorVal4 2 := fun a J =>
      ∑ α : Fin 4, Em α a * obsCurvProjGen4 g4 u p (Fin.cons α J)
    have hdrift_eq : E_drift =
        ∑ a : Fin 4, ∑ lam : Fin 4, Em lam a *
          observerInnerDrift4 g4 u p lam (S_a a) (obsDeformGen4 g4 u p) := by
      dsimp [E_drift]
      simp_rw [hH]
      trans (∑ a : Fin 4, ∑ lam : Fin 4, Em lam a *
          (∑ α : Fin 4, Em α a *
            observerInnerDrift4 g4 u p lam
              (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
              (obsDeformGen4 g4 u p)))
      · obtain ⟨ID, hID⟩ : ∃ ID : Fin 4 → Fin 4 → ℝ,
            ID = fun lam α =>
              observerInnerDrift4 g4 u p lam
                (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
                (obsDeformGen4 g4 u p) := ⟨_, rfl⟩
        have hID_ap : ∀ lam α, observerInnerDrift4 g4 u p lam
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (obsDeformGen4 g4 u p) = ID lam α := fun lam α => congrFun (congrFun hID.symm lam) α
        simp_rw [hID_ap]
        simp only [Fin.sum_univ_four]; ring
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun lam _ => ?_
        congr 1
        exact observerInnerDrift4_finset_sum_left Finset.univ g4 u p lam (fun α => Em α a)
          (fun α J => obsCurvProjGen4 g4 u p (Fin.cons α J)) (obsDeformGen4 g4 u p)
    have hSa_sum :
        (∑ a : Fin 4, (genObserverNorm4 g4 p (u p) (S_a a)) ^ 2) = ((1 : ℝ) / 4) * F₀ ^ 2 := by
      have hsq_unfold : ∀ a : Fin 4,
          (genObserverNorm4 g4 p (u p) (S_a a)) ^ 2 = genObserverNormSq4 g4 p (u p) (S_a a) :=
        fun a => Real.sq_sqrt (genObserverNormSq4_nonneg hlor hp hunit (S_a a))
      simp_rw [hsq_unfold]
      have hsum_eq : (∑ a : Fin 4, genObserverNormSq4 g4 p (u p) (S_a a)) =
          genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) := by
        have h1 : ∀ a : Fin 4,
            genObserverNormSq4 g4 p (u p) (S_a a) =
              ∑ α : Fin 4, ∑ α' : Fin 4, Em α a * Em α' a *
                genObserverInner4 g4 p (u p)
                  (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
                  (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := by
          intro a
          unfold genObserverNormSq4
          dsimp [S_a]
          rw [genObserverInner4_finset_sum_left]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [genObserverInner4_smul_left,
              genObserverInner4_finset_sum_right _ hsym, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [genObserverInner4_smul_right hsym]; ring
        have hrhs :
            genObserverNormSq4 g4 p (u p) (obsCurvProjGen4 g4 u p) =
              ∑ α : Fin 4, ∑ α' : Fin 4, (∑ a : Fin 4, Em α a * Em α' a) *
                genObserverInner4 g4 p (u p)
                  (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
                  (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := by
          change (∑ α : Fin 4, ∑ α' : Fin 4, unitObserverInv4 g4 p (u p) α α' *
            genObserverInner4 g4 p (u p)
              (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
              (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J'))) = _
          simp_rw [hH]
        simp_rw [h1, hrhs]
        obtain ⟨M', hM'⟩ : ∃ M' : Fin 4 → Fin 4 → ℝ,
            M' = fun α α' =>
              genObserverInner4 g4 p (u p)
                (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
                (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) := ⟨_, rfl⟩
        have hMap : ∀ α α', genObserverInner4 g4 p (u p)
            (fun J => obsCurvProjGen4 g4 u p (Fin.cons α J))
            (fun J' => obsCurvProjGen4 g4 u p (Fin.cons α' J')) = M' α α' :=
          fun α α' => congrFun (congrFun hM'.symm α) α'
        simp_rw [hMap]; simp only [Fin.sum_univ_four]; ring
      rw [hsum_eq]
      have h4 := (obsCurvProjGen4_norm_eq hU hg4 hvac u hp hunit).2.1
      linarith [hS0_eq_sq]
    rw [hdrift_eq]
    have hpt_a : ∀ a : Fin 4,
        |∑ lam : Fin 4, Em lam a *
          observerInnerDrift4 g4 u p lam (S_a a) (obsDeformGen4 g4 u p)| ≤
        8 * (Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
          genObserverNorm4 g4 p (u p) (S_a a)) * D_u := by
      intro a
      have hd := abs_directional_observerInnerDrift4_le hlor hp hunit (fun lam => Em lam a)
        (S_a a) (obsDeformGen4 g4 u p)
      rw [(obsDeformGen4_norm_eq hU hg4_1 hlor hu_don hp hunit).2] at hd
      calc |∑ lam : Fin 4, Em lam a *
              observerInnerDrift4 g4 u p lam (S_a a) (obsDeformGen4 g4 u p)|
          ≤ (4 * (2 : ℕ)) * Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
              genObserverNorm4 g4 p (u p) (S_a a) * D_u := hd
        _ = 8 * (Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
              genObserverNorm4 g4 p (u p) (S_a a)) * D_u := by push_cast; ring
    have hcs_a :
        (∑ a : Fin 4, Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
          genObserverNorm4 g4 p (u p) (S_a a)) ≤ ((1 : ℝ) / 2) * D_u * F₀ := by
      have hnn_sum : 0 ≤ ∑ a : Fin 4, Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
          genObserverNorm4 g4 p (u p) (S_a a) :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (Real.sqrt_nonneg _) (genObserverNorm4_nonneg _ _ _ _)
      have hcs := fin4_cauchy_schwarz
        (fun a => Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))))
        (fun a => genObserverNorm4 g4 p (u p) (S_a a))
      rw [abs_of_nonneg hnn_sum] at hcs
      have hsq_w : (∑ a : Fin 4, (Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a)))) ^ 2) =
          D_u ^ 2 := by
        rw [← hwa_sum]
        exact Finset.sum_congr rfl fun a _ =>
          Real.sq_sqrt (unitObserverMetric4_quad_nonneg hlor hp hunit (w_a a))
      rw [hsq_w, hSa_sum, Real.sqrt_sq hDu_nn,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hF₀_nn,
          show Real.sqrt (1 / 4 : ℝ) = (1 : ℝ) / 2 by
            rw [show (1 / 4 : ℝ) = ((1 : ℝ) / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        at hcs
      linarith
    calc |∑ a : Fin 4, ∑ lam : Fin 4, Em lam a *
            observerInnerDrift4 g4 u p lam (S_a a) (obsDeformGen4 g4 u p)|
        ≤ ∑ a : Fin 4, |∑ lam : Fin 4, Em lam a *
            observerInnerDrift4 g4 u p lam (S_a a) (obsDeformGen4 g4 u p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, 8 * (Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
            genObserverNorm4 g4 p (u p) (S_a a)) * D_u :=
          Finset.sum_le_sum fun a _ => hpt_a a
      _ = 8 * (∑ a : Fin 4, Real.sqrt (dotProduct (w_a a) (G_u.mulVec (w_a a))) *
            genObserverNorm4 g4 p (u p) (S_a a)) * D_u := by
          simp only [Fin.sum_univ_four]; ring
      _ ≤ 8 * (((1 : ℝ) / 2) * D_u * F₀) * D_u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcs_a (by norm_num)) hDu_nn
      _ = 4 * D_u ^ 2 * F₀ := by ring
  -- 4d. `|∑_λ K^λ ∂_λ(|F₀|²)| ≤ D_u F₀² F₁ + 8 D_u² F₀³`.
  have hK_pderiv_le :
      |∑ lam : Fin 4, curlIBPVec4 g4 u p lam *
        pderivE4 lam (fun q => genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) p| ≤
      D_u * F₀ ^ 2 * F₁ + 8 * D_u ^ 2 * F₀ ^ 3 := by
    have hd := directional_pderiv_genObserverNormSq4_le hU hg4_1 hlor hp hu_diff hunit
      hF0_diff (curlIBPVec4 g4 u p)
    have hm1 : 2 * Real.sqrt (dotProduct (curlIBPVec4 g4 u p)
          (G_u.mulVec (curlIBPVec4 g4 u p))) * F₁ * F₀ ≤
        2 * (((1 : ℝ) / 2) * D_u * F₀) * F₁ * F₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_norm (by norm_num : (0 : ℝ) ≤ 2)) hF₁_nn) hF₀_nn
    have hm2 : (4 * (4 : ℝ)) * Real.sqrt (dotProduct (curlIBPVec4 g4 u p)
          (G_u.mulVec (curlIBPVec4 g4 u p))) * D_u * F₀ ^ 2 ≤
        (4 * (4 : ℝ)) * (((1 : ℝ) / 2) * D_u * F₀) * D_u * F₀ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_norm (by norm_num : (0 : ℝ) ≤ 4 * (4 : ℝ))) hDu_nn)
        (sq_nonneg F₀)
    change |∑ lam : Fin 4, curlIBPVec4 g4 u p lam *
        pderivE4 lam (fun q => genObserverNormSq4 g4 q (u q) (iteratedCovRiemannGen4 g4 0 q)) p| ≤
      2 * Real.sqrt (dotProduct (curlIBPVec4 g4 u p) (G_u.mulVec (curlIBPVec4 g4 u p))) * F₁ * F₀ +
      (4 * (4 : ℝ)) * Real.sqrt (dotProduct (curlIBPVec4 g4 u p) (G_u.mulVec (curlIBPVec4 g4 u p))) *
        D_u * F₀ ^ 2 at hd
    linarith [show 2 * (((1 : ℝ) / 2) * D_u * F₀) * F₁ * F₀ = D_u * F₀ ^ 2 * F₁ by ring,
      show (4 * (4 : ℝ)) * (((1 : ℝ) / 2) * D_u * F₀) * D_u * F₀ ^ 2 =
        8 * D_u ^ 2 * F₀ ^ 3 by ring]
  -- 5. Combine `hW_div`, `hK_decomp`, and the four error bounds via pure real arithmetic!
  rw [hW_div, hK_decomp, hS0_eq_sq]
  have combine_alg : ∀ (a b c d : ℝ),
      |a| ≤ 4 * D_u * F₁ + 4 * D_u ^ 2 * F₀ →
      |b| ≤ 3 * D_u ^ 2 * F₀ →
      |c| ≤ 4 * D_u ^ 2 * F₀ →
      |d| ≤ D_u * F₀ ^ 2 * F₁ + 8 * D_u ^ 2 * F₀ ^ 3 →
      F₀ ^ 4 ≤ 8 * F₀ ^ 2 * ((1 / 8 : ℝ) * F₀ ^ 2 + a + b + c) + 8 * d +
        40 * D_u * F₀ ^ 2 * F₁ + 152 * D_u ^ 2 * F₀ ^ 3 := by
    intro a b c d ha hb hc hd
    have ha1 := (abs_le.mp ha).1
    have hb1 := (abs_le.mp hb).1
    have hc1 := (abs_le.mp hc).1
    have hd1 := (abs_le.mp hd).1
    have hm := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha1 hb1) hc1)
      (by positivity : 0 ≤ 8 * F₀ ^ 2)
    linarith [show 8 * F₀ ^ 2 * ((1 / 8 : ℝ) * F₀ ^ 2 + a + b + c) =
        F₀ ^ 4 + 8 * F₀ ^ 2 * (a + b + c) by ring,
      show 8 * F₀ ^ 2 * (-(4 * D_u * F₁ + 4 * D_u ^ 2 * F₀) + -(3 * D_u ^ 2 * F₀) +
          -(4 * D_u ^ 2 * F₀)) + 8 * -(D_u * F₀ ^ 2 * F₁ + 8 * D_u ^ 2 * F₀ ^ 3) =
        -(40 * D_u * F₀ ^ 2 * F₁ + 152 * D_u ^ 2 * F₀ ^ 3) by ring]
  exact combine_alg E_divS E_deform E_drift _ hE_divS_le hE_deform_le hE_drift_le hK_pderiv_le

/-! ### 3. Short-Slab `L⁴` Closure `(3)` and Rank-1 Commuted Energy Closure `(4)` -/

/-- `C^∞` partial derivative stability on an open set `U ⊆ SpacetimePt4`. -/
lemma contDiffOn_pderivE4_top {U : Set SpacetimePt4} (hU : IsOpen U)
    {f : SpacetimePt4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (α : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 α f) U :=
  contDiffOn_infty.mpr fun m =>
    contDiffOn_pderivE4 hU (n := m) (hf.of_le (by simp)) α

/-- `C^∞` smoothness of the densitized `L⁴` curl current
`q ↦ √(-det g(q)) * l4CurlCurrent4 g4 (admObserverVec4 g4) q lam` on `windowAdmOpen4 W`. -/
lemma contDiffOn_densitized_l4CurlCurrent4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ}
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    let g4 := dev.pullbackMetric Φ
    let U_adm := windowAdmOpen4 W
    ∀ lam : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => Real.sqrt (- (g4 q).det) * l4CurlCurrent4 g4 (admObserverVec4 g4) q lam)
        U_adm := by
  intro g4 U_adm lam
  obtain ⟨hU_adm, _, hvac, hg4_cd, hT_cd, _, _⟩ := windowAdmOpen4_props dev W
  have hS0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (curvNormSq4 g4 0) U_adm :=
    (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1
  have hsdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Real.sqrt (- (g4 q).det)) U_adm := by
    have hneg_det : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => - (g4 q).det) U_adm :=
      (contDiffOn_det4 hg4_cd).neg
    exact hneg_det.sqrt fun q hq => ne_of_gt (neg_pos.mpr (hvac.lorentzian.det_neg q hq))
  have hinv_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ a b) U_adm :=
    contDiffOn_inv_matrix4 hg4_cd fun q hq => ne_of_lt (hvac.lorentzian.det_neg q hq)
  have hGinv_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => unitObserverInv4 g4 q (admObserverVec4 g4 q) a b) U_adm := by
    intro a b
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => (g4 q)⁻¹ a b + 2 * admObserverVec4 g4 q a * admObserverVec4 g4 q b) U_adm
    exact (hinv_cd a b).add (((contDiffOn_const (c := (2 : ℝ))).mul (hT_cd a)).mul (hT_cd b))
  have hΓ_cd : ∀ ρ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ α β) U_adm := by
    intro ρ α β
    unfold christoffel4
    refine (contDiffOn_const (c := (1 / 2 : ℝ))).mul (ContDiffOn.sum fun σ _ => ?_)
    exact (hinv_cd ρ σ).mul
      (((contDiffOn_pderivE4_top hU_adm (hg4_cd β σ) α).add
        (contDiffOn_pderivE4_top hU_adm (hg4_cd α σ) β)).sub
        (contDiffOn_pderivE4_top hU_adm (hg4_cd α β) σ))
  have hR_cd : ∀ α β γ δ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => riemannCov4 g4 q α β γ δ) U_adm := by
    intro α β γ δ
    unfold riemannCov4
    refine ContDiffOn.sum fun ρ _ => (hg4_cd α ρ).mul ?_
    unfold riemann4
    refine ((contDiffOn_pderivE4_top hU_adm (hΓ_cd ρ δ β) γ).sub
      (contDiffOn_pderivE4_top hU_adm (hΓ_cd ρ γ β) δ)).add
      (ContDiffOn.sum fun μ _ => ((hΓ_cd ρ γ μ).mul (hΓ_cd μ δ β)).sub
        ((hΓ_cd ρ δ μ).mul (hΓ_cd μ γ β)))
  have hS_cd : ∀ α β γ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => observerCurvProj4 g4 q (admObserverVec4 g4 q) α β γ) U_adm :=
    fun α β γ => ContDiffOn.sum fun δ _ => (hR_cd α β γ δ).mul (hT_cd δ)
  have hom_low_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => loweredVecField4 g4 (admObserverVec4 g4) q μ) U_adm :=
    fun μ => ContDiffOn.sum fun ρ _ => (hg4_cd μ ρ).mul (hT_cd ρ)
  have hB_cd : ∀ β γ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => covDerivCovec4 g4 (loweredVecField4 g4 (admObserverVec4 g4)) q β γ) U_adm :=
    fun β γ => (contDiffOn_pderivE4_top hU_adm (hom_low_cd γ) β).sub
      (ContDiffOn.sum fun ρ _ => (hΓ_cd ρ β γ).mul (hom_low_cd ρ))
  have hcurlCov_cd : ∀ α : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => curlIBPCovec4 g4 (admObserverVec4 g4) q α) U_adm := by
    intro α
    have hfn : (fun q => curlIBPCovec4 g4 (admObserverVec4 g4) q α) =
        fun q => ∑ β : Fin 4, ∑ β' : Fin 4, ∑ γ : Fin 4, ∑ γ' : Fin 4,
          unitObserverInv4 g4 q (admObserverVec4 g4 q) β β' *
            (unitObserverInv4 g4 q (admObserverVec4 g4 q) γ γ' *
              (observerCurvProj4 g4 q (admObserverVec4 g4 q) α β γ *
                covDerivCovec4 g4 (loweredVecField4 g4 (admObserverVec4 g4)) q β' γ')) := by
      ext q
      unfold curlIBPCovec4 genObserverInner4 obsCurvProjGen4 obsDeformGen4
      dsimp only [genMatrixInner4]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun γ' _ => rfl
    rw [hfn]
    exact ContDiffOn.sum fun β _ => ContDiffOn.sum fun β' _ =>
      ContDiffOn.sum fun γ _ => ContDiffOn.sum fun γ' _ =>
        (hGinv_cd β β').mul ((hGinv_cd γ γ').mul ((hS_cd α β γ).mul (hB_cd β' γ')))
  have hK_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => curlIBPVec4 g4 (admObserverVec4 g4) q lam) U_adm :=
    ContDiffOn.sum fun α _ => (hGinv_cd lam α).mul (hcurlCov_cd α)
  refine hsdet_cd.mul ?_
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun q => 8 * curvNormSq4 g4 0 q * curlIBPVec4 g4 (admObserverVec4 g4) q lam) U_adm
  exact ((contDiffOn_const (c := (8 : ℝ))).mul hS0_cd).mul hK_cd

/-- Elementary inequality `exp x ≤ 1 + 2 x` for all `0 ≤ x ≤ 1 / 2`, proved directly from
`Real.add_one_le_exp (-x)` (`1 - x ≤ exp(-x)` and `(1 - x)(1 + 2x) = 1 + x(1 - 2x) ≥ 1`). -/
lemma exp_le_one_add_two_mul_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hprod : Real.exp x * (1 - x) ≤ (1 + 2 * x) * (1 - x) := by
    calc Real.exp x * (1 - x)
        ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  exact le_of_mul_le_mul_right hprod hpos

set_option maxHeartbeats 800000 in
/-- **Short-Slab 4D Vacuum `L⁴` Closure (Equation (3))**:
On any short slab `[t_a, t_b] ⊆ [-R, 0)` of length `l = t_b - t_a > 0` at dyadic scale `d > 0`
with `l ≤ 2 d`, `∀ s ∈ [t_a, t_b], d / 2 ≤ -s`, `0 ≤ η`,
`l * ∫_{t_a}^{t_b} H(s)² ds ≤ η²`, `l * (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b) ≤ η`,
and `115 * Λ ^ 8 * η ≤ 1 / 2`, setting
`A = sup_{[t_a, t_b]} w₀`, `X = sup_{[t_a, t_b]} w₁`, and `Y = √(l ∫_{t_a}^{t_b} ‖F₀(s)‖_{L⁴}⁴ ds)` gives
`Y ≤ 1500000 * Λ ^ 17 * η * (X + A / l)`. -/
theorem sliceCurvL4_short_slab_le {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    {t_a t_b d η : ℝ}
    (hta : -R ≤ t_a) (htab : t_a < t_b) (htb : t_b < 0)
    (hd : 0 < d) (hl_le : t_b - t_a ≤ 2 * d)
    (hscale : ∀ s ∈ Icc t_a t_b, d / 2 ≤ -s)
    (hη_nn : 0 ≤ η)
    (hH2_int : (t_b - t_a) * (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η ^ 2)
    (hH_ends : (t_b - t_a) *
      (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b) ≤ η)
    (hη_small : 115 * Λ ^ 8 * η ≤ (1 : ℝ) / 2) :
    let g4 := dev.pullbackMetric Φ
    let l := t_b - t_a
    let A := sSup (sliceCurvEnergy4 g4 0 '' Icc t_a t_b)
    let X := sSup (sliceCurvEnergy4 g4 1 '' Icc t_a t_b)
    let Y := Real.sqrt (l * ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s)
    Y ≤ 1500000 * Λ ^ 17 * η * (X + A / l) := by
  intro g4 l A X Y
  have hl_pos : 0 < l := sub_pos.mpr htab
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hΛ_ge1 : (1 : ℝ) ≤ Λ := le_trans (by norm_num) hΛ
  have hη_le1 : η ≤ 1 := by
    have hΛ8 : (256 : ℝ) ≤ Λ ^ 8 := by
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ Λ ^ 8 := pow_le_pow_left₀ (by norm_num) hΛ 8
    nlinarith
  have hr_pos : 0 < -t_b := neg_pos.mpr htb
  have hr_le : -t_b ≤ R := by linarith [hta, htab]
  have hI_sub : Icc t_a t_b ⊆ Icc (-R) (-(-t_b)) := fun s hs =>
    ⟨le_trans hta hs.1, by simpa using hs.2⟩
  have hI_ne : (Icc t_a t_b).Nonempty := ⟨t_a, le_rfl, htab.le⟩
  obtain ⟨hU_adm, hcone_sub, hvac, hg4_cd, hT_cd, hdens_cd, hpt_adm⟩ := windowAdmOpen4_props dev W
  obtain ⟨hH_cont_full, hH_nn_full, _⟩ :=
    continuousOn_windowDeformationMax4 dev W hr_pos hr_le
  have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) (Icc t_a t_b) :=
    hH_cont_full.mono hI_sub
  have hZ_cont : ContinuousOn (sliceCurvL34 g4) (Icc t_a t_b) :=
    (continuousOn_sliceCurvL34 dev W hr_pos hr_le).mono hI_sub
  have hw0_cont : ContinuousOn (sliceCurvEnergy4 g4 0) (Icc t_a t_b) :=
    (continuousOn_sliceCurvEnergy4 dev hΛ W 0 hr_pos hr_le).mono hI_sub
  have hw1_cont : ContinuousOn (sliceCurvEnergy4 g4 1) (Icc t_a t_b) :=
    (continuousOn_sliceCurvEnergy4 dev hΛ W 1 hr_pos hr_le).mono hI_sub
  have hq00_cont : ContinuousOn (sliceQuadCurvL24 g4 0 0) (Icc t_a t_b) :=
    (continuousOn_sliceQuadCurvL24 dev W 0 0 hr_pos hr_le).mono hI_sub
  have hL4_cont : ContinuousOn (sliceCurvL4Pow4 g4) (Icc t_a t_b) := by
    have hfn : sliceCurvL4Pow4 g4 = fun s => (sliceQuadCurvL24 g4 0 0 s) ^ 2 := by
      ext s; exact (sliceQuadCurvL24_zero_zero_sq g4 s).symm
    rw [hfn]; exact hq00_cont.pow 2
  have hw0_bdd : BddAbove (sliceCurvEnergy4 g4 0 '' Icc t_a t_b) :=
    (isCompact_Icc.image_of_continuousOn hw0_cont).bddAbove
  have hw1_bdd : BddAbove (sliceCurvEnergy4 g4 1 '' Icc t_a t_b) :=
    (isCompact_Icc.image_of_continuousOn hw1_cont).bddAbove
  have hA_nn : 0 ≤ A := le_trans (Real.sqrt_nonneg _) (le_csSup hw0_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
  have hX_nn : 0 ≤ X := le_trans (Real.sqrt_nonneg _) (le_csSup hw1_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
  have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
  let Z_bound : ℝ := (2 + 920 * Λ ^ 8) * (A / l + X) * Y
  have hZ_bound_nn : 0 ≤ Z_bound := by
    dsimp [Z_bound]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (div_nonneg hA_nn hl_pos.le) hX_nn)) hY_nn
  have hZ_le_bound : ∀ s ∈ Icc t_a t_b, sliceCurvL34 g4 s ≤ Z_bound :=
    sliceCurvL34_short_slab_sup_le dev hR hΛ W hta htab htb hd hl_le hscale hη_nn hH2_int hη_small
  -- Time-integral Cauchy–Schwarz bounds `∫ H ≤ η` and `∫ H * sliceQuadCurvL24 ≤ (η / l) * Y`.
  have hint_H_le : (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) ≤ η := by
    have hcs := interval_cauchy_schwarz htab.le (continuousOn_const (c := (1 : ℝ))) hH_cont
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    change (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) ≤
      Real.sqrt l * Real.sqrt (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) at hcs
    rw [← Real.sqrt_mul hl_pos.le] at hcs
    exact le_trans hcs (by rw [← Real.sqrt_sq hη_nn]; exact Real.sqrt_le_sqrt hH2_int)
  have hl_int_HQ_le :
      l * (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s) ≤ η * Y := by
    have hcs := interval_cauchy_schwarz htab.le hH_cont hq00_cont
    have hm := mul_le_mul_of_nonneg_left hcs hl_pos.le
    have hsplit : l * (Real.sqrt (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) *
        Real.sqrt (∫ s in t_a..t_b, (sliceQuadCurvL24 g4 0 0 s) ^ 2)) =
        Real.sqrt (l * ∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) * Y := by
      have hcongr : (∫ s in t_a..t_b, (sliceQuadCurvL24 g4 0 0 s) ^ 2) =
          ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s :=
        intervalIntegral.integral_congr fun s _ => sliceQuadCurvL24_zero_zero_sq g4 s
      rw [hcongr]
      dsimp [Y]
      have hl_rt : l = Real.sqrt l * Real.sqrt l := (Real.mul_self_sqrt hl_pos.le).symm
      have hH2_nn : 0 ≤ ∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2 :=
        intervalIntegral.integral_nonneg htab.le fun s _ => sq_nonneg _
      have hL4_nn : 0 ≤ ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s :=
        intervalIntegral.integral_nonneg htab.le fun s _ => sliceCurvL4Pow4_nonneg g4 s
      rw [Real.sqrt_mul hl_pos.le, Real.sqrt_mul hl_pos.le]
      nth_rw 1 [hl_rt]
      ring
    rw [hsplit] at hm
    have hle_η : Real.sqrt (l * ∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η := by
      rw [← Real.sqrt_sq hη_nn]; exact Real.sqrt_le_sqrt hH2_int
    exact le_trans hm (mul_le_mul_of_nonneg_right hle_η hY_nn)
  -- Integrate `J_curl = √(-det g) * l4CurlCurrent4` on `[t_a, t_b] × B̄(0, -s)` via `AntitoneOn`.
  let J_curl : Fin 4 → SpacetimePt4 → ℝ := fun lam q =>
    Real.sqrt (- (g4 q).det) * l4CurlCurrent4 g4 (admObserverVec4 g4) q lam
  have hJ_cd : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (J_curl lam) (windowAdmOpen4 W) :=
    contDiffOn_densitized_l4CurlCurrent4 dev W
  let M_cap : ℝ → ℝ := fun s =>
    ∫ x in Metric.closedBall (0 : Vec3) (-s), J_curl 0 (mkSpacetimePt4 s x)
  let B_tot : ℝ → ℝ := fun s =>
    324 * Λ ^ 8 * windowDeformationMax4 dev Φ s *
      (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
        sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) +
    40 * Λ * windowDeformationMax4 dev Φ s *
      sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s +
    152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 * sliceCurvL34 g4 s
  have hB_cont : ContinuousOn B_tot (Icc t_a t_b) := by
    have hinv_c : ContinuousOn (fun s : ℝ => (-s)⁻¹) (Icc t_a t_b) :=
      continuousOn_id.neg.inv₀ fun s hs => ne_of_gt (neg_pos.mpr (lt_of_le_of_lt hs.2 htb))
    refine (((continuousOn_const.mul hH_cont).mul
      (((hinv_c.add hH_cont).mul hZ_cont).add (hw1_cont.mul hq00_cont))).add
      ((((continuousOn_const.mul hH_cont).mul hw1_cont).mul hq00_cont))).add
      ((continuousOn_const.mul (hH_cont.pow 2)).mul hZ_cont)
  have hadm_def_cont : ContinuousOn (observerDeformationNorm4 g4)
      (W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det}) :=
    (contDiffOn_adm_fields4 W.chart.open_target
      (contDiffOn_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target)
      (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible dev W.compatible_chart
        W.chart.open_target Subset.rfl W.eq_symm_on_target).lorentzian).2.2.2.2.2.2.2
  -- Cap bound `|M_cap s| ≤ 4 Λ² H(s) Z(s)` for any `s ∈ [t_a, t_b]`.
  have hcap_le : ∀ s ∈ Icc t_a t_b,
      |M_cap s| ≤ 4 * Λ ^ 2 * windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s := by
    intro s hs
    have hs_cone : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s), mkSpacetimePt4 s x ∈ shrinkingCone4 R := by
      intro x hx
      refine ⟨by simpa [mkSpacetimePt4] using le_trans hta hs.1,
              by simpa [mkSpacetimePt4] using lt_of_le_of_lt hs.2 htb, ?_⟩
      simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall, dist_zero_right] using hx
    have hs_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s), mkSpacetimePt4 s x ∈ windowAdmOpen4 W :=
      fun x hx => hcone_sub (hs_cone x hx)
    have hH_bdd_s : BddAbove ((fun y : Vec3 =>
        observerDeformationNorm4 g4 (mkSpacetimePt4 s y)) '' Metric.closedBall (0 : Vec3) (-s)) := by
      have hs_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          mkSpacetimePt4 s x ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
        fun x hx => ⟨(hs_adm x hx).1, (hs_adm x hx).2.det_pos⟩
      exact ((isCompact_closedBall (0 : Vec3) (-s)).image_of_continuousOn
        (hadm_def_cont.comp (continuous_mkSpacetimePt4_slice s).continuousOn hs_det)).bddAbove
    have hpw_cap : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
        ‖J_curl 0 (mkSpacetimePt4 s x)‖ ≤
          4 * Λ ^ 2 * windowDeformationMax4 dev Φ s *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) := by
      intro x hx
      rw [Real.norm_eq_abs]
      let p := mkSpacetimePt4 s x
      have hp_cone : p ∈ shrinkingCone4 R := hs_cone x hx
      have hp_adm : p ∈ windowAdmOpen4 W := hs_adm x hx
      obtain ⟨_, hunit, hsqrt_det⟩ := hpt_adm p hp_adm
      have hg4_3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) (windowAdmOpen4 W) :=
        fun α β => (hg4_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)
      have hT_don : ∀ μ : Fin 4,
          DifferentiableOn ℝ (fun q => admObserverVec4 g4 q μ) (windowAdmOpen4 W) :=
        fun μ => ((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).differentiableOn one_ne_zero
      have hW_norm := (curlIBPVec4_and_l4CurlCurrent4_norm_le hU_adm hg4_3 hvac hT_don hp_adm hunit).2.2
      rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hW_norm
      have hX0 := (adm_unitObserverMetric4_coord_bounds dev hΛ W hp_cone).1
        (l4CurlCurrent4 g4 (admObserverVec4 g4) p)
      have hdef_le : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ s :=
        le_csSup hH_bdd_s ⟨x, hx, rfl⟩
      have hn_le : admLapse4 g4 p ≤ Λ := (W.lapse_bounds p hp_cone).2.2
      have hdens_nn : 0 ≤ sliceSpatialDensity4 g4 p := Real.sqrt_nonneg _
      have hsdet_nn : 0 ≤ Real.sqrt (- (g4 p).det) := Real.sqrt_nonneg _
      dsimp only [J_curl]
      rw [abs_mul, abs_of_nonneg hsdet_nn, hsqrt_det]
      have hW0_le : |l4CurlCurrent4 g4 (admObserverVec4 g4) p 0| ≤
          4 * Λ * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 p) ^ 3 := by
        calc |l4CurlCurrent4 g4 (admObserverVec4 g4) p 0|
            ≤ Λ * Real.sqrt (dotProduct (l4CurlCurrent4 g4 (admObserverVec4 g4) p)
                ((unitObserverMetric4 g4 p (admObserverVec4 g4 p)).mulVec
                  (l4CurlCurrent4 g4 (admObserverVec4 g4) p))) := hX0
          _ ≤ Λ * (4 * observerDeformationNorm4 g4 p * (curvNorm4 g4 0 p) ^ 3) :=
              mul_le_mul_of_nonneg_left hW_norm hΛ_pos.le
          _ ≤ Λ * (4 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 p) ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdef_le (by norm_num))
                  (pow_nonneg (genObserverNorm4_nonneg _ _ _ _) 3)) hΛ_pos.le
          _ = 4 * Λ * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 p) ^ 3 := by ring
      calc (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
            |l4CurlCurrent4 g4 (admObserverVec4 g4) p 0|
          ≤ (Λ * sliceSpatialDensity4 g4 p) *
              (4 * Λ * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 p) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hn_le hdens_nn) hW0_le
              (abs_nonneg _) (mul_nonneg hΛ_pos.le hdens_nn)
        _ = 4 * Λ ^ 2 * windowDeformationMax4 dev Φ s *
              ((curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p) := by ring
    have hS0_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) :=
      (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1.continuousOn.comp
        (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
    have hdens_c : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) :=
      hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
    have hrhs_int : IntegrableOn
        (fun x : Vec3 => 4 * Λ ^ 2 * windowDeformationMax4 dev Φ s *
          ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
        (Metric.closedBall (0 : Vec3) (-s)) volume := by
      have hc : ContinuousOn
          (fun x : Vec3 => 4 * Λ ^ 2 * windowDeformationMax4 dev Φ s *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
          (Metric.closedBall (0 : Vec3) (-s)) := by
        simp_rw [curvNorm4_eq_sqrt]
        exact continuousOn_const.mul ((hS0_c.sqrt.pow 3).mul hdens_c)
      exact hc.integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
    have hJ0_abs_int : IntegrableOn
        (fun x : Vec3 => |J_curl 0 (mkSpacetimePt4 s x)|)
        (Metric.closedBall (0 : Vec3) (-s)) volume :=
      (((hJ_cd 0).continuousOn.comp
        (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm).abs).integrableOn_compact
        (isCompact_closedBall (0 : Vec3) (-s))
    have hpw_abs : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
        |J_curl 0 (mkSpacetimePt4 s x)| ≤
          4 * Λ ^ 2 * windowDeformationMax4 dev Φ s *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) := by
      intro x hx
      simpa [Real.norm_eq_abs] using hpw_cap x hx
    have hnb := le_trans (abs_integral_le_integral_abs)
      (setIntegral_mono_on hJ0_abs_int hrhs_int measurableSet_closedBall hpw_abs)
    rw [MeasureTheory.integral_const_mul] at hnb
    exact hnb
  -- Derivative inequality `Λ⁻¹ sliceCurvL4Pow4 s ≤ M_cap'(s) + B_tot(s)` at every `s ∈ [t_a, t_b]`.
  have hM_deriv : ∀ s ∈ Icc t_a t_b,
      ∃ M' : ℝ, HasDerivAt M_cap M' s ∧
        Λ⁻¹ * sliceCurvL4Pow4 g4 s ≤ M' + B_tot s := by
    intro s hs
    have hs_neg : s < 0 := lt_of_le_of_lt hs.2 htb
    have hs_cone : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s), mkSpacetimePt4 s x ∈ shrinkingCone4 R := by
      intro x hx
      refine ⟨by simpa [mkSpacetimePt4] using le_trans hta hs.1,
              by simpa [mkSpacetimePt4] using hs_neg, ?_⟩
      simpa [spatialPart4_mkSpacetimePt4, Metric.mem_closedBall, dist_zero_right] using hx
    have hs_adm : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s), mkSpacetimePt4 s x ∈ windowAdmOpen4 W :=
      fun x hx => hcone_sub (hs_cone x hx)
    have hd_mov := movingClosedBall_spacetimeDiv4_eq hU_adm hs_neg hs_adm
      (fun lam => (hJ_cd lam).of_le (WithTop.coe_le_coe.mpr le_top))
    have hH_bdd_s : BddAbove ((fun y : Vec3 =>
        observerDeformationNorm4 g4 (mkSpacetimePt4 s y)) '' Metric.closedBall (0 : Vec3) (-s)) := by
      have hs_det : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
          mkSpacetimePt4 s x ∈ W.chart.target ∩ {p | 0 < (admSpatialBlock4 g4 p).det} :=
        fun x hx => ⟨(hs_adm x hx).1, (hs_adm x hx).2.det_pos⟩
      exact ((isCompact_closedBall (0 : Vec3) (-s)).image_of_continuousOn
        (hadm_def_cont.comp (continuous_mkSpacetimePt4_slice s).continuousOn hs_det)).bddAbove
    have hg4_3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α β) (windowAdmOpen4 W) :=
      fun α β => (hg4_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)
    have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun q => g4 q α β) (windowAdmOpen4 W) :=
      fun α β => (hg4_cd α β).of_le (WithTop.coe_le_coe.mpr le_top)
    have hT_2 : ∀ μ : Fin 4,
        ContDiffOn ℝ 2 (fun q => admObserverVec4 g4 q μ) (windowAdmOpen4 W) :=
      fun μ => (hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)
    have hT_don : ∀ μ : Fin 4,
        DifferentiableOn ℝ (fun q => admObserverVec4 g4 q μ) (windowAdmOpen4 W) :=
      fun μ => ((hT_cd μ).of_le (WithTop.coe_le_coe.mpr le_top)).differentiableOn one_ne_zero
    -- Pointwise interior inequality on `closedBall 0 (-s)`.
    have hpw_int : ∀ x ∈ Metric.closedBall (0 : Vec3) (-s),
        Λ⁻¹ * ((curvNormSq4 g4 0 (mkSpacetimePt4 s x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) ≤
          (∑ lam : Fin 4, pderivE4 lam (J_curl lam) (mkSpacetimePt4 s x)) +
          40 * Λ * windowDeformationMax4 dev Φ s *
            (curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) +
          152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) := by
      intro x hx
      let p := mkSpacetimePt4 s x
      have hp_cone : p ∈ shrinkingCone4 R := hs_cone x hx
      have hp_adm : p ∈ windowAdmOpen4 W := hs_adm x hx
      obtain ⟨hn_pos, hunit, hsqrt_det⟩ := hpt_adm p hp_adm
      obtain ⟨_, hn_low, hn_high⟩ := W.lapse_bounds p hp_cone
      have hdens_nn : 0 ≤ sliceSpatialDensity4 g4 p := Real.sqrt_nonneg _
      have hsdet_nn : 0 ≤ Real.sqrt (- (g4 p).det) := Real.sqrt_nonneg _
      have hS0_nn : 0 ≤ curvNormSq4 g4 0 p :=
        genObserverNormSq4_nonneg hvac.lorentzian hp_adm hunit _
      have hW_diff : ∀ lam : Fin 4,
          DifferentiableAt ℝ (fun q => l4CurlCurrent4 g4 (admObserverVec4 g4) q lam) p := by
        intro lam
        have hW_cd : ContDiffOn ℝ 1
            (fun q => l4CurlCurrent4 g4 (admObserverVec4 g4) q lam) (windowAdmOpen4 W) := by
          have hsdet_pos : ∀ q ∈ windowAdmOpen4 W, Real.sqrt (- (g4 q).det) ≠ 0 := fun q hq =>
            ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian.det_neg q hq)))
          have hsdet_cd : ContDiffOn ℝ 1 (fun q => Real.sqrt (- (g4 q).det)) (windowAdmOpen4 W) :=
            ((contDiffOn_det4 hg4_1).neg).sqrt fun q hq =>
              ne_of_gt (neg_pos.mpr (hvac.lorentzian.det_neg q hq))
          exact (((hJ_cd lam).of_le (WithTop.coe_le_coe.mpr le_top)).div hsdet_cd hsdet_pos).congr
            fun q hq => by dsimp [J_curl]; exact (mul_div_cancel_left₀ _ (hsdet_pos q hq)).symm
        exact differentiableAt_of_contDiffOn hU_adm (le_refl 1) hW_cd hp_adm
      have hdiv_dens := pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 hU_adm hg4_1 hvac.lorentzian hp_adm
        hW_diff
      have hcov_le := vacuum4_l4_curl_covDiv_le hU_adm hg4_3 hvac hT_2 hp_adm hunit
      rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hcov_le
      have hm_cov := mul_le_mul_of_nonneg_left hcov_le hsdet_nn
      dsimp only [J_curl]
      rw [hdiv_dens]
      have hdef_le : observerDeformationNorm4 g4 p ≤ windowDeformationMax4 dev Φ s :=
        le_csSup hH_bdd_s ⟨x, hx, rfl⟩
      have hdef_nn : 0 ≤ observerDeformationNorm4 g4 p := Real.sqrt_nonneg _
      have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hs)
      have hdef_sq_le : (observerDeformationNorm4 g4 p) ^ 2 ≤ (windowDeformationMax4 dev Φ s) ^ 2 :=
        pow_le_pow_left₀ hdef_nn hdef_le 2
      have hF0_4 : (genObserverNorm4 g4 p (admObserverVec4 g4 p) (iteratedCovRiemannGen4 g4 0 p)) ^ 4 =
          (curvNormSq4 g4 0 p) ^ 2 := by
        change (curvNorm4 g4 0 p) ^ 4 = (curvNormSq4 g4 0 p) ^ 2
        have hsq := curvNorm4_sq g4 0 p hS0_nn
        calc (curvNorm4 g4 0 p) ^ 4 = ((curvNorm4 g4 0 p) ^ 2) ^ 2 := by ring
          _ = (curvNormSq4 g4 0 p) ^ 2 := by rw [hsq]
      have hF0_2 : (genObserverNorm4 g4 p (admObserverVec4 g4 p) (iteratedCovRiemannGen4 g4 0 p)) ^ 2 =
          curvNormSq4 g4 0 p := curvNorm4_sq g4 0 p hS0_nn
      rw [hF0_4, hF0_2] at hm_cov
      change Real.sqrt (- (g4 p).det) * (curvNormSq4 g4 0 p) ^ 2 ≤
        Real.sqrt (- (g4 p).det) *
          ((∑ lam : Fin 4, covDerivVec4 g4 (l4CurlCurrent4 g4 (admObserverVec4 g4)) p lam lam) +
            40 * observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p * curvNorm4 g4 1 p +
            152 * (observerDeformationNorm4 g4 p) ^ 2 * (curvNorm4 g4 0 p) ^ 3) at hm_cov
      rw [hsqrt_det] at hm_cov ⊢
      have hlhs_le : Λ⁻¹ * ((curvNormSq4 g4 0 p) ^ 2 * sliceSpatialDensity4 g4 p) ≤
          (admLapse4 g4 p * sliceSpatialDensity4 g4 p) * (curvNormSq4 g4 0 p) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hn_low
          (mul_nonneg (sq_nonneg (curvNormSq4 g4 0 p)) hdens_nn)
        linarith [show (admLapse4 g4 p * sliceSpatialDensity4 g4 p) * (curvNormSq4 g4 0 p) ^ 2 =
          admLapse4 g4 p * ((curvNormSq4 g4 0 p) ^ 2 * sliceSpatialDensity4 g4 p) by ring]
      have hrhs1 : (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
            (40 * observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p * curvNorm4 g4 1 p) ≤
          40 * Λ * windowDeformationMax4 dev Φ s *
            (curvNorm4 g4 1 p * curvNormSq4 g4 0 p * sliceSpatialDensity4 g4 p) := by
        have hm_a := mul_le_mul hn_high hdef_le hdef_nn hΛ_pos.le
        have hF1_nn : 0 ≤ curvNorm4 g4 1 p := by unfold curvNorm4; exact Real.sqrt_nonneg _
        have hm_b := mul_le_mul_of_nonneg_right hm_a
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40)
            (mul_nonneg hF1_nn (mul_nonneg hS0_nn hdens_nn)))
        linarith [show (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
            (40 * observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p * curvNorm4 g4 1 p) =
          (admLapse4 g4 p * observerDeformationNorm4 g4 p) *
            (40 * (curvNorm4 g4 1 p * curvNormSq4 g4 0 p * sliceSpatialDensity4 g4 p)) by ring,
          show (Λ * windowDeformationMax4 dev Φ s) *
            (40 * (curvNorm4 g4 1 p * curvNormSq4 g4 0 p * sliceSpatialDensity4 g4 p)) =
          40 * Λ * windowDeformationMax4 dev Φ s *
            (curvNorm4 g4 1 p * curvNormSq4 g4 0 p * sliceSpatialDensity4 g4 p) by ring]
      have hrhs2 : (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
            (152 * (observerDeformationNorm4 g4 p) ^ 2 * (curvNorm4 g4 0 p) ^ 3) ≤
          152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 *
            ((curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p) := by
        have hm_a := mul_le_mul hn_high hdef_sq_le (sq_nonneg _) hΛ_pos.le
        have hF0_nn : 0 ≤ curvNorm4 g4 0 p := by unfold curvNorm4; exact Real.sqrt_nonneg _
        have hm_b := mul_le_mul_of_nonneg_right hm_a
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 152)
            (mul_nonneg (pow_nonneg hF0_nn 3) hdens_nn))
        linarith [show (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
            (152 * (observerDeformationNorm4 g4 p) ^ 2 * (curvNorm4 g4 0 p) ^ 3) =
          (admLapse4 g4 p * (observerDeformationNorm4 g4 p) ^ 2) *
            (152 * ((curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p)) by ring,
          show (Λ * (windowDeformationMax4 dev Φ s) ^ 2) *
            (152 * ((curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p)) =
          152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 *
            ((curvNorm4 g4 0 p) ^ 3 * sliceSpatialDensity4 g4 p) by ring]
      linarith [show (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
          ((∑ lam : Fin 4, covDerivVec4 g4 (l4CurlCurrent4 g4 (admObserverVec4 g4)) p lam lam) +
            40 * observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p * curvNorm4 g4 1 p +
            152 * (observerDeformationNorm4 g4 p) ^ 2 * (curvNorm4 g4 0 p) ^ 3) =
        (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
          (∑ lam : Fin 4, covDerivVec4 g4 (l4CurlCurrent4 g4 (admObserverVec4 g4)) p lam lam) +
        (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
          (40 * observerDeformationNorm4 g4 p * curvNormSq4 g4 0 p * curvNorm4 g4 1 p) +
        (admLapse4 g4 p * sliceSpatialDensity4 g4 p) *
          (152 * (observerDeformationNorm4 g4 p) ^ 2 * (curvNorm4 g4 0 p) ^ 3) by ring]
    -- Integrate `hpw_int` over `closedBall 0 (-s)`.
    have hS0_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 0 (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) :=
      (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1.continuousOn.comp
        (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
    have hS1_c : ContinuousOn (fun x : Vec3 => curvNormSq4 g4 1 (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) :=
      (contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 1).1.continuousOn.comp
        (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
    have hdens_c : ContinuousOn (fun x : Vec3 => sliceSpatialDensity4 g4 (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) :=
      hdens_cd.continuousOn.comp (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
    have hi_lhs : IntegrableOn
        (fun x : Vec3 => Λ⁻¹ * ((curvNormSq4 g4 0 (mkSpacetimePt4 s x)) ^ 2 *
          sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
        (Metric.closedBall (0 : Vec3) (-s)) volume :=
      (continuousOn_const.mul ((hS0_c.pow 2).mul hdens_c)).integrableOn_compact
        (isCompact_closedBall (0 : Vec3) (-s))
    have hi_div : IntegrableOn
        (fun x : Vec3 => ∑ lam : Fin 4, pderivE4 lam (J_curl lam) (mkSpacetimePt4 s x))
        (Metric.closedBall (0 : Vec3) (-s)) volume := by
      have hc : ContinuousOn
          (fun x : Vec3 => ∑ lam : Fin 4, pderivE4 lam (J_curl lam) (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) :=
        continuousOn_finsetSum _ fun lam _ =>
          (contDiffOn_pderivE4_top hU_adm (hJ_cd lam) lam).continuousOn.comp
            (continuous_mkSpacetimePt4_slice s).continuousOn hs_adm
      exact hc.integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
    have hi_1 : IntegrableOn
        (fun x : Vec3 => 40 * Λ * windowDeformationMax4 dev Φ s *
          (curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
        (Metric.closedBall (0 : Vec3) (-s)) volume := by
      have hc : ContinuousOn
          (fun x : Vec3 => 40 * Λ * windowDeformationMax4 dev Φ s *
            (curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
          (Metric.closedBall (0 : Vec3) (-s)) := by
        simp_rw [curvNorm4_eq_sqrt]
        exact continuousOn_const.mul ((hS1_c.sqrt.mul hS0_c).mul hdens_c)
      exact hc.integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
    have hi_2 : IntegrableOn
        (fun x : Vec3 => 152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 *
          ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
        (Metric.closedBall (0 : Vec3) (-s)) volume := by
      have hc : ContinuousOn
          (fun x : Vec3 => 152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 *
            ((curvNorm4 g4 0 (mkSpacetimePt4 s x)) ^ 3 *
              sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)))
          (Metric.closedBall (0 : Vec3) (-s)) := by
        simp_rw [curvNorm4_eq_sqrt]
        exact continuousOn_const.mul ((hS0_c.sqrt.pow 3).mul hdens_c)
      exact hc.integrableOn_compact (isCompact_closedBall (0 : Vec3) (-s))
    have hint_int := setIntegral_mono_on hi_lhs ((hi_div.add hi_1).add hi_2)
      measurableSet_closedBall hpw_int
    have ha123 := integral_add (hi_div.add hi_1) hi_2
    have ha12 := integral_add hi_div hi_1
    dsimp only [Pi.add_apply] at hint_int ha123 ha12
    rw [MeasureTheory.integral_const_mul, ha123, ha12,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul] at hint_int
    have hcs_w1 :
        (∫ x in Metric.closedBall (0 : Vec3) (-s),
          curvNorm4 g4 1 (mkSpacetimePt4 s x) * curvNormSq4 g4 0 (mkSpacetimePt4 s x) *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) ≤
        sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s := by
      have hc_f : ContinuousOn (fun x : Vec3 => curvNorm4 g4 1 (mkSpacetimePt4 s x))
          (Metric.closedBall (0 : Vec3) (-s)) := by
        simp_rw [curvNorm4_eq_sqrt]; exact hS1_c.sqrt
      have hcs := closedBall_weighted_cauchy_schwarz3 hc_f hS0_c hdens_c
        (fun _ _ => Real.sqrt_nonneg _)
      have h1 : (∫ x in Metric.closedBall (0 : Vec3) (-s),
          (curvNorm4 g4 1 (mkSpacetimePt4 s x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) = sliceCurvEnergySq4 g4 1 s := by
        unfold sliceCurvEnergySq4
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
        rw [curvNorm4_sq g4 1 _
          (genObserverNormSq4_nonneg hvac.lorentzian (hs_adm x hx) (hpt_adm _ (hs_adm x hx)).2.1 _)]
      have h2 : Real.sqrt (∫ x in Metric.closedBall (0 : Vec3) (-s),
          (curvNormSq4 g4 0 (mkSpacetimePt4 s x)) ^ 2 *
            sliceSpatialDensity4 g4 (mkSpacetimePt4 s x)) = sliceQuadCurvL24 g4 0 0 s := by
        unfold sliceQuadCurvL24
        congr 1
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
        have hsq := curvNorm4_sq g4 0 _
          (genObserverNormSq4_nonneg hvac.lorentzian (hs_adm x hx) (hpt_adm _ (hs_adm x hx)).2.1 _)
        rw [← hsq]; ring
      rw [h1, h2] at hcs
      exact hcs
    -- Lateral surface bound via `adm_unitObserverMetric4_coord_bounds` and `sliceCurvL34_sphere_trace_le`.
    have hside_le :
        |(-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
            (J_curl 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
              ∑ i : Fin 3, (om : Vec3) i *
                J_curl (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3))))
            ∂sphereMeasure3| ≤
        324 * Λ ^ 8 * windowDeformationMax4 dev Φ s *
          (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
            sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) := by
      have hpw_om : ∀ om : Metric.sphere (0 : Vec3) 1,
          ‖J_curl 0 (mkSpacetimePt4 s ((-s) • (om : Vec3))) +
            ∑ i : Fin 3, (om : Vec3) i *
              J_curl (spatialIdx4 i) (mkSpacetimePt4 s ((-s) • (om : Vec3)))‖ ≤
          12 * Λ ^ 5 * windowDeformationMax4 dev Φ s *
            (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 := by
        intro om
        rw [Real.norm_eq_abs]
        let q := mkSpacetimePt4 s ((-s) • (om : Vec3))
        have hq_ball : (-s) • (om : Vec3) ∈ Metric.closedBall (0 : Vec3) (-s) := by
          have hom1 : ‖(om : Vec3)‖ = 1 := by simp
          simp [Metric.mem_closedBall, norm_smul, abs_of_neg hs_neg, hom1]
        have hq_cone : q ∈ shrinkingCone4 R := hs_cone _ hq_ball
        have hq_adm : q ∈ windowAdmOpen4 W := hs_adm _ hq_ball
        obtain ⟨_, hunit_q, hsqrt_q⟩ := hpt_adm q hq_adm
        have hW_q := (curlIBPVec4_and_l4CurlCurrent4_norm_le hU_adm hg4_3 hvac hT_don hq_adm hunit_q).2.2
        rw [unitObserverDeformationNorm4_eq_observerDeformationNorm4] at hW_q
        have hlat_q := (adm_unitObserverMetric4_coord_bounds dev hΛ W hq_cone).2.1
          (l4CurlCurrent4 g4 (admObserverVec4 g4) q) om
        have hdef_q : observerDeformationNorm4 g4 q ≤ windowDeformationMax4 dev Φ s :=
          le_csSup hH_bdd_s ⟨(-s) • (om : Vec3), hq_ball, rfl⟩
        have hsdet_q : Real.sqrt (- (g4 q).det) ≤ Λ ^ 3 := by
          rw [hsqrt_q]
          calc admLapse4 g4 q * sliceSpatialDensity4 g4 q
              ≤ Λ * Λ ^ 2 := mul_le_mul (W.lapse_bounds q hq_cone).2.2
                  (sliceSpatialDensity4_bounds dev hΛ W hq_cone).2
                  (Real.sqrt_nonneg _) hΛ_pos.le
            _ = Λ ^ 3 := by ring
        have hfactor :
            J_curl 0 q + ∑ i : Fin 3, (om : Vec3) i * J_curl (spatialIdx4 i) q =
              Real.sqrt (- (g4 q).det) *
                (l4CurlCurrent4 g4 (admObserverVec4 g4) q 0 +
                  ∑ i : Fin 3, (om : Vec3) i *
                    l4CurlCurrent4 g4 (admObserverVec4 g4) q (spatialIdx4 i)) := by
          dsimp [J_curl]; simp only [Fin.sum_univ_three]; ring
        rw [hfactor, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hlat_le :
            |l4CurlCurrent4 g4 (admObserverVec4 g4) q 0 +
              ∑ i : Fin 3, (om : Vec3) i *
                l4CurlCurrent4 g4 (admObserverVec4 g4) q (spatialIdx4 i)| ≤
            12 * Λ ^ 2 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 q) ^ 3 := by
          calc |l4CurlCurrent4 g4 (admObserverVec4 g4) q 0 +
                ∑ i : Fin 3, (om : Vec3) i *
                  l4CurlCurrent4 g4 (admObserverVec4 g4) q (spatialIdx4 i)|
              ≤ 3 * Λ ^ 2 * Real.sqrt (dotProduct (l4CurlCurrent4 g4 (admObserverVec4 g4) q)
                  ((unitObserverMetric4 g4 q (admObserverVec4 g4 q)).mulVec
                    (l4CurlCurrent4 g4 (admObserverVec4 g4) q))) := hlat_q
            _ ≤ 3 * Λ ^ 2 * (4 * observerDeformationNorm4 g4 q * (curvNorm4 g4 0 q) ^ 3) :=
                mul_le_mul_of_nonneg_left hW_q (by positivity)
            _ ≤ 3 * Λ ^ 2 * (4 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 q) ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hdef_q (by norm_num))
                    (pow_nonneg (genObserverNorm4_nonneg _ _ _ _) 3)) (by positivity)
            _ = 12 * Λ ^ 2 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 q) ^ 3 := by ring
        calc Real.sqrt (- (g4 q).det) *
              |l4CurlCurrent4 g4 (admObserverVec4 g4) q 0 +
                ∑ i : Fin 3, (om : Vec3) i *
                  l4CurlCurrent4 g4 (admObserverVec4 g4) q (spatialIdx4 i)|
            ≤ Λ ^ 3 * (12 * Λ ^ 2 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 q) ^ 3) :=
              mul_le_mul hsdet_q hlat_le (abs_nonneg _) (by positivity)
          _ = 12 * Λ ^ 5 * windowDeformationMax4 dev Φ s * (curvNorm4 g4 0 q) ^ 3 := by ring
      let c_smul : Metric.sphere (0 : Vec3) 1 → Vec3 := fun om => (-s) • (om : Vec3)
      have hc_smul : Continuous c_smul :=
        (continuous_const : Continuous fun _ : Metric.sphere (0 : Vec3) 1 => -s).smul
          continuous_subtype_val
      have hmap_c : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
          mkSpacetimePt4 s ((-s) • (om : Vec3))) :=
        (continuous_mkSpacetimePt4_slice s).comp hc_smul
      have hmem_c : ∀ om : Metric.sphere (0 : Vec3) 1,
          mkSpacetimePt4 s ((-s) • (om : Vec3)) ∈ windowAdmOpen4 W := by
        intro om
        refine hs_adm ((-s) • (om : Vec3)) ?_
        have hom1 : ‖(om : Vec3)‖ = 1 := by simp
        simp [Metric.mem_closedBall, norm_smul, abs_of_neg hs_neg, hom1]
      have hcub_sph_int : Integrable
          (fun om : Metric.sphere (0 : Vec3) 1 =>
            12 * Λ ^ 5 * windowDeformationMax4 dev Φ s *
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3) sphereMeasure3 := by
        have hc : Continuous (fun om : Metric.sphere (0 : Vec3) 1 =>
            12 * Λ ^ 5 * windowDeformationMax4 dev Φ s *
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3) := by
          simp_rw [curvNorm4_eq_sqrt]
          exact continuous_const.mul
            ((((contDiffOn_curvNormSq4_and_rankedCurvCurrent4 dev W 0).1.continuousOn.comp_continuous
              hmap_c hmem_c).sqrt).pow 3)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hnb_sph := norm_integral_le_of_norm_le hcub_sph_int (Eventually.of_forall hpw_om)
      rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul] at hnb_sph
      rw [abs_mul, abs_of_nonneg (sq_nonneg (-s))]
      have hm1 := mul_le_mul_of_nonneg_left hnb_sph (sq_nonneg (-s))
      have htrace := sliceCurvL34_sphere_trace_le dev hΛ W ⟨le_trans hta hs.1, hs_neg⟩
      have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hs)
      have hm2 := mul_le_mul_of_nonneg_left htrace
        (mul_nonneg (by positivity : 0 ≤ 12 * Λ ^ 5) hH_s_nn)
      linarith [show (-s) ^ 2 * (12 * Λ ^ 5 * windowDeformationMax4 dev Φ s *
            ∫ om : Metric.sphere (0 : Vec3) 1,
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) =
          (12 * Λ ^ 5 * windowDeformationMax4 dev Φ s) *
            ((-s) ^ 2 * ∫ om : Metric.sphere (0 : Vec3) 1,
              (curvNorm4 g4 0 (mkSpacetimePt4 s ((-s) • (om : Vec3)))) ^ 3 ∂sphereMeasure3) by ring,
        show (12 * Λ ^ 5 * windowDeformationMax4 dev Φ s) *
            (27 * Λ ^ 3 * (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
              sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s)) =
          324 * Λ ^ 8 * windowDeformationMax4 dev Φ s *
            (((-s)⁻¹ + windowDeformationMax4 dev Φ s) * sliceCurvL34 g4 s +
              sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s) by ring]
    refine ⟨_, hd_mov, ?_⟩
    have hH_s_nn : 0 ≤ windowDeformationMax4 dev Φ s := hH_nn_full s (hI_sub hs)
    have hm_w1 := mul_le_mul_of_nonneg_left hcs_w1 (mul_nonneg (by positivity : 0 ≤ 40 * Λ) hH_s_nn)
    have hside_upper := (abs_le.mp hside_le).2
    dsimp only [B_tot, sliceCurvL4Pow4, sliceCurvL34] at hint_int hside_upper ⊢
    linarith
  -- Integrate `Λ⁻¹ sliceCurvL4Pow4 ≤ M' + B_tot` over `[t_a, t_b]` via clamped `AntitoneOn`.
  choose M'_fn hM'_hd hM'_le using fun s : Icc t_a t_b => hM_deriv s.1 s.2
  let clampI : ℝ → ℝ := fun s => max t_a (min t_b s)
  have hclamp_cont : Continuous clampI :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clampI s ∈ Icc t_a t_b := fun s =>
    ⟨le_max_left _ _, max_le htab.le (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Icc t_a t_b, clampI s = s := fun s hs => by
    dsimp [clampI]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let L_ext : ℝ → ℝ := fun s => Λ⁻¹ * sliceCurvL4Pow4 g4 (clampI s)
  let B_ext : ℝ → ℝ := fun s => B_tot (clampI s)
  have hL_ext_cont : Continuous L_ext :=
    continuous_const.mul (hL4_cont.comp_continuous hclamp_cont hclamp_mem)
  have hB_ext_cont : Continuous B_ext :=
    hB_cont.comp_continuous hclamp_cont hclamp_mem
  let I_L : ℝ → ℝ := fun v => ∫ u in t_a..v, L_ext u
  let I_B : ℝ → ℝ := fun v => ∫ u in t_a..v, B_ext u
  have hIL_deriv : ∀ s : ℝ, HasDerivAt I_L (L_ext s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hL_ext_cont.intervalIntegrable t_a s)
      (hL_ext_cont.stronglyMeasurableAtFilter volume (nhds s)) hL_ext_cont.continuousAt
  have hIB_deriv : ∀ s : ℝ, HasDerivAt I_B (B_ext s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hB_ext_cont.intervalIntegrable t_a s)
      (hB_ext_cont.stronglyMeasurableAtFilter volume (nhds s)) hB_ext_cont.continuousAt
  have hM_cont : ContinuousOn M_cap (Icc t_a t_b) :=
    fun s hs => (hM'_hd ⟨s, hs⟩).continuousAt.continuousWithinAt
  have hIL_cont : ContinuousOn I_L (Icc t_a t_b) :=
    (continuous_iff_continuousAt.mpr fun s => (hIL_deriv s).continuousAt).continuousOn
  have hIB_cont : ContinuousOn I_B (Icc t_a t_b) :=
    (continuous_iff_continuousAt.mpr fun s => (hIB_deriv s).continuousAt).continuousOn
  let dF_fn : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc t_a t_b then L_ext s - M'_fn ⟨s, hs⟩ - B_ext s else 0
  have hdF : ∀ s ∈ Ioo t_a t_b,
      HasDerivAt (fun v => I_L v - M_cap v - I_B v) (dF_fn s) s ∧ dF_fn s ≤ 0 := by
    intro s hs
    have hs_cc : s ∈ Icc t_a t_b := ⟨hs.1.le, hs.2.le⟩
    dsimp only [dF_fn]
    rw [dite_eq_left_of_eq_true (eq_true hs_cc)]
    refine ⟨((hIL_deriv s).sub (hM'_hd ⟨s, hs_cc⟩)).sub (hIB_deriv s), ?_⟩
    dsimp [L_ext, B_ext]; rw [hclamp_id s hs_cc]
    linarith [hM'_le ⟨s, hs_cc⟩]
  have hF_anti : AntitoneOn (fun v => I_L v - M_cap v - I_B v) (Icc t_a t_b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t_a t_b)
      ((hIL_cont.sub hM_cont).sub hIB_cont)
      (by rw [interior_Icc]; exact fun s hs => (hdF s hs).1.hasDerivWithinAt)
      (by rw [interior_Icc]; exact fun s hs => (hdF s hs).2)
  have hF_le := hF_anti ⟨le_rfl, htab.le⟩ ⟨htab.le, le_rfl⟩ htab.le
  have hIL_a : I_L t_a = 0 := intervalIntegral.integral_same
  have hIB_a : I_B t_a = 0 := intervalIntegral.integral_same
  have hIL_b : I_L t_b = Λ⁻¹ * ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s := by
    dsimp [I_L, L_ext]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le htab.le] at hs; rw [hclamp_id s hs]
  have hIB_b : I_B t_b = ∫ s in t_a..t_b, B_tot s := by
    dsimp [I_B, B_ext]
    exact intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le htab.le] at hs; rw [hclamp_id s hs]
  dsimp only at hF_le
  rw [hIL_a, hIB_a, hIL_b, hIB_b] at hF_le
  have hint_L4_raw :
      Λ⁻¹ * (∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s) ≤
        |M_cap t_b| + |M_cap t_a| + ∫ s in t_a..t_b, B_tot s := by
    linarith [le_abs_self (M_cap t_b), neg_le_abs (M_cap t_a)]
  -- Bound `|M_cap t_b| + |M_cap t_a|` and `∫ B_tot`.
  have hcaps_bound :
      l * Λ * (|M_cap t_b| + |M_cap t_a|) ≤ 4 * Λ ^ 3 * η * Z_bound := by
    have hca := hcap_le t_a ⟨le_rfl, htab.le⟩
    have hcb := hcap_le t_b ⟨htab.le, le_rfl⟩
    have hZa := hZ_le_bound t_a ⟨le_rfl, htab.le⟩
    have hZb := hZ_le_bound t_b ⟨htab.le, le_rfl⟩
    have hHa_nn := hH_nn_full t_a (hI_sub ⟨le_rfl, htab.le⟩)
    have hHb_nn := hH_nn_full t_b (hI_sub ⟨htab.le, le_rfl⟩)
    have h1 : |M_cap t_a| ≤ 4 * Λ ^ 2 * windowDeformationMax4 dev Φ t_a * Z_bound :=
      le_trans hca (mul_le_mul_of_nonneg_left hZa (by positivity))
    have h2 : |M_cap t_b| ≤ 4 * Λ ^ 2 * windowDeformationMax4 dev Φ t_b * Z_bound :=
      le_trans hcb (mul_le_mul_of_nonneg_left hZb (by positivity))
    have hm_sum := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by positivity : 0 ≤ l * Λ)
    have hm_ends := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH_ends (by positivity : 0 ≤ 4 * Λ ^ 3)) hZ_bound_nn
    linarith [show l * Λ * (4 * Λ ^ 2 * windowDeformationMax4 dev Φ t_b * Z_bound +
          4 * Λ ^ 2 * windowDeformationMax4 dev Φ t_a * Z_bound) =
        4 * Λ ^ 3 * (l * (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b)) *
          Z_bound by ring]
  have hpw_B : ∀ s ∈ Icc t_a t_b,
      B_tot s ≤
        (324 * Λ ^ 8 * (2 / d) * Z_bound) * windowDeformationMax4 dev Φ s +
        ((324 * Λ ^ 8 + 152 * Λ) * Z_bound) * (windowDeformationMax4 dev Φ s) ^ 2 +
        ((324 * Λ ^ 8 + 40 * Λ) * X) * (windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s) := by
    intro s hs
    dsimp only [B_tot]
    have hHs_nn := hH_nn_full s (hI_sub hs)
    have hinv_le : (-s)⁻¹ ≤ 2 / d := by
      have h1 := inv_anti₀ (half_pos hd) (hscale s hs)
      simpa [one_div_div] using h1
    have hZs := hZ_le_bound s hs
    have hw1s : sliceCurvEnergy4 g4 1 s ≤ X := le_csSup hw1_bdd ⟨s, hs, rfl⟩
    have hqs_nn : 0 ≤ sliceQuadCurvL24 g4 0 0 s := by
      unfold sliceQuadCurvL24; exact Real.sqrt_nonneg _
    have ht1 : (-s)⁻¹ * sliceCurvL34 g4 s ≤ (2 / d) * Z_bound :=
      mul_le_mul hinv_le hZs (sliceCurvL34_nonneg g4 s) (by positivity)
    have ht2 : windowDeformationMax4 dev Φ s * sliceCurvL34 g4 s ≤
        windowDeformationMax4 dev Φ s * Z_bound :=
      mul_le_mul_of_nonneg_left hZs hHs_nn
    have ht3 : sliceCurvEnergy4 g4 1 s * sliceQuadCurvL24 g4 0 0 s ≤
        X * sliceQuadCurvL24 g4 0 0 s :=
      mul_le_mul_of_nonneg_right hw1s hqs_nn
    have hm_324 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3)
      (mul_nonneg (by positivity : 0 ≤ 324 * Λ ^ 8) hHs_nn)
    have hm_40 := mul_le_mul_of_nonneg_left ht3
      (mul_nonneg (by positivity : 0 ≤ 40 * Λ) hHs_nn)
    have hm_152 := mul_le_mul_of_nonneg_left hZs
      (mul_nonneg (by positivity : 0 ≤ 152 * Λ) (sq_nonneg (windowDeformationMax4 dev Φ s)))
    linarith [show 324 * Λ ^ 8 * windowDeformationMax4 dev Φ s *
          (((2 / d) * Z_bound + windowDeformationMax4 dev Φ s * Z_bound) +
            X * sliceQuadCurvL24 g4 0 0 s) +
        40 * Λ * windowDeformationMax4 dev Φ s * (X * sliceQuadCurvL24 g4 0 0 s) +
        152 * Λ * (windowDeformationMax4 dev Φ s) ^ 2 * Z_bound =
      (324 * Λ ^ 8 * (2 / d) * Z_bound) * windowDeformationMax4 dev Φ s +
      ((324 * Λ ^ 8 + 152 * Λ) * Z_bound) * (windowDeformationMax4 dev Φ s) ^ 2 +
      ((324 * Λ ^ 8 + 40 * Λ) * X) *
        (windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s) by ring]
  have hi_B1 : IntervalIntegrable
      (fun s => (324 * Λ ^ 8 * (2 / d) * Z_bound) * windowDeformationMax4 dev Φ s)
      volume t_a t_b :=
    ((continuousOn_const.mul hH_cont).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
  have hi_B2 : IntervalIntegrable
      (fun s => ((324 * Λ ^ 8 + 152 * Λ) * Z_bound) * (windowDeformationMax4 dev Φ s) ^ 2)
      volume t_a t_b :=
    ((continuousOn_const.mul (hH_cont.pow 2)).mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
  have hi_B3 : IntervalIntegrable
      (fun s => ((324 * Λ ^ 8 + 40 * Λ) * X) *
        (windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s))
      volume t_a t_b :=
    ((continuousOn_const.mul (hH_cont.mul hq00_cont)).mono
      (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable
  have hint_B_mono := intervalIntegral.integral_mono_on htab.le
    ((hB_cont.mono (by rw [Set.uIcc_of_le htab.le])).intervalIntegrable)
    ((hi_B1.add hi_B2).add hi_B3) hpw_B
  rw [intervalIntegral.integral_add (hi_B1.add hi_B2) hi_B3,
      intervalIntegral.integral_add hi_B1 hi_B2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint_B_mono
  have hB_bound :
      l * Λ * (∫ s in t_a..t_b, B_tot s) ≤
        (1620 * Λ ^ 9 + 152 * Λ ^ 2) * η * Z_bound +
        (324 * Λ ^ 9 + 40 * Λ ^ 2) * η * X * Y := by
    have hm_B := mul_le_mul_of_nonneg_left hint_B_mono (by positivity : 0 ≤ l * Λ)
    have h2l_le4 : l * (2 / d) ≤ 4 := by
      rw [mul_div_assoc', div_le_iff₀ hd]; linarith
    have ht_1 : l * Λ * ((324 * Λ ^ 8 * (2 / d) * Z_bound) *
          (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s)) ≤
        1296 * Λ ^ 9 * η * Z_bound := by
      have ha := mul_le_mul_of_nonneg_left hint_H_le
        (mul_nonneg (by positivity : 0 ≤ 324 * Λ ^ 9 * (l * (2 / d))) hZ_bound_nn)
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2l_le4 (by positivity : 0 ≤ 324 * Λ ^ 9))
        (mul_nonneg hη_nn hZ_bound_nn)
      linarith [show l * Λ * ((324 * Λ ^ 8 * (2 / d) * Z_bound) *
            (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s)) =
          (324 * Λ ^ 9 * (l * (2 / d)) * Z_bound) *
            (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) by ring,
        show (324 * Λ ^ 9 * 4) * (η * Z_bound) = 1296 * Λ ^ 9 * η * Z_bound by ring]
    have ht_2 : l * Λ * (((324 * Λ ^ 8 + 152 * Λ) * Z_bound) *
          (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2)) ≤
        (324 * Λ ^ 9 + 152 * Λ ^ 2) * η * Z_bound := by
      have hη2_le_η : η ^ 2 ≤ η := by nlinarith
      have ha := mul_le_mul_of_nonneg_left (le_trans hH2_int hη2_le_η)
        (mul_nonneg (by positivity : 0 ≤ 324 * Λ ^ 9 + 152 * Λ ^ 2) hZ_bound_nn)
      linarith [show l * Λ * (((324 * Λ ^ 8 + 152 * Λ) * Z_bound) *
            (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2)) =
          ((324 * Λ ^ 9 + 152 * Λ ^ 2) * Z_bound) *
            (l * ∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) by ring]
    have ht_3 : l * Λ * (((324 * Λ ^ 8 + 40 * Λ) * X) *
          (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s)) ≤
        (324 * Λ ^ 9 + 40 * Λ ^ 2) * η * X * Y := by
      have ha := mul_le_mul_of_nonneg_left hl_int_HQ_le
        (mul_nonneg (by positivity : 0 ≤ 324 * Λ ^ 9 + 40 * Λ ^ 2) hX_nn)
      linarith [show l * Λ * (((324 * Λ ^ 8 + 40 * Λ) * X) *
            (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s)) =
          ((324 * Λ ^ 9 + 40 * Λ ^ 2) * X) *
            (l * ∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s) by ring]
    linarith [show l * Λ * ((324 * Λ ^ 8 * (2 / d) * Z_bound) *
            (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) +
          ((324 * Λ ^ 8 + 152 * Λ) * Z_bound) *
            (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) +
          ((324 * Λ ^ 8 + 40 * Λ) * X) *
            (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s)) =
        l * Λ * ((324 * Λ ^ 8 * (2 / d) * Z_bound) *
          (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s)) +
        l * Λ * (((324 * Λ ^ 8 + 152 * Λ) * Z_bound) *
          (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2)) +
        l * Λ * (((324 * Λ ^ 8 + 40 * Λ) * X) *
          (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s * sliceQuadCurvL24 g4 0 0 s)) by ring]
  -- Assemble `Y² ≤ 1500000 * Λ ^ 17 * η * (X + A / l) * Y` and cancel `Y` when `Y > 0`.
  have hY2_eq : Y ^ 2 = l * Λ * (Λ⁻¹ * ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s) := by
    have hL4_int_nn : 0 ≤ ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s :=
      intervalIntegral.integral_nonneg htab.le fun s _ => sliceCurvL4Pow4_nonneg g4 s
    dsimp [Y]
    rw [Real.sq_sqrt (mul_nonneg hl_pos.le hL4_int_nn)]
    field_simp [hΛ_pos.ne']
  have hY2_le : Y ^ 2 ≤ 1500000 * Λ ^ 17 * η * (X + A / l) * Y := by
    have hm_raw := mul_le_mul_of_nonneg_left hint_L4_raw (by positivity : 0 ≤ l * Λ)
    rw [← hY2_eq] at hm_raw
    have hΛ7 : (128 : ℝ) ≤ Λ ^ 7 := by
      calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
        _ ≤ Λ ^ 7 := pow_le_pow_left₀ (by norm_num) hΛ 7
    have hΛ8 : (256 : ℝ) ≤ Λ ^ 8 := by
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ Λ ^ 8 := pow_le_pow_left₀ (by norm_num) hΛ 8
    have h4Λ3_le : 4 * Λ ^ 3 ≤ Λ ^ 9 := by
      have : Λ ^ 9 = Λ ^ 3 * (Λ ^ 6) := by ring
      have h6 : (64 : ℝ) ≤ Λ ^ 6 := by
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ Λ ^ 6 := pow_le_pow_left₀ (by norm_num) hΛ 6
      nlinarith [pow_pos hΛ_pos 3]
    have h152Λ2_le : 152 * Λ ^ 2 ≤ 2 * Λ ^ 9 := by
      have : Λ ^ 9 = Λ ^ 2 * Λ ^ 7 := by ring
      nlinarith [pow_pos hΛ_pos 2]
    have h40Λ2_le : 40 * Λ ^ 2 ≤ Λ ^ 9 := by
      have : Λ ^ 9 = Λ ^ 2 * Λ ^ 7 := by ring
      nlinarith [pow_pos hΛ_pos 2]
    have hZb_le : Z_bound ≤ 921 * Λ ^ 8 * (X + A / l) * Y := by
      dsimp [Z_bound]
      have h2_le : (2 : ℝ) + 920 * Λ ^ 8 ≤ 921 * Λ ^ 8 := by linarith
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2_le (add_nonneg (div_nonneg hA_nn hl_pos.le) hX_nn)) hY_nn
      linarith [show 921 * Λ ^ 8 * (A / l + X) * Y = 921 * Λ ^ 8 * (X + A / l) * Y by ring]
    have hcoef_Z : 4 * Λ ^ 3 + (1620 * Λ ^ 9 + 152 * Λ ^ 2) ≤ 1623 * Λ ^ 9 := by linarith
    have hcoef_XY : 324 * Λ ^ 9 + 40 * Λ ^ 2 ≤ 325 * Λ ^ 9 := by linarith
    have hstep1 : Y ^ 2 ≤ 1623 * Λ ^ 9 * η * Z_bound + 325 * Λ ^ 9 * η * X * Y := by
      have hm_cZ := mul_le_mul_of_nonneg_right hcoef_Z (mul_nonneg hη_nn hZ_bound_nn)
      have hm_cX := mul_le_mul_of_nonneg_right hcoef_XY
        (mul_nonneg hη_nn (mul_nonneg hX_nn hY_nn))
      linarith [hm_raw, hcaps_bound, hB_bound]
    have hm_Zb := mul_le_mul_of_nonneg_left hZb_le
      (mul_nonneg (by positivity : 0 ≤ 1623 * Λ ^ 9) hη_nn)
    have hextra_A : 0 ≤ 325 * Λ ^ 9 * η * (A / l) * Y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hη_nn) (div_nonneg hA_nn hl_pos.le)) hY_nn
    have h325_le : 325 * Λ ^ 9 ≤ 5217 * Λ ^ 17 := by
      have hΛ8_ge1 : (1 : ℝ) ≤ Λ ^ 8 := by linarith
      calc 325 * Λ ^ 9 ≤ 5217 * Λ ^ 9 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hΛ_pos.le 9)
        _ = 5217 * Λ ^ 9 * 1 := by ring
        _ ≤ 5217 * Λ ^ 9 * Λ ^ 8 :=
            mul_le_mul_of_nonneg_left hΛ8_ge1 (mul_nonneg (by norm_num) (pow_nonneg hΛ_pos.le 9))
        _ = 5217 * Λ ^ 17 := by ring
    have hm_325 := mul_le_mul_of_nonneg_right h325_le
      (mul_nonneg hη_nn (mul_nonneg (add_nonneg hX_nn (div_nonneg hA_nn hl_pos.le)) hY_nn))
    linarith [show (1623 * Λ ^ 9 * η) * (921 * Λ ^ 8 * (X + A / l) * Y) =
        1494783 * Λ ^ 17 * η * (X + A / l) * Y by ring,
      show 325 * Λ ^ 9 * η * X * Y + 325 * Λ ^ 9 * η * (A / l) * Y =
        (325 * Λ ^ 9) * (η * ((X + A / l) * Y)) by ring,
      show (5217 * Λ ^ 17) * (η * ((X + A / l) * Y)) =
        5217 * Λ ^ 17 * η * (X + A / l) * Y by ring,
      show 1494783 * Λ ^ 17 * η * (X + A / l) * Y + 5217 * Λ ^ 17 * η * (X + A / l) * Y =
        1500000 * Λ ^ 17 * η * (X + A / l) * Y by ring]
  by_cases hY0 : Y = 0
  · rw [hY0]
    exact mul_nonneg (mul_nonneg (by positivity) hη_nn)
      (add_nonneg hX_nn (div_nonneg hA_nn hl_pos.le))
  · have hY_pos : 0 < Y := lt_of_le_of_ne hY_nn (Ne.symm hY0)
    exact le_of_mul_le_mul_right (by simpa [sq] using hY2_le) hY_pos

/-- **Short-Slab Rank-1 Commuted Curvature Energy Closure (Equation (4))**:
There exist universal functions `η_slab1 : ℝ → ℝ` and `C_slab1 : ℝ → ℝ` (depending **only** on `Λ`,
with `0 < η_slab1 Λ` and `0 < C_slab1 Λ` for all `Λ ≥ 2`) such that on any short slab
`[t_a, t_b] ⊆ [-R, 0)` of length `l = t_b - t_a > 0` at dyadic scale `d > 0` satisfying
`l ≤ 2 d`, `∀ s ∈ [t_a, t_b], d / 2 ≤ -s`, `0 ≤ η ≤ η_slab1 Λ`,
`l * ∫_{t_a}^{t_b} H(s)² ds ≤ η²`, and `l * (H(t_a) + H(t_b)) ≤ η`, one has for **all**
`t ∈ [t_a, t_b]`:
`w₁(t) ≤ (1 + C_slab1 Λ * η) * w₁(t_a) + C_slab1 Λ * η * (A / l)`,
where `A = sup_{s ∈ [t_a, t_b]} w₀(s)`. -/
theorem sliceCurvEnergy4_one_short_slab_le :
    ∃ (η_slab1 C_slab1 : ℝ → ℝ),
      (∀ Λ : ℝ, (2 : ℝ) ≤ Λ → 0 < η_slab1 Λ ∧ 0 < C_slab1 Λ) ∧
      ∀ {M : Type*} [TopologicalSpace M]
        (dev : VacuumDevelopment4 M) {R Λ : ℝ} (_hR : 0 < R) (_hΛ : (2 : ℝ) ≤ Λ)
        {Φ : SpacetimePt4 → M} (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
        {t_a t_b d η : ℝ},
        -R ≤ t_a → t_a < t_b → t_b < 0 →
        0 < d → t_b - t_a ≤ 2 * d →
        (∀ s ∈ Icc t_a t_b, d / 2 ≤ -s) →
        0 ≤ η → η ≤ η_slab1 Λ →
        (t_b - t_a) * (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) ≤ η ^ 2 →
        (t_b - t_a) * (windowDeformationMax4 dev Φ t_a + windowDeformationMax4 dev Φ t_b) ≤ η →
        let g4 := dev.pullbackMetric Φ
        let l := t_b - t_a
        let A := sSup (sliceCurvEnergy4 g4 0 '' Icc t_a t_b)
        ∀ t ∈ Icc t_a t_b,
          sliceCurvEnergy4 g4 1 t ≤
            (1 + C_slab1 Λ * η) * sliceCurvEnergy4 g4 1 t_a +
              C_slab1 Λ * η * (A / l) := by
  obtain ⟨C₁, hC₁_nn, hgron1⟩ := sliceCurvEnergy4_gronwall_le 1
  let c₄ : ℝ → ℝ := fun Λ => 4 * Λ * (C₁ + 1) * (1500000 * Λ ^ 17)
  let η_slab1 : ℝ → ℝ := fun Λ =>
    ((1 : ℝ) / 2) / (115 * Λ ^ 8 + 52 * Λ + c₄ Λ)
  let C_slab1 : ℝ → ℝ := fun Λ => 2 * c₄ Λ + 208 * Λ
  refine ⟨η_slab1, C_slab1, ?_, ?_⟩
  · intro Λ hΛ
    have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
    have hc₄_pos : 0 < c₄ Λ := by dsimp [c₄]; positivity
    exact ⟨by dsimp [η_slab1]; positivity, by dsimp [C_slab1]; positivity⟩
  · intro M _ dev R Λ hR hΛ Φ W t_a t_b d η hta htab htb hd hl_le hscale hη_nn hη_le
      hH2_int hH_ends g4 l A t ht
    have hl_pos : 0 < l := sub_pos.mpr htab
    have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
    have hc₄_pos : 0 < c₄ Λ := by dsimp [c₄]; positivity
    have hdenom_pos : 0 < 115 * Λ ^ 8 + 52 * Λ + c₄ Λ := by positivity
    have hsum_η : (115 * Λ ^ 8 + 52 * Λ + c₄ Λ) * η ≤ (1 : ℝ) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hη_le hdenom_pos.le
      dsimp [η_slab1] at hm
      rwa [mul_div_cancel₀ _ hdenom_pos.ne'] at hm
    have hη_115 : 115 * Λ ^ 8 * η ≤ (1 : ℝ) / 2 := by
      nlinarith [show 0 ≤ (52 * Λ + c₄ Λ) * η from mul_nonneg (by positivity) hη_nn]
    have hη_52 : 52 * Λ * η ≤ (1 : ℝ) / 2 := by
      nlinarith [show 0 ≤ (115 * Λ ^ 8 + c₄ Λ) * η from mul_nonneg (by positivity) hη_nn]
    have hη_c4 : c₄ Λ * η ≤ (1 : ℝ) / 2 := by
      nlinarith [show 0 ≤ (115 * Λ ^ 8 + 52 * Λ) * η from mul_nonneg (by positivity) hη_nn]
    have hr_pos : 0 < -t_b := neg_pos.mpr htb
    have hr_le : -t_b ≤ R := by linarith [hta, htab]
    have hI_sub : Icc t_a t_b ⊆ Icc (-R) (-(-t_b)) := fun s hs =>
      ⟨le_trans hta hs.1, by simpa using hs.2⟩
    have hI_ne : (Icc t_a t_b).Nonempty := ⟨t_a, le_rfl, htab.le⟩
    obtain ⟨hH_cont_full, hH_nn_full, _⟩ :=
      continuousOn_windowDeformationMax4 dev W hr_pos hr_le
    have hH_cont : ContinuousOn (windowDeformationMax4 dev Φ) (Icc t_a t_b) :=
      hH_cont_full.mono hI_sub
    have hw0_cont : ContinuousOn (sliceCurvEnergy4 g4 0) (Icc t_a t_b) :=
      (continuousOn_sliceCurvEnergy4 dev hΛ W 0 hr_pos hr_le).mono hI_sub
    have hw1_cont : ContinuousOn (sliceCurvEnergy4 g4 1) (Icc t_a t_b) :=
      (continuousOn_sliceCurvEnergy4 dev hΛ W 1 hr_pos hr_le).mono hI_sub
    have hq00_cont : ContinuousOn (sliceQuadCurvL24 g4 0 0) (Icc t_a t_b) :=
      (continuousOn_sliceQuadCurvL24 dev W 0 0 hr_pos hr_le).mono hI_sub
    have hw0_bdd : BddAbove (sliceCurvEnergy4 g4 0 '' Icc t_a t_b) :=
      (isCompact_Icc.image_of_continuousOn hw0_cont).bddAbove
    have hw1_bdd : BddAbove (sliceCurvEnergy4 g4 1 '' Icc t_a t_b) :=
      (isCompact_Icc.image_of_continuousOn hw1_cont).bddAbove
    let X : ℝ := sSup (sliceCurvEnergy4 g4 1 '' Icc t_a t_b)
    let Y : ℝ := Real.sqrt (l * ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s)
    have hA_nn : 0 ≤ A :=
      le_trans (Real.sqrt_nonneg _) (le_csSup hw0_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
    have hX_nn : 0 ≤ X :=
      le_trans (Real.sqrt_nonneg _) (le_csSup hw1_bdd ⟨t_a, ⟨le_rfl, htab.le⟩, rfl⟩)
    have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
    have hY_le : Y ≤ 1500000 * Λ ^ 17 * η * (X + A / l) :=
      sliceCurvL4_short_slab_le dev hR hΛ W hta htab htb hd hl_le hscale hη_nn hH2_int
        hH_ends hη_115
    have hint_H_le : (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) ≤ η := by
      have hcs := interval_cauchy_schwarz htab.le (continuousOn_const (c := (1 : ℝ))) hH_cont
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      change (∫ s in t_a..t_b, windowDeformationMax4 dev Φ s) ≤
        Real.sqrt l * Real.sqrt (∫ s in t_a..t_b, (windowDeformationMax4 dev Φ s) ^ 2) at hcs
      rw [← Real.sqrt_mul hl_pos.le] at hcs
      exact le_trans hcs (by rw [← Real.sqrt_sq hη_nn]; exact Real.sqrt_le_sqrt hH2_int)
    have hint_Q_le : (∫ s in t_a..t_b, sliceQuadCurvL24 g4 0 0 s) ≤ Y := by
      have hcs := interval_cauchy_schwarz htab.le (continuousOn_const (c := (1 : ℝ))) hq00_cont
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      have hcongr : (∫ s in t_a..t_b, (sliceQuadCurvL24 g4 0 0 s) ^ 2) =
          ∫ s in t_a..t_b, sliceCurvL4Pow4 g4 s :=
        intervalIntegral.integral_congr fun s _ => sliceQuadCurvL24_zero_zero_sq g4 s
      change (∫ s in t_a..t_b, sliceQuadCurvL24 g4 0 0 s) ≤
        Real.sqrt l * Real.sqrt (∫ s in t_a..t_b, (sliceQuadCurvL24 g4 0 0 s) ^ 2) at hcs
      rw [hcongr, ← Real.sqrt_mul hl_pos.le] at hcs
      exact hcs
    -- Pointwise bound on `w₁(s)` for any `s ∈ [t_a, t_b]` via `sliceCurvEnergy4_gronwall_le 1`.
    have hpt_w1 : ∀ s ∈ Icc t_a t_b,
        sliceCurvEnergy4 g4 1 s ≤
          (1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a +
          c₄ Λ * η * X + c₄ Λ * η * (A / l) := by
      intro s hs
      have hg1 := hgron1 dev hR hΛ W hta hs.1 (lt_of_le_of_lt hs.2 htb)
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.cast_one] at hg1
      have h52 : 2 * Λ * (8 * (1 : ℝ) + 18) = 52 * Λ := by ring
      rw [h52] at hg1
      have hsub_H : (∫ u in t_a..s, windowDeformationMax4 dev Φ u) ≤ η := by
        have hHi : ∀ x y : ℝ, t_a ≤ x → x ≤ y → y ≤ t_b →
            IntervalIntegrable (windowDeformationMax4 dev Φ) volume x y := fun x y hx hxy hy =>
          (hH_cont.mono (by rw [Set.uIcc_of_le hxy]; exact fun u hu =>
            ⟨le_trans hx hu.1, le_trans hu.2 hy⟩)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hHi t_a s le_rfl hs.1 hs.2) (hHi s t_b hs.1 hs.2 le_rfl)
        have hnn_r : 0 ≤ ∫ u in s..t_b, windowDeformationMax4 dev Φ u :=
          intervalIntegral.integral_nonneg hs.2 fun u hu => hH_nn_full u (hI_sub ⟨le_trans hs.1 hu.1, hu.2⟩)
        linarith
      have hsub_Q : (∫ u in t_a..s, sliceQuadCurvL24 g4 0 0 u) ≤ Y := by
        have hQi : ∀ x y : ℝ, t_a ≤ x → x ≤ y → y ≤ t_b →
            IntervalIntegrable (sliceQuadCurvL24 g4 0 0) volume x y := fun x y hx hxy hy =>
          (hq00_cont.mono (by rw [Set.uIcc_of_le hxy]; exact fun u hu =>
            ⟨le_trans hx hu.1, le_trans hu.2 hy⟩)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hQi t_a s le_rfl hs.1 hs.2) (hQi s t_b hs.1 hs.2 le_rfl)
        have hnn_r : 0 ≤ ∫ u in s..t_b, sliceQuadCurvL24 g4 0 0 u :=
          intervalIntegral.integral_nonneg hs.2 fun u _ => by
            unfold sliceQuadCurvL24; exact Real.sqrt_nonneg _
        linarith
      have hsub_H_nn : 0 ≤ ∫ u in t_a..s, windowDeformationMax4 dev Φ u :=
        intervalIntegral.integral_nonneg hs.1 fun u hu =>
          hH_nn_full u (hI_sub ⟨hu.1, le_trans hu.2 hs.2⟩)
      have hexp_le : Real.exp (52 * Λ * ∫ u in t_a..s, windowDeformationMax4 dev Φ u) ≤
          1 + 104 * Λ * η := by
        have hx_le : 52 * Λ * (∫ u in t_a..s, windowDeformationMax4 dev Φ u) ≤ 52 * Λ * η :=
          mul_le_mul_of_nonneg_left hsub_H (by positivity)
        calc Real.exp (52 * Λ * ∫ u in t_a..s, windowDeformationMax4 dev Φ u)
            ≤ Real.exp (52 * Λ * η) := Real.exp_le_exp.mpr hx_le
          _ ≤ 1 + 2 * (52 * Λ * η) :=
              exp_le_one_add_two_mul_of_le_half (by positivity) hη_52
          _ = 1 + 104 * Λ * η := by ring
      have hexp_le2 : 1 + 104 * Λ * η ≤ 2 := by linarith
      have hw1a_nn : 0 ≤ sliceCurvEnergy4 g4 1 t_a := Real.sqrt_nonneg _
      have hQ_nn : 0 ≤ ∫ u in t_a..s, sliceQuadCurvL24 g4 0 0 u :=
        intervalIntegral.integral_nonneg hs.1 fun u _ => by
          unfold sliceQuadCurvL24; exact Real.sqrt_nonneg _
      have hstep_g :
          sliceCurvEnergy4 g4 1 s ≤
            (1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a + 4 * Λ * (C₁ + 1) * Y := by
        have hinner_le :
            sliceCurvEnergy4 g4 1 t_a + 2 * Λ * C₁ * (∫ u in t_a..s, sliceQuadCurvL24 g4 0 0 u) ≤
              sliceCurvEnergy4 g4 1 t_a + 2 * Λ * C₁ * Y :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_Q (by positivity : 0 ≤ 2 * Λ * C₁))
        have hm1 := mul_le_mul hexp_le hinner_le
          (add_nonneg hw1a_nn (mul_nonneg (by positivity) hQ_nn))
          (by positivity)
        have hm2 : (1 + 104 * Λ * η) * (2 * Λ * C₁ * Y) ≤ 4 * Λ * (C₁ + 1) * Y := by
          have h2ΛC : 2 * Λ * C₁ ≤ 2 * Λ * (C₁ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have ha : (1 + 104 * Λ * η) * (2 * Λ * C₁) ≤ 2 * (2 * Λ * (C₁ + 1)) :=
            mul_le_mul hexp_le2 h2ΛC (mul_nonneg (by positivity) hC₁_nn) (by norm_num)
          have hb := mul_le_mul_of_nonneg_right ha hY_nn
          linarith [show (1 + 104 * Λ * η) * (2 * Λ * C₁ * Y) =
              ((1 + 104 * Λ * η) * (2 * Λ * C₁)) * Y by ring,
            show 2 * (2 * Λ * (C₁ + 1)) * Y = 4 * Λ * (C₁ + 1) * Y by ring]
        linarith [show (1 + 104 * Λ * η) * (sliceCurvEnergy4 g4 1 t_a + 2 * Λ * C₁ * Y) =
          (1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a +
            (1 + 104 * Λ * η) * (2 * Λ * C₁ * Y) by ring]
      have hm_Y := mul_le_mul_of_nonneg_left hY_le
        (by positivity : 0 ≤ 4 * Λ * (C₁ + 1))
      dsimp only [c₄]
      linarith [show 4 * Λ * (C₁ + 1) * (1500000 * Λ ^ 17 * η * (X + A / l)) =
        4 * Λ * (C₁ + 1) * (1500000 * Λ ^ 17) * η * X +
          4 * Λ * (C₁ + 1) * (1500000 * Λ ^ 17) * η * (A / l) by ring]
    -- Take `sSup` on `[t_a, t_b]` and absorb `c₄ Λ * η * X` using `(1 - u)(1 + 2u) ≥ 1` (`0 ≤ u ≤ 1/2`).
    have hX_sup : X ≤
        (1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a +
        c₄ Λ * η * X + c₄ Λ * η * (A / l) := by
      refine csSup_le (hI_ne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hpt_w1 s hs
    obtain ⟨c4v, hc4v⟩ : ∃ c4v : ℝ, c4v = c₄ Λ := ⟨_, rfl⟩
    have hc4v_pos : 0 < c4v := hc4v ▸ hc₄_pos
    have h1_sub : (1 - c4v * η) * X ≤
        (1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a + c4v * η * (A / l) := by
      rw [hc4v]; linarith
    let u : ℝ := c4v * η
    have hu0 : 0 ≤ u := mul_nonneg hc4v_pos.le hη_nn
    have hu1 : u ≤ (1 : ℝ) / 2 := by dsimp [u]; rwa [hc4v]
    have hinv_amp : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have hw1a_nn : 0 ≤ sliceCurvEnergy4 g4 1 t_a := Real.sqrt_nonneg _
    have hAl_nn : 0 ≤ A / l := div_nonneg hA_nn hl_pos.le
    have hC_eq : C_slab1 Λ = 2 * c4v + 208 * Λ := by dsimp [C_slab1]; rw [hc4v]
    have hX_final : X ≤
        (1 + C_slab1 Λ * η) * sliceCurvEnergy4 g4 1 t_a + C_slab1 Λ * η * (A / l) := by
      rw [hC_eq]
      have hm_amp := mul_le_mul_of_nonneg_right h1_sub (by positivity : 0 ≤ 1 + 2 * u)
      have hlhs_ge : X ≤ ((1 - u) * X) * (1 + 2 * u) := by
        have hm := mul_le_mul_of_nonneg_right hinv_amp hX_nn
        linarith [show ((1 - u) * X) * (1 + 2 * u) = ((1 - u) * (1 + 2 * u)) * X by ring]
      have hc1 : (1 + 2 * u) * (1 + 104 * Λ * η) ≤ 1 + (2 * c4v + 208 * Λ) * η := by
        have h2u : 2 * u ≤ 1 := by linarith
        have hquad : 2 * u * (104 * Λ * η) ≤ 104 * Λ * η := by
          have hm := mul_le_mul_of_nonneg_right h2u (by positivity : 0 ≤ 104 * Λ * η)
          linarith
        dsimp [u] at hquad ⊢
        linarith [show (1 + 2 * (c4v * η)) * (1 + 104 * Λ * η) =
          1 + 2 * c4v * η + 104 * Λ * η + 2 * (c4v * η) * (104 * Λ * η) by ring,
          show (2 * c4v + 208 * Λ) * η = 2 * c4v * η + 208 * Λ * η by ring]
      have hc2 : (1 + 2 * u) * (c4v * η) ≤ (2 * c4v + 208 * Λ) * η := by
        have h2u : 1 + 2 * u ≤ 2 := by linarith
        have hm := mul_le_mul_of_nonneg_right h2u (mul_nonneg hc4v_pos.le hη_nn)
        have h208 : 0 ≤ 208 * Λ * η := by positivity
        dsimp [u] at hm ⊢
        linarith [show 2 * (c4v * η) = 2 * c4v * η by ring,
          show (2 * c4v + 208 * Λ) * η = 2 * c4v * η + 208 * Λ * η by ring]
      have hm1 := mul_le_mul_of_nonneg_right hc1 hw1a_nn
      have hm2 := mul_le_mul_of_nonneg_right hc2 hAl_nn
      dsimp only [u] at hlhs_ge hm_amp
      linarith [show ((1 + 104 * Λ * η) * sliceCurvEnergy4 g4 1 t_a + c4v * η * (A / l)) *
            (1 + 2 * (c4v * η)) =
          ((1 + 2 * (c4v * η)) * (1 + 104 * Λ * η)) * sliceCurvEnergy4 g4 1 t_a +
            ((1 + 2 * (c4v * η)) * (c4v * η)) * (A / l) by ring]
    exact le_trans (le_csSup hw1_bdd ⟨t, ht, rfl⟩) hX_final

end TruthMines.VacuumShrinkingEndContinuation
end
