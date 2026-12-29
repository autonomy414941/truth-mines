module

public import TruthMines.Results.VacuumShrinkingEndContinuation.RankedCurvCurrent

/-!
# Coordinate Diffeomorphism Covariance, Compatible Chart Pullbacks, and Spatial Rescaling

This module proves full diffeomorphism naturality of the 4D Lorentzian Einstein vacuum calculus
on `SpacetimePt4` and specializes it to compatible smooth oriented window charts and slice-preserving
spatial rescalings:

1. **Coordinate diffeomorphism pullback (`jacMatrix4`, `pullbackSym2Field4`)**:
   chain rule for `pderivE4`, Jacobian determinant agreement with `LinearMap.det (fderiv ℝ ψ q)`,
   pullback composition `(ψ₂ ∘ ψ₁)^* g = ψ₁^* (ψ₂^* g)`, Lorentzian signature invariance
   `isLorentzianMetric4_pullback`, Christoffel transformation law `christoffel4_pullback_eq`,
   vector and covector/`(0, 2)` covariant derivative naturality `covDerivVec4_pullback_eq`,
   `covDerivGen4_pullback_one_eq`, and `covDerivGen4_pullback_two_eq`, Riemann and Ricci curvature
   tensoriality `riemann4_pullback_eq` and `ricci4_pullback_eq`, and 4D vacuum invariance
   `satisfiesEinsteinVacuum4_pullback`.
2. **Compatible window chart representation (`VacuumDevelopment4.pullbackMetric`)**:
   chart-independence of `dev.pullbackMetric Φ` and `dev.pullbackTimePairing Φ` across covering
   atlas charts, `C^∞` smoothness and 4D Einstein vacuum satisfaction on `W.chart.target`, and
   composition with differentiable coordinate maps `Ψ`.
3. **Slice-preserving spatial rescaling (`spatialRescale4`)**:
   exact ADM transformation formulas (`n' = n ∘ Ψ`, `h' = α² (h ∘ Ψ)`,
   `β' = α⁻¹ (β ∘ Ψ - α' x)`), pushforward invariance of the unit slice-normal observer
   `(dΨ) T' = T ∘ Ψ`, and exact pointwise invariance of the observer deformation norm
   `observerDeformationNorm4 (pullbackSym2Field4 g (spatialRescale4 α)) q =
     observerDeformationNorm4 g (spatialRescale4 α q)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Coordinate diffeomorphism calculus on `SpacetimePt4` -/

/-- Jacobian matrix `J^μ_a(q) = ∂_a ψ^μ(q)` of a map `ψ : SpacetimePt4 → SpacetimePt4`. -/
def jacMatrix4 (ψ : SpacetimePt4 → SpacetimePt4) (q : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ a => pderivE4 a (fun y => ψ y μ) q

/-- Coordinate pullback `(ψ^* g4)(q)_{ab} = ∑_{μ, ν} g4(ψ(q))_{μν} ∂_a ψ^μ(q) ∂_b ψ^ν(q)` of a
`(0, 2)` tensor field `g4 : Sym2Field4` along `ψ : SpacetimePt4 → SpacetimePt4`. -/
def pullbackSym2Field4 (g4 : Sym2Field4) (ψ : SpacetimePt4 → SpacetimePt4) : Sym2Field4 :=
  fun q =>
    Matrix.of fun a b =>
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        g4 (ψ q) μ ν * jacMatrix4 ψ q μ a * jacMatrix4 ψ q ν b

lemma pullbackSym2Field4_eq_matrix_mul (g4 : Sym2Field4)
    (ψ : SpacetimePt4 → SpacetimePt4) (q : SpacetimePt4) :
    pullbackSym2Field4 g4 ψ q = (jacMatrix4 ψ q)ᵀ * g4 (ψ q) * jacMatrix4 ψ q := by
  ext a b
  simp only [pullbackSym2Field4, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four]
  ring

@[simp]
lemma basisE4_apply (μ ν : Fin 4) :
    basisE4 μ ν = if ν = μ then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma spacetimePt4_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SpacetimePt4) (ν : Fin 4) :
    (∑ i ∈ s, f i) ν = ∑ i ∈ s, (f i) ν := by
  have h := congrFun (WithLp.ofLp_sum 2 (Fin 4 → ℝ) s f) ν
  simp [h]

lemma spacetimePt4_eq_sum_basisE4 (v : SpacetimePt4) :
    v = ∑ μ : Fin 4, (v μ) • basisE4 μ := by
  ext ν
  rw [spacetimePt4_sum_apply]
  have h1 : ∀ μ : Fin 4, ((v μ) • basisE4 μ) ν = if ν = μ then v μ else 0 := by
    intro μ
    change v μ * basisE4 μ ν = _
    rw [basisE4_apply]
    split_ifs <;> ring
  simp_rw [h1]
  simp

lemma pderivE4_eq_of_eventuallyEq (a : Fin 4) {f₁ f₂ : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h : f₁ =ᶠ[nhds q] f₂) :
    pderivE4 a f₁ q = pderivE4 a f₂ q := by
  unfold pderivE4
  rw [h.fderiv_eq]

lemma pderivE4_coord_self (a μ : Fin 4) (q : SpacetimePt4) :
    pderivE4 a (fun y : SpacetimePt4 => y μ) q = if μ = a then 1 else 0 := by
  unfold pderivE4
  change fderiv ℝ (coordCLM4 μ) q (basisE4 a) = _
  rw [(coordCLM4 μ).fderiv]
  change (basisE4 a) μ = _
  exact basisE4_apply a μ

lemma differentiableAt_spacetimePt4_iff {ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4} :
    DifferentiableAt ℝ ψ q ↔ ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => ψ y μ) q := by
  constructor
  · intro h μ
    exact (coordCLM4 μ).differentiableAt.comp q h
  · intro h
    have hsum : ψ = fun y => ∑ μ : Fin 4, (ψ y μ) • basisE4 μ := by
      ext y ν; exact congrArg (fun v => v ν) (spacetimePt4_eq_sum_basisE4 (ψ y))
    rw [hsum]
    exact DifferentiableAt.fun_sum fun μ _ => (h μ).smul_const (basisE4 μ)

lemma contDiffOn_spacetimePt4_iff {n : WithTop ℕ∞} {ψ : SpacetimePt4 → SpacetimePt4}
    {U : Set SpacetimePt4} :
    ContDiffOn ℝ n ψ U ↔ ∀ μ : Fin 4, ContDiffOn ℝ n (fun y => ψ y μ) U := by
  constructor
  · intro h μ
    exact (coordCLM4 μ).contDiff.comp_contDiffOn h
  · intro h
    have hsum : ψ = fun y => ∑ μ : Fin 4, (ψ y μ) • basisE4 μ := by
      ext y ν; exact congrArg (fun v => v ν) (spacetimePt4_eq_sum_basisE4 (ψ y))
    rw [hsum]
    exact ContDiffOn.sum fun μ _ => (h μ).smul contDiffOn_const

lemma fderiv_spacetimePt4_coord {ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hψ : DifferentiableAt ℝ ψ q) (v : SpacetimePt4) (μ : Fin 4) :
    (fderiv ℝ ψ q v) μ = fderiv ℝ (fun y => ψ y μ) q v := by
  have hc : HasFDerivAt (fun y => ψ y μ) ((coordCLM4 μ).comp (fderiv ℝ ψ q)) q :=
    ((coordCLM4 μ).hasFDerivAt).comp q hψ.hasFDerivAt
  rw [hc.fderiv]
  rfl

lemma fderiv_spacetimePt4_apply {ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hψ : DifferentiableAt ℝ ψ q) (v : SpacetimePt4) :
    fderiv ℝ ψ q v =
      ∑ μ : Fin 4, (∑ a : Fin 4, jacMatrix4 ψ q μ a * v a) • basisE4 μ := by
  have hv : v = ∑ a : Fin 4, (v a) • basisE4 a := spacetimePt4_eq_sum_basisE4 v
  conv_lhs => rw [hv]
  rw [map_sum]
  ext μ
  rw [spacetimePt4_sum_apply, spacetimePt4_sum_apply]
  have hrhs :
      (∑ x : Fin 4, ((∑ a : Fin 4, jacMatrix4 ψ q x a * v a) • basisE4 x) μ) =
        ∑ a : Fin 4, jacMatrix4 ψ q μ a * v a := by
    have h1 : ∀ x : Fin 4,
        ((∑ a : Fin 4, jacMatrix4 ψ q x a * v a) • basisE4 x) μ =
          if μ = x then ∑ a : Fin 4, jacMatrix4 ψ q x a * v a else 0 := by
      intro x
      change (∑ a : Fin 4, jacMatrix4 ψ q x a * v a) * basisE4 x μ = _
      rw [basisE4_apply]
      split_ifs <;> ring
    simp_rw [h1]
    simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  change v a * (fderiv ℝ ψ q (basisE4 a)) μ = _
  rw [fderiv_spacetimePt4_coord hψ (basisE4 a) μ]
  dsimp only [jacMatrix4, Matrix.of_apply, pderivE4]
  ring

/-- Equality between `(jacMatrix4 ψ q).det` and `LinearMap.det (fderiv ℝ ψ q).toLinearMap`. -/
lemma jacMatrix4_det_eq_linearMap_det {ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hψ : DifferentiableAt ℝ ψ q) :
    (jacMatrix4 ψ q).det = LinearMap.det (fderiv ℝ ψ q).toLinearMap := by
  let b : Module.Basis (Fin 4) ℝ SpacetimePt4 := PiLp.basisFun 2 ℝ (Fin 4)
  have hmat : LinearMap.toMatrix b b (fderiv ℝ ψ q).toLinearMap = jacMatrix4 ψ q := by
    ext μ a
    rw [LinearMap.toMatrix_apply]
    have hb_a : b a = basisE4 a := by
      ext ν
      change (PiLp.basisFun 2 ℝ (Fin 4) a).ofLp ν = basisE4 a ν
      rw [PiLp.basisFun_apply, basisE4_apply, PiLp.single_apply]
    have hrepr : ∀ w : SpacetimePt4, b.repr w μ = w μ := fun w => by
      change (PiLp.basisFun 2 ℝ (Fin 4)).repr w μ = w μ
      rw [PiLp.basisFun_repr]
    rw [hrepr, hb_a]
    change (fderiv ℝ ψ q (basisE4 a)) μ = jacMatrix4 ψ q μ a
    rw [fderiv_spacetimePt4_coord hψ (basisE4 a) μ]
    rfl
  rw [← hmat, LinearMap.det_toMatrix]

/-- Multivariable chain rule for `pderivE4` on `SpacetimePt4`. -/
lemma pderivE4_comp_eq {f : SpacetimePt4 → ℝ} {ψ : SpacetimePt4 → SpacetimePt4}
    {q : SpacetimePt4} (hf : DifferentiableAt ℝ f (ψ q))
    (hψ : DifferentiableAt ℝ ψ q) (a : Fin 4) :
    pderivE4 a (f ∘ ψ) q =
      ∑ μ : Fin 4, pderivE4 μ f (ψ q) * jacMatrix4 ψ q μ a := by
  unfold pderivE4
  rw [fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply,
      fderiv_spacetimePt4_apply hψ (basisE4 a), map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  have hba : (∑ c : Fin 4, jacMatrix4 ψ q μ c * basisE4 a c) = jacMatrix4 ψ q μ a := by
    have h1 : ∀ c : Fin 4, jacMatrix4 ψ q μ c * basisE4 a c =
        if c = a then jacMatrix4 ψ q μ a else 0 := by
      intro c
      rw [basisE4_apply]
      split_ifs with hca
      · subst hca; ring
      · ring
    simp_rw [h1]; simp
  rw [hba]; ring

lemma jacMatrix4_comp {ψ₂ ψ₁ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ q)) (hψ₁ : DifferentiableAt ℝ ψ₁ q) :
    jacMatrix4 (ψ₂ ∘ ψ₁) q = jacMatrix4 ψ₂ (ψ₁ q) * jacMatrix4 ψ₁ q := by
  ext μ a
  have hcoord : DifferentiableAt ℝ (fun y => ψ₂ y μ) (ψ₁ q) :=
    (differentiableAt_spacetimePt4_iff.mp hψ₂) μ
  change pderivE4 a ((fun y => ψ₂ y μ) ∘ ψ₁) q = _
  rw [pderivE4_comp_eq hcoord hψ₁ a]
  simp [Matrix.mul_apply, jacMatrix4]

lemma pullbackSym2Field4_comp (g4 : Sym2Field4)
    {ψ₂ ψ₁ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ q)) (hψ₁ : DifferentiableAt ℝ ψ₁ q) :
    pullbackSym2Field4 (pullbackSym2Field4 g4 ψ₂) ψ₁ q =
      pullbackSym2Field4 g4 (ψ₂ ∘ ψ₁) q := by
  rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
      pullbackSym2Field4_eq_matrix_mul, jacMatrix4_comp hψ₂ hψ₁, Matrix.transpose_mul]
  let A := (jacMatrix4 ψ₁ q)ᵀ
  let B := (jacMatrix4 ψ₂ (ψ₁ q))ᵀ
  let G := g4 (ψ₂ (ψ₁ q))
  let C := jacMatrix4 ψ₂ (ψ₁ q)
  let D := jacMatrix4 ψ₁ q
  change A * (B * G * C) * D = (A * B) * G * (C * D)
  rw [Matrix.mul_assoc B G C, ← Matrix.mul_assoc A B (G * C),
      Matrix.mul_assoc (A * B) (G * C) D, Matrix.mul_assoc G C D,
      ← Matrix.mul_assoc (A * B) G (C * D)]

lemma contDiffOn_pullbackSym2Field4_nat {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU' : IsOpen U') {n : ℕ}
    (hg4 : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun p => g4 p μ ν) U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (n + 1 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U) :
    ∀ a b : Fin 4, ContDiffOn ℝ n (fun q => pullbackSym2Field4 g4 ψ q a b) U' := by
  have hψ_map : ContDiffOn ℝ n ψ U' :=
    contDiffOn_spacetimePt4_iff.mpr fun μ =>
      (hψ μ).of_le (by exact_mod_cast Nat.le_succ n)
  have hJ : ∀ μ c : Fin 4, ContDiffOn ℝ n (fun q => jacMatrix4 ψ q μ c) U' :=
    fun μ c => contDiffOn_pderivE4 hU' (hψ μ) c
  intro a b
  change ContDiffOn ℝ n (fun q =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      g4 (ψ q) μ ν * jacMatrix4 ψ q μ a * jacMatrix4 ψ q ν b) U'
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  exact (((hg4 μ ν).comp hψ_map hmaps).mul (hJ μ a)).mul (hJ ν b)

lemma contDiffOn_pullbackSym2Field4_top {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU' : IsOpen U')
    (hg4 : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p μ ν) U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U) :
    ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pullbackSym2Field4 g4 ψ q a b) U' := by
  intro a b
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_pullbackSym2Field4_nat hU'
    (fun μ ν => (hg4 μ ν).of_le (by simp))
    (fun μ => (hψ μ).of_le (by simp)) hmaps a b

/-- Pullback along a local map with nonsingular Jacobian preserves `IsLorentzianMetric4`. -/
lemma isLorentzianMetric4_pullback {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {ψ : SpacetimePt4 → SpacetimePt4}
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ q ∈ U', IsUnit (jacMatrix4 ψ q).det) :
    IsLorentzianMetric4 (pullbackSym2Field4 g4 ψ) U' where
  symm q hq := by
    rw [pullbackSym2Field4_eq_matrix_mul]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (hlor.symm (ψ q) (hmaps hq)).eq, Matrix.mul_assoc]
  det_neg q hq := by
    rw [pullbackSym2Field4_eq_matrix_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdet_ne : (jacMatrix4 ψ q).det ≠ 0 := (hJ_unit q hq).ne_zero
    have hsq_pos : 0 < (jacMatrix4 ψ q).det * (jacMatrix4 ψ q).det :=
      mul_self_pos.mpr hdet_ne
    have hg_neg : (g4 (ψ q)).det < 0 := hlor.det_neg (ψ q) (hmaps hq)
    nlinarith
  exists_timelike q hq := by
    obtain ⟨v, hv⟩ := hlor.exists_timelike (ψ q) (hmaps hq)
    let J := jacMatrix4 ψ q
    have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (hJ_unit q hq)
    refine ⟨J⁻¹.mulVec v, ?_⟩
    rw [pullbackSym2Field4_eq_matrix_mul]
    have hquad : ∀ (A G : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
        dotProduct w ((Aᵀ * G * A).mulVec w) =
          dotProduct (A.mulVec w) (G.mulVec (A.mulVec w)) := by
      intro A G w
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [hquad J (g4 (ψ q)) (J⁻¹.mulVec v), Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
    exact hv
  spatial_posDef q hq := by
    obtain ⟨E, hE⟩ := hlor.spatial_posDef (ψ q) (hmaps hq)
    let J := jacMatrix4 ψ q
    have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (hJ_unit q hq)
    have hJinvt_Jt : (J⁻¹)ᵀ * Jᵀ = 1 := by
      rw [← Matrix.transpose_mul, hJJinv, Matrix.transpose_one]
    refine ⟨J⁻¹ * E, ?_⟩
    rw [pullbackSym2Field4_eq_matrix_mul]
    have hmat : (J⁻¹ * E)ᵀ * (Jᵀ * g4 (ψ q) * J) * (J⁻¹ * E) = Eᵀ * g4 (ψ q) * E := by
      have h1 : (J⁻¹ * E)ᵀ * (Jᵀ * g4 (ψ q) * J) = Eᵀ * g4 (ψ q) * J := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc Eᵀ (J⁻¹)ᵀ _,
            ← Matrix.mul_assoc (J⁻¹)ᵀ (Jᵀ * g4 (ψ q)) J,
            ← Matrix.mul_assoc (J⁻¹)ᵀ Jᵀ (g4 (ψ q)), hJinvt_Jt, Matrix.one_mul,
            ← Matrix.mul_assoc]
      rw [h1, Matrix.mul_assoc (Eᵀ * g4 (ψ q)) J (J⁻¹ * E),
          ← Matrix.mul_assoc J J⁻¹ E, hJJinv, Matrix.one_mul]
    rw [hmat]
    exact hE

/-- **Exact Christoffel Transformation Law under a `C²` Coordinate Diffeomorphism**:
`Γ'^c_{ab}(q) = ∑_ρ ((J q)⁻¹)^c_ρ (∂_a J^ρ_b(q) + ∑_{λ, μ} Γ^ρ_{λμ}(ψ q) J^λ_a(q) J^μ_b(q))`. -/
lemma christoffel4_pullback_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {q : SpacetimePt4} (hq : q ∈ U') (c a b : Fin 4) :
    christoffel4 (pullbackSym2Field4 g4 ψ) q c a b =
      ∑ ρ : Fin 4, (jacMatrix4 ψ q)⁻¹ c ρ *
        (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
          ∑ lam : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 (ψ q) ρ lam μ * jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b) := by
  let g' := pullbackSym2Field4 g4 ψ
  have hlor' : IsLorentzianMetric4 g' U' := isLorentzianMetric4_pullback hlor hmaps hJ_unit
  have hψ_diff : DifferentiableAt ℝ ψ q :=
    differentiableAt_spacetimePt4_iff.mpr fun μ =>
      differentiableAt_of_contDiffOn hU' (by omega : 1 ≤ 2) (hψ μ) hq
  have hJ_cd1 : ∀ μ x : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => jacMatrix4 ψ y μ x) U' :=
    fun μ x => contDiffOn_pderivE4 hU' (by simpa using hψ μ) x
  have hJ_diff : ∀ μ x : Fin 4, DifferentiableAt ℝ (fun y => jacMatrix4 ψ y μ x) q :=
    fun μ x => differentiableAt_of_contDiffOn hU' (le_refl 1) (hJ_cd1 μ x) hq
  have hg_comp_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun y => g4 (ψ y) μ ν) q :=
    fun μ ν => (differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 μ ν) (hmaps hq)).comp q hψ_diff
  have hp_g' : ∀ e x y : Fin 4,
      pderivE4 e (fun z => g' z x y) q =
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
            jacMatrix4 ψ q lam e * jacMatrix4 ψ q μ x * jacMatrix4 ψ q ν y) +
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * pderivE4 e (fun z => jacMatrix4 ψ z μ x) q * jacMatrix4 ψ q ν y) +
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * jacMatrix4 ψ q μ x * pderivE4 e (fun z => jacMatrix4 ψ z ν y) q) := by
    intro e x y
    change pderivE4 e (fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
      g4 (ψ z) μ ν * jacMatrix4 ψ z μ x * jacMatrix4 ψ z ν y) q = _
    rw [pderivE4_finset_sum Finset.univ fun μ _ =>
      DifferentiableAt.fun_sum fun ν _ =>
        ((hg_comp_diff μ ν).fun_mul (hJ_diff μ x)).fun_mul (hJ_diff ν y)]
    have hstep : ∀ μ : Fin 4,
        pderivE4 e (fun z => ∑ ν : Fin 4,
          g4 (ψ z) μ ν * jacMatrix4 ψ z μ x * jacMatrix4 ψ z ν y) q =
        ∑ ν : Fin 4,
          ((∑ lam : Fin 4, pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
              jacMatrix4 ψ q lam e * jacMatrix4 ψ q μ x * jacMatrix4 ψ q ν y) +
           g4 (ψ q) μ ν * pderivE4 e (fun z => jacMatrix4 ψ z μ x) q * jacMatrix4 ψ q ν y +
           g4 (ψ q) μ ν * jacMatrix4 ψ q μ x * pderivE4 e (fun z => jacMatrix4 ψ z ν y) q) := by
      intro μ
      rw [pderivE4_finset_sum Finset.univ fun ν _ =>
        ((hg_comp_diff μ ν).fun_mul (hJ_diff μ x)).fun_mul (hJ_diff ν y)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderivE4_mul ((hg_comp_diff μ ν).fun_mul (hJ_diff μ x)) (hJ_diff ν y) e,
          pderivE4_mul (hg_comp_diff μ ν) (hJ_diff μ x) e]
      have hch : pderivE4 e (fun z => g4 (ψ z) μ ν) q =
          ∑ lam : Fin 4, pderivE4 lam (fun w => g4 w μ ν) (ψ q) * jacMatrix4 ψ q lam e :=
        pderivE4_comp_eq
          (differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 μ ν) (hmaps hq)) hψ_diff e
      rw [hch, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 2
    refine (Finset.sum_congr rfl fun μ _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have hH_comm : ∀ μ e x : Fin 4,
      pderivE4 e (fun z => jacMatrix4 ψ z μ x) q =
        pderivE4 x (fun z => jacMatrix4 ψ z μ e) q := by
    intro μ e x
    have hcd_at : ContDiffAt ℝ 2 (fun z => ψ z μ) q :=
      (hψ μ).contDiffAt (hU'.mem_nhds hq)
    exact pderivE4_comm hcd_at e x
  have hgsym : ∀ μ ν : Fin 4, g4 (ψ q) μ ν = g4 (ψ q) ν μ := by
    intro μ ν
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (hlor.symm (ψ q) (hmaps hq)).eq ν) μ
  let C_cand : Fin 4 → ℝ := fun c' =>
    ∑ ρ : Fin 4, (jacMatrix4 ψ q)⁻¹ c' ρ *
      (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
        ∑ lam : Fin 4, ∑ μ : Fin 4,
          christoffel4 g4 (ψ q) ρ lam μ * jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b)
  have hkoszul_eq : ∀ d : Fin 4,
      (∑ c' : Fin 4, g' q d c' * christoffel4 g' q c' a b) =
      (∑ c' : Fin 4, g' q d c' * C_cand c') := by
    intro d
    rw [sum_g4_mul_christoffel4 hlor' hq d a b, hp_g' a b d, hp_g' b a d, hp_g' d a b]
    have hJJinv : jacMatrix4 ψ q * (jacMatrix4 ψ q)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (jacMatrix4 ψ q) (hJ_unit q hq)
    have hJJinv_pt : ∀ σ ρ : Fin 4,
        (∑ c' : Fin 4, jacMatrix4 ψ q σ c' * (jacMatrix4 ψ q)⁻¹ c' ρ) =
          if σ = ρ then 1 else 0 := by
      intro σ ρ
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv σ) ρ
    let R_ρ : Fin 4 → ℝ := fun ρ =>
      pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
        ∑ lam : Fin 4, ∑ μ : Fin 4,
          christoffel4 g4 (ψ q) ρ lam μ * jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b
    have hrhs :
        (∑ c' : Fin 4, g' q d c' * C_cand c') =
          ∑ ν : Fin 4, ∑ ρ : Fin 4, jacMatrix4 ψ q ν d * g4 (ψ q) ν ρ * R_ρ ρ := by
      dsimp only [g', pullbackSym2Field4, Matrix.of_apply, C_cand]
      change (∑ c' : Fin 4,
        (∑ ν : Fin 4, ∑ σ : Fin 4, g4 (ψ q) ν σ * jacMatrix4 ψ q ν d * jacMatrix4 ψ q σ c') *
          (∑ ρ : Fin 4, (jacMatrix4 ψ q)⁻¹ c' ρ * R_ρ ρ)) = _
      trans (∑ ν : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
          jacMatrix4 ψ q ν d * g4 (ψ q) ν σ * R_ρ ρ *
            (∑ c' : Fin 4, jacMatrix4 ψ q σ c' * (jacMatrix4 ψ q)⁻¹ c' ρ))
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun c' _ => by ring
      · simp_rw [hJJinv_pt]; simp
    rw [hrhs]
    have hkoszul_U : ∀ ν lam μ : Fin 4,
        (∑ ρ : Fin 4, g4 (ψ q) ν ρ * christoffel4 g4 (ψ q) ρ lam μ) =
          (1 / 2 : ℝ) * (pderivE4 lam (fun w => g4 w μ ν) (ψ q) +
                         pderivE4 μ (fun w => g4 w lam ν) (ψ q) -
                         pderivE4 ν (fun w => g4 w lam μ) (ψ q)) :=
      fun ν lam μ => sum_g4_mul_christoffel4 hlor (hmaps hq) ν lam μ
    have hrhs_expand :
        (∑ ν : Fin 4, ∑ ρ : Fin 4, jacMatrix4 ψ q ν d * g4 (ψ q) ν ρ * R_ρ ρ) =
        (∑ ν : Fin 4, ∑ ρ : Fin 4,
          jacMatrix4 ψ q ν d * g4 (ψ q) ν ρ * pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q) +
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d *
            ((1 / 2 : ℝ) * (pderivE4 lam (fun w => g4 w μ ν) (ψ q) +
                            pderivE4 μ (fun w => g4 w lam ν) (ψ q) -
                            pderivE4 ν (fun w => g4 w lam μ) (ψ q)))) := by
      dsimp only [R_ρ]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      trans (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d *
            (∑ ρ : Fin 4, g4 (ψ q) ν ρ * christoffel4 g4 (ψ q) ρ lam μ))
      · simp_rw [Finset.mul_sum]
        trans (∑ ν : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d *
              (g4 (ψ q) ν ρ * christoffel4 g4 (ψ q) ρ lam μ))
        · refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.sum_comm]
      · simp_rw [hkoszul_U]
    rw [hrhs_expand]
    have hdg_bad :
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
            jacMatrix4 ψ q lam b * jacMatrix4 ψ q μ a * jacMatrix4 ψ q ν d) =
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderivE4 μ (fun w => g4 w lam ν) (ψ q) *
            jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by ring
    have hdg_dab :
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
            jacMatrix4 ψ q lam d * jacMatrix4 ψ q μ a * jacMatrix4 ψ q ν b) =
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderivE4 ν (fun w => g4 w lam μ) (ψ q) *
            jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d) := by
      trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
          pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
            jacMatrix4 ψ q lam d * jacMatrix4 ψ q μ a * jacMatrix4 ψ q ν b)
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      · exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => by ring
    have hJ_ba :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * pderivE4 b (fun z => jacMatrix4 ψ z μ a) q * jacMatrix4 ψ q ν d) =
        (∑ ν : Fin 4, ∑ ρ : Fin 4,
          jacMatrix4 ψ q ν d * g4 (ψ q) ν ρ * pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
      rw [hH_comm ρ b a, hgsym ρ ν]; ring
    have hJ_ab :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * pderivE4 a (fun z => jacMatrix4 ψ z μ b) q * jacMatrix4 ψ q ν d) =
        (∑ ν : Fin 4, ∑ ρ : Fin 4,
          jacMatrix4 ψ q ν d * g4 (ψ q) ν ρ * pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
      rw [hgsym ρ ν]; ring
    have hJ_cancel1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * jacMatrix4 ψ q μ b * pderivE4 a (fun z => jacMatrix4 ψ z ν d) q) =
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * pderivE4 d (fun z => jacMatrix4 ψ z μ a) q * jacMatrix4 ψ q ν b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hH_comm μ a d, hgsym ν μ]; ring
    have hJ_cancel2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * jacMatrix4 ψ q μ a * pderivE4 b (fun z => jacMatrix4 ψ z ν d) q) =
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          g4 (ψ q) μ ν * jacMatrix4 ψ q μ a * pderivE4 d (fun z => jacMatrix4 ψ z ν b) q) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hH_comm ν b d]
    rw [hdg_bad, hdg_dab, hJ_ab, hJ_ba, hJ_cancel1, hJ_cancel2]
    have hdg_combine :
        (1 / 2 : ℝ) *
          ((∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              pderivE4 lam (fun w => g4 w μ ν) (ψ q) *
                jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d) +
           (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              pderivE4 μ (fun w => g4 w lam ν) (ψ q) *
                jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d) -
           (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              pderivE4 ν (fun w => g4 w lam μ) (ψ q) *
                jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d)) =
        (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b * jacMatrix4 ψ q ν d *
            ((1 / 2 : ℝ) * (pderivE4 lam (fun w => g4 w μ ν) (ψ q) +
                            pderivE4 μ (fun w => g4 w lam ν) (ψ q) -
                            pderivE4 ν (fun w => g4 w lam μ) (ψ q)))) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by ring
    linarith [hdg_combine]
  obtain ⟨_, hg'inv_mul, _⟩ := g4_mul_inv_of_lorentzian hlor' hq
  have hId_pt : ∀ e : Fin 4,
      (∑ d : Fin 4, (g' q)⁻¹ c d * g' q d e) = if c = e then 1 else 0 := by
    intro e
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hg'inv_mul c) e
  have hlhs_inv : ∀ X : Fin 4 → ℝ,
      (∑ d : Fin 4, (g' q)⁻¹ c d * (∑ e : Fin 4, g' q d e * X e)) = X c := by
    intro X
    trans (∑ e : Fin 4, (∑ d : Fin 4, (g' q)⁻¹ c d * g' q d e) * X e)
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    · simp_rw [hId_pt]; simp
  calc christoffel4 g' q c a b
      = ∑ d : Fin 4, (g' q)⁻¹ c d * (∑ e : Fin 4, g' q d e * christoffel4 g' q e a b) :=
        (hlhs_inv fun e => christoffel4 g' q e a b).symm
    _ = ∑ d : Fin 4, (g' q)⁻¹ c d * (∑ e : Fin 4, g' q d e * C_cand e) := by
        refine Finset.sum_congr rfl fun d _ => by rw [hkoszul_eq d]
    _ = C_cand c := hlhs_inv C_cand

/-- **Vector Covariant Derivative Naturality under a `C²` Coordinate Diffeomorphism**:
If `V(ψ y) = J(y) *ᵥ V'(y)` on a neighborhood of `q ∈ U'`, then
`∑_d J^ρ_d(q) (∇'_a V')^d(q) = ∑_λ J^λ_a(q) (∇_λ V)^ρ(ψ q)`. -/
lemma covDerivVec4_pullback_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {V : SpacetimePt4 → Fin 4 → ℝ} {V' : SpacetimePt4 → Fin 4 → ℝ}
    {q : SpacetimePt4} (hq : q ∈ U')
    (hV_diff : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun p => V p ρ) (ψ q))
    (hV'_diff : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => V' y d) q)
    (hpush : ∀ᶠ y in nhds q, ∀ ρ : Fin 4,
      V (ψ y) ρ = ∑ d : Fin 4, jacMatrix4 ψ y ρ d * V' y d)
    (a ρ : Fin 4) :
    (∑ d : Fin 4, jacMatrix4 ψ q ρ d *
      covDerivVec4 (pullbackSym2Field4 g4 ψ) V' q a d) =
    (∑ lam : Fin 4, jacMatrix4 ψ q lam a * covDerivVec4 g4 V (ψ q) lam ρ) := by
  have hψ_diff : DifferentiableAt ℝ ψ q :=
    differentiableAt_spacetimePt4_iff.mpr fun μ =>
      differentiableAt_of_contDiffOn hU' (by omega : 1 ≤ 2) (hψ μ) hq
  have hJ_diff : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => jacMatrix4 ψ y ρ d) q :=
    fun d => differentiableAt_of_contDiffOn hU' (le_refl 1)
      (contDiffOn_pderivE4 hU' (by simpa using hψ ρ) d) hq
  have hev_ρ : (fun y => V (ψ y) ρ) =ᶠ[nhds q]
      (fun y => ∑ d : Fin 4, jacMatrix4 ψ y ρ d * V' y d) := by
    filter_upwards [hpush] with y hy using hy ρ
  have hp_lhs : pderivE4 a (fun y => V (ψ y) ρ) q =
      ∑ lam : Fin 4, pderivE4 lam (fun p => V p ρ) (ψ q) * jacMatrix4 ψ q lam a :=
    pderivE4_comp_eq (hV_diff ρ) hψ_diff a
  have hp_rhs : pderivE4 a (fun y => V (ψ y) ρ) q =
      ∑ d : Fin 4,
        (pderivE4 a (fun y => jacMatrix4 ψ y ρ d) q * V' q d +
         jacMatrix4 ψ q ρ d * pderivE4 a (fun y => V' y d) q) := by
    rw [pderivE4_eq_of_eventuallyEq a hev_ρ,
        pderivE4_finset_sum Finset.univ fun d _ => (hJ_diff d).fun_mul (hV'_diff d)]
    exact Finset.sum_congr rfl fun d _ => pderivE4_mul (hJ_diff d) (hV'_diff d) a
  have hpush_q : ∀ σ : Fin 4, V (ψ q) σ = ∑ c : Fin 4, jacMatrix4 ψ q σ c * V' q c :=
    hpush.self_of_nhds
  have hJJinv : jacMatrix4 ψ q * (jacMatrix4 ψ q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (jacMatrix4 ψ q) (hJ_unit q hq)
  obtain ⟨Jq, hJq⟩ : ∃ Jq : Fin 4 → Fin 4 → ℝ, Jq = fun x y => jacMatrix4 ψ q x y := ⟨_, rfl⟩
  obtain ⟨Jiq, hJiq⟩ : ∃ Jiq : Fin 4 → Fin 4 → ℝ,
      Jiq = fun x y => (jacMatrix4 ψ q)⁻¹ x y := ⟨_, rfl⟩
  obtain ⟨dJq, hdJq⟩ : ∃ dJq : Fin 4 → Fin 4 → ℝ,
      dJq = fun σ c => pderivE4 a (fun y => jacMatrix4 ψ y σ c) q := ⟨_, rfl⟩
  have hJ1 : ∀ x y, jacMatrix4 ψ q x y = Jq x y := fun x y => congrFun (congrFun hJq.symm x) y
  have hJ2 : ∀ x y, (jacMatrix4 ψ q)⁻¹ x y = Jiq x y :=
    fun x y => congrFun (congrFun hJiq.symm x) y
  have hdJ1 : ∀ σ c, pderivE4 a (fun y => jacMatrix4 ψ y σ c) q = dJq σ c :=
    fun σ c => congrFun (congrFun hdJq.symm σ) c
  have hJJinv_pt : ∀ σ : Fin 4,
      (∑ d : Fin 4, Jq ρ d * Jiq d σ) = if ρ = σ then 1 else 0 := by
    intro σ
    simp_rw [← hJ1, ← hJ2]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv ρ) σ
  unfold covDerivVec4
  simp_rw [christoffel4_pullback_eq hU hU' hg4 hlor hψ hmaps hJ_unit hq, hpush_q, hJ1, hJ2, hdJ1]
  simp_rw [hp_lhs] at hp_rhs
  have hp_rhs' :
      (∑ lam : Fin 4, pderivE4 lam (fun p => V p ρ) (ψ q) * Jq lam a) =
      (∑ d : Fin 4,
        (dJq ρ d * V' q d +
         Jq ρ d * pderivE4 a (fun y => V' y d) q)) := by
    simpa [hJ1, hdJ1] using hp_rhs
  have hΓ_collapse :
      (∑ d : Fin 4, Jq ρ d *
        (pderivE4 a (fun y => V' y d) q +
          ∑ c : Fin 4,
            (∑ σ : Fin 4, Jiq d σ *
              (dJq σ c +
                ∑ lam : Fin 4, ∑ μ : Fin 4,
                  christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c)) *
            V' q c)) =
      (∑ d : Fin 4,
        (dJq ρ d * V' q d +
         Jq ρ d * pderivE4 a (fun y => V' y d) q)) +
      (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4,
        christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c * V' q c) := by
    trans ((∑ d : Fin 4, Jq ρ d * pderivE4 a (fun y => V' y d) q) +
        ∑ c : Fin 4, ∑ σ : Fin 4,
          (∑ d : Fin 4, Jq ρ d * Jiq d σ) *
          (dJq σ c +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c) *
          V' q c)
    · rw [show (∑ d : Fin 4,
          Jq ρ d *
            (pderivE4 a (fun y => V' y d) q +
              ∑ c : Fin 4,
                (∑ σ : Fin 4, Jiq d σ *
                  (dJq σ c +
                    ∑ lam : Fin 4, ∑ μ : Fin 4,
                      christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c)) * V' q c)) =
          (∑ d : Fin 4, Jq ρ d * pderivE4 a (fun y => V' y d) q) +
          (∑ d : Fin 4,
            Jq ρ d *
              (∑ c : Fin 4,
                (∑ σ : Fin 4, Jiq d σ *
                  (dJq σ c +
                    ∑ lam : Fin 4, ∑ μ : Fin 4,
                      christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c)) * V' q c)) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ => mul_add _ _ _]
      congr 1
      have hd_sum : ∀ d : Fin 4,
          Jq ρ d *
            (∑ c : Fin 4,
              (∑ σ : Fin 4, Jiq d σ *
                (dJq σ c +
                  ∑ lam : Fin 4, ∑ μ : Fin 4,
                    christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c)) * V' q c) =
          ∑ c : Fin 4, ∑ σ : Fin 4,
            (Jq ρ d * Jiq d σ) *
              (dJq σ c +
                ∑ lam : Fin 4, ∑ μ : Fin 4,
                  christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c) * V' q c := by
        intro d
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by ring
      simp_rw [hd_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => by rw [← Finset.sum_mul, ← Finset.sum_mul]
    · have hite_v : ∀ c : Fin 4,
          (∑ σ : Fin 4,
            (∑ d : Fin 4, Jq ρ d * Jiq d σ) *
              (dJq σ c +
                ∑ lam : Fin 4, ∑ μ : Fin 4,
                  christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c) *
              V' q c) =
          (dJq ρ c +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c) *
            V' q c := by
        intro c
        let Rv : Fin 4 → ℝ := fun σ =>
          dJq σ c +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 (ψ q) σ lam μ * Jq lam a * Jq μ c
        change (∑ σ : Fin 4, (∑ d : Fin 4, Jq ρ d * Jiq d σ) * Rv σ * V' q c) = Rv ρ * V' q c
        simp_rw [hJJinv_pt]
        simp
      simp_rw [hite_v]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun c lam => ∑ μ : Fin 4, christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c * V' q c)]
      have hswap2 :
          (∑ lam : Fin 4, ∑ c : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c * V' q c) =
          (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ c : Fin 4,
            christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c * V' q c) :=
        Finset.sum_congr rfl fun lam _ => Finset.sum_comm
      rw [hswap2]
      linarith
  rw [hΓ_collapse, ← hp_rhs']
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun lam _ => by ring
  · exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun c _ => by ring

/-- **`(0, 1)` Covector Covariant Derivative Naturality under a `C²` Coordinate Diffeomorphism**. -/
lemma covDerivGen4_pullback_one_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {om om' : GenTensorField4 1}
    {q : SpacetimePt4} (hq : q ∈ U')
    (hom_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun p => om p (fun _ => μ)) (ψ q))
    (hpull : ∀ᶠ y in nhds q, ∀ b : Fin 4,
      om' y (fun _ => b) = ∑ μ : Fin 4, jacMatrix4 ψ y μ b * om (ψ y) (fun _ => μ))
    (a b : Fin 4) :
    covDerivGen4 (pullbackSym2Field4 g4 ψ) om' q (Fin.cons a (fun _ => b)) =
      ∑ lam : Fin 4, ∑ μ : Fin 4,
        jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ b *
          covDerivGen4 g4 om (ψ q) (Fin.cons lam (fun _ => μ)) := by
  have hψ_diff : DifferentiableAt ℝ ψ q :=
    differentiableAt_spacetimePt4_iff.mpr fun μ =>
      differentiableAt_of_contDiffOn hU' (by omega : 1 ≤ 2) (hψ μ) hq
  have hJ_diff : ∀ μ c : Fin 4, DifferentiableAt ℝ (fun y => jacMatrix4 ψ y μ c) q :=
    fun μ c => differentiableAt_of_contDiffOn hU' (le_refl 1)
      (contDiffOn_pderivE4 hU' (by simpa using hψ μ) c) hq
  have hom_comp_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => om (ψ y) (fun _ => μ)) q :=
    fun μ => (hom_diff μ).comp q hψ_diff
  have hev_b : (fun y => om' y (fun _ => b)) =ᶠ[nhds q]
      (fun y => ∑ μ : Fin 4, jacMatrix4 ψ y μ b * om (ψ y) (fun _ => μ)) := by
    filter_upwards [hpull] with y hy using hy b
  have hpull_q : ∀ c : Fin 4,
      om' q (fun _ => c) = ∑ σ : Fin 4, jacMatrix4 ψ q σ c * om (ψ q) (fun _ => σ) :=
    hpull.self_of_nhds
  have hp_om' : pderivE4 a (fun y => om' y (fun _ => b)) q =
      ∑ μ : Fin 4,
        (pderivE4 a (fun y => jacMatrix4 ψ y μ b) q * om (ψ q) (fun _ => μ) +
         jacMatrix4 ψ q μ b *
           ∑ lam : Fin 4, pderivE4 lam (fun p => om p (fun _ => μ)) (ψ q) * jacMatrix4 ψ q lam a) := by
    rw [pderivE4_eq_of_eventuallyEq a hev_b,
        pderivE4_finset_sum Finset.univ fun μ _ => (hJ_diff μ b).fun_mul (hom_comp_diff μ)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hch : pderivE4 a (fun y => om (ψ y) (fun _ => μ)) q =
        ∑ lam : Fin 4, pderivE4 lam (fun p => om p (fun _ => μ)) (ψ q) * jacMatrix4 ψ q lam a :=
      pderivE4_comp_eq (hom_diff μ) hψ_diff a
    rw [pderivE4_mul (hJ_diff μ b) (hom_comp_diff μ) a, hch]
  have hupd1 : ∀ (x κ : Fin 4),
      Function.update (fun _ : Fin 1 => x) 0 κ = (fun _ : Fin 1 => κ) := by
    intro x κ; ext k; rw [Subsingleton.elim k 0]; simp
  have hJJinv : jacMatrix4 ψ q * (jacMatrix4 ψ q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (jacMatrix4 ψ q) (hJ_unit q hq)
  obtain ⟨Jq, hJq⟩ : ∃ Jq : Fin 4 → Fin 4 → ℝ, Jq = fun x y => jacMatrix4 ψ q x y := ⟨_, rfl⟩
  obtain ⟨Jiq, hJiq⟩ : ∃ Jiq : Fin 4 → Fin 4 → ℝ,
      Jiq = fun x y => (jacMatrix4 ψ q)⁻¹ x y := ⟨_, rfl⟩
  have hJ1 : ∀ x y, jacMatrix4 ψ q x y = Jq x y := fun x y => congrFun (congrFun hJq.symm x) y
  have hJ2 : ∀ x y, (jacMatrix4 ψ q)⁻¹ x y = Jiq x y :=
    fun x y => congrFun (congrFun hJiq.symm x) y
  have hJJinv_pt : ∀ σ ρ : Fin 4,
      (∑ c : Fin 4, Jq σ c * Jiq c ρ) = if σ = ρ then 1 else 0 := by
    intro σ ρ
    simp_rw [← hJ1, ← hJ2]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv σ) ρ
  simp_rw [covDerivGen4_cons, Fin.sum_univ_one, hupd1]
  rw [hp_om']
  simp_rw [hpull_q, christoffel4_pullback_eq hU hU' hg4 hlor hψ hmaps hJ_unit hq, hJ1, hJ2]
  have hΓ_collapse :
      (∑ c : Fin 4,
        (∑ ρ : Fin 4, Jiq c ρ *
          (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b)) *
        (∑ σ : Fin 4, Jq σ c * om (ψ q) (fun _ => σ))) =
      ∑ ρ : Fin 4,
        (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
          ∑ lam : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b) *
        om (ψ q) (fun _ => ρ) := by
    trans (∑ σ : Fin 4, ∑ ρ : Fin 4,
        (∑ c : Fin 4, Jq σ c * Jiq c ρ) *
        (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
          ∑ lam : Fin 4, ∑ μ : Fin 4,
            christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b) *
        om (ψ q) (fun _ => σ))
    · have hinner : ∀ c : Fin 4,
          (∑ ρ : Fin 4, Jiq c ρ *
            (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
              ∑ lam : Fin 4, ∑ μ : Fin 4,
                christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b)) *
          (∑ σ : Fin 4, Jq σ c * om (ψ q) (fun _ => σ)) =
          ∑ σ : Fin 4, ∑ ρ : Fin 4,
            (Jq σ c * Jiq c ρ) *
            (pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q +
              ∑ lam : Fin 4, ∑ μ : Fin 4,
                christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b) *
            om (ψ q) (fun _ => σ) := by
        intro c
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul, Finset.sum_mul]
    · rw [Finset.sum_comm]
      simp_rw [hJJinv_pt]
      simp
  rw [hΓ_collapse]
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
  have hsub :
      ((∑ μ : Fin 4, pderivE4 a (fun y => jacMatrix4 ψ y μ b) q * om (ψ q) (fun _ => μ)) +
       (∑ μ : Fin 4, Jq μ b *
         ∑ lam : Fin 4, pderivE4 lam (fun p => om p (fun _ => μ)) (ψ q) * Jq lam a)) -
      ((∑ ρ : Fin 4, pderivE4 a (fun y => jacMatrix4 ψ y ρ b) q * om (ψ q) (fun _ => ρ)) +
       (∑ ρ : Fin 4,
         (∑ lam : Fin 4, ∑ μ : Fin 4, christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b) *
         om (ψ q) (fun _ => ρ))) =
      (∑ μ : Fin 4, Jq μ b *
         ∑ lam : Fin 4, pderivE4 lam (fun p => om p (fun _ => μ)) (ψ q) * Jq lam a) -
      (∑ ρ : Fin 4,
         (∑ lam : Fin 4, ∑ μ : Fin 4, christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ b) *
         om (ψ q) (fun _ => ρ)) := by ring
  rw [hsub]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => by ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring

/-- **`(0, 2)` Covariant Derivative Naturality under a `C²` Coordinate Diffeomorphism**. -/
lemma covDerivGen4_pullback_two_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {B B' : GenTensorField4 2}
    {q : SpacetimePt4} (hq : q ∈ U')
    (hB_diff : ∀ kap μ : Fin 4,
      DifferentiableAt ℝ (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q))
    (hpull : ∀ᶠ y in nhds q, ∀ b c : Fin 4,
      B' y (Fin.cons b (fun _ => c)) =
        ∑ kap : Fin 4, ∑ μ : Fin 4,
          jacMatrix4 ψ y kap b * jacMatrix4 ψ y μ c *
            B (ψ y) (Fin.cons kap (fun _ => μ)))
    (a b c : Fin 4) :
    covDerivGen4 (pullbackSym2Field4 g4 ψ) B' q (Fin.cons a (Fin.cons b (fun _ => c))) =
      ∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4,
        jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
          covDerivGen4 g4 B (ψ q) (Fin.cons lam (Fin.cons kap (fun _ => μ))) := by
  have hψ_diff : DifferentiableAt ℝ ψ q :=
    differentiableAt_spacetimePt4_iff.mpr fun μ =>
      differentiableAt_of_contDiffOn hU' (by omega : 1 ≤ 2) (hψ μ) hq
  have hJ_diff : ∀ μ e : Fin 4, DifferentiableAt ℝ (fun y => jacMatrix4 ψ y μ e) q :=
    fun μ e => differentiableAt_of_contDiffOn hU' (le_refl 1)
      (contDiffOn_pderivE4 hU' (by simpa using hψ μ) e) hq
  have hB_comp_diff : ∀ kap μ : Fin 4,
      DifferentiableAt ℝ (fun y => B (ψ y) (Fin.cons kap (fun _ => μ))) q :=
    fun kap μ => (hB_diff kap μ).comp q hψ_diff
  have hev_bc : (fun y => B' y (Fin.cons b (fun _ => c))) =ᶠ[nhds q]
      (fun y => ∑ kap : Fin 4, ∑ μ : Fin 4,
        jacMatrix4 ψ y kap b * jacMatrix4 ψ y μ c *
          B (ψ y) (Fin.cons kap (fun _ => μ))) := by
    filter_upwards [hpull] with y hy using hy b c
  have hpull_q : ∀ x z : Fin 4,
      B' q (Fin.cons x (fun _ => z)) =
        ∑ kap : Fin 4, ∑ μ : Fin 4,
          jacMatrix4 ψ q kap x * jacMatrix4 ψ q μ z *
            B (ψ q) (Fin.cons kap (fun _ => μ)) :=
    hpull.self_of_nhds
  have hp_B' :
      pderivE4 a (fun y => B' y (Fin.cons b (fun _ => c))) q =
      (∑ kap : Fin 4, ∑ μ : Fin 4,
        pderivE4 a (fun y => jacMatrix4 ψ y kap b) q * jacMatrix4 ψ q μ c *
          B (ψ q) (Fin.cons kap (fun _ => μ))) +
      (∑ kap : Fin 4, ∑ μ : Fin 4,
        jacMatrix4 ψ q kap b * pderivE4 a (fun y => jacMatrix4 ψ y μ c) q *
          B (ψ q) (Fin.cons kap (fun _ => μ))) +
      (∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4,
        jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
          pderivE4 lam (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q)) := by
    rw [pderivE4_eq_of_eventuallyEq a hev_bc,
        pderivE4_finset_sum Finset.univ fun kap _ =>
          DifferentiableAt.fun_sum fun μ _ =>
            ((hJ_diff kap b).fun_mul (hJ_diff μ c)).fun_mul (hB_comp_diff kap μ)]
    have hstep : ∀ kap : Fin 4,
        pderivE4 a (fun y => ∑ μ : Fin 4,
          jacMatrix4 ψ y kap b * jacMatrix4 ψ y μ c *
            B (ψ y) (Fin.cons kap (fun _ => μ))) q =
        ∑ μ : Fin 4,
          (pderivE4 a (fun y => jacMatrix4 ψ y kap b) q * jacMatrix4 ψ q μ c *
              B (ψ q) (Fin.cons kap (fun _ => μ)) +
           jacMatrix4 ψ q kap b * pderivE4 a (fun y => jacMatrix4 ψ y μ c) q *
              B (ψ q) (Fin.cons kap (fun _ => μ)) +
           ∑ lam : Fin 4,
              jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
                pderivE4 lam (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q)) := by
      intro kap
      rw [pderivE4_finset_sum Finset.univ fun μ _ =>
        ((hJ_diff kap b).fun_mul (hJ_diff μ c)).fun_mul (hB_comp_diff kap μ)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hchB : pderivE4 a (fun y => B (ψ y) (Fin.cons kap (fun _ => μ))) q =
          ∑ lam : Fin 4,
            pderivE4 lam (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q) *
              jacMatrix4 ψ q lam a :=
        pderivE4_comp_eq (hB_diff kap μ) hψ_diff a
      rw [pderivE4_mul ((hJ_diff kap b).fun_mul (hJ_diff μ c)) (hB_comp_diff kap μ) a,
          pderivE4_mul (hJ_diff kap b) (hJ_diff μ c) a, hchB]
      rw [Finset.mul_sum]
      have h1 :
          (∑ x : Fin 4,
            jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
              (pderivE4 x (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q) *
                jacMatrix4 ψ q x a)) =
          (∑ x : Fin 4,
            jacMatrix4 ψ q x a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
              pderivE4 x (fun p => B p (Fin.cons kap (fun _ => μ))) (ψ q)) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [h1]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    refine (Finset.sum_congr rfl fun kap _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  have hupd2_0 : ∀ (x z κ : Fin 4),
      Function.update (Fin.cons x (fun _ : Fin 1 => z) : Fin 2 → Fin 4) 0 κ =
        (Fin.cons κ (fun _ : Fin 1 => z) : Fin 2 → Fin 4) := by
    intro x z κ; ext k; cases k using Fin.cases <;> simp
  have hupd2_1 : ∀ (x z κ : Fin 4),
      Function.update (Fin.cons x (fun _ : Fin 1 => z) : Fin 2 → Fin 4) 1 κ =
        (Fin.cons x (fun _ : Fin 1 => κ) : Fin 2 → Fin 4) := by
    intro x z κ; ext k; cases k using Fin.cases with
    | zero => simp
    | succ k' => rw [Subsingleton.elim k' 0]; simp
  have hJJinv : jacMatrix4 ψ q * (jacMatrix4 ψ q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (jacMatrix4 ψ q) (hJ_unit q hq)
  obtain ⟨Jq, hJq⟩ : ∃ Jq : Fin 4 → Fin 4 → ℝ, Jq = fun x y => jacMatrix4 ψ q x y := ⟨_, rfl⟩
  obtain ⟨Jiq, hJiq⟩ : ∃ Jiq : Fin 4 → Fin 4 → ℝ,
      Jiq = fun x y => (jacMatrix4 ψ q)⁻¹ x y := ⟨_, rfl⟩
  obtain ⟨dJq, hdJq⟩ : ∃ dJq : Fin 4 → Fin 4 → ℝ,
      dJq = fun σ x => pderivE4 a (fun y => jacMatrix4 ψ y σ x) q := ⟨_, rfl⟩
  have hJ1 : ∀ x y, jacMatrix4 ψ q x y = Jq x y := fun x y => congrFun (congrFun hJq.symm x) y
  have hJ2 : ∀ x y, (jacMatrix4 ψ q)⁻¹ x y = Jiq x y :=
    fun x y => congrFun (congrFun hJiq.symm x) y
  have hdJ1 : ∀ σ x, pderivE4 a (fun y => jacMatrix4 ψ y σ x) q = dJq σ x :=
    fun σ x => congrFun (congrFun hdJq.symm σ) x
  have hJJinv_pt : ∀ σ ρ : Fin 4,
      (∑ e : Fin 4, Jq σ e * Jiq e ρ) = if σ = ρ then 1 else 0 := by
    intro σ ρ
    simp_rw [← hJ1, ← hJ2]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv σ) ρ
  simp_rw [covDerivGen4_cons, Fin.sum_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one, hupd2_0, hupd2_1]
  rw [hp_B']
  simp_rw [hpull_q, christoffel4_pullback_eq hU hU' hg4 hlor hψ hmaps hJ_unit hq, hJ1, hJ2, hdJ1]
  have hΓ_slot0 :
      (∑ e : Fin 4,
        (∑ ρ : Fin 4, Jiq e ρ *
          (dJq ρ b +
            ∑ lam : Fin 4, ∑ kap : Fin 4,
              christoffel4 g4 (ψ q) ρ lam kap * Jq lam a * Jq kap b)) *
        (∑ σ : Fin 4, ∑ μ : Fin 4,
          Jq σ e * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ)))) =
      (∑ kap : Fin 4, ∑ μ : Fin 4,
        dJq kap b * Jq μ c *
          B (ψ q) (Fin.cons kap (fun _ => μ))) +
      (∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        Jq lam a * Jq kap b * Jq μ c *
          (christoffel4 g4 (ψ q) ρ lam kap * B (ψ q) (Fin.cons ρ (fun _ => μ)))) := by
    let R0 : Fin 4 → ℝ := fun ρ =>
      dJq ρ b +
        ∑ lam : Fin 4, ∑ kap : Fin 4,
          christoffel4 g4 (ψ q) ρ lam kap * Jq lam a * Jq kap b
    change (∑ e : Fin 4,
      (∑ ρ : Fin 4, Jiq e ρ * R0 ρ) *
      (∑ σ : Fin 4, ∑ μ : Fin 4, Jq σ e * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ)))) = _
    trans (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
        (∑ e : Fin 4, Jq σ e * Jiq e ρ) * R0 ρ *
        Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ)))
    · have he : ∀ e : Fin 4,
          (∑ ρ : Fin 4, Jiq e ρ * R0 ρ) *
            (∑ σ : Fin 4, ∑ μ : Fin 4, Jq σ e * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ))) =
          ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4,
            (Jq σ e * Jiq e ρ) * R0 ρ * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ)) := by
        intro e
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
      simp_rw [he]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => by simp_rw [← Finset.sum_mul]
    · simp_rw [hJJinv_pt]
      have hite0 : ∀ σ : Fin 4,
          (∑ ρ : Fin 4, ∑ μ : Fin 4,
            (if σ = ρ then (1 : ℝ) else 0) * R0 ρ * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ))) =
          ∑ μ : Fin 4, R0 σ * Jq μ c * B (ψ q) (Fin.cons σ (fun _ => μ)) := by
        intro σ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp
      simp_rw [hite0]
      dsimp only [R0]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.sum_mul]
      trans (∑ ρ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4,
          Jq lam a * Jq kap b * Jq μ c *
            (christoffel4 g4 (ψ q) ρ lam kap * B (ψ q) (Fin.cons ρ (fun _ => μ))))
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun kap _ => Finset.sum_congr rfl fun μ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kap _ => ?_
        rw [Finset.sum_comm]
  have hΓ_slot1 :
      (∑ e : Fin 4,
        (∑ ρ : Fin 4, Jiq e ρ *
          (dJq ρ c +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c)) *
        (∑ kap : Fin 4, ∑ σ : Fin 4,
          Jq kap b * Jq σ e * B (ψ q) (Fin.cons kap (fun _ => σ)))) =
      (∑ kap : Fin 4, ∑ μ : Fin 4,
        Jq kap b * dJq μ c *
          B (ψ q) (Fin.cons kap (fun _ => μ))) +
      (∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        Jq lam a * Jq kap b * Jq μ c *
          (christoffel4 g4 (ψ q) ρ lam μ * B (ψ q) (Fin.cons kap (fun _ => ρ)))) := by
    let R1 : Fin 4 → ℝ := fun ρ =>
      dJq ρ c +
        ∑ lam : Fin 4, ∑ μ : Fin 4,
          christoffel4 g4 (ψ q) ρ lam μ * Jq lam a * Jq μ c
    change (∑ e : Fin 4,
      (∑ ρ : Fin 4, Jiq e ρ * R1 ρ) *
      (∑ kap : Fin 4, ∑ σ : Fin 4, Jq kap b * Jq σ e * B (ψ q) (Fin.cons kap (fun _ => σ)))) = _
    trans (∑ kap : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
        (∑ e : Fin 4, Jq σ e * Jiq e ρ) * R1 ρ *
        Jq kap b * B (ψ q) (Fin.cons kap (fun _ => σ)))
    · have he : ∀ e : Fin 4,
          (∑ ρ : Fin 4, Jiq e ρ * R1 ρ) *
            (∑ kap : Fin 4, ∑ σ : Fin 4,
              Jq kap b * Jq σ e * B (ψ q) (Fin.cons kap (fun _ => σ))) =
          ∑ kap : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            (Jq σ e * Jiq e ρ) * R1 ρ * Jq kap b * B (ψ q) (Fin.cons kap (fun _ => σ)) := by
        intro e
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun kap _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [he]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun kap _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => by simp_rw [← Finset.sum_mul]
    · have hite1 : ∀ kap σ : Fin 4,
          (∑ ρ : Fin 4,
            (∑ e : Fin 4, Jq σ e * Jiq e ρ) * R1 ρ *
            Jq kap b * B (ψ q) (Fin.cons kap (fun _ => σ))) =
          R1 σ * Jq kap b * B (ψ q) (Fin.cons kap (fun _ => σ)) := by
        intro kap σ
        simp_rw [hJJinv_pt]
        simp
      simp_rw [hite1]
      dsimp only [R1]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun kap _ => Finset.sum_congr rfl fun σ _ => by ring
      · simp_rw [Finset.sum_mul]
        trans (∑ kap : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            Jq lam a * Jq kap b * Jq μ c *
              (christoffel4 g4 (ψ q) ρ lam μ * B (ψ q) (Fin.cons kap (fun _ => ρ))))
        · refine Finset.sum_congr rfl fun kap _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by ring
        · rw [Finset.sum_comm]
  rw [hΓ_slot0, hΓ_slot1]
  simp_rw [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **Full 4D Riemann Curvature Tensoriality under a `C³` Coordinate Diffeomorphism**:
`R'^e_{cab}(q) = ∑_{σ, μ, λ, κ} ((J q)⁻¹)^e_σ J^μ_c(q) J^λ_a(q) J^κ_b(q) R^σ_{μλκ}(ψ q)`. -/
theorem riemann4_pullback_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {q : SpacetimePt4} (hq : q ∈ U') (e c a b : Fin 4) :
    riemann4 (pullbackSym2Field4 g4 ψ) q e c a b =
      ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4,
        (jacMatrix4 ψ q)⁻¹ e σ * jacMatrix4 ψ q μ c *
          jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
          riemann4 g4 (ψ q) σ μ lam kap := by
  let g' := pullbackSym2Field4 g4 ψ
  have hlor' : IsLorentzianMetric4 g' U' := isLorentzianMetric4_pullback hlor hmaps hJ_unit
  have hg4_1 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U :=
    fun α β => (hg4 α β).of_le (by decide)
  have hψ_2 : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => ψ q μ) U' :=
    fun μ => (hψ μ).of_le (by decide)
  have hg'_2 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun y => g' y α β) U' :=
    contDiffOn_pullbackSym2Field4_nat hU' hg4 hψ hmaps
  have hΓ_cd1 : ∀ ρ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => christoffel4 g4 p ρ α β) U :=
    contDiffOn_christoffel4_nat hU (m := 1) hg4 hlor
  have hsigma : ∀ σ : Fin 4,
      (∑ d : Fin 4, riemann4 g' q d c a b * jacMatrix4 ψ q σ d) =
      (∑ μ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4,
        jacMatrix4 ψ q μ c * jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
          riemann4 g4 (ψ q) σ μ lam kap) := by
    intro σ
    let om : GenTensorField4 1 := fun _ I => if I 0 = σ then 1 else 0
    let om' : GenTensorField4 1 := fun y I => jacMatrix4 ψ y σ (I 0)
    have hom_cd2 : ∀ I : Fin 1 → Fin 4, ContDiffOn ℝ 2 (fun p => om p I) U :=
      fun _ => contDiffOn_const
    have hom'_cd2 : ∀ I : Fin 1 → Fin 4, ContDiffOn ℝ 2 (fun y => om' y I) U' :=
      fun I => contDiffOn_pderivE4 hU' (n := 2) (hψ σ) (I 0)
    have hpull_om : ∀ y : SpacetimePt4, ∀ x : Fin 4,
        om' y (fun _ => x) = ∑ μ : Fin 4, jacMatrix4 ψ y μ x * om (ψ y) (fun _ => μ) := by
      intro y x
      dsimp only [om, om']
      simp
    have hB_cd1 : ∀ kap μ : Fin 4,
        ContDiffOn ℝ (1 : ℕ) (fun p => covDerivGen4 g4 om p (Fin.cons kap (fun _ => μ))) U := by
      intro kap μ
      have hfn : (fun p => covDerivGen4 g4 om p (Fin.cons kap (fun _ => μ))) =
          (fun p => - christoffel4 g4 p σ kap μ) := by
        ext p
        rw [covDerivGen4_cons, Fin.sum_univ_one]
        have hupd : ∀ κ : Fin 4,
            Function.update (fun _ : Fin 1 => μ) 0 κ = (fun _ : Fin 1 => κ) := by
          intro κ; ext k; rw [Subsingleton.elim k 0]; simp
        simp_rw [hupd]
        dsimp only [om]
        have hp0' : pderivE4 kap (fun _ : SpacetimePt4 => if μ = σ then (1 : ℝ) else 0) p = 0 :=
          pderivE4_const kap _ p
        rw [hp0']
        simp
      rw [hfn]
      exact (hΓ_cd1 σ kap μ).neg
    have hB_diff : ∀ kap μ : Fin 4,
        DifferentiableAt ℝ
          (fun p => covDerivGen4 g4 om p (Fin.cons kap (fun _ => μ))) (ψ q) :=
      fun kap μ => differentiableAt_of_contDiffOn hU (le_refl 1) (hB_cd1 kap μ) (hmaps hq)
    have hpull_B : ∀ᶠ y in nhds q, ∀ x z : Fin 4,
        covDerivGen4 g' om' y (Fin.cons x (fun _ => z)) =
          ∑ kap : Fin 4, ∑ μ : Fin 4,
            jacMatrix4 ψ y kap x * jacMatrix4 ψ y μ z *
              covDerivGen4 g4 om (ψ y) (Fin.cons kap (fun _ => μ)) := by
      filter_upwards [hU'.mem_nhds hq] with y hy x z
      exact covDerivGen4_pullback_one_eq hU hU' hg4_1 hlor hψ_2 hmaps hJ_unit hy
        (fun _ => differentiableAt_const _)
        (Filter.Eventually.of_forall fun w => hpull_om w) x z
    have h2_ab := covDerivGen4_pullback_two_eq hU hU' hg4_1 hlor hψ_2 hmaps hJ_unit hq
      hB_diff hpull_B a b c
    have h2_ba := covDerivGen4_pullback_two_eq hU hU' hg4_1 hlor hψ_2 hmaps hJ_unit hq
      hB_diff hpull_B b a c
    have hcomm' := covDerivGen4_comm_eq hU' hg'_2 hlor' hq a b hom'_cd2 (fun _ => c)
    have hupd_c : ∀ d : Fin 4,
        Function.update (fun _ : Fin 1 => c) 0 d = (fun _ : Fin 1 => d) := by
      intro d; ext k; rw [Subsingleton.elim k 0]; simp
    simp only [Fin.sum_univ_one, hupd_c] at hcomm'
    have hcomm_U : ∀ lam kap μ : Fin 4,
        covDerivGen4 g4 (covDerivGen4 g4 om) (ψ q) (Fin.cons lam (Fin.cons kap (fun _ => μ))) -
          covDerivGen4 g4 (covDerivGen4 g4 om) (ψ q) (Fin.cons kap (Fin.cons lam (fun _ => μ))) =
        - riemann4 g4 (ψ q) σ μ lam kap := by
      intro lam kap μ
      have hcU := covDerivGen4_comm_eq hU hg4 hlor (hmaps hq) lam kap hom_cd2 (fun _ => μ)
      have hupd_μ : ∀ ρ : Fin 4,
          Function.update (fun _ : Fin 1 => μ) 0 ρ = (fun _ : Fin 1 => ρ) := by
        intro ρ; ext k; rw [Subsingleton.elim k 0]; simp
      simp only [Fin.sum_univ_one, hupd_μ, om] at hcU
      simpa using hcU
    have h2_ba_swap :
        (∑ kap : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4,
          jacMatrix4 ψ q kap b * jacMatrix4 ψ q lam a * jacMatrix4 ψ q μ c *
            covDerivGen4 g4 (covDerivGen4 g4 om) (ψ q)
              (Fin.cons kap (Fin.cons lam (fun _ => μ)))) =
        (∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4,
          jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
            covDerivGen4 g4 (covDerivGen4 g4 om) (ψ q)
              (Fin.cons kap (Fin.cons lam (fun _ => μ)))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun kap _ =>
        Finset.sum_congr rfl fun μ _ => by ring
    have hdiff :
        - ∑ d : Fin 4, riemann4 g' q d c a b * jacMatrix4 ψ q σ d =
        - ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4,
            jacMatrix4 ψ q μ c * jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
              riemann4 g4 (ψ q) σ μ lam kap := by
      calc - ∑ d : Fin 4, riemann4 g' q d c a b * jacMatrix4 ψ q σ d
          = covDerivGen4 g' (covDerivGen4 g' om') q (Fin.cons a (Fin.cons b (fun _ => c))) -
            covDerivGen4 g' (covDerivGen4 g' om') q (Fin.cons b (Fin.cons a (fun _ => c))) :=
            hcomm'.symm
        _ = ∑ lam : Fin 4, ∑ kap : Fin 4, ∑ μ : Fin 4,
              jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b * jacMatrix4 ψ q μ c *
                (- riemann4 g4 (ψ q) σ μ lam kap) := by
            rw [h2_ab, h2_ba, h2_ba_swap]
            simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hcomm_U]
        _ = - ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4,
              jacMatrix4 ψ q μ c * jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
                riemann4 g4 (ψ q) σ μ lam kap := by
            simp_rw [mul_neg, Finset.sum_neg_distrib]
            congr 1
            trans (∑ lam : Fin 4, ∑ μ : Fin 4, ∑ kap : Fin 4,
                jacMatrix4 ψ q μ c * jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
                  riemann4 g4 (ψ q) σ μ lam kap)
            · refine Finset.sum_congr rfl fun lam _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun kap _ => by ring
            · rw [Finset.sum_comm]
    linarith
  have hJinvJ : (jacMatrix4 ψ q)⁻¹ * jacMatrix4 ψ q = 1 :=
    Matrix.nonsing_inv_mul (jacMatrix4 ψ q) (hJ_unit q hq)
  obtain ⟨Jq, hJq⟩ : ∃ Jq : Fin 4 → Fin 4 → ℝ, Jq = fun x y => jacMatrix4 ψ q x y := ⟨_, rfl⟩
  obtain ⟨Jiq, hJiq⟩ : ∃ Jiq : Fin 4 → Fin 4 → ℝ,
      Jiq = fun x y => (jacMatrix4 ψ q)⁻¹ x y := ⟨_, rfl⟩
  have hJ1 : ∀ x y, jacMatrix4 ψ q x y = Jq x y := fun x y => congrFun (congrFun hJq.symm x) y
  have hJ2 : ∀ x y, (jacMatrix4 ψ q)⁻¹ x y = Jiq x y :=
    fun x y => congrFun (congrFun hJiq.symm x) y
  have hJinvJ_pt : ∀ d : Fin 4,
      (∑ σ : Fin 4, Jiq e σ * Jq σ d) = if e = d then 1 else 0 := by
    intro d
    simp_rw [← hJ1, ← hJ2]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJinvJ e) d
  calc riemann4 g' q e c a b
      = ∑ d : Fin 4, (∑ σ : Fin 4, Jiq e σ * Jq σ d) * riemann4 g' q d c a b := by
          simp_rw [hJinvJ_pt]; simp
    _ = ∑ σ : Fin 4, Jiq e σ * (∑ d : Fin 4, riemann4 g' q d c a b * jacMatrix4 ψ q σ d) := by
          simp_rw [hJ1, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4, ∑ kap : Fin 4,
          (jacMatrix4 ψ q)⁻¹ e σ * jacMatrix4 ψ q μ c *
            jacMatrix4 ψ q lam a * jacMatrix4 ψ q kap b *
            riemann4 g4 (ψ q) σ μ lam kap := by
          simp_rw [hsigma, hJ1, hJ2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun kap _ => by ring

/-- **4D Ricci Curvature Tensoriality under a `C³` Coordinate Diffeomorphism**:
`Ric'_{cb}(q) = ∑_{μ, κ} J^μ_c(q) J^κ_b(q) Ric_{μκ}(ψ q)`. -/
theorem ricci4_pullback_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {q : SpacetimePt4} (hq : q ∈ U') (c b : Fin 4) :
    ricci4 (pullbackSym2Field4 g4 ψ) q c b =
      ∑ μ : Fin 4, ∑ kap : Fin 4,
        jacMatrix4 ψ q μ c * jacMatrix4 ψ q kap b * ricci4 g4 (ψ q) μ kap := by
  have hJJinv : jacMatrix4 ψ q * (jacMatrix4 ψ q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (jacMatrix4 ψ q) (hJ_unit q hq)
  obtain ⟨Jq, hJq⟩ : ∃ Jq : Fin 4 → Fin 4 → ℝ, Jq = fun x y => jacMatrix4 ψ q x y := ⟨_, rfl⟩
  obtain ⟨Jiq, hJiq⟩ : ∃ Jiq : Fin 4 → Fin 4 → ℝ,
      Jiq = fun x y => (jacMatrix4 ψ q)⁻¹ x y := ⟨_, rfl⟩
  have hJ1 : ∀ x y, jacMatrix4 ψ q x y = Jq x y := fun x y => congrFun (congrFun hJq.symm x) y
  have hJ2 : ∀ x y, (jacMatrix4 ψ q)⁻¹ x y = Jiq x y :=
    fun x y => congrFun (congrFun hJiq.symm x) y
  have hJJinv_pt : ∀ lam σ : Fin 4,
      (∑ a : Fin 4, Jq lam a * Jiq a σ) = if lam = σ then 1 else 0 := by
    intro lam σ
    simp_rw [← hJ1, ← hJ2]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv lam) σ
  unfold ricci4
  simp_rw [riemann4_pullback_eq hU hU' hg4 hlor hψ hmaps hJ_unit hq, hJ1, hJ2]
  trans (∑ σ : Fin 4, ∑ μ : Fin 4, ∑ kap : Fin 4, ∑ lam : Fin 4,
      (∑ a : Fin 4, Jq lam a * Jiq a σ) *
        Jq μ c * Jq kap b * riemann4 g4 (ψ q) σ μ lam kap)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    trans (∑ kap : Fin 4, ∑ lam : Fin 4, ∑ a : Fin 4,
        Jiq a σ * Jq μ c * Jq lam a * Jq kap b * riemann4 g4 (ψ q) σ μ lam kap)
    · refine (Finset.sum_congr rfl fun lam _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun kap _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
  · simp_rw [hJJinv_pt]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kap _ => ?_
    rw [Finset.mul_sum]

/-- Pullback along a `C³` coordinate map with nonsingular Jacobian preserves
`SatisfiesEinsteinVacuum4`. -/
theorem satisfiesEinsteinVacuum4_pullback {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun p => g4 p α β) U)
    (hvac : SatisfiesEinsteinVacuum4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun q => ψ q μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det) :
    SatisfiesEinsteinVacuum4 (pullbackSym2Field4 g4 ψ) U' where
  lorentzian := isLorentzianMetric4_pullback hvac.lorentzian hmaps hJ_unit
  ricci_eq_zero q hq c b := by
    rw [ricci4_pullback_eq hU hU' hg4 hvac.lorentzian hψ hmaps hJ_unit hq c b]
    simp [hvac.ricci_eq_zero (ψ q) (hmaps hq)]

/-! ### 2. Compatible window chart representation (`VacuumDevelopment4.pullbackMetric`) -/

lemma isCompatibleOrientedChart4_of_mem_atlas {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : e ∈ atlas.charts) :
    IsCompatibleOrientedChart4 atlas e where
  contDiff_to_atlas e₀ he₀ := atlas.contDiff_transition e he e₀ he₀
  orient_to_atlas e₀ he₀ := atlas.orient_transition e he e₀ he₀
  contDiff_from_atlas e₀ he₀ := atlas.contDiff_transition e₀ he₀ e he
  orient_from_atlas e₀ he₀ := atlas.orient_transition e₀ he₀ e he

/-- On an open subset `U ⊆ e.target` where `Φ` agrees with `e.symm` for a compatible smooth
oriented chart `e`, `dev.pullbackMetric Φ q` equals `pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm) q`
for **every** covering atlas chart `e₀ ∈ dev.atlas.charts` with `Φ q ∈ e₀.source`. -/
lemma pullbackMetric_eq_chart_pullback {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y)
    {q : SpacetimePt4} (hq : q ∈ U)
    {e₀ : OpenPartialHomeomorph M SpacetimePt4} (he₀ : e₀ ∈ dev.atlas.charts)
    (hΦq₀ : Φ q ∈ e₀.source) :
    dev.pullbackMetric Φ q = pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm) q := by
  let e₁ := Classical.choose (dev.atlas.covers (Φ q))
  have he₁ : e₁ ∈ dev.atlas.charts := (Classical.choose_spec (dev.atlas.covers (Φ q))).1
  have hΦq₁ : Φ q ∈ e₁.source := (Classical.choose_spec (dev.atlas.covers (Φ q))).2
  have hq_t : q ∈ e.target := hU_sub hq
  have hΦq_eq : Φ q = e.symm q := hΦ q hq
  have hcont_symm : ContinuousAt e.symm q :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq_t)
  have hev_Φ : Φ =ᶠ[nhds q] e.symm := by
    filter_upwards [hU.mem_nhds hq] with y hy using hΦ y hy
  have hev_src₀ : ∀ᶠ y in nhds q, e.symm y ∈ e₀.source :=
    hcont_symm.eventually (e₀.open_source.mem_nhds (by rw [← hΦq_eq]; exact hΦq₀))
  have hlhs : dev.pullbackMetric Φ q = pullbackSym2Field4 (dev.gChart e₁) (e₁ ∘ e.symm) q := by
    ext α β
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
      dev.gChart e₁ (e₁ (Φ q)) μ ν *
        pderivE4 α (fun y => e₁ (Φ y) μ) q *
        pderivE4 β (fun y => e₁ (Φ y) ν) q) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        dev.gChart e₁ (e₁ (e.symm q)) μ ν *
          pderivE4 α (fun y => (e₁ ∘ e.symm) y μ) q *
          pderivE4 β (fun y => (e₁ ∘ e.symm) y ν) q)
    rw [hΦq_eq]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hev_μ : (fun y => e₁ (Φ y) μ) =ᶠ[nhds q] (fun y => (e₁ ∘ e.symm) y μ) := by
      filter_upwards [hev_Φ] with y hy; simp [hy]
    have hev_ν : (fun y => e₁ (Φ y) ν) =ᶠ[nhds q] (fun y => (e₁ ∘ e.symm) y ν) := by
      filter_upwards [hev_Φ] with y hy; simp [hy]
    rw [pderivE4_eq_of_eventuallyEq α hev_μ, pderivE4_eq_of_eventuallyEq β hev_ν]
  rw [hlhs]
  let x₀ := e₀ (e.symm q)
  have hx₀_src₀ : e.symm q ∈ e₀.source := by rw [← hΦq_eq]; exact hΦq₀
  have hx₀_src₁ : e.symm q ∈ e₁.source := by rw [← hΦq_eq]; exact hΦq₁
  have hx₀_mem : x₀ ∈ e₀.symm ⁻¹' e₁.source ∩ e₀.target := by
    refine ⟨?_, e₀.map_source hx₀_src₀⟩
    change e₀.symm (e₀ (e.symm q)) ∈ e₁.source
    rw [e₀.left_inv hx₀_src₀]
    exact hx₀_src₁
  have hmem_nhds₀ : e.symm ⁻¹' e₀.source ∩ e.target ∈ nhds q :=
    Filter.inter_mem hev_src₀ (e.open_target.mem_nhds hq_t)
  have hdiff_e₀ : DifferentiableAt ℝ (e₀ ∘ e.symm) q :=
    ((he.contDiff_to_atlas e₀ he₀).contDiffAt hmem_nhds₀).differentiableAt (by simp)
  have hmem_nhds_trans : e₀.symm ⁻¹' e₁.source ∩ e₀.target ∈ nhds x₀ := by
    have hcont₀ : ContinuousAt e₀.symm x₀ :=
      e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀_mem.2)
    exact Filter.inter_mem
      (hcont₀.eventually (e₁.open_source.mem_nhds hx₀_mem.1))
      (e₀.open_target.mem_nhds hx₀_mem.2)
  have hdiff_trans : DifferentiableAt ℝ (e₁ ∘ e₀.symm) x₀ :=
    ((dev.atlas.contDiff_transition e₀ he₀ e₁ he₁).contDiffAt hmem_nhds_trans).differentiableAt
      (by simp)
  have hg_trans :
      dev.gChart e₀ x₀ = pullbackSym2Field4 (dev.gChart e₁) (e₁ ∘ e₀.symm) x₀ := by
    ext μ ν
    exact dev.transform_g e₀ he₀ e₁ he₁ x₀ hx₀_mem μ ν
  have hpull_eq :
      pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm) q =
        pullbackSym2Field4 (pullbackSym2Field4 (dev.gChart e₁) (e₁ ∘ e₀.symm))
          (e₀ ∘ e.symm) q := by
    dsimp only [pullbackSym2Field4]
    ext α β
    dsimp only [Matrix.of_apply]
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
      dev.gChart e₀ x₀ μ ν * jacMatrix4 (e₀ ∘ e.symm) q μ α * jacMatrix4 (e₀ ∘ e.symm) q ν β) = _
    rw [hg_trans]
    rfl
  rw [hpull_eq, pullbackSym2Field4_comp (dev.gChart e₁) hdiff_trans hdiff_e₀]
  have hev_comp : ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) =ᶠ[nhds q] (e₁ ∘ e.symm) := by
    filter_upwards [hev_src₀] with y hy
    change e₁ (e₀.symm (e₀ (e.symm y))) = e₁ (e.symm y)
    rw [e₀.left_inv hy]
  have hpt_q : ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) q = (e₁ ∘ e.symm) q :=
    hev_comp.self_of_nhds
  have hJ_eq : jacMatrix4 ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) q = jacMatrix4 (e₁ ∘ e.symm) q := by
    ext μ α
    exact pderivE4_eq_of_eventuallyEq α (hev_comp.mono fun y hy => congrArg (fun v => v μ) hy)
  rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul, hpt_q, hJ_eq]

/-- Chart-independent representation of `dev.pullbackTimePairing Φ q V` in any covering atlas
chart `e₀ ∈ dev.atlas.charts` when `Φ` agrees with `e.symm` on an open `U ⊆ e.target`. -/
lemma pullbackTimePairing_eq_chart_pullback {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y)
    {q : SpacetimePt4} (hq : q ∈ U)
    {e₀ : OpenPartialHomeomorph M SpacetimePt4} (he₀ : e₀ ∈ dev.atlas.charts)
    (hΦq₀ : Φ q ∈ e₀.source) (V : Fin 4 → ℝ) :
    dev.pullbackTimePairing Φ q V =
      dotProduct ((jacMatrix4 (e₀ ∘ e.symm) q).mulVec V)
        ((dev.gChart e₀ (e₀ (e.symm q))).mulVec (dev.timeVec e₀ (e₀ (e.symm q)))) := by
  let e₁ := Classical.choose (dev.atlas.covers (Φ q))
  have he₁ : e₁ ∈ dev.atlas.charts := (Classical.choose_spec (dev.atlas.covers (Φ q))).1
  have hΦq₁ : Φ q ∈ e₁.source := (Classical.choose_spec (dev.atlas.covers (Φ q))).2
  have hq_t : q ∈ e.target := hU_sub hq
  have hΦq_eq : Φ q = e.symm q := hΦ q hq
  have hcont_symm : ContinuousAt e.symm q :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hq_t)
  have hev_Φ : Φ =ᶠ[nhds q] e.symm := by
    filter_upwards [hU.mem_nhds hq] with y hy using hΦ y hy
  have hx₀_src₀ : e.symm q ∈ e₀.source := by rw [← hΦq_eq]; exact hΦq₀
  have hx₀_src₁ : e.symm q ∈ e₁.source := by rw [← hΦq_eq]; exact hΦq₁
  have hev_src₀ : ∀ᶠ y in nhds q, e.symm y ∈ e₀.source :=
    hcont_symm.eventually (e₀.open_source.mem_nhds hx₀_src₀)
  have hlhs :
      dev.pullbackTimePairing Φ q V =
        dotProduct ((jacMatrix4 (e₁ ∘ e.symm) q).mulVec V)
          ((dev.gChart e₁ (e₁ (e.symm q))).mulVec (dev.timeVec e₁ (e₁ (e.symm q)))) := by
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
      dev.gChart e₁ (e₁ (Φ q)) μ ν *
        (∑ α : Fin 4, pderivE4 α (fun y => e₁ (Φ y) μ) q * V α) *
        dev.timeVec e₁ (e₁ (Φ q)) ν) = _
    rw [hΦq_eq]
    have hp : ∀ μ α : Fin 4,
        pderivE4 α (fun y => e₁ (Φ y) μ) q = jacMatrix4 (e₁ ∘ e.symm) q μ α := by
      intro μ α
      exact pderivE4_eq_of_eventuallyEq α (hev_Φ.mono fun y hy => by simp [hy])
    simp_rw [hp]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hlhs]
  let x₀ := e₀ (e.symm q)
  have hx₀_mem : x₀ ∈ e₀.symm ⁻¹' e₁.source ∩ e₀.target := by
    refine ⟨?_, e₀.map_source hx₀_src₀⟩
    change e₀.symm (e₀ (e.symm q)) ∈ e₁.source
    rw [e₀.left_inv hx₀_src₀]
    exact hx₀_src₁
  have hmem_nhds₀ : e.symm ⁻¹' e₀.source ∩ e.target ∈ nhds q :=
    Filter.inter_mem hev_src₀ (e.open_target.mem_nhds hq_t)
  have hdiff_e₀ : DifferentiableAt ℝ (e₀ ∘ e.symm) q :=
    ((he.contDiff_to_atlas e₀ he₀).contDiffAt hmem_nhds₀).differentiableAt (by simp)
  have hmem_nhds_trans : e₀.symm ⁻¹' e₁.source ∩ e₀.target ∈ nhds x₀ := by
    have hcont₀ : ContinuousAt e₀.symm x₀ :=
      e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀_mem.2)
    exact Filter.inter_mem
      (hcont₀.eventually (e₁.open_source.mem_nhds hx₀_mem.1))
      (e₀.open_target.mem_nhds hx₀_mem.2)
  have hdiff_trans : DifferentiableAt ℝ (e₁ ∘ e₀.symm) x₀ :=
    ((dev.atlas.contDiff_transition e₀ he₀ e₁ he₁).contDiffAt hmem_nhds_trans).differentiableAt
      (by simp)
  have hev_comp : ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) =ᶠ[nhds q] (e₁ ∘ e.symm) := by
    filter_upwards [hev_src₀] with y hy
    change e₁ (e₀.symm (e₀ (e.symm y))) = e₁ (e.symm y)
    rw [e₀.left_inv hy]
  have hJ_eq : jacMatrix4 (e₁ ∘ e.symm) q =
      jacMatrix4 (e₁ ∘ e₀.symm) x₀ * jacMatrix4 (e₀ ∘ e.symm) q := by
    change jacMatrix4 (e₁ ∘ e.symm) q =
      jacMatrix4 (e₁ ∘ e₀.symm) ((e₀ ∘ e.symm) q) * jacMatrix4 (e₀ ∘ e.symm) q
    rw [← jacMatrix4_comp hdiff_trans hdiff_e₀]
    ext μ α
    exact (pderivE4_eq_of_eventuallyEq α
      (hev_comp.mono fun y hy => congrArg (fun v => v μ) hy)).symm
  have hpt : e₁ (e.symm q) = e₁ (e₀.symm x₀) := by
    change e₁ (e.symm q) = e₁ (e₀.symm (e₀ (e.symm q)))
    rw [e₀.left_inv hx₀_src₀]
  have hg_trans : ∀ α β : Fin 4,
      dev.gChart e₀ x₀ α β =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          dev.gChart e₁ (e₁ (e₀.symm x₀)) μ ν *
            jacMatrix4 (e₁ ∘ e₀.symm) x₀ μ α *
            jacMatrix4 (e₁ ∘ e₀.symm) x₀ ν β :=
    dev.transform_g e₀ he₀ e₁ he₁ x₀ hx₀_mem
  have hT_trans : ∀ ν : Fin 4,
      dev.timeVec e₁ (e₁ (e₀.symm x₀)) ν =
        ∑ β : Fin 4, jacMatrix4 (e₁ ∘ e₀.symm) x₀ ν β * dev.timeVec e₀ x₀ β :=
    dev.transform_timeVec e₀ he₀ e₁ he₁ x₀ hx₀_mem
  rw [hJ_eq, hpt, ← Matrix.mulVec_mulVec]
  obtain ⟨Jt, hJt⟩ : ∃ Jt : Fin 4 → Fin 4 → ℝ,
      Jt = fun μ α => jacMatrix4 (e₁ ∘ e₀.symm) x₀ μ α := ⟨_, rfl⟩
  have hJt1 : ∀ μ α, jacMatrix4 (e₁ ∘ e₀.symm) x₀ μ α = Jt μ α :=
    fun μ α => congrFun (congrFun hJt.symm μ) α
  let W : Fin 4 → ℝ := (jacMatrix4 (e₀ ∘ e.symm) q).mulVec V
  change dotProduct ((jacMatrix4 (e₁ ∘ e₀.symm) x₀).mulVec W)
      ((dev.gChart e₁ (e₁ (e₀.symm x₀))).mulVec (dev.timeVec e₁ (e₁ (e₀.symm x₀)))) =
    dotProduct W ((dev.gChart e₀ x₀).mulVec (dev.timeVec e₀ x₀))
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hg_trans, hT_trans, hJt1]
  simp only [Fin.sum_univ_four]
  ring

/-- `dev.pullbackMetric Φ` is `C^∞` on any open set `U ⊆ e.target` where `Φ` agrees with `e.symm`
for a compatible smooth oriented chart `e`. -/
theorem contDiffOn_pullbackMetric_of_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y) :
    ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dev.pullbackMetric Φ x α β) U := by
  intro α β q hq
  obtain ⟨e₀, he₀, hΦq₀⟩ := dev.atlas.covers (Φ q)
  have hq_t : q ∈ e.target := hU_sub hq
  have hΦq_eq : Φ q = e.symm q := hΦ q hq
  let V₀ : Set SpacetimePt4 := U ∩ (e.symm ⁻¹' e₀.source ∩ e.target)
  have hV₀_open : IsOpen V₀ := by
    have h1 : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    rw [inter_comm e.target] at h1
    exact hU.inter h1
  have hq_V₀ : q ∈ V₀ := ⟨hq, show e.symm q ∈ e₀.source by rw [← hΦq_eq]; exact hΦq₀, hq_t⟩
  have hmaps₀ : MapsTo (e₀ ∘ e.symm) V₀ e₀.target := fun y hy => e₀.map_source hy.2.1
  have hψ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (e₀ ∘ e.symm) y μ) V₀ :=
    fun μ => (contDiffOn_spacetimePt4_iff.mp
      ((he.contDiff_to_atlas e₀ he₀).mono inter_subset_right)) μ
  have hpull_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm) y α β) V₀ :=
    contDiffOn_pullbackSym2Field4_top hV₀_open (dev.smooth_g e₀ he₀) hψ_cd hmaps₀ α β
  have hcongr : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dev.pullbackMetric Φ x α β) V₀ := by
    refine hpull_cd.congr fun y hy => ?_
    have hΦy₀ : Φ y ∈ e₀.source := by rw [hΦ y hy.1]; exact hy.2.1
    rw [pullbackMetric_eq_chart_pullback dev he hU hU_sub hΦ hy.1 he₀ hΦy₀]
  exact ((hcongr q hq_V₀).contDiffAt (hV₀_open.mem_nhds hq_V₀)).contDiffWithinAt

/-- `dev.pullbackMetric Φ` satisfies the 4D Lorentzian Einstein vacuum equations
`SatisfiesEinsteinVacuum4` on any open set `U ⊆ e.target` where `Φ` agrees with `e.symm` for a
compatible smooth oriented chart `e`. -/
theorem satisfiesEinsteinVacuum4_pullbackMetric_of_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y) :
    SatisfiesEinsteinVacuum4 (dev.pullbackMetric Φ) U := by
  have hlocal : ∀ q ∈ U, ∃ V₀ : Set SpacetimePt4,
      IsOpen V₀ ∧ q ∈ V₀ ∧ V₀ ⊆ U ∧
      ∃ e₀ ∈ dev.atlas.charts,
        MapsTo (e₀ ∘ e.symm) V₀ e₀.target ∧
        (∀ μ : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun y => (e₀ ∘ e.symm) y μ) V₀) ∧
        (∀ y ∈ V₀, IsUnit (jacMatrix4 (e₀ ∘ e.symm) y).det) ∧
        (∀ y ∈ V₀, dev.pullbackMetric Φ y =
          pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm) y) := by
    intro q hq
    obtain ⟨e₀, he₀, hΦq₀⟩ := dev.atlas.covers (Φ q)
    let V₀ : Set SpacetimePt4 := U ∩ (e.symm ⁻¹' e₀.source ∩ e.target)
    have hV₀_open : IsOpen V₀ := by
      have h1 : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
      rw [inter_comm e.target] at h1
      exact hU.inter h1
    have hq_V₀ : q ∈ V₀ :=
      ⟨hq, show e.symm q ∈ e₀.source by rw [← hΦ q hq]; exact hΦq₀, hU_sub hq⟩
    refine ⟨V₀, hV₀_open, hq_V₀, inter_subset_left, e₀, he₀,
      fun y hy => e₀.map_source hy.2.1, ?_, ?_, ?_⟩
    · intro μ
      exact ((contDiffOn_spacetimePt4_iff.mp
        ((he.contDiff_to_atlas e₀ he₀).mono inter_subset_right)) μ).of_le (by simp)
    · intro y hy
      have hdiff_y : DifferentiableAt ℝ (e₀ ∘ e.symm) y :=
        (((he.contDiff_to_atlas e₀ he₀).mono inter_subset_right).contDiffAt
          (hV₀_open.mem_nhds hy)).differentiableAt (by simp)
      rw [jacMatrix4_det_eq_linearMap_det hdiff_y]
      exact isUnit_iff_ne_zero.mpr (he.orient_to_atlas e₀ he₀ y hy.2).ne'
    · intro y hy
      have hΦy₀ : Φ y ∈ e₀.source := by rw [hΦ y hy.1]; exact hy.2.1
      exact pullbackMetric_eq_chart_pullback dev he hU hU_sub hΦ hy.1 he₀ hΦy₀
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨V₀, _, hqV, _, e₀, he₀, hmaps, _, hunit, heq⟩ := hlocal q hq
      rw [heq q hqV]
      exact (isLorentzianMetric4_pullback (dev.vacuum_g e₀ he₀).lorentzian hmaps hunit).symm q hqV
    · intro q hq
      obtain ⟨V₀, _, hqV, _, e₀, he₀, hmaps, _, hunit, heq⟩ := hlocal q hq
      rw [heq q hqV]
      exact (isLorentzianMetric4_pullback (dev.vacuum_g e₀ he₀).lorentzian hmaps hunit).det_neg
        q hqV
    · intro q hq
      obtain ⟨V₀, _, hqV, _, e₀, he₀, hmaps, _, hunit, heq⟩ := hlocal q hq
      rw [heq q hqV]
      exact (isLorentzianMetric4_pullback (dev.vacuum_g e₀ he₀).lorentzian hmaps hunit).exists_timelike
        q hqV
    · intro q hq
      obtain ⟨V₀, _, hqV, _, e₀, he₀, hmaps, _, hunit, heq⟩ := hlocal q hq
      rw [heq q hqV]
      exact (isLorentzianMetric4_pullback (dev.vacuum_g e₀ he₀).lorentzian hmaps hunit).spatial_posDef
        q hqV
  · intro q hq α β
    obtain ⟨V₀, hV₀_open, hqV, _, e₀, he₀, hmaps, hψ_cd3, hunit, heq⟩ := hlocal q hq
    let g_loc := pullbackSym2Field4 (dev.gChart e₀) (e₀ ∘ e.symm)
    have hvac_loc : SatisfiesEinsteinVacuum4 g_loc V₀ :=
      satisfiesEinsteinVacuum4_pullback e₀.open_target hV₀_open
        (fun μ ν => (dev.smooth_g e₀ he₀ μ ν).of_le (by simp))
        (dev.vacuum_g e₀ he₀) hψ_cd3 hmaps hunit
    have hev_Γ : ∀ ρ c d : Fin 4,
        (fun y => christoffel4 (dev.pullbackMetric Φ) y ρ c d) =ᶠ[nhds q]
          (fun y => christoffel4 g_loc y ρ c d) := by
      intro ρ c d
      filter_upwards [hV₀_open.mem_nhds hqV] with y hy
      unfold christoffel4
      rw [heq y hy]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun σ _ => ?_)
      have hp1 : pderivE4 c (fun z => dev.pullbackMetric Φ z d σ) y =
          pderivE4 c (fun z => g_loc z d σ) y :=
        pderivE4_eq_of_eventuallyEq c (by
          filter_upwards [hV₀_open.mem_nhds hy] with z hz; rw [heq z hz])
      have hp2 : pderivE4 d (fun z => dev.pullbackMetric Φ z c σ) y =
          pderivE4 d (fun z => g_loc z c σ) y :=
        pderivE4_eq_of_eventuallyEq d (by
          filter_upwards [hV₀_open.mem_nhds hy] with z hz; rw [heq z hz])
      have hp3 : pderivE4 σ (fun z => dev.pullbackMetric Φ z c d) y =
          pderivE4 σ (fun z => g_loc z c d) y :=
        pderivE4_eq_of_eventuallyEq σ (by
          filter_upwards [hV₀_open.mem_nhds hy] with z hz; rw [heq z hz])
      rw [hp1, hp2, hp3]
    have hR_eq : ∀ μ : Fin 4,
        riemann4 (dev.pullbackMetric Φ) q μ α μ β = riemann4 g_loc q μ α μ β := by
      intro μ
      unfold riemann4
      rw [pderivE4_eq_of_eventuallyEq μ (hev_Γ μ β α),
          pderivE4_eq_of_eventuallyEq β (hev_Γ μ μ α)]
      have hΓ_q : ∀ ρ c d : Fin 4,
          christoffel4 (dev.pullbackMetric Φ) q ρ c d = christoffel4 g_loc q ρ c d :=
        fun ρ c d => (hev_Γ ρ c d).self_of_nhds
      simp_rw [hΓ_q]
    unfold ricci4
    simp_rw [hR_eq]
    exact hvac_loc.ricci_eq_zero q hqV α β

/-- Composition law for `dev.pullbackMetric` along any coordinate map `Ψ` differentiable at `q`
mapping `q` into an open chart domain `U ⊆ e.target` where `Φ` agrees with `e.symm`. -/
lemma pullbackMetric_comp_of_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y)
    {Ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hΨq : Ψ q ∈ U) (hΨ_diff : DifferentiableAt ℝ Ψ q) :
    dev.pullbackMetric (Φ ∘ Ψ) q = pullbackSym2Field4 (dev.pullbackMetric Φ) Ψ q := by
  let p := Ψ q
  let e₀ := Classical.choose (dev.atlas.covers (Φ p))
  have he₀ : e₀ ∈ dev.atlas.charts := (Classical.choose_spec (dev.atlas.covers (Φ p))).1
  have hΦp₀ : Φ p ∈ e₀.source := (Classical.choose_spec (dev.atlas.covers (Φ p))).2
  have hp_t : p ∈ e.target := hU_sub hΨq
  have hΦp_eq : Φ p = e.symm p := hΦ p hΨq
  have hcont_symm : ContinuousAt e.symm p :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hp_t)
  have hev_Φ : Φ =ᶠ[nhds p] e.symm := by
    filter_upwards [hU.mem_nhds hΨq] with y hy using hΦ y hy
  have hmem_nhds₀ : e.symm ⁻¹' e₀.source ∩ e.target ∈ nhds p :=
    Filter.inter_mem
      (hcont_symm.eventually (e₀.open_source.mem_nhds (hΦp_eq ▸ hΦp₀)))
      (e.open_target.mem_nhds hp_t)
  have hdiff_e₀_symm : DifferentiableAt ℝ (e₀ ∘ e.symm) p :=
    ((he.contDiff_to_atlas e₀ he₀).contDiffAt hmem_nhds₀).differentiableAt (by simp)
  have hev_e₀Φ : (e₀ ∘ Φ) =ᶠ[nhds p] (e₀ ∘ e.symm) :=
    hev_Φ.mono fun y hy => by simp [hy]
  have hdiff_e₀Φ : DifferentiableAt ℝ (e₀ ∘ Φ) p :=
    hdiff_e₀_symm.congr_of_eventuallyEq hev_e₀Φ
  change pullbackSym2Field4 (dev.gChart e₀) ((e₀ ∘ Φ) ∘ Ψ) q =
    pullbackSym2Field4 (dev.pullbackMetric Φ) Ψ q
  rw [← pullbackSym2Field4_comp (dev.gChart e₀) hdiff_e₀Φ hΨ_diff]
  rfl

/-- Composition law for `dev.pullbackTimePairing` along any coordinate map `Ψ` differentiable at
`q` mapping `q` into an open chart domain `U ⊆ e.target` where `Φ` agrees with `e.symm`. -/
lemma pullbackTimePairing_comp_of_compatible {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {e : OpenPartialHomeomorph M SpacetimePt4}
    (he : IsCompatibleOrientedChart4 dev.atlas e)
    {U : Set SpacetimePt4} (hU : IsOpen U) (hU_sub : U ⊆ e.target)
    {Φ : SpacetimePt4 → M} (hΦ : ∀ y ∈ U, Φ y = e.symm y)
    {Ψ : SpacetimePt4 → SpacetimePt4} {q : SpacetimePt4}
    (hΨq : Ψ q ∈ U) (hΨ_diff : DifferentiableAt ℝ Ψ q) (V : Fin 4 → ℝ) :
    dev.pullbackTimePairing (Φ ∘ Ψ) q V =
      dev.pullbackTimePairing Φ (Ψ q) ((jacMatrix4 Ψ q).mulVec V) := by
  let p := Ψ q
  let e₀ := Classical.choose (dev.atlas.covers (Φ p))
  have he₀ : e₀ ∈ dev.atlas.charts := (Classical.choose_spec (dev.atlas.covers (Φ p))).1
  have hΦp₀ : Φ p ∈ e₀.source := (Classical.choose_spec (dev.atlas.covers (Φ p))).2
  have hp_t : p ∈ e.target := hU_sub hΨq
  have hΦp_eq : Φ p = e.symm p := hΦ p hΨq
  have hcont_symm : ContinuousAt e.symm p :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hp_t)
  have hev_Φ : Φ =ᶠ[nhds p] e.symm := by
    filter_upwards [hU.mem_nhds hΨq] with y hy using hΦ y hy
  have hmem_nhds₀ : e.symm ⁻¹' e₀.source ∩ e.target ∈ nhds p :=
    Filter.inter_mem
      (hcont_symm.eventually (e₀.open_source.mem_nhds (hΦp_eq ▸ hΦp₀)))
      (e.open_target.mem_nhds hp_t)
  have hdiff_e₀_symm : DifferentiableAt ℝ (e₀ ∘ e.symm) p :=
    ((he.contDiff_to_atlas e₀ he₀).contDiffAt hmem_nhds₀).differentiableAt (by simp)
  have hev_e₀Φ : (e₀ ∘ Φ) =ᶠ[nhds p] (e₀ ∘ e.symm) :=
    hev_Φ.mono fun y hy => by simp [hy]
  have hdiff_e₀Φ : DifferentiableAt ℝ (e₀ ∘ Φ) p :=
    hdiff_e₀_symm.congr_of_eventuallyEq hev_e₀Φ
  have hchain : ∀ μ α : Fin 4,
      pderivE4 α (fun y => e₀ (Φ (Ψ y)) μ) q =
        ∑ β : Fin 4, pderivE4 β (fun z => e₀ (Φ z) μ) p * jacMatrix4 Ψ q β α := by
    intro μ α
    have hc : DifferentiableAt ℝ (fun z => e₀ (Φ z) μ) p :=
      (differentiableAt_spacetimePt4_iff.mp hdiff_e₀Φ) μ
    exact pderivE4_comp_eq hc hΨ_diff α
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
    dev.gChart e₀ (e₀ (Φ p)) μ ν *
      (∑ α : Fin 4, pderivE4 α (fun y => e₀ (Φ (Ψ y)) μ) q * V α) *
      dev.timeVec e₀ (e₀ (Φ p)) ν) =
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      dev.gChart e₀ (e₀ (Φ p)) μ ν *
        (∑ β : Fin 4, pderivE4 β (fun z => e₀ (Φ z) μ) p * ((jacMatrix4 Ψ q).mulVec V β)) *
        dev.timeVec e₀ (e₀ (Φ p)) ν)
  simp_rw [hchain]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-! ### 3. Observer deformation diffeomorphism invariance and slice-preserving spatial rescaling -/

/-- Schur complement determinant identity `(g4 p).det = - admLapseSq4 g4 p * (admSpatialBlock4 g4 p).det`
whenever `g4 p` is symmetric and `admSpatialBlock4 g4 p` has invertible determinant. -/
lemma det_g4_eq_neg_admLapseSq_mul_det_spatial (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hdet_h : IsUnit (admSpatialBlock4 g4 p).det) :
    (g4 p).det = - admLapseSq4 g4 p * (admSpatialBlock4 g4 p).det := by
  let β : Fin 3 → ℝ := fun i => admShiftVec4 g4 p i
  let h : Matrix (Fin 3) (Fin 3) ℝ := admSpatialBlock4 g4 p
  have hhβ : h.mulVec β = admTimeSpaceVec4 g4 p := by
    change h.mulVec (h⁻¹.mulVec (admTimeSpaceVec4 g4 p)) = admTimeSpaceVec4 g4 p
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv h hdet_h, Matrix.one_mulVec]
  let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν =>
    if hμ : μ = 0 then (if ν = 0 then 1 else 0)
    else if hν : ν = 0 then - β ⟨μ.val - 1, by omega⟩
    else if μ = ν then 1 else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hL00 : L 0 0 = 1 := rfl
    have hL01 : L 0 1 = 0 := rfl
    have hL02 : L 0 2 = 0 := rfl
    have hL03 : L 0 3 = 0 := rfl
    rw [hL00, hL01, hL02, hL03]
    have hsub : L.submatrix Fin.succ (0 : Fin 4).succAbove = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, L, Matrix.of_apply,
        Fin.succ_ne_zero, ↓reduceDIte, Fin.succ_inj, Matrix.one_apply]
    rw [hsub, Matrix.det_one]
    norm_num
  let B : Matrix (Fin 4) (Fin 4) ℝ := Lᵀ * g4 p * L
  have hB_det_eq : B.det = (g4 p).det := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
    ring
  have hg_sym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ := by
    intro μ ν
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq ν) μ
  have hg0i : ∀ i : Fin 3, g4 p 0 (spatialIdx4 i) = (h.mulVec β) i := by
    intro i; rw [hhβ]; rfl
  have hB00 : B 0 0 = - admLapseSq4 g4 p := by
    dsimp only [B, L, admLapseSq4, h, β]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    have h01 := hg0i 0
    have h02 := hg0i 1
    have h03 := hg0i 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h, β] at h01 h02 h03
    rw [hs0, hs1, hs2]
    have hg10 : g4 p (spatialIdx4 0) 0 = g4 p 0 (spatialIdx4 0) := hg_sym _ _
    have hg20 : g4 p (spatialIdx4 1) 0 = g4 p 0 (spatialIdx4 1) := hg_sym _ _
    have hg30 : g4 p (spatialIdx4 2) 0 = g4 p 0 (spatialIdx4 2) := hg_sym _ _
    rw [hg10, hg20, hg30, h01, h02, h03]
    dsimp only [admSpatialBlock4, Matrix.of_apply, spatialIdx4]
    norm_num
    ring
  have hB0j : ∀ j : Fin 3, B 0 j.succ = 0 := by
    intro j
    have h0j := hg0i j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, β] at h0j
    have hhj : ∀ k : Fin 3, h j k = g4 p (spatialIdx4 k) (spatialIdx4 j) := by
      intro k
      change g4 p (spatialIdx4 j) (spatialIdx4 k) = g4 p (spatialIdx4 k) (spatialIdx4 j)
      exact hg_sym _ _
    rw [hhj 0, hhj 1, hhj 2] at h0j
    change (∑ ν : Fin 4, (∑ μ : Fin 4, L μ 0 * g4 p μ ν) * L ν j.succ) = 0
    simp only [Fin.sum_univ_four, L, Matrix.of_apply, β]
    fin_cases j <;> {
      dsimp only [spatialIdx4] at h0j ⊢
      norm_num at h0j ⊢
      linarith
    }
  have hBsub : B.submatrix Fin.succ (0 : Fin 4).succAbove = h := by
    ext i j
    dsimp only [B, L, h, admSpatialBlock4]
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> {
      dsimp only [spatialIdx4]
      norm_num
    }
  rw [← hB_det_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [hB00, h1, h2, h3, hB0j 0, hB0j 1, hB0j 2, hBsub]
  dsimp only [h]
  norm_num

/-- Whenever `g4` is `C¹` Lorentzian on an open set `U`, `p ∈ U`, and `0 < (admSpatialBlock4 g4 p).det`,
`admLapseSq4 g4 p > 0`, `admLapse4 g4 p > 0`, and `admObserverVec4 g4` is differentiable at `p`. -/
lemma admLapse_pos_and_differentiableAt_admObserverVec4 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => g4 y α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {p : SpacetimePt4} (hp : p ∈ U)
    (hdet_pos : 0 < (admSpatialBlock4 g4 p).det) :
    0 < admLapseSq4 g4 p ∧
    0 < admLapse4 g4 p ∧
    ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => admObserverVec4 g4 y μ) p := by
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (1 : ℕ) (fun y => admSpatialBlock4 g4 y i j) U :=
    fun i j => hg4 (spatialIdx4 i) (spatialIdx4 j)
  have hdet_h_cd : ContDiffOn ℝ (1 : ℕ) (fun y => (admSpatialBlock4 g4 y).det) U := by
    have hfn : (fun y => (admSpatialBlock4 g4 y).det) =
        fun y =>
          admSpatialBlock4 g4 y 0 0 * admSpatialBlock4 g4 y 1 1 * admSpatialBlock4 g4 y 2 2 -
          admSpatialBlock4 g4 y 0 0 * admSpatialBlock4 g4 y 1 2 * admSpatialBlock4 g4 y 2 1 -
          admSpatialBlock4 g4 y 0 1 * admSpatialBlock4 g4 y 1 0 * admSpatialBlock4 g4 y 2 2 +
          admSpatialBlock4 g4 y 0 1 * admSpatialBlock4 g4 y 1 2 * admSpatialBlock4 g4 y 2 0 +
          admSpatialBlock4 g4 y 0 2 * admSpatialBlock4 g4 y 1 0 * admSpatialBlock4 g4 y 2 1 -
          admSpatialBlock4 g4 y 0 2 * admSpatialBlock4 g4 y 1 1 * admSpatialBlock4 g4 y 2 0 := by
      ext y; exact Matrix.det_fin_three (admSpatialBlock4 g4 y)
    rw [hfn]
    exact (((((((hh_cd 0 0).mul (hh_cd 1 1)).mul (hh_cd 2 2)).sub
      (((hh_cd 0 0).mul (hh_cd 1 2)).mul (hh_cd 2 1))).sub
      (((hh_cd 0 1).mul (hh_cd 1 0)).mul (hh_cd 2 2))).add
      (((hh_cd 0 1).mul (hh_cd 1 2)).mul (hh_cd 2 0))).add
      (((hh_cd 0 2).mul (hh_cd 1 0)).mul (hh_cd 2 1))).sub
      (((hh_cd 0 2).mul (hh_cd 1 1)).mul (hh_cd 2 0))
  have hdet_h_diff : DifferentiableAt ℝ (fun y => (admSpatialBlock4 g4 y).det) p :=
    differentiableAt_of_contDiffOn hU (le_refl 1) hdet_h_cd hp
  have hh_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => admSpatialBlock4 g4 y i j) p :=
    fun i j => differentiableAt_of_contDiffOn hU (le_refl 1) (hh_cd i j) hp
  have hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g4 y α β) p :=
    fun α β => differentiableAt_of_contDiffOn hU (le_refl 1) (hg4 α β) hp
  have hsq_pos : 0 < admLapseSq4 g4 p := by
    have hschur := det_g4_eq_neg_admLapseSq_mul_det_spatial g4 p (hlor.symm p hp)
      (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    have hg_neg : (g4 p).det < 0 := hlor.det_neg p hp
    nlinarith
  have hn_pos : 0 < admLapse4 g4 p := Real.sqrt_pos.mpr hsq_pos
  have hadj_diff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y => (admSpatialBlock4 g4 y).adjugate i j) p := by
    intro i j
    have hadj_eq : (fun y => (admSpatialBlock4 g4 y).adjugate i j) =
        fun y => ((admSpatialBlock4 g4 y).updateRow j (Pi.single i 1)).det := by
      ext y; rw [Matrix.adjugate_apply]
    rw [hadj_eq]
    have hent : ∀ a b : Fin 3,
        DifferentiableAt ℝ
          (fun y => (admSpatialBlock4 g4 y).updateRow j (Pi.single i 1) a b) p := by
      intro a b
      by_cases ha : a = j
      · subst ha
        have : (fun y => (admSpatialBlock4 g4 y).updateRow a (Pi.single i 1) a b) =
            fun _ => (Pi.single i (1 : ℝ) : Fin 3 → ℝ) b := by
          ext y; simp [Matrix.updateRow_self]
        rw [this]; exact differentiableAt_const _
      · have : (fun y => (admSpatialBlock4 g4 y).updateRow j (Pi.single i 1) a b) =
            fun y => admSpatialBlock4 g4 y a b := by
          ext y; simp [Matrix.updateRow_ne ha]
        rw [this]; exact hh_diff a b
    have hfn3 :
        (fun y => ((admSpatialBlock4 g4 y).updateRow j (Pi.single i 1)).det) =
        fun y =>
          let M := (admSpatialBlock4 g4 y).updateRow j (Pi.single i 1)
          M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
            M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 := by
      ext y; exact Matrix.det_fin_three _
    rw [hfn3]
    exact (((((((hent 0 0).fun_mul (hent 1 1)).fun_mul (hent 2 2)).fun_sub
      (((hent 0 0).fun_mul (hent 1 2)).fun_mul (hent 2 1))).fun_sub
      (((hent 0 1).fun_mul (hent 1 0)).fun_mul (hent 2 2))).fun_add
      (((hent 0 1).fun_mul (hent 1 2)).fun_mul (hent 2 0))).fun_add
      (((hent 0 2).fun_mul (hent 1 0)).fun_mul (hent 2 1))).fun_sub
      (((hent 0 2).fun_mul (hent 1 1)).fun_mul (hent 2 0))
  have hhinv_diff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y => (admSpatialBlock4 g4 y)⁻¹ i j) p := by
    intro i j
    have hfn : (fun y => (admSpatialBlock4 g4 y)⁻¹ i j) =
        fun y => ((admSpatialBlock4 g4 y).det)⁻¹ * (admSpatialBlock4 g4 y).adjugate i j := by
      ext y
      have h1 : (admSpatialBlock4 g4 y)⁻¹ =
          ((admSpatialBlock4 g4 y).det)⁻¹ • (admSpatialBlock4 g4 y).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h1 i) j
    rw [hfn]
    exact (hdet_h_diff.inv hdet_pos.ne').fun_mul (hadj_diff i j)
  have hshift_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => admShiftVec4 g4 y i) p := by
    intro i
    have hfn : (fun y => admShiftVec4 g4 y i) =
        fun y => ∑ j : Fin 3, (admSpatialBlock4 g4 y)⁻¹ i j * g4 y 0 (spatialIdx4 j) := by
      ext y; rfl
    rw [hfn]
    exact DifferentiableAt.fun_sum fun j _ => (hhinv_diff i j).fun_mul (hg_diff 0 (spatialIdx4 j))
  have hsq_diff : DifferentiableAt ℝ (admLapseSq4 g4) p := by
    have hfn : admLapseSq4 g4 =
        fun y =>
          (∑ i : Fin 3, admShiftVec4 g4 y i *
            (∑ j : Fin 3, admSpatialBlock4 g4 y i j * admShiftVec4 g4 y j)) -
          g4 y 0 0 := by
      ext y; rfl
    rw [hfn]
    exact (DifferentiableAt.fun_sum fun i _ =>
      (hshift_diff i).fun_mul (DifferentiableAt.fun_sum fun j _ =>
        (hh_diff i j).fun_mul (hshift_diff j))).fun_sub (hg_diff 0 0)
  have hn_diff : DifferentiableAt ℝ (admLapse4 g4) p :=
    hsq_diff.sqrt hsq_pos.ne'
  refine ⟨hsq_pos, hn_pos, fun μ => ?_⟩
  by_cases hμ : μ = 0
  · subst hμ
    have hfn : (fun y => admObserverVec4 g4 y 0) = fun y => (admLapse4 g4 y)⁻¹ := by
      ext y; simp [admObserverVec4]
    rw [hfn]
    exact hn_diff.inv hn_pos.ne'
  · let i : Fin 3 := ⟨μ.val - 1, by omega⟩
    have hfn : (fun y => admObserverVec4 g4 y μ) =
        fun y => -(admLapse4 g4 y)⁻¹ * admShiftVec4 g4 y i := by
      ext y; simp [admObserverVec4, hμ, i]
    rw [hfn]
    exact (hn_diff.inv hn_pos.ne').neg.fun_mul (hshift_diff i)

/-- **Diffeomorphism Invariance of `observerDeformationNormSq4`** under any `C²` diffeomorphism
`ψ` pushing `admObserverVec4 (pullbackSym2Field4 g4 ψ)` forward to `admObserverVec4 g4 ∘ ψ` on a
neighborhood of `q`. -/
lemma observerDeformationNormSq4_pullback_eq_of_observer_pushforward
    {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun y => ψ y μ) U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {q : SpacetimePt4} (hq : q ∈ U')
    (hT_diff : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun p => admObserverVec4 g4 p ρ) (ψ q))
    (hT'_diff : ∀ d : Fin 4,
      DifferentiableAt ℝ (fun y => admObserverVec4 (pullbackSym2Field4 g4 ψ) y d) q)
    (hpush : ∀ᶠ y in nhds q, ∀ ρ : Fin 4,
      admObserverVec4 g4 (ψ y) ρ =
        ∑ d : Fin 4, jacMatrix4 ψ y ρ d * admObserverVec4 (pullbackSym2Field4 g4 ψ) y d) :
    observerDeformationNormSq4 (pullbackSym2Field4 g4 ψ) q =
      observerDeformationNormSq4 g4 (ψ q) := by
  let g' := pullbackSym2Field4 g4 ψ
  let p := ψ q
  have hlor' : IsLorentzianMetric4 g' U' := isLorentzianMetric4_pullback hlor hmaps hJ_unit
  let J := jacMatrix4 ψ q
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (hJ_unit q hq)
  have hJinvJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (hJ_unit q hq)
  have hpush_q : ∀ ρ : Fin 4, admObserverVec4 g4 p ρ = ∑ d : Fin 4, J ρ d * admObserverVec4 g' q d :=
    hpush.self_of_nhds
  have hT'_eq : ∀ a : Fin 4, admObserverVec4 g' q a = ∑ α : Fin 4, J⁻¹ a α * admObserverVec4 g4 p α := by
    intro a
    have h1 : (J⁻¹.mulVec (J.mulVec (admObserverVec4 g' q))) a = admObserverVec4 g' q a := by
      rw [Matrix.mulVec_mulVec, hJinvJ, Matrix.one_mulVec]
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hpush_q α]
  have hcov'_eq : ∀ d : Fin 4,
      admObserverCovec4 g' q d = ∑ ρ : Fin 4, J ρ d * admObserverCovec4 g4 p ρ := by
    intro d
    unfold admObserverCovec4
    dsimp only [g', pullbackSym2Field4]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    trans (∑ ρ : Fin 4, J ρ d *
        (∑ σ : Fin 4, g4 p ρ σ * (∑ e : Fin 4, J σ e * admObserverVec4 g' q e)))
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun e _ => by ring
    · simp_rw [← hpush_q]
  have hG'_eq : ∀ d e : Fin 4,
      observerRiemannianMetric4 g' q d e =
        ∑ ρ : Fin 4, ∑ σ : Fin 4, J ρ d * J σ e * observerRiemannianMetric4 g4 p ρ σ := by
    intro d e
    change g' q d e + 2 * admObserverCovec4 g' q d * admObserverCovec4 g' q e =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        J ρ d * J σ e * (g4 p ρ σ + 2 * admObserverCovec4 g4 p ρ * admObserverCovec4 g4 p σ)
    have hg'_de : g' q d e = ∑ ρ : Fin 4, ∑ σ : Fin 4, g4 p ρ σ * J ρ d * J σ e := rfl
    rw [hg'_de, hcov'_eq d, hcov'_eq e]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    · rw [mul_assoc 2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
  have hginv'_mat : (g' q)⁻¹ = J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ := by
    have hg'_det : IsUnit (g' q).det :=
      isUnit_iff_ne_zero.mpr (hlor'.det_neg q hq).ne
    obtain ⟨hgp_mul, _, _⟩ := g4_mul_inv_of_lorentzian hlor (hmaps hq)
    have hmul : (g' q) * (J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ) = 1 := by
      have hg'mat : g' q = Jᵀ * g4 p * J := pullbackSym2Field4_eq_matrix_mul g4 ψ q
      have hJt_inv : Jᵀ * (J⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hJinvJ, Matrix.transpose_one]
      rw [hg'mat]
      have hstep1 : (Jᵀ * g4 p * J) * (J⁻¹ * (g4 p)⁻¹) = Jᵀ := by
        rw [Matrix.mul_assoc (Jᵀ * g4 p) J (J⁻¹ * (g4 p)⁻¹),
            ← Matrix.mul_assoc J J⁻¹ (g4 p)⁻¹, hJJinv, Matrix.one_mul,
            Matrix.mul_assoc Jᵀ (g4 p) (g4 p)⁻¹, hgp_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc (Jᵀ * g4 p * J) (J⁻¹ * (g4 p)⁻¹) (J⁻¹)ᵀ, hstep1, hJt_inv]
    calc (g' q)⁻¹
        = (g' q)⁻¹ * ((g' q) * (J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = ((g' q)⁻¹ * (g' q)) * (J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ) :=
          (Matrix.mul_assoc (g' q)⁻¹ (g' q) (J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ)).symm
      _ = J⁻¹ * (g4 p)⁻¹ * (J⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hg'_det, Matrix.one_mul]
  have hGinv'_eq : ∀ a b : Fin 4,
      observerRiemannianInv4 g' q a b =
        ∑ α : Fin 4, ∑ β : Fin 4, J⁻¹ a α * J⁻¹ b β * observerRiemannianInv4 g4 p α β := by
    intro a b
    change (g' q)⁻¹ a b + 2 * admObserverVec4 g' q a * admObserverVec4 g' q b =
      ∑ α : Fin 4, ∑ β : Fin 4,
        J⁻¹ a α * J⁻¹ b β * ((g4 p)⁻¹ α β + 2 * admObserverVec4 g4 p α * admObserverVec4 g4 p β)
    have hginv_ab : (g' q)⁻¹ a b = ∑ α : Fin 4, ∑ β : Fin 4, J⁻¹ a α * J⁻¹ b β * (g4 p)⁻¹ α β := by
      have hconj : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ),
          (A * B * Aᵀ) a b = ∑ α : Fin 4, ∑ β : Fin 4, A a α * A b β * B α β := by
        intro A B
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      rw [hginv'_mat]
      exact hconj J⁻¹ (g4 p)⁻¹
    rw [hginv_ab, hT'_eq a, hT'_eq b]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [mul_assoc 2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcov_nat : ∀ a ρ : Fin 4,
      (∑ d : Fin 4, J ρ d * covDerivVec4 g' (admObserverVec4 g') q a d) =
      (∑ lam : Fin 4, J lam a * covDerivVec4 g4 (admObserverVec4 g4) p lam ρ) :=
    covDerivVec4_pullback_eq hU hU' hg4 hlor hψ hmaps hJ_unit hq hT_diff hT'_diff hpush
  have hbilin : ∀ (M : Fin 4 → Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ) (A B : Fin 4 → ℝ),
      (∑ x : Fin 4, ∑ y : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, M μ x * M ν y * G μ ν) * A x * B y) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        G μ ν * (∑ x : Fin 4, M μ x * A x) * (∑ y : Fin 4, M ν y * B y) := by
    intro M G A B
    have hxy : ∀ x y : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, M μ x * M ν y * G μ ν) * A x * B y =
          ∑ μ : Fin 4, ∑ ν : Fin 4, G μ ν * (M μ x * A x) * (M ν y * B y) := by
      intro x y
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hxy]
    trans (∑ x : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ y : Fin 4,
        G μ ν * (M μ x * A x) * (M ν y * B y))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
  let F : Fin 4 → Fin 4 → ℝ := fun a ρ =>
    ∑ lam : Fin 4, J lam a * covDerivVec4 g4 (admObserverVec4 g4) p lam ρ
  have hinner_de : ∀ a b : Fin 4,
      (∑ d : Fin 4, ∑ e : Fin 4,
        observerRiemannianMetric4 g' q d e *
          covDerivVec4 g' (admObserverVec4 g') q a d *
          covDerivVec4 g' (admObserverVec4 g') q b e) =
      (∑ ρ : Fin 4, ∑ σ : Fin 4,
        observerRiemannianMetric4 g4 p ρ σ * F a ρ * F b σ) := by
    intro a b
    simp_rw [hG'_eq]
    rw [hbilin (fun ρ d => J ρ d) (fun ρ σ => observerRiemannianMetric4 g4 p ρ σ)
      (fun d => covDerivVec4 g' (admObserverVec4 g') q a d)
      (fun e => covDerivVec4 g' (admObserverVec4 g') q b e)]
    simp_rw [hcov_nat]
    rfl
  have hF_inv : ∀ α ρ : Fin 4,
      (∑ a : Fin 4, J⁻¹ a α * F a ρ) = covDerivVec4 g4 (admObserverVec4 g4) p α ρ := by
    intro α ρ
    have hJJinv_pt : ∀ lam : Fin 4,
        (∑ a : Fin 4, J lam a * J⁻¹ a α) = if lam = α then 1 else 0 := by
      intro lam
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hJJinv lam) α
    dsimp only [F]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ lam : Fin 4, (∑ a : Fin 4, J lam a * J⁻¹ a α) *
        covDerivVec4 g4 (admObserverVec4 g4) p lam ρ)
    · refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp_rw [hJJinv_pt]
      simp
  unfold observerDeformationNormSq4
  have hgroup :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4,
        observerRiemannianInv4 g' q a b * observerRiemannianMetric4 g' q d e *
          covDerivVec4 g' (admObserverVec4 g') q a d *
          covDerivVec4 g' (admObserverVec4 g') q b e) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        observerRiemannianInv4 g' q a b *
          (∑ d : Fin 4, ∑ e : Fin 4,
            observerRiemannianMetric4 g' q d e *
              covDerivVec4 g' (admObserverVec4 g') q a d *
              covDerivVec4 g' (admObserverVec4 g') q b e)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  rw [hgroup]
  simp_rw [hinner_de]
  trans (∑ ρ : Fin 4, ∑ σ : Fin 4,
      observerRiemannianMetric4 g4 p ρ σ *
        (∑ a : Fin 4, ∑ b : Fin 4,
          observerRiemannianInv4 g' q a b * F a ρ * F b σ))
  · simp_rw [Finset.mul_sum]
    trans (∑ a : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
        observerRiemannianInv4 g' q a b *
          (observerRiemannianMetric4 g4 p ρ σ * F a ρ * F b σ))
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · have hinner_ab : ∀ ρ σ : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4,
          observerRiemannianInv4 g' q a b * F a ρ * F b σ) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          observerRiemannianInv4 g4 p α β *
            covDerivVec4 g4 (admObserverVec4 g4) p α ρ *
            covDerivVec4 g4 (admObserverVec4 g4) p β σ := by
      intro ρ σ
      simp_rw [hGinv'_eq]
      rw [hbilin (fun α a => J⁻¹ a α) (fun α β => observerRiemannianInv4 g4 p α β)
        (fun a => F a ρ) (fun b => F b σ)]
      simp_rw [hF_inv]
    simp_rw [hinner_ab, Finset.mul_sum]
    trans (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4,
        observerRiemannianMetric4 g4 p ρ σ *
          (observerRiemannianInv4 g4 p α β *
            covDerivVec4 g4 (admObserverVec4 g4) p α ρ *
            covDerivVec4 g4 (admObserverVec4 g4) p β σ))
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

/-- Slice-preserving spatial rescaling `Ψ_α(t, x) = (t, α(-t) • x)` on `SpacetimePt4`. -/
def spatialRescale4 (α : ℝ → ℝ) (q : SpacetimePt4) : SpacetimePt4 :=
  mkSpacetimePt4 (q 0) (α (-q 0) • spatialPart4 q)

@[simp]
lemma spatialRescale4_zero (α : ℝ → ℝ) (q : SpacetimePt4) :
    spatialRescale4 α q 0 = q 0 := rfl

@[simp]
lemma spatialPart4_spatialRescale4 (α : ℝ → ℝ) (q : SpacetimePt4) :
    spatialPart4 (spatialRescale4 α q) = α (-q 0) • spatialPart4 q := by
  unfold spatialRescale4
  exact spatialPart4_mkSpacetimePt4 (q 0) (α (-q 0) • spatialPart4 q)

@[simp]
lemma spatialRescale4_spatialIdx4 (α : ℝ → ℝ) (q : SpacetimePt4) (i : Fin 3) :
    spatialRescale4 α q (spatialIdx4 i) = α (-q 0) * q (spatialIdx4 i) := by
  change spatialPart4 (spatialRescale4 α q) i = _
  rw [spatialPart4_spatialRescale4]
  rfl

lemma spatialRescale4_comp (α₁ α₂ : ℝ → ℝ) (q : SpacetimePt4) :
    spatialRescale4 α₁ (spatialRescale4 α₂ q) =
      spatialRescale4 (fun τ => α₁ τ * α₂ τ) q := by
  unfold spatialRescale4
  simp [smul_smul]

lemma spatialRescale4_inv_comp {α : ℝ → ℝ} {q : SpacetimePt4} (hα : α (-q 0) ≠ 0) :
    spatialRescale4 (fun τ => (α τ)⁻¹) (spatialRescale4 α q) = q := by
  rw [spatialRescale4_comp]
  unfold spatialRescale4
  simp [inv_mul_cancel₀ hα]

lemma differentiableAt_spatialRescale4 {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα : DifferentiableAt ℝ α (-q 0)) :
    DifferentiableAt ℝ (spatialRescale4 α) q := by
  refine differentiableAt_spacetimePt4_iff.mpr fun μ => ?_
  by_cases hμ : μ = 0
  · subst hμ
    exact (coordCLM4 0).differentiableAt
  · let i : Fin 3 := ⟨μ.val - 1, by omega⟩
    have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
    rw [hμi]
    have hfn : (fun y => spatialRescale4 α y (spatialIdx4 i)) =
        fun y => α (-y 0) * y (spatialIdx4 i) := by
      ext y; exact spatialRescale4_spatialIdx4 α y i
    rw [hfn]
    have hneg0 : DifferentiableAt ℝ (fun y : SpacetimePt4 => -y 0) q :=
      (coordCLM4 0).differentiableAt.neg
    exact (hα.comp q hneg0).fun_mul (coordCLM4 (spatialIdx4 i)).differentiableAt

lemma contDiffOn_spatialRescale4 {n : WithTop ℕ∞} {α : ℝ → ℝ} {I : Set ℝ}
    {U' : Set SpacetimePt4} (hα : ContDiffOn ℝ n α I)
    (hmaps : MapsTo (fun q : SpacetimePt4 => -q 0) U' I) :
    ∀ μ : Fin 4, ContDiffOn ℝ n (fun q => spatialRescale4 α q μ) U' := by
  have hneg0 : ContDiffOn ℝ n (fun q : SpacetimePt4 => -q 0) U' :=
    (coordCLM4 0).contDiff.neg.contDiffOn
  intro μ
  by_cases hμ : μ = 0
  · subst hμ
    exact (coordCLM4 0).contDiff.contDiffOn
  · let i : Fin 3 := ⟨μ.val - 1, by omega⟩
    have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
    rw [hμi]
    have hfn : (fun q => spatialRescale4 α q (spatialIdx4 i)) =
        fun q => α (-q 0) * q (spatialIdx4 i) := by
      ext q; exact spatialRescale4_spatialIdx4 α q i
    rw [hfn]
    exact (hα.comp hneg0 hmaps).mul (coordCLM4 (spatialIdx4 i)).contDiff.contDiffOn

/-- Explicit Jacobian entries of `spatialRescale4 α` at `q`:
* `J^0_0 = 1`, `J^0_{j+1} = 0`,
* `J^{i+1}_0 = - deriv α (-q 0) * q (spatialIdx4 i)`,
* `J^{i+1}_{j+1} = if i = j then α (-q 0) else 0`. -/
lemma jacMatrix4_spatialRescale4 {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα : DifferentiableAt ℝ α (-q 0)) :
    jacMatrix4 (spatialRescale4 α) q 0 0 = 1 ∧
    (∀ j : Fin 3, jacMatrix4 (spatialRescale4 α) q 0 (spatialIdx4 j) = 0) ∧
    (∀ i : Fin 3,
      jacMatrix4 (spatialRescale4 α) q (spatialIdx4 i) 0 =
        - deriv α (-q 0) * q (spatialIdx4 i)) ∧
    (∀ i j : Fin 3,
      jacMatrix4 (spatialRescale4 α) q (spatialIdx4 i) (spatialIdx4 j) =
        if i = j then α (-q 0) else 0) := by
  have hp_neg0 : ∀ a : Fin 4,
      pderivE4 a (fun y : SpacetimePt4 => α (-y 0)) q =
        if a = 0 then - deriv α (-q 0) else 0 := by
    intro a
    have h1 : HasFDerivAt (fun y : SpacetimePt4 => -y 0) (-(coordCLM4 0)) q :=
      (coordCLM4 0).hasFDerivAt.neg
    have h2 := hα.hasDerivAt.comp_hasFDerivAt q h1
    unfold pderivE4
    change fderiv ℝ (α ∘ fun y : SpacetimePt4 => -y 0) q (basisE4 a) = _
    rw [h2.fderiv]
    change deriv α (-q 0) * (-(basisE4 a 0)) = _
    rw [basisE4_apply]
    by_cases ha : a = 0
    · subst ha; simp
    · have h0a : (0 : Fin 4) ≠ a := fun h => ha h.symm
      simp [ha, h0a]
  have hdiff_α0 : DifferentiableAt ℝ (fun y : SpacetimePt4 => α (-y 0)) q :=
    hα.comp q (coordCLM4 0).differentiableAt.neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · change pderivE4 0 (fun y : SpacetimePt4 => y 0) q = 1
    rw [pderivE4_coord_self]; simp
  · intro j
    change pderivE4 (spatialIdx4 j) (fun y : SpacetimePt4 => y 0) q = 0
    rw [pderivE4_coord_self]
    have hne : (0 : Fin 4) ≠ spatialIdx4 j := (spatialIdx4_ne_zero j).symm
    simp [hne]
  · intro i
    change pderivE4 0 (fun y : SpacetimePt4 => spatialRescale4 α y (spatialIdx4 i)) q = _
    have hfn : (fun y : SpacetimePt4 => spatialRescale4 α y (spatialIdx4 i)) =
        fun y => α (-y 0) * y (spatialIdx4 i) := by
      ext y; exact spatialRescale4_spatialIdx4 α y i
    have hdiff_i : DifferentiableAt ℝ (fun y : SpacetimePt4 => y (spatialIdx4 i)) q :=
      (coordCLM4 (spatialIdx4 i)).differentiableAt
    rw [hfn, pderivE4_mul hdiff_α0 hdiff_i 0, hp_neg0 0, pderivE4_coord_self]
    simp [spatialIdx4_ne_zero i]
  · intro i j
    change pderivE4 (spatialIdx4 j)
      (fun y : SpacetimePt4 => spatialRescale4 α y (spatialIdx4 i)) q = _
    have hfn : (fun y : SpacetimePt4 => spatialRescale4 α y (spatialIdx4 i)) =
        fun y => α (-y 0) * y (spatialIdx4 i) := by
      ext y; exact spatialRescale4_spatialIdx4 α y i
    have hdiff_i : DifferentiableAt ℝ (fun y : SpacetimePt4 => y (spatialIdx4 i)) q :=
      (coordCLM4 (spatialIdx4 i)).differentiableAt
    rw [hfn, pderivE4_mul hdiff_α0 hdiff_i (spatialIdx4 j),
      hp_neg0 (spatialIdx4 j), pderivE4_coord_self]
    have h_inj : (spatialIdx4 i = spatialIdx4 j) ↔ (i = j) := by
      constructor
      · intro h; ext; have := congrArg Fin.val h; dsimp [spatialIdx4] at this; omega
      · intro h; rw [h]
    simp [spatialIdx4_ne_zero j, h_inj]

/-- Jacobian determinant `(jacMatrix4 (spatialRescale4 α) q).det = (α (-q 0)) ^ 3`. -/
lemma jacMatrix4_spatialRescale4_det {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα : DifferentiableAt ℝ α (-q 0)) :
    (jacMatrix4 (spatialRescale4 α) q).det = (α (-q 0)) ^ 3 := by
  obtain ⟨h00, h0j, _, hij⟩ := jacMatrix4_spatialRescale4 hα
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
  rw [h00, hs1, hs2, hs3, h0j 0, h0j 1, h0j 2]
  have hsub :
      (jacMatrix4 (spatialRescale4 α) q).submatrix Fin.succ (0 : Fin 4).succAbove =
        α (-q 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hfi : i.succ = spatialIdx4 i := rfl
    have hfj : j.succ = spatialIdx4 j := rfl
    rw [hfi, hfj, hij i j]
    split_ifs <;> ring
  rw [hsub, Matrix.det_smul, Matrix.det_one]
  simp

/-- **Exact ADM Transformation and Observer Pushforward under `spatialRescale4 α`**:
For `g' = pullbackSym2Field4 g4 (spatialRescale4 α)` and `p = spatialRescale4 α q` (`α(-q 0) > 0`):
* `admSpatialBlock4 g' q = (α (-q 0)) ^ 2 • admSpatialBlock4 g4 p`,
* `(admSpatialBlock4 g' q).PosDef`,
* `admShiftVec4 g' q = (α (-q 0))⁻¹ • (admShiftVec4 g4 p - deriv α (-q 0) • spatialPart4 q)`,
* `admLapseSq4 g' q = admLapseSq4 g4 p` and `admLapse4 g' q = admLapse4 g4 p`,
* if `0 < admLapse4 g4 p`, `(jacMatrix4 (spatialRescale4 α) q).mulVec (admObserverVec4 g' q) =
    admObserverVec4 g4 p`. -/
lemma adm_spatialRescale4_core (g4 : Sym2Field4) {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα_diff : DifferentiableAt ℝ α (-q 0)) (hα_pos : 0 < α (-q 0))
    (hsym : (g4 (spatialRescale4 α q)).IsSymm)
    (hh_det : 0 < (admSpatialBlock4 g4 (spatialRescale4 α q)).det) :
    let g' := pullbackSym2Field4 g4 (spatialRescale4 α)
    let p := spatialRescale4 α q
    admSpatialBlock4 g' q = (α (-q 0)) ^ 2 • admSpatialBlock4 g4 p ∧
    0 < (admSpatialBlock4 g' q).det ∧
    admShiftVec4 g' q =
      (α (-q 0))⁻¹ • (admShiftVec4 g4 p - deriv α (-q 0) • spatialPart4 q) ∧
    admLapseSq4 g' q = admLapseSq4 g4 p ∧
    admLapse4 g' q = admLapse4 g4 p ∧
    (0 < admLapse4 g4 p →
      (jacMatrix4 (spatialRescale4 α) q).mulVec (admObserverVec4 g' q) =
        admObserverVec4 g4 p) := by
  let g' := pullbackSym2Field4 g4 (spatialRescale4 α)
  let p := spatialRescale4 α q
  let a₀ := α (-q 0)
  let da₀ := deriv α (-q 0)
  have ha₀_ne : a₀ ≠ 0 := hα_pos.ne'
  have ha₀2_pos : 0 < a₀ ^ 2 := sq_pos_of_pos hα_pos
  obtain ⟨hJ00, hJ0j, hJi0, hJij⟩ := jacMatrix4_spatialRescale4 hα_diff
  have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have hg_sym : ∀ μ ν : Fin 4, g4 p μ ν = g4 p ν μ := by
    intro μ ν
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym.eq ν) μ
  have hh'_eq : admSpatialBlock4 g' q = a₀ ^ 2 • admSpatialBlock4 g4 p := by
    ext i j
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        g4 p μ ν * jacMatrix4 (spatialRescale4 α) q μ (spatialIdx4 i) *
          jacMatrix4 (spatialRescale4 α) q ν (spatialIdx4 j)) =
      a₀ ^ 2 * g4 p (spatialIdx4 i) (spatialIdx4 j)
    rw [Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    rw [hs1, hs2, hs3, hJ0j i, hJ0j j,
        hJij 0 i, hJij 1 i, hJij 2 i,
        hJij 0 j, hJij 1 j, hJij 2 j]
    fin_cases i <;> fin_cases j <;> {
      dsimp only [a₀]
      norm_num
      ring
    }
  have hh'_det : 0 < (admSpatialBlock4 g' q).det := by
    rw [hh'_eq, Matrix.det_smul]
    exact mul_pos (pow_pos ha₀2_pos _) hh_det
  have hdet_hp : IsUnit (admSpatialBlock4 g4 p).det :=
    isUnit_iff_ne_zero.mpr hh_det.ne'
  have hdet_h' : IsUnit (admSpatialBlock4 g' q).det :=
    isUnit_iff_ne_zero.mpr hh'_det.ne'
  have hh'inv_eq : (admSpatialBlock4 g' q)⁻¹ = (a₀ ^ 2)⁻¹ • (admSpatialBlock4 g4 p)⁻¹ := by
    have hmul : (admSpatialBlock4 g' q) * ((a₀ ^ 2)⁻¹ • (admSpatialBlock4 g4 p)⁻¹) = 1 := by
      rw [hh'_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          inv_mul_cancel₀ ha₀2_pos.ne', one_smul,
          Matrix.mul_nonsing_inv _ hdet_hp]
    calc (admSpatialBlock4 g' q)⁻¹
        = (admSpatialBlock4 g' q)⁻¹ *
            ((admSpatialBlock4 g' q) * ((a₀ ^ 2)⁻¹ • (admSpatialBlock4 g4 p)⁻¹)) := by
            rw [hmul, Matrix.mul_one]
      _ = ((admSpatialBlock4 g' q)⁻¹ * (admSpatialBlock4 g' q)) *
            ((a₀ ^ 2)⁻¹ • (admSpatialBlock4 g4 p)⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (a₀ ^ 2)⁻¹ • (admSpatialBlock4 g4 p)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdet_h', Matrix.one_mul]
  have hh_mul_β :
      (admSpatialBlock4 g4 p).mulVec (fun k => admShiftVec4 g4 p k) = admTimeSpaceVec4 g4 p := by
    change (admSpatialBlock4 g4 p).mulVec
      ((admSpatialBlock4 g4 p)⁻¹.mulVec (admTimeSpaceVec4 g4 p)) = admTimeSpaceVec4 g4 p
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_hp, Matrix.one_mulVec]
  have hts'_eq :
      admTimeSpaceVec4 g' q =
        a₀ • (admSpatialBlock4 g4 p).mulVec
          (fun k => admShiftVec4 g4 p k - da₀ * spatialPart4 q k) := by
    ext i
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        g4 p μ ν * jacMatrix4 (spatialRescale4 α) q μ 0 *
          jacMatrix4 (spatialRescale4 α) q ν (spatialIdx4 i)) =
      a₀ * ∑ k : Fin 3,
        g4 p (spatialIdx4 i) (spatialIdx4 k) * (admShiftVec4 g4 p k - da₀ * spatialPart4 q k)
    have hg0m : ∀ m : Fin 3,
        g4 p 0 (spatialIdx4 m) =
          ∑ k : Fin 3, g4 p (spatialIdx4 m) (spatialIdx4 k) * admShiftVec4 g4 p k := by
      intro m
      have h1 := congrFun hh_mul_β m
      simpa [admTimeSpaceVec4, admSpatialBlock4, Matrix.mulVec, dotProduct] using h1.symm
    obtain ⟨gp, hgp⟩ : ∃ gp : Fin 4 → Fin 4 → ℝ, gp = fun μ ν => g4 p μ ν := ⟨_, rfl⟩
    have hgp1 : ∀ μ ν : Fin 4, g4 p μ ν = gp μ ν :=
      fun μ ν => congrFun (congrFun hgp.symm μ) ν
    have hgp_sym : ∀ μ ν : Fin 4, gp μ ν = gp ν μ := by
      intro μ ν; rw [← hgp1, ← hgp1]; exact hg_sym μ ν
    rw [Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    rw [hs1, hs2, hs3, hJ00, hJ0j i,
        hJi0 0, hJi0 1, hJi0 2,
        hJij 0 i, hJij 1 i, hJij 2 i,
        hg0m 0, hg0m 1, hg0m 2]
    simp_rw [Fin.sum_univ_three, hgp1]
    rw [hgp_sym (spatialIdx4 1) (spatialIdx4 0),
        hgp_sym (spatialIdx4 2) (spatialIdx4 0),
        hgp_sym (spatialIdx4 2) (spatialIdx4 1)]
    fin_cases i <;> {
      dsimp only [spatialPart4_apply, spatialIdx4, a₀, da₀]
      norm_num
      try simp only [hgp_sym 2 1, hgp_sym 3 1, hgp_sym 3 2]
      ring
    }
  have hβ'_coord : ∀ k : Fin 3,
      admShiftVec4 g' q k = a₀⁻¹ * (admShiftVec4 g4 p k - da₀ * spatialPart4 q k) := by
    intro k
    have hvec :
        (fun j => admShiftVec4 g' q j) =
          (admSpatialBlock4 g' q)⁻¹.mulVec (admTimeSpaceVec4 g' q) := rfl
    have h1 := congrFun hvec k
    rw [hh'inv_eq, hts'_eq, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_hp, Matrix.one_mulVec] at h1
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    field_simp [ha₀_ne]
  have hβ'_eq :
      admShiftVec4 g' q = a₀⁻¹ • (admShiftVec4 g4 p - da₀ • spatialPart4 q) := by
    ext k
    change admShiftVec4 g' q k = a₀⁻¹ * (admShiftVec4 g4 p k - da₀ * spatialPart4 q k)
    exact hβ'_coord k
  have hg'_sym : (g' q).IsSymm := by
    rw [show g' q = (jacMatrix4 (spatialRescale4 α) q)ᵀ * g4 p * jacMatrix4 (spatialRescale4 α) q from
      pullbackSym2Field4_eq_matrix_mul g4 (spatialRescale4 α) q]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hsym.eq, Matrix.mul_assoc]
  have hdet_g' : (g' q).det = a₀ ^ 6 * (g4 p).det := by
    rw [show g' q = (jacMatrix4 (spatialRescale4 α) q)ᵀ * g4 p * jacMatrix4 (spatialRescale4 α) q from
          pullbackSym2Field4_eq_matrix_mul g4 (spatialRescale4 α) q,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        jacMatrix4_spatialRescale4_det hα_diff]
    dsimp only [a₀]; ring
  have hdet_h'_rel : (admSpatialBlock4 g' q).det = a₀ ^ 6 * (admSpatialBlock4 g4 p).det := by
    rw [hh'_eq, Matrix.det_smul]
    change ((a₀ ^ 2) ^ 3) * (admSpatialBlock4 g4 p).det = _
    ring
  have hsq'_eq : admLapseSq4 g' q = admLapseSq4 g4 p := by
    have hschur_p := det_g4_eq_neg_admLapseSq_mul_det_spatial g4 p hsym hdet_hp
    have hschur_q := det_g4_eq_neg_admLapseSq_mul_det_spatial g' q hg'_sym hdet_h'
    have hpos6 : 0 < a₀ ^ 6 * (admSpatialBlock4 g4 p).det :=
      mul_pos (pow_pos hα_pos 6) hh_det
    rw [hdet_g', hschur_p, hdet_h'_rel] at hschur_q
    nlinarith
  have hn'_eq : admLapse4 g' q = admLapse4 g4 p := by
    unfold admLapse4
    rw [hsq'_eq]
  have hT_push :
      0 < admLapse4 g4 p →
        (jacMatrix4 (spatialRescale4 α) q).mulVec (admObserverVec4 g' q) =
          admObserverVec4 g4 p := by
    intro hn_pos
    have hn_ne : admLapse4 g4 p ≠ 0 := hn_pos.ne'
    have hT'0 : admObserverVec4 g' q 0 = (admLapse4 g4 p)⁻¹ := by
      simp [admObserverVec4, hn'_eq]
    have hT'j : ∀ j : Fin 3,
        admObserverVec4 g' q (spatialIdx4 j) =
          -(admLapse4 g4 p)⁻¹ * (a₀⁻¹ * (admShiftVec4 g4 p j - da₀ * spatialPart4 q j)) := by
      intro j
      have hne : spatialIdx4 j ≠ 0 := spatialIdx4_ne_zero j
      have hj_idx : (⟨(spatialIdx4 j).val - 1, by omega⟩ : Fin 3) = j := by
        ext; simp [spatialIdx4]
      simp [admObserverVec4, hne, hn'_eq, hj_idx, hβ'_coord j]
    ext μ
    by_cases hμ : μ = 0
    · subst hμ
      change ∑ d : Fin 4, jacMatrix4 (spatialRescale4 α) q 0 d * admObserverVec4 g' q d =
        admObserverVec4 g4 p 0
      rw [Fin.sum_univ_four, hs1, hs2, hs3, hJ00, hJ0j 0, hJ0j 1, hJ0j 2, hT'0]
      simp [admObserverVec4]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      have hTp : admObserverVec4 g4 p (spatialIdx4 i) =
          -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p i := by
        have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
        have hi_idx : (⟨(spatialIdx4 i).val - 1, by omega⟩ : Fin 3) = i := by
          ext; simp [spatialIdx4]
        simp [admObserverVec4, hne, hi_idx]
      change ∑ d : Fin 4,
          jacMatrix4 (spatialRescale4 α) q (spatialIdx4 i) d * admObserverVec4 g' q d =
        admObserverVec4 g4 p (spatialIdx4 i)
      rw [Fin.sum_univ_four, hs1, hs2, hs3,
          hJi0 i, hJij i 0, hJij i 1, hJij i 2,
          hT'0, hT'j 0, hT'j 1, hT'j 2, hTp]
      fin_cases i <;> {
        dsimp only [spatialPart4_apply, spatialIdx4, a₀, da₀]
        norm_num
        field_simp [ha₀_ne, hn_ne]
        ring
      }
  exact ⟨hh'_eq, hh'_det, hβ'_eq, hsq'_eq, hn'_eq, hT_push⟩

theorem adm_spatialRescale4_pullback (g4 : Sym2Field4) {α : ℝ → ℝ} {q : SpacetimePt4}
    (hα_diff : DifferentiableAt ℝ α (-q 0)) (hα_pos : 0 < α (-q 0))
    (hsym : (g4 (spatialRescale4 α q)).IsSymm)
    (hh_pos : (admSpatialBlock4 g4 (spatialRescale4 α q)).PosDef) :
    let g' := pullbackSym2Field4 g4 (spatialRescale4 α)
    let p := spatialRescale4 α q
    admSpatialBlock4 g' q = (α (-q 0)) ^ 2 • admSpatialBlock4 g4 p ∧
    (admSpatialBlock4 g' q).PosDef ∧
    admShiftVec4 g' q =
      (α (-q 0))⁻¹ • (admShiftVec4 g4 p - deriv α (-q 0) • spatialPart4 q) ∧
    admLapseSq4 g' q = admLapseSq4 g4 p ∧
    admLapse4 g' q = admLapse4 g4 p ∧
    (0 < admLapse4 g4 p →
      (jacMatrix4 (spatialRescale4 α) q).mulVec (admObserverVec4 g' q) =
        admObserverVec4 g4 p) := by
  obtain ⟨hh'_eq, _, hβ'_eq, hsq'_eq, hn'_eq, hT_push⟩ :=
    adm_spatialRescale4_core g4 hα_diff hα_pos hsym hh_pos.det_pos
  have hc : 0 < (α (-q 0)) ^ 2 := sq_pos_of_pos hα_pos
  have hh'_pos : (admSpatialBlock4 (pullbackSym2Field4 g4 (spatialRescale4 α)) q).PosDef := by
    rw [hh'_eq]
    refine ⟨?_, ?_⟩
    · ext i j
      have hij : admSpatialBlock4 g4 (spatialRescale4 α q) j i =
          admSpatialBlock4 g4 (spatialRescale4 α q) i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh_pos.1 i) j
      simp [Matrix.conjTranspose_apply, hij]
    · intro x hx
      have hfactor :
          (x.sum fun i xi =>
            x.sum fun j xj =>
              star xi * (((α (-q 0)) ^ 2 • admSpatialBlock4 g4 (spatialRescale4 α q)) i j) * xj) =
          (α (-q 0)) ^ 2 *
            (x.sum fun i xi =>
              x.sum fun j xj =>
                star xi * admSpatialBlock4 g4 (spatialRescale4 α q) i j * xj) := by
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun j _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, star_trivial]
        ring
      rw [hfactor]
      exact mul_pos hc (hh_pos.2 hx)
  exact ⟨hh'_eq, hh'_pos, hβ'_eq, hsq'_eq, hn'_eq, hT_push⟩

/-- **Exact Pointwise Invariance of `observerDeformationNorm4` under `spatialRescale4 α`**:
Whenever `g4` is `C¹` Lorentzian on an open set `U`, `α` is `C²` on an open interval `I` with
`-q 0 ∈ I` and `0 < α (-q 0)`, `spatialRescale4 α q ∈ U`, and
`(admSpatialBlock4 g4 (spatialRescale4 α q)).PosDef`, one has
`observerDeformationNorm4 (pullbackSym2Field4 g4 (spatialRescale4 α)) q =
  observerDeformationNorm4 g4 (spatialRescale4 α q)`. -/
theorem observerDeformationNorm4_spatialRescale4_eq {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {α : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hα : ContDiffOn ℝ (2 : ℕ) α I)
    {q : SpacetimePt4} (hqI : -q 0 ∈ I) (hα_pos : 0 < α (-q 0))
    (hpU : spatialRescale4 α q ∈ U)
    (hh_pos : (admSpatialBlock4 g4 (spatialRescale4 α q)).PosDef) :
    observerDeformationNorm4 (pullbackSym2Field4 g4 (spatialRescale4 α)) q =
      observerDeformationNorm4 g4 (spatialRescale4 α q) := by
  let ψ := spatialRescale4 α
  let g' := pullbackSym2Field4 g4 ψ
  have hα_cont : ContinuousOn α I := hα.continuousOn
  have hψ_cont_I : ContinuousOn ψ {y : SpacetimePt4 | -y 0 ∈ I} :=
    (contDiffOn_spacetimePt4_iff.mpr
      (contDiffOn_spatialRescale4 hα fun _ hy => hy)).continuousOn
  have hdet_h_cont : ContinuousOn (fun p => (admSpatialBlock4 g4 p).det) U := by
    have hfn : (fun p => (admSpatialBlock4 g4 p).det) =
        fun p =>
          admSpatialBlock4 g4 p 0 0 * admSpatialBlock4 g4 p 1 1 * admSpatialBlock4 g4 p 2 2 -
          admSpatialBlock4 g4 p 0 0 * admSpatialBlock4 g4 p 1 2 * admSpatialBlock4 g4 p 2 1 -
          admSpatialBlock4 g4 p 0 1 * admSpatialBlock4 g4 p 1 0 * admSpatialBlock4 g4 p 2 2 +
          admSpatialBlock4 g4 p 0 1 * admSpatialBlock4 g4 p 1 2 * admSpatialBlock4 g4 p 2 0 +
          admSpatialBlock4 g4 p 0 2 * admSpatialBlock4 g4 p 1 0 * admSpatialBlock4 g4 p 2 1 -
          admSpatialBlock4 g4 p 0 2 * admSpatialBlock4 g4 p 1 1 * admSpatialBlock4 g4 p 2 0 := by
      ext p; exact Matrix.det_fin_three _
    rw [hfn]
    have hc : ∀ i j : Fin 3, ContinuousOn (fun p => admSpatialBlock4 g4 p i j) U :=
      fun i j => (hg4 (spatialIdx4 i) (spatialIdx4 j)).continuousOn
    exact (((((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub
      (((hc 0 0).mul (hc 1 2)).mul (hc 2 1))).sub
      (((hc 0 1).mul (hc 1 0)).mul (hc 2 2))).add
      (((hc 0 1).mul (hc 1 2)).mul (hc 2 0))).add
      (((hc 0 2).mul (hc 1 0)).mul (hc 2 1))).sub
      (((hc 0 2).mul (hc 1 1)).mul (hc 2 0))
  let W_I : Set SpacetimePt4 := {y : SpacetimePt4 | -y 0 ∈ I ∧ 0 < α (-y 0)}
  have hWI_open : IsOpen W_I := by
    have hI_pos : IsOpen (I ∩ α ⁻¹' Ioi (0 : ℝ)) :=
      hα_cont.isOpen_inter_preimage hI isOpen_Ioi
    exact hI_pos.preimage (coordCLM4 0).continuous.neg
  let V_U : Set SpacetimePt4 := U ∩ (fun p => (admSpatialBlock4 g4 p).det) ⁻¹' Ioi (0 : ℝ)
  have hVU_open : IsOpen V_U :=
    hdet_h_cont.isOpen_inter_preimage hU isOpen_Ioi
  let U' : Set SpacetimePt4 := W_I ∩ ψ ⁻¹' V_U
  have hU'_open : IsOpen U' := by
    have hψ_WI : ContinuousOn ψ W_I := hψ_cont_I.mono fun y hy => hy.1
    exact hψ_WI.isOpen_inter_preimage hWI_open hVU_open
  have hq_U' : q ∈ U' := ⟨⟨hqI, hα_pos⟩, ⟨hpU, hh_pos.det_pos⟩⟩
  have hmaps_U' : MapsTo ψ U' U := fun y hy => hy.2.1
  have hψ_cd2 : ∀ μ : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun y => ψ y μ) U' :=
    contDiffOn_spatialRescale4 hα fun y hy => hy.1.1
  have hα_diff_on : ∀ y ∈ U', DifferentiableAt ℝ α (-y 0) := fun y hy =>
    (hα.contDiffAt (hI.mem_nhds hy.1.1)).differentiableAt (by decide)
  have hJ_unit : ∀ y ∈ U', IsUnit (jacMatrix4 ψ y).det := by
    intro y hy
    rw [jacMatrix4_spatialRescale4_det (hα_diff_on y hy)]
    exact isUnit_iff_ne_zero.mpr (pow_pos hy.1.2 3).ne'
  have hg'_cd1 : ∀ a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun y => g' y a b) U' :=
    contDiffOn_pullbackSym2Field4_nat hU'_open hg4 hψ_cd2 hmaps_U'
  have hlor' : IsLorentzianMetric4 g' U' := isLorentzianMetric4_pullback hlor hmaps_U' hJ_unit
  have hh'_det_pos : ∀ y ∈ U', 0 < (admSpatialBlock4 g' y).det := fun y hy =>
    (adm_spatialRescale4_core g4 (hα_diff_on y hy) hy.1.2
      (hlor.symm (ψ y) hy.2.1) hy.2.2).2.1
  obtain ⟨_, _, hT_diff⟩ :=
    admLapse_pos_and_differentiableAt_admObserverVec4 hU hg4 hlor hpU hh_pos.det_pos
  obtain ⟨_, _, hT'_diff⟩ :=
    admLapse_pos_and_differentiableAt_admObserverVec4 hU'_open hg'_cd1 hlor' hq_U'
      (hh'_det_pos q hq_U')
  have hpush_on_U' : ∀ y ∈ U', ∀ ρ : Fin 4,
      admObserverVec4 g4 (ψ y) ρ =
        ∑ d : Fin 4, jacMatrix4 ψ y ρ d * admObserverVec4 g' y d := by
    intro y hy ρ
    obtain ⟨_, hn_pos_y, _⟩ :=
      admLapse_pos_and_differentiableAt_admObserverVec4 hU hg4 hlor hy.2.1 hy.2.2
    have hvec := (adm_spatialRescale4_core g4 (hα_diff_on y hy) hy.1.2
      (hlor.symm (ψ y) hy.2.1) hy.2.2).2.2.2.2.2 hn_pos_y
    exact (congrFun hvec ρ).symm
  have hsq := observerDeformationNormSq4_pullback_eq_of_observer_pushforward
    hU hU'_open hg4 hlor hψ_cd2 hmaps_U' hJ_unit hq_U' hT_diff hT'_diff
    (Filter.Eventually.mono (hU'_open.mem_nhds hq_U') hpush_on_U')
  unfold observerDeformationNorm4
  rw [hsq]

end TruthMines.VacuumShrinkingEndContinuation
end
