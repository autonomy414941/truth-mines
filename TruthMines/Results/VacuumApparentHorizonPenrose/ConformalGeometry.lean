module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.VacuumApparentHorizonPenrose.SphereMeasure

/-!
# Conformal Isotropic 3-Metrics on `ℝ³ \ {0}`: Curvature, ADM Flux, Area, Kelvin Pullback, and Completeness

Universal geometric calculus for radially conformally flat metrics
`conformalMetric3 Φ x := Φ(‖x‖) • I₃` on `puncturedSpace3 = ℝ³ \ {0}` used in the 5-state
axisymmetric Einstein vacuum construction (`Φ(u) = (r(ρ(u)) / u)²`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Metric Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-- Radially conformally flat 3-metric `g_{ij}(x) = Φ(‖x‖) δ_{ij}` on `ℝ³`. -/
def conformalMetric3 (Φ : ℝ → ℝ) : Sym2Field3 :=
  fun x => (Φ ‖x‖) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

@[simp]
lemma conformalMetric3_apply (Φ : ℝ → ℝ) (x : Vec3) (i j : Fin 3) :
    conformalMetric3 Φ x i j = if i = j then Φ ‖x‖ else 0 := by
  simp [conformalMetric3, Matrix.one_apply]

lemma conformalMetric3_isSymm (Φ : ℝ → ℝ) (x : Vec3) :
    (conformalMetric3 Φ x).IsSymm := by
  ext i j
  simp [conformalMetric3_apply, eq_comm]

lemma conformalMetric3_posDef {Φ : ℝ → ℝ} {x : Vec3} (hΦ : 0 < Φ ‖x‖) :
    (conformalMetric3 Φ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨conformalMetric3_isSymm Φ x, fun v hv => ?_⟩
  have hne : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 ≠ 0 := by
    intro h0
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
    apply hv
    ext i; fin_cases i <;> assumption
  have hpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have hdot : star v ⬝ᵥ (conformalMetric3 Φ x) *ᵥ v =
      Φ ‖x‖ * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
    simp [conformalMetric3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hdot]
  exact mul_pos hΦ hpos

lemma conformalMetric3_det (Φ : ℝ → ℝ) (x : Vec3) :
    (conformalMetric3 Φ x).det = (Φ ‖x‖) ^ 3 := by
  simp [conformalMetric3, Fintype.card_fin]

lemma conformalMetric3_inv {Φ : ℝ → ℝ} {x : Vec3} (hΦ : Φ ‖x‖ ≠ 0) :
    (conformalMetric3 Φ x)⁻¹ = (Φ ‖x‖)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  inv_smul_one_fin3 hΦ

@[simp]
lemma conformalMetric3_inv_apply {Φ : ℝ → ℝ} {x : Vec3} (hΦ : Φ ‖x‖ ≠ 0) (i j : Fin 3) :
    (conformalMetric3 Φ x)⁻¹ i j = if i = j then (Φ ‖x‖)⁻¹ else 0 := by
  rw [conformalMetric3_inv hΦ]
  simp [Matrix.one_apply]

/-! ### 1. Area Jacobian and Riemannian surface area formulas for `conformalMetric3 Φ` -/

lemma gradNorm3_conformalMetric3 {Φ : ℝ → ℝ} {F : Vec3 → ℝ} {x : Vec3} (hΦ : 0 < Φ ‖x‖) :
    gradNorm3 (conformalMetric3 Φ) F x = (Real.sqrt (Φ ‖x‖))⁻¹ * euclidGradNorm3 F x := by
  unfold gradNorm3 euclidGradNorm3
  have hsum :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (conformalMetric3 Φ x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x) =
      (Φ ‖x‖)⁻¹ * (∑ i : Fin 3, (pderiv3 i F x) ^ 2) := by
    simp only [conformalMetric3_inv_apply hΦ.ne', Fin.sum_univ_three]
    norm_num
    ring
  rw [hsum, Real.sqrt_mul (inv_nonneg.mpr hΦ.le), Real.sqrt_inv]

lemma riemannianAreaJacobian3_conformalMetric3
    {Φ : ℝ → ℝ} {F : Vec3 → ℝ} {x : Vec3} (hΦ : 0 < Φ ‖x‖)
    (hreg : ∑ i : Fin 3, (pderiv3 i F x) ^ 2 ≠ 0) :
    riemannianAreaJacobian3 (conformalMetric3 Φ) F x = Φ ‖x‖ := by
  unfold riemannianAreaJacobian3
  rw [conformalMetric3_det, gradNorm3_conformalMetric3 hΦ]
  have hepos : 0 < euclidGradNorm3 F x := by
    unfold euclidGradNorm3
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) hreg.symm)
  have hspos : 0 < Real.sqrt (Φ ‖x‖) := Real.sqrt_pos.mpr hΦ
  have hdet_sqrt : Real.sqrt ((Φ ‖x‖) ^ 3) = Φ ‖x‖ * Real.sqrt (Φ ‖x‖) := by
    have h1 : (Φ ‖x‖) ^ 3 = (Φ ‖x‖) ^ 2 * Φ ‖x‖ := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΦ.le]
  rw [hdet_sqrt]
  field_simp [hepos.ne', hspos.ne']

lemma riemannianSurfaceAreaP3_conformal_lower_bound
    {Φ : ℝ → ℝ} {S : BoundingSurfaceP3} {R c_min : ℝ}
    (hR : 0 < R) (hc : 0 < c_min)
    (hfin : (μHE[2] : Measure Vec3) S.carrier ≠ ⊤)
    (hcont : ContinuousOn (fun x : Vec3 => Φ ‖x‖) S.carrier)
    (hsub : ∀ x ∈ S.carrier, R ≤ ‖x‖ ∧ c_min ≤ Φ ‖x‖) :
    4 * Real.pi * R ^ 2 * c_min ≤ riemannianSurfaceAreaP3 (conformalMetric3 Φ) S := by
  unfold riemannianSurfaceAreaP3
  have hmeas : MeasurableSet S.carrier := S.compact_carrier.isClosed.measurableSet
  have heq : Set.EqOn (riemannianAreaJacobian3 (conformalMetric3 Φ) S.definingFn)
      (fun x => Φ ‖x‖) S.carrier := by
    intro x hx
    have hΦx : 0 < Φ ‖x‖ := lt_of_lt_of_le hc (hsub x hx).2
    exact riemannianAreaJacobian3_conformalMetric3 hΦx (S.regular_carrier x hx)
  rw [setIntegral_congr_fun hmeas heq]
  obtain ⟨M, hM⟩ := S.compact_carrier.exists_bound_of_continuousOn hcont
  have hint : IntegrableOn (fun x : Vec3 => Φ ‖x‖) S.carrier (μHE[2] : Measure Vec3) :=
    ⟨hcont.aestronglyMeasurable hmeas,
      .restrict_of_bounded (C := M) hfin.lt_top ((ae_restrict_mem hmeas).mono hM)⟩
  have hint_c : IntegrableOn (fun _ : Vec3 => c_min) S.carrier (μHE[2] : Measure Vec3) :=
    integrableOn_const hfin
  have hle_int :
      (∫ _x in S.carrier, c_min ∂(μHE[2] : Measure Vec3)) ≤
        ∫ x in S.carrier, Φ ‖x‖ ∂(μHE[2] : Measure Vec3) :=
    setIntegral_mono_on hint_c hint hmeas (fun x hx => (hsub x hx).2)
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hle_int
  have hmeas_ge : ENNReal.ofReal (4 * Real.pi * R ^ 2) ≤ (μHE[2] : Measure Vec3) S.carrier :=
    euclideanHausdorffMeasure_boundingSurface_ge S hR (fun x hx => (hsub x hx).1)
  have htoReal_ge : 4 * Real.pi * R ^ 2 ≤ ((μHE[2] : Measure Vec3) S.carrier).toReal := by
    have h1 := ENNReal.toReal_mono hfin hmeas_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  calc 4 * Real.pi * R ^ 2 * c_min
      ≤ ((μHE[2] : Measure Vec3) S.carrier).toReal * c_min :=
        mul_le_mul_of_nonneg_right htoReal_ge hc.le
    _ ≤ ∫ x in S.carrier, Φ ‖x‖ ∂(μHE[2] : Measure Vec3) := hle_int

/-! ### 2. Smooth radial calculus on `puncturedSpace3` -/

/-- Squared Euclidean radius `(x 0)² + (x 1)² + (x 2)² = ‖x‖²`. -/
def radSqP3 (x : Vec3) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

lemma radSqP3_eq_norm_sq (x : Vec3) : radSqP3 x = ‖x‖ ^ 2 :=
  (norm_sq_eq_sum_fin3 x).symm

lemma norm_eq_sqrt_radSqP3 (x : Vec3) : ‖x‖ = Real.sqrt (radSqP3 x) := by
  rw [radSqP3_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

lemma radSqP3_pos {x : Vec3} (hx : x ≠ 0) : 0 < radSqP3 x := by
  rw [radSqP3_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hx) 2

lemma isOpen_puncturedSpace3 : IsOpen puncturedSpace3 :=
  isOpen_ne

lemma contDiff_radSqP3 {n : WithTop ℕ∞} : ContDiff ℝ n radSqP3 := by
  unfold radSqP3
  exact ((((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)).add
    ((coordCLM3 2).contDiff.pow 2))

lemma differentiableAt_radSqP3 (x : Vec3) : DifferentiableAt ℝ radSqP3 x :=
  ((contDiff_radSqP3 (n := (1 : ℕ))).contDiffAt).differentiableAt one_ne_zero

lemma contDiffAt_norm3 {n : WithTop ℕ∞} {x : Vec3} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun z : Vec3 => ‖z‖) x := by
  have heq : (fun z : Vec3 => ‖z‖) = Real.sqrt ∘ radSqP3 := by
    ext z; exact norm_eq_sqrt_radSqP3 z
  rw [heq]
  exact (Real.contDiffAt_sqrt (radSqP3_pos hx).ne').comp x (contDiff_radSqP3 (n := n)).contDiffAt

lemma contDiffOn_norm3 {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun z : Vec3 => ‖z‖) puncturedSpace3 :=
  fun _ hx => (contDiffAt_norm3 hx).contDiffWithinAt

lemma differentiableAt_norm3 {x : Vec3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun z : Vec3 => ‖z‖) x :=
  (contDiffAt_norm3 (n := (1 : ℕ)) hx).differentiableAt one_ne_zero

lemma contDiffOn_radial {n : WithTop ℕ∞} {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ n Φ (Ioi 0)) :
    ContDiffOn ℝ n (fun x : Vec3 => Φ ‖x‖) puncturedSpace3 :=
  hΦ.comp contDiffOn_norm3 (fun _ hx => norm_pos_iff.mpr hx)

lemma contDiffOn_conformalMetric3 {n : WithTop ℕ∞} {Φ : ℝ → ℝ}
    (hΦ : ContDiffOn ℝ n Φ (Ioi 0)) (i j : Fin 3) :
    ContDiffOn ℝ n (fun x : Vec3 => conformalMetric3 Φ x i j) puncturedSpace3 := by
  by_cases hij : i = j
  · simp only [conformalMetric3_apply, hij, ↓reduceIte]
    exact contDiffOn_radial hΦ
  · simp only [conformalMetric3_apply, hij, ↓reduceIte]
    exact contDiffOn_const

lemma differentiableAt_deriv_of_contDiffAt2 {Φ : ℝ → ℝ} {u : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ u) : DifferentiableAt ℝ (deriv Φ) u := by
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ 2 := by norm_num
  have hfd : DifferentiableAt ℝ (fderiv ℝ Φ) u :=
    (hΦ.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have heq : deriv Φ = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ (fderiv ℝ Φ) := by
    ext v; rfl
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt).comp u hfd

lemma pderiv3_comp_scalar (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {u : Vec3 → ℝ} {x : Vec3}
    (hF : HasDerivAt F F' (u x)) (hu : DifferentiableAt ℝ u x) :
    pderiv3 a (fun z => F (u z)) x = F' * pderiv3 a u x := by
  unfold pderiv3
  change fderiv ℝ (F ∘ u) x (basisVec3 a) = _
  rw [(hF.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  simp

lemma pderiv3_radSqP3 (a : Fin 3) (x : Vec3) :
    pderiv3 a radSqP3 x = 2 * x a := by
  have h := pderiv3_norm_sq_sub a 0 x
  have hfn : radSqP3 = fun z : Vec3 => ‖z‖ ^ 2 - 0 := by
    ext z; rw [sub_zero, radSqP3_eq_norm_sq]
  rwa [hfn]

lemma pderiv3_norm3 (a : Fin 3) {x : Vec3} (hx : x ≠ 0) :
    pderiv3 a (fun z : Vec3 => ‖z‖) x = x a / ‖x‖ := by
  have heq : (fun z : Vec3 => ‖z‖) = fun z => Real.sqrt (radSqP3 z) := by
    ext z; exact norm_eq_sqrt_radSqP3 z
  rw [heq, pderiv3_comp_scalar a (Real.hasDerivAt_sqrt (radSqP3_pos hx).ne')
    (differentiableAt_radSqP3 x), pderiv3_radSqP3, ← norm_eq_sqrt_radSqP3]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  field_simp [hpos.ne']

lemma pderiv3_radial (a : Fin 3) {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖x‖) :
    pderiv3 a (fun z : Vec3 => Φ ‖z‖) x = deriv Φ ‖x‖ * (x a / ‖x‖) := by
  rw [pderiv3_comp_scalar a hΦ.hasDerivAt (differentiableAt_norm3 hx), pderiv3_norm3 a hx]

lemma pderiv3_pderiv3_radial (a b : Fin 3) {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ : ContDiffAt ℝ 2 Φ ‖x‖) :
    pderiv3 a (pderiv3 b (fun z : Vec3 => Φ ‖z‖)) x =
      (deriv (deriv Φ) ‖x‖ / ‖x‖ ^ 2 - deriv Φ ‖x‖ / ‖x‖ ^ 3) * (x a * x b) +
      (deriv Φ ‖x‖ / ‖x‖) * (if b = a then 1 else 0) := by
  have hdΦ_near : ∀ᶠ u in 𝓝 ‖x‖, DifferentiableAt ℝ Φ u :=
    (hΦ.eventually (by simp)).mono fun u hu => hu.differentiableAt (by norm_num)
  have hd2Φ : DifferentiableAt ℝ (deriv Φ) ‖x‖ :=
    differentiableAt_deriv_of_contDiffAt2 hΦ
  have hcont_norm : ContinuousAt (fun z : Vec3 => ‖z‖) x := continuous_norm.continuousAt
  have hev : pderiv3 b (fun z : Vec3 => Φ ‖z‖) =ᶠ[𝓝 x]
      fun z : Vec3 => (deriv Φ ‖z‖ / ‖z‖) * z b := by
    filter_upwards [isOpen_puncturedSpace3.mem_nhds hx, hcont_norm.eventually hdΦ_near]
      with z hz hdz
    rw [pderiv3_radial b hz hdz]
    ring
  rw [pderiv3_eq_of_eventuallyEq hev a]
  let Ψ : ℝ → ℝ := fun u => deriv Φ u / u
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdΨ : HasDerivAt Ψ ((deriv (deriv Φ) ‖x‖ * ‖x‖ - deriv Φ ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hd2Φ.hasDerivAt.div (hasDerivAt_id ‖x‖) hpos.ne'
  have hd1 : DifferentiableAt ℝ (fun z : Vec3 => Ψ ‖z‖) x :=
    hdΨ.differentiableAt.comp x (differentiableAt_norm3 hx)
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => z b) x :=
    (hasFDerivAt_coord3 b x).differentiableAt
  change pderiv3 a (fun z : Vec3 => Ψ ‖z‖ * z b) x = _
  rw [pderiv3_mul hd1 hd2 a, pderiv3_comp_scalar a hdΨ (differentiableAt_norm3 hx),
    pderiv3_norm3 a hx, pderiv3_coord a b x]
  dsimp only [Ψ]
  field_simp [hpos.ne']

/-! ### 3. Christoffel symbols, scalar curvature, ADM energy flux, and sphere mean curvature -/

private lemma forall_fin3_cg {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i <;> assumption

lemma pderiv3_conformalMetric3_entry (a b d : Fin 3) {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖x‖) :
    pderiv3 a (fun z => conformalMetric3 Φ z b d) x =
      if b = d then deriv Φ ‖x‖ * (x a / ‖x‖) else 0 := by
  by_cases hbd : b = d
  · simp only [conformalMetric3_apply, hbd, ↓reduceIte]
    exact pderiv3_radial a hx hΦ
  · simp only [conformalMetric3_apply, hbd, ↓reduceIte, pderiv3_const]

lemma christoffel3_conformalMetric3 {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ_pos : 0 < Φ ‖x‖) (hΦ : DifferentiableAt ℝ Φ ‖x‖)
    (c a b : Fin 3) :
    christoffel3 (conformalMetric3 Φ) x c a b =
      (deriv Φ ‖x‖ / (2 * ‖x‖ * Φ ‖x‖)) *
        ((if b = c then 1 else 0) * x a + (if a = c then 1 else 0) * x b -
         (if a = b then 1 else 0) * x c) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold christoffel3
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', pderiv3_conformalMetric3_entry _ _ _ hx hΦ]
  revert c a b
  refine forall_fin3_cg
    (forall_fin3_cg (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_))
    (forall_fin3_cg (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_))
    (forall_fin3_cg (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_)) <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte];
     field_simp [hpos.ne', hΦ_pos.ne']; ring)

lemma scalarCurvature3_conformalMetric3 {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ_pos : 0 < Φ ‖x‖) (hΦ : ContDiffAt ℝ 2 Φ ‖x‖) :
    scalarCurvature3 (conformalMetric3 Φ) x =
      -2 * deriv (deriv Φ) ‖x‖ / (Φ ‖x‖) ^ 2 -
      4 * deriv Φ ‖x‖ / (‖x‖ * (Φ ‖x‖) ^ 2) +
      3 * (deriv Φ ‖x‖) ^ 2 / (2 * (Φ ‖x‖) ^ 3) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdΦ : DifferentiableAt ℝ Φ ‖x‖ := hΦ.differentiableAt (by norm_num)
  have hd2Φ : DifferentiableAt ℝ (deriv Φ) ‖x‖ :=
    differentiableAt_deriv_of_contDiffAt2 hΦ
  have hdΦ_near : ∀ᶠ u in 𝓝 ‖x‖, DifferentiableAt ℝ Φ u :=
    (hΦ.eventually (by simp)).mono fun u hu => hu.differentiableAt (by norm_num)
  have hpos_near : ∀ᶠ u in 𝓝 ‖x‖, 0 < Φ u :=
    hdΦ.continuousAt.eventually (lt_mem_nhds hΦ_pos)
  have hcont_norm : ContinuousAt (fun z : Vec3 => ‖z‖) x := continuous_norm.continuousAt
  let Λ : ℝ → ℝ := fun u => deriv Φ u / (2 * u * Φ u)
  let Λ' : ℝ :=
    (deriv (deriv Φ) ‖x‖ * (2 * ‖x‖ * Φ ‖x‖) -
      deriv Φ ‖x‖ * (2 * 1 * Φ ‖x‖ + 2 * ‖x‖ * deriv Φ ‖x‖)) /
      (2 * ‖x‖ * Φ ‖x‖) ^ 2
  have hdΛ : HasDerivAt Λ Λ' ‖x‖ := by
    have hden : HasDerivAt (fun u : ℝ => 2 * u * Φ u)
        (2 * 1 * Φ ‖x‖ + 2 * ‖x‖ * deriv Φ ‖x‖) ‖x‖ :=
      ((hasDerivAt_id ‖x‖).const_mul 2).mul hdΦ.hasDerivAt
    exact hd2Φ.hasDerivAt.div hden (by positivity)
  have hp_chris : ∀ p c a b : Fin 3,
      pderiv3 p (fun z => christoffel3 (conformalMetric3 Φ) z c a b) x =
        (Λ' * (x p / ‖x‖)) *
          ((if b = c then 1 else 0) * x a + (if a = c then 1 else 0) * x b -
           (if a = b then 1 else 0) * x c) +
        Λ ‖x‖ *
          ((if b = c then 1 else 0) * (if a = p then 1 else 0) +
           (if a = c then 1 else 0) * (if b = p then 1 else 0) -
           (if a = b then 1 else 0) * (if c = p then 1 else 0)) := by
    intro p c a b
    let L : Vec3 → ℝ := fun z =>
      (if b = c then 1 else 0) * z a + (if a = c then 1 else 0) * z b +
      (-(if a = b then (1 : ℝ) else 0)) * z c
    have hev : (fun z => christoffel3 (conformalMetric3 Φ) z c a b) =ᶠ[𝓝 x]
        fun z => Λ ‖z‖ * L z := by
      filter_upwards [isOpen_puncturedSpace3.mem_nhds hx,
        hcont_norm.eventually hpos_near, hcont_norm.eventually hdΦ_near] with z hz hz_pos hdz
      rw [christoffel3_conformalMetric3 hz hz_pos hdz c a b]
      dsimp [L]; ring
    rw [pderiv3_eq_of_eventuallyEq hev p]
    have hd1 : DifferentiableAt ℝ (fun z : Vec3 => Λ ‖z‖) x :=
      hdΛ.differentiableAt.comp x (differentiableAt_norm3 hx)
    have hd_a := (hasFDerivAt_coord3 a x).differentiableAt.const_mul (if b = c then (1 : ℝ) else 0)
    have hd_b := (hasFDerivAt_coord3 b x).differentiableAt.const_mul (if a = c then (1 : ℝ) else 0)
    have hd_c := (hasFDerivAt_coord3 c x).differentiableAt.const_mul (-(if a = b then (1 : ℝ) else 0))
    have hdL : DifferentiableAt ℝ L x := (hd_a.fun_add hd_b).fun_add hd_c
    have hpL : pderiv3 p L x =
        (if b = c then 1 else 0) * (if a = p then 1 else 0) +
        (if a = c then 1 else 0) * (if b = p then 1 else 0) -
        (if a = b then 1 else 0) * (if c = p then 1 else 0) := by
      dsimp [L]
      rw [pderiv3_add (hd_a.fun_add hd_b) hd_c p, pderiv3_add hd_a hd_b p,
        pderiv3_const_mul (hasFDerivAt_coord3 a x).differentiableAt _ p,
        pderiv3_const_mul (hasFDerivAt_coord3 b x).differentiableAt _ p,
        pderiv3_const_mul (hasFDerivAt_coord3 c x).differentiableAt _ p,
        pderiv3_coord p a x, pderiv3_coord p b x, pderiv3_coord p c x]
      ring
    rw [pderiv3_mul hd1 hdL p,
      pderiv3_comp_scalar p hdΛ (differentiableAt_norm3 hx), pderiv3_norm3 p hx, hpL]
    dsimp [L]; ring
  have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := norm_sq_eq_sum_fin3 x
  unfold scalarCurvature3 ricci3
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', hp_chris,
    christoffel3_conformalMetric3 hx hΦ_pos hdΦ]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  dsimp only [Λ, Λ']
  field_simp [hpos.ne', hΦ_pos.ne']
  simp only [hnorm2]
  ring

lemma admEnergyFluxDensity3_conformalMetric3 {Φ : ℝ → ℝ} {x : Vec3}
    (hx : x ≠ 0) (hΦ : DifferentiableAt ℝ Φ ‖x‖) :
    admEnergyFluxDensity3 (conformalMetric3 Φ) x = -2 * deriv Φ ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := norm_sq_eq_sum_fin3 x
  unfold admEnergyFluxDensity3
  simp_rw [pderiv3_conformalMetric3_entry _ _ _ hx hΦ]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hpos.ne']
  simp only [hnorm2]
  ring

lemma admEnergySphere3_conformalMetric3 {Φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hΦ : DifferentiableAt ℝ Φ R) :
    admEnergySphere3 (conformalMetric3 Φ) R = -(R ^ 2 / 2) * deriv Φ R := by
  unfold admEnergySphere3
  have hmeas : MeasurableSet (Metric.sphere (0 : Vec3) R) :=
    isClosed_sphere.measurableSet
  have heq : Set.EqOn (admEnergyFluxDensity3 (conformalMetric3 Φ))
      (fun _ => -2 * deriv Φ R) (Metric.sphere (0 : Vec3) R) := by
    intro x hx
    have hnorm : ‖x‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hnorm ▸ hR)
    rw [admEnergyFluxDensity3_conformalMetric3 hx_ne (hnorm ▸ hΦ), hnorm]
  rw [setIntegral_congr_fun hmeas heq, setIntegral_const, smul_eq_mul,
    Measure.real, euclideanHausdorffMeasure_sphere3 hR.le,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

lemma meanCurvature3_conformal_roundSphere {Φ : ℝ → ℝ} (R : ℝ) {x : Vec3}
    (hx : x ≠ 0) (hΦ_pos : 0 < Φ ‖x‖) (hΦ : DifferentiableAt ℝ Φ ‖x‖) :
    meanCurvature3 (conformalMetric3 Φ) (roundSphereDefiningFn3 R) x =
      (2 * Φ ‖x‖ + ‖x‖ * deriv Φ ‖x‖) / (‖x‖ * (Real.sqrt (Φ ‖x‖)) ^ 3) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hspos : 0 < Real.sqrt (Φ ‖x‖) := Real.sqrt_pos.mpr hΦ_pos
  have hnorm2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := norm_sq_eq_sum_fin3 x
  have hnorm3 : ‖x‖ ^ 3 = ‖x‖ * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
    rw [← hnorm2]; ring
  have hnorm4 : ‖x‖ ^ 4 = ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ^ 2 := by
    rw [← hnorm2]; ring
  have hegrad : euclidGradNorm3 (roundSphereDefiningFn3 R) x = 2 * ‖x‖ := by
    unfold euclidGradNorm3 roundSphereDefiningFn3
    simp_rw [pderiv3_norm_sq_sub]
    have hsum : (∑ i : Fin 3, (2 * x i) ^ 2) = (2 * ‖x‖) ^ 2 := by
      rw [Fin.sum_univ_three]
      linear_combination 4 * hnorm2.symm
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hggrad : gradNorm3 (conformalMetric3 Φ) (roundSphereDefiningFn3 R) x =
      (Real.sqrt (Φ ‖x‖))⁻¹ * (2 * ‖x‖) := by
    rw [gradNorm3_conformalMetric3 hΦ_pos, hegrad]
  unfold meanCurvature3 tangentialProj3 unitNormal3
  rw [hggrad]
  unfold roundSphereDefiningFn3
  simp_rw [conformalMetric3_inv_apply hΦ_pos.ne', pderiv3_norm_sq_sub,
    pderiv3_pderiv3_norm_sq_sub, christoffel3_conformalMetric3 hx hΦ_pos hΦ]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hpos.ne', hΦ_pos.ne', hspos.ne']
  have hsq : Real.sqrt (Φ ‖x‖) ^ 2 = Φ ‖x‖ := Real.sq_sqrt hΦ_pos.le
  have hp4 : Real.sqrt (Φ ‖x‖) ^ 4 = (Φ ‖x‖) ^ 2 := by
    rw [show Real.sqrt (Φ ‖x‖) ^ 4 = (Real.sqrt (Φ ‖x‖) ^ 2) ^ 2 by ring, hsq]
  repeat rw [hp4]
  repeat rw [hsq]
  ring_nf
  repeat rw [hnorm4]
  repeat rw [hnorm3]
  repeat rw [hnorm2]
  ring


/-! ### 4. Kelvin inversion pullback and universal `HasStandardAFEndDecay3` criteria -/

lemma abs_coord_le_norm3 (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_fin3]
    fin_cases i <;> dsimp <;>
      linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [← sq_abs (x i)] at hsq
  exact sq_le_iff_le_of_nonneg (norm_nonneg x) hsq

lemma kelvinInversion3_norm {c : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0) :
    ‖kelvinInversion3 c y‖ = c ^ 2 / ‖y‖ := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  unfold kelvinInversion3
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp [hy_pos.ne']

lemma kelvinInversion3_ne_zero {c : ℝ} (hc : 0 < c) {y : Vec3} (hy : y ≠ 0) :
    kelvinInversion3 c y ≠ 0 := by
  rw [← norm_pos_iff, kelvinInversion3_norm hc hy]
  exact div_pos (pow_pos hc 2) (norm_pos_iff.mpr hy)

lemma differentiableAt_kelvinInversion3_coord {c : ℝ} (a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun z : Vec3 => kelvinInversion3 c z a) y := by
  have hfn : (fun z : Vec3 => kelvinInversion3 c z a) =
      fun z : Vec3 => (c ^ 2 * (radSqP3 z)⁻¹) * z a := by
    ext z; simp [kelvinInversion3, radSqP3_eq_norm_sq, div_eq_mul_inv]
  rw [hfn]
  exact ((differentiableAt_const (c ^ 2)).fun_mul
    ((differentiableAt_radSqP3 y).inv (radSqP3_pos hy).ne')).fun_mul
    (hasFDerivAt_coord3 a y).differentiableAt

lemma differentiableAt_kelvinInversion3 {c : ℝ} {y : Vec3} (hy : y ≠ 0) :
    DifferentiableAt ℝ (kelvinInversion3 c) y := by
  have hfn : kelvinInversion3 c =
      fun z : Vec3 => ∑ a : Fin 3, (kelvinInversion3 c z a) • basisVec3 a := by
    ext z : 1
    exact vec3_eq_sum_basisVec3 (kelvinInversion3 c z)
  rw [hfn]
  exact DifferentiableAt.fun_sum fun a _ =>
    (differentiableAt_kelvinInversion3_coord a hy).smul_const (basisVec3 a)

lemma pderiv3_kelvinInversion3 {c : ℝ} (i a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    pderiv3 i (fun z => kelvinInversion3 c z a) y =
      (c ^ 2 / ‖y‖ ^ 2) * ((if a = i then 1 else 0) - 2 * y i * y a / ‖y‖ ^ 2) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hq_pos : 0 < radSqP3 y := radSqP3_pos hy
  have hfn : (fun z : Vec3 => kelvinInversion3 c z a) =
      fun z : Vec3 => (c ^ 2 * (radSqP3 z)⁻¹) * z a := by
    ext z; simp [kelvinInversion3, radSqP3_eq_norm_sq, div_eq_mul_inv]
  have hd_inv : HasDerivAt (fun q : ℝ => c ^ 2 * q⁻¹) (c ^ 2 * (-(radSqP3 y ^ 2)⁻¹)) (radSqP3 y) :=
    (hasDerivAt_inv hq_pos.ne').const_mul (c ^ 2)
  have hd1 : DifferentiableAt ℝ (fun z : Vec3 => c ^ 2 * (radSqP3 z)⁻¹) y :=
    hd_inv.differentiableAt.comp y (differentiableAt_radSqP3 y)
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => z a) y :=
    (hasFDerivAt_coord3 a y).differentiableAt
  rw [hfn, pderiv3_mul hd1 hd2 i,
    pderiv3_comp_scalar i hd_inv (differentiableAt_radSqP3 y),
    pderiv3_radSqP3 i y, pderiv3_coord i a y, radSqP3_eq_norm_sq]
  field_simp [hy_pos.ne']
  ring

lemma abs_pderiv3_kelvinInversion3_le {c : ℝ} (i a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    |pderiv3 i (fun z => kelvinInversion3 c z a) y| ≤ 3 * c ^ 2 / ‖y‖ ^ 2 := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [pderiv3_kelvinInversion3 i a hy, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |(if a = i then (1 : ℝ) else 0) - 2 * y i * y a / ‖y‖ ^ 2| ≤ 3 := by
    have hite : |(if a = i then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have hprod : |2 * y i * y a / ‖y‖ ^ 2| ≤ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hy_pos 2),
        div_le_iff₀ (pow_pos hy_pos 2)]
      have hi := abs_coord_le_norm3 y i
      have ha := abs_coord_le_norm3 y a
      calc 2 * |y i| * |y a| = 2 * (|y i| * |y a|) := by ring
        _ ≤ 2 * (‖y‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hi ha (abs_nonneg _) hy_pos.le) (by norm_num)
        _ = 2 * ‖y‖ ^ 2 := by ring
    exact (abs_sub _ _).trans (by linarith)
  calc (c ^ 2 / ‖y‖ ^ 2) * |(if a = i then (1 : ℝ) else 0) - 2 * y i * y a / ‖y‖ ^ 2|
      ≤ (c ^ 2 / ‖y‖ ^ 2) * 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 * c ^ 2 / ‖y‖ ^ 2 := by ring

lemma pderiv3_pderiv3_kelvinInversion3 {c : ℝ} (m i a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    pderiv3 m (pderiv3 i (fun z => kelvinInversion3 c z a)) y =
      (-2 * c ^ 2 * y m / ‖y‖ ^ 4) * (if a = i then 1 else 0) +
      (8 * c ^ 2 * y m * y i * y a) / ‖y‖ ^ 6 -
      (2 * c ^ 2 / ‖y‖ ^ 4) * ((if i = m then 1 else 0) * y a + y i * (if a = m then 1 else 0)) := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hq_pos : 0 < radSqP3 y := radSqP3_pos hy
  let F : Vec3 → ℝ := fun z =>
    (c ^ 2 * (radSqP3 z)⁻¹) * (if a = i then 1 else 0) -
    (2 * c ^ 2 * ((radSqP3 z) ^ 2)⁻¹) * (z i * z a)
  have hev : pderiv3 i (fun z => kelvinInversion3 c z a) =ᶠ[𝓝 y] F := by
    filter_upwards [isOpen_puncturedSpace3.mem_nhds hy] with z hz
    rw [pderiv3_kelvinInversion3 i a hz]
    dsimp [F]
    rw [radSqP3_eq_norm_sq]
    field_simp [(norm_pos_iff.mpr hz).ne']
  rw [pderiv3_eq_of_eventuallyEq hev m]
  have hd_q1 : HasDerivAt (fun q : ℝ => c ^ 2 * q⁻¹)
      (c ^ 2 * (-(radSqP3 y ^ 2)⁻¹)) (radSqP3 y) :=
    (hasDerivAt_inv hq_pos.ne').const_mul (c ^ 2)
  have hd_q2 : HasDerivAt (fun q : ℝ => 2 * c ^ 2 * (q ^ 2)⁻¹)
      (2 * c ^ 2 * (-((2 * radSqP3 y) / (radSqP3 y ^ 2) ^ 2))) (radSqP3 y) := by
    convert (((hasDerivAt_pow 2 (radSqP3 y)).inv (pow_ne_zero 2 hq_pos.ne')).const_mul
      (2 * c ^ 2)) using 1
    ring
  have hd1 : DifferentiableAt ℝ (fun z : Vec3 => c ^ 2 * (radSqP3 z)⁻¹) y :=
    hd_q1.differentiableAt.comp y (differentiableAt_radSqP3 y)
  have hd2 : DifferentiableAt ℝ (fun z : Vec3 => 2 * c ^ 2 * ((radSqP3 z) ^ 2)⁻¹) y :=
    hd_q2.differentiableAt.comp y (differentiableAt_radSqP3 y)
  have hd_ia : DifferentiableAt ℝ (fun z : Vec3 => z i * z a) y :=
    (hasFDerivAt_coord3 i y).differentiableAt.fun_mul (hasFDerivAt_coord3 a y).differentiableAt
  have hsub_eq : F = fun z =>
      (c ^ 2 * (radSqP3 z)⁻¹) * (if a = i then 1 else 0) +
      (-1) * ((2 * c ^ 2 * ((radSqP3 z) ^ 2)⁻¹) * (z i * z a)) := by
    ext z; dsimp [F]; ring
  rw [hsub_eq,
    pderiv3_add (hd1.fun_mul (differentiableAt_const _))
      ((differentiableAt_const (-1)).fun_mul (hd2.fun_mul hd_ia)) m,
    pderiv3_mul hd1 (differentiableAt_const _) m, pderiv3_const,
    pderiv3_const_mul (hd2.fun_mul hd_ia) (-1) m,
    pderiv3_mul hd2 hd_ia m,
    pderiv3_comp_scalar m hd_q1 (differentiableAt_radSqP3 y),
    pderiv3_comp_scalar m hd_q2 (differentiableAt_radSqP3 y),
    pderiv3_radSqP3 m y,
    pderiv3_mul (hasFDerivAt_coord3 i y).differentiableAt
      (hasFDerivAt_coord3 a y).differentiableAt m,
    pderiv3_coord m i y, pderiv3_coord m a y, radSqP3_eq_norm_sq]
  field_simp [hy_pos.ne']
  ring

lemma abs_pderiv3_pderiv3_kelvinInversion3_le
    {c : ℝ} (m i a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    |pderiv3 m (pderiv3 i (fun z => kelvinInversion3 c z a)) y| ≤ 14 * c ^ 2 / ‖y‖ ^ 3 := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [pderiv3_pderiv3_kelvinInversion3 m i a hy]
  have hm := abs_coord_le_norm3 y m
  have hi := abs_coord_le_norm3 y i
  have ha := abs_coord_le_norm3 y a
  have ht1 : |(-2 * c ^ 2 * y m / ‖y‖ ^ 4) * (if a = i then 1 else 0)| ≤ 2 * c ^ 2 / ‖y‖ ^ 3 := by
    split_ifs
    · rw [mul_one, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_nonneg (sq_nonneg c), abs_of_pos (pow_pos hy_pos 4),
        div_le_div_iff₀ (pow_pos hy_pos 4) (pow_pos hy_pos 3)]
      have : 2 * c ^ 2 * |y m| * ‖y‖ ^ 3 ≤ 2 * c ^ 2 * ‖y‖ * ‖y‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
      linarith [show 2 * c ^ 2 * ‖y‖ * ‖y‖ ^ 3 = 2 * c ^ 2 * ‖y‖ ^ 4 by ring]
    · rw [mul_zero, abs_zero]; positivity
  have ht2 : |(8 * c ^ 2 * y m * y i * y a) / ‖y‖ ^ 6| ≤ 8 * c ^ 2 / ‖y‖ ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * c ^ 2),
      abs_of_pos (pow_pos hy_pos 6),
      div_le_div_iff₀ (pow_pos hy_pos 6) (pow_pos hy_pos 3)]
    have hmia : |y m| * |y i| * |y a| ≤ ‖y‖ ^ 3 := by
      calc |y m| * |y i| * |y a|
          ≤ (‖y‖ * ‖y‖) * |y a| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hm hi (abs_nonneg _) hy_pos.le) (abs_nonneg _)
        _ ≤ (‖y‖ * ‖y‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_left ha (by positivity)
        _ = ‖y‖ ^ 3 := by ring
    have : 8 * c ^ 2 * (|y m| * |y i| * |y a|) * ‖y‖ ^ 3 ≤ 8 * c ^ 2 * ‖y‖ ^ 3 * ‖y‖ ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmia (by positivity)) (by positivity)
    linarith [show 8 * c ^ 2 * |y m| * |y i| * |y a| * ‖y‖ ^ 3 =
        8 * c ^ 2 * (|y m| * |y i| * |y a|) * ‖y‖ ^ 3 by ring,
      show 8 * c ^ 2 * ‖y‖ ^ 3 * ‖y‖ ^ 3 = 8 * c ^ 2 * ‖y‖ ^ 6 by ring]
  have ht3 : |(2 * c ^ 2 / ‖y‖ ^ 4) *
      ((if i = m then 1 else 0) * y a + y i * (if a = m then 1 else 0))| ≤ 4 * c ^ 2 / ‖y‖ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |(if i = m then (1 : ℝ) else 0) * y a + y i * (if a = m then (1 : ℝ) else 0)| ≤
        2 * ‖y‖ := by
      have h1 : |(if i = m then (1 : ℝ) else 0) * y a| ≤ ‖y‖ := by
        split_ifs <;> simp [ha, hy_pos.le]
      have h2 : |y i * (if a = m then (1 : ℝ) else 0)| ≤ ‖y‖ := by
        split_ifs <;> simp [hi, hy_pos.le]
      exact (abs_add_le _ _).trans (by linarith)
    calc (2 * c ^ 2 / ‖y‖ ^ 4) *
          |(if i = m then (1 : ℝ) else 0) * y a + y i * (if a = m then (1 : ℝ) else 0)|
        ≤ (2 * c ^ 2 / ‖y‖ ^ 4) * (2 * ‖y‖) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * c ^ 2 / ‖y‖ ^ 3 := by field_simp [hy_pos.ne']; ring
  have habs12 := abs_add_le
    ((-2 * c ^ 2 * y m / ‖y‖ ^ 4) * (if a = i then 1 else 0))
    ((8 * c ^ 2 * y m * y i * y a) / ‖y‖ ^ 6)
  have habs123 := abs_sub
    ((-2 * c ^ 2 * y m / ‖y‖ ^ 4) * (if a = i then 1 else 0) +
     (8 * c ^ 2 * y m * y i * y a) / ‖y‖ ^ 6)
    ((2 * c ^ 2 / ‖y‖ ^ 4) * ((if i = m then 1 else 0) * y a + y i * (if a = m then 1 else 0)))
  have hsum_rhs : 2 * c ^ 2 / ‖y‖ ^ 3 + 8 * c ^ 2 / ‖y‖ ^ 3 + 4 * c ^ 2 / ‖y‖ ^ 3 =
      14 * c ^ 2 / ‖y‖ ^ 3 := by ring
  linarith

lemma kelvinPullbackSym2_3_conformalMetric3
    {c : ℝ} (hc : 0 < c) (Φ : ℝ → ℝ) {y : Vec3} (hy : y ≠ 0) :
    kelvinPullbackSym2_3 c (conformalMetric3 Φ) y =
      conformalMetric3 (fun v => (c / v) ^ 4 * Φ (c ^ 2 / v)) y := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := norm_sq_eq_sum_fin3 y
  have hy4 : ‖y‖ ^ 4 = ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ^ 2 := by
    rw [← hy2]; ring
  have hy8 : ‖y‖ ^ 8 = ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ^ 4 := by
    rw [← hy2]; ring
  ext i j
  unfold kelvinPullbackSym2_3
  simp only [Matrix.of_apply, conformalMetric3_apply, kelvinInversion3_norm hc hy]
  simp_rw [pderiv3_kelvinInversion3 _ _ hy]
  revert i j
  refine forall_fin3_cg (forall_fin3_cg ?_ ?_ ?_) (forall_fin3_cg ?_ ?_ ?_)
      (forall_fin3_cg ?_ ?_ ?_) <;>
    (simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte];
     field_simp [hy_pos.ne']; simp only [hy2, hy4, hy8]; ring)

/-- Universal criterion for `HasStandardAFEndDecay3 g k` whenever `g` agrees on `{‖x‖ > R₀ / 2}`
with `conformalMetric3 Ψ` (with `O(u⁻¹)`, `O(u⁻²)`, `O(u⁻³)` decay of `Ψ - 1`, `Ψ'`, `Ψ''`) and
`k` has `O(‖x‖⁻²)` / `O(‖x‖⁻³)` Cartesian decay on `{‖x‖ ≥ R₀}`. -/
lemma hasStandardAFEndDecay3_of_conformal_eqOn
    {g k : Sym2Field3} {Ψ : ℝ → ℝ} {R₀ C₀ : ℝ}
    (hR₀ : 0 < R₀) (hC₀ : 0 < C₀)
    (hg_eq : ∀ z : Vec3, R₀ / 2 < ‖z‖ → g z = conformalMetric3 Ψ z)
    (hΨ_c2 : ∀ u : ℝ, R₀ ≤ u → ContDiffAt ℝ 2 Ψ u)
    (hΨ0 : ∀ u : ℝ, R₀ ≤ u → |Ψ u - 1| ≤ C₀ * u⁻¹)
    (hΨ1 : ∀ u : ℝ, R₀ ≤ u → |deriv Ψ u| ≤ C₀ * (u ^ 2)⁻¹)
    (hΨ2 : ∀ u : ℝ, R₀ ≤ u → |deriv (deriv Ψ) u| ≤ C₀ * (u ^ 3)⁻¹)
    (hk0 : ∀ x : Vec3, R₀ ≤ ‖x‖ → ∀ i j : Fin 3, |k x i j| ≤ C₀ * (‖x‖ ^ 2)⁻¹)
    (hk1 : ∀ x : Vec3, R₀ ≤ ‖x‖ → ∀ i j a : Fin 3,
      |pderiv3 a (fun z => k z i j) x| ≤ C₀ * (‖x‖ ^ 3)⁻¹) :
    HasStandardAFEndDecay3 g k := by
  refine ⟨R₀, 3 * C₀, hR₀, by positivity, fun x hx i j => ?_⟩
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR₀ hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hx_half : R₀ / 2 < ‖x‖ := by linarith
  have hopen : IsOpen {z : Vec3 | R₀ / 2 < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hev_g : (fun z => g z i j) =ᶠ[𝓝 x] (fun z => conformalMetric3 Ψ z i j) := by
    filter_upwards [hopen.mem_nhds hx_half] with z hz
    rw [hg_eq z hz]
  have hev_dg : ∀ b : Fin 3,
      pderiv3 b (fun z => g z i j) =ᶠ[𝓝 x] pderiv3 b (fun z => conformalMetric3 Ψ z i j) := by
    intro b
    filter_upwards [hopen.mem_nhds hx_half] with z hz
    have hev_z : (fun w => g w i j) =ᶠ[𝓝 z] (fun w => conformalMetric3 Ψ w i j) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [hg_eq w hw]
    exact pderiv3_eq_of_eventuallyEq hev_z b
  have hΨx : ContDiffAt ℝ 2 Ψ ‖x‖ := hΨ_c2 ‖x‖ hx
  have hdΨx : DifferentiableAt ℝ Ψ ‖x‖ := hΨx.differentiableAt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hg_eq x hx_half, conformalMetric3_apply]
    unfold euclidMetric3
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact (hΨ0 ‖x‖ hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · simp only [hij, ↓reduceIte, sub_zero, abs_zero]
      positivity
  · intro a
    rw [pderiv3_eq_of_eventuallyEq hev_g a, pderiv3_conformalMetric3_entry a i j hx_ne hdΨx]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, abs_mul, abs_div, abs_of_pos hx_pos]
      have hcoord : |x a| / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (abs_coord_le_norm3 x a)
      calc |deriv Ψ ‖x‖| * (|x a| / ‖x‖)
          ≤ (C₀ * (‖x‖ ^ 2)⁻¹) * 1 :=
            mul_le_mul (hΨ1 ‖x‖ hx) hcoord (by positivity) (by positivity)
        _ ≤ 3 * C₀ * (‖x‖ ^ 2)⁻¹ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · simp only [hij, ↓reduceIte, abs_zero]
      positivity
  · intro a b
    rw [pderiv3_eq_of_eventuallyEq (hev_dg b) a]
    by_cases hij : i = j
    · have hfn : (fun z => conformalMetric3 Ψ z i j) = fun z => Ψ ‖z‖ := by
        ext z; simp [conformalMetric3_apply, hij]
      rw [hfn, pderiv3_pderiv3_radial a b hx_ne hΨx]
      have ha_le := abs_coord_le_norm3 x a
      have hb_le := abs_coord_le_norm3 x b
      have hab_le : |x a * x b| ≤ ‖x‖ ^ 2 := by
        rw [abs_mul]
        calc |x a| * |x b| ≤ ‖x‖ * ‖x‖ :=
              mul_le_mul ha_le hb_le (abs_nonneg _) hx_pos.le
          _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
      have ht1 : |(deriv (deriv Ψ) ‖x‖ / ‖x‖ ^ 2 - deriv Ψ ‖x‖ / ‖x‖ ^ 3) * (x a * x b)| ≤
          2 * C₀ * (‖x‖ ^ 3)⁻¹ := by
        rw [abs_mul]
        have hdiff : |deriv (deriv Ψ) ‖x‖ / ‖x‖ ^ 2 - deriv Ψ ‖x‖ / ‖x‖ ^ 3| ≤
            2 * C₀ / ‖x‖ ^ 5 := by
          have hp2 : |deriv (deriv Ψ) ‖x‖ / ‖x‖ ^ 2| ≤ C₀ / ‖x‖ ^ 5 := by
            rw [abs_div, abs_of_pos (pow_pos hx_pos 2),
              div_le_div_iff₀ (pow_pos hx_pos 2) (pow_pos hx_pos 5)]
            have h2 := hΨ2 ‖x‖ hx
            rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx_pos 3)] at h2
            nlinarith [pow_pos hx_pos 2]
          have hp1 : |deriv Ψ ‖x‖ / ‖x‖ ^ 3| ≤ C₀ / ‖x‖ ^ 5 := by
            rw [abs_div, abs_of_pos (pow_pos hx_pos 3),
              div_le_div_iff₀ (pow_pos hx_pos 3) (pow_pos hx_pos 5)]
            have h1 := hΨ1 ‖x‖ hx
            rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx_pos 2)] at h1
            nlinarith [pow_pos hx_pos 3]
          have h2C : C₀ / ‖x‖ ^ 5 + C₀ / ‖x‖ ^ 5 = 2 * C₀ / ‖x‖ ^ 5 := by ring
          exact (abs_sub _ _).trans (by linarith)
        calc |deriv (deriv Ψ) ‖x‖ / ‖x‖ ^ 2 - deriv Ψ ‖x‖ / ‖x‖ ^ 3| * |x a * x b|
            ≤ (2 * C₀ / ‖x‖ ^ 5) * ‖x‖ ^ 2 :=
              mul_le_mul hdiff hab_le (abs_nonneg _) (by positivity)
          _ = 2 * C₀ * (‖x‖ ^ 3)⁻¹ := by field_simp [hx_pos.ne']
      have ht2 : |(deriv Ψ ‖x‖ / ‖x‖) * (if b = a then 1 else 0)| ≤ C₀ * (‖x‖ ^ 3)⁻¹ := by
        split_ifs
        · rw [mul_one, abs_div, abs_of_pos hx_pos]
          calc |deriv Ψ ‖x‖| / ‖x‖ ≤ (C₀ * (‖x‖ ^ 2)⁻¹) / ‖x‖ :=
                div_le_div_of_nonneg_right (hΨ1 ‖x‖ hx) hx_pos.le
            _ = C₀ * (‖x‖ ^ 3)⁻¹ := by field_simp [hx_pos.ne']
        · rw [mul_zero, abs_zero]; positivity
      exact (abs_add_le _ _).trans (by linarith)
    · have hfn : (fun z => conformalMetric3 Ψ z i j) = fun _ => 0 := by
        ext z; simp [conformalMetric3_apply, hij]
      have h0 : pderiv3 b (fun _ : Vec3 => (0 : ℝ)) = fun _ => 0 := by
        ext z; exact pderiv3_const b 0 z
      rw [hfn, h0, pderiv3_const, abs_zero]
      positivity
  · exact (hk0 x hx i j).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro a
    exact (hk1 x hx i j a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Bounds on `(kelvinPullbackSym2_3 c k)(y)` and its first partial derivatives for `‖y‖ ≥ R₀`
whenever `|k(x)| ≤ C_k / ‖x‖²` and `|∂ k(x)| ≤ C_k / ‖x‖³` on `0 < ‖x‖ ≤ 2 c² / R₀`. -/
lemma kelvinPullbackSym2_3_decay_bounds
    {k : Sym2Field3} {c R₀ C_k : ℝ}
    (hc : 0 < c) (hR₀ : 0 < R₀) (hCk : 0 ≤ C_k)
    (hk_diff : ∀ x : Vec3, x ≠ 0 → ‖x‖ ≤ 2 * c ^ 2 / R₀ →
      ∀ a b : Fin 3, DifferentiableAt ℝ (fun z => k z a b) x)
    (hk0 : ∀ x : Vec3, x ≠ 0 → ‖x‖ ≤ 2 * c ^ 2 / R₀ →
      ∀ a b : Fin 3, |k x a b| ≤ C_k / ‖x‖ ^ 2)
    (hk1 : ∀ x : Vec3, x ≠ 0 → ‖x‖ ≤ 2 * c ^ 2 / R₀ →
      ∀ a b d : Fin 3, |pderiv3 d (fun z => k z a b) x| ≤ C_k / ‖x‖ ^ 3) :
    (∀ y : Vec3, R₀ ≤ ‖y‖ → ∀ i j : Fin 3,
      |kelvinPullbackSym2_3 c k y i j| ≤ (1485 * C_k) * (‖y‖ ^ 2)⁻¹) ∧
    (∀ y : Vec3, R₀ ≤ ‖y‖ → ∀ i j m : Fin 3,
      |pderiv3 m (fun z => kelvinPullbackSym2_3 c k z i j) y| ≤
        (1485 * C_k) * (‖y‖ ^ 3)⁻¹) := by
  constructor
  · intro y hy i j
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR₀ hy
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hx_ne : kelvinInversion3 c y ≠ 0 := kelvinInversion3_ne_zero hc hy_ne
    have hx_norm : ‖kelvinInversion3 c y‖ = c ^ 2 / ‖y‖ := kelvinInversion3_norm hc hy_ne
    have hx_le : ‖kelvinInversion3 c y‖ ≤ 2 * c ^ 2 / R₀ := by
      rw [hx_norm, div_le_div_iff₀ hy_pos hR₀]
      nlinarith [pow_pos hc 2]
    unfold kelvinPullbackSym2_3
    simp only [Matrix.of_apply]
    have hterm : ∀ a b : Fin 3,
        |pderiv3 i (fun z => kelvinInversion3 c z a) y *
          pderiv3 j (fun z => kelvinInversion3 c z b) y *
          k (kelvinInversion3 c y) a b| ≤ 9 * C_k * (‖y‖ ^ 2)⁻¹ := by
      intro a b
      rw [abs_mul, abs_mul]
      have h1 := abs_pderiv3_kelvinInversion3_le (c := c) i a hy_ne
      have h2 := abs_pderiv3_kelvinInversion3_le (c := c) j b hy_ne
      have h3 := hk0 (kelvinInversion3 c y) hx_ne hx_le a b
      rw [hx_norm] at h3
      calc |pderiv3 i (fun z => kelvinInversion3 c z a) y| *
            |pderiv3 j (fun z => kelvinInversion3 c z b) y| *
            |k (kelvinInversion3 c y) a b|
          ≤ ((3 * c ^ 2 / ‖y‖ ^ 2) * (3 * c ^ 2 / ‖y‖ ^ 2)) * (C_k / (c ^ 2 / ‖y‖) ^ 2) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
              (abs_nonneg _) (by positivity)
        _ = 9 * C_k * (‖y‖ ^ 2)⁻¹ := by field_simp [hc.ne', hy_pos.ne']; ring
    have hsum1 : |∑ a : Fin 3, ∑ b : Fin 3,
        pderiv3 i (fun z => kelvinInversion3 c z a) y *
          pderiv3 j (fun z => kelvinInversion3 c z b) y *
          k (kelvinInversion3 c y) a b| ≤
        ∑ _a : Fin 3, ∑ _b : Fin 3, (9 * C_k * (‖y‖ ^ 2)⁻¹) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm a b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
    norm_num at hsum1
    have hle81 : 81 * C_k * (‖y‖ ^ 2)⁻¹ ≤ 1485 * C_k * (‖y‖ ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · intro y hy i j m
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR₀ hy
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
    have hx_ne : kelvinInversion3 c y ≠ 0 := kelvinInversion3_ne_zero hc hy_ne
    have hx_norm : ‖kelvinInversion3 c y‖ = c ^ 2 / ‖y‖ := kelvinInversion3_norm hc hy_ne
    have hx_le : ‖kelvinInversion3 c y‖ ≤ 2 * c ^ 2 / R₀ := by
      rw [hx_norm, div_le_div_iff₀ hy_pos hR₀]
      nlinarith [pow_pos hc 2]
    have hfn : (fun z => kelvinPullbackSym2_3 c k z i j) =
        fun z => ∑ a : Fin 3, ∑ b : Fin 3,
          (pderiv3 i (fun w => kelvinInversion3 c w a) z *
            pderiv3 j (fun w => kelvinInversion3 c w b) z) *
          k (kelvinInversion3 c z) a b := by
      ext z; simp [kelvinPullbackSym2_3]
    have hdiff_p : ∀ l d : Fin 3,
        DifferentiableAt ℝ (pderiv3 l (fun w => kelvinInversion3 c w d)) y := by
      intro l d
      let G : Vec3 → ℝ := fun z =>
        (c ^ 2 * (radSqP3 z)⁻¹) * (if d = l then 1 else 0) -
        (2 * c ^ 2 * ((radSqP3 z) ^ 2)⁻¹) * (z l * z d)
      have hev : pderiv3 l (fun w => kelvinInversion3 c w d) =ᶠ[𝓝 y] G := by
        filter_upwards [isOpen_puncturedSpace3.mem_nhds hy_ne] with z hz
        rw [pderiv3_kelvinInversion3 l d hz]
        dsimp [G]; rw [radSqP3_eq_norm_sq]
        field_simp [(norm_pos_iff.mpr hz).ne']
      have hG_diff : DifferentiableAt ℝ G y := by
        dsimp [G]
        have hq := (radSqP3_pos hy_ne).ne'
        exact (((differentiableAt_const (c ^ 2)).fun_mul
          ((differentiableAt_radSqP3 y).inv hq)).fun_mul (differentiableAt_const _)).fun_sub
          (((differentiableAt_const (2 * c ^ 2)).fun_mul
            (((differentiableAt_radSqP3 y).pow 2).inv (pow_ne_zero 2 hq))).fun_mul
            ((hasFDerivAt_coord3 l y).differentiableAt.fun_mul
              (hasFDerivAt_coord3 d y).differentiableAt))
      exact hG_diff.congr_of_eventuallyEq hev
    have hdiff_k : ∀ a b : Fin 3,
        DifferentiableAt ℝ (fun z => k (kelvinInversion3 c z) a b) y :=
      fun a b => (hk_diff _ hx_ne hx_le a b).comp y (differentiableAt_kelvinInversion3 hy_ne)
    rw [hfn, pderiv3_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hdiff_p i a).fun_mul (hdiff_p j b)).fun_mul (hdiff_k a b)) m]
    have hterm : ∀ a b : Fin 3,
        |pderiv3 m (fun z =>
          (pderiv3 i (fun w => kelvinInversion3 c w a) z *
            pderiv3 j (fun w => kelvinInversion3 c w b) z) *
          k (kelvinInversion3 c z) a b) y| ≤ 165 * C_k * (‖y‖ ^ 3)⁻¹ := by
      intro a b
      rw [pderiv3_mul ((hdiff_p i a).fun_mul (hdiff_p j b)) (hdiff_k a b) m,
        pderiv3_mul (hdiff_p i a) (hdiff_p j b) m,
        pderiv3_comp_vec3 (hk_diff _ hx_ne hx_le a b) (differentiableAt_kelvinInversion3 hy_ne) m]
      have h_ia := abs_pderiv3_kelvinInversion3_le (c := c) i a hy_ne
      have h_jb := abs_pderiv3_kelvinInversion3_le (c := c) j b hy_ne
      have h_mia := abs_pderiv3_pderiv3_kelvinInversion3_le (c := c) m i a hy_ne
      have h_mjb := abs_pderiv3_pderiv3_kelvinInversion3_le (c := c) m j b hy_ne
      have hk_val := hk0 (kelvinInversion3 c y) hx_ne hx_le a b
      rw [hx_norm] at hk_val
      have hs1 : |(pderiv3 m (pderiv3 i (fun w => kelvinInversion3 c w a)) y *
            pderiv3 j (fun w => kelvinInversion3 c w b) y +
          pderiv3 i (fun w => kelvinInversion3 c w a) y *
            pderiv3 m (pderiv3 j (fun w => kelvinInversion3 c w b)) y) *
          k (kelvinInversion3 c y) a b| ≤ 84 * C_k * (‖y‖ ^ 3)⁻¹ := by
        rw [abs_mul]
        have h12 : |pderiv3 m (pderiv3 i (fun w => kelvinInversion3 c w a)) y *
              pderiv3 j (fun w => kelvinInversion3 c w b) y +
            pderiv3 i (fun w => kelvinInversion3 c w a) y *
              pderiv3 m (pderiv3 j (fun w => kelvinInversion3 c w b)) y| ≤
            84 * c ^ 4 / ‖y‖ ^ 5 := by
          have hp1 : |pderiv3 m (pderiv3 i (fun w => kelvinInversion3 c w a)) y *
              pderiv3 j (fun w => kelvinInversion3 c w b) y| ≤ 42 * c ^ 4 / ‖y‖ ^ 5 := by
            rw [abs_mul]
            calc |pderiv3 m (pderiv3 i (fun w => kelvinInversion3 c w a)) y| *
                  |pderiv3 j (fun w => kelvinInversion3 c w b) y|
                ≤ (14 * c ^ 2 / ‖y‖ ^ 3) * (3 * c ^ 2 / ‖y‖ ^ 2) :=
                  mul_le_mul h_mia h_jb (abs_nonneg _) (by positivity)
              _ = 42 * c ^ 4 / ‖y‖ ^ 5 := by field_simp [hy_pos.ne']; ring
          have hp2 : |pderiv3 i (fun w => kelvinInversion3 c w a) y *
              pderiv3 m (pderiv3 j (fun w => kelvinInversion3 c w b)) y| ≤ 42 * c ^ 4 / ‖y‖ ^ 5 := by
            rw [abs_mul]
            calc |pderiv3 i (fun w => kelvinInversion3 c w a) y| *
                  |pderiv3 m (pderiv3 j (fun w => kelvinInversion3 c w b)) y|
                ≤ (3 * c ^ 2 / ‖y‖ ^ 2) * (14 * c ^ 2 / ‖y‖ ^ 3) :=
                  mul_le_mul h_ia h_mjb (abs_nonneg _) (by positivity)
              _ = 42 * c ^ 4 / ‖y‖ ^ 5 := by field_simp [hy_pos.ne']; ring
          have h84 : 42 * c ^ 4 / ‖y‖ ^ 5 + 42 * c ^ 4 / ‖y‖ ^ 5 = 84 * c ^ 4 / ‖y‖ ^ 5 := by
            ring
          exact (abs_add_le _ _).trans (by linarith)
        calc |pderiv3 m (pderiv3 i (fun w => kelvinInversion3 c w a)) y *
                pderiv3 j (fun w => kelvinInversion3 c w b) y +
              pderiv3 i (fun w => kelvinInversion3 c w a) y *
                pderiv3 m (pderiv3 j (fun w => kelvinInversion3 c w b)) y| *
              |k (kelvinInversion3 c y) a b|
            ≤ (84 * c ^ 4 / ‖y‖ ^ 5) * (C_k / (c ^ 2 / ‖y‖) ^ 2) :=
              mul_le_mul h12 hk_val (abs_nonneg _) (by positivity)
          _ = 84 * C_k * (‖y‖ ^ 3)⁻¹ := by field_simp [hc.ne', hy_pos.ne']
      have hs2 : |(pderiv3 i (fun w => kelvinInversion3 c w a) y *
            pderiv3 j (fun w => kelvinInversion3 c w b) y) *
          (∑ d : Fin 3, pderiv3 d (fun z => k z a b) (kelvinInversion3 c y) *
            jacobianMat3 (kelvinInversion3 c) y d m)| ≤ 81 * C_k * (‖y‖ ^ 3)⁻¹ := by
        rw [abs_mul, abs_mul]
        have hsum_d : |∑ d : Fin 3, pderiv3 d (fun z => k z a b) (kelvinInversion3 c y) *
            jacobianMat3 (kelvinInversion3 c) y d m| ≤ 9 * C_k * ‖y‖ / c ^ 4 := by
          have hd_each : ∀ d : Fin 3,
              |pderiv3 d (fun z => k z a b) (kelvinInversion3 c y) *
                jacobianMat3 (kelvinInversion3 c) y d m| ≤ 3 * C_k * ‖y‖ / c ^ 4 := by
            intro d
            rw [abs_mul]
            have hkd := hk1 (kelvinInversion3 c y) hx_ne hx_le a b d
            rw [hx_norm] at hkd
            have hjd : |jacobianMat3 (kelvinInversion3 c) y d m| ≤ 3 * c ^ 2 / ‖y‖ ^ 2 :=
              abs_pderiv3_kelvinInversion3_le (c := c) m d hy_ne
            calc |pderiv3 d (fun z => k z a b) (kelvinInversion3 c y)| *
                  |jacobianMat3 (kelvinInversion3 c) y d m|
                ≤ (C_k / (c ^ 2 / ‖y‖) ^ 3) * (3 * c ^ 2 / ‖y‖ ^ 2) :=
                  mul_le_mul hkd hjd (abs_nonneg _) (by positivity)
              _ = 3 * C_k * ‖y‖ / c ^ 4 := by field_simp [hc.ne', hy_pos.ne']
          have hs := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hd_each d)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
          norm_num at hs
          have h9 : 3 * (3 * C_k * ‖y‖ / c ^ 4) = 9 * C_k * ‖y‖ / c ^ 4 := by ring
          linarith
        calc |pderiv3 i (fun w => kelvinInversion3 c w a) y| *
              |pderiv3 j (fun w => kelvinInversion3 c w b) y| *
              |∑ d : Fin 3, pderiv3 d (fun z => k z a b) (kelvinInversion3 c y) *
                jacobianMat3 (kelvinInversion3 c) y d m|
            ≤ ((3 * c ^ 2 / ‖y‖ ^ 2) * (3 * c ^ 2 / ‖y‖ ^ 2)) * (9 * C_k * ‖y‖ / c ^ 4) :=
              mul_le_mul (mul_le_mul h_ia h_jb (abs_nonneg _) (by positivity)) hsum_d
                (abs_nonneg _) (by positivity)
          _ = 81 * C_k * (‖y‖ ^ 3)⁻¹ := by field_simp [hc.ne', hy_pos.ne']; ring
      exact (abs_add_le _ _).trans (by linarith)
    have hsum_all : |∑ a : Fin 3, pderiv3 m (fun z => ∑ b : Fin 3,
        (pderiv3 i (fun w => kelvinInversion3 c w a) z *
          pderiv3 j (fun w => kelvinInversion3 c w b) z) *
        k (kelvinInversion3 c z) a b) y| ≤
        ∑ _a : Fin 3, ∑ _b : Fin 3, (165 * C_k * (‖y‖ ^ 3)⁻¹) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [pderiv3_sum Finset.univ (fun b _ =>
        ((hdiff_p i a).fun_mul (hdiff_p j b)).fun_mul (hdiff_k a b)) m]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hterm a b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    norm_num at hsum_all
    linarith


/-! ### 5. Metric / Hopf–Rinow completeness of `conformalMetric3 Φ` on `ℝ³ \ {0}` -/

private lemma inner_vec3_eq_sum (a b : Vec3) :
    @inner ℝ Vec3 _ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Every pair of points `x, y ∈ ℝ³ \ {0}` is connected by an admissible `C¹` path in `ℝ³ \ {0}`. -/
lemma exists_admissiblePathP3 {x y : Vec3}
    (hx : x ∈ puncturedSpace3) (hy : y ∈ puncturedSpace3) :
    ∃ γ : ℝ → Vec3, IsAdmissiblePathP3 x y γ := by
  by_cases hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ 0
  · refine ⟨fun t => (1 - t) • x + t • y, ?_, by simp, by simp, hseg⟩
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  · push Not at hseg
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hseg
    have ht₀_ne0 : t₀ ≠ 0 := by
      intro h0; subst h0; simp at ht₀_eq; exact hx ht₀_eq
    let v : Vec3 :=
      if x 0 = 0 ∧ x 1 = 0 then basisVec3 0 else vec3Of (-x 1) (x 0) 0
    have hv_ne : v ≠ 0 := by
      dsimp [v]
      split_ifs with h01
      · intro h; have := congr_arg (fun z : Vec3 => z 0) h
        simp [basisVec3_apply] at this
      · intro h
        have h1 : x 1 = 0 := by
          have := congr_arg (fun z : Vec3 => z 0) h; simp at this; exact this
        have h0 : x 0 = 0 := by
          have := congr_arg (fun z : Vec3 => z 1) h; simp at this; exact this
        exact h01 ⟨h0, h1⟩
    have hxv : @inner ℝ Vec3 _ x v = 0 := by
      dsimp [v]
      split_ifs with h01
      · rw [inner_vec3_eq_sum]; simp [basisVec3_apply, h01.1]
      · rw [inner_vec3_eq_sum]; simp; ring
    have hyv : @inner ℝ Vec3 _ y v = 0 := by
      have hy_eq : y = (-((1 - t₀) / t₀)) • x := by
        have h1 : t₀ • y = (-(1 - t₀)) • x := by
          calc t₀ • y = ((1 - t₀) • x + t₀ • y) - (1 - t₀) • x := by abel
            _ = 0 - (1 - t₀) • x := by rw [ht₀_eq]
            _ = -((1 - t₀) • x) := zero_sub _
            _ = (-(1 - t₀)) • x := (neg_smul _ _).symm
        calc y = t₀⁻¹ • (t₀ • y) := (inv_smul_smul₀ ht₀_ne0 y).symm
          _ = t₀⁻¹ • ((-(1 - t₀)) • x) := by rw [h1]
          _ = (-((1 - t₀) / t₀)) • x := by rw [smul_smul]; congr 1; ring
      rw [hy_eq, real_inner_smul_left, hxv, mul_zero]
    refine ⟨fun t => (1 - t) • x + t • y + (t * (1 - t)) • v, ?_,
      by simp, by simp, fun t ht => ?_⟩
    · exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)).add
        ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_gt0
      · simpa using hx
      · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
        · simpa using hy
        · intro hzero
          dsimp at hzero
          have hinner : @inner ℝ Vec3 _
              ((1 - t) • x + t • y + (t * (1 - t)) • v) v =
              t * (1 - t) * ‖v‖ ^ 2 := by
            rw [inner_add_left, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
              hxv, hyv]
            ring
          rw [hzero, inner_zero_left] at hinner
          have hpos : 0 < t * (1 - t) * ‖v‖ ^ 2 :=
            mul_pos (mul_pos ht_gt0 (sub_pos.mpr ht_lt1)) (pow_pos (norm_pos_iff.mpr hv_ne) 2)
          linarith

lemma riemannianSpeed3_conformalMetric3
    {Φ : ℝ → ℝ} {γ : ℝ → Vec3} {t : ℝ}
    (hΦ : 0 ≤ Φ ‖γ t‖) (hγ : DifferentiableAt ℝ γ t) :
    riemannianSpeed3 (conformalMetric3 Φ) γ t = Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖ := by
  have hcoord : ∀ i : Fin 3, deriv (fun s => γ s i) t = (deriv γ t) i :=
    fun i => ((coordCLM3 i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
  unfold riemannianSpeed3
  simp_rw [conformalMetric3_apply, hcoord]
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (if i = j then Φ ‖γ t‖ else 0) * (deriv γ t) i * (deriv γ t) j) =
      Φ ‖γ t‖ * ‖deriv γ t‖ ^ 2 := by
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [norm_sq_eq_sum_fin3 (deriv γ t)]
    ring
  rw [hsum, Real.sqrt_mul hΦ, Real.sqrt_sq (norm_nonneg _)]

lemma bddBelow_riemannianPathLengths3 (g : Sym2Field3) (x y : Vec3) :
    BddBelow {L : ℝ | ∃ γ : ℝ → Vec3, IsAdmissiblePathP3 x y γ ∧ L = riemannianPathLength3 g γ} := by
  refine ⟨0, ?_⟩
  rintro L ⟨γ, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _

lemma riemannianDistP3_nonneg (g : Sym2Field3) {x y : Vec3}
    (hx : x ∈ puncturedSpace3) (hy : y ∈ puncturedSpace3) :
    0 ≤ riemannianDistP3 g x y := by
  obtain ⟨γ₀, hγ₀⟩ := exists_admissiblePathP3 hx hy
  refine le_csInf ⟨riemannianPathLength3 g γ₀, γ₀, hγ₀, rfl⟩ ?_
  rintro L ⟨γ, _, rfl⟩
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _

private lemma hasDerivAt_norm_comp_path {γ : ℝ → Vec3} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hne : γ t ≠ 0) :
    HasDerivAt (fun s => ‖γ s‖) (@inner ℝ Vec3 _ (γ t) (deriv γ t) / ‖γ t‖) t := by
  have hcoord : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) ((deriv γ t) i) t :=
    fun i => (coordCLM3 i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hrad : HasDerivAt (fun s => radSqP3 (γ s))
      (2 * (γ t 0 * (deriv γ t) 0 + γ t 1 * (deriv γ t) 1 + γ t 2 * (deriv γ t) 2)) t := by
    unfold radSqP3
    convert (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2) using 1
    ring
  have heq : (fun s => ‖γ s‖) = Real.sqrt ∘ fun s => radSqP3 (γ s) := by
    ext s; exact norm_eq_sqrt_radSqP3 (γ s)
  rw [heq]
  have hcomp := (Real.hasDerivAt_sqrt (radSqP3_pos hne).ne').comp t hrad
  convert hcomp using 1
  rw [← norm_eq_sqrt_radSqP3 (γ t), inner_vec3_eq_sum]
  have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
  field_simp [hpos.ne']

/-- Universal metric / Hopf–Rinow completeness theorem for `conformalMetric3 Φ` on `ℝ³ \ {0}`:
if `Φ` is continuous on `(0, ∞)`, bounded below by `c₁ / u²` on `(0, 1]` (`c₁ > 0`), and bounded
below by `c₂ > 0` on `[1, ∞)`, then `(ℝ³ \ {0}, conformalMetric3 Φ)` is geodesically complete. -/
theorem isGeodesicallyCompleteP3_conformalMetric3
    {Φ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hcont : ContinuousOn Φ (Ioi 0))
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h_in : ∀ u : ℝ, 0 < u → u ≤ 1 → c₁ / u ^ 2 ≤ Φ u)
    (h_out : ∀ u : ℝ, 1 ≤ u → c₂ ≤ Φ u) :
    IsGeodesicallyCompleteP3 (conformalMetric3 Φ) := by
  let g := conformalMetric3 Φ
  let c₀ : ℝ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  let a : ℝ := Real.sqrt c₀ / 2
  have ha : 0 < a := by positivity
  let ψ : ℝ → ℝ := fun u => a * (Real.log u + u)
  have hΦ_ge_c0 : ∀ u : ℝ, 0 < u → c₀ ≤ Φ u := by
    intro u hu
    rcases le_or_gt u 1 with hle1 | hgt1
    · have hc1_le : c₁ ≤ c₁ / u ^ 2 := by
        rw [le_div_iff₀ (pow_pos hu 2)]
        have hu2 : u ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact (min_le_left c₁ c₂).trans (hc1_le.trans (h_in u hu hle1))
    · exact (min_le_right c₁ c₂).trans (h_out u hgt1.le)
  have hψ_deriv_le : ∀ u : ℝ, 0 < u → a * (u⁻¹ + 1) ≤ Real.sqrt (Φ u) := by
    intro u hu
    apply Real.le_sqrt_of_sq_le
    have ha_sq : a ^ 2 = c₀ / 4 := by
      dsimp [a]; rw [div_pow, Real.sq_sqrt hc₀.le]; norm_num
    have hrew : (a * (u⁻¹ + 1)) ^ 2 = (c₀ / 4) * (u⁻¹ + 1) ^ 2 := by
      rw [mul_pow, ha_sq]
    rw [hrew]
    rcases le_or_gt u 1 with hle1 | hgt1
    · have hinv : 1 ≤ u⁻¹ := one_le_inv₀ hu |>.mpr hle1
      have hsum_le : (u⁻¹ + 1) ^ 2 ≤ 4 / u ^ 2 := by
        have hpos_inv : 0 < u⁻¹ := inv_pos.mpr hu
        have h2 : u⁻¹ + 1 ≤ 2 * u⁻¹ := by linarith
        calc (u⁻¹ + 1) ^ 2 ≤ (2 * u⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
          _ = 4 / u ^ 2 := by field_simp [hu.ne']; ring
      calc (c₀ / 4) * (u⁻¹ + 1) ^ 2 ≤ (c₀ / 4) * (4 / u ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = c₀ / u ^ 2 := by ring
        _ ≤ c₁ / u ^ 2 := div_le_div_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg u)
        _ ≤ Φ u := h_in u hu hle1
    · have hinv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt1.le
      have hsum_le : (u⁻¹ + 1) ^ 2 ≤ 4 := by
        have h2 : u⁻¹ + 1 ≤ 2 := by linarith
        have hpos_inv : 0 ≤ u⁻¹ + 1 := by positivity
        calc (u⁻¹ + 1) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hpos_inv h2 2
          _ = 4 := by norm_num
      calc (c₀ / 4) * (u⁻¹ + 1) ^ 2 ≤ (c₀ / 4) * 4 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = c₀ := by ring
        _ ≤ c₂ := min_le_right c₁ c₂
        _ ≤ Φ u := h_out u hgt1.le
  -- Step 1: Universal lower bounds on `riemannianDistP3 g x y`
  have hdist_lower : ∀ x y : Vec3, x ∈ puncturedSpace3 → y ∈ puncturedSpace3 →
      Real.sqrt c₀ * ‖y - x‖ ≤ riemannianDistP3 g x y ∧
      |ψ ‖y‖ - ψ ‖x‖| ≤ riemannianDistP3 g x y := by
    intro x y hx hy
    obtain ⟨γ₀, hγ₀⟩ := exists_admissiblePathP3 hx hy
    have hpath : ∀ γ : ℝ → Vec3, IsAdmissiblePathP3 x y γ →
        Real.sqrt c₀ * ‖y - x‖ ≤ riemannianPathLength3 g γ ∧
        |ψ ‖y‖ - ψ ‖x‖| ≤ riemannianPathLength3 g γ := by
      intro γ ⟨hγ_c1, hγ0, hγ1, hγ_punc⟩
      have hγ_cont : Continuous γ := hγ_c1.continuous
      have hγ'_cont : Continuous (deriv γ) := hγ_c1.continuous_deriv le_rfl
      have hγ_diff : ∀ t : ℝ, DifferentiableAt ℝ γ t :=
        fun t => (hγ_c1.contDiffAt.differentiableAt one_ne_zero)
      have hspeed_cont : ContinuousOn (fun t : ℝ => Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖)
          (Icc 0 1) := by
        have hΦ_comp : ContinuousOn (fun t : ℝ => Φ ‖γ t‖) (Icc 0 1) :=
          hcont.comp (continuous_norm.comp hγ_cont).continuousOn
            (fun t ht => norm_pos_iff.mpr (hγ_punc t ht))
        exact (Real.continuous_sqrt.comp_continuousOn hΦ_comp).mul
          (continuous_norm.comp hγ'_cont).continuousOn
      have hspeed_int : IntervalIntegrable (fun t : ℝ => Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖)
          volume 0 1 :=
        hspeed_cont.intervalIntegrable_of_Icc zero_le_one
      have hlen_eq : riemannianPathLength3 g γ =
          ∫ t in (0 : ℝ)..1, Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖ := by
        unfold riemannianPathLength3
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_punc t ht)
        exact riemannianSpeed3_conformalMetric3
          (hc₀.le.trans (hΦ_ge_c0 ‖γ t‖ hpos)) (hγ_diff t)
      rw [hlen_eq]
      constructor
      · by_cases hyx : y = x
        · subst hyx; simp only [sub_self, norm_zero, mul_zero]
          exact intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
        · have hnyx : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
          let e : Vec3 := (‖y - x‖⁻¹) • (y - x)
          have he_norm : ‖e‖ = 1 := by
            dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnyx),
              inv_mul_cancel₀ hnyx.ne']
          let f : ℝ → ℝ := fun t => @inner ℝ Vec3 _ (γ t) e
          let f' : ℝ → ℝ := fun t => @inner ℝ Vec3 _ (deriv γ t) e
          have hf_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
            intro t _
            have hcoord : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) ((deriv γ t) i) t :=
              fun i => (coordCLM3 i).hasFDerivAt.comp_hasDerivAt t (hγ_diff t).hasDerivAt
            have hfeq : f = fun s => γ s 0 * e 0 + γ s 1 * e 1 + γ s 2 * e 2 := by
              ext s; exact inner_vec3_eq_sum (γ s) e
            rw [hfeq]
            dsimp [f']
            rw [inner_vec3_eq_sum]
            exact (((hcoord 0).mul_const (e 0)).add ((hcoord 1).mul_const (e 1))).add
              ((hcoord 2).mul_const (e 2))
          have hf'_cont : Continuous f' := by
            have hfeq : f' = fun s => (deriv γ s) 0 * e 0 + (deriv γ s) 1 * e 1 +
                (deriv γ s) 2 * e 2 := by
              ext s; exact inner_vec3_eq_sum (deriv γ s) e
            rw [hfeq]
            exact (((((coordCLM3 0).continuous.comp hγ'_cont).mul continuous_const).add
              (((coordCLM3 1).continuous.comp hγ'_cont).mul continuous_const)).add
              (((coordCLM3 2).continuous.comp hγ'_cont).mul continuous_const))
          have hftc : ∫ t in (0 : ℝ)..1, f' t = f 1 - f 0 :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv
              (hf'_cont.intervalIntegrable 0 1)
          have hf_sub : f 1 - f 0 = ‖y - x‖ := by
            dsimp [f, e]
            rw [hγ1, hγ0, ← inner_sub_left, real_inner_smul_right,
              real_inner_self_eq_norm_sq]
            field_simp [hnyx.ne']
          have hnorm_int : IntervalIntegrable (fun t : ℝ => ‖deriv γ t‖) volume 0 1 :=
            (continuous_norm.comp hγ'_cont).intervalIntegrable 0 1
          have hle1 : ‖y - x‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
            rw [← hf_sub, ← hftc]
            refine intervalIntegral.integral_mono_on zero_le_one
              (hf'_cont.intervalIntegrable 0 1) hnorm_int fun t _ => ?_
            dsimp [f']
            calc @inner ℝ Vec3 _ (deriv γ t) e ≤ ‖deriv γ t‖ * ‖e‖ :=
                  real_inner_le_norm (deriv γ t) e
              _ = ‖deriv γ t‖ := by rw [he_norm, mul_one]
          calc Real.sqrt c₀ * ‖y - x‖
              ≤ Real.sqrt c₀ * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ :=
                mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg c₀)
            _ = ∫ t in (0 : ℝ)..1, Real.sqrt c₀ * ‖deriv γ t‖ :=
                (intervalIntegral.integral_const_mul _ _).symm
            _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖ := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (hnorm_int.const_mul _) hspeed_int fun t ht => ?_
                have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_punc t ht)
                exact mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_sqrt (hΦ_ge_c0 ‖γ t‖ hpos)) (norm_nonneg _)
      · let h : ℝ → ℝ := fun t => ψ ‖γ t‖
        let h' : ℝ → ℝ := fun t =>
          (a * ((‖γ t‖)⁻¹ + 1)) * (@inner ℝ Vec3 _ (γ t) (deriv γ t) / ‖γ t‖)
        have hh_cont : ContinuousOn h (Icc 0 1) := by
          intro t ht
          have hne : ‖γ t‖ ≠ 0 := (norm_pos_iff.mpr (hγ_punc t ht)).ne'
          have hψ_at : ContinuousAt ψ ‖γ t‖ :=
            (continuousAt_const.mul ((Real.continuousAt_log hne).add continuousAt_id))
          have hnorm_at : ContinuousAt (fun s : ℝ => ‖γ s‖) t :=
            (continuous_norm.comp hγ_cont).continuousAt
          exact (ContinuousAt.comp (g := ψ) (f := fun s : ℝ => ‖γ s‖) hψ_at
            hnorm_at).continuousWithinAt
        have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' t) t := by
          intro t ht
          have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
          have hne : γ t ≠ 0 := hγ_punc t hmem
          have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
          have hd_ψ : HasDerivAt ψ (a * ((‖γ t‖)⁻¹ + 1)) ‖γ t‖ :=
            ((Real.hasDerivAt_log hpos.ne').add (hasDerivAt_id ‖γ t‖)).const_mul a
          change HasDerivAt (ψ ∘ fun s => ‖γ s‖) (h' t) t
          exact hd_ψ.comp t (hasDerivAt_norm_comp_path (hγ_diff t) hne)
        have hh'_cont : ContinuousOn h' (Icc 0 1) := by
          have hnorm_cont : Continuous (fun s => ‖γ s‖) := continuous_norm.comp hγ_cont
          have hinner_cont : Continuous (fun s => @inner ℝ Vec3 _ (γ s) (deriv γ s)) := by
            have heq : (fun s => @inner ℝ Vec3 _ (γ s) (deriv γ s)) =
                fun s => γ s 0 * (deriv γ s) 0 + γ s 1 * (deriv γ s) 1 +
                  γ s 2 * (deriv γ s) 2 := by
              ext s; exact inner_vec3_eq_sum (γ s) (deriv γ s)
            rw [heq]
            exact (((((coordCLM3 0).continuous.comp hγ_cont).mul
              ((coordCLM3 0).continuous.comp hγ'_cont)).add
              (((coordCLM3 1).continuous.comp hγ_cont).mul
                ((coordCLM3 1).continuous.comp hγ'_cont))).add
              (((coordCLM3 2).continuous.comp hγ_cont).mul
                ((coordCLM3 2).continuous.comp hγ'_cont)))
          have hne_on : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≠ 0 :=
            fun t ht => (norm_pos_iff.mpr (hγ_punc t ht)).ne'
          exact (continuousOn_const.mul ((hnorm_cont.continuousOn.inv₀ hne_on).add
            continuousOn_const)).mul
            (hinner_cont.continuousOn.div hnorm_cont.continuousOn hne_on)
        have hh'_int : IntervalIntegrable h' volume 0 1 :=
          hh'_cont.intervalIntegrable_of_Icc zero_le_one
        have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hh_cont hh_deriv hh'_int
        have hh_sub : h 1 - h 0 = ψ ‖y‖ - ψ ‖x‖ := by dsimp [h]; rw [hγ1, hγ0]
        rw [← hh_sub, ← hftc]
        calc |∫ t in (0 : ℝ)..1, h' t|
            ≤ ∫ t in (0 : ℝ)..1, |h' t| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖ := by
              refine intervalIntegral.integral_mono_on zero_le_one hh'_int.abs hspeed_int
                fun t ht => ?_
              have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_punc t ht)
              dsimp [h']
              rw [abs_mul, abs_of_pos (by positivity : 0 < a * ((‖γ t‖)⁻¹ + 1)),
                abs_div, abs_of_pos hpos]
              have hcs : |@inner ℝ Vec3 _ (γ t) (deriv γ t)| / ‖γ t‖ ≤ ‖deriv γ t‖ := by
                rw [div_le_iff₀ hpos, mul_comm]
                exact abs_real_inner_le_norm (γ t) (deriv γ t)
              exact mul_le_mul (hψ_deriv_le ‖γ t‖ hpos) hcs (by positivity)
                (Real.sqrt_nonneg _)
    exact ⟨le_csInf ⟨riemannianPathLength3 g γ₀, γ₀, hγ₀, rfl⟩
        (fun L ⟨γ, hγ, hL⟩ => hL ▸ (hpath γ hγ).1),
      le_csInf ⟨riemannianPathLength3 g γ₀, γ₀, hγ₀, rfl⟩
        (fun L ⟨γ, hγ, hL⟩ => hL ▸ (hpath γ hγ).2)⟩
  -- Step 2: Convergence of every `d_g`-Cauchy sequence in `puncturedSpace3`
  intro u hu_punc hu_cauchy
  have hsqrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hu_ecauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu_cauchy (Real.sqrt c₀ * ε) (mul_pos hsqrt_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := (hdist_lower (u n) (u m) (hu_punc n) (hu_punc m)).1
    have h2 := hN n hn m hm
    have hlt : Real.sqrt c₀ * ‖u m - u n‖ < Real.sqrt c₀ * ε := lt_of_le_of_lt h1 h2
    exact lt_of_mul_lt_mul_left hlt hsqrt_pos.le
  obtain ⟨x, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hu_ecauchy
  -- Show `x ∈ puncturedSpace3` via the `ψ` barrier
  obtain ⟨N₁, hN₁⟩ := hu_cauchy 1 one_pos
  let B : ℝ := ψ ‖u N₁‖ - 1
  let r_min : ℝ := min 1 (Real.exp (B / a - 1))
  have hr_min_pos : 0 < r_min := lt_min one_pos (Real.exp_pos _)
  have hu_ge_rmin : ∀ n : ℕ, N₁ ≤ n → r_min ≤ ‖u n‖ := by
    intro n hn
    have hψ_diff : |ψ ‖u n‖ - ψ ‖u N₁‖| < 1 :=
      lt_of_le_of_lt (hdist_lower (u N₁) (u n) (hu_punc N₁) (hu_punc n)).2
        (hN₁ N₁ le_rfl n hn)
    have hψ_ge : B ≤ ψ ‖u n‖ := by
      have := (abs_lt.mp hψ_diff).1
      dsimp [B]; linarith
    rcases le_or_gt 1 ‖u n‖ with h1 | hlt1
    · exact (min_le_left 1 _).trans h1
    · have hpos_n : 0 < ‖u n‖ := norm_pos_iff.mpr (hu_punc n)
      have hlog_ge : B / a - 1 ≤ Real.log ‖u n‖ := by
        dsimp [ψ] at hψ_ge
        have hdiv : B / a ≤ Real.log ‖u n‖ + ‖u n‖ := (div_le_iff₀' ha).mpr hψ_ge
        linarith
      have hexp_le : Real.exp (B / a - 1) ≤ ‖u n‖ := by
        calc Real.exp (B / a - 1) ≤ Real.exp (Real.log ‖u n‖) :=
              Real.exp_le_exp.mpr hlog_ge
          _ = ‖u n‖ := Real.exp_log hpos_n
      exact (min_le_right 1 _).trans hexp_le
  have hx_norm_ge : r_min ≤ ‖x‖ :=
    ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx_tendsto)
      (eventually_atTop.mpr ⟨N₁, hu_ge_rmin⟩)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr_min_pos hx_norm_ge
  have hx_punc : x ∈ puncturedSpace3 := norm_pos_iff.mp hx_pos
  refine ⟨x, hx_punc, ?_⟩
  -- Local upper bound `d_g(z, x) ≤ √C_x ‖z - x‖` on `‖z - x‖ ≤ ‖x‖ / 2`
  have hK_sub : Icc (‖x‖ / 2) (3 * ‖x‖ / 2) ⊆ Ioi 0 :=
    fun _ hr => lt_of_lt_of_le (half_pos hx_pos) hr.1
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hK_sub)
  let C_x : ℝ := max M_x 1
  have hCx_pos : 0 < C_x := lt_of_lt_of_le one_pos (le_max_right M_x 1)
  have hdist_upper : ∀ z : Vec3, ‖z - x‖ ≤ ‖x‖ / 2 →
      riemannianDistP3 g z x ≤ Real.sqrt C_x * ‖z - x‖ := by
    intro z hz
    let γ : ℝ → Vec3 := fun t => (1 - t) • z + t • x
    have hγ_adm : IsAdmissiblePathP3 z x γ := by
      refine ⟨((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const), by simp [γ], by simp [γ], fun t ht => ?_⟩
      have hdiff_x : γ t - x = (1 - t) • (z - x) := by
        dsimp [γ]; module
      have hnorm_diff : ‖γ t - x‖ ≤ ‖x‖ / 2 := by
        rw [hdiff_x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        calc (1 - t) * ‖z - x‖ ≤ 1 * (‖x‖ / 2) :=
              mul_le_mul (by linarith [ht.1]) hz (norm_nonneg _) zero_le_one
          _ = ‖x‖ / 2 := one_mul _
      have htri : ‖x‖ - ‖γ t‖ ≤ ‖γ t - x‖ := by
        have := norm_sub_norm_le x (γ t)
        rwa [norm_sub_rev] at this
      have hpos_t : 0 < ‖γ t‖ := by linarith
      exact norm_pos_iff.mp hpos_t
    have hγ_bounds : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ∈ Icc (‖x‖ / 2) (3 * ‖x‖ / 2) := by
      intro t ht
      have hdiff_x : γ t - x = (1 - t) • (z - x) := by dsimp [γ]; module
      have hnorm_diff : ‖γ t - x‖ ≤ ‖x‖ / 2 := by
        rw [hdiff_x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        calc (1 - t) * ‖z - x‖ ≤ 1 * (‖x‖ / 2) :=
              mul_le_mul (by linarith [ht.1]) hz (norm_nonneg _) zero_le_one
          _ = ‖x‖ / 2 := one_mul _
      have htri1 : ‖x‖ - ‖γ t‖ ≤ ‖γ t - x‖ := by
        have := norm_sub_norm_le x (γ t); rwa [norm_sub_rev] at this
      have htri2 : ‖γ t‖ ≤ ‖x‖ + ‖γ t - x‖ := norm_le_insert' (γ t) x
      exact ⟨by linarith, by linarith⟩
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - z) t := by
      intro t
      have hd1 : HasDerivAt (fun s : ℝ => (1 - s) • z) ((-1 : ℝ) • z) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const z
      have hd2 : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) t :=
        (hasDerivAt_id t).smul_const x
      have hd := hd1.add hd2
      have hfn : ((fun s : ℝ => (1 - s) • z) + (fun s : ℝ => s • x)) = γ := rfl
      have hvec : (-1 : ℝ) • z + (1 : ℝ) • x = x - z := by module
      rwa [hfn, hvec] at hd
    have hlen_le : riemannianPathLength3 g γ ≤ Real.sqrt C_x * ‖z - x‖ := by
      unfold riemannianPathLength3
      have hγ_c1 := hγ_adm.1
      have hspeed_cont : ContinuousOn (riemannianSpeed3 g γ) (Icc 0 1) := by
        have heq_on : Set.EqOn (riemannianSpeed3 g γ)
            (fun t => Real.sqrt (Φ ‖γ t‖) * ‖deriv γ t‖) (Icc 0 1) := by
          intro t ht
          have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_adm.2.2.2 t ht)
          exact riemannianSpeed3_conformalMetric3 (hc₀.le.trans (hΦ_ge_c0 ‖γ t‖ hpos))
            (hγ_deriv t).differentiableAt
        refine ContinuousOn.congr ?_ heq_on
        have hΦ_comp : ContinuousOn (fun t : ℝ => Φ ‖γ t‖) (Icc 0 1) :=
          hcont.comp (continuous_norm.comp hγ_c1.continuous).continuousOn
            (fun t ht => norm_pos_iff.mpr (hγ_adm.2.2.2 t ht))
        exact (Real.continuous_sqrt.comp_continuousOn hΦ_comp).mul
          (continuous_norm.comp (hγ_c1.continuous_deriv le_rfl)).continuousOn
      have hle_int := intervalIntegral.integral_mono_on zero_le_one
        (hspeed_cont.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_const (μ := volume))
        (g := fun _ : ℝ => Real.sqrt C_x * ‖z - x‖) fun t ht => by
          have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_adm.2.2.2 t ht)
          rw [riemannianSpeed3_conformalMetric3 (hc₀.le.trans (hΦ_ge_c0 ‖γ t‖ hpos))
            (hγ_deriv t).differentiableAt, (hγ_deriv t).deriv, norm_sub_rev]
          have hΦ_le_Cx : Φ ‖γ t‖ ≤ C_x := by
            have h1 := hM_x ‖γ t‖ (hγ_bounds t ht)
            rw [Real.norm_eq_abs] at h1
            exact (le_abs_self _).trans (h1.trans (le_max_left M_x 1))
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΦ_le_Cx) (norm_nonneg _)
      simpa using hle_int
    exact le_trans (csInf_le (bddBelow_riemannianPathLengths3 g z x) ⟨γ, hγ_adm, rfl⟩) hlen_le
  have hev_ball : ∀ᶠ n : ℕ in atTop, ‖u n - x‖ ≤ ‖x‖ / 2 := by
    have hmem : Metric.ball x (‖x‖ / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx_pos)
    filter_upwards [hx_tendsto hmem] with n hn
    change u n ∈ Metric.ball x (‖x‖ / 2) at hn
    rw [Metric.mem_ball, dist_eq_norm] at hn
    exact hn.le
  have hupper_tendsto : Tendsto (fun n : ℕ => Real.sqrt C_x * ‖u n - x‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ‖u n - x‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx_tendsto
    simpa using h0.const_mul (Real.sqrt C_x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun n => riemannianDistP3_nonneg g (hu_punc n) hx_punc) ?_
  filter_upwards [hev_ball] with n hn
  exact hdist_upper (u n) hn

/-- Round `2`-sphere `{x ∈ ℝ³ \ {0} | ‖x‖² - R² = 0}` of radius `R > 0` as a `BoundingSurfaceP3`. -/
def roundBoundingSurfaceP3 (R : ℝ) (hR : 0 < R) : BoundingSurfaceP3 where
  definingFn := roundSphereDefiningFn3 R
  contDiffOn_definingFn :=
    ((contDiff_roundSphereDefiningFn3 R).of_le (by norm_num)).contDiffOn
  subset_punctured := by
    intro x hx
    unfold roundSphereDefiningFn3 at hx
    have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hx
    have hpos : 0 < R ^ 2 := pow_pos hR 2
    exact norm_pos_iff.mp (by nlinarith [norm_nonneg x])
  compact_carrier := by
    have heq : {x : Vec3 | roundSphereDefiningFn3 R x = 0} = Metric.sphere (0 : Vec3) R := by
      ext x
      simp only [Set.mem_ofPred_eq, roundSphereDefiningFn3, Metric.mem_sphere, dist_zero_right]
      constructor
      · intro h
        have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp h
        exact sq_eq_iff_eq_of_nonneg (norm_nonneg x) hR.le hsq
      · intro h; rw [h, sub_self]
    rw [heq]
    exact isCompact_sphere (0 : Vec3) R
  nonempty_carrier := by
    refine ⟨R • basisVec3 0, ?_⟩
    change ‖R • basisVec3 0‖ ^ 2 - R ^ 2 = 0
    have hb : ‖basisVec3 0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_fin3]; simp [basisVec3_apply]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hb, mul_one, sub_self]
  regular_carrier := by
    intro x hx
    change roundSphereDefiningFn3 R x = 0 at hx
    unfold roundSphereDefiningFn3 at hx
    have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hx
    change ∑ i : Fin 3, (pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - R ^ 2) x) ^ 2 ≠ 0
    simp_rw [pderiv3_norm_sq_sub]
    rw [Fin.sum_univ_three]
    have hsum : (2 * x 0) ^ 2 + (2 * x 1) ^ 2 + (2 * x 2) ^ 2 = 4 * R ^ 2 := by
      have hn := norm_sq_eq_sum_fin3 x
      linarith
    rw [hsum]
    positivity
  inner_end_neg := by
    refine ⟨R / 2, half_pos hR, fun x _ hx => ?_⟩
    unfold roundSphereDefiningFn3
    have hle : ‖x‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith [pow_pos hR 2]
  outer_end_pos := by
    refine ⟨2 * R, by positivity, fun x hx => ?_⟩
    unfold roundSphereDefiningFn3
    have hge : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    linarith [pow_pos hR 2]

end TruthMines.VacuumApparentHorizonPenrose
