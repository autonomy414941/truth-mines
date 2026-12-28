module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicWeylErnstRicci
public import TruthMines.Core.Geometry.Lorentzian.Ernst.ErnstEquations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mazur comparison in the actual Weyl–Papapetrou chart

The first cyclic coordinate is axial, so its positive norm is `-f`;
we do not impose positivity on the stationary Killing norm. The real twist
is characterized by the pullback of the usual two-dimensional Hodge-dual
relation. In these meridional coordinates the orbit volume is `r² dr dy`,
giving directional coefficients `r²` and `1-y²`.
-/

namespace TruthMines.BlackHoleUniqueness.WeylMazur

open Set Filter
open scoped ContDiff Topology BigOperators Manifold Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
noncomputable section

/-- The meridional coordinate directions already used in the Ricci reduction. -/
@[expose] public def meridionalDirection (i : Fin 2) : Vec4 :=
  if i = 0 then basisVec4 1 else basisVec4 2

/-- Pullback coefficients for the weighted flat orbit-space divergence. -/
@[expose] public def meridionalWeight (i : Fin 2) (z : Vec4) : ℝ :=
  if i = 0 then (z 1)^2 else 1 - (z 2)^2

/-- An orbit-space axial twist in the convention `g(∂₀, ∂₀)=-f`. It is
independent of both cyclic coordinates, just as the metric fields are.
Its meridional differential is `f² *dw / ρ` in the chosen orientation,
written in the original `(r,y)` coordinates. -/
public structure IsAxialTwistOn (f w u : Vec4 → ℝ) (U : Set Vec4) : Prop where
  indep_u : ∀ z₁ z₂ : Vec4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → u z₁ = u z₂
  meridional : ∀ z ∈ U, pderiv4 1 u z = -(f z)^2 * pderiv4 2 w z / (z 1)^2 ∧
    pderiv4 2 u z = (f z)^2 * pderiv4 1 w z / (1 - (z 2)^2)

private theorem div_ry (J : Fin 2 → Vec4 → ℝ) (z : Vec4) :
    weightedDivergence meridionalDirection meridionalWeight J z =
      pderiv4 1 (fun y => (y 1)^2 * J 0 y) z +
      pderiv4 2 (fun y => (1 - (y 2)^2) * J 1 y) z := by
  simp [weightedDivergence, meridionalDirection, meridionalWeight, directional, pderiv4, Fin.sum_univ_two]

private theorem laplace_ry (f : Vec4 → ℝ) {z : Vec4} (h : ContDiffAt ℝ 2 f z) :
    weightedLaplacian meridionalDirection meridionalWeight f z =
      (z 1)^2 * pderiv4 1 (pderiv4 1 f) z + 2 * z 1 * pderiv4 1 f z +
      (1 - (z 2)^2) * pderiv4 2 (pderiv4 2 f) z - 2 * z 2 * pderiv4 2 f z := by
  have h₁ := (contDiffAt_pderiv4 1 (n := 1) h (by decide)).differentiableAt (by decide)
  have h₂ := (contDiffAt_pderiv4 2 (n := 1) h (by decide)).differentiableAt (by decide)
  have hr : DifferentiableAt ℝ (fun y : Vec4 => (y 1)^2) z := (differentiableAt_coord4 1 z).fun_pow 2
  have hy : DifferentiableAt ℝ (fun y : Vec4 => 1 - (y 2)^2) z :=
    (differentiableAt_const _).fun_sub ((differentiableAt_coord4 2 z).fun_pow 2)
  have hdr : pderiv4 1 (fun y : Vec4 => (y 1)^2) z = 2 * z 1 := by
    simp_rw [pow_two]
    rw [pderiv4_mul (differentiableAt_coord4 1 z) (differentiableAt_coord4 1 z), pderiv4_coord]
    simp [two_mul]
  have hdy : pderiv4 2 (fun y : Vec4 => 1 - (y 2)^2) z = -2 * z 2 := by
    simp_rw [pow_two]
    rw [pderiv4_sub (differentiableAt_const _) ((differentiableAt_coord4 2 z).fun_mul
      (differentiableAt_coord4 2 z)), pderiv4_const,
      pderiv4_mul (differentiableAt_coord4 2 z) (differentiableAt_coord4 2 z), pderiv4_coord]
    simp [two_mul]
  rw [weightedLaplacian, div_ry]
  change pderiv4 1 (fun y => (y 1)^2 * pderiv4 1 f y) z +
    pderiv4 2 (fun y => (1 - (y 2)^2) * pderiv4 2 f y) z = _
  rw [pderiv4_mul hr h₁, pderiv4_mul hy h₂, hdr, hdy]
  ring

private theorem normResidual_eq_wp {f w M u : Vec4 → ℝ} {U : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M U) (ht : IsAxialTwistOn f w u U) {z : Vec4} (hz : z ∈ U) :
    normResidual meridionalDirection meridionalWeight (fun y => -f y) u z =
      wpErnstF f w z / ((z 1)^2 * (1 - (z 2)^2)) := by
  have hf : ContDiffAt ℝ 2 f z := ((hT.smooth_f.contDiffAt (hT.isOpen_V.mem_nhds hz)).of_le (by simp))
  have hr := hT.r_ne z hz
  have hy := hT.one_sub_y_sq_ne hz
  rcases ht.meridional z hz with ⟨htu_r, htu_y⟩
  rw [normResidual, laplace_ry (fun y => -f y) hf.neg]
  simp only [Fin.sum_univ_two, meridionalWeight, meridionalDirection, directional,
    pderiv4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  change (-f z) * ((z 1)^2 * pderiv4 1 (pderiv4 1 (fun y => -f y)) z +
    2 * z 1 * pderiv4 1 (fun y => -f y) z +
    (1 - (z 2)^2) * pderiv4 2 (pderiv4 2 (fun y => -f y)) z -
    2 * z 2 * pderiv4 2 (fun y => -f y) z) -
    ((z 1)^2 * (pderiv4 1 (fun y => -f y) z)^2 +
      (1 - (z 2)^2) * (pderiv4 2 (fun y => -f y) z)^2) +
    ((z 1)^2 * (pderiv4 1 u z)^2 + (1 - (z 2)^2) * (pderiv4 2 u z)^2) = _
  have hneg (i : Fin 4) : pderiv4 i (fun y => -f y) = fun y => -pderiv4 i f y :=
    funext (fun y => pderiv4_neg (f := f) (x := y) i)
  rw [hneg 1, hneg 2]
  simp_rw [pderiv4_neg]
  rw [htu_r, htu_y, wpErnstF]
  field_simp
  ring

private theorem twistResidual_zero {f w M u : Vec4 → ℝ} {U : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M U) (ht : IsAxialTwistOn f w u U) {z : Vec4} (hz : z ∈ U) :
    twistResidual meridionalDirection meridionalWeight (fun y => -f y) u z = 0 := by
  rw [twistResidual, div_ry]
  change pderiv4 1 (fun y => (y 1)^2 * (pderiv4 1 u y / (-f y)^2)) z +
    pderiv4 2 (fun y => (1 - (y 2)^2) * (pderiv4 2 u y / (-f y)^2)) z = 0
  have hR : (fun y => (y 1)^2 * (pderiv4 1 u y / (-f y)^2)) =ᶠ[𝓝 z] (fun y => -pderiv4 2 w y) := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with y hy
    rw [(ht.meridional y hy).1]
    have hf := hT.f_ne y hy
    have hr := hT.r_ne y hy
    field_simp
  have hY : (fun y => (1 - (y 2)^2) * (pderiv4 2 u y / (-f y)^2)) =ᶠ[𝓝 z] pderiv4 1 w := by
    filter_upwards [hT.isOpen_V.mem_nhds hz] with y hy
    rw [(ht.meridional y hy).2]
    have hf := hT.f_ne y hy
    have hs := hT.one_sub_y_sq_ne hy
    field_simp
  have hw : ContDiffAt ℝ 2 w z := ((hT.smooth_w.contDiffAt (hT.isOpen_V.mem_nhds hz)).of_le (by simp))
  rw [pderiv4_eq_of_eventuallyEq hR, pderiv4_eq_of_eventuallyEq hY, pderiv4_neg, pderiv4_comm 1 2 hw,
    neg_add_cancel]

private theorem meridionalWeight_differentiableOn (U : Set Vec4) (i : Fin 2) :
    DifferentiableOn ℝ (meridionalWeight i) U := by
  fin_cases i
  · have hd : Differentiable ℝ (fun z : Vec4 => (z 1)^2) := (differentiableAt_coord4 1 · |>.fun_pow 2)
    exact hd.differentiableOn
  · have hd : Differentiable ℝ (fun z : Vec4 => 1 - (z 2)^2) := fun z =>
      (differentiableAt_const _).fun_sub ((differentiableAt_coord4 2 z).fun_pow 2)
    exact hd.differentiableOn

/-- Direct bridge from the original smooth Weyl–Papapetrou metric and its
actual twist to the matrix conservation law used by the Mazur comparison.
No harmonic-map equation is assumed in addition to geometric Ricci flatness. -/
public theorem current_conservation_of_ricci4_zero {f w M u : Vec4 → ℝ} {U : Set Vec4}
    (hT : IsWeylPapapetrouTripleOn f w M U) (hu : ContDiffOn ℝ 2 u U)
    (hn : ∀ y ∈ U, f y < 0) (ht : IsAxialTwistOn f w u U) {z : Vec4} (hz : z ∈ U)
    (hRic : ∀ i j, ricci4 (weylPapapetrouMetric4 f w M) z i j = 0) :
    weightedDivergence meridionalDirection meridionalWeight (current meridionalDirection (fun y => -f y) u) z = 0 := by
  have hhF : ContDiffOn ℝ 2 (fun y => -f y) U := (hT.smooth_f.of_le (by simp)).neg
  have hpos (y : Vec4) (hy : y ∈ U) : 0 < -f y := neg_pos.mpr (hn y hy)
  apply (current_conservation_iff meridionalDirection meridionalWeight hT.isOpen_V
    (fun y => -f y) u hhF hu hpos (meridionalWeight_differentiableOn U) hz).2
  constructor
  · rw [normResidual_eq_wp hT ht hz, wpErnstF_of_ricci4_00_zero hT hz (hRic 0 0), zero_div]
  · exact twistResidual_zero hT ht hz

/-- An actual smooth vacuum Weyl chart in axial-first convention,
together with its smooth orbit-space twist. Positive meridional factor
and the indefinite cyclic block give Lorentzian signature with one
negative direction. No restriction is placed on the stationary norm. -/
public structure VacuumAxialChartOn (f w M u : Vec4 → ℝ) (U : Set Vec4) : Prop where
  weyl : IsWeylPapapetrouTripleOn f w M U
  axialNorm_pos : ∀ y ∈ U, 0 < -f y
  meridionalFactor_pos : ∀ y ∈ U, 0 < M y / f y
  twist_smooth : ContDiffOn ℝ 2 u U
  twist : IsAxialTwistOn f w u U
  vacuum : ∀ y ∈ U, ∀ i j, ricci4 (weylPapapetrouMetric4 f w M) y i j = 0

/-- An intrinsic Ricci-flat metric with an axial Weyl chart supplies the
exact local inputs of the comparison theorem by the existing chart bridge. -/
public theorem VacuumAxialChartOn.of_intrinsic_chart {N : Type*}
    [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold 𝓘(ℝ, Vec4) ∞ N]
    (g : PseudoRiemannianMetric 𝓘(ℝ, Vec4) N)
    (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : N → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph N Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ N)
    {f w M u : Vec4 → ℝ} {U : Set Vec4} (hU : U ⊆ c.target)
    (hT : IsWeylPapapetrouTripleOn f w M U)
    (hrep : ∀ z ∈ U, metricInChart4 g c z = weylPapapetrouMetric4 f w M z)
    (hv : ∀ p ∈ c.source, c p ∈ U → ricciTensor D (ManifoldCurvature.leviCivita_contMDiffOn g D hg ht) ht p = 0)
    (hpos : ∀ z ∈ U, 0 < -f z) (hmer : ∀ z ∈ U, 0 < M z / f z)
    (hu : ContDiffOn ℝ 2 u U) (hTw : IsAxialTwistOn f w u U) :
    VacuumAxialChartOn f w M u U := by
  refine ⟨hT, hpos, hmer, hu, hTw, ?_⟩
  intro z hz
  let p := c.symm z
  have hp : p ∈ c.source := c.map_target (hU hz)
  have hpz : c p = z := c.right_inv (hU hz)
  have hpU : c p ∈ U := hpz.symm ▸ hz
  have hN : ∀ᶠ y in 𝓝 (c p), y ∈ U := hT.isOpen_V.mem_nhds hpU
  have hh : metricInChart4 g c =ᶠ[𝓝 (c p)] weylPapapetrouMetric4 f w M :=
    hN.mono hrep
  simpa only [hpz] using
    (ManifoldCurvature.ricci_zero_iff_coordinate_germ g D hg ht c hc hp hh).1 (hv p hp hpU)

/-- The local Robinson–Mazur comparison of two genuine Ricci-flat axial
Weyl–Papapetrou charts. In this meridional chart the relative trace is
exactly the normalized squared norm-and-twist difference and its
weighted Laplacian is a nonnegative sum of relative-current squares.
The theorem neither assumes the current equations nor asserts the
global axis, horizon or asymptotic boundary estimates. -/
public theorem vacuum_axial_weyl_mazur {f₁ w₁ M₁ u₁ f₂ w₂ M₂ u₂ : Vec4 → ℝ} {U : Set Vec4}
    (h₁ : VacuumAxialChartOn f₁ w₁ M₁ u₁ U) (h₂ : VacuumAxialChartOn f₂ w₂ M₂ u₂ U)
    {z : Vec4} (hz : z ∈ U) :
    let F₁ := fun y => -f₁ y
    let F₂ := fun y => -f₂ y
    let G := deviation F₁ u₁ F₂ u₂
    weightedLaplacian meridionalDirection meridionalWeight G z =
      (∑ i, meridionalWeight i z * squareEnergy
        (upperFactor (F₂ z) (u₂ z) *
          (current meridionalDirection F₂ u₂ i z - current meridionalDirection F₁ u₁ i z) *
          inverseUpperFactor (F₁ z) (u₁ z))) ∧
    0 ≤ weightedLaplacian meridionalDirection meridionalWeight G z ∧
    G z = ((F₂ z - F₁ z)^2 + (u₂ z - u₁ z)^2) / (F₁ z * F₂ z) := by
  dsimp only
  let F₁ (y : Vec4) := -f₁ y
  let F₂ (y : Vec4) := -f₂ y
  have hμ (i : Fin 2) : 0 ≤ meridionalWeight i z := by
    fin_cases i
    · exact sq_nonneg (z 1)
    · change 0 ≤ 1 - (z 2)^2
      have hy := abs_lt.mp (h₁.weyl.y_abs z hz)
      nlinarith [mul_pos (sub_pos.mpr hy.2) (by linarith [hy.1] : 0 < 1 + z 2)]
  have hP₁ : ContDiffOn ℝ 2 F₁ U := (h₁.weyl.smooth_f.of_le (by simp)).neg
  have hP₂ : ContDiffOn ℝ 2 F₂ U := (h₂.weyl.smooth_f.of_le (by simp)).neg
  have hC₁ (y : Vec4) (hy : y ∈ U) :
      weightedDivergence meridionalDirection meridionalWeight (current meridionalDirection F₁ u₁) y = 0 :=
    current_conservation_of_ricci4_zero h₁.weyl h₁.twist_smooth
      (fun t ht => neg_pos.mp (h₁.axialNorm_pos t ht)) h₁.twist hy (h₁.vacuum y hy)
  have hC₂ (y : Vec4) (hy : y ∈ U) :
      weightedDivergence meridionalDirection meridionalWeight (current meridionalDirection F₂ u₂) y = 0 :=
    current_conservation_of_ricci4_zero h₂.weyl h₂.twist_smooth
      (fun t ht => neg_pos.mp (h₂.axialNorm_pos t ht)) h₂.twist hy (h₂.vacuum y hy)
  have H := mazur_identity_on meridionalDirection meridionalWeight h₁.weyl.isOpen_V F₁ u₁ F₂ u₂
    hP₁ h₁.twist_smooth hP₂ h₂.twist_smooth h₁.axialNorm_pos h₂.axialNorm_pos
    (meridionalWeight_differentiableOn U) hC₁ hC₂ hz
  exact ⟨H,
    mazur_subharmonic_on meridionalDirection meridionalWeight h₁.weyl.isOpen_V F₁ u₁ F₂ u₂
      hP₁ h₁.twist_smooth hP₂ h₂.twist_smooth h₁.axialNorm_pos h₂.axialNorm_pos
      (meridionalWeight_differentiableOn U) hC₁ hC₂ hz hμ,
    relative_trace_eq (ne_of_gt (h₁.axialNorm_pos z hz)) (ne_of_gt (h₂.axialNorm_pos z hz)) _ _⟩

end
end TruthMines.BlackHoleUniqueness.WeylMazur
