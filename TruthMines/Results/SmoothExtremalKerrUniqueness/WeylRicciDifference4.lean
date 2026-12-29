module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylFrameDragging4

/-!
# Transverse curvature in a Weyl chart

Pull the inner products of the two gradients back to the circular chart.
When only the conformal factor of its transverse block varies, the two
Ricci differences determine the derivatives of the conformal ratio.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-! ### 4a. Inverse metric on the Weyl gradients -/

/-- Contravariant metric inner product `(g(x))⁻¹(df₁, df₂) = ∑_{μ,ν} (g(x)⁻¹)^{μν} ∂_μ f₁(x) ∂_ν f₂(x)`. -/
def invGradInner4 (g : Sym2Field4) (f₁ f₂ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f₁ x * pderiv4 ν f₂ x

/-- Diffeomorphism invariance of `invGradInner4`: under any differentiable map `Ψ` with invertible
Jacobian at `z` and invertible metric `g (Ψ z)`,
`invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z = invGradInner4 g f₁ f₂ (Ψ z)`. -/
lemma invGradInner4_pullback_eq
    {Ψ : Vec4 → Vec4} {g : Sym2Field4} {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hΨ : DifferentiableAt ℝ Ψ z)
    (hf₁ : DifferentiableAt ℝ f₁ (Ψ z))
    (hf₂ : DifferentiableAt ℝ f₂ (Ψ z))
    (hJ : IsUnit (jacobianMat4 Ψ z).det)
    (hG : IsUnit (g (Ψ z)).det) :
    invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z =
      invGradInner4 g f₁ f₂ (Ψ z) := by
  let J := jacobianMat4 Ψ z
  let G := g (Ψ z)
  have hJt : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have hpb_inv : (pullbackSym2_4 Ψ g z)⁻¹ = J⁻¹ * G⁻¹ * (J.transpose)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J.transpose)⁻¹) = 1
    calc (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J.transpose)⁻¹)
        = J.transpose * G * (J * J⁻¹) * G⁻¹ * (J.transpose)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * G⁻¹) * (J.transpose)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hJt]
  have hp1 : ∀ a : Fin 4,
      pderiv4 a (f₁ ∘ Ψ) z = ∑ α : Fin 4, pderiv4 α f₁ (Ψ z) * J α a :=
    fun a => pderiv4_comp_vec4 hf₁ hΨ a
  have hp2 : ∀ b : Fin 4,
      pderiv4 b (f₂ ∘ Ψ) z = ∑ β : Fin 4, pderiv4 β f₂ (Ψ z) * J β b :=
    fun b => pderiv4_comp_vec4 hf₂ hΨ b
  let v₁ : Vec4 := fun α => pderiv4 α f₁ (Ψ z)
  let v₂ : Vec4 := fun β => pderiv4 β f₂ (Ψ z)
  have h1 : ∀ a : Fin 4, (J.transpose.mulVec v₁) a = pderiv4 a (f₁ ∘ Ψ) z := by
    intro a; rw [hp1 a]; unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun α _ => by dsimp only [v₁]; rw [Matrix.transpose_apply, mul_comm]
  have h2 : ∀ b : Fin 4, (J.transpose.mulVec v₂) b = pderiv4 b (f₂ ∘ Ψ) z := by
    intro b; rw [hp2 b]; unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun β _ => by dsimp only [v₂]; rw [Matrix.transpose_apply, mul_comm]
  have hlhs_vec :
      invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z =
        dotProduct (J.transpose.mulVec v₁)
          (((pullbackSym2_4 Ψ g z)⁻¹).mulVec (J.transpose.mulVec v₂)) := by
    unfold invGradInner4
    change _ = ∑ a : Fin 4,
      (J.transpose.mulVec v₁) a *
        (∑ b : Fin 4, (pullbackSym2_4 Ψ g z)⁻¹ a b * (J.transpose.mulVec v₂) b)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h2 b]; ring
  have hrhs_vec :
      invGradInner4 g f₁ f₂ (Ψ z) = dotProduct v₁ (G⁻¹.mulVec v₂) := by
    unfold invGradInner4
    change _ = ∑ α : Fin 4, v₁ α * (∑ β : Fin 4, G⁻¹ α β * v₂ β)
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by dsimp only [v₁, v₂, G]; ring
  rw [hlhs_vec, hrhs_vec, hpb_inv]
  have hm1 : (J⁻¹ * G⁻¹ * (J.transpose)⁻¹).mulVec (J.transpose.mulVec v₂) =
      (J⁻¹).mulVec (G⁻¹.mulVec v₂) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hJt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hm1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hJ,
      Matrix.transpose_one, Matrix.one_mulVec]


/-- 4D lifted Weyl radial coordinate `ρ_4(x) = √(W[T, Z](0, π(x)))`. -/
def weylRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (x : Vec4) : ℝ :=
  Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
    (spacetimePoint4 0 (spatialProj4 x)))

/-- 4D lifted Weyl axial conjugate coordinate `z_4(x) = z_Weyl(π(x))`. -/
def weylZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) (x : Vec4) : ℝ :=
  W_pot.z_Weyl (spatialProj4 x)

/-- Off-axis 4D exterior domain `{x ∈ S.toExterior.exteriorDomain | A.Z x ≠ 0}`. -/
def offAxisExterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) : Set Vec4 :=
  stationaryCylinder4 (offAxisQ4 S A)

lemma isOpen_offAxisExterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    IsOpen (offAxisExterior4 S A) :=
  isOpen_stationaryCylinder4 (isOpen_offAxisQ4 S A)

lemma mem_offAxisExterior4_iff
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (x : Vec4) :
    x ∈ offAxisExterior4 S A ↔ x ∈ S.toExterior.exteriorDomain ∧ A.Z x ≠ 0 := by
  let S₀ := S.toExterior
  constructor
  · rintro ⟨hq_Q, hZ0_ne⟩
    have hx_E : x ∈ S₀.exteriorDomain := hq_Q
    have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_Q
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hZ_eq : A.Z x = A.Z (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ x μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 x)) μ +
            ((x 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    exact ⟨hx_E, by rwa [hZ_eq]⟩
  · rintro ⟨hx_E, hZx_ne⟩
    have hq_Q : spatialProj4 x ∈ S₀.Q := hx_E
    have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_Q
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hZ_eq : A.Z x = A.Z (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ x μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 x)) μ +
            ((x 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    exact ⟨hq_Q, by rwa [← hZ_eq]⟩

lemma contDiffOn_weylRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylRho4 S A) (offAxisExterior4 S A) := by
  let S₀ := S.toExterior
  have hU_sub_Ω : offAxisExterior4 S A ⊆ stationaryCylinder4 S₀.Ω₃ :=
    fun _ hx => S₀.Q_sub_Ω₃ hx.1
  have hsp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
    contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
  have hmaps0 : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
      (offAxisExterior4 S A) S₀.exteriorDomain :=
    fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx.1
  have hmapsΩ : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
      (offAxisExterior4 S A) (stationaryCylinder4 S₀.Ω₃) :=
    fun _ hx => S₀.Q_sub_Ω₃ (hmaps0 hx)
  have hZ0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => A.Z (spacetimePoint4 0 (spatialProj4 x))) (offAxisExterior4 S A) :=
    (contDiffOn_pi.mpr A.periodic_flow.killing.smooth).comp hsp0.contDiffOn hmaps0
  have hg0 : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b) (offAxisExterior4 S A) :=
    fun a b => (S₀.vacuum.smooth a b).comp hsp0.contDiffOn hmapsΩ
  let W_fn : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (offAxisExterior4 S A) := by
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) (offAxisExterior4 S A) := by
      unfold bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (offAxisExterior4 S A) := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          (contDiffOn_const (c := stationaryVec4 0 ν))
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (offAxisExterior4 S A) := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((ContinuousLinearMap.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0).mul
          (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  intro x hx
  have hW_pos : 0 < W_fn x :=
    ((A.spacelike_and_orbit_area_pos_off_axis _ (hmaps0 hx)).2.2 hx.2).2
  exact ((Real.contDiffAt_sqrt (ne_of_gt hW_pos)).comp x
    (hW_cd.contDiffAt ((isOpen_offAxisExterior4 S A).mem_nhds hx))).contDiffWithinAt

lemma contDiffOn_weylZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylZ4 S A E_col G_tw D_out W_pot) S.toExterior.exteriorDomain :=
  W_pot.z_Weyl_smooth.comp contDiff_spatialProj4.contDiffOn
    fun _ hx => W_pot.Q_sub_W_ball' hx

/-- Explicit inverse of any `{0, 3} ⊕ {1, 2}` block-diagonal metric `h` with
`q_det := h 1 1 * h 2 2 - (h 1 2) ^ 2 ≠ 0` and `W := (h 0 3) ^ 2 - h 0 0 * h 3 3 ≠ 0`. -/
private lemma block03_12_inv_entries4
    {M_mat : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : M_mat.IsSymm)
    (horth : M_mat 0 1 = 0 ∧ M_mat 0 2 = 0 ∧ M_mat 3 1 = 0 ∧ M_mat 3 2 = 0)
    (hW : (M_mat 0 3) ^ 2 - M_mat 0 0 * M_mat 3 3 ≠ 0)
    (hq : M_mat 1 1 * M_mat 2 2 - (M_mat 1 2) ^ 2 ≠ 0) :
    let W := (M_mat 0 3) ^ 2 - M_mat 0 0 * M_mat 3 3
    let q := M_mat 1 1 * M_mat 2 2 - (M_mat 1 2) ^ 2
    M_mat⁻¹ =
      Matrix.of (tab4
        (tab4 (-M_mat 3 3 / W) 0 0 (M_mat 0 3 / W))
        (tab4 0 (M_mat 2 2 / q) (-M_mat 1 2 / q) 0)
        (tab4 0 (-M_mat 1 2 / q) (M_mat 1 1 / q) 0)
        (tab4 (M_mat 0 3 / W) 0 0 (-M_mat 0 0 / W))) := by
  intro W q
  have h10 : M_mat 1 0 = 0 := (show M_mat 1 0 = M_mat 0 1 from hsym.apply 0 1).trans horth.1
  have h20 : M_mat 2 0 = 0 := (show M_mat 2 0 = M_mat 0 2 from hsym.apply 0 2).trans horth.2.1
  have h13 : M_mat 1 3 = 0 := (show M_mat 1 3 = M_mat 3 1 from hsym.apply 3 1).trans horth.2.2.1
  have h23 : M_mat 2 3 = 0 := (show M_mat 2 3 = M_mat 3 2 from hsym.apply 3 2).trans horth.2.2.2
  have h30 : M_mat 3 0 = M_mat 0 3 := hsym.apply 0 3
  have h21 : M_mat 2 1 = M_mat 1 2 := hsym.apply 1 2
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fin.sum_univ_four, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, h10, h20, h13, h23, h30, h21] <;>
    (dsimp only [W, q] at hW hq ⊢; field_simp [hW, hq]; ring)

lemma pderiv4_lift12 {G₂ : ℝ × ℝ → ℝ} {y : Vec4}
    (hG₂ : DifferentiableAt ℝ G₂ (y 1, y 2)) :
    pderiv4 0 (fun w : Vec4 => G₂ (w 1, w 2)) y = 0 ∧
    pderiv4 1 (fun w : Vec4 => G₂ (w 1, w 2)) y = pderiv2_0 G₂ (y 1, y 2) ∧
    pderiv4 2 (fun w : Vec4 => G₂ (w 1, w 2)) y = pderiv2_1 G₂ (y 1, y 2) ∧
    pderiv4 3 (fun w : Vec4 => G₂ (w 1, w 2)) y = 0 := by
  let π₁₂ : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 1).prod (coordCLM4 2)
  have hfd : fderiv ℝ (fun w : Vec4 => G₂ (w 1, w 2)) y = (fderiv ℝ G₂ (y 1, y 2)).comp π₁₂ :=
    (hG₂.hasFDerivAt.comp y π₁₂.hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold pderiv4
    rw [hfd, ContinuousLinearMap.comp_apply]
    dsimp only [π₁₂]
    simp only [ContinuousLinearMap.prod_apply, coordCLM4_apply, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    first
    | rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    | rfl

private lemma bilinForm4_basis_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    bilinForm4 M (basisVec4 i) (basisVec4 j) = M i j := by
  simp [bilinForm4, basisVec4, ite_mul, mul_ite]

/-- Numerator of the transverse pairing, in coordinates of determinant one. -/
private def transversePair (a b c u v x y : ℝ) :=
  (a * u + b * v) * x + (b * u + c * v) * y

private lemma transversePair_scaled (a b c u v x y : ℝ) {q : ℝ} (hq : 0 < q) :
    a / q * u * x + b / q * u * y + (b / q * v * x + c / q * v * y) =
      transversePair (a / Real.sqrt q) (b / Real.sqrt q) (c / Real.sqrt q) u v x y /
        Real.sqrt q := by
  have hdiv (t : ℝ) : t / q = t / Real.sqrt q / Real.sqrt q := by
    rw [div_div, ← sq, Real.sq_sqrt hq.le]
  rw [hdiv a, hdiv b, hdiv c]
  unfold transversePair
  ring

/-- The conjugate differential in the Cauchy–Riemann equations is orthogonal
to the original differential and has the same squared norm. -/
private lemma transversePair_conjugate {a b c u v x y ε : ℝ}
    (hd : a * c - b ^ 2 = 1) (he : ε ^ 2 = 1)
    (hx : x = ε * (b * u + c * v)) (hy : y = -ε * (a * u + b * v)) :
    transversePair a b c u v x y = 0 ∧
      transversePair a b c x y x y = transversePair a b c u v u v := by
  rw [hx, hy]
  constructor
  · unfold transversePair; ring
  · calc
      _ = ε ^ 2 * (a * c - b ^ 2) * transversePair a b c u v u v := by
        unfold transversePair; ring
      _ = _ := by rw [hd, he, one_mul, one_mul]

/-- In any `C : LocalCircularBlockChart4 S A q₀` (`q₀ ∈ offAxisQ4 S A`), `g⁻¹(dρ_4, dz_4) = 0`,
`g⁻¹(dz_4, dz_4) = g⁻¹(dρ_4, dρ_4)`, `g⁻¹(dρ_4, dρ_4)(C.Ψ z)` depends only on `(z 1, z 2)`, and the
2D Jacobian determinant of `(ρ_c, z_c)` at `p ∈ Metric.ball 0 C.δ` equals
`-(D_out.ε_z * C.ε_jac) * √(q_det p) * g⁻¹(dρ_4, dρ_4)(C.Ψ (slice12 p))`. -/
lemma localCircular_invGradInner_props4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀) :
    let S₀ := S.toExterior
    let h := pullbackSym2_4 C.Ψ S₀.g
    let ρ_4 := weylRho4 S A
    let z_4 := weylZ4 S A E_col G_tw D_out W_pot
    let ρ_c : ℝ × ℝ → ℝ := fun p =>
      Real.sqrt (orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p))
    let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    (∀ z ∈ openBox4 C.δ,
      (ρ_4 ∘ C.Ψ) z = ρ_c (z 1, z 2) ∧ (z_4 ∘ C.Ψ) z = z_c (z 1, z 2)) ∧
    (∀ z ∈ openBox4 C.δ,
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) = 0 ∧
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) = invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) ∧
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) =
        invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (z 1, z 2)))) ∧
    (∀ p ∈ Metric.ball (0 : ℝ × ℝ) C.δ,
      pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p =
        -(D_out.ε_z * C.ε_jac) * Real.sqrt (q_det p) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p))) := by
  intro S₀ h ρ_4 z_4 ρ_c z_c q_det
  obtain ⟨hρc_cd, hzc_cd, _, _, _, _, _, _, hpos_props, hzc_pde, _, _⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
  have hmem_ball12 : ∀ {z : Vec4}, z ∈ openBox4 C.δ →
      (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, Prod.fst_zero, sub_zero]; exact hz 1
    · simp only [Real.dist_eq, Prod.snd_zero, sub_zero]; exact hz 2
  have hcomp_eq : ∀ z ∈ openBox4 C.δ,
      (ρ_4 ∘ C.Ψ) z = ρ_c (z 1, z 2) ∧ (z_4 ∘ C.Ψ) z = z_c (z 1, z 2) := by
    intro z hz
    have hp_U₂ : (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hz_sl : slice12 (z 1, z 2) ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp_U₂
    have hq_sl_Q : spatialProj4 (C.Ψ (slice12 (z 1, z 2))) ∈ S₀.Q := C.Ψ_maps hz_sl
    have hρ_inv_Q : ∀ θ : ℝ, ∀ q ∈ S₀.Q,
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0
          (exteriorSpatialFlow3 S A θ q))) =
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)) := by
      intro θ q hq
      obtain ⟨hX_i, hTZ_i, hTT_i⟩ := killing_gram_T_Z_invariant_Q4 S A θ hq
      congr 1
      unfold orbitAreaInvariant4
      rw [hTZ_i, hTT_i, hX_i]
    have hρ_z_sl : (ρ_4 ∘ C.Ψ) z = (ρ_4 ∘ C.Ψ) (slice12 (z 1, z 2)) := by
      simp only [Function.comp_apply, ρ_4, weylRho4]
      exact C.spatial_invariant
        (f := fun q => Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)))
        hρ_inv_Q z hz (slice12 (z 1, z 2)) hz_sl rfl rfl
    have hz_z_sl : (z_4 ∘ C.Ψ) z = (z_4 ∘ C.Ψ) (slice12 (z 1, z 2)) := by
      simp only [Function.comp_apply, z_4, weylZ4]
      exact C.spatial_invariant (fun θ q hq => W_pot.z_Weyl_invariant_Q θ q hq)
        z hz (slice12 (z 1, z 2)) hz_sl rfl rfl
    constructor
    · rw [hρ_z_sl]
      simp only [Function.comp_apply, ρ_4, weylRho4]
      let w := C.Ψ (slice12 (z 1, z 2))
      have hw_E : w ∈ S₀.exteriorDomain := C.Ψ_maps hz_sl
      let w0 := spacetimePoint4 0 (spatialProj4 w)
      have hw0_E : w0 ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_sl_Q
      have hst : w = stationaryFlow4 (w 0) w0 := by
        ext μ; cases μ using Fin.cases <;>
          simp only [w0, stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hZ_eq : A.Z w = A.Z w0 := by
        ext μ
        rw [← A.periodic_flow.flow_generator _ hw_E μ,
            ← A.periodic_flow.flow_generator _ hw0_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ w μ) =
            fun τ : ℝ => A.Φ τ w0 μ + ((w 0) • basisVec4 0 : Vec4) μ := by
          ext τ; conv_lhs => rw [hst]
          rw [A.periodic_flow.flow_stationary τ (w 0) w0 hw0_E, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have hg_eq : S₀.g w = S₀.g w0 := by
        conv_lhs => rw [hst]
        exact S₀.g_stationaryFlow4_eq (w 0) (S₀.Q_sub_Ω₃ hw0_E)
      dsimp only [ρ_c, h, orbitAreaInvariant4, killingNorm4, quadForm4]
      rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
        C.push_stationary _ hz_sl, C.push_axial _ hz_sl]
      change _ = Real.sqrt ((bilinForm4 (S₀.g w) (stationaryVec4 w) (A.Z w)) ^ 2 -
        bilinForm4 (S₀.g w) (stationaryVec4 w) (stationaryVec4 w) *
          bilinForm4 (S₀.g w) (A.Z w) (A.Z w))
      rw [hg_eq, hZ_eq]; rfl
    · exact hz_z_sl
  have hΨ_maps_off : ∀ z ∈ openBox4 C.δ, C.Ψ z ∈ offAxisExterior4 S A := by
    intro z hz
    rw [mem_offAxisExterior4_iff]
    refine ⟨C.Ψ_maps hz, fun hZz => ?_⟩
    have hX_pos : 0 < h z 3 3 := C.axial_norm_pos z hz
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl := bilinForm4_basis_eq (h z) 3 3
    rw [← hl, h1, C.push_axial z hz, hZz] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hinv_props : ∀ z ∈ openBox4 C.δ,
      let p := (z 1, z 2)
      let G_11 := h (slice12 p) 2 2 / Real.sqrt (q_det p)
      let G_12 := -h (slice12 p) 1 2 / Real.sqrt (q_det p)
      let G_22 := h (slice12 p) 1 1 / Real.sqrt (q_det p)
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) =
        (G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
          G_22 * (pderiv2_1 ρ_c p) ^ 2) / Real.sqrt (q_det p) ∧
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) = 0 ∧
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) = invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) := by
    intro z hz p G_11 G_12 G_22
    have hp : p ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hΨz_off : C.Ψ z ∈ offAxisExterior4 S A := hΨ_maps_off z hz
    have hΨz_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz
    have hΨz_Ω : C.Ψ z ∈ stationaryCylinder4 S₀.Ω₃ := S₀.Q_sub_Ω₃ hΨz_E
    have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
      ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hρ4_d : DifferentiableAt ℝ ρ_4 (C.Ψ z) :=
      (((contDiffOn_weylRho4 S A).contDiffAt
        ((isOpen_offAxisExterior4 S A).mem_nhds hΨz_off)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hz4_d : DifferentiableAt ℝ z_4 (C.Ψ z) :=
      (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hΨz_E)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hJz : IsUnit (jacobianMat4 C.Ψ z).det := C.jac_unit z hz
    have hGz : IsUnit (S₀.g (C.Ψ z)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ hΨz_Ω).det_neg)
    have hev_ρ : (ρ_4 ∘ C.Ψ) =ᶠ[nhds z] fun w => ρ_c (w 1, w 2) := by
      filter_upwards [(isOpen_openBox4_chart C.δ).mem_nhds hz] with w hw using (hcomp_eq w hw).1
    have hev_z : (z_4 ∘ C.Ψ) =ᶠ[nhds z] fun w => z_c (w 1, w 2) := by
      filter_upwards [(isOpen_openBox4_chart C.δ).mem_nhds hz] with w hw using (hcomp_eq w hw).2
    have hz_sl : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    have hhz : h z = h (slice12 p) := C.metric_indep12 z hz (slice12 p) hz_sl rfl rfl
    have hsym_sl : (h (slice12 p)).IsSymm :=
      (C.metric_lor.lorentzian (slice12 p) hz_sl).symm
    have horth_sl := C.metric_block (slice12 p) hz_sl
    have hW_pos : 0 < (h (slice12 p) 0 3) ^ 2 - h (slice12 p) 0 0 * h (slice12 p) 3 3 := by
      have h1 := C.orbit_area_pos (slice12 p) hz_sl
      simpa only [orbitAreaInvariant4, killingNorm4, quadForm4, bilinForm4_basis_eq] using h1
    have hq_pos : 0 < q_det p := (hpos_props p hp).2.2.1
    have hinv_mat := block03_12_inv_entries4 hsym_sl horth_sl
      (ne_of_gt hW_pos) (ne_of_gt hq_pos)
    -- Both functions have only two nonzero coordinate derivatives in this chart.
    -- Restrict the inverse metric to this block once for all three pairings.
    have hpair {U V : Vec4 → ℝ} {u v : ℝ × ℝ → ℝ}
        (hU : DifferentiableAt ℝ U (C.Ψ z)) (hV : DifferentiableAt ℝ V (C.Ψ z))
        (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Metric.ball 0 C.δ))
        (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Metric.ball 0 C.δ))
        (hUu : (U ∘ C.Ψ) =ᶠ[nhds z] fun w => u (w 1, w 2))
        (hVv : (V ∘ C.Ψ) =ᶠ[nhds z] fun w => v (w 1, w 2)) :
        invGradInner4 S₀.g U V (C.Ψ z) =
          transversePair G_11 G_12 G_22 (pderiv2_0 u p) (pderiv2_1 u p)
            (pderiv2_0 v p) (pderiv2_1 v p) / Real.sqrt (q_det p) := by
      obtain ⟨hu0, hu1, hu2, hu3⟩ := pderiv4_lift12 (y := z)
        ((hu.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
      obtain ⟨hv0, hv1, hv2, hv3⟩ := pderiv4_lift12 (y := z)
        ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
      rw [← invGradInner4_pullback_eq hΨ_d hU hV hJz hGz]
      change ∑ μ, ∑ ν, (h z)⁻¹ μ ν * pderiv4 μ (U ∘ C.Ψ) z * pderiv4 ν (V ∘ C.Ψ) z = _
      rw [hhz, hinv_mat]
      simp only [pderiv4_eq_of_eventuallyEq hUu, pderiv4_eq_of_eventuallyEq hVv,
        Fin.sum_univ_four, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
        Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        zero_mul, mul_zero, zero_add, add_zero]
      exact transversePair_scaled _ _ _ _ _ _ _ hq_pos
    have hρρ := hpair (u := ρ_c) (v := ρ_c) hρ4_d hρ4_d hρc_cd hρc_cd hev_ρ hev_ρ
    have hρz := hpair (u := ρ_c) (v := z_c) hρ4_d hz4_d hρc_cd hzc_cd hev_ρ hev_z
    have hzz := hpair (u := z_c) (v := z_c) hz4_d hz4_d hzc_cd hzc_cd hev_z hev_z
    have hε : (D_out.ε_z * C.ε_jac) ^ 2 = 1 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rcases C.ε_jac_cases with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    obtain ⟨horth, hnorm⟩ :=
      transversePair_conjugate (a := G_11) (b := G_12) (c := G_22)
        (u := pderiv2_0 ρ_c p) (v := pderiv2_1 ρ_c p)
        (x := pderiv2_0 z_c p) (y := pderiv2_1 z_c p)
        (hpos_props p hp).2.2.2 hε (hzc_pde p hp).1 (hzc_pde p hp).2
    refine ⟨?_, ?_, ?_⟩
    · rw [hρρ]; unfold transversePair; ring
    · rw [hρz, horth, zero_div]
    · rw [hzz, hnorm, hρρ]
  refine ⟨hcomp_eq, fun z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hinv_props z hz
    have hz_sl : slice12 (z 1, z 2) ∈ openBox4 C.δ :=
      slice12_mem_openBox4 C.δ_pos (hmem_ball12 hz)
    obtain ⟨h1_sl, _, _⟩ := hinv_props (slice12 (z 1, z 2)) hz_sl
    have hsl_12 : ((slice12 (z 1, z 2)) 1, (slice12 (z 1, z 2)) 2) = (z 1, z 2) := rfl
    rw [hsl_12] at h1_sl
    exact ⟨h2, h3, h1.trans h1_sl.symm⟩
  · have hz_sl : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    obtain ⟨h1_sl, _, _⟩ := hinv_props (slice12 p) hz_sl
    have hsl_p : ((slice12 p) 1, (slice12 p) 2) = p := by
      rcases p with ⟨p1, p2⟩; rfl
    rw [hsl_p] at h1_sl
    have hsq_q_ne : Real.sqrt (q_det p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos_props p hp).2.2.1)
    obtain ⟨hz_pde0, hz_pde1⟩ := hzc_pde p hp
    have hz_pde0' : pderiv2_0 z_c p =
        D_out.ε_z * C.ε_jac *
          ((-h (slice12 p) 1 2 / Real.sqrt (q_det p)) * pderiv2_0 ρ_c p +
            (h (slice12 p) 1 1 / Real.sqrt (q_det p)) * pderiv2_1 ρ_c p) := hz_pde0
    have hz_pde1' : pderiv2_1 z_c p =
        -(D_out.ε_z * C.ε_jac) *
          ((h (slice12 p) 2 2 / Real.sqrt (q_det p)) * pderiv2_0 ρ_c p +
            (-h (slice12 p) 1 2 / Real.sqrt (q_det p)) * pderiv2_1 ρ_c p) := hz_pde1
    change pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p =
      -(D_out.ε_z * C.ε_jac) * Real.sqrt (q_det p) * invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p))
    rw [h1_sl, hz_pde0', hz_pde1']
    field_simp [hsq_q_ne]
    ring

/-! ### 4b. Transverse Weyl Ricci difference formula (`weylCustomF_ricci_diff4`) -/

/-- Smoothness of `invGradInner4 g f₁ f₂` on any open Lorentzian domain `Ω`. -/
lemma contDiffOn_invGradInner4
    {Ω : Set Vec4} {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g Ω)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ Ω) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (invGradInner4 g f₁ f₂) Ω := by
  unfold invGradInner4
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) Ω := fun x hx =>
    (contDiffAt_matrix_inv_entry4
      (fun a b => (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx))
      (ne_of_lt (hg.lorentzian x hx).det_neg) μ ν).contDiffWithinAt
  exact (hinv.mul (contDiffOn_pderiv4_top μ hg.open_domain hf₁)).mul
    (contDiffOn_pderiv4_top ν hg.open_domain hf₂)

/-- Stationary invariance of `invGradInner4 S.toExterior.g f₁ f₂` for time-independent `f₁, f₂`. -/
lemma invGradInner4_stationary_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {Ω : Set Vec4} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ stationaryCylinder4 S.toExterior.Ω₃)
    (hΩ_st : ∀ (s : ℝ) {w : Vec4}, w ∈ Ω → stationaryFlow4 s w ∈ Ω)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ Ω) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ Ω)
    (hf₁_st : ∀ s : ℝ, ∀ w : Vec4, f₁ (stationaryFlow4 s w) = f₁ w)
    (hf₂_st : ∀ s : ℝ, ∀ w : Vec4, f₂ (stationaryFlow4 s w) = f₂ w)
    (s : ℝ) {x : Vec4} (hx : x ∈ Ω) :
    invGradInner4 S.toExterior.g f₁ f₂ (stationaryFlow4 s x) =
      invGradInner4 S.toExterior.g f₁ f₂ x := by
  let S₀ := S.toExterior
  have hsx : stationaryFlow4 s x ∈ Ω := hΩ_st s hx
  have hst_d : DifferentiableAt ℝ (stationaryFlow4 s) x := by
    have heq : stationaryFlow4 s = fun w : Vec4 => w + s • basisVec4 0 :=
      funext fun w => stationaryFlow4_eq_add_smul s w
    rw [heq]
    exact differentiableAt_id.add (differentiableAt_const _)
  have hf₁_d : DifferentiableAt ℝ f₁ (stationaryFlow4 s x) :=
    ((hf₁.contDiffAt (hΩ_open.mem_nhds hsx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf₂_d : DifferentiableAt ℝ f₂ (stationaryFlow4 s x) :=
    ((hf₂.contDiffAt (hΩ_open.mem_nhds hsx)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_id : jacobianMat4 (stationaryFlow4 s) x = 1 := jacobianMat4_stationaryFlow4 s x
  have hJ_u : IsUnit (jacobianMat4 (stationaryFlow4 s) x).det := by
    rw [hJ_id, Matrix.det_one]; exact isUnit_one
  have hG_u : IsUnit (S₀.g (stationaryFlow4 s x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ (hΩ_sub hsx)).det_neg)
  rw [← invGradInner4_pullback_eq hst_d hf₁_d hf₂_d hJ_u hG_u]
  have hpb_eq : ∀ w ∈ Ω, pullbackSym2_4 (stationaryFlow4 s) S₀.g w = S₀.g w := by
    intro w hw
    change (jacobianMat4 (stationaryFlow4 s) w).transpose * S₀.g (stationaryFlow4 s w) *
        jacobianMat4 (stationaryFlow4 s) w = S₀.g w
    rw [jacobianMat4_stationaryFlow4 s w, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact S₀.g_stationaryFlow4_eq s (hΩ_sub hw)
  have hf1_c : f₁ ∘ stationaryFlow4 s = f₁ := funext (hf₁_st s)
  have hf2_c : f₂ ∘ stationaryFlow4 s = f₂ := funext (hf₂_st s)
  rw [hf1_c, hf2_c]
  unfold invGradInner4
  simp only [hpb_eq x hx]
  rfl

/-- `{0, 3} ⊕ {1, 2}` block-diagonal Weyl–Papapetrou metric with Extremal Kerr `{0, 3}` Killing
block and arbitrary transverse conformal factor `F(y 1, y 2)`. -/
def weylCustomFMetric4 (M a : ℝ) (F : ℝ × ℝ → ℝ) : Sym2Field4 :=
  fun y =>
    let ρ := y 1
    let z := y 2
    let X := ekErnstX M ρ z
    let om_ek := ekOmega M a ρ z
    let f := F (ρ, z)
    let g00 := -ρ ^ 2 / X + X * om_ek ^ 2
    let g03 := X * om_ek
    Matrix.of (tab4
      (tab4 g00 0 0 g03)
      (tab4 0 f 0 0)
      (tab4 0 0 f 0)
      (tab4 g03 0 0 X))

lemma ekWeylMetric4_eq_weylCustomFMetric4 (M a : ℝ) :
    ekWeylMetric4 M a = weylCustomFMetric4 M a (fun p => ekConformalF M p.1 p.2) :=
  rfl

lemma isSymm_weylCustomFMetric4 (M a : ℝ) (F : ℝ × ℝ → ℝ) (y : Vec4) :
    (weylCustomFMetric4 M a F y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weylCustomFMetric4]
  fin_cases i <;> fin_cases j <;> rfl

lemma weylCustomFMetric4_inv
    {M : ℝ} (hM : 0 < M) (a : ℝ) (F : ℝ × ℝ → ℝ) {y : Vec4}
    (hy : y ∈ weylHalfSpace4) (hF_pos : 0 < F (y 1, y 2)) :
    let ρ := y 1
    let z := y 2
    let X := ekErnstX M ρ z
    let om_ek := ekOmega M a ρ z
    let f := F (ρ, z)
    let g00 := -ρ ^ 2 / X + X * om_ek ^ 2
    let g03 := X * om_ek
    (weylCustomFMetric4 M a F y)⁻¹ =
      Matrix.of (tab4
        (tab4 (-X / ρ ^ 2) 0 0 (g03 / ρ ^ 2))
        (tab4 0 (1 / f) 0 0)
        (tab4 0 0 (1 / f) 0)
        (tab4 (g03 / ρ ^ 2) 0 0 (-g00 / ρ ^ 2))) := by
  intro ρ z X om_ek f g00 g03
  have hρ_pos : 0 < ρ := hy
  have hX_pos : 0 < X := ekErnstX_pos hM hρ_pos z
  have hX_ne : X ≠ 0 := ne_of_gt hX_pos
  have hW_eq : (weylCustomFMetric4 M a F y 0 3) ^ 2 -
      weylCustomFMetric4 M a F y 0 0 * weylCustomFMetric4 M a F y 3 3 = ρ ^ 2 := by
    simp only [weylCustomFMetric4, Matrix.of_apply, tab4_zero, tab4_three]
    dsimp only [ρ, z, X, om_ek] at hX_ne ⊢
    field_simp [hX_ne]; ring
  have hq_eq : weylCustomFMetric4 M a F y 1 1 * weylCustomFMetric4 M a F y 2 2 -
      (weylCustomFMetric4 M a F y 1 2) ^ 2 = f ^ 2 := by
    simp only [weylCustomFMetric4, Matrix.of_apply, tab4_one, tab4_two]
    dsimp only [f, ρ, z]; ring
  have hW_ne : (weylCustomFMetric4 M a F y 0 3) ^ 2 -
      weylCustomFMetric4 M a F y 0 0 * weylCustomFMetric4 M a F y 3 3 ≠ 0 := by
    rw [hW_eq]; exact pow_ne_zero 2 (ne_of_gt hρ_pos)
  have hq_ne : weylCustomFMetric4 M a F y 1 1 * weylCustomFMetric4 M a F y 2 2 -
      (weylCustomFMetric4 M a F y 1 2) ^ 2 ≠ 0 := by
    rw [hq_eq]; exact pow_ne_zero 2 (ne_of_gt hF_pos)
  have horth : weylCustomFMetric4 M a F y 0 1 = 0 ∧ weylCustomFMetric4 M a F y 0 2 = 0 ∧
      weylCustomFMetric4 M a F y 3 1 = 0 ∧ weylCustomFMetric4 M a F y 3 2 = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hinv := block03_12_inv_entries4 (isSymm_weylCustomFMetric4 M a F y) horth hW_ne hq_ne
  dsimp only [] at hinv
  rw [hinv, hW_eq, hq_eq]
  have hf_ne : f ≠ 0 := ne_of_gt hF_pos
  have hf : f / f ^ 2 = 1 / f := by field_simp
  change Matrix.of (tab4
    (tab4 (-X / ρ ^ 2) 0 0 (g03 / ρ ^ 2))
    (tab4 0 (f / f ^ 2) (-(0 : ℝ) / f ^ 2) 0)
    (tab4 0 (-(0 : ℝ) / f ^ 2) (f / f ^ 2) 0)
    (tab4 (g03 / ρ ^ 2) 0 0 (-g00 / ρ ^ 2))) = _
  rw [hf, neg_zero, zero_div]

lemma pderiv4_zero_of_shift_eq {H : Vec4 → ℝ} {x : Vec4} {μ : Fin 4}
    (hind : ∀ t : ℝ, H (x + t • basisVec4 μ) = H x) :
    pderiv4 μ H x = 0 := by
  by_cases hd : DifferentiableAt ℝ H x
  · exact pderiv4_eq_zero_of_indep hd hind
  · unfold pderiv4; rw [fderiv_zero_of_not_differentiableAt hd]; rfl

private lemma weylCustomFMetric4_christoffel
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    let h_EK := ekWeylMetric4 M a
    let u₁ := pderiv2_0 F (y 1, y 2) / (2 * F (y 1, y 2))
    let u₂ := pderiv2_1 F (y 1, y 2) / (2 * F (y 1, y 2))
    (∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 → ∀ j : Fin 4, j = 1 ∨ j = 2 →
      christoffel4 h_F y σ i j = 0) ∧
    (∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ b : Fin 4, b = 0 ∨ b = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      christoffel4 h_F y σ b i = christoffel4 h_EK y σ b i ∧
      christoffel4 h_F y σ i b = christoffel4 h_EK y σ i b) ∧
    (christoffel4 h_F y 0 0 1 + christoffel4 h_F y 3 3 1 = 1 / y 1 ∧
     christoffel4 h_F y 0 0 2 + christoffel4 h_F y 3 3 2 = 0) ∧
    (∀ k : Fin 4, k = 1 ∨ k = 2 → ∀ b : Fin 4, b = 0 ∨ b = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      christoffel4 h_F y k b i = 0 ∧ christoffel4 h_F y k i b = 0) ∧
    (christoffel4 h_F y 1 1 1 = u₁ ∧ christoffel4 h_F y 1 1 2 = u₂ ∧
     christoffel4 h_F y 1 2 1 = u₂ ∧ christoffel4 h_F y 1 2 2 = -u₁ ∧
     christoffel4 h_F y 2 1 1 = -u₂ ∧ christoffel4 h_F y 2 1 2 = u₁ ∧
     christoffel4 h_F y 2 2 1 = u₁ ∧ christoffel4 h_F y 2 2 2 = u₂) := by
  intro h_F h_EK u₁ u₂
  have hy_half : y ∈ weylHalfSpace4 := hU₂_sub hy
  have hρ_pos : 0 < y 1 := hy_half
  have hρ_ne : y 1 ≠ 0 := ne_of_gt hρ_pos
  have hFy_pos : 0 < F (y 1, y 2) := hF_pos _ hy
  have hFEK_pos : 0 < ekConformalF M (y 1) (y 2) := ekConformalF_pos hM hρ_pos (y 2)
  have hinv_F := weylCustomFMetric4_inv hM a F hy_half hFy_pos
  have hinv_EK := weylCustomFMetric4_inv hM a (fun p => ekConformalF M p.1 p.2) hy_half hFEK_pos
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hinv_EK
  have hstat (G : ℝ × ℝ → ℝ) {b : Fin 4} (hb : b = 0 ∨ b = 3) (μ ν : Fin 4) :
      pderiv4 b (fun w => weylCustomFMetric4 M a G w μ ν) y = 0 := by
    apply pderiv4_zero_of_shift_eq; intro t
    have h1 : (y + t • basisVec4 b) 1 = y 1 := by rcases hb with rfl | rfl <;> simp [basisVec4]
    have h2 : (y + t • basisVec4 b) 2 = y 2 := by rcases hb with rfl | rfl <;> simp [basisVec4]
    dsimp only [weylCustomFMetric4]; rw [h1, h2]
  have hp_F {b : Fin 4} (hb : b = 0 ∨ b = 3) (μ ν : Fin 4) :
      pderiv4 b (fun w => h_F w μ ν) y = 0 := hstat F hb μ ν
  have hp_EK {b : Fin 4} (hb : b = 0 ∨ b = 3) (μ ν : Fin 4) :
      pderiv4 b (fun w => h_EK w μ ν) y = 0 := hstat (fun p => ekConformalF M p.1 p.2) hb μ ν
  have hp0_F := hp_F (Or.inl rfl)
  have hp3_F := hp_F (Or.inr rfl)
  have hcross {i b : Fin 4} (hi : i = 1 ∨ i = 2) (hb : b = 0 ∨ b = 3) :
      (fun w => h_F w i b) = (fun _ => (0 : ℝ)) ∧
      (fun w => h_F w b i) = (fun _ => (0 : ℝ)) := by
    rcases hi with rfl | rfl <;> rcases hb with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hsymm (G : ℝ × ℝ → ℝ) (k i j : Fin 4) :
      christoffel4 (weylCustomFMetric4 M a G) y k i j =
      christoffel4 (weylCustomFMetric4 M a G) y k j i :=
    christoffel4_symm_on isOpen_univ (fun w _ => isSymm_weylCustomFMetric4 M a G w)
      (mem_univ y) k i j
  have hp_zero_const : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) y = 0 := by
    intro μ; exact pderiv4_zero_of_shift_eq fun _ => rfl
  have hF_d : DifferentiableAt ℝ F (y 1, y 2) :=
    ((hF_cd.contDiffAt (hU₂_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  obtain ⟨_, hp1_f, hp2_f, _⟩ := pderiv4_lift12 hF_d
  -- 1. `Γ^a_{i j} = 0`:
  have h1_part : ∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      ∀ j : Fin 4, j = 1 ∨ j = 2 → christoffel4 h_F y σ i j = 0 := by
    intro σ hσ i hi j hj
    unfold christoffel4
    dsimp only [] at hinv_F
    rw [show (h_F y)⁻¹ = _ from hinv_F]
    rcases hσ with rfl | rfl <;>
      simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        hp0_F, hp3_F, zero_mul, (hcross hi (Or.inl rfl)).1, (hcross hi (Or.inr rfl)).1,
        (hcross hj (Or.inl rfl)).1, (hcross hj (Or.inr rfl)).1, hp_zero_const,
        add_zero, sub_zero, mul_zero]
  -- 2. `Γ^a_{b i}(h_F) = Γ^a_{b i}(h_EK)`:
  have h2_part : ∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ b : Fin 4, b = 0 ∨ b = 3 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y σ b i = christoffel4 h_EK y σ b i ∧
        christoffel4 h_F y σ i b = christoffel4 h_EK y σ i b := by
    intro σ hσ b hb i hi
    -- The entire covariant row b and contravariant row σ belong to
    -- the Killing block. Both are independent of the transverse factor.
    have hcov (w : Vec4) : h_F w b = h_EK w b := by
      dsimp only [h_F, h_EK]
      rw [ekWeylMetric4_eq_weylCustomFMetric4]
      funext c
      rcases hb with rfl | rfl <;>
        simp only [weylCustomFMetric4, Matrix.of_apply, tab4_zero, tab4_three]
    have hinv : (h_F y)⁻¹ σ = (h_EK y)⁻¹ σ := by
      dsimp only [] at hinv_F hinv_EK
      rw [show (h_F y)⁻¹ = _ from hinv_F, show (h_EK y)⁻¹ = _ from hinv_EK]
      funext c
      rcases hσ with rfl | rfl <;> simp only [Matrix.of_apply, tab4_zero, tab4_three]
    have he : christoffel4 h_F y σ b i = christoffel4 h_EK y σ b i := by
      unfold christoffel4
      simp only [hinv, hp_F hb, hp_EK hb, hcov]
    exact ⟨he, (hsymm F σ i b).trans
      (he.trans (hsymm (fun p => ekConformalF M p.1 p.2) σ b i))⟩
  -- 3. Jacobi trace `Γ^0_{0 1} + Γ^3_{3 1} = 1 / y 1`, `Γ^0_{0 2} + Γ^3_{3 2} = 0`:
  have h3_part : christoffel4 h_F y 0 0 1 + christoffel4 h_F y 3 3 1 = 1 / y 1 ∧
      christoffel4 h_F y 0 0 2 + christoffel4 h_F y 3 3 2 = 0 := by
    let X₄ : Vec4 → ℝ := fun w => ekErnstX M (w 1) (w 2)
    let om₄ : Vec4 → ℝ := fun w => ekOmega M a (w 1) (w 2)
    let g00₄ : Vec4 → ℝ := fun w => -(w 1) ^ 2 / X₄ w + X₄ w * (om₄ w) ^ 2
    let g03₄ : Vec4 → ℝ := fun w => X₄ w * om₄ w
    have hpair_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, w 2)) weylHalfSpace4 :=
      (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4).prodMk
        (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4)
    have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₄ weylHalfSpace4 :=
      (contDiffOn_ekErnstX hM).comp hpair_cd fun _ hw => hw
    have hom_cd : ContDiffOn ℝ (⊤ : ℕ∞) om₄ weylHalfSpace4 :=
      (contDiffOn_ekOmega hM a).comp hpair_cd fun _ hw => hw
    have hX_d : DifferentiableAt ℝ X₄ y :=
      ((hX_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hom_d : DifferentiableAt ℝ om₄ y :=
      ((hom_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc1_d : DifferentiableAt ℝ (fun w : Vec4 => w 1) y := (coordCLM4 1).differentiableAt
    have hg00_cd : ContDiffOn ℝ (⊤ : ℕ∞) g00₄ weylHalfSpace4 :=
      ((((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4).pow 2).neg).div hX_cd
        fun w hw => ne_of_gt (ekErnstX_pos hM hw (w 2))).add (hX_cd.mul (hom_cd.pow 2))
    have hg00_d : DifferentiableAt ℝ g00₄ y :=
      ((hg00_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hg03_d : DifferentiableAt ℝ g03₄ y := hX_d.mul hom_d
    have hev_det : (fun w : Vec4 => (g03₄ w) ^ 2 - g00₄ w * X₄ w) =ᶠ[nhds y]
        fun w : Vec4 => (w 1) ^ 2 := by
      filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy_half] with w hw
      have hXw : X₄ w ≠ 0 := ne_of_gt (ekErnstX_pos hM hw (w 2))
      dsimp only [g03₄, g00₄]; field_simp [hXw]; ring
    have htr_i : ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y 0 0 i + christoffel4 h_F y 3 3 i =
          pderiv4 i (fun w : Vec4 => (w 1) ^ 2) y / (2 * (y 1) ^ 2) := by
      intro i hi
      have hpi : pderiv4 i (fun z => (g03₄ ^ 2) z - (g00₄ * X₄) z) y =
          pderiv4 i (fun w : Vec4 => (w 1) ^ 2) y :=
        pderiv4_eq_of_eventuallyEq hev_det i
      rw [pderiv4_sub (hg03_d.pow 2) (hg00_d.mul hX_d) i] at hpi
      have hp_g03 : pderiv4 i (g03₄ ^ 2) y = pderiv4 i (fun z => (g03₄ z) ^ 2) y := rfl
      have hp_g00 : pderiv4 i (g00₄ * X₄) y = pderiv4 i (fun z => g00₄ z * X₄ z) y := rfl
      rw [hp_g03, hp_g00, pderiv4_pow hg03_d 2 i, pderiv4_mul hg00_d hX_d i] at hpi
      unfold christoffel4
      dsimp only [] at hinv_F
      rw [show (h_F y)⁻¹ = _ from hinv_F]
      simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        hp0_F, hp3_F, zero_mul, add_zero, zero_add, sub_zero]
      change (1 / 2 : ℝ) * ((-X₄ y / (y 1) ^ 2) * pderiv4 i g00₄ y +
          (g03₄ y / (y 1) ^ 2) * pderiv4 i g03₄ y) +
        (1 / 2 : ℝ) * ((g03₄ y / (y 1) ^ 2) * pderiv4 i g03₄ y +
          (-g00₄ y / (y 1) ^ 2) * pderiv4 i X₄ y) = _
      rw [← hpi]
      field_simp [hρ_ne]; ring
    constructor
    · rw [htr_i 1 (Or.inl rfl), pderiv4_pow hc1_d 2 1]
      have hp11 : pderiv4 1 (coordCLM4 1) y = 1 := by
        unfold pderiv4; rw [(coordCLM4 1).fderiv]; simp [coordCLM4, basisVec4]
      change (2 : ℝ) * (y 1) ^ (2 - 1) * pderiv4 1 (coordCLM4 1) y / (2 * (y 1) ^ 2) = 1 / y 1
      rw [hp11]; field_simp [hρ_ne]; ring
    · rw [htr_i 2 (Or.inr rfl), pderiv4_pow hc1_d 2 2]
      have hp21 : pderiv4 2 (coordCLM4 1) y = 0 := by
        unfold pderiv4; rw [(coordCLM4 1).fderiv]; simp [coordCLM4, basisVec4]
      change (2 : ℝ) * (y 1) ^ (2 - 1) * pderiv4 2 (coordCLM4 1) y / (2 * (y 1) ^ 2) = 0
      rw [hp21]; ring
  -- 4. `Γ^k_{b i} = Γ^k_{i b} = 0` (`k, i ∈ {1, 2}, b ∈ {0, 3}`):
  have h4_part : ∀ k : Fin 4, k = 1 ∨ k = 2 → ∀ b : Fin 4, b = 0 ∨ b = 3 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y k b i = 0 ∧ christoffel4 h_F y k i b = 0 := by
    intro k hk b hb i hi
    have he : christoffel4 h_F y k b i = 0 := by
      unfold christoffel4
      dsimp only [] at hinv_F
      rw [show (h_F y)⁻¹ = _ from hinv_F]
      rcases hk with rfl | rfl <;>
        simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
          zero_mul, hp_F hb, (hcross hi hb).2, (hcross (Or.inl rfl) hb).2,
          (hcross (Or.inr rfl) hb).2, hp_zero_const, add_zero, sub_zero, mul_zero]
    exact ⟨he, (hsymm F k i b).trans he⟩
  -- Each transverse row contracts a single inverse entry. Compute the row
  -- before specializing its two covariant indices.
  have hrow (k : Fin 4) (hk : k = 1 ∨ k = 2) (i j : Fin 4) :
      christoffel4 h_F y k i j =
        (pderiv4 i (fun w => h_F w j k) y + pderiv4 j (fun w => h_F w i k) y -
          pderiv4 k (fun w => h_F w i j) y) / (2 * F (y 1, y 2)) := by
    unfold christoffel4
    dsimp only [] at hinv_F
    rw [show (h_F y)⁻¹ = _ from hinv_F]
    rcases hk with rfl | rfl <;>
      simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        zero_mul, add_zero, zero_add, div_eq_mul_inv, _root_.mul_inv_rev] <;> ring
  have h11_eq : (fun w => h_F w 1 1) = (fun w : Vec4 => F (w 1, w 2)) := rfl
  have h22_eq : (fun w => h_F w 2 2) = (fun w : Vec4 => F (w 1, w 2)) := rfl
  have h12_eq : (fun w => h_F w 1 2) = (fun _ : Vec4 => (0 : ℝ)) := rfl
  have h21_eq : (fun w => h_F w 2 1) = (fun _ : Vec4 => (0 : ℝ)) := rfl
  refine ⟨h1_part, h2_part, h3_part, h4_part, ?_⟩
  simp only [hrow 1 (Or.inl rfl), hrow 2 (Or.inr rfl), h11_eq, h22_eq, h12_eq, h21_eq,
    hp1_f, hp2_f, hp_zero_const, add_zero, zero_add, add_sub_cancel_right, sub_zero,
    zero_sub, neg_div, u₁, u₂, and_self]

private lemma weylCustomFMetric4_riemann12_sum
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    (riemann4 h_F y 1 1 1 1 + riemann4 h_F y 2 1 2 1) -
      (riemann4 h_F y 1 2 1 2 + riemann4 h_F y 2 2 2 2) = 0 ∧
    riemann4 h_F y 1 1 1 2 + riemann4 h_F y 2 1 2 2 = 0 := by
  intro h_F
  let U_W : Set Vec4 := {w : Vec4 | (w 1, w 2) ∈ U₂}
  have hUW_open : IsOpen U_W :=
    hU₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  let G₂ : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * Real.log (F p)
  have hG₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) G₂ U₂ := fun p hp =>
    (contDiffAt_const.mul
      ((hF_cd.contDiffAt (hU₂_open.mem_nhds hp)).log (ne_of_gt (hF_pos p hp)))).contDiffWithinAt
  let γ₄ : Vec4 → ℝ := fun w => G₂ (w 1, w 2)
  have hγ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₄ U_W :=
    hG₂_cd.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn fun _ hw => hw
  have hγ_pderiv : ∀ w ∈ U_W,
      pderiv4 1 γ₄ w = pderiv2_0 F (w 1, w 2) / (2 * F (w 1, w 2)) ∧
      pderiv4 2 γ₄ w = pderiv2_1 F (w 1, w 2) / (2 * F (w 1, w 2)) := by
    intro w hw
    have hF_d : DifferentiableAt ℝ F (w 1, w 2) :=
      ((hF_cd.contDiffAt (hU₂_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
    have hG₂_hd : HasFDerivAt G₂ (((1 / 2 : ℝ) * (F (w 1, w 2))⁻¹) • fderiv ℝ F (w 1, w 2))
        (w 1, w 2) := by
      have h1 := (hF_d.hasFDerivAt.log (ne_of_gt (hF_pos _ hw))).const_mul (1 / 2 : ℝ)
      rw [smul_smul] at h1
      exact h1
    obtain ⟨_, hp1, hp2, _⟩ := pderiv4_lift12 hG₂_hd.differentiableAt
    have hFp_ne : F (w 1, w 2) ≠ 0 := ne_of_gt (hF_pos _ hw)
    refine ⟨?_, ?_⟩
    · change pderiv4 1 (fun z : Vec4 => G₂ (z 1, z 2)) w = _
      rw [hp1]; unfold pderiv2_0 directional; rw [hG₂_hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      field_simp [hFp_ne]
    · change pderiv4 2 (fun z : Vec4 => G₂ (z 1, z 2)) w = _
      rw [hp2]; unfold pderiv2_1 directional; rw [hG₂_hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      field_simp [hFp_ne]
  -- The entire transverse block is the first jet of log √F.
  have hΓ : ∀ᶠ w in nhds y,
      christoffel4 h_F w 1 1 1 = pderiv4 1 γ₄ w ∧ christoffel4 h_F w 1 1 2 = pderiv4 2 γ₄ w ∧
      christoffel4 h_F w 1 2 1 = pderiv4 2 γ₄ w ∧ christoffel4 h_F w 1 2 2 = -pderiv4 1 γ₄ w ∧
      christoffel4 h_F w 2 1 1 = -pderiv4 2 γ₄ w ∧ christoffel4 h_F w 2 1 2 = pderiv4 1 γ₄ w ∧
      christoffel4 h_F w 2 2 1 = pderiv4 1 γ₄ w ∧ christoffel4 h_F w 2 2 2 = pderiv4 2 γ₄ w := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    rw [(hγ_pderiv w hw).1, (hγ_pderiv w hw).2]
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2
  obtain ⟨c111, c112, c121, c122, c211, c212, c221, c222⟩ := hΓ.self_of_nhds
  simp only [Filter.eventually_and] at hΓ
  obtain ⟨e111, e112, e121, e122, e211, _, e221, e222⟩ := hΓ
  have hzero : ∀ b : Fin 4, b = 0 ∨ b = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      ∀ j : Fin 4, j = 1 ∨ j = 2 → christoffel4 h_F y b i j = 0 :=
    (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy).1
  have hcomm12 : pderiv4 1 (pderiv4 2 γ₄) y = pderiv4 2 (pderiv4 1 γ₄) y :=
    pderiv4_comm 1 2 ((hγ₄_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp))
  constructor <;> unfold riemann4
  · rw [pderiv4_eq_of_eventuallyEq e111 1, pderiv4_eq_of_eventuallyEq e211 2,
        pderiv4_eq_of_eventuallyEq e221 1, pderiv4_eq_of_eventuallyEq e122 1,
        pderiv4_eq_of_eventuallyEq e222 2, pderiv4_eq_of_eventuallyEq e112 2,
        pderiv4_neg, pderiv4_neg]
    simp (disch := first | left; rfl | right; rfl) only [Fin.sum_univ_four, hzero,
      c111, c112, c121, c122, c211, c212, c221, c222, mul_zero]
    ring
  · rw [pderiv4_eq_of_eventuallyEq e121 1, pderiv4_eq_of_eventuallyEq e111 2,
        pderiv4_eq_of_eventuallyEq e221 2, hcomm12]
    simp (disch := first | left; rfl | right; rfl) only [Fin.sum_univ_four, hzero,
      c111, c112, c121, c122, c211, c221, c222, mul_zero]
    ring

/-- Transverse Ricci difference formula between `weylCustomFMetric4 M a F` and `ekWeylMetric4 M a`:
all `{0, 3}` second derivatives cancel identically, reducing `(R_{11} - R_{22}) - (R^EK_{11} - R^EK_{22})`
and `R_{12} - R^EK_{12}` to first logarithmic derivatives of `F / F_EK`. -/
lemma weylCustomF_ricci_diff4
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    let h_EK := ekWeylMetric4 M a
    let F_EK : ℝ × ℝ → ℝ := fun p => ekConformalF M p.1 p.2
    let p := (y 1, y 2)
    (ricci4 h_F y 1 1 - ricci4 h_F y 2 2) - (ricci4 h_EK y 1 1 - ricci4 h_EK y 2 2) =
      (1 / y 1) * (pderiv2_0 F p / F p - pderiv2_0 F_EK p / F_EK p) ∧
    ricci4 h_F y 1 2 - ricci4 h_EK y 1 2 =
      (1 / (2 * y 1)) * (pderiv2_1 F p / F p - pderiv2_1 F_EK p / F_EK p) := by
  intro h_F h_EK F_EK p
  have hFEK_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_EK U₂ := (contDiffOn_ekConformalF hM).mono hU₂_sub
  have hFEK_pos : ∀ q ∈ U₂, 0 < F_EK q := fun q hq => ekConformalF_pos hM (hU₂_sub hq) q.2
  let U_W : Set Vec4 := {w : Vec4 | (w 1, w 2) ∈ U₂}
  have hUW_open : IsOpen U_W :=
    hU₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  -- `{0, 3}` Riemann difference for `i, j ∈ {1, 2}`:
  have hriem03_diff : ∀ (i j : Fin 4), (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
      (riemann4 h_F y 0 i 0 j + riemann4 h_F y 3 i 3 j) -
        (riemann4 h_EK y 0 i 0 j + riemann4 h_EK y 3 i 3 j) =
      (1 / y 1) * (christoffel4 h_F y 1 j i - christoffel4 h_EK y 1 j i) := by
    intro i j hi hj
    obtain ⟨hc1_F, hc2_F, htr, _, _⟩ :=
      weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy
    have hc1_E := (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy).1
    rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hc1_E
    -- The vertical curvature difference for a single Killing direction.
    -- Both derivatives cancel, leaving the trace of the vertical connection.
    have hvertical (b : Fin 4) (hb : b = 0 ∨ b = 3) :
        riemann4 h_F y b i b j - riemann4 h_EK y b i b j =
          christoffel4 h_F y b b 1 * (christoffel4 h_F y 1 j i - christoffel4 h_EK y 1 j i) +
          christoffel4 h_F y b b 2 * (christoffel4 h_F y 2 j i - christoffel4 h_EK y 2 j i) := by
      have hd : (fun w => christoffel4 h_F w b j i) =ᶠ[nhds y]
          fun w => christoffel4 h_EK w b j i := by
        filter_upwards [hUW_open.mem_nhds hy] with w hw
        exact ((weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).1
          b hb j hj i hi).trans
          ((weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hw).1
            b hb j hj i hi).symm
      have he : (fun w => christoffel4 h_F w b b i) =ᶠ[nhds y]
          fun w => christoffel4 h_EK w b b i := by
        filter_upwards [hUW_open.mem_nhds hy] with w hw
        exact ((weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.1
          b hb b hb i hi).1
      unfold riemann4
      rw [pderiv4_eq_of_eventuallyEq hd b, pderiv4_eq_of_eventuallyEq he j]
      simp only [Fin.sum_univ_four]
      dsimp only [h_F, h_EK]
      rw [hc1_F 0 (Or.inl rfl) j hj i hi, hc1_F 3 (Or.inr rfl) j hj i hi,
          hc1_F b hb j hj 1 (Or.inl rfl), hc1_F b hb j hj 2 (Or.inr rfl),
          hc1_E 0 (Or.inl rfl) j hj i hi, hc1_E 3 (Or.inr rfl) j hj i hi,
          hc1_E b hb j hj 1 (Or.inl rfl), hc1_E b hb j hj 2 (Or.inr rfl),
          (hc2_F 0 (Or.inl rfl) b hb i hi).1, (hc2_F 3 (Or.inr rfl) b hb i hi).1,
          (hc2_F b hb 0 (Or.inl rfl) j hj).2, (hc2_F b hb 3 (Or.inr rfl) j hj).2,
          (hc2_F b hb b hb 1 (Or.inl rfl)).1, (hc2_F b hb b hb 2 (Or.inr rfl)).1]
      ring
    rw [add_sub_add_comm, hvertical 0 (Or.inl rfl), hvertical 3 (Or.inr rfl),
      add_add_add_comm, ← add_mul, ← add_mul]
    dsimp only [h_F]
    rw [htr.1, htr.2, zero_mul, add_zero]
  obtain ⟨hr12_diff_F, hr12_mix_F⟩ :=
    weylCustomFMetric4_riemann12_sum hM a hU₂_open hU₂_sub hF_cd hF_pos hy
  obtain ⟨hr12_diff_E, hr12_mix_E⟩ :=
    weylCustomFMetric4_riemann12_sum hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hr12_diff_E hr12_mix_E
  obtain ⟨_, _, _, _, hc5_F⟩ :=
    weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy
  obtain ⟨_, _, _, _, hc5_E⟩ :=
    weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hc5_E
  have hFp_ne : F p ≠ 0 := ne_of_gt (hF_pos p hy)
  have hFEKp_ne : F_EK p ≠ 0 := ne_of_gt (hFEK_pos p hy)
  have hρ_ne : y 1 ≠ 0 := ne_of_gt (hU₂_sub hy)
  have htrace (g : Sym2Field4) (i j : Fin 4) :
      ricci4 g y i j = (riemann4 g y 0 i 0 j + riemann4 g y 3 i 3 j) +
        (riemann4 g y 1 i 1 j + riemann4 g y 2 i 2 j) := by
    unfold ricci4; rw [Fin.sum_univ_four]; abel
  constructor
  · have hlin : (ricci4 h_F y 1 1 - ricci4 h_F y 2 2) -
        (ricci4 h_EK y 1 1 - ricci4 h_EK y 2 2) =
        (1 / y 1) * ((christoffel4 h_F y 1 1 1 - christoffel4 h_F y 1 2 2) -
          (christoffel4 h_EK y 1 1 1 - christoffel4 h_EK y 1 2 2)) := by
      simp only [htrace]
      linear_combination hriem03_diff 1 1 (Or.inl rfl) (Or.inl rfl) -
        hriem03_diff 2 2 (Or.inr rfl) (Or.inr rfl) + hr12_diff_F - hr12_diff_E
    rw [hlin]
    dsimp only [h_F, h_EK]
    rw [hc5_F.1, hc5_F.2.2.2.1, hc5_E.1, hc5_E.2.2.2.1]
    dsimp only [p] at hFp_ne hFEKp_ne ⊢
    field_simp [hρ_ne, hFp_ne, hFEKp_ne]; ring
  · rw [htrace, htrace, add_sub_add_comm, hriem03_diff 1 2 (Or.inl rfl) (Or.inr rfl)]
    dsimp only [h_F, h_EK]
    rw [hr12_mix_F, hr12_mix_E, sub_zero, add_zero, hc5_F.2.2.1, hc5_E.2.2.1]
    dsimp only [p] at hFp_ne hFEKp_ne ⊢
    field_simp [hρ_ne, hFp_ne, hFEKp_ne]

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
