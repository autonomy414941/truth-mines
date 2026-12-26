module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylRicciDifference4

/-!
# Off-Axis Connectedness, Frame-Dragging Identity, Conformal Factor Determination (`Φ_conf ≡ 1`), & Kerr–Schild Weyl Pullback

The proof of metric determination proceeds from the connectedness and
frame calculations in `WeylFrameDragging4` through the transverse Ricci identities
in `WeylRicciDifference4` to the conformal determination below.

1. **Connectedness of the Off-Axis Spatial Exterior `offAxisQ4 S A = {q ∈ Q | Z(0, q) ≠ 0}`**:
   Removing the codimension-2 symmetry axis from connected `S.toExterior.Q` preserves connectedness
   via local punctured `StationaryRot23BochnerChart4` neighborhoods around interior axis points.
2. **Off-Axis Frame-Dragging & Horizon Angular Velocity (`Ω_rot = a_KS / (2 M²)`)**:
   Combines `ernst_potentials_eq_ekErnst_off_axis4` with `localCircular_slice_ernst_and_cauchy_riemann4`
   and `ekErnst_cauchy_riemann` to prove `g(T, Z) / g(Z, Z) = D_out.ε_z * ekOmega M a_W ρ z_Weyl`
   everywhere off-axis, fixing the full `{0, 3}` Killing Gram block `(g_{TT}, g_{TZ}, g_{ZZ})` and
   establishing `S.toExterior.Ω_rot = a_KS / (2 * M ^ 2)` for `a_KS := D_out.ε_z * W_pot.a_W`
   (`|a_KS| = M > 0`).
3. **Global Closed-Form Cylindrical-Weyl ↔ Kerr–Schild Diffeomorphism & `Ric(g_EK_Weyl) = 0`**:
   Defines `weylCylToKerrSchild4 M a` and `kerrSchildToWeylCyl4 M a` globally across
   `ℝ × (ℝ³ \ {0}) ↔ stationaryCylinder4 (extremalKerrExterior3 M)` (smooth across both symmetry
   axis rays `u₁ = u₂ = 0, z ≠ 0`), verifies exact `(T, axialFlow4)`-equivariance and the
   Weyl–Papapetrou pullback metric `ekWeylMetric4 M a`, and transports `Ric = 0` from
   `kerrSchildKerrMetric4 M a` via `ricci4_pullback_on`.
4. **Conformal Ratio Determination (`Φ_conf ≡ 1` on `offAxisQ4 S A`)**:
   Subtracts the transverse `R_{11} - R_{22}` and `R_{12}` Einstein vacuum equations against
   `ekWeylMetric4 M a_KS` on `{Φ_conf > 0}` and calibrates `Φ_conf → 1` at an interior symmetry
   axis point `q_ax ∈ Γ_plus`, proving `g⁻¹(dρ_4, dρ_4) = g⁻¹(dz_4, dz_4) = 1 / ekConformalF M ρ z_Weyl > 0`
   and `g⁻¹(dρ_4, dz_4) = 0` everywhere on `offAxisQ4 S A`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-! ### 4c. Local constancy of `conformalRatio3` on `{Φ_conf > 0}` -/

/-- Off-axis transverse conformal ratio
`Φ_conf(q) := ekConformalF M (ρ_4 (0, q)) (z_Weyl q) * g⁻¹(dρ_4, dρ_4)(0, q)`. -/
def conformalRatio3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) (q : Vec3) : ℝ :=
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q)) (W_pot.z_Weyl q) *
    invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q)

lemma contDiffOn_conformalRatio3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ContDiffOn ℝ (⊤ : ℕ∞) (conformalRatio3 S A E_col G_tw D_out W_pot) (offAxisQ4 S A) := by
  have hg_off : IsSmoothLorentzianMetric4 S.toExterior.g (offAxisExterior4 S A) :=
    ⟨isOpen_offAxisExterior4 S A,
     fun a b => (S.toExterior.vacuum.smooth a b).mono fun _ hx => S.toExterior.Q_sub_Ω₃ hx.1,
     fun x hx => S.toExterior.vacuum.lorentzian x (S.toExterior.Q_sub_Ω₃ hx.1)⟩
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A)) (offAxisExterior4 S A) :=
    contDiffOn_invGradInner4 hg_off (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
  intro q hq
  have hx0_off : spacetimePoint4 0 q ∈ offAxisExterior4 S A := ⟨hq.1, hq.2⟩
  have hx0_nhds : offAxisExterior4 S A ∈ nhds (spacetimePoint4 0 q) :=
    (isOpen_offAxisExterior4 S A).mem_nhds hx0_off
  have hsp0_at : ContDiffAt ℝ (⊤ : ℕ∞) (spacetimePoint4 0) q :=
    contDiff_spacetimePoint4_zero.contDiffAt
  have hρ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => weylRho4 S A (spacetimePoint4 0 w)) q :=
    ((contDiffOn_weylRho4 S A).contDiffAt hx0_nhds).comp q hsp0_at
  have hz_at : ContDiffAt ℝ (⊤ : ℕ∞) W_pot.z_Weyl q :=
    W_pot.z_Weyl_smooth.contDiffAt (W_pot.W_ball'_open.mem_nhds (W_pot.Q_sub_W_ball' hq.1))
  have hinv_at : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A) (spacetimePoint4 0 w)) q :=
    (hinv_cd.contDiffAt hx0_nhds).comp q hsp0_at
  have hpair_in : (weylRho4 S A (spacetimePoint4 0 q), W_pot.z_Weyl q) ∈ weylHalfPlane := by
    have hx0_E : spacetimePoint4 0 q ∈ S.toExterior.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq.1
    exact Real.sqrt_pos.mpr ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hq.2).2
  have hFEK_p : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ekConformalF G_tw.M p.1 p.2)
      (weylRho4 S A (spacetimePoint4 0 q), W_pot.z_Weyl q) :=
    (contDiffOn_ekConformalF G_tw.M_pos).contDiffAt (isOpen_weylHalfPlane.mem_nhds hpair_in)
  have hFEK_at : ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekConformalF G_tw.M p.1 p.2) ∘
        fun w => (weylRho4 S A (spacetimePoint4 0 w), W_pot.z_Weyl w)) q :=
    ContDiffAt.comp q hFEK_p (hρ_at.prodMk hz_at)
  exact (hFEK_at.mul hinv_at).contDiffWithinAt

private lemma block12_entries_of_inv_diag4
    {M_mat : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : M_mat.IsSymm)
    (horth : M_mat 0 1 = 0 ∧ M_mat 0 2 = 0 ∧ M_mat 3 1 = 0 ∧ M_mat 3 2 = 0)
    (hdet : IsUnit M_mat.det)
    {c : ℝ} (hc : c ≠ 0)
    (hi11 : M_mat⁻¹ 1 1 = c) (hi12 : M_mat⁻¹ 1 2 = 0) (hi22 : M_mat⁻¹ 2 2 = c) :
    M_mat 1 1 = 1 / c ∧ M_mat 1 2 = 0 ∧ M_mat 2 1 = 0 ∧ M_mat 2 2 = 1 / c := by
  have h10 : M_mat 1 0 = 0 := (show M_mat 1 0 = M_mat 0 1 from hsym.apply 0 1).trans horth.1
  have h20 : M_mat 2 0 = 0 := (show M_mat 2 0 = M_mat 0 2 from hsym.apply 0 2).trans horth.2.1
  have h13 : M_mat 1 3 = 0 := (show M_mat 1 3 = M_mat 3 1 from hsym.apply 3 1).trans horth.2.2.1
  have h23 : M_mat 2 3 = 0 := (show M_mat 2 3 = M_mat 3 2 from hsym.apply 3 2).trans horth.2.2.2
  have hi21 : M_mat⁻¹ 2 1 = 0 := by
    have hinv_t : (M_mat⁻¹).transpose = M_mat⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsym.eq]
    have h1 := congr_fun (congr_fun hinv_t 1) 2
    simpa only [Matrix.transpose_apply, hi12] using h1
  have hmul : M_mat * M_mat⁻¹ = 1 := Matrix.mul_nonsing_inv M_mat hdet
  have he11 : M_mat 1 1 * c = 1 := by
    have h1 := congr_fun (congr_fun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, ↓reduceIte,
      h10, h13, hi11, hi21, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have he12 : M_mat 1 2 * c = 0 := by
    have h1 := congr_fun (congr_fun hmul 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, h10, h13, hi12, hi22, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have he22 : M_mat 2 2 * c = 1 := by
    have h1 := congr_fun (congr_fun hmul 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, ↓reduceIte,
      h20, h23, hi12, hi22, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have hm12 : M_mat 1 2 = 0 := (mul_eq_zero.mp he12).resolve_right hc
  have hm21 : M_mat 2 1 = 0 := (show M_mat 2 1 = M_mat 1 2 from hsym.apply 1 2).trans hm12
  exact ⟨by field_simp [hc]; linarith [he11], hm12, hm21, by field_simp [hc]; linarith [he22]⟩

private lemma pullback_localWeylChart_eq_weylCustomFMetric4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀)
    {U_W : Set Vec4} (hUW_open : IsOpen U_W) (_hUW_sub : U_W ⊆ weylHalfSpace4)
    {θ₂ : ℝ × ℝ → ℝ × ℝ}
    (hθ₂_diff : ∀ y ∈ U_W, DifferentiableAt ℝ θ₂ (y 1, y 2))
    (hΘ_maps : ∀ y ∈ U_W, mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3) ∈ openBox4 C.δ)
    (hΘ_unit : ∀ y ∈ U_W,
      IsUnit (jacobianMat4 (fun w : Vec4 =>
        mkVec4 (w 0) (θ₂ (w 1, w 2)).1 (θ₂ (w 1, w 2)).2 (w 3)) y).det)
    (hρz_inv : ∀ y ∈ U_W,
      weylRho4 S A (C.Ψ (mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3))) = y 1 ∧
      weylZ4 S A E_col G_tw D_out W_pot
        (C.Ψ (mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3))) = y 2)
    (hinv_pos : ∀ y ∈ U_W,
      0 < invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A)
        (C.Ψ (slice12 (θ₂ (y 1, y 2))))) :
    let S₀ := S.toExterior
    let a_KS := D_out.ε_z * W_pot.a_W
    let ρ_4 := weylRho4 S A
    let Θ₀ : Vec4 → Vec4 := fun w => mkVec4 (w 0) (θ₂ (w 1, w 2)).1 (θ₂ (w 1, w 2)).2 (w 3)
    let F_W : ℝ × ℝ → ℝ := fun p => 1 / invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))
    ∀ y ∈ U_W, pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g y = weylCustomFMetric4 G_tw.M a_KS F_W y := by
  intro S₀ a_KS ρ_4 Θ₀ F_W y hy
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  let z := Θ₀ y
  have hz_B : z ∈ openBox4 C.δ := hΘ_maps y hy
  have hx_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz_B
  have hx_off : C.Ψ z ∈ offAxisExterior4 S A := by
    rw [mem_offAxisExterior4_iff]
    refine ⟨hx_E, fun hZ0 => ?_⟩
    have hX_pos : 0 < pullbackSym2_4 C.Ψ S₀.g z 3 3 := C.axial_norm_pos z hz_B
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 3) (basisVec4 3) =
        pullbackSym2_4 C.Ψ S₀.g z 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, C.push_axial z hz_B, hZ0] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hΘ_c0 : (fun w : Vec4 => Θ₀ w 0) = coordCLM4 0 := rfl
  have hΘ_c1 : (fun w : Vec4 => Θ₀ w 1) = (Prod.fst ∘ θ₂) ∘ fun w : Vec4 => (w 1, w 2) := rfl
  have hΘ_c2 : (fun w : Vec4 => Θ₀ w 2) = (Prod.snd ∘ θ₂) ∘ fun w : Vec4 => (w 1, w 2) := rfl
  have hΘ_c3 : (fun w : Vec4 => Θ₀ w 3) = coordCLM4 3 := rfl
  have hΘ_d : DifferentiableAt ℝ Θ₀ y := by
    rw [differentiableAt_pi]; intro μ
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hΘ_c0]; exact (coordCLM4 0).differentiableAt
    · rw [hΘ_c1]; exact (differentiable_fst.differentiableAt.comp (y 1, y 2) (hθ₂_diff y hy)).comp y
        ((coordCLM4 1).differentiableAt.prodMk (coordCLM4 2).differentiableAt)
    · rw [hΘ_c2]; exact (differentiable_snd.differentiableAt.comp (y 1, y 2) (hθ₂_diff y hy)).comp y
        ((coordCLM4 1).differentiableAt.prodMk (coordCLM4 2).differentiableAt)
    · rw [hΘ_c3]; exact (coordCLM4 3).differentiableAt
  have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
    ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds hz_B)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_d : DifferentiableAt ℝ (C.Ψ ∘ Θ₀) y := hΨ_d.comp y hΘ_d
  have hJ_comp : jacobianMat4 (C.Ψ ∘ Θ₀) y = jacobianMat4 C.Ψ z * jacobianMat4 Θ₀ y :=
    jacobianMat4_comp hΨ_d hΘ_d
  have hJu_comp : IsUnit (jacobianMat4 (C.Ψ ∘ Θ₀) y).det := by
    rw [hJ_comp, Matrix.det_mul]; exact (C.jac_unit z hz_B).mul (hΘ_unit y hy)
  -- Columns 0 and 3 of `jacobianMat4 Θ₀ y` are `basisVec4 0` and `basisVec4 3`, and rows 0, 3 of cols 1, 2 vanish:
  have hJΘ_0 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 0) = basisVec4 0 := by
    ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  have hJΘ_3 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 3) = basisVec4 3 := by
    ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  have hJΘ_row03 : ∀ j : Fin 4, (j = 1 ∨ j = 2) →
      jacobianMat4 Θ₀ y 0 j = 0 ∧ jacobianMat4 Θ₀ y 3 j = 0 := by
    intro j hj
    rcases hj with rfl | rfl <;>
    · constructor
      · simp only [jacobianMat4, Matrix.of_apply, hΘ_c0]; unfold pderiv4
        rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
      · simp only [jacobianMat4, Matrix.of_apply, hΘ_c3]; unfold pderiv4
        rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  let h_W := pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g y
  have h_W_lor : IsLorentzianMatrix4 h_W :=
    isLorentzianMatrix4_congr (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ hx_E)) hJu_comp
  have h_W_sym : h_W.IsSymm := h_W_lor.symm
  have h_W_det : IsUnit h_W.det := isUnit_iff_ne_zero.mpr (ne_of_lt h_W_lor.det_neg)
  -- `{0, 3} ⊕ {1, 2}` block orthogonality of `h_W`:
  have h_W_pb : h_W = pullbackSym2_4 Θ₀ (pullbackSym2_4 C.Ψ S₀.g) y := by
    dsimp only [h_W, pullbackSym2_4]; rw [hJ_comp, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]; rfl
  have h_W_orth : h_W 0 1 = 0 ∧ h_W 0 2 = 0 ∧ h_W 3 1 = 0 ∧ h_W 3 2 = 0 := by
    have hblk := C.metric_block z hz_B
    have hsym_z := (C.metric_lor.lorentzian z hz_B).symm
    have h10 : pullbackSym2_4 C.Ψ S₀.g z 1 0 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 1 0 = pullbackSym2_4 C.Ψ S₀.g z 0 1 from hsym_z.apply 0 1).trans hblk.1
    have h20 : pullbackSym2_4 C.Ψ S₀.g z 2 0 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 2 0 = pullbackSym2_4 C.Ψ S₀.g z 0 2 from hsym_z.apply 0 2).trans hblk.2.1
    have h13 : pullbackSym2_4 C.Ψ S₀.g z 1 3 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 1 3 = pullbackSym2_4 C.Ψ S₀.g z 3 1 from hsym_z.apply 3 1).trans hblk.2.2.1
    have h23 : pullbackSym2_4 C.Ψ S₀.g z 2 3 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 2 3 = pullbackSym2_4 C.Ψ S₀.g z 3 2 from hsym_z.apply 3 2).trans hblk.2.2.2
    have hcol0 : ∀ a : Fin 4, jacobianMat4 Θ₀ y a 0 = (if a = 0 then 1 else 0) := by
      intro a; have h := congr_fun hJΘ_0 a
      simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero] at h
      exact h
    have hcol3 : ∀ a : Fin 4, jacobianMat4 Θ₀ y a 3 = (if a = 3 then 1 else 0) := by
      intro a; have h := congr_fun hJΘ_3 a
      simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    obtain ⟨hr01, hr31⟩ := hJΘ_row03 1 (Or.inl rfl)
    obtain ⟨hr02, hr32⟩ := hJΘ_row03 2 (Or.inr rfl)
    let H : Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 C.Ψ S₀.g z
    have hH01 : H 0 1 = 0 := hblk.1
    have hH02 : H 0 2 = 0 := hblk.2.1
    have hH31 : H 3 1 = 0 := hblk.2.2.1
    have hH32 : H 3 2 = 0 := hblk.2.2.2
    have hH10 : H 1 0 = 0 := h10
    have hH20 : H 2 0 = 0 := h20
    have hH13 : H 1 3 = 0 := h13
    have hH23 : H 2 3 = 0 := h23
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [h_W_pb]
      change ((jacobianMat4 Θ₀ y).transpose * H * jacobianMat4 Θ₀ y) _ _ = 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, hcol0, hcol3, hr01, hr31, hr02, hr32]
      try rw [hH01]
      try rw [hH02]
      try rw [hH31]
      try rw [hH32]
      try rw [hH10]
      try rw [hH20]
      try rw [hH13]
      try rw [hH23]
      ring
  -- `{0, 3}` entries of `h_W`:
  have hpush0 : (jacobianMat4 (C.Ψ ∘ Θ₀) y).mulVec (basisVec4 0) = stationaryVec4 (C.Ψ z) := by
    rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_0, C.push_stationary z hz_B]
  have hpush3 : (jacobianMat4 (C.Ψ ∘ Θ₀) y).mulVec (basisVec4 3) = A.Z (C.Ψ z) := by
    rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_3, C.push_axial z hz_B]
  obtain ⟨hX_eq, hTZ_eq, hTT_eq⟩ :=
    offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot (C.Ψ z) hx_E
      ((mem_offAxisExterior4_iff S A _).mp hx_off).2
  have hρ_val : Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
      (spacetimePoint4 0 (spatialProj4 (C.Ψ z)))) = y 1 := (hρz_inv y hy).1
  have hz_val : W_pot.z_Weyl (spatialProj4 (C.Ψ z)) = y 2 := (hρz_inv y hy).2
  have hW_val : orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
      (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) = (y 1) ^ 2 := by
    have hW_nn : 0 ≤ orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) :=
      le_of_lt (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E)).2.2 hx_off.2).2)
    rw [← Real.sq_sqrt hW_nn, hρ_val]
  dsimp only [S₀] at hρ_val hW_val
  dsimp only [] at hX_eq hTZ_eq hTT_eq
  rw [hρ_val, hz_val] at hX_eq hTZ_eq hTT_eq
  rw [hW_val] at hTT_eq
  have hh00 : h_W 0 0 = -(y 1) ^ 2 / ekErnstX G_tw.M (y 1) (y 2) +
      ekErnstX G_tw.M (y 1) (y 2) * (ekOmega G_tw.M a_KS (y 1) (y 2)) ^ 2 := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 0) (basisVec4 0)
    have hl : bilinForm4 h_W (basisVec4 0) (basisVec4 0) = h_W 0 0 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
    rw [← hl, h1, hpush0]; exact hTT_eq
  have hh03 : h_W 0 3 = ekErnstX G_tw.M (y 1) (y 2) * ekOmega G_tw.M a_KS (y 1) (y 2) := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 0) (basisVec4 3)
    have hl : bilinForm4 h_W (basisVec4 0) (basisVec4 3) = h_W 0 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, hpush0, hpush3]; exact hTZ_eq
  have hh30 : h_W 3 0 = ekErnstX G_tw.M (y 1) (y 2) * ekOmega G_tw.M a_KS (y 1) (y 2) :=
    (show h_W 3 0 = h_W 0 3 from h_W_sym.apply 0 3).trans hh03
  have hh33 : h_W 3 3 = ekErnstX G_tw.M (y 1) (y 2) := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 h_W (basisVec4 3) (basisVec4 3) = h_W 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, hpush3]; exact hX_eq
  -- `{1, 2}` entries of `h_W` from `invGradInner4_pullback_eq`:
  have hρ4_d : DifferentiableAt ℝ ρ_4 (C.Ψ z) :=
    (((contDiffOn_weylRho4 S A).contDiffAt
      ((isOpen_offAxisExterior4 S A).mem_nhds hx_off)).of_le (by simp)).differentiableAt one_ne_zero
  have hz4_d : DifferentiableAt ℝ z_4 (C.Ψ z) :=
    (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
      ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hx_E)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hGz_u : IsUnit (S₀.g (C.Ψ z)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ hx_E)).det_neg)
  have hev_c1 : (ρ_4 ∘ (C.Ψ ∘ Θ₀)) =ᶠ[nhds y] coordCLM4 1 := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw using (hρz_inv w hw).1
  have hev_c2 : (z_4 ∘ (C.Ψ ∘ Θ₀)) =ᶠ[nhds y] coordCLM4 2 := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw using (hρz_inv w hw).2
  have hp_c1 : ∀ μ : Fin 4, pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y = (if μ = 1 then 1 else 0) := by
    intro μ; rw [pderiv4_eq_of_eventuallyEq hev_c1 μ]
    unfold pderiv4; rw [(coordCLM4 1).fderiv]; fin_cases μ <;> simp [coordCLM4, basisVec4]
  have hp_c2 : ∀ μ : Fin 4, pderiv4 μ (z_4 ∘ (C.Ψ ∘ Θ₀)) y = (if μ = 2 then 1 else 0) := by
    intro μ; rw [pderiv4_eq_of_eventuallyEq hev_c2 μ]
    unfold pderiv4; rw [(coordCLM4 2).fderiv]; fin_cases μ <;> simp [coordCLM4, basisVec4]
  obtain ⟨_, hinv_z, _⟩ := localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  obtain ⟨h_orth_z, h_zz_eq, h_sl_eq⟩ := hinv_z z hz_B
  have hz12 : (z 1, z 2) = θ₂ (y 1, y 2) := by
    dsimp only [z, Θ₀]; simp only [mkVec4_one, mkVec4_two]
  rw [hz12] at h_sl_eq
  let c_inv := invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ (y 1, y 2))))
  have hc_pos : 0 < c_inv := hinv_pos y hy
  have hi11 : h_W⁻¹ 1 1 = c_inv := by
    have h1 := invGradInner4_pullback_eq hcomp_d hρ4_d hρ4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) at h1
    simp only [hp_c1, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans h_sl_eq
  have hi12 : h_W⁻¹ 1 2 = 0 := by
    have h1 := invGradInner4_pullback_eq hcomp_d hρ4_d hz4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (z_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) at h1
    simp only [hp_c1, hp_c2, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans h_orth_z
  have hi22 : h_W⁻¹ 2 2 = c_inv := by
    have h1 := invGradInner4_pullback_eq hcomp_d hz4_d hz4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (z_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (z_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) at h1
    simp only [hp_c2, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans (h_zz_eq.trans h_sl_eq)
  obtain ⟨hh11, hh12, hh21, hh22⟩ :=
    block12_entries_of_inv_diag4 h_W_sym h_W_orth h_W_det (ne_of_gt hc_pos) hi11 hi12 hi22
  have h10 : h_W 1 0 = 0 := (show h_W 1 0 = h_W 0 1 from h_W_sym.apply 0 1).trans h_W_orth.1
  have h20 : h_W 2 0 = 0 := (show h_W 2 0 = h_W 0 2 from h_W_sym.apply 0 2).trans h_W_orth.2.1
  have h13 : h_W 1 3 = 0 := (show h_W 1 3 = h_W 3 1 from h_W_sym.apply 3 1).trans h_W_orth.2.2.1
  have h23 : h_W 2 3 = 0 := (show h_W 2 3 = h_W 3 2 from h_W_sym.apply 3 2).trans h_W_orth.2.2.2
  ext i j
  change h_W i j = weylCustomFMetric4 G_tw.M a_KS F_W y i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylCustomFMetric4, Matrix.of_apply,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      hh00, hh03, hh30, hh33, hh11, hh12, hh21, hh22,
      h_W_orth.1, h_W_orth.2.1, h_W_orth.2.2.1, h_W_orth.2.2.2, h10, h20, h13, h23] <;>
    rfl
/-- Local constancy of `conformalRatio3` around every off-axis point `q₀ ∈ offAxisQ4 S A` where
`0 < conformalRatio3 S A E_col G_tw D_out W_pot q₀`. -/
lemma conformalRatio_locally_const_on_pos4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (hq₀ : q₀ ∈ offAxisQ4 S A)
    (hpos₀ : 0 < conformalRatio3 S A E_col G_tw D_out W_pot q₀) :
    ∃ V_q : Set Vec3,
      IsOpen V_q ∧ q₀ ∈ V_q ∧
      ∀ q ∈ V_q ∩ offAxisQ4 S A,
        conformalRatio3 S A E_col G_tw D_out W_pot q =
          conformalRatio3 S A E_col G_tw D_out W_pot q₀ := by
  let S₀ := S.toExterior
  let a_KS : ℝ := D_out.ε_z * W_pot.a_W
  have ha_KS : |a_KS| = G_tw.M :=
    (horizon_angular_velocity_eq_extremal4 S A E_col G_tw D_out W_pot).1
  let ρ_4 := weylRho4 S A
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq₀.1 hq₀.2
  let h := pullbackSym2_4 C.Ψ S₀.g
  let ρ_c : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p))
  let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
  let q_det : ℝ × ℝ → ℝ := fun p =>
    h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
  obtain ⟨hρc_cd, hzc_cd, _, _, _, _, _, _, hpos_props, _, _, _⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
  obtain ⟨hcomp_eq, hinv_props, hjac2_eq⟩ :=
    localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  have hmem_ball12 : ∀ {δ : ℝ} {z : Vec4}, z ∈ openBox4 δ →
      (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
    intro δ z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, Prod.fst_zero, sub_zero]; exact hz 1
    · simp only [Real.dist_eq, Prod.snd_zero, sub_zero]; exact hz 2
  have hΨ_maps_off : ∀ z ∈ openBox4 C.δ, C.Ψ z ∈ offAxisExterior4 S A := by
    intro z hz
    rw [mem_offAxisExterior4_iff]
    refine ⟨C.Ψ_maps hz, fun hZz => ?_⟩
    have hX_pos : 0 < h z 3 3 := C.axial_norm_pos z hz
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 (h z) (basisVec4 3) (basisVec4 3) = h z 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, C.push_axial z hz, hZz] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hg_off : IsSmoothLorentzianMetric4 S₀.g (offAxisExterior4 S A) :=
    ⟨isOpen_offAxisExterior4 S A,
     fun a b => (S₀.vacuum.smooth a b).mono fun _ hx => S₀.Q_sub_Ω₃ hx.1,
     fun x hx => S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx.1)⟩
  have hinv_cd_off : ContDiffOn ℝ (⊤ : ℕ∞) (invGradInner4 S₀.g ρ_4 ρ_4) (offAxisExterior4 S A) :=
    contDiffOn_invGradInner4 hg_off (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
  have hinv_Ψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z))
      (openBox4 C.δ) := hinv_cd_off.comp C.Ψ_smooth hΨ_maps_off
  -- Positivity at `0`:
  have h0_B : (0 : Vec4) ∈ openBox4 C.δ := zero_mem_openBox4_chart C.δ_pos
  have hinv0_pos : 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ 0) := by
    rw [C.Ψ_zero]
    unfold conformalRatio3 at hpos₀
    have hρ0_pos : 0 < ρ_4 (spacetimePoint4 0 q₀) := by
      have h1 := (hcomp_eq 0 h0_B).1
      simp only [Function.comp_apply, C.Ψ_zero] at h1
      dsimp only [ρ_4]
      rw [h1]
      exact (hpos_props (0, 0) (Metric.mem_ball_self C.δ_pos)).1
    have hFEK0 : 0 < ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q₀)) (W_pot.z_Weyl q₀) :=
      ekConformalF_pos G_tw.M_pos hρ0_pos (W_pot.z_Weyl q₀)
    exact (mul_pos_iff_of_pos_left hFEK0).mp hpos₀
  -- Shrink `openBox4 C.δ` to `openBox4 δ₁` on which `invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) > 0`:
  have hpos_open : IsOpen {z ∈ openBox4 C.δ | 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z)} :=
    hinv_Ψ_cd.continuousOn.isOpen_inter_preimage (isOpen_openBox4_chart C.δ) isOpen_Ioi
  obtain ⟨r_pos0, hr_pos0, hr_ball_sub⟩ :=
    Metric.isOpen_iff.mp hpos_open 0 ⟨h0_B, hinv0_pos⟩
  let δ₁ : ℝ := min (C.δ / 2) (r_pos0 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [C.δ_pos]) (by linarith [hr_pos0])
  have hδ₁_le : δ₁ ≤ C.δ := le_trans (min_le_left _ _) (by linarith [C.δ_pos])
  have hB₁_sub : openBox4 δ₁ ⊆ openBox4 C.δ := fun z hz μ => lt_of_lt_of_le (hz μ) hδ₁_le
  have hB₁_inv_pos : ∀ z ∈ openBox4 δ₁, 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : Vec4) r_pos0 := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos0]
      intro μ
      simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
      exact lt_of_lt_of_le (hz μ) (le_trans (min_le_right _ _) (by linarith [hr_pos0]))
    exact (hr_ball_sub hz_ball).2
  -- Local Weyl coordinate map `F_Weyl z := (z 0, ρ_c (z 1, z 2), z_c (z 1, z 2), z 3)` on `openBox4 δ₁`:
  let F_Weyl : Vec4 → Vec4 := fun z => mkVec4 (z 0) (ρ_c (z 1, z 2)) (z_c (z 1, z 2)) (z 3)
  have hρc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) ρ_c (Metric.ball 0 C.δ) := hρc_cd
  have hzc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) z_c (Metric.ball 0 C.δ) := hzc_cd
  have hFW_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_Weyl (openBox4 δ₁) := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) (openBox4 δ₁) :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hm12 : MapsTo (fun z : Vec4 => (z 1, z 2)) (openBox4 δ₁) (Metric.ball 0 C.δ) :=
      fun z hz => hmem_ball12 (hB₁_sub hz)
    fin_cases μ
    · exact contDiffOn_coord4 0 _
    · exact hρc_cd'.comp hp12 hm12
    · exact hzc_cd'.comp hp12 hm12
    · exact contDiffOn_coord4 3 _
  have hFW_unit : ∀ z ∈ openBox4 δ₁, IsUnit (jacobianMat4 F_Weyl z).det := by
    intro z hz
    let p := (z 1, z 2)
    have hp : p ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 (hB₁_sub hz)
    have hρ_d : DifferentiableAt ℝ ρ_c p :=
      ((hρc_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hz_d : DifferentiableAt ℝ z_c p :=
      ((hzc_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    obtain ⟨hρ0, hρ1, hρ2, hρ3⟩ := pderiv4_lift12 hρ_d
    obtain ⟨hz0, hz1, hz2, hz3⟩ := pderiv4_lift12 hz_d
    have hFW_c0 : (fun w : Vec4 => F_Weyl w 0) = coordCLM4 0 := rfl
    have hFW_c3 : (fun w : Vec4 => F_Weyl w 3) = coordCLM4 3 := rfl
    have h0_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 0 j = (if j = 0 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c0]; unfold pderiv4
      rw [(coordCLM4 0).fderiv]; fin_cases j <;> simp [coordCLM4, basisVec4]
    have h3_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 3 j = (if j = 3 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c3]; unfold pderiv4
      rw [(coordCLM4 3).fderiv]; fin_cases j <;> simp [coordCLM4, basisVec4]
    have h1_row : jacobianMat4 F_Weyl z 1 0 = 0 ∧
        jacobianMat4 F_Weyl z 1 1 = pderiv2_0 ρ_c p ∧
        jacobianMat4 F_Weyl z 1 2 = pderiv2_1 ρ_c p ∧
        jacobianMat4 F_Weyl z 1 3 = 0 := by
      simp only [jacobianMat4, Matrix.of_apply]; exact ⟨hρ0, hρ1, hρ2, hρ3⟩
    have h2_row : jacobianMat4 F_Weyl z 2 0 = 0 ∧
        jacobianMat4 F_Weyl z 2 1 = pderiv2_0 z_c p ∧
        jacobianMat4 F_Weyl z 2 2 = pderiv2_1 z_c p ∧
        jacobianMat4 F_Weyl z 2 3 = 0 := by
      simp only [jacobianMat4, Matrix.of_apply]; exact ⟨hz0, hz1, hz2, hz3⟩
    have hdet_eq : (jacobianMat4 F_Weyl z).det =
        pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p := by
      rw [det_fin4_eq4]
      simp only [h0_row, h3_row, h1_row.1, h1_row.2.1, h1_row.2.2.1, h1_row.2.2.2,
        h2_row.1, h2_row.2.1, h2_row.2.2.1, h2_row.2.2.2,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [isUnit_iff_ne_zero, hdet_eq, hjac2_eq p hp]
    have hε_ne : -(D_out.ε_z * C.ε_jac) ≠ 0 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rcases C.ε_jac_cases with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have hsq_ne : Real.sqrt (q_det p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos_props p hp).2.2.1)
    have hinv_sl_pos : 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p)) :=
      hB₁_inv_pos _ (slice12_mem_openBox4 hδ₁_pos (hmem_ball12 hz))
    exact mul_ne_zero (mul_ne_zero hε_ne hsq_ne) (ne_of_gt hinv_sl_pos)
  obtain ⟨U', V', G, hU'_open, h0_U', hU'_sub, hV'_open, hFW0_V', hG_cd, _, hG_maps, hGF, hFG⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart δ₁) hFW_cd hFW_unit
      (zero_mem_openBox4_chart hδ₁_pos)
  let ρ₀ : ℝ := ρ_c 0
  let z₀ : ℝ := z_c 0
  have hρ₀_pos : 0 < ρ₀ := (hpos_props 0 (Metric.mem_ball_self C.δ_pos)).1
  have hFW0_eq : F_Weyl 0 = mkVec4 0 ρ₀ z₀ 0 := by
    ext μ; fin_cases μ <;> rfl
  rw [hFW0_eq] at hFW0_V'
  let emb₂ : ℝ × ℝ → Vec4 := fun p => mkVec4 0 p.1 p.2 0
  have hemb₂_cd : ContDiff ℝ (⊤ : ℕ∞) emb₂ := by
    rw [contDiff_pi]; intro μ; fin_cases μ
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ :=
    Metric.isOpen_iff.mp (hV'_open.preimage hemb₂_cd.continuous) (ρ₀, z₀) hFW0_V'
  let ε_W : ℝ := min (ρ₀ / 2) (r_V / 2)
  have hε_W_pos : 0 < ε_W := lt_min (by linarith) (by linarith)
  let B₂ : Set (ℝ × ℝ) := Metric.ball (ρ₀, z₀) ε_W
  have hB₂_open : IsOpen B₂ := Metric.isOpen_ball
  have hB₂_half : B₂ ⊆ weylHalfPlane := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have h1 : |p.1 - ρ₀| < ρ₀ / 2 :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hp.1) (min_le_left _ _)
    change 0 < p.1
    linarith [(abs_lt.mp h1).1]
  have hemb₂_maps : MapsTo emb₂ B₂ V' := by
    intro p hp
    apply hr_V_sub
    rw [Metric.mem_ball] at hp ⊢
    exact lt_of_lt_of_le hp (le_trans (min_le_right _ _) (by linarith))
  let θ₂ : ℝ × ℝ → ℝ × ℝ := fun p => ((G (emb₂ p)) 1, (G (emb₂ p)) 2)
  have hθ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ₂ B₂ := by
    have hG_emb : ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ emb₂) B₂ :=
      hG_cd.comp hemb₂_cd.contDiffOn hemb₂_maps
    exact ((contDiff_coord4 1).comp_contDiffOn hG_emb).prodMk
      ((contDiff_coord4 2).comp_contDiffOn hG_emb)
  have hθ₂_box : ∀ p ∈ B₂, |(θ₂ p).1| < δ₁ ∧ |(θ₂ p).2| < δ₁ := by
    intro p hp
    have hG_B₁ : G (emb₂ p) ∈ openBox4 δ₁ := hU'_sub (hG_maps (hemb₂_maps hp))
    exact ⟨hG_B₁ 1, hG_B₁ 2⟩
  have hθ₂_sl_B₁ : ∀ p ∈ B₂, slice12 (θ₂ p) ∈ openBox4 δ₁ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hθ₂_box p hp
    apply slice12_mem_openBox4 hδ₁_pos
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, Prod.fst_zero, sub_zero] using h1,
           by simpa only [Real.dist_eq, Prod.snd_zero, sub_zero] using h2⟩
  have hθ₂_inv_ρz : ∀ p ∈ B₂, ρ_c (θ₂ p) = p.1 ∧ z_c (θ₂ p) = p.2 := by
    intro p hp
    have h1 := hFG (emb₂ p) (hemb₂_maps hp)
    exact ⟨by simpa only [F_Weyl, emb₂, mkVec4_one] using congr_fun h1 1,
           by simpa only [F_Weyl, emb₂, mkVec4_two] using congr_fun h1 2⟩
  let U_W : Set Vec4 :=
    {y : Vec4 | |y 0| < δ₁} ∩ ({y : Vec4 | (y 1, y 2) ∈ B₂} ∩ {y : Vec4 | |y 3| < δ₁})
  have hUW_open : IsOpen U_W :=
    (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))).inter
      ((hB₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))).inter
        (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 3))))
  have hUW_half : U_W ⊆ weylHalfSpace4 := fun y hy => hB₂_half hy.2.1
  let Θ₀ : Vec4 → Vec4 := fun y => mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3)
  have hΘ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Θ₀ U_W := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (y 1, y 2)) U_W :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hθ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => θ₂ (y 1, y 2)) U_W :=
      hθ₂_cd.comp hp12 fun _ hy => hy.2.1
    fin_cases μ
    · exact contDiffOn_coord4 0 _
    · exact contDiff_fst.comp_contDiffOn hθ_comp
    · exact contDiff_snd.comp_contDiffOn hθ_comp
    · exact contDiffOn_coord4 3 _
  have hΘ₀_maps_B₁ : MapsTo Θ₀ U_W (openBox4 δ₁) := by
    intro y hy μ
    obtain ⟨h1, h2⟩ := hθ₂_box (y 1, y 2) hy.2.1
    fin_cases μ <;> dsimp only [Θ₀] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [mkVec4_zero]; exact hy.1
    · rw [mkVec4_one]; exact h1
    · rw [mkVec4_two]; exact h2
    · rw [mkVec4_three]; exact hy.2.2
  have hFW_Θ₀ : ∀ y ∈ U_W, F_Weyl (Θ₀ y) = y := by
    intro y hy
    obtain ⟨hρ_p, hz_p⟩ := hθ₂_inv_ρz (y 1, y 2) hy.2.1
    ext μ; fin_cases μ
    · rfl
    · simp only [F_Weyl, Θ₀, mkVec4_one, mkVec4_two]; exact hρ_p
    · simp only [F_Weyl, Θ₀, mkVec4_one, mkVec4_two]; exact hz_p
    · rfl
  have hΘ₀_unit : ∀ y ∈ U_W, IsUnit (jacobianMat4 Θ₀ y).det := by
    intro y hy
    have hΘ_d : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_d : DifferentiableAt ℝ F_Weyl (Θ₀ y) :=
      ((hFW_cd.contDiffAt ((isOpen_openBox4_chart δ₁).mem_nhds (hΘ₀_maps_B₁ hy))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev : (F_Weyl ∘ Θ₀) =ᶠ[nhds y] id := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw using hFW_Θ₀ w hw
    have hJ_id : jacobianMat4 (F_Weyl ∘ Θ₀) y = 1 := by
      ext i j; simp only [jacobianMat4, Matrix.of_apply, Matrix.one_apply]
      have hev_i : (fun z => (F_Weyl ∘ Θ₀) z i) =ᶠ[nhds y] coordCLM4 i :=
        hev.fun_comp (coordCLM4 i)
      rw [pderiv4_eq_of_eventuallyEq hev_i j]
      unfold pderiv4; rw [(coordCLM4 i).fderiv]; fin_cases i <;> fin_cases j <;>
        simp [coordCLM4, basisVec4]
    have hdet1 : (jacobianMat4 F_Weyl (Θ₀ y)).det * (jacobianMat4 Θ₀ y).det = 1 := by
      rw [← Matrix.det_mul, ← jacobianMat4_comp hFW_d hΘ_d, hJ_id, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero))
  have hρz_Θ₀ : ∀ y ∈ U_W,
      ρ_4 (C.Ψ (Θ₀ y)) = y 1 ∧ z_4 (C.Ψ (Θ₀ y)) = y 2 := by
    intro y hy
    obtain ⟨hc1, hc2⟩ := hcomp_eq (Θ₀ y) (hB₁_sub (hΘ₀_maps_B₁ hy))
    obtain ⟨hρ_p, hz_p⟩ := hθ₂_inv_ρz (y 1, y 2) hy.2.1
    simp only [Function.comp_apply, Θ₀, mkVec4_one, mkVec4_two] at hc1 hc2
    exact ⟨hc1.trans hρ_p, hc2.trans hz_p⟩
  let F_W : ℝ × ℝ → ℝ := fun p => 1 / invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))
  have hFW_pos : ∀ p ∈ B₂, 0 < F_W p := fun p hp =>
    div_pos zero_lt_one (hB₁_inv_pos _ (hθ₂_sl_B₁ p hp))
  have hFW_2_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_W B₂ := by
    have hsl_θ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => slice12 (θ₂ p)) B₂ :=
      contDiff_slice12.comp_contDiffOn hθ₂_cd
    have hden_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))) B₂ :=
      hinv_Ψ_cd.comp hsl_θ fun p hp => hB₁_sub (hθ₂_sl_B₁ p hp)
    exact (contDiffOn_const (c := (1 : ℝ))).div hden_cd fun p hp =>
      ne_of_gt (hB₁_inv_pos _ (hθ₂_sl_B₁ p hp))
  have hpb_eq := pullback_localWeylChart_eq_weylCustomFMetric4 S A E_col G_tw D_out W_pot C
    hUW_open hUW_half
    (fun y hy => ((hθ₂_cd.contDiffAt (hB₂_open.mem_nhds hy.2.1)).of_le (by simp)).differentiableAt
      one_ne_zero)
    (fun y hy => hB₁_sub (hΘ₀_maps_B₁ hy))
    hΘ₀_unit hρz_Θ₀ (fun y hy => hB₁_inv_pos _ (hθ₂_sl_B₁ _ hy.2.1))
  -- Vacuum pullback on `U_W`:
  have hΨΘ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (C.Ψ ∘ Θ₀) U_W :=
    C.Ψ_smooth.comp hΘ₀_cd fun y hy => hB₁_sub (hΘ₀_maps_B₁ hy)
  have hΨΘ_maps : MapsTo (C.Ψ ∘ Θ₀) U_W (stationaryCylinder4 S₀.Ω₃) :=
    fun y hy => S₀.Q_sub_Ω₃ (C.Ψ_maps (hB₁_sub (hΘ₀_maps_B₁ hy)))
  have hΨΘ_unit : ∀ y ∈ U_W, IsUnit (jacobianMat4 (C.Ψ ∘ Θ₀) y).det := by
    intro y hy
    have hΘ_d : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ C.Ψ (Θ₀ y) :=
      ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds
        (hB₁_sub (hΘ₀_maps_B₁ hy)))).of_le (by simp)).differentiableAt one_ne_zero
    rw [jacobianMat4_comp hΨ_d hΘ_d, Matrix.det_mul]
    exact (C.jac_unit _ (hB₁_sub (hΘ₀_maps_B₁ hy))).mul (hΘ₀_unit y hy)
  have hvac_pb : SatisfiesEinsteinVacuum4 (pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g) U_W :=
    satisfiesEinsteinVacuum4_pullback_immersion4 hUW_open
      (isOpen_stationaryCylinder4 S₀.isOpen_Ω₃) hΨΘ_maps hΨΘ_cd hΨΘ_unit S₀.vacuum
  have hric_FW : ∀ y ∈ U_W, ∀ μ ν : Fin 4,
      ricci4 (weylCustomFMetric4 G_tw.M a_KS F_W) y μ ν = 0 := by
    intro y hy μ ν
    rw [← ricci4_congr_open4 hUW_open hpb_eq hy μ ν]
    exact hvac_pb.ricci_zero y hy μ ν
  have hvac_EK := satisfiesEinsteinVacuum4_ekWeylMetric4 G_tw.M_pos ha_KS
  -- Deduce `F_EK / F_W` is constant on `B₂`:
  let F_EK : ℝ × ℝ → ℝ := fun p => ekConformalF G_tw.M p.1 p.2
  have hFEK_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_EK B₂ := (contDiffOn_ekConformalF G_tw.M_pos).mono hB₂_half
  let Ratio₂ : ℝ × ℝ → ℝ := fun p => F_EK p / F_W p
  have hRatio_diff : DifferentiableOn ℝ Ratio₂ B₂ :=
    ((hFEK_cd.div hFW_2_cd fun p hp => ne_of_gt (hFW_pos p hp)).of_le
      (by simp)).differentiableOn one_ne_zero
  have hRatio_fderiv0 : ∀ p ∈ B₂, fderivWithin ℝ Ratio₂ B₂ p = 0 := by
    intro p hp
    rw [fderivWithin_eq_fderiv (hB₂_open.uniqueDiffWithinAt hp)
      (hRatio_diff.differentiableAt (hB₂_open.mem_nhds hp))]
    let y : Vec4 := mkVec4 0 p.1 p.2 0
    have hy_UW : y ∈ U_W := ⟨by simp [y, hδ₁_pos], hp, by simp [y, hδ₁_pos]⟩
    have hy_half : y ∈ weylHalfSpace4 := hUW_half hy_UW
    have hρp_ne : y 1 ≠ 0 := ne_of_gt hy_half
    have htwo_ρ_ne : 2 * y 1 ≠ 0 := mul_ne_zero two_ne_zero hρp_ne
    obtain ⟨hdiff_11_22, hdiff_12⟩ :=
      weylCustomF_ricci_diff4 G_tw.M_pos a_KS hB₂_open hB₂_half hFW_2_cd hFW_pos (y := y) hp
    dsimp only [] at hdiff_11_22 hdiff_12
    rw [hric_FW y hy_UW 1 1, hric_FW y hy_UW 2 2,
        hvac_EK.ricci_zero y hy_half 1 1, hvac_EK.ricci_zero y hy_half 2 2] at hdiff_11_22
    rw [hric_FW y hy_UW 1 2, hvac_EK.ricci_zero y hy_half 1 2] at hdiff_12
    simp only [sub_zero] at hdiff_11_22 hdiff_12
    have hy12 : (y 1, y 2) = p := by rcases p with ⟨p1, p2⟩; rfl
    rw [hy12] at hdiff_11_22 hdiff_12
    have hlog0 : pderiv2_0 F_W p / F_W p - pderiv2_0 F_EK p / F_EK p = 0 :=
      (mul_eq_zero.mp hdiff_11_22.symm).resolve_left (one_div_ne_zero hρp_ne)
    have hlog1 : pderiv2_1 F_W p / F_W p - pderiv2_1 F_EK p / F_EK p = 0 :=
      (mul_eq_zero.mp hdiff_12.symm).resolve_left (one_div_ne_zero htwo_ρ_ne)
    have hFEK_d : DifferentiableAt ℝ F_EK p :=
      ((hFEK_cd.contDiffAt (hB₂_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_d : DifferentiableAt ℝ F_W p :=
      ((hFW_2_cd.contDiffAt (hB₂_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_ne : F_W p ≠ 0 := ne_of_gt (hFW_pos p hp)
    have hFEK_ne : F_EK p ≠ 0 := ne_of_gt (ekConformalF_pos G_tw.M_pos (hB₂_half hp) p.2)
    have hRatio_dir : ∀ w : ℝ × ℝ,
        fderiv ℝ Ratio₂ p w =
          (fderiv ℝ F_EK p w * F_W p - F_EK p * fderiv ℝ F_W p w) / (F_W p) ^ 2 := by
      intro w
      let γ : ℝ → ℝ × ℝ := fun t => p + t • w
      have hγ0 : γ 0 = p := by simp [γ]
      have hd_γ : HasDerivAt γ w 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
        simp only [one_smul] at h1
        exact h1
      have hR_d : DifferentiableAt ℝ Ratio₂ p :=
        hRatio_diff.differentiableAt (hB₂_open.mem_nhds hp)
      have hd_R : HasDerivAt (fun t => Ratio₂ (γ t)) (fderiv ℝ Ratio₂ p w) 0 := by
        have h1 : HasFDerivAt Ratio₂ (fderiv ℝ Ratio₂ p) (γ 0) := hγ0 ▸ hR_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_EK : HasDerivAt (fun t => F_EK (γ t)) (fderiv ℝ F_EK p w) 0 := by
        have h1 : HasFDerivAt F_EK (fderiv ℝ F_EK p) (γ 0) := hγ0 ▸ hFEK_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_FW : HasDerivAt (fun t => F_W (γ t)) (fderiv ℝ F_W p w) 0 := by
        have h1 : HasFDerivAt F_W (fderiv ℝ F_W p) (γ 0) := hγ0 ▸ hFW_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_div := hd_EK.div hd_FW (by rw [hγ0]; exact hFW_ne)
      rw [hγ0] at hd_div
      exact hd_R.unique hd_div
    have hp0_R : fderiv ℝ Ratio₂ p (1, 0) = 0 := by
      rw [hRatio_dir (1, 0)]
      change (pderiv2_0 F_EK p * F_W p - F_EK p * pderiv2_0 F_W p) / (F_W p) ^ 2 = 0
      field_simp [hFW_ne, hFEK_ne] at hlog0 ⊢
      linarith [hlog0]
    have hp1_R : fderiv ℝ Ratio₂ p (0, 1) = 0 := by
      rw [hRatio_dir (0, 1)]
      change (pderiv2_1 F_EK p * F_W p - F_EK p * pderiv2_1 F_W p) / (F_W p) ^ 2 = 0
      field_simp [hFW_ne, hFEK_ne] at hlog1 ⊢
      linarith [hlog1]
    apply ContinuousLinearMap.ext
    intro w
    have huv : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      rcases w with ⟨u, v⟩; ext <;> simp
    rw [huv, map_add, map_smul, map_smul, hp0_R, hp1_R]
    simp
  have hRatio_const : ∀ p ∈ B₂, Ratio₂ p = Ratio₂ (ρ₀, z₀) := fun p hp =>
    (convex_ball (ρ₀, z₀) ε_W).is_const_of_fderivWithin_eq_zero hRatio_diff hRatio_fderiv0
      hp (Metric.mem_ball_self hε_W_pos)
  -- Pull back constancy to an open 3D neighborhood `V_q` of `q₀`:
  have hsl0_in : (0 : ℝ × ℝ) ∈ {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ |
      slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} :=
    ⟨Metric.mem_ball_self C.δ_pos, by rw [slice12_zero]; exact h0_U',
     Metric.mem_ball_self hε_W_pos⟩
  have hsl_open : IsOpen {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ |
      slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} := by
    have h1 : IsOpen (slice12 ⁻¹' U') := hU'_open.preimage contDiff_slice12.continuous
    have h2 : IsOpen {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | (ρ_c q2, z_c q2) ∈ B₂} :=
      (hρc_cd'.continuousOn.prodMk hzc_cd'.continuousOn).isOpen_inter_preimage
        Metric.isOpen_ball hB₂_open
    have heq : {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} =
        {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | (ρ_c q2, z_c q2) ∈ B₂} ∩ slice12 ⁻¹' U' := by
      ext q2
      exact ⟨fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hc⟩, hb⟩, fun ⟨⟨ha, hc⟩, hb⟩ => ⟨ha, hb, hc⟩⟩
    rw [heq]; exact h2.inter h1
  obtain ⟨r_sl, hr_sl_pos, hr_sl_sub⟩ := Metric.isOpen_iff.mp hsl_open 0 hsl0_in
  let r_b : ℝ := min δ₁ (r_sl / 2)
  have hr_b_pos : 0 < r_b := lt_min hδ₁_pos (by linarith)
  have hr_b_le_C : r_b ≤ C.δ := le_trans (min_le_left _ _) hδ₁_le
  have hrb_sub_C : openBox4 r_b ⊆ openBox4 C.δ := fun z hz μ => lt_of_lt_of_le (hz μ) hr_b_le_C
  obtain ⟨U'_Ψ, V'_Ψ, G_Ψ, _, _, hU'Ψ_sub, hV'Ψ_open, hx₀_V'Ψ, _, _, hGΨ_maps, _, hFG_Ψ⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart r_b) (C.Ψ_smooth.mono hrb_sub_C)
      (fun z hz => C.jac_unit z (hrb_sub_C hz)) (zero_mem_openBox4_chart hr_b_pos)
  rw [C.Ψ_zero] at hx₀_V'Ψ
  let V_q : Set Vec3 := (spacetimePoint4 0) ⁻¹' V'_Ψ
  have hVq_open : IsOpen V_q := hV'Ψ_open.preimage contDiff_spacetimePoint4_zero.continuous
  have hq₀_Vq : q₀ ∈ V_q := hx₀_V'Ψ
  have hRatio_slice : ∀ q2 ∈ Metric.ball (0 : ℝ × ℝ) r_b,
      Ratio₂ (ρ_c q2, z_c q2) =
        ekConformalF G_tw.M (ρ_c q2) (z_c q2) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := by
    intro q2 hq2
    have hq2_rsl : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_sl :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq2
    obtain ⟨_, hsl_U', _⟩ := hr_sl_sub hq2_rsl
    have hθ_id : θ₂ (ρ_c q2, z_c q2) = q2 := by
      have hFW_sl : F_Weyl (slice12 q2) = emb₂ (ρ_c q2, z_c q2) := by
        ext μ; fin_cases μ <;> rfl
      have hG_sl : G (emb₂ (ρ_c q2, z_c q2)) = slice12 q2 := by
        rw [← hFW_sl]; exact hGF (slice12 q2) hsl_U'
      dsimp only [θ₂]; rw [hG_sl]; rcases q2 with ⟨a, b⟩; rfl
    dsimp only [Ratio₂, F_EK, F_W]
    rw [hθ_id, div_div_eq_mul_div, div_one]
  have hRatio_0 : Ratio₂ (ρ₀, z₀) = conformalRatio3 S A E_col G_tw D_out W_pot q₀ := by
    have h0_rb : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) r_b := Metric.mem_ball_self hr_b_pos
    change Ratio₂ (ρ_c 0, z_c 0) = _
    rw [hRatio_slice 0 h0_rb]
    have h0_eq : C.Ψ (slice12 0) = spacetimePoint4 0 q₀ := by rw [slice12_zero, C.Ψ_zero]
    obtain ⟨hc1_0, hc2_0⟩ := hcomp_eq 0 h0_B
    simp only [Function.comp_apply, C.Ψ_zero] at hc1_0 hc2_0
    have hc1_0' : ρ_4 (spacetimePoint4 0 q₀) = ρ_c 0 := hc1_0
    unfold conformalRatio3
    dsimp only [z_c]
    rw [h0_eq, spatialProj4_spacetimePoint4]
    dsimp only [ρ_4, S₀] at hc1_0' ⊢
    rw [hc1_0']
  refine ⟨V_q, hVq_open, hq₀_Vq, fun q ⟨hq_Vq, _⟩ => ?_⟩
  let z := G_Ψ (spacetimePoint4 0 q)
  have hz_rb : z ∈ openBox4 r_b := hU'Ψ_sub (hGΨ_maps hq_Vq)
  have hz_C : z ∈ openBox4 C.δ := hrb_sub_C hz_rb
  have hΨz : C.Ψ z = spacetimePoint4 0 q := hFG_Ψ _ hq_Vq
  let q2 := (z 1, z 2)
  have hq2_rb : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_b := hmem_ball12 hz_rb
  have hq2_rsl : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_sl :=
    Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq2_rb
  have hp_B₂ : (ρ_c q2, z_c q2) ∈ B₂ := (hr_sl_sub hq2_rsl).2.2
  obtain ⟨hc1_z, hc2_z⟩ := hcomp_eq z hz_C
  have hinv_z := (hinv_props z hz_C).2.2
  simp only [Function.comp_apply, hΨz] at hc1_z hc2_z
  rw [hΨz] at hinv_z
  have hc1_z' : ρ_4 (spacetimePoint4 0 q) = ρ_c q2 := hc1_z
  have hinv_z' : invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q) =
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := hinv_z
  have hzb_eq : W_pot.z_Weyl q = z_c q2 := by
    have h1 : z_4 (spacetimePoint4 0 q) = W_pot.z_Weyl q := by
      unfold z_4 weylZ4; rw [spatialProj4_spacetimePoint4]
    exact h1.symm.trans hc2_z
  calc conformalRatio3 S A E_col G_tw D_out W_pot q
      = ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q)) (W_pot.z_Weyl q) *
          invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q) := rfl
    _ = ekConformalF G_tw.M (ρ_c q2) (z_c q2) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := by
          rw [hc1_z', hzb_eq, hinv_z']
    _ = Ratio₂ (ρ_c q2, z_c q2) := (hRatio_slice q2 hq2_rb).symm
    _ = Ratio₂ (ρ₀, z₀) := hRatio_const _ hp_B₂
    _ = conformalRatio3 S A E_col G_tw D_out W_pot q₀ := hRatio_0
/-! ### 4d. Symmetry-axis calibration (`Φ_conf → 1`) & global conformal determination (`Φ_conf ≡ 1`) -/

private lemma ekXFactorW_zero_one_eq_ekConformalF {M : ℝ} (hM : 0 < M) :
    ekXFactorW M 0 1 = ekConformalF M 0 1 := by
  unfold ekXFactorW ekConformalF ekSig2W ekPolarSig2 ekWeylRW ekWeylR0
  have hr1 : Real.sqrt (0 + (1 : ℝ) ^ 2) = 1 := by norm_num
  have hr1' : Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
  dsimp only []
  rw [hr1, hr1']
  have hden_pos : 0 < (1 : ℝ) ^ 2 * (M + 1) ^ 2 + M ^ 2 * 1 ^ 2 := by positivity
  have hden_ne : (1 : ℝ) ^ 2 * (M + 1) ^ 2 + M ^ 2 * 1 ^ 2 ≠ 0 := ne_of_gt hden_pos
  field_simp [hden_ne]
  ring

private lemma invGradInner4_sqrt_eq
    {Ω : Set Vec4} (hΩ : IsOpen Ω) (g : Sym2Field4) {W_fn : Vec4 → ℝ}
    (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn Ω)
    {x : Vec4} (hx : x ∈ Ω) (hW_pos : 0 < W_fn x) :
    invGradInner4 g (fun y => Real.sqrt (W_fn y)) (fun y => Real.sqrt (W_fn y)) x =
      invGradInner4 g W_fn W_fn x / (4 * W_fn x) := by
  have hWx_d : DifferentiableAt ℝ W_fn x :=
    ((hW_cd.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hsq_ne : Real.sqrt (W_fn x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW_pos)
  have hW_ne : W_fn x ≠ 0 := ne_of_gt hW_pos
  have hsq_sq : (Real.sqrt (W_fn x)) ^ 2 = W_fn x := Real.sq_sqrt (le_of_lt hW_pos)
  have hp_sq : ∀ μ : Fin 4,
      pderiv4 μ (fun y => Real.sqrt (W_fn y)) x =
        pderiv4 μ W_fn x / (2 * Real.sqrt (W_fn x)) := by
    intro μ
    have hhd : HasFDerivAt (fun y => Real.sqrt (W_fn y))
        (((1 / (2 * Real.sqrt (W_fn x))) : ℝ) • fderiv ℝ W_fn x) x :=
      (Real.hasDerivAt_sqrt hW_ne).comp_hasFDerivAt x hWx_d.hasFDerivAt
    unfold pderiv4
    rw [hhd.fderiv, _root_.smul_apply, smul_eq_mul]
    ring
  unfold invGradInner4
  simp only [hp_sq]
  have hdiv_sum :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ μ ν * (pderiv4 μ W_fn x / (2 * Real.sqrt (W_fn x))) *
          (pderiv4 ν W_fn x / (2 * Real.sqrt (W_fn x)))) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ μ ν * pderiv4 μ W_fn x * pderiv4 ν W_fn x) /
        (4 * (Real.sqrt (W_fn x)) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp [hsq_ne]; ring
  rw [hdiv_sum, hsq_sq]

/-- The transverse metric limit and the cylindrical isometry use the same
positive Hadamard factor of the orbit area in a Bochner chart. -/
lemma exists_axis_orbit_area_factorization4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q_ax : Vec3} (hq_ax_Q : q_ax ∈ S.toExterior.Q)
    (hZ_ax : A.Z (spacetimePoint4 0 q_ax) = 0)
    (C_ax : StationaryRot23BochnerChart4 S A E_col q_ax) :
    let S₀ := S.toExterior
    let W_4 : Vec4 → ℝ := fun x =>
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
    let W_ch := W_4 ∘ C_ax.Φ_chart
    ∃ (δ : ℝ) (Ψ Ω : Vec4 → ℝ),
      0 < δ ∧ δ ≤ C_ax.δ ∧ rot23Box4 δ ⊆ rot23Box4 C_ax.δ ∧
      MapsTo C_ax.Φ_chart (rot23Box4 δ) S₀.exteriorDomain ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W_4 S₀.exteriorDomain ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W_ch (rot23Box4 δ) ∧
      (∀ x ∈ stationaryCylinder4 E_col.W_ext,
        E_col.Z_ext (spacetimePoint4 0 (spatialProj4 x)) = E_col.Z_ext x) ∧
      (∀ z ∈ rot23Box4 δ, z 2 = 0 → z 3 = 0 → W_ch z = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ (rot23Box4 δ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ω (rot23Box4 δ) ∧
      (∀ z ∈ rot23Box4 δ, pderiv4 2 W_ch z = 2 * z 2 * Ψ z ∧
        pderiv4 3 W_ch z = 2 * z 3 * Ψ z ∧ W_ch z = ((z 2)^2 + (z 3)^2) * Ω z) ∧
      Ψ 0 = Ω 0 ∧ 0 < Ω 0 := by
  intro S₀ W_4 W_ch
  have hZext_ax : E_col.Z_ext (spacetimePoint4 0 q_ax) = 0 :=
    (E_col.agrees_Z_on_Q _
      ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q)).trans hZ_ax
  -- Shrink `rot23Box4 C_ax.δ` to `rot23Box4 δ₀` mapped into `S₀.exteriorDomain`:
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hB₀_sub, hΦ_maps_E⟩ :=
    C_ax.exists_box_mapsTo (isOpen_stationaryCylinder4 S₀.isOpen_Q)
      ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q)
  let Uext := stationaryCylinder4 E_col.W_ext
  let W_4_ext : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 (spatialProj4 x))
  have hW4_eq_ext : ∀ x ∈ S₀.exteriorDomain, W_4 x = W_4_ext x := by
    intro x hx
    have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
    dsimp only [W_4, W_4_ext]; unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [E_col.agrees_Z_on_Q _ hx0]
  have hW4_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_4 S₀.exteriorDomain := by
    have hsp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
      contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
    have hmaps0 : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
        S₀.exteriorDomain S₀.exteriorDomain :=
      fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
    have hmapsΩ : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
        S₀.exteriorDomain (stationaryCylinder4 S₀.Ω₃) :=
      fun _ hx => S₀.Q_sub_Ω₃ (hmaps0 hx)
    have hZ0 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => A.Z (spacetimePoint4 0 (spatialProj4 x))) S₀.exteriorDomain :=
      (contDiffOn_pi.mpr A.periodic_flow.killing.smooth).comp hsp0.contDiffOn hmaps0
    have hg0 : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b) S₀.exteriorDomain :=
      fun a b => (S₀.vacuum.smooth a b).comp hsp0.contDiffOn hmapsΩ
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) S₀.exteriorDomain := by
      unfold bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          (contDiffOn_const (c := stationaryVec4 0 ν))
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((ContinuousLinearMap.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0).mul
          (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  have hWch_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_ch (rot23Box4 δ₀) :=
    hW4_cd.comp (C_ax.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_E
  have hZext_st_eq : ∀ x ∈ Uext,
      E_col.Z_ext (spacetimePoint4 0 (spatialProj4 x)) = E_col.Z_ext x := by
    intro x hx
    let x0 := spacetimePoint4 0 (spatialProj4 x)
    have hx0 : x0 ∈ Uext := (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hx
    have hst : x = stationaryFlow4 (x 0) x0 := by
      ext μ; cases μ using Fin.cases <;>
        simp only [x0, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    ext μ
    rw [← E_col.periodic_flow.flow_generator _ hx0 μ,
        ← E_col.periodic_flow.flow_generator _ hx μ]
    have hfl : (fun τ : ℝ => E_col.Φ_ext τ x μ) =
        fun τ : ℝ => E_col.Φ_ext τ x0 μ + ((x 0) • basisVec4 0 : Vec4) μ := by
      ext τ; conv_lhs => rw [hst]
      rw [E_col.periodic_flow.flow_stationary τ (x 0) x0 hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hW4ext_st_eq : ∀ x ∈ Uext,
      W_4_ext x = orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x := by
    intro x hx
    let x0 := spacetimePoint4 0 (spatialProj4 x)
    have hx0 : x0 ∈ Uext := (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hx
    have hst : x = stationaryFlow4 (x 0) x0 := by
      ext μ; cases μ using Fin.cases <;>
        simp only [x0, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hg_eq : S₀.g x = S₀.g x0 := by
      conv_lhs => rw [hst]
      exact S₀.g_stationaryFlow4_eq (x 0) (E_col.W_ext_sub_Ω₃ hx0)
    dsimp only [W_4_ext]; unfold orbitAreaInvariant4 killingNorm4 quadForm4
    change _ = (bilinForm4 (S₀.g x) (stationaryVec4 x) (E_col.Z_ext x)) ^ 2 -
        bilinForm4 (S₀.g x) (stationaryVec4 x) (stationaryVec4 x) *
          bilinForm4 (S₀.g x) (E_col.Z_ext x) (E_col.Z_ext x)
    rw [hZext_st_eq x hx, hg_eq]; rfl
  have hWch_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, W_ch (rot23Map4 θ z) = W_ch z := by
    intro θ z hz
    have hrz : rot23Map4 θ z ∈ rot23Box4 δ₀ := rot23Map4_mem_rot23Box4 θ hz
    have hx_Uext : C_ax.Φ_chart z ∈ Uext := C_ax.Φ_chart_maps (hB₀_sub hz)
    change W_4 (C_ax.Φ_chart (rot23Map4 θ z)) = W_4 (C_ax.Φ_chart z)
    rw [hW4_eq_ext _ (hΦ_maps_E hrz), hW4_eq_ext _ (hΦ_maps_E hz),
        C_ax.equivariant_rot23 θ z (hB₀_sub hz),
        hW4ext_st_eq _ (E_col.periodic_flow.flow_maps θ _ hx_Uext),
        hW4ext_st_eq _ hx_Uext]
    exact orbitAreaInvariant4_E_col_flow_eq S A E_col θ hx_Uext
  have hWch_zero : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → W_ch z = 0 := by
    intro z hz hz2 hz3
    have hZz : E_col.Z_ext (C_ax.Φ_chart z) = 0 :=
      (C_ax.axis_iff z (hB₀_sub hz)).mpr ⟨hz2, hz3⟩
    change W_4 (C_ax.Φ_chart z) = 0
    rw [hW4_eq_ext _ (hΦ_maps_E hz),
        hW4ext_st_eq _ (C_ax.Φ_chart_maps (hB₀_sub hz))]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    rw [hZz]
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_pow two_ne_zero,
      sub_zero]
  obtain ⟨Ψ_W, Ω_W, hΨW_cd, hΩW_cd, hW_fac, hW_at0⟩ :=
    rot23_hadamard_factorization4 hWch_cd hWch_rot hWch_zero
  have hΨW0_eq : Ψ_W 0 = Ω_W 0 := by
    obtain ⟨h1, h2⟩ := hW_at0 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl
    exact h1.trans h2.symm
  have hΩW0_pos : 0 < Ω_W 0 := by
    rw [(hW_at0 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl).2]
    have hev_Wext : W_ch =ᶠ[nhds (0 : Vec4)]
        fun z => W_4_ext (C_ax.Φ_chart z) := by
      filter_upwards [(isOpen_rot23Box4 δ₀).mem_nhds (zero_mem_rot23Box4 hδ₀_pos)] with z hz
      exact hW4_eq_ext _ (hΦ_maps_E hz)
    have hp2_ev : pderiv4 2 W_ch =ᶠ[nhds (0 : Vec4)]
        pderiv4 2 (fun z => W_4_ext (C_ax.Φ_chart z)) :=
      hev_Wext.eventually_nhds.mono fun _ hw => pderiv4_eq_of_eventuallyEq hw 2
    have hp3_ev : pderiv4 3 W_ch =ᶠ[nhds (0 : Vec4)]
        pderiv4 3 (fun z => W_4_ext (C_ax.Φ_chart z)) :=
      hev_Wext.eventually_nhds.mono fun _ hw => pderiv4_eq_of_eventuallyEq hw 3
    rw [pderiv4_eq_of_eventuallyEq hp2_ev 2, pderiv4_eq_of_eventuallyEq hp3_ev 3]
    have hlap := laplacian_orbitArea_pos_at_interior_axis4 S A E_col hq_ax_Q hZext_ax C_ax
    dsimp only [] at hlap
    exact mul_pos (by norm_num) hlap
  exact ⟨δ₀, Ψ_W, Ω_W, hδ₀_pos, hδ₀_le, hB₀_sub, hΦ_maps_E, hW4_cd, hWch_cd,
    hZext_st_eq, hWch_zero, hΨW_cd, hΩW_cd, hW_fac, hΨW0_eq, hΩW0_pos⟩

/-- Along a transverse Bochner ray `s ↦ q_ray s` (`s → 0⁺`) from the positive symmetry-axis point
`q_ax ∈ W_pot.Γ_plus` where `W_pot.z_Weyl q_ax = 1`, `q_ray s ∈ offAxisQ4 S A` for small `s > 0`
and `conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s) → 1`. -/
lemma conformalRatio_tendsto_one_at_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∃ (δ₀ : ℝ) (q_ray : ℝ → Vec3),
      0 < δ₀ ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) δ₀, q_ray s ∈ offAxisQ4 S A) ∧
      Tendsto (fun s : ℝ => conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  obtain ⟨q_ax, hq_ax_Γ, hz_ax_1⟩ :=
    W_pot.bijOn_Γ_plus.surjOn (by simp : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))
  have hq_ax_props : q_ax ∈ S₀.Q ∧ A.Z (spacetimePoint4 0 q_ax) = 0 ∧ 0 < W_pot.z_Weyl q_ax := by
    rwa [W_pot.Γ_plus_def] at hq_ax_Γ
  obtain ⟨hq_ax_Q, hZ_ax, _⟩ := hq_ax_props
  have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := fun q hq => E_col.W_ext_eq ▸ Or.inr hq
  have hq_ax_Wext : q_ax ∈ E_col.W_ext := hQ_sub_Wext hq_ax_Q
  have hZext_ax : E_col.Z_ext (spacetimePoint4 0 q_ax) = 0 :=
    (E_col.agrees_Z_on_Q _
      ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q)).trans hZ_ax
  obtain ⟨C_ax, _⟩ := (exists_stationary_rot23_bochner_chart4 S A E_col
    hq_ax_Wext hZext_ax S₀.isOpen_Q hQ_sub_Wext hq_ax_Q).2
  let W_4 : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
  let W_ch : Vec4 → ℝ := W_4 ∘ C_ax.Φ_chart
  obtain ⟨δ₀, Ψ_W, Ω_W, hδ₀_pos, hδ₀_le, hB₀_sub, hΦ_maps_E, hW4_cd, hWch_cd,
      hZext_st_eq, hWch_zero, hΨW_cd, hΩW_cd, hW_fac, hΨW0_eq, hΩW0_pos⟩ :=
    exists_axis_orbit_area_factorization4 S A E_col hq_ax_Q hZ_ax C_ax
  change ContDiffOn ℝ (⊤ : ℕ∞) W_4 S₀.exteriorDomain at hW4_cd
  have hW_eq : ∀ z ∈ rot23Box4 δ₀, W_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z :=
    fun z hz => (hW_fac z hz).2.2
  -- Pullback metric `h` on `rot23Box4 C_ax.δ` and `(h 0)⁻¹` row/col 2 at `0`:
  let h : Sym2Field4 := pullbackSym2_4 C_ax.Φ_chart S₀.g
  obtain ⟨hh_lor, hh_rot⟩ := C_ax.pullback_metric
  obtain ⟨_, _, _, _, h20_0, _, h21_0, _, h23_0, _, h33_eq_22, h22_pos⟩ :=
    rot23_metric_at_zero_props4 C_ax.δ_pos (h := h) hh_lor hh_rot
  have hh0_33_pos : 0 < h 0 3 3 := h33_eq_22.symm ▸ h22_pos
  have hh0_22_ne : h 0 2 2 ≠ 0 := ne_of_gt h22_pos
  have hh0_inv_row2 : ∀ ν : Fin 4, (h 0)⁻¹ 2 ν = (if ν = 2 then 1 / h 0 3 3 else 0) := by
    intro ν
    have h0_C : (0 : Vec4) ∈ rot23Box4 C_ax.δ := zero_mem_rot23Box4 C_ax.δ_pos
    have hdet0 : IsUnit (h 0).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hh_lor.lorentzian 0 h0_C).det_neg)
    have hmul0 : h 0 * (h 0)⁻¹ = 1 := Matrix.mul_nonsing_inv (h 0) hdet0
    have he := congr_fun (congr_fun hmul0 2) ν
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h20_0, h21_0, h23_0,
      zero_mul, zero_add, add_zero, Matrix.one_apply] at he
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] at he ⊢
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
    · rw [h33_eq_22]; field_simp [hh0_22_ne]; linarith [he]
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
  -- Smooth `W_4` on `S₀.exteriorDomain` and Hadamard factorization of `W_ch := W_4 ∘ C_ax.Φ_chart`:
  -- Transverse Bochner ray `ray s := ![0, 0, s, 0]`:
  let ray : ℝ → Vec4 := fun s => ![0, 0, s, 0]
  have hray_cont : Continuous ray := by
    apply continuous_pi; intro μ; fin_cases μ <;>
      simp only [ray, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hray0 : ray 0 = 0 := by ext μ; fin_cases μ <;> rfl
  have hray_B₀ : ∀ s : ℝ, |s| < δ₀ → ray s ∈ rot23Box4 δ₀ := by
    intro s hs
    refine ⟨by simp [ray, hδ₀_pos], by simp [ray, hδ₀_pos], ?_⟩
    simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have : s ^ 2 + (0 : ℝ) ^ 2 = |s| ^ 2 := by rw [sq_abs]; ring
    rw [this]; exact pow_lt_pow_left₀ hs (abs_nonneg s) two_ne_zero
  let q_ray : ℝ → Vec3 := fun s => spatialProj4 (C_ax.Φ_chart (ray s))
  have hq_ray0 : q_ray 0 = q_ax := by
    dsimp only [q_ray]; rw [hray0, C_ax.Φ_chart_zero, spatialProj4_spacetimePoint4]
  have hray_off : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
      C_ax.Φ_chart (ray s) ∈ offAxisExterior4 S A ∧ q_ray s ∈ offAxisQ4 S A := by
    intro s ⟨hs_pos, hs_lt⟩
    have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rwa [abs_of_pos hs_pos])
    have hx_E : C_ax.Φ_chart (ray s) ∈ S₀.exteriorDomain := hΦ_maps_E hz_B₀
    have hx0_E : spacetimePoint4 0 (q_ray s) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
    have hZ_ne : A.Z (C_ax.Φ_chart (ray s)) ≠ 0 := by
      intro hZ0
      have hst : C_ax.Φ_chart (ray s) =
          stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
        ext μ; cases μ using Fin.cases <;>
          simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hZ0_pt : A.Z (spacetimePoint4 0 (q_ray s)) = 0 := by
        have heq : A.Z (C_ax.Φ_chart (ray s)) = A.Z (spacetimePoint4 0 (q_ray s)) := by
          ext μ
          rw [← A.periodic_flow.flow_generator _ hx_E μ,
              ← A.periodic_flow.flow_generator _ hx0_E μ]
          have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart (ray s)) μ) =
              fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (q_ray s)) μ +
                (((C_ax.Φ_chart (ray s)) 0) • basisVec4 0 : Vec4) μ := by
            ext τ; conv_lhs => rw [hst]
            rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        rwa [← heq]
      have hZext_pt : E_col.Z_ext (C_ax.Φ_chart (ray s)) = 0 := by
        rw [← hZext_st_eq _ (C_ax.Φ_chart_maps (hB₀_sub hz_B₀)),
            E_col.agrees_Z_on_Q _ hx0_E]
        exact hZ0_pt
      have h2_0 := ((C_ax.axis_iff (ray s) (hB₀_sub hz_B₀)).mp hZext_pt).1
      have : (ray s) 2 = s := rfl
      linarith
    have hx_off : C_ax.Φ_chart (ray s) ∈ offAxisExterior4 S A :=
      (mem_offAxisExterior4_iff S A _).mpr ⟨hx_E, hZ_ne⟩
    exact ⟨hx_off, hx_off⟩
  -- `h 0 3 3 = Ω_W 0 * ekConformalF G_tw.M 0 1`:
  have hh0_33_eq : h 0 3 3 = Ω_W 0 * ekConformalF G_tw.M 0 1 := by
    have hev_h33 : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
        h (ray s) 3 3 = Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
      intro s hs
      have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rw [abs_of_pos hs.1]; exact hs.2)
      have hz_C : ray s ∈ rot23Box4 C_ax.δ := hB₀_sub hz_B₀
      obtain ⟨hx_off, hq_off⟩ := hray_off s hs
      have hx_E : C_ax.Φ_chart (ray s) ∈ S₀.exteriorDomain := hΦ_maps_E hz_B₀
      have hx0_E : spacetimePoint4 0 (q_ray s) ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
      have hrot_vec : rot23Vec4 (ray s) = s • basisVec4 3 := by
        ext μ; fin_cases μ <;> simp [rot23Vec4, ray, basisVec4]
      have hpush_Z : (jacobianMat4 C_ax.Φ_chart (ray s)).mulVec (s • basisVec4 3) =
          A.Z (C_ax.Φ_chart (ray s)) := by
        rw [← hrot_vec, C_ax.push_rot23 (ray s) hz_C]
        have hst : C_ax.Φ_chart (ray s) =
            stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
          ext μ; cases μ using Fin.cases <;>
            simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
              Fin.cases_zero, Fin.cases_succ, zero_add]
        have hZA : A.Z (C_ax.Φ_chart (ray s)) = A.Z (spacetimePoint4 0 (q_ray s)) := by
          ext μ
          rw [← A.periodic_flow.flow_generator _ hx_E μ,
              ← A.periodic_flow.flow_generator _ hx0_E μ]
          have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart (ray s)) μ) =
              fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (q_ray s)) μ +
                (((C_ax.Φ_chart (ray s)) 0) • basisVec4 0 : Vec4) μ := by
            ext τ; conv_lhs => rw [hst]
            rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        rw [← hZext_st_eq _ (C_ax.Φ_chart_maps hz_C), E_col.agrees_Z_on_Q _ hx0_E, ← hZA]
      have hlhs : s ^ 2 * h (ray s) 3 3 = killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) := by
        have h1 := bilinForm4_pullback_mulVec_eq C_ax.Φ_chart S₀.g (ray s)
          (s • basisVec4 3) (s • basisVec4 3)
        have hl : bilinForm4 (h (ray s)) (s • basisVec4 3) (s • basisVec4 3) =
            s ^ 2 * h (ray s) 3 3 := by
          unfold bilinForm4; simp only [Pi.smul_apply, smul_eq_mul, basisVec4_apply,
            Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
        rw [← hl, h1, hpush_Z]; rfl
      have hX_ek := (offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot
        (C_ax.Φ_chart (ray s)) hx_E ((mem_offAxisExterior4_iff S A _).mp hx_off).2).1
      dsimp only [] at hX_ek
      have hW_pos_s : 0 < W_ch (ray s) :=
        ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hq_off.2).2
      have hW_fac_s : W_ch (ray s) = s ^ 2 * Ω_W (ray s) := by
        have h1 := hW_eq (ray s) hz_B₀
        simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons] at h1
        linarith [h1]
      have hX_ek' : killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) =
          W_ch (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
        have h1 : killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) =
            ekErnstX G_tw.M (Real.sqrt (W_ch (ray s))) (W_pot.z_Weyl (q_ray s)) := hX_ek
        rw [h1, ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M (le_of_lt hW_pos_s)]
      have hcomb : s ^ 2 * h (ray s) 3 3 =
          s ^ 2 * (Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) := by
        calc s ^ 2 * h (ray s) 3 3
            = W_ch (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) :=
              hlhs.trans hX_ek'
          _ = s ^ 2 * (Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) := by
              rw [hW_fac_s]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hs.1)) hcomb
    have h0_B₀ : ray 0 ∈ rot23Box4 δ₀ := by rw [hray0]; exact zero_mem_rot23Box4 hδ₀_pos
    have h0_C : ray 0 ∈ rot23Box4 C_ax.δ := hB₀_sub h0_B₀
    have hca_lhs : ContinuousAt (fun s => h (ray s) 3 3) 0 :=
      ((hh_lor.smooth 3 3).continuousOn.continuousAt
        ((isOpen_rot23Box4 C_ax.δ).mem_nhds h0_C)).comp hray_cont.continuousAt
    have hW0 : W_ch (ray 0) = 0 := by
      rw [hray0]; exact hWch_zero 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl
    have hz_ray_ca : ContinuousAt (fun s => W_pot.z_Weyl (q_ray s)) 0 := by
      have hq_ca : ContinuousAt q_ray 0 :=
        (contDiff_spatialProj4.continuous.comp_continuousOn
          (C_ax.Φ_chart_smooth.mono hB₀_sub).continuousOn |>.continuousAt
            ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact (W_pot.z_Weyl_smooth.continuousOn.continuousAt
        (W_pot.W_ball'_open.mem_nhds (hq_ray0 ▸ W_pot.Q_sub_W_ball' hq_ax_Q))).comp hq_ca
    have hW_ray_ca : ContinuousAt (fun s => W_ch (ray s)) 0 :=
      (hWch_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
        hray_cont.continuousAt
    have hFX_ca : ContinuousAt
        (fun s => ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) 0 := by
      have hp0_in : (W_ch (ray 0), W_pot.z_Weyl (q_ray 0)) ∈
          {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} := by
        change 0 < W_ch (ray 0) + (W_pot.z_Weyl (q_ray 0)) ^ 2
        rw [hW0, hq_ray0, hz_ax_1]; norm_num
      have hopen_p : IsOpen {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} :=
        isOpen_Ioi.preimage (continuous_fst.add (continuous_snd.pow 2))
      have hFX_at : ContinuousAt
          (fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2)
          (W_ch (ray 0), W_pot.z_Weyl (q_ray 0)) :=
        (contDiffOn_ekXFactorW G_tw.M_pos).continuousOn.continuousAt (hopen_p.mem_nhds hp0_in)
      exact show ContinuousAt
          ((fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2) ∘
            fun s => (W_ch (ray s), W_pot.z_Weyl (q_ray s))) 0 from
        ContinuousAt.comp hFX_at (hW_ray_ca.prodMk hz_ray_ca)
    have hΩ_ray_ca : ContinuousAt (fun s => Ω_W (ray s)) 0 :=
      (hΩW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
        hray_cont.continuousAt
    have hca_rhs : ContinuousAt
        (fun s => Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) 0 :=
      hΩ_ray_ca.mul hFX_ca
    have hev_nhds : (fun s => h (ray s) 3 3) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun s => Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs using hev_h33 s hs
    have heq0 : h (ray 0) 3 3 =
        Ω_W (ray 0) * ekXFactorW G_tw.M (W_ch (ray 0)) (W_pot.z_Weyl (q_ray 0)) :=
      tendsto_nhds_unique
        ((hca_lhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhds)
        (hca_rhs.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hW0, hray0, hq_ray0, hz_ax_1, ekXFactorW_zero_one_eq_ekConformalF G_tw.M_pos] at heq0
    exact heq0
  -- Evaluate `invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s))` for `s ∈ Ioo 0 δ₀`:
  let v_ray : ℝ → Vec4 := fun s =>
    ![s * pderiv4 0 Ω_W (ray s), s * pderiv4 1 Ω_W (ray s), 2 * Ψ_W (ray s), 0]
  have hinv_ray_eq : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
      invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
          (4 * Ω_W (ray s)) := by
    intro s hs
    have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rw [abs_of_pos hs.1]; exact hs.2)
    have hz_C : ray s ∈ rot23Box4 C_ax.δ := hB₀_sub hz_B₀
    obtain ⟨hx_off, hq_off⟩ := hray_off s hs
    have hx0_off : spacetimePoint4 0 (q_ray s) ∈ offAxisExterior4 S A := hq_off
    have hst_ray : C_ax.Φ_chart (ray s) =
        stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hst_inv : invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s)) =
        invGradInner4 S₀.g ρ_4 ρ_4 (C_ax.Φ_chart (ray s)) := by
      have h1 := invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
        (fun _ hx => S₀.Q_sub_Ω₃ hx.1) (fun _ _ hx => hx)
        (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
        (fun _ _ => rfl) (fun _ _ => rfl)
        ((C_ax.Φ_chart (ray s)) 0) hx0_off
      rw [← hst_ray] at h1
      exact h1.symm
    have hW_pos_s : 0 < W_4 (C_ax.Φ_chart (ray s)) :=
      ((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_off.1)).2.2 hq_off.2).2
    have hsqrt_eq := invGradInner4_sqrt_eq (isOpen_stationaryCylinder4 S₀.isOpen_Q) S₀.g
      hW4_cd (hΦ_maps_E hz_B₀) hW_pos_s
    have hΦ_d : DifferentiableAt ℝ C_ax.Φ_chart (ray s) :=
      ((C_ax.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds hz_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hW4_d : DifferentiableAt ℝ W_4 (C_ax.Φ_chart (ray s)) :=
      ((hW4_cd.contDiffAt ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds
        (hΦ_maps_E hz_B₀))).of_le (by simp)).differentiableAt one_ne_zero
    have hpb_W := invGradInner4_pullback_eq hΦ_d hW4_d hW4_d (C_ax.jac_unit _ hz_C)
      (isUnit_iff_ne_zero.mpr (ne_of_lt
        (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ (hΦ_maps_E hz_B₀))).det_neg))
    -- Partial derivatives of `W_ch` at `ray s`:
    have hp_Wch : ∀ μ : Fin 4, pderiv4 μ W_ch (ray s) = s * v_ray s μ := by
      intro μ; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have hΩ_d : DifferentiableAt ℝ Ω_W (ray s) :=
          ((hΩW_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hev0 : (fun t : ℝ => W_ch (ray s + t • basisVec4 0)) =ᶠ[nhds 0]
            fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 0) := by
          have hc : Continuous (fun t : ℝ => ray s + t • basisVec4 0) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hmem0 : ray s + (0 : ℝ) • basisVec4 0 ∈ rot23Box4 δ₀ := by simp [hz_B₀]
          filter_upwards [hc.continuousAt.eventually ((isOpen_rot23Box4 δ₀).mem_nhds hmem0)]
            with t ht
          rw [hW_eq _ ht]
          simp [ray, basisVec4]
        have hW_d0 : DifferentiableAt ℝ W_ch (ray s) :=
          ((hWch_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_rhs : HasDerivAt (fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 0))
            (s ^ 2 * pderiv4 0 Ω_W (ray s)) 0 := by
          have h0 : ray s + (0 : ℝ) • basisVec4 0 = ray s := by simp
          have hΩ' : HasFDerivAt Ω_W (fderiv ℝ Ω_W (ray s)) (ray s + (0 : ℝ) • basisVec4 0) := by
            rw [h0]; exact hΩ_d.hasFDerivAt
          exact (hΩ'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (ray s) 0 0)).const_mul (s ^ 2)
        rw [pderiv4_eq_of_hasDerivAt hW_d0 (hd_rhs.congr_of_eventuallyEq hev0)]
        dsimp only [v_ray]; simp only [Matrix.cons_val_zero]; ring
      · have hΩ_d : DifferentiableAt ℝ Ω_W (ray s) :=
          ((hΩW_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hev1 : (fun t : ℝ => W_ch (ray s + t • basisVec4 1)) =ᶠ[nhds 0]
            fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 1) := by
          have hc : Continuous (fun t : ℝ => ray s + t • basisVec4 1) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hmem0 : ray s + (0 : ℝ) • basisVec4 1 ∈ rot23Box4 δ₀ := by simp [hz_B₀]
          filter_upwards [hc.continuousAt.eventually ((isOpen_rot23Box4 δ₀).mem_nhds hmem0)]
            with t ht
          rw [hW_eq _ ht]
          simp [ray, basisVec4]
        have hW_d1 : DifferentiableAt ℝ W_ch (ray s) :=
          ((hWch_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_rhs : HasDerivAt (fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 1))
            (s ^ 2 * pderiv4 1 Ω_W (ray s)) 0 := by
          have h0 : ray s + (0 : ℝ) • basisVec4 1 = ray s := by simp
          have hΩ' : HasFDerivAt Ω_W (fderiv ℝ Ω_W (ray s)) (ray s + (0 : ℝ) • basisVec4 1) := by
            rw [h0]; exact hΩ_d.hasFDerivAt
          exact (hΩ'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (ray s) 1 0)).const_mul (s ^ 2)
        rw [pderiv4_eq_of_hasDerivAt hW_d1 (hd_rhs.congr_of_eventuallyEq hev1)]
        change s ^ 2 * pderiv4 1 Ω_W (ray s) = s * (s * pderiv4 1 Ω_W (ray s))
        ring
      · rw [(hW_fac (ray s) hz_B₀).1]
        change 2 * s * Ψ_W (ray s) = s * (2 * Ψ_W (ray s))
        ring
      · rw [(hW_fac (ray s) hz_B₀).2.1]
        change 2 * (0 : ℝ) * Ψ_W (ray s) = s * 0
        ring
    have hW_fac_s : W_4 (C_ax.Φ_chart (ray s)) = s ^ 2 * Ω_W (ray s) := by
      have h1 := hW_eq (ray s) hz_B₀
      simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h1
      change W_ch (ray s) = _
      linarith [h1]
    have hΩ_s_ne : Ω_W (ray s) ≠ 0 := by
      intro h0; rw [hW_fac_s, h0, mul_zero] at hW_pos_s; exact lt_irrefl 0 hW_pos_s
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    rw [hst_inv]
    change invGradInner4 S₀.g (fun y => Real.sqrt (W_4 y)) (fun y => Real.sqrt (W_4 y))
        (C_ax.Φ_chart (ray s)) = _
    rw [hsqrt_eq, ← hpb_W, hW_fac_s]
    unfold invGradInner4
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        (h (ray s))⁻¹ μ ν * pderiv4 μ W_ch (ray s) * pderiv4 ν W_ch (ray s)) /
        (4 * (s ^ 2 * Ω_W (ray s))) = _
    simp only [hp_Wch]
    have hfac_s2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (h (ray s))⁻¹ μ ν * (s * v_ray s μ) * (s * v_ray s ν)) =
        s ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
          (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hfac_s2]
    field_simp [hs_ne, hΩ_s_ne]
  -- Continuity at `s = 0` and limit `conformalRatio3 (q_ray s) → 1`:
  have h0_B₀ : ray 0 ∈ rot23Box4 δ₀ := by rw [hray0]; exact zero_mem_rot23Box4 hδ₀_pos
  have h0_C : ray 0 ∈ rot23Box4 C_ax.δ := hB₀_sub h0_B₀
  have hv_ca : ∀ μ : Fin 4, ContinuousAt (fun s => v_ray s μ) 0 := by
    intro μ; fin_cases μ
    · change ContinuousAt (fun s => s * pderiv4 0 Ω_W (ray s)) 0
      have hp0_ca : ContinuousAt (fun s => pderiv4 0 Ω_W (ray s)) 0 :=
        ((contDiffOn_pderiv4_top 0 (isOpen_rot23Box4 δ₀) hΩW_cd).continuousOn.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact continuousAt_id.mul hp0_ca
    · change ContinuousAt (fun s => s * pderiv4 1 Ω_W (ray s)) 0
      have hp1_ca : ContinuousAt (fun s => pderiv4 1 Ω_W (ray s)) 0 :=
        ((contDiffOn_pderiv4_top 1 (isOpen_rot23Box4 δ₀) hΩW_cd).continuousOn.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact continuousAt_id.mul hp1_ca
    · change ContinuousAt (fun s => 2 * Ψ_W (ray s)) 0
      exact continuousAt_const.mul
        ((hΨW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
          hray_cont.continuousAt)
    · exact continuousAt_const
  have hh_inv_ca : ∀ μ ν : Fin 4, ContinuousAt (fun s => (h (ray s))⁻¹ μ ν) 0 := by
    intro μ ν
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (h z)⁻¹ μ ν) (ray 0) :=
      contDiffAt_matrix_inv_entry4
        (fun a b => (hh_lor.smooth a b).contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds h0_C))
        (ne_of_lt (hh_lor.lorentzian (ray 0) h0_C).det_neg) μ ν
    exact hcd.continuousAt.comp hray_cont.continuousAt
  have hΩ_ca : ContinuousAt (fun s => Ω_W (ray s)) 0 :=
    (hΩW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
      hray_cont.continuousAt
  have hΩ_ray0 : Ω_W (ray 0) = Ω_W 0 := by rw [hray0]
  have hinv_rhs_ca : ContinuousAt
      (fun s =>
        (∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
          (4 * Ω_W (ray s))) 0 := by
    have hsum4 : ∀ {F : Fin 4 → ℝ → ℝ}, (∀ i : Fin 4, ContinuousAt (F i) 0) →
        ContinuousAt (fun s => ∑ i : Fin 4, F i s) 0 := by
      intro F hF
      simp only [Fin.sum_univ_four]
      exact (((hF 0).add (hF 1)).add (hF 2)).add (hF 3)
    have hsum_ca : ContinuousAt
        (fun s => ∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) 0 :=
      hsum4 fun μ => hsum4 fun ν => ((hh_inv_ca μ ν).mul (hv_ca μ)).mul (hv_ca ν)
    exact hsum_ca.div (continuousAt_const.mul hΩ_ca)
      (by rw [hΩ_ray0]; exact mul_ne_zero (by norm_num) (ne_of_gt hΩW0_pos))
  have hρ0_val : ρ_4 (spacetimePoint4 0 (q_ray 0)) = 0 := by
    change Real.sqrt (W_ch (ray 0)) = 0
    rw [hray0, show W_ch 0 = 0 from hWch_zero 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl,
      Real.sqrt_zero]
  have hFEK_ray_ca : ContinuousAt
      (fun s => ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s)))
      0 := by
    have hq_ca : ContinuousAt q_ray 0 :=
      (contDiff_spatialProj4.continuous.comp_continuousOn
        (C_ax.Φ_chart_smooth.mono hB₀_sub).continuousOn |>.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
    have hz_ca : ContinuousAt (fun s => W_pot.z_Weyl (q_ray s)) 0 :=
      (W_pot.z_Weyl_smooth.continuousOn.continuousAt
        (W_pot.W_ball'_open.mem_nhds (hq_ray0 ▸ W_pot.Q_sub_W_ball' hq_ax_Q))).comp hq_ca
    have hW_q_ca : ContinuousAt
        (fun s => W_4 (spacetimePoint4 0 (q_ray s))) 0 :=
      (hW4_cd.continuousOn.continuousAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds
          (hq_ray0 ▸ (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q))).comp
        (contDiff_spacetimePoint4_zero.continuous.continuousAt.comp hq_ca)
    have hρ_ca : ContinuousAt (fun s => ρ_4 (spacetimePoint4 0 (q_ray s))) 0 :=
      Real.continuous_sqrt.continuousAt.comp hW_q_ca
    have hr0_ca : ContinuousAt
        (fun s => ekWeylR0 (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s))) 0 :=
      Real.continuous_sqrt.continuousAt.comp ((hρ_ca.pow 2).add (hz_ca.pow 2))
    have hr0_0_pos : 0 < ekWeylR0 (ρ_4 (spacetimePoint4 0 (q_ray 0)))
        (W_pot.z_Weyl (q_ray 0)) := by
      rw [hρ0_val, hq_ray0, hz_ax_1]; unfold ekWeylR0; norm_num
    unfold ekConformalF ekPolarSig2
    exact (((hr0_ca.pow 2).mul ((continuousAt_const.add hr0_ca).pow 2)).add
      (continuousAt_const.mul (hz_ca.pow 2))).div (hr0_ca.pow 4)
      (pow_ne_zero 4 (ne_of_gt hr0_0_pos))
  let F_lim : ℝ → ℝ := fun s =>
    ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s)) *
      ((∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
        (4 * Ω_W (ray s)))
  have hF_lim_ca : ContinuousAt F_lim 0 := hFEK_ray_ca.mul hinv_rhs_ca
  have hF_lim_0 : F_lim 0 = 1 := by
    have hv0 : v_ray 0 0 = 0 ∧ v_ray 0 1 = 0 ∧ v_ray 0 2 = 2 * Ω_W 0 ∧ v_ray 0 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [v_ray, hray0, hΨW0_eq]
    dsimp only [F_lim]
    rw [hρ0_val, hq_ray0, hz_ax_1, hray0]
    simp only [Fin.sum_univ_four, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [hh0_inv_row2 2]
    simp only [↓reduceIte]
    have hFEK01_ne : ekConformalF G_tw.M 0 1 ≠ 0 :=
      ne_of_gt (by
        unfold ekConformalF ekPolarSig2 ekWeylR0
        have hr1 : Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
        dsimp only []; rw [hr1]
        have hM : 0 < G_tw.M := G_tw.M_pos
        positivity)
    have hΩ0_ne : Ω_W 0 ≠ 0 := ne_of_gt hΩW0_pos
    have hh33_ne : h 0 3 3 ≠ 0 := ne_of_gt hh0_33_pos
    rw [hh0_33_eq] at hh33_ne ⊢
    field_simp [hFEK01_ne, hΩ0_ne, hh33_ne]
    ring
  have hev_conf : (fun s => conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      F_lim := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs
    unfold conformalRatio3
    dsimp only [F_lim]
    rw [hinv_ray_eq s hs]
  refine ⟨δ₀, q_ray, hδ₀_pos, fun s hs => (hray_off s hs).2, ?_⟩
  rw [← hF_lim_0]
  exact (hF_lim_ca.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_conf.symm

/-- **Global Conformal Ratio Determination (`Φ_conf ≡ 1` on `offAxisQ4 S A`)**:
Combining local constancy on `{Φ_conf > 0}` (`conformalRatio_locally_const_on_pos4`), continuity on
connected `offAxisQ4 S A` (`isConnected_offAxisQ4`), and symmetry-axis calibration `Φ_conf → 1`
(`conformalRatio_tendsto_one_at_axis4`) proves `conformalRatio3 ≡ 1` everywhere off-axis. -/
theorem conformal_ratio_eq_one_off_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∀ q ∈ offAxisQ4 S A, conformalRatio3 S A E_col G_tw D_out W_pot q = 1 := by
  let Φ_conf := conformalRatio3 S A E_col G_tw D_out W_pot
  have hΦ_cont : ContinuousOn Φ_conf (offAxisQ4 S A) :=
    (contDiffOn_conformalRatio3 S A E_col G_tw D_out W_pot).continuousOn
  obtain ⟨δ₀, q_ray, hδ₀_pos, hray_off, hray_lim⟩ :=
    conformalRatio_tendsto_one_at_axis4 S A E_col G_tw D_out W_pot
  -- Pick one `s_* ∈ (0, δ₀)` where `0 < Φ_conf (q_ray s_*)`:
  have hev_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      s ∈ Set.Ioo (0 : ℝ) δ₀ ∧ 0 < Φ_conf (q_ray s) :=
    Filter.eventually_and.mpr
      ⟨Ioo_mem_nhdsGT hδ₀_pos, hray_lim.eventually (lt_mem_nhds zero_lt_one)⟩
  obtain ⟨s_star, hs_Ioo, hΦ_pos_star⟩ := hev_pos.exists
  let q_star : Vec3 := q_ray s_star
  have hq_star_off : q_star ∈ offAxisQ4 S A := hray_off s_star hs_Ioo
  let c_star : ℝ := Φ_conf q_star
  have hc_star_pos : 0 < c_star := hΦ_pos_star
  -- Clopen decomposition of connected `offAxisQ4 S A`:
  let U₁ : Set Vec3 := {q ∈ offAxisQ4 S A | Φ_conf q = c_star}
  let U₂ : Set Vec3 := {q ∈ offAxisQ4 S A | Φ_conf q ≠ c_star}
  have hU₂_open : IsOpen U₂ :=
    hΦ_cont.isOpen_inter_preimage (isOpen_offAxisQ4 S A) isOpen_compl_singleton
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_forall_mem_open]
    intro q ⟨hq_off, hΦ_q⟩
    have hq_pos : 0 < Φ_conf q := by rw [hΦ_q]; exact hc_star_pos
    obtain ⟨V_q, hVq_open, hq_Vq, hVq_eq⟩ :=
      conformalRatio_locally_const_on_pos4 S A E_col G_tw D_out W_pot hq_off hq_pos
    refine ⟨V_q ∩ offAxisQ4 S A, ?_, hVq_open.inter (isOpen_offAxisQ4 S A), ⟨hq_Vq, hq_off⟩⟩
    intro q' ⟨hq'_Vq, hq'_off⟩
    exact ⟨hq'_off, (hVq_eq q' ⟨hq'_Vq, hq'_off⟩).trans hΦ_q⟩
  have hall_eq_c : ∀ q ∈ offAxisQ4 S A, Φ_conf q = c_star := by
    intro q hq
    by_contra hne
    have hne₁ : (offAxisQ4 S A ∩ U₁).Nonempty := ⟨q_star, hq_star_off, hq_star_off, rfl⟩
    have hne₂ : (offAxisQ4 S A ∩ U₂).Nonempty := ⟨q, hq, hq, hne⟩
    have hcov : offAxisQ4 S A ⊆ U₁ ∪ U₂ := fun y hy => by
      by_cases h : Φ_conf y = c_star
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    obtain ⟨y_c, _, hy₁, hy₂⟩ :=
      (isConnected_offAxisQ4 S A E_col D_out).2 U₁ U₂ hU₁_open hU₂_open hcov hne₁ hne₂
    exact hy₂.2 hy₁.2
  -- Identify `c_star = 1` via `hray_lim`:
  have hev_const : (fun s => Φ_conf (q_ray s)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => c_star := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs using hall_eq_c (q_ray s) (hray_off s hs)
  have hc_eq_1 : c_star = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hray_lim
  intro q hq
  exact (hall_eq_c q hq).trans hc_eq_1

/-- **Complete 4D Off-Axis Contravariant Weyl Metric Inner Products**:
Everywhere on `offAxisExterior4 S A`, `g⁻¹(dρ_4, dρ_4) = g⁻¹(dz_4, dz_4) = 1 / ekConformalF M ρ_4 z_4 > 0`
and `g⁻¹(dρ_4, dz_4) = 0`. -/
theorem offAxis_invGradInner_eq_inv_ekConformalF4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let ρ_4 := weylRho4 S A
    let z_4 := weylZ4 S A E_col G_tw D_out W_pot
    ∀ x ∈ offAxisExterior4 S A,
      invGradInner4 S₀.g ρ_4 ρ_4 x = 1 / ekConformalF G_tw.M (ρ_4 x) (z_4 x) ∧
      invGradInner4 S₀.g z_4 z_4 x = 1 / ekConformalF G_tw.M (ρ_4 x) (z_4 x) ∧
      invGradInner4 S₀.g ρ_4 z_4 x = 0 := by
  intro S₀ ρ_4 z_4 x hx
  let q := spatialProj4 x
  have hq_off : q ∈ offAxisQ4 S A := hx
  let x0 := spacetimePoint4 0 q
  have hx0_off : x0 ∈ offAxisExterior4 S A := hq_off
  have hst : x = stationaryFlow4 (x 0) x0 := by
    ext μ; cases μ using Fin.cases <;>
      simp only [x0, q, stationaryFlow4, spacetimePoint4, spatialProj4,
        Fin.cases_zero, Fin.cases_succ, zero_add]
  have hz4_off : ContDiffOn ℝ (⊤ : ℕ∞) z_4 (offAxisExterior4 S A) :=
    (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono fun _ hw => hw.1
  have hst_ρρ : invGradInner4 S₀.g ρ_4 ρ_4 x = invGradInner4 S₀.g ρ_4 ρ_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
      (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  have hst_zz : invGradInner4 S₀.g z_4 z_4 x = invGradInner4 S₀.g z_4 z_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      hz4_off hz4_off (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  have hst_ρz : invGradInner4 S₀.g ρ_4 z_4 x = invGradInner4 S₀.g ρ_4 z_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      (contDiffOn_weylRho4 S A) hz4_off (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq_off.1 hq_off.2
  obtain ⟨_, hinv_C, _⟩ := localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  obtain ⟨h_ρz0, h_zz0, _⟩ := hinv_C 0 (zero_mem_openBox4_chart C.δ_pos)
  rw [C.Ψ_zero] at h_ρz0 h_zz0
  have hconf1 := conformal_ratio_eq_one_off_axis4 S A E_col G_tw D_out W_pot q hq_off
  unfold conformalRatio3 at hconf1
  have hρ_x : ρ_4 x = ρ_4 x0 := rfl
  have hz_x : z_4 x = W_pot.z_Weyl q := rfl
  have hρ_pos : 0 < ρ_4 x0 :=
    Real.sqrt_pos.mpr
      (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq_off.1)).2.2 hq_off.2).2)
  have hFEK_ne : ekConformalF G_tw.M (ρ_4 x0) (W_pot.z_Weyl q) ≠ 0 :=
    ne_of_gt (ekConformalF_pos G_tw.M_pos hρ_pos (W_pot.z_Weyl q))
  have hval_ρρ : invGradInner4 S₀.g ρ_4 ρ_4 x0 =
      1 / ekConformalF G_tw.M (ρ_4 x0) (W_pot.z_Weyl q) := by
    field_simp [hFEK_ne]; linarith [hconf1]
  rw [hst_ρρ, hst_zz, hst_ρz, h_zz0, h_ρz0, hval_ρρ, ← hρ_x, ← hz_x]
  exact ⟨rfl, rfl, rfl⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
