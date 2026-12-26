module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylCylindricalChart4

/-!
# Global Weyl Horizontal Flows, Axis Smooth Extension, & Extremal Kerr Isometry

Completes Milestone 5b (and Stage IIc) of `SmoothExtremalKerrUniqueness`, assembling the global
smooth (`C^∞`, without real analyticity) time- and rotation-equivariant Lorentzian isometry
`GlobalExtremalKerrIsometry4 S` onto the 4D Cartesian Kerr–Schild extremal Kerr exterior
`kerrSchildKerrMetric4 M a`:

1. **Horizontal Commuting Weyl Vector Fields `(V_ρ, V_z)` & Local Exact Weyl Charts**:
   Constructs `weylVecRho4`, `weylVecZ4`, and the complete logarithmic radial generator
   `weylLogVecRho4 = ρ_4 • weylVecRho4` on `offAxisExterior4 S A`, verifies exact metric pairings
   and `(dρ_4, dz_4)` duality, and establishes local `C^∞` Weyl coordinate charts pushing
   `(∂_0, ∂_1, ∂_2, ∂_3)` to `(stationaryVec4, weylVecRho4, weylVecZ4, A.Z)` with metric pullback
   `ekWeylMetric4 M a_KS`.
2. **Properness / Compact Rectangle Trapping of `(W_3, z_Weyl)` on `offAxisQ4 S A`**:
   Proves `isCompact_weylRectQ4` across `(0, ∞) × ℝ` using horizon `σ_3²` orbit-area vanishing and
   `OuterAlignedBochnerData4` asymptotic radial-and-axial coercivity.
3. **Global Complete Commuting Horizontal `C^∞` Flows (`flow_Uρ`, `flow_z`)**:
   Integrates `weylLogVecRho4` and `weylVecZ4` globally on `ℝ × offAxisExterior4 S A` via
   `exists_global_stationary_cutoff_flow4` over compact rectangle exhaustions, proving 1D flow ODE
   uniqueness and global pairwise commutation of `(stationaryFlow4, A.Φ, flow_Uρ, flow_z)`.
4. **Branch-Cut-Free Global Cylindrical-Weyl Bijection & Axis Smooth Extension**:
   Constructs `Ψ_cyl_inv : S.toExterior.exteriorDomain ≃ weylCylDomain4` globally without
   trigonometric branch cuts via `T_avg` time calibration and `D_out.Φ_align_inv`, extends `t_W`
   across `{A.Z = 0}` by global exact 1-form integration on `S.toExterior.Q`, and proves `C^∞`
   regularity and Jacobian invertibility of `(u₁, u₂)` across both symmetry-axis rays `Γ_+ ⊔ Γ_-`
   via `StationaryRot23BochnerChart4` and `rot23_hadamard_factorization4`.
5. **Ergoregion-Killing Entry Theorem & Headline Extremal Kerr Uniqueness**:
   Composes `Ψ_cyl_inv` with `weylCylToKerrSchild4 M a_KS`, factors Stage I + Stage II cleanly
   through an ergoregion rotational Killing witness `GlobalErgoregionKillingExtension4` without
   downstream `orthogonal_nontrapping` calls, and proves
   `smooth_rotating_degenerate_vacuum_extremal_kerr_uniqueness`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Interval Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-! ### 5. Global `C^∞` extension across both symmetry-axis rays `Γ_+ ⊔ Γ_-` & Kerr–Schild isometry -/

private lemma is_const_on_open_connected_of_pderiv4_eq_zero
    {U : Set Vec4} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {f : Vec4 → ℝ} (hf_diff : DifferentiableOn ℝ f U)
    (hp0 : ∀ z ∈ U, ∀ a : Fin 4, pderiv4 a f z = 0) :
    ∀ z₁ ∈ U, ∀ z₂ ∈ U, f z₁ = f z₂ := by
  have hfderiv0 : ∀ z ∈ U, fderiv ℝ f z = 0 := by
    intro z hz
    ext v
    rw [fderiv_apply_eq_sum_pderiv4 f z v]
    simp only [hp0 z hz, mul_zero, Finset.sum_const_zero, _root_.zero_apply]
  have hloc_const : ∀ z₀ ∈ U, ∃ V : Set Vec4, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ∀ w ∈ V, f w = f z₀ := by
    intro z₀ hz₀
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    refine ⟨Metric.ball z₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, hball_sub, ?_⟩
    intro w hw
    exact (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero
      (hf_diff.mono hball_sub)
      (fun y hy => by
        rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffOn y hy)
          (hf_diff.differentiableAt (hU_open.mem_nhds (hball_sub hy)))]
        exact hfderiv0 y (hball_sub hy))
      hw (Metric.mem_ball_self hr_pos)
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  let U₁ : Set Vec4 := {w ∈ U | f w = f z₂}
  let U₂ : Set Vec4 := {w ∈ U | f w ≠ f z₂}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_forall_mem_open]
    rintro w ⟨hw_U, hfw⟩
    obtain ⟨V, hV_open, hw_V, hV_sub, hV_eq⟩ := hloc_const w hw_U
    exact ⟨V, fun y hy => ⟨hV_sub hy, (hV_eq y hy).trans hfw⟩, hV_open, hw_V⟩
  have hU₂_open : IsOpen U₂ :=
    hf_diff.continuousOn.isOpen_inter_preimage hU_open isOpen_compl_singleton
  have hcov : U ⊆ U₁ ∪ U₂ := fun w hw => by
    by_cases h : f w = f z₂
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  obtain ⟨w, _, hw₁, hw₂⟩ := hU_conn.2 U₁ U₂ hU₁_open hU₂_open hcov
    ⟨z₂, hz₂, hz₂, rfl⟩ ⟨z₁, hz₁, hz₁, hne⟩
  exact hw₂.2 hw₁.2

private lemma convex_rot23Box4 (δ : ℝ) : Convex ℝ (rot23Box4 δ) := by
  intro x ⟨hx0, hx1, hx23⟩ y ⟨hy0, hy1, hy23⟩ a b ha hb hab
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (x 0)) hx0
  have hlin_abs : ∀ {u v : ℝ}, |u| < δ → |v| < δ → |a * u + b * v| < δ := by
    intro u v hu hv
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa only [zero_mul, zero_add, hb1, one_mul] using hv
    · calc |a * u + b * v|
          ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = a * |u| + b * |v| := by
            rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
        _ < a * δ + b * δ := by
            have h1 : a * |u| < a * δ := mul_lt_mul_of_pos_left hu ha_pos
            have h2 : b * |v| ≤ b * δ := mul_le_mul_of_nonneg_left (le_of_lt hv) hb
            linarith
        _ = δ := by linear_combination δ * hab
  refine ⟨hlin_abs hx0 hy0, hlin_abs hx1 hy1, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa only [zero_mul, zero_add, hb1, one_mul] using hy23
  · have hquad :
        (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 ≤
          a * (a + b) * ((x 2) ^ 2 + (x 3) ^ 2) + b * (a + b) * ((y 2) ^ 2 + (y 3) ^ 2) := by
      nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3), mul_nonneg (le_of_lt ha_pos) hb]
    have h1 : a * ((x 2) ^ 2 + (x 3) ^ 2) < a * δ ^ 2 := mul_lt_mul_of_pos_left hx23 ha_pos
    have h2 : b * ((y 2) ^ 2 + (y 3) ^ 2) ≤ b * δ ^ 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hy23) hb
    rw [hab, mul_one, mul_one] at hquad
    calc (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2
        < a * δ ^ 2 + b * δ ^ 2 := by linarith
      _ = δ ^ 2 := by linear_combination (δ ^ 2) * hab

private lemma eq_on_rot23Box4_of_continuousOn_and_eq_punctured
    {δ : ℝ} {E : Type*} [TopologicalSpace E] [T2Space E]
    {f₁ f₂ : Vec4 → E}
    (hf₁ : ContinuousOn f₁ (rot23Box4 δ))
    (hf₂ : ContinuousOn f₂ (rot23Box4 δ))
    (heq : ∀ z ∈ {w ∈ rot23Box4 δ | 0 < (w 2) ^ 2 + (w 3) ^ 2}, f₁ z = f₂ z) :
    ∀ z ∈ rot23Box4 δ, f₁ z = f₂ z := by
  intro z hz
  have hB_open : IsOpen (rot23Box4 δ) := isOpen_rot23Box4 δ
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (z 0)) hz.1
  by_cases hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2
  · exact heq z ⟨hz, hpos⟩
  · have hz23_0 : (z 2) ^ 2 + (z 3) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hpos) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    let γ : ℝ → Vec4 := fun t => z + t • basisVec4 2
    have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero]
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_mem : ∀ t ∈ Ioo (0 : ℝ) δ, γ t ∈ {w ∈ rot23Box4 δ | 0 < (w 2) ^ 2 + (w 3) ^ 2} := by
      intro t ⟨ht_pos, ht_lt⟩
      have hc0 : (γ t) 0 = z 0 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      have hc1 : (γ t) 1 = z 1 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      have hc2 : (γ t) 2 = t := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte,
          smul_eq_mul, mul_one, hz2, zero_add]
      have hc3 : (γ t) 3 = 0 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero, hz3]
      refine ⟨⟨by rw [hc0]; exact hz.1, by rw [hc1]; exact hz.2.1, ?_⟩, ?_⟩
      · rw [hc2, hc3, zero_pow two_ne_zero, add_zero]
        exact pow_lt_pow_left₀ ht_lt (le_of_lt ht_pos) two_ne_zero
      · rw [hc2, hc3, zero_pow two_ne_zero, add_zero]
        exact sq_pos_of_pos ht_pos
    have hlim1 : Tendsto (f₁ ∘ γ) (nhdsWithin 0 (Ioi 0)) (nhds (f₁ z)) := by
      have hat : ContinuousAt (f₁ ∘ γ) 0 :=
        ContinuousAt.comp (hγ0.symm ▸ hf₁.continuousAt (hB_open.mem_nhds hz)) hγ_cont.continuousAt
      have h0 : (f₁ ∘ γ) 0 = f₁ z := by dsimp only [Function.comp_apply]; rw [hγ0]
      rw [← h0]; exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (f₂ ∘ γ) (nhdsWithin 0 (Ioi 0)) (nhds (f₂ z)) := by
      have hat : ContinuousAt (f₂ ∘ γ) 0 :=
        ContinuousAt.comp (hγ0.symm ▸ hf₂.continuousAt (hB_open.mem_nhds hz)) hγ_cont.continuousAt
      have h0 : (f₂ ∘ γ) 0 = f₂ z := by dsimp only [Function.comp_apply]; rw [hγ0]
      rw [← h0]; exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (f₁ ∘ γ) =ᶠ[nhdsWithin 0 (Ioi 0)] (f₂ ∘ γ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht using heq (γ t) (hγ_mem t ht)
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- Off-axis Weyl angular covector `α_φ = Z^♭ / g(Z, Z) - Ω_EK α_t` dual to column `3` (`A.Z`)
of `weylFrameMat4`. -/
def weylAngleCovec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (x : Vec4) (μ : Fin 4) : ℝ :=
  covectorLower4 S.toExterior.g A.Z x μ / killingNorm4 A.Z S.toExterior.g x -
    ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
      (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
        (spacetimePoint4 0 (spatialProj4 x)))
      (W_pot.z_Weyl (spatialProj4 x)) *
    weylTimeCovec4 S A E_col G_tw D_out W_pot x μ

private lemma weylAngleCovec4_offAxis_props4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {Ψ_cyl_inv_off Ψ_cyl_off : Vec4 → Vec4}
    (hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv_off (offAxisExterior4 S A))
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_inv_maps : MapsTo Ψ_cyl_inv_off (offAxisExterior4 S A)
      {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_maps : MapsTo Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2}
      (offAxisExterior4 S A))
    (hleft_inv : ∀ x ∈ offAxisExterior4 S A, Ψ_cyl_off (Ψ_cyl_inv_off x) = x)
    (hweyl_jac : ∀ y ∈ weylHalfSpace4,
      Ψ_cyl_inv_off (Ψ_cyl_off (weylToCyl4 y)) = weylToCyl4 y ∧
      jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y =
        weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_cyl_off (weylToCyl4 y)))
    (hcoords_sq : ∀ x ∈ offAxisExterior4 S A,
      ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 = (weylRho4 S A x) ^ 2) :
    let α_φ := weylAngleCovec4 S A E_col G_tw D_out W_pot
    let C_fn : Vec4 → ℝ := fun x => (Ψ_cyl_inv_off x) 1 / weylRho4 S A x
    let S_fn : Vec4 → ℝ := fun x => (Ψ_cyl_inv_off x) 2 / weylRho4 S A x
    (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => α_φ x μ) (offAxisExterior4 S A)) ∧
    (∀ x ∈ offAxisExterior4 S A, ∀ μ ν : Fin 4,
      pderiv4 μ (fun w => α_φ w ν) x = pderiv4 ν (fun w => α_φ w μ) x) ∧
    (∀ x ∈ offAxisExterior4 S A,
      (C_fn x) ^ 2 + (S_fn x) ^ 2 = 1 ∧
      (∀ μ : Fin 4, pderiv4 μ C_fn x = -S_fn x * α_φ x μ) ∧
      (∀ μ : Fin 4, pderiv4 μ S_fn x = C_fn x * α_φ x μ)) := by
  intro α_φ C_fn S_fn
  let S₀ := S.toExterior
  let E_off := offAxisExterior4 S A
  have hE_open : IsOpen E_off := isOpen_offAxisExterior4 S A
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hE_sub_E : E_off ⊆ S₀.exteriorDomain := fun _ hx => hx.1
  have hE_sub_Ω : E_off ⊆ stationaryCylinder4 S₀.Ω₃ := fun _ hx => S₀.Q_sub_Ω₃ hx.1
  -- 1. Smoothness of `α_φ` on `E_off`:
  have hX_pos : ∀ x ∈ E_off, 0 < killingNorm4 A.Z S₀.g x := fun x hx =>
    (((A.spacelike_and_orbit_area_pos_off_axis x hx.1).2.2
      ((mem_offAxisExterior4_iff S A x).mp hx).2).1)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 A.Z S₀.g) E_off := by
    unfold killingNorm4 quadForm4 bilinForm4
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (((A.periodic_flow.killing.smooth a).mono hE_sub_E).mul
        ((S₀.vacuum.smooth a b).mono hE_sub_Ω)).mul
        ((A.periodic_flow.killing.smooth b).mono hE_sub_E)
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
    contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
  have hsp0_maps : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
      S₀.exteriorDomain S₀.exteriorDomain :=
    fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
  have hg0_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b)
        S₀.exteriorDomain :=
    fun a b =>
      ((S₀.vacuum.smooth a b).mono (stationaryCylinder4_mono S₀.Q_sub_Ω₃)).comp
        hsp0_cd.contDiffOn hsp0_maps
  have hZ0_cd : ∀ a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A.Z (spacetimePoint4 0 (spatialProj4 x)) a)
        S₀.exteriorDomain :=
    fun a => (A.periodic_flow.killing.smooth a).comp hsp0_cd.contDiffOn hsp0_maps
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 x))) S₀.exteriorDomain := by
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) S₀.exteriorDomain := by
      unfold bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (contDiffOn_const.mul (hg0_cd a b)).mul (hZ0_cd b)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g
          (spacetimePoint4 0 (spatialProj4 x))) S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (contDiffOn_const.mul (hg0_cd a b)).mul contDiffOn_const
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g
          (spacetimePoint4 0 (spatialProj4 x))) S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((hZ0_cd a).mul (hg0_cd a b)).mul (hZ0_cd b)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  have hOm_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
        (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (W_pot.z_Weyl (spatialProj4 x))) E_off := by
    have hOm_E : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
          (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (W_pot.z_Weyl (spatialProj4 x))) S₀.exteriorDomain := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun p : ℝ × ℝ => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W) p.1 p.2) ∘
          fun x : Vec4 =>
            (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)),
             W_pot.z_Weyl (spatialProj4 x))) S₀.exteriorDomain
      exact (contDiffOn_ekOmegaW G_tw.M_pos (D_out.ε_z * W_pot.a_W)).comp
        (hW_cd.prodMk (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot))
        fun _ hx => orbitArea_add_z_Weyl_sq_pos_on_Q4 S A E_col G_tw D_out W_pot hx
    exact hOm_E.mono hE_sub_E
  have hα_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => α_φ x μ) E_off := by
    intro μ
    have hZlow : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 S₀.g A.Z x μ) E_off :=
      ContDiffOn.sum fun ν _ =>
        ((S₀.vacuum.smooth μ ν).mono hE_sub_Ω).mul
          ((A.periodic_flow.killing.smooth ν).mono hE_sub_E)
    exact (hZlow.div hX_cd fun x hx => ne_of_gt (hX_pos x hx)).sub
      (hOm_cd.mul ((contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot μ).mono hE_sub_E))
  -- 2. Frame pairings `(0, 0, 0, 1)` and closedness of `α_φ` on `E_off`:
  have hα_pair : ∀ x ∈ E_off, ∀ j : Fin 4,
      (∑ μ : Fin 4, α_φ x μ * weylFrameMat4 S A E_col G_tw D_out W_pot x μ j) =
        if j = (3 : Fin 4) then 1 else 0 := by
    intro x hx j
    have hZx_ne : A.Z x ≠ 0 := ((mem_offAxisExterior4_iff S A x).mp hx).2
    have hcov_bilin : ∀ V : Vec4,
        (∑ μ : Fin 4, covectorLower4 S₀.g A.Z x μ * V μ) = bilinForm4 (S₀.g x) V (A.Z x) := by
      intro V
      unfold covectorLower4 bilinForm4
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    obtain ⟨hZZ, hTZ, _⟩ :=
      offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot x hx.1 hZx_ne
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hVρZ, hVzZ, _, _, _⟩ :=
      weylVec_dirDeriv_and_gram_props4 S A E_col G_tw D_out W_pot hx
    obtain ⟨ht0, ht1, ht2, ht3⟩ :=
      weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hx
    have hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 x)) :=
      (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx.1)).2.2 hx.2).2)
    have hOm_eq : ekOmega G_tw.M (D_out.ε_z * W_pot.a_W) (weylRho4 S A x)
        (weylZ4 S A E_col G_tw D_out W_pot x) =
      ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
        (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (W_pot.z_Weyl (spatialProj4 x)) :=
      ekOmega_sqrt_eq_ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W) (le_of_lt hW_pos)
        (W_pot.z_Weyl (spatialProj4 x))
    have hX_ne : killingNorm4 A.Z S₀.g x ≠ 0 := ne_of_gt (hX_pos x hx)
    let om_v := ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
      (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
      (W_pot.z_Weyl (spatialProj4 x))
    have hsplit : ∀ V : Vec4,
        (∑ μ : Fin 4, α_φ x μ * V μ) =
          (bilinForm4 (S₀.g x) V (A.Z x)) / killingNorm4 A.Z S₀.g x -
            om_v * ∑ μ : Fin 4, weylTimeCovec4 S A E_col G_tw D_out W_pot x μ * V μ := by
      intro V
      dsimp only [α_φ, weylAngleCovec4, om_v]
      calc ∑ μ : Fin 4,
            (covectorLower4 S₀.g A.Z x μ / killingNorm4 A.Z S₀.g x -
              om_v * weylTimeCovec4 S A E_col G_tw D_out W_pot x μ) * V μ
          = (∑ μ : Fin 4, covectorLower4 S₀.g A.Z x μ * V μ) / killingNorm4 A.Z S₀.g x -
              om_v * ∑ μ : Fin 4, weylTimeCovec4 S A E_col G_tw D_out W_pot x μ * V μ := by
            simp only [Fin.sum_univ_four]; field_simp [hX_ne]; ring
        _ = (bilinForm4 (S₀.g x) V (A.Z x)) / killingNorm4 A.Z S₀.g x -
              om_v * ∑ μ : Fin 4, weylTimeCovec4 S A E_col G_tw D_out W_pot x μ * V μ := by
            rw [hcov_bilin V]
    fin_cases j
    · simp only [Fin.zero_eta, weylFrameMat4, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      rw [hsplit (stationaryVec4 x), ht0, mul_one]
      change bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) =
        ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) *
          ekOmega G_tw.M (D_out.ε_z * W_pot.a_W) (weylRho4 S A x)
            (weylZ4 S A E_col G_tw D_out W_pot x) at hTZ
      change killingNorm4 A.Z S₀.g x =
        ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) at hZZ
      rw [hTZ, ← hZZ, hOm_eq]
      dsimp only [om_v]; field_simp [hX_ne]; ring
    · simp only [Fin.mk_one, weylFrameMat4, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      rw [hsplit (weylVecRho4 S A E_col G_tw D_out W_pot x), hVρZ, zero_div, ht1,
        mul_zero, sub_zero]
    · simp only [Fin.reduceFinMk, weylFrameMat4, Matrix.of_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]
      rw [hsplit (weylVecZ4 S A E_col G_tw D_out W_pot x), hVzZ, zero_div, ht2,
        mul_zero, sub_zero]
    · simp only [Fin.reduceFinMk, weylFrameMat4, Matrix.of_apply, ↓reduceIte]
      rw [hsplit (A.Z x), ht3, mul_zero, sub_zero]
      change killingNorm4 A.Z S₀.g x / killingNorm4 A.Z S₀.g x = 1
      exact div_self hX_ne
  have hα_closed : ∀ x ∈ E_off, ∀ μ ν : Fin 4,
      pderiv4 μ (fun w => α_φ w ν) x = pderiv4 ν (fun w => α_φ w μ) x :=
    fun x hx μ ν =>
      covec_closed_of_weyl_frame_pairings4 S A E_col G_tw D_out W_pot (3 : Fin 4)
        (fun w hw => hα_pair w hw 0) (fun w hw => hα_pair w hw 1)
        (fun w hw => hα_pair w hw 2) (fun w hw => hα_pair w hw 3) hx μ ν
  -- 3. `C_fn² + S_fn² = 1` and `dC_fn = -S_fn α_φ`, `dS_fn = C_fn α_φ` on `E_off`:
  have hC_cd : ContDiffOn ℝ (⊤ : ℕ∞) C_fn E_off :=
    (((coordCLM4 1).contDiff).comp_contDiffOn hΨ_inv_cd).div (contDiffOn_weylRho4 S A)
      fun _ hx => ne_of_gt (weylRho4_pos_offAxis S A hx)
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_fn E_off :=
    (((coordCLM4 2).contDiff).comp_contDiffOn hΨ_inv_cd).div (contDiffOn_weylRho4 S A)
      fun _ hx => ne_of_gt (weylRho4_pos_offAxis S A hx)
  let H : Vec4 → Vec4 := Ψ_cyl_off ∘ weylToCyl4
  have hwcyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) weylToCyl4 weylHalfSpace4 := by
    have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 weylHalfSpace4
    have hc1 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4
    have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4
    have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 weylHalfSpace4
    have hcos : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => Real.cos (y 3)) weylHalfSpace4 :=
      Real.contDiff_cos.comp_contDiffOn hc3
    have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => Real.sin (y 3)) weylHalfSpace4 :=
      Real.contDiff_sin.comp_contDiffOn hc3
    refine contDiffOn_pi.mpr fun μ => ?_
    fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylToCyl4,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact hc0
    · exact hc1.mul hcos
    · exact hc1.mul hsin
    · exact hc2
  have hwcyl_maps_off : MapsTo weylToCyl4 weylHalfSpace4
      {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2} := by
    intro y hy
    change 0 < ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2
    have : ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 = (y 1) ^ 2 := by
      simp only [weylToCyl4, mkVec4_one, mkVec4_two]
      linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
    rw [this]; exact sq_pos_of_pos hy
  have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) H weylHalfSpace4 :=
    hΨ_cd.comp hwcyl_cd hwcyl_maps_off
  have hH_maps : MapsTo H weylHalfSpace4 E_off := hΨ_maps.comp hwcyl_maps_off
  have hρ_H : ∀ y ∈ weylHalfSpace4, weylRho4 S A (H y) = y 1 := by
    intro y hy
    have hHx : H y ∈ E_off := hH_maps hy
    have hsq := hcoords_sq (H y) hHx
    dsimp only [H, Function.comp_apply] at hsq
    rw [(hweyl_jac y hy).1] at hsq
    have hy2 : ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 = (y 1) ^ 2 := by
      simp only [weylToCyl4, mkVec4_one, mkVec4_two]
      linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
    rw [hy2] at hsq
    have hρ_pos : 0 < weylRho4 S A (H y) := weylRho4_pos_offAxis S A hHx
    have hy_pos : 0 < y 1 := hy
    dsimp only [H, Function.comp_apply] at hρ_pos ⊢
    nlinarith [hsq, hρ_pos, hy_pos]
  have hC_H : ∀ y ∈ weylHalfSpace4, C_fn (H y) = Real.cos (y 3) := by
    intro y hy
    have hy_ne : y 1 ≠ 0 := ne_of_gt hy
    dsimp only [C_fn]
    rw [hρ_H y hy]
    dsimp only [H, Function.comp_apply]
    rw [(hweyl_jac y hy).1]
    simp only [weylToCyl4, mkVec4_one]
    exact mul_div_cancel_left₀ (Real.cos (y 3)) hy_ne
  have hS_H : ∀ y ∈ weylHalfSpace4, S_fn (H y) = Real.sin (y 3) := by
    intro y hy
    have hy_ne : y 1 ≠ 0 := ne_of_gt hy
    dsimp only [S_fn]
    rw [hρ_H y hy]
    dsimp only [H, Function.comp_apply]
    rw [(hweyl_jac y hy).1]
    simp only [weylToCyl4, mkVec4_two]
    exact mul_div_cancel_left₀ (Real.sin (y 3)) hy_ne
  refine ⟨hα_cd, hα_closed, fun x hx => ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := surjOn_weylToCyl4_offAxis (hΨ_inv_maps hx)
  have hHy : H y = x := by
    dsimp only [H, Function.comp_apply]
    rw [hy_eq, hleft_inv x hx]
  have hCS_sq : (C_fn x) ^ 2 + (S_fn x) ^ 2 = 1 := by
    rw [← hHy, hC_H y hy, hS_H y hy]
    exact Real.cos_sq_add_sin_sq (y 3)
  have hC_d : DifferentiableAt ℝ C_fn x :=
    ((hC_cd.contDiffAt (hE_open.mem_nhds hx)).of_le h1_le_top).differentiableAt one_ne_zero
  have hS_d : DifferentiableAt ℝ S_fn x :=
    ((hS_cd.contDiffAt (hE_open.mem_nhds hx)).of_le h1_le_top).differentiableAt one_ne_zero
  have hH_d : DifferentiableAt ℝ H y :=
    ((hH_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le h1_le_top).differentiableAt
      one_ne_zero
  let E_mat := weylFrameMat4 S A E_col G_tw D_out W_pot x
  have hEt_unit : IsUnit E_mat.transpose.det := by
    rw [Matrix.det_transpose]
    exact (weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot hx).2
  have hp_cos_y : ∀ j : Fin 4,
      pderiv4 j (fun w : Vec4 => Real.cos (w 3)) y =
        if j = (3 : Fin 4) then -Real.sin (y 3) else 0 := by
    intro j
    unfold pderiv4
    change (fderiv ℝ (Real.cos ∘ coordCLM4 3) y) (basisVec4 j) =
      if j = (3 : Fin 4) then -Real.sin (y 3) else 0
    rw [((Real.hasDerivAt_cos (y 3)).hasFDerivAt.comp y (coordCLM4 3).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, one_smul, zero_smul]
  have hp_sin_y : ∀ j : Fin 4,
      pderiv4 j (fun w : Vec4 => Real.sin (w 3)) y =
        if j = (3 : Fin 4) then Real.cos (y 3) else 0 := by
    intro j
    unfold pderiv4
    change (fderiv ℝ (Real.sin ∘ coordCLM4 3) y) (basisVec4 j) =
      if j = (3 : Fin 4) then Real.cos (y 3) else 0
    rw [((Real.hasDerivAt_sin (y 3)).hasFDerivAt.comp y (coordCLM4 3).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, one_smul, zero_smul]
  have hC_pderiv : ∀ μ : Fin 4, pderiv4 μ C_fn x = -S_fn x * α_φ x μ := by
    let vC : Vec4 := fun μ => pderiv4 μ C_fn x + S_fn x * α_φ x μ
    have hvC_orth : E_mat.transpose.mulVec vC = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hev : (fun w => C_fn (H w)) =ᶠ[nhds y] fun w => Real.cos (w 3) := by
        filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy] with w hw using hC_H w hw
      have hchain : pderiv4 j (fun w => C_fn (H w)) y =
          ∑ m : Fin 4, pderiv4 m C_fn x * E_mat m j := by
        have h1 := pderiv4_comp_vec4 (by rwa [hHy] : DifferentiableAt ℝ C_fn (H y)) hH_d j
        have hJ := (hweyl_jac y hy).2
        change jacobianMat4 H y = weylFrameMat4 S A E_col G_tw D_out W_pot (H y) at hJ
        rw [hHy] at h1 hJ
        rw [h1, hJ]
      have hcos_j : pderiv4 j (fun w => C_fn (H w)) y =
          if j = (3 : Fin 4) then -S_fn x else 0 := by
        rw [pderiv4_eq_of_eventuallyEq hev j, hp_cos_y j, ← hS_H y hy, hHy]
      rw [hchain] at hcos_j
      have hα_j := hα_pair x hx j
      dsimp only [vC, E_mat] at hcos_j ⊢
      have hlin :
          (∑ m : Fin 4, weylFrameMat4 S A E_col G_tw D_out W_pot x m j *
            (pderiv4 m C_fn x + S_fn x * α_φ x m)) =
          (∑ m : Fin 4, pderiv4 m C_fn x * weylFrameMat4 S A E_col G_tw D_out W_pot x m j) +
            S_fn x * ∑ m : Fin 4, α_φ x m * weylFrameMat4 S A E_col G_tw D_out W_pot x m j := by
        simp only [Fin.sum_univ_four]; ring
      rw [hlin, hcos_j, hα_j]
      by_cases hj : j = 3 <;> simp only [hj, ↓reduceIte, mul_one, mul_zero, add_zero, neg_add_cancel]
    have hvC_0 : vC = 0 := by
      have h := congr_arg (E_mat.transpose⁻¹.mulVec ·) hvC_orth
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hEt_unit, Matrix.one_mulVec] at h
    intro μ
    have hμ := congr_fun hvC_0 μ
    dsimp only [vC, Pi.zero_apply] at hμ
    linarith
  have hS_pderiv : ∀ μ : Fin 4, pderiv4 μ S_fn x = C_fn x * α_φ x μ := by
    let vS : Vec4 := fun μ => pderiv4 μ S_fn x - C_fn x * α_φ x μ
    have hvS_orth : E_mat.transpose.mulVec vS = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hev : (fun w => S_fn (H w)) =ᶠ[nhds y] fun w => Real.sin (w 3) := by
        filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy] with w hw using hS_H w hw
      have hchain : pderiv4 j (fun w => S_fn (H w)) y =
          ∑ m : Fin 4, pderiv4 m S_fn x * E_mat m j := by
        have h1 := pderiv4_comp_vec4 (by rwa [hHy] : DifferentiableAt ℝ S_fn (H y)) hH_d j
        have hJ := (hweyl_jac y hy).2
        change jacobianMat4 H y = weylFrameMat4 S A E_col G_tw D_out W_pot (H y) at hJ
        rw [hHy] at h1 hJ
        rw [h1, hJ]
      have hsin_j : pderiv4 j (fun w => S_fn (H w)) y =
          if j = (3 : Fin 4) then C_fn x else 0 := by
        rw [pderiv4_eq_of_eventuallyEq hev j, hp_sin_y j, ← hC_H y hy, hHy]
      rw [hchain] at hsin_j
      have hα_j := hα_pair x hx j
      dsimp only [vS, E_mat] at hsin_j ⊢
      have hlin :
          (∑ m : Fin 4, weylFrameMat4 S A E_col G_tw D_out W_pot x m j *
            (pderiv4 m S_fn x - C_fn x * α_φ x m)) =
          (∑ m : Fin 4, pderiv4 m S_fn x * weylFrameMat4 S A E_col G_tw D_out W_pot x m j) -
            C_fn x * ∑ m : Fin 4, α_φ x m * weylFrameMat4 S A E_col G_tw D_out W_pot x m j := by
        simp only [Fin.sum_univ_four]; ring
      rw [hlin, hsin_j, hα_j]
      by_cases hj : j = 3 <;> simp only [hj, ↓reduceIte, mul_one, mul_zero, sub_self]
    have hvS_0 : vS = 0 := by
      have h := congr_arg (E_mat.transpose⁻¹.mulVec ·) hvS_orth
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hEt_unit, Matrix.one_mulVec] at h
    intro μ
    have hμ := congr_fun hvS_0 μ
    dsimp only [vS, Pi.zero_apply] at hμ
    linarith
  exact ⟨hCS_sq, hC_pderiv, hS_pderiv⟩


private lemma rot23_relative_angle_oneForm_exists4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q_ax : Vec3} (hq_ax_Q : q_ax ∈ S.toExterior.Q)
    (hZ_ax : A.Z (spacetimePoint4 0 q_ax) = 0)
    (C_ax : StationaryRot23BochnerChart4 S A E_col q_ax)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ C_ax.δ)
    (hΦ_maps_E : MapsTo C_ax.Φ_chart (rot23Box4 δ₀) S.toExterior.exteriorDomain)
    {Ω_W : Vec4 → ℝ}
    (hΩW_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ω_W (rot23Box4 δ₀))
    (hΩW0_pos : 0 < Ω_W 0)
    (hW_fac : ∀ z ∈ rot23Box4 δ₀,
      orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
        (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) =
        ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z) :
    ∃ (δ₁ : ℝ) (ω_rel : Vec4 → Vec4),
      0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      (∀ z ∈ rot23Box4 δ₁, 0 < Ω_W z) ∧
      (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ω_rel z b) (rot23Box4 δ₁)) ∧
      ∀ z ∈ {w ∈ rot23Box4 δ₁ | 0 < (w 2) ^ 2 + (w 3) ^ 2}, ∀ b : Fin 4,
        (∑ μ : Fin 4,
          weylAngleCovec4 S A E_col G_tw D_out W_pot (C_ax.Φ_chart z) μ *
            jacobianMat4 C_ax.Φ_chart z μ b) -
          rot23Vec4 z b / ((z 2) ^ 2 + (z 3) ^ 2) =
        ω_rel z b := by
  let S₀ := S.toExterior
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hB₀_sub : rot23Box4 δ₀ ⊆ rot23Box4 C_ax.δ := fun _ ⟨h0, h1, h23⟩ =>
    ⟨lt_of_lt_of_le h0 hδ₀_le, lt_of_lt_of_le h1 hδ₀_le,
      lt_of_lt_of_le h23 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  let Uext := stationaryCylinder4 E_col.W_ext
  let h : Sym2Field4 := pullbackSym2_4 C_ax.Φ_chart S₀.g
  obtain ⟨hh_lor, hh_rot⟩ := C_ax.pullback_metric
  let W_ch : Vec4 → ℝ := fun z => ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z
  have hWch_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_ch (rot23Box4 δ₀) :=
    (((contDiffOn_coord4 2 _).pow 2).add ((contDiffOn_coord4 3 _).pow 2)).mul hΩW_cd
  let z_ch : Vec4 → ℝ := fun z => W_pot.z_Weyl (spatialProj4 (C_ax.Φ_chart z))
  have hzch_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_ch (rot23Box4 δ₀) :=
    (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).comp
      (C_ax.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_E
  have hpair_pos : ∀ z ∈ rot23Box4 δ₀, 0 < W_ch z + (z_ch z) ^ 2 := by
    intro z hz
    dsimp only [W_ch, z_ch]
    rw [← hW_fac z hz]
    exact orbitArea_add_z_Weyl_sq_pos_on_Q4 S A E_col G_tw D_out W_pot (hΦ_maps_E hz)
  let FX_ch : Vec4 → ℝ := fun z => ekXFactorW G_tw.M (W_ch z) (z_ch z)
  have hFX_cd : ContDiffOn ℝ (⊤ : ℕ∞) FX_ch (rot23Box4 δ₀) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2) ∘ fun z => (W_ch z, z_ch z)) (rot23Box4 δ₀)
    exact (contDiffOn_ekXFactorW G_tw.M_pos).comp (hWch_cd.prodMk hzch_cd) hpair_pos
  let D_ch : Vec4 → ℝ := fun z => Ω_W z * FX_ch z
  have hD_cd : ContDiffOn ℝ (⊤ : ℕ∞) D_ch (rot23Box4 δ₀) := hΩW_cd.mul hFX_cd
  have hD0_pos : 0 < D_ch 0 := by
    dsimp only [D_ch, FX_ch, W_ch, z_ch]
    have hW0 : ((0 : Vec4) 2 ^ 2 + (0 : Vec4) 3 ^ 2) * Ω_W 0 = 0 := by
      simp only [Pi.zero_apply, zero_pow two_ne_zero, add_zero, zero_mul]
    have hz0 : W_pot.z_Weyl (spatialProj4 (C_ax.Φ_chart 0)) = W_pot.z_Weyl q_ax := by
      rw [C_ax.Φ_chart_zero, spatialProj4_spacetimePoint4]
    rw [hW0, hz0]
    exact mul_pos hΩW0_pos
      (ekXFactorW_zero_pos G_tw.M_pos (W_pot.axis_z_Weyl_ne_zero q_ax hq_ax_Q hZ_ax))
  have h0_B₀ : (0 : Vec4) ∈ rot23Box4 δ₀ := zero_mem_rot23Box4 hδ₀_pos
  have hev_pos : ∀ᶠ z in nhds (0 : Vec4),
      z ∈ rot23Box4 δ₀ ∧ 0 < Ω_W z ∧ 0 < D_ch z := by
    filter_upwards [(isOpen_rot23Box4 δ₀).mem_nhds h0_B₀,
      (hΩW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).eventually
        (lt_mem_nhds hΩW0_pos),
      (hD_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).eventually
        (lt_mem_nhds hD0_pos)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hev_pos
  let δ₁ : ℝ := min δ₀ (r₁ / 3)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by linarith)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hB₁_sub_₀ : rot23Box4 δ₁ ⊆ rot23Box4 δ₀ := fun _ ⟨h0, h1, h23⟩ =>
    ⟨lt_of_lt_of_le h0 hδ₁_le, lt_of_lt_of_le h1 hδ₁_le,
      lt_of_lt_of_le h23 (pow_le_pow_left₀ (le_of_lt hδ₁_pos) hδ₁_le 2)⟩
  have hB₁_sub_C : rot23Box4 δ₁ ⊆ rot23Box4 C_ax.δ := hB₁_sub_₀.trans hB₀_sub
  have hB₁_ball : ∀ z ∈ rot23Box4 δ₁, z ∈ Metric.ball (0 : Vec4) r₁ :=
    fun _ hz => dist_zero_lt_of_mem_rot23Box4 hδ₁_pos hr₁_pos
      ((min_le_right _ _).trans_lt (by linarith)) hz
  have hΩ_pos₁ : ∀ z ∈ rot23Box4 δ₁, 0 < Ω_W z := fun z hz => (hr₁_sub (hB₁_ball z hz)).2.1
  have hD_pos₁ : ∀ z ∈ rot23Box4 δ₁, 0 < D_ch z := fun z hz => (hr₁_sub (hB₁_ball z hz)).2.2
  -- Hadamard factorization of `β_Z · 0`, `β_Z · 1`, and `A_rad`:
  have hbilin_rot : ∀ (θ : ℝ) {z : Vec4}, z ∈ rot23Box4 C_ax.δ → ∀ u v : Vec4,
      bilinForm4 (h (rot23Map4 θ z)) ((rot23Mat4 θ).mulVec u) ((rot23Mat4 θ).mulVec v) =
        bilinForm4 (h z) u v := by
    intro θ z hz u v
    have h1 := bilinForm4_pullback_mulVec_eq (rot23Map4 θ) h z u v
    rw [jacobianMat4_rot23Map4] at h1
    rw [← h1, hh_rot θ z hz]
  have hrot_vec_mul : ∀ (θ : ℝ) (z : Vec4),
      (rot23Mat4 θ).mulVec (rot23Vec4 z) = rot23Vec4 (rot23Map4 θ z) := by
    intro θ z
    rw [← rot23Map4_eq_mulVec]
    ext μ; fin_cases μ <;>
      simp only [rot23Vec4, rot23Map4,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  let β_Z : Vec4 → Fin 4 → ℝ := fun z a => bilinForm4 (h z) (basisVec4 a) (rot23Vec4 z)
  have hβ_eq : ∀ z : Vec4, ∀ a : Fin 4, β_Z z a = -(z 3) * h z a 2 + (z 2) * h z a 3 := by
    intro z a
    unfold β_Z bilinForm4
    fin_cases a <;>
      simp only [Fin.sum_univ_four, basisVec4_apply, rot23Vec4,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hβ_cd : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β_Z z a) (rot23Box4 δ₁) := by
    intro a
    have heq : (fun z => β_Z z a) = fun z => -(z 3) * h z a 2 + (z 2) * h z a 3 :=
      funext fun z => hβ_eq z a
    rw [heq]
    exact (((contDiffOn_coord4 3 _).neg).mul ((hh_lor.smooth a 2).mono hB₁_sub_C)).add
      ((contDiffOn_coord4 2 _).mul ((hh_lor.smooth a 3).mono hB₁_sub_C))
  have hβ0_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₁, β_Z (rot23Map4 θ z) 0 = β_Z z 0 := by
    intro θ z hz
    have he0 : (rot23Mat4 θ).mulVec (basisVec4 0) = basisVec4 0 := by
      rw [← rot23Map4_eq_mulVec]
      ext μ; fin_cases μ <;>
        simp only [rot23Map4, basisVec4_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero]
    dsimp only [β_Z]
    have h1 := hbilin_rot θ (hB₁_sub_C hz) (basisVec4 0) (rot23Vec4 z)
    rwa [he0, hrot_vec_mul θ z] at h1
  have hβ1_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₁, β_Z (rot23Map4 θ z) 1 = β_Z z 1 := by
    intro θ z hz
    have he1 : (rot23Mat4 θ).mulVec (basisVec4 1) = basisVec4 1 := by
      rw [← rot23Map4_eq_mulVec]
      ext μ; fin_cases μ <;>
        simp only [rot23Map4, basisVec4_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero]
    dsimp only [β_Z]
    have h1 := hbilin_rot θ (hB₁_sub_C hz) (basisVec4 1) (rot23Vec4 z)
    rwa [he1, hrot_vec_mul θ z] at h1
  obtain ⟨_, Ω_M0, _, hΩM0_cd, hM0_fac, _⟩ :=
    rot23_hadamard_factorization4 (hβ_cd 0) hβ0_rot
      (fun z _ hz2 hz3 => by rw [hβ_eq, hz2, hz3]; ring)
  obtain ⟨_, Ω_M1, _, hΩM1_cd, hM1_fac, _⟩ :=
    rot23_hadamard_factorization4 (hβ_cd 1) hβ1_rot
      (fun z _ hz2 hz3 => by rw [hβ_eq, hz2, hz3]; ring)
  let A_rad : Vec4 → ℝ := fun z => z 2 * β_Z z 2 + z 3 * β_Z z 3
  have hArad_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_rad (rot23Box4 δ₁) :=
    ((contDiffOn_coord4 2 _).mul (hβ_cd 2)).add ((contDiffOn_coord4 3 _).mul (hβ_cd 3))
  have hArad_bilin : ∀ z : Vec4, A_rad z = bilinForm4 (h z) ![0, 0, z 2, z 3] (rot23Vec4 z) := by
    intro z
    dsimp only [A_rad]
    rw [hβ_eq z 2, hβ_eq z 3]
    unfold bilinForm4
    simp only [Fin.sum_univ_four, rot23Vec4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hArad_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₁, A_rad (rot23Map4 θ z) = A_rad z := by
    intro θ z hz
    have hrad_mul : (rot23Mat4 θ).mulVec ![0, 0, z 2, z 3] =
        ![0, 0, (rot23Map4 θ z) 2, (rot23Map4 θ z) 3] := by
      rw [← rot23Map4_eq_mulVec]
      ext μ; fin_cases μ <;>
        simp only [rot23Map4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
    rw [hArad_bilin, hArad_bilin]
    have h1 := hbilin_rot θ (hB₁_sub_C hz) ![0, 0, z 2, z 3] (rot23Vec4 z)
    rwa [hrad_mul, hrot_vec_mul θ z] at h1
  obtain ⟨_, Ω_rad, _, hΩrad_cd, hArad_fac, _⟩ :=
    rot23_hadamard_factorization4 hArad_cd hArad_rot
      (fun z _ hz2 hz3 => by dsimp only [A_rad]; rw [hz2, hz3]; ring)
  have hΩrad_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₁, Ω_rad (rot23Map4 θ z) = Ω_rad z := by
    intro θ
    apply eq_on_rot23Box4_of_continuousOn_and_eq_punctured
      (hΩrad_cd.continuousOn.comp (contDiff_rot23Map4 θ).continuous.continuousOn
        fun _ hw => rot23Map4_mem_rot23Box4 θ hw)
      hΩrad_cd.continuousOn
    rintro z ⟨hz, hpos⟩
    have hrz : rot23Map4 θ z ∈ rot23Box4 δ₁ := rot23Map4_mem_rot23Box4 θ hz
    have hr2_eq : ((rot23Map4 θ z) 2) ^ 2 + ((rot23Map4 θ z) 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      simp only [rot23Map4, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination ((z 2) ^ 2 + (z 3) ^ 2) * Real.cos_sq_add_sin_sq θ
    have h1 := (hArad_fac (rot23Map4 θ z) hrz).2.2
    rw [hArad_rot θ z hz, hr2_eq, (hArad_fac z hz).2.2] at h1
    change Ω_rad (rot23Map4 θ z) = Ω_rad z
    exact (mul_left_cancel₀ (ne_of_gt hpos) h1).symm
  have hΩrad_zero : ∀ z ∈ rot23Box4 δ₁, z 2 = 0 → z 3 = 0 → Ω_rad z = 0 := by
    intro z hz hz2 hz3
    have hz_C : z ∈ rot23Box4 C_ax.δ := hB₁_sub_C hz
    have hsym_z : ∀ a b : Fin 4, h z a b = h z b a := fun a b => by
      have := congr_fun (congr_fun (hh_lor.lorentzian z hz_C).symm b) a
      simpa only [Matrix.transpose_apply] using this
    have h23_0 : h z 2 3 = 0 := by
      have hrz : rot23Map4 (Real.pi / 2) z = z := by
        ext μ; fin_cases μ <;>
          simp only [rot23Map4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, hz2, hz3, zero_mul, sub_zero, add_zero]
      have he2 : (rot23Mat4 (Real.pi / 2)).mulVec (basisVec4 2) = basisVec4 3 := by
        rw [← rot23Map4_eq_mulVec]
        ext μ; fin_cases μ <;>
          simp only [rot23Map4, basisVec4_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons] <;> ring
      have he3 : (rot23Mat4 (Real.pi / 2)).mulVec (basisVec4 3) = -basisVec4 2 := by
        rw [← rot23Map4_eq_mulVec]
        ext μ; fin_cases μ <;>
          simp only [rot23Map4, basisVec4_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
            Pi.neg_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring
      have hb := hbilin_rot (Real.pi / 2) hz_C (basisVec4 2) (basisVec4 3)
      rw [hrz, he2, he3] at hb
      unfold bilinForm4 at hb
      simp only [Fin.sum_univ_four, Pi.neg_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, one_mul, zero_mul, mul_neg, add_zero, zero_add] at hb
      linarith [hsym_z 2 3, hb]
    let γ : ℝ → Vec4 := fun s => z + s • basisVec4 2
    have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_eq : ∀ s ∈ Ioo (0 : ℝ) δ₁, Ω_rad (γ s) = h (γ s) 2 3 := by
      intro s ⟨hs_pos, hs_lt⟩
      have hc0 : (γ s) 0 = z 0 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      have hc1 : (γ s) 1 = z 1 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
      have hc2 : (γ s) 2 = s := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte,
          smul_eq_mul, mul_one, hz2, zero_add]
      have hc3 : (γ s) 3 = 0 := by
        simp only [γ, Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero, hz3]
      have hγ_B₁ : γ s ∈ rot23Box4 δ₁ := by
        refine ⟨by rw [hc0]; exact hz.1, by rw [hc1]; exact hz.2.1, ?_⟩
        rw [hc2, hc3, zero_pow two_ne_zero, add_zero]
        exact pow_lt_pow_left₀ hs_lt (le_of_lt hs_pos) two_ne_zero
      have hf1 := (hArad_fac (γ s) hγ_B₁).2.2
      have hf2 : A_rad (γ s) = s ^ 2 * h (γ s) 2 3 := by
        dsimp only [A_rad]; rw [hβ_eq (γ s) 2, hβ_eq (γ s) 3, hc2, hc3]; ring
      rw [hf2, hc2, hc3, zero_pow two_ne_zero, add_zero] at hf1
      exact (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hs_pos)) hf1).symm
    have hlim1 : Tendsto (Ω_rad ∘ γ) (nhdsWithin 0 (Ioi 0)) (nhds (Ω_rad z)) := by
      have hat : ContinuousAt (Ω_rad ∘ γ) 0 :=
        ContinuousAt.comp (hγ0.symm ▸ hΩrad_cd.continuousOn.continuousAt
          ((isOpen_rot23Box4 δ₁).mem_nhds hz)) hγ_cont.continuousAt
      have h0 : (Ω_rad ∘ γ) 0 = Ω_rad z := by dsimp only [Function.comp_apply]; rw [hγ0]
      rw [← h0]; exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto ((fun w => h w 2 3) ∘ γ) (nhdsWithin 0 (Ioi 0)) (nhds (h z 2 3)) := by
      have hat : ContinuousAt ((fun w => h w 2 3) ∘ γ) 0 :=
        ContinuousAt.comp (hγ0.symm ▸ (hh_lor.smooth 2 3).continuousOn.continuousAt
          ((isOpen_rot23Box4 C_ax.δ).mem_nhds hz_C)) hγ_cont.continuousAt
      have h0 : ((fun w => h w 2 3) ∘ γ) 0 = h z 2 3 := by
        dsimp only [Function.comp_apply]; rw [hγ0]
      rw [← h0]; exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (Ω_rad ∘ γ) =ᶠ[nhdsWithin 0 (Ioi 0)] ((fun w => h w 2 3) ∘ γ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with s hs using hγ_eq s hs
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact (tendsto_nhds_unique (hlim1.congr' hev) hlim2).trans h23_0
  obtain ⟨_, Ξ_rad, _, hΞ_cd, hΩrad_fac, _⟩ :=
    rot23_hadamard_factorization4 hΩrad_cd hΩrad_rot hΩrad_zero
  -- Define `ω_rel` globally on `rot23Box4 δ₁`:
  let om_ch : Vec4 → ℝ := fun z => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W) (W_ch z) (z_ch z)
  have hom_cd : ContDiffOn ℝ (⊤ : ℕ∞) om_ch (rot23Box4 δ₁) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W) p.1 p.2) ∘
        fun z => (W_ch z, z_ch z)) (rot23Box4 δ₁)
    exact (contDiffOn_ekOmegaW G_tw.M_pos (D_out.ε_z * W_pot.a_W)).comp
      ((hWch_cd.mono hB₁_sub_₀).prodMk (hzch_cd.mono hB₁_sub_₀))
      fun z hz => hpair_pos z (hB₁_sub_₀ hz)
  let α_t_pb : Vec4 → Fin 4 → ℝ := fun z b =>
    ∑ μ : Fin 4,
      weylTimeCovec4 S A E_col G_tw D_out W_pot (C_ax.Φ_chart z) μ *
        jacobianMat4 C_ax.Φ_chart z μ b
  have hαt_pb_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => α_t_pb z b) (rot23Box4 δ₁) := by
    intro b
    exact ContDiffOn.sum fun μ _ =>
      ((contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot μ).comp
        (C_ax.Φ_chart_smooth.mono hB₁_sub_C) (fun z hz => hΦ_maps_E (hB₁_sub_₀ hz))).mul
        ((contDiffOn_pderiv4_top b (isOpen_rot23Box4 C_ax.δ)
          ((coordCLM4 μ).contDiff.comp_contDiffOn C_ax.Φ_chart_smooth)).mono hB₁_sub_C)
  let q_num : Vec4 → Fin 4 → ℝ := fun z b =>
    match b with
    | 0 => Ω_M0 z
    | 1 => Ω_M1 z
    | 2 => z 2 * Ξ_rad z
    | 3 => z 3 * Ξ_rad z
  let ω_rel : Vec4 → Vec4 := fun z b => q_num z b / D_ch z - om_ch z * α_t_pb z b
  have hω_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ω_rel z b) (rot23Box4 δ₁) := by
    intro b
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => q_num z b) (rot23Box4 δ₁) := by
      fin_cases b
      · exact hΩM0_cd
      · exact hΩM1_cd
      · exact (contDiffOn_coord4 2 _).mul hΞ_cd
      · exact (contDiffOn_coord4 3 _).mul hΞ_cd
    exact (hq_cd.div (hD_cd.mono hB₁_sub_₀) fun z hz => ne_of_gt (hD_pos₁ z hz)).sub
      (hom_cd.mul (hαt_pb_cd b))
  refine ⟨δ₁, ω_rel, hδ₁_pos, hδ₁_le, hΩ_pos₁, hω_cd, ?_⟩
  rintro z ⟨hz_B₁, hr2_pos⟩ b
  have hz_₀ : z ∈ rot23Box4 δ₀ := hB₁_sub_₀ hz_B₁
  have hz_C : z ∈ rot23Box4 C_ax.δ := hB₁_sub_C hz_B₁
  have hx_E : C_ax.Φ_chart z ∈ S₀.exteriorDomain := hΦ_maps_E hz_₀
  have hx0_E : spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z)) ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
  have hZext_st : E_col.Z_ext (C_ax.Φ_chart z) = A.Z (C_ax.Φ_chart z) := by
    have hx_Uext : C_ax.Φ_chart z ∈ Uext := C_ax.Φ_chart_maps hz_C
    have hx0_Uext : spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z)) ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hx_Uext
    have hst : C_ax.Φ_chart z =
        stationaryFlow4 ((C_ax.Φ_chart z) 0)
          (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have h1 : E_col.Z_ext (C_ax.Φ_chart z) =
        E_col.Z_ext (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) := by
      ext μ
      rw [← E_col.periodic_flow.flow_generator _ hx_Uext μ,
          ← E_col.periodic_flow.flow_generator _ hx0_Uext μ]
      have hfl : (fun τ : ℝ => E_col.Φ_ext τ (C_ax.Φ_chart z) μ) =
          fun τ : ℝ => E_col.Φ_ext τ (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) μ +
            (((C_ax.Φ_chart z) 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [E_col.periodic_flow.flow_stationary τ _ _ hx0_Uext, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have h2 : A.Z (C_ax.Φ_chart z) =
        A.Z (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart z) μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) μ +
            (((C_ax.Φ_chart z) 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    rw [h1, h2, E_col.agrees_Z_on_Q _ hx0_E]
  have hZ_ne : A.Z (C_ax.Φ_chart z) ≠ 0 := by
    rw [← hZext_st]
    intro h0
    obtain ⟨hz2, hz3⟩ := (C_ax.axis_iff z hz_C).mp h0
    rw [hz2, hz3] at hr2_pos
    norm_num at hr2_pos
  have hpush_Z : (jacobianMat4 C_ax.Φ_chart z).mulVec (rot23Vec4 z) = A.Z (C_ax.Φ_chart z) :=
    (C_ax.push_rot23 z hz_C).trans hZext_st
  have hcov_pb : ∀ a : Fin 4,
      (∑ μ : Fin 4, covectorLower4 S₀.g A.Z (C_ax.Φ_chart z) μ *
        jacobianMat4 C_ax.Φ_chart z μ a) = β_Z z a := by
    intro a
    have h1 := bilinForm4_pullback_mulVec_eq C_ax.Φ_chart S₀.g z (basisVec4 a) (rot23Vec4 z)
    have hJ_e : (jacobianMat4 C_ax.Φ_chart z).mulVec (basisVec4 a) =
        fun μ => jacobianMat4 C_ax.Φ_chart z μ a := by
      ext μ; simp only [Matrix.mulVec, dotProduct, basisVec4_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hpush_Z, hJ_e] at h1
    dsimp only [β_Z]
    rw [h1]
    unfold covectorLower4 bilinForm4
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hX_eq : killingNorm4 A.Z S₀.g (C_ax.Φ_chart z) = ((z 2) ^ 2 + (z 3) ^ 2) * D_ch z := by
    have h1 := (offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot
      (C_ax.Φ_chart z) hx_E hZ_ne).1
    change killingNorm4 A.Z S₀.g (C_ax.Φ_chart z) =
      ekErnstX G_tw.M
        (Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
          (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z)))))
        (z_ch z) at h1
    rw [hW_fac z hz_₀] at h1
    have hW_nn : 0 ≤ W_ch z := mul_nonneg (by positivity) (le_of_lt (hΩ_pos₁ z hz_B₁))
    rw [h1, show ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z = W_ch z from rfl,
        ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M hW_nn (z_ch z)]
    dsimp only [W_ch, D_ch, FX_ch]; ring
  have hTang : -(z 3) * β_Z z 2 + z 2 * β_Z z 3 = ((z 2) ^ 2 + (z 3) ^ 2) * D_ch z := by
    have h1 := bilinForm4_pullback_mulVec_eq C_ax.Φ_chart S₀.g z (rot23Vec4 z) (rot23Vec4 z)
    rw [hpush_Z] at h1
    have hl : bilinForm4 (h z) (rot23Vec4 z) (rot23Vec4 z) = -(z 3) * β_Z z 2 + z 2 * β_Z z 3 := by
      rw [hβ_eq z 2, hβ_eq z 3]
      unfold bilinForm4
      simp only [Fin.sum_univ_four, rot23Vec4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [← hl, h1]; exact hX_eq
  let M_vec : Fin 4 → ℝ := fun a => β_Z z a - D_ch z * rot23Vec4 z a
  have hM_eq : ∀ a : Fin 4, M_vec a = ((z 2) ^ 2 + (z 3) ^ 2) * q_num z a := by
    have hArad_M : z 2 * M_vec 2 + z 3 * M_vec 3 =
        ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 * Ξ_rad z := by
      have h1 : z 2 * M_vec 2 + z 3 * M_vec 3 = A_rad z := by
        dsimp only [M_vec, A_rad, rot23Vec4]
        simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [h1, (hArad_fac z hz_B₁).2.2, (hΩrad_fac z hz_B₁).2.2]; ring
    have hTang_M : -(z 3) * M_vec 2 + z 2 * M_vec 3 = 0 := by
      dsimp only [M_vec, rot23Vec4]
      simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith [hTang]
    have hr2_ne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := ne_of_gt hr2_pos
    intro a; fin_cases a
    · dsimp only [M_vec, q_num, rot23Vec4]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_zero, sub_zero]
      exact (hM0_fac z hz_B₁).2.2
    · dsimp only [M_vec, q_num, rot23Vec4]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero]
      exact (hM1_fac z hz_B₁).2.2
    · simp only [Fin.reduceFinMk, q_num]
      apply mul_left_cancel₀ hr2_ne
      linear_combination z 2 * hArad_M - z 3 * hTang_M
    · simp only [Fin.reduceFinMk, q_num]
      apply mul_left_cancel₀ hr2_ne
      linear_combination z 3 * hArad_M + z 2 * hTang_M
  have hr2_ne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := ne_of_gt hr2_pos
  have hD_ne : D_ch z ≠ 0 := ne_of_gt (hD_pos₁ z hz_B₁)
  have hX_ne : killingNorm4 A.Z S₀.g (C_ax.Φ_chart z) ≠ 0 := by
    rw [hX_eq]; exact mul_ne_zero hr2_ne hD_ne
  have hsum_α :
      (∑ μ : Fin 4,
        weylAngleCovec4 S A E_col G_tw D_out W_pot (C_ax.Φ_chart z) μ *
          jacobianMat4 C_ax.Φ_chart z μ b) =
      β_Z z b / (((z 2) ^ 2 + (z 3) ^ 2) * D_ch z) - om_ch z * α_t_pb z b := by
    unfold weylAngleCovec4
    have hOm_eq :
        ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
          (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
            (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))))
          (W_pot.z_Weyl (spatialProj4 (C_ax.Φ_chart z))) = om_ch z := by
      dsimp only [om_ch, W_ch, z_ch]
      rw [hW_fac z hz_₀]
    rw [hOm_eq]
    calc ∑ μ : Fin 4,
          (covectorLower4 S₀.g A.Z (C_ax.Φ_chart z) μ / killingNorm4 A.Z S₀.g (C_ax.Φ_chart z) -
            om_ch z * weylTimeCovec4 S A E_col G_tw D_out W_pot (C_ax.Φ_chart z) μ) *
            jacobianMat4 C_ax.Φ_chart z μ b
        = (∑ μ : Fin 4,
            covectorLower4 S₀.g A.Z (C_ax.Φ_chart z) μ * jacobianMat4 C_ax.Φ_chart z μ b) /
            killingNorm4 A.Z S₀.g (C_ax.Φ_chart z) -
          om_ch z * α_t_pb z b := by
          dsimp only [α_t_pb]
          simp only [Fin.sum_univ_four]; field_simp [hX_ne]; ring
      _ = β_Z z b / (((z 2) ^ 2 + (z 3) ^ 2) * D_ch z) - om_ch z * α_t_pb z b := by
          rw [hcov_pb b, hX_eq]
  rw [hsum_α]
  dsimp only [ω_rel]
  have hq_rel := hM_eq b
  dsimp only [M_vec] at hq_rel
  field_simp [hr2_ne, hD_ne]
  linarith [hq_rel]

private lemma bochner_axis_chart_weylCyl_factorization4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {τ_glob : Vec3 → ℝ} (hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ_glob S.toExterior.Q)
    {Ψ_cyl_inv_off Ψ_cyl_off : Vec4 → Vec4}
    (hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv_off (offAxisExterior4 S A))
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_inv_maps : MapsTo Ψ_cyl_inv_off (offAxisExterior4 S A)
      {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_maps : MapsTo Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2}
      (offAxisExterior4 S A))
    (hleft_inv : ∀ x ∈ offAxisExterior4 S A, Ψ_cyl_off (Ψ_cyl_inv_off x) = x)
    (hcoords_off : ∀ x ∈ offAxisExterior4 S A,
      (Ψ_cyl_inv_off x) 0 = x 0 + τ_glob (spatialProj4 x) ∧
      (Ψ_cyl_inv_off x) 3 = W_pot.z_Weyl (spatialProj4 x) ∧
      ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 = (weylRho4 S A x) ^ 2)
    (hweyl_jac : ∀ y ∈ weylHalfSpace4,
      Ψ_cyl_inv_off (Ψ_cyl_off (weylToCyl4 y)) = weylToCyl4 y ∧
      jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y =
        weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_cyl_off (weylToCyl4 y)))
    {q_ax : Vec3} (hq_ax_Q : q_ax ∈ S.toExterior.Q)
    (hZ_ax : A.Z (spacetimePoint4 0 q_ax) = 0)
    (C_ax : StationaryRot23BochnerChart4 S A E_col q_ax) :
    let Ψ_cyl_inv : Vec4 → Vec4 := fun x =>
      if A.Z x = 0 then
        mkVec4 (x 0 + τ_glob (spatialProj4 x)) 0 0 (W_pot.z_Weyl (spatialProj4 x))
      else
        Ψ_cyl_inv_off x
    ∃ (δ₁ : ℝ) (F_ch : Vec4 → Vec4),
      0 < δ₁ ∧ δ₁ ≤ C_ax.δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_ch (rot23Box4 δ₁) ∧
      (∀ z ∈ rot23Box4 δ₁, Ψ_cyl_inv (C_ax.Φ_chart z) = F_ch z) ∧
      IsUnit (jacobianMat4 F_ch 0).det := by
  intro Ψ_cyl_inv
  let S₀ := S.toExterior
  let E_off := offAxisExterior4 S A
  have hE_open : IsOpen E_off := isOpen_offAxisExterior4 S A
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h2_le_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  -- 1. Shrink `rot23Box4 C_ax.δ` to `rot23Box4 δ₀` mapped into `S₀.exteriorDomain` and factor `W_4`:
  let W_4 : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
  let W_ch : Vec4 → ℝ := W_4 ∘ C_ax.Φ_chart
  obtain ⟨δ₀, _, Ω_W, hδ₀_pos, hδ₀_le, hB₀_sub, hΦ_maps_E, _, _,
      hZext_st_eq, _, _, hΩW_cd, hW_fac, _, hΩW0_pos⟩ :=
    exists_axis_orbit_area_factorization4 S A E_col hq_ax_Q hZ_ax C_ax
  have hW_eq : ∀ z ∈ rot23Box4 δ₀, W_ch z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_W z :=
    fun z hz => (hW_fac z hz).2.2
  -- 2. Smooth relative angular 1-form `ω_rel` on `rot23Box4 δ₁`:
  obtain ⟨δ₁, ω_rel, hδ₁_pos, hδ₁_le, hΩ_pos₁, hω_cd, hω_rel_eq⟩ :=
    rot23_relative_angle_oneForm_exists4 S A E_col G_tw D_out W_pot hq_ax_Q hZ_ax C_ax
      hδ₀_pos hδ₀_le hΦ_maps_E hΩW_cd hΩW0_pos hW_eq
  have hB₁_sub_₀ : rot23Box4 δ₁ ⊆ rot23Box4 δ₀ := fun _ ⟨h0, h1, h23⟩ =>
    ⟨lt_of_lt_of_le h0 hδ₁_le, lt_of_lt_of_le h1 hδ₁_le,
      lt_of_lt_of_le h23 (pow_le_pow_left₀ (le_of_lt hδ₁_pos) hδ₁_le 2)⟩
  have hB₁_sub_C : rot23Box4 δ₁ ⊆ rot23Box4 C_ax.δ := hB₁_sub_₀.trans hB₀_sub
  let P_box : Set Vec4 := {z ∈ rot23Box4 δ₁ | 0 < (z 2) ^ 2 + (z 3) ^ 2}
  have hP_open : IsOpen P_box :=
    (isOpen_rot23Box4 δ₁).inter
      (isOpen_Ioi.preimage (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2)))
  have hZ_iff_axis : ∀ z ∈ rot23Box4 δ₁,
      A.Z (C_ax.Φ_chart z) = 0 ↔ (z 2 = 0 ∧ z 3 = 0) := by
    intro z hz
    have hz_C : z ∈ rot23Box4 C_ax.δ := hB₁_sub_C hz
    have hx_E : C_ax.Φ_chart z ∈ S₀.exteriorDomain := hΦ_maps_E (hB₁_sub_₀ hz)
    have hx0_E : spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z)) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
    have hst : C_ax.Φ_chart z =
        stationaryFlow4 ((C_ax.Φ_chart z) 0)
          (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hZA : A.Z (C_ax.Φ_chart z) =
        A.Z (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart z) μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 (C_ax.Φ_chart z))) μ +
            (((C_ax.Φ_chart z) 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    rw [hZA, ← E_col.agrees_Z_on_Q _ hx0_E, hZext_st_eq _ (C_ax.Φ_chart_maps hz_C)]
    exact C_ax.axis_iff z hz_C
  have hΦ_maps_P : MapsTo C_ax.Φ_chart P_box E_off := by
    rintro z ⟨hz, hpos⟩
    refine (mem_offAxisExterior4_iff S A _).mpr ⟨hΦ_maps_E (hB₁_sub_₀ hz), ?_⟩
    intro hZ0
    obtain ⟨hz2, hz3⟩ := (hZ_iff_axis z hz).mp hZ0
    rw [hz2, hz3] at hpos; norm_num at hpos
  -- 3. Closedness of `ω_rel` on `rot23Box4 δ₁` via `(A_ang, B_ang)` on `P_box`:
  obtain ⟨_, _, hCS_props⟩ :=
    weylAngleCovec4_offAxis_props4 S A E_col G_tw D_out W_pot
      hΨ_inv_cd hΨ_cd hΨ_inv_maps hΨ_maps hleft_inv hweyl_jac
      (fun x hx => (hcoords_off x hx).2.2)
  let α_φ := weylAngleCovec4 S A E_col G_tw D_out W_pot
  let C_fn : Vec4 → ℝ := fun x => (Ψ_cyl_inv_off x) 1 / weylRho4 S A x
  let S_fn : Vec4 → ℝ := fun x => (Ψ_cyl_inv_off x) 2 / weylRho4 S A x
  have hC_cd : ContDiffOn ℝ (⊤ : ℕ∞) C_fn E_off :=
    (((coordCLM4 1).contDiff).comp_contDiffOn hΨ_inv_cd).div (contDiffOn_weylRho4 S A)
      fun _ hx => ne_of_gt (weylRho4_pos_offAxis S A hx)
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_fn E_off :=
    (((coordCLM4 2).contDiff).comp_contDiffOn hΨ_inv_cd).div (contDiffOn_weylRho4 S A)
      fun _ hx => ne_of_gt (weylRho4_pos_offAxis S A hx)
  let C_ch : Vec4 → ℝ := C_fn ∘ C_ax.Φ_chart
  let S_ch : Vec4 → ℝ := S_fn ∘ C_ax.Φ_chart
  have hCch_cd : ContDiffOn ℝ (⊤ : ℕ∞) C_ch P_box :=
    hC_cd.comp (C_ax.Φ_chart_smooth.mono (fun _ hz => hB₁_sub_C hz.1)) hΦ_maps_P
  have hSch_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_ch P_box :=
    hS_cd.comp (C_ax.Φ_chart_smooth.mono (fun _ hz => hB₁_sub_C hz.1)) hΦ_maps_P
  let r_sq : Vec4 → ℝ := fun z => (z 2) ^ 2 + (z 3) ^ 2
  let r_23 : Vec4 → ℝ := fun z => Real.sqrt (r_sq z)
  have hrsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) r_sq P_box :=
    ((contDiffOn_coord4 2 P_box).pow 2).add ((contDiffOn_coord4 3 P_box).pow 2)
  have hr23_cd : ContDiffOn ℝ (⊤ : ℕ∞) r_23 P_box := fun z hz =>
    ((Real.contDiffAt_sqrt (ne_of_gt hz.2)).comp z
      (hrsq_cd.contDiffAt (hP_open.mem_nhds hz))).contDiffWithinAt
  let c_0 : Vec4 → ℝ := fun z => z 2 / r_23 z
  let s_0 : Vec4 → ℝ := fun z => z 3 / r_23 z
  have hc0_cd : ContDiffOn ℝ (⊤ : ℕ∞) c_0 P_box :=
    (contDiffOn_coord4 2 P_box).div hr23_cd fun _ hz => ne_of_gt (Real.sqrt_pos.mpr hz.2)
  have hs0_cd : ContDiffOn ℝ (⊤ : ℕ∞) s_0 P_box :=
    (contDiffOn_coord4 3 P_box).div hr23_cd fun _ hz => ne_of_gt (Real.sqrt_pos.mpr hz.2)
  let A_ang : Vec4 → ℝ := fun z => c_0 z * C_ch z + s_0 z * S_ch z
  let B_ang : Vec4 → ℝ := fun z => -s_0 z * C_ch z + c_0 z * S_ch z
  have hAang_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_ang P_box :=
    (hc0_cd.mul hCch_cd).add (hs0_cd.mul hSch_cd)
  have hBang_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_ang P_box :=
    (hs0_cd.neg.mul hCch_cd).add (hc0_cd.mul hSch_cd)
  have hAB_pderiv : ∀ z ∈ P_box,
      (A_ang z) ^ 2 + (B_ang z) ^ 2 = 1 ∧
      (∀ a : Fin 4, pderiv4 a A_ang z = -B_ang z * ω_rel z a) ∧
      (∀ a : Fin 4, pderiv4 a B_ang z = A_ang z * ω_rel z a) := by
    intro z hz
    have hr_pos : 0 < r_23 z := Real.sqrt_pos.mpr hz.2
    have hr_ne : r_23 z ≠ 0 := ne_of_gt hr_pos
    have hrsq_ne : r_sq z ≠ 0 := ne_of_gt hz.2
    have hr23_sq : (r_23 z) ^ 2 = r_sq z := Real.sq_sqrt (le_of_lt hz.2)
    have hcs0_sq : (c_0 z) ^ 2 + (s_0 z) ^ 2 = 1 := by
      dsimp only [c_0, s_0]
      calc (z 2 / r_23 z) ^ 2 + (z 3 / r_23 z) ^ 2
          = ((z 2) ^ 2 + (z 3) ^ 2) / (r_23 z) ^ 2 := by ring
        _ = r_sq z / r_sq z := by rw [hr23_sq]
        _ = 1 := div_self hrsq_ne
    obtain ⟨hCS_sq, hC_p, hS_p⟩ := hCS_props (C_ax.Φ_chart z) (hΦ_maps_P hz)
    have hAB_sq : (A_ang z) ^ 2 + (B_ang z) ^ 2 = 1 := by
      dsimp only [A_ang, B_ang, C_ch, S_ch, Function.comp_apply, C_fn, S_fn]
      calc (c_0 z * (Ψ_cyl_inv_off (C_ax.Φ_chart z) 1 / weylRho4 S A (C_ax.Φ_chart z)) +
              s_0 z * (Ψ_cyl_inv_off (C_ax.Φ_chart z) 2 / weylRho4 S A (C_ax.Φ_chart z))) ^ 2 +
            (-s_0 z * (Ψ_cyl_inv_off (C_ax.Φ_chart z) 1 / weylRho4 S A (C_ax.Φ_chart z)) +
              c_0 z * (Ψ_cyl_inv_off (C_ax.Φ_chart z) 2 / weylRho4 S A (C_ax.Φ_chart z))) ^ 2
          = ((c_0 z) ^ 2 + (s_0 z) ^ 2) *
              ((Ψ_cyl_inv_off (C_ax.Φ_chart z) 1 / weylRho4 S A (C_ax.Φ_chart z)) ^ 2 +
                (Ψ_cyl_inv_off (C_ax.Φ_chart z) 2 / weylRho4 S A (C_ax.Φ_chart z)) ^ 2) := by ring
        _ = 1 := by rw [hcs0_sq, hCS_sq, mul_one]
    have hΦ_d : DifferentiableAt ℝ C_ax.Φ_chart z :=
      ((C_ax.Φ_chart_smooth.contDiffAt
        ((isOpen_rot23Box4 C_ax.δ).mem_nhds (hB₁_sub_C hz.1))).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hC_d : DifferentiableAt ℝ C_fn (C_ax.Φ_chart z) :=
      ((hC_cd.contDiffAt (hE_open.mem_nhds (hΦ_maps_P hz))).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hS_d : DifferentiableAt ℝ S_fn (C_ax.Φ_chart z) :=
      ((hS_cd.contDiffAt (hE_open.mem_nhds (hΦ_maps_P hz))).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hCch_d : DifferentiableAt ℝ C_ch z := hC_d.comp z hΦ_d
    have hSch_d : DifferentiableAt ℝ S_ch z := hS_d.comp z hΦ_d
    have hc0_d : DifferentiableAt ℝ c_0 z :=
      ((hc0_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hs0_d : DifferentiableAt ℝ s_0 z :=
      ((hs0_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hrsq_d : DifferentiableAt ℝ r_sq z :=
      ((hrsq_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hr23_d : DifferentiableAt ℝ r_23 z :=
      ((hr23_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun w : Vec4 => w 2) z :=
      show DifferentiableAt ℝ (coordCLM4 2) z from (coordCLM4 2).differentiableAt
    have hd3 : DifferentiableAt ℝ (fun w : Vec4 => w 3) z :=
      show DifferentiableAt ℝ (coordCLM4 3) z from (coordCLM4 3).differentiableAt
    have hp_r23 : ∀ a : Fin 4,
        pderiv4 a r_23 z =
          (z 2 * pderiv4 a (fun w => w 2) z + z 3 * pderiv4 a (fun w => w 3) z) / r_23 z := by
      intro a
      have hp_rsq : pderiv4 a r_sq z =
          2 * z 2 * pderiv4 a (fun w => w 2) z + 2 * z 3 * pderiv4 a (fun w => w 3) z := by
        change pderiv4 a (fun w => (w 2) ^ 2 + (w 3) ^ 2) z = _
        rw [pderiv4_add (hd2.fun_pow 2) (hd3.fun_pow 2) a, pderiv4_pow hd2 2 a, pderiv4_pow hd3 2 a]
        ring
      have hhd : HasFDerivAt r_23 ((1 / (2 * Real.sqrt (r_sq z))) • fderiv ℝ r_sq z) z := by
        simpa only [one_div] using hrsq_d.hasFDerivAt.sqrt hrsq_ne
      have hp_eq : pderiv4 a r_23 z = (1 / (2 * r_23 z)) * pderiv4 a r_sq z := by
        unfold pderiv4
        rw [hhd.fderiv, _root_.smul_apply, smul_eq_mul]
      rw [hp_eq, hp_rsq]; field_simp [hr_ne]
    have hp_c0 : ∀ a : Fin 4, pderiv4 a c_0 z = -s_0 z * (rot23Vec4 z a / r_sq z) := by
      intro a
      change pderiv4 a (fun w => w 2 / r_23 w) z = _
      rw [pderiv4_div hd2 hr23_d hr_ne a, hp_r23 a]
      dsimp only [s_0]
      fin_cases a <;>
        simp only [pderiv4_coord, rot23Vec4,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons] <;>
        field_simp [hr_ne, hrsq_ne] <;>
        (rw [hr23_sq]; dsimp only [r_sq]; ring)
    have hp_s0 : ∀ a : Fin 4, pderiv4 a s_0 z = c_0 z * (rot23Vec4 z a / r_sq z) := by
      intro a
      change pderiv4 a (fun w => w 3 / r_23 w) z = _
      rw [pderiv4_div hd3 hr23_d hr_ne a, hp_r23 a]
      dsimp only [c_0]
      fin_cases a <;>
        simp only [pderiv4_coord, rot23Vec4,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons] <;>
        field_simp [hr_ne, hrsq_ne] <;>
        (rw [hr23_sq]; dsimp only [r_sq]; ring)
    have hp_Cch : ∀ a : Fin 4,
        pderiv4 a C_ch z =
          -S_ch z * ∑ μ : Fin 4, α_φ (C_ax.Φ_chart z) μ * jacobianMat4 C_ax.Φ_chart z μ a := by
      intro a
      change pderiv4 a (fun w => C_fn (C_ax.Φ_chart w)) z = _
      rw [pderiv4_comp_vec4 hC_d hΦ_d a]
      dsimp only [S_ch, Function.comp_apply]
      calc ∑ μ : Fin 4, pderiv4 μ C_fn (C_ax.Φ_chart z) * jacobianMat4 C_ax.Φ_chart z μ a
          = ∑ μ : Fin 4, (-S_fn (C_ax.Φ_chart z) * α_φ (C_ax.Φ_chart z) μ) *
              jacobianMat4 C_ax.Φ_chart z μ a := by
            refine Finset.sum_congr rfl fun μ _ => by rw [hC_p μ]
        _ = -S_fn (C_ax.Φ_chart z) *
              ∑ μ : Fin 4, α_φ (C_ax.Φ_chart z) μ * jacobianMat4 C_ax.Φ_chart z μ a := by
            simp only [Fin.sum_univ_four]; ring
    have hp_Sch : ∀ a : Fin 4,
        pderiv4 a S_ch z =
          C_ch z * ∑ μ : Fin 4, α_φ (C_ax.Φ_chart z) μ * jacobianMat4 C_ax.Φ_chart z μ a := by
      intro a
      change pderiv4 a (fun w => S_fn (C_ax.Φ_chart w)) z = _
      rw [pderiv4_comp_vec4 hS_d hΦ_d a]
      dsimp only [C_ch, Function.comp_apply]
      calc ∑ μ : Fin 4, pderiv4 μ S_fn (C_ax.Φ_chart z) * jacobianMat4 C_ax.Φ_chart z μ a
          = ∑ μ : Fin 4, (C_fn (C_ax.Φ_chart z) * α_φ (C_ax.Φ_chart z) μ) *
              jacobianMat4 C_ax.Φ_chart z μ a := by
            refine Finset.sum_congr rfl fun μ _ => by rw [hS_p μ]
        _ = C_fn (C_ax.Φ_chart z) *
              ∑ μ : Fin 4, α_φ (C_ax.Φ_chart z) μ * jacobianMat4 C_ax.Φ_chart z μ a := by
            simp only [Fin.sum_univ_four]; ring
    refine ⟨hAB_sq, fun a => ?_, fun a => ?_⟩
    · change pderiv4 a (fun w => c_0 w * C_ch w + s_0 w * S_ch w) z = _
      rw [pderiv4_add (hc0_d.fun_mul hCch_d) (hs0_d.fun_mul hSch_d) a,
          pderiv4_mul hc0_d hCch_d a, pderiv4_mul hs0_d hSch_d a,
          hp_c0 a, hp_s0 a, hp_Cch a, hp_Sch a, ← hω_rel_eq z hz a]
      dsimp only [B_ang, α_φ, r_sq]; ring
    · change pderiv4 a (fun w => -s_0 w * C_ch w + c_0 w * S_ch w) z = _
      rw [pderiv4_add (hs0_d.fun_neg.fun_mul hCch_d) (hc0_d.fun_mul hSch_d) a,
          pderiv4_mul hs0_d.fun_neg hCch_d a, pderiv4_mul hc0_d hSch_d a,
          pderiv4_neg a, hp_c0 a, hp_s0 a, hp_Cch a, hp_Sch a, ← hω_rel_eq z hz a]
      dsimp only [A_ang, α_φ, r_sq]; ring
  have hω_closed_P : ∀ z ∈ P_box, ∀ a b : Fin 4,
      pderiv4 a (fun w => ω_rel w b) z = pderiv4 b (fun w => ω_rel w a) z := by
    intro z hz a b
    have hω_rep : ∀ w ∈ P_box, ∀ c : Fin 4,
        ω_rel w c = A_ang w * pderiv4 c B_ang w - B_ang w * pderiv4 c A_ang w := by
      intro w hw c
      obtain ⟨hsq, hpA, hpB⟩ := hAB_pderiv w hw
      rw [hpA c, hpB c]
      calc ω_rel w c
          = ω_rel w c * 1 := (mul_one _).symm
        _ = ω_rel w c * ((A_ang w) ^ 2 + (B_ang w) ^ 2) := by rw [hsq]
        _ = A_ang w * (A_ang w * ω_rel w c) - B_ang w * (-B_ang w * ω_rel w c) := by ring
    have hev_b : (fun w => ω_rel w b) =ᶠ[nhds z]
        fun w => A_ang w * pderiv4 b B_ang w - B_ang w * pderiv4 b A_ang w := by
      filter_upwards [hP_open.mem_nhds hz] with w hw using hω_rep w hw b
    have hev_a : (fun w => ω_rel w a) =ᶠ[nhds z]
        fun w => A_ang w * pderiv4 a B_ang w - B_ang w * pderiv4 a A_ang w := by
      filter_upwards [hP_open.mem_nhds hz] with w hw using hω_rep w hw a
    have hA_d : DifferentiableAt ℝ A_ang z :=
      ((hAang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hB_d : DifferentiableAt ℝ B_ang z :=
      ((hBang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hpA_d : ∀ c : Fin 4, DifferentiableAt ℝ (pderiv4 c A_ang) z := fun c =>
      (((contDiffOn_pderiv4_top c hP_open hAang_cd).contDiffAt (hP_open.mem_nhds hz)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hpB_d : ∀ c : Fin 4, DifferentiableAt ℝ (pderiv4 c B_ang) z := fun c =>
      (((contDiffOn_pderiv4_top c hP_open hBang_cd).contDiffAt (hP_open.mem_nhds hz)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hcommA : pderiv4 a (pderiv4 b A_ang) z = pderiv4 b (pderiv4 a A_ang) z :=
      pderiv4_comm a b ((hAang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h2_le_top)
    have hcommB : pderiv4 a (pderiv4 b B_ang) z = pderiv4 b (pderiv4 a B_ang) z :=
      pderiv4_comm a b ((hBang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h2_le_top)
    rw [pderiv4_eq_of_eventuallyEq hev_b a, pderiv4_eq_of_eventuallyEq hev_a b,
        pderiv4_sub (hA_d.fun_mul (hpB_d b)) (hB_d.fun_mul (hpA_d b)) a,
        pderiv4_sub (hA_d.fun_mul (hpB_d a)) (hB_d.fun_mul (hpA_d a)) b,
        pderiv4_mul hA_d (hpB_d b) a, pderiv4_mul hB_d (hpA_d b) a,
        pderiv4_mul hA_d (hpB_d a) b, pderiv4_mul hB_d (hpA_d a) b,
        hcommA, hcommB]
    obtain ⟨_, hpA, hpB⟩ := hAB_pderiv z hz
    rw [hpA a, hpA b, hpB a, hpB b]; ring
  have hω_closed : ∀ z ∈ rot23Box4 δ₁, ∀ a b : Fin 4,
      pderiv4 a (fun w => ω_rel w b) z = pderiv4 b (fun w => ω_rel w a) z := by
    intro z hz a b
    exact eq_on_rot23Box4_of_continuousOn_and_eq_punctured
      (contDiffOn_pderiv4_top a (isOpen_rot23Box4 δ₁) (hω_cd b)).continuousOn
      (contDiffOn_pderiv4_top b (isOpen_rot23Box4 δ₁) (hω_cd a)).continuousOn
      (fun w hw => hω_closed_P w hw a b) z hz
  -- 4. Integrate `ω_rel = dΘ_rel` on `rot23Box4 δ₁` and build smooth `F_ch`:
  obtain ⟨Θ_rel, hΘ_cd, hΘ_p⟩ :=
    exists_smooth_potential_on_convex4 (isOpen_rot23Box4 δ₁) (convex_rot23Box4 δ₁) hω_cd hω_closed
  let K₁ : Vec4 → ℝ := fun z => A_ang z * Real.cos (Θ_rel z) + B_ang z * Real.sin (Θ_rel z)
  let K₂ : Vec4 → ℝ := fun z => -A_ang z * Real.sin (Θ_rel z) + B_ang z * Real.cos (Θ_rel z)
  have hcosΘ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.cos (Θ_rel z)) (rot23Box4 δ₁) :=
    Real.contDiff_cos.comp_contDiffOn hΘ_cd
  have hsinΘ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sin (Θ_rel z)) (rot23Box4 δ₁) :=
    Real.contDiff_sin.comp_contDiffOn hΘ_cd
  have hK₁_diff : DifferentiableOn ℝ K₁ P_box :=
    (((hAang_cd.mul (hcosΘ_cd.mono fun _ hz => hz.1)).add
      (hBang_cd.mul (hsinΘ_cd.mono fun _ hz => hz.1))).of_le h1_le_top).differentiableOn
      one_ne_zero
  have hK₂_diff : DifferentiableOn ℝ K₂ P_box :=
    (((hAang_cd.neg.mul (hsinΘ_cd.mono fun _ hz => hz.1)).add
      (hBang_cd.mul (hcosΘ_cd.mono fun _ hz => hz.1))).of_le h1_le_top).differentiableOn
      one_ne_zero
  have hK_p0 : ∀ z ∈ P_box, ∀ a : Fin 4, pderiv4 a K₁ z = 0 ∧ pderiv4 a K₂ z = 0 := by
    intro z hz a
    have hA_d : DifferentiableAt ℝ A_ang z :=
      ((hAang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hB_d : DifferentiableAt ℝ B_ang z :=
      ((hBang_cd.contDiffAt (hP_open.mem_nhds hz)).of_le h1_le_top).differentiableAt one_ne_zero
    have hΘ_d : DifferentiableAt ℝ Θ_rel z :=
      ((hΘ_cd.contDiffAt ((isOpen_rot23Box4 δ₁).mem_nhds hz.1)).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hcos_d : DifferentiableAt ℝ (fun w => Real.cos (Θ_rel w)) z :=
      (Real.differentiableAt_cos).comp z hΘ_d
    have hsin_d : DifferentiableAt ℝ (fun w => Real.sin (Θ_rel w)) z :=
      (Real.differentiableAt_sin).comp z hΘ_d
    have hp_cos : pderiv4 a (fun w => Real.cos (Θ_rel w)) z = -Real.sin (Θ_rel z) * ω_rel z a := by
      unfold pderiv4
      change (fderiv ℝ (Real.cos ∘ Θ_rel) z) (basisVec4 a) = _
      rw [((Real.hasDerivAt_cos (Θ_rel z)).hasFDerivAt.comp z hΘ_d.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      change (fderiv ℝ Θ_rel z (basisVec4 a)) * (-Real.sin (Θ_rel z)) = _
      have hpΘ : fderiv ℝ Θ_rel z (basisVec4 a) = ω_rel z a := hΘ_p z hz.1 a
      rw [hpΘ]; ring
    have hp_sin : pderiv4 a (fun w => Real.sin (Θ_rel w)) z = Real.cos (Θ_rel z) * ω_rel z a := by
      unfold pderiv4
      change (fderiv ℝ (Real.sin ∘ Θ_rel) z) (basisVec4 a) = _
      rw [((Real.hasDerivAt_sin (Θ_rel z)).hasFDerivAt.comp z hΘ_d.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      change (fderiv ℝ Θ_rel z (basisVec4 a)) * Real.cos (Θ_rel z) = _
      have hpΘ : fderiv ℝ Θ_rel z (basisVec4 a) = ω_rel z a := hΘ_p z hz.1 a
      rw [hpΘ]; ring
    obtain ⟨_, hpA, hpB⟩ := hAB_pderiv z hz
    constructor
    · change pderiv4 a (fun w => A_ang w * Real.cos (Θ_rel w) + B_ang w * Real.sin (Θ_rel w)) z = 0
      rw [pderiv4_add (hA_d.fun_mul hcos_d) (hB_d.fun_mul hsin_d) a,
          pderiv4_mul hA_d hcos_d a, pderiv4_mul hB_d hsin_d a,
          hpA a, hpB a, hp_cos, hp_sin]; ring
    · change pderiv4 a (fun w => -A_ang w * Real.sin (Θ_rel w) + B_ang w * Real.cos (Θ_rel w)) z = 0
      rw [pderiv4_add (hA_d.fun_neg.fun_mul hsin_d) (hB_d.fun_mul hcos_d) a,
          pderiv4_mul hA_d.fun_neg hsin_d a, pderiv4_mul hB_d hcos_d a,
          pderiv4_neg a, hpA a, hpB a, hp_cos, hp_sin]; ring
  let z_ref : Vec4 := ![0, 0, δ₁ / 2, 0]
  have hz_ref_P : z_ref ∈ P_box := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [z_ref, Matrix.cons_val_zero, abs_zero]; exact hδ₁_pos
    · simp only [z_ref, Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact hδ₁_pos
    · simp only [z_ref, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      nlinarith [hδ₁_pos]
    · simp only [z_ref, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      positivity
  let k₁ : ℝ := K₁ z_ref
  let k₂ : ℝ := K₂ z_ref
  have hk_sq : k₁ ^ 2 + k₂ ^ 2 = 1 := by
    dsimp only [k₁, k₂, K₁, K₂]
    calc (A_ang z_ref * Real.cos (Θ_rel z_ref) + B_ang z_ref * Real.sin (Θ_rel z_ref)) ^ 2 +
          (-A_ang z_ref * Real.sin (Θ_rel z_ref) + B_ang z_ref * Real.cos (Θ_rel z_ref)) ^ 2
        = ((A_ang z_ref) ^ 2 + (B_ang z_ref) ^ 2) *
            ((Real.cos (Θ_rel z_ref)) ^ 2 + (Real.sin (Θ_rel z_ref)) ^ 2) := by ring
      _ = 1 := by rw [(hAB_pderiv z_ref hz_ref_P).1, Real.cos_sq_add_sin_sq, mul_one]
  have hP_conn : IsConnected P_box := isConnected_punctured_rot23Box4 hδ₁_pos
  have hK₁_const : ∀ z ∈ P_box, K₁ z = k₁ := fun z hz =>
    is_const_on_open_connected_of_pderiv4_eq_zero hP_open hP_conn hK₁_diff
      (fun w hw a => (hK_p0 w hw a).1) z hz z_ref hz_ref_P
  have hK₂_const : ∀ z ∈ P_box, K₂ z = k₂ := fun z hz =>
    is_const_on_open_connected_of_pderiv4_eq_zero hP_open hP_conn hK₂_diff
      (fun w hw a => (hK_p0 w hw a).2) z hz z_ref hz_ref_P
  let A_sm : Vec4 → ℝ := fun z => k₁ * Real.cos (Θ_rel z) - k₂ * Real.sin (Θ_rel z)
  let B_sm : Vec4 → ℝ := fun z => k₁ * Real.sin (Θ_rel z) + k₂ * Real.cos (Θ_rel z)
  have hAsm_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_sm (rot23Box4 δ₁) :=
    ((contDiffOn_const (c := k₁)).mul hcosΘ_cd).sub ((contDiffOn_const (c := k₂)).mul hsinΘ_cd)
  have hBsm_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_sm (rot23Box4 δ₁) :=
    ((contDiffOn_const (c := k₁)).mul hsinΘ_cd).add ((contDiffOn_const (c := k₂)).mul hcosΘ_cd)
  have hsqrtΩ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (Ω_W z)) (rot23Box4 δ₁) :=
    fun z hz =>
      ((Real.contDiffAt_sqrt (ne_of_gt (hΩ_pos₁ z hz))).comp z
        ((hΩW_cd.mono hB₁_sub_₀).contDiffAt
          ((isOpen_rot23Box4 δ₁).mem_nhds hz))).contDiffWithinAt
  let F_ch : Vec4 → Vec4 := fun z =>
    mkVec4 ((C_ax.Φ_chart z) 0 + τ_glob (spatialProj4 (C_ax.Φ_chart z)))
      (Real.sqrt (Ω_W z) * (z 2 * A_sm z - z 3 * B_sm z))
      (Real.sqrt (Ω_W z) * (z 2 * B_sm z + z 3 * A_sm z))
      (W_pot.z_Weyl (spatialProj4 (C_ax.Φ_chart z)))
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_ch (rot23Box4 δ₁) := by
    refine contDiffOn_pi.mpr fun μ => ?_
    have hΦ₁ : ContDiffOn ℝ (⊤ : ℕ∞) C_ax.Φ_chart (rot23Box4 δ₁) :=
      C_ax.Φ_chart_smooth.mono hB₁_sub_C
    have hπ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => spatialProj4 (C_ax.Φ_chart z)) (rot23Box4 δ₁) :=
      contDiff_spatialProj4.comp_contDiffOn hΦ₁
    have hπ_maps : MapsTo (fun z => spatialProj4 (C_ax.Φ_chart z)) (rot23Box4 δ₁) S₀.Q :=
      fun _ hz => hΦ_maps_E (hB₁_sub_₀ hz)
    fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F_ch,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact ((coordCLM4 0).contDiff.comp_contDiffOn hΦ₁).add (hτ_cd.comp hπ_cd hπ_maps)
    · exact hsqrtΩ_cd.mul
        (((contDiffOn_coord4 2 _).mul hAsm_cd).sub ((contDiffOn_coord4 3 _).mul hBsm_cd))
    · exact hsqrtΩ_cd.mul
        (((contDiffOn_coord4 2 _).mul hBsm_cd).add ((contDiffOn_coord4 3 _).mul hAsm_cd))
    · exact (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).comp hΦ₁
        fun _ hz => hΦ_maps_E (hB₁_sub_₀ hz)
  have hF_eq : ∀ z ∈ rot23Box4 δ₁, Ψ_cyl_inv (C_ax.Φ_chart z) = F_ch z := by
    intro z hz
    by_cases hZ0 : A.Z (C_ax.Φ_chart z) = 0
    · obtain ⟨hz2, hz3⟩ := (hZ_iff_axis z hz).mp hZ0
      dsimp only [Ψ_cyl_inv, F_ch]
      simp only [hZ0, ↓reduceIte, hz2, hz3, zero_mul, sub_zero, add_zero, mul_zero]
    · have hz_P : z ∈ P_box := by
        refine ⟨hz, ?_⟩
        by_contra hnp
        have h0 : (z 2) ^ 2 + (z 3) ^ 2 = 0 :=
          le_antisymm (not_lt.mp hnp) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        exact hZ0 ((hZ_iff_axis z hz).mpr ⟨hz2, hz3⟩)
      have hx_off : C_ax.Φ_chart z ∈ E_off := hΦ_maps_P hz_P
      obtain ⟨h0_off, h3_off, _⟩ := hcoords_off (C_ax.Φ_chart z) hx_off
      have hA_eq : A_ang z = A_sm z := by
        symm
        calc A_sm z
            = A_ang z * ((Real.cos (Θ_rel z)) ^ 2 + (Real.sin (Θ_rel z)) ^ 2) := by
              dsimp only [A_sm]; rw [← hK₁_const z hz_P, ← hK₂_const z hz_P]
              dsimp only [K₁, K₂]; ring
          _ = A_ang z := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hB_eq : B_ang z = B_sm z := by
        symm
        calc B_sm z
            = B_ang z * ((Real.cos (Θ_rel z)) ^ 2 + (Real.sin (Θ_rel z)) ^ 2) := by
              dsimp only [B_sm]; rw [← hK₁_const z hz_P, ← hK₂_const z hz_P]
              dsimp only [K₁, K₂]; ring
          _ = B_ang z := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hr_pos : 0 < r_23 z := Real.sqrt_pos.mpr hz_P.2
      have hr_ne : r_23 z ≠ 0 := ne_of_gt hr_pos
      have hr23_sq : (r_23 z) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := Real.sq_sqrt (le_of_lt hz_P.2)
      have hρ_eq : weylRho4 S A (C_ax.Φ_chart z) = r_23 z * Real.sqrt (Ω_W z) := by
        unfold weylRho4
        change Real.sqrt (W_ch z) = _
        rw [hW_eq z (hB₁_sub_₀ hz),
            Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hρ_ne : weylRho4 S A (C_ax.Φ_chart z) ≠ 0 := ne_of_gt (weylRho4_pos_offAxis S A hx_off)
      have hC_inv : C_ch z = (z 2 * A_sm z - z 3 * B_sm z) / r_23 z := by
        rw [← hA_eq, ← hB_eq]
        dsimp only [A_ang, B_ang, c_0, s_0]
        field_simp [hr_ne]
        rw [hr23_sq]; ring
      have hS_inv : S_ch z = (z 2 * B_sm z + z 3 * A_sm z) / r_23 z := by
        rw [← hA_eq, ← hB_eq]
        dsimp only [A_ang, B_ang, c_0, s_0]
        field_simp [hr_ne]
        rw [hr23_sq]; ring
      have hu1 : (Ψ_cyl_inv_off (C_ax.Φ_chart z)) 1 =
          Real.sqrt (Ω_W z) * (z 2 * A_sm z - z 3 * B_sm z) := by
        have h1 : C_ch z * weylRho4 S A (C_ax.Φ_chart z) = (Ψ_cyl_inv_off (C_ax.Φ_chart z)) 1 :=
          div_mul_cancel₀ _ hρ_ne
        rw [← h1, hC_inv, hρ_eq]; field_simp [hr_ne]
      have hu2 : (Ψ_cyl_inv_off (C_ax.Φ_chart z)) 2 =
          Real.sqrt (Ω_W z) * (z 2 * B_sm z + z 3 * A_sm z) := by
        have h1 : S_ch z * weylRho4 S A (C_ax.Φ_chart z) = (Ψ_cyl_inv_off (C_ax.Φ_chart z)) 2 :=
          div_mul_cancel₀ _ hρ_ne
        rw [← h1, hS_inv, hρ_eq]; field_simp [hr_ne]
      dsimp only [Ψ_cyl_inv, F_ch]
      simp only [hZ0, ↓reduceIte]
      ext μ; fin_cases μ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, h0_off, hu1, hu2, h3_off]
  -- 5. Nonvanishing Jacobian determinant `IsUnit (jacobianMat4 F_ch 0).det`:
  refine ⟨δ₁, F_ch, hδ₁_pos, le_trans hδ₁_le hδ₀_le, hF_cd, hF_eq, ?_⟩
  have h0_B₁ : (0 : Vec4) ∈ rot23Box4 δ₁ := zero_mem_rot23Box4 hδ₁_pos
  have h0_C : (0 : Vec4) ∈ rot23Box4 C_ax.δ := zero_mem_rot23Box4 C_ax.δ_pos
  have hpush_st0 := C_ax.push_stationary 0 h0_C
  have hpΦ_0 : ∀ μ : Fin 4,
      pderiv4 0 (fun w => (C_ax.Φ_chart w) μ) 0 = if μ = 0 then 1 else 0 := by
    intro μ
    have hμ := congr_fun hpush_st0 μ
    simp only [Matrix.mulVec, dotProduct, basisVec4_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hμ
    rw [show jacobianMat4 C_ax.Φ_chart 0 μ 0 = pderiv4 0 (fun w => (C_ax.Φ_chart w) μ) 0 from rfl]
      at hμ
    fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        stationaryVec4] at hμ ⊢ <;>
      exact hμ
  let π_ch : Vec4 → Vec3 := fun w => spatialProj4 (C_ax.Φ_chart w)
  have hπ_0 : π_ch 0 = q_ax := by
    dsimp only [π_ch]; rw [C_ax.Φ_chart_zero, spatialProj4_spacetimePoint4]
  have hΦ_d0 : DifferentiableAt ℝ C_ax.Φ_chart 0 :=
    ((C_ax.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds h0_C)).of_le
      h1_le_top).differentiableAt one_ne_zero
  have hπ_d0 : DifferentiableAt ℝ π_ch 0 :=
    (contDiff_spatialProj4.differentiable (by simp) (C_ax.Φ_chart 0)).comp 0 hΦ_d0
  have hfderiv_π_e0 : fderiv ℝ π_ch 0 (basisVec4 0) = 0 := by
    ext i
    let pr3 : Vec3 →L[ℝ] ℝ := coordCLM3 i
    change pr3 (fderiv ℝ π_ch 0 (basisVec4 0)) = 0
    rw [← ContinuousLinearMap.comp_apply, ← (pr3.hasFDerivAt.comp 0 hπ_d0.hasFDerivAt).fderiv]
    exact hpΦ_0 i.succ
  have hJF_00 : jacobianMat4 F_ch 0 0 0 = 1 := by
    change pderiv4 0 (fun w => (C_ax.Φ_chart w) 0 + τ_glob (π_ch w)) 0 = 1
    have hτ_d : DifferentiableAt ℝ τ_glob (π_ch 0) := by
      rw [hπ_0]
      exact ((hτ_cd.contDiffAt (S₀.isOpen_Q.mem_nhds hq_ax_Q)).of_le h1_le_top).differentiableAt
        one_ne_zero
    have hp_τ0 : pderiv4 0 (fun w => τ_glob (π_ch w)) 0 = 0 := by
      unfold pderiv4
      change (fderiv ℝ (τ_glob ∘ π_ch) 0) (basisVec4 0) = 0
      rw [(hτ_d.hasFDerivAt.comp 0 hπ_d0.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
          hfderiv_π_e0, map_zero]
    have hΦ0_d : DifferentiableAt ℝ (fun w => (C_ax.Φ_chart w) 0) 0 :=
      show DifferentiableAt ℝ ((coordCLM4 0) ∘ C_ax.Φ_chart) 0 from
        (coordCLM4 0).differentiableAt.comp 0 hΦ_d0
    have hτπ_d : DifferentiableAt ℝ (fun w => τ_glob (π_ch w)) 0 :=
      show DifferentiableAt ℝ (τ_glob ∘ π_ch) 0 from hτ_d.comp 0 hπ_d0
    have hp00 : pderiv4 0 (fun w => (C_ax.Φ_chart w) 0) 0 = 1 := by
      simpa only [↓reduceIte] using hpΦ_0 0
    rw [pderiv4_add hΦ0_d hτπ_d 0, hp00, hp_τ0, add_zero]
  have hJF_30 : jacobianMat4 F_ch 0 3 0 = 0 := by
    change pderiv4 0 (fun w => W_pot.z_Weyl (π_ch w)) 0 = 0
    have hz_d : DifferentiableAt ℝ W_pot.z_Weyl (π_ch 0) := by
      rw [hπ_0]; exact (W_pot.z_Weyl_fderiv q_ax (W_pot.Q_sub_W_ball' hq_ax_Q)).differentiableAt
    unfold pderiv4
    change (fderiv ℝ (W_pot.z_Weyl ∘ π_ch) 0) (basisVec4 0) = 0
    rw [(hz_d.hasFDerivAt.comp 0 hπ_d0.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
        hfderiv_π_e0, map_zero]
  have hJF_10 : jacobianMat4 F_ch 0 1 0 = 0 :=
    pderiv4_zero_of_shift_eq fun t => by
      simp only [F_ch, mkVec4_one, zero_add, Pi.smul_apply, Pi.zero_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]; ring
  have hJF_20 : jacobianMat4 F_ch 0 2 0 = 0 :=
    pderiv4_zero_of_shift_eq fun t => by
      simp only [F_ch, mkVec4_two, zero_add, Pi.smul_apply, Pi.zero_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]; ring
  have hJF_11 : jacobianMat4 F_ch 0 1 1 = 0 :=
    pderiv4_zero_of_shift_eq fun t => by
      simp only [F_ch, mkVec4_one, zero_add, Pi.smul_apply, Pi.zero_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]; ring
  have hJF_21 : jacobianMat4 F_ch 0 2 1 = 0 :=
    pderiv4_zero_of_shift_eq fun t => by
      simp only [F_ch, mkVec4_two, zero_add, Pi.smul_apply, Pi.zero_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]; ring
  have hF3_rot : ∀ z ∈ rot23Box4 δ₁, F_ch (rot23Map4 Real.pi z) 3 = F_ch z 3 := by
    intro z hz
    dsimp only [F_ch]
    simp only [mkVec4_three]
    have hx_E : C_ax.Φ_chart z ∈ S₀.exteriorDomain := hΦ_maps_E (hB₁_sub_₀ hz)
    rw [C_ax.equivariant_rot23 Real.pi z (hB₁_sub_C hz),
        E_col.agrees_Φ_on_Q Real.pi _ hx_E,
        spatialProj4_flow_eq_exteriorSpatialFlow3 S A Real.pi hx_E,
        W_pot.z_Weyl_invariant_Q Real.pi _ hx_E]
  have hF3_d0 : DifferentiableAt ℝ (fun w => F_ch w 3) 0 :=
    ((((coordCLM4 3).contDiff.comp_contDiffOn hF_cd).contDiffAt
      ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le h1_le_top).differentiableAt one_ne_zero
  have hJF_32 : jacobianMat4 F_ch 0 3 2 = 0 := by
    change pderiv4 2 (fun w => F_ch w 3) 0 = 0
    have hd1 : HasDerivAt (fun t : ℝ => F_ch (0 + t • basisVec4 2) 3)
        (pderiv4 2 (fun w => F_ch w 3) 0) 0 := by
      have hf' : HasFDerivAt (fun w => F_ch w 3) (fderiv ℝ (fun w => F_ch w 3) 0)
          (0 + (0 : ℝ) • basisVec4 2) := by
        rw [zero_smul, add_zero]; exact hF3_d0.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 2 0)
    have hd1' : HasDerivAt (fun t : ℝ => F_ch (0 + t • basisVec4 2) 3)
        (pderiv4 2 (fun w => F_ch w 3) 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hd1
    have hd_neg : HasDerivAt (fun t : ℝ => F_ch (0 + (-t) • basisVec4 2) 3)
        (-pderiv4 2 (fun w => F_ch w 3) 0) 0 := by
      have h := hd1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).fun_neg
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using h
    have hev : (fun t : ℝ => F_ch (0 + (-t) • basisVec4 2) 3) =ᶠ[nhds 0]
        fun t : ℝ => F_ch (0 + t • basisVec4 2) 3 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁_pos) hδ₁_pos] with t ht
      have ht_B₁ : (0 : Vec4) + t • basisVec4 2 ∈ rot23Box4 δ₁ := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_zero, abs_zero]; exact hδ₁_pos
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_zero, abs_zero]; exact hδ₁_pos
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_pow two_ne_zero, add_zero]
          have h1 := pow_lt_pow_left₀ (abs_lt.mpr ht) (abs_nonneg t) two_ne_zero
          rwa [sq_abs] at h1
      have hrot_eq : rot23Map4 Real.pi ((0 : Vec4) + t • basisVec4 2) =
          (0 : Vec4) + (-t) • basisVec4 2 := by
        ext μ; fin_cases μ <;>
          simp only [rot23Map4, Real.cos_pi, Real.sin_pi, zero_add, Pi.smul_apply, basisVec4_apply,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;> ring
      rw [← hrot_eq, hF3_rot _ ht_B₁]
    have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd1
    linarith
  have hJF_33 : jacobianMat4 F_ch 0 3 3 = 0 := by
    change pderiv4 3 (fun w => F_ch w 3) 0 = 0
    have hd1 : HasDerivAt (fun t : ℝ => F_ch (0 + t • basisVec4 3) 3)
        (pderiv4 3 (fun w => F_ch w 3) 0) 0 := by
      have hf' : HasFDerivAt (fun w => F_ch w 3) (fderiv ℝ (fun w => F_ch w 3) 0)
          (0 + (0 : ℝ) • basisVec4 3) := by
        rw [zero_smul, add_zero]; exact hF3_d0.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 3 0)
    have hd1' : HasDerivAt (fun t : ℝ => F_ch (0 + t • basisVec4 3) 3)
        (pderiv4 3 (fun w => F_ch w 3) 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hd1
    have hd_neg : HasDerivAt (fun t : ℝ => F_ch (0 + (-t) • basisVec4 3) 3)
        (-pderiv4 3 (fun w => F_ch w 3) 0) 0 := by
      have h := hd1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).fun_neg
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using h
    have hev : (fun t : ℝ => F_ch (0 + (-t) • basisVec4 3) 3) =ᶠ[nhds 0]
        fun t : ℝ => F_ch (0 + t • basisVec4 3) 3 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁_pos) hδ₁_pos] with t ht
      have ht_B₁ : (0 : Vec4) + t • basisVec4 3 ∈ rot23Box4 δ₁ := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_zero, abs_zero]; exact hδ₁_pos
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_zero, abs_zero]; exact hδ₁_pos
        · simp only [zero_add, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_pow two_ne_zero, zero_add]
          have h1 := pow_lt_pow_left₀ (abs_lt.mpr ht) (abs_nonneg t) two_ne_zero
          rwa [sq_abs] at h1
      have hrot_eq : rot23Map4 Real.pi ((0 : Vec4) + t • basisVec4 3) =
          (0 : Vec4) + (-t) • basisVec4 3 := by
        ext μ; fin_cases μ <;>
          simp only [rot23Map4, Real.cos_pi, Real.sin_pi, zero_add, Pi.smul_apply, basisVec4_apply,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] <;> ring
      rw [← hrot_eq, hF3_rot _ ht_B₁]
    have heq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd1
    linarith
  have hsqrt_d0 : DifferentiableAt ℝ (fun w => Real.sqrt (Ω_W w)) 0 :=
    ((hsqrtΩ_cd.contDiffAt ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le
      h1_le_top).differentiableAt one_ne_zero
  have hA_d0 : DifferentiableAt ℝ A_sm 0 :=
    ((hAsm_cd.contDiffAt ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le
      h1_le_top).differentiableAt one_ne_zero
  have hB_d0 : DifferentiableAt ℝ B_sm 0 :=
    ((hBsm_cd.contDiffAt ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le
      h1_le_top).differentiableAt one_ne_zero
  have hF1_d0 : DifferentiableAt ℝ (fun w => F_ch w 1) 0 :=
    ((((coordCLM4 1).contDiff.comp_contDiffOn hF_cd).contDiffAt
      ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le h1_le_top).differentiableAt one_ne_zero
  have hF2_d0 : DifferentiableAt ℝ (fun w => F_ch w 2) 0 :=
    ((((coordCLM4 2).contDiff.comp_contDiffOn hF_cd).contDiffAt
      ((isOpen_rot23Box4 δ₁).mem_nhds h0_B₁)).of_le h1_le_top).differentiableAt one_ne_zero
  have hlin_deriv_zero : ∀ {g : Vec4 → ℝ} (μ : Fin 4),
      DifferentiableAt ℝ g 0 → HasDerivAt (fun t : ℝ => t * g (0 + t • basisVec4 μ)) (g 0) 0 := by
    intro g μ hg
    have hg_t : DifferentiableAt ℝ (fun t : ℝ => g (0 + t • basisVec4 μ)) 0 := by
      have hg' : DifferentiableAt ℝ g (0 + (0 : ℝ) • basisVec4 μ) := by
        rw [zero_smul, add_zero]; exact hg
      exact hg'.comp 0 (hasDerivAt_shift_basisVec4 0 μ 0).differentiableAt
    have hmul := (hasDerivAt_id (0 : ℝ)).fun_mul hg_t.hasDerivAt
    simpa only [id_eq, one_mul, zero_mul, add_zero, zero_smul] using hmul
  have hJF_12 : jacobianMat4 F_ch 0 1 2 = Real.sqrt (Ω_W 0) * A_sm 0 := by
    apply pderiv4_eq_of_hasDerivAt hF1_d0
    have hfn : (fun t : ℝ => F_ch (0 + t • basisVec4 2) 1) =
        fun t : ℝ => t * (Real.sqrt (Ω_W (0 + t • basisVec4 2)) * A_sm (0 + t • basisVec4 2)) := by
      ext t; simp only [F_ch, mkVec4_one, zero_add, Pi.smul_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero]; ring
    rw [hfn]; exact hlin_deriv_zero 2 (hsqrt_d0.fun_mul hA_d0)
  have hJF_22 : jacobianMat4 F_ch 0 2 2 = Real.sqrt (Ω_W 0) * B_sm 0 := by
    apply pderiv4_eq_of_hasDerivAt hF2_d0
    have hfn : (fun t : ℝ => F_ch (0 + t • basisVec4 2) 2) =
        fun t : ℝ => t * (Real.sqrt (Ω_W (0 + t • basisVec4 2)) * B_sm (0 + t • basisVec4 2)) := by
      ext t; simp only [F_ch, mkVec4_two, zero_add, Pi.smul_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero]; ring
    rw [hfn]; exact hlin_deriv_zero 2 (hsqrt_d0.fun_mul hB_d0)
  have hJF_13 : jacobianMat4 F_ch 0 1 3 = -(Real.sqrt (Ω_W 0) * B_sm 0) := by
    apply pderiv4_eq_of_hasDerivAt hF1_d0
    have hfn : (fun t : ℝ => F_ch (0 + t • basisVec4 3) 1) =
        fun t : ℝ => t * (-(Real.sqrt (Ω_W (0 + t • basisVec4 3)) * B_sm (0 + t • basisVec4 3))) := by
      ext t; simp only [F_ch, mkVec4_one, zero_add, Pi.smul_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero]; ring
    rw [hfn]; exact hlin_deriv_zero 3 (hsqrt_d0.fun_mul hB_d0).fun_neg
  have hJF_23 : jacobianMat4 F_ch 0 2 3 = Real.sqrt (Ω_W 0) * A_sm 0 := by
    apply pderiv4_eq_of_hasDerivAt hF2_d0
    have hfn : (fun t : ℝ => F_ch (0 + t • basisVec4 3) 2) =
        fun t : ℝ => t * (Real.sqrt (Ω_W (0 + t • basisVec4 3)) * A_sm (0 + t • basisVec4 3)) := by
      ext t; simp only [F_ch, mkVec4_two, zero_add, Pi.smul_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add]; ring
    rw [hfn]; exact hlin_deriv_zero 3 (hsqrt_d0.fun_mul hA_d0)
  have hJF_31_ne : jacobianMat4 F_ch 0 3 1 ≠ 0 := by
    intro h31_0
    have hp_all0 : ∀ a : Fin 4, pderiv4 a (fun w => F_ch w 3) 0 = 0 := by
      intro a; fin_cases a
      · exact hJF_30
      · exact h31_0
      · exact hJF_32
      · exact hJF_33
    have hfderiv_F3_0 : fderiv ℝ (fun w => F_ch w 3) 0 = 0 := by
      ext v
      rw [fderiv_apply_eq_sum_pderiv4 (fun w => F_ch w 3) 0 v]
      simp only [hp_all0, mul_zero, Finset.sum_const_zero, _root_.zero_apply]
    have hdet_Φ0 : ((fderiv ℝ C_ax.Φ_chart 0 : Vec4 →ₗ[ℝ] Vec4).det) ≠ 0 :=
      det_fderiv4_ne_zero_of_isUnit_jacobianMat4 hΦ_d0 (C_ax.jac_unit 0 h0_C)
    let L_Φ : Vec4 ≃L[ℝ] Vec4 :=
      (fderiv ℝ C_ax.Φ_chart 0).toContinuousLinearEquivOfDetNeZero hdet_Φ0
    have hLΦ_coe : (L_Φ : Vec4 →L[ℝ] Vec4) = fderiv ℝ C_ax.Φ_chart 0 :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet_Φ0
    have hz_d : DifferentiableAt ℝ W_pot.z_Weyl q_ax :=
      (W_pot.z_Weyl_fderiv q_ax (W_pot.Q_sub_W_ball' hq_ax_Q)).differentiableAt
    have hfderiv_z0 : fderiv ℝ W_pot.z_Weyl q_ax = 0 := by
      ext u
      let w4 : Vec4 := L_Φ.symm (spacetimePoint4 0 u)
      have hΦ_w4 : fderiv ℝ C_ax.Φ_chart 0 w4 = spacetimePoint4 0 u := by
        rw [← hLΦ_coe]; exact L_Φ.apply_symm_apply (spacetimePoint4 0 u)
      let sp_clm : Vec4 →L[ℝ] Vec3 := ContinuousLinearMap.pi fun i => coordCLM4 i.succ
      have hπ_eq : π_ch = sp_clm ∘ C_ax.Φ_chart := by
        ext z i; rfl
      have hπ_w4 : fderiv ℝ π_ch 0 w4 = u := by
        rw [hπ_eq, (sp_clm.hasFDerivAt.comp 0 hΦ_d0.hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply, hΦ_w4]
        ext i; rfl
      have hcomp_F3 : fderiv ℝ (fun w => F_ch w 3) 0 w4 = fderiv ℝ W_pot.z_Weyl q_ax u := by
        have hfn : (fun w => F_ch w 3) = W_pot.z_Weyl ∘ π_ch := by
          ext z; simp only [F_ch, mkVec4_three, Function.comp_apply, π_ch]
        have hz_d' : DifferentiableAt ℝ W_pot.z_Weyl (π_ch 0) := by rwa [hπ_0]
        rw [hfn, (hz_d'.hasFDerivAt.comp 0 hπ_d0.hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply, hπ_0, hπ_w4]
      rw [← hcomp_F3, hfderiv_F3_0, _root_.zero_apply, _root_.zero_apply]
    exact W_pot.z_Weyl_fderiv_ne_zero_axis_Q q_ax hq_ax_Q hZ_ax hfderiv_z0
  have hAB0_sq : (A_sm 0) ^ 2 + (B_sm 0) ^ 2 = 1 := by
    dsimp only [A_sm, B_sm]
    calc (k₁ * Real.cos (Θ_rel 0) - k₂ * Real.sin (Θ_rel 0)) ^ 2 +
          (k₁ * Real.sin (Θ_rel 0) + k₂ * Real.cos (Θ_rel 0)) ^ 2
        = (k₁ ^ 2 + k₂ ^ 2) * ((Real.cos (Θ_rel 0)) ^ 2 + (Real.sin (Θ_rel 0)) ^ 2) := by ring
      _ = 1 := by rw [hk_sq, Real.cos_sq_add_sin_sq, mul_one]
  have hdet_eq : (jacobianMat4 F_ch 0).det = jacobianMat4 F_ch 0 3 1 * Ω_W 0 := by
    rw [det_fin4_expand]
    rw [hJF_00, hJF_10, hJF_20, hJF_30, hJF_11, hJF_21, hJF_32, hJF_33,
        hJF_12, hJF_22, hJF_13, hJF_23]
    have hsq_Ω : (Real.sqrt (Ω_W 0)) ^ 2 = Ω_W 0 := Real.sq_sqrt (le_of_lt hΩW0_pos)
    linear_combination
      (jacobianMat4 F_ch 0 3 1) * ((A_sm 0) ^ 2 + (B_sm 0) ^ 2) * hsq_Ω +
        (jacobianMat4 F_ch 0 3 1) * Ω_W 0 * hAB0_sq
  rw [isUnit_iff_ne_zero, hdet_eq]
  exact mul_ne_zero hJF_31_ne (ne_of_gt hΩW0_pos)

private lemma bochner_axis_weylCyl_smooth_and_jac_unit4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {τ_glob : Vec3 → ℝ} (hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ_glob S.toExterior.Q)
    {Ψ_cyl_inv_off Ψ_cyl_off : Vec4 → Vec4}
    (hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv_off (offAxisExterior4 S A))
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_inv_maps : MapsTo Ψ_cyl_inv_off (offAxisExterior4 S A)
      {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2})
    (hΨ_maps : MapsTo Ψ_cyl_off {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2}
      (offAxisExterior4 S A))
    (hleft_inv_off : ∀ x ∈ offAxisExterior4 S A, Ψ_cyl_off (Ψ_cyl_inv_off x) = x)
    (hcoords_off : ∀ x ∈ offAxisExterior4 S A,
      (Ψ_cyl_inv_off x) 0 = x 0 + τ_glob (spatialProj4 x) ∧
      (Ψ_cyl_inv_off x) 3 = W_pot.z_Weyl (spatialProj4 x) ∧
      ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 = (weylRho4 S A x) ^ 2)
    (hst_equiv_off : ∀ s : ℝ, ∀ x ∈ offAxisExterior4 S A,
      Ψ_cyl_inv_off (stationaryFlow4 s x) = stationaryFlow4 s (Ψ_cyl_inv_off x))
    (hweyl_jac : ∀ y ∈ weylHalfSpace4,
      Ψ_cyl_inv_off (Ψ_cyl_off (weylToCyl4 y)) = weylToCyl4 y ∧
      jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y =
        weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_cyl_off (weylToCyl4 y))) :
    let Ψ_cyl_inv : Vec4 → Vec4 := fun x =>
      if A.Z x = 0 then
        mkVec4 (x 0 + τ_glob (spatialProj4 x)) 0 0 (W_pot.z_Weyl (spatialProj4 x))
      else
        Ψ_cyl_inv_off x
    ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv S.toExterior.exteriorDomain ∧
    (∀ x ∈ S.toExterior.exteriorDomain, IsUnit (jacobianMat4 Ψ_cyl_inv x).det) := by
  intro Ψ_cyl_inv
  let S₀ := S.toExterior
  let E_off := offAxisExterior4 S A
  have hE_open : IsOpen E_off := isOpen_offAxisExterior4 S A
  have hExt_open : IsOpen S₀.exteriorDomain := isOpen_stationaryCylinder4 S₀.isOpen_Q
  let U_cyl_off : Set Vec4 := {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2}
  have hUcyl_open : IsOpen U_cyl_off :=
    isOpen_Ioi.preimage (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2))
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  -- Stationary equivariance of `Ψ_cyl_inv` across all of `S₀.exteriorDomain`:
  have hZ_st : ∀ (s : ℝ) {x : Vec4}, x ∈ S₀.exteriorDomain →
      A.Z (stationaryFlow4 s x) = A.Z x := by
    intro s x hx
    have hxs : stationaryFlow4 s x ∈ S₀.exteriorDomain := hx
    ext μ
    rw [← A.periodic_flow.flow_generator _ hxs μ,
        ← A.periodic_flow.flow_generator _ hx μ]
    have hfl : (fun τ : ℝ => A.Φ τ (stationaryFlow4 s x) μ) =
        fun τ : ℝ => A.Φ τ x μ + (s • basisVec4 0 : Vec4) μ := by
      ext τ
      rw [A.periodic_flow.flow_stationary τ s x hx, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hΨ_st : ∀ (s : ℝ) {x : Vec4}, x ∈ S₀.exteriorDomain →
      Ψ_cyl_inv (stationaryFlow4 s x) = stationaryFlow4 s (Ψ_cyl_inv x) := by
    intro s x hx
    dsimp only [Ψ_cyl_inv]
    rw [hZ_st s hx]
    by_cases hZ0 : A.Z x = 0
    · simp only [hZ0, ↓reduceIte]
      ext μ; cases μ using Fin.cases with
      | zero =>
          simp only [stationaryFlow4, spacetimePoint4, Fin.cases_zero, mkVec4_zero,
            spatialProj4_spacetimePoint4]
          ring
      | succ i =>
          fin_cases i <;> rfl
    · simp only [hZ0, ↓reduceIte]
      exact hst_equiv_off s x ((mem_offAxisExterior4_iff S A x).mpr ⟨hx, hZ0⟩)
  -- At any slice axis point `(0, q_ax)` (`q_ax ∈ S₀.Q`, `A.Z (0, q_ax) = 0`), `Ψ_cyl_inv` is
  -- `ContDiffAt ℝ ⊤` and has invertible Jacobian:
  have hslice_axis : ∀ {q_ax : Vec3}, q_ax ∈ S₀.Q → A.Z (spacetimePoint4 0 q_ax) = 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) Ψ_cyl_inv (spacetimePoint4 0 q_ax) ∧
      IsUnit (jacobianMat4 Ψ_cyl_inv (spacetimePoint4 0 q_ax)).det := by
    intro q_ax hq_ax_Q hZ_ax
    have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := fun q hq => E_col.W_ext_eq ▸ Or.inr hq
    have hq_ax_Wext : q_ax ∈ E_col.W_ext := hQ_sub_Wext hq_ax_Q
    have hZext_ax : E_col.Z_ext (spacetimePoint4 0 q_ax) = 0 :=
      (E_col.agrees_Z_on_Q _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q)).trans hZ_ax
    obtain ⟨C_ax, _⟩ := (exists_stationary_rot23_bochner_chart4 S A E_col
      hq_ax_Wext hZext_ax S₀.isOpen_Q hQ_sub_Wext hq_ax_Q).2
    obtain ⟨δ₁, F_ch, hδ₁_pos, _, hF_cd, hF_eq, hJF_unit⟩ :=
      bochner_axis_chart_weylCyl_factorization4 S A E_col G_tw D_out W_pot hτ_cd
        hΨ_inv_cd hΨ_cd hΨ_inv_maps hΨ_maps hleft_inv_off hcoords_off hweyl_jac
        hq_ax_Q hZ_ax C_ax
    let x₀ := spacetimePoint4 0 q_ax
    let U_ax : Set Vec4 := {x ∈ stationaryCylinder4 C_ax.V_q | C_ax.Φ_chart_inv x ∈ rot23Box4 δ₁}
    have hUax_open : IsOpen U_ax :=
      C_ax.Φ_chart_inv_smooth.continuousOn.isOpen_inter_preimage
        (isOpen_stationaryCylinder4 C_ax.V_q_open) (isOpen_rot23Box4 δ₁)
    have hx₀_Uax : x₀ ∈ U_ax :=
      ⟨C_ax.q₀_mem_V_q, by rw [C_ax.Φ_chart_inv_zero]; exact zero_mem_rot23Box4 hδ₁_pos⟩
    have hcomp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (F_ch ∘ C_ax.Φ_chart_inv) U_ax :=
      hF_cd.comp (C_ax.Φ_chart_inv_smooth.mono fun _ hx => hx.1) fun _ hx => hx.2
    have hev_Ψ : Ψ_cyl_inv =ᶠ[nhds x₀] (F_ch ∘ C_ax.Φ_chart_inv) := by
      filter_upwards [hUax_open.mem_nhds hx₀_Uax] with x ⟨hx_Vq, hx_B₁⟩
      dsimp only [Function.comp_apply]
      rw [← hF_eq _ hx_B₁, C_ax.Φ_chart_right_inv x hx_Vq]
    have hΨ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_cyl_inv x₀ :=
      (hcomp_cd.contDiffAt (hUax_open.mem_nhds hx₀_Uax)).congr_of_eventuallyEq hev_Ψ
    have hΨ_d0 : DifferentiableAt ℝ Ψ_cyl_inv (C_ax.Φ_chart 0) := by
      rw [C_ax.Φ_chart_zero]
      exact (hΨ_at.of_le h1_le_top).differentiableAt one_ne_zero
    have hΦ_d0 : DifferentiableAt ℝ C_ax.Φ_chart 0 :=
      ((C_ax.Φ_chart_smooth.contDiffAt
        ((isOpen_rot23Box4 C_ax.δ).mem_nhds (zero_mem_rot23Box4 C_ax.δ_pos))).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hev_F : (Ψ_cyl_inv ∘ C_ax.Φ_chart) =ᶠ[nhds (0 : Vec4)] F_ch := by
      filter_upwards [(isOpen_rot23Box4 δ₁).mem_nhds (zero_mem_rot23Box4 hδ₁_pos)] with z hz
      exact hF_eq z hz
    have hJF_chain : jacobianMat4 F_ch 0 =
        jacobianMat4 Ψ_cyl_inv x₀ * jacobianMat4 C_ax.Φ_chart 0 := by
      have h1 : jacobianMat4 F_ch 0 = jacobianMat4 (Ψ_cyl_inv ∘ C_ax.Φ_chart) 0 := by
        ext μ ν; unfold jacobianMat4; dsimp only [Matrix.of_apply]
        exact pderiv4_eq_of_eventuallyEq (hev_F.symm.fun_comp (fun v => v μ)) ν
      rw [h1, jacobianMat4_comp hΨ_d0 hΦ_d0, C_ax.Φ_chart_zero]
    have hdet_mul : (jacobianMat4 F_ch 0).det =
        (jacobianMat4 Ψ_cyl_inv x₀).det * (jacobianMat4 C_ax.Φ_chart 0).det := by
      rw [hJF_chain, Matrix.det_mul]
    rw [isUnit_iff_ne_zero] at hJF_unit ⊢
    rw [hdet_mul] at hJF_unit
    exact ⟨hΨ_at, left_ne_zero_of_mul hJF_unit⟩
  -- Extend to arbitrary `x ∈ S₀.exteriorDomain` (off-axis and arbitrary-`t` on-axis):
  have hpointwise : ∀ x ∈ S₀.exteriorDomain,
      ContDiffAt ℝ (⊤ : ℕ∞) Ψ_cyl_inv x ∧ IsUnit (jacobianMat4 Ψ_cyl_inv x).det := by
    intro x hx
    by_cases hZ0 : A.Z x = 0
    · let t := x 0
      let q := spatialProj4 x
      let x₀ := spacetimePoint4 0 q
      have hq_Q : q ∈ S₀.Q := hx
      have hx_st : stationaryFlow4 (-t) x = x₀ := by
        ext μ; cases μ using Fin.cases with
        | zero =>
            simp only [t, x₀, stationaryFlow4, spacetimePoint4, Fin.cases_zero]; ring
        | succ i => rfl
      have hZ_q : A.Z x₀ = 0 := by
        rw [← hx_st, hZ_st (-t) hx, hZ0]
      obtain ⟨hat0, hunit0⟩ := hslice_axis hq_Q hZ_q
      have hst_cd : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 s) := fun s => by
        have hfn : stationaryFlow4 s = fun w : Vec4 => w + s • basisVec4 0 :=
          funext fun w => stationaryFlow4_eq_add_smul s w
        rw [hfn]; exact contDiff_id.add contDiff_const
      have hJ_st : ∀ (s : ℝ) (w : Vec4), jacobianMat4 (stationaryFlow4 s) w = 1 := by
        intro s w
        ext μ ν
        change pderiv4 ν (fun y : Vec4 => stationaryFlow4 s y μ) w =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν
        have hfn : (fun y : Vec4 => stationaryFlow4 s y μ) =
            fun y : Vec4 => y μ + (s • basisVec4 0 : Vec4) μ := by
          ext y; rw [stationaryFlow4_eq_add_smul]; rfl
        have hd_y : DifferentiableAt ℝ (fun y : Vec4 => y μ) w :=
          show DifferentiableAt ℝ (coordCLM4 μ) w from (coordCLM4 μ).differentiableAt
        rw [hfn, pderiv4_add hd_y (differentiableAt_const _) ν,
            pderiv4_coord, pderiv4_const, add_zero, Matrix.one_apply]
      let G_t : Vec4 → Vec4 := stationaryFlow4 t ∘ Ψ_cyl_inv ∘ stationaryFlow4 (-t)
      have hev_t : Ψ_cyl_inv =ᶠ[nhds x] G_t := by
        filter_upwards [hExt_open.mem_nhds hx] with w hw
        dsimp only [G_t, Function.comp_apply]
        rw [hΨ_st (-t) hw]
        ext μ; cases μ using Fin.cases with
        | zero =>
            simp only [stationaryFlow4, spacetimePoint4, Fin.cases_zero]; ring
        | succ i => rfl
      have hGt_at : ContDiffAt ℝ (⊤ : ℕ∞) G_t x :=
        (hst_cd t).contDiffAt.comp x
          (ContDiffAt.comp x (by rw [hx_st]; exact hat0) (hst_cd (-t)).contDiffAt)
      have hΨ_at_x : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_cyl_inv x := hGt_at.congr_of_eventuallyEq hev_t
      have hΨ_d0 : DifferentiableAt ℝ Ψ_cyl_inv (stationaryFlow4 (-t) x) := by
        rw [hx_st]; exact (hat0.of_le h1_le_top).differentiableAt one_ne_zero
      have hJ_eq : jacobianMat4 Ψ_cyl_inv x = jacobianMat4 Ψ_cyl_inv x₀ := by
        have h1 : jacobianMat4 Ψ_cyl_inv x = jacobianMat4 G_t x := by
          ext μ ν; unfold jacobianMat4; dsimp only [Matrix.of_apply]
          exact pderiv4_eq_of_eventuallyEq (hev_t.fun_comp (fun v => v μ)) ν
        have hd_inner : DifferentiableAt ℝ (Ψ_cyl_inv ∘ stationaryFlow4 (-t)) x :=
          hΨ_d0.comp x ((hst_cd (-t)).differentiable (by simp) x)
        have hd_outer : DifferentiableAt ℝ (stationaryFlow4 t)
            ((Ψ_cyl_inv ∘ stationaryFlow4 (-t)) x) :=
          (hst_cd t).differentiable (by simp) _
        rw [h1]
        change jacobianMat4 (stationaryFlow4 t ∘ (Ψ_cyl_inv ∘ stationaryFlow4 (-t))) x = _
        rw [jacobianMat4_comp hd_outer hd_inner, hJ_st t _, Matrix.one_mul,
            jacobianMat4_comp hΨ_d0 ((hst_cd (-t)).differentiable (by simp) x),
            hJ_st (-t) x, Matrix.mul_one, hx_st]
      rw [hJ_eq]
      exact ⟨hΨ_at_x, hunit0⟩
    · have hx_off : x ∈ E_off := (mem_offAxisExterior4_iff S A x).mpr ⟨hx, hZ0⟩
      have hev_off : Ψ_cyl_inv =ᶠ[nhds x] Ψ_cyl_inv_off := by
        filter_upwards [hE_open.mem_nhds hx_off] with w hw
        dsimp only [Ψ_cyl_inv]
        simp only [((mem_offAxisExterior4_iff S A w).mp hw).2, ↓reduceIte]
      have hat : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_cyl_inv x :=
        (hΨ_inv_cd.contDiffAt (hE_open.mem_nhds hx_off)).congr_of_eventuallyEq hev_off
      have hd_inv : DifferentiableAt ℝ Ψ_cyl_inv_off x :=
        ((hΨ_inv_cd.contDiffAt (hE_open.mem_nhds hx_off)).of_le h1_le_top).differentiableAt
          one_ne_zero
      have hd_off : DifferentiableAt ℝ Ψ_cyl_off (Ψ_cyl_inv_off x) :=
        ((hΨ_cd.contDiffAt (hUcyl_open.mem_nhds (hΨ_inv_maps hx_off))).of_le
          h1_le_top).differentiableAt one_ne_zero
      have hev_id : (Ψ_cyl_off ∘ Ψ_cyl_inv_off) =ᶠ[nhds x] id := by
        filter_upwards [hE_open.mem_nhds hx_off] with w hw using hleft_inv_off w hw
      have hJ_id : jacobianMat4 (Ψ_cyl_off ∘ Ψ_cyl_inv_off) x = 1 := by
        ext μ ν
        change pderiv4 ν (fun z => (Ψ_cyl_off ∘ Ψ_cyl_inv_off) z μ) x =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν
        have hev_μ : (fun z => (Ψ_cyl_off ∘ Ψ_cyl_inv_off) z μ) =ᶠ[nhds x] fun v : Vec4 => v μ :=
          hev_id.fun_comp (fun v => v μ)
        rw [pderiv4_eq_of_eventuallyEq hev_μ ν, pderiv4_coord, Matrix.one_apply]
      rw [jacobianMat4_comp hd_off hd_inv] at hJ_id
      have hJ_eq : jacobianMat4 Ψ_cyl_inv x = jacobianMat4 Ψ_cyl_inv_off x := by
        ext μ ν; unfold jacobianMat4; dsimp only [Matrix.of_apply]
        exact pderiv4_eq_of_eventuallyEq (hev_off.fun_comp (fun v => v μ)) ν
      have hdet1 := congr_arg Matrix.det hJ_id
      rw [Matrix.det_mul, Matrix.det_one] at hdet1
      refine ⟨hat, ?_⟩
      rw [hJ_eq, isUnit_iff_ne_zero]
      intro h0; rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1
  exact ⟨fun x hx => (hpointwise x hx).1.contDiffWithinAt, fun x hx => (hpointwise x hx).2⟩


/-! ### 6. Global extremal Kerr–Schild Lorentzian isometry across `ℝ × Q` -/

/-- Stage II global Weyl–Mazur–Kerr–Schild isometry theorem from global smooth exterior
axisymmetry (`GlobalSmoothExteriorAxisymmetry4 S`) with zero orthogonal nontrapping calls. -/
theorem exists_global_extremal_kerr_isometry4_of_axisymmetry
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    Nonempty (GlobalExtremalKerrIsometry4 S) := by
  let S₀ := S.toExterior
  have hExt_open : IsOpen S₀.exteriorDomain := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨E_col⟩ := exists_extended_collar_axisymmetry_data4 S A
  obtain ⟨G_tw⟩ := exists_global_axial_twist_data4 S A E_col
  obtain ⟨D_out⟩ := exists_outer_aligned_bochner_data4 S A
  obtain ⟨W_pot⟩ := exists_weyl_conjugate_potential_data4 S A E_col G_tw D_out
  obtain ⟨ha_KS, _, _, hΩ_rot_eq⟩ :=
    horizon_angular_velocity_eq_extremal4 S A E_col G_tw D_out W_pot
  let a_KS : ℝ := D_out.ε_z * W_pot.a_W
  change |a_KS| = G_tw.M at ha_KS
  change S₀.Ω_rot = a_KS / (2 * G_tw.M ^ 2) at hΩ_rot_eq
  obtain ⟨τ_glob, Ψ_cyl_inv_off, Ψ_cyl_off, hτ_cd, _, _,
    hΨ_inv_off_cd, hΨ_off_cd, hΨ_inv_off_maps, hΨ_off_maps,
    hleft_inv_off, hright_inv_off, hcoords_off, hst_equiv_off, hax_equiv_off,
    hweyl_jac, hpb_off⟩ :=
    exists_offAxis_weylCyl_diffeomorphism4 S A E_col G_tw D_out W_pot
  let Ψ_cyl_inv : Vec4 → Vec4 := fun x =>
    if A.Z x = 0 then
      mkVec4 (x 0 + τ_glob (spatialProj4 x)) 0 0 (W_pot.z_Weyl (spatialProj4 x))
    else
      Ψ_cyl_inv_off x
  obtain ⟨hΨ_cyl_inv_cd, hΨ_cyl_inv_unit⟩ :=
    bochner_axis_weylCyl_smooth_and_jac_unit4 S A E_col G_tw D_out W_pot hτ_cd
      hΨ_inv_off_cd hΨ_off_cd hΨ_inv_off_maps hΨ_off_maps hleft_inv_off hcoords_off
      hst_equiv_off hweyl_jac
  -- Global axis inverse `q_ax_of_z : ℝ \ {0} → Γ_+ ⊔ Γ_-` and global `Ψ_cyl : weylCylDomain4 → E`:
  let q_ax_of_z : ℝ → Vec3 := fun z =>
    if 0 < z then Function.invFunOn W_pot.z_Weyl W_pot.Γ_plus z
    else Function.invFunOn W_pot.z_Weyl W_pot.Γ_minus z
  have hZ_st : ∀ (s : ℝ) {x : Vec4}, x ∈ S₀.exteriorDomain →
      A.Z (stationaryFlow4 s x) = A.Z x := by
    intro s x hx
    have hxs : stationaryFlow4 s x ∈ S₀.exteriorDomain := hx
    ext μ
    rw [← A.periodic_flow.flow_generator _ hxs μ,
        ← A.periodic_flow.flow_generator _ hx μ]
    have hfl : (fun τ : ℝ => A.Φ τ (stationaryFlow4 s x) μ) =
        fun τ : ℝ => A.Φ τ x μ + (s • basisVec4 0 : Vec4) μ := by
      ext τ
      rw [A.periodic_flow.flow_stationary τ s x hx, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hZ_slice : ∀ {x : Vec4}, x ∈ S₀.exteriorDomain →
      A.Z (spacetimePoint4 0 (spatialProj4 x)) = A.Z x := by
    intro x hx
    have hst : stationaryFlow4 (-(x 0)) x = spacetimePoint4 0 (spatialProj4 x) := by
      ext μ; cases μ using Fin.cases with
      | zero => simp only [stationaryFlow4, spacetimePoint4, Fin.cases_zero]; ring
      | succ i => rfl
    rw [← hst, hZ_st (-(x 0)) hx]
  have hq_ax_right : ∀ {z : ℝ}, z ≠ 0 →
      q_ax_of_z z ∈ S₀.Q ∧
      A.Z (spacetimePoint4 0 (q_ax_of_z z)) = 0 ∧
      W_pot.z_Weyl (q_ax_of_z z) = z := by
    intro z hz_ne
    rcases lt_trichotomy 0 z with hz_pos | rfl | hz_neg
    · dsimp only [q_ax_of_z]
      simp only [hz_pos, ↓reduceIte]
      obtain ⟨q, hq_Γ, hzq⟩ := W_pot.bijOn_Γ_plus.surjOn hz_pos
      have hinv := Function.invFunOn_pos (f := W_pot.z_Weyl) (s := W_pot.Γ_plus) (b := z)
        ⟨q, hq_Γ, hzq⟩
      have hmem : Function.invFunOn W_pot.z_Weyl W_pot.Γ_plus z ∈
          {q' ∈ S₀.Q | A.Z (spacetimePoint4 0 q') = 0 ∧ 0 < W_pot.z_Weyl q'} := by
        rw [← W_pot.Γ_plus_def]; exact hinv.1
      exact ⟨hmem.1, hmem.2.1, hinv.2⟩
    · exact absurd rfl hz_ne
    · have hnot_pos : ¬ 0 < z := not_lt.mpr (le_of_lt hz_neg)
      dsimp only [q_ax_of_z]
      simp only [hnot_pos, ↓reduceIte]
      obtain ⟨q, hq_Γ, hzq⟩ := W_pot.bijOn_Γ_minus.surjOn hz_neg
      have hinv := Function.invFunOn_pos (f := W_pot.z_Weyl) (s := W_pot.Γ_minus) (b := z)
        ⟨q, hq_Γ, hzq⟩
      have hmem : Function.invFunOn W_pot.z_Weyl W_pot.Γ_minus z ∈
          {q' ∈ S₀.Q | A.Z (spacetimePoint4 0 q') = 0 ∧ W_pot.z_Weyl q' < 0} := by
        rw [← W_pot.Γ_minus_def]; exact hinv.1
      exact ⟨hmem.1, hmem.2.1, hinv.2⟩
  have hq_ax_left : ∀ {q : Vec3}, q ∈ S₀.Q → A.Z (spacetimePoint4 0 q) = 0 →
      q_ax_of_z (W_pot.z_Weyl q) = q := by
    intro q hq_Q hZ0
    have hsplit : q ∈ W_pot.Γ_plus ∪ W_pot.Γ_minus := by
      rw [← W_pot.axis_split]; exact ⟨hq_Q, hZ0⟩
    rcases hsplit with hq_p | hq_m
    · have hmem : q ∈ {q' ∈ S₀.Q | A.Z (spacetimePoint4 0 q') = 0 ∧ 0 < W_pot.z_Weyl q'} := by
        rwa [← W_pot.Γ_plus_def]
      dsimp only [q_ax_of_z]
      simp only [hmem.2.2, ↓reduceIte]
      have hinv := Function.invFunOn_pos (f := W_pot.z_Weyl) (s := W_pot.Γ_plus)
        (b := W_pot.z_Weyl q) ⟨q, hq_p, rfl⟩
      exact W_pot.bijOn_Γ_plus.injOn hinv.1 hq_p hinv.2
    · have hmem : q ∈ {q' ∈ S₀.Q | A.Z (spacetimePoint4 0 q') = 0 ∧ W_pot.z_Weyl q' < 0} := by
        rwa [← W_pot.Γ_minus_def]
      have hnot_pos : ¬ 0 < W_pot.z_Weyl q := not_lt.mpr (le_of_lt hmem.2.2)
      dsimp only [q_ax_of_z]
      simp only [hnot_pos, ↓reduceIte]
      have hinv := Function.invFunOn_pos (f := W_pot.z_Weyl) (s := W_pot.Γ_minus)
        (b := W_pot.z_Weyl q) ⟨q, hq_m, rfl⟩
      exact W_pot.bijOn_Γ_minus.injOn hinv.1 hq_m hinv.2
  let Ψ_cyl : Vec4 → Vec4 := fun u =>
    if (u 1) ^ 2 + (u 2) ^ 2 = 0 then
      let q := q_ax_of_z (u 3)
      spacetimePoint4 (u 0 - τ_glob q) q
    else
      Ψ_cyl_off u
  have hΨ_cyl_inv_maps : MapsTo Ψ_cyl_inv S₀.exteriorDomain weylCylDomain4 := by
    intro x hx
    change ((Ψ_cyl_inv x) 1) ^ 2 + ((Ψ_cyl_inv x) 2) ^ 2 + ((Ψ_cyl_inv x) 3) ^ 2 ≠ 0
    dsimp only [Ψ_cyl_inv]
    by_cases hZ0 : A.Z x = 0
    · simp only [hZ0, ↓reduceIte, mkVec4_one, mkVec4_two, mkVec4_three,
        zero_pow two_ne_zero, add_zero, zero_add]
      exact pow_ne_zero 2 (W_pot.axis_z_Weyl_ne_zero _ hx ((hZ_slice hx).trans hZ0))
    · simp only [hZ0, ↓reduceIte]
      have hu : Ψ_cyl_inv_off x ∈ {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2} :=
        hΨ_inv_off_maps ((mem_offAxisExterior4_iff S A x).mpr ⟨hx, hZ0⟩)
      have hpos : 0 < ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 := hu
      exact ne_of_gt (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))
  have hΨ_cyl_maps : MapsTo Ψ_cyl weylCylDomain4 S₀.exteriorDomain := by
    intro u hu
    dsimp only [Ψ_cyl]
    by_cases h12 : (u 1) ^ 2 + (u 2) ^ 2 = 0
    · simp only [h12, ↓reduceIte]
      have hu_ne : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 := hu
      rw [h12, zero_add] at hu_ne
      have hu3_ne : u 3 ≠ 0 := fun h0 => hu_ne (by rw [h0, zero_pow two_ne_zero])
      exact (mem_stationaryCylinder4_spacetimePoint4 S₀.Q _ _).mpr (hq_ax_right hu3_ne).1
    · simp only [h12, ↓reduceIte]
      have hu_pos : 0 < (u 1) ^ 2 + (u 2) ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h12)
      exact (hΨ_off_maps hu_pos).1
  have hΨ_cyl_left_inv : ∀ x ∈ S₀.exteriorDomain, Ψ_cyl (Ψ_cyl_inv x) = x := by
    intro x hx
    by_cases hZ0 : A.Z x = 0
    · have hu : Ψ_cyl_inv x =
          mkVec4 (x 0 + τ_glob (spatialProj4 x)) 0 0 (W_pot.z_Weyl (spatialProj4 x)) := by
        dsimp only [Ψ_cyl_inv]; simp only [hZ0, ↓reduceIte]
      rw [hu]
      dsimp only [Ψ_cyl]
      have h00 : ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0 := by norm_num
      simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, h00, ↓reduceIte]
      rw [hq_ax_left hx ((hZ_slice hx).trans hZ0)]
      have hsub : x 0 + τ_glob (spatialProj4 x) - τ_glob (spatialProj4 x) = x 0 := by ring
      rw [hsub, spacetimePoint4_eta]
    · have hx_off : x ∈ offAxisExterior4 S A :=
        (mem_offAxisExterior4_iff S A x).mpr ⟨hx, hZ0⟩
      have hu_eq : Ψ_cyl_inv x = Ψ_cyl_inv_off x := by
        dsimp only [Ψ_cyl_inv]; simp only [hZ0, ↓reduceIte]
      have hu_pos : 0 < ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 :=
        hΨ_inv_off_maps hx_off
      rw [hu_eq]
      dsimp only [Ψ_cyl]
      simp only [ne_of_gt hu_pos, ↓reduceIte]
      exact hleft_inv_off x hx_off
  have hΨ_cyl_right_inv : ∀ u ∈ weylCylDomain4, Ψ_cyl_inv (Ψ_cyl u) = u := by
    intro u hu
    by_cases h12 : (u 1) ^ 2 + (u 2) ^ 2 = 0
    · have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
      have hu_ne : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≠ 0 := hu
      rw [h12, zero_add] at hu_ne
      have hu3_ne : u 3 ≠ 0 := fun h0 => hu_ne (by rw [h0, zero_pow two_ne_zero])
      obtain ⟨hq_Q, hZq0, hzq⟩ := hq_ax_right hu3_ne
      let t_u := u 0 - τ_glob (q_ax_of_z (u 3))
      have hx_eq : Ψ_cyl u = spacetimePoint4 t_u (q_ax_of_z (u 3)) := by
        dsimp only [Ψ_cyl, t_u]; simp only [h12, ↓reduceIte]
      have hx_E : spacetimePoint4 t_u (q_ax_of_z (u 3)) ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q _ _).mpr hq_Q
      have hZx0 : A.Z (spacetimePoint4 t_u (q_ax_of_z (u 3))) = 0 := by
        rw [← hZ_slice hx_E, spatialProj4_spacetimePoint4]; exact hZq0
      rw [hx_eq]
      dsimp only [Ψ_cyl_inv]
      simp only [hZx0, ↓reduceIte, spatialProj4_spacetimePoint4, hzq]
      ext μ; fin_cases μ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, spacetimePoint4, Fin.cases_zero,
          t_u, hu1, hu2]
      ring
    · have hu_pos : 0 < (u 1) ^ 2 + (u 2) ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h12)
      have hx_eq : Ψ_cyl u = Ψ_cyl_off u := by
        dsimp only [Ψ_cyl]; simp only [h12, ↓reduceIte]
      have hx_off : Ψ_cyl_off u ∈ offAxisExterior4 S A := hΨ_off_maps hu_pos
      rw [hx_eq]
      dsimp only [Ψ_cyl_inv]
      simp only [((mem_offAxisExterior4_iff S A _).mp hx_off).2, ↓reduceIte]
      exact hright_inv_off u hu_pos
  have hΨ_cyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl weylCylDomain4 := by
    intro u₀ hu₀
    let x₀ := Ψ_cyl u₀
    have hx₀_E : x₀ ∈ S₀.exteriorDomain := hΨ_cyl_maps hu₀
    have hFx₀ : Ψ_cyl_inv x₀ = u₀ := hΨ_cyl_right_inv u₀ hu₀
    obtain ⟨U', V', G, _, _, hU'_sub, hV'_open, hu₀_V'_raw, hG_cd, _, hG_maps, _, hFG_raw⟩ :=
      exists_smooth_local_inverse4 hExt_open hΨ_cyl_inv_cd hΨ_cyl_inv_unit hx₀_E
    have hu₀_V' : Ψ_cyl_inv x₀ ∈ V' := hu₀_V'_raw
    rw [hFx₀] at hu₀_V'
    have hFG : ∀ y ∈ V', Ψ_cyl_inv (G y) = y := hFG_raw
    have hev_G : Ψ_cyl =ᶠ[nhds u₀] G := by
      filter_upwards [(hV'_open.inter isOpen_weylCylDomain4).mem_nhds ⟨hu₀_V', hu₀⟩]
        with u ⟨hu_V', _⟩
      have hGu_E : G u ∈ S₀.exteriorDomain := hU'_sub (hG_maps hu_V')
      calc Ψ_cyl u
          = Ψ_cyl (Ψ_cyl_inv (G u)) := by rw [hFG u hu_V']
        _ = G u := hΨ_cyl_left_inv (G u) hGu_E
    exact ((hG_cd.contDiffAt (hV'_open.mem_nhds hu₀_V')).congr_of_eventuallyEq
      hev_G).contDiffWithinAt
  -- Compose with `(weylCylToKerrSchild4 G_tw.M a_KS, kerrSchildToWeylCyl4 G_tw.M a_KS)`:
  let Υ : Vec4 → Vec4 := weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv
  let Υ_inv : Vec4 → Vec4 := Ψ_cyl ∘ kerrSchildToWeylCyl4 G_tw.M a_KS
  let E_EK := stationaryCylinder4 (extremalKerrExterior3 G_tw.M)
  have hEEK_open : IsOpen E_EK :=
    isOpen_stationaryCylinder4
      (isOpen_lt continuous_const
        ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).div_const _ |>.add
          (((continuous_apply 2).pow 2).div_const _)))
  have hΥ_cd_vec : ContDiffOn ℝ (⊤ : ℕ∞) Υ S₀.exteriorDomain :=
    (contDiffOn_weylCylToKerrSchild4 G_tw.M a_KS).comp hΨ_cyl_inv_cd hΨ_cyl_inv_maps
  have hΥ_inv_cd_vec : ContDiffOn ℝ (⊤ : ℕ∞) Υ_inv E_EK :=
    hΨ_cyl_cd.comp (contDiffOn_kerrSchildToWeylCyl4 G_tw.M_pos ha_KS)
      fun _ hy => (mapsTo_kerrSchildToWeylCyl4_and_norm G_tw.M_pos ha_KS hy).1
  have hΥ_maps : MapsTo Υ S₀.exteriorDomain E_EK := fun x hx =>
    (mapsTo_weylCylToKerrSchild4_and_radius G_tw.M_pos ha_KS (hΨ_cyl_inv_maps hx)).1
  have hΥ_inv_maps : MapsTo Υ_inv E_EK S₀.exteriorDomain := fun y hy =>
    hΨ_cyl_maps (mapsTo_kerrSchildToWeylCyl4_and_norm G_tw.M_pos ha_KS hy).1
  have hΥ_left_inv : ∀ x ∈ S₀.exteriorDomain, Υ_inv (Υ x) = x := by
    intro x hx
    dsimp only [Υ, Υ_inv, Function.comp_apply]
    rw [kerrSchildToWeylCyl4_left_inv G_tw.M_pos ha_KS (hΨ_cyl_inv_maps hx),
        hΨ_cyl_left_inv x hx]
  have hΥ_right_inv : ∀ y ∈ E_EK, Υ (Υ_inv y) = y := by
    intro y hy
    dsimp only [Υ, Υ_inv, Function.comp_apply]
    rw [hΨ_cyl_right_inv _ (mapsTo_kerrSchildToWeylCyl4_and_norm G_tw.M_pos ha_KS hy).1,
        weylCylToKerrSchild4_right_inv G_tw.M_pos ha_KS hy]
  -- Metric pullback across all of `S₀.exteriorDomain` by open-dense continuity:
  have hg_EK : IsSmoothLorentzianMetric4 (kerrSchildKerrMetric4 G_tw.M a_KS) E_EK :=
    (satisfiesEinsteinVacuum4_kerrSchild_on_open G_tw.M a_KS hEEK_open
      fun _ hy => (extremalKerrExterior_reg_and_radius_gt G_tw.M_pos ha_KS hy).1).toIsSmoothLorentzianMetric4
  have hpb_glob : ∀ x ∈ S₀.exteriorDomain,
      pullbackSym2_4 Υ (kerrSchildKerrMetric4 G_tw.M a_KS) x = S₀.g x := by
    have hpb_cd : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => pullbackSym2_4 Υ (kerrSchildKerrMetric4 G_tw.M a_KS) x a b)
          S₀.exteriorDomain := by
      intro a b
      have hfn : (fun x => pullbackSym2_4 Υ (kerrSchildKerrMetric4 G_tw.M a_KS) x a b) =
          fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 Υ x μ a * kerrSchildKerrMetric4 G_tw.M a_KS (Υ x) μ ν *
              jacobianMat4 Υ x ν b := by
        ext x
        simp only [pullbackSym2_4, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hfn]
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_pderiv4_top a hExt_open
          ((coordCLM4 μ).contDiff.comp_contDiffOn hΥ_cd_vec)).mul
          ((hg_EK.smooth μ ν).comp hΥ_cd_vec hΥ_maps)).mul
          (contDiffOn_pderiv4_top b hExt_open
            ((coordCLM4 ν).contDiff.comp_contDiffOn hΥ_cd_vec))
    have hpb_eq_off : ∀ x ∈ offAxisExterior4 S A,
        pullbackSym2_4 Υ (kerrSchildKerrMetric4 G_tw.M a_KS) x = S₀.g x := by
      intro x hx
      have hev : Υ =ᶠ[nhds x] (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off) := by
        filter_upwards [(isOpen_offAxisExterior4 S A).mem_nhds hx] with w hw
        dsimp only [Υ, Ψ_cyl_inv, Function.comp_apply]
        simp only [((mem_offAxisExterior4_iff S A w).mp hw).2, ↓reduceIte]
      have hJ : jacobianMat4 Υ x =
          jacobianMat4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off) x := by
        ext μ ν; unfold jacobianMat4; dsimp only [Matrix.of_apply]
        exact pderiv4_eq_of_eventuallyEq (hev.fun_comp (fun v => v μ)) ν
      have hpt : Υ x = (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off) x := hev.eq_of_nhds
      have h1 : pullbackSym2_4 Υ (kerrSchildKerrMetric4 G_tw.M a_KS) x =
          pullbackSym2_4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off)
            (kerrSchildKerrMetric4 G_tw.M a_KS) x := by
        unfold pullbackSym2_4; rw [hJ, hpt]
      exact h1.trans (hpb_off x hx)
    intro x hx
    ext a b
    exact eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (hpb_cd a b).continuousOn
      ((S₀.vacuum.smooth a b).mono (stationaryCylinder4_mono S₀.Q_sub_Ω₃)).continuousOn
      (fun w hw => congr_fun (congr_fun (hpb_eq_off w hw) a) b) x hx
  -- Stationary and axial flow equivariance across all of `S₀.exteriorDomain`:
  have hst_equiv_glob : ∀ (s : ℝ), ∀ x ∈ S₀.exteriorDomain,
      Υ (stationaryFlow4 s x) = stationaryFlow4 s (Υ x) := by
    intro s x hx
    have hst_cont : Continuous (stationaryFlow4 s) := by
      have hfn : stationaryFlow4 s = fun w : Vec4 => w + s • basisVec4 0 :=
        funext fun w => stationaryFlow4_eq_add_smul s w
      rw [hfn]; exact continuous_id.add continuous_const
    ext μ
    exact eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΥ_cd_vec).continuousOn.comp
        hst_cont.continuousOn fun _ hw => hw)
      (((coordCLM4 μ).continuous.comp hst_cont).comp_continuousOn hΥ_cd_vec.continuousOn)
      (fun w hw => by
        dsimp only [Υ, Ψ_cyl_inv, Function.comp_apply]
        have hw_st : stationaryFlow4 s w ∈ offAxisExterior4 S A := hw
        simp only [((mem_offAxisExterior4_iff S A _).mp hw_st).2,
          ((mem_offAxisExterior4_iff S A w).mp hw).2, ↓reduceIte]
        rw [hst_equiv_off s w hw, weylCylToKerrSchild4_stationaryFlow4])
      x hx
  have hax_equiv_glob : ∀ (θ : ℝ), ∀ x ∈ S₀.exteriorDomain,
      Υ (A.Φ θ x) = axialFlow4 θ (Υ x) := by
    intro θ x hx
    have hΦθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (A.Φ θ) S₀.exteriorDomain :=
      (contDiffOn_pi.mpr fun ν => A.periodic_flow.flow_smooth ν).comp
        (contDiffOn_const.prodMk contDiffOn_id) fun _ hw => ⟨trivial, hw⟩
    have hax_cont : Continuous (axialFlow4 θ) := by
      apply continuous_pi; intro ν; fin_cases ν <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      · exact continuous_apply 0
      · exact (continuous_const.mul (continuous_apply 1)).sub
          (continuous_const.mul (continuous_apply 2))
      · exact (continuous_const.mul (continuous_apply 1)).add
          (continuous_const.mul (continuous_apply 2))
      · exact continuous_apply 3
    ext μ
    exact eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΥ_cd_vec).continuousOn.comp
        hΦθ_cd.continuousOn fun w hw => A.periodic_flow.flow_maps θ w hw)
      (((coordCLM4 μ).continuous.comp hax_cont).comp_continuousOn hΥ_cd_vec.continuousOn)
      (fun w hw => by
        dsimp only [Υ, Ψ_cyl_inv, Function.comp_apply]
        have hw_θ : A.Φ θ w ∈ offAxisExterior4 S A :=
          offAxisExterior4_axialFlow_maps S A θ hw
        simp only [((mem_offAxisExterior4_iff S A _).mp hw_θ).2,
          ((mem_offAxisExterior4_iff S A w).mp hw).2, ↓reduceIte]
        rw [hax_equiv_off θ w hw, weylCylToKerrSchild4_axialFlow4])
      x hx
  exact ⟨{ A with
    M := G_tw.M
    a := a_KS
    M_pos := G_tw.M_pos
    extremal_spin := ha_KS
    horizon_angular_velocity_eq := hΩ_rot_eq
    Υ := Υ
    Υ_inv := Υ_inv
    Υ_smooth := fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hΥ_cd_vec
    Υ_inv_smooth := fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hΥ_inv_cd_vec
    Υ_maps := hΥ_maps
    Υ_inv_maps := hΥ_inv_maps
    Υ_left_inv := hΥ_left_inv
    Υ_right_inv := hΥ_right_inv
    metric_pullback_eq := hpb_glob
    stationary_equivariant := hst_equiv_glob
    axial_equivariant := hax_equiv_glob }⟩

/-- Full global smooth (`C^∞`) extremal Kerr exterior uniqueness theorem combining Stage I
(`exists_global_smooth_exterior_axisymmetry4`) and Stage II
(`exists_global_extremal_kerr_isometry4_of_axisymmetry`). -/
theorem exists_global_extremal_kerr_isometry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    Nonempty (GlobalExtremalKerrIsometry4 S) := by
  obtain ⟨A⟩ := exists_global_smooth_exterior_axisymmetry4 S
  exact exists_global_extremal_kerr_isometry4_of_axisymmetry S A

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
