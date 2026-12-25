module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.ExteriorMonodromy4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.ExtremalWeylMetricDetermination4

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

/-! ### 1. Horizontal Weyl vector fields `(V_ρ, V_z, U_ρ)` and local exact Weyl charts -/

/-- Horizontal radial Weyl vector field `V_ρ = F_EK(M; ρ_4, z_4) · g⁻¹(dρ_4, ·)` on
`offAxisExterior4 S A`. -/
def weylVecRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) : VecField4 :=
  fun x μ =>
    ekConformalF G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) *
      ∑ ν : Fin 4, (S.toExterior.g x)⁻¹ μ ν * pderiv4 ν (weylRho4 S A) x

/-- Horizontal axial Weyl vector field `V_z = F_EK(M; ρ_4, z_4) · g⁻¹(dz_4, ·)` on
`offAxisExterior4 S A`. -/
def weylVecZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) : VecField4 :=
  fun x μ =>
    ekConformalF G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) *
      ∑ ν : Fin 4, (S.toExterior.g x)⁻¹ μ ν * pderiv4 ν (weylZ4 S A E_col G_tw D_out W_pot) x

/-- Globally complete logarithmic radial Weyl vector field `U_ρ = ρ_4 • V_ρ` (`d/dσ log ρ_4 = 1`)
on `offAxisExterior4 S A`. -/
def weylLogVecRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) : VecField4 :=
  fun x => weylRho4 S A x • weylVecRho4 S A E_col G_tw D_out W_pot x

lemma weylRho4_pos_offAxis
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {x : Vec4} (hx : x ∈ offAxisExterior4 S A) :
    0 < weylRho4 S A x := by
  have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S.toExterior.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 _).mpr hx.1
  exact Real.sqrt_pos.mpr
    (((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hx.2).2)

lemma contDiffOn_ekConformalF_comp_offAxis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ekConformalF G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x))
      (offAxisExterior4 S A) := by
  let U := offAxisExterior4 S A
  have hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (weylRho4 S A) U := contDiffOn_weylRho4 S A
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) (weylZ4 S A E_col G_tw D_out W_pot) U :=
    (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono fun _ hw => hw.1
  have hmaps : MapsTo
      (fun x : Vec4 => (weylRho4 S A x, weylZ4 S A E_col G_tw D_out W_pot x)) U weylHalfPlane :=
    fun x hx => weylRho4_pos_offAxis S A hx
  change ContDiffOn ℝ (⊤ : ℕ∞)
    ((fun p : ℝ × ℝ => ekConformalF G_tw.M p.1 p.2) ∘
      fun x : Vec4 => (weylRho4 S A x, weylZ4 S A E_col G_tw D_out W_pot x)) U
  exact (contDiffOn_ekConformalF G_tw.M_pos).comp (hρ_cd.prodMk hz_cd) hmaps

lemma contDiffOn_weylVecRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => weylVecRho4 S A E_col G_tw D_out W_pot x μ)
        (offAxisExterior4 S A) := by
  intro μ
  let S₀ := S.toExterior
  let U := offAxisExterior4 S A
  have hU_open : IsOpen U := isOpen_offAxisExterior4 S A
  have hgU : IsSmoothLorentzianMetric4 S₀.g U :=
    ⟨hU_open,
     fun a b => (S₀.vacuum.smooth a b).mono fun _ hx => S₀.Q_sub_Ω₃ hx.1,
     fun x hx => S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx.1)⟩
  have hF_cd := contDiffOn_ekConformalF_comp_offAxis4 S A E_col G_tw D_out W_pot
  refine hF_cd.mul (ContDiffOn.sum fun ν _ => ?_)
  exact (contDiffOn_inv_metric_entry4 hgU μ ν).mul
    (contDiffOn_pderiv4_top ν hU_open (contDiffOn_weylRho4 S A))

lemma contDiffOn_weylVecZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => weylVecZ4 S A E_col G_tw D_out W_pot x μ)
        (offAxisExterior4 S A) := by
  intro μ
  let S₀ := S.toExterior
  let U := offAxisExterior4 S A
  have hU_open : IsOpen U := isOpen_offAxisExterior4 S A
  have hgU : IsSmoothLorentzianMetric4 S₀.g U :=
    ⟨hU_open,
     fun a b => (S₀.vacuum.smooth a b).mono fun _ hx => S₀.Q_sub_Ω₃ hx.1,
     fun x hx => S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx.1)⟩
  have hF_cd := contDiffOn_ekConformalF_comp_offAxis4 S A E_col G_tw D_out W_pot
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) (weylZ4 S A E_col G_tw D_out W_pot) U :=
    (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono fun _ hw => hw.1
  refine hF_cd.mul (ContDiffOn.sum fun ν _ => ?_)
  exact (contDiffOn_inv_metric_entry4 hgU μ ν).mul (contDiffOn_pderiv4_top ν hU_open hz_cd)

lemma contDiffOn_weylLogVecRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => weylLogVecRho4 S A E_col G_tw D_out W_pot x μ)
        (offAxisExterior4 S A) :=
  fun μ => (contDiffOn_weylRho4 S A).mul (contDiffOn_weylVecRho4 S A E_col G_tw D_out W_pot μ)

private lemma pderiv4_zero_of_shift_eq
    {f : Vec4 → ℝ} {x : Vec4} {μ : Fin 4}
    (hconst : ∀ t : ℝ, f (x + t • basisVec4 μ) = f x) :
    pderiv4 μ f x = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hsh : HasDerivAt (fun t : ℝ => x + t • basisVec4 μ) (basisVec4 μ) 0 := by
      have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 μ)).const_add x
      rwa [one_smul] at h0
    have hsh0 : x + (0 : ℝ) • basisVec4 μ = x := by
      ext α; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    have hd' : DifferentiableAt ℝ f (x + (0 : ℝ) • basisVec4 μ) := hsh0.symm ▸ hd
    have hc : HasDerivAt (fun t : ℝ => f (x + t • basisVec4 μ)) (pderiv4 μ f x) 0 := by
      have h1 : HasDerivAt (f ∘ fun t : ℝ => x + t • basisVec4 μ)
          ((fderiv ℝ f (x + (0 : ℝ) • basisVec4 μ)) (basisVec4 μ)) 0 :=
        hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsh
      rw [hsh0] at h1
      exact h1
    have hfn : (fun t : ℝ => f (x + t • basisVec4 μ)) = fun _ => f x := funext hconst
    rw [hfn] at hc
    exact hc.unique (hasDerivAt_const 0 (f x))
  · unfold pderiv4
    rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]

private lemma dirDeriv4_eq_fderiv_apply4
    (f : Vec4 → ℝ) (x v : Vec4) :
    dirDeriv4 f x v = fderiv ℝ f x v := by
  have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := vecFin_eq_sum_basisVecFin v
  conv_rhs => rw [hv, map_sum]
  unfold dirDeriv4 pderiv4
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma pderiv4_stationaryFlow4_eq_of_invariant
    {f : Vec4 → ℝ} (hf_inv : ∀ (s : ℝ) (w : Vec4), f (stationaryFlow4 s w) = f w)
    (s : ℝ) {x : Vec4} (hd : DifferentiableAt ℝ f (stationaryFlow4 s x)) (ν : Fin 4) :
    pderiv4 ν f (stationaryFlow4 s x) = pderiv4 ν f x := by
  let L_id : Vec4 →L[ℝ] Vec4 := ContinuousLinearMap.pi fun μ : Fin 4 => coordCLM4 μ
  have hL_apply : ∀ v : Vec4, L_id v = v := by
    intro v; ext μ; rfl
  have hsh_hd : HasFDerivAt (stationaryFlow4 s) L_id x := by
    rw [hasFDerivAt_pi]
    intro μ
    have hfn_μ : (fun w : Vec4 => stationaryFlow4 s w μ) =
        fun w : Vec4 => w μ + (s • basisVec4 0 : Vec4) μ := by
      ext w; rw [stationaryFlow4_eq_add_smul]; rfl
    rw [hfn_μ]
    exact (coordCLM4 μ).hasFDerivAt.add_const ((s • basisVec4 0 : Vec4) μ)
  have hcomp : HasFDerivAt (f ∘ stationaryFlow4 s)
      ((fderiv ℝ f (stationaryFlow4 s x)).comp L_id) x :=
    hd.hasFDerivAt.comp x hsh_hd
  have hfn : f ∘ stationaryFlow4 s = f := by
    ext w; exact hf_inv s w
  rw [hfn] at hcomp
  unfold pderiv4
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL_apply]

lemma weylVec_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (s : ℝ) {x : Vec4} (hx : x ∈ offAxisExterior4 S A) :
    weylVecRho4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) =
      weylVecRho4 S A E_col G_tw D_out W_pot x ∧
    weylVecZ4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) =
      weylVecZ4 S A E_col G_tw D_out W_pot x ∧
    weylLogVecRho4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) =
      weylLogVecRho4 S A E_col G_tw D_out W_pot x := by
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  have hsp_st : ∀ (τ : ℝ) (w : Vec4), spatialProj4 (stationaryFlow4 τ w) = spatialProj4 w := by
    intro τ w; ext i
    simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
  have hρ_inv : ∀ (τ : ℝ) (w : Vec4), ρ_4 (stationaryFlow4 τ w) = ρ_4 w := by
    intro τ w; dsimp only [ρ_4, weylRho4]; rw [hsp_st]
  have hz_inv : ∀ (τ : ℝ) (w : Vec4), z_4 (stationaryFlow4 τ w) = z_4 w := by
    intro τ w; dsimp only [z_4, weylZ4]; rw [hsp_st]
  have hsx : stationaryFlow4 s x ∈ offAxisExterior4 S A := by
    change spatialProj4 (stationaryFlow4 s x) ∈ offAxisQ4 S A
    rw [hsp_st]; exact hx
  have hρ_d : DifferentiableAt ℝ ρ_4 (stationaryFlow4 s x) :=
    (((contDiffOn_weylRho4 S A).contDiffAt
      ((isOpen_offAxisExterior4 S A).mem_nhds hsx)).of_le (by simp)).differentiableAt one_ne_zero
  have hz_d : DifferentiableAt ℝ z_4 (stationaryFlow4 s x) :=
    (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
      ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hsx.1)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hg_st : S₀.g (stationaryFlow4 s x) = S₀.g x :=
    S₀.g_stationaryFlow4_eq s (S₀.Q_sub_Ω₃ hx.1)
  have hVρ : weylVecRho4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) =
      weylVecRho4 S A E_col G_tw D_out W_pot x := by
    ext μ; unfold weylVecRho4
    change ekConformalF G_tw.M (ρ_4 (stationaryFlow4 s x)) (z_4 (stationaryFlow4 s x)) *
        ∑ ν : Fin 4, (S₀.g (stationaryFlow4 s x))⁻¹ μ ν * pderiv4 ν ρ_4 (stationaryFlow4 s x) =
      ekConformalF G_tw.M (ρ_4 x) (z_4 x) *
        ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν ρ_4 x
    rw [hρ_inv, hz_inv, hg_st]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_stationaryFlow4_eq_of_invariant hρ_inv s hρ_d ν]
  have hVz : weylVecZ4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) =
      weylVecZ4 S A E_col G_tw D_out W_pot x := by
    ext μ; unfold weylVecZ4
    change ekConformalF G_tw.M (ρ_4 (stationaryFlow4 s x)) (z_4 (stationaryFlow4 s x)) *
        ∑ ν : Fin 4, (S₀.g (stationaryFlow4 s x))⁻¹ μ ν * pderiv4 ν z_4 (stationaryFlow4 s x) =
      ekConformalF G_tw.M (ρ_4 x) (z_4 x) *
        ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν z_4 x
    rw [hρ_inv, hz_inv, hg_st]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_stationaryFlow4_eq_of_invariant hz_inv s hz_d ν]
  refine ⟨hVρ, hVz, ?_⟩
  ext μ
  unfold weylLogVecRho4
  simp only [Pi.smul_apply, smul_eq_mul]
  change ρ_4 (stationaryFlow4 s x) * weylVecRho4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) μ =
    ρ_4 x * weylVecRho4 S A E_col G_tw D_out W_pot x μ
  rw [hρ_inv, hVρ]

private lemma bilinForm4_inv_grad_eq_dirDeriv4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hsym : M.IsSymm) (hu : IsUnit M.det)
    (c : ℝ) (f : Vec4 → ℝ) (x w : Vec4) :
    bilinForm4 M (fun μ => c * ∑ ν : Fin 4, M⁻¹ μ ν * pderiv4 ν f x) w =
      c * dirDeriv4 f x w := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hsym_apply : ∀ μ α : Fin 4, M μ α = M α μ := fun μ α => hsym.apply α μ
  unfold bilinForm4 dirDeriv4
  calc ∑ μ : Fin 4, ∑ α : Fin 4,
        (c * ∑ ν : Fin 4, M⁻¹ μ ν * pderiv4 ν f x) * M μ α * w α
      = c * ∑ α : Fin 4, w α *
          ∑ ν : Fin 4, (∑ μ : Fin 4, M α μ * M⁻¹ μ ν) * pderiv4 ν f x := by
        simp only [Fin.sum_univ_four, hsym_apply]; ring
    _ = c * ∑ α : Fin 4, w α * pderiv4 α f x := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        have hrow : ∀ ν : Fin 4, (∑ μ : Fin 4, M α μ * M⁻¹ μ ν) = (if α = ν then 1 else 0) := by
          intro ν
          have he := congr_fun (congr_fun hmul α) ν
          simpa only [Matrix.mul_apply, Matrix.one_apply] using he
        simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma weylVec_dirDeriv_and_gram_props4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x : Vec4} (hx : x ∈ offAxisExterior4 S A) :
    let S₀ := S.toExterior
    let ρ_4 := weylRho4 S A
    let z_4 := weylZ4 S A E_col G_tw D_out W_pot
    let V_ρ := weylVecRho4 S A E_col G_tw D_out W_pot
    let V_z := weylVecZ4 S A E_col G_tw D_out W_pot
    let U_ρ := weylLogVecRho4 S A E_col G_tw D_out W_pot
    let F := ekConformalF G_tw.M (ρ_4 x) (z_4 x)
    (∀ w : Vec4, bilinForm4 (S₀.g x) (V_ρ x) w = F * dirDeriv4 ρ_4 x w) ∧
    (∀ w : Vec4, bilinForm4 (S₀.g x) (V_z x) w = F * dirDeriv4 z_4 x w) ∧
    dirDeriv4 ρ_4 x (V_ρ x) = 1 ∧
    dirDeriv4 z_4 x (V_ρ x) = 0 ∧
    dirDeriv4 ρ_4 x (V_z x) = 0 ∧
    dirDeriv4 z_4 x (V_z x) = 1 ∧
    dirDeriv4 ρ_4 x (U_ρ x) = ρ_4 x ∧
    dirDeriv4 z_4 x (U_ρ x) = 0 ∧
    dirDeriv4 ρ_4 x (stationaryVec4 x) = 0 ∧
    dirDeriv4 z_4 x (stationaryVec4 x) = 0 ∧
    dirDeriv4 ρ_4 x (A.Z x) = 0 ∧
    dirDeriv4 z_4 x (A.Z x) = 0 ∧
    bilinForm4 (S₀.g x) (V_ρ x) (stationaryVec4 x) = 0 ∧
    bilinForm4 (S₀.g x) (V_z x) (stationaryVec4 x) = 0 ∧
    bilinForm4 (S₀.g x) (V_ρ x) (A.Z x) = 0 ∧
    bilinForm4 (S₀.g x) (V_z x) (A.Z x) = 0 ∧
    bilinForm4 (S₀.g x) (V_ρ x) (V_ρ x) = F ∧
    bilinForm4 (S₀.g x) (V_z x) (V_z x) = F ∧
    bilinForm4 (S₀.g x) (V_ρ x) (V_z x) = 0 := by
  intro S₀ ρ_4 z_4 V_ρ V_z U_ρ F
  have hx_E : x ∈ S₀.exteriorDomain := hx.1
  have hlor : IsLorentzianMatrix4 (S₀.g x) := S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx_E)
  have hdet : IsUnit (S₀.g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
  have hF_pos : 0 < F := ekConformalF_pos G_tw.M_pos (weylRho4_pos_offAxis S A hx) (z_4 x)
  have hF_ne : F ≠ 0 := ne_of_gt hF_pos
  have hb_ρ : ∀ w : Vec4, bilinForm4 (S₀.g x) (V_ρ x) w = F * dirDeriv4 ρ_4 x w :=
    fun w => bilinForm4_inv_grad_eq_dirDeriv4 hlor.symm hdet F ρ_4 x w
  have hb_z : ∀ w : Vec4, bilinForm4 (S₀.g x) (V_z x) w = F * dirDeriv4 z_4 x w :=
    fun w => bilinForm4_inv_grad_eq_dirDeriv4 hlor.symm hdet F z_4 x w
  obtain ⟨hinv_ρρ, hinv_zz, hinv_ρz⟩ :=
    offAxis_invGradInner_eq_inv_ekConformalF4 S A E_col G_tw D_out W_pot x hx
  have hd_ρ_Vρ : dirDeriv4 ρ_4 x (V_ρ x) = 1 := by
    have heq : dirDeriv4 ρ_4 x (V_ρ x) = F * invGradInner4 S₀.g ρ_4 ρ_4 x := by
      unfold dirDeriv4 invGradInner4 V_ρ weylVecRho4
      change ∑ μ : Fin 4,
          (F * ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν ρ_4 x) * pderiv4 μ ρ_4 x =
        F * ∑ μ : Fin 4, ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 μ ρ_4 x * pderiv4 ν ρ_4 x
      simp only [Fin.sum_univ_four]; ring
    rw [heq, hinv_ρρ, mul_one_div_cancel hF_ne]
  have hd_z_Vρ : dirDeriv4 z_4 x (V_ρ x) = 0 := by
    have heq : dirDeriv4 z_4 x (V_ρ x) = F * invGradInner4 S₀.g z_4 ρ_4 x := by
      unfold dirDeriv4 invGradInner4 V_ρ weylVecRho4
      change ∑ μ : Fin 4,
          (F * ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν ρ_4 x) * pderiv4 μ z_4 x =
        F * ∑ μ : Fin 4, ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 μ z_4 x * pderiv4 ν ρ_4 x
      simp only [Fin.sum_univ_four]; ring
    have hinv_sym : invGradInner4 S₀.g z_4 ρ_4 x = invGradInner4 S₀.g ρ_4 z_4 x := by
      have htr : ((S₀.g x)⁻¹).transpose = (S₀.g x)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hlor.symm]
      have hent : ∀ μ ν : Fin 4, (S₀.g x)⁻¹ μ ν = (S₀.g x)⁻¹ ν μ := fun μ ν => by
        have h1 := congr_fun (congr_fun htr ν) μ
        simpa only [Matrix.transpose_apply] using h1
      unfold invGradInner4
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hent μ ν]; ring
    rw [heq, hinv_sym, hinv_ρz, mul_zero]
  have hd_ρ_Vz : dirDeriv4 ρ_4 x (V_z x) = 0 := by
    have heq : dirDeriv4 ρ_4 x (V_z x) = F * invGradInner4 S₀.g ρ_4 z_4 x := by
      unfold dirDeriv4 invGradInner4 V_z weylVecZ4
      change ∑ μ : Fin 4,
          (F * ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν z_4 x) * pderiv4 μ ρ_4 x =
        F * ∑ μ : Fin 4, ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 μ ρ_4 x * pderiv4 ν z_4 x
      simp only [Fin.sum_univ_four]; ring
    rw [heq, hinv_ρz, mul_zero]
  have hd_z_Vz : dirDeriv4 z_4 x (V_z x) = 1 := by
    have heq : dirDeriv4 z_4 x (V_z x) = F * invGradInner4 S₀.g z_4 z_4 x := by
      unfold dirDeriv4 invGradInner4 V_z weylVecZ4
      change ∑ μ : Fin 4,
          (F * ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 ν z_4 x) * pderiv4 μ z_4 x =
        F * ∑ μ : Fin 4, ∑ ν : Fin 4, (S₀.g x)⁻¹ μ ν * pderiv4 μ z_4 x * pderiv4 ν z_4 x
      simp only [Fin.sum_univ_four]; ring
    rw [heq, hinv_zz, mul_one_div_cancel hF_ne]
  have hd_ρ_Uρ : dirDeriv4 ρ_4 x (U_ρ x) = ρ_4 x := by
    have heq : dirDeriv4 ρ_4 x (U_ρ x) = ρ_4 x * dirDeriv4 ρ_4 x (V_ρ x) := by
      unfold dirDeriv4 U_ρ weylLogVecRho4
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [heq, hd_ρ_Vρ, mul_one]
  have hd_z_Uρ : dirDeriv4 z_4 x (U_ρ x) = 0 := by
    have heq : dirDeriv4 z_4 x (U_ρ x) = ρ_4 x * dirDeriv4 z_4 x (V_ρ x) := by
      unfold dirDeriv4 U_ρ weylLogVecRho4
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [heq, hd_z_Vρ, mul_zero]
  have hd_ρ_T : dirDeriv4 ρ_4 x (stationaryVec4 x) = 0 := by
    have hp0 : pderiv4 0 ρ_4 x = 0 :=
      pderiv4_zero_of_shift_eq fun t => by
        dsimp only [ρ_4, weylRho4]
        have hsp : spatialProj4 (x + t • basisVec4 0) = spatialProj4 x := by
          ext i; simp only [spatialProj4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
        rw [hsp]
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero, hp0]
  have hd_z_T : dirDeriv4 z_4 x (stationaryVec4 x) = 0 := by
    have hp0 : pderiv4 0 z_4 x = 0 :=
      pderiv4_zero_of_shift_eq fun t => by
        dsimp only [z_4, weylZ4]
        have hsp : spatialProj4 (x + t • basisVec4 0) = spatialProj4 x := by
          ext i; simp only [spatialProj4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero]
        rw [hsp]
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero, hp0]
  -- Derivatives along `A.Z x` vanish by `A.Φ`-invariance of `ρ_4` and `z_4`:
  have hfl_hd : ∀ μ : Fin 4, HasDerivAt (fun τ : ℝ => A.Φ τ x μ) (A.Z x μ) 0 := by
    intro μ
    have hd := A.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
      (isOpen_stationaryCylinder4 S₀.isOpen_Q) hx_E 0 μ
    rwa [A.periodic_flow.flow_zero x hx_E] at hd
  have hfl0 : A.Φ 0 x = x := A.periodic_flow.flow_zero x hx_E
  have hsp_Φ : ∀ τ : ℝ, spatialProj4 (A.Φ τ x) = exteriorSpatialFlow3 S A τ (spatialProj4 x) := by
    intro τ
    have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx.1
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    conv_lhs => rw [hst]
    rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E]
    ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, exteriorSpatialFlow3,
      Fin.cases_succ]
  have hd_ρ_Z : dirDeriv4 ρ_4 x (A.Z x) = 0 := by
    have hρ_d : DifferentiableAt ℝ ρ_4 (A.Φ 0 x) := by
      rw [hfl0]
      exact (((contDiffOn_weylRho4 S A).contDiffAt
        ((isOpen_offAxisExterior4 S A).mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hρ_d hfl_hd
    rw [hfl0] at hc
    have hconst : (fun τ : ℝ => ρ_4 (A.Φ τ x)) = fun _ => ρ_4 x := by
      ext τ
      dsimp only [ρ_4, weylRho4]
      rw [hsp_Φ τ]
      obtain ⟨hX_i, hTZ_i, hTT_i⟩ := killing_gram_T_Z_invariant_Q4 S A τ hx.1
      congr 1; unfold orbitAreaInvariant4; rw [hTZ_i, hTT_i, hX_i]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 (ρ_4 x))
  have hd_z_Z : dirDeriv4 z_4 x (A.Z x) = 0 := by
    have hz_d : DifferentiableAt ℝ z_4 (A.Φ 0 x) := by
      rw [hfl0]
      exact (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hx_E)).of_le
          (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hz_d hfl_hd
    rw [hfl0] at hc
    have hconst : (fun τ : ℝ => z_4 (A.Φ τ x)) = fun _ => z_4 x := by
      ext τ
      dsimp only [z_4, weylZ4]
      rw [hsp_Φ τ, W_pot.z_Weyl_invariant_Q τ _ hx.1]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 (z_4 x))
  refine ⟨hb_ρ, hb_z, hd_ρ_Vρ, hd_z_Vρ, hd_ρ_Vz, hd_z_Vz, hd_ρ_Uρ, hd_z_Uρ,
    hd_ρ_T, hd_z_T, hd_ρ_Z, hd_z_Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_ρ, hd_ρ_T, mul_zero]
  · rw [hb_z, hd_z_T, mul_zero]
  · rw [hb_ρ, hd_ρ_Z, mul_zero]
  · rw [hb_z, hd_z_Z, mul_zero]
  · rw [hb_ρ, hd_ρ_Vρ, mul_one]
  · rw [hb_z, hd_z_Vz, mul_one]
  · rw [hb_ρ, hd_ρ_Vz, mul_zero]

/-- Frame matrix at `x ∈ offAxisExterior4 S A` with columns `(stationaryVec4 x, V_ρ x, V_z x, A.Z x)`. -/
def weylFrameMat4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ j =>
    match j with
    | 0 => stationaryVec4 x μ
    | 1 => weylVecRho4 S A E_col G_tw D_out W_pot x μ
    | 2 => weylVecZ4 S A E_col G_tw D_out W_pot x μ
    | 3 => A.Z x μ

lemma det_ekWeylMetric4_eq
    (M a : ℝ) {y : Vec4} (hy : y ∈ weylHalfSpace4) (hM : 0 < M) :
    (ekWeylMetric4 M a y).det = -((y 1) ^ 2 * (ekConformalF M (y 1) (y 2)) ^ 2) ∧
    (ekWeylMetric4 M a y).det < 0 := by
  have hρ : 0 < y 1 := hy
  let X := ekErnstX M (y 1) (y 2)
  let om := ekOmega M a (y 1) (y 2)
  let F := ekConformalF M (y 1) (y 2)
  have hX_pos : 0 < X := ekErnstX_pos hM hρ (y 2)
  have hX_ne : X ≠ 0 := ne_of_gt hX_pos
  have hF_pos : 0 < F := ekConformalF_pos hM hρ (y 2)
  have hdet : (ekWeylMetric4 M a y).det = -((y 1) ^ 2 * F ^ 2) := by
    rw [det_fin4_expand]
    simp only [ekWeylMetric4, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
    dsimp only [F]
    have hX_ne' : ekErnstX M (y 1) (y 2) ≠ 0 := hX_ne
    field_simp [hX_ne']
    ring
  exact ⟨hdet, by rw [hdet]; exact neg_neg_of_pos (by positivity)⟩

lemma weylFrameMat4_gram_and_isUnit4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x : Vec4} (hx : x ∈ offAxisExterior4 S A) :
    let S₀ := S.toExterior
    let a_KS := D_out.ε_z * W_pot.a_W
    let E_mat := weylFrameMat4 S A E_col G_tw D_out W_pot x
    let y_x := mkVec4 0 (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) 0
    E_mat.transpose * S₀.g x * E_mat = ekWeylMetric4 G_tw.M a_KS y_x ∧
    IsUnit E_mat.det := by
  intro S₀ a_KS E_mat y_x
  have hx_E : x ∈ S₀.exteriorDomain := hx.1
  have hZx_ne : A.Z x ≠ 0 := ((mem_offAxisExterior4_iff S A x).mp hx).2
  have hlor : IsLorentzianMatrix4 (S₀.g x) := S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx_E)
  have hsym : (S₀.g x).IsSymm := hlor.symm
  obtain ⟨hZZ, hTZ, hTT⟩ :=
    offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot x hx_E hZx_ne
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hVρT, hVzT, hVρZ, hVzZ, hVρρ, hVzz, hVρz⟩ :=
    weylVec_dirDeriv_and_gram_props4 S A E_col G_tw D_out W_pot hx
  have hW_eq_ρ2 :
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)) =
        (weylRho4 S A x) ^ 2 := by
    have hnn : 0 ≤ orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 x)) :=
      le_of_lt (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx.1)).2.2 hx.2).2)
    unfold weylRho4
    exact (Real.sq_sqrt hnn).symm
  dsimp only [S₀] at hW_eq_ρ2
  dsimp only [] at hZZ hTZ hTT
  change killingNorm4 A.Z S₀.g x =
    ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) at hZZ
  change bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) =
    ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) *
      ekOmega G_tw.M a_KS (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) at hTZ
  change killingNorm4 stationaryVec4 S₀.g x =
    -orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)) /
        ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) +
      ekErnstX G_tw.M (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x) *
        (ekOmega G_tw.M a_KS (weylRho4 S A x) (weylZ4 S A E_col G_tw D_out W_pot x)) ^ 2 at hTT
  rw [hW_eq_ρ2] at hTT
  have hbilin_sym : ∀ u v : Vec4, bilinForm4 (S₀.g x) u v = bilinForm4 (S₀.g x) v u := by
    intro u v; unfold bilinForm4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [show S₀.g x μ ν = S₀.g x ν μ from hsym.apply ν μ]; ring
  have hgram : E_mat.transpose * S₀.g x * E_mat = ekWeylMetric4 G_tw.M a_KS y_x := by
    ext i j
    have hent : (E_mat.transpose * S₀.g x * E_mat) i j =
        bilinForm4 (S₀.g x) (fun μ => E_mat μ i) (fun ν => E_mat ν j) := by
      unfold bilinForm4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hent]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E_mat, weylFrameMat4,
        Matrix.of_apply, ekWeylMetric4, y_x, mkVec4_one, mkVec4_two,
        tab4_zero, tab4_one, tab4_two, tab4_three]
    · exact hTT
    · rw [hbilin_sym]; exact hVρT
    · rw [hbilin_sym]; exact hVzT
    · exact hTZ
    · exact hVρT
    · exact hVρρ
    · exact hVρz
    · exact hVρZ
    · exact hVzT
    · rw [hbilin_sym]; exact hVρz
    · exact hVzz
    · exact hVzZ
    · rw [hbilin_sym]; exact hTZ
    · rw [hbilin_sym]; exact hVρZ
    · rw [hbilin_sym]; exact hVzZ
    · exact hZZ
  refine ⟨hgram, ?_⟩
  have hy_half : y_x ∈ weylHalfSpace4 := by
    change 0 < y_x 1
    simp only [y_x, mkVec4_one]
    exact weylRho4_pos_offAxis S A hx
  have hdet_neg := (det_ekWeylMetric4_eq G_tw.M a_KS hy_half G_tw.M_pos).2
  rw [← hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_neg
  exact isUnit_iff_ne_zero.mpr fun h0 => by
    rw [h0, zero_mul, zero_mul] at hdet_neg
    exact lt_irrefl 0 hdet_neg

/-- Any vector `w : Vec4` at `x ∈ offAxisExterior4 S A` satisfying `g(T, w) = 0`, `g(A.Z, w) = 0`,
`dirDeriv4 ρ_4 x w = 0`, and `dirDeriv4 z_4 x w = 0` vanishes identically. -/
lemma eq_zero_of_orth_weyl_frame4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x : Vec4} (hx : x ∈ offAxisExterior4 S A) {w : Vec4}
    (hTw : bilinForm4 (S.toExterior.g x) (stationaryVec4 x) w = 0)
    (hZw : bilinForm4 (S.toExterior.g x) (A.Z x) w = 0)
    (hρw : dirDeriv4 (weylRho4 S A) x w = 0)
    (hzw : dirDeriv4 (weylZ4 S A E_col G_tw D_out W_pot) x w = 0) :
    w = 0 := by
  let S₀ := S.toExterior
  let E_mat := weylFrameMat4 S A E_col G_tw D_out W_pot x
  have hEu : IsUnit E_mat.det :=
    (weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot hx).2
  have hEtu : IsUnit E_mat.transpose.det := by rwa [Matrix.det_transpose]
  have hgu : IsUnit (S₀.g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx.1)).det_neg)
  obtain ⟨hb_ρ, hb_z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    weylVec_dirDeriv_and_gram_props4 S A E_col G_tw D_out W_pot hx
  have hVρw : bilinForm4 (S₀.g x) (weylVecRho4 S A E_col G_tw D_out W_pot x) w = 0 := by
    rw [hb_ρ w, hρw, mul_zero]
  have hVzw : bilinForm4 (S₀.g x) (weylVecZ4 S A E_col G_tw D_out W_pot x) w = 0 := by
    rw [hb_z w, hzw, mul_zero]
  have hprod0 : (E_mat.transpose * S₀.g x).mulVec w = 0 := by
    ext j
    have hj : ((E_mat.transpose * S₀.g x).mulVec w) j =
        bilinForm4 (S₀.g x) (fun μ => E_mat μ j) w := by
      unfold bilinForm4
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [hj, Pi.zero_apply]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E_mat, weylFrameMat4, Matrix.of_apply]
    · exact hTw
    · exact hVρw
    · exact hVzw
    · exact hZw
  have hlu : IsUnit (E_mat.transpose * S₀.g x).det := by
    rw [Matrix.det_mul]; exact hEtu.mul hgu
  have h1 := congr_arg ((E_mat.transpose * S₀.g x)⁻¹).mulVec hprod0
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hlu, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1

/-- Open 4D coordinate box centered at `c : Vec4` with radii `(r₀, r₁, r₂, r₃)`. -/
def openCoordBox4 (c : Vec4) (r₀ r₁ r₂ r₃ : ℝ) : Set Vec4 :=
  {y : Vec4 | |y 0 - c 0| < r₀ ∧ |y 1 - c 1| < r₁ ∧ |y 2 - c 2| < r₂ ∧ |y 3 - c 3| < r₃}

lemma isOpen_openCoordBox4 (c : Vec4) (r₀ r₁ r₂ r₃ : ℝ) :
    IsOpen (openCoordBox4 c r₀ r₁ r₂ r₃) :=
  (isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 0).sub continuous_const))).inter
    ((isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 1).sub continuous_const))).inter
      ((isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 2).sub continuous_const))).inter
        (isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 3).sub continuous_const)))))

lemma self_mem_openCoordBox4 (c : Vec4) {r₀ r₁ r₂ r₃ : ℝ}
    (h0 : 0 < r₀) (h1 : 0 < r₁) (h2 : 0 < r₂) (h3 : 0 < r₃) :
    c ∈ openCoordBox4 c r₀ r₁ r₂ r₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_self, abs_zero, h0, h1, h2, h3]

/-- Around every off-axis spacetime point `x₀ ∈ offAxisExterior4 S A`, there exists a local `C^∞`
diffeomorphism `Ψ_loc : openCoordBox4 (mkVec4 0 ρ₀ z₀ 0) δ₂ ε₂ ε₂ δ₂ ≃ V_x` onto an open
neighborhood `V_x ⊆ offAxisExterior4 S A` of `x₀` such that `(ρ_4 ∘ Ψ_loc) y = y 1`,
`(z_4 ∘ Ψ_loc) y = y 2`, and `jacobianMat4 Ψ_loc y` maps `(e₀, e₁, e₂, e₃)` to
`(stationaryVec4, weylVecRho4, weylVecZ4, A.Z)` at `Ψ_loc y`. -/
theorem exists_local_exact_weyl_chart4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x₀ : Vec4} (hx₀ : x₀ ∈ offAxisExterior4 S A) :
    let ρ₀ := weylRho4 S A x₀
    let z₀ := weylZ4 S A E_col G_tw D_out W_pot x₀
    let y₀ := mkVec4 0 ρ₀ z₀ 0
    ∃ (δ₂ ε₂ : ℝ) (V_x : Set Vec4) (Ψ_loc Ψ_loc_inv : Vec4 → Vec4),
      0 < δ₂ ∧ 0 < ε₂ ∧ ε₂ ≤ ρ₀ / 2 ∧
      let U_W := openCoordBox4 y₀ δ₂ ε₂ ε₂ δ₂
      U_W ⊆ weylHalfSpace4 ∧
      IsOpen V_x ∧ x₀ ∈ V_x ∧ V_x ⊆ offAxisExterior4 S A ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_loc U_W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_loc_inv V_x ∧
      MapsTo Ψ_loc U_W V_x ∧
      MapsTo Ψ_loc_inv V_x U_W ∧
      (∀ y ∈ U_W, Ψ_loc_inv (Ψ_loc y) = y) ∧
      (∀ x ∈ V_x, Ψ_loc (Ψ_loc_inv x) = x) ∧
      Ψ_loc y₀ = x₀ ∧
      Ψ_loc_inv x₀ = y₀ ∧
      (∀ y ∈ U_W,
        weylRho4 S A (Ψ_loc y) = y 1 ∧
        weylZ4 S A E_col G_tw D_out W_pot (Ψ_loc y) = y 2 ∧
        (jacobianMat4 Ψ_loc y).mulVec (basisVec4 0) = stationaryVec4 (Ψ_loc y) ∧
        (jacobianMat4 Ψ_loc y).mulVec (basisVec4 1) =
          weylVecRho4 S A E_col G_tw D_out W_pot (Ψ_loc y) ∧
        (jacobianMat4 Ψ_loc y).mulVec (basisVec4 2) =
          weylVecZ4 S A E_col G_tw D_out W_pot (Ψ_loc y) ∧
        (jacobianMat4 Ψ_loc y).mulVec (basisVec4 3) = A.Z (Ψ_loc y)) := by
  intro ρ₀ z₀ y₀
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  let q₀ := spatialProj4 x₀
  let t₀ := x₀ 0
  have hq₀ : q₀ ∈ offAxisQ4 S A := hx₀
  have hρ₀_pos : 0 < ρ₀ := weylRho4_pos_offAxis S A hx₀
  have hx₀_st : x₀ = stationaryFlow4 t₀ (spacetimePoint4 0 q₀) := by
    ext μ; cases μ using Fin.cases with
    | zero => simp only [t₀, stationaryFlow4, spacetimePoint4, Fin.cases_zero, zero_add]
    | succ i => simp only [q₀, stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq₀.1 hq₀.2
  let h := pullbackSym2_4 C.Ψ S₀.g
  let ρ_c : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p))
  let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
  let q_det : ℝ × ℝ → ℝ := fun p =>
    h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
  obtain ⟨hρc_cd, hzc_cd, _, _, _, _, _, _, hpos_props, _, _, _⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
  obtain ⟨hcomp_eq, _, hjac2_eq⟩ :=
    localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  have hmem_ball12 : ∀ {z : Vec4}, z ∈ openBox4 C.δ → (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, Prod.fst_zero, sub_zero] using hz 1,
           by simpa only [Real.dist_eq, Prod.snd_zero, sub_zero] using hz 2⟩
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
  -- Local Weyl coordinate map `F_Weyl z := (z 0, ρ_c (z 1, z 2), z_c (z 1, z 2), z 3)` on `openBox4 C.δ`:
  let F_Weyl : Vec4 → Vec4 := fun z => mkVec4 (z 0) (ρ_c (z 1, z 2)) (z_c (z 1, z 2)) (z 3)
  have hFW_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_Weyl (openBox4 C.δ) := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) (openBox4 C.δ) :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hm12 : MapsTo (fun z : Vec4 => (z 1, z 2)) (openBox4 C.δ) (Metric.ball 0 C.δ) :=
      fun _ hz => hmem_ball12 hz
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      F_Weyl, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiffOn_coord4 0 _
    · exact hρc_cd.comp hp12 hm12
    · exact hzc_cd.comp hp12 hm12
    · exact contDiffOn_coord4 3 _
  have hFW_unit : ∀ z ∈ openBox4 C.δ, IsUnit (jacobianMat4 F_Weyl z).det := by
    intro z hz
    let p := (z 1, z 2)
    have hp : p ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hρ_d : DifferentiableAt ℝ ρ_c p :=
      ((hρc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hz_d : DifferentiableAt ℝ z_c p :=
      ((hzc_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hp12_hd : HasFDerivAt (fun w : Vec4 => (w 1, w 2))
        ((coordCLM4 1).prod (coordCLM4 2)) z :=
      (coordCLM4 1).hasFDerivAt.prodMk (coordCLM4 2).hasFDerivAt
    have hp_lift : ∀ {g₂ : ℝ × ℝ → ℝ} (hg : DifferentiableAt ℝ g₂ p),
        pderiv4 0 (fun w : Vec4 => g₂ (w 1, w 2)) z = 0 ∧
        pderiv4 1 (fun w : Vec4 => g₂ (w 1, w 2)) z = pderiv2_0 g₂ p ∧
        pderiv4 2 (fun w : Vec4 => g₂ (w 1, w 2)) z = pderiv2_1 g₂ p ∧
        pderiv4 3 (fun w : Vec4 => g₂ (w 1, w 2)) z = 0 := by
      intro g₂ hg
      have hfd := (hg.hasFDerivAt.comp z hp12_hd).fderiv
      have h00 : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold pderiv4
        change (fderiv ℝ (g₂ ∘ fun w : Vec4 => (w 1, w 2)) z) (basisVec4 0) = 0
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, h00, map_zero]
      · unfold pderiv4
        change (fderiv ℝ (g₂ ∘ fun w : Vec4 => (w 1, w 2)) z) (basisVec4 1) = pderiv2_0 g₂ p
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, pderiv2_0]
        rfl
      · unfold pderiv4
        change (fderiv ℝ (g₂ ∘ fun w : Vec4 => (w 1, w 2)) z) (basisVec4 2) = pderiv2_1 g₂ p
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, pderiv2_1]
        rfl
      · unfold pderiv4
        change (fderiv ℝ (g₂ ∘ fun w : Vec4 => (w 1, w 2)) z) (basisVec4 3) = 0
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, h00, map_zero]
    obtain ⟨hρ0, hρ1, hρ2, hρ3⟩ := hp_lift hρ_d
    obtain ⟨hz0, hz1, hz2, hz3⟩ := hp_lift hz_d
    have hFW_c0 : (fun w : Vec4 => F_Weyl w 0) = coordCLM4 0 := rfl
    have hFW_c3 : (fun w : Vec4 => F_Weyl w 3) = coordCLM4 3 := rfl
    have h0_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 0 j = (if j = 0 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c0]; unfold pderiv4
      rw [(coordCLM4 0).fderiv]; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coordCLM4,
          ContinuousLinearMap.proj_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have h3_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 3 j = (if j = 3 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c3]; unfold pderiv4
      rw [(coordCLM4 3).fderiv]; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coordCLM4,
          ContinuousLinearMap.proj_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hdet_eq : (jacobianMat4 F_Weyl z).det =
        pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p := by
      rw [det_fin4_expand]
      simp only [jacobianMat4, Matrix.of_apply] at h0_row h3_row ⊢
      rw [h0_row 0, h0_row 1, h0_row 2, h0_row 3,
          h3_row 0, h3_row 1, h3_row 2, h3_row 3]
      simp only [F_Weyl, mkVec4_one, mkVec4_two, hρ0, hρ1, hρ2, hρ3, hz0, hz1, hz2, hz3,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [isUnit_iff_ne_zero, hdet_eq, hjac2_eq p hp]
    have hε_ne : -(D_out.ε_z * C.ε_jac) ≠ 0 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rcases C.ε_jac_cases with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have hsq_ne : Real.sqrt (q_det p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos_props p hp).2.2.1)
    have hsl_off : C.Ψ (slice12 p) ∈ offAxisExterior4 S A :=
      hΨ_maps_off _ (slice12_mem_openBox4 C.δ_pos hp)
    have hinv_sl : invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p)) =
        1 / ekConformalF G_tw.M (ρ_4 (C.Ψ (slice12 p))) (z_4 (C.Ψ (slice12 p))) :=
      (offAxis_invGradInner_eq_inv_ekConformalF4 S A E_col G_tw D_out W_pot _ hsl_off).1
    have hinv_ne : invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p)) ≠ 0 := by
      rw [hinv_sl]
      exact ne_of_gt (one_div_pos.mpr
        (ekConformalF_pos G_tw.M_pos (weylRho4_pos_offAxis S A hsl_off) _))
    exact mul_ne_zero (mul_ne_zero hε_ne hsq_ne) hinv_ne
  -- Compose `Ψ_t₀ z := stationaryFlow4 t₀ (C.Ψ z)` with local inverse `Θ_inv` of `F_Weyl`:
  have hFW0 : F_Weyl 0 = y₀ := by
    have h0_B : (0 : Vec4) ∈ openBox4 C.δ := zero_mem_openBox4_chart C.δ_pos
    obtain ⟨h1, h2⟩ := hcomp_eq 0 h0_B
    simp only [Function.comp_apply, C.Ψ_zero] at h1 h2
    have hρ0_eq : ρ_c (0, 0) = ρ₀ := h1.symm
    have hz0_eq : z_c (0, 0) = z₀ := h2.symm
    ext μ; fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F_Weyl, y₀,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, Pi.zero_apply, hρ0_eq, hz0_eq]
  obtain ⟨U₁, V₁, G_W, hU₁_open, h0_U₁, hU₁_sub, hV₁_open, hFW0_V₁, hGW_cd, _, hGW_maps,
    hGWF, hFGW⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart C.δ) hFW_cd hFW_unit
      (zero_mem_openBox4_chart C.δ_pos)
  rw [hFW0] at hFW0_V₁
  -- Note `G_W` is of product form `(w 0, θ₂(w 1, w 2), w 3)` locally? Even better: construct `Θ₀`
  -- explicitly from `θ₂ p := (G_W (mkVec4 0 p.1 p.2 0) 1, G_W (mkVec4 0 p.1 p.2 0) 2)` so `Θ₀`
  -- preserves `y 0` and `y 3` on the nose!
  let emb₂ : ℝ × ℝ → Vec4 := fun p => mkVec4 0 p.1 p.2 0
  have hemb₂_cd : ContDiff ℝ (⊤ : ℕ∞) emb₂ := by
    rw [contDiff_pi]; intro μ; fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, emb₂,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have hemb₂_0 : emb₂ (ρ₀, z₀) ∈ V₁ := hFW0_V₁
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ :=
    Metric.isOpen_iff.mp (hV₁_open.preimage hemb₂_cd.continuous) (ρ₀, z₀) hemb₂_0
  let ε₁ : ℝ := min (ρ₀ / 2) (r_V / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hρ₀_pos) (half_pos hr_V_pos)
  let B₂ : Set (ℝ × ℝ) := Metric.ball (ρ₀, z₀) ε₁
  have hemb₂_maps : MapsTo emb₂ B₂ V₁ := by
    intro p hp
    apply hr_V_sub
    rw [Metric.mem_ball] at hp ⊢
    exact lt_of_lt_of_le hp (le_trans (min_le_right _ _) (le_of_lt (half_lt_self hr_V_pos)))
  let θ₂ : ℝ × ℝ → ℝ × ℝ := fun p => ((G_W (emb₂ p)) 1, (G_W (emb₂ p)) 2)
  have hθ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ₂ B₂ := by
    have hG_emb : ContDiffOn ℝ (⊤ : ℕ∞) (G_W ∘ emb₂) B₂ :=
      hGW_cd.comp hemb₂_cd.contDiffOn hemb₂_maps
    exact ((contDiff_coord4 1).comp_contDiffOn hG_emb).prodMk
      ((contDiff_coord4 2).comp_contDiffOn hG_emb)
  have hGW_y₀ : G_W y₀ = 0 := by
    rw [← hFW0]; exact hGWF 0 h0_U₁
  have hθ₂_0 : θ₂ (ρ₀, z₀) = (0, 0) := by
    dsimp only [θ₂, emb₂]
    change (G_W y₀ 1, G_W y₀ 2) = (0, 0)
    rw [hGW_y₀]; rfl
  have hθ₂_box : ∀ p ∈ B₂, |(θ₂ p).1| < C.δ ∧ |(θ₂ p).2| < C.δ := by
    intro p hp
    have hB : G_W (emb₂ p) ∈ openBox4 C.δ := hU₁_sub (hGW_maps (hemb₂_maps hp))
    exact ⟨hB 1, hB 2⟩
  have hθ₂_inv_ρz : ∀ p ∈ B₂, ρ_c (θ₂ p) = p.1 ∧ z_c (θ₂ p) = p.2 := by
    intro p hp
    have h1 := hFGW (emb₂ p) (hemb₂_maps hp)
    exact ⟨by simpa only [F_Weyl, emb₂, mkVec4_one] using congr_fun h1 1,
           by simpa only [F_Weyl, emb₂, mkVec4_two] using congr_fun h1 2⟩
  let U_raw : Set Vec4 := openCoordBox4 y₀ C.δ ε₁ ε₁ C.δ
  have hUraw_open : IsOpen U_raw := isOpen_openCoordBox4 y₀ C.δ ε₁ ε₁ C.δ
  have hy₀_Uraw : y₀ ∈ U_raw := self_mem_openCoordBox4 y₀ C.δ_pos hε₁_pos hε₁_pos C.δ_pos
  have hUraw_B₂ : ∀ y ∈ U_raw, (y 1, y 2) ∈ B₂ := by
    intro y hy
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, y₀, mkVec4_one] using hy.2.1,
           by simpa only [Real.dist_eq, y₀, mkVec4_two] using hy.2.2.1⟩
  let Θ₀ : Vec4 → Vec4 := fun y => mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3)
  have hΘ₀_y₀ : Θ₀ y₀ = 0 := by
    dsimp only [Θ₀]
    have hy12 : (y₀ 1, y₀ 2) = (ρ₀, z₀) := by simp only [y₀, mkVec4_one, mkVec4_two]
    rw [hy12, hθ₂_0]
    ext μ; fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, y₀,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, Pi.zero_apply]
  have hΘ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Θ₀ U_raw := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (y 1, y 2)) U_raw :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hθ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => θ₂ (y 1, y 2)) U_raw :=
      hθ₂_cd.comp hp12 hUraw_B₂
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Θ₀,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiffOn_coord4 0 _
    · exact contDiff_fst.comp_contDiffOn hθ_comp
    · exact contDiff_snd.comp_contDiffOn hθ_comp
    · exact contDiffOn_coord4 3 _
  have hΘ₀_maps : MapsTo Θ₀ U_raw (openBox4 C.δ) := by
    intro y hy μ
    obtain ⟨h1, h2⟩ := hθ₂_box (y 1, y 2) (hUraw_B₂ y hy)
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Θ₀,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · simpa only [y₀, mkVec4_zero, sub_zero] using hy.1
    · exact h1
    · exact h2
    · simpa only [y₀, mkVec4_three, sub_zero] using hy.2.2.2
  have hFW_Θ₀ : ∀ y ∈ U_raw, F_Weyl (Θ₀ y) = y := by
    intro y hy
    obtain ⟨hρ_p, hz_p⟩ := hθ₂_inv_ρz (y 1, y 2) (hUraw_B₂ y hy)
    ext μ; fin_cases μ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, F_Weyl, Θ₀,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hρ_p, hz_p]
  have hΘ₀_unit : ∀ y ∈ U_raw, IsUnit (jacobianMat4 Θ₀ y).det := by
    intro y hy
    have hd_Θ : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUraw_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_FW : DifferentiableAt ℝ F_Weyl (Θ₀ y) :=
      ((hFW_cd.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds (hΘ₀_maps hy))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev : (F_Weyl ∘ Θ₀) =ᶠ[nhds y] id := by
      filter_upwards [hUraw_open.mem_nhds hy] with w hw using hFW_Θ₀ w hw
    have hJ1 : jacobianMat4 (F_Weyl ∘ Θ₀) y = 1 := by
      ext a b
      unfold jacobianMat4
      simp only [Matrix.of_apply, Matrix.one_apply]
      change pderiv4 b ((fun v : Vec4 => v a) ∘ (F_Weyl ∘ Θ₀)) y = _
      rw [pderiv4_eq_of_eventuallyEq (hev.fun_comp (fun v : Vec4 => v a)) b]
      unfold pderiv4
      change (fderiv ℝ (coordCLM4 a) y) (basisVec4 b) = _
      rw [(coordCLM4 a).fderiv]
      simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply]
    rw [jacobianMat4_comp hd_FW hd_Θ] at hJ1
    have hdet1 : (jacobianMat4 F_Weyl (Θ₀ y)).det * (jacobianMat4 Θ₀ y).det = 1 := by
      rw [← Matrix.det_mul, hJ1, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hdet1; exact zero_ne_one hdet1
  -- Define `Ψ_loc y := stationaryFlow4 t₀ (C.Ψ (Θ₀ y))` on `U_raw`:
  let Ψ_t₀ : Vec4 → Vec4 := fun z => stationaryFlow4 t₀ (C.Ψ z)
  let Ψ_loc : Vec4 → Vec4 := fun y => Ψ_t₀ (Θ₀ y)
  have hst_cd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 t₀) := by
    have heq : stationaryFlow4 t₀ = fun w : Vec4 => w + t₀ • basisVec4 0 := by
      ext w μ; rw [stationaryFlow4_eq_add_smul]
    rw [heq]; exact contDiff_id.add contDiff_const
  have hΨt₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_t₀ (openBox4 C.δ) :=
    hst_cd.comp_contDiffOn C.Ψ_smooth
  have hΨloc_cd_raw : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_loc U_raw :=
    hΨt₀_cd.comp hΘ₀_cd hΘ₀_maps
  have hJ_Ψt₀ : ∀ z : Vec4, jacobianMat4 Ψ_t₀ z = jacobianMat4 C.Ψ z := by
    intro z; ext a b
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    have hfn : (fun w : Vec4 => Ψ_t₀ w a) =
        fun w : Vec4 => C.Ψ w a + (t₀ • basisVec4 0 : Vec4) a := by
      ext w; dsimp only [Ψ_t₀]; rw [stationaryFlow4_eq_add_smul]; rfl
    rw [hfn]
    unfold pderiv4
    rw [fderiv_add_const]
  have hΨloc_unit : ∀ y ∈ U_raw, IsUnit (jacobianMat4 Ψ_loc y).det := by
    intro y hy
    have hd_Θ : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUraw_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_Ψ : DifferentiableAt ℝ Ψ_t₀ (Θ₀ y) :=
      ((hΨt₀_cd.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds (hΘ₀_maps hy))).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [show Ψ_loc = Ψ_t₀ ∘ Θ₀ from rfl, jacobianMat4_comp hd_Ψ hd_Θ, hJ_Ψt₀, Matrix.det_mul]
    exact (C.jac_unit _ (hΘ₀_maps hy)).mul (hΘ₀_unit y hy)
  have hΨloc_y₀ : Ψ_loc y₀ = x₀ := by
    dsimp only [Ψ_loc, Ψ_t₀]
    rw [hΘ₀_y₀, C.Ψ_zero, ← hx₀_st]
  have hΨloc_maps_off : ∀ y ∈ U_raw, Ψ_loc y ∈ offAxisExterior4 S A := by
    intro y hy
    have hz_off : C.Ψ (Θ₀ y) ∈ offAxisExterior4 S A := hΨ_maps_off _ (hΘ₀_maps hy)
    change spatialProj4 (stationaryFlow4 t₀ (C.Ψ (Θ₀ y))) ∈ offAxisQ4 S A
    have hsp : spatialProj4 (stationaryFlow4 t₀ (C.Ψ (Θ₀ y))) = spatialProj4 (C.Ψ (Θ₀ y)) := by
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    rw [hsp]; exact hz_off
  -- Verify `ρ_4 ∘ Ψ_loc`, `z_4 ∘ Ψ_loc`, and the 4 Jacobian columns on `U_raw`:
  have hΨloc_props : ∀ y ∈ U_raw,
      ρ_4 (Ψ_loc y) = y 1 ∧
      z_4 (Ψ_loc y) = y 2 ∧
      (jacobianMat4 Ψ_loc y).mulVec (basisVec4 0) = stationaryVec4 (Ψ_loc y) ∧
      (jacobianMat4 Ψ_loc y).mulVec (basisVec4 1) =
        weylVecRho4 S A E_col G_tw D_out W_pot (Ψ_loc y) ∧
      (jacobianMat4 Ψ_loc y).mulVec (basisVec4 2) =
        weylVecZ4 S A E_col G_tw D_out W_pot (Ψ_loc y) ∧
      (jacobianMat4 Ψ_loc y).mulVec (basisVec4 3) = A.Z (Ψ_loc y) := by
    intro y hy
    let z := Θ₀ y
    have hz_B : z ∈ openBox4 C.δ := hΘ₀_maps hy
    have hx_off : Ψ_loc y ∈ offAxisExterior4 S A := hΨloc_maps_off y hy
    have hsp_eq : spatialProj4 (Ψ_loc y) = spatialProj4 (C.Ψ z) := by
      ext i; simp only [Ψ_loc, Ψ_t₀, z, stationaryFlow4, spacetimePoint4, spatialProj4,
        Fin.cases_succ]
    obtain ⟨hρ_cz, hz_cz⟩ := hcomp_eq z hz_B
    obtain ⟨hρ_inv, hz_inv⟩ := hθ₂_inv_ρz (y 1, y 2) (hUraw_B₂ y hy)
    have hz12 : (z 1, z 2) = θ₂ (y 1, y 2) := by
      dsimp only [z, Θ₀]; simp only [mkVec4_one, mkVec4_two]
    have hρ_y : ρ_4 (Ψ_loc y) = y 1 := by
      have h1 : ρ_4 (Ψ_loc y) = ρ_4 (C.Ψ z) := by dsimp only [ρ_4, weylRho4]; rw [hsp_eq]
      rw [h1]; exact hρ_cz.trans (hz12.symm ▸ hρ_inv)
    have hz_y : z_4 (Ψ_loc y) = y 2 := by
      have h1 : z_4 (Ψ_loc y) = z_4 (C.Ψ z) := by dsimp only [z_4, weylZ4]; rw [hsp_eq]
      rw [h1]; exact hz_cz.trans (hz12.symm ▸ hz_inv)
    have hd_Θ : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUraw_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_Ψ : DifferentiableAt ℝ Ψ_t₀ z :=
      ((hΨt₀_cd.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds hz_B)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hJ_comp : jacobianMat4 Ψ_loc y = jacobianMat4 C.Ψ z * jacobianMat4 Θ₀ y := by
      rw [show Ψ_loc = Ψ_t₀ ∘ Θ₀ from rfl, jacobianMat4_comp hd_Ψ hd_Θ, hJ_Ψt₀]
    have hΘ_c0 : (fun w : Vec4 => Θ₀ w 0) = coordCLM4 0 := rfl
    have hΘ_c3 : (fun w : Vec4 => Θ₀ w 3) = coordCLM4 3 := rfl
    have hJΘ_0 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 0) = basisVec4 0 := by
      ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply, ↓reduceIte]
      · exact pderiv4_zero_of_shift_eq fun t => by
          dsimp only [Θ₀]; simp only [mkVec4_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      · exact pderiv4_zero_of_shift_eq fun t => by
          dsimp only [Θ₀]; simp only [mkVec4_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hJΘ_3 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 3) = basisVec4 3 := by
      ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add]
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]
      · exact pderiv4_zero_of_shift_eq fun t => by
          dsimp only [Θ₀]; simp only [mkVec4_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      · exact pderiv4_zero_of_shift_eq fun t => by
          dsimp only [Θ₀]; simp only [mkVec4_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply, ↓reduceIte]
    have hcol0 : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 0) = stationaryVec4 (Ψ_loc y) := by
      rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_0, C.push_stationary z hz_B]; rfl
    have hZ_st : A.Z (Ψ_loc y) = A.Z (C.Ψ z) := by
      have hz_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz_B
      have hy_E : Ψ_loc y ∈ S₀.exteriorDomain := hx_off.1
      ext μ
      rw [← A.periodic_flow.flow_generator _ hy_E μ,
          ← A.periodic_flow.flow_generator _ hz_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ (Ψ_loc y) μ) =
          fun τ : ℝ => A.Φ τ (C.Ψ z) μ + (t₀ • basisVec4 0 : Vec4) μ := by
        ext τ
        change A.Φ τ (stationaryFlow4 t₀ (C.Ψ z)) μ = _
        rw [A.periodic_flow.flow_stationary τ t₀ _ hz_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have hcol3 : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 3) = A.Z (Ψ_loc y) := by
      rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_3, C.push_axial z hz_B, hZ_st]
    -- Orthogonality of `(jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)` (`j ∈ {1, 2}`) to `T` and `A.Z`:
    have horth_03 : ∀ j : Fin 4, (j = 1 ∨ j = 2) →
        bilinForm4 (S₀.g (Ψ_loc y)) (stationaryVec4 (Ψ_loc y))
          ((jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)) = 0 ∧
        bilinForm4 (S₀.g (Ψ_loc y)) (A.Z (Ψ_loc y))
          ((jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)) = 0 := by
      intro j hj
      have hg_st : S₀.g (Ψ_loc y) = S₀.g (C.Ψ z) :=
        S₀.g_stationaryFlow4_eq t₀ (S₀.Q_sub_Ω₃ (C.Ψ_maps hz_B))
      let w_Θ := (jacobianMat4 Θ₀ y).mulVec (basisVec4 j)
      have hw0 : w_Θ 0 = 0 := by
        simp only [w_Θ, jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
          Fin.sum_univ_four, hΘ_c0]
        unfold pderiv4; rw [(coordCLM4 0).fderiv]
        rcases hj with rfl | rfl <;>
          simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
            Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      have hw3 : w_Θ 3 = 0 := by
        simp only [w_Θ, jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
          Fin.sum_univ_four, hΘ_c3]
        unfold pderiv4; rw [(coordCLM4 3).fderiv]
        rcases hj with rfl | rfl <;>
          simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
            Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      have hmul_j : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 j) =
          (jacobianMat4 C.Ψ z).mulVec w_Θ := by
        rw [hJ_comp, ← Matrix.mulVec_mulVec]
      obtain ⟨hb01, hb02, hb31, hb32⟩ := C.metric_block z hz_B
      constructor
      · change bilinForm4 (S₀.g (Ψ_loc y)) (stationaryVec4 (C.Ψ z))
          ((jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)) = 0
        rw [hg_st, hmul_j, ← C.push_stationary z hz_B,
            ← bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 0) w_Θ]
        unfold bilinForm4
        dsimp only [S₀]
        simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          zero_mul, zero_add, add_zero, hw0, hw3, mul_zero, hb01, hb02]
      · rw [hZ_st, hg_st, hmul_j, ← C.push_axial z hz_B,
            ← bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) w_Θ]
        unfold bilinForm4
        dsimp only [S₀]
        simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          zero_mul, zero_add, add_zero, hw0, hw3, mul_zero, hb31, hb32]
    -- Directional derivatives of `ρ_4` and `z_4` along `(jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)`:
    have hd_Ψloc : DifferentiableAt ℝ Ψ_loc y :=
      DifferentiableAt.comp (g := Ψ_t₀) (f := Θ₀) y hd_Ψ hd_Θ
    have hρ4_d : DifferentiableAt ℝ ρ_4 (Ψ_loc y) :=
      (((contDiffOn_weylRho4 S A).contDiffAt
        ((isOpen_offAxisExterior4 S A).mem_nhds hx_off)).of_le (by simp)).differentiableAt
          one_ne_zero
    have hz4_d : DifferentiableAt ℝ z_4 (Ψ_loc y) :=
      (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hx_off.1)).of_le
          (by simp)).differentiableAt one_ne_zero
    have hdd_chain : ∀ {f : Vec4 → ℝ} (hf_d : DifferentiableAt ℝ f (Ψ_loc y)) (j : Fin 4),
        dirDeriv4 f (Ψ_loc y) ((jacobianMat4 Ψ_loc y).mulVec (basisVec4 j)) =
          pderiv4 j (f ∘ Ψ_loc) y := by
      intro f hf_d j
      have h1 : fderiv ℝ (f ∘ Ψ_loc) y (basisVec4 j) =
          fderiv ℝ f (Ψ_loc y) (fderiv ℝ Ψ_loc y (basisVec4 j)) := by
        rw [(hf_d.hasFDerivAt.comp y hd_Ψloc.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
      have hmv : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 j) = fderiv ℝ Ψ_loc y (basisVec4 j) := by
        ext a
        simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four,
          jacobianMat4_eq_fderiv_apply hd_Ψloc]
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [hmv, dirDeriv4_eq_fderiv_apply4 f (Ψ_loc y)]
      exact h1.symm
    have hev_ρ : (ρ_4 ∘ Ψ_loc) =ᶠ[nhds y] coordCLM4 1 := by
      filter_upwards [hUraw_open.mem_nhds hy] with w hw
      obtain ⟨hρ_pw, _⟩ := hθ₂_inv_ρz (w 1, w 2) (hUraw_B₂ w hw)
      have hsp_w : spatialProj4 (Ψ_loc w) = spatialProj4 (C.Ψ (Θ₀ w)) := by
        ext i; simp only [Ψ_loc, Ψ_t₀, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_succ]
      have h1 : ρ_4 (Ψ_loc w) = ρ_4 (C.Ψ (Θ₀ w)) := by dsimp only [ρ_4, weylRho4]; rw [hsp_w]
      change ρ_4 (Ψ_loc w) = w 1
      rw [h1]
      exact (hcomp_eq (Θ₀ w) (hΘ₀_maps hw)).1.trans (by
        have hw12 : ((Θ₀ w) 1, (Θ₀ w) 2) = θ₂ (w 1, w 2) := by
          dsimp only [Θ₀]; simp only [mkVec4_one, mkVec4_two]
        rw [hw12]; exact hρ_pw)
    have hev_z : (z_4 ∘ Ψ_loc) =ᶠ[nhds y] coordCLM4 2 := by
      filter_upwards [hUraw_open.mem_nhds hy] with w hw
      obtain ⟨_, hz_pw⟩ := hθ₂_inv_ρz (w 1, w 2) (hUraw_B₂ w hw)
      have hsp_w : spatialProj4 (Ψ_loc w) = spatialProj4 (C.Ψ (Θ₀ w)) := by
        ext i; simp only [Ψ_loc, Ψ_t₀, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_succ]
      have h1 : z_4 (Ψ_loc w) = z_4 (C.Ψ (Θ₀ w)) := by dsimp only [z_4, weylZ4]; rw [hsp_w]
      change z_4 (Ψ_loc w) = w 2
      rw [h1]
      exact (hcomp_eq (Θ₀ w) (hΘ₀_maps hw)).2.trans (by
        have hw12 : ((Θ₀ w) 1, (Θ₀ w) 2) = θ₂ (w 1, w 2) := by
          dsimp only [Θ₀]; simp only [mkVec4_one, mkVec4_two]
        rw [hw12]; exact hz_pw)
    obtain ⟨_, _, hd_ρ_Vρ, hd_z_Vρ, hd_ρ_Vz, hd_z_Vz, _, _, _, _, _, _,
      hVρT, hVzT, hVρZ, hVzZ, _, _, _⟩ :=
      weylVec_dirDeriv_and_gram_props4 S A E_col G_tw D_out W_pot hx_off
    have hlor_y : IsLorentzianMatrix4 (S₀.g (Ψ_loc y)) :=
      S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ hx_off.1)
    have hbilin_sym : ∀ u v : Vec4,
        bilinForm4 (S₀.g (Ψ_loc y)) u v = bilinForm4 (S₀.g (Ψ_loc y)) v u := by
      intro u v; unfold bilinForm4; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [show S₀.g (Ψ_loc y) a b = S₀.g (Ψ_loc y) b a from hlor_y.symm.apply b a]; ring
    have hbilin_sub : ∀ u v₁ v₂ : Vec4,
        bilinForm4 (S₀.g (Ψ_loc y)) u (v₁ - v₂) =
          bilinForm4 (S₀.g (Ψ_loc y)) u v₁ - bilinForm4 (S₀.g (Ψ_loc y)) u v₂ := by
      intro u v₁ v₂; unfold bilinForm4
      simp only [Pi.sub_apply, Fin.sum_univ_four]; ring
    have hdd_sub : ∀ (f : Vec4 → ℝ) (v₁ v₂ : Vec4),
        dirDeriv4 f (Ψ_loc y) (v₁ - v₂) =
          dirDeriv4 f (Ψ_loc y) v₁ - dirDeriv4 f (Ψ_loc y) v₂ := by
      intro f v₁ v₂; unfold dirDeriv4
      simp only [Pi.sub_apply, Fin.sum_univ_four]; ring
    have hcol1 : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 1) =
        weylVecRho4 S A E_col G_tw D_out W_pot (Ψ_loc y) := by
      apply sub_eq_zero.mp
      obtain ⟨hoT, hoZ⟩ := horth_03 1 (Or.inl rfl)
      refine eq_zero_of_orth_weyl_frame4 S A E_col G_tw D_out W_pot hx_off ?_ ?_ ?_ ?_
      · rw [hbilin_sub, hoT, hbilin_sym _ (weylVecRho4 _ _ _ _ _ _ _), hVρT, sub_zero]
      · rw [hbilin_sub, hoZ, hbilin_sym _ (weylVecRho4 _ _ _ _ _ _ _), hVρZ, sub_zero]
      · rw [hdd_sub, hdd_chain hρ4_d 1, pderiv4_eq_of_eventuallyEq hev_ρ 1, hd_ρ_Vρ]
        unfold pderiv4; rw [(coordCLM4 1).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply, ↓reduceIte, sub_self]
      · rw [hdd_sub, hdd_chain hz4_d 1, pderiv4_eq_of_eventuallyEq hev_z 1, hd_z_Vρ]
        unfold pderiv4; rw [(coordCLM4 2).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
    have hcol2 : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 2) =
        weylVecZ4 S A E_col G_tw D_out W_pot (Ψ_loc y) := by
      apply sub_eq_zero.mp
      obtain ⟨hoT, hoZ⟩ := horth_03 2 (Or.inr rfl)
      refine eq_zero_of_orth_weyl_frame4 S A E_col G_tw D_out W_pot hx_off ?_ ?_ ?_ ?_
      · rw [hbilin_sub, hoT, hbilin_sym _ (weylVecZ4 _ _ _ _ _ _ _), hVzT, sub_zero]
      · rw [hbilin_sub, hoZ, hbilin_sym _ (weylVecZ4 _ _ _ _ _ _ _), hVzZ, sub_zero]
      · rw [hdd_sub, hdd_chain hρ4_d 2, pderiv4_eq_of_eventuallyEq hev_ρ 2, hd_ρ_Vz]
        unfold pderiv4; rw [(coordCLM4 1).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero]
      · rw [hdd_sub, hdd_chain hz4_d 2, pderiv4_eq_of_eventuallyEq hev_z 2, hd_z_Vz]
        unfold pderiv4; rw [(coordCLM4 2).fderiv]
        simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply, ↓reduceIte, sub_self]
    exact ⟨hρ_y, hz_y, hcol0, hcol1, hcol2, hcol3⟩
  -- Invert `Ψ_loc` locally at `y₀ ∈ U_raw` and shrink to a coordinate box `U_W`:
  obtain ⟨U₂, V₂, Ψ_loc_inv, hU₂_open, hy₀_U₂, hU₂_sub, hV₂_open, hΨy₀_V₂, hinv_cd,
    hfwd_maps, hinv_maps, hleft_inv, hright_inv⟩ :=
    exists_smooth_local_inverse4 hUraw_open hΨloc_cd_raw hΨloc_unit hy₀_Uraw
  rw [hΨloc_y₀] at hΨy₀_V₂
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ := Metric.isOpen_iff.mp hU₂_open y₀ hy₀_U₂
  let δ₂ : ℝ := min (C.δ / 2) (r_box / 2)
  let ε₂ : ℝ := min (ε₁ / 2) (r_box / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos C.δ_pos) (half_pos hr_box_pos)
  have hε₂_pos : 0 < ε₂ := lt_min (half_pos hε₁_pos) (half_pos hr_box_pos)
  have hε₂_le : ε₂ ≤ ρ₀ / 2 := by
    have h1 : ε₂ ≤ ε₁ / 2 := min_le_left _ _
    have h2 : ε₁ ≤ ρ₀ / 2 := min_le_left _ _
    linarith [hε₁_pos]
  let U_W := openCoordBox4 y₀ δ₂ ε₂ ε₂ δ₂
  have hUW_open : IsOpen U_W := isOpen_openCoordBox4 y₀ δ₂ ε₂ ε₂ δ₂
  have hy₀_UW : y₀ ∈ U_W := self_mem_openCoordBox4 y₀ hδ₂_pos hε₂_pos hε₂_pos hδ₂_pos
  have hUW_sub_U₂ : U_W ⊆ U₂ := by
    intro y hy
    apply hr_box_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr_box_pos]
    intro μ; simp only [Real.dist_eq]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact lt_of_lt_of_le hy.1 (le_trans (min_le_right _ _) (le_of_lt (half_lt_self hr_box_pos)))
    · exact lt_of_lt_of_le hy.2.1 (le_trans (min_le_right _ _) (le_of_lt (half_lt_self hr_box_pos)))
    · exact lt_of_lt_of_le hy.2.2.1 (le_trans (min_le_right _ _) (le_of_lt (half_lt_self hr_box_pos)))
    · exact lt_of_lt_of_le hy.2.2.2 (le_trans (min_le_right _ _) (le_of_lt (half_lt_self hr_box_pos)))
  have hUW_sub_raw : U_W ⊆ U_raw := fun y hy => hU₂_sub (hUW_sub_U₂ hy)
  have hUW_half : U_W ⊆ weylHalfSpace4 := by
    intro y hy
    have h1 : |y 1 - ρ₀| < ε₂ := by simpa only [y₀, mkVec4_one] using hy.2.1
    change 0 < y 1
    linarith [(abs_lt.mp h1).1, hε₂_le, hρ₀_pos]
  let V_x : Set Vec4 := {x ∈ V₂ ∩ offAxisExterior4 S A | Ψ_loc_inv x ∈ U_W}
  have hVx_open : IsOpen V_x :=
    (hinv_cd.mono inter_subset_left).continuousOn.isOpen_inter_preimage
      (hV₂_open.inter (isOpen_offAxisExterior4 S A)) hUW_open
  have hinv_x₀ : Ψ_loc_inv x₀ = y₀ := by
    rw [← hΨloc_y₀]; exact hleft_inv y₀ hy₀_U₂
  have hx₀_Vx : x₀ ∈ V_x := ⟨⟨hΨy₀_V₂, hx₀⟩, by rw [hinv_x₀]; exact hy₀_UW⟩
  have hΨ_maps_Vx : MapsTo Ψ_loc U_W V_x := by
    intro y hy
    have hy₂ : y ∈ U₂ := hUW_sub_U₂ hy
    refine ⟨⟨hfwd_maps hy₂, hΨloc_maps_off y (hUW_sub_raw hy)⟩, ?_⟩
    rw [hleft_inv y hy₂]; exact hy
  refine ⟨δ₂, ε₂, V_x, Ψ_loc, Ψ_loc_inv, hδ₂_pos, hε₂_pos, hε₂_le,
    hUW_half, hVx_open, hx₀_Vx, fun _ hx => hx.1.2,
    hΨloc_cd_raw.mono hUW_sub_raw, hinv_cd.mono fun _ hx => hx.1.1,
    hΨ_maps_Vx, fun _ hx => hx.2,
    fun y hy => hleft_inv y (hUW_sub_U₂ hy),
    fun x hx => hright_inv x hx.1.1,
    hΨloc_y₀, hinv_x₀,
    fun y hy => hΨloc_props y (hUW_sub_raw hy)⟩

/-!
### 2. Compactness of Off-Axis Weyl Rectangles (`weylRectQ4`)
-/

/-- Compact spatial Weyl rectangle `{q ∈ Q | a² ≤ W_3(q) ≤ b² ∧ c ≤ z_Weyl(q) ≤ d}`. -/
def weylRectQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (a b c d : ℝ) : Set Vec3 :=
  {q ∈ S.toExterior.Q |
    a ^ 2 ≤ orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) ∧
    orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) ≤ b ^ 2 ∧
    c ≤ W_pot.z_Weyl q ∧ W_pot.z_Weyl q ≤ d}

lemma weylRectQ4_sub_offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {a b c d : ℝ} (ha : 0 < a) :
    weylRectQ4 S A E_col G_tw D_out W_pot a b c d ⊆ offAxisQ4 S A := by
  intro q ⟨hq_Q, ha_le, _, _, _⟩
  refine ⟨hq_Q, fun hZ0 => ?_⟩
  have hW0 : orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) = 0 :=
    ((A.spacelike_and_orbit_area_pos_off_axis _
      ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq_Q)).2.1).mp hZ0
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  linarith

lemma weylRectQ4_mono
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha2 : 0 ≤ a₂) (ha : a₂ ≤ a₁) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    weylRectQ4 S A E_col G_tw D_out W_pot a₁ b₁ c₁ d₁ ⊆
      weylRectQ4 S A E_col G_tw D_out W_pot a₂ b₂ c₂ d₂ := by
  intro q ⟨hq_Q, h1, h2, h3, h4⟩
  refine ⟨hq_Q, le_trans (by nlinarith) h1, le_trans h2 (by nlinarith),
    le_trans hc h3, le_trans h4 hd⟩

private lemma isCompact_sep_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ContinuousOn f K)
    {F : Set β} (hF : IsClosed F) :
    IsCompact {x ∈ K | f x ∈ F} := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hclosed : IsClosed ((K.domRestrict f) ⁻¹' F) := hF.preimage hf.domRestrict
  have himg : Subtype.val '' ((K.domRestrict f) ⁻¹' F) = {x ∈ K | f x ∈ F} := by
    ext x; constructor
    · rintro ⟨⟨y, hyK⟩, hyF, rfl⟩; exact ⟨hyK, hyF⟩
    · rintro ⟨hxK, hxF⟩; exact ⟨⟨x, hxK⟩, hxF, rfl⟩
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtype_val

private lemma abs_sub_le_mul_of_deriv_le_on_Icc
    {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (_hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hbnd : ∀ t ∈ Icc a b, |f' t| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hdiff : f b - f a = f' ξ * (b - a) :=
      (eq_div_iff (ne_of_gt hba_pos)).mp hξ_eq |>.symm
    rw [hdiff, abs_mul, abs_of_pos hba_pos]
    exact mul_le_mul_of_nonneg_right (hbnd ξ ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩)
      (le_of_lt hba_pos)

private lemma continuousOn_orbitAreaInvariant4_sp0
    {g : Sym2Field4} {Z : VecField4} {U : Set Vec3}
    (hg : ∀ μ ν : Fin 4, ContinuousOn (fun q : Vec3 => g (spacetimePoint4 0 q) μ ν) U)
    (hZ : ∀ μ : Fin 4, ContinuousOn (fun q : Vec3 => Z (spacetimePoint4 0 q) μ) U) :
    ContinuousOn (fun q => orbitAreaInvariant4 stationaryVec4 Z g (spacetimePoint4 0 q)) U := by
  unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
  have hTZ : ContinuousOn
      (fun q => ∑ μ : Fin 4, ∑ ν : Fin 4,
        stationaryVec4 (spacetimePoint4 0 q) μ * g (spacetimePoint4 0 q) μ ν *
          Z (spacetimePoint4 0 q) ν) U :=
    continuousOn_finsetSum Finset.univ fun μ _ => continuousOn_finsetSum Finset.univ fun ν _ =>
      (continuousOn_const.mul (hg μ ν)).mul (hZ ν)
  have hTT : ContinuousOn
      (fun q => ∑ μ : Fin 4, ∑ ν : Fin 4,
        stationaryVec4 (spacetimePoint4 0 q) μ * g (spacetimePoint4 0 q) μ ν *
          stationaryVec4 (spacetimePoint4 0 q) ν) U :=
    continuousOn_finsetSum Finset.univ fun μ _ => continuousOn_finsetSum Finset.univ fun ν _ =>
      (continuousOn_const.mul (hg μ ν)).mul continuousOn_const
  have hZZ : ContinuousOn
      (fun q => ∑ μ : Fin 4, ∑ ν : Fin 4,
        Z (spacetimePoint4 0 q) μ * g (spacetimePoint4 0 q) μ ν *
          Z (spacetimePoint4 0 q) ν) U :=
    continuousOn_finsetSum Finset.univ fun μ _ => continuousOn_finsetSum Finset.univ fun ν _ =>
      ((hZ μ).mul (hg μ ν)).mul (hZ ν)
  exact (hTZ.pow 2).sub (hTT.mul hZZ)

private lemma weylRectQ4_inner_radius_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    ∃ r_lo_sq : ℝ, 1 < r_lo_sq ∧
      ∀ q ∈ weylRectQ4 S A E_col G_tw D_out W_pot a b c d,
        r_lo_sq ≤ euclidNormSq3 (S.toExterior.Ψ₃_inv q) := by
  let S₀ := S.toExterior
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  have hsp0_cont : Continuous (spacetimePoint4 0) :=
    contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
  have hg_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun q : Vec3 => S₀.g (spacetimePoint4 0 q) μ ν) E_col.W_ext := fun μ ν =>
    (S₀.vacuum.smooth μ ν).continuousOn.comp hsp0_cont.continuousOn fun q hq =>
      E_col.W_ext_sub_Ω₃ hq
  have hZ_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => E_col.Z_ext (spacetimePoint4 0 q) μ) E_col.W_ext := fun μ =>
    (E_col.periodic_flow.killing.smooth μ).continuousOn.comp hsp0_cont.continuousOn fun q hq => hq
  have hW3_cont : ContinuousOn W₃_ext E_col.W_ext :=
    continuousOn_orbitAreaInvariant4_sp0 hg_cont hZ_cont
  have hshell_sub_rball : closedShell3 1 2 ⊆ exteriorBall3 E_col.r_ball := by
    intro u hu
    change E_col.r_ball ^ 2 < euclidNormSq3 u
    have hr_pos : 0 < E_col.r_ball := by linarith [E_col.r_ball_gt_half]
    have hr_sq : E_col.r_ball ^ 2 < 1 ^ 2 := by nlinarith [E_col.r_ball_lt_one]
    exact lt_of_lt_of_le hr_sq hu.1
  have hshell_sub_rin : closedShell3 1 2 ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have hrin_lt : S₀.r_in < 1 := lt_trans E_col.r_ball_gt_r_in E_col.r_ball_lt_one
    have hrin_sq : S₀.r_in ^ 2 < 1 ^ 2 := by nlinarith [S₀.r_in_pos]
    exact lt_of_lt_of_le hrin_sq hu.1
  have hΨ_maps_Wext : MapsTo S₀.Ψ₃ (closedShell3 1 2) E_col.W_ext := by
    intro u hu
    have hmem_ball : S₀.Ψ₃ u ∈ E_col.W_ball := by
      rw [E_col.W_ball_eq_image]; exact ⟨u, hshell_sub_rball hu, rfl⟩
    rw [E_col.W_ext_eq]; exact E_col.W_ball_sub_union hmem_ball
  have hW_shell_cont : ContinuousOn (fun u => W₃_ext (S₀.Ψ₃ u)) (closedShell3 1 2) :=
    hW3_cont.comp (S₀.continuousOn_Ψ₃.mono hshell_sub_rin) hΨ_maps_Wext
  obtain ⟨W_hor, σ_3, W_til₃, _, _, _, _, _, _, hH_Whor, _, _, _, _, hH_iff_σ, _, hW_fac,
    _, _, _, _, _, _, _, _, _⟩ :=
    exists_horizon_weyl_collar_factorization4 S A E_col G_tw
  have hW_zero_sphere : ∀ u ∈ unitSphere3, W₃_ext (S₀.Ψ₃ u) = 0 := by
    intro u hu
    have hH : S₀.Ψ₃ u ∈ S₀.horizonSection3 := ⟨u, hu, rfl⟩
    have hσ0 : σ_3 (S₀.Ψ₃ u) = 0 := (hH_iff_σ _ (hH_Whor hH)).mp hH
    change (fun q =>
        orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S.toExterior.g (spacetimePoint4 0 q))
      (S₀.Ψ₃ u) = 0
    rw [hW_fac _ (hH_Whor hH), hσ0, sq, zero_mul, zero_mul]
  let K_in : Set Vec3 := {u ∈ closedShell3 1 2 | a ^ 2 ≤ W₃_ext (S₀.Ψ₃ u)}
  have hKin_cpt : IsCompact K_in :=
    isCompact_sep_of_continuousOn (isCompact_closedShell3 1 2) hW_shell_cont isClosed_Ici
  have hW_eq_on_Q : ∀ q ∈ S₀.Q,
      W₃_ext q = orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) := by
    intro q hq
    have hZeq : E_col.Z_ext (spacetimePoint4 0 q) = A.Z (spacetimePoint4 0 q) :=
      E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq)
    dsimp only [W₃_ext]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    simp_rw [hZeq]
  have hQ_norm_gt1 : ∀ q ∈ S₀.Q, 1 < euclidNormSq3 (S₀.Ψ₃_inv q) := by
    intro q hq
    rw [S₀.Q_eq_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    rw [S₀.Ψ₃_left_inv v (S₀.exteriorBall3_one_sub_r_in hv)]
    have hv' : (1 : ℝ) ^ 2 < euclidNormSq3 v := hv
    linarith
  by_cases hne : K_in.Nonempty
  · obtain ⟨u_min, hu_min, hmin⟩ :=
      hKin_cpt.exists_isMinOn hne continuous_euclidNormSq3.continuousOn
    have hu_gt1 : 1 < euclidNormSq3 u_min := by
      have hge1 : 1 ≤ euclidNormSq3 u_min := by simpa only [one_pow] using hu_min.1.1
      rcases eq_or_lt_of_le hge1 with heq1 | hgt1
      · have hsph : u_min ∈ unitSphere3 := heq1.symm
        have h0 : W₃_ext (S₀.Ψ₃ u_min) = 0 := hW_zero_sphere u_min hsph
        have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
        linarith [hu_min.2]
      · exact hgt1
    refine ⟨min (euclidNormSq3 u_min) 4, lt_min hu_gt1 (by norm_num), ?_⟩
    intro q ⟨hq_Q, ha_le, _, _, _⟩
    let u := S₀.Ψ₃_inv q
    have hu_ext1 : 1 < euclidNormSq3 u := hQ_norm_gt1 q hq_Q
    by_cases hle4 : euclidNormSq3 u ≤ 4
    · have hΨu : S₀.Ψ₃ u = q := S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq_Q)
      have hu_Kin : u ∈ K_in := by
        refine ⟨⟨by simp only [one_pow]; linarith, by norm_num [hle4]⟩, ?_⟩
        rw [hΨu, hW_eq_on_Q q hq_Q]; exact ha_le
      exact le_trans (min_le_left _ _) (hmin hu_Kin)
    · push Not at hle4
      exact le_trans (min_le_right _ _) (le_of_lt hle4)
  · refine ⟨4, by norm_num, ?_⟩
    intro q ⟨hq_Q, ha_le, _, _, _⟩
    let u := S₀.Ψ₃_inv q
    by_contra hlt4
    push Not at hlt4
    have hu_ext1 : 1 < euclidNormSq3 u := hQ_norm_gt1 q hq_Q
    have hΨu : S₀.Ψ₃ u = q := S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq_Q)
    have hu_Kin : u ∈ K_in := by
      refine ⟨⟨by simp only [one_pow]; linarith, by norm_num; linarith⟩, ?_⟩
      rw [hΨu, hW_eq_on_Q q hq_Q]; exact ha_le
    exact hne ⟨u, hu_Kin⟩
private lemma weylRectQ4_outer_radius_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (a b c d : ℝ) :
    ∃ R_hi : ℝ, 1 < R_hi ∧
      ∀ q ∈ weylRectQ4 S A E_col G_tw D_out W_pot a b c d,
        euclidNormSq3 (S.toExterior.Ψ₃_inv q) ≤ R_hi ^ 2 := by
  let S₀ := S.toExterior
  let M_z : ℝ := max |c| |d| + 2 * |b| + 1
  obtain ⟨T_p, hTp⟩ :=
    (W_pot.z_Weyl_ray_plus_tendsto.eventually (eventually_gt_atTop M_z)).exists_forall_of_atTop
  obtain ⟨T_m, hTm⟩ :=
    (W_pot.z_Weyl_ray_minus_tendsto.eventually (eventually_lt_atBot (-M_z))).exists_forall_of_atTop
  let T_z : ℝ := max (max (2 * D_out.R_out) (2 * D_out.C_out)) (max T_p T_m) + 1
  have hTz_gt_2Rout : 2 * D_out.R_out < T_z := by
    have : 2 * D_out.R_out ≤ max (max (2 * D_out.R_out) (2 * D_out.C_out)) (max T_p T_m) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp only [T_z]; linarith
  have hTz_gt_2Cout : 2 * D_out.C_out < T_z := by
    have : 2 * D_out.C_out ≤ max (max (2 * D_out.R_out) (2 * D_out.C_out)) (max T_p T_m) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp only [T_z]; linarith
  have hTz_gt_Tp : T_p < T_z := by
    have : T_p ≤ max (max (2 * D_out.R_out) (2 * D_out.C_out)) (max T_p T_m) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp only [T_z]; linarith
  have hTz_gt_Tm : T_m < T_z := by
    have : T_m ≤ max (max (2 * D_out.R_out) (2 * D_out.C_out)) (max T_p T_m) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [T_z]; linarith
  have hTz_pos : 0 < T_z := by linarith [D_out.R_out_ge_one, hTz_gt_2Rout]
  let B_hi : ℝ := T_z + 2 * |b| + 1
  have hBhi_gt_Rout : D_out.R_out < B_hi := by
    dsimp only [B_hi]; linarith [D_out.R_out_ge_one, hTz_gt_2Rout, abs_nonneg b]
  obtain ⟨R_hi, hRhi_gt1, hcov⟩ := D_out.covers_outer B_hi hBhi_gt_Rout
  refine ⟨R_hi, hRhi_gt1, ?_⟩
  intro q ⟨hq_Q, _, hb_le, hc_le, hd_le⟩
  by_contra hgt_sq
  push Not at hgt_sq
  have hRhi_pos : 0 < R_hi := lt_trans zero_lt_one hRhi_gt1
  have hgt_norm : R_hi < euclidNorm3 (S₀.Ψ₃_inv q) := by
    unfold euclidNorm3
    rw [← Real.sqrt_sq (le_of_lt hRhi_pos)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
  obtain ⟨hq_Qout, hBhi_lt⟩ := hcov q hq_Q hgt_norm
  let w : Vec3 := D_out.Φ_align_inv q
  have hw_ext : w ∈ exteriorBall3 D_out.R_out := D_out.Φ_align_inv_maps hq_Qout
  have hΦw : D_out.Φ_align w = q := D_out.Φ_align_right_inv q hq_Qout
  have hw_norm_gt_2Cout : 2 * D_out.C_out < euclidNorm3 w := by
    have : T_z ≤ B_hi := by dsimp only [B_hi]; linarith [abs_nonneg b]
    linarith [hTz_gt_2Cout, hBhi_lt]
  have hw_norm_pos : 0 < euclidNorm3 w := by linarith [D_out.C_out_pos, hw_norm_gt_2Cout]
  have hCout_div_le : D_out.C_out / euclidNorm3 w ≤ 1 / 2 := by
    rw [div_le_iff₀ hw_norm_pos]; linarith
  -- Bound `cylRadius3 w ≤ 2 * |b|` from `D_out.orbit_area_bound`:
  have horb_bnd := D_out.orbit_area_bound w hw_ext
  rw [hΦw] at horb_bnd
  have hcyl_le_2b : cylRadius3 w ≤ 2 * |b| := by
    have h1 : (cylRadius3 w) ^ 2 -
        orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) ≤
          (1 / 2) * (cylRadius3 w) ^ 2 := by
      have habs := (abs_le.mp horb_bnd).1
      have hmul : (D_out.C_out / euclidNorm3 w) * (cylRadius3 w) ^ 2 ≤
          (1 / 2) * (cylRadius3 w) ^ 2 :=
        mul_le_mul_of_nonneg_right hCout_div_le (sq_nonneg _)
      linarith
    have h2 : (cylRadius3 w) ^ 2 ≤ (2 * |b|) ^ 2 := by
      have hsq_b : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      nlinarith [hb_le, hsq_b]
    have h2b_nn : 0 ≤ 2 * |b| := by positivity
    nlinarith [cylRadius3_nonneg w]
  -- Deduce `T_z < |w 2|`:
  have hw_norm_sq : (euclidNorm3 w) ^ 2 = (cylRadius3 w) ^ 2 + (w 2) ^ 2 := by
    have hnn : 0 ≤ euclidNormSq3 w := by unfold euclidNormSq3; positivity
    unfold euclidNorm3
    rw [Real.sq_sqrt hnn, sq_cylRadius3]
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three]
  have hw2_gt_Tz : T_z < |w 2| := by
    have hB_nn : 0 ≤ B_hi := by dsimp only [B_hi]; positivity
    have hB_sq_lt : B_hi ^ 2 < (euclidNorm3 w) ^ 2 := by nlinarith [hBhi_lt]
    have hcyl_sq_le : (cylRadius3 w) ^ 2 ≤ (2 * |b|) ^ 2 := by
      nlinarith [cylRadius3_nonneg w, abs_nonneg b, hcyl_le_2b]
    have hw2_sq_gt : T_z ^ 2 < |w 2| ^ 2 := by
      rw [sq_abs]
      dsimp only [B_hi] at hB_sq_lt
      nlinarith [hTz_pos, abs_nonneg b]
    nlinarith [hTz_pos, abs_nonneg (w 2)]
  -- Integrate `W_pot.z_Weyl ∘ D_out.Φ_align` along `γ s = ![0, 0, w 2] + s • ![w 0, w 1, 0]`:
  let f_z : Vec3 → ℝ := W_pot.z_Weyl ∘ D_out.Φ_align
  have hfz_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_z (exteriorBall3 D_out.R_out) :=
    W_pot.z_Weyl_smooth.comp D_out.Φ_align_smooth fun u hu =>
      W_pot.Q_sub_W_ball' (S.Q_end_sub_Q (D_out.Q_out_sub_Q_end (D_out.Φ_align_maps hu)))
  let v_xy : Vec3 := ![w 0, w 1, 0]
  let w_ax : Vec3 := ![0, 0, w 2]
  let γ : ℝ → Vec3 := fun s => w_ax + s • v_xy
  have hγ_ext : ∀ s : ℝ, γ s ∈ exteriorBall3 D_out.R_out ∧ 2 * D_out.C_out < euclidNorm3 (γ s) := by
    intro s
    have hγ2 : (γ s) 2 = w 2 := by
      change w 2 + s * 0 = w 2
      ring
    have hsq_ge : (w 2) ^ 2 ≤ euclidNormSq3 (γ s) := by
      have h0_nn : 0 ≤ ((γ s) 0) ^ 2 := sq_nonneg _
      have h1_nn : 0 ≤ ((γ s) 1) ^ 2 := sq_nonneg _
      unfold euclidNormSq3; simp only [Fin.sum_univ_three, hγ2]
      linarith
    have hw2_sq_gt_R : D_out.R_out ^ 2 < (w 2) ^ 2 := by
      have hlt_abs : D_out.R_out < |w 2| := by
        linarith [D_out.R_out_ge_one, hTz_gt_2Rout, hw2_gt_Tz]
      have hR_nn : 0 ≤ D_out.R_out := by linarith [D_out.R_out_ge_one]
      rw [← sq_abs (w 2)]
      exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hR_nn, abs_abs])
    refine ⟨lt_of_lt_of_le hw2_sq_gt_R hsq_ge, ?_⟩
    have hnorm_ge : |w 2| ≤ euclidNorm3 (γ s) := by
      unfold euclidNorm3; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_ge
    linarith [hTz_gt_2Cout, hw2_gt_Tz]
  have hv_xy_decomp : v_xy = (w 0) • basisVec3 0 + (w 1) • basisVec3 1 := by
    ext i; fin_cases i
    · change w 0 = w 0 * 1 + w 1 * 0; ring
    · change w 1 = w 0 * 0 + w 1 * 1; ring
    · change (0 : ℝ) = w 0 * 0 + w 1 * 0; ring
  have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ => f_z (γ τ)) (fderiv ℝ f_z (γ s) v_xy) s ∧
      |fderiv ℝ f_z (γ s) v_xy| ≤ 2 * |b| := by
    intro s _
    obtain ⟨hγs_ext, hγs_2C⟩ := hγ_ext s
    have hγ_hd : HasDerivAt γ v_xy s := by
      have h0 := ((hasDerivAt_id s).smul_const v_xy).const_add w_ax
      rwa [one_smul] at h0
    have hfz_d : DifferentiableAt ℝ f_z (γ s) :=
      ((hfz_cd.contDiffAt ((isOpen_exteriorBall3 D_out.R_out).mem_nhds hγs_ext)).of_le
        (by simp)).differentiableAt one_ne_zero
    refine ⟨hfz_d.hasFDerivAt.comp_hasDerivAt s hγ_hd, ?_⟩
    have hdiv_s : D_out.C_out / euclidNorm3 (γ s) ≤ 1 / 2 := by
      have hpos : 0 < euclidNorm3 (γ s) := by linarith [D_out.C_out_pos, hγs_2C]
      rw [div_le_iff₀ hpos]; linarith
    have hb0 : |fderiv ℝ f_z (γ s) (basisVec3 0)| ≤ 1 / 2 := by
      have h := W_pot.z_Weyl_outer_fderiv_bound (γ s) hγs_ext 0
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at h
      exact le_trans h hdiv_s
    have hb1 : |fderiv ℝ f_z (γ s) (basisVec3 1)| ≤ 1 / 2 := by
      have h := W_pot.z_Weyl_outer_fderiv_bound (γ s) hγs_ext 1
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at h
      exact le_trans h hdiv_s
    have hw0_le : |w 0| ≤ cylRadius3 w := by
      unfold cylRadius3; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w 1)])
    have hw1_le : |w 1| ≤ cylRadius3 w := by
      unfold cylRadius3; rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w 0)])
    rw [hv_xy_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc |w 0 * (fderiv ℝ f_z (γ s)) (basisVec3 0) + w 1 * (fderiv ℝ f_z (γ s)) (basisVec3 1)|
        ≤ |w 0 * (fderiv ℝ f_z (γ s)) (basisVec3 0)| +
            |w 1 * (fderiv ℝ f_z (γ s)) (basisVec3 1)| := abs_add_le _ _
      _ = |w 0| * |(fderiv ℝ f_z (γ s)) (basisVec3 0)| +
            |w 1| * |(fderiv ℝ f_z (γ s)) (basisVec3 1)| := by rw [abs_mul, abs_mul]
      _ ≤ cylRadius3 w * (1 / 2) + cylRadius3 w * (1 / 2) :=
          add_le_add (mul_le_mul hw0_le hb0 (abs_nonneg _) (cylRadius3_nonneg w))
            (mul_le_mul hw1_le hb1 (abs_nonneg _) (cylRadius3_nonneg w))
      _ = cylRadius3 w := by ring
      _ ≤ 2 * |b| := hcyl_le_2b
  have hdiff_le : |f_z (γ 1) - f_z (γ 0)| ≤ 2 * |b| := by
    have h := abs_sub_le_mul_of_deriv_le_on_Icc (a := 0) (b := 1) (C := 2 * |b|)
      zero_le_one (by positivity)
      (fun s hs => (hγ_deriv s hs).1) (fun s hs => (hγ_deriv s hs).2)
    linarith
  have hγ1 : γ 1 = w := by
    ext i; fin_cases i
    · change (0 : ℝ) + 1 * w 0 = w 0; ring
    · change (0 : ℝ) + 1 * w 1 = w 1; ring
    · change w 2 + 1 * 0 = w 2; ring
  have hγ0 : γ 0 = w_ax := by
    ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero]
  rw [hγ1, hγ0] at hdiff_le
  have hfz_w : f_z w = W_pot.z_Weyl q := by dsimp only [f_z]; rw [Function.comp_apply, hΦw]
  rw [hfz_w] at hdiff_le
  rcases lt_or_gt_of_ne (show w 2 ≠ 0 by intro h0; simp [h0] at hw2_gt_Tz; linarith) with hw2_neg | hw2_pos
  · have hmw2_gt : T_m ≤ -w 2 := by
      rw [abs_of_neg hw2_neg] at hw2_gt_Tz; linarith
    have hray_lt : f_z w_ax < -M_z := by
      have hwax_eq : w_ax = ![0, 0, -(-w 2)] := by rw [neg_neg]
      dsimp only [f_z]; rw [Function.comp_apply, hwax_eq]
      exact hTm (-w 2) hmw2_gt
    have hc_ge : -(max |c| |d|) ≤ c := by
      have : |c| ≤ max |c| |d| := le_max_left _ _
      linarith [neg_abs_le c]
    dsimp only [M_z] at hray_lt
    linarith [(abs_le.mp hdiff_le).2, hc_le]
  · have hw2_ge : T_p ≤ w 2 := by
      rw [abs_of_pos hw2_pos] at hw2_gt_Tz; linarith
    have hray_gt : M_z < f_z w_ax := hTp (w 2) hw2_ge
    have hd_le_max : d ≤ max |c| |d| := le_trans (le_abs_self d) (le_max_right _ _)
    dsimp only [M_z] at hray_gt
    linarith [(abs_le.mp hdiff_le).1, hd_le]

/-- Every off-axis Weyl rectangle `weylRectQ4 S A E_col G_tw D_out W_pot a b c d` with `0 < a`
is compact in `Vec3`. -/
theorem isCompact_weylRectQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    IsCompact (weylRectQ4 S A E_col G_tw D_out W_pot a b c d) := by
  let S₀ := S.toExterior
  obtain ⟨r_lo_sq, hr_lo_gt1, hlo⟩ :=
    weylRectQ4_inner_radius_bound S A E_col G_tw D_out W_pot ha b c d
  obtain ⟨R_hi, hR_hi_gt1, hhi⟩ :=
    weylRectQ4_outer_radius_bound S A E_col G_tw D_out W_pot a b c d
  -- Choose `N : ℕ` so `(innerShellRadius N)^2 ≤ r_lo_sq` and `R_hi ≤ outerShellRadius N`:
  have hr_lo_root_gt1 : 1 < Real.sqrt r_lo_sq := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr_lo_gt1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (Real.sqrt r_lo_sq - 1))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt R_hi
  let N : ℕ := max N₁ N₂
  have hinner_le : (innerShellRadius N) ^ 2 ≤ r_lo_sq := by
    have hpos_diff : 0 < Real.sqrt r_lo_sq - 1 := sub_pos.mpr hr_lo_root_gt1
    have hN_ge1 : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₁ N₂)
    have hgt : 1 / (Real.sqrt r_lo_sq - 1) < (N : ℝ) + 2 := by linarith
    have hdiv_le : 1 / ((N : ℝ) + 2) ≤ Real.sqrt r_lo_sq - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hpos_diff).mp hgt
      linarith [mul_comm (Real.sqrt r_lo_sq - 1) ((N : ℝ) + 2)]
    have hin_le_root : innerShellRadius N ≤ Real.sqrt r_lo_sq := by
      unfold innerShellRadius; linarith
    have hin_nn : 0 ≤ innerShellRadius N := le_of_lt (lt_trans zero_lt_one (innerShellRadius_gt_one N))
    calc (innerShellRadius N) ^ 2 ≤ (Real.sqrt r_lo_sq) ^ 2 := by
            nlinarith [Real.sqrt_nonneg r_lo_sq]
      _ = r_lo_sq := Real.sq_sqrt (by linarith)
  have houter_ge : R_hi ^ 2 ≤ (outerShellRadius N) ^ 2 := by
    have hN_ge2 : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right N₁ N₂)
    have hle : R_hi ≤ outerShellRadius N := by unfold outerShellRadius; linarith
    have hR_nn : 0 ≤ R_hi := le_of_lt (lt_trans zero_lt_one hR_hi_gt1)
    nlinarith [outerShellRadius_ge_two N]
  have hsub_shell : weylRectQ4 S A E_col G_tw D_out W_pot a b c d ⊆ exhaustShell3 S₀ N := by
    intro q hq
    refine ⟨S₀.Ψ₃_inv q, ?_, S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq.1)⟩
    exact ⟨le_trans hinner_le (hlo q hq), le_trans (hhi q hq) houter_ge⟩
  let W_fn : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
  have hsp0_cont : Continuous (spacetimePoint4 0) :=
    contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
  have hg_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun q : Vec3 => S₀.g (spacetimePoint4 0 q) μ ν) S₀.Q := fun μ ν =>
    (S₀.vacuum.smooth μ ν).continuousOn.comp hsp0_cont.continuousOn fun q hq => S₀.Q_sub_Ω₃ hq
  have hZ_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => A.Z (spacetimePoint4 0 q) μ) S₀.Q := fun μ =>
    (A.periodic_flow.killing.smooth μ).continuousOn.comp hsp0_cont.continuousOn fun q hq => hq
  have hW_cont : ContinuousOn W_fn S₀.Q :=
    continuousOn_orbitAreaInvariant4_sp0 hg_cont hZ_cont
  have hz_cont : ContinuousOn W_pot.z_Weyl S₀.Q :=
    W_pot.z_Weyl_smooth.continuousOn.mono W_pot.Q_sub_W_ball'
  have hpair_cont : ContinuousOn (fun q => (W_fn q, W_pot.z_Weyl q)) (exhaustShell3 S₀ N) :=
    (hW_cont.prodMk hz_cont).mono (exhaustShell3_sub_Q S₀ N)
  have heq_set : weylRectQ4 S A E_col G_tw D_out W_pot a b c d =
      {q ∈ exhaustShell3 S₀ N |
        (W_fn q, W_pot.z_Weyl q) ∈ Icc (a ^ 2) (b ^ 2) ×ˢ Icc c d} := by
    ext q; constructor
    · intro hq
      exact ⟨hsub_shell hq, ⟨hq.2.1, hq.2.2.1⟩, ⟨hq.2.2.2.1, hq.2.2.2.2⟩⟩
    · rintro ⟨hq_sh, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨exhaustShell3_sub_Q S₀ N hq_sh, h1, h2, h3, h4⟩
  rw [heq_set]
  exact isCompact_sep_of_continuousOn (isCompact_exhaustShell3 S₀ N) hpair_cont
    (isClosed_Icc.prod isClosed_Icc)

/-- Exhaustion of `offAxisQ4 S A` by compact Weyl rectangles
`{q ∈ Q | (1/(k+1))² ≤ W_3(q) ≤ (k+2)² ∧ -(k+1) ≤ z_Weyl(q) ≤ k+1}`. -/
def exhaustWeylRectQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (k : ℕ) : Set Vec3 :=
  weylRectQ4 S A E_col G_tw D_out W_pot (1 / ((k : ℝ) + 1)) ((k : ℝ) + 2)
    (-((k : ℝ) + 1)) ((k : ℝ) + 1)

lemma isCompact_exhaustWeylRectQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (k : ℕ) :
    IsCompact (exhaustWeylRectQ4 S A E_col G_tw D_out W_pot k) :=
  isCompact_weylRectQ4 S A E_col G_tw D_out W_pot (by positivity) _ _ _

lemma exhaustWeylRectQ4_sub_offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (k : ℕ) :
    exhaustWeylRectQ4 S A E_col G_tw D_out W_pot k ⊆ offAxisQ4 S A :=
  weylRectQ4_sub_offAxisQ4 S A E_col G_tw D_out W_pot (by positivity)

lemma exhaustWeylRectQ4_mono
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    exhaustWeylRectQ4 S A E_col G_tw D_out W_pot k₁ ⊆
      exhaustWeylRectQ4 S A E_col G_tw D_out W_pot k₂ := by
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h
  exact weylRectQ4_mono S A E_col G_tw D_out W_pot
    (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith))
    (by positivity) (by linarith) (by linarith) (by linarith)

lemma exists_exhaustWeylRectQ4_superset_of_compact
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {K : Set Vec3} (hK_cpt : IsCompact K) (hK_sub : K ⊆ offAxisQ4 S A) :
    ∃ k : ℕ, K ⊆ exhaustWeylRectQ4 S A E_col G_tw D_out W_pot k := by
  by_cases hne : K.Nonempty
  · let ρ_3 : Vec3 → ℝ := fun q => weylRho4 S A (spacetimePoint4 0 q)
    have hsp0_cont : Continuous (spacetimePoint4 0) :=
      contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
    have hρ3_cont : ContinuousOn ρ_3 (offAxisQ4 S A) :=
      (contDiffOn_weylRho4 S A).continuousOn.comp hsp0_cont.continuousOn fun q hq => hq
    have hz_cont : ContinuousOn W_pot.z_Weyl (offAxisQ4 S A) :=
      W_pot.z_Weyl_smooth.continuousOn.mono fun q hq => W_pot.Q_sub_W_ball' hq.1
    obtain ⟨q_min, hq_min, hmin_ρ⟩ := hK_cpt.exists_isMinOn hne (hρ3_cont.mono hK_sub)
    obtain ⟨q_max, hq_max, hmax_ρ⟩ := hK_cpt.exists_isMaxOn hne (hρ3_cont.mono hK_sub)
    obtain ⟨q_z, hq_z, hmax_z⟩ :=
      hK_cpt.exists_isMaxOn hne ((continuous_abs.comp_continuousOn hz_cont).mono hK_sub)
    have hρ_min_pos : 0 < ρ_3 q_min := weylRho4_pos_offAxis S A (hK_sub hq_min)
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / ρ_3 q_min)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (ρ_3 q_max)
    obtain ⟨k₃, hk₃⟩ := exists_nat_gt |W_pot.z_Weyl q_z|
    let k : ℕ := max (max k₁ k₂) k₃
    refine ⟨k, ?_⟩
    intro q hq
    have hq_off : q ∈ offAxisQ4 S A := hK_sub hq
    have hW_eq : orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) =
        (ρ_3 q) ^ 2 := by
      have hnn : 0 ≤ orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) :=
        le_of_lt (((A.spacelike_and_orbit_area_pos_off_axis _
          ((mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq_off.1)).2.2
            hq_off.2).2)
      dsimp only [ρ_3, weylRho4]
      rw [spatialProj4_spacetimePoint4]
      exact (Real.sq_sqrt hnn).symm
    have hk_ge1 : (k₁ : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_left k₁ k₂) (le_max_left _ _))
    have hk_ge2 : (k₂ : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right k₁ k₂) (le_max_left _ _))
    have hk_ge3 : (k₃ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hρ_lo : 1 / ((k : ℝ) + 1) ≤ ρ_3 q := by
      have h1 : 1 / ρ_3 q_min < (k : ℝ) + 1 := by linarith
      have h2 : 1 / ((k : ℝ) + 1) ≤ ρ_3 q_min := by
        rw [div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hρ_min_pos).mp h1
        linarith [mul_comm (ρ_3 q_min) ((k : ℝ) + 1)]
      exact le_trans h2 (hmin_ρ hq)
    have hρ_hi : ρ_3 q ≤ (k : ℝ) + 2 :=
      le_trans (hmax_ρ hq) (by linarith)
    have hz_abs : |W_pot.z_Weyl q| ≤ (k : ℝ) + 1 := by
      have hz_le : |W_pot.z_Weyl q| ≤ |W_pot.z_Weyl q_z| := hmax_z hq
      linarith
    refine ⟨hq_off.1, ?_, ?_, (abs_le.mp hz_abs).1, (abs_le.mp hz_abs).2⟩
    · rw [hW_eq]; have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      nlinarith
    · rw [hW_eq]; have : 0 ≤ ρ_3 q := le_of_lt (weylRho4_pos_offAxis S A hq_off)
      nlinarith
  · refine ⟨0, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.empty_subset _

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
