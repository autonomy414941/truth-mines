module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.HorizonNHEKGluing4

/-!
# Global NHEK Horizon Determination from `Ric(g) = 0` and Absence of Conical Singularities

Pulls back the ambient 4D pure-vacuum equation `Ric(g) = 0` of any smooth (`C^∞`, non-analytic)
stationary exterior `S : RotatingDegenerateVacuumExterior4` along the corotating quadratic
geodesic-jet chart `Φ_corot`, integrates the Kunduri–Lucietti horizon ODE system locally around
every `w₀ ∈ S.regSphere3`, glues the canonically normalized polynomial 7-tuple across the
path-connected locus `S.regSphere3`, determines all parameters from the south and north Bochner
pole limits (`U_H = 0` and `U_H = U_tot`), and extends the resulting Near-Horizon Extremal Kerr
(`NHEK`) orbit-norm, twist 1-form, induced metric, and redshift profiles across all of
`unitSphere3`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Coordinate-1 ray derivative helpers and quadratic root uniqueness -/

lemma pderiv4_one_eq_deriv {f : Vec4 → ℝ} {R u : ℝ}
    (hf : DifferentiableAt ℝ f ![0, R, u, 0]) :
    pderiv4 1 f ![0, R, u, 0] = deriv (fun s : ℝ => f ![0, s, u, 0]) R := by
  unfold pderiv4
  have hin : HasDerivAt (fun s : ℝ => (![0, s, u, 0] : Vec4)) (basisVec4 1) R := by
    have heq : (fun s : ℝ => (![0, s, u, 0] : Vec4)) =
        fun s : ℝ => (![0, 0, u, 0] : Vec4) + s • basisVec4 1 := by
      ext s k; fin_cases k <;> simp [basisVec4]
    rw [heq]
    simpa using ((hasDerivAt_id' R).smul_const (basisVec4 1)).const_add (![0, 0, u, 0] : Vec4)
  exact (hf.hasFDerivAt.comp_hasDerivAt R hin).deriv.symm

lemma pderiv4_one_one_eq_deriv2 {U : Set Vec4} (hU : IsOpen U)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ 2 f U) {u : ℝ}
    (hqu : (![0, 0, u, 0] : Vec4) ∈ U) :
    pderiv4 1 (pderiv4 1 f) ![0, 0, u, 0] =
      deriv (deriv (fun s : ℝ => f ![0, s, u, 0])) 0 := by
  have hca : ContDiffAt ℝ 2 f ![0, 0, u, 0] := hf.contDiffAt (hU.mem_nhds hqu)
  have hp1_d : DifferentiableAt ℝ (pderiv4 1 f) ![0, 0, u, 0] :=
    (contDiffAt_pderiv4 1 hca (n := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_one_eq_deriv hp1_d]
  have hray_cont : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
    apply continuous_pi; intro k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hpre : (fun s : ℝ => (![0, s, u, 0] : Vec4)) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hray_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hqu)
  have hev : (fun s : ℝ => pderiv4 1 f ![0, s, u, 0]) =ᶠ[nhds 0]
      deriv (fun r : ℝ => f ![0, r, u, 0]) := by
    filter_upwards [hpre] with s hs
    have hfd : DifferentiableAt ℝ f ![0, s, u, 0] :=
      (((hf.contDiffAt (hU.mem_nhds hs)).of_le one_le_two).differentiableAt one_ne_zero)
    exact pderiv4_one_eq_deriv hfd
  exact hev.deriv_eq

/-- A quadratic polynomial `p₀ + p₁ u + p₂ u²` vanishing at three pairwise distinct real points
has all three coefficients zero. -/
lemma quad_coeffs_eq_zero_of_three_roots {p₀ p₁ p₂ u₁ u₂ u₃ : ℝ}
    (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h13 : u₁ ≠ u₃)
    (e1 : p₀ + p₁ * u₁ + p₂ * u₁ ^ 2 = 0)
    (e2 : p₀ + p₁ * u₂ + p₂ * u₂ ^ 2 = 0)
    (e3 : p₀ + p₁ * u₃ + p₂ * u₃ ^ 2 = 0) :
    p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  have hd12 : (u₁ - u₂) * (p₁ + p₂ * (u₁ + u₂)) = 0 := by linear_combination e1 - e2
  have hs12 : p₁ + p₂ * (u₁ + u₂) = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hd23 : (u₂ - u₃) * (p₁ + p₂ * (u₂ + u₃)) = 0 := by linear_combination e2 - e3
  have hs23 : p₁ + p₂ * (u₂ + u₃) = 0 :=
    (mul_eq_zero.mp hd23).resolve_left (sub_ne_zero.mpr h23)
  have hd13 : (u₁ - u₃) * p₂ = 0 := by linear_combination hs12 - hs23
  have hp₂ : p₂ = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  have hp₁ : p₁ = 0 := by rw [hp₂] at hs12; linarith
  have hp₀ : p₀ = 0 := by rw [hp₁, hp₂] at e1; linarith
  exact ⟨hp₀, hp₁, hp₂⟩

namespace RotatingDegenerateVacuumExterior4

/-! ### 2. Corotating geodesic-jet pullback and local horizon vacuum ODEs -/

lemma hasDerivAt_Φ_col_zero (S : RotatingDegenerateVacuumExterior4)
    {y : Vec4} (hy : y ∈ stationaryCylinder4 S.W_col) :
    HasDerivAt (fun s : ℝ => S.Φ_col s y) (S.Z_col y) 0 := by
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  apply hasDerivAt_vec4_of_coords
  intro μ
  have hΨ_y : DifferentiableAt ℝ (fun p : ℝ × Vec4 => S.Φ_col p.1 p.2 μ) (0, y) :=
    (((S.periodic_collar_flow.flow_smooth μ).contDiffAt
      ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hy⟩)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hin_s : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec4)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)
  have hd1 := hΨ_y.hasFDerivAt.comp_hasDerivAt 0 hin_s
  change HasDerivAt (fun s : ℝ => S.Φ_col s y μ) _ 0 at hd1
  have hd2 := S.periodic_collar_flow.flow_generator y hy μ
  rwa [← hd1.deriv, hd2] at hd1

/-- Along any smooth meridional curve `σ_u : I_u → S.regSphere3` with `σ_u'(u) = V_u3(σ_u u)`,
pulling back `Ric(g) = 0` via the corotating quadratic geodesic-jet map `Φ_corot` yields the four
exact horizon vacuum ODEs for `(P, B_u, B_φ, A)` on `I_u`. -/
lemma corot_pullback_horizon_odes (S : RotatingDegenerateVacuumExterior4)
    {I_u : Set ℝ} (hI_u : IsOpen I_u)
    {σ_u : ℝ → Vec3}
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_u I_u)
    (hσ_reg : ∀ u ∈ I_u, σ_u u ∈ S.regSphere3)
    (hσ_hd : ∀ u ∈ I_u, HasDerivAt σ_u (S.horizonMeridionalVec3 (σ_u u)) u) :
    let P : ℝ → ℝ := fun u => S.horizonOrbitNormSq3 (σ_u u)
    let B_u : ℝ → ℝ := fun u => S.horizonTwistMeridional3 (σ_u u)
    let B_φ : ℝ → ℝ := fun u => S.horizonTwistAxial3 (σ_u u)
    let A : ℝ → ℝ := fun u => S.horizonRedshiftCoeff3 (σ_u u)
    ContDiffOn ℝ (⊤ : ℕ∞) P I_u ∧
    ContDiffOn ℝ (⊤ : ℕ∞) B_u I_u ∧
    ContDiffOn ℝ (⊤ : ℕ∞) B_φ I_u ∧
    (∀ u ∈ I_u, 0 < P u) ∧
    (∀ u ∈ I_u, B_φ u * B_u u * P u + B_φ u * deriv P u - deriv B_φ u * P u = 0) ∧
    (∀ u ∈ I_u,
      B_u u ^ 2 * P u - B_u u * deriv P u - 2 * deriv B_u u * P u + deriv (deriv P) u = 0) ∧
    (∀ u ∈ I_u, B_φ u ^ 2 - B_u u * P u * deriv P u + P u * deriv (deriv P) u = 0) ∧
    (∀ u ∈ I_u,
      2 * A u * P u + B_φ u ^ 2 + B_u u ^ 2 * P u ^ 2 - B_u u * P u * deriv P u -
        deriv B_u u * P u ^ 2 = 0) := by
  intro P B_u B_φ A
  have hσ_rsh : MapsTo σ_u I_u S.regShell3 :=
    fun u hu => S.regSphere3_sub_regShell3 (hσ_reg u hu)
  have hσ_osh : MapsTo σ_u I_u S.outwardShell3 :=
    fun u hu => (hσ_rsh hu).1
  have hσ_ssh : MapsTo σ_u I_u S.sphereShell3 :=
    fun u hu => S.outwardShell3_sub_sphereShell3 (hσ_osh hu)
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P I_u := by
    have hP_sh : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonOrbitNormSq3 S.sphereShell3 := by
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((coordCLM3 i).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3).mul
          (S.contDiffOn_sphereMetric3 i j)).mul
          ((coordCLM3 j).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3)
    exact hP_sh.comp hσ_cd hσ_ssh
  have hBu_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_u I_u :=
    S.contDiffOn_horizonTwistMeridional3.comp hσ_cd hσ_rsh
  have hBφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) B_φ I_u :=
    S.contDiffOn_horizonTwistAxial3.comp hσ_cd hσ_osh
  have hP_pos : ∀ u ∈ I_u, 0 < P u :=
    fun u hu => S.horizonOrbitNormSq3_pos_on_regSphere3 (hσ_reg u hu)
  -- Open `(v, φ)`-invariant cylinder `U_corot` around `{R = 0, u ∈ I_u}`
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  let z₀ : ℝ → ℝ → Vec4 := fun R u => S.transverseJet4 (σ_u u) R
  have hz₀_prod_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => z₀ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ I_u) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun q : Vec3 × ℝ => S.transverseJet4 q.1 q.2) ∘
        fun p : ℝ × ℝ => (σ_u p.2, p.1))
      ((Set.univ : Set ℝ) ×ˢ I_u)
    exact S.contDiffOn_transverseJet4.comp
      ((hσ_cd.comp contDiff_snd.contDiffOn fun _ hp => hp.2).prodMk contDiff_fst.contDiffOn)
      fun _ hp => ⟨hσ_osh hp.2, trivial⟩
  let W_ru : Set (ℝ × ℝ) :=
    ((Set.univ : Set ℝ) ×ˢ I_u) ∩ (fun p : ℝ × ℝ => z₀ p.1 p.2) ⁻¹' Ucol
  have hW_ru_open : IsOpen W_ru :=
    hz₀_prod_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hI_u) hUcol_open
  let U_corot : Set Vec4 := (fun x : Vec4 => (x 1, x 2)) ⁻¹' W_ru
  have hU_open : IsOpen U_corot :=
    hW_ru_open.preimage ((coordCLM4 1).continuous.prodMk (coordCLM4 2).continuous)
  have hU_cyl : ∀ x : Vec4, x ∈ U_corot ↔ (![0, x 1, x 2, 0] : Vec4) ∈ U_corot := by
    intro x; rfl
  have hq_mem : ∀ u ∈ I_u, (![0, 0, u, 0] : Vec4) ∈ U_corot := by
    intro u hu
    refine ⟨⟨trivial, hu⟩, ?_⟩
    change z₀ 0 u ∈ Ucol
    dsimp only [z₀]
    rw [S.transverseJet4_zero]
    exact S.horizonEmbed4_maps_collar (hσ_ssh hu)
  let Φ_corot : Vec4 → Vec4 := fun x =>
    stationaryFlow4 (S.ε_K * x 0)
      (S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0) (z₀ (x 1) (x 2)))
  have hΦ_eq_add : ∀ x : Vec4,
      Φ_corot x =
        S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0) (z₀ (x 1) (x 2)) +
          (S.ε_K * x 0) • basisVec4 0 :=
    fun x => stationaryFlow4_eq_add_smul _ _
  have hΦ_maps_col : MapsTo Φ_corot U_corot Ucol := by
    intro x hx
    have hz : z₀ (x 1) (x 2) ∈ Ucol := hx.2
    have hy : S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0) (z₀ (x 1) (x 2)) ∈ Ucol :=
      S.periodic_collar_flow.flow_maps _ _ hz
    change spatialProj4 (Φ_corot x) ∈ S.W_col
    have hsp : spatialProj4 (Φ_corot x) =
        spatialProj4 (S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0) (z₀ (x 1) (x 2))) := by
      ext i; simp [Φ_corot, stationaryFlow4, spatialProj4]
    rw [hsp]; exact hy
  have hΦ_maps_Ω : MapsTo Φ_corot U_corot (stationaryCylinder4 S.Ω₃) :=
    fun _ hx => S.W_col_sub (hΦ_maps_col hx)
  have hΦ_col_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hz₀_U_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => z₀ (x 1) (x 2)) U_corot := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => z₀ p.1 p.2) ∘ fun x : Vec4 => (x 1, x 2)) U_corot
    exact hz₀_prod_cd.comp
      ((coordCLM4 1).contDiff.contDiffOn.prodMk (coordCLM4 2).contDiff.contDiffOn)
      fun _ hx => hx.1
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_corot U_corot := by
    have hang_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => x 3 - S.ε_K * S.Ω_rot * x 0) U_corot :=
      (coordCLM4 3).contDiff.contDiffOn.sub
        (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn)
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0) (z₀ (x 1) (x 2))) U_corot := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) ∘
          fun x : Vec4 => (x 3 - S.ε_K * S.Ω_rot * x 0, z₀ (x 1) (x 2))) U_corot
      exact hΦ_col_joint_cd.comp (hang_cd.prodMk hz₀_U_cd) fun _ hx => ⟨trivial, hx.2⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => (S.ε_K * x 0) • basisVec4 0) U_corot :=
      (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun x _ => hΦ_eq_add x
  -- Local frame `E a R u` at `z₀ R u` pushed forward by `S.Φ_col`
  let E : Fin 4 → ℝ → ℝ → Vec4
    | 0, R, u => S.orientedGen4 (z₀ R u)
    | 1, R, u => S.outwardNull4 (σ_u u) + R • S.transverseAccel2 (σ_u u)
    | 2, R, u =>
        fderiv ℝ S.horizonEmbed4 (σ_u u) (S.horizonMeridionalVec3 (σ_u u)) +
        R • fderiv ℝ S.outwardNull4 (σ_u u) (S.horizonMeridionalVec3 (σ_u u)) +
        ((1 / 2 : ℝ) * R ^ 2) •
          fderiv ℝ S.transverseAccel2 (σ_u u) (S.horizonMeridionalVec3 (σ_u u))
    | 3, R, u => S.Z_col (z₀ R u)
  have hΦ_col_d : ∀ (α : ℝ) {z : Vec4}, z ∈ Ucol → DifferentiableAt ℝ (S.Φ_col α) z := by
    intro α z hz
    have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) (α, z) :=
      hΦ_col_joint_cd.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hz⟩)
    exact ((hp_cd.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hfd_basis : ∀ {x : Vec4}, x ∈ U_corot → ∀ a : Fin 4,
      fderiv ℝ Φ_corot x (basisVec4 a) =
        fderiv ℝ (S.Φ_col (x 3 - S.ε_K * S.Ω_rot * x 0)) (z₀ (x 1) (x 2))
          (E a (x 1) (x 2)) := by
    intro x hx a
    let α := x 3 - S.ε_K * S.Ω_rot * x 0
    let z := z₀ (x 1) (x 2)
    have hz : z ∈ Ucol := hx.2
    have hu : x 2 ∈ I_u := hx.1.2
    let y := S.Φ_col α z
    have hy : y ∈ Ucol := S.periodic_collar_flow.flow_maps α z hz
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
    have hlhs : HasDerivAt (fun t : ℝ => Φ_corot (x + t • basisVec4 a))
        (fderiv ℝ Φ_corot x (basisVec4 a)) 0 := by
      have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot x) (x + (0 : ℝ) • basisVec4 a) := by
        simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x a 0)
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlhs ⊢
    · -- `a = 0`
      have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 0)) =
          fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) y +
            (S.ε_K * (x 0 + t)) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 0) 0 = x 0 + t := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 0) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 0) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 0) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
        have hang : x 3 - S.ε_K * S.Ω_rot * (x 0 + t) = (-S.ε_K * S.Ω_rot) * t + α := by
          dsimp only [α]; ring
        rw [hang, S.periodic_collar_flow.flow_add _ _ z hz]
      have hd_fl : HasDerivAt (fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) y)
          ((-S.ε_K * S.Ω_rot) • S.Z_col y) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (-S.ε_K * S.Ω_rot) * t) (-S.ε_K * S.Ω_rot) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-S.ε_K * S.Ω_rot)
        have hat : HasDerivAt (fun s : ℝ => S.Φ_col s y) (S.Z_col y) ((-S.ε_K * S.Ω_rot) * 0) := by
          rw [mul_zero]; exact S.hasDerivAt_Φ_col_zero hy
        have hc := hat.hasFDerivAt.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) y) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hc
      have hd_sh : HasDerivAt (fun t : ℝ => (S.ε_K * (x 0 + t)) • basisVec4 0)
          (S.ε_K • basisVec4 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ => S.ε_K * (x 0 + t)) S.ε_K 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul S.ε_K
        simpa using hl.smul_const (basisVec4 0)
      have hrhs : HasDerivAt
          (fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) y +
            (S.ε_K * (x 0 + t)) • basisVec4 0)
          ((-S.ε_K * S.Ω_rot) • S.Z_col y + S.ε_K • basisVec4 0) 0 := hd_fl.add hd_sh
      rw [heq] at hlhs
      rw [hlhs.unique hrhs]
      dsimp only [E]
      rw [S.fderiv_Φ_col_orientedGen4 α hz]
      ext μ
      simp only [orientedGen4, rawGen4, stationaryVec4, y, z,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · -- `a = 1`
      have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 1)) =
          fun t : ℝ => S.Φ_col α (z₀ (x 1 + t) (x 2)) + (S.ε_K * x 0) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 1) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 1) 1 = x 1 + t := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 1) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 1) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
      have hz_hd : HasDerivAt (fun t : ℝ => z₀ (x 1 + t) (x 2)) (E 1 (x 1) (x 2)) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro μ
        have hat : HasFDerivAt (fun s : ℝ => z₀ s (x 2) μ)
            (ContinuousLinearMap.toSpanSingleton ℝ
              (S.outwardNull4 (σ_u (x 2)) μ + x 1 * S.transverseAccel2 (σ_u (x 2)) μ))
            (x 1 + 0) := by
          rw [add_zero]
          exact (S.hasDerivAt_transverseJet4_coord (σ_u (x 2)) (x 1) μ).hasFDerivAt
        have hlin : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
        have hc := hat.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => z₀ (x 1 + t) (x 2) μ) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_mul, E,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
      have hat_Φ : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) z) (z₀ (x 1 + 0) (x 2)) := by
        rw [add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      have hrhs : HasDerivAt
          (fun t : ℝ => S.Φ_col α (z₀ (x 1 + t) (x 2)) + (S.ε_K * x 0) • basisVec4 0)
          (fderiv ℝ (S.Φ_col α) z (E 1 (x 1) (x 2))) 0 :=
        (hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S.ε_K * x 0) • basisVec4 0)
      rw [heq] at hlhs
      exact hlhs.unique hrhs
    · -- `a = 2`
      have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 2)) =
          fun t : ℝ => S.Φ_col α (z₀ (x 1) (x 2 + t)) + (S.ε_K * x 0) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 2) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 2) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 2) 2 = x 2 + t := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 2) 3 = x 3 := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
      have hσ_t_hd : HasDerivAt (fun t : ℝ => σ_u (x 2 + t))
          (S.horizonMeridionalVec3 (σ_u (x 2))) 0 := by
        have hat : HasFDerivAt σ_u
            (ContinuousLinearMap.toSpanSingleton ℝ (S.horizonMeridionalVec3 (σ_u (x 2))))
            (x 2 + 0) := by
          rw [add_zero]; exact (hσ_hd (x 2) hu).hasFDerivAt
        have hlin : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x 2)
        have hc := hat.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => σ_u (x 2 + t)) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
      have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 (σ_u (x 2)) :=
        (((S.contDiffOn_horizonEmbed4.contDiffAt
          (S.isOpen_sphereShell3.mem_nhds (hσ_ssh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hL_d : DifferentiableAt ℝ S.outwardNull4 (σ_u (x 2)) :=
        (((S.contDiffOn_outwardNull4.contDiffAt
          (S.isOpen_outwardShell3.mem_nhds (hσ_osh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have ha2_d : DifferentiableAt ℝ S.transverseAccel2 (σ_u (x 2)) :=
        (((S.contDiffOn_transverseAccel2.contDiffAt
          (S.isOpen_outwardShell3.mem_nhds (hσ_osh hu))).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hd_emb : HasDerivAt (fun t : ℝ => S.horizonEmbed4 (σ_u (x 2 + t)))
          (fderiv ℝ S.horizonEmbed4 (σ_u (x 2)) (S.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact hemb_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hd_L : HasDerivAt (fun t : ℝ => S.outwardNull4 (σ_u (x 2 + t)))
          (fderiv ℝ S.outwardNull4 (σ_u (x 2)) (S.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S.outwardNull4 (fderiv ℝ S.outwardNull4 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact hL_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.outwardNull4)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hd_a2 : HasDerivAt (fun t : ℝ => S.transverseAccel2 (σ_u (x 2 + t)))
          (fderiv ℝ S.transverseAccel2 (σ_u (x 2)) (S.horizonMeridionalVec3 (σ_u (x 2)))) 0 := by
        have hat : HasFDerivAt S.transverseAccel2 (fderiv ℝ S.transverseAccel2 (σ_u (x 2)))
            (σ_u (x 2 + 0)) := by rw [add_zero]; exact ha2_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.transverseAccel2)
          (f := fun t : ℝ => σ_u (x 2 + t)) hat hσ_t_hd
      have hz_hd : HasDerivAt (fun t : ℝ => z₀ (x 1) (x 2 + t)) (E 2 (x 1) (x 2)) 0 :=
        (hd_emb.add (hd_L.const_smul (x 1))).add (hd_a2.const_smul ((1 / 2 : ℝ) * x 1 ^ 2))
      have hat_Φ : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) z) (z₀ (x 1) (x 2 + 0)) := by
        rw [add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      have hrhs : HasDerivAt
          (fun t : ℝ => S.Φ_col α (z₀ (x 1) (x 2 + t)) + (S.ε_K * x 0) • basisVec4 0)
          (fderiv ℝ (S.Φ_col α) z (E 2 (x 1) (x 2))) 0 :=
        (hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S.ε_K * x 0) • basisVec4 0)
      rw [heq] at hlhs
      exact hlhs.unique hrhs
    · -- `a = 3`
      have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 3)) =
          fun t : ℝ => S.Φ_col t y + (S.ε_K * x 0) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (x + t • basisVec4 3) 0 = x 0 := by simp [basisVec4]
        have hc1 : (x + t • basisVec4 3) 1 = x 1 := by simp [basisVec4]
        have hc2 : (x + t • basisVec4 3) 2 = x 2 := by simp [basisVec4]
        have hc3 : (x + t • basisVec4 3) 3 = x 3 + t := by simp [basisVec4]
        rw [hc0, hc1, hc2, hc3]
        have hang : x 3 + t - S.ε_K * S.Ω_rot * x 0 = t + α := by dsimp only [α]; ring
        rw [hang, S.periodic_collar_flow.flow_add t α z hz]
      have hrhs := (S.hasDerivAt_Φ_col_zero hy).add_const ((S.ε_K * x 0) • basisVec4 0)
      rw [heq] at hlhs
      rw [hlhs.unique hrhs]
      dsimp only [E, y, z]
      exact (S.fderiv_Φ_col_Z_col α hz).symm
  -- Pullback metric `h = pullbackSym2_4 Φ_corot S.g`
  let h : Sym2Field4 := pullbackSym2_4 Φ_corot S.g
  have hh_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h x μ ν) U_corot := by
    intro μ ν
    have hfn : (fun x => h x μ ν) = fun x =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ_corot x m μ * S.g (Φ_corot x) m n * jacobianMat4 Φ_corot x n ν := by
      ext x; exact pullbackSym2_4_apply Φ_corot S.g x μ ν
    rw [hfn]
    have hJ_cd : ∀ m d : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ_corot x m d) U_corot := fun m d =>
      contDiffOn_pderiv4_top d hU_open ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd)
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((hJ_cd m μ).mul ((S.vacuum.smooth m n).comp hΦ_cd hΦ_maps_Ω)).mul (hJ_cd n ν)
  have hh_formula : ∀ {x : Vec4}, x ∈ U_corot → ∀ a b : Fin 4,
      h x a b =
        bilinForm4 (S.g (z₀ (x 1) (x 2))) (E a (x 1) (x 2)) (E b (x 1) (x 2)) := by
    intro x hx a b
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
    let α := x 3 - S.ε_K * S.Ω_rot * x 0
    let z := z₀ (x 1) (x 2)
    have hz : z ∈ Ucol := hx.2
    have hy_Ω : S.Φ_col α z ∈ stationaryCylinder4 S.Ω₃ :=
      S.W_col_sub (S.periodic_collar_flow.flow_maps α z hz)
    dsimp only [h]
    rw [pullbackSym2_4_apply]
    have hrew :
        (∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ_corot x m a * S.g (Φ_corot x) m n * jacobianMat4 Φ_corot x n b) =
        bilinForm4 (S.g (Φ_corot x))
          (fderiv ℝ Φ_corot x (basisVec4 a)) (fderiv ℝ Φ_corot x (basisVec4 b)) := by
      unfold bilinForm4
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [jacobianMat4_eq_fderiv_apply hΦ_d m a, jacobianMat4_eq_fderiv_apply hΦ_d n b]
    rw [hrew]
    have hg_eq : S.g (Φ_corot x) = S.g (S.Φ_col α z) :=
      S.g_stationaryFlow4_eq (S.ε_K * x 0) hy_Ω
    rw [hg_eq, hfd_basis hx a, hfd_basis hx b]
    exact S.Φ_col_isometry α hz (E a (x 1) (x 2)) (E b (x 1) (x 2))
  have hh_indep : ∀ x ∈ U_corot, h x = h ![0, x 1, x 2, 0] := by
    intro x hx
    ext a b
    have hx0 : (![0, x 1, x 2, 0] : Vec4) ∈ U_corot := (hU_cyl x).mp hx
    rw [hh_formula hx a b, hh_formula hx0 a b]
    rfl
  have hh_symm : ∀ x ∈ U_corot, (h x).IsSymm := by
    intro x hx
    ext a b
    rw [Matrix.transpose_apply, hh_formula hx b a, hh_formula hx a b]
    exact bilinForm4_symm (S.vacuum.lorentzian _ (S.W_col_sub hx.2)).symm _ _
  -- Evaluate `h ![0, 0, u, 0] = corotHorizonMat4 (P u)` on `I_u`
  have hh_0 : ∀ u ∈ I_u, h ![0, 0, u, 0] = corotHorizonMat4 (P u) := by
    intro u hu
    have hqu : (![0, 0, u, 0] : Vec4) ∈ U_corot := hq_mem u hu
    have hw_reg : σ_u u ∈ S.regSphere3 := hσ_reg u hu
    have hw_sph : σ_u u ∈ unitSphere3 := hw_reg.1
    have hw_ssh : σ_u u ∈ S.sphereShell3 := hσ_ssh hu
    let p_u := S.horizonEmbed4 (σ_u u)
    have hp_hor : p_u ∈ stationaryCylinder4 S.horizonSection3 :=
      S.horizonEmbed4_maps_horizon hw_sph
    have hgs : (S.g p_u).IsSymm :=
      (S.vacuum.lorentzian _ (S.W_col_sub (S.horizonEmbed4_maps_collar hw_ssh))).symm
    obtain ⟨hV_tang, hV_orth, -, hV_norm⟩ := S.horizonMeridionalVec3_props hw_reg
    have hZ_tang : (∑ i : Fin 3, σ_u u i * S.sphereGen3 (σ_u u) i) = 0 :=
      S.sphereGen3_tangent_unitSphere3 hw_sph
    have hz00 : z₀ 0 u = p_u := S.transverseJet4_zero (σ_u u)
    have hE0 : E 0 0 u = S.orientedGen4 p_u := by dsimp only [E]; rw [hz00]
    have hE1 : E 1 0 u = S.outwardNull4 (σ_u u) := by dsimp only [E]; simp
    have hE2 : E 2 0 u = S.tangEmbedVec4 (σ_u u) (S.horizonMeridionalVec3 (σ_u u)) := by
      dsimp only [E]
      simp only [zero_smul, sq, mul_zero, add_zero]
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth hV_tang]
    have hE3 : E 3 0 u = S.tangEmbedVec4 (σ_u u) (S.sphereGen3 (σ_u u)) := by
      dsimp only [E]
      rw [hz00, S.Z_col_horizonEmbed4 hw_ssh]
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth hZ_tang]
    have h22 : bilinForm4 (S.g p_u) (E 2 0 u) (E 2 0 u) = (P u)⁻¹ := by
      rw [hE2]
      have hb := S.bilinForm3_sphereMetric3 (σ_u u)
        (S.horizonMeridionalVec3 (σ_u u)) (S.horizonMeridionalVec3 (σ_u u))
      rw [hV_tang, zero_mul, zero_add] at hb
      change quadForm3 (S.sphereMetric3 (σ_u u)) (S.horizonMeridionalVec3 (σ_u u)) = _ at hb
      rw [← hb, hV_norm]
    have h32 : bilinForm4 (S.g p_u) (E 3 0 u) (E 2 0 u) = 0 := by
      rw [hE3, hE2]
      have hb := S.bilinForm3_sphereMetric3 (σ_u u)
        (S.sphereGen3 (σ_u u)) (S.horizonMeridionalVec3 (σ_u u))
      rw [hZ_tang, zero_mul, zero_add] at hb
      rw [← hb, hV_orth]
    have h23 : bilinForm4 (S.g p_u) (E 2 0 u) (E 3 0 u) = 0 := by
      rw [bilinForm4_symm hgs, h32]
    have h33 : bilinForm4 (S.g p_u) (E 3 0 u) (E 3 0 u) = P u := by
      rw [hE3]
      have hb := S.bilinForm3_sphereMetric3 (σ_u u)
        (S.sphereGen3 (σ_u u)) (S.sphereGen3 (σ_u u))
      rw [hZ_tang, zero_mul, zero_add] at hb
      exact hb.symm
    ext a b
    have ha0 : (![0, 0, u, 0] : Vec4) 1 = 0 := rfl
    have ha2 : (![0, 0, u, 0] : Vec4) 2 = u := rfl
    rw [hh_formula hqu a b, ha0, ha2, hz00]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotHorizonMat4,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · rw [hE0]; exact S.orientedGen4_null_on_horizon hp_hor
    · rw [hE0, hE1]; exact S.bilinForm4_orientedGen4_outwardNull4 hw_sph
    · rw [hE0, hE2]; exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
    · rw [hE0, hE3]; exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
    · rw [bilinForm4_symm hgs, hE0, hE1]; exact S.bilinForm4_orientedGen4_outwardNull4 hw_sph
    · rw [hE1]; exact S.outwardNull4_null hw_sph
    · rw [hE1, hE2]; exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
    · rw [hE1, hE3]; exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
    · rw [bilinForm4_symm hgs, hE0, hE2]; exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
    · rw [bilinForm4_symm hgs, hE1, hE2]; exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
    · exact h22
    · exact h23
    · rw [bilinForm4_symm hgs, hE0, hE3]; exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
    · rw [bilinForm4_symm hgs, hE1, hE3]; exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
    · exact h32
    · exact h33
  -- Deduce `IsUnit (jacobianMat4 Φ_corot ![0, 0, u, 0]).det` from `det(Jᵀ G J) = det(h q_u)`
  have hJ_unit : ∀ u ∈ I_u, IsUnit (jacobianMat4 Φ_corot ![0, 0, u, 0]).det := by
    intro u hu
    have hdet_h : IsUnit (h ![0, 0, u, 0]).det := by
      rw [hh_0 u hu]
      exact corotHorizonMat4_isUnit_det (ne_of_gt (hP_pos u hu))
    have hdet_eq : (h ![0, 0, u, 0]).det =
        (jacobianMat4 Φ_corot ![0, 0, u, 0]).det *
          (S.g (Φ_corot ![0, 0, u, 0])).det *
          (jacobianMat4 Φ_corot ![0, 0, u, 0]).det := by
      dsimp only [h, pullbackSym2_4]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [isUnit_iff_ne_zero] at hdet_h ⊢
    intro hJ0
    rw [hdet_eq, hJ0, zero_mul, zero_mul] at hdet_h
    exact hdet_h rfl
  -- Verify the transverse `R`-derivative hypotheses `hdR_00`, `hdRR_00`, `hdR_1`, `hdR_02`, `hdR_03`
  have hray_pre : ∀ {u : ℝ}, u ∈ I_u →
      (fun s : ℝ => (![0, s, u, 0] : Vec4)) ⁻¹' U_corot ∈ nhds (0 : ℝ) := by
    intro u hu
    have hrc : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      apply continuous_pi; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact hrc.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (hq_mem u hu))
  have hdR_00 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 0) ![0, 0, u, 0] = 0 := by
    intro u hu
    have hqu := hq_mem u hu
    have hw_sph : σ_u u ∈ unitSphere3 := (hσ_reg u hu).1
    have hd_y : DifferentiableAt ℝ (fun y => h y 0 0) ![0, 0, u, 0] :=
      ((((hh_cd 0 0).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
        one_ne_zero)
    rw [pderiv4_one_eq_deriv hd_y]
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 0) =ᶠ[nhds 0]
        fun s : ℝ => killingNorm4 S.orientedGen4 S.g (S.transverseJet4 (σ_u u) s) := by
      filter_upwards [hray_pre hu] with s hs
      rw [hh_formula hs 0 0]
      rfl
    rw [hev.deriv_eq]
    have hp_col : S.horizonEmbed4 (σ_u u) ∈ Ucol := S.horizonEmbed4_maps_collar (hσ_ssh hu)
    have hkn_d : DifferentiableAt ℝ (killingNorm4 S.orientedGen4 S.g)
        (S.transverseJet4 (σ_u u) 0) := by
      rw [S.transverseJet4_zero]
      exact (((S.contDiffOn_killingNorm_orientedGen4.contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
    have hc := hasDerivAt_comp_vec4_curve hkn_d
      (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord (σ_u u) 0 ν)
    rw [hc.deriv, S.transverseJet4_zero]
    simp_rw [S.pderiv4_killingNorm_orientedGen4_horizon hw_sph, mul_zero, Finset.sum_const_zero]
  have hdRR_00 : ∀ u ∈ I_u,
      pderiv4 1 (pderiv4 1 (fun y => h y 0 0)) ![0, 0, u, 0] = -2 * A u := by
    intro u hu
    have hqu := hq_mem u hu
    have hw_sph : σ_u u ∈ unitSphere3 := (hσ_reg u hu).1
    rw [pderiv4_one_one_eq_deriv2 hU_open ((hh_cd 0 0).of_le (by simp)) hqu]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hray_pre hu)
    have hev1 : deriv (fun s : ℝ => h ![0, s, u, 0] 0 0) =ᶠ[nhds 0]
        deriv (fun s : ℝ => killingNorm4 S.orientedGen4 S.g (S.transverseJet4 (σ_u u) s)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
      have htU : (![0, t, u, 0] : Vec4) ∈ U_corot := hr_sub (Metric.mem_ball.mp ht)
      rw [hh_formula htU 0 0]; rfl
    rw [hev1.deriv_eq]
    have hjet_cd : ContDiff ℝ (⊤ : ℕ∞) (S.transverseJet4 (σ_u u)) := by
      unfold transverseJet4
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
        ((contDiff_const.mul (contDiff_id.pow 2)).smul contDiff_const)
    exact S.second_deriv_killingNorm_orientedGen4_along_curve hw_sph zero_lt_one
      (hjet_cd.contDiffOn.of_le (by simp))
      (S.transverseJet4_zero (σ_u u))
      (fun μ => by simpa using S.deriv_transverseJet4_coord (σ_u u) 0 μ)
  have hdR_1 : ∀ u ∈ I_u, ∀ μ : Fin 4, pderiv4 1 (fun y => h y 1 μ) ![0, 0, u, 0] = 0 := by
    intro u hu
    let q_u : Vec4 := ![0, 0, u, 0]
    have hqu := hq_mem u hu
    have hG_qu : IsUnit (S.g (Φ_corot q_u)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ (hΦ_maps_Ω hqu)).det_neg)
    -- `Φ_corot ![0, s, u, 0] = S.transverseJet4 (σ_u u) s` for `![0, s, u, 0] ∈ U_corot`
    have hΦ_ray : ∀ {s : ℝ}, (![0, s, u, 0] : Vec4) ∈ U_corot →
        Φ_corot ![0, s, u, 0] = S.transverseJet4 (σ_u u) s := by
      intro s hs
      rw [hΦ_eq_add]
      have hc0 : (![0, s, u, 0] : Vec4) 0 = 0 := rfl
      have hc1 : (![0, s, u, 0] : Vec4) 1 = s := rfl
      have hc2 : (![0, s, u, 0] : Vec4) 2 = u := rfl
      have hc3 : (![0, s, u, 0] : Vec4) 3 = 0 := rfl
      rw [hc0, hc1, hc2, hc3]
      have hz_mem : z₀ s u ∈ Ucol := hs.2
      simp only [mul_zero, sub_zero, zero_smul, add_zero]
      exact S.periodic_collar_flow.flow_zero _ hz_mem
    have hgam11 : ∀ c : Fin 4, christoffel4 h q_u c 1 1 = 0 := by
      intro c
      have h2_le : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact WithTop.coe_le_coe.mpr le_top
      have h1_le : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact WithTop.coe_le_coe.mpr le_top
      rw [show christoffel4 h q_u c 1 1 =
          christoffel4 (pullbackSym2_4 Φ_corot S.g) q_u c 1 1 from rfl,
        christoffel4_pullback_on hU_open S.vacuum.open_domain hΦ_maps_Ω
          (hΦ_cd.of_le h2_le)
          (fun p q => (S.vacuum.smooth p q).of_le h1_le)
          (fun z hz => (S.vacuum.lorentzian z hz).symm)
          hqu (hJ_unit u hu) hG_qu c 1 1]
      have hbr0 : ∀ k : Fin 4,
          (∑ p : Fin 4, ∑ q : Fin 4,
            christoffel4 S.g (Φ_corot q_u) k p q *
              jacobianMat4 Φ_corot q_u p 1 * jacobianMat4 Φ_corot q_u q 1) +
          pderiv4 1 (pderiv4 1 (fun z => Φ_corot z k)) q_u = 0 := by
        intro k
        have hΦk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ_corot z k) U_corot :=
          (coordCLM4 k).contDiff.comp_contDiffOn hΦ_cd
        have hJ1 : ∀ p : Fin 4,
            jacobianMat4 Φ_corot q_u p 1 =
              deriv (fun s : ℝ => S.transverseJet4 (σ_u u) s p) 0 := by
          intro p
          have hΦp_d : DifferentiableAt ℝ (fun z => Φ_corot z p) q_u :=
            (((((coordCLM4 p).contDiff.comp_contDiffOn hΦ_cd).contDiffAt
              (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt one_ne_zero)
          unfold jacobianMat4
          simp only [Matrix.of_apply]
          rw [pderiv4_one_eq_deriv hΦp_d]
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [hray_pre hu] with s hs
          exact congr_fun (hΦ_ray hs) p
        have hdd1 :
            pderiv4 1 (pderiv4 1 (fun z => Φ_corot z k)) q_u =
              deriv (deriv (fun s : ℝ => S.transverseJet4 (σ_u u) s k)) 0 := by
          rw [pderiv4_one_one_eq_deriv2 hU_open (hΦk_cd.of_le h2_le) hqu]
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hray_pre hu)
          have hev1 : deriv (fun s : ℝ => Φ_corot ![0, s, u, 0] k) =ᶠ[nhds 0]
              deriv (fun s : ℝ => S.transverseJet4 (σ_u u) s k) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with s hs
            refine Filter.EventuallyEq.deriv_eq ?_
            filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
            exact congr_fun (hΦ_ray (hr_sub (Metric.mem_ball.mp ht))) k
          exact hev1.deriv_eq
        have hΦ_qu : Φ_corot q_u = S.transverseJet4 (σ_u u) 0 := hΦ_ray hqu
        simp_rw [hJ1, hdd1, hΦ_qu]
        have hga := congr_fun (S.geodesicAccel4_transverseJet4_zero (σ_u u)) k
        unfold geodesicAccel4 at hga
        simp only [Pi.zero_apply] at hga
        linarith
      exact Finset.sum_eq_zero fun k _ => by rw [hbr0 k, mul_zero]
    -- Invert `(h q_u)⁻¹` in `christoffel4 h q_u c 1 1 = 0`
    have hh_unit : IsUnit (h q_u).det := by
      rw [hh_0 u hu]; exact corotHorizonMat4_isUnit_det (ne_of_gt (hP_pos u hu))
    have hbr_zero : ∀ μ : Fin 4,
        2 * pderiv4 1 (fun y => h y 1 μ) q_u - pderiv4 μ (fun y => h y 1 1) q_u = 0 := by
      intro μ
      have hsum0 : ∑ c : Fin 4, h q_u μ c * christoffel4 h q_u c 1 1 = 0 := by
        simp_rw [hgam11, mul_zero, Finset.sum_const_zero]
      unfold christoffel4 at hsum0
      have hcollapse :
          (∑ c : Fin 4, h q_u μ c * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (h q_u)⁻¹ c ρ *
            (pderiv4 1 (fun y => h y 1 ρ) q_u + pderiv4 1 (fun y => h y 1 ρ) q_u -
              pderiv4 ρ (fun y => h y 1 1) q_u))) =
          (1 / 2 : ℝ) * (2 * pderiv4 1 (fun y => h y 1 μ) q_u -
            pderiv4 μ (fun y => h y 1 1) q_u) := by
        have hmul_inv := Matrix.mul_nonsing_inv (h q_u) hh_unit
        have hentry : ∀ ρ : Fin 4,
            (∑ c : Fin 4, h q_u μ c * (h q_u)⁻¹ c ρ) = if μ = ρ then 1 else 0 := by
          intro ρ
          have := congr_fun (congr_fun hmul_inv μ) ρ
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        calc
          (∑ c : Fin 4, h q_u μ c * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (h q_u)⁻¹ c ρ *
              (pderiv4 1 (fun y => h y 1 ρ) q_u + pderiv4 1 (fun y => h y 1 ρ) q_u -
                pderiv4 ρ (fun y => h y 1 1) q_u)))
            = (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ c : Fin 4, h q_u μ c * (h q_u)⁻¹ c ρ) *
                (2 * pderiv4 1 (fun y => h y 1 ρ) q_u - pderiv4 ρ (fun y => h y 1 1) q_u) := by
                  simp only [Fin.sum_univ_four]; ring
          _ = (1 / 2 : ℝ) * (2 * pderiv4 1 (fun y => h y 1 μ) q_u -
                pderiv4 μ (fun y => h y 1 1) q_u) := by
                  simp_rw [hentry]; simp
      rw [hcollapse] at hsum0
      linarith
    intro μ
    fin_cases μ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hp0 : pderiv4 0 (fun y => h y 1 1) q_u = 0 := by
        apply pderiv4_eq_zero_of_indep
          ((((hh_cd 1 1).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
            one_ne_zero)
        intro t
        have hmem : q_u + t • basisVec4 0 ∈ U_corot := by
          rw [hU_cyl]; simpa [q_u, basisVec4] using hqu
        rw [hh_indep _ hmem, hh_indep _ hqu]
        simp [q_u, basisVec4]
      have hb := hbr_zero 0; rw [hp0] at hb; linarith
    · have hb := hbr_zero 1; linarith
    · have hp2 : pderiv4 2 (fun y => h y 1 1) q_u = 0 := by
        rw [pderiv4_two_eq_deriv
          ((((hh_cd 1 1).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
            one_ne_zero)]
        have hev : (fun s : ℝ => h ![0, 0, s, 0] 1 1) =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [hI_u.mem_nhds hu] with s hs
          rw [hh_0 s hs]; rfl
        rw [hev.deriv_eq, deriv_const]
      have hb := hbr_zero 2; rw [hp2] at hb; linarith
    · have hp3 : pderiv4 3 (fun y => h y 1 1) q_u = 0 := by
        apply pderiv4_eq_zero_of_indep
          ((((hh_cd 1 1).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
            one_ne_zero)
        intro t
        have hmem : q_u + t • basisVec4 3 ∈ U_corot := by
          rw [hU_cyl]; simpa [q_u, basisVec4] using hqu
        rw [hh_indep _ hmem, hh_indep _ hqu]
        simp [q_u, basisVec4]
      have hb := hbr_zero 3; rw [hp3] at hb; linarith
  have hdR_02 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 2) ![0, 0, u, 0] = B_u u := by
    intro u hu
    have hqu := hq_mem u hu
    let w := σ_u u
    let p_u := S.horizonEmbed4 w
    let L_u := S.outwardNull4 w
    let V_u := S.horizonMeridionalVec3 w
    have hp_col : p_u ∈ Ucol := S.horizonEmbed4_maps_collar (hσ_ssh hu)
    rw [pderiv4_one_eq_deriv
      ((((hh_cd 0 2).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
        one_ne_zero)]
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 2) =ᶠ[nhds 0]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S.g S.orientedGen4 (S.transverseJet4 w s) μ * E 2 s u μ := by
      filter_upwards [hray_pre hu] with s hs
      rw [hh_formula hs 0 2]
      unfold covectorLower4 bilinForm4
      have hgs := (S.vacuum.lorentzian _ (S.W_col_sub hs.2)).symm
      have hsym : ∀ a b : Fin 4, S.g (z₀ s u) a b = S.g (z₀ s u) b a := fun a b => by
        have := congr_fun (congr_fun hgs b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hc1 : (![0, s, u, 0] : Vec4) 1 = s := rfl
      have hc2 : (![0, s, u, 0] : Vec4) 2 = u := rfl
      rw [hc1, hc2, hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S.g S.orientedGen4 (S.transverseJet4 w s) μ * E 2 s u μ)
          ((∑ ν : Fin 4, L_u ν *
              pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) p_u) *
            fderiv ℝ S.horizonEmbed4 w V_u μ +
           covectorLower4 S.g S.orientedGen4 p_u μ *
            fderiv ℝ S.outwardNull4 w V_u μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S.g S.orientedGen4 x μ)
          (S.transverseJet4 w 0) := by
        rw [S.transverseJet4_zero]
        exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord w 0 ν)
      rw [S.transverseJet4_zero] at hc1
      have hsq0 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 *
          fderiv ℝ S.transverseAccel2 w V_u μ) 0 0 := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          have heq : (fun s : ℝ => s ^ 2) = fun s : ℝ => s * s := by ext s; ring
          rw [heq]; simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))
        simpa using (hsq.const_mul (1 / 2 : ℝ)).mul_const (fderiv ℝ S.transverseAccel2 w V_u μ)
      have hc2 : HasDerivAt (fun s : ℝ => E 2 s u μ) (fderiv ℝ S.outwardNull4 w V_u μ) 0 := by
        dsimp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : HasDerivAt
            (fun s : ℝ => fderiv ℝ S.horizonEmbed4 w V_u μ + s * fderiv ℝ S.outwardNull4 w V_u μ)
            (fderiv ℝ S.outwardNull4 w V_u μ) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
            (fderiv ℝ S.outwardNull4 w V_u μ)).const_add (fderiv ℝ S.horizonEmbed4 w V_u μ)
        simpa only [add_zero] using h1.fun_add hsq0
      have hm := hc1.fun_mul hc2
      have hE20 : E 2 0 u μ = fderiv ℝ S.horizonEmbed4 w V_u μ := by
        dsimp only [E, w, V_u]; simp
      rw [S.transverseJet4_zero, hE20] at hm
      exact hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    rw [hs.deriv, Finset.sum_add_distrib]
    rfl
  have hdR_03 : ∀ u ∈ I_u, pderiv4 1 (fun y => h y 0 3) ![0, 0, u, 0] = B_φ u := by
    intro u hu
    have hqu := hq_mem u hu
    let w := σ_u u
    have hw_sph : w ∈ unitSphere3 := (hσ_reg u hu).1
    have hw_ssh : w ∈ S.sphereShell3 := hσ_ssh hu
    let p_u := S.horizonEmbed4 w
    let L_u := S.outwardNull4 w
    have hp_col : p_u ∈ Ucol := S.horizonEmbed4_maps_collar hw_ssh
    rw [pderiv4_one_eq_deriv
      ((((hh_cd 0 3).contDiffAt (hU_open.mem_nhds hqu)).of_le (by simp)).differentiableAt
        one_ne_zero)]
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 3) =ᶠ[nhds 0]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S.g S.orientedGen4 (S.transverseJet4 w s) μ *
            S.Z_col (S.transverseJet4 w s) μ := by
      filter_upwards [hray_pre hu] with s hs
      rw [hh_formula hs 0 3]
      unfold covectorLower4 bilinForm4
      have hgs := (S.vacuum.lorentzian _ (S.W_col_sub hs.2)).symm
      have hsym : ∀ a b : Fin 4, S.g (z₀ s u) a b = S.g (z₀ s u) b a := fun a b => by
        have := congr_fun (congr_fun hgs b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hc1 : (![0, s, u, 0] : Vec4) 1 = s := rfl
      have hc2 : (![0, s, u, 0] : Vec4) 2 = u := rfl
      rw [hc1, hc2, hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hZ_d : DifferentiableAt ℝ S.Z_col p_u :=
      ((((contDiffOn_pi.mpr S.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
    have hjet_hd : HasDerivAt (S.transverseJet4 w) L_u 0 :=
      hasDerivAt_vec4_of_coords fun ν => by simpa using S.hasDerivAt_transverseJet4_coord w 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S.Z_col (S.transverseJet4 w s))
        (fderiv ℝ S.outwardNull4 w (S.sphereGen3 w)) 0 := by
      have hat : HasFDerivAt S.Z_col (fderiv ℝ S.Z_col p_u) (S.transverseJet4 w 0) := by
        rw [S.transverseJet4_zero]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S.fderiv_Z_col_outwardNull4 hw_sph] at hc
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S.g S.orientedGen4 (S.transverseJet4 w s) μ *
            S.Z_col (S.transverseJet4 w s) μ)
          ((∑ ν : Fin 4, L_u ν *
              pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) p_u) *
            fderiv ℝ S.horizonEmbed4 w (S.sphereGen3 w) μ +
           covectorLower4 S.g S.orientedGen4 p_u μ *
            fderiv ℝ S.outwardNull4 w (S.sphereGen3 w) μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S.g S.orientedGen4 x μ)
          (S.transverseJet4 w 0) := by
        rw [S.transverseJet4_zero]
        exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord w 0 ν)
      rw [S.transverseJet4_zero] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => S.Z_col (S.transverseJet4 w s) μ)
          (fderiv ℝ S.outwardNull4 w (S.sphereGen3 w) μ) 0 :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
      have hm := hc1.fun_mul hc2
      rw [S.transverseJet4_zero] at hm
      have hZp : S.Z_col p_u μ = fderiv ℝ S.horizonEmbed4 w (S.sphereGen3 w) μ :=
        congr_fun (S.Z_col_horizonEmbed4 hw_ssh) μ
      rwa [hZp] at hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    rw [hs.deriv, Finset.sum_add_distrib]
    rfl
  -- Combine `ricci4_pullback_on` (`Ric(g) = 0`) with `ricci4_corot_horizon_jet`!
  have hric_zero : ∀ u ∈ I_u, ∀ i j : Fin 4, ricci4 h ![0, 0, u, 0] i j = 0 := by
    intro u hu i j
    have hqu := hq_mem u hu
    have hG_qu : IsUnit (S.g (Φ_corot ![0, 0, u, 0])).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ (hΦ_maps_Ω hqu)).det_neg)
    have h3_le : (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact WithTop.coe_le_coe.mpr le_top
    have h2_le : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact WithTop.coe_le_coe.mpr le_top
    dsimp only [h]
    rw [ricci4_pullback_on hU_open S.vacuum.open_domain hΦ_maps_Ω
      (hΦ_cd.of_le h3_le)
      (fun p q => (S.vacuum.smooth p q).of_le h2_le)
      (fun z hz => (S.vacuum.lorentzian z hz).symm)
      hqu (hJ_unit u hu) hG_qu i j]
    simp_rw [S.vacuum.ricci_zero _ (hΦ_maps_Ω hqu), zero_mul, Finset.sum_const_zero]
  have hjet := fun {u : ℝ} (hu : u ∈ I_u) =>
    ricci4_corot_horizon_jet hU_open hU_cyl hI_u hh_cd hh_symm hh_indep
      hP_cd hBu_cd hBφ_cd hP_pos hq_mem hh_0 hdR_00 hdR_1 hdR_02 hdR_03 hdRR_00 hu
  refine ⟨hP_cd, hBu_cd, hBφ_cd, hP_pos, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h23 := (hjet hu).1
    rw [hric_zero u hu 2 3] at h23
    have h2P_ne : 2 * P u ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hP_pos u hu))
    have h0 := (div_eq_zero_iff.mp h23.symm).resolve_right h2P_ne
    linarith
  · intro u hu
    have h22 := (hjet hu).2.1
    rw [hric_zero u hu 2 2] at h22
    have h2P_ne : 2 * P u ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hP_pos u hu))
    have h0 := (div_eq_zero_iff.mp h22.symm).resolve_right h2P_ne
    linarith
  · intro u hu
    have h33 := (hjet hu).2.2.1
    rw [hric_zero u hu 3 3] at h33
    have h0 := (div_eq_zero_iff.mp h33.symm).resolve_right two_ne_zero
    linarith
  · intro u hu
    have h01 := (hjet hu).2.2.2
    rw [hric_zero u hu 0 1] at h01
    have h2P_ne : 2 * P u ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hP_pos u hu))
    have h0 := (div_eq_zero_iff.mp h01.symm).resolve_right h2P_ne
    linarith

/-! ### 3. Canonically normalized local NHEK polynomial chart & clopen gluing on `regSphere3` -/

/-- Canonically normalized (`a₀² + a₁² + a₂² = 1`) polynomial 7-tuple `p = ![a₀, a₁, a₂, b₀, b₁, b₂, c]`
describing `(P_H, B_u, B_φ)` as rational functions of the moment map `U_H` on `V_open ∩ unitSphere3`. -/
def IsNormalizedNHEKChart (S : RotatingDegenerateVacuumExterior4)
    (U_H : Vec3 → ℝ) (V_open : Set Vec3) (p : Fin 7 → ℝ) : Prop :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 ∧
  4 * p 0 * p 2 - p 1 ^ 2 = p 6 ^ 2 ∧
  2 * p 0 * p 5 + 2 * p 2 * p 3 - p 1 * p 4 = 0 ∧
  ∀ w ∈ V_open ∩ unitSphere3,
    w ∈ S.regSphere3 ∧
    0 < p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2 ∧
    S.horizonOrbitNormSq3 w =
      (p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) ∧
    S.horizonTwistMeridional3 w =
      -(p 1 + 2 * p 2 * U_H w) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) ∧
    S.horizonTwistAxial3 w =
      p 6 * S.horizonOrbitNormSq3 w / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2)

lemma exists_normalizedNHEKChart (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)))
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w)
    {w₀ : Vec3} (hw₀ : w₀ ∈ S.regSphere3) :
    ∃ (V_open : Set Vec3) (p : Fin 7 → ℝ),
      IsOpen V_open ∧ w₀ ∈ V_open ∧ IsNormalizedNHEKChart S U_H V_open p := by
  obtain ⟨δ, σ_u, V_open, hδ_pos, hV_open, hw₀_V, hσ_cd, -, hσ_props, hV_props⟩ :=
    S.exists_local_meridional_flowbox hU_cd hU_hd hU_flow hw₀
  let u₀ := U_H w₀
  let P : ℝ → ℝ := fun u => S.horizonOrbitNormSq3 (σ_u u)
  let B_u : ℝ → ℝ := fun u => S.horizonTwistMeridional3 (σ_u u)
  let B_φ : ℝ → ℝ := fun u => S.horizonTwistAxial3 (σ_u u)
  obtain ⟨hP_cd, hBu_cd, hBφ_cd, hP_pos, h_uφ, h_uu, h_φφ, -⟩ :=
    S.corot_pullback_horizon_odes (isOpen_Ioo (a := u₀ - δ) (b := u₀ + δ)) hσ_cd
      (fun u hu => (hσ_props u hu).1) (fun u hu => (hσ_props u hu).2.2)
  change ContDiffOn ℝ (⊤ : ℕ∞) P _ at hP_cd
  change ContDiffOn ℝ (⊤ : ℕ∞) B_u _ at hBu_cd
  change ContDiffOn ℝ (⊤ : ℕ∞) B_φ _ at hBφ_cd
  obtain ⟨hdisc, hapolar, hode⟩ :=
    kunduri_lucietti_local_ode hδ_pos hP_cd hBu_cd hBφ_cd hP_pos h_uφ h_uu h_φφ
  let g₁ : ℝ := -B_u u₀
  let g₂ : ℝ := B_u u₀ ^ 2 - deriv B_u u₀
  let q₀ : ℝ := P u₀
  let q₁ : ℝ := deriv P u₀ - B_u u₀ * P u₀
  let q₂ : ℝ := deriv (deriv P) u₀ - 2 * B_u u₀ * deriv P u₀ +
    (B_u u₀ ^ 2 - deriv B_u u₀) * P u₀
  let c₀ : ℝ := B_φ u₀ / P u₀
  let a₀ : ℝ := 1 - g₁ * u₀ + (1 / 2 : ℝ) * g₂ * u₀ ^ 2
  let a₁ : ℝ := g₁ - g₂ * u₀
  let a₂ : ℝ := (1 / 2 : ℝ) * g₂
  let b₀ : ℝ := q₀ - q₁ * u₀ + (1 / 2 : ℝ) * q₂ * u₀ ^ 2
  let b₁ : ℝ := q₁ - q₂ * u₀
  let b₂ : ℝ := (1 / 2 : ℝ) * q₂
  have hnorm_sq_pos : 0 < a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
    by_contra hle
    push Not at hle
    have ha0 : a₀ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂]
    have ha1 : a₁ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂]
    have ha2 : a₂ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁, sq_nonneg a₂]
    have h1 : a₀ + a₁ * u₀ + a₂ * u₀ ^ 2 = 1 := by dsimp only [a₀, a₁, a₂]; ring
    rw [ha0, ha1, ha2] at h1
    norm_num at h1
  let N : ℝ := Real.sqrt (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2)
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hnorm_sq_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hN_sq : N ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (le_of_lt hnorm_sq_pos)
  let p : Fin 7 → ℝ := ![a₀ / N, a₁ / N, a₂ / N, b₀ / N, b₁ / N, b₂ / N, c₀ / N]
  have hp0 : p 0 = a₀ / N := rfl
  have hp1 : p 1 = a₁ / N := rfl
  have hp2 : p 2 = a₂ / N := rfl
  have hp3 : p 3 = b₀ / N := rfl
  have hp4 : p 4 = b₁ / N := rfl
  have hp5 : p 5 = b₂ / N := rfl
  have hp6 : p 6 = c₀ / N := rfl
  refine ⟨V_open, p, hV_open, hw₀_V, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1, hp2]
    field_simp [hN_ne]
    linarith [hN_sq]
  · rw [hp0, hp1, hp2, hp6]
    have hd_raw : 4 * a₀ * a₂ - a₁ ^ 2 = c₀ ^ 2 := by
      dsimp only [a₀, a₁, a₂]; linear_combination hdisc
    field_simp [hN_ne]
    linarith [hd_raw]
  · rw [hp0, hp1, hp2, hp3, hp4, hp5]
    have ha_raw : 2 * a₀ * b₂ + 2 * a₂ * b₀ - a₁ * b₁ = 0 := by
      dsimp only [a₀, a₁, a₂, b₀, b₁, b₂]; linear_combination hapolar
    field_simp [hN_ne]
    linarith [ha_raw]
  · intro w hw
    obtain ⟨hw_reg, hu_I', ⟨β, hw_eq⟩⟩ := hV_props w hw
    let u := U_H w
    have hu_I : u ∈ Set.Ioo (u₀ - δ) (u₀ + δ) :=
      ⟨by linarith [hu_I'.1], by linarith [hu_I'.2]⟩
    have hσu_reg : σ_u u ∈ S.regSphere3 := (hσ_props u hu_I).1
    obtain ⟨hG_pos, hQ_eq, hG'_eq, hBφ_eq⟩ := hode u hu_I'
    dsimp only [] at hG_pos hQ_eq hG'_eq hBφ_eq
    have hG_poly_eq : 1 + g₁ * (u - u₀) + (1 / 2 : ℝ) * g₂ * (u - u₀) ^ 2 =
        a₀ + a₁ * u + a₂ * u ^ 2 := by
      dsimp only [a₀, a₁, a₂]; ring
    have hQ_poly_eq : q₀ + q₁ * (u - u₀) + (1 / 2 : ℝ) * q₂ * (u - u₀) ^ 2 =
        b₀ + b₁ * u + b₂ * u ^ 2 := by
      dsimp only [b₀, b₁, b₂]; ring
    have hG'_poly_eq : deriv (fun s : ℝ =>
        1 + g₁ * (s - u₀) + (1 / 2 : ℝ) * g₂ * (s - u₀) ^ 2) u = a₁ + 2 * a₂ * u := by
      have hsub : HasDerivAt (fun s : ℝ => s - u₀) 1 u := (hasDerivAt_id' u).sub_const u₀
      have hsq : HasDerivAt (fun s : ℝ => (s - u₀) ^ 2) (2 * (u - u₀)) u := by
        have heq : (fun s : ℝ => (s - u₀) ^ 2) = fun s : ℝ => (s - u₀) * (s - u₀) := by ext s; ring
        rw [heq]; convert hsub.fun_mul hsub using 1; ring
      have hd := ((hsub.const_mul g₁).const_add 1).fun_add
        (hsq.const_mul ((1 / 2 : ℝ) * g₂))
      rw [hd.deriv]; dsimp only [a₁, a₂]; ring
    rw [hG_poly_eq] at hG_pos hQ_eq hG'_eq hBφ_eq
    rw [hQ_poly_eq] at hQ_eq
    rw [hG'_poly_eq] at hG'_eq
    have hP_w : S.horizonOrbitNormSq3 w = P u := by
      calc
        S.horizonOrbitNormSq3 w = S.horizonOrbitNormSq3 (S.sphereFlow3 β (σ_u u)) := by
          dsimp only [u]; rw [← hw_eq]
        _ = P u := S.horizonOrbitNormSq3_flow_invariant β hσu_reg.1
    have hBu_w : S.horizonTwistMeridional3 w = B_u u := by
      calc
        S.horizonTwistMeridional3 w = S.horizonTwistMeridional3 (S.sphereFlow3 β (σ_u u)) := by
          dsimp only [u]; rw [← hw_eq]
        _ = B_u u := S.horizonTwistMeridional3_flow_invariant β hσu_reg
    have hBφ_w : S.horizonTwistAxial3 w = B_φ u := by
      calc
        S.horizonTwistAxial3 w = S.horizonTwistAxial3 (S.sphereFlow3 β (σ_u u)) := by
          dsimp only [u]; rw [← hw_eq]
        _ = B_φ u := S.horizonTwistAxial3_flow_invariant β hσu_reg.1
    have hGn_eq : p 0 + p 1 * u + p 2 * u ^ 2 = (a₀ + a₁ * u + a₂ * u ^ 2) / N := by
      rw [hp0, hp1, hp2]; ring
    have hQn_eq : p 3 + p 4 * u + p 5 * u ^ 2 = (b₀ + b₁ * u + b₂ * u ^ 2) / N := by
      rw [hp3, hp4, hp5]; ring
    have hG_ne : a₀ + a₁ * u + a₂ * u ^ 2 ≠ 0 := ne_of_gt hG_pos
    refine ⟨hw_reg, ?_, ?_, ?_, ?_⟩
    · change 0 < p 0 + p 1 * u + p 2 * u ^ 2
      rw [hGn_eq]; exact div_pos hG_pos hN_pos
    · change S.horizonOrbitNormSq3 w =
        (p 3 + p 4 * u + p 5 * u ^ 2) / (p 0 + p 1 * u + p 2 * u ^ 2)
      rw [hP_w, hQn_eq, hGn_eq, div_div_div_cancel_right₀ hN_ne]
      apply eq_div_of_mul_eq hG_ne
      linarith [hQ_eq]
    · change S.horizonTwistMeridional3 w =
        -(p 1 + 2 * p 2 * u) / (p 0 + p 1 * u + p 2 * u ^ 2)
      have hnum_eq : -(p 1 + 2 * p 2 * u) = -(a₁ + 2 * a₂ * u) / N := by
        rw [hp1, hp2]; ring
      rw [hBu_w, hnum_eq, hGn_eq, div_div_div_cancel_right₀ hN_ne]
      apply eq_div_of_mul_eq hG_ne
      linarith [hG'_eq]
    · change S.horizonTwistAxial3 w =
        p 6 * S.horizonOrbitNormSq3 w / (p 0 + p 1 * u + p 2 * u ^ 2)
      have hPu0_ne : P u₀ ≠ 0 := ne_of_gt (hP_pos u₀ ⟨by linarith, by linarith⟩)
      rw [hBφ_w, hP_w, hp6, hGn_eq, hBφ_eq]
      dsimp only [c₀]
      field_simp [hN_ne, hG_ne, hPu0_ne]

lemma normalizedNHEKChart_eq_of_overlap (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    {V₁ V₂ : Set Vec3} {p₁ p₂ : Fin 7 → ℝ}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hc₁ : S.IsNormalizedNHEKChart U_H V₁ p₁)
    (hc₂ : S.IsNormalizedNHEKChart U_H V₂ p₂)
    {w₀ : Vec3} (hw₀ : w₀ ∈ (V₁ ∩ V₂) ∩ unitSphere3) :
    p₁ = p₂ := by
  have hw₀_V₁ : w₀ ∈ V₁ ∩ unitSphere3 := ⟨hw₀.1.1, hw₀.2⟩
  have hw₀_reg : w₀ ∈ S.regSphere3 := (hc₁.2.2.2 w₀ hw₀_V₁).1
  obtain ⟨hV_tang, -, hV_mom, -⟩ := S.horizonMeridionalVec3_props hw₀_reg
  let V_u0 := S.horizonMeridionalVec3 w₀
  let γ : ℝ → Vec3 := unitSphere3Curve w₀ V_u0
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ := by
    unfold γ unitSphere3Curve
    have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + t ^ 2 * euclidNormSq3 V_u0) :=
      contDiff_const.add ((contDiff_id.pow 2).mul contDiff_const)
    have hrad_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 * euclidNormSq3 V_u0 := fun t => by
      have : 0 ≤ t ^ 2 * euclidNormSq3 V_u0 :=
        mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      linarith
    exact ((hrad.sqrt fun t => ne_of_gt (hrad_pos t)).inv
      fun t => ne_of_gt (Real.sqrt_pos.mpr (hrad_pos t))).smul
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ_0 : γ 0 = w₀ := unitSphere3Curve_zero w₀ V_u0
  have hγ_sph : ∀ t : ℝ, γ t ∈ unitSphere3 := fun t => unitSphere3Curve_mem hw₀_reg.1 hV_tang t
  have hγ_ext : ∀ t : ℝ, γ t ∈ exteriorBall3 (1 / 2 : ℝ) := by
    intro t
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (γ t)
    have h1 : euclidNormSq3 (γ t) = 1 := hγ_sph t
    rw [h1]; norm_num
  have hpre : γ ⁻¹' (V₁ ∩ V₂) ∈ nhds (0 : ℝ) := by
    apply hγ_cd.continuous.continuousAt.preimage_mem_nhds
    rw [hγ_0]; exact (hV₁.inter hV₂).mem_nhds hw₀.1
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpre
  have hI_mem : ∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ (V₁ ∩ V₂) ∩ unitSphere3 := by
    intro t ht
    have hball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ht
    exact ⟨hε_sub hball, hγ_sph t⟩
  let f : ℝ → ℝ := fun t => U_H (γ t)
  have hf_hd : ∀ t : ℝ, HasDerivAt f (S.horizonMomentOneForm3 (γ t) (deriv γ t)) t := by
    intro t
    have hγ_t : HasDerivAt γ (deriv γ t) t := by
      apply hasDerivAt_vec3_of_coords
      intro i
      have hi_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s => γ s i) :=
        (coordCLM3 i).contDiff.comp hγ_cd
      have hi_hd : HasDerivAt (fun s => γ s i) (deriv (fun s => γ s i) t) t :=
        ((hi_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
      have hγ_d : DifferentiableAt ℝ γ t :=
        (hγ_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
      have hci := ((coordCLM3 i).hasFDerivAt.comp t hγ_d.hasFDerivAt).hasDerivAt
      change HasDerivAt (fun s => γ s i) (deriv γ t i) t at hci
      exact hci
    exact (hU_hd (γ t) (hγ_ext t)).comp_hasDerivAt t hγ_t
  have hf_hd0 : HasDerivAt f 1 0 := by
    have hw₀_ext : w₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by rw [← hγ_0]; exact hγ_ext 0
    have hat : HasFDerivAt U_H (S.horizonMomentOneForm3 w₀) (γ 0) := by
      rw [hγ_0]; exact hU_hd w₀ hw₀_ext
    have hc := hat.comp_hasDerivAt 0 (hasDerivAt_unitSphere3Curve w₀ V_u0)
    rwa [hV_mom] at hc
  let G₁ : ℝ → ℝ := fun u => p₁ 0 + p₁ 1 * u + p₁ 2 * u ^ 2
  let G₂ : ℝ → ℝ := fun u => p₂ 0 + p₂ 1 * u + p₂ 2 * u ^ 2
  let Q₁ : ℝ → ℝ := fun u => p₁ 3 + p₁ 4 * u + p₁ 5 * u ^ 2
  let Q₂ : ℝ → ℝ := fun u => p₂ 3 + p₂ 4 * u + p₂ 5 * u ^ 2
  have h0_I : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hratio_const : ∀ t ∈ Set.Ioo (-ε) ε,
      G₂ (f t) / G₁ (f t) = G₂ (f 0) / G₁ (f 0) := by
    intro t ht
    refine eq_const_of_hasDerivAt_zero_on_Ioo
      (f := fun r => G₂ (f r) / G₁ (f r)) ?_ ht h0_I
    intro s hs
    have hγs := hI_mem s hs
    have hc₁_s := hc₁.2.2.2 (γ s) ⟨hγs.1.1, hγs.2⟩
    have hc₂_s := hc₂.2.2.2 (γ s) ⟨hγs.1.2, hγs.2⟩
    have hG₁_pos : 0 < G₁ (f s) := hc₁_s.2.1
    have hG₂_pos : 0 < G₂ (f s) := hc₂_s.2.1
    have hG₁_ne : G₁ (f s) ≠ 0 := ne_of_gt hG₁_pos
    have hG₂_ne : G₂ (f s) ≠ 0 := ne_of_gt hG₂_pos
    have hfs := hf_hd s
    let f' := S.horizonMomentOneForm3 (γ s) (deriv γ s)
    have hsq_hd : HasDerivAt (fun r : ℝ => (f r) ^ 2) (2 * f s * f') s := by
      have heq : (fun r : ℝ => (f r) ^ 2) = fun r : ℝ => f r * f r := by ext r; ring
      rw [heq]; convert hfs.fun_mul hfs using 1; ring
    have hg₁_hd : HasDerivAt (fun r : ℝ => G₁ (f r))
        (-S.horizonTwistMeridional3 (γ s) * G₁ (f s) * f') s := by
      have hd := ((hasDerivAt_const s (p₁ 0)).fun_add (hfs.const_mul (p₁ 1))).fun_add
        (hsq_hd.const_mul (p₁ 2))
      refine hd.congr_deriv ?_
      have hBu := hc₁_s.2.2.2.1
      change S.horizonTwistMeridional3 (γ s) = -(p₁ 1 + 2 * p₁ 2 * f s) / G₁ (f s) at hBu
      have hm : S.horizonTwistMeridional3 (γ s) * G₁ (f s) = -(p₁ 1 + 2 * p₁ 2 * f s) :=
        (div_eq_iff hG₁_ne).mp hBu.symm |>.symm
      dsimp only [G₁, f'] at hm ⊢
      linear_combination f' * hm
    have hg₂_hd : HasDerivAt (fun r : ℝ => G₂ (f r))
        (-S.horizonTwistMeridional3 (γ s) * G₂ (f s) * f') s := by
      have hd := ((hasDerivAt_const s (p₂ 0)).fun_add (hfs.const_mul (p₂ 1))).fun_add
        (hsq_hd.const_mul (p₂ 2))
      refine hd.congr_deriv ?_
      have hBu := hc₂_s.2.2.2.1
      change S.horizonTwistMeridional3 (γ s) = -(p₂ 1 + 2 * p₂ 2 * f s) / G₂ (f s) at hBu
      have hm : S.horizonTwistMeridional3 (γ s) * G₂ (f s) = -(p₂ 1 + 2 * p₂ 2 * f s) :=
        (div_eq_iff hG₂_ne).mp hBu.symm |>.symm
      dsimp only [G₂, f'] at hm ⊢
      linear_combination f' * hm
    refine (hg₂_hd.fun_div hg₁_hd hG₁_ne).congr_deriv ?_
    field_simp [hG₁_ne]; ring
  let lam : ℝ := G₂ (f 0) / G₁ (f 0)
  have hG₁_0_pos : 0 < G₁ (f 0) := (hc₁.2.2.2 (γ 0) ⟨(hI_mem 0 h0_I).1.1, hγ_sph 0⟩).2.1
  have hG₂_0_pos : 0 < G₂ (f 0) := (hc₂.2.2.2 (γ 0) ⟨(hI_mem 0 h0_I).1.2, hγ_sph 0⟩).2.1
  have hlam_pos : 0 < lam := div_pos hG₂_0_pos hG₁_0_pos
  have hG_scale : ∀ t ∈ Set.Ioo (-ε) ε, G₂ (f t) = lam * G₁ (f t) := by
    intro t ht
    have hG₁_ne : G₁ (f t) ≠ 0 :=
      ne_of_gt (hc₁.2.2.2 (γ t) ⟨(hI_mem t ht).1.1, hγ_sph t⟩).2.1
    exact (div_eq_iff hG₁_ne).mp (hratio_const t ht)
  have hQ_scale : ∀ t ∈ Set.Ioo (-ε) ε, Q₂ (f t) = lam * Q₁ (f t) := by
    intro t ht
    have hc₁_t := hc₁.2.2.2 (γ t) ⟨(hI_mem t ht).1.1, hγ_sph t⟩
    have hc₂_t := hc₂.2.2.2 (γ t) ⟨(hI_mem t ht).1.2, hγ_sph t⟩
    have hG₁_ne : G₁ (f t) ≠ 0 := ne_of_gt hc₁_t.2.1
    have hG₂_ne : G₂ (f t) ≠ 0 := ne_of_gt hc₂_t.2.1
    have hQ₁_eq : Q₁ (f t) = S.horizonOrbitNormSq3 (γ t) * G₁ (f t) :=
      ((div_eq_iff hG₁_ne).mp hc₁_t.2.2.1.symm)
    have hQ₂_eq : Q₂ (f t) = S.horizonOrbitNormSq3 (γ t) * G₂ (f t) :=
      ((div_eq_iff hG₂_ne).mp hc₂_t.2.2.1.symm)
    rw [hQ₂_eq, hG_scale t ht, hQ₁_eq]; ring
  have hc6_scale : p₂ 6 = lam * p₁ 6 := by
    have hc₁_0 := hc₁.2.2.2 (γ 0) ⟨(hI_mem 0 h0_I).1.1, hγ_sph 0⟩
    have hc₂_0 := hc₂.2.2.2 (γ 0) ⟨(hI_mem 0 h0_I).1.2, hγ_sph 0⟩
    have hP0_ne : S.horizonOrbitNormSq3 (γ 0) ≠ 0 :=
      ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hc₁_0.1)
    have hG₁_ne : G₁ (f 0) ≠ 0 := ne_of_gt hG₁_0_pos
    have hG₂_ne : G₂ (f 0) ≠ 0 := ne_of_gt hG₂_0_pos
    have hb1 := hc₁_0.2.2.2.2
    have hb2 := hc₂_0.2.2.2.2
    change S.horizonTwistAxial3 (γ 0) = p₁ 6 * S.horizonOrbitNormSq3 (γ 0) / G₁ (f 0) at hb1
    change S.horizonTwistAxial3 (γ 0) = p₂ 6 * S.horizonOrbitNormSq3 (γ 0) / G₂ (f 0) at hb2
    have heq := hb1.symm.trans hb2
    rw [hG_scale 0 h0_I] at heq
    have hmul : (p₂ 6 - lam * p₁ 6) * S.horizonOrbitNormSq3 (γ 0) = 0 := by
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      have h1 : p₁ 6 * S.horizonOrbitNormSq3 (γ 0) * (lam * G₁ (f 0)) =
          p₂ 6 * S.horizonOrbitNormSq3 (γ 0) * G₁ (f 0) := by
        exact (div_eq_div_iff hG₁_ne (mul_ne_zero hlam_ne hG₁_ne)).mp heq
      have h2 : (p₂ 6 - lam * p₁ 6) * S.horizonOrbitNormSq3 (γ 0) * G₁ (f 0) = 0 := by
        linear_combination -h1
      exact (mul_eq_zero.mp h2).resolve_right hG₁_ne
    linarith [(mul_eq_zero.mp hmul).resolve_right hP0_ne]
  -- Extract three distinct values `f (-t₀) < f 0 < f t₀` from `HasDerivAt f 1 0`
  have hslope_tendsto : Tendsto (fun t : ℝ => (f t - f 0) / t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hf_hd0
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 → 0 < (f t - f 0) / t := by
    have h := (tendsto_order.mp hslope_tendsto).1 0 zero_lt_one
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with t ht hne
    exact ht (Set.mem_compl_singleton_iff.mpr hne)
  obtain ⟨δ_s, hδ_s_pos, hδ_s_pos_slope⟩ := Metric.eventually_nhds_iff.mp hev_pos
  let t₀ : ℝ := min ε δ_s / 2
  have ht₀_pos : 0 < t₀ := half_pos (lt_min hε_pos hδ_s_pos)
  have ht₀_lt_ε : t₀ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε_pos hδ_s_pos)) (min_le_left _ _)
  have ht₀_lt_δs : t₀ < δ_s :=
    lt_of_lt_of_le (half_lt_self (lt_min hε_pos hδ_s_pos)) (min_le_right _ _)
  have ht₀_I : t₀ ∈ Set.Ioo (-ε) ε := ⟨by linarith, ht₀_lt_ε⟩
  have hmt₀_I : -t₀ ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hf_lt_pos : f 0 < f t₀ := by
    have hsl : 0 < (f t₀ - f 0) / t₀ := by
      apply hδ_s_pos_slope
      · rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt_δs
      · exact ne_of_gt ht₀_pos
    have hm := mul_pos hsl ht₀_pos
    rw [div_mul_cancel₀ _ (ne_of_gt ht₀_pos)] at hm
    linarith
  have hf_lt_neg : f (-t₀) < f 0 := by
    have hsl : 0 < (f (-t₀) - f 0) / (-t₀) := by
      apply hδ_s_pos_slope
      · rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht₀_pos]; exact ht₀_lt_δs
      · exact neg_ne_zero.mpr (ne_of_gt ht₀_pos)
    have hneg_pos : 0 < t₀ := ht₀_pos
    have hm : (f (-t₀) - f 0) / (-t₀) * (-t₀) < 0 :=
      mul_neg_of_pos_of_neg hsl (neg_lt_zero.mpr hneg_pos)
    rw [div_mul_cancel₀ _ (neg_ne_zero.mpr (ne_of_gt ht₀_pos))] at hm
    linarith
  have h12 : f (-t₀) ≠ f 0 := ne_of_lt hf_lt_neg
  have h23 : f 0 ≠ f t₀ := ne_of_lt hf_lt_pos
  have h13 : f (-t₀) ≠ f t₀ := ne_of_lt (lt_trans hf_lt_neg hf_lt_pos)
  obtain ⟨ha0, ha1, ha2⟩ := quad_coeffs_eq_zero_of_three_roots h12 h23 h13
    (p₀ := p₂ 0 - lam * p₁ 0) (p₁ := p₂ 1 - lam * p₁ 1) (p₂ := p₂ 2 - lam * p₁ 2)
    (by have h := hG_scale (-t₀) hmt₀_I; dsimp only [G₁, G₂] at h; linarith)
    (by have h := hG_scale 0 h0_I; dsimp only [G₁, G₂] at h; linarith)
    (by have h := hG_scale t₀ ht₀_I; dsimp only [G₁, G₂] at h; linarith)
  obtain ⟨hb0, hb1, hb2⟩ := quad_coeffs_eq_zero_of_three_roots h12 h23 h13
    (p₀ := p₂ 3 - lam * p₁ 3) (p₁ := p₂ 4 - lam * p₁ 4) (p₂ := p₂ 5 - lam * p₁ 5)
    (by have h := hQ_scale (-t₀) hmt₀_I; dsimp only [Q₁, Q₂] at h; linarith)
    (by have h := hQ_scale 0 h0_I; dsimp only [Q₁, Q₂] at h; linarith)
    (by have h := hQ_scale t₀ ht₀_I; dsimp only [Q₁, Q₂] at h; linarith)
  have hp2_0 : p₂ 0 = lam * p₁ 0 := by linarith
  have hp2_1 : p₂ 1 = lam * p₁ 1 := by linarith
  have hp2_2 : p₂ 2 = lam * p₁ 2 := by linarith
  have hlam_sq : lam ^ 2 = 1 := by
    have hn1 := hc₁.1
    have hn2 := hc₂.1
    rw [hp2_0, hp2_1, hp2_2] at hn2
    calc
      lam ^ 2 = lam ^ 2 * (p₁ 0 ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2) := by rw [hn1, mul_one]
      _ = (lam * p₁ 0) ^ 2 + (lam * p₁ 1) ^ 2 + (lam * p₁ 2) ^ 2 := by ring
      _ = 1 := hn2
  have hlam_one : lam = 1 := by nlinarith [hlam_sq, hlam_pos]
  rw [hlam_one, one_mul] at ha0 ha1 ha2 hb0 hb1 hb2 hc6_scale
  ext i
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [ha0, ha1, ha2, hb0, hb1, hb2, hc6_scale]

/-- Clopen globalization across path-connected `S.regSphere3`: a single canonically normalized
polynomial 7-tuple `p` describes `(P_H, B_u, B_φ)` across all of `S.regSphere3`. -/
lemma exists_global_normalized_nhek_tuple (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)))
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w) :
    ∃ p : Fin 7 → ℝ,
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 ∧
      4 * p 0 * p 2 - p 1 ^ 2 = p 6 ^ 2 ∧
      2 * p 0 * p 5 + 2 * p 2 * p 3 - p 1 * p 4 = 0 ∧
      ∀ w ∈ S.regSphere3,
        0 < p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2 ∧
        S.horizonOrbitNormSq3 w =
          (p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) ∧
        S.horizonTwistMeridional3 w =
          -(p 1 + 2 * p 2 * U_H w) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) ∧
        S.horizonTwistAxial3 w =
          p 6 * S.horizonOrbitNormSq3 w / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) := by
  have hpc : IsPathConnected S.regSphere3 := S.isPathConnected_regSphere3
  obtain ⟨w_base, hw_base⟩ := hpc.nonempty
  obtain ⟨V_base, p_base, hV_base_open, hw_base_V, hc_base⟩ :=
    S.exists_normalizedNHEKChart hU_cd hU_hd hU_flow hw_base
  let U_same : Set Vec3 :=
    {x : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ x ∈ V ∧ S.IsNormalizedNHEKChart U_H V p_base}
  let U_diff : Set Vec3 :=
    {x : Vec3 | ∃ (V : Set Vec3) (p : Fin 7 → ℝ),
      IsOpen V ∧ x ∈ V ∧ p ≠ p_base ∧ S.IsNormalizedNHEKChart U_H V p}
  have hU_same_open : IsOpen U_same := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨V, hV_open, hxV, hcV⟩
    filter_upwards [hV_open.mem_nhds hxV] with y hyV
    exact ⟨V, hV_open, hyV, hcV⟩
  have hU_diff_open : IsOpen U_diff := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨V, p, hV_open, hxV, hp_ne, hcV⟩
    filter_upwards [hV_open.mem_nhds hxV] with y hyV
    exact ⟨V, p, hV_open, hyV, hp_ne, hcV⟩
  have hcover : S.regSphere3 ⊆ U_same ∪ U_diff := by
    intro w hw
    obtain ⟨V, p, hV_open, hwV, hcV⟩ :=
      S.exists_normalizedNHEKChart hU_cd hU_hd hU_flow hw
    by_cases hp : p = p_base
    · left; subst hp; exact ⟨V, hV_open, hwV, hcV⟩
    · right; exact ⟨V, p, hV_open, hwV, hp, hcV⟩
  have hdisj : Disjoint (S.regSphere3 ∩ U_same) (S.regSphere3 ∩ U_diff) := by
    rw [Set.disjoint_left]
    rintro w ⟨hw_reg, ⟨V₁, hV₁_open, hwV₁, hc₁⟩⟩ ⟨_, ⟨V₂, p, hV₂_open, hwV₂, hp_ne, hc₂⟩⟩
    have heq := S.normalizedNHEKChart_eq_of_overlap hU_hd hV₁_open hV₂_open hc₁ hc₂
      ⟨⟨hwV₁, hwV₂⟩, hw_reg.1⟩
    exact hp_ne heq.symm
  have hne_same : (S.regSphere3 ∩ U_same).Nonempty :=
    ⟨w_base, hw_base, ⟨V_base, hV_base_open, hw_base_V, hc_base⟩⟩
  have hsub_same : S.regSphere3 ⊆ U_same := by
    intro w hw
    by_contra hw_not_same
    have hw_diff : w ∈ U_diff := (hcover hw).resolve_left hw_not_same
    obtain ⟨z, hz_reg, hz_same, hz_diff⟩ :=
      hpc.isConnected.isPreconnected U_same U_diff hU_same_open hU_diff_open hcover
        hne_same ⟨w, hw, hw_diff⟩
    exact Set.disjoint_left.mp hdisj ⟨hz_reg, hz_same⟩ ⟨hz_reg, hz_diff⟩
  refine ⟨p_base, hc_base.1, hc_base.2.1, hc_base.2.2.1, ?_⟩
  intro w hw
  obtain ⟨V, -, hwV, hcV⟩ := hsub_same hw
  exact (hcV.2.2.2 w ⟨hwV, hw.1⟩).2

/-! ### 4. Bochner pole parameter determination and global extension to `unitSphere3` -/

lemma eq_on_unitSphere3_of_eq_on_regSphere3 (S : RotatingDegenerateVacuumExterior4)
    {F₁ F₂ : Vec3 → ℝ}
    (hF₁ : ContinuousOn F₁ unitSphere3)
    (hF₂ : ContinuousOn F₂ unitSphere3)
    (heq : ∀ w ∈ S.regSphere3, F₁ w = F₂ w) :
    ∀ w ∈ unitSphere3, F₁ w = F₂ w := by
  intro w₀ hw₀
  obtain ⟨x, hx_mem, hx_lim⟩ :=
    mem_closure_iff_seq_limit.mp (S.unitSphere3_sub_closure_regSphere3 hw₀)
  have hx_within : Tendsto x atTop (nhdsWithin w₀ unitSphere3) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Filter.Eventually.of_forall fun n => (hx_mem n).1⟩
  have h1 : Tendsto (F₁ ∘ x) atTop (nhds (F₁ w₀)) :=
    (hF₁.continuousWithinAt hw₀).tendsto.comp hx_within
  have h2 : Tendsto (F₂ ∘ x) atTop (nhds (F₂ w₀)) :=
    (hF₂.continuousWithinAt hw₀).tendsto.comp hx_within
  have hfn : F₁ ∘ x = F₂ ∘ x := funext fun n => heq (x n) (hx_mem n)
  rw [hfn] at h1
  exact tendsto_nhds_unique h1 h2

/-- Universal Bochner pole jet determination at `u_* ∈ {0, U_tot}` with slope `s ∈ {+2, -2}`:
combining `4 a₀ a₂ - a₁² = c²`, `2 a₀ b₂ + 2 a₂ b₀ - a₁ b₁ = 0`, `a₀² + a₁² + a₂² = 1`, and
`P_H(γ t) / (U_H(γ t) - u_*) → s ≠ 0` forces `G(u_*) > 0`, `Q(u_*) = 0`, and `Q'(u_*) = s G(u_*)`. -/
lemma pole_asymptotics_determine_jet (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)))
    {p : Fin 7 → ℝ}
    (hp_norm : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1)
    (hp_disc : 4 * p 0 * p 2 - p 1 ^ 2 = p 6 ^ 2)
    (hp_apolar : 2 * p 0 * p 5 + 2 * p 2 * p 3 - p 1 * p 4 = 0)
    (hp_reg : ∀ w ∈ S.regSphere3,
      0 < p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2 ∧
      S.horizonOrbitNormSq3 w =
        (p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2))
    {u_pole : Vec3} {u_star s δ_pole : ℝ} {γ_pole : ℝ → Vec3}
    (hu_pole : u_pole ∈ unitSphere3)
    (hU_pole : U_H u_pole = u_star)
    (hs_ne : s ≠ 0)
    (hδ_pos : 0 < δ_pole)
    (hγ_cont : ContinuousAt γ_pole 0)
    (hγ_0 : γ_pole 0 = u_pole)
    (hγ_reg : ∀ t : ℝ, 0 < |t| → |t| < δ_pole → γ_pole t ∈ S.regSphere3)
    (hquot_lim : Tendsto
      (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / (U_H (γ_pole t) - u_star))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds s)) :
    let g₀ : ℝ := p 0 + p 1 * u_star + p 2 * u_star ^ 2
    let q₀ : ℝ := p 3 + p 4 * u_star + p 5 * u_star ^ 2
    let q₁ : ℝ := p 4 + 2 * p 5 * u_star
    0 < g₀ ∧ q₀ = 0 ∧ q₁ = s * g₀ := by
  intro g₀ q₀ q₁
  let g₁ : ℝ := p 1 + 2 * p 2 * u_star
  let a₂ : ℝ := p 2
  let b₂ : ℝ := p 5
  have hdisc_sh : 4 * g₀ * a₂ - g₁ ^ 2 = p 6 ^ 2 := by
    dsimp only [g₀, g₁, a₂]; linear_combination hp_disc
  have hapolar_sh : 2 * g₀ * b₂ + 2 * a₂ * q₀ - g₁ * q₁ = 0 := by
    dsimp only [g₀, g₁, a₂, q₀, q₁, b₂]; linear_combination hp_apolar
  let v : ℝ → ℝ := fun t => U_H (γ_pole t) - u_star
  have hpole_ext : u_pole ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u_pole
    have h1 : euclidNormSq3 u_pole = 1 := hu_pole
    rw [h1]; norm_num
  have hext_open : IsOpen (exteriorBall3 (1 / 2 : ℝ)) :=
    (isOpen_Ioi (a := (1 / 2 : ℝ) ^ 2)).preimage contDiff_euclidNormSq3.continuous
  have hU_ca : ContinuousAt U_H u_pole :=
    hU_cd.continuousOn.continuousAt (hext_open.mem_nhds hpole_ext)
  have hv_lim0 : Tendsto v (nhds 0) (nhds 0) := by
    have hc : ContinuousAt v 0 := by
      have hat : ContinuousAt U_H (γ_pole 0) := by rwa [hγ_0]
      exact (hat.comp hγ_cont).sub continuousAt_const
    have hv0 : v 0 = 0 := by dsimp only [v]; rw [hγ_0, hU_pole, sub_self]
    have ht := hc.tendsto
    rwa [hv0] at ht
  have hv_lim : Tendsto v (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    hv_lim0.mono_left nhdsWithin_le_nhds
  have hne_bot : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot := by infer_instance
  have hev_reg : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, γ_pole t ∈ S.regSphere3 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)),
      self_mem_nhdsWithin] with t ht_ball ht_ne
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht_ne
    have hlt : |t| < δ_pole := by simpa [Metric.mem_ball, dist_zero_right] using ht_ball
    exact hγ_reg t (abs_pos.mpr ht0) hlt
  have hev_v_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, v t ≠ 0 := by
    have hev_q_ne : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        S.horizonOrbitNormSq3 (γ_pole t) / v t ≠ 0 :=
      hquot_lim.eventually_ne hs_ne
    filter_upwards [hev_q_ne] with t hq vt0
    rw [vt0, div_zero] at hq
    exact hq rfl
  have hG_sh : ∀ t : ℝ,
      p 0 + p 1 * U_H (γ_pole t) + p 2 * (U_H (γ_pole t)) ^ 2 =
        g₀ + g₁ * v t + a₂ * (v t) ^ 2 := by
    intro t; dsimp only [g₀, g₁, a₂, v]; ring
  have hQ_sh : ∀ t : ℝ,
      p 3 + p 4 * U_H (γ_pole t) + p 5 * (U_H (γ_pole t)) ^ 2 =
        q₀ + q₁ * v t + b₂ * (v t) ^ 2 := by
    intro t; dsimp only [q₀, q₁, b₂, v]; ring
  have hG_lim : Tendsto (fun t : ℝ => g₀ + g₁ * v t + a₂ * (v t) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds g₀) := by
    have h := ((tendsto_const_nhds (x := g₀)).add (hv_lim.const_mul g₁)).add
      ((hv_lim.pow 2).const_mul a₂)
    simpa using h
  have hQ_lim : Tendsto (fun t : ℝ => q₀ + q₁ * v t + b₂ * (v t) ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds q₀) := by
    have h := ((tendsto_const_nhds (x := q₀)).add (hv_lim.const_mul q₁)).add
      ((hv_lim.pow 2).const_mul b₂)
    simpa using h
  have hg₀_nonneg : 0 ≤ g₀ := by
    refine ge_of_tendsto hG_lim ?_
    filter_upwards [hev_reg] with t ht_reg
    rw [← hG_sh t]
    exact le_of_lt (hp_reg (γ_pole t) ht_reg).1
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg₀_0
    have hg₁_0 : g₁ = 0 := by
      have hd := hdisc_sh; rw [hg₀_0] at hd
      nlinarith [sq_nonneg g₁, sq_nonneg (p 6), hd]
    have ha₂_ne : a₂ ≠ 0 := by
      intro ha₂_0
      have hp1_0 : p 1 = 0 := by
        dsimp only [g₁, a₂] at hg₁_0 ha₂_0
        rw [ha₂_0, mul_zero, zero_mul, add_zero] at hg₁_0
        exact hg₁_0
      have hp0_0 : p 0 = 0 := by
        dsimp only [g₀, a₂] at hg₀_0 ha₂_0
        rw [hp1_0, ha₂_0, zero_mul, zero_mul, add_zero, add_zero] at hg₀_0
        exact hg₀_0
      have hn := hp_norm
      dsimp only [a₂] at ha₂_0
      rw [hp0_0, hp1_0, ha₂_0] at hn
      norm_num at hn
    have hq₀_0 : q₀ = 0 := by
      have ha := hapolar_sh; rw [hg₀_0, hg₁_0] at ha
      have h1 : a₂ * q₀ = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_left ha₂_ne
    -- Now `(P_H / v) * (a₂ * v ^ 2) = q₁ + b₂ * v` eventually, forcing `q₁ = 0`, then `b₂ = 0`
    have hev_eq1 :
        (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / v t) * (a₂ * (v t) ^ 2))
          =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        fun t : ℝ => q₁ + b₂ * v t := by
      filter_upwards [hev_reg, hev_v_ne] with t ht_reg hvt_ne
      have hP_eq := (hp_reg (γ_pole t) ht_reg).2
      rw [hG_sh t, hQ_sh t, hg₀_0, hg₁_0, hq₀_0] at hP_eq
      rw [hP_eq]
      field_simp [hvt_ne, ha₂_ne]
      ring
    have hl1 : Tendsto
        (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / v t) * (a₂ * (v t) ^ 2))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using hquot_lim.mul ((hv_lim.pow 2).const_mul a₂)
    have hl2 : Tendsto (fun t : ℝ => q₁ + b₂ * v t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds q₁) := by
      simpa using (tendsto_const_nhds (x := q₁)).add (hv_lim.const_mul b₂)
    have hq₁_0 : q₁ = 0 := (tendsto_nhds_unique (hl1.congr' hev_eq1) hl2).symm
    have hev_eq2 :
        (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / v t) * (a₂ * v t))
          =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        fun _ : ℝ => b₂ := by
      filter_upwards [hev_reg, hev_v_ne] with t ht_reg hvt_ne
      have hP_eq := (hp_reg (γ_pole t) ht_reg).2
      rw [hG_sh t, hQ_sh t, hg₀_0, hg₁_0, hq₀_0, hq₁_0] at hP_eq
      rw [hP_eq]
      field_simp [hvt_ne, ha₂_ne]
      ring
    have hl3 : Tendsto
        (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / v t) * (a₂ * v t))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using hquot_lim.mul (hv_lim.const_mul a₂)
    have hb₂_0 : b₂ = 0 :=
      (tendsto_nhds_unique (hl3.congr' hev_eq2) tendsto_const_nhds).symm
    obtain ⟨t, ht_reg⟩ := hev_reg.exists
    have hP_pos := S.horizonOrbitNormSq3_pos_on_regSphere3 ht_reg
    have hP_eq := (hp_reg (γ_pole t) ht_reg).2
    rw [hQ_sh t, hq₀_0, hq₁_0, hb₂_0] at hP_eq
    simp only [zero_mul, add_zero, zero_div] at hP_eq
    linarith
  have hg₀_pos : 0 < g₀ := lt_of_le_of_ne hg₀_nonneg hg₀_ne.symm
  -- Deduce `q₀ = 0` from `P_H(γ_pole t) → q₀ / g₀` and `P_H(γ_pole t) = (P_H / v) * v → 0`
  have hP_lim1 : Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q₀ / g₀)) := by
    have hdiv := hQ_lim.div hG_lim hg₀_ne
    refine hdiv.congr' ?_
    filter_upwards [hev_reg] with t ht_reg
    dsimp only [Pi.div_apply]
    rw [← hQ_sh t, ← hG_sh t, ← (hp_reg (γ_pole t) ht_reg).2]
  have hP_lim2 : Tendsto (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hm : Tendsto
        (fun t : ℝ => (S.horizonOrbitNormSq3 (γ_pole t) / v t) * v t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      simpa using hquot_lim.mul hv_lim
    refine hm.congr' ?_
    filter_upwards [hev_v_ne] with t hvt_ne
    exact div_mul_cancel₀ _ hvt_ne
  have hq₀_div0 : q₀ / g₀ = 0 := tendsto_nhds_unique hP_lim1 hP_lim2
  have hq₀_0 : q₀ = 0 := (div_eq_zero_iff.mp hq₀_div0).resolve_right hg₀_ne
  -- Deduce `q₁ = s * g₀` from `P_H / v = (q₁ + b₂ * v) / (g₀ + g₁ * v + a₂ * v ^ 2) → q₁ / g₀`
  have hq_lim2 : Tendsto
      (fun t : ℝ => S.horizonOrbitNormSq3 (γ_pole t) / v t)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (q₁ / g₀)) := by
    have hnum_lim : Tendsto (fun t : ℝ => q₁ + b₂ * v t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds q₁) := by
      simpa using (tendsto_const_nhds (x := q₁)).add (hv_lim.const_mul b₂)
    have hdiv := hnum_lim.div hG_lim hg₀_ne
    refine hdiv.congr' ?_
    filter_upwards [hev_reg, hev_v_ne] with t ht_reg hvt_ne
    dsimp only [Pi.div_apply]
    obtain ⟨hGt_pos, hPt_eq⟩ := hp_reg (γ_pole t) ht_reg
    rw [hG_sh t] at hGt_pos hPt_eq
    rw [hQ_sh t, hq₀_0, zero_add] at hPt_eq
    have hGt_ne : g₀ + g₁ * v t + a₂ * v t ^ 2 ≠ 0 := ne_of_gt hGt_pos
    rw [hPt_eq]
    field_simp [hvt_ne, hGt_ne]
  have hq₁_div : q₁ / g₀ = s := tendsto_nhds_unique hq_lim2 hquot_lim
  exact ⟨hg₀_pos, hq₀_0, (div_eq_iff hg₀_ne).mp hq₁_div⟩

/-- **Global NHEK Horizon Determination**: for every smooth (`C^∞`, non-analytic) rotating
degenerate (`κ = 0`) 4D stationary pure-vacuum exterior `S : RotatingDegenerateVacuumExterior4`,
there exist total horizon area scale `U_tot > 0`, chirality sign `k ∈ {+1, -1}`, smooth
`S¹`-invariant area moment map `U_H` and normalized NHEK latitude coordinate
`y_S = 1 - 2 U_H / U_tot` on `exteriorBall3 (1 / 2)` mapping `unitSphere3` onto `[-1, 1]` with
poles `u_south` (`y_S = +1`) and `u_north` (`y_S = -1`), such that `P_H`, `ω_H`, `g_S`, and `A`
agree across all of `unitSphere3` with the exact Near-Horizon Extremal Kerr (`NHEK`) profiles. -/
theorem exists_global_nhek_horizon_profiles (S : RotatingDegenerateVacuumExterior4) :
    ∃ (U_H y_S : Vec3 → ℝ) (U_tot k : ℝ) (u_south u_north : Vec3),
      0 < U_tot ∧
      (k = 1 ∨ k = -1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)) ∧
      (∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y) ∧
      (∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)) ∧
      (∀ α : ℝ, ∀ w ∈ unitSphere3, y_S (S.sphereFlow3 α w) = y_S w) ∧
      (∀ w ∈ unitSphere3, -1 ≤ y_S w ∧ y_S w ≤ 1) ∧
      u_south ∈ unitSphere3 ∧ S.sphereGen3 u_south = 0 ∧ y_S u_south = 1 ∧
      u_north ∈ unitSphere3 ∧ S.sphereGen3 u_north = 0 ∧ y_S u_north = -1 ∧
      (∀ w ∈ unitSphere3,
        S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2)) ∧
      (∀ w ∈ unitSphere3, S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1)) ∧
      (∀ w ∈ S.regSphere3,
        S.horizonTwistMeridional3 w = 4 * y_S w / (U_tot * (1 + y_S w ^ 2))) ∧
      (∀ w ∈ unitSphere3,
        S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2) ∧
      (∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
        S.horizonTwistForm3 w X_3 =
          -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
          (4 * k / (U_tot * (1 + y_S w ^ 2))) *
            bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3) ∧
      (∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
        4 * U_tot * (1 - y_S w ^ 2) * quadForm3 (S.sphereMetric3 w) X_3 =
          (1 + y_S w ^ 2) *
            (U_tot ^ 2 * (fderiv ℝ y_S w X_3) ^ 2 +
              4 * (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3) ^ 2)) ∧
      (∀ w ∈ unitSphere3,
        S.horizonRedshiftCoeff3 w =
          4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3)) := by
  obtain ⟨U_H, U_tot, u_south, u_north, δ_south, δ_north, γ_south, γ_north,
    hU_tot_pos, hU_cd, hU_hd, hU_flow, hU_bounds,
    hu_south, hZ_south, hU_south,
    hu_north, hZ_north, hU_north,
    hδs_pos, hγs_cont, hγs_0, hγs_reg, hqs_lim,
    hδn_pos, hγn_cont, hγn_0, hγn_reg, hqn_lim⟩ := S.exists_horizon_moment_map
  have hU_tot_ne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
  obtain ⟨p, hp_norm, hp_disc, hp_apolar, hp_reg⟩ :=
    S.exists_global_normalized_nhek_tuple hU_cd hU_hd hU_flow
  have hp_reg_P : ∀ w ∈ S.regSphere3,
      0 < p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2 ∧
      S.horizonOrbitNormSq3 w =
        (p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2) / (p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2) :=
    fun w hw => ⟨(hp_reg w hw).1, (hp_reg w hw).2.1⟩
  -- South pole (`u_* = 0`, `s = 2`)
  have hqs_lim' : Tendsto
      (fun t : ℝ => S.horizonOrbitNormSq3 (γ_south t) / (U_H (γ_south t) - 0))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) := by
    simpa only [sub_zero] using hqs_lim
  obtain ⟨hs_g0, hs_q0, hs_q1⟩ :=
    S.pole_asymptotics_determine_jet hU_cd hp_norm hp_disc hp_apolar hp_reg_P
      hu_south hU_south two_ne_zero hδs_pos hγs_cont hγs_0 hγs_reg hqs_lim'
  -- North pole (`u_* = U_tot`, `s = -2`)
  obtain ⟨-, hn_q0, hn_q1⟩ :=
    S.pole_asymptotics_determine_jet hU_cd hp_norm hp_disc hp_apolar hp_reg_P
      hu_north hU_north (by norm_num : (-2 : ℝ) ≠ 0) hδn_pos hγn_cont hγn_0 hγn_reg hqn_lim
  -- Solve for `p 1, ..., p 6` in terms of `a₀ := p 0 > 0` and `U_tot > 0`
  let a₀ : ℝ := p 0
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; linarith
  have ha₀_ne : a₀ ≠ 0 := ne_of_gt ha₀_pos
  have hp3_eq : p 3 = 0 := by linarith
  have hp4_eq : p 4 = 2 * a₀ := by dsimp only [a₀]; linarith
  have hp5_eq : p 5 = -2 * a₀ / U_tot := by
    apply eq_div_of_mul_eq hU_tot_ne
    have h1 : (p 5 * U_tot + 2 * a₀) * U_tot = 0 := by
      dsimp only [a₀]
      linear_combination hn_q0 - hs_q0 - U_tot * hs_q1
    linarith [(mul_eq_zero.mp h1).resolve_right hU_tot_ne]
  have hp1_eq : p 1 = -2 * a₀ / U_tot := by
    have hap := hp_apolar
    rw [hp3_eq, hp4_eq, hp5_eq] at hap
    apply eq_div_of_mul_eq hU_tot_ne
    have h1 : 2 * a₀ * (p 1 * U_tot + 2 * a₀) = 0 := by
      have h2 : 2 * a₀ * (-2 * a₀ / U_tot) * U_tot - p 1 * (2 * a₀) * U_tot = 0 := by
        dsimp only [a₀]; linear_combination U_tot * hap
      have h3 : (-2 * a₀ / U_tot) * U_tot = -2 * a₀ := div_mul_cancel₀ _ hU_tot_ne
      nlinarith
    have h4 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero ha₀_ne)
    linarith [h4]
  have hp2_eq : p 2 = 2 * a₀ / U_tot ^ 2 := by
    have hnq1 := hn_q1
    rw [hp4_eq, hp5_eq, hp1_eq] at hnq1
    have hc1 : (-2 * a₀ / U_tot) * U_tot = -2 * a₀ := div_mul_cancel₀ _ hU_tot_ne
    apply eq_div_of_mul_eq (pow_ne_zero 2 hU_tot_ne)
    dsimp only [a₀] at hnq1
    nlinarith [hnq1, hc1]
  let k : ℝ := p 6 * U_tot / (2 * a₀)
  have hk_sq : k ^ 2 = 1 := by
    have hd := hp_disc
    rw [hp1_eq, hp2_eq] at hd
    dsimp only [k]
    have h2a_ne : 2 * a₀ ≠ 0 := mul_ne_zero two_ne_zero ha₀_ne
    have hcalc : p 6 ^ 2 * U_tot ^ 2 = 4 * a₀ ^ 2 := by
      have hd' : (4 * a₀ * (2 * a₀ / U_tot ^ 2) - (-2 * a₀ / U_tot) ^ 2) * U_tot ^ 2 =
          p 6 ^ 2 * U_tot ^ 2 := by
        dsimp only [a₀]; linear_combination U_tot ^ 2 * hd
      have hsim : (4 * a₀ * (2 * a₀ / U_tot ^ 2) - (-2 * a₀ / U_tot) ^ 2) * U_tot ^ 2 =
          4 * a₀ ^ 2 := by
        field_simp [hU_tot_ne]; ring
      linarith
    field_simp [h2a_ne]
    linarith
  have hk_pm : k = 1 ∨ k = -1 := sq_eq_one_iff.mp hk_sq
  have hp6_eq : p 6 = 2 * k * a₀ / U_tot := by
    dsimp only [k]
    have h2a_ne : 2 * a₀ ≠ 0 := mul_ne_zero two_ne_zero ha₀_ne
    field_simp [h2a_ne, hU_tot_ne]
  -- Define `y_S` and establish smoothness, bounds, flow-invariance, and `fderiv ℝ y_S`
  let y_S : Vec3 → ℝ := fun y => 1 - 2 * U_H y / U_tot
  have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)) :=
    contDiffOn_const.sub ((contDiffOn_const.mul hU_cd).div_const U_tot)
  have hy_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, y_S (S.sphereFlow3 α w) = y_S w := by
    intro α w hw; dsimp only [y_S]; rw [hU_flow α w hw]
  have hy_bounds : ∀ w ∈ unitSphere3, -1 ≤ y_S w ∧ y_S w ≤ 1 := by
    intro w hw
    obtain ⟨h0, h1⟩ := hU_bounds w hw
    dsimp only [y_S]
    have hd0 : 0 ≤ 2 * U_H w / U_tot := div_nonneg (by linarith) (le_of_lt hU_tot_pos)
    have hd2 : 2 * U_H w / U_tot ≤ 2 := by
      rw [div_le_iff₀ hU_tot_pos]; linarith
    exact ⟨by linarith, by linarith⟩
  have hy_south : y_S u_south = 1 := by dsimp only [y_S]; rw [hU_south]; simp
  have hy_north : y_S u_north = -1 := by
    dsimp only [y_S]; rw [hU_north]; field_simp [hU_tot_ne]; ring
  have hsph_ext : ∀ {w : Vec3}, w ∈ unitSphere3 → w ∈ exteriorBall3 (1 / 2 : ℝ) := by
    intro w hw
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw
    rw [h1]; norm_num
  have hfderiv_y : ∀ {w : Vec3}, w ∈ unitSphere3 → ∀ X_3 : Vec3,
      fderiv ℝ y_S w X_3 = -(2 / U_tot) * S.horizonMomentOneForm3 w X_3 := by
    intro w hw X_3
    have hdU := hU_hd w (hsph_ext hw)
    have hdy : HasFDerivAt y_S (-(2 / U_tot) • S.horizonMomentOneForm3 w) w := by
      have hy_alt : y_S = fun y => 1 - (2 / U_tot) * U_H y := by
        ext y; dsimp only [y_S]; ring
      rw [hy_alt]
      have h2 := (hasFDerivAt_const (1 : ℝ) w).sub (hdU.const_mul (2 / U_tot))
      refine h2.congr_fderiv ?_
      ext v
      simp only [_root_.sub_apply, _root_.zero_apply, _root_.smul_apply, smul_eq_mul]
      ring
    rw [hdy.fderiv, _root_.smul_apply, smul_eq_mul]
  have hy_den_ne : ∀ w : Vec3, 1 + y_S w ^ 2 ≠ 0 :=
    fun w => ne_of_gt (by nlinarith [sq_nonneg (y_S w)])
  -- Evaluate `P_H`, `B_u`, `B_φ`, `ω_H`, `g_S`, and `A` on `S.regSphere3`
  have hG_y : ∀ w : Vec3,
      p 0 + p 1 * U_H w + p 2 * (U_H w) ^ 2 = a₀ * (1 + y_S w ^ 2) / 2 := by
    intro w
    change a₀ + p 1 * U_H w + p 2 * (U_H w) ^ 2 = a₀ * (1 + (1 - 2 * U_H w / U_tot) ^ 2) / 2
    rw [hp1_eq, hp2_eq]
    field_simp [hU_tot_ne]; ring
  have hQ_y : ∀ w : Vec3,
      p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2 = a₀ * U_tot * (1 - y_S w ^ 2) / 2 := by
    intro w
    change p 3 + p 4 * U_H w + p 5 * (U_H w) ^ 2 =
      a₀ * U_tot * (1 - (1 - 2 * U_H w / U_tot) ^ 2) / 2
    rw [hp3_eq, hp4_eq, hp5_eq]
    field_simp [hU_tot_ne]; ring
  have hP_reg : ∀ w ∈ S.regSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) := by
    intro w hw
    rw [(hp_reg w hw).2.1, hQ_y w, hG_y w]
    have hden := hy_den_ne w
    field_simp [ha₀_ne, hden]
  have hBu_reg : ∀ w ∈ S.regSphere3,
      S.horizonTwistMeridional3 w = 4 * y_S w / (U_tot * (1 + y_S w ^ 2)) := by
    intro w hw
    rw [(hp_reg w hw).2.2.1, hG_y w, hp1_eq, hp2_eq]
    dsimp only [y_S]
    have hden : 1 + (1 - 2 * U_H w / U_tot) ^ 2 ≠ 0 := hy_den_ne w
    field_simp [ha₀_ne, hU_tot_ne, hden]; ring
  have hBφ_reg : ∀ w ∈ S.regSphere3,
      S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2 := by
    intro w hw
    rw [(hp_reg w hw).2.2.2, hP_reg w hw, hG_y w, hp6_eq]
    have hden := hy_den_ne w
    field_simp [ha₀_ne, hU_tot_ne, hden]; ring
  have hω_reg : ∀ w ∈ S.regSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
      S.horizonTwistForm3 w X_3 =
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 := by
    intro w hw X_3 hX
    have hP_ne : S.horizonOrbitNormSq3 w ≠ 0 :=
      ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hw)
    have h1my_ne : 1 - y_S w ^ 2 ≠ 0 := by
      intro h0
      have hP0 := hP_reg w hw
      rw [h0, mul_zero, zero_div] at hP0
      exact hP_ne hP0
    conv_lhs => rw [S.tangent_decomp_meridional_axial hw hX]
    rw [S.horizonTwistForm3_linear]
    change (S.horizonMomentOneForm3 w X_3) * S.horizonTwistMeridional3 w +
      (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) *
        S.horizonTwistAxial3 w = _
    rw [hBu_reg w hw, hBφ_reg w hw, hP_reg w hw, hfderiv_y hw.1 X_3]
    have hden := hy_den_ne w
    field_simp [hU_tot_ne, hden, h1my_ne]; ring
  have hgS_reg : ∀ w ∈ S.regSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
      4 * U_tot * (1 - y_S w ^ 2) * quadForm3 (S.sphereMetric3 w) X_3 =
        (1 + y_S w ^ 2) *
          (U_tot ^ 2 * (fderiv ℝ y_S w X_3) ^ 2 +
            4 * (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3) ^ 2) := by
    intro w hw X_3 hX
    obtain ⟨-, hV_orth, -, hV_norm⟩ := S.horizonMeridionalVec3_props hw
    have hsymm : (S.sphereMetric3 w).IsSymm :=
      S.sphereMetric3_symm (S.unitSphere3_sub_sphereShell3 hw.1)
    have hV_orth2 : bilinForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) (S.sphereGen3 w) = 0 := by
      have h21 : bilinForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) (S.sphereGen3 w) =
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (S.horizonMeridionalVec3 w) := by
        unfold bilinForm3
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : S.sphereMetric3 w i j = S.sphereMetric3 w j i := by
          have := congr_fun (congr_fun hsymm j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      rw [h21, hV_orth]
    let c_m := S.horizonMomentOneForm3 w X_3
    let c_z := bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w
    have hdec : X_3 = c_m • S.horizonMeridionalVec3 w + c_z • S.sphereGen3 w :=
      S.tangent_decomp_meridional_axial hw hX
    have hq_exp : quadForm3 (S.sphereMetric3 w) X_3 =
        c_m ^ 2 * quadForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) +
        c_m * c_z * bilinForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) (S.sphereGen3 w) +
        c_z * c_m * bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (S.horizonMeridionalVec3 w) +
        c_z ^ 2 * S.horizonOrbitNormSq3 w := by
      conv_lhs => rw [hdec]
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hP_ne : S.horizonOrbitNormSq3 w ≠ 0 :=
      ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hw)
    have h1my_ne : 1 - y_S w ^ 2 ≠ 0 := by
      intro h0
      have hP0 := hP_reg w hw
      rw [h0, mul_zero, zero_div] at hP0
      exact hP_ne hP0
    rw [hq_exp, hV_norm, hV_orth2, hV_orth]
    dsimp only [c_m, c_z]
    rw [hP_reg w hw, hfderiv_y hw.1 X_3]
    have hden := hy_den_ne w
    field_simp [hU_tot_ne, hden, h1my_ne]; ring
  have hA_reg : ∀ w₀ ∈ S.regSphere3,
      S.horizonRedshiftCoeff3 w₀ =
        4 * (y_S w₀ ^ 4 + 6 * y_S w₀ ^ 2 - 3) / (U_tot * (1 + y_S w₀ ^ 2) ^ 3) := by
    intro w₀ hw₀
    obtain ⟨δ, σ_u, -, hδ_pos, -, -, hσ_cd, hσ_u₀, hσ_props, -⟩ :=
      S.exists_local_meridional_flowbox hU_cd hU_hd hU_flow hw₀
    let u₀ := U_H w₀
    let I_u := Set.Ioo (u₀ - δ) (u₀ + δ)
    have hu₀_I : u₀ ∈ I_u := ⟨by linarith, by linarith⟩
    obtain ⟨-, -, -, -, -, -, -, h_01⟩ :=
      S.corot_pullback_horizon_odes (isOpen_Ioo (a := u₀ - δ) (b := u₀ + δ)) hσ_cd
        (fun u hu => (hσ_props u hu).1) (fun u hu => (hσ_props u hu).2.2)
    have heqn := h_01 u₀ hu₀_I
    dsimp only [] at heqn
    let η : ℝ → ℝ := fun u => 1 - 2 * u / U_tot
    let P_mod : ℝ → ℝ := fun u => U_tot * (1 - η u ^ 2) / (1 + η u ^ 2)
    let Bu_mod : ℝ → ℝ := fun u => 4 * η u / (U_tot * (1 + η u ^ 2))
    have hP_ev : (fun u => S.horizonOrbitNormSq3 (σ_u u)) =ᶠ[nhds u₀] P_mod := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀_I] with u hu
      obtain ⟨hσ_r, hσ_U, -⟩ := hσ_props u hu
      rw [hP_reg (σ_u u) hσ_r]
      dsimp only [P_mod, η, y_S]; rw [hσ_U]
    have hBu_ev : (fun u => S.horizonTwistMeridional3 (σ_u u)) =ᶠ[nhds u₀] Bu_mod := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀_I] with u hu
      obtain ⟨hσ_r, hσ_U, -⟩ := hσ_props u hu
      rw [hBu_reg (σ_u u) hσ_r]
      dsimp only [Bu_mod, η, y_S]; rw [hσ_U]
    let y₀ := y_S w₀
    have hy₀_eq : η u₀ = y₀ := rfl
    have hden0 : 1 + y₀ ^ 2 ≠ 0 := hy_den_ne w₀
    have hη_hd : HasDerivAt η (-2 / U_tot) u₀ := by
      have h1 : HasDerivAt (fun u : ℝ => 2 * u / U_tot) (2 / U_tot) u₀ := by
        simpa using ((hasDerivAt_id' u₀).const_mul 2).div_const U_tot
      have h2 := (hasDerivAt_const u₀ (1 : ℝ)).fun_sub h1
      refine h2.congr_deriv ?_; ring
    have hη2_hd : HasDerivAt (fun u : ℝ => η u ^ 2) (-4 * y₀ / U_tot) u₀ := by
      have heq : (fun u : ℝ => η u ^ 2) = fun u : ℝ => η u * η u := by ext u; ring
      rw [heq]
      refine (hη_hd.fun_mul hη_hd).congr_deriv ?_
      rw [hy₀_eq]; ring
    have hP_mod_hd : HasDerivAt P_mod (8 * y₀ / (1 + y₀ ^ 2) ^ 2) u₀ := by
      have hnum := ((hasDerivAt_const u₀ (1 : ℝ)).fun_sub hη2_hd).const_mul U_tot
      have hden := (hasDerivAt_const u₀ (1 : ℝ)).fun_add hη2_hd
      have hden_u0 : 1 + η u₀ ^ 2 ≠ 0 := by rw [hy₀_eq]; exact hden0
      refine (hnum.fun_div hden hden_u0).congr_deriv ?_
      rw [hy₀_eq]; field_simp [hU_tot_ne, hden0]; ring
    have hBu_mod_hd : HasDerivAt Bu_mod
        (-8 * (1 - y₀ ^ 2) / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 2)) u₀ := by
      have hnum := hη_hd.const_mul 4
      have hden := ((hasDerivAt_const u₀ (1 : ℝ)).fun_add hη2_hd).const_mul U_tot
      have hden_u0 : U_tot * (1 + η u₀ ^ 2) ≠ 0 := by
        rw [hy₀_eq]; exact mul_ne_zero hU_tot_ne hden0
      refine (hnum.fun_div hden hden_u0).congr_deriv ?_
      rw [hy₀_eq]; field_simp [hU_tot_ne, hden0]; ring
    have hdP_val : deriv (fun u => S.horizonOrbitNormSq3 (σ_u u)) u₀ =
        8 * y₀ / (1 + y₀ ^ 2) ^ 2 := by
      rw [hP_ev.deriv_eq]; exact hP_mod_hd.deriv
    have hdBu_val : deriv (fun u => S.horizonTwistMeridional3 (σ_u u)) u₀ =
        -8 * (1 - y₀ ^ 2) / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 2) := by
      rw [hBu_ev.deriv_eq]; exact hBu_mod_hd.deriv
    rw [hdP_val, hdBu_val, hσ_u₀,
        hP_reg w₀ hw₀, hBu_reg w₀ hw₀, hBφ_reg w₀ hw₀] at heqn
    have h1my0_ne : 1 - y₀ ^ 2 ≠ 0 := by
      intro h0
      have hP0 := hP_reg w₀ hw₀
      change S.horizonOrbitNormSq3 w₀ = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) at hP0
      rw [h0, mul_zero, zero_div] at hP0
      exact (ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hw₀)) hP0
    change 2 * S.horizonRedshiftCoeff3 w₀ * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) +
      (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2) ^ 2 +
      (4 * y₀ / (U_tot * (1 + y₀ ^ 2))) ^ 2 * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) ^ 2 -
      (4 * y₀ / (U_tot * (1 + y₀ ^ 2))) * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) *
        (8 * y₀ / (1 + y₀ ^ 2) ^ 2) -
      (-8 * (1 - y₀ ^ 2) / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 2)) *
        (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) ^ 2 = 0 at heqn
    apply eq_div_of_mul_eq (mul_ne_zero hU_tot_ne (pow_ne_zero 3 hden0))
    have hk_term : (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2) ^ 2 =
        16 * (1 - y₀ ^ 2) ^ 2 / (1 + y₀ ^ 2) ^ 4 := by
      have h1 : (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2) ^ 2 =
          k ^ 2 * (16 * (1 - y₀ ^ 2) ^ 2 / (1 + y₀ ^ 2) ^ 4) := by
        field_simp [hden0]; ring
      rw [h1, hk_sq, one_mul]
    rw [hk_term] at heqn
    have hclear :
        (2 * S.horizonRedshiftCoeff3 w₀ * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) +
          16 * (1 - y₀ ^ 2) ^ 2 / (1 + y₀ ^ 2) ^ 4 +
          (4 * y₀ / (U_tot * (1 + y₀ ^ 2))) ^ 2 * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) ^ 2 -
          (4 * y₀ / (U_tot * (1 + y₀ ^ 2))) * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) *
            (8 * y₀ / (1 + y₀ ^ 2) ^ 2) -
          (-8 * (1 - y₀ ^ 2) / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 2)) *
            (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) ^ 2) *
        ((1 + y₀ ^ 2) ^ 4) =
        2 * (1 - y₀ ^ 2) *
          (S.horizonRedshiftCoeff3 w₀ * (U_tot * (1 + y₀ ^ 2) ^ 3) -
            4 * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3)) := by
      field_simp [hU_tot_ne, hden0]; ring
    rw [heqn, zero_mul] at hclear
    have h2_ne : 2 * (1 - y₀ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero h1my0_ne
    have hfac0 := (mul_eq_zero.mp hclear.symm).resolve_left h2_ne
    change S.horizonRedshiftCoeff3 w₀ * (U_tot * (1 + y₀ ^ 2) ^ 3) =
      4 * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3)
    linarith [hfac0]
  -- Extend `P_H`, `B_φ`, `ω_H`, `g_S`, and `A` from `S.regSphere3` to all of `unitSphere3`!
  have hy_cont_sph : ContinuousOn y_S unitSphere3 :=
    hy_cd.continuousOn.mono fun _ hw => hsph_ext hw
  have hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) := by
    apply S.eq_on_unitSphere3_of_eq_on_regSphere3
    · have hP_cd_sh : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonOrbitNormSq3 S.sphereShell3 := by
        unfold horizonOrbitNormSq3 quadForm3 bilinForm3
        exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          (((coordCLM3 i).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3).mul
            (S.contDiffOn_sphereMetric3 i j)).mul
            ((coordCLM3 j).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3)
      exact hP_cd_sh.continuousOn.mono S.unitSphere3_sub_sphereShell3
    · exact (continuousOn_const.mul (continuousOn_const.sub (hy_cont_sph.pow 2))).div
        (continuousOn_const.add (hy_cont_sph.pow 2)) fun w _ => hy_den_ne w
    · exact hP_reg
  have hZ_zero_iff : ∀ w ∈ unitSphere3,
      S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1) := by
    intro w hw
    have hP_eq := hP_sph w hw
    have hP0_iff : S.sphereGen3 w = 0 ↔ S.horizonOrbitNormSq3 w = 0 := by
      constructor
      · intro hZ0
        unfold horizonOrbitNormSq3 quadForm3 bilinForm3
        rw [hZ0]; simp
      · intro hP0
        by_contra hne
        exact (ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 ⟨hw, hne⟩)) hP0
    rw [hP0_iff, hP_eq, div_eq_zero_iff]
    constructor
    · intro h
      have hm := h.resolve_right (hy_den_ne w)
      have h1my : 1 - y_S w ^ 2 = 0 := (mul_eq_zero.mp hm).resolve_left hU_tot_ne
      exact sq_eq_one_iff.mp (by linarith)
    · intro h
      left
      have hsq : y_S w ^ 2 = 1 := sq_eq_one_iff.mpr h
      rw [hsq, sub_self, mul_zero]
  have hBφ_sph : ∀ w ∈ unitSphere3,
      S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2 := by
    apply S.eq_on_unitSphere3_of_eq_on_regSphere3
    · exact S.contDiffOn_horizonTwistAxial3.continuousOn.mono S.unitSphere3_sub_outwardShell3
    · exact (continuousOn_const.mul (continuousOn_const.sub (hy_cont_sph.pow 2))).div
        ((continuousOn_const.add (hy_cont_sph.pow 2)).pow 2)
        fun w _ => pow_ne_zero 2 (hy_den_ne w)
    · exact hBφ_reg
  have htp_cd : ∀ X_3 : Vec3, ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => tangProj3 w X_3) := by
    intro X_3
    unfold tangProj3
    exact contDiff_const.sub
      ((ContDiff.sum fun i _ =>
        (coordCLM3 i).contDiff.mul contDiff_const).smul contDiff_id)
  have htp_cont : ∀ X_3 : Vec3, Continuous (fun w : Vec3 => tangProj3 w X_3) :=
    fun X_3 => (htp_cd X_3).continuous
  have hfdy_tp_cont : ∀ X_3 : Vec3,
      ContinuousOn (fun w : Vec3 => fderiv ℝ y_S w (tangProj3 w X_3)) unitSphere3 := by
    intro X_3
    have hext_open : IsOpen (exteriorBall3 (1 / 2 : ℝ)) :=
      (isOpen_Ioi (a := (1 / 2 : ℝ) ^ 2)).preimage contDiff_euclidNormSq3.continuous
    have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ y_S) (exteriorBall3 (1 / 2 : ℝ)) :=
      hy_cd.fderiv_of_isOpen hext_open (by simp)
    exact (hfd_cd.continuousOn.mono fun _ hw => hsph_ext hw).clm_apply
      (htp_cont X_3).continuousOn
  have hbil_tp_cont : ∀ X_3 : Vec3,
      ContinuousOn
        (fun w : Vec3 => bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (tangProj3 w X_3))
        unitSphere3 := by
    intro X_3
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (tangProj3 w X_3))
        S.sphereShell3 := by
      unfold bilinForm3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((coordCLM3 i).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3).mul
          (S.contDiffOn_sphereMetric3 i j)).mul
          (((coordCLM3 j).contDiff.comp (htp_cd X_3)).contDiffOn)
    exact hcd.continuousOn.mono S.unitSphere3_sub_sphereShell3
  have hω_sph : ∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
      S.horizonTwistForm3 w X_3 =
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 := by
    intro w₀ hw₀ X_3 hX
    have htp0 : tangProj3 w₀ X_3 = X_3 := tangProj3_eq_self_of_orth hX
    rw [← htp0]
    refine S.eq_on_unitSphere3_of_eq_on_regSphere3
      (F₁ := fun w => S.horizonTwistForm3 w (tangProj3 w X_3))
      (F₂ := fun w =>
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w (tangProj3 w X_3)) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (tangProj3 w X_3))
      ?_ ?_ ?_ w₀ hw₀
    · change ContinuousOn
        ((fun q : Vec3 × Vec3 => S.horizonTwistForm3 q.1 q.2) ∘
          fun w : Vec3 => (w, tangProj3 w X_3)) unitSphere3
      exact S.contDiffOn_horizonTwistForm3_joint.continuousOn.comp
        (continuousOn_id.prodMk (htp_cont X_3).continuousOn)
        fun w hw => ⟨S.unitSphere3_sub_outwardShell3 hw, trivial⟩
    · refine ContinuousOn.add ?_ ?_
      · exact (((continuousOn_const.mul hy_cont_sph).div
          (continuousOn_const.add (hy_cont_sph.pow 2)) fun w _ => hy_den_ne w).neg).mul
          (hfdy_tp_cont X_3)
      · exact (continuousOn_const.div
          (continuousOn_const.mul (continuousOn_const.add (hy_cont_sph.pow 2)))
          fun w _ => mul_ne_zero hU_tot_ne (hy_den_ne w)).mul (hbil_tp_cont X_3)
    · intro w hw
      exact hω_reg w hw (tangProj3 w X_3) (tangProj3_orth hw.1 X_3)
  have hgS_sph : ∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ i : Fin 3, w i * X_3 i) = 0 →
      4 * U_tot * (1 - y_S w ^ 2) * quadForm3 (S.sphereMetric3 w) X_3 =
        (1 + y_S w ^ 2) *
          (U_tot ^ 2 * (fderiv ℝ y_S w X_3) ^ 2 +
            4 * (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3) ^ 2) := by
    intro w₀ hw₀ X_3 hX
    have htp0 : tangProj3 w₀ X_3 = X_3 := tangProj3_eq_self_of_orth hX
    rw [← htp0]
    refine S.eq_on_unitSphere3_of_eq_on_regSphere3
      (F₁ := fun w => 4 * U_tot * (1 - y_S w ^ 2) *
        quadForm3 (S.sphereMetric3 w) (tangProj3 w X_3))
      (F₂ := fun w => (1 + y_S w ^ 2) *
        (U_tot ^ 2 * (fderiv ℝ y_S w (tangProj3 w X_3)) ^ 2 +
          4 * (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (tangProj3 w X_3)) ^ 2))
      ?_ ?_ ?_ w₀ hw₀
    · have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : Vec3 => quadForm3 (S.sphereMetric3 w) (tangProj3 w X_3)) S.sphereShell3 := by
        unfold quadForm3 bilinForm3
        exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          ((((coordCLM3 i).contDiff.comp (htp_cd X_3)).contDiffOn).mul
            (S.contDiffOn_sphereMetric3 i j)).mul
            (((coordCLM3 j).contDiff.comp (htp_cd X_3)).contDiffOn)
      exact (continuousOn_const.mul (continuousOn_const.sub (hy_cont_sph.pow 2))).mul
        (hq_cd.continuousOn.mono S.unitSphere3_sub_sphereShell3)
    · exact (continuousOn_const.add (hy_cont_sph.pow 2)).mul
        ((continuousOn_const.mul ((hfdy_tp_cont X_3).pow 2)).add
          (continuousOn_const.mul ((hbil_tp_cont X_3).pow 2)))
    · intro w hw
      exact hgS_reg w hw (tangProj3 w X_3) (tangProj3_orth hw.1 X_3)
  have hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3) := by
    apply S.eq_on_unitSphere3_of_eq_on_regSphere3
    · exact S.contDiffOn_horizonRedshiftCoeff3.continuousOn.mono S.unitSphere3_sub_outwardShell3
    · exact (continuousOn_const.mul
        (((hy_cont_sph.pow 4).add (continuousOn_const.mul (hy_cont_sph.pow 2))).sub
          continuousOn_const)).div
        (continuousOn_const.mul ((continuousOn_const.add (hy_cont_sph.pow 2)).pow 3))
        fun w _ => mul_ne_zero hU_tot_ne (pow_ne_zero 3 (hy_den_ne w))
    · exact hA_reg
  exact ⟨U_H, y_S, U_tot, k, u_south, u_north,
    hU_tot_pos, hk_pm, hU_cd, hU_hd, fun _ => rfl, hy_cd, hy_flow, hy_bounds,
    hu_south, hZ_south, hy_south,
    hu_north, hZ_north, hy_north,
    hP_sph, hZ_zero_iff, hBu_reg, hBφ_sph, hω_sph, hgS_sph, hA_sph⟩

end RotatingDegenerateVacuumExterior4
end TruthMines.DegenerateErgoregionKillingExtension
