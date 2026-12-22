module

public import TruthMines.DegenerateErgoregionKillingExtension.HorizonNHEKProfiles4

/-!
# Corotating Geodesic-Jet Pullback, Global Clopen NHEK Gluing, and Exact `κ = 0` Horizon Profiles

Connects the local Kunduri–Lucietti ODE integration and corotating horizon Ricci jet evaluation in
`HorizonNHEKProfiles4` to the ambient pure-vacuum equation `Ric(g) = 0` of any smooth (`C^∞`,
non-analytic) 4D stationary exterior `S : RotatingDegenerateVacuumExterior4`, gluing the resulting
polynomial profiles across the path-connected regular horizon locus `S.regSphere3` and determining
all parameters at the south and north Bochner poles to establish exact Near-Horizon Extremal Kerr
(`NHEK`) horizon profiles across all of `unitSphere3`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Reusable 3D smooth local inverse wrapper -/

lemma det_clm3_ne_zero_of_ker_trivial (L : Vec3 →L[ℝ] Vec3)
    (hinj : ∀ v : Vec3, L v = 0 → v = 0) :
    ((L : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
  have hker : LinearMap.ker (L : Vec3 →ₗ[ℝ] Vec3) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact hinj
  have hisu : IsUnit (L : Vec3 →ₗ[ℝ] Vec3) :=
    (LinearMap.isUnit_iff_ker_eq_bot (L : Vec3 →ₗ[ℝ] Vec3)).mpr hker
  exact (LinearMap.isUnit_iff_isUnit_det (L : Vec3 →ₗ[ℝ] Vec3)).mp hisu |>.ne_zero

/-- Smooth (`C^∞`) 3D Inverse Function Theorem on open sets of `Vec3`: if `F` is `C^∞` on open `U`
and `fderiv ℝ F x₀` has nonzero determinant at `x₀ ∈ U`, then `F` admits a `C^∞` local two-sided
inverse `G` between open neighborhoods `U' ⊆ U` of `x₀` and `V'` of `F x₀`. -/
lemma exists_smooth_local_inverse3 {U : Set Vec3} (hU : IsOpen U)
    {F : Vec3 → Vec3} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {x₀ : Vec3} (hx₀ : x₀ ∈ U)
    (hdet : ((fderiv ℝ F x₀ : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0) :
    ∃ (U' V' : Set Vec3) (G : Vec3 → Vec3),
      IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧
      IsOpen V' ∧ F x₀ ∈ V' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V' ∧
      MapsTo F U' V' ∧ MapsTo G V' U' ∧
      (∀ x ∈ U', G (F x) = x) ∧
      (∀ y ∈ V', F (G y) = y) := by
  have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F x₀ := hF.contDiffAt (hU.mem_nhds hx₀)
  have hF_diff : DifferentiableAt ℝ F x₀ :=
    (hF_at.of_le (by simp)).differentiableAt one_ne_zero
  let L₀ : Vec3 ≃L[ℝ] Vec3 := (fderiv ℝ F x₀).toContinuousLinearEquivOfDetNeZero hdet
  have hF_hd : HasFDerivAt F (L₀ : Vec3 →L[ℝ] Vec3) x₀ := by
    dsimp only [L₀]
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hF_diff.hasFDerivAt
  let e := hF_at.toOpenPartialHomeomorph F hF_hd (by simp)
  have he_coe : (e : Vec3 → Vec3) = F :=
    hF_at.toOpenPartialHomeomorph_coe hF_hd (by simp)
  have hx₀_src : x₀ ∈ e.source :=
    hF_at.mem_toOpenPartialHomeomorph_source hF_hd (by simp)
  have hy₀_tgt : F x₀ ∈ e.target :=
    hF_at.image_mem_toOpenPartialHomeomorph_target hF_hd (by simp)
  have hsymm_x₀ : e.symm (F x₀) = x₀ := by
    have h1 := e.left_inv hx₀_src
    rwa [he_coe] at h1
  let V' : Set Vec3 :=
    {y ∈ e.target |
      e.symm y ∈ U ∧
      ((fderiv ℝ F (e.symm y) : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0}
  have hV'_open : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hy_tgt, hy_U, hy_det⟩
    have hsc : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy_tgt)
    have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
      hF.fderiv_of_isOpen hU (by simp)
    have hcomp_ca : ContinuousAt
        (fun z => (fderiv ℝ F (e.symm z) : Vec3 →ₗ[ℝ] Vec3).det) y :=
      (RotatingDegenerateVacuumExterior4.continuous_det_clm3.continuousAt.comp
        (hfd_cd.continuousOn.continuousAt (hU.mem_nhds hy_U))).comp hsc
    filter_upwards [e.open_target.mem_nhds hy_tgt,
      hsc.preimage_mem_nhds (hU.mem_nhds hy_U),
      hcomp_ca.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hy_det)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have hy₀_V' : F x₀ ∈ V' := by
    refine ⟨hy₀_tgt, ?_, ?_⟩
    · rw [hsymm_x₀]; exact hx₀
    · rw [hsymm_x₀]; exact hdet
  have hsymm_cd : ContDiffOn ℝ (⊤ : ℕ∞) e.symm V' := by
    intro y hy
    refine (e.contDiffAt_symm hy.1
      (f₀' := (fderiv ℝ F (e.symm y)).toContinuousLinearEquivOfDetNeZero hy.2.2) ?_ ?_).contDiffWithinAt
    · rw [he_coe, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (((hF.contDiffAt (hU.mem_nhds hy.2.1)).of_le
        (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    · rw [he_coe]
      exact hF.contDiffAt (hU.mem_nhds hy.2.1)
  let U' : Set Vec3 := (e.source ∩ U) ∩ F ⁻¹' V'
  have hU'_open' : IsOpen U' := by
    have h1 : IsOpen (U ∩ F ⁻¹' V') :=
      hF.continuousOn.isOpen_inter_preimage hU hV'_open
    have heq : U' = e.source ∩ (U ∩ F ⁻¹' V') := by
      ext x; simp only [U', Set.mem_inter_iff, and_assoc]
    rw [heq]
    exact e.open_source.inter h1
  refine ⟨U', V', e.symm, hU'_open', ⟨⟨hx₀_src, hx₀⟩, hy₀_V'⟩,
    fun x hx => hx.1.2, hV'_open, hy₀_V', hsymm_cd,
    fun x hx => hx.2,
    fun y hy => ⟨⟨e.map_target hy.1, hy.2.1⟩, ?_⟩,
    fun x hx => by have h1 := e.left_inv hx.1.1; rwa [he_coe] at h1,
    fun y hy => by have h1 := e.right_inv hy.1; rwa [he_coe] at h1⟩
  have hr : F (e.symm y) = y := by
    have h1 := e.right_inv hy.1
    rwa [he_coe] at h1
  change F (e.symm y) ∈ V'
  rwa [hr]

namespace RotatingDegenerateVacuumExterior4

/-! ### 2. Quadratic transverse geodesic jet `transverseJet4` -/

/-- Initial acceleration vector `a₂(w) = -Γ(p_H(w))(L(w), L(w))` canceling geodesic acceleration
at `R = 0`. -/
def transverseAccel2 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : Vec4 :=
  fun σ =>
    - ∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 S.g (S.horizonEmbed4 w) σ μ ν *
          S.outwardNull4 w μ * S.outwardNull4 w ν

/-- Algebraic quadratic transverse geodesic jet
`γ_w(R) = p_H(w) + R • L(w) + (½ R²) • a₂(w)`. -/
def transverseJet4 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) (R : ℝ) : Vec4 :=
  S.horizonEmbed4 w + R • S.outwardNull4 w + ((1 / 2 : ℝ) * R ^ 2) • S.transverseAccel2 w

lemma contDiffOn_transverseAccel2 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.transverseAccel2 S.outwardShell3 := by
  rw [contDiffOn_pi]
  intro σ
  unfold transverseAccel2
  have hemb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 S.outwardShell3 :=
    S.contDiffOn_horizonEmbed4.mono S.outwardShell3_sub_sphereShell3
  have hemb_maps : MapsTo S.horizonEmbed4 S.outwardShell3 (stationaryCylinder4 S.Ω₃) := fun w hw =>
    S.W_col_sub (S.horizonEmbed4_maps_collar (S.outwardShell3_sub_sphereShell3 hw))
  have hchr_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 S.g x σ μ ν) (stationaryCylinder4 S.Ω₃) :=
    fun μ ν => contDiffOn_christoffel4 S.vacuum.open_domain S.vacuum.smooth
      (fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg) σ μ ν
  refine ContDiffOn.neg (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
  have hLμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => S.outwardNull4 w μ) S.outwardShell3 :=
    (coordCLM4 μ).contDiff.comp_contDiffOn S.contDiffOn_outwardNull4
  have hLν : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => S.outwardNull4 w ν) S.outwardShell3 :=
    (coordCLM4 ν).contDiff.comp_contDiffOn S.contDiffOn_outwardNull4
  exact (((hchr_cd μ ν).comp hemb_cd hemb_maps).mul hLμ).mul hLν

lemma contDiffOn_transverseJet4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => S.transverseJet4 p.1 p.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) := by
  unfold transverseJet4
  have hf1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => p.1)
      (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) := contDiff_fst.contDiffOn
  have hf2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ => p.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) := contDiff_snd.contDiffOn
  have hm1 : MapsTo (fun p : Vec3 × ℝ => p.1)
      (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) S.outwardShell3 := fun _ hp => hp.1
  have hemb := (S.contDiffOn_horizonEmbed4.mono S.outwardShell3_sub_sphereShell3).comp hf1 hm1
  have hL := S.contDiffOn_outwardNull4.comp hf1 hm1
  have ha2 := S.contDiffOn_transverseAccel2.comp hf1 hm1
  exact (hemb.add (hf2.smul hL)).add ((contDiffOn_const.mul (hf2.pow 2)).smul ha2)

lemma transverseJet4_zero (S : RotatingDegenerateVacuumExterior4) (w : Vec3) :
    S.transverseJet4 w 0 = S.horizonEmbed4 w := by
  unfold transverseJet4
  ext μ; simp

lemma hasDerivAt_transverseJet4_coord (S : RotatingDegenerateVacuumExterior4)
    (w : Vec3) (R : ℝ) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => S.transverseJet4 w s μ)
      (S.outwardNull4 w μ + R * S.transverseAccel2 w μ) R := by
  unfold transverseJet4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun s : ℝ => S.horizonEmbed4 w μ + s * S.outwardNull4 w μ)
      (S.outwardNull4 w μ) R := by
    simpa using ((hasDerivAt_id' R).mul_const (S.outwardNull4 w μ)).const_add (S.horizonEmbed4 w μ)
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * R) R := by
    have heq : (fun s : ℝ => s ^ 2) = fun s : ℝ => s * s := by ext s; ring
    rw [heq]; convert (hasDerivAt_id' R).fun_mul (hasDerivAt_id' R) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * S.transverseAccel2 w μ)
      (R * S.transverseAccel2 w μ) R := by
    convert (hsq.const_mul (1 / 2 : ℝ)).mul_const (S.transverseAccel2 w μ) using 1; ring
  exact h1.fun_add h2

lemma deriv_transverseJet4_coord (S : RotatingDegenerateVacuumExterior4)
    (w : Vec3) (R : ℝ) (μ : Fin 4) :
    deriv (fun s : ℝ => S.transverseJet4 w s μ) R =
      S.outwardNull4 w μ + R * S.transverseAccel2 w μ :=
  (S.hasDerivAt_transverseJet4_coord w R μ).deriv

lemma geodesicAccel4_transverseJet4_zero (S : RotatingDegenerateVacuumExterior4) (w : Vec3) :
    geodesicAccel4 S.g (S.transverseJet4 w) 0 = 0 := by
  ext σ
  unfold geodesicAccel4
  simp_rw [S.deriv_transverseJet4_coord w _ _, S.transverseJet4_zero]
  have h2 : HasDerivAt (fun t : ℝ => S.outwardNull4 w σ + t * S.transverseAccel2 w σ)
      (S.transverseAccel2 w σ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (S.transverseAccel2 w σ)).const_add
      (S.outwardNull4 w σ)
  rw [h2.deriv]
  simp only [zero_mul, add_zero, Pi.zero_apply]
  unfold transverseAccel2
  ring

/-! ### 3. Intrinsic horizon redshift and twist profiles and `S¹`-equivariance -/

lemma isKillingField_orientedGen4 (S : RotatingDegenerateVacuumExterior4) :
    IsKillingField4 S.orientedGen4 S.g (stationaryCylinder4 S.W_col) := by
  have hT_sub : stationaryCylinder4 S.W_col ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.W_col_sub hx
  have hT : IsKillingField4 stationaryVec4 S.g (stationaryCylinder4 S.W_col) :=
    ⟨fun μ => (S.stationary_killing.smooth μ).mono hT_sub,
     fun x hx μ ν => S.stationary_killing.killing x (hT_sub hx) μ ν⟩
  have hZ : IsKillingField4 S.Z_col S.g (stationaryCylinder4 S.W_col) :=
    S.periodic_collar_flow.killing
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  refine ⟨fun μ => ?_, fun x hx μ ν => ?_⟩
  · unfold orientedGen4 rawGen4
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact contDiffOn_const.mul ((hT.smooth μ).sub (contDiffOn_const.mul (hZ.smooth μ)))
  · have hT_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => stationaryVec4 y ρ) x :=
      fun _ => differentiableAt_const _
    have hZ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => S.Z_col y ρ) x := fun ρ =>
      (((hZ.smooth ρ).contDiffAt (hU_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlin : lieDerivMetric4 S.orientedGen4 S.g x μ ν =
        S.ε_K * lieDerivMetric4 stationaryVec4 S.g x μ ν -
          S.ε_K * S.Ω_rot * lieDerivMetric4 S.Z_col S.g x μ ν := by
      unfold lieDerivMetric4 orientedGen4 rawGen4
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hp : ∀ k ρ : Fin 4,
          pderiv4 k (fun y => S.ε_K * (stationaryVec4 y ρ - S.Ω_rot * S.Z_col y ρ)) x =
            S.ε_K * pderiv4 k (fun y => stationaryVec4 y ρ) x -
              S.ε_K * S.Ω_rot * pderiv4 k (fun y => S.Z_col y ρ) x := by
        intro k ρ
        have hsub_d : DifferentiableAt ℝ
            (fun y => stationaryVec4 y ρ - S.Ω_rot * S.Z_col y ρ) x :=
          (hT_d ρ).fun_sub ((hZ_d ρ).const_mul S.Ω_rot)
        rw [pderiv4_const_mul hsub_d S.ε_K k,
            pderiv4_sub (hT_d ρ) ((hZ_d ρ).const_mul S.Ω_rot) k,
            pderiv4_const_mul (hZ_d ρ) S.Ω_rot k]
        ring
      simp_rw [hp]
      simp only [Fin.sum_univ_four]
      ring
    rw [hlin, hT.killing x hx μ ν, hZ.killing x hx μ ν]
    ring

lemma pderiv4_killingNorm_orientedGen4_horizon (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) (ν : Fin 4) :
    pderiv4 ν (killingNorm4 S.orientedGen4 S.g) (S.horizonEmbed4 w) = 0 := by
  let p := S.horizonEmbed4 w
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hp_hor : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hw
  have hU_sub : stationaryCylinder4 S.W_col ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.W_col_sub hx
  have hg_col : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.W_col) :=
    ⟨isOpen_stationaryCylinder4 S.W_col_open,
     fun a b => (S.vacuum.smooth a b).mono hU_sub,
     fun x hx => S.vacuum.lorentzian x (hU_sub hx)⟩
  have hlow := covDerivVec4_self_killing_lower hg_col S.isKillingField_orientedGen4 hp_col ν
  -- `covDerivVec4 S.g S.orientedGen4 S.orientedGen4 p = S.ε_K^2 • covDerivVec4 S.g S.rawGen4 S.rawGen4 p = 0`
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  have hraw_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun y => S.rawGen4 y σ) p := fun σ => by
    unfold rawGen4
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (differentiableAt_const _).fun_sub
      ((((S.periodic_collar_flow.killing.smooth σ).contDiffAt (hU_open.mem_nhds hp_col)).of_le
        (by simp)).differentiableAt one_ne_zero |>.const_mul S.Ω_rot)
  have hcov_eq : ∀ σ : Fin 4,
      covDerivVec4 S.g S.orientedGen4 S.orientedGen4 p σ =
        S.ε_K ^ 2 * covDerivVec4 S.g S.rawGen4 S.rawGen4 p σ := by
    intro σ
    unfold covDerivVec4 covDerivAlongVec4 orientedGen4
    simp only [Pi.smul_apply, smul_eq_mul]
    have hp_smul : ∀ μ : Fin 4,
        pderiv4 μ (fun y => S.ε_K * S.rawGen4 y σ) p =
          S.ε_K * pderiv4 μ (fun y => S.rawGen4 y σ) p :=
      fun μ => pderiv4_const_mul (hraw_d σ) S.ε_K μ
    simp_rw [hp_smul]
    simp only [Fin.sum_univ_four]
    ring
  have hdeg := S.generator_degenerate_zero_gravity p hp_hor
  have hcov0 : ∀ σ : Fin 4, covDerivVec4 S.g S.orientedGen4 S.orientedGen4 p σ = 0 := by
    intro σ
    rw [hcov_eq σ]
    have h0 : covDerivVec4 S.g S.rawGen4 S.rawGen4 p σ = 0 :=
      congr_fun hdeg σ
    rw [h0, mul_zero]
  simp_rw [hcov0, mul_zero, Finset.sum_const_zero] at hlow
  linarith

/-- Intrinsic horizon redshift profile `A(w) = -½ (D²(g(K̃, K̃)))(L, L)` on `S.outwardShell3`
such that `g(K̃, K̃)(γ_w(R)) = -A(w) R² + O(R³)` along `ℋ`. -/
def horizonRedshiftCoeff3 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    S.outwardNull4 w μ * S.outwardNull4 w ν *
      pderiv4 μ (pderiv4 ν (killingNorm4 S.orientedGen4 S.g)) (S.horizonEmbed4 w)

lemma contDiffOn_killingNorm_orientedGen4 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 S.orientedGen4 S.g) (stationaryCylinder4 S.W_col) := by
  unfold killingNorm4 quadForm4 bilinForm4
  have hU_sub : stationaryCylinder4 S.W_col ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.W_col_sub hx
  have hK := S.isKillingField_orientedGen4.smooth
  exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((hK μ).mul ((S.vacuum.smooth μ ν).mono hU_sub)).mul (hK ν)

lemma contDiffOn_horizonRedshiftCoeff3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonRedshiftCoeff3 S.outwardShell3 := by
  unfold horizonRedshiftCoeff3
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  have hemb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 S.outwardShell3 :=
    S.contDiffOn_horizonEmbed4.mono S.outwardShell3_sub_sphereShell3
  have hemb_maps : MapsTo S.horizonEmbed4 S.outwardShell3 (stationaryCylinder4 S.W_col) :=
    fun _ hw => S.horizonEmbed4_maps_collar (S.outwardShell3_sub_sphereShell3 hw)
  refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_)
  have hLμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => S.outwardNull4 w μ) S.outwardShell3 :=
    (coordCLM4 μ).contDiff.comp_contDiffOn S.contDiffOn_outwardNull4
  have hLν : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => S.outwardNull4 w ν) S.outwardShell3 :=
    (coordCLM4 ν).contDiff.comp_contDiffOn S.contDiffOn_outwardNull4
  have hdd : ContDiffOn ℝ (⊤ : ℕ∞)
      (pderiv4 μ (pderiv4 ν (killingNorm4 S.orientedGen4 S.g)))
      (stationaryCylinder4 S.W_col) :=
    contDiffOn_pderiv4_top μ hU_open
      (contDiffOn_pderiv4_top ν hU_open S.contDiffOn_killingNorm_orientedGen4)
  exact (hLμ.mul hLν).mul (hdd.comp hemb_cd hemb_maps)

lemma second_deriv_killingNorm_orientedGen4_along_curve (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) {γ : ℝ → Vec4} {δ : ℝ} (hδ : 0 < δ)
    (hγ_cd : ContDiffOn ℝ 2 γ (Metric.ball 0 δ))
    (hγ_0 : γ 0 = S.horizonEmbed4 w)
    (hγ_d0 : ∀ μ : Fin 4, deriv (fun s => γ s μ) 0 = S.outwardNull4 w μ) :
    deriv (deriv (fun s : ℝ => killingNorm4 S.orientedGen4 S.g (γ s))) 0 =
      -2 * S.horizonRedshiftCoeff3 w := by
  let f : Vec4 → ℝ := killingNorm4 S.orientedGen4 S.g
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hU_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hp_col : S.horizonEmbed4 w ∈ Ucol :=
    S.horizonEmbed4_maps_collar (S.unitSphere3_sub_sphereShell3 hw)
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f Ucol := S.contDiffOn_killingNorm_orientedGen4
  have hγ_cont : ContinuousAt γ 0 :=
    (hγ_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
  have hpre : γ ⁻¹' Ucol ∈ nhds (0 : ℝ) := by
    apply hγ_cont.preimage_mem_nhds
    rw [hγ_0]; exact hU_open.mem_nhds hp_col
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hpre)
  have hγ_coord_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun s => γ s μ) (Metric.ball 0 r) :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn
      (hγ_cd.mono fun s hs => (hr_sub hs).1)
  have hderiv_1 : ∀ s ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t => f (γ t))
        (∑ ν : Fin 4, deriv (fun t => γ t ν) s * pderiv4 ν f (γ s)) s := by
    intro s hs
    have hγs : γ s ∈ Ucol := (hr_sub hs).2
    have hf_d : DifferentiableAt ℝ f (γ s) :=
      (((hf_cd.contDiffAt (hU_open.mem_nhds hγs)).of_le (by simp)).differentiableAt one_ne_zero)
    refine hasDerivAt_comp_vec4_curve hf_d fun ν => ?_
    exact ((((hγ_coord_cd ν).contDiffAt (Metric.isOpen_ball.mem_nhds hs)).of_le
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hev_1 : deriv (fun t => f (γ t)) =ᶠ[nhds 0]
      fun s => ∑ ν : Fin 4, deriv (fun t => γ t ν) s * pderiv4 ν f (γ s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with s hs
    exact (hderiv_1 s hs).deriv
  rw [hev_1.deriv_eq]
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
  have hd_term : ∀ ν : Fin 4,
      HasDerivAt (fun s => deriv (fun t => γ t ν) s * pderiv4 ν f (γ s))
        (∑ μ : Fin 4, S.outwardNull4 w μ * S.outwardNull4 w ν *
          pderiv4 μ (pderiv4 ν f) (S.horizonEmbed4 w)) 0 := by
    intro ν
    have hγ'_cd : ContDiffAt ℝ 1 (deriv (fun t => γ t ν)) 0 := by
      have hca := (hγ_coord_cd ν).contDiffAt (Metric.isOpen_ball.mem_nhds h0_ball)
      have heq_d : deriv (fun t => γ t ν) = fun s => fderiv ℝ (fun t => γ t ν) s 1 := by
        ext s; rfl
      rw [heq_d]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hca.fderiv_right (m := 1) (by norm_num))
    have hγ'_hd : HasDerivAt (deriv (fun t => γ t ν))
        (deriv (deriv (fun t => γ t ν)) 0) 0 :=
      (hγ'_cd.differentiableAt one_ne_zero).hasDerivAt
    have hpf_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 ν f) Ucol :=
      contDiffOn_pderiv4_top ν hU_open hf_cd
    have hpf_d : DifferentiableAt ℝ (pderiv4 ν f) (γ 0) := by
      rw [hγ_0]
      exact (((hpf_cd.contDiffAt (hU_open.mem_nhds hp_col)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hpf_comp : HasDerivAt (fun s => pderiv4 ν f (γ s))
        (∑ μ : Fin 4, S.outwardNull4 w μ * pderiv4 μ (pderiv4 ν f) (S.horizonEmbed4 w)) 0 := by
      have hc := hasDerivAt_comp_vec4_curve hpf_d fun μ => by
        have hd := ((((hγ_coord_cd μ).contDiffAt (Metric.isOpen_ball.mem_nhds h0_ball)).of_le
          (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
        rwa [hγ_d0 μ] at hd
      rwa [hγ_0] at hc
    have hprod := hγ'_hd.fun_mul hpf_comp
    refine hprod.congr_deriv ?_
    rw [hγ_0, S.pderiv4_killingNorm_orientedGen4_horizon hw ν, hγ_d0 ν, mul_zero, zero_add,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  have hsum_hd := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ => hd_term ν
  rw [hsum_hd.deriv, Finset.sum_comm]
  unfold horizonRedshiftCoeff3
  dsimp only [f]
  ring

lemma horizonRedshiftCoeff3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ unitSphere3) :
    S.horizonRedshiftCoeff3 (S.sphereFlow3 α w) = S.horizonRedshiftCoeff3 w := by
  let p := S.horizonEmbed4 w
  let L := S.outwardNull4 w
  let w' := S.sphereFlow3 α w
  have hw' : w' ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 α hw
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  let γ₁ : ℝ → Vec4 := fun s => p + s • L
  have hγ₁_cd : ContDiff ℝ (⊤ : ℕ∞) γ₁ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ₁_0 : γ₁ 0 = p := by simp [γ₁]
  have hγ₁_d0 : ∀ μ : Fin 4, deriv (fun s => γ₁ s μ) 0 = L μ := by
    intro μ
    have hd : HasDerivAt (fun s : ℝ => p μ + s * L μ) (L μ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (L μ)).const_add (p μ)
    exact hd.deriv
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hγ₁_cd.continuous.continuousAt.preimage_mem_nhds (by rw [hγ₁_0]; exact hU_open.mem_nhds hp_col))
  let γ₂ : ℝ → Vec4 := fun s => S.Φ_col α (γ₁ s)
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.Φ_col α) (stationaryCylinder4 S.W_col) := by
    rw [contDiffOn_pi]
    intro μ
    exact (S.periodic_collar_flow.flow_smooth μ).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
  have hγ₂_cd : ContDiffOn ℝ 2 γ₂ (Metric.ball 0 δ) :=
    (hΦ_cd.comp (hγ₁_cd.contDiffOn) hδ_sub).of_le (by simp)
  have hγ₂_0 : γ₂ 0 = S.horizonEmbed4 w' := by
    dsimp only [γ₂]; rw [hγ₁_0]; exact S.Φ_col_horizonEmbed4 α hsh
  have hγ₂_d0 : ∀ μ : Fin 4, deriv (fun s => γ₂ s μ) 0 = S.outwardNull4 w' μ := by
    have hΦ_d : DifferentiableAt ℝ (S.Φ_col α) p :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
    have hγ₁_hd : HasDerivAt γ₁ L 0 := hasDerivAt_vec4_of_coords fun μ => by
      have hd : HasDerivAt (fun s : ℝ => p μ + s * L μ) (L μ) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (L μ)).const_add (p μ)
      exact hd
    have hγ₂_hd : HasDerivAt γ₂ (S.outwardNull4 w') 0 := by
      have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) p) (γ₁ 0) := by
        rw [hγ₁_0]; exact hΦ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hγ₁_hd
      rwa [S.fderiv_Φ_col_outwardNull4 α hw] at hc
    intro μ
    exact ((coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hγ₂_hd).deriv
  have hd1 := S.second_deriv_killingNorm_orientedGen4_along_curve hw hδ_pos
    (hγ₁_cd.contDiffOn.of_le (by simp)) hγ₁_0 hγ₁_d0
  have hd2 := S.second_deriv_killingNorm_orientedGen4_along_curve hw' hδ_pos
    hγ₂_cd hγ₂_0 hγ₂_d0
  have hev_eq : (fun s => killingNorm4 S.orientedGen4 S.g (γ₂ s)) =ᶠ[nhds 0]
      fun s => killingNorm4 S.orientedGen4 S.g (γ₁ s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with s hs
    have hγs : γ₁ s ∈ stationaryCylinder4 S.W_col := hδ_sub hs
    dsimp only [γ₂, killingNorm4, quadForm4]
    rw [← S.fderiv_Φ_col_orientedGen4 α hγs, S.Φ_col_isometry α hγs]
  have hdd_eq : deriv (deriv (fun s => killingNorm4 S.orientedGen4 S.g (γ₂ s))) 0 =
      deriv (deriv (fun s => killingNorm4 S.orientedGen4 S.g (γ₁ s))) 0 := by
    have hev' : deriv (fun s => killingNorm4 S.orientedGen4 S.g (γ₂ s)) =ᶠ[nhds 0]
        deriv (fun s => killingNorm4 S.orientedGen4 S.g (γ₁ s)) := by
      obtain ⟨r, hr_pos, hr_eq⟩ := Metric.eventually_nhds_iff.mp hev_eq
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with t ht
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
      exact hr_eq (Metric.mem_ball.mp hu)
    exact hev'.deriv_eq
  rw [hd2, hd1] at hdd_eq
  linarith

/-- Intrinsic horizon twist 1-form `ω_H(w)(X_3) = (d/dR)|_{R=0} g(K̃(γ_w(R)), ∂_{X_3} γ_w(R))`
on `S.outwardShell3`. -/
def horizonTwistForm3 (S : RotatingDegenerateVacuumExterior4) (w X_3 : Vec3) : ℝ :=
  let p := S.horizonEmbed4 w
  let L := S.outwardNull4 w
  (∑ μ : Fin 4,
    (∑ ν : Fin 4, L ν * pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) p) *
      fderiv ℝ S.horizonEmbed4 w X_3 μ) +
  (∑ μ : Fin 4, covectorLower4 S.g S.orientedGen4 p μ *
    fderiv ℝ S.outwardNull4 w X_3 μ)

lemma horizonTwistForm3_linear (S : RotatingDegenerateVacuumExterior4)
    (w : Vec3) (c₁ c₂ : ℝ) (X₁ X₂ : Vec3) :
    S.horizonTwistForm3 w (c₁ • X₁ + c₂ • X₂) =
      c₁ * S.horizonTwistForm3 w X₁ + c₂ * S.horizonTwistForm3 w X₂ := by
  unfold horizonTwistForm3
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

lemma contDiffOn_covectorLower_orientedGen4 (S : RotatingDegenerateVacuumExterior4) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 S.g S.orientedGen4 x μ)
      (stationaryCylinder4 S.W_col) := by
  unfold covectorLower4
  have hU_sub : stationaryCylinder4 S.W_col ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.W_col_sub hx
  exact ContDiffOn.sum fun ν _ =>
    ((S.vacuum.smooth μ ν).mono hU_sub).mul (S.isKillingField_orientedGen4.smooth ν)

lemma contDiffOn_horizonTwistForm3_joint (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 × Vec3 => S.horizonTwistForm3 q.1 q.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) := by
  unfold horizonTwistForm3
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  have hemb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonEmbed4 S.outwardShell3 :=
    S.contDiffOn_horizonEmbed4.mono S.outwardShell3_sub_sphereShell3
  have hemb_maps : MapsTo S.horizonEmbed4 S.outwardShell3 (stationaryCylinder4 S.W_col) :=
    fun _ hw => S.horizonEmbed4_maps_collar (S.outwardShell3_sub_sphereShell3 hw)
  have hf1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 × Vec3 => q.1)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) := contDiff_fst.contDiffOn
  have hf2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 × Vec3 => q.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) := contDiff_snd.contDiffOn
  have hm1 : MapsTo (fun q : Vec3 × Vec3 => q.1)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) S.outwardShell3 := fun _ hq => hq.1
  have hfd_emb : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 × Vec3 => fderiv ℝ S.horizonEmbed4 q.1 q.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) :=
    ((hemb_cd.fderiv_of_isOpen S.isOpen_outwardShell3 (by simp)).comp hf1 hm1).clm_apply hf2
  have hfd_L : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 × Vec3 => fderiv ℝ S.outwardNull4 q.1 q.2)
      (S.outwardShell3 ×ˢ (Set.univ : Set Vec3)) :=
    ((S.contDiffOn_outwardNull4.fderiv_of_isOpen S.isOpen_outwardShell3
      (by simp)).comp hf1 hm1).clm_apply hf2
  refine ContDiffOn.add (ContDiffOn.sum fun μ _ => ?_) (ContDiffOn.sum fun μ _ => ?_)
  · have hsum_ν : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => ∑ ν : Fin 4, S.outwardNull4 w ν *
          pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) (S.horizonEmbed4 w))
        S.outwardShell3 :=
      ContDiffOn.sum fun ν _ =>
        ((coordCLM4 ν).contDiff.comp_contDiffOn S.contDiffOn_outwardNull4).mul
          ((contDiffOn_pderiv4_top ν hU_open (S.contDiffOn_covectorLower_orientedGen4 μ)).comp
            hemb_cd hemb_maps)
    exact (hsum_ν.comp hf1 hm1).mul ((coordCLM4 μ).contDiff.comp_contDiffOn hfd_emb)
  · exact ((S.contDiffOn_covectorLower_orientedGen4 μ).comp
      (hemb_cd.comp hf1 hm1) (hemb_maps.comp hm1)).mul
      ((coordCLM4 μ).contDiff.comp_contDiffOn hfd_L)

lemma fderiv_Z_col_outwardNull4 (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) :
    fderiv ℝ S.Z_col (S.horizonEmbed4 w) (S.outwardNull4 w) =
      fderiv ℝ S.outwardNull4 w (S.sphereGen3 w) := by
  let p := S.horizonEmbed4 w
  let L := S.outwardNull4 w
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have how : w ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hw
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  let Ψ : ℝ × Vec4 → Vec4 := fun q => S.Φ_col q.1 q.2
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 S.W_col) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hΨ_cd2 : ContDiffAt ℝ 2 Ψ (0, p) :=
    (hΨ_cd.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hp_col⟩)).of_le (by simp)
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ Ψ) (0, p) :=
    (hΨ_cd2.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have hsymm := (hΨ_cd2.isSymmSndFDerivAt hmin).eq ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), L)
  -- Evaluate LHS `(∂_α ∂_L Ψ)(0, p) = fderiv ℝ S.outwardNull4 w (S.sphereGen3 w)`
  let ev_L : (ℝ × Vec4 →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((0 : ℝ), L)
  have hlhs_hd : HasDerivAt (fun α : ℝ => ev_L (fderiv ℝ Ψ (α, p)))
      (fderiv ℝ (fderiv ℝ Ψ) (0, p) ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), L)) 0 := by
    have hin : HasDerivAt (fun α : ℝ => (α, p)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p)
    exact (ev_L.hasFDerivAt.comp (0, p) hfd_d.hasFDerivAt).comp_hasDerivAt 0 hin
  have hlhs_eq : (fun α : ℝ => ev_L (fderiv ℝ Ψ (α, p))) =
      fun α : ℝ => S.outwardNull4 (S.sphereFlow3 α w) := by
    ext α μ
    have hΨ_at : DifferentiableAt ℝ Ψ (α, p) :=
      (((hΨ_cd.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hp_col⟩)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hin_x : HasFDerivAt (fun x : Vec4 => (α, x))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) p :=
      (hasFDerivAt_const α p).prodMk (hasFDerivAt_id p)
    have hcomp := hΨ_at.hasFDerivAt.comp p hin_x
    change HasFDerivAt (S.Φ_col α) _ p at hcomp
    have happ := congr_arg (fun T : Vec4 →L[ℝ] Vec4 => T L μ) hcomp.fderiv.symm
    dsimp only [ev_L, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] at happ ⊢
    rw [happ, S.fderiv_Φ_col_outwardNull4 α hw]
  have hlhs_hd2 : HasDerivAt (fun α : ℝ => S.outwardNull4 (S.sphereFlow3 α w))
      (fderiv ℝ S.outwardNull4 w (S.sphereGen3 w)) 0 := by
    have hL_d : DifferentiableAt ℝ S.outwardNull4 w :=
      (((S.contDiffOn_outwardNull4.contDiffAt (S.isOpen_outwardShell3.mem_nhds how)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hfl_hd : HasDerivAt (fun α : ℝ => S.sphereFlow3 α w) (S.sphereGen3 w) 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 hsh 0
      rwa [← S.sphereGen3_eq_fderiv hsh] at h0
    have hat : HasFDerivAt S.outwardNull4 (fderiv ℝ S.outwardNull4 w) (S.sphereFlow3 0 w) := by
      rw [S.sphereFlow3_zero hsh]; exact hL_d.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hfl_hd
  rw [hlhs_eq] at hlhs_hd
  have hlhs_val := hlhs_hd.unique hlhs_hd2
  -- Evaluate RHS `(∂_L ∂_α Ψ)(0, p) = fderiv ℝ S.Z_col p L`
  let ev_α : (ℝ × Vec4 →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((1 : ℝ), (0 : Vec4))
  have hrhs_hd : HasFDerivAt (fun x : Vec4 => ev_α (fderiv ℝ Ψ (0, x)))
      ((ev_α.comp (fderiv ℝ (fderiv ℝ Ψ) (0, p))).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) p := by
    have hin : HasFDerivAt (fun x : Vec4 => (0, x))
        (ContinuousLinearMap.inr ℝ ℝ Vec4) p :=
      (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
    exact (ev_α.hasFDerivAt.comp (0, p) hfd_d.hasFDerivAt).comp p hin
  have hrhs_ev : (fun x : Vec4 => ev_α (fderiv ℝ Ψ (0, x))) =ᶠ[nhds p] S.Z_col := by
    filter_upwards [hU_open.mem_nhds hp_col] with x hx
    ext μ
    have hΨ_at : DifferentiableAt ℝ (fun q : ℝ × Vec4 => Ψ q μ) (0, x) :=
      ((((S.periodic_collar_flow.flow_smooth μ).contDiffAt
        ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx⟩)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hin_s : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Vec4)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
    have hd1 := hΨ_at.hasFDerivAt.comp_hasDerivAt 0 hin_s
    have hΨ_vec_at : DifferentiableAt ℝ Ψ (0, x) :=
      (((hΨ_cd.contDiffAt ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx⟩)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hd_coord := ((coordCLM4 μ).hasFDerivAt.comp (0, x) hΨ_vec_at.hasFDerivAt).comp_hasDerivAt
      0 hin_s
    have heq_d := hd1.unique hd_coord
    dsimp only [ev_α, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      coordCLM4, ContinuousLinearMap.proj_apply] at hd_coord heq_d ⊢
    rw [← hd_coord.deriv]
    exact S.periodic_collar_flow.flow_generator x hx μ
  have hZ_d : DifferentiableAt ℝ S.Z_col p :=
    ((((contDiffOn_pi.mpr S.periodic_collar_flow.killing.smooth).contDiffAt
      (hU_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
  have hrhs_val : fderiv ℝ (fderiv ℝ Ψ) (0, p) ((0 : ℝ), L) ((1 : ℝ), (0 : Vec4)) =
      fderiv ℝ S.Z_col p L := by
    have hu := (hrhs_hd.congr_of_eventuallyEq hrhs_ev.symm).unique hZ_d.hasFDerivAt
    exact congr_arg (fun T : Vec4 →L[ℝ] Vec4 => T L) hu
  rw [← hrhs_val, ← hsymm, hlhs_val]

lemma horizonTwistForm3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w X_3 : Vec3} (hw : w ∈ unitSphere3)
    (hX : (∑ i : Fin 3, w i * X_3 i) = 0) :
    S.horizonTwistForm3 (S.sphereFlow3 α w) (fderiv ℝ (S.sphereFlow3 α) w X_3) =
      S.horizonTwistForm3 w X_3 := by
  let w' := S.sphereFlow3 α w
  let X_3' := fderiv ℝ (S.sphereFlow3 α) w X_3
  have hw' : w' ∈ unitSphere3 := S.sphereFlow3_preserves_unitSphere3 α hw
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have hsh' : w' ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw'
  have how : w ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hw
  have how' : w' ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hw'
  let p := S.horizonEmbed4 w
  let L := S.outwardNull4 w
  let p' := S.horizonEmbed4 w'
  let L' := S.outwardNull4 w'
  have hp_col : p ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh
  have hp'_col : p' ∈ stationaryCylinder4 S.W_col := S.horizonEmbed4_maps_collar hsh'
  have hU_open : IsOpen (stationaryCylinder4 S.W_col) :=
    isOpen_stationaryCylinder4 S.W_col_open
  let c : ℝ → Vec3 := unitSphere3Curve w X_3
  have hc_cd : ContDiff ℝ (⊤ : ℕ∞) c := by
    unfold c unitSphere3Curve
    have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + t ^ 2 * euclidNormSq3 X_3) :=
      contDiff_const.add ((contDiff_id.pow 2).mul contDiff_const)
    have hrad_ne : ∀ t : ℝ, 1 + t ^ 2 * euclidNormSq3 X_3 ≠ 0 := fun t => by
      have : 0 ≤ t ^ 2 * euclidNormSq3 X_3 :=
        mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      linarith
    exact (hrad.sqrt hrad_ne).inv (fun t => ne_of_gt (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (by
        have : 0 ≤ t ^ 2 * euclidNormSq3 X_3 :=
          mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        linarith) (hrad_ne t).symm))) |>.smul (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hc_mem : ∀ t : ℝ, c t ∈ unitSphere3 := fun t => unitSphere3Curve_mem hw hX t
  have hc_0 : c 0 = w := unitSphere3Curve_zero w X_3
  have hc_hd : HasDerivAt c X_3 0 := hasDerivAt_unitSphere3Curve w X_3
  -- Base map `B (R, t) = horizonEmbed4 (c t) + R • outwardNull4 (c t)`
  let B : ℝ × ℝ → Vec4 := fun q => S.horizonEmbed4 (c q.2) + q.1 • S.outwardNull4 (c q.2)
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) B := by
    have hemb_c : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => S.horizonEmbed4 (c q.2)) :=
      S.contDiffOn_horizonEmbed4.comp_contDiff (hc_cd.comp contDiff_snd) fun q =>
        S.unitSphere3_sub_sphereShell3 (hc_mem q.2)
    have hL_c : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => S.outwardNull4 (c q.2)) :=
      S.contDiffOn_outwardNull4.comp_contDiff (hc_cd.comp contDiff_snd) fun q =>
        S.unitSphere3_sub_outwardShell3 (hc_mem q.2)
    exact hemb_c.add (contDiff_fst.smul hL_c)
  have hB_00 : B (0, 0) = p := by simp [B, hc_0, p]
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.Φ_col α) (stationaryCylinder4 S.W_col) := by
    rw [contDiffOn_pi]
    intro μ
    exact (S.periodic_collar_flow.flow_smooth μ).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (hB_cd.continuous.continuousAt.preimage_mem_nhds (by rw [hB_00]; exact hU_open.mem_nhds hp_col))
  let H : ℝ × ℝ → Vec4 := fun q => S.Φ_col α (B q)
  have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) H (Metric.ball (0, 0) δ) :=
    hΦ_cd.comp hB_cd.contDiffOn hδ_sub
  have hH_cd2 : ContDiffAt ℝ 2 H (0, 0) :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).of_le (by simp)
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfdH_d : DifferentiableAt ℝ (fderiv ℝ H) (0, 0) :=
    (hH_cd2.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have hsymm := (hH_cd2.isSymmSndFDerivAt hmin).eq ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  -- Evaluate `(∂_t ∂_R H)(0, 0) = fderiv ℝ S.outwardNull4 w' X_3'`
  let ev_R : (ℝ × ℝ →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((1 : ℝ), (0 : ℝ))
  let ev_t : (ℝ × ℝ →L[ℝ] Vec4) →L[ℝ] Vec4 :=
    ContinuousLinearMap.apply ℝ Vec4 ((0 : ℝ), (1 : ℝ))
  have hd_tR : HasDerivAt (fun t : ℝ => ev_R (fderiv ℝ H (0, t)))
      (fderiv ℝ (fderiv ℝ H) (0, 0) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) 0 := by
    have hin : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    exact (ev_R.hasFDerivAt.comp (0, 0) hfdH_d.hasFDerivAt).comp_hasDerivAt 0 hin
  have hev_tR : (fun t : ℝ => ev_R (fderiv ℝ H (0, t))) =ᶠ[nhds 0]
      fun t : ℝ => S.outwardNull4 (S.sphereFlow3 α (c t)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
    have h0t_ball : ((0 : ℝ), t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt hδ_pos (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    have hH_at : DifferentiableAt ℝ H (0, t) :=
      (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0t_ball)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hin_R : HasDerivAt (fun R : ℝ => (R, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
    have hd1 := hH_at.hasFDerivAt.comp_hasDerivAt 0 hin_R
    have hpt_col : S.horizonEmbed4 (c t) ∈ stationaryCylinder4 S.W_col :=
      S.horizonEmbed4_maps_collar (S.unitSphere3_sub_sphereShell3 (hc_mem t))
    have hΦ_d : DifferentiableAt ℝ (S.Φ_col α) (S.horizonEmbed4 (c t)) :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hpt_col)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hB_R_hd : HasDerivAt (fun R : ℝ => B (R, t)) (S.outwardNull4 (c t)) 0 :=
      hasDerivAt_vec4_of_coords fun μ => by
        simpa [B] using ((hasDerivAt_id' (0 : ℝ)).mul_const (S.outwardNull4 (c t) μ)).const_add
          (S.horizonEmbed4 (c t) μ)
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) (S.horizonEmbed4 (c t))) (B (0, t)) := by
      have hb0 : B (0, t) = S.horizonEmbed4 (c t) := by simp [B]
      rw [hb0]; exact hΦ_d.hasFDerivAt
    have hd2 := hat.comp_hasDerivAt 0 hB_R_hd
    rw [S.fderiv_Φ_col_outwardNull4 α (hc_mem t)] at hd2
    exact hd1.unique hd2
  have hfl_d : DifferentiableAt ℝ (S.sphereFlow3 α) w :=
    ((S.contDiffAt_sphereFlow3_fixed_angle α hsh).of_le (by simp)).differentiableAt one_ne_zero
  have hL'_d : DifferentiableAt ℝ S.outwardNull4 w' :=
    (((S.contDiffOn_outwardNull4.contDiffAt (S.isOpen_outwardShell3.mem_nhds how')).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hfl_c_hd : HasDerivAt (fun t : ℝ => S.sphereFlow3 α (c t)) X_3' 0 := by
    have hat : HasFDerivAt (S.sphereFlow3 α) (fderiv ℝ (S.sphereFlow3 α) w) (c 0) := by
      rw [hc_0]; exact hfl_d.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hc_hd
  have hd_tR2 : HasDerivAt (fun t : ℝ => S.outwardNull4 (S.sphereFlow3 α (c t)))
      (fderiv ℝ S.outwardNull4 w' X_3') 0 := by
    have hat : HasFDerivAt S.outwardNull4 (fderiv ℝ S.outwardNull4 w')
        (S.sphereFlow3 α (c 0)) := by
      rw [hc_0]; exact hL'_d.hasFDerivAt
    exact hat.comp_hasDerivAt 0 hfl_c_hd
  have htR_val :
      fderiv ℝ (fderiv ℝ H) (0, 0) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
        fderiv ℝ S.outwardNull4 w' X_3' :=
    (hd_tR.congr_of_eventuallyEq hev_tR.symm).unique hd_tR2
  -- Now consider `V_t(R) := ev_t (fderiv ℝ H (R, 0))`
  let V_t : ℝ → Vec4 := fun R => ev_t (fderiv ℝ H (R, 0))
  have hVt_hd : HasDerivAt V_t (fderiv ℝ S.outwardNull4 w' X_3') 0 := by
    have hin : HasDerivAt (fun R : ℝ => (R, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
    have hd := HasFDerivAt.comp_hasDerivAt 0
      (l := fun q : ℝ × ℝ => ev_t (fderiv ℝ H q))
      (f := fun R : ℝ => (R, (0 : ℝ)))
      (ev_t.hasFDerivAt.comp (0, 0) hfdH_d.hasFDerivAt) hin
    dsimp only [ev_t, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hd
    rwa [hsymm, htR_val] at hd
  have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 w :=
    (((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hL_d : DifferentiableAt ℝ S.outwardNull4 w :=
    (((S.contDiffOn_outwardNull4.contDiffAt (S.isOpen_outwardShell3.mem_nhds how)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hemb'_d : DifferentiableAt ℝ S.horizonEmbed4 w' :=
    (((S.contDiffOn_horizonEmbed4.contDiffAt (S.isOpen_sphereShell3.mem_nhds hsh')).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hBt_val : ∀ R : ℝ,
      HasDerivAt (fun t : ℝ => B (R, t))
        (fderiv ℝ S.horizonEmbed4 w X_3 + R • fderiv ℝ S.outwardNull4 w X_3) 0 := by
    intro R
    have h1 : HasDerivAt (fun t : ℝ => S.horizonEmbed4 (c t))
        (fderiv ℝ S.horizonEmbed4 w X_3) 0 := by
      have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 w) (c 0) := by
        rw [hc_0]; exact hemb_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 hc_hd
    have h2 : HasDerivAt (fun t : ℝ => S.outwardNull4 (c t))
        (fderiv ℝ S.outwardNull4 w X_3) 0 := by
      have hat : HasFDerivAt S.outwardNull4 (fderiv ℝ S.outwardNull4 w) (c 0) := by
        rw [hc_0]; exact hL_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 hc_hd
    exact h1.add (h2.const_smul R)
  have hVt_eq : ∀ R ∈ Metric.ball (0 : ℝ) δ,
      V_t R = fderiv ℝ (S.Φ_col α) (p + R • L)
        (fderiv ℝ S.horizonEmbed4 w X_3 + R • fderiv ℝ S.outwardNull4 w X_3) := by
    intro R hR
    have hR0_ball : (R, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_self]
      exact max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hR) hδ_pos
    have hH_at : DifferentiableAt ℝ H (R, 0) :=
      (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hR0_ball)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hin_t : HasDerivAt (fun t : ℝ => (R, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) R).prodMk (hasDerivAt_id (0 : ℝ))
    have hd1 := hH_at.hasFDerivAt.comp_hasDerivAt 0 hin_t
    have hBR0 : B (R, 0) = p + R • L := by simp [B, hc_0, p, L]
    have hpR_col : p + R • L ∈ stationaryCylinder4 S.W_col := by
      rw [← hBR0]; exact hδ_sub hR0_ball
    have hΦ_d : DifferentiableAt ℝ (S.Φ_col α) (p + R • L) :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hpR_col)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) (p + R • L)) (B (R, 0)) := by
      rw [hBR0]; exact hΦ_d.hasFDerivAt
    have hd2 := hat.comp_hasDerivAt 0 (hBt_val R)
    exact hd1.unique hd2
  have hVt_0 : V_t 0 = fderiv ℝ S.horizonEmbed4 w' X_3' := by
    have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
    have hd1 : HasDerivAt (fun t : ℝ => H (0, t)) (V_t 0) 0 := by
      have h00_ball : ((0 : ℝ), (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ :=
        Metric.mem_ball_self hδ_pos
      have hH_at : DifferentiableAt ℝ H (0, 0) :=
        (((hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h00_ball)).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hin_t : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
      exact hH_at.hasFDerivAt.comp_hasDerivAt 0 hin_t
    have heq_fn : (fun t : ℝ => H (0, t)) =
        fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 α (c t)) := by
      ext t μ
      have hb0 : B (0, t) = S.horizonEmbed4 (c t) := by simp [B]
      dsimp only [H]
      rw [hb0, S.Φ_col_horizonEmbed4 α (S.unitSphere3_sub_sphereShell3 (hc_mem t))]
    have hd2 : HasDerivAt (fun t : ℝ => S.horizonEmbed4 (S.sphereFlow3 α (c t)))
        (fderiv ℝ S.horizonEmbed4 w' X_3') 0 := by
      have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 w')
          (S.sphereFlow3 α (c 0)) := by
        rw [hc_0]; exact hemb'_d.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
        (f := fun t : ℝ => S.sphereFlow3 α (c t)) hat hfl_c_hd
    rw [heq_fn] at hd1
    exact hd1.unique hd2
  -- Now compare `R`-derivatives at `R = 0` of `ψ₂(R) = ψ₁(R)`!
  let ψ₁ : ℝ → ℝ := fun R =>
    ∑ μ : Fin 4, covectorLower4 S.g S.orientedGen4 (p + R • L) μ *
      (fderiv ℝ S.horizonEmbed4 w X_3 μ + R * fderiv ℝ S.outwardNull4 w X_3 μ)
  let ψ₂ : ℝ → ℝ := fun R =>
    ∑ μ : Fin 4, covectorLower4 S.g S.orientedGen4 (H (R, 0)) μ * V_t R μ
  have hψ_ev : ψ₂ =ᶠ[nhds 0] ψ₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with R hR
    have hR0_ball : (R, (0 : ℝ)) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_self]
      exact max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hR) hδ_pos
    have hBR0 : B (R, 0) = p + R • L := by simp [B, hc_0, p, L]
    have hpR_col : p + R • L ∈ stationaryCylinder4 S.W_col := by
      rw [← hBR0]; exact hδ_sub hR0_ball
    have hsym1 : (∑ μ : Fin 4, covectorLower4 S.g S.orientedGen4 (p + R • L) μ *
        (fderiv ℝ S.horizonEmbed4 w X_3 μ + R * fderiv ℝ S.outwardNull4 w X_3 μ)) =
        bilinForm4 (S.g (p + R • L)) (S.orientedGen4 (p + R • L))
          (fderiv ℝ S.horizonEmbed4 w X_3 + R • fderiv ℝ S.outwardNull4 w X_3) := by
      unfold covectorLower4 bilinForm4
      have hgs : ∀ a b : Fin 4, S.g (p + R • L) a b = S.g (p + R • L) b a := fun a b => by
        have := congr_fun (congr_fun (S.vacuum.lorentzian _ (S.W_col_sub hpR_col)).symm b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hgs μ ν]; ring
    have hHR0_col : H (R, 0) ∈ stationaryCylinder4 S.W_col := by
      dsimp only [H]; rw [hBR0]
      exact S.periodic_collar_flow.flow_maps α _ hpR_col
    have hsym2 : (∑ μ : Fin 4, covectorLower4 S.g S.orientedGen4 (H (R, 0)) μ * V_t R μ) =
        bilinForm4 (S.g (H (R, 0))) (S.orientedGen4 (H (R, 0))) (V_t R) := by
      unfold covectorLower4 bilinForm4
      have hgs : ∀ a b : Fin 4, S.g (H (R, 0)) a b = S.g (H (R, 0)) b a := fun a b => by
        have := congr_fun (congr_fun (S.vacuum.lorentzian _ (S.W_col_sub hHR0_col)).symm b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hgs μ ν]; ring
    dsimp only [ψ₁, ψ₂]
    rw [hsym1, hsym2, hVt_eq R hR]
    dsimp only [H]
    rw [hBR0, ← S.fderiv_Φ_col_orientedGen4 α hpR_col, S.Φ_col_isometry α hpR_col]
  -- Derivative of `ψ₁` at `R = 0` is `S.horizonTwistForm3 w X_3`
  have hψ₁_hd : HasDerivAt ψ₁ (S.horizonTwistForm3 w X_3) 0 := by
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun R : ℝ => covectorLower4 S.g S.orientedGen4 (p + R • L) μ *
            (fderiv ℝ S.horizonEmbed4 w X_3 μ + R * fderiv ℝ S.outwardNull4 w X_3 μ))
          ((∑ ν : Fin 4, L ν *
              pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) p) *
            fderiv ℝ S.horizonEmbed4 w X_3 μ +
           covectorLower4 S.g S.orientedGen4 p μ *
            fderiv ℝ S.outwardNull4 w X_3 μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S.g S.orientedGen4 x μ)
          (p + (0 : ℝ) • L) := by
        simp only [zero_smul, add_zero]
        exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hU_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve (γ := fun R => p + R • L) (v := L) (s := 0) hcov_d
        fun ν => by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (L ν)).const_add (p ν)
      simp only [zero_smul, add_zero] at hc1
      have hc2 : HasDerivAt
          (fun R : ℝ => fderiv ℝ S.horizonEmbed4 w X_3 μ + R * fderiv ℝ S.outwardNull4 w X_3 μ)
          (fderiv ℝ S.outwardNull4 w X_3 μ) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
          (fderiv ℝ S.outwardNull4 w X_3 μ)).const_add (fderiv ℝ S.horizonEmbed4 w X_3 μ)
      have hm := hc1.fun_mul hc2
      simpa only [zero_smul, add_zero, zero_mul] using hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    refine hs.congr_deriv ?_
    unfold horizonTwistForm3
    rw [Finset.sum_add_distrib]
  -- Derivative of `ψ₂` at `R = 0` is `S.horizonTwistForm3 w' X_3'`
  have hH_R0_hd : HasDerivAt (fun R : ℝ => H (R, 0)) L' 0 := by
    have hΦ_d : DifferentiableAt ℝ (S.Φ_col α) p :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hp_col)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hB_R0_hd : HasDerivAt (fun R : ℝ => B (R, 0)) L 0 :=
      hasDerivAt_vec4_of_coords fun μ => by
        simpa [B, hc_0, p, L] using ((hasDerivAt_id' (0 : ℝ)).mul_const (L μ)).const_add (p μ)
    have hat : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) p) (B (0, 0)) := by
      rw [hB_00]; exact hΦ_d.hasFDerivAt
    have hd := hat.comp_hasDerivAt 0 hB_R0_hd
    rwa [S.fderiv_Φ_col_outwardNull4 α hw] at hd
  have hH_00 : H (0, 0) = p' := by
    dsimp only [H]; rw [hB_00]; exact S.Φ_col_horizonEmbed4 α hsh
  have hψ₂_hd : HasDerivAt ψ₂ (S.horizonTwistForm3 w' X_3') 0 := by
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun R : ℝ => covectorLower4 S.g S.orientedGen4 (H (R, 0)) μ * V_t R μ)
          ((∑ ν : Fin 4, L' ν *
              pderiv4 ν (fun x => covectorLower4 S.g S.orientedGen4 x μ) p') *
            fderiv ℝ S.horizonEmbed4 w' X_3' μ +
           covectorLower4 S.g S.orientedGen4 p' μ *
            fderiv ℝ S.outwardNull4 w' X_3' μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S.g S.orientedGen4 x μ)
          (H (0, 0)) := by
        rw [hH_00]
        exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hU_open.mem_nhds hp'_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve (γ := fun R => H (R, 0)) (v := L') (s := 0) hcov_d
        fun ν => ((coordCLM4 ν).hasFDerivAt.comp_hasDerivAt 0 hH_R0_hd)
      rw [hH_00] at hc1
      have hc2 : HasDerivAt (fun R : ℝ => V_t R μ) (fderiv ℝ S.outwardNull4 w' X_3' μ) 0 :=
        ((coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hVt_hd)
      have hm := hc1.fun_mul hc2
      rw [hVt_0, hH_00] at hm
      exact hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    refine hs.congr_deriv ?_
    unfold horizonTwistForm3
    rw [Finset.sum_add_distrib]
  exact (hψ₂_hd.congr_of_eventuallyEq hψ_ev.symm).unique hψ₁_hd

/-! ### 4. Meridional horizon vector field `horizonMeridionalVec3` on `regShell3` -/

/-- Open 3D shell neighborhood of `S.regSphere3` on which `det g_S > 0`, `P_H > 0`, and `‖Z‖² > 0`. -/
def regShell3 (S : RotatingDegenerateVacuumExterior4) : Set Vec3 :=
  {y ∈ S.outwardShell3 |
    0 < (S.sphereMetric3 y).det ∧
    0 < S.horizonOrbitNormSq3 y ∧
    0 < euclidNormSq3 (S.sphereGen3 y)}

lemma isOpen_regShell3 (S : RotatingDegenerateVacuumExterior4) :
    IsOpen S.regShell3 := by
  have hsh_sub : S.outwardShell3 ⊆ S.sphereShell3 := S.outwardShell3_sub_sphereShell3
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (S.sphereMetric3 y).det) S.outwardShell3 :=
    contDiffOn_matrix_det3 fun i j => (S.contDiffOn_sphereMetric3 i j).mono hsh_sub
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.sphereGen3 S.outwardShell3 :=
    S.contDiffOn_sphereGen3.mono hsh_sub
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonOrbitNormSq3 S.outwardShell3 := by
    unfold horizonOrbitNormSq3 quadForm3 bilinForm3
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((coordCLM3 i).contDiff.comp_contDiffOn hZ_cd).mul
        ((S.contDiffOn_sphereMetric3 i j).mono hsh_sub)).mul
        ((coordCLM3 j).contDiff.comp_contDiffOn hZ_cd)
  have hZsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => euclidNormSq3 (S.sphereGen3 y))
      S.outwardShell3 :=
    contDiff_euclidNormSq3.comp_contDiffOn hZ_cd
  have ho1 := hdet_cd.continuousOn.isOpen_inter_preimage S.isOpen_outwardShell3
    (isOpen_Ioi (a := (0 : ℝ)))
  have ho2 := hP_cd.continuousOn.isOpen_inter_preimage S.isOpen_outwardShell3
    (isOpen_Ioi (a := (0 : ℝ)))
  have ho3 := hZsq_cd.continuousOn.isOpen_inter_preimage S.isOpen_outwardShell3
    (isOpen_Ioi (a := (0 : ℝ)))
  have heq : S.regShell3 =
      (S.outwardShell3 ∩ (fun y => (S.sphereMetric3 y).det) ⁻¹' Set.Ioi 0) ∩
      (S.outwardShell3 ∩ S.horizonOrbitNormSq3 ⁻¹' Set.Ioi 0) ∩
      (S.outwardShell3 ∩ (fun y => euclidNormSq3 (S.sphereGen3 y)) ⁻¹' Set.Ioi 0) := by
    ext y; simp only [regShell3, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      Set.mem_ofPred]
    tauto
  rw [heq]
  exact (ho1.inter ho2).inter ho3

lemma regSphere3_sub_regShell3 (S : RotatingDegenerateVacuumExterior4) :
    S.regSphere3 ⊆ S.regShell3 := by
  intro w ⟨hw_sph, hw_ne⟩
  refine ⟨S.unitSphere3_sub_outwardShell3 hw_sph, S.sphereMetric3_det_pos hw_sph,
    S.horizonOrbitNormSq3_pos_on_regSphere3 ⟨hw_sph, hw_ne⟩, ?_⟩
  by_contra hle
  push Not at hle
  apply hw_ne
  ext i
  have hi : S.sphereGen3 w i ^ 2 ≤ euclidNormSq3 (S.sphereGen3 w) :=
    Finset.single_le_sum (f := fun j : Fin 3 => S.sphereGen3 w j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (le_trans hi hle) (sq_nonneg _))

/-- Canonical meridional vector field `V_u3(w)` on `S.regShell3`, tangent to `unitSphere3`,
`g_S`-orthogonal to `S.sphereGen3 w`, and normalized by `dU_H(V_u3(w)) = 1`. -/
def horizonMeridionalVec3 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : Vec3 :=
  ((Real.sqrt (S.sphereMetric3 w).det * S.horizonOrbitNormSq3 w *
    euclidNormSq3 (S.sphereGen3 w))⁻¹) •
    (S.horizonOrbitNormSq3 w • cross3 w (S.sphereGen3 w) -
      bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) •
        S.sphereGen3 w)

lemma contDiffOn_horizonMeridionalVec3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonMeridionalVec3 S.regShell3 := by
  unfold horizonMeridionalVec3
  have hsub : S.regShell3 ⊆ S.sphereShell3 :=
    fun _ hy => S.outwardShell3_sub_sphereShell3 hy.1
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (S.sphereMetric3 y).det) S.regShell3 :=
    contDiffOn_matrix_det3 fun i j => (S.contDiffOn_sphereMetric3 i j).mono hsub
  have hsqrt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Real.sqrt (S.sphereMetric3 y).det) S.regShell3 :=
    hdet_cd.sqrt fun _ hy => ne_of_gt hy.2.1
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.sphereGen3 S.regShell3 :=
    S.contDiffOn_sphereGen3.mono hsub
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) S.horizonOrbitNormSq3 S.regShell3 := by
    unfold horizonOrbitNormSq3 quadForm3 bilinForm3
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((coordCLM3 i).contDiff.comp_contDiffOn hZ_cd).mul
        ((S.contDiffOn_sphereMetric3 i j).mono hsub)).mul
        ((coordCLM3 j).contDiff.comp_contDiffOn hZ_cd)
  have hZsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => euclidNormSq3 (S.sphereGen3 y)) S.regShell3 :=
    contDiff_euclidNormSq3.comp_contDiffOn hZ_cd
  have hcross_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => cross3 y (S.sphereGen3 y)) S.regShell3 := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      exact (((coordCLM3 _).contDiff.contDiffOn).mul ((coordCLM3 _).contDiff.comp_contDiffOn hZ_cd)).sub
        (((coordCLM3 _).contDiff.contDiffOn).mul ((coordCLM3 _).contDiff.comp_contDiffOn hZ_cd))
  have hbil_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => bilinForm3 (S.sphereMetric3 y) (S.sphereGen3 y) (cross3 y (S.sphereGen3 y)))
      S.regShell3 := by
    unfold bilinForm3
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((coordCLM3 i).contDiff.comp_contDiffOn hZ_cd).mul
        ((S.contDiffOn_sphereMetric3 i j).mono hsub)).mul
        ((coordCLM3 j).contDiff.comp_contDiffOn hcross_cd)
  have hdenom_cd := (hsqrt_cd.mul hP_cd).mul hZsq_cd
  have hdenom_ne : ∀ y ∈ S.regShell3,
      Real.sqrt (S.sphereMetric3 y).det * S.horizonOrbitNormSq3 y *
        euclidNormSq3 (S.sphereGen3 y) ≠ 0 := fun _ hy =>
    mul_ne_zero (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hy.2.1)) (ne_of_gt hy.2.2.1))
      (ne_of_gt hy.2.2.2)
  exact (hdenom_cd.inv hdenom_ne).smul ((hP_cd.smul hcross_cd).sub (hbil_cd.smul hZ_cd))

lemma horizonMeridionalVec3_props (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ S.regSphere3) :
    (∑ i : Fin 3, w i * S.horizonMeridionalVec3 w i) = 0 ∧
    bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (S.horizonMeridionalVec3 w) = 0 ∧
    S.horizonMomentOneForm3 w (S.horizonMeridionalVec3 w) = 1 ∧
    quadForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) = (S.horizonOrbitNormSq3 w)⁻¹ := by
  have hr : w ∈ S.regShell3 := S.regSphere3_sub_regShell3 hw
  have hsqrt_ne : Real.sqrt (S.sphereMetric3 w).det ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hr.2.1)
  have hP_ne : S.horizonOrbitNormSq3 w ≠ 0 := ne_of_gt hr.2.2.1
  have hr2_ne : euclidNormSq3 (S.sphereGen3 w) ≠ 0 := ne_of_gt hr.2.2.2
  have hwZ : (∑ i : Fin 3, w i * S.sphereGen3 w i) = 0 := S.sphereGen3_tangent_unitSphere3 hw.1
  have hwW : (∑ i : Fin 3, w i * cross3 w (S.sphereGen3 w) i) = 0 :=
    dot_cross3_left w (S.sphereGen3 w)
  have hV_tang : (∑ i : Fin 3, w i * S.horizonMeridionalVec3 w i) = 0 := by
    unfold horizonMeridionalVec3
    have hcalc :
        (∑ i : Fin 3, w i * (((Real.sqrt (S.sphereMetric3 w).det * S.horizonOrbitNormSq3 w *
          euclidNormSq3 (S.sphereGen3 w))⁻¹) *
            (S.horizonOrbitNormSq3 w * cross3 w (S.sphereGen3 w) i -
              bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) *
                S.sphereGen3 w i))) =
        ((Real.sqrt (S.sphereMetric3 w).det * S.horizonOrbitNormSq3 w *
          euclidNormSq3 (S.sphereGen3 w))⁻¹) *
          (S.horizonOrbitNormSq3 w * (∑ i : Fin 3, w i * cross3 w (S.sphereGen3 w) i) -
            bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) *
              (∑ i : Fin 3, w i * S.sphereGen3 w i)) := by
      simp only [Fin.sum_univ_three]; ring
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hcalc, hwW, hwZ]; ring
  have hV_orth :
      bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (S.horizonMeridionalVec3 w) = 0 := by
    unfold horizonMeridionalVec3 horizonOrbitNormSq3 quadForm3
    unfold bilinForm3
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hV_mom : S.horizonMomentOneForm3 w (S.horizonMeridionalVec3 w) = 1 := by
    rw [S.horizonMomentOneForm3_on_unitSphere3 hw.1]
    unfold horizonMeridionalVec3
    have hdet_ZW : det3 w (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) =
        euclidNormSq3 (S.sphereGen3 w) := by
      rw [det3_eq_dot_cross3]
      have hcr := euclidNormSq3_cross3 w (S.sphereGen3 w)
      have hw1 : euclidNormSq3 w = 1 := hw.1
      rw [hw1, hwZ] at hcr
      calc
        (∑ i : Fin 3, cross3 w (S.sphereGen3 w) i * cross3 w (S.sphereGen3 w) i)
          = euclidNormSq3 (cross3 w (S.sphereGen3 w)) := by
              unfold euclidNormSq3; simp only [sq]
        _ = euclidNormSq3 (S.sphereGen3 w) := by linarith
    have hdet_ZZ : det3 w (S.sphereGen3 w) (S.sphereGen3 w) = 0 := by
      simp only [det3]; ring
    have hdet_lin :
        det3 w (S.sphereGen3 w)
          (((Real.sqrt (S.sphereMetric3 w).det * S.horizonOrbitNormSq3 w *
            euclidNormSq3 (S.sphereGen3 w))⁻¹) •
            (S.horizonOrbitNormSq3 w • cross3 w (S.sphereGen3 w) -
              bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) •
                S.sphereGen3 w)) =
        ((Real.sqrt (S.sphereMetric3 w).det * S.horizonOrbitNormSq3 w *
          euclidNormSq3 (S.sphereGen3 w))⁻¹) *
          (S.horizonOrbitNormSq3 w * det3 w (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) -
            bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) *
              det3 w (S.sphereGen3 w) (S.sphereGen3 w)) := by
      simp only [det3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hdet_lin, hdet_ZW, hdet_ZZ]
    field_simp [hsqrt_ne, hP_ne, hr2_ne]
    ring
  have hV_norm :
      quadForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) =
        (S.horizonOrbitNormSq3 w)⁻¹ := by
    obtain ⟨e₁, e₂, he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂, hdet_pos, hvol_one⟩ :=
      S.exists_oriented_orthonormal_tangent_frame hw.1
    have hsymm : (S.sphereMetric3 w).IsSymm :=
      S.sphereMetric3_symm (S.unitSphere3_sub_sphereShell3 hw.1)
    have he₂_e₁ : bilinForm3 (S.sphereMetric3 w) e₂ e₁ = 0 := by
      have h21 : bilinForm3 (S.sphereMetric3 w) e₂ e₁ =
          bilinForm3 (S.sphereMetric3 w) e₁ e₂ := by
        unfold bilinForm3
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : S.sphereMetric3 w i j = S.sphereMetric3 w j i := by
          have := congr_fun (congr_fun hsymm j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      rw [h21, he₁_e₂]
    let z₁ := bilinForm3 (S.sphereMetric3 w) e₁ (S.sphereGen3 w)
    let z₂ := bilinForm3 (S.sphereMetric3 w) e₂ (S.sphereGen3 w)
    let v₁ := bilinForm3 (S.sphereMetric3 w) e₁ (S.horizonMeridionalVec3 w)
    let v₂ := bilinForm3 (S.sphereMetric3 w) e₂ (S.horizonMeridionalVec3 w)
    have hZ_exp : S.sphereGen3 w = z₁ • e₁ + z₂ • e₂ :=
      S.tangent_eq_orthonormal_expansion hw.1 he₁_orth he₂_orth
        he₁_unit he₂_unit he₁_e₂ hdet_pos hwZ
    have hV_exp : S.horizonMeridionalVec3 w = v₁ • e₁ + v₂ • e₂ :=
      S.tangent_eq_orthonormal_expansion hw.1 he₁_orth he₂_orth
        he₁_unit he₂_unit he₁_e₂ hdet_pos hV_tang
    have hbil_exp : ∀ (a₁ a₂ b₁ b₂ : ℝ),
        bilinForm3 (S.sphereMetric3 w) (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) =
          a₁ * b₁ + a₂ * b₂ := by
      intro a₁ a₂ b₁ b₂
      have hlin : bilinForm3 (S.sphereMetric3 w) (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) =
          a₁ * b₁ * quadForm3 (S.sphereMetric3 w) e₁ +
          a₁ * b₂ * bilinForm3 (S.sphereMetric3 w) e₁ e₂ +
          a₂ * b₁ * bilinForm3 (S.sphereMetric3 w) e₂ e₁ +
          a₂ * b₂ * quadForm3 (S.sphereMetric3 w) e₂ := by
        unfold quadForm3 bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin, he₁_unit, he₂_unit, he₁_e₂, he₂_e₁]; ring
    have hP_val : S.horizonOrbitNormSq3 w = z₁ ^ 2 + z₂ ^ 2 := by
      unfold horizonOrbitNormSq3 quadForm3
      rw [hZ_exp, hbil_exp]; ring
    have horth_val : z₁ * v₁ + z₂ * v₂ = 0 := by
      have h := hV_orth
      rw [hZ_exp, hV_exp, hbil_exp] at h
      exact h
    have harea_val : z₁ * v₂ - z₂ * v₁ = 1 := by
      have h := hV_mom
      rw [S.horizonMomentOneForm3_on_unitSphere3 hw.1, hZ_exp, hV_exp,
          det3_linear_comb2] at h
      calc
        z₁ * v₂ - z₂ * v₁
          = (z₁ * v₂ - z₂ * v₁) * (Real.sqrt (S.sphereMetric3 w).det * det3 w e₁ e₂) := by
              rw [hvol_one, mul_one]
        _ = Real.sqrt (S.sphereMetric3 w).det * ((z₁ * v₂ - z₂ * v₁) * det3 w e₁ e₂) := by
              ring
        _ = 1 := h
    have hV_val : quadForm3 (S.sphereMetric3 w) (S.horizonMeridionalVec3 w) = v₁ ^ 2 + v₂ ^ 2 := by
      unfold quadForm3
      rw [hV_exp, hbil_exp]; ring
    have hprod_one : (z₁ ^ 2 + z₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) = 1 := by
      calc
        (z₁ ^ 2 + z₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2)
          = (z₁ * v₁ + z₂ * v₂) ^ 2 + (z₁ * v₂ - z₂ * v₁) ^ 2 := by ring
        _ = 0 ^ 2 + 1 ^ 2 := by rw [horth_val, harea_val]
        _ = 1 := by norm_num
    rw [hV_val]
    rw [← hP_val] at hprod_one
    exact eq_inv_of_mul_eq_one_right hprod_one
  exact ⟨hV_tang, hV_orth, hV_mom, hV_norm⟩

lemma eq_zero_of_tangent_orth_moment_zero (S : RotatingDegenerateVacuumExterior4)
    {w Y : Vec3} (hw : w ∈ S.regSphere3)
    (hY_tang : (∑ i : Fin 3, w i * Y i) = 0)
    (hY_orth : bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) Y = 0)
    (hY_mom : S.horizonMomentOneForm3 w Y = 0) :
    Y = 0 := by
  have hr : w ∈ S.regShell3 := S.regSphere3_sub_regShell3 hw
  have hsqrt_ne : Real.sqrt (S.sphereMetric3 w).det ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hr.2.1)
  have hP_ne : S.horizonOrbitNormSq3 w ≠ 0 := ne_of_gt hr.2.2.1
  have hr2_ne : euclidNormSq3 (S.sphereGen3 w) ≠ 0 := ne_of_gt hr.2.2.2
  have hdec := euclid_tangent_decomp3 hw.1 hw.2 (S.sphereGen3_tangent_unitSphere3 hw.1) hY_tang
  let c₁ := (∑ i : Fin 3, S.sphereGen3 w i * Y i) / euclidNormSq3 (S.sphereGen3 w)
  let c₂ := (∑ i : Fin 3, cross3 w (S.sphereGen3 w) i * Y i) / euclidNormSq3 (S.sphereGen3 w)
  change Y = c₁ • S.sphereGen3 w + c₂ • cross3 w (S.sphereGen3 w) at hdec
  have hc₂_0 : c₂ = 0 := by
    have hm := hY_mom
    rw [S.horizonMomentOneForm3_on_unitSphere3 hw.1, hdec] at hm
    have hd_lin :
        det3 w (S.sphereGen3 w) (c₁ • S.sphereGen3 w + c₂ • cross3 w (S.sphereGen3 w)) =
          c₂ * euclidNormSq3 (S.sphereGen3 w) := by
      have hd_ZW : det3 w (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) =
          euclidNormSq3 (S.sphereGen3 w) := by
        rw [det3_eq_dot_cross3]
        have hcr := euclidNormSq3_cross3 w (S.sphereGen3 w)
        have hw1 : euclidNormSq3 w = 1 := hw.1
        have hwZ : (∑ i : Fin 3, w i * S.sphereGen3 w i) = 0 :=
          S.sphereGen3_tangent_unitSphere3 hw.1
        rw [hw1, hwZ] at hcr
        calc
          (∑ i : Fin 3, cross3 w (S.sphereGen3 w) i * cross3 w (S.sphereGen3 w) i)
            = euclidNormSq3 (cross3 w (S.sphereGen3 w)) := by
                unfold euclidNormSq3; simp only [sq]
          _ = euclidNormSq3 (S.sphereGen3 w) := by linarith
      have hd_lin2 :
          det3 w (S.sphereGen3 w) (c₁ • S.sphereGen3 w + c₂ • cross3 w (S.sphereGen3 w)) =
            c₂ * det3 w (S.sphereGen3 w) (cross3 w (S.sphereGen3 w)) := by
        simp only [det3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hd_lin2, hd_ZW]
    rw [hd_lin] at hm
    have h1 : c₂ * euclidNormSq3 (S.sphereGen3 w) = 0 :=
      (mul_eq_zero.mp hm).resolve_left hsqrt_ne
    exact (mul_eq_zero.mp h1).resolve_right hr2_ne
  rw [hc₂_0, zero_smul, add_zero] at hdec
  have hc₁_0 : c₁ = 0 := by
    have ho := hY_orth
    rw [hdec] at ho
    have hsm : bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (c₁ • S.sphereGen3 w) =
        c₁ * S.horizonOrbitNormSq3 w := by
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsm] at ho
    exact (mul_eq_zero.mp ho).resolve_right hP_ne
  rw [hdec, hc₁_0, zero_smul]

lemma tangent_decomp_meridional_axial (S : RotatingDegenerateVacuumExterior4)
    {w X_3 : Vec3} (hw : w ∈ S.regSphere3)
    (hX : (∑ i : Fin 3, w i * X_3 i) = 0) :
    X_3 =
      (S.horizonMomentOneForm3 w X_3) • S.horizonMeridionalVec3 w +
      (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) •
        S.sphereGen3 w := by
  obtain ⟨hV_tang, hV_orth, hV_mom, -⟩ := S.horizonMeridionalVec3_props hw
  have hP_ne : S.horizonOrbitNormSq3 w ≠ 0 :=
    ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hw)
  have hwZ : (∑ i : Fin 3, w i * S.sphereGen3 w i) = 0 := S.sphereGen3_tangent_unitSphere3 hw.1
  let R_vec :=
    (S.horizonMomentOneForm3 w X_3) • S.horizonMeridionalVec3 w +
    (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) •
      S.sphereGen3 w
  suffices hdiff : X_3 - R_vec = 0 by exact sub_eq_zero.mp hdiff
  apply S.eq_zero_of_tangent_orth_moment_zero hw
  · dsimp only [R_vec]
    have hcalc : (∑ i : Fin 3, w i * (X_3 - ((S.horizonMomentOneForm3 w X_3) •
        S.horizonMeridionalVec3 w +
        (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) •
          S.sphereGen3 w)) i) =
        (∑ i : Fin 3, w i * X_3 i) -
        (S.horizonMomentOneForm3 w X_3) * (∑ i : Fin 3, w i * S.horizonMeridionalVec3 w i) -
        (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) *
          (∑ i : Fin 3, w i * S.sphereGen3 w i) := by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hcalc, hX, hV_tang, hwZ]; ring
  · dsimp only [R_vec]
    have hlin : bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w)
        (X_3 - ((S.horizonMomentOneForm3 w X_3) • S.horizonMeridionalVec3 w +
          (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) •
            S.sphereGen3 w)) =
        bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 -
        (S.horizonMomentOneForm3 w X_3) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) (S.horizonMeridionalVec3 w) -
        (bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3 / S.horizonOrbitNormSq3 w) *
          S.horizonOrbitNormSq3 w := by
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin, hV_orth, div_mul_cancel₀ _ hP_ne]; ring
  · dsimp only [R_vec]
    rw [map_sub, map_add, map_smul, map_smul, hV_mom]
    have hZ_mom : S.horizonMomentOneForm3 w (S.sphereGen3 w) = 0 := by
      rw [S.horizonMomentOneForm3_on_unitSphere3 hw.1]
      have hd0 : det3 w (S.sphereGen3 w) (S.sphereGen3 w) = 0 := by simp only [det3]; ring
      rw [hd0, mul_zero]
    rw [hZ_mom]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, sub_self]

lemma sphereFlow3_preserves_regSphere3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ S.regSphere3) :
    S.sphereFlow3 α w ∈ S.regSphere3 := by
  refine ⟨S.sphereFlow3_preserves_unitSphere3 α hw.1, ?_⟩
  intro hZ0
  have hP := S.horizonOrbitNormSq3_pos_on_regSphere3 hw
  rw [← S.horizonOrbitNormSq3_flow_invariant α hw.1] at hP
  unfold horizonOrbitNormSq3 quadForm3 bilinForm3 at hP
  rw [hZ0] at hP
  simp at hP

lemma fderiv_sphereFlow3_horizonMeridionalVec3 (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ S.regSphere3) :
    fderiv ℝ (S.sphereFlow3 α) w (S.horizonMeridionalVec3 w) =
      S.horizonMeridionalVec3 (S.sphereFlow3 α w) := by
  let w' := S.sphereFlow3 α w
  have hw' : w' ∈ S.regSphere3 := S.sphereFlow3_preserves_regSphere3 α hw
  obtain ⟨hV_tang, hV_orth, hV_mom, -⟩ := S.horizonMeridionalVec3_props hw
  obtain ⟨hV'_tang, hV'_orth, hV'_mom, -⟩ := S.horizonMeridionalVec3_props hw'
  have hwZ : (∑ i : Fin 3, w i * S.sphereGen3 w i) = 0 := S.sphereGen3_tangent_unitSphere3 hw.1
  let W := fderiv ℝ (S.sphereFlow3 α) w (S.horizonMeridionalVec3 w)
  have hW_tang : (∑ i : Fin 3, w' i * W i) = 0 :=
    S.fderiv_sphereFlow3_tangent α hw.1 hV_tang
  have hW_orth : bilinForm3 (S.sphereMetric3 w') (S.sphereGen3 w') W = 0 := by
    rw [← S.fderiv_sphereFlow3_sphereGen3 α (S.unitSphere3_sub_sphereShell3 hw.1)]
    dsimp only [W, w']
    rw [S.sphereFlow3_isometry_tangent α hw.1 hwZ hV_tang]
    exact hV_orth
  have hW_mom : S.horizonMomentOneForm3 w' W = 1 := by
    rw [S.horizonMomentOneForm3_on_unitSphere3 hw'.1,
        ← S.fderiv_sphereFlow3_sphereGen3 α (S.unitSphere3_sub_sphereShell3 hw.1)]
    dsimp only [W, w']
    rw [S.sphereAreaForm3_flow_invariant hw.1 hwZ hV_tang α,
        ← S.horizonMomentOneForm3_on_unitSphere3 hw.1]
    exact hV_mom
  suffices hdiff : W - S.horizonMeridionalVec3 w' = 0 by exact sub_eq_zero.mp hdiff
  apply S.eq_zero_of_tangent_orth_moment_zero hw'
  · have hcalc : (∑ i : Fin 3, w' i * (W - S.horizonMeridionalVec3 w') i) =
        (∑ i : Fin 3, w' i * W i) - (∑ i : Fin 3, w' i * S.horizonMeridionalVec3 w' i) := by
      simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    rw [hcalc, hW_tang, hV'_tang, sub_zero]
  · have hcalc : bilinForm3 (S.sphereMetric3 w') (S.sphereGen3 w')
        (W - S.horizonMeridionalVec3 w') =
        bilinForm3 (S.sphereMetric3 w') (S.sphereGen3 w') W -
        bilinForm3 (S.sphereMetric3 w') (S.sphereGen3 w') (S.horizonMeridionalVec3 w') := by
      unfold bilinForm3
      simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    rw [hcalc, hW_orth, hV'_orth, sub_zero]
  · rw [map_sub, hW_mom, hV'_mom, sub_self]

/-- Meridional component `B_u(w) = ω_H(w)(V_u3(w))` of the horizon twist 1-form on `S.regShell3`. -/
def horizonTwistMeridional3 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : ℝ :=
  S.horizonTwistForm3 w (S.horizonMeridionalVec3 w)

/-- Axial component `B_φ(w) = ω_H(w)(Z(w))` of the horizon twist 1-form on `S.outwardShell3`. -/
def horizonTwistAxial3 (S : RotatingDegenerateVacuumExterior4) (w : Vec3) : ℝ :=
  S.horizonTwistForm3 w (S.sphereGen3 w)

lemma contDiffOn_horizonTwistMeridional3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonTwistMeridional3 S.regShell3 := by
  change ContDiffOn ℝ (⊤ : ℕ∞)
    ((fun q : Vec3 × Vec3 => S.horizonTwistForm3 q.1 q.2) ∘
      fun w : Vec3 => (w, S.horizonMeridionalVec3 w)) S.regShell3
  exact S.contDiffOn_horizonTwistForm3_joint.comp
    (contDiffOn_id.prodMk S.contDiffOn_horizonMeridionalVec3)
    fun _ hw => ⟨hw.1, trivial⟩

lemma contDiffOn_horizonTwistAxial3 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) S.horizonTwistAxial3 S.outwardShell3 := by
  change ContDiffOn ℝ (⊤ : ℕ∞)
    ((fun q : Vec3 × Vec3 => S.horizonTwistForm3 q.1 q.2) ∘
      fun w : Vec3 => (w, S.sphereGen3 w)) S.outwardShell3
  exact S.contDiffOn_horizonTwistForm3_joint.comp
    (contDiffOn_id.prodMk (S.contDiffOn_sphereGen3.mono S.outwardShell3_sub_sphereShell3))
    fun _ hw => ⟨hw, trivial⟩

lemma horizonTwistMeridional3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ S.regSphere3) :
    S.horizonTwistMeridional3 (S.sphereFlow3 α w) = S.horizonTwistMeridional3 w := by
  unfold horizonTwistMeridional3
  rw [← S.fderiv_sphereFlow3_horizonMeridionalVec3 α hw,
      S.horizonTwistForm3_flow_invariant α hw.1 (S.horizonMeridionalVec3_props hw).1]

lemma horizonTwistAxial3_flow_invariant (S : RotatingDegenerateVacuumExterior4)
    (α : ℝ) {w : Vec3} (hw : w ∈ unitSphere3) :
    S.horizonTwistAxial3 (S.sphereFlow3 α w) = S.horizonTwistAxial3 w := by
  unfold horizonTwistAxial3
  rw [← S.fderiv_sphereFlow3_sphereGen3 α (S.unitSphere3_sub_sphereShell3 hw),
      S.horizonTwistForm3_flow_invariant α hw (S.sphereGen3_tangent_unitSphere3 hw)]

/-! ### 5. Local meridional curve `σ_u`, 2D flow-box, and corotating vacuum pullback -/

lemma stationaryFlow4_eq_add_smul (s : ℝ) (z : Vec4) :
    stationaryFlow4 s z = z + s • basisVec4 0 := by
  ext μ
  cases μ using Fin.cases with
  | zero => simp [stationaryFlow4, spacetimePoint4, basisVec4]
  | succ i => simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4]

lemma g_stationaryFlow4_eq (S : RotatingDegenerateVacuumExterior4)
    (s : ℝ) {z : Vec4} (hz : z ∈ stationaryCylinder4 S.Ω₃) :
    S.g (stationaryFlow4 s z) = S.g z := by
  ext μ ν
  have hmem : ∀ t : ℝ, stationaryFlow4 t z ∈ stationaryCylinder4 S.Ω₃ := by
    intro t
    change spatialProj4 (stationaryFlow4 t z) ∈ S.Ω₃
    have hsp : spatialProj4 (stationaryFlow4 t z) = spatialProj4 z := by
      ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    rw [hsp]; exact hz
  have hderiv0 : ∀ t : ℝ, HasDerivAt (fun r : ℝ => S.g (stationaryFlow4 r z) μ ν) 0 t := by
    intro t
    have hzt := hmem t
    have hg_d : DifferentiableAt ℝ (fun y => S.g y μ ν) (z + t • basisVec4 0) := by
      rw [← stationaryFlow4_eq_add_smul t z]
      exact (((S.vacuum.smooth μ ν).contDiffAt (S.vacuum.open_domain.mem_nhds hzt)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd := hg_d.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift_basisVec4 z 0 t)
    simp_rw [← stationaryFlow4_eq_add_smul _ z] at hd
    change HasDerivAt (fun r : ℝ => S.g (stationaryFlow4 r z) μ ν)
      (pderiv4 0 (fun y => S.g y μ ν) (stationaryFlow4 t z)) t at hd
    have hkill := S.stationary_killing.killing (stationaryFlow4 t z) hzt μ ν
    unfold lieDerivMetric4 stationaryVec4 at hkill
    simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4,
      Fin.sum_univ_four, Fin.isValue, ↓reduceIte, one_mul] at hkill
    have hp0 : pderiv4 0 (fun y => S.g y μ ν) (stationaryFlow4 t z) = 0 := by
      have : (1 : Fin 4) ≠ 0 := by decide
      have : (2 : Fin 4) ≠ 0 := by decide
      have : (3 : Fin 4) ≠ 0 := by decide
      simp only [‹(1 : Fin 4) ≠ 0›, ‹(2 : Fin 4) ≠ 0›, ‹(3 : Fin 4) ≠ 0›,
        ↓reduceIte, zero_mul, add_zero] at hkill
      exact hkill
    rwa [hp0] at hd
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hderiv0 t).differentiableAt)
    (fun t => (hderiv0 t).deriv) s 0
  have hz0 : stationaryFlow4 0 z = z := by rw [stationaryFlow4_eq_add_smul]; simp
  rwa [hz0] at hconst

lemma exists_smooth_antideriv_Ioo {u₀ r₁ : ℝ} (hr₁ : 0 < r₁)
    {g_fn : ℝ → ℝ} (hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_fn (Set.Ioo (u₀ - r₁) (u₀ + r₁))) :
    ∃ α_fn : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) α_fn (Set.Ioo (u₀ - r₁) (u₀ + r₁)) ∧
      α_fn u₀ = 0 ∧
      ∀ u ∈ Set.Ioo (u₀ - r₁) (u₀ + r₁), HasDerivAt α_fn (-g_fn u) u := by
  let I_r : Set ℝ := Set.Ioo (u₀ - r₁) (u₀ + r₁)
  have hu₀_Ir : u₀ ∈ I_r := ⟨by linarith, by linarith⟩
  let U1 : Set (Fin 1 → ℝ) := {v : Fin 1 → ℝ | v 0 ∈ I_r}
  have hU1_open : IsOpen U1 := isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))
  let K_int : ℝ × (Fin 1 → ℝ) → ℝ := fun p =>
    (2 * Real.sin p.1 * Real.cos p.1) * g_fn (u₀ + Real.sin p.1 ^ 2 * (p.2 0 - u₀))
  let α_fn : ℝ → ℝ := fun u =>
    -(u - u₀) * ∫ θ in (0 : ℝ)..(Real.pi / 2), K_int (θ, fun _ => u)
  have hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α_fn I_r := by
    have harg_maps : MapsTo (fun p : ℝ × (Fin 1 → ℝ) => u₀ + Real.sin p.1 ^ 2 * (p.2 0 - u₀))
        ((Set.univ : Set ℝ) ×ˢ U1) I_r := by
      rintro ⟨θ, v⟩ ⟨-, hv⟩
      change u₀ - r₁ < u₀ + Real.sin θ ^ 2 * (v 0 - u₀) ∧
        u₀ + Real.sin θ ^ 2 * (v 0 - u₀) < u₀ + r₁
      have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      rcases le_or_gt 0 (v 0 - u₀) with hnn | hneg
      · have hle : Real.sin θ ^ 2 * (v 0 - u₀) ≤ 1 * (v 0 - u₀) :=
          mul_le_mul_of_nonneg_right hs1 hnn
        have hge : 0 ≤ Real.sin θ ^ 2 * (v 0 - u₀) := mul_nonneg hs0 hnn
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · have hge : 1 * (v 0 - u₀) ≤ Real.sin θ ^ 2 * (v 0 - u₀) :=
          mul_le_mul_of_nonpos_right hs1 (le_of_lt hneg)
        have hle : Real.sin θ ^ 2 * (v 0 - u₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_lt hneg)
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 1 → ℝ) => u₀ + Real.sin p.1 ^ 2 * (p.2 0 - u₀)) :=
      contDiff_const.add (((Real.contDiff_sin.comp contDiff_fst).pow 2).mul
        (((coordCLMFin 1 0).contDiff.comp contDiff_snd).sub contDiff_const))
    have hK_cd : ContDiffOn ℝ (⊤ : ℕ∞) K_int ((Set.univ : Set ℝ) ×ˢ U1) :=
      ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
        (Real.contDiff_cos.comp contDiff_fst)).contDiffOn.mul
        (hg_cd.comp harg_cd.contDiffOn harg_maps)
    have hint_U1 := contDiffOn_top_intervalIntegral_fin hU1_open hK_cd 0 (Real.pi / 2)
    have hin1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (fun _ : Fin 1 => u)) :=
      contDiff_pi.mpr fun _ => contDiff_id
    have hcomp_int : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : ℝ => ∫ θ in (0 : ℝ)..(Real.pi / 2), K_int (θ, fun _ => u)) I_r :=
      hint_U1.comp hin1.contDiffOn fun u hu => hu
    exact (contDiffOn_id.sub contDiffOn_const).neg.mul hcomp_int
  have hα_eq_int : ∀ u ∈ I_r, α_fn u = - ∫ s in u₀..u, g_fn s := by
    intro u hu
    let φ : ℝ → ℝ := fun θ => u₀ + Real.sin θ ^ 2 * (u - u₀)
    have hφ_hd : ∀ θ : ℝ, HasDerivAt φ ((2 * Real.sin θ * Real.cos θ) * (u - u₀)) θ := by
      intro θ
      have hsin2 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have heq : (fun t : ℝ => Real.sin t ^ 2) = fun t : ℝ => Real.sin t * Real.sin t := by
          ext t; ring
        rw [heq]
        convert (Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ) using 1; ring
      simpa [φ] using (hsin2.mul_const (u - u₀)).const_add u₀
    have hφ_maps : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), φ θ ∈ I_r := by
      intro θ _
      have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
      have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      rcases le_or_gt 0 (u - u₀) with hnn | hneg
      · have hle : Real.sin θ ^ 2 * (u - u₀) ≤ 1 * (u - u₀) :=
          mul_le_mul_of_nonneg_right hs1 hnn
        have hge : 0 ≤ Real.sin θ ^ 2 * (u - u₀) := mul_nonneg hs0 hnn
        exact ⟨by dsimp [φ]; linarith [hu.1], by dsimp [φ]; linarith [hu.2]⟩
      · have hge : 1 * (u - u₀) ≤ Real.sin θ ^ 2 * (u - u₀) :=
          mul_le_mul_of_nonpos_right hs1 (le_of_lt hneg)
        have hle : Real.sin θ ^ 2 * (u - u₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs0 (le_of_lt hneg)
        exact ⟨by dsimp [φ]; linarith [hu.1], by dsimp [φ]; linarith [hu.2]⟩
    have hg_cont_im : ContinuousOn g_fn (φ '' Set.uIcc 0 (Real.pi / 2)) :=
      hg_cd.continuousOn.mono (by rintro _ ⟨θ, hθ, rfl⟩; exact hφ_maps θ hθ)
    have hφ'_cont : Continuous (fun θ : ℝ => (2 * Real.sin θ * Real.cos θ) * (u - u₀)) :=
      ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul continuous_const
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (fun θ _ => hφ_hd θ) hφ'_cont.continuousOn hg_cont_im
    have hφ0 : φ 0 = u₀ := by simp [φ]
    have hφ1 : φ (Real.pi / 2) = u := by simp [φ]
    rw [hφ0, hφ1] at hcomp
    rw [← hcomp]
    dsimp only [α_fn, K_int, φ]
    rw [show -(u - u₀) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          2 * Real.sin θ * Real.cos θ * g_fn (u₀ + Real.sin θ ^ 2 * (u - u₀)) =
        - ((u - u₀) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          2 * Real.sin θ * Real.cos θ * g_fn (u₀ + Real.sin θ ^ 2 * (u - u₀))) by ring,
        ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [Function.comp_apply]; ring
  refine ⟨α_fn, hα_cd, ?_, fun u hu => ?_⟩
  · rw [hα_eq_int u₀ hu₀_Ir, intervalIntegral.integral_same, neg_zero]
  · let a_cl : ℝ := (u₀ - r₁ + min u₀ u) / 2
    let b_cl : ℝ := (u₀ + r₁ + max u₀ u) / 2
    have ha_lt : u₀ - r₁ < a_cl := by
      dsimp only [a_cl]; have := lt_min hu₀_Ir.1 hu.1; linarith
    have ha_le : a_cl < min u₀ u := by
      dsimp only [a_cl]; have := lt_min hu₀_Ir.1 hu.1; linarith
    have hb_ge : max u₀ u < b_cl := by
      dsimp only [b_cl]; have := max_lt hu₀_Ir.2 hu.2; linarith
    have hb_gt : b_cl < u₀ + r₁ := by
      dsimp only [b_cl]; have := max_lt hu₀_Ir.2 hu.2; linarith
    have hab : a_cl ≤ b_cl := le_of_lt (lt_trans (lt_of_lt_of_le ha_le (min_le_max)) hb_ge)
    let clamp_fn : ℝ → ℝ := fun s => max a_cl (min b_cl s)
    have hcl_cont : Continuous clamp_fn :=
      continuous_const.max (continuous_const.min continuous_id)
    have hcl_mem : ∀ s : ℝ, clamp_fn s ∈ I_r := fun s => by
      dsimp only [clamp_fn]
      have h1 : a_cl ≤ max a_cl (min b_cl s) := le_max_left _ _
      have h2 : max a_cl (min b_cl s) ≤ b_cl := max_le hab (min_le_left _ _)
      exact ⟨lt_of_lt_of_le ha_lt h1, lt_of_le_of_lt h2 hb_gt⟩
    let g_cl : ℝ → ℝ := fun s => g_fn (clamp_fn s)
    have hg_cl_cont : Continuous g_cl :=
      hg_cd.continuousOn.comp_continuous hcl_cont hcl_mem
    have hcl_id : ∀ s ∈ Set.Ioo a_cl b_cl, clamp_fn s = s := fun s hs => by
      dsimp only [clamp_fn]
      rw [min_eq_right (le_of_lt hs.2), max_eq_right (le_of_lt hs.1)]
    have hu_ab : u ∈ Set.Ioo a_cl b_cl :=
      ⟨lt_of_lt_of_le ha_le (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hb_ge⟩
    have hu₀_ab : u₀ ∈ Set.Ioo a_cl b_cl :=
      ⟨lt_of_lt_of_le ha_le (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb_ge⟩
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hg_cl_cont.intervalIntegrable u₀ u)
      (hg_cl_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds u))
      hg_cl_cont.continuousAt).fun_neg
    dsimp only [g_cl] at hd
    rw [hcl_id u hu_ab] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu_ab] with s hs
    have hs_Ir : s ∈ I_r := ⟨lt_trans ha_lt hs.1, lt_trans hs.2 hb_gt⟩
    rw [hα_eq_int s hs_Ir]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht_ab : t ∈ Set.Ioo a_cl b_cl :=
      ⟨lt_of_lt_of_le (lt_min hu₀_ab.1 hs.1) ht.1,
       lt_of_le_of_lt ht.2 (max_lt hu₀_ab.2 hs.2)⟩
    rw [hcl_id t ht_ab]

lemma exists_local_meridional_curve (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)))
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w)
    {w₀ : Vec3} (hw₀ : w₀ ∈ S.regSphere3) :
    ∃ (r₁ : ℝ) (σ_u : ℝ → Vec3),
      0 < r₁ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_u (Set.Ioo (U_H w₀ - r₁) (U_H w₀ + r₁)) ∧
      σ_u (U_H w₀) = w₀ ∧
      (∀ u ∈ Set.Ioo (U_H w₀ - r₁) (U_H w₀ + r₁),
        σ_u u ∈ S.regSphere3 ∧
        U_H (σ_u u) = u ∧
        HasDerivAt σ_u (S.horizonMeridionalVec3 (σ_u u)) u) := by
  let u₀ := U_H w₀
  let Z₀ := S.sphereGen3 w₀
  have hw₀_reg : w₀ ∈ S.regShell3 := S.regSphere3_sub_regShell3 hw₀
  have hw₀_ext : w₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w₀
    have h1 : euclidNormSq3 w₀ = 1 := hw₀.1
    rw [h1]; norm_num
  let U_dom : Set Vec3 := S.regShell3 ∩ exteriorBall3 (1 / 2 : ℝ)
  have hU_dom_open : IsOpen U_dom := S.isOpen_regShell3.inter (isOpen_exteriorBall3 (1 / 2 : ℝ))
  have hw₀_U : w₀ ∈ U_dom := ⟨hw₀_reg, hw₀_ext⟩
  let F_loc : Vec3 → Vec3 := fun y =>
    ![euclidNormSq3 y - 1, U_H y, ∑ i : Fin 3, Z₀ i * (y i - w₀ i)]
  have hF_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_loc U_dom := by
    rw [contDiffOn_pi]
    intro k
    fin_cases k
    · dsimp only [F_loc, Matrix.cons_val_zero]
      exact contDiff_euclidNormSq3.contDiffOn.sub contDiffOn_const
    · dsimp only [F_loc, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hU_cd.mono fun _ hy => hy.2
    · change ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 => ∑ i : Fin 3, Z₀ i * (y i - w₀ i)) U_dom
      exact ContDiffOn.sum fun i _ =>
        contDiffOn_const.mul (((coordCLM3 i).contDiff.contDiffOn).sub contDiffOn_const)
  have hF_loc_w₀ : F_loc w₀ = ![0, u₀, 0] := by
    have h1 : euclidNormSq3 w₀ = 1 := hw₀.1
    ext k; fin_cases k <;> simp [F_loc, h1, u₀]
  let L_loc : Vec3 →L[ℝ] Vec3 :=
    (∑ i : Fin 3, (2 * w₀ i) • coordCLM3 i).smulRight (basisVec3 0) +
    (S.horizonMomentOneForm3 w₀).smulRight (basisVec3 1) +
    (∑ i : Fin 3, (Z₀ i) • coordCLM3 i).smulRight (basisVec3 2)
  have hF_loc_hd : HasFDerivAt F_loc L_loc w₀ := by
    have hk0 : HasFDerivAt (fun y : Vec3 => euclidNormSq3 y - 1)
        (∑ i : Fin 3, (2 * w₀ i) • coordCLM3 i) w₀ := by
      have heq_sq : euclidNormSq3 = fun z : Vec3 => ∑ i : Fin 3, z i * z i := by
        ext z; simp [euclidNormSq3, sq]
      have hsum : HasFDerivAt euclidNormSq3 (∑ i : Fin 3, (2 * w₀ i) • coordCLM3 i) w₀ := by
        rw [heq_sq]
        refine HasFDerivAt.fun_sum fun i _ => ?_
        have hp := ((coordCLM3 i).hasFDerivAt (x := w₀)).mul
          ((coordCLM3 i).hasFDerivAt (x := w₀))
        have hL : w₀ i • coordCLM3 i + w₀ i • coordCLM3 i = (2 * w₀ i) • coordCLM3 i := by
          ext z; simp [coordCLM3]; ring
        change HasFDerivAt (fun z : Vec3 => z i * z i) _ w₀ at hp
        rwa [coordCLM3_apply, hL] at hp
      exact hsum.sub_const 1
    have hk1 : HasFDerivAt U_H (S.horizonMomentOneForm3 w₀) w₀ := hU_hd w₀ hw₀_ext
    have hk2 : HasFDerivAt (fun y : Vec3 => ∑ i : Fin 3, Z₀ i * (y i - w₀ i))
        (∑ i : Fin 3, (Z₀ i) • coordCLM3 i) w₀ := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      simpa using (((coordCLM3 i).hasFDerivAt (x := w₀)).sub_const (w₀ i)).const_mul (Z₀ i)
    have hF_eq : F_loc = fun y =>
        (euclidNormSq3 y - 1) • basisVec3 0 +
        (U_H y) • basisVec3 1 +
        (∑ i : Fin 3, Z₀ i * (y i - w₀ i)) • basisVec3 2 := by
      ext y k; fin_cases k <;> simp [F_loc, basisVec3]
    rw [hF_eq]
    exact ((hk0.smul_const (basisVec3 0)).add (hk1.smul_const (basisVec3 1))).add
      (hk2.smul_const (basisVec3 2))
  have hdet_loc : ((fderiv ℝ F_loc w₀ : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    rw [hF_loc_hd.fderiv]
    apply det_clm3_ne_zero_of_ker_trivial
    intro v hv
    have hc0 := congr_fun hv 0
    have hc1 := congr_fun hv 1
    have hc2 := congr_fun hv 2
    simp only [L_loc, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, basisVec3, coordCLM3_apply, smul_eq_mul] at hc0 hc1 hc2
    have h0_ne1 : (0 : Fin 3) ≠ 1 := by decide
    have h0_ne2 : (0 : Fin 3) ≠ 2 := by decide
    have h1_ne0 : (1 : Fin 3) ≠ 0 := by decide
    have h1_ne2 : (1 : Fin 3) ≠ 2 := by decide
    have h2_ne0 : (2 : Fin 3) ≠ 0 := by decide
    have h2_ne1 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h0_ne1, h0_ne2, h1_ne0, h1_ne2, h2_ne0, h2_ne1,
      mul_one, mul_zero, add_zero, zero_add] at hc0 hc1 hc2
    have hwv : (∑ i : Fin 3, w₀ i * v i) = 0 := by
      simp only [Fin.sum_univ_three] at hc0 ⊢; linarith
    have hZv : (∑ i : Fin 3, Z₀ i * v i) = 0 := hc2
    have hdec := euclid_tangent_decomp3 hw₀.1 hw₀.2 (S.sphereGen3_tangent_unitSphere3 hw₀.1) hwv
    let a := (∑ i : Fin 3, cross3 w₀ (S.sphereGen3 w₀) i * v i) /
      euclidNormSq3 (S.sphereGen3 w₀)
    change v =
      ((∑ i : Fin 3, S.sphereGen3 w₀ i * v i) / euclidNormSq3 (S.sphereGen3 w₀)) •
        S.sphereGen3 w₀ + a • cross3 w₀ (S.sphereGen3 w₀) at hdec
    dsimp only [Z₀] at hZv
    rw [hZv, zero_div, zero_smul, zero_add] at hdec
    rw [S.horizonMomentOneForm3_on_unitSphere3 hw₀.1, hdec] at hc1
    have hdet_a : det3 w₀ (S.sphereGen3 w₀) (a • cross3 w₀ (S.sphereGen3 w₀)) =
        a * euclidNormSq3 (S.sphereGen3 w₀) := by
      have h1 : det3 w₀ (S.sphereGen3 w₀) (a • cross3 w₀ (S.sphereGen3 w₀)) =
          a * det3 w₀ (S.sphereGen3 w₀) (cross3 w₀ (S.sphereGen3 w₀)) := by
        simp only [det3, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, det3_eq_dot_cross3]
      have hcr := euclidNormSq3_cross3 w₀ (S.sphereGen3 w₀)
      have hw1 : euclidNormSq3 w₀ = 1 := hw₀.1
      rw [hw1, S.sphereGen3_tangent_unitSphere3 hw₀.1] at hcr
      have hsum_cr : (∑ i : Fin 3, cross3 w₀ (S.sphereGen3 w₀) i *
          cross3 w₀ (S.sphereGen3 w₀) i) = euclidNormSq3 (S.sphereGen3 w₀) := by
        calc
          (∑ i : Fin 3, cross3 w₀ (S.sphereGen3 w₀) i * cross3 w₀ (S.sphereGen3 w₀) i)
            = euclidNormSq3 (cross3 w₀ (S.sphereGen3 w₀)) := by
                unfold euclidNormSq3; simp only [sq]
          _ = euclidNormSq3 (S.sphereGen3 w₀) := by linarith
      rw [hsum_cr]
    rw [hdet_a] at hc1
    have hsqrt_ne : Real.sqrt (S.sphereMetric3 w₀).det ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hw₀_reg.2.1)
    have hr2_ne : euclidNormSq3 (S.sphereGen3 w₀) ≠ 0 := ne_of_gt hw₀_reg.2.2.2
    have ha0 : a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hsqrt_ne)).resolve_right hr2_ne
    rw [hdec, ha0, zero_smul]
  obtain ⟨U₁, V₁, G₁, hU₁_open, hw₀_U₁, hU₁_sub, hV₁_open, hy₀_V₁, hG₁_cd,
    -, hG₁_maps, hG₁_left, hG₁_right⟩ :=
    exists_smooth_local_inverse3 hU_dom_open hF_loc_cd hw₀_U hdet_loc
  rw [hF_loc_w₀] at hy₀_V₁
  obtain ⟨r₁, hr₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hV₁_open ![0, u₀, 0] hy₀_V₁
  let I_r : Set ℝ := Set.Ioo (u₀ - r₁) (u₀ + r₁)
  have hu₀_Ir : u₀ ∈ I_r := ⟨by linarith, by linarith⟩
  have hu_in_V₁ : ∀ u ∈ I_r, (![0, u, 0] : Vec3) ∈ V₁ := by
    intro u hu
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁_pos]
    intro k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.sub_apply]
    · simp [hr₁_pos]
    · rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · simp [hr₁_pos]
  let τ_u : ℝ → Vec3 := fun u => G₁ ![0, u, 0]
  have hlin_u : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (![0, u, 0] : Vec3)) := by
    rw [contDiff_pi]
    intro k; fin_cases k
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ_u I_r :=
    hG₁_cd.comp hlin_u.contDiffOn hu_in_V₁
  have hτ_u₀ : τ_u u₀ = w₀ := by
    dsimp only [τ_u]
    rw [← hF_loc_w₀]
    exact hG₁_left w₀ hw₀_U₁
  have hτ_props : ∀ u ∈ I_r, τ_u u ∈ S.regSphere3 ∧ U_H (τ_u u) = u := by
    intro u hu
    have hF_eq : F_loc (τ_u u) = ![0, u, 0] := hG₁_right ![0, u, 0] (hu_in_V₁ u hu)
    have hτ_U : τ_u u ∈ U_dom := hU₁_sub (hG₁_maps (hu_in_V₁ u hu))
    have hc0 := congr_fun hF_eq 0
    have hc1 := congr_fun hF_eq 1
    dsimp only [F_loc, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    have hsph : τ_u u ∈ unitSphere3 := by
      change euclidNormSq3 (τ_u u) = 1; linarith
    have hZ_ne : S.sphereGen3 (τ_u u) ≠ 0 := by
      intro h0
      have hpos := hτ_U.1.2.2.2
      rw [h0] at hpos; simp [euclidNormSq3] at hpos
    exact ⟨⟨hsph, hZ_ne⟩, hc1⟩
  let τ'_u : ℝ → Vec3 := fun u => fun i => deriv (fun s => τ_u s i) u
  have hτ'_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ'_u I_r := by
    rw [contDiffOn_pi]
    intro i
    exact contDiffOn_deriv_of_isOpen isOpen_Ioo ((coordCLM3 i).contDiff.comp_contDiffOn hτ_cd)
  have hτ_hd : ∀ u ∈ I_r, HasDerivAt τ_u (τ'_u u) u := fun u hu =>
    hasDerivAt_vec3_of_coords fun i =>
      hasDerivAt_deriv_on_open isOpen_Ioo ((coordCLM3 i).contDiff.comp_contDiffOn hτ_cd) hu
  let g_int : ℝ → ℝ := fun u =>
    bilinForm3 (S.sphereMetric3 (τ_u u)) (τ'_u u) (S.sphereGen3 (τ_u u)) /
      S.horizonOrbitNormSq3 (τ_u u)
  have hτ_maps_reg : MapsTo τ_u I_r S.regShell3 :=
    fun u hu => S.regSphere3_sub_regShell3 (hτ_props u hu).1
  have hτ_maps_sh : MapsTo τ_u I_r S.sphereShell3 :=
    fun u hu => S.unitSphere3_sub_sphereShell3 (hτ_props u hu).1.1
  have hg_int_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_int I_r := by
    have hZ_τ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.sphereGen3 (τ_u u)) I_r :=
      S.contDiffOn_sphereGen3.comp hτ_cd hτ_maps_sh
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => bilinForm3 (S.sphereMetric3 (τ_u u)) (τ'_u u) (S.sphereGen3 (τ_u u))) I_r := by
      unfold bilinForm3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((coordCLM3 i).contDiff.comp_contDiffOn hτ'_cd).mul
          ((S.contDiffOn_sphereMetric3 i j).comp hτ_cd hτ_maps_sh)).mul
          ((coordCLM3 j).contDiff.comp_contDiffOn hZ_τ)
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => S.horizonOrbitNormSq3 (τ_u u)) I_r := by
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((coordCLM3 i).contDiff.comp_contDiffOn hZ_τ).mul
          ((S.contDiffOn_sphereMetric3 i j).comp hτ_cd hτ_maps_sh)).mul
          ((coordCLM3 j).contDiff.comp_contDiffOn hZ_τ)
    exact hnum.div hden fun u hu => ne_of_gt (hτ_maps_reg hu).2.2.1
  obtain ⟨α_shift, hα_cd, hα_u₀, hα_hd⟩ := exists_smooth_antideriv_Ioo hr₁_pos hg_int_cd
  let σ_u : ℝ → Vec3 := fun u => S.sphereFlow3 (α_shift u) (τ_u u)
  have hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_u I_r := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) ∘ fun u : ℝ => (α_shift u, τ_u u)) I_r
    exact S.contDiffOn_sphereFlow3.comp (hα_cd.prodMk hτ_cd) fun u hu => ⟨trivial, hτ_maps_sh hu⟩
  have hσ_u₀ : σ_u u₀ = w₀ := by
    dsimp only [σ_u]
    rw [hα_u₀, hτ_u₀, S.sphereFlow3_zero (S.unitSphere3_sub_sphereShell3 hw₀.1)]
  refine ⟨r₁, σ_u, hr₁_pos, hσ_cd, hσ_u₀, fun u hu => ?_⟩
  obtain ⟨hτ_reg, hτ_U⟩ := hτ_props u hu
  have hσ_reg : σ_u u ∈ S.regSphere3 := S.sphereFlow3_preserves_regSphere3 (α_shift u) hτ_reg
  have hσ_U : U_H (σ_u u) = u := by
    dsimp only [σ_u]
    rw [hU_flow (α_shift u) (τ_u u) hτ_reg.1, hτ_U]
  let σ'_u : Vec3 := fun i => deriv (fun s => σ_u s i) u
  have hσ_hd_raw : HasDerivAt σ_u σ'_u u :=
    hasDerivAt_vec3_of_coords fun i =>
      hasDerivAt_deriv_on_open isOpen_Ioo ((coordCLM3 i).contDiff.comp_contDiffOn hσ_cd) hu
  have hfl_joint_at : DifferentiableAt ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
      (α_shift u, τ_u u) :=
    (((S.contDiffOn_sphereFlow3.contDiffAt
      ((isOpen_univ.prod S.isOpen_sphereShell3).mem_nhds
        ⟨trivial, hτ_maps_sh hu⟩)).of_le (by simp)).differentiableAt one_ne_zero)
  have hpart_α : fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
      (α_shift u, τ_u u) ((1 : ℝ), (0 : Vec3)) = S.sphereGen3 (σ_u u) := by
    have hin : HasDerivAt (fun s : ℝ => (α_shift u + s, τ_u u)) ((1 : ℝ), (0 : Vec3)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => α_shift u + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (α_shift u)
      exact h1.prodMk (hasDerivAt_const (0 : ℝ) (τ_u u))
    have hd1 : HasDerivAt (fun s : ℝ => S.sphereFlow3 (α_shift u + s) (τ_u u))
        (fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
          (α_shift u, τ_u u) ((1 : ℝ), (0 : Vec3))) 0 := by
      have hat : HasFDerivAt (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
          (fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) (α_shift u, τ_u u))
          (α_shift u + 0, τ_u u) := by
        rw [add_zero]; exact hfl_joint_at.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt 0
        (l := fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
        (f := fun s : ℝ => (α_shift u + s, τ_u u)) hat hin
    have heq_s : (fun s : ℝ => S.sphereFlow3 (α_shift u + s) (τ_u u)) =
        fun s : ℝ => S.sphereFlow3 s (σ_u u) := by
      ext s k
      rw [add_comm, S.sphereFlow3_add s (α_shift u) (hτ_maps_sh hu)]
    have hd2 : HasDerivAt (fun s : ℝ => S.sphereFlow3 s (σ_u u)) (S.sphereGen3 (σ_u u)) 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 (S.unitSphere3_sub_sphereShell3 hσ_reg.1) 0
      rwa [← S.sphereGen3_eq_fderiv (S.unitSphere3_sub_sphereShell3 hσ_reg.1)] at h0
    rw [heq_s] at hd1
    exact hd1.unique hd2
  have hpart_w : fderiv ℝ (fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
      (α_shift u, τ_u u) ((0 : ℝ), τ'_u u) =
      fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u) := by
    have hin : HasFDerivAt (fun w : Vec3 => (α_shift u, w))
        (ContinuousLinearMap.inr ℝ ℝ Vec3) (τ_u u) :=
      (hasFDerivAt_const (α_shift u) (τ_u u)).prodMk (hasFDerivAt_id (τ_u u))
    have hc := hfl_joint_at.hasFDerivAt.comp (τ_u u) hin
    change HasFDerivAt (S.sphereFlow3 (α_shift u)) _ (τ_u u) at hc
    exact congr_arg (fun T : Vec3 →L[ℝ] Vec3 => T (τ'_u u)) hc.fderiv.symm
  have hσ'_eq : σ'_u =
      (-g_int u) • S.sphereGen3 (σ_u u) +
      fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u) := by
    have hin : HasDerivAt (fun s : ℝ => (α_shift s, τ_u s)) (-g_int u, τ'_u u) u :=
      (hα_hd u hu).prodMk (hτ_hd u hu)
    have hd := HasFDerivAt.comp_hasDerivAt u
      (l := fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2)
      (f := fun s : ℝ => (α_shift s, τ_u s))
      hfl_joint_at.hasFDerivAt hin
    have hdecomp : ((-g_int u : ℝ), τ'_u u) =
        (-g_int u) • ((1 : ℝ), (0 : Vec3)) + ((0 : ℝ), τ'_u u) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, hpart_α, hpart_w] at hd
    exact hσ_hd_raw.unique hd
  have hτ'_tang : (∑ i : Fin 3, τ_u u i * τ'_u u i) = 0 := by
    have hconst : ∀ s ∈ I_r, euclidNormSq3 (τ_u s) = 1 := fun s hs => (hτ_props s hs).1.1
    have hd1 : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, τ_u s i * τ_u s i)
        (2 * ∑ i : Fin 3, τ_u u i * τ'_u u i) u := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (((coordCLM3 i).hasFDerivAt.comp_hasDerivAt u (hτ_hd u hu)).fun_mul
          ((coordCLM3 i).hasFDerivAt.comp_hasDerivAt u (hτ_hd u hu)))
      refine hs.congr_deriv ?_
      dsimp only [Function.comp_apply, coordCLM3_apply, ContinuousLinearMap.comp_apply]
      simp only [Fin.sum_univ_three]; ring
    have hev1 : (fun s : ℝ => ∑ i : Fin 3, τ_u s i * τ_u s i) =ᶠ[nhds u] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      have h := hconst s hs
      unfold euclidNormSq3 at h; simpa only [sq] using h
    have h0 := (hd1.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const u (1 : ℝ))
    linarith
  have hσ'_tang : (∑ i : Fin 3, σ_u u i * σ'_u i) = 0 := by
    have hwZ := S.sphereGen3_tangent_unitSphere3 hσ_reg.1
    have hwF := S.fderiv_sphereFlow3_tangent (α_shift u) hτ_reg.1 hτ'_tang
    change (∑ i : Fin 3, σ_u u i *
      (fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) i) = 0 at hwF
    rw [hσ'_eq]
    have hcalc : (∑ i : Fin 3, σ_u u i *
        (((-g_int u) • S.sphereGen3 (σ_u u) +
          fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) i)) =
        (-g_int u) * (∑ i : Fin 3, σ_u u i * S.sphereGen3 (σ_u u) i) +
        (∑ i : Fin 3, σ_u u i *
          (fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hcalc, hwZ, hwF]; ring
  have hσ'_orth : bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u)) σ'_u = 0 := by
    rw [hσ'_eq]
    have hlin : bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u))
        ((-g_int u) • S.sphereGen3 (σ_u u) +
          fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) =
        (-g_int u) * S.horizonOrbitNormSq3 (σ_u u) +
        bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u))
          (fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) := by
      unfold horizonOrbitNormSq3 quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin]
    have hP_inv : S.horizonOrbitNormSq3 (σ_u u) = S.horizonOrbitNormSq3 (τ_u u) :=
      S.horizonOrbitNormSq3_flow_invariant (α_shift u) hτ_reg.1
    have hbil_inv :
        bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u))
          (fderiv ℝ (S.sphereFlow3 (α_shift u)) (τ_u u) (τ'_u u)) =
        bilinForm3 (S.sphereMetric3 (τ_u u)) (τ'_u u) (S.sphereGen3 (τ_u u)) := by
      have hsymm_τ : (S.sphereMetric3 (τ_u u)).IsSymm :=
        S.sphereMetric3_symm (hτ_maps_sh hu)
      have hcomm :
          bilinForm3 (S.sphereMetric3 (τ_u u)) (S.sphereGen3 (τ_u u)) (τ'_u u) =
            bilinForm3 (S.sphereMetric3 (τ_u u)) (τ'_u u) (S.sphereGen3 (τ_u u)) := by
        unfold bilinForm3
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : S.sphereMetric3 (τ_u u) i j = S.sphereMetric3 (τ_u u) j i := by
          have := congr_fun (congr_fun hsymm_τ j) i
          simpa [Matrix.transpose_apply] using this
        rw [hij]; ring
      dsimp only [σ_u]
      rw [← S.fderiv_sphereFlow3_sphereGen3 (α_shift u) (hτ_maps_sh hu),
          S.sphereFlow3_isometry_tangent (α_shift u) hτ_reg.1
            (S.sphereGen3_tangent_unitSphere3 hτ_reg.1) hτ'_tang,
          hcomm]
    rw [hP_inv, hbil_inv]
    dsimp only [g_int]
    have hP_ne : S.horizonOrbitNormSq3 (τ_u u) ≠ 0 :=
      ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hτ_reg)
    field_simp [hP_ne]; ring
  have hσ'_mom : S.horizonMomentOneForm3 (σ_u u) σ'_u = 1 := by
    have hσ_ext : σ_u u ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (σ_u u)
      have h1 : euclidNormSq3 (σ_u u) = 1 := hσ_reg.1
      rw [h1]; norm_num
    have hd1 := (hU_hd (σ_u u) hσ_ext).comp_hasDerivAt u hσ_hd_raw
    have hev_id : (fun s : ℝ => U_H (σ_u s)) =ᶠ[nhds u] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
      obtain ⟨hτs_reg, hτs_U⟩ := hτ_props s hs
      dsimp only [σ_u, id]
      rw [hU_flow (α_shift s) (τ_u s) hτs_reg.1, hτs_U]
    exact (hd1.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id u)
  obtain ⟨hV_tang, hV_orth, hV_mom, -⟩ := S.horizonMeridionalVec3_props hσ_reg
  have hσ'_val : σ'_u = S.horizonMeridionalVec3 (σ_u u) := by
    suffices hdiff : σ'_u - S.horizonMeridionalVec3 (σ_u u) = 0 by exact sub_eq_zero.mp hdiff
    apply S.eq_zero_of_tangent_orth_moment_zero hσ_reg
    · have hc : (∑ i : Fin 3, σ_u u i * (σ'_u - S.horizonMeridionalVec3 (σ_u u)) i) =
          (∑ i : Fin 3, σ_u u i * σ'_u i) -
            (∑ i : Fin 3, σ_u u i * S.horizonMeridionalVec3 (σ_u u) i) := by
        simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
      rw [hc, hσ'_tang, hV_tang, sub_zero]
    · have hc : bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u))
          (σ'_u - S.horizonMeridionalVec3 (σ_u u)) =
          bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u)) σ'_u -
          bilinForm3 (S.sphereMetric3 (σ_u u)) (S.sphereGen3 (σ_u u))
            (S.horizonMeridionalVec3 (σ_u u)) := by
        unfold bilinForm3; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
      rw [hc, hσ'_orth, hV_orth, sub_zero]
    · rw [map_sub, hσ'_mom, hV_mom, sub_self]
  rw [hσ'_val] at hσ_hd_raw
  exact ⟨hσ_reg, hσ_U, hσ_hd_raw⟩

lemma exists_local_meridional_flowbox (S : RotatingDegenerateVacuumExterior4)
    {U_H : Vec3 → ℝ}
    (hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ)))
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S.sphereFlow3 α w) = U_H w)
    {w₀ : Vec3} (hw₀ : w₀ ∈ S.regSphere3) :
    ∃ (δ : ℝ) (σ_u : ℝ → Vec3) (V_open : Set Vec3),
      0 < δ ∧
      IsOpen V_open ∧
      w₀ ∈ V_open ∧
      ContDiffOn ℝ (⊤ : ℕ∞) σ_u (Set.Ioo (U_H w₀ - δ) (U_H w₀ + δ)) ∧
      σ_u (U_H w₀) = w₀ ∧
      (∀ u ∈ Set.Ioo (U_H w₀ - δ) (U_H w₀ + δ),
        σ_u u ∈ S.regSphere3 ∧
        U_H (σ_u u) = u ∧
        HasDerivAt σ_u (S.horizonMeridionalVec3 (σ_u u)) u) ∧
      (∀ w ∈ V_open ∩ unitSphere3,
        w ∈ S.regSphere3 ∧
        U_H w ∈ Set.Ioo (U_H w₀ - δ / 2) (U_H w₀ + δ / 2) ∧
        ∃ β : ℝ, w = S.sphereFlow3 β (σ_u (U_H w))) := by
  obtain ⟨r₁, σ_u, hr₁_pos, hσ_cd, hσ_u₀, hσ_props⟩ :=
    S.exists_local_meridional_curve hU_cd hU_hd hU_flow hw₀
  let u₀ := U_H w₀
  let I_r : Set ℝ := Set.Ioo (u₀ - r₁) (u₀ + r₁)
  have hu₀_Ir : u₀ ∈ I_r := ⟨by linarith, by linarith⟩
  let δ : ℝ := r₁ / 2
  have hδ_pos : 0 < δ := half_pos hr₁_pos
  have hIδ_sub : Set.Ioo (u₀ - δ) (u₀ + δ) ⊆ I_r :=
    fun u hu => ⟨by dsimp [δ] at hu; linarith [hu.1], by dsimp [δ] at hu; linarith [hu.2]⟩
  let U_box : Set Vec3 :=
    {z : Vec3 | (1 / 2 : ℝ) < z 0 ∧ z 0 < 3 / 2 ∧
      u₀ - δ / 2 < z 1 ∧ z 1 < u₀ + δ / 2}
  have hU_box_open : IsOpen U_box := by
    have h0 := (isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 3 / 2)).preimage (coordCLM3 0).continuous
    have h1 := (isOpen_Ioo (a := u₀ - δ / 2) (b := u₀ + δ / 2)).preimage (coordCLM3 1).continuous
    have heq : U_box =
        ((fun z : Vec3 => z 0) ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ∩
        ((fun z : Vec3 => z 1) ⁻¹' Set.Ioo (u₀ - δ / 2) (u₀ + δ / 2)) := by
      ext z; simp only [U_box, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
        Set.mem_ofPred]
      tauto
    rw [heq]; exact h0.inter h1
  have hz₀_box : (![1, u₀, 0] : Vec3) ∈ U_box := by
    simp only [U_box, Set.mem_ofPred, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  let Ψ_box : Vec3 → Vec3 := fun z => z 0 • S.sphereFlow3 (z 2) (σ_u (z 1))
  have hU_box_u_Ir : ∀ z ∈ U_box, z 1 ∈ I_r := fun z hz =>
    hIδ_sub ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have hΨ_box_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_box U_box := by
    have hz0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U_box :=
      (coordCLM3 0).contDiff.contDiffOn
    have hz1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 1) U_box :=
      (coordCLM3 1).contDiff.contDiffOn
    have hz2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 2) U_box :=
      (coordCLM3 2).contDiff.contDiffOn
    have hσ_z1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => σ_u (z 1)) U_box :=
      hσ_cd.comp hz1 hU_box_u_Ir
    have hfl_z : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => S.sphereFlow3 (z 2) (σ_u (z 1))) U_box := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun p : ℝ × Vec3 => S.sphereFlow3 p.1 p.2) ∘ fun z : Vec3 => (z 2, σ_u (z 1))) U_box
      exact S.contDiffOn_sphereFlow3.comp (hz2.prodMk hσ_z1) fun z hz =>
        ⟨trivial, S.unitSphere3_sub_sphereShell3 (hσ_props (z 1) (hU_box_u_Ir z hz)).1.1⟩
    exact hz0.smul hfl_z
  have hΨ_box_0 : Ψ_box ![1, u₀, 0] = w₀ := by
    simp only [Ψ_box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hσ_u₀, S.sphereFlow3_zero (S.unitSphere3_sub_sphereShell3 hw₀.1), one_smul]
  have hΨ_box_d : DifferentiableAt ℝ Ψ_box ![1, u₀, 0] :=
    (((hΨ_box_cd.contDiffAt (hU_box_open.mem_nhds hz₀_box)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hd_b0 : fderiv ℝ Ψ_box ![1, u₀, 0] (basisVec3 0) = w₀ := by
    have hin : HasDerivAt (fun t : ℝ => (![1 + t, u₀, 0] : Vec3)) (basisVec3 0) 0 := by
      apply hasDerivAt_vec3_of_coords; intro i; fin_cases i
      · simpa [basisVec3] using (hasDerivAt_id' (0 : ℝ)).const_add 1
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) u₀
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hat : HasFDerivAt Ψ_box (fderiv ℝ Ψ_box ![1, u₀, 0]) (![1 + (0 : ℝ), u₀, 0]) := by
      rw [add_zero]; exact hΨ_box_d.hasFDerivAt
    have hd1 := hat.comp_hasDerivAt 0 hin
    change HasDerivAt (fun t : ℝ => Ψ_box ![1 + t, u₀, 0]) _ 0 at hd1
    have heq : (fun t : ℝ => Ψ_box ![1 + t, u₀, 0]) = fun t : ℝ => (1 + t) • w₀ := by
      ext t k
      simp only [Ψ_box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hσ_u₀, S.sphereFlow3_zero (S.unitSphere3_sub_sphereShell3 hw₀.1)]
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) • w₀) w₀ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const w₀
    rw [heq] at hd1
    exact hd1.unique hd2
  have hd_b1 : fderiv ℝ Ψ_box ![1, u₀, 0] (basisVec3 1) = S.horizonMeridionalVec3 w₀ := by
    have hin : HasDerivAt (fun t : ℝ => (![1, u₀ + t, 0] : Vec3)) (basisVec3 1) 0 := by
      apply hasDerivAt_vec3_of_coords; intro i; fin_cases i
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [basisVec3] using (hasDerivAt_id' (0 : ℝ)).const_add u₀
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hat : HasFDerivAt Ψ_box (fderiv ℝ Ψ_box ![1, u₀, 0]) (![1, u₀ + (0 : ℝ), 0]) := by
      rw [add_zero]; exact hΨ_box_d.hasFDerivAt
    have hd1 := hat.comp_hasDerivAt 0 hin
    change HasDerivAt (fun t : ℝ => Ψ_box ![1, u₀ + t, 0]) _ 0 at hd1
    have hev : (fun t : ℝ => Ψ_box ![1, u₀ + t, 0]) =ᶠ[nhds 0] fun t : ℝ => σ_u (u₀ + t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with t ht
      have hut : u₀ + t ∈ I_r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [Ψ_box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [one_smul, S.sphereFlow3_zero (S.unitSphere3_sub_sphereShell3 (hσ_props _ hut).1.1)]
    have hd2 : HasDerivAt (fun t : ℝ => σ_u (u₀ + t)) (S.horizonMeridionalVec3 w₀) 0 := by
      have hat_σ : HasDerivAt σ_u (S.horizonMeridionalVec3 w₀) (u₀ + 0) := by
        rw [add_zero]
        have h := (hσ_props u₀ hu₀_Ir).2.2
        rwa [hσ_u₀] at h
      have hlin_t : HasDerivAt (fun t : ℝ => u₀ + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add u₀
      have hc := hat_σ.hasFDerivAt.comp_hasDerivAt 0 hlin_t
      change HasDerivAt (fun t : ℝ => σ_u (u₀ + t)) _ 0 at hc
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hd_b2 : fderiv ℝ Ψ_box ![1, u₀, 0] (basisVec3 2) = S.sphereGen3 w₀ := by
    have hin : HasDerivAt (fun t : ℝ => (![1, u₀, t] : Vec3)) (basisVec3 2) 0 := by
      apply hasDerivAt_vec3_of_coords; intro i; fin_cases i
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [basisVec3] using hasDerivAt_const (0 : ℝ) u₀
      · simpa [basisVec3] using hasDerivAt_id' (0 : ℝ)
    have hat : HasFDerivAt Ψ_box (fderiv ℝ Ψ_box ![1, u₀, 0]) (![1, u₀, (0 : ℝ)]) :=
      hΨ_box_d.hasFDerivAt
    have hd1 := hat.comp_hasDerivAt 0 hin
    change HasDerivAt (fun t : ℝ => Ψ_box ![1, u₀, t]) _ 0 at hd1
    have heq : (fun t : ℝ => Ψ_box ![1, u₀, t]) = fun t : ℝ => S.sphereFlow3 t w₀ := by
      ext t k
      simp only [Ψ_box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hσ_u₀, one_smul]
    have hd2 : HasDerivAt (fun t : ℝ => S.sphereFlow3 t w₀) (S.sphereGen3 w₀) 0 := by
      have h0 := S.hasDerivAt_sphereFlow3 (S.unitSphere3_sub_sphereShell3 hw₀.1) 0
      rwa [← S.sphereGen3_eq_fderiv (S.unitSphere3_sub_sphereShell3 hw₀.1)] at h0
    rw [heq] at hd1
    exact hd1.unique hd2
  have hdet_box : ((fderiv ℝ Ψ_box ![1, u₀, 0] : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    apply det_clm3_ne_zero_of_ker_trivial
    intro v hv
    have hv_exp : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k; fin_cases k <;> simp [basisVec3]
    rw [hv_exp, map_add, map_add, map_smul, map_smul, map_smul, hd_b0, hd_b1, hd_b2] at hv
    obtain ⟨hV_tang, _, hV_mom, -⟩ := S.horizonMeridionalVec3_props hw₀
    have hw1 : (∑ i : Fin 3, w₀ i * w₀ i) = 1 := by
      have h : euclidNormSq3 w₀ = 1 := hw₀.1
      unfold euclidNormSq3 at h; simpa only [sq] using h
    have hwZ : (∑ i : Fin 3, w₀ i * S.sphereGen3 w₀ i) = 0 :=
      S.sphereGen3_tangent_unitSphere3 hw₀.1
    have hv0_0 : v 0 = 0 := by
      have hdot : (∑ i : Fin 3, w₀ i *
          (v 0 • w₀ + v 1 • S.horizonMeridionalVec3 w₀ + v 2 • S.sphereGen3 w₀) i) = 0 := by
        rw [hv]; simp
      have hcalc : (∑ i : Fin 3, w₀ i *
          (v 0 • w₀ + v 1 • S.horizonMeridionalVec3 w₀ + v 2 • S.sphereGen3 w₀) i) =
          v 0 * (∑ i : Fin 3, w₀ i * w₀ i) +
          v 1 * (∑ i : Fin 3, w₀ i * S.horizonMeridionalVec3 w₀ i) +
          v 2 * (∑ i : Fin 3, w₀ i * S.sphereGen3 w₀ i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hcalc, hw1, hV_tang, hwZ] at hdot; linarith
    rw [hv0_0, zero_smul, zero_add] at hv
    have hv1_0 : v 1 = 0 := by
      have hm := congr_arg (S.horizonMomentOneForm3 w₀) hv
      rw [map_add, map_smul, map_smul, map_zero, hV_mom] at hm
      have hZm : S.horizonMomentOneForm3 w₀ (S.sphereGen3 w₀) = 0 := by
        rw [S.horizonMomentOneForm3_on_unitSphere3 hw₀.1]
        have hd0 : det3 w₀ (S.sphereGen3 w₀) (S.sphereGen3 w₀) = 0 := by simp only [det3]; ring
        rw [hd0, mul_zero]
      rw [hZm] at hm
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hm
      exact hm
    rw [hv1_0, zero_smul, zero_add] at hv
    have hv2_0 : v 2 = 0 := by
      have ho : bilinForm3 (S.sphereMetric3 w₀) (S.sphereGen3 w₀) (v 2 • S.sphereGen3 w₀) = 0 := by
        rw [hv]; unfold bilinForm3; simp
      have hsm : bilinForm3 (S.sphereMetric3 w₀) (S.sphereGen3 w₀) (v 2 • S.sphereGen3 w₀) =
          v 2 * S.horizonOrbitNormSq3 w₀ := by
        unfold horizonOrbitNormSq3 quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsm] at ho
      exact (mul_eq_zero.mp ho).resolve_right
        (ne_of_gt (S.horizonOrbitNormSq3_pos_on_regSphere3 hw₀))
    rw [hv_exp, hv0_0, hv1_0, hv2_0]; simp
  obtain ⟨U₂, V₂, G₂, -, -, hU₂_sub, hV₂_open, hΨ0_V₂, -, -, hG₂_maps, -, hG₂_right⟩ :=
    exists_smooth_local_inverse3 hU_box_open hΨ_box_cd hz₀_box hdet_box
  rw [hΨ_box_0] at hΨ0_V₂
  refine ⟨δ, σ_u, V₂, hδ_pos, hV₂_open, hΨ0_V₂,
    hσ_cd.mono hIδ_sub, hσ_u₀,
    fun u hu => hσ_props u (hIδ_sub hu),
    fun w ⟨hw_V₂, hw_sph⟩ => ?_⟩
  let z := G₂ w
  have hz_box : z ∈ U_box := hU₂_sub (hG₂_maps hw_V₂)
  have hΨz : Ψ_box z = w := hG₂_right w hw_V₂
  have hz1_Ir : z 1 ∈ I_r := hU_box_u_Ir z hz_box
  obtain ⟨hσz_reg, hσz_U, -⟩ := hσ_props (z 1) hz1_Ir
  have hfl_sph : S.sphereFlow3 (z 2) (σ_u (z 1)) ∈ unitSphere3 :=
    S.sphereFlow3_preserves_unitSphere3 (z 2) hσz_reg.1
  have hr_one : z 0 = 1 := by
    have hnorm_w : euclidNormSq3 w = 1 := hw_sph
    rw [← hΨz] at hnorm_w
    dsimp only [Ψ_box] at hnorm_w
    have hsm : euclidNormSq3 (z 0 • S.sphereFlow3 (z 2) (σ_u (z 1))) =
        z 0 ^ 2 * euclidNormSq3 (S.sphereFlow3 (z 2) (σ_u (z 1))) := by
      unfold euclidNormSq3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have h1 : euclidNormSq3 (S.sphereFlow3 (z 2) (σ_u (z 1))) = 1 := hfl_sph
    rw [hsm, h1, mul_one] at hnorm_w
    have hz0_pos : 0 < z 0 := by linarith [hz_box.1]
    nlinarith
  have hw_eq : w = S.sphereFlow3 (z 2) (σ_u (z 1)) := by
    rw [← hΨz]; dsimp only [Ψ_box]; rw [hr_one, one_smul]
  have hUw_eq : U_H w = z 1 := by
    rw [hw_eq, hU_flow (z 2) (σ_u (z 1)) hσz_reg.1, hσz_U]
  refine ⟨?_, ⟨by rw [hUw_eq]; exact hz_box.2.2.1, by rw [hUw_eq]; exact hz_box.2.2.2⟩,
    ⟨z 2, by rwa [hUw_eq]⟩⟩
  rw [hw_eq]
  exact S.sphereFlow3_preserves_regSphere3 (z 2) hσz_reg

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
