module

public import TruthMines.RotatingDegenerateHawkingRigidity.KillingWaveTransport

/-!
# Step 4A: 4D Pole-Free `ℝ × Vec3 × ℝ` Carleman Lift, Stationary Isometry Propagation, and Uniform Collar Jet Flatness

Provides the `0 sorry` analytical and geometric foundation for closing unique continuation on a
two-sided equivariant boosted Gaussian null collar:

1. Orthogonal `SO(2)` axial rotation `rotZ3` on `ℝ³` intertwining azimuthal shifts on `sphereChart2`.
2. Globally pole-free `C¹` transport and `C²` variable-coefficient wave lifting constructors
   `mkUncutoffTransportProfile4D_of_C1Vec3Phase` and `mkUncutoffVarWaveProfile4D_of_C2Vec3Phase` on
   `ℝ × Vec3 × ℝ`, establishing `coupled_varcoeff_vec3_phase_unique_continuation_4d`.
3. Stationary Killing flow propagation `stationary_isometry_preserves_lieDerivMetric4` (`ℒ_T g = 0`
   and `ΦT ∘ ΦZ = ΦZ ∘ ΦT` propagate `(ℒ_Z g)(x₀) = 0` to `(ℒ_Z g)(ΦT s x₀) = 0`).
4. Uniform compact-sphere all-order transverse jet flatness `uniform_collar_jet_flatness_on_sphere`.
-/

@[expose] public section

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### 4D Pole-Free `ℝ × Vec3 × ℝ` Lifting Constructors (`0 sorry`) -/

private lemma hasDerivAt_pair4 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => (f z, g z)) (f', g') x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

/-- Orthogonal `SO(2)` rotation around the `z`-axis on `ℝ³` (`Vec3`), intertwining azimuthal shift
`φ ↦ φ + θ` on `sphereChart2` globally and pole-freely across `ℝ³`. -/
def rotZ3 (θ : ℝ) (q : Vec3) : Vec3 :=
  mkVec3 (Real.cos θ * q 0 - Real.sin θ * q 1)
         (Real.sin θ * q 0 + Real.cos θ * q 1)
         (q 2)

lemma rotZ3_zero (q : Vec3) : rotZ3 0 q = q := by
  ext i; fin_cases i <;> simp [rotZ3, mkVec3]

lemma rotZ3_two_pi (q : Vec3) : rotZ3 (2 * Real.pi) q = q := by
  ext i; fin_cases i <;> simp [rotZ3, mkVec3]

lemma rotZ3_add (θ₁ θ₂ : ℝ) (q : Vec3) :
    rotZ3 (θ₁ + θ₂) q = rotZ3 θ₁ (rotZ3 θ₂ q) := by
  ext i
  fin_cases i <;> simp [rotZ3, mkVec3, Real.cos_add, Real.sin_add] <;> ring

lemma rotZ3_sphereChart2 (θ y φ : ℝ) :
    rotZ3 θ (sphereChart2 y φ) = sphereChart2 y (φ + θ) := by
  ext i
  fin_cases i <;> simp [rotZ3, sphereChart2, mkVec3, Real.cos_add, Real.sin_add] <;> ring

lemma rotZ3_sphereChartClamped2 (θ y φ : ℝ) :
    rotZ3 θ (sphereChartClamped2 y φ) = sphereChartClamped2 y (φ + θ) := by
  unfold sphereChartClamped2
  exact rotZ3_sphereChart2 θ (clampLat1 y) φ

lemma rotZ3_mem_unitSphere2 (θ : ℝ) {q : Vec3} (hq : q ∈ unitSphere2) :
    rotZ3 θ q ∈ unitSphere2 := by
  change ‖rotZ3 θ q‖ = 1
  have hq1 : ‖q‖ = 1 := hq
  have hnorm_sq : ∀ v : Vec3, ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hq2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    nlinarith [hnorm_sq q, hq1]
  have hr2 : ‖rotZ3 θ q‖ ^ 2 = 1 := by
    rw [hnorm_sq (rotZ3 θ q)]
    simp only [rotZ3, mkVec3_zero, mkVec3_one, mkVec3_two]
    have htrig := Real.cos_sq_add_sin_sq θ
    nlinarith [hq2, htrig]
  nlinarith [norm_nonneg (rotZ3 θ q), hr2]

lemma contDiff_rotZ3 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry rotZ3) := by
  have hrew : Function.uncurry rotZ3 = fun p : ℝ × Vec3 =>
      (Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1) • basisVec3 0 +
      (Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • basisVec3 1 +
      (p.2 2) • basisVec3 2 := by
    ext p i; fin_cases i <;> simp [Function.uncurry, rotZ3, mkVec3, basisVec3]
  rw [hrew]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  exact ((((hcos.mul hp0).sub (hsin.mul hp1)).smul contDiff_const).add
    (((hsin.mul hp0).add (hcos.mul hp1)).smul contDiff_const)).add
    (hp2.smul contDiff_const)

/-- Lifts any `C¹` profile `F : ℝ → Vec3 → ℝ → ℝ` on `Iio b_ext ×ˢ O_S2 ×ˢ univ`
(`b + 1/2 < b_ext`, `IsOpen O_S2`, `unitSphere2 ⊆ O_S2`) into an `UncutoffTransportProfile4D` via
`(t, y, φ, ψ) ↦ F (clampUpperC2 b t) (sphereChartClamped2 y φ) ψ` (`0 sorry`). -/
def mkUncutoffTransportProfile4D_of_C1Vec3Phase (F : ℝ → Vec3 → ℝ → ℝ)
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC1 : ContDiffOn ℝ 1 (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ)))) :
    UncutoffTransportProfile4D :=
  let G : ℝ × Vec3 × ℝ → ℝ := fun p => F p.1 p.2.1 p.2.2
  let S_dom : Set (ℝ × Vec3 × ℝ) := Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))
  have hOpen_S : IsOpen S_dom := isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  let Pt : ℝ × ℝ × ℝ × ℝ → ℝ × Vec3 × ℝ :=
    fun p => (clampUpperC2 b p.1, sphereChartClamped2 p.2.1 p.2.2.1, p.2.2.2)
  have hPt_cont : Continuous Pt :=
    ((continuous_clampUpperC2 b).comp continuous_fst).prodMk
      ((continuous_sphereChartClamped2.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hPt_mem : ∀ p : ℝ × ℝ × ℝ × ℝ, Pt p ∈ S_dom := fun p =>
    ⟨lt_of_le_of_lt ((clampUpperC2_properties b).1 p.1) hb_ext,
     hS2_O (sphereChartClamped2_mem_unitSphere2 p.2.1 p.2.2.1), trivial⟩
  have hG_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G (Pt p) :=
    continuousOn_univ.mp (hC1.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD1_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => fderiv ℝ G (Pt p) :=
    continuousOn_univ.mp ((hC1.continuousOn_fderiv_of_isOpen hOpen_S le_rfl).comp
      hPt_cont.continuousOn fun p _ => hPt_mem p)
  let e_t : ℝ × Vec3 × ℝ := ((1 : ℝ), (0 : Vec3), (0 : ℝ))
  have hD1_t_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => fderiv ℝ G (Pt p) e_t :=
    (ContinuousLinearMap.apply ℝ ℝ e_t).continuous.comp hD1_c
  { u := fun t y φ ψ => G (clampUpperC2 b t, sphereChartClamped2 y φ, ψ)
    ut := fun t y φ ψ =>
      clampUpperC2Deriv b t * fderiv ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ, ψ) e_t
    cont_u := hG_c
    cont_ut := ((continuous_clampUpperC2Deriv b).comp continuous_fst).mul hD1_t_c
    deriv_u_t := fun t y φ ψ => by
      have hp_mem : (clampUpperC2 b t, sphereChartClamped2 y φ, ψ) ∈ S_dom := hPt_mem (t, y, φ, ψ)
      have hdiff : DifferentiableAt ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ, ψ) :=
        (hC1.contDiffAt (hOpen_S.mem_nhds hp_mem)).differentiableAt one_ne_zero
      have hγ : HasDerivAt (fun z => (clampUpperC2 b z, sphereChartClamped2 y φ, ψ))
          (clampUpperC2Deriv b t, (0 : Vec3), (0 : ℝ)) t :=
        hasDerivAt_pair4 (hasDerivAt_clampUpperC2 b t)
          (hasDerivAt_pair4 (hasDerivAt_const t _) (hasDerivAt_const t _))
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hγ
      have hv : (clampUpperC2Deriv b t, (0 : Vec3), (0 : ℝ)) =
          (clampUpperC2Deriv b t) • e_t := by
        ext <;> simp [e_t]
      rw [hv, map_smul, smul_eq_mul] at hcomp
      exact hcomp }

lemma mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar (F : ℝ → Vec3 → ℝ → ℝ)
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC1 : ContDiffOn ℝ 1 (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Icc (-1 : ℝ) 1) (φ ψ : ℝ) :
    let U := mkUncutoffTransportProfile4D_of_C1Vec3Phase F hb_ext hOpen_O hS2_O hC1
    U.u t y φ ψ = F t (sphereChart2 y φ) ψ ∧
    U.ut t y φ ψ =
      fderiv ℝ (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2) (t, sphereChart2 y φ, ψ) (1, 0, 0) := by
  have hc := (clampUpperC2_properties b).2 t ht
  have hq := sphereChartClamped2_eq_of_mem hy φ
  dsimp [mkUncutoffTransportProfile4D_of_C1Vec3Phase]
  rw [hc.1, hc.2.1, hq, one_mul]
  exact ⟨rfl, rfl⟩

abbrev DomVec3Phase := ℝ × Vec3 × ℝ

def lift4Pt (b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : DomVec3Phase :=
  (clampUpperC2 b p.1, sphereChartClamped2 p.2.1 p.2.2.1, p.2.2.2)

def lift4Et : DomVec3Phase := ((1 : ℝ), (0 : Vec3), (0 : ℝ))
def lift4Es : DomVec3Phase := ((0 : ℝ), (0 : Vec3), (1 : ℝ))

lemma continuous_lift4Pt (b : ℝ) : Continuous (lift4Pt b) :=
  ((continuous_clampUpperC2 b).comp continuous_fst).prodMk
    ((continuous_sphereChartClamped2.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))

lemma lift4Pt_mem {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hS2_O : unitSphere2 ⊆ O_S2) (p : ℝ × ℝ × ℝ × ℝ) :
    lift4Pt b p ∈ Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
  ⟨lt_of_le_of_lt ((clampUpperC2_properties b).1 p.1) hb_ext,
   hS2_O (sphereChartClamped2_mem_unitSphere2 p.2.1 p.2.2.1), trivial⟩

private lemma c2_first_deriv_along4 {G : DomVec3Phase → ℝ} {S_dom : Set DomVec3Phase}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {γ : ℝ → DomVec3Phase} {γ' : DomVec3Phase} {x : ℝ}
    (hmem : γ x ∈ S_dom) (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (fun z => G (γ z)) (fderiv ℝ G (γ x) γ') x := by
  have hdiff : DifferentiableAt ℝ G (γ x) :=
    (hC2.contDiffAt (hOpen_S.mem_nhds hmem)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hγ

private lemma c2_second_deriv_along4 {G : DomVec3Phase → ℝ} {S_dom : Set DomVec3Phase}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {γ v : ℝ → DomVec3Phase} {γ' v' : DomVec3Phase} {x : ℝ}
    (hmem : γ x ∈ S_dom) (hγ : HasDerivAt γ γ' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun z => fderiv ℝ G (γ z) (v z))
      (fderiv ℝ (fderiv ℝ G) (γ x) γ' (v x) + fderiv ℝ G (γ x) v') x := by
  have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ G) S_dom :=
    hC2.fderiv_of_isOpen hOpen_S (by norm_num)
  have hD1_diff : DifferentiableAt ℝ (fderiv ℝ G) (γ x) :=
    (hD1_cd.contDiffAt (hOpen_S.mem_nhds hmem)).differentiableAt one_ne_zero
  have hL : HasDerivAt (fun z => fderiv ℝ G (γ z)) (fderiv ℝ (fderiv ℝ G) (γ x) γ') x :=
    hD1_diff.hasFDerivAt.comp_hasDerivAt x hγ
  exact hL.clm_apply hv

private lemma c2_symm_at4 {G : DomVec3Phase → ℝ} {S_dom : Set DomVec3Phase}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {p : DomVec3Phase} (hp : p ∈ S_dom) (u v : DomVec3Phase) :
    fderiv ℝ (fderiv ℝ G) p u v = fderiv ℝ (fderiv ℝ G) p v u :=
  (hC2.contDiffAt (hOpen_S.mem_nhds hp)).isSymmSndFDerivAt (by norm_num) u v

private lemma fderiv_phase_shift_two_pi {G : DomVec3Phase → ℝ} {S_dom : Set DomVec3Phase}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    (h_maps : ∀ p ∈ S_dom, (p.1, p.2.1, p.2.2 + 2 * Real.pi) ∈ S_dom)
    (h_per : ∀ p ∈ S_dom, G (p.1, p.2.1, p.2.2 + 2 * Real.pi) = G p)
    {p : DomVec3Phase} (hp : p ∈ S_dom) :
    fderiv ℝ G (p.1, p.2.1, p.2.2 + 2 * Real.pi) = fderiv ℝ G p := by
  let sh : DomVec3Phase → DomVec3Phase := fun x => (x.1, x.2.1, x.2.2 + 2 * Real.pi)
  have hsh_fderiv : HasFDerivAt sh (ContinuousLinearMap.id ℝ DomVec3Phase) p := by
    have h1 : HasFDerivAt (fun x : DomVec3Phase => x.1)
        (ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)) p :=
      (ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : DomVec3Phase => x.2.1)
        ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ))).hasFDerivAt
    have h3 : HasFDerivAt (fun x : DomVec3Phase => x.2.2 + 2 * Real.pi)
        ((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ))) p := by
      simpa using (((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ))).hasFDerivAt (x := p)).add_const (2 * Real.pi)
    convert h1.prodMk (h2.prodMk h3) using 1
    ext x <;> simp
  have hev : (G ∘ sh) =ᶠ[nhds p] G := by
    filter_upwards [hOpen_S.mem_nhds hp] with x hx
    exact h_per x hx
  have hdiff : DifferentiableAt ℝ G (sh p) :=
    (hC2.contDiffAt (hOpen_S.mem_nhds (h_maps p hp))).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (G ∘ sh) (fderiv ℝ G (sh p)) p := by
    simpa using (hdiff.hasFDerivAt.comp p hsh_fderiv)
  rw [← hcomp.fderiv, hev.fderiv_eq]

def lift4AngDiv {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (G : DomVec3Phase → ℝ) (q_diff : ℝ → ℝ → ℝ) (t y φ ψ : ℝ) : ℝ :=
  let p0 : DomVec3Phase := (clampUpperC2 b t, sphereChartClamped2 y φ, ψ)
  let L := fderiv ℝ G p0
  let B := fderiv ℝ (fderiv ℝ G) p0
  let round_lap :=
    B (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) +
    B (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) -
    2 * L (0, sphereChartClamped2 y φ, 0)
  let wy_norm := L (0, sphereMeridianVec3 y φ, 0)
  let wp := L (0, sphereChartClampedDphi3 y φ, 0)
  let wpp :=
    B (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
    L (0, sphereChartClampedDphi2_3 y φ, 0)
  C.ayy t y * round_lap +
  Real.sqrt (1 - y ^ 2) * C.ayy_y t y * wy_norm +
  (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * wp +
  2 * C.ayp t y *
    ((1 - y ^ 2) * B (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) - y * wp) +
  q_diff t y * wpp

lemma lift4AngDiv_eq_on_belt {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (G : DomVec3Phase → ℝ) {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (t : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let p0 : DomVec3Phase := (clampUpperC2 b t, sphereChartClamped2 y φ, ψ)
    let L := fderiv ℝ G p0
    let B := fderiv ℝ (fderiv ℝ G) p0
    lift4AngDiv C G q_diff t y φ ψ =
      (-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * L (0, sphereChartDy3 y φ, 0) +
      (1 - y ^ 2) * C.ayy t y *
        (B (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) +
         L (0, sphereChartDyy3 y φ, 0)) +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) *
        L (0, sphereChartClampedDphi3 y φ, 0) +
      2 * (1 - y ^ 2) * C.ayp t y *
        (B (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
         L (0, sphereChartDyp3 y φ, 0)) +
      (C.wp t y / (1 - y ^ 2)) *
        (B (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
         L (0, sphereChartClampedDphi2_3 y φ, 0)) := by
  intro p0 L B
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
  have hq_eq : sphereChartClamped2 y φ = sphereChart2 y φ :=
    sphereChartClamped2_eq_of_mem hy_c φ
  have hdy : ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) =
      (1 / s) • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) := by
    unfold sphereChartDy3 sphereMeridianVec3
    rw [hcl]; ext <;> simp [s]
  have hdp : ((0 : ℝ), sphereChartClampedDphi3 y φ, (0 : ℝ)) =
      s • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
    unfold sphereChartClampedDphi3
    rw [hcl]; ext <;> simp [s]
  have hdpp_eq : sphereChartClampedDphi2_3 y φ = sphereChartDpp3 y φ := by
    unfold sphereChartClampedDphi2_3 sphereChartDpp3; rw [hcl]
  have hB_y : (1 - y ^ 2) * B (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) =
      B (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) := by
    rw [hdy, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne']
  have hB_p : (1 / (1 - y ^ 2)) *
        B (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) =
      B (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
    rw [hdp, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne']
  have hB_yp : B (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) =
      B (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) := by
    rw [hdy, hdp, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hs_pos.ne']
  have hL_dyp : (1 - y ^ 2) * L (0, sphereChartDyp3 y φ, 0) =
      -y * L (0, sphereChartClampedDphi3 y φ, 0) := by
    have hv3 : (1 - y ^ 2) • sphereChartDyp3 y φ = (-y) • sphereChartClampedDphi3 y φ := by
      unfold sphereChartDyp3 sphereChartClampedDphi3 sphereAzimuthVec3
      rw [hcl, ← hs_sq]
      ext i; fin_cases i <;> simp [mkVec3, Real.sqrt_sq hs_pos.le] <;> field_simp [hs_pos.ne']
    have hv4 : (1 - y ^ 2) • ((0 : ℝ), sphereChartDyp3 y φ, (0 : ℝ)) =
        (-y) • ((0 : ℝ), sphereChartClampedDphi3 y φ, (0 : ℝ)) := by
      ext
      · simp
      · simpa using congr_arg (fun w : Vec3 => w _) hv3
      · simp
    have hmap := congr_arg L hv4
    simpa only [map_smul, smul_eq_mul] using hmap
  have hL_wy : (1 - y ^ 2) * L (0, sphereChartDy3 y φ, 0) =
      s * L (0, sphereMeridianVec3 y φ, 0) := by
    rw [hdy, map_smul, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne']
  have hL_harm :
      -2 * y * L (0, sphereChartDy3 y φ, 0) +
        (1 - y ^ 2) * L (0, sphereChartDyy3 y φ, 0) +
        (1 / (1 - y ^ 2)) * L (0, sphereChartClampedDphi2_3 y φ, 0) =
      -2 * L (0, sphereChartClamped2 y φ, 0) := by
    rw [hdpp_eq, hq_eq]
    have hvec :
        (-2 * y) • ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) +
          (1 - y ^ 2) • ((0 : ℝ), sphereChartDyy3 y φ, (0 : ℝ)) +
          (1 / (1 - y ^ 2)) • ((0 : ℝ), sphereChartDpp3 y φ, (0 : ℝ)) =
        (-2 : ℝ) • ((0 : ℝ), sphereChart2 y φ, (0 : ℝ)) := by
      have hv3 := sphereChart2_harmonic_vec_eq hy φ
      ext
      · simp
      · simpa using congr_arg (fun w : Vec3 => w _) hv3
      · simp
    have hmap := congr_arg L hvec
    simpa only [map_add, map_smul, smul_eq_mul] using hmap
  set wpp_v : ℝ :=
    B (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
    L (0, sphereChartClampedDphi2_3 y φ, 0)
  have hwp_split :
      (C.wp t y / (1 - y ^ 2)) * wpp_v =
        C.ayy t y * ((1 / (1 - y ^ 2)) * wpp_v) + q_diff t y * wpp_v := by
    rw [hwp_decomp t y]
    field_simp [hy2_pos.ne']
  unfold lift4AngDiv
  change C.ayy t y *
      (B (0, sphereMeridianVec3 y φ, 0) (0, sphereMeridianVec3 y φ, 0) +
       B (0, sphereAzimuthVec3 φ, 0) (0, sphereAzimuthVec3 φ, 0) -
       2 * L (0, sphereChartClamped2 y φ, 0)) +
      s * C.ayy_y t y * L (0, sphereMeridianVec3 y φ, 0) +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) *
        L (0, sphereChartClampedDphi3 y φ, 0) +
      2 * C.ayp t y *
        ((1 - y ^ 2) * B (0, sphereMeridianVec3 y φ, 0) (0, sphereAzimuthVec3 φ, 0) -
         y * L (0, sphereChartClampedDphi3 y φ, 0)) +
      q_diff t y * wpp_v =
    (-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * L (0, sphereChartDy3 y φ, 0) +
    (1 - y ^ 2) * C.ayy t y *
      (B (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) +
       L (0, sphereChartDyy3 y φ, 0)) +
    (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) *
      L (0, sphereChartClampedDphi3 y φ, 0) +
    2 * (1 - y ^ 2) * C.ayp t y *
      (B (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
       L (0, sphereChartDyp3 y φ, 0)) +
    (C.wp t y / (1 - y ^ 2)) * wpp_v
  rw [hwp_split, hB_yp]
  dsimp [wpp_v]
  linear_combination
    -(C.ayy t y) * hB_y -
    (C.ayy t y) * hB_p -
    (C.ayy t y) * hL_harm +
    (C.ayy_y t y) * hL_wy.symm +
    (2 * C.ayp t y) * hL_dyp.symm

lemma lift4_derivs_t {b b_ext : ℝ} {O_S2 : Set Vec3} {G : DomVec3Phase → ℝ}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC2 : ContDiffOn ℝ 2 G (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (t y φ ψ : ℝ) :
    let c := clampUpperC2 b
    let c' := clampUpperC2Deriv b
    let c'' := clampUpperC2Deriv2 b
    HasDerivAt (fun z => G (c z, sphereChartClamped2 y φ, ψ))
      (c' t * fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Et) t ∧
    HasDerivAt (fun z => c' z * fderiv ℝ G (c z, sphereChartClamped2 y φ, ψ) lift4Et)
      (c'' t * fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Et +
       (c' t) ^ 2 * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et lift4Et) t ∧
    (∀ v : DomVec3Phase,
      HasDerivAt (fun z => fderiv ℝ G (c z, sphereChartClamped2 y φ, ψ) v)
        (c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et v) t) := by
  intro c c' c''
  have hOpen_S : IsOpen (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))) :=
    isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  have hmem := lift4Pt_mem hb_ext hS2_O (t, y, φ, ψ)
  have hγ := hasDerivAt_pair4 (hasDerivAt_clampUpperC2 b t)
    (hasDerivAt_pair4 (hasDerivAt_const t (sphereChartClamped2 y φ)) (hasDerivAt_const t ψ))
  have hv_et : (clampUpperC2Deriv b t, (0 : Vec3), (0 : ℝ)) = (c' t) • lift4Et := by
    ext <;> simp [c', lift4Et]
  have hgen : ∀ v : DomVec3Phase,
      HasDerivAt (fun z => fderiv ℝ G (c z, sphereChartClamped2 y φ, ψ) v)
        (c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et v) t := by
    intro v
    have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const t v)
    rw [hv_et, map_smul, _root_.smul_apply, smul_eq_mul, map_zero, add_zero] at h2
    exact h2
  refine ⟨?_, ?_, hgen⟩
  · have h1 := c2_first_deriv_along4 hOpen_S hC2 hmem hγ
    rwa [hv_et, map_smul, smul_eq_mul] at h1
  · have hprod := (hasDerivAt_clampUpperC2Deriv b t).fun_mul (hgen lift4Et)
    convert hprod using 1
    dsimp [c', c'']; ring

lemma lift4_derivs_y {b b_ext : ℝ} {O_S2 : Set Vec3} {G : DomVec3Phase → ℝ}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC2 : ContDiffOn ℝ 2 G (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (t : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let c := clampUpperC2 b
    let c' := clampUpperC2Deriv b
    HasDerivAt (fun z => G (c t, sphereChartClamped2 z φ, ψ))
      (fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDy3 y φ, 0)) y ∧
    HasDerivAt (fun z => c' t * fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ) lift4Et)
      (c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        lift4Et (0, sphereChartDy3 y φ, 0)) y ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ) (0, sphereChartDy3 z φ, 0))
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) +
       fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDyy3 y φ, 0)) y ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ)
        (0, sphereChartClampedDphi3 z φ, 0))
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
       fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDyp3 y φ, 0)) y ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ) lift4Es)
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) lift4Es) y := by
  intro c c'
  have hOpen_S : IsOpen (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))) :=
    isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hmem : (c t, sphereChart2 y φ, ψ) ∈ Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ)) := by
    rw [← sphereChartClamped2_eq_of_mem hy_c]; exact lift4Pt_mem hb_ext hS2_O (t, y, φ, ψ)
  have hγ := hasDerivAt_pair4 (hasDerivAt_const y (c t))
    (hasDerivAt_pair4 (hasDerivAt_sphereChart2_y_vec hy φ) (hasDerivAt_const y ψ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun z => G (c t, sphereChartClamped2 z φ, ψ)) =ᶠ[nhds y]
        fun z => G (c t, sphereChart2 z φ, ψ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
    have h1 := (c2_first_deriv_along4 hOpen_S hC2 hmem hγ).congr_of_eventuallyEq heq
    rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h1
  · have heq : (fun z => c' t * fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ) lift4Et) =ᶠ[nhds y]
        fun z => c' t * fderiv ℝ G (c t, sphereChart2 z φ, ψ) lift4Et := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
    have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const y lift4Et)
    have hsymm := c2_symm_at4 hOpen_S hC2 hmem (0, sphereChartDy3 y φ, 0) lift4Et
    rw [map_zero, add_zero, hsymm] at h2
    have h3 := (h2.const_mul (c' t)).congr_of_eventuallyEq heq
    rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h3
  · have heq : (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ)
          (0, sphereChartDy3 z φ, 0)) =ᶠ[nhds y]
        fun z => fderiv ℝ G (c t, sphereChart2 z φ, ψ) (0, sphereChartDy3 z φ, 0) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
    have hv := hasDerivAt_pair4 (hasDerivAt_const y (0 : ℝ))
      (hasDerivAt_pair4 (hasDerivAt_sphereChartDy3_y hy φ) (hasDerivAt_const y (0 : ℝ)))
    have h2 := (c2_second_deriv_along4 hOpen_S hC2 hmem hγ hv).congr_of_eventuallyEq heq
    rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h2
  · have heq : (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ)
          (0, sphereChartClampedDphi3 z φ, 0)) =ᶠ[nhds y]
        fun z => fderiv ℝ G (c t, sphereChart2 z φ, ψ) (0, sphereChartDphi3 z φ, 0) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hzc : z ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
      rw [sphereChartClamped2_eq_of_mem hzc]
      unfold sphereChartClampedDphi3 sphereChartDphi3
      rw [clampLat1_eq_of_mem hzc]
    have hv := hasDerivAt_pair4 (hasDerivAt_const y (0 : ℝ))
      (hasDerivAt_pair4 (hasDerivAt_sphereChartDphi3_y hy φ) (hasDerivAt_const y (0 : ℝ)))
    have h2 := (c2_second_deriv_along4 hOpen_S hC2 hmem hγ hv).congr_of_eventuallyEq heq
    have hvp_eq : sphereChartDphi3 y φ = sphereChartClampedDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3; rw [clampLat1_eq_of_mem hy_c]
    rw [← sphereChartClamped2_eq_of_mem hy_c φ, hvp_eq] at h2
    exact h2
  · have heq : (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ, ψ) lift4Es) =ᶠ[nhds y]
        fun z => fderiv ℝ G (c t, sphereChart2 z φ, ψ) lift4Es := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
    have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const y lift4Es)
    rw [map_zero, add_zero] at h2
    have h3 := h2.congr_of_eventuallyEq heq
    rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h3

lemma lift4_derivs_p {b b_ext : ℝ} {O_S2 : Set Vec3} {G : DomVec3Phase → ℝ}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC2 : ContDiffOn ℝ 2 G (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (t : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let c := clampUpperC2 b
    let c' := clampUpperC2Deriv b
    HasDerivAt (fun z => G (c t, sphereChartClamped2 y z, ψ))
      (fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartClampedDphi3 y φ, 0)) φ ∧
    HasDerivAt (fun z => c' t * fderiv ℝ G (c t, sphereChartClamped2 y z, ψ) lift4Et)
      (c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        lift4Et (0, sphereChartClampedDphi3 y φ, 0)) φ ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 y z, ψ) (0, sphereChartDy3 y z, 0))
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
       fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDyp3 y φ, 0)) φ ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 y z, ψ)
        (0, sphereChartClampedDphi3 y z, 0))
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
       fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartClampedDphi2_3 y φ, 0)) φ ∧
    HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 y z, ψ) lift4Es)
      (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartClampedDphi3 y φ, 0) lift4Es) φ := by
  intro c c'
  have hOpen_S : IsOpen (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))) :=
    isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
  have hmem : (c t, sphereChartClamped2 y φ, ψ) ∈ Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    lift4Pt_mem hb_ext hS2_O (t, y, φ, ψ)
  have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y z, ψ))
      (0, sphereChartClampedDphi3 y φ, 0) φ := by
    unfold sphereChartClamped2 sphereChartClampedDphi3
    rw [hcl]
    exact hasDerivAt_pair4 (hasDerivAt_const φ (c t))
      (hasDerivAt_pair4 (hasDerivAt_sphereChart2_phi_vec y φ) (hasDerivAt_const φ ψ))
  refine ⟨c2_first_deriv_along4 hOpen_S hC2 hmem hγ, ?_, ?_, ?_, ?_⟩
  · have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const φ lift4Et)
    have hsymm := c2_symm_at4 hOpen_S hC2 hmem (0, sphereChartClampedDphi3 y φ, 0) lift4Et
    rw [map_zero, add_zero, hsymm] at h2
    exact h2.const_mul (c' t)
  · have hv := hasDerivAt_pair4 (hasDerivAt_const φ (0 : ℝ))
      (hasDerivAt_pair4 (hasDerivAt_sphereChartDy3_phi y φ) (hasDerivAt_const φ (0 : ℝ)))
    have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ hv
    have hsymm := c2_symm_at4 hOpen_S hC2 hmem
      (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartDy3 y φ, 0)
    rwa [hsymm] at h2
  · have hv : HasDerivAt (fun z => ((0 : ℝ), sphereChartClampedDphi3 y z, (0 : ℝ)))
        (0, sphereChartClampedDphi2_3 y φ, 0) φ := by
      unfold sphereChartClampedDphi3 sphereChartClampedDphi2_3
      simp_rw [hcl]
      exact hasDerivAt_pair4 (hasDerivAt_const φ (0 : ℝ))
        (hasDerivAt_pair4 (hasDerivAt_sphereChartDphi3_phi y φ) (hasDerivAt_const φ (0 : ℝ)))
    exact c2_second_deriv_along4 hOpen_S hC2 hmem hγ hv
  · have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const φ lift4Es)
    rw [map_zero, add_zero] at h2
    exact h2

lemma lift4_derivs_s {b b_ext : ℝ} {O_S2 : Set Vec3} {G : DomVec3Phase → ℝ}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC2 : ContDiffOn ℝ 2 G (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (t y φ ψ : ℝ) :
    let c := clampUpperC2 b
    let c' := clampUpperC2Deriv b
    HasDerivAt (fun z => G (c t, sphereChartClamped2 y φ, z))
      (fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Es) ψ ∧
    HasDerivAt (fun z => c' t * fderiv ℝ G (c t, sphereChartClamped2 y φ, z) lift4Et)
      (c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et lift4Es) ψ ∧
    (∀ v : DomVec3Phase,
      HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 y φ, z) v)
        (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) v lift4Es) ψ) := by
  intro c c'
  have hOpen_S : IsOpen (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))) :=
    isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  have hmem : (c t, sphereChartClamped2 y φ, ψ) ∈ Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ)) :=
    lift4Pt_mem hb_ext hS2_O (t, y, φ, ψ)
  have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y φ, z)) lift4Es ψ :=
    hasDerivAt_pair4 (hasDerivAt_const ψ (c t))
      (hasDerivAt_pair4 (hasDerivAt_const ψ (sphereChartClamped2 y φ)) (hasDerivAt_id ψ))
  have hgen : ∀ v : DomVec3Phase,
      HasDerivAt (fun z => fderiv ℝ G (c t, sphereChartClamped2 y φ, z) v)
        (fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) v lift4Es) ψ := by
    intro v
    have h2 := c2_second_deriv_along4 hOpen_S hC2 hmem hγ (hasDerivAt_const ψ v)
    have hsymm := c2_symm_at4 hOpen_S hC2 hmem lift4Es v
    rw [map_zero, add_zero, hsymm] at h2
    exact h2
  refine ⟨c2_first_deriv_along4 hOpen_S hC2 hmem hγ, (hgen lift4Et).const_mul (c' t), hgen⟩

/-- **4D Pole-Free `ℝ × Vec3 × ℝ` Wave Profile Lifting Constructor (`0 sorry`)**:
Lifts any `C²` `2π`-phase-periodic zero-`ψ`-mean profile `F : ℝ → Vec3 → ℝ → ℝ` on
`Iio b_ext ×ˢ (O_S2 ×ˢ univ)` (`b + 1/2 < b_ext`, `IsOpen O_S2`, `unitSphere2 ⊆ O_S2`) and any
`VarCoeffSphereWaveCoeffs b` satisfying the pole-isotropy decomposition
`C.wp t y = C.ayy t y + (1 - y²) * q_diff t y` (`Continuous (uncurry q_diff)`) directly into an
`UncutoffVarCoeffSpherePhaseWaveProfile4D b C` across all of `S²` (including both poles `y = ±1`). -/
def mkUncutoffVarWaveProfile4D_of_C2Vec3Phase {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (F : ℝ → Vec3 → ℝ → ℝ)
    {q_diff : ℝ → ℝ → ℝ}
    {b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hC2 : ContDiffOn ℝ 2 (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (h_per_s : ∀ t < b_ext, ∀ q ∈ O_S2, ∀ ψ : ℝ, F t q (ψ + 2 * Real.pi) = F t q ψ)
    (h_zero_mean_s : ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F t q ψ) = 0) :
    UncutoffVarCoeffSpherePhaseWaveProfile4D b C :=
  let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
  let S_dom : Set DomVec3Phase := Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))
  have hOpen_S : IsOpen S_dom := isOpen_Iio.prod (hOpen_O.prod isOpen_univ)
  let c : ℝ → ℝ := clampUpperC2 b
  let c' : ℝ → ℝ := clampUpperC2Deriv b
  let c'' : ℝ → ℝ := clampUpperC2Deriv2 b
  have cp_t : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
  have cp_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have cp_φ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cp_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) := cp_t.prodMk cp_y
  have cp_yφ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1) := cp_y.prodMk cp_φ
  have hPt_cont : Continuous (lift4Pt b) := continuous_lift4Pt b
  have hPt_mem : ∀ p : ℝ × ℝ × ℝ × ℝ, lift4Pt b p ∈ S_dom := lift4Pt_mem hb_ext hS2_O
  have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ G) S_dom :=
    hC2.fderiv_of_isOpen hOpen_S (by norm_num)
  have hG_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G (lift4Pt b p) :=
    continuousOn_univ.mp (hC2.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD1_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => fderiv ℝ G (lift4Pt b p) :=
    continuousOn_univ.mp (hD1_cd.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => fderiv ℝ (fderiv ℝ G) (lift4Pt b p) :=
    continuousOn_univ.mp ((hD1_cd.continuousOn_fderiv_of_isOpen hOpen_S le_rfl).comp
      hPt_cont.continuousOn fun p _ => hPt_mem p)
  have app1 : ∀ {V : ℝ × ℝ × ℝ × ℝ → DomVec3Phase}, Continuous V →
      Continuous (fun p => fderiv ℝ G (lift4Pt b p) (V p)) := fun hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase) (F := ℝ)).continuous.comp
      (hD1_c.prodMk hV)
  have app2 : ∀ {U V : ℝ × ℝ × ℝ × ℝ → DomVec3Phase}, Continuous U → Continuous V →
      Continuous (fun p => fderiv ℝ (fderiv ℝ G) (lift4Pt b p) (U p) (V p)) := fun hU hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase) (F := ℝ)).continuous.comp
      (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase)
        (F := DomVec3Phase →L[ℝ] ℝ)).continuous.comp (hD2_c.prodMk hU)).prodMk hV)
  let Belt4 : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  have app1_on : ∀ {V : ℝ × ℝ × ℝ × ℝ → DomVec3Phase}, ContinuousOn V Belt4 →
      ContinuousOn (fun p => fderiv ℝ G (lift4Pt b p) (V p)) Belt4 := fun hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase) (F := ℝ)).continuous.comp_continuousOn
      (hD1_c.continuousOn.prodMk hV)
  have app2_on : ∀ {U V : ℝ × ℝ × ℝ × ℝ → DomVec3Phase},
      ContinuousOn U Belt4 → ContinuousOn V Belt4 →
      ContinuousOn (fun p => fderiv ℝ (fderiv ℝ G) (lift4Pt b p) (U p) (V p)) Belt4 := fun hU hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase) (F := ℝ)).continuous.comp_continuousOn
      (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := DomVec3Phase)
        (F := DomVec3Phase →L[ℝ] ℝ)).continuous.comp_continuousOn
          (hD2_c.continuousOn.prodMk hU)).prodMk hV)
  have hc'_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c' p.1 :=
    (continuous_clampUpperC2Deriv b).comp cp_t
  have hc''_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c'' p.1 :=
    (continuous_clampUpperC2Deriv2 b).comp cp_t
  have hVp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartClampedDphi3 p.2.1 p.2.2.1, (0 : ℝ)) :=
    continuous_const.prodMk ((continuous_sphereChartClampedDphi3.comp cp_yφ).prodMk continuous_const)
  have hVpp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartClampedDphi2_3 p.2.1 p.2.2.1, (0 : ℝ)) :=
    continuous_const.prodMk ((continuous_sphereChartClampedDphi2_3.comp cp_yφ).prodMk continuous_const)
  have hEth_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereMeridianVec3 p.2.1 p.2.2.1, (0 : ℝ)) :=
    continuous_const.prodMk ((continuous_sphereMeridianVec3.comp cp_yφ).prodMk continuous_const)
  have hEph_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereAzimuthVec3 p.2.2.1, (0 : ℝ)) :=
    continuous_const.prodMk ((continuous_sphereAzimuthVec3.comp cp_φ).prodMk continuous_const)
  have hQ_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartClamped2 p.2.1 p.2.2.1, (0 : ℝ)) :=
    continuous_const.prodMk ((continuous_sphereChartClamped2.comp cp_yφ).prodMk continuous_const)
  have hVy_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartDy3 p.2.1 p.2.2.1, (0 : ℝ))) Belt4 :=
    continuousOn_const.prodMk
      ((continuousOn_sphereChartDy3.comp cp_yφ.continuousOn fun _ hp => hp).prodMk continuousOn_const)
  have hVyy_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartDyy3 p.2.1 p.2.2.1, (0 : ℝ))) Belt4 :=
    continuousOn_const.prodMk
      ((continuousOn_sphereChartDyy3.comp cp_yφ.continuousOn fun _ hp => hp).prodMk continuousOn_const)
  have hVyp_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((0 : ℝ), sphereChartDyp3 p.2.1 p.2.2.1, (0 : ℝ))) Belt4 :=
    continuousOn_const.prodMk
      ((continuousOn_sphereChartDyp3.comp cp_yφ.continuousOn fun _ hp => hp).prodMk continuousOn_const)
  have hwp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ G (lift4Pt b p) (0, sphereChartClampedDphi3 p.2.1 p.2.2.1, 0) :=
    app1 hVp_c
  have hwyn_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ G (lift4Pt b p) (0, sphereMeridianVec3 p.2.1 p.2.2.1, 0) :=
    app1 hEth_c
  have hwpp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ G) (lift4Pt b p)
        (0, sphereChartClampedDphi3 p.2.1 p.2.2.1, 0)
        (0, sphereChartClampedDphi3 p.2.1 p.2.2.1, 0) +
      fderiv ℝ G (lift4Pt b p) (0, sphereChartClampedDphi2_3 p.2.1 p.2.2.1, 0) :=
    (app2 hVp_c hVp_c).add (app1 hVpp_c)
  have hround_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ (fderiv ℝ G) (lift4Pt b p)
        (0, sphereMeridianVec3 p.2.1 p.2.2.1, 0) (0, sphereMeridianVec3 p.2.1 p.2.2.1, 0) +
      fderiv ℝ (fderiv ℝ G) (lift4Pt b p)
        (0, sphereAzimuthVec3 p.2.2.1, 0) (0, sphereAzimuthVec3 p.2.2.1, 0) -
      2 * fderiv ℝ G (lift4Pt b p) (0, sphereChartClamped2 p.2.1 p.2.2.1, 0) :=
    ((app2 hEth_c hEth_c).add (app2 hEph_c hEph_c)).sub (continuous_const.mul (app1 hQ_c))
  have cs_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (cp_y.pow 2))
  have cy2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => 1 - p.2.1 ^ 2 :=
    continuous_const.sub (cp_y.pow 2)
  have hang_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      lift4AngDiv C G q_diff p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    unfold lift4AngDiv
    exact ((((((C.cont_ayy.comp cp_ty).mul hround_c).add
      ((cs_y.mul (C.cont_ayyy.comp cp_ty)).mul hwyn_c)).add
      ((((continuous_const.mul cp_y).mul (C.cont_ayp.comp cp_ty)).add
        (cy2.mul (C.cont_aypy.comp cp_ty))).mul hwp_c)).add
      ((continuous_const.mul (C.cont_ayp.comp cp_ty)).mul
        ((cy2.mul (app2 hEth_c hEph_c)).sub (cp_y.mul hwp_c)))).add
      ((hqdiff_cont.comp cp_ty).mul hwpp_c))
  { w := fun t y φ ψ => G (c t, sphereChartClamped2 y φ, ψ)
    wt := fun t y φ ψ => c' t * fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Et
    wtt := fun t y φ ψ =>
      c'' t * fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Et +
      (c' t) ^ 2 * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et lift4Et
    ws := fun t y φ ψ => fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) lift4Es
    wts := fun t y φ ψ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Et lift4Es
    wss := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ) lift4Es lift4Es
    wy_norm := fun t y φ ψ =>
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereMeridianVec3 y φ, 0)
    wty_norm := fun t y φ ψ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        lift4Et (0, sphereMeridianVec3 y φ, 0)
    wp_norm := fun t y φ ψ =>
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereAzimuthVec3 φ, 0)
    ang_div := lift4AngDiv C G q_diff
    wy := fun t y φ ψ => fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDy3 y φ, 0)
    wty := fun t y φ ψ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        lift4Et (0, sphereChartDy3 y φ, 0)
    wyy := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) +
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDyy3 y φ, 0)
    wyp := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartDyp3 y φ, 0)
    wys := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartDy3 y φ, 0) lift4Es
    wp := fun t y φ ψ =>
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartClampedDphi3 y φ, 0)
    wtp := fun t y φ ψ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        lift4Et (0, sphereChartClampedDphi3 y φ, 0)
    wpp := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartClampedDphi3 y φ, 0) (0, sphereChartClampedDphi3 y φ, 0) +
      fderiv ℝ G (c t, sphereChartClamped2 y φ, ψ) (0, sphereChartClampedDphi2_3 y φ, 0)
    wps := fun t y φ ψ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ, ψ)
        (0, sphereChartClampedDphi3 y φ, 0) lift4Es
    cont_w := hG_c
    cont_wt := hc'_c.mul (app1 (V := fun _ => lift4Et) continuous_const)
    cont_wtt := (hc''_c.mul (app1 (V := fun _ => lift4Et) continuous_const)).add
      ((hc'_c.pow 2).mul (app2 (U := fun _ => lift4Et) (V := fun _ => lift4Et)
        continuous_const continuous_const))
    cont_ws := app1 (V := fun _ => lift4Es) continuous_const
    cont_wts := hc'_c.mul (app2 (U := fun _ => lift4Et) (V := fun _ => lift4Es)
      continuous_const continuous_const)
    cont_wss := app2 (U := fun _ => lift4Es) (V := fun _ => lift4Es)
      continuous_const continuous_const
    cont_wy_norm := hwyn_c
    cont_wty_norm := hc'_c.mul (app2 (U := fun _ => lift4Et) continuous_const hEth_c)
    cont_wp_norm := app1 hEph_c
    cont_ang_div := hang_c
    contOn_wy := app1_on hVy_on
    contOn_wty := hc'_c.continuousOn.mul (app2_on (U := fun _ => lift4Et) continuousOn_const hVy_on)
    contOn_wyy := (app2_on hVy_on hVy_on).add (app1_on hVyy_on)
    contOn_wyp := (app2_on hVy_on hVp_c.continuousOn).add (app1_on hVyp_on)
    contOn_wys := app2_on hVy_on (V := fun _ => lift4Es) continuousOn_const
    contOn_wp := hwp_c.continuousOn
    contOn_wtp := (hc'_c.mul (app2 (U := fun _ => lift4Et) continuous_const hVp_c)).continuousOn
    contOn_wpp := hwpp_c.continuousOn
    contOn_wps := (app2 hVp_c (V := fun _ => lift4Es) continuous_const).continuousOn
    deriv_w_t := fun t y φ ψ => (lift4_derivs_t hb_ext hOpen_O hS2_O hC2 t y φ ψ).1
    deriv_wt_t := fun t y φ ψ => (lift4_derivs_t hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.1
    deriv_ws_t := fun t y φ ψ => (lift4_derivs_t hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 lift4Es
    deriv_wy_t := fun t y _ φ ψ =>
      (lift4_derivs_t hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 (0, sphereChartDy3 y φ, 0)
    deriv_wp_t := fun t y _ φ ψ =>
      (lift4_derivs_t hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 (0, sphereChartClampedDphi3 y φ, 0)
    deriv_w_y := fun t y hy φ ψ => (lift4_derivs_y hb_ext hOpen_O hS2_O hC2 t hy φ ψ).1
    deriv_wt_y := fun t y hy φ ψ => (lift4_derivs_y hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.1
    deriv_wy_y := fun t y hy φ ψ => (lift4_derivs_y hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.1
    deriv_wp_y := fun t y hy φ ψ => (lift4_derivs_y hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.2.1
    deriv_ws_y := fun t y hy φ ψ => (lift4_derivs_y hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.2.2
    deriv_w_p := fun t y hy φ ψ => (lift4_derivs_p hb_ext hOpen_O hS2_O hC2 t hy φ ψ).1
    deriv_wt_p := fun t y hy φ ψ => (lift4_derivs_p hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.1
    deriv_wy_p := fun t y hy φ ψ => (lift4_derivs_p hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.1
    deriv_wp_p := fun t y hy φ ψ => (lift4_derivs_p hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.2.1
    deriv_ws_p := fun t y hy φ ψ => (lift4_derivs_p hb_ext hOpen_O hS2_O hC2 t hy φ ψ).2.2.2.2
    deriv_w_s := fun t y φ ψ => (lift4_derivs_s hb_ext hOpen_O hS2_O hC2 t y φ ψ).1
    deriv_wt_s := fun t y φ ψ => (lift4_derivs_s hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.1
    deriv_ws_s := fun t y φ ψ => (lift4_derivs_s hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 lift4Es
    deriv_wy_s := fun t y _ φ ψ =>
      (lift4_derivs_s hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 (0, sphereChartDy3 y φ, 0)
    deriv_wp_s := fun t y _ φ ψ =>
      (lift4_derivs_s hb_ext hOpen_O hS2_O hC2 t y φ ψ).2.2 (0, sphereChartClampedDphi3 y φ, 0)
    wy_norm_eq := fun t y hy φ ψ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      have hv : ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) =
          Real.sqrt (1 - y ^ 2) • ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) := by
        unfold sphereMeridianVec3 sphereChartDy3
        rw [clampLat1_eq_of_mem hy_c]
        ext <;> simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']
      rw [hv, map_smul, smul_eq_mul]
    wty_norm_eq := fun t y hy φ ψ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      have hv : ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) =
          Real.sqrt (1 - y ^ 2) • ((0 : ℝ), sphereChartDy3 y φ, (0 : ℝ)) := by
        unfold sphereMeridianVec3 sphereChartDy3
        rw [clampLat1_eq_of_mem hy_c]
        ext <;> simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']
      rw [hv, map_smul, smul_eq_mul]
      ring
    wp_norm_eq := fun t y hy φ ψ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hv : ((0 : ℝ), sphereChartClampedDphi3 y φ, (0 : ℝ)) =
          Real.sqrt (1 - y ^ 2) • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
        unfold sphereChartClampedDphi3
        rw [clampLat1_eq_of_mem hy_c]
        ext <;> simp
      rw [hv, map_smul, smul_eq_mul]
    ang_div_eq := fun t y hy φ ψ => lift4AngDiv_eq_on_belt C G hwp_decomp t hy φ ψ
    per_p := fun t y _ ψ => by
      have hq_per : sphereChartClamped2 y (2 * Real.pi) = sphereChartClamped2 y 0 := by
        ext i; fin_cases i <;> simp [sphereChartClamped2, sphereChart2, mkVec3]
      have hdp_per : sphereChartClampedDphi3 y (2 * Real.pi) = sphereChartClampedDphi3 y 0 := by
        ext i; fin_cases i <;> simp [sphereChartClampedDphi3, sphereAzimuthVec3, mkVec3]
      have hdy_per : sphereChartDy3 y (2 * Real.pi) = sphereChartDy3 y 0 := by
        ext i; fin_cases i <;> simp [sphereChartDy3, mkVec3]
      rw [hq_per, hdp_per, hdy_per]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    per_s := fun t y _ φ => by
      have hp0 : (c t, sphereChartClamped2 y φ, (0 : ℝ)) ∈ S_dom := hPt_mem (t, y, φ, 0)
      have hS_maps : ∀ p ∈ S_dom, (p.1, p.2.1, p.2.2 + 2 * Real.pi) ∈ S_dom :=
        fun _ hp => ⟨hp.1, hp.2.1, trivial⟩
      have hG_per : ∀ p ∈ S_dom, G (p.1, p.2.1, p.2.2 + 2 * Real.pi) = G p :=
        fun p hp => h_per_s p.1 hp.1 p.2.1 hp.2.1 p.2.2
      have hG_eq : G (c t, sphereChartClamped2 y φ, 2 * Real.pi) =
          G (c t, sphereChartClamped2 y φ, 0) := by
        simpa using hG_per (c t, sphereChartClamped2 y φ, 0) hp0
      have hD_eq : fderiv ℝ G (c t, sphereChartClamped2 y φ, 2 * Real.pi) =
          fderiv ℝ G (c t, sphereChartClamped2 y φ, 0) := by
        simpa using fderiv_phase_shift_two_pi hOpen_S hC2 hS_maps hG_per hp0
      rw [hG_eq, hD_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    zero_mean_s := fun t ht y hy φ _ => by
      have hc_eq : c t = t := ((clampUpperC2_properties b).2 t ht).1
      have hq_eq : sphereChartClamped2 y φ = sphereChart2 y φ :=
        sphereChartClamped2_eq_of_mem hy φ
      simp_rw [hc_eq, hq_eq]
      exact h_zero_mean_s t ht (sphereChart2 y φ) (sphereChart2_mem_unitSphere2 hy φ) }


/-- Every point `q ∈ unitSphere2` lies in the image of `[-1, 1] × [0, 2π]` under `sphereChart2`
(`0 sorry`, proved via intermediate value theorem without inverse-trig imports). -/
lemma sphereChart2_surj_on_unitSphere2 {q : Vec3} (hq : q ∈ unitSphere2) :
    ∃ y ∈ Icc (-1 : ℝ) 1, ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi), sphereChart2 y φ = q := by
  have hq1 : ‖q‖ = 1 := hq
  have hnorm_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hq2 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by nlinarith [hnorm_sq, hq1]
  let y : ℝ := q 2
  have hy_mem : y ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [hq2, sq_nonneg (q 0), sq_nonneg (q 1)]
  have hy2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
  let s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_nn
  have hxy_sq : q 0 ^ 2 + q 1 ^ 2 = s ^ 2 := by dsimp [y] at hs_sq; linarith
  by_cases hs0 : s = 0
  · have hq0 : q 0 = 0 := by nlinarith [hxy_sq, hs0, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1_z : q 1 = 0 := by nlinarith [hxy_sq, hs0, sq_nonneg (q 0), sq_nonneg (q 1)]
    refine ⟨y, hy_mem, 0, ⟨le_rfl, by positivity⟩, ?_⟩
    ext i
    fin_cases i
    · change s * Real.cos 0 = q 0; simp [hs0, hq0]
    · change s * Real.sin 0 = q 1; simp [hs0, hq1_z]
    · rfl
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let c : ℝ := q 0 / s
    let sn : ℝ := q 1 / s
    have hcs_sq : c ^ 2 + sn ^ 2 = 1 := by
      dsimp [c, sn]; field_simp [hs_pos.ne']; linarith
    have hc_mem : c ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [hcs_sq, sq_nonneg sn]
    -- By IVT on cos : [0, π] → [-1, 1], find θ ∈ [0, π] with cos θ = c
    have hcos_ivt : c ∈ Real.cos '' Icc (0 : ℝ) Real.pi := by
      have hsub : Icc (Real.cos Real.pi) (Real.cos 0) ⊆ Real.cos '' Icc (0 : ℝ) Real.pi :=
        intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn
      apply hsub
      simpa using hc_mem
    rcases hcos_ivt with ⟨θ, hθ_mem, hcos_θ⟩
    have hsin_θ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ_mem
    have hsin_sq : (Real.sin θ) ^ 2 = sn ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      rw [hcos_θ] at h1
      linarith
    by_cases hsn_nn : 0 ≤ sn
    · have hsin_eq : Real.sin θ = sn := by
        nlinarith [hsin_sq, hsin_θ_nn, hsn_nn, sq_nonneg (Real.sin θ - sn)]
      refine ⟨y, hy_mem, θ, ⟨hθ_mem.1, by linarith [hθ_mem.2, Real.pi_pos]⟩, ?_⟩
      ext i
      fin_cases i
      · change s * Real.cos θ = q 0; rw [hcos_θ]; dsimp [c]; field_simp [hs_pos.ne']
      · change s * Real.sin θ = q 1; rw [hsin_eq]; dsimp [sn]; field_simp [hs_pos.ne']
      · rfl
    · have hsn_neg : sn < 0 := lt_of_not_ge hsn_nn
      have hsin_eq : Real.sin θ = -sn := by
        nlinarith [hsin_sq, hsin_θ_nn, hsn_neg, sq_nonneg (Real.sin θ + sn)]
      let φ : ℝ := 2 * Real.pi - θ
      have hφ_mem : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp [φ]; constructor <;> linarith [hθ_mem.1, hθ_mem.2, Real.pi_pos]
      have hcos_φ : Real.cos φ = c := by
        dsimp [φ]; rw [Real.cos_two_pi_sub, hcos_θ]
      have hsin_φ : Real.sin φ = sn := by
        dsimp [φ]
        have h1 : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
          rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
        rw [h1, hsin_eq, neg_neg]
      refine ⟨y, hy_mem, φ, hφ_mem, ?_⟩
      ext i
      fin_cases i
      · change s * Real.cos φ = q 0; rw [hcos_φ]; dsimp [c]; field_simp [hs_pos.ne']
      · change s * Real.sin φ = q 1; rw [hsin_φ]; dsimp [sn]; field_simp [hs_pos.ne']
      · rfl

/-- Exact field and physical wave-operator agreement of
`mkUncutoffVarWaveProfile4D_of_C2Vec3Phase` on `t ≤ b` (`0 sorry`). -/
theorem mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (F : ℝ → Vec3 → ℝ → ℝ)
    {q_diff : ℝ → ℝ → ℝ}
    {b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hC2 : ContDiffOn ℝ 2 (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (h_per_s : ∀ t < b_ext, ∀ q ∈ O_S2, ∀ ψ : ℝ, F t q (ψ + 2 * Real.pi) = F t q ψ)
    (h_zero_mean_s : ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F t q ψ) = 0)
    {t : ℝ} (ht : t ≤ b) :
    let W := mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext hOpen_O hS2_O
      hwp_decomp hqdiff_cont hC2 h_per_s h_zero_mean_s
    let G : ℝ × Vec3 × ℝ → ℝ := fun p => F p.1 p.2.1 p.2.2
    (∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ φ ψ : ℝ,
      W.w t y φ ψ = F t (sphereChart2 y φ) ψ ∧
      W.wt t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (1, 0, 0) ∧
      W.ws t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, 0, 1) ∧
      W.wy_norm t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereMeridianVec3 y φ, 0) ∧
      W.wp_norm t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereAzimuthVec3 φ, 0)) ∧
    (∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 → ∀ φ ψ : ℝ,
      W.wy t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereChartDy3 y φ, 0) ∧
      W.wp t y φ ψ = fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereChartDphi3 y φ, 0) ∧
      W.wtt t y φ ψ = fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ) (1, 0, 0) (1, 0, 0) ∧
      W.wts t y φ ψ = fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ) (1, 0, 0) (0, 0, 1) ∧
      W.wty_norm t y φ ψ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ) (1, 0, 0) (0, sphereMeridianVec3 y φ, 0) ∧
      W.wyy t y φ ψ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ)
          (0, sphereChartDy3 y φ, 0) (0, sphereChartDy3 y φ, 0) +
        fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereChartDyy3 y φ, 0) ∧
      W.wyp t y φ ψ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ)
          (0, sphereChartDy3 y φ, 0) (0, sphereChartDphi3 y φ, 0) +
        fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereChartDyp3 y φ, 0) ∧
      W.wpp t y φ ψ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ, ψ)
          (0, sphereChartDphi3 y φ, 0) (0, sphereChartDphi3 y φ, 0) +
        fderiv ℝ G (t, sphereChart2 y φ, ψ) (0, sphereChartDpp3 y φ, 0) ∧
      physicalVarSpherePhaseWaveOp4D W t y φ ψ =
        W.wtt t y φ ψ + 2 * varAxialDrift C t y * W.wts t y φ ψ +
          2 * Real.sqrt (1 - y ^ 2) * C.cty t y * W.wty_norm t y φ ψ +
          ((-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * W.wy t y φ ψ +
           (1 - y ^ 2) * C.ayy t y * W.wyy t y φ ψ +
           (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * W.wp t y φ ψ +
           2 * (1 - y ^ 2) * C.ayp t y * W.wyp t y φ ψ +
           (C.wp t y / (1 - y ^ 2)) * W.wpp t y φ ψ)) := by
  intro W G
  have hc := (clampUpperC2_properties b).2 t ht
  refine ⟨fun {y} hy φ ψ => ?_, fun {y} hy φ ψ => ?_⟩
  · have hq := sphereChartClamped2_eq_of_mem hy φ
    dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase, lift4Et, lift4Es]
    rw [hc.1, hc.2.1, hq, one_mul]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hq := sphereChartClamped2_eq_of_mem hy_c φ
    have hdp : sphereChartClampedDphi3 y φ = sphereChartDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3
      rw [clampLat1_eq_of_mem hy_c]
    have hdpp : sphereChartClampedDphi2_3 y φ = sphereChartDpp3 y φ := by
      unfold sphereChartClampedDphi2_3 sphereChartDpp3
      rw [clampLat1_eq_of_mem hy_c]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase]; rw [hc.1, hq]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase]; rw [hc.1, hq, hdp]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase, lift4Et]
      rw [hc.1, hc.2.1, hc.2.2, hq]; ring
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase, lift4Et, lift4Es]
      rw [hc.1, hc.2.1, hq, one_mul]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase, lift4Et]
      rw [hc.1, hc.2.1, hq, one_mul]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase]; rw [hc.1, hq]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase]; rw [hc.1, hq, hdp]
    · dsimp [W, G, mkUncutoffVarWaveProfile4D_of_C2Vec3Phase]; rw [hc.1, hq, hdp, hdpp]
    · unfold physicalVarSpherePhaseWaveOp4D
      rw [W.ang_div_eq t y hy φ ψ]

/-- **4D Pole-Free `ℝ × Vec3 × ℝ` Coupled Unique Continuation Theorem (`0 sorry`)**:
Applies `coupled_varcoeff_sphere_phase_wave_transport_unique_continuation_4d` to `C²` wave profiles
`FW : Fin NW → ℝ → Vec3 → ℝ → ℝ` and `C¹` transport profiles `FU : Fin NU → ℝ → Vec3 → ℝ → ℝ` on
`Iio b_ext ×ˢ (O_S2 ×ˢ univ)`, concluding `FW i t q ψ = 0` and `FU j t q ψ = 0` across all of
`(-∞, b] × unitSphere2 × [0, 2π]` via `sphereChart2_surj_on_unitSphere2`. -/
theorem coupled_varcoeff_vec3_phase_unique_continuation_4d
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    {C : VarCoeffSphereWaveCoeffs b} {q_diff : ℝ → ℝ → ℝ}
    {NW NU : ℕ}
    (FW : Fin NW → ℝ → Vec3 → ℝ → ℝ)
    (FU : Fin NU → ℝ → Vec3 → ℝ → ℝ)
    {C_WW C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hb_ext : b + 1 / 2 < b_ext)
    (hOpen_O : IsOpen O_S2)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hFW_C2 : ∀ i, ContDiffOn ℝ 2 (fun p : ℝ × Vec3 × ℝ => FW i p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (hFW_per : ∀ i, ∀ t < b_ext, ∀ q ∈ O_S2, ∀ ψ : ℝ, FW i t q (ψ + 2 * Real.pi) = FW i t q ψ)
    (hFW_mean : ∀ i, ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), FW i t q ψ) = 0)
    (hFU_C1 : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Vec3 × ℝ => FU j p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (O_S2 ×ˢ (Set.univ : Set ℝ))))
    (hCWW : 0 ≤ C_WW) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (h_wave_int_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ =>
        (physicalVarSpherePhaseWaveOp4D
          (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C (FW i) hb_ext hOpen_O hS2_O
            hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
          t y φ ψ) ^ 2) t y ≤
      C_WU * (∑ j : Fin NU, intPhiPsi4D
        (fun t y φ ψ =>
          ((mkUncutoffTransportProfile4D_of_C1Vec3Phase (FU j) hb_ext hOpen_O hS2_O (hFU_C1 j)).u
            t y φ ψ) ^ 2) t y) +
      C_WW * (∑ l : Fin NW, intPhiPsi4D
        (uncutoffVarWaveModeJet4D
          (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C (FW l) hb_ext hOpen_O hS2_O
            hwp_decomp hqdiff_cont (hFW_C2 l) (hFW_per l) (hFW_mean l))) t y))
    (h_trans_int_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ =>
        ((mkUncutoffTransportProfile4D_of_C1Vec3Phase (FU j) hb_ext hOpen_O hS2_O (hFU_C1 j)).ut
          t y φ ψ) ^ 2) t y ≤
      C_UW * intPhiPsi4D
        (uncutoffVarSystemJetDensity4D
          (fun i => mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C (FW i) hb_ext hOpen_O hS2_O
            hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
          (fun l => mkUncutoffTransportProfile4D_of_C1Vec3Phase (FU l) hb_ext hOpen_O hS2_O (hFU_C1 l)))
        t y)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
        ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
          uncutoffVarSystemJetDensity4D
            (fun i => mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C (FW i) hb_ext hOpen_O hS2_O
              hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
            (fun l => mkUncutoffTransportProfile4D_of_C1Vec3Phase (FU l) hb_ext hOpen_O hS2_O (hFU_C1 l))
            t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i, ∀ t ≤ b, ∀ q ∈ unitSphere2, ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), FW i t q ψ = 0) ∧
    (∀ j, ∀ t ≤ b, ∀ q ∈ unitSphere2, ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), FU j t q ψ = 0) := by
  let W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C := fun i =>
    mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C (FW i) hb_ext hOpen_O hS2_O
      hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i)
  let U : Fin NU → UncutoffTransportProfile4D := fun j =>
    mkUncutoffTransportProfile4D_of_C1Vec3Phase (FU j) hb_ext hOpen_O hS2_O (hFU_C1 j)
  have hUC := coupled_varcoeff_sphere_phase_wave_transport_unique_continuation_4d
    W U hb0 hCWW hCWU hCUW hb_kv hb_om h_wave_int_le h_trans_int_le h_flat
  refine ⟨fun i t ht q hq ψ hψ => ?_, fun j t ht q hq ψ hψ => ?_⟩
  · rcases sphereChart2_surj_on_unitSphere2 hq with ⟨y, hy, φ, hφ, hq_eq⟩
    have hw_eq := ((mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C (FW i)
      hb_ext hOpen_O hS2_O hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i) ht).1
      hy φ ψ).1
    rw [← hq_eq, ← hw_eq]
    exact hUC.1 i t ht y hy φ hφ ψ hψ
  · rcases sphereChart2_surj_on_unitSphere2 hq with ⟨y, hy, φ, hφ, hq_eq⟩
    have hu_eq := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar (FU j)
      hb_ext hOpen_O hS2_O (hFU_C1 j) ht hy φ ψ).1
    rw [← hq_eq, ← hu_eq]
    exact hUC.2 j t ht y hy φ hφ ψ hψ


/-- Monotonic restriction of `VarCoeffSphereWaveCoeffs b₀` to any smaller threshold `b ≤ b₀`,
preserving `Ω_rot, K₀, K_var` unchanged while allowing `e^{b/2}` to be made arbitrarily small. -/
def restrictVarCoeffSphereWaveCoeffs {b b₀ : ℝ} (hle : b ≤ b₀)
    (C₀ : VarCoeffSphereWaveCoeffs b₀) : VarCoeffSphereWaveCoeffs b where
  σ_side := C₀.σ_side
  Ω_rot := C₀.Ω_rot
  K₀ := C₀.K₀
  K_var := C₀.K_var
  k_var := C₀.k_var
  k_t := C₀.k_t
  k_y := C₀.k_y
  ayy := C₀.ayy
  ayy_t := C₀.ayy_t
  ayy_y := C₀.ayy_y
  ayp := C₀.ayp
  ayp_t := C₀.ayp_t
  ayp_y := C₀.ayp_y
  wp := C₀.wp
  wp_t := C₀.wp_t
  wp_y := C₀.wp_y
  cty := C₀.cty
  cty_t := C₀.cty_t
  cty_y := C₀.cty_y
  hσ := C₀.hσ
  hΩ := C₀.hΩ
  hK₀ := C₀.hK₀
  hKv := C₀.hKv
  cont_k := C₀.cont_k
  cont_kt := C₀.cont_kt
  cont_ky := C₀.cont_ky
  cont_ayy := C₀.cont_ayy
  cont_ayyt := C₀.cont_ayyt
  cont_ayyy := C₀.cont_ayyy
  cont_ayp := C₀.cont_ayp
  cont_aypt := C₀.cont_aypt
  cont_aypy := C₀.cont_aypy
  cont_wp := C₀.cont_wp
  cont_wpt := C₀.cont_wpt
  cont_wpy := C₀.cont_wpy
  cont_cty := C₀.cont_cty
  cont_ctyt := C₀.cont_ctyt
  cont_ctyy := C₀.cont_ctyy
  deriv_k_t := C₀.deriv_k_t
  deriv_k_y := C₀.deriv_k_y
  deriv_ayy_t := C₀.deriv_ayy_t
  deriv_ayy_y := C₀.deriv_ayy_y
  deriv_ayp_t := C₀.deriv_ayp_t
  deriv_ayp_y := C₀.deriv_ayp_y
  deriv_wp_t := C₀.deriv_wp_t
  deriv_wp_y := C₀.deriv_wp_y
  deriv_cty_t := C₀.deriv_cty_t
  deriv_cty_y := C₀.deriv_cty_y
  bds_k := fun t ht y hy => C₀.bds_k t (le_trans ht hle) y hy
  bds_ayy := fun t ht y hy => C₀.bds_ayy t (le_trans ht hle) y hy
  bds_wp := fun t ht y hy => C₀.bds_wp t (le_trans ht hle) y hy
  bds_ayp := fun t ht y hy => C₀.bds_ayp t (le_trans ht hle) y hy
  bds_cty := fun t ht y hy => C₀.bds_cty t (le_trans ht hle) y hy

/-- Pointwise control of `(W.ws)²` and `(W.wt)²` by `uncutoffVarWaveModeJet4D W` on `t ≤ b ≤ 0`
(`0 sorry`). -/
lemma wt_sq_and_ws_sq_le_uncutoffVarWaveModeJet4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (hb0 : b ≤ 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Icc (-1 : ℝ) 1) (φ ψ : ℝ) :
    (W.ws t y φ ψ) ^ 2 ≤
      (1 / C.Ω_rot ^ 2) * uncutoffVarWaveModeJet4D W t y φ ψ ∧
    (W.wt t y φ ψ) ^ 2 ≤
      4 * (2 + C.K₀ ^ 2 / C.Ω_rot ^ 2 + C.K_var ^ 2) *
        uncutoffVarWaveModeJet4D W t y φ ψ := by
  have ht0 : t ≤ 0 := le_trans ht hb0
  have hΩ2_pos : 0 < C.Ω_rot ^ 2 := sq_pos_of_ne_zero C.hΩ
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (-2 * t) :=
    Real.one_le_exp (by linarith)
  set J : ℝ := uncutoffVarWaveModeJet4D W t y φ ψ
  have hrot_le_J : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 ≤ J := by
    dsimp [J, uncutoffVarWaveModeJet4D]
    nlinarith [sq_nonneg (W.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W t y φ ψ),
      sq_nonneg (W.wy_norm t y φ ψ), sq_nonneg (W.wp_norm t y φ ψ)]
  have hdt_le_J : (uncutoffVarWaveDt4D W t y φ ψ) ^ 2 ≤ J := by
    dsimp [J, uncutoffVarWaveModeJet4D]
    have hr_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by positivity
    nlinarith [sq_nonneg (W.w t y φ ψ), sq_nonneg (W.wy_norm t y φ ψ),
      sq_nonneg (W.wp_norm t y φ ψ), hr_nn]
  have hwy_le_J : (W.wy_norm t y φ ψ) ^ 2 ≤ J := by
    dsimp [J, uncutoffVarWaveModeJet4D]
    have hr_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by positivity
    nlinarith [sq_nonneg (W.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W t y φ ψ),
      sq_nonneg (W.wp_norm t y φ ψ), hr_nn]
  have hws_sq : C.Ω_rot ^ 2 * (W.ws t y φ ψ) ^ 2 ≤ J := by
    have h1 : C.Ω_rot ^ 2 * (W.ws t y φ ψ) ^ 2 ≤
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hexp_ge1
        (mul_nonneg hΩ2_pos.le (sq_nonneg (W.ws t y φ ψ)))
      linarith [show Real.exp (-2 * t) * (C.Ω_rot ^ 2 * (W.ws t y φ ψ) ^ 2) =
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 by ring]
    exact le_trans h1 hrot_le_J
  have hws_div : (W.ws t y φ ψ) ^ 2 ≤ (1 / C.Ω_rot ^ 2) * J := by
    have hm := mul_le_mul_of_nonneg_left hws_sq (by positivity : 0 ≤ 1 / C.Ω_rot ^ 2)
    have hcancel : (1 / C.Ω_rot ^ 2) * (C.Ω_rot ^ 2 * (W.ws t y φ ψ) ^ 2) =
        (W.ws t y φ ψ) ^ 2 := by
      field_simp [C.hΩ]
    rwa [hcancel] at hm
  refine ⟨hws_div, ?_⟩
  -- Decompose W.wt = D_t W + σ_side Ω_rot e^{-t} W.ws + C.k_var W.ws - √(1-y²) C.cty W.wy_norm
  have hwt_eq : W.wt t y φ ψ =
      uncutoffVarWaveDt4D W t y φ ψ +
      (C.σ_side * C.Ω_rot * Real.exp (-t) * W.ws t y φ ψ) +
      (C.k_var t y * W.ws t y φ ψ) -
      (Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ) := by
    unfold uncutoffVarWaveDt4D varAxialDrift
    ring
  have h4sq : ∀ a₁ a₂ a₃ a₄ : ℝ,
      (a₁ + a₂ + a₃ - a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    intro a₁ a₂ a₃ a₄
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ + a₄),
               sq_nonneg (a₂ - a₃), sq_nonneg (a₂ + a₄), sq_nonneg (a₃ + a₄)]
  have ht2 : (C.σ_side * C.Ω_rot * Real.exp (-t) * W.ws t y φ ψ) ^ 2 ≤ J := by
    have heq : (C.σ_side * C.Ω_rot * Real.exp (-t) * W.ws t y φ ψ) ^ 2 =
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by
      have hexp2 : (Real.exp (-t)) ^ 2 = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (C.σ_side * C.Ω_rot * Real.exp (-t) * W.ws t y φ ψ) ^ 2
          = C.σ_side ^ 2 * C.Ω_rot ^ 2 * (Real.exp (-t)) ^ 2 * (W.ws t y φ ψ) ^ 2 := by ring
        _ = 1 * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by rw [C.hσ, hexp2]
        _ = C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 := by ring
    rw [heq]; exact hrot_le_J
  have hk_abs : |C.k_var t y| ≤ C.K₀ := (C.bds_k t ht y hy).1
  have hk_sq : (C.k_var t y) ^ 2 ≤ C.K₀ ^ 2 := by
    have h0 : 0 ≤ C.K₀ := le_trans zero_le_one C.hK₀
    rw [← sq_abs (C.k_var t y)]
    nlinarith [hk_abs, abs_nonneg (C.k_var t y), h0]
  have ht3 : (C.k_var t y * W.ws t y φ ψ) ^ 2 ≤ (C.K₀ ^ 2 / C.Ω_rot ^ 2) * J := by
    calc (C.k_var t y * W.ws t y φ ψ) ^ 2
        = (C.k_var t y) ^ 2 * (W.ws t y φ ψ) ^ 2 := by ring
      _ ≤ C.K₀ ^ 2 * ((1 / C.Ω_rot ^ 2) * J) :=
          mul_le_mul hk_sq hws_div (sq_nonneg _) (by positivity)
      _ = (C.K₀ ^ 2 / C.Ω_rot ^ 2) * J := by ring
  have hcty_abs : |C.cty t y| ≤ C.K_var * Real.exp t := (C.bds_cty t ht y hy).1
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
  have hKv_nn : 0 ≤ C.K_var := le_trans zero_le_one C.hKv
  have hcty_le : |C.cty t y| ≤ C.K_var :=
    le_trans hcty_abs (by nlinarith [hexp_le1, hKv_nn])
  have hs_le1 : (Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
    have hy2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [Real.sq_sqrt hy2_nn]; nlinarith [sq_nonneg y]
  have hcty_sq : (C.cty t y) ^ 2 ≤ C.K_var ^ 2 := by
    rw [← sq_abs (C.cty t y)]
    nlinarith [hcty_le, abs_nonneg (C.cty t y), hKv_nn]
  have ht4 : (Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ) ^ 2 ≤ C.K_var ^ 2 * J := by
    have hprod_le : (Real.sqrt (1 - y ^ 2)) ^ 2 * (C.cty t y) ^ 2 ≤ C.K_var ^ 2 := by
      calc (Real.sqrt (1 - y ^ 2)) ^ 2 * (C.cty t y) ^ 2
          ≤ 1 * C.K_var ^ 2 := mul_le_mul hs_le1 hcty_sq (sq_nonneg _) zero_le_one
        _ = C.K_var ^ 2 := one_mul _
    calc (Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ) ^ 2
        = ((Real.sqrt (1 - y ^ 2)) ^ 2 * (C.cty t y) ^ 2) * (W.wy_norm t y φ ψ) ^ 2 := by ring
      _ ≤ C.K_var ^ 2 * J := mul_le_mul hprod_le hwy_le_J (sq_nonneg _) (by positivity)
  have hsum := h4sq (uncutoffVarWaveDt4D W t y φ ψ)
    (C.σ_side * C.Ω_rot * Real.exp (-t) * W.ws t y φ ψ)
    (C.k_var t y * W.ws t y φ ψ)
    (Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ)
  rw [← hwt_eq] at hsum
  have hJ_nn : 0 ≤ J := uncutoffVarWaveModeJet4D_nonneg W t y φ ψ
  linarith only [hsum, hdt_le_J, ht2, ht3, ht4, hJ_nn,
    show 4 * (J + J + (C.K₀ ^ 2 / C.Ω_rot ^ 2) * J + C.K_var ^ 2 * J) =
      4 * (2 + C.K₀ ^ 2 / C.Ω_rot ^ 2 + C.K_var ^ 2) * J by ring]


/-- Chain rule for `4 × 4` Jacobian matrices `jacobianMat4 (Ψ ∘ Φ) x = jacobianMat4 Ψ (Φ x) * jacobianMat4 Φ x`
(`0 sorry`). -/
lemma jacobianMat4_comp {Ψ Φ : Vec4 → Vec4} {x : Vec4}
    (hΨ : DifferentiableAt ℝ Ψ (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    jacobianMat4 (Ψ ∘ Φ) x = jacobianMat4 Ψ (Φ x) * jacobianMat4 Φ x := by
  ext m a
  rw [Matrix.mul_apply]
  change pderiv4 a (fun z => Ψ (Φ z) m) x =
    ∑ b : Fin 4, pderiv4 b (fun z => Ψ z m) (Φ x) * pderiv4 a (fun z => Φ z b) x
  let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
  have hproj : ∀ v : Vec4, proj v = v m := fun v => by
    change @inner ℝ Vec4 _ (basisVec4 m) v = v m
    fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
  have hfn : (fun z : Vec4 => Ψ (Φ z) m) = (proj ∘ Ψ) ∘ Φ := by
    ext z; simp [Function.comp, hproj]
  unfold pderiv4
  rw [hfn, fderiv_comp x (proj.differentiableAt.comp (Φ x) hΨ) hΦ,
      ContinuousLinearMap.comp_apply]
  let v : Vec4 := fderiv ℝ Φ x (basisVec4 a)
  have hv_coord : ∀ b : Fin 4, v b = fderiv ℝ (fun z => Φ z b) x (basisVec4 a) := by
    intro b
    let pb : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 b)
    have hpb : ∀ w : Vec4, pb w = w b := fun w => by
      change @inner ℝ Vec4 _ (basisVec4 b) w = w b
      fin_cases b <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hfb : (fun z : Vec4 => Φ z b) = pb ∘ Φ := by ext z; exact (hpb (Φ z)).symm
    rw [hfb, fderiv_comp x pb.differentiableAt hΦ, pb.fderiv, ContinuousLinearMap.comp_apply,
        hpb v]
  change fderiv ℝ (proj ∘ Ψ) (Φ x) v = _
  rw [vec4_eq_sum_basis v, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, smul_eq_mul, hv_coord b]
  have hfm : (fun z : Vec4 => Ψ z m) = proj ∘ Ψ := by ext z; exact (hproj (Ψ z)).symm
  rw [hfm]
  ring

/-- Derivative at `θ = 0` of the `(0, 2)` metric pullback `pullbackSym2_4 (Φ θ) g y` along any
smooth flow `Φ` generated by `Z` equals `lieDerivMetric4 Z g y` (`0 sorry`). -/
lemma hasDerivAt_pullbackSym2_4_zero
    {g : Sym2Field4} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => Φ θ z σ) (Z z σ) 0)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    {y : Vec4} (hy : y ∈ U) (α β : Fin 4) :
    HasDerivAt (fun h => pullbackSym2_4 (Φ h) g y α β) (lieDerivMetric4 Z g y α β) 0 := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hJ0 : jacobianMat4 (Φ 0) y = 1 := by
    ext ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ 0 z ρ) =ᶠ[nhds y] (fun z : Vec4 => proj z) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      rw [hproj, hΦ_zero z hz]
    change pderiv4 μ (fun z => Φ 0 z ρ) y = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ μ
    unfold pderiv4
    rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 μ)]
    fin_cases ρ <;> fin_cases μ <;> simp [basisVec4, EuclideanSpace.single]
  have hJ_deriv0 : ∀ ρ μ : Fin 4,
      HasDerivAt (fun h => jacobianMat4 (Φ h) y ρ μ) (pderiv4 μ (fun z => Z z ρ) y) 0 := by
    intro ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    let F : ℝ × Vec4 → ℝ := proj ∘ Function.uncurry Φ
    have hF_val : ∀ h z, F (h, z) = Φ h z ρ := fun h z => hproj (Φ h z)
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U) :=
      proj.contDiff.comp_contDiffOn hΦ_smooth
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F ((0 : ℝ), y) :=
      hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)
    have hsymm : IsSymmSndFDerivAt ℝ F ((0 : ℝ), y) :=
      hF_at.isSymmSndFDerivAt (by simp)
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), y) :=
      (hF_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev_μ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)
    let ev_1 : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
    have h_eq1 : (fun h : ℝ => jacobianMat4 (Φ h) y ρ μ) =
        fun h : ℝ => ev_μ (fderiv ℝ F (h, y)) := by
      ext h
      change pderiv4 μ (fun z => Φ h z ρ) y = _
      unfold pderiv4
      simp_rw [← hF_val]
      have hdiff : DifferentiableAt ℝ F (h, y) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun z : Vec4 => F (h, z))
          ((fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y :=
        hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) h y)
      rw [hcomp.fderiv]; rfl
    rw [h_eq1]
    have hZ_eq : (fun z : Vec4 => Z z ρ) =ᶠ[nhds y]
        (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z))) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      have hdiff : DifferentiableAt ℝ F ((0 : ℝ), z) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
      have hcomp : HasDerivAt (fun h : ℝ => F (h, z)) (fderiv ℝ F ((0 : ℝ), z) (1, 0)) (0 : ℝ) := by
        have hf : HasFDerivAt (fun h : ℝ => F (h, z))
            ((fderiv ℝ F ((0 : ℝ), z)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4)) (0 : ℝ) :=
          hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) z)
        simpa using hf.hasDerivAt
      simp_rw [hF_val] at hcomp
      exact (hΦ_gen z hz ρ).unique hcomp
    have hZ_pderiv : pderiv4 μ (fun z => Z z ρ) y =
        fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y) (0, basisVec4 μ) (1, 0) := by
      unfold pderiv4
      rw [hZ_eq.fderiv_eq]
      have hcomp : HasFDerivAt (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z)))
          (ev_1.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4))) y :=
        ev_1.hasFDerivAt.comp y
          (hDF_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y))
      rw [hcomp.fderiv]; rfl
    rw [hZ_pderiv, ← hsymm.eq ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 μ)]
    have hcomp_h : HasFDerivAt (fun h : ℝ => ev_μ (fderiv ℝ F (h, y)))
        (ev_μ.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4))) (0 : ℝ) :=
      ev_μ.hasFDerivAt.comp (0 : ℝ)
        (hDF_diff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) y))
    simpa [ev_μ] using hcomp_h.hasDerivAt
  have hΦ_vec_deriv : HasDerivAt (fun h => Φ h y) (Z y) 0 := by
    have hsum : HasDerivAt (fun h => ∑ σ : Fin 4, (Φ h y σ) • basisVec4 σ)
        (∑ σ : Fin 4, (Z y σ) • basisVec4 σ) 0 := by
      simpa [Finset.sum_fn] using HasDerivAt.sum
        (fun σ (_ : σ ∈ (univ : Finset (Fin 4))) => (hΦ_gen y hy σ).smul_const (basisVec4 σ))
    simpa [← vec4_eq_sum_basis] using hsum
  have hg_deriv : ∀ ρ τ : Fin 4,
      HasDerivAt (fun h => g (Φ h y) ρ τ)
        (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y) 0 := by
    intro ρ τ
    have hgd : DifferentiableAt ℝ (fun z => g z ρ τ) y :=
      (hg_diff ρ τ y hy).differentiableAt (hOpen.mem_nhds hy)
    have hgd' : DifferentiableAt ℝ (fun z => g z ρ τ) (Φ 0 y) := by
      rwa [hΦ_zero y hy]
    have hc : HasDerivAt (fun h => g (Φ h y) ρ τ)
        (fderiv ℝ (fun z => g z ρ τ) y (Z y)) 0 := by
      have hc0 := hgd'.hasFDerivAt.comp_hasDerivAt 0 hΦ_vec_deriv
      rwa [hΦ_zero y hy] at hc0
    have hlin : fderiv ℝ (fun z => g z ρ τ) y (Z y) =
        ∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y := by
      conv_lhs => rw [vec4_eq_sum_basis (Z y)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [map_smul, smul_eq_mul]
      rfl
    rwa [hlin] at hc
  have hfn : (fun h => pullbackSym2_4 (Φ h) g y α β) =
      fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
        jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β := by
    ext h
    unfold pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfn]
  have hterm : ∀ ρ τ : Fin 4,
      HasDerivAt
        (fun h => jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
        ((pderiv4 α (fun z => Z z ρ) y * g (Φ 0 y) ρ τ +
          jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y)) *
            jacobianMat4 (Φ 0) y τ β +
          (jacobianMat4 (Φ 0) y ρ α * g (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y) 0 :=
    fun ρ τ => ((hJ_deriv0 ρ α).mul (hg_deriv ρ τ)).mul (hJ_deriv0 τ β)
  have hsum2 :
      HasDerivAt
        (fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
        (∑ ρ : Fin 4, ∑ τ : Fin 4,
          ((pderiv4 α (fun z => Z z ρ) y * g (Φ 0 y) ρ τ +
            jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y)) *
              jacobianMat4 (Φ 0) y τ β +
            (jacobianMat4 (Φ 0) y ρ α * g (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y)) 0 := by
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
      (fun ρ _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
          (fun τ _ => hterm ρ τ))
    simpa [Finset.sum_fn] using hs
  convert hsum2 using 1
  rw [hJ0, hΦ_zero y hy]
  unfold lieDerivMetric4
  simp only [Matrix.one_apply, Fin.sum_univ_four]
  fin_cases α <;> fin_cases β <;> simp <;> ring

private lemma mat4_zero_of_conj_zero {J J_inv M : Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : J * J_inv = 1) (hc : J.transpose * M * J = 0) : M = 0 := by
  have hT : J_inv.transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc M = 1 * M * 1 := by simp
    _ = (J_inv.transpose * J.transpose) * M * (J * J_inv) := by rw [hT, h1]
    _ = J_inv.transpose * (J.transpose * M * J) * J_inv := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hc]; simp

private lemma hasDerivAt_mat4_conj_zero {J M : Matrix (Fin 4) (Fin 4) ℝ}
    {P : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hd : ∀ ρ τ : Fin 4, HasDerivAt (fun θ => P θ ρ τ) (M ρ τ) 0) (α β : Fin 4) :
    HasDerivAt (fun θ => (J.transpose * P θ * J) α β) ((J.transpose * M * J) α β) 0 := by
  have hrew : ∀ Q : Matrix (Fin 4) (Fin 4) ℝ,
      (J.transpose * Q * J) α β =
        ∑ ρ : Fin 4, ∑ τ : Fin 4, J ρ α * Q ρ τ * J τ β := fun Q => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [hrew]
  have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
    (fun ρ _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
        (fun τ _ => (((hd ρ τ).const_mul (J ρ α)).mul_const (J τ β))))
  simpa [Finset.sum_fn] using hs

private lemma flow_jacobianMat4_mul_inv
    {ΦT : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    {x₀ : Vec4} (hx₀ : x₀ ∈ U) (s : ℝ) :
    jacobianMat4 (ΦT s) x₀ * jacobianMat4 (ΦT (-s)) (ΦT s x₀) = 1 := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦT_diff : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦT t) z := fun t {z} hz =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hxs : ΦT s x₀ ∈ U := hΦT_U s hx₀
  have hcomp := jacobianMat4_comp (hΦT_diff s (hΦT_U (-s) hxs)) (hΦT_diff (-s) hxs)
  have hpt : ΦT (-s) (ΦT s x₀) = x₀ := by
    rw [← hΦT_add (-s) s x₀ hx₀, neg_add_cancel, hΦT_zero x₀ hx₀]
  rw [hpt] at hcomp
  have hid_ev : (ΦT s ∘ ΦT (-s)) =ᶠ[nhds (ΦT s x₀)] id := by
    filter_upwards [hOpen.mem_nhds hxs] with z hz
    simp [Function.comp, ← hΦT_add s (-s) z hz, hΦT_zero z hz]
  have hJid : jacobianMat4 (ΦT s ∘ ΦT (-s)) (ΦT s x₀) = 1 := by
    ext m a
    change pderiv4 a (fun z => (ΦT s ∘ ΦT (-s)) z m) (ΦT s x₀) = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
    have hev_m : (fun z => (ΦT s ∘ ΦT (-s)) z m) =ᶠ[nhds (ΦT s x₀)] fun z => z m :=
      hid_ev.mono fun _ hz => congr_arg (fun v : Vec4 => v m) hz
    let pm : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
    have hpm : ∀ v : Vec4, pm v = v m := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 m) v = v m
      fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hfn : (fun z : Vec4 => z m) = pm := by ext z; exact (hpm z).symm
    unfold pderiv4
    rw [hev_m.fderiv_eq, hfn, pm.fderiv, hpm (basisVec4 a)]
    fin_cases m <;> fin_cases a <;> simp [basisVec4, EuclideanSpace.single]
  rw [← hcomp, hJid]

private lemma flow_pullbackSym2_4_comm_conj
    {g : Sym2Field4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hIsoT : ∀ (t : ℝ), ∀ y ∈ U, pullbackSym2_4 (ΦT t) g y = g y)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    {x₀ : Vec4} (hx₀ : x₀ ∈ U) (s θ : ℝ) :
    (jacobianMat4 (ΦT s) x₀).transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s x₀) *
        jacobianMat4 (ΦT s) x₀ =
      pullbackSym2_4 (ΦZ θ) g x₀ := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦT_diff : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦT t) z := fun t {z} hz =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hΦZ_diff : ∀ (θ : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (ΦZ θ) z := fun θ {z} hz =>
    ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ z).differentiableAt
  have hxs : ΦT s x₀ ∈ U := hΦT_U s hx₀
  have h1 : (jacobianMat4 (ΦT s) x₀).transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s x₀) *
        jacobianMat4 (ΦT s) x₀ =
      pullbackSym2_4 (ΦZ θ ∘ ΦT s) g x₀ := by
    unfold pullbackSym2_4
    rw [jacobianMat4_comp (hΦZ_diff θ hxs) (hΦT_diff s hx₀), Matrix.transpose_mul]
    simp only [Matrix.mul_assoc, Function.comp]
  have h2 : pullbackSym2_4 (ΦZ θ ∘ ΦT s) g x₀ = pullbackSym2_4 (ΦT s ∘ ΦZ θ) g x₀ := by
    have hev : (ΦZ θ ∘ ΦT s) =ᶠ[nhds x₀] (ΦT s ∘ ΦZ θ) := by
      filter_upwards [hOpen.mem_nhds hx₀] with z hz
      exact (hFlows s θ z hz).symm
    have hJ_eq : jacobianMat4 (ΦZ θ ∘ ΦT s) x₀ = jacobianMat4 (ΦT s ∘ ΦZ θ) x₀ := by
      ext m a
      change fderiv ℝ (fun z => (ΦZ θ ∘ ΦT s) z m) x₀ (basisVec4 a) =
        fderiv ℝ (fun z => (ΦT s ∘ ΦZ θ) z m) x₀ (basisVec4 a)
      have hev_m : (fun z => (ΦZ θ ∘ ΦT s) z m) =ᶠ[nhds x₀]
          (fun z => (ΦT s ∘ ΦZ θ) z m) :=
        hev.mono fun _ hz => congr_arg (fun v : Vec4 => v m) hz
      rw [hev_m.fderiv_eq]
    unfold pullbackSym2_4
    rw [hJ_eq]
    simp [Function.comp, hFlows s θ x₀ hx₀]
  have h3 : pullbackSym2_4 (ΦT s ∘ ΦZ θ) g x₀ = pullbackSym2_4 (ΦZ θ) g x₀ := by
    unfold pullbackSym2_4
    rw [jacobianMat4_comp (hΦT_diff s (hΦZ_U θ hx₀)) (hΦZ_diff θ hx₀), Matrix.transpose_mul]
    have hiso := hIsoT s (ΦZ θ x₀) (hΦZ_U θ hx₀)
    unfold pullbackSym2_4 at hiso
    calc ((jacobianMat4 (ΦZ θ) x₀).transpose * (jacobianMat4 (ΦT s) (ΦZ θ x₀)).transpose) *
          g ((ΦT s ∘ ΦZ θ) x₀) * (jacobianMat4 (ΦT s) (ΦZ θ x₀) * jacobianMat4 (ΦZ θ) x₀)
        = (jacobianMat4 (ΦZ θ) x₀).transpose *
            ((jacobianMat4 (ΦT s) (ΦZ θ x₀)).transpose * g (ΦT s (ΦZ θ x₀)) *
              jacobianMat4 (ΦT s) (ΦZ θ x₀)) *
            jacobianMat4 (ΦZ θ) x₀ := by
          simp only [Function.comp, Matrix.mul_assoc]
      _ = (jacobianMat4 (ΦZ θ) x₀).transpose * g (ΦZ θ x₀) * jacobianMat4 (ΦZ θ) x₀ := by
          rw [hiso]
  rw [h1, h2, h3]

/-- **Stationary Isometry Propagation of `ℒ_Z g = 0` (`0 sorry`)**:
When `ΦT` is a smooth Killing flow (`IsKillingField4 T g U`) commuting with the smooth flow `ΦZ`
generated by `Z`, vanishing of `(ℒ_Z g)(x₀) = 0` at a cross-section point `x₀ ∈ U` implies
`(ℒ_Z g)(ΦT s x₀) = 0` along the entire `ΦT`-orbit `s ∈ ℝ`. -/
theorem stationary_isometry_preserves_lieDerivMetric4
    {g : Sym2Field4} {T Z : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hKillT : IsKillingField4 T g U)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    {x₀ : Vec4} (hx₀ : x₀ ∈ U)
    (hZ0 : ∀ μ ν : Fin 4, lieDerivMetric4 Z g x₀ μ ν = 0)
    (s : ℝ) :
    ∀ μ ν : Fin 4, lieDerivMetric4 Z g (ΦT s x₀) μ ν = 0 := by
  have hIsoT : ∀ (t : ℝ), ∀ y ∈ U, pullbackSym2_4 (ΦT t) g y = g y :=
    pullbackSym2_4_eq_of_isKillingField4 hOpen hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hg_diff hKillT
  have hxs : ΦT s x₀ ∈ U := hΦT_U s hx₀
  have hJs_Jinv := flow_jacobianMat4_mul_inv hOpen hΦT_sm hΦT_U hΦT_zero hΦT_add hx₀ s
  have hconj_zero :
      (jacobianMat4 (ΦT s) x₀).transpose * Matrix.of (lieDerivMetric4 Z g (ΦT s x₀)) *
        jacobianMat4 (ΦT s) x₀ = 0 := by
    ext α β
    have hd_rhs := hasDerivAt_pullbackSym2_4_zero hOpen hΦZ_sm hΦZ_zero hΦZ_gen hg_diff hx₀ α β
    rw [hZ0 α β] at hd_rhs
    have hd_lhs := hasDerivAt_mat4_conj_zero (J := jacobianMat4 (ΦT s) x₀)
      (M := Matrix.of (lieDerivMetric4 Z g (ΦT s x₀)))
      (P := fun θ => pullbackSym2_4 (ΦZ θ) g (ΦT s x₀))
      (fun ρ τ => hasDerivAt_pullbackSym2_4_zero hOpen hΦZ_sm hΦZ_zero hΦZ_gen hg_diff hxs ρ τ)
      α β
    have hfn_eq : (fun θ => ((jacobianMat4 (ΦT s) x₀).transpose *
          pullbackSym2_4 (ΦZ θ) g (ΦT s x₀) * jacobianMat4 (ΦT s) x₀) α β) =
        fun θ => pullbackSym2_4 (ΦZ θ) g x₀ α β := by
      ext θ
      rw [flow_pullbackSym2_4_comm_conj hOpen hΦT_sm hΦT_U hIsoT hΦZ_sm hΦZ_U hFlows hx₀ s θ]
    rw [hfn_eq] at hd_lhs
    exact hd_lhs.unique hd_rhs
  have hM_zero := mat4_zero_of_conj_zero hJs_Jinv hconj_zero
  intro μ ν
  simpa using congr_fun (congr_fun hM_zero μ) ν

private lemma abs_le_pow_succ_of_hasDerivAt (f f' : ℝ → ℝ) {r_max C : ℝ} (k : ℕ)
    (hr_max : 0 ≤ r_max) (hC : 0 ≤ C)
    (hderiv : ∀ s ∈ Icc (-r_max) r_max, HasDerivAt f (f' s) s)
    (hf0 : f 0 = 0)
    (hbdd : ∀ s ∈ Icc (-r_max) r_max, |f' s| ≤ C * |s| ^ k) :
    ∀ r ∈ Icc (-r_max) r_max, |f r| ≤ C * |r| ^ (k + 1) := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  intro r hr
  rcases le_total (0 : ℝ) r with h0r | hr0
  · have hsub : Icc 0 r ⊆ Icc (-r_max) r_max := fun s hs =>
      ⟨by linarith only [hr_max, hs.1], le_trans hs.2 hr.2⟩
    have hP : ∀ s : ℝ, HasDerivAt (fun z => C * z ^ (k + 1))
        (C * (((k + 1 : ℕ) : ℝ) * s ^ k)) s := fun s => by
      simpa using (hasDerivAt_pow (k + 1) s).const_mul C
    have hbound : ∀ s ∈ Icc 0 r, |f' s| ≤ C * (((k + 1 : ℕ) : ℝ) * s ^ k) := by
      intro s hs
      have hb := hbdd s (hsub hs)
      rw [abs_of_nonneg hs.1] at hb
      have hsk : 0 ≤ s ^ k := pow_nonneg hs.1 k
      calc |f' s| ≤ C * (1 * s ^ k) := by rwa [one_mul]
        _ ≤ C * (((k + 1 : ℕ) : ℝ) * s ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 hsk) hC
    have hupper : f r ≤ C * r ^ (k + 1) := by
      let g₁ : ℝ → ℝ := fun z => C * z ^ (k + 1) - f z
      have hg₁ : ∀ s ∈ Icc 0 r,
          HasDerivAt g₁ (C * (((k + 1 : ℕ) : ℝ) * s ^ k) - f' s) s :=
        fun s hs => (hP s).sub (hderiv s (hsub hs))
      have hmono : MonotoneOn g₁ (Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun s hs => (hg₁ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hg₁ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hg₁ s hs').deriv]
          linarith only [(abs_le.mp (hbound s hs')).2]
      have h0_le := hmono ⟨le_rfl, h0r⟩ ⟨h0r, le_rfl⟩ h0r
      dsimp [g₁] at h0_le
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero] at h0_le
      linarith only [h0_le]
    have hlower : -(C * r ^ (k + 1)) ≤ f r := by
      let g₂ : ℝ → ℝ := fun z => C * z ^ (k + 1) + f z
      have hg₂ : ∀ s ∈ Icc 0 r,
          HasDerivAt g₂ (C * (((k + 1 : ℕ) : ℝ) * s ^ k) + f' s) s :=
        fun s hs => (hP s).add (hderiv s (hsub hs))
      have hmono : MonotoneOn g₂ (Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact fun s hs => (hg₂ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hg₂ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hg₂ s hs').deriv]
          linarith only [(abs_le.mp (hbound s hs')).1]
      have h0_le := hmono ⟨le_rfl, h0r⟩ ⟨h0r, le_rfl⟩ h0r
      dsimp [g₂] at h0_le
      rw [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, add_zero] at h0_le
      linarith only [h0_le]
    rw [abs_of_nonneg h0r]
    exact abs_le.mpr ⟨hlower, hupper⟩
  · have hsub : Icc r 0 ⊆ Icc (-r_max) r_max := fun s hs =>
      ⟨le_trans hr.1 hs.1, le_trans hs.2 hr_max⟩
    have hP : ∀ s : ℝ, HasDerivAt (fun z => C * (-z) ^ (k + 1))
        (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k))) s := fun s => by
      have hc := ((hasDerivAt_neg s).pow (k + 1)).const_mul C
      have hsub_k : k + 1 - 1 = k := rfl
      rw [hsub_k] at hc
      convert hc using 1
      ring
    have hbound : ∀ s ∈ Icc r 0, |f' s| ≤ C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k) := by
      intro s hs
      have hb := hbdd s (hsub hs)
      rw [abs_of_nonpos hs.2] at hb
      have hsk : 0 ≤ (-s) ^ k := pow_nonneg (neg_nonneg.mpr hs.2) k
      calc |f' s| ≤ C * (1 * (-s) ^ k) := by rwa [one_mul]
        _ ≤ C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1 hsk) hC
    have hupper : f r ≤ C * (-r) ^ (k + 1) := by
      let h₁ : ℝ → ℝ := fun z => C * (-z) ^ (k + 1) - f z
      have hh₁ : ∀ s ∈ Icc r 0,
          HasDerivAt h₁ (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k)) - f' s) s :=
        fun s hs => (hP s).sub (hderiv s (hsub hs))
      have hanti : AntitoneOn h₁ (Icc r 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r 0)
        · exact fun s hs => (hh₁ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hh₁ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hh₁ s hs').deriv]
          linarith only [(abs_le.mp (hbound s hs')).1]
      have h0_le := hanti ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
      dsimp [h₁] at h0_le
      rw [neg_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero] at h0_le
      linarith only [h0_le]
    have hlower : -(C * (-r) ^ (k + 1)) ≤ f r := by
      let h₂ : ℝ → ℝ := fun z => C * (-z) ^ (k + 1) + f z
      have hh₂ : ∀ s ∈ Icc r 0,
          HasDerivAt h₂ (-(C * (((k + 1 : ℕ) : ℝ) * (-s) ^ k)) + f' s) s :=
        fun s hs => (hP s).add (hderiv s (hsub hs))
      have hanti : AntitoneOn h₂ (Icc r 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r 0)
        · exact fun s hs => (hh₂ s hs).continuousAt.continuousWithinAt
        · exact fun s hs => (hh₂ s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hh₂ s hs').deriv]
          linarith only [(abs_le.mp (hbound s hs')).2]
      have h0_le := hanti ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
      dsimp [h₂] at h0_le
      rw [neg_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, add_zero] at h0_le
      linarith only [h0_le]
    rw [abs_of_nonpos hr0]
    exact abs_le.mpr ⟨hlower, hupper⟩

private lemma flat_ode_chain_power_bound (G : ℕ → ℝ → ℝ) {r_max : ℝ} (hr_max : 0 ≤ r_max)
    (hderiv : ∀ m : ℕ, ∀ s ∈ Icc (-r_max) r_max, HasDerivAt (G m) (G (m + 1) s) s)
    (hzero : ∀ m : ℕ, G m 0 = 0)
    (N : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (htop : ∀ s ∈ Icc (-r_max) r_max, |G N s| ≤ M) :
    ∀ r ∈ Icc (-r_max) r_max, |G 0 r| ≤ M * |r| ^ N := by
  have hdown : ∀ (j m : ℕ),
      (∀ s ∈ Icc (-r_max) r_max, |G (m + j) s| ≤ M) →
      ∀ r ∈ Icc (-r_max) r_max, |G m r| ≤ M * |r| ^ j := by
    intro j
    induction j with
    | zero =>
        intro m hM r hr
        rw [Nat.add_zero] at hM
        rw [pow_zero, mul_one]
        exact hM r hr
    | succ k ih =>
        intro m htop_m r hr
        have hstep : ∀ s ∈ Icc (-r_max) r_max, |G (m + 1) s| ≤ M * |s| ^ k := by
          refine ih (m + 1) fun s hs => ?_
          rw [show m + 1 + k = m + (k + 1) by omega]
          exact htop_m s hs
        exact abs_le_pow_succ_of_hasDerivAt (G m) (G (m + 1)) k hr_max hM0
          (hderiv m) (hzero m) hstep r hr
  exact hdown N 0 fun s hs => by rw [Nat.zero_add]; exact htop s hs

/-- **Uniform Sphere-Wide Boosted-Collar All-Order Jet Flatness (`0 sorry`)**:
For any smooth scalar `f ∈ C^∞(U)` with vanishing transverse jets `(D_{L₀})^m f|_H = 0` (`∀ m : ℕ`),
there exist uniform constants `C_N ≥ 0` (independent of `q ∈ unitSphere2`) such that
`|f (Ψ₀ r q)| ≤ C_N * |r| ^ N` for all `r ∈ [-r_max, r_max]` and all `q ∈ unitSphere2`. -/
theorem uniform_collar_jet_flatness_on_sphere
    {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {Γ_DL f : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {a₀ r₀ r_max : ℝ} (_ha₀ : 0 < a₀) (hr_max_nn : 0 ≤ r_max) (hr_max_lt : r_max < r₀)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hΨ₀_cont : ContinuousOn (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ unitSphere2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ unitSphere2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hjets : ∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ f x = 0) :
    ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ r ∈ Icc (-r_max) r_max, ∀ q ∈ unitSphere2,
        |f (Ψ₀ r q)| ≤ C_N * |r| ^ N := by
  have h0_ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith only [hr_max_nn, hr_max_lt], by linarith only [hr_max_nn, hr_max_lt]⟩
  have hIcc_sub : Icc (-r_max) r_max ⊆ Ioo (-r₀) r₀ := fun r hr =>
    ⟨by linarith only [hr.1, hr_max_lt], by linarith only [hr.2, hr_max_lt]⟩
  have h0_icc : (0 : ℝ) ∈ Icc (-r_max) r_max := ⟨by linarith only [hr_max_nn], hr_max_nn⟩
  have hS2_eq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by
    ext q; simp [unitSphere2]
  have hK_comp : IsCompact (Icc (-r_max) r_max ×ˢ unitSphere2) := by
    rw [hS2_eq]
    exact isCompact_Icc.prod (isCompact_sphere (0 : Vec3) 1)
  have hK_ne : (Icc (-r_max) r_max ×ˢ unitSphere2).Nonempty :=
    ⟨(0, sphereChart2 0 0), h0_icc, sphereChart2_mem_unitSphere2 (by norm_num) 0⟩
  have hF_contK : ∀ m : ℕ,
      ContinuousOn (fun p : ℝ × Vec3 => iterLieScalar4 m L₀ f (Ψ₀ p.1 p.2))
        (Icc (-r_max) r_max ×ˢ unitSphere2) := by
    intro m
    have hm_sm := contDiffOn_iterLieScalar4 hOpen hL₀_sm hf_sm m
    have hsub_dom : Icc (-r_max) r_max ×ˢ unitSphere2 ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
      Set.prod_mono hIcc_sub hS2_O
    exact hm_sm.continuousOn.comp (hΨ₀_cont.mono hsub_dom)
      fun p hp => hΨ₀_U p.1 (hIcc_sub hp.1) p.2 (hS2_O hp.2)
  have hF_deriv : ∀ m : ℕ, ∀ q ∈ unitSphere2, ∀ r ∈ Icc (-r_max) r_max,
      HasDerivAt (fun s => iterLieScalar4 m L₀ f (Ψ₀ s q))
        (Γ_DL (Ψ₀ 0 q) * iterLieScalar4 (m + 1) L₀ f (Ψ₀ r q)) r := by
    intro m q hq r hr
    have hr_ioo := hIcc_sub hr
    have hm_sm := contDiffOn_iterLieScalar4 hOpen hL₀_sm hf_sm m
    have hxU := hΨ₀_U r hr_ioo q (hS2_O hq)
    have hdiff : DifferentiableAt ℝ (iterLieScalar4 m L₀ f) (Ψ₀ r q) :=
      (hm_sm.contDiffAt (hOpen.mem_nhds hxU)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar hdiff (hΨ₀_deriv r hr_ioo q hq)
    have hlin : (∑ μ : Fin 4, (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) μ *
        pderiv4 μ (iterLieScalar4 m L₀ f) (Ψ₀ r q)) =
        Γ_DL (Ψ₀ 0 q) * iterLieScalar4 (m + 1) L₀ f (Ψ₀ r q) := by
      dsimp [iterLieScalar4]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (Γ_DL (Ψ₀ 0 q) * L₀ (Ψ₀ r q) μ) * _ = _
      ring
    rwa [hlin] at hc
  intro N
  have habs_cont : ContinuousOn (fun p : ℝ × Vec3 => |iterLieScalar4 N L₀ f (Ψ₀ p.1 p.2)|)
      (Icc (-r_max) r_max ×ˢ unitSphere2) :=
    continuous_abs.comp_continuousOn (hF_contK N)
  have hM_ex : ∃ M_N : ℝ, 0 ≤ M_N ∧
      ∀ p ∈ Icc (-r_max) r_max ×ˢ unitSphere2,
        |iterLieScalar4 N L₀ f (Ψ₀ p.1 p.2)| ≤ M_N := by
    rcases hK_comp.exists_isMaxOn hK_ne habs_cont with ⟨p_max, _, hmax⟩
    exact ⟨|iterLieScalar4 N L₀ f (Ψ₀ p_max.1 p_max.2)|, abs_nonneg _, fun p hp => hmax hp⟩
  rcases hM_ex with ⟨M_N, hM_nn, hmax⟩
  have hC_nn : 0 ≤ M_N * (2 * a₀ ^ 2) ^ N :=
    mul_nonneg hM_nn (pow_nonneg (by positivity) N)
  refine ⟨M_N * (2 * a₀ ^ 2) ^ N, hC_nn, ?_⟩
  intro r hr q hq
  have hΓ0 := hΓ_bds (Ψ₀ 0 q) (hΨ₀_U 0 h0_ioo q (hS2_O hq))
  have hΓ_nn : 0 ≤ Γ_DL (Ψ₀ 0 q) := le_trans (sq_nonneg a₀) hΓ0.1
  let G : ℕ → ℝ → ℝ := fun m s => (Γ_DL (Ψ₀ 0 q)) ^ m * iterLieScalar4 m L₀ f (Ψ₀ s q)
  have hG_deriv : ∀ m : ℕ, ∀ s ∈ Icc (-r_max) r_max, HasDerivAt (G m) (G (m + 1) s) s := by
    intro m s hs
    dsimp only [G]
    convert (hF_deriv m q hq s hs).const_mul ((Γ_DL (Ψ₀ 0 q)) ^ m) using 1
    rw [pow_succ]; ring
  have hG_zero : ∀ m : ℕ, G m 0 = 0 := by
    intro m; dsimp only [G]; rw [hjets m (Ψ₀ 0 q) (hΨ₀_H q hq), mul_zero]
  have hG_top : ∀ s ∈ Icc (-r_max) r_max, |G N s| ≤ M_N * (2 * a₀ ^ 2) ^ N := by
    intro s hs
    dsimp only [G]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hΓ_nn N)]
    calc (Γ_DL (Ψ₀ 0 q)) ^ N * |iterLieScalar4 N L₀ f (Ψ₀ s q)|
        ≤ (2 * a₀ ^ 2) ^ N * M_N :=
            mul_le_mul (pow_le_pow_left₀ hΓ_nn hΓ0.2 N) (hmax (s, q) ⟨hs, hq⟩)
              (abs_nonneg _) (pow_nonneg (by positivity) N)
      _ = M_N * (2 * a₀ ^ 2) ^ N := mul_comm _ _
  have h0 := flat_ode_chain_power_bound G hr_max_nn hG_deriv hG_zero N hC_nn hG_top r hr
  have h1 : G 0 r = f (Ψ₀ r q) := by
    change (Γ_DL (Ψ₀ 0 q)) ^ 0 * f (Ψ₀ r q) = f (Ψ₀ r q)
    rw [pow_zero, one_mul]
  rwa [h1] at h0

end TruthMines.RotatingDegenerateHawkingRigidity
