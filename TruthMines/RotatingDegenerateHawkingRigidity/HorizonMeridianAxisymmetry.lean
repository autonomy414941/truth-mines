module

public import TruthMines.RotatingDegenerateHawkingRigidity.HorizonSectionIsometry

/-!
# Step 1B-2A: Intrinsic Cylindrical Geodesic Flow, Pole-to-Pole Meridian Shooting, and Axisymmetric Sphere Decomposition

From `RotatingMeanDegenerateHorizonData4` and `exists_periodic_section_killing_flow` (`0 sorry`):
1. **3D Cylindrical Product Metric `cylMetricMat3` on `shellO_S2 = {1/2 < ‖q‖ < 3/2}`**:
   combines the dilation-invariant radial part `(q_i q_j) / ‖q‖⁴` with the `0`-homogeneous angular
   pullback `(ι ∘ radProjS2)^* g`, yielding a globally `C^∞` positive-definite `3 × 3` Riemannian
   metric on `shellO_S2` restricting identically to `γ_ι` on `T S²`, with `X_rad(q) = q` as an exact
   radial Killing field and `Φ_rad_S2 θ q = ‖q‖ • Φ_S2 θ (radProjS2 q)` as an exact `2π`-periodic
   `SO(2)` isometry group.
2. **Complete `C^∞` Restored Geodesic Flow on `Vec6` (`exists_complete_sphere_geodesic_flow`)**:
   adding the radial harmonic restoring force `-(log ‖q‖) • q` (which vanishes identically on
   `unitSphere2`) makes both `E_rad = (log ‖q‖)² + (⟨q, v⟩ / ‖q‖²)²` and
   `E_tot = (log ‖q‖)² + bilin3 (G_cyl q) v v` exact invariants, producing a global `C^∞` flow on
   `univ ×ˢ U_inv` via `exists_global_contDiffOn_ode_flow_on_open_invariant` whose trajectories from
   `T S²` stay on `unitSphere2` as exact `γ_ι`-geodesics and intertwine `Φ_S2 θ`.
3. **Meridian `m(s)`, Jacobi Circumference Radius `R_jac(s)`, North Pole `p_+`, and Global
   Axisymmetric Coverage of `unitSphere2`**:
   shoots the unit-speed meridian `m(s)` from `p_-` along `e₁`, constructs the intrinsic 2D parallel
   unit normal `J_⊥(s)`, analyzes `R_jac(s) = γ_ι(Z_3(m s), J_⊥(s))` (`R_jac(-s) = -R_jac(s)`,
   `R_jac'(0) = 1`), establishes the first positive zero `L_mer > 0` (`p_+ = m(L_mer) ≠ p_-`,
   `R_jac'(L_mer) = -1`), and proves global surjectivity `unitSphere2 = {Φ_S2 θ (m s) | s ∈ [0, L_mer], θ ∈ [0, 2π]}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Set
open scoped ContDiff NNReal Pointwise Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Open Spherical Shell `shellO_S2`, Radial Projection `radProjS2`, and 3D Cylindrical Metric `cylMetricMat3` -/

/-- Standard `rotZ3`-invariant open spherical shell `{q : Vec3 | 1 / 2 < ‖q‖ ∧ ‖q‖ < 3 / 2}` around
`unitSphere2`. -/
def shellO_S2 : Set Vec3 :=
  {q : Vec3 | (1 / 2 : ℝ) < ‖q‖ ∧ ‖q‖ < 3 / 2}

lemma isOpen_shellO_S2 : IsOpen shellO_S2 :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma unitSphere2_subset_shellO_S2 : unitSphere2 ⊆ shellO_S2 := by
  intro q hq
  have hn : ‖q‖ = 1 := hq
  exact ⟨by change (1 / 2 : ℝ) < ‖q‖; rw [hn]; norm_num,
         by change ‖q‖ < (3 / 2 : ℝ); rw [hn]; norm_num⟩

lemma norm_rotZ3 (θ : ℝ) (q : Vec3) : ‖rotZ3 θ q‖ = ‖q‖ := by
  have hsq : @inner ℝ Vec3 _ (rotZ3 θ q) (rotZ3 θ q) = @inner ℝ Vec3 _ q q := by
    rw [vec3_inner_eq_sum, vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, rotZ3, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hc := Real.cos_sq_add_sin_sq θ
    linear_combination ((q 0) ^ 2 + (q 1) ^ 2) * hc
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  have h1 : 0 ≤ ‖rotZ3 θ q‖ := norm_nonneg _
  have h2 : 0 ≤ ‖q‖ := norm_nonneg _
  nlinarith

lemma mapsTo_rotZ3_shellO_S2 (θ : ℝ) : MapsTo (rotZ3 θ) shellO_S2 shellO_S2 := by
  intro q hq
  exact ⟨by change (1 / 2 : ℝ) < ‖rotZ3 θ q‖; rw [norm_rotZ3]; exact hq.1,
         by change ‖rotZ3 θ q‖ < (3 / 2 : ℝ); rw [norm_rotZ3]; exact hq.2⟩

/-- Radial projection `π_S(q) = ‖q‖⁻¹ • q` onto `unitSphere2`. -/
def radProjS2 (q : Vec3) : Vec3 :=
  ‖q‖⁻¹ • q

lemma radProjS2_mem_unitSphere2 {q : Vec3} (hq : q ≠ 0) :
    radProjS2 q ∈ unitSphere2 := by
  change ‖‖q‖⁻¹ • q‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

lemma radProjS2_eq_self {q : Vec3} (hq : q ∈ unitSphere2) :
    radProjS2 q = q := by
  have hn : ‖q‖ = 1 := hq
  dsimp [radProjS2]
  rw [hn, inv_one, one_smul]

lemma radProjS2_smul_pos {q : Vec3} {t : ℝ} (ht : 0 < t) :
    radProjS2 (t • q) = radProjS2 q := by
  dsimp [radProjS2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, _root_.mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

lemma radProjS2_rotZ3 (θ : ℝ) (q : Vec3) :
    radProjS2 (rotZ3 θ q) = rotZ3 θ (radProjS2 q) := by
  dsimp [radProjS2]
  rw [norm_rotZ3]
  ext i
  fin_cases i <;> simp [rotZ3, mkVec3] <;> ring

lemma contDiffOn_norm_vec3 {U : Set Vec3} (hU : ∀ q ∈ U, q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => ‖q‖) U := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => @inner ℝ Vec3 _ q q) :=
    contDiff_id.inner ℝ contDiff_id
  refine (hsq.contDiffOn.sqrt fun q hq => ?_).congr fun q _ => ?_
  · rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hU q hq))
  · rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q)]

lemma contDiffOn_radProjS2 {U : Set Vec3} (hU : ∀ q ∈ U, q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 U :=
  ((contDiffOn_norm_vec3 hU).inv fun q hq => norm_ne_zero_iff.mpr (hU q hq)).smul contDiffOn_id

lemma fderiv_radProjS2 {q : Vec3} (hq : q ≠ 0) (u : Vec3) :
    fderiv ℝ radProjS2 q u = ‖q‖⁻¹ • (u - ((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 2) • q) := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let U₀ : Set Vec3 := {z : Vec3 | z ≠ 0}
  have hOpen0 : IsOpen U₀ := isOpen_compl_singleton
  have hπ_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 U₀ := contDiffOn_radProjS2 fun _ hz => hz
  let line_u : ℝ → Vec3 := fun s => q + s • u
  have hline_0 : line_u 0 = q := by simp [line_u]
  have hline_d : HasDerivAt line_u u 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    dsimp only [id_eq] at h0; rwa [zero_add, one_smul] at h0
  have hπ_hf : HasFDerivAt radProjS2 (fderiv ℝ radProjS2 q) (line_u 0) := by
    rw [hline_0]
    exact ((hπ_sm.contDiffAt (hOpen0.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => radProjS2 (line_u s)) (fderiv ℝ radProjS2 q u) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := line_u) 0 hπ_hf hline_d
  let N : ℝ → ℝ := fun s => @inner ℝ Vec3 _ (line_u s) (line_u s)
  have hN_0 : N 0 = ‖q‖ ^ 2 := by
    dsimp [N]; rw [hline_0, real_inner_self_eq_norm_sq]
  have hN_d : HasDerivAt N (2 * @inner ℝ Vec3 _ q u) 0 := by
    have hd := hline_d.inner ℝ hline_d
    rw [hline_0, real_inner_comm q u] at hd
    have htwo : @inner ℝ Vec3 _ q u + @inner ℝ Vec3 _ q u = 2 * @inner ℝ Vec3 _ q u := by ring
    rwa [htwo] at hd
  have hsqrt_0 : Real.sqrt (N 0) = ‖q‖ := by rw [hN_0, Real.sqrt_sq hnorm_pos.le]
  have hinv_d : HasDerivAt (fun s : ℝ => (Real.sqrt (N s))⁻¹)
      (-((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 3)) 0 := by
    have hs1 : HasDerivAt (fun s : ℝ => Real.sqrt (N s))
        ((1 / (2 * Real.sqrt (N 0))) * (2 * @inner ℝ Vec3 _ q u)) 0 :=
      HasDerivAt.comp (h := N) 0
        (Real.hasDerivAt_sqrt (by rw [hN_0]; exact pow_ne_zero 2 hnorm_pos.ne')) hN_d
    have hs2 := hs1.fun_inv (by rw [hsqrt_0]; exact hnorm_pos.ne')
    have hval : -(1 / (2 * Real.sqrt (N 0)) * (2 * @inner ℝ Vec3 _ q u)) /
        (Real.sqrt (N 0)) ^ 2 = -((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 3) := by
      rw [hsqrt_0]; field_simp [hnorm_pos.ne']
    rwa [hval] at hs2
  have h2_raw : HasDerivAt (fun s : ℝ => (Real.sqrt (N s))⁻¹ • line_u s)
      ((Real.sqrt (N 0))⁻¹ • u + (-((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 3)) • line_u 0) 0 :=
    hinv_d.smul hline_d
  rw [hsqrt_0, hline_0] at h2_raw
  have heq_fn : (fun s : ℝ => (Real.sqrt (N s))⁻¹ • line_u s) = fun s => radProjS2 (line_u s) := by
    ext s; dsimp [N, radProjS2]; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : HasDerivAt (fun s : ℝ => radProjS2 (line_u s))
      (‖q‖⁻¹ • (u - ((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 2) • q)) 0 := by
    rw [heq_fn] at h2_raw
    have hvec : ‖q‖⁻¹ • u + (-((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 3)) • q =
        ‖q‖⁻¹ • (u - ((@inner ℝ Vec3 _ q u) / ‖q‖ ^ 2) • q) := by
      rw [smul_sub, smul_smul]
      have hsc : -(@inner ℝ Vec3 _ q u / ‖q‖ ^ 3) = -(‖q‖⁻¹ * (@inner ℝ Vec3 _ q u / ‖q‖ ^ 2)) := by
        field_simp [hnorm_pos.ne']
      rw [hsc, neg_smul, ← sub_eq_add_neg]
    rwa [hvec] at h2_raw
  exact h1.unique h2

lemma inner_radProjS2_fderiv_radProjS2_eq_zero {q : Vec3} (hq : q ≠ 0) (u : Vec3) :
    @inner ℝ Vec3 _ (radProjS2 q) (fderiv ℝ radProjS2 q u) = 0 := by
  have hnorm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [fderiv_radProjS2 hq u]
  dsimp [radProjS2]
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm_ne]
  ring

/-- Partial derivative `∂_i h(q)` on `Vec3`. -/
def pderiv3 (i : Fin 3) (h : Vec3 → ℝ) (q : Vec3) : ℝ :=
  fderiv ℝ h q (basisVec3 i)

/-- Symmetric/general bilinear form `∑_{i, j} M_{ij} u_i w_j` on `Vec3`. -/
def bilin3 (M : Matrix (Fin 3) (Fin 3) ℝ) (u w : Vec3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * u i * w j

/-- 3D Levi-Civita Christoffel symbols `Γ^k_{ij}(q)` of a `3 × 3` metric matrix `G(q)` on `Vec3`. -/
def christoffel3 (G : Vec3 → Matrix (Fin 3) (Fin 3) ℝ) (q : Vec3) (k i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin 3, (G q)⁻¹ k r *
    (pderiv3 i (fun z => G z j r) q +
     pderiv3 j (fun z => G z i r) q -
     pderiv3 r (fun z => G z i j) q)

/-- 3D cylindrical product metric `G_cyl(q)` on `shellO_S2`:
`G_cyl(q)_{ij} = q_i q_j / ‖q‖⁴ + g(ι(π_S q))(d(ι ∘ π_S)_q e_i, d(ι ∘ π_S)_q e_j)`. -/
def cylMetricMat3 (g : Sym2Field4) (ι : Vec3 → Vec4) (q : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    (q i * q j) / ‖q‖ ^ 4 +
      bilinForm4 (g (ι (radProjS2 q)))
        (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 i))
        (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 j))

lemma vec3_eq_sum_basis (u : Vec3) : u = ∑ i : Fin 3, u i • basisVec3 i := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three, basisVec3]

lemma bilin3_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (u w : Vec3) :
    bilin3 M u w = bilin3 M w u := by
  unfold bilin3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : M j i = M i j := by
    have h := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply] using h
  rw [hij]; ring

lemma bilin3_add_left (M : Matrix (Fin 3) (Fin 3) ℝ) (u₁ u₂ w : Vec3) :
    bilin3 M (u₁ + u₂) w = bilin3 M u₁ w + bilin3 M u₂ w := by
  unfold bilin3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring

lemma bilin3_add_right (M : Matrix (Fin 3) (Fin 3) ℝ) (u w₁ w₂ : Vec3) :
    bilin3 M u (w₁ + w₂) = bilin3 M u w₁ + bilin3 M u w₂ := by
  unfold bilin3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring

lemma bilin3_smul_left (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (u w : Vec3) :
    bilin3 M (c • u) w = c * bilin3 M u w := by
  unfold bilin3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma bilin3_smul_right (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (u w : Vec3) :
    bilin3 M u (c • w) = c * bilin3 M u w := by
  unfold bilin3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma bilin3_cylMetricMat3_eq
    {g : Sym2Field4} {ι : Vec3 → Vec4} (hι : ContDiff ℝ (⊤ : ℕ∞) ι)
    {q : Vec3} (hq : q ≠ 0) (u w : Vec3) :
    bilin3 (cylMetricMat3 g ι q) u w =
      ((@inner ℝ Vec3 _ q u) * (@inner ℝ Vec3 _ q w)) / ‖q‖ ^ 4 +
        bilinForm4 (g (ι (radProjS2 q)))
          (fderiv ℝ (ι ∘ radProjS2) q u)
          (fderiv ℝ (ι ∘ radProjS2) q w) := by
  have hdf : ∀ v : Vec3,
      fderiv ℝ (ι ∘ radProjS2) q v =
        ∑ i : Fin 3, v i • fderiv ℝ (ι ∘ radProjS2) q (basisVec3 i) := by
    intro v
    conv_lhs => rw [vec3_eq_sum_basis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have _ := hι
  have _ := hq
  rw [hdf u, hdf w, bilinForm4_sum_left]
  unfold bilin3 cylMetricMat3
  rw [vec3_inner_eq_sum q u, vec3_inner_eq_sum q w]
  simp only [Fin.sum_univ_three, bilinForm4_add_right, bilinForm4_smul_left,
    bilinForm4_smul_right]
  ring

lemma cylMetricMat3_isSymm
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ≠ 0) :
    (cylMetricMat3 g ι q).IsSymm := by
  ext i j
  have hLor := hData.vacuum.lorentzian (ι (radProjS2 q))
    (hData.section_mapsTo_domain (radProjS2_mem_unitSphere2 hq))
  change cylMetricMat3 g ι q j i = cylMetricMat3 g ι q i j
  unfold cylMetricMat3
  rw [mul_comm (q j) (q i), bilinForm4_symm hLor.isSymm]

lemma bilin3_cylMetricMat3_self_right
    {g : Sym2Field4} {ι : Vec3 → Vec4} (hι : ContDiff ℝ (⊤ : ℕ∞) ι)
    {q : Vec3} (hq : q ≠ 0) (u : Vec3) :
    bilin3 (cylMetricMat3 g ι q) q u = (@inner ℝ Vec3 _ q u) / ‖q‖ ^ 2 := by
  have hnorm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [bilin3_cylMetricMat3_eq hι hq q u]
  have hd_rad : fderiv ℝ radProjS2 q q = 0 := by
    rw [fderiv_radProjS2 hq q, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero 2 hnorm_ne), one_smul, sub_self, smul_zero]
  have hd_π : DifferentiableAt ℝ radProjS2 q :=
    ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hq)).differentiableAt (by simp)
  have hd_ι : DifferentiableAt ℝ ι (radProjS2 q) :=
    hι.differentiable (by simp) (radProjS2 q)
  have hdf_q : fderiv ℝ (ι ∘ radProjS2) q q = 0 := by
    rw [fderiv_comp q hd_ι hd_π, ContinuousLinearMap.comp_apply, hd_rad, map_zero]
  rw [hdf_q]
  have hb0 : bilinForm4 (g (ι (radProjS2 q))) 0 (fderiv ℝ (ι ∘ radProjS2) q u) = 0 := by
    unfold bilinForm4; simp
  rw [hb0, add_zero, real_inner_self_eq_norm_sq]
  field_simp [hnorm_ne]

lemma bilin3_cylMetricMat3_eq_section_on_unitSphere2
    {g : Sym2Field4} {ι : Vec3 → Vec4} (hι : ContDiff ℝ (⊤ : ℕ∞) ι)
    {q u w : Vec3} (hq : q ∈ unitSphere2)
    (hqu : @inner ℝ Vec3 _ q u = 0) (hqw : @inner ℝ Vec3 _ q w = 0) :
    bilin3 (cylMetricMat3 g ι q) u w =
      bilinForm4 (g (ι q)) (fderiv ℝ ι q u) (fderiv ℝ ι q w) := by
  have hn : ‖q‖ = 1 := hq
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
  rw [bilin3_cylMetricMat3_eq hι hq_ne u w, hqu, hqw, zero_mul, zero_div, zero_add,
    radProjS2_eq_self hq]
  have hd_π : DifferentiableAt ℝ radProjS2 q :=
    ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hq_ne)).differentiableAt (by simp)
  have hd_ι : DifferentiableAt ℝ ι (radProjS2 q) :=
    hι.differentiable (by simp) (radProjS2 q)
  have hdf_u : fderiv ℝ (ι ∘ radProjS2) q u = fderiv ℝ ι q u := by
    rw [fderiv_comp q hd_ι hd_π, ContinuousLinearMap.comp_apply,
      radProjS2_eq_self hq, fderiv_radProjS2 hq_ne u, hn, hqu]; simp
  have hdf_w : fderiv ℝ (ι ∘ radProjS2) q w = fderiv ℝ ι q w := by
    rw [fderiv_comp q hd_ι hd_π, ContinuousLinearMap.comp_apply,
      radProjS2_eq_self hq, fderiv_radProjS2 hq_ne w, hn, hqw]; simp
  rw [hdf_u, hdf_w]

lemma bilin3_cylMetricMat3_pos
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q u : Vec3} (hq : q ≠ 0) (hu : u ≠ 0) :
    0 < bilin3 (cylMetricMat3 g ι q) u u := by
  have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [bilin3_cylMetricMat3_eq hData.smooth_section hq u u]
  have hd_π : DifferentiableAt ℝ radProjS2 q :=
    ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hq)).differentiableAt (by simp)
  have hd_ι : DifferentiableAt ℝ ι (radProjS2 q) :=
    hData.smooth_section.differentiable (by simp) (radProjS2 q)
  have hdf_u : fderiv ℝ (ι ∘ radProjS2) q u =
      fderiv ℝ ι (radProjS2 q) (fderiv ℝ radProjS2 q u) := by
    rw [fderiv_comp q hd_ι hd_π]; rfl
  rw [hdf_u]
  have htan : @inner ℝ Vec3 _ (radProjS2 q) (fderiv ℝ radProjS2 q u) = 0 :=
    inner_radProjS2_fderiv_radProjS2_eq_zero hq u
  have hq_S2 : radProjS2 q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hq
  by_cases hdf0 : fderiv ℝ radProjS2 q u = 0
  · have hrad_pos : 0 < ((@inner ℝ Vec3 _ q u) * (@inner ℝ Vec3 _ q u)) / ‖q‖ ^ 4 := by
      have hqu_ne : @inner ℝ Vec3 _ q u ≠ 0 := by
        intro h0
        rw [fderiv_radProjS2 hq u, h0, zero_div, zero_smul, sub_zero] at hdf0
        exact hu ((smul_eq_zero.mp hdf0).resolve_left (inv_ne_zero hnorm_pos.ne'))
      have hsq_pos : 0 < (@inner ℝ Vec3 _ q u) * (@inner ℝ Vec3 _ q u) :=
        mul_self_pos.mpr hqu_ne
      exact div_pos hsq_pos (pow_pos hnorm_pos 4)
    rw [hdf0, map_zero]
    have hb0 : bilinForm4 (g (ι (radProjS2 q))) 0 0 = 0 := by unfold bilinForm4; simp
    rw [hb0, add_zero]
    exact hrad_pos
  · have hang_pos : 0 < quadForm4 (g (ι (radProjS2 q)))
        (fderiv ℝ ι (radProjS2 q) (fderiv ℝ radProjS2 q u)) :=
      hData.section_spacelike (radProjS2 q) hq_S2 _ htan hdf0
    have hrad_nn : 0 ≤ ((@inner ℝ Vec3 _ q u) * (@inner ℝ Vec3 _ q u)) / ‖q‖ ^ 4 :=
      div_nonneg (mul_self_nonneg _) (pow_nonneg hnorm_pos.le 4)
    change 0 < _ + quadForm4 (g (ι (radProjS2 q))) _
    linarith

lemma cylMetricMat3_det_ne_zero
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ≠ 0) :
    (cylMetricMat3 g ι q).det ≠ 0 := by
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hc_ne, hmul0⟩
  let u : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm c
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hc_ne
    ext i; exact congr_arg (fun v : Vec3 => v i) h0
  have hpos := bilin3_cylMetricMat3_pos hData hq hu_ne
  have hzero : bilin3 (cylMetricMat3 g ι q) u u = 0 := by
    unfold bilin3
    have hsum : ∀ i : Fin 3, ∑ j : Fin 3, cylMetricMat3 g ι q i j * u j = 0 :=
      fun i => congr_fun hmul0 i
    calc ∑ i : Fin 3, ∑ j : Fin 3, cylMetricMat3 g ι q i j * u i * u j
        = ∑ i : Fin 3, u i * (∑ j : Fin 3, cylMetricMat3 g ι q i j * u j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hsum]
  linarith

lemma contDiffOn_cylMetricMat3_entry
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => cylMetricMat3 g ι q i j) shellO_S2 := by
  have hnz : ∀ q ∈ shellO_S2, q ≠ 0 := by
    intro q hq h0; have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1
  have hπ_sm : ContDiffOn ℝ (⊤ : ℕ∞) radProjS2 shellO_S2 := contDiffOn_radProjS2 hnz
  have hιπ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ι ∘ radProjS2) shellO_S2 :=
    hData.smooth_section.comp_contDiffOn hπ_sm
  have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (ι ∘ radProjS2)) shellO_S2 :=
    hιπ_sm.fderiv_of_isOpen isOpen_shellO_S2 (by simp)
  have hVi : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ (ι ∘ radProjS2) q (basisVec3 i)) shellO_S2 :=
    hdf_sm.clm_apply contDiffOn_const
  have hVj : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => fderiv ℝ (ι ∘ radProjS2) q (basisVec3 j)) shellO_S2 :=
    hdf_sm.clm_apply contDiffOn_const
  have hιπ_maps : MapsTo (fun q : Vec3 => ι (radProjS2 q)) shellO_S2 Ω :=
    fun q hq => hData.section_mapsTo_domain (radProjS2_mem_unitSphere2 (hnz q hq))
  have hnorm4_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => ‖q‖ ^ 4) := by
    have hfn : (fun q : Vec3 => ‖q‖ ^ 4) = fun q : Vec3 => (@inner ℝ Vec3 _ q q) ^ 2 := by
      ext q; rw [real_inner_self_eq_norm_sq]; ring
    rw [hfn]; exact (contDiff_id.inner ℝ contDiff_id).pow 2
  have hqi : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hqj : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hrad : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (q i * q j) / ‖q‖ ^ 4) shellO_S2 :=
    (hqi.mul hqj).contDiffOn.div hnorm4_sm.contDiffOn
      (fun q hq => pow_ne_zero 4 (norm_ne_zero_iff.mpr (hnz q hq)))
  have hang : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 =>
        bilinForm4 (g (ι (radProjS2 q)))
          (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 i))
          (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 j))) shellO_S2 := by
    unfold bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hData.vacuum.smooth μ ν).comp hιπ_sm hιπ_maps).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hVi)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hVj)
  exact hrad.add hang

lemma contDiffOn_christoffel3_cylMetricMat3
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (k i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => christoffel3 (cylMetricMat3 g ι) q k i j) shellO_S2 := by
  have hnz : ∀ q ∈ shellO_S2, q ≠ 0 := by
    intro q hq h0; have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1
  have he := contDiffOn_cylMetricMat3_entry hData
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (cylMetricMat3 g ι q).det) shellO_S2 := by
    have hfn : (fun q : Vec3 => (cylMetricMat3 g ι q).det) = fun q =>
        cylMetricMat3 g ι q 0 0 * cylMetricMat3 g ι q 1 1 * cylMetricMat3 g ι q 2 2 -
        cylMetricMat3 g ι q 0 0 * cylMetricMat3 g ι q 1 2 * cylMetricMat3 g ι q 2 1 -
        cylMetricMat3 g ι q 0 1 * cylMetricMat3 g ι q 1 0 * cylMetricMat3 g ι q 2 2 +
        cylMetricMat3 g ι q 0 1 * cylMetricMat3 g ι q 1 2 * cylMetricMat3 g ι q 2 0 +
        cylMetricMat3 g ι q 0 2 * cylMetricMat3 g ι q 1 0 * cylMetricMat3 g ι q 2 1 -
        cylMetricMat3 g ι q 0 2 * cylMetricMat3 g ι q 1 1 * cylMetricMat3 g ι q 2 0 := by
      ext q; exact Matrix.det_fin_three (cylMetricMat3 g ι q)
    rw [hfn]
    exact ((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub
      (((he 0 0).mul (he 1 2)).mul (he 2 1))).sub
      (((he 0 1).mul (he 1 0)).mul (he 2 2)) |>.add
      (((he 0 1).mul (he 1 2)).mul (he 2 0)) |>.add
      (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
      (((he 0 2).mul (he 1 1)).mul (he 2 0)))
  have hinv_sm : ∀ a b : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (cylMetricMat3 g ι q)⁻¹ a b) shellO_S2 := by
    intro a b
    have hadj : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => (cylMetricMat3 g ι q).adjugate a b) shellO_S2 := by
      fin_cases a <;> fin_cases b
      · refine (((he 1 1).mul (he 2 2)).sub ((he 1 2).mul (he 2 1))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 1).mul (he 2 2)).neg.add ((he 0 2).mul (he 2 1))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 1).mul (he 1 2)).sub ((he 0 2).mul (he 1 1))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 1 0).mul (he 2 2)).neg.add ((he 1 2).mul (he 2 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 0).mul (he 2 2)).sub ((he 0 2).mul (he 2 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 0).mul (he 1 2)).neg.add ((he 0 2).mul (he 1 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 1 0).mul (he 2 1)).sub ((he 1 1).mul (he 2 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 0).mul (he 2 1)).neg.add ((he 0 1).mul (he 2 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
      · refine (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr fun q _ => by
          rw [Matrix.adjugate_fin_three]; rfl
    refine (hadj.div hdet_sm fun q hq => cylMetricMat3_det_ne_zero hData (hnz q hq)).congr
      fun q _ => ?_
    change (cylMetricMat3 g ι q)⁻¹ a b =
      (cylMetricMat3 g ι q).adjugate a b / (cylMetricMat3 g ι q).det
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
  have hp_sm : ∀ m a b : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => pderiv3 m (fun z => cylMetricMat3 g ι z a b) q)
        shellO_S2 :=
    fun _ a b => ((he a b).fderiv_of_isOpen isOpen_shellO_S2 (by simp)).clm_apply contDiffOn_const
  unfold christoffel3
  exact contDiffOn_const.mul (ContDiffOn.sum fun r _ =>
    (hinv_sm k r).mul (((hp_sm i j r).add (hp_sm j i r)).sub (hp_sm r i j)))


/-! ### Part 2: Radial Killing Symmetry, Conserved Lyapunov Invariants, and Complete `C^∞` Sphere Geodesic Flow -/

lemma hasDerivAt_vec3_coord {γ : ℝ → Vec3} {v : Vec3} {s : ℝ}
    (h : HasDerivAt γ v s) (i : Fin 3) :
    HasDerivAt (fun t => γ t i) (v i) s :=
  HasFDerivAt.comp_hasDerivAt (f := γ) s (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt h

lemma cylMetricMat3_smul_pos
    {g : Sym2Field4} {ι : Vec3 → Vec4} (hι : ContDiff ℝ (⊤ : ℕ∞) ι)
    {q : Vec3} (hq : q ≠ 0) {c : ℝ} (hc : 0 < c) (i j : Fin 3) :
    c ^ 2 * cylMetricMat3 g ι (c • q) i j = cylMetricMat3 g ι q i j := by
  have hnorm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hcq_ne : c • q ≠ 0 := smul_ne_zero hc.ne' hq
  have hd_scale : ∀ k : Fin 3,
      c • fderiv ℝ (ι ∘ radProjS2) (c • q) (basisVec3 k) =
        fderiv ℝ (ι ∘ radProjS2) q (basisVec3 k) := by
    intro k
    have hev : ((ι ∘ radProjS2) ∘ fun z : Vec3 => c • z) =ᶠ[𝓝 q] (ι ∘ radProjS2) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hq] with z _
      dsimp only [Function.comp_apply]
      rw [radProjS2_smul_pos hc]
    have hd_π : DifferentiableAt ℝ radProjS2 (c • q) :=
      ((contDiffOn_radProjS2 (U := {z : Vec3 | z ≠ 0}) (fun _ hz => hz)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hcq_ne)).differentiableAt (by simp)
    have hd_ι : DifferentiableAt ℝ ι (radProjS2 (c • q)) :=
      hι.differentiable (by simp) _
    have hd_sm : HasFDerivAt (fun z : Vec3 => c • z) (c • ContinuousLinearMap.id ℝ Vec3) q :=
      (c • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
    have h1 := congr_arg (fun L : Vec3 →L[ℝ] Vec4 => L (basisVec3 k)) (hev.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_comp q (hd_ι.comp (c • q) hd_π) hd_sm.differentiableAt, hd_sm.fderiv] at h1
    simpa [ContinuousLinearMap.comp_apply] using h1
  unfold cylMetricMat3
  rw [mul_add, radProjS2_smul_pos hc, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hrad : c ^ 2 * ((c • q) i * (c • q) j / (c * ‖q‖) ^ 4) = q i * q j / ‖q‖ ^ 4 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hc.ne', hnorm_ne]
  have hang :
      c ^ 2 * bilinForm4 (g (ι (radProjS2 q)))
        (fderiv ℝ (ι ∘ radProjS2) (c • q) (basisVec3 i))
        (fderiv ℝ (ι ∘ radProjS2) (c • q) (basisVec3 j)) =
      bilinForm4 (g (ι (radProjS2 q)))
        (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 i))
        (fderiv ℝ (ι ∘ radProjS2) q (basisVec3 j)) := by
    rw [← hd_scale i, ← hd_scale j, bilinForm4_smul_left, bilinForm4_smul_right]
    ring
  rw [hrad, hang]

lemma fderiv_real_apply_eq_sum_pderiv3 {f : Vec3 → ℝ} {q : Vec3}
    (hf : DifferentiableAt ℝ f q) (v : Vec3) :
    fderiv ℝ f q v = ∑ σ : Fin 3, v σ * pderiv3 σ f q := by
  have _ := hf
  conv_lhs => rw [vec3_eq_sum_basis v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

lemma cylMetricMat3_radial_killing
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ shellO_S2) (i j : Fin 3) :
    (∑ σ : Fin 3, q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) +
      2 * cylMetricMat3 g ι q i j = 0 := by
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1
  let γ : ℝ → Vec3 := fun s => Real.exp s • q
  have hγ_0 : γ 0 = q := by dsimp [γ]; simp
  have hγ_d : HasDerivAt γ q 0 := by
    have hd := (Real.hasDerivAt_exp 0).smul_const q
    rwa [Real.exp_zero, one_smul] at hd
  have hg_hf : HasFDerivAt (fun z => cylMetricMat3 g ι z i j)
      (fderiv ℝ (fun z => cylMetricMat3 g ι z i j) q) (γ 0) := by
    rw [hγ_0]
    exact (((contDiffOn_cylMetricMat3_entry hData i j).contDiffAt
      (isOpen_shellO_S2.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hgγ_d : HasDerivAt (fun s : ℝ => cylMetricMat3 g ι (γ s) i j)
      (∑ σ : Fin 3, q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) 0 := by
    have hc := HasFDerivAt.comp_hasDerivAt (f := γ) 0 hg_hf hγ_d
    rwa [fderiv_real_apply_eq_sum_pderiv3 (by rw [← hγ_0]; exact hg_hf.differentiableAt) q] at hc
  have hexp2_d : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) 2 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 0 := by
      have hd := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      dsimp only [id_eq] at hd; rwa [mul_one] at hd
    have hc := HasDerivAt.comp (h := fun s => (2 : ℝ) * s) 0 (Real.hasDerivAt_exp (2 * 0)) hlin
    rwa [mul_zero, Real.exp_zero, one_mul] at hc
  have hprod_d := hexp2_d.fun_mul hgγ_d
  rw [mul_zero, Real.exp_zero, hγ_0, one_mul] at hprod_d
  have hfn :
      (fun s : ℝ => Real.exp (2 * s) * cylMetricMat3 g ι (γ s) i j) =
        fun _ : ℝ => cylMetricMat3 g ι q i j := by
    ext s
    have hsq : Real.exp (2 * s) = (Real.exp s) ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.rpow_two]
    rw [hsq]
    exact cylMetricMat3_smul_pos hData.smooth_section hq_ne (Real.exp_pos s) i j
  rw [hfn] at hprod_d
  have hun := hprod_d.unique (hasDerivAt_const 0 (cylMetricMat3 g ι q i j))
  linarith

lemma sum_mul_christoffel3_eq
    {G : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {q : Vec3}
    (hSymm : (G q).IsSymm) (hdet : (G q).det ≠ 0) (a i j : Fin 3) :
    ∑ k : Fin 3, G q a k * christoffel3 G q k i j =
      (1 / 2 : ℝ) *
        (pderiv3 i (fun z => G z j a) q +
         pderiv3 j (fun z => G z i a) q -
         pderiv3 a (fun z => G z i j) q) := by
  have _ := hSymm
  have hGGinv : ∀ r : Fin 3, ∑ k : Fin 3, G q a k * (G q)⁻¹ k r = if a = r then 1 else 0 := by
    intro r
    have hm := congr_fun (congr_fun (Matrix.mul_nonsing_inv (G q) (isUnit_iff_ne_zero.mpr hdet)) a) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  calc ∑ k : Fin 3, G q a k * christoffel3 G q k i j
      = (1 / 2 : ℝ) * ∑ r : Fin 3, (∑ k : Fin 3, G q a k * (G q)⁻¹ k r) *
          (pderiv3 i (fun z => G z j r) q + pderiv3 j (fun z => G z i r) q -
            pderiv3 r (fun z => G z i j) q) := by
        unfold christoffel3
        simp only [Fin.sum_univ_three]
        ring
    _ = (1 / 2 : ℝ) *
          (pderiv3 i (fun z => G z j a) q +
           pderiv3 j (fun z => G z i a) q -
           pderiv3 a (fun z => G z i j) q) := by
        simp_rw [hGGinv]
        fin_cases a <;> simp

/-- Restored 3D geodesic acceleration `-Γ^k_{ij}(q) v^i v^j - (log ‖q‖) q^k`, agreeing identically
with `-Γ^k_{ij}(q) v^i v^j` on `unitSphere2` (`‖q‖ = 1`). -/
def cylRestoredAccel3 (g : Sym2Field4) (ι : Vec3 → Vec4) (q v : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k =>
    -(∑ i : Fin 3, ∑ j : Fin 3, christoffel3 (cylMetricMat3 g ι) q k i j * v i * v j) -
      Real.log ‖q‖ * q k

lemma hasDerivAt_cylRestored_invariants
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q v : ℝ → Vec3} {s : ℝ}
    (hqs : q s ∈ shellO_S2)
    (hq_d : HasDerivAt q (v s) s)
    (hv_d : HasDerivAt v (cylRestoredAccel3 g ι (q s) (v s)) s) :
    HasDerivAt (fun t => Real.log ‖q t‖) ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) s ∧
    HasDerivAt
      (fun t => (Real.log ‖q t‖) ^ 2 + ((@inner ℝ Vec3 _ (q t) (v t)) / ‖q t‖ ^ 2) ^ 2) 0 s ∧
    HasDerivAt
      (fun t => (Real.log ‖q t‖) ^ 2 + bilin3 (cylMetricMat3 g ι (q t)) (v t) (v t)) 0 s := by
  have hq_ne : q s ≠ 0 := by
    intro h0; have h1 : (1 / 2 : ℝ) < ‖q s‖ := hqs.1; rw [h0, norm_zero] at h1; norm_num at h1
  have hnorm_pos : 0 < ‖q s‖ := norm_pos_iff.mpr hq_ne
  -- 1. Derivative of log ‖q t‖ = (1/2) log ⟨q t, q t⟩
  have hN_d : HasDerivAt (fun t => @inner ℝ Vec3 _ (q t) (q t))
      (2 * @inner ℝ Vec3 _ (q s) (v s)) s := by
    have hd := hq_d.inner ℝ hq_d
    rw [real_inner_comm (q s) (v s)] at hd
    have h2 : @inner ℝ Vec3 _ (q s) (v s) + @inner ℝ Vec3 _ (q s) (v s) =
        2 * @inner ℝ Vec3 _ (q s) (v s) := by ring
    rwa [h2] at hd
  have hlog_d : HasDerivAt (fun t => Real.log ‖q t‖)
      ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) s := by
    have hN_pos : @inner ℝ Vec3 _ (q s) (q s) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hnorm_pos.ne'
    have hl := ((Real.hasDerivAt_log hN_pos).comp s hN_d).const_mul (1 / 2 : ℝ)
    dsimp only [Function.comp_def] at hl
    have hval : (1 / 2 : ℝ) * ((@inner ℝ Vec3 _ (q s) (q s))⁻¹ * (2 * @inner ℝ Vec3 _ (q s) (v s))) =
        (@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
    rw [hval] at hl
    have hev : (fun t => Real.log ‖q t‖) =ᶠ[𝓝 s]
        fun t => (1 / 2 : ℝ) * Real.log (@inner ℝ Vec3 _ (q t) (q t)) := by
      filter_upwards [hq_d.continuousAt.preimage_mem_nhds
        (isOpen_shellO_S2.mem_nhds hqs)] with t ht
      have hnt : 0 < ‖q t‖ := by linarith [ht.1]
      rw [real_inner_self_eq_norm_sq, Real.log_pow]; push_cast; ring
    exact hl.congr_of_eventuallyEq hev
  -- 2. Derivative of G_cyl (q t) i j
  have hG_d : ∀ i j : Fin 3,
      HasDerivAt (fun t => cylMetricMat3 g ι (q t) i j)
        (∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) s := by
    intro i j
    have hdf : DifferentiableAt ℝ (fun z => cylMetricMat3 g ι z i j) (q s) :=
      (((contDiffOn_cylMetricMat3_entry hData i j).contDiffAt
        (isOpen_shellO_S2.mem_nhds hqs)).differentiableAt (by simp))
    have hc := HasFDerivAt.comp_hasDerivAt (f := q) s hdf.hasFDerivAt hq_d
    rwa [fderiv_real_apply_eq_sum_pderiv3 hdf (v s)] at hc
  have hSymm : (cylMetricMat3 g ι (q s)).IsSymm := cylMetricMat3_isSymm hData hq_ne
  have hdet : (cylMetricMat3 g ι (q s)).det ≠ 0 := cylMetricMat3_det_ne_zero hData hq_ne
  have hG_sym_ent : ∀ i j : Fin 3, cylMetricMat3 g ι (q s) j i = cylMetricMat3 g ι (q s) i j := by
    intro i j
    have h := congr_fun (congr_fun hSymm i) j
    simpa [Matrix.transpose_apply] using h
  -- 3. Derivative of bilin3 (G_cyl (q t)) (q t) (v t) = ⟨q t, v t⟩ / ‖q t‖²
  have hrad_vel_d :
      HasDerivAt (fun t => (@inner ℝ Vec3 _ (q t) (v t)) / ‖q t‖ ^ 2)
        (-Real.log ‖q s‖) s := by
    have hs_bilin := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
      (A := fun (i : Fin 3) (t : ℝ) =>
        ∑ j : Fin 3, cylMetricMat3 g ι (q t) i j * q t i * v t j)
      fun i _ => by
        have hs2 := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
          (A := fun (j : Fin 3) (t : ℝ) =>
            cylMetricMat3 g ι (q t) i j * q t i * v t j)
          fun j _ => by
            have hm := ((hG_d i j).mul (hasDerivAt_vec3_coord hq_d i)).mul
              (hasDerivAt_vec3_coord hv_d j)
            dsimp only [Pi.mul_apply] at hm
            exact hm
        simpa [Finset.sum_fn] using hs2
    have hsum_fn :
        (∑ i : Fin 3, fun t : ℝ => ∑ j : Fin 3, cylMetricMat3 g ι (q t) i j * q t i * v t j) =
          fun t : ℝ => bilin3 (cylMetricMat3 g ι (q t)) (q t) (v t) := by
      ext t; simp [bilin3, Finset.sum_apply]
    rw [hsum_fn] at hs_bilin
    have hval_rad :
        (∑ i : Fin 3, ∑ j : Fin 3,
          (((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * q s i +
            cylMetricMat3 g ι (q s) i j * v s i) * v s j +
           cylMetricMat3 g ι (q s) i j * q s i * (cylRestoredAccel3 g ι (q s) (v s)) j)) =
        -Real.log ‖q s‖ := by
      have hacc_sum :
          (∑ i : Fin 3, ∑ j : Fin 3,
            cylMetricMat3 g ι (q s) i j * q s i * (cylRestoredAccel3 g ι (q s) (v s)) j) =
          -(∑ a : Fin 3, q s a *
              ∑ m : Fin 3, ∑ n : Fin 3,
                (∑ j : Fin 3, cylMetricMat3 g ι (q s) a j *
                  christoffel3 (cylMetricMat3 g ι) (q s) j m n) * v s m * v s n) -
            Real.log ‖q s‖ * bilin3 (cylMetricMat3 g ι (q s)) (q s) (q s) := by
        unfold cylRestoredAccel3 bilin3
        simp only [WithLp.equiv_symm_apply, Fin.sum_univ_three]
        ring
      have hbilin_qq : bilin3 (cylMetricMat3 g ι (q s)) (q s) (q s) = 1 := by
        rw [bilin3_cylMetricMat3_self_right hData.smooth_section hq_ne (q s),
          real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 hnorm_pos.ne')]
      have hkill := cylMetricMat3_radial_killing hData hqs
      have hp_sym : ∀ σ a b : Fin 3,
          pderiv3 σ (fun z => cylMetricMat3 g ι z b a) (q s) =
            pderiv3 σ (fun z => cylMetricMat3 g ι z a b) (q s) := by
        intro σ a b
        have hev : (fun z => cylMetricMat3 g ι z b a) =ᶠ[𝓝 (q s)]
            fun z => cylMetricMat3 g ι z a b := by
          filter_upwards [isOpen_shellO_S2.mem_nhds hqs] with z hz
          have hnz : z ≠ 0 := by
            intro h0; have h1 : (1 / 2 : ℝ) < ‖z‖ := hz.1; rw [h0, norm_zero] at h1; norm_num at h1
          have hs' := congr_fun (congr_fun (cylMetricMat3_isSymm hData hnz) a) b
          simpa [Matrix.transpose_apply] using hs'
        dsimp [pderiv3]
        rw [hev.fderiv_eq]
      have hmain :
          (∑ i : Fin 3, ∑ j : Fin 3,
            ((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * q s i +
              cylMetricMat3 g ι (q s) i j * v s i) * v s j) -
          (∑ a : Fin 3, q s a *
            ∑ m : Fin 3, ∑ n : Fin 3,
              (∑ j : Fin 3, cylMetricMat3 g ι (q s) a j *
                christoffel3 (cylMetricMat3 g ι) (q s) j m n) * v s m * v s n) =
          (1 / 2 : ℝ) * ∑ m : Fin 3, ∑ n : Fin 3, v s m * v s n *
            ((∑ a : Fin 3, q s a * pderiv3 a (fun z => cylMetricMat3 g ι z m n) (q s)) +
              2 * cylMetricMat3 g ι (q s) m n) := by
        simp_rw [sum_mul_christoffel3_eq hSymm hdet]
        simp only [Fin.sum_univ_three, hp_sym 0 1 0, hp_sym 0 2 0, hp_sym 0 2 1,
          hp_sym 1 1 0, hp_sym 1 2 0, hp_sym 1 2 1,
          hp_sym 2 1 0, hp_sym 2 2 0, hp_sym 2 2 1,
          hG_sym_ent 1 0, hG_sym_ent 2 0, hG_sym_ent 2 1]
        ring
      have hkill0 :
          (1 / 2 : ℝ) * ∑ m : Fin 3, ∑ n : Fin 3, v s m * v s n *
            ((∑ a : Fin 3, q s a * pderiv3 a (fun z => cylMetricMat3 g ι z m n) (q s)) +
              2 * cylMetricMat3 g ι (q s) m n) = 0 := by
        simp_rw [hkill, mul_zero]; simp
      calc (∑ i : Fin 3, ∑ j : Fin 3,
              (((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * q s i +
                cylMetricMat3 g ι (q s) i j * v s i) * v s j +
               cylMetricMat3 g ι (q s) i j * q s i * (cylRestoredAccel3 g ι (q s) (v s)) j))
          = (∑ i : Fin 3, ∑ j : Fin 3,
              ((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * q s i +
                cylMetricMat3 g ι (q s) i j * v s i) * v s j) +
            (∑ i : Fin 3, ∑ j : Fin 3,
              cylMetricMat3 g ι (q s) i j * q s i * (cylRestoredAccel3 g ι (q s) (v s)) j) := by
              simp only [Finset.sum_add_distrib]
        _ = -Real.log ‖q s‖ := by
              rw [hacc_sum, hbilin_qq]; linarith [hmain, hkill0]
    rw [hval_rad] at hs_bilin
    have hev : (fun t => (@inner ℝ Vec3 _ (q t) (v t)) / ‖q t‖ ^ 2) =ᶠ[𝓝 s]
        fun t => bilin3 (cylMetricMat3 g ι (q t)) (q t) (v t) := by
      filter_upwards [hq_d.continuousAt.preimage_mem_nhds
        (isOpen_shellO_S2.mem_nhds hqs)] with t ht
      have hnt : q t ≠ 0 := by
        intro h0; have h1 : (1 / 2 : ℝ) < ‖q t‖ := ht.1; rw [h0, norm_zero] at h1; norm_num at h1
      exact (bilin3_cylMetricMat3_self_right hData.smooth_section hnt (v t)).symm
    exact hs_bilin.congr_of_eventuallyEq hev
  -- 4. Derivative of bilin3 (G_cyl (q t)) (v t) (v t)
  have hkin_d :
      HasDerivAt (fun t => bilin3 (cylMetricMat3 g ι (q t)) (v t) (v t))
        (-2 * Real.log ‖q s‖ * ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2)) s := by
    have hs_kin := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
      (A := fun (i : Fin 3) (t : ℝ) =>
        ∑ j : Fin 3, cylMetricMat3 g ι (q t) i j * v t i * v t j)
      fun i _ => by
        have hs2 := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
          (A := fun (j : Fin 3) (t : ℝ) =>
            cylMetricMat3 g ι (q t) i j * v t i * v t j)
          fun j _ => by
            have hm := ((hG_d i j).mul (hasDerivAt_vec3_coord hv_d i)).mul
              (hasDerivAt_vec3_coord hv_d j)
            dsimp only [Pi.mul_apply] at hm
            exact hm
        simpa [Finset.sum_fn] using hs2
    have hsum_fn :
        (∑ i : Fin 3, fun t : ℝ => ∑ j : Fin 3, cylMetricMat3 g ι (q t) i j * v t i * v t j) =
          fun t : ℝ => bilin3 (cylMetricMat3 g ι (q t)) (v t) (v t) := by
      ext t; simp [bilin3, Finset.sum_apply]
    rw [hsum_fn] at hs_kin
    have hval_kin :
        (∑ i : Fin 3, ∑ j : Fin 3,
          (((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * v s i +
            cylMetricMat3 g ι (q s) i j * (cylRestoredAccel3 g ι (q s) (v s)) i) * v s j +
           cylMetricMat3 g ι (q s) i j * v s i * (cylRestoredAccel3 g ι (q s) (v s)) j)) =
        -2 * Real.log ‖q s‖ * ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) := by
      have hp_sym : ∀ σ a b : Fin 3,
          pderiv3 σ (fun z => cylMetricMat3 g ι z b a) (q s) =
            pderiv3 σ (fun z => cylMetricMat3 g ι z a b) (q s) := by
        intro σ a b
        have hev : (fun z => cylMetricMat3 g ι z b a) =ᶠ[𝓝 (q s)]
            fun z => cylMetricMat3 g ι z a b := by
          filter_upwards [isOpen_shellO_S2.mem_nhds hqs] with z hz
          have hnz : z ≠ 0 := by
            intro h0; have h1 : (1 / 2 : ℝ) < ‖z‖ := hz.1; rw [h0, norm_zero] at h1; norm_num at h1
          have hs' := congr_fun (congr_fun (cylMetricMat3_isSymm hData hnz) a) b
          simpa [Matrix.transpose_apply] using hs'
        dsimp [pderiv3]
        rw [hev.fderiv_eq]
      have hexp :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (((∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) * v s i +
              cylMetricMat3 g ι (q s) i j * (cylRestoredAccel3 g ι (q s) (v s)) i) * v s j +
             cylMetricMat3 g ι (q s) i j * v s i * (cylRestoredAccel3 g ι (q s) (v s)) j)) =
          (∑ i : Fin 3, ∑ j : Fin 3,
            (∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) *
              v s i * v s j) -
          2 * (∑ a : Fin 3, v s a *
            ∑ m : Fin 3, ∑ n : Fin 3,
              (∑ k : Fin 3, cylMetricMat3 g ι (q s) a k *
                christoffel3 (cylMetricMat3 g ι) (q s) k m n) * v s m * v s n) -
          2 * Real.log ‖q s‖ * bilin3 (cylMetricMat3 g ι (q s)) (q s) (v s) := by
        unfold cylRestoredAccel3 bilin3
        simp only [WithLp.equiv_symm_apply, Fin.sum_univ_three,
          hG_sym_ent 1 0, hG_sym_ent 2 0, hG_sym_ent 2 1]
        ring
      rw [hexp, bilin3_cylMetricMat3_self_right hData.smooth_section hq_ne (v s)]
      have hcancel :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (∑ σ : Fin 3, v s σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) (q s)) *
              v s i * v s j) -
          2 * (∑ a : Fin 3, v s a *
            ∑ m : Fin 3, ∑ n : Fin 3,
              (∑ k : Fin 3, cylMetricMat3 g ι (q s) a k *
                christoffel3 (cylMetricMat3 g ι) (q s) k m n) * v s m * v s n) = 0 := by
        simp_rw [sum_mul_christoffel3_eq hSymm hdet]
        simp only [Fin.sum_univ_three, hp_sym 0 1 0, hp_sym 0 2 0, hp_sym 0 2 1,
          hp_sym 1 1 0, hp_sym 1 2 0, hp_sym 1 2 1,
          hp_sym 2 1 0, hp_sym 2 2 0, hp_sym 2 2 1]
        ring
      linarith [hcancel]
    rwa [hval_kin] at hs_kin
  refine ⟨hlog_d, ?_, ?_⟩
  · have hd := (hlog_d.pow 2).fun_add (hrad_vel_d.pow 2)
    have hval :
        ↑(2 : ℕ) * (Real.log ‖q s‖) ^ (2 - 1) * ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) +
        ↑(2 : ℕ) * (((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) ^ (2 - 1)) *
          (-Real.log ‖q s‖) = 0 := by
      push_cast; ring
    rwa [hval] at hd
  · have hd := (hlog_d.pow 2).fun_add hkin_d
    have hval :
        ↑(2 : ℕ) * (Real.log ‖q s‖) ^ (2 - 1) * ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2) +
        (-2 * Real.log ‖q s‖ * ((@inner ℝ Vec3 _ (q s) (v s)) / ‖q s‖ ^ 2)) = 0 := by
      push_cast; ring
    rwa [hval] at hd


/-- 6D Euclidean state space `ℝ⁶` carrying `(q, v) ∈ Vec3 × Vec3` for `InnerProductSpace` global
ODE flow application. -/
abbrev Vec6 : Type := EuclideanSpace ℝ (Fin 6)

def pack6 (q v : Vec3) : Vec6 :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun a =>
    if h : a.1 < 3 then q ⟨a.1, h⟩ else v ⟨a.1 - 3, by omega⟩

def fst6 (x : Vec6) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => x ⟨i.1, by omega⟩

def snd6 (x : Vec6) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => x ⟨i.1 + 3, by omega⟩

@[simp] lemma fst6_pack6 (q v : Vec3) : fst6 (pack6 q v) = q := by
  ext i; fin_cases i <;> rfl

@[simp] lemma snd6_pack6 (q v : Vec3) : snd6 (pack6 q v) = v := by
  ext i; fin_cases i <;> rfl

@[simp] lemma pack6_fst6_snd6 (x : Vec6) : pack6 (fst6 x) (snd6 x) = x := by
  ext a; fin_cases a <;> rfl

lemma norm_sq_pack6 (q v : Vec3) : ‖pack6 q v‖ ^ 2 = ‖q‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq q,
    ← real_inner_self_eq_norm_sq v, PiLp.inner_apply, vec3_inner_eq_sum, vec3_inner_eq_sum]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three]
  change (q 0) * (q 0) + (q 1) * (q 1) + (q 2) * (q 2) +
    (v 0) * (v 0) + (v 1) * (v 1) + (v 2) * (v 2) = _
  ring

lemma contDiff_fst6 : ContDiff ℝ (⊤ : ℕ∞) fst6 := by
  let L1 : Vec6 →L[ℝ] Vec3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).smulRight (basisVec3 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).smulRight (basisVec3 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).smulRight (basisVec3 2)
  have hL1 : (L1 : Vec6 → Vec3) = fst6 := by
    ext x i; fin_cases i <;> simp [L1, fst6, basisVec3]
  rw [← hL1]; exact L1.contDiff

lemma contDiff_snd6 : ContDiff ℝ (⊤ : ℕ∞) snd6 := by
  let L2 : Vec6 →L[ℝ] Vec3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).smulRight (basisVec3 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).smulRight (basisVec3 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).smulRight (basisVec3 2)
  have hL2 : (L2 : Vec6 → Vec3) = snd6 := by
    ext x i; fin_cases i <;> simp [L2, snd6, basisVec3]
  rw [← hL2]; exact L2.contDiff

lemma contDiffOn_vec3_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Vec3} {s : Set E}
    (h : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x i) s) :
    ContDiffOn ℝ (⊤ : ℕ∞) f s := by
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ i : Fin 3, (f x i) • basisVec3 i) s := by
    simp only [Fin.sum_univ_three]
    exact (((h 0).smul (contDiffOn_const (c := basisVec3 0))).add
      ((h 1).smul (contDiffOn_const (c := basisVec3 1)))).add
      ((h 2).smul (contDiffOn_const (c := basisVec3 2)))
  refine hsum.congr fun x _ => ?_
  exact vec3_eq_sum_basis (f x)

lemma contDiffOn_pack6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → Vec3} {s : Set E}
    (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ s) (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pack6 (f₁ x) (f₂ x)) s := by
  let b6 : Fin 6 → Vec6 := fun a => EuclideanSpace.single a 1
  have hcoord : ∀ a : Fin 6, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (pack6 (f₁ x) (f₂ x)) a) s := by
    intro a
    fin_cases a
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn h₁
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn h₁
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn h₁
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn h₂
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn h₂
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn h₂
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ a : Fin 6, ((pack6 (f₁ x) (f₂ x)) a) • b6 a) s := by
    simp only [Fin.sum_univ_six]
    exact ((((((hcoord 0).smul (contDiffOn_const (c := b6 0))).add
      ((hcoord 1).smul (contDiffOn_const (c := b6 1)))).add
      ((hcoord 2).smul (contDiffOn_const (c := b6 2)))).add
      ((hcoord 3).smul (contDiffOn_const (c := b6 3)))).add
      ((hcoord 4).smul (contDiffOn_const (c := b6 4)))).add
      ((hcoord 5).smul (contDiffOn_const (c := b6 5)))
  refine hsum.congr fun x _ => ?_
  ext c; fin_cases c <;> simp [Fin.sum_univ_six, b6]

lemma hasDerivAt_pack6 {q v : ℝ → Vec3} {q' v' : Vec3} {s : ℝ}
    (hq : HasDerivAt q q' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => pack6 (q t) (v t)) (pack6 q' v') s := by
  let b6 : Fin 6 → Vec6 := fun a => EuclideanSpace.single a 1
  have hcoord : ∀ a : Fin 6, HasDerivAt (fun t => (pack6 (q t) (v t)) a) ((pack6 q' v') a) s := by
    intro a
    fin_cases a
    · exact hasDerivAt_vec3_coord hq 0
    · exact hasDerivAt_vec3_coord hq 1
    · exact hasDerivAt_vec3_coord hq 2
    · exact hasDerivAt_vec3_coord hv 0
    · exact hasDerivAt_vec3_coord hv 1
    · exact hasDerivAt_vec3_coord hv 2
  have hs := HasDerivAt.sum (u := (univ : Finset (Fin 6)))
    (A := fun (a : Fin 6) (t : ℝ) => ((pack6 (q t) (v t)) a) • b6 a)
    fun a _ => (hcoord a).smul_const (b6 a)
  have hf :
      (∑ a : Fin 6, fun t : ℝ => ((pack6 (q t) (v t)) a) • b6 a) =
        fun t : ℝ => pack6 (q t) (v t) := by
    ext t c
    fin_cases c <;> simp [Finset.sum_apply, Fin.sum_univ_six, b6]
  have hf' : (∑ a : Fin 6, ((pack6 q' v') a) • b6 a) = pack6 q' v' := by
    ext c
    fin_cases c <;> simp [Fin.sum_univ_six, b6]
  rwa [hf, hf'] at hs

lemma hasDerivAt_fst6_snd6 {γ : ℝ → Vec6} {w : Vec6} {s : ℝ}
    (h : HasDerivAt γ w s) :
    HasDerivAt (fun t => fst6 (γ t)) (fst6 w) s ∧
    HasDerivAt (fun t => snd6 (γ t)) (snd6 w) s := by
  let L1 : Vec6 →L[ℝ] Vec3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).smulRight (basisVec3 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).smulRight (basisVec3 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).smulRight (basisVec3 2)
  have hL1 : (L1 : Vec6 → Vec3) = fst6 := by
    ext x i; fin_cases i <;> simp [L1, fst6, basisVec3]
  let L2 : Vec6 →L[ℝ] Vec3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).smulRight (basisVec3 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).smulRight (basisVec3 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).smulRight (basisVec3 2)
  have hL2 : (L2 : Vec6 → Vec3) = snd6 := by
    ext x i; fin_cases i <;> simp [L2, snd6, basisVec3]
  refine ⟨?_, ?_⟩
  · have hc := HasFDerivAt.comp_hasDerivAt (f := γ) s L1.hasFDerivAt h
    change HasDerivAt (L1 ∘ γ) (L1 w) s at hc
    rwa [hL1] at hc
  · have hc := HasFDerivAt.comp_hasDerivAt (f := γ) s L2.hasFDerivAt h
    change HasDerivAt (L2 ∘ γ) (L2 w) s at hc
    rwa [hL2] at hc

private lemma exists_cylMetricMat3_coercivity_on_compact_shell
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ {q : Vec3}, (3 / 4 : ℝ) ≤ ‖q‖ → ‖q‖ ≤ 5 / 4 → ∀ v : Vec3,
        c_min * ‖v‖ ^ 2 ≤ bilin3 (cylMetricMat3 g ι q) v v := by
  let K_q : Set Vec3 := closedBall (0 : Vec3) (5 / 4) ∩ (ball (0 : Vec3) (3 / 4))ᶜ
  have hKq_comp : IsCompact K_q :=
    (isCompact_closedBall (0 : Vec3) (5 / 4)).inter_right isOpen_ball.isClosed_compl
  have hKq_shell : K_q ⊆ shellO_S2 := by
    intro q hq
    have hhi : ‖q‖ ≤ 5 / 4 := by simpa [mem_closedBall_zero_iff] using hq.1
    have hlo : 3 / 4 ≤ ‖q‖ := by
      have h1 : q ∉ ball (0 : Vec3) (3 / 4) := hq.2
      simpa [mem_ball_zero_iff] using h1
    exact ⟨by linarith, by linarith⟩
  let K_sph : Set (Vec3 × Vec3) := K_q ×ˢ unitSphere2
  have hKsph_comp : IsCompact K_sph := hKq_comp.prod isCompact_unitSphere2
  have he0_norm : ‖mkVec3 1 0 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
    simp [Fin.sum_univ_three]
  have hKsph_ne : K_sph.Nonempty := by
    refine ⟨(mkVec3 1 0 0, mkVec3 1 0 0), ⟨?_, ?_⟩, he0_norm⟩
    · simp only [mem_closedBall_zero_iff, he0_norm]; norm_num
    · simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, he0_norm]; norm_num
  have hquad_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec3 => bilin3 (cylMetricMat3 g ι p.1) p.2 p.2)
      (shellO_S2 ×ˢ (Set.univ : Set Vec3)) := by
    unfold bilin3
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hg_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => cylMetricMat3 g ι p.1 i j)
        (shellO_S2 ×ˢ (Set.univ : Set Vec3)) :=
      (contDiffOn_cylMetricMat3_entry hData i j).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
    have hvi : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => p.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hvj : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec3 => p.2 j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    exact (hg_ij.mul hvi.contDiffOn).mul hvj.contDiffOn
  have hquad_cont : ContinuousOn
      (fun p : Vec3 × Vec3 => bilin3 (cylMetricMat3 g ι p.1) p.2 p.2) K_sph :=
    hquad_sm.continuousOn.mono (fun p hp => ⟨hKq_shell hp.1, trivial⟩)
  rcases hKsph_comp.exists_isMinOn hKsph_ne hquad_cont with ⟨p_min, hp_min, hmin_on⟩
  refine ⟨bilin3 (cylMetricMat3 g ι p_min.1) p_min.2 p_min.2, ?_, ?_⟩
  · have hq_sh := hKq_shell hp_min.1
    have hq_ne : p_min.1 ≠ 0 := by
      intro h0; have h1 : (1 / 2 : ℝ) < ‖p_min.1‖ := hq_sh.1; rw [h0, norm_zero] at h1; norm_num at h1
    have hu_ne : p_min.2 ≠ 0 := by
      intro h0; have h1 : ‖p_min.2‖ = 1 := hp_min.2; rw [h0, norm_zero] at h1; norm_num at h1
    exact bilin3_cylMetricMat3_pos hData hq_ne hu_ne
  · intro q hq_lo hq_hi v
    have hq_Kq : q ∈ K_q :=
      ⟨by simpa [mem_closedBall_zero_iff] using hq_hi,
       by simp only [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hq_lo⟩
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; unfold bilin3; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : Vec3 := radProjS2 v
      have hu_S2 : u ∈ unitSphere2 := radProjS2_mem_unitSphere2 hv0
      have hmin_u : bilin3 (cylMetricMat3 g ι p_min.1) p_min.2 p_min.2 ≤
          bilin3 (cylMetricMat3 g ι q) u u :=
        isMinOn_iff.mp hmin_on (q, u) ⟨hq_Kq, hu_S2⟩
      have hv_eq : v = ‖v‖ • u := by
        dsimp [u, radProjS2]; rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
      calc bilin3 (cylMetricMat3 g ι p_min.1) p_min.2 p_min.2 * ‖v‖ ^ 2
          ≤ bilin3 (cylMetricMat3 g ι q) u u * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_u (sq_nonneg _)
        _ = bilin3 (cylMetricMat3 g ι q) (‖v‖ • u) (‖v‖ • u) := by
            rw [bilin3_smul_left, bilin3_smul_right, sq, mul_comm _ (‖v‖ * ‖v‖), mul_assoc]
        _ = bilin3 (cylMetricMat3 g ι q) v v := by rw [← hv_eq]

attribute [irreducible] cylMetricMat3

/-- Autonomous 6D restored geodesic ODE vector field on `Vec6`. -/
def cylRestoredVecField6 (g : Sym2Field4) (ι : Vec3 → Vec4) (x : Vec6) : Vec6 :=
  pack6 (snd6 x) (cylRestoredAccel3 g ι (fst6 x) (snd6 x))

/-- Open invariant tangent-shell bundle `U_inv6 g ι ⊆ Vec6` containing all `(q, v)` with
`q ∈ unitSphere2`, `⟨q, v⟩ = 0`, and `γ_ι(q)(v, v) < 16`. -/
def cylInvDomain6 (g : Sym2Field4) (ι : Vec3 → Vec4) : Set Vec6 :=
  {x : Vec6 |
    (3 / 5 : ℝ) < ‖fst6 x‖ ∧ ‖fst6 x‖ < 7 / 5 ∧
    (Real.log ‖fst6 x‖) ^ 2 + ((@inner ℝ Vec3 _ (fst6 x) (snd6 x)) / ‖fst6 x‖ ^ 2) ^ 2 < 1 / 25 ∧
    (Real.log ‖fst6 x‖) ^ 2 +
      bilin3 (cylMetricMat3 g ι (fst6 x)) (snd6 x) (snd6 x) < 16}

/-- **Complete Global `C^∞` Geodesic Flow on `(unitSphere2, γ_ι)` (`0 sorry`)**:
There exists a `C^∞` global flow `Φ6 : ℝ → Vec6 → Vec6` on `univ ×ˢ cylInvDomain6 g ι` solving
`x' = cylRestoredVecField6 g ι x` for all `t ∈ ℝ`, such that every initial `(q₀, v₀)` with
`q₀ ∈ unitSphere2`, `⟨q₀, v₀⟩ = 0`, and `γ_ι(q₀)(v₀, v₀) < 16` satisfies `pack6 q₀ v₀ ∈ cylInvDomain6 g ι`,
its trajectory `(q t, v t) = (fst6 (Φ6 t (pack6 q₀ v₀)), snd6 (Φ6 t (pack6 q₀ v₀)))` stays on
`unitSphere2` with `⟨q t, v t⟩ = 0` and constant `γ_ι`-speed for all `t ∈ ℝ`, and solves the exact
3D `cylMetricMat3` geodesic equation `v'(t)^k = -∑_{i, j} Γ^k_{ij}(q t) v(t)^i v(t)^j`. -/
theorem exists_complete_sphere_geodesic_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ Φ6 : ℝ → Vec6 → Vec6,
      IsOpen (cylInvDomain6 g ι) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ6)
        ((Set.univ : Set ℝ) ×ˢ cylInvDomain6 g ι) ∧
      (∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι, Φ6 t x ∈ cylInvDomain6 g ι) ∧
      (∀ x ∈ cylInvDomain6 g ι, Φ6 0 x = x) ∧
      (∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι,
        HasDerivAt (fun s => Φ6 s x) (cylRestoredVecField6 g ι (Φ6 t x)) t) ∧
      (∀ t s : ℝ, ∀ x ∈ cylInvDomain6 g ι, Φ6 (t + s) x = Φ6 t (Φ6 s x)) ∧
      (∀ {q₀ v₀ : Vec3}, q₀ ∈ unitSphere2 → @inner ℝ Vec3 _ q₀ v₀ = 0 →
        quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16 →
        pack6 q₀ v₀ ∈ cylInvDomain6 g ι ∧
        ∀ t : ℝ,
          let qt := fst6 (Φ6 t (pack6 q₀ v₀))
          let vt := snd6 (Φ6 t (pack6 q₀ v₀))
          qt ∈ unitSphere2 ∧
          @inner ℝ Vec3 _ qt vt = 0 ∧
          quadForm4 (g (ι qt)) (fderiv ℝ ι qt vt) =
            quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) ∧
          HasDerivAt (fun s => fst6 (Φ6 s (pack6 q₀ v₀))) vt t ∧
          ∀ k : Fin 3,
            HasDerivAt (fun s => (snd6 (Φ6 s (pack6 q₀ v₀))) k)
              (-(∑ i : Fin 3, ∑ j : Fin 3,
                christoffel3 (cylMetricMat3 g ι) qt k i j * vt i * vt j)) t) := by
  let Ω_E6 : Set Vec6 :=
    {x : Vec6 | (3 / 5 : ℝ) < ‖fst6 x‖ ∧ ‖fst6 x‖ < 7 / 5}
  have hOpen_Ω6 : IsOpen Ω_E6 :=
    (isOpen_lt continuous_const (continuous_norm.comp contDiff_fst6.continuous)).inter
      (isOpen_lt (continuous_norm.comp contDiff_fst6.continuous) continuous_const)
  have hΩ6_shell : ∀ x ∈ Ω_E6, fst6 x ∈ shellO_S2 := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hΩ6_nz : ∀ x ∈ Ω_E6, fst6 x ≠ 0 := by
    intro x hx h0; have h1 : (3 / 5 : ℝ) < ‖fst6 x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
  -- Smoothness of cylRestoredVecField6 and invariants on Ω_E6
  have hnorm_fst_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec6 => ‖fst6 x‖) Ω_E6 :=
    (contDiffOn_norm_vec3 (U := shellO_S2) fun q hq h0 => by
      have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1).comp
      contDiff_fst6.contDiffOn hΩ6_shell
  have hlog_fst_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec6 => Real.log ‖fst6 x‖) Ω_E6 :=
    hnorm_fst_sm.log fun x hx => norm_ne_zero_iff.mpr (hΩ6_nz x hx)
  have hF6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (cylRestoredVecField6 g ι) Ω_E6 := by
    refine contDiffOn_pack6 contDiff_snd6.contDiffOn ?_
    refine contDiffOn_vec3_of_coords fun k => ?_
    simp only [cylRestoredAccel3, WithLp.equiv_symm_apply]
    have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec6 => ∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (cylMetricMat3 g ι) (fst6 x) k i j * snd6 x i * snd6 x j) Ω_E6 :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((contDiffOn_christoffel3_cylMetricMat3 hData k i j).comp
          contDiff_fst6.contDiffOn hΩ6_shell).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd6).contDiffOn).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd6).contDiffOn
    exact hsum.neg.sub
      (hlog_fst_sm.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst6).contDiffOn)
  have hErad_cont : ContinuousOn
      (fun x : Vec6 =>
        (Real.log ‖fst6 x‖) ^ 2 +
          ((@inner ℝ Vec3 _ (fst6 x) (snd6 x)) / ‖fst6 x‖ ^ 2) ^ 2) Ω_E6 := by
    have hin : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec6 => @inner ℝ Vec3 _ (fst6 x) (snd6 x)) :=
      contDiff_fst6.inner ℝ contDiff_snd6
    exact ((hlog_fst_sm.pow 2).add
      ((hin.contDiffOn.div (hnorm_fst_sm.pow 2) fun x hx =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hΩ6_nz x hx))).pow 2)).continuousOn
  have hEtot_cont : ContinuousOn
      (fun x : Vec6 =>
        (Real.log ‖fst6 x‖) ^ 2 +
          bilin3 (cylMetricMat3 g ι (fst6 x)) (snd6 x) (snd6 x)) Ω_E6 := by
    have hbilin_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec6 => bilin3 (cylMetricMat3 g ι (fst6 x)) (snd6 x) (snd6 x)) Ω_E6 := by
      unfold bilin3
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((contDiffOn_cylMetricMat3_entry hData i j).comp
          contDiff_fst6.contDiffOn hΩ6_shell).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd6).contDiffOn).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd6).contDiffOn
    exact ((hlog_fst_sm.pow 2).add hbilin_sm).continuousOn
  have hOpen_Uinv : IsOpen (cylInvDomain6 g ι) := by
    have heq_U : cylInvDomain6 g ι =
        {x ∈ Ω_E6 |
          (Real.log ‖fst6 x‖) ^ 2 +
            ((@inner ℝ Vec3 _ (fst6 x) (snd6 x)) / ‖fst6 x‖ ^ 2) ^ 2 < 1 / 25} ∩
        {x ∈ Ω_E6 |
          (Real.log ‖fst6 x‖) ^ 2 +
            bilin3 (cylMetricMat3 g ι (fst6 x)) (snd6 x) (snd6 x) < 16} := by
      ext x
      change x ∈ cylInvDomain6 g ι ↔
        x ∈ {x ∈ Ω_E6 |
          (Real.log ‖fst6 x‖) ^ 2 +
            ((@inner ℝ Vec3 _ (fst6 x) (snd6 x)) / ‖fst6 x‖ ^ 2) ^ 2 < 1 / 25} ∧
        x ∈ {x ∈ Ω_E6 |
          (Real.log ‖fst6 x‖) ^ 2 +
            bilin3 (cylMetricMat3 g ι (fst6 x)) (snd6 x) (snd6 x) < 16}
      dsimp [cylInvDomain6, Ω_E6]
      tauto
    rw [heq_U]
    exact (hErad_cont.isOpen_inter_preimage hOpen_Ω6 (isOpen_lt continuous_id continuous_const)).inter
      (hEtot_cont.isOpen_inter_preimage hOpen_Ω6 (isOpen_lt continuous_id continuous_const))
  -- Uniform coercivity of G_cyl on the compact shell {3/4 ≤ ‖q‖ ≤ 5/4}
  rcases exists_cylMetricMat3_coercivity_on_compact_shell hData with ⟨c_min, hc_min_pos, hcoercive⟩
  -- Radial bound |log ‖q‖| ≤ 1/5 → 3/4 ≤ ‖q‖ ≤ 5/4
  have hnorm_bounds_of_log_sq : ∀ {q : Vec3}, 0 < ‖q‖ →
      (Real.log ‖q‖) ^ 2 ≤ 1 / 25 → (3 / 4 : ℝ) ≤ ‖q‖ ∧ ‖q‖ ≤ 5 / 4 := by
    intro q hq_pos hlog_sq
    have habs : |Real.log ‖q‖| ≤ 1 / 5 := by
      have h1 : |Real.log ‖q‖| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [sq_abs]; norm_num; exact hlog_sq
      nlinarith [abs_nonneg (Real.log ‖q‖)]
    rcases abs_le.mp habs with ⟨hlo_log, hhi_log⟩
    have hexp_m : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 5 : ℝ))
      linarith
    have hexp_p : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have h1 : (4 / 5 : ℝ) ≤ (Real.exp (1 / 5 : ℝ))⁻¹ := by
        simpa only [Real.exp_neg] using hexp_m
      have hep : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hep] at h1
      norm_num at h1
      exact h1
    have hq_exp : ‖q‖ = Real.exp (Real.log ‖q‖) := (Real.exp_log hq_pos).symm
    constructor
    · calc (3 / 4 : ℝ) ≤ 4 / 5 := by norm_num
        _ ≤ Real.exp (-(1 / 5 : ℝ)) := hexp_m
        _ ≤ Real.exp (Real.log ‖q‖) := Real.exp_le_exp.mpr hlo_log
        _ = ‖q‖ := hq_exp.symm
    · calc ‖q‖ = Real.exp (Real.log ‖q‖) := hq_exp
        _ ≤ Real.exp (1 / 5 : ℝ) := Real.exp_le_exp.mpr hhi_log
        _ ≤ 5 / 4 := hexp_p
  -- Compact superset K6 with cylInvDomain6 g ι ⊆ K6 ⊆ Ω_E6
  let R_K6 : ℝ := Real.sqrt ((5 / 4 : ℝ) ^ 2 + 16 / c_min)
  let K6 : Set Vec6 :=
    closedBall (0 : Vec6) R_K6 ∩
      {x : Vec6 | (3 / 4 : ℝ) ≤ ‖fst6 x‖ ∧ ‖fst6 x‖ ≤ 5 / 4}
  have hK6_comp : IsCompact K6 := by
    have hcl : IsClosed {x : Vec6 | (3 / 4 : ℝ) ≤ ‖fst6 x‖ ∧ ‖fst6 x‖ ≤ 5 / 4} :=
      (isClosed_le continuous_const (continuous_norm.comp contDiff_fst6.continuous)).inter
        (isClosed_le (continuous_norm.comp contDiff_fst6.continuous) continuous_const)
    exact (isCompact_closedBall (0 : Vec6) R_K6).inter_right hcl
  have hK6_sub : K6 ⊆ Ω_E6 := fun x hx =>
    ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hUinv_sub_K6 : cylInvDomain6 g ι ⊆ K6 := by
    intro x hx
    have hq_pos : 0 < ‖fst6 x‖ := by linarith [hx.1]
    have hlog_le : (Real.log ‖fst6 x‖) ^ 2 ≤ 1 / 25 := by
      nlinarith [hx.2.2.1, sq_nonneg ((@inner ℝ Vec3 _ (fst6 x) (snd6 x)) / ‖fst6 x‖ ^ 2)]
    have hqb := hnorm_bounds_of_log_sq hq_pos hlog_le
    have hv_bd : c_min * ‖snd6 x‖ ^ 2 ≤ 16 := by
      have hc := hcoercive hqb.1 hqb.2 (snd6 x)
      nlinarith [hc, hx.2.2.2, sq_nonneg (Real.log ‖fst6 x‖)]
    have hv_sq : ‖snd6 x‖ ^ 2 ≤ 16 / c_min := (le_div_iff₀ hc_min_pos).mpr (by linarith)
    have hx_norm_sq : ‖x‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 + 16 / c_min := by
      rw [← pack6_fst6_snd6 x, norm_sq_pack6]
      nlinarith [hqb.1, hqb.2, hv_sq, norm_nonneg (fst6 x)]
    have hx_norm : ‖x‖ ≤ R_K6 := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hx_norm_sq
    exact ⟨by simpa [mem_closedBall_zero_iff] using hx_norm, hqb⟩
  -- Strict invariance of cylInvDomain6 g ι along ODE solutions in Ω_E6
  have hInv : ∀ {a b : ℝ} {γ : ℝ → Vec6}, (0 : ℝ) ∈ Ioo a b → γ 0 ∈ cylInvDomain6 g ι →
      (∀ t ∈ Ioo a b, γ t ∈ Ω_E6 ∧ HasDerivAt γ (cylRestoredVecField6 g ι (γ t)) t) →
      ∀ t ∈ Ioo a b, γ t ∈ cylInvDomain6 g ι := by
    intro a b γ h0_ab hγ0 hsol t ht
    let q_c : ℝ → Vec3 := fun s => fst6 (γ s)
    let v_c : ℝ → Vec3 := fun s => snd6 (γ s)
    let E_rad : ℝ → ℝ := fun s =>
      (Real.log ‖q_c s‖) ^ 2 + ((@inner ℝ Vec3 _ (q_c s) (v_c s)) / ‖q_c s‖ ^ 2) ^ 2
    let E_tot : ℝ → ℝ := fun s =>
      (Real.log ‖q_c s‖) ^ 2 + bilin3 (cylMetricMat3 g ι (q_c s)) (v_c s) (v_c s)
    have hinv_d : ∀ s ∈ Ioo a b, HasDerivAt E_rad 0 s ∧ HasDerivAt E_tot 0 s := by
      intro s hs
      have hfs := hasDerivAt_fst6_snd6 (hsol s hs).2
      dsimp only [cylRestoredVecField6] at hfs
      rw [fst6_pack6, snd6_pack6] at hfs
      have hsh_s : q_c s ∈ shellO_S2 := hΩ6_shell (γ s) (hsol s hs).1
      have hd := hasDerivAt_cylRestored_invariants (q := q_c) (v := v_c) hData hsh_s
        hfs.1 hfs.2
      exact ⟨hd.2.1, hd.2.2⟩
    have hconst_Ioo : ∀ {f : ℝ → ℝ}, (∀ s ∈ Ioo a b, HasDerivAt f 0 s) → f t = f 0 := by
      intro f hdf
      exact ode_solution_unique_on_Ioo (Ω_E := (Set.univ : Set ℝ))
        (F := fun _ : ℝ => (0 : ℝ)) isOpen_univ contDiff_const.contDiffOn h0_ab
        (fun s hs => ⟨trivial, hdf s hs⟩)
        (fun s _ => ⟨trivial, hasDerivAt_const s (f 0)⟩) rfl (x := t) ht
    have hErad_eq : E_rad t = E_rad 0 := hconst_Ioo fun s hs => (hinv_d s hs).1
    have hEtot_eq : E_tot t = E_tot 0 := hconst_Ioo fun s hs => (hinv_d s hs).2
    have hErad_lt : E_rad t < 1 / 25 := by rw [hErad_eq]; exact hγ0.2.2.1
    have hEtot_lt : E_tot t < 16 := by rw [hEtot_eq]; exact hγ0.2.2.2
    have hqt_pos : 0 < ‖q_c t‖ := by linarith [(hsol t ht).1.1]
    have hlog_le : (Real.log ‖q_c t‖) ^ 2 ≤ 1 / 25 := by
      dsimp [E_rad] at hErad_lt
      nlinarith [hErad_lt, sq_nonneg ((@inner ℝ Vec3 _ (q_c t) (v_c t)) / ‖q_c t‖ ^ 2)]
    have hqb := hnorm_bounds_of_log_sq hqt_pos hlog_le
    exact ⟨by linarith [hqb.1], by linarith [hqb.2], hErad_lt, hEtot_lt⟩
  rcases exists_global_contDiffOn_ode_flow_on_open_invariant
      hOpen_Ω6 hK6_comp hK6_sub hOpen_Uinv hUinv_sub_K6 hF6_sm hInv with
    ⟨Φ6, hΦ6_sm, hΦ6_mem, hΦ6_zero, hΦ6_ode, hΦ6_add⟩
  refine ⟨Φ6, hOpen_Uinv, hΦ6_sm, hΦ6_mem, hΦ6_zero, hΦ6_ode, hΦ6_add, ?_⟩
  intro q₀ v₀ hq₀ hqv₀ hv₀_lt
  have hq₀_norm : ‖q₀‖ = 1 := hq₀
  have hlog0 : Real.log ‖q₀‖ = 0 := by rw [hq₀_norm, Real.log_one]
  have hbilin0 : bilin3 (cylMetricMat3 g ι q₀) v₀ v₀ =
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) :=
    bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq₀ hqv₀ hqv₀
  have hx₀_mem : pack6 q₀ v₀ ∈ cylInvDomain6 g ι := by
    change (3 / 5 : ℝ) < _ ∧ _ ∧ _ ∧ _
    simp only [fst6_pack6, snd6_pack6, hq₀_norm, Real.log_one, hqv₀, hbilin0]
    exact ⟨by norm_num, by norm_num, by norm_num, by linarith⟩
  refine ⟨hx₀_mem, fun t => ?_⟩
  let q_c : ℝ → Vec3 := fun s => fst6 (Φ6 s (pack6 q₀ v₀))
  let v_c : ℝ → Vec3 := fun s => snd6 (Φ6 s (pack6 q₀ v₀))
  have hqc_0 : q_c 0 = q₀ := by dsimp [q_c]; rw [hΦ6_zero _ hx₀_mem, fst6_pack6]
  have hvc_0 : v_c 0 = v₀ := by dsimp [v_c]; rw [hΦ6_zero _ hx₀_mem, snd6_pack6]
  have hstep : ∀ s : ℝ, q_c s ∈ shellO_S2 ∧
      HasDerivAt q_c (v_c s) s ∧
      HasDerivAt v_c (cylRestoredAccel3 g ι (q_c s) (v_c s)) s := by
    intro s
    have hmem_s := hΦ6_mem s _ hx₀_mem
    have hsh_s : q_c s ∈ shellO_S2 := ⟨by linarith [hmem_s.1], by linarith [hmem_s.2.1]⟩
    have hfs := hasDerivAt_fst6_snd6 (hΦ6_ode s _ hx₀_mem)
    dsimp only [cylRestoredVecField6] at hfs
    rw [fst6_pack6, snd6_pack6] at hfs
    exact ⟨hsh_s, hfs.1, hfs.2⟩
  let E_rad : ℝ → ℝ := fun s =>
    (Real.log ‖q_c s‖) ^ 2 + ((@inner ℝ Vec3 _ (q_c s) (v_c s)) / ‖q_c s‖ ^ 2) ^ 2
  let E_tot : ℝ → ℝ := fun s =>
    (Real.log ‖q_c s‖) ^ 2 + bilin3 (cylMetricMat3 g ι (q_c s)) (v_c s) (v_c s)
  have hErad_d : ∀ s : ℝ, HasDerivAt E_rad 0 s := fun s =>
    (hasDerivAt_cylRestored_invariants hData (hstep s).1 (hstep s).2.1 (hstep s).2.2).2.1
  have hEtot_d : ∀ s : ℝ, HasDerivAt E_tot 0 s := fun s =>
    (hasDerivAt_cylRestored_invariants hData (hstep s).1 (hstep s).2.1 (hstep s).2.2).2.2
  have hErad_t : E_rad t = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun s => (hErad_d s).differentiableAt)
      (fun s => (hErad_d s).deriv) t 0
    have h0 : E_rad 0 = 0 := by
      dsimp [E_rad]; rw [hqc_0, hvc_0, hlog0, hqv₀]; norm_num
    rwa [h0] at hc
  have hEtot_t : E_tot t = quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) := by
    have hc := is_const_of_deriv_eq_zero (fun s => (hEtot_d s).differentiableAt)
      (fun s => (hEtot_d s).deriv) t 0
    have h0 : E_tot 0 = quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) := by
      dsimp [E_tot]; rw [hqc_0, hvc_0, hlog0, hbilin0]; ring
    rwa [h0] at hc
  have hlog_t : Real.log ‖q_c t‖ = 0 := by
    dsimp [E_rad] at hErad_t
    nlinarith [hErad_t, sq_nonneg (Real.log ‖q_c t‖),
      sq_nonneg ((@inner ℝ Vec3 _ (q_c t) (v_c t)) / ‖q_c t‖ ^ 2)]
  have hqt_pos : 0 < ‖q_c t‖ := by linarith [(hstep t).1.1]
  have hqt_S2 : q_c t ∈ unitSphere2 := by
    change ‖q_c t‖ = 1
    rw [← Real.exp_log hqt_pos, hlog_t, Real.exp_zero]
  have hqvt : @inner ℝ Vec3 _ (q_c t) (v_c t) = 0 := by
    dsimp [E_rad] at hErad_t
    have hdiv0 : (@inner ℝ Vec3 _ (q_c t) (v_c t)) / ‖q_c t‖ ^ 2 = 0 := by
      nlinarith [hErad_t, sq_nonneg (Real.log ‖q_c t‖),
        sq_nonneg ((@inner ℝ Vec3 _ (q_c t) (v_c t)) / ‖q_c t‖ ^ 2)]
    have hn1 : ‖q_c t‖ = 1 := hqt_S2
    rw [hn1] at hdiv0; linarith
  have hquad_t :
      quadForm4 (g (ι (q_c t))) (fderiv ℝ ι (q_c t) (v_c t)) =
        quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) := by
    dsimp [E_tot] at hEtot_t
    rw [hlog_t, bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hqt_S2 hqvt hqvt]
      at hEtot_t
    change (0 : ℝ) ^ 2 + quadForm4 (g (ι (q_c t))) (fderiv ℝ ι (q_c t) (v_c t)) =
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) at hEtot_t
    linarith
  refine ⟨hqt_S2, hqvt, hquad_t, (hstep t).2.1, fun k => ?_⟩
  have hvk := hasDerivAt_vec3_coord (hstep t).2.2 k
  have hacc_eq : (cylRestoredAccel3 g ι (q_c t) (v_c t)) k =
      -(∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (cylMetricMat3 g ι) (q_c t) k i j * v_c t i * v_c t j) := by
    unfold cylRestoredAccel3
    simp only [WithLp.equiv_symm_apply, hlog_t, zero_mul, sub_zero]
  rwa [hacc_eq] at hvk

/-- **3D Koszul Second-Derivative Pullback PDE (`0 sorry`)**:
If `F : Vec3 → Vec3` is `C^∞` on open `D₃`, maps `D₃` into open `U₃`, and pulls back a smooth
symmetric nonsingular `3 × 3` metric `G` (`bilin3 (G (F z)) (fderiv ℝ F z u) (fderiv ℝ F z w) =
bilin3 (G z) u w` on `D₃`), then at every `x ∈ D₃` and `k a b : Fin 3`:
`pderiv3 a (fun z => pderiv3 b (fun w => F w k) z) x =
  (∑ r, pderiv3 r (fun w => F w k) x * christoffel3 G x r a b) -
  (∑ c, ∑ d, christoffel3 G (F x) k c d * pderiv3 a (fun w => F w c) x * pderiv3 b (fun w => F w d) x)`. -/
lemma koszul_3d_pullback_pde
    {D₃ U₃ : Set Vec3} (hOpenD : IsOpen D₃) (hOpenU : IsOpen U₃)
    {G : Vec3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hG_sm : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y a b) U₃)
    (hG_symm : ∀ y ∈ U₃, (G y).IsSymm)
    (hG_det : ∀ y ∈ U₃, (G y).det ≠ 0)
    {F : Vec3 → Vec3}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F D₃)
    (hMaps : MapsTo F D₃ U₃)
    (hD_symm : ∀ x ∈ D₃, (G x).IsSymm)
    (hD_det : ∀ x ∈ D₃, (G x).det ≠ 0)
    (hIso : ∀ x ∈ D₃, ∀ u w : Vec3,
      bilin3 (G (F x)) (fderiv ℝ F x u) (fderiv ℝ F x w) = bilin3 (G x) u w)
    {x : Vec3} (hx : x ∈ D₃) (k a b : Fin 3) :
    pderiv3 a (fun z => pderiv3 b (fun w => F w k) z) x =
      (∑ r : Fin 3, pderiv3 r (fun w => F w k) x * christoffel3 G x r a b) -
      (∑ c : Fin 3, ∑ d : Fin 3,
        christoffel3 G (F x) k c d *
          pderiv3 a (fun w => F w c) x * pderiv3 b (fun w => F w d) x) := by
  have hy : F x ∈ U₃ := hMaps hx
  let J : Vec3 → Matrix (Fin 3) (Fin 3) ℝ := fun z c m => pderiv3 m (fun w => F w c) z
  have hFc_sm : ∀ c : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w c) D₃ := fun c =>
    (EuclideanSpace.proj (𝕜 := ℝ) c).contDiff.comp_contDiffOn hF_sm
  have hJ_sm : ∀ c m : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => J z c m) D₃ := by
    intro c m
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun w => F w c)) D₃ :=
      (hFc_sm c).fderiv_of_isOpen hOpenD (by simp)
    exact hdf.clm_apply contDiffOn_const
  have hdfF_coord : ∀ {z : Vec3}, z ∈ D₃ → ∀ m c : Fin 3,
      (fderiv ℝ F z (basisVec3 m)) c = J z c m := by
    intro z hz m c
    have hFz_d : DifferentiableAt ℝ F z :=
      (hF_sm.contDiffAt (hOpenD.mem_nhds hz)).differentiableAt (by simp)
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp z hFz_d.hasFDerivAt
    exact (congr_arg (fun L => L (basisVec3 m)) hc.fderiv).symm
  have hIso_mat : ∀ z ∈ D₃, ∀ p q : Fin 3,
      G z p q = ∑ c : Fin 3, ∑ d : Fin 3, G (F z) c d * J z c p * J z d q := by
    intro z hz p q
    have h1 := hIso z hz (basisVec3 p) (basisVec3 q)
    have hr : bilin3 (G z) (basisVec3 p) (basisVec3 q) = G z p q := by
      unfold bilin3
      fin_cases p <;> fin_cases q <;> simp [basisVec3]
    have hl : bilin3 (G (F z)) (fderiv ℝ F z (basisVec3 p)) (fderiv ℝ F z (basisVec3 q)) =
        ∑ c : Fin 3, ∑ d : Fin 3, G (F z) c d * J z c p * J z d q := by
      unfold bilin3
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hdfF_coord hz p c, hdfF_coord hz q d]
    rw [← hr, ← h1, hl]
  have hJ_comm : ∀ c m n : Fin 3, pderiv3 m (fun z => J z c n) x = pderiv3 n (fun z => J z c m) x := by
    intro c m n
    have hc2 : ContDiffAt ℝ 2 (fun w => F w c) x :=
      ((hFc_sm c).contDiffAt (hOpenD.mem_nhds hx)).of_le (by simp)
    have hp : ∀ p q : Fin 3, pderiv3 p (fun z => J z c q) x =
        fderiv ℝ (fderiv ℝ (fun w => F w c)) x (basisVec3 p) (basisVec3 q) := by
      intro p q
      unfold pderiv3
      dsimp only [J, pderiv3]
      have hd : DifferentiableAt ℝ (fderiv ℝ (fun w => F w c)) x :=
        (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hc := (ContinuousLinearMap.apply ℝ ℝ (basisVec3 q)).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 q)) ∘
        fderiv ℝ (fun w => F w c)) x (basisVec3 p) = _
      rw [hc.fderiv]; rfl
    rw [hp m n, hp n m]
    exact hc2.isSymmSndFDerivAt (by norm_num) (basisVec3 m) (basisVec3 n)
  have hF_d : DifferentiableAt ℝ F x :=
    (hF_sm.contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hpG_comp : ∀ m c d : Fin 3,
      pderiv3 m (fun z => G (F z) c d) x =
        ∑ e : Fin 3, J x e m * pderiv3 e (fun y => G y c d) (F x) := by
    intro m c d
    have hG_d : DifferentiableAt ℝ (fun y => G y c d) (F x) :=
      ((hG_sm c d).contDiffAt (hOpenU.mem_nhds hy)).differentiableAt (by simp)
    unfold pderiv3
    have hc := hG_d.hasFDerivAt.comp x hF_d.hasFDerivAt
    change fderiv ℝ ((fun y => G y c d) ∘ F) x (basisVec3 m) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, fderiv_real_apply_eq_sum_pderiv3 hG_d]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hdfF_coord hx m e]; rfl
  have hJd : ∀ c m : Fin 3, DifferentiableAt ℝ (fun z => J z c m) x := fun c m =>
    ((hJ_sm c m).contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hGFd : ∀ c d : Fin 3, DifferentiableAt ℝ (fun z => G (F z) c d) x := fun c d =>
    (((hG_sm c d).comp hF_sm hMaps).contDiffAt (hOpenD.mem_nhds hx)).differentiableAt (by simp)
  have hpG_D : ∀ m p q : Fin 3,
      pderiv3 m (fun z => G z p q) x =
        ∑ c : Fin 3, ∑ d : Fin 3,
          ((∑ e : Fin 3, J x e m * pderiv3 e (fun y => G y c d) (F x)) * J x c p * J x d q +
           G (F x) c d * pderiv3 m (fun z => J z c p) x * J x d q +
           G (F x) c d * J x c p * pderiv3 m (fun z => J z d q) x) := by
    intro m p q
    have hev : (fun z => G z p q) =ᶠ[𝓝 x]
        fun z => ∑ c : Fin 3, ∑ d : Fin 3, G (F z) c d * J z c p * J z d q := by
      filter_upwards [hOpenD.mem_nhds hx] with z hz
      exact hIso_mat z hz p q
    have hcongr : pderiv3 m (fun z => G z p q) x =
        pderiv3 m (fun z => ∑ c : Fin 3, ∑ d : Fin 3, G (F z) c d * J z c p * J z d q) x := by
      unfold pderiv3
      exact congr_arg (fun L => L (basisVec3 m)) (hev.fderiv_eq (𝕜 := ℝ))
    have hsum_fderiv :
        HasFDerivAt (fun z => ∑ c : Fin 3, ∑ d : Fin 3, G (F z) c d * J z c p * J z d q)
          (∑ c : Fin 3, ∑ d : Fin 3,
            ((G (F x) c d * J x c p) • fderiv ℝ (fun z => J z d q) x +
             J x d q • (G (F x) c d • fderiv ℝ (fun z => J z c p) x +
               J x c p • fderiv ℝ (fun z => G (F z) c d) x))) x := by
      have h1 : ∀ c d : Fin 3,
          HasFDerivAt (fun z => G (F z) c d * J z c p * J z d q)
            ((G (F x) c d * J x c p) • fderiv ℝ (fun z => J z d q) x +
             J x d q • (G (F x) c d • fderiv ℝ (fun z => J z c p) x +
               J x c p • fderiv ℝ (fun z => G (F z) c d) x)) x := fun c d =>
        ((hGFd c d).hasFDerivAt.fun_mul (hJd c p).hasFDerivAt).fun_mul (hJd d q).hasFDerivAt
      have hs := HasFDerivAt.sum (u := (univ : Finset (Fin 3))) fun c _ =>
        HasFDerivAt.sum (u := (univ : Finset (Fin 3))) fun d _ => h1 c d
      convert hs with z
      simp [Finset.sum_apply]
    have hcomp_eq := fun c d => hpG_comp m c d
    rw [hcongr]
    unfold pderiv3 at hcomp_eq ⊢
    rw [hsum_fderiv.fderiv]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hcomp_eq c d]
    ring
  have hG_low_D : ∀ m : Fin 3,
      ∑ r : Fin 3, G x m r * christoffel3 G x r a b =
        (1 / 2 : ℝ) * (pderiv3 a (fun z => G z b m) x +
          pderiv3 b (fun z => G z a m) x - pderiv3 m (fun z => G z a b) x) :=
    fun m => sum_mul_christoffel3_eq (hD_symm x hx) (hD_det x hx) m a b
  have hG_low_U : ∀ e c d : Fin 3,
      ∑ l : Fin 3, G (F x) e l * christoffel3 G (F x) l c d =
        (1 / 2 : ℝ) * (pderiv3 c (fun y => G y d e) (F x) +
          pderiv3 d (fun y => G y c e) (F x) - pderiv3 e (fun y => G y c d) (F x)) :=
    fun e c d => sum_mul_christoffel3_eq (hG_symm (F x) hy) (hG_det (F x) hy) e c d
  have hGs_U : ∀ c d : Fin 3, G (F x) d c = G (F x) c d := fun c d => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm (F x) hy) c) d
  have hpGs_U : ∀ e c d : Fin 3,
      pderiv3 e (fun y => G y d c) (F x) = pderiv3 e (fun y => G y c d) (F x) := by
    intro e c d
    have hev : (fun y => G y d c) =ᶠ[𝓝 (F x)] fun y => G y c d := by
      filter_upwards [hOpenU.mem_nhds hy] with y hy'
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hG_symm y hy') c) d
    unfold pderiv3
    exact congr_arg (fun L => L (basisVec3 e)) (hev.fderiv_eq (𝕜 := ℝ))
  have hmat_eq : G x = (J x).transpose * G (F x) * J x := by
    ext p q
    rw [hIso_mat x hx p q]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hJtG_det : ((J x).transpose * G (F x)).det ≠ 0 := by
    intro h0
    have hd := congr_arg Matrix.det hmat_eq
    rw [Matrix.det_mul, h0, zero_mul] at hd
    exact hD_det x hx hd
  let Δ_vec : Fin 3 → ℝ := fun l =>
    pderiv3 a (fun z => J z l b) x -
      ((∑ r : Fin 3, J x l r * christoffel3 G x r a b) -
       (∑ c : Fin 3, ∑ d : Fin 3, christoffel3 G (F x) l c d * J x c a * J x d b))
  have hmul_zero : ((J x).transpose * G (F x)).mulVec Δ_vec = 0 := by
    ext m
    change ∑ l : Fin 3, ((J x).transpose * G (F x)) m l * Δ_vec l = 0
    have hkos : ∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) * Δ_vec l = 0 := by
      dsimp only [Δ_vec]
      have h1 :
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
            (∑ r : Fin 3, J x l r * christoffel3 G x r a b)) =
          ∑ r : Fin 3, G x m r * christoffel3 G x r a b := by
        calc ∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
                (∑ r : Fin 3, J x l r * christoffel3 G x r a b)
            = ∑ r : Fin 3, (∑ e : Fin 3, ∑ l : Fin 3, G (F x) e l * J x e m * J x l r) *
                christoffel3 G x r a b := by
              simp only [Fin.sum_univ_three]; ring
          _ = ∑ r : Fin 3, G x m r * christoffel3 G x r a b := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hIso_mat x hx m r]
      have h2 :
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
            (∑ c : Fin 3, ∑ d : Fin 3, christoffel3 G (F x) l c d * J x c a * J x d b)) =
          ∑ e : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            J x e m * J x c a * J x d b *
              (∑ l : Fin 3, G (F x) e l * christoffel3 G (F x) l c d) := by
        simp only [Fin.sum_univ_three]; ring
      have hmain :
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) * pderiv3 a (fun z => J z l b) x) -
          (∑ r : Fin 3, G x m r * christoffel3 G x r a b) +
          (∑ e : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            J x e m * J x c a * J x d b *
              (∑ l : Fin 3, G (F x) e l * christoffel3 G (F x) l c d)) = 0 := by
        rw [hG_low_D m]
        simp_rw [hG_low_U]
        rw [hpG_D a b m, hpG_D b a m, hpG_D m a b]
        simp only [Fin.sum_univ_three,
          hGs_U 1 0, hGs_U 2 0, hGs_U 2 1,
          hpGs_U 0 1 0, hpGs_U 0 2 0, hpGs_U 0 2 1,
          hpGs_U 1 1 0, hpGs_U 1 2 0, hpGs_U 1 2 1,
          hpGs_U 2 1 0, hpGs_U 2 2 0, hpGs_U 2 2 1]
        rw [hJ_comm 0 a b, hJ_comm 1 a b, hJ_comm 2 a b,
            hJ_comm 0 m a, hJ_comm 1 m a, hJ_comm 2 m a,
            hJ_comm 0 m b, hJ_comm 1 m b, hJ_comm 2 m b]
        ring
      have hcomb :
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
            (pderiv3 a (fun z => J z l b) x -
              ((∑ r : Fin 3, J x l r * christoffel3 G x r a b) -
               (∑ c : Fin 3, ∑ d : Fin 3, christoffel3 G (F x) l c d * J x c a * J x d b)))) =
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) * pderiv3 a (fun z => J z l b) x) -
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
            (∑ r : Fin 3, J x l r * christoffel3 G x r a b)) +
          (∑ l : Fin 3, (∑ e : Fin 3, J x e m * G (F x) e l) *
            (∑ c : Fin 3, ∑ d : Fin 3, christoffel3 G (F x) l c d * J x c a * J x d b)) := by
        simp only [Fin.sum_univ_three]; ring
      rw [hcomb, h1, h2]
      exact hmain
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hkos
  have hΔ_zero : Δ_vec = 0 := by
    have hinv := Matrix.nonsing_inv_mul ((J x).transpose * G (F x))
      (isUnit_iff_ne_zero.mpr hJtG_det)
    have hm := congr_arg (((J x).transpose * G (F x))⁻¹.mulVec) hmul_zero
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
    exact hm
  have hΔk : Δ_vec k = 0 := congr_fun hΔ_zero k
  dsimp only [Δ_vec, J] at hΔk
  linarith

/-- **Geodesic Flow Velocity-Rescaling Homogeneity on `(unitSphere2, γ_ι)` (`0 sorry`)**:
For any sphere geodesic flow `Φ6` satisfying the conclusions of `exists_complete_sphere_geodesic_flow`,
rescaling initial tangent velocity `v₀ ↦ c • v₀` rescales time `t ↦ c * t`:
`Φ6 t (pack6 q₀ (c • v₀)) = pack6 (fst6 (Φ6 (c * t) (pack6 q₀ v₀))) (c • snd6 (Φ6 (c * t) (pack6 q₀ v₀)))`. -/
lemma sphere_geodesic_flow_rescaling
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (_hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ6 : ℝ → Vec6 → Vec6}
    (hOpen_Uinv : IsOpen (cylInvDomain6 g ι))
    (hF6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (cylRestoredVecField6 g ι) (cylInvDomain6 g ι))
    (hΦ6_mem : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι, Φ6 t x ∈ cylInvDomain6 g ι)
    (hΦ6_zero : ∀ x ∈ cylInvDomain6 g ι, Φ6 0 x = x)
    (hΦ6_ode : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι,
      HasDerivAt (fun s => Φ6 s x) (cylRestoredVecField6 g ι (Φ6 t x)) t)
    (hΦ6_sph : ∀ {q₀ v₀ : Vec3}, q₀ ∈ unitSphere2 → @inner ℝ Vec3 _ q₀ v₀ = 0 →
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16 →
      pack6 q₀ v₀ ∈ cylInvDomain6 g ι ∧
      ∀ t : ℝ,
        let qt := fst6 (Φ6 t (pack6 q₀ v₀))
        let vt := snd6 (Φ6 t (pack6 q₀ v₀))
        qt ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ qt vt = 0 ∧
        quadForm4 (g (ι qt)) (fderiv ℝ ι qt vt) =
          quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) ∧
        HasDerivAt (fun s => fst6 (Φ6 s (pack6 q₀ v₀))) vt t ∧
        ∀ k : Fin 3,
          HasDerivAt (fun s => (snd6 (Φ6 s (pack6 q₀ v₀))) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι) qt k i j * vt i * vt j)) t)
    {q₀ v₀ : Vec3} {c : ℝ}
    (hq₀ : q₀ ∈ unitSphere2) (hqv₀ : @inner ℝ Vec3 _ q₀ v₀ = 0)
    (hv₀_lt : quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16)
    (hcv₀_lt : quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ (c • v₀)) < 16)
    (t : ℝ) :
    Φ6 t (pack6 q₀ (c • v₀)) =
      pack6 (fst6 (Φ6 (c * t) (pack6 q₀ v₀))) (c • snd6 (Φ6 (c * t) (pack6 q₀ v₀))) := by
  have hq_cv₀ : @inner ℝ Vec3 _ q₀ (c • v₀) = 0 := by rw [real_inner_smul_right, hqv₀, mul_zero]
  have hx1_mem := (hΦ6_sph hq₀ hq_cv₀ hcv₀_lt).1
  have hx0 := hΦ6_sph hq₀ hqv₀ hv₀_lt
  let γ₁ : ℝ → Vec6 := fun s => Φ6 s (pack6 q₀ (c • v₀))
  let γ₂ : ℝ → Vec6 := fun s =>
    pack6 (fst6 (Φ6 (c * s) (pack6 q₀ v₀))) (c • snd6 (Φ6 (c * s) (pack6 q₀ v₀)))
  have hγ₂_mem : ∀ s : ℝ, γ₂ s ∈ cylInvDomain6 g ι := by
    intro s
    have hsp := hx0.2 (c * s)
    let qs := fst6 (Φ6 (c * s) (pack6 q₀ v₀))
    let vs := snd6 (Φ6 (c * s) (pack6 q₀ v₀))
    have hqs_S2 : qs ∈ unitSphere2 := hsp.1
    have hqvs : @inner ℝ Vec3 _ qs (c • vs) = 0 := by
      rw [real_inner_smul_right, hsp.2.1, mul_zero]
    have hquad_s : quadForm4 (g (ι qs)) (fderiv ℝ ι qs (c • vs)) < 16 := by
      unfold quadForm4 at hcv₀_lt ⊢
      rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right] at hcv₀_lt ⊢
      have heq : bilinForm4 (g (ι qs)) (fderiv ℝ ι qs vs) (fderiv ℝ ι qs vs) =
          bilinForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) (fderiv ℝ ι q₀ v₀) := hsp.2.2.1
      rw [heq]; exact hcv₀_lt
    exact (hΦ6_sph hqs_S2 hqvs hquad_s).1
  have hγ₂_ode : ∀ s : ℝ, HasDerivAt γ₂ (cylRestoredVecField6 g ι (γ₂ s)) s := by
    intro s
    have hmul_d : HasDerivAt (fun τ : ℝ => c * τ) c s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
    have hsp := hx0.2 (c * s)
    let qs := fst6 (Φ6 (c * s) (pack6 q₀ v₀))
    let vs := snd6 (Φ6 (c * s) (pack6 q₀ v₀))
    have hq_d : HasDerivAt (fun τ : ℝ => fst6 (Φ6 (c * τ) (pack6 q₀ v₀))) (c • vs) s :=
      HasDerivAt.scomp (h := fun τ : ℝ => c * τ) s hsp.2.2.2.1 hmul_d
    have hv_coord : ∀ k : Fin 3,
        HasDerivAt (fun τ : ℝ => (c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k)
          ((cylRestoredAccel3 g ι qs (c • vs)) k) s := by
      intro k
      have hk := HasDerivAt.scomp (h := fun τ : ℝ => c * τ) s (hsp.2.2.2.2 k) hmul_d
      have hsm := hk.const_mul c
      change HasDerivAt (fun τ : ℝ => c * (snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k) _ s at hsm
      have hfn : (fun τ : ℝ => c * (snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k) =
          fun τ : ℝ => (c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k := by
        ext τ; simp
      have hqs_norm : ‖qs‖ = 1 := hsp.1
      have hval : c * (c • -(∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 (cylMetricMat3 g ι) qs k i j * vs i * vs j)) =
          (cylRestoredAccel3 g ι qs (c • vs)) k := by
        unfold cylRestoredAccel3
        simp only [WithLp.equiv_symm_apply, hqs_norm, Real.log_one, zero_mul, sub_zero,
          PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rwa [hfn, hval] at hsm
    have hv_d : HasDerivAt (fun τ : ℝ => c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀)))
        (cylRestoredAccel3 g ι qs (c • vs)) s := by
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
        (A := fun (k : Fin 3) (τ : ℝ) => ((c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k) • basisVec3 k)
        fun k _ => (hv_coord k).smul_const (basisVec3 k)
      have hf : (∑ k : Fin 3, fun τ : ℝ => ((c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀))) k) • basisVec3 k) =
          fun τ : ℝ => c • snd6 (Φ6 (c * τ) (pack6 q₀ v₀)) := by
        ext τ m; fin_cases m <;> simp [Finset.sum_apply, Fin.sum_univ_three, basisVec3]
      have hf' : (∑ k : Fin 3, ((cylRestoredAccel3 g ι qs (c • vs)) k) • basisVec3 k) =
          cylRestoredAccel3 g ι qs (c • vs) :=
        (vec3_eq_sum_basis _).symm
      rwa [hf, hf'] at hs
    have hp := hasDerivAt_pack6 hq_d hv_d
    dsimp only [γ₂, cylRestoredVecField6]
    rw [fst6_pack6, snd6_pack6]
    exact hp
  let a : ℝ := min (-1) (t - 1)
  let b : ℝ := max 1 (t + 1)
  have h0_ab : (0 : ℝ) ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
     lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
  have ht_ab : t ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
     lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hinit : γ₁ 0 = γ₂ 0 := by
    dsimp [γ₁, γ₂]
    rw [mul_zero, hΦ6_zero _ hx1_mem, hΦ6_zero _ hx0.1, fst6_pack6, snd6_pack6]
  exact ode_solution_unique_on_Ioo hOpen_Uinv (hF6_sm.of_le (by simp)) h0_ab
    (fun s _ => ⟨hΦ6_mem s _ hx1_mem, hΦ6_ode s _ hx1_mem⟩)
    (fun s _ => ⟨hγ₂_mem s, hγ₂_ode s⟩) hinit ht_ab

/-- **3D Isometry Equivariance of the Sphere Geodesic Flow (`0 sorry`)**:
Any `C^∞` norm-preserving `cylMetricMat3`-isometry `F : Vec3 → Vec3` on `shellO_S2` intertwines
the sphere geodesic flow `Φ6`:
`Φ6 t (pack6 (F q₀) (fderiv ℝ F q₀ v₀)) =
  pack6 (F (fst6 (Φ6 t (pack6 q₀ v₀)))) (fderiv ℝ F (fst6 (Φ6 t (pack6 q₀ v₀))) (snd6 (Φ6 t (pack6 q₀ v₀))))`. -/
lemma sphere_geodesic_flow_isometry_equivariant
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ6 : ℝ → Vec6 → Vec6}
    (hOpen_Uinv : IsOpen (cylInvDomain6 g ι))
    (hF6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (cylRestoredVecField6 g ι) (cylInvDomain6 g ι))
    (hΦ6_mem : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι, Φ6 t x ∈ cylInvDomain6 g ι)
    (hΦ6_zero : ∀ x ∈ cylInvDomain6 g ι, Φ6 0 x = x)
    (hΦ6_ode : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι,
      HasDerivAt (fun s => Φ6 s x) (cylRestoredVecField6 g ι (Φ6 t x)) t)
    (hΦ6_sph : ∀ {q₀ v₀ : Vec3}, q₀ ∈ unitSphere2 → @inner ℝ Vec3 _ q₀ v₀ = 0 →
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16 →
      pack6 q₀ v₀ ∈ cylInvDomain6 g ι ∧
      ∀ t : ℝ,
        let qt := fst6 (Φ6 t (pack6 q₀ v₀))
        let vt := snd6 (Φ6 t (pack6 q₀ v₀))
        qt ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ qt vt = 0 ∧
        quadForm4 (g (ι qt)) (fderiv ℝ ι qt vt) =
          quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) ∧
        HasDerivAt (fun s => fst6 (Φ6 s (pack6 q₀ v₀))) vt t ∧
        ∀ k : Fin 3,
          HasDerivAt (fun s => (snd6 (Φ6 s (pack6 q₀ v₀))) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι) qt k i j * vt i * vt j)) t)
    {F : Vec3 → Vec3}
    (hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F shellO_S2)
    (hF_maps : MapsTo F shellO_S2 shellO_S2)
    (hF_norm : ∀ q ∈ shellO_S2, ‖F q‖ = ‖q‖)
    (hF_iso : ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (F q)) (fderiv ℝ F q u) (fderiv ℝ F q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    {q₀ v₀ : Vec3}
    (hq₀ : q₀ ∈ unitSphere2) (hqv₀ : @inner ℝ Vec3 _ q₀ v₀ = 0)
    (hv₀_lt : quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16)
    (t : ℝ) :
    Φ6 t (pack6 (F q₀) (fderiv ℝ F q₀ v₀)) =
      pack6 (F (fst6 (Φ6 t (pack6 q₀ v₀))))
        (fderiv ℝ F (fst6 (Φ6 t (pack6 q₀ v₀))) (snd6 (Φ6 t (pack6 q₀ v₀)))) := by
  have hF_S2 : ∀ {q : Vec3}, q ∈ unitSphere2 → F q ∈ unitSphere2 := by
    intro q hq
    change ‖F q‖ = 1
    rw [hF_norm q (unitSphere2_subset_shellO_S2 hq)]; exact hq
  have hF_tan : ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (F q) (fderiv ℝ F q v) = 0 := by
    intro q v hq hqv
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hFd : DifferentiableAt ℝ F q :=
      (hF_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
    let γ_v : ℝ → Vec3 := fun s => q + s • v
    have hγ_d : HasDerivAt γ_v v 0 := by
      simpa only [one_smul, zero_add] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    have hγ_0 : γ_v 0 = q := by simp [γ_v]
    have hFγ_d : HasDerivAt (fun s => F (γ_v s)) (fderiv ℝ F q v) 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F q) (γ_v 0) := by rw [hγ_0]; exact hFd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := γ_v) 0 h1 hγ_d
    have hd_lhs : HasDerivAt (fun s => @inner ℝ Vec3 _ (F (γ_v s)) (F (γ_v s)))
        (@inner ℝ Vec3 _ (F q) (fderiv ℝ F q v) + @inner ℝ Vec3 _ (fderiv ℝ F q v) (F q)) 0 := by
      simpa only [hγ_0] using hFγ_d.inner ℝ hFγ_d
    have hd_rhs : HasDerivAt (fun s => @inner ℝ Vec3 _ (γ_v s) (γ_v s))
        (@inner ℝ Vec3 _ q v + @inner ℝ Vec3 _ v q) 0 := by
      simpa only [hγ_0] using hγ_d.inner ℝ hγ_d
    have hev_s : (fun s => @inner ℝ Vec3 _ (F (γ_v s)) (F (γ_v s))) =ᶠ[𝓝 (0 : ℝ)]
        fun s => @inner ℝ Vec3 _ (γ_v s) (γ_v s) := by
      have hcont : ContinuousAt γ_v 0 := hγ_d.continuousAt
      have hev_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γ_v s ∈ shellO_S2 :=
        hcont.eventually (isOpen_shellO_S2.mem_nhds (by rw [hγ_0]; exact hq_sh))
      filter_upwards [hev_mem] with s hs
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hF_norm (γ_v s) hs]
    have hun := (hev_s.hasDerivAt_iff.mp hd_lhs).unique hd_rhs
    rw [real_inner_comm (F q) (fderiv ℝ F q v), real_inner_comm q v, hqv] at hun
    linarith
  have hF_quad : ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      quadForm4 (g (ι (F q))) (fderiv ℝ ι (F q) (fderiv ℝ F q v)) =
        quadForm4 (g (ι q)) (fderiv ℝ ι q v) := by
    intro q v hq hqv
    have hFq := hF_S2 hq
    have hFv_tan := hF_tan hq hqv
    unfold quadForm4
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hFq hFv_tan hFv_tan,
        ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq hqv hqv,
        hF_iso q (unitSphere2_subset_shellO_S2 hq) v v]
  have hFq₀ := hF_S2 hq₀
  have hFv₀_tan := hF_tan hq₀ hqv₀
  have hFv₀_lt : quadForm4 (g (ι (F q₀))) (fderiv ℝ ι (F q₀) (fderiv ℝ F q₀ v₀)) < 16 := by
    rw [hF_quad hq₀ hqv₀]; exact hv₀_lt
  have hx1_mem := (hΦ6_sph hFq₀ hFv₀_tan hFv₀_lt).1
  have hx0 := hΦ6_sph hq₀ hqv₀ hv₀_lt
  let q_c : ℝ → Vec3 := fun s => fst6 (Φ6 s (pack6 q₀ v₀))
  let v_c : ℝ → Vec3 := fun s => snd6 (Φ6 s (pack6 q₀ v₀))
  let Q_c : ℝ → Vec3 := fun s => F (q_c s)
  let V_c : ℝ → Vec3 := fun s => fderiv ℝ F (q_c s) (v_c s)
  let γ₁ : ℝ → Vec6 := fun s => Φ6 s (pack6 (F q₀) (fderiv ℝ F q₀ v₀))
  let γ₂ : ℝ → Vec6 := fun s => pack6 (Q_c s) (V_c s)
  have hγ₂_mem : ∀ s : ℝ, γ₂ s ∈ cylInvDomain6 g ι := by
    intro s
    have hsp := hx0.2 s
    have hQs : Q_c s ∈ unitSphere2 := hF_S2 hsp.1
    have hQVs : @inner ℝ Vec3 _ (Q_c s) (V_c s) = 0 := hF_tan hsp.1 hsp.2.1
    have hQ_lt : quadForm4 (g (ι (Q_c s))) (fderiv ℝ ι (Q_c s) (V_c s)) < 16 := by
      rw [hF_quad hsp.1 hsp.2.1, hsp.2.2.1]; exact hv₀_lt
    exact (hΦ6_sph hQs hQVs hQ_lt).1
  have hsh_nz : ∀ z ∈ shellO_S2, z ≠ 0 := by
    intro z hz h0; have h1 : (1 / 2 : ℝ) < ‖z‖ := hz.1; rw [h0, norm_zero] at h1; norm_num at h1
  have hFc_sm : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w k) shellO_S2 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hF_sm
  have hJ_sm : ∀ k a : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pderiv3 a (fun w => F w k) z) shellO_S2 := by
    intro k a
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun w => F w k)) shellO_S2 :=
      (hFc_sm k).fderiv_of_isOpen isOpen_shellO_S2 (by simp)
    exact hdf.clm_apply contDiffOn_const
  have hdfF_coord : ∀ {z : Vec3}, z ∈ shellO_S2 → ∀ (u : Vec3) (k : Fin 3),
      (fderiv ℝ F z u) k = ∑ a : Fin 3, u a * pderiv3 a (fun w => F w k) z := by
    intro z hz u k
    have hFz_d : DifferentiableAt ℝ F z :=
      (hF_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hz)).differentiableAt (by simp)
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hFz_d.hasFDerivAt
    have hfk_d : DifferentiableAt ℝ (fun w => F w k) z :=
      ((hFc_sm k).contDiffAt (isOpen_shellO_S2.mem_nhds hz)).differentiableAt (by simp)
    have heq := congr_arg (fun L => L u) hc.fderiv
    change (fderiv ℝ (fun w => F w k) z) u = (fderiv ℝ F z u) k at heq
    rw [← heq]
    exact fderiv_real_apply_eq_sum_pderiv3 hfk_d u
  have hγ₂_ode : ∀ s : ℝ, HasDerivAt γ₂ (cylRestoredVecField6 g ι (γ₂ s)) s := by
    intro s
    have hsp := hx0.2 s
    have hqs_sh : q_c s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hsp.1
    have hF_ds : DifferentiableAt ℝ F (q_c s) :=
      (hF_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hqs_sh)).differentiableAt (by simp)
    have hQ_d : HasDerivAt Q_c (V_c s) s :=
      HasFDerivAt.comp_hasDerivAt (f := q_c) s hF_ds.hasFDerivAt hsp.2.2.2.1
    have hV_coord : ∀ k : Fin 3,
        HasDerivAt (fun τ : ℝ => (V_c τ) k)
          ((cylRestoredAccel3 g ι (Q_c s) (V_c s)) k) s := by
      intro k
      have hterm_d : ∀ a : Fin 3,
          HasDerivAt (fun τ : ℝ => v_c τ a * pderiv3 a (fun w => F w k) (q_c τ))
            ((-(∑ i : Fin 3, ∑ j : Fin 3,
                christoffel3 (cylMetricMat3 g ι) (q_c s) a i j * v_c s i * v_c s j)) *
              pderiv3 a (fun w => F w k) (q_c s) +
             v_c s a * (∑ b : Fin 3, v_c s b *
              pderiv3 b (fun z => pderiv3 a (fun w => F w k) z) (q_c s))) s := by
        intro a
        have hJa_d : DifferentiableAt ℝ (fun z => pderiv3 a (fun w => F w k) z) (q_c s) :=
          ((hJ_sm k a).contDiffAt (isOpen_shellO_S2.mem_nhds hqs_sh)).differentiableAt (by simp)
        have hJa_comp : HasDerivAt (fun τ : ℝ => pderiv3 a (fun w => F w k) (q_c τ))
            (∑ b : Fin 3, v_c s b *
              pderiv3 b (fun z => pderiv3 a (fun w => F w k) z) (q_c s)) s := by
          have hc := HasFDerivAt.comp_hasDerivAt (f := q_c) s hJa_d.hasFDerivAt hsp.2.2.2.1
          rwa [fderiv_real_apply_eq_sum_pderiv3 hJa_d (v_c s)] at hc
        exact (hsp.2.2.2.2 a).mul hJa_comp
      have hsum_d := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
        (A := fun (a : Fin 3) (τ : ℝ) => v_c τ a * pderiv3 a (fun w => F w k) (q_c τ))
        fun a _ => hterm_d a
      have hfn_eq :
          (∑ a : Fin 3, fun τ : ℝ => v_c τ a * pderiv3 a (fun w => F w k) (q_c τ)) =
            fun τ : ℝ => (V_c τ) k := by
        ext τ
        simp only [Finset.sum_apply]
        exact (hdfF_coord (unitSphere2_subset_shellO_S2 (hx0.2 τ).1) (v_c τ) k).symm
      rw [hfn_eq] at hsum_d
      have hkos_ab : ∀ b a : Fin 3,
          pderiv3 b (fun z => pderiv3 a (fun w => F w k) z) (q_c s) =
            (∑ r : Fin 3, pderiv3 r (fun w => F w k) (q_c s) *
              christoffel3 (cylMetricMat3 g ι) (q_c s) r b a) -
            (∑ c : Fin 3, ∑ d : Fin 3,
              christoffel3 (cylMetricMat3 g ι) (Q_c s) k c d *
                pderiv3 b (fun w => F w c) (q_c s) *
                pderiv3 a (fun w => F w d) (q_c s)) := fun b a =>
        koszul_3d_pullback_pde isOpen_shellO_S2 isOpen_shellO_S2
          (contDiffOn_cylMetricMat3_entry hData)
          (fun y hy => cylMetricMat3_isSymm hData (hsh_nz y hy))
          (fun y hy => cylMetricMat3_det_ne_zero hData (hsh_nz y hy))
          hF_sm hF_maps
          (fun z hz => cylMetricMat3_isSymm hData (hsh_nz z hz))
          (fun z hz => cylMetricMat3_det_ne_zero hData (hsh_nz z hz))
          hF_iso hqs_sh k b a
      have hQs_norm : ‖Q_c s‖ = 1 := hF_S2 hsp.1
      have hVc_exp : ∀ c : Fin 3,
          V_c s c = ∑ b : Fin 3, v_c s b * pderiv3 b (fun w => F w c) (q_c s) :=
        fun c => hdfF_coord hqs_sh (v_c s) c
      have hval_eq :
          (∑ a : Fin 3,
            ((-(∑ i : Fin 3, ∑ j : Fin 3,
                christoffel3 (cylMetricMat3 g ι) (q_c s) a i j * v_c s i * v_c s j)) *
              pderiv3 a (fun w => F w k) (q_c s) +
             v_c s a * (∑ b : Fin 3, v_c s b *
              pderiv3 b (fun z => pderiv3 a (fun w => F w k) z) (q_c s)))) =
          (cylRestoredAccel3 g ι (Q_c s) (V_c s)) k := by
        unfold cylRestoredAccel3
        simp only [WithLp.equiv_symm_apply, hQs_norm, Real.log_one, zero_mul, sub_zero]
        simp_rw [hkos_ab, hVc_exp]
        simp only [Fin.sum_univ_three]
        ring
      rwa [hval_eq] at hsum_d
    have hV_d : HasDerivAt V_c (cylRestoredAccel3 g ι (Q_c s) (V_c s)) s := by
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 3)))
        (A := fun (k : Fin 3) (τ : ℝ) => ((V_c τ) k) • basisVec3 k)
        fun k _ => (hV_coord k).smul_const (basisVec3 k)
      have hf : (∑ k : Fin 3, fun τ : ℝ => ((V_c τ) k) • basisVec3 k) = V_c := by
        ext τ m; fin_cases m <;> simp [Finset.sum_apply, Fin.sum_univ_three, basisVec3]
      have hf' : (∑ k : Fin 3, ((cylRestoredAccel3 g ι (Q_c s) (V_c s)) k) • basisVec3 k) =
          cylRestoredAccel3 g ι (Q_c s) (V_c s) :=
        (vec3_eq_sum_basis _).symm
      rwa [hf, hf'] at hs
    have hp := hasDerivAt_pack6 hQ_d hV_d
    dsimp only [γ₂, cylRestoredVecField6]
    rw [fst6_pack6, snd6_pack6]
    exact hp
  let a : ℝ := min (-1) (t - 1)
  let b : ℝ := max 1 (t + 1)
  have h0_ab : (0 : ℝ) ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
     lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
  have ht_ab : t ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
     lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hinit : γ₁ 0 = γ₂ 0 := by
    dsimp [γ₁, γ₂, Q_c, V_c, q_c, v_c]
    rw [hΦ6_zero _ hx1_mem, hΦ6_zero _ hx0.1, fst6_pack6, snd6_pack6]
  exact ode_solution_unique_on_Ioo hOpen_Uinv (hF6_sm.of_le (by simp)) h0_ab
    (fun s _ => ⟨hΦ6_mem s _ hx1_mem, hΦ6_ode s _ hx1_mem⟩)
    (fun s _ => ⟨hγ₂_mem s, hγ₂_ode s⟩) hinit ht_ab

/-! ### Part 3: Clairaut Conservation, 2D Intrinsic Oriented Normal `spherePerp3`, Local `Vec3` Surjectivity, and Pole-to-Pole Meridian Decomposition -/

/-- **3D Clairaut Conservation Along Sphere Geodesics (`0 sorry`)**:
If `Φ_tilde : ℝ → Vec3 → Vec3` is a `C^∞` flow on `univ ×ˢ shellO_S2` with generator `Z_rad` on
`shellO_S2` (`Φ_tilde 0 q = q`, `(d/dθ)|_{θ=0} Φ_tilde θ q = Z_rad q`) such that each `Φ_tilde θ`
is a 3D `cylMetricMat3`-isometry on `shellO_S2`, then along every smooth curve `(q(t), v(t))` in
`unitSphere2` solving `q'(t) = v(t)` and `v'(t)^k = -∑_{i, j} Γ^k_{ij}(q t) v(t)^i v(t)^j`,
the inner product `bilin3 (cylMetricMat3 g ι (q t)) (Z_rad (q t)) (v t)` has zero derivative for
every `t ∈ ℝ` (and is therefore constant on `ℝ`). -/
lemma clairaut_conservation_along_sphere_geodesic
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (_hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_deriv0 : ∀ q ∈ shellO_S2, HasDerivAt (fun θ => Φ_tilde θ q) (Z_rad q) 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    {q_c v_c : ℝ → Vec3}
    (hq_S2 : ∀ t : ℝ, q_c t ∈ unitSphere2)
    (hq_d : ∀ t : ℝ, HasDerivAt q_c (v_c t) t)
    (hv_d : ∀ (t : ℝ) (k : Fin 3),
      HasDerivAt (fun s => (v_c s) k)
        (-(∑ i : Fin 3, ∑ j : Fin 3,
          christoffel3 (cylMetricMat3 g ι) (q_c t) k i j * v_c t i * v_c t j)) t)
    (t : ℝ) :
    HasDerivAt (fun s => bilin3 (cylMetricMat3 g ι (q_c s)) (Z_rad (q_c s)) (v_c s)) 0 t := by
  have hsh_nz : ∀ z ∈ shellO_S2, z ≠ 0 := by
    intro z hz h0; have h1 : (1 / 2 : ℝ) < ‖z‖ := hz.1; rw [h0, norm_zero] at h1; norm_num at h1
  -- Step 1: Quadratic Killing identity at q := q_c t, v := v_c t by differentiating hΦ_iso wrt θ at 0
  let q := q_c t
  let v := v_c t
  have hq_sh : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hq_S2 t)
  have hq_ne : q ≠ 0 := hsh_nz q hq_sh
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := fun θ =>
    hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨trivial, hz⟩)
  -- Commute ∂_θ|_{θ=0} with fderiv ℝ (Φ_tilde θ) q v via symmetry of 2nd derivatives of uncurry Φ_tilde
  have hdfΦ_0 : fderiv ℝ (Φ_tilde 0) q v = v := by
    have hev : Φ_tilde 0 =ᶠ[𝓝 q] (id : Vec3 → Vec3) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hq_sh] with z hz
      exact hΦ_zero z hz
    rw [congr_arg (fun L => L v) (hev.fderiv_eq (𝕜 := ℝ)), fderiv_id]; rfl
  have hdfΦ_deriv0 : ∀ k : Fin 3,
      HasDerivAt (fun θ : ℝ => (fderiv ℝ (Φ_tilde θ) q v) k) ((fderiv ℝ Z_rad q v) k) 0 := by
    intro k
    let Ψk : ℝ × Vec3 → ℝ := fun p => (Φ_tilde p.1 p.2) k
    have hΨk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψk ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hΦ_sm
    have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ shellO_S2) := isOpen_univ.prod isOpen_shellO_S2
    have h0q_mem : ((0 : ℝ), q) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hq_sh⟩
    have hΨk_c2 : ContDiffAt ℝ 2 Ψk (0, q) :=
      (hΨk_sm.contDiffAt (hopen_prod.mem_nhds h0q_mem)).of_le (by simp)
    have hΨk_df_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψk) ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      hΨk_sm.fderiv_of_isOpen hopen_prod (by simp)
    have hdir_v_eq : ∀ θ : ℝ, fderiv ℝ Ψk (θ, q) (0, v) = (fderiv ℝ (Φ_tilde θ) q v) k := by
      intro θ
      have hθq_mem : (θ, q) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hq_sh⟩
      have h1 : DifferentiableAt ℝ Ψk (θ, q) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds hθq_mem)).differentiableAt (by simp)
      have hins : HasFDerivAt (fun z : Vec3 => (θ, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) q :=
        (hasFDerivAt_const θ q).prodMk (hasFDerivAt_id q)
      have hcomp := h1.hasFDerivAt.comp q hins
      have hΦd : DifferentiableAt ℝ (Φ_tilde θ) q :=
        ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hΦd.hasFDerivAt
      have heq_fn : (Ψk ∘ fun z : Vec3 => (θ, z)) =
          ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘ Φ_tilde θ) := rfl
      rw [heq_fn] at hcomp
      have hu := congr_arg (fun L => L v) (hcomp.unique hproj)
      exact hu
    have hdir_θ_eq :
        (fun z : Vec3 => fderiv ℝ Ψk (0, z) (1, 0)) =ᶠ[𝓝 q] fun z : Vec3 => Z_rad z k := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hq_sh] with z hz
      have h0z_mem : ((0 : ℝ), z) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hz⟩
      have h1 : DifferentiableAt ℝ Ψk (0, z) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds h0z_mem)).differentiableAt (by simp)
      have hins : HasDerivAt (fun θ : ℝ => (θ, z)) (1, (0 : Vec3)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (θ, z)) 0 h1.hasFDerivAt hins
      have hz_d := hasDerivAt_vec3_coord (hΦ_deriv0 z hz) k
      exact hcomp.unique hz_d
    have hd_θ_of_v : HasDerivAt (fun θ : ℝ => fderiv ℝ Ψk (θ, q) (0, v))
        (fderiv ℝ (fderiv ℝ Ψk) (0, q) (1, 0) (0, v)) 0 := by
      have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψk) (0, q) :=
        (hΨk_df_sm.contDiffAt (hopen_prod.mem_nhds h0q_mem)).differentiableAt (by simp)
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), v)).hasFDerivAt.comp (0, q) hd1.hasFDerivAt
      have hins : HasDerivAt (fun θ : ℝ => (θ, q)) (1, (0 : Vec3)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
      exact HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => (θ, q)) 0 hd2 hins
    have hd_v_of_θ : fderiv ℝ (fun z : Vec3 => Z_rad z k) q v =
        fderiv ℝ (fderiv ℝ Ψk) (0, q) (0, v) (1, 0) := by
      rw [congr_arg (fun L => L v) (hdir_θ_eq.symm.fderiv_eq (𝕜 := ℝ))]
      have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψk) (0, q) :=
        (hΨk_df_sm.contDiffAt (hopen_prod.mem_nhds h0q_mem)).differentiableAt (by simp)
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp
        (0, q) hd1.hasFDerivAt
      have hins : HasFDerivAt (fun z : Vec3 => ((0 : ℝ), z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) q :=
        (hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_id q)
      have hc := hd2.comp q hins
      exact congr_arg (fun L => L v) hc.fderiv
    have hZd : DifferentiableAt ℝ Z_rad q :=
      (hZ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
    have hZk_eq : (fderiv ℝ Z_rad q v) k = fderiv ℝ (fun z : Vec3 => Z_rad z k) q v := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hZd.hasFDerivAt
      exact (congr_arg (fun L => L v) hc.fderiv).symm
    have hsymm := hΨk_c2.isSymmSndFDerivAt (by norm_num) (1, (0 : Vec3)) ((0 : ℝ), v)
    have hfn : (fun θ : ℝ => fderiv ℝ Ψk (θ, q) (0, v)) =
        fun θ : ℝ => (fderiv ℝ (Φ_tilde θ) q v) k := funext hdir_v_eq
    rw [hfn, hsymm, ← hd_v_of_θ, ← hZk_eq] at hd_θ_of_v
    exact hd_θ_of_v
  have hkill_quad :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (∑ σ : Fin 3, Z_rad q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * v i * v j) +
      2 * bilin3 (cylMetricMat3 g ι q) (fderiv ℝ Z_rad q v) v = 0 := by
    have hG_θ : ∀ i j : Fin 3,
        HasDerivAt (fun θ : ℝ => cylMetricMat3 g ι (Φ_tilde θ q) i j)
          (∑ σ : Fin 3, Z_rad q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) 0 := by
      intro i j
      have hGd : DifferentiableAt ℝ (fun z => cylMetricMat3 g ι z i j) q :=
        ((contDiffOn_cylMetricMat3_entry hData i j).contDiffAt
          (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun z => cylMetricMat3 g ι z i j)
          (fderiv ℝ (fun z => cylMetricMat3 g ι z i j) q) (Φ_tilde 0 q) := by
        rw [hΦ_zero q hq_sh]; exact hGd.hasFDerivAt
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun θ : ℝ => Φ_tilde θ q) 0 h1 (hΦ_deriv0 q hq_sh)
      rwa [fderiv_real_apply_eq_sum_pderiv3 hGd (Z_rad q)] at hc
    have hterm_θ : ∀ i j : Fin 3,
        HasDerivAt
          (fun θ : ℝ => cylMetricMat3 g ι (Φ_tilde θ q) i j *
            (fderiv ℝ (Φ_tilde θ) q v) i * (fderiv ℝ (Φ_tilde θ) q v) j)
          (((∑ σ : Fin 3, Z_rad q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * v i +
            cylMetricMat3 g ι q i j * (fderiv ℝ Z_rad q v) i) * v j +
           cylMetricMat3 g ι q i j * v i * (fderiv ℝ Z_rad q v) j) 0 := by
      intro i j
      have hm := ((hG_θ i j).mul (hdfΦ_deriv0 i)).mul (hdfΦ_deriv0 j)
      change HasDerivAt
        (fun θ : ℝ => cylMetricMat3 g ι (Φ_tilde θ q) i j *
          (fderiv ℝ (Φ_tilde θ) q v) i * (fderiv ℝ (Φ_tilde θ) q v) j)
        (((∑ σ : Fin 3, Z_rad q σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) *
            (fderiv ℝ (Φ_tilde 0) q v) i +
          cylMetricMat3 g ι (Φ_tilde 0 q) i j * (fderiv ℝ Z_rad q v) i) *
            (fderiv ℝ (Φ_tilde 0) q v) j +
         cylMetricMat3 g ι (Φ_tilde 0 q) i j * (fderiv ℝ (Φ_tilde 0) q v) i *
          (fderiv ℝ Z_rad q v) j) 0 at hm
      rwa [hΦ_zero q hq_sh, hdfΦ_0] at hm
    have hsum_θ := HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun i _ =>
      HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun j _ => hterm_θ i j
    have hconst_fn :
        (∑ i : Fin 3, ∑ j : Fin 3, fun θ : ℝ =>
          cylMetricMat3 g ι (Φ_tilde θ q) i j *
            (fderiv ℝ (Φ_tilde θ) q v) i * (fderiv ℝ (Φ_tilde θ) q v) j) =
        fun _ : ℝ => bilin3 (cylMetricMat3 g ι q) v v := by
      ext θ
      simp only [Finset.sum_apply]
      exact hΦ_iso θ q hq_sh v v
    rw [hconst_fn] at hsum_θ
    have hzero_eq := hsum_θ.unique (hasDerivAt_const 0 (bilin3 (cylMetricMat3 g ι q) v v))
    have hSymm_q := cylMetricMat3_isSymm hData hq_ne
    have hGs_q : ∀ i j : Fin 3, cylMetricMat3 g ι q j i = cylMetricMat3 g ι q i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm_q i) j
    unfold bilin3 at hzero_eq ⊢
    simp only [Fin.sum_univ_three, hGs_q 1 0, hGs_q 2 0, hGs_q 2 1] at hzero_eq ⊢
    linarith
  -- Step 2: Differentiate bilin3 (cylMetricMat3 g ι (q_c s)) (Z_rad (q_c s)) (v_c s) at s = t
  have hG_s : ∀ i j : Fin 3,
      HasDerivAt (fun s : ℝ => cylMetricMat3 g ι (q_c s) i j)
        (∑ σ : Fin 3, v σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) t := by
    intro i j
    have hGd : DifferentiableAt ℝ (fun z => cylMetricMat3 g ι z i j) q :=
      ((contDiffOn_cylMetricMat3_entry hData i j).contDiffAt
        (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
    have hc := HasFDerivAt.comp_hasDerivAt (f := q_c) t hGd.hasFDerivAt (hq_d t)
    rwa [fderiv_real_apply_eq_sum_pderiv3 hGd v] at hc
  have hZ_s : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ => Z_rad (q_c s) i) ((fderiv ℝ Z_rad q v) i) t := by
    intro i
    have hZd : DifferentiableAt ℝ Z_rad q :=
      (hZ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
    exact hasDerivAt_vec3_coord (HasFDerivAt.comp_hasDerivAt (f := q_c) t hZd.hasFDerivAt (hq_d t)) i
  have hterm_s : ∀ i j : Fin 3,
      HasDerivAt (fun s : ℝ => cylMetricMat3 g ι (q_c s) i j * Z_rad (q_c s) i * v_c s j)
        (((∑ σ : Fin 3, v σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * Z_rad q i +
          cylMetricMat3 g ι q i j * (fderiv ℝ Z_rad q v) i) * v j +
         cylMetricMat3 g ι q i j * Z_rad q i *
          (-(∑ a : Fin 3, ∑ b : Fin 3,
            christoffel3 (cylMetricMat3 g ι) q j a b * v a * v b))) t :=
    fun i j => ((hG_s i j).mul (hZ_s i)).mul (hv_d t j)
  have hsum_s := HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun i _ =>
    HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun j _ => hterm_s i j
  have hfn_s :
      (∑ i : Fin 3, ∑ j : Fin 3, fun s : ℝ =>
        cylMetricMat3 g ι (q_c s) i j * Z_rad (q_c s) i * v_c s j) =
      fun s : ℝ => bilin3 (cylMetricMat3 g ι (q_c s)) (Z_rad (q_c s)) (v_c s) := by
    ext s; simp [Finset.sum_apply, bilin3]
  rw [hfn_s] at hsum_s
  have hSymm_q := cylMetricMat3_isSymm hData hq_ne
  have hdet_q := cylMetricMat3_det_ne_zero hData hq_ne
  have hlow := fun i a b => sum_mul_christoffel3_eq hSymm_q hdet_q i a b
  have hpGs_q : ∀ σ c d : Fin 3,
      pderiv3 σ (fun z => cylMetricMat3 g ι z d c) q =
        pderiv3 σ (fun z => cylMetricMat3 g ι z c d) q := by
    intro σ c d
    have hev : (fun z => cylMetricMat3 g ι z d c) =ᶠ[𝓝 q]
        fun z => cylMetricMat3 g ι z c d := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hq_sh] with z hz
      simpa [Matrix.transpose_apply] using
        congr_fun (congr_fun (cylMetricMat3_isSymm hData (hsh_nz z hz)) c) d
    unfold pderiv3
    exact congr_arg (fun L => L (basisVec3 σ)) (hev.fderiv_eq (𝕜 := ℝ))
  have hval_zero :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (((∑ σ : Fin 3, v σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * Z_rad q i +
          cylMetricMat3 g ι q i j * (fderiv ℝ Z_rad q v) i) * v j +
         cylMetricMat3 g ι q i j * Z_rad q i *
          (-(∑ a : Fin 3, ∑ b : Fin 3,
            christoffel3 (cylMetricMat3 g ι) q j a b * v a * v b)))) = 0 := by
    have hchr_rewrite :
        (∑ i : Fin 3, ∑ j : Fin 3,
          cylMetricMat3 g ι q i j * Z_rad q i *
            (-(∑ a : Fin 3, ∑ b : Fin 3,
              christoffel3 (cylMetricMat3 g ι) q j a b * v a * v b))) =
        -(∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          Z_rad q i * v a * v b *
            (∑ j : Fin 3, cylMetricMat3 g ι q i j *
              christoffel3 (cylMetricMat3 g ι) q j a b)) := by
      simp only [Fin.sum_univ_three]; ring
    have hexp :
        (∑ i : Fin 3, ∑ j : Fin 3,
          (((∑ σ : Fin 3, v σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * Z_rad q i +
            cylMetricMat3 g ι q i j * (fderiv ℝ Z_rad q v) i) * v j +
           cylMetricMat3 g ι q i j * Z_rad q i *
            (-(∑ a : Fin 3, ∑ b : Fin 3,
              christoffel3 (cylMetricMat3 g ι) q j a b * v a * v b)))) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((∑ σ : Fin 3, v σ * pderiv3 σ (fun z => cylMetricMat3 g ι z i j) q) * Z_rad q i +
           cylMetricMat3 g ι q i j * (fderiv ℝ Z_rad q v) i) * v j) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          cylMetricMat3 g ι q i j * Z_rad q i *
            (-(∑ a : Fin 3, ∑ b : Fin 3,
              christoffel3 (cylMetricMat3 g ι) q j a b * v a * v b))) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hexp, hchr_rewrite]
    simp_rw [hlow]
    unfold bilin3 at hkill_quad
    simp only [Fin.sum_univ_three,
      hpGs_q 0 1 0, hpGs_q 0 2 0, hpGs_q 0 2 1,
      hpGs_q 1 1 0, hpGs_q 1 2 0, hpGs_q 1 2 1,
      hpGs_q 2 1 0, hpGs_q 2 2 0, hpGs_q 2 2 1] at hkill_quad ⊢
    linarith
  rwa [hval_zero] at hsum_s

/-- Orthonormal expansion of any tangent vector `u ∈ T_q S²` in a `γ_ι(q)`-orthonormal tangent
basis `(f₁, f₂)` (`0 sorry`). -/
lemma tangent_eq_orthonormal_expansion
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (_hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q f₁ f₂ u : Vec3} (hq : q ∈ unitSphere2)
    (hqf₁ : @inner ℝ Vec3 _ q f₁ = 0) (hqf₂ : @inner ℝ Vec3 _ q f₂ = 0)
    (hf₁ : bilin3 (cylMetricMat3 g ι q) f₁ f₁ = 1)
    (hf₂ : bilin3 (cylMetricMat3 g ι q) f₂ f₂ = 1)
    (hf₁₂ : bilin3 (cylMetricMat3 g ι q) f₁ f₂ = 0)
    (hqu : @inner ℝ Vec3 _ q u = 0) :
    u = (bilin3 (cylMetricMat3 g ι q) u f₁) • f₁ +
        (bilin3 (cylMetricMat3 g ι q) u f₂) • f₂ := by
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 : ‖q‖ = 1 := hq; rw [h0, norm_zero] at h1; norm_num at h1
  have hSymm := cylMetricMat3_isSymm _hData hq_ne
  have hbilin_comm : ∀ a b : Vec3,
      bilin3 (cylMetricMat3 g ι q) b a = bilin3 (cylMetricMat3 g ι q) a b := by
    intro a b
    unfold bilin3
    have hs : ∀ i j : Fin 3, cylMetricMat3 g ι q j i = cylMetricMat3 g ι q i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
    simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
    ring
  have hf₂₁ : bilin3 (cylMetricMat3 g ι q) f₂ f₁ = 0 := by rw [hbilin_comm, hf₁₂]
  have hindep : ∀ a₁ a₂ : ℝ, a₁ • f₁ + a₂ • f₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
    intro a₁ a₂ h0
    have hc₁ := congr_arg (fun w => bilin3 (cylMetricMat3 g ι q) w f₁) h0
    have hc₂ := congr_arg (fun w => bilin3 (cylMetricMat3 g ι q) w f₂) h0
    have hzero1 : bilin3 (cylMetricMat3 g ι q) 0 f₁ = 0 := by unfold bilin3; simp
    have hzero2 : bilin3 (cylMetricMat3 g ι q) 0 f₂ = 0 := by unfold bilin3; simp
    rw [bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁, hf₂₁, hzero1] at hc₁
    rw [bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁₂, hf₂, hzero2] at hc₂
    exact ⟨by linarith, by linarith⟩
  rcases tangent_vec3_mem_span_of_lin_indep hq hqf₁ hqf₂ hqu hindep with ⟨c₁, c₂, hspan⟩
  have hc₁ : bilin3 (cylMetricMat3 g ι q) u f₁ = c₁ := by
    rw [hspan, bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁, hf₂₁]; ring
  have hc₂ : bilin3 (cylMetricMat3 g ι q) u f₂ = c₂ := by
    rw [hspan, bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁₂, hf₂]; ring
  rw [hc₁, hc₂, ← hspan]

/-- Raw Gram-Schmidt orthogonalization of `crossVec3 q v` against `v` wrt `cylMetricMat3 g ι q`. -/
def perpRaw3 (g : Sym2Field4) (ι : Vec3 → Vec4) (q v : Vec3) : Vec3 :=
  crossVec3 q v - (bilin3 (cylMetricMat3 g ι q) (crossVec3 q v) v) • v

/-- Oriented `γ_ι(q)`-unit normal `J_⊥(q, v)` to `(q, v) ∈ UT S²` with sign `ε_or ∈ {1, -1}`. -/
def spherePerp3 (g : Sym2Field4) (ι : Vec3 → Vec4) (ε_or : ℝ) (q v : Vec3) : Vec3 :=
  (ε_or * (Real.sqrt (bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q v) (perpRaw3 g ι q v)))⁻¹) •
    perpRaw3 g ι q v

lemma spherePerp3_orthonormal
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {ε_or : ℝ} (hε : ε_or ^ 2 = 1)
    {q v : Vec3} (hq : q ∈ unitSphere2) (hqv : @inner ℝ Vec3 _ q v = 0)
    (hv : bilin3 (cylMetricMat3 g ι q) v v = 1) :
    0 < bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q v) (perpRaw3 g ι q v) ∧
    @inner ℝ Vec3 _ q (spherePerp3 g ι ε_or q v) = 0 ∧
    bilin3 (cylMetricMat3 g ι q) (spherePerp3 g ι ε_or q v) v = 0 ∧
    bilin3 (cylMetricMat3 g ι q) v (spherePerp3 g ι ε_or q v) = 0 ∧
    bilin3 (cylMetricMat3 g ι q) (spherePerp3 g ι ε_or q v) (spherePerp3 g ι ε_or q v) = 1 ∧
    spherePerp3 g ι ε_or q (-v) = - spherePerp3 g ι ε_or q v := by
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 : ‖q‖ = 1 := hq; rw [h0, norm_zero] at h1; norm_num at h1
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : bilin3 (cylMetricMat3 g ι q) 0 0 = 0 := by unfold bilin3; simp
    rw [h0, h1] at hv; norm_num at hv
  have hSymm := cylMetricMat3_isSymm hData hq_ne
  have hbilin_comm : ∀ a b : Vec3,
      bilin3 (cylMetricMat3 g ι q) b a = bilin3 (cylMetricMat3 g ι q) a b := by
    intro a b
    unfold bilin3
    have hs : ∀ i j : Fin 3, cylMetricMat3 g ι q j i = cylMetricMat3 g ι q i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
    simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
    ring
  have hqw : @inner ℝ Vec3 _ q (crossVec3 q v) = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
  have hvw : @inner ℝ Vec3 _ v (crossVec3 q v) = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two]; ring
  have hq_norm_sq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have h1 : @inner ℝ Vec3 _ q q = 1 := by
      have hn : ‖q‖ = 1 := hq
      rw [real_inner_self_eq_norm_sq, hn]; norm_num
    rw [vec3_inner_eq_sum] at h1; simp only [Fin.sum_univ_three] at h1; linarith
  have hw_sq : @inner ℝ Vec3 _ (crossVec3 q v) (crossVec3 q v) = @inner ℝ Vec3 _ v v := by
    have hqv' := hqv
    rw [vec3_inner_eq_sum] at hqv' ⊢
    rw [vec3_inner_eq_sum v v]
    simp only [Fin.sum_univ_three, crossVec3, mkVec3_zero, mkVec3_one, mkVec3_two] at hqv' ⊢
    linear_combination ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) * hq_norm_sq -
      (q 0 * v 0 + q 1 * v 1 + q 2 * v 2) * hqv'
  have hraw_ne : perpRaw3 g ι q v ≠ 0 := by
    intro h0
    have heq : crossVec3 q v = (bilin3 (cylMetricMat3 g ι q) (crossVec3 q v) v) • v :=
      sub_eq_zero.mp h0
    have hin := congr_arg (fun u => @inner ℝ Vec3 _ u (crossVec3 q v)) heq
    rw [hw_sq, real_inner_smul_left, hvw, mul_zero] at hin
    exact hv_ne (inner_self_eq_zero.mp hin)
  have hraw_pos : 0 < bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q v) (perpRaw3 g ι q v) :=
    bilin3_cylMetricMat3_pos hData hq_ne hraw_ne
  have hq_raw : @inner ℝ Vec3 _ q (perpRaw3 g ι q v) = 0 := by
    dsimp [perpRaw3]
    rw [inner_sub_right, real_inner_smul_right, hqw, hqv, mul_zero, sub_zero]
  have hraw_v : bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q v) v = 0 := by
    dsimp [perpRaw3]
    have hsub : crossVec3 q v - (bilin3 (cylMetricMat3 g ι q) (crossVec3 q v) v) • v =
        crossVec3 q v + (-(bilin3 (cylMetricMat3 g ι q) (crossVec3 q v) v)) • v := by
      rw [neg_smul, ← sub_eq_add_neg]
    rw [hsub, bilin3_add_left, bilin3_smul_left, hv]
    ring
  let N := bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q v) (perpRaw3 g ι q v)
  have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hraw_pos).ne'
  have hq_perp : @inner ℝ Vec3 _ q (spherePerp3 g ι ε_or q v) = 0 := by
    dsimp [spherePerp3]
    rw [real_inner_smul_right, hq_raw, mul_zero]
  have hperp_v : bilin3 (cylMetricMat3 g ι q) (spherePerp3 g ι ε_or q v) v = 0 := by
    dsimp [spherePerp3]
    rw [bilin3_smul_left, hraw_v, mul_zero]
  have hv_perp : bilin3 (cylMetricMat3 g ι q) v (spherePerp3 g ι ε_or q v) = 0 := by
    rw [hbilin_comm]; exact hperp_v
  have hperp_sq :
      bilin3 (cylMetricMat3 g ι q) (spherePerp3 g ι ε_or q v) (spherePerp3 g ι ε_or q v) = 1 := by
    dsimp [spherePerp3]
    rw [bilin3_smul_left, bilin3_smul_right]
    change (ε_or * (Real.sqrt N)⁻¹) * ((ε_or * (Real.sqrt N)⁻¹) * N) = 1
    have hN_eq : N = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hraw_pos.le).symm
    have h1 : (ε_or * (Real.sqrt N)⁻¹) * ((ε_or * (Real.sqrt N)⁻¹) * (Real.sqrt N) ^ 2) =
        ε_or ^ 2 * ((Real.sqrt N)⁻¹ * Real.sqrt N) ^ 2 := by ring
    nth_rw 3 [hN_eq]
    rw [h1, hε, inv_mul_cancel₀ hsqrt_ne]
    norm_num
  have hperp_neg : spherePerp3 g ι ε_or q (-v) = - spherePerp3 g ι ε_or q v := by
    have hcross_neg : crossVec3 q (-v) = - crossVec3 q v := by
      ext i; fin_cases i <;> simp [crossVec3, mkVec3] <;> ring
    have hbilin_neg :
        bilin3 (cylMetricMat3 g ι q) (crossVec3 q (-v)) (-v) =
          bilin3 (cylMetricMat3 g ι q) (crossVec3 q v) v := by
      have h1 : - crossVec3 q v = (-1 : ℝ) • crossVec3 q v := (neg_one_smul ℝ _).symm
      have h2 : -v = (-1 : ℝ) • v := (neg_one_smul ℝ _).symm
      rw [hcross_neg, h1, h2, bilin3_smul_left, bilin3_smul_right]
      ring
    have hraw_neg : perpRaw3 g ι q (-v) = - perpRaw3 g ι q v := by
      dsimp [perpRaw3]
      rw [hbilin_neg, hcross_neg, smul_neg]
      abel
    have hN_neg :
        bilin3 (cylMetricMat3 g ι q) (perpRaw3 g ι q (-v)) (perpRaw3 g ι q (-v)) = N := by
      have h1 : - perpRaw3 g ι q v = (-1 : ℝ) • perpRaw3 g ι q v := (neg_one_smul ℝ _).symm
      rw [hraw_neg, h1, bilin3_smul_left, bilin3_smul_right]
      dsimp [N]; ring
    dsimp [spherePerp3]
    rw [hN_neg, hraw_neg, smul_neg]
  exact ⟨hraw_pos, hq_perp, hperp_v, hv_perp, hperp_sq, hperp_neg⟩

/-- **Orientation Invariance of `spherePerp3` Under Connected `SO(2)` Isometry Flow `Φ_tilde` (`0 sorry`)**:
For every `θ ∈ ℝ` and `(q, v) ∈ UT S²`,
`fderiv ℝ (Φ_tilde θ) q (spherePerp3 g ι ε_or q v) =
  spherePerp3 g ι ε_or (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v)`. -/
lemma spherePerp3_equivariant_of_connected_isometry_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ z ∈ shellO_S2, Φ_tilde 0 z = z)
    (hΦ_tan : ∀ θ : ℝ, ∀ {z u : Vec3}, z ∈ unitSphere2 → @inner ℝ Vec3 _ z u = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ z) (fderiv ℝ (Φ_tilde θ) z u) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ z ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ z))
        (fderiv ℝ (Φ_tilde θ) z u) (fderiv ℝ (Φ_tilde θ) z w) =
        bilin3 (cylMetricMat3 g ι z) u w)
    {ε_or : ℝ} (hε : ε_or ^ 2 = 1)
    {q v : Vec3} (hq : q ∈ unitSphere2) (hqv : @inner ℝ Vec3 _ q v = 0)
    (hv : bilin3 (cylMetricMat3 g ι q) v v = 1) (θ : ℝ) :
    fderiv ℝ (Φ_tilde θ) q (spherePerp3 g ι ε_or q v) =
      spherePerp3 g ι ε_or (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) := by
  have hq_sh := unitSphere2_subset_shellO_S2 hq
  have hJ0 := spherePerp3_orthonormal hData hε hq hqv hv
  let J₀ := spherePerp3 g ι ε_or q v
  let q_θ : ℝ → Vec3 := fun s => Φ_tilde s q
  let v_θ : ℝ → Vec3 := fun s => fderiv ℝ (Φ_tilde s) q v
  let w_θ : ℝ → Vec3 := fun s => fderiv ℝ (Φ_tilde s) q J₀
  let J_θ : ℝ → Vec3 := fun s => spherePerp3 g ι ε_or (q_θ s) (v_θ s)
  have hv_θ_unit : ∀ s : ℝ,
      q_θ s ∈ unitSphere2 ∧ @inner ℝ Vec3 _ (q_θ s) (v_θ s) = 0 ∧
      bilin3 (cylMetricMat3 g ι (q_θ s)) (v_θ s) (v_θ s) = 1 := fun s =>
    ⟨hΦ_S2 s hq, hΦ_tan s hq hqv, by rw [hΦ_iso s q hq_sh v v, hv]⟩
  have hw_θ_exp : ∀ s : ℝ,
      w_θ s = (bilin3 (cylMetricMat3 g ι (q_θ s)) (w_θ s) (J_θ s)) • J_θ s := by
    intro s
    rcases hv_θ_unit s with ⟨hqs, hqvs, hvs⟩
    have hJs := spherePerp3_orthonormal hData hε hqs hqvs hvs
    have hqws : @inner ℝ Vec3 _ (q_θ s) (w_θ s) = 0 := hΦ_tan s hq hJ0.2.1
    have hexp := tangent_eq_orthonormal_expansion hData hqs hqvs hJs.2.1 hvs hJs.2.2.2.2.1
      hJs.2.2.2.1 hqws
    have hwv : bilin3 (cylMetricMat3 g ι (q_θ s)) (w_θ s) (v_θ s) = 0 := by
      rw [hΦ_iso s q hq_sh J₀ v, hJ0.2.2.1]
    rw [hwv, zero_smul, zero_add] at hexp
    exact hexp
  let κ : ℝ → ℝ := fun s => bilin3 (cylMetricMat3 g ι (q_θ s)) (w_θ s) (J_θ s)
  have hκ_sq : ∀ s : ℝ, κ s ^ 2 = 1 := by
    intro s
    rcases hv_θ_unit s with ⟨hqs, hqvs, hvs⟩
    have hJs := spherePerp3_orthonormal hData hε hqs hqvs hvs
    have hw_sq : bilin3 (cylMetricMat3 g ι (q_θ s)) (w_θ s) (w_θ s) = 1 := by
      rw [hΦ_iso s q hq_sh J₀ J₀, hJ0.2.2.2.2.1]
    rw [hw_θ_exp s, bilin3_smul_left, bilin3_smul_right, hJs.2.2.2.2.1] at hw_sq
    dsimp [κ]; nlinarith [hw_sq]
  have hκ_0 : κ 0 = 1 := by
    have hev : Φ_tilde 0 =ᶠ[𝓝 q] (id : Vec3 → Vec3) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hq_sh] with z hz
      exact hΦ_zero z hz
    have hq0 : q_θ 0 = q := hΦ_zero q hq_sh
    have hv0 : v_θ 0 = v := by
      dsimp [v_θ]; rw [congr_arg (fun L => L v) (hev.fderiv_eq (𝕜 := ℝ)), fderiv_id]; rfl
    have hw0 : w_θ 0 = J₀ := by
      dsimp [w_θ]; rw [congr_arg (fun L => L J₀) (hev.fderiv_eq (𝕜 := ℝ)), fderiv_id]; rfl
    dsimp [κ, J_θ]
    rw [hq0, hv0, hw0]
    exact hJ0.2.2.2.2.1
  -- Continuity of κ on ℝ
  have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ shellO_S2) := isOpen_univ.prod isOpen_shellO_S2
  have hdir_cont : ∀ u : Vec3, Continuous (fun s : ℝ => fderiv ℝ (Φ_tilde s) q u) := by
    intro u
    have hcoord_cont : ∀ k : Fin 3,
        Continuous (fun s : ℝ => (fderiv ℝ (Φ_tilde s) q u) k) := by
      intro k
      let Ψk : ℝ × Vec3 → ℝ := fun p => (Φ_tilde p.1 p.2) k
      have hΨk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψk ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hΦ_sm
      have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => fderiv ℝ Ψk p (0, u))
          ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
        (hΨk_sm.fderiv_of_isOpen hopen_prod (by simp)).clm_apply contDiffOn_const
      have hsq_cont : Continuous (fun s : ℝ => (s, q)) := continuous_id.prodMk continuous_const
      have hcomp_cont : Continuous (fun s : ℝ => fderiv ℝ Ψk (s, q) (0, u)) :=
        hdf_sm.continuousOn.comp_continuous hsq_cont fun _ => ⟨trivial, hq_sh⟩
      refine hcomp_cont.congr fun s => ?_
      have hsq_mem : (s, q) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hq_sh⟩
      have h1 : DifferentiableAt ℝ Ψk (s, q) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds hsq_mem)).differentiableAt (by simp)
      have hins : HasFDerivAt (fun z : Vec3 => (s, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) q :=
        (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
      have hcomp := h1.hasFDerivAt.comp q hins
      have hΦt_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde s) shellO_S2 :=
        hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨trivial, hz⟩)
      have hΦd : DifferentiableAt ℝ (Φ_tilde s) q :=
        (hΦt_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt (by simp)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hΦd.hasFDerivAt
      exact congr_arg (fun L => L u) (hcomp.unique hproj)
    have hsum_c : Continuous (fun s : ℝ => ∑ k : Fin 3, ((fderiv ℝ (Φ_tilde s) q u) k) • basisVec3 k) :=
      continuous_finsetSum _ fun k _ => (hcoord_cont k).smul continuous_const
    exact hsum_c.congr fun s => (vec3_eq_sum_basis _).symm
  have hqθ_cont : Continuous q_θ :=
    hΦ_sm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨trivial, hq_sh⟩
  have hvθ_cont : Continuous v_θ := hdir_cont v
  have hwθ_cont : Continuous w_θ := hdir_cont J₀
  have hGθ_cont : ∀ i j : Fin 3, Continuous (fun s : ℝ => cylMetricMat3 g ι (q_θ s) i j) :=
    fun i j => (contDiffOn_cylMetricMat3_entry hData i j).continuousOn.comp_continuous hqθ_cont
      fun s => unitSphere2_subset_shellO_S2 (hΦ_S2 s hq)
  have hcross_cont : Continuous (fun s : ℝ => crossVec3 (q_θ s) (v_θ s)) := by
    have hc : ∀ k : Fin 3, Continuous (fun s : ℝ => (crossVec3 (q_θ s) (v_θ s)) k) := by
      intro k
      have hqk : ∀ m : Fin 3, Continuous (fun s : ℝ => q_θ s m) :=
        fun m => (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp hqθ_cont
      have hvk : ∀ m : Fin 3, Continuous (fun s : ℝ => v_θ s m) :=
        fun m => (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.comp hvθ_cont
      fin_cases k
      · exact ((hqk 1).mul (hvk 2)).sub ((hqk 2).mul (hvk 1))
      · exact ((hqk 2).mul (hvk 0)).sub ((hqk 0).mul (hvk 2))
      · exact ((hqk 0).mul (hvk 1)).sub ((hqk 1).mul (hvk 0))
    exact (continuous_finsetSum _ fun k _ => (hc k).smul continuous_const).congr
      fun s => (vec3_eq_sum_basis _).symm
  have hbilin_cont : ∀ {a_f b_f : ℝ → Vec3}, Continuous a_f → Continuous b_f →
      Continuous (fun s : ℝ => bilin3 (cylMetricMat3 g ι (q_θ s)) (a_f s) (b_f s)) := by
    intro a_f b_f ha hb
    unfold bilin3
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hGθ_cont i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ha)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hb)
  have hraw_cont : Continuous (fun s : ℝ => perpRaw3 g ι (q_θ s) (v_θ s)) :=
    hcross_cont.sub ((hbilin_cont hcross_cont hvθ_cont).smul hvθ_cont)
  have hJθ_cont : Continuous J_θ := by
    dsimp [J_θ, spherePerp3]
    refine (continuous_const.mul ((Real.continuous_sqrt.comp
      (hbilin_cont hraw_cont hraw_cont)).inv₀ fun s => ?_)).smul hraw_cont
    rcases hv_θ_unit s with ⟨hqs, hqvs, hvs⟩
    exact (Real.sqrt_pos.mpr (spherePerp3_orthonormal hData hε hqs hqvs hvs).1).ne'
  have hκ_cont : Continuous κ := hbilin_cont hwθ_cont hJθ_cont
  have hκ_eq_one : κ θ = 1 := by
    by_contra hne
    have hκ_neg : κ θ = -1 := by
      rcases sq_eq_one_iff.mp (hκ_sq θ) with h1 | hm1
      · exact False.elim (hne h1)
      · exact hm1
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (κ 0) (κ θ) := by
      rw [hκ_0, hκ_neg, Set.uIcc_of_ge (by norm_num)]
      exact ⟨by norm_num, by norm_num⟩
    rcases intermediate_value_uIcc hκ_cont.continuousOn h0_mem with ⟨s₀, _, hs₀⟩
    have hsq := hκ_sq s₀
    rw [hs₀] at hsq; norm_num at hsq
  have hexp_θ := hw_θ_exp θ
  dsimp only [w_θ, J_θ, q_θ, v_θ, J₀, κ] at hexp_θ hκ_eq_one
  rw [hκ_eq_one, one_smul] at hexp_θ
  exact hexp_θ

/-- **Shared `Vec3` Local Inverse-Function-Theorem Sphere Surjectivity Helper (`0 sorry`)**:
If `Ξ : Vec3 → Vec3` is `C^∞` on an open neighborhood `W₀` of `0`, maps `0 ↦ p_* ∈ unitSphere2`,
takes the radial-spherical form `Ξ w = (1 + w 0) • z(w)` with `z(w) ∈ unitSphere2` for `w ∈ W₀`,
and its derivative at `0` maps `(e₀, e₁, e₂)` to `(p_*, v₁, v₂)` where `v₁, v₂ ∈ T_{p_*} S²` are
nonzero and `γ_ι(p_*)`-orthogonal, then for every `ε > 0` there is an open neighborhood `V_* ⊆ Vec3`
of `p_*` such that every `q ∈ V_* ∩ unitSphere2` has the form `q = Ξ (mkVec3 0 w₁ w₂)` with
`w₁ ∈ Ioo (-ε) ε`, `w₂ ∈ Ioo (-ε) ε`, and `w₁ ^ 2 + w₂ ^ 2 < ε ^ 2`. -/
lemma local_vec3_sphere_surj_of_orthogonal_deriv
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {W₀ : Set Vec3} {Ξ : Vec3 → Vec3} {p₀ v₁ v₂ : Vec3}
    (hOpenW : IsOpen W₀) (h0_W : (0 : Vec3) ∈ W₀)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ W₀)
    (hp₀ : p₀ ∈ unitSphere2) (hΞ0 : Ξ 0 = p₀)
    (hΞ_rad : ∀ w ∈ W₀, |w 0| < 1 / 2 → ∃ z ∈ unitSphere2, Ξ w = (1 + w 0) • z)
    (hdf0 : fderiv ℝ Ξ 0 (basisVec3 0) = p₀)
    (hdf1 : fderiv ℝ Ξ 0 (basisVec3 1) = v₁)
    (hdf2 : fderiv ℝ Ξ 0 (basisVec3 2) = v₂)
    (hpv₁ : @inner ℝ Vec3 _ p₀ v₁ = 0)
    (hpv₂ : @inner ℝ Vec3 _ p₀ v₂ = 0)
    (hv₁_ne : v₁ ≠ 0) (hv₂_ne : v₂ ≠ 0)
    (hv₁₂ : bilin3 (cylMetricMat3 g ι p₀) v₁ v₂ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V₀ : Set Vec3, IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      ∀ q ∈ V₀, q ∈ unitSphere2 →
        ∃ w₁ w₂ : ℝ, w₁ ∈ Ioo (-ε) ε ∧ w₂ ∈ Ioo (-ε) ε ∧
          w₁ ^ 2 + w₂ ^ 2 < ε ^ 2 ∧ Ξ (mkVec3 0 w₁ w₂) = q := by
  let δ_r : ℝ := min (1 / 2) ε
  have hδ_pos : 0 < δ_r := lt_min (by norm_num) hε
  obtain ⟨V₀, hOpenV, hp_V, hV_pre⟩ :
      ∃ V₀ : Set Vec3, IsOpen V₀ ∧ p₀ ∈ V₀ ∧
        ∀ q ∈ V₀, ∃ w : Vec3, w ∈ W₀ ∧ ‖w‖ < δ_r ∧ Ξ w = q := by
    let L : Vec3 →L[ℝ] Vec3 := fderiv ℝ Ξ 0
    obtain ⟨L_inv, hleft, hright⟩ :
        ∃ L_inv : Vec3 →L[ℝ] Vec3, (∀ w : Vec3, L_inv (L w) = w) ∧ (∀ u : Vec3, L (L_inv u) = u) := by
      have hp_ne : p₀ ≠ 0 := by
        intro h0; have h1 : ‖p₀‖ = 1 := hp₀; rw [h0, norm_zero] at h1; norm_num at h1
      let Gp := cylMetricMat3 g ι p₀
      have hSymm := cylMetricMat3_isSymm hData hp_ne
      have hbilin_comm : ∀ a b : Vec3, bilin3 Gp b a = bilin3 Gp a b := by
        intro a b
        unfold bilin3
        have hs : ∀ i j : Fin 3, Gp j i = Gp i j := fun i j => by
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
        simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
        ring
      have hd₁_pos : 0 < bilin3 Gp v₁ v₁ := bilin3_cylMetricMat3_pos hData hp_ne hv₁_ne
      have hd₂_pos : 0 < bilin3 Gp v₂ v₂ := bilin3_cylMetricMat3_pos hData hp_ne hv₂_ne
      have hp_norm1 : ‖p₀‖ = 1 := hp₀
      have hpp : bilin3 Gp p₀ p₀ = 1 := by
        dsimp [Gp]
        rw [bilin3_cylMetricMat3_self_right hData.smooth_section hp_ne p₀,
            real_inner_self_eq_norm_sq, hp_norm1]
        norm_num
      have hp_v₁_G : bilin3 Gp p₀ v₁ = 0 := by
        dsimp [Gp]; rw [bilin3_cylMetricMat3_self_right hData.smooth_section hp_ne v₁, hpv₁, zero_div]
      have hp_v₂_G : bilin3 Gp p₀ v₂ = 0 := by
        dsimp [Gp]; rw [bilin3_cylMetricMat3_self_right hData.smooth_section hp_ne v₂, hpv₂, zero_div]
      have hL_apply : ∀ w : Vec3, L w = (w 0) • p₀ + (w 1) • v₁ + (w 2) • v₂ := by
        intro w
        conv_lhs => rw [vec3_eq_sum_basis w]
        simp only [Fin.sum_univ_three, map_add, map_smul]
        dsimp [L]
        rw [hdf0, hdf1, hdf2, add_assoc]
      let blin_to : Vec3 → Vec3 →L[ℝ] ℝ := fun z =>
        ∑ i : Fin 3, ∑ j : Fin 3, (Gp i j * z j) • EuclideanSpace.proj (𝕜 := ℝ) i
      have hblin_to : ∀ z u : Vec3, blin_to z u = bilin3 Gp u z := by
        intro z u
        have hev : ∀ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i) u = u i := fun _ => rfl
        dsimp [blin_to, bilin3]
        simp only [Fin.sum_univ_three, _root_.add_apply, _root_.smul_apply, hev, smul_eq_mul]
        ring
      let d₁ := bilin3 Gp v₁ v₁
      let d₂ := bilin3 Gp v₂ v₂
      let L_inv₀ : Vec3 →L[ℝ] Vec3 :=
        (blin_to p₀).smulRight (basisVec3 0) +
        (d₁⁻¹ • blin_to v₁).smulRight (basisVec3 1) +
        (d₂⁻¹ • blin_to v₂).smulRight (basisVec3 2)
      have hleft₀ : ∀ w : Vec3, L_inv₀ (L w) = w := by
        intro w
        have h0 : bilin3 Gp (L w) p₀ = w 0 := by
          rw [hbilin_comm, hL_apply w, bilin3_add_right, bilin3_add_right,
              bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, hpp, hp_v₁_G, hp_v₂_G]
          ring
        have h1 : bilin3 Gp (L w) v₁ = w 1 * d₁ := by
          rw [hL_apply w, bilin3_add_left, bilin3_add_left,
              bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
              hp_v₁_G, show bilin3 Gp v₁ v₁ = d₁ from rfl, hbilin_comm v₁ v₂, hv₁₂]
          ring
        have h2 : bilin3 Gp (L w) v₂ = w 2 * d₂ := by
          rw [hL_apply w, bilin3_add_left, bilin3_add_left,
              bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
              hp_v₂_G, hv₁₂, show bilin3 Gp v₂ v₂ = d₂ from rfl]
          ring
        ext i
        fin_cases i
        · simp [L_inv₀, hblin_to, h0, h1, h2, basisVec3]
        · simp [L_inv₀, hblin_to, h0, h1, h2, basisVec3]
          rw [← mul_assoc, mul_comm d₁⁻¹, mul_assoc, inv_mul_cancel₀ hd₁_pos.ne', mul_one]
        · simp [L_inv₀, hblin_to, h0, h1, h2, basisVec3]
          rw [← mul_assoc, mul_comm d₂⁻¹, mul_assoc, inv_mul_cancel₀ hd₂_pos.ne', mul_one]
      have hright₀ : ∀ u : Vec3, L (L_inv₀ u) = u := by
        intro u
        have hindep : ∀ a₁ a₂ : ℝ, a₁ • v₁ + a₂ • v₂ = 0 → a₁ = 0 ∧ a₂ = 0 := by
          intro a₁ a₂ h0
          have hc₁ := congr_arg (fun z => bilin3 Gp z v₁) h0
          have hc₂ := congr_arg (fun z => bilin3 Gp z v₂) h0
          have hz1 : bilin3 Gp 0 v₁ = 0 := by unfold bilin3; simp
          have hz2 : bilin3 Gp 0 v₂ = 0 := by unfold bilin3; simp
          rw [bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hbilin_comm v₁ v₂, hv₁₂, hz1] at hc₁
          rw [bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hv₁₂, hz2] at hc₂
          exact ⟨by nlinarith [hd₁_pos, hc₁], by nlinarith [hd₂_pos, hc₂]⟩
        let u_tan : Vec3 := u - (@inner ℝ Vec3 _ p₀ u) • p₀
        have hpu_tan : @inner ℝ Vec3 _ p₀ u_tan = 0 := by
          dsimp [u_tan]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp_norm1]
          ring
        rcases tangent_vec3_mem_span_of_lin_indep hp₀ hpv₁ hpv₂ hpu_tan hindep with ⟨c₁, c₂, hspan⟩
        have hu_decomp : u = L (mkVec3 (@inner ℝ Vec3 _ p₀ u) c₁ c₂) := by
          rw [hL_apply]
          simp only [mkVec3_zero, mkVec3_one, mkVec3_two]
          have h1 : u = (@inner ℝ Vec3 _ p₀ u) • p₀ + u_tan := by dsimp [u_tan]; abel
          conv_lhs => rw [h1, hspan]
          rw [add_assoc]
        rw [hu_decomp, hleft₀]
      exact ⟨L_inv₀, hleft₀, hright₀⟩
    let L_equiv : Vec3 ≃L[ℝ] Vec3 :=
      ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright
    have hΞ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ξ 0 := hΞ_sm.contDiffAt (hOpenW.mem_nhds h0_W)
    have hd_equiv : HasFDerivAt Ξ (L_equiv : Vec3 →L[ℝ] Vec3) 0 := by
      have hcoe : (L_equiv : Vec3 →L[ℝ] Vec3) = L := ContinuousLinearMap.ext fun _ => rfl
      rw [hcoe]
      exact (hΞ_at.differentiableAt (by simp)).hasFDerivAt
    let e₀ := hΞ_at.toOpenPartialHomeomorph Ξ hd_equiv (by simp)
    let B_w : Set Vec3 := W₀ ∩ ball (0 : Vec3) δ_r
    have hOpen_Bw : IsOpen B_w := hOpenW.inter isOpen_ball
    let e := e₀.restrOpen B_w hOpen_Bw
    have h0_src : (0 : Vec3) ∈ e.source :=
      ⟨hΞ_at.mem_toOpenPartialHomeomorph_source hd_equiv (by simp),
       h0_W, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hδ_pos)⟩
    have hp_tgt : p₀ ∈ e.target := by
      have hm := e.map_source h0_src
      change Ξ 0 ∈ e.target at hm
      rwa [hΞ0] at hm
    refine ⟨e.target, e.open_target, hp_tgt, fun q hq_tgt => ?_⟩
    have hw_src : e.symm q ∈ e.source := e.map_target hq_tgt
    exact ⟨e.symm q, hw_src.2.1, by simpa [mem_ball_zero_iff] using hw_src.2.2, e.right_inv hq_tgt⟩
  refine ⟨V₀, hOpenV, hp_V, fun q hq_tgt hq_S2 => ?_⟩
  rcases hV_pre q hq_tgt with ⟨w, hw_W, hw_ball, hΞw⟩
  have hw_coord_norm : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three]; ring
  have hδ1 : δ_r ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ_r ≤ ε := min_le_right _ _
  have hw_norm_lt_half : ‖w‖ < 1 / 2 := lt_of_lt_of_le hw_ball hδ1
  have hw_norm_lt_ε : ‖w‖ < ε := lt_of_lt_of_le hw_ball hδ2
  have hw0_abs : |w 0| < 1 / 2 := by
    have h1 : |w 0| ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith [hw_coord_norm, hw_norm_lt_half, norm_nonneg w, sq_nonneg (w 1), sq_nonneg (w 2)]
    nlinarith [abs_nonneg (w 0)]
  rcases hΞ_rad w hw_W hw0_abs with ⟨z, hz_S2, hΞw_rad⟩
  have hw0_zero : w 0 = 0 := by
    have hn_eq : ‖Ξ w‖ = 1 := by rw [hΞw]; exact hq_S2
    have hz_norm : ‖z‖ = 1 := hz_S2
    rw [hΞw_rad, norm_smul, Real.norm_eq_abs, hz_norm, mul_one] at hn_eq
    rcases abs_lt.mp hw0_abs with ⟨hlo, _⟩
    rw [abs_of_pos (by linarith)] at hn_eq
    linarith
  have hw_mk : w = mkVec3 0 (w 1) (w 2) := by
    ext i; fin_cases i <;> simp [mkVec3, hw0_zero]
  have hw12_sq : (w 1) ^ 2 + (w 2) ^ 2 < ε ^ 2 := by
    rw [hw0_zero] at hw_coord_norm
    nlinarith [hw_coord_norm, hw_norm_lt_ε, norm_nonneg w]
  have hw1_abs : |w 1| < ε := abs_lt.mpr
    ⟨by nlinarith [hw12_sq, sq_nonneg (w 1 + ε), sq_nonneg (w 2), hε],
     by nlinarith [hw12_sq, sq_nonneg (w 1 - ε), sq_nonneg (w 2), hε]⟩
  have hw2_abs : |w 2| < ε := abs_lt.mpr
    ⟨by nlinarith [hw12_sq, sq_nonneg (w 2 + ε), sq_nonneg (w 1), hε],
     by nlinarith [hw12_sq, sq_nonneg (w 2 - ε), sq_nonneg (w 1), hε]⟩
  exact ⟨w 1, w 2, abs_lt.mp hw1_abs, abs_lt.mp hw2_abs, hw12_sq, by rwa [← hw_mk]⟩

/-- **Global Radial `2π`-Periodic `SO(2)` Killing Flow `Φ_tilde` on `shellO_S2` (`0 sorry`)**:
Lifts `exists_periodic_section_killing_flow` from `unitSphere2` to the entire open spherical shell
`shellO_S2 = {1/2 < ‖q‖ < 3/2}` via `Φ_tilde θ q = ‖q‖ • Φ_S2 θ (radProjS2 q)` and
`Z_rad q = ‖q‖ • (Ω_rot⁻¹ • sectionShiftTan3 g T ι (radProjS2 q))`, establishing exact 3D
`cylMetricMat3`-isometry invariance on `shellO_S2`. -/
lemma exists_radial_periodic_killing_flow_on_shellO_S2
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (Φ_tilde : ℝ → Vec3 → Vec3) (Z_rad : Vec3 → Vec3)
      (Ω_rot : ℝ) (p_pole e₁ e₂ : Vec3),
      Ω_rot ≠ 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2 ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ‖Φ_tilde θ q‖ = ‖q‖) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ shellO_S2, Φ_tilde 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q)) ∧
      (∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q) ∧
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q)) ∧
      (∀ q ∈ unitSphere2,
        Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
        @inner ℝ Vec3 _ q (Z_rad q) = 0) ∧
      (∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
        @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
        bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
          (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
          bilin3 (cylMetricMat3 g ι q) u w) ∧
      p_pole ∈ unitSphere2 ∧
      Z_rad p_pole = 0 ∧
      sectionShiftParam3 g T ι p_pole = 0 ∧
      (∀ θ : ℝ, Φ_tilde θ p_pole = p_pole) ∧
      @inner ℝ Vec3 _ p_pole e₁ = 0 ∧
      @inner ℝ Vec3 _ p_pole e₂ = 0 ∧
      quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) = 1 ∧
      quadForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₂) = 1 ∧
      bilinForm4 (g (ι p_pole)) (fderiv ℝ ι p_pole e₁) (fderiv ℝ ι p_pole e₂) = 0 ∧
      (∀ θ : ℝ, fderiv ℝ (Φ_tilde θ) p_pole e₁ = Real.cos θ • e₁ + Real.sin θ • e₂) ∧
      (∀ θ : ℝ, fderiv ℝ (Φ_tilde θ) p_pole e₂ = (-Real.sin θ) • e₁ + Real.cos θ • e₂) := by
  rcases exists_periodic_section_killing_flow hData with
    ⟨δ_sh, U_sh, Φ_S2, Ω_rot, p_pole, e₁, e₂,
     _, _, _, hOpen_U, hS2_U, _, hΩ_ne, hΦ_sm,
     _, _, hΦ_S2, hΦ_zero, hΦ_add, hΦ_deriv, hΦ_iso,
     hp_pole, hpole_tan0, hpole_param0, hΦ_pole,
     hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂, hdf_Φ_e₁, hdf_Φ_e₂,
     hΦ_period, hΦ_add_2pi, hΦ_minimal⟩
  have hsh_nz : ∀ q ∈ shellO_S2, q ≠ 0 := by
    intro q hq h0; have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1
  obtain ⟨Φ_tilde, Z_rad, hΦ_def, hZ_def⟩ :
      ∃ (Φ_tilde : ℝ → Vec3 → Vec3) (Z_rad : Vec3 → Vec3),
        (∀ θ q, Φ_tilde θ q = ‖q‖ • Φ_S2 θ (radProjS2 q)) ∧
        (∀ q, Z_rad q = ‖q‖ • (Ω_rot⁻¹ • sectionShiftTan3 g T ι (radProjS2 q))) :=
    ⟨fun θ q => ‖q‖ • Φ_S2 θ (radProjS2 q),
     fun q => ‖q‖ • (Ω_rot⁻¹ • sectionShiftTan3 g T ι (radProjS2 q)),
     fun _ _ => rfl, fun _ => rfl⟩
  have hΦ_eq_S2 : ∀ θ : ℝ, ∀ q ∈ unitSphere2, Φ_tilde θ q = Φ_S2 θ q := by
    intro θ q hq
    have hn : ‖q‖ = 1 := hq
    rw [hΦ_def, hn, radProjS2_eq_self hq, one_smul]
  have hrad_maps_U : ∀ q ∈ shellO_S2, radProjS2 q ∈ U_sh :=
    fun q hq => hS2_U (radProjS2_mem_unitSphere2 (hsh_nz q hq))
  have hΦtilde_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2) := by
    have hnorm_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => ‖p.2‖)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (contDiffOn_norm_vec3 hsh_nz).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
    have harg_p : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, radProjS2 p.2))
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      contDiff_fst.contDiffOn.prodMk
        ((contDiffOn_radProjS2 hsh_nz).comp contDiff_snd.contDiffOn (fun _ hp => hp.2))
    refine (hnorm_p.smul (hΦ_sm.comp harg_p fun p hp => ⟨trivial, hrad_maps_U p.2 hp.2⟩)).congr
      fun p _ => hΦ_def p.1 p.2
  have hΦtilde_norm : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ‖Φ_tilde θ q‖ = ‖q‖ := by
    intro θ q hq
    have hp_S2 : Φ_S2 θ (radProjS2 q) ∈ unitSphere2 :=
      hΦ_S2 θ (radProjS2_mem_unitSphere2 (hsh_nz q hq))
    have hp1 : ‖Φ_S2 θ (radProjS2 q)‖ = 1 := hp_S2
    rw [hΦ_def, norm_smul, Real.norm_eq_abs, abs_norm, hp1, mul_one]
  have hΦtilde_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2 := by
    intro θ q hq
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖Φ_tilde θ q‖; rw [hΦtilde_norm θ q hq]; exact hq.1
    · change ‖Φ_tilde θ q‖ < 3 / 2; rw [hΦtilde_norm θ q hq]; exact hq.2
  have hΦtilde_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2 := by
    intro θ q hq
    rw [hΦ_eq_S2 θ q hq]; exact hΦ_S2 θ hq
  have hrad_Φtilde : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      radProjS2 (Φ_tilde θ q) = Φ_S2 θ (radProjS2 q) := by
    intro θ q hq
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (hsh_nz q hq)
    rw [hΦ_def, radProjS2_smul_pos hpos,
        radProjS2_eq_self (hΦ_S2 θ (radProjS2_mem_unitSphere2 (hsh_nz q hq)))]
  have hΦtilde_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q := by
    intro q hq
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (hsh_nz q hq)
    rw [hΦ_def, hΦ_zero _ (hrad_maps_U q hq)]
    dsimp [radProjS2]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hΦtilde_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q) := by
    intro θ₁ θ₂ q hq
    calc Φ_tilde (θ₁ + θ₂) q
        = ‖q‖ • Φ_S2 (θ₁ + θ₂) (radProjS2 q) := hΦ_def _ _
      _ = ‖q‖ • Φ_S2 θ₁ (Φ_S2 θ₂ (radProjS2 q)) := by
          rw [hΦ_add θ₁ θ₂ _ (hrad_maps_U q hq)]
      _ = ‖Φ_tilde θ₂ q‖ • Φ_S2 θ₁ (radProjS2 (Φ_tilde θ₂ q)) := by
          rw [hΦtilde_norm θ₂ q hq, hrad_Φtilde θ₂ q hq]
      _ = Φ_tilde θ₁ (Φ_tilde θ₂ q) := (hΦ_def _ _).symm
  have hΦtilde_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q := by
    intro q hq
    have hpos : 0 < ‖q‖ := norm_pos_iff.mpr (hsh_nz q hq)
    rw [hΦ_def, hΦ_period _ (radProjS2_mem_unitSphere2 (hsh_nz q hq))]
    dsimp [radProjS2]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hΦtilde_add_2pi : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q := by
    intro θ q hq
    rw [hΦtilde_add θ (2 * Real.pi) q hq, hΦtilde_2pi q hq]
  have hΦtilde_min : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q := by
    intro θ hθ
    rcases hΦ_minimal θ hθ with ⟨q, hq, hne⟩
    exact ⟨q, hq, by rwa [hΦ_eq_S2 θ q hq]⟩
  have hΦtilde_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ := by
    intro θ q hq
    have hd := (hΦ_deriv θ (radProjS2 q) (hrad_maps_U q hq)).const_smul ‖q‖
    change HasDerivAt (fun s => ‖q‖ • Φ_S2 s (radProjS2 q)) _ θ at hd
    have hfn : (fun s => ‖q‖ • Φ_S2 s (radProjS2 q)) = fun s => Φ_tilde s q :=
      funext fun s => (hΦ_def s q).symm
    have hval : ‖q‖ • (Ω_rot⁻¹ • sectionShiftTan3 g T ι (Φ_S2 θ (radProjS2 q))) =
        Z_rad (Φ_tilde θ q) := by
      rw [hZ_def, hΦtilde_norm θ q hq, hrad_Φtilde θ q hq]
    rwa [hfn, hval] at hd
  have hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2 := by
    have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ shellO_S2) := isOpen_univ.prod isOpen_shellO_S2
    have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => fderiv ℝ (Function.uncurry Φ_tilde) p (1, 0))
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (hΦtilde_sm.fderiv_of_isOpen hopen_prod (by simp)).clm_apply contDiffOn_const
    have hcomp_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 => fderiv ℝ (Function.uncurry Φ_tilde) (0, q) (1, 0)) shellO_S2 :=
      hdf_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨trivial, hq⟩)
    refine hcomp_sm.congr fun q hq => ?_
    have h0q : ((0 : ℝ), q) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hq⟩
    have hd_unc : DifferentiableAt ℝ (Function.uncurry Φ_tilde) (0, q) :=
      (hΦtilde_sm.contDiffAt (hopen_prod.mem_nhds h0q)).differentiableAt (by simp)
    have hins : HasDerivAt (fun s : ℝ => (s, q)) (1, (0 : Vec3)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, q)) 0 hd_unc.hasFDerivAt hins
    have hd0 := hΦtilde_deriv 0 q hq
    rw [hΦtilde_zero q hq] at hd0
    exact (hd0.unique hc)
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := fun θ =>
    hΦtilde_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨trivial, hq⟩)
  have hZ_push : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q) := by
    intro θ q hq
    have h1 : HasDerivAt (fun s : ℝ => Φ_tilde (θ + s) q) (Z_rad (Φ_tilde θ q)) 0 := by
      have hadd_d : HasDerivAt (fun s : ℝ => θ + s) 1 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_add θ
      have hdθ : HasDerivAt (fun s : ℝ => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) (θ + 0) := by
        simpa only [add_zero] using hΦtilde_deriv θ q hq
      have hd := HasDerivAt.scomp (h := fun s : ℝ => θ + s) 0 hdθ hadd_d
      rw [one_smul] at hd
      exact hd
    have hΦd : DifferentiableAt ℝ (Φ_tilde θ) q :=
      ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hq)).differentiableAt (by simp)
    have h0_d : HasDerivAt (fun s : ℝ => Φ_tilde s q) (Z_rad q) 0 := by
      have hd := hΦtilde_deriv 0 q hq
      rwa [hΦtilde_zero q hq] at hd
    have h2 : HasDerivAt (fun s : ℝ => Φ_tilde θ (Φ_tilde s q))
        (fderiv ℝ (Φ_tilde θ) q (Z_rad q)) 0 := by
      have hf : HasFDerivAt (Φ_tilde θ) (fderiv ℝ (Φ_tilde θ) q) (Φ_tilde 0 q) := by
        rw [hΦtilde_zero q hq]; exact hΦd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => Φ_tilde s q) 0 hf h0_d
    have hfn : (fun s : ℝ => Φ_tilde (θ + s) q) = fun s : ℝ => Φ_tilde θ (Φ_tilde s q) :=
      funext fun s => hΦtilde_add θ s q hq
    rw [hfn] at h1
    exact h1.unique h2
  have hZ_S2 : ∀ q ∈ unitSphere2,
      Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
      @inner ℝ Vec3 _ q (Z_rad q) = 0 := by
    intro q hq
    have hq_ne : q ≠ 0 := hsh_nz q (unitSphere2_subset_shellO_S2 hq)
    have hn : ‖q‖ = 1 := hq
    have heq : Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q := by
      rw [hZ_def, hn, one_smul, radProjS2_eq_self hq, sectionShiftTan3_eq_on_unitSphere2 hData hq]
    refine ⟨heq, ?_⟩
    rw [hZ_def, hn, one_smul, radProjS2_eq_self hq, real_inner_smul_right,
        sectionShiftTan3_orthog hq_ne, mul_zero]
  -- Differential of Φ_tilde θ on shellO_S2 preserves radial inner product and 3D cylMetricMat3
  have hdf_Φtilde_inner : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u : Vec3,
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q u) = @inner ℝ Vec3 _ q u := by
    intro θ q hq u
    have hΦd : DifferentiableAt ℝ (Φ_tilde θ) q :=
      ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hq)).differentiableAt (by simp)
    let γ_u : ℝ → Vec3 := fun s => q + s • u
    have hγ_d : HasDerivAt γ_u u 0 := by
      simpa only [one_smul, zero_add] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add q
    have hγ_0 : γ_u 0 = q := by simp [γ_u]
    have hFγ_d : HasDerivAt (fun s => Φ_tilde θ (γ_u s)) (fderiv ℝ (Φ_tilde θ) q u) 0 := by
      have h1 : HasFDerivAt (Φ_tilde θ) (fderiv ℝ (Φ_tilde θ) q) (γ_u 0) := by
        rw [hγ_0]; exact hΦd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := γ_u) 0 h1 hγ_d
    have hd_lhs : HasDerivAt (fun s => @inner ℝ Vec3 _ (Φ_tilde θ (γ_u s)) (Φ_tilde θ (γ_u s)))
        (@inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q u) +
         @inner ℝ Vec3 _ (fderiv ℝ (Φ_tilde θ) q u) (Φ_tilde θ q)) 0 := by
      simpa only [hγ_0] using hFγ_d.inner ℝ hFγ_d
    have hd_rhs : HasDerivAt (fun s => @inner ℝ Vec3 _ (γ_u s) (γ_u s))
        (@inner ℝ Vec3 _ q u + @inner ℝ Vec3 _ u q) 0 := by
      simpa only [hγ_0] using hγ_d.inner ℝ hγ_d
    have hev_s : (fun s => @inner ℝ Vec3 _ (Φ_tilde θ (γ_u s)) (Φ_tilde θ (γ_u s))) =ᶠ[𝓝 (0 : ℝ)]
        fun s => @inner ℝ Vec3 _ (γ_u s) (γ_u s) := by
      have hev_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γ_u s ∈ shellO_S2 :=
        hγ_d.continuousAt.eventually (isOpen_shellO_S2.mem_nhds (by rw [hγ_0]; exact hq))
      filter_upwards [hev_mem] with s hs
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hΦtilde_norm θ (γ_u s) hs]
    have hun := (hev_s.hasDerivAt_iff.mp hd_lhs).unique hd_rhs
    rw [real_inner_comm (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q u), real_inner_comm q u] at hun
    linarith
  have hΦtilde_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0 := by
    intro θ q v hq hqv
    rw [hdf_Φtilde_inner θ q (unitSphere2_subset_shellO_S2 hq) v, hqv]
  -- Agreement of fderiv ℝ (Φ_tilde θ) q v and fderiv ℝ (Φ_S2 θ) q v for q ∈ unitSphere2, ⟨q, v⟩ = 0
  have hdf_Φtilde_eq_S2 : ∀ θ : ℝ, ∀ {q v : Vec3},
      q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      fderiv ℝ (Φ_tilde θ) q v = fderiv ℝ (Φ_S2 θ) q v := by
    intro θ q v hq hqv
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hq_ne := hsh_nz q hq_sh
    have hn : ‖q‖ = 1 := hq
    have hnorm_d : DifferentiableAt ℝ (fun z : Vec3 => ‖z‖) q :=
      ((contDiffOn_norm_vec3 hsh_nz).contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt
        (by simp)
    have hnorm_dir : fderiv ℝ (fun z : Vec3 => ‖z‖) q v = 0 := by
      let γ_v : ℝ → Vec3 := fun s => q + s • v
      have hγ_d : HasDerivAt γ_v v 0 := by
        simpa only [one_smul, zero_add] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
      have hγ_0 : γ_v 0 = q := by simp [γ_v]
      have hd_sq1 : HasDerivAt (fun s => ‖γ_v s‖ ^ 2)
          (2 * ‖q‖ * fderiv ℝ (fun z : Vec3 => ‖z‖) q v) 0 := by
        have h1 : HasFDerivAt (fun z : Vec3 => ‖z‖) (fderiv ℝ (fun z : Vec3 => ‖z‖) q) (γ_v 0) := by
          rw [hγ_0]; exact hnorm_d.hasFDerivAt
        have hc0 : HasDerivAt (fun s => ‖γ_v s‖) (fderiv ℝ (fun z : Vec3 => ‖z‖) q v) 0 :=
          HasFDerivAt.comp_hasDerivAt (f := γ_v) 0 h1 hγ_d
        have hc := hc0.pow 2
        convert hc using 1
        simp only [hγ_0, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      have hd_sq2 : HasDerivAt (fun s => @inner ℝ Vec3 _ (γ_v s) (γ_v s)) 0 0 := by
        have hd := hγ_d.inner ℝ hγ_d
        rw [hγ_0, hqv, real_inner_comm q v, hqv, add_zero] at hd
        exact hd
      have hfn : (fun s => ‖γ_v s‖ ^ 2) = fun s => @inner ℝ Vec3 _ (γ_v s) (γ_v s) :=
        funext fun s => (real_inner_self_eq_norm_sq (γ_v s)).symm
      rw [hfn] at hd_sq1
      have hun := hd_sq1.unique hd_sq2
      rw [hn] at hun; linarith
    have hΦS2_t_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_S2 θ) U_sh :=
      hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨trivial, hz⟩)
    have hΦS2_d : DifferentiableAt ℝ (Φ_S2 θ) (radProjS2 q) :=
      (hΦS2_t_sm.contDiffAt (hOpen_U.mem_nhds (hrad_maps_U q hq_sh))).differentiableAt (by simp)
    have hrad_d : DifferentiableAt ℝ radProjS2 q :=
      ((contDiffOn_radProjS2 hsh_nz).contDiffAt (isOpen_shellO_S2.mem_nhds hq_sh)).differentiableAt
        (by simp)
    have hcomp_d : HasFDerivAt (fun z : Vec3 => Φ_S2 θ (radProjS2 z))
        ((fderiv ℝ (Φ_S2 θ) (radProjS2 q)).comp (fderiv ℝ radProjS2 q)) q :=
      hΦS2_d.hasFDerivAt.comp q hrad_d.hasFDerivAt
    have hsmul_d := hnorm_d.hasFDerivAt.smul hcomp_d
    have hfn_Φ : (fun z : Vec3 => ‖z‖ • Φ_S2 θ (radProjS2 z)) = Φ_tilde θ :=
      funext fun z => (hΦ_def θ z).symm
    change HasFDerivAt (fun z : Vec3 => ‖z‖ • Φ_S2 θ (radProjS2 z)) _ q at hsmul_d
    rw [hfn_Φ] at hsmul_d
    have hval := congr_arg (fun L => L v) hsmul_d.fderiv
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply] at hval
    rw [hval, hnorm_dir, zero_smul, add_zero, hn, one_smul, fderiv_radProjS2 hq_ne v,
        hqv, zero_div, zero_smul, sub_zero, hn, inv_one, one_smul, radProjS2_eq_self hq]
  -- Exact 3D cylMetricMat3 isometry on shellO_S2
  have hΦtilde_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w := by
    intro θ q hq u w
    have hq_ne := hsh_nz q hq
    let q' := Φ_tilde θ q
    have hq'_sh : q' ∈ shellO_S2 := hΦtilde_maps θ hq
    have hq'_ne := hsh_nz q' hq'_sh
    rw [bilin3_cylMetricMat3_eq hData.smooth_section hq'_ne,
        bilin3_cylMetricMat3_eq hData.smooth_section hq_ne]
    have hrad_eq :
        ((@inner ℝ Vec3 _ q' (fderiv ℝ (Φ_tilde θ) q u)) *
          (@inner ℝ Vec3 _ q' (fderiv ℝ (Φ_tilde θ) q w))) / ‖q'‖ ^ 4 =
        ((@inner ℝ Vec3 _ q u) * (@inner ℝ Vec3 _ q w)) / ‖q‖ ^ 4 := by
      dsimp [q']
      rw [hdf_Φtilde_inner θ q hq u, hdf_Φtilde_inner θ q hq w, hΦtilde_norm θ q hq]
    have hι_diff : ∀ z : Vec3, DifferentiableAt ℝ ι z :=
      fun z => hData.smooth_section.differentiable (by simp) z
    have hang_dir : ∀ v_dir : Vec3,
        fderiv ℝ (ι ∘ radProjS2) q' (fderiv ℝ (Φ_tilde θ) q v_dir) =
          fderiv ℝ ι (Φ_S2 θ (radProjS2 q))
            (fderiv ℝ (Φ_S2 θ) (radProjS2 q) (fderiv ℝ radProjS2 q v_dir)) := by
      intro v_dir
      have hΦd : DifferentiableAt ℝ (Φ_tilde θ) q :=
        ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hq)).differentiableAt (by simp)
      have hιπ_q' : DifferentiableAt ℝ (ι ∘ radProjS2) q' :=
        (hι_diff (radProjS2 q')).comp q'
          (((contDiffOn_radProjS2 hsh_nz).contDiffAt
            (isOpen_shellO_S2.mem_nhds hq'_sh)).differentiableAt (by simp))
      have h1 := hιπ_q'.hasFDerivAt.comp q hΦd.hasFDerivAt
      have hev_comp : ((ι ∘ radProjS2) ∘ Φ_tilde θ) =ᶠ[𝓝 q]
          (ι ∘ Φ_S2 θ ∘ radProjS2) := by
        filter_upwards [isOpen_shellO_S2.mem_nhds hq] with z hz
        change ι (radProjS2 (Φ_tilde θ z)) = ι (Φ_S2 θ (radProjS2 z))
        rw [hrad_Φtilde θ z hz]
      have hΦS2_t_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_S2 θ) U_sh :=
        hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => ⟨trivial, hz⟩)
      have hΦS2_d : DifferentiableAt ℝ (Φ_S2 θ) (radProjS2 q) :=
        (hΦS2_t_sm.contDiffAt (hOpen_U.mem_nhds (hrad_maps_U q hq))).differentiableAt (by simp)
      have hrad_d : DifferentiableAt ℝ radProjS2 q :=
        ((contDiffOn_radProjS2 hsh_nz).contDiffAt (isOpen_shellO_S2.mem_nhds hq)).differentiableAt
          (by simp)
      have h2 := ((hι_diff (Φ_S2 θ (radProjS2 q))).hasFDerivAt.comp (radProjS2 q)
        hΦS2_d.hasFDerivAt).comp q hrad_d.hasFDerivAt
      have hlhs := congr_arg (fun L => L v_dir) h1.fderiv.symm
      have hrhs := congr_arg (fun L => L v_dir) h2.fderiv
      have hmid := congr_arg (fun L => L v_dir) (hev_comp.fderiv_eq (𝕜 := ℝ))
      simpa only [ContinuousLinearMap.comp_apply] using hlhs.trans (hmid.trans hrhs)
    have hp_S2 : radProjS2 q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hq_ne
    have hu_tan : @inner ℝ Vec3 _ (radProjS2 q) (fderiv ℝ radProjS2 q u) = 0 :=
      inner_radProjS2_fderiv_radProjS2_eq_zero hq_ne u
    have hw_tan : @inner ℝ Vec3 _ (radProjS2 q) (fderiv ℝ radProjS2 q w) = 0 :=
      inner_radProjS2_fderiv_radProjS2_eq_zero hq_ne w
    have hιπ_base : ∀ v_dir : Vec3,
        fderiv ℝ (ι ∘ radProjS2) q v_dir =
          fderiv ℝ ι (radProjS2 q) (fderiv ℝ radProjS2 q v_dir) := by
      intro v_dir
      have hrad_d : DifferentiableAt ℝ radProjS2 q :=
        ((contDiffOn_radProjS2 hsh_nz).contDiffAt (isOpen_shellO_S2.mem_nhds hq)).differentiableAt
          (by simp)
      exact congr_arg (fun L => L v_dir)
        ((hι_diff (radProjS2 q)).hasFDerivAt.comp q hrad_d.hasFDerivAt).fderiv
    have hang_eq :
        bilinForm4 (g (ι (radProjS2 q')))
          (fderiv ℝ (ι ∘ radProjS2) q' (fderiv ℝ (Φ_tilde θ) q u))
          (fderiv ℝ (ι ∘ radProjS2) q' (fderiv ℝ (Φ_tilde θ) q w)) =
        bilinForm4 (g (ι (radProjS2 q)))
          (fderiv ℝ (ι ∘ radProjS2) q u)
          (fderiv ℝ (ι ∘ radProjS2) q w) := by
      rw [show radProjS2 q' = Φ_S2 θ (radProjS2 q) from hrad_Φtilde θ q hq,
          hang_dir u, hang_dir w, hιπ_base u, hιπ_base w]
      exact (hΦ_iso θ hp_S2 hu_tan hw_tan).2
    rw [hrad_eq, hang_eq]
  have hZ_pole : Z_rad p_pole = 0 := by
    rw [(hZ_S2 p_pole hp_pole).1, hpole_param0, smul_zero]
  have hΦtilde_pole : ∀ θ : ℝ, Φ_tilde θ p_pole = p_pole := by
    intro θ; rw [hΦ_eq_S2 θ p_pole hp_pole, hΦ_pole θ]
  have hdf_tilde_e₁ : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p_pole e₁ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
    intro θ; rw [hdf_Φtilde_eq_S2 θ hp_pole hpe₁, hdf_Φ_e₁ θ]
  have hdf_tilde_e₂ : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p_pole e₂ = (-Real.sin θ) • e₁ + Real.cos θ • e₂ := by
    intro θ; rw [hdf_Φtilde_eq_S2 θ hp_pole hpe₂, hdf_Φ_e₂ θ]
  exact ⟨Φ_tilde, Z_rad, Ω_rot, p_pole, e₁, e₂,
    hΩ_ne, hΦtilde_sm, hZ_sm, hΦtilde_norm, hΦtilde_maps, hΦtilde_S2,
    hΦtilde_zero, hΦtilde_add, hΦtilde_2pi, hΦtilde_add_2pi, hΦtilde_min,
    hΦtilde_deriv, hZ_push, hZ_S2, hΦtilde_tan, hΦtilde_iso,
    hp_pole, hZ_pole, hpole_param0, hΦtilde_pole,
    hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂, hdf_tilde_e₁, hdf_tilde_e₂⟩

/-- **`SO(2)` Pole Differential Rotation at Any Zero of `Z_rad` on `unitSphere2` (`0 sorry`)**:
At any point `p₀ ∈ unitSphere2` where `Z_rad p₀ = 0`, `Φ_tilde θ p₀ = p₀` for all `θ ∈ ℝ`, and in
any oriented `γ_ι(p₀)`-orthonormal basis `(f₁, f₂)` with `f₂ = spherePerp3 g ι ε_or p₀ f₁`
(`ε_or ^ 2 = 1`), the angular frequency `ω₀ = bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ Z_rad p₀ f₁) f₂`
satisfies `ω₀ ^ 2 = 1` (`ω₀ ∈ {1, -1}`) and
`fderiv ℝ (Φ_tilde θ) p₀ f₁ = cos(ω₀ θ) • f₁ + sin(ω₀ θ) • f₂`,
`fderiv ℝ (Φ_tilde θ) p₀ f₂ = -sin(ω₀ θ) • f₁ + cos(ω₀ θ) • f₂`. -/
lemma pole_differential_rotation_of_zero_killing
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2)
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2)
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
      Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q))
    (hΦ_2pi : ∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q)
    (hΦ_min : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ unitSphere2, Φ_tilde θ q ≠ q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    (hΦ_tan : ∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
      @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0)
    (hΦ_iso : ∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
      bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
        (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
        bilin3 (cylMetricMat3 g ι q) u w)
    {ε_or : ℝ} (hε : ε_or ^ 2 = 1)
    {p₀ f₁ : Vec3} (hp₀ : p₀ ∈ unitSphere2) (hZ0 : Z_rad p₀ = 0)
    (hpf₁ : @inner ℝ Vec3 _ p₀ f₁ = 0)
    (hf₁ : bilin3 (cylMetricMat3 g ι p₀) f₁ f₁ = 1) :
    let f₂ := spherePerp3 g ι ε_or p₀ f₁
    let ω₀ := bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ Z_rad p₀ f₁) f₂
    (∀ θ : ℝ, Φ_tilde θ p₀ = p₀) ∧
    ω₀ ^ 2 = 1 ∧
    (∀ θ : ℝ, fderiv ℝ (Φ_tilde θ) p₀ f₁ = Real.cos (ω₀ * θ) • f₁ + Real.sin (ω₀ * θ) • f₂) ∧
    (∀ θ : ℝ, fderiv ℝ (Φ_tilde θ) p₀ f₂ = (-Real.sin (ω₀ * θ)) • f₁ + Real.cos (ω₀ * θ) • f₂) := by
  intro f₂ ω₀
  have hp₀_sh : p₀ ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hp₀
  have hp₀_ne : p₀ ≠ 0 := by
    intro h0; have h1 : ‖p₀‖ = 1 := hp₀; rw [h0, norm_zero] at h1; norm_num at h1
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := fun θ =>
    hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨trivial, hq⟩)
  -- 1. Fixed point Φ_tilde θ p₀ = p₀ via ODE uniqueness on shellO_S2
  have hfix : ∀ θ : ℝ, Φ_tilde θ p₀ = p₀ := by
    intro θ
    let a := min (-1) (θ - 1)
    let b := max 1 (θ + 1)
    have h0_ab : (0 : ℝ) ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (by norm_num),
       lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
    have hθ_ab : θ ∈ Ioo a b :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith),
       lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    exact ode_solution_unique_on_Ioo isOpen_shellO_S2 (hZ_sm.of_le (by simp)) h0_ab
      (fun s _ => ⟨hΦ_maps s hp₀_sh, hΦ_deriv s p₀ hp₀_sh⟩)
      (fun s _ => ⟨hp₀_sh, by simpa only [hZ0] using hasDerivAt_const s p₀⟩)
      (hΦ_zero p₀ hp₀_sh) hθ_ab
  have hJ := spherePerp3_orthonormal hData hε hp₀ hpf₁ hf₁
  have hpf₂ : @inner ℝ Vec3 _ p₀ f₂ = 0 := hJ.2.1
  have hf₂ : bilin3 (cylMetricMat3 g ι p₀) f₂ f₂ = 1 := hJ.2.2.2.2.1
  have hf₁₂ : bilin3 (cylMetricMat3 g ι p₀) f₁ f₂ = 0 := hJ.2.2.2.1
  have hSymm := cylMetricMat3_isSymm hData hp₀_ne
  have hbilin_comm : ∀ a b : Vec3,
      bilin3 (cylMetricMat3 g ι p₀) b a = bilin3 (cylMetricMat3 g ι p₀) a b := by
    intro a b
    unfold bilin3
    have hs : ∀ i j : Fin 3, cylMetricMat3 g ι p₀ j i = cylMetricMat3 g ι p₀ i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
    simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]; ring
  have hf₂₁ : bilin3 (cylMetricMat3 g ι p₀) f₂ f₁ = 0 := by rw [hbilin_comm, hf₁₂]
  -- 2. Orthonormal matrix components c_fn(θ), s_fn(θ) of fderiv ℝ (Φ_tilde θ) p₀
  let c_fn : ℝ → ℝ := fun θ => bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ (Φ_tilde θ) p₀ f₁) f₁
  let s_fn : ℝ → ℝ := fun θ => bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ (Φ_tilde θ) p₀ f₁) f₂
  have hv₁_exp : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p₀ f₁ = c_fn θ • f₁ + s_fn θ • f₂ := by
    intro θ
    have htan : @inner ℝ Vec3 _ p₀ (fderiv ℝ (Φ_tilde θ) p₀ f₁) = 0 := by
      have h := hΦ_tan θ hp₀ hpf₁; rwa [hfix θ] at h
    exact tangent_eq_orthonormal_expansion hData hp₀ hpf₁ hpf₂ hf₁ hf₂ hf₁₂ htan
  have hcs_sq : ∀ θ : ℝ, c_fn θ ^ 2 + s_fn θ ^ 2 = 1 := by
    intro θ
    have hiso : bilin3 (cylMetricMat3 g ι p₀)
        (fderiv ℝ (Φ_tilde θ) p₀ f₁) (fderiv ℝ (Φ_tilde θ) p₀ f₁) = 1 := by
      have h := hΦ_iso θ p₀ hp₀_sh f₁ f₁
      rwa [hfix θ, hf₁] at h
    rw [hv₁_exp θ, bilin3_add_left, bilin3_add_right, bilin3_add_right,
        bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
        bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
        hf₁, hf₂, hf₁₂, hf₂₁] at hiso
    linarith
  have hdf0_id : ∀ u : Vec3, fderiv ℝ (Φ_tilde 0) p₀ u = u := by
    intro u
    have hev : Φ_tilde 0 =ᶠ[𝓝 p₀] (id : Vec3 → Vec3) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hp₀_sh] with z hz
      exact hΦ_zero z hz
    rw [congr_arg (fun L => L u) (hev.fderiv_eq (𝕜 := ℝ)), fderiv_id]; rfl
  have hc0 : c_fn 0 = 1 := by dsimp [c_fn]; rw [hdf0_id f₁, hf₁]
  have hs0 : s_fn 0 = 0 := by dsimp [s_fn]; rw [hdf0_id f₁, hf₁₂]
  -- Smoothness of θ ↦ fderiv ℝ (Φ_tilde θ) p₀ u
  have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ shellO_S2) := isOpen_univ.prod isOpen_shellO_S2
  have hdir_sm : ∀ u : Vec3, ∀ k : Fin 3,
      ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (fderiv ℝ (Φ_tilde θ) p₀ u) k) := by
    intro u k
    let Ψk : ℝ × Vec3 → ℝ := fun p => (Φ_tilde p.1 p.2) k
    have hΨk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψk ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hΦ_sm
    have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => fderiv ℝ Ψk p (0, u))
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (hΨk_sm.fderiv_of_isOpen hopen_prod (by simp)).clm_apply contDiffOn_const
    have hcomp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => fderiv ℝ Ψk (θ, p₀) (0, u)) :=
      contDiff_iff_contDiffAt.mpr fun θ =>
        (hdf_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ _ => ⟨trivial, hp₀_sh⟩)).contDiffAt univ_mem
    have hfn : (fun θ : ℝ => fderiv ℝ Ψk (θ, p₀) (0, u)) =
        fun θ : ℝ => (fderiv ℝ (Φ_tilde θ) p₀ u) k := by
      ext θ
      have hθp : (θ, p₀) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hp₀_sh⟩
      have h1 : DifferentiableAt ℝ Ψk (θ, p₀) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds hθp)).differentiableAt (by simp)
      have hins : HasFDerivAt (fun z : Vec3 => (θ, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) p₀ :=
        (hasFDerivAt_const θ p₀).prodMk (hasFDerivAt_id p₀)
      have hcomp := h1.hasFDerivAt.comp p₀ hins
      have hΦd : DifferentiableAt ℝ (Φ_tilde θ) p₀ :=
        ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hp₀_sh)).differentiableAt (by simp)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p₀ hΦd.hasFDerivAt
      exact congr_arg (fun L => L u) (hcomp.unique hproj)
    rwa [← hfn]
  have hc_sm : ContDiff ℝ (⊤ : ℕ∞) c_fn := by
    dsimp [c_fn]; unfold bilin3
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_const.mul (hdir_sm f₁ i)).mul contDiff_const
  have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s_fn := by
    dsimp [s_fn]; unfold bilin3
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_const.mul (hdir_sm f₁ i)).mul contDiff_const
  -- Action on f₂ via orientation preservation (IVT on μ(θ) ∈ {1, -1})
  have hv₂_exp : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p₀ f₂ = (-s_fn θ) • f₁ + c_fn θ • f₂ := by
    intro θ
    let w_fn : ℝ → Vec3 := fun s => (-s_fn s) • f₁ + c_fn s • f₂
    have hw_orth : ∀ s : ℝ,
        @inner ℝ Vec3 _ p₀ (w_fn s) = 0 ∧
        bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ (Φ_tilde s) p₀ f₁) (w_fn s) = 0 ∧
        bilin3 (cylMetricMat3 g ι p₀) (w_fn s) (w_fn s) = 1 := by
      intro s
      refine ⟨?_, ?_, ?_⟩
      · dsimp [w_fn]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hpf₁, hpf₂]
        ring
      · dsimp [w_fn]
        rw [hv₁_exp s, bilin3_add_left, bilin3_add_right, bilin3_add_right,
            bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
            bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
            hf₁, hf₂, hf₁₂, hf₂₁]
        ring
      · dsimp [w_fn]
        rw [bilin3_add_left, bilin3_add_right, bilin3_add_right,
            bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
            bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
            hf₁, hf₂, hf₁₂, hf₂₁]
        linear_combination hcs_sq s
    let μ_fn : ℝ → ℝ := fun s =>
      bilin3 (cylMetricMat3 g ι p₀) (fderiv ℝ (Φ_tilde s) p₀ f₂) (w_fn s)
    have hμ_exp : ∀ s : ℝ, fderiv ℝ (Φ_tilde s) p₀ f₂ = μ_fn s • w_fn s := by
      intro s
      have htan2 : @inner ℝ Vec3 _ p₀ (fderiv ℝ (Φ_tilde s) p₀ f₂) = 0 := by
        have h := hΦ_tan s hp₀ hpf₂; rwa [hfix s] at h
      have htan1 : @inner ℝ Vec3 _ p₀ (fderiv ℝ (Φ_tilde s) p₀ f₁) = 0 := by
        have h := hΦ_tan s hp₀ hpf₁; rwa [hfix s] at h
      have hv1_u : bilin3 (cylMetricMat3 g ι p₀)
          (fderiv ℝ (Φ_tilde s) p₀ f₁) (fderiv ℝ (Φ_tilde s) p₀ f₁) = 1 := by
        have h := hΦ_iso s p₀ hp₀_sh f₁ f₁; rwa [hfix s, hf₁] at h
      have hexp := tangent_eq_orthonormal_expansion hData hp₀ htan1 (hw_orth s).1
        hv1_u (hw_orth s).2.2 (hw_orth s).2.1 htan2
      have h21 : bilin3 (cylMetricMat3 g ι p₀)
          (fderiv ℝ (Φ_tilde s) p₀ f₂) (fderiv ℝ (Φ_tilde s) p₀ f₁) = 0 := by
        have h := hΦ_iso s p₀ hp₀_sh f₂ f₁; rwa [hfix s, hf₂₁] at h
      rw [h21, zero_smul, zero_add] at hexp
      exact hexp
    have hμ_sq : ∀ s : ℝ, μ_fn s ^ 2 = 1 := by
      intro s
      have hv2_u : bilin3 (cylMetricMat3 g ι p₀)
          (fderiv ℝ (Φ_tilde s) p₀ f₂) (fderiv ℝ (Φ_tilde s) p₀ f₂) = 1 := by
        have h := hΦ_iso s p₀ hp₀_sh f₂ f₂; rwa [hfix s, hf₂] at h
      rw [hμ_exp s, bilin3_smul_left, bilin3_smul_right, (hw_orth s).2.2] at hv2_u
      nlinarith [hv2_u]
    have hμ_0 : μ_fn 0 = 1 := by
      dsimp [μ_fn, w_fn]
      rw [hdf0_id f₂, hs0, hc0, neg_zero, zero_smul, one_smul, zero_add, hf₂]
    have hμ_cont : Continuous μ_fn := by
      dsimp [μ_fn, w_fn]
      unfold bilin3
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have h1 : Continuous (fun s => (fderiv ℝ (Φ_tilde s) p₀ f₂) i) := (hdir_sm f₂ i).continuous
      have h2 : Continuous (fun s => ((-s_fn s) • f₁ + c_fn s • f₂) j) := by
        have hfn : (fun s => ((-s_fn s) • f₁ + c_fn s • f₂) j) =
            fun s => (-s_fn s) * f₁ j + c_fn s * f₂ j := by ext s; simp
        rw [hfn]
        exact ((hs_sm.continuous.neg.mul continuous_const).add
          (hc_sm.continuous.mul continuous_const))
      exact (continuous_const.mul h1).mul h2
    have hμ_one : μ_fn θ = 1 := by
      by_contra hne
      have hneg : μ_fn θ = -1 := by
        rcases sq_eq_one_iff.mp (hμ_sq θ) with h1 | hm1
        · exact False.elim (hne h1)
        · exact hm1
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (μ_fn 0) (μ_fn θ) := by
        rw [hμ_0, hneg, Set.uIcc_of_ge (by norm_num)]
        exact ⟨by norm_num, by norm_num⟩
      rcases intermediate_value_uIcc hμ_cont.continuousOn h0_mem with ⟨s₀, _, hs₀⟩
      have hsq := hμ_sq s₀; rw [hs₀] at hsq; norm_num at hsq
    have he := hμ_exp θ
    rw [hμ_one, one_smul] at he
    exact he
  -- 3. Addition formulas and linear ODE for (c_fn, s_fn)
  have hcs_add : ∀ θ h : ℝ,
      c_fn (θ + h) = c_fn θ * c_fn h - s_fn θ * s_fn h ∧
      s_fn (θ + h) = c_fn θ * s_fn h + s_fn θ * c_fn h := by
    intro θ h
    have hev : Φ_tilde (θ + h) =ᶠ[𝓝 p₀] (Φ_tilde h ∘ Φ_tilde θ) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hp₀_sh] with z hz
      rw [add_comm θ h, hΦ_add h θ z hz]; rfl
    have hdθ : DifferentiableAt ℝ (Φ_tilde θ) p₀ :=
      ((hΦt_sm θ).contDiffAt (isOpen_shellO_S2.mem_nhds hp₀_sh)).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ (Φ_tilde h) (Φ_tilde θ p₀) := by
      rw [hfix θ]
      exact ((hΦt_sm h).contDiffAt (isOpen_shellO_S2.mem_nhds hp₀_sh)).differentiableAt (by simp)
    have hchain : fderiv ℝ (Φ_tilde (θ + h)) p₀ f₁ =
        fderiv ℝ (Φ_tilde h) p₀ (fderiv ℝ (Φ_tilde θ) p₀ f₁) := by
      have hc := hdh.hasFDerivAt.comp p₀ hdθ.hasFDerivAt
      have heq := congr_arg (fun L => L f₁) ((hev.fderiv_eq (𝕜 := ℝ)).trans hc.fderiv)
      simpa only [ContinuousLinearMap.comp_apply, hfix θ] using heq
    have hexp : fderiv ℝ (Φ_tilde (θ + h)) p₀ f₁ =
        (c_fn θ * c_fn h - s_fn θ * s_fn h) • f₁ +
        (c_fn θ * s_fn h + s_fn θ * c_fn h) • f₂ := by
      rw [hchain, hv₁_exp θ, map_add, map_smul, map_smul, hv₁_exp h, hv₂_exp h]
      ext k; simp; ring
    have hc_eq : c_fn (θ + h) = c_fn θ * c_fn h - s_fn θ * s_fn h := by
      dsimp [c_fn]
      rw [hexp, bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁, hf₂₁]; ring
    have hs_eq : s_fn (θ + h) = c_fn θ * s_fn h + s_fn θ * c_fn h := by
      dsimp [s_fn]
      rw [hexp, bilin3_add_left, bilin3_smul_left, bilin3_smul_left, hf₁₂, hf₂]; ring
    exact ⟨hc_eq, hs_eq⟩
  -- Derivatives of c_fn and s_fn at 0
  have hdf_deriv0 : ∀ k : Fin 3,
      HasDerivAt (fun h : ℝ => (fderiv ℝ (Φ_tilde h) p₀ f₁) k) ((fderiv ℝ Z_rad p₀ f₁) k) 0 := by
    intro k
    let Ψk : ℝ × Vec3 → ℝ := fun p => (Φ_tilde p.1 p.2) k
    have hΨk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψk ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hΦ_sm
    have h0p_mem : ((0 : ℝ), p₀) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hp₀_sh⟩
    have hΨk_c2 : ContDiffAt ℝ 2 Ψk (0, p₀) :=
      (hΨk_sm.contDiffAt (hopen_prod.mem_nhds h0p_mem)).of_le (by simp)
    have hΨk_df_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψk) ((Set.univ : Set ℝ) ×ˢ shellO_S2) :=
      hΨk_sm.fderiv_of_isOpen hopen_prod (by simp)
    have hdir_v_eq : ∀ h : ℝ, fderiv ℝ Ψk (h, p₀) (0, f₁) = (fderiv ℝ (Φ_tilde h) p₀ f₁) k := by
      intro h
      have hhp : (h, p₀) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hp₀_sh⟩
      have h1 : DifferentiableAt ℝ Ψk (h, p₀) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds hhp)).differentiableAt (by simp)
      have hins : HasFDerivAt (fun z : Vec3 => (h, z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) p₀ :=
        (hasFDerivAt_const h p₀).prodMk (hasFDerivAt_id p₀)
      have hcomp := h1.hasFDerivAt.comp p₀ hins
      have hΦd : DifferentiableAt ℝ (Φ_tilde h) p₀ :=
        ((hΦt_sm h).contDiffAt (isOpen_shellO_S2.mem_nhds hp₀_sh)).differentiableAt (by simp)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p₀ hΦd.hasFDerivAt
      exact congr_arg (fun L => L f₁) (hcomp.unique hproj)
    have hdir_θ_eq :
        (fun z : Vec3 => fderiv ℝ Ψk (0, z) (1, 0)) =ᶠ[𝓝 p₀] fun z : Vec3 => Z_rad z k := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hp₀_sh] with z hz
      have h0z : ((0 : ℝ), z) ∈ (Set.univ : Set ℝ) ×ˢ shellO_S2 := ⟨trivial, hz⟩
      have h1 : DifferentiableAt ℝ Ψk (0, z) :=
        (hΨk_sm.contDiffAt (hopen_prod.mem_nhds h0z)).differentiableAt (by simp)
      have hins : HasDerivAt (fun h : ℝ => (h, z)) (1, (0 : Vec3)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
      have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => (h, z)) 0 h1.hasFDerivAt hins
      have hd0 := hΦ_deriv 0 z hz
      rw [hΦ_zero z hz] at hd0
      exact hcomp.unique (hasDerivAt_vec3_coord hd0 k)
    have hd_h : HasDerivAt (fun h : ℝ => fderiv ℝ Ψk (h, p₀) (0, f₁))
        (fderiv ℝ (fderiv ℝ Ψk) (0, p₀) (1, 0) (0, f₁)) 0 := by
      have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψk) (0, p₀) :=
        (hΨk_df_sm.contDiffAt (hopen_prod.mem_nhds h0p_mem)).differentiableAt (by simp)
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), f₁)).hasFDerivAt.comp (0, p₀) hd1.hasFDerivAt
      have hins : HasDerivAt (fun h : ℝ => (h, p₀)) (1, (0 : Vec3)) 0 :=
        (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p₀)
      exact HasFDerivAt.comp_hasDerivAt (f := fun h : ℝ => (h, p₀)) 0 hd2 hins
    have hd_z : fderiv ℝ (fun z : Vec3 => Z_rad z k) p₀ f₁ =
        fderiv ℝ (fderiv ℝ Ψk) (0, p₀) (0, f₁) (1, 0) := by
      rw [congr_arg (fun L => L f₁) (hdir_θ_eq.symm.fderiv_eq (𝕜 := ℝ))]
      have hd1 : DifferentiableAt ℝ (fderiv ℝ Ψk) (0, p₀) :=
        (hΨk_df_sm.contDiffAt (hopen_prod.mem_nhds h0p_mem)).differentiableAt (by simp)
      have hd2 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).hasFDerivAt.comp
        (0, p₀) hd1.hasFDerivAt
      have hins : HasFDerivAt (fun z : Vec3 => ((0 : ℝ), z))
          (ContinuousLinearMap.inr ℝ ℝ Vec3) p₀ :=
        (hasFDerivAt_const (0 : ℝ) p₀).prodMk (hasFDerivAt_id p₀)
      exact congr_arg (fun L => L f₁) (hd2.comp p₀ hins).fderiv
    have hZd : DifferentiableAt ℝ Z_rad p₀ :=
      (hZ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hp₀_sh)).differentiableAt (by simp)
    have hZk_eq : (fderiv ℝ Z_rad p₀ f₁) k = fderiv ℝ (fun z : Vec3 => Z_rad z k) p₀ f₁ := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p₀ hZd.hasFDerivAt
      exact (congr_arg (fun L => L f₁) hc.fderiv).symm
    have hsymm := hΨk_c2.isSymmSndFDerivAt (by norm_num) (1, (0 : Vec3)) ((0 : ℝ), f₁)
    have hfn : (fun h : ℝ => fderiv ℝ Ψk (h, p₀) (0, f₁)) =
        fun h : ℝ => (fderiv ℝ (Φ_tilde h) p₀ f₁) k := funext hdir_v_eq
    rw [hfn, hsymm, ← hd_z, ← hZk_eq] at hd_h
    exact hd_h
  have hs_d0 : HasDerivAt s_fn ω₀ 0 := by
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun i _ =>
      HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun j _ =>
        ((hdf_deriv0 i).const_mul (cylMetricMat3 g ι p₀ i j)).mul_const (f₂ j)
    have hfn : (∑ i : Fin 3, ∑ j : Fin 3, fun h : ℝ =>
        cylMetricMat3 g ι p₀ i j * (fderiv ℝ (Φ_tilde h) p₀ f₁) i * f₂ j) = s_fn := by
      ext h; simp [Finset.sum_apply, s_fn, bilin3]
    have hval : (∑ i : Fin 3, ∑ j : Fin 3,
        cylMetricMat3 g ι p₀ i j * (fderiv ℝ Z_rad p₀ f₁) i * f₂ j) = ω₀ := rfl
    rwa [hfn, hval] at hs
  have hc_d0 : HasDerivAt c_fn 0 0 := by
    have hc_diff : DifferentiableAt ℝ c_fn 0 := hc_sm.differentiable (by simp) 0
    have hd_sq : HasDerivAt (fun h : ℝ => c_fn h ^ 2 + s_fn h ^ 2)
        (2 * c_fn 0 * deriv c_fn 0 + 2 * s_fn 0 * ω₀) 0 := by
      have h1 := hc_diff.hasDerivAt.pow 2
      have h2 := hs_d0.pow 2
      exact (h1.add h2).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
    have hconst : (fun h : ℝ => c_fn h ^ 2 + s_fn h ^ 2) = fun _ : ℝ => (1 : ℝ) :=
      funext hcs_sq
    rw [hconst] at hd_sq
    have hun := hd_sq.unique (hasDerivAt_const 0 (1 : ℝ))
    rw [hc0, hs0] at hun
    have hd0 : deriv c_fn 0 = 0 := by linarith
    simpa only [hd0] using hc_diff.hasDerivAt
  have hcs_ode : ∀ θ : ℝ,
      HasDerivAt c_fn (-ω₀ * s_fn θ) θ ∧ HasDerivAt s_fn (ω₀ * c_fn θ) θ := by
    intro θ
    have hsh : HasDerivAt (fun h : ℝ => θ + h) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add θ
    have hc_comp : HasDerivAt (fun h : ℝ => c_fn (θ + h)) (deriv c_fn θ) 0 := by
      have hdθ : HasDerivAt c_fn (deriv c_fn θ) (θ + 0) := by
        simpa only [add_zero] using (hc_sm.differentiable (by simp) θ).hasDerivAt
      have hc := HasDerivAt.scomp (h := fun h : ℝ => θ + h) 0 hdθ hsh
      rw [one_smul] at hc
      exact hc
    have hs_comp : HasDerivAt (fun h : ℝ => s_fn (θ + h)) (deriv s_fn θ) 0 := by
      have hdθ : HasDerivAt s_fn (deriv s_fn θ) (θ + 0) := by
        simpa only [add_zero] using (hs_sm.differentiable (by simp) θ).hasDerivAt
      have hc := HasDerivAt.scomp (h := fun h : ℝ => θ + h) 0 hdθ hsh
      rw [one_smul] at hc
      exact hc
    have hc_rhs : HasDerivAt (fun h : ℝ => c_fn θ * c_fn h - s_fn θ * s_fn h)
        (c_fn θ * 0 - s_fn θ * ω₀) 0 :=
      (hc_d0.const_mul (c_fn θ)).sub (hs_d0.const_mul (s_fn θ))
    have hs_rhs : HasDerivAt (fun h : ℝ => c_fn θ * s_fn h + s_fn θ * c_fn h)
        (c_fn θ * ω₀ + s_fn θ * 0) 0 :=
      (hs_d0.const_mul (c_fn θ)).add (hc_d0.const_mul (s_fn θ))
    have hfc : (fun h : ℝ => c_fn (θ + h)) = fun h : ℝ => c_fn θ * c_fn h - s_fn θ * s_fn h :=
      funext fun h => (hcs_add θ h).1
    have hfs : (fun h : ℝ => s_fn (θ + h)) = fun h : ℝ => c_fn θ * s_fn h + s_fn θ * c_fn h :=
      funext fun h => (hcs_add θ h).2
    rw [hfc] at hc_comp
    rw [hfs] at hs_comp
    have hdc : deriv c_fn θ = -ω₀ * s_fn θ := by linarith [hc_comp.unique hc_rhs]
    have hds : deriv s_fn θ = ω₀ * c_fn θ := by linarith [hs_comp.unique hs_rhs]
    exact ⟨by simpa only [hdc] using (hc_sm.differentiable (by simp) θ).hasDerivAt,
           by simpa only [hds] using (hs_sm.differentiable (by simp) θ).hasDerivAt⟩
  have hcs_trig : ∀ θ : ℝ, c_fn θ = Real.cos (ω₀ * θ) ∧ s_fn θ = Real.sin (ω₀ * θ) := by
    let E_trig : ℝ → ℝ := fun θ =>
      (c_fn θ - Real.cos (ω₀ * θ)) ^ 2 + (s_fn θ - Real.sin (ω₀ * θ)) ^ 2
    have hE_d : ∀ θ : ℝ, HasDerivAt E_trig 0 θ := by
      intro θ
      have hlin : HasDerivAt (fun s : ℝ => ω₀ * s) ω₀ θ := by
        simpa only [mul_one] using (hasDerivAt_id' θ).const_mul ω₀
      have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (ω₀ * s)) (-ω₀ * Real.sin (ω₀ * θ)) θ := by
        have hc := HasDerivAt.scomp (h := fun s : ℝ => ω₀ * s) θ (Real.hasDerivAt_cos (ω₀ * θ)) hlin
        exact hc.congr_deriv (by simp [smul_eq_mul])
      have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (ω₀ * s)) (ω₀ * Real.cos (ω₀ * θ)) θ := by
        have hc := HasDerivAt.scomp (h := fun s : ℝ => ω₀ * s) θ (Real.hasDerivAt_sin (ω₀ * θ)) hlin
        exact hc.congr_deriv (by simp [smul_eq_mul])
      have h1 := ((hcs_ode θ).1.fun_sub hcos_d).pow 2
      have h2 := ((hcs_ode θ).2.fun_sub hsin_d).pow 2
      exact (h1.add h2).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
        ring)
    intro θ
    have hE_eq : E_trig θ = E_trig 0 :=
      is_const_of_deriv_eq_zero (fun s => (hE_d s).differentiableAt)
        (fun s => (hE_d s).deriv) θ 0
    have hE0 : E_trig 0 = 0 := by
      dsimp [E_trig]; rw [hc0, hs0, mul_zero, Real.cos_zero, Real.sin_zero]; norm_num
    rw [hE0] at hE_eq
    dsimp [E_trig] at hE_eq
    exact ⟨by nlinarith [hE_eq, sq_nonneg (c_fn θ - Real.cos (ω₀ * θ)),
                         sq_nonneg (s_fn θ - Real.sin (ω₀ * θ))],
           by nlinarith [hE_eq, sq_nonneg (c_fn θ - Real.cos (ω₀ * θ)),
                         sq_nonneg (s_fn θ - Real.sin (ω₀ * θ))]⟩
  have hdf_f₁ : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p₀ f₁ = Real.cos (ω₀ * θ) • f₁ + Real.sin (ω₀ * θ) • f₂ := by
    intro θ; rw [hv₁_exp θ, (hcs_trig θ).1, (hcs_trig θ).2]
  have hdf_f₂ : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p₀ f₂ = (-Real.sin (ω₀ * θ)) • f₁ + Real.cos (ω₀ * θ) • f₂ := by
    intro θ; rw [hv₂_exp θ, (hcs_trig θ).1, (hcs_trig θ).2]
  -- 4. Minimal period 2π forces ω₀ ^ 2 = 1
  have hΦ_sec_iso : ∀ θ : ℝ, ∀ q ∈ unitSphere2, ∀ v w : Vec3,
      @inner ℝ Vec3 _ q v = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (ι (Φ_tilde θ q)))
        (fderiv ℝ ι (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v))
        (fderiv ℝ ι (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q w)) =
        bilinForm4 (g (ι q)) (fderiv ℝ ι q v) (fderiv ℝ ι q w) := by
    intro θ q hq v w hqv hqw
    have hFq := hΦ_S2 θ hq
    have hFv := hΦ_tan θ hq hqv
    have hFw := hΦ_tan θ hq hqw
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hFq hFv hFw,
        ← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq hqv hqw,
        hΦ_iso θ q (unitSphere2_subset_shellO_S2 hq) v w]
  have hfix_all_of_trig : ∀ θ : ℝ,
      Real.cos (ω₀ * θ) = 1 → Real.sin (ω₀ * θ) = 0 →
      ∀ q ∈ unitSphere2, Φ_tilde θ q = q := by
    intro θ hcos1 hsin0 q hq
    have hderiv_id : ∀ v : Vec3, @inner ℝ Vec3 _ p₀ v = 0 →
        fderiv ℝ (Φ_tilde θ) p₀ v = v := by
      intro v hpv
      have hexp := tangent_eq_orthonormal_expansion hData hp₀ hpf₁ hpf₂ hf₁ hf₂ hf₁₂ hpv
      conv_lhs => rw [hexp]
      conv_rhs => rw [hexp]
      rw [map_add, map_smul, map_smul, hdf_f₁ θ, hdf_f₂ θ, hcos1, hsin0]
      simp
    exact (section_isometry_eq_id_of_fix_and_deriv_id hData isOpen_shellO_S2
      unitSphere2_subset_shellO_S2 (hΦt_sm θ) (hΦ_S2 θ) (hΦ_sec_iso θ)
      hp₀ (hfix θ) hderiv_id q hq).1
  have hω_ne : ω₀ ≠ 0 := by
    intro hω0
    have hall := hfix_all_of_trig Real.pi
      (by rw [hω0, zero_mul, Real.cos_zero])
      (by rw [hω0, zero_mul, Real.sin_zero])
    rcases hΦ_min Real.pi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ with ⟨q, hq, hne⟩
    exact hne (hall q hq)
  have habs_pos : 0 < |ω₀| := abs_pos.mpr hω_ne
  have habs_le_one : |ω₀| ≤ 1 := by
    by_contra hgt
    have hlt : 1 < |ω₀| := not_le.mp hgt
    let θ₁ : ℝ := 2 * Real.pi / |ω₀|
    have hθ₁_pos : 0 < θ₁ := div_pos (by linarith [Real.pi_pos]) habs_pos
    have hθ₁_lt : θ₁ < 2 * Real.pi := by
      dsimp [θ₁]
      rw [div_lt_iff₀ habs_pos]
      nlinarith [Real.pi_pos, hlt]
    have hcos_θ₁ : Real.cos (ω₀ * θ₁) = 1 := by
      rcases le_or_gt 0 ω₀ with hnonneg | hneg
      · have habs : |ω₀| = ω₀ := abs_of_nonneg hnonneg
        dsimp [θ₁]; rw [habs, mul_div_cancel₀ _ hω_ne, Real.cos_two_pi]
      · have habs : |ω₀| = -ω₀ := abs_of_neg hneg
        have hmul : ω₀ * θ₁ = -(2 * Real.pi) := by
          dsimp [θ₁]; rw [habs]; field_simp [hω_ne]
        rw [hmul, Real.cos_neg, Real.cos_two_pi]
    have hsin_θ₁ : Real.sin (ω₀ * θ₁) = 0 := by
      rcases le_or_gt 0 ω₀ with hnonneg | hneg
      · have habs : |ω₀| = ω₀ := abs_of_nonneg hnonneg
        dsimp [θ₁]; rw [habs, mul_div_cancel₀ _ hω_ne, Real.sin_two_pi]
      · have habs : |ω₀| = -ω₀ := abs_of_neg hneg
        have hmul : ω₀ * θ₁ = -(2 * Real.pi) := by
          dsimp [θ₁]; rw [habs]; field_simp [hω_ne]
        rw [hmul, Real.sin_neg, Real.sin_two_pi, neg_zero]
    have hall := hfix_all_of_trig θ₁ hcos_θ₁ hsin_θ₁
    rcases hΦ_min θ₁ ⟨hθ₁_pos, hθ₁_lt⟩ with ⟨q, hq, hne⟩
    exact hne (hall q hq)
  have hcos_2pi : Real.cos (ω₀ * (2 * Real.pi)) = 1 := by
    have hev : Φ_tilde (2 * Real.pi) =ᶠ[𝓝 p₀] (id : Vec3 → Vec3) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds hp₀_sh] with z hz
      exact hΦ_2pi z hz
    have hdf_2pi : fderiv ℝ (Φ_tilde (2 * Real.pi)) p₀ f₁ = f₁ := by
      rw [congr_arg (fun L => L f₁) (hev.fderiv_eq (𝕜 := ℝ)), fderiv_id]; rfl
    have hc_2pi : c_fn (2 * Real.pi) = 1 := by dsimp [c_fn]; rw [hdf_2pi, hf₁]
    rw [← (hcs_trig (2 * Real.pi)).1, hc_2pi]
  have habs_eq_one : |ω₀| = 1 := by
    by_contra hne1
    have hlt1 : |ω₀| < 1 := lt_of_le_of_ne habs_le_one hne1
    have hsin_pos : 0 < Real.sin (|ω₀| * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos habs_pos Real.pi_pos)
        (by nlinarith [Real.pi_pos, hlt1])
    have hcos_abs : Real.cos (2 * (|ω₀| * Real.pi)) = 1 := by
      rcases le_or_gt 0 ω₀ with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg]
        have hrw : 2 * (ω₀ * Real.pi) = ω₀ * (2 * Real.pi) := by ring
        rwa [hrw]
      · rw [abs_of_neg hneg]
        have hrw : 2 * (-ω₀ * Real.pi) = -(ω₀ * (2 * Real.pi)) := by ring
        rw [hrw, Real.cos_neg]; exact hcos_2pi
    have hdouble : Real.cos (2 * (|ω₀| * Real.pi)) =
        1 - 2 * Real.sin (|ω₀| * Real.pi) ^ 2 := by
      have hsq := Real.cos_sq_add_sin_sq (|ω₀| * Real.pi)
      rw [Real.cos_two_mul]
      linarith
    nlinarith [hcos_abs, hdouble, hsin_pos]
  have hω_sq : ω₀ ^ 2 = 1 := by rw [← sq_abs, habs_eq_one]; norm_num
  exact ⟨hfix, hω_sq, hdf_f₁, hdf_f₂⟩

/-- **Normal Geodesic Ball Local Surjectivity Around Any Point `p₀ ∈ unitSphere2` (`0 sorry`)**:
For any `p₀ ∈ unitSphere2`, any `γ_ι(p₀)`-orthonormal tangent basis `(f₁, f₂)` of `T_{p₀} S²`, and
any `0 < ε` (`ε ≤ 2`), there exists an open neighborhood `V₀ ⊆ Vec3` of `p₀` such that every
`q ∈ V₀ ∩ unitSphere2` has the form `q = fst6 (Φ6 1 (pack6 p₀ (u₁ • f₁ + u₂ • f₂)))` with
`u₁ ^ 2 + u₂ ^ 2 < ε ^ 2`. -/
lemma sphere_normal_ball_surj
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ6 : ℝ → Vec6 → Vec6}
    (hOpen_Uinv : IsOpen (cylInvDomain6 g ι))
    (hΦ6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ6)
      ((Set.univ : Set ℝ) ×ˢ cylInvDomain6 g ι))
    (hF6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (cylRestoredVecField6 g ι) (cylInvDomain6 g ι))
    (hΦ6_mem : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι, Φ6 t x ∈ cylInvDomain6 g ι)
    (hΦ6_zero : ∀ x ∈ cylInvDomain6 g ι, Φ6 0 x = x)
    (hΦ6_ode : ∀ t : ℝ, ∀ x ∈ cylInvDomain6 g ι,
      HasDerivAt (fun s => Φ6 s x) (cylRestoredVecField6 g ι (Φ6 t x)) t)
    (hΦ6_sph : ∀ {q₀ v₀ : Vec3}, q₀ ∈ unitSphere2 → @inner ℝ Vec3 _ q₀ v₀ = 0 →
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16 →
      pack6 q₀ v₀ ∈ cylInvDomain6 g ι ∧
      ∀ t : ℝ,
        let qt := fst6 (Φ6 t (pack6 q₀ v₀))
        let vt := snd6 (Φ6 t (pack6 q₀ v₀))
        qt ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ qt vt = 0 ∧
        quadForm4 (g (ι qt)) (fderiv ℝ ι qt vt) =
          quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) ∧
        HasDerivAt (fun s => fst6 (Φ6 s (pack6 q₀ v₀))) vt t ∧
        ∀ k : Fin 3,
          HasDerivAt (fun s => (snd6 (Φ6 s (pack6 q₀ v₀))) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι) qt k i j * vt i * vt j)) t)
    {p₀ f₁ f₂ : Vec3} (hp₀ : p₀ ∈ unitSphere2)
    (hpf₁ : @inner ℝ Vec3 _ p₀ f₁ = 0) (hpf₂ : @inner ℝ Vec3 _ p₀ f₂ = 0)
    (hf₁ : bilin3 (cylMetricMat3 g ι p₀) f₁ f₁ = 1)
    (hf₂ : bilin3 (cylMetricMat3 g ι p₀) f₂ f₂ = 1)
    (hf₁₂ : bilin3 (cylMetricMat3 g ι p₀) f₁ f₂ = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2) :
    ∃ V₀ : Set Vec3, IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      ∀ q ∈ V₀, q ∈ unitSphere2 →
        ∃ u₁ u₂ : ℝ, u₁ ∈ Ioo (-ε) ε ∧ u₂ ∈ Ioo (-ε) ε ∧
          u₁ ^ 2 + u₂ ^ 2 < ε ^ 2 ∧
          fst6 (Φ6 1 (pack6 p₀ (u₁ • f₁ + u₂ • f₂))) = q := by
  let W₀ : Set Vec3 := {w : Vec3 | (w 1) ^ 2 + (w 2) ^ 2 < 9}
  have hOpenW : IsOpen W₀ :=
    isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.pow 2))) continuous_const
  have h0_W : (0 : Vec3) ∈ W₀ := by
    change ((0 : Vec3) 1) ^ 2 + ((0 : Vec3) 2) ^ 2 < 9; simp
  have hlin_tan : ∀ u₁ u₂ : ℝ,
      @inner ℝ Vec3 _ p₀ (u₁ • f₁ + u₂ • f₂) = 0 ∧
      quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ (u₁ • f₁ + u₂ • f₂)) = u₁ ^ 2 + u₂ ^ 2 := by
    intro u₁ u₂
    have htan : @inner ℝ Vec3 _ p₀ (u₁ • f₁ + u₂ • f₂) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hpf₁, hpf₂]; ring
    refine ⟨htan, ?_⟩
    unfold quadForm4
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp₀ htan htan]
    have hp_ne : p₀ ≠ 0 := by
      intro h0; have h1 : ‖p₀‖ = 1 := hp₀; rw [h0, norm_zero] at h1; norm_num at h1
    have hSymm := cylMetricMat3_isSymm hData hp_ne
    have hf₂₁ : bilin3 (cylMetricMat3 g ι p₀) f₂ f₁ = 0 := by
      have hs : ∀ i j : Fin 3, cylMetricMat3 g ι p₀ j i = cylMetricMat3 g ι p₀ i j := fun i j => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
      have hcomm : bilin3 (cylMetricMat3 g ι p₀) f₂ f₁ = bilin3 (cylMetricMat3 g ι p₀) f₁ f₂ := by
        unfold bilin3; simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]; ring
      rw [hcomm, hf₁₂]
    rw [bilin3_add_left, bilin3_add_right, bilin3_add_right,
        bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
        bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
        hf₁, hf₂, hf₁₂, hf₂₁]
    ring
  let Ξ : Vec3 → Vec3 := fun w =>
    (1 + w 0) • fst6 (Φ6 1 (pack6 p₀ ((w 1) • f₁ + (w 2) • f₂)))
  have hpack_maps : ∀ w ∈ W₀,
      pack6 p₀ ((w 1) • f₁ + (w 2) • f₂) ∈ cylInvDomain6 g ι := by
    intro w hw
    have hw_lt : (w 1) ^ 2 + (w 2) ^ 2 < 9 := hw
    rcases hlin_tan (w 1) (w 2) with ⟨htan, hquad⟩
    exact (hΦ6_sph hp₀ htan (by linarith)).1
  have hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ W₀ := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => 1 + w 0) W₀ :=
      contDiffOn_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
    have hv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => (w 1) • f₁ + (w 2) • f₂) W₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn.smul contDiffOn_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.smul contDiffOn_const)
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : Vec3 => ((1 : ℝ), pack6 p₀ ((w 1) • f₁ + (w 2) • f₂))) W₀ :=
      contDiffOn_const.prodMk (contDiffOn_pack6 contDiffOn_const hv_sm)
    exact h1.smul (contDiff_fst6.comp_contDiffOn
      (hΦ6_sm.comp hp_sm fun w hw => ⟨trivial, hpack_maps w hw⟩))
  have hf1_quad : quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ f₁) = 1 := by
    have h := (hlin_tan 1 0).2
    simp only [one_smul, zero_smul, add_zero] at h
    linarith
  have hf2_quad : quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ f₂) = 1 := by
    have h := (hlin_tan 0 1).2
    simp only [one_smul, zero_smul, zero_add] at h
    linarith
  have h0_zero_flow : fst6 (Φ6 1 (pack6 p₀ 0)) = p₀ := by
    have hq0 := (hlin_tan 0 0)
    simp only [zero_smul, add_zero] at hq0
    have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
      hΦ6_sph hp₀ hpf₁ (by linarith [hf1_quad])
      (c := 0) (by simp only [zero_smul]; linarith [hq0.2]) 1
    simp only [zero_smul, zero_mul] at hr
    rw [hr, fst6_pack6, hΦ6_zero _ (hΦ6_sph hp₀ hpf₁ (by linarith [hf1_quad])).1, fst6_pack6]
  have hΞ0 : Ξ 0 = p₀ := by
    simp [Ξ, h0_zero_flow]
  have hΞ_rad : ∀ w ∈ W₀, |w 0| < 1 / 2 → ∃ z ∈ unitSphere2, Ξ w = (1 + w 0) • z := by
    intro w hw _
    have hw_lt : (w 1) ^ 2 + (w 2) ^ 2 < 9 := hw
    rcases hlin_tan (w 1) (w 2) with ⟨htan, hquad⟩
    exact ⟨fst6 (Φ6 1 (pack6 p₀ ((w 1) • f₁ + (w 2) • f₂))),
           ((hΦ6_sph hp₀ htan (by linarith)).2 1).1, rfl⟩
  have hΞ_d0 : DifferentiableAt ℝ Ξ 0 :=
    (hΞ_sm.contDiffAt (hOpenW.mem_nhds h0_W)).differentiableAt (by simp)
  have hdf0 : fderiv ℝ Ξ 0 (basisVec3 0) = p₀ := by
    let γ : ℝ → Vec3 := fun s => s • basisVec3 0
    have hγ_d : HasDerivAt γ (basisVec3 0) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have h1 : HasDerivAt (Ξ ∘ γ) (fderiv ℝ Ξ 0 (basisVec3 0)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (γ 0) := by simp [γ, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := γ) 0 hf hγ_d
    have hfn : (Ξ ∘ γ) = fun s : ℝ => (1 + s) • p₀ := by
      ext s
      simp [Ξ, γ, basisVec3, h0_zero_flow]
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) • p₀) p₀ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const p₀
    rw [hfn] at h1
    exact h1.unique h2
  have hdf1 : fderiv ℝ Ξ 0 (basisVec3 1) = f₁ := by
    let γ : ℝ → Vec3 := fun s => s • basisVec3 1
    have hγ_d : HasDerivAt γ (basisVec3 1) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 1)
    have h1 : HasDerivAt (Ξ ∘ γ) (fderiv ℝ Ξ 0 (basisVec3 1)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (γ 0) := by simp [γ, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := γ) 0 hf hγ_d
    have hev : (Ξ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => fst6 (Φ6 s (pack6 p₀ f₁)) := by
      filter_upwards [isOpen_lt continuous_abs (continuous_const (y := (3 : ℝ))) |>.mem_nhds
        (by norm_num)] with s hs
      have hs_abs : |s| < 3 := hs
      have hsf_lt : quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ (s • f₁)) < 16 := by
        have hq := (hlin_tan s 0).2
        simp only [zero_smul, add_zero] at hq
        have hs2_lt : s ^ 2 < 9 := by rw [← sq_abs]; nlinarith [hs_abs, abs_nonneg s]
        linarith
      have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
        hΦ6_sph hp₀ hpf₁ (by linarith [hf1_quad]) hsf_lt 1
      have hXi : (Ξ ∘ γ) s = fst6 (Φ6 1 (pack6 p₀ (s • f₁))) := by
        simp [Ξ, γ, basisVec3]
      rw [hXi, hr, fst6_pack6, mul_one]
    have h2 : HasDerivAt (fun s : ℝ => fst6 (Φ6 s (pack6 p₀ f₁))) f₁ 0 := by
      have hsp := (hΦ6_sph hp₀ hpf₁ (by linarith [hf1_quad])).2 0
      have hv0 : snd6 (Φ6 0 (pack6 p₀ f₁)) = f₁ := by
        rw [hΦ6_zero _ (hΦ6_sph hp₀ hpf₁ (by linarith [hf1_quad])).1, snd6_pack6]
      have hd := hsp.2.2.2.1
      rwa [hv0] at hd
    exact (hev.hasDerivAt_iff.mp h1).unique h2
  have hdf2 : fderiv ℝ Ξ 0 (basisVec3 2) = f₂ := by
    let γ : ℝ → Vec3 := fun s => s • basisVec3 2
    have hγ_d : HasDerivAt γ (basisVec3 2) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 2)
    have h1 : HasDerivAt (Ξ ∘ γ) (fderiv ℝ Ξ 0 (basisVec3 2)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (γ 0) := by simp [γ, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := γ) 0 hf hγ_d
    have hev : (Ξ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => fst6 (Φ6 s (pack6 p₀ f₂)) := by
      filter_upwards [isOpen_lt continuous_abs (continuous_const (y := (3 : ℝ))) |>.mem_nhds
        (by norm_num)] with s hs
      have hs_abs : |s| < 3 := hs
      have hsf_lt : quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ (s • f₂)) < 16 := by
        have hq := (hlin_tan 0 s).2
        simp only [zero_smul, zero_add] at hq
        have hs2_lt : s ^ 2 < 9 := by rw [← sq_abs]; nlinarith [hs_abs, abs_nonneg s]
        linarith
      have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
        hΦ6_sph hp₀ hpf₂ (by linarith [hf2_quad]) hsf_lt 1
      have hXi : (Ξ ∘ γ) s = fst6 (Φ6 1 (pack6 p₀ (s • f₂))) := by
        simp [Ξ, γ, basisVec3]
      rw [hXi, hr, fst6_pack6, mul_one]
    have h2 : HasDerivAt (fun s : ℝ => fst6 (Φ6 s (pack6 p₀ f₂))) f₂ 0 := by
      have hsp := (hΦ6_sph hp₀ hpf₂ (by linarith [hf2_quad])).2 0
      have hv0 : snd6 (Φ6 0 (pack6 p₀ f₂)) = f₂ := by
        rw [hΦ6_zero _ (hΦ6_sph hp₀ hpf₂ (by linarith [hf2_quad])).1, snd6_pack6]
      have hd := hsp.2.2.2.1
      rwa [hv0] at hd
    exact (hev.hasDerivAt_iff.mp h1).unique h2
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0; have h1 : bilin3 (cylMetricMat3 g ι p₀) 0 0 = 0 := by unfold bilin3; simp
    rw [h0, h1] at hf₁; norm_num at hf₁
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0; have h1 : bilin3 (cylMetricMat3 g ι p₀) 0 0 = 0 := by unfold bilin3; simp
    rw [h0, h1] at hf₂; norm_num at hf₂
  rcases local_vec3_sphere_surj_of_orthogonal_deriv hData hOpenW h0_W hΞ_sm hp₀ hΞ0 hΞ_rad
      hdf0 hdf1 hdf2 hpf₁ hpf₂ hf₁_ne hf₂_ne hf₁₂ hε_pos with
    ⟨V₀, hOpenV, hp_V, hsurj⟩
  refine ⟨V₀, hOpenV, hp_V, fun q hq_V hq_S2 => ?_⟩
  rcases hsurj q hq_V hq_S2 with ⟨u₁, u₂, hu₁, hu₂, hsq, hΞq⟩
  refine ⟨u₁, u₂, hu₁, hu₂, hsq, ?_⟩
  dsimp [Ξ] at hΞq
  rw [add_zero, one_smul] at hΞq
  have _ := hε_le
  exact hΞq

/-- **Cylindrical Meridian-Orbit Strip Local Surjectivity Around Any Non-Pole Point (`0 sorry`)**:
For any `p₀ ∈ unitSphere2` with `Z_rad p₀ ≠ 0`, any `γ_ι(p₀)`-unit `e₀ ∈ T_{p₀} S²` orthogonal to
`Z_rad p₀`, and any `0 < ε`, there exists an open neighborhood `V₀ ⊆ Vec3` of `p₀` such that every
`q ∈ V₀ ∩ unitSphere2` has the form `q = Φ_tilde θ (fst6 (Φ6 u (pack6 p₀ e₀)))` with
`u ∈ Ioo (-ε) ε` and `θ ∈ Ioo (-ε) ε`. -/
lemma sphere_meridian_strip_surj
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {Φ_tilde : ℝ → Vec3 → Vec3} {Z_rad : Vec3 → Vec3}
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
      ((Set.univ : Set ℝ) ×ˢ shellO_S2))
    (hΦ_S2 : ∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2)
    (hΦ_zero : ∀ q ∈ shellO_S2, Φ_tilde 0 q = q)
    (hΦ_deriv : ∀ θ : ℝ, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ)
    {Φ6 : ℝ → Vec6 → Vec6}
    (hΦ6_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ6)
      ((Set.univ : Set ℝ) ×ˢ cylInvDomain6 g ι))
    (hΦ6_zero : ∀ x ∈ cylInvDomain6 g ι, Φ6 0 x = x)
    (hΦ6_sph : ∀ {q₀ v₀ : Vec3}, q₀ ∈ unitSphere2 → @inner ℝ Vec3 _ q₀ v₀ = 0 →
      quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) < 16 →
      pack6 q₀ v₀ ∈ cylInvDomain6 g ι ∧
      ∀ t : ℝ,
        let qt := fst6 (Φ6 t (pack6 q₀ v₀))
        let vt := snd6 (Φ6 t (pack6 q₀ v₀))
        qt ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ qt vt = 0 ∧
        quadForm4 (g (ι qt)) (fderiv ℝ ι qt vt) =
          quadForm4 (g (ι q₀)) (fderiv ℝ ι q₀ v₀) ∧
        HasDerivAt (fun s => fst6 (Φ6 s (pack6 q₀ v₀))) vt t ∧
        ∀ k : Fin 3,
          HasDerivAt (fun s => (snd6 (Φ6 s (pack6 q₀ v₀))) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι) qt k i j * vt i * vt j)) t)
    {p₀ e₀ : Vec3} (hp₀ : p₀ ∈ unitSphere2) (hpe₀ : @inner ℝ Vec3 _ p₀ e₀ = 0)
    (he₀ : bilin3 (cylMetricMat3 g ι p₀) e₀ e₀ = 1)
    (hpZ : @inner ℝ Vec3 _ p₀ (Z_rad p₀) = 0) (hZ_ne : Z_rad p₀ ≠ 0)
    (heZ : bilin3 (cylMetricMat3 g ι p₀) e₀ (Z_rad p₀) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V₀ : Set Vec3, IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      ∀ q ∈ V₀, q ∈ unitSphere2 →
        ∃ u θ : ℝ, u ∈ Ioo (-ε) ε ∧ θ ∈ Ioo (-ε) ε ∧
          Φ_tilde θ (fst6 (Φ6 u (pack6 p₀ e₀))) = q := by
  have he₀_quad : quadForm4 (g (ι p₀)) (fderiv ℝ ι p₀ e₀) = 1 := by
    unfold quadForm4
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp₀ hpe₀ hpe₀, he₀]
  have hx₀ := hΦ6_sph hp₀ hpe₀ (by linarith [he₀_quad])
  let γ_geo : ℝ → Vec3 := fun u => fst6 (Φ6 u (pack6 p₀ e₀))
  have hγ_S2 : ∀ u : ℝ, γ_geo u ∈ unitSphere2 := fun u => (hx₀.2 u).1
  have hγ_0 : γ_geo 0 = p₀ := by dsimp [γ_geo]; rw [hΦ6_zero _ hx₀.1, fst6_pack6]
  have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ_geo := by
    refine contDiff_fst6.comp ?_
    exact contDiff_iff_contDiffAt.mpr fun u =>
      (hΦ6_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ _ => ⟨trivial, hx₀.1⟩)).contDiffAt univ_mem
  let Ξ : Vec3 → Vec3 := fun w => (1 + w 0) • Φ_tilde (w 2) (γ_geo (w 1))
  have hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ (Set.univ : Set Vec3) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => 1 + w 0) Set.univ :=
      contDiffOn_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
    have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec3 => (w 2, γ_geo (w 1))) Set.univ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.prodMk
        (hγ_sm.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).contDiffOn
    exact h1.smul (hΦ_sm.comp hp_sm fun w _ =>
      ⟨trivial, unitSphere2_subset_shellO_S2 (hγ_S2 (w 1))⟩)
  have hΞ0 : Ξ 0 = p₀ := by
    simp [Ξ, hγ_0, hΦ_zero p₀ (unitSphere2_subset_shellO_S2 hp₀)]
  have hΞ_rad : ∀ w ∈ (Set.univ : Set Vec3), |w 0| < 1 / 2 →
      ∃ z ∈ unitSphere2, Ξ w = (1 + w 0) • z := fun w _ _ =>
    ⟨Φ_tilde (w 2) (γ_geo (w 1)), hΦ_S2 (w 2) (hγ_S2 (w 1)), rfl⟩
  have hΞ_d0 : DifferentiableAt ℝ Ξ 0 :=
    (hΞ_sm.contDiffAt univ_mem).differentiableAt (by simp)
  have hdf0 : fderiv ℝ Ξ 0 (basisVec3 0) = p₀ := by
    let α : ℝ → Vec3 := fun s => s • basisVec3 0
    have hα_d : HasDerivAt α (basisVec3 0) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have h1 : HasDerivAt (Ξ ∘ α) (fderiv ℝ Ξ 0 (basisVec3 0)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (α 0) := by simp [α, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := α) 0 hf hα_d
    have hfn : (Ξ ∘ α) = fun s : ℝ => (1 + s) • p₀ := by
      ext s
      simp [Ξ, α, basisVec3, hγ_0, hΦ_zero p₀ (unitSphere2_subset_shellO_S2 hp₀)]
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) • p₀) p₀ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const p₀
    rw [hfn] at h1; exact h1.unique h2
  have hdf1 : fderiv ℝ Ξ 0 (basisVec3 1) = e₀ := by
    let α : ℝ → Vec3 := fun s => s • basisVec3 1
    have hα_d : HasDerivAt α (basisVec3 1) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 1)
    have h1 : HasDerivAt (Ξ ∘ α) (fderiv ℝ Ξ 0 (basisVec3 1)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (α 0) := by simp [α, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := α) 0 hf hα_d
    have hfn : (Ξ ∘ α) = γ_geo := by
      ext s
      simp [Ξ, α, basisVec3, hΦ_zero (γ_geo s) (unitSphere2_subset_shellO_S2 (hγ_S2 s))]
    have h2 : HasDerivAt γ_geo e₀ 0 := by
      have hd := (hx₀.2 0).2.2.2.1
      have hv0 : snd6 (Φ6 0 (pack6 p₀ e₀)) = e₀ := by rw [hΦ6_zero _ hx₀.1, snd6_pack6]
      rwa [hv0] at hd
    rw [hfn] at h1; exact h1.unique h2
  have hdf2 : fderiv ℝ Ξ 0 (basisVec3 2) = Z_rad p₀ := by
    let α : ℝ → Vec3 := fun s => s • basisVec3 2
    have hα_d : HasDerivAt α (basisVec3 2) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 2)
    have h1 : HasDerivAt (Ξ ∘ α) (fderiv ℝ Ξ 0 (basisVec3 2)) 0 := by
      have hf : HasFDerivAt Ξ (fderiv ℝ Ξ 0) (α 0) := by simp [α, hΞ_d0.hasFDerivAt]
      exact HasFDerivAt.comp_hasDerivAt (f := α) 0 hf hα_d
    have hfn : (Ξ ∘ α) = fun s : ℝ => Φ_tilde s p₀ := by
      ext s
      simp [Ξ, α, basisVec3, hγ_0]
    have h2 : HasDerivAt (fun s : ℝ => Φ_tilde s p₀) (Z_rad p₀) 0 := by
      have hp_sh := unitSphere2_subset_shellO_S2 hp₀
      have hd := hΦ_deriv 0 p₀ hp_sh
      rwa [hΦ_zero p₀ hp_sh] at hd
    rw [hfn] at h1; exact h1.unique h2
  have he₀_ne : e₀ ≠ 0 := by
    intro h0; have h1 : bilin3 (cylMetricMat3 g ι p₀) 0 0 = 0 := by unfold bilin3; simp
    rw [h0, h1] at he₀; norm_num at he₀
  rcases local_vec3_sphere_surj_of_orthogonal_deriv hData isOpen_univ trivial hΞ_sm hp₀ hΞ0 hΞ_rad
      hdf0 hdf1 hdf2 hpe₀ hpZ he₀_ne hZ_ne heZ hε with
    ⟨V₀, hOpenV, hp_V, hsurj⟩
  refine ⟨V₀, hOpenV, hp_V, fun q hq_V hq_S2 => ?_⟩
  rcases hsurj q hq_V hq_S2 with ⟨u, θ, hu, hθ, _, hΞq⟩
  refine ⟨u, θ, hu, hθ, ?_⟩
  dsimp [Ξ, γ_geo] at hΞq
  rw [add_zero, one_smul] at hΞq
  exact hΞq

private lemma exists_polar_of_real_pair (u₁ u₂ : ℝ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = u₁ ^ 2 + u₂ ^ 2 ∧
      ∃ θ : ℝ, u₁ = ρ * Real.cos θ ∧ u₂ = ρ * Real.sin θ := by
  let ρ : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_sq : ρ ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨ρ, hρ_nn, hρ_sq, ?_⟩
  by_cases hρ0 : ρ = 0
  · have h0 : u₁ ^ 2 + u₂ ^ 2 = 0 := by
      have hp0 : ρ ^ 2 = 0 := by rw [hρ0]; norm_num
      linarith [hρ_sq, hp0]
    exact ⟨0, by rw [hρ0, zero_mul]; nlinarith [sq_nonneg u₁, sq_nonneg u₂, h0],
      by rw [hρ0, zero_mul]; nlinarith [sq_nonneg u₁, sq_nonneg u₂, h0]⟩
  · let a : ℝ := u₁ / ρ
    let b : ℝ := u₂ / ρ
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← add_div, ← hρ_sq, div_self (pow_ne_zero 2 hρ0)]
    have ha_mem : a ∈ Set.uIcc (Real.cos 0) (Real.cos Real.pi) := by
      rw [Real.cos_zero, Real.cos_pi, Set.uIcc_of_ge (by norm_num)]
      exact ⟨by nlinarith [hab_sq, sq_nonneg b, sq_nonneg (a + 1)],
             by nlinarith [hab_sq, sq_nonneg b, sq_nonneg (a - 1)]⟩
    rcases intermediate_value_uIcc Real.continuous_cos.continuousOn ha_mem with ⟨α, hα_u, hcos_α⟩
    rw [Set.uIcc_of_le Real.pi_pos.le] at hα_u
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc hα_u
    have hsin_sq : Real.sin α ^ 2 = b ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq α
      rw [hcos_α] at h1
      linarith [hab_sq, h1]
    have hsin_abs : Real.sin α = |b| := by
      rw [← Real.sqrt_sq hsin_nn, hsin_sq, Real.sqrt_sq_eq_abs]
    by_cases hb : 0 ≤ b
    · refine ⟨α, ?_, ?_⟩
      · rw [hcos_α]; dsimp [a]; exact (mul_div_cancel₀ u₁ hρ0).symm
      · rw [hsin_abs, abs_of_nonneg hb]; dsimp [b]; exact (mul_div_cancel₀ u₂ hρ0).symm
    · refine ⟨-α, ?_, ?_⟩
      · rw [Real.cos_neg, hcos_α]; dsimp [a]; exact (mul_div_cancel₀ u₁ hρ0).symm
      · rw [Real.sin_neg, hsin_abs, abs_of_neg (not_le.mp hb), neg_neg]
        dsimp [b]; exact (mul_div_cancel₀ u₂ hρ0).symm

private lemma contDiff_sqrt_comp_pos {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hpos : ∀ s : ℝ, 0 < f s) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (f s)) := by
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.log (f s)) :=
    hf.log fun s => (hpos s).ne'
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log (f s))) :=
    (contDiff_const.mul hlog).exp
  have hfn : (fun s : ℝ => Real.sqrt (f s)) =
      fun s : ℝ => Real.exp ((1 / 2 : ℝ) * Real.log (f s)) := by
    ext s
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log (f s))) ^ 2 = f s := by
      rw [sq, ← Real.exp_add]
      have h2 : (1 / 2 : ℝ) * Real.log (f s) + (1 / 2 : ℝ) * Real.log (f s) = Real.log (f s) := by
        ring
      rw [h2, Real.exp_log (hpos s)]
    calc Real.sqrt (f s)
        = Real.sqrt ((Real.exp ((1 / 2 : ℝ) * Real.log (f s))) ^ 2) := by rw [hsq]
      _ = Real.exp ((1 / 2 : ℝ) * Real.log (f s)) := Real.sqrt_sq (Real.exp_pos _).le
  rwa [hfn]

private lemma contDiffOn_cylRestoredVecField6_cylInvDomain6
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cylRestoredVecField6 g ι) (cylInvDomain6 g ι) := by
  have hsub_sh : ∀ x ∈ cylInvDomain6 g ι, fst6 x ∈ shellO_S2 := fun _ hx =>
    ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
  have hnz : ∀ x ∈ cylInvDomain6 g ι, fst6 x ≠ 0 := by
    intro x hx h0; have h1 : (3 / 5 : ℝ) < ‖fst6 x‖ := hx.1; rw [h0, norm_zero] at h1; norm_num at h1
  have hnorm_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec6 => ‖fst6 x‖) (cylInvDomain6 g ι) :=
    (contDiffOn_norm_vec3 (U := shellO_S2) fun q hq h0 => by
      have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1; rw [h0, norm_zero] at h1; norm_num at h1).comp
      contDiff_fst6.contDiffOn hsub_sh
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec6 => Real.log ‖fst6 x‖) (cylInvDomain6 g ι) :=
    hnorm_sm.log fun x hx => norm_ne_zero_iff.mpr (hnz x hx)
  refine contDiffOn_pack6 contDiff_snd6.contDiffOn ?_
  refine contDiffOn_vec3_of_coords fun k => ?_
  simp only [cylRestoredAccel3, WithLp.equiv_symm_apply]
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec6 => ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 (cylMetricMat3 g ι) (fst6 x) k i j * snd6 x i * snd6 x j)
      (cylInvDomain6 g ι) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((contDiffOn_christoffel3_cylMetricMat3 hData k i j).comp
        contDiff_fst6.contDiffOn hsub_sh).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd6).contDiffOn).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd6).contDiffOn
  exact hsum.neg.sub
    (hlog_sm.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst6).contDiffOn)

/-- **Step 1B-2A Main Theorem: Pole-to-Pole Meridian Shooting, Jacobi Circumference Radius
`R_jac`, Smooth Normal-Coordinate Pole Charts, and Global Axisymmetric Decomposition of
`unitSphere2` (`0 sorry`)**

For any smooth 4D stationary pure-vacuum rotating mean-degenerate horizon cross-section
`(g, T, ΦT, Ω, H, f_H, ι)`, there exist:
* a global radial `2π`-periodic `SO(2)` `cylMetricMat3`-isometry flow `Φ_tilde : ℝ → Vec3 → Vec3`
  on `shellO_S2` (`Φ_tilde θ` preserving `unitSphere2`) with generator `Z_rad : Vec3 → Vec3` and
  nonzero angular velocity `Ω_rot ≠ 0` (`Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q` on
  `unitSphere2`),
* distinct south and north poles `p_minus, p_plus ∈ unitSphere2` (`p_plus ≠ p_minus`) where
  `Z_rad p_minus = 0` and `Z_rad p_plus = 0`,
* a globally `C^∞` unit-speed meridian geodesic `m : ℝ → Vec3` on `(unitSphere2, γ_ι)` with
  velocity `m' : ℝ → Vec3`, oriented unit normal `J_perp : ℝ → Vec3`, Jacobi circumference radius
  `R_jac : ℝ → ℝ`, and pole-to-pole arc length `L_mer > 0` (`m 0 = p_minus`, `m L_mer = p_plus`),
* exact Clairaut relation `Z_rad (m s) = R_jac s • J_perp s`, strict interior positivity
  `∀ s ∈ Ioo 0 L_mer, 0 < R_jac s`, pole boundary values `R_jac 0 = 0`, `R_jac L_mer = 0`,
  `HasDerivAt R_jac 1 0`, `HasDerivAt R_jac (-1) L_mer`, and odd pole reflection symmetries
  `m (-s) = Φ_tilde π (m s)`, `R_jac (-s) = - R_jac s`,
  `m (L_mer + s) = Φ_tilde π (m (L_mer - s))`, `R_jac (L_mer - s) = - R_jac (L_mer + s)`,
* smooth 2D normal-coordinate pole charts `E_minus, E_plus : ℝ × ℝ → Vec3` on
  `{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15}` satisfying
  `E_minus (ρ * cos θ, ρ * sin θ) = Φ_tilde θ (m ρ)` and
  `E_plus (ρ * cos θ, ρ * sin θ) = Φ_tilde θ (m (L_mer - ρ))` for `ρ ^ 2 < 15`, and
* global surjectivity `∀ q ∈ unitSphere2, ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * π), Φ_tilde θ (m s) = q`. -/
theorem exists_meridian_axisymmetric_decomposition
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (Φ_tilde : ℝ → Vec3 → Vec3) (Z_rad : Vec3 → Vec3)
      (Ω_rot : ℝ) (p_minus p_plus e₁ e₂ : Vec3)
      (m m' J_perp : ℝ → Vec3) (R_jac : ℝ → ℝ) (L_mer : ℝ)
      (E_minus E_plus : ℝ × ℝ → Vec3),
      Ω_rot ≠ 0 ∧
      0 < L_mer ∧
      p_minus ∈ unitSphere2 ∧
      p_plus ∈ unitSphere2 ∧
      p_plus ≠ p_minus ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ_tilde)
        ((Set.univ : Set ℝ) ×ˢ shellO_S2) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Z_rad shellO_S2 ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ‖Φ_tilde θ q‖ = ‖q‖) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) shellO_S2 shellO_S2) ∧
      (∀ θ : ℝ, MapsTo (Φ_tilde θ) unitSphere2 unitSphere2) ∧
      (∀ q ∈ shellO_S2, Φ_tilde 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ₁ + θ₂) q = Φ_tilde θ₁ (Φ_tilde θ₂ q)) ∧
      (∀ q ∈ shellO_S2, Φ_tilde (2 * Real.pi) q = q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Φ_tilde (θ + 2 * Real.pi) q = Φ_tilde θ q) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        HasDerivAt (fun s => Φ_tilde s q) (Z_rad (Φ_tilde θ q)) θ) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2,
        Z_rad (Φ_tilde θ q) = fderiv ℝ (Φ_tilde θ) q (Z_rad q)) ∧
      (∀ q ∈ unitSphere2,
        Z_rad q = Ω_rot⁻¹ • sectionShiftParam3 g T ι q ∧
        @inner ℝ Vec3 _ q (Z_rad q) = 0) ∧
      (∀ θ : ℝ, ∀ {q v : Vec3}, q ∈ unitSphere2 → @inner ℝ Vec3 _ q v = 0 →
        @inner ℝ Vec3 _ (Φ_tilde θ q) (fderiv ℝ (Φ_tilde θ) q v) = 0) ∧
      (∀ θ : ℝ, ∀ q ∈ shellO_S2, ∀ u w : Vec3,
        bilin3 (cylMetricMat3 g ι (Φ_tilde θ q))
          (fderiv ℝ (Φ_tilde θ) q u) (fderiv ℝ (Φ_tilde θ) q w) =
          bilin3 (cylMetricMat3 g ι q) u w) ∧
      Z_rad p_minus = 0 ∧
      Z_rad p_plus = 0 ∧
      (∀ θ : ℝ, Φ_tilde θ p_minus = p_minus ∧ Φ_tilde θ p_plus = p_plus) ∧
      @inner ℝ Vec3 _ p_minus e₁ = 0 ∧
      @inner ℝ Vec3 _ p_minus e₂ = 0 ∧
      quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus e₁) = 1 ∧
      quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus e₂) = 1 ∧
      bilinForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus e₁) (fderiv ℝ ι p_minus e₂) = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) m ∧
      ContDiff ℝ (⊤ : ℕ∞) m' ∧
      ContDiff ℝ (⊤ : ℕ∞) J_perp ∧
      ContDiff ℝ (⊤ : ℕ∞) R_jac ∧
      m 0 = p_minus ∧
      m' 0 = e₁ ∧
      J_perp 0 = e₂ ∧
      m L_mer = p_plus ∧
      (∀ s : ℝ,
        m s ∈ unitSphere2 ∧
        @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
        @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
        bilin3 (cylMetricMat3 g ι (m s)) (m' s) (m' s) = 1 ∧
        bilin3 (cylMetricMat3 g ι (m s)) (J_perp s) (J_perp s) = 1 ∧
        bilin3 (cylMetricMat3 g ι (m s)) (m' s) (J_perp s) = 0 ∧
        HasDerivAt m (m' s) s ∧
        ∀ k : Fin 3,
          HasDerivAt (fun τ => (m' τ) k)
            (-(∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 (cylMetricMat3 g ι) (m s) k i j * m' s i * m' s j)) s) ∧
      (∀ s : ℝ, Z_rad (m s) = R_jac s • J_perp s) ∧
      (∀ θ s : ℝ,
        Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s))) ∧
      R_jac 0 = 0 ∧
      R_jac L_mer = 0 ∧
      HasDerivAt R_jac 1 0 ∧
      HasDerivAt R_jac (-1) L_mer ∧
      (∀ s ∈ Ioo 0 L_mer, 0 < R_jac s) ∧
      (∀ s : ℝ, m (-s) = Φ_tilde Real.pi (m s) ∧ R_jac (-s) = - R_jac s) ∧
      (∀ s : ℝ,
        m (L_mer + s) = Φ_tilde Real.pi (m (L_mer - s)) ∧
        R_jac (L_mer - s) = - R_jac (L_mer + s)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_minus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) E_plus {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15} ∧
      E_minus (0, 0) = p_minus ∧
      E_plus (0, 0) = p_plus ∧
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 15 →
        E_minus p ∈ unitSphere2 ∧ E_plus p ∈ unitSphere2) ∧
      (∀ ρ θ : ℝ, ρ ^ 2 < 15 →
        E_minus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m ρ) ∧
        E_plus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m (L_mer - ρ))) ∧
      (∀ q ∈ unitSphere2,
        ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q) := by
  rcases exists_radial_periodic_killing_flow_on_shellO_S2 hData with
    ⟨Φ_tilde, Z_rad, Ω_rot, p_minus, e₁, e₂,
     hΩ_ne, hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2,
     hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi, hΦ_min,
     hΦ_deriv, hZ_push, hZ_S2, hΦ_tan, hΦ_iso,
     hp_minus, hZ_minus, _, hΦ_minus,
     hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂, hdf_e₁, hdf_e₂⟩
  rcases exists_complete_sphere_geodesic_flow hData with
    ⟨Φ6, hOpen_Uinv, hΦ6_sm, hΦ6_mem, hΦ6_zero, hΦ6_ode, hΦ6_add, hΦ6_sph⟩
  have hF6_sm := contDiffOn_cylRestoredVecField6_cylInvDomain6 hData
  have hΦt_sm : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_tilde θ) shellO_S2 := fun θ =>
    hΦ_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hq => ⟨trivial, hq⟩)
  have hbilin_comm_S2 : ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ a b : Vec3,
      bilin3 (cylMetricMat3 g ι q) b a = bilin3 (cylMetricMat3 g ι q) a b := by
    intro q hq a b
    have hq_ne : q ≠ 0 := by
      intro h0; have h1 : ‖q‖ = 1 := hq; rw [h0, norm_zero] at h1; norm_num at h1
    have hSymm := cylMetricMat3_isSymm hData hq_ne
    have hs : ∀ i j : Fin 3, cylMetricMat3 g ι q j i = cylMetricMat3 g ι q i j := fun i j => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
    unfold bilin3; simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]; ring
  have he₁_G : bilin3 (cylMetricMat3 g ι p_minus) e₁ e₁ = 1 := by
    rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp_minus hpe₁ hpe₁]
    exact he₁_sq
  have he₂_G : bilin3 (cylMetricMat3 g ι p_minus) e₂ e₂ = 1 := by
    rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp_minus hpe₂ hpe₂]
    exact he₂_sq
  have he₁₂_G : bilin3 (cylMetricMat3 g ι p_minus) e₁ e₂ = 0 := by
    rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp_minus hpe₁ hpe₂]
    exact he₁₂
  -- Orient spherePerp3 so that spherePerp3 g ι ε_or p_minus e₁ = e₂
  obtain ⟨ε_or, hε_def⟩ :
      ∃ ε_or : ℝ,
        ε_or = bilin3 (cylMetricMat3 g ι p_minus) (spherePerp3 g ι 1 p_minus e₁) e₂ :=
    ⟨_, rfl⟩
  have hε_sq : ε_or ^ 2 = 1 := by
    have hJ1 := spherePerp3_orthonormal hData (by norm_num : (1 : ℝ) ^ 2 = 1) hp_minus hpe₁ he₁_G
    have hexp := tangent_eq_orthonormal_expansion hData hp_minus hpe₁ hpe₂ he₁_G he₂_G he₁₂_G hJ1.2.1
    rw [hJ1.2.2.1, zero_smul, zero_add, ← hε_def] at hexp
    have hsq := hJ1.2.2.2.2.1
    rw [hexp, bilin3_smul_left, bilin3_smul_right, he₂_G] at hsq
    nlinarith only [hsq]
  have hJ_at_e₁ : spherePerp3 g ι ε_or p_minus e₁ = e₂ := by
    have hJ1 := spherePerp3_orthonormal hData (by norm_num : (1 : ℝ) ^ 2 = 1) hp_minus hpe₁ he₁_G
    have hexp := tangent_eq_orthonormal_expansion hData hp_minus hpe₁ hpe₂ he₁_G he₂_G he₁₂_G hJ1.2.1
    rw [hJ1.2.2.1, zero_smul, zero_add, ← hε_def] at hexp
    have hrel : spherePerp3 g ι ε_or p_minus e₁ = ε_or • spherePerp3 g ι 1 p_minus e₁ := by
      dsimp [spherePerp3]; rw [smul_smul]; congr 1; ring
    rw [hrel, hexp, smul_smul, ← sq, hε_sq, one_smul]
  -- Shoot the meridian geodesic m(s) from (p_minus, e₁)
  obtain ⟨m, m', hm_def, hm'_def⟩ :
      ∃ (m m' : ℝ → Vec3),
        (∀ s : ℝ, m s = fst6 (Φ6 s (pack6 p_minus e₁))) ∧
        (∀ s : ℝ, m' s = snd6 (Φ6 s (pack6 p_minus e₁))) :=
    ⟨fun s => fst6 (Φ6 s (pack6 p_minus e₁)),
     fun s => snd6 (Φ6 s (pack6 p_minus e₁)),
     fun _ => rfl, fun _ => rfl⟩
  obtain ⟨J_perp, hJ_def⟩ :
      ∃ J_perp : ℝ → Vec3, ∀ s : ℝ, J_perp s = spherePerp3 g ι ε_or (m s) (m' s) :=
    ⟨fun s => spherePerp3 g ι ε_or (m s) (m' s), fun _ => rfl⟩
  obtain ⟨R_jac, hR_def⟩ :
      ∃ R_jac : ℝ → ℝ,
        ∀ s : ℝ, R_jac s = bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (J_perp s) :=
    ⟨fun s => bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (J_perp s), fun _ => rfl⟩
  have hx_mer := hΦ6_sph hp_minus hpe₁ (by linarith [he₁_sq])
  have hm_0 : m 0 = p_minus := by rw [hm_def, hΦ6_zero _ hx_mer.1, fst6_pack6]
  have hm'_0 : m' 0 = e₁ := by rw [hm'_def, hΦ6_zero _ hx_mer.1, snd6_pack6]
  have hJ_0 : J_perp 0 = e₂ := by rw [hJ_def, hm_0, hm'_0, hJ_at_e₁]
  have hm_geo : ∀ s : ℝ,
      m s ∈ unitSphere2 ∧
      @inner ℝ Vec3 _ (m s) (m' s) = 0 ∧
      bilin3 (cylMetricMat3 g ι (m s)) (m' s) (m' s) = 1 ∧
      HasDerivAt m (m' s) s ∧
      ∀ k : Fin 3,
        HasDerivAt (fun τ => (m' τ) k)
          (-(∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 (cylMetricMat3 g ι) (m s) k i j * m' s i * m' s j)) s := by
    intro s
    have hsp := hx_mer.2 s
    have hms : m s ∈ unitSphere2 := by rw [hm_def]; exact hsp.1
    have htan : @inner ℝ Vec3 _ (m s) (m' s) = 0 := by rw [hm_def, hm'_def]; exact hsp.2.1
    have hquad : quadForm4 (g (ι (m s))) (fderiv ℝ ι (m s) (m' s)) = 1 := by
      rw [hm_def, hm'_def, hsp.2.2.1, he₁_sq]
    have hG : bilin3 (cylMetricMat3 g ι (m s)) (m' s) (m' s) = 1 := by
      rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hms htan htan]
      exact hquad
    have hd_m : HasDerivAt m (m' s) s := by
      have hfn : m = fun τ => fst6 (Φ6 τ (pack6 p_minus e₁)) := funext hm_def
      rw [hfn, hm'_def]; exact hsp.2.2.2.1
    refine ⟨hms, htan, hG, hd_m, fun k => ?_⟩
    have hfn' : (fun τ => (m' τ) k) =
        fun τ => (snd6 (Φ6 τ (pack6 p_minus e₁))) k := funext fun τ => by rw [hm'_def]
    rw [hfn', hm_def, hm'_def]
    exact hsp.2.2.2.2 k
  have hJ_frame : ∀ s : ℝ,
      0 < bilin3 (cylMetricMat3 g ι (m s)) (perpRaw3 g ι (m s) (m' s)) (perpRaw3 g ι (m s) (m' s)) ∧
      @inner ℝ Vec3 _ (m s) (J_perp s) = 0 ∧
      bilin3 (cylMetricMat3 g ι (m s)) (J_perp s) (m' s) = 0 ∧
      bilin3 (cylMetricMat3 g ι (m s)) (m' s) (J_perp s) = 0 ∧
      bilin3 (cylMetricMat3 g ι (m s)) (J_perp s) (J_perp s) = 1 := by
    intro s
    rcases hm_geo s with ⟨hms, htan, hG, _, _⟩
    have hJ := spherePerp3_orthonormal hData hε_sq hms htan hG
    rw [← hJ_def s] at hJ
    exact ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1⟩
  -- C^∞ smoothness of m, m', J_perp, R_jac on ℝ
  have hγ6_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Φ6 s (pack6 p_minus e₁)) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      (hΦ6_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ _ => ⟨trivial, hx_mer.1⟩)).contDiffAt univ_mem
  have hm_sm : ContDiff ℝ (⊤ : ℕ∞) m := by
    have hfn : m = fun s => fst6 (Φ6 s (pack6 p_minus e₁)) := funext hm_def
    rw [hfn]; exact contDiff_fst6.comp hγ6_sm
  have hm'_sm : ContDiff ℝ (⊤ : ℕ∞) m' := by
    have hfn : m' = fun s => snd6 (Φ6 s (pack6 p_minus e₁)) := funext hm'_def
    rw [hfn]; exact contDiff_snd6.comp hγ6_sm
  have hGm_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => cylMetricMat3 g ι (m s) i j) :=
    fun i j => contDiff_iff_contDiffAt.mpr fun s =>
      ((contDiffOn_cylMetricMat3_entry hData i j).comp hm_sm.contDiffOn
        (fun τ _ => unitSphere2_subset_shellO_S2 (hm_geo τ).1)).contDiffAt univ_mem
  have hbilin_m_sm : ∀ {a_f b_f : ℝ → Vec3},
      ContDiff ℝ (⊤ : ℕ∞) a_f → ContDiff ℝ (⊤ : ℕ∞) b_f →
      ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => bilin3 (cylMetricMat3 g ι (m s)) (a_f s) (b_f s)) := by
    intro a_f b_f ha hb
    unfold bilin3
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hGm_sm i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp ha)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hb)
  have hJ_sm : ContDiff ℝ (⊤ : ℕ∞) J_perp := by
    have hcross_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => crossVec3 (m s) (m' s)) := by
      have hc : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (crossVec3 (m s) (m' s)) k) := by
        intro k
        have hmk : ∀ a : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => m s a) :=
          fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hm_sm
        have hvk : ∀ a : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => m' s a) :=
          fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp hm'_sm
        fin_cases k
        · exact ((hmk 1).mul (hvk 2)).sub ((hmk 2).mul (hvk 1))
        · exact ((hmk 2).mul (hvk 0)).sub ((hmk 0).mul (hvk 2))
        · exact ((hmk 0).mul (hvk 1)).sub ((hmk 1).mul (hvk 0))
      have hfn : (fun s : ℝ => crossVec3 (m s) (m' s)) =
          fun s : ℝ => ∑ k : Fin 3, ((crossVec3 (m s) (m' s)) k) • basisVec3 k :=
        funext fun s => vec3_eq_sum_basis _
      rw [hfn]
      exact ContDiff.sum fun k _ => (hc k).smul contDiff_const
    have hraw_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => perpRaw3 g ι (m s) (m' s)) :=
      hcross_sm.sub ((hbilin_m_sm hcross_sm hm'_sm).smul hm'_sm)
    have hN_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ => bilin3 (cylMetricMat3 g ι (m s))
          (perpRaw3 g ι (m s) (m' s)) (perpRaw3 g ι (m s) (m' s))) :=
      hbilin_m_sm hraw_sm hraw_sm
    have hsqrt_sm := contDiff_sqrt_comp_pos hN_sm fun s => (hJ_frame s).1
    have hfn : J_perp = fun s : ℝ =>
        (ε_or * (Real.sqrt (bilin3 (cylMetricMat3 g ι (m s))
          (perpRaw3 g ι (m s) (m' s)) (perpRaw3 g ι (m s) (m' s))))⁻¹) •
          perpRaw3 g ι (m s) (m' s) :=
      funext hJ_def
    rw [hfn]
    exact (contDiff_const.mul (hsqrt_sm.inv fun s =>
      (Real.sqrt_pos.mpr (hJ_frame s).1).ne')).smul hraw_sm
  have hZm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Z_rad (m s)) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      (hZ_sm.comp hm_sm.contDiffOn
        (fun τ _ => unitSphere2_subset_shellO_S2 (hm_geo τ).1)).contDiffAt univ_mem
  have hR_sm : ContDiff ℝ (⊤ : ℕ∞) R_jac := by
    have hfn : R_jac = fun s => bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (J_perp s) :=
      funext hR_def
    rw [hfn]; exact hbilin_m_sm hZm_sm hJ_sm
  -- Clairaut decomposition Z_rad (m s) = R_jac s • J_perp s for all s ∈ ℝ
  have hΦ_deriv0 : ∀ q ∈ shellO_S2, HasDerivAt (fun θ => Φ_tilde θ q) (Z_rad q) 0 := by
    intro q hq; have hd := hΦ_deriv 0 q hq; rwa [hΦ_zero q hq] at hd
  have hZm_orth_m' : ∀ s : ℝ, bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (m' s) = 0 := by
    have hcd : ∀ t : ℝ,
        HasDerivAt (fun s => bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (m' s)) 0 t :=
      fun t => clairaut_conservation_along_sphere_geodesic hData hΦ_sm hZ_sm hΦ_maps hΦ_zero
        hΦ_deriv0 hΦ_iso (fun τ => (hm_geo τ).1) (fun τ => (hm_geo τ).2.2.2.1)
        (fun τ => (hm_geo τ).2.2.2.2) t
    intro s
    have heq : bilin3 (cylMetricMat3 g ι (m s)) (Z_rad (m s)) (m' s) =
        bilin3 (cylMetricMat3 g ι (m 0)) (Z_rad (m 0)) (m' 0) :=
      is_const_of_deriv_eq_zero (fun τ => (hcd τ).differentiableAt)
        (fun τ => (hcd τ).deriv) s 0
    rw [heq, hm_0, hZ_minus]; unfold bilin3; simp
  have hZ_along_m : ∀ s : ℝ, Z_rad (m s) = R_jac s • J_perp s := by
    intro s
    rcases hm_geo s with ⟨hms, htan_m', hG_m', _, _⟩
    rcases hJ_frame s with ⟨_, htan_J, _, hm'J, hG_J⟩
    have hexp := tangent_eq_orthonormal_expansion hData hms htan_m' htan_J hG_m' hG_J hm'J
      (hZ_S2 (m s) hms).2
    rw [hZm_orth_m' s, zero_smul, zero_add, ← hR_def s] at hexp
    exact hexp
  have hZ_along_rot : ∀ θ s : ℝ,
      Z_rad (Φ_tilde θ (m s)) = R_jac s • (fderiv ℝ (Φ_tilde θ) (m s) (J_perp s)) := by
    intro θ s
    rw [hZ_push θ (m s) (unitSphere2_subset_shellO_S2 (hm_geo s).1), hZ_along_m s, map_smul]
  have hR_0 : R_jac 0 = 0 := by
    rw [hR_def, hm_0, hZ_minus]; unfold bilin3; simp
  -- Odd symmetry around p_minus: m (-s) = Φ_tilde π (m s), m' (-s) = - fderiv(Φ_tilde π)(m' s), R_jac (-s) = - R_jac s
  have hodd_minus : ∀ s : ℝ,
      m (-s) = Φ_tilde Real.pi (m s) ∧
      m' (-s) = - (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) ∧
      R_jac (-s) = - R_jac s := by
    intro s
    have hdf_pi : fderiv ℝ (Φ_tilde Real.pi) p_minus e₁ = (-1 : ℝ) • e₁ := by
      rw [hdf_e₁ Real.pi, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
    have heq_iso := sphere_geodesic_flow_isometry_equivariant hData hOpen_Uinv hF6_sm
      hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hΦt_sm Real.pi) (hΦ_maps Real.pi) (hΦ_norm Real.pi)
      (hΦ_iso Real.pi) hp_minus hpe₁ (by linarith [he₁_sq]) s
    rw [hΦ_minus Real.pi, hdf_pi] at heq_iso
    have hneg_lt : quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus ((-1 : ℝ) • e₁)) < 16 := by
      unfold quadForm4
      rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
      change (-1 : ℝ) * ((-1 : ℝ) * quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus e₁)) < 16
      linarith [he₁_sq]
    have heq_resc := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm
      hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph hp_minus hpe₁ (by linarith [he₁_sq]) hneg_lt s
    have hcomb := heq_resc.symm.trans heq_iso
    have hm_eq : m (-s) = Φ_tilde Real.pi (m s) := by
      have hf := congr_arg fst6 hcomb
      rw [fst6_pack6, fst6_pack6, show (-1 : ℝ) * s = -s by ring, ← hm_def (-s), ← hm_def s] at hf
      exact hf
    have hm'_eq : m' (-s) = - (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) := by
      have hs := congr_arg snd6 hcomb
      rw [snd6_pack6, snd6_pack6, show (-1 : ℝ) * s = -s by ring, ← hm'_def (-s), ← hm_def s,
          ← hm'_def s, neg_one_smul] at hs
      exact neg_eq_iff_eq_neg.mp hs
    refine ⟨hm_eq, hm'_eq, ?_⟩
    rcases hm_geo s with ⟨hms, htan_s, hG_s, _, _⟩
    have hms_sh := unitSphere2_subset_shellO_S2 hms
    have hF_S2 : Φ_tilde Real.pi (m s) ∈ unitSphere2 := hΦ_S2 Real.pi hms
    have hF_tan : @inner ℝ Vec3 _ (Φ_tilde Real.pi (m s))
        (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) = 0 := hΦ_tan Real.pi hms htan_s
    have hF_unit : bilin3 (cylMetricMat3 g ι (Φ_tilde Real.pi (m s)))
        (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s))
        (fderiv ℝ (Φ_tilde Real.pi) (m s) (m' s)) = 1 := by
      rw [hΦ_iso Real.pi (m s) hms_sh, hG_s]
    have hJ_neg : J_perp (-s) = - (fderiv ℝ (Φ_tilde Real.pi) (m s) (J_perp s)) := by
      rw [hJ_def (-s), hm_eq, hm'_eq,
          (spherePerp3_orthonormal hData hε_sq hF_S2 hF_tan hF_unit).2.2.2.2.2,
          hJ_def s,
          spherePerp3_equivariant_of_connected_isometry_flow hData hΦ_sm hΦ_S2 hΦ_zero
            hΦ_tan hΦ_iso hε_sq hms htan_s hG_s Real.pi]
    rw [hR_def (-s), hm_eq, hZ_push Real.pi (m s) hms_sh, hJ_neg,
        show - (fderiv ℝ (Φ_tilde Real.pi) (m s) (J_perp s)) =
          (-1 : ℝ) • (fderiv ℝ (Φ_tilde Real.pi) (m s) (J_perp s)) from (neg_one_smul ℝ _).symm,
        bilin3_smul_right, hΦ_iso Real.pi (m s) hms_sh, ← hR_def s]
    ring
  -- Derivative of R_jac at any point s₀ where Z_rad (m s₀) = 0
  have hR_deriv_at_zero : ∀ s₀ : ℝ, Z_rad (m s₀) = 0 →
      HasDerivAt R_jac
        (bilin3 (cylMetricMat3 g ι (m s₀)) (fderiv ℝ Z_rad (m s₀) (m' s₀)) (J_perp s₀)) s₀ := by
    intro s₀ hZ0
    have hms₀_sh : m s₀ ∈ shellO_S2 := unitSphere2_subset_shellO_S2 (hm_geo s₀).1
    have hZd : DifferentiableAt ℝ Z_rad (m s₀) :=
      (hZ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hms₀_sh)).differentiableAt (by simp)
    have hZi_d : ∀ i : Fin 3,
        HasDerivAt (fun s : ℝ => Z_rad (m s) i) ((fderiv ℝ Z_rad (m s₀) (m' s₀)) i) s₀ :=
      fun i => hasDerivAt_vec3_coord
        (HasFDerivAt.comp_hasDerivAt (f := m) s₀ hZd.hasFDerivAt (hm_geo s₀).2.2.2.1) i
    let A : Fin 3 → Fin 3 → ℝ → ℝ :=
      fun i j s => cylMetricMat3 g ι (m s) i j * J_perp s j
    have hA_d : ∀ i j : Fin 3, HasDerivAt (A i j) (deriv (A i j) s₀) s₀ := fun i j =>
      (((hGm_sm i j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hJ_sm)).differentiable
        (by simp) s₀).hasDerivAt
    have hterm : ∀ i j : Fin 3,
        HasDerivAt (fun s : ℝ => cylMetricMat3 g ι (m s) i j * Z_rad (m s) i * J_perp s j)
          (cylMetricMat3 g ι (m s₀) i j * (fderiv ℝ Z_rad (m s₀) (m' s₀)) i * J_perp s₀ j) s₀ := by
      intro i j
      have hm_ij := (hZi_d i).fun_mul (hA_d i j)
      have hfn : (fun s : ℝ => Z_rad (m s) i * A i j s) =
          fun s : ℝ => cylMetricMat3 g ι (m s) i j * Z_rad (m s) i * J_perp s j := by
        ext s; dsimp [A]; ring
      rw [hfn] at hm_ij
      exact hm_ij.congr_deriv (by
        have hz0 : Z_rad (m s₀) i = 0 := by rw [hZ0]; simp
        dsimp [A]; rw [hz0]; ring)
    have hsum := HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun i _ =>
      HasDerivAt.sum (u := (univ : Finset (Fin 3))) fun j _ => hterm i j
    have hfn_R :
        (∑ i : Fin 3, ∑ j : Fin 3, fun s : ℝ =>
          cylMetricMat3 g ι (m s) i j * Z_rad (m s) i * J_perp s j) = R_jac := by
      ext s; simp [Finset.sum_apply, hR_def, bilin3]
    rwa [hfn_R] at hsum
  -- HasDerivAt R_jac 1 0
  have hω_minus_eq_one :
      bilin3 (cylMetricMat3 g ι p_minus) (fderiv ℝ Z_rad p_minus e₁) e₂ = 1 := by
    have hpdr := pole_differential_rotation_of_zero_killing hData hΦ_sm hZ_sm hΦ_maps hΦ_S2
      hΦ_zero hΦ_add hΦ_2pi hΦ_min hΦ_deriv hΦ_tan hΦ_iso hε_sq hp_minus hZ_minus hpe₁ he₁_G
    dsimp only at hpdr
    rw [hJ_at_e₁] at hpdr
    have h1 := hpdr.2.2.1 (Real.pi / 2)
    rw [hdf_e₁ (Real.pi / 2), Real.cos_pi_div_two, Real.sin_pi_div_two,
        zero_smul, one_smul, zero_add] at h1
    rcases sq_eq_one_iff.mp hpdr.2.1 with hpos1 | hneg1
    · exact hpos1
    · exfalso
      rw [hneg1, neg_one_mul, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add] at h1
      have hb := congr_arg (fun u => bilin3 (cylMetricMat3 g ι p_minus) u e₂) h1
      rw [bilin3_smul_left, he₂_G] at hb
      linarith
  have hR_d0 : HasDerivAt R_jac 1 0 := by
    have hd := hR_deriv_at_zero 0 (by rw [hm_0, hZ_minus])
    rwa [hm_0, hm'_0, hJ_0, hω_minus_eq_one] at hd
  -- Local positivity of R_jac on Ioo 0 δ₀ for some δ₀ > 0
  obtain ⟨δ₀, hδ₀_pos, hR_pos_near0⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s ∈ Ioo 0 δ₀, 0 < R_jac s := by
    have hlim := Metric.tendsto_nhdsWithin_nhds.mp hR_d0.tendsto_slope (1 / 2) (by norm_num)
    rcases hlim with ⟨δ₀, hδ₀_pos, hball⟩
    refine ⟨δ₀, hδ₀_pos, fun s hs => ?_⟩
    have hs_ne : s ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hs.1.ne'
    have hs_dist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
    have hslope := hball hs_ne hs_dist
    rw [slope_def_field, sub_zero, hR_0, sub_zero, Real.dist_eq] at hslope
    have hlo : 1 / 2 < R_jac s / s := by linarith only [(abs_lt.mp hslope).1]
    have hmul := mul_lt_mul_of_pos_right hlo hs.1
    rw [div_mul_cancel₀ _ hs.1.ne'] at hmul
    linarith only [hmul, hs.1]
  -- 2D collinearity helper for unit tangent vectors orthogonal to a nonzero z ∈ T_q S²
  have hcollinear_of_orth : ∀ {q z v₁ v₂ : Vec3},
      q ∈ unitSphere2 → @inner ℝ Vec3 _ q z = 0 → z ≠ 0 →
      @inner ℝ Vec3 _ q v₁ = 0 → @inner ℝ Vec3 _ q v₂ = 0 →
      bilin3 (cylMetricMat3 g ι q) v₁ v₁ = 1 →
      bilin3 (cylMetricMat3 g ι q) v₂ v₂ = 1 →
      bilin3 (cylMetricMat3 g ι q) z v₁ = 0 →
      bilin3 (cylMetricMat3 g ι q) z v₂ = 0 →
      ∃ c : ℝ, c ^ 2 = 1 ∧ v₂ = c • v₁ := by
    intro q z v₁ v₂ hq hqz hz_ne hqv₁ hqv₂ hv₁ hv₂ hzv₁ hzv₂
    have hq_ne : q ≠ 0 := by
      intro h0; have h1 : ‖q‖ = 1 := hq; rw [h0, norm_zero] at h1; norm_num at h1
    have hNz : 0 < bilin3 (cylMetricMat3 g ι q) z z := bilin3_cylMetricMat3_pos hData hq_ne hz_ne
    let s_z : ℝ := (Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z))⁻¹
    let z_hat : Vec3 := s_z • z
    have hqz_hat : @inner ℝ Vec3 _ q z_hat = 0 := by
      dsimp [z_hat]; rw [real_inner_smul_right, hqz, mul_zero]
    have hz_hat_u : bilin3 (cylMetricMat3 g ι q) z_hat z_hat = 1 := by
      dsimp [z_hat, s_z]
      rw [bilin3_smul_left, bilin3_smul_right]
      have hsq : Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z) ≠ 0 := (Real.sqrt_pos.mpr hNz).ne'
      have hN_eq : bilin3 (cylMetricMat3 g ι q) z z =
          (Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z)) ^ 2 := (Real.sq_sqrt hNz.le).symm
      nth_rw 3 [hN_eq]
      have halg :
          (Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z))⁻¹ *
            ((Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z))⁻¹ *
              (Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z)) ^ 2) =
          ((Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z))⁻¹ *
            Real.sqrt (bilin3 (cylMetricMat3 g ι q) z z)) ^ 2 := by ring
      rw [halg, inv_mul_cancel₀ hsq]; norm_num
    have hv₁_zhat : bilin3 (cylMetricMat3 g ι q) v₁ z_hat = 0 := by
      dsimp [z_hat]; rw [bilin3_smul_right, hbilin_comm_S2 hq z v₁, hzv₁, mul_zero]
    have hv₂_zhat : bilin3 (cylMetricMat3 g ι q) v₂ z_hat = 0 := by
      dsimp [z_hat]; rw [bilin3_smul_right, hbilin_comm_S2 hq z v₂, hzv₂, mul_zero]
    have hexp := tangent_eq_orthonormal_expansion hData hq hqv₁ hqz_hat hv₁ hz_hat_u hv₁_zhat hqv₂
    rw [hv₂_zhat, zero_smul, add_zero] at hexp
    let c := bilin3 (cylMetricMat3 g ι q) v₂ v₁
    have hc_sq : c ^ 2 = 1 := by
      have h1 := hv₂
      rw [hexp, bilin3_smul_left, bilin3_smul_right, hv₁] at h1
      change c * (c * 1) = 1 at h1
      nlinarith only [h1]
    exact ⟨c, hc_sq, hexp⟩
  -- Geodesic flow shift and equivariant rotation helpers along m
  have hm_pack : ∀ s : ℝ, Φ6 s (pack6 p_minus e₁) = pack6 (m s) (m' s) := by
    intro s
    have h : pack6 (fst6 (Φ6 s (pack6 p_minus e₁))) (snd6 (Φ6 s (pack6 p_minus e₁))) =
        Φ6 s (pack6 p_minus e₁) := by
      ext i; fin_cases i <;> rfl
    rw [← hm_def s, ← hm'_def s] at h
    exact h.symm
  have hm_flow_shift : ∀ s t : ℝ,
      Φ6 t (pack6 (m s) (m' s)) = pack6 (m (s + t)) (m' (s + t)) := by
    intro s t
    rw [← hm_pack s, ← hΦ6_add t s _ hx_mer.1, add_comm t s, hm_pack (s + t)]
  have hm_flow_rot_c_shift : ∀ (θ s t c : ℝ), c ^ 2 = 1 →
      fst6 (Φ6 t (pack6 (Φ_tilde θ (m s)) (c • (fderiv ℝ (Φ_tilde θ) (m s) (m' s))))) =
        Φ_tilde θ (m (s + c * t)) := by
    intro θ s t c hc_sq
    rcases hm_geo s with ⟨hms, htan_s, hG_s, _, _⟩
    have hms_sh := unitSphere2_subset_shellO_S2 hms
    let q_s := Φ_tilde θ (m s)
    let v_s := fderiv ℝ (Φ_tilde θ) (m s) (m' s)
    have hqs_S2 : q_s ∈ unitSphere2 := hΦ_S2 θ hms
    have hvs_tan : @inner ℝ Vec3 _ q_s v_s = 0 := hΦ_tan θ hms htan_s
    have hvs_quad : quadForm4 (g (ι q_s)) (fderiv ℝ ι q_s v_s) = 1 := by
      unfold quadForm4
      rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hqs_S2 hvs_tan hvs_tan,
          hΦ_iso θ (m s) hms_sh, hG_s]
    have hcvs_lt : quadForm4 (g (ι q_s)) (fderiv ℝ ι q_s (c • v_s)) < 16 := by
      unfold quadForm4
      rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
      change c * (c * quadForm4 (g (ι q_s)) (fderiv ℝ ι q_s v_s)) < 16
      rw [hvs_quad]; nlinarith only [hc_sq]
    have hresc := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
      hΦ6_sph hqs_S2 hvs_tan (by linarith only [hvs_quad]) hcvs_lt t
    have hiso := sphere_geodesic_flow_isometry_equivariant hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero
      hΦ6_ode hΦ6_sph (hΦt_sm θ) (hΦ_maps θ) (hΦ_norm θ) (hΦ_iso θ) hms htan_s
      (by
        unfold quadForm4
        rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hms htan_s htan_s,
            hG_s]; norm_num)
      (c * t)
    have hsh := congr_arg fst6 (hm_flow_shift s (c * t))
    rw [fst6_pack6] at hsh
    rw [hresc, fst6_pack6]
    dsimp [q_s, v_s]
    rw [hiso, fst6_pack6, hsh]
  -- Existence of a positive zero of R_jac via sequential compactness of unitSphere2
  have hexists_pos_zero : ∃ s : ℝ, 0 < s ∧ R_jac s = 0 := by
    by_contra hno
    have hpos_all : ∀ s : ℝ, 0 < s → 0 < R_jac s := by
      intro s hs
      have hne : ∀ τ : ℝ, 0 < τ → R_jac τ ≠ 0 := fun τ hτ h0 => hno ⟨τ, hτ, h0⟩
      let s₁ : ℝ := min (δ₀ / 2) (s / 2)
      have hs₁_pos : 0 < s₁ := lt_min (half_pos hδ₀_pos) (half_pos hs)
      have hs₁_R : 0 < R_jac s₁ :=
        hR_pos_near0 s₁ ⟨hs₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)⟩
      by_contra hnot_pos
      have hneg : R_jac s < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) (hne s hs)
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (R_jac s₁) (R_jac s) := by
        rw [Set.uIcc_of_ge (by linarith only [hs₁_R, hneg])]
        exact ⟨by linarith only [hneg], by linarith only [hs₁_R]⟩
      rcases intermediate_value_uIcc hR_sm.continuous.continuousOn h0_mem with ⟨c, hc_u, hc0⟩
      have hc_pos : 0 < c := by
        rcases Set.mem_uIcc.mp hc_u with ⟨h1, _⟩ | ⟨h1, _⟩
        · linarith only [hs₁_pos, h1]
        · linarith only [hs, h1]
      exact hne c hc_pos hc0
    have hR_zero_iff : ∀ s : ℝ, R_jac s = 0 ↔ s = 0 := by
      intro s
      constructor
      · intro h0
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · have hp : 0 < R_jac (-s) := hpos_all (-s) (by linarith only [hlt])
          rw [(hodd_minus s).2.2] at hp
          linarith only [hp, h0]
        · rfl
        · have hp := hpos_all s hgt
          linarith only [hp, h0]
      · rintro rfl; exact hR_0
    -- Collision lemma: Φ_tilde θ (m s₂) = m s₁ with s₁, s₂ > 0 forces s₁ = s₂
    have hcollision : ∀ {s₁ s₂ : ℝ} (θ : ℝ),
        0 < s₁ → 0 < s₂ → Φ_tilde θ (m s₂) = m s₁ → s₁ = s₂ := by
      intro s₁ s₂ θ hs₁ hs₂ hcol
      have hq_S2 : m s₁ ∈ unitSphere2 := (hm_geo s₁).1
      have hms₂_S2 : m s₂ ∈ unitSphere2 := (hm_geo s₂).1
      have hms₂_sh := unitSphere2_subset_shellO_S2 hms₂_S2
      have hR₁ : 0 < R_jac s₁ := hpos_all s₁ hs₁
      have hR₂ : 0 < R_jac s₂ := hpos_all s₂ hs₂
      have hZq1 : Z_rad (m s₁) = R_jac s₁ • J_perp s₁ := hZ_along_m s₁
      have hZq2 : Z_rad (m s₁) = R_jac s₂ • (fderiv ℝ (Φ_tilde θ) (m s₂) (J_perp s₂)) := by
        have h := hZ_along_rot θ s₂; rwa [hcol] at h
      have hZ_norm1 :
          bilin3 (cylMetricMat3 g ι (m s₁)) (Z_rad (m s₁)) (Z_rad (m s₁)) = (R_jac s₁) ^ 2 := by
        rw [hZq1, bilin3_smul_left, bilin3_smul_right, (hJ_frame s₁).2.2.2.2]; ring
      have hZ_norm2 :
          bilin3 (cylMetricMat3 g ι (m s₁)) (Z_rad (m s₁)) (Z_rad (m s₁)) = (R_jac s₂) ^ 2 := by
        rw [hZq2, bilin3_smul_left, bilin3_smul_right]
        have hiso_J : bilin3 (cylMetricMat3 g ι (m s₁))
            (fderiv ℝ (Φ_tilde θ) (m s₂) (J_perp s₂))
            (fderiv ℝ (Φ_tilde θ) (m s₂) (J_perp s₂)) = 1 := by
          rw [← hcol, hΦ_iso θ (m s₂) hms₂_sh, (hJ_frame s₂).2.2.2.2]
        rw [hiso_J]; ring
      have hsq_eq : (R_jac s₁) ^ 2 = (R_jac s₂) ^ 2 := hZ_norm1.symm.trans hZ_norm2
      have hR_eq : R_jac s₁ = R_jac s₂ := by nlinarith only [hsq_eq, hR₁, hR₂]
      have hZq_ne : Z_rad (m s₁) ≠ 0 := by
        intro h0; rw [h0] at hZ_norm1
        have hz : bilin3 (cylMetricMat3 g ι (m s₁)) 0 0 = 0 := by unfold bilin3; simp
        rw [hz] at hZ_norm1
        nlinarith only [hZ_norm1, hR₁]
      obtain ⟨v₂, hv₂_def⟩ : ∃ v₂ : Vec3, v₂ = fderiv ℝ (Φ_tilde θ) (m s₂) (m' s₂) := ⟨_, rfl⟩
      have hJ_v₂ : spherePerp3 g ι ε_or (m s₁) v₂ = J_perp s₁ := by
        have heq_sm : R_jac s₁ • J_perp s₁ =
            R_jac s₁ • spherePerp3 g ι ε_or (m s₁) v₂ := by
          have heqv := spherePerp3_equivariant_of_connected_isometry_flow hData hΦ_sm hΦ_S2
            hΦ_zero hΦ_tan hΦ_iso hε_sq hms₂_S2 (hm_geo s₂).2.1 (hm_geo s₂).2.2.1 θ
          rw [← hJ_def s₂, ← hv₂_def] at heqv
          have h2 := hZq1.symm.trans hZq2
          rw [← hR_eq, heqv, hcol] at h2
          exact h2
        have hinv := congr_arg ((R_jac s₁)⁻¹ • ·) heq_sm
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hR₁.ne', one_smul, one_smul] at hinv
        exact hinv.symm
      have hv₂_tan : @inner ℝ Vec3 _ (m s₁) v₂ = 0 := by
        rw [← hcol, hv₂_def]; exact hΦ_tan θ hms₂_S2 (hm_geo s₂).2.1
      have hv₂_unit : bilin3 (cylMetricMat3 g ι (m s₁)) v₂ v₂ = 1 := by
        rw [← hcol, hv₂_def, hΦ_iso θ (m s₂) hms₂_sh, (hm_geo s₂).2.2.1]
      have hv₂_orth : bilin3 (cylMetricMat3 g ι (m s₁)) (Z_rad (m s₁)) v₂ = 0 := by
        rw [← hcol, hv₂_def, hZ_push θ (m s₂) hms₂_sh, hΦ_iso θ (m s₂) hms₂_sh, hZm_orth_m' s₂]
      rcases hcollinear_of_orth hq_S2 (hZ_S2 (m s₁) hq_S2).2 hZq_ne
          (hm_geo s₁).2.1 hv₂_tan (hm_geo s₁).2.2.1 hv₂_unit
          (hZm_orth_m' s₁) hv₂_orth with ⟨c, hc_sq, hv₂_eq⟩
      have hc_one : c = 1 := by
        rcases sq_eq_one_iff.mp hc_sq with h1 | hm1
        · exact h1
        · exfalso
          rw [hm1, neg_one_smul] at hv₂_eq
          rw [hv₂_eq,
              (spherePerp3_orthonormal hData hε_sq hq_S2 (hm_geo s₁).2.1 (hm_geo s₁).2.2.1).2.2.2.2.2,
              ← hJ_def s₁] at hJ_v₂
          have hb := congr_arg (fun u => bilin3 (cylMetricMat3 g ι (m s₁)) u (J_perp s₁)) hJ_v₂
          have hneg : - J_perp s₁ = (-1 : ℝ) • J_perp s₁ := (neg_one_smul ℝ _).symm
          rw [hneg, bilin3_smul_left, (hJ_frame s₁).2.2.2.2] at hb
          linarith only [hb]
      rw [hc_one, one_smul] at hv₂_eq
      have hback := hm_flow_rot_c_shift θ s₂ (-s₁) 1 (by norm_num)
      rw [one_smul, one_mul, hcol, ← hv₂_def, hv₂_eq] at hback
      have hback_rhs := congr_arg fst6 (hm_flow_shift s₁ (-s₁))
      rw [fst6_pack6, add_neg_cancel, hm_0] at hback_rhs
      have hrot_p : Φ_tilde θ (m (s₂ + -s₁)) = p_minus := hback.symm.trans hback_rhs
      have hm_p : m (s₂ - s₁) = p_minus := by
        have h1 := congr_arg (Φ_tilde (-θ)) hrot_p
        rw [← hΦ_add (-θ) θ _ (unitSphere2_subset_shellO_S2 (hm_geo (s₂ + -s₁)).1),
            neg_add_cancel,
            hΦ_zero _ (unitSphere2_subset_shellO_S2 (hm_geo (s₂ + -s₁)).1),
            hΦ_minus (-θ), ← sub_eq_add_neg] at h1
        exact h1
      have hR_diff0 : R_jac (s₂ - s₁) = 0 := by
        rw [hR_def, hm_p, hZ_minus]; unfold bilin3; simp
      linarith [(hR_zero_iff (s₂ - s₁)).mp hR_diff0]
    -- Sequential compactness of q_n := m ((n : ℝ) + 1) on unitSphere2
    let q_seq : ℕ → Vec3 := fun n => m ((n : ℝ) + 1)
    rcases isCompact_unitSphere2.tendsto_subseq (fun n => (hm_geo ((n : ℝ) + 1)).1) with
      ⟨q_lim, hq_lim, φ, hφ_mono, hφ_lim⟩
    by_cases hZq : Z_rad q_lim = 0
    · -- Case 1: Z_rad q_lim = 0
      rcases exists_section_orthonormal_frame hData hq_lim with
        ⟨f₁, f₂, hqf₁, hqf₂, hf₁_q, hf₂_q, hf₁₂_q⟩
      have hf₁_G : bilin3 (cylMetricMat3 g ι q_lim) f₁ f₁ = 1 := by
        rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_lim hqf₁ hqf₁]
        exact hf₁_q
      have hf₂_G : bilin3 (cylMetricMat3 g ι q_lim) f₂ f₂ = 1 := by
        rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_lim hqf₂ hqf₂]
        exact hf₂_q
      have hf₁₂_G : bilin3 (cylMetricMat3 g ι q_lim) f₁ f₂ = 0 := by
        rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_lim hqf₁ hqf₂]
        exact hf₁₂_q
      rcases sphere_normal_ball_surj hData hOpen_Uinv hΦ6_sm hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
          hΦ6_sph hq_lim hqf₁ hqf₂ hf₁_G hf₂_G hf₁₂_G
          (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num) with
        ⟨V₀, hOpenV, hq_V, hsurjV⟩
      rcases Filter.eventually_atTop.mp (hφ_lim (hOpenV.mem_nhds hq_V)) with ⟨N, hN⟩
      let k : ℕ := N + 1
      let s_k : ℝ := (φ k : ℝ) + 1
      have hsk_ge2 : (2 : ℝ) ≤ s_k := by
        have hk_ge1 : 1 ≤ φ k := le_trans (Nat.le_add_left 1 N) (hφ_mono.id_le k)
        have hk_real : (1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk_ge1
        dsimp [s_k]; linarith
      have hmk_V : m s_k ∈ V₀ := hN k (Nat.le_succ N)
      rcases hsurjV (m s_k) hmk_V (hm_geo s_k).1 with ⟨u₁, u₂, _, _, hu_sq, hη_1⟩
      let w : Vec3 := u₁ • f₁ + u₂ • f₂
      have hqw : @inner ℝ Vec3 _ q_lim w = 0 := by
        dsimp [w]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqf₁, hqf₂]; ring
      have hw_quad : quadForm4 (g (ι q_lim)) (fderiv ℝ ι q_lim w) = u₁ ^ 2 + u₂ ^ 2 := by
        unfold quadForm4
        rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_lim hqw hqw]
        have hf₂₁_G : bilin3 (cylMetricMat3 g ι q_lim) f₂ f₁ = 0 := by
          rw [hbilin_comm_S2 hq_lim f₁ f₂, hf₁₂_G]
        dsimp [w]
        rw [bilin3_add_left, bilin3_add_right, bilin3_add_right,
            bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
            bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
            hf₁_G, hf₂_G, hf₁₂_G, hf₂₁_G]
        ring
      have hxw := hΦ6_sph hq_lim hqw (by linarith [hw_quad, hu_sq])
      by_cases hu0 : u₁ ^ 2 + u₂ ^ 2 = 0
      · have hw0 : w = 0 := by
          have h1 : u₁ = 0 := by nlinarith only [sq_nonneg u₁, sq_nonneg u₂, hu0]
          have h2 : u₂ = 0 := by nlinarith only [sq_nonneg u₁, sq_nonneg u₂, hu0]
          dsimp [w]; rw [h1, h2, zero_smul, zero_smul, add_zero]
        have hη0 : fst6 (Φ6 1 (pack6 q_lim w)) = q_lim := by
          have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
            hΦ6_sph hq_lim hqf₁ (by linarith [hf₁_q])
            (c := 0) (by simp only [zero_smul]; unfold quadForm4; simp [bilinForm4]) 1
          rw [zero_smul, zero_mul] at hr
          rw [hw0, hr, fst6_pack6, hΦ6_zero _ (hΦ6_sph hq_lim hqf₁ (by linarith [hf₁_q])).1, fst6_pack6]
        have hmk_eq : m s_k = q_lim := hη_1.symm.trans hη0
        have hR0 : R_jac s_k = 0 := by rw [hR_def, hmk_eq, hZq]; unfold bilin3; simp
        linarith [(hR_zero_iff s_k).mp hR0, hsk_ge2]
      · have hu_pos : 0 < u₁ ^ 2 + u₂ ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hu0)
        let r : ℝ := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
        have hr_sq : r ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt hu_pos.le
        have hr_lt : r < 1 / 2 := by
          have h1 : r ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hr_sq]; exact hu_sq
          nlinarith only [hr_pos, h1]
        let η : ℝ → Vec3 := fun t => fst6 (Φ6 t (pack6 q_lim w))
        let η' : ℝ → Vec3 := fun t => snd6 (Φ6 t (pack6 q_lim w))
        have hη_clairaut : bilin3 (cylMetricMat3 g ι (η 1)) (Z_rad (η 1)) (η' 1) = 0 := by
          have hcd : ∀ t : ℝ,
              HasDerivAt (fun s => bilin3 (cylMetricMat3 g ι (η s)) (Z_rad (η s)) (η' s)) 0 t :=
            fun t => clairaut_conservation_along_sphere_geodesic hData hΦ_sm hZ_sm hΦ_maps hΦ_zero
              hΦ_deriv0 hΦ_iso (fun τ => (hxw.2 τ).1) (fun τ => (hxw.2 τ).2.2.2.1)
              (fun τ => (hxw.2 τ).2.2.2.2) t
          have heq := is_const_of_deriv_eq_zero (fun τ => (hcd τ).differentiableAt)
            (fun τ => (hcd τ).deriv) 1 0
          have hη0 : η 0 = q_lim := by dsimp [η]; rw [hΦ6_zero _ hxw.1, fst6_pack6]
          rw [heq, hη0, hZq]; unfold bilin3; simp
        let v_η : Vec3 := r⁻¹ • η' 1
        have hη1_eq : η 1 = m s_k := hη_1
        have hvη_tan : @inner ℝ Vec3 _ (m s_k) v_η = 0 := by
          rw [← hη1_eq]; dsimp [v_η]
          rw [real_inner_smul_right, (hxw.2 1).2.1, mul_zero]
        have hvη_unit : bilin3 (cylMetricMat3 g ι (m s_k)) v_η v_η = 1 := by
          rw [← hη1_eq]; dsimp [v_η]
          rw [bilin3_smul_left, bilin3_smul_right]
          have hG1 : bilin3 (cylMetricMat3 g ι (η 1)) (η' 1) (η' 1) = r ^ 2 := by
            rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
                (hxw.2 1).1 (hxw.2 1).2.1 (hxw.2 1).2.1]
            change quadForm4 (g (ι (η 1))) (fderiv ℝ ι (η 1) (η' 1)) = r ^ 2
            rw [(hxw.2 1).2.2.1, hw_quad, hr_sq]
          rw [hG1]
          have halg : r⁻¹ * (r⁻¹ * r ^ 2) = (r⁻¹ * r) ^ 2 := by ring
          rw [halg, inv_mul_cancel₀ hr_pos.ne']; norm_num
        have hvη_orth : bilin3 (cylMetricMat3 g ι (m s_k)) (Z_rad (m s_k)) v_η = 0 := by
          rw [← hη1_eq]; dsimp [v_η]
          rw [bilin3_smul_right, hη_clairaut, mul_zero]
        have hZmk_ne : Z_rad (m s_k) ≠ 0 := by
          intro h0
          have hR0 : R_jac s_k = 0 := by rw [hR_def, h0]; unfold bilin3; simp
          linarith [(hR_zero_iff s_k).mp hR0, hsk_ge2]
        rcases hcollinear_of_orth (hm_geo s_k).1 (hZ_S2 (m s_k) (hm_geo s_k).1).2 hZmk_ne
            (hm_geo s_k).2.1 hvη_tan (hm_geo s_k).2.2.1 hvη_unit
            (hZm_orth_m' s_k) hvη_orth with ⟨c, hc_sq, hvη_eq⟩
        have hη'1_eq : (-1 : ℝ) • η' 1 = (-(c * r)) • m' s_k := by
          have h1 := congr_arg (r • ·) hvη_eq
          dsimp [v_η] at h1
          rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, smul_smul, mul_comm r c] at h1
          rw [h1, smul_smul]; congr 1; ring
        have hpack1 : Φ6 1 (pack6 q_lim w) = pack6 (η 1) (η' 1) := by
          ext i; fin_cases i <;> rfl
        have hneg_η_lt : quadForm4 (g (ι (η 1))) (fderiv ℝ ι (η 1) ((-1 : ℝ) • η' 1)) < 16 := by
          unfold quadForm4
          rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
          change (-1 : ℝ) * ((-1 : ℝ) * quadForm4 (g (ι (η 1))) (fderiv ℝ ι (η 1) (η' 1))) < 16
          rw [(hxw.2 1).2.2.1, hw_quad]; linarith [hu_sq]
        have hlhs : fst6 (Φ6 1 (pack6 (η 1) ((-1 : ℝ) • η' 1))) = q_lim := by
          have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
            hΦ6_sph (hxw.2 1).1 (hxw.2 1).2.1
            (by rw [(hxw.2 1).2.2.1, hw_quad]; linarith [hu_sq]) hneg_η_lt 1
          rw [hr, fst6_pack6, mul_one, ← hpack1, ← hΦ6_add (-1) 1 _ hxw.1,
              neg_add_cancel, hΦ6_zero _ hxw.1, fst6_pack6]
        have hrhs : fst6 (Φ6 1 (pack6 (m s_k) ((-(c * r)) • m' s_k))) = m (s_k - c * r) := by
          have hcr_lt : quadForm4 (g (ι (m s_k)))
              (fderiv ℝ ι (m s_k) ((-(c * r)) • m' s_k)) < 16 := by
            unfold quadForm4
            rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
            have hq1 : bilinForm4 (g (ι (m s_k)))
                (fderiv ℝ ι (m s_k) (m' s_k)) (fderiv ℝ ι (m s_k) (m' s_k)) = 1 := by
              rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
                  (hm_geo s_k).1 (hm_geo s_k).2.1 (hm_geo s_k).2.1]
              exact (hm_geo s_k).2.2.1
            rw [hq1]
            change (-(c * r)) * ((-(c * r)) * 1) < 16
            have hcr_sq : (-(c * r)) * ((-(c * r)) * 1) = r ^ 2 := by
              linear_combination (r ^ 2) * hc_sq
            rw [hcr_sq]; nlinarith only [hr_lt, hr_pos]
          have hmk_lt : quadForm4 (g (ι (m s_k))) (fderiv ℝ ι (m s_k) (m' s_k)) < 16 := by
            unfold quadForm4
            rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
                (hm_geo s_k).1 (hm_geo s_k).2.1 (hm_geo s_k).2.1, (hm_geo s_k).2.2.1]
            norm_num
          have hr := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
            hΦ6_sph (hm_geo s_k).1 (hm_geo s_k).2.1 hmk_lt hcr_lt 1
          have hsh := congr_arg fst6 (hm_flow_shift s_k (-(c * r)))
          rw [fst6_pack6, ← sub_eq_add_neg] at hsh
          rw [hr, fst6_pack6, mul_one, hsh]
        have hm_hit : m (s_k - c * r) = q_lim := by
          have h1 := hlhs
          rw [hη1_eq, hη'1_eq, hrhs] at h1
          exact h1
        have hpos_hit : 0 < s_k - c * r := by
          rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
          · rw [hc1, one_mul]; linarith [hsk_ge2, hr_lt]
          · rw [hcm1, neg_one_mul]; linarith [hsk_ge2, hr_pos]
        have hR0 : R_jac (s_k - c * r) = 0 := by
          rw [hR_def, hm_hit, hZq]; unfold bilin3; simp
        linarith [(hR_zero_iff (s_k - c * r)).mp hR0, hpos_hit]
    · -- Case 2: Z_rad q_lim ≠ 0
      have hq_ne : q_lim ≠ 0 := by
        intro h0; have h1 : ‖q_lim‖ = 1 := hq_lim; rw [h0, norm_zero] at h1; norm_num at h1
      have hNZ : 0 < bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim) :=
        bilin3_cylMetricMat3_pos hData hq_ne hZq
      let s_Z : ℝ := (Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim)))⁻¹
      let z_hat : Vec3 := s_Z • Z_rad q_lim
      have hqz_hat : @inner ℝ Vec3 _ q_lim z_hat = 0 := by
        dsimp [z_hat]; rw [real_inner_smul_right, (hZ_S2 q_lim hq_lim).2, mul_zero]
      have hz_hat_u : bilin3 (cylMetricMat3 g ι q_lim) z_hat z_hat = 1 := by
        dsimp [z_hat, s_Z]
        rw [bilin3_smul_left, bilin3_smul_right]
        have hsq : Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim)) ≠ 0 :=
          (Real.sqrt_pos.mpr hNZ).ne'
        have hN_eq : bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim) =
            (Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim))) ^ 2 :=
          (Real.sq_sqrt hNZ.le).symm
        nth_rw 3 [hN_eq]
        have halg :
            (Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim)))⁻¹ *
              ((Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim)))⁻¹ *
                (Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim))) ^ 2) =
            ((Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim)))⁻¹ *
              Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim))) ^ 2 := by ring
        rw [halg, inv_mul_cancel₀ hsq]; norm_num
      let e₀ : Vec3 := spherePerp3 g ι ε_or q_lim z_hat
      have hJe₀ := spherePerp3_orthonormal hData hε_sq hq_lim hqz_hat hz_hat_u
      have hqe₀ : @inner ℝ Vec3 _ q_lim e₀ = 0 := hJe₀.2.1
      have he₀_G : bilin3 (cylMetricMat3 g ι q_lim) e₀ e₀ = 1 := hJe₀.2.2.2.2.1
      have he₀_Z : bilin3 (cylMetricMat3 g ι q_lim) e₀ (Z_rad q_lim) = 0 := by
        have h1 : Z_rad q_lim =
            (Real.sqrt (bilin3 (cylMetricMat3 g ι q_lim) (Z_rad q_lim) (Z_rad q_lim))) • z_hat := by
          dsimp [z_hat, s_Z]
          rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hNZ).ne', one_smul]
        rw [h1, bilin3_smul_right, hJe₀.2.2.1, mul_zero]
      have he₀_quad : quadForm4 (g (ι q_lim)) (fderiv ℝ ι q_lim e₀) = 1 := by
        unfold quadForm4
        rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hq_lim hqe₀ hqe₀,
            he₀_G]
      have hx₀ := hΦ6_sph hq_lim hqe₀ (by linarith [he₀_quad])
      let γ₀ : ℝ → Vec3 := fun u => fst6 (Φ6 u (pack6 q_lim e₀))
      let γ₀' : ℝ → Vec3 := fun u => snd6 (Φ6 u (pack6 q_lim e₀))
      have hγ₀_clairaut : ∀ u : ℝ, bilin3 (cylMetricMat3 g ι (γ₀ u)) (Z_rad (γ₀ u)) (γ₀' u) = 0 := by
        have hcd : ∀ t : ℝ,
            HasDerivAt (fun s => bilin3 (cylMetricMat3 g ι (γ₀ s)) (Z_rad (γ₀ s)) (γ₀' s)) 0 t :=
          fun t => clairaut_conservation_along_sphere_geodesic hData hΦ_sm hZ_sm hΦ_maps hΦ_zero
            hΦ_deriv0 hΦ_iso (fun τ => (hx₀.2 τ).1) (fun τ => (hx₀.2 τ).2.2.2.1)
            (fun τ => (hx₀.2 τ).2.2.2.2) t
        intro u
        have heq := is_const_of_deriv_eq_zero (fun τ => (hcd τ).differentiableAt)
          (fun τ => (hcd τ).deriv) u 0
        have h0q : γ₀ 0 = q_lim := by dsimp [γ₀]; rw [hΦ6_zero _ hx₀.1, fst6_pack6]
        have h0v : γ₀' 0 = e₀ := by dsimp [γ₀']; rw [hΦ6_zero _ hx₀.1, snd6_pack6]
        rw [heq, h0q, h0v, hbilin_comm_S2 hq_lim e₀ (Z_rad q_lim), he₀_Z]
      have hstrip_pull : ∀ {s u θ : ℝ}, 0 < s →
          Φ_tilde θ (γ₀ u) = m s →
          ∃ c : ℝ, c ^ 2 = 1 ∧ Φ_tilde (-θ) (m (s - c * u)) = q_lim := by
        intro s u θ hs hhit
        have hpu_eq : γ₀ u = Φ_tilde (-θ) (m s) := by
          have h1 := congr_arg (Φ_tilde (-θ)) hhit
          rw [← hΦ_add (-θ) θ _ (unitSphere2_subset_shellO_S2 (hx₀.2 u).1),
              neg_add_cancel,
              hΦ_zero _ (unitSphere2_subset_shellO_S2 (hx₀.2 u).1)] at h1
          exact h1
        let p_u := γ₀ u
        have hpu_S2 : p_u ∈ unitSphere2 := (hx₀.2 u).1
        have hms_S2 : m s ∈ unitSphere2 := (hm_geo s).1
        have hms_sh := unitSphere2_subset_shellO_S2 hms_S2
        have hZpu_ne : Z_rad p_u ≠ 0 := by
          intro h0
          have hnorm_eq : bilin3 (cylMetricMat3 g ι p_u) (Z_rad p_u) (Z_rad p_u) =
              (R_jac s) ^ 2 := by
            dsimp [p_u]
            rw [hpu_eq, hZ_push (-θ) (m s) hms_sh, hΦ_iso (-θ) (m s) hms_sh,
                hZ_along_m s, bilin3_smul_left, bilin3_smul_right, (hJ_frame s).2.2.2.2]
            ring
          rw [h0] at hnorm_eq
          have hz0 : bilin3 (cylMetricMat3 g ι p_u) 0 0 = 0 := by unfold bilin3; simp
          rw [hz0] at hnorm_eq
          nlinarith only [hnorm_eq, hpos_all s hs]
        let v₁ := fderiv ℝ (Φ_tilde (-θ)) (m s) (m' s)
        have hv₁_tan : @inner ℝ Vec3 _ p_u v₁ = 0 := by
          dsimp [p_u, v₁]; rw [hpu_eq]; exact hΦ_tan (-θ) hms_S2 (hm_geo s).2.1
        have hv₁_unit : bilin3 (cylMetricMat3 g ι p_u) v₁ v₁ = 1 := by
          dsimp [p_u, v₁]; rw [hpu_eq, hΦ_iso (-θ) (m s) hms_sh, (hm_geo s).2.2.1]
        have hv₁_orth : bilin3 (cylMetricMat3 g ι p_u) (Z_rad p_u) v₁ = 0 := by
          dsimp [p_u, v₁]
          rw [hpu_eq, hZ_push (-θ) (m s) hms_sh, hΦ_iso (-θ) (m s) hms_sh, hZm_orth_m' s]
        have hv₂_unit : bilin3 (cylMetricMat3 g ι p_u) (γ₀' u) (γ₀' u) = 1 := by
          rw [bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
              hpu_S2 (hx₀.2 u).2.1 (hx₀.2 u).2.1]
          change quadForm4 (g (ι (γ₀ u))) (fderiv ℝ ι (γ₀ u) (γ₀' u)) = 1
          rw [(hx₀.2 u).2.2.1, he₀_quad]
        rcases hcollinear_of_orth hpu_S2 (hZ_S2 p_u hpu_S2).2 hZpu_ne
            hv₁_tan (hx₀.2 u).2.1 hv₁_unit hv₂_unit hv₁_orth (hγ₀_clairaut u) with
          ⟨c, hc_sq, hγ'_eq⟩
        refine ⟨c, hc_sq, ?_⟩
        have hpack_u : Φ6 u (pack6 q_lim e₀) = pack6 (γ₀ u) (γ₀' u) := by
          ext i; fin_cases i <;> rfl
        have hlhs : fst6 (Φ6 (-u) (pack6 (γ₀ u) (γ₀' u))) = q_lim := by
          rw [← hpack_u, ← hΦ6_add (-u) u _ hx₀.1, neg_add_cancel, hΦ6_zero _ hx₀.1, fst6_pack6]
        have hrhs := hm_flow_rot_c_shift (-θ) s (-u) c hc_sq
        rw [← hpu_eq, ← hγ'_eq, show s + c * (-u) = s - c * u by ring] at hrhs
        exact hrhs.symm.trans hlhs
      rcases sphere_meridian_strip_surj hData hΦ_sm hΦ_S2 hΦ_zero hΦ_deriv
          hΦ6_sm hΦ6_zero hΦ6_sph hq_lim hqe₀ he₀_G (hZ_S2 q_lim hq_lim).2 hZq he₀_Z
          (ε := (1 / 4 : ℝ)) (by norm_num) with
        ⟨V₀, hOpenV, hq_V, hsurjV⟩
      rcases Filter.eventually_atTop.mp (hφ_lim (hOpenV.mem_nhds hq_V)) with ⟨N, hN⟩
      let s₁ : ℝ := (φ N : ℝ) + 1
      let s₂ : ℝ := (φ (N + 1) : ℝ) + 1
      have hs₁_ge1 : (1 : ℝ) ≤ s₁ := by
        have hnn : (0 : ℝ) ≤ (φ N : ℝ) := Nat.cast_nonneg _
        dsimp [s₁]; linarith
      have hs₂_sub_ge1 : (1 : ℝ) ≤ s₂ - s₁ := by
        have hlt_nat : φ N + 1 ≤ φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
        have hle_real : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by exact_mod_cast hlt_nat
        dsimp [s₁, s₂]; linarith
      rcases hsurjV (m s₁) (hN N (le_refl N)) (hm_geo s₁).1 with ⟨u₁, θ₁, hu₁, _, hhit₁⟩
      rcases hsurjV (m s₂) (hN (N + 1) (Nat.le_succ N)) (hm_geo s₂).1 with ⟨u₂, θ₂, hu₂, _, hhit₂⟩
      rcases hstrip_pull (by linarith [hs₁_ge1]) hhit₁ with ⟨c₁, hc₁_sq, hpull₁⟩
      rcases hstrip_pull (by linarith [hs₁_ge1, hs₂_sub_ge1]) hhit₂ with ⟨c₂, hc₂_sq, hpull₂⟩
      let τ₁ : ℝ := s₁ - c₁ * u₁
      let τ₂ : ℝ := s₂ - c₂ * u₂
      have hcu₁ : |c₁ * u₁| < 1 / 4 := by
        have habs_c : |c₁| = 1 := by
          have h1 : |c₁| ^ 2 = 1 := by rw [sq_abs]; exact hc₁_sq
          nlinarith only [abs_nonneg c₁, h1]
        rw [abs_mul, habs_c, one_mul]; exact abs_lt.mpr hu₁
      have hcu₂ : |c₂ * u₂| < 1 / 4 := by
        have habs_c : |c₂| = 1 := by
          have h1 : |c₂| ^ 2 = 1 := by rw [sq_abs]; exact hc₂_sq
          nlinarith only [abs_nonneg c₂, h1]
        rw [abs_mul, habs_c, one_mul]; exact abs_lt.mpr hu₂
      have hτ₁_pos : 0 < τ₁ := by
        dsimp [τ₁]; linarith [hs₁_ge1, (abs_lt.mp hcu₁).2]
      have hτ_diff : (1 / 2 : ℝ) < τ₂ - τ₁ := by
        dsimp [τ₁, τ₂]
        linarith [hs₂_sub_ge1, (abs_lt.mp hcu₁).1, (abs_lt.mp hcu₂).2]
      have hτ₂_pos : 0 < τ₂ := by linarith [hτ₁_pos, hτ_diff]
      have hcol_τ : Φ_tilde (θ₁ - θ₂) (m τ₂) = m τ₁ := by
        have heq_q : Φ_tilde (-θ₂) (m τ₂) = Φ_tilde (-θ₁) (m τ₁) := hpull₂.trans hpull₁.symm
        have h1 := congr_arg (Φ_tilde θ₁) heq_q
        rw [← hΦ_add θ₁ (-θ₂) _ (unitSphere2_subset_shellO_S2 (hm_geo τ₂).1),
            ← sub_eq_add_neg,
            ← hΦ_add θ₁ (-θ₁) _ (unitSphere2_subset_shellO_S2 (hm_geo τ₁).1),
            add_neg_cancel,
            hΦ_zero _ (unitSphere2_subset_shellO_S2 (hm_geo τ₁).1)] at h1
        exact h1
      have hτ_eq := hcollision (θ₁ - θ₂) hτ₁_pos hτ₂_pos hcol_τ
      linarith [hτ_eq, hτ_diff]
  -- First positive zero L_mer := sInf {s > 0 | R_jac s = 0} and north pole p_plus := m L_mer
  let S_zero : Set ℝ := {s : ℝ | 0 < s ∧ R_jac s = 0}
  have hS_ne : S_zero.Nonempty := hexists_pos_zero
  have hS_bdd : BddBelow S_zero := ⟨0, fun _ hs => hs.1.le⟩
  obtain ⟨L_mer, hL_def⟩ : ∃ L_mer : ℝ, L_mer = sInf S_zero := ⟨sInf S_zero, rfl⟩
  have hδ_le_L : δ₀ ≤ L_mer := by
    rw [hL_def]
    refine le_csInf hS_ne fun s hs => ?_
    by_contra hlt
    have hpos := hR_pos_near0 s ⟨hs.1, not_le.mp hlt⟩
    linarith [hpos, hs.2]
  have hL_pos : 0 < L_mer := lt_of_lt_of_le hδ₀_pos hδ_le_L
  have hR_L : R_jac L_mer = 0 := by
    by_contra hne
    have hopen_ne : IsOpen {s : ℝ | R_jac s ≠ 0} :=
      isOpen_compl_singleton.preimage hR_sm.continuous
    rcases Metric.isOpen_iff.mp hopen_ne L_mer hne with ⟨η, hη_pos, hball⟩
    have hlt_add : sInf S_zero < L_mer + η := by rw [← hL_def]; linarith
    rcases exists_lt_of_csInf_lt hS_ne hlt_add with ⟨s, hs_S, hs_lt⟩
    have hL_le_s : L_mer ≤ s := by rw [hL_def]; exact csInf_le hS_bdd hs_S
    have hs_mem : s ∈ ball L_mer η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    exact (hball hs_mem) hs_S.2
  have hR_pos_Ioo : ∀ s ∈ Ioo 0 L_mer, 0 < R_jac s := by
    have hne_Ioo : ∀ s ∈ Ioo 0 L_mer, R_jac s ≠ 0 := by
      intro s hs h0
      have hle : L_mer ≤ s := by rw [hL_def]; exact csInf_le hS_bdd ⟨hs.1, h0⟩
      linarith [hs.2, hle]
    let s₁ : ℝ := min (δ₀ / 2) (L_mer / 2)
    have hs₁_Ioo : s₁ ∈ Ioo 0 L_mer :=
      ⟨lt_min (half_pos hδ₀_pos) (half_pos hL_pos),
       lt_of_le_of_lt (min_le_right _ _) (half_lt_self hL_pos)⟩
    have hs₁_R : 0 < R_jac s₁ :=
      hR_pos_near0 s₁ ⟨hs₁_Ioo.1, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)⟩
    intro s hs
    by_contra hnot_pos
    have hneg : R_jac s < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) (hne_Ioo s hs)
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (R_jac s₁) (R_jac s) := by
      rw [Set.uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
    rcases intermediate_value_uIcc hR_sm.continuous.continuousOn h0_mem with ⟨c, hc_u, hc0⟩
    have hc_Ioo : c ∈ Ioo 0 L_mer := by
      rcases Set.mem_uIcc.mp hc_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hs₁_Ioo.1], by linarith [hs.2]⟩
      · exact ⟨by linarith [hs.1], by linarith [hs₁_Ioo.2]⟩
    exact hne_Ioo c hc_Ioo hc0
  obtain ⟨p_plus, hp_plus_def⟩ : ∃ p_plus : Vec3, p_plus = m L_mer := ⟨m L_mer, rfl⟩
  have hp_plus : p_plus ∈ unitSphere2 := by rw [hp_plus_def]; exact (hm_geo L_mer).1
  have hZ_plus : Z_rad p_plus = 0 := by
    rw [hp_plus_def, hZ_along_m L_mer, hR_L, zero_smul]
  -- Differential rotation at p_plus and HasDerivAt R_jac (-1) L_mer
  have hpdr_plus := pole_differential_rotation_of_zero_killing hData hΦ_sm hZ_sm hΦ_maps hΦ_S2
    hΦ_zero hΦ_add hΦ_2pi hΦ_min hΦ_deriv hΦ_tan hΦ_iso hε_sq hp_plus hZ_plus
    (by rw [hp_plus_def]; exact (hm_geo L_mer).2.1)
    (by rw [hp_plus_def]; exact (hm_geo L_mer).2.2.1)
  dsimp only at hpdr_plus
  have hJ_L_eq : spherePerp3 g ι ε_or p_plus (m' L_mer) = J_perp L_mer := by
    rw [hp_plus_def, hJ_def L_mer]
  rw [hJ_L_eq] at hpdr_plus
  have hΦ_plus : ∀ θ : ℝ, Φ_tilde θ p_plus = p_plus := hpdr_plus.1
  have hω_plus_eq_neg_one :
      bilin3 (cylMetricMat3 g ι p_plus) (fderiv ℝ Z_rad p_plus (m' L_mer)) (J_perp L_mer) = -1 := by
    let ω_plus :=
      bilin3 (cylMetricMat3 g ι p_plus) (fderiv ℝ Z_rad p_plus (m' L_mer)) (J_perp L_mer)
    have hR_dL : HasDerivAt R_jac ω_plus L_mer := by
      have hd := hR_deriv_at_zero L_mer (by rw [← hp_plus_def]; exact hZ_plus)
      rwa [← hp_plus_def] at hd
    rcases sq_eq_one_iff.mp hpdr_plus.2.1 with h1 | hm1
    · exfalso
      dsimp [ω_plus] at hR_dL
      rw [h1] at hR_dL
      rcases Metric.tendsto_nhdsWithin_nhds.mp hR_dL.tendsto_slope (1 / 2) (by norm_num) with
        ⟨η, hη_pos, hball⟩
      let h : ℝ := min (η / 2) (L_mer / 2)
      have hh_pos : 0 < h := lt_min (half_pos hη_pos) (half_pos hL_pos)
      let s : ℝ := L_mer - h
      have hs_Ioo : s ∈ Ioo 0 L_mer :=
        ⟨by dsimp [s]; linarith [min_le_right (η / 2) (L_mer / 2), half_lt_self hL_pos],
         by dsimp [s]; linarith⟩
      have hs_ne : s ∈ ({L_mer}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hs_Ioo.2.ne
      have hs_dist : dist s L_mer < η := by
        rw [Real.dist_eq]
        have hsub : s - L_mer = -h := by dsimp [s]; ring
        rw [hsub, abs_neg, abs_of_pos hh_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
      have hsl := hball hs_ne hs_dist
      rw [slope_def_field, hR_L, sub_zero, Real.dist_eq] at hsl
      have hlo : 1 / 2 < R_jac s / (s - L_mer) := by linarith [(abs_lt.mp hsl).1]
      have hneg_den : s - L_mer < 0 := by linarith [hs_Ioo.2]
      have hmul := mul_lt_mul_of_neg_right hlo hneg_den
      rw [div_mul_cancel₀ _ hneg_den.ne] at hmul
      linarith [hmul, hR_pos_Ioo s hs_Ioo, hneg_den]
    · exact hm1
  have hR_dL_neg1 : HasDerivAt R_jac (-1) L_mer := by
    have hd := hR_deriv_at_zero L_mer (by rw [← hp_plus_def]; exact hZ_plus)
    rwa [← hp_plus_def, hω_plus_eq_neg_one] at hd
  -- Distinctness of poles p_plus ≠ p_minus
  have hp_ne_poles : p_plus ≠ p_minus := by
    intro hp_eq
    have hm'_tan : @inner ℝ Vec3 _ p_minus (m' L_mer) = 0 := by
      rw [← hp_eq, hp_plus_def]; exact (hm_geo L_mer).2.1
    have hm'_unit : bilin3 (cylMetricMat3 g ι p_minus) (m' L_mer) (m' L_mer) = 1 := by
      rw [← hp_eq, hp_plus_def]; exact (hm_geo L_mer).2.2.1
    have hexp := tangent_eq_orthonormal_expansion hData hp_minus hpe₁ hpe₂ he₁_G he₂_G he₁₂_G hm'_tan
    let a := bilin3 (cylMetricMat3 g ι p_minus) (m' L_mer) e₁
    let b := bilin3 (cylMetricMat3 g ι p_minus) (m' L_mer) e₂
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      have h1 := hm'_unit
      have he₂₁ : bilin3 (cylMetricMat3 g ι p_minus) e₂ e₁ = 0 := by
        rw [hbilin_comm_S2 hp_minus e₁ e₂, he₁₂_G]
      rw [hexp, bilin3_add_left, bilin3_add_right, bilin3_add_right,
          bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
          bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
          he₁_G, he₂_G, he₁₂_G, he₂₁] at h1
      dsimp [a, b]; linarith
    rcases exists_polar_of_real_pair a b with ⟨ρ, hρ_nn, hρ_sq, θ₀, ha_eq, hb_eq⟩
    have hρ1 : ρ = 1 := by rw [hab_sq] at hρ_sq; nlinarith only [hρ_nn, hρ_sq]
    rw [hρ1, one_mul] at ha_eq hb_eq
    have hm'_rot : m' L_mer = fderiv ℝ (Φ_tilde θ₀) p_minus e₁ := by
      rw [hexp, hdf_e₁ θ₀]
      change a • e₁ + b • e₂ = Real.cos θ₀ • e₁ + Real.sin θ₀ • e₂
      rw [ha_eq, hb_eq]
    have hJ_rot : J_perp L_mer = fderiv ℝ (Φ_tilde θ₀) p_minus e₂ := by
      have heqv := spherePerp3_equivariant_of_connected_isometry_flow hData hΦ_sm hΦ_S2 hΦ_zero
        hΦ_tan hΦ_iso hε_sq hp_minus hpe₁ he₁_G θ₀
      rw [hΦ_minus θ₀, hJ_at_e₁] at heqv
      rw [hJ_def L_mer, ← hp_plus_def, hp_eq, hm'_rot, ← heqv]
    -- Commutation fderiv ℝ Z_rad p_minus (fderiv ℝ (Φ_tilde θ₀) p_minus e₁) =
    --             fderiv ℝ (Φ_tilde θ₀) p_minus (fderiv ℝ Z_rad p_minus e₁)
    have hcomm_Z :
        fderiv ℝ Z_rad p_minus (fderiv ℝ (Φ_tilde θ₀) p_minus e₁) =
          fderiv ℝ (Φ_tilde θ₀) p_minus (fderiv ℝ Z_rad p_minus e₁) := by
      have hp_sh := unitSphere2_subset_shellO_S2 hp_minus
      have hZd : DifferentiableAt ℝ Z_rad p_minus :=
        (hZ_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
      have hΦd : DifferentiableAt ℝ (Φ_tilde θ₀) p_minus :=
        ((hΦt_sm θ₀).contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
      have hlhs : HasFDerivAt (fun z => Z_rad (Φ_tilde θ₀ z))
          ((fderiv ℝ Z_rad p_minus).comp (fderiv ℝ (Φ_tilde θ₀) p_minus)) p_minus := by
        have h1 : HasFDerivAt Z_rad (fderiv ℝ Z_rad p_minus) (Φ_tilde θ₀ p_minus) := by
          rw [hΦ_minus θ₀]; exact hZd.hasFDerivAt
        exact h1.comp p_minus hΦd.hasFDerivAt
      have hev : (fun z => Z_rad (Φ_tilde θ₀ z)) =ᶠ[𝓝 p_minus]
          fun z => fderiv ℝ (Φ_tilde θ₀) z (Z_rad z) := by
        filter_upwards [isOpen_shellO_S2.mem_nhds hp_sh] with z hz
        exact hZ_push θ₀ z hz
      have hdf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Φ_tilde θ₀)) shellO_S2 :=
        (hΦt_sm θ₀).fderiv_of_isOpen isOpen_shellO_S2 (by simp)
      have hdfd : DifferentiableAt ℝ (fderiv ℝ (Φ_tilde θ₀)) p_minus :=
        (hdf_sm.contDiffAt (isOpen_shellO_S2.mem_nhds hp_sh)).differentiableAt (by simp)
      let B_bilin : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Vec3 :=
        ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] Vec3)
      have hrhs_d := B_bilin.isBoundedBilinearMap.hasFDerivAt
        (fderiv ℝ (Φ_tilde θ₀) p_minus, Z_rad p_minus) |>.comp p_minus
        (hdfd.hasFDerivAt.prodMk hZd.hasFDerivAt)
      have hval := congr_arg (fun L => L e₁) ((hev.hasFDerivAt_iff.mp hlhs).unique hrhs_d)
      simpa [B_bilin, hZ_minus] using hval
    have hω_calc :
        bilin3 (cylMetricMat3 g ι p_plus) (fderiv ℝ Z_rad p_plus (m' L_mer)) (J_perp L_mer) = 1 := by
      rw [hp_eq, hm'_rot, hJ_rot, hcomm_Z]
      have hiso := hΦ_iso θ₀ p_minus (unitSphere2_subset_shellO_S2 hp_minus)
        (fderiv ℝ Z_rad p_minus e₁) e₂
      rw [hΦ_minus θ₀] at hiso
      rw [hiso, hω_minus_eq_one]
    linarith [hω_calc, hω_plus_eq_neg_one]
  -- Differential rotation of (-m' L_mer, J_perp L_mer) at p_plus and reflection around p_plus
  have hdf_plus_neg_m' : ∀ θ : ℝ,
      fderiv ℝ (Φ_tilde θ) p_plus (- m' L_mer) =
        Real.cos θ • (- m' L_mer) + Real.sin θ • J_perp L_mer := by
    intro θ
    have h1 := hpdr_plus.2.2.1 θ
    rw [hω_plus_eq_neg_one, neg_one_mul, Real.cos_neg, Real.sin_neg] at h1
    rw [map_neg, h1]
    ext k; simp; ring
  have hodd_plus : ∀ s : ℝ,
      m (L_mer + s) = Φ_tilde Real.pi (m (L_mer - s)) ∧
      R_jac (L_mer - s) = - R_jac (L_mer + s) := by
    have hrefl_core : ∀ τ : ℝ,
        m (L_mer - τ) = Φ_tilde Real.pi (m (L_mer + τ)) ∧
        R_jac (L_mer - τ) = - R_jac (L_mer + τ) := by
      intro τ
      have hdf_pi : fderiv ℝ (Φ_tilde Real.pi) p_plus (m' L_mer) = (-1 : ℝ) • m' L_mer := by
        have h1 := hpdr_plus.2.2.1 Real.pi
        rw [hω_plus_eq_neg_one, neg_one_mul, Real.cos_neg, Real.sin_neg,
            Real.cos_pi, Real.sin_pi, neg_zero, zero_smul, add_zero] at h1
        exact h1
      have hmL_quad : quadForm4 (g (ι (m L_mer))) (fderiv ℝ ι (m L_mer) (m' L_mer)) = 1 := by
        unfold quadForm4
        rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
            (hm_geo L_mer).1 (hm_geo L_mer).2.1 (hm_geo L_mer).2.1]
        exact (hm_geo L_mer).2.2.1
      have heq_iso := sphere_geodesic_flow_isometry_equivariant hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hΦt_sm Real.pi) (hΦ_maps Real.pi) (hΦ_norm Real.pi)
        (hΦ_iso Real.pi) (hm_geo L_mer).1 (hm_geo L_mer).2.1 (by linarith [hmL_quad]) τ
      rw [← hp_plus_def, hΦ_plus Real.pi, hdf_pi, hp_plus_def, hm_flow_shift L_mer τ] at heq_iso
      have hneg_lt : quadForm4 (g (ι (m L_mer)))
          (fderiv ℝ ι (m L_mer) ((-1 : ℝ) • m' L_mer)) < 16 := by
        unfold quadForm4
        rw [map_smul, bilinForm4_smul_left, bilinForm4_smul_right]
        change (-1 : ℝ) * ((-1 : ℝ) * quadForm4 (g (ι (m L_mer))) (fderiv ℝ ι (m L_mer) (m' L_mer))) < 16
        linarith [hmL_quad]
      have heq_resc := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hm_geo L_mer).1 (hm_geo L_mer).2.1
        (by linarith [hmL_quad]) hneg_lt τ
      rw [show (-1 : ℝ) * τ = -τ by ring, hm_flow_shift L_mer (-τ), ← sub_eq_add_neg] at heq_resc
      have hcomb := heq_resc.symm.trans heq_iso
      have hm_eq : m (L_mer - τ) = Φ_tilde Real.pi (m (L_mer + τ)) := by
        have hf := congr_arg fst6 hcomb
        simp only [fst6_pack6, snd6_pack6] at hf
        exact hf
      have hm'_eq : m' (L_mer - τ) = - (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (m' (L_mer + τ))) := by
        have hs := congr_arg snd6 hcomb
        simp only [fst6_pack6, snd6_pack6, neg_one_smul] at hs
        exact neg_eq_iff_eq_neg.mp hs
      refine ⟨hm_eq, ?_⟩
      rcases hm_geo (L_mer + τ) with ⟨hms, htan_s, hG_s, _, _⟩
      have hms_sh := unitSphere2_subset_shellO_S2 hms
      have hF_S2 : Φ_tilde Real.pi (m (L_mer + τ)) ∈ unitSphere2 := hΦ_S2 Real.pi hms
      have hF_tan : @inner ℝ Vec3 _ (Φ_tilde Real.pi (m (L_mer + τ)))
          (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (m' (L_mer + τ))) = 0 :=
        hΦ_tan Real.pi hms htan_s
      have hF_unit : bilin3 (cylMetricMat3 g ι (Φ_tilde Real.pi (m (L_mer + τ))))
          (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (m' (L_mer + τ)))
          (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (m' (L_mer + τ))) = 1 := by
        rw [hΦ_iso Real.pi (m (L_mer + τ)) hms_sh, hG_s]
      have hJ_neg : J_perp (L_mer - τ) =
          - (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (J_perp (L_mer + τ))) := by
        rw [hJ_def (L_mer - τ), hm_eq, hm'_eq,
            (spherePerp3_orthonormal hData hε_sq hF_S2 hF_tan hF_unit).2.2.2.2.2,
            hJ_def (L_mer + τ),
            spherePerp3_equivariant_of_connected_isometry_flow hData hΦ_sm hΦ_S2 hΦ_zero
              hΦ_tan hΦ_iso hε_sq hms htan_s hG_s Real.pi]
      rw [hR_def (L_mer - τ), hm_eq, hZ_push Real.pi (m (L_mer + τ)) hms_sh, hJ_neg,
          show - (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (J_perp (L_mer + τ))) =
            (-1 : ℝ) • (fderiv ℝ (Φ_tilde Real.pi) (m (L_mer + τ)) (J_perp (L_mer + τ))) from
            (neg_one_smul ℝ _).symm,
          bilin3_smul_right, hΦ_iso Real.pi (m (L_mer + τ)) hms_sh, ← hR_def (L_mer + τ)]
      ring
    intro s
    have h1 := (hrefl_core (-s)).1
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at h1
    exact ⟨h1, (hrefl_core s).2⟩
  -- Smooth 2D normal-coordinate pole charts E_minus and E_plus on {u^2 + v^2 < 15}
  let e₁_plus : Vec3 := - m' L_mer
  let e₂_plus : Vec3 := J_perp L_mer
  have hpe₁_plus : @inner ℝ Vec3 _ p_plus e₁_plus = 0 := by
    dsimp [e₁_plus]; rw [hp_plus_def, inner_neg_right, (hm_geo L_mer).2.1, neg_zero]
  have hpe₂_plus : @inner ℝ Vec3 _ p_plus e₂_plus = 0 := by
    dsimp [e₂_plus]; rw [hp_plus_def]; exact (hJ_frame L_mer).2.1
  have he₁_plus_G : bilin3 (cylMetricMat3 g ι p_plus) e₁_plus e₁_plus = 1 := by
    dsimp [e₁_plus]
    have hneg : - m' L_mer = (-1 : ℝ) • m' L_mer := (neg_one_smul ℝ _).symm
    rw [hp_plus_def, hneg, bilin3_smul_left, bilin3_smul_right, (hm_geo L_mer).2.2.1]; ring
  have he₂_plus_G : bilin3 (cylMetricMat3 g ι p_plus) e₂_plus e₂_plus = 1 := by
    dsimp [e₂_plus]; rw [hp_plus_def]; exact (hJ_frame L_mer).2.2.2.2
  have he₁₂_plus_G : bilin3 (cylMetricMat3 g ι p_plus) e₁_plus e₂_plus = 0 := by
    dsimp [e₁_plus, e₂_plus]
    have hneg : - m' L_mer = (-1 : ℝ) • m' L_mer := (neg_one_smul ℝ _).symm
    rw [hp_plus_def, hneg, bilin3_smul_left, (hJ_frame L_mer).2.2.2.1, mul_zero]
  obtain ⟨E_minus, E_plus, hEm_def, hEp_def⟩ :
      ∃ (E_minus E_plus : ℝ × ℝ → Vec3),
        (∀ p : ℝ × ℝ, E_minus p = fst6 (Φ6 1 (pack6 p_minus (p.1 • e₁ + p.2 • e₂)))) ∧
        (∀ p : ℝ × ℝ, E_plus p = fst6 (Φ6 1 (pack6 p_plus (p.1 • e₁_plus + p.2 • e₂_plus)))) :=
    ⟨fun p => fst6 (Φ6 1 (pack6 p_minus (p.1 • e₁ + p.2 • e₂))),
     fun p => fst6 (Φ6 1 (pack6 p_plus (p.1 • e₁_plus + p.2 • e₂_plus))),
     fun _ => rfl, fun _ => rfl⟩
  let D15 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 15}
  have hlin_minus : ∀ u v : ℝ,
      @inner ℝ Vec3 _ p_minus (u • e₁ + v • e₂) = 0 ∧
      quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus (u • e₁ + v • e₂)) = u ^ 2 + v ^ 2 := by
    intro u v
    have htan : @inner ℝ Vec3 _ p_minus (u • e₁ + v • e₂) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hpe₁, hpe₂]; ring
    refine ⟨htan, ?_⟩
    unfold quadForm4
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp_minus htan htan]
    have he₂₁ : bilin3 (cylMetricMat3 g ι p_minus) e₂ e₁ = 0 := by
      rw [hbilin_comm_S2 hp_minus e₁ e₂, he₁₂_G]
    rw [bilin3_add_left, bilin3_add_right, bilin3_add_right,
        bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
        bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
        he₁_G, he₂_G, he₁₂_G, he₂₁]; ring
  have hlin_plus : ∀ u v : ℝ,
      @inner ℝ Vec3 _ p_plus (u • e₁_plus + v • e₂_plus) = 0 ∧
      quadForm4 (g (ι p_plus)) (fderiv ℝ ι p_plus (u • e₁_plus + v • e₂_plus)) = u ^ 2 + v ^ 2 := by
    intro u v
    have htan : @inner ℝ Vec3 _ p_plus (u • e₁_plus + v • e₂_plus) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hpe₁_plus, hpe₂_plus]; ring
    refine ⟨htan, ?_⟩
    unfold quadForm4
    rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section hp_plus htan htan]
    have he₂₁ : bilin3 (cylMetricMat3 g ι p_plus) e₂_plus e₁_plus = 0 := by
      rw [hbilin_comm_S2 hp_plus e₁_plus e₂_plus, he₁₂_plus_G]
    rw [bilin3_add_left, bilin3_add_right, bilin3_add_right,
        bilin3_smul_left, bilin3_smul_left, bilin3_smul_left, bilin3_smul_left,
        bilin3_smul_right, bilin3_smul_right, bilin3_smul_right, bilin3_smul_right,
        he₁_plus_G, he₂_plus_G, he₁₂_plus_G, he₂₁]; ring
  have hEm_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_minus D15 := by
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 • e₁ + p.2 • e₂) D15 :=
      (contDiff_fst.contDiffOn.smul contDiffOn_const).add
        (contDiff_snd.contDiffOn.smul contDiffOn_const)
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => ((1 : ℝ), pack6 p_minus (p.1 • e₁ + p.2 • e₂))) D15 :=
      contDiffOn_const.prodMk (contDiffOn_pack6 contDiffOn_const hv)
    refine (contDiff_fst6.comp_contDiffOn (hΦ6_sm.comp harg fun p hp => ?_)).congr
      fun p _ => hEm_def p
    have hp_lt : p.1 ^ 2 + p.2 ^ 2 < 15 := hp
    exact ⟨trivial, (hΦ6_sph hp_minus (hlin_minus p.1 p.2).1
      (by linarith [(hlin_minus p.1 p.2).2, hp_lt])).1⟩
  have hEp_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_plus D15 := by
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 • e₁_plus + p.2 • e₂_plus) D15 :=
      (contDiff_fst.contDiffOn.smul contDiffOn_const).add
        (contDiff_snd.contDiffOn.smul contDiffOn_const)
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => ((1 : ℝ), pack6 p_plus (p.1 • e₁_plus + p.2 • e₂_plus))) D15 :=
      contDiffOn_const.prodMk (contDiffOn_pack6 contDiffOn_const hv)
    refine (contDiff_fst6.comp_contDiffOn (hΦ6_sm.comp harg fun p hp => ?_)).congr
      fun p _ => hEp_def p
    have hp_lt : p.1 ^ 2 + p.2 ^ 2 < 15 := hp
    exact ⟨trivial, (hΦ6_sph hp_plus (hlin_plus p.1 p.2).1
      (by linarith [(hlin_plus p.1 p.2).2, hp_lt])).1⟩
  have hE_S2 : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 15 →
      E_minus p ∈ unitSphere2 ∧ E_plus p ∈ unitSphere2 := by
    intro p hp
    exact ⟨by rw [hEm_def]; exact ((hΦ6_sph hp_minus (hlin_minus p.1 p.2).1
                (by linarith [(hlin_minus p.1 p.2).2, hp])).2 1).1,
           by rw [hEp_def]; exact ((hΦ6_sph hp_plus (hlin_plus p.1 p.2).1
                (by linarith [(hlin_plus p.1 p.2).2, hp])).2 1).1⟩
  have hE_polar : ∀ ρ θ : ℝ, ρ ^ 2 < 15 →
      E_minus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m ρ) ∧
      E_plus (ρ * Real.cos θ, ρ * Real.sin θ) = Φ_tilde θ (m (L_mer - ρ)) := by
    intro ρ θ hρ_sq
    constructor
    · rw [hEm_def]
      dsimp only
      have hvec : (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂ =
          fderiv ℝ (Φ_tilde θ) p_minus (ρ • e₁) := by
        rw [map_smul, hdf_e₁ θ, smul_add, smul_smul, smul_smul]
      have hρ_lt : quadForm4 (g (ι p_minus)) (fderiv ℝ ι p_minus (ρ • e₁)) < 16 := by
        have h := (hlin_minus ρ 0).2
        simp only [zero_smul, add_zero] at h
        linarith
      have hiso := sphere_geodesic_flow_isometry_equivariant hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hΦt_sm θ) (hΦ_maps θ) (hΦ_norm θ) (hΦ_iso θ)
        hp_minus (by rw [real_inner_smul_right, hpe₁, mul_zero]) hρ_lt 1
      have hresc := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph hp_minus hpe₁ (by linarith [he₁_sq]) hρ_lt 1
      rw [hΦ_minus θ] at hiso
      rw [hvec, hiso, fst6_pack6, hresc, fst6_pack6, mul_one, ← hm_def ρ]
    · rw [hEp_def]
      dsimp only
      have hvec : (ρ * Real.cos θ) • e₁_plus + (ρ * Real.sin θ) • e₂_plus =
          fderiv ℝ (Φ_tilde θ) p_plus (ρ • e₁_plus) := by
        rw [map_smul, hdf_plus_neg_m' θ]
        dsimp [e₁_plus, e₂_plus]
        rw [smul_add, smul_smul, smul_smul]
      have hρ_lt : quadForm4 (g (ι p_plus)) (fderiv ℝ ι p_plus (ρ • e₁_plus)) < 16 := by
        have h := (hlin_plus ρ 0).2
        simp only [zero_smul, add_zero] at h
        linarith
      have hiso := sphere_geodesic_flow_isometry_equivariant hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hΦt_sm θ) (hΦ_maps θ) (hΦ_norm θ) (hΦ_iso θ)
        hp_plus (by rw [real_inner_smul_right, hpe₁_plus, mul_zero]) hρ_lt 1
      have he₁p_lt : quadForm4 (g (ι p_plus)) (fderiv ℝ ι p_plus e₁_plus) < 16 := by
        have h := (hlin_plus 1 0).2
        simp only [one_smul, zero_smul, add_zero] at h
        linarith
      have hresc := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm
        hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph hp_plus hpe₁_plus he₁p_lt hρ_lt 1
      rw [hΦ_plus θ] at hiso
      rw [hvec, hiso, fst6_pack6, hresc, fst6_pack6, mul_one]
      -- Now fst6 (Φ6 ρ (pack6 p_plus e₁_plus)) = m (L_mer - ρ)
      have hrev : fst6 (Φ6 ρ (pack6 p_plus e₁_plus)) = m (L_mer - ρ) := by
        have hmL_lt : quadForm4 (g (ι (m L_mer))) (fderiv ℝ ι (m L_mer) (m' L_mer)) < 16 := by
          unfold quadForm4
          rw [← bilin3_cylMetricMat3_eq_section_on_unitSphere2 hData.smooth_section
              (hm_geo L_mer).1 (hm_geo L_mer).2.1 (hm_geo L_mer).2.1, (hm_geo L_mer).2.2.1]
          norm_num
        have hmL_neg_lt : quadForm4 (g (ι (m L_mer)))
            (fderiv ℝ ι (m L_mer) ((-1 : ℝ) • m' L_mer)) < 16 := by
          dsimp [e₁_plus] at he₁p_lt
          rw [hp_plus_def, show - m' L_mer = (-1 : ℝ) • m' L_mer from (neg_one_smul ℝ _).symm] at he₁p_lt
          exact he₁p_lt
        have hr2 := sphere_geodesic_flow_rescaling hData hOpen_Uinv hF6_sm
          hΦ6_mem hΦ6_zero hΦ6_ode hΦ6_sph (hm_geo L_mer).1 (hm_geo L_mer).2.1 hmL_lt hmL_neg_lt ρ
        dsimp [e₁_plus]
        rw [hp_plus_def, show - m' L_mer = (-1 : ℝ) • m' L_mer from (neg_one_smul ℝ _).symm,
            hr2, fst6_pack6, show (-1 : ℝ) * ρ = -ρ by ring]
        have hsh := congr_arg fst6 (hm_flow_shift L_mer (-ρ))
        rwa [fst6_pack6, ← sub_eq_add_neg] at hsh
      rw [hrev]
  have hEm_00 : E_minus (0, 0) = p_minus := by
    have h := (hE_polar 0 0 (by norm_num)).1
    rw [zero_mul, zero_mul, hm_0, hΦ_minus 0] at h
    exact h
  have hEp_00 : E_plus (0, 0) = p_plus := by
    have h := (hE_polar 0 0 (by norm_num)).2
    rw [zero_mul, zero_mul, sub_zero, ← hp_plus_def, hΦ_plus 0] at h
    exact h
  -- Global surjectivity onto unitSphere2 by clopen connectedness
  have hΦ_int_2pi : ∀ (k : ℤ) (θ : ℝ), ∀ q ∈ shellO_S2,
      Φ_tilde (θ + (k : ℝ) * (2 * Real.pi)) q = Φ_tilde θ q := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro θ q _; simp
    · intro i ih θ q hq
      push_cast at ih ⊢
      have hrw : θ + ((i : ℝ) + 1) * (2 * Real.pi) =
          (θ + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
      rw [hrw, hΦ_add_2pi _ q hq, ih θ q hq]
    · intro i ih θ q hq
      push_cast at ih ⊢
      have hrw : (θ + (-(i : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          θ + (-(i : ℝ)) * (2 * Real.pi) := by ring
      rw [← hΦ_add_2pi _ q hq, hrw, ih θ q hq]
  have hΦ_mod_2pi : ∀ θ : ℝ,
      ∃ θ₀ ∈ Icc 0 (2 * Real.pi), ∀ q ∈ shellO_S2, Φ_tilde θ q = Φ_tilde θ₀ q := by
    intro θ
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hk_le : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hk_lt : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hθ₀_nn : 0 ≤ θ₀ := by
      have hm := (le_div_iff₀ h2pi_pos).mp hk_le
      dsimp [θ₀]; linarith
    have hθ₀_le : θ₀ ≤ 2 * Real.pi := by
      have hm := (div_lt_iff₀ h2pi_pos).mp hk_lt
      dsimp [θ₀]; linarith
    refine ⟨θ₀, ⟨hθ₀_nn, hθ₀_le⟩, fun q hq => ?_⟩
    have heq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    conv_lhs => rw [heq]
    exact hΦ_int_2pi k θ₀ q hq
  have hsurj_S2 : ∀ q ∈ unitSphere2,
      ∃ s ∈ Icc 0 L_mer, ∃ θ ∈ Icc 0 (2 * Real.pi), Φ_tilde θ (m s) = q := by
    let ψ_map : ℝ × ℝ → Vec3 := fun p => Φ_tilde p.2 (m p.1)
    let Img : Set Vec3 := ψ_map '' (Icc 0 L_mer ×ˢ Icc 0 (2 * Real.pi))
    have hImg_iff : ∀ q : Vec3,
        q ∈ Img ↔ ∃ s ∈ Icc 0 L_mer, ∃ θ : ℝ, Φ_tilde θ (m s) = q := by
      intro q
      constructor
      · rintro ⟨⟨s, θ⟩, ⟨hs, _⟩, hq⟩
        exact ⟨s, hs, θ, hq⟩
      · rintro ⟨s, hs, θ, rfl⟩
        rcases hΦ_mod_2pi θ with ⟨θ₀, hθ₀, hmod⟩
        refine ⟨(s, θ₀), ⟨hs, hθ₀⟩, ?_⟩
        dsimp [ψ_map]
        exact (hmod (m s) (unitSphere2_subset_shellO_S2 (hm_geo s).1)).symm
    have hImg_sub : Img ⊆ unitSphere2 := by
      rintro _ ⟨⟨s, θ⟩, _, rfl⟩
      exact hΦ_S2 θ (hm_geo s).1
    have hψ_cont : Continuous ψ_map := by
      dsimp [ψ_map]
      exact hΦ_sm.continuousOn.comp_continuous
        (continuous_snd.prodMk (hm_sm.continuous.comp continuous_fst))
        fun p => ⟨trivial, unitSphere2_subset_shellO_S2 (hm_geo p.1).1⟩
    have hImg_closed : IsClosed Img :=
      ((isCompact_Icc.prod isCompact_Icc).image hψ_cont).isClosed
    have hrel_open : ∀ q₀ ∈ Img,
        ∃ V : Set Vec3, IsOpen V ∧ q₀ ∈ V ∧ V ∩ unitSphere2 ⊆ Img := by
      intro q₀ hq₀
      rcases (hImg_iff q₀).mp hq₀ with ⟨s₀, hs₀, θ₀, rfl⟩
      by_cases hs0 : s₀ = 0
      · rw [hs0, hm_0, hΦ_minus θ₀]
        let ε : ℝ := min 1 L_mer
        have hε_pos : 0 < ε := lt_min (by norm_num) hL_pos
        have hε_le2 : ε ≤ 2 := le_trans (min_le_left _ _) (by norm_num)
        rcases sphere_normal_ball_surj hData hOpen_Uinv hΦ6_sm hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
            hΦ6_sph hp_minus hpe₁ hpe₂ he₁_G he₂_G he₁₂_G hε_pos hε_le2 with
          ⟨V, hOpenV, hpV, hsurjV⟩
        refine ⟨V, hOpenV, hpV, fun q ⟨hqV, hqS2⟩ => (hImg_iff q).mpr ?_⟩
        rcases hsurjV q hqV hqS2 with ⟨u₁, u₂, _, _, hu_sq, hEq⟩
        rcases exists_polar_of_real_pair u₁ u₂ with ⟨ρ, hρ_nn, hρ_sq, θ, hu₁_eq, hu₂_eq⟩
        have hρ_lt_ε : ρ < ε := by
          have h1 : ρ ^ 2 < ε ^ 2 := by rw [hρ_sq]; exact hu_sq
          nlinarith only [hρ_nn, hε_pos, h1]
        have hρ_le_L : ρ ≤ L_mer := le_of_lt (lt_of_lt_of_le hρ_lt_ε (min_le_right _ _))
        have hρ_lt15 : ρ ^ 2 < 15 := by
          have hε1 : ε ≤ 1 := min_le_left _ _
          nlinarith only [hρ_nn, hρ_lt_ε, hε1]
        refine ⟨ρ, ⟨hρ_nn, hρ_le_L⟩, θ, ?_⟩
        rw [← (hE_polar ρ θ hρ_lt15).1, hEm_def]
        dsimp only
        rw [← hu₁_eq, ← hu₂_eq, hEq]
      · by_cases hsL : s₀ = L_mer
        · rw [hsL, ← hp_plus_def, hΦ_plus θ₀]
          let ε : ℝ := min 1 L_mer
          have hε_pos : 0 < ε := lt_min (by norm_num) hL_pos
          have hε_le2 : ε ≤ 2 := le_trans (min_le_left _ _) (by norm_num)
          rcases sphere_normal_ball_surj hData hOpen_Uinv hΦ6_sm hF6_sm hΦ6_mem hΦ6_zero hΦ6_ode
              hΦ6_sph hp_plus hpe₁_plus hpe₂_plus he₁_plus_G he₂_plus_G he₁₂_plus_G
              hε_pos hε_le2 with
            ⟨V, hOpenV, hpV, hsurjV⟩
          refine ⟨V, hOpenV, hpV, fun q ⟨hqV, hqS2⟩ => (hImg_iff q).mpr ?_⟩
          rcases hsurjV q hqV hqS2 with ⟨u₁, u₂, _, _, hu_sq, hEq⟩
          rcases exists_polar_of_real_pair u₁ u₂ with ⟨ρ, hρ_nn, hρ_sq, θ, hu₁_eq, hu₂_eq⟩
          have hρ_lt_ε : ρ < ε := by
            have h1 : ρ ^ 2 < ε ^ 2 := by rw [hρ_sq]; exact hu_sq
            nlinarith only [hρ_nn, hε_pos, h1]
          have hρ_le_L : ρ ≤ L_mer := le_of_lt (lt_of_lt_of_le hρ_lt_ε (min_le_right _ _))
          have hρ_lt15 : ρ ^ 2 < 15 := by
            have hε1 : ε ≤ 1 := min_le_left _ _
            nlinarith only [hρ_nn, hρ_lt_ε, hε1]
          refine ⟨L_mer - ρ, ⟨by linarith, by linarith⟩, θ, ?_⟩
          rw [← (hE_polar ρ θ hρ_lt15).2, hEp_def]
          dsimp only
          rw [← hu₁_eq, ← hu₂_eq, hEq]
        · -- Interior point s₀ ∈ Ioo 0 L_mer
          have hs₀_Ioo : s₀ ∈ Ioo 0 L_mer :=
            ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hs0), lt_of_le_of_ne hs₀.2 hsL⟩
          have hR_s₀ : 0 < R_jac s₀ := hR_pos_Ioo s₀ hs₀_Ioo
          have hZ_s₀_ne : Z_rad (m s₀) ≠ 0 := by
            intro h0
            have hR0 : R_jac s₀ = 0 := by rw [hR_def, h0]; unfold bilin3; simp
            linarith
          let ε : ℝ := min s₀ (L_mer - s₀)
          have hε_pos : 0 < ε := lt_min hs₀_Ioo.1 (by linarith [hs₀_Ioo.2])
          have hm'_Z_orth : bilin3 (cylMetricMat3 g ι (m s₀)) (m' s₀) (Z_rad (m s₀)) = 0 := by
            rw [hbilin_comm_S2 (hm_geo s₀).1 (Z_rad (m s₀)) (m' s₀), hZm_orth_m' s₀]
          rcases sphere_meridian_strip_surj hData hΦ_sm hΦ_S2 hΦ_zero hΦ_deriv
              hΦ6_sm hΦ6_zero hΦ6_sph (hm_geo s₀).1 (hm_geo s₀).2.1 (hm_geo s₀).2.2.1
              (hZ_S2 (m s₀) (hm_geo s₀).1).2 hZ_s₀_ne hm'_Z_orth hε_pos with
            ⟨V₁, hOpenV₁, hm_V₁, hsurjV₁⟩
          let V : Set Vec3 := {z ∈ shellO_S2 | Φ_tilde (-θ₀) z ∈ V₁}
          have hOpenV : IsOpen V :=
            (hΦt_sm (-θ₀)).continuousOn.isOpen_inter_preimage isOpen_shellO_S2 hOpenV₁
          have hq₀_V : Φ_tilde θ₀ (m s₀) ∈ V := by
            have hms₀_sh := unitSphere2_subset_shellO_S2 (hm_geo s₀).1
            refine ⟨hΦ_maps θ₀ hms₀_sh, ?_⟩
            rw [← hΦ_add (-θ₀) θ₀ _ hms₀_sh, neg_add_cancel, hΦ_zero _ hms₀_sh]
            exact hm_V₁
          refine ⟨V, hOpenV, hq₀_V, fun q ⟨hqV, hqS2⟩ => (hImg_iff q).mpr ?_⟩
          have hq_rot_S2 : Φ_tilde (-θ₀) q ∈ unitSphere2 := hΦ_S2 (-θ₀) hqS2
          rcases hsurjV₁ (Φ_tilde (-θ₀) q) hqV.2 hq_rot_S2 with ⟨u, θ, hu, _, hhit⟩
          have hsh := congr_arg fst6 (hm_flow_shift s₀ u)
          rw [fst6_pack6] at hsh
          rw [hsh] at hhit
          have hsu_Icc : s₀ + u ∈ Icc 0 L_mer :=
            ⟨by linarith [hu.1, min_le_left s₀ (L_mer - s₀)],
             by linarith [hu.2, min_le_right s₀ (L_mer - s₀)]⟩
          refine ⟨s₀ + u, hsu_Icc, θ₀ + θ, ?_⟩
          have h1 := congr_arg (Φ_tilde θ₀) hhit
          rw [← hΦ_add θ₀ θ _ (unitSphere2_subset_shellO_S2 (hm_geo (s₀ + u)).1),
              ← hΦ_add θ₀ (-θ₀) _ (unitSphere2_subset_shellO_S2 hqS2),
              add_neg_cancel,
              hΦ_zero _ (unitSphere2_subset_shellO_S2 hqS2)] at h1
          exact h1
    -- Connectedness clopen argument on unitSphere2
    let U_open : Set Vec3 :=
      {x : Vec3 | ∃ V : Set Vec3, IsOpen V ∧ x ∈ V ∧ V ∩ unitSphere2 ⊆ Img}
    have hOpenU : IsOpen U_open :=
      isOpen_iff_forall_mem_open.mpr fun x ⟨V, hV, hxV, hsub⟩ =>
        ⟨V, fun y hy => ⟨V, hV, hy, hsub⟩, hV, hxV⟩
    have hImg_sub_U : Img ⊆ U_open := fun x hx =>
      let ⟨V, hV, hxV, hsub⟩ := hrel_open x hx
      ⟨V, hV, hxV, hsub⟩
    have hU_inter_S2 : unitSphere2 ∩ U_open = Img := by
      ext x
      constructor
      · rintro ⟨hxS2, ⟨V, _, hxV, hsub⟩⟩
        exact hsub ⟨hxV, hxS2⟩
      · intro hx
        exact ⟨hImg_sub hx, hImg_sub_U hx⟩
    have hp_in_Img : p_minus ∈ Img :=
      (hImg_iff p_minus).mpr ⟨0, ⟨le_refl 0, hL_pos.le⟩, 0, by rw [hm_0, hΦ_minus 0]⟩
    have hU_nonempty : (unitSphere2 ∩ U_open).Nonempty :=
      ⟨p_minus, hU_inter_S2.symm ▸ hp_in_Img⟩
    have hcover : unitSphere2 ⊆ U_open ∪ Imgᶜ := fun x _ => by
      by_cases hx : x ∈ Img
      · exact Or.inl (hImg_sub_U hx)
      · exact Or.inr hx
    intro q hq_S2
    have hq_in_Img : q ∈ Img := by
      by_contra hq_not
      have hcompl_ne : (unitSphere2 ∩ Imgᶜ).Nonempty := ⟨q, hq_S2, hq_not⟩
      rcases isConnected_unitSphere2.isPreconnected U_open (Imgᶜ) hOpenU hImg_closed.isOpen_compl
          hcover hU_nonempty hcompl_ne with ⟨z, hzS2, hzU, hzNot⟩
      have hz_Img : z ∈ Img := hU_inter_S2 ▸ ⟨hzS2, hzU⟩
      exact hzNot hz_Img
    rcases hq_in_Img with ⟨⟨s, θ⟩, ⟨hs, hθ⟩, hq_eq⟩
    exact ⟨s, hs, θ, hθ, hq_eq⟩
  exact ⟨Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, e₁, e₂,
    m, m', J_perp, R_jac, L_mer, E_minus, E_plus,
    hΩ_ne, hL_pos, hp_minus, hp_plus, hp_ne_poles,
    hΦ_sm, hZ_sm, hΦ_norm, hΦ_maps, hΦ_S2, hΦ_zero, hΦ_add, hΦ_2pi, hΦ_add_2pi,
    hΦ_deriv, hZ_push, hZ_S2, hΦ_tan, hΦ_iso,
    hZ_minus, hZ_plus, fun θ => ⟨hΦ_minus θ, hΦ_plus θ⟩,
    hpe₁, hpe₂, he₁_sq, he₂_sq, he₁₂,
    hm_sm, hm'_sm, hJ_sm, hR_sm,
    hm_0, hm'_0, hJ_0, hp_plus_def.symm,
    fun s => ⟨(hm_geo s).1, (hm_geo s).2.1, (hJ_frame s).2.1,
              (hm_geo s).2.2.1, (hJ_frame s).2.2.2.2, (hJ_frame s).2.2.2.1,
              (hm_geo s).2.2.2.1, (hm_geo s).2.2.2.2⟩,
    hZ_along_m, hZ_along_rot,
    hR_0, hR_L, hR_d0, hR_dL_neg1, hR_pos_Ioo,
    fun s => ⟨(hodd_minus s).1, (hodd_minus s).2.2⟩, hodd_plus,
    hEm_sm, hEp_sm, hEm_00, hEp_00, hE_S2, hE_polar, hsurj_S2⟩

end TruthMines.RotatingDegenerateHawkingRigidity
