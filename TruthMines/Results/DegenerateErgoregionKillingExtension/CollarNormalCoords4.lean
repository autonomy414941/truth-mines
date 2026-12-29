module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.CollarTubularChart4

/-!
# Two-Hemisphere `g_S`-Normal Coordinate Atlas, NHEK Horizon Jets, and Ergosurface Transversality

Constructs a smooth two-chart `g_S`-normal coordinate family on `unitSphere3` and derives:

1. **Two-Hemisphere Smooth Oriented Orthonormal Frame (`hemiFrame3`) & Quadratic `g_S`-Normal
   Coordinates (`hemiNormalChart3`)**: Covers `unitSphere3` by two compact caps
   `hemiCap3 0 = {u ∈ S² | u₀² ≤ 2/3}` and `hemiCap3 1 = {u ∈ S² | 1/3 ≤ u₀²}` equipped with
   `C^∞` families of `g_S`-normal coordinates `(u, x) ↦ hemiNormalChart3 S i u x ∈ S²` satisfying
   `g^{(2)}_{ab}(u, 0) = δ_{ab}` and `∂_c g^{(2)}_{ab}(u, 0) = 0`.
2. **Exact NHEK Normal-Coordinate Horizon Jet Identities**: Evaluates the first and second normal
   derivatives of `y_S ∘ w` and the first normal derivatives of `Z♭` at `x = 0` uniformly across
   all `u ∈ hemiCap3 i` (including poles, cusps, and equator).
3. **Polar Ergosurface Transversality (`exists_transverse_collar_threshold`)**: Combines the
   Bochner symmetry-axis ray (`Z_col = 0`, `g(T, T) = -(2/U_tot) R² + O(R³) < 0`) with strict
   transverse convexity `∂_a ∂_b g(T, T)(0, 0) = 2 Ω_rot² δ_{ab} > 0` at every horizon pole to
   prove `df_T` and `dσ_3` are linearly independent along `{0 < σ_3 ≤ 2 δ_tr} ∩ {f_T = 0}`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set Filter
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. `Vec2` calculus helpers and two-hemisphere smooth oriented orthonormal frame -/

/-- Two-dimensional coordinate vector `(x₁, x₂) ∈ ℝ²`. -/
abbrev Vec2 : Type := Fin 2 → ℝ

/-- Standard basis vector `e_a` on `Vec2`. -/
def basisVec2 (a : Fin 2) : Vec2 :=
  fun b => if b = a then 1 else 0

/-- Continuous linear coordinate projection `x ↦ x a` on `Vec2`. -/
def coordCLM2 (a : Fin 2) : Vec2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj a

@[simp]
lemma coordCLM2_apply (a : Fin 2) (x : Vec2) : coordCLM2 a x = x a := rfl

/-- Partial derivative `∂_{x_a} f(x)` on `Vec2`. -/
def pderiv2 (a : Fin 2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  fderiv ℝ f x (basisVec2 a)

lemma vec2_eq_sum_basisVec2 (x : Vec2) :
    x = ∑ a : Fin 2, (x a) • basisVec2 a := by
  ext b
  fin_cases b <;> simp [basisVec2]

lemma fderiv_apply_eq_sum_pderiv2 (f : Vec2 → ℝ) (x v : Vec2) :
    fderiv ℝ f x v = ∑ a : Fin 2, v a * pderiv2 a f x := by
  conv_lhs => rw [vec2_eq_sum_basisVec2 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

lemma contDiffOn_pderiv2_top (a : Fin 2) {f : Vec2 → ℝ} {Ω : Set Vec2}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 a f) Ω := by
  unfold pderiv2
  exact (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

lemma pderiv2_comm (a b : Fin 2) {f : Vec2 → ℝ} {x : Vec2} (hf : ContDiffAt ℝ 2 f x) :
    pderiv2 a (pderiv2 b f) x = pderiv2 b (pderiv2 a f) x := by
  unfold pderiv2
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have ev_eq : ∀ c d : Fin 2,
      fderiv ℝ (fun y => fderiv ℝ f y (basisVec2 d)) x (basisVec2 c) =
        fderiv ℝ (fderiv ℝ f) x (basisVec2 c) (basisVec2 d) := by
    intro c d
    let ev : (Vec2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec2 d)
    have hd : HasFDerivAt (fun y => ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd_d.hasFDerivAt
    change fderiv ℝ (fun y => ev (fderiv ℝ f y)) x (basisVec2 c) = _
    rw [hd.fderiv]; rfl
  rw [ev_eq a b, ev_eq b a]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (basisVec2 a) (basisVec2 b)

/-- Compact hemisphere/belt caps covering `unitSphere3`:
`hemiCap3 0 = {u ∈ S² | u₀² ≤ 2/3}` and `hemiCap3 1 = {u ∈ S² | 1/3 ≤ u₀²}`. -/
def hemiCap3 (i : Fin 2) : Set Vec3 :=
  if i = 0 then {u ∈ unitSphere3 | u 0 ^ 2 ≤ (2 / 3 : ℝ)}
  else {u ∈ unitSphere3 | (1 / 3 : ℝ) ≤ u 0 ^ 2}

lemma hemiCap3_sub_unitSphere3 (i : Fin 2) : hemiCap3 i ⊆ unitSphere3 := by
  intro u hu
  fin_cases i <;> exact hu.1

lemma hemiCap3_cover : hemiCap3 0 ∪ hemiCap3 1 = unitSphere3 := by
  ext u
  constructor
  · rintro (hu | hu)
    · exact hemiCap3_sub_unitSphere3 0 hu
    · exact hemiCap3_sub_unitSphere3 1 hu
  · intro hu
    by_cases h : u 0 ^ 2 ≤ (2 / 3 : ℝ)
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, by linarith⟩

lemma isCompact_hemiCap3 (i : Fin 2) : IsCompact (hemiCap3 i) := by
  fin_cases i
  · refine isCompact_unitSphere3.of_isClosed_subset ?_ (hemiCap3_sub_unitSphere3 0)
    change IsClosed (unitSphere3 ∩ {u : Vec3 | u 0 ^ 2 ≤ (2 / 3 : ℝ)})
    have hcl_u : IsClosed unitSphere3 := isCompact_unitSphere3.isClosed
    exact hcl_u.inter (isClosed_le (((coordCLM3 0).continuous).pow 2) continuous_const)
  · refine isCompact_unitSphere3.of_isClosed_subset ?_ (hemiCap3_sub_unitSphere3 1)
    change IsClosed (unitSphere3 ∩ {u : Vec3 | (1 / 3 : ℝ) ≤ u 0 ^ 2})
    have hcl_u : IsClosed unitSphere3 := isCompact_unitSphere3.isClosed
    exact hcl_u.inter (isClosed_le continuous_const (((coordCLM3 0).continuous).pow 2))

/-- Seed vector `e_0` (`i = 0`) or `e_1` (`i = 1`) projected onto `T_u S²`. -/
def hemiSeedVec3 (i : Fin 2) : Vec3 :=
  if i = 0 then basisVec3 0 else basisVec3 1

namespace RotatingDegenerateVacuumExterior4

lemma euclidNormSq3_tangProj3_hemiSeed_pos {i : Fin 2} {u : Vec3} (hu : u ∈ hemiCap3 i) :
    (1 / 3 : ℝ) ≤ euclidNormSq3 (tangProj3 u (hemiSeedVec3 i)) := by
  have hu_sph : u ∈ unitSphere3 := hemiCap3_sub_unitSphere3 i hu
  have hu1 : euclidNormSq3 u = 1 := hu_sph
  simp only [euclidNormSq3, Fin.sum_univ_three] at hu1
  fin_cases i
  · change (1 / 3 : ℝ) ≤ euclidNormSq3 (tangProj3 u (hemiSeedVec3 0))
    have hle : u 0 ^ 2 ≤ (2 / 3 : ℝ) := hu.2
    have hev : tangProj3 u (hemiSeedVec3 0) = ![1 - u 0 * u 0, -(u 0 * u 1), -(u 0 * u 2)] := by
      ext k
      fin_cases k <;> simp [hemiSeedVec3, tangProj3, basisVec3]
    have hval : euclidNormSq3 (tangProj3 u (hemiSeedVec3 0)) = 1 - u 0 ^ 2 := by
      rw [hev]
      simp only [euclidNormSq3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (u 0 ^ 2) * hu1
    linarith
  · change (1 / 3 : ℝ) ≤ euclidNormSq3 (tangProj3 u (hemiSeedVec3 1))
    have hge : (1 / 3 : ℝ) ≤ u 0 ^ 2 := hu.2
    have hev : tangProj3 u (hemiSeedVec3 1) = ![-(u 1 * u 0), 1 - u 1 * u 1, -(u 1 * u 2)] := by
      ext k
      fin_cases k <;> simp [hemiSeedVec3, tangProj3, basisVec3]
    have hval : euclidNormSq3 (tangProj3 u (hemiSeedVec3 1)) = 1 - u 1 ^ 2 := by
      rw [hev]
      simp only [euclidNormSq3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (u 1 ^ 2) * hu1
    nlinarith [sq_nonneg (u 2)]

/-- First normalized hemisphere tangent vector field `e₁(u)` on `S²`. -/
def hemiRawE1 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) (u : Vec3) : Vec3 :=
  (Real.sqrt (quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))))⁻¹ •
    tangProj3 u (hemiSeedVec3 i)

/-- Unnormalized Gram-Schmidt partner `w₂(u) = u × e₁(u) - g_S(e₁, u × e₁) e₁(u)`. -/
def hemiRawW2 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) (u : Vec3) : Vec3 :=
  let e₁ := S.hemiRawE1 i u
  let cr := cross3 u e₁
  cr - (bilinForm3 (S.sphereMetric3 u) e₁ cr) • e₁

/-- Second normalized hemisphere tangent vector field `e₂(u)` on `S²`. -/
def hemiRawE2 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) (u : Vec3) : Vec3 :=
  (Real.sqrt (quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)))⁻¹ • S.hemiRawW2 i u

/-- Smooth oriented `g_S`-orthonormal frame `(e₁(u), e₂(u))` on hemisphere `i ∈ Fin 2`. -/
def hemiFrame3 (S : RotatingDegenerateVacuumExterior4) (i a : Fin 2) (u : Vec3) : Vec3 :=
  if a = 0 then S.hemiRawE1 i u else S.hemiRawE2 i u

/-- Open shell neighborhood of `hemiCap3 i` on which `hemiFrame3 S i` is smooth and nondegenerate. -/
def hemiOpen3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) : Set Vec3 :=
  {u ∈ S.outwardShell3 |
    (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u ∧
    0 < quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i)) ∧
    0 < quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)}

lemma hemiSphere_frame_props (S : RotatingDegenerateVacuumExterior4)
    (i : Fin 2) {u : Vec3} (hu_sph : u ∈ unitSphere3)
    (hq₁_pos : 0 < quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))) :
    u ∈ S.hemiOpen3 i ∧
    (∀ a : Fin 2, (∑ k : Fin 3, u k * S.hemiFrame3 i a u k) = 0) ∧
    (∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 u) (S.hemiFrame3 i a u) (S.hemiFrame3 i b u) =
        if a = b then 1 else 0) ∧
    0 < det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) ∧
    Real.sqrt (S.sphereMetric3 u).det *
      det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) = 1 := by
  have hsh : u ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu_sph
  have how : u ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hu_sph
  have hsymm : (S.sphereMetric3 u).IsSymm := S.sphereMetric3_symm hsh
  have hu_norm : euclidNormSq3 u = 1 := hu_sph
  have hu_dot : (∑ k : Fin 3, u k * u k) = 1 := by
    simpa [euclidNormSq3, sq] using hu_norm
  let w₁ : Vec3 := tangProj3 u (hemiSeedVec3 i)
  have hw₁_orth : (∑ k : Fin 3, u k * w₁ k) = 0 := tangProj3_orth hu_sph (hemiSeedVec3 i)
  let s₁ : ℝ := (Real.sqrt (quadForm3 (S.sphereMetric3 u) w₁))⁻¹
  let e₁ : Vec3 := S.hemiRawE1 i u
  have he₁_def : e₁ = s₁ • w₁ := rfl
  have he₁_orth : (∑ k : Fin 3, u k * e₁ k) = 0 := by
    have : (∑ k : Fin 3, u k * e₁ k) = s₁ * (∑ k : Fin 3, u k * w₁ k) := by
      simp only [he₁_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hw₁_orth, mul_zero]
  have he₁_unit : quadForm3 (S.sphereMetric3 u) e₁ = 1 := by
    have hscale : quadForm3 (S.sphereMetric3 u) e₁ =
        s₁ ^ 2 * quadForm3 (S.sphereMetric3 u) w₁ := by
      unfold quadForm3 bilinForm3
      simp only [he₁_def, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    dsimp only [s₁] at hscale
    rw [hscale, inv_pow, Real.sq_sqrt (le_of_lt hq₁_pos), inv_mul_cancel₀ (ne_of_gt hq₁_pos)]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    rw [h0] at he₁_unit
    unfold quadForm3 bilinForm3 at he₁_unit
    simp at he₁_unit
  have he₁_norm_pos : 0 < euclidNormSq3 e₁ := by
    by_contra hle
    push Not at hle
    exact he₁_ne ((euclidNormSq3_eq_zero_iff e₁).mp
      (le_antisymm hle (euclidNormSq3_nonneg e₁)))
  let cr : Vec3 := cross3 u e₁
  let c₁₂ : ℝ := bilinForm3 (S.sphereMetric3 u) e₁ cr
  let w₂ : Vec3 := S.hemiRawW2 i u
  have hw₂_def : w₂ = cr - c₁₂ • e₁ := rfl
  have hcr_orth_u : (∑ k : Fin 3, u k * cr k) = 0 := dot_cross3_left u e₁
  have hw₂_orth : (∑ k : Fin 3, u k * w₂ k) = 0 := by
    have : (∑ k : Fin 3, u k * w₂ k) =
        (∑ k : Fin 3, u k * cr k) - c₁₂ * (∑ k : Fin 3, u k * e₁ k) := by
      simp only [hw₂_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [this, hcr_orth_u, he₁_orth, mul_zero, sub_zero]
  have hdet_w₂ : det3 u e₁ w₂ = euclidNormSq3 e₁ := by
    have h1 : det3 u e₁ w₂ = det3 u e₁ cr := by
      simp only [det3, hw₂_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, det3_eq_dot_cross3]
    have hsq : (∑ k : Fin 3, cr k * cr k) = euclidNormSq3 cr := by
      simp [euclidNormSq3, sq]
    change (∑ k : Fin 3, cr k * cr k) = euclidNormSq3 e₁
    rw [hsq, euclidNormSq3_cross3, hu_norm, he₁_orth]
    ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hd0 : det3 u e₁ w₂ = 0 := by simp [det3, h0]
    linarith [hdet_w₂, he₁_norm_pos]
  have he₁_w₂_orth : bilinForm3 (S.sphereMetric3 u) e₁ w₂ = 0 := by
    have hlin : bilinForm3 (S.sphereMetric3 u) e₁ w₂ =
        bilinForm3 (S.sphereMetric3 u) e₁ cr - c₁₂ * quadForm3 (S.sphereMetric3 u) e₁ := by
      unfold quadForm3 bilinForm3
      simp only [hw₂_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hlin, he₁_unit, mul_one]
    exact sub_self c₁₂
  have hq₂_pos : 0 < quadForm3 (S.sphereMetric3 u) w₂ := S.sphereMetric3_posDef hu_sph hw₂_ne
  let s₂ : ℝ := (Real.sqrt (quadForm3 (S.sphereMetric3 u) w₂))⁻¹
  have hs₂_pos : 0 < s₂ := inv_pos.mpr (Real.sqrt_pos.mpr hq₂_pos)
  let e₂ : Vec3 := S.hemiRawE2 i u
  have he₂_def : e₂ = s₂ • w₂ := rfl
  have he₂_orth : (∑ k : Fin 3, u k * e₂ k) = 0 := by
    have : (∑ k : Fin 3, u k * e₂ k) = s₂ * (∑ k : Fin 3, u k * w₂ k) := by
      simp only [he₂_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hw₂_orth, mul_zero]
  have he₂_unit : quadForm3 (S.sphereMetric3 u) e₂ = 1 := by
    have hscale : quadForm3 (S.sphereMetric3 u) e₂ = s₂ ^ 2 * quadForm3 (S.sphereMetric3 u) w₂ := by
      unfold quadForm3 bilinForm3
      simp only [he₂_def, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    dsimp only [s₂] at hscale
    rw [hscale, inv_pow, Real.sq_sqrt (le_of_lt hq₂_pos), inv_mul_cancel₀ (ne_of_gt hq₂_pos)]
  have he₁_e₂_orth : bilinForm3 (S.sphereMetric3 u) e₁ e₂ = 0 := by
    have hscale : bilinForm3 (S.sphereMetric3 u) e₁ e₂ =
        s₂ * bilinForm3 (S.sphereMetric3 u) e₁ w₂ := by
      unfold bilinForm3
      simp only [he₂_def, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hscale, he₁_w₂_orth, mul_zero]
  have hdet_pos : 0 < det3 u e₁ e₂ := by
    have hscale : det3 u e₁ e₂ = s₂ * det3 u e₁ w₂ := by
      simp only [det3, he₂_def, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hscale, hdet_w₂]
    exact mul_pos hs₂_pos he₁_norm_pos
  have htu : S.tangEmbedVec4 u u = 0 := by
    unfold tangEmbedVec4
    rw [tangProj3_self hu_sph, map_zero]
  have hu_unit : quadForm3 (S.sphereMetric3 u) u = 1 := by
    unfold quadForm3
    rw [S.bilinForm3_sphereMetric3, hu_dot, mul_one, htu]
    unfold bilinForm4; simp
  have hu_e₁_orth : bilinForm3 (S.sphereMetric3 u) u e₁ = 0 := by
    rw [S.bilinForm3_sphereMetric3, hu_dot, he₁_orth, mul_zero, zero_add, htu]
    unfold bilinForm4; simp
  have hu_e₂_orth : bilinForm3 (S.sphereMetric3 u) u e₂ = 0 := by
    rw [S.bilinForm3_sphereMetric3, hu_dot, he₂_orth, mul_zero, zero_add, htu]
    unfold bilinForm4; simp
  have hbil_symm : ∀ a b : Vec3,
      bilinForm3 (S.sphereMetric3 u) a b = bilinForm3 (S.sphereMetric3 u) b a := by
    intro a b
    unfold bilinForm3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have hkl : S.sphereMetric3 u k l = S.sphereMetric3 u l k := by
      have := congr_fun (congr_fun hsymm l) k
      simpa [Matrix.transpose_apply] using this
    rw [hkl]; ring
  let E := colMat3 u e₁ e₂
  have hmat_id : Eᵀ * S.sphereMetric3 u * E = 1 := by
    have hentry : ∀ r s : Fin 3,
        (Eᵀ * S.sphereMetric3 u * E) r s =
          bilinForm3 (S.sphereMetric3 u) (fun k => E k r) (fun l => E l s) := by
      intro r s
      unfold bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    ext r s
    rw [hentry r s]
    fin_cases r <;> fin_cases s
    · simpa [E, colMat3, quadForm3] using hu_unit
    · simpa [E, colMat3] using hu_e₁_orth
    · simpa [E, colMat3] using hu_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using hu_e₁_orth
    · simpa [E, colMat3, quadForm3] using he₁_unit
    · simpa [E, colMat3] using he₁_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using hu_e₂_orth
    · rw [hbil_symm]; simpa [E, colMat3] using he₁_e₂_orth
    · simpa [E, colMat3, quadForm3] using he₂_unit
  have hdet_prod : (S.sphereMetric3 u).det * (det3 u e₁ e₂) ^ 2 = 1 := by
    have hd := congr_arg Matrix.det hmat_id
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
        det_colMat3] at hd
    linarith
  have hvol_one : Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂ = 1 := by
    have hdetM_nn : 0 ≤ (S.sphereMetric3 u).det := le_of_lt (S.sphereMetric3_det_pos hu_sph)
    have hprod_nn : 0 ≤ Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂ :=
      mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hdet_pos)
    have hsq_one : (Real.sqrt (S.sphereMetric3 u).det * det3 u e₁ e₂) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hdetM_nn, hdet_prod]
    nlinarith
  have hu_open : u ∈ S.hemiOpen3 i :=
    ⟨how, by rw [hu_norm]; norm_num, hq₁_pos, hq₂_pos⟩
  refine ⟨hu_open, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact he₁_orth
    · exact he₂_orth
  · intro a b
    fin_cases a <;> fin_cases b <;> simp only [hemiFrame3, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, one_ne_zero]
    · exact he₁_unit
    · exact he₁_e₂_orth
    · rw [hbil_symm]; exact he₁_e₂_orth
    · exact he₂_unit
  · simpa [hemiFrame3] using hdet_pos
  · simpa [hemiFrame3] using hvol_one

lemma hemiOpen3_unitSphere3_frame_props (S : RotatingDegenerateVacuumExterior4)
    (i : Fin 2) {u : Vec3} (hu_open : u ∈ S.hemiOpen3 i) (hu_sph : u ∈ unitSphere3) :
    u ∈ S.hemiOpen3 i ∧
    (∀ a : Fin 2, (∑ k : Fin 3, u k * S.hemiFrame3 i a u k) = 0) ∧
    (∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 u) (S.hemiFrame3 i a u) (S.hemiFrame3 i b u) =
        if a = b then 1 else 0) ∧
    0 < det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) ∧
    Real.sqrt (S.sphereMetric3 u).det *
      det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) = 1 :=
  S.hemiSphere_frame_props i hu_sph hu_open.2.2.1

lemma hemiCap3_frame_props (S : RotatingDegenerateVacuumExterior4)
    (i : Fin 2) {u : Vec3} (hu : u ∈ hemiCap3 i) :
    u ∈ S.hemiOpen3 i ∧
    (∀ a : Fin 2, (∑ k : Fin 3, u k * S.hemiFrame3 i a u k) = 0) ∧
    (∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 u) (S.hemiFrame3 i a u) (S.hemiFrame3 i b u) =
        if a = b then 1 else 0) ∧
    0 < det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) ∧
    Real.sqrt (S.sphereMetric3 u).det *
      det3 u (S.hemiFrame3 i 0 u) (S.hemiFrame3 i 1 u) = 1 := by
  have hu_sph : u ∈ unitSphere3 := hemiCap3_sub_unitSphere3 i hu
  have hw₁_norm : (1 / 3 : ℝ) ≤ euclidNormSq3 (tangProj3 u (hemiSeedVec3 i)) :=
    euclidNormSq3_tangProj3_hemiSeed_pos hu
  have hw₁_ne : tangProj3 u (hemiSeedVec3 i) ≠ 0 := by
    intro h0
    have : euclidNormSq3 (tangProj3 u (hemiSeedVec3 i)) = 0 :=
      (euclidNormSq3_eq_zero_iff _).mpr h0
    linarith
  exact S.hemiSphere_frame_props i hu_sph (S.sphereMetric3_posDef hu_sph hw₁_ne)

lemma isOpen_hemiOpen3_and_contDiffOn_hemiFrame3
    (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) :
    IsOpen (S.hemiOpen3 i) ∧
    (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiFrame3 i a) (S.hemiOpen3 i)) := by
  have how_sub : S.outwardShell3 ⊆ S.sphereShell3 := S.outwardShell3_sub_sphereShell3
  have htp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec3 => tangProj3 u (hemiSeedVec3 i)) :=
    contDiff_tangProj3 (hemiSeedVec3 i)
  have hq₁_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i)))
      S.outwardShell3 := by
    unfold quadForm3 bilinForm3
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((((coordCLM3 k).contDiff.comp htp_cd).contDiffOn).mul
        ((S.contDiffOn_sphereMetric3 k l).mono how_sub)).mul
        (((coordCLM3 l).contDiff.comp htp_cd).contDiffOn)
  let U₁ : Set Vec3 :=
    {u ∈ S.outwardShell3 |
      (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u ∧
      0 < quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))}
  have hU₁_open : IsOpen U₁ := by
    have ho1 : IsOpen {u ∈ S.outwardShell3 | (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u} :=
      S.isOpen_outwardShell3.inter (isOpen_lt continuous_const continuous_euclidNormSq3)
    have hU₁_eq : U₁ =
        {u ∈ {v ∈ S.outwardShell3 | (1 / 2 : ℝ) ^ 2 < euclidNormSq3 v} |
          0 < quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))} := by
      ext u; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hU₁_eq]
    exact (hq₁_cd.continuousOn.mono fun _ hu => hu.1).isOpen_inter_preimage ho1
      (isOpen_lt continuous_const continuous_id)
  have hU₁_sub : U₁ ⊆ S.sphereShell3 := fun _ hu => how_sub hu.1
  have he₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiRawE1 i) U₁ := by
    unfold hemiRawE1
    have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => Real.sqrt (quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))))
        U₁ :=
      (hq₁_cd.mono fun _ hu => hu.1).sqrt fun _ hu => ne_of_gt hu.2.2
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 =>
          (Real.sqrt (quadForm3 (S.sphereMetric3 u) (tangProj3 u (hemiSeedVec3 i))))⁻¹) U₁ :=
      hsqrt.inv fun _ hu => ne_of_gt (Real.sqrt_pos.mpr hu.2.2)
    exact hinv.smul htp_cd.contDiffOn
  have hcr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => cross3 u (S.hemiRawE1 i u)) U₁ := by
    rw [contDiffOn_pi]
    intro k
    fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      exact (((coordCLM3 _).contDiff.contDiffOn).mul
        ((coordCLM3 _).contDiff.comp_contDiffOn he₁_cd)).sub
        (((coordCLM3 _).contDiff.contDiffOn).mul
          ((coordCLM3 _).contDiff.comp_contDiffOn he₁_cd))
  have hc₁₂_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => bilinForm3 (S.sphereMetric3 u) (S.hemiRawE1 i u)
        (cross3 u (S.hemiRawE1 i u))) U₁ := by
    unfold bilinForm3
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((((coordCLM3 k).contDiff.comp_contDiffOn he₁_cd).mul
        ((S.contDiffOn_sphereMetric3 k l).mono hU₁_sub)).mul
        ((coordCLM3 l).contDiff.comp_contDiffOn hcr_cd))
  have hw₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiRawW2 i) U₁ :=
    hcr_cd.sub (hc₁₂_cd.smul he₁_cd)
  have hq₂_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)) U₁ := by
    unfold quadForm3 bilinForm3
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((((coordCLM3 k).contDiff.comp_contDiffOn hw₂_cd).mul
        ((S.contDiffOn_sphereMetric3 k l).mono hU₁_sub)).mul
        ((coordCLM3 l).contDiff.comp_contDiffOn hw₂_cd))
  have hopen_eq : S.hemiOpen3 i =
      {u ∈ U₁ | 0 < quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)} := by
    ext u
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hopen : IsOpen (S.hemiOpen3 i) := by
    rw [hopen_eq]
    exact hq₂_cd.continuousOn.isOpen_inter_preimage hU₁_open
      (isOpen_lt continuous_const continuous_id)
  have hsub_U₁ : S.hemiOpen3 i ⊆ U₁ := fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.1⟩
  have he₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiRawE2 i) (S.hemiOpen3 i) := by
    unfold hemiRawE2
    have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => Real.sqrt (quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)))
        (S.hemiOpen3 i) :=
      (hq₂_cd.mono hsub_U₁).sqrt fun _ hu => ne_of_gt hu.2.2.2
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => (Real.sqrt (quadForm3 (S.sphereMetric3 u) (S.hemiRawW2 i u)))⁻¹)
        (S.hemiOpen3 i) :=
      hsqrt.inv fun _ hu => ne_of_gt (Real.sqrt_pos.mpr hu.2.2.2)
    exact hinv.smul (hw₂_cd.mono hsub_U₁)
  refine ⟨hopen, fun a => ?_⟩
  fin_cases a
  · change ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiRawE1 i) (S.hemiOpen3 i)
    exact he₁_cd.mono hsub_U₁
  · change ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiRawE2 i) (S.hemiOpen3 i)
    exact he₂_cd

/-! ### 2. Smooth 2D `g_S`-normal coordinate chart family on `hemiCap3 i` -/

/-- First-order tangent-projection chart `(u, x) ↦ radialProj3 (u + x₀ e₁(u) + x₁ e₂(u))`. -/
def hemiRawChart3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2)
    (u : Vec3) (x : Vec2) : Vec3 :=
  radialProj3 (u + x 0 • S.hemiFrame3 i 0 u + x 1 • S.hemiFrame3 i 1 u)

/-- Open domain in `Vec3 × Vec2` on which `hemiRawChart3` is smooth and valued in `unitSphere3`. -/
def hemiRawDom3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) : Set (Vec3 × Vec2) :=
  {p | p.1 ∈ S.hemiOpen3 i ∧
    (1 / 2 : ℝ) ^ 2 <
      euclidNormSq3 (p.1 + p.2 0 • S.hemiFrame3 i 0 p.1 + p.2 1 • S.hemiFrame3 i 1 p.1)}

/-- First-order pullback 2D metric `h^{(1)}_{ab}(u, x)` of `S.sphereMetric3` under `hemiRawChart3`. -/
def hemiRawMetric2 (S : RotatingDegenerateVacuumExterior4) (i a b : Fin 2)
    (u : Vec3) (x : Vec2) : ℝ :=
  bilinForm3 (S.sphereMetric3 (S.hemiRawChart3 i u x))
    (fderiv ℝ (S.hemiRawChart3 i u) x (basisVec2 a))
    (fderiv ℝ (S.hemiRawChart3 i u) x (basisVec2 b))

/-- 2D Christoffel symbols `γ^d_{ab}(u)` of `hemiRawMetric2` at `x = 0`. -/
def hemiChristoffel2 (S : RotatingDegenerateVacuumExterior4) (i d a b : Fin 2)
    (u : Vec3) : ℝ :=
  (1 / 2 : ℝ) *
    (pderiv2 a (S.hemiRawMetric2 i d b u) 0 +
     pderiv2 b (S.hemiRawMetric2 i d a u) 0 -
     pderiv2 d (S.hemiRawMetric2 i a b u) 0)

/-- Quadratic normal-coordinate reparametrization `Ψ_u(x)_d = x_d - ½ ∑_{a,b} γ^d_{ab}(u) x_a x_b`. -/
def hemiQuadShift2 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2)
    (u : Vec3) (x : Vec2) : Vec2 :=
  fun d => x d - (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2,
    S.hemiChristoffel2 i d a b u * x a * x b

/-- Smooth 2D `g_S`-normal coordinate chart `(u, x) ↦ hemiRawChart3 S i u (hemiQuadShift2 S i u x)`. -/
def hemiNormalChart3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2)
    (u : Vec3) (x : Vec2) : Vec3 :=
  S.hemiRawChart3 i u (S.hemiQuadShift2 i u x)

/-- Open domain in `Vec3 × Vec2` on which `hemiNormalChart3` is smooth and valued in `unitSphere3`. -/
def hemiNormalDom3 (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) : Set (Vec3 × Vec2) :=
  {p | p.1 ∈ S.hemiOpen3 i ∧ (p.1, S.hemiQuadShift2 i p.1 p.2) ∈ S.hemiRawDom3 i}

/-- Pullback 2D metric `g^{(2)}_{ab}(u, x)` of `S.sphereMetric3` under `hemiNormalChart3`. -/
def hemiNormalMetric2 (S : RotatingDegenerateVacuumExterior4) (i a b : Fin 2)
    (u : Vec3) (x : Vec2) : ℝ :=
  bilinForm3 (S.sphereMetric3 (S.hemiNormalChart3 i u x))
    (fderiv ℝ (S.hemiNormalChart3 i u) x (basisVec2 a))
    (fderiv ℝ (S.hemiNormalChart3 i u) x (basisVec2 b))

lemma hemiRawChart3_props (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) :
    IsOpen (S.hemiRawDom3 i) ∧
    (∀ u ∈ S.hemiOpen3 i, (u, (0 : Vec2)) ∈ S.hemiRawDom3 i) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiRawChart3 i p.1 p.2) (S.hemiRawDom3 i) ∧
    (∀ p ∈ S.hemiRawDom3 i, S.hemiRawChart3 i p.1 p.2 ∈ unitSphere3) ∧
    (∀ a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiRawMetric2 i a b p.1 p.2) (S.hemiRawDom3 i)) ∧
    (∀ u ∈ S.hemiOpen3 i, ∀ d p q : Fin 2,
      pderiv2 d (S.hemiRawMetric2 i p q u) 0 = pderiv2 d (S.hemiRawMetric2 i q p u) 0) ∧
    (∀ d a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiChristoffel2 i d a b) (S.hemiOpen3 i)) ∧
    (∀ u ∈ S.hemiOpen3 i, ∀ d a b : Fin 2,
      S.hemiChristoffel2 i d a b u = S.hemiChristoffel2 i d b a u) ∧
    (∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, S.hemiRawChart3 i u 0 = u) ∧
    (∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, ∀ a : Fin 2,
      fderiv ℝ (S.hemiRawChart3 i u) 0 (basisVec2 a) = S.hemiFrame3 i a u) ∧
    (∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, ∀ a b : Fin 2,
      S.hemiRawMetric2 i a b u 0 = if a = b then 1 else 0) := by
  obtain ⟨hopen_i, hframe_cd⟩ := S.isOpen_hemiOpen3_and_contDiffOn_hemiFrame3 i
  let A_lin : Vec3 × Vec2 → Vec3 := fun p =>
    p.1 + p.2 0 • S.hemiFrame3 i 0 p.1 + p.2 1 • S.hemiFrame3 i 1 p.1
  let Ω_prod : Set (Vec3 × Vec2) := S.hemiOpen3 i ×ˢ (Set.univ : Set Vec2)
  have hΩ_prod_open : IsOpen Ω_prod := hopen_i.prod isOpen_univ
  have hA_cd : ContDiffOn ℝ (⊤ : ℕ∞) A_lin Ω_prod := by
    have hf0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => S.hemiFrame3 i 0 p.1) Ω_prod :=
      (hframe_cd 0).comp contDiff_fst.contDiffOn fun _ hp => hp.1
    have hf1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => S.hemiFrame3 i 1 p.1) Ω_prod :=
      (hframe_cd 1).comp contDiff_fst.contDiffOn fun _ hp => hp.1
    have hx0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => p.2 0) Ω_prod :=
      ((coordCLM2 0).contDiff.comp contDiff_snd).contDiffOn
    have hx1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => p.2 1) Ω_prod :=
      ((coordCLM2 1).contDiff.comp contDiff_snd).contDiffOn
    exact (contDiff_fst.contDiffOn.add (hx0.smul hf0)).add (hx1.smul hf1)
  have hrawDom_eq : S.hemiRawDom3 i =
      {p ∈ Ω_prod | (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (A_lin p)} := by
    ext p; simp [hemiRawDom3, Ω_prod, A_lin]
  have hrawDom_open : IsOpen (S.hemiRawDom3 i) := by
    rw [hrawDom_eq]
    exact (contDiff_euclidNormSq3.contDiffOn.comp hA_cd (Set.mapsTo_univ _ _)).continuousOn.isOpen_inter_preimage
      hΩ_prod_open (isOpen_lt continuous_const continuous_id)
  have hzero_rawDom : ∀ u ∈ S.hemiOpen3 i, (u, (0 : Vec2)) ∈ S.hemiRawDom3 i := by
    intro u hu
    refine ⟨hu, ?_⟩
    have h0 : u + (0 : Vec2) 0 • S.hemiFrame3 i 0 u + (0 : Vec2) 1 • S.hemiFrame3 i 1 u = u := by
      simp
    rw [h0]; exact hu.2.1
  have hraw_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiRawChart3 i p.1 p.2) (S.hemiRawDom3 i) := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (radialProj3 ∘ A_lin) (S.hemiRawDom3 i)
    exact (contDiffOn_radialProj3 (R := (1 / 2 : ℝ))).comp
      (hA_cd.mono fun _ hp => ⟨hp.1, trivial⟩) fun _ hp => hp.2
  have hraw_sph : ∀ p ∈ S.hemiRawDom3 i, S.hemiRawChart3 i p.1 p.2 ∈ unitSphere3 :=
    fun _ hp => radialProj3_mem_unitSphere3 (lt_trans (by norm_num) hp.2)
  have hraw_fderiv_eq : ∀ p ∈ S.hemiRawDom3 i, ∀ a : Fin 2,
      fderiv ℝ (S.hemiRawChart3 i p.1) p.2 (basisVec2 a) =
        fderiv ℝ (fun q : Vec3 × Vec2 => S.hemiRawChart3 i q.1 q.2) p ((0 : Vec3), basisVec2 a) := by
    intro p hp a
    have hd_joint : DifferentiableAt ℝ (fun q : Vec3 × Vec2 => S.hemiRawChart3 i q.1 q.2) p :=
      ((hraw_cd.contDiffAt (hrawDom_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun x : Vec2 => (p.1, x))
        (ContinuousLinearMap.inr ℝ Vec3 Vec2) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hd_joint.hasFDerivAt.comp p.2 hin
    change HasFDerivAt (S.hemiRawChart3 i p.1) _ p.2 at hcomp
    rw [hcomp.fderiv]; rfl
  have hrawMetric_cd : ∀ a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiRawMetric2 i a b p.1 p.2) (S.hemiRawDom3 i) := by
    intro a b
    let F_raw : Vec3 × Vec2 → Vec3 := fun p => S.hemiRawChart3 i p.1 p.2
    let dF : Fin 2 → Vec3 × Vec2 → Vec3 := fun c p =>
      fderiv ℝ F_raw p ((0 : Vec3), basisVec2 c)
    have hdF_cd : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (dF c) (S.hemiRawDom3 i) := fun c =>
      (hraw_cd.fderiv_of_isOpen hrawDom_open (by simp)).clm_apply contDiffOn_const
    have hmaps_sh : MapsTo F_raw (S.hemiRawDom3 i) S.sphereShell3 :=
      fun p hp => S.unitSphere3_sub_sphereShell3 (hraw_sph p hp)
    have h_proxy_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 =>
          bilinForm3 (S.sphereMetric3 (F_raw p)) (dF a p) (dF b p)) (S.hemiRawDom3 i) := by
      unfold bilinForm3
      exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((((coordCLM3 k).contDiff.comp_contDiffOn (hdF_cd a)).mul
          ((S.contDiffOn_sphereMetric3 k l).comp hraw_cd hmaps_sh)).mul
          ((coordCLM3 l).contDiff.comp_contDiffOn (hdF_cd b)))
    refine h_proxy_cd.congr fun p hp => ?_
    dsimp only [hemiRawMetric2, F_raw, dF]
    rw [hraw_fderiv_eq p hp a, hraw_fderiv_eq p hp b]
  have hpderiv_rawMetric_symm_open : ∀ u ∈ S.hemiOpen3 i, ∀ d p q : Fin 2,
      pderiv2 d (S.hemiRawMetric2 i p q u) 0 = pderiv2 d (S.hemiRawMetric2 i q p u) 0 := by
    intro u hu d p q
    have hev : S.hemiRawMetric2 i p q u =ᶠ[nhds (0 : Vec2)] S.hemiRawMetric2 i q p u := by
      have hpre : (fun x : Vec2 => (u, x)) ⁻¹' S.hemiRawDom3 i ∈ nhds (0 : Vec2) :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hrawDom_open.mem_nhds (hzero_rawDom u hu))
      filter_upwards [hpre] with x hx
      unfold hemiRawMetric2
      have hsh : S.hemiRawChart3 i u x ∈ S.sphereShell3 :=
        S.unitSphere3_sub_sphereShell3 (hraw_sph (u, x) hx)
      have hsym := S.sphereMetric3_symm hsh
      unfold bilinForm3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have hkl : S.sphereMetric3 (S.hemiRawChart3 i u x) k l =
          S.sphereMetric3 (S.hemiRawChart3 i u x) l k := by
        have := congr_fun (congr_fun hsym l) k
        simpa [Matrix.transpose_apply] using this
      rw [hkl]; ring
    unfold pderiv2
    rw [hev.fderiv_eq]
  have hpderiv_rawMetric_cd : ∀ c a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => pderiv2 c (S.hemiRawMetric2 i a b u) 0) (S.hemiOpen3 i) := by
    intro c a b
    let M_ab : Vec3 × Vec2 → ℝ := fun p => S.hemiRawMetric2 i a b p.1 p.2
    have hM_cd : ContDiffOn ℝ (⊤ : ℕ∞) M_ab (S.hemiRawDom3 i) := hrawMetric_cd a b
    have hdM_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => fderiv ℝ M_ab p ((0 : Vec3), basisVec2 c)) (S.hemiRawDom3 i) :=
      (hM_cd.fderiv_of_isOpen hrawDom_open (by simp)).clm_apply contDiffOn_const
    have hslice_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => fderiv ℝ M_ab (u, 0) ((0 : Vec3), basisVec2 c)) (S.hemiOpen3 i) := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun p : Vec3 × Vec2 => fderiv ℝ M_ab p ((0 : Vec3), basisVec2 c)) ∘
          fun u : Vec3 => (u, (0 : Vec2))) (S.hemiOpen3 i)
      exact hdM_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu => hzero_rawDom u hu
    refine hslice_cd.congr fun u hu => ?_
    unfold pderiv2
    have hd_joint : DifferentiableAt ℝ M_ab (u, 0) :=
      ((hM_cd.contDiffAt (hrawDom_open.mem_nhds (hzero_rawDom u hu))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun x : Vec2 => (u, x))
        (ContinuousLinearMap.inr ℝ Vec3 Vec2) (0 : Vec2) :=
      (hasFDerivAt_const u (0 : Vec2)).prodMk (hasFDerivAt_id (0 : Vec2))
    have hcomp := hd_joint.hasFDerivAt.comp (0 : Vec2) hin
    change HasFDerivAt (S.hemiRawMetric2 i a b u) _ 0 at hcomp
    rw [hcomp.fderiv]; rfl
  have hγ_cd : ∀ d a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiChristoffel2 i d a b) (S.hemiOpen3 i) := fun d a b => by
    unfold hemiChristoffel2
    exact contDiffOn_const.mul
      (((hpderiv_rawMetric_cd a d b).add (hpderiv_rawMetric_cd b d a)).sub
        (hpderiv_rawMetric_cd d a b))
  have hγ_symm : ∀ u ∈ S.hemiOpen3 i, ∀ d a b : Fin 2,
      S.hemiChristoffel2 i d a b u = S.hemiChristoffel2 i d b a u := by
    intro u hu d a b
    unfold hemiChristoffel2
    rw [hpderiv_rawMetric_symm_open u hu d a b]
    ring
  have hraw_zero : ∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, S.hemiRawChart3 i u 0 = u := by
    intro u hu
    unfold hemiRawChart3
    simp only [Pi.zero_apply, zero_smul, add_zero]
    exact radialProj3_eq_self hu.2
  have hraw_fderiv_zero : ∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, ∀ a : Fin 2,
      fderiv ℝ (S.hemiRawChart3 i u) 0 (basisVec2 a) = S.hemiFrame3 i a u := by
    intro u hu a
    have hu_sph : u ∈ unitSphere3 := hu.2
    have ⟨_, horth, _, _, _⟩ := S.hemiOpen3_unitSphere3_frame_props i hu.1 hu.2
    let L_aff : Vec2 → Vec3 := fun y => u + y 0 • S.hemiFrame3 i 0 u + y 1 • S.hemiFrame3 i 1 u
    have hL_0 : L_aff 0 = u := by simp [L_aff]
    have hL_hd : HasFDerivAt L_aff
        ((coordCLM2 0).smulRight (S.hemiFrame3 i 0 u) +
         (coordCLM2 1).smulRight (S.hemiFrame3 i 1 u)) 0 := by
      have h0 : HasFDerivAt (fun y : Vec2 => u + y 0 • S.hemiFrame3 i 0 u)
          ((coordCLM2 0).smulRight (S.hemiFrame3 i 0 u)) 0 := by
        simpa using (hasFDerivAt_const u (0 : Vec2)).add
          (((coordCLM2 0).hasFDerivAt (x := (0 : Vec2))).smul_const (S.hemiFrame3 i 0 u))
      exact h0.add (((coordCLM2 1).hasFDerivAt (x := (0 : Vec2))).smul_const (S.hemiFrame3 i 1 u))
    have hu_half : u ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
      have hu1 : euclidNormSq3 u = 1 := hu_sph
      rw [hu1]; norm_num
    have hrad_diff : DifferentiableAt ℝ radialProj3 (L_aff 0) := by
      rw [hL_0]
      exact (((contDiffOn_radialProj3 (R := (1 / 2 : ℝ))).contDiffAt
        ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hu_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcomp := hrad_diff.hasFDerivAt.comp (0 : Vec2) hL_hd
    change HasFDerivAt (S.hemiRawChart3 i u) _ 0 at hcomp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL_0]
    have happ :
        ((coordCLM2 0).smulRight (S.hemiFrame3 i 0 u) +
         (coordCLM2 1).smulRight (S.hemiFrame3 i 1 u)) (basisVec2 a) =
          S.hemiFrame3 i a u := by
      fin_cases a <;> simp [ContinuousLinearMap.smulRight_apply, basisVec2]
    rw [happ, fderiv_radialProj3_on_unitSphere3 hu_sph]
    exact tangProj3_eq_self_of_orth (horth a)
  have hrawMetric_zero : ∀ u ∈ S.hemiOpen3 i ∩ unitSphere3, ∀ a b : Fin 2,
      S.hemiRawMetric2 i a b u 0 = if a = b then 1 else 0 := by
    intro u hu a b
    unfold hemiRawMetric2
    rw [hraw_zero u hu, hraw_fderiv_zero u hu a, hraw_fderiv_zero u hu b]
    exact (S.hemiOpen3_unitSphere3_frame_props i hu.1 hu.2).2.2.1 a b
  exact ⟨hrawDom_open, hzero_rawDom, hraw_cd, hraw_sph, hrawMetric_cd,
    hpderiv_rawMetric_symm_open, hγ_cd, hγ_symm, hraw_zero, hraw_fderiv_zero, hrawMetric_zero⟩

lemma exists_hemiNormalTube (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) :
    ∃ (U_cap : Set Vec3) (ρ_norm : ℝ),
      0 < ρ_norm ∧ IsOpen U_cap ∧ hemiCap3 i ⊆ U_cap ∧ U_cap ⊆ S.hemiOpen3 i ∧
      U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm ⊆ S.hemiNormalDom3 i ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2)
        (U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm) := by
  obtain ⟨hopen_i, _⟩ := S.isOpen_hemiOpen3_and_contDiffOn_hemiFrame3 i
  obtain ⟨hrawDom_open, hzero_rawDom, hraw_cd, _, _, _, hγ_cd, _, _, _, _⟩ :=
    S.hemiRawChart3_props i
  let Ω_prod : Set (Vec3 × Vec2) := S.hemiOpen3 i ×ˢ (Set.univ : Set Vec2)
  have hΩ_prod_open : IsOpen Ω_prod := hopen_i.prod isOpen_univ
  have hshift_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiQuadShift2 i p.1 p.2) Ω_prod := by
    rw [contDiffOn_pi]
    intro d
    have hxd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => p.2 d) Ω_prod :=
      ((coordCLM2 d).contDiff.comp contDiff_snd).contDiffOn
    refine hxd.sub (contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_))
    have hγ_p : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiChristoffel2 i d a b p.1) Ω_prod :=
      (hγ_cd d a b).comp contDiff_fst.contDiffOn fun _ hp => hp.1
    have hxa : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => p.2 a) Ω_prod :=
      ((coordCLM2 a).contDiff.comp contDiff_snd).contDiffOn
    have hxb : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec2 => p.2 b) Ω_prod :=
      ((coordCLM2 b).contDiff.comp contDiff_snd).contDiffOn
    exact (hγ_p.mul hxa).mul hxb
  let Φ_pair : Vec3 × Vec2 → Vec3 × Vec2 := fun p => (p.1, S.hemiQuadShift2 i p.1 p.2)
  have hΦ_pair_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_pair Ω_prod :=
    contDiff_fst.contDiffOn.prodMk hshift_cd
  have hnormDom_eq : S.hemiNormalDom3 i = {p ∈ Ω_prod | Φ_pair p ∈ S.hemiRawDom3 i} := by
    ext p; simp [hemiNormalDom3, Ω_prod, Φ_pair]
  have hnormDom_open : IsOpen (S.hemiNormalDom3 i) := by
    rw [hnormDom_eq]
    exact hΦ_pair_cd.continuousOn.isOpen_inter_preimage hΩ_prod_open hrawDom_open
  have hzero_shift : ∀ u : Vec3, S.hemiQuadShift2 i u 0 = 0 := by
    intro u; ext d; simp [hemiQuadShift2]
  have hzero_normDom : ∀ u ∈ S.hemiOpen3 i, (u, (0 : Vec2)) ∈ S.hemiNormalDom3 i := by
    intro u hu
    refine ⟨hu, ?_⟩
    rw [hzero_shift u]; exact hzero_rawDom u hu
  have hnorm_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2) (S.hemiNormalDom3 i) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun q : Vec3 × Vec2 => S.hemiRawChart3 i q.1 q.2) ∘ Φ_pair) (S.hemiNormalDom3 i)
    exact hraw_cd.comp (hΦ_pair_cd.mono fun _ hp => ⟨hp.1, trivial⟩) fun _ hp => hp.2
  have hcap_sub_open : hemiCap3 i ⊆ S.hemiOpen3 i :=
    fun u hu => (S.hemiCap3_frame_props i hu).1
  have hex_tube : ∃ (U_cap : Set Vec3) (ρ_norm : ℝ),
      0 < ρ_norm ∧ IsOpen U_cap ∧ hemiCap3 i ⊆ U_cap ∧ U_cap ⊆ S.hemiOpen3 i ∧
      U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm ⊆ S.hemiNormalDom3 i := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ (u : Vec3) (v : Vec3) (x : Vec2),
        u ∈ hemiCap3 i ∧
        dist v u < (1 : ℝ) / ((n : ℝ) + 1) ∧
        dist x 0 < (1 : ℝ) / ((n : ℝ) + 1) ∧
        (v ∉ S.hemiOpen3 i ∨ (v, x) ∉ S.hemiNormalDom3 i) := by
      intro n
      let rn : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hrn : 0 < rn := div_pos one_pos (by positivity)
      let W_n : Set Vec3 := (⋃ u ∈ hemiCap3 i, Metric.ball u rn) ∩ S.hemiOpen3 i
      have hWn_open : IsOpen W_n :=
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter hopen_i
      have hcap_Wn : hemiCap3 i ⊆ W_n := fun u hu =>
        ⟨Set.mem_biUnion hu (Metric.mem_ball_self hrn), hcap_sub_open hu⟩
      obtain ⟨⟨v, x⟩, ⟨⟨hv_un, _⟩, hx_b⟩, hnot_dom⟩ :=
        Set.not_subset.mp (hno W_n rn hrn hWn_open hcap_Wn Set.inter_subset_right)
      rcases Set.mem_iUnion₂.mp hv_un with ⟨u, hu_cap, hvu⟩
      exact ⟨u, v, x, hu_cap, hvu, hx_b, Or.inr hnot_dom⟩
    choose u_n v_n x_n hu_n hvu_n hx_n hbad_n using hseq
    obtain ⟨u₀, hu₀_cap, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_hemiCap3 i).tendsto_subseq hu_n
    have hzero_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h1.comp hφ_mono.tendsto_atTop)
    have hv_lim : Tendsto (fun n : ℕ => v_n (φ n)) atTop (nhds u₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev1 := (Metric.tendsto_nhds.mp hu_lim) (ε / 2) (half_pos hε)
      have hev2 := hzero_lim.eventually (gt_mem_nhds (half_pos hε))
      filter_upwards [hev1, hev2] with n hn1 hn2
      calc
        dist (v_n (φ n)) u₀ ≤ dist (v_n (φ n)) (u_n (φ n)) + dist (u_n (φ n)) u₀ :=
          dist_triangle _ _ _
        _ < (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1) + ε / 2 := add_lt_add (hvu_n (φ n)) hn1
        _ < ε / 2 + ε / 2 := add_lt_add_left hn2 _
        _ = ε := add_halves ε
    have hx_lim : Tendsto (fun n : ℕ => x_n (φ n)) atTop (nhds (0 : Vec2)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hzero_lim.eventually (gt_mem_nhds hε)] with n hn
      exact lt_trans (hx_n (φ n)) hn
    have hpair_lim : Tendsto (fun n : ℕ => (v_n (φ n), x_n (φ n))) atTop (nhds (u₀, (0 : Vec2))) :=
      hv_lim.prodMk_nhds hx_lim
    have hev_open := hv_lim.eventually (hopen_i.mem_nhds (hcap_sub_open hu₀_cap))
    have hev_dom := hpair_lim.eventually
      (hnormDom_open.mem_nhds (hzero_normDom u₀ (hcap_sub_open hu₀_cap)))
    obtain ⟨n, hn_open, hn_dom⟩ := (hev_open.and hev_dom).exists
    rcases hbad_n (φ n) with hno1 | hno2
    · exact hno1 hn_open
    · exact hno2 hn_dom

  obtain ⟨U_cap, ρ_norm, hρ_pos, hUcap_open, hcap_sub_U, hU_sub_open, htube_sub⟩ := hex_tube
  exact ⟨U_cap, ρ_norm, hρ_pos, hUcap_open, hcap_sub_U, hU_sub_open, htube_sub,
    hnorm_cd.mono htube_sub⟩

lemma hemiNormalChart3_props (S : RotatingDegenerateVacuumExterior4) (i : Fin 2) :
    ∃ (U_cap : Set Vec3) (ρ_norm : ℝ),
      0 < ρ_norm ∧
      IsOpen U_cap ∧ hemiCap3 i ⊆ U_cap ∧ U_cap ⊆ S.hemiOpen3 i ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2)
        (U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm) ∧
      (∀ u ∈ U_cap, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm,
        S.hemiNormalChart3 i u x ∈ unitSphere3) ∧
      (∀ a b : Fin 2,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : Vec3 × Vec2 => S.hemiNormalMetric2 i a b p.1 p.2)
          (U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm)) ∧
      (∀ u ∈ U_cap ∩ unitSphere3, S.hemiNormalChart3 i u 0 = u) ∧
      (∀ u ∈ U_cap ∩ unitSphere3, ∀ a : Fin 2,
        fderiv ℝ (S.hemiNormalChart3 i u) 0 (basisVec2 a) = S.hemiFrame3 i a u) ∧
      (∀ u ∈ U_cap ∩ unitSphere3, ∀ a b : Fin 2,
        S.hemiNormalMetric2 i a b u 0 = if a = b then 1 else 0) ∧
      (∀ u ∈ U_cap ∩ unitSphere3, ∀ a b c : Fin 2,
        pderiv2 c (S.hemiNormalMetric2 i a b u) 0 = 0) := by
  obtain ⟨hrawDom_open, hzero_rawDom, hraw_cd, hraw_sph, hrawMetric_cd,
    hpderiv_rawMetric_symm_open, _, hγ_symm, hraw_zero, hraw_fderiv_zero, hrawMetric_zero⟩ :=
    S.hemiRawChart3_props i
  obtain ⟨U_cap, ρ_norm, hρ_pos, hUcap_open, hcap_sub_U, hU_sub_open, htube_sub, hnorm_tube_cd⟩ :=
    S.exists_hemiNormalTube i
  have hzero_shift : ∀ u : Vec3, S.hemiQuadShift2 i u 0 = 0 := by
    intro u; ext d; simp [hemiQuadShift2]
  have hnorm_zero : ∀ u ∈ U_cap ∩ unitSphere3, S.hemiNormalChart3 i u 0 = u := by
    intro u hu
    unfold hemiNormalChart3
    rw [hzero_shift u, hraw_zero u ⟨hU_sub_open hu.1, hu.2⟩]
  let J_coeff : Vec3 → Fin 2 → Fin 2 → Vec2 → ℝ := fun u r a x =>
    (if r = a then 1 else 0) - ∑ p : Fin 2, S.hemiChristoffel2 i r p a u * x p
  let L_shift : Vec3 → Vec2 → (Vec2 →L[ℝ] Vec2) := fun u x =>
    ∑ d : Fin 2,
      (coordCLM2 d - (1 / 2 : ℝ) • ∑ p : Fin 2, ∑ q : Fin 2,
        S.hemiChristoffel2 i d p q u •
          (x p • coordCLM2 q + x q • coordCLM2 p)).smulRight (basisVec2 d)
  have hshift_hd : ∀ u : Vec3, ∀ x : Vec2,
      HasFDerivAt (S.hemiQuadShift2 i u) (L_shift u x) x := by
    intro u x
    have hdecomp : S.hemiQuadShift2 i u =
        fun y : Vec2 => ∑ d : Fin 2, (S.hemiQuadShift2 i u y d) • basisVec2 d := by
      funext y
      exact vec2_eq_sum_basisVec2 (S.hemiQuadShift2 i u y)
    rw [hdecomp]
    dsimp only [L_shift]
    refine HasFDerivAt.fun_sum fun d _ => ?_
    have hcomp_d : HasFDerivAt (fun y : Vec2 => S.hemiQuadShift2 i u y d)
        (coordCLM2 d - (1 / 2 : ℝ) • ∑ p : Fin 2, ∑ q : Fin 2,
          S.hemiChristoffel2 i d p q u • (x p • coordCLM2 q + x q • coordCLM2 p)) x := by
      unfold hemiQuadShift2
      refine ((coordCLM2 d).hasFDerivAt (x := x)).sub ?_
      have hsum : HasFDerivAt
          (fun y : Vec2 => ∑ p : Fin 2, ∑ q : Fin 2, S.hemiChristoffel2 i d p q u * y p * y q)
          (∑ p : Fin 2, ∑ q : Fin 2,
            S.hemiChristoffel2 i d p q u • (x p • coordCLM2 q + x q • coordCLM2 p)) x := by
        refine HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun q _ => ?_
        have hmul : HasFDerivAt (fun y : Vec2 => y p * y q)
            (x p • coordCLM2 q + x q • coordCLM2 p) x :=
          ((coordCLM2 p).hasFDerivAt (x := x)).fun_mul ((coordCLM2 q).hasFDerivAt (x := x))
        have hcm := hmul.const_mul (S.hemiChristoffel2 i d p q u)
        have hfn : (fun y : Vec2 => S.hemiChristoffel2 i d p q u * (y p * y q)) =
            fun y : Vec2 => S.hemiChristoffel2 i d p q u * y p * y q := by
          ext y; ring
        rw [hfn] at hcm
        exact hcm
      exact hsum.const_mul (1 / 2 : ℝ)
    exact hcomp_d.smul_const (basisVec2 d)
  have hshift_alg : ∀ (γ : Fin 2 → Fin 2 → Fin 2 → ℝ),
      γ 0 0 1 = γ 0 1 0 → γ 1 0 1 = γ 1 1 0 →
      ∀ (x : Vec2) (d a : Fin 2),
        (basisVec2 a d - (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ q : Fin 2,
          γ d p q * (x p * basisVec2 a q + x q * basisVec2 a p)) =
        (if d = a then (1 : ℝ) else 0) - ∑ p : Fin 2, γ d p a * x p := by
    intro γ hs0 hs1 x d a
    fin_cases d <;> fin_cases a <;>
      simp only [basisVec2, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        one_ne_zero, zero_ne_one, hs0, hs1] <;> ring
  have hshift_fderiv : ∀ u ∈ S.hemiOpen3 i, ∀ x : Vec2, ∀ a : Fin 2,
      fderiv ℝ (S.hemiQuadShift2 i u) x (basisVec2 a) =
        ∑ r : Fin 2, (J_coeff u r a x) • basisVec2 r := by
    intro u hu x a
    rw [(hshift_hd u x).fderiv]
    dsimp only [L_shift]
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ContinuousLinearMap.smulRight_apply]
    congr 1
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.sum_apply, _root_.add_apply,
      coordCLM2_apply, smul_eq_mul, J_coeff]
    exact hshift_alg (fun d' p q => S.hemiChristoffel2 i d' p q u)
      (hγ_symm u hu 0 0 1) (hγ_symm u hu 1 0 1) x d a
  have hnorm_fderiv_on : ∀ u ∈ U_cap, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm, ∀ a : Fin 2,
      fderiv ℝ (S.hemiNormalChart3 i u) x (basisVec2 a) =
        ∑ r : Fin 2, (J_coeff u r a x) •
          fderiv ℝ (S.hemiRawChart3 i u) (S.hemiQuadShift2 i u x) (basisVec2 r) := by
    intro u hu x hx a
    have hp_norm : (u, x) ∈ S.hemiNormalDom3 i := htube_sub ⟨hu, hx⟩
    have hraw_p : (u, S.hemiQuadShift2 i u x) ∈ S.hemiRawDom3 i := hp_norm.2
    have hraw_slice_diff : DifferentiableAt ℝ (S.hemiRawChart3 i u) (S.hemiQuadShift2 i u x) := by
      have hd_joint : DifferentiableAt ℝ
          (fun q : Vec3 × Vec2 => S.hemiRawChart3 i q.1 q.2) (u, S.hemiQuadShift2 i u x) :=
        ((hraw_cd.contDiffAt (hrawDom_open.mem_nhds hraw_p)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact hd_joint.comp (S.hemiQuadShift2 i u x)
        (differentiableAt_const u |>.prodMk differentiableAt_id)
    have hcomp := hraw_slice_diff.hasFDerivAt.comp x (hshift_hd u x)
    change HasFDerivAt (S.hemiNormalChart3 i u) _ x at hcomp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← (hshift_hd u x).fderiv,
        hshift_fderiv u (hU_sub_open hu) x a, map_sum]
    refine Finset.sum_congr rfl fun r _ => map_smul _ _ _
  have hnorm_fderiv_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a : Fin 2,
      fderiv ℝ (S.hemiNormalChart3 i u) 0 (basisVec2 a) = S.hemiFrame3 i a u := by
    intro u hu a
    rw [hnorm_fderiv_on u hu.1 0 (Metric.mem_ball_self hρ_pos) a, hzero_shift u]
    have hJ0 : ∀ r : Fin 2, J_coeff u r a 0 = if r = a then 1 else 0 := by
      intro r; simp [J_coeff]
    simp_rw [hJ0, hraw_fderiv_zero u ⟨hU_sub_open hu.1, hu.2⟩]
    fin_cases a <;> simp
  have hnormMetric_on : ∀ u ∈ U_cap, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm, ∀ a b : Fin 2,
      S.hemiNormalMetric2 i a b u x =
        ∑ r : Fin 2, ∑ q : Fin 2,
          J_coeff u r a x * J_coeff u q b x *
            S.hemiRawMetric2 i r q u (S.hemiQuadShift2 i u x) := by
    intro u hu x hx a b
    have hbil2 : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (c₁ c₂ : Fin 2 → ℝ) (v₁ v₂ : Fin 2 → Vec3),
        bilinForm3 M (∑ r : Fin 2, c₁ r • v₁ r) (∑ q : Fin 2, c₂ q • v₂ q) =
          ∑ r : Fin 2, ∑ q : Fin 2, c₁ r * c₂ q * bilinForm3 M (v₁ r) (v₂ q) := by
      intro M c₁ c₂ v₁ v₂
      unfold bilinForm3
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    unfold hemiNormalMetric2 hemiRawMetric2
    rw [hnorm_fderiv_on u hu x hx a, hnorm_fderiv_on u hu x hx b]
    exact hbil2 (S.sphereMetric3 (S.hemiRawChart3 i u (S.hemiQuadShift2 i u x)))
      (fun r => J_coeff u r a x) (fun q => J_coeff u q b x)
      (fun r => fderiv ℝ (S.hemiRawChart3 i u) (S.hemiQuadShift2 i u x) (basisVec2 r))
      (fun q => fderiv ℝ (S.hemiRawChart3 i u) (S.hemiQuadShift2 i u x) (basisVec2 q))
  have hnormMetric_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a b : Fin 2,
      S.hemiNormalMetric2 i a b u 0 = if a = b then 1 else 0 := by
    intro u hu a b
    unfold hemiNormalMetric2
    rw [hnorm_zero u hu, hnorm_fderiv_zero u hu a, hnorm_fderiv_zero u hu b]
    exact (S.hemiOpen3_unitSphere3_frame_props i (hU_sub_open hu.1) hu.2).2.2.1 a b
  have hpderiv_normMetric_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a b c : Fin 2,
      pderiv2 c (S.hemiNormalMetric2 i a b u) 0 = 0 := by
    intro u hu a b c
    let γ_line : ℝ → Vec2 := fun t => t • basisVec2 c
    have hγ_line_hd : HasDerivAt γ_line (basisVec2 c) 0 := by
      simpa [γ_line, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 c)
    let G_sum : Vec2 → ℝ := fun x =>
      ∑ r : Fin 2, ∑ q : Fin 2,
        J_coeff u r a x * J_coeff u q b x *
          S.hemiRawMetric2 i r q u (S.hemiQuadShift2 i u x)
    have hG_ev : S.hemiNormalMetric2 i a b u =ᶠ[nhds (0 : Vec2)] G_sum :=
      Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))
        fun x hx => hnormMetric_on u hu.1 x hx a b
    have hJ0 : ∀ r s : Fin 2, J_coeff u r s 0 = if r = s then 1 else 0 := by
      intro r s; simp [J_coeff]
    have hJ_diff : ∀ r s : Fin 2, DifferentiableAt ℝ (J_coeff u r s) 0 := fun r s =>
      differentiableAt_const _ |>.sub
        (DifferentiableAt.fun_sum fun p _ =>
          (differentiableAt_const _).mul (coordCLM2 p).differentiableAt)
    have hM_comp_diff : ∀ r q : Fin 2,
        DifferentiableAt ℝ (fun x : Vec2 => S.hemiRawMetric2 i r q u (S.hemiQuadShift2 i u x)) 0 := by
      intro r q
      have hM_diff : DifferentiableAt ℝ (S.hemiRawMetric2 i r q u) (S.hemiQuadShift2 i u 0) := by
        rw [hzero_shift u]
        have hd_joint : DifferentiableAt ℝ
            (fun p : Vec3 × Vec2 => S.hemiRawMetric2 i r q p.1 p.2) (u, 0) :=
          (((hrawMetric_cd r q).contDiffAt
            (hrawDom_open.mem_nhds (hzero_rawDom u (hU_sub_open hu.1)))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact hd_joint.comp (0 : Vec2) (differentiableAt_const u |>.prodMk differentiableAt_id)
      exact hM_diff.comp (0 : Vec2) (hshift_hd u 0).differentiableAt
    have hG_diff : DifferentiableAt ℝ G_sum 0 :=
      DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun q _ =>
        ((hJ_diff r a).mul (hJ_diff q b)).mul (hM_comp_diff r q)
    have hJ_1d : ∀ r s : Fin 2,
        HasDerivAt (fun t : ℝ => J_coeff u r s (γ_line t))
          (-S.hemiChristoffel2 i r c s u) 0 := by
      intro r s
      have hfn : (fun t : ℝ => J_coeff u r s (γ_line t)) =
          fun t : ℝ => (if r = s then (1 : ℝ) else 0) - S.hemiChristoffel2 i r c s u * t := by
        ext t
        fin_cases c <;> simp [J_coeff, γ_line, basisVec2, Fin.sum_univ_two]
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (S.hemiChristoffel2 i r c s u)).const_sub
        (if r = s then (1 : ℝ) else 0)
    have hM_1d : ∀ r q : Fin 2,
        HasDerivAt (fun t : ℝ => S.hemiRawMetric2 i r q u (S.hemiQuadShift2 i u (γ_line t)))
          (pderiv2 c (S.hemiRawMetric2 i r q u) 0) 0 := by
      intro r q
      have hM_diff : DifferentiableAt ℝ (S.hemiRawMetric2 i r q u) 0 := by
        have hd_joint : DifferentiableAt ℝ
            (fun p : Vec3 × Vec2 => S.hemiRawMetric2 i r q p.1 p.2) (u, 0) :=
          (((hrawMetric_cd r q).contDiffAt
            (hrawDom_open.mem_nhds (hzero_rawDom u (hU_sub_open hu.1)))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact hd_joint.comp (0 : Vec2) (differentiableAt_const u |>.prodMk differentiableAt_id)
      have hγ0 : γ_line 0 = 0 := by simp [γ_line]
      have hsh_1d : HasDerivAt (fun t : ℝ => S.hemiQuadShift2 i u (γ_line t)) (basisVec2 c) 0 := by
        have hsh_at := hshift_hd u (γ_line 0)
        have h1 := HasFDerivAt.comp_hasDerivAt (f := γ_line) 0 hsh_at hγ_line_hd
        change HasDerivAt (fun t : ℝ => S.hemiQuadShift2 i u (γ_line t)) _ 0 at h1
        rw [hγ0] at h1
        have hv : L_shift u 0 (basisVec2 c) = basisVec2 c := by
          rw [← (hshift_hd u 0).fderiv, hshift_fderiv u (hU_sub_open hu.1) 0 c]
          simp_rw [hJ0]
          fin_cases c <;> simp
        rwa [hv] at h1
      have h0 : S.hemiQuadShift2 i u (γ_line 0) = 0 := by simp [γ_line, hzero_shift u]
      have hM_at : HasFDerivAt (S.hemiRawMetric2 i r q u)
          (fderiv ℝ (S.hemiRawMetric2 i r q u) 0) (S.hemiQuadShift2 i u (γ_line 0)) := by
        rw [h0]; exact hM_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => S.hemiQuadShift2 i u (γ_line t)) 0 hM_at hsh_1d
    have hG_1d : HasDerivAt (fun t : ℝ => G_sum (γ_line t))
        (∑ r : Fin 2, ∑ q : Fin 2,
          ((( -S.hemiChristoffel2 i r c a u * J_coeff u q b 0 +
              J_coeff u r a 0 * -S.hemiChristoffel2 i q c b u) *
             S.hemiRawMetric2 i r q u 0) +
           (J_coeff u r a 0 * J_coeff u q b 0) *
             pderiv2 c (S.hemiRawMetric2 i r q u) 0)) 0 := by
      dsimp only [G_sum]
      refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun q _ => ?_
      have hγ0 : γ_line 0 = 0 := by simp [γ_line]
      have hprod := ((hJ_1d r a).fun_mul (hJ_1d q b)).fun_mul (hM_1d r q)
      rw [hγ0, hzero_shift u] at hprod
      exact hprod
    have hG_from_fderiv : HasDerivAt (fun t : ℝ => G_sum (γ_line t))
        (fderiv ℝ G_sum 0 (basisVec2 c)) 0 := by
      have hγ0 : γ_line 0 = 0 := by simp [γ_line]
      have hG_at : HasFDerivAt G_sum (fderiv ℝ G_sum 0) (γ_line 0) := by
        rw [hγ0]; exact hG_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := γ_line) 0 hG_at hγ_line_hd
    have hnormM_1d : HasDerivAt (fun t : ℝ => S.hemiNormalMetric2 i a b u (γ_line t))
        (fderiv ℝ G_sum 0 (basisVec2 c)) 0 := by
      refine hG_from_fderiv.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (show Metric.ball (0 : Vec2) ρ_norm ∈ nhds (γ_line 0) by
          simpa [γ_line] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))] with t ht
      exact hnormMetric_on u hu.1 (γ_line t) ht a b
    have hnormM_diff : DifferentiableAt ℝ (S.hemiNormalMetric2 i a b u) 0 :=
      hG_diff.congr_of_eventuallyEq hG_ev
    have hnormM_from_fderiv : HasDerivAt (fun t : ℝ => S.hemiNormalMetric2 i a b u (γ_line t))
        (pderiv2 c (S.hemiNormalMetric2 i a b u) 0) 0 := by
      have hγ0 : γ_line 0 = 0 := by simp [γ_line]
      have h_at : HasFDerivAt (S.hemiNormalMetric2 i a b u)
          (fderiv ℝ (S.hemiNormalMetric2 i a b u) 0) (γ_line 0) := by
        rw [hγ0]; exact hnormM_diff.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := γ_line) 0 h_at hγ_line_hd
    rw [hnormM_from_fderiv.unique (hnormM_1d.congr_deriv (hG_from_fderiv.unique hG_1d))]
    simp only [hJ0, hrawMetric_zero u ⟨hU_sub_open hu.1, hu.2⟩]
    have hsum_alg : ∀ (γ : Fin 2 → Fin 2 → Fin 2 → ℝ) (g : Fin 2 → Fin 2 → ℝ),
        (∑ r : Fin 2, ∑ q : Fin 2,
          (((-γ r c a * (if q = b then (1 : ℝ) else 0) +
              (if r = a then (1 : ℝ) else 0) * -γ q c b) *
             (if r = q then (1 : ℝ) else 0)) +
           ((if r = a then (1 : ℝ) else 0) * (if q = b then (1 : ℝ) else 0)) * g r q)) =
        -γ b c a - γ a c b + g a b := by
      intro γ g
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
          one_ne_zero, zero_ne_one] <;> ring
    rw [hsum_alg (fun d p q => S.hemiChristoffel2 i d p q u)
      (fun r q => pderiv2 c (S.hemiRawMetric2 i r q u) 0)]
    unfold hemiChristoffel2
    rw [hpderiv_rawMetric_symm_open u (hU_sub_open hu.1) a c b,
        hpderiv_rawMetric_symm_open u (hU_sub_open hu.1) c b a,
        hpderiv_rawMetric_symm_open u (hU_sub_open hu.1) b a c]
    linarith
  have hnorm_sph : ∀ u ∈ U_cap, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm,
      S.hemiNormalChart3 i u x ∈ unitSphere3 := by
    intro u hu x hx
    have hmem : (u, x) ∈ S.hemiNormalDom3 i := htube_sub ⟨hu, hx⟩
    unfold hemiNormalChart3
    exact hraw_sph (u, S.hemiQuadShift2 i u x) hmem.2
  let Ω_tube : Set (Vec3 × Vec2) := U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm
  have hΩ_tube_open : IsOpen Ω_tube := hUcap_open.prod Metric.isOpen_ball
  have hnorm_fderiv_joint : ∀ p ∈ Ω_tube, ∀ a : Fin 2,
      fderiv ℝ (S.hemiNormalChart3 i p.1) p.2 (basisVec2 a) =
        fderiv ℝ (fun q : Vec3 × Vec2 => S.hemiNormalChart3 i q.1 q.2) p
          ((0 : Vec3), basisVec2 a) := by
    intro p hp a
    have hd_joint : DifferentiableAt ℝ (fun q : Vec3 × Vec2 => S.hemiNormalChart3 i q.1 q.2) p :=
      ((hnorm_tube_cd.contDiffAt (hΩ_tube_open.mem_nhds hp)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun x : Vec2 => (p.1, x))
        (ContinuousLinearMap.inr ℝ Vec3 Vec2) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hd_joint.hasFDerivAt.comp p.2 hin
    change HasFDerivAt (S.hemiNormalChart3 i p.1) _ p.2 at hcomp
    rw [hcomp.fderiv]; rfl
  have hnormMetric_cd : ∀ a b : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => S.hemiNormalMetric2 i a b p.1 p.2) Ω_tube := by
    intro a b
    let F_norm : Vec3 × Vec2 → Vec3 := fun p => S.hemiNormalChart3 i p.1 p.2
    let dF : Fin 2 → Vec3 × Vec2 → Vec3 := fun c p =>
      fderiv ℝ F_norm p ((0 : Vec3), basisVec2 c)
    have hdF_cd : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (dF c) Ω_tube := fun c =>
      (hnorm_tube_cd.fderiv_of_isOpen hΩ_tube_open (by simp)).clm_apply contDiffOn_const
    have hmaps_sh : MapsTo F_norm Ω_tube S.sphereShell3 :=
      fun p hp => S.unitSphere3_sub_sphereShell3 (hnorm_sph p.1 hp.1 p.2 hp.2)
    have h_proxy_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 =>
          bilinForm3 (S.sphereMetric3 (F_norm p)) (dF a p) (dF b p)) Ω_tube := by
      unfold bilinForm3
      exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((((coordCLM3 k).contDiff.comp_contDiffOn (hdF_cd a)).mul
          ((S.contDiffOn_sphereMetric3 k l).comp hnorm_tube_cd hmaps_sh)).mul
          ((coordCLM3 l).contDiff.comp_contDiffOn (hdF_cd b)))
    refine h_proxy_cd.congr fun p hp => ?_
    dsimp only [hemiNormalMetric2, F_norm, dF]
    rw [hnorm_fderiv_joint p hp a, hnorm_fderiv_joint p hp b]
  exact ⟨U_cap, ρ_norm, hρ_pos, hUcap_open, hcap_sub_U, hU_sub_open,
    hnorm_tube_cd, hnorm_sph, hnormMetric_cd,
    hnorm_zero, hnorm_fderiv_zero, hnormMetric_zero, hpderiv_normMetric_zero⟩

/-! ### 3. Exact NHEK normal-coordinate horizon jet identities -/

/-- Pullback 1-form component `Z♭_b(u, x) = g_S(Z_S(w(u, x)), ∂_b w(u, x))` in hemisphere
`g_S`-normal coordinates `w(u, x) = S.hemiNormalChart3 i u x`. -/
def hemiNormalZ2 (S : RotatingDegenerateVacuumExterior4) (i b : Fin 2)
    (u : Vec3) (x : Vec2) : ℝ :=
  bilinForm3 (S.sphereMetric3 (S.hemiNormalChart3 i u x))
    (S.sphereGen3 (S.hemiNormalChart3 i u x))
    (fderiv ℝ (S.hemiNormalChart3 i u) x (basisVec2 b))

lemma eqOn_open_inter_unitSphere3_of_regSphere3 (S : RotatingDegenerateVacuumExterior4)
    {U : Set Vec3} (hU : IsOpen U) {F₁ F₂ : Vec3 → ℝ}
    (h₁ : ContinuousOn F₁ (U ∩ unitSphere3))
    (h₂ : ContinuousOn F₂ (U ∩ unitSphere3))
    (hreg : ∀ u ∈ U ∩ S.regSphere3, F₁ u = F₂ u) :
    ∀ u ∈ U ∩ unitSphere3, F₁ u = F₂ u := by
  intro u₀ hu₀
  have hcl : u₀ ∈ closure (U ∩ S.regSphere3) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hVU : V ∩ U ∈ nhds u₀ := Filter.inter_mem hV (hU.mem_nhds hu₀.1)
    obtain ⟨y, hyVU, hy_reg⟩ :=
      mem_closure_iff_nhds.mp (S.unitSphere3_sub_closure_regSphere3 hu₀.2) (V ∩ U) hVU
    exact ⟨y, hyVU.1, hyVU.2, hy_reg⟩
  obtain ⟨u_n, hu_n_mem, hu_n_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hu_n_sub : ∀ n : ℕ, u_n n ∈ U ∩ unitSphere3 :=
    fun n => ⟨(hu_n_mem n).1, (hu_n_mem n).2.1⟩
  have hlim_within : Tendsto u_n atTop (nhdsWithin u₀ (U ∩ unitSphere3)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_n_lim, Filter.Eventually.of_forall hu_n_sub⟩
  have hF₁_lim : Tendsto (F₁ ∘ u_n) atTop (nhds (F₁ u₀)) :=
    (h₁.continuousWithinAt hu₀).tendsto.comp hlim_within
  have hF₂_lim : Tendsto (F₂ ∘ u_n) atTop (nhds (F₂ u₀)) :=
    (h₂.continuousWithinAt hu₀).tendsto.comp hlim_within
  have heq_seq : F₁ ∘ u_n = F₂ ∘ u_n :=
    funext fun n => hreg (u_n n) (hu_n_mem n)
  rw [heq_seq] at hF₁_lim
  exact tendsto_nhds_unique hF₁_lim hF₂_lim

lemma fderiv_sphereChart2_orth_self {W : Vec2 → Vec3} {r : ℝ}
    (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball 0 r))
    (hW_sph : ∀ x ∈ Metric.ball 0 r, W x ∈ unitSphere3)
    {x : Vec2} (hx : x ∈ Metric.ball 0 r) (a : Fin 2) :
    (∑ k : Fin 3, W x k * fderiv ℝ W x (basisVec2 a) k) = 0 := by
  have hW_d : DifferentiableAt ℝ W x :=
    ((hW_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  let γ : ℝ → Vec2 := fun t => x + t • basisVec2 a
  have hγ_hd : HasDerivAt γ (basisVec2 a) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => x) 0 0 := hasDerivAt_const (0 : ℝ) x
    have h2 : HasDerivAt (fun t : ℝ => t • basisVec2 a) (basisVec2 a) 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 a)
    simpa only [zero_add] using h1.fun_add h2
  have hγ0 : γ 0 = x := by simp [γ]
  have hWk_hd : ∀ k : Fin 3,
      HasDerivAt (fun t : ℝ => W (γ t) k) (fderiv ℝ W x (basisVec2 a) k) 0 := by
    intro k
    have hat : HasFDerivAt (fun y : Vec2 => W y k)
        ((coordCLM3 k).comp (fderiv ℝ W x)) (γ 0) := by
      rw [hγ0]
      exact (coordCLM3 k).hasFDerivAt.comp x hW_d.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := γ) 0 hat hγ_hd
  have hsq_hd : HasDerivAt (fun t : ℝ => euclidNormSq3 (W (γ t)))
      (∑ k : Fin 3, 2 * W x k * fderiv ℝ W x (basisVec2 a) k) 0 := by
    unfold euclidNormSq3
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hm := (hWk_hd k).fun_mul (hWk_hd k)
    rw [hγ0] at hm
    have hfn : (fun t : ℝ => W (γ t) k * W (γ t) k) = fun t : ℝ => (W (γ t) k) ^ 2 := by
      ext t; ring
    rw [hfn] at hm
    refine hm.congr_deriv ?_
    ring
  have hev_const : (fun t : ℝ => euclidNormSq3 (W (γ t))) =ᶠ[nhds (0 : ℝ)] fun _ => (1 : ℝ) := by
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hpre : γ ⁻¹' Metric.ball 0 r ∈ nhds (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact Metric.isOpen_ball.mem_nhds hx)
    filter_upwards [hpre] with t ht
    exact hW_sph (γ t) ht
  have h0 : (∑ k : Fin 3, 2 * W x k * fderiv ℝ W x (basisVec2 a) k) = 0 :=
    hsq_hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_const)
  have hfac : (∑ k : Fin 3, 2 * W x k * fderiv ℝ W x (basisVec2 a) k) =
      2 * (∑ k : Fin 3, W x k * fderiv ℝ W x (basisVec2 a) k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

lemma hasDerivAt_comp_vec4_from_vec2 {f : Vec4 → ℝ} {E : Vec2 → Vec4} {x : Vec2}
    (hf : DifferentiableAt ℝ f (E x))
    (hE : DifferentiableAt ℝ E x) (a : Fin 2) :
    pderiv2 a (fun y => f (E y)) x =
      ∑ ν : Fin 4, pderiv4 ν f (E x) * pderiv2 a (fun y => E y ν) x := by
  unfold pderiv2
  have hcomp : HasFDerivAt (fun y => f (E y)) ((fderiv ℝ f (E x)).comp (fderiv ℝ E x)) x :=
    hf.hasFDerivAt.comp x hE.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_sum_pderiv4 f (E x) (fderiv ℝ E x (basisVec2 a))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hc : HasFDerivAt (fun y => E y ν) ((coordCLM4 ν).comp (fderiv ℝ E x)) x :=
    (coordCLM4 ν).hasFDerivAt.comp x hE.hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ E x (basisVec2 a) ν * pderiv4 ν f (E x) =
    pderiv4 ν f (E x) * fderiv ℝ E x (basisVec2 a) ν
  ring

private lemma killing_pullback2_tensor_alg
    (g0 : Fin 4 → Fin 4 → ℝ) (hsym : ∀ μ ν : Fin 4, g0 μ ν = g0 ν μ)
    (Γ0 : Fin 4 → Fin 4 → Fin 4 → ℝ) (hΓ : ∀ τ ρ μ : Fin 4, Γ0 τ ρ μ = Γ0 τ μ ρ)
    (zc : Fin 2 → ℝ)
    (dE : Fin 2 → Fin 4 → ℝ)
    (ddE : Fin 2 → Fin 2 → Fin 4 → ℝ) (hdd : ∀ d₁ d₂ : Fin 2, ∀ μ : Fin 4, ddE d₁ d₂ μ = ddE d₂ d₁ μ)
    (covZ : Fin 4 → ℝ)
    (hcov : ∀ τ : Fin 4, covZ τ = ∑ c : Fin 2, zc c * ∑ ν : Fin 4, g0 τ ν * dE c ν)
    (dZ : Fin 4 → Fin 4 → ℝ)
    (hkill : ∀ ρ μ : Fin 4, dZ ρ μ + dZ μ ρ = 2 * ∑ τ : Fin 4, Γ0 τ ρ μ * covZ τ)
    (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hdg : ∀ ρ μ ν : Fin 4, dg ρ μ ν = ∑ τ : Fin 4, (Γ0 τ ρ μ * g0 τ ν + Γ0 τ ρ ν * g0 μ τ))
    (a b : Fin 2) :
    (∑ μ : Fin 4, ((∑ ρ : Fin 4, dZ ρ μ * dE a ρ) * dE b μ + covZ μ * ddE a b μ)) +
    (∑ μ : Fin 4, ((∑ ρ : Fin 4, dZ ρ μ * dE b ρ) * dE a μ + covZ μ * ddE b a μ)) =
    ∑ c : Fin 2, zc c *
      ((∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE a c μ * g0 μ ν + dE c μ * (∑ ρ : Fin 4, dg ρ μ ν * dE a ρ)) * dE b ν +
           (dE c μ * g0 μ ν) * ddE a b ν)) +
       (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE b c μ * g0 μ ν + dE c μ * (∑ ρ : Fin 4, dg ρ μ ν * dE b ρ)) * dE a ν +
           (dE c μ * g0 μ ν) * ddE b a ν)) -
       (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE c a μ * g0 μ ν + dE a μ * (∑ ρ : Fin 4, dg ρ μ ν * dE c ρ)) * dE b ν +
           (dE a μ * g0 μ ν) * ddE c b ν))) := by
  have hlhs1 :
      (∑ μ : Fin 4, (∑ ρ : Fin 4, dZ ρ μ * dE a ρ) * dE b μ) +
      (∑ μ : Fin 4, (∑ ρ : Fin 4, dZ ρ μ * dE b ρ) * dE a μ) =
      ∑ ρ : Fin 4, ∑ μ : Fin 4, (2 * ∑ τ : Fin 4, Γ0 τ ρ μ * covZ τ) * dE a ρ * dE b μ := by
    have hA : (∑ μ : Fin 4, (∑ ρ : Fin 4, dZ ρ μ * dE a ρ) * dE b μ) =
        ∑ ρ : Fin 4, ∑ μ : Fin 4, dZ ρ μ * dE a ρ * dE b μ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hB : (∑ μ : Fin 4, (∑ ρ : Fin 4, dZ ρ μ * dE b ρ) * dE a μ) =
        ∑ ρ : Fin 4, ∑ μ : Fin 4, dZ μ ρ * dE a ρ * dE b μ := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => by ring
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hkill ρ μ]; ring
  have hlhs2 :
      (∑ μ : Fin 4, covZ μ * ddE a b μ) + (∑ μ : Fin 4, covZ μ * ddE b a μ) =
      ∑ μ : Fin 4, 2 * covZ μ * ddE a b μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by rw [hdd b a μ]; ring
  have hlhs :
      (∑ μ : Fin 4, ((∑ ρ : Fin 4, dZ ρ μ * dE a ρ) * dE b μ + covZ μ * ddE a b μ)) +
      (∑ μ : Fin 4, ((∑ ρ : Fin 4, dZ ρ μ * dE b ρ) * dE a μ + covZ μ * ddE b a μ)) =
      (∑ ρ : Fin 4, ∑ μ : Fin 4, (2 * ∑ τ : Fin 4, Γ0 τ ρ μ * covZ τ) * dE a ρ * dE b μ) +
      (∑ μ : Fin 4, 2 * covZ μ * ddE a b μ) := by
    simp only [Finset.sum_add_distrib]
    linarith [hlhs1, hlhs2]
  rw [hlhs]
  have hrhs_c : ∀ c : Fin 2,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE a c μ * g0 μ ν + dE c μ * (∑ ρ : Fin 4, dg ρ μ ν * dE a ρ)) * dE b ν +
           (dE c μ * g0 μ ν) * ddE a b ν)) +
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE b c μ * g0 μ ν + dE c μ * (∑ ρ : Fin 4, dg ρ μ ν * dE b ρ)) * dE a ν +
           (dE c μ * g0 μ ν) * ddE b a ν)) -
      (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE c a μ * g0 μ ν + dE a μ * (∑ ρ : Fin 4, dg ρ μ ν * dE c ρ)) * dE b ν +
           (dE a μ * g0 μ ν) * ddE c b ν)) =
      (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
        2 * Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, 2 * (g0 μ ν * dE c ν) * ddE a b μ) := by
    intro c
    simp_rw [hdg]
    have hsplit : ∀ d₁ d₂ d₃ : Fin 2,
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          ((ddE d₁ d₂ μ * g0 μ ν + dE d₂ μ *
              (∑ ρ : Fin 4, (∑ τ : Fin 4, (Γ0 τ ρ μ * g0 τ ν + Γ0 τ ρ ν * g0 μ τ)) * dE d₁ ρ)) * dE d₃ ν +
           (dE d₂ μ * g0 μ ν) * ddE d₁ d₃ ν)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ddE d₁ d₂ μ * g0 μ ν * dE d₃ ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE d₂ μ * g0 μ ν * ddE d₁ d₃ ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ μ * g0 τ ν * dE d₂ μ * dE d₁ ρ * dE d₃ ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ ν * g0 μ τ * dE d₂ μ * dE d₁ ρ * dE d₃ ν) := by
      intro d₁ d₂ d₃
      have h1 : ∀ μ ν : Fin 4,
          (ddE d₁ d₂ μ * g0 μ ν + dE d₂ μ *
              (∑ ρ : Fin 4, (∑ τ : Fin 4, (Γ0 τ ρ μ * g0 τ ν + Γ0 τ ρ ν * g0 μ τ)) * dE d₁ ρ)) * dE d₃ ν +
           (dE d₂ μ * g0 μ ν) * ddE d₁ d₃ ν =
          (ddE d₁ d₂ μ * g0 μ ν * dE d₃ ν) + (dE d₂ μ * g0 μ ν * ddE d₁ d₃ ν) +
          (∑ ρ : Fin 4, ∑ τ : Fin 4, Γ0 τ ρ μ * g0 τ ν * dE d₂ μ * dE d₁ ρ * dE d₃ ν) +
          (∑ ρ : Fin 4, ∑ τ : Fin 4, Γ0 τ ρ ν * g0 μ τ * dE d₂ μ * dE d₁ ρ * dE d₃ ν) := by
        intro μ ν
        have hinner :
            dE d₂ μ * (∑ ρ : Fin 4, (∑ τ : Fin 4, (Γ0 τ ρ μ * g0 τ ν + Γ0 τ ρ ν * g0 μ τ)) * dE d₁ ρ) * dE d₃ ν =
            (∑ ρ : Fin 4, ∑ τ : Fin 4, Γ0 τ ρ μ * g0 τ ν * dE d₂ μ * dE d₁ ρ * dE d₃ ν) +
            (∑ ρ : Fin 4, ∑ τ : Fin 4, Γ0 τ ρ ν * g0 μ τ * dE d₂ μ * dE d₁ ρ * dE d₃ ν) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ => by ring
        linarith
      simp_rw [h1, Finset.sum_add_distrib]
    rw [hsplit a c b, hsplit b c a, hsplit c a b]
    have hdd1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ddE c a μ * g0 μ ν * dE b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ddE a c μ * g0 μ ν * dE b ν) :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hdd c a μ]
    have hdd2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE a μ * g0 μ ν * ddE c b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ddE b c μ * g0 μ ν * dE a ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        rw [hdd c b μ, hsym ν μ]; ring
    have hdd3 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE c μ * g0 μ ν * ddE b a ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE c μ * g0 μ ν * ddE a b ν) :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hdd b a ν]
    have hdd4 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE c μ * g0 μ ν * ddE a b ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, dE c μ * g0 μ ν * ddE a b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, 2 * (g0 μ ν * dE c ν) * ddE a b μ) := by
      conv_lhs => arg 1; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by rw [hsym ν μ]; ring
    -- Four Christoffel quadruple-sum relabelings
    have hΓ1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ μ * g0 τ ν * dE a μ * dE c ρ * dE b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ μ * g0 τ ν * dE c μ * dE a ρ * dE b ν) := by
      conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext ρ; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => by
          rw [hΓ τ μ ρ]; ring
    have hΓ2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ ν * g0 μ τ * dE a μ * dE c ρ * dE b ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ μ * g0 τ ν * dE c μ * dE b ρ * dE a ν) := by
      conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ν' _ =>
        Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun τ _ => by
          rw [hΓ τ μ' ρ', hsym ν' τ]; ring
    have hΓ3 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ ν * g0 μ τ * dE c μ * dE a ρ * dE b ν) =
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) := by
      conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => by
        rw [hsym ν τ]; ring
    have hΓ4 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ τ : Fin 4,
          Γ0 τ ρ ν * g0 μ τ * dE c μ * dE b ρ * dE a ν) =
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun ν' _ => by
        rw [hΓ τ' μ' ρ', hsym ν' τ']; ring
    have hΓ5 :
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) +
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) =
        (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          2 * Γ0 τ ρ μ * (g0 τ ν * dE c ν) * dE a ρ * dE b μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    linarith [hdd1, hdd2, hdd3, hdd4, hΓ1, hΓ2, hΓ3, hΓ4, hΓ5]
  simp_rw [hrhs_c, hcov]
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Fin.sum_univ_two, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun ν _ => by ring)
      (Finset.sum_congr rfl fun ν _ => by ring)
  · simp only [Fin.sum_univ_two, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun ν _ => by ring)
      (Finset.sum_congr rfl fun ν _ => by ring)

lemma pullback2_killing_antisymm_at_zero (S : RotatingDegenerateVacuumExterior4)
    {W : Vec2 → Vec3} {r : ℝ} (hr : 0 < r)
    (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball 0 r))
    (hW_sph : ∀ x ∈ Metric.ball 0 r, W x ∈ unitSphere3)
    (hdG0 : ∀ a b c : Fin 2,
      pderiv2 c
        (fun x => bilinForm3 (S.sphereMetric3 (W x))
          (fderiv ℝ W x (basisVec2 a)) (fderiv ℝ W x (basisVec2 b))) 0 = 0)
    (hZ0_span :
      S.sphereGen3 (W 0) =
        (bilinForm3 (S.sphereMetric3 (W 0)) (S.sphereGen3 (W 0)) (fderiv ℝ W 0 (basisVec2 0))) •
          fderiv ℝ W 0 (basisVec2 0) +
        (bilinForm3 (S.sphereMetric3 (W 0)) (S.sphereGen3 (W 0)) (fderiv ℝ W 0 (basisVec2 1))) •
          fderiv ℝ W 0 (basisVec2 1)) :
    ∀ a b : Fin 2,
      pderiv2 a
        (fun x => bilinForm3 (S.sphereMetric3 (W x))
          (S.sphereGen3 (W x)) (fderiv ℝ W x (basisVec2 b))) 0 +
      pderiv2 b
        (fun x => bilinForm3 (S.sphereMetric3 (W x))
          (S.sphereGen3 (W x)) (fderiv ℝ W x (basisVec2 a))) 0 = 0 := by
  let B_r : Set Vec2 := Metric.ball 0 r
  have h0_Br : (0 : Vec2) ∈ B_r := Metric.mem_ball_self hr
  let E : Vec2 → Vec4 := fun x => S.horizonEmbed4 (W x)
  have hW_maps_sh : MapsTo W B_r S.sphereShell3 :=
    fun x hx => S.unitSphere3_sub_sphereShell3 (hW_sph x hx)
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞) E B_r :=
    S.contDiffOn_horizonEmbed4.comp hW_cd hW_maps_sh
  have hE0_d : DifferentiableAt ℝ E 0 :=
    ((hE_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_Br)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hEμ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => E x μ) B_r :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hE_cd
  have hE0_col : E 0 ∈ stationaryCylinder4 S.W_col :=
    S.horizonEmbed4_maps_collar (hW_maps_sh h0_Br)
  have hE0_Ω : E 0 ∈ stationaryCylinder4 S.Ω₃ := S.W_col_sub hE0_col
  have hg_lor : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.W_col) :=
    { open_domain := isOpen_stationaryCylinder4 S.W_col_open
      smooth := fun μ ν => (S.vacuum.smooth μ ν).mono fun _ hz => S.W_col_sub hz
      lorentzian := fun z hz => S.vacuum.lorentzian z (S.W_col_sub hz) }
  have hgs0 : (S.g (E 0)).IsSymm := (hg_lor.lorentzian (E 0) hE0_col).symm
  have hsym0 : ∀ μ ν : Fin 4, S.g (E 0) μ ν = S.g (E 0) ν μ := fun μ ν => by
    have := congr_fun (congr_fun hgs0 ν) μ
    simpa [Matrix.transpose_apply] using this
  let Z2 : Fin 2 → Vec2 → ℝ := fun b x =>
    bilinForm3 (S.sphereMetric3 (W x)) (S.sphereGen3 (W x)) (fderiv ℝ W x (basisVec2 b))
  let G2 : Fin 2 → Fin 2 → Vec2 → ℝ := fun c b x =>
    bilinForm3 (S.sphereMetric3 (W x)) (fderiv ℝ W x (basisVec2 c)) (fderiv ℝ W x (basisVec2 b))
  let z_c : Fin 2 → ℝ := fun c => Z2 c 0
  have htang_E : ∀ x ∈ B_r, ∀ b : Fin 2,
      S.tangEmbedVec4 (W x) (fderiv ℝ W x (basisVec2 b)) =
        fun μ => pderiv2 b (fun y => E y μ) x := by
    intro x hx b
    have horth := fderiv_sphereChart2_orth_self hW_cd hW_sph hx b
    unfold tangEmbedVec4
    rw [tangProj3_eq_self_of_orth horth]
    have hW_d : DifferentiableAt ℝ W x :=
      ((hW_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 (W x) :=
      ((S.contDiffOn_horizonEmbed4.contDiffAt
        (S.isOpen_sphereShell3.mem_nhds (hW_maps_sh hx))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hE_hd : HasFDerivAt E ((fderiv ℝ S.horizonEmbed4 (W x)).comp (fderiv ℝ W x)) x :=
      hemb_d.hasFDerivAt.comp x hW_d.hasFDerivAt
    ext μ
    have hc : HasFDerivAt (fun y => E y μ)
        ((coordCLM4 μ).comp ((fderiv ℝ S.horizonEmbed4 (W x)).comp (fderiv ℝ W x))) x :=
      (coordCLM4 μ).hasFDerivAt.comp x hE_hd
    unfold pderiv2
    rw [hc.fderiv]; rfl
  have hZ2_eq : ∀ b : Fin 2,
      Z2 b =ᶠ[nhds (0 : Vec2)]
        fun x => ∑ μ : Fin 4,
          covectorLower4 S.g S.Z_col (E x) μ * pderiv2 b (fun y => E y μ) x := by
    intro b
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_Br] with x hx
    dsimp only [Z2]
    rw [S.bilinForm3_sphereMetric3]
    have hZ_orth := S.sphereGen3_tangent_unitSphere3 (hW_sph x hx)
    rw [hZ_orth, zero_mul, zero_add, htang_E x hx b]
    have hZ_emb : S.tangEmbedVec4 (W x) (S.sphereGen3 (W x)) = S.Z_col (E x) := by
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth hZ_orth, ← S.Z_col_horizonEmbed4 (hW_maps_sh hx)]
    rw [hZ_emb]
    have hgs_x : (S.g (E x)).IsSymm :=
      (S.vacuum.lorentzian (E x)
        (S.W_col_sub (S.horizonEmbed4_maps_collar (hW_maps_sh hx)))).symm
    have hsym_x : ∀ μ ν : Fin 4, S.g (E x) μ ν = S.g (E x) ν μ := fun μ ν => by
      have := congr_fun (congr_fun hgs_x ν) μ
      simpa [Matrix.transpose_apply] using this
    unfold bilinForm4 covectorLower4
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hsym_x ν μ]; ring
  have hG2_eq : ∀ c b : Fin 2,
      G2 c b =ᶠ[nhds (0 : Vec2)]
        fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv2 c (fun y => E y μ) x * S.g (E x) μ ν * pderiv2 b (fun y => E y ν) x := by
    intro c b
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_Br] with x hx
    dsimp only [G2]
    rw [S.bilinForm3_sphereMetric3,
        fderiv_sphereChart2_orth_self hW_cd hW_sph hx c, zero_mul, zero_add,
        htang_E x hx c, htang_E x hx b]
    rfl
  -- Expand `covectorLower4 S.g S.Z_col (E 0) τ` in terms of `z_c`
  have hZ0_vec : S.Z_col (E 0) =
      z_c 0 • (fun ν => pderiv2 0 (fun y => E y ν) 0) +
      z_c 1 • (fun ν => pderiv2 1 (fun y => E y ν) 0) := by
    dsimp only [E]
    rw [S.Z_col_horizonEmbed4 (hW_maps_sh h0_Br), hZ0_span, map_add, map_smul, map_smul]
    have h0 := htang_E 0 h0_Br 0
    have h1 := htang_E 0 h0_Br 1
    unfold tangEmbedVec4 at h0 h1
    rw [tangProj3_eq_self_of_orth (fderiv_sphereChart2_orth_self hW_cd hW_sph h0_Br 0)] at h0
    rw [tangProj3_eq_self_of_orth (fderiv_sphereChart2_orth_self hW_cd hW_sph h0_Br 1)] at h1
    rw [h0, h1]
  have hcovZ0 : ∀ τ : Fin 4,
      covectorLower4 S.g S.Z_col (E 0) τ =
        ∑ c : Fin 2, z_c c * ∑ ν : Fin 4, S.g (E 0) τ ν * pderiv2 c (fun y => E y ν) 0 := by
    intro τ
    unfold covectorLower4
    rw [hZ0_vec]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  -- Differentiability helpers at `x = 0`
  have hcovZ_d : ∀ μ : Fin 4,
      DifferentiableAt ℝ (fun z => covectorLower4 S.g S.Z_col z μ) (E 0) := by
    intro μ
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 S.g S.Z_col z μ)
        (stationaryCylinder4 S.W_col) := by
      unfold covectorLower4
      exact ContDiffOn.sum fun ν _ =>
        (hg_lor.smooth μ ν).mul (S.periodic_collar_flow.killing.smooth ν)
    exact ((hcd.contDiffAt (hg_lor.open_domain.mem_nhds hE0_col)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => S.g z μ ν) (E 0) := fun μ ν =>
    (((hg_lor.smooth μ ν).contDiffAt (hg_lor.open_domain.mem_nhds hE0_col)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpE_d : ∀ b : Fin 2, ∀ μ : Fin 4,
      DifferentiableAt ℝ (pderiv2 b (fun y => E y μ)) 0 := fun b μ =>
    (((contDiffOn_pderiv2_top b Metric.isOpen_ball (hEμ_cd μ)).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0_Br)).of_le (by simp)).differentiableAt one_ne_zero
  have hpE_comm : ∀ a b : Fin 2, ∀ μ : Fin 4,
      pderiv2 a (pderiv2 b (fun y => E y μ)) 0 =
        pderiv2 b (pderiv2 a (fun y => E y μ)) 0 := fun a b μ =>
    pderiv2_comm a b (((hEμ_cd μ).contDiffAt (Metric.isOpen_ball.mem_nhds h0_Br)).of_le (by simp))
  have hpderiv2_mul : ∀ {f₁ f₂ : Vec2 → ℝ} (hf₁ : DifferentiableAt ℝ f₁ 0)
      (hf₂ : DifferentiableAt ℝ f₂ 0) (d : Fin 2),
      pderiv2 d (fun x => f₁ x * f₂ x) 0 =
        pderiv2 d f₁ 0 * f₂ 0 + f₁ 0 * pderiv2 d f₂ 0 := by
    intro f₁ f₂ hf₁ hf₂ d
    unfold pderiv2
    rw [(hf₁.hasFDerivAt.fun_mul hf₂.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hpderiv2_sum4 : ∀ {f : Fin 4 → Vec2 → ℝ}
      (hf : ∀ μ : Fin 4, DifferentiableAt ℝ (f μ) 0) (d : Fin 2),
      pderiv2 d (fun x => ∑ μ : Fin 4, f μ x) 0 = ∑ μ : Fin 4, pderiv2 d (f μ) 0 := by
    intro f hf d
    unfold pderiv2
    rw [(HasFDerivAt.fun_sum fun μ _ => (hf μ).hasFDerivAt).fderiv, _root_.sum_apply]
  have hpZ2 : ∀ a b : Fin 2,
      pderiv2 a (Z2 b) 0 =
        ∑ μ : Fin 4,
          ((∑ ρ : Fin 4, pderiv4 ρ (fun z => covectorLower4 S.g S.Z_col z μ) (E 0) *
              pderiv2 a (fun y => E y ρ) 0) * pderiv2 b (fun y => E y μ) 0 +
           covectorLower4 S.g S.Z_col (E 0) μ * pderiv2 a (pderiv2 b (fun y => E y μ)) 0) := by
    intro a b
    have hd_ev : pderiv2 a (Z2 b) 0 =
        pderiv2 a (fun x => ∑ μ : Fin 4,
          covectorLower4 S.g S.Z_col (E x) μ * pderiv2 b (fun y => E y μ) x) 0 := by
      change fderiv ℝ (Z2 b) 0 (basisVec2 a) = fderiv ℝ _ 0 (basisVec2 a)
      rw [(hZ2_eq b).fderiv_eq]
    rw [hd_ev, hpderiv2_sum4 (f := fun μ x =>
      covectorLower4 S.g S.Z_col (E x) μ * pderiv2 b (fun y => E y μ) x)
      (fun μ => ((hcovZ_d μ).comp 0 hE0_d).mul (hpE_d b μ)) a]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hpderiv2_mul (f₁ := fun x => covectorLower4 S.g S.Z_col (E x) μ)
        (f₂ := pderiv2 b (fun y => E y μ)) ((hcovZ_d μ).comp 0 hE0_d) (hpE_d b μ) a,
        hasDerivAt_comp_vec4_from_vec2 (hcovZ_d μ) hE0_d a]
  have hpG2 : ∀ d c b : Fin 2,
      pderiv2 d (G2 c b) 0 =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((pderiv2 d (pderiv2 c (fun y => E y μ)) 0 * S.g (E 0) μ ν +
            pderiv2 c (fun y => E y μ) 0 *
              (∑ ρ : Fin 4, pderiv4 ρ (fun z => S.g z μ ν) (E 0) *
                pderiv2 d (fun y => E y ρ) 0)) * pderiv2 b (fun y => E y ν) 0 +
           (pderiv2 c (fun y => E y μ) 0 * S.g (E 0) μ ν) *
             pderiv2 d (pderiv2 b (fun y => E y ν)) 0) := by
    intro d c b
    have hd_ev : pderiv2 d (G2 c b) 0 =
        pderiv2 d (fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv2 c (fun y => E y μ) x * S.g (E x) μ ν * pderiv2 b (fun y => E y ν) x) 0 := by
      change fderiv ℝ (G2 c b) 0 (basisVec2 d) = fderiv ℝ _ 0 (basisVec2 d)
      rw [(hG2_eq c b).fderiv_eq]
    rw [hd_ev, hpderiv2_sum4 (f := fun μ x => ∑ ν : Fin 4,
      pderiv2 c (fun y => E y μ) x * S.g (E x) μ ν * pderiv2 b (fun y => E y ν) x)
      (fun μ => DifferentiableAt.fun_sum fun ν _ =>
        ((hpE_d c μ).mul ((hg_d μ ν).comp 0 hE0_d)).mul (hpE_d b ν)) d]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hpderiv2_sum4 (f := fun ν x =>
      pderiv2 c (fun y => E y μ) x * S.g (E x) μ ν * pderiv2 b (fun y => E y ν) x)
      (fun ν => ((hpE_d c μ).mul ((hg_d μ ν).comp 0 hE0_d)).mul (hpE_d b ν)) d]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hpderiv2_mul (f₁ := fun x => pderiv2 c (fun y => E y μ) x * S.g (E x) μ ν)
        (f₂ := pderiv2 b (fun y => E y ν))
        ((hpE_d c μ).mul ((hg_d μ ν).comp 0 hE0_d)) (hpE_d b ν) d,
        hpderiv2_mul (f₁ := pderiv2 c (fun y => E y μ)) (f₂ := fun x => S.g (E x) μ ν)
        (hpE_d c μ) ((hg_d μ ν).comp 0 hE0_d) d,
        hasDerivAt_comp_vec4_from_vec2 (hg_d μ ν) hE0_d d]
  -- Killing covector symmetrized partial derivative at `E 0`
  have hkill_sym : ∀ ρ μ : Fin 4,
      pderiv4 ρ (fun z => covectorLower4 S.g S.Z_col z μ) (E 0) +
      pderiv4 μ (fun z => covectorLower4 S.g S.Z_col z ρ) (E 0) =
        2 * ∑ τ : Fin 4, christoffel4 S.g (E 0) τ ρ μ * covectorLower4 S.g S.Z_col (E 0) τ := by
    intro ρ μ
    have hk := covDerivCovec4_killing_add_swap hg_lor S.periodic_collar_flow.killing hE0_col ρ μ
    unfold covDerivCovec4 at hk
    have hsym_Γ : ∀ τ : Fin 4,
        christoffel4 S.g (E 0) τ μ ρ = christoffel4 S.g (E 0) τ ρ μ :=
      fun τ => christoffel4_symm_on hg_lor.open_domain
        (fun z hz => (hg_lor.lorentzian z hz).symm) hE0_col τ μ ρ
    have hsum_eq :
        (∑ τ : Fin 4, christoffel4 S.g (E 0) τ ρ μ * covectorLower4 S.g S.Z_col (E 0) τ) +
        (∑ τ : Fin 4, christoffel4 S.g (E 0) τ μ ρ * covectorLower4 S.g S.Z_col (E 0) τ) =
          2 * ∑ τ : Fin 4, christoffel4 S.g (E 0) τ ρ μ * covectorLower4 S.g S.Z_col (E 0) τ := by
      simp_rw [hsym_Γ]; ring
    linarith
  have hpg_Γ : ∀ ρ μ ν : Fin 4,
      pderiv4 ρ (fun z => S.g z μ ν) (E 0) =
        ∑ τ : Fin 4,
          (christoffel4 S.g (E 0) τ ρ μ * S.g (E 0) τ ν +
           christoffel4 S.g (E 0) τ ρ ν * S.g (E 0) μ τ) :=
    fun ρ μ ν => pderiv4_metric_eq_christoffel_sum hg_lor hE0_col ρ μ ν
  have hΓ_sym : ∀ τ ρ μ : Fin 4,
      christoffel4 S.g (E 0) τ ρ μ = christoffel4 S.g (E 0) τ μ ρ :=
    fun τ ρ μ => christoffel4_symm_on hg_lor.open_domain
      (fun z hz => (hg_lor.lorentzian z hz).symm) hE0_col τ ρ μ
  intro a b
  have hbr_zero :
      (∑ c : Fin 2, z_c c *
        (pderiv2 a (G2 c b) 0 + pderiv2 b (G2 c a) 0 - pderiv2 c (G2 a b) 0)) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hdG0 c b a, hdG0 c a b, hdG0 a b c]
    ring
  rw [← hbr_zero, hpZ2 a b, hpZ2 b a]
  simp_rw [hpG2]
  exact killing_pullback2_tensor_alg
    (fun μ ν => S.g (E 0) μ ν) hsym0
    (fun τ ρ μ => christoffel4 S.g (E 0) τ ρ μ) hΓ_sym
    z_c
    (fun d μ => pderiv2 d (fun y => E y μ) 0)
    (fun d₁ d₂ μ => pderiv2 d₁ (pderiv2 d₂ (fun y => E y μ)) 0) hpE_comm
    (fun τ => covectorLower4 S.g S.Z_col (E 0) τ) hcovZ0
    (fun ρ μ => pderiv4 ρ (fun z => covectorLower4 S.g S.Z_col z μ) (E 0)) hkill_sym
    (fun ρ μ ν => pderiv4 ρ (fun z => S.g z μ ν) (E 0)) hpg_Γ
    a b

lemma sphereChart2_nhek_origin_identities (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    {W : Vec2 → Vec3} {r : ℝ} (hr : 0 < r)
    (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W (Metric.ball 0 r))
    (hW_sph : ∀ x ∈ Metric.ball 0 r, W x ∈ unitSphere3)
    (hdet0 : 0 < det3 (W 0) (fderiv ℝ W 0 (basisVec2 0)) (fderiv ℝ W 0 (basisVec2 1)))
    (hG0 : ∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 (W 0))
        (fderiv ℝ W 0 (basisVec2 a)) (fderiv ℝ W 0 (basisVec2 b)) =
        if a = b then 1 else 0)
    (hdG0 : ∀ a b c : Fin 2,
      pderiv2 c
        (fun x => bilinForm3 (S.sphereMetric3 (W x))
          (fderiv ℝ W x (basisVec2 a)) (fderiv ℝ W x (basisVec2 b))) 0 = 0) :
    let Y : Vec2 → ℝ := fun x => y_S (W x)
    let Z2 : Fin 2 → Vec2 → ℝ := fun b x =>
      bilinForm3 (S.sphereMetric3 (W x)) (S.sphereGen3 (W x)) (fderiv ℝ W x (basisVec2 b))
    let z₀ : ℝ := Z2 0 0
    let z₁ : ℝ := Z2 1 0
    let y₀ : ℝ := Y 0
    z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ∧
    (pderiv2 0 Y 0 = (2 / U_tot) * z₁ ∧ pderiv2 1 Y 0 = -(2 / U_tot) * z₀) ∧
    (∀ a : Fin 2,
      pderiv2 a (pderiv2 0 Y) 0 = (2 / U_tot) * pderiv2 a (Z2 1) 0 ∧
      pderiv2 a (pderiv2 1 Y) 0 = -(2 / U_tot) * pderiv2 a (Z2 0) 0) ∧
    (∀ a b : Fin 2, pderiv2 a (Z2 b) 0 + pderiv2 b (Z2 a) 0 = 0) ∧
    (z₀ ^ 2 + z₁ ^ 2) * (pderiv2 0 (Z2 1) 0 + 4 * y₀ / (1 + y₀ ^ 2) ^ 2) = 0 := by
  intro Y Z2 z₀ z₁ y₀
  have hU_tot_ne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
  let B_r : Set Vec2 := Metric.ball 0 r
  have h0_Br : (0 : Vec2) ∈ B_r := Metric.mem_ball_self hr
  let G2 : Fin 2 → Fin 2 → Vec2 → ℝ := fun a b x =>
    bilinForm3 (S.sphereMetric3 (W x)) (fderiv ℝ W x (basisVec2 a)) (fderiv ℝ W x (basisVec2 b))
  let Δ2 : Vec2 → ℝ := fun x => G2 0 0 x * G2 1 1 x - (G2 0 1 x) ^ 2
  have hW_maps_half : MapsTo W B_r (exteriorBall3 (1 / 2 : ℝ)) := by
    intro x hx
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (W x)
    have h1 : euclidNormSq3 (W x) = 1 := hW_sph x hx
    rw [h1]; norm_num
  have hW_maps_sh : MapsTo W B_r S.sphereShell3 :=
    fun x hx => S.unitSphere3_sub_sphereShell3 (hW_sph x hx)
  have hdW_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ W x (basisVec2 a)) B_r :=
    fun a => (hW_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y B_r := hy_cd.comp hW_cd hW_maps_half
  have hG2_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (G2 a b) B_r := fun a b => by
    unfold G2 bilinForm3
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((((coordCLM3 k).contDiff.comp_contDiffOn (hdW_cd a)).mul
        ((S.contDiffOn_sphereMetric3 k l).comp hW_cd hW_maps_sh)).mul
        ((coordCLM3 l).contDiff.comp_contDiffOn (hdW_cd b)))
  have hZ2_cd : ∀ b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (Z2 b) B_r := fun b => by
    unfold Z2 bilinForm3
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      ((((coordCLM3 k).contDiff.comp_contDiffOn (S.contDiffOn_sphereGen3.comp hW_cd hW_maps_sh)).mul
        ((S.contDiffOn_sphereMetric3 k l).comp hW_cd hW_maps_sh)).mul
        ((coordCLM3 l).contDiff.comp_contDiffOn (hdW_cd b)))
  have hΔ2_cd : ContDiffOn ℝ (⊤ : ℕ∞) Δ2 B_r :=
    ((hG2_cd 0 0).mul (hG2_cd 1 1)).sub ((hG2_cd 0 1).pow 2)
  have hΔ2_0 : Δ2 0 = 1 := by
    dsimp only [Δ2, G2]
    rw [hG0 0 0, hG0 1 1, hG0 0 1]
    norm_num
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => det3 (W x) (fderiv ℝ W x (basisVec2 0)) (fderiv ℝ W x (basisVec2 1))) B_r := by
    unfold det3
    have hcW : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => W x k) B_r :=
      fun k => (coordCLM3 k).contDiff.comp_contDiffOn hW_cd
    have hcdW : ∀ a : Fin 2, ∀ k : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ W x (basisVec2 a) k) B_r :=
      fun a k => (coordCLM3 k).contDiff.comp_contDiffOn (hdW_cd a)
    exact (((hcW 0).mul (((hcdW 0 1).mul (hcdW 1 2)).sub ((hcdW 0 2).mul (hcdW 1 1)))).sub
      ((hcW 1).mul (((hcdW 0 0).mul (hcdW 1 2)).sub ((hcdW 0 2).mul (hcdW 1 0))))).add
      ((hcW 2).mul (((hcdW 0 0).mul (hcdW 1 1)).sub ((hcdW 0 1).mul (hcdW 1 0))))
  have hev_pos : ∀ᶠ x : Vec2 in nhds (0 : Vec2),
      x ∈ B_r ∧ 0 < Δ2 x ∧
      0 < det3 (W x) (fderiv ℝ W x (basisVec2 0)) (fderiv ℝ W x (basisVec2 1)) := by
    have h1 : B_r ∈ nhds (0 : Vec2) := Metric.isOpen_ball.mem_nhds h0_Br
    have h2 : ∀ᶠ x : Vec2 in nhds (0 : Vec2), 0 < Δ2 x :=
      (hΔ2_cd.continuousOn.continuousAt h1).eventually
        (lt_mem_nhds (by rw [hΔ2_0]; exact zero_lt_one))
    have h3 : ∀ᶠ x : Vec2 in nhds (0 : Vec2),
        0 < det3 (W x) (fderiv ℝ W x (basisVec2 0)) (fderiv ℝ W x (basisVec2 1)) :=
      (hdet_cd.continuousOn.continuousAt h1).eventually (lt_mem_nhds hdet0)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hev_pos
  -- Derivative of `y_S` on `unitSphere3`
  have hy_fderiv_sph : ∀ {y : Vec3}, y ∈ unitSphere3 → ∀ v : Vec3,
      fderiv ℝ y_S y v =
        -(2 / U_tot) * (Real.sqrt (S.sphereMetric3 y).det * det3 y (S.sphereGen3 y) v) := by
    intro y hy v
    have hy_half : y ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 y
      have h1 : euclidNormSq3 y = 1 := hy
      rw [h1]; norm_num
    have hy_eq : y_S = fun z : Vec3 => 1 - (2 / U_tot) * U_H z := by
      ext z; rw [hy_def z]; ring
    have hhd : HasFDerivAt y_S (-(2 / U_tot) • S.horizonMomentOneForm3 y) y := by
      rw [hy_eq]
      have h1 : HasFDerivAt (fun _ : Vec3 => (1 : ℝ)) (0 : Vec3 →L[ℝ] ℝ) y :=
        hasFDerivAt_const (1 : ℝ) y
      have h2 := (hU_hd y hy_half).const_mul (2 / U_tot)
      have h3 := h1.fun_sub h2
      have hlin : (0 : Vec3 →L[ℝ] ℝ) - (2 / U_tot) • S.horizonMomentOneForm3 y =
          (-(2 / U_tot)) • S.horizonMomentOneForm3 y := by
        ext w; simp [_root_.smul_apply]
      rwa [hlin] at h3
    rw [hhd.fderiv, _root_.smul_apply, smul_eq_mul,
        S.horizonMomentOneForm3_on_unitSphere3 hy v]
  -- Pointwise Cramer expansion and NHEK formulas on `Metric.ball 0 r₁`
  have hpointwise : ∀ x : Vec2, dist x 0 < r₁ →
      (Real.sqrt (S.sphereMetric3 (W x)).det *
        det3 (W x) (fderiv ℝ W x (basisVec2 0)) (fderiv ℝ W x (basisVec2 1)) =
        Real.sqrt (Δ2 x)) ∧
      (S.sphereGen3 (W x) =
        ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x) • fderiv ℝ W x (basisVec2 0) +
        ((-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x) • fderiv ℝ W x (basisVec2 1)) ∧
      (pderiv2 0 Y x =
        (2 / (U_tot * Real.sqrt (Δ2 x))) * (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x)) ∧
      (pderiv2 1 Y x =
        -(2 / (U_tot * Real.sqrt (Δ2 x))) * (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x)) ∧
      (G2 1 1 x * (Z2 0 x) ^ 2 - 2 * G2 0 1 x * Z2 0 x * Z2 1 x + G2 0 0 x * (Z2 1 x) ^ 2 =
        Δ2 x * (U_tot * (1 - (Y x) ^ 2) / (1 + (Y x) ^ 2))) := by
    intro x hx_lt
    obtain ⟨hx_Br, hΔ_pos, hdet_x_pos⟩ := hr₁_sub hx_lt
    have hΔ_ne : Δ2 x ≠ 0 := ne_of_gt hΔ_pos
    let y : Vec3 := W x
    have hy_sph : y ∈ unitSphere3 := hW_sph x hx_Br
    have hy_sh : y ∈ S.sphereShell3 := hW_maps_sh hx_Br
    have hsym_y : (S.sphereMetric3 y).IsSymm := S.sphereMetric3_symm hy_sh
    have hbil_sym : ∀ u₁ u₂ : Vec3,
        bilinForm3 (S.sphereMetric3 y) u₁ u₂ = bilinForm3 (S.sphereMetric3 y) u₂ u₁ := by
      intro u₁ u₂
      unfold bilinForm3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have hkl : S.sphereMetric3 y k l = S.sphereMetric3 y l k := by
        have := congr_fun (congr_fun hsym_y l) k
        simpa [Matrix.transpose_apply] using this
      rw [hkl]; ring
    have hG10 : G2 1 0 x = G2 0 1 x := hbil_sym _ _
    let v₀ : Vec3 := fderiv ℝ W x (basisVec2 0)
    let v₁ : Vec3 := fderiv ℝ W x (basisVec2 1)
    have hv₀_orth : (∑ k : Fin 3, y k * v₀ k) = 0 :=
      fderiv_sphereChart2_orth_self hW_cd hW_sph hx_Br 0
    have hv₁_orth : (∑ k : Fin 3, y k * v₁ k) = 0 :=
      fderiv_sphereChart2_orth_self hW_cd hW_sph hx_Br 1
    have hy_dot : (∑ k : Fin 3, y k * y k) = 1 := by
      have h1 : euclidNormSq3 y = 1 := hy_sph
      simpa [euclidNormSq3, sq] using h1
    have hty : S.tangEmbedVec4 y y = 0 := by
      unfold tangEmbedVec4
      rw [tangProj3_self hy_sph, map_zero]
    have hy_unit : bilinForm3 (S.sphereMetric3 y) y y = 1 := by
      rw [S.bilinForm3_sphereMetric3, hy_dot, mul_one, hty]
      unfold bilinForm4; simp
    have hy_v₀ : bilinForm3 (S.sphereMetric3 y) y v₀ = 0 := by
      rw [S.bilinForm3_sphereMetric3, hy_dot, hv₀_orth, mul_zero, zero_add, hty]
      unfold bilinForm4; simp
    have hy_v₁ : bilinForm3 (S.sphereMetric3 y) y v₁ = 0 := by
      rw [S.bilinForm3_sphereMetric3, hy_dot, hv₁_orth, mul_zero, zero_add, hty]
      unfold bilinForm4; simp
    let E_mat : Matrix (Fin 3) (Fin 3) ℝ := colMat3 y v₀ v₁
    have hentry_E : ∀ r_i s_i : Fin 3,
        (E_matᵀ * S.sphereMetric3 y * E_mat) r_i s_i =
          bilinForm3 (S.sphereMetric3 y) (fun k => E_mat k r_i) (fun l => E_mat l s_i) := by
      intro r_i s_i
      unfold bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    let B_blk : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, 0, 0; 0, G2 0 0 x, G2 0 1 x; 0, G2 0 1 x, G2 1 1 x]
    have hmat_eq : E_matᵀ * S.sphereMetric3 y * E_mat = B_blk := by
      ext r_i s_i
      rw [hentry_E r_i s_i]
      fin_cases r_i <;> fin_cases s_i
      · simpa [E_mat, colMat3, B_blk] using hy_unit
      · simpa [E_mat, colMat3, B_blk] using hy_v₀
      · simpa [E_mat, colMat3, B_blk] using hy_v₁
      · rw [hbil_sym]; simpa [E_mat, colMat3, B_blk] using hy_v₀
      · rfl
      · rfl
      · rw [hbil_sym]; simpa [E_mat, colMat3, B_blk] using hy_v₁
      · simpa [E_mat, colMat3, B_blk] using hG10
      · rfl
    have hdet_blk : B_blk.det = Δ2 x := by
      rw [Matrix.det_fin_three]
      dsimp only [B_blk, Δ2]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hdet_sq : (S.sphereMetric3 y).det * (det3 y v₀ v₁) ^ 2 = Δ2 x := by
      have hd := congr_arg Matrix.det hmat_eq
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_colMat3, hdet_blk] at hd
      linarith
    have hdetM_pos : 0 < (S.sphereMetric3 y).det := S.sphereMetric3_det_pos hy_sph
    have hvol_eq : Real.sqrt (S.sphereMetric3 y).det * det3 y v₀ v₁ = Real.sqrt (Δ2 x) := by
      have hlhs_nn : 0 ≤ Real.sqrt (S.sphereMetric3 y).det * det3 y v₀ v₁ :=
        mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hdet_x_pos)
      have hrhs_nn : 0 ≤ Real.sqrt (Δ2 x) := Real.sqrt_nonneg _
      have hsq_eq : (Real.sqrt (S.sphereMetric3 y).det * det3 y v₀ v₁) ^ 2 =
          (Real.sqrt (Δ2 x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hdetM_pos), Real.sq_sqrt (le_of_lt hΔ_pos), hdet_sq]
      nlinarith
    -- Cramer decomposition of `S.sphereGen3 y`
    let c₀ : ℝ := (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x
    let c₁ : ℝ := (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x
    let δv : Vec3 := S.sphereGen3 y - (c₀ • v₀ + c₁ • v₁)
    have hbil_lin_right : ∀ (u₀ w₁ w₂ : Vec3) (a₁ a₂ : ℝ),
        bilinForm3 (S.sphereMetric3 y) u₀ (w₁ - (a₁ • v₀ + a₂ • v₁)) =
          bilinForm3 (S.sphereMetric3 y) u₀ w₁ -
            (a₁ * bilinForm3 (S.sphereMetric3 y) u₀ v₀ +
             a₂ * bilinForm3 (S.sphereMetric3 y) u₀ v₁) := by
      intro u₀ w₁ _ a₁ a₂
      unfold bilinForm3
      simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hy_Z : bilinForm3 (S.sphereMetric3 y) y (S.sphereGen3 y) = 0 := by
      rw [S.bilinForm3_sphereMetric3, hy_dot, S.sphereGen3_tangent_unitSphere3 hy_sph,
          mul_zero, zero_add, hty]
      unfold bilinForm4; simp
    have hM_mul_zero : (E_matᵀ * S.sphereMetric3 y).mulVec δv = 0 := by
      have hentry_mv : ∀ r_i : Fin 3,
          ((E_matᵀ * S.sphereMetric3 y).mulVec δv) r_i =
            bilinForm3 (S.sphereMetric3 y) (fun k => E_mat k r_i) δv := by
        intro r_i
        unfold bilinForm3
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three]
        ring
      ext r_i
      rw [Pi.zero_apply, hentry_mv r_i]
      fin_cases r_i
      · dsimp only [E_mat, colMat3, δv]
        change bilinForm3 (S.sphereMetric3 y) y (S.sphereGen3 y - (c₀ • v₀ + c₁ • v₁)) = 0
        rw [hbil_lin_right y (S.sphereGen3 y) 0 c₀ c₁, hy_Z, hy_v₀, hy_v₁]; ring
      · dsimp only [E_mat, colMat3, δv]
        change bilinForm3 (S.sphereMetric3 y) v₀ (S.sphereGen3 y - (c₀ • v₀ + c₁ • v₁)) = 0
        rw [hbil_lin_right v₀ (S.sphereGen3 y) 0 c₀ c₁, hbil_sym v₀ (S.sphereGen3 y)]
        change Z2 0 x - (c₀ * G2 0 0 x + c₁ * G2 0 1 x) = 0
        dsimp only [c₀, c₁]
        apply mul_right_cancel₀ hΔ_ne
        rw [zero_mul]
        have hcle : (Z2 0 x - ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x * G2 0 0 x +
            (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x * G2 0 1 x)) * Δ2 x =
            Z2 0 x * Δ2 x - ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) * G2 0 0 x +
              (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) * G2 0 1 x) := by
          field_simp [hΔ_ne]
        rw [hcle]; dsimp only [Δ2]; ring
      · dsimp only [E_mat, colMat3, δv]
        change bilinForm3 (S.sphereMetric3 y) v₁ (S.sphereGen3 y - (c₀ • v₀ + c₁ • v₁)) = 0
        rw [hbil_lin_right v₁ (S.sphereGen3 y) 0 c₀ c₁, hbil_sym v₁ (S.sphereGen3 y)]
        change Z2 1 x - (c₀ * G2 1 0 x + c₁ * G2 1 1 x) = 0
        rw [hG10]
        dsimp only [c₀, c₁]
        apply mul_right_cancel₀ hΔ_ne
        rw [zero_mul]
        have hcle : (Z2 1 x - ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x * G2 0 1 x +
            (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x * G2 1 1 x)) * Δ2 x =
            Z2 1 x * Δ2 x - ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) * G2 0 1 x +
              (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) * G2 1 1 x) := by
          field_simp [hΔ_ne]
        rw [hcle]; dsimp only [Δ2]; ring
    have hM_unit : IsUnit (E_matᵀ * S.sphereMetric3 y).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, det_colMat3, isUnit_iff_ne_zero]
      exact mul_ne_zero (ne_of_gt hdet_x_pos) (ne_of_gt hdetM_pos)
    have hδv_zero : δv = 0 := by
      have h := congr_arg ((E_matᵀ * S.sphereMetric3 y)⁻¹.mulVec) hM_mul_zero
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h
      exact h
    have hZ_span : S.sphereGen3 y = c₀ • v₀ + c₁ • v₁ := sub_eq_zero.mp hδv_zero
    -- Evaluate `pderiv2 0 Y x` and `pderiv2 1 Y x`
    have hpY : ∀ a : Fin 2, pderiv2 a Y x = fderiv ℝ y_S y (fderiv ℝ W x (basisVec2 a)) := by
      intro a
      dsimp only [Y]
      unfold pderiv2
      have hW_d : DifferentiableAt ℝ W x :=
        ((hW_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_Br)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hy_d : DifferentiableAt ℝ y_S y :=
        ((hy_cd.contDiffAt ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds
          (hW_maps_half hx_Br))).of_le (by simp)).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (fun z => y_S (W z))
          ((fderiv ℝ y_S y).comp (fderiv ℝ W x)) x :=
        hy_d.hasFDerivAt.comp x hW_d.hasFDerivAt
      rw [hcomp.fderiv]; rfl
    have hsqrtΔ_ne : Real.sqrt (Δ2 x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ_pos)
    have hpY0 : pderiv2 0 Y x =
        (2 / (U_tot * Real.sqrt (Δ2 x))) * (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) := by
      rw [hpY 0, hy_fderiv_sph hy_sph v₀, hZ_span]
      have hdet_0 : det3 y (c₀ • v₀ + c₁ • v₁) v₀ = -c₁ * det3 y v₀ v₁ := by
        unfold det3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdet_0]
      have hprod : Real.sqrt (S.sphereMetric3 y).det * (-c₁ * det3 y v₀ v₁) =
          -c₁ * Real.sqrt (Δ2 x) := by
        calc
          Real.sqrt (S.sphereMetric3 y).det * (-c₁ * det3 y v₀ v₁)
            = -c₁ * (Real.sqrt (S.sphereMetric3 y).det * det3 y v₀ v₁) := by ring
          _ = -c₁ * Real.sqrt (Δ2 x) := by rw [hvol_eq]
      rw [hprod]
      dsimp only [c₁]
      have hsq : Real.sqrt (Δ2 x) * Real.sqrt (Δ2 x) = Δ2 x := Real.mul_self_sqrt (le_of_lt hΔ_pos)
      apply mul_right_cancel₀ (mul_ne_zero hU_tot_ne (mul_ne_zero hΔ_ne hsqrtΔ_ne))
      calc
        -(2 / U_tot) * (-((-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x) * Real.sqrt (Δ2 x)) *
            (U_tot * (Δ2 x * Real.sqrt (Δ2 x)))
          = 2 * (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) *
              (Real.sqrt (Δ2 x) * Real.sqrt (Δ2 x)) *
              ((U_tot / U_tot) * (Δ2 x / Δ2 x)) := by ring
        _ = 2 * (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) * Δ2 x := by
              rw [hsq, div_self hU_tot_ne, div_self hΔ_ne]; ring
        _ = (2 / (U_tot * Real.sqrt (Δ2 x))) * (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) *
              (U_tot * (Δ2 x * Real.sqrt (Δ2 x))) := by
              field_simp [hU_tot_ne, hsqrtΔ_ne]
    have hpY1 : pderiv2 1 Y x =
        -(2 / (U_tot * Real.sqrt (Δ2 x))) * (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) := by
      rw [hpY 1, hy_fderiv_sph hy_sph v₁, hZ_span]
      have hdet_1 : det3 y (c₀ • v₀ + c₁ • v₁) v₁ = c₀ * det3 y v₀ v₁ := by
        unfold det3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdet_1]
      have hprod : Real.sqrt (S.sphereMetric3 y).det * (c₀ * det3 y v₀ v₁) =
          c₀ * Real.sqrt (Δ2 x) := by
        calc
          Real.sqrt (S.sphereMetric3 y).det * (c₀ * det3 y v₀ v₁)
            = c₀ * (Real.sqrt (S.sphereMetric3 y).det * det3 y v₀ v₁) := by ring
          _ = c₀ * Real.sqrt (Δ2 x) := by rw [hvol_eq]
      rw [hprod]
      dsimp only [c₀]
      have hsq : Real.sqrt (Δ2 x) * Real.sqrt (Δ2 x) = Δ2 x := Real.mul_self_sqrt (le_of_lt hΔ_pos)
      apply mul_right_cancel₀ (mul_ne_zero hU_tot_ne (mul_ne_zero hΔ_ne hsqrtΔ_ne))
      calc
        -(2 / U_tot) * ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x * Real.sqrt (Δ2 x)) *
            (U_tot * (Δ2 x * Real.sqrt (Δ2 x)))
          = -2 * (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) *
              (Real.sqrt (Δ2 x) * Real.sqrt (Δ2 x)) *
              ((U_tot / U_tot) * (Δ2 x / Δ2 x)) := by ring
        _ = -2 * (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) * Δ2 x := by
              rw [hsq, div_self hU_tot_ne, div_self hΔ_ne]; ring
        _ = -(2 / (U_tot * Real.sqrt (Δ2 x))) * (G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) *
              (U_tot * (Δ2 x * Real.sqrt (Δ2 x))) := by
              field_simp [hU_tot_ne, hsqrtΔ_ne]
    -- Evaluate `S.horizonOrbitNormSq3 y`
    have horb : G2 1 1 x * (Z2 0 x) ^ 2 - 2 * G2 0 1 x * Z2 0 x * Z2 1 x +
        G2 0 0 x * (Z2 1 x) ^ 2 =
        Δ2 x * (U_tot * (1 - (Y x) ^ 2) / (1 + (Y x) ^ 2)) := by
      have hP := hP_sph y hy_sph
      change bilinForm3 (S.sphereMetric3 y) (S.sphereGen3 y) (S.sphereGen3 y) =
        U_tot * (1 - (Y x) ^ 2) / (1 + (Y x) ^ 2) at hP
      have hexp_orb : bilinForm3 (S.sphereMetric3 y) (S.sphereGen3 y) (S.sphereGen3 y) =
          c₀ * Z2 0 x + c₁ * Z2 1 x := by
        conv_lhs => arg 3; rw [hZ_span]
        dsimp only [Z2, y, v₀, v₁]
        unfold bilinForm3
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hexp_orb] at hP
      dsimp only [c₀, c₁] at hP
      calc
        G2 1 1 x * (Z2 0 x) ^ 2 - 2 * G2 0 1 x * Z2 0 x * Z2 1 x + G2 0 0 x * (Z2 1 x) ^ 2
          = Δ2 x * ((G2 1 1 x * Z2 0 x - G2 0 1 x * Z2 1 x) / Δ2 x * Z2 0 x +
              (-G2 0 1 x * Z2 0 x + G2 0 0 x * Z2 1 x) / Δ2 x * Z2 1 x) := by
              field_simp [hΔ_ne]; ring
        _ = Δ2 x * (U_tot * (1 - (Y x) ^ 2) / (1 + (Y x) ^ 2)) := by rw [hP]
    exact ⟨hvol_eq, hZ_span, hpY0, hpY1, horb⟩
  -- Specialize at `x = 0` (`dist 0 0 = 0 < r₁`)
  have h0_lt : dist (0 : Vec2) 0 < r₁ := by simp [hr₁_pos]
  obtain ⟨_, hZ0_span_raw, hpY0_0, hpY1_0, horb_0⟩ := hpointwise 0 h0_lt
  have hG00_0 : G2 0 0 0 = 1 := by simpa using hG0 0 0
  have hG11_0 : G2 1 1 0 = 1 := by simpa using hG0 1 1
  have hG01_0 : G2 0 1 0 = 0 := by simpa using hG0 0 1
  have hZ0_span : S.sphereGen3 (W 0) =
      z₀ • fderiv ℝ W 0 (basisVec2 0) + z₁ • fderiv ℝ W 0 (basisVec2 1) := by
    rw [hG11_0, hG00_0, hG01_0, hΔ2_0] at hZ0_span_raw
    simpa [z₀, z₁] using hZ0_span_raw
  have hnorm_z : z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) := by
    rw [hG11_0, hG00_0, hG01_0, hΔ2_0] at horb_0
    dsimp only [z₀, z₁, y₀]
    linarith [horb_0]
  have hpY0_val : pderiv2 0 Y 0 = (2 / U_tot) * z₁ := by
    rw [hG01_0, hG00_0, hΔ2_0, Real.sqrt_one] at hpY0_0
    exact hpY0_0.trans (by dsimp only [z₁]; ring)
  have hpY1_val : pderiv2 1 Y 0 = -(2 / U_tot) * z₀ := by
    rw [hG11_0, hG01_0, hΔ2_0, Real.sqrt_one] at hpY1_0
    exact hpY1_0.trans (by dsimp only [z₀]; ring)
  -- Killing antisymmetry at `x = 0`
  have hkill_anti : ∀ a b : Fin 2, pderiv2 a (Z2 b) 0 + pderiv2 b (Z2 a) 0 = 0 :=
    S.pullback2_killing_antisymm_at_zero hr hW_cd hW_sph hdG0 hZ0_span
  -- Differentiate `(pderiv2 0 Y)`, `(pderiv2 1 Y)`, and `horb` along `t ↦ t • basisVec2 a` at `0`
  have hG_d : ∀ p q : Fin 2, DifferentiableAt ℝ (G2 p q) 0 := fun p q =>
    (((hG2_cd p q).contDiffAt (Metric.isOpen_ball.mem_nhds h0_Br)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hZ_d : ∀ b : Fin 2, DifferentiableAt ℝ (Z2 b) 0 := fun b =>
    (((hZ2_cd b).contDiffAt (Metric.isOpen_ball.mem_nhds h0_Br)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hY_d : DifferentiableAt ℝ Y 0 :=
    ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_Br)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hpY_d : ∀ b : Fin 2, DifferentiableAt ℝ (pderiv2 b Y) 0 := fun b =>
    (((contDiffOn_pderiv2_top b Metric.isOpen_ball hY_cd).contDiffAt
      (Metric.isOpen_ball.mem_nhds h0_Br)).of_le (by simp)).differentiableAt one_ne_zero
  have h1d_pderiv : ∀ {f : Vec2 → ℝ} (hf : DifferentiableAt ℝ f 0) (a : Fin 2),
      HasDerivAt (fun t : ℝ => f (t • basisVec2 a)) (pderiv2 a f 0) 0 := by
    intro f hf a
    have hlin : HasDerivAt (fun t : ℝ => t • basisVec2 a) (basisVec2 a) 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 a)
    have hat : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • basisVec2 a) := by
      rw [zero_smul]; exact hf.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • basisVec2 a) 0 hat hlin
  have hG_1d : ∀ p q a : Fin 2,
      HasDerivAt (fun t : ℝ => G2 p q (t • basisVec2 a)) 0 0 := by
    intro p q a
    have h := h1d_pderiv (hG_d p q) a
    rwa [hdG0 p q a] at h
  have hΔ_1d : ∀ a : Fin 2,
      HasDerivAt (fun t : ℝ => Δ2 (t • basisVec2 a)) 0 0 := by
    intro a
    dsimp only [Δ2]
    have h1 := (hG_1d 0 0 a).fun_mul (hG_1d 1 1 a)
    have h2 := (hG_1d 0 1 a).fun_mul (hG_1d 0 1 a)
    simp only [zero_smul] at h1 h2
    have hfn : (fun t : ℝ => G2 0 1 (t • basisVec2 a) * G2 0 1 (t • basisVec2 a)) =
        fun t : ℝ => (G2 0 1 (t • basisVec2 a)) ^ 2 := by ext t; ring
    rw [hfn] at h2
    simpa using h1.fun_sub h2
  have hsqrtΔ_1d : ∀ a : Fin 2,
      HasDerivAt (fun t : ℝ => Real.sqrt (Δ2 (t • basisVec2 a))) 0 0 := by
    intro a
    have hs := (hΔ_1d a).sqrt (by rw [zero_smul, hΔ2_0]; exact one_ne_zero)
    simpa using hs
  have hfac_1d : ∀ a : Fin 2,
      HasDerivAt (fun t : ℝ => 2 / (U_tot * Real.sqrt (Δ2 (t • basisVec2 a)))) 0 0 := by
    intro a
    have hden : HasDerivAt (fun t : ℝ => U_tot * Real.sqrt (Δ2 (t • basisVec2 a))) 0 0 := by
      simpa using (hsqrtΔ_1d a).const_mul U_tot
    have hinv : HasDerivAt (fun t : ℝ => (U_tot * Real.sqrt (Δ2 (t • basisVec2 a)))⁻¹) 0 0 := by
      have hi := hden.fun_inv (by rw [zero_smul, hΔ2_0, Real.sqrt_one, mul_one]; exact hU_tot_ne)
      exact hi.congr_deriv (by ring)
    have hm := hinv.const_mul (2 : ℝ)
    simp only [mul_zero] at hm
    have hfn : (fun t : ℝ => 2 * (U_tot * Real.sqrt (Δ2 (t • basisVec2 a)))⁻¹) =
        fun t : ℝ => 2 / (U_tot * Real.sqrt (Δ2 (t • basisVec2 a))) := by
      ext t; ring
    rwa [hfn] at hm
  have hline_pre : ∀ a : Fin 2,
      (fun t : ℝ => t • basisVec2 a) ⁻¹' Metric.ball (0 : Vec2) r₁ ∈ nhds (0 : ℝ) := by
    intro a
    let γ_a : ℝ → Vec2 := fun t => t • basisVec2 a
    have hγ_c : Continuous γ_a := continuous_id.smul continuous_const
    have hγ0 : γ_a 0 = 0 := by simp [γ_a]
    exact hγ_c.continuousAt.preimage_mem_nhds
      (by rw [hγ0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
  have hddY : ∀ a : Fin 2,
      pderiv2 a (pderiv2 0 Y) 0 = (2 / U_tot) * pderiv2 a (Z2 1) 0 ∧
      pderiv2 a (pderiv2 1 Y) 0 = -(2 / U_tot) * pderiv2 a (Z2 0) 0 := by
    intro a
    have hpre := hline_pre a
    constructor
    · have hlhs := h1d_pderiv (hpY_d 0) a
      have hbr : HasDerivAt
          (fun t : ℝ => -G2 0 1 (t • basisVec2 a) * Z2 0 (t • basisVec2 a) +
            G2 0 0 (t • basisVec2 a) * Z2 1 (t • basisVec2 a))
          (pderiv2 a (Z2 1) 0) 0 := by
        have ht1 := ((hG_1d 0 1 a).fun_neg).fun_mul (h1d_pderiv (hZ_d 0) a)
        have ht2 := (hG_1d 0 0 a).fun_mul (h1d_pderiv (hZ_d 1) a)
        have hsum := ht1.fun_add ht2
        simp only [zero_smul, hG01_0, hG00_0] at hsum
        exact hsum.congr_deriv (by ring)
      have hrhs_raw := (hfac_1d a).fun_mul hbr
      simp only [zero_smul, hΔ2_0, Real.sqrt_one, mul_one, hG01_0, hG00_0] at hrhs_raw
      have hrhs : HasDerivAt (fun t : ℝ => pderiv2 0 Y (t • basisVec2 a))
          ((2 / U_tot) * pderiv2 a (Z2 1) 0) 0 := by
        refine (hrhs_raw.congr_deriv (by ring)).congr_of_eventuallyEq ?_
        filter_upwards [hpre] with t ht
        exact (hpointwise (t • basisVec2 a) (Metric.mem_ball.mp ht)).2.2.1
      exact hlhs.unique hrhs
    · have hlhs := h1d_pderiv (hpY_d 1) a
      have hbr : HasDerivAt
          (fun t : ℝ => G2 1 1 (t • basisVec2 a) * Z2 0 (t • basisVec2 a) -
            G2 0 1 (t • basisVec2 a) * Z2 1 (t • basisVec2 a))
          (pderiv2 a (Z2 0) 0) 0 := by
        have ht1 := (hG_1d 1 1 a).fun_mul (h1d_pderiv (hZ_d 0) a)
        have ht2 := (hG_1d 0 1 a).fun_mul (h1d_pderiv (hZ_d 1) a)
        have hsum := ht1.fun_sub ht2
        simp only [zero_smul, hG11_0, hG01_0] at hsum
        exact hsum.congr_deriv (by ring)
      have hrhs_raw := ((hfac_1d a).fun_neg).fun_mul hbr
      simp only [zero_smul, hΔ2_0, Real.sqrt_one, mul_one, hG11_0, hG01_0] at hrhs_raw
      have hrhs : HasDerivAt (fun t : ℝ => pderiv2 1 Y (t • basisVec2 a))
          (-(2 / U_tot) * pderiv2 a (Z2 0) 0) 0 := by
        refine (hrhs_raw.congr_deriv (by ring)).congr_of_eventuallyEq ?_
        filter_upwards [hpre] with t ht
        exact (hpointwise (t • basisVec2 a) (Metric.mem_ball.mp ht)).2.2.2.1
      exact hlhs.unique hrhs
  -- Differentiate `horb` along `t ↦ t • basisVec2 a` at `0` for `a = 0, 1`
  have horb_deriv : ∀ a : Fin 2,
      2 * (z₀ * pderiv2 a (Z2 0) 0 + z₁ * pderiv2 a (Z2 1) 0) =
        -(4 * U_tot * y₀ / (1 + y₀ ^ 2) ^ 2) * pderiv2 a Y 0 := by
    intro a
    have hpre := hline_pre a
    have hZ0_sq : HasDerivAt (fun t : ℝ => (Z2 0 (t • basisVec2 a)) ^ 2)
        (2 * z₀ * pderiv2 a (Z2 0) 0) 0 := by
      have hm := (h1d_pderiv (hZ_d 0) a).fun_mul (h1d_pderiv (hZ_d 0) a)
      rw [zero_smul] at hm
      have hfn : (fun t : ℝ => Z2 0 (t • basisVec2 a) * Z2 0 (t • basisVec2 a)) =
          fun t : ℝ => (Z2 0 (t • basisVec2 a)) ^ 2 := by ext t; ring
      rw [hfn] at hm
      exact hm.congr_deriv (by dsimp only [z₀]; ring)
    have hZ1_sq : HasDerivAt (fun t : ℝ => (Z2 1 (t • basisVec2 a)) ^ 2)
        (2 * z₁ * pderiv2 a (Z2 1) 0) 0 := by
      have hm := (h1d_pderiv (hZ_d 1) a).fun_mul (h1d_pderiv (hZ_d 1) a)
      rw [zero_smul] at hm
      have hfn : (fun t : ℝ => Z2 1 (t • basisVec2 a) * Z2 1 (t • basisVec2 a)) =
          fun t : ℝ => (Z2 1 (t • basisVec2 a)) ^ 2 := by ext t; ring
      rw [hfn] at hm
      exact hm.congr_deriv (by dsimp only [z₁]; ring)
    have hlhs : HasDerivAt
        (fun t : ℝ => G2 1 1 (t • basisVec2 a) * (Z2 0 (t • basisVec2 a)) ^ 2 -
          2 * G2 0 1 (t • basisVec2 a) * Z2 0 (t • basisVec2 a) * Z2 1 (t • basisVec2 a) +
          G2 0 0 (t • basisVec2 a) * (Z2 1 (t • basisVec2 a)) ^ 2)
        (2 * (z₀ * pderiv2 a (Z2 0) 0 + z₁ * pderiv2 a (Z2 1) 0)) 0 := by
      have ht1 := (hG_1d 1 1 a).fun_mul hZ0_sq
      have ht2 := (((hG_1d 0 1 a).const_mul 2).fun_mul (h1d_pderiv (hZ_d 0) a)).fun_mul
        (h1d_pderiv (hZ_d 1) a)
      have ht3 := (hG_1d 0 0 a).fun_mul hZ1_sq
      have hsum := (ht1.fun_sub ht2).fun_add ht3
      simp only [zero_smul, hG11_0, hG01_0, hG00_0] at hsum
      exact hsum.congr_deriv (by ring)
    have hY_sq : HasDerivAt (fun t : ℝ => (Y (t • basisVec2 a)) ^ 2)
        (2 * y₀ * pderiv2 a Y 0) 0 := by
      have hm := (h1d_pderiv hY_d a).fun_mul (h1d_pderiv hY_d a)
      rw [zero_smul] at hm
      have hfn : (fun t : ℝ => Y (t • basisVec2 a) * Y (t • basisVec2 a)) =
          fun t : ℝ => (Y (t • basisVec2 a)) ^ 2 := by ext t; ring
      rw [hfn] at hm
      exact hm.congr_deriv (by dsimp only [y₀]; ring)
    have hden0_ne : 1 + y₀ ^ 2 ≠ 0 := by positivity
    have hrat : HasDerivAt
        (fun t : ℝ => U_tot * (1 - (Y (t • basisVec2 a)) ^ 2) / (1 + (Y (t • basisVec2 a)) ^ 2))
        (-(4 * U_tot * y₀ / (1 + y₀ ^ 2) ^ 2) * pderiv2 a Y 0) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
      have hnum := (h1.fun_sub hY_sq).const_mul U_tot
      have hden := h1.fun_add hY_sq
      have hden_inv := hden.fun_inv (by rw [zero_smul]; exact hden0_ne)
      have hq := hnum.fun_mul hden_inv
      rw [zero_smul] at hq
      have hfn : (fun t : ℝ => U_tot * (1 - (Y (t • basisVec2 a)) ^ 2) *
          (1 + (Y (t • basisVec2 a)) ^ 2)⁻¹) =
          fun t : ℝ => U_tot * (1 - (Y (t • basisVec2 a)) ^ 2) /
            (1 + (Y (t • basisVec2 a)) ^ 2) := by
        ext t; ring
      rw [hfn] at hq
      refine hq.congr_deriv ?_
      dsimp only [y₀]
      field_simp [hden0_ne]; ring
    have hrhs_raw := (hΔ_1d a).fun_mul hrat
    rw [zero_smul, hΔ2_0] at hrhs_raw
    have hrhs : HasDerivAt
        (fun t : ℝ => G2 1 1 (t • basisVec2 a) * (Z2 0 (t • basisVec2 a)) ^ 2 -
          2 * G2 0 1 (t • basisVec2 a) * Z2 0 (t • basisVec2 a) * Z2 1 (t • basisVec2 a) +
          G2 0 0 (t • basisVec2 a) * (Z2 1 (t • basisVec2 a)) ^ 2)
        (-(4 * U_tot * y₀ / (1 + y₀ ^ 2) ^ 2) * pderiv2 a Y 0) 0 := by
      refine (hrhs_raw.congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [hpre] with t ht
      exact (hpointwise (t • basisVec2 a) (Metric.mem_ball.mp ht)).2.2.2.2
    exact hlhs.unique hrhs
  -- Deduce `(z₀ ^ 2 + z₁ ^ 2) * (pderiv2 0 (Z2 1) 0 + 4 * y₀ / (1 + y₀ ^ 2) ^ 2) = 0`
  have hZ00_zero : pderiv2 0 (Z2 0) 0 = 0 := by
    have h := hkill_anti 0 0; linarith
  have hZ11_zero : pderiv2 1 (Z2 1) 0 = 0 := by
    have h := hkill_anti 1 1; linarith
  have hZ10_eq : pderiv2 1 (Z2 0) 0 = -pderiv2 0 (Z2 1) 0 := by
    have h := hkill_anti 0 1; linarith
  have heq0 := horb_deriv 0
  rw [hZ00_zero, hpY0_val] at heq0
  have heq1 := horb_deriv 1
  rw [hZ11_zero, hZ10_eq, hpY1_val] at heq1
  have hden0_ne : 1 + y₀ ^ 2 ≠ 0 := by positivity
  have hcancel0 : -(4 * U_tot * y₀ / (1 + y₀ ^ 2) ^ 2) * ((2 / U_tot) * z₁) =
      -2 * (4 * y₀ / (1 + y₀ ^ 2) ^ 2) * z₁ := by
    field_simp [hU_tot_ne, hden0_ne]
  have hcancel1 : -(4 * U_tot * y₀ / (1 + y₀ ^ 2) ^ 2) * (-(2 / U_tot) * z₀) =
      2 * (4 * y₀ / (1 + y₀ ^ 2) ^ 2) * z₀ := by
    field_simp [hU_tot_ne, hden0_ne]
  rw [hcancel0] at heq0
  rw [hcancel1] at heq1
  have hprod_zero :
      (z₀ ^ 2 + z₁ ^ 2) * (pderiv2 0 (Z2 1) 0 + 4 * y₀ / (1 + y₀ ^ 2) ^ 2) = 0 := by
    linear_combination (1 / 2 : ℝ) * z₁ * heq0 - (1 / 2 : ℝ) * z₀ * heq1
  exact ⟨hnorm_z, ⟨hpY0_val, hpY1_val⟩, hddY, hkill_anti, hprod_zero⟩

/-- Exact NHEK normal-coordinate horizon jet identities at `x = 0` uniformly across all
`u ∈ U_cap ∩ unitSphere3` (including both poles `y_S u = ±1`, both cusps, and the equator). -/
theorem hemiNormalChart3_nhek_jets (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (i : Fin 2)
    {U_cap : Set Vec3} {ρ_norm : ℝ}
    (hρ_pos : 0 < ρ_norm)
    (hUcap_open : IsOpen U_cap)
    (hU_sub_open : U_cap ⊆ S.hemiOpen3 i)
    (hnorm_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2)
      (U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm))
    (hnorm_sph : ∀ u ∈ U_cap, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm,
      S.hemiNormalChart3 i u x ∈ unitSphere3)
    (hnorm_zero : ∀ u ∈ U_cap ∩ unitSphere3, S.hemiNormalChart3 i u 0 = u)
    (hnorm_fderiv_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a : Fin 2,
      fderiv ℝ (S.hemiNormalChart3 i u) 0 (basisVec2 a) = S.hemiFrame3 i a u)
    (hnormMetric_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a b : Fin 2,
      S.hemiNormalMetric2 i a b u 0 = if a = b then 1 else 0)
    (hpderiv_normMetric_zero : ∀ u ∈ U_cap ∩ unitSphere3, ∀ a b c : Fin 2,
      pderiv2 c (S.hemiNormalMetric2 i a b u) 0 = 0) :
    ∀ u ∈ U_cap ∩ unitSphere3,
      let Y : Vec2 → ℝ := fun x => y_S (S.hemiNormalChart3 i u x)
      let z₀ : ℝ := S.hemiNormalZ2 i 0 u 0
      let z₁ : ℝ := S.hemiNormalZ2 i 1 u 0
      let y₀ : ℝ := y_S u
      z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ∧
      pderiv2 0 Y 0 = (2 / U_tot) * z₁ ∧
      pderiv2 1 Y 0 = -(2 / U_tot) * z₀ ∧
      pderiv2 0 (S.hemiNormalZ2 i 0 u) 0 = 0 ∧
      pderiv2 1 (S.hemiNormalZ2 i 1 u) 0 = 0 ∧
      pderiv2 0 (S.hemiNormalZ2 i 1 u) 0 = -4 * y₀ / (1 + y₀ ^ 2) ^ 2 ∧
      pderiv2 1 (S.hemiNormalZ2 i 0 u) 0 = 4 * y₀ / (1 + y₀ ^ 2) ^ 2 ∧
      (∀ a b : Fin 2,
        pderiv2 a (pderiv2 b Y) 0 =
          if a = b then -(8 * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) else 0) := by
  let Ω_tube : Set (Vec3 × Vec2) := U_cap ×ˢ Metric.ball (0 : Vec2) ρ_norm
  have hΩ_open : IsOpen Ω_tube := hUcap_open.prod Metric.isOpen_ball
  have h0_ball : (0 : Vec2) ∈ Metric.ball (0 : Vec2) ρ_norm := Metric.mem_ball_self hρ_pos
  have hslice_cd : ∀ {u : Vec3}, u ∈ U_cap →
      ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiNormalChart3 i u) (Metric.ball (0 : Vec2) ρ_norm) := by
    intro u hu
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2) ∘ fun x : Vec2 => (u, x))
      (Metric.ball (0 : Vec2) ρ_norm)
    exact hnorm_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hu, hx⟩
  -- Pointwise origin identities on `U_cap ∩ unitSphere3`
  have hid_all : ∀ {u : Vec3}, u ∈ U_cap ∩ unitSphere3 →
      let Y : Vec2 → ℝ := fun x => y_S (S.hemiNormalChart3 i u x)
      let z₀ : ℝ := S.hemiNormalZ2 i 0 u 0
      let z₁ : ℝ := S.hemiNormalZ2 i 1 u 0
      let y₀ : ℝ := y_S u
      z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ∧
      (pderiv2 0 Y 0 = (2 / U_tot) * z₁ ∧ pderiv2 1 Y 0 = -(2 / U_tot) * z₀) ∧
      (∀ a : Fin 2,
        pderiv2 a (pderiv2 0 Y) 0 = (2 / U_tot) * pderiv2 a (S.hemiNormalZ2 i 1 u) 0 ∧
        pderiv2 a (pderiv2 1 Y) 0 = -(2 / U_tot) * pderiv2 a (S.hemiNormalZ2 i 0 u) 0) ∧
      (∀ a b : Fin 2,
        pderiv2 a (S.hemiNormalZ2 i b u) 0 + pderiv2 b (S.hemiNormalZ2 i a u) 0 = 0) ∧
      (z₀ ^ 2 + z₁ ^ 2) * (pderiv2 0 (S.hemiNormalZ2 i 1 u) 0 + 4 * y₀ / (1 + y₀ ^ 2) ^ 2) = 0 := by
    intro u hu
    have hdet0 : 0 < det3 (S.hemiNormalChart3 i u 0)
        (fderiv ℝ (S.hemiNormalChart3 i u) 0 (basisVec2 0))
        (fderiv ℝ (S.hemiNormalChart3 i u) 0 (basisVec2 1)) := by
      rw [hnorm_zero u hu, hnorm_fderiv_zero u hu 0, hnorm_fderiv_zero u hu 1]
      exact (S.hemiOpen3_unitSphere3_frame_props i (hU_sub_open hu.1) hu.2).2.2.2.1
    have hinst := S.sphereChart2_nhek_origin_identities hU_tot_pos hU_hd hy_def hy_cd hP_sph
      hρ_pos (hslice_cd hu.1) (hnorm_sph u hu.1) hdet0 (hnormMetric_zero u hu)
      (hpderiv_normMetric_zero u hu)
    have hy0_eq : y_S (S.hemiNormalChart3 i u 0) = y_S u := by rw [hnorm_zero u hu]
    dsimp only [hemiNormalZ2] at hinst ⊢
    rwa [hy0_eq] at hinst
  -- Joint smoothness of `hemiNormalZ2 i 1` on `Ω_tube`, hence continuity of `u ↦ pderiv2 0 (Z 1 u) 0`
  have hZ1_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiNormalZ2 i 1 p.1 p.2) Ω_tube := by
    let F_norm : Vec3 × Vec2 → Vec3 := fun p => S.hemiNormalChart3 i p.1 p.2
    let dF1 : Vec3 × Vec2 → Vec3 := fun p =>
      fderiv ℝ F_norm p ((0 : Vec3), basisVec2 1)
    have hdF1_cd : ContDiffOn ℝ (⊤ : ℕ∞) dF1 Ω_tube :=
      (hnorm_cd.fderiv_of_isOpen hΩ_open (by simp)).clm_apply contDiffOn_const
    have hmaps_sh : MapsTo F_norm Ω_tube S.sphereShell3 :=
      fun p hp => S.unitSphere3_sub_sphereShell3 (hnorm_sph p.1 hp.1 p.2 hp.2)
    have hproxy_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 =>
          bilinForm3 (S.sphereMetric3 (F_norm p)) (S.sphereGen3 (F_norm p)) (dF1 p)) Ω_tube := by
      unfold bilinForm3
      exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
        ((((coordCLM3 k).contDiff.comp_contDiffOn (S.contDiffOn_sphereGen3.comp hnorm_cd hmaps_sh)).mul
          ((S.contDiffOn_sphereMetric3 k l).comp hnorm_cd hmaps_sh)).mul
          ((coordCLM3 l).contDiff.comp_contDiffOn hdF1_cd))
    refine hproxy_cd.congr fun p hp => ?_
    dsimp only [hemiNormalZ2, F_norm, dF1]
    have hd_joint : DifferentiableAt ℝ F_norm p :=
      ((hnorm_cd.contDiffAt (hΩ_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun x : Vec2 => (p.1, x))
        (ContinuousLinearMap.inr ℝ Vec3 Vec2) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp := hd_joint.hasFDerivAt.comp p.2 hin
    change HasFDerivAt (S.hemiNormalChart3 i p.1) _ p.2 at hcomp
    rw [hcomp.fderiv]; rfl
  have hpZ1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => pderiv2 0 (S.hemiNormalZ2 i 1 u) 0) U_cap := by
    let Z1_p : Vec3 × Vec2 → ℝ := fun p => S.hemiNormalZ2 i 1 p.1 p.2
    have hdZ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec2 => fderiv ℝ Z1_p p ((0 : Vec3), basisVec2 0)) Ω_tube :=
      (hZ1_joint_cd.fderiv_of_isOpen hΩ_open (by simp)).clm_apply contDiffOn_const
    have hsl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec3 => fderiv ℝ Z1_p (u, 0) ((0 : Vec3), basisVec2 0)) U_cap := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun p : Vec3 × Vec2 => fderiv ℝ Z1_p p ((0 : Vec3), basisVec2 0)) ∘
          fun u : Vec3 => (u, (0 : Vec2))) U_cap
      exact hdZ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu => ⟨hu, h0_ball⟩
    refine hsl_cd.congr fun u hu => ?_
    unfold pderiv2
    have hd_joint : DifferentiableAt ℝ Z1_p (u, 0) :=
      ((hZ1_joint_cd.contDiffAt (hΩ_open.mem_nhds ⟨hu, h0_ball⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun x : Vec2 => (u, x))
        (ContinuousLinearMap.inr ℝ Vec3 Vec2) (0 : Vec2) :=
      (hasFDerivAt_const u (0 : Vec2)).prodMk (hasFDerivAt_id (0 : Vec2))
    have hcomp := hd_joint.hasFDerivAt.comp (0 : Vec2) hin
    change HasFDerivAt (S.hemiNormalZ2 i 1 u) _ 0 at hcomp
    rw [hcomp.fderiv]; rfl
  -- Extend `pderiv2 0 (S.hemiNormalZ2 i 1 u) 0 = -4 * y_S u / (1 + y_S u ^ 2) ^ 2` from `regSphere3` to `unitSphere3`
  have hpZ1_val_all : ∀ u ∈ U_cap ∩ unitSphere3,
      pderiv2 0 (S.hemiNormalZ2 i 1 u) 0 = -4 * y_S u / (1 + y_S u ^ 2) ^ 2 := by
    apply S.eqOn_open_inter_unitSphere3_of_regSphere3 hUcap_open
    · exact hpZ1_cd.continuousOn.mono Set.inter_subset_left
    · have hy_cont : ContinuousOn y_S (U_cap ∩ unitSphere3) :=
        hy_cd.continuousOn.mono fun u hu => by
          change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 u
          have h1 : euclidNormSq3 u = 1 := hu.2
          rw [h1]; norm_num
      exact (continuousOn_const.mul hy_cont).div
        ((continuousOn_const.add (hy_cont.pow 2)).pow 2)
        fun u _ => pow_ne_zero 2 (by positivity)
    · intro u ⟨hu_cap, hu_reg⟩
      have hu : u ∈ U_cap ∩ unitSphere3 := ⟨hu_cap, hu_reg.1⟩
      obtain ⟨hnorm_z, _, _, _, hprod⟩ := hid_all hu
      have hpos : 0 < S.hemiNormalZ2 i 0 u 0 ^ 2 + S.hemiNormalZ2 i 1 u 0 ^ 2 := by
        rw [hnorm_z, ← hP_sph u hu_reg.1]
        exact S.horizonOrbitNormSq3_pos_on_regSphere3 hu_reg
      have h0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
      have hneg : -4 * y_S u / (1 + y_S u ^ 2) ^ 2 = -(4 * y_S u / (1 + y_S u ^ 2) ^ 2) := by
        ring
      linarith
  -- Assemble all conclusions for `u ∈ U_cap ∩ unitSphere3`
  intro u hu
  obtain ⟨hnorm_z, ⟨hpY0, hpY1⟩, hddY, hkill_anti, _⟩ := hid_all hu
  have hpZ01 := hpZ1_val_all u hu
  have hpZ00 : pderiv2 0 (S.hemiNormalZ2 i 0 u) 0 = 0 := by
    have h := hkill_anti 0 0; linarith
  have hpZ11 : pderiv2 1 (S.hemiNormalZ2 i 1 u) 0 = 0 := by
    have h := hkill_anti 1 1; linarith
  have hpZ10 : pderiv2 1 (S.hemiNormalZ2 i 0 u) 0 = 4 * y_S u / (1 + y_S u ^ 2) ^ 2 := by
    have h := hkill_anti 0 1
    have hneg : -4 * y_S u / (1 + y_S u ^ 2) ^ 2 = -(4 * y_S u / (1 + y_S u ^ 2) ^ 2) := by
      ring
    linarith
  have hU_ne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
  have hden_ne : 1 + y_S u ^ 2 ≠ 0 := by positivity
  refine ⟨hnorm_z, hpY0, hpY1, hpZ00, hpZ11, hpZ01, hpZ10, ?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one]
  · rw [(hddY 0).1, hpZ01]; field_simp [hU_ne, hden_ne]; ring
  · rw [(hddY 0).2, hpZ00, mul_zero]
  · rw [(hddY 1).1, hpZ11, mul_zero]
  · rw [(hddY 1).2, hpZ10]; field_simp [hU_ne, hden_ne]; ring

/-! ### 4. Polar ergosurface transversality (`exists_transverse_collar_threshold`) -/

private lemma lip_bound_Icc_of_deriv_le {g : ℝ → ℝ} {b M : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn g (Set.Icc 0 b))
    (hdiff : ∀ t ∈ Set.Ioo 0 b, DifferentiableAt ℝ g t)
    (hbnd : ∀ t ∈ Set.Ioo 0 b, |deriv g t| ≤ M) :
    |g b - g 0| ≤ M * b := by
  obtain ⟨ξ, hξ, hsl⟩ :=
    exists_deriv_eq_slope g hb hcont (fun t ht => (hdiff t ht).differentiableWithinAt)
  have hgb : g b - g 0 = deriv g ξ * b := by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    rw [sub_zero] at hsl
    exact ((div_eq_iff hb_ne).mp hsl.symm)
  rw [hgb, abs_mul, abs_of_pos hb]
  exact mul_le_mul_of_nonneg_right (hbnd ξ hξ) (le_of_lt hb)

private lemma convex_taylor_lower_bound_Icc {φ : ℝ → ℝ} {c : ℝ}
    (hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t)
    (hdφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv φ) t)
    (hconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ deriv (deriv φ) t) :
    φ 0 + deriv φ 0 + (1 / 2 : ℝ) * c ≤ φ 1 := by
  let h : ℝ → ℝ := fun t => φ t - φ 0 - deriv φ 0 * t - (1 / 2 : ℝ) * c * t ^ 2
  let h' : ℝ → ℝ := fun t => deriv φ t - deriv φ 0 - c * t
  have hh_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have h1 := ((hφ_d t ht).hasDerivAt).sub_const (φ 0)
    have h2 : HasDerivAt (fun s : ℝ => deriv φ 0 * s) (deriv φ 0) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv φ 0)
    have h3 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * c * s ^ 2) (c * t) t := by
      have hfn : (fun s : ℝ => (1 / 2 : ℝ) * c * s ^ 2) =
          fun s : ℝ => (1 / 2 : ℝ) * c * (s * s) := by ext s; ring
      rw [hfn]
      exact (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul
        ((1 / 2 : ℝ) * c)).congr_deriv (by ring)
    exact (h1.fun_sub h2).fun_sub h3
  have hh'_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (deriv (deriv φ) t - c) t := by
    intro t ht
    have h1 := ((hdφ_d t ht).hasDerivAt).sub_const (deriv φ 0)
    have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.fun_sub h2
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    fun t ht => (hh_hd t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hsl1⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one hh_cont
    (fun t ht => hh_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hh'_cont : ContinuousOn h' (Set.Icc 0 ξ) :=
    fun t ht => (hh'_hd t ⟨ht.1, ht.2.trans (le_of_lt hξ.2)⟩).continuousAt.continuousWithinAt
  obtain ⟨η, hη, hsl2⟩ := exists_hasDerivAt_eq_slope h' (fun t => deriv (deriv φ) t - c) hξ.1
    hh'_cont (fun t ht => hh'_hd t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans (le_of_lt hξ.2)⟩)
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hh'0 : h' 0 = 0 := by dsimp only [h']; ring
  rw [hh0, sub_zero, sub_zero, div_one] at hsl1
  rw [hh'0, sub_zero, sub_zero] at hsl2
  have hη_Icc : η ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt hη.1, (le_of_lt hη.2).trans (le_of_lt hξ.2)⟩
  have hnn : 0 ≤ deriv (deriv φ) η - c := sub_nonneg.mpr (hconv η hη_Icc)
  have hh'ξ_nn : 0 ≤ h' ξ := by
    have hm := mul_nonneg hnn (le_of_lt hξ.1)
    rwa [hsl2, div_mul_cancel₀ _ (ne_of_gt hξ.1)] at hm
  have hh1_nn : 0 ≤ h 1 := by linarith [hsl1, hh'ξ_nn]
  dsimp only [h] at hh1_nn
  linarith

private lemma deriv_comp_vec3_line {G : Vec3 → ℝ} {y v : Vec3} {t : ℝ} {r : ℝ}
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball 0 r))
    (hmem : y + t • v ∈ Metric.ball (0 : Vec3) r) :
    HasDerivAt (fun s : ℝ => G (y + s • v))
      (∑ k : Fin 3, v k * pderiv3 k G (y + t • v)) t ∧
    HasDerivAt (fun s : ℝ => ∑ k : Fin 3, v k * pderiv3 k G (y + s • v))
      (∑ j : Fin 3, ∑ k : Fin 3, v j * v k * pderiv3 j (pderiv3 k G) (y + t • v)) t := by
  have hlin : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    have h1 : HasDerivAt (fun _ : ℝ => y) 0 t := hasDerivAt_const t y
    have h2 : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa [one_smul] using (hasDerivAt_id t).smul_const v
    simpa only [zero_add] using h1.fun_add h2
  have hpG_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 k G) (Metric.ball 0 r) :=
    fun k => (hG_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hG_d : DifferentiableAt ℝ G (y + t • v) :=
    ((hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hd1_raw := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • v) t hG_d.hasFDerivAt hlin
  have hd1 : HasDerivAt (fun s : ℝ => G (y + s • v))
      (∑ k : Fin 3, v k * pderiv3 k G (y + t • v)) t := by
    refine hd1_raw.congr_deriv ?_
    exact fderiv_apply_eq_sum_pderiv3 G (y + t • v) v
  have hd2_term : ∀ k : Fin 3,
      HasDerivAt (fun s : ℝ => v k * pderiv3 k G (y + s • v))
        (∑ j : Fin 3, v j * v k * pderiv3 j (pderiv3 k G) (y + t • v)) t := by
    intro k
    have hpk_d : DifferentiableAt ℝ (pderiv3 k G) (y + t • v) :=
      (((hpG_cd k).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := HasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => y + s • v) t hpk_d.hasFDerivAt hlin
    have hm := hc.const_mul (v k)
    refine hm.congr_deriv ?_
    rw [fderiv_apply_eq_sum_pderiv3 (pderiv3 k G) (y + t • v) v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hd2_sum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hd2_term k
  refine ⟨hd1, hd2_sum.congr_deriv ?_⟩
  rw [Finset.sum_comm]

private lemma polar_grad_linear_indep_alg
    {R ω₀ c₀ σ₀ M C_RF B_quad r_thresh c₁ c₂ : ℝ}
    {dF₀ dF₁ dF₂ dS₀ dS₁ dS₂ : ℝ}
    (hR_pos : 0 < R) (hω₀ : 0 < ω₀) (hc₀ : 0 < c₀) (hdS0_pos : 0 < σ₀)
    (hB_quad_def : B_quad = 1 + 16 * C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2)
    (hr_thresh_def : r_thresh = Real.sqrt ((c₀ / 4) * ω₀ ^ 2 / B_quad))
    (hR_le_rth : R ≤ r_thresh)
    (hS_grad_R : σ₀ / 2 ≤ dS₀)
    (hS_grad_1 : |dS₁| ≤ M * R)
    (hS_grad_2 : |dS₂| ≤ M * R)
    (hpF0_y : |dF₀| ≤ C_RF * R)
    (hgradF_lower : ((c₀ / 2) * ω₀ ^ 2) * R ^ 2 ≤ dF₁ ^ 2 + dF₂ ^ 2)
    (hdep0 : c₁ * dF₀ + c₂ * dS₀ = 0)
    (hdep1 : c₁ * dF₁ + c₂ * dS₁ = 0)
    (hdep2 : c₁ * dF₂ + c₂ * dS₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hσ_pos : 0 < σ₀ / 2 := half_pos hdS0_pos
  have hB_quad_pos : 0 < B_quad := by
    have hnn : 0 ≤ 16 * C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2 := by positivity
    rw [hB_quad_def]; linarith only [hnn]
  have hc₂_le : |c₂| ≤ (C_RF / (σ₀ / 2)) * R * |c₁| := by
    have heq : c₂ * dS₀ = -(c₁ * dF₀) := by linarith only [hdep0]
    have habs := congr_arg abs heq
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (lt_of_lt_of_le hσ_pos hS_grad_R)] at habs
    have h1 : |c₂| * (σ₀ / 2) ≤ |c₁| * (C_RF * R) := by
      calc
        |c₂| * (σ₀ / 2) ≤ |c₂| * dS₀ :=
          mul_le_mul_of_nonneg_left hS_grad_R (abs_nonneg c₂)
        _ = |c₁| * |dF₀| := habs
        _ ≤ |c₁| * (C_RF * R) := mul_le_mul_of_nonneg_left hpF0_y (abs_nonneg c₁)
    have h2 := (le_div_iff₀ hσ_pos).mpr h1
    exact h2.trans_eq (by ring)
  have hc₂_sq : c₂ ^ 2 ≤ ((C_RF / (σ₀ / 2)) ^ 2 * R ^ 2) * c₁ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg c₂) hc₂_le 2
    rw [sq_abs] at hsq
    calc
      c₂ ^ 2 ≤ ((C_RF / (σ₀ / 2)) * R * |c₁|) ^ 2 := hsq
      _ = ((C_RF / (σ₀ / 2)) ^ 2 * R ^ 2) * |c₁| ^ 2 := by ring
      _ = ((C_RF / (σ₀ / 2)) ^ 2 * R ^ 2) * c₁ ^ 2 := by rw [sq_abs]
  have hSx_sq : dS₁ ^ 2 + dS₂ ^ 2 ≤ 2 * M ^ 2 * R ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hS_grad_1 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hS_grad_2 2
    rw [sq_abs] at h1 h2
    have hmr : (M * R) ^ 2 = M ^ 2 * R ^ 2 := by ring
    rw [hmr] at h1 h2
    linarith only [h1, h2]
  have heq1 : c₁ * dF₁ = -(c₂ * dS₁) := by linarith only [hdep1]
  have heq2 : c₁ * dF₂ = -(c₂ * dS₂) := by linarith only [hdep2]
  have hgrad_rel : c₁ ^ 2 * (dF₁ ^ 2 + dF₂ ^ 2) = c₂ ^ 2 * (dS₁ ^ 2 + dS₂ ^ 2) := by
    calc
      c₁ ^ 2 * (dF₁ ^ 2 + dF₂ ^ 2) = (c₁ * dF₁) ^ 2 + (c₁ * dF₂) ^ 2 := by ring
      _ = (-(c₂ * dS₁)) ^ 2 + (-(c₂ * dS₂)) ^ 2 := by rw [heq1, heq2]
      _ = c₂ ^ 2 * (dS₁ ^ 2 + dS₂ ^ 2) := by ring
  have hupper :
      c₁ ^ 2 * (((c₀ / 2) * ω₀ ^ 2) * R ^ 2) ≤
      c₁ ^ 2 * (((C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) * R ^ 2) * R ^ 2) := by
    have hnn1 : 0 ≤ dS₁ ^ 2 + dS₂ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ((C_RF / (σ₀ / 2)) ^ 2 * R ^ 2) * c₁ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    calc
      c₁ ^ 2 * (((c₀ / 2) * ω₀ ^ 2) * R ^ 2)
        ≤ c₁ ^ 2 * (dF₁ ^ 2 + dF₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hgradF_lower (sq_nonneg c₁)
      _ = c₂ ^ 2 * (dS₁ ^ 2 + dS₂ ^ 2) := hgrad_rel
      _ ≤ (((C_RF / (σ₀ / 2)) ^ 2 * R ^ 2) * c₁ ^ 2) * (2 * M ^ 2 * R ^ 2) :=
          mul_le_mul hc₂_sq hSx_sq hnn1 hnn2
      _ = c₁ ^ 2 * (((C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) * R ^ 2) * R ^ 2) := by ring
  have hR_sq_le : R ^ 2 ≤ (c₀ / 4) * ω₀ ^ 2 / B_quad := by
    have h1 := pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_rth 2
    have hnn : 0 ≤ (c₀ / 4) * ω₀ ^ 2 / B_quad :=
      div_nonneg (mul_nonneg (by linarith only [hc₀]) (sq_nonneg ω₀)) (le_of_lt hB_quad_pos)
    rw [hr_thresh_def, Real.sq_sqrt hnn] at h1
    exact h1
  have hcoeff_lt :
      (C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) * R ^ 2 < (c₀ / 2) * ω₀ ^ 2 := by
    have hA_le_B : (C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) < B_quad := by
      have hrew : (C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) =
          C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2 := by
        field_simp [ne_of_gt hσ_pos]
      have hnn : 0 ≤ C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _))) (sq_nonneg _)
      have hrew2 : 16 * C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2 =
          16 * (C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2) := by ring
      rw [hB_quad_def, hrew, hrew2]
      linarith only [hnn]
    calc
      (C_RF / (σ₀ / 2)) ^ 2 * (2 * M ^ 2) * R ^ 2
        ≤ B_quad * ((c₀ / 4) * ω₀ ^ 2 / B_quad) :=
          mul_le_mul (le_of_lt hA_le_B) hR_sq_le (sq_nonneg R) (le_of_lt hB_quad_pos)
      _ = (c₀ / 4) * ω₀ ^ 2 := mul_div_cancel₀ _ (ne_of_gt hB_quad_pos)
      _ < (c₀ / 2) * ω₀ ^ 2 := by
        have hω2 := pow_pos hω₀ 2
        nlinarith only [hc₀, hω2]
  have hc₁_zero : c₁ = 0 := by
    by_contra hne
    have hc₁_pos : 0 < c₁ ^ 2 := sq_pos_of_ne_zero hne
    have hR2_pos : 0 < R ^ 2 := pow_pos hR_pos 2
    have hu1 := le_of_mul_le_mul_left hupper hc₁_pos
    have hu2 := le_of_mul_le_mul_right hu1 hR2_pos
    linarith only [hu2, hcoeff_lt]
  have hc₂_zero : c₂ = 0 := by
    rw [hc₁_zero, abs_zero, mul_zero] at hc₂_le
    exact abs_nonpos_iff.mp hc₂_le
  exact ⟨hc₁_zero, hc₂_zero⟩

private lemma polar_chart_linear_indep_of_convex
    {F S_fn : Vec3 → ℝ} {r₀ ω₀ c₀ : ℝ}
    (hr₀ : 0 < r₀) (hω₀ : 0 < ω₀) (hc₀ : 0 < c₀)
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball 0 r₀))
    (hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_fn (Metric.ball 0 r₀))
    (hF0 : F 0 = 0)
    (hdF0 : ∀ k : Fin 3, pderiv3 k F 0 = 0)
    (hddF0 : ∀ a b : Fin 2,
      pderiv3 a.succ (pderiv3 b.succ F) 0 = if a = b then 2 * ω₀ ^ 2 else 0)
    (hS_hor : ∀ x₀ x₁ : ℝ, (![0, x₀, x₁] : Vec3) ∈ Metric.ball 0 r₀ → S_fn ![0, x₀, x₁] = 0)
    (hdS0_pos : 0 < pderiv3 0 S_fn 0)
    {δ_s : ℝ} {y_ax : ℝ → Vec3}
    (hδ_s : 0 < δ_s)
    (hy_ax_cont : ContinuousOn y_ax (Set.Icc 0 δ_s))
    (hy_ax_0 : y_ax 0 = 0)
    (hy_ax_hd : HasDerivAt y_ax (basisVec3 0) 0)
    (hy_ax_neg : ∀ s ∈ Set.Ioo 0 δ_s,
      y_ax s ∈ Metric.ball (0 : Vec3) r₀ ∧ F (y_ax s) ≤ -c₀ * s ^ 2) :
    ∃ r_star : ℝ,
      0 < r_star ∧ r_star < r₀ ∧
      ∀ y ∈ Metric.ball (0 : Vec3) r_star,
        0 < y 0 → F y = 0 →
        ∀ c₁ c₂ : ℝ,
          (∀ k : Fin 3, c₁ * pderiv3 k F y + c₂ * pderiv3 k S_fn y = 0) →
          c₁ = 0 ∧ c₂ = 0 := by
  let B₀ : Set Vec3 := Metric.ball (0 : Vec3) r₀
  have h0_B₀ : (0 : Vec3) ∈ B₀ := Metric.mem_ball_self hr₀
  have hpF_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 k F) B₀ :=
    fun k => (hF_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hppF_cd : ∀ j k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 j (pderiv3 k F)) B₀ :=
    fun j k => ((hpF_cd k).fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hpS_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 k S_fn) B₀ :=
    fun k => (hS_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hppS_cd : ∀ j k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 j (pderiv3 k S_fn)) B₀ :=
    fun j k => ((hpS_cd k).fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  let σ₀ : ℝ := pderiv3 0 S_fn 0
  -- Choose radius `0 < r₁ < r₀ / 2` on which the transverse Hessian is `≥ ω²` and `∂₀ S_fn ≥ σ₀ / 2`
  have hev_box : ∀ᶠ y : Vec3 in nhds (0 : Vec3),
      (∀ a b : Fin 2,
        |pderiv3 a.succ (pderiv3 b.succ F) y - (if a = b then 2 * ω₀ ^ 2 else 0)| < ω₀ ^ 2 / 4) ∧
      σ₀ / 2 < pderiv3 0 S_fn y := by
    have hB_nhds : B₀ ∈ nhds (0 : Vec3) := Metric.isOpen_ball.mem_nhds h0_B₀
    have hH_ev : ∀ a b : Fin 2, ∀ᶠ y : Vec3 in nhds (0 : Vec3),
        |pderiv3 a.succ (pderiv3 b.succ F) y - (if a = b then 2 * ω₀ ^ 2 else 0)| < ω₀ ^ 2 / 4 := by
      intro a b
      have hc : ContinuousAt
          (fun y => |pderiv3 a.succ (pderiv3 b.succ F) y - (if a = b then 2 * ω₀ ^ 2 else 0)|) 0 :=
        (((hppF_cd a.succ b.succ).continuousOn.continuousAt hB_nhds).sub continuousAt_const).abs
      have h0_val : |pderiv3 a.succ (pderiv3 b.succ F) 0 - (if a = b then 2 * ω₀ ^ 2 else 0)| <
          ω₀ ^ 2 / 4 := by
        rw [hddF0 a b, sub_self, abs_zero]
        positivity
      exact hc.eventually (gt_mem_nhds h0_val)
    have hS_ev : ∀ᶠ y : Vec3 in nhds (0 : Vec3), σ₀ / 2 < pderiv3 0 S_fn y :=
      ((hpS_cd 0).continuousOn.continuousAt hB_nhds).eventually
        (lt_mem_nhds (half_lt_self hdS0_pos))
    filter_upwards [hH_ev 0 0, hH_ev 0 1, hH_ev 1 0, hH_ev 1 1, hS_ev] with y h00 h01 h10 h11 hSy
    refine ⟨fun a b => ?_, hSy⟩
    fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  obtain ⟨r_raw, hr_raw_pos, hr_raw_sub⟩ := Metric.eventually_nhds_iff.mp hev_box
  let r₁ : ℝ := min (r_raw / 2) (r₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr_raw_pos) (half_pos hr₀)
  have hr₁_lt_r₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
  have hr₁_lt_raw : r₁ < r_raw := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_raw_pos)
  let K₁ : Set Vec3 := Metric.closedBall (0 : Vec3) r₁
  have hK₁_cpt : IsCompact K₁ := isCompact_closedBall (0 : Vec3) r₁
  have hK₁_sub_B₀ : K₁ ⊆ B₀ :=
    Metric.closedBall_subset_ball hr₁_lt_r₀
  have hK₁_props : ∀ y ∈ K₁,
      (∀ a b : Fin 2,
        |pderiv3 a.succ (pderiv3 b.succ F) y - (if a = b then 2 * ω₀ ^ 2 else 0)| ≤ ω₀ ^ 2 / 4) ∧
      σ₀ / 2 ≤ pderiv3 0 S_fn y := by
    intro y hy
    have hd : dist y 0 < r_raw := lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hr₁_lt_raw
    obtain ⟨h1, h2⟩ := hr_raw_sub hd
    exact ⟨fun a b => le_of_lt (h1 a b), le_of_lt h2⟩
  have hK₁_hess : ∀ y ∈ K₁, ∀ v₀ v₁ : ℝ,
      ω₀ ^ 2 * (v₀ ^ 2 + v₁ ^ 2) ≤
        v₀ * v₀ * pderiv3 1 (pderiv3 1 F) y +
        v₀ * v₁ * pderiv3 1 (pderiv3 2 F) y +
        v₁ * v₀ * pderiv3 2 (pderiv3 1 F) y +
        v₁ * v₁ * pderiv3 2 (pderiv3 2 F) y := by
    intro y hy v₀ v₁
    have h := (hK₁_props y hy).1
    have h00 := abs_le.mp (by simpa using h 0 0)
    have h01 := abs_le.mp (by simpa using h 0 1)
    have h10 := abs_le.mp (by simpa using h 1 0)
    have h11 := abs_le.mp (by simpa using h 1 1)
    have hcs : -(v₀ ^ 2 + v₁ ^ 2) ≤ 2 * v₀ * v₁ ∧ 2 * v₀ * v₁ ≤ v₀ ^ 2 + v₁ ^ 2 :=
      ⟨by nlinarith [sq_nonneg (v₀ + v₁)], by nlinarith [sq_nonneg (v₀ - v₁)]⟩
    nlinarith [h00.1, h01.1, h01.2, h10.1, h10.2, h11.1, sq_nonneg v₀, sq_nonneg v₁,
      sq_nonneg (v₀ - v₁), sq_nonneg (v₀ + v₁)]
  -- Uniform `C²` bound `M ≥ 1` on `K₁`
  let Φ_M : Vec3 → ℝ := fun y =>
    1 + (∑ j : Fin 3, ∑ k : Fin 3,
      (|pderiv3 j (pderiv3 k F) y| + |pderiv3 j (pderiv3 k S_fn) y|))
  have hΦ_M_cont : ContinuousOn Φ_M K₁ :=
    continuousOn_const.add <|
      continuousOn_finsetSum Finset.univ fun j _ =>
        continuousOn_finsetSum Finset.univ fun k _ =>
          (((hppF_cd j k).continuousOn.mono hK₁_sub_B₀).abs).add
            (((hppS_cd j k).continuousOn.mono hK₁_sub_B₀).abs)
  obtain ⟨y_max, hy_max_K₁, hy_max_ge⟩ :=
    hK₁_cpt.exists_isMaxOn ⟨0, Metric.mem_closedBall_self (le_of_lt hr₁_pos)⟩ hΦ_M_cont
  let M : ℝ := Φ_M y_max
  have hM_ge_one : 1 ≤ M := by
    have hnn : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3,
        (|pderiv3 j (pderiv3 k F) y_max| + |pderiv3 j (pderiv3 k S_fn) y_max|) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)
    dsimp only [M, Φ_M]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_bnd : ∀ y ∈ K₁, ∀ j k : Fin 3,
      |pderiv3 j (pderiv3 k F) y| ≤ M ∧ |pderiv3 j (pderiv3 k S_fn) y| ≤ M := by
    intro y hy j₀ k₀
    have hle : Φ_M y ≤ M := hy_max_ge hy
    have hterm : |pderiv3 j₀ (pderiv3 k₀ F) y| + |pderiv3 j₀ (pderiv3 k₀ S_fn) y| ≤
        ∑ j : Fin 3, ∑ k : Fin 3,
          (|pderiv3 j (pderiv3 k F) y| + |pderiv3 j (pderiv3 k S_fn) y|) := by
      have h1 : |pderiv3 j₀ (pderiv3 k₀ F) y| + |pderiv3 j₀ (pderiv3 k₀ S_fn) y| ≤
          ∑ k : Fin 3, (|pderiv3 j₀ (pderiv3 k F) y| + |pderiv3 j₀ (pderiv3 k S_fn) y|) :=
        Finset.single_le_sum
          (f := fun k : Fin 3 => |pderiv3 j₀ (pderiv3 k F) y| + |pderiv3 j₀ (pderiv3 k S_fn) y|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ k₀)
      exact h1.trans <| Finset.single_le_sum
        (f := fun j : Fin 3 =>
          ∑ k : Fin 3, (|pderiv3 j (pderiv3 k F) y| + |pderiv3 j (pderiv3 k S_fn) y|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ j₀)
    have ha := abs_nonneg (pderiv3 j₀ (pderiv3 k₀ F) y)
    have hb := abs_nonneg (pderiv3 j₀ (pderiv3 k₀ S_fn) y)
    dsimp only [Φ_M] at hle
    exact ⟨by linarith, by linarith⟩
  --Vanishing of tangential `Σ` derivatives on `{y 0 = 0} ∩ B₀`
  have hpS_hor : ∀ x₀ x₁ : ℝ, (![0, x₀, x₁] : Vec3) ∈ B₀ →
      pderiv3 1 S_fn ![0, x₀, x₁] = 0 ∧ pderiv3 2 S_fn ![0, x₀, x₁] = 0 := by
    intro x₀ x₁ hx
    have h1 : ∀ a : Fin 2, pderiv3 a.succ S_fn ![0, x₀, x₁] = 0 := by
      intro a
      have hpt0 : (![0, x₀, x₁] + (0 : ℝ) • basisVec3 a.succ : Vec3) ∈ Metric.ball 0 r₀ := by
        rw [zero_smul, add_zero]; exact hx
      have hd1 := (deriv_comp_vec3_line hS_cd
        (y := ![0, x₀, x₁]) (v := basisVec3 a.succ) (t := 0) hpt0).1
      simp only [zero_smul, add_zero] at hd1
      have hsum_eq : (∑ k : Fin 3, basisVec3 a.succ k * pderiv3 k S_fn ![0, x₀, x₁]) =
          pderiv3 a.succ S_fn ![0, x₀, x₁] := by
        fin_cases a <;> simp [basisVec3]
      rw [hsum_eq] at hd1
      let γ_a : ℝ → Vec3 := fun s => ![0, x₀, x₁] + s • basisVec3 a.succ
      have hγ_c : Continuous γ_a := continuous_const.add (continuous_id.smul continuous_const)
      have hpre : γ_a ⁻¹' B₀ ∈ nhds (0 : ℝ) :=
        hγ_c.continuousAt.preimage_mem_nhds
          (by
            have h0 : γ_a 0 = ![0, x₀, x₁] := by simp [γ_a]
            rw [h0]; exact Metric.isOpen_ball.mem_nhds hx)
      have hev0 : (fun s : ℝ => S_fn (γ_a s)) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
        filter_upwards [hpre] with s hs
        have hγ0 : γ_a s 0 = 0 := by
          change (![0, x₀, x₁] : Vec3) 0 + s * basisVec3 a.succ 0 = 0
          fin_cases a <;> simp [basisVec3]
        have hγ_form : γ_a s = ![0, γ_a s 1, γ_a s 2] := by
          ext k; fin_cases k
          · exact hγ0
          · rfl
          · rfl
        have hs' : (![0, γ_a s 1, γ_a s 2] : Vec3) ∈ B₀ := by
          change γ_a s ∈ B₀ at hs
          rwa [hγ_form] at hs
        rw [hγ_form]
        exact hS_hor _ _ hs'
      exact hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
    exact ⟨h1 0, h1 1⟩
  -- Axis curve IVT window `[0, s_*]` producing `x_ax(R)` with `F ![R, x_ax₁, x_ax₂] ≤ -(c₀/4) R²`
  have hy_ax_0_hd : HasDerivAt (fun s : ℝ => y_ax s 0) 1 0 := by
    have hc := ((coordCLM3 0).hasFDerivAt.comp 0 hy_ax_hd.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun s : ℝ => y_ax s 0) _ 0 at hc
    simpa [coordCLM3, basisVec3] using hc
  have hev_ax : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      s < δ_s ∧ y_ax s ∈ Metric.ball (0 : Vec3) (r₁ / 3) ∧
      (1 / 2 : ℝ) * s < y_ax s 0 ∧ y_ax s 0 < 2 * s := by
    have hlt_δ : ∀ᶠ s : ℝ in nhds (0 : ℝ), s < δ_s :=
      continuousAt_id.eventually (gt_mem_nhds hδ_s)
    have hball : ∀ᶠ s : ℝ in nhds (0 : ℝ), y_ax s ∈ Metric.ball (0 : Vec3) (r₁ / 3) :=
      hy_ax_hd.continuousAt.eventually
        (by
          rw [hy_ax_0]
          exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have hsl := hy_ax_0_hd.tendsto_slope_zero_right
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt_δ,
      nhdsWithin_le_nhds hball, hsl] with s (hs_pos : 0 < s) hs_δ hs_b hs_sl
    have hsl1 : (1 / 2 : ℝ) < s⁻¹ * (y_ax s 0 - y_ax 0 0) := by
      simpa [zero_add, smul_eq_mul] using hs_sl.1
    have hsl2 : s⁻¹ * (y_ax s 0 - y_ax 0 0) < 2 := by
      simpa [zero_add, smul_eq_mul] using hs_sl.2
    have hy00 : y_ax 0 0 = 0 := by rw [hy_ax_0]; rfl
    rw [hy00, sub_zero] at hsl1 hsl2
    have hm1 := mul_lt_mul_of_pos_left hsl1 hs_pos
    have hm2 := mul_lt_mul_of_pos_left hsl2 hs_pos
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs_pos), one_mul] at hm1 hm2
    exact ⟨hs_δ, hs_b, by linarith only [hm1], by linarith only [hm2]⟩
  obtain ⟨s₁, hs₁_pos, hs₁_sub⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_ax)
  let s_star : ℝ := s₁ / 2
  have hs_star_pos : 0 < s_star := half_pos hs₁_pos
  have hs_star_mem : dist s_star 0 < s₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_star_pos]
    exact half_lt_self hs₁_pos
  have hs_star_props := hs₁_sub hs_star_mem hs_star_pos
  let R_top : ℝ := y_ax s_star 0
  have hR_top_pos : 0 < R_top := lt_trans (by positivity) hs_star_props.2.2.1
  have hex_x_ax : ∀ R : ℝ, 0 < R → R ≤ R_top →
      ∃ x_ax₁ x_ax₂ : ℝ,
        |x_ax₁| < r₁ / 3 ∧ |x_ax₂| < r₁ / 3 ∧
        F ![R, x_ax₁, x_ax₂] ≤ -(c₀ / 4) * R ^ 2 := by
    intro R hR_pos hR_le
    have hcont0 : ContinuousOn (fun s : ℝ => y_ax s 0) (Set.Icc 0 s_star) :=
      ((coordCLM3 0).continuous.comp_continuousOn hy_ax_cont).mono fun s hs =>
        ⟨hs.1, hs.2.trans (le_of_lt hs_star_props.1)⟩
    have hy00 : y_ax 0 0 = 0 := by rw [hy_ax_0]; rfl
    have hR_in : R ∈ Set.Icc (y_ax 0 0) (y_ax s_star 0) := by
      rw [hy00]; exact ⟨le_of_lt hR_pos, hR_le⟩
    obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (le_of_lt hs_star_pos) hcont0 hR_in
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_Icc.1 with rfl | hlt
      · linarith
      · exact hlt
    have hs_dist : dist s 0 < s₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt hs_Icc.2 (half_lt_self hs₁_pos)
    obtain ⟨hs_lt_δ, hs_ball, _, hs_upper⟩ := hs₁_sub hs_dist hs_pos
    have hneg := (hy_ax_neg s ⟨hs_pos, hs_lt_δ⟩).2
    have hvec_eq : y_ax s = ![R, y_ax s 1, y_ax s 2] := by
      ext k; fin_cases k
      · exact hs_eq
      · rfl
      · rfl
    have hnorm_lt : ‖y_ax s‖ < r₁ / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hs_ball
    have hc1 : |y_ax s 1| < r₁ / 3 :=
      lt_of_le_of_lt (norm_le_pi_norm (y_ax s) 1) hnorm_lt
    have hc2 : |y_ax s 2| < r₁ / 3 :=
      lt_of_le_of_lt (norm_le_pi_norm (y_ax s) 2) hnorm_lt
    refine ⟨y_ax s 1, y_ax s 2, hc1, hc2, ?_⟩
    rw [← hvec_eq]
    have hs_eq' : y_ax s 0 = R := hs_eq
    have hs_ge : R / 2 ≤ s := by linarith only [hs_eq', hs_upper]
    have hsq_ge : (R / 2) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_ge 2
    nlinarith only [hneg, hsq_ge, hc₀]
  -- Choose final threshold `r_star`
  let K_lip : ℝ := 2 + 10 * M / ω₀ ^ 2
  let C_RF : ℝ := M * (1 + K_lip)
  let B_quad : ℝ := 1 + 16 * C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2
  let r_thresh : ℝ := Real.sqrt ((c₀ / 4) * ω₀ ^ 2 / B_quad)
  have hB_quad_pos : 0 < B_quad := by
    have : 0 ≤ 16 * C_RF ^ 2 * (2 * M ^ 2) / (σ₀ / 2) ^ 2 := by positivity
    dsimp only [B_quad]; linarith
  have hr_thresh_pos : 0 < r_thresh :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by positivity) (pow_pos hω₀ 2)) hB_quad_pos)
  let r_star : ℝ := min (min (r₁ / 3) R_top) r_thresh
  have hr_star_pos : 0 < r_star :=
    lt_min (lt_min (by positivity) hR_top_pos) hr_thresh_pos
  have hr_star_lt_r₀ : r_star < r₀ := by
    have hle1 : r_star ≤ r₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hr₁_pos, hr₁_lt_r₀]
  refine ⟨r_star, hr_star_pos, hr_star_lt_r₀, ?_⟩
  intro y hy_ball hR_pos hFy_zero c₁ c₂ hlin_dep
  let R : ℝ := y 0
  let x₀ : ℝ := y 1
  let x₁ : ℝ := y 2
  have hy_eq : y = ![R, x₀, x₁] := by
    ext k; fin_cases k <;> rfl
  have hnorm_y : ‖y‖ < r_star := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hcoord_lt : ∀ k : Fin 3, |y k| < r_star :=
    fun k => lt_of_le_of_lt (norm_le_pi_norm y k) hnorm_y
  have hr_star_le_r13 : r_star ≤ r₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_star_le_Rtop : r_star ≤ R_top := (min_le_left _ _).trans (min_le_right _ _)
  have hr_star_le_rth : r_star ≤ r_thresh := min_le_right _ _
  have hR_lt_r13 : R < r₁ / 3 := by
    have h := (hcoord_lt 0).trans_le hr_star_le_r13
    rwa [show y 0 = R from rfl, abs_of_pos hR_pos] at h
  have hx₀_lt_r13 : |x₀| < r₁ / 3 := (hcoord_lt 1).trans_le hr_star_le_r13
  have hx₁_lt_r13 : |x₁| < r₁ / 3 := (hcoord_lt 2).trans_le hr_star_le_r13
  have hR_le_Rtop : R ≤ R_top := by
    have h := le_of_lt ((hcoord_lt 0).trans_le hr_star_le_Rtop)
    rwa [show y 0 = R from rfl, abs_of_pos hR_pos] at h
  have hR_le_rth : R ≤ r_thresh := by
    have h := le_of_lt ((hcoord_lt 0).trans_le hr_star_le_rth)
    rwa [show y 0 = R from rfl, abs_of_pos hR_pos] at h
  -- Helper: any `![a, b, c]` with `|a|, |b|, |c| ≤ r₁` lies in `K₁` (hence in `B₀`)
  have hmem_K₁ : ∀ a b c : ℝ, |a| ≤ r₁ → |b| ≤ r₁ → |c| ≤ r₁ → (![a, b, c] : Vec3) ∈ K₁ := by
    intro a b c ha hb hc
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg (le_of_lt hr₁_pos)]
    intro k; fin_cases k <;> simpa [Real.norm_eq_abs]
  have hy_K₁ : y ∈ K₁ := by
    rw [hy_eq]
    exact hmem_K₁ R x₀ x₁ (by rw [abs_of_pos hR_pos]; linarith) (by linarith) (by linarith)
  -- Step A: `|pderiv3 1 S_fn y| ≤ M * R` and `|pderiv3 2 S_fn y| ≤ M * R`, while `pderiv3 0 S_fn y ≥ σ₀ / 2`
  have hS_grad_R : σ₀ / 2 ≤ pderiv3 0 S_fn y := (hK₁_props y hy_K₁).2
  have hS_grad_x : ∀ a : Fin 2, |pderiv3 a.succ S_fn y| ≤ M * R := by
    intro a
    let g_a : ℝ → ℝ := fun t => pderiv3 a.succ S_fn ![t, x₀, x₁]
    have hg0 : g_a 0 = 0 := by
      have h0_in : (![0, x₀, x₁] : Vec3) ∈ B₀ :=
        hK₁_sub_B₀ (hmem_K₁ 0 x₀ x₁ (by simp [le_of_lt hr₁_pos]) (by linarith) (by linarith))
      fin_cases a
      · exact (hpS_hor x₀ x₁ h0_in).1
      · exact (hpS_hor x₀ x₁ h0_in).2
    have hpt_K₁ : ∀ t ∈ Set.Icc 0 R, (![t, x₀, x₁] : Vec3) ∈ K₁ := fun t ht =>
      hmem_K₁ t x₀ x₁ (by rw [abs_of_nonneg ht.1]; linarith [ht.2]) (by linarith) (by linarith)
    have hga_hd : ∀ t ∈ Set.Icc 0 R,
        HasDerivAt g_a (pderiv3 0 (pderiv3 a.succ S_fn) ![t, x₀, x₁]) t := by
      intro t ht
      have hpt_B₀ : (![0, x₀, x₁] + t • basisVec3 0 : Vec3) ∈ B₀ := by
        have heq : (![0, x₀, x₁] + t • basisVec3 0 : Vec3) = ![t, x₀, x₁] := by
          ext k; fin_cases k <;> simp [basisVec3]
        rw [heq]; exact hK₁_sub_B₀ (hpt_K₁ t ht)
      have hd := (deriv_comp_vec3_line (hpS_cd a.succ)
        (y := ![0, x₀, x₁]) (v := basisVec3 0) (t := t) hpt_B₀).1
      have hfn : (fun s : ℝ => pderiv3 a.succ S_fn (![0, x₀, x₁] + s • basisVec3 0)) = g_a := by
        ext s; congr 1; ext k; fin_cases k <;> simp [basisVec3]
      have hval : (∑ k : Fin 3, basisVec3 0 k *
          pderiv3 k (pderiv3 a.succ S_fn) (![0, x₀, x₁] + t • basisVec3 0)) =
          pderiv3 0 (pderiv3 a.succ S_fn) ![t, x₀, x₁] := by
        have heq : (![0, x₀, x₁] + t • basisVec3 0 : Vec3) = ![t, x₀, x₁] := by
          ext k; fin_cases k <;> simp [basisVec3]
        rw [heq]; simp [basisVec3]
      rw [hfn, hval] at hd
      exact hd
    have hlip := lip_bound_Icc_of_deriv_le hR_pos
      (fun t ht => (hga_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hga_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt)
      (fun t ht => by
        rw [(hga_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        exact (hM_bnd ![t, x₀, x₁] (hpt_K₁ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) 0 a.succ).2)
    rw [hg0, sub_zero] at hlip
    dsimp only [g_a] at hlip
    rwa [← hy_eq] at hlip
  -- Step B: Bounds on `|pderiv3 k F ![R, 0, 0]|`, `|F ![R, 0, 0]|`, and `|pderiv3 0 F y|`
  have hpF_R0 : ∀ k : Fin 3, |pderiv3 k F ![R, 0, 0]| ≤ M * R := by
    intro k
    let g_k : ℝ → ℝ := fun t => pderiv3 k F ![t, 0, 0]
    have hpt_K₁ : ∀ t ∈ Set.Icc 0 R, (![t, 0, 0] : Vec3) ∈ K₁ := fun t ht =>
      hmem_K₁ t 0 0 (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
        (by simp [le_of_lt hr₁_pos]) (by simp [le_of_lt hr₁_pos])
    have hgk_hd : ∀ t ∈ Set.Icc 0 R,
        HasDerivAt g_k (pderiv3 0 (pderiv3 k F) ![t, 0, 0]) t := by
      intro t ht
      have heq_t : ((0 : Vec3) + t • basisVec3 0) = ![t, 0, 0] := by
        ext j; fin_cases j <;> simp [basisVec3]
      have hpt_B₀ : ((0 : Vec3) + t • basisVec3 0) ∈ B₀ := by
        rw [heq_t]; exact hK₁_sub_B₀ (hpt_K₁ t ht)
      have hd := (deriv_comp_vec3_line (hpF_cd k) (y := 0) (v := basisVec3 0) (t := t) hpt_B₀).1
      have hfn : (fun s : ℝ => pderiv3 k F ((0 : Vec3) + s • basisVec3 0)) = g_k := by
        ext s; congr 1; ext j; fin_cases j <;> simp [basisVec3]
      rw [hfn, heq_t] at hd
      simpa [basisVec3, Fin.sum_univ_three] using hd
    have hgk0 : g_k 0 = 0 := by
      have h00 : (![0, 0, 0] : Vec3) = 0 := by ext j; fin_cases j <;> rfl
      dsimp only [g_k]; rw [h00]; exact hdF0 k
    have hlip := lip_bound_Icc_of_deriv_le hR_pos
      (fun t ht => (hgk_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgk_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt)
      (fun t ht => by
        rw [(hgk_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        exact (hM_bnd ![t, 0, 0] (hpt_K₁ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) 0 k).1)
    rwa [hgk0, sub_zero] at hlip
  have hF_R0 : |F ![R, 0, 0]| ≤ M * R ^ 2 := by
    let g_F : ℝ → ℝ := fun t => F ![t, 0, 0]
    have hpt_K₁ : ∀ t ∈ Set.Icc 0 R, (![t, 0, 0] : Vec3) ∈ K₁ := fun t ht =>
      hmem_K₁ t 0 0 (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
        (by simp [le_of_lt hr₁_pos]) (by simp [le_of_lt hr₁_pos])
    have hgF_hd : ∀ t ∈ Set.Icc 0 R, HasDerivAt g_F (pderiv3 0 F ![t, 0, 0]) t := by
      intro t ht
      have heq_t : ((0 : Vec3) + t • basisVec3 0) = ![t, 0, 0] := by
        ext j; fin_cases j <;> simp [basisVec3]
      have hpt_B₀ : ((0 : Vec3) + t • basisVec3 0) ∈ B₀ := by
        rw [heq_t]; exact hK₁_sub_B₀ (hpt_K₁ t ht)
      have hd := (deriv_comp_vec3_line hF_cd (y := 0) (v := basisVec3 0) (t := t) hpt_B₀).1
      have hfn : (fun s : ℝ => F ((0 : Vec3) + s • basisVec3 0)) = g_F := by
        ext s; congr 1; ext j; fin_cases j <;> simp [basisVec3]
      rw [hfn, heq_t] at hd
      simpa [basisVec3, Fin.sum_univ_three] using hd
    have hgF0 : g_F 0 = 0 := by
      have h00 : (![0, 0, 0] : Vec3) = 0 := by ext j; fin_cases j <;> rfl
      dsimp only [g_F]; rw [h00]; exact hF0
    -- For every `t ∈ (0, R)`, `|pderiv3 0 F ![t, 0, 0]| ≤ M * R` as well
    have hbnd_t : ∀ t ∈ Set.Ioo 0 R, |pderiv3 0 F ![t, 0, 0]| ≤ M * R := by
      intro t ht
      let g₀ : ℝ → ℝ := fun s => pderiv3 0 F ![s, 0, 0]
      have hg₀_hd : ∀ s ∈ Set.Icc 0 t, HasDerivAt g₀ (pderiv3 0 (pderiv3 0 F) ![s, 0, 0]) s := by
        intro s hs
        have heq_s : ((0 : Vec3) + s • basisVec3 0) = ![s, 0, 0] := by
          ext j; fin_cases j <;> simp [basisVec3]
        have hpt_B₀ : ((0 : Vec3) + s • basisVec3 0) ∈ B₀ := by
          rw [heq_s]; exact hK₁_sub_B₀ (hpt_K₁ s ⟨hs.1, hs.2.trans (le_of_lt ht.2)⟩)
        have hd := (deriv_comp_vec3_line (hpF_cd 0) (y := 0) (v := basisVec3 0) (t := s) hpt_B₀).1
        have hfn : (fun u : ℝ => pderiv3 0 F ((0 : Vec3) + u • basisVec3 0)) = g₀ := by
          ext u; congr 1; ext j; fin_cases j <;> simp [basisVec3]
        rw [hfn, heq_s] at hd
        simpa [basisVec3, Fin.sum_univ_three] using hd
      have hg₀0 : g₀ 0 = 0 := by
        have h00 : (![0, 0, 0] : Vec3) = 0 := by ext j; fin_cases j <;> rfl
        dsimp only [g₀]; rw [h00]; exact hdF0 0
      have hl := lip_bound_Icc_of_deriv_le ht.1
        (fun s hs => (hg₀_hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg₀_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).differentiableAt)
        (fun s hs => by
          rw [(hg₀_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
          exact (hM_bnd ![s, 0, 0]
            (hpt_K₁ s ⟨le_of_lt hs.1, (le_of_lt hs.2).trans (le_of_lt ht.2)⟩) 0 0).1)
      rw [hg₀0, sub_zero] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (le_of_lt ht.2) (le_of_lt hM_pos))
    have hlip := lip_bound_Icc_of_deriv_le hR_pos
      (fun t ht => (hgF_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgF_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt)
      (fun t ht => by
        rw [(hgF_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        exact hbnd_t t ht)
    rw [hgF0, sub_zero] at hlip
    calc |F ![R, 0, 0]| ≤ (M * R) * R := hlip
      _ = M * R ^ 2 := by ring
  -- Step C: Convexity along `t ↦ ![R, t * x₀, t * x₁]` bounds `|x₀| + |x₁| ≤ K_lip * R`, hence `|pderiv3 0 F y| ≤ C_RF * R`
  have hx_lip : |x₀| + |x₁| ≤ K_lip * R := by
    let ψ : ℝ → ℝ := fun t => F (![R, 0, 0] + t • ![0, x₀, x₁])
    have hseg_K₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (![R, 0, 0] + t • ![0, x₀, x₁] : Vec3) ∈ K₁ := by
      intro t ht
      have heq : (![R, 0, 0] + t • ![0, x₀, x₁] : Vec3) = ![R, t * x₀, t * x₁] := by
        ext k; fin_cases k <;> simp
      rw [heq]
      refine hmem_K₁ R (t * x₀) (t * x₁) (by rw [abs_of_pos hR_pos]; linarith) ?_ ?_
      · rw [abs_mul, abs_of_nonneg ht.1]
        have h1 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x₀)
        linarith only [h1, hx₀_lt_r13, hr₁_pos]
      · rw [abs_mul, abs_of_nonneg ht.1]
        have h1 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x₁)
        linarith only [h1, hx₁_lt_r13, hr₁_pos]
    have hψ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ
          (x₀ * pderiv3 1 F (![R, 0, 0] + t • ![0, x₀, x₁]) +
           x₁ * pderiv3 2 F (![R, 0, 0] + t • ![0, x₀, x₁])) t ∧
        HasDerivAt
          (fun s : ℝ =>
            x₀ * pderiv3 1 F (![R, 0, 0] + s • ![0, x₀, x₁]) +
            x₁ * pderiv3 2 F (![R, 0, 0] + s • ![0, x₀, x₁]))
          (x₀ * x₀ * pderiv3 1 (pderiv3 1 F) (![R, 0, 0] + t • ![0, x₀, x₁]) +
           x₀ * x₁ * pderiv3 1 (pderiv3 2 F) (![R, 0, 0] + t • ![0, x₀, x₁]) +
           x₁ * x₀ * pderiv3 2 (pderiv3 1 F) (![R, 0, 0] + t • ![0, x₀, x₁]) +
           x₁ * x₁ * pderiv3 2 (pderiv3 2 F) (![R, 0, 0] + t • ![0, x₀, x₁])) t := by
      intro t ht
      obtain ⟨hd1, hd2⟩ := deriv_comp_vec3_line hF_cd
        (y := ![R, 0, 0]) (v := ![0, x₀, x₁]) (t := t) (hK₁_sub_B₀ (hseg_K₁ t ht))
      have hs1 : ∀ s : ℝ,
          (∑ k : Fin 3, (![0, x₀, x₁] : Vec3) k *
            pderiv3 k F (![R, 0, 0] + s • ![0, x₀, x₁])) =
          x₀ * pderiv3 1 F (![R, 0, 0] + s • ![0, x₀, x₁]) +
          x₁ * pderiv3 2 F (![R, 0, 0] + s • ![0, x₀, x₁]) := by
        intro s; simp [Fin.sum_univ_three]
      simp_rw [hs1] at hd1 hd2
      refine ⟨hd1, hd2.congr_deriv ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    -- Also `deriv ψ = fun s => x₀ * pderiv3 1 F ... + x₁ * pderiv3 2 F ...` on a neighborhood of `[0, 1]`
    have hseg_ev : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv ψ =ᶠ[nhds t]
          fun s : ℝ =>
            x₀ * pderiv3 1 F (![R, 0, 0] + s • ![0, x₀, x₁]) +
            x₁ * pderiv3 2 F (![R, 0, 0] + s • ![0, x₀, x₁]) := by
      intro t ht
      have hγ_c : Continuous (fun s : ℝ => (![R, 0, 0] + s • ![0, x₀, x₁] : Vec3)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun s : ℝ => (![R, 0, 0] + s • ![0, x₀, x₁] : Vec3)) ⁻¹' B₀ ∈ nhds t :=
        hγ_c.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (hK₁_sub_B₀ (hseg_K₁ t ht)))
      filter_upwards [hpre] with s hs
      have hd := (deriv_comp_vec3_line hF_cd (y := ![R, 0, 0]) (v := ![0, x₀, x₁]) (t := s) hs).1
      rw [hd.deriv]
      simp [Fin.sum_univ_three]
    have hconv := convex_taylor_lower_bound_Icc
      (φ := ψ) (c := ω₀ ^ 2 * (x₀ ^ 2 + x₁ ^ 2))
      (fun t ht => (hψ_d t ht).1.differentiableAt)
      (fun t ht => ((hψ_d t ht).2.congr_of_eventuallyEq (hseg_ev t ht)).differentiableAt)
      (fun t ht => by
        rw [((hψ_d t ht).2.congr_of_eventuallyEq (hseg_ev t ht)).deriv]
        exact hK₁_hess _ (hseg_K₁ t ht) x₀ x₁)
    have hψ0 : ψ 0 = F ![R, 0, 0] := by simp [ψ]
    have hψ1 : ψ 1 = 0 := by
      have heq1 : (![R, 0, 0] + (1 : ℝ) • ![0, x₀, x₁] : Vec3) = y := by
        rw [hy_eq]; ext k; fin_cases k <;> simp
      dsimp only [ψ]; rw [heq1, hFy_zero]
    have hdψ0 : deriv ψ 0 = x₀ * pderiv3 1 F ![R, 0, 0] + x₁ * pderiv3 2 F ![R, 0, 0] := by
      have h := (hψ_d 0 ⟨le_rfl, zero_le_one⟩).1.deriv
      simpa using h
    rw [hψ0, hψ1, hdψ0] at hconv
    have hF0_ge : -(M * R ^ 2) ≤ F ![R, 0, 0] := (abs_le.mp hF_R0).1
    have hp1_ge : -(|x₀| * (M * R)) ≤ x₀ * pderiv3 1 F ![R, 0, 0] := by
      have h1 : |x₀ * pderiv3 1 F ![R, 0, 0]| ≤ |x₀| * (M * R) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpF_R0 1) (abs_nonneg x₀)
      exact (abs_le.mp h1).1
    have hp2_ge : -(|x₁| * (M * R)) ≤ x₁ * pderiv3 2 F ![R, 0, 0] := by
      have h1 : |x₁ * pderiv3 2 F ![R, 0, 0]| ≤ |x₁| * (M * R) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpF_R0 2) (abs_nonneg x₁)
      exact (abs_le.mp h1).1
    let S_x : ℝ := |x₀| + |x₁|
    have hS_sq : S_x ^ 2 ≤ 2 * (x₀ ^ 2 + x₁ ^ 2) := by
      dsimp only [S_x]
      nlinarith only [sq_abs x₀, sq_abs x₁, sq_nonneg (|x₀| - |x₁|)]
    have hquad_ineq : (1 / 4 : ℝ) * ω₀ ^ 2 * S_x ^ 2 ≤ M * R ^ 2 + M * R * S_x := by
      have h1 : (1 / 4 : ℝ) * ω₀ ^ 2 * S_x ^ 2 ≤ (1 / 2 : ℝ) * (ω₀ ^ 2 * (x₀ ^ 2 + x₁ ^ 2)) := by
        have hω2 := pow_pos hω₀ 2
        nlinarith only [hS_sq, hω2]
      dsimp only [S_x] at h1 ⊢
      linarith only [hconv, hF0_ge, hp1_ge, hp2_ge, h1]
    by_contra hgt
    push Not at hgt
    have hK_ge_two : 2 ≤ K_lip := by
      have hnn : 0 ≤ 10 * M / ω₀ ^ 2 := by positivity
      dsimp only [K_lip]; linarith only [hnn]
    have hS_gt_R : R < S_x := by
      have h2R : 2 * R ≤ K_lip * R := mul_le_mul_of_nonneg_right hK_ge_two (le_of_lt hR_pos)
      dsimp only [S_x]; linarith only [hgt, h2R, hR_pos]
    have hS_pos : 0 < S_x := lt_trans hR_pos hS_gt_R
    have hMR_lt : M * R ^ 2 < M * R * S_x := by
      have hMR_pos : 0 < M * R := mul_pos hM_pos hR_pos
      calc
        M * R ^ 2 = (M * R) * R := by ring
        _ < (M * R) * S_x := mul_lt_mul_of_pos_left hS_gt_R hMR_pos
    have h1 : (1 / 4 : ℝ) * ω₀ ^ 2 * S_x ^ 2 < 2 * M * R * S_x := by
      linarith only [hquad_ineq, hMR_lt]
    have h2 : ω₀ ^ 2 * S_x < 8 * M * R := by
      have h2' : ((1 / 4 : ℝ) * (ω₀ ^ 2 * S_x)) * S_x < (2 * M * R) * S_x := by
        calc
          ((1 / 4 : ℝ) * (ω₀ ^ 2 * S_x)) * S_x = (1 / 4 : ℝ) * ω₀ ^ 2 * S_x ^ 2 := by ring
          _ < 2 * M * R * S_x := h1
      have hdiv := lt_of_mul_lt_mul_right h2' (le_of_lt hS_pos)
      linarith only [hdiv]
    have h3 : (10 * M / ω₀ ^ 2) * R < S_x := by
      have hexp : K_lip * R = 2 * R + (10 * M / ω₀ ^ 2) * R := by dsimp only [K_lip]; ring
      dsimp only [S_x]
      linarith only [hR_pos, hgt, hexp]
    have hω₀2_pos : 0 < ω₀ ^ 2 := pow_pos hω₀ 2
    have h4 : 10 * M * R < ω₀ ^ 2 * S_x := by
      have hm := mul_lt_mul_of_pos_left h3 hω₀2_pos
      have hc : ω₀ ^ 2 * ((10 * M / ω₀ ^ 2) * R) = 10 * M * R := by
        field_simp [ne_of_gt hω₀2_pos]
      rwa [hc] at hm
    have hMR_pos : 0 < M * R := mul_pos hM_pos hR_pos
    linarith only [h2, h4, hMR_pos]
  have hpF0_y : |pderiv3 0 F y| ≤ C_RF * R := by
    let g₀ : ℝ → ℝ := fun t => pderiv3 0 F (![R, 0, 0] + t • ![0, x₀, x₁])
    have hseg_K₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (![R, 0, 0] + t • ![0, x₀, x₁] : Vec3) ∈ K₁ := by
      intro t ht
      have heq : (![R, 0, 0] + t • ![0, x₀, x₁] : Vec3) = ![R, t * x₀, t * x₁] := by
        ext k; fin_cases k <;> simp
      rw [heq]
      refine hmem_K₁ R (t * x₀) (t * x₁) (by rw [abs_of_pos hR_pos]; linarith) ?_ ?_
      · rw [abs_mul, abs_of_nonneg ht.1]
        have h1 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x₀)
        linarith only [h1, hx₀_lt_r13, hr₁_pos]
      · rw [abs_mul, abs_of_nonneg ht.1]
        have h1 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x₁)
        linarith only [h1, hx₁_lt_r13, hr₁_pos]
    have hg₀_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g₀
          (x₀ * pderiv3 1 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁]) +
           x₁ * pderiv3 2 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])) t := by
      intro t ht
      have hd := (deriv_comp_vec3_line (hpF_cd 0)
        (y := ![R, 0, 0]) (v := ![0, x₀, x₁]) (t := t) (hK₁_sub_B₀ (hseg_K₁ t ht))).1
      exact hd.congr_deriv (by simp [Fin.sum_univ_three])
    have hlip := lip_bound_Icc_of_deriv_le zero_lt_one
      (fun t ht => (hg₀_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg₀_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt)
      (fun t ht => by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        rw [(hg₀_hd t htIcc).deriv]
        have hb1 := (hM_bnd _ (hseg_K₁ t htIcc) 1 0).1
        have hb2 := (hM_bnd _ (hseg_K₁ t htIcc) 2 0).1
        calc
          |x₀ * pderiv3 1 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁]) +
              x₁ * pderiv3 2 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])|
            ≤ |x₀ * pderiv3 1 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])| +
                |x₁ * pderiv3 2 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])| :=
              abs_add_le _ _
          _ = |x₀| * |pderiv3 1 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])| +
                |x₁| * |pderiv3 2 (pderiv3 0 F) (![R, 0, 0] + t • ![0, x₀, x₁])| := by
              rw [abs_mul, abs_mul]
          _ ≤ |x₀| * M + |x₁| * M :=
              add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
          _ = M * (|x₀| + |x₁|) := by ring)
    have hg₀0 : g₀ 0 = pderiv3 0 F ![R, 0, 0] := by simp [g₀]
    have hg₀1 : g₀ 1 = pderiv3 0 F y := by
      have heq1 : (![R, 0, 0] + (1 : ℝ) • ![0, x₀, x₁] : Vec3) = y := by
        rw [hy_eq]; ext k; fin_cases k <;> simp
      dsimp only [g₀]; rw [heq1]
    rw [hg₀0, hg₀1, mul_one] at hlip
    calc
      |pderiv3 0 F y| = |(pderiv3 0 F y - pderiv3 0 F ![R, 0, 0]) + pderiv3 0 F ![R, 0, 0]| := by
        ring_nf
      _ ≤ |pderiv3 0 F y - pderiv3 0 F ![R, 0, 0]| + |pderiv3 0 F ![R, 0, 0]| := abs_add_le _ _
      _ ≤ M * (|x₀| + |x₁|) + M * R := add_le_add hlip (hpF_R0 0)
      _ ≤ M * (K_lip * R) + M * R :=
        add_le_add_left (mul_le_mul_of_nonneg_left hx_lip (le_of_lt hM_pos)) _
      _ = C_RF * R := by dsimp only [C_RF]; ring
  -- Step D: Convexity from `y` to `![R, x_ax₁, x_ax₂]` gives `(∂₁ F y)² + (∂₂ F y)² ≥ (c₀ / 2) ω² R²`
  obtain ⟨x_ax₁, x_ax₂, hax1_lt, hax2_lt, hFax_le⟩ := hex_x_ax R hR_pos hR_le_Rtop
  have hgradF_lower :
      ((c₀ / 2) * ω₀ ^ 2) * R ^ 2 ≤ (pderiv3 1 F y) ^ 2 + (pderiv3 2 F y) ^ 2 := by
    let Δx₀ : ℝ := x_ax₁ - x₀
    let Δx₁ : ℝ := x_ax₂ - x₁
    let d_sq : ℝ := Δx₀ ^ 2 + Δx₁ ^ 2
    have hd_sq_pos : 0 < d_sq := by
      by_contra hle
      push Not at hle
      have hd0 : Δx₀ = 0 ∧ Δx₁ = 0 := by
        have h0a := sq_nonneg Δx₀
        have h0b := sq_nonneg Δx₁
        dsimp only [d_sq] at hle
        exact ⟨by nlinarith only [hle, h0a, h0b], by nlinarith only [hle, h0a, h0b]⟩
      have heq_y : (![R, x_ax₁, x_ax₂] : Vec3) = y := by
        have hx1_eq : x_ax₁ = x₀ := by dsimp only [Δx₀] at hd0; linarith only [hd0.1]
        have hx2_eq : x_ax₂ = x₁ := by dsimp only [Δx₁] at hd0; linarith only [hd0.2]
        rw [hy_eq, hx1_eq, hx2_eq]
      rw [heq_y, hFy_zero] at hFax_le
      have : 0 < (c₀ / 4) * R ^ 2 := by positivity
      linarith
    let φ : ℝ → ℝ := fun t => F (y + t • ![0, Δx₀, Δx₁])
    have hseg_K₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (y + t • ![0, Δx₀, Δx₁] : Vec3) ∈ K₁ := by
      intro t ht
      have heq : (y + t • ![0, Δx₀, Δx₁] : Vec3) = ![R, x₀ + t * Δx₀, x₁ + t * Δx₁] := by
        rw [hy_eq]; ext k; fin_cases k <;> simp
      rw [heq]
      refine hmem_K₁ R (x₀ + t * Δx₀) (x₁ + t * Δx₁)
        (by rw [abs_of_pos hR_pos]; linarith) ?_ ?_
      · have hconv_abs : |x₀ + t * Δx₀| ≤ (1 - t) * |x₀| + t * |x_ax₁| := by
          have h1 : x₀ + t * Δx₀ = (1 - t) * x₀ + t * x_ax₁ := by dsimp only [Δx₀]; ring
          rw [h1]
          calc
            |(1 - t) * x₀ + t * x_ax₁| ≤ |(1 - t) * x₀| + |t * x_ax₁| := abs_add_le _ _
            _ = (1 - t) * |x₀| + t * |x_ax₁| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        have ha := mul_le_mul_of_nonneg_left (le_of_lt hx₀_lt_r13) (show 0 ≤ 1 - t by linarith only [ht.2])
        have hb := mul_le_mul_of_nonneg_left (le_of_lt hax1_lt) ht.1
        linarith only [hconv_abs, ha, hb, hr₁_pos]
      · have hconv_abs : |x₁ + t * Δx₁| ≤ (1 - t) * |x₁| + t * |x_ax₂| := by
          have h1 : x₁ + t * Δx₁ = (1 - t) * x₁ + t * x_ax₂ := by dsimp only [Δx₁]; ring
          rw [h1]
          calc
            |(1 - t) * x₁ + t * x_ax₂| ≤ |(1 - t) * x₁| + |t * x_ax₂| := abs_add_le _ _
            _ = (1 - t) * |x₁| + t * |x_ax₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        have ha := mul_le_mul_of_nonneg_left (le_of_lt hx₁_lt_r13) (show 0 ≤ 1 - t by linarith only [ht.2])
        have hb := mul_le_mul_of_nonneg_left (le_of_lt hax2_lt) ht.1
        linarith only [hconv_abs, ha, hb, hr₁_pos]
    have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ
          (Δx₀ * pderiv3 1 F (y + t • ![0, Δx₀, Δx₁]) +
           Δx₁ * pderiv3 2 F (y + t • ![0, Δx₀, Δx₁])) t ∧
        HasDerivAt
          (fun s : ℝ =>
            Δx₀ * pderiv3 1 F (y + s • ![0, Δx₀, Δx₁]) +
            Δx₁ * pderiv3 2 F (y + s • ![0, Δx₀, Δx₁]))
          (Δx₀ * Δx₀ * pderiv3 1 (pderiv3 1 F) (y + t • ![0, Δx₀, Δx₁]) +
           Δx₀ * Δx₁ * pderiv3 1 (pderiv3 2 F) (y + t • ![0, Δx₀, Δx₁]) +
           Δx₁ * Δx₀ * pderiv3 2 (pderiv3 1 F) (y + t • ![0, Δx₀, Δx₁]) +
           Δx₁ * Δx₁ * pderiv3 2 (pderiv3 2 F) (y + t • ![0, Δx₀, Δx₁])) t := by
      intro t ht
      obtain ⟨hd1, hd2⟩ := deriv_comp_vec3_line hF_cd
        (y := y) (v := ![0, Δx₀, Δx₁]) (t := t) (hK₁_sub_B₀ (hseg_K₁ t ht))
      have hs1 : ∀ s : ℝ,
          (∑ k : Fin 3, (![0, Δx₀, Δx₁] : Vec3) k *
            pderiv3 k F (y + s • ![0, Δx₀, Δx₁])) =
          Δx₀ * pderiv3 1 F (y + s • ![0, Δx₀, Δx₁]) +
          Δx₁ * pderiv3 2 F (y + s • ![0, Δx₀, Δx₁]) := by
        intro s; simp [Fin.sum_univ_three]
      simp_rw [hs1] at hd1 hd2
      refine ⟨hd1, hd2.congr_deriv ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hseg_ev : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv φ =ᶠ[nhds t]
          fun s : ℝ =>
            Δx₀ * pderiv3 1 F (y + s • ![0, Δx₀, Δx₁]) +
            Δx₁ * pderiv3 2 F (y + s • ![0, Δx₀, Δx₁]) := by
      intro t ht
      have hγ_c : Continuous (fun s : ℝ => (y + s • ![0, Δx₀, Δx₁] : Vec3)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun s : ℝ => (y + s • ![0, Δx₀, Δx₁] : Vec3)) ⁻¹' B₀ ∈ nhds t :=
        hγ_c.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (hK₁_sub_B₀ (hseg_K₁ t ht)))
      filter_upwards [hpre] with s hs
      have hd := (deriv_comp_vec3_line hF_cd (y := y) (v := ![0, Δx₀, Δx₁]) (t := s) hs).1
      rw [hd.deriv]
      simp [Fin.sum_univ_three]
    have hconv := convex_taylor_lower_bound_Icc
      (φ := φ) (c := ω₀ ^ 2 * d_sq)
      (fun t ht => (hφ_d t ht).1.differentiableAt)
      (fun t ht => ((hφ_d t ht).2.congr_of_eventuallyEq (hseg_ev t ht)).differentiableAt)
      (fun t ht => by
        rw [((hφ_d t ht).2.congr_of_eventuallyEq (hseg_ev t ht)).deriv]
        exact hK₁_hess _ (hseg_K₁ t ht) Δx₀ Δx₁)
    have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [zero_smul, add_zero]; exact hFy_zero
    have hφ1 : φ 1 = F ![R, x_ax₁, x_ax₂] := by
      have heq1 : (y + (1 : ℝ) • ![0, Δx₀, Δx₁] : Vec3) = ![R, x_ax₁, x_ax₂] := by
        rw [hy_eq]; ext k; fin_cases k <;> simp [Δx₀, Δx₁]
      dsimp only [φ]; rw [heq1]
    have hdφ0 : deriv φ 0 = Δx₀ * pderiv3 1 F y + Δx₁ * pderiv3 2 F y := by
      have h := (hφ_d 0 ⟨le_rfl, zero_le_one⟩).1.deriv
      simpa using h
    rw [hφ0, hφ1, hdφ0] at hconv
    have hdot_ge : (c₀ / 4) * R ^ 2 + (1 / 2 : ℝ) * (ω₀ ^ 2 * d_sq) ≤
        -(Δx₀ * pderiv3 1 F y + Δx₁ * pderiv3 2 F y) := by
      linarith only [hconv, hFax_le]
    have hcs : (-(Δx₀ * pderiv3 1 F y + Δx₁ * pderiv3 2 F y)) ^ 2 ≤
        d_sq * ((pderiv3 1 F y) ^ 2 + (pderiv3 2 F y) ^ 2) := by
      dsimp only [d_sq]
      have hsq0 := sq_nonneg (Δx₀ * pderiv3 2 F y - Δx₁ * pderiv3 1 F y)
      nlinarith only [hsq0]
    have hamgm : 2 * ((c₀ / 4) * R ^ 2) * (ω₀ ^ 2 * d_sq) ≤
        ((c₀ / 4) * R ^ 2 + (1 / 2 : ℝ) * (ω₀ ^ 2 * d_sq)) ^ 2 := by
      have hsq0 := sq_nonneg ((c₀ / 4) * R ^ 2 - (1 / 2 : ℝ) * (ω₀ ^ 2 * d_sq))
      nlinarith only [hsq0]
    have hlhs_nn : 0 ≤ (c₀ / 4) * R ^ 2 + (1 / 2 : ℝ) * (ω₀ ^ 2 * d_sq) := by positivity
    have hsq_mono :
        ((c₀ / 4) * R ^ 2 + (1 / 2 : ℝ) * (ω₀ ^ 2 * d_sq)) ^ 2 ≤
          (-(Δx₀ * pderiv3 1 F y + Δx₁ * pderiv3 2 F y)) ^ 2 :=
      pow_le_pow_left₀ hlhs_nn hdot_ge 2
    have hcomb : d_sq * (((c₀ / 2) * ω₀ ^ 2) * R ^ 2) ≤
        d_sq * ((pderiv3 1 F y) ^ 2 + (pderiv3 2 F y) ^ 2) := by
      nlinarith only [hcs, hamgm, hsq_mono]
    exact le_of_mul_le_mul_left hcomb hd_sq_pos
  -- Step E: Deduce `c₁ = 0 ∧ c₂ = 0` from `hlin_dep`
  exact polar_grad_linear_indep_alg hR_pos hω₀ hc₀ hdS0_pos rfl rfl hR_le_rth
    hS_grad_R (hS_grad_x 0) (hS_grad_x 1) hpF0_y hgradF_lower
    (hlin_dep 0) (hlin_dep 1) (hlin_dep 2)

/-- On the horizon cross-section `{t = 0} × ∂Q`, `g(T, T)(0, Ψ₃(w)) = Ω_rot² P_H(w)`. -/
lemma killingNorm_stationary_on_horizonSection3 (S : RotatingDegenerateVacuumExterior4)
    {w : Vec3} (hw : w ∈ unitSphere3) :
    killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (S.Ψ₃ w)) =
      S.Ω_rot ^ 2 * S.horizonOrbitNormSq3 w := by
  let p : Vec4 := S.horizonEmbed4 w
  have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw
  have hp_H : p ∈ stationaryCylinder4 S.horizonSection3 := S.horizonEmbed4_maps_horizon hw
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := S.horizonSection3_sub_Ω₃ hp_H
  have hq_Ω : S.Ψ₃ w ∈ S.Ω₃ := by
    have hsp : spatialProj4 p = S.Ψ₃ w := S.spatialProj4_horizonEmbed4 w
    change spatialProj4 p ∈ S.Ω₃ at hp_Ω
    rwa [hsp] at hp_Ω
  have hp_eq : spacetimePoint4 (p 0) (S.Ψ₃ w) = p := by
    have hsp : spatialProj4 p = S.Ψ₃ w := S.spatialProj4_horizonEmbed4 w
    rw [← hsp, spacetimePoint4_eta]
  rw [← S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (p 0), hp_eq]
  have hT_decomp : stationaryVec4 p = S.ε_K • S.orientedGen4 p + S.Ω_rot • S.Z_col p := by
    ext μ
    simp only [orientedGen4, rawGen4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hε2 : S.ε_K ^ 2 = 1 := S.ε_K_sq
    calc
      stationaryVec4 p μ
          = (S.ε_K ^ 2) * (stationaryVec4 p μ - S.Ω_rot * S.Z_col p μ) +
              S.Ω_rot * S.Z_col p μ := by rw [hε2]; ring
      _ = S.ε_K * (S.ε_K * (stationaryVec4 p μ - S.Ω_rot * S.Z_col p μ)) +
            S.Ω_rot * S.Z_col p μ := by ring
  have hZ_tang : S.Z_col p = S.tangEmbedVec4 w (S.sphereGen3 w) := by
    dsimp only [p]
    rw [S.Z_col_horizonEmbed4 hsh]
    unfold tangEmbedVec4
    rw [tangProj3_eq_self_of_orth (S.sphereGen3_tangent_unitSphere3 hw)]
  have hKK : quadForm4 (S.g p) (S.orientedGen4 p) = 0 := S.orientedGen4_null_on_horizon hp_H
  have hKZ : bilinForm4 (S.g p) (S.orientedGen4 p) (S.Z_col p) = 0 := by
    rw [hZ_tang]; exact S.orientedGen4_orth_tangEmbedVec4 hw (S.sphereGen3 w)
  have hZK : bilinForm4 (S.g p) (S.Z_col p) (S.orientedGen4 p) = 0 := by
    rw [bilinForm4_symm (S.vacuum.lorentzian p hp_Ω).symm]; exact hKZ
  have hZZ : quadForm4 (S.g p) (S.Z_col p) = S.horizonOrbitNormSq3 w := by
    rw [hZ_tang]
    have hb := S.bilinForm3_sphereMetric3 w (S.sphereGen3 w) (S.sphereGen3 w)
    rw [S.sphereGen3_tangent_unitSphere3 hw, mul_zero, zero_add] at hb
    exact hb.symm
  have hexpand : killingNorm4 stationaryVec4 S.g p =
      S.ε_K ^ 2 * quadForm4 (S.g p) (S.orientedGen4 p) +
      (S.ε_K * S.Ω_rot) * bilinForm4 (S.g p) (S.orientedGen4 p) (S.Z_col p) +
      (S.Ω_rot * S.ε_K) * bilinForm4 (S.g p) (S.Z_col p) (S.orientedGen4 p) +
      S.Ω_rot ^ 2 * quadForm4 (S.g p) (S.Z_col p) := by
    unfold killingNorm4 quadForm4 bilinForm4
    rw [hT_decomp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  rw [hexpand, hKK, hKZ, hZK, hZZ]
  ring

private def sliceEmbed23 : Vec2 →L[ℝ] Vec3 :=
  (coordCLM2 0).smulRight (basisVec3 1) + (coordCLM2 1).smulRight (basisVec3 2)

private lemma sliceEmbed23_apply (x : Vec2) :
    sliceEmbed23 x = ![0, x 0, x 1] := by
  ext k; fin_cases k <;> simp [sliceEmbed23, coordCLM2, basisVec3]

private lemma sliceEmbed23_basis (a : Fin 2) :
    sliceEmbed23 (basisVec2 a) = basisVec3 a.succ := by
  ext k; fin_cases a <;> fin_cases k <;> simp [sliceEmbed23, coordCLM2, basisVec2, basisVec3]

private lemma pderiv2_comp_sliceEmbed23 {G : Vec3 → ℝ} {x : Vec2}
    (hG : DifferentiableAt ℝ G (sliceEmbed23 x)) (a : Fin 2) :
    pderiv2 a (G ∘ sliceEmbed23) x = pderiv3 a.succ G (sliceEmbed23 x) := by
  unfold pderiv2 pderiv3
  rw [(hG.hasFDerivAt.comp x sliceEmbed23.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, sliceEmbed23_basis]

private lemma nhek_polar_horizon_jets {Y : Vec2 → ℝ} {ρ U_tot Ω_rot y₀ : ℝ}
    (hρ : 0 < ρ) (hU_tot : 0 < U_tot)
    (hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 ρ))
    (hY0 : Y 0 = y₀) (hy₀_sq : y₀ ^ 2 = 1)
    (hdY0 : ∀ a : Fin 2, pderiv2 a Y 0 = 0)
    (hddY0 : ∀ a b : Fin 2,
      pderiv2 a (pderiv2 b Y) 0 =
        if a = b then -(8 * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) else 0) :
    let H : Vec2 → ℝ := fun x => Ω_rot ^ 2 * (U_tot * (1 - Y x ^ 2) / (1 + Y x ^ 2))
    H 0 = 0 ∧
    (∀ b : Fin 2, pderiv2 b H 0 = 0) ∧
    (∀ a b : Fin 2,
      pderiv2 a (pderiv2 b H) 0 = if a = b then 2 * |Ω_rot| ^ 2 else 0) := by
  intro H
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) ρ := Metric.mem_ball_self hρ
  have hden_pos : ∀ x : Vec2, 0 < 1 + Y x ^ 2 :=
    fun x => add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hH_rew : ∀ x : Vec2,
      H x = (Ω_rot ^ 2 * U_tot) * (2 * (1 + Y x ^ 2)⁻¹ - 1) := by
    intro x
    dsimp only [H]
    have hne : 1 + Y x ^ 2 ≠ 0 := ne_of_gt (hden_pos x)
    field_simp [hne]
    ring
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [hY0, hy₀_sq, sub_self, mul_zero, zero_div, mul_zero]
  let A : Vec2 → ℝ := fun x => -(4 * Ω_rot ^ 2 * U_tot) * Y x * ((1 + Y x ^ 2) ^ 2)⁻¹
  have hA_cd : ContDiffOn ℝ (⊤ : ℕ∞) A (Metric.ball 0 ρ) := by
    have hden2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (1 + Y x ^ 2) ^ 2) (Metric.ball 0 ρ) :=
      (contDiffOn_const.add (hY_cd.pow 2)).pow 2
    exact (contDiffOn_const.mul hY_cd).mul
      (hden2.inv fun x _ => pow_ne_zero 2 (ne_of_gt (hden_pos x)))
  have hpY_cd : ∀ b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 b Y) (Metric.ball 0 ρ) :=
    fun b => (hY_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hpH_eq : ∀ b : Fin 2, ∀ x ∈ Metric.ball (0 : Vec2) ρ,
      pderiv2 b H x = A x * pderiv2 b Y x := by
    intro b x hx
    have hY_at : DifferentiableAt ℝ Y x :=
      ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have h1_hd : HasFDerivAt (fun z : Vec2 => 1 + Y z ^ 2)
        ((2 * Y x) • fderiv ℝ Y x) x := by
      have hsq : HasFDerivAt (fun z : Vec2 => Y z * Y z)
          (Y x • fderiv ℝ Y x + Y x • fderiv ℝ Y x) x :=
        hY_at.hasFDerivAt.fun_mul hY_at.hasFDerivAt
      have hfn : (fun z : Vec2 => 1 + Y z ^ 2) = fun z : Vec2 => 1 + Y z * Y z := by
        ext z; ring
      rw [hfn]
      refine ((hasFDerivAt_const (1 : ℝ) x).add hsq).congr_fderiv ?_
      ext v; simp; ring
    have hinv_hd := (hasDerivAt_inv (ne_of_gt (hden_pos x))).hasFDerivAt.comp x h1_hd
    have hH_hd :=
      ((hinv_hd.const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul (Ω_rot ^ 2 * U_tot)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun z => hH_rew z)
    unfold pderiv2
    rw [hH_hd.fderiv]
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      _root_.smul_apply, smul_eq_mul]
    ring
  have hpH0 : ∀ b : Fin 2, pderiv2 b H 0 = 0 := by
    intro b
    rw [hpH_eq b 0 h0_B, hdY0 b, mul_zero]
  refine ⟨hH0, hpH0, fun a b => ?_⟩
  have hev_b : pderiv2 b H =ᶠ[nhds (0 : Vec2)] fun x => A x * pderiv2 b Y x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
    exact hpH_eq b x hx
  have hA_d0 : DifferentiableAt ℝ A 0 :=
    ((hA_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hpY_d0 : DifferentiableAt ℝ (pderiv2 b Y) 0 :=
    (((hpY_cd b).contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hprod_hd : HasFDerivAt (fun x => A x * pderiv2 b Y x)
      (A 0 • fderiv ℝ (pderiv2 b Y) 0 + pderiv2 b Y 0 • fderiv ℝ A 0) 0 :=
    hA_d0.hasFDerivAt.fun_mul hpY_d0.hasFDerivAt
  have hpH_hd : HasFDerivAt (pderiv2 b H)
      (A 0 • fderiv ℝ (pderiv2 b Y) 0 + pderiv2 b Y 0 • fderiv ℝ A 0) 0 :=
    hprod_hd.congr_of_eventuallyEq hev_b
  change fderiv ℝ (pderiv2 b H) 0 (basisVec2 a) = _
  rw [hpH_hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hdY0 b, zero_mul, add_zero]
  change A 0 * pderiv2 a (pderiv2 b Y) 0 = _
  rw [hddY0 a b]
  split_ifs with hab
  · dsimp only [A]
    rw [hY0]
    have h1 : 1 + y₀ ^ 2 = 2 := by rw [hy₀_sq]; norm_num
    rw [h1, sq_abs]
    have hUne : U_tot ≠ 0 := ne_of_gt hU_tot
    have hcalc :
        -(4 * Ω_rot ^ 2 * U_tot) * y₀ * ((2 : ℝ) ^ 2)⁻¹ * -(8 * y₀ / (U_tot * 2 ^ 2)) =
          2 * Ω_rot ^ 2 * y₀ ^ 2 := by
      field_simp [hUne]; ring
    rw [hcalc, hy₀_sq, mul_one]
  · exact mul_zero _

/-- Local 3D polar normal chart diffeomorphism `Ψ_p(R, x₀, x₁) = Ξ((1 + R) • W_n ![x₀, x₁])` around
a sphere point `w_p ∈ unitSphere3`, abstracted over `W_n : Vec2 → Vec3` to prevent chart unfolding. -/
private lemma polar_normal_chart_diffeo (S : RotatingDegenerateVacuumExterior4)
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_inv : Set Vec3}
    (hWinv_open : IsOpen W_inv) (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    {w_p : Vec3} (hw_p : w_p ∈ unitSphere3)
    {ρ_norm : ℝ} (hρ_pos : 0 < ρ_norm)
    {W_n : Vec2 → Vec3} {e_frame : Fin 2 → Vec3}
    (hWn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_n (Metric.ball (0 : Vec2) ρ_norm))
    (hWn_sph : ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm, W_n x ∈ unitSphere3)
    (hWn_0 : W_n 0 = w_p)
    (hWn_fd : ∀ a : Fin 2, fderiv ℝ W_n 0 (basisVec2 a) = e_frame a)
    (hframe_orth : ∀ a : Fin 2, (∑ k : Fin 3, w_p k * e_frame a k) = 0)
    (hframe_onb : ∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 w_p) (e_frame a) (e_frame b) = if a = b then 1 else 0) :
    ∃ (r₀ : ℝ) (V_q₀ : Set Vec3) (Ψ_p Ψ_p_inv : Vec3 → Vec3),
      0 < r₀ ∧ r₀ ≤ ρ_norm ∧
      IsOpen V_q₀ ∧ S.Ψ₃ w_p ∈ V_q₀ ∧ V_q₀ ⊆ W_inv ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_p (Metric.ball (0 : Vec3) r₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_p_inv V_q₀ ∧
      MapsTo Ψ_p (Metric.ball (0 : Vec3) r₀) W_inv ∧
      MapsTo Ψ_p_inv V_q₀ (Metric.ball (0 : Vec3) r₀) ∧
      Ψ_p 0 = S.Ψ₃ w_p ∧
      Ψ_p_inv (S.Ψ₃ w_p) = 0 ∧
      (∀ y ∈ Metric.ball (0 : Vec3) r₀, Ψ_p_inv (Ψ_p y) = y) ∧
      (∀ q ∈ V_q₀, Ψ_p (Ψ_p_inv q) = q) ∧
      (∀ y ∈ Metric.ball (0 : Vec3) r₀, Ψ_p y ∈ S.Q ↔ 0 < y 0) ∧
      (∀ x ∈ Metric.ball (0 : Vec2) r₀,
        Ψ_p (sliceEmbed23 x) = S.Ψ₃ (W_n x)) ∧
      DifferentiableAt ℝ Ψ_p 0 ∧
      fderiv ℝ Ψ_p 0 (basisVec3 0) = spatialProj4 (S.outwardNull4 w_p) := by
  let proj23 : Vec3 →L[ℝ] Vec2 :=
    (coordCLM3 1).smulRight (basisVec2 0) + (coordCLM3 2).smulRight (basisVec2 1)
  have hproj23_apply : ∀ y : Vec3, proj23 y = ![y 1, y 2] := by
    intro y; ext a; fin_cases a <;> simp [proj23, coordCLM3, basisVec2]
  have hproj23_0 : proj23 0 = 0 := map_zero proj23
  let Ψ_p : Vec3 → Vec3 := fun y =>
    S.collarTubularMap3 ((1 + y 0) • W_n (proj23 y))
  let Ω_raw : Set Vec3 :=
    {y : Vec3 | |y 0| < r_tub ∧ proj23 y ∈ Metric.ball (0 : Vec2) ρ_norm}
  have hΩ_raw_open : IsOpen Ω_raw :=
    (isOpen_lt (continuous_abs.comp (coordCLM3 0).continuous) continuous_const).inter
      (Metric.isOpen_ball.preimage proj23.continuous)
  have h0_Ω_raw : (0 : Vec3) ∈ Ω_raw := by
    refine ⟨by simpa using hrt_pos, ?_⟩
    rw [hproj23_0]; exact Metric.mem_ball_self hρ_pos
  have hu_in_tub : ∀ y ∈ Ω_raw, (1 + y 0) • W_n (proj23 y) ∈ tubShell3 r_tub := by
    intro y hy
    have hc_pos : 0 < 1 + y 0 := by linarith [(abs_lt.mp hy.1).1, hrt_le]
    have hw_y : euclidNormSq3 (W_n (proj23 y)) = 1 := hWn_sph _ hy.2
    change |euclidNorm3 ((1 + y 0) • W_n (proj23 y)) - 1| < r_tub
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw_y, mul_one, Real.sqrt_sq (le_of_lt hc_pos), add_sub_cancel_left]
    exact hy.1
  have hΨ_p_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_p Ω_raw := by
    have h1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec3 => (1 + y 0) • W_n (proj23 y)) Ω_raw :=
      (contDiffOn_const.add (coordCLM3 0).contDiff.contDiffOn).smul
        (hWn_cd.comp proj23.contDiff.contDiffOn fun _ hy => hy.2)
    exact S.contDiffOn_collarTubularMap3.comp h1_cd fun y hy =>
      tubShell3_sub_exteriorBall3_half (hrt_le.trans (by norm_num)) (hu_in_tub y hy)
  have hΨ_p_0 : Ψ_p 0 = S.Ψ₃ w_p := by
    dsimp only [Ψ_p]
    rw [hproj23_0, hWn_0]
    have h0 : (1 + (0 : Vec3) 0 : ℝ) = 1 := by simp
    rw [h0, one_smul]
    exact S.collarTubularMap3_on_unitSphere3 hw_p
  have hΨ_p_Q_iff : ∀ y ∈ Ω_raw, Ψ_p y ∈ S.Q ↔ 0 < y 0 := by
    intro y hy
    have hu_sh := hu_in_tub y hy
    have hΨ_W : Ψ_p y ∈ W_tub := hmaps_fwd hu_sh
    rw [hQ_iff (Ψ_p y) hΨ_W]
    dsimp only [Ψ_p]
    rw [hleft _ hu_sh]
    have hc_pos : 0 < 1 + y 0 := by linarith [(abs_lt.mp hy.1).1, hrt_le]
    have hw_y : euclidNormSq3 (W_n (proj23 y)) = 1 := hWn_sph _ hy.2
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw_y, mul_one, Real.sqrt_sq (le_of_lt hc_pos)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  let Ω_p : Set Vec3 := {y ∈ Ω_raw | Ψ_p y ∈ W_inv}
  have hΩ_p_open : IsOpen Ω_p :=
    hΨ_p_cd.continuousOn.isOpen_inter_preimage hΩ_raw_open hWinv_open
  have h0_Ω_p : (0 : Vec3) ∈ Ω_p :=
    ⟨h0_Ω_raw, by rw [hΨ_p_0]; exact hH_sub_Winv ⟨w_p, hw_p, rfl⟩⟩
  have hΩ_p_sub : Ω_p ⊆ Ω_raw := fun _ hy => hy.1
  have hΨ_p_d0 : DifferentiableAt ℝ Ψ_p 0 :=
    ((hΨ_p_cd.contDiffAt (hΩ_raw_open.mem_nhds h0_Ω_raw)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hwp_uh : w_p ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w_p
    have hw1 : euclidNormSq3 w_p = 1 := hw_p
    rw [hw1]; norm_num
  have hΞ_d_wp : DifferentiableAt ℝ S.collarTubularMap3 w_p :=
    ((S.contDiffOn_collarTubularMap3.contDiffAt
      ((isOpen_exteriorBall3 (1 / 2 : ℝ)).mem_nhds hwp_uh)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hWn_d0 : DifferentiableAt ℝ W_n 0 :=
    ((hWn_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_pos))).of_le
      (by simp)).differentiableAt one_ne_zero
  have hfd_Ψ_0 : fderiv ℝ Ψ_p 0 (basisVec3 0) = fderiv ℝ S.collarTubularMap3 w_p w_p := by
    have hlin : HasDerivAt (fun t : ℝ => t • basisVec3 0) (basisVec3 0) 0 := by
      simpa [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have hat1 : HasFDerivAt Ψ_p (fderiv ℝ Ψ_p 0) ((0 : ℝ) • basisVec3 0) := by
      rw [zero_smul]; exact hΨ_p_d0.hasFDerivAt
    have hd1 := hat1.comp_hasDerivAt 0 hlin
    have hlin2 : HasDerivAt (fun t : ℝ => (1 + t) • w_p) w_p 0 := by
      simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const w_p
    have hat2 : HasFDerivAt S.collarTubularMap3 (fderiv ℝ S.collarTubularMap3 w_p)
        ((1 + (0 : ℝ)) • w_p) := by
      rw [add_zero, one_smul]; exact hΞ_d_wp.hasFDerivAt
    have hd2 := hat2.comp_hasDerivAt 0 hlin2
    have hfn : (Ψ_p ∘ fun t : ℝ => t • basisVec3 0) =
        (S.collarTubularMap3 ∘ fun t : ℝ => (1 + t) • w_p) := by
      ext t k
      dsimp only [Function.comp_apply, Ψ_p]
      have hpr : proj23 (t • basisVec3 0) = 0 := by
        ext b; fin_cases b <;> simp [proj23, coordCLM3, basisVec3]
      have hc0 : (t • basisVec3 0) 0 = t := by simp [basisVec3]
      rw [hpr, hWn_0, hc0]
    rw [hfn] at hd1
    exact hd1.unique hd2
  have hfd_Ψ_succ : ∀ a : Fin 2,
      fderiv ℝ Ψ_p 0 (basisVec3 a.succ) = fderiv ℝ S.collarTubularMap3 w_p (e_frame a) := by
    intro a
    have hlin : HasDerivAt (fun t : ℝ => t • basisVec3 a.succ) (basisVec3 a.succ) 0 := by
      simpa [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 a.succ)
    have hat1 : HasFDerivAt Ψ_p (fderiv ℝ Ψ_p 0) ((0 : ℝ) • basisVec3 a.succ) := by
      rw [zero_smul]; exact hΨ_p_d0.hasFDerivAt
    have hd1 := hat1.comp_hasDerivAt 0 hlin
    have hlin2 : HasDerivAt (fun t : ℝ => t • basisVec2 a) (basisVec2 a) 0 := by
      simpa [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec2 a)
    have hatW : HasFDerivAt W_n (fderiv ℝ W_n 0) ((0 : ℝ) • basisVec2 a) := by
      rw [zero_smul]; exact hWn_d0.hasFDerivAt
    have hdW := hatW.comp_hasDerivAt 0 hlin2
    have hatΞ : HasFDerivAt S.collarTubularMap3 (fderiv ℝ S.collarTubularMap3 w_p)
        (W_n ((0 : ℝ) • basisVec2 a)) := by
      rw [zero_smul, hWn_0]; exact hΞ_d_wp.hasFDerivAt
    have hd2 := hatΞ.comp_hasDerivAt 0 hdW
    have hfn : (Ψ_p ∘ fun t : ℝ => t • basisVec3 a.succ) =
        (S.collarTubularMap3 ∘ W_n ∘ fun t : ℝ => t • basisVec2 a) := by
      ext t k
      dsimp only [Function.comp_apply, Ψ_p]
      have hpr : proj23 (t • basisVec3 a.succ) = t • basisVec2 a := by
        ext b; fin_cases a <;> fin_cases b <;>
          simp [proj23, coordCLM3, basisVec3, basisVec2]
      have hc0 : (t • basisVec3 a.succ) 0 = 0 := by
        fin_cases a <;> simp [basisVec3]
      rw [hpr, hc0, add_zero, one_smul]
    rw [hfn] at hd1
    rw [hd1.unique hd2, hWn_fd a]
  have hdet_Ψ_p : ((fderiv ℝ Ψ_p 0 : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    apply det_clm3_ne_zero_of_ker_trivial
    intro v hv
    have hv_exp : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k; fin_cases k <;> simp [basisVec3]
    have hfd_Ψ_1 : fderiv ℝ Ψ_p 0 (basisVec3 1) =
        fderiv ℝ S.collarTubularMap3 w_p (e_frame 0) := hfd_Ψ_succ 0
    have hfd_Ψ_2 : fderiv ℝ Ψ_p 0 (basisVec3 2) =
        fderiv ℝ S.collarTubularMap3 w_p (e_frame 1) := hfd_Ψ_succ 1
    rw [hv_exp, map_add, map_add, map_smul, map_smul, map_smul,
        hfd_Ψ_0, hfd_Ψ_1, hfd_Ψ_2,
        ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add] at hv
    let z : Vec3 := v 0 • w_p + v 1 • e_frame 0 + v 2 • e_frame 1
    have hΞ_ker : LinearMap.ker (fderiv ℝ S.collarTubularMap3 w_p : Vec3 →ₗ[ℝ] Vec3) = ⊥ :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mp
        ((LinearMap.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (S.det_fderiv_collarTubularMap3_ne_zero hw_p)))
    have hz_zero : z = 0 := LinearMap.ker_eq_bot'.mp hΞ_ker z hv
    have hwp_sq : (∑ k : Fin 3, w_p k * w_p k) = 1 := by
      have h1 : euclidNormSq3 w_p = 1 := hw_p
      simpa only [euclidNormSq3, sq] using h1
    have hv0 : v 0 = 0 := by
      have hdot : (∑ k : Fin 3, w_p k * z k) = 0 := by simp [hz_zero]
      have hexp : (∑ k : Fin 3, w_p k * z k) =
          v 0 * (∑ k : Fin 3, w_p k * w_p k) +
          v 1 * (∑ k : Fin 3, w_p k * e_frame 0 k) +
          v 2 * (∑ k : Fin 3, w_p k * e_frame 1 k) := by
        dsimp only [z]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hexp, hwp_sq, hframe_orth 0, hframe_orth 1] at hdot
      linarith
    have hz' : v 1 • e_frame 0 + v 2 • e_frame 1 = 0 := by simpa [z, hv0] using hz_zero
    have hv1 : v 1 = 0 := by
      have hb : bilinForm3 (S.sphereMetric3 w_p)
          (v 1 • e_frame 0 + v 2 • e_frame 1) (e_frame 0) = 0 := by
        rw [hz']; simp [bilinForm3]
      have hexp : bilinForm3 (S.sphereMetric3 w_p)
          (v 1 • e_frame 0 + v 2 • e_frame 1) (e_frame 0) =
          v 1 * bilinForm3 (S.sphereMetric3 w_p) (e_frame 0) (e_frame 0) +
          v 2 * bilinForm3 (S.sphereMetric3 w_p) (e_frame 1) (e_frame 0) := by
        unfold bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hexp, hframe_onb 0 0, hframe_onb 1 0] at hb
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, mul_one, mul_zero, add_zero] at hb
      exact hb
    have hv2 : v 2 = 0 := by
      have hb : bilinForm3 (S.sphereMetric3 w_p)
          (v 1 • e_frame 0 + v 2 • e_frame 1) (e_frame 1) = 0 := by
        rw [hz']; simp [bilinForm3]
      rw [hv1, zero_smul, zero_add] at hb
      have hexp : bilinForm3 (S.sphereMetric3 w_p) (v 2 • e_frame 1) (e_frame 1) =
          v 2 * bilinForm3 (S.sphereMetric3 w_p) (e_frame 1) (e_frame 1) := by
        unfold bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hexp, hframe_onb 1 1] at hb
      simpa using hb
    rw [hv_exp, hv0, hv1, hv2]
    simp
  obtain ⟨U_y, V_q, Ψ_p_inv, hUy_open, h0_Uy, hUy_sub, hVq_open, hq0_Vq, hΨ_inv_cd,
    _, hΨ_inv_maps, hΨ_left, hΨ_right⟩ :=
    exists_smooth_local_inverse3 hΩ_p_open (hΨ_p_cd.mono hΩ_p_sub) h0_Ω_p hdet_Ψ_p
  rw [hΨ_p_0] at hq0_Vq
  have hVq_sub_Winv : V_q ⊆ W_inv := by
    intro q hq
    rw [← hΨ_right q hq]
    exact (hUy_sub (hΨ_inv_maps hq)).2
  obtain ⟨r_raw, hr_raw_pos, hball_Uy_raw⟩ := Metric.isOpen_iff.mp hUy_open 0 h0_Uy
  let r₀ : ℝ := min r_raw ρ_norm
  have hr₀_pos : 0 < r₀ := lt_min hr_raw_pos hρ_pos
  have hr₀_le_ρ : r₀ ≤ ρ_norm := min_le_right _ _
  have hball_Uy : Metric.ball (0 : Vec3) r₀ ⊆ U_y :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_Uy_raw
  have hball_Ωp : Metric.ball (0 : Vec3) r₀ ⊆ Ω_p := hball_Uy.trans hUy_sub
  let V_q₀ : Set Vec3 := {q ∈ V_q | Ψ_p_inv q ∈ Metric.ball (0 : Vec3) r₀}
  have hVq₀_open : IsOpen V_q₀ :=
    hΨ_inv_cd.continuousOn.isOpen_inter_preimage hVq_open Metric.isOpen_ball
  have hΨ_inv_0 : Ψ_p_inv (S.Ψ₃ w_p) = 0 := by
    rw [← hΨ_p_0]; exact hΨ_left 0 h0_Uy
  have hq0_Vq₀ : S.Ψ₃ w_p ∈ V_q₀ :=
    ⟨hq0_Vq, by rw [hΨ_inv_0]; exact Metric.mem_ball_self hr₀_pos⟩
  refine ⟨r₀, V_q₀, Ψ_p, Ψ_p_inv, hr₀_pos, hr₀_le_ρ, hVq₀_open, hq0_Vq₀,
    fun _ hq => hVq_sub_Winv hq.1,
    hΨ_p_cd.mono (hball_Ωp.trans hΩ_p_sub),
    hΨ_inv_cd.mono fun _ hq => hq.1,
    fun _ hy => (hball_Ωp hy).2,
    fun _ hq => hq.2,
    hΨ_p_0, hΨ_inv_0,
    fun y hy => hΨ_left y (hball_Uy hy),
    fun q hq => hΨ_right q hq.1,
    fun y hy => hΨ_p_Q_iff y (hball_Ωp hy).1,
    ?_, hΨ_p_d0, ?_⟩
  · intro x hx
    have hpr : proj23 (sliceEmbed23 x) = x := by
      ext a; fin_cases a <;> simp [proj23, sliceEmbed23, coordCLM3, coordCLM2, basisVec3, basisVec2]
    have hx_ρ : x ∈ Metric.ball (0 : Vec2) ρ_norm := Metric.ball_subset_ball hr₀_le_ρ hx
    dsimp only [Ψ_p]
    rw [hpr]
    have hc0 : (1 + (sliceEmbed23 x) 0 : ℝ) = 1 := by rw [sliceEmbed23_apply]; simp
    rw [hc0, one_smul]
    exact S.collarTubularMap3_on_unitSphere3 (hWn_sph x hx_ρ)
  · rw [hfd_Ψ_0, S.fderiv_collarTubularMap3_radial hw_p]

/-- Pulls back the Bochner symmetry-axis curve `γ_ax` at a horizon pole `w_p` into the polar chart
`(Ψ_p, Ψ_p_inv)`, proving both `pderiv3 0 F 0 = 0` and the strict second-order Taylor upper bound
`F (y_ax s) ≤ -(1 / U_tot) * s ^ 2` for `s ∈ (0, δ_s)`. -/
private lemma polar_axis_taylor_bound (S : RotatingDegenerateVacuumExterior4)
    {y_S : Vec3 → ℝ} {U_tot : ℝ} (hU_tot_pos : 0 < U_tot)
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {w_p : Vec3} (hw_p : w_p ∈ unitSphere3) (hz_p : S.sphereGen3 w_p = 0)
    (hy₀_sq : (y_S w_p) ^ 2 = 1)
    {r₀ : ℝ} {V_q₀ : Set Vec3} {Ψ_p Ψ_p_inv : Vec3 → Vec3}
    (hr₀_pos : 0 < r₀)
    (hVq₀_open : IsOpen V_q₀) (hq0_Vq₀ : S.Ψ₃ w_p ∈ V_q₀) (hVq₀_sub_col : V_q₀ ⊆ S.W_col)
    (hΨ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_p_inv V_q₀)
    (hΨ_inv_maps : MapsTo Ψ_p_inv V_q₀ (Metric.ball (0 : Vec3) r₀))
    (hΨ_p_0 : Ψ_p 0 = S.Ψ₃ w_p) (hΨ_inv_0 : Ψ_p_inv (S.Ψ₃ w_p) = 0)
    (hΨ_left : ∀ y ∈ Metric.ball (0 : Vec3) r₀, Ψ_p_inv (Ψ_p y) = y)
    (hΨ_right : ∀ q ∈ V_q₀, Ψ_p (Ψ_p_inv q) = q)
    (hΨ_p_d0 : DifferentiableAt ℝ Ψ_p 0)
    (hfd_Ψ_0 : fderiv ℝ Ψ_p 0 (basisVec3 0) = spatialProj4 (S.outwardNull4 w_p))
    {F : Vec3 → ℝ}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball (0 : Vec3) r₀))
    (hF_def : ∀ y ∈ Metric.ball (0 : Vec3) r₀,
      F y = killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (Ψ_p y)))
    (hF0 : F 0 = 0) :
    pderiv3 0 F 0 = 0 ∧
    ∃ (δ_s : ℝ) (y_ax : ℝ → Vec3),
      0 < δ_s ∧
      ContinuousOn y_ax (Set.Icc 0 δ_s) ∧
      y_ax 0 = 0 ∧
      HasDerivAt y_ax (basisVec3 0) 0 ∧
      (∀ s ∈ Set.Ioo 0 δ_s,
        y_ax s ∈ Metric.ball (0 : Vec3) r₀ ∧ F (y_ax s) ≤ -(1 / U_tot) * s ^ 2) := by
  obtain ⟨δ_ax, γ_ax, hδ_ax_pos, hγ_ax_cd, hγ_ax_0, hγ_ax_hd, hγ_ax_ball, _⟩ :=
    S.exists_axis_curve_in_collar hw_p hz_p hVq₀_open hVq₀_sub_col hq0_Vq₀
  let y_ax : ℝ → Vec3 := Ψ_p_inv ∘ γ_ax
  have hy_ax_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_ax (Metric.ball 0 δ_ax) :=
    hΨ_inv_cd.comp hγ_ax_cd fun s hs => (hγ_ax_ball s hs).1
  have hy_ax_in_B : ∀ s ∈ Metric.ball (0 : ℝ) δ_ax, y_ax s ∈ Metric.ball (0 : Vec3) r₀ :=
    fun s hs => hΨ_inv_maps (hγ_ax_ball s hs).1
  have hΨ_y_ax : ∀ s ∈ Metric.ball (0 : ℝ) δ_ax, Ψ_p (y_ax s) = γ_ax s :=
    fun s hs => hΨ_right (γ_ax s) (hγ_ax_ball s hs).1
  have hy_ax_0 : y_ax 0 = 0 := by
    dsimp only [y_ax, Function.comp_apply]
    rw [hγ_ax_0, hΨ_inv_0]
  have hy_ax_hd : HasDerivAt y_ax (basisVec3 0) 0 := by
    have hinv_d : DifferentiableAt ℝ Ψ_p_inv (S.Ψ₃ w_p) :=
      ((hΨ_inv_cd.contDiffAt (hVq₀_open.mem_nhds hq0_Vq₀)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hat_inv : HasFDerivAt Ψ_p_inv (fderiv ℝ Ψ_p_inv (S.Ψ₃ w_p)) (γ_ax 0) := by
      rw [hγ_ax_0]; exact hinv_d.hasFDerivAt
    have hcomp_id : (fderiv ℝ Ψ_p_inv (S.Ψ₃ w_p)).comp (fderiv ℝ Ψ_p 0) =
        ContinuousLinearMap.id ℝ Vec3 := by
      have hat_inv0 : HasFDerivAt Ψ_p_inv (fderiv ℝ Ψ_p_inv (S.Ψ₃ w_p)) (Ψ_p 0) := by
        rw [hΨ_p_0]; exact hinv_d.hasFDerivAt
      have hc := hat_inv0.comp (0 : Vec3) hΨ_p_d0.hasFDerivAt
      have hev_l : (Ψ_p_inv ∘ Ψ_p) =ᶠ[nhds (0 : Vec3)] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)] with y hy
        exact hΨ_left y hy
      exact (hc.congr_of_eventuallyEq hev_l.symm).unique (hasFDerivAt_id (0 : Vec3))
    have hinv_v0 : fderiv ℝ Ψ_p_inv (S.Ψ₃ w_p) (spatialProj4 (S.outwardNull4 w_p)) =
        basisVec3 0 := by
      rw [← hfd_Ψ_0, ← ContinuousLinearMap.comp_apply, hcomp_id, ContinuousLinearMap.id_apply]
    have hc := hat_inv.comp_hasDerivAt 0 hγ_ax_hd
    rwa [hinv_v0] at hc
  let Γ_ax : ℝ → Vec4 := fun s =>
    spacetimePoint4 (S.horizonEmbed4 w_p 0 + s * S.outwardNull4 w_p 0) (γ_ax s)
  have hΓ_ax_cd : ContDiffOn ℝ (⊤ : ℕ∞) Γ_ax (Metric.ball 0 δ_ax) := by
    rw [contDiffOn_pi]
    intro μ
    cases μ using Fin.cases with
    | zero =>
      change ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s : ℝ => S.horizonEmbed4 w_p 0 + s * S.outwardNull4 w_p 0) (Metric.ball 0 δ_ax)
      exact contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
    | succ k =>
      change ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => γ_ax s k) (Metric.ball 0 δ_ax)
      exact (coordCLM3 k).contDiff.comp_contDiffOn hγ_ax_cd
  have hΓ_ax_0 : Γ_ax 0 = S.horizonEmbed4 w_p := by
    dsimp only [Γ_ax]
    rw [zero_mul, add_zero, hγ_ax_0, ← S.spatialProj4_horizonEmbed4 w_p, spacetimePoint4_eta]
  have hΓ_ax_hd : HasDerivAt Γ_ax (S.outwardNull4 w_p) 0 := by
    apply hasDerivAt_vec4_of_coords
    intro μ
    cases μ using Fin.cases with
    | zero =>
      change HasDerivAt (fun s : ℝ => S.horizonEmbed4 w_p 0 + s * S.outwardNull4 w_p 0)
        (S.outwardNull4 w_p 0) 0
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (S.outwardNull4 w_p 0)).const_add
        (S.horizonEmbed4 w_p 0)
    | succ k =>
      change HasDerivAt (fun s : ℝ => γ_ax s k) (S.outwardNull4 w_p k.succ) 0
      have hc := ((coordCLM3 k).hasFDerivAt.comp 0 hγ_ax_hd.hasFDerivAt).hasDerivAt
      change HasDerivAt (fun s : ℝ => γ_ax s k) _ 0 at hc
      simpa [coordCLM3, spatialProj4] using hc
  have hF_yax_eq : ∀ s ∈ Metric.ball (0 : ℝ) δ_ax,
      F (y_ax s) = killingNorm4 S.orientedGen4 S.g (Γ_ax s) := by
    intro s hs
    have hq_col : γ_ax s ∈ S.W_col := hVq₀_sub_col (hγ_ax_ball s hs).1
    have hq_Ω : γ_ax s ∈ S.Ω₃ := S.W_col_sub hq_col
    have hZ0 : S.Z_col (Γ_ax s) = 0 := by
      dsimp only [Γ_ax]
      rw [S.Z_col_spacetimePoint4_eq _ hq_col]
      exact (hγ_ax_ball s hs).2
    have hgen : S.orientedGen4 (Γ_ax s) = S.ε_K • stationaryVec4 (Γ_ax s) := by
      unfold orientedGen4 rawGen4
      rw [hZ0, smul_zero, sub_zero]
    have hkn : killingNorm4 S.orientedGen4 S.g (Γ_ax s) =
        killingNorm4 stationaryVec4 S.g (Γ_ax s) := by
      unfold killingNorm4 quadForm4 bilinForm4
      rw [hgen]
      have hpull : (∑ μ : Fin 4, ∑ ν : Fin 4,
          (S.ε_K • stationaryVec4 (Γ_ax s)) μ * S.g (Γ_ax s) μ ν *
            (S.ε_K • stationaryVec4 (Γ_ax s)) ν) =
          S.ε_K ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
            stationaryVec4 (Γ_ax s) μ * S.g (Γ_ax s) μ ν * stationaryVec4 (Γ_ax s) ν) := by
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      rw [hpull, S.ε_K_sq, one_mul]
    rw [hkn, hF_def (y_ax s) (hy_ax_in_B s hs), hΨ_y_ax s hs]
    dsimp only [Γ_ax]
    exact (S.killingNorm_stationary_spacetimePoint4_eq hq_Ω _).symm
  have hdF_zero_0 : pderiv3 0 F 0 = 0 := by
    have hF_d0 : DifferentiableAt ℝ F (y_ax 0) := by
      rw [hy_ax_0]
      exact ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlhs : HasDerivAt (F ∘ y_ax) (pderiv3 0 F 0) 0 := by
      have hc := hF_d0.hasFDerivAt.comp_hasDerivAt 0 hy_ax_hd
      rwa [hy_ax_0] at hc
    have hp_col : S.horizonEmbed4 w_p ∈ stationaryCylinder4 S.W_col :=
      S.horizonEmbed4_maps_collar (S.unitSphere3_sub_sphereShell3 hw_p)
    have hK_d : DifferentiableAt ℝ (killingNorm4 S.orientedGen4 S.g) (Γ_ax 0) := by
      rw [hΓ_ax_0]
      exact ((S.contDiffOn_killingNorm_orientedGen4.contDiffAt
        ((isOpen_stationaryCylinder4 S.W_col_open).mem_nhds hp_col)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hrhs_raw := hK_d.hasFDerivAt.comp_hasDerivAt 0 hΓ_ax_hd
    rw [hΓ_ax_0] at hrhs_raw
    have hdfK_zero : fderiv ℝ (killingNorm4 S.orientedGen4 S.g) (S.horizonEmbed4 w_p)
        (S.outwardNull4 w_p) = 0 := by
      rw [fderiv_apply_eq_sum_pderiv4]
      simp_rw [S.pderiv4_killingNorm_orientedGen4_horizon hw_p, mul_zero, Finset.sum_const_zero]
    rw [hdfK_zero] at hrhs_raw
    have hev_eq : (F ∘ y_ax) =ᶠ[nhds (0 : ℝ)]
        (killingNorm4 S.orientedGen4 S.g ∘ Γ_ax) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_ax_pos)] with s hs
      exact hF_yax_eq s hs
    exact hlhs.unique (hrhs_raw.congr_of_eventuallyEq hev_eq)
  let φ_ax : ℝ → ℝ := F ∘ y_ax
  have hφ_ax_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ_ax (Metric.ball 0 δ_ax) :=
    hF_cd.comp hy_ax_cd hy_ax_in_B
  have hdd_φ_0 : deriv (deriv φ_ax) 0 = -4 / U_tot := by
    have hev1 : deriv φ_ax =ᶠ[nhds (0 : ℝ)]
        deriv (fun s : ℝ => killingNorm4 S.orientedGen4 S.g (Γ_ax s)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_ax_pos)] with s hs
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
      exact hF_yax_eq t ht
    rw [hev1.deriv_eq]
    have hd2 := S.second_deriv_killingNorm_orientedGen4_along_curve hw_p hδ_ax_pos
      (hΓ_ax_cd.of_le (by simp)) hΓ_ax_0
      (fun μ => by
        have hc := ((coordCLM4 μ).hasFDerivAt.comp 0 hΓ_ax_hd.hasFDerivAt).hasDerivAt
        change HasDerivAt (fun s : ℝ => Γ_ax s μ) _ 0 at hc
        simpa [coordCLM4] using hc.deriv)
    rw [hd2, hA_sph w_p hw_p]
    have hy4 : y_S w_p ^ 4 = 1 := by
      calc y_S w_p ^ 4 = (y_S w_p ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hy₀_sq]; norm_num
    rw [hy4, hy₀_sq]
    have hUne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
    field_simp [hUne]
    ring
  have hd1_φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv φ_ax) (Metric.ball 0 δ_ax) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hφ_ax_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp))).congr fun _ _ => rfl
  have hdd_φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv φ_ax)) (Metric.ball 0 δ_ax) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
      (hd1_φ_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp))).congr fun _ _ => rfl
  have hlt_dd : deriv (deriv φ_ax) 0 < -2 / U_tot := by
    have h1 : (0 : ℝ) < 2 / U_tot := div_pos two_pos hU_tot_pos
    have hrw1 : -4 / U_tot = -(2 * (2 / U_tot)) := by ring
    have hrw2 : -2 / U_tot = -(2 / U_tot) := by ring
    rw [hdd_φ_0, hrw1, hrw2]
    linarith only [h1]
  have hev_dd : ∀ᶠ t : ℝ in nhds (0 : ℝ), deriv (deriv φ_ax) t < -2 / U_tot :=
    (hdd_φ_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_ax_pos))).eventually
      (gt_mem_nhds hlt_dd)
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_sub⟩ := Metric.eventually_nhds_iff.mp hev_dd
  let δ_s : ℝ := min (δ_ax / 2) (δ_raw / 2)
  have hδ_s_pos : 0 < δ_s := lt_min (half_pos hδ_ax_pos) (half_pos hδ_raw_pos)
  have hIcc_sub_ax : Set.Icc (0 : ℝ) δ_s ⊆ Metric.ball (0 : ℝ) δ_ax := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_ax_pos))
  have hy_ax_cont : ContinuousOn y_ax (Set.Icc 0 δ_s) :=
    hy_ax_cd.continuousOn.mono hIcc_sub_ax
  have hdφ_ax_0 : deriv φ_ax 0 = 0 := by
    have hF_d0 : DifferentiableAt ℝ F (y_ax 0) := by
      rw [hy_ax_0]
      exact ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := hF_d0.hasFDerivAt.comp_hasDerivAt 0 hy_ax_hd
    rw [hy_ax_0] at hc
    rw [hc.deriv]; exact hdF_zero_0
  refine ⟨hdF_zero_0, δ_s, y_ax, hδ_s_pos, hy_ax_cont, hy_ax_0, hy_ax_hd, ?_⟩
  intro s hs
  have hs_ball : s ∈ Metric.ball (0 : ℝ) δ_ax :=
    hIcc_sub_ax ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  refine ⟨hy_ax_in_B s hs_ball, ?_⟩
  let ψ : ℝ → ℝ := fun u => -φ_ax (u * s)
  have hus_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      u * s ∈ Metric.ball (0 : ℝ) δ_ax ∧ dist (u * s) 0 < δ_raw := by
    intro u hu
    have hus_nn : 0 ≤ u * s := mul_nonneg hu.1 (le_of_lt hs.1)
    have hus_le : u * s ≤ s := by
      calc u * s ≤ 1 * s := mul_le_mul_of_nonneg_right hu.2 (le_of_lt hs.1)
        _ = s := one_mul s
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hus_nn]
      exact lt_of_le_of_lt hus_le
        (lt_trans hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_ax_pos)))
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hus_nn]
      exact lt_of_le_of_lt hus_le
        (lt_trans hs.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_raw_pos)))
  have hψ_hd1 : ∀ u : ℝ, u * s ∈ Metric.ball (0 : ℝ) δ_ax →
      HasDerivAt ψ (-s * deriv φ_ax (u * s)) u := by
    intro u huB
    have hφ_d : DifferentiableAt ℝ φ_ax (u * s) :=
      ((hφ_ax_cd.contDiffAt (Metric.isOpen_ball.mem_nhds huB)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun v : ℝ => v * s) s u := by
      simpa using (hasDerivAt_id' u).mul_const s
    have hneg : HasDerivAt ψ (-(deriv φ_ax (u * s) * s)) u :=
      (hφ_d.hasDerivAt.comp u hlin).fun_neg
    exact hneg.congr_deriv (by ring)
  have hψ_hd2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (deriv ψ) (-(s ^ 2) * deriv (deriv φ_ax) (u * s)) u := by
    intro u hu
    have huB := (hus_mem u hu).1
    have hev_u : deriv ψ =ᶠ[nhds u] fun v : ℝ => -s * deriv φ_ax (v * s) := by
      have hc : Continuous (fun v : ℝ => v * s) := continuous_id.mul continuous_const
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds huB)] with v hv
      exact (hψ_hd1 v hv).deriv
    have hd1_d : DifferentiableAt ℝ (deriv φ_ax) (u * s) :=
      ((hd1_φ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds huB)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hlin : HasDerivAt (fun v : ℝ => v * s) s u := by
      simpa using (hasDerivAt_id' u).mul_const s
    have h2 : HasDerivAt (fun v : ℝ => -s * deriv φ_ax (v * s))
        (-s * (deriv (deriv φ_ax) (u * s) * s)) u :=
      (hd1_d.hasDerivAt.comp u hlin).const_mul (-s)
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq hev_u
  have hconv := convex_taylor_lower_bound_Icc
    (φ := ψ) (c := (2 / U_tot) * s ^ 2)
    (fun u hu => (hψ_hd1 u (hus_mem u hu).1).differentiableAt)
    (fun u hu => (hψ_hd2 u hu).differentiableAt)
    (fun u hu => by
      rw [(hψ_hd2 u hu).deriv]
      have hlt := hδ_raw_sub (hus_mem u hu).2
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hlt) (sq_nonneg s)
      have hrw1 : s ^ 2 * (-2 / U_tot) = -((2 / U_tot) * s ^ 2) := by ring
      have hrw2 : -(s ^ 2) * deriv (deriv φ_ax) (u * s) =
          -(s ^ 2 * deriv (deriv φ_ax) (u * s)) := by ring
      rw [hrw2]; rw [hrw1] at hm
      linarith only [hm])
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, φ_ax, Function.comp_apply]
    rw [zero_mul, hy_ax_0, hF0, neg_zero]
  have hdψ0 : deriv ψ 0 = 0 := by
    rw [(hψ_hd1 0 (hus_mem 0 ⟨le_rfl, zero_le_one⟩).1).deriv, zero_mul, hdφ_ax_0, mul_zero]
  have hψ1 : ψ 1 = -F (y_ax s) := by
    dsimp only [ψ, φ_ax, Function.comp_apply]; rw [one_mul]
  rw [hψ0, hdψ0, hψ1] at hconv
  have hrw_c : (0 : ℝ) + 0 + (1 / 2 : ℝ) * ((2 / U_tot) * s ^ 2) = (1 / U_tot) * s ^ 2 := by ring
  rw [hrw_c] at hconv
  have hrw_neg : -(1 / U_tot) * s ^ 2 = -((1 / U_tot) * s ^ 2) := by ring
  rw [hrw_neg]
  linarith only [hconv]

private lemma polar_transverse_nhds_of_chart (S : RotatingDegenerateVacuumExterior4)
    {y_S : Vec3 → ℝ} {U_tot : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hZ_zero_iff : ∀ w ∈ unitSphere3, S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1))
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_sub : W_tub ⊆ S.W_col)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub_W : W_inv ⊆ W_tub)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    {w_p : Vec3} (hw_p : w_p ∈ unitSphere3) (hz_p : S.sphereGen3 w_p = 0)
    {ρ_norm : ℝ} (hρ_pos : 0 < ρ_norm)
    {W_n : Vec2 → Vec3} {e_frame : Fin 2 → Vec3} {z₀ z₁ : ℝ}
    (hWn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_n (Metric.ball 0 ρ_norm))
    (hWn_sph : ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm, W_n x ∈ unitSphere3)
    (hWn_0 : W_n 0 = w_p)
    (hWn_fd : ∀ a : Fin 2, fderiv ℝ W_n 0 (basisVec2 a) = e_frame a)
    (hframe_orth : ∀ a : Fin 2, (∑ k : Fin 3, w_p k * e_frame a k) = 0)
    (hframe_onb : ∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 w_p) (e_frame a) (e_frame b) = if a = b then 1 else 0)
    (hz_norm_0 : z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - (y_S w_p) ^ 2) / (1 + (y_S w_p) ^ 2))
    (hdY0_0 : pderiv2 0 (fun x => y_S (W_n x)) 0 = (2 / U_tot) * z₁)
    (hdY1_0 : pderiv2 1 (fun x => y_S (W_n x)) 0 = -(2 / U_tot) * z₀)
    (hddY_0 : ∀ a b : Fin 2,
      pderiv2 a (pderiv2 b (fun x => y_S (W_n x))) 0 =
        if a = b then -(8 * (y_S w_p) / (U_tot * (1 + (y_S w_p) ^ 2) ^ 2)) else 0) :
    ∃ V_p : Set Vec3,
      IsOpen V_p ∧ S.Ψ₃ w_p ∈ V_p ∧ V_p ⊆ W_inv ∧
      ∀ q ∈ V_p ∩ S.Q,
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 →
        ∀ c₁ c₂ : ℝ,
          c₁ • fderiv ℝ (fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)) q +
          c₂ • fderiv ℝ σ_3 q = 0 → c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨r₀, V_q₀, Ψ_p, Ψ_p_inv, hr₀_pos, hr₀_le_ρ, hVq₀_open, hq0_Vq₀, hVq₀_sub_Winv,
    hΨ_p_cd, hΨ_inv_cd, hΨ_maps_Winv, hΨ_inv_maps, hΨ_p_0, hΨ_inv_0,
    hΨ_left, hΨ_right, hΨ_p_Q_iff, hΨ_p_hor, hΨ_p_d0, hfd_Ψ_0⟩ :=
    S.polar_normal_chart_diffeo hrt_pos hrt_le hmaps_fwd hleft hQ_iff hWinv_open hH_sub_Winv
      hw_p hρ_pos hWn_cd hWn_sph hWn_0 hWn_fd hframe_orth hframe_onb
  let f_T : Vec3 → ℝ := fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)
  have hf_T_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_T S.Ω₃ := by
    have hg00 : f_T = fun q => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hg00]
    exact (S.vacuum.smooth 0 0).comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
      show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      simpa using hq
  have hWinv_sub_Ω₃ : W_inv ⊆ S.Ω₃ := fun _ hq => S.W_col_sub (hW_sub (hWinv_sub_W hq))
  let F : Vec3 → ℝ := f_T ∘ Ψ_p
  let S_fn : Vec3 → ℝ := σ_3 ∘ Ψ_p
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (Metric.ball 0 r₀) :=
    hf_T_cd.comp hΨ_p_cd (hΨ_maps_Winv.mono_right hWinv_sub_Ω₃)
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_fn (Metric.ball 0 r₀) :=
    hσ_cd.comp hΨ_p_cd hΨ_maps_Winv
  have hslice_maps : MapsTo sliceEmbed23 (Metric.ball (0 : Vec2) r₀) (Metric.ball (0 : Vec3) r₀) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [sliceEmbed23_apply, pi_norm_lt_iff hr₀_pos]
    intro k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · simpa using hr₀_pos
    · exact lt_of_le_of_lt (norm_le_pi_norm x 0) hx
    · exact lt_of_le_of_lt (norm_le_pi_norm x 1) hx
  have hS_hor : ∀ x₀ x₁ : ℝ, (![0, x₀, x₁] : Vec3) ∈ Metric.ball 0 r₀ → S_fn ![0, x₀, x₁] = 0 := by
    intro x₀ x₁ hx
    have hx2 : (![x₀, x₁] : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [pi_norm_lt_iff hr₀_pos]
      intro a; fin_cases a
      · simpa using lt_of_le_of_lt (norm_le_pi_norm (![0, x₀, x₁] : Vec3) 1) hx
      · simpa using lt_of_le_of_lt (norm_le_pi_norm (![0, x₀, x₁] : Vec3) 2) hx
    have hse : sliceEmbed23 ![x₀, x₁] = ![0, x₀, x₁] := sliceEmbed23_apply ![x₀, x₁]
    dsimp only [S_fn, Function.comp_apply]
    refine (hσ_H _ (hΨ_maps_Winv hx)).mp ?_
    rw [← hse, hΨ_p_hor _ hx2]
    exact ⟨_, hWn_sph _ (Metric.ball_subset_ball hr₀_le_ρ hx2), rfl⟩
  have hdS0_pos : 0 < pderiv3 0 S_fn 0 := by
    have hσ_d : DifferentiableAt ℝ σ_3 (Ψ_p 0) :=
      ((hσ_cd.contDiffAt (hWinv_open.mem_nhds (hΨ_maps_Winv (Metric.mem_ball_self hr₀_pos)))).of_le
        (by simp)).differentiableAt one_ne_zero
    unfold pderiv3
    rw [(hσ_d.hasFDerivAt.comp (0 : Vec3) hΨ_p_d0.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hfd_Ψ_0, hΨ_p_0, hσ_3_rad w_p hw_p]
    exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  let Y : Vec2 → ℝ := fun x => y_S (W_n x)
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 r₀) := by
    refine hy_cd.comp (hWn_cd.mono (Metric.ball_subset_ball hr₀_le_ρ)) fun x hx => ?_
    have hw_x : euclidNormSq3 (W_n x) = 1 := hWn_sph x (Metric.ball_subset_ball hr₀_le_ρ hx)
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (W_n x)
    rw [hw_x]; norm_num
  have hy₀_pm : y_S w_p = 1 ∨ y_S w_p = -1 := (hZ_zero_iff w_p hw_p).mp hz_p
  have hy₀_sq : (y_S w_p) ^ 2 = 1 := by
    rcases hy₀_pm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hz0_zero : z₀ = 0 ∧ z₁ = 0 := by
    have h0 : z₀ ^ 2 + z₁ ^ 2 = 0 := by
      rw [hz_norm_0, hy₀_sq, sub_self, mul_zero, zero_div]
    have ha := sq_nonneg z₀
    have hb := sq_nonneg z₁
    exact ⟨by nlinarith only [h0, ha, hb], by nlinarith only [h0, ha, hb]⟩
  have hdY0 : ∀ a : Fin 2, pderiv2 a Y 0 = 0 := by
    intro a; fin_cases a
    · change pderiv2 0 Y 0 = 0; rw [hdY0_0, hz0_zero.2, mul_zero]
    · change pderiv2 1 Y 0 = 0; rw [hdY1_0, hz0_zero.1, mul_zero]
  let H_hor : Vec2 → ℝ := fun x => S.Ω_rot ^ 2 * (U_tot * (1 - Y x ^ 2) / (1 + Y x ^ 2))
  have ⟨hH0, hpH0, hppH0⟩ :
      H_hor 0 = 0 ∧
      (∀ b : Fin 2, pderiv2 b H_hor 0 = 0) ∧
      (∀ a b : Fin 2,
        pderiv2 a (pderiv2 b H_hor) 0 = if a = b then 2 * |S.Ω_rot| ^ 2 else 0) :=
    nhek_polar_horizon_jets (Ω_rot := S.Ω_rot) hr₀_pos hU_tot_pos hY_cd
      (by dsimp only [Y]; rw [hWn_0]) hy₀_sq hdY0 hddY_0
  have hF_slice_eq : ∀ x ∈ Metric.ball (0 : Vec2) r₀, (F ∘ sliceEmbed23) x = H_hor x := by
    intro x hx
    have hw_x : W_n x ∈ unitSphere3 := hWn_sph x (Metric.ball_subset_ball hr₀_le_ρ hx)
    dsimp only [Function.comp_apply, F]
    rw [hΨ_p_hor x hx]
    dsimp only [f_T, H_hor]
    rw [S.killingNorm_stationary_on_horizonSection3 hw_x, hP_sph _ hw_x]
  have h0_Br₀2 : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀_pos
  have hev_FH : (F ∘ sliceEmbed23) =ᶠ[nhds (0 : Vec2)] H_hor := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_Br₀2] with x hx
    exact hF_slice_eq x hx
  have hslice_0 : sliceEmbed23 0 = 0 := map_zero sliceEmbed23
  have hF0 : F 0 = 0 := by
    have h1 := hF_slice_eq 0 h0_Br₀2
    rw [Function.comp_apply, hslice_0] at h1
    exact h1.trans hH0
  have hpF_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 k F) (Metric.ball 0 r₀) :=
    fun k => (hF_cd.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hdF_succ : ∀ b : Fin 2, pderiv3 b.succ F 0 = 0 := by
    intro b
    have hF_d0 : DifferentiableAt ℝ F (sliceEmbed23 0) := by
      rw [hslice_0]
      exact ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [← hslice_0, ← pderiv2_comp_sliceEmbed23 hF_d0 b]
    unfold pderiv2
    rw [hev_FH.fderiv_eq]
    exact hpH0 b
  have hddF0 : ∀ a b : Fin 2,
      pderiv3 a.succ (pderiv3 b.succ F) 0 = if a = b then 2 * |S.Ω_rot| ^ 2 else 0 := by
    intro a b
    have hpF_d0 : DifferentiableAt ℝ (pderiv3 b.succ F) (sliceEmbed23 0) := by
      rw [hslice_0]
      exact (((hpF_cd b.succ).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [← hslice_0, ← pderiv2_comp_sliceEmbed23 hpF_d0 a]
    have hev_p : ((pderiv3 b.succ F) ∘ sliceEmbed23) =ᶠ[nhds (0 : Vec2)] pderiv2 b H_hor := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_Br₀2] with x hx
      have hF_dx : DifferentiableAt ℝ F (sliceEmbed23 x) :=
        ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hslice_maps hx))).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [Function.comp_apply, ← pderiv2_comp_sliceEmbed23 hF_dx b]
      have hev_x : (F ∘ sliceEmbed23) =ᶠ[nhds x] H_hor := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        exact hF_slice_eq z hz
      unfold pderiv2
      rw [hev_x.fderiv_eq]
    unfold pderiv2 at *
    rw [hev_p.fderiv_eq]
    exact hppH0 a b
  obtain ⟨hdF_zero_0, δ_s, y_ax, hδ_s_pos, hy_ax_cont, hy_ax_0, hy_ax_hd, hy_ax_neg⟩ :=
    S.polar_axis_taylor_bound hU_tot_pos hA_sph hw_p hz_p hy₀_sq hr₀_pos
      hVq₀_open hq0_Vq₀ (hVq₀_sub_Winv.trans (hWinv_sub_W.trans hW_sub))
      hΨ_inv_cd hΨ_inv_maps hΨ_p_0 hΨ_inv_0 hΨ_left hΨ_right hΨ_p_d0 hfd_Ψ_0
      hF_cd (fun _ _ => rfl) hF0
  have hdF0 : ∀ k : Fin 3, pderiv3 k F 0 = 0 := by
    intro k; fin_cases k
    · exact hdF_zero_0
    · exact hdF_succ 0
    · exact hdF_succ 1
  have hω₀_pos : 0 < |S.Ω_rot| := abs_pos.mpr S.Ω_rot_ne_zero
  have hc₀_pos : 0 < 1 / U_tot := div_pos one_pos hU_tot_pos
  obtain ⟨r_star, hr_star_pos, hr_star_lt, hindep_y⟩ :=
    polar_chart_linear_indep_of_convex hr₀_pos hω₀_pos hc₀_pos hF_cd hS_cd hF0 hdF0 hddF0
      hS_hor hdS0_pos hδ_s_pos hy_ax_cont hy_ax_0 hy_ax_hd hy_ax_neg
  let V_p : Set Vec3 := {q ∈ V_q₀ | Ψ_p_inv q ∈ Metric.ball (0 : Vec3) r_star}
  have hVp_open : IsOpen V_p :=
    hΨ_inv_cd.continuousOn.isOpen_inter_preimage hVq₀_open Metric.isOpen_ball
  have hq0_Vp : S.Ψ₃ w_p ∈ V_p :=
    ⟨hq0_Vq₀, by rw [hΨ_inv_0]; exact Metric.mem_ball_self hr_star_pos⟩
  refine ⟨V_p, hVp_open, hq0_Vp, fun _ hq => hVq₀_sub_Winv hq.1, ?_⟩
  intro q ⟨hq_Vp, hq_Q⟩ hfq_0 c₁ c₂ hdep_q
  let y : Vec3 := Ψ_p_inv q
  have hy_star : y ∈ Metric.ball (0 : Vec3) r_star := hq_Vp.2
  have hy_B₀ : y ∈ Metric.ball (0 : Vec3) r₀ :=
    Metric.ball_subset_ball (le_of_lt hr_star_lt) hy_star
  have hΨ_y : Ψ_p y = q := hΨ_right q hq_Vp.1
  have hy0_pos : 0 < y 0 := (hΨ_p_Q_iff y hy_B₀).mp (by rwa [hΨ_y])
  have hFy_0 : F y = 0 := by dsimp only [F, Function.comp_apply]; rwa [hΨ_y]
  have hΨ_dy : DifferentiableAt ℝ Ψ_p y :=
    ((hΨ_p_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy_B₀)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hf_T_dq : DifferentiableAt ℝ f_T q :=
    ((hf_T_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds (hWinv_sub_Ω₃ (hVq₀_sub_Winv hq_Vp.1)))).of_le
      (by simp)).differentiableAt one_ne_zero
  have hσ_dq : DifferentiableAt ℝ σ_3 q :=
    ((hσ_cd.contDiffAt (hWinv_open.mem_nhds (hVq₀_sub_Winv hq_Vp.1))).of_le
      (by simp)).differentiableAt one_ne_zero
  apply hindep_y y hy_star hy0_pos hFy_0 c₁ c₂
  intro k
  have hf_T_at : HasFDerivAt f_T (fderiv ℝ f_T q) (Ψ_p y) := by
    rw [hΨ_y]; exact hf_T_dq.hasFDerivAt
  have hσ_at : HasFDerivAt σ_3 (fderiv ℝ σ_3 q) (Ψ_p y) := by
    rw [hΨ_y]; exact hσ_dq.hasFDerivAt
  have hF_k : pderiv3 k F y = fderiv ℝ f_T q (fderiv ℝ Ψ_p y (basisVec3 k)) := by
    unfold pderiv3
    rw [(hf_T_at.comp y hΨ_dy.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have hS_k : pderiv3 k S_fn y = fderiv ℝ σ_3 q (fderiv ℝ Ψ_p y (basisVec3 k)) := by
    unfold pderiv3
    rw [(hσ_at.comp y hΨ_dy.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  rw [hF_k, hS_k]
  have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (fderiv ℝ Ψ_p y (basisVec3 k))) hdep_q
  simpa only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul] using happ

/-- **Polar Transverse Neighborhood Theorem**: at any horizon pole `w_p ∈ unitSphere3` where
`S.sphereGen3 w_p = 0`, there is an open neighborhood `V_p ⊆ W_inv` of `S.Ψ₃ w_p` on which
`df_T` and `dσ_3` are linearly independent at every exterior ergosurface point
`q ∈ V_p ∩ S.Q` (`f_T q = 0`). -/
theorem polar_transverse_nhds (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hZ_zero_iff : ∀ w ∈ unitSphere3, S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1))
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_sub : W_tub ⊆ S.W_col)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub_W : W_inv ⊆ W_tub)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    {w_p : Vec3} (hw_p : w_p ∈ unitSphere3) (hz_p : S.sphereGen3 w_p = 0) :
    ∃ V_p : Set Vec3,
      IsOpen V_p ∧ S.Ψ₃ w_p ∈ V_p ∧ V_p ⊆ W_inv ∧
      ∀ q ∈ V_p ∩ S.Q,
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 →
        ∀ c₁ c₂ : ℝ,
          c₁ • fderiv ℝ (fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)) q +
          c₂ • fderiv ℝ σ_3 q = 0 → c₁ = 0 ∧ c₂ = 0 := by
  have hw_union : w_p ∈ hemiCap3 0 ∪ hemiCap3 1 := by rw [hemiCap3_cover]; exact hw_p
  obtain ⟨i, hw_cap⟩ : ∃ i : Fin 2, w_p ∈ hemiCap3 i := by
    rcases hw_union with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨U_cap, ρ_norm, hρ_pos, hUcap_open, hcap_sub_U, hU_sub_open,
    hnorm_cd, hnorm_sph, _, hnorm_zero, hnorm_fderiv_zero, hnormMetric_zero,
    hpderiv_normMetric_zero⟩ := S.hemiNormalChart3_props i
  have hw_Ucap : w_p ∈ U_cap := hcap_sub_U hw_cap
  have hw_Usph : w_p ∈ U_cap ∩ unitSphere3 := ⟨hw_Ucap, hw_p⟩
  obtain ⟨_, hframe_orth, hframe_onb, _, _⟩ := S.hemiCap3_frame_props i hw_cap
  have hWn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiNormalChart3 i w_p) (Metric.ball 0 ρ_norm) :=
    (hnorm_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hx => ⟨hw_Ucap, hx⟩).congr fun _ _ => rfl
  have ⟨hz_norm_0, hdY0_0, hdY1_0, _, _, _, _, hddY_0⟩ :=
    S.hemiNormalChart3_nhek_jets hU_tot_pos hU_hd hy_def hy_cd hP_sph i
      hρ_pos hUcap_open hU_sub_open hnorm_cd hnorm_sph hnorm_zero hnorm_fderiv_zero
      hnormMetric_zero hpderiv_normMetric_zero w_p hw_Usph
  exact S.polar_transverse_nhds_of_chart
    (W_n := S.hemiNormalChart3 i w_p)
    (e_frame := fun a => S.hemiFrame3 i a w_p)
    (z₀ := S.hemiNormalZ2 i 0 w_p 0)
    (z₁ := S.hemiNormalZ2 i 1 w_p 0)
    hU_tot_pos hy_cd hP_sph hZ_zero_iff hA_sph
    hrt_pos hrt_le hW_sub hmaps_fwd hleft hQ_iff
    hWinv_open hWinv_sub_W hH_sub_Winv hσ_cd hσ_H hσ_3_rad
    hw_p hz_p hρ_pos hWn_cd (fun x hx => hnorm_sph w_p hw_Ucap x hx)
    (hnorm_zero w_p hw_Usph) (hnorm_fderiv_zero w_p hw_Usph) hframe_orth hframe_onb
    hz_norm_0 hdY0_0 hdY1_0 hddY_0

/-- **Global Collar Gradient Nondegeneracy and Ergosurface Transversality Threshold**:
for the `S¹`-averaged smooth collar defining function `σ_3` on `W_inv`, compactness of
`{q ∈ W_inv | |σ_3 q| ≤ 2 δ₀}` together with `polar_transverse_nhds` at the two horizon poles
yields a threshold `δ_th ∈ (0, δ₀]` below which `dσ_3 ≠ 0` everywhere on `W_inv ∩ S.Q` and
`{σ_3 = δ}` meets the spatial ergosurface `{g(T, T)(0, ·) = 0}` transversely. -/
theorem exists_transverse_collar_threshold (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hZ_zero_iff : ∀ w ∈ unitSphere3, S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1))
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_sub : W_tub ⊆ S.W_col)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀)
    (hWinv_open : IsOpen W_inv) (hWinv_sub_W : W_inv ⊆ W_tub)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_Q : ∀ q ∈ W_inv, q ∈ S.Q ↔ 0 < σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hsublevel_compact : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ₀ →
      IsCompact {q ∈ W_inv | |σ_3 q| ≤ c} ∧ IsClosed {q ∈ W_inv | |σ_3 q| ≤ c})
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2)) :
    ∃ δ_th : ℝ,
      0 < δ_th ∧ δ_th ≤ δ₀ ∧
      (∀ q ∈ W_inv ∩ S.Q, σ_3 q ≤ δ_th → fderiv ℝ σ_3 q ≠ 0) ∧
      (∀ q ∈ W_inv ∩ S.Q,
        σ_3 q ≤ δ_th →
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 →
        ∀ c₁ c₂ : ℝ,
          c₁ • fderiv ℝ (fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)) q +
          c₂ • fderiv ℝ σ_3 q = 0 → c₁ = 0 ∧ c₂ = 0) := by
  let f_T : Vec3 → ℝ := fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)
  let Bad : Vec3 → Prop := fun q =>
    fderiv ℝ σ_3 q = 0 ∨
      (f_T q = 0 ∧ ∃ c₁ c₂ : ℝ, ¬(c₁ = 0 ∧ c₂ = 0) ∧
        c₁ • fderiv ℝ f_T q + c₂ • fderiv ℝ σ_3 q = 0)
  suffices hex : ∃ δ_th : ℝ, 0 < δ_th ∧ δ_th ≤ δ₀ ∧
      ∀ q ∈ W_inv ∩ S.Q, σ_3 q ≤ δ_th → ¬Bad q by
    rcases hex with ⟨δ_th, hδ_pos, hδ_le, hgood⟩
    refine ⟨δ_th, hδ_pos, hδ_le, ?_, ?_⟩
    · intro q hq hle h0
      exact hgood q hq hle (Or.inl h0)
    · intro q hq hle hf0 c₁ c₂ hdep
      by_contra hnot
      exact hgood q hq hle (Or.inr ⟨hf0, c₁, c₂, hnot, hdep⟩)
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ q : Vec3,
      q ∈ W_inv ∩ S.Q ∧ σ_3 q ≤ δ₀ / ((n : ℝ) + 1) ∧ Bad q := by
    intro n
    have hp : 0 < δ₀ / ((n : ℝ) + 1) := div_pos hδ₀_pos (by positivity)
    have hl : δ₀ / ((n : ℝ) + 1) ≤ δ₀ :=
      div_le_self (le_of_lt hδ₀_pos) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
    exact hno _ hp hl
  choose q_n hq_mem hq_le hq_bad using hseq
  let K : Set Vec3 := {q ∈ W_inv | |σ_3 q| ≤ 2 * δ₀}
  have hK_cpt : IsCompact K := (hsublevel_compact (2 * δ₀) (by positivity) le_rfl).1
  have hqn_K : ∀ n : ℕ, q_n n ∈ K := by
    intro n
    have hpos : 0 < σ_3 (q_n n) := (hσ_Q _ (hq_mem n).1).mp (hq_mem n).2
    have hle : σ_3 (q_n n) ≤ δ₀ :=
      (hq_le n).trans (div_le_self (le_of_lt hδ₀_pos)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]))
    exact ⟨(hq_mem n).1, by rw [abs_of_pos hpos]; linarith⟩
  obtain ⟨q_star, hq_star_K, φ, hφ_mono, hφ_lim⟩ := hK_cpt.tendsto_subseq hqn_K
  have hq_star_Winv : q_star ∈ W_inv := hq_star_K.1
  have hσ_lim : Tendsto (fun n => σ_3 (q_n (φ n))) atTop (nhds (σ_3 q_star)) :=
    (hσ_cd.continuousOn.continuousAt (hWinv_open.mem_nhds hq_star_Winv)).tendsto.comp hφ_lim
  have hzero_lim : Tendsto (fun n : ℕ => δ₀ / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := δ₀)).div_atTop (h1.comp hφ_mono.tendsto_atTop)
  have hσ_star_0 : σ_3 q_star = 0 := by
    have hge : 0 ≤ σ_3 q_star :=
      ge_of_tendsto hσ_lim (Eventually.of_forall fun n =>
        le_of_lt ((hσ_Q _ (hq_mem (φ n)).1).mp (hq_mem (φ n)).2))
    have hle : σ_3 q_star ≤ 0 :=
      le_of_tendsto_of_tendsto hσ_lim hzero_lim
        (Eventually.of_forall fun n => hq_le (φ n))
    exact le_antisymm hle hge
  have hq_star_H : q_star ∈ S.horizonSection3 := (hσ_H q_star hq_star_Winv).mpr hσ_star_0
  rcases hq_star_H with ⟨w_star, hw_star, hqw_eq⟩
  let v₀ : Vec3 := spatialProj4 (S.outwardNull4 w_star)
  have hdfσ_cont : ContinuousOn (fun q => fderiv ℝ σ_3 q v₀) W_inv :=
    (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp_continuousOn
      (hσ_cd.continuousOn_fderiv_of_isOpen hWinv_open (by simp))
  have hdfσ_pos_star : 0 < fderiv ℝ σ_3 q_star v₀ := by
    rw [← hqw_eq, hσ_3_rad w_star hw_star]
    exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hev_df_ne : ∀ᶠ n in atTop, fderiv ℝ σ_3 (q_n (φ n)) ≠ 0 := by
    have hlim := (hdfσ_cont.continuousAt (hWinv_open.mem_nhds hq_star_Winv)).tendsto.comp hφ_lim
    filter_upwards [hlim.eventually (lt_mem_nhds hdfσ_pos_star)] with n hn h0
    dsimp only [Function.comp_apply] at hn
    rw [h0, _root_.zero_apply] at hn
    exact lt_irrefl 0 hn
  have hev_dep : ∀ᶠ n in atTop,
      f_T (q_n (φ n)) = 0 ∧ ∃ c₁ c₂ : ℝ, ¬(c₁ = 0 ∧ c₂ = 0) ∧
        c₁ • fderiv ℝ f_T (q_n (φ n)) + c₂ • fderiv ℝ σ_3 (q_n (φ n)) = 0 := by
    filter_upwards [hev_df_ne] with n hne
    rcases hq_bad (φ n) with h0 | hdep
    · exact False.elim (hne h0)
    · exact hdep
  have hf_T_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_T S.Ω₃ := by
    have hg00 : f_T = fun q => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hg00]
    exact (S.vacuum.smooth 0 0).comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
      show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      simpa using hq
  have hq_star_Ω : q_star ∈ S.Ω₃ := S.W_col_sub (hW_sub (hWinv_sub_W hq_star_Winv))
  have hf_lim : Tendsto (fun n => f_T (q_n (φ n))) atTop (nhds (f_T q_star)) :=
    (hf_T_cd.continuousOn.continuousAt (S.isOpen_Ω₃.mem_nhds hq_star_Ω)).tendsto.comp hφ_lim
  have hf_ev0 : (fun n => f_T (q_n (φ n))) =ᶠ[atTop] fun _ => (0 : ℝ) :=
    hev_dep.mono fun _ hn => hn.1
  have hf_star_0 : f_T (S.Ψ₃ w_star) = 0 := by
    rw [hqw_eq]
    exact tendsto_nhds_unique hf_lim (tendsto_const_nhds.congr' hf_ev0.symm)
  have hP_zero : S.horizonOrbitNormSq3 w_star = 0 := by
    have h1 := S.killingNorm_stationary_on_horizonSection3 hw_star
    change f_T (S.Ψ₃ w_star) = S.Ω_rot ^ 2 * S.horizonOrbitNormSq3 w_star at h1
    rw [hf_star_0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 S.Ω_rot_ne_zero)
  have hz_star : S.sphereGen3 w_star = 0 := by
    rw [hZ_zero_iff w_star hw_star]
    have h1 := hP_sph w_star hw_star
    rw [hP_zero] at h1
    have hden_ne : 1 + y_S w_star ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    have hnum_0 : U_tot * (1 - y_S w_star ^ 2) = 0 :=
      (div_eq_zero_iff.mp h1.symm).resolve_right hden_ne
    have hsq_1 : y_S w_star ^ 2 = 1 := by
      have hsub : 1 - y_S w_star ^ 2 = 0 :=
        (mul_eq_zero.mp hnum_0).resolve_left (ne_of_gt hU_tot_pos)
      linarith
    exact sq_eq_one_iff.mp hsq_1
  obtain ⟨V_p, hVp_open, hq_Vp, _, hindep_Vp⟩ :=
    S.polar_transverse_nhds hU_tot_pos hU_hd hy_def hy_cd hP_sph hZ_zero_iff hA_sph
      hrt_pos hrt_le hW_sub hmaps_fwd hleft hQ_iff
      hWinv_open hWinv_sub_W hH_sub_Winv hσ_cd hσ_H hσ_3_rad
      hw_star hz_star
  rw [hqw_eq] at hq_Vp
  have hev_Vp : ∀ᶠ n in atTop, q_n (φ n) ∈ V_p :=
    hφ_lim.eventually (hVp_open.mem_nhds hq_Vp)
  obtain ⟨n, hn_Vp, hn_f0, c₁, c₂, hnot0, hdep_n⟩ := (hev_Vp.and hev_dep).exists
  exact hnot0 (hindep_Vp (q_n (φ n)) ⟨hn_Vp, (hq_mem (φ n)).2⟩ hn_f0 c₁ c₂ hdep_n)

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
