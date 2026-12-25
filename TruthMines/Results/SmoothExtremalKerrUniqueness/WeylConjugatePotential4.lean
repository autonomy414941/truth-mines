module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylConjugateAndAxis4

/-!
# Global Smooth Weyl Conjugate Coordinate `z_Weyl`, Horizon Jets, & Axis Decomposition

Completes Stage IIa of `SmoothExtremalKerrUniqueness`:

1. **Unified Stationary `rot23` Bochner Chart (`exists_stationary_rot23_bochner_chart4`)**:
   Around any spatial fixed point `q₀ ∈ E_col.W_ext` (`E_col.Z_ext (0, q₀) = 0`, covering both
   interior symmetry-axis points and null `κ = 0` horizon–axis pole corners), Euclidean `S¹`
   averaging, `3 × 3` Gram–Schmidt orthonormalization, `SO(3)` generator alignment with effective
   frequency `ω = 1`, and an `S¹`-averaged time gauge shift `T_avg` construct a local `C^∞`
   `rot23Map4`-equivariant chart `Φ_chart : rot23Box4 δ ≃ stationaryCylinder4 V_q` pushing
   `∂_0 ↦ T` and `rot23Vec4 ↦ E_col.Z_ext`, with `0 < h 0 2 2 = h 0 3 3`.
2. **Covariant `σ_3²` Horizon Cancellation & Global Integration (`exists_weyl_conjugate_potential_data4`)**:
   Factors `W₃ = σ_3² W̃₃` (`W̃₃|_{∂Q} = 4(1 - y_S²)`) and `A_σ = σ_3 N_A` across the degenerate
   horizon `∂Q`, verifies `(∂_2² + ∂_3²)(W̃₄ ∘ Φ_chart)(0) > 0` at every horizon–axis pole corner,
   glues all local `C^∞` witnesses across `W_ball' = S₀.Ψ₃ '' exteriorBall3 r_ball'` via
   `exists_smooth_extension_from_open_dense3`, and integrates via
   `exists_smooth_potential_on_exteriorBall3` to obtain `z_Weyl ∈ C^∞(W_ball')`.
3. **Horizon Vanishing, Outward Null Jet, & Two-Component Axis Calibration**:
   Proves `z_Weyl|_{∂Q} ≡ 0`, outward null radial derivative
   `fderiv ℝ z_Weyl (S₀.Ψ₃ w) (spatialProj4 (S₀.outwardNull4 w)) = 2 * y_W w / (1 + y_W w ^ 2)`,
   `fderiv ℝ z_Weyl q ≠ 0` on `(S₀.Q ∪ ∂Q) ∩ Axis₃`, and decomposes
   `{q ∈ S₀.Q | A.Z (0, q) = 0} = Γ_+ ⊔ Γ_-` with `z_Weyl > 0`, `u₃ ≡ +4 M a_W` on `Γ_+` and
   `z_Weyl < 0`, `u₃ ≡ -4 M a_W` on `Γ_-`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-! ### 1. `3 × 3` Gram–Schmidt, `rot23` origin signature, & unified stationary Bochner chart -/

/-- Upper-triangular `3 × 3` Gram–Schmidt orthonormalization of a symmetric positive-definite
matrix `G : Matrix (Fin 3) (Fin 3) ℝ`: constructs `S₃` with `0 < S₃.det` (`IsUnit S₃.det`) and
`S₃.transpose * G * S₃ = 1`. -/
lemma gramSchmidt3_of_posDef
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hsym : G.transpose = G)
    (hpos : ∀ v : Vec3, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * G i j * v j) :
    ∃ S₃ : Matrix (Fin 3) (Fin 3) ℝ,
      0 < S₃.det ∧ IsUnit S₃.det ∧ S₃.transpose * G * S₃ = 1 := by
  let B : Vec3 → Vec3 → ℝ := fun u v => ∑ i : Fin 3, ∑ j : Fin 3, u i * G i j * v j
  have hB_sym : ∀ u v : Vec3, B u v = B v u := by
    intro u v
    have hGij : ∀ i j : Fin 3, G i j = G j i := fun i j => by
      have := congr_fun (congr_fun hsym j) i
      simpa [Matrix.transpose_apply] using this
    dsimp [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hGij i j]; ring
  have hB_smul_l : ∀ (c : ℝ) (u v : Vec3), B (c • u) v = c * B u v := by
    intro c u v; dsimp only [B]; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hB_smul_r : ∀ (c : ℝ) (u v : Vec3), B u (c • v) = c * B u v := by
    intro c u v; rw [hB_sym, hB_smul_l, hB_sym]
  have hB_sub_l : ∀ u₁ u₂ v : Vec3, B (u₁ - u₂) v = B u₁ v - B u₂ v := by
    intro u₁ u₂ v; dsimp only [B]; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
  have hB_sub_r : ∀ u v₁ v₂ : Vec3, B u (v₁ - v₂) = B u v₁ - B u v₂ := by
    intro u v₁ v₂; rw [hB_sym, hB_sub_l, hB_sym v₁ u, hB_sym v₂ u]
  let e₀ : Vec3 := ![1, 0, 0]
  let e₁ : Vec3 := ![0, 1, 0]
  let e₂ : Vec3 := ![0, 0, 1]
  have he₀_ne : e₀ ≠ 0 := by intro h; have := congr_fun h 0; norm_num [e₀] at this
  have hd₀_pos : 0 < B e₀ e₀ := hpos e₀ he₀_ne
  let c₀ : ℝ := (Real.sqrt (B e₀ e₀))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr hd₀_pos)
  let u₀ : Vec3 := c₀ • e₀
  have hu₀_norm : B u₀ u₀ = 1 := by
    dsimp [u₀, c₀]
    rw [hB_smul_l, hB_smul_r, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (le_of_lt hd₀_pos),
        inv_mul_cancel₀ (ne_of_gt hd₀_pos)]
  let w₁ : Vec3 := e₁ - (B u₀ e₁) • u₀
  have hw₁_ne : w₁ ≠ 0 := by
    intro h; have := congr_fun h 1
    simp [w₁, u₀, e₀, e₁] at this
  have hd₁_pos : 0 < B w₁ w₁ := hpos w₁ hw₁_ne
  let c₁ : ℝ := (Real.sqrt (B w₁ w₁))⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (Real.sqrt_pos.mpr hd₁_pos)
  let u₁ : Vec3 := c₁ • w₁
  have hu₀_w₁ : B u₀ w₁ = 0 := by
    dsimp [w₁]; rw [hB_sub_r, hB_smul_r, hu₀_norm, mul_one, sub_self]
  have hu₀_u₁ : B u₀ u₁ = 0 := by
    dsimp [u₁]; rw [hB_smul_r, hu₀_w₁, mul_zero]
  have hu₁_norm : B u₁ u₁ = 1 := by
    dsimp [u₁, c₁]
    rw [hB_smul_l, hB_smul_r, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (le_of_lt hd₁_pos),
        inv_mul_cancel₀ (ne_of_gt hd₁_pos)]
  let w₂ : Vec3 := (e₂ - (B u₀ e₂) • u₀) - (B u₁ e₂) • u₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h; have := congr_fun h 2
    simp [w₂, u₁, w₁, u₀, e₀, e₁, e₂] at this
  have hd₂_pos : 0 < B w₂ w₂ := hpos w₂ hw₂_ne
  let c₂ : ℝ := (Real.sqrt (B w₂ w₂))⁻¹
  have hc₂_pos : 0 < c₂ := inv_pos.mpr (Real.sqrt_pos.mpr hd₂_pos)
  let u₂ : Vec3 := c₂ • w₂
  have hu₀_w₂ : B u₀ w₂ = 0 := by
    dsimp only [w₂]
    rw [hB_sub_r, hB_sub_r, hB_smul_r (B u₀ e₂) u₀ u₀, hB_smul_r (B u₁ e₂) u₀ u₁,
        hu₀_norm, hu₀_u₁, mul_one, mul_zero, sub_self, sub_zero]
  have hu₁_w₂ : B u₁ w₂ = 0 := by
    dsimp only [w₂]
    rw [hB_sub_r, hB_sub_r, hB_smul_r (B u₀ e₂) u₁ u₀, hB_smul_r (B u₁ e₂) u₁ u₁,
        hB_sym u₁ u₀, hu₀_u₁, hu₁_norm, mul_zero, sub_zero, mul_one, sub_self]
  have hu₀_u₂ : B u₀ u₂ = 0 := by dsimp only [u₂]; rw [hB_smul_r, hu₀_w₂, mul_zero]
  have hu₁_u₂ : B u₁ u₂ = 0 := by dsimp only [u₂]; rw [hB_smul_r, hu₁_w₂, mul_zero]
  have hu₂_norm : B u₂ u₂ = 1 := by
    dsimp only [u₂, c₂]
    rw [hB_smul_l, hB_smul_r, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (le_of_lt hd₂_pos),
        inv_mul_cancel₀ (ne_of_gt hd₂_pos)]
  let col : Fin 3 → Vec3 := ![u₀, u₁, u₂]
  let S₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => col j i
  have hdet : S₃.det = c₀ * c₁ * c₂ := by
    rw [Matrix.det_fin_three]
    simp [S₃, col, u₀, u₁, u₂, w₁, w₂, e₀, e₁, e₂]
  have hdet_pos : 0 < S₃.det := by rw [hdet]; positivity
  refine ⟨S₃, hdet_pos, isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos), ?_⟩
  have hentry : ∀ a b : Fin 3, (S₃.transpose * G * S₃) a b = B (col a) (col b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, S₃, Matrix.of_apply, B, Finset.sum_mul]
    rw [Finset.sum_comm]
  ext a b
  rw [hentry a b]
  fin_cases a <;> fin_cases b
  · exact hu₀_norm
  · exact hu₀_u₁
  · exact hu₀_u₂
  · exact (hB_sym u₁ u₀).trans hu₀_u₁
  · exact hu₁_norm
  · exact hu₁_u₂
  · exact (hB_sym u₂ u₀).trans hu₀_u₂
  · exact (hB_sym u₂ u₁).trans hu₁_u₂
  · exact hu₂_norm

/-- Block-diagonality and transverse spatial positivity `0 < h 0 2 2 = h 0 3 3` at the origin `0`
of any `rot23Map4`-invariant smooth Lorentzian metric `h` on `rot23Box4 δ` (`δ > 0`), valid whether
`∂_0` is timelike, null (as at the `κ = 0` horizon–axis pole corners), or spacelike. -/
lemma rot23_metric_at_zero_props4
    {δ : ℝ} (hδ : 0 < δ) {h : Sym2Field4}
    (hh : IsSmoothLorentzianMetric4 h (rot23Box4 δ))
    (hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ, pullbackSym2_4 (rot23Map4 θ) h z = h z) :
    h 0 0 2 = 0 ∧ h 0 0 3 = 0 ∧ h 0 1 2 = 0 ∧ h 0 1 3 = 0 ∧
    h 0 2 0 = 0 ∧ h 0 3 0 = 0 ∧ h 0 2 1 = 0 ∧ h 0 3 1 = 0 ∧
    h 0 2 3 = 0 ∧ h 0 3 2 = 0 ∧ h 0 3 3 = h 0 2 2 ∧ 0 < h 0 2 2 := by
  have h0_B : (0 : Vec4) ∈ rot23Box4 δ := zero_mem_rot23Box4 hδ
  have hsym : ∀ a b : Fin 4, h 0 a b = h 0 b a := fun a b => by
    have := congr_fun (congr_fun (hh.lorentzian 0 h0_B).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hrot0 : ∀ θ : ℝ, (rot23Mat4 θ).transpose * h 0 * rot23Mat4 θ = h 0 := by
    intro θ
    have hpb := hh_rot θ 0 h0_B
    have hr0 : rot23Map4 θ 0 = 0 := by ext μ; fin_cases μ <;> simp [rot23Map4]
    change (jacobianMat4 (rot23Map4 θ) 0).transpose * h (rot23Map4 θ 0) *
      jacobianMat4 (rot23Map4 θ) 0 = h 0 at hpb
    rwa [jacobianMat4_rot23Map4, hr0] at hpb
  have hpi := hrot0 Real.pi
  have h02 : h 0 0 2 = 0 := by
    have := congr_fun (congr_fun hpi 0) 2
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    linarith
  have h03 : h 0 0 3 = 0 := by
    have := congr_fun (congr_fun hpi 0) 3
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    linarith
  have h12 : h 0 1 2 = 0 := by
    have := congr_fun (congr_fun hpi 1) 2
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    linarith
  have h13 : h 0 1 3 = 0 := by
    have := congr_fun (congr_fun hpi 1) 3
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    linarith
  have h20 : h 0 2 0 = 0 := (hsym 2 0).trans h02
  have h30 : h 0 3 0 = 0 := (hsym 3 0).trans h03
  have h21 : h 0 2 1 = 0 := (hsym 2 1).trans h12
  have h31 : h 0 3 1 = 0 := (hsym 3 1).trans h13
  have hpi2 := hrot0 (Real.pi / 2)
  have h33_eq : h 0 3 3 = h 0 2 2 := by
    have := congr_fun (congr_fun hpi2 2) 2
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    exact this
  have h23 : h 0 2 3 = 0 := by
    have := congr_fun (congr_fun hpi2 2) 3
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at this
    linarith [hsym 2 3]
  have h32 : h 0 3 2 = 0 := (hsym 3 2).trans h23
  -- Use `IsLorentzianMatrix4.timelike_split` on the 2-plane `span{e_2, e_3}`:
  obtain ⟨t, _, ht_orth_pos⟩ := (hh.lorentzian 0 h0_B).timelike_split
  have h22_pos : 0 < h 0 2 2 := by
    by_cases ht23 : (t 2) ^ 2 + (t 3) ^ 2 = 0
    · have ht2 : t 2 = 0 := by nlinarith [sq_nonneg (t 2), sq_nonneg (t 3)]
      have ht3 : t 3 = 0 := by nlinarith [sq_nonneg (t 2), sq_nonneg (t 3)]
      let u : Vec4 := ![0, 0, 1, 0]
      have hu_ne : u ≠ 0 := by intro hc; have := congr_fun hc 2; norm_num [u] at this
      have horth : bilinForm4 (h 0) t u = 0 := by
        unfold bilinForm4
        simp [u, Fin.sum_univ_four, h02, h12, h32, ht2, ht3]
      have hqp := ht_orth_pos u horth hu_ne
      unfold quadForm4 bilinForm4 at hqp
      simpa [u, Fin.sum_univ_four] using hqp
    · let u : Vec4 := ![0, 0, -(t 3), t 2]
      have hsum_pos : 0 < (t 2) ^ 2 + (t 3) ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm ht23)
      have hu_ne : u ≠ 0 := by
        intro hc
        have hc2 : -(t 3) = 0 := by simpa [u] using congr_fun hc 2
        have hc3 : t 2 = 0 := by simpa [u] using congr_fun hc 3
        have : (t 2) ^ 2 + (t 3) ^ 2 = 0 := by rw [hc3]; nlinarith [hc2]
        exact ht23 this
      have horth : bilinForm4 (h 0) t u = 0 := by
        unfold bilinForm4
        simp only [u, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, add_zero, zero_add]
        rw [h02, h03, h12, h13, h23, h32, h33_eq]
        ring
      have hqp := ht_orth_pos u horth hu_ne
      have hq_eq : quadForm4 (h 0) u = h 0 2 2 * ((t 2) ^ 2 + (t 3) ^ 2) := by
        unfold quadForm4 bilinForm4
        simp only [u, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          mul_zero, zero_mul, add_zero, zero_add]
        rw [h23, h32, h33_eq]
        ring
      rw [hq_eq] at hqp
      exact pos_of_mul_pos_left hqp (le_of_lt hsum_pos)
  exact ⟨h02, h03, h12, h13, h20, h30, h21, h31, h23, h32, h33_eq, h22_pos⟩

/-- Cross-product quotient 1-form associated with an arbitrary scalar invariant `W_fn : Vec4 → ℝ`:
`crossQuotientForm4 g T Z W_fn x σ = -(√(-det g(x)) / (2 * W_fn x)) * ∑ ε_{μνασ} T^μ Z^ν g^{αλ} ∂_λ W_fn`.
When `W_fn = orbitAreaInvariant4 T Z g`, this agrees definitionally with
`weylConjugateOneForm4 g T Z`. -/
def crossQuotientForm4 (g : Sym2Field4) (T Z : VecField4) (W_fn : Vec4 → ℝ) (x : Vec4) : Vec4 :=
  fun σ =>
    -(Real.sqrt (-(g x).det) / (2 * W_fn x)) *
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * T x μ * Z x ν * (g x)⁻¹ α lam * pderiv4 lam W_fn x

lemma crossQuotientForm4_eq_weylConjugateOneForm4 (g : Sym2Field4) (T Z : VecField4) (x : Vec4) :
    crossQuotientForm4 g T Z (orbitAreaInvariant4 T Z g) x = weylConjugateOneForm4 g T Z x :=
  rfl

/-- Oriented diffeomorphism pullback law for `crossQuotientForm4` with an arbitrary `C^∞` scalar
`W_dst`: `(J.det / |J.det|) * (Jᵀ * crossQuotientForm4 g T_dst Z_dst W_dst (Φ x))_a =
crossQuotientForm4 (pullbackSym2_4 Φ g) T_src Z_src (W_dst ∘ Φ) x a`. -/
lemma pullback_crossQuotientForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {T_src Z_src T_dst Z_dst : VecField4} {W_dst : Vec4 → ℝ}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hW_dst_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_dst U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hpush_T : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (T_src z) = T_dst (Φ z))
    (hpush_Z : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (Z_src z) = Z_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (J.det / |J.det|) *
      (∑ σ : Fin 4, J σ a * crossQuotientForm4 g T_dst Z_dst W_dst (Φ x) σ) =
    crossQuotientForm4 (pullbackSym2_4 Φ g) T_src Z_src (fun z => W_dst (Φ z)) x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  have hJu : IsUnit J.det := hJ_unit x hx
  have hJ_ne : J.det ≠ 0 := hJu.ne_zero
  have hJ_abs_ne : |J.det| ≠ 0 := abs_ne_zero.mpr hJ_ne
  have hΦx : Φ x ∈ U_dst := hΦ_maps hx
  have hGu : IsUnit (g (Φ x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian (Φ x) hΦx).det_neg)
  have hdet_h : (h x).det = J.det ^ 2 * (g (Φ x)).det := by
    change ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsdet_h :
      Real.sqrt (-(h x).det) = |J.det| * Real.sqrt (-(g (Φ x)).det) := by
    have h1 : -(h x).det = J.det ^ 2 * (-(g (Φ x)).det) := by rw [hdet_h]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
  let W_src : Vec4 → ℝ := fun z => W_dst (Φ z)
  have hW_d_dst : DifferentiableAt ℝ W_dst (Φ x) :=
    ((hW_dst_cd.contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hΦ_d : DifferentiableAt ℝ Φ x :=
    ((hΦ_cd.contDiffAt (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hpW_pb : ∀ b : Fin 4,
      pderiv4 b W_src x = ∑ lam : Fin 4, pderiv4 lam W_dst (Φ x) * J lam b :=
    fun b => pderiv4_comp_vec4 hW_d_dst hΦ_d b
  let V_src : Vec4 := fun p => ∑ b : Fin 4, (h x)⁻¹ p b * pderiv4 b W_src x
  let V_dst : Vec4 := fun α => ∑ lam : Fin 4, (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x)
  have hJV : J.mulVec V_src = V_dst := by
    have hinv : (h x)⁻¹ = J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose :=
      inv_pullbackSym2_4 hJu hGu
    have hdW : (fun b => pderiv4 b W_src x) =
        J.transpose.mulVec (fun lam => pderiv4 lam W_dst (Φ x)) := by
      ext b; rw [hpW_pb b]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hVs_eq : V_src = (h x)⁻¹.mulVec (fun b => pderiv4 b W_src x) := by
      ext p; simp [V_src, Matrix.mulVec, dotProduct]
    have hVd_eq : V_dst = (g (Φ x))⁻¹.mulVec (fun lam => pderiv4 lam W_dst (Φ x)) := by
      ext α; simp [V_dst, Matrix.mulVec, dotProduct]
    rw [hVs_eq, hVd_eq, hinv, hdW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hJt : J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose = (g (Φ x))⁻¹ := by
      have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
      have h2 : (J⁻¹).transpose * J.transpose = 1 := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose
          = (J * J⁻¹) * (g (Φ x))⁻¹ * ((J⁻¹).transpose * J.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = (g (Φ x))⁻¹ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hJt]
  have hlev_pull :
      (∑ σ : Fin 4, J σ a *
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) =
      J.det *
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    rw [← hpush_T x hx, ← hpush_Z x hx, ← hJV]
    have hdet_t : J.transpose.det = J.det := Matrix.det_transpose J
    have hfour : ∀ p q r : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) =
        leviCivita4 p q r a * J.det := by
      intro p q r
      have h := sum_leviCivita4_mul_four_eq_det J.transpose p q r a
      rw [hdet_t] at h
      rw [← h]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.transpose_apply]
    have hexp_all :
        (∑ σ : Fin 4, J σ a *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
              (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          (T_src x p * Z_src x q * V_src r) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
              J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
      have hexp_mv : ∀ σ μ ν α : Fin 4,
          J σ a * (leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
            (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
            (T_src x p * Z_src x q * V_src r) *
              (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
        intro σ μ ν α
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      have hpull_σ :
          (∑ σ : Fin 4, J σ a *
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
                (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (T_src x p * Z_src x q * V_src r) *
                (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
        have hdist : ∀ σ : Fin 4,
            J σ a *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
                  (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
                (T_src x p * Z_src x q * V_src r) *
                  (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
          intro σ
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => hexp_mv σ μ ν α
        simp_rw [hdist]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
      rw [hpull_σ]
      have hcomm1 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4, F μ ν α σ p) =
          ∑ p : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, F μ ν α σ p := by
        intro F
        calc (∑ μ, ∑ ν, ∑ α, ∑ σ, ∑ p, F μ ν α σ p)
            = ∑ μ, ∑ ν, ∑ α, ∑ p, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ, ∑ ν, ∑ p, ∑ α, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ, ∑ p, ∑ ν, ∑ α, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ μ, ∑ ν, ∑ α, ∑ σ, F μ ν α σ p := Finset.sum_comm
      rw [hcomm1]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hcomm1]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcomm1]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.mul_sum]
    rw [hexp_all]
    simp_rw [hfour]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  unfold crossQuotientForm4
  dsimp only [h, W_src] at hsdet_h V_src ⊢
  have hrew_dst :
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det) / (2 * W_dst (Φ x))) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
              (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x))) =
      -(Real.sqrt (-(g (Φ x)).det) / (2 * W_dst (Φ x))) *
        (∑ σ : Fin 4, J σ a *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
            (g (Φ x))⁻¹ α lam * pderiv4 lam W_dst (Φ x)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => ?_
      dsimp only [V_dst]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun lam _ => by ring
    rw [h1]; ring
  have hrew_src :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * (h x)⁻¹ r b * pderiv4 b W_src x) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    dsimp only [V_src]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hrew_dst, hlev_pull, hrew_src, hsdet_h]
  by_cases hW0 : W_dst (Φ x) = 0
  · simp [hW0]
  · have h2W : 2 * W_dst (Φ x) ≠ 0 := mul_ne_zero two_ne_zero hW0
    have hsq_abs : |J.det| ^ 2 = J.det ^ 2 := sq_abs J.det
    field_simp [hJ_ne, hJ_abs_ne, h2W]
    rw [hsq_abs]

/-- Local `C^∞` stationary `rot23Map4`-equivariant Bochner chart around any spatial fixed point
`q₀ ∈ E_col.W_ext` (`E_col.Z_ext (0, q₀) = 0`, covering both interior axis points and null `κ = 0`
horizon–axis pole corners). -/
structure StationaryRot23BochnerChart4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (q₀ : Vec3) where
  δ : ℝ
  δ_pos : 0 < δ
  ε_chart : ℝ
  ε_chart_cases : ε_chart = 1 ∨ ε_chart = -1
  V_q : Set Vec3
  V_q_open : IsOpen V_q
  q₀_mem_V_q : q₀ ∈ V_q
  V_q_sub_W_ext : V_q ⊆ E_col.W_ext
  Φ_chart : Vec4 → Vec4
  Φ_chart_inv : Vec4 → Vec4
  Φ_chart_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart (rot23Box4 δ)
  Φ_chart_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart_inv (stationaryCylinder4 V_q)
  Φ_chart_maps : MapsTo Φ_chart (rot23Box4 δ) (stationaryCylinder4 E_col.W_ext)
  Φ_chart_inv_slice_maps : ∀ q ∈ V_q, Φ_chart_inv (spacetimePoint4 0 q) ∈ rot23Box4 δ
  Φ_chart_zero : Φ_chart 0 = spacetimePoint4 0 q₀
  Φ_chart_inv_zero : Φ_chart_inv (spacetimePoint4 0 q₀) = 0
  Φ_chart_left_inv : ∀ z ∈ rot23Box4 δ, Φ_chart_inv (Φ_chart z) = z
  Φ_chart_right_inv : ∀ x ∈ stationaryCylinder4 V_q, Φ_chart (Φ_chart_inv x) = x
  jac_unit : ∀ z ∈ rot23Box4 δ, IsUnit (jacobianMat4 Φ_chart z).det
  jac_sign : ∀ z ∈ rot23Box4 δ,
    (jacobianMat4 Φ_chart z).det / |(jacobianMat4 Φ_chart z).det| = ε_chart
  equivariant_rot23 : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ,
    Φ_chart (rot23Map4 θ z) = E_col.Φ_ext θ (Φ_chart z)
  push_stationary : ∀ z ∈ rot23Box4 δ,
    (jacobianMat4 Φ_chart z).mulVec (basisVec4 0) = stationaryVec4 (Φ_chart z)
  push_rot23 : ∀ z ∈ rot23Box4 δ,
    (jacobianMat4 Φ_chart z).mulVec (rot23Vec4 z) = E_col.Z_ext (Φ_chart z)
  axis_iff : ∀ z ∈ rot23Box4 δ,
    E_col.Z_ext (Φ_chart z) = 0 ↔ (z 2 = 0 ∧ z 3 = 0)

/-- Openness of the `S¹`-invariant core `{q ∈ W_dom | ∀ α ∈ [0, 2π], φ₃ α q ∈ U_sub}` of an open
subset `U_sub ⊆ W_dom` under a jointly continuous spatial flow `φ₃`. -/
private lemma isOpen_s1_flowCore3
    {W_dom U_sub : Set Vec3} (hW_open : IsOpen W_dom) (hU_open : IsOpen U_sub)
    {φ₃ : ℝ → Vec3 → Vec3}
    (hφ_cont : ContinuousOn (fun p : ℝ × Vec3 => φ₃ p.1 p.2) ((Set.univ : Set ℝ) ×ˢ W_dom)) :
    IsOpen {q ∈ W_dom | ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), φ₃ α q ∈ U_sub} := by
  rw [Metric.isOpen_iff]
  intro q ⟨hq_W, hq_all⟩
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ (qn : Vec3) (αn : ℝ),
      dist qn q < 1 / ((n : ℝ) + 1) ∧
      (qn ∈ W_dom → αn ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ φ₃ αn qn ∉ U_sub) ∧
      (qn ∉ W_dom → αn = 0) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨qn, hqn_ball, hqn_not⟩ := Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) hpos)
    rw [Metric.mem_ball] at hqn_ball
    by_cases hqn_W : qn ∈ W_dom
    · have hnot_all : ¬ ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), φ₃ α qn ∈ U_sub :=
        fun hall => hqn_not ⟨hqn_W, hall⟩
      push Not at hnot_all
      obtain ⟨αn, hαn_Icc, hαn_notU⟩ := hnot_all
      exact ⟨qn, αn, hqn_ball, fun _ => ⟨hαn_Icc, hαn_notU⟩, fun h => absurd hqn_W h⟩
    · exact ⟨qn, 0, hqn_ball, fun h => absurd h hqn_W, fun _ => rfl⟩
  choose q_seq α_seq hdist hW_case hnotW_case using hex
  have hq_lim : Tendsto q_seq atTop (nhds q) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => lt_trans (hdist n) ?_⟩
    have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 / ε < (n : ℝ) + 1 := lt_trans hN (by exact_mod_cast Nat.lt_succ_of_le hn)
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have hev_W : ∀ᶠ n in atTop, q_seq n ∈ W_dom := hq_lim.eventually (hW_open.mem_nhds hq_W)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_W
  have hα_in : ∀ n : ℕ, α_seq (n + N₀) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    fun n => (hW_case (n + N₀) (hN₀ (n + N₀) (Nat.le_add_left N₀ n))).1
  obtain ⟨α_star, hα_star_Icc, ψ, hψ_mono, hα_sub_lim⟩ :=
    isCompact_Icc.tendsto_subseq hα_in
  have hq_sub_lim : Tendsto (fun k => q_seq (ψ k + N₀)) atTop (nhds q) :=
    hq_lim.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
  have hpair_lim : Tendsto (fun k => (α_seq (ψ k + N₀), q_seq (ψ k + N₀))) atTop
      (nhds (α_star, q)) := hα_sub_lim.prodMk_nhds hq_sub_lim
  have hφ_at : ContinuousAt (fun p : ℝ × Vec3 => φ₃ p.1 p.2) (α_star, q) :=
    hφ_cont.continuousAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hq_W⟩)
  have hφ_lim : Tendsto (fun k => φ₃ (α_seq (ψ k + N₀)) (q_seq (ψ k + N₀))) atTop
      (nhds (φ₃ α_star q)) := hφ_at.tendsto.comp hpair_lim
  have hev_U : ∀ᶠ k in atTop, φ₃ (α_seq (ψ k + N₀)) (q_seq (ψ k + N₀)) ∈ U_sub :=
    hφ_lim.eventually (hU_open.mem_nhds (hq_all α_star hα_star_Icc))
  obtain ⟨k, hk⟩ := hev_U.exists
  exact (hW_case (ψ k + N₀) (hN₀ (ψ k + N₀) (Nat.le_add_left N₀ (ψ k)))).2 hk

/-- Any smooth `2π`-periodic matrix representation `M₃ : ℝ → Matrix (Fin 3) (Fin 3) ℝ`
(`M₃ 0 = 1`, `M₃ (2π) = 1`, `M₃ (α + β) = M₃ α * M₃ β`) is conjugate via an invertible matrix
`P₃` (`IsUnit P₃.det`) to `rotMat3 (m * θ)` for a natural frequency `m : ℕ`. -/
private lemma exists_orthogonal_conj_of_periodic_rep3
    (M₃ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_zero : M₃ 0 = 1) (hM_2pi : M₃ (2 * Real.pi) = 1)
    (hM_add : ∀ α β : ℝ, M₃ (α + β) = M₃ α * M₃ β)
    (hM_cd : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => M₃ α i j)) :
    ∃ (P₃ : Matrix (Fin 3) (Fin 3) ℝ) (m : ℕ),
      IsUnit P₃.det ∧
      ∀ θ : ℝ, P₃ * M₃ θ * P₃⁻¹ = rotMat3 ((m : ℝ) * θ) := by
  have hM_per : ∀ α : ℝ, M₃ (α + 2 * Real.pi) = M₃ α := by
    intro α; rw [hM_add, hM_2pi, Matrix.mul_one]
  let g_int : Fin 3 → Fin 3 → ℝ → ℝ := fun i j α => ∑ k : Fin 3, M₃ α k i * M₃ α k j
  have hg_cont : ∀ i j : Fin 3, Continuous (g_int i j) := fun i j =>
    continuous_finsetSum _ fun k _ => ((hM_cd k i).continuous).mul ((hM_cd k j).continuous)
  have hg_per : ∀ i j : Fin 3, Function.Periodic (g_int i j) (2 * Real.pi) := by
    intro i j α; dsimp only [g_int]; simp_rw [hM_per α]
  let G₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), g_int i j α
  have hG_sym : G₃.transpose = G₃ := by
    ext i j
    simp only [G₃, Matrix.transpose_apply, Matrix.of_apply, g_int]
    congr 1; refine intervalIntegral.integral_congr fun α _ => ?_
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hG_pos : ∀ v : Vec3, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * G₃ i j * v j := by
    intro v hv
    let q_v : ℝ → ℝ := fun α => ∑ k : Fin 3, (∑ i : Fin 3, M₃ α k i * v i) ^ 2
    have hq_cont : Continuous q_v :=
      continuous_finsetSum _ fun k _ =>
        (continuous_finsetSum _ fun i _ => ((hM_cd k i).continuous).mul continuous_const).pow 2
    have hq_nn : ∀ α : ℝ, 0 ≤ q_v α := fun α => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq0_pos : 0 < q_v 0 := by
      dsimp only [q_v]; rw [hM_zero]
      have hne_idx : ∃ k : Fin 3, v k ≠ 0 := Function.ne_iff.mp hv
      obtain ⟨k₀, hk₀⟩ := hne_idx
      have hterm : ∀ k : Fin 3, (∑ i : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i * v i) = v k := by
        intro k; simp [Matrix.one_apply]
      simp_rw [hterm]
      exact Finset.sum_pos' (fun k _ => sq_nonneg (v k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp hq_cont.continuousAt (q_v 0 / 2) (half_pos hq0_pos)
    let δ₁ : ℝ := min (δ / 2) Real.pi
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) Real.pi_pos
    have hδ₁_le_2pi : δ₁ ≤ 2 * Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
    have hlo_on : ∀ α ∈ Icc (0 : ℝ) δ₁, q_v 0 / 2 ≤ q_v α := by
      intro α hα
      have hdist : dist α 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hα.1]
        exact lt_of_le_of_lt hα.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      have hlt := hδ_ball hdist
      rw [Real.dist_eq] at hlt
      linarith [(abs_lt.mp hlt).1]
    have hint_pos : 0 < ∫ α in (0 : ℝ)..(2 * Real.pi), q_v α := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hq_cont.intervalIntegrable 0 δ₁) (hq_cont.intervalIntegrable δ₁ (2 * Real.pi))]
      have h1 : δ₁ * (q_v 0 / 2) ≤ ∫ α in (0 : ℝ)..δ₁, q_v α := by
        calc δ₁ * (q_v 0 / 2)
            = ∫ _ : ℝ in (0 : ℝ)..δ₁, (q_v 0 / 2) := by
              simp [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ α in (0 : ℝ)..δ₁, q_v α :=
              intervalIntegral.integral_mono_on (le_of_lt hδ₁_pos)
                intervalIntegrable_const (hq_cont.intervalIntegrable 0 δ₁) hlo_on
      have h2 : 0 ≤ ∫ α in δ₁..(2 * Real.pi), q_v α :=
        intervalIntegral.integral_nonneg hδ₁_le_2pi fun α _ => hq_nn α
      nlinarith [mul_pos hδ₁_pos (half_pos hq0_pos)]
    have hsum_eq :
        (∑ i : Fin 3, ∑ j : Fin 3, v i * G₃ i j * v j) =
        (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), q_v α := by
      have hpoint : ∀ α : ℝ,
          q_v α = ∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) * g_int i j α := by
        intro α; dsimp only [q_v, g_int]; simp only [Fin.sum_univ_three]; ring
      simp_rw [hpoint]
      have hint1 := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (s := (Finset.univ : Finset (Fin 3)))
        (f := fun (i : Fin 3) (α : ℝ) => ∑ j : Fin 3, (v i * v j) * g_int i j α)
        fun i _ => Continuous.intervalIntegrable
          (continuous_finsetSum _ fun j _ => continuous_const.mul (hg_cont i j)) _ _
      rw [hint1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hint2 := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (s := (Finset.univ : Finset (Fin 3)))
        (f := fun (j : Fin 3) (α : ℝ) => (v i * v j) * g_int i j α)
        fun j _ => (continuous_const.mul (hg_cont i j)).intervalIntegrable _ _
      rw [hint2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G₃, Matrix.of_apply]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hsum_eq]
    exact mul_pos (inv_pos.mpr (by positivity)) hint_pos
  have hG_inv : ∀ β : ℝ, (M₃ β).transpose * G₃ * M₃ β = G₃ := by
    intro β; ext a b
    have hshift : ∀ α : ℝ,
        g_int a b (α + β) = ∑ i : Fin 3, ∑ j : Fin 3, (M₃ β i a * M₃ β j b) * g_int i j α := by
      intro α
      dsimp only [g_int]
      have hadd := hM_add α β
      have hent : ∀ k c : Fin 3, M₃ (α + β) k c = ∑ i : Fin 3, M₃ α k i * M₃ β i c := by
        intro k c; rw [hadd]; simp [Matrix.mul_apply]
      simp_rw [hent]; simp only [Fin.sum_univ_three]; ring
    have hint_eq :
        ((M₃ β).transpose * G₃ * M₃ β) a b =
        (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), g_int a b (α + β) := by
      simp_rw [hshift]
      have hint1 := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (s := (Finset.univ : Finset (Fin 3)))
        (f := fun (i : Fin 3) (α : ℝ) => ∑ j : Fin 3, (M₃ β i a * M₃ β j b) * g_int i j α)
        fun i _ => Continuous.intervalIntegrable
          (continuous_finsetSum _ fun j _ => continuous_const.mul (hg_cont i j)) _ _
      rw [hint1, Finset.mul_sum]
      have hlhs : ((M₃ β).transpose * G₃ * M₃ β) a b =
          ∑ i : Fin 3, ∑ j : Fin 3, M₃ β i a * G₃ i j * M₃ β j b := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hlhs]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hint2 := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (s := (Finset.univ : Finset (Fin 3)))
        (f := fun (j : Fin 3) (α : ℝ) => (M₃ β i a * M₃ β j b) * g_int i j α)
        fun j _ => (continuous_const.mul (hg_cont i j)).intervalIntegrable _ _
      rw [hint2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [G₃, Matrix.of_apply]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hint_eq, intervalIntegral_periodic_add (hg_cont a b) (hg_per a b) β]
    rfl
  obtain ⟨S₃, _, hS₃_unit, hS_G_S⟩ := gramSchmidt3_of_posDef G₃ hG_sym hG_pos
  have hS₃t_unit : IsUnit S₃.transpose.det := by rwa [Matrix.det_transpose]
  have hG_eq : G₃ = (S₃.transpose)⁻¹ * S₃⁻¹ := by
    calc G₃ = ((S₃.transpose)⁻¹ * S₃.transpose) * G₃ * (S₃ * S₃⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hS₃t_unit, Matrix.mul_nonsing_inv _ hS₃_unit,
              Matrix.one_mul, Matrix.mul_one]
      _ = (S₃.transpose)⁻¹ * (S₃.transpose * G₃ * S₃) * S₃⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S₃.transpose)⁻¹ * S₃⁻¹ := by rw [hS_G_S, Matrix.mul_one]
  let O : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun α => S₃⁻¹ * M₃ α * S₃
  have hO_zero : O 0 = 1 := by
    dsimp [O]; rw [hM_zero, Matrix.mul_one, Matrix.nonsing_inv_mul _ hS₃_unit]
  have hO_2pi : O (2 * Real.pi) = 1 := by
    dsimp [O]; rw [hM_2pi, Matrix.mul_one, Matrix.nonsing_inv_mul _ hS₃_unit]
  have hO_add : ∀ α β : ℝ, O (α + β) = O α * O β := by
    intro α β; dsimp [O]
    rw [hM_add]
    calc S₃⁻¹ * (M₃ α * M₃ β) * S₃
        = S₃⁻¹ * M₃ α * (S₃ * S₃⁻¹) * M₃ β * S₃ := by
          rw [Matrix.mul_nonsing_inv _ hS₃_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (S₃⁻¹ * M₃ α * S₃) * (S₃⁻¹ * M₃ β * S₃) := by simp only [Matrix.mul_assoc]
  have hO_orth : ∀ α : ℝ, (O α).transpose * O α = 1 := by
    intro α
    dsimp only [O]
    have htr_inv : (S₃⁻¹).transpose = (S₃.transpose)⁻¹ := Matrix.transpose_nonsing_inv S₃
    calc (S₃⁻¹ * M₃ α * S₃).transpose * (S₃⁻¹ * M₃ α * S₃)
        = S₃.transpose * ((M₃ α).transpose * ((S₃.transpose)⁻¹ * S₃⁻¹) * M₃ α) * S₃ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, htr_inv]
          simp only [Matrix.mul_assoc]
      _ = S₃.transpose * G₃ * S₃ := by rw [← hG_eq, hG_inv α]
      _ = 1 := hS_G_S
  have hO_cd : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => O α i j) := by
    intro i j
    have hfn : (fun α : ℝ => O α i j) = fun α : ℝ =>
        ∑ k : Fin 3, ∑ l : Fin 3, S₃⁻¹ i k * M₃ α k l * S₃ l j := by
      ext α; dsimp only [O]; simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      (contDiff_const.mul (hM_cd k l)).mul contDiff_const
  let Ω : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => deriv (fun α : ℝ => O α i j) 0
  have hO_hd : ∀ (α : ℝ) (i j : Fin 3),
      HasDerivAt (fun τ : ℝ => O τ i j) (∑ k : Fin 3, O α i k * Ω k j) α := by
    intro α i j
    have hd0 : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => O s k j) (Ω k j) (α - α) := fun k => by
      rw [sub_self]
      exact (((hO_cd k j).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hfn : (fun τ : ℝ => O τ i j) = fun τ : ℝ => ∑ k : Fin 3, O α i k * O (τ - α) k j := by
      ext τ
      have h1 : O τ = O α * O (τ - α) := by rw [← hO_add α (τ - α), add_sub_cancel]
      rw [h1]; simp [Matrix.mul_apply]
    rw [hfn]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hsub : HasDerivAt (fun τ : ℝ => τ - α) 1 α := by
      simpa using (hasDerivAt_id α).sub_const α
    have hc := HasDerivAt.scomp (h := fun τ : ℝ => τ - α) α (hd0 k) hsub
    simpa [smul_eq_mul, one_mul] using hc.const_mul (O α i k)
  have hskew : Ω.transpose = -Ω := by
    ext i j
    have hconst : ∀ α : ℝ, (∑ k : Fin 3, O α k i * O α k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      intro α; have := congr_fun (congr_fun (hO_orth α) i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have hd_lhs : HasDerivAt (fun α : ℝ => ∑ k : Fin 3, O α k i * O α k j)
        (∑ k : Fin 3,
          ((∑ l : Fin 3, O 0 k l * Ω l i) * O 0 k j +
            O 0 k i * (∑ l : Fin 3, O 0 k l * Ω l j))) 0 :=
      HasDerivAt.fun_sum fun k _ => (hO_hd 0 k i).mul (hO_hd 0 k j)
    have hd_rhs : HasDerivAt (fun α : ℝ => ∑ k : Fin 3, O α k i * O α k j) 0 0 := by
      simp_rw [hconst]; exact hasDerivAt_const 0 _
    have heq0 := hd_lhs.unique hd_rhs
    rw [hO_zero] at heq0
    fin_cases i <;> fin_cases j <;>
      (simp [Fin.sum_univ_three, Matrix.one_apply] at heq0 ⊢; linarith)
  have hO_eq_exp : ∀ α : ℝ, O α = expMatFin Ω α := by
    have hprod_const : ∀ α : ℝ, O α * expMatFin Ω (-α) = 1 := by
      intro α; ext i j
      have hd_zero : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => (O τ * expMatFin Ω (-τ)) i j) 0 t := by
        intro t
        have hexp_neg : ∀ k : Fin 3,
            HasDerivAt (fun τ : ℝ => expMatFin Ω (-τ) k j)
              (-(∑ l : Fin 3, Ω k l * expMatFin Ω (-t) l j)) t := by
          intro k
          have hc := (hasDerivAt_expMatFin_entry Ω (-t) k j).scomp t (hasDerivAt_neg t)
          simpa [Function.comp_def, smul_eq_mul] using hc
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          (hO_hd t i k).mul (hexp_neg k)
        have h0 :
            (∑ k : Fin 3,
              ((∑ l : Fin 3, O t i l * Ω l k) * expMatFin Ω (-t) k j +
                O t i k * -(∑ l : Fin 3, Ω k l * expMatFin Ω (-t) l j))) = 0 := by
          simp only [Fin.sum_univ_three]; ring
        rw [h0] at hsum
        simpa [Matrix.mul_apply] using hsum
      have hc := is_const_of_deriv_eq_zero
        (fun t => (hd_zero t).differentiableAt) (fun t => (hd_zero t).deriv) α 0
      rwa [hO_zero, neg_zero, expMatFin_zero, Matrix.mul_one] at hc
    intro α
    calc O α = (O α * expMatFin Ω (-α)) * expMatFin Ω α := by
          rw [Matrix.mul_assoc, expMatFin_neg_mul, Matrix.mul_one]
      _ = expMatFin Ω α := by rw [hprod_const α, Matrix.one_mul]
  obtain ⟨R_align, hRRt, hRtR, _, hrot_conj⟩ := exists_so3_align_of_skew3 Ω hskew
  have hrot_2pi : rotMat3 (2 * Real.pi * skewFreq3 Ω) = 1 := by
    have h := hrot_conj (2 * Real.pi)
    rw [← hO_eq_exp, hO_2pi, Matrix.mul_one, hRRt, mul_comm (skewFreq3 Ω) (2 * Real.pi)] at h
    exact h.symm
  obtain ⟨m, hm⟩ := nat_freq_of_rotMat3_two_pi_eq_one (Real.sqrt_nonneg _) hrot_2pi
  change skewFreq3 Ω = (m : ℝ) at hm
  let P₃ : Matrix (Fin 3) (Fin 3) ℝ := R_align * S₃⁻¹
  have hR_unit : IsUnit R_align.det := by
    have h1 : R_align.det * R_align.det = 1 := by
      calc R_align.det * R_align.det = (R_align * R_align.transpose).det := by
            rw [Matrix.det_mul, Matrix.det_transpose]
        _ = 1 := by rw [hRRt, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h1; norm_num at h1
  have hSinv_unit : IsUnit (S₃⁻¹).det := by
    rw [Matrix.det_nonsing_inv]; exact hS₃_unit.ringInverse
  have hP_unit : IsUnit P₃.det := by
    dsimp [P₃]; rw [Matrix.det_mul]; exact hR_unit.mul hSinv_unit
  have hP_inv : P₃⁻¹ = S₃ * R_align.transpose := by
    apply Matrix.inv_eq_right_inv
    dsimp [P₃]
    calc (R_align * S₃⁻¹) * (S₃ * R_align.transpose)
        = R_align * (S₃⁻¹ * S₃) * R_align.transpose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hS₃_unit, Matrix.mul_one, hRRt]
  refine ⟨P₃, m, hP_unit, fun θ => ?_⟩
  rw [hP_inv]
  dsimp only [P₃]
  calc R_align * S₃⁻¹ * M₃ θ * (S₃ * R_align.transpose)
      = R_align * O θ * R_align.transpose := by dsimp only [O]; simp only [Matrix.mul_assoc]
    _ = R_align * expMatFin Ω θ * R_align.transpose := by rw [hO_eq_exp θ]
    _ = rotMat3 ((m : ℝ) * θ) := by rw [hrot_conj θ, hm]

/-- Constant sign `ε_chart ∈ {1, -1}` of `(jacobianMat4 Φ_chart z).det` across the convex open
domain `rot23Box4 δ` (`δ > 0`) whenever `Φ_chart` is `C^∞` with invertible Jacobian determinant. -/
private lemma const_sign_jacobian_on_rot23Box4
    {δ : ℝ} (hδ_pos : 0 < δ) {Φ_chart : Vec4 → Vec4}
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart (rot23Box4 δ))
    (hjac_unit : ∀ z ∈ rot23Box4 δ, IsUnit (jacobianMat4 Φ_chart z).det) :
    ∃ ε_chart : ℝ,
      (ε_chart = 1 ∨ ε_chart = -1) ∧
      ∀ z ∈ rot23Box4 δ,
        (jacobianMat4 Φ_chart z).det / |(jacobianMat4 Φ_chart z).det| = ε_chart := by
  let ε_chart : ℝ := (jacobianMat4 Φ_chart 0).det / |(jacobianMat4 Φ_chart 0).det|
  have h0_box : (0 : Vec4) ∈ rot23Box4 δ := zero_mem_rot23Box4 hδ_pos
  have hε_cases : ε_chart = 1 ∨ ε_chart = -1 := by
    have hne : (jacobianMat4 Φ_chart 0).det ≠ 0 := (hjac_unit 0 h0_box).ne_zero
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right; dsimp [ε_chart]; rw [abs_of_neg hneg, div_neg_self hne]
    · left; dsimp [ε_chart]; rw [abs_of_pos hpos, div_self hne]
  have hJe_cont : ∀ a b : Fin 4,
      ContinuousOn (fun z => jacobianMat4 Φ_chart z a b) (rot23Box4 δ) :=
    fun a b => (contDiffOn_pderiv4_top b (isOpen_rot23Box4 δ)
      ((coordCLM4 a).contDiff.comp_contDiffOn hΦ_cd)).continuousOn
  have hmat_cont : ContinuousOn (fun z => jacobianMat4 Φ_chart z) (rot23Box4 δ) :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hJe_cont a b
  have hJ_det_cont : ContinuousOn (fun z => (jacobianMat4 Φ_chart z).det) (rot23Box4 δ) :=
    (Continuous.matrix_det continuous_id).comp_continuousOn hmat_cont
  refine ⟨ε_chart, hε_cases, fun z hz => ?_⟩
  let g_t : ℝ → ℝ := fun t => (jacobianMat4 Φ_chart (t • z)).det
  have ht_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ rot23Box4 δ := by
    intro t ⟨ht0, ht1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht1) hz.1
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht1) hz.2.1
    · simp only [Pi.smul_apply, smul_eq_mul]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have : (t * z 2) ^ 2 + (t * z 3) ^ 2 = t ^ 2 * ((z 2) ^ 2 + (z 3) ^ 2) := by ring
      rw [this]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ht2) hz.2.2
  have hg_cont : ContinuousOn g_t (Icc 0 1) :=
    hJ_det_cont.comp ((continuous_id.smul continuous_const).continuousOn) ht_mem
  have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, g_t t ≠ 0 :=
    fun t ht => (hjac_unit (t • z) (ht_mem t ht)).ne_zero
  have hg0 : g_t 0 = (jacobianMat4 Φ_chart 0).det := by dsimp [g_t]; rw [zero_smul]
  have hg1 : g_t 1 = (jacobianMat4 Φ_chart z).det := by dsimp [g_t]; rw [one_smul]
  rcases lt_or_gt_of_ne (hg_ne 0 ⟨le_rfl, zero_le_one⟩) with h0_neg | h0_pos
  · rcases lt_or_gt_of_ne (hg_ne 1 ⟨zero_le_one, le_rfl⟩) with h1_neg | h1_pos
    · dsimp only [ε_chart]
      rw [← hg0, ← hg1, abs_of_neg h1_neg, div_neg, div_self (ne_of_lt h1_neg),
          abs_of_neg h0_neg, div_neg, div_self (ne_of_lt h0_neg)]
    · have h0_in : (0 : ℝ) ∈ Icc (g_t 0) (g_t 1) := ⟨le_of_lt h0_neg, le_of_lt h1_pos⟩
      obtain ⟨t_z, ht_z, hgt0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont h0_in
      exact absurd hgt0 (hg_ne t_z ht_z)
  · rcases lt_or_gt_of_ne (hg_ne 1 ⟨zero_le_one, le_rfl⟩) with h1_neg | h1_pos
    · have hneg_cont : ContinuousOn (fun t => -g_t t) (Icc 0 1) := hg_cont.neg
      have h0_in : (0 : ℝ) ∈ Icc (-g_t 0) (-g_t 1) := ⟨by linarith, by linarith⟩
      obtain ⟨t_z, ht_z, hgt0⟩ :=
        intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hneg_cont h0_in
      exact absurd (neg_eq_zero.mp hgt0) (hg_ne t_z ht_z)
    · dsimp only [ε_chart]
      rw [← hg0, ← hg1, abs_of_pos h1_pos, div_self (ne_of_gt h1_pos),
          abs_of_pos h0_pos, div_self (ne_of_gt h0_pos)]

/-- Aligned spatial `S¹`-Bochner local diffeomorphism `(ψ₃, ψ₃_inv)` (`ω = 1`) and `S¹`-averaged
time gauge shift `T_avg` around any spatial fixed point `q₀ ∈ W₀ ⊆ E_col.W_ext`
(`E_col.Z_ext (0, q₀) = 0`). -/
private lemma exists_aligned_spatial_bochner_map3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (hq₀_ext : q₀ ∈ E_col.W_ext)
    (hZ_zero : E_col.Z_ext (spacetimePoint4 0 q₀) = 0)
    {W₀ : Set Vec3} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ E_col.W_ext)
    (hq₀_W₀ : q₀ ∈ W₀) :
    let φ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (E_col.Φ_ext θ (spacetimePoint4 0 q))
    let τ_orb : ℝ → Vec3 → ℝ := fun θ q => E_col.Φ_ext θ (spacetimePoint4 0 q) 0
    ∃ (ψ₃ ψ₃_inv : Vec3 → Vec3) (T_avg : Vec3 → ℝ) (U_q V_y U_inv : Set Vec3),
      IsOpen U_q ∧ q₀ ∈ U_q ∧ U_q ⊆ W₀ ∧
      IsOpen V_y ∧ (0 : Vec3) ∈ V_y ∧
      IsOpen U_inv ∧ q₀ ∈ U_inv ∧ U_inv ⊆ U_q ∧
      (∀ q ∈ U_inv, q ∈ E_col.W_ext ∧ ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), φ₃ α q ∈ U_q) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ₃ E_col.W_ext ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ψ₃_inv V_y ∧
      ContDiffOn ℝ (⊤ : ℕ∞) T_avg E_col.W_ext ∧
      ψ₃ q₀ = 0 ∧ T_avg q₀ = 0 ∧
      (∀ q ∈ U_q, ψ₃_inv (ψ₃ q) = q) ∧
      (∀ y ∈ V_y, ψ₃ (ψ₃_inv y) = y) ∧
      (∀ θ t : ℝ, ∀ q ∈ E_col.W_ext,
        E_col.Φ_ext θ (spacetimePoint4 t q) = spacetimePoint4 (t + τ_orb θ q) (φ₃ θ q)) ∧
      (∀ θ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ θ q ∈ E_col.W_ext) ∧
      (∀ q ∈ E_col.W_ext, φ₃ 0 q = q) ∧
      (∀ θ₁ θ₂ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ (θ₁ + θ₂) q = φ₃ θ₁ (φ₃ θ₂ q)) ∧
      (∀ q ∈ E_col.W_ext, φ₃ (2 * Real.pi) q = q) ∧
      (∀ β : ℝ, ∀ q ∈ E_col.W_ext, ψ₃ (φ₃ β q) = (rotMat3 β).mulVec (ψ₃ q)) ∧
      (∀ β : ℝ, ∀ q ∈ E_col.W_ext, T_avg (φ₃ β q) = T_avg q - τ_orb β q) := by
  intro φ₃' τ_orb'
  let S₀ := S.toExterior
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_ext : p₀ ∈ Uext :=
    (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 q₀).mpr hq₀_ext
  have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec4 => E_col.Φ_ext p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Uext) :=
    contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ
  -- 1. `E_col.Φ_ext α p₀ = p₀` for all `α ∈ ℝ`:
  have hΦ_fix : ∀ α : ℝ, E_col.Φ_ext α p₀ = p₀ := by
    intro α
    have hpflow := E_col.periodic_flow.toIsPeriodicKillingFlow4
    obtain ⟨hpush_orb, _, _, _⟩ :=
      hpflow.pushforward_and_norm_const S₀.vacuum.toIsSmoothLorentzianMetric4
        hUext_open hUext_sub_Ω
    ext μ
    have hd_all : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => E_col.Φ_ext τ p₀ μ) 0 t := by
      intro t
      have hd := hpflow.hasDerivAt_flow hUext_open hp₀_ext t μ
      have hZt : E_col.Z_ext (E_col.Φ_ext t p₀) = 0 := by
        rw [← hpush_orb t p₀ hp₀_ext, hZ_zero, map_zero]
      rwa [hZt, Pi.zero_apply] at hd
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hd_all t).differentiableAt) (fun t => (hd_all t).deriv) α 0
    rwa [E_col.periodic_flow.flow_zero p₀ hp₀_ext] at hconst
  -- 2. Spatial projection flow `φ₃` and time cocycle `τ_orb` on `E_col.W_ext`:
  let φ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (E_col.Φ_ext θ (spacetimePoint4 0 q))
  let τ_orb : ℝ → Vec3 → ℝ := fun θ q => E_col.Φ_ext θ (spacetimePoint4 0 q) 0
  have hΦ_decomp : ∀ (θ t : ℝ), ∀ q ∈ E_col.W_ext,
      E_col.Φ_ext θ (spacetimePoint4 t q) = spacetimePoint4 (t + τ_orb θ q) (φ₃ θ q) := by
    intro θ t q hq
    have hx0 : spacetimePoint4 0 q ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 q).mpr hq
    have hst : spacetimePoint4 t q = stationaryFlow4 t (spacetimePoint4 0 q) := by
      ext μ; cases μ using Fin.cases <;> simp [stationaryFlow4, spacetimePoint4]
    rw [hst, E_col.periodic_flow.flow_stationary θ t _ hx0]
    ext μ; cases μ using Fin.cases with
    | zero => simp [stationaryFlow4, spacetimePoint4, τ_orb, add_comm]
    | succ i => simp [stationaryFlow4, spacetimePoint4, spatialProj4, φ₃]
  have hφ_maps : ∀ θ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ θ q ∈ E_col.W_ext := fun θ q hq =>
    E_col.periodic_flow.flow_maps θ (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 q).mpr hq)
  have hφ_zero : ∀ q ∈ E_col.W_ext, φ₃ 0 q = q := by
    intro q hq
    dsimp only [φ₃]
    rw [E_col.periodic_flow.flow_zero _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq),
        spatialProj4_spacetimePoint4]
  have hφ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ (θ₁ + θ₂) q = φ₃ θ₁ (φ₃ θ₂ q) := by
    intro θ₁ θ₂ q hq
    have hx0 : spacetimePoint4 0 q ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 q).mpr hq
    change spatialProj4 (E_col.Φ_ext (θ₁ + θ₂) (spacetimePoint4 0 q)) = φ₃ θ₁ (φ₃ θ₂ q)
    rw [E_col.periodic_flow.flow_add θ₁ θ₂ _ hx0]
    have h2 : E_col.Φ_ext θ₂ (spacetimePoint4 0 q) =
        spacetimePoint4 (0 + τ_orb θ₂ q) (φ₃ θ₂ q) := hΦ_decomp θ₂ 0 q hq
    rw [h2, hΦ_decomp θ₁ (0 + τ_orb θ₂ q) (φ₃ θ₂ q) (hφ_maps θ₂ q hq),
        spatialProj4_spacetimePoint4]
  have hτ_add : ∀ θ₁ θ₂ : ℝ, ∀ q ∈ E_col.W_ext,
      τ_orb (θ₁ + θ₂) q = τ_orb θ₂ q + τ_orb θ₁ (φ₃ θ₂ q) := by
    intro θ₁ θ₂ q hq
    have hx0 : spacetimePoint4 0 q ∈ Uext :=
      (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 q).mpr hq
    change E_col.Φ_ext (θ₁ + θ₂) (spacetimePoint4 0 q) 0 = τ_orb θ₂ q + τ_orb θ₁ (φ₃ θ₂ q)
    rw [E_col.periodic_flow.flow_add θ₁ θ₂ _ hx0]
    have h2 : E_col.Φ_ext θ₂ (spacetimePoint4 0 q) =
        spacetimePoint4 (0 + τ_orb θ₂ q) (φ₃ θ₂ q) := hΦ_decomp θ₂ 0 q hq
    rw [h2, hΦ_decomp θ₁ (0 + τ_orb θ₂ q) (φ₃ θ₂ q) (hφ_maps θ₂ q hq)]
    simp [spacetimePoint4]
  have hφ_per : ∀ q ∈ E_col.W_ext, φ₃ (2 * Real.pi) q = q := by
    intro q hq
    dsimp [φ₃]
    rw [E_col.periodic_flow.flow_period _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq),
        spatialProj4_spacetimePoint4]
  have hτ_per : ∀ q ∈ E_col.W_ext, τ_orb (2 * Real.pi) q = 0 := by
    intro q hq
    dsimp [τ_orb]
    rw [E_col.periodic_flow.flow_period _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq)]
    rfl
  have hφ_fix : ∀ α : ℝ, φ₃ α q₀ = q₀ := by
    intro α; dsimp [φ₃]; rw [hΦ_fix α]; exact spatialProj4_spacetimePoint4 0 q₀
  have hτ_fix : ∀ α : ℝ, τ_orb α q₀ = 0 := by
    intro α; dsimp [τ_orb]; rw [hΦ_fix α]; rfl
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) := by
    refine contDiff_fst.prodMk (contDiff_pi.mpr fun μ => ?_)
    cases μ using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact (coordCLM3 i).contDiff.comp contDiff_snd
  have hφ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ₃ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) := by
    refine contDiffOn_pi.mpr fun i => ?_
    exact (E_col.periodic_flow.flow_smooth i.succ).comp hsp0_cd.contDiffOn
      fun ⟨_, q⟩ ⟨_, hq⟩ => ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq⟩
  have hτ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => τ_orb p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) :=
    (E_col.periodic_flow.flow_smooth 0).comp hsp0_cd.contDiffOn
      fun ⟨_, q⟩ ⟨_, hq⟩ => ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq⟩
  have hφ_diff : ∀ α : ℝ, ∀ q ∈ E_col.W_ext, DifferentiableAt ℝ (φ₃ α) q := by
    intro α q hq
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (φ₃ α) E_col.W_ext :=
      hφ_joint_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨trivial, hy⟩
    exact ((hcd.contDiffAt (E_col.W_ext_open.mem_nhds hq)).of_le (by simp)).differentiableAt
      one_ne_zero
  -- 3. Linearized `S¹`-representation `M₃ α` at `q₀` and Euclidean `S¹`-averaged metric `G₃`:
  let A_lin : ℝ → (Vec3 →L[ℝ] Vec3) := fun α => fderiv ℝ (φ₃ α) q₀
  have hA_comp : ∀ α β : ℝ, (A_lin α).comp (A_lin β) = A_lin (α + β) := by
    intro α β
    have hβ : HasFDerivAt (φ₃ β) (A_lin β) q₀ := (hφ_diff β q₀ hq₀_ext).hasFDerivAt
    have hα : HasFDerivAt (φ₃ α) (A_lin α) (φ₃ β q₀) := by
      rw [hφ_fix β]; exact (hφ_diff α q₀ hq₀_ext).hasFDerivAt
    have hev : (φ₃ α ∘ φ₃ β) =ᶠ[nhds q₀] φ₃ (α + β) := by
      filter_upwards [E_col.W_ext_open.mem_nhds hq₀_ext] with q hq using (hφ_add α β q hq).symm
    exact ((hα.comp q₀ hβ).congr_of_eventuallyEq hev.symm).unique
      (hφ_diff (α + β) q₀ hq₀_ext).hasFDerivAt
  have hA_zero : A_lin 0 = ContinuousLinearMap.id ℝ Vec3 := by
    have hev : φ₃ 0 =ᶠ[nhds q₀] id := by
      filter_upwards [E_col.W_ext_open.mem_nhds hq₀_ext] with q hq using hφ_zero q hq
    exact ((hasFDerivAt_id q₀).congr_of_eventuallyEq hev).fderiv
  have hA_2pi : A_lin (2 * Real.pi) = ContinuousLinearMap.id ℝ Vec3 := by
    have hev : φ₃ (2 * Real.pi) =ᶠ[nhds q₀] id := by
      filter_upwards [E_col.W_ext_open.mem_nhds hq₀_ext] with q hq using hφ_per q hq
    exact ((hasFDerivAt_id q₀).congr_of_eventuallyEq hev).fderiv
  have hA_neg_comp : ∀ α : ℝ, (A_lin (-α)).comp (A_lin α) = ContinuousLinearMap.id ℝ Vec3 := by
    intro α; rw [hA_comp (-α) α, neg_add_cancel, hA_zero]
  let M₃ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun α =>
    Matrix.of fun i j => A_lin α (basisVec3 j) i
  have hM_mulVec : ∀ (α : ℝ) (v : Vec3), (M₃ α).mulVec v = A_lin α v := by
    intro α v; ext i
    conv_rhs => rw [vec3_eq_sum_basisVec3 v]
    rw [map_sum, Finset.sum_apply]
    simp only [M₃, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  have hM_zero : M₃ 0 = 1 := by
    ext i j; simp [M₃, hA_zero, basisVec3_apply, Matrix.one_apply]
  have hM_2pi : M₃ (2 * Real.pi) = 1 := by
    ext i j; simp [M₃, hA_2pi, basisVec3_apply, Matrix.one_apply]
  have hM_add : ∀ α β : ℝ, M₃ (α + β) = M₃ α * M₃ β := by
    intro α β; ext i j
    have h1 := congr_fun (hM_mulVec (α + β) (basisVec3 j)) i
    rw [← hA_comp α β, ContinuousLinearMap.comp_apply, ← hM_mulVec β, ← hM_mulVec α] at h1
    have hlhs : (M₃ (α + β)).mulVec (basisVec3 j) i = M₃ (α + β) i j := by
      simp [Matrix.mulVec, dotProduct, basisVec3_apply]
    have hrhs : ((M₃ α).mulVec ((M₃ β).mulVec (basisVec3 j))) i = (M₃ α * M₃ β) i j := by
      rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, basisVec3_apply]
    exact hlhs.symm.trans (h1.trans hrhs)
  have hM_per : ∀ α : ℝ, M₃ (α + 2 * Real.pi) = M₃ α := by
    intro α; rw [hM_add, hM_2pi, Matrix.mul_one]
  have hM_entry_cd : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun α : ℝ => M₃ α i j) := by
    intro i j
    let U_prod : Set (ℝ × Vec3) := (Set.univ : Set ℝ) ×ˢ E_col.W_ext
    have hUp_open : IsOpen U_prod := isOpen_univ.prod E_col.W_ext_open
    have hφi_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ₃ p.1 p.2 i) U_prod :=
      (coordCLM3 i).contDiff.comp_contDiffOn hφ_joint_cd
    have hdf_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fderiv ℝ (fun p : ℝ × Vec3 => φ₃ p.1 p.2 i)) U_prod :=
      hφi_cd.fderiv_of_isOpen hUp_open (by simp)
    have hfn : (fun α : ℝ => M₃ α i j) = fun α : ℝ =>
        fderiv ℝ (fun p : ℝ × Vec3 => φ₃ p.1 p.2 i) (α, q₀) ((0 : ℝ), basisVec3 j) := by
      ext α
      have hjoint_d : DifferentiableAt ℝ (fun p : ℝ × Vec3 => φ₃ p.1 p.2 i) (α, q₀) :=
        ((hφi_cd.contDiffAt (hUp_open.mem_nhds ⟨trivial, hq₀_ext⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcoord_hd : HasFDerivAt (fun y : Vec3 => φ₃ α y i)
          ((coordCLM3 i).comp (A_lin α)) q₀ :=
        (coordCLM3 i).hasFDerivAt.comp q₀ (hφ_diff α q₀ hq₀_ext).hasFDerivAt
      have hin : HasFDerivAt (fun y : Vec3 => (α, y)) (ContinuousLinearMap.inr ℝ ℝ Vec3) q₀ :=
        (hasFDerivAt_const α q₀).prodMk (hasFDerivAt_id q₀)
      have h1 := (hjoint_d.hasFDerivAt.comp q₀ hin).unique hcoord_hd
      have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 j)) h1
      simpa [M₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, coordCLM3]
        using happ.symm
    rw [hfn]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec3 j)).contDiff.comp
      (hdf_cd.comp_contDiff (contDiff_id.prodMk contDiff_const) fun _ => ⟨trivial, hq₀_ext⟩)
  -- 4. Conjugate `M₃` to `rotMat3 (m * θ)` and build the aligned spatial Bochner map `ψ₃`:
  obtain ⟨P₃, m, hP_unit, hP_conj⟩ :=
    exists_orthogonal_conj_of_periodic_rep3 M₃ hM_zero hM_2pi hM_add hM_entry_cd
  let F_int : Fin 3 → ℝ × Vec3 → ℝ := fun i p =>
    ∑ j : Fin 3, M₃ (-p.1) i j * (φ₃ p.1 p.2 j - q₀ j)
  have hF_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (F_int i) ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) := by
    intro i
    refine ContDiffOn.sum fun j _ => ?_
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => M₃ (-p.1) i j)
        ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) :=
      ((hM_entry_cd i j).comp contDiff_fst.neg).contDiffOn
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ₃ p.1 p.2 j - q₀ j)
        ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) :=
      ((coordCLM3 j).contDiff.comp_contDiffOn hφ_joint_cd).sub contDiffOn_const
    exact h1.mul h2
  let B : Vec3 → Vec3 := fun q i =>
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F_int i (α, q)
  have hB_cd : ContDiffOn ℝ (⊤ : ℕ∞) B E_col.W_ext :=
    contDiffOn_pi.mpr fun i =>
      contDiffOn_const.mul
        (contDiffOn_top_intervalIntegral_fin E_col.W_ext_open (hF_cd i) 0 (2 * Real.pi))
  have hB_q₀ : B q₀ = 0 := by
    ext i; dsimp [B, F_int]
    have h0 : ∀ α : ℝ, (∑ j : Fin 3, M₃ (-α) i j * (φ₃ α q₀ j - q₀ j)) = 0 := by
      intro α; rw [hφ_fix α]; simp
    simp_rw [h0]; simp
  have hB_fderiv : fderiv ℝ B q₀ = ContinuousLinearMap.id ℝ Vec3 := by
    have hpi_hd : ∀ i : Fin 3, HasFDerivAt (fun q => B q i) (coordCLM3 i) q₀ := by
      intro i
      have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
      have hint_hd := hasFDerivAt_intervalIntegral_fin E_col.W_ext_open
        ((hF_cd i).of_le h1_le) 0 (2 * Real.pi) hq₀_ext
      have hsmul := hint_hd.const_mul (2 * Real.pi)⁻¹
      convert hsmul using 1
      ext v
      simp only [_root_.smul_apply, _root_.sum_apply,
        smul_eq_mul, coordCLM3, coordCLMFin, ContinuousLinearMap.proj_apply]
      have heval : ∀ (α : ℝ) (k : Fin 3),
          fderiv ℝ (F_int i) (α, q₀) ((0 : ℝ), basisVecFin 3 k) =
            basisVecFin 3 k i := by
        intro α k
        have hF_eq : ∀ q : Vec3, F_int i (α, q) = (A_lin (-α) (φ₃ α q - q₀)) i := by
          intro q; dsimp only [F_int]
          have hm := congr_fun (hM_mulVec (-α) (φ₃ α q - q₀)) i
          rw [← hm]; simp [Matrix.mulVec, dotProduct]
        have hslice : HasFDerivAt (fun q : Vec3 => F_int i (α, q)) (coordCLM3 i) q₀ := by
          simp_rw [hF_eq]
          have hsub_hd : HasFDerivAt (fun q : Vec3 => φ₃ α q - q₀) (A_lin α) q₀ := by
            simpa using (hφ_diff α q₀ hq₀_ext).hasFDerivAt.sub (hasFDerivAt_const q₀ q₀)
          have hc := (coordCLM3 i).hasFDerivAt.comp q₀
            ((A_lin (-α)).hasFDerivAt.comp q₀ hsub_hd)
          rwa [show ((coordCLM3 i).comp ((A_lin (-α)).comp (A_lin α))) = coordCLM3 i by
            rw [hA_neg_comp α, ContinuousLinearMap.comp_id]] at hc
        have hU_open : IsOpen ((Set.univ : Set ℝ) ×ˢ E_col.W_ext) :=
          isOpen_univ.prod E_col.W_ext_open
        have hF_diff : DifferentiableAt ℝ (F_int i) (α, q₀) :=
          (((hF_cd i).contDiffAt (hU_open.mem_nhds ⟨trivial, hq₀_ext⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin : HasFDerivAt (fun q : Vec3 => (α, q))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) q₀ :=
          (hasFDerivAt_const α q₀).prodMk (hasFDerivAt_id q₀)
        have h1 := (hF_diff.hasFDerivAt.comp q₀ hin).unique hslice
        have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L (basisVecFin 3 k)) h1
        simpa [ContinuousLinearMap.comp_apply, coordCLM3] using happ
      simp_rw [heval]
      have hP_ne : (2 * Real.pi) ≠ 0 := ne_of_gt (mul_pos two_pos Real.pi_pos)
      have hint_const : ∀ k : Fin 3,
          (∫ _ : ℝ in (0 : ℝ)..(2 * Real.pi), basisVecFin 3 k i) =
            (2 * Real.pi) * basisVecFin 3 k i := fun _ => by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      simp_rw [hint_const]
      have hv_sum : v i = ∑ k : Fin 3, (basisVecFin 3 k i) * v k := by
        have h := congr_fun (vecFin_eq_sum_basisVecFin v) i
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc (2 * Real.pi), ← mul_assoc (2 * Real.pi)⁻¹,
          inv_mul_cancel₀ hP_ne, one_mul]
    exact (hasFDerivAt_pi.mpr hpi_hd).fderiv
  have hB_equiv : ∀ β : ℝ, ∀ q ∈ E_col.W_ext, B (φ₃ β q) = (M₃ β).mulVec (B q) := by
    intro β q hq; ext i
    dsimp [B]
    have hF_shift : ∀ α : ℝ,
        F_int i (α, φ₃ β q) = ∑ k : Fin 3, M₃ β i k * F_int k (α + β, q) := by
      intro α; dsimp [F_int]
      rw [← hφ_add α β q hq]
      have hneg : M₃ (-α) = M₃ β * M₃ (-(α + β)) := by
        rw [← hM_add β (-(α + β))]; congr 1; ring
      rw [hneg]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
    have hFk_cont : ∀ k : Fin 3, Continuous (fun α : ℝ => F_int k (α, q)) := fun k =>
      (hF_cd k).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hq⟩
    have hFk_per : ∀ k : Fin 3, Function.Periodic (fun α : ℝ => F_int k (α, q)) (2 * Real.pi) := by
      intro k α; dsimp [F_int]
      have h1 : -(α + 2 * Real.pi) = -α + (-(2 * Real.pi)) := by ring
      have hM_neg2pi : M₃ (-(2 * Real.pi)) = 1 := by
        have h := hM_add (-(2 * Real.pi)) (2 * Real.pi)
        rw [neg_add_cancel, hM_zero, hM_2pi, Matrix.mul_one] at h
        exact h.symm
      have hM_sh : M₃ (-(α + 2 * Real.pi)) = M₃ (-α) := by
        rw [h1, hM_add, hM_neg2pi, Matrix.mul_one]
      have hφ_sh : φ₃ (α + 2 * Real.pi) q = φ₃ α q := by
        rw [hφ_add α (2 * Real.pi) q hq, hφ_per q hq]
      rw [hM_sh, hφ_sh]
    simp_rw [hF_shift]
    have hint_f := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (s := (Finset.univ : Finset (Fin 3)))
      (f := fun (k : Fin 3) (α : ℝ) => M₃ β i k * F_int k (α + β, q))
      fun k _ => (continuous_const.mul ((hFk_cont k).comp
        (continuous_id.add continuous_const))).intervalIntegrable _ _
    rw [hint_f, Finset.mul_sum]
    have hrhs_mv : ((M₃ β).mulVec (B q)) i = ∑ k : Fin 3, M₃ β i k * B q k := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrhs_mv]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_periodic_add (hFk_cont k) (hFk_per k) β]
    ring
  let ψ₃ : Vec3 → Vec3 := fun q => P₃.mulVec (B q)
  let L_P : Vec3 →L[ℝ] Vec3 :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' P₃)
  have hL_P_coe : (L_P : Vec3 → Vec3) = P₃.mulVec := rfl
  have hψ₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ₃ E_col.W_ext :=
    L_P.contDiff.comp_contDiffOn hB_cd
  have hψ₃_q₀ : ψ₃ q₀ = 0 := by dsimp [ψ₃]; rw [hB_q₀, Matrix.mulVec_zero]
  have hψ₃_equiv : ∀ β : ℝ, ∀ q ∈ E_col.W_ext,
      ψ₃ (φ₃ β q) = (rotMat3 ((m : ℝ) * β)).mulVec (ψ₃ q) := by
    intro β q hq
    dsimp only [ψ₃]
    rw [hB_equiv β q hq, ← hP_conj β, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc P₃ * M₃ β
        = P₃ * M₃ β * (P₃⁻¹ * P₃) := by rw [Matrix.nonsing_inv_mul _ hP_unit, Matrix.mul_one]
      _ = P₃ * M₃ β * P₃⁻¹ * P₃ := by simp only [Matrix.mul_assoc]
  have hdet_ψ₃ : ((fderiv ℝ ψ₃ q₀ : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    have hB_hd : HasFDerivAt B (ContinuousLinearMap.id ℝ Vec3) q₀ := by
      rw [← hB_fderiv]
      exact (((hB_cd.contDiffAt (E_col.W_ext_open.mem_nhds hq₀_ext)).of_le
        (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have hψ_hd : HasFDerivAt ψ₃ L_P q₀ := by
      simpa [ψ₃, hL_P_coe, ContinuousLinearMap.comp_id] using L_P.hasFDerivAt.comp q₀ hB_hd
    rw [hψ_hd.fderiv]
    change (Matrix.toLin' P₃).det ≠ 0
    rw [LinearMap.det_toLin']
    exact hP_unit.ne_zero
  -- 5. Local smooth inverse of `ψ₃` on `W₀` and deduction of `m = 1`:
  obtain ⟨U_q, V_y, ψ₃_inv, hUq_open, hq₀_Uq, hUq_sub_W₀, hVy_open, h0_Vy,
    hψ_inv_cd, hψ_maps_Uq, hψ_inv_maps, hψ_left, hψ_right⟩ :=
    exists_smooth_local_inverse3 hW₀_open (hψ₃_cd.mono hW₀_sub) hq₀_W₀ hdet_ψ₃
  rw [hψ₃_q₀] at h0_Vy
  let U_inv : Set Vec3 :=
    {q ∈ E_col.W_ext | ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), φ₃ α q ∈ U_q}
  have hUinv_open : IsOpen U_inv :=
    isOpen_s1_flowCore3 E_col.W_ext_open hUq_open hφ_joint_cd.continuousOn
  have hq₀_Uinv : q₀ ∈ U_inv :=
    ⟨hq₀_ext, fun α _ => by rw [hφ_fix α]; exact hq₀_Uq⟩
  have hUinv_sub_Uq : U_inv ⊆ U_q := fun q hq => by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    simpa [hφ_zero q hq.1] using hq.2 0 h0
  have hm_eq_one : m = 1 := by
    by_contra hne1
    let θ₀ : ℝ := if m = 0 then Real.pi else 2 * Real.pi / (m : ℝ)
    let N_per : ℕ := if m = 0 then 2 else m
    have hθ₀_bounds : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ 0 < θ₀ ∧ θ₀ < 2 * Real.pi := by
      by_cases hm0 : m = 0
      · simp only [θ₀, hm0, ↓reduceIte]
        exact ⟨⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩, Real.pi_pos,
          by linarith [Real.pi_pos]⟩
      · have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
        have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm_gt1
        simp only [θ₀, hm0, ↓reduceIte]
        exact ⟨⟨le_of_lt (div_pos (by positivity) hm_pos),
          le_of_lt (div_lt_self (by positivity) hm_gt1)⟩,
          div_pos (by positivity) hm_pos, div_lt_self (by positivity) hm_gt1⟩
    have hN_pos : (0 : ℝ) < (N_per : ℝ) := by
      by_cases hm0 : m = 0
      · simp [N_per, hm0]
      · simp only [N_per, hm0, ↓reduceIte]; exact_mod_cast Nat.pos_of_ne_zero hm0
    have hN_mul : (N_per : ℝ) * θ₀ = 2 * Real.pi := by
      by_cases hm0 : m = 0
      · simp [N_per, θ₀, hm0]
      · simp only [N_per, θ₀, hm0, ↓reduceIte]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero hm0)
        field_simp [hm_ne]
    have hrot_θ₀ : rotMat3 ((m : ℝ) * θ₀) = 1 := by
      by_cases hm0 : m = 0
      · simp [hm0, rotMat3_zero]
      · simp only [θ₀, hm0, ↓reduceIte]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero hm0)
        have hmul : (m : ℝ) * (2 * Real.pi / (m : ℝ)) = 2 * Real.pi := by field_simp [hm_ne]
        rw [hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat3]
    have hfix_Uinv : ∀ x ∈ stationaryCylinder4 U_inv, E_col.Φ_ext θ₀ x = x := by
      intro x hx
      let q := spatialProj4 x
      have hq_Uinv : q ∈ U_inv := hx
      have hq_Uq : q ∈ U_q := hUinv_sub_Uq hq_Uinv
      have hφq_Uq : φ₃ θ₀ q ∈ U_q := hq_Uinv.2 θ₀ hθ₀_bounds.1
      have hψ_eq : ψ₃ (φ₃ θ₀ q) = ψ₃ q := by
        rw [hψ₃_equiv θ₀ q hq_Uinv.1, hrot_θ₀, Matrix.one_mulVec]
      have hsp_fix : φ₃ θ₀ q = q := by
        rw [← hψ_left (φ₃ θ₀ q) hφq_Uq, hψ_eq, hψ_left q hq_Uq]
      let c := τ_orb θ₀ q
      have hstep : ∀ t : ℝ, E_col.Φ_ext θ₀ (spacetimePoint4 t q) = spacetimePoint4 (t + c) q := by
        intro t; rw [hΦ_decomp θ₀ t q hq_Uinv.1, hsp_fix]
      have hx0 : spacetimePoint4 0 q ∈ Uext :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Uinv.1
      have hiter : ∀ k : ℕ,
          E_col.Φ_ext ((k : ℝ) * θ₀) (spacetimePoint4 0 q) = spacetimePoint4 ((k : ℝ) * c) q := by
        intro k; induction k with
        | zero => simp [E_col.periodic_flow.flow_zero _ hx0]
        | succ k ih =>
            have hadd : ((k + 1 : ℕ) : ℝ) * θ₀ = θ₀ + (k : ℝ) * θ₀ := by push_cast; ring
            rw [hadd, E_col.periodic_flow.flow_add θ₀ ((k : ℝ) * θ₀) _ hx0, ih, hstep]
            congr 1; push_cast; ring
      have hN := hiter N_per
      rw [hN_mul, E_col.periodic_flow.flow_period _ hx0] at hN
      have hc0 : c = 0 := by
        have h0 := congr_fun hN 0
        have hmul0 : (N_per : ℝ) * c = 0 := by simpa [spacetimePoint4] using h0.symm
        exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hN_pos)
      have hx_eta : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
      conv_lhs => rw [hx_eta]
      rw [hstep (x 0), hc0, add_zero, ← hx_eta]
    have hp₀_Uinv : p₀ ∈ stationaryCylinder4 U_inv :=
      (mem_stationaryCylinder4_spacetimePoint4 U_inv 0 q₀).mpr hq₀_Uinv
    have hUext_conn : IsConnected Uext := isConnected_stationaryCylinder4 E_col.W_ext_connected
    have hpb_Φ : ∀ x ∈ Uext, pullbackSym2_4 (E_col.Φ_ext θ₀) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ₀
    have hΦθ_cd : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun x => E_col.Φ_ext θ₀ x μ) Uext := fun μ =>
      ((E_col.periodic_flow.flow_smooth μ).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hx => ⟨trivial, hx⟩).of_le (by simp)
    have hev_id : ∀ μ : Fin 4, (fun x : Vec4 => E_col.Φ_ext θ₀ x μ) =ᶠ[nhds p₀] fun x => x μ := by
      intro μ
      filter_upwards [(isOpen_stationaryCylinder4 hUinv_open).mem_nhds hp₀_Uinv] with x hx
        using congr_fun (hfix_Uinv x hx) μ
    have hjac_one : jacobianMat4 (E_col.Φ_ext θ₀) p₀ = 1 := by
      ext μ b; unfold jacobianMat4; simp only [Matrix.of_apply, Matrix.one_apply]
      rw [pderiv4_eq_of_eventuallyEq (hev_id μ), pderiv4_coord]
    have hid_all :=
      isometry_eq_id_on_connected_of_fix_and_jacobian_one4
        S₀.vacuum.toIsSmoothLorentzianMetric4 hUext_open hUext_conn.isPreconnected hUext_sub_Ω
        hΦθ_cd (fun x hx => hUext_sub_Ω (E_col.periodic_flow.flow_maps θ₀ x hx)) hpb_Φ
        hp₀_ext (hfix_Uinv p₀ hp₀_Uinv) hjac_one
    obtain ⟨x_eff, hx_eff, hne_eff⟩ :=
      E_col.periodic_flow.effective_period θ₀ hθ₀_bounds.2.1 hθ₀_bounds.2.2
    exact hne_eff (hid_all x_eff hx_eff)
  have hψ₃_equiv1 : ∀ β : ℝ, ∀ q ∈ E_col.W_ext,
      ψ₃ (φ₃ β q) = (rotMat3 β).mulVec (ψ₃ q) := by
    intro β q hq; simpa [hm_eq_one] using hψ₃_equiv β q hq
  -- 6. `S¹`-averaged time shift `T_avg` and 4D `rot23Map4`-equivariant chart `Φ_chart`:
  let T_avg : Vec3 → ℝ := fun q =>
    (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), τ_orb α q
  have hT_avg_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_avg E_col.W_ext :=
    contDiffOn_const.mul
      (contDiffOn_top_intervalIntegral_fin E_col.W_ext_open hτ_joint_cd 0 (2 * Real.pi))
  have hT_avg_q₀ : T_avg q₀ = 0 := by
    dsimp [T_avg]; simp_rw [hτ_fix]; simp
  have hT_avg_cocycle : ∀ β : ℝ, ∀ q ∈ E_col.W_ext,
      T_avg (φ₃ β q) = T_avg q - τ_orb β q := by
    intro β q hq
    dsimp only [T_avg]
    have hτ_cont : Continuous (fun α : ℝ => τ_orb α q) :=
      hτ_joint_cd.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun α => ⟨trivial, hq⟩
    have hτ_per_fn : Function.Periodic (fun α : ℝ => τ_orb α q) (2 * Real.pi) := by
      intro α
      change τ_orb (α + 2 * Real.pi) q = τ_orb α q
      rw [hτ_add α (2 * Real.pi) q hq, hτ_per q hq, zero_add, hφ_per q hq]
    have hsh : ∀ α : ℝ, τ_orb α (φ₃ β q) = τ_orb (α + β) q - τ_orb β q := by
      intro α; linarith [hτ_add α β q hq]
    simp_rw [hsh]
    have hint_sub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun α : ℝ => τ_orb (α + β) q) (g := fun _ : ℝ => τ_orb β q)
      ((hτ_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      intervalIntegrable_const
    rw [hint_sub, intervalIntegral_periodic_add hτ_cont hτ_per_fn β]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [h2pi_ne]
  exact ⟨ψ₃, ψ₃_inv, T_avg, U_q, V_y, U_inv,
    hUq_open, hq₀_Uq, hUq_sub_W₀, hVy_open, h0_Vy, hUinv_open, hq₀_Uinv, hUinv_sub_Uq,
    fun _ hq => hq, hψ₃_cd, hψ_inv_cd, hT_avg_cd, hψ₃_q₀, hT_avg_q₀, hψ_left, hψ_right,
    hΦ_decomp, hφ_maps, hφ_zero, hφ_add, hφ_per, hψ₃_equiv1, hT_avg_cocycle⟩

/-- Existence of the local `C^∞` stationary `rot23Map4`-equivariant Bochner chart around any
spatial fixed point `q₀ ∈ W₀ ⊆ E_col.W_ext` (`E_col.Z_ext (0, q₀) = 0`), with `V_q ⊆ W₀`. -/
theorem exists_stationary_rot23_bochner_chart4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (hq₀_ext : q₀ ∈ E_col.W_ext)
    (hZ_zero : E_col.Z_ext (spacetimePoint4 0 q₀) = 0)
    {W₀ : Set Vec3} (hW₀_open : IsOpen W₀) (hW₀_sub : W₀ ⊆ E_col.W_ext)
    (hq₀_W₀ : q₀ ∈ W₀) :
    Nonempty (StationaryRot23BochnerChart4 S A E_col q₀) ∧
    ∃ C : StationaryRot23BochnerChart4 S A E_col q₀, C.V_q ⊆ W₀ := by
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let φ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (E_col.Φ_ext θ (spacetimePoint4 0 q))
  let τ_orb : ℝ → Vec3 → ℝ := fun θ q => E_col.Φ_ext θ (spacetimePoint4 0 q) 0
  obtain ⟨ψ₃, ψ₃_inv, T_avg, U_q, V_y, U_inv,
    _, hq₀_Uq, hUq_sub_W₀, hVy_open, h0_Vy, hUinv_open, hq₀_Uinv, hUinv_sub_Uq,
    hUinv_mem, hψ₃_cd, hψ_inv_cd, hT_avg_cd, hψ₃_q₀, hT_avg_q₀, hψ_left, hψ_right,
    hΦ_decomp, hφ_maps, hφ_zero, hφ_add, hφ_per, hψ₃_equiv1, hT_avg_cocycle⟩ :=
    exists_aligned_spatial_bochner_map3 S A E_col hq₀_ext hZ_zero hW₀_open hW₀_sub hq₀_W₀
  change ∀ q ∈ U_inv, q ∈ E_col.W_ext ∧ ∀ α ∈ Icc (0 : ℝ) (2 * Real.pi), φ₃ α q ∈ U_q at hUinv_mem
  change ∀ θ t : ℝ, ∀ q ∈ E_col.W_ext,
    E_col.Φ_ext θ (spacetimePoint4 t q) = spacetimePoint4 (t + τ_orb θ q) (φ₃ θ q) at hΦ_decomp
  change ∀ θ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ θ q ∈ E_col.W_ext at hφ_maps
  change ∀ q ∈ E_col.W_ext, φ₃ 0 q = q at hφ_zero
  change ∀ θ₁ θ₂ : ℝ, ∀ q ∈ E_col.W_ext, φ₃ (θ₁ + θ₂) q = φ₃ θ₁ (φ₃ θ₂ q) at hφ_add
  change ∀ q ∈ E_col.W_ext, φ₃ (2 * Real.pi) q = q at hφ_per
  change ∀ β : ℝ, ∀ q ∈ E_col.W_ext, ψ₃ (φ₃ β q) = (rotMat3 β).mulVec (ψ₃ q) at hψ₃_equiv1
  change ∀ β : ℝ, ∀ q ∈ E_col.W_ext, T_avg (φ₃ β q) = T_avg q - τ_orb β q at hT_avg_cocycle
  -- Choose `δ > 0` so `{y | (y 0)² + (y 1)² < δ² ∧ |y 2| < δ} ⊆ V_y ∩ ψ₃_inv ⁻¹' U_inv`:
  let V_y_good : Set Vec3 := V_y ∩ ψ₃_inv ⁻¹' U_inv
  have hVy_good_open : IsOpen V_y_good :=
    hψ_inv_cd.continuousOn.isOpen_inter_preimage hVy_open hUinv_open
  have h0_Vy_good : (0 : Vec3) ∈ V_y_good := by
    refine ⟨h0_Vy, ?_⟩
    change ψ₃_inv 0 ∈ U_inv
    have h0q : ψ₃_inv 0 = q₀ := by
      rw [← hψ₃_q₀]; exact hψ_left q₀ hq₀_Uq
    rw [h0q]; exact hq₀_Uinv
  obtain ⟨r_y, hr_y_pos, hball_Vy⟩ := Metric.isOpen_iff.mp hVy_good_open 0 h0_Vy_good
  let δ : ℝ := r_y / 2
  have hδ_pos : 0 < δ := half_pos hr_y_pos
  let perm_z : Vec4 → Vec3 := fun z => ![z 2, z 3, z 1]
  have hperm_cd : ContDiff ℝ (⊤ : ℕ∞) perm_z := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_coord4 2
    · exact contDiff_coord4 3
    · exact contDiff_coord4 1
  have hperm_in_Vy : ∀ z ∈ rot23Box4 δ, perm_z z ∈ V_y_good := by
    intro z hz
    apply hball_Vy
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_y_pos]
    intro i; fin_cases i
    · change |z 2| < r_y
      have : |z 2| ≤ Real.sqrt ((z 2) ^ 2 + (z 3) ^ 2) :=
        Real.abs_le_sqrt (by linarith [sq_nonneg (z 3)])
      have hlt : Real.sqrt ((z 2) ^ 2 + (z 3) ^ 2) < δ := by
        rw [← Real.sqrt_sq (le_of_lt hδ_pos)]
        exact Real.sqrt_lt_sqrt (by positivity) hz.2.2
      dsimp [δ] at hlt; linarith
    · change |z 3| < r_y
      have : |z 3| ≤ Real.sqrt ((z 2) ^ 2 + (z 3) ^ 2) :=
        Real.abs_le_sqrt (by linarith [sq_nonneg (z 2)])
      have hlt : Real.sqrt ((z 2) ^ 2 + (z 3) ^ 2) < δ := by
        rw [← Real.sqrt_sq (le_of_lt hδ_pos)]
        exact Real.sqrt_lt_sqrt (by positivity) hz.2.2
      dsimp [δ] at hlt; linarith
    · change |z 1| < r_y
      have hz1 : |z 1| < δ := hz.2.1
      dsimp [δ] at hz1; linarith
  let Φ_chart : Vec4 → Vec4 := fun z =>
    let q := ψ₃_inv (perm_z z)
    spacetimePoint4 (z 0 - T_avg q) q
  let Φ_chart_inv : Vec4 → Vec4 := fun x =>
    let q := spatialProj4 x
    ![x 0 + T_avg q, (ψ₃ q) 2, (ψ₃ q) 0, (ψ₃ q) 1]
  let V_q : Set Vec3 :=
    {q ∈ U_inv | |T_avg q| < δ / 2 ∧ |(ψ₃ q) 2| < δ ∧ ((ψ₃ q) 0) ^ 2 + ((ψ₃ q) 1) ^ 2 < δ ^ 2}
  have hVq_open : IsOpen V_q := by
    have hT_c : ContinuousOn (fun q => |T_avg q|) U_inv :=
      continuous_abs.comp_continuousOn (hT_avg_cd.continuousOn.mono fun _ hq => (hUinv_mem _ hq).1)
    have hψ_c : ContinuousOn ψ₃ U_inv := hψ₃_cd.continuousOn.mono fun _ hq => (hUinv_mem _ hq).1
    have h2_c : ContinuousOn (fun q => |(ψ₃ q) 2|) U_inv :=
      (continuous_abs.comp (continuous_apply 2)).comp_continuousOn hψ_c
    have h01_c : ContinuousOn (fun q => ((ψ₃ q) 0) ^ 2 + ((ψ₃ q) 1) ^ 2) U_inv :=
      (((continuous_apply (0 : Fin 3)).comp_continuousOn hψ_c).pow 2).add
        (((continuous_apply (1 : Fin 3)).comp_continuousOn hψ_c).pow 2)
    have ho1 := hT_c.isOpen_inter_preimage hUinv_open (isOpen_Iio (a := δ / 2))
    have ho2 := h2_c.isOpen_inter_preimage hUinv_open (isOpen_Iio (a := δ))
    have ho3 := h01_c.isOpen_inter_preimage hUinv_open (isOpen_Iio (a := δ ^ 2))
    convert (ho1.inter ho2).inter ho3 using 1
    ext q
    simp only [V_q, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun ⟨hq, h1, h2, h3⟩ => ⟨⟨⟨hq, h1⟩, ⟨hq, h2⟩⟩, ⟨hq, h3⟩⟩,
      fun ⟨⟨⟨hq, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩ => ⟨hq, h1, h2, h3⟩⟩
  have hq₀_Vq : q₀ ∈ V_q := by
    refine ⟨hq₀_Uinv, ?_, ?_, ?_⟩
    · rw [hT_avg_q₀, abs_zero]; positivity
    · rw [hψ₃_q₀]; simp [hδ_pos]
    · rw [hψ₃_q₀]; simp; positivity
  have hVq_sub_W₀ : V_q ⊆ W₀ := fun _ hq => hUq_sub_W₀ (hUinv_sub_Uq hq.1)
  have hVq_sub_Wext : V_q ⊆ E_col.W_ext := fun _ hq => (hUinv_mem _ hq.1).1
  let cylBox4 : Set Vec4 := {z : Vec4 | |z 1| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < δ ^ 2}
  have hcyl_open : IsOpen cylBox4 :=
    (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 1))).inter
      (isOpen_Iio.preimage (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2)))
  have hbox_sub_cyl : rot23Box4 δ ⊆ cylBox4 := fun _ hz => ⟨hz.2.1, hz.2.2⟩
  have hperm_cyl_Vy : ∀ z ∈ cylBox4, perm_z z ∈ V_y_good := by
    intro z hz
    have hz0 : (![0, z 1, z 2, z 3] : Vec4) ∈ rot23Box4 δ :=
      ⟨by simpa using hδ_pos, hz.1, hz.2⟩
    simpa [perm_z] using hperm_in_Vy ![0, z 1, z 2, z 3] hz0
  have hΦ_cyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart cylBox4 := by
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => ψ₃_inv (perm_z z)) cylBox4 :=
      hψ_inv_cd.comp hperm_cd.contDiffOn fun z hz => (hperm_cyl_Vy z hz).1
    have hT_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => T_avg (ψ₃_inv (perm_z z))) cylBox4 :=
      hT_avg_cd.comp hq_cd fun z hz => (hUinv_mem _ (hperm_cyl_Vy z hz).2).1
    refine contDiffOn_pi.mpr fun μ => ?_
    cases μ using Fin.cases with
    | zero => exact (contDiff_coord4 0).contDiffOn.sub hT_comp
    | succ i => exact (coordCLM3 i).contDiff.comp_contDiffOn hq_cd
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart (rot23Box4 δ) := hΦ_cyl_cd.mono hbox_sub_cyl
  have hΦ_inv_Uinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart_inv (stationaryCylinder4 U_inv) := by
    have hsp : ContDiffOn ℝ (⊤ : ℕ∞) spatialProj4 (stationaryCylinder4 U_inv) :=
      contDiff_spatialProj4.contDiffOn
    have hT_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => T_avg (spatialProj4 x))
        (stationaryCylinder4 U_inv) := hT_avg_cd.comp hsp fun _ hx => (hUinv_mem _ hx).1
    have hψ_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => ψ₃ (spatialProj4 x))
        (stationaryCylinder4 U_inv) := hψ₃_cd.comp hsp fun _ hx => (hUinv_mem _ hx).1
    refine contDiffOn_pi.mpr fun μ => ?_
    fin_cases μ
    · exact (contDiff_coord4 0).contDiffOn.add hT_c
    · exact (coordCLM3 2).contDiff.comp_contDiffOn hψ_c
    · exact (coordCLM3 0).contDiff.comp_contDiffOn hψ_c
    · exact (coordCLM3 1).contDiff.comp_contDiffOn hψ_c
  have hΦ_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_chart_inv (stationaryCylinder4 V_q) :=
    hΦ_inv_Uinv_cd.mono fun _ hx => hx.1
  have hΦ_maps : MapsTo Φ_chart (rot23Box4 δ) Uext := fun z hz =>
    (hUinv_mem _ (hperm_in_Vy z hz).2).1
  have hΦ_inv_slice : ∀ q ∈ V_q, Φ_chart_inv (spacetimePoint4 0 q) ∈ rot23Box4 δ := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Φ_chart_inv]; rw [spatialProj4_spacetimePoint4]; simpa using lt_trans hq.2.1 (half_lt_self hδ_pos)
    · dsimp [Φ_chart_inv]; rw [spatialProj4_spacetimePoint4]; exact hq.2.2.1
    · dsimp [Φ_chart_inv]; rw [spatialProj4_spacetimePoint4]; exact hq.2.2.2
  have hψ_inv_0 : ψ₃_inv 0 = q₀ := by rw [← hψ₃_q₀]; exact hψ_left q₀ hq₀_Uq
  have hΦ_zero : Φ_chart 0 = p₀ := by
    have hp0 : perm_z 0 = 0 := by ext i; fin_cases i <;> rfl
    dsimp [Φ_chart]; rw [hp0, hψ_inv_0, hT_avg_q₀]; simp [p₀]
  have hΦ_inv_zero : Φ_chart_inv p₀ = 0 := by
    ext μ; fin_cases μ <;> simp [Φ_chart_inv, p₀, spatialProj4_spacetimePoint4, hT_avg_q₀, hψ₃_q₀]
  have hΦ_left_cyl : ∀ z ∈ cylBox4, Φ_chart_inv (Φ_chart z) = z := by
    intro z hz
    have hpy : perm_z z ∈ V_y_good := hperm_cyl_Vy z hz
    have hψ_r : ψ₃ (ψ₃_inv (perm_z z)) = perm_z z := hψ_right (perm_z z) hpy.1
    ext μ; fin_cases μ <;>
      simp [Φ_chart, Φ_chart_inv, spatialProj4_spacetimePoint4, spacetimePoint4, hψ_r, perm_z]
  have hΦ_left : ∀ z ∈ rot23Box4 δ, Φ_chart_inv (Φ_chart z) = z :=
    fun z hz => hΦ_left_cyl z (hbox_sub_cyl hz)
  have hΦ_right : ∀ x ∈ stationaryCylinder4 V_q, Φ_chart (Φ_chart_inv x) = x := by
    intro x hx
    let q := spatialProj4 x
    have hq_Uq : q ∈ U_q := hUinv_sub_Uq hx.1
    have hperm_inv : perm_z (Φ_chart_inv x) = ψ₃ q := by
      ext i; fin_cases i <;> rfl
    dsimp only [Φ_chart]
    rw [hperm_inv, hψ_left q hq_Uq]
    ext μ; cases μ using Fin.cases with
    | zero => dsimp [Φ_chart_inv, spacetimePoint4, q]; ring
    | succ i => simp [spacetimePoint4, spatialProj4, q]
  -- Invertibility and constant sign of `(jacobianMat4 Φ_chart z).det` on `rot23Box4 δ`:
  have hjac_unit : ∀ z ∈ rot23Box4 δ, IsUnit (jacobianMat4 Φ_chart z).det := by
    intro z hz
    have hΦz_Uinv : Φ_chart z ∈ stationaryCylinder4 U_inv := (hperm_in_Vy z hz).2
    have hd_fwd : DifferentiableAt ℝ Φ_chart z :=
      ((hΦ_cd.contDiffAt ((isOpen_rot23Box4 δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_inv : DifferentiableAt ℝ Φ_chart_inv (Φ_chart z) :=
      ((hΦ_inv_Uinv_cd.contDiffAt
        ((isOpen_stationaryCylinder4 hUinv_open).mem_nhds hΦz_Uinv)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev : (Φ_chart_inv ∘ Φ_chart) =ᶠ[nhds z] id := by
      filter_upwards [(isOpen_rot23Box4 δ).mem_nhds hz] with w hw using hΦ_left w hw
    have hcomp_fd : (fderiv ℝ Φ_chart_inv (Φ_chart z)).comp (fderiv ℝ Φ_chart z) =
        ContinuousLinearMap.id ℝ Vec4 :=
      ((hd_inv.hasFDerivAt.comp z hd_fwd.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
        (hasFDerivAt_id z)
    have hmat_mul : jacobianMat4 Φ_chart_inv (Φ_chart z) * jacobianMat4 Φ_chart z = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.one_apply, jacobianMat4_eq_fderiv_apply hd_inv,
        jacobianMat4_eq_fderiv_apply hd_fwd]
      have hvec : fderiv ℝ Φ_chart z (basisVec4 b) =
          ∑ c : Fin 4, (fderiv ℝ Φ_chart z (basisVec4 b) c) • basisVec4 c :=
        vecFin_eq_sum_basisVecFin _
      have happ := congr_arg (fun L : Vec4 →L[ℝ] Vec4 => L (basisVec4 b) a) hcomp_fd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at happ
      rw [hvec, map_sum, Finset.sum_apply] at happ
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at happ
      simpa [basisVec4_apply] using happ
    have hdet1 : (jacobianMat4 Φ_chart_inv (Φ_chart z)).det * (jacobianMat4 Φ_chart z).det = 1 := by
      rw [← Matrix.det_mul, hmat_mul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0] at hdet1; linarith
  obtain ⟨ε_chart, hε_cases, hjac_sign⟩ :=
    const_sign_jacobian_on_rot23Box4 hδ_pos hΦ_cd hjac_unit
  -- Equivariance `Φ_chart (rot23Map4 θ z) = E_col.Φ_ext θ (Φ_chart z)` and generator pushforwards:
  have hequiv_rot23 : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ,
      Φ_chart (rot23Map4 θ z) = E_col.Φ_ext θ (Φ_chart z) := by
    intro θ z hz
    have hpy : perm_z z ∈ V_y_good := hperm_in_Vy z hz
    let q := ψ₃_inv (perm_z z)
    have hq_Uinv := hUinv_mem q hpy.2
    have hψ_q : ψ₃ q = perm_z z := hψ_right (perm_z z) hpy.1
    have hperm_rot : perm_z (rot23Map4 θ z) = (rotMat3 θ).mulVec (perm_z z) := by
      ext i; fin_cases i <;>
        simp [perm_z, rot23Map4, rotMat3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hφq_Uq : φ₃ θ q ∈ U_q := by
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hr_Icc : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨?_, le_of_lt ?_⟩
        · dsimp [r, k]; have := Int.floor_le (θ / (2 * Real.pi))
          have := (le_div_iff₀ h2pi_pos).mp this; linarith
        · dsimp [r, k]; have := Int.lt_floor_add_one (θ / (2 * Real.pi))
          have := (div_lt_iff₀ h2pi_pos).mp this; linarith
      have hφ_int : ∀ n : ℤ, ∀ y ∈ E_col.W_ext, φ₃ ((n : ℝ) * (2 * Real.pi)) y = y := by
        intro n
        induction n using Int.induction_on with
        | zero => intro y hy; simpa using hφ_zero y hy
        | succ n ih =>
            intro y hy
            push_cast at ih ⊢
            have hadd : ((n : ℝ) + 1) * (2 * Real.pi) =
                2 * Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
            rw [hadd, hφ_add _ _ y hy, ih y hy, hφ_per y hy]
        | pred n ih =>
            intro y hy
            push_cast at ih ⊢
            have hadd : (-(n : ℝ) - 1) * (2 * Real.pi) =
                (-(2 * Real.pi)) + (-(n : ℝ) * (2 * Real.pi)) := by ring
            have hneg_per : φ₃ (-(2 * Real.pi)) y = y := by
              have h1 := hφ_add (-(2 * Real.pi)) (2 * Real.pi) y hy
              rw [neg_add_cancel, hφ_zero y hy, hφ_per y hy] at h1
              exact h1.symm
            rw [hadd, hφ_add _ _ y hy, ih y hy, hneg_per]
      have hθ_decomp : θ = (k : ℝ) * (2 * Real.pi) + r := by dsimp [r]; ring
      rw [hθ_decomp, hφ_add _ _ q hq_Uinv.1, hφ_int k (φ₃ r q) (hφ_maps r q hq_Uinv.1)]
      exact hq_Uinv.2 r hr_Icc
    have hψ_φq : ψ₃ (φ₃ θ q) = perm_z (rot23Map4 θ z) := by
      rw [hψ₃_equiv1 θ q hq_Uinv.1, hψ_q, hperm_rot]
    have hinv_rot : ψ₃_inv (perm_z (rot23Map4 θ z)) = φ₃ θ q := by
      rw [← hψ_φq, hψ_left (φ₃ θ q) hφq_Uq]
    dsimp only [Φ_chart]
    change spacetimePoint4 ((rot23Map4 θ z) 0 - T_avg (ψ₃_inv (perm_z (rot23Map4 θ z))))
      (ψ₃_inv (perm_z (rot23Map4 θ z))) = E_col.Φ_ext θ (spacetimePoint4 (z 0 - T_avg q) q)
    have hr0 : (rot23Map4 θ z) 0 = z 0 := rfl
    rw [hr0, hinv_rot, hT_avg_cocycle θ q hq_Uinv.1, hΦ_decomp θ (z 0 - T_avg q) q hq_Uinv.1]
    congr 1; ring
  have hpush_T : ∀ z ∈ rot23Box4 δ,
      (jacobianMat4 Φ_chart z).mulVec (basisVec4 0) = stationaryVec4 (Φ_chart z) := by
    intro z hz
    ext μ
    have hd : DifferentiableAt ℝ Φ_chart z :=
      ((hΦ_cd.contDiffAt ((isOpen_rot23Box4 δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hmv : ((jacobianMat4 Φ_chart z).mulVec (basisVec4 0)) μ = pderiv4 0 (fun w => Φ_chart w μ) z := by
      simp [Matrix.mulVec, dotProduct, basisVec4_apply, jacobianMat4]
    rw [hmv]
    have hd_μ : DifferentiableAt ℝ (fun w => Φ_chart w μ) (z + (0 : ℝ) • basisVec4 0) := by
      simp only [zero_smul, add_zero]
      exact ((coordCLM4 μ).hasFDerivAt.comp z hd.hasFDerivAt).differentiableAt
    have hsh_coords : ∀ α : Fin 4,
        HasDerivAt (fun t : ℝ => (z + t • basisVec4 0) α) (basisVec4 0 α) 0 := fun α => by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 α)).const_add (z α)
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using h1
    have hcurve : HasDerivAt (fun t : ℝ => Φ_chart (z + t • basisVec4 0) μ)
        (pderiv4 0 (fun w => Φ_chart w μ) z) 0 := by
      have hc := hasDerivAt_comp_vec4_curve hd_μ hsh_coords
      simpa [dirDeriv4, zero_smul, add_zero, basisVec4_apply] using hc
    have hperm_sh : ∀ t : ℝ, perm_z (z + t • basisVec4 0) = perm_z z := by
      intro t; ext i; fin_cases i <;> simp [perm_z, basisVec4]
    cases μ using Fin.cases with
    | zero =>
        have hfn : (fun t : ℝ => Φ_chart (z + t • basisVec4 0) 0) =
            fun t : ℝ => (z 0 + t) - T_avg (ψ₃_inv (perm_z z)) := by
          ext t; simp [Φ_chart, hperm_sh t, basisVec4]
        rw [hfn] at hcurve
        have h1 : HasDerivAt (fun t : ℝ => (z 0 + t) - T_avg (ψ₃_inv (perm_z z))) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z 0)).sub_const
            (T_avg (ψ₃_inv (perm_z z)))
        rw [hcurve.unique h1]; rfl
    | succ i =>
        have hfn : (fun t : ℝ => Φ_chart (z + t • basisVec4 0) i.succ) =
            fun _ : ℝ => (ψ₃_inv (perm_z z)) i := by
          ext t; simp [Φ_chart, hperm_sh t]
        rw [hfn] at hcurve
        rw [hcurve.unique (hasDerivAt_const 0 ((ψ₃_inv (perm_z z)) i))]; rfl
  have hpush_rot : ∀ z ∈ rot23Box4 δ,
      (jacobianMat4 Φ_chart z).mulVec (rot23Vec4 z) = E_col.Z_ext (Φ_chart z) := by
    intro z hz
    have hd : DifferentiableAt ℝ Φ_chart z :=
      ((hΦ_cd.contDiffAt ((isOpen_rot23Box4 δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hrot_coords : ∀ α : Fin 4,
        HasDerivAt (fun θ : ℝ => rot23Map4 θ z α) (rot23Vec4 z α) 0 := by
      intro α; fin_cases α
      · simpa [rot23Map4, rot23Vec4] using hasDerivAt_const (0 : ℝ) (z 0)
      · simpa [rot23Map4, rot23Vec4] using hasDerivAt_const (0 : ℝ) (z 1)
      · have hc : HasDerivAt Real.cos 0 0 := by simpa using (hasDerivAt_id (0 : ℝ)).cos
        have hs : HasDerivAt Real.sin 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).sin
        have h1 := ((hasDerivAt_const (0 : ℝ) (z 2)).mul hc).fun_sub
          ((hasDerivAt_const (0 : ℝ) (z 3)).mul hs)
        simpa [rot23Map4, rot23Vec4] using h1
      · have hc : HasDerivAt Real.cos 0 0 := by simpa using (hasDerivAt_id (0 : ℝ)).cos
        have hs : HasDerivAt Real.sin 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).sin
        have h1 := ((hasDerivAt_const (0 : ℝ) (z 2)).mul hs).fun_add
          ((hasDerivAt_const (0 : ℝ) (z 3)).mul hc)
        simpa [rot23Map4, rot23Vec4] using h1
    have hrot0 : rot23Map4 0 z = z := by ext μ; fin_cases μ <;> simp [rot23Map4]
    ext μ
    have hmv : ((jacobianMat4 Φ_chart z).mulVec (rot23Vec4 z)) μ =
        dirDeriv4 (fun w => Φ_chart w μ) z (rot23Vec4 z) := by
      unfold dirDeriv4 jacobianMat4
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmv]
    have hd_μ : DifferentiableAt ℝ (fun w => Φ_chart w μ) (rot23Map4 0 z) := by
      rw [hrot0]; exact ((coordCLM4 μ).hasFDerivAt.comp z hd.hasFDerivAt).differentiableAt
    have hlhs := hasDerivAt_comp_vec4_curve hd_μ hrot_coords
    rw [hrot0] at hlhs
    have hfn : (fun θ : ℝ => Φ_chart (rot23Map4 θ z) μ) =
        fun θ : ℝ => E_col.Φ_ext θ (Φ_chart z) μ := by
      ext θ; rw [hequiv_rot23 θ z hz]
    rw [hfn] at hlhs
    have hΦz_ext : Φ_chart z ∈ Uext := hΦ_maps hz
    have hfl_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => E_col.Φ_ext θ (Φ_chart z) μ) :=
      (E_col.periodic_flow.flow_smooth μ).comp_contDiff (contDiff_id.prodMk contDiff_const)
        fun _ => ⟨trivial, hΦz_ext⟩
    have hrhs : HasDerivAt (fun θ : ℝ => E_col.Φ_ext θ (Φ_chart z) μ)
        (E_col.Z_ext (Φ_chart z) μ) 0 := by
      have hd0 := (((hfl_cd.contDiffAt (x := (0 : ℝ))).of_le (by simp)).differentiableAt
        one_ne_zero).hasDerivAt
      rwa [E_col.periodic_flow.flow_generator (Φ_chart z) hΦz_ext μ] at hd0
    exact hlhs.unique hrhs
  have haxis_iff : ∀ z ∈ rot23Box4 δ,
      E_col.Z_ext (Φ_chart z) = 0 ↔ (z 2 = 0 ∧ z 3 = 0) := by
    intro z hz
    rw [← hpush_rot z hz]
    constructor
    · intro h0
      have hJu := hjac_unit z hz
      have hrv0 : rot23Vec4 z = 0 := by
        have h1 := congr_arg ((jacobianMat4 Φ_chart z)⁻¹).mulVec h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mulVec,
            Matrix.mulVec_zero] at h1
      have h2 : -(z 3) = 0 := by simpa [rot23Vec4] using congr_fun hrv0 2
      have h3 : z 2 = 0 := by simpa [rot23Vec4] using congr_fun hrv0 3
      exact ⟨h3, neg_eq_zero.mp h2⟩
    · rintro ⟨hz2, hz3⟩
      have hrv0 : rot23Vec4 z = 0 := by
        ext μ; fin_cases μ <;> simp [rot23Vec4, hz2, hz3]
      rw [hrv0, Matrix.mulVec_zero]
  let C_out : StationaryRot23BochnerChart4 S A E_col q₀ :=
    { δ := δ
      δ_pos := hδ_pos
      ε_chart := ε_chart
      ε_chart_cases := hε_cases
      V_q := V_q
      V_q_open := hVq_open
      q₀_mem_V_q := hq₀_Vq
      V_q_sub_W_ext := hVq_sub_Wext
      Φ_chart := Φ_chart
      Φ_chart_inv := Φ_chart_inv
      Φ_chart_smooth := hΦ_cd
      Φ_chart_inv_smooth := hΦ_inv_cd
      Φ_chart_maps := hΦ_maps
      Φ_chart_inv_slice_maps := hΦ_inv_slice
      Φ_chart_zero := hΦ_zero
      Φ_chart_inv_zero := hΦ_inv_zero
      Φ_chart_left_inv := hΦ_left
      Φ_chart_right_inv := hΦ_right
      jac_unit := hjac_unit
      jac_sign := hjac_sign
      equivariant_rot23 := hequiv_rot23
      push_stationary := hpush_T
      push_rot23 := hpush_rot
      axis_iff := haxis_iff }
  exact ⟨⟨C_out⟩, C_out, hVq_sub_W₀⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
