module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylAxialTwist4

/-!
# Global Weyl Conjugate Coordinate `z_Weyl`, Pole-Corner Extension, & Axis Decomposition

Establishes Stage IIa of `SmoothExtremalKerrUniqueness`:

1. **Cartesian `S¹`-Laplacian Hadamard Factorization & Unified `rot23` Quotient Regularity**:
   For any `C^∞` function `F` on `rot23Box4 δ` invariant under `(z 2, z 3)`-planar rotations and
   vanishing on `{z 2 = z 3 = 0}`, constructs explicit `C^∞` quotients `Ψ_F, Ω_F` satisfying
   `pderiv4 2 F z = 2 * z 2 * Ψ_F z`, `pderiv4 3 F z = 2 * z 3 * Ψ_F z`, and
   `F z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_F z` with `Ω_F z = (1 / 4) * (∂_2² F + ∂_3² F)(z)` on
   `{z 2 = z 3 = 0}`, yielding a single unified `C^∞` extension lemma
   (`smooth_quotient_cross_on_rot23_ball4`) covering both interior symmetry-axis points and both
   `κ = 0` horizon–axis pole corners.
2. **Vacuum Closedness of `weylConjugateOneForm4` Off the Symmetry Axis**:
   Constructs a local circular block-diagonal chart `Ψ_circ` around every off-axis vacuum point
   `W[T, Z](x₀) > 0` via the commuting flows `(stationaryFlow4, E_col.Φ_ext)` and proves
   `pderiv4 a (weylConjugateOneForm4 g T Z · b) x₀ = pderiv4 b (weylConjugateOneForm4 g T Z · a) x₀`
   from the `2 × 2` cyclic trace of `ricci4 h = 0`.
3. **Global Smooth Integration of `z_Weyl` Across `W_ball'` & Horizon/Axis Calibration**:
   Cancels `σ_4²` covariantly across the degenerate horizon `∂Q`, glues the local `C^∞` witnesses
   across `Axis₃` and both `κ = 0` pole corners, integrates via
   `exists_smooth_potential_on_exteriorBall3` to obtain `z_Weyl ∈ C^∞(W_ball')` with
   `z_Weyl|_{∂Q} ≡ 0` and `(d/dR)|_{R=0} z_Weyl = 2 * y_W / (1 + y_W²)`, and decomposes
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

/-! ### 1. Cartesian `S¹`-Laplacian Hadamard factorization & open-dense `C^∞` gluing -/

/-- Planar rotation in coordinates `(2, 3)` of `Vec4`:
`rot23Map4 θ z = ![z 0, z 1, z 2 * cos θ - z 3 * sin θ, z 2 * sin θ + z 3 * cos θ]`. -/
def rot23Map4 (θ : ℝ) (z : Vec4) : Vec4 :=
  ![z 0, z 1, z 2 * Real.cos θ - z 3 * Real.sin θ, z 2 * Real.sin θ + z 3 * Real.cos θ]

/-- Rotational generator `![0, 0, -z 3, z 2]` of `rot23Map4 θ` at `θ = 0`. -/
def rot23Vec4 (z : Vec4) : Vec4 :=
  ![0, 0, -z 3, z 2]

/-- Scaling in coordinates `(2, 3)` of `Vec4`: `scale23 s z = ![z 0, z 1, s * z 2, s * z 3]`. -/
def scale23 (s : ℝ) (z : Vec4) : Vec4 :=
  ![z 0, z 1, s * z 2, s * z 3]

/-- Open `(2, 3)`-rotation-invariant cylinder box `{|z 0| < δ, |z 1| < δ, z_2² + z_3² < δ²}`. -/
def rot23Box4 (δ : ℝ) : Set Vec4 :=
  {z : Vec4 | |z 0| < δ ∧ |z 1| < δ ∧ (z 2) ^ 2 + (z 3) ^ 2 < δ ^ 2}

lemma isOpen_rot23Box4 (δ : ℝ) : IsOpen (rot23Box4 δ) := by
  have h0 : IsOpen {z : Vec4 | |z 0| < δ} :=
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))
  have h1 : IsOpen {z : Vec4 | |z 1| < δ} :=
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 1))
  have h23 : IsOpen {z : Vec4 | (z 2) ^ 2 + (z 3) ^ 2 < δ ^ 2} :=
    isOpen_Iio.preimage (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2))
  exact h0.inter (h1.inter h23)

lemma zero_mem_rot23Box4 {δ : ℝ} (hδ : 0 < δ) : (0 : Vec4) ∈ rot23Box4 δ := by
  refine ⟨by simpa using hδ, by simpa using hδ, ?_⟩
  simp; positivity

lemma rot23Map4_mem_rot23Box4 {δ : ℝ} (θ : ℝ) {z : Vec4} (hz : z ∈ rot23Box4 δ) :
    rot23Map4 θ z ∈ rot23Box4 δ := by
  refine ⟨hz.1, hz.2.1, ?_⟩
  dsimp [rot23Map4]
  have hcs : (z 2 * Real.cos θ - z 3 * Real.sin θ) ^ 2 +
      (z 2 * Real.sin θ + z 3 * Real.cos θ) ^ 2 =
      ((z 2) ^ 2 + (z 3) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [hcs, Real.cos_sq_add_sin_sq, mul_one]
  exact hz.2.2

lemma scale23_mem_rot23Box4 {δ s : ℝ} (hs : |s| ≤ 1) {z : Vec4} (hz : z ∈ rot23Box4 δ) :
    scale23 s z ∈ rot23Box4 δ := by
  refine ⟨hz.1, hz.2.1, ?_⟩
  dsimp [scale23]
  have hs2 : s ^ 2 ≤ 1 := by
    have h1 : |s| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rwa [sq_abs, one_pow] at h1
  have hle : (s * z 2) ^ 2 + (s * z 3) ^ 2 ≤ (z 2) ^ 2 + (z 3) ^ 2 := by
    have : (s * z 2) ^ 2 + (s * z 3) ^ 2 = s ^ 2 * ((z 2) ^ 2 + (z 3) ^ 2) := by ring
    rw [this]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hs2
  exact lt_of_le_of_lt hle hz.2.2

lemma contDiff_rot23Map4 (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rot23Map4 θ) := by
  rw [contDiff_pi]; intro μ; fin_cases μ
  · exact contDiff_coord4 0
  · exact contDiff_coord4 1
  · exact ((contDiff_coord4 2).mul contDiff_const).sub ((contDiff_coord4 3).mul contDiff_const)
  · exact ((contDiff_coord4 2).mul contDiff_const).add ((contDiff_coord4 3).mul contDiff_const)

lemma contDiff_scale23_joint : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => scale23 p.1 p.2) := by
  rw [contDiff_pi]; intro μ; fin_cases μ
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 0)
    exact (contDiff_coord4 0).comp (contDiff_snd (E := ℝ) (F := Vec4))
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1)
    exact (contDiff_coord4 1).comp (contDiff_snd (E := ℝ) (F := Vec4))
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * p.2 2)
    exact contDiff_fst.mul ((contDiff_coord4 2).comp (contDiff_snd (E := ℝ) (F := Vec4)))
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * p.2 3)
    exact contDiff_fst.mul ((contDiff_coord4 3).comp (contDiff_snd (E := ℝ) (F := Vec4)))

/-- Smooth cutoff `s ∈ ℝ ↦ clamp(s, -1, 1)` is not smooth; instead we use `sin²((π/2) s)` or
restrict `s ∈ Ioo (-r_s) r_s` with `r_s > 1` on a shrunk box `rot23Box4 (δ / 2)` so
`(s, z) ↦ scale23 s z` maps `Ioo (-2) 2 ×ˢ rot23Box4 (δ / 2)` into `rot23Box4 δ`! -/
lemma scale23_mem_rot23Box4_of_half {δ s : ℝ} (hs : |s| < 2)
    {z : Vec4} (hz : z ∈ rot23Box4 (δ / 2)) :
    scale23 s z ∈ rot23Box4 δ := by
  have hδ_pos : 0 < δ := by
    have : 0 ≤ |z 0| := abs_nonneg _
    linarith [hz.1]
  refine ⟨lt_trans hz.1 (half_lt_self hδ_pos), lt_trans hz.2.1 (half_lt_self hδ_pos), ?_⟩
  dsimp [scale23]
  have hs2 : s ^ 2 ≤ 4 := by
    have h1 : |s| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg s) (le_of_lt hs) 2
    rw [sq_abs] at h1; linarith
  have hsum_lt : (z 2) ^ 2 + (z 3) ^ 2 < δ ^ 2 / 4 := by
    have h1 := hz.2.2; linarith [show (δ / 2) ^ 2 = δ ^ 2 / 4 by ring]
  have hprod : (s * z 2) ^ 2 + (s * z 3) ^ 2 = s ^ 2 * ((z 2) ^ 2 + (z 3) ^ 2) := by ring
  rw [hprod]
  calc s ^ 2 * ((z 2) ^ 2 + (z 3) ^ 2)
      ≤ 4 * ((z 2) ^ 2 + (z 3) ^ 2) :=
        mul_le_mul_of_nonneg_right hs2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ < 4 * (δ ^ 2 / 4) := mul_lt_mul_of_pos_left hsum_lt (by norm_num)
    _ = δ ^ 2 := by ring

lemma hasDerivAt_rot23Map4_zero (z : Vec4) (μ : Fin 4) :
    HasDerivAt (fun θ : ℝ => rot23Map4 θ z μ) (rot23Vec4 z μ) 0 := by
  fin_cases μ
  · simpa [rot23Map4, rot23Vec4] using hasDerivAt_const (0 : ℝ) (z 0)
  · simpa [rot23Map4, rot23Vec4] using hasDerivAt_const (0 : ℝ) (z 1)
  · change HasDerivAt (fun θ : ℝ => z 2 * Real.cos θ - z 3 * Real.sin θ) (-z 3) 0
    have hc := (Real.hasDerivAt_cos 0).const_mul (z 2)
    have hs := (Real.hasDerivAt_sin 0).const_mul (z 3)
    simpa [Real.cos_zero, Real.sin_zero] using hc.fun_sub hs
  · change HasDerivAt (fun θ : ℝ => z 2 * Real.sin θ + z 3 * Real.cos θ) (z 2) 0
    have hs := (Real.hasDerivAt_sin 0).const_mul (z 2)
    have hc := (Real.hasDerivAt_cos 0).const_mul (z 3)
    simpa [Real.cos_zero, Real.sin_zero] using hs.fun_add hc

/-- Cartesian `S¹`-Laplacian Hadamard factorization on `rot23Box4 δ`:
any `C^∞` `(z 2, z 3)`-rotation-invariant function `F` on `rot23Box4 δ` vanishing on
`{z 2 = z 3 = 0}` admits `C^∞` quotients `Ψ_F, Ω_F : Vec4 → ℝ` on `rot23Box4 δ` such that
`pderiv4 2 F z = 2 * z 2 * Ψ_F z`, `pderiv4 3 F z = 2 * z 3 * Ψ_F z`,
`F z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_F z`, and on `{z 2 = z 3 = 0}` both equal
`(1 / 4) * (pderiv4 2 (pderiv4 2 F) z + pderiv4 3 (pderiv4 3 F) z)`. -/
theorem rot23_hadamard_factorization4
    {δ : ℝ} {F : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (rot23Box4 δ))
    (hF_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ, F (rot23Map4 θ z) = F z)
    (hF_zero : ∀ z ∈ rot23Box4 δ, z 2 = 0 → z 3 = 0 → F z = 0) :
    ∃ Ψ_F Ω_F : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_F (rot23Box4 δ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ω_F (rot23Box4 δ) ∧
      (∀ z ∈ rot23Box4 δ,
        pderiv4 2 F z = 2 * z 2 * Ψ_F z ∧
        pderiv4 3 F z = 2 * z 3 * Ψ_F z ∧
        F z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_F z) ∧
      (∀ z ∈ rot23Box4 δ, z 2 = 0 → z 3 = 0 →
        Ψ_F z = (1 / 4 : ℝ) * (pderiv4 2 (pderiv4 2 F) z + pderiv4 3 (pderiv4 3 F) z) ∧
        Ω_F z = (1 / 4 : ℝ) * (pderiv4 2 (pderiv4 2 F) z + pderiv4 3 (pderiv4 3 F) z)) := by
  let B := rot23Box4 δ
  have hB_open : IsOpen B := isOpen_rot23Box4 δ
  have hF2_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 2 F) B := contDiffOn_pderiv4_top 2 hB_open hF_cd
  have hF3_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 3 F) B := contDiffOn_pderiv4_top 3 hB_open hF_cd
  have hF22_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 2 (pderiv4 2 F)) B :=
    contDiffOn_pderiv4_top 2 hB_open hF2_cd
  have hF33_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 3 (pderiv4 3 F)) B :=
    contDiffOn_pderiv4_top 3 hB_open hF3_cd
  let L₂ : Vec4 → ℝ := fun w => pderiv4 2 (pderiv4 2 F) w + pderiv4 3 (pderiv4 3 F) w
  have hL₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) L₂ B := hF22_cd.add hF33_cd
  -- 1. Angular Killing identity `-z 3 * ∂_2 F z + z 2 * ∂_3 F z = 0` on `B`:
  have hF_ang : ∀ z ∈ B, -z 3 * pderiv4 2 F z + z 2 * pderiv4 3 F z = 0 := by
    intro z hz
    have hF_d : DifferentiableAt ℝ F (rot23Map4 0 z) := by
      have h0 : rot23Map4 0 z = z := by ext μ; fin_cases μ <;> simp [rot23Map4]
      rw [h0]
      exact ((hF_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec4_curve hF_d (hasDerivAt_rot23Map4_zero z)
    have h0 : rot23Map4 0 z = z := by ext μ; fin_cases μ <;> simp [rot23Map4]
    rw [h0] at hc
    have hconst : (fun θ : ℝ => F (rot23Map4 θ z)) = fun _ => F z := by
      ext θ; exact hF_rot θ z hz
    rw [hconst] at hc
    have hval := hc.unique (hasDerivAt_const 0 (F z))
    have hr0 : rot23Vec4 z 0 = 0 := rfl
    have hr1 : rot23Vec4 z 1 = 0 := rfl
    have hr2 : rot23Vec4 z 2 = -z 3 := rfl
    have hr3 : rot23Vec4 z 3 = z 2 := rfl
    simp only [Fin.sum_univ_four, hr0, hr1, hr2, hr3] at hval
    linarith
  -- 2. Axis gradient vanishing `∂_2 F z = ∂_3 F z = 0` when `z 2 = z 3 = 0`:
  have hF_grad_axis0 : ∀ z ∈ B, z 2 = 0 → z 3 = 0 →
      pderiv4 2 F z = 0 ∧ pderiv4 3 F z = 0 := by
    intro z hz hz2 hz3
    have hF_d : DifferentiableAt ℝ F z :=
      ((hF_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hrot_pi : ∀ w : Vec4, rot23Map4 Real.pi w = ![w 0, w 1, -w 2, -w 3] := by
      intro w; ext μ; fin_cases μ <;> simp [rot23Map4]
    have h2 : pderiv4 2 F z = 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => F (z + t • basisVec4 2)) (pderiv4 2 F z) 0 := by
        have hat : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • basisVec4 2) := by
          rw [zero_smul, add_zero]; exact hF_d.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z 2 0)
      have hd1' : HasDerivAt (fun t : ℝ => F (z + t • basisVec4 2)) (pderiv4 2 F z) (-(0 : ℝ)) := by
        simpa using hd1
      have hd_neg : HasDerivAt (fun t : ℝ => F (z + (-t) • basisVec4 2)) (-pderiv4 2 F z) 0 := by
        simpa [Function.comp_def] using hd1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      have hev : (fun t : ℝ => F (z + (-t) • basisVec4 2)) =ᶠ[nhds (0 : ℝ)]
          fun t : ℝ => F (z + t • basisVec4 2) := by
        have hcont : Continuous (fun t : ℝ => z + t • basisVec4 2) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [(hB_open.preimage hcont).mem_nhds (by simpa using hz)] with t ht
        have heq_w : z + (-t) • basisVec4 2 = rot23Map4 Real.pi (z + t • basisVec4 2) := by
          rw [hrot_pi]; ext μ; fin_cases μ <;> simp [basisVec4_apply, hz2, hz3]
        rw [heq_w, hF_rot Real.pi _ ht]
      have h_eq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd1
      linarith
    have h3 : pderiv4 3 F z = 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => F (z + t • basisVec4 3)) (pderiv4 3 F z) 0 := by
        have hat : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • basisVec4 3) := by
          rw [zero_smul, add_zero]; exact hF_d.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z 3 0)
      have hd1' : HasDerivAt (fun t : ℝ => F (z + t • basisVec4 3)) (pderiv4 3 F z) (-(0 : ℝ)) := by
        simpa using hd1
      have hd_neg : HasDerivAt (fun t : ℝ => F (z + (-t) • basisVec4 3)) (-pderiv4 3 F z) 0 := by
        simpa [Function.comp_def] using hd1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      have hev : (fun t : ℝ => F (z + (-t) • basisVec4 3)) =ᶠ[nhds (0 : ℝ)]
          fun t : ℝ => F (z + t • basisVec4 3) := by
        have hcont : Continuous (fun t : ℝ => z + t • basisVec4 3) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [(hB_open.preimage hcont).mem_nhds (by simpa using hz)] with t ht
        have heq_w : z + (-t) • basisVec4 3 = rot23Map4 Real.pi (z + t • basisVec4 3) := by
          rw [hrot_pi]; ext μ; fin_cases μ <;> simp [basisVec4_apply, hz2, hz3]
        rw [heq_w, hF_rot Real.pi _ ht]
      have h_eq := (hd_neg.congr_of_eventuallyEq hev.symm).unique hd1
      linarith
    exact ⟨h2, h3⟩
  -- 3. Differentiate `hF_ang` wrt `2` and `3` on `B`:
  have hF_ang_deriv : ∀ w ∈ B,
      pderiv4 3 F w = w 3 * pderiv4 2 (pderiv4 2 F) w - w 2 * pderiv4 2 (pderiv4 3 F) w ∧
      pderiv4 2 F w = w 2 * pderiv4 3 (pderiv4 3 F) w - w 3 * pderiv4 3 (pderiv4 2 F) w := by
    intro w hw
    have hdF2 : DifferentiableAt ℝ (pderiv4 2 F) w :=
      ((hF2_cd.contDiffAt (hB_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
    have hdF3 : DifferentiableAt ℝ (pderiv4 3 F) w :=
      ((hF3_cd.contDiffAt (hB_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
    let G_ang : Vec4 → ℝ := fun y => -y 3 * pderiv4 2 F y + y 2 * pderiv4 3 F y
    have hev0 : G_ang =ᶠ[nhds w] fun _ => (0 : ℝ) := by
      filter_upwards [hB_open.mem_nhds hw] with y hy using hF_ang y hy
    have hp2 : pderiv4 2 G_ang w = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev0 2, pderiv4_const]
    have hp3 : pderiv4 3 G_ang w = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev0 3, pderiv4_const]
    have hd_y2 : DifferentiableAt ℝ (fun y : Vec4 => y 2) w := differentiableAt_coord4 2 w
    have hd_ny3 : DifferentiableAt ℝ (fun y : Vec4 => -y 3) w := (differentiableAt_coord4 3 w).neg
    dsimp only [G_ang] at hp2 hp3
    rw [pderiv4_add (hd_ny3.fun_mul hdF2) (hd_y2.fun_mul hdF3) 2,
        pderiv4_mul hd_ny3 hdF2 2, pderiv4_mul hd_y2 hdF3 2,
        pderiv4_neg (f := fun y : Vec4 => y 3) 2, pderiv4_coord 2 3 w, pderiv4_coord 2 2 w] at hp2
    rw [pderiv4_add (hd_ny3.fun_mul hdF2) (hd_y2.fun_mul hdF3) 3,
        pderiv4_mul hd_ny3 hdF2 3, pderiv4_mul hd_y2 hdF3 3,
        pderiv4_neg (f := fun y : Vec4 => y 3) 3, pderiv4_coord 3 3 w, pderiv4_coord 3 2 w] at hp3
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at hp2 hp3
    exact ⟨by linarith, by linarith⟩
  -- 4. Smooth parametrization `s(θ) = sin² θ` (`θ ∈ [0, π/2]`):
  let scMap : ℝ × Vec4 → Vec4 := fun p => scale23 (Real.sin p.1 ^ 2) p.2
  have hsc_cd : ContDiff ℝ (⊤ : ℕ∞) scMap :=
    contDiff_scale23_joint.comp
      (((Real.contDiff_sin.pow 2).comp (contDiff_fst (E := ℝ) (F := Vec4))).prodMk
        (contDiff_snd (E := ℝ) (F := Vec4)))
  have hsc_maps : MapsTo scMap ((Set.univ : Set ℝ) ×ˢ B) B := by
    rintro ⟨θ, z⟩ ⟨_, hz⟩
    refine scale23_mem_rot23Box4 ?_ hz
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one θ
  let I_Ψ : ℝ × Vec4 → ℝ := fun p =>
    Real.sin p.1 ^ 3 * Real.cos p.1 * L₂ (scMap p)
  have hI_Ψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) I_Ψ ((Set.univ : Set ℝ) ×ˢ B) :=
    ((((Real.contDiff_sin.pow 3).mul Real.contDiff_cos).comp
      (contDiff_fst (E := ℝ) (F := Vec4))).contDiffOn).mul
      (hL₂_cd.comp hsc_cd.contDiffOn hsc_maps)
  let Ψ_F : Vec4 → ℝ := fun z => ∫ θ in (0 : ℝ)..(Real.pi / 2), I_Ψ (θ, z)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_F B :=
    contDiffOn_top_intervalIntegral_fin hB_open hI_Ψ_cd 0 (Real.pi / 2)
  let I_Ω : ℝ × Vec4 → ℝ := fun p =>
    4 * Real.sin p.1 ^ 3 * Real.cos p.1 * Ψ_F (scMap p)
  have hI_Ω_cd : ContDiffOn ℝ (⊤ : ℕ∞) I_Ω ((Set.univ : Set ℝ) ×ˢ B) :=
    ((((contDiff_const.mul (Real.contDiff_sin.pow 3)).mul Real.contDiff_cos).comp
      (contDiff_fst (E := ℝ) (F := Vec4))).contDiffOn).mul
      (hΨ_cd.comp hsc_cd.contDiffOn hsc_maps)
  let Ω_F : Vec4 → ℝ := fun z => ∫ θ in (0 : ℝ)..(Real.pi / 2), I_Ω (θ, z)
  have hΩ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ω_F B :=
    contDiffOn_top_intervalIntegral_fin hB_open hI_Ω_cd 0 (Real.pi / 2)
  have hsin2_hd : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    intro θ
    have h1 := (Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)
    exact (h1.congr_of_eventuallyEq
      (Eventually.of_forall fun t => sq (Real.sin t))).congr_deriv (by ring)
  -- Helper integral `∫_0^{π/2} sin³ θ cos θ dθ = 1 / 4`:
  have hint_sin3_cos :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ 3 * Real.cos θ) = 1 / 4 := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * Real.sin t ^ 4)
          (Real.sin θ ^ 3 * Real.cos θ) θ := by
      intro θ _
      have hs4 : HasDerivAt (fun t : ℝ => Real.sin t ^ 4)
          (2 * Real.sin θ * Real.cos θ * Real.sin θ ^ 2 +
           Real.sin θ ^ 2 * (2 * Real.sin θ * Real.cos θ)) θ :=
        ((hsin2_hd θ).fun_mul (hsin2_hd θ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => show Real.sin t ^ 4 = Real.sin t ^ 2 * Real.sin t ^ 2 by ring)
      exact (hs4.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    have hcont : Continuous (fun θ : ℝ => Real.sin θ ^ 3 * Real.cos θ) :=
      (Real.continuous_sin.pow 3).mul Real.continuous_cos
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    rw [Real.sin_pi_div_two, Real.sin_zero]; norm_num
  -- 5. Prove `pderiv4 2 F z = 2 * z 2 * Ψ_F z`, `pderiv4 3 F z = 2 * z 3 * Ψ_F z`, & `F z = ρ² Ω_F z`:
  have hsc_deriv : ∀ (z : Vec4) (θ : ℝ) (μ : Fin 4),
      HasDerivAt (fun t : ℝ => scMap (t, z) μ)
        (if μ = 2 then 2 * Real.sin θ * Real.cos θ * z 2
         else if μ = 3 then 2 * Real.sin θ * Real.cos θ * z 3 else 0) θ := by
    intro z θ μ
    fin_cases μ
    · simpa [scMap, scale23] using hasDerivAt_const θ (z 0)
    · simpa [scMap, scale23] using hasDerivAt_const θ (z 1)
    · simpa [scMap, scale23] using (hsin2_hd θ).mul_const (z 2)
    · simpa [scMap, scale23] using (hsin2_hd θ).mul_const (z 3)
  have hp23_all : ∀ z ∈ B,
      pderiv4 2 F z = 2 * z 2 * Ψ_F z ∧ pderiv4 3 F z = 2 * z 3 * Ψ_F z := by
    intro z hz
    let g_rad : ℝ → ℝ := fun θ =>
      Real.sin θ ^ 2 * (z 2 * pderiv4 2 F (scMap (θ, z)) + z 3 * pderiv4 3 F (scMap (θ, z)))
    have hg_rad_hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt g_rad (2 * ((z 2) ^ 2 + (z 3) ^ 2) * I_Ψ (θ, z)) θ := by
      intro θ _
      let w := scMap (θ, z)
      have hw_B : w ∈ B := hsc_maps ⟨trivial, hz⟩
      have hdF2_w : DifferentiableAt ℝ (pderiv4 2 F) w :=
        ((hF2_cd.contDiffAt (hB_open.mem_nhds hw_B)).of_le (by simp)).differentiableAt one_ne_zero
      have hdF3_w : DifferentiableAt ℝ (pderiv4 3 F) w :=
        ((hF3_cd.contDiffAt (hB_open.mem_nhds hw_B)).of_le (by simp)).differentiableAt one_ne_zero
      have hc2 := hasDerivAt_comp_vec4_curve hdF2_w (hsc_deriv z θ)
      have hc3 := hasDerivAt_comp_vec4_curve hdF3_w (hsc_deriv z θ)
      have hcomb := (hsin2_hd θ).fun_mul ((hc2.const_mul (z 2)).fun_add (hc3.const_mul (z 3)))
      refine hcomb.congr_deriv ?_
      obtain ⟨hang3, hang2⟩ := hF_ang_deriv w hw_B
      have hw2 : w 2 = Real.sin θ ^ 2 * z 2 := rfl
      have hw3 : w 3 = Real.sin θ ^ 2 * z 3 := rfl
      have hp23_comm : pderiv4 2 (pderiv4 3 F) w = pderiv4 3 (pderiv4 2 F) w :=
        pderiv4_comm 2 3 ((hF_cd.contDiffAt (hB_open.mem_nhds hw_B)).of_le (by simp))
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero,
        zero_add]
      dsimp only [I_Ψ, L₂]
      change (2 * Real.sin θ * Real.cos θ) * (z 2 * pderiv4 2 F w + z 3 * pderiv4 3 F w) +
          Real.sin θ ^ 2 *
            (z 2 * (2 * Real.sin θ * Real.cos θ * z 2 * pderiv4 2 (pderiv4 2 F) w +
                    2 * Real.sin θ * Real.cos θ * z 3 * pderiv4 3 (pderiv4 2 F) w) +
             z 3 * (2 * Real.sin θ * Real.cos θ * z 2 * pderiv4 2 (pderiv4 3 F) w +
                    2 * Real.sin θ * Real.cos θ * z 3 * pderiv4 3 (pderiv4 3 F) w)) =
        2 * ((z 2) ^ 2 + (z 3) ^ 2) *
          (Real.sin θ ^ 3 * Real.cos θ * (pderiv4 2 (pderiv4 2 F) w + pderiv4 3 (pderiv4 3 F) w))
      rw [hang2, hang3, hp23_comm, hw2, hw3]
      ring
    have hI_Ψ_cont : Continuous (fun θ : ℝ => 2 * ((z 2) ^ 2 + (z 3) ^ 2) * I_Ψ (θ, z)) :=
      continuous_const.mul (hI_Ψ_cd.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hz⟩)
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_rad_hd
      (hI_Ψ_cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc1
    have hg0 : g_rad 0 = 0 := by simp [g_rad]
    have hg_pi2 : g_rad (Real.pi / 2) = z 2 * pderiv4 2 F z + z 3 * pderiv4 3 F z := by
      have hsc1 : scMap (Real.pi / 2, z) = z := by
        ext μ; fin_cases μ <;> simp [scMap, scale23, Real.sin_pi_div_two]
      simp [g_rad, Real.sin_pi_div_two, hsc1]
    rw [hg0, hg_pi2, sub_zero] at hftc1
    have hrad_eq : z 2 * pderiv4 2 F z + z 3 * pderiv4 3 F z =
        2 * ((z 2) ^ 2 + (z 3) ^ 2) * Ψ_F z := hftc1.symm
    have hang_z := hF_ang z hz
    refine ⟨?_, ?_⟩
    · by_cases hρ0 : (z 2) ^ 2 + (z 3) ^ 2 = 0
      · have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        rw [(hF_grad_axis0 z hz hz2 hz3).1, hz2]; ring
      · apply mul_left_cancel₀ hρ0
        linear_combination z 2 * hrad_eq - z 3 * hang_z
    · by_cases hρ0 : (z 2) ^ 2 + (z 3) ^ 2 = 0
      · have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        rw [(hF_grad_axis0 z hz hz2 hz3).2, hz3]; ring
      · apply mul_left_cancel₀ hρ0
        linear_combination z 3 * hrad_eq + z 2 * hang_z
  have hF_eq_all : ∀ z ∈ B, F z = ((z 2) ^ 2 + (z 3) ^ 2) * Ω_F z := by
    intro z hz
    let f_rad : ℝ → ℝ := fun θ => F (scMap (θ, z))
    have hf_rad_hd : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt f_rad (((z 2) ^ 2 + (z 3) ^ 2) * I_Ω (θ, z)) θ := by
      intro θ _
      let w := scMap (θ, z)
      have hw_B : w ∈ B := hsc_maps ⟨trivial, hz⟩
      have hdF_w : DifferentiableAt ℝ F w :=
        ((hF_cd.contDiffAt (hB_open.mem_nhds hw_B)).of_le (by simp)).differentiableAt one_ne_zero
      have hc := hasDerivAt_comp_vec4_curve hdF_w (hsc_deriv z θ)
      refine hc.congr_deriv ?_
      obtain ⟨hp2_w, hp3_w⟩ := hp23_all w hw_B
      have hw2 : w 2 = Real.sin θ ^ 2 * z 2 := rfl
      have hw3 : w 3 = Real.sin θ ^ 2 * z 3 := rfl
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero,
        zero_add]
      dsimp only [I_Ω]
      change (2 * Real.sin θ * Real.cos θ * z 2) * pderiv4 2 F w +
          (2 * Real.sin θ * Real.cos θ * z 3) * pderiv4 3 F w =
        ((z 2) ^ 2 + (z 3) ^ 2) * (4 * Real.sin θ ^ 3 * Real.cos θ * Ψ_F w)
      rw [hp2_w, hp3_w, hw2, hw3]
      ring
    have hI_Ω_cont : Continuous (fun θ : ℝ => ((z 2) ^ 2 + (z 3) ^ 2) * I_Ω (θ, z)) :=
      continuous_const.mul (hI_Ω_cd.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hz⟩)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_rad_hd
      (hI_Ω_cont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc2
    have hf0 : f_rad 0 = 0 := by
      have hsc0 : scMap (0, z) = ![z 0, z 1, 0, 0] := by
        ext μ; fin_cases μ <;> simp [scMap, scale23]
      dsimp [f_rad]
      rw [hsc0]
      exact hF_zero _ ⟨hz.1, hz.2.1, by simp [show (0 : ℝ) < δ ^ 2 from
        lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hz.2.2]⟩ rfl rfl
    have hf_pi2 : f_rad (Real.pi / 2) = F z := by
      have hsc1 : scMap (Real.pi / 2, z) = z := by
        ext μ; fin_cases μ <;> simp [scMap, scale23, Real.sin_pi_div_two]
      simp [f_rad, hsc1]
    rw [hf0, hf_pi2, sub_zero] at hftc2
    exact hftc2.symm
  have haxis_val : ∀ z ∈ B, z 2 = 0 → z 3 = 0 →
      Ψ_F z = (1 / 4 : ℝ) * L₂ z ∧ Ω_F z = (1 / 4 : ℝ) * L₂ z := by
    intro z hz hz2 hz3
    have hsc_id : ∀ θ : ℝ, scMap (θ, z) = z := by
      intro θ; ext μ; fin_cases μ <;> simp [scMap, scale23, hz2, hz3]
    have hΨ_z : Ψ_F z = (1 / 4 : ℝ) * L₂ z := by
      dsimp [Ψ_F, I_Ψ]
      simp_rw [hsc_id, intervalIntegral.integral_mul_const, hint_sin3_cos]
    have hΩ_z : Ω_F z = (1 / 4 : ℝ) * L₂ z := by
      dsimp [Ω_F, I_Ω]
      simp_rw [hsc_id, hΨ_z]
      have hrew : ∀ θ : ℝ,
          4 * Real.sin θ ^ 3 * Real.cos θ * ((1 / 4 : ℝ) * L₂ z) =
            (Real.sin θ ^ 3 * Real.cos θ) * L₂ z := fun θ => by ring
      simp_rw [hrew, intervalIntegral.integral_mul_const, hint_sin3_cos]
    exact ⟨hΨ_z, hΩ_z⟩
  exact ⟨Ψ_F, Ω_F, hΨ_cd, hΩ_cd,
    fun z hz => ⟨(hp23_all z hz).1, (hp23_all z hz).2, hF_eq_all z hz⟩, haxis_val⟩

/-- Open-dense `C^∞` gluing lemma on `Vec3`: if `U_dense ⊆ W` (`IsOpen U_dense`, `IsOpen W`,
`W ⊆ closure U_dense`) and around every `q₀ ∈ W` there is an open `V₀ ⊆ W` (`q₀ ∈ V₀`) and a
`C^∞` vector field `f₀ : Vec3 → Vec3` agreeing with `β_raw` on `V₀ ∩ U_dense`, then there exists
a global `C^∞` vector field `β : Vec3 → Vec3` on `W` agreeing with `β_raw` on `U_dense` (and closed
on `W` whenever `β_raw` is closed on `U_dense`). -/
theorem exists_smooth_extension_from_open_dense3
    {W U_dense : Set Vec3} (hW_open : IsOpen W) (hU_open : IsOpen U_dense)
    (hU_sub : U_dense ⊆ W) (hU_dense : W ⊆ closure U_dense)
    (β_raw : Vec3 → Vec3)
    (hloc : ∀ q₀ ∈ W, ∃ (V₀ : Set Vec3) (f₀ : Vec3 → Vec3),
      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ V₀ ⊆ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) f₀ V₀ ∧
      EqOn f₀ β_raw (V₀ ∩ U_dense))
    (hclosed_U : ∀ q ∈ U_dense, ∀ i j : Fin 3,
      pderiv3 i (fun y => β_raw y j) q = pderiv3 j (fun y => β_raw y i) q) :
    ∃ β : Vec3 → Vec3,
      ContDiffOn ℝ (⊤ : ℕ∞) β W ∧
      EqOn β β_raw U_dense ∧
      ∀ q ∈ W, ∀ i j : Fin 3,
        pderiv3 i (fun y => β y j) q = pderiv3 j (fun y => β y i) q := by
  classical
  let β : Vec3 → Vec3 := fun q =>
    if hq : q ∈ W then (Classical.choose (Classical.choose_spec (hloc q hq))) q else β_raw q
  have hagrees_loc : ∀ (V₀ : Set Vec3) (f₀ : Vec3 → Vec3),
      IsOpen V₀ → V₀ ⊆ W → ContinuousOn f₀ V₀ → EqOn f₀ β_raw (V₀ ∩ U_dense) →
      ∀ q ∈ V₀, β q = f₀ q := by
    intro V₀ f₀ hV₀_open hV₀_sub hf₀_cont hf₀_eq q hq_V₀
    have hq_W : q ∈ W := hV₀_sub hq_V₀
    let V₁ := Classical.choose (hloc q hq_W)
    let f₁ := Classical.choose (Classical.choose_spec (hloc q hq_W))
    obtain ⟨hV₁_open, hq_V₁, _, hf₁_cd, hf₁_eq⟩ :=
      Classical.choose_spec (Classical.choose_spec (hloc q hq_W))
    have hβ_q : β q = f₁ q := by simp [β, hq_W]; rfl
    rw [hβ_q]
    let V01 := V₀ ∩ V₁
    have hV01_open : IsOpen V01 := hV₀_open.inter hV₁_open
    have hq_V01 : q ∈ V01 := ⟨hq_V₀, hq_V₁⟩
    by_contra hne
    have hpos : 0 < dist (f₁ q) (f₀ q) := dist_pos.mpr hne
    have hcont_d : ContinuousOn (fun y => dist (f₁ y) (f₀ y)) V01 :=
      continuous_dist.comp_continuousOn
        ((hf₁_cd.continuousOn.mono Set.inter_subset_right).prodMk
          (hf₀_cont.mono Set.inter_subset_left))
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont_d q hq_V01) (dist (f₁ q) (f₀ q)) hpos
    have hq_cl : q ∈ closure (V01 ∩ U_dense) := by
      have h1 : V01 ∩ closure U_dense ⊆ closure (V01 ∩ U_dense) :=
        hV01_open.inter_closure
      exact h1 ⟨hq_V01, hU_dense hq_W⟩
    obtain ⟨y, ⟨hy_V01, hy_U⟩, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hq_cl ε hε_pos
    have heq_y : f₁ y = f₀ y :=
      (hf₁_eq ⟨hy_V01.2, hy_U⟩).trans (hf₀_eq ⟨hy_V01.1, hy_U⟩).symm
    have hlt := hε_ball hy_V01 (by rwa [dist_comm])
    rw [Real.dist_eq, heq_y, dist_self, zero_sub, abs_neg,
        abs_of_pos hpos] at hlt
    exact lt_irrefl _ hlt
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β W := by
    intro q hq
    let V₁ := Classical.choose (hloc q hq)
    let f₁ := Classical.choose (Classical.choose_spec (hloc q hq))
    obtain ⟨hV₁_open, hq_V₁, hV₁_sub, hf₁_cd, hf₁_eq⟩ :=
      Classical.choose_spec (Classical.choose_spec (hloc q hq))
    have hev : β =ᶠ[nhds q] f₁ := by
      filter_upwards [hV₁_open.mem_nhds hq_V₁] with y hy
      exact hagrees_loc V₁ f₁ hV₁_open hV₁_sub hf₁_cd.continuousOn hf₁_eq y hy
    exact ((hf₁_cd.contDiffAt (hV₁_open.mem_nhds hq_V₁)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hβ_eq_U : EqOn β β_raw U_dense := by
    intro q hq_U
    have hq_W : q ∈ W := hU_sub hq_U
    let V₁ := Classical.choose (hloc q hq_W)
    let f₁ := Classical.choose (Classical.choose_spec (hloc q hq_W))
    obtain ⟨_, hq_V₁, _, _, hf₁_eq⟩ :=
      Classical.choose_spec (Classical.choose_spec (hloc q hq_W))
    have hβ_q : β q = f₁ q := by simp [β, hq_W]; rfl
    rw [hβ_q]
    exact hf₁_eq ⟨hq_V₁, hq_U⟩
  have hβ_closed : ∀ q ∈ W, ∀ i j : Fin 3,
      pderiv3 i (fun y => β y j) q = pderiv3 j (fun y => β y i) q := by
    intro q hq_W i j
    let D_ij : Vec3 → ℝ := fun y =>
      pderiv3 i (fun z => β z j) y - pderiv3 j (fun z => β z i) y
    have hD_cont : ContinuousOn D_ij W := by
      have hcd_j : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β z j) W :=
        (coordCLM3 j).contDiff.comp_contDiffOn hβ_cd
      have hcd_i : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β z i) W :=
        (coordCLM3 i).contDiff.comp_contDiffOn hβ_cd
      have hp1 : ContinuousOn (pderiv3 i (fun z => β z j)) W := by
        have hdf : ContinuousOn (fderiv ℝ (fun z => β z j)) W :=
          (hcd_j.fderiv_of_isOpen hW_open (m := (⊤ : ℕ∞)) (by simp)).continuousOn
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).continuous.comp_continuousOn hdf
      have hp2 : ContinuousOn (pderiv3 j (fun z => β z i)) W := by
        have hdf : ContinuousOn (fderiv ℝ (fun z => β z i)) W :=
          (hcd_i.fderiv_of_isOpen hW_open (m := (⊤ : ℕ∞)) (by simp)).continuousOn
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)).continuous.comp_continuousOn hdf
      exact hp1.sub hp2
    have hD_zero_U : ∀ y ∈ U_dense, D_ij y = 0 := by
      intro y hy_U
      have hev_j : (fun z => β z j) =ᶠ[nhds y] fun z => β_raw z j := by
        filter_upwards [hU_open.mem_nhds hy_U] with z hz using congr_fun (hβ_eq_U hz) j
      have hev_i : (fun z => β z i) =ᶠ[nhds y] fun z => β_raw z i := by
        filter_upwards [hU_open.mem_nhds hy_U] with z hz using congr_fun (hβ_eq_U hz) i
      dsimp [D_ij]
      rw [pderiv3_eq_of_eventuallyEq hev_j i, pderiv3_eq_of_eventuallyEq hev_i j,
          hclosed_U y hy_U i j, sub_self]
    by_contra hne
    have hDq_ne : D_ij q ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < |D_ij q| := abs_pos.mpr hDq_ne
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hD_cont q hq_W) |D_ij q| hpos
    have hq_cl : q ∈ closure (W ∩ U_dense) :=
      hW_open.inter_closure ⟨hq_W, hU_dense hq_W⟩
    obtain ⟨y, ⟨hy_W, hy_U⟩, hy_dist⟩ := Metric.mem_closure_iff.mp hq_cl ε hε_pos
    have hlt := hε_ball hy_W (by rwa [dist_comm])
    rw [Real.dist_eq, hD_zero_U y hy_U, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  exact ⟨β, hβ_cd, hβ_eq_U, hβ_closed⟩

/-- Explicit `4 × 4` orthogonal matrix of `rot23Map4 θ`. -/
def rot23Mat4 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0,           0;
     0, 1, 0,           0;
     0, 0, Real.cos θ, -Real.sin θ;
     0, 0, Real.sin θ,  Real.cos θ]

lemma rot23Map4_eq_mulVec (θ : ℝ) (z : Vec4) :
    rot23Map4 θ z = (rot23Mat4 θ).mulVec z := by
  ext μ; fin_cases μ <;>
    simp [rot23Map4, rot23Mat4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma rot23Mat4_transpose_mul_self (θ : ℝ) :
    (rot23Mat4 θ).transpose * rot23Mat4 θ = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

lemma rot23Mat4_mul_transpose_self (θ : ℝ) :
    rot23Mat4 θ * (rot23Mat4 θ).transpose = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [rot23Mat4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

lemma jacobianMat4_rot23Map4 (θ : ℝ) (z : Vec4) :
    jacobianMat4 (rot23Map4 θ) z = rot23Mat4 θ := by
  ext a b
  unfold jacobianMat4
  simp only [Matrix.of_apply]
  fin_cases a
  · change pderiv4 b (fun y : Vec4 => y 0) z = rot23Mat4 θ 0 b
    rw [pderiv4_coord]
    fin_cases b <;> simp [rot23Mat4]
  · change pderiv4 b (fun y : Vec4 => y 1) z = rot23Mat4 θ 1 b
    rw [pderiv4_coord]
    fin_cases b <;> simp [rot23Mat4]
  · change pderiv4 b (fun y : Vec4 => y 2 * Real.cos θ - y 3 * Real.sin θ) z = rot23Mat4 θ 2 b
    simp_rw [mul_comm _ (Real.cos θ), mul_comm _ (Real.sin θ)]
    rw [pderiv4_sub ((differentiableAt_coord4 2 z).const_mul _)
          ((differentiableAt_coord4 3 z).const_mul _) b,
        pderiv4_const_mul (differentiableAt_coord4 2 z) (Real.cos θ) b,
        pderiv4_const_mul (differentiableAt_coord4 3 z) (Real.sin θ) b,
        pderiv4_coord, pderiv4_coord]
    fin_cases b <;> simp [rot23Mat4]
  · change pderiv4 b (fun y : Vec4 => y 2 * Real.sin θ + y 3 * Real.cos θ) z = rot23Mat4 θ 3 b
    simp_rw [mul_comm _ (Real.sin θ), mul_comm _ (Real.cos θ)]
    rw [pderiv4_add ((differentiableAt_coord4 2 z).const_mul _)
          ((differentiableAt_coord4 3 z).const_mul _) b,
        pderiv4_const_mul (differentiableAt_coord4 2 z) (Real.sin θ) b,
        pderiv4_const_mul (differentiableAt_coord4 3 z) (Real.cos θ) b,
        pderiv4_coord, pderiv4_coord]
    fin_cases b <;> simp [rot23Mat4]

/-- Unified `C^∞` quotient regularity on `rot23Box4 δ` covering both interior symmetry-axis points
and `κ = 0` horizon–axis pole corners: if `h` is a smooth `rot23Map4`-invariant Lorentzian metric on
`rot23Box4 δ` (`δ > 0`) and `W_fn` is a `C^∞`, `z 0`-independent, `rot23Map4`-invariant scalar
vanishing on `{z 2 = z 3 = 0}` with `(∂_2² W_fn + ∂_3² W_fn)(0) > 0`, then on a smaller cylinder
`rot23Box4 δ₁` (`0 < δ₁ ≤ δ`) the cross-product quotient
`-(√(-det h(z)) / (2 * W_fn z)) * ∑_{μ,ν,α,λ} ε_{μνασ} (∂_0)^μ (rot23Vec4 z)^ν (h z)⁻¹ α λ ∂_λ W_fn z`
extends to a `C^∞` covector field `Q_ext : Vec4 → Vec4` with `0 < W_fn z` off `{z 2 = z 3 = 0}` and
`Q_ext 0 1 = √(-det(h 0)) * (1 / 4) * ((h 0)⁻¹ 2 2 + (h 0)⁻¹ 3 3) * ...` (`= √(-det(h 0)) * (1 / 2) * ((h 0)⁻¹ 2 2 + (h 0)⁻¹ 3 3)`). -/
theorem smooth_quotient_cross_on_rot23_ball4
    {δ : ℝ} (hδ : 0 < δ)
    {h : Sym2Field4} (hh : IsSmoothLorentzianMetric4 h (rot23Box4 δ))
    (hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ, pullbackSym2_4 (rot23Map4 θ) h z = h z)
    {W_fn : Vec4 → ℝ} (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (rot23Box4 δ))
    (hW_p0 : ∀ z ∈ rot23Box4 δ, pderiv4 0 W_fn z = 0)
    (hW_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ, W_fn (rot23Map4 θ z) = W_fn z)
    (hW_zero : ∀ z ∈ rot23Box4 δ, z 2 = 0 → z 3 = 0 → W_fn z = 0)
    (hW_lap_pos : 0 < pderiv4 2 (pderiv4 2 W_fn) 0 + pderiv4 3 (pderiv4 3 W_fn) 0) :
    ∃ (δ₁ : ℝ) (Q_ext : Vec4 → Vec4),
      0 < δ₁ ∧ δ₁ ≤ δ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q_ext (rot23Box4 δ₁) ∧
      (∀ z ∈ rot23Box4 δ₁, 0 < (z 2) ^ 2 + (z 3) ^ 2 → 0 < W_fn z) ∧
      (∀ z ∈ rot23Box4 δ₁, 0 < (z 2) ^ 2 + (z 3) ^ 2 → ∀ σ : Fin 4,
        Q_ext z σ =
          -(Real.sqrt (-(h z).det) / (2 * W_fn z)) *
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
              leviCivita4 μ ν α σ * (basisVec4 0 μ) * (rot23Vec4 z ν) *
                (h z)⁻¹ α lam * pderiv4 lam W_fn z) ∧
      Q_ext 0 1 =
        Real.sqrt (-(h 0).det) * (1 / 2 : ℝ) * ((h 0)⁻¹ 2 2 + (h 0)⁻¹ 3 3) := by
  let B := rot23Box4 δ
  have hB_open : IsOpen B := isOpen_rot23Box4 δ
  have h0_B : (0 : Vec4) ∈ B := zero_mem_rot23Box4 hδ
  -- 1. Factor `W_fn` via `rot23_hadamard_factorization4`:
  obtain ⟨Ψ_W, Ω_W, hΨW_cd, hΩW_cd, hW_fac, hW_ax⟩ :=
    rot23_hadamard_factorization4 hW_cd hW_rot hW_zero
  have hΩW_0_pos : 0 < Ω_W 0 := by
    rw [(hW_ax 0 h0_B rfl rfl).2]; linarith
  -- Differentiate `W_fn z = ((z 2)^2 + (z 3)^2) * Ω_W z` wrt `1` on `B`:
  have hp1_W : ∀ z ∈ B, pderiv4 1 W_fn z = ((z 2) ^ 2 + (z 3) ^ 2) * pderiv4 1 Ω_W z := by
    intro z hz
    have hev : W_fn =ᶠ[nhds z] fun y => ((y 2) ^ 2 + (y 3) ^ 2) * Ω_W y := by
      filter_upwards [hB_open.mem_nhds hz] with y hy using (hW_fac y hy).2.2
    rw [pderiv4_eq_of_eventuallyEq hev 1]
    have hd_ρ : DifferentiableAt ℝ (fun y : Vec4 => (y 2) ^ 2 + (y 3) ^ 2) z :=
      ((differentiableAt_coord4 2 z).fun_pow 2).fun_add ((differentiableAt_coord4 3 z).fun_pow 2)
    have hd_Ω : DifferentiableAt ℝ Ω_W z :=
      ((hΩW_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hp1_ρ : pderiv4 1 (fun y : Vec4 => (y 2) ^ 2 + (y 3) ^ 2) z = 0 :=
      pderiv4_eq_zero_of_indep hd_ρ fun t => by simp [basisVec4_apply]
    rw [pderiv4_mul hd_ρ hd_Ω 1, hp1_ρ, zero_mul, zero_add]
  -- 2. Rotation equivariance & symmetry of `(h z)⁻¹`:
  have hh_inv_symm : ∀ z ∈ B, ∀ a b : Fin 4, (h z)⁻¹ a b = (h z)⁻¹ b a := by
    intro z hz a b
    have hgu : IsUnit (h z).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh.lorentzian z hz).det_neg)
    have hsym : (h z).transpose = h z := (hh.lorentzian z hz).symm
    have htr : ((h z)⁻¹).transpose = (h z)⁻¹ := by
      have h1 : h z * ((h z)⁻¹).transpose = 1 := by
        calc h z * ((h z)⁻¹).transpose
            = (h z).transpose * ((h z)⁻¹).transpose := by rw [hsym]
          _ = ((h z)⁻¹ * h z).transpose := (Matrix.transpose_mul _ _).symm
          _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose := by rw [Matrix.nonsing_inv_mul _ hgu]
          _ = 1 := Matrix.transpose_one
      exact (Matrix.inv_eq_right_inv h1).symm
    have := congr_fun (congr_fun htr b) a
    simpa [Matrix.transpose_apply] using this
  have hh_inv_rot : ∀ θ : ℝ, ∀ z ∈ B,
      (h (rot23Map4 θ z))⁻¹ = rot23Mat4 θ * (h z)⁻¹ * (rot23Mat4 θ).transpose := by
    intro θ z hz
    let R := rot23Mat4 θ
    have hR_tR : R.transpose * R = 1 := rot23Mat4_transpose_mul_self θ
    have hR_Rt : R * R.transpose = 1 := rot23Mat4_mul_transpose_self θ
    have hpb : R.transpose * h (rot23Map4 θ z) * R = h z := by
      have h1 := hh_rot θ z hz
      change (jacobianMat4 (rot23Map4 θ) z).transpose * h (rot23Map4 θ z) *
        jacobianMat4 (rot23Map4 θ) z = h z at h1
      rwa [jacobianMat4_rot23Map4] at h1
    have h_fwd : h (rot23Map4 θ z) = R * h z * R.transpose := by
      calc h (rot23Map4 θ z)
          = (R * R.transpose) * h (rot23Map4 θ z) * (R * R.transpose) := by
              rw [hR_Rt, Matrix.one_mul, Matrix.mul_one]
        _ = R * (R.transpose * h (rot23Map4 θ z) * R) * R.transpose := by
              simp only [Matrix.mul_assoc]
        _ = R * h z * R.transpose := by rw [hpb]
    have hgu : IsUnit (h z).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hh.lorentzian z hz).det_neg)
    have hright : h (rot23Map4 θ z) * (R * (h z)⁻¹ * R.transpose) = 1 := by
      rw [h_fwd]
      calc (R * h z * R.transpose) * (R * (h z)⁻¹ * R.transpose)
          = R * h z * (R.transpose * R) * (h z)⁻¹ * R.transpose := by
              simp only [Matrix.mul_assoc]
        _ = R * (h z * (h z)⁻¹) * R.transpose := by
              rw [hR_tR, Matrix.mul_one, Matrix.mul_assoc R (h z) (h z)⁻¹]
        _ = R * 1 * R.transpose := by rw [Matrix.mul_nonsing_inv _ hgu]
        _ = 1 := by rw [Matrix.mul_one, hR_Rt]
    exact Matrix.inv_eq_right_inv hright
  -- 3. Factor `F_quad` and `F_mix` via `rot23_hadamard_factorization4`:
  let F_quad : Vec4 → ℝ := fun z =>
    (z 2) ^ 2 * (h z)⁻¹ 2 2 + 2 * z 2 * z 3 * (h z)⁻¹ 2 3 + (z 3) ^ 2 * (h z)⁻¹ 3 3
  have hFq_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_quad B :=
    ((((contDiff_coord4 2).pow 2).contDiffOn.mul (contDiffOn_inv_metric_entry4 hh 2 2)).add
      (((contDiffOn_const.mul (contDiff_coord4 2).contDiffOn).mul
        (contDiff_coord4 3).contDiffOn).mul (contDiffOn_inv_metric_entry4 hh 2 3))).add
      (((contDiff_coord4 3).pow 2).contDiffOn.mul (contDiffOn_inv_metric_entry4 hh 3 3))
  have hFq_rot : ∀ θ : ℝ, ∀ z ∈ B, F_quad (rot23Map4 θ z) = F_quad z := by
    intro θ z hz
    have hinv := hh_inv_rot θ z hz
    have h22 := congr_fun (congr_fun hinv 2) 2
    have h23 := congr_fun (congr_fun hinv 2) 3
    have h33 := congr_fun (congr_fun hinv 3) 3
    have hsym23 : (h z)⁻¹ 3 2 = (h z)⁻¹ 2 3 := hh_inv_symm z hz 3 2
    dsimp only [F_quad]
    rw [h22, h23, h33]
    simp [rot23Map4, rot23Mat4, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_four]
    rw [hsym23]
    linear_combination
      ((z 2) ^ 2 * (h z)⁻¹ 2 2 + 2 * z 2 * z 3 * (h z)⁻¹ 2 3 + (z 3) ^ 2 * (h z)⁻¹ 3 3) *
        (Real.cos θ ^ 2 + Real.sin θ ^ 2 + 1) * Real.cos_sq_add_sin_sq θ
  have hFq_zero : ∀ z ∈ B, z 2 = 0 → z 3 = 0 → F_quad z = 0 := by
    intro z _ h2 h3; dsimp [F_quad]; rw [h2, h3]; ring
  obtain ⟨_, Ω_quad, -, hΩq_cd, hFq_fac, -⟩ :=
    rot23_hadamard_factorization4 hFq_cd hFq_rot hFq_zero
  -- Wait: check `Ω_quad 0` directly from `F_quad ((0, 0, t, 0))` and `F_quad ((0, 0, 0, t))`!
  have hΩq_0 : Ω_quad 0 = (1 / 2 : ℝ) * ((h 0)⁻¹ 2 2 + (h 0)⁻¹ 3 3) := by
    let e2 : ℝ → Vec4 := fun t => ![0, 0, t, 0]
    let e3 : ℝ → Vec4 := fun t => ![0, 0, 0, t]
    have h_lim2 : Tendsto (fun t : ℝ => Ω_quad (e2 t))
        (nhdsWithin 0 (Ioi 0)) (nhds (Ω_quad 0)) := by
      have he2_cont : Continuous e2 := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;>
          first | exact continuous_const | exact continuous_id
      have h0_eq : e2 0 = 0 := by ext μ; fin_cases μ <;> simp [e2]
      have hat : ContinuousAt (Ω_quad ∘ e2) 0 :=
        ContinuousAt.comp (h0_eq.symm ▸ (hΩq_cd.continuousOn.continuousAt (hB_open.mem_nhds h0_B)))
          he2_cont.continuousAt
      rw [show Ω_quad 0 = (Ω_quad ∘ e2) 0 by dsimp; rw [h0_eq]]
      exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have h_lim2' : Tendsto (fun t : ℝ => Ω_quad (e2 t))
        (nhdsWithin 0 (Ioi 0)) (nhds ((h 0)⁻¹ 2 2)) := by
      have he2_cont : Continuous e2 := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;>
          first | exact continuous_const | exact continuous_id
      have h0_eq : e2 0 = 0 := by ext μ; fin_cases μ <;> simp [e2]
      have hev : (fun t : ℝ => Ω_quad (e2 t)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun t : ℝ => (h (e2 t))⁻¹ 2 2 := by
        have hmem : {t : ℝ | e2 t ∈ B} ∈ nhds (0 : ℝ) :=
          (hB_open.preimage he2_cont).mem_nhds (by simpa [h0_eq] using h0_B)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_B (ht_pos : 0 < t)
        have hf := (hFq_fac (e2 t) ht_B).2.2
        dsimp [F_quad, e2] at hf
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht_pos)
        apply mul_left_cancel₀ ht2
        linarith
      have hinv_cont : ContinuousAt ((fun w : Vec4 => (h w)⁻¹ 2 2) ∘ e2) 0 :=
        ContinuousAt.comp
          (h0_eq.symm ▸ ((contDiffOn_inv_metric_entry4 hh 2 2).continuousOn.continuousAt
            (hB_open.mem_nhds h0_B)))
          he2_cont.continuousAt
      have ht := hinv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      dsimp only [Function.comp_def] at ht
      rw [h0_eq] at ht
      exact ht.congr' hev.symm
    have hne_bot : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hΩq_eq22 : Ω_quad 0 = (h 0)⁻¹ 2 2 := tendsto_nhds_unique h_lim2 h_lim2'
    -- Similarly along `e3 t = ![0, 0, 0, t]`, `Ω_quad 0 = (h 0)⁻¹ 3 3`:
    have h_lim3 : Tendsto (fun t : ℝ => Ω_quad (e3 t))
        (nhdsWithin 0 (Ioi 0)) (nhds (Ω_quad 0)) := by
      have he3_cont : Continuous e3 := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;>
          first | exact continuous_const | exact continuous_id
      have h0_eq : e3 0 = 0 := by ext μ; fin_cases μ <;> simp [e3]
      have hat : ContinuousAt (Ω_quad ∘ e3) 0 :=
        ContinuousAt.comp (h0_eq.symm ▸ (hΩq_cd.continuousOn.continuousAt (hB_open.mem_nhds h0_B)))
          he3_cont.continuousAt
      rw [show Ω_quad 0 = (Ω_quad ∘ e3) 0 by dsimp; rw [h0_eq]]
      exact hat.tendsto.mono_left nhdsWithin_le_nhds
    have h_lim3' : Tendsto (fun t : ℝ => Ω_quad (e3 t))
        (nhdsWithin 0 (Ioi 0)) (nhds ((h 0)⁻¹ 3 3)) := by
      have he3_cont : Continuous e3 := by
        rw [continuous_pi_iff]; intro μ; fin_cases μ <;>
          first | exact continuous_const | exact continuous_id
      have h0_eq : e3 0 = 0 := by ext μ; fin_cases μ <;> simp [e3]
      have hev : (fun t : ℝ => Ω_quad (e3 t)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun t : ℝ => (h (e3 t))⁻¹ 3 3 := by
        have hmem : {t : ℝ | e3 t ∈ B} ∈ nhds (0 : ℝ) :=
          (hB_open.preimage he3_cont).mem_nhds (by simpa [h0_eq] using h0_B)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht_B (ht_pos : 0 < t)
        have hf := (hFq_fac (e3 t) ht_B).2.2
        dsimp [F_quad, e3] at hf
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht_pos)
        apply mul_left_cancel₀ ht2
        linarith
      have hinv_cont : ContinuousAt ((fun w : Vec4 => (h w)⁻¹ 3 3) ∘ e3) 0 :=
        ContinuousAt.comp
          (h0_eq.symm ▸ ((contDiffOn_inv_metric_entry4 hh 3 3).continuousOn.continuousAt
            (hB_open.mem_nhds h0_B)))
          he3_cont.continuousAt
      have ht := hinv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      dsimp only [Function.comp_def] at ht
      rw [h0_eq] at ht
      exact ht.congr' hev.symm
    have hΩq_eq33 : Ω_quad 0 = (h 0)⁻¹ 3 3 := tendsto_nhds_unique h_lim3 h_lim3'
    linarith
  let F_mix : Vec4 → ℝ := fun z => z 2 * (h z)⁻¹ 1 2 + z 3 * (h z)⁻¹ 1 3
  have hFm_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_mix B :=
    ((contDiff_coord4 2).contDiffOn.mul (contDiffOn_inv_metric_entry4 hh 1 2)).add
      ((contDiff_coord4 3).contDiffOn.mul (contDiffOn_inv_metric_entry4 hh 1 3))
  have hFm_rot : ∀ θ : ℝ, ∀ z ∈ B, F_mix (rot23Map4 θ z) = F_mix z := by
    intro θ z hz
    have hinv := hh_inv_rot θ z hz
    have h12 := congr_fun (congr_fun hinv 1) 2
    have h13 := congr_fun (congr_fun hinv 1) 3
    dsimp only [F_mix]
    rw [h12, h13]
    simp [rot23Map4, rot23Mat4, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_four]
    linear_combination
      (z 2 * (h z)⁻¹ 1 2 + z 3 * (h z)⁻¹ 1 3) * Real.cos_sq_add_sin_sq θ
  have hFm_zero : ∀ z ∈ B, z 2 = 0 → z 3 = 0 → F_mix z = 0 := by
    intro z _ h2 h3; dsimp [F_mix]; rw [h2, h3]; ring
  obtain ⟨_, Ω_mix, -, hΩm_cd, hFm_fac, -⟩ :=
    rot23_hadamard_factorization4 hFm_cd hFm_rot hFm_zero
  -- 4. Choose `δ₁ ∈ (0, δ]` so `0 < Ω_W z` on `rot23Box4 δ₁`:
  have hB_pos_open : IsOpen {z ∈ B | 0 < Ω_W z} :=
    hΩW_cd.continuousOn.isOpen_inter_preimage hB_open isOpen_Ioi
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hB_pos_open 0 ⟨h0_B, hΩW_0_pos⟩
  let δ₁ : ℝ := min δ (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (half_pos hr₁_pos)
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  let B₁ := rot23Box4 δ₁
  have hB₁_sub_B : B₁ ⊆ B := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ₁_le, lt_of_lt_of_le hz.2.1 hδ₁_le,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₁_pos) hδ₁_le 2)⟩
  have hΩW_pos_B₁ : ∀ z ∈ B₁, 0 < Ω_W z := by
    intro z hz
    have hdist : dist z 0 < r₁ := by
      rw [dist_pi_lt_iff hr₁_pos]
      intro μ; fin_cases μ
      · simpa using lt_of_lt_of_le hz.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
      · simpa using lt_of_lt_of_le hz.2.1 ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
      · have hsq : |z 2| ^ 2 < δ₁ ^ 2 := by
          rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
        have hlt : |z 2| < δ₁ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₁_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
      · have hsq : |z 3| ^ 2 < δ₁ ^ 2 := by
          rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
        have hlt : |z 3| < δ₁ := lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₁_pos) hsq
        simpa using lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
    exact (hr₁_sub hdist).2
  -- 5. Assemble the explicit `C^∞` extension `Q_ext : Vec4 → Vec4` on `B₁`:
  let p1_ΩW : Vec4 → ℝ := pderiv4 1 Ω_W
  have hp1_ΩW_cd : ContDiffOn ℝ (⊤ : ℕ∞) p1_ΩW B := contDiffOn_pderiv4_top 1 hB_open hΩW_cd
  let sdet : Vec4 → ℝ := fun z => Real.sqrt (-(h z).det)
  have hsdet_cd : ContDiffOn ℝ (⊤ : ℕ∞) sdet B := contDiffOn_sqrt_neg_det4 hh
  let pref₁ : Vec4 → ℝ := fun z => sdet z / (2 * Ω_W z)
  have hpref₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) pref₁ B₁ :=
    (hsdet_cd.mono hB₁_sub_B).div (contDiffOn_const.mul (hΩW_cd.mono hB₁_sub_B))
      fun z hz => ne_of_gt (by linarith [hΩW_pos_B₁ z hz])
  let K₁ : Vec4 → ℝ := fun z => (h z)⁻¹ 1 1 * p1_ΩW z + 2 * Ψ_W z * Ω_mix z
  have hK₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) K₁ B :=
    ((contDiffOn_inv_metric_entry4 hh 1 1).mul hp1_ΩW_cd).add
      ((contDiffOn_const.mul hΨW_cd).mul hΩm_cd)
  let Q_ext : Vec4 → Vec4 := fun z σ =>
    match σ with
    | 0 => 0
    | 1 => pref₁ z * (((z 2) ^ 2 + (z 3) ^ 2) * Ω_mix z * p1_ΩW z + 2 * Ψ_W z * Ω_quad z)
    | 2 => -pref₁ z * z 2 * K₁ z
    | 3 => -pref₁ z * z 3 * K₁ z
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Q_ext B₁ := by
    rw [contDiffOn_pi]; intro σ; fin_cases σ
    · exact contDiffOn_const
    · refine hpref₁_cd.mul ?_
      exact (((((contDiff_coord4 2).pow 2).add ((contDiff_coord4 3).pow 2)).contDiffOn.mono
        hB₁_sub_B |>.mul (hΩm_cd.mono hB₁_sub_B)).mul (hp1_ΩW_cd.mono hB₁_sub_B)).add
        ((contDiffOn_const.mul (hΨW_cd.mono hB₁_sub_B)).mul (hΩq_cd.mono hB₁_sub_B))
    · exact (hpref₁_cd.neg.mul (contDiff_coord4 2).contDiffOn).mul (hK₁_cd.mono hB₁_sub_B)
    · exact (hpref₁_cd.neg.mul (contDiff_coord4 3).contDiffOn).mul (hK₁_cd.mono hB₁_sub_B)
  have hW_pos_B₁ : ∀ z ∈ B₁, 0 < (z 2) ^ 2 + (z 3) ^ 2 → 0 < W_fn z := by
    intro z hz hρ_pos
    rw [(hW_fac z (hB₁_sub_B hz)).2.2]
    exact mul_pos hρ_pos (hΩW_pos_B₁ z hz)
  have hQ_eq : ∀ z ∈ B₁, 0 < (z 2) ^ 2 + (z 3) ^ 2 → ∀ σ : Fin 4,
      Q_ext z σ =
        -(Real.sqrt (-(h z).det) / (2 * W_fn z)) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α σ * (basisVec4 0 μ) * (rot23Vec4 z ν) *
              (h z)⁻¹ α lam * pderiv4 lam W_fn z := by
    intro z hz hρ_pos σ
    have hz_B : z ∈ B := hB₁_sub_B hz
    have hρ_ne : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 := ne_of_gt hρ_pos
    have hΩ_ne : Ω_W z ≠ 0 := ne_of_gt (hΩW_pos_B₁ z hz)
    obtain ⟨hp2W, hp3W, hW_eq⟩ := hW_fac z hz_B
    have hp0W : pderiv4 0 W_fn z = 0 := hW_p0 z hz_B
    have hp1W : pderiv4 1 W_fn z = ((z 2) ^ 2 + (z 3) ^ 2) * p1_ΩW z := hp1_W z hz_B
    have hFq_eq := (hFq_fac z hz_B).2.2
    have hFm_eq := (hFm_fac z hz_B).2.2
    dsimp [F_quad] at hFq_eq
    dsimp [F_mix] at hFm_eq
    have hs21 : (h z)⁻¹ 2 1 = (h z)⁻¹ 1 2 := hh_inv_symm z hz_B 2 1
    have hs31 : (h z)⁻¹ 3 1 = (h z)⁻¹ 1 3 := hh_inv_symm z hz_B 3 1
    have hs32 : (h z)⁻¹ 3 2 = (h z)⁻¹ 2 3 := hh_inv_symm z hz_B 3 2
    have hr0 : rot23Vec4 z 0 = 0 := rfl
    have hr1 : rot23Vec4 z 1 = 0 := rfl
    have hr2 : rot23Vec4 z 2 = -z 3 := rfl
    have hr3 : rot23Vec4 z 3 = z 2 := rfl
    fin_cases σ
    · simp only [Q_ext, Fin.zero_eta, Fin.sum_univ_four, leviCivita4, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num
    · simp only [Q_ext, pref₁, sdet, Fin.mk_one, Fin.sum_univ_four, leviCivita4, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, hr0, hr1, hr2, hr3, hp0W, hp1W, hp2W, hp3W,
        hW_eq, hs21, hs31, hs32]
      norm_num
      field_simp [hρ_ne, hΩ_ne]
      linear_combination
        -Real.sqrt (-(h z).det) *
          (((z 2) ^ 2 + (z 3) ^ 2) * p1_ΩW z * hFm_eq + 2 * Ψ_W z * hFq_eq)
    · simp only [Q_ext, pref₁, sdet, K₁, Fin.reduceFinMk, Fin.sum_univ_four, leviCivita4,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hr0, hr1, hr2, hr3,
        hp0W, hp1W, hp2W, hp3W, hW_eq, hs21, hs31, hs32]
      norm_num
      field_simp [hρ_ne, hΩ_ne]
      linear_combination
        -Real.sqrt (-(h z).det) * z 2 * 2 * Ψ_W z * hFm_eq
    · simp only [Q_ext, pref₁, sdet, K₁, Fin.reduceFinMk, Fin.sum_univ_four, leviCivita4,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hr0, hr1, hr2, hr3,
        hp0W, hp1W, hp2W, hp3W, hW_eq, hs21, hs31, hs32]
      norm_num
      field_simp [hρ_ne, hΩ_ne]
      linear_combination
        -Real.sqrt (-(h z).det) * z 3 * 2 * Ψ_W z * hFm_eq
  have hQ01 : Q_ext 0 1 =
      Real.sqrt (-(h 0).det) * (1 / 2 : ℝ) * ((h 0)⁻¹ 2 2 + (h 0)⁻¹ 3 3) := by
    have hΨ_eq_Ω : Ψ_W 0 = Ω_W 0 :=
      (hW_ax 0 h0_B rfl rfl).1.trans (hW_ax 0 h0_B rfl rfl).2.symm
    have hΩ0_ne : Ω_W 0 ≠ 0 := ne_of_gt hΩW_0_pos
    change sdet 0 / (2 * Ω_W 0) * ((((0 : Vec4) 2) ^ 2 + ((0 : Vec4) 3) ^ 2) * Ω_mix 0 * p1_ΩW 0 +
      2 * Ψ_W 0 * Ω_quad 0) = _
    dsimp [sdet]
    rw [hΨ_eq_Ω, hΩq_0]
    field_simp [hΩ0_ne]
    ring
  exact ⟨δ₁, Q_ext, hδ₁_pos, hδ₁_le, hQ_cd, hW_pos_B₁, hQ_eq, hQ01⟩

/-! ### 2. Vacuum closedness of `weylConjugateOneForm4` off the symmetry axis (`W[T, Z] > 0`) -/

/-- Open coordinate box `{z : Vec4 | ∀ μ, |z μ| < δ}` around `0 ∈ Vec4`. -/
def openBox4 (δ : ℝ) : Set Vec4 :=
  {z : Vec4 | ∀ μ : Fin 4, |z μ| < δ}

private lemma isOpen_openBox4 (δ : ℝ) : IsOpen (openBox4 δ) := by
  have heq : openBox4 δ = ⋂ μ : Fin 4, {z : Vec4 | |z μ| < δ} := by
    ext z; simp [openBox4]
  rw [heq]
  exact isOpen_iInter_of_finite fun μ =>
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply μ))

private lemma zero_mem_openBox4 {δ : ℝ} (hδ : 0 < δ) : (0 : Vec4) ∈ openBox4 δ := by
  intro μ; simpa using hδ

/-- Helper: partial derivative of `z ↦ Real.sqrt (f z)` at `z₀` where `0 < f z₀`. -/
private lemma pderiv4_sqrt {f : Vec4 → ℝ} {z₀ : Vec4}
    (hf : DifferentiableAt ℝ f z₀) (hpos : 0 < f z₀) (μ : Fin 4) :
    pderiv4 μ (fun z => Real.sqrt (f z)) z₀ =
      pderiv4 μ f z₀ / (2 * Real.sqrt (f z₀)) := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.sqrt (ne_of_gt hpos)).fderiv]
  simp [div_eq_inv_mul, mul_comm]

/-- `4 × 4` Jacobi trace derivative of `det(M z)` on `Vec4`:
`pderiv4 μ (fun z => (M z).det) z₀ = (M z₀).det * ∑ p, ∑ q, (M z₀)⁻¹ q p * pderiv4 μ (M · p q) z₀`. -/
private lemma pderiv4_matrix_det4_eq_trace {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {z₀ : Vec4}
    (hdet : (M z₀).det ≠ 0)
    (hM : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => M z p q) z₀) (μ : Fin 4) :
    pderiv4 μ (fun z => (M z).det) z₀ =
      (M z₀).det * ∑ p : Fin 4, ∑ q : Fin 4,
        (M z₀)⁻¹ q p * pderiv4 μ (fun z => M z p q) z₀ := by
  have hfn : (fun z => (M z).det) = fun z =>
      M z 0 0 * (M z 1 1 * M z 2 2 * M z 3 3 + M z 1 2 * M z 2 3 * M z 3 1 +
                 M z 1 3 * M z 2 1 * M z 3 2 - M z 1 3 * M z 2 2 * M z 3 1 -
                 M z 1 1 * M z 2 3 * M z 3 2 - M z 1 2 * M z 2 1 * M z 3 3) -
      M z 0 1 * (M z 1 0 * M z 2 2 * M z 3 3 + M z 1 2 * M z 2 3 * M z 3 0 +
                 M z 1 3 * M z 2 0 * M z 3 2 - M z 1 3 * M z 2 2 * M z 3 0 -
                 M z 1 0 * M z 2 3 * M z 3 2 - M z 1 2 * M z 2 0 * M z 3 3) +
      M z 0 2 * (M z 1 0 * M z 2 1 * M z 3 3 + M z 1 1 * M z 2 3 * M z 3 0 +
                 M z 1 3 * M z 2 0 * M z 3 1 - M z 1 3 * M z 2 1 * M z 3 0 -
                 M z 1 0 * M z 2 3 * M z 3 1 - M z 1 1 * M z 2 0 * M z 3 3) -
      M z 0 3 * (M z 1 0 * M z 2 1 * M z 3 2 + M z 1 1 * M z 2 2 * M z 3 0 +
                 M z 1 2 * M z 2 0 * M z 3 1 - M z 1 2 * M z 2 1 * M z 3 0 -
                 M z 1 0 * M z 2 2 * M z 3 1 - M z 1 1 * M z 2 0 * M z 3 2) := by
    ext z; exact det_fin4_expand (M z)
  have hinv_adj : ∀ q p : Fin 4,
      (M z₀).det * (M z₀)⁻¹ q p = (M z₀).adjugate q p := by
    intro q p
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  have hrhs :
      (M z₀).det * (∑ p : Fin 4, ∑ q : Fin 4,
        (M z₀)⁻¹ q p * pderiv4 μ (fun z => M z p q) z₀) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        ((M z₀).updateRow p (Pi.single q 1)).det * pderiv4 μ (fun z => M z p q) z₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, hinv_adj q p, Matrix.adjugate_apply]
  rw [hrhs, hfn]
  have hd3 : ∀ a1 b1 a2 b2 a3 b3 : Fin 4,
      DifferentiableAt ℝ (fun z => M z a1 b1 * M z a2 b2 * M z a3 b3) z₀ ∧
      pderiv4 μ (fun z => M z a1 b1 * M z a2 b2 * M z a3 b3) z₀ =
        pderiv4 μ (fun z => M z a1 b1) z₀ * M z₀ a2 b2 * M z₀ a3 b3 +
        M z₀ a1 b1 * pderiv4 μ (fun z => M z a2 b2) z₀ * M z₀ a3 b3 +
        M z₀ a1 b1 * M z₀ a2 b2 * pderiv4 μ (fun z => M z a3 b3) z₀ := by
    intro a1 b1 a2 b2 a3 b3
    refine ⟨((hM a1 b1).fun_mul (hM a2 b2)).fun_mul (hM a3 b3), ?_⟩
    rw [pderiv4_mul ((hM a1 b1).fun_mul (hM a2 b2)) (hM a3 b3) μ,
        pderiv4_mul (hM a1 b1) (hM a2 b2) μ]
    ring
  have hcof : ∀ (f1 f2 f3 f4 f5 f6 : Vec4 → ℝ),
      DifferentiableAt ℝ f1 z₀ → DifferentiableAt ℝ f2 z₀ → DifferentiableAt ℝ f3 z₀ →
      DifferentiableAt ℝ f4 z₀ → DifferentiableAt ℝ f5 z₀ → DifferentiableAt ℝ f6 z₀ →
      DifferentiableAt ℝ (fun z => f1 z + f2 z + f3 z - f4 z - f5 z - f6 z) z₀ ∧
      pderiv4 μ (fun z => f1 z + f2 z + f3 z - f4 z - f5 z - f6 z) z₀ =
        pderiv4 μ f1 z₀ + pderiv4 μ f2 z₀ + pderiv4 μ f3 z₀ -
        pderiv4 μ f4 z₀ - pderiv4 μ f5 z₀ - pderiv4 μ f6 z₀ := by
    intro f1 f2 f3 f4 f5 f6 d1 d2 d3 d4 d5 d6
    have da12 := d1.fun_add d2
    have da123 := da12.fun_add d3
    have ds4 := da123.fun_sub d4
    have ds5 := ds4.fun_sub d5
    refine ⟨ds5.fun_sub d6, ?_⟩
    rw [pderiv4_sub ds5 d6 μ, pderiv4_sub ds4 d5 μ, pderiv4_sub da123 d4 μ,
        pderiv4_add da12 d3 μ, pderiv4_add d1 d2 μ]
  have c0 := hcof _ _ _ _ _ _
    (hd3 1 1 2 2 3 3).1 (hd3 1 2 2 3 3 1).1 (hd3 1 3 2 1 3 2).1
    (hd3 1 3 2 2 3 1).1 (hd3 1 1 2 3 3 2).1 (hd3 1 2 2 1 3 3).1
  have c1 := hcof _ _ _ _ _ _
    (hd3 1 0 2 2 3 3).1 (hd3 1 2 2 3 3 0).1 (hd3 1 3 2 0 3 2).1
    (hd3 1 3 2 2 3 0).1 (hd3 1 0 2 3 3 2).1 (hd3 1 2 2 0 3 3).1
  have c2 := hcof _ _ _ _ _ _
    (hd3 1 0 2 1 3 3).1 (hd3 1 1 2 3 3 0).1 (hd3 1 3 2 0 3 1).1
    (hd3 1 3 2 1 3 0).1 (hd3 1 0 2 3 3 1).1 (hd3 1 1 2 0 3 3).1
  have c3 := hcof _ _ _ _ _ _
    (hd3 1 0 2 1 3 2).1 (hd3 1 1 2 2 3 0).1 (hd3 1 2 2 0 3 1).1
    (hd3 1 2 2 1 3 0).1 (hd3 1 0 2 2 3 1).1 (hd3 1 1 2 0 3 2).1
  have dm0 := (hM 0 0).fun_mul c0.1
  have dm1 := (hM 0 1).fun_mul c1.1
  have dm2 := (hM 0 2).fun_mul c2.1
  have dm3 := (hM 0 3).fun_mul c3.1
  rw [pderiv4_sub ((dm0.fun_sub dm1).fun_add dm2) dm3 μ,
      pderiv4_add (dm0.fun_sub dm1) dm2 μ,
      pderiv4_sub dm0 dm1 μ,
      pderiv4_mul (hM 0 0) c0.1 μ, pderiv4_mul (hM 0 1) c1.1 μ,
      pderiv4_mul (hM 0 2) c2.1 μ, pderiv4_mul (hM 0 3) c3.1 μ,
      c0.2, c1.2, c2.2, c3.2]
  simp only [(hd3 _ _ _ _ _ _).2, Fin.sum_univ_four, det_fin4_expand, Matrix.updateRow_apply,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- If `F : Vec4 → ℝ` depends only on coordinates `(1, 2)` on `openBox4 δ`, its partial derivatives
along coordinates `0` and `3` vanish, and `pderiv4 1 F`, `pderiv4 2 F` also depend only on `(1, 2)`
when `F` is differentiable on `openBox4 δ`. -/
private lemma pderiv4_03_zero_of_indep12 {δ : ℝ} {F : Vec4 → ℝ}
    (hind : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → F z₁ = F z₂)
    {z : Vec4} (hz : z ∈ openBox4 δ) (hF : DifferentiableAt ℝ F z) :
    pderiv4 0 F z = 0 ∧ pderiv4 3 F z = 0 := by
  have haux : ∀ (μ : Fin 4), μ ≠ 1 → μ ≠ 2 → pderiv4 μ F z = 0 := by
    intro μ hμ1 hμ2
    apply pderiv4_eq_of_hasDerivAt hF
    have hcont : Continuous (fun t : ℝ => z + t • basisVec4 μ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre : (fun t : ℝ => z + t • basisVec4 μ) ⁻¹' openBox4 δ ∈ nhds (0 : ℝ) := by
      refine hcont.continuousAt.preimage_mem_nhds ((isOpen_openBox4 δ).mem_nhds ?_)
      simpa using hz
    have hev : (fun t : ℝ => F (z + t • basisVec4 μ)) =ᶠ[nhds 0] fun _ : ℝ => F z := by
      filter_upwards [hpre] with t ht
      exact hind _ ht z hz
        (by simp [basisVec4_apply, Ne.symm hμ1])
        (by simp [basisVec4_apply, Ne.symm hμ2])
    exact (hasDerivAt_const (0 : ℝ) (F z)).congr_of_eventuallyEq hev
  exact ⟨haux 0 (by decide) (by decide), haux 3 (by decide) (by decide)⟩

private lemma pderiv4_indep12_of_indep12 {δ : ℝ} {F : Vec4 → ℝ}
    (hind : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → F z₁ = F z₂)
    (hdiff : ∀ z ∈ openBox4 δ, DifferentiableAt ℝ F z) (A : Fin 4)
    {z₁ z₂ : Vec4} (hz₁ : z₁ ∈ openBox4 δ) (hz₂ : z₂ ∈ openBox4 δ)
    (h1 : z₁ 1 = z₂ 1) (h2 : z₁ 2 = z₂ 2) :
    pderiv4 A F z₁ = pderiv4 A F z₂ := by
  have hcont₁ : Continuous (fun t : ℝ => z₁ + t • basisVec4 A) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont₂ : Continuous (fun t : ℝ => z₂ + t • basisVec4 A) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre₁ : (fun t : ℝ => z₁ + t • basisVec4 A) ⁻¹' openBox4 δ ∈ nhds (0 : ℝ) :=
    hcont₁.continuousAt.preimage_mem_nhds ((isOpen_openBox4 δ).mem_nhds (by simpa using hz₁))
  have hpre₂ : (fun t : ℝ => z₂ + t • basisVec4 A) ⁻¹' openBox4 δ ∈ nhds (0 : ℝ) :=
    hcont₂.continuousAt.preimage_mem_nhds ((isOpen_openBox4 δ).mem_nhds (by simpa using hz₂))
  have hev : (fun t : ℝ => F (z₁ + t • basisVec4 A)) =ᶠ[nhds 0]
      fun t : ℝ => F (z₂ + t • basisVec4 A) := by
    filter_upwards [hpre₁, hpre₂] with t ht₁ ht₂
    exact hind _ ht₁ _ ht₂ (by simp [h1]) (by simp [h2])
  have hd₁ : HasDerivAt (fun t : ℝ => F (z₁ + t • basisVec4 A)) (pderiv4 A F z₁) 0 := by
    have hat : HasFDerivAt F (fderiv ℝ F z₁) (z₁ + (0 : ℝ) • basisVec4 A) := by
      simp only [zero_smul, add_zero]; exact (hdiff z₁ hz₁).hasFDerivAt
    exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z₁ A 0)
  have hd₂ : HasDerivAt (fun t : ℝ => F (z₂ + t • basisVec4 A)) (pderiv4 A F z₂) 0 := by
    have hat : HasFDerivAt F (fderiv ℝ F z₂) (z₂ + (0 : ℝ) • basisVec4 A) := by
      simp only [zero_smul, add_zero]; exact (hdiff z₂ hz₂).hasFDerivAt
    exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z₂ A 0)
  exact (hd₁.congr_of_eventuallyEq hev.symm).unique hd₂
/-- `2 × 2` block-diagonal vacuum closedness of `weylConjugateOneForm4`:
if `h` is a smooth Lorentzian metric on `openBox4 δ` (`δ > 0`) depending only on `(z 1, z 2)`,
block-diagonal between `{0, 3}` and `{1, 2}`, with `0 < W[∂_0, ∂_3](0)` and
`ricci4 h 0 0 0 = ricci4 h 0 0 3 = ricci4 h 0 3 3 = 0`, then
`pderiv4 c (weylConjugateOneForm4 h ∂_0 ∂_3 · d) 0 = pderiv4 d (weylConjugateOneForm4 h ∂_0 ∂_3 · c) 0`
for all `c, d : Fin 4`. -/
private lemma blockDiag2x2_weyl_closed_of_ricci_zero4
    {δ : ℝ} (hδ : 0 < δ) {h : Sym2Field4}
    (hh : IsSmoothLorentzianMetric4 h (openBox4 δ))
    (hh_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂)
    (hh_blk : ∀ z ∈ openBox4 δ, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0)
    (hW0_pos : 0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h 0)
    (hR00 : ricci4 h 0 0 0 = 0) (hR03 : ricci4 h 0 0 3 = 0) (hR33 : ricci4 h 0 3 3 = 0) :
    ∀ c d : Fin 4,
      pderiv4 c (fun z =>
        weylConjugateOneForm4 h (fun _ => basisVec4 0) (fun _ => basisVec4 3) z d) 0 =
      pderiv4 d (fun z =>
        weylConjugateOneForm4 h (fun _ => basisVec4 0) (fun _ => basisVec4 3) z c) 0 := by
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4 δ
  have h0_B : (0 : Vec4) ∈ B := zero_mem_openBox4 hδ
  let e₀ : VecField4 := fun _ => basisVec4 0
  let e₃ : VecField4 := fun _ => basisVec4 3
  let W : Vec4 → ℝ := orbitAreaInvariant4 e₀ e₃ h
  let β_h : Vec4 → Vec4 := weylConjugateOneForm4 h e₀ e₃
  have hh_sym : ∀ z ∈ B, ∀ a b : Fin 4, h z a b = h z b a := fun z hz a b => by
    have := congr_fun (congr_fun (hh.lorentzian z hz).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hh_det_ne : ∀ z ∈ B, (h z).det ≠ 0 :=
    fun z hz => ne_of_lt (hh.lorentzian z hz).det_neg
  have hh_diff : ∀ z ∈ B, ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => h y a b) z :=
    fun z hz a b =>
      (((hh.smooth a b).contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hp03_h : ∀ z ∈ B, ∀ a b : Fin 4,
      pderiv4 0 (fun y => h y a b) z = 0 ∧ pderiv4 3 (fun y => h y a b) z = 0 :=
    fun z hz a b =>
      pderiv4_03_zero_of_indep12
        (fun z₁ hz₁ z₂ hz₂ h1 h2 => by rw [hh_indep z₁ hz₁ z₂ hz₂ h1 h2])
        hz (hh_diff z hz a b)
  -- 1. Symmetry and block-diagonality of `(h z)⁻¹` on `B`:
  have hinv_sym : ∀ z ∈ B, ∀ a b : Fin 4, (h z)⁻¹ a b = (h z)⁻¹ b a := by
    intro z hz a b
    have hgu : IsUnit (h z).det := isUnit_iff_ne_zero.mpr (hh_det_ne z hz)
    have h1 : h z * ((h z)⁻¹).transpose = 1 := by
      calc h z * ((h z)⁻¹).transpose
          = (h z).transpose * ((h z)⁻¹).transpose := by rw [(hh.lorentzian z hz).symm]
        _ = ((h z)⁻¹ * h z).transpose := (Matrix.transpose_mul _ _).symm
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose := by rw [Matrix.nonsing_inv_mul _ hgu]
        _ = 1 := Matrix.transpose_one
    have htr : ((h z)⁻¹).transpose = (h z)⁻¹ := (Matrix.inv_eq_right_inv h1).symm
    have := congr_fun (congr_fun htr b) a
    simpa [Matrix.transpose_apply] using this
  have hinv_blk : ∀ z ∈ B,
      (h z)⁻¹ 0 1 = 0 ∧ (h z)⁻¹ 0 2 = 0 ∧ (h z)⁻¹ 3 1 = 0 ∧ (h z)⁻¹ 3 2 = 0 ∧
      (h z)⁻¹ 1 0 = 0 ∧ (h z)⁻¹ 2 0 = 0 ∧ (h z)⁻¹ 1 3 = 0 ∧ (h z)⁻¹ 2 3 = 0 := by
    intro z hz
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1,  0,  0, 0;
         0, -1,  0, 0;
         0,  0, -1, 0;
         0,  0,  0, 1]
    have hP_sq : P * P = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_four]
    obtain ⟨hb01, hb02, hb31, hb32⟩ := hh_blk z hz
    have hb10 : h z 1 0 = 0 := by rw [hh_sym z hz 1 0, hb01]
    have hb20 : h z 2 0 = 0 := by rw [hh_sym z hz 2 0, hb02]
    have hb13 : h z 1 3 = 0 := by rw [hh_sym z hz 1 3, hb31]
    have hb23 : h z 2 3 = 0 := by rw [hh_sym z hz 2 3, hb32]
    have hPhP : P * h z * P = h z := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
          hb01, hb02, hb31, hb32, hb10, hb20, hb13, hb23]
    have hgu : IsUnit (h z).det := isUnit_iff_ne_zero.mpr (hh_det_ne z hz)
    have hright : h z * (P * (h z)⁻¹ * P) = 1 := by
      calc h z * (P * (h z)⁻¹ * P)
          = (P * h z * P) * (P * (h z)⁻¹ * P) := by nth_rw 1 [← hPhP]
        _ = P * h z * (P * P) * (h z)⁻¹ * P := by simp only [Matrix.mul_assoc]
        _ = P * (h z * (h z)⁻¹) * P := by
              rw [hP_sq, Matrix.mul_one, Matrix.mul_assoc P (h z) (h z)⁻¹]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hgu, Matrix.mul_one, hP_sq]
    have hinvP : (h z)⁻¹ = P * (h z)⁻¹ * P := Matrix.inv_eq_right_inv hright
    have hev : ∀ a b : Fin 4, P a a * (h z)⁻¹ a b * P b b = (h z)⁻¹ a b := by
      intro a b
      have h1 := congr_fun (congr_fun hinvP.symm a) b
      fin_cases a <;> fin_cases b <;>
        (simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h1 ⊢;
         try linarith)
    have h01 : (h z)⁻¹ 0 1 = 0 := by have := hev 0 1; simp [P] at this; linarith
    have h02 : (h z)⁻¹ 0 2 = 0 := by have := hev 0 2; simp [P] at this; linarith
    have h31 : (h z)⁻¹ 3 1 = 0 := by have := hev 3 1; simp [P] at this; linarith
    have h32 : (h z)⁻¹ 3 2 = 0 := by have := hev 3 2; simp [P] at this; linarith
    exact ⟨h01, h02, h31, h32,
      by rw [hinv_sym z hz 1 0, h01], by rw [hinv_sym z hz 2 0, h02],
      by rw [hinv_sym z hz 1 3, h31], by rw [hinv_sym z hz 2 3, h32]⟩
  -- 2. `{0, 3}` inverse formulas & `W` formula on `B`:
  have hW_eq : ∀ z : Vec4, W z = (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := by
    intro z
    unfold W orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
    simp [basisVec4_apply]
  have hW_inv03 : ∀ z ∈ B,
      W z * (h z)⁻¹ 0 0 = -h z 3 3 ∧
      W z * (h z)⁻¹ 0 3 = h z 0 3 ∧
      W z * (h z)⁻¹ 3 3 = -h z 0 0 := by
    intro z hz
    have hgu : IsUnit (h z).det := isUnit_iff_ne_zero.mpr (hh_det_ne z hz)
    have hmul := Matrix.mul_nonsing_inv (h z) hgu
    obtain ⟨_, _, _, _, hi10, hi20, hi13, hi23⟩ := hinv_blk z hz
    obtain ⟨hb01, hb02, hb31, hb32⟩ := hh_blk z hz
    have hs30 : h z 3 0 = h z 0 3 := hh_sym z hz 3 0
    have his30 : (h z)⁻¹ 3 0 = (h z)⁻¹ 0 3 := hinv_sym z hz 3 0
    have e00 := congr_fun (congr_fun hmul 0) 0
    have e30 := congr_fun (congr_fun hmul 3) 0
    have e03 := congr_fun (congr_fun hmul 0) 3
    have e33 := congr_fun (congr_fun hmul 3) 3
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, hb01, hb02, hb31, hb32, hi10, hi20, hi13, hi23, hs30, his30] at e00 e30 e03 e33
    rw [hW_eq z]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -h z 3 3 * e00 + h z 0 3 * e30
    · linear_combination -h z 3 3 * e03 + h z 0 3 * e33
    · linear_combination h z 0 3 * e03 - h z 0 0 * e33
  -- 3. `(1, 2)`-only dependence of `β_h` and `christoffel4 h`, vanishing `0, 3` components/partials:
  have hβ0 : ∀ z : Vec4, β_h z 0 = 0 := fun z => weylConjugateOneForm4_zero_comp h e₃ z
  have hβ3 : ∀ z : Vec4, β_h z 3 = 0 := by
    intro z; unfold β_h weylConjugateOneForm4 e₀ e₃
    suffices h0 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α 3 * basisVec4 0 μ * basisVec4 3 ν *
          (h z)⁻¹ α lam * pderiv4 lam W z) = 0 by rw [h0, mul_zero]
    simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      leviCivita4]
    norm_num
  have hW_indep : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → W z₁ = W z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    rw [hW_eq z₁, hW_eq z₂, hh_indep z₁ hz₁ z₂ hz₂ h1 h2]
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W B := by
    have hfn : W = fun z => (h z 0 3) ^ 2 - h z 0 0 * h z 3 3 := funext hW_eq
    rw [hfn]
    exact ((hh.smooth 0 3).pow 2).sub ((hh.smooth 0 0).mul (hh.smooth 3 3))
  have hW_diff : ∀ z ∈ B, DifferentiableAt ℝ W z := fun z hz =>
    ((hW_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hβ_indep : ∀ c : Fin 4, ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → β_h z₁ c = β_h z₂ c := by
    intro c z₁ hz₁ z₂ hz₂ h1 h2
    have hhz : h z₁ = h z₂ := hh_indep z₁ hz₁ z₂ hz₂ h1 h2
    have hpW : ∀ lam : Fin 4, pderiv4 lam W z₁ = pderiv4 lam W z₂ :=
      fun lam => pderiv4_indep12_of_indep12 hW_indep hW_diff lam hz₁ hz₂ h1 h2
    unfold β_h weylConjugateOneForm4 e₀ e₃
    change -(Real.sqrt (-(h z₁).det) / (2 * W z₁)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α c * basisVec4 0 μ * basisVec4 3 ν *
            (h z₁)⁻¹ α lam * pderiv4 lam W z₁) =
      -(Real.sqrt (-(h z₂).det) / (2 * W z₂)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α c * basisVec4 0 μ * basisVec4 3 ν *
            (h z₂)⁻¹ α lam * pderiv4 lam W z₂)
    rw [hhz, hW_indep z₁ hz₁ z₂ hz₂ h1 h2]
    simp_rw [hpW]
  -- Open neighborhood `U_W ⊆ B` of `0` where `0 < W z`:
  let U_W : Set Vec4 := {z ∈ B | 0 < W z}
  have hUW_open : IsOpen U_W :=
    hW_cd.continuousOn.isOpen_inter_preimage hB_open isOpen_Ioi
  have h0_UW : (0 : Vec4) ∈ U_W := ⟨h0_B, hW0_pos⟩
  have hβ_cd_UW : ∀ c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β_h z c) U_W := by
    intro c
    unfold β_h weylConjugateOneForm4 e₀ e₃
    refine (((contDiffOn_sqrt_neg_det4 hh).mono Set.inter_subset_left).div
      (contDiffOn_const.mul (hW_cd.mono Set.inter_subset_left))
      (fun z hz => by
        have hpos : 0 < W z := hz.2
        exact ne_of_gt (by linarith))).neg.mul ?_
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
        (((contDiffOn_const.mul contDiffOn_const).mul contDiffOn_const).mul
          ((contDiffOn_inv_metric_entry4 hh α lam).mono Set.inter_subset_left)).mul
          ((contDiffOn_pderiv4_top lam hB_open hW_cd).mono Set.inter_subset_left)
  have hβ_diff0 : ∀ c : Fin 4, DifferentiableAt ℝ (fun z => β_h z c) 0 := fun c =>
    (((hβ_cd_UW c).contDiffAt (hUW_open.mem_nhds h0_UW)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hp03_β : ∀ c : Fin 4,
      pderiv4 0 (fun z => β_h z c) 0 = 0 ∧ pderiv4 3 (fun z => β_h z c) 0 = 0 :=
    fun c => pderiv4_03_zero_of_indep12 (hβ_indep c) h0_B (hβ_diff0 c)
  have hp_β0 : ∀ c : Fin 4, pderiv4 c (fun z => β_h z 0) 0 = 0 := by
    intro c; simp_rw [hβ0]; exact pderiv4_const _ _ _
  have hp_β3 : ∀ c : Fin 4, pderiv4 c (fun z => β_h z 3) 0 = 0 := by
    intro c; simp_rw [hβ3]; exact pderiv4_const _ _ _
  -- 4. Factor `β_h z 2 = S z * V_orb 1 z` and `β_h z 1 = -S z * V_orb 2 z` on `U_W`:
  let S : Vec4 → ℝ := fun z => Real.sqrt (-(h z).det)
  let V_orb : Fin 4 → Vec4 → ℝ := fun A z =>
    (h z)⁻¹ 0 0 * christoffel4 h z A 0 0 +
    2 * (h z)⁻¹ 0 3 * christoffel4 h z A 0 3 +
    (h z)⁻¹ 3 3 * christoffel4 h z A 3 3
  have hp_W : ∀ z ∈ B, ∀ m : Fin 4,
      pderiv4 m W z =
        2 * h z 0 3 * pderiv4 m (fun y => h y 0 3) z -
        (pderiv4 m (fun y => h y 0 0) z * h z 3 3 +
         h z 0 0 * pderiv4 m (fun y => h y 3 3) z) := by
    intro z hz m
    have hfn : W = fun y => (h y 0 3) ^ 2 - h y 0 0 * h y 3 3 := funext hW_eq
    rw [hfn,
        pderiv4_sub ((hh_diff z hz 0 3).fun_pow 2)
          ((hh_diff z hz 0 0).fun_mul (hh_diff z hz 3 3)) m,
        pderiv4_pow (hh_diff z hz 0 3) 2 m,
        pderiv4_mul (hh_diff z hz 0 0) (hh_diff z hz 3 3) m]
    norm_num
  have hβ2_eq : ∀ z ∈ U_W, β_h z 2 = S z * V_orb 1 z := by
    intro z ⟨hz_B, hWz_pos⟩
    have hWz_ne : W z ≠ 0 := ne_of_gt hWz_pos
    obtain ⟨_, _, _, _, hi10, hi20, hi13, hi23⟩ := hinv_blk z hz_B
    obtain ⟨hWi00, hWi03, hWi33⟩ := hW_inv03 z hz_B
    have hi00_eq : (h z)⁻¹ 0 0 = -h z 3 3 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi00
    have hi03_eq : (h z)⁻¹ 0 3 = h z 0 3 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi03
    have hi33_eq : (h z)⁻¹ 3 3 = -h z 0 0 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi33
    have hp1W := hp_W z hz_B 1
    have hp2W := hp_W z hz_B 2
    change -(Real.sqrt (-(h z).det) / (2 * W z)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α 2 * basisVec4 0 μ * basisVec4 3 ν *
            (h z)⁻¹ α lam * pderiv4 lam W z) =
      S z * V_orb 1 z
    unfold S V_orb christoffel4
    simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      leviCivita4, hi10, hi20, hi13, hi23,
      (hp03_h z hz_B 0 1).1, (hp03_h z hz_B 0 2).1,
      (hp03_h z hz_B 3 1).1, (hp03_h z hz_B 3 2).1,
      (hp03_h z hz_B 0 1).2, (hp03_h z hz_B 0 2).2,
      (hp03_h z hz_B 3 1).2, (hp03_h z hz_B 3 2).2]
    norm_num
    rw [hp1W, hp2W, hi00_eq, hi03_eq, hi33_eq]
    field_simp [hWz_ne]
    ring
  have hβ1_eq : ∀ z ∈ U_W, β_h z 1 = -S z * V_orb 2 z := by
    intro z ⟨hz_B, hWz_pos⟩
    have hWz_ne : W z ≠ 0 := ne_of_gt hWz_pos
    obtain ⟨_, _, _, _, hi10, hi20, hi13, hi23⟩ := hinv_blk z hz_B
    obtain ⟨hWi00, hWi03, hWi33⟩ := hW_inv03 z hz_B
    have hi00_eq : (h z)⁻¹ 0 0 = -h z 3 3 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi00
    have hi03_eq : (h z)⁻¹ 0 3 = h z 0 3 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi03
    have hi33_eq : (h z)⁻¹ 3 3 = -h z 0 0 / W z := by
      rw [eq_div_iff hWz_ne, mul_comm]; exact hWi33
    have hp1W := hp_W z hz_B 1
    have hp2W := hp_W z hz_B 2
    change -(Real.sqrt (-(h z).det) / (2 * W z)) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α 1 * basisVec4 0 μ * basisVec4 3 ν *
            (h z)⁻¹ α lam * pderiv4 lam W z) =
      -S z * V_orb 2 z
    unfold S V_orb christoffel4
    simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      leviCivita4, hi10, hi20, hi13, hi23,
      (hp03_h z hz_B 0 1).1, (hp03_h z hz_B 0 2).1,
      (hp03_h z hz_B 3 1).1, (hp03_h z hz_B 3 2).1,
      (hp03_h z hz_B 0 1).2, (hp03_h z hz_B 0 2).2,
      (hp03_h z hz_B 3 1).2, (hp03_h z hz_B 3 2).2]
    norm_num
    rw [hp1W, hp2W, hi00_eq, hi03_eq, hi33_eq]
    field_simp [hWz_ne]
    ring
  -- 5. Differentiate `β_h · 2` and `β_h · 1` at `0` and match with `R_{00}, R_{03}, R_{33}`:
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S B := contDiffOn_sqrt_neg_det4 hh
  have hS_d0 : DifferentiableAt ℝ S 0 :=
    ((hS_cd.contDiffAt (hB_open.mem_nhds h0_B)).of_le (by simp)).differentiableAt one_ne_zero
  have hchris_cd : ∀ a b c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 h z a b c) B :=
    fun a b c => contDiffOn_christoffel4 hB_open hh.smooth hh_det_ne a b c
  have hchris_d0 : ∀ a b c : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 h z a b c) 0 :=
    fun a b c =>
      (((hchris_cd a b c).contDiffAt (hB_open.mem_nhds h0_B)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hinv_d0 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => (h z)⁻¹ a b) 0 := fun a b =>
    (((contDiffOn_inv_metric_entry4 hh a b).contDiffAt (hB_open.mem_nhds h0_B)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hV_d0 : ∀ A : Fin 4, DifferentiableAt ℝ (V_orb A) 0 := fun A =>
    (((hinv_d0 0 0).fun_mul (hchris_d0 A 0 0)).fun_add
      (((differentiableAt_const 2).fun_mul (hinv_d0 0 3)).fun_mul (hchris_d0 A 0 3))).fun_add
      ((hinv_d0 3 3).fun_mul (hchris_d0 A 3 3))
  have hpS_trace : ∀ A : Fin 4,
      pderiv4 A S 0 = S 0 * ∑ σ : Fin 4, christoffel4 h 0 σ σ A := by
    intro A
    have hndet_pos : 0 < -(h 0).det := neg_pos.mpr (hh.lorentzian 0 h0_B).det_neg
    have hS0_pos : 0 < S 0 := Real.sqrt_pos.mpr hndet_pos
    have hS0_ne : S 0 ≠ 0 := ne_of_gt hS0_pos
    have hS0_sq : (S 0) ^ 2 = -(h 0).det := Real.sq_sqrt (le_of_lt hndet_pos)
    have hdet_d0 : DifferentiableAt ℝ (fun z => (h z).det) 0 :=
      ((contDiffAt_matrix_det4 (n := 1) fun a b =>
        ((hh.smooth a b).contDiffAt (hB_open.mem_nhds h0_B)).of_le (by simp)).differentiableAt
          one_ne_zero)
    have hndet_d0 : DifferentiableAt ℝ (fun z => -(h z).det) 0 := hdet_d0.fun_neg
    dsimp only [S]
    rw [pderiv4_sqrt hndet_d0 hndet_pos A, pderiv4_neg (f := fun z => (h z).det) (x := 0) A,
        pderiv4_matrix_det4_eq_trace (hh_det_ne 0 h0_B) (hh_diff 0 h0_B) A]
    have htr_chris :
        (∑ σ : Fin 4, christoffel4 h 0 σ σ A) =
        (1 / 2 : ℝ) * ∑ p : Fin 4, ∑ q : Fin 4,
          (h 0)⁻¹ q p * pderiv4 A (fun y => h y p q) 0 := by
      have hp_sym0 : ∀ m a b : Fin 4,
          pderiv4 m (fun y => h y b a) 0 = pderiv4 m (fun y => h y a b) 0 := by
        intro m a b
        refine pderiv4_eq_of_eventuallyEq ?_ m
        filter_upwards [hB_open.mem_nhds h0_B] with z hz using hh_sym z hz b a
      have hexp :
          (∑ σ : Fin 4, christoffel4 h 0 σ σ A) =
          (1 / 2 : ℝ) *
            ((∑ σ : Fin 4, ∑ lam : Fin 4, (h 0)⁻¹ σ lam * pderiv4 σ (fun y => h y A lam) 0) +
             (∑ σ : Fin 4, ∑ lam : Fin 4, (h 0)⁻¹ σ lam * pderiv4 A (fun y => h y σ lam) 0) -
             (∑ σ : Fin 4, ∑ lam : Fin 4, (h 0)⁻¹ σ lam * pderiv4 lam (fun y => h y σ A) 0)) := by
        unfold christoffel4
        simp only [Fin.sum_univ_four]
        ring
      have hcancel :
          (∑ σ : Fin 4, ∑ lam : Fin 4, (h 0)⁻¹ σ lam * pderiv4 σ (fun y => h y A lam) 0) =
          (∑ σ : Fin 4, ∑ lam : Fin 4, (h 0)⁻¹ σ lam * pderiv4 lam (fun y => h y σ A) 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact congr_arg₂ (· * ·) (hinv_sym 0 h0_B b a) (hp_sym0 b a A)
      rw [hexp, hcancel, add_sub_cancel_left]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      exact congr_arg₂ (· * ·) (hinv_sym 0 h0_B p q) rfl
    rw [htr_chris, ← neg_mul, ← hS0_sq, Real.sqrt_sq (le_of_lt hS0_pos)]
    field_simp [hS0_ne]
  have hchris_indep : ∀ a b c : Fin 4, ∀ z₁ ∈ B, ∀ z₂ ∈ B,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → christoffel4 h z₁ a b c = christoffel4 h z₂ a b c := by
    intro a b c z₁ hz₁ z₂ hz₂ h1 h2
    have hhz : h z₁ = h z₂ := hh_indep z₁ hz₁ z₂ hz₂ h1 h2
    have hpd : ∀ m p q : Fin 4,
        pderiv4 m (fun y => h y p q) z₁ = pderiv4 m (fun y => h y p q) z₂ :=
      fun m p q => pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => by rw [hh_indep w₁ hw₁ w₂ hw₂ e1 e2])
        (fun w hw => hh_diff w hw p q) m hz₁ hz₂ h1 h2
    unfold christoffel4
    rw [hhz]; simp_rw [hpd]
  have hp03_chris : ∀ a b c : Fin 4,
      pderiv4 0 (fun z => christoffel4 h z a b c) 0 = 0 ∧
      pderiv4 3 (fun z => christoffel4 h z a b c) 0 = 0 :=
    fun a b c => pderiv4_03_zero_of_indep12 (hchris_indep a b c) h0_B (hchris_d0 a b c)
  have hp_chris_03_sym : ∀ A : Fin 4,
      pderiv4 A (fun z => christoffel4 h z A 3 0) 0 =
        pderiv4 A (fun z => christoffel4 h z A 0 3) 0 := by
    intro A
    refine pderiv4_eq_of_eventuallyEq ?_ A
    filter_upwards [hB_open.mem_nhds h0_B] with z hz
    exact christoffel4_symm_on hB_open (fun w hw => (hh.lorentzian w hw).symm) hz A 3 0
  have hchris_03_zero : ∀ c a b : Fin 4,
      (c = 0 ∨ c = 3) → (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → christoffel4 h 0 c a b = 0 := by
    intro c a b hc ha hb
    obtain ⟨hi01, hi02, hi31, hi32, _, _, _, _⟩ := hinv_blk 0 h0_B
    rcases hc with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      (unfold christoffel4;
       simp [Fin.sum_univ_four, hi01, hi02, hi31, hi32,
         (hp03_h 0 h0_B 0 0).1, (hp03_h 0 h0_B 0 0).2,
         (hp03_h 0 h0_B 0 3).1, (hp03_h 0 h0_B 0 3).2,
         (hp03_h 0 h0_B 3 0).1, (hp03_h 0 h0_B 3 0).2,
         (hp03_h 0 h0_B 3 3).1, (hp03_h 0 h0_B 3 3).2])
  have hric_orb : ∀ a b : Fin 4, (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) →
      ricci4 h 0 a b =
        pderiv4 1 (fun z => christoffel4 h z 1 b a) 0 +
        pderiv4 2 (fun z => christoffel4 h z 2 b a) 0 +
        (∑ σ : Fin 4, christoffel4 h 0 σ σ 1) * christoffel4 h 0 1 b a +
        (∑ σ : Fin 4, christoffel4 h 0 σ σ 2) * christoffel4 h 0 2 b a -
        ∑ σ : Fin 4, ∑ τ : Fin 4, christoffel4 h 0 σ b τ * christoffel4 h 0 τ σ a := by
    intro a b ha hb
    have hpb_zero : ∀ σ : Fin 4, pderiv4 b (fun z => christoffel4 h z σ σ a) 0 = 0 := by
      intro σ
      rcases hb with rfl | rfl
      · exact (hp03_chris σ σ a).1
      · exact (hp03_chris σ σ a).2
    have h0ba : christoffel4 h 0 0 b a = 0 := hchris_03_zero 0 b a (Or.inl rfl) hb ha
    have h3ba : christoffel4 h 0 3 b a = 0 := hchris_03_zero 3 b a (Or.inr rfl) hb ha
    unfold ricci4 riemann4
    simp only [Fin.sum_univ_four, (hp03_chris 0 b a).1, (hp03_chris 3 b a).2,
      hpb_zero 0, hpb_zero 1, hpb_zero 2, hpb_zero 3, h0ba, h3ba]
    ring
  have hcurl12 : pderiv4 1 (fun z => β_h z 2) 0 - pderiv4 2 (fun z => β_h z 1) 0 = 0 := by
    have hev2 : (fun z => β_h z 2) =ᶠ[nhds 0] fun z => S z * V_orb 1 z := by
      filter_upwards [hUW_open.mem_nhds h0_UW] with z hz using hβ2_eq z hz
    have hev1 : (fun z => β_h z 1) =ᶠ[nhds 0] fun z => -(S z * V_orb 2 z) := by
      filter_upwards [hUW_open.mem_nhds h0_UW] with z hz
      rw [hβ1_eq z hz]; ring
    rw [pderiv4_eq_of_eventuallyEq hev2 1, pderiv4_eq_of_eventuallyEq hev1 2,
        pderiv4_neg (x := 0) 2,
        pderiv4_mul hS_d0 (hV_d0 1) 1, pderiv4_mul hS_d0 (hV_d0 2) 2,
        hpS_trace 1, hpS_trace 2]
    have hpV : ∀ A : Fin 4,
        pderiv4 A (V_orb A) 0 =
          pderiv4 A (fun z => (h z)⁻¹ 0 0) 0 * christoffel4 h 0 A 0 0 +
          (h 0)⁻¹ 0 0 * pderiv4 A (fun z => christoffel4 h z A 0 0) 0 +
          2 * pderiv4 A (fun z => (h z)⁻¹ 0 3) 0 * christoffel4 h 0 A 0 3 +
          2 * (h 0)⁻¹ 0 3 * pderiv4 A (fun z => christoffel4 h z A 0 3) 0 +
          pderiv4 A (fun z => (h z)⁻¹ 3 3) 0 * christoffel4 h 0 A 3 3 +
          (h 0)⁻¹ 3 3 * pderiv4 A (fun z => christoffel4 h z A 3 3) 0 := by
      intro A
      dsimp only [V_orb]
      rw [pderiv4_add (((hinv_d0 0 0).fun_mul (hchris_d0 A 0 0)).fun_add
            (((differentiableAt_const 2).fun_mul (hinv_d0 0 3)).fun_mul (hchris_d0 A 0 3)))
            ((hinv_d0 3 3).fun_mul (hchris_d0 A 3 3)) A,
          pderiv4_add ((hinv_d0 0 0).fun_mul (hchris_d0 A 0 0))
            (((differentiableAt_const 2).fun_mul (hinv_d0 0 3)).fun_mul (hchris_d0 A 0 3)) A,
          pderiv4_mul (hinv_d0 0 0) (hchris_d0 A 0 0) A,
          pderiv4_mul ((differentiableAt_const 2).fun_mul (hinv_d0 0 3)) (hchris_d0 A 0 3) A,
          pderiv4_const_mul (hinv_d0 0 3) 2 A,
          pderiv4_mul (hinv_d0 3 3) (hchris_d0 A 3 3) A]
      ring
    rw [hpV 1, hpV 2]
    have htr_zero :
        S 0 * ((h 0)⁻¹ 0 0 * ricci4 h 0 0 0 +
               2 * (h 0)⁻¹ 0 3 * ricci4 h 0 0 3 +
               (h 0)⁻¹ 3 3 * ricci4 h 0 3 3) = 0 := by
      rw [hR00, hR03, hR33]; ring
    rw [← htr_zero,
        hric_orb 0 0 (Or.inl rfl) (Or.inl rfl),
        hric_orb 0 3 (Or.inl rfl) (Or.inr rfl),
        hric_orb 3 3 (Or.inr rfl) (Or.inr rfl),
        hp_chris_03_sym 1, hp_chris_03_sym 2]
    have hquad_eq :
        (pderiv4 1 (fun z => (h z)⁻¹ 0 0) 0 * christoffel4 h 0 1 0 0 +
         2 * pderiv4 1 (fun z => (h z)⁻¹ 0 3) 0 * christoffel4 h 0 1 0 3 +
         pderiv4 1 (fun z => (h z)⁻¹ 3 3) 0 * christoffel4 h 0 1 3 3 +
         pderiv4 2 (fun z => (h z)⁻¹ 0 0) 0 * christoffel4 h 0 2 0 0 +
         2 * pderiv4 2 (fun z => (h z)⁻¹ 0 3) 0 * christoffel4 h 0 2 0 3 +
         pderiv4 2 (fun z => (h z)⁻¹ 3 3) 0 * christoffel4 h 0 2 3 3) =
        -((h 0)⁻¹ 0 0 * (∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 h 0 σ 0 τ * christoffel4 h 0 τ σ 0) +
          2 * (h 0)⁻¹ 0 3 * (∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 h 0 σ 3 τ * christoffel4 h 0 τ σ 0) +
          (h 0)⁻¹ 3 3 * (∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel4 h 0 σ 3 τ * christoffel4 h 0 τ σ 3)) := by
      have hgu0 : IsUnit (h 0).det := isUnit_iff_ne_zero.mpr (hh_det_ne 0 h0_B)
      rw [pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 1 0 0,
          pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 1 0 3,
          pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 1 3 3,
          pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 2 0 0,
          pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 2 0 3,
          pderiv4_matrix_inv_entry4 hgu0 (hh_diff 0 h0_B) 2 3 3]
      obtain ⟨hi01, hi02, hi31, hi32, hi10, hi20, hi13, hi23⟩ := hinv_blk 0 h0_B
      have hp_blk : ∀ (m a b : Fin 4),
          ((a = 0 ∨ a = 3) ∧ (b = 1 ∨ b = 2)) → pderiv4 m (fun y => h y a b) 0 = 0 := by
        intro m a b hab
        have hev : (fun y => h y a b) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
          filter_upwards [hB_open.mem_nhds h0_B] with z hz
          rcases hab with ⟨ rfl | rfl, rfl | rfl ⟩
          · exact (hh_blk z hz).1
          · exact (hh_blk z hz).2.1
          · exact (hh_blk z hz).2.2.1
          · exact (hh_blk z hz).2.2.2
        rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
      have hp_sym : ∀ m a b : Fin 4,
          pderiv4 m (fun y => h y b a) 0 = pderiv4 m (fun y => h y a b) 0 := by
        intro m a b
        refine pderiv4_eq_of_eventuallyEq ?_ m
        filter_upwards [hB_open.mem_nhds h0_B] with z hz using hh_sym z hz b a
      unfold christoffel4
      simp only [Fin.sum_univ_four, hi01, hi02, hi31, hi32, hi10, hi20, hi13, hi23,
        hinv_sym 0 h0_B 3 0, hinv_sym 0 h0_B 2 1,
        (hp03_h 0 h0_B 0 0).1, (hp03_h 0 h0_B 0 0).2,
        (hp03_h 0 h0_B 0 1).1, (hp03_h 0 h0_B 0 1).2,
        (hp03_h 0 h0_B 0 2).1, (hp03_h 0 h0_B 0 2).2,
        (hp03_h 0 h0_B 0 3).1, (hp03_h 0 h0_B 0 3).2,
        (hp03_h 0 h0_B 1 0).1, (hp03_h 0 h0_B 1 0).2,
        (hp03_h 0 h0_B 1 1).1, (hp03_h 0 h0_B 1 1).2,
        (hp03_h 0 h0_B 1 2).1, (hp03_h 0 h0_B 1 2).2,
        (hp03_h 0 h0_B 1 3).1, (hp03_h 0 h0_B 1 3).2,
        (hp03_h 0 h0_B 2 0).1, (hp03_h 0 h0_B 2 0).2,
        (hp03_h 0 h0_B 2 1).1, (hp03_h 0 h0_B 2 1).2,
        (hp03_h 0 h0_B 2 2).1, (hp03_h 0 h0_B 2 2).2,
        (hp03_h 0 h0_B 2 3).1, (hp03_h 0 h0_B 2 3).2,
        (hp03_h 0 h0_B 3 0).1, (hp03_h 0 h0_B 3 0).2,
        (hp03_h 0 h0_B 3 1).1, (hp03_h 0 h0_B 3 1).2,
        (hp03_h 0 h0_B 3 2).1, (hp03_h 0 h0_B 3 2).2,
        (hp03_h 0 h0_B 3 3).1, (hp03_h 0 h0_B 3 3).2,
        hp_blk 1 0 1 ⟨Or.inl rfl, Or.inl rfl⟩, hp_blk 1 0 2 ⟨Or.inl rfl, Or.inr rfl⟩,
        hp_blk 1 3 1 ⟨Or.inr rfl, Or.inl rfl⟩, hp_blk 1 3 2 ⟨Or.inr rfl, Or.inr rfl⟩,
        hp_blk 2 0 1 ⟨Or.inl rfl, Or.inl rfl⟩, hp_blk 2 0 2 ⟨Or.inl rfl, Or.inr rfl⟩,
        hp_blk 2 3 1 ⟨Or.inr rfl, Or.inl rfl⟩, hp_blk 2 3 2 ⟨Or.inr rfl, Or.inr rfl⟩,
        hp_sym 1 0 1, hp_sym 1 0 2, hp_sym 1 3 1, hp_sym 1 3 2,
        hp_sym 2 0 1, hp_sym 2 0 2, hp_sym 2 3 1, hp_sym 2 3 2,
        hp_sym 1 0 3, hp_sym 2 0 3, hp_sym 1 1 2, hp_sym 2 1 2]
      ring
    have hcs1 : christoffel4 h 0 1 3 0 = christoffel4 h 0 1 0 3 :=
      christoffel4_symm_on hB_open (fun w hw => (hh.lorentzian w hw).symm) h0_B 1 3 0
    have hcs2 : christoffel4 h 0 2 3 0 = christoffel4 h 0 2 0 3 :=
      christoffel4_symm_on hB_open (fun w hw => (hh.lorentzian w hw).symm) h0_B 2 3 0
    dsimp only [V_orb]
    rw [hcs1, hcs2]
    linear_combination S 0 * hquad_eq
  intro c d
  change pderiv4 c (fun z => β_h z d) 0 = pderiv4 d (fun z => β_h z c) 0
  fin_cases c <;> fin_cases d <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hp_β0, hp_β3, (hp03_β 1).1, (hp03_β 2).1, (hp03_β 1).2, (hp03_β 2).2]
  · linarith [hcurl12]
  · linarith [hcurl12]

/-- Smooth 2D Poincaré integration on `openBox4 δ` (`δ > 0`) for any `C^∞` `(z 1, z 2)`-only
closed 1-form `ω₁ dz₁ + ω₂ dz₂` (`pderiv4 1 ω₂ = pderiv4 2 ω₁`), parameterized via
`s(θ) = sin² θ` on `[0, π / 2]` so the integrand is globally `C^∞` on `ℝ × openBox4 δ`. -/
private lemma poincare12_on_openBox4 {δ : ℝ} (hδ : 0 < δ) {ω₁ ω₂ : Vec4 → ℝ}
    (hω₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω₁ (openBox4 δ))
    (hω₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) ω₂ (openBox4 δ))
    (hω₁_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → ω₁ z₁ = ω₁ z₂)
    (hω₂_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → ω₂ z₁ = ω₂ z₂)
    (hclosed : ∀ z ∈ openBox4 δ, pderiv4 1 ω₂ z = pderiv4 2 ω₁ z) :
    ∃ Φ : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Φ (openBox4 δ) ∧
      Φ 0 = 0 ∧
      (∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → Φ z₁ = Φ z₂) ∧
      (∀ z ∈ openBox4 δ, pderiv4 1 Φ z = ω₁ z ∧ pderiv4 2 Φ z = ω₂ z) := by
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4 δ
  let proj12 : ℝ → Vec4 → Vec4 := fun s z => ![0, s * z 1, s * z 2, 0]
  have hproj_mem : ∀ {s : ℝ}, |s| ≤ 1 → ∀ {z : Vec4}, z ∈ B → proj12 s z ∈ B := by
    intro s hs z hz μ
    fin_cases μ
    · simpa [proj12] using hδ
    · dsimp [proj12]; rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs) (hz 1)
    · dsimp [proj12]; rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs) (hz 2)
    · simpa [proj12] using hδ
  have hsin2_abs : ∀ θ : ℝ, |Real.sin θ ^ 2| ≤ 1 := fun θ => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one θ
  let P_map : ℝ × Vec4 → Vec4 := fun p => proj12 (Real.sin p.1 ^ 2) p.2
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P_map := by
    rw [contDiff_pi]; intro μ; fin_cases μ
    · exact contDiff_const
    · exact ((Real.contDiff_sin.comp contDiff_fst).pow 2).mul ((coordCLM4 1).contDiff.comp contDiff_snd)
    · exact ((Real.contDiff_sin.comp contDiff_fst).pow 2).mul ((coordCLM4 2).contDiff.comp contDiff_snd)
    · exact contDiff_const
  have hP_maps : MapsTo P_map ((Set.univ : Set ℝ) ×ˢ B) B :=
    fun p hp => hproj_mem (hsin2_abs p.1) hp.2
  let F_int : ℝ × Vec4 → ℝ := fun p =>
    2 * Real.sin p.1 * Real.cos p.1 *
      (p.2 1 * ω₁ (P_map p) + p.2 2 * ω₂ (P_map p))
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_int ((Set.univ : Set ℝ) ×ˢ B) := by
    have htrig : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => 2 * Real.sin p.1 * Real.cos p.1) ((Set.univ : Set ℝ) ×ˢ B) :=
      ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
        (Real.contDiff_cos.comp contDiff_fst)).contDiffOn
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => p.2 1 * ω₁ (P_map p)) ((Set.univ : Set ℝ) ×ˢ B) :=
      ((coordCLM4 1).contDiff.comp contDiff_snd).contDiffOn.mul
        (hω₁_cd.comp hP_cd.contDiffOn hP_maps)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => p.2 2 * ω₂ (P_map p)) ((Set.univ : Set ℝ) ×ˢ B) :=
      ((coordCLM4 2).contDiff.comp contDiff_snd).contDiffOn.mul
        (hω₂_cd.comp hP_cd.contDiffOn hP_maps)
    exact htrig.mul (h1.add h2)
  let Φ : Vec4 → ℝ := fun z => ∫ θ in (0 : ℝ)..(Real.pi / 2), F_int (θ, z)
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ B :=
    contDiffOn_top_intervalIntegral_fin hB_open hF_cd 0 (Real.pi / 2)
  have hΦ_0 : Φ 0 = 0 := by
    dsimp [Φ, F_int]
    simp
  have hΦ_indep : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → Φ z₁ = Φ z₂ := by
    intro z₁ _ z₂ _ h1 h2
    have hP_eq : ∀ θ : ℝ, P_map (θ, z₁) = P_map (θ, z₂) := by
      intro θ; ext μ; fin_cases μ <;> simp [P_map, proj12, h1, h2]
    dsimp [Φ, F_int]
    congr 1; ext θ
    rw [h1, h2, hP_eq θ]
  have hω₁_diff : ∀ w ∈ B, DifferentiableAt ℝ ω₁ w := fun w hw =>
    ((hω₁_cd.contDiffAt (hB_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
  have hω₂_diff : ∀ w ∈ B, DifferentiableAt ℝ ω₂ w := fun w hw =>
    ((hω₂_cd.contDiffAt (hB_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
  have hsin_sq_hd : ∀ θ : ℝ, HasDerivAt (fun r => Real.sin r ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    intro θ
    have h := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
    convert h using 1
    · ext r; simp [sq]
    · ring
  have hp_Φ : ∀ z ∈ B, pderiv4 1 Φ z = ω₁ z ∧ pderiv4 2 Φ z = ω₂ z := by
    intro z hz
    have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    have hΦ_hd := hasFDerivAt_intervalIntegral_fin hB_open (hF_cd.of_le h1_le) 0 (Real.pi / 2) hz
    have hU_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ B) := isOpen_univ.prod hB_open
    have hF_d : ∀ θ : ℝ, DifferentiableAt ℝ F_int (θ, z) := fun θ =>
      ((hF_cd.contDiffAt (hU_prod.mem_nhds ⟨trivial, hz⟩)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hP1_mem : proj12 1 z ∈ B := hproj_mem (by norm_num) hz
    constructor
    · unfold pderiv4
      rw [hΦ_hd.fderiv]
      have hf_app :
          (∑ i : Fin 4,
            (∫ t in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F_int (t, z) ((0 : ℝ), basisVecFin 4 i)) •
              coordCLMFin 4 i) (basisVec4 1) =
            ∫ θ in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 1) := by
        simp [Fin.sum_univ_four, coordCLMFin, basisVec4_apply]
      rw [hf_app]
      have hint_eq : ∀ θ : ℝ,
          fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 1) =
            2 * Real.sin θ * Real.cos θ *
              (ω₁ (P_map (θ, z)) +
               (Real.sin θ ^ 2) *
                 (z 1 * pderiv4 1 ω₁ (P_map (θ, z)) + z 2 * pderiv4 2 ω₁ (P_map (θ, z)))) := by
        intro θ
        let s := Real.sin θ ^ 2
        let w_θ := P_map (θ, z)
        have hw_θ : w_θ ∈ B := hP_maps ⟨trivial, hz⟩
        have hin1 : HasDerivAt (fun t : ℝ => (θ, z + t • basisVec4 1))
            ((0 : ℝ), basisVecFin 4 1) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_shift_basisVec4 z 1 0)
        have hlhs : HasDerivAt (fun t : ℝ => F_int (θ, z + t • basisVec4 1))
            (fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 1)) 0 := by
          have hat : HasFDerivAt F_int (fderiv ℝ F_int (θ, z)) (θ, z + (0 : ℝ) • basisVec4 1) := by
            simp only [zero_smul, add_zero]; exact (hF_d θ).hasFDerivAt
          exact hat.comp_hasDerivAt 0 hin1
        have hP_shift : ∀ t : ℝ, P_map (θ, z + t • basisVec4 1) = w_θ + (s * t) • basisVec4 1 := by
          intro t; ext μ; fin_cases μ <;> simp [P_map, proj12, w_θ, s, basisVec4_apply, mul_add]
        have hd_ω1 : HasDerivAt (fun t : ℝ => ω₁ (P_map (θ, z + t • basisVec4 1)))
            (s * pderiv4 1 ω₁ w_θ) 0 := by
          have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 1) = w_θ := by simp [w_θ]
          have hcurve : ∀ μ : Fin 4,
              HasDerivAt (fun t : ℝ => P_map (θ, z + t • basisVec4 1) μ)
                (s * basisVec4 1 μ) 0 := by
            intro μ
            have hfn : (fun t : ℝ => P_map (θ, z + t • basisVec4 1) μ) =
                fun t : ℝ => w_θ μ + (s * t) * basisVec4 1 μ := by
              ext t; simpa using congr_fun (hP_shift t) μ
            rw [hfn]
            simpa using
              (((hasDerivAt_id' (0 : ℝ)).const_mul s).mul_const (basisVec4 1 μ)).const_add (w_θ μ)
          have hc := hasDerivAt_comp_vec4_curve (by rw [hP0]; exact hω₁_diff w_θ hw_θ) hcurve
          rw [hP0] at hc
          convert hc using 1
          simp [basisVec4_apply]
        have hd_ω2 : HasDerivAt (fun t : ℝ => ω₂ (P_map (θ, z + t • basisVec4 1)))
            (s * pderiv4 1 ω₂ w_θ) 0 := by
          have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 1) = w_θ := by simp [w_θ]
          have hcurve : ∀ μ : Fin 4,
              HasDerivAt (fun t : ℝ => P_map (θ, z + t • basisVec4 1) μ)
                (s * basisVec4 1 μ) 0 := by
            intro μ
            have hfn : (fun t : ℝ => P_map (θ, z + t • basisVec4 1) μ) =
                fun t : ℝ => w_θ μ + (s * t) * basisVec4 1 μ := by
              ext t; simpa using congr_fun (hP_shift t) μ
            rw [hfn]
            simpa using
              (((hasDerivAt_id' (0 : ℝ)).const_mul s).mul_const (basisVec4 1 μ)).const_add (w_θ μ)
          have hc := hasDerivAt_comp_vec4_curve (by rw [hP0]; exact hω₂_diff w_θ hw_θ) hcurve
          rw [hP0] at hc
          convert hc using 1
          simp [basisVec4_apply]
        have hd_z1 : HasDerivAt (fun t : ℝ => (z + t • basisVec4 1) 1) 1 0 := by
          have : (fun t : ℝ => (z + t • basisVec4 1) 1) = fun t : ℝ => z 1 + t := by
            ext t; simp [basisVec4]
          rw [this]; simpa using (hasDerivAt_id' (0 : ℝ)).const_add (z 1)
        have hd_z2 : HasDerivAt (fun t : ℝ => (z + t • basisVec4 1) 2) 0 0 := by
          have : (fun t : ℝ => (z + t • basisVec4 1) 2) = fun _ : ℝ => z 2 := by
            ext t; simp [basisVec4]
          rw [this]; exact hasDerivAt_const 0 (z 2)
        have hrhs0 := ((hd_z1.mul hd_ω1).add (hd_z2.mul hd_ω2)).const_mul
          (2 * Real.sin θ * Real.cos θ)
        have hrhs : HasDerivAt (fun t : ℝ => F_int (θ, z + t • basisVec4 1))
            (2 * Real.sin θ * Real.cos θ *
              (1 * ω₁ (P_map (θ, z + (0 : ℝ) • basisVec4 1)) +
               (z + (0 : ℝ) • basisVec4 1) 1 * (s * pderiv4 1 ω₁ w_θ) +
               (0 * ω₂ (P_map (θ, z + (0 : ℝ) • basisVec4 1)) +
                (z + (0 : ℝ) • basisVec4 1) 2 * (s * pderiv4 1 ω₂ w_θ)))) 0 :=
          hrhs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
            dsimp [F_int, Pi.add_apply, Pi.mul_apply])
        have heq := hlhs.unique hrhs
        have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 1) = w_θ := by simp [w_θ]
        have hz10 : (z + (0 : ℝ) • basisVec4 1) 1 = z 1 := by simp
        have hz20 : (z + (0 : ℝ) • basisVec4 1) 2 = z 2 := by simp
        rw [hP0, hz10, hz20] at heq
        rw [heq, hclosed w_θ hw_θ]
        dsimp only [w_θ, s]; ring
      simp_rw [hint_eq]
      let g₁ : ℝ → ℝ := fun θ => Real.sin θ ^ 2 * ω₁ (P_map (θ, z))
      have hg₁_hd : ∀ θ : ℝ,
          HasDerivAt g₁
            (2 * Real.sin θ * Real.cos θ *
              (ω₁ (P_map (θ, z)) +
               (Real.sin θ ^ 2) *
                 (z 1 * pderiv4 1 ω₁ (P_map (θ, z)) + z 2 * pderiv4 2 ω₁ (P_map (θ, z))))) θ := by
        intro θ
        have hw_θ : P_map (θ, z) ∈ B := hP_maps ⟨trivial, hz⟩
        have hcurve : ∀ μ : Fin 4,
            HasDerivAt (fun r : ℝ => P_map (r, z) μ)
              (![0, 2 * Real.sin θ * Real.cos θ * z 1,
                    2 * Real.sin θ * Real.cos θ * z 2, 0] μ) θ := by
          intro μ; fin_cases μ
          · exact hasDerivAt_const θ 0
          · simpa [P_map, proj12, mul_comm] using (hsin_sq_hd θ).mul_const (z 1)
          · simpa [P_map, proj12, mul_comm] using (hsin_sq_hd θ).mul_const (z 2)
          · exact hasDerivAt_const θ 0
        have hc := hasDerivAt_comp_vec4_curve (hω₁_diff _ hw_θ) hcurve
        have hm := (hsin_sq_hd θ).mul hc
        convert hm using 1
        simp [Fin.sum_univ_four]
        ring
      have hint_cont : Continuous (fun θ : ℝ =>
          2 * Real.sin θ * Real.cos θ *
            (ω₁ (P_map (θ, z)) +
             (Real.sin θ ^ 2) *
               (z 1 * pderiv4 1 ω₁ (P_map (θ, z)) + z 2 * pderiv4 2 ω₁ (P_map (θ, z))))) := by
        have hc_P : Continuous (fun θ : ℝ => P_map (θ, z)) :=
          hP_cd.continuous.comp (continuous_id.prodMk continuous_const)
        have hc_w1 : Continuous (fun θ : ℝ => ω₁ (P_map (θ, z))) :=
          hω₁_cd.continuousOn.comp_continuous hc_P fun θ => hP_maps ⟨trivial, hz⟩
        have hc_p1 : Continuous (fun θ : ℝ => pderiv4 1 ω₁ (P_map (θ, z))) :=
          (contDiffOn_pderiv4_top 1 hB_open hω₁_cd).continuousOn.comp_continuous hc_P
            fun θ => hP_maps ⟨trivial, hz⟩
        have hc_p2 : Continuous (fun θ : ℝ => pderiv4 2 ω₁ (P_map (θ, z))) :=
          (contDiffOn_pderiv4_top 2 hB_open hω₁_cd).continuousOn.comp_continuous hc_P
            fun θ => hP_maps ⟨trivial, hz⟩
        exact ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul
          (hc_w1.add ((Real.continuous_sin.pow 2).mul
            ((continuous_const.mul hc_p1).add (continuous_const.mul hc_p2))))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg₁_hd θ)
            (hint_cont.intervalIntegrable _ _)]
      dsimp only [g₁, P_map]
      rw [Real.sin_pi_div_two, Real.sin_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_mul,
          sub_zero]
      exact hω₁_indep (proj12 1 z) hP1_mem z hz (by simp [proj12]) (by simp [proj12])
    · unfold pderiv4
      rw [hΦ_hd.fderiv]
      have hf_app :
          (∑ i : Fin 4,
            (∫ t in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F_int (t, z) ((0 : ℝ), basisVecFin 4 i)) •
              coordCLMFin 4 i) (basisVec4 2) =
            ∫ θ in (0 : ℝ)..(Real.pi / 2), fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 2) := by
        simp [Fin.sum_univ_four, coordCLMFin, basisVec4_apply]
      rw [hf_app]
      have hint_eq : ∀ θ : ℝ,
          fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 2) =
            2 * Real.sin θ * Real.cos θ *
              (ω₂ (P_map (θ, z)) +
               (Real.sin θ ^ 2) *
                 (z 1 * pderiv4 1 ω₂ (P_map (θ, z)) + z 2 * pderiv4 2 ω₂ (P_map (θ, z)))) := by
        intro θ
        let s := Real.sin θ ^ 2
        let w_θ := P_map (θ, z)
        have hw_θ : w_θ ∈ B := hP_maps ⟨trivial, hz⟩
        have hin2 : HasDerivAt (fun t : ℝ => (θ, z + t • basisVec4 2))
            ((0 : ℝ), basisVecFin 4 2) 0 :=
          (hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_shift_basisVec4 z 2 0)
        have hlhs : HasDerivAt (fun t : ℝ => F_int (θ, z + t • basisVec4 2))
            (fderiv ℝ F_int (θ, z) ((0 : ℝ), basisVecFin 4 2)) 0 := by
          have hat : HasFDerivAt F_int (fderiv ℝ F_int (θ, z)) (θ, z + (0 : ℝ) • basisVec4 2) := by
            simp only [zero_smul, add_zero]; exact (hF_d θ).hasFDerivAt
          exact hat.comp_hasDerivAt 0 hin2
        have hP_shift : ∀ t : ℝ, P_map (θ, z + t • basisVec4 2) = w_θ + (s * t) • basisVec4 2 := by
          intro t; ext μ; fin_cases μ <;> simp [P_map, proj12, w_θ, s, basisVec4_apply, mul_add]
        have hd_ω1 : HasDerivAt (fun t : ℝ => ω₁ (P_map (θ, z + t • basisVec4 2)))
            (s * pderiv4 2 ω₁ w_θ) 0 := by
          have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 2) = w_θ := by simp [w_θ]
          have hcurve : ∀ μ : Fin 4,
              HasDerivAt (fun t : ℝ => P_map (θ, z + t • basisVec4 2) μ)
                (s * basisVec4 2 μ) 0 := by
            intro μ
            have hfn : (fun t : ℝ => P_map (θ, z + t • basisVec4 2) μ) =
                fun t : ℝ => w_θ μ + (s * t) * basisVec4 2 μ := by
              ext t; simpa using congr_fun (hP_shift t) μ
            rw [hfn]
            simpa using
              (((hasDerivAt_id' (0 : ℝ)).const_mul s).mul_const (basisVec4 2 μ)).const_add (w_θ μ)
          have hc := hasDerivAt_comp_vec4_curve (by rw [hP0]; exact hω₁_diff w_θ hw_θ) hcurve
          rw [hP0] at hc
          convert hc using 1
          simp [basisVec4_apply]
        have hd_ω2 : HasDerivAt (fun t : ℝ => ω₂ (P_map (θ, z + t • basisVec4 2)))
            (s * pderiv4 2 ω₂ w_θ) 0 := by
          have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 2) = w_θ := by simp [w_θ]
          have hcurve : ∀ μ : Fin 4,
              HasDerivAt (fun t : ℝ => P_map (θ, z + t • basisVec4 2) μ)
                (s * basisVec4 2 μ) 0 := by
            intro μ
            have hfn : (fun t : ℝ => P_map (θ, z + t • basisVec4 2) μ) =
                fun t : ℝ => w_θ μ + (s * t) * basisVec4 2 μ := by
              ext t; simpa using congr_fun (hP_shift t) μ
            rw [hfn]
            simpa using
              (((hasDerivAt_id' (0 : ℝ)).const_mul s).mul_const (basisVec4 2 μ)).const_add (w_θ μ)
          have hc := hasDerivAt_comp_vec4_curve (by rw [hP0]; exact hω₂_diff w_θ hw_θ) hcurve
          rw [hP0] at hc
          convert hc using 1
          simp [basisVec4_apply]
        have hd_z1 : HasDerivAt (fun t : ℝ => (z + t • basisVec4 2) 1) 0 0 := by
          have : (fun t : ℝ => (z + t • basisVec4 2) 1) = fun _ : ℝ => z 1 := by
            ext t; simp [basisVec4]
          rw [this]; exact hasDerivAt_const 0 (z 1)
        have hd_z2 : HasDerivAt (fun t : ℝ => (z + t • basisVec4 2) 2) 1 0 := by
          have : (fun t : ℝ => (z + t • basisVec4 2) 2) = fun t : ℝ => z 2 + t := by
            ext t; simp [basisVec4]
          rw [this]; simpa using (hasDerivAt_id' (0 : ℝ)).const_add (z 2)
        have hrhs0 := ((hd_z1.mul hd_ω1).add (hd_z2.mul hd_ω2)).const_mul
          (2 * Real.sin θ * Real.cos θ)
        have hrhs : HasDerivAt (fun t : ℝ => F_int (θ, z + t • basisVec4 2))
            (2 * Real.sin θ * Real.cos θ *
              (0 * ω₁ (P_map (θ, z + (0 : ℝ) • basisVec4 2)) +
               (z + (0 : ℝ) • basisVec4 2) 1 * (s * pderiv4 2 ω₁ w_θ) +
               (1 * ω₂ (P_map (θ, z + (0 : ℝ) • basisVec4 2)) +
                (z + (0 : ℝ) • basisVec4 2) 2 * (s * pderiv4 2 ω₂ w_θ)))) 0 :=
          hrhs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
            dsimp [F_int, Pi.add_apply, Pi.mul_apply])
        have heq := hlhs.unique hrhs
        have hP0 : P_map (θ, z + (0 : ℝ) • basisVec4 2) = w_θ := by simp [w_θ]
        have hz10 : (z + (0 : ℝ) • basisVec4 2) 1 = z 1 := by simp
        have hz20 : (z + (0 : ℝ) • basisVec4 2) 2 = z 2 := by simp
        rw [hP0, hz10, hz20] at heq
        rw [heq, ← hclosed w_θ hw_θ]
        dsimp only [w_θ, s]; ring
      simp_rw [hint_eq]
      let g₂ : ℝ → ℝ := fun θ => Real.sin θ ^ 2 * ω₂ (P_map (θ, z))
      have hg₂_hd : ∀ θ : ℝ,
          HasDerivAt g₂
            (2 * Real.sin θ * Real.cos θ *
              (ω₂ (P_map (θ, z)) +
               (Real.sin θ ^ 2) *
                 (z 1 * pderiv4 1 ω₂ (P_map (θ, z)) + z 2 * pderiv4 2 ω₂ (P_map (θ, z))))) θ := by
        intro θ
        have hw_θ : P_map (θ, z) ∈ B := hP_maps ⟨trivial, hz⟩
        have hcurve : ∀ μ : Fin 4,
            HasDerivAt (fun r : ℝ => P_map (r, z) μ)
              (![0, 2 * Real.sin θ * Real.cos θ * z 1,
                    2 * Real.sin θ * Real.cos θ * z 2, 0] μ) θ := by
          intro μ; fin_cases μ
          · exact hasDerivAt_const θ 0
          · simpa [P_map, proj12, mul_comm] using (hsin_sq_hd θ).mul_const (z 1)
          · simpa [P_map, proj12, mul_comm] using (hsin_sq_hd θ).mul_const (z 2)
          · exact hasDerivAt_const θ 0
        have hc := hasDerivAt_comp_vec4_curve (hω₂_diff _ hw_θ) hcurve
        have hm := (hsin_sq_hd θ).mul hc
        convert hm using 1
        simp [Fin.sum_univ_four]
        ring
      have hint_cont : Continuous (fun θ : ℝ =>
          2 * Real.sin θ * Real.cos θ *
            (ω₂ (P_map (θ, z)) +
             (Real.sin θ ^ 2) *
               (z 1 * pderiv4 1 ω₂ (P_map (θ, z)) + z 2 * pderiv4 2 ω₂ (P_map (θ, z))))) := by
        have hc_P : Continuous (fun θ : ℝ => P_map (θ, z)) :=
          hP_cd.continuous.comp (continuous_id.prodMk continuous_const)
        have hc_w2 : Continuous (fun θ : ℝ => ω₂ (P_map (θ, z))) :=
          hω₂_cd.continuousOn.comp_continuous hc_P fun θ => hP_maps ⟨trivial, hz⟩
        have hc_p1 : Continuous (fun θ : ℝ => pderiv4 1 ω₂ (P_map (θ, z))) :=
          (contDiffOn_pderiv4_top 1 hB_open hω₂_cd).continuousOn.comp_continuous hc_P
            fun θ => hP_maps ⟨trivial, hz⟩
        have hc_p2 : Continuous (fun θ : ℝ => pderiv4 2 ω₂ (P_map (θ, z))) :=
          (contDiffOn_pderiv4_top 2 hB_open hω₂_cd).continuousOn.comp_continuous hc_P
            fun θ => hP_maps ⟨trivial, hz⟩
        exact ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).mul
          (hc_w2.add ((Real.continuous_sin.pow 2).mul
            ((continuous_const.mul hc_p1).add (continuous_const.mul hc_p2))))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg₂_hd θ)
            (hint_cont.intervalIntegrable _ _)]
      dsimp only [g₂, P_map]
      rw [Real.sin_pi_div_two, Real.sin_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_mul,
          sub_zero]
      exact hω₂_indep (proj12 1 z) hP1_mem z hz (by simp [proj12]) (by simp [proj12])
  exact ⟨Φ, hΦ_cd, hΦ_0, hΦ_indep, hp_Φ⟩
/-- Papapetrou–Carter circularity of `(∂_0, ∂_3)` on a `(z 1, z 2)`-only metric `h₀` on `openBox4 δ`
(`W[∂_0, ∂_3] > 0`) closes and integrates the orthogonal shift 1-forms `(α, γ)` into `C^∞`
`(z 1, z 2)`-only functions `(τ, χ)` solving
`h₀_{00} ∂_A τ + h₀_{03} ∂_A χ = h₀_{0A}` and `h₀_{03} ∂_A τ + h₀_{33} ∂_A χ = h₀_{3A}`
for `A ∈ {1, 2}`. -/
private lemma papapetrou_circularity_closes_shift_forms4
    {δ : ℝ} (hδ : 0 < δ) {h₀ : Sym2Field4}
    (hh₀ : IsSmoothLorentzianMetric4 h₀ (openBox4 δ))
    (hh₀_indep : ∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ,
      z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h₀ z₁ = h₀ z₂)
    (hW_pos : ∀ z ∈ openBox4 δ,
      0 < orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h₀ z)
    (hP0 : ∀ z ∈ openBox4 δ,
      papapetrouFourForm4 (fun _ => basisVec4 0) (fun _ => basisVec4 3)
        (fun _ => basisVec4 0) h₀ z = 0)
    (hP3 : ∀ z ∈ openBox4 δ,
      papapetrouFourForm4 (fun _ => basisVec4 0) (fun _ => basisVec4 3)
        (fun _ => basisVec4 3) h₀ z = 0) :
    ∃ τ χ : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ (openBox4 δ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) χ (openBox4 δ) ∧
      τ 0 = 0 ∧ χ 0 = 0 ∧
      (∀ z₁ ∈ openBox4 δ, ∀ z₂ ∈ openBox4 δ,
        z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → τ z₁ = τ z₂ ∧ χ z₁ = χ z₂) ∧
      (∀ z ∈ openBox4 δ, ∀ A : Fin 4, (A = 1 ∨ A = 2) →
        h₀ z 0 0 * pderiv4 A τ z + h₀ z 0 3 * pderiv4 A χ z = h₀ z 0 A ∧
        h₀ z 0 3 * pderiv4 A τ z + h₀ z 3 3 * pderiv4 A χ z = h₀ z 3 A) := by
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4 δ
  let e₀ : VecField4 := fun _ => basisVec4 0
  let e₃ : VecField4 := fun _ => basisVec4 3
  let W : Vec4 → ℝ := orbitAreaInvariant4 e₀ e₃ h₀
  have hW_eq : ∀ z : Vec4, W z = (h₀ z 0 3) ^ 2 - h₀ z 0 0 * h₀ z 3 3 := by
    intro z; unfold W orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
    simp [basisVec4_apply]
  have hh_sym : ∀ z ∈ B, ∀ a b : Fin 4, h₀ z a b = h₀ z b a := fun z hz a b => by
    have := congr_fun (congr_fun (hh₀.lorentzian z hz).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hh_diff : ∀ z ∈ B, ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => h₀ y a b) z :=
    fun z hz a b =>
      (((hh₀.smooth a b).contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hp03_h : ∀ z ∈ B, ∀ a b : Fin 4,
      pderiv4 0 (fun y => h₀ y a b) z = 0 ∧ pderiv4 3 (fun y => h₀ y a b) z = 0 :=
    fun z hz a b =>
      pderiv4_03_zero_of_indep12
        (fun z₁ hz₁ z₂ hz₂ h1 h2 => by rw [hh₀_indep z₁ hz₁ z₂ hz₂ h1 h2])
        hz (hh_diff z hz a b)
  -- `e₀` and `e₃` are Killing fields of `h₀`:
  have he₀_kill : IsKillingField4 e₀ h₀ B := by
    refine ⟨fun _ => contDiffOn_const, fun z hz a b => ?_⟩
    unfold lieDerivMetric4 e₀
    simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul]
    linarith [(hp03_h z hz a b).1]
  have he₃_kill : IsKillingField4 e₃ h₀ B := by
    refine ⟨fun _ => contDiffOn_const, fun z hz a b => ?_⟩
    unfold lieDerivMetric4 e₃
    simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul]
    linarith [(hp03_h z hz a b).2]
  -- Define `α₁, α₂, γ₁, γ₂` on `B`:
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W B := by
    have hfn : W = fun z => (h₀ z 0 3) ^ 2 - h₀ z 0 0 * h₀ z 3 3 := funext hW_eq
    rw [hfn]; exact ((hh₀.smooth 0 3).pow 2).sub ((hh₀.smooth 0 0).mul (hh₀.smooth 3 3))
  have hW_ne : ∀ z ∈ B, W z ≠ 0 := fun z hz => ne_of_gt (hW_pos z hz)
  let α₁ : Vec4 → ℝ := fun z => (-h₀ z 3 3 * h₀ z 0 1 + h₀ z 0 3 * h₀ z 3 1) / W z
  let α₂ : Vec4 → ℝ := fun z => (-h₀ z 3 3 * h₀ z 0 2 + h₀ z 0 3 * h₀ z 3 2) / W z
  let γ₁ : Vec4 → ℝ := fun z => (h₀ z 0 3 * h₀ z 0 1 - h₀ z 0 0 * h₀ z 3 1) / W z
  let γ₂ : Vec4 → ℝ := fun z => (h₀ z 0 3 * h₀ z 0 2 - h₀ z 0 0 * h₀ z 3 2) / W z
  have hα₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) α₁ B :=
    (((hh₀.smooth 3 3).neg.mul (hh₀.smooth 0 1)).add ((hh₀.smooth 0 3).mul (hh₀.smooth 3 1))).div
      hW_cd hW_ne
  have hα₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) α₂ B :=
    (((hh₀.smooth 3 3).neg.mul (hh₀.smooth 0 2)).add ((hh₀.smooth 0 3).mul (hh₀.smooth 3 2))).div
      hW_cd hW_ne
  have hγ₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₁ B :=
    (((hh₀.smooth 0 3).mul (hh₀.smooth 0 1)).sub ((hh₀.smooth 0 0).mul (hh₀.smooth 3 1))).div
      hW_cd hW_ne
  have hγ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₂ B :=
    (((hh₀.smooth 0 3).mul (hh₀.smooth 0 2)).sub ((hh₀.smooth 0 0).mul (hh₀.smooth 3 2))).div
      hW_cd hW_ne
  have hα₁_ind : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → α₁ z₁ = α₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    dsimp [α₁]; rw [hW_eq z₁, hW_eq z₂, hh₀_indep z₁ hz₁ z₂ hz₂ h1 h2]
  have hα₂_ind : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → α₂ z₁ = α₂ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    dsimp [α₂]; rw [hW_eq z₁, hW_eq z₂, hh₀_indep z₁ hz₁ z₂ hz₂ h1 h2]
  have hγ₁_ind : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → γ₁ z₁ = γ₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    dsimp [γ₁]; rw [hW_eq z₁, hW_eq z₂, hh₀_indep z₁ hz₁ z₂ hz₂ h1 h2]
  have hγ₂_ind : ∀ z₁ ∈ B, ∀ z₂ ∈ B, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → γ₂ z₁ = γ₂ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    dsimp [γ₂]; rw [hW_eq z₁, hW_eq z₂, hh₀_indep z₁ hz₁ z₂ hz₂ h1 h2]
  have hlin1 : ∀ z ∈ B,
      h₀ z 0 0 * α₁ z + h₀ z 0 3 * γ₁ z = h₀ z 0 1 ∧
      h₀ z 0 3 * α₁ z + h₀ z 3 3 * γ₁ z = h₀ z 3 1 := by
    intro z hz; have hw := hW_ne z hz
    dsimp [α₁, γ₁]; constructor <;> (field_simp [hw]; rw [hW_eq z]; ring)
  have hlin2 : ∀ z ∈ B,
      h₀ z 0 0 * α₂ z + h₀ z 0 3 * γ₂ z = h₀ z 0 2 ∧
      h₀ z 0 3 * α₂ z + h₀ z 3 3 * γ₂ z = h₀ z 3 2 := by
    intro z hz; have hw := hW_ne z hz
    dsimp [α₂, γ₂]; constructor <;> (field_simp [hw]; rw [hW_eq z]; ring)
  -- Closedness `pderiv4 1 α₂ z = pderiv4 2 α₁ z` and `pderiv4 1 γ₂ z = pderiv4 2 γ₁ z`:
  have hclosed_αγ : ∀ z ∈ B,
      pderiv4 1 α₂ z = pderiv4 2 α₁ z ∧ pderiv4 1 γ₂ z = pderiv4 2 γ₁ z := by
    intro z hz
    have hw := hW_ne z hz
    have hα₁_d : DifferentiableAt ℝ α₁ z :=
      ((hα₁_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hα₂_d : DifferentiableAt ℝ α₂ z :=
      ((hα₂_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hγ₁_d : DifferentiableAt ℝ γ₁ z :=
      ((hγ₁_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hγ₂_d : DifferentiableAt ℝ γ₂ z :=
      ((hγ₂_cd.contDiffAt (hB_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    -- Differentiate the 4 linear relations:
    have hd_02 :
        pderiv4 1 (fun y => h₀ y 0 0) z * α₂ z + h₀ z 0 0 * pderiv4 1 α₂ z +
        (pderiv4 1 (fun y => h₀ y 0 3) z * γ₂ z + h₀ z 0 3 * pderiv4 1 γ₂ z) =
        pderiv4 1 (fun y => h₀ y 0 2) z := by
      have hev : (fun y => h₀ y 0 0 * α₂ y + h₀ y 0 3 * γ₂ y) =ᶠ[nhds z]
          fun y => h₀ y 0 2 := by
        filter_upwards [hB_open.mem_nhds hz] with y hy using (hlin2 y hy).1
      have h := pderiv4_eq_of_eventuallyEq hev 1
      rwa [pderiv4_add ((hh_diff z hz 0 0).fun_mul hα₂_d) ((hh_diff z hz 0 3).fun_mul hγ₂_d) 1,
           pderiv4_mul (hh_diff z hz 0 0) hα₂_d 1,
           pderiv4_mul (hh_diff z hz 0 3) hγ₂_d 1] at h
    have hd_01 :
        pderiv4 2 (fun y => h₀ y 0 0) z * α₁ z + h₀ z 0 0 * pderiv4 2 α₁ z +
        (pderiv4 2 (fun y => h₀ y 0 3) z * γ₁ z + h₀ z 0 3 * pderiv4 2 γ₁ z) =
        pderiv4 2 (fun y => h₀ y 0 1) z := by
      have hev : (fun y => h₀ y 0 0 * α₁ y + h₀ y 0 3 * γ₁ y) =ᶠ[nhds z]
          fun y => h₀ y 0 1 := by
        filter_upwards [hB_open.mem_nhds hz] with y hy using (hlin1 y hy).1
      have h := pderiv4_eq_of_eventuallyEq hev 2
      rwa [pderiv4_add ((hh_diff z hz 0 0).fun_mul hα₁_d) ((hh_diff z hz 0 3).fun_mul hγ₁_d) 2,
           pderiv4_mul (hh_diff z hz 0 0) hα₁_d 2,
           pderiv4_mul (hh_diff z hz 0 3) hγ₁_d 2] at h
    have hd_32 :
        pderiv4 1 (fun y => h₀ y 0 3) z * α₂ z + h₀ z 0 3 * pderiv4 1 α₂ z +
        (pderiv4 1 (fun y => h₀ y 3 3) z * γ₂ z + h₀ z 3 3 * pderiv4 1 γ₂ z) =
        pderiv4 1 (fun y => h₀ y 3 2) z := by
      have hev : (fun y => h₀ y 0 3 * α₂ y + h₀ y 3 3 * γ₂ y) =ᶠ[nhds z]
          fun y => h₀ y 3 2 := by
        filter_upwards [hB_open.mem_nhds hz] with y hy using (hlin2 y hy).2
      have h := pderiv4_eq_of_eventuallyEq hev 1
      rwa [pderiv4_add ((hh_diff z hz 0 3).fun_mul hα₂_d) ((hh_diff z hz 3 3).fun_mul hγ₂_d) 1,
           pderiv4_mul (hh_diff z hz 0 3) hα₂_d 1,
           pderiv4_mul (hh_diff z hz 3 3) hγ₂_d 1] at h
    have hd_31 :
        pderiv4 2 (fun y => h₀ y 0 3) z * α₁ z + h₀ z 0 3 * pderiv4 2 α₁ z +
        (pderiv4 2 (fun y => h₀ y 3 3) z * γ₁ z + h₀ z 3 3 * pderiv4 2 γ₁ z) =
        pderiv4 2 (fun y => h₀ y 3 1) z := by
      have hev : (fun y => h₀ y 0 3 * α₁ y + h₀ y 3 3 * γ₁ y) =ᶠ[nhds z]
          fun y => h₀ y 3 1 := by
        filter_upwards [hB_open.mem_nhds hz] with y hy using (hlin1 y hy).2
      have h := pderiv4_eq_of_eventuallyEq hev 2
      rwa [pderiv4_add ((hh_diff z hz 0 3).fun_mul hα₁_d) ((hh_diff z hz 3 3).fun_mul hγ₁_d) 2,
           pderiv4_mul (hh_diff z hz 0 3) hα₁_d 2,
           pderiv4_mul (hh_diff z hz 3 3) hγ₁_d 2] at h
    -- Expand `papapetrouFourForm4 e₀ e₃ e₀ h₀ z = 0` and `papapetrouFourForm4 e₀ e₃ e₃ h₀ z = 0`:
    have hlow0 : ∀ y : Vec4, ∀ d : Fin 4, covectorLower4 h₀ e₀ y d = h₀ y d 0 := by
      intro y d; unfold covectorLower4 e₀; simp [basisVec4_apply]
    have hlow3 : ∀ y : Vec4, ∀ d : Fin 4, covectorLower4 h₀ e₃ y d = h₀ y d 3 := by
      intro y d; unfold covectorLower4 e₃; simp [basisVec4_apply]
    have hp_sym : ∀ m a b : Fin 4,
        pderiv4 m (fun y => h₀ y b a) z = pderiv4 m (fun y => h₀ y a b) z := by
      intro m a b
      refine pderiv4_eq_of_eventuallyEq ?_ m
      filter_upwards [hB_open.mem_nhds hz] with y hy using hh_sym y hy b a
    have hP0_exp :
        papapetrouFourForm4 e₀ e₃ e₀ h₀ z =
          -W z * (h₀ z 0 0 * (pderiv4 1 α₂ z - pderiv4 2 α₁ z) +
                  h₀ z 0 3 * (pderiv4 1 γ₂ z - pderiv4 2 γ₁ z)) := by
      unfold papapetrouFourForm4
      simp_rw [mul_assoc]
      rw [sum_perm_fin4_eq_sum_leviCivita4
        (fun a b c d =>
          covectorLower4 h₀ e₀ z a * (covectorLower4 h₀ e₃ z b * covDerivCovec4 h₀ e₀ z c d))]
      simp_rw [covDerivCovec4_killing_eq_half_curl hh₀ he₀_kill hz, hlow0, hlow3]
      simp only [Fin.sum_univ_four, leviCivita4,
        hh_sym z hz 1 0, hh_sym z hz 2 0, hh_sym z hz 3 0,
        hh_sym z hz 1 3, hh_sym z hz 2 3,
        hp_sym 1 0 1, hp_sym 1 0 2, hp_sym 1 0 3,
        hp_sym 2 0 1, hp_sym 2 0 2, hp_sym 2 0 3,
        (hp03_h z hz 0 0).1, (hp03_h z hz 0 0).2,
        (hp03_h z hz 1 0).1, (hp03_h z hz 1 0).2,
        (hp03_h z hz 2 0).1, (hp03_h z hz 2 0).2,
        (hp03_h z hz 3 0).1, (hp03_h z hz 3 0).2]
      norm_num
      have hdiff0 :
          h₀ z 0 0 * (pderiv4 1 α₂ z - pderiv4 2 α₁ z) +
          h₀ z 0 3 * (pderiv4 1 γ₂ z - pderiv4 2 γ₁ z) =
          (pderiv4 1 (fun y => h₀ y 0 2) z - pderiv4 2 (fun y => h₀ y 0 1) z) -
          (pderiv4 1 (fun y => h₀ y 0 0) z * α₂ z - pderiv4 2 (fun y => h₀ y 0 0) z * α₁ z) -
          (pderiv4 1 (fun y => h₀ y 0 3) z * γ₂ z - pderiv4 2 (fun y => h₀ y 0 3) z * γ₁ z) := by
        linarith [hd_02, hd_01]
      rw [hdiff0]
      dsimp only [α₁, α₂, γ₁, γ₂]
      field_simp [hw]
      rw [hW_eq z]
      ring
    have hP3_exp :
        papapetrouFourForm4 e₀ e₃ e₃ h₀ z =
          -W z * (h₀ z 0 3 * (pderiv4 1 α₂ z - pderiv4 2 α₁ z) +
                  h₀ z 3 3 * (pderiv4 1 γ₂ z - pderiv4 2 γ₁ z)) := by
      unfold papapetrouFourForm4
      simp_rw [mul_assoc]
      rw [sum_perm_fin4_eq_sum_leviCivita4
        (fun a b c d =>
          covectorLower4 h₀ e₀ z a * (covectorLower4 h₀ e₃ z b * covDerivCovec4 h₀ e₃ z c d))]
      simp_rw [covDerivCovec4_killing_eq_half_curl hh₀ he₃_kill hz, hlow0, hlow3]
      simp only [Fin.sum_univ_four, leviCivita4,
        hh_sym z hz 1 0, hh_sym z hz 2 0, hh_sym z hz 3 0,
        hh_sym z hz 1 3, hh_sym z hz 2 3,
        hp_sym 1 3 1, hp_sym 1 3 2, hp_sym 2 3 1, hp_sym 2 3 2,
        (hp03_h z hz 0 3).1, (hp03_h z hz 0 3).2,
        (hp03_h z hz 1 3).1, (hp03_h z hz 1 3).2,
        (hp03_h z hz 2 3).1, (hp03_h z hz 2 3).2,
        (hp03_h z hz 3 3).1, (hp03_h z hz 3 3).2]
      norm_num
      have hdiff3 :
          h₀ z 0 3 * (pderiv4 1 α₂ z - pderiv4 2 α₁ z) +
          h₀ z 3 3 * (pderiv4 1 γ₂ z - pderiv4 2 γ₁ z) =
          (pderiv4 1 (fun y => h₀ y 3 2) z - pderiv4 2 (fun y => h₀ y 3 1) z) -
          (pderiv4 1 (fun y => h₀ y 0 3) z * α₂ z - pderiv4 2 (fun y => h₀ y 0 3) z * α₁ z) -
          (pderiv4 1 (fun y => h₀ y 3 3) z * γ₂ z - pderiv4 2 (fun y => h₀ y 3 3) z * γ₁ z) := by
        linarith [hd_32, hd_31]
      rw [hdiff3]
      dsimp only [α₁, α₂, γ₁, γ₂]
      field_simp [hw]
      rw [hW_eq z]
      ring
    let ca := pderiv4 1 α₂ z - pderiv4 2 α₁ z
    let cg := pderiv4 1 γ₂ z - pderiv4 2 γ₁ z
    have hsys0 : h₀ z 0 0 * ca + h₀ z 0 3 * cg = 0 := by
      have h0 := hP0 z hz
      rw [hP0_exp] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hw)
    have hsys3 : h₀ z 0 3 * ca + h₀ z 3 3 * cg = 0 := by
      have h3 := hP3 z hz
      rw [hP3_exp] at h3
      exact (mul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr hw)
    have hca0 : ca = 0 := by
      apply mul_left_cancel₀ hw
      rw [mul_zero, hW_eq z]
      linear_combination h₀ z 0 3 * hsys3 - h₀ z 3 3 * hsys0
    have hcg0 : cg = 0 := by
      apply mul_left_cancel₀ hw
      rw [mul_zero, hW_eq z]
      linear_combination h₀ z 0 3 * hsys0 - h₀ z 0 0 * hsys3
    exact ⟨by dsimp [ca] at hca0; linarith, by dsimp [cg] at hcg0; linarith⟩
  -- Integrate `(α₁, α₂)` and `(γ₁, γ₂)` on `B` via `poincare12_on_openBox4`:
  obtain ⟨τ, hτ_cd, hτ_0, hτ_ind, hp_τ⟩ :=
    poincare12_on_openBox4 hδ hα₁_cd hα₂_cd hα₁_ind hα₂_ind fun z hz => (hclosed_αγ z hz).1
  obtain ⟨χ, hχ_cd, hχ_0, hχ_ind, hp_χ⟩ :=
    poincare12_on_openBox4 hδ hγ₁_cd hγ₂_cd hγ₁_ind hγ₂_ind fun z hz => (hclosed_αγ z hz).2
  refine ⟨τ, χ, hτ_cd, hχ_cd, hτ_0, hχ_0,
    fun z₁ hz₁ z₂ hz₂ h1 h2 => ⟨hτ_ind z₁ hz₁ z₂ hz₂ h1 h2, hχ_ind z₁ hz₁ z₂ hz₂ h1 h2⟩,
    fun z hz A hA => ?_⟩
  rcases hA with rfl | rfl
  · rw [(hp_τ z hz).1, (hp_χ z hz).1]; exact hlin1 z hz
  · rw [(hp_τ z hz).2, (hp_χ z hz).2]; exact hlin2 z hz
/-- On `openBox4 δ`, vanishing of `pderiv4 0 F` and `pderiv4 3 F` implies that a `C^1` function `F`
depends only on `(z 1, z 2)`. -/
private lemma indep12_of_pderiv4_03_zero_on_openBox4 {δ : ℝ} {F : Vec4 → ℝ}
    (hF_cd : ContDiffOn ℝ 1 F (openBox4 δ))
    (hp0 : ∀ z ∈ openBox4 δ, pderiv4 0 F z = 0)
    (hp3 : ∀ z ∈ openBox4 δ, pderiv4 3 F z = 0)
    {z₁ z₂ : Vec4} (hz₁ : z₁ ∈ openBox4 δ) (hz₂ : z₂ ∈ openBox4 δ)
    (h1 : z₁ 1 = z₂ 1) (h2 : z₁ 2 = z₂ 2) :
    F z₁ = F z₂ := by
  let B := openBox4 δ
  have hB_open : IsOpen B := isOpen_openBox4 δ
  have hF_d : ∀ z ∈ B, DifferentiableAt ℝ F z := fun z hz =>
    (hF_cd.contDiffAt (hB_open.mem_nhds hz)).differentiableAt one_ne_zero
  -- Move along coordinate `0`:
  let γ₀ : ℝ → Vec4 := fun t => ![t, z₁ 1, z₁ 2, z₁ 3]
  have hγ₀_mem : ∀ t ∈ Set.uIcc (z₁ 0) (z₂ 0), γ₀ t ∈ B := by
    intro t ht μ
    fin_cases μ
    · dsimp [γ₀]
      rw [Set.mem_uIcc] at ht
      have h10 := hz₁ 0; have h20 := hz₂ 0
      rw [abs_lt] at h10 h20 ⊢
      rcases ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
    · simpa [γ₀] using hz₁ 1
    · simpa [γ₀] using hz₁ 2
    · simpa [γ₀] using hz₁ 3
  have hγ₀_hd : ∀ t ∈ Set.uIcc (z₁ 0) (z₂ 0), HasDerivAt (fun r => F (γ₀ r)) 0 t := by
    intro t ht
    have hm := hγ₀_mem t ht
    have hcurve : ∀ μ : Fin 4, HasDerivAt (fun r => γ₀ r μ) (basisVec4 0 μ) t := by
      intro μ; fin_cases μ
      · simpa [γ₀, basisVec4] using hasDerivAt_id' t
      · simpa [γ₀, basisVec4] using hasDerivAt_const t (z₁ 1)
      · simpa [γ₀, basisVec4] using hasDerivAt_const t (z₁ 2)
      · simpa [γ₀, basisVec4] using hasDerivAt_const t (z₁ 3)
    have hc := hasDerivAt_comp_vec4_curve (hF_d _ hm) hcurve
    have hsum : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ F (γ₀ t)) = 0 := by
      simp [basisVec4_apply, hp0 _ hm]
    rwa [hsum] at hc
  have hstep0 : F (γ₀ (z₂ 0)) = F (γ₀ (z₁ 0)) := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ₀_hd
      (continuous_const.intervalIntegrable _ _)
    simp only [intervalIntegral.integral_const, smul_zero] at hint
    linarith
  -- Move along coordinate `3`:
  let γ₃ : ℝ → Vec4 := fun s => ![z₂ 0, z₁ 1, z₁ 2, s]
  have hγ₃_mem : ∀ s ∈ Set.uIcc (z₁ 3) (z₂ 3), γ₃ s ∈ B := by
    intro s hs μ
    fin_cases μ
    · simpa [γ₃] using hz₂ 0
    · simpa [γ₃] using hz₁ 1
    · simpa [γ₃] using hz₁ 2
    · dsimp [γ₃]
      rw [Set.mem_uIcc] at hs
      have h13 := hz₁ 3; have h23 := hz₂ 3
      rw [abs_lt] at h13 h23 ⊢
      rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
  have hγ₃_hd : ∀ s ∈ Set.uIcc (z₁ 3) (z₂ 3), HasDerivAt (fun r => F (γ₃ r)) 0 s := by
    intro s hs
    have hm := hγ₃_mem s hs
    have hcurve : ∀ μ : Fin 4, HasDerivAt (fun r => γ₃ r μ) (basisVec4 3 μ) s := by
      intro μ; fin_cases μ
      · simpa [γ₃, basisVec4] using hasDerivAt_const s (z₂ 0)
      · simpa [γ₃, basisVec4] using hasDerivAt_const s (z₁ 1)
      · simpa [γ₃, basisVec4] using hasDerivAt_const s (z₁ 2)
      · simpa [γ₃, basisVec4] using hasDerivAt_id' s
    have hc := hasDerivAt_comp_vec4_curve (hF_d _ hm) hcurve
    have hsum : (∑ μ : Fin 4, basisVec4 3 μ * pderiv4 μ F (γ₃ s)) = 0 := by
      simp [basisVec4_apply, hp3 _ hm]
    rwa [hsum] at hc
  have hstep3 : F (γ₃ (z₂ 3)) = F (γ₃ (z₁ 3)) := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ₃_hd
      (continuous_const.intervalIntegrable _ _)
    simp only [intervalIntegral.integral_const, smul_zero] at hint
    linarith
  have heq_z1 : γ₀ (z₁ 0) = z₁ := by ext μ; fin_cases μ <;> rfl
  have heq_mid : γ₀ (z₂ 0) = γ₃ (z₁ 3) := by ext μ; fin_cases μ <;> rfl
  have heq_z2 : γ₃ (z₂ 3) = z₂ := by ext μ; fin_cases μ <;> simp [γ₃, h1, h2]
  rw [← heq_z1, ← hstep0, heq_mid, ← hstep3, heq_z2]
/-- **Off-Axis Vacuum Closedness of `weylConjugateOneForm4`**:
on any open vacuum domain `U ⊆ ℝ⁴` (`Ric(g) = 0`) carrying `stationaryVec4 = ∂_0` and a commuting
effective `2π`-periodic Killing flow `(Z, Φ_Z)` satisfying Papapetrou–Carter circularity, at every
point `x₀ ∈ U` with `0 < orbitAreaInvariant4 stationaryVec4 Z g x₀` we have
`pderiv4 a (weylConjugateOneForm4 g stationaryVec4 Z · b) x₀ =
 pderiv4 b (weylConjugateOneForm4 g stationaryVec4 Z · a) x₀`
for all `a, b : Fin 4`. -/
theorem pderiv4_weylConjugateOneForm4_comm_of_vacuum
    {g : Sym2Field4} {U : Set Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g U)
    (hT_kill : IsKillingField4 stationaryVec4 g U)
    {Z : VecField4} {Φ_Z : ℝ → Vec4 → Vec4}
    (hflow : IsEffectivePeriodicKillingFlow4 Z Φ_Z g U)
    (hcirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z g U)
    {x₀ : Vec4} (hx₀ : x₀ ∈ U)
    (hW0 : 0 < orbitAreaInvariant4 stationaryVec4 Z g x₀)
    (a b : Fin 4) :
    pderiv4 a (fun x => weylConjugateOneForm4 g stationaryVec4 Z x b) x₀ =
      pderiv4 b (fun x => weylConjugateOneForm4 g stationaryVec4 Z x a) x₀ := by
  have hU_open : IsOpen U := hvac.open_domain
  -- 1. Choose transverse standard spatial basis vectors `(v₁, v₂)` from `0 < W[T, Z](x₀)`:
  have hZ_sp_ne : Z x₀ 1 ≠ 0 ∨ Z x₀ 2 ≠ 0 ∨ Z x₀ 3 ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hall
    have hZ_colin : Z x₀ = (Z x₀ 0) • stationaryVec4 x₀ := by
      ext μ; fin_cases μ <;> simp [stationaryVec4, basisVec4, h1, h2, h3]
    have hW_zero : orbitAreaInvariant4 stationaryVec4 Z g x₀ = 0 := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      rw [hZ_colin]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    linarith [hW0]
  obtain ⟨v₁, v₂, hdet_frame_ne⟩ :
      ∃ v₁ v₂ : Vec4,
        (Matrix.of fun μ c : Fin 4 =>
          match c with
          | 0 => basisVec4 0 μ
          | 1 => v₁ μ
          | 2 => v₂ μ
          | 3 => Z x₀ μ).det ≠ 0 := by
    rcases hZ_sp_ne with h1 | h2 | h3
    · refine ⟨basisVec4 2, basisVec4 3, ?_⟩
      rw [det_fin4_expand]
      simp [basisVec4_apply, h1]
    · refine ⟨basisVec4 1, basisVec4 3, ?_⟩
      rw [det_fin4_expand]
      simp [basisVec4_apply, h2]
    · refine ⟨basisVec4 1, basisVec4 2, ?_⟩
      rw [det_fin4_expand]
      simp [basisVec4_apply, h3]
  -- 2. Raw commuting-flow chart `Ψ_raw(y) = stationaryFlow4 (y 0) (Φ_Z (y 3) (x₀ + y 1 • v₁ + y 2 • v₂))`:
  let p_plane : Vec4 → Vec4 := fun y => x₀ + (y 1) • v₁ + (y 2) • v₂
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p_plane :=
    (contDiff_const.add (((coordCLM4 1).contDiff).smul contDiff_const)).add
      (((coordCLM4 2).contDiff).smul contDiff_const)
  have hp_0 : p_plane 0 = x₀ := by
    change x₀ + ((0 : Vec4) 1) • v₁ + ((0 : Vec4) 2) • v₂ = x₀
    simp
  have hp_open : IsOpen (p_plane ⁻¹' U) := hU_open.preimage hp_cd.continuous
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hp_open 0 (by simpa [hp_0] using hx₀)
  let δ₀ : ℝ := r₀ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hr₀_pos
  let B₀ := openBox4 δ₀
  have hB₀_open : IsOpen B₀ := isOpen_openBox4 δ₀
  have h0_B₀ : (0 : Vec4) ∈ B₀ := zero_mem_openBox4 hδ₀_pos
  have hp_maps_B₀ : MapsTo p_plane B₀ U := by
    intro y hy
    apply hr₀_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]
    intro μ
    simpa [δ₀] using lt_trans (hy μ) (half_lt_self hr₀_pos)
  let Ψ_raw : Vec4 → Vec4 := fun y => stationaryFlow4 (y 0) (Φ_Z (y 3) (p_plane y))
  have hΨ_raw_eq_add : ∀ y : Vec4,
      Ψ_raw y = Φ_Z (y 3) (p_plane y) + (y 0) • basisVec4 0 :=
    fun y => stationaryFlow4_eq_add_smul (y 0) _
  have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => Φ_Z q.1 q.2) ((Set.univ : Set ℝ) ×ˢ U) :=
    contDiffOn_pi.mpr fun μ => hflow.flow_smooth μ
  have hΨ_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_raw B₀ := by
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => Φ_Z (y 3) (p_plane y)) B₀ := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => Φ_Z q.1 q.2) ∘ fun y : Vec4 => (y 3, p_plane y)) B₀
      exact hΦ_joint_cd.comp
        ((coordCLM4 3).contDiff.contDiffOn.prodMk hp_cd.contDiffOn)
        fun y hy => ⟨trivial, hp_maps_B₀ hy⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (y 0) • basisVec4 0) B₀ :=
      (coordCLM4 0).contDiff.contDiffOn.smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun y _ => hΨ_raw_eq_add y
  have hΨ_raw_0 : Ψ_raw 0 = x₀ := by
    rw [hΨ_raw_eq_add, hp_0]
    have h03 : (0 : Vec4) 3 = 0 := rfl
    have h00 : (0 : Vec4) 0 = 0 := rfl
    rw [h03, h00, zero_smul, add_zero, hflow.flow_zero x₀ hx₀]
  -- Evaluate `jacobianMat4 Ψ_raw 0` and pushforwards along `0` and `3`:
  let e₀ : VecField4 := fun _ => basisVec4 0
  let e₃ : VecField4 := fun _ => basisVec4 3
  have hpush_raw0 : ∀ y ∈ B₀,
      (jacobianMat4 Ψ_raw y).mulVec (e₀ y) = stationaryVec4 (Ψ_raw y) := by
    intro y hy
    have hd : DifferentiableAt ℝ Ψ_raw y :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Ψ_raw y).mulVec (e₀ y) = fderiv ℝ Ψ_raw y (basisVec4 0) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hd μ 0]
      simp [e₀, Matrix.mulVec, dotProduct]
    rw [hmv]
    have hl : HasDerivAt (fun t : ℝ => Ψ_raw (y + t • basisVec4 0))
        (fderiv ℝ Ψ_raw y (basisVec4 0)) 0 := by
      have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw y) (y + (0 : ℝ) • basisVec4 0) := by
        simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 y 0 0)
    have heq : (fun t : ℝ => Ψ_raw (y + t • basisVec4 0)) =
        fun t : ℝ => Ψ_raw y + t • basisVec4 0 := by
      ext t μ; rw [hΨ_raw_eq_add, hΨ_raw_eq_add]
      have hp_eq : p_plane (y + t • basisVec4 0) = p_plane y := by
        dsimp [p_plane]; simp
      have hc0 : (y + t • basisVec4 0) 0 = y 0 + t := by simp [basisVec4]
      have hc3 : (y + t • basisVec4 0) 3 = y 3 := by simp [basisVec4]
      fin_cases μ <;> simp [hp_eq, hc0, hc3, basisVec4, add_assoc]
    rw [heq] at hl
    have hr : HasDerivAt (fun t : ℝ => Ψ_raw y + t • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 0)).const_add (Ψ_raw y)
    exact hl.unique hr
  have hpush_raw3 : ∀ y ∈ B₀, Ψ_raw y ∈ U →
      (jacobianMat4 Ψ_raw y).mulVec (e₃ y) = Z (Ψ_raw y) := by
    intro y hy hΨy_U
    have hd : DifferentiableAt ℝ Ψ_raw y :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hmv : (jacobianMat4 Ψ_raw y).mulVec (e₃ y) = fderiv ℝ Ψ_raw y (basisVec4 3) := by
      ext μ; rw [← jacobianMat4_eq_fderiv_apply hd μ 3]
      simp [e₃, Matrix.mulVec, dotProduct]
    rw [hmv]
    have hl : HasDerivAt (fun t : ℝ => Ψ_raw (y + t • basisVec4 3))
        (fderiv ℝ Ψ_raw y (basisVec4 3)) 0 := by
      have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw y) (y + (0 : ℝ) • basisVec4 3) := by
        simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 y 3 0)
    have hpy_U : p_plane y ∈ U := hp_maps_B₀ hy
    have hz_U : Φ_Z (y 3) (p_plane y) ∈ U := hflow.flow_maps (y 3) _ hpy_U
    have heq : (fun t : ℝ => Ψ_raw (y + t • basisVec4 3)) =
        fun t : ℝ => Φ_Z t (Ψ_raw y) := by
      ext t μ
      dsimp only [Ψ_raw]
      have hp_eq : p_plane (y + t • basisVec4 3) = p_plane y := by
        dsimp [p_plane]; simp
      have hc0 : (y + t • basisVec4 3) 0 = y 0 := by simp [basisVec4]
      have hc3 : (y + t • basisVec4 3) 3 = t + y 3 := by simp [basisVec4]; ring
      rw [hp_eq, hc0, hc3, hflow.flow_add t (y 3) _ hpy_U,
          ← hflow.flow_stationary t (y 0) _ hz_U]
    rw [heq] at hl
    have hr : HasDerivAt (fun t : ℝ => Φ_Z t (Ψ_raw y)) (Z (Ψ_raw y)) 0 := by
      apply hasDerivAt_vec4_of_coords
      intro μ
      have hd_μ : DifferentiableAt ℝ (fun q : ℝ × Vec4 => Φ_Z q.1 q.2 μ) (0, Ψ_raw y) :=
        (((hflow.flow_smooth μ).contDiffAt
          ((isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hΨy_U⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasDerivAt (fun t : ℝ => (t, Ψ_raw y)) ((1 : ℝ), (0 : Vec4)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (Ψ_raw y))
      have hd1 := hd_μ.hasFDerivAt.comp_hasDerivAt 0 hin
      change HasDerivAt (fun t : ℝ => Φ_Z t (Ψ_raw y) μ) _ 0 at hd1
      have hd2 := hflow.flow_generator (Ψ_raw y) hΨy_U μ
      rwa [← hd1.deriv, hd2] at hd1
    exact hl.unique hr
  have hJ_raw0 : jacobianMat4 Ψ_raw 0 =
      Matrix.of fun μ c : Fin 4 =>
        match c with
        | 0 => basisVec4 0 μ
        | 1 => v₁ μ
        | 2 => v₂ μ
        | 3 => Z x₀ μ := by
    have hd0 : DifferentiableAt ℝ Ψ_raw 0 :=
      ((hΨ_raw_cd.contDiffAt (hB₀_open.mem_nhds h0_B₀)).of_le (by simp)).differentiableAt
        one_ne_zero
    ext μ c
    fin_cases c
    · have h0 := congr_fun (hpush_raw0 0 h0_B₀) μ
      simpa [e₀, Matrix.mulVec, dotProduct, stationaryVec4, Matrix.of_apply] using h0
    · dsimp
      rw [jacobianMat4_eq_fderiv_apply hd0 μ 1]
      have hl : HasDerivAt (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 1))
          (fderiv ℝ Ψ_raw 0 (basisVec4 1)) 0 := by
        have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw 0) ((0 : Vec4) + (0 : ℝ) • basisVec4 1) := by
          simp only [zero_smul, add_zero]; exact hd0.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 1 0)
      have hrc : Continuous (fun t : ℝ => (0 : Vec4) + t • basisVec4 1) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun t : ℝ => (0 : Vec4) + t • basisVec4 1) ⁻¹' B₀ ∈ nhds (0 : ℝ) :=
        hrc.continuousAt.preimage_mem_nhds (hB₀_open.mem_nhds (by simpa using h0_B₀))
      have hev : (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 1)) =ᶠ[nhds 0]
          fun t : ℝ => x₀ + t • v₁ := by
        filter_upwards [hpre] with t ht
        rw [hΨ_raw_eq_add]
        have hp_t : p_plane ((0 : Vec4) + t • basisVec4 1) = x₀ + t • v₁ := by
          dsimp [p_plane]; simp
        have hc0 : ((0 : Vec4) + t • basisVec4 1) 0 = 0 := by simp [basisVec4]
        have hc3 : ((0 : Vec4) + t • basisVec4 1) 3 = 0 := by simp [basisVec4]
        rw [hc0, hc3, zero_smul, add_zero, hflow.flow_zero _ (hp_maps_B₀ ht), hp_t]
      have hr : HasDerivAt (fun t : ℝ => x₀ + t • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add x₀
      rw [(hl.congr_of_eventuallyEq hev.symm).unique hr]
    · dsimp
      rw [jacobianMat4_eq_fderiv_apply hd0 μ 2]
      have hl : HasDerivAt (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 2))
          (fderiv ℝ Ψ_raw 0 (basisVec4 2)) 0 := by
        have hat : HasFDerivAt Ψ_raw (fderiv ℝ Ψ_raw 0) ((0 : Vec4) + (0 : ℝ) • basisVec4 2) := by
          simp only [zero_smul, add_zero]; exact hd0.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 0 2 0)
      have hrc : Continuous (fun t : ℝ => (0 : Vec4) + t • basisVec4 2) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre : (fun t : ℝ => (0 : Vec4) + t • basisVec4 2) ⁻¹' B₀ ∈ nhds (0 : ℝ) :=
        hrc.continuousAt.preimage_mem_nhds (hB₀_open.mem_nhds (by simpa using h0_B₀))
      have hev : (fun t : ℝ => Ψ_raw ((0 : Vec4) + t • basisVec4 2)) =ᶠ[nhds 0]
          fun t : ℝ => x₀ + t • v₂ := by
        filter_upwards [hpre] with t ht
        rw [hΨ_raw_eq_add]
        have hp_t : p_plane ((0 : Vec4) + t • basisVec4 2) = x₀ + t • v₂ := by
          dsimp [p_plane]; simp
        have hc0 : ((0 : Vec4) + t • basisVec4 2) 0 = 0 := by simp [basisVec4]
        have hc3 : ((0 : Vec4) + t • basisVec4 2) 3 = 0 := by simp [basisVec4]
        rw [hc0, hc3, zero_smul, add_zero, hflow.flow_zero _ (hp_maps_B₀ ht), hp_t]
      have hr : HasDerivAt (fun t : ℝ => x₀ + t • v₂) v₂ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₂).const_add x₀
      rw [(hl.congr_of_eventuallyEq hev.symm).unique hr]
    · have h3 := congr_fun (hpush_raw3 0 h0_B₀ (by rwa [hΨ_raw_0])) μ
      rw [← hΨ_raw_0]
      simpa [e₃, Matrix.mulVec, dotProduct, Matrix.of_apply] using h3
  -- 3. Shrink to `B₁ = openBox4 δ₁ ⊆ B₀` where `Ψ_raw y ∈ U`, `det(DΨ_raw y) ≠ 0`, and `0 < W_{h₀}(y)`:
  let h₀ : Sym2Field4 := pullbackSym2_4 Ψ_raw g
  have hWh₀_0 : orbitAreaInvariant4 e₀ e₃ h₀ 0 =
      orbitAreaInvariant4 stationaryVec4 Z g x₀ := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 h₀
    rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
        bilinForm4_pullback_mulVec_eq,
        hpush_raw0 0 h0_B₀, hpush_raw3 0 h0_B₀ (by rwa [hΨ_raw_0]), hΨ_raw_0]
  let U_pre1 : Set Vec4 := B₀ ∩ Ψ_raw ⁻¹' U
  have hU_pre1_open : IsOpen U_pre1 :=
    hΨ_raw_cd.continuousOn.isOpen_inter_preimage hB₀_open hU_open
  have h0_pre1 : (0 : Vec4) ∈ U_pre1 := ⟨h0_B₀, by simpa [hΨ_raw_0] using hx₀⟩
  have hJ_raw_cd : ∀ m d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacobianMat4 Ψ_raw y m d) B₀ :=
    fun m d => contDiffOn_pderiv4_top d hB₀_open ((coordCLM4 m).contDiff.comp_contDiffOn hΨ_raw_cd)
  have hdet_raw_cont : ContinuousOn (fun y => (jacobianMat4 Ψ_raw y).det) B₀ := by
    intro y hy
    exact (contDiffAt_matrix_det4 (n := 1) fun m d =>
      ((hJ_raw_cd m d).contDiffAt (hB₀_open.mem_nhds hy)).of_le
        (by simp)).continuousAt.continuousWithinAt
  have hh₀_cd_pre1 : ∀ m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h₀ y m n) U_pre1 := by
    intro m n
    have hfn : (fun y => h₀ y m n) = fun y =>
        ∑ p : Fin 4, ∑ q : Fin 4,
          jacobianMat4 Ψ_raw y p m * g (Ψ_raw y) p q * jacobianMat4 Ψ_raw y q n := by
      ext y; exact pullbackSym2_4_apply Ψ_raw g y m n
    rw [hfn]
    exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (((hJ_raw_cd p m).mono Set.inter_subset_left).mul
        ((hvac.smooth p q).comp (hΨ_raw_cd.mono Set.inter_subset_left)
          (fun _ hy => hy.2))).mul ((hJ_raw_cd q n).mono Set.inter_subset_left)
  have hWh₀_cont : ContinuousOn (orbitAreaInvariant4 e₀ e₃ h₀) U_pre1 := by
    have hfn : orbitAreaInvariant4 e₀ e₃ h₀ = fun y =>
        (h₀ y 0 3) ^ 2 - h₀ y 0 0 * h₀ y 3 3 := by
      ext y; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 e₀ e₃
      simp [basisVec4_apply]
    rw [hfn]
    exact (((hh₀_cd_pre1 0 3).pow 2).sub ((hh₀_cd_pre1 0 0).mul (hh₀_cd_pre1 3 3))).continuousOn
  let U_good1 : Set Vec4 :=
    {y ∈ U_pre1 | (jacobianMat4 Ψ_raw y).det ≠ 0} ∩
    {y ∈ U_pre1 | 0 < orbitAreaInvariant4 e₀ e₃ h₀ y}
  have hU_good1_open : IsOpen U_good1 :=
    ((hdet_raw_cont.mono Set.inter_subset_left).isOpen_inter_preimage hU_pre1_open
      isOpen_compl_singleton).inter
      (hWh₀_cont.isOpen_inter_preimage hU_pre1_open isOpen_Ioi)
  have h0_good1 : (0 : Vec4) ∈ U_good1 :=
    ⟨⟨h0_pre1, by rwa [hJ_raw0]⟩, ⟨h0_pre1, by rwa [hWh₀_0]⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_good1_open 0 h0_good1
  let δ₁ : ℝ := min δ₀ (r₁ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (half_pos hr₁_pos)
  let B₁ := openBox4 δ₁
  have hB₁_open : IsOpen B₁ := isOpen_openBox4 δ₁
  have h0_B₁ : (0 : Vec4) ∈ B₁ := zero_mem_openBox4 hδ₁_pos
  have hB₁_sub_good1 : B₁ ⊆ U_good1 := by
    intro y hy
    apply hr₁_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr₁_pos]
    intro μ
    simpa using lt_of_lt_of_le (hy μ)
      ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₁_pos)))
  have hB₁_sub_B₀ : B₁ ⊆ B₀ := fun y hy => (hB₁_sub_good1 hy).1.1.1
  have hΨ_maps_B₁ : MapsTo Ψ_raw B₁ U := fun y hy => (hB₁_sub_good1 hy).1.1.2
  have hJ_raw_unit : ∀ y ∈ B₁, IsUnit (jacobianMat4 Ψ_raw y).det :=
    fun y hy => isUnit_iff_ne_zero.mpr (hB₁_sub_good1 hy).1.2
  have hWh₀_pos_B₁ : ∀ y ∈ B₁, 0 < orbitAreaInvariant4 e₀ e₃ h₀ y :=
    fun y hy => (hB₁_sub_good1 hy).2.2
  have hh₀_lor : IsSmoothLorentzianMetric4 h₀ B₁ :=
    isSmoothLorentzianMetric4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit
  have he₀_kill_B₁ : IsKillingField4 e₀ h₀ B₁ :=
    isKillingField4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4 hT_kill
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun y hy => hpush_raw0 y (hB₁_sub_B₀ hy))
  have he₃_kill_B₁ : IsKillingField4 e₃ h₀ B₁ :=
    isKillingField4_pullback_on hB₁_open hvac.toIsSmoothLorentzianMetric4 hflow.killing
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun y hy => hpush_raw3 y (hB₁_sub_B₀ hy) (hΨ_maps_B₁ hy))
  have hh₀_indep : ∀ z₁ ∈ B₁, ∀ z₂ ∈ B₁, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h₀ z₁ = h₀ z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    ext m n
    have h1_le : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    refine indep12_of_pderiv4_03_zero_on_openBox4 ((hh₀_lor.smooth m n).of_le h1_le)
      (fun z hz => ?_) (fun z hz => ?_) hz₁ hz₂ h1 h2
    · have hk := he₀_kill_B₁.killing z hz m n
      unfold lieDerivMetric4 e₀ at hk
      simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul] at hk
      linarith
    · have hk := he₃_kill_B₁.killing z hz m n
      unfold lieDerivMetric4 e₃ at hk
      simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
        Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul] at hk
      linarith
  have hP0_B₁ : ∀ y ∈ B₁, papapetrouFourForm4 e₀ e₃ e₀ h₀ y = 0 := by
    intro y hy
    have hΨy : Ψ_raw y ∈ U := hΨ_maps_B₁ hy
    obtain ⟨hp_dst, _⟩ := papapetrouFourForm4_eq_twist_contractions
      (T := stationaryVec4) (Z := Z) (hvac.lorentzian _ hΨy)
    rw [(hcirc _ hΨy).1] at hp_dst
    have hsdet_ne : Real.sqrt (-(g (Ψ_raw y)).det) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian _ hΨy).det_neg))
    have hZωT : (∑ σ : Fin 4, Z (Ψ_raw y) σ * twistOneForm4 g stationaryVec4 (Ψ_raw y) σ) = 0 :=
      (mul_eq_zero.mp hp_dst.symm).resolve_left hsdet_ne
    have hpb := pullback_twistOneForm4_on_open (X_src := e₀) hB₁_open
      hvac.toIsSmoothLorentzianMetric4 hT_kill
      (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit (fun _ => contDiffOn_const)
      (fun w hw => hpush_raw0 w (hB₁_sub_B₀ hw)) hy 3
    dsimp only [] at hpb
    have hJ3 : ∀ σ : Fin 4, jacobianMat4 Ψ_raw y σ 3 = Z (Ψ_raw y) σ := by
      intro σ
      have := congr_fun (hpush_raw3 y (hB₁_sub_B₀ hy) hΨy) σ
      simpa [e₃, Matrix.mulVec, dotProduct] using this
    simp_rw [hJ3] at hpb
    rw [hZωT] at hpb
    have hsgn_ne : (jacobianMat4 Ψ_raw y).det / |(jacobianMat4 Ψ_raw y).det| ≠ 0 :=
      div_ne_zero (hJ_raw_unit y hy).ne_zero (abs_ne_zero.mpr (hJ_raw_unit y hy).ne_zero)
    have htw3 : twistOneForm4 h₀ e₀ y 3 = 0 := (mul_eq_zero.mp hpb.symm).resolve_left hsgn_ne
    rw [(papapetrouFourForm4_eq_twist_contractions (T := e₀) (Z := e₃)
      (hh₀_lor.lorentzian y hy)).1]
    have hsum : (∑ σ : Fin 4, e₃ y σ * twistOneForm4 h₀ e₀ y σ) = twistOneForm4 h₀ e₀ y 3 := by
      simp [e₃, basisVec4_apply]
    rw [hsum, htw3, mul_zero]
  have hP3_B₁ : ∀ y ∈ B₁, papapetrouFourForm4 e₀ e₃ e₃ h₀ y = 0 := by
    intro y hy
    have hΨy : Ψ_raw y ∈ U := hΨ_maps_B₁ hy
    obtain ⟨_, hp_dst⟩ := papapetrouFourForm4_eq_twist_contractions
      (T := stationaryVec4) (Z := Z) (hvac.lorentzian _ hΨy)
    rw [(hcirc _ hΨy).2] at hp_dst
    have hsdet_ne : -Real.sqrt (-(g (Ψ_raw y)).det) ≠ 0 :=
      neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr (hvac.lorentzian _ hΨy).det_neg)))
    have hTωZ :
        (∑ σ : Fin 4, stationaryVec4 (Ψ_raw y) σ * twistOneForm4 g Z (Ψ_raw y) σ) = 0 :=
      (mul_eq_zero.mp hp_dst.symm).resolve_left hsdet_ne
    have hpb := pullback_twistOneForm4_on_open (X_src := e₃) hB₁_open
      hvac.toIsSmoothLorentzianMetric4
      hflow.killing (hΨ_raw_cd.mono hB₁_sub_B₀) hΨ_maps_B₁ hJ_raw_unit
      (fun _ => contDiffOn_const) (fun w hw => hpush_raw3 w (hB₁_sub_B₀ hw) (hΨ_maps_B₁ hw)) hy 0
    dsimp only [] at hpb
    have hJ0 : ∀ σ : Fin 4, jacobianMat4 Ψ_raw y σ 0 = stationaryVec4 (Ψ_raw y) σ := by
      intro σ
      have := congr_fun (hpush_raw0 y (hB₁_sub_B₀ hy)) σ
      simpa [e₀, Matrix.mulVec, dotProduct] using this
    simp_rw [hJ0] at hpb
    rw [hTωZ] at hpb
    have hsgn_ne : (jacobianMat4 Ψ_raw y).det / |(jacobianMat4 Ψ_raw y).det| ≠ 0 :=
      div_ne_zero (hJ_raw_unit y hy).ne_zero (abs_ne_zero.mpr (hJ_raw_unit y hy).ne_zero)
    have htw0 : twistOneForm4 h₀ e₃ y 0 = 0 := (mul_eq_zero.mp hpb.symm).resolve_left hsgn_ne
    rw [(papapetrouFourForm4_eq_twist_contractions (T := e₀) (Z := e₃)
      (hh₀_lor.lorentzian y hy)).2]
    have hsum : (∑ σ : Fin 4, e₀ y σ * twistOneForm4 h₀ e₃ y σ) = twistOneForm4 h₀ e₃ y 0 := by
      simp [e₀, basisVec4_apply]
    rw [hsum, htw0, mul_zero]
  -- 4. Block-diagonalize `h₀` via `S_shift(z) = ![z 0 - τ z, z 1, z 2, z 3 - χ z]`:
  obtain ⟨τ, χ, hτ_cd, hχ_cd, hτ_0, hχ_0, hτχ_ind, hτχ_orth⟩ :=
    papapetrou_circularity_closes_shift_forms4 hδ₁_pos hh₀_lor hh₀_indep hWh₀_pos_B₁ hP0_B₁ hP3_B₁
  let S_shift : Vec4 → Vec4 := fun z => ![z 0 - τ z, z 1, z 2, z 3 - χ z]
  have hS_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_shift B₁ := by
    rw [contDiffOn_pi]; intro μ; fin_cases μ
    · exact (coordCLM4 0).contDiff.contDiffOn.sub hτ_cd
    · exact (coordCLM4 1).contDiff.contDiffOn
    · exact (coordCLM4 2).contDiff.contDiffOn
    · exact (coordCLM4 3).contDiff.contDiffOn.sub hχ_cd
  have hS_0 : S_shift 0 = 0 := by
    ext μ; fin_cases μ <;> simp [S_shift, hτ_0, hχ_0]
  let U_pre2 : Set Vec4 := B₁ ∩ S_shift ⁻¹' B₁
  have hU_pre2_open : IsOpen U_pre2 :=
    hS_cd.continuousOn.isOpen_inter_preimage hB₁_open hB₁_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hU_pre2_open 0
    ⟨h0_B₁, by simpa [hS_0] using h0_B₁⟩
  let δ₂ : ℝ := min δ₁ (r₂ / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (half_pos hr₂_pos)
  let B₂ := openBox4 δ₂
  have hB₂_open : IsOpen B₂ := isOpen_openBox4 δ₂
  have h0_B₂ : (0 : Vec4) ∈ B₂ := zero_mem_openBox4 hδ₂_pos
  have hB₂_sub_pre2 : B₂ ⊆ U_pre2 := by
    intro z hz
    apply hr₂_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr₂_pos]; intro μ
    simpa using lt_of_lt_of_le (hz μ)
      ((min_le_right _ _).trans (le_of_lt (half_lt_self hr₂_pos)))
  have hB₂_sub_B₁ : B₂ ⊆ B₁ := fun z hz => (hB₂_sub_pre2 hz).1
  have hS_maps_B₂ : MapsTo S_shift B₂ B₁ := fun z hz => (hB₂_sub_pre2 hz).2
  have hτ_d : ∀ y ∈ B₁, DifferentiableAt ℝ τ y := fun y hy =>
    ((hτ_cd.contDiffAt (hB₁_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  have hχ_d : ∀ y ∈ B₁, DifferentiableAt ℝ χ y := fun y hy =>
    ((hχ_cd.contDiffAt (hB₁_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  have hp03_τ : ∀ y ∈ B₁, pderiv4 0 τ y = 0 ∧ pderiv4 3 τ y = 0 :=
    fun y hy => pderiv4_03_zero_of_indep12
      (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hy (hτ_d y hy)
  have hp03_χ : ∀ y ∈ B₁, pderiv4 0 χ y = 0 ∧ pderiv4 3 χ y = 0 :=
    fun y hy => pderiv4_03_zero_of_indep12
      (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hy (hχ_d y hy)
  have hJ_S : ∀ y ∈ B₁,
      jacobianMat4 S_shift y =
        !![1, -pderiv4 1 τ y, -pderiv4 2 τ y, 0;
           0,              1,              0, 0;
           0,              0,              1, 0;
           0, -pderiv4 1 χ y, -pderiv4 2 χ y, 1] := by
    intro y hy
    ext m c
    unfold jacobianMat4; simp only [Matrix.of_apply]
    fin_cases m
    · change pderiv4 c (fun w : Vec4 => w 0 - τ w) y = _
      rw [pderiv4_sub (differentiableAt_coord4 0 y) (hτ_d y hy) c, pderiv4_coord]
      fin_cases c <;> simp [(hp03_τ y hy).1, (hp03_τ y hy).2]
    · change pderiv4 c (fun w : Vec4 => w 1) y = _
      rw [pderiv4_coord]; fin_cases c <;> simp
    · change pderiv4 c (fun w : Vec4 => w 2) y = _
      rw [pderiv4_coord]; fin_cases c <;> simp
    · change pderiv4 c (fun w : Vec4 => w 3 - χ w) y = _
      rw [pderiv4_sub (differentiableAt_coord4 3 y) (hχ_d y hy) c, pderiv4_coord]
      fin_cases c <;> simp [(hp03_χ y hy).1, (hp03_χ y hy).2]
  have hJ_S_det1 : ∀ y ∈ B₁, (jacobianMat4 S_shift y).det = 1 := by
    intro y hy; rw [hJ_S y hy, det_fin4_expand]; simp
  let Ψ_circ : Vec4 → Vec4 := Ψ_raw ∘ S_shift
  have hΨ_circ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_circ B₂ :=
    (hΨ_raw_cd.mono hB₁_sub_B₀).comp (hS_cd.mono hB₂_sub_B₁) hS_maps_B₂
  have hΨ_circ_maps : MapsTo Ψ_circ B₂ U := hΨ_maps_B₁.comp hS_maps_B₂
  have hΨ_circ_0 : Ψ_circ 0 = x₀ := by dsimp [Ψ_circ]; rw [hS_0, hΨ_raw_0]
  have hJ_circ_mul : ∀ z ∈ B₂,
      jacobianMat4 Ψ_circ z = jacobianMat4 Ψ_raw (S_shift z) * jacobianMat4 S_shift z := by
    intro z hz
    have hSz_B₁ : S_shift z ∈ B₁ := hS_maps_B₂ hz
    have hSz_B₀ : S_shift z ∈ B₀ := hB₁_sub_B₀ hSz_B₁
    have hS_d : DifferentiableAt ℝ S_shift z :=
      (((hS_cd.mono hB₂_sub_B₁).contDiffAt (hB₂_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    ext m c
    have hΨm_d : DifferentiableAt ℝ (fun y => Ψ_raw y m) (S_shift z) :=
      ((((coordCLM4 m).contDiff.comp_contDiffOn hΨ_raw_cd).contDiffAt
        (hB₀_open.mem_nhds hSz_B₀)).of_le (by simp)).differentiableAt one_ne_zero
    unfold jacobianMat4
    simp only [Matrix.of_apply, Matrix.mul_apply]
    change pderiv4 c (fun w => Ψ_raw (S_shift w) m) z = _
    rw [pderiv4_comp_vec4 hΨm_d hS_d c]
    rfl
  have hJ_circ_unit : ∀ z ∈ B₂, IsUnit (jacobianMat4 Ψ_circ z).det := by
    intro z hz
    rw [hJ_circ_mul z hz, Matrix.det_mul, hJ_S_det1 z (hB₂_sub_B₁ hz), mul_one]
    exact hJ_raw_unit (S_shift z) (hS_maps_B₂ hz)
  have hpush_circ0 : ∀ z ∈ B₂,
      (jacobianMat4 Ψ_circ z).mulVec (e₀ z) = stationaryVec4 (Ψ_circ z) := by
    intro z hz
    rw [hJ_circ_mul z hz, ← Matrix.mulVec_mulVec]
    have hS0 : (jacobianMat4 S_shift z).mulVec (e₀ z) = e₀ (S_shift z) := by
      rw [hJ_S z (hB₂_sub_B₁ hz)]
      ext m; fin_cases m <;> simp [e₀, Matrix.mulVec, dotProduct]
    rw [hS0]
    exact hpush_raw0 (S_shift z) (hB₁_sub_B₀ (hS_maps_B₂ hz))
  have hpush_circ3 : ∀ z ∈ B₂,
      (jacobianMat4 Ψ_circ z).mulVec (e₃ z) = Z (Ψ_circ z) := by
    intro z hz
    rw [hJ_circ_mul z hz, ← Matrix.mulVec_mulVec]
    have hS3 : (jacobianMat4 S_shift z).mulVec (e₃ z) = e₃ (S_shift z) := by
      rw [hJ_S z (hB₂_sub_B₁ hz)]
      ext m; fin_cases m <;> simp [e₃, Matrix.mulVec, dotProduct]
    rw [hS3]
    exact hpush_raw3 (S_shift z) (hB₁_sub_B₀ (hS_maps_B₂ hz)) (hΨ_circ_maps hz)
  -- 5. Verify `h := pullbackSym2_4 Ψ_circ g` satisfies `blockDiag2x2_weyl_closed_of_ricci_zero4`:
  let h : Sym2Field4 := pullbackSym2_4 Ψ_circ g
  have hh_lor : IsSmoothLorentzianMetric4 h B₂ :=
    isSmoothLorentzianMetric4_pullback_on hB₂_open hvac.toIsSmoothLorentzianMetric4
      hΨ_circ_cd hΨ_circ_maps hJ_circ_unit
  have hh_eq_pbS : ∀ z ∈ B₂, h z = pullbackSym2_4 S_shift h₀ z := by
    intro z hz
    change (jacobianMat4 Ψ_circ z).transpose * g (Ψ_circ z) * jacobianMat4 Ψ_circ z =
      (jacobianMat4 S_shift z).transpose *
        ((jacobianMat4 Ψ_raw (S_shift z)).transpose * g (Ψ_raw (S_shift z)) *
          jacobianMat4 Ψ_raw (S_shift z)) *
        jacobianMat4 S_shift z
    rw [hJ_circ_mul z hz, Matrix.transpose_mul]
    dsimp only [Ψ_circ, Function.comp_apply]
    simp only [Matrix.mul_assoc]
  have hh_indep : ∀ z₁ ∈ B₂, ∀ z₂ ∈ B₂, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → h z₁ = h z₂ := by
    intro z₁ hz₁ z₂ hz₂ h1 h2
    rw [hh_eq_pbS z₁ hz₁, hh_eq_pbS z₂ hz₂]
    have hJS_eq : jacobianMat4 S_shift z₁ = jacobianMat4 S_shift z₂ := by
      rw [hJ_S z₁ (hB₂_sub_B₁ hz₁), hJ_S z₂ (hB₂_sub_B₁ hz₂)]
      have hp1τ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d 1
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp2τ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d 2
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp1χ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d 1
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      have hp2χ := pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d 2
        (hB₂_sub_B₁ hz₁) (hB₂_sub_B₁ hz₂) h1 h2
      rw [hp1τ, hp2τ, hp1χ, hp2χ]
    have hh₀S_eq : h₀ (S_shift z₁) = h₀ (S_shift z₂) :=
      hh₀_indep _ (hS_maps_B₂ hz₁) _ (hS_maps_B₂ hz₂)
        (by simp [S_shift, h1]) (by simp [S_shift, h2])
    change (jacobianMat4 S_shift z₁).transpose * h₀ (S_shift z₁) * jacobianMat4 S_shift z₁ =
      (jacobianMat4 S_shift z₂).transpose * h₀ (S_shift z₂) * jacobianMat4 S_shift z₂
    rw [hJS_eq, hh₀S_eq]
  have hh_blk : ∀ z ∈ B₂, h z 0 1 = 0 ∧ h z 0 2 = 0 ∧ h z 3 1 = 0 ∧ h z 3 2 = 0 := by
    intro z hz
    have hz₁ : z ∈ B₁ := hB₂_sub_B₁ hz
    have hSz₁ : S_shift z ∈ B₁ := hS_maps_B₂ hz
    have hpτ_S : ∀ A : Fin 4, pderiv4 A τ (S_shift z) = pderiv4 A τ z := fun A =>
      pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).1) hτ_d A
        hSz₁ hz₁ (by simp [S_shift]) (by simp [S_shift])
    have hpχ_S : ∀ A : Fin 4, pderiv4 A χ (S_shift z) = pderiv4 A χ z := fun A =>
      pderiv4_indep12_of_indep12
        (fun w₁ hw₁ w₂ hw₂ e1 e2 => (hτχ_ind w₁ hw₁ w₂ hw₂ e1 e2).2) hχ_d A
        hSz₁ hz₁ (by simp [S_shift]) (by simp [S_shift])
    obtain ⟨he01, he31⟩ := hτχ_orth (S_shift z) hSz₁ 1 (Or.inl rfl)
    obtain ⟨he02, he32⟩ := hτχ_orth (S_shift z) hSz₁ 2 (Or.inr rfl)
    rw [hpτ_S 1, hpχ_S 1] at he01 he31
    rw [hpτ_S 2, hpχ_S 2] at he02 he32
    rw [hh_eq_pbS z hz]
    have hexp : ∀ a b : Fin 4,
        pullbackSym2_4 S_shift h₀ z a b =
          ((jacobianMat4 S_shift z).transpose * h₀ (S_shift z) * jacobianMat4 S_shift z) a b :=
      fun _ _ => rfl
    have hs30 : h₀ (S_shift z) 3 0 = h₀ (S_shift z) 0 3 := by
      have := congr_fun (congr_fun (hh₀_lor.lorentzian _ hSz₁).symm 0) 3
      simpa [Matrix.transpose_apply] using this
    rw [hexp 0 1, hexp 0 2, hexp 3 1, hexp 3 2, hJ_S z hz₁]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hs30]
    exact ⟨by linarith [he01], by linarith [he02], by linarith [he31], by linarith [he32]⟩
  have hWh_0 : 0 < orbitAreaInvariant4 e₀ e₃ h 0 := by
    have heq : orbitAreaInvariant4 e₀ e₃ h 0 = orbitAreaInvariant4 stationaryVec4 Z g x₀ := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 h
      rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
          bilinForm4_pullback_mulVec_eq,
          hpush_circ0 0 h0_B₂, hpush_circ3 0 h0_B₂, hΨ_circ_0]
    rwa [heq]
  have hRic_h0 : ∀ i j : Fin 4, ricci4 h 0 i j = 0 := by
    intro i j
    have h3_le : (3 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    have h2_le : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
    rw [ricci4_pullback_on hB₂_open hU_open hΨ_circ_maps
      (hΨ_circ_cd.of_le h3_le)
      (fun m n => (hvac.smooth m n).of_le h2_le)
      (fun w hw => (hvac.lorentzian w hw).symm)
      h0_B₂ (hJ_circ_unit 0 h0_B₂)
      (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian (Ψ_circ 0) (hΨ_circ_maps h0_B₂)).det_neg))
      i j]
    simp [hvac.ricci_zero (Ψ_circ 0) (hΨ_circ_maps h0_B₂)]
  have hβh_closed := blockDiag2x2_weyl_closed_of_ricci_zero4 hδ₂_pos hh_lor hh_indep hh_blk
    hWh_0 (hRic_h0 0 0) (hRic_h0 0 3) (hRic_h0 3 3)
  -- 6. Pull back closedness from `β_h` at `0` to `β_g` at `x₀ = Ψ_circ 0`:
  let β_g : Vec4 → Vec4 := weylConjugateOneForm4 g stationaryVec4 Z
  let β_h : Vec4 → Vec4 := weylConjugateOneForm4 h e₀ e₃
  let J₀ := jacobianMat4 Ψ_circ 0
  have hJ₀_u : IsUnit J₀.det := hJ_circ_unit 0 h0_B₂
  let sgn₀ : ℝ := J₀.det / |J₀.det|
  have hsgn₀_ne : sgn₀ ≠ 0 :=
    div_ne_zero hJ₀_u.ne_zero (abs_ne_zero.mpr hJ₀_u.ne_zero)
  have hJ_circ_cd : ∀ m c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Ψ_circ z m c) B₂ :=
    fun m c => contDiffOn_pderiv4_top c hB₂_open
      ((coordCLM4 m).contDiff.comp_contDiffOn hΨ_circ_cd)
  have hdet_circ_cont0 : ContinuousAt (fun z => (jacobianMat4 Ψ_circ z).det) 0 :=
    (contDiffAt_matrix_det4 (n := 1) fun m c =>
      ((hJ_circ_cd m c).contDiffAt (hB₂_open.mem_nhds h0_B₂)).of_le (by simp)).continuousAt
  have hsgn_ev : (fun z => (jacobianMat4 Ψ_circ z).det / |(jacobianMat4 Ψ_circ z).det|) =ᶠ[nhds 0]
      fun _ => sgn₀ := by
    rcases lt_or_gt_of_ne hJ₀_u.ne_zero with hneg | hpos
    · filter_upwards [hdet_circ_cont0.eventually (gt_mem_nhds hneg)] with z hz_neg
      dsimp only [sgn₀]
      rw [abs_of_neg hz_neg, abs_of_neg hneg]
      field_simp [ne_of_lt hz_neg, ne_of_lt hneg]
    · filter_upwards [hdet_circ_cont0.eventually (lt_mem_nhds hpos)] with z hz_pos
      dsimp only [sgn₀]
      rw [abs_of_pos hz_pos, abs_of_pos hpos, div_self (ne_of_gt hz_pos), div_self (ne_of_gt hpos)]
  -- Open neighborhood `U_Wg ⊆ U` of `x₀` where `0 < W_g(x)` so `β_g` is `C^∞` at `x₀`:
  let W_g := orbitAreaInvariant4 stationaryVec4 Z g
  have hWg_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_g U := by
    unfold W_g orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    refine ContDiffOn.sub ?_ ?_
    · exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((hT_kill.smooth μ).mul (hvac.smooth μ ν)).mul (hflow.killing.smooth ν)).pow 2
    · exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((hT_kill.smooth μ).mul (hvac.smooth μ ν)).mul (hT_kill.smooth ν)).mul
        (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hflow.killing.smooth μ).mul (hvac.smooth μ ν)).mul (hflow.killing.smooth ν))
  let U_Wg : Set Vec4 := {x ∈ U | 0 < W_g x}
  have hUWg_open : IsOpen U_Wg :=
    hWg_cd.continuousOn.isOpen_inter_preimage hU_open isOpen_Ioi
  have hx₀_UWg : x₀ ∈ U_Wg := ⟨hx₀, hW0⟩
  have hβg_cd : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => β_g x σ) U_Wg := by
    intro σ
    unfold β_g weylConjugateOneForm4
    refine (((contDiffOn_sqrt_neg_det4 hvac.toIsSmoothLorentzianMetric4).mono
      Set.inter_subset_left).div
      (contDiffOn_const.mul (hWg_cd.mono Set.inter_subset_left))
      (fun x hx => by have hp : 0 < W_g x := hx.2; exact ne_of_gt (by linarith))).neg.mul ?_
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ContDiffOn.sum fun α _ => ContDiffOn.sum fun lam _ =>
        ((((contDiffOn_const.mul ((hT_kill.smooth μ).mono Set.inter_subset_left)).mul
          ((hflow.killing.smooth ν).mono Set.inter_subset_left)).mul
          ((contDiffOn_inv_metric_entry4 hvac.toIsSmoothLorentzianMetric4 α lam).mono
            Set.inter_subset_left)).mul
          ((contDiffOn_pderiv4_top lam hU_open hWg_cd).mono Set.inter_subset_left))
  have hβg_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun x => β_g x σ) x₀ := fun σ =>
    (((hβg_cd σ).contDiffAt (hUWg_open.mem_nhds hx₀_UWg)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hΨ_circ_d0 : DifferentiableAt ℝ Ψ_circ 0 :=
    ((hΨ_circ_cd.contDiffAt (hB₂_open.mem_nhds h0_B₂)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hJ_d0 : ∀ σ c : Fin 4, DifferentiableAt ℝ (fun z => jacobianMat4 Ψ_circ z σ c) 0 :=
    fun σ c =>
      (((hJ_circ_cd σ c).contDiffAt (hB₂_open.mem_nhds h0_B₂)).of_le (by simp)).differentiableAt
        one_ne_zero
  have hpb_deriv : ∀ c d : Fin 4,
      pderiv4 d (fun z => β_h z c) 0 =
        sgn₀ * ∑ σ : Fin 4,
          (pderiv4 d (pderiv4 c (fun z => Ψ_circ z σ)) 0 * β_g x₀ σ +
           J₀ σ c * ∑ ρ : Fin 4, J₀ ρ d * pderiv4 ρ (fun x => β_g x σ) x₀) := by
    intro c d
    have hev : (fun z => β_h z c) =ᶠ[nhds 0]
        fun z => sgn₀ * ∑ σ : Fin 4, jacobianMat4 Ψ_circ z σ c * β_g (Ψ_circ z) σ := by
      filter_upwards [hB₂_open.mem_nhds h0_B₂, hsgn_ev] with z hz hsgn_z
      have hpb := pullback_weylConjugateOneForm4_on_open hB₂_open hvac.toIsSmoothLorentzianMetric4
        hT_kill.smooth hflow.killing.smooth hΨ_circ_cd hΨ_circ_maps hJ_circ_unit
        hpush_circ0 hpush_circ3 hz c
      dsimp only [β_h, β_g] at hpb ⊢
      rw [← hpb, hsgn_z]
    rw [pderiv4_eq_of_eventuallyEq hev d]
    have hβ_at : ∀ σ : Fin 4, DifferentiableAt ℝ (fun x => β_g x σ) (Ψ_circ 0) := by
      intro σ; rw [hΨ_circ_0]; exact hβg_d σ
    have hβ_comp_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => β_g (Ψ_circ z) σ) 0 :=
      fun σ => DifferentiableAt.comp (g := fun x => β_g x σ) (f := Ψ_circ) 0 (hβ_at σ) hΨ_circ_d0
    have hsum_d : ∀ σ : Fin 4,
        DifferentiableAt ℝ (fun z => jacobianMat4 Ψ_circ z σ c * β_g (Ψ_circ z) σ) 0 :=
      fun σ => (hJ_d0 σ c).fun_mul (hβ_comp_d σ)
    rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun σ _ => hsum_d σ) sgn₀ d,
        pderiv4_sum Finset.univ (fun σ _ => hsum_d σ) d]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderiv4_mul (hJ_d0 σ c) (hβ_comp_d σ) d]
    rw [pderiv4_comp_vec4 (hβ_at σ) hΨ_circ_d0 d, hΨ_circ_0]
    dsimp only [J₀]
    have hmul_c :
        (∑ ρ : Fin 4, pderiv4 ρ (fun x => β_g x σ) x₀ * jacobianMat4 Ψ_circ 0 ρ d) =
        ∑ ρ : Fin 4, jacobianMat4 Ψ_circ 0 ρ d * pderiv4 ρ (fun x => β_g x σ) x₀ :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hmul_c]; rfl
  have hpull_skew : ∀ c d : Fin 4,
      (∑ ρ : Fin 4, ∑ σ : Fin 4,
        J₀ ρ d * J₀ σ c *
          (pderiv4 ρ (fun x => β_g x σ) x₀ - pderiv4 σ (fun x => β_g x ρ) x₀)) = 0 := by
    intro c d
    have h0 : pderiv4 d (fun z => β_h z c) 0 - pderiv4 c (fun z => β_h z d) 0 = 0 := by
      linarith [hβh_closed d c]
    rw [hpb_deriv c d, hpb_deriv d c] at h0
    have hcomm_Ψ : ∀ σ : Fin 4,
        pderiv4 d (pderiv4 c (fun z => Ψ_circ z σ)) 0 =
          pderiv4 c (pderiv4 d (fun z => Ψ_circ z σ)) 0 := fun σ =>
      pderiv4_comm d c
        ((((coordCLM4 σ).contDiff.comp_contDiffOn hΨ_circ_cd).contDiffAt
          (hB₂_open.mem_nhds h0_B₂)).of_le (by simp))
    simp_rw [hcomm_Ψ] at h0
    have hrew :
        sgn₀ * (∑ σ : Fin 4,
          (pderiv4 c (pderiv4 d (fun z => Ψ_circ z σ)) 0 * β_g x₀ σ +
           J₀ σ c * ∑ ρ : Fin 4, J₀ ρ d * pderiv4 ρ (fun x => β_g x σ) x₀)) -
        sgn₀ * (∑ σ : Fin 4,
          (pderiv4 c (pderiv4 d (fun z => Ψ_circ z σ)) 0 * β_g x₀ σ +
           J₀ σ d * ∑ ρ : Fin 4, J₀ ρ c * pderiv4 ρ (fun x => β_g x σ) x₀)) =
        sgn₀ * (∑ ρ : Fin 4, ∑ σ : Fin 4,
          J₀ ρ d * J₀ σ c *
            (pderiv4 ρ (fun x => β_g x σ) x₀ - pderiv4 σ (fun x => β_g x ρ) x₀)) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hrew] at h0
    exact (mul_eq_zero.mp h0).resolve_left hsgn₀_ne
  -- Invert `J₀` on both factors:
  have hJJinv : ∀ p q : Fin 4,
      (∑ d : Fin 4, J₀ p d * J₀⁻¹ d q) = if p = q then 1 else 0 := fun p q => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv J₀ hJ₀_u) p) q
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hdiff_zero :
      pderiv4 a (fun x => β_g x b) x₀ - pderiv4 b (fun x => β_g x a) x₀ =
        ∑ c : Fin 4, ∑ d : Fin 4,
          J₀⁻¹ d a * J₀⁻¹ c b *
            (∑ ρ : Fin 4, ∑ σ : Fin 4,
              J₀ ρ d * J₀ σ c *
                (pderiv4 ρ (fun x => β_g x σ) x₀ - pderiv4 σ (fun x => β_g x ρ) x₀)) := by
    have hswap :
        (∑ c : Fin 4, ∑ d : Fin 4,
          J₀⁻¹ d a * J₀⁻¹ c b *
            (∑ ρ : Fin 4, ∑ σ : Fin 4,
              J₀ ρ d * J₀ σ c *
                (pderiv4 ρ (fun x => β_g x σ) x₀ - pderiv4 σ (fun x => β_g x ρ) x₀))) =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (∑ d : Fin 4, J₀ ρ d * J₀⁻¹ d a) *
          (∑ c : Fin 4, J₀ σ c * J₀⁻¹ c b) *
          (pderiv4 ρ (fun x => β_g x σ) x₀ - pderiv4 σ (fun x => β_g x ρ) x₀) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hswap]
    simp_rw [hJJinv]
    simp
  have h0_final : pderiv4 a (fun x => β_g x b) x₀ - pderiv4 b (fun x => β_g x a) x₀ = 0 := by
    rw [hdiff_zero]
    simp_rw [hpull_skew, mul_zero, Finset.sum_const_zero]
  dsimp only [β_g] at h0_final
  linarith

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
