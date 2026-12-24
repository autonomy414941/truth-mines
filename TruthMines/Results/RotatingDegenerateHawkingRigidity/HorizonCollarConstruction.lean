module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonModelCollar

/-!
# Step 1C-3: Global Injectivity of the Axisymmetric Model Shell Collar, Smooth Inverse Diffeomorphism, and Pushforward Construction of `StationaryGaussianNullCollar4`

Completes Step 1 of smooth (`C^∞`) Hawking local rigidity at a rotating mean-degenerate 4D
pure-vacuum horizon (`exists_stationary_gnc_collar`):

1. **Section 1 — Stationary Papapetrou 2-Form and `4 × 4` Rainich–Maxwell Projector Algebra**:
   Establishes diffeomorphism pullback covariance of `papapetrouForm4 g T`, the exact `4 × 4`
   polynomial Rainich–Maxwell identity `T_M² = (1/4) tr(T_M²) I` for `maxwellStressOp4`, and
   `g`-self-adjoint orthogonal idempotent projectors `P_±`.
2. **Section 2 — Horizon Rainich Evaluation, Axis-Pole Calibration, and Uniform Transition Bound**:
   Evaluates `(1/4) tr(T_M²) = (8 Ω_rot² / (1 + y²)²)² ≥ 4 Ω_rot⁴ > 0` across the entire compact
   horizon cross-section `H_slice` (including both poles), calibrates the canonical `(T_W, Z_W)`-
   bi-invariant scalar `Q_W(z) = quadForm4 (g_W z) (P_+(z) *ᵥ e₀)` near both poles, and proves a
   uniform norm bound `‖(jacobianMat4 Ξ_shell z₂)⁻¹ * jacobianMat4 Ξ_shell z₁‖ ≤ C_L` whenever
   `Ξ_shell z₁ = Ξ_shell z₂` on a subcollar `modelShellCollar4 r_b`.
3. **Section 3 — Radial Path-Lifting Global Injectivity and Smooth Inverse Diffeomorphism**:
   Proves `InjOn Ξ_shell (modelShellCollar4 r₃)` (`0 < r₃ ≤ r_b / 2`) by lifting radial segments
   from `modelShellCollar4 r₃` to `modelShellHorizon4 r₂` (where `BijOn Ξ_shell H₂ H` eliminates
   monodromy), and constructs the smooth inverse diffeomorphism `Ξ_inv : U_Ω → modelShellCollar4 r₃`
   on the open collar neighborhood `U_Ω := Ξ_shell '' (modelShellCollar4 r₃) ⊆ Ω`.
4. **Section 4 — Diffeomorphism Pushforward of `StationaryGaussianNullCollarWitness4`**:
   Pushes the calibrated axisymmetric model shell collar forward along `Ξ_shell : U₃ ≃^∞ U_Ω`
   (using `A_aux := 0` since `IsKillingField4 Z g U_Ω` already holds!) to produce
   `exists_stationary_gnc_collar : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι →
   StationaryGaussianNullCollar4 g T ΦT Ω H`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Matrix Real Topology

private lemma forall_fin4_cc {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma basisVec4_coord_cc (b c : Fin 4) :
    (basisVec4 b) c = if c = b then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [basisVec4, EuclideanSpace.single]

/-! ### 1. Stationary Papapetrou 2-Form and `4 × 4` Rainich–Maxwell Projector Algebra -/

/-- Stationary metric-lowered 1-form `(T^♭)_ν(x) = ∑_α g_{αν}(x) T^α(x)`. -/
def papapetrouOneForm4 (g : Sym2Field4) (T : VecField4) (x : Vec4) (ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, g x α ν * T x α

/-- Stationary Papapetrou 2-form `F_{μν}(x) = (d T^♭)_{μν}(x) = ∂_μ (T^♭)_ν(x) - ∂_ν (T^♭)_μ(x)`. -/
def papapetrouForm4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    pderiv4 μ (fun y => papapetrouOneForm4 g T y ν) x -
    pderiv4 ν (fun y => papapetrouOneForm4 g T y μ) x

lemma papapetrouForm4_transpose (g : Sym2Field4) (T : VecField4) (x : Vec4) :
    (papapetrouForm4 g T x).transpose = -papapetrouForm4 g T x := by
  ext μ ν
  simp only [Matrix.transpose_apply, Matrix.neg_apply, papapetrouForm4]
  ring

lemma papapetrouOneForm4_modelShellT4 (g_W : Sym2Field4) (z : Vec4) (b : Fin 4) :
    papapetrouOneForm4 g_W modelShellT4 z b = g_W z 0 b := by
  unfold papapetrouOneForm4 modelShellT4
  simp only [Fin.sum_univ_four, basisVec4_coord_cc]
  norm_num

lemma papapetrouForm4_modelShellT4 (g_W : Sym2Field4) (z : Vec4) (a b : Fin 4) :
    papapetrouForm4 g_W modelShellT4 z a b =
      pderiv4 a (fun y => g_W y 0 b) z - pderiv4 b (fun y => g_W y 0 a) z := by
  unfold papapetrouForm4
  simp_rw [papapetrouOneForm4_modelShellT4]

lemma contDiffOn_papapetrouOneForm4 {U : Set Vec4}
    {g : Sym2Field4} {T : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U) (ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouOneForm4 g T x ν) U := by
  unfold papapetrouOneForm4
  refine ContDiffOn.sum fun α _ => (hg α ν).mul ?_
  exact (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hT

lemma contDiffOn_papapetrouForm4 {U : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} {T : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hT : ContDiffOn ℝ (⊤ : ℕ∞) T U) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouForm4 g T x μ ν) U :=
  (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_papapetrouOneForm4 hg hT ν) μ).sub
    (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_papapetrouOneForm4 hg hT μ) ν)

/-- Diffeomorphism / immersion pullback covariance of the Papapetrou 2-form:
whenever `Φ : U₁ → U₂` intertwines `T₁` and `T₂` (`dΦ_z(T₁ z) = T₂(Φ z)`),
`papapetrouForm4 (pullbackSym2_4 Φ g) T₁ z = pullbackSym2_4 Φ (papapetrouForm4 g T₂) z`. -/
lemma papapetrouForm4_pullback_eq
    {U₁ U₂ : Set Vec4} (hOpen₁ : IsOpen U₁) (hOpen₂ : IsOpen U₂)
    {Φ : Vec4 → Vec4} (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U₁) (hΦ_maps : MapsTo Φ U₁ U₂)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U₂)
    {T₁ T₂ : VecField4} (hT₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) T₂ U₂)
    (hΦ_T : ∀ z ∈ U₁, fderiv ℝ Φ z (T₁ z) = T₂ (Φ z)) :
    ∀ z ∈ U₁, papapetrouForm4 (pullbackSym2_4 Φ g) T₁ z =
      pullbackSym2_4 Φ (papapetrouForm4 g T₂) z := by
  have hω_eq : ∀ y ∈ U₁, ∀ b : Fin 4,
      papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y b =
        ∑ ν : Fin 4, jacobianMat4 Φ y ν b * papapetrouOneForm4 g T₂ (Φ y) ν := by
    intro y hy b
    have hΦd : DifferentiableAt ℝ Φ y :=
      (hΦ_sm.contDiffAt (hOpen₁.mem_nhds hy)).differentiableAt (by simp)
    have hJT : ∀ μ : Fin 4,
        ∑ a : Fin 4, jacobianMat4 Φ y μ a * T₁ y a = T₂ (Φ y) μ := by
      intro μ
      rw [← hΦ_T y hy]
      have hv : T₁ y = ∑ a : Fin 4, (T₁ y a) • basisVec4 a := vec4_eq_sum_basis (T₁ y)
      conv_rhs => rw [hv]
      rw [map_sum]
      simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
      have hcoord : ∀ a : Fin 4, jacobianMat4 Φ y μ a = (fderiv ℝ Φ y (basisVec4 a)) μ := by
        intro a
        let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
        have hc : HasFDerivAt (fun w => pr (Φ w)) (pr.comp (fderiv ℝ Φ y)) y :=
          pr.hasFDerivAt.comp y hΦd.hasFDerivAt
        change fderiv ℝ (fun w => pr (Φ w)) y (basisVec4 a) = pr (fderiv ℝ Φ y (basisVec4 a))
        rw [hc.fderiv]; rfl
      simp_rw [hcoord]
      ring
    unfold papapetrouOneForm4 pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    simp_rw [← hJT]
    simp only [Fin.sum_univ_four]
    ring
  have hω₂_sm : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouOneForm4 g T₂ x ν) U₂ :=
    contDiffOn_papapetrouOneForm4 hg_sm hT₂_sm
  intro z hz
  let j_fn : Fin 4 → Fin 4 → Vec4 → ℝ := fun ν b y => jacobianMat4 Φ y ν b
  let ω₂_fn : Fin 4 → Vec4 → ℝ := fun ν y => papapetrouOneForm4 g T₂ (Φ y) ν
  have hJ_diff : ∀ ν b : Fin 4, DifferentiableAt ℝ (j_fn ν b) z :=
    fun ν b => ((contDiffOn_jacobianMat4 hOpen₁ hΦ_sm ν b).contDiffAt
      (hOpen₁.mem_nhds hz)).differentiableAt (by simp)
  have hω₂_diff_Φz : ∀ ν : Fin 4, DifferentiableAt ℝ (fun x => papapetrouOneForm4 g T₂ x ν) (Φ z) :=
    fun ν => ((hω₂_sm ν).contDiffAt (hOpen₂.mem_nhds (hΦ_maps hz))).differentiableAt (by simp)
  have hΦ_diff : DifferentiableAt ℝ Φ z :=
    (hΦ_sm.contDiffAt (hOpen₁.mem_nhds hz)).differentiableAt (by simp)
  have hω₂_comp_diff : ∀ ν : Fin 4, DifferentiableAt ℝ (ω₂_fn ν) z :=
    fun ν => (hω₂_diff_Φz ν).comp z hΦ_diff
  have hp_ω : ∀ a b : Fin 4,
      pderiv4 a (fun y => papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y b) z =
        ∑ ν : Fin 4,
          (pderiv4 a (fun y => jacobianMat4 Φ y ν b) z * papapetrouOneForm4 g T₂ (Φ z) ν +
           jacobianMat4 Φ z ν b *
             ∑ μ : Fin 4, jacobianMat4 Φ z μ a *
               pderiv4 μ (fun x => papapetrouOneForm4 g T₂ x ν) (Φ z)) := by
    intro a b
    have hev : (fun y => papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y b) =ᶠ[𝓝 z]
        (fun y => ∑ ν : Fin 4, j_fn ν b y * ω₂_fn ν y) := by
      filter_upwards [hOpen₁.mem_nhds hz] with y hy using hω_eq y hy b
    have hcongr : pderiv4 a (fun y => papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y b) z =
        pderiv4 a (fun y => ∑ ν : Fin 4, j_fn ν b y * ω₂_fn ν y) z := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hcongr, pderiv4_sum (f := fun ν y => j_fn ν b y * ω₂_fn ν y) Finset.univ
      (fun ν _ => (hJ_diff ν b).mul (hω₂_comp_diff ν))]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul (hJ_diff ν b) (hω₂_comp_diff ν)]
    dsimp only [j_fn, ω₂_fn]
    rw [pderiv4_comp_vec4 hOpen₁ hΦ_sm hz (hω₂_diff_Φz ν) a]
  ext a b
  have hlhs : papapetrouForm4 (pullbackSym2_4 Φ g) T₁ z a b =
      pderiv4 a (fun y => papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y b) z -
      pderiv4 b (fun y => papapetrouOneForm4 (pullbackSym2_4 Φ g) T₁ y a) z := rfl
  have hrhs : pullbackSym2_4 Φ (papapetrouForm4 g T₂) z a b =
      ∑ ν : Fin 4, (∑ μ : Fin 4, jacobianMat4 Φ z μ a * papapetrouForm4 g T₂ (Φ z) μ ν) *
        jacobianMat4 Φ z ν b := by
    unfold pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hlhs, hrhs, hp_ω a b, hp_ω b a]
  have hcomm : ∀ ν : Fin 4,
      pderiv4 a (fun y => jacobianMat4 Φ y ν b) z =
        pderiv4 b (fun y => jacobianMat4 Φ y ν a) z :=
    fun ν => pderiv4_jacobianMat4_comm hOpen₁ hΦ_sm hz ν a b
  simp_rw [hcomm]
  unfold papapetrouForm4
  simp only [Fin.sum_univ_four]
  ring

/-- Trace-free mixed Maxwell stress operator `T_M = M² - (1/4) tr(M²) I` for `M = Ginv * F`. -/
def maxwellStressOp4 (Ginv F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := Ginv * F
  M * M - ((1 / 4 : ℝ) * Matrix.trace (M * M)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

lemma maxwellStressOp4_trace_eq_zero (Ginv F : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.trace (maxwellStressOp4 Ginv F) = 0 := by
  unfold maxwellStressOp4
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Pfaffian `F₀₁ F₂₃ - F₀₂ F₁₃ + F₀₃ F₁₂` of a `4 × 4` skew-symmetric matrix `F`. -/
def pfaffian4 (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2

/-- `4 × 4` skew Hodge-adjugate matrix satisfying `F * skewDual4 F = (-pfaffian4 F) • 1` for
skew-symmetric `F`. -/
def skewDual4 (F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, F 2 3, -F 1 3, F 1 2;
     -F 2 3, 0, F 0 3, -F 0 2;
     F 1 3, -F 0 3, 0, F 0 1;
     -F 1 2, F 0 2, -F 0 1, 0]

private lemma skew_mul_skewDual4 {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : K.transpose = -K) :
    K * skewDual4 K = (-pfaffian4 K) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hKs : ∀ i j : Fin 4, K j i = -K i j := fun i j => by
    have h1 := congr_fun (congr_fun hK i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h1
  have hk0 : ∀ i : Fin 4, K i i = 0 := fun i => by linarith [hKs i i]
  ext i j
  revert i j
  refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
    (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
    (simp only [skewDual4, pfaffian4, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val',
       hk0, hKs 0 1, hKs 0 2, hKs 0 3, hKs 1 2, hKs 1 3, hKs 2 3]
     norm_num
     ring)

private lemma skewDual4_mul_skewDual4_add_sq
    {Ginv F : Matrix (Fin 4) (Fin 4) ℝ}
    (hGinv : Ginv.IsSymm) (hF : F.transpose = -F) :
    skewDual4 F * skewDual4 (Ginv * F * Ginv) + (Ginv * F) * (Ginv * F) =
      ((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hGs : ∀ i j : Fin 4, Ginv j i = Ginv i j := fun i j => by
    have h1 := congr_fun (congr_fun hGinv i) j; simpa [Matrix.transpose_apply] using h1
  have hFs : ∀ i j : Fin 4, F j i = -F i j := fun i j => by
    have h1 := congr_fun (congr_fun hF i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h1
  have hf0 : ∀ i : Fin 4, F i i = 0 := fun i => by linarith [hFs i i]
  ext i j
  revert i j
  refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
    (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
    (simp only [skewDual4, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val',
       hf0, hFs 0 1, hFs 0 2, hFs 0 3, hFs 1 2, hFs 1 3, hFs 2 3,
       hGs 0 1, hGs 0 2, hGs 0 3, hGs 1 2, hGs 1 3, hGs 2 3]
     norm_num
     ring)

/-- Exact `4 × 4` polynomial Rainich–Maxwell identity:
for any symmetric `4 × 4` matrix `Ginv` and any skew-symmetric `4 × 4` matrix `F`,
`T_M * T_M = ((1 / 4) * tr(T_M * T_M)) • 1`. -/
lemma maxwellStressOp4_sq_eq_trace_smul_one
    {Ginv F : Matrix (Fin 4) (Fin 4) ℝ}
    (hGinv : Ginv.IsSymm) (hF : F.transpose = -F) :
    maxwellStressOp4 Ginv F * maxwellStressOp4 Ginv F =
      ((1 / 4 : ℝ) * Matrix.trace (maxwellStressOp4 Ginv F * maxwellStressOp4 Ginv F)) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Ginv * F
  let S : Matrix (Fin 4) (Fin 4) ℝ := M * M
  let W : Matrix (Fin 4) (Fin 4) ℝ := Ginv * F * Ginv
  let c : ℝ := (1 / 2 : ℝ) * Matrix.trace S
  let d : ℝ := pfaffian4 F * pfaffian4 W
  have hW_skew : W.transpose = -W := by
    dsimp only [W]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hGinv.eq, hF]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hFB : F * skewDual4 F = (-pfaffian4 F) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    skew_mul_skewDual4 hF
  have hWDW : W * skewDual4 W = (-pfaffian4 W) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    skew_mul_skewDual4 hW_skew
  have hBDW : skewDual4 F * skewDual4 W = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) - S :=
    eq_sub_of_add_eq (skewDual4_mul_skewDual4_add_sq hGinv hF)
  have hS_prod : S * (skewDual4 F * skewDual4 W) = d • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    calc S * (skewDual4 F * skewDual4 W)
        = W * (F * skewDual4 F) * skewDual4 W := by
            dsimp only [S, M, W]; simp only [Matrix.mul_assoc]
      _ = W * ((-pfaffian4 F) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * skewDual4 W := by rw [hFB]
      _ = (-pfaffian4 F) • (W * skewDual4 W) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = d • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
            rw [hWDW, smul_smul]; dsimp only [d]; ring_nf
  have hS_sq : S * S = c • S - d • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hBDW, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at hS_prod
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hS_prod).symm
  have hTM_def : maxwellStressOp4 Ginv F =
      S - ((1 / 2 : ℝ) * c) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    change S - ((1 / 4 : ℝ) * Matrix.trace S) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = _
    have hcoeff : (1 / 4 : ℝ) * Matrix.trace S = (1 / 2 : ℝ) * c := by
      dsimp only [c]; ring
    rw [hcoeff]
  have hTM_sq : maxwellStressOp4 Ginv F * maxwellStressOp4 Ginv F =
      ((1 / 4 : ℝ) * c ^ 2 - d) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [hTM_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS_sq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  have htr : (1 / 4 : ℝ) * Matrix.trace (maxwellStressOp4 Ginv F * maxwellStressOp4 Ginv F) =
      (1 / 4 : ℝ) * c ^ 2 - d := by
    rw [hTM_sq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      smul_eq_mul]
    ring
  rw [← htr] at hTM_sq
  exact hTM_sq

/-- `G`-self-adjointness `G * maxwellStressOp4 G⁻¹ F = (maxwellStressOp4 G⁻¹ F)ᵀ * G`. -/
lemma maxwellStressOp4_selfAdjoint
    {G F : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : G.IsSymm) (hdet : G.det ≠ 0) (hF : F.transpose = -F) :
    G * maxwellStressOp4 G⁻¹ F = (maxwellStressOp4 G⁻¹ F).transpose * G := by
  have hGGi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hGinv_symm : G⁻¹.IsSymm := by
    have h1 : (G * G⁻¹).transpose = (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose :=
      congr_arg Matrix.transpose hGGi
    rw [Matrix.transpose_mul, hG.eq, Matrix.transpose_one] at h1
    calc (G⁻¹).transpose = (G⁻¹).transpose * (G * G⁻¹) := by rw [hGGi, Matrix.mul_one]
      _ = ((G⁻¹).transpose * G) * G⁻¹ := by rw [Matrix.mul_assoc]
      _ = G⁻¹ := by rw [h1, Matrix.one_mul]
  have hM2 : G * ((G⁻¹ * F) * (G⁻¹ * F)) = ((G⁻¹ * F) * (G⁻¹ * F)).transpose * G := by
    calc G * ((G⁻¹ * F) * (G⁻¹ * F))
        = (G * G⁻¹) * F * G⁻¹ * F := by simp only [Matrix.mul_assoc]
      _ = F * G⁻¹ * F := by rw [hGGi, Matrix.one_mul]
      _ = (-F.transpose) * (G⁻¹).transpose * (-F.transpose) := by
          rw [hF, neg_neg, hGinv_symm.eq]
      _ = (F.transpose * (G⁻¹).transpose * F.transpose * (G⁻¹).transpose) * G := by
          have hGiG : (G⁻¹).transpose * G = 1 := by
            rw [hGinv_symm.eq]
            exact Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, hGiG, Matrix.mul_one]
      _ = ((G⁻¹ * F) * (G⁻¹ * F)).transpose * G := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  unfold maxwellStressOp4
  rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul, hM2]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.one_mul]

/-- Similarity equivariance of `M = G⁻¹ * F`, `T_M = maxwellStressOp4 G⁻¹ F`, and `tr(T_M²)` under
any invertible transition matrix `L` satisfying `Lᵀ * G₂ * L = G₁` and `Lᵀ * F₂ * L = F₁`. -/
lemma maxwellMixed_and_stress_conj
    {G₁ G₂ F₁ F₂ L : Matrix (Fin 4) (Fin 4) ℝ}
    (hdetG₁ : G₁.det ≠ 0) (hdetG₂ : G₂.det ≠ 0) (hdetL : L.det ≠ 0)
    (hG : L.transpose * G₂ * L = G₁) (hF : L.transpose * F₂ * L = F₁) :
    (G₂⁻¹ * F₂) * L = L * (G₁⁻¹ * F₁) ∧
    maxwellStressOp4 G₂⁻¹ F₂ * L = L * maxwellStressOp4 G₁⁻¹ F₁ ∧
    Matrix.trace (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁) =
      Matrix.trace (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) := by
  have hG1_u : IsUnit G₁.det := isUnit_iff_ne_zero.mpr hdetG₁
  have hG2_u : IsUnit G₂.det := isUnit_iff_ne_zero.mpr hdetG₂
  have hL_u : IsUnit L.det := isUnit_iff_ne_zero.mpr hdetL
  have hLLi : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_u
  have hLiL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_u
  have hM : (G₂⁻¹ * F₂) * L = L * (G₁⁻¹ * F₁) := by
    have h1 : G₂ * L * G₁⁻¹ = (L.transpose)⁻¹ := by
      have hLt_u : IsUnit L.transpose.det := by rw [Matrix.det_transpose]; exact hL_u
      have hLi_t : (L.transpose)⁻¹ * L.transpose = 1 := Matrix.nonsing_inv_mul _ hLt_u
      calc G₂ * L * G₁⁻¹
          = ((L.transpose)⁻¹ * L.transpose) * G₂ * L * G₁⁻¹ := by rw [hLi_t, Matrix.one_mul]
        _ = (L.transpose)⁻¹ * (L.transpose * G₂ * L) * G₁⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (L.transpose)⁻¹ * (G₁ * G₁⁻¹) := by rw [hG, Matrix.mul_assoc]
        _ = (L.transpose)⁻¹ := by rw [Matrix.mul_nonsing_inv G₁ hG1_u, Matrix.mul_one]
    have h2 : L * G₁⁻¹ = G₂⁻¹ * (L.transpose)⁻¹ := by
      calc L * G₁⁻¹ = (G₂⁻¹ * G₂) * L * G₁⁻¹ := by
            rw [Matrix.nonsing_inv_mul G₂ hG2_u, Matrix.one_mul]
        _ = G₂⁻¹ * (G₂ * L * G₁⁻¹) := by simp only [Matrix.mul_assoc]
        _ = G₂⁻¹ * (L.transpose)⁻¹ := by rw [h1]
    have hLt_u : IsUnit L.transpose.det := by rw [Matrix.det_transpose]; exact hL_u
    calc (G₂⁻¹ * F₂) * L
        = G₂⁻¹ * ((L.transpose)⁻¹ * L.transpose) * F₂ * L := by
            rw [Matrix.nonsing_inv_mul _ hLt_u, Matrix.mul_one]
      _ = (G₂⁻¹ * (L.transpose)⁻¹) * (L.transpose * F₂ * L) := by simp only [Matrix.mul_assoc]
      _ = (L * G₁⁻¹) * F₁ := by rw [← h2, hF]
      _ = L * (G₁⁻¹ * F₁) := by rw [Matrix.mul_assoc]
  have hM2 : ((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) * L = L * ((G₁⁻¹ * F₁) * (G₁⁻¹ * F₁)) := by
    calc ((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) * L
        = (G₂⁻¹ * F₂) * ((G₂⁻¹ * F₂) * L) := by simp only [Matrix.mul_assoc]
      _ = (G₂⁻¹ * F₂) * (L * (G₁⁻¹ * F₁)) := by rw [hM]
      _ = ((G₂⁻¹ * F₂) * L) * (G₁⁻¹ * F₁) := by simp only [Matrix.mul_assoc]
      _ = (L * (G₁⁻¹ * F₁)) * (G₁⁻¹ * F₁) := by rw [hM]
      _ = L * ((G₁⁻¹ * F₁) * (G₁⁻¹ * F₁)) := by simp only [Matrix.mul_assoc]
  have htr_M2 : Matrix.trace ((G₁⁻¹ * F₁) * (G₁⁻¹ * F₁)) =
      Matrix.trace ((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) := by
    have hconj : (G₁⁻¹ * F₁) * (G₁⁻¹ * F₁) = L⁻¹ * ((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) * L := by
      calc (G₁⁻¹ * F₁) * (G₁⁻¹ * F₁)
          = (L⁻¹ * L) * ((G₁⁻¹ * F₁) * (G₁⁻¹ * F₁)) := by rw [hLiL, Matrix.one_mul]
        _ = L⁻¹ * (L * ((G₁⁻¹ * F₁) * (G₁⁻¹ * F₁))) := by simp only [Matrix.mul_assoc]
        _ = L⁻¹ * (((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) * L) := by rw [← hM2]
        _ = L⁻¹ * ((G₂⁻¹ * F₂) * (G₂⁻¹ * F₂)) * L := by simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hLLi, Matrix.one_mul]
  have hTM : maxwellStressOp4 G₂⁻¹ F₂ * L = L * maxwellStressOp4 G₁⁻¹ F₁ := by
    unfold maxwellStressOp4
    rw [Matrix.sub_mul, Matrix.mul_sub, hM2, htr_M2]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hTM2 : (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) * L =
      L * (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁) := by
    calc (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) * L
        = maxwellStressOp4 G₂⁻¹ F₂ * (maxwellStressOp4 G₂⁻¹ F₂ * L) := by
            simp only [Matrix.mul_assoc]
      _ = maxwellStressOp4 G₂⁻¹ F₂ * (L * maxwellStressOp4 G₁⁻¹ F₁) := by rw [hTM]
      _ = (maxwellStressOp4 G₂⁻¹ F₂ * L) * maxwellStressOp4 G₁⁻¹ F₁ := by
            simp only [Matrix.mul_assoc]
      _ = (L * maxwellStressOp4 G₁⁻¹ F₁) * maxwellStressOp4 G₁⁻¹ F₁ := by rw [hTM]
      _ = L * (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁) := by
            simp only [Matrix.mul_assoc]
  have htr_TM2 : Matrix.trace (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁) =
      Matrix.trace (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) := by
    have hconj : maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁ =
        L⁻¹ * (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) * L := by
      calc maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁
          = (L⁻¹ * L) * (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁) := by
              rw [hLiL, Matrix.one_mul]
        _ = L⁻¹ * (L * (maxwellStressOp4 G₁⁻¹ F₁ * maxwellStressOp4 G₁⁻¹ F₁)) := by
              simp only [Matrix.mul_assoc]
        _ = L⁻¹ * ((maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) * L) := by
              rw [← hTM2]
        _ = L⁻¹ * (maxwellStressOp4 G₂⁻¹ F₂ * maxwellStressOp4 G₂⁻¹ F₂) * L := by
              simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hLLi, Matrix.one_mul]
  exact ⟨hM, hTM, htr_TM2⟩

/-- Positive Rainich spectral projector `P_+ = (2 μ)⁻¹ (μ I + T_M)`. -/
def rainichProjPlus4 (μ : ℝ) (TM : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 * μ)⁻¹ • (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM)

/-- Negative Rainich spectral projector `P_- = (2 μ)⁻¹ (μ I - T_M)`. -/
def rainichProjMinus4 (μ : ℝ) (TM : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 * μ)⁻¹ • (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM)

/-- Action `Vec4 → Vec4` of a `4 × 4` matrix `A` on `EuclideanSpace ℝ (Fin 4)`. -/
def matAct4 (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i => ∑ j : Fin 4, A i j * v j

@[simp] lemma matAct4_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) (i : Fin 4) :
    matAct4 A v i = ∑ j : Fin 4, A i j * v j := rfl

lemma matAct4_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    matAct4 (A * B) v = matAct4 A (matAct4 B v) := by
  ext i
  simp only [matAct4_apply, Matrix.mul_apply, Fin.sum_univ_four]
  ring

lemma matAct4_one (v : Vec4) : matAct4 (1 : Matrix (Fin 4) (Fin 4) ℝ) v = v := by
  ext i; fin_cases i <;> simp [matAct4, Fin.sum_univ_four]

lemma matAct4_add (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    matAct4 (A + B) v = matAct4 A v + matAct4 B v := by
  ext i; simp only [matAct4_apply, Matrix.add_apply, PiLp.add_apply, Fin.sum_univ_four]; ring

lemma matAct4_sub (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    matAct4 (A - B) v = matAct4 A v - matAct4 B v := by
  ext i; simp only [matAct4_apply, Matrix.sub_apply, PiLp.sub_apply, Fin.sum_univ_four]; ring

lemma matAct4_smul_mat (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    matAct4 (c • A) v = c • matAct4 A v := by
  ext i
  simp only [matAct4_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

lemma matAct4_smul_vec (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : Vec4) :
    matAct4 A (c • v) = c • matAct4 A v := by
  ext i
  simp only [matAct4_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

lemma bilinForm4_matAct4_left (M A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    bilinForm4 M (matAct4 A u) v = bilinForm4 (A.transpose * M) u v := by
  unfold bilinForm4
  simp only [matAct4_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

lemma bilinForm4_matAct4_right (M A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    bilinForm4 M u (matAct4 A v) = bilinForm4 (M * A) u v := by
  unfold bilinForm4
  simp only [matAct4_apply, Matrix.mul_apply, Fin.sum_univ_four]
  ring

lemma bilinForm4_matAct4_both (M L : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    bilinForm4 M (matAct4 L u) (matAct4 L v) = bilinForm4 (L.transpose * M * L) u v := by
  rw [bilinForm4_matAct4_left, bilinForm4_matAct4_right]

lemma rainichProj_identities {μ : ℝ} {G TM : Matrix (Fin 4) (Fin 4) ℝ}
    (hμ : μ ≠ 0) (hsq : TM * TM = (μ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (hsa : G * TM = TM.transpose * G) :
    let P_p := rainichProjPlus4 μ TM
    let P_m := rainichProjMinus4 μ TM
    P_p + P_m = 1 ∧
    P_p * P_p = P_p ∧
    P_m * P_m = P_m ∧
    P_p * P_m = 0 ∧
    P_m * P_p = 0 ∧
    G * P_p = P_p.transpose * G ∧
    G * P_m = P_m.transpose * G ∧
    (∀ u v : Vec4, bilinForm4 G (matAct4 P_p u) v = bilinForm4 G u (matAct4 P_p v)) ∧
    (∀ u v : Vec4, bilinForm4 G (matAct4 P_m u) v = bilinForm4 G u (matAct4 P_m v)) ∧
    (∀ u : Vec4, quadForm4 G u = quadForm4 G (matAct4 P_p u) + quadForm4 G (matAct4 P_m u)) := by
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  have h4μ2 : (2 * μ)⁻¹ * (2 * μ)⁻¹ = (4 * μ ^ 2)⁻¹ := by field_simp [hμ]; ring
  dsimp only
  have hsum : rainichProjPlus4 μ TM + rainichProjMinus4 μ TM = 1 := by
    ext i j
    unfold rainichProjPlus4 rainichProjMinus4
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    field_simp [hμ]; ring
  have hpp : rainichProjPlus4 μ TM * rainichProjPlus4 μ TM = rainichProjPlus4 μ TM := by
    unfold rainichProjPlus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4μ2]
    have hexp : (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM) *
        (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM) =
        (2 * μ) • (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hexp, smul_smul]
    have hc : (4 * μ ^ 2)⁻¹ * (2 * μ) = (2 * μ)⁻¹ := by field_simp [hμ]; ring
    rw [hc]
  have hmm : rainichProjMinus4 μ TM * rainichProjMinus4 μ TM = rainichProjMinus4 μ TM := by
    unfold rainichProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4μ2]
    have hexp : (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM) *
        (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM) =
        (2 * μ) • (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hsq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hexp, smul_smul]
    have hc : (4 * μ ^ 2)⁻¹ * (2 * μ) = (2 * μ)⁻¹ := by field_simp [hμ]; ring
    rw [hc]
  have hpm : rainichProjPlus4 μ TM * rainichProjMinus4 μ TM = 0 := by
    unfold rainichProjPlus4 rainichProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp : (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM) *
        (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM) = 0 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hsq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    rw [hexp, smul_zero]
  have hmp : rainichProjMinus4 μ TM * rainichProjPlus4 μ TM = 0 := by
    unfold rainichProjPlus4 rainichProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp : (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - TM) *
        (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + TM) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hsq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    rw [hexp, smul_zero]
  have hsa_p : G * rainichProjPlus4 μ TM = (rainichProjPlus4 μ TM).transpose * G := by
    unfold rainichProjPlus4
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.transpose_add, Matrix.add_mul, hsa]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul]
  have hsa_m : G * rainichProjMinus4 μ TM = (rainichProjMinus4 μ TM).transpose * G := by
    unfold rainichProjMinus4
    rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.transpose_sub, Matrix.sub_mul, hsa]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul]
  have hbil_p : ∀ u v : Vec4,
      bilinForm4 G (matAct4 (rainichProjPlus4 μ TM) u) v =
        bilinForm4 G u (matAct4 (rainichProjPlus4 μ TM) v) := by
    intro u v
    rw [bilinForm4_matAct4_left, bilinForm4_matAct4_right, hsa_p]
  have hbil_m : ∀ u v : Vec4,
      bilinForm4 G (matAct4 (rainichProjMinus4 μ TM) u) v =
        bilinForm4 G u (matAct4 (rainichProjMinus4 μ TM) v) := by
    intro u v
    rw [bilinForm4_matAct4_left, bilinForm4_matAct4_right, hsa_m]
  have hquad : ∀ u : Vec4,
      quadForm4 G u =
        quadForm4 G (matAct4 (rainichProjPlus4 μ TM) u) +
        quadForm4 G (matAct4 (rainichProjMinus4 μ TM) u) := by
    intro u
    have hu : u = matAct4 (rainichProjPlus4 μ TM) u + matAct4 (rainichProjMinus4 μ TM) u := by
      rw [← matAct4_add, hsum, matAct4_one]
    have horth1 : bilinForm4 G (matAct4 (rainichProjPlus4 μ TM) u)
        (matAct4 (rainichProjMinus4 μ TM) u) = 0 := by
      rw [hbil_p, ← matAct4_mul, hpm]
      unfold bilinForm4
      simp [matAct4]
    have horth2 : bilinForm4 G (matAct4 (rainichProjMinus4 μ TM) u)
        (matAct4 (rainichProjPlus4 μ TM) u) = 0 := by
      rw [hbil_m, ← matAct4_mul, hmp]
      unfold bilinForm4
      simp [matAct4]
    conv_lhs => rw [hu]
    have hexp : quadForm4 G (matAct4 (rainichProjPlus4 μ TM) u +
        matAct4 (rainichProjMinus4 μ TM) u) =
        quadForm4 G (matAct4 (rainichProjPlus4 μ TM) u) +
        bilinForm4 G (matAct4 (rainichProjPlus4 μ TM) u) (matAct4 (rainichProjMinus4 μ TM) u) +
        bilinForm4 G (matAct4 (rainichProjMinus4 μ TM) u) (matAct4 (rainichProjPlus4 μ TM) u) +
        quadForm4 G (matAct4 (rainichProjMinus4 μ TM) u) := by
      unfold quadForm4 bilinForm4
      simp only [PiLp.add_apply, Fin.sum_univ_four]
      ring
    rw [hexp, horth1, horth2]
    ring
  exact ⟨hsum, hpp, hmm, hpm, hmp, hsa_p, hsa_m, hbil_p, hbil_m, hquad⟩

/-! ### 2. Horizon Rainich Evaluation, Axis-Pole Calibration, and Uniform Transition Bound -/

/-- Mixed `(1, 1)` Papapetrou operator `M(x) = (g(x))⁻¹ * F(x)`. -/
def papapetrouMixed4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (g x)⁻¹ * papapetrouForm4 g T x

/-- Trace-free mixed `(1, 1)` Papapetrou–Maxwell stress operator `T_M(x)`. -/
def papapetrouStress4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  maxwellStressOp4 (g x)⁻¹ (papapetrouForm4 g T x)

/-- Nonnegative Rainich spectral scale `μ(x) = √((1 / 4) tr(T_M(x)²))`. -/
def papapetrouMu4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g T x * papapetrouStress4 g T x))

/-- Positive Rainich spectral projector `P_+(x) = (2 μ(x))⁻¹ (μ(x) I + T_M(x))`. -/
def papapetrouProjPlus4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  rainichProjPlus4 (papapetrouMu4 g T x) (papapetrouStress4 g T x)

/-- Projected stationary vector field `u_+(x) = P_+(x) *ᵥ T(x)`. -/
def papapetrouProjVec4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : Vec4 :=
  matAct4 (papapetrouProjPlus4 g T x) (T x)

/-- Canonical Rainich-projected Lorentzian norm scalar `Q(x) = g_x(P_+(x) T(x), P_+(x) T(x))`. -/
def papapetrouNormScalar4 (g : Sym2Field4) (T : VecField4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (papapetrouProjVec4 g T x)

/-- Pullback / equivariance covariance of `papapetrouMixed4`, `papapetrouStress4`,
`papapetrouMu4`, `papapetrouProjPlus4`, `papapetrouProjVec4`, and `papapetrouNormScalar4`
under any smooth local diffeomorphism `Φ : U₁ → U₂` intertwining `T₁` and `T₂`. -/
lemma papapetrou_pullback_invariance
    {U₁ U₂ : Set Vec4} (hOpen₁ : IsOpen U₁) (hOpen₂ : IsOpen U₂)
    {Φ : Vec4 → Vec4} (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ U₁) (hΦ_maps : MapsTo Φ U₁ U₂)
    (hΦ_det : ∀ z ∈ U₁, (jacobianMat4 Φ z).det ≠ 0)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U₂)
    (hg_det : ∀ x ∈ U₂, (g x).det ≠ 0)
    {T₁ T₂ : VecField4} (hT₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) T₂ U₂)
    (hΦ_T : ∀ z ∈ U₁, fderiv ℝ Φ z (T₁ z) = T₂ (Φ z)) :
    let g₁ := pullbackSym2_4 Φ g
    ∀ z ∈ U₁,
      let J := jacobianMat4 Φ z
      papapetrouMixed4 g T₂ (Φ z) * J = J * papapetrouMixed4 g₁ T₁ z ∧
      papapetrouStress4 g T₂ (Φ z) * J = J * papapetrouStress4 g₁ T₁ z ∧
      papapetrouMu4 g₁ T₁ z = papapetrouMu4 g T₂ (Φ z) ∧
      papapetrouProjPlus4 g T₂ (Φ z) * J = J * papapetrouProjPlus4 g₁ T₁ z ∧
      papapetrouProjVec4 g T₂ (Φ z) = matAct4 J (papapetrouProjVec4 g₁ T₁ z) ∧
      papapetrouNormScalar4 g₁ T₁ z = papapetrouNormScalar4 g T₂ (Φ z) := by
  intro g₁ z hz
  dsimp only
  let J := jacobianMat4 Φ z
  have hx₂ : Φ z ∈ U₂ := hΦ_maps hz
  have hdet_J : J.det ≠ 0 := hΦ_det z hz
  have hdet_g₂ : (g (Φ z)).det ≠ 0 := hg_det (Φ z) hx₂
  have hdet_g₁ : (g₁ z).det ≠ 0 := by
    change (J.transpose * g (Φ z) * J).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdet_J hdet_g₂) hdet_J
  have hF_pb : J.transpose * papapetrouForm4 g T₂ (Φ z) * J = papapetrouForm4 g₁ T₁ z :=
    (papapetrouForm4_pullback_eq hOpen₁ hOpen₂ hΦ_sm hΦ_maps hg_sm hT₂_sm hΦ_T z hz).symm
  have hconj := maxwellMixed_and_stress_conj hdet_g₁ hdet_g₂ hdet_J rfl hF_pb
  have hM : papapetrouMixed4 g T₂ (Φ z) * J = J * papapetrouMixed4 g₁ T₁ z := hconj.1
  have hTM : papapetrouStress4 g T₂ (Φ z) * J = J * papapetrouStress4 g₁ T₁ z := hconj.2.1
  have hμ : papapetrouMu4 g₁ T₁ z = papapetrouMu4 g T₂ (Φ z) := by
    unfold papapetrouMu4 papapetrouStress4
    rw [hconj.2.2]
  have hPp : papapetrouProjPlus4 g T₂ (Φ z) * J = J * papapetrouProjPlus4 g₁ T₁ z := by
    unfold papapetrouProjPlus4 rainichProjPlus4
    rw [hμ, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hTM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hJT : matAct4 J (T₁ z) = T₂ (Φ z) := by
    have hΦd : DifferentiableAt ℝ Φ z :=
      (hΦ_sm.contDiffAt (hOpen₁.mem_nhds hz)).differentiableAt (by simp)
    rw [← hΦ_T z hz]
    ext μ
    have hv : T₁ z = ∑ a : Fin 4, (T₁ z a) • basisVec4 a := vec4_eq_sum_basis (T₁ z)
    conv_rhs => rw [hv]
    rw [map_sum]
    simp only [matAct4_apply, Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply,
      smul_eq_mul]
    have hcoord : ∀ a : Fin 4, J μ a = (fderiv ℝ Φ z (basisVec4 a)) μ := by
      intro a
      let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
      have hc : HasFDerivAt (fun w => pr (Φ w)) (pr.comp (fderiv ℝ Φ z)) z :=
        pr.hasFDerivAt.comp z hΦd.hasFDerivAt
      change fderiv ℝ (fun w => pr (Φ w)) z (basisVec4 a) = pr (fderiv ℝ Φ z (basisVec4 a))
      rw [hc.fderiv]; rfl
    simp_rw [hcoord]
    ring
  have hu : papapetrouProjVec4 g T₂ (Φ z) = matAct4 J (papapetrouProjVec4 g₁ T₁ z) := by
    unfold papapetrouProjVec4
    rw [← hJT, ← matAct4_mul, hPp, matAct4_mul]
  have hQ : papapetrouNormScalar4 g₁ T₁ z = papapetrouNormScalar4 g T₂ (Φ z) := by
    unfold papapetrouNormScalar4 quadForm4
    rw [hu, bilinForm4_matAct4_both]
    rfl
  exact ⟨hM, hTM, hμ, hPp, hu, hQ⟩

/-- Smoothness (`C^∞`) of `papapetrouMixed4`, `papapetrouStress4`, and (where `tr(T_M²) > 0`)
`papapetrouMu4`, `papapetrouProjPlus4`, `papapetrouProjVec4`, and `papapetrouNormScalar4`. -/
lemma contDiffOn_papapetrou_fields
    {U : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hg_det : ∀ x ∈ U, (g x).det ≠ 0)
    {T : VecField4} (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T U) :
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouMixed4 g T x a b) U) ∧
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouStress4 g T x a b) U) ∧
    (∀ {V : Set Vec4}, V ⊆ U →
      (∀ x ∈ V, 0 < (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g T x * papapetrouStress4 g T x)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouMu4 g T) V ∧
      (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouProjPlus4 g T x a b) V) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouProjVec4 g T) V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouNormScalar4 g T) V) := by
  have hginv_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ a b) U :=
    contDiffOn_matrix4_inv hg_sm hg_det
  have hF_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouForm4 g T x a b) U :=
    contDiffOn_papapetrouForm4 hOpen hg_sm hT_sm
  have hM_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouMixed4 g T x a b) U := by
    intro a b
    have hfn : (fun x => papapetrouMixed4 g T x a b) =
        fun x => ∑ k : Fin 4, (g x)⁻¹ a k * papapetrouForm4 g T x k b := by
      ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun k _ => (hginv_sm a k).mul (hF_sm k b)
  have hM2_sm : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (papapetrouMixed4 g T x * papapetrouMixed4 g T x) a b) U := by
    intro a b
    have hfn : (fun x => (papapetrouMixed4 g T x * papapetrouMixed4 g T x) a b) =
        fun x => ∑ k : Fin 4, papapetrouMixed4 g T x a k * papapetrouMixed4 g T x k b := by
      ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun k _ => (hM_sm a k).mul (hM_sm k b)
  have hTM_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouStress4 g T x a b) U := by
    intro a b
    have hfn : (fun x => papapetrouStress4 g T x a b) =
        fun x => (papapetrouMixed4 g T x * papapetrouMixed4 g T x) a b -
          ((1 / 4 : ℝ) * ∑ k : Fin 4, (papapetrouMixed4 g T x * papapetrouMixed4 g T x) k k) *
            (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := by
      ext x; rfl
    rw [hfn]
    exact (hM2_sm a b).sub
      ((contDiffOn_const.mul (ContDiffOn.sum fun k _ => hM2_sm k k)).mul contDiffOn_const)
  refine ⟨hM_sm, hTM_sm, ?_⟩
  intro V hVU hpos
  let q_fn : Vec4 → ℝ := fun x =>
    (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
      papapetrouStress4 g T x a b * papapetrouStress4 g T x b a
  have hq_eq : ∀ x : Vec4,
      (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g T x * papapetrouStress4 g T x) = q_fn x := by
    intro x; rfl
  have hq_sm : ContDiffOn ℝ (⊤ : ℕ∞) q_fn V :=
    contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hTM_sm a b).mono hVU).mul ((hTM_sm b a).mono hVU))
  have hμ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouMu4 g T) V := by
    intro x hx
    have hqx : 0 < q_fn x := by rw [← hq_eq]; exact hpos x hx
    have hc : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun y => Real.sqrt (q_fn y)) V x :=
      (ContDiffAt.sqrt (contDiffAt_id) hqx.ne').comp_contDiffWithinAt x (hq_sm x hx)
    exact hc.congr (fun y _ => by unfold papapetrouMu4; rw [hq_eq]) (by unfold papapetrouMu4; rw [hq_eq])
  have hμ_ne : ∀ x ∈ V, 2 * papapetrouMu4 g T x ≠ 0 := by
    intro x hx
    have hm : 0 < papapetrouMu4 g T x := Real.sqrt_pos.mpr ( hpos x hx )
    linarith
  have hPp_sm : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouProjPlus4 g T x a b) V := by
    intro a b
    have hfn : (fun x => papapetrouProjPlus4 g T x a b) =
        fun x => (2 * papapetrouMu4 g T x)⁻¹ *
          (papapetrouMu4 g T x * (1 : Matrix (Fin 4) (Fin 4) ℝ) a b +
           papapetrouStress4 g T x a b) := by
      ext x; rfl
    rw [hfn]
    exact ((contDiffOn_const.mul hμ_sm).inv hμ_ne).mul
      ((hμ_sm.mul contDiffOn_const).add ((hTM_sm a b).mono hVU))
  have hT_coord : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => T x b) V :=
    fun b => (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp_contDiffOn (hT_sm.mono hVU)
  have hu_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => papapetrouProjVec4 g T x a) V := by
    intro a
    have hfn : (fun x => papapetrouProjVec4 g T x a) =
        fun x => ∑ b : Fin 4, papapetrouProjPlus4 g T x a b * T x b := by
      ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun b _ => (hPp_sm a b).mul (hT_coord b)
  have hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouProjVec4 g T) V := by
    have hfn : papapetrouProjVec4 g T =
        fun x => ∑ a : Fin 4, (papapetrouProjVec4 g T x a) • basisVec4 a := by
      ext x i; fin_cases i <;> simp [Fin.sum_univ_four, basisVec4]
    rw [hfn]
    exact ContDiffOn.sum fun a _ => (hu_coord a).smul contDiffOn_const
  have hQ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouNormScalar4 g T) V := by
    have hfn : papapetrouNormScalar4 g T =
        fun x => ∑ a : Fin 4, ∑ b : Fin 4,
          g x a b * papapetrouProjVec4 g T x a * papapetrouProjVec4 g T x b := by
      ext x; rfl
    rw [hfn]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (((hg_sm a b).mono hVU).mul (hu_coord a)).mul (hu_coord b)
  exact ⟨hμ_sm, hPp_sm, hu_sm, hQ_sm⟩

private lemma add_smul_basisVec4_coord_cc (w : Vec4) (b c : Fin 4) (t : ℝ) :
    (w + t • basisVec4 b) c = w c + (if c = b then t else 0) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_cc,
    mul_ite, mul_one, mul_zero]

private lemma mkVec3_coord_cc (a b c : ℝ) :
    mkVec3 a b c 0 = a ∧ mkVec3 a b c 1 = b ∧ mkVec3 a b c 2 = c :=
  ⟨rfl, rfl, rfl⟩

private lemma forall_fin3_cc {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i => by fin_cases i <;> assumption

private lemma hasDerivAt_line_pderiv4 {f : Vec4 → ℝ} {w : Vec4}
    (hd : DifferentiableAt ℝ f w) (c : Fin 4) :
    HasDerivAt (fun r : ℝ => f (w + r • basisVec4 c)) (pderiv4 c f w) 0 := by
  have hlin : HasDerivAt (fun r : ℝ => w + r • basisVec4 c) (basisVec4 c) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) w).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c))
  have hw0 : w + (0 : ℝ) • basisVec4 c = w := by simp
  have hd0 : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • basisVec4 c) := by
    rw [hw0]; exact hd.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := f) (f := fun r : ℝ => w + r • basisVec4 c) 0 hd0 hlin

/-- Smoothness, Lorentzian nondegeneracy, and `(w₀, w₃)`-translation invariance of
`g_cp = pullbackSym2_4 modelNonpoleChart4 g_W` on `modelNonpoleBox4 r₂`. -/
private lemma modelNonpole_g_cp_invariance
    {g_W g_cp : Sym2Field4} {r₂ : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z) :
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_cp w a b) (modelNonpoleBox4 r₂)) ∧
    (∀ w ∈ modelNonpoleBox4 r₂, (g_cp w).IsSymm ∧ (g_cp w).det ≠ 0) ∧
    (∀ w ∈ modelNonpoleBox4 r₂, ∀ a b : Fin 4,
      pderiv4 0 (fun u => g_cp u a b) w = 0 ∧
      pderiv4 3 (fun u => g_cp u a b) w = 0) := by
  let B := modelNonpoleBox4 r₂
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hJ_sm := contDiffOn_jacobianMat4 hOpenB hnp.1
  have hgcp_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_cp w a b) B := by
    intro a b
    have hfn : (fun w => g_cp w a b) =
        fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 modelNonpoleChart4 w μ a * g_W (modelNonpoleChart4 w) μ ν *
            jacobianMat4 modelNonpoleChart4 w ν b := by
      ext w; rw [hg_cp]; unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hVacW.smooth μ ν).comp hnp.1 hnp.2.1)).mul (hJ_sm ν b)
  have hgcp_symm_det : ∀ w ∈ B, (g_cp w).IsSymm ∧ (g_cp w).det ≠ 0 := by
    intro w hw
    have hLor := isLorentzianMatrix4_pullback
      (hVacW.lorentzian (modelNonpoleChart4 w) (hnp.2.1 hw)) (hnp.2.2 w hw).2.2
    change IsLorentzianMatrix4 (pullbackSym2_4 modelNonpoleChart4 g_W w) at hLor
    rw [← hg_cp] at hLor
    exact ⟨hLor.isSymm, hLor.det_neg.ne⟩
  have hshift0_mem : ∀ w ∈ B, ∀ t : ℝ, w + t • basisVec4 0 ∈ B := by
    intro w hw t
    refine ⟨?_, ?_⟩ <;>
      (rw [add_smul_basisVec4_coord_cc]; simp [hw.1, hw.2])
  have hshift3_mem : ∀ w ∈ B, ∀ t : ℝ, w + t • basisVec4 3 ∈ B := by
    intro w hw t
    refine ⟨?_, ?_⟩ <;>
      (rw [add_smul_basisVec4_coord_cc]; simp [hw.1, hw.2])
  have hshift0_eq : ∀ t : ℝ, ∀ u : Vec4,
      modelNonpoleChart4 (u + t • basisVec4 0) = modelShellFlowT4 t (modelNonpoleChart4 u) := by
    intro t u
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      simp [modelNonpoleChart4, modelShellFlowT4, mkShell4, sphereChart2, basisVec4, add_comm]
  have hshift3_eq : ∀ t : ℝ, ∀ u : Vec4,
      modelNonpoleChart4 (u + t • basisVec4 3) = modelShellFlowZ4 t (modelNonpoleChart4 u) := by
    intro t u
    have hrot : sphereChart2 (u 2) (u 3 + t) = rotZ3 t (sphereChart2 (u 2) (u 3)) := by
      ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
        (dsimp only [rotZ3, sphereChart2];
         simp only [mkVec3_coord_cc, Real.cos_add, Real.sin_add]; try ring)
    have h1 : (u + t • basisVec4 3) 1 = u 1 := by rw [add_smul_basisVec4_coord_cc]; simp
    have h2 : (u + t • basisVec4 3) 2 = u 2 := by rw [add_smul_basisVec4_coord_cc]; simp
    have h3 : (u + t • basisVec4 3) 3 = u 3 + t := by rw [add_smul_basisVec4_coord_cc]; simp
    have h0 : (u + t • basisVec4 3) 0 = u 0 := by rw [add_smul_basisVec4_coord_cc]; simp
    have hrot_smul : ∀ (c : ℝ) (v : Vec3), rotZ3 t (c • v) = c • rotZ3 t v := by
      intro c v; ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
        (dsimp only [rotZ3];
         simp only [mkVec3_coord_cc, PiLp.smul_apply, smul_eq_mul]; try ring)
    unfold modelNonpoleChart4 modelShellFlowZ4
    have hm0 : (mkShell4 (u 0) ((2 + u 1) • sphereChart2 (u 2) (u 3))) 0 = u 0 := rfl
    rw [h0, h1, h2, h3, hrot, hm0, spatialVec3_mkShell4, hrot_smul]
  have hjac_trans : ∀ (c : Fin 4) (t : ℝ) (w : Vec4),
      jacobianMat4 (fun u : Vec4 => u + t • basisVec4 c) w = 1 := by
    intro c t w
    ext μ ν
    have hd : DifferentiableAt ℝ (fun u : Vec4 => (u + t • basisVec4 c) μ) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt.comp w
        (differentiableAt_id.add (differentiableAt_const _))
    unfold jacobianMat4
    apply pderiv4_eq_of_hasDerivAt_line ν hd
    have hfn : (fun s : ℝ => ((w + s • basisVec4 ν) + t • basisVec4 c) μ) =
        fun s : ℝ => (w μ + (if μ = c then t else 0)) + s * (if μ = ν then 1 else 0) := by
      ext s
      rw [add_smul_basisVec4_coord_cc, add_smul_basisVec4_coord_cc]
      by_cases hμν : μ = ν <;> simp [hμν, add_left_comm, add_comm]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => s * (if μ = ν then (1 : ℝ) else 0))
        (if μ = ν then 1 else 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (if μ = ν then (1 : ℝ) else 0)
    have h2 := (hasDerivAt_const (0 : ℝ) (w μ + (if μ = c then t else 0))).fun_add h1
    rw [zero_add] at h2
    simpa [Matrix.one_apply] using h2
  have hgcp_shift0 : ∀ w ∈ B, ∀ t : ℝ, g_cp (w + t • basisVec4 0) = g_cp w := by
    intro w hw t
    rw [hg_cp]
    have hd_tr : DifferentiableAt ℝ (fun u : Vec4 => u + t • basisVec4 0) w :=
      differentiableAt_id.add (differentiableAt_const _)
    have hd_χ_sh : DifferentiableAt ℝ modelNonpoleChart4 (w + t • basisVec4 0) :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds (hshift0_mem w hw t))).differentiableAt (by simp)
    have hd_χ : DifferentiableAt ℝ modelNonpoleChart4 w :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hd_flT : DifferentiableAt ℝ (modelShellFlowT4 t) (modelNonpoleChart4 w) :=
      differentiableAt_id.add (differentiableAt_const _)
    have hpb1 : pullbackSym2_4 (fun u : Vec4 => u + t • basisVec4 0)
        (pullbackSym2_4 modelNonpoleChart4 g_W) w =
        pullbackSym2_4 modelNonpoleChart4 g_W (w + t • basisVec4 0) := by
      unfold pullbackSym2_4
      rw [hjac_trans 0 t w, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hcomp : (modelNonpoleChart4 ∘ fun u : Vec4 => u + t • basisVec4 0) =
        (modelShellFlowT4 t ∘ modelNonpoleChart4) := by
      ext u μ; exact congr_arg (fun v : Vec4 => v μ) (hshift0_eq t u)
    have hpb2 := pullbackSym2_4_comp_eq (g := g_W) hd_χ hd_flT
    rw [← hpb1, pullbackSym2_4_comp_eq hd_tr hd_χ_sh, hcomp, ← hpb2]
    have hflT_pb : pullbackSym2_4 (modelShellFlowT4 t) g_W (modelNonpoleChart4 w) =
        g_W (modelNonpoleChart4 w) := by
      unfold pullbackSym2_4
      rw [show jacobianMat4 (modelShellFlowT4 t) (modelNonpoleChart4 w) = 1 from
        hjac_trans 0 t (modelNonpoleChart4 w)]
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
          hflowT_g t (modelNonpoleChart4 w) (hnp.2.1 hw)]
    unfold pullbackSym2_4
    rw [show (jacobianMat4 (modelShellFlowT4 t) (modelNonpoleChart4 w)).transpose *
        g_W (modelShellFlowT4 t (modelNonpoleChart4 w)) *
        jacobianMat4 (modelShellFlowT4 t) (modelNonpoleChart4 w) =
        pullbackSym2_4 (modelShellFlowT4 t) g_W (modelNonpoleChart4 w) from rfl, hflT_pb]
  have hgcp_shift3 : ∀ w ∈ B, ∀ t : ℝ, g_cp (w + t • basisVec4 3) = g_cp w := by
    intro w hw t
    rw [hg_cp]
    have hd_tr : DifferentiableAt ℝ (fun u : Vec4 => u + t • basisVec4 3) w :=
      differentiableAt_id.add (differentiableAt_const _)
    have hd_χ_sh : DifferentiableAt ℝ modelNonpoleChart4 (w + t • basisVec4 3) :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds (hshift3_mem w hw t))).differentiableAt (by simp)
    have hd_χ : DifferentiableAt ℝ modelNonpoleChart4 w :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hd_flZ : DifferentiableAt ℝ (modelShellFlowZ4 t) (modelNonpoleChart4 w) :=
      ((contDiff_modelShellFlowZ4.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt
        (by simp)
    have hpb1 : pullbackSym2_4 (fun u : Vec4 => u + t • basisVec4 3)
        (pullbackSym2_4 modelNonpoleChart4 g_W) w =
        pullbackSym2_4 modelNonpoleChart4 g_W (w + t • basisVec4 3) := by
      unfold pullbackSym2_4
      rw [hjac_trans 3 t w, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hcomp : (modelNonpoleChart4 ∘ fun u : Vec4 => u + t • basisVec4 3) =
        (modelShellFlowZ4 t ∘ modelNonpoleChart4) := by
      ext u μ; exact congr_arg (fun v : Vec4 => v μ) (hshift3_eq t u)
    have hpb2 := pullbackSym2_4_comp_eq (g := g_W) hd_χ hd_flZ
    rw [← hpb1, pullbackSym2_4_comp_eq hd_tr hd_χ_sh, hcomp, ← hpb2]
    have hflZ_pb := hflowZ_g t (modelNonpoleChart4 w) (hnp.2.1 hw)
    unfold pullbackSym2_4 at hflZ_pb ⊢
    rw [hflZ_pb]
  refine ⟨hgcp_sm, hgcp_symm_det, fun w hw a b => ?_⟩
  have hd : DifferentiableAt ℝ (fun u => g_cp u a b) w :=
    ((hgcp_sm a b).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
  refine ⟨pderiv4_eq_of_hasDerivAt_line 0 hd ?_, pderiv4_eq_of_hasDerivAt_line 3 hd ?_⟩
  · have hfn : (fun t : ℝ => g_cp (w + t • basisVec4 0) a b) = fun _ => g_cp w a b := by
      ext t; rw [hgcp_shift0 w hw t]
    rw [hfn]; exact hasDerivAt_const 0 _
  · have hfn : (fun t : ℝ => g_cp (w + t • basisVec4 3) a b) = fun _ => g_cp w a b := by
      ext t; rw [hgcp_shift3 w hw t]
    rw [hfn]; exact hasDerivAt_const 0 _

/-- Differentiability of `x ↦ modelShellPsi04 r x` on `Vec3` away from the origin (`x ≠ 0`). -/
lemma differentiableAt_modelShellPsi04_snd (r : ℝ) {q : Vec3} (hq_ne : q ≠ 0) :
    DifferentiableAt ℝ (modelShellPsi04 r) q := by
  have hfn : modelShellPsi04 r =
      fun x : Vec3 =>
        ((2 + r) * (‖x‖⁻¹ * x 0)) • basisVec4 1 +
        ((2 + r) * (‖x‖⁻¹ * x 1)) • basisVec4 2 +
        ((2 + r) * (‖x‖⁻¹ * x 2)) • basisVec4 3 := by
    ext x μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      (simp only [modelShellPsi04, mkShell4, radProjS2,
         PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_cc];
       norm_num)
  rw [hfn]
  have hnorm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
  have hdn : DifferentiableAt ℝ (fun x : Vec3 => ‖x‖⁻¹) q :=
    ((contDiffAt_norm ℝ hq_ne : ContDiffAt ℝ (⊤ : ℕ∞) norm q).differentiableAt (by simp)).inv hnorm_ne
  have hdc : ∀ i : Fin 3, DifferentiableAt ℝ (fun x : Vec3 => (2 + r) * (‖x‖⁻¹ * x i)) q :=
    fun i => (differentiableAt_const (2 + r)).mul
      (hdn.mul (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt)
  exact (((hdc 0).smul_const (basisVec4 1)).add ((hdc 1).smul_const (basisVec4 2))).add
    ((hdc 2).smul_const (basisVec4 3))

/-- Jacobian column vectors of `modelNonpoleChart4` expressed via `modelShellPsi04`. -/
private lemma modelNonpole_col_vectors
    {g_W g_cp : Sym2Field4} {a₀ r₂ : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀)
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    {w : Vec4} (hw : w ∈ modelNonpoleBox4 r₂) :
    let r := w 1; let y := w 2; let φ := w 3
    let q := sphereChart2 y φ
    let z0 := modelShellPsi04 r q
    let s_y := Real.sqrt (1 - y ^ 2)
    let u_y := mkVec3 (-y / s_y * Real.cos φ) (-y / s_y * Real.sin φ) 1
    let u_φ := mkVec3 (-q 1) (q 0) 0
    (∀ a b : Fin 4,
      g_cp w a b =
        bilinForm4 (g_W z0)
          (matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 a))
          (matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 b))) ∧
    q ∈ unitSphere2 ∧
    @inner ℝ Vec3 _ q u_y = 0 ∧
    q 0 * u_y 1 - q 1 * u_y 0 = 0 ∧
    @inner ℝ Vec3 _ u_y u_y = 1 / (1 - y ^ 2) ∧
    @inner ℝ Vec3 _ q u_φ = 0 ∧
    @inner ℝ Vec3 _ u_y u_φ = 0 ∧
    @inner ℝ Vec3 _ u_φ u_φ = 1 - y ^ 2 ∧
    q 0 * u_φ 1 - q 1 * u_φ 0 = 1 - y ^ 2 ∧
    matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 0) = modelShellT4 z0 ∧
    matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 1) =
      (a₀ ^ 2 * (1 + y ^ 2)) • modelShellL04 a₀ z0 ∧
    matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 2) =
      fderiv ℝ (modelShellPsi04 r) q u_y ∧
    matAct4 (jacobianMat4 modelNonpoleChart4 w) (basisVec4 3) = modelShellZ4 z0 ∧
    modelShellZ4 z0 = fderiv ℝ (modelShellPsi04 r) q u_φ := by
  let B := modelNonpoleBox4 r₂
  let χ := modelNonpoleChart4
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₂_pos hr₂_half ha₀
  intro r y φ q z0 s_y u_y u_φ
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
  have hsy_pos : 0 < s_y := Real.sqrt_pos.mpr h1y_pos
  have hsy_sq : s_y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y_pos.le
  have hq_S2 : q ∈ unitSphere2 :=
    sphereChart2_mem_unitSphere2 (Ioo_subset_Icc_self hw.2) φ
  have hq_O : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hq_c : q 0 = s_y * Real.cos φ ∧ q 1 = s_y * Real.sin φ ∧ q 2 = y :=
    ⟨rfl, rfl, rfl⟩
  have huy_c : u_y 0 = -y / s_y * Real.cos φ ∧ u_y 1 = -y / s_y * Real.sin φ ∧ u_y 2 = 1 :=
    ⟨rfl, rfl, rfl⟩
  have huφ_c : u_φ 0 = -q 1 ∧ u_φ 1 = q 0 ∧ u_φ 2 = 0 :=
    ⟨rfl, rfl, rfl⟩
  have hmat_col_apply : ∀ (c μ : Fin 4),
      matAct4 (jacobianMat4 χ w) (basisVec4 c) μ = jacobianMat4 χ w μ c := by
    intro c μ
    simp only [matAct4_apply, basisVec4_coord_cc, Fin.sum_univ_four]
    fin_cases c <;> simp
  have hcol_bilin : ∀ a b : Fin 4,
      g_cp w a b =
        bilinForm4 (g_W z0)
          (matAct4 (jacobianMat4 χ w) (basisVec4 a))
          (matAct4 (jacobianMat4 χ w) (basisVec4 b)) := by
    intro a b
    have hχ_eq : χ w = modelShellFlowT4 (w 0) z0 := by
      have hrad_q : radProjS2 q = q := radProjS2_eq_self hq_S2
      change mkShell4 (w 0) ((2 + r) • q) = mkShell4 0 ((2 + r) • radProjS2 q) + (w 0) • basisVec4 0
      rw [hrad_q]
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [mkShell4, basisVec4]
    have hz0_U : z0 ∈ modelShellCollar4 r₂ :=
      (modelShellPsi04_properties hr₂_pos hr₂_half ha₀).1 r hw.1 q hq_O
    have hg_eq : g_W (χ w) = g_W z0 := by rw [hχ_eq, hflowT_g (w 0) z0 hz0_U]
    rw [hg_cp]
    change (pullbackSym2_4 χ g_W w) a b = _
    unfold pullbackSym2_4 bilinForm4
    rw [hg_eq]
    simp_rw [hmat_col_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have h_q_uy : @inner ℝ Vec3 _ q u_y = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, hq_c.1, hq_c.2.1, hq_c.2.2, huy_c.1, huy_c.2.1, huy_c.2.2]
    have h1 : s_y * Real.cos φ * (-y / s_y * Real.cos φ) +
        s_y * Real.sin φ * (-y / s_y * Real.sin φ) + y * 1 =
        -y * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + y := by
      field_simp [hsy_pos.ne']; ring
    rw [h1, hcs]; ring
  have h_cross_uy : q 0 * u_y 1 - q 1 * u_y 0 = 0 := by
    rw [hq_c.1, hq_c.2.1, huy_c.1, huy_c.2.1]; ring
  have h_uy_uy : @inner ℝ Vec3 _ u_y u_y = 1 / (1 - y ^ 2) := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, huy_c.1, huy_c.2.1, huy_c.2.2]
    have h1 : (-y / s_y * Real.cos φ) * (-y / s_y * Real.cos φ) +
        (-y / s_y * Real.sin φ) * (-y / s_y * Real.sin φ) + 1 * 1 =
        (y ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + s_y ^ 2) / s_y ^ 2 := by
      field_simp [hsy_pos.ne']
    rw [h1, hcs, hsy_sq]; ring
  have h_q_uφ : @inner ℝ Vec3 _ q u_φ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, huφ_c.1, huφ_c.2.1, huφ_c.2.2]; ring
  have h_uy_uφ : @inner ℝ Vec3 _ u_y u_φ = 0 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, huφ_c.1, huφ_c.2.1, huφ_c.2.2,
      hq_c.1, hq_c.2.1, huy_c.1, huy_c.2.1, huy_c.2.2]; ring
  have h_uφ_uφ : @inner ℝ Vec3 _ u_φ u_φ = 1 - y ^ 2 := by
    rw [vec3_inner_eq_sum]
    simp only [Fin.sum_univ_three, huφ_c.1, huφ_c.2.1, huφ_c.2.2, hq_c.1, hq_c.2.1]
    calc (-(s_y * Real.sin φ)) * (-(s_y * Real.sin φ)) +
          (s_y * Real.cos φ) * (s_y * Real.cos φ) + 0 * 0
        = s_y ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = 1 - y ^ 2 := by rw [hcs, hsy_sq]; ring
  have h_cross_uφ : q 0 * u_φ 1 - q 1 * u_φ 0 = 1 - y ^ 2 := by
    rw [huφ_c.1, huφ_c.2.1, hq_c.1, hq_c.2.1]
    calc s_y * Real.cos φ * (s_y * Real.cos φ) - s_y * Real.sin φ * -(s_y * Real.sin φ)
        = s_y ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = 1 - y ^ 2 := by rw [hcs, hsy_sq]; ring
  have hΓ_eq : modelShellGamma4 a₀ (χ w) = a₀ ^ 2 * (1 + y ^ 2) := by
    unfold modelShellGamma4
    rw [(hnp.2.2 w hw).2.1]; rfl
  have hL0_eq : modelShellL04 a₀ (χ w) = modelShellL04 a₀ z0 := by
    unfold modelShellL04
    rw [hΓ_eq, (hnp.2.2 w hw).2.1]
    have hz0_sp : radProjS2 (spatialVec3 z0) = q := by
      have h2r : 0 < 2 + r := by linarith [hw.1.1, hr₂_half]
      dsimp only [z0, modelShellPsi04]
      rw [spatialVec3_mkShell4, radProjS2_smul_pos h2r, radProjS2_eq_self hq_S2,
          radProjS2_eq_self hq_S2]
    have hΓ_z0 : modelShellGamma4 a₀ z0 = a₀ ^ 2 * (1 + y ^ 2) := by
      unfold modelShellGamma4; rw [hz0_sp]; rfl
    rw [hΓ_z0, hz0_sp]
  have hZ_eq : modelShellZ4 (χ w) = modelShellZ4 z0 := by
    have hrad_q : radProjS2 q = q := radProjS2_eq_self hq_S2
    have hχ_z0_sp : ∀ i : Fin 3, (χ w) i.succ = z0 i.succ := by
      intro i
      change (mkShell4 (w 0) ((2 + r) • q)) i.succ = (mkShell4 0 ((2 + r) • radProjS2 q)) i.succ
      rw [hrad_q]
      fin_cases i <;> rfl
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_
    · rfl
    · change -(χ w) (1 : Fin 3).succ = -z0 (1 : Fin 3).succ; rw [hχ_z0_sp 1]
    · change (χ w) (0 : Fin 3).succ = z0 (0 : Fin 3).succ; rw [hχ_z0_sp 0]
    · rfl
  have hc0 : matAct4 (jacobianMat4 χ w) (basisVec4 0) = modelShellT4 z0 := by
    ext μ; rw [hmat_col_apply 0 μ, (hcols.2 w hw).1 μ]; rfl
  have hc1 : matAct4 (jacobianMat4 χ w) (basisVec4 1) =
      (a₀ ^ 2 * (1 + y ^ 2)) • modelShellL04 a₀ z0 := by
    ext μ
    rw [hmat_col_apply 1 μ, (hcols.2 w hw).2.1 μ, hΓ_eq, hL0_eq]
    simp [PiLp.smul_apply, smul_eq_mul]
  have hc3 : matAct4 (jacobianMat4 χ w) (basisVec4 3) = modelShellZ4 z0 := by
    ext μ; rw [hmat_col_apply 3 μ, (hcols.2 w hw).2.2 μ, hZ_eq]
  have hq_ne : q ≠ 0 := by
    intro h0; have h1 : ‖q‖ = 1 := hq_S2; rw [h0, norm_zero] at h1; norm_num at h1
  have hpsi_fderiv : ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      fderiv ℝ (modelShellPsi04 r) q u = mkShell4 0 ((2 + r) • u) := by
    intro u hqu
    have hd_psi : DifferentiableAt ℝ (modelShellPsi04 r) q :=
      differentiableAt_modelShellPsi04_snd r hq_ne
    have hnorm_eq : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ‖q + t • u‖ = Real.sqrt (1 + t ^ 2 * ‖u‖ ^ 2) := by
      filter_upwards with t
      rw [← Real.sqrt_sq (norm_nonneg (q + t • u)), norm_add_sq_real,
          real_inner_smul_right, hqu, show ‖q‖ = 1 from hq_S2, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
      congr 1; ring
    have hhd_norm : HasDerivAt (fun t : ℝ => ‖q + t • u‖) 0 0 := by
      have hp : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖u‖ ^ 2) 0 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          (((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (‖u‖ ^ 2))
        simpa using h1
      have hs := hp.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * ‖u‖ ^ 2) ≠ 0)
      rw [zero_div] at hs
      exact hs.congr_of_eventuallyEq hnorm_eq
    have hhd_inv : HasDerivAt (fun t : ℝ => (‖q + t • u‖)⁻¹) 0 0 := by
      have h1 := (hasDerivAt_inv (x := ‖q + (0 : ℝ) • u‖)
        (by rw [zero_smul, add_zero, show ‖q‖ = 1 from hq_S2]; norm_num)).comp (0 : ℝ) hhd_norm
      simpa [Function.comp_def] using h1
    have hlin : HasDerivAt (fun t : ℝ => q + t • u) u 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    have hhd_rad : HasDerivAt (fun t : ℝ => radProjS2 (q + t • u)) u 0 := by
      change HasDerivAt (fun t : ℝ => (‖q + t • u‖)⁻¹ • (q + t • u)) u 0
      have h1 := hhd_inv.smul hlin
      convert h1 using 1
      simp [show ‖q‖ = 1 from hq_S2]
    have hcomp : HasDerivAt (fun t : ℝ => modelShellPsi04 r (q + t • u))
        (fderiv ℝ (modelShellPsi04 r) q u) 0 := by
      have hq0 : q + (0 : ℝ) • u = q := by simp
      have hd0 : HasFDerivAt (modelShellPsi04 r) (fderiv ℝ (modelShellPsi04 r) q)
          (q + (0 : ℝ) • u) := by rw [hq0]; exact hd_psi.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := modelShellPsi04 r) (f := fun t : ℝ => q + t • u) 0 hd0 hlin
    have hcomp_c : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => (modelShellPsi04 r (q + t • u)) μ)
          ((fderiv ℝ (modelShellPsi04 r) q u) μ) 0 := fun μ =>
      (EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hcomp
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_
    · exact (hcomp_c 0).unique (hasDerivAt_const 0 0)
    · exact (hcomp_c 1).unique (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        hhd_rad).const_mul (2 + r))
    · exact (hcomp_c 2).unique (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        hhd_rad).const_mul (2 + r))
    · exact (hcomp_c 3).unique (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        hhd_rad).const_mul (2 + r))
  have hZ_psi : modelShellZ4 z0 = fderiv ℝ (modelShellPsi04 r) q u_φ := by
    rw [hpsi_fderiv u_φ h_q_uφ]
    have hrad_q : radProjS2 q = q := radProjS2_eq_self hq_S2
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_
    · rfl
    · change -z0 2 = (2 + r) * u_φ 0
      rw [huφ_c.1]
      have hz2 : z0 2 = (2 + r) * q 1 := by
        change ((2 + r) • radProjS2 q) 1 = (2 + r) * q 1
        rw [hrad_q]; rfl
      rw [hz2]; ring
    · change z0 1 = (2 + r) * u_φ 1
      rw [huφ_c.2.1]
      change ((2 + r) • radProjS2 q) 0 = (2 + r) * q 0
      rw [hrad_q]; rfl
    · change (0 : ℝ) = (2 + r) * u_φ 2
      rw [huφ_c.2.2, mul_zero]
  have hc2 : matAct4 (jacobianMat4 χ w) (basisVec4 2) = fderiv ℝ (modelShellPsi04 r) q u_y := by
    rw [hpsi_fderiv u_y h_q_uy]
    have hd_sy : HasDerivAt (fun t : ℝ => Real.sqrt (1 - (y + t) ^ 2)) (-y / s_y) 0 := by
      have hp : HasDerivAt (fun t : ℝ => 1 - (y + t) ^ 2) (-2 * y) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          (((hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))).fun_pow 2)
        have hv : (0 : ℝ) - (2 : ℕ) * (y + 0) ^ (2 - 1) * (0 + 1) = -2 * y := by ring
        simpa [hv] using h1
      have hs := hp.sqrt (by simpa using h1y_pos.ne')
      have hv : (-2 * y) / (2 * Real.sqrt (1 - (y + 0) ^ 2)) = -y / s_y := by
        rw [add_zero]; dsimp only [s_y]; ring
      rwa [hv] at hs
    have hcd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => χ u μ) w := fun μ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hnp.1).contDiffAt
        (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    ext μ; rw [hmat_col_apply 2 μ]; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_
    · change jacobianMat4 χ w 0 2 = 0
      exact pderiv4_eq_of_hasDerivAt_line 2 (hcd 0) (by
        have hfn : (fun t : ℝ => χ (w + t • basisVec4 2) 0) = fun _ => w 0 := by
          ext t; simp [χ, modelNonpoleChart4, mkShell4, basisVec4]
        rw [hfn]; exact hasDerivAt_const 0 _)
    · change jacobianMat4 χ w 1 2 = (2 + r) * u_y 0
      rw [huy_c.1]
      exact pderiv4_eq_of_hasDerivAt_line 2 (hcd 1) (by
        have hfn : (fun t : ℝ => χ (w + t • basisVec4 2) 1) =
            fun t => ((2 + r) * Real.cos φ) * Real.sqrt (1 - (y + t) ^ 2) := by
          ext t
          have h1 : (w + t • basisVec4 2) 1 = r := by rw [add_smul_basisVec4_coord_cc]; simp [r]
          have h2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
          have h3 : (w + t • basisVec4 2) 3 = φ := by rw [add_smul_basisVec4_coord_cc]; simp [φ]
          change (2 + (w + t • basisVec4 2) 1) *
              (Real.sqrt (1 - ((w + t • basisVec4 2) 2) ^ 2) *
               Real.cos ((w + t • basisVec4 2) 3)) = _
          rw [h1, h2, h3]; ring
        rw [hfn]
        have h1 := hd_sy.const_mul ((2 + r) * Real.cos φ)
        have hv : (2 + r) * Real.cos φ * (-y / s_y) = (2 + r) * (-y / s_y * Real.cos φ) := by ring
        rwa [hv] at h1)
    · change jacobianMat4 χ w 2 2 = (2 + r) * u_y 1
      rw [huy_c.2.1]
      exact pderiv4_eq_of_hasDerivAt_line 2 (hcd 2) (by
        have hfn : (fun t : ℝ => χ (w + t • basisVec4 2) 2) =
            fun t => ((2 + r) * Real.sin φ) * Real.sqrt (1 - (y + t) ^ 2) := by
          ext t
          have h1 : (w + t • basisVec4 2) 1 = r := by rw [add_smul_basisVec4_coord_cc]; simp [r]
          have h2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
          have h3 : (w + t • basisVec4 2) 3 = φ := by rw [add_smul_basisVec4_coord_cc]; simp [φ]
          change (2 + (w + t • basisVec4 2) 1) *
              (Real.sqrt (1 - ((w + t • basisVec4 2) 2) ^ 2) *
               Real.sin ((w + t • basisVec4 2) 3)) = _
          rw [h1, h2, h3]; ring
        rw [hfn]
        have h1 := hd_sy.const_mul ((2 + r) * Real.sin φ)
        have hv : (2 + r) * Real.sin φ * (-y / s_y) = (2 + r) * (-y / s_y * Real.sin φ) := by ring
        rwa [hv] at h1)
    · change jacobianMat4 χ w 3 2 = (2 + r) * u_y 2
      rw [huy_c.2.2, mul_one]
      exact pderiv4_eq_of_hasDerivAt_line 2 (hcd 3) (by
        have hfn : (fun t : ℝ => χ (w + t • basisVec4 2) 3) =
            fun t => (2 + r) * (y + t) := by
          ext t
          have h1 : (w + t • basisVec4 2) 1 = r := by rw [add_smul_basisVec4_coord_cc]; simp [r]
          have h2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
          change (2 + (w + t • basisVec4 2) 1) * (w + t • basisVec4 2) 2 = _
          rw [h1, h2]
        rw [hfn]
        have h1 := ((hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))).const_mul (2 + r)
        simpa using h1)
  exact ⟨hcol_bilin, hq_S2, h_q_uy, h_cross_uy, h_uy_uy, h_q_uφ, h_uy_uφ, h_uφ_uφ, h_cross_uφ,
    hc0, hc1, hc2, hc3, hZ_psi⟩

/-- Exact Gaussian null gauge entries, transverse determinant nonvanishing, closed-form inverse
matrix, and radial gradient norm formula for `g_cp = pullbackSym2_4 modelNonpoleChart4 g_W` on
`modelNonpoleBox4 r₂`. -/
private lemma modelNonpole_g_cp_row1_and_inv
    {g_W g_cp A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    {w : Vec4} (hw : w ∈ modelNonpoleBox4 r₂) :
    let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
    g_cp w 0 1 = Γ ∧ g_cp w 1 0 = Γ ∧ g_cp w 1 1 = 0 ∧
    g_cp w 1 2 = 0 ∧ g_cp w 2 1 = 0 ∧ g_cp w 1 3 = 0 ∧ g_cp w 3 1 = 0 ∧
    g_cp w 2 2 * g_cp w 3 3 - (g_cp w 2 3) ^ 2 ≠ 0 ∧
    (g_cp w)⁻¹ =
      boostedGncInvMat4 1 Γ
        (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
        (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) ∧
    (g_cp w)⁻¹ 1 1 = gradNormSq4 g_W modelShellRfn4 (modelNonpoleChart4 w) := by
  rcases hWit.witness with
    ⟨_, _, _, _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _,
     _, _, hL₀_null, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _,
     hKL₀, hL₀_orth, _, _, _,
     _, _, _, _, _⟩
  have hinv_props := modelNonpole_g_cp_invariance hg_cp hr₂_pos hr₂_half hVacW hflowT_g hflowZ_g
  rcases modelNonpole_col_vectors hg_cp hr₂_pos hr₂_half ha₀ hflowT_g hw with
    ⟨hcb, hq_S2, h_q_uy, _, _, h_q_uφ, _, _, _, hc0, hc1, hc2, hc3, hZ_psi⟩
  intro Γ
  let χ := modelNonpoleChart4
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hOpenU := isOpen_modelShellCollar4 r₂
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  let q := sphereChart2 (w 2) (w 3)
  let z0 := modelShellPsi04 (w 1) q
  let s_y := Real.sqrt (1 - (w 2) ^ 2)
  let u_y := mkVec3 (-(w 2) / s_y * Real.cos (w 3)) (-(w 2) / s_y * Real.sin (w 3)) 1
  let u_φ := mkVec3 (-q 1) (q 0) 0
  have hq_O : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
  have hz0_U : z0 ∈ modelShellCollar4 r₂ :=
    (modelShellPsi04_properties hr₂_pos hr₂_half ha₀).1 (w 1) hw.1 q hq_O
  have hsym : (g_cp w).IsSymm := (hinv_props.2.1 w hw).1
  have hdet_cp : (g_cp w).det ≠ 0 := (hinv_props.2.1 w hw).2
  have hsymW : (g_W z0).IsSymm := (hVacW.lorentzian z0 hz0_U).isSymm
  have hg11 : g_cp w 1 1 = 0 := by
    rw [hcb 1 1, hc1]
    have h1 : bilinForm4 (g_W z0) (Γ • modelShellL04 a₀ z0) (Γ • modelShellL04 a₀ z0) =
        Γ ^ 2 * quadForm4 (g_W z0) (modelShellL04 a₀ z0) := by
      unfold quadForm4 bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [h1, hL₀_null z0 hz0_U, mul_zero]
  have hg12 : g_cp w 1 2 = 0 := by
    rw [hcb 1 2, hc1, hc2]
    have h1 : bilinForm4 (g_W z0) (Γ • modelShellL04 a₀ z0)
        (fderiv ℝ (modelShellPsi04 (w 1)) q u_y) =
        Γ * bilinForm4 (g_W z0) (modelShellL04 a₀ z0)
          (fderiv ℝ (modelShellPsi04 (w 1)) q u_y) := by
      unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [h1, hL₀_orth (w 1) hw.1 q hq_O u_y h_q_uy, mul_zero]
  have hg21 : g_cp w 2 1 = 0 := by rw [hsym.apply 1 2, hg12]
  have hg13 : g_cp w 1 3 = 0 := by
    rw [hcb 1 3, hc1, hc3, hZ_psi]
    have h1 : bilinForm4 (g_W z0) (Γ • modelShellL04 a₀ z0)
        (fderiv ℝ (modelShellPsi04 (w 1)) q u_φ) =
        Γ * bilinForm4 (g_W z0) (modelShellL04 a₀ z0)
          (fderiv ℝ (modelShellPsi04 (w 1)) q u_φ) := by
      unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [h1, hL₀_orth (w 1) hw.1 q hq_O u_φ h_q_uφ, mul_zero]
  have hg31 : g_cp w 3 1 = 0 := by rw [hsym.apply 1 3, hg13]
  have hg01 : g_cp w 0 1 = Γ := by
    rw [hcb 0 1, hc0, hc1]
    have hZL0 : bilinForm4 (g_W z0) (modelShellZ4 z0) (modelShellL04 a₀ z0) = 0 := by
      have hsym_b : bilinForm4 (g_W z0) (modelShellZ4 z0) (modelShellL04 a₀ z0) =
          bilinForm4 (g_W z0) (modelShellL04 a₀ z0) (modelShellZ4 z0) := by
        unfold bilinForm4
        simp only [Fin.sum_univ_four, hsymW.apply 0 1, hsymW.apply 0 2, hsymW.apply 0 3,
          hsymW.apply 1 2, hsymW.apply 1 3, hsymW.apply 2 3]
        ring
      rw [hsym_b, hZ_psi]
      exact hL₀_orth (w 1) hw.1 q hq_O _ h_q_uφ
    have h1 : bilinForm4 (g_W z0) (modelShellT4 z0) (Γ • modelShellL04 a₀ z0) =
        Γ * (bilinForm4 (g_W z0) (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot z0)
          (modelShellL04 a₀ z0) +
          Ω_rot * bilinForm4 (g_W z0) (modelShellZ4 z0) (modelShellL04 a₀ z0)) := by
      unfold collarHorizonGen4 bilinForm4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [h1, hKL₀ (w 1) hw.1 q hq_O, hZL0]
    ring
  have hg10 : g_cp w 1 0 = Γ := by rw [hsym.apply 0 1, hg01]
  have hmat_eq : g_cp w =
      boostedGncMat4 1 Γ
        (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
        (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) := by
    have h20 : g_cp w 2 0 = g_cp w 0 2 := hsym.apply 0 2
    have h30 : g_cp w 3 0 = g_cp w 0 3 := hsym.apply 0 3
    have h32 : g_cp w 3 2 = g_cp w 2 3 := hsym.apply 2 3
    ext i j; revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (simp only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', one_pow, one_mul];
       try norm_num [hg01, hg10, hg11, hg12, hg21, hg13, hg31, h20, h30, h32])
  have hΔ_ne : g_cp w 2 2 * g_cp w 3 3 - (g_cp w 2 3) ^ 2 ≠ 0 := by
    have hdet_eq : (g_cp w).det = -Γ ^ 2 * (g_cp w 2 2 * g_cp w 3 3 - (g_cp w 2 3) ^ 2) := by
      conv_lhs => rw [hmat_eq]
      rw [boostedGncMat4_det]
    rw [hdet_eq] at hdet_cp
    exact right_ne_zero_of_mul hdet_cp
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  have hinv_eq : (g_cp w)⁻¹ =
      boostedGncInvMat4 1 Γ
        (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
        (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) := by
    have hmul : g_cp w *
        boostedGncInvMat4 1 Γ (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
          (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) = 1 := by
      have hm0 := @boostedGncMat4_mul_inv 1 Γ
        (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
        (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) hΓ_pos.ne' hΔ_ne
      rwa [← hmat_eq] at hm0
    have hGiG : (g_cp w)⁻¹ * g_cp w = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_cp)
    calc (g_cp w)⁻¹
        = (g_cp w)⁻¹ * (g_cp w * boostedGncInvMat4 1 Γ (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
            (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3)) := by rw [hmul, Matrix.mul_one]
      _ = ((g_cp w)⁻¹ * g_cp w) * _ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hGiG, Matrix.one_mul]
  have hinv11_grad : (g_cp w)⁻¹ 1 1 = gradNormSq4 g_W modelShellRfn4 (χ w) := by
    have hrf_sm := (contDiffOn_modelShell_fields hr₂_half ha₀).1
    have hrf_d : DifferentiableAt ℝ modelShellRfn4 (χ w) :=
      (hrf_sm.contDiffAt (hOpenU.mem_nhds (hnp.2.1 hw))).differentiableAt (by simp)
    have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
    have hpd_comp : ∀ a : Fin 4,
        ∑ μ : Fin 4, jacobianMat4 χ w μ a * pderiv4 μ modelShellRfn4 (χ w) =
          if a = 1 then 1 else 0 := by
      intro a
      rw [← pderiv4_comp_vec4 hOpenB hnp.1 hw hrf_d a]
      have hev : (fun u : Vec4 => modelShellRfn4 (χ u)) =ᶠ[𝓝 w] (fun u : Vec4 => u 1) := by
        filter_upwards [hOpenB.mem_nhds hw] with u hu using (hnp.2.2 u hu).1
      have hc : pderiv4 a (fun u : Vec4 => modelShellRfn4 (χ u)) w =
          pderiv4 a (fun u : Vec4 => u 1) w := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hc]
      have hpr1 : HasFDerivAt (fun u : Vec4 => u 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
      unfold pderiv4
      rw [hpr1.fderiv]
      change (basisVec4 a) 1 = if a = 1 then 1 else 0
      fin_cases a <;> simp [basisVec4]
    have hpd_rf : ∀ μ : Fin 4, pderiv4 μ modelShellRfn4 (χ w) = (jacobianMat4 χ w)⁻¹ 1 μ := by
      intro μ
      have hJJi : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      calc pderiv4 μ modelShellRfn4 (χ w)
          = ∑ ν : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) ν μ *
              pderiv4 ν modelShellRfn4 (χ w) := by
              simp [Matrix.one_apply]
        _ = ∑ ν : Fin 4, (∑ a : Fin 4, jacobianMat4 χ w ν a * (jacobianMat4 χ w)⁻¹ a μ) *
              pderiv4 ν modelShellRfn4 (χ w) := by
              simp_rw [← Matrix.mul_apply, hJJi]
        _ = ∑ a : Fin 4, (jacobianMat4 χ w)⁻¹ a μ *
              (∑ ν : Fin 4, jacobianMat4 χ w ν a * pderiv4 ν modelShellRfn4 (χ w)) := by
              simp only [Fin.sum_univ_four]; ring
        _ = (jacobianMat4 χ w)⁻¹ 1 μ := by
              simp_rw [hpd_comp]; simp
    have hpb_inv := pullbackSym2_4_symm_and_det_and_inv
      (hVacW.lorentzian (χ w) (hnp.2.1 hw)).isSymm
      (hVacW.lorentzian (χ w) (hnp.2.1 hw)).det_neg.ne hdetJ
    rw [hg_cp]
    change (pullbackSym2_4 χ g_W w)⁻¹ 1 1 = _
    rw [hpb_inv.2.2]
    unfold gradNormSq4
    simp_rw [hpd_rf]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  exact ⟨hg01, hg10, hg11, hg12, hg21, hg13, hg31, hΔ_ne, hinv_eq, hinv11_grad⟩

private lemma modelNonpole_g_cp_hdr00
    {g_W g_cp : Sym2Field4} {Ω_rot a₀ r₂ C_collar : ℝ}
    (ha₀ : 0 < a₀)
    (hgcp_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_cp w a b) (modelNonpoleBox4 r₂))
    (hnp_maps : MapsTo modelNonpoleChart4 (modelNonpoleBox4 r₂) (modelShellCollar4 r₂))
    (hnp_r : ∀ u ∈ modelNonpoleBox4 r₂,
      modelShellRfn4 (modelNonpoleChart4 u) = u 1 ∧
      radProjS2 (spatialVec3 (modelNonpoleChart4 u)) = sphereChart2 (u 2) (u 3))
    (hrow_u : ∀ u ∈ modelNonpoleBox4 r₂,
      (g_cp u)⁻¹ =
        boostedGncInvMat4 1 (a₀ ^ 2 * (1 + (u 2) ^ 2))
          (g_cp u 0 0) (g_cp u 0 2) (g_cp u 0 3)
          (g_cp u 2 2) (g_cp u 2 3) (g_cp u 3 3) ∧
      g_cp u 2 2 * g_cp u 3 3 - (g_cp u 2 3) ^ 2 ≠ 0 ∧
      (g_cp u)⁻¹ 1 1 = gradNormSq4 g_W modelShellRfn4 (modelNonpoleChart4 u))
    (hboost_norm : ∀ x ∈ modelShellCollar4 r₂,
      |modelShellGamma4 a₀ x * gradNormSq4 g_W modelShellRfn4 x - (modelShellRfn4 x) ^ 2| ≤
        C_collar * |modelShellRfn4 x| ^ 3)
    {w : Vec4} (hw : w ∈ modelNonpoleBox4 r₂) (hw1 : w 1 = 0)
    (hg22 : g_cp w 2 2 = a₀ ^ 2 * (1 + (w 2) ^ 2) / (1 - (w 2) ^ 2))
    (hg23 : g_cp w 2 3 = 0)
    (hg33 : g_cp w 3 3 = 4 * a₀ ^ 2 * (1 - (w 2) ^ 2) / (1 + (w 2) ^ 2))
    (hg02 : g_cp w 0 2 = 0)
    (hg03 : g_cp w 0 3 = Ω_rot * (4 * a₀ ^ 2 * (1 - (w 2) ^ 2) / (1 + (w 2) ^ 2)))
    (hg00 : g_cp w 0 0 = Ω_rot ^ 2 * (4 * a₀ ^ 2 * (1 - (w 2) ^ 2) / (1 + (w 2) ^ 2))) :
    pderiv4 1 (fun u => g_cp u 0 0) w =
      2 * Ω_rot * pderiv4 1 (fun u => g_cp u 0 3) w -
      Ω_rot ^ 2 * pderiv4 1 (fun u => g_cp u 3 3) w ∧
    HasDerivAt (fun r : ℝ => (g_cp (w + r • basisVec4 1))⁻¹ 1 1) 0 0 := by
  let B := modelNonpoleBox4 r₂
  let χ := modelNonpoleChart4
  let y := w 2
  let Γ := a₀ ^ 2 * (1 + y ^ 2)
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
  have h1yp_pos : 0 < 1 + y ^ 2 := by positivity
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  have hlineB : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), w + r • basisVec4 1 ∈ B := by
    have hc : ContinuousAt (fun r : ℝ => w + r • basisVec4 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w + (0 : ℝ) • basisVec4 1 ∈ B := by simpa using hw
    exact hc.eventually (hOpenB.mem_nhds h0)
  have hw0_inv : (g_cp w)⁻¹ 1 1 = 0 := by
    have h1y_ne : 1 - (w 2) ^ 2 ≠ 0 := h1y_pos.ne'
    have h1yp_ne : 1 + (w 2) ^ 2 ≠ 0 := h1yp_pos.ne'
    have ha0_ne : a₀ ≠ 0 := ha₀.ne'
    rw [(hrow_u w hw).1]
    change (boostedGncInvMat4 1 Γ (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
      (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3)) 1 1 = 0
    simp only [boostedGncInvMat4, hg02, hg23, hg00, hg03, hg22, hg33,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val']
    dsimp only [Γ, y]
    field_simp [h1y_ne, h1yp_ne, ha0_ne]
    ring
  have hhd_inv11 : HasDerivAt (fun r : ℝ => (g_cp (w + r • basisVec4 1))⁻¹ 1 1) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add]
    have hbd : ∀ᶠ r : ℝ in 𝓝[≠] (0 : ℝ),
        ‖r⁻¹ • ((g_cp (w + r • basisVec4 1))⁻¹ 1 1 -
          (g_cp (w + (0 : ℝ) • basisVec4 1))⁻¹ 1 1)‖ ≤
          (1 + C_collar * |r|) * |r| / Γ := by
      filter_upwards [nhdsWithin_le_nhds hlineB, self_mem_nhdsWithin] with r hrB hr_ne
      simp only [zero_smul, add_zero, hw0_inv, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      have hr1 : modelShellRfn4 (χ (w + r • basisVec4 1)) = r := by
        rw [(hnp_r _ hrB).1, add_smul_basisVec4_coord_cc]; simp [hw1]
      have hΓ_r : modelShellGamma4 a₀ (χ (w + r • basisVec4 1)) = Γ := by
        unfold modelShellGamma4
        rw [(hnp_r _ hrB).2]
        have h2 : (w + r • basisVec4 1) 2 = y := by
          rw [add_smul_basisVec4_coord_cc]; simp [y]
        rw [h2]; rfl
      have hbn := hboost_norm (χ (w + r • basisVec4 1)) (hnp_maps hrB)
      rw [← (hrow_u _ hrB).2.2, hr1, hΓ_r] at hbn
      have htri : |Γ * (g_cp (w + r • basisVec4 1))⁻¹ 1 1| ≤ r ^ 2 + C_collar * |r| ^ 3 := by
        have h1 := abs_sub_abs_le_abs_sub (Γ * (g_cp (w + r • basisVec4 1))⁻¹ 1 1) (r ^ 2)
        rw [abs_sq] at h1
        linarith only [h1, hbn]
      rw [abs_mul, abs_of_pos hΓ_pos] at htri
      have hr_abs_pos : 0 < |r| := abs_pos.mpr hr_ne
      have h2 : |r|⁻¹ * |(g_cp (w + r • basisVec4 1))⁻¹ 1 1| * Γ ≤
          (1 + C_collar * |r|) * |r| := by
        calc |r|⁻¹ * |(g_cp (w + r • basisVec4 1))⁻¹ 1 1| * Γ
            = |r|⁻¹ * (Γ * |(g_cp (w + r • basisVec4 1))⁻¹ 1 1|) := by ring
          _ ≤ |r|⁻¹ * (|r| ^ 2 + C_collar * |r| ^ 3) := by
              rw [← sq_abs] at htri
              exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hr_abs_pos.le)
          _ = (1 + C_collar * |r|) * |r| := by field_simp [hr_abs_pos.ne']
      exact (le_div_iff₀ hΓ_pos).mpr h2
    have hlim0 : Tendsto (fun r : ℝ => (1 + C_collar * |r|) * |r| / Γ) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (1 + C_collar * |r|) * |r| / Γ) :=
        (((continuous_const.add (continuous_const.mul continuous_abs)).mul continuous_abs).div_const Γ)
      have hv : (1 + C_collar * |(0 : ℝ)|) * |(0 : ℝ)| / Γ = 0 := by simp
      have hlim1 : Tendsto (fun r : ℝ => (1 + C_collar * |r|) * |r| / Γ)
          (𝓝[≠] (0 : ℝ)) (𝓝 ((1 + C_collar * |(0 : ℝ)|) * |(0 : ℝ)| / Γ)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hv] at hlim1
    exact squeeze_zero_norm' hbd hlim0
  let Δ_fn : ℝ → ℝ := fun r =>
    g_cp (w + r • basisVec4 1) 2 2 * g_cp (w + r • basisVec4 1) 3 3 -
    (g_cp (w + r • basisVec4 1) 2 3) ^ 2
  let N_fn : ℝ → ℝ := fun r =>
    g_cp (w + r • basisVec4 1) 3 3 * (g_cp (w + r • basisVec4 1) 0 2) ^ 2 -
    2 * g_cp (w + r • basisVec4 1) 2 3 * g_cp (w + r • basisVec4 1) 0 2 *
      g_cp (w + r • basisVec4 1) 0 3 +
    g_cp (w + r • basisVec4 1) 2 2 * (g_cp (w + r • basisVec4 1) 0 3) ^ 2 -
    Δ_fn r * g_cp (w + r • basisVec4 1) 0 0
  have hev_N : N_fn =ᶠ[𝓝 (0 : ℝ)]
      fun r => Γ ^ 2 * Δ_fn r * (g_cp (w + r • basisVec4 1))⁻¹ 1 1 := by
    filter_upwards [hlineB] with r hrB
    have hΓ_r : a₀ ^ 2 * (1 + ((w + r • basisVec4 1) 2) ^ 2) = Γ := by
      rw [add_smul_basisVec4_coord_cc]; simp [Γ, y]
    have hinv_r := (hrow_u _ hrB).1
    have hΔ_r : Δ_fn r ≠ 0 := (hrow_u _ hrB).2.1
    have h11 : (g_cp (w + r • basisVec4 1))⁻¹ 1 1 = N_fn r / (Γ ^ 2 * Δ_fn r) := by
      rw [hinv_r, hΓ_r]
      simp only [boostedGncInvMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', one_pow]
      have hΔ_r' : g_cp (w + r • basisVec4 1) 3 3 * g_cp (w + r • basisVec4 1) 2 2 -
          (g_cp (w + r • basisVec4 1) 2 3) ^ 2 ≠ 0 := by
        intro h0; apply hΔ_r; dsimp only [Δ_fn]; linear_combination h0
      dsimp only [N_fn, Δ_fn]
      field_simp [hΓ_pos.ne', hΔ_r, hΔ_r']
    rw [h11]; field_simp [hΓ_pos.ne', hΔ_r]
  have hd_e : ∀ a b : Fin 4,
      HasDerivAt (fun r : ℝ => g_cp (w + r • basisVec4 1) a b)
        (pderiv4 1 (fun u => g_cp u a b) w) 0 := fun a b =>
    hasDerivAt_line_pderiv4
      (((hgcp_sm a b).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)) 1
  have hsq_hd : ∀ {f : ℝ → ℝ} {df : ℝ}, HasDerivAt f df (0 : ℝ) →
      HasDerivAt (fun r : ℝ => (f r) ^ 2) (2 * f 0 * df) (0 : ℝ) := by
    intro f df hf
    have h1 := hf.fun_mul hf
    have hfn : (fun r : ℝ => f r * f r) = (fun r : ℝ => (f r) ^ 2) := by ext r; ring
    have hdv : df * f 0 + f 0 * df = 2 * f 0 * df := by ring
    rwa [hfn, hdv] at h1
  have hhd_Δ : HasDerivAt Δ_fn
      (pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
       g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w -
       2 * g_cp w 2 3 * pderiv4 1 (fun u => g_cp u 2 3) w) (0 : ℝ) := by
    dsimp only [Δ_fn]
    have h1 := ((hd_e 2 2).fun_mul (hd_e 3 3)).fun_sub (hsq_hd (hd_e 2 3))
    simp only [zero_smul, add_zero] at h1
    exact h1
  have hhd_rhs : HasDerivAt (fun r : ℝ => Γ ^ 2 * Δ_fn r * (g_cp (w + r • basisVec4 1))⁻¹ 1 1)
      (0 : ℝ) (0 : ℝ) := by
    have h1 := (hhd_Δ.const_mul (Γ ^ 2)).fun_mul hhd_inv11
    simp only [zero_smul, add_zero, hw0_inv, mul_zero] at h1
    exact h1
  have hhd_N := hhd_rhs.congr_of_eventuallyEq hev_N
  have hhd_N_direct : HasDerivAt N_fn
      (g_cp w 2 2 * (2 * g_cp w 0 3 * pderiv4 1 (fun u => g_cp u 0 3) w) +
       pderiv4 1 (fun u => g_cp u 2 2) w * (g_cp w 0 3) ^ 2 -
       ((pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
         g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w) * g_cp w 0 0 +
        (g_cp w 2 2 * g_cp w 3 3) * pderiv4 1 (fun u => g_cp u 0 0) w)) (0 : ℝ) := by
    dsimp only [N_fn]
    have ht1 : HasDerivAt (fun r : ℝ => g_cp (w + r • basisVec4 1) 3 3 *
        (g_cp (w + r • basisVec4 1) 0 2) ^ 2) (0 : ℝ) (0 : ℝ) := by
      have h1 := (hd_e 3 3).fun_mul (hsq_hd (hd_e 0 2))
      simp only [zero_smul, add_zero, hg02] at h1
      have hv : pderiv4 1 (fun u => g_cp u 3 3) w * (0 : ℝ) ^ 2 +
          g_cp w 3 3 * (2 * 0 * pderiv4 1 (fun u => g_cp u 0 2) w) = 0 := by ring
      rwa [hv] at h1
    have ht2 : HasDerivAt (fun r : ℝ => 2 * g_cp (w + r • basisVec4 1) 2 3 *
        g_cp (w + r • basisVec4 1) 0 2 * g_cp (w + r • basisVec4 1) 0 3) (0 : ℝ) (0 : ℝ) := by
      have h1 := (((hd_e 2 3).const_mul (2 : ℝ)).fun_mul (hd_e 0 2)).fun_mul (hd_e 0 3)
      simp only [zero_smul, add_zero, hg02, hg23] at h1
      have hv : ((2 * pderiv4 1 (fun u => g_cp u 2 3) w * (0 : ℝ) +
          2 * 0 * pderiv4 1 (fun u => g_cp u 0 2) w) * g_cp w 0 3 +
          2 * 0 * 0 * pderiv4 1 (fun u => g_cp u 0 3) w) = 0 := by ring
      rwa [hv] at h1
    have ht3 : HasDerivAt (fun r : ℝ => g_cp (w + r • basisVec4 1) 2 2 *
        (g_cp (w + r • basisVec4 1) 0 3) ^ 2)
        (pderiv4 1 (fun u => g_cp u 2 2) w * (g_cp w 0 3) ^ 2 +
         g_cp w 2 2 * (2 * g_cp w 0 3 * pderiv4 1 (fun u => g_cp u 0 3) w)) (0 : ℝ) := by
      have h1 := (hd_e 2 2).fun_mul (hsq_hd (hd_e 0 3))
      simp only [zero_smul, add_zero] at h1
      exact h1
    have ht4 : HasDerivAt (fun r : ℝ => Δ_fn r * g_cp (w + r • basisVec4 1) 0 0)
        ((pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
          g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w) * g_cp w 0 0 +
         (g_cp w 2 2 * g_cp w 3 3) * pderiv4 1 (fun u => g_cp u 0 0) w) (0 : ℝ) := by
      have h1 := hhd_Δ.fun_mul (hd_e 0 0)
      simp only [Δ_fn, zero_smul, add_zero, hg23] at h1
      have hv : (pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
          g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w -
          2 * 0 * pderiv4 1 (fun u => g_cp u 2 3) w) * g_cp w 0 0 +
          (g_cp w 2 2 * g_cp w 3 3 - 0 ^ 2) * pderiv4 1 (fun u => g_cp u 0 0) w =
          (pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
           g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w) * g_cp w 0 0 +
          (g_cp w 2 2 * g_cp w 3 3) * pderiv4 1 (fun u => g_cp u 0 0) w := by ring
      rwa [hv] at h1
    have hall := ((ht1.fun_sub ht2).fun_add ht3).fun_sub ht4
    have hv_all : ((0 : ℝ) - 0 +
        (pderiv4 1 (fun u => g_cp u 2 2) w * (g_cp w 0 3) ^ 2 +
         g_cp w 2 2 * (2 * g_cp w 0 3 * pderiv4 1 (fun u => g_cp u 0 3) w)) -
        ((pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
          g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w) * g_cp w 0 0 +
         (g_cp w 2 2 * g_cp w 3 3) * pderiv4 1 (fun u => g_cp u 0 0) w)) =
        g_cp w 2 2 * (2 * g_cp w 0 3 * pderiv4 1 (fun u => g_cp u 0 3) w) +
        pderiv4 1 (fun u => g_cp u 2 2) w * (g_cp w 0 3) ^ 2 -
        ((pderiv4 1 (fun u => g_cp u 2 2) w * g_cp w 3 3 +
          g_cp w 2 2 * pderiv4 1 (fun u => g_cp u 3 3) w) * g_cp w 0 0 +
         (g_cp w 2 2 * g_cp w 3 3) * pderiv4 1 (fun u => g_cp u 0 0) w) := by ring
    rwa [hv_all] at hall
  have heq0 := hhd_N_direct.unique hhd_N
  let G22 := a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)
  let G33 := 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)
  change g_cp w 2 2 = G22 at hg22
  change g_cp w 3 3 = G33 at hg33
  change g_cp w 0 3 = Ω_rot * G33 at hg03
  change g_cp w 0 0 = Ω_rot ^ 2 * G33 at hg00
  rw [hg22, hg33, hg03, hg00] at heq0
  have hΔ0_pos : 0 < G22 * G33 := by dsimp only [G22, G33]; positivity
  have hsimpl : (G22 * G33) *
      (pderiv4 1 (fun u => g_cp u 0 0) w -
       (2 * Ω_rot * pderiv4 1 (fun u => g_cp u 0 3) w -
        Ω_rot ^ 2 * pderiv4 1 (fun u => g_cp u 3 3) w)) = 0 := by
    linear_combination -heq0
  have hzero := (mul_eq_zero.mp hsimpl).resolve_left hΔ0_pos.ne'
  exact ⟨by linarith only [hzero], hhd_inv11⟩

/-- Horizon (`w 1 = 0`) metric values and first radial (`pderiv4 1`) derivatives of
`g_cp = pullbackSym2_4 modelNonpoleChart4 g_W` on `modelNonpoleBox4 r₂`. -/
private lemma modelNonpole_g_cp_horizon_and_derivs
    {g_W g_cp A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar σ_sign : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    {w : Vec4} (hw : w ∈ modelNonpoleBox4 r₂) (hw1 : w 1 = 0) :
    let y := w 2
    g_cp w 2 2 = a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2) ∧
    g_cp w 2 3 = 0 ∧ g_cp w 3 2 = 0 ∧
    g_cp w 3 3 = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) ∧
    g_cp w 0 2 = 0 ∧ g_cp w 2 0 = 0 ∧
    g_cp w 0 3 = Ω_rot * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    g_cp w 3 0 = Ω_rot * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    g_cp w 0 0 = Ω_rot ^ 2 * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    pderiv4 1 (fun u => g_cp u 0 2) w = Ω_rot * pderiv4 1 (fun u => g_cp u 2 3) w ∧
    pderiv4 1 (fun u => g_cp u 0 3) w =
      Ω_rot * pderiv4 1 (fun u => g_cp u 3 3) w +
      σ_sign * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) ∧
    pderiv4 1 (fun u => g_cp u 0 0) w =
      2 * Ω_rot * pderiv4 1 (fun u => g_cp u 0 3) w -
      Ω_rot ^ 2 * pderiv4 1 (fun u => g_cp u 3 3) w := by
  have hinv_props := modelNonpole_g_cp_invariance hg_cp hr₂_pos hr₂_half hVacW hflowT_g hflowZ_g
  have hrow1_all : ∀ u ∈ modelNonpoleBox4 r₂, _ := fun u hu =>
    modelNonpole_g_cp_row1_and_inv hg_cp hr₂_pos hr₂_half ha₀ hVacW hflowT_g hflowZ_g hWit hu
  rcases hWit.witness with
    ⟨_, _, _, _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, hboost_norm,
     _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _,
     _, _, hK_norm, _, _,
     _, _, _, _, _, _, _, _, _, _,
     _, _, _, hNHEK, hMerid_deriv,
     _, _, _, _, _⟩
  intro y
  let B := modelNonpoleBox4 r₂
  let χ := modelNonpoleChart4
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hOpenU := isOpen_modelShellCollar4 r₂
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₂_pos hr₂_half ha₀
  have hgcp_sm := hinv_props.1
  have hgcp_symm_det := hinv_props.2.1
  let φ := w 3
  let q := sphereChart2 y φ
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
  have h1yp_pos : 0 < 1 + y ^ 2 := by positivity
  rcases modelNonpole_col_vectors hg_cp hr₂_pos hr₂_half ha₀ hflowT_g hw with
    ⟨hcb, hq_S2, h_q_uy, h_cross_uy, h_uy_uy, h_q_uφ, h_uy_uφ, h_uφ_uφ, h_cross_uφ,
     _, _, hc2, hc3, hZ_psi⟩
  have hsym := (hgcp_symm_det w hw).1
  have hz_H : χ w ∈ modelShellHorizon4 r₂ := ⟨hnp.2.1 hw, by rw [(hnp.2.2 w hw).1, hw1]⟩
  have hy_eq : w 2 = y := rfl
  have hqy : q 2 = y := rfl
  have hg22 : g_cp w 2 2 = a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2) := by
    rw [hcb 2 2, hc2]
    simp only [hw1, hy_eq] at h_q_uy h_uy_uy h_cross_uy ⊢
    rw [hNHEK q hq_S2 _ _ h_q_uy h_q_uy, h_uy_uy, h_cross_uy, hqy]
    field_simp [h1y_pos.ne', h1yp_pos.ne']; ring
  have hg23 : g_cp w 2 3 = 0 := by
    rw [hcb 2 3, hc2, hc3, hZ_psi]
    simp only [hw1, hy_eq] at h_q_uy h_q_uφ h_uy_uφ h_cross_uy ⊢
    rw [hNHEK q hq_S2 _ _ h_q_uy h_q_uφ, h_uy_uφ, h_cross_uy]; ring
  have hg32 : g_cp w 3 2 = 0 := by rw [hsym.apply 2 3, hg23]
  have hg33 : g_cp w 3 3 = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    rw [hcb 3 3, hc3, hZ_psi]
    simp only [hw1, hy_eq] at h_q_uφ h_uφ_uφ h_cross_uφ ⊢
    rw [hNHEK q hq_S2 _ _ h_q_uφ h_q_uφ, h_uφ_uφ, h_cross_uφ, hqy]
    field_simp [h1yp_pos.ne']; ring
  have hK_orth_cp : ∀ a : Fin 4, a ≠ 1 → g_cp w 0 a - Ω_rot * g_cp w 3 a = 0 := by
    intro a ha1
    rcases hK_norm (χ w) hz_H with ⟨α, _, hα_eq⟩
    have hrf_sm := (contDiffOn_modelShell_fields hr₂_half ha₀).1
    have hrf_d : DifferentiableAt ℝ modelShellRfn4 (χ w) :=
      (hrf_sm.contDiffAt (hOpenU.mem_nhds (hnp.2.1 hw))).differentiableAt (by simp)
    have hpd_a : ∑ ν : Fin 4, jacobianMat4 χ w ν a * pderiv4 ν modelShellRfn4 (χ w) = 0 := by
      rw [← pderiv4_comp_vec4 hOpenB hnp.1 hw hrf_d a]
      have hev : (fun u : Vec4 => modelShellRfn4 (χ u)) =ᶠ[𝓝 w] (fun u : Vec4 => u 1) := by
        filter_upwards [hOpenB.mem_nhds hw] with u hu using (hnp.2.2 u hu).1
      have hc : pderiv4 a (fun u : Vec4 => modelShellRfn4 (χ u)) w =
          pderiv4 a (fun u : Vec4 => u 1) w := by
        unfold pderiv4; rw [hev.fderiv_eq]
      rw [hc]
      have hpr1 : HasFDerivAt (fun u : Vec4 => u 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
      unfold pderiv4
      rw [hpr1.fderiv]
      change (basisVec4 a) 1 = 0
      fin_cases a <;> simp_all [basisVec4]
    have hKu : ∀ μ : Fin 4,
        (modelShellT4 (χ w) - Ω_rot • modelShellZ4 (χ w)) μ =
          jacobianMat4 χ w μ 0 - Ω_rot * jacobianMat4 χ w μ 3 := by
      intro μ
      dsimp only [χ]
      rw [(hcols.2 w hw).1 μ, (hcols.2 w hw).2.2 μ]
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    calc g_cp w 0 a - Ω_rot * g_cp w 3 a
        = ∑ ν : Fin 4, jacobianMat4 χ w ν a *
            (∑ μ : Fin 4, g_W (χ w) μ ν * (modelShellT4 (χ w) - Ω_rot • modelShellZ4 (χ w)) μ) := by
          rw [hg_cp]
          change (pullbackSym2_4 χ g_W w) 0 a - Ω_rot * (pullbackSym2_4 χ g_W w) 3 a = _
          unfold pullbackSym2_4
          simp_rw [hKu]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
      _ = α * ∑ ν : Fin 4, jacobianMat4 χ w ν a * pderiv4 ν modelShellRfn4 (χ w) := by
          simp_rw [hα_eq]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hpd_a, mul_zero]
  have hg02 : g_cp w 0 2 = 0 := by
    have h := hK_orth_cp 2 (by decide); rw [hg32] at h; linear_combination h
  have hg20 : g_cp w 2 0 = 0 := by rw [hsym.apply 0 2, hg02]
  have hg03 : g_cp w 0 3 = Ω_rot * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
    have h := hK_orth_cp 3 (by decide); rw [hg33] at h; linear_combination h
  have hg30 : g_cp w 3 0 = Ω_rot * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
    rw [hsym.apply 0 3, hg03]
  have hg00 : g_cp w 0 0 = Ω_rot ^ 2 * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
    have h := hK_orth_cp 0 (by decide); rw [hg30] at h; linear_combination h
  have hlineB : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), w + r • basisVec4 1 ∈ B := by
    have hc : ContinuousAt (fun r : ℝ => w + r • basisVec4 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w + (0 : ℝ) • basisVec4 1 ∈ B := by simpa using hw
    exact hc.eventually (hOpenB.mem_nhds h0)
  have hdr_02 : pderiv4 1 (fun u => g_cp u 0 2) w = Ω_rot * pderiv4 1 (fun u => g_cp u 2 3) w := by
    let s_y := Real.sqrt (1 - y ^ 2)
    let u_y := mkVec3 (-y / s_y * Real.cos φ) (-y / s_y * Real.sin φ) 1
    have hd_sub : DifferentiableAt ℝ (fun u => g_cp u 0 2 - Ω_rot * g_cp u 3 2) w :=
      (((hgcp_sm 0 2).sub ((contDiffOn_const (c := Ω_rot)).mul (hgcp_sm 3 2))).contDiffAt
        (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hev_fn : (fun r : ℝ => g_cp (w + r • basisVec4 1) 0 2 -
        Ω_rot * g_cp (w + r • basisVec4 1) 3 2) =ᶠ[𝓝 (0 : ℝ)]
        (fun r : ℝ => bilinForm4 (g_W (modelShellPsi04 r q))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
          (fderiv ℝ (modelShellPsi04 r) q u_y)) := by
      filter_upwards [hlineB] with r hrB
      have hr1 : (w + r • basisVec4 1) 1 = r := by
        rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      have hr2 : (w + r • basisVec4 1) 2 = y := by
        rw [add_smul_basisVec4_coord_cc]; simp [y]
      have hr3 : (w + r • basisVec4 1) 3 = φ := by
        rw [add_smul_basisVec4_coord_cc]; simp [φ]
      rcases modelNonpole_col_vectors hg_cp hr₂_pos hr₂_half ha₀ hflowT_g hrB with
        ⟨hcb', _, _, _, _, _, _, _, _, hc0', _, hc2', hc3', _⟩
      rw [hcb' 0 2, hcb' 3 2, hc0', hc2', hc3']
      dsimp only
      simp only [hr1, hr2, hr3]
      change bilinForm4 (g_W (modelShellPsi04 r q)) (modelShellT4 (modelShellPsi04 r q))
          (fderiv ℝ (modelShellPsi04 r) q u_y) -
        Ω_rot * bilinForm4 (g_W (modelShellPsi04 r q)) (modelShellZ4 (modelShellPsi04 r q))
          (fderiv ℝ (modelShellPsi04 r) q u_y) = _
      unfold collarHorizonGen4 bilinForm4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have h_q_uy' : @inner ℝ Vec3 _ q u_y = 0 := h_q_uy
    have h_cross_uy' : q 0 * u_y 1 - q 1 * u_y 0 = 0 := h_cross_uy
    have hhd0 : HasDerivAt (fun r : ℝ => g_cp (w + r • basisVec4 1) 0 2 -
        Ω_rot * g_cp (w + r • basisVec4 1) 3 2) 0 0 :=
      (hMerid_deriv q hq_S2 u_y h_q_uy' h_cross_uy').congr_of_eventuallyEq hev_fn
    have hpd0 := pderiv4_eq_of_hasDerivAt_line 1 hd_sub hhd0
    have hd02 : DifferentiableAt ℝ (fun u => g_cp u 0 2) w :=
      ((hgcp_sm 0 2).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hd32 : DifferentiableAt ℝ (fun u => g_cp u 3 2) w :=
      ((hgcp_sm 3 2).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    rw [pderiv4_sub (f₁ := fun u => g_cp u 0 2) (f₂ := fun u => Ω_rot * g_cp u 3 2)
          hd02 ((differentiableAt_const Ω_rot).mul hd32) 1,
        pderiv4_mul (f₁ := fun _ => Ω_rot) (f₂ := fun u => g_cp u 3 2)
          (differentiableAt_const Ω_rot) hd32 1] at hpd0
    have hc_const : pderiv4 1 (fun _ : Vec4 => Ω_rot) w = 0 := by
      unfold pderiv4; rw [fderiv_const_apply, _root_.zero_apply]
    rw [hc_const, zero_mul, zero_add] at hpd0
    have hev32 : (fun u => g_cp u 3 2) =ᶠ[𝓝 w] (fun u => g_cp u 2 3) := by
      filter_upwards [hOpenB.mem_nhds hw] with u hu using (hgcp_symm_det u hu).1.apply 2 3
    have hp32 : pderiv4 1 (fun u => g_cp u 3 2) w = pderiv4 1 (fun u => g_cp u 2 3) w := by
      unfold pderiv4; rw [hev32.fderiv_eq]
    rw [hp32] at hpd0
    linarith only [hpd0]
  have hdr_03 : pderiv4 1 (fun u => g_cp u 0 3) w =
      Ω_rot * pderiv4 1 (fun u => g_cp u 3 3) w +
      σ_sign * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
    have hd_sub : DifferentiableAt ℝ (fun u => g_cp u 0 3 - Ω_rot * g_cp u 3 3) w :=
      (((hgcp_sm 0 3).sub ((contDiffOn_const (c := Ω_rot)).mul (hgcp_sm 3 3))).contDiffAt
        (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hev_fn : (fun r : ℝ => g_cp (w + r • basisVec4 1) 0 3 -
        Ω_rot * g_cp (w + r • basisVec4 1) 3 3) =ᶠ[𝓝 (0 : ℝ)]
        (fun r : ℝ => bilinForm4 (g_W (modelShellPsi04 r q))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
          (modelShellZ4 (modelShellPsi04 r q))) := by
      filter_upwards [hlineB] with r hrB
      have hr1 : (w + r • basisVec4 1) 1 = r := by
        rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      have hr2 : (w + r • basisVec4 1) 2 = y := by
        rw [add_smul_basisVec4_coord_cc]; simp [y]
      have hr3 : (w + r • basisVec4 1) 3 = φ := by
        rw [add_smul_basisVec4_coord_cc]; simp [φ]
      rcases modelNonpole_col_vectors hg_cp hr₂_pos hr₂_half ha₀ hflowT_g hrB with
        ⟨hcb', _, _, _, _, _, _, _, _, hc0', _, _, hc3', _⟩
      rw [hcb' 0 3, hcb' 3 3, hc0', hc3']
      dsimp only
      simp only [hr1, hr2, hr3]
      change bilinForm4 (g_W (modelShellPsi04 r q)) (modelShellT4 (modelShellPsi04 r q))
          (modelShellZ4 (modelShellPsi04 r q)) -
        Ω_rot * bilinForm4 (g_W (modelShellPsi04 r q)) (modelShellZ4 (modelShellPsi04 r q))
          (modelShellZ4 (modelShellPsi04 r q)) = _
      unfold collarHorizonGen4 bilinForm4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hhd := (hKZ_deriv q hq_S2).congr_of_eventuallyEq hev_fn
    rw [hqy] at hhd
    have hpd := pderiv4_eq_of_hasDerivAt_line 1 hd_sub hhd
    have hd03 : DifferentiableAt ℝ (fun u => g_cp u 0 3) w :=
      ((hgcp_sm 0 3).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hd33 : DifferentiableAt ℝ (fun u => g_cp u 3 3) w :=
      ((hgcp_sm 3 3).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    rw [pderiv4_sub (f₁ := fun u => g_cp u 0 3) (f₂ := fun u => Ω_rot * g_cp u 3 3)
          hd03 ((differentiableAt_const Ω_rot).mul hd33) 1,
        pderiv4_mul (f₁ := fun _ => Ω_rot) (f₂ := fun u => g_cp u 3 3)
          (differentiableAt_const Ω_rot) hd33 1] at hpd
    have hc_const : pderiv4 1 (fun _ : Vec4 => Ω_rot) w = 0 := by
      unfold pderiv4; rw [fderiv_const_apply, _root_.zero_apply]
    rw [hc_const, zero_mul, zero_add] at hpd
    linarith only [hpd]
  have hdr_00 : pderiv4 1 (fun u => g_cp u 0 0) w =
      2 * Ω_rot * pderiv4 1 (fun u => g_cp u 0 3) w -
      Ω_rot ^ 2 * pderiv4 1 (fun u => g_cp u 3 3) w := by
    have hrow_u : ∀ u ∈ B,
        (g_cp u)⁻¹ =
          boostedGncInvMat4 1 (a₀ ^ 2 * (1 + (u 2) ^ 2))
            (g_cp u 0 0) (g_cp u 0 2) (g_cp u 0 3)
            (g_cp u 2 2) (g_cp u 2 3) (g_cp u 3 3) ∧
        g_cp u 2 2 * g_cp u 3 3 - (g_cp u 2 3) ^ 2 ≠ 0 ∧
        (g_cp u)⁻¹ 1 1 = gradNormSq4 g_W modelShellRfn4 (χ u) := by
      intro u hu
      have hr := hrow1_all u hu
      exact ⟨hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2⟩
    exact (modelNonpole_g_cp_hdr00 ha₀ hgcp_sm hnp.2.1
      (fun u hu => ⟨(hnp.2.2 u hu).1, (hnp.2.2 u hu).2.1⟩)
      hrow_u hboost_norm hw hw1 hg22 hg23 hg33 hg02 hg03 hg00).1
  exact ⟨hg22, hg23, hg32, hg33, hg02, hg20, hg03, hg30, hg00, hdr_02, hdr_03, hdr_00⟩

private lemma matAct4_smul (A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : Vec4) :
    matAct4 A (c • v) = c • matAct4 A v := by
  ext i
  simp only [matAct4_apply, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Non-pole chart evaluation of the Papapetrou–Rainich invariants at any horizon point
`w ∈ modelNonpoleBox4 r₂` with `w 1 = 0`. -/
private lemma modelNonpole_horizon_papapetrou_eval
    {g_W g_cp A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar σ_sign : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    {w : Vec4} (hw : w ∈ modelNonpoleBox4 r₂) (hw1 : w 1 = 0) :
    let y := w 2
    let Γ := a₀ ^ 2 * (1 + y ^ 2)
    let K_cp : Vec4 := basisVec4 0 - Ω_rot • basisVec4 3
    let L0_cp : Vec4 := Γ⁻¹ • basisVec4 1
    matAct4 (papapetrouMixed4 g_cp modelShellT4 w) K_cp =
      (σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) • K_cp ∧
    bilinForm4 (g_cp w) K_cp (matAct4 (papapetrouMixed4 g_cp modelShellT4 w) L0_cp) =
      -(σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) ∧
    matAct4 (papapetrouStress4 g_cp modelShellT4 w) K_cp =
      (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) • K_cp ∧
    (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_cp modelShellT4 w *
        papapetrouStress4 g_cp modelShellT4 w) =
      (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) ^ 2 := by
  have hinv_props := modelNonpole_g_cp_invariance hg_cp hr₂_pos hr₂_half hVacW hflowT_g hflowZ_g
  have hrow1 := modelNonpole_g_cp_row1_and_inv hg_cp hr₂_pos hr₂_half ha₀ hVacW hflowT_g hflowZ_g hWit hw
  have hhor := modelNonpole_g_cp_horizon_and_derivs hg_cp hr₂_pos hr₂_half ha₀
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit hw hw1
  intro y Γ K_cp L0_cp
  let B := modelNonpoleBox4 r₂
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hgcp_sm := hinv_props.1
  have hpd03_zero := hinv_props.2.2 w hw
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hw.2.1, hw.2.2]
  have h1yp_pos : 0 < 1 + y ^ 2 := by positivity
  have ha0_ne : a₀ ≠ 0 := ha₀.ne'
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  rcases hhor with ⟨hg22, hg23, hg32, hg33, hg02, hg20, hg03, hg30, hg00, hdr_02, hdr_03, hdr_00⟩
  rcases hrow1 with ⟨hg01, hg10, hg11, hg12, hg21, hg13, hg31, _, hinv_w, _⟩
  have hline1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + t • basisVec4 1 ∈ B := by
    have hc : ContinuousAt (fun t : ℝ => w + t • basisVec4 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w + (0 : ℝ) • basisVec4 1 ∈ B := by simpa using hw
    exact hc.eventually (hOpenB.mem_nhds h0)
  have hline2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + t • basisVec4 2 ∈ B := by
    have hc : ContinuousAt (fun t : ℝ => w + t • basisVec4 2) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w + (0 : ℝ) • basisVec4 2 ∈ B := by simpa using hw
    exact hc.eventually (hOpenB.mem_nhds h0)
  have hd_g0 : ∀ b : Fin 4, DifferentiableAt ℝ (fun u => g_cp u 0 b) w := fun b =>
    ((hgcp_sm 0 b).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
  have hdr_01 : pderiv4 1 (fun u => g_cp u 0 1) w = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1 (hd_g0 1)
    have hev : (fun t : ℝ => g_cp (w + t • basisVec4 1) 0 1) =ᶠ[𝓝 (0 : ℝ)] fun _ => Γ := by
      filter_upwards [hline1] with t ht
      have h1 := (modelNonpole_g_cp_row1_and_inv hg_cp hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hWit ht).1
      have h2 : (w + t • basisVec4 1) 2 = y := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      dsimp only at h1; rw [h2] at h1; exact h1
    exact (hasDerivAt_const (0 : ℝ) Γ).congr_of_eventuallyEq hev
  have hd_quot : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2))
      (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) (0 : ℝ) := by
    have hyt : HasDerivAt (fun t : ℝ => y + t) (1 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))
    have hyt2 : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y) (0 : ℝ) := by
      have h1 := hyt.fun_mul hyt
      have hfn : (fun t : ℝ => (y + t) * (y + t)) = (fun t : ℝ => (y + t) ^ 2) := by ext t; ring
      have hdv : (1 : ℝ) * (y + 0) + (y + 0) * 1 = 2 * y := by ring
      rwa [hfn, hdv] at h1
    have hnum : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 2 * (1 - (y + t) ^ 2))
        (-8 * a₀ ^ 2 * y) (0 : ℝ) := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hyt2).const_mul (4 * a₀ ^ 2)
      have hdv : 4 * a₀ ^ 2 * ((0 : ℝ) - 2 * y) = -8 * a₀ ^ 2 * y := by ring
      rwa [hdv] at h1
    have hden : HasDerivAt (fun t : ℝ => 1 + (y + t) ^ 2) (2 * y) (0 : ℝ) := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hyt2
      rw [zero_add] at h1; exact h1
    have hq := hnum.div hden (by simpa using h1yp_pos.ne')
    have hdv : (-8 * a₀ ^ 2 * y * (1 + (y + 0) ^ 2) -
        4 * a₀ ^ 2 * (1 - (y + 0) ^ 2) * (2 * y)) / (1 + (y + 0) ^ 2) ^ 2 =
        -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rwa [hdv] at hq
  have hdy_01 : pderiv4 2 (fun u => g_cp u 0 1) w = 2 * a₀ ^ 2 * y := by
    apply pderiv4_eq_of_hasDerivAt_line 2 (hd_g0 1)
    have hev : (fun t : ℝ => g_cp (w + t • basisVec4 2) 0 1) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => a₀ ^ 2 * (1 + (y + t) ^ 2) := by
      filter_upwards [hline2] with t ht
      have h1 := (modelNonpole_g_cp_row1_and_inv hg_cp hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hWit ht).1
      have h2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      dsimp only at h1; rw [h2] at h1; exact h1
    have hyt : HasDerivAt (fun t : ℝ => y + t) (1 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hyt.fun_mul hyt)).const_mul (a₀ ^ 2)
    have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + (y + t) * (y + t))) =
        (fun t : ℝ => a₀ ^ 2 * (1 + (y + t) ^ 2)) := by ext t; ring
    have hdv : a₀ ^ 2 * ((0 : ℝ) + ((1 : ℝ) * (y + 0) + (y + 0) * 1)) = 2 * a₀ ^ 2 * y := by ring
    rw [hfn, hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hdy_02 : pderiv4 2 (fun u => g_cp u 0 2) w = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 2 (hd_g0 2)
    have hev : (fun t : ℝ => g_cp (w + t • basisVec4 2) 0 2) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hline2] with t ht
      have ht1 : (w + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      exact (modelNonpole_g_cp_horizon_and_derivs hg_cp hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1).2.2.2.2.1
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hdy_03 : pderiv4 2 (fun u => g_cp u 0 3) w =
      -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
    apply pderiv4_eq_of_hasDerivAt_line 2 (hd_g0 3)
    have hev : (fun t : ℝ => g_cp (w + t • basisVec4 2) 0 3) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Ω_rot * (4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2)) := by
      filter_upwards [hline2] with t ht
      have ht1 : (w + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      have ht2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      have h1 := (modelNonpole_g_cp_horizon_and_derivs hg_cp hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1).2.2.2.2.2.2.1
      dsimp only at h1; rwa [ht2] at h1
    have h1 := hd_quot.const_mul Ω_rot
    have hdv : Ω_rot * (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) =
        -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rw [hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hdy_00 : pderiv4 2 (fun u => g_cp u 0 0) w =
      -Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
    apply pderiv4_eq_of_hasDerivAt_line 2 (hd_g0 0)
    have hev : (fun t : ℝ => g_cp (w + t • basisVec4 2) 0 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Ω_rot ^ 2 * (4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2)) := by
      filter_upwards [hline2] with t ht
      have ht1 : (w + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      have ht2 : (w + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      have h1 := (modelNonpole_g_cp_horizon_and_derivs hg_cp hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1).2.2.2.2.2.2.2.2.1
      dsimp only at h1; rwa [ht2] at h1
    have h1 := hd_quot.const_mul (Ω_rot ^ 2)
    have hdv : Ω_rot ^ 2 * (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) =
        -Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rw [hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  let c23 := pderiv4 1 (fun u => g_cp u 2 3) w
  let c33 := pderiv4 1 (fun u => g_cp u 3 3) w
  let g33_0 := 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)
  let g22_0 := a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)
  have hg33_pos : 0 < g33_0 := by dsimp only [g33_0]; positivity
  have hg22_pos : 0 < g22_0 := by dsimp only [g22_0]; positivity
  have hGinv_mat : (g_cp w)⁻¹ =
      !![(0 : ℝ), Γ⁻¹, 0, 0;
         Γ⁻¹, 0, 0, -Ω_rot * Γ⁻¹;
         0, 0, g22_0⁻¹, 0;
         0, -Ω_rot * Γ⁻¹, 0, g33_0⁻¹] := by
    rw [hinv_w]
    change boostedGncInvMat4 1 Γ (g_cp w 0 0) (g_cp w 0 2) (g_cp w 0 3)
        (g_cp w 2 2) (g_cp w 2 3) (g_cp w 3 3) = _
    rw [boostedGncInvMat4, hg02, hg23,
        show g_cp w 0 0 = Ω_rot ^ 2 * g33_0 from hg00,
        show g_cp w 0 3 = Ω_rot * g33_0 from hg03,
        show g_cp w 2 2 = g22_0 from hg22,
        show g_cp w 3 3 = g33_0 from hg33]
    have h0_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
    have hΔ_ne : g22_0 * g33_0 ≠ 0 := mul_ne_zero hg22_pos.ne' hg33_pos.ne'
    have hΓΔ_ne : Γ * (g22_0 * g33_0) ≠ 0 := mul_ne_zero hΓ_pos.ne' hΔ_ne
    have he11 : g22_0 * (Ω_rot * g33_0) ^ 2 / (g22_0 * g33_0) = Ω_rot ^ 2 * g33_0 := by
      rw [div_eq_iff hΔ_ne]; ring
    have he13 : -1 * (g22_0 * (Ω_rot * g33_0)) / (Γ * (g22_0 * g33_0)) = -Ω_rot * (1 / Γ) := by
      rw [mul_one_div, div_eq_div_iff hΓΔ_ne hΓ_pos.ne']; ring
    have he22 : g33_0 / (g22_0 * g33_0) = 1 / g22_0 := by
      rw [div_eq_div_iff hΔ_ne hg22_pos.ne']; ring
    have he33 : g22_0 / (g22_0 * g33_0) = 1 / g33_0 := by
      rw [div_eq_div_iff hΔ_ne hg33_pos.ne']; ring
    ext i j; revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
        one_pow, h0_sq, mul_zero, zero_mul, sub_zero, zero_add, neg_zero, zero_div,
        inv_eq_one_div, he11, sub_self, he13, he22, he33]
  let f01 := -(Ω_rot ^ 2 * c33 + 2 * Ω_rot * σ_sign * g33_0)
  let f02 := Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
  let f12 := Ω_rot * c23 - 2 * a₀ ^ 2 * y
  let f13 := Ω_rot * c33 + σ_sign * g33_0
  let f23 := -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
  have hdr_00' : pderiv4 1 (fun u => g_cp u 0 0) w =
      Ω_rot ^ 2 * c33 + 2 * Ω_rot * σ_sign * g33_0 := by
    rw [hdr_00, hdr_03]; dsimp only [c33, g33_0, y]; ring
  have hF_mat : papapetrouForm4 g_cp modelShellT4 w =
      !![(0 : ℝ), f01, f02, 0;
         -f01, 0, f12, f13;
         -f02, -f12, 0, f23;
         0, -f13, -f23, 0] := by
    ext i j
    rw [papapetrouForm4_modelShellT4]
    revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.empty_val',
         (hpd03_zero 0 0).1, (hpd03_zero 0 1).1, (hpd03_zero 0 2).1, (hpd03_zero 0 3).1,
         (hpd03_zero 0 0).2, (hpd03_zero 0 1).2, (hpd03_zero 0 2).2, (hpd03_zero 0 3).2,
         hdr_00', hdr_01, hdr_02, hdr_03, hdy_00, hdy_01, hdy_02, hdy_03];
       norm_num;
       try dsimp only [f01, f02, f12, f13, f23, c23, c33, g33_0, y];
       try ring)
  let M_cp := papapetrouMixed4 g_cp modelShellT4 w
  let TM_cp := papapetrouStress4 g_cp modelShellT4 w
  let lamM := σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2
  have hM_eq : M_cp = (g_cp w)⁻¹ * papapetrouForm4 g_cp modelShellT4 w := rfl
  have hM_mat : M_cp =
      !![-Γ⁻¹ * f01, 0, Γ⁻¹ * f12, Γ⁻¹ * f13;
         0, Γ⁻¹ * (f01 + Ω_rot * f13), Γ⁻¹ * (f02 + Ω_rot * f23), 0;
         -g22_0⁻¹ * f02, -g22_0⁻¹ * f12, 0, g22_0⁻¹ * f23;
         Ω_rot * Γ⁻¹ * f01, -g33_0⁻¹ * f13, -(Ω_rot * Γ⁻¹ * f12 + g33_0⁻¹ * f23), -Ω_rot * Γ⁻¹ * f13] := by
    rw [hM_eq, hGinv_mat, hF_mat]
    ext i j; revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val'];
       norm_num; try ring)
  have hf02_rel : f02 + Ω_rot * f23 = 0 := by dsimp only [f02, f23]; ring
  have hf01_rel : f01 + Ω_rot * f13 = -Ω_rot * σ_sign * g33_0 := by dsimp only [f01, f13]; ring
  have h1y_ne' : 1 - (w 2) ^ 2 ≠ 0 := h1y_pos.ne'
  have h1yp_ne' : 1 + (w 2) ^ 2 ≠ 0 := h1yp_pos.ne'
  have hMK : matAct4 M_cp K_cp = lamM • K_cp := by
    ext i; revert i; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      (simp only [matAct4_apply, hM_mat, Fin.sum_univ_four, K_cp, PiLp.sub_apply,
         PiLp.smul_apply, smul_eq_mul, basisVec4_coord_cc, Matrix.of_apply, Matrix.cons_val',
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', hf02_rel];
       try norm_num;
       try dsimp only [lamM, f01, f02, f12, f13, f23, Γ, g22_0, g33_0, y];
       try (field_simp [h1y_ne', h1yp_ne', ha0_ne]; try ring))
  have hKML0 : bilinForm4 (g_cp w) K_cp (matAct4 M_cp L0_cp) = -lamM := by
    unfold bilinForm4
    simp only [Fin.sum_univ_four, matAct4_apply, hM_mat, K_cp, L0_cp,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_cc,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', hf01_rel,
      hg00, hg01, hg10, hg02, hg20, hg03, hg30, hg11, hg12, hg21, hg13, hg31,
      hg22, hg23, hg32, hg33]
    norm_num
    dsimp only [lamM, f01, f02, f12, f13, f23, Γ, g22_0, g33_0, y]
    field_simp [h1y_ne', h1yp_ne', ha0_ne]; ring
  have htrM2 : Matrix.trace (M_cp * M_cp) =
      32 * Ω_rot ^ 2 * ((1 - y ^ 2) ^ 2 - 4 * y ^ 2) / (1 + y ^ 2) ^ 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
      hM_mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', hf02_rel, hf01_rel]
    norm_num
    dsimp only [f01, f02, f12, f13, f23, Γ, g22_0, g33_0, y]
    rcases hσ_sign with rfl | rfl <;>
      (field_simp [h1y_ne', h1yp_ne', ha0_ne]; ring)
  have hM2K : matAct4 (M_cp * M_cp) K_cp = (lamM ^ 2) • K_cp := by
    rw [matAct4_mul, hMK, matAct4_smul, hMK, smul_smul, sq]
  have hlam_diff : lamM ^ 2 - (1 / 4 : ℝ) * Matrix.trace (M_cp * M_cp) =
      8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2 := by
    rw [htrM2]
    dsimp only [lamM, y]
    rcases hσ_sign with rfl | rfl <;>
      (field_simp [h1yp_ne']; ring)
  have hTMK : matAct4 TM_cp K_cp = (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) • K_cp := by
    have hexp : matAct4 TM_cp K_cp =
        matAct4 (M_cp * M_cp) K_cp -
        ((1 / 4 : ℝ) * Matrix.trace (M_cp * M_cp)) • K_cp := by
      ext i; revert i; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        (simp only [TM_cp, papapetrouStress4, maxwellStressOp4, M_cp, papapetrouMixed4,
           matAct4_apply, Fin.sum_univ_four, Matrix.sub_apply, Matrix.smul_apply,
           Matrix.one_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
         norm_num; ring)
    rw [hexp, hM2K, ← sub_smul, hlam_diff]
  have htrTM2 : (1 / 4 : ℝ) * Matrix.trace (TM_cp * TM_cp) =
      (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) ^ 2 := by
    have hGinv_symm : (g_cp w)⁻¹.IsSymm := by
      rw [hGinv_mat]
      ext i j; revert i j
      refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
        (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;> simp
    have hsq_id := maxwellStressOp4_sq_eq_trace_smul_one hGinv_symm
      (papapetrouForm4_transpose g_cp modelShellT4 w)
    change TM_cp * TM_cp = ((1 / 4 : ℝ) * Matrix.trace (TM_cp * TM_cp)) • 1 at hsq_id
    have hact1 : matAct4 (TM_cp * TM_cp) K_cp =
        ((8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) ^ 2) • K_cp := by
      rw [matAct4_mul, hTMK, matAct4_smul, hTMK, smul_smul]; congr 1; ring
    have hact2 : matAct4 (TM_cp * TM_cp) K_cp =
        ((1 / 4 : ℝ) * Matrix.trace (TM_cp * TM_cp)) • K_cp := by
      conv_lhs => rw [hsq_id]
      rw [matAct4_smul_mat, matAct4_one]
    have h0 := congr_arg (fun v : Vec4 => v 0) (hact2.symm.trans hact1)
    have hK0 : K_cp 0 = 1 := by simp [K_cp, basisVec4_coord_cc]
    simpa [PiLp.smul_apply, smul_eq_mul, hK0] using h0
  exact ⟨hMK, hKML0, hTMK, htrTM2⟩

/-- Exact evaluation of the Papapetrou–Rainich invariants (`tr(T_M²)`, `μ`, `T_M K_W`, `M K_W`,
and `g_W(K_W, M L₀_W)`) across the entire model horizon `modelShellHorizon4 r₂` (including both
axis poles by continuity from the non-pole spherical chart). -/
lemma modelShell_horizon_rainich_eval
    {g_W A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar) :
    ∀ z ∈ modelShellHorizon4 r₂,
      let y := (radProjS2 (spatialVec3 z)) 2
      let K_W := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
      (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 z *
          papapetrouStress4 g_W modelShellT4 z) =
        (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) ^ 2 ∧
      papapetrouMu4 g_W modelShellT4 z = 8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2 ∧
      matAct4 (papapetrouStress4 g_W modelShellT4 z) (K_W z) =
        (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) • K_W z ∧
      matAct4 (papapetrouMixed4 g_W modelShellT4 z) (K_W z) =
        (σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) • K_W z ∧
      bilinForm4 (g_W z) (K_W z)
          (matAct4 (papapetrouMixed4 g_W modelShellT4 z) (modelShellL04 a₀ z)) =
        -(σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by
  let U₂ := modelShellCollar4 r₂
  let H₂ := modelShellHorizon4 r₂
  let B := modelNonpoleBox4 r₂
  let χ := modelNonpoleChart4
  let g_cp := pullbackSym2_4 χ g_W
  let K_W := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
  have hOpenU : IsOpen U₂ := isOpen_modelShellCollar4 r₂
  have hOpenB : IsOpen B := isOpen_modelNonpoleBox4 r₂
  have hH_sub : H₂ ⊆ U₂ := fun _ hz => hz.1
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₂_pos hr₂_half ha₀
  have hms_sm := contDiffOn_modelShell_fields hr₂_half ha₀
  have hgW_det : ∀ x ∈ U₂, (g_W x).det ≠ 0 :=
    fun x hx => (hVacW.lorentzian x hx).det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 U₂ := contDiffOn_const
  have hpap_sm := contDiffOn_papapetrou_fields hOpenU hVacW.smooth hgW_det hT_sm
  have hχ_T : ∀ w ∈ B, fderiv ℝ χ w (modelShellT4 w) = modelShellT4 (χ w) := by
    intro w hw
    have hcd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => χ u μ) w := fun μ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hnp.1).contDiffAt
        (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ χ w :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    ext μ
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
    have hc : HasFDerivAt (fun u => pr (χ u)) (pr.comp (fderiv ℝ χ w)) w :=
      pr.hasFDerivAt.comp w hχd.hasFDerivAt
    change pr (fderiv ℝ χ w (basisVec4 0)) = (modelShellT4 (χ w)) μ
    rw [← (hcols.2 w hw).1 μ]
    change pr (fderiv ℝ χ w (basisVec4 0)) = fderiv ℝ (fun u => pr (χ u)) w (basisVec4 0)
    rw [hc.fderiv]; rfl
  have hpap_inv := papapetrou_pullback_invariance hOpenB hOpenU hnp.1 hnp.2.1
    (fun w hw => (hnp.2.2 w hw).2.2) hVacW.smooth hgW_det hT_sm hχ_T
  -- Non-pole horizon evaluation transferred directly to `z ∈ H₂` with `y(z) ∈ (-1, 1)`
  have hnonpole_all : ∀ z ∈ H₂, (radProjS2 (spatialVec3 z)) 2 ∈ Ioo (-1 : ℝ) 1 →
      let y := (radProjS2 (spatialVec3 z)) 2
      (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 z *
          papapetrouStress4 g_W modelShellT4 z) =
        (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) ^ 2 ∧
      matAct4 (papapetrouStress4 g_W modelShellT4 z) (K_W z) =
        (8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2) • K_W z ∧
      matAct4 (papapetrouMixed4 g_W modelShellT4 z) (K_W z) =
        (σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) • K_W z ∧
      bilinForm4 (g_W z) (K_W z)
          (matAct4 (papapetrouMixed4 g_W modelShellT4 z) (modelShellL04 a₀ z)) =
        -(σ_sign * Ω_rot * 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by
    intro z hz hy_Ioo
    rcases hcols.1 z hz.1 hy_Ioo with ⟨w, hw, hχw⟩
    have hw1 : w 1 = 0 := by rw [← (hnp.2.2 w hw).1, hχw, hz.2]
    have hwy : w 2 = (radProjS2 (spatialVec3 z)) 2 := by
      rw [← hχw, (hnp.2.2 w hw).2.1]; rfl
    rcases modelNonpole_horizon_papapetrou_eval (hg_cp := rfl) hr₂_pos hr₂_half ha₀ hσ_sign
      hVacW hflowT_g hflowZ_g hKZ_deriv hWit hw hw1 with ⟨hMK_cp, hKML0_cp, hTMK_cp, htr_cp⟩
    rcases hpap_inv w hw with ⟨hM_conj, hTM_conj, hμ_eq, _, _, _⟩
    let J := jacobianMat4 χ w
    have hdetJ : J.det ≠ 0 := (hnp.2.2 w hw).2.2
    let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
    have hΓ_ne : Γ ≠ 0 := by dsimp only [Γ]; positivity
    let K_cp : Vec4 := basisVec4 0 - Ω_rot • basisVec4 3
    let L0_cp : Vec4 := Γ⁻¹ • basisVec4 1
    have hJK : matAct4 J K_cp = K_W z := by
      rw [← hχw]
      ext μ
      dsimp only [J, χ]
      simp only [matAct4_apply, Fin.sum_univ_four, K_cp, K_W, collarHorizonGen4,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_cc]
      norm_num
      rw [(hcols.2 w hw).1 μ, (hcols.2 w hw).2.2 μ]
      ring
    have hJL0 : matAct4 J L0_cp = modelShellL04 a₀ z := by
      have hΓz : modelShellGamma4 a₀ (modelNonpoleChart4 w) = Γ := by
        unfold modelShellGamma4; rw [(hnp.2.2 w hw).2.1]; rfl
      rw [← hχw]
      ext μ
      dsimp only [J, χ]
      simp only [matAct4_apply, Fin.sum_univ_four, L0_cp, PiLp.smul_apply, smul_eq_mul,
        basisVec4_coord_cc]
      norm_num
      rw [(hcols.2 w hw).2.1 μ, hΓz]
      field_simp [hΓ_ne]
    -- 1. `(1/4) tr(TM_W^2)` via `TM_W * J = J * TM_cp`
    have htr_W : (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 z *
        papapetrouStress4 g_W modelShellT4 z) =
        (8 * Ω_rot ^ 2 / (1 + ((radProjS2 (spatialVec3 z)) 2) ^ 2) ^ 2) ^ 2 := by
      have hTM_sim : papapetrouStress4 g_W modelShellT4 (χ w) =
          J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹ := by
        have hJJi : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdetJ)
        calc papapetrouStress4 g_W modelShellT4 (χ w)
            = papapetrouStress4 g_W modelShellT4 (χ w) * (J * J⁻¹) := by rw [hJJi, Matrix.mul_one]
          _ = (papapetrouStress4 g_W modelShellT4 (χ w) * J) * J⁻¹ := by rw [Matrix.mul_assoc]
          _ = J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹ := by rw [hTM_conj, Matrix.mul_assoc]
      have hJiJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdetJ)
      have hsq_tr : Matrix.trace (papapetrouStress4 g_W modelShellT4 (χ w) *
          papapetrouStress4 g_W modelShellT4 (χ w)) =
          Matrix.trace (papapetrouStress4 g_cp modelShellT4 w *
            papapetrouStress4 g_cp modelShellT4 w) := by
        rw [hTM_sim]
        have hmul : (J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹) *
            (J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹) =
            J * (papapetrouStress4 g_cp modelShellT4 w *
              papapetrouStress4 g_cp modelShellT4 w) * J⁻¹ := by
          calc (J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹) *
                (J * papapetrouStress4 g_cp modelShellT4 w * J⁻¹)
              = J * papapetrouStress4 g_cp modelShellT4 w * (J⁻¹ * J) *
                  papapetrouStress4 g_cp modelShellT4 w * J⁻¹ := by simp only [Matrix.mul_assoc]
            _ = J * (papapetrouStress4 g_cp modelShellT4 w *
                  papapetrouStress4 g_cp modelShellT4 w) * J⁻¹ := by
                rw [hJiJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hmul, Matrix.trace_mul_cycle, hJiJ, Matrix.one_mul]
      conv_lhs => rw [← hχw]
      change (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 (χ w) *
          papapetrouStress4 g_W modelShellT4 (χ w)) = _
      rw [hsq_tr]
      dsimp only [g_cp, χ]
      rw [htr_cp, hwy]
    -- 2. `TM_W *ᵥ K_W z`
    have hTMK_W : matAct4 (papapetrouStress4 g_W modelShellT4 z) (K_W z) =
        (8 * Ω_rot ^ 2 / (1 + ((radProjS2 (spatialVec3 z)) 2) ^ 2) ^ 2) • K_W z := by
      conv_lhs => rw [← hJK, ← hχw]
      rw [← matAct4_mul, hTM_conj, matAct4_mul, hTMK_cp, matAct4_smul, hwy]
      dsimp only [J, χ, K_cp] at hJK
      rw [hJK]
    -- 3. `M_W *ᵥ K_W z`
    have hMK_W : matAct4 (papapetrouMixed4 g_W modelShellT4 z) (K_W z) =
        (σ_sign * Ω_rot * 4 * (1 - ((radProjS2 (spatialVec3 z)) 2) ^ 2) /
          (1 + ((radProjS2 (spatialVec3 z)) 2) ^ 2) ^ 2) • K_W z := by
      conv_lhs => rw [← hJK, ← hχw]
      rw [← matAct4_mul, hM_conj, matAct4_mul, hMK_cp, matAct4_smul, hwy]
      dsimp only [J, χ, K_cp] at hJK
      rw [hJK]
    -- 4. `g_W(K_W z, M_W *ᵥ L₀_W z)`
    have hKML0_W : bilinForm4 (g_W z) (K_W z)
        (matAct4 (papapetrouMixed4 g_W modelShellT4 z) (modelShellL04 a₀ z)) =
        -(σ_sign * Ω_rot * 4 * (1 - ((radProjS2 (spatialVec3 z)) 2) ^ 2) /
          (1 + ((radProjS2 (spatialVec3 z)) 2) ^ 2) ^ 2) := by
      rw [← hJK, ← hJL0]
      conv_lhs => rw [← hχw]
      rw [← matAct4_mul, hM_conj, matAct4_mul, bilinForm4_matAct4_both]
      change bilinForm4 (g_cp w) K_cp (matAct4 (papapetrouMixed4 g_cp modelShellT4 w) L0_cp) = _
      rw [hKML0_cp, hwy]
    exact ⟨htr_W, hTMK_W, hMK_W, hKML0_W⟩
  -- Continuity of `y_fn z := (radProjS2 (spatialVec3 z)) 2` and all fields on `H₂`
  let y_fn : Vec4 → ℝ := fun z => (radProjS2 (spatialVec3 z)) 2
  have hy_cont : ContinuousOn y_fn H₂ := by
    have hsp_cont : Continuous spatialVec3 := by
      have hfn : spatialVec3 = fun z : Vec4 =>
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) z) • mkVec3 1 0 0 +
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) z) • mkVec3 0 1 0 +
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) z) • mkVec3 0 0 1 := by
        ext z i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
          simp [spatialVec3]
      rw [hfn]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.smul continuous_const).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.smul continuous_const)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.smul continuous_const))
    have hsp_ne : ∀ z ∈ H₂, ‖spatialVec3 z‖ ≠ 0 := by
      intro z hz
      have h1 : |shellRadius4 z - 2| < r₂ := hz.1
      unfold shellRadius4 at h1
      linarith [abs_lt.mp h1, hr₂_half]
    have hrad_c : ContinuousOn (fun z : Vec4 => (‖spatialVec3 z‖)⁻¹ • spatialVec3 z) H₂ :=
      ((hsp_cont.norm.continuousOn.inv₀ hsp_ne).smul hsp_cont.continuousOn)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hrad_c
  have h1yp_ne : ∀ z ∈ H₂, (1 + (y_fn z) ^ 2) ^ 2 ≠ 0 := fun z _ => by positivity
  have hKW_cont : ∀ μ : Fin 4, ContinuousOn (fun z => K_W z μ) H₂ := by
    intro μ
    have hcZ : Continuous fun z : Vec4 => modelShellZ4 z μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.comp contDiff_modelShellZ4.continuous
    have hfn : (fun z => K_W z μ) = fun z => (basisVec4 0) μ - Ω_rot * modelShellZ4 z μ := by
      ext z; rfl
    rw [hfn]; exact continuousOn_const.sub (continuousOn_const.mul hcZ.continuousOn)
  have hL0_cont : ∀ μ : Fin 4, ContinuousOn (fun z => modelShellL04 a₀ z μ) H₂ := fun μ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn
      (hms_sm.2.2.2 : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellL04 a₀) U₂)).continuousOn).mono hH_sub
  have hM_cont : ∀ a b : Fin 4, ContinuousOn (fun z => papapetrouMixed4 g_W modelShellT4 z a b) H₂ :=
    fun a b => (hpap_sm.1 a b).continuousOn.mono hH_sub
  have hTM_cont : ∀ a b : Fin 4, ContinuousOn (fun z => papapetrouStress4 g_W modelShellT4 z a b) H₂ :=
    fun a b => (hpap_sm.2.1 a b).continuousOn.mono hH_sub
  have hg_cont : ∀ a b : Fin 4, ContinuousOn (fun z => g_W z a b) H₂ :=
    fun a b => (hVacW.smooth a b).continuousOn.mono hH_sub
  -- Extend all 4 algebraic identities to `H₂` by `modelShellHorizon_eq_zero_of_nonpole`
  have htr_H : ∀ z ∈ H₂,
      (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 z *
        papapetrouStress4 g_W modelShellT4 z) =
        (8 * Ω_rot ^ 2 / (1 + (y_fn z) ^ 2) ^ 2) ^ 2 := by
    have hden_c : ContinuousOn (fun z => (1 + (y_fn z) ^ 2) ^ 2) H₂ :=
      (continuousOn_const.add (hy_cont.pow 2)).pow 2
    have hzero := modelShellHorizon_eq_zero_of_nonpole hr₂_pos
      (F := fun z => (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
          papapetrouStress4 g_W modelShellT4 z a b * papapetrouStress4 g_W modelShellT4 z b a -
        (8 * Ω_rot ^ 2 / (1 + (y_fn z) ^ 2) ^ 2) ^ 2)
      ((continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ => (hTM_cont a b).mul (hTM_cont b a))).sub
        ((continuousOn_const.div hden_c h1yp_ne).pow 2))
      (fun z hz hy => sub_eq_zero.mpr (hnonpole_all z hz hy).1)
    intro z hz; exact sub_eq_zero.mp (hzero z hz)
  have hTMK_H : ∀ z ∈ H₂,
      matAct4 (papapetrouStress4 g_W modelShellT4 z) (K_W z) =
        (8 * Ω_rot ^ 2 / (1 + (y_fn z) ^ 2) ^ 2) • K_W z := by
    have hden_c : ContinuousOn (fun z => (1 + (y_fn z) ^ 2) ^ 2) H₂ :=
      (continuousOn_const.add (hy_cont.pow 2)).pow 2
    have hcoord : ∀ μ : Fin 4, ∀ z ∈ H₂,
        ∑ b : Fin 4, papapetrouStress4 g_W modelShellT4 z μ b * K_W z b -
          (8 * Ω_rot ^ 2 / (1 + (y_fn z) ^ 2) ^ 2) * K_W z μ = 0 := fun μ =>
      modelShellHorizon_eq_zero_of_nonpole hr₂_pos
        (F := fun z => ∑ b : Fin 4, papapetrouStress4 g_W modelShellT4 z μ b * K_W z b -
          (8 * Ω_rot ^ 2 / (1 + (y_fn z) ^ 2) ^ 2) * K_W z μ)
        ((continuousOn_finsetSum _ fun b _ => (hTM_cont μ b).mul (hKW_cont b)).sub
          ((continuousOn_const.div hden_c h1yp_ne).mul (hKW_cont μ)))
        (fun z hz hy => sub_eq_zero.mpr (congr_arg (fun v : Vec4 => v μ) (hnonpole_all z hz hy).2.1))
    intro z hz; ext μ; exact sub_eq_zero.mp (hcoord μ z hz)
  have hMK_H : ∀ z ∈ H₂,
      matAct4 (papapetrouMixed4 g_W modelShellT4 z) (K_W z) =
        (σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2) / (1 + (y_fn z) ^ 2) ^ 2) • K_W z := by
    have hden_c : ContinuousOn (fun z => (1 + (y_fn z) ^ 2) ^ 2) H₂ :=
      (continuousOn_const.add (hy_cont.pow 2)).pow 2
    have hnum_c : ContinuousOn (fun z => σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2)) H₂ :=
      continuousOn_const.mul (continuousOn_const.sub (hy_cont.pow 2))
    have hcoord : ∀ μ : Fin 4, ∀ z ∈ H₂,
        ∑ b : Fin 4, papapetrouMixed4 g_W modelShellT4 z μ b * K_W z b -
          (σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2) / (1 + (y_fn z) ^ 2) ^ 2) * K_W z μ = 0 := fun μ =>
      modelShellHorizon_eq_zero_of_nonpole hr₂_pos
        (F := fun z => ∑ b : Fin 4, papapetrouMixed4 g_W modelShellT4 z μ b * K_W z b -
          (σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2) / (1 + (y_fn z) ^ 2) ^ 2) * K_W z μ)
        ((continuousOn_finsetSum _ fun b _ => (hM_cont μ b).mul (hKW_cont b)).sub
          ((hnum_c.div hden_c h1yp_ne).mul (hKW_cont μ)))
        (fun z hz hy => sub_eq_zero.mpr (congr_arg (fun v : Vec4 => v μ) (hnonpole_all z hz hy).2.2.1))
    intro z hz; ext μ; exact sub_eq_zero.mp (hcoord μ z hz)
  have hKML0_H : ∀ z ∈ H₂,
      bilinForm4 (g_W z) (K_W z)
        (matAct4 (papapetrouMixed4 g_W modelShellT4 z) (modelShellL04 a₀ z)) =
        -(σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2) / (1 + (y_fn z) ^ 2) ^ 2) := by
    have hden_c : ContinuousOn (fun z => (1 + (y_fn z) ^ 2) ^ 2) H₂ :=
      (continuousOn_const.add (hy_cont.pow 2)).pow 2
    have hnum_c : ContinuousOn (fun z => σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2)) H₂ :=
      continuousOn_const.mul (continuousOn_const.sub (hy_cont.pow 2))
    have hzero := modelShellHorizon_eq_zero_of_nonpole hr₂_pos
      (F := fun z => ∑ a : Fin 4, ∑ b : Fin 4, g_W z a b * K_W z a *
          (∑ c : Fin 4, papapetrouMixed4 g_W modelShellT4 z b c * modelShellL04 a₀ z c) -
        (-(σ_sign * Ω_rot * 4 * (1 - (y_fn z) ^ 2) / (1 + (y_fn z) ^ 2) ^ 2)))
      ((continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
          ((hg_cont a b).mul (hKW_cont a)).mul
            (continuousOn_finsetSum _ fun c _ => (hM_cont b c).mul (hL0_cont c))).sub
        ((hnum_c.div hden_c h1yp_ne).neg))
      (fun z hz hy => sub_eq_zero.mpr (hnonpole_all z hz hy).2.2.2)
    intro z hz; exact sub_eq_zero.mp (hzero z hz)
  intro z hz
  refine ⟨htr_H z hz, ?_, hTMK_H z hz, hMK_H z hz, hKML0_H z hz⟩
  unfold papapetrouMu4
  rw [htr_H z hz]
  exact Real.sqrt_sq (by positivity)

/-- 1D power Taylor bound via Lagrange MVT (`exists_hasDerivAt_eq_slope`). -/
private lemma abs_le_mul_pow_of_hasDerivAt_zero_cc {f f' : ℝ → ℝ} {r M : ℝ} {k : ℕ}
    (hf0 : f 0 = 0) (hM : 0 ≤ M)
    (hd : ∀ s ∈ Icc (-|r|) |r|, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc (-|r|) |r|, |f' s| ≤ M * |s| ^ k) :
    |f r| ≤ M * |r| ^ (k + 1) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have habs_r : |r| = -r := abs_of_neg hr_neg
    have hsub : Icc r 0 ⊆ Icc (-|r|) |r| := fun s hs =>
      ⟨by rw [habs_r]; linarith [hs.1], by rw [habs_r]; linarith [hs.2, hr_neg]⟩
    have hcont : ContinuousOn f (Icc r 0) := fun s hs =>
      (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd_oo : ∀ s ∈ Ioo r 0, HasDerivAt f (f' s) s := fun s hs =>
      hd s (hsub (Ioo_subset_Icc_self hs))
    rcases exists_hasDerivAt_eq_slope f f' hr_neg hcont hd_oo with ⟨c, hc, hslope⟩
    have hc_mem : c ∈ Icc (-|r|) |r| := hsub (Ioo_subset_Icc_self hc)
    have hc_abs : |c| ≤ |r| := abs_le.mpr hc_mem
    have hfr : f r = f' c * r := by
      rw [hf0, zero_sub, zero_sub, neg_div_neg_eq] at hslope
      exact ((eq_div_iff hr_neg.ne).mp hslope).symm
    rw [hfr, abs_mul, pow_succ]
    calc |f' c| * |r|
        ≤ (M * |c| ^ k) * |r| := mul_le_mul_of_nonneg_right (hb c hc_mem) (abs_nonneg r)
      _ ≤ (M * |r| ^ k) * |r| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc_abs k) hM)
            (abs_nonneg r)
      _ = M * (|r| ^ k * |r|) := by ring
  · rw [hf0, abs_zero, zero_pow (Nat.succ_ne_zero k), mul_zero]
  · have habs_r : |r| = r := abs_of_pos hr_pos
    have hsub : Icc 0 r ⊆ Icc (-|r|) |r| := fun s hs =>
      ⟨by rw [habs_r]; linarith [hs.1, hr_pos], by rw [habs_r]; linarith [hs.2]⟩
    have hcont : ContinuousOn f (Icc 0 r) := fun s hs =>
      (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd_oo : ∀ s ∈ Ioo 0 r, HasDerivAt f (f' s) s := fun s hs =>
      hd s (hsub (Ioo_subset_Icc_self hs))
    rcases exists_hasDerivAt_eq_slope f f' hr_pos hcont hd_oo with ⟨c, hc, hslope⟩
    have hc_mem : c ∈ Icc (-|r|) |r| := hsub (Ioo_subset_Icc_self hc)
    have hc_abs : |c| ≤ |r| := abs_le.mpr hc_mem
    have hfr : f r = f' c * r := by
      rw [hf0, sub_zero, sub_zero] at hslope
      exact ((eq_div_iff hr_pos.ne').mp hslope).symm
    rw [hfr, abs_mul, pow_succ]
    calc |f' c| * |r|
        ≤ (M * |c| ^ k) * |r| := mul_le_mul_of_nonneg_right (hb c hc_mem) (abs_nonneg r)
      _ ≤ (M * |r| ^ k) * |r| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc_abs k) hM)
            (abs_nonneg r)
      _ = M * (|r| ^ k * |r|) := by ring

private def rotZMat4_cc (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 : ℝ), 0, 0, 0;
     0, Real.cos θ, -Real.sin θ, 0;
     0, Real.sin θ, Real.cos θ, 0;
     0, 0, 0, 1]

private lemma jacobianMat4_modelShellFlowZ4 (θ : ℝ) (u : Vec4) :
    jacobianMat4 (modelShellFlowZ4 θ) u = rotZMat4_cc θ := by
  ext m a
  have hd : DifferentiableAt ℝ (fun x : Vec4 => (modelShellFlowZ4 θ x) m) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp u
      (((contDiff_modelShellFlowZ4.comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) u)
  unfold jacobianMat4
  apply pderiv4_eq_of_hasDerivAt_line a hd
  have hfn : (fun t : ℝ => (modelShellFlowZ4 θ (u + t • basisVec4 a)) m) =
      fun t : ℝ => (modelShellFlowZ4 θ u) m + rotZMat4_cc θ m a * t := by
    ext t
    clear hd
    revert m a
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (dsimp only [rotZMat4_cc, modelShellFlowZ4, rotZ3, spatialVec3];
       simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
         mkShell4_zero, mkShell4_one, mkShell4_two, mkShell4_three,
         mkVec3_zero, mkVec3_one, mkVec3_two, add_smul_basisVec4_coord_cc];
       try norm_num; try exact (by ring))
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => rotZMat4_cc θ m a * t) (rotZMat4_cc θ m a) (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (rotZMat4_cc θ m a)
  simpa using (hasDerivAt_const (0 : ℝ) ((modelShellFlowZ4 θ u) m)).fun_add h1

/-- `(modelShellFlowT4, modelShellFlowZ4)` invariance of the Papapetrou–Rainich fields on
`modelShellCollar4 r₂`, and existence of a subcollar `0 < r_0 ≤ r₂ / 2` where
`(1 / 4) tr(T_M²) ≥ Ω_rot⁴ > 0`. -/
private lemma exists_pos_rainich_subcollar
    {g_W A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar) :
    (∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      papapetrouMixed4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouMixed4 g_W modelShellT4 z ∧
      papapetrouStress4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouStress4 g_W modelShellT4 z ∧
      papapetrouMu4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouMu4 g_W modelShellT4 z ∧
      papapetrouProjPlus4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouProjPlus4 g_W modelShellT4 z ∧
      papapetrouProjVec4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouProjVec4 g_W modelShellT4 z ∧
      papapetrouNormScalar4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouNormScalar4 g_W modelShellT4 z) ∧
    (∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      papapetrouNormScalar4 g_W modelShellT4 (modelShellFlowZ4 θ z) =
        papapetrouNormScalar4 g_W modelShellT4 z) ∧
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ r₂ / 2 ∧
      ∀ z ∈ modelShellCollar4 r_0,
        Ω_rot ^ 4 ≤ (1 / 4 : ℝ) * Matrix.trace
          (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z) := by
  let U₂ := modelShellCollar4 r₂
  let H₂ := modelShellHorizon4 r₂
  have hOpenU : IsOpen U₂ := isOpen_modelShellCollar4 r₂
  have hgW_det : ∀ x ∈ U₂, (g_W x).det ≠ 0 :=
    fun x hx => (hVacW.lorentzian x hx).det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 U₂ := contDiffOn_const
  have hflow_props := modelShell_flow_and_invariance_properties r₂ a₀
  have hjac_flT : ∀ (s : ℝ) (z : Vec4), jacobianMat4 (modelShellFlowT4 s) z = 1 := by
    intro s z; ext μ ν
    have hd : DifferentiableAt ℝ (fun u : Vec4 => (modelShellFlowT4 s u) μ) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).differentiableAt.comp z
        (differentiableAt_id.add (differentiableAt_const _))
    unfold jacobianMat4
    apply pderiv4_eq_of_hasDerivAt_line ν hd
    have hfn : (fun t : ℝ => (modelShellFlowT4 s (z + t • basisVec4 ν)) μ) =
        fun t : ℝ => (z μ + (if μ = 0 then s else 0)) + t * (if μ = ν then 1 else 0) := by
      ext t
      unfold modelShellFlowT4
      rw [add_smul_basisVec4_coord_cc, add_smul_basisVec4_coord_cc]
      by_cases hμν : μ = ν <;> simp [hμν, add_left_comm, add_comm]
    rw [hfn]
    have h1 : HasDerivAt (fun t : ℝ => t * (if μ = ν then (1 : ℝ) else 0))
        (if μ = ν then 1 else 0) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (if μ = ν then (1 : ℝ) else 0)
    have h2 := (hasDerivAt_const (0 : ℝ) (z μ + (if μ = 0 then s else 0))).fun_add h1
    rw [zero_add] at h2
    simpa [Matrix.one_apply] using h2
  have hflT_all : ∀ s : ℝ, ∀ z ∈ U₂,
      papapetrouMixed4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouMixed4 g_W modelShellT4 z ∧
      papapetrouStress4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouStress4 g_W modelShellT4 z ∧
      papapetrouMu4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouMu4 g_W modelShellT4 z ∧
      papapetrouProjPlus4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouProjPlus4 g_W modelShellT4 z ∧
      papapetrouProjVec4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouProjVec4 g_W modelShellT4 z ∧
      papapetrouNormScalar4 g_W modelShellT4 (modelShellFlowT4 s z) =
        papapetrouNormScalar4 g_W modelShellT4 z := by
    intro s z hz
    have hflT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellFlowT4 s) U₂ :=
      contDiffOn_id.add contDiffOn_const
    have hflT_maps : MapsTo (modelShellFlowT4 s) U₂ U₂ := hflow_props.2.2.2.1 s
    have hflT_det : ∀ u ∈ U₂, (jacobianMat4 (modelShellFlowT4 s) u).det ≠ 0 := by
      intro u _; rw [hjac_flT s u, Matrix.det_one]; exact one_ne_zero
    have hflT_T : ∀ u ∈ U₂, fderiv ℝ (modelShellFlowT4 s) u (modelShellT4 u) =
        modelShellT4 (modelShellFlowT4 s u) := by
      intro u _
      have hd : DifferentiableAt ℝ (modelShellFlowT4 s) u :=
        differentiableAt_id.add (differentiableAt_const _)
      ext μ
      let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
      have hc : HasFDerivAt (fun w => pr (modelShellFlowT4 s w))
          (pr.comp (fderiv ℝ (modelShellFlowT4 s) u)) u :=
        pr.hasFDerivAt.comp u hd.hasFDerivAt
      have hcoord : jacobianMat4 (modelShellFlowT4 s) u μ 0 =
          pr (fderiv ℝ (modelShellFlowT4 s) u (basisVec4 0)) := by
        change fderiv ℝ (fun w => pr (modelShellFlowT4 s w)) u (basisVec4 0) = _
        rw [hc.fderiv]; rfl
      change pr (fderiv ℝ (modelShellFlowT4 s) u (basisVec4 0)) = (basisVec4 0) μ
      rw [← hcoord, hjac_flT s u, Matrix.one_apply, basisVec4_coord_cc]
    have hpb_eq : ∀ u ∈ U₂, pullbackSym2_4 (modelShellFlowT4 s) g_W u = g_W u := by
      intro u hu
      unfold pullbackSym2_4
      rw [hjac_flT s u, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hflowT_g s u hu]
    have hev_pb : pullbackSym2_4 (modelShellFlowT4 s) g_W =ᶠ[𝓝 z] g_W :=
      Filter.eventuallyEq_of_mem (hOpenU.mem_nhds hz) hpb_eq
    have hF_eq : papapetrouForm4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouForm4 g_W modelShellT4 z := by
      ext a b
      rw [papapetrouForm4_modelShellT4, papapetrouForm4_modelShellT4]
      have hev_b : (fun y => pullbackSym2_4 (modelShellFlowT4 s) g_W y 0 b) =ᶠ[𝓝 z]
          fun y => g_W y 0 b := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) b
      have hev_a : (fun y => pullbackSym2_4 (modelShellFlowT4 s) g_W y 0 a) =ᶠ[𝓝 z]
          fun y => g_W y 0 a := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) a
      unfold pderiv4
      rw [hev_b.fderiv_eq, hev_a.fderiv_eq]
    have hg_z : pullbackSym2_4 (modelShellFlowT4 s) g_W z = g_W z := hpb_eq z hz
    have hM_loc : papapetrouMixed4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouMixed4 g_W modelShellT4 z := by
      unfold papapetrouMixed4; rw [hg_z, hF_eq]
    have hTM_loc : papapetrouStress4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouStress4 g_W modelShellT4 z := by
      unfold papapetrouStress4; rw [hg_z, hF_eq]
    have hμ_loc : papapetrouMu4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouMu4 g_W modelShellT4 z := by
      unfold papapetrouMu4; rw [hTM_loc]
    have hP_loc : papapetrouProjPlus4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouProjPlus4 g_W modelShellT4 z := by
      unfold papapetrouProjPlus4; rw [hμ_loc, hTM_loc]
    have hu_loc : papapetrouProjVec4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouProjVec4 g_W modelShellT4 z := by
      unfold papapetrouProjVec4; rw [hP_loc]
    have hQ_loc : papapetrouNormScalar4 (pullbackSym2_4 (modelShellFlowT4 s) g_W) modelShellT4 z =
        papapetrouNormScalar4 g_W modelShellT4 z := by
      unfold papapetrouNormScalar4; rw [hg_z, hu_loc]
    rcases papapetrou_pullback_invariance hOpenU hOpenU hflT_sm hflT_maps hflT_det
      hVacW.smooth hgW_det hT_sm hflT_T z hz with ⟨hM, hTM, hμ, hP, hu, hQ⟩
    rw [hjac_flT s z, Matrix.mul_one, Matrix.one_mul] at hM hTM hP
    rw [hjac_flT s z, matAct4_one] at hu
    rw [hM_loc] at hM; rw [hTM_loc] at hTM; rw [hμ_loc] at hμ
    rw [hP_loc] at hP; rw [hu_loc] at hu; rw [hQ_loc] at hQ
    exact ⟨hM, hTM, hμ.symm, hP, hu, hQ.symm⟩
  have hflZ_Q : ∀ θ : ℝ, ∀ z ∈ U₂,
      papapetrouNormScalar4 g_W modelShellT4 (modelShellFlowZ4 θ z) =
        papapetrouNormScalar4 g_W modelShellT4 z := by
    intro θ z hz
    have hflZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellFlowZ4 θ) U₂ :=
      (contDiff_modelShellFlowZ4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hflZ_maps : MapsTo (modelShellFlowZ4 θ) U₂ U₂ := hflow_props.2.2.2.2.1 θ
    have hpb_eq : ∀ u ∈ U₂, pullbackSym2_4 (modelShellFlowZ4 θ) g_W u = g_W u := hflowZ_g θ
    have hflZ_det : ∀ u ∈ U₂, (jacobianMat4 (modelShellFlowZ4 θ) u).det ≠ 0 := by
      intro u hu
      have hd : ((jacobianMat4 (modelShellFlowZ4 θ) u).transpose *
          g_W (modelShellFlowZ4 θ u) * jacobianMat4 (modelShellFlowZ4 θ) u).det ≠ 0 := by
        change (pullbackSym2_4 (modelShellFlowZ4 θ) g_W u).det ≠ 0
        rw [hpb_eq u hu]; exact hgW_det u hu
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      exact right_ne_zero_of_mul hd
    have hflZ_T : ∀ u ∈ U₂, fderiv ℝ (modelShellFlowZ4 θ) u (modelShellT4 u) =
        modelShellT4 (modelShellFlowZ4 θ u) := by
      intro u _
      have hd : DifferentiableAt ℝ (modelShellFlowZ4 θ) u :=
        ((contDiff_modelShellFlowZ4.comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) u
      ext μ
      let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
      have hc : HasFDerivAt (fun w => pr (modelShellFlowZ4 θ w))
          (pr.comp (fderiv ℝ (modelShellFlowZ4 θ) u)) u :=
        pr.hasFDerivAt.comp u hd.hasFDerivAt
      have hcoord : jacobianMat4 (modelShellFlowZ4 θ) u μ 0 =
          pr (fderiv ℝ (modelShellFlowZ4 θ) u (basisVec4 0)) := by
        change fderiv ℝ (fun w => pr (modelShellFlowZ4 θ w)) u (basisVec4 0) = _
        rw [hc.fderiv]; rfl
      change pr (fderiv ℝ (modelShellFlowZ4 θ) u (basisVec4 0)) = (basisVec4 0) μ
      rw [← hcoord, jacobianMat4_modelShellFlowZ4 θ u]
      revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;> simp [rotZMat4_cc, basisVec4_coord_cc]
    have hev_pb : pullbackSym2_4 (modelShellFlowZ4 θ) g_W =ᶠ[𝓝 z] g_W :=
      Filter.eventuallyEq_of_mem (hOpenU.mem_nhds hz) hpb_eq
    have hF_eq : papapetrouForm4 (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) modelShellT4 z =
        papapetrouForm4 g_W modelShellT4 z := by
      ext a b
      rw [papapetrouForm4_modelShellT4, papapetrouForm4_modelShellT4]
      have hev_b : (fun y => pullbackSym2_4 (modelShellFlowZ4 θ) g_W y 0 b) =ᶠ[𝓝 z]
          fun y => g_W y 0 b := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) b
      have hev_a : (fun y => pullbackSym2_4 (modelShellFlowZ4 θ) g_W y 0 a) =ᶠ[𝓝 z]
          fun y => g_W y 0 a := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) a
      unfold pderiv4
      rw [hev_b.fderiv_eq, hev_a.fderiv_eq]
    have hg_z : pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z := hpb_eq z hz
    have hQ_loc : papapetrouNormScalar4 (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) modelShellT4 z =
        papapetrouNormScalar4 g_W modelShellT4 z := by
      unfold papapetrouNormScalar4 papapetrouProjVec4 papapetrouProjPlus4 papapetrouMu4
        papapetrouStress4
      rw [hg_z, hF_eq]
    have hQ := (papapetrou_pullback_invariance hOpenU hOpenU hflZ_sm hflZ_maps hflZ_det
      hVacW.smooth hgW_det hT_sm hflZ_T z hz).2.2.2.2.2
    exact hQ.symm.trans hQ_loc
  refine ⟨hflT_all, hflZ_Q, ?_⟩
  -- Subcollar positivity via sequential compactness on `t = 0` slices
  by_contra! hnot
  let r_seq : ℕ → ℝ := fun n => r₂ / (2 * ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n => by dsimp only [r_seq]; positivity
  have hr_le : ∀ n : ℕ, r_seq n ≤ r₂ / 2 := fun n => by
    dsimp only [r_seq]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hex : ∀ n : ℕ, ∃ z ∈ modelShellCollar4 (r_seq n),
      (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z) <
        Ω_rot ^ 4 := fun n => hnot (r_seq n) (hr_pos n) (hr_le n)
  choose z_seq hz_mem hz_lt using hex
  let zb_seq : ℕ → Vec4 := fun n => mkShell4 0 (spatialVec3 (z_seq n))
  have hzb_mem : ∀ n : ℕ, zb_seq n ∈ modelShellCollar4 (r_seq n) := by
    intro n
    change |‖spatialVec3 (mkShell4 0 (spatialVec3 (z_seq n)))‖ - 2| < r_seq n
    rw [spatialVec3_mkShell4]; exact hz_mem n
  have hzb_U2 : ∀ n : ℕ, zb_seq n ∈ U₂ := fun n =>
    modelShellCollar4_mono (le_trans (hr_le n) (half_le_self hr₂_pos.le)) (hzb_mem n)
  have hzb_lt : ∀ n : ℕ,
      (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 (zb_seq n) *
          papapetrouStress4 g_W modelShellT4 (zb_seq n)) < Ω_rot ^ 4 := by
    intro n
    have hfl : modelShellFlowT4 (z_seq n 0) (zb_seq n) = z_seq n := by
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [zb_seq, modelShellFlowT4, mkShell4, spatialVec3, basisVec4]
    have hTM_eq := (hflT_all (z_seq n 0) (zb_seq n) (hzb_U2 n)).2.1
    rw [hfl] at hTM_eq
    rw [← hTM_eq]; exact hz_lt n
  have hzb_ball : ∀ n : ℕ, zb_seq n ∈ Metric.closedBall (0 : Vec4) 3 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := modelShellCollar4_radius_bounds hr₂_half (hzb_U2 n)
    have hsq : ‖zb_seq n‖ ^ 2 = ‖spatialVec3 (zb_seq n)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [zb_seq, Fin.sum_univ_four, Fin.sum_univ_three, mkShell4, spatialVec3]
    have hnorm_eq : ‖zb_seq n‖ = shellRadius4 (zb_seq n) := by
      unfold shellRadius4
      rw [← Real.sqrt_sq (norm_nonneg (zb_seq n)), hsq,
          Real.sqrt_sq (norm_nonneg _)]
    linarith [hb.2.1]
  rcases (isCompact_closedBall (0 : Vec4) 3).tendsto_subseq hzb_ball with ⟨w, _, φ, hφ_mono, hφ_lim⟩
  have hr_lim : Tendsto (fun k : ℕ => r_seq (φ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => r_seq n) atTop (𝓝 0) := by
      dsimp only [r_seq]
      have hd : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hd
    exact h1.comp hφ_mono.tendsto_atTop
  have hsh_cont : Continuous shellRadius4 := continuous_norm.comp contDiff_spatialVec3.continuous
  have hsh_lim : Tendsto (fun k : ℕ => |shellRadius4 (zb_seq (φ k)) - 2|) atTop
      (𝓝 |shellRadius4 w - 2|) :=
    ((hsh_cont.sub continuous_const).abs.continuousAt).tendsto.comp hφ_lim
  have hsh_zero : |shellRadius4 w - 2| ≤ 0 :=
    le_of_tendsto_of_tendsto hsh_lim hr_lim (Eventually.of_forall fun k => (hzb_mem (φ k)).le)
  have hw_rad : shellRadius4 w = 2 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hsh_zero)
  have hw_H2 : w ∈ H₂ := by
    refine ⟨?_, ?_⟩
    · change |shellRadius4 w - 2| < r₂; rw [hw_rad]; simpa using hr₂_pos
    · unfold modelShellRfn4; linarith [hw_rad]
  have hpap_sm := contDiffOn_papapetrou_fields hOpenU hVacW.smooth hgW_det hT_sm
  let tr_fn : Vec4 → ℝ := fun z =>
    (1 / 4 : ℝ) * Matrix.trace
      (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z)
  have htr_cont : ContinuousAt tr_fn w := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) tr_fn U₂ := by
      have hfn : tr_fn = fun z => (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
          papapetrouStress4 g_W modelShellT4 z a b *
            papapetrouStress4 g_W modelShellT4 z b a := by ext z; rfl
      rw [hfn]
      exact contDiffOn_const.mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (hpap_sm.2.1 a b).mul (hpap_sm.2.1 b a))
    exact (hc.continuousOn.continuousAt (hOpenU.mem_nhds hw_H2.1))
  have htr_le : tr_fn w ≤ Ω_rot ^ 4 :=
    le_of_tendsto (htr_cont.tendsto.comp hφ_lim)
      (Eventually.of_forall fun k => (hzb_lt (φ k)).le)
  have htr_eval := (modelShell_horizon_rainich_eval hr₂_pos hr₂_half ha₀ hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit w hw_H2).1
  change tr_fn w = _ at htr_eval
  let y := (radProjS2 (spatialVec3 w)) 2
  have hy_sq : y ^ 2 ≤ 1 := by
    have hnz : spatialVec3 w ≠ 0 :=
      (modelShellCollar4_radius_bounds hr₂_half hw_H2.1).2.2.1
    have hq : ‖radProjS2 (spatialVec3 w)‖ = 1 := radProjS2_mem_unitSphere2 hnz
    have hsq : ‖radProjS2 (spatialVec3 w)‖ ^ 2 = 1 := by rw [hq]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    nlinarith only [hsq, sq_nonneg (radProjS2 (spatialVec3 w) 0),
      sq_nonneg (radProjS2 (spatialVec3 w) 1)]
  have h1yp_le : (1 + y ^ 2) ^ 2 ≤ 4 := by
    have hpos : 0 ≤ 1 + y ^ 2 := by positivity
    nlinarith [hy_sq]
  have hΩ4_pos : 0 < Ω_rot ^ 4 := by
    have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
    positivity
  have hge : 2 * Ω_rot ^ 2 ≤ 8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [h1yp_le, sq_nonneg Ω_rot]
  have htr_ge : 4 * Ω_rot ^ 4 ≤ tr_fn w := by
    rw [htr_eval]
    nlinarith [hge, sq_nonneg Ω_rot]
  linarith [htr_le, htr_ge, hΩ4_pos]

/-- Universal 2nd-order vanishing along coordinate `1` for a product `A(u) * B(u)` on an open
domain `B_0` when `A w = 0`, `pderiv4 1 A w = 0`, and `B w = 0`. -/
private lemma pderiv4_1_twice_mul_eq_zero {B_0 : Set Vec4} (hOpen : IsOpen B_0)
    {A B : Vec4 → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A B_0) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B B_0)
    {w : Vec4} (hw : w ∈ B_0)
    (hAw : A w = 0) (hdAw : pderiv4 1 A w = 0) (hBw : B w = 0) :
    (A w * B w = 0) ∧
    pderiv4 1 (fun u => A u * B u) w = 0 ∧
    pderiv4 1 (pderiv4 1 (fun u => A u * B u)) w = 0 := by
  have hdA_sm := contDiffOn_pderiv4_of_isOpen hOpen hA 1
  have hdB_sm := contDiffOn_pderiv4_of_isOpen hOpen hB 1
  have hline : ∀ᶠ u : Vec4 in 𝓝 w,
      pderiv4 1 (fun x => A x * B x) u = pderiv4 1 A u * B u + A u * pderiv4 1 B u := by
    filter_upwards [hOpen.mem_nhds hw] with u hu
    exact pderiv4_mul
      ((hA.contDiffAt (hOpen.mem_nhds hu)).differentiableAt (by simp))
      ((hB.contDiffAt (hOpen.mem_nhds hu)).differentiableAt (by simp)) 1
  have hd1 : pderiv4 1 (fun x => A x * B x) w = 0 := by
    rw [Filter.Eventually.self_of_nhds hline, hdAw, hAw, zero_mul, zero_mul, add_zero]
  have hev_fn : pderiv4 1 (fun x => A x * B x) =ᶠ[𝓝 w]
      fun u => pderiv4 1 A u * B u + A u * pderiv4 1 B u := hline
  have hd2_eq : pderiv4 1 (pderiv4 1 (fun x => A x * B x)) w =
      pderiv4 1 (fun u => pderiv4 1 A u * B u + A u * pderiv4 1 B u) w := by
    change fderiv ℝ (pderiv4 1 (fun x => A x * B x)) w (basisVec4 1) =
      fderiv ℝ (fun u => pderiv4 1 A u * B u + A u * pderiv4 1 B u) w (basisVec4 1)
    rw [hev_fn.fderiv_eq]
  have hd_pA : DifferentiableAt ℝ (pderiv4 1 A) w :=
    (hdA_sm.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have hd_pB : DifferentiableAt ℝ (pderiv4 1 B) w :=
    (hdB_sm.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have hd_A : DifferentiableAt ℝ A w :=
    (hA.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have hd_B : DifferentiableAt ℝ B w :=
    (hB.contDiffAt (hOpen.mem_nhds hw)).differentiableAt (by simp)
  have hp_add : pderiv4 1 (fun u => pderiv4 1 A u * B u + A u * pderiv4 1 B u) w =
      pderiv4 1 (fun u => pderiv4 1 A u * B u) w +
      pderiv4 1 (fun u => A u * pderiv4 1 B u) w := by
    have h1 := ((hd_pA.fun_mul hd_B).hasFDerivAt.fun_add (hd_A.fun_mul hd_pB).hasFDerivAt).fderiv
    change fderiv ℝ (fun u => pderiv4 1 A u * B u + A u * pderiv4 1 B u) w (basisVec4 1) =
      fderiv ℝ (fun u => pderiv4 1 A u * B u) w (basisVec4 1) +
      fderiv ℝ (fun u => A u * pderiv4 1 B u) w (basisVec4 1)
    rw [h1, _root_.add_apply]
  have hd2 : pderiv4 1 (pderiv4 1 (fun x => A x * B x)) w = 0 := by
    rw [hd2_eq, hp_add, pderiv4_mul hd_pA hd_B 1, pderiv4_mul hd_A hd_pB 1]
    simp only [hBw, hdAw, hAw]; ring
  exact ⟨by rw [hAw, zero_mul], hd1, hd2⟩

/-- Pointwise non-pole horizon (`w' 1 = 0`) evaluation of `Q_cp`, `u_cp 1`, `u_cp 2`,
`pderiv4 1 (u_cp · 1)`, and `pderiv4 1 Q_cp` on `modelNonpoleBox4 r_0`. -/
private lemma modelNonpole_horizon_Q_u_eval
    {g_W g_cp A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ r_0 C_collar σ_sign : ℝ}
    (hg_cp : g_cp = pullbackSym2_4 modelNonpoleChart4 g_W)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hr₀_le : r_0 ≤ r₂ / 2)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    (htr_cp_pos : ∀ u ∈ modelNonpoleBox4 r_0,
      0 < (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_cp modelShellT4 u * papapetrouStress4 g_cp modelShellT4 u))
    {w' : Vec4} (hw'₀ : w' ∈ modelNonpoleBox4 r_0) (hw'1 : w' 1 = 0) :
    let Q_cp := papapetrouNormScalar4 g_cp modelShellT4
    let u_cp := papapetrouProjVec4 g_cp modelShellT4
    Q_cp w' = 0 ∧ u_cp w' 1 = 0 ∧ u_cp w' 2 = 0 ∧
    pderiv4 1 (fun u => u_cp u 1) w' = 0 ∧ pderiv4 1 Q_cp w' = 0 := by
  intro Q_cp u_cp
  let B := modelNonpoleBox4 r₂
  let B₀ := modelNonpoleBox4 r_0
  let M_cp := papapetrouMixed4 g_cp modelShellT4
  let TM_cp := papapetrouStress4 g_cp modelShellT4
  let μ_cp := papapetrouMu4 g_cp modelShellT4
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hB₀_sub : B₀ ⊆ B := fun u hu =>
    ⟨⟨by linarith [hu.1.1, hr₀_le_r2], by linarith [hu.1.2, hr₀_le_r2]⟩, hu.2⟩
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hOpenB₀ := isOpen_modelNonpoleBox4 r_0
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hinv_props := modelNonpole_g_cp_invariance (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half
    hVacW hflowT_g hflowZ_g
  have hgcp_sm := hinv_props.1
  have hgcp_det : ∀ u ∈ B, (g_cp u).det ≠ 0 := fun u hu => (hinv_props.2.1 u hu).2
  have hT_B : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 B := contDiffOn_const
  have hpap_cp := contDiffOn_papapetrou_fields hOpenB hgcp_sm hgcp_det hT_B
  rcases hpap_cp.2.2 hB₀_sub htr_cp_pos with ⟨hμcp_sm, _, hucp_sm, hQcp_sm⟩
  have hw' : w' ∈ B := hB₀_sub hw'₀
  let y := w' 2
  let Γ := a₀ ^ 2 * (1 + y ^ 2)
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith only [hw'.2.1, hw'.2.2]
  have h1yp_pos : 0 < 1 + y ^ 2 := by positivity
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  have ha0_ne : a₀ ≠ 0 := ha₀.ne'
  have h1y_ne : 1 - (w' 2) ^ 2 ≠ 0 := h1y_pos.ne'
  have h1yp_ne : 1 + (w' 2) ^ 2 ≠ 0 := h1yp_pos.ne'
  have hrow_all : ∀ u ∈ B, _ := fun u hu =>
    modelNonpole_g_cp_row1_and_inv (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
      hVacW hflowT_g hflowZ_g hWit hu
  have hhor_w' := modelNonpole_g_cp_horizon_and_derivs (g_cp := g_cp) (hg_cp := hg_cp)
    hr₂_pos hr₂_half ha₀ hVacW hflowT_g hflowZ_g hKZ_deriv hWit hw' hw'1
  rcases hhor_w' with ⟨hg22, hg23, hg32, hg33, hg02, hg20, hg03, hg30, hg00, hdr_02, hdr_03, hdr_00⟩
  rcases hrow_all w' hw' with ⟨_, _, _, _, _, _, _, _, hinv_w', _⟩
  rcases hWit.witness with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hboost_norm, _⟩
  have hhdr00_pair := modelNonpole_g_cp_hdr00 ha₀ hgcp_sm hnp.2.1
    (fun u hu => ⟨(hnp.2.2 u hu).1, (hnp.2.2 u hu).2.1⟩)
    (fun u hu =>
      have hr := hrow_all u hu
      ⟨hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2⟩)
    hboost_norm hw' hw'1 hg22 hg23 hg33 hg02 hg03 hg00
  have hginv_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (g_cp u)⁻¹ a b) B :=
    contDiffOn_matrix4_inv hgcp_sm hgcp_det
  have hpd1_inv11 : pderiv4 1 (fun u => (g_cp u)⁻¹ 1 1) w' = 0 :=
    pderiv4_eq_of_hasDerivAt_line 1
      (((hginv_sm 1 1).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
      hhdr00_pair.2
  rcases modelNonpole_horizon_papapetrou_eval (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
    hσ_sign hVacW hflowT_g hflowZ_g hKZ_deriv hWit hw' hw'1 with ⟨_, _, _, htrTM2_w'⟩
  have hμ_w' : μ_cp w' = 8 * Ω_rot ^ 2 / (1 + y ^ 2) ^ 2 := by
    unfold μ_cp papapetrouMu4
    change Real.sqrt ((1 / 4 : ℝ) * Matrix.trace (TM_cp w' * TM_cp w')) = _
    rw [htrTM2_w']
    exact Real.sqrt_sq (by positivity)
  have hμ_pos_w' : 0 < μ_cp w' := by
    rw [hμ_w']; have : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne; positivity
  have hpd03_zero : ∀ u ∈ B, ∀ a b : Fin 4,
      pderiv4 0 (fun x => g_cp x a b) u = 0 ∧ pderiv4 3 (fun x => g_cp x a b) u = 0 :=
    hinv_props.2.2
  have hF_zeros : ∀ u ∈ B,
      papapetrouForm4 g_cp modelShellT4 u 0 0 = 0 ∧
      papapetrouForm4 g_cp modelShellT4 u 0 3 = 0 ∧
      papapetrouForm4 g_cp modelShellT4 u 3 0 = 0 ∧
      papapetrouForm4 g_cp modelShellT4 u 3 3 = 0 ∧
      papapetrouForm4 g_cp modelShellT4 u 1 1 = 0 ∧
      papapetrouForm4 g_cp modelShellT4 u 2 2 = 0 := by
    intro u hu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [papapetrouForm4_modelShellT4];
       try rw [(hpd03_zero u hu 0 0).1];
       try rw [(hpd03_zero u hu 0 3).1, (hpd03_zero u hu 0 0).2];
       ring)
  have hM1_formulas : ∀ u ∈ B,
      M_cp u 1 0 = (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 0 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 0 ∧
      M_cp u 1 3 = (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 3 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 3 ∧
      M_cp u 1 2 = (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 2 -
        (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ * pderiv4 2 (fun x => g_cp x 0 0) u -
        (g_cp u)⁻¹ 1 3 * pderiv4 2 (fun x => g_cp x 0 3) u := by
    intro u hu
    rcases hF_zeros u hu with ⟨hf00, hf03, hf30, hf33, _, hf22⟩
    have hinv_u := (hrow_all u hu).2.2.2.2.2.2.2.2.1
    have hinv10 : (g_cp u)⁻¹ 1 0 = (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ := by
      rw [hinv_u]; simp [boostedGncInvMat4]
    have hf02_u : papapetrouForm4 g_cp modelShellT4 u 0 2 =
        -pderiv4 2 (fun x => g_cp x 0 0) u := by
      rw [papapetrouForm4_modelShellT4, (hpd03_zero u hu 0 2).1, zero_sub]
    have hf32_u : papapetrouForm4 g_cp modelShellT4 u 3 2 =
        -pderiv4 2 (fun x => g_cp x 0 3) u := by
      rw [papapetrouForm4_modelShellT4, (hpd03_zero u hu 0 2).2, zero_sub]
    refine ⟨?_, ?_, ?_⟩
    · change ∑ k : Fin 4, (g_cp u)⁻¹ 1 k * papapetrouForm4 g_cp modelShellT4 u k 0 = _
      simp only [Fin.sum_univ_four, hf00, hf30]; ring
    · change ∑ k : Fin 4, (g_cp u)⁻¹ 1 k * papapetrouForm4 g_cp modelShellT4 u k 3 = _
      simp only [Fin.sum_univ_four, hf03, hf33]; ring
    · change ∑ k : Fin 4, (g_cp u)⁻¹ 1 k * papapetrouForm4 g_cp modelShellT4 u k 2 = _
      simp only [Fin.sum_univ_four, hf22, hinv10, hf02_u, hf32_u]; ring
  let g33_0 := 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)
  let g22_0 := a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)
  have hg33_pos : 0 < g33_0 := by dsimp only [g33_0]; positivity
  have hg22_pos : 0 < g22_0 := by dsimp only [g22_0]; positivity
  have h0_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hΔ_ne_0 : g22_0 * g33_0 ≠ 0 := mul_ne_zero hg22_pos.ne' hg33_pos.ne'
  have hΓΔ_ne_0 : Γ * (g22_0 * g33_0) ≠ 0 := mul_ne_zero hΓ_pos.ne' hΔ_ne_0
  have hGinv_w' : (g_cp w')⁻¹ =
      !![(0 : ℝ), Γ⁻¹, 0, 0;
         Γ⁻¹, 0, 0, -Ω_rot * Γ⁻¹;
         0, 0, g22_0⁻¹, 0;
         0, -Ω_rot * Γ⁻¹, 0, g33_0⁻¹] := by
    rw [hinv_w']
    change boostedGncInvMat4 1 Γ (g_cp w' 0 0) (g_cp w' 0 2) (g_cp w' 0 3)
        (g_cp w' 2 2) (g_cp w' 2 3) (g_cp w' 3 3) = _
    rw [boostedGncInvMat4, hg02, hg23,
        show g_cp w' 0 0 = Ω_rot ^ 2 * g33_0 from hg00,
        show g_cp w' 0 3 = Ω_rot * g33_0 from hg03,
        show g_cp w' 2 2 = g22_0 from hg22,
        show g_cp w' 3 3 = g33_0 from hg33]
    have he11 : g22_0 * (Ω_rot * g33_0) ^ 2 / (g22_0 * g33_0) = Ω_rot ^ 2 * g33_0 := by
      rw [div_eq_iff hΔ_ne_0]; ring
    have he13 : -1 * (g22_0 * (Ω_rot * g33_0)) / (Γ * (g22_0 * g33_0)) = -Ω_rot * (1 / Γ) := by
      rw [mul_one_div, div_eq_div_iff hΓΔ_ne_0 hΓ_pos.ne']; ring
    have he22 : g33_0 / (g22_0 * g33_0) = 1 / g22_0 := by
      rw [div_eq_div_iff hΔ_ne_0 hg22_pos.ne']; ring
    have he33 : g22_0 / (g22_0 * g33_0) = 1 / g33_0 := by
      rw [div_eq_div_iff hΔ_ne_0 hg33_pos.ne']; ring
    ext i j; revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
        one_pow, h0_sq, mul_zero, zero_mul, sub_zero, zero_add, neg_zero, zero_div,
        inv_eq_one_div, he11, sub_self, he13, he22, he33]
  have hinv11_w' : (g_cp w')⁻¹ 1 1 = 0 := by rw [hGinv_w']; simp
  have hinv12_w' : (g_cp w')⁻¹ 1 2 = 0 := by rw [hGinv_w']; simp
  have hinv13_w' : (g_cp w')⁻¹ 1 3 = -Ω_rot / Γ := by
    rw [hGinv_w']; simp [div_eq_mul_inv]
  have hline1 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), w' + r • basisVec4 1 ∈ B := by
    have hc : ContinuousAt (fun r : ℝ => w' + r • basisVec4 1) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w' + (0 : ℝ) • basisVec4 1 ∈ B := by simpa using hw'
    exact hc.eventually (hOpenB.mem_nhds h0)
  have hline2_0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w' + t • basisVec4 2 ∈ B₀ := by
    have hc : ContinuousAt (fun t : ℝ => w' + t • basisVec4 2) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w' + (0 : ℝ) • basisVec4 2 ∈ B₀ := by simpa using hw'₀
    exact hc.eventually (hOpenB₀.mem_nhds h0)
  have hhd_g : ∀ a b : Fin 4,
      HasDerivAt (fun r : ℝ => g_cp (w' + r • basisVec4 1) a b)
        (pderiv4 1 (fun u => g_cp u a b) w') (0 : ℝ) := fun a b =>
    hasDerivAt_line_pderiv4
      (((hgcp_sm a b).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)) 1
  let c22 := pderiv4 1 (fun u => g_cp u 2 2) w'
  let c23 := pderiv4 1 (fun u => g_cp u 2 3) w'
  let c33 := pderiv4 1 (fun u => g_cp u 3 3) w'
  let Δ_r : ℝ → ℝ := fun r =>
    g_cp (w' + r • basisVec4 1) 2 2 * g_cp (w' + r • basisVec4 1) 3 3 -
    (g_cp (w' + r • basisVec4 1) 2 3) ^ 2
  have hΔ0 : Δ_r 0 = g22_0 * g33_0 := by
    dsimp only [Δ_r]; simp only [zero_smul, add_zero, hg22, hg33, hg23]; ring
  have hΔ0_ne : Δ_r 0 ≠ 0 := by rw [hΔ0]; exact hΔ_ne_0
  have hhd_Δ : HasDerivAt Δ_r (c22 * g33_0 + g22_0 * c33) (0 : ℝ) := by
    have h1 := ((hhd_g 2 2).fun_mul (hhd_g 3 3)).fun_sub ((hhd_g 2 3).fun_mul (hhd_g 2 3))
    have hfn : (fun r : ℝ => g_cp (w' + r • basisVec4 1) 2 2 * g_cp (w' + r • basisVec4 1) 3 3 -
        g_cp (w' + r • basisVec4 1) 2 3 * g_cp (w' + r • basisVec4 1) 2 3) = Δ_r := by
      ext r; dsimp only [Δ_r]; ring
    have hdv : (c22 * g_cp (w' + (0 : ℝ) • basisVec4 1) 3 3 +
        g_cp (w' + (0 : ℝ) • basisVec4 1) 2 2 * c33) -
        (c23 * g_cp (w' + (0 : ℝ) • basisVec4 1) 2 3 +
         g_cp (w' + (0 : ℝ) • basisVec4 1) 2 3 * c23) =
        c22 * g33_0 + g22_0 * c33 := by
      simp only [zero_smul, add_zero, hg22, hg33, hg23]
      dsimp only [g22_0, g33_0, y]; ring
    rwa [hfn, hdv] at h1
  have hpd1_inv12 : pderiv4 1 (fun u => (g_cp u)⁻¹ 1 2) w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      (((hginv_sm 1 2).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    let N₂ : ℝ → ℝ := fun r =>
      g_cp (w' + r • basisVec4 1) 2 3 * g_cp (w' + r • basisVec4 1) 0 3 -
      g_cp (w' + r • basisVec4 1) 3 3 * g_cp (w' + r • basisVec4 1) 0 2
    have hN₂0 : N₂ 0 = 0 := by
      dsimp only [N₂]; simp only [zero_smul, add_zero, hg23, hg02]; ring
    have hhd_N₂ : HasDerivAt N₂ (0 : ℝ) (0 : ℝ) := by
      have h1 := ((hhd_g 2 3).fun_mul (hhd_g 0 3)).fun_sub ((hhd_g 3 3).fun_mul (hhd_g 0 2))
      have hdv : (c23 * g_cp (w' + (0 : ℝ) • basisVec4 1) 0 3 +
          g_cp (w' + (0 : ℝ) • basisVec4 1) 2 3 * pderiv4 1 (fun u => g_cp u 0 3) w') -
          (c33 * g_cp (w' + (0 : ℝ) • basisVec4 1) 0 2 +
           g_cp (w' + (0 : ℝ) • basisVec4 1) 3 3 * pderiv4 1 (fun u => g_cp u 0 2) w') = 0 := by
        simp only [zero_smul, add_zero, hg23, hg02, hg03, hg33, hdr_02]
        dsimp only [c23, y]; ring
      rwa [hdv] at h1
    have hhd_D : HasDerivAt (fun r : ℝ => Γ * Δ_r r) (Γ * (c22 * g33_0 + g22_0 * c33)) (0 : ℝ) :=
      hhd_Δ.const_mul Γ
    have hD0_ne : Γ * Δ_r 0 ≠ 0 := mul_ne_zero hΓ_pos.ne' hΔ0_ne
    have hq := hhd_N₂.div hhd_D hD0_ne
    have hq_dv : ((0 : ℝ) * (Γ * Δ_r 0) - N₂ 0 * (Γ * (c22 * g33_0 + g22_0 * c33))) /
        (Γ * Δ_r 0) ^ 2 = 0 := by rw [hN₂0]; ring
    rw [hq_dv] at hq
    have hev : (fun r : ℝ => (g_cp (w' + r • basisVec4 1))⁻¹ 1 2) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => N₂ r / (Γ * Δ_r r) := by
      filter_upwards [hline1] with r hrB
      have hΓ_r : a₀ ^ 2 * (1 + ((w' + r • basisVec4 1) 2) ^ 2) = Γ := by
        rw [add_smul_basisVec4_coord_cc]; simp [Γ, y]
      rw [(hrow_all _ hrB).2.2.2.2.2.2.2.2.1, hΓ_r]
      simp [boostedGncInvMat4, N₂, Δ_r]
    exact hq.congr_of_eventuallyEq hev
  have hpd1_inv13 : pderiv4 1 (fun u => (g_cp u)⁻¹ 1 3) w' = -σ_sign / Γ := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      (((hginv_sm 1 3).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    let N₃ : ℝ → ℝ := fun r =>
      -(g_cp (w' + r • basisVec4 1) 2 2 * g_cp (w' + r • basisVec4 1) 0 3 -
        g_cp (w' + r • basisVec4 1) 2 3 * g_cp (w' + r • basisVec4 1) 0 2)
    have hN₃0 : N₃ 0 = -g22_0 * Ω_rot * g33_0 := by
      dsimp only [N₃]; simp only [zero_smul, add_zero, hg22, hg03, hg23, hg02]
      dsimp only [g22_0, g33_0, y]; ring
    have hhd_N₃ : HasDerivAt N₃
        (-(c22 * Ω_rot * g33_0 + g22_0 * (Ω_rot * c33 + σ_sign * g33_0))) (0 : ℝ) := by
      have h1 := (((hhd_g 2 2).fun_mul (hhd_g 0 3)).fun_sub
        ((hhd_g 2 3).fun_mul (hhd_g 0 2))).neg
      have hdv : -((c22 * g_cp (w' + (0 : ℝ) • basisVec4 1) 0 3 +
          g_cp (w' + (0 : ℝ) • basisVec4 1) 2 2 * pderiv4 1 (fun u => g_cp u 0 3) w') -
          (c23 * g_cp (w' + (0 : ℝ) • basisVec4 1) 0 2 +
           g_cp (w' + (0 : ℝ) • basisVec4 1) 2 3 * pderiv4 1 (fun u => g_cp u 0 2) w')) =
          -(c22 * Ω_rot * g33_0 + g22_0 * (Ω_rot * c33 + σ_sign * g33_0)) := by
        simp only [zero_smul, add_zero, hg22, hg03, hg23, hg02, hdr_03]
        dsimp only [c22, c33, g22_0, g33_0, y]; ring
      rwa [hdv] at h1
    have hhd_D : HasDerivAt (fun r : ℝ => Γ * Δ_r r) (Γ * (c22 * g33_0 + g22_0 * c33)) (0 : ℝ) :=
      hhd_Δ.const_mul Γ
    have hD0_ne : Γ * Δ_r 0 ≠ 0 := mul_ne_zero hΓ_pos.ne' hΔ0_ne
    have hq := hhd_N₃.div hhd_D hD0_ne
    have hq_dv : (-(c22 * Ω_rot * g33_0 + g22_0 * (Ω_rot * c33 + σ_sign * g33_0)) *
          (Γ * Δ_r 0) - N₃ 0 * (Γ * (c22 * g33_0 + g22_0 * c33))) /
        (Γ * Δ_r 0) ^ 2 = -σ_sign / Γ := by
      rw [hN₃0, hΔ0]
      have hsq_ne : (Γ * (g22_0 * g33_0)) ^ 2 ≠ 0 := pow_ne_zero 2 hΓΔ_ne_0
      field_simp [hΓ_pos.ne', hg22_pos.ne', hg33_pos.ne', hΔ_ne_0, hΓΔ_ne_0, hsq_ne]; ring
    rw [hq_dv] at hq
    have hev : (fun r : ℝ => (g_cp (w' + r • basisVec4 1))⁻¹ 1 3) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => N₃ r / (Γ * Δ_r r) := by
      filter_upwards [hline1] with r hrB
      have hΓ_r : a₀ ^ 2 * (1 + ((w' + r • basisVec4 1) 2) ^ 2) = Γ := by
        rw [add_smul_basisVec4_coord_cc]; simp [Γ, y]
      rw [(hrow_all _ hrB).2.2.2.2.2.2.2.2.1, hΓ_r]
      simp [boostedGncInvMat4, N₃, Δ_r, neg_div]
    exact hq.congr_of_eventuallyEq hev
  have hF_sm := contDiffOn_papapetrouForm4 hOpenB hgcp_sm hT_B
  have hd_inv : ∀ b : Fin 4, DifferentiableAt ℝ (fun u => (g_cp u)⁻¹ 1 b) w' := fun b =>
    ((hginv_sm 1 b).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)
  have hd_F : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun u => papapetrouForm4 g_cp modelShellT4 u a b) w' := fun a b =>
    ((hF_sm a b).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)
  have hM10_w' : M_cp w' 1 0 = 0 := by
    rw [(hM1_formulas w' hw').1, hinv11_w', hinv12_w']; ring
  have hM13_w' : M_cp w' 1 3 = 0 := by
    rw [(hM1_formulas w' hw').2.1, hinv11_w', hinv12_w']; ring
  have hpd1_M10 : pderiv4 1 (fun u => M_cp u 1 0) w' = 0 := by
    have hev : (fun u => M_cp u 1 0) =ᶠ[𝓝 w'] fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 0 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 0 :=
      Filter.eventuallyEq_of_mem (hOpenB.mem_nhds hw') fun u hu => (hM1_formulas u hu).1
    have hc : pderiv4 1 (fun u => M_cp u 1 0) w' = pderiv4 1 (fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 0 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 0) w' := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hc]
    have h1 := (((hd_inv 1).fun_mul (hd_F 1 0)).hasFDerivAt.fun_add
      ((hd_inv 2).fun_mul (hd_F 2 0)).hasFDerivAt).fderiv
    change fderiv ℝ (fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 0 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 0) w' (basisVec4 1) = 0
    rw [h1, _root_.add_apply]
    change pderiv4 1 (fun u => (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 0) w' +
        pderiv4 1 (fun u => (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 0) w' = 0
    rw [pderiv4_mul (hd_inv 1) (hd_F 1 0) 1, pderiv4_mul (hd_inv 2) (hd_F 2 0) 1,
        hpd1_inv11, hinv11_w', hpd1_inv12, hinv12_w']
    ring
  have hpd1_M13 : pderiv4 1 (fun u => M_cp u 1 3) w' = 0 := by
    have hev : (fun u => M_cp u 1 3) =ᶠ[𝓝 w'] fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 3 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 3 :=
      Filter.eventuallyEq_of_mem (hOpenB.mem_nhds hw') fun u hu => (hM1_formulas u hu).2.1
    have hc : pderiv4 1 (fun u => M_cp u 1 3) w' = pderiv4 1 (fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 3 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 3) w' := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hc]
    have h1 := (((hd_inv 1).fun_mul (hd_F 1 3)).hasFDerivAt.fun_add
      ((hd_inv 2).fun_mul (hd_F 2 3)).hasFDerivAt).fderiv
    change fderiv ℝ (fun u =>
        (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 3 +
        (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 3) w' (basisVec4 1) = 0
    rw [h1, _root_.add_apply]
    change pderiv4 1 (fun u => (g_cp u)⁻¹ 1 1 * papapetrouForm4 g_cp modelShellT4 u 1 3) w' +
        pderiv4 1 (fun u => (g_cp u)⁻¹ 1 2 * papapetrouForm4 g_cp modelShellT4 u 2 3) w' = 0
    rw [pderiv4_mul (hd_inv 1) (hd_F 1 3) 1, pderiv4_mul (hd_inv 2) (hd_F 2 3) 1,
        hpd1_inv11, hinv11_w', hpd1_inv12, hinv12_w']
    ring
  have hd_quot : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2))
      (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) (0 : ℝ) := by
    have hyt : HasDerivAt (fun t : ℝ => y + t) (1 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))
    have hyt2 : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y) (0 : ℝ) := by
      have h1 := hyt.fun_mul hyt
      have hfn : (fun t : ℝ => (y + t) * (y + t)) = (fun t : ℝ => (y + t) ^ 2) := by ext t; ring
      have hdv : (1 : ℝ) * (y + 0) + (y + 0) * 1 = 2 * y := by ring
      rwa [hfn, hdv] at h1
    have hnum : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 2 * (1 - (y + t) ^ 2))
        (-8 * a₀ ^ 2 * y) (0 : ℝ) := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hyt2).const_mul (4 * a₀ ^ 2)
      have hdv : 4 * a₀ ^ 2 * ((0 : ℝ) - 2 * y) = -8 * a₀ ^ 2 * y := by ring
      rwa [hdv] at h1
    have hden : HasDerivAt (fun t : ℝ => 1 + (y + t) ^ 2) (2 * y) (0 : ℝ) := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hyt2
      rw [zero_add] at h1; exact h1
    have hq := hnum.div hden (by simpa using h1yp_pos.ne')
    have hdv : (-8 * a₀ ^ 2 * y * (1 + (y + 0) ^ 2) -
        4 * a₀ ^ 2 * (1 - (y + 0) ^ 2) * (2 * y)) / (1 + (y + 0) ^ 2) ^ 2 =
        -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rwa [hdv] at hq
  have hdy_03 : pderiv4 2 (fun u => g_cp u 0 3) w' =
      -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
    apply pderiv4_eq_of_hasDerivAt_line 2
      (((hgcp_sm 0 3).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun t : ℝ => g_cp (w' + t • basisVec4 2) 0 3) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Ω_rot * (4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2)) := by
      filter_upwards [hline2_0] with t ht₀
      have ht := hB₀_sub ht₀
      have ht1 : (w' + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw'1]
      have ht2 : (w' + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      have h1 := (modelNonpole_g_cp_horizon_and_derivs (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1).2.2.2.2.2.2.1
      dsimp only at h1; rwa [ht2] at h1
    have h1 := hd_quot.const_mul Ω_rot
    have hdv : Ω_rot * (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) =
        -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rw [hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hdy_00 : pderiv4 2 (fun u => g_cp u 0 0) w' =
      -Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
    apply pderiv4_eq_of_hasDerivAt_line 2
      (((hgcp_sm 0 0).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun t : ℝ => g_cp (w' + t • basisVec4 2) 0 0) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => Ω_rot ^ 2 * (4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2)) := by
      filter_upwards [hline2_0] with t ht₀
      have ht := hB₀_sub ht₀
      have ht1 : (w' + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw'1]
      have ht2 : (w' + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      have h1 := (modelNonpole_g_cp_horizon_and_derivs (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1).2.2.2.2.2.2.2.2.1
      dsimp only at h1; rwa [ht2] at h1
    have h1 := hd_quot.const_mul (Ω_rot ^ 2)
    have hdv : Ω_rot ^ 2 * (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) =
        -Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by ring
    rw [hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hM12_w' : M_cp w' 1 2 = 0 := by
    rw [(hM1_formulas w' hw').2.2, hinv11_w', hinv13_w', hdy_00, hdy_03]
    dsimp only [Γ, y]
    field_simp [hΓ_pos.ne', h1yp_ne]; ring
  have hcomm_comb : pderiv4 1 (pderiv4 2 (fun u => g_cp u 0 0)) w' -
      Ω_rot * pderiv4 1 (pderiv4 2 (fun u => g_cp u 0 3)) w' =
      σ_sign * (-Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) := by
    rw [pderiv4_comm_of_contDiffOn hOpenB (hgcp_sm 0 0) hw' 1 2,
        pderiv4_comm_of_contDiffOn hOpenB (hgcp_sm 0 3) hw' 1 2]
    have hd1_00 : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun u => g_cp u 0 0)) B :=
      contDiffOn_pderiv4_of_isOpen hOpenB (hgcp_sm 0 0) 1
    have hd1_03 : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun u => g_cp u 0 3)) B :=
      contDiffOn_pderiv4_of_isOpen hOpenB (hgcp_sm 0 3) 1
    let comb : Vec4 → ℝ := fun u =>
      pderiv4 1 (fun x => g_cp x 0 0) u - Ω_rot * pderiv4 1 (fun x => g_cp x 0 3) u
    have hd_comb : DifferentiableAt ℝ comb w' :=
      (((hd1_00.sub (contDiffOn_const.mul hd1_03)).contDiffAt
        (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hcomb_pd : pderiv4 2 comb w' =
        pderiv4 2 (pderiv4 1 (fun u => g_cp u 0 0)) w' -
        Ω_rot * pderiv4 2 (pderiv4 1 (fun u => g_cp u 0 3)) w' := by
      have hd00_at : DifferentiableAt ℝ (pderiv4 1 (fun u => g_cp u 0 0)) w' :=
        (hd1_00.contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)
      have hd03_at : DifferentiableAt ℝ (pderiv4 1 (fun u => g_cp u 0 3)) w' :=
        (hd1_03.contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)
      dsimp only [comb]
      rw [pderiv4_sub hd00_at ((differentiableAt_const Ω_rot).fun_mul hd03_at) 2,
          pderiv4_mul (differentiableAt_const Ω_rot) hd03_at 2]
      have hc0 : pderiv4 2 (fun _ : Vec4 => Ω_rot) w' = 0 := by
        unfold pderiv4; rw [fderiv_const_apply, _root_.zero_apply]
      rw [hc0]; ring
    rw [← hcomb_pd]
    apply pderiv4_eq_of_hasDerivAt_line 2 hd_comb
    have hev : (fun t : ℝ => comb (w' + t • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (Ω_rot * σ_sign) *
          (4 * a₀ ^ 2 * (1 - (y + t) ^ 2) / (1 + (y + t) ^ 2)) := by
      filter_upwards [hline2_0] with t ht₀
      have ht := hB₀_sub ht₀
      have ht1 : (w' + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw'1]
      have ht2 : (w' + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      have hh := modelNonpole_g_cp_horizon_and_derivs (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit ht ht1
      have hr03 := hh.2.2.2.2.2.2.2.2.2.2.1
      have hr00 := hh.2.2.2.2.2.2.2.2.2.2.2
      dsimp only [comb]
      rw [hr00, hr03, ht2]; ring
    have h1 := hd_quot.const_mul (Ω_rot * σ_sign)
    have hdv : (Ω_rot * σ_sign) * (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) =
        σ_sign * (-Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) := by ring
    rw [hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hpd1_M12 : pderiv4 1 (fun u => M_cp u 1 2) w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      (((hpap_cp.1 1 2).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun r : ℝ => M_cp (w' + r • basisVec4 1) 1 2) =ᶠ[𝓝 (0 : ℝ)] fun r : ℝ =>
        (g_cp (w' + r • basisVec4 1))⁻¹ 1 1 *
          papapetrouForm4 g_cp modelShellT4 (w' + r • basisVec4 1) 1 2 -
        Γ⁻¹ * pderiv4 2 (fun x => g_cp x 0 0) (w' + r • basisVec4 1) -
        (g_cp (w' + r • basisVec4 1))⁻¹ 1 3 *
          pderiv4 2 (fun x => g_cp x 0 3) (w' + r • basisVec4 1) := by
      filter_upwards [hline1] with r hrB
      have hΓ_r : a₀ ^ 2 * (1 + ((w' + r • basisVec4 1) 2) ^ 2) = Γ := by
        rw [add_smul_basisVec4_coord_cc]; simp [Γ, y]
      rw [(hM1_formulas _ hrB).2.2, hΓ_r]
    have hd_dy00 : HasDerivAt (fun r : ℝ => pderiv4 2 (fun x => g_cp x 0 0) (w' + r • basisVec4 1))
        (pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 0)) w') (0 : ℝ) :=
      hasDerivAt_line_pderiv4 (((contDiffOn_pderiv4_of_isOpen hOpenB (hgcp_sm 0 0) 2).contDiffAt
        (hOpenB.mem_nhds hw')).differentiableAt (by simp)) 1
    have hd_dy03 : HasDerivAt (fun r : ℝ => pderiv4 2 (fun x => g_cp x 0 3) (w' + r • basisVec4 1))
        (pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 3)) w') (0 : ℝ) :=
      hasDerivAt_line_pderiv4 (((contDiffOn_pderiv4_of_isOpen hOpenB (hgcp_sm 0 3) 2).contDiffAt
        (hOpenB.mem_nhds hw')).differentiableAt (by simp)) 1
    have hd_i11 := hasDerivAt_line_pderiv4 (hd_inv 1) 1
    have hd_i13 := hasDerivAt_line_pderiv4 (hd_inv 3) 1
    have hd_f12 := hasDerivAt_line_pderiv4 (hd_F 1 2) 1
    rw [hpd1_inv11] at hd_i11
    rw [hpd1_inv13] at hd_i13
    have hcomb_hd := ((hd_i11.fun_mul hd_f12).fun_sub (hd_dy00.const_mul Γ⁻¹)).fun_sub
      (hd_i13.fun_mul hd_dy03)
    have hdv : ((0 : ℝ) * papapetrouForm4 g_cp modelShellT4 (w' + (0 : ℝ) • basisVec4 1) 1 2 +
        (g_cp (w' + (0 : ℝ) • basisVec4 1))⁻¹ 1 1 *
          pderiv4 1 (fun u => papapetrouForm4 g_cp modelShellT4 u 1 2) w') -
        Γ⁻¹ * pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 0)) w' -
        ((-σ_sign / Γ) * pderiv4 2 (fun x => g_cp x 0 3) (w' + (0 : ℝ) • basisVec4 1) +
         (g_cp (w' + (0 : ℝ) • basisVec4 1))⁻¹ 1 3 *
           pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 3)) w') = 0 := by
      simp only [zero_smul, add_zero, hinv11_w', hinv13_w', hdy_03]
      have hlin : pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 0)) w' =
          Ω_rot * pderiv4 1 (pderiv4 2 (fun x => g_cp x 0 3)) w' +
          σ_sign * (-Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) := by
        linarith only [hcomm_comb]
      rw [hlin]
      field_simp [hΓ_pos.ne', h1yp_ne]; ring
    rw [hdv] at hcomb_hd
    exact hcomb_hd.congr_of_eventuallyEq hev
  have hu1_formula : ∀ u ∈ B₀,
      u_cp u 1 = (2 * μ_cp u)⁻¹ * ∑ k : Fin 4, M_cp u 1 k * M_cp u k 0 := by
    intro u _
    have he0 : (modelShellT4 u) 0 = 1 ∧ (modelShellT4 u) 1 = 0 ∧
        (modelShellT4 u) 2 = 0 ∧ (modelShellT4 u) 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
    unfold u_cp papapetrouProjVec4 papapetrouProjPlus4 rainichProjPlus4
      papapetrouStress4 maxwellStressOp4
    change matAct4 ((2 * μ_cp u)⁻¹ • (μ_cp u • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      (M_cp u * M_cp u - ((1 / 4 : ℝ) * Matrix.trace (M_cp u * M_cp u)) • 1)))
      (modelShellT4 u) 1 = _
    simp only [matAct4_apply, Fin.sum_univ_four, he0.1, he0.2.1, he0.2.2.1, he0.2.2.2,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, smul_eq_mul]
    norm_num
  have hu1_w' : u_cp w' 1 = 0 := by
    rw [hu1_formula w' hw'₀]
    simp only [Fin.sum_univ_four, hM10_w', hM12_w', hM13_w']; ring
  have hpd1_u1 : pderiv4 1 (fun u => u_cp u 1) w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hucp_sm).contDiffAt
        (hOpenB₀.mem_nhds hw'₀)).differentiableAt (by simp))
    have hline1_0 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), w' + r • basisVec4 1 ∈ B₀ := by
      have hc : ContinuousAt (fun r : ℝ => w' + r • basisVec4 1) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w' + (0 : ℝ) • basisVec4 1 ∈ B₀ := by simpa using hw'₀
      exact hc.eventually (hOpenB₀.mem_nhds h0)
    have hev : (fun r : ℝ => u_cp (w' + r • basisVec4 1) 1) =ᶠ[𝓝 (0 : ℝ)]
        fun r : ℝ => (2 * μ_cp (w' + r • basisVec4 1))⁻¹ *
          ∑ k : Fin 4, M_cp (w' + r • basisVec4 1) 1 k * M_cp (w' + r • basisVec4 1) k 0 :=
      hline1_0.mono fun r hr => hu1_formula _ hr
    have hd_μinv : HasDerivAt (fun r : ℝ => (2 * μ_cp (w' + r • basisVec4 1))⁻¹)
        (pderiv4 1 (fun u => (2 * μ_cp u)⁻¹) w') (0 : ℝ) :=
      hasDerivAt_line_pderiv4 (((((contDiffOn_const (c := (2 : ℝ))).mul hμcp_sm).inv
        (fun u hu => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (htr_cp_pos u hu)).ne')).contDiffAt
        (hOpenB₀.mem_nhds hw'₀)).differentiableAt (by simp)) 1
    have hd_M : ∀ a b : Fin 4,
        HasDerivAt (fun r : ℝ => M_cp (w' + r • basisVec4 1) a b)
          (pderiv4 1 (fun u => M_cp u a b) w') (0 : ℝ) := fun a b =>
      hasDerivAt_line_pderiv4
        (((hpap_cp.1 a b).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp)) 1
    have hd_sum : HasDerivAt
        (fun r : ℝ => ∑ k : Fin 4, M_cp (w' + r • basisVec4 1) 1 k *
          M_cp (w' + r • basisVec4 1) k 0) (0 : ℝ) (0 : ℝ) := by
      have h1 := (((hd_M 1 0).fun_mul (hd_M 0 0)).fun_add
        ((hd_M 1 1).fun_mul (hd_M 1 0))).fun_add
        (((hd_M 1 2).fun_mul (hd_M 2 0)).fun_add ((hd_M 1 3).fun_mul (hd_M 3 0)))
      have hfn : (fun r : ℝ =>
          (M_cp (w' + r • basisVec4 1) 1 0 * M_cp (w' + r • basisVec4 1) 0 0 +
           M_cp (w' + r • basisVec4 1) 1 1 * M_cp (w' + r • basisVec4 1) 1 0) +
          (M_cp (w' + r • basisVec4 1) 1 2 * M_cp (w' + r • basisVec4 1) 2 0 +
           M_cp (w' + r • basisVec4 1) 1 3 * M_cp (w' + r • basisVec4 1) 3 0)) =
          fun r : ℝ => ∑ k : Fin 4, M_cp (w' + r • basisVec4 1) 1 k *
            M_cp (w' + r • basisVec4 1) k 0 := by
        ext r; simp only [Fin.sum_univ_four]; ring
      have hdv : ((pderiv4 1 (fun u => M_cp u 1 0) w' * M_cp (w' + (0 : ℝ) • basisVec4 1) 0 0 +
            M_cp (w' + (0 : ℝ) • basisVec4 1) 1 0 * pderiv4 1 (fun u => M_cp u 0 0) w') +
           (pderiv4 1 (fun u => M_cp u 1 1) w' * M_cp (w' + (0 : ℝ) • basisVec4 1) 1 0 +
            M_cp (w' + (0 : ℝ) • basisVec4 1) 1 1 * pderiv4 1 (fun u => M_cp u 1 0) w')) +
          ((pderiv4 1 (fun u => M_cp u 1 2) w' * M_cp (w' + (0 : ℝ) • basisVec4 1) 2 0 +
            M_cp (w' + (0 : ℝ) • basisVec4 1) 1 2 * pderiv4 1 (fun u => M_cp u 2 0) w') +
           (pderiv4 1 (fun u => M_cp u 1 3) w' * M_cp (w' + (0 : ℝ) • basisVec4 1) 3 0 +
            M_cp (w' + (0 : ℝ) • basisVec4 1) 1 3 * pderiv4 1 (fun u => M_cp u 3 0) w')) = 0 := by
        simp only [zero_smul, add_zero, hM10_w', hM12_w', hM13_w', hpd1_M10, hpd1_M12, hpd1_M13]
        ring
      rwa [hfn, hdv] at h1
    have hprod := hd_μinv.fun_mul hd_sum
    have hsum0 : ∑ k : Fin 4, M_cp (w' + (0 : ℝ) • basisVec4 1) 1 k *
        M_cp (w' + (0 : ℝ) • basisVec4 1) k 0 = 0 := by
      simp only [zero_smul, add_zero, Fin.sum_univ_four, hM10_w', hM12_w', hM13_w']; ring
    have hdv : pderiv4 1 (fun u => (2 * μ_cp u)⁻¹) w' *
        (∑ k : Fin 4, M_cp (w' + (0 : ℝ) • basisVec4 1) 1 k *
          M_cp (w' + (0 : ℝ) • basisVec4 1) k 0) +
        (2 * μ_cp (w' + (0 : ℝ) • basisVec4 1))⁻¹ * 0 = 0 := by
      rw [hsum0]; ring
    rw [hdv] at hprod
    exact hprod.congr_of_eventuallyEq hev
  let f01 := -(Ω_rot ^ 2 * c33 + 2 * Ω_rot * σ_sign * g33_0)
  let f02 := Ω_rot ^ 2 * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
  let f12 := Ω_rot * c23 - 2 * a₀ ^ 2 * y
  let f13 := Ω_rot * c33 + σ_sign * g33_0
  let f23 := -Ω_rot * 16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
  have hdr_01 : pderiv4 1 (fun u => g_cp u 0 1) w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      (((hgcp_sm 0 1).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun r : ℝ => g_cp (w' + r • basisVec4 1) 0 1) =ᶠ[𝓝 (0 : ℝ)] fun _ => Γ := by
      filter_upwards [hline1] with r hrB
      have h1 := (hrow_all _ hrB).1
      have h2 : (w' + r • basisVec4 1) 2 = y := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      rw [h2] at h1; exact h1
    exact (hasDerivAt_const (0 : ℝ) Γ).congr_of_eventuallyEq hev
  have hdy_01 : pderiv4 2 (fun u => g_cp u 0 1) w' = 2 * a₀ ^ 2 * y := by
    apply pderiv4_eq_of_hasDerivAt_line 2
      (((hgcp_sm 0 1).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun t : ℝ => g_cp (w' + t • basisVec4 2) 0 1) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => a₀ ^ 2 * (1 + (y + t) ^ 2) := by
      filter_upwards [hline2_0] with t ht₀
      have h1 := (hrow_all _ (hB₀_sub ht₀)).1
      have h2 : (w' + t • basisVec4 2) 2 = y + t := by rw [add_smul_basisVec4_coord_cc]; simp [y]
      rw [h2] at h1; exact h1
    have hyt : HasDerivAt (fun t : ℝ => y + t) (1 : ℝ) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_add (hasDerivAt_id (0 : ℝ))
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hyt.fun_mul hyt)).const_mul (a₀ ^ 2)
    have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + (y + t) * (y + t))) =
        (fun t : ℝ => a₀ ^ 2 * (1 + (y + t) ^ 2)) := by ext t; ring
    have hdv : a₀ ^ 2 * ((0 : ℝ) + ((1 : ℝ) * (y + 0) + (y + 0) * 1)) = 2 * a₀ ^ 2 * y := by ring
    rw [hfn, hdv] at h1
    exact h1.congr_of_eventuallyEq hev
  have hdy_02 : pderiv4 2 (fun u => g_cp u 0 2) w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 2
      (((hgcp_sm 0 2).contDiffAt (hOpenB.mem_nhds hw')).differentiableAt (by simp))
    have hev : (fun t : ℝ => g_cp (w' + t • basisVec4 2) 0 2) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hline2_0] with t ht₀
      have ht1 : (w' + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw'1]
      exact (modelNonpole_g_cp_horizon_and_derivs (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half ha₀
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit (hB₀_sub ht₀) ht1).2.2.2.2.1
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hdr_00' : pderiv4 1 (fun u => g_cp u 0 0) w' =
      Ω_rot ^ 2 * c33 + 2 * Ω_rot * σ_sign * g33_0 := by
    rw [hdr_00, hdr_03]; dsimp only [c33, g33_0, y]; ring
  have hF_w' : papapetrouForm4 g_cp modelShellT4 w' =
      !![(0 : ℝ), f01, f02, 0;
         -f01, 0, f12, f13;
         -f02, -f12, 0, f23;
         0, -f13, -f23, 0] := by
    ext i j
    rw [papapetrouForm4_modelShellT4]
    revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.empty_val',
         (hpd03_zero w' hw' 0 0).1, (hpd03_zero w' hw' 0 1).1,
         (hpd03_zero w' hw' 0 2).1, (hpd03_zero w' hw' 0 3).1,
         (hpd03_zero w' hw' 0 0).2, (hpd03_zero w' hw' 0 1).2,
         (hpd03_zero w' hw' 0 2).2, (hpd03_zero w' hw' 0 3).2,
         hdr_00', hdr_01, hdr_02, hdr_03, hdy_00, hdy_01, hdy_02, hdy_03];
       norm_num;
       try dsimp only [f01, f02, f12, f13, f23, c23, c33, g33_0, y];
       try ring)
  have hM_mat_w' : M_cp w' =
      !![-Γ⁻¹ * f01, 0, Γ⁻¹ * f12, Γ⁻¹ * f13;
         0, Γ⁻¹ * (f01 + Ω_rot * f13), Γ⁻¹ * (f02 + Ω_rot * f23), 0;
         -g22_0⁻¹ * f02, -g22_0⁻¹ * f12, 0, g22_0⁻¹ * f23;
         Ω_rot * Γ⁻¹ * f01, -g33_0⁻¹ * f13, -(Ω_rot * Γ⁻¹ * f12 + g33_0⁻¹ * f23), -Ω_rot * Γ⁻¹ * f13] := by
    change (g_cp w')⁻¹ * papapetrouForm4 g_cp modelShellT4 w' = _
    rw [hGinv_w', hF_w']
    ext i j; revert i j
    refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
      (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val'];
       norm_num; try ring)
  have hf02_rel : f02 + Ω_rot * f23 = 0 := by dsimp only [f02, f23]; ring
  have hf01_rel : f01 + Ω_rot * f13 = -Ω_rot * σ_sign * g33_0 := by dsimp only [f01, f13]; ring
  have htrM2_w' : Matrix.trace (M_cp w' * M_cp w') =
      32 * Ω_rot ^ 2 * ((1 - y ^ 2) ^ 2 - 4 * y ^ 2) / (1 + y ^ 2) ^ 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four,
      hM_mat_w', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', hf02_rel, hf01_rel]
    norm_num
    dsimp only [f01, f02, f12, f13, f23, Γ, g22_0, g33_0, y]
    rcases hσ_sign with rfl | rfl <;>
      (field_simp [h1y_ne, h1yp_ne, ha0_ne]; ring)
  have he0_coord : (basisVec4 0) 0 = 1 ∧ (basisVec4 0) 1 = 0 ∧
      (basisVec4 0) 2 = 0 ∧ (basisVec4 0) 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hu2_w' : u_cp w' 2 = 0 := by
    unfold u_cp papapetrouProjVec4 papapetrouProjPlus4 rainichProjPlus4
      papapetrouStress4 maxwellStressOp4
    change matAct4 ((2 * μ_cp w')⁻¹ • (μ_cp w' • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      (M_cp w' * M_cp w' - ((1 / 4 : ℝ) * Matrix.trace (M_cp w' * M_cp w')) • 1)))
      (basisVec4 0) 2 = 0
    simp only [matAct4_apply, Fin.sum_univ_four, he0_coord.1, he0_coord.2.1,
      he0_coord.2.2.1, he0_coord.2.2.2, mul_one, mul_zero, add_zero,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, hM_mat_w', Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      smul_eq_mul, Fin.reduceEq, ite_false]
    (conv_lhs => norm_num)
    dsimp only [f02, f23]; ring
  have hu3_rel : u_cp w' 3 = -Ω_rot * u_cp w' 0 := by
    have hcomb0 : (2 * μ_cp w') * (Ω_rot * u_cp w' 0 + u_cp w' 3) = 0 := by
      unfold u_cp papapetrouProjVec4 papapetrouProjPlus4 rainichProjPlus4
        papapetrouStress4 maxwellStressOp4
      change (2 * μ_cp w') * (Ω_rot * matAct4 ((2 * μ_cp w')⁻¹ •
          (μ_cp w' • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            (M_cp w' * M_cp w' - ((1 / 4 : ℝ) * Matrix.trace (M_cp w' * M_cp w')) • 1)))
          (basisVec4 0) 0 +
        matAct4 ((2 * μ_cp w')⁻¹ •
          (μ_cp w' • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            (M_cp w' * M_cp w' - ((1 / 4 : ℝ) * Matrix.trace (M_cp w' * M_cp w')) • 1)))
          (basisVec4 0) 3) = 0
      rw [htrM2_w', hμ_w']
      simp only [matAct4_apply, Fin.sum_univ_four, he0_coord.1, he0_coord.2.1,
        he0_coord.2.2.1, he0_coord.2.2.2, mul_one, mul_zero, add_zero,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mul_apply, hM_mat_w', Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        smul_eq_mul, Fin.reduceEq, ite_true, ite_false]
      (conv_lhs => norm_num)
      dsimp only [f01, f02, f12, f13, f23, Γ, g22_0, g33_0, y]
      have h1yp2_ne : (1 + (w' 2) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1yp_ne
      have h1yp4_ne : (1 + (w' 2) ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 h1yp_ne
      field_simp [h1y_ne, h1yp_ne, h1yp2_ne, h1yp4_ne, ha0_ne, hΩ_ne]; ring
    have h2μ_ne : 2 * μ_cp w' ≠ 0 := mul_ne_zero two_ne_zero hμ_pos_w'.ne'
    have h0 := (mul_eq_zero.mp hcomb0).resolve_left h2μ_ne
    linarith only [h0]
  have hQ_w' : Q_cp w' = 0 := by
    change ∑ a : Fin 4, ∑ b : Fin 4, g_cp w' a b * u_cp w' a * u_cp w' b = 0
    simp only [Fin.sum_univ_four, hu1_w', hu2_w', mul_zero, zero_mul, add_zero]
    simp only [hu3_rel, hg00, hg03, hg30, hg33]
    ring
  have hpd1_Q : pderiv4 1 Q_cp w' = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 1
      ((hQcp_sm.contDiffAt (hOpenB₀.mem_nhds hw'₀)).differentiableAt (by simp))
    have hd_uc : ∀ a : Fin 4,
        HasDerivAt (fun r : ℝ => u_cp (w' + r • basisVec4 1) a)
          (pderiv4 1 (fun u => u_cp u a) w') (0 : ℝ) := fun a =>
      hasDerivAt_line_pderiv4
        ((((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn hucp_sm).contDiffAt
          (hOpenB₀.mem_nhds hw'₀)).differentiableAt (by simp)) 1
    have hd_term : ∀ a b : Fin 4,
        HasDerivAt (fun r : ℝ => g_cp (w' + r • basisVec4 1) a b *
            u_cp (w' + r • basisVec4 1) a * u_cp (w' + r • basisVec4 1) b)
          ((pderiv4 1 (fun u => g_cp u a b) w' * u_cp w' a +
            g_cp w' a b * pderiv4 1 (fun u => u_cp u a) w') * u_cp w' b +
           (g_cp w' a b * u_cp w' a) * pderiv4 1 (fun u => u_cp u b) w') (0 : ℝ) := by
      intro a b
      have h1 := ((hhd_g a b).fun_mul (hd_uc a)).fun_mul (hd_uc b)
      simpa only [zero_smul, add_zero] using h1
    have hd_all := HasDerivAt.sum (u := Finset.univ) fun a _ =>
      HasDerivAt.sum (u := Finset.univ) fun b _ => hd_term a b
    have hfn : (fun r : ℝ => ∑ a : Fin 4, ∑ b : Fin 4,
        g_cp (w' + r • basisVec4 1) a b *
          u_cp (w' + r • basisVec4 1) a * u_cp (w' + r • basisVec4 1) b) =
        fun r : ℝ => Q_cp (w' + r • basisVec4 1) := rfl
    have hdv : (∑ a : Fin 4, ∑ b : Fin 4,
        ((pderiv4 1 (fun u => g_cp u a b) w' * u_cp w' a +
          g_cp w' a b * pderiv4 1 (fun u => u_cp u a) w') * u_cp w' b +
         (g_cp w' a b * u_cp w' a) * pderiv4 1 (fun u => u_cp u b) w')) = 0 := by
      have hp30 : pderiv4 1 (fun u => g_cp u 3 0) w' = pderiv4 1 (fun u => g_cp u 0 3) w' := by
        have hev : (fun u => g_cp u 3 0) =ᶠ[𝓝 w'] (fun u => g_cp u 0 3) :=
          Filter.eventuallyEq_of_mem (hOpenB.mem_nhds hw')
            fun u hu => (hinv_props.2.1 u hu).1.apply 0 3
        unfold pderiv4; rw [hev.fderiv_eq]
      simp only [Fin.sum_univ_four, hu1_w', hu2_w', hpd1_u1,
        mul_zero, zero_mul, add_zero, zero_add]
      simp only [hu3_rel, hg00, hg02, hg20, hg03, hg30,
        hg32, hg23, hg33, hp30, hdr_00]
      ring
    have hfn' : (∑ i : Fin 4, ∑ j : Fin 4, fun r : ℝ =>
        g_cp (w' + r • basisVec4 1) i j *
          u_cp (w' + r • basisVec4 1) i * u_cp (w' + r • basisVec4 1) j) =
        fun r : ℝ => Q_cp (w' + r • basisVec4 1) := by
      rw [← hfn]; ext r; simp only [Finset.sum_apply]
    rwa [hfn', hdv] at hd_all
  exact ⟨hQ_w', hu1_w', hu2_w', hpd1_u1, hpd1_Q⟩

/-- Non-pole horizon (`w 1 = 0`) vanishing jets of `Q_cp = Q_W ∘ modelNonpoleChart4` (to order `O(r²)`)
and `Ψ_cp = (fderiv ℝ Q_W · (u_W ·)) ∘ modelNonpoleChart4` (to order `O(r³)`) on
`modelNonpoleBox4 r_0`. -/
private lemma modelNonpole_horizon_Q_and_Psi_jets
    {g_W A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ r_0 C_collar σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hr₀_pos : 0 < r_0) (hr₀_le : r_0 ≤ r₂ / 2)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    (htr_pos : ∀ z ∈ modelShellCollar4 r_0,
      Ω_rot ^ 4 ≤ (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z)) :
    let χ := modelNonpoleChart4
    let Q_W := papapetrouNormScalar4 g_W modelShellT4
    let u_W := papapetrouProjVec4 g_W modelShellT4
    let Ψ_u : Vec4 → ℝ := fun z => fderiv ℝ Q_W z (u_W z)
    ∀ w ∈ modelNonpoleBox4 r_0, w 1 = 0 →
      Q_W (χ w) = 0 ∧
      (∀ μ : Fin 4, pderiv4 μ Q_W (χ w) = 0) ∧
      Ψ_u (χ w) = 0 ∧
      pderiv4 1 (fun u => Ψ_u (χ u)) w = 0 ∧
      pderiv4 1 (pderiv4 1 (fun u => Ψ_u (χ u))) w = 0 := by
  intro χ Q_W u_W Ψ_u
  let U₂ := modelShellCollar4 r₂
  let U₀ := modelShellCollar4 r_0
  let B := modelNonpoleBox4 r₂
  let B₀ := modelNonpoleBox4 r_0
  obtain ⟨g_cp, hg_cp⟩ : ∃ g_cp : Sym2Field4, g_cp = pullbackSym2_4 modelNonpoleChart4 g_W :=
    ⟨_, rfl⟩
  let TM_cp := papapetrouStress4 g_cp modelShellT4
  let μ_cp := papapetrouMu4 g_cp modelShellT4
  let u_cp := papapetrouProjVec4 g_cp modelShellT4
  let Q_cp := papapetrouNormScalar4 g_cp modelShellT4
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hr₀_half : r_0 ≤ 1 / 2 := le_trans hr₀_le_r2 hr₂_half
  have hU₀_sub : U₀ ⊆ U₂ := modelShellCollar4_mono hr₀_le_r2
  have hB₀_sub : B₀ ⊆ B := fun u hu => ⟨⟨by linarith [hu.1.1, hr₀_le_r2], by linarith [hu.1.2, hr₀_le_r2]⟩, hu.2⟩
  have hOpenU₂ := isOpen_modelShellCollar4 r₂
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  have hOpenB := isOpen_modelNonpoleBox4 r₂
  have hOpenB₀ := isOpen_modelNonpoleBox4 r_0
  have hnp₀ := modelNonpoleChart4_properties hr₀_pos hr₀_half
  have hnp := modelNonpoleChart4_properties hr₂_pos hr₂_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₂_pos hr₂_half ha₀
  have hgW_det : ∀ x ∈ U₂, (g_W x).det ≠ 0 :=
    fun x hx => (hVacW.lorentzian x hx).det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 U₂ := contDiffOn_const
  have hΩ4_pos : 0 < Ω_rot ^ 4 := by
    have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
    positivity
  have hpap_W := contDiffOn_papapetrou_fields hOpenU₂ hVacW.smooth hgW_det hT_sm
  rcases hpap_W.2.2 hU₀_sub (fun z hz => lt_of_lt_of_le hΩ4_pos (htr_pos z hz)) with
    ⟨_, _, _, hQW_sm⟩
  have hinv_props := modelNonpole_g_cp_invariance (g_cp := g_cp) (hg_cp := hg_cp) hr₂_pos hr₂_half
    hVacW hflowT_g hflowZ_g
  have hgcp_sm := hinv_props.1
  have hgcp_det : ∀ u ∈ B, (g_cp u).det ≠ 0 := fun u hu => (hinv_props.2.1 u hu).2
  have hT_B : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 B := contDiffOn_const
  have hχ_T : ∀ u ∈ B, fderiv ℝ χ u (modelShellT4 u) = modelShellT4 (χ u) := by
    intro u hu
    have hχd : DifferentiableAt ℝ χ u :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)
    ext μ
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
    have hc : HasFDerivAt (fun x => pr (χ x)) (pr.comp (fderiv ℝ χ u)) u :=
      pr.hasFDerivAt.comp u hχd.hasFDerivAt
    change pr (fderiv ℝ χ u (basisVec4 0)) = (modelShellT4 (χ u)) μ
    rw [← (hcols.2 u hu).1 μ]
    change pr (fderiv ℝ χ u (basisVec4 0)) = fderiv ℝ (fun x => pr (χ x)) u (basisVec4 0)
    rw [hc.fderiv]; rfl
  have hpap_inv := papapetrou_pullback_invariance hOpenB hOpenU₂ hnp.1 hnp.2.1
    (fun u hu => (hnp.2.2 u hu).2.2) hVacW.smooth hgW_det hT_sm hχ_T
  rw [← hg_cp] at hpap_inv
  have htr_cp_pos : ∀ u ∈ B₀, 0 < (1 / 4 : ℝ) * Matrix.trace (TM_cp u * TM_cp u) := by
    intro u hu
    have hμ_eq := (hpap_inv u (hB₀_sub hu)).2.2.1
    have hpos_W : 0 < (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 (χ u) *
         papapetrouStress4 g_W modelShellT4 (χ u)) :=
      lt_of_lt_of_le hΩ4_pos (htr_pos (χ u) (hnp₀.2.1 hu))
    have hμ_pos : 0 < μ_cp u := by
      change 0 < papapetrouMu4 g_cp modelShellT4 u
      rw [hμ_eq]
      exact Real.sqrt_pos.mpr hpos_W
    exact Real.sqrt_pos.mp hμ_pos
  have hpap_cp := contDiffOn_papapetrou_fields hOpenB hgcp_sm hgcp_det hT_B
  rcases hpap_cp.2.2 hB₀_sub htr_cp_pos with ⟨_, _, hucp_sm, hQcp_sm⟩
  -- Step A: Apply `modelNonpole_horizon_Q_u_eval` at every horizon point `w' ∈ B₀` (`w' 1 = 0`)
  have hhor_Q_u : ∀ w' ∈ B₀, w' 1 = 0 →
      Q_cp w' = 0 ∧ u_cp w' 1 = 0 ∧ u_cp w' 2 = 0 ∧
      pderiv4 1 (fun u => u_cp u 1) w' = 0 ∧ pderiv4 1 Q_cp w' = 0 :=
    fun w' hw'₀ hw'1 =>
      modelNonpole_horizon_Q_u_eval hg_cp hr₂_pos hr₂_half ha₀ hΩ_ne hr₀_le hσ_sign
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit htr_cp_pos hw'₀ hw'1
  -- Step B: Deduce `pderiv4 a Q_cp = 0` (`a = 0, 3` on all `B₀`; `a = 1, 2` at `w 1 = 0`),
  -- `pderiv4 1 (pderiv4 2 Q_cp) w = 0`, `fderiv ℝ Q_W (χ w) = 0`, and 2nd-order vanishing of `Ψ_u ∘ χ`!
  rcases exists_pos_rainich_subcollar hr₂_pos hr₂_half ha₀ hΩ_ne hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit with ⟨hflT_W, hflZ_QW, _⟩
  have hQcp_eq : ∀ u ∈ B₀, Q_cp u = Q_W (χ u) :=
    fun u hu => (hpap_inv u (hB₀_sub hu)).2.2.2.2.2
  have hshift0_eq : ∀ t : ℝ, ∀ u : Vec4,
      χ (u + t • basisVec4 0) = modelShellFlowT4 t (χ u) := by
    intro t u; ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      simp [χ, modelNonpoleChart4, modelShellFlowT4, mkShell4, sphereChart2, basisVec4, add_comm]
  have hshift3_eq : ∀ t : ℝ, ∀ u : Vec4,
      χ (u + t • basisVec4 3) = modelShellFlowZ4 t (χ u) := by
    intro t u
    have hrot : sphereChart2 (u 2) (u 3 + t) = rotZ3 t (sphereChart2 (u 2) (u 3)) := by
      ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
        (dsimp only [rotZ3, sphereChart2];
         simp only [mkVec3_coord_cc, Real.cos_add, Real.sin_add]; try ring)
    have h0 : (u + t • basisVec4 3) 0 = u 0 := by rw [add_smul_basisVec4_coord_cc]; simp
    have h1 : (u + t • basisVec4 3) 1 = u 1 := by rw [add_smul_basisVec4_coord_cc]; simp
    have h2 : (u + t • basisVec4 3) 2 = u 2 := by rw [add_smul_basisVec4_coord_cc]; simp
    have h3 : (u + t • basisVec4 3) 3 = u 3 + t := by rw [add_smul_basisVec4_coord_cc]; simp
    have hrot_smul : ∀ (c : ℝ) (v : Vec3), rotZ3 t (c • v) = c • rotZ3 t v := by
      intro c v; ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
        (dsimp only [rotZ3];
         simp only [mkVec3_coord_cc, PiLp.smul_apply, smul_eq_mul]; try ring)
    dsimp only [χ]
    unfold modelNonpoleChart4 modelShellFlowZ4
    have hm0 : (mkShell4 (u 0) ((2 + u 1) • sphereChart2 (u 2) (u 3))) 0 = u 0 := rfl
    rw [h0, h1, h2, h3, hrot, hm0, spatialVec3_mkShell4, hrot_smul]
  have hQcp_pd03 : ∀ u ∈ B₀, pderiv4 0 Q_cp u = 0 ∧ pderiv4 3 Q_cp u = 0 := by
    intro u hu
    have hdQ : DifferentiableAt ℝ Q_cp u :=
      (hQcp_sm.contDiffAt (hOpenB₀.mem_nhds hu)).differentiableAt (by simp)
    refine ⟨?_, ?_⟩
    · apply pderiv4_eq_of_hasDerivAt_line 0 hdQ
      have hev : (fun t : ℝ => Q_cp (u + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => Q_cp u := by
        refine Eventually.of_forall fun t => ?_
        dsimp only
        have hmem : u + t • basisVec4 0 ∈ B₀ := by
          refine ⟨?_, ?_⟩ <;> (rw [add_smul_basisVec4_coord_cc]; simp [hu.1, hu.2])
        rw [hQcp_eq _ hmem, hshift0_eq]
        dsimp only [Q_W]
        rw [(hflT_W t (χ u) (hU₀_sub (hnp₀.2.1 hu))).2.2.2.2.2]
        exact (hQcp_eq u hu).symm
      exact (hasDerivAt_const (0 : ℝ) (Q_cp u)).congr_of_eventuallyEq hev
    · apply pderiv4_eq_of_hasDerivAt_line 3 hdQ
      have hev : (fun t : ℝ => Q_cp (u + t • basisVec4 3)) =ᶠ[𝓝 (0 : ℝ)] fun _ => Q_cp u := by
        refine Eventually.of_forall fun t => ?_
        dsimp only
        have hmem : u + t • basisVec4 3 ∈ B₀ := by
          refine ⟨?_, ?_⟩ <;> (rw [add_smul_basisVec4_coord_cc]; simp [hu.1, hu.2])
        rw [hQcp_eq _ hmem, hshift3_eq]
        dsimp only [Q_W]
        rw [hflZ_QW t (χ u) (hU₀_sub (hnp₀.2.1 hu))]
        exact (hQcp_eq u hu).symm
      exact (hasDerivAt_const (0 : ℝ) (Q_cp u)).congr_of_eventuallyEq hev
  have hΨ_formula : ∀ u ∈ B₀,
      Ψ_u (χ u) = u_cp u 1 * pderiv4 1 Q_cp u + u_cp u 2 * pderiv4 2 Q_cp u := by
    intro u hu
    have hu_eq : u_W (χ u) = matAct4 (jacobianMat4 χ u) (u_cp u) :=
      (hpap_inv u (hB₀_sub hu)).2.2.2.2.1
    have hQW_d : DifferentiableAt ℝ Q_W (χ u) :=
      (hQW_sm.contDiffAt (hOpenU₀.mem_nhds (hnp₀.2.1 hu))).differentiableAt (by simp)
    have hχ_d : DifferentiableAt ℝ χ u :=
      (hnp₀.1.contDiffAt (hOpenB₀.mem_nhds hu)).differentiableAt (by simp)
    have hJ_act : matAct4 (jacobianMat4 χ u) (u_cp u) = fderiv ℝ χ u (u_cp u) := by
      ext μ
      have hv : u_cp u = ∑ a : Fin 4, (u_cp u a) • basisVec4 a := vec4_eq_sum_basis (u_cp u)
      conv_rhs => rw [hv]
      rw [map_sum]
      simp only [matAct4_apply, Fin.sum_univ_four, PiLp.add_apply, map_smul,
        PiLp.smul_apply, smul_eq_mul]
      have hcoord : ∀ a : Fin 4, jacobianMat4 χ u μ a = (fderiv ℝ χ u (basisVec4 a)) μ := by
        intro a
        let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
        have hc : HasFDerivAt (fun x => pr (χ x)) (pr.comp (fderiv ℝ χ u)) u :=
          pr.hasFDerivAt.comp u hχ_d.hasFDerivAt
        change fderiv ℝ (fun x => pr (χ x)) u (basisVec4 a) = pr (fderiv ℝ χ u (basisVec4 a))
        rw [hc.fderiv]; rfl
      simp_rw [hcoord]; ring
    have hcomp_fd : fderiv ℝ (Q_W ∘ χ) u (u_cp u) = fderiv ℝ Q_W (χ u) (fderiv ℝ χ u (u_cp u)) := by
      rw [(hQW_d.hasFDerivAt.comp u hχ_d.hasFDerivAt).fderiv]; rfl
    have hev_Q : Q_cp =ᶠ[𝓝 u] (Q_W ∘ χ) :=
      Filter.eventuallyEq_of_mem (hOpenB₀.mem_nhds hu) hQcp_eq
    have hQcp_fd : fderiv ℝ Q_cp u (u_cp u) = ∑ a : Fin 4, u_cp u a * pderiv4 a Q_cp u := by
      have hv : u_cp u = ∑ a : Fin 4, (u_cp u a) • basisVec4 a := vec4_eq_sum_basis (u_cp u)
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    dsimp only [Ψ_u]
    rw [hu_eq, hJ_act, ← hcomp_fd, ← hev_Q.fderiv_eq, hQcp_fd]
    simp only [Fin.sum_univ_four, (hQcp_pd03 u hu).1, (hQcp_pd03 u hu).2]
    ring
  intro w hw₀ hw1
  rcases hhor_Q_u w hw₀ hw1 with ⟨hQw, hu1w, hu2w, hpdu1w, hpd1Qw⟩
  have hline2_w : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w + t • basisVec4 2 ∈ B₀ := by
    have hc : ContinuousAt (fun t : ℝ => w + t • basisVec4 2) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0 : w + (0 : ℝ) • basisVec4 2 ∈ B₀ := by simpa using hw₀
    exact hc.eventually (hOpenB₀.mem_nhds h0)
  have hpd2Qw : pderiv4 2 Q_cp w = 0 := by
    apply pderiv4_eq_of_hasDerivAt_line 2
      ((hQcp_sm.contDiffAt (hOpenB₀.mem_nhds hw₀)).differentiableAt (by simp))
    have hev : (fun t : ℝ => Q_cp (w + t • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hline2_w] with t ht
      have ht1 : (w + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      exact (hhor_Q_u _ ht ht1).1
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hpd12Qw : pderiv4 1 (pderiv4 2 Q_cp) w = 0 := by
    rw [pderiv4_comm_of_contDiffOn hOpenB₀ hQcp_sm hw₀ 1 2]
    apply pderiv4_eq_of_hasDerivAt_line 2
      (((contDiffOn_pderiv4_of_isOpen hOpenB₀ hQcp_sm 1).contDiffAt
        (hOpenB₀.mem_nhds hw₀)).differentiableAt (by simp))
    have hev : (fun t : ℝ => pderiv4 1 Q_cp (w + t • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hline2_w] with t ht
      have ht1 : (w + t • basisVec4 2) 1 = 0 := by rw [add_smul_basisVec4_coord_cc]; simp [hw1]
      exact (hhor_Q_u _ ht ht1).2.2.2.2
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have hpdQW_zero : ∀ μ : Fin 4, pderiv4 μ Q_W (χ w) = 0 := by
    have hQW_d : DifferentiableAt ℝ Q_W (χ w) :=
      (hQW_sm.contDiffAt (hOpenU₀.mem_nhds (hnp₀.2.1 hw₀))).differentiableAt (by simp)
    have hpd_a : ∀ a : Fin 4,
        ∑ ν : Fin 4, jacobianMat4 χ w ν a * pderiv4 ν Q_W (χ w) = 0 := by
      intro a
      rw [← pderiv4_comp_vec4 hOpenB₀ hnp₀.1 hw₀ hQW_d a]
      have hev_Q : Q_cp =ᶠ[𝓝 w] (fun u => Q_W (χ u)) :=
        Filter.eventuallyEq_of_mem (hOpenB₀.mem_nhds hw₀) hQcp_eq
      have hc : pderiv4 a (fun u => Q_W (χ u)) w = pderiv4 a Q_cp w := by
        unfold pderiv4; rw [← hev_Q.fderiv_eq]
      rw [hc]; clear hc
      revert a; refine forall_fin4_cc (hQcp_pd03 w hw₀).1 hpd1Qw hpd2Qw (hQcp_pd03 w hw₀).2
    let J := jacobianMat4 χ w
    have hJJi : J * J⁻¹ = 1 :=
      Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr (hnp₀.2.2 w hw₀).2.2)
    intro μ
    calc pderiv4 μ Q_W (χ w)
        = ∑ ν : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) ν μ * pderiv4 ν Q_W (χ w) := by
            revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
              (simp only [Fin.sum_univ_four, Matrix.one_apply]; norm_num)
      _ = ∑ ν : Fin 4, (∑ a : Fin 4, J ν a * J⁻¹ a μ) * pderiv4 ν Q_W (χ w) := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [← hJJi, Matrix.mul_apply]
      _ = ∑ a : Fin 4, J⁻¹ a μ * (∑ ν : Fin 4, J ν a * pderiv4 ν Q_W (χ w)) := by
            simp only [Fin.sum_univ_four]; ring
      _ = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hpd_a a, mul_zero]
  -- Finally, 2nd-order vanishing of `Ψ_u ∘ χ` at `w`
  have hu1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => u_cp u 1) B₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hucp_sm
  have hu2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => u_cp u 2) B₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hucp_sm
  have hpd1Q_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 Q_cp) B₀ :=
    contDiffOn_pderiv4_of_isOpen hOpenB₀ hQcp_sm 1
  have hpd2Q_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 2 Q_cp) B₀ :=
    contDiffOn_pderiv4_of_isOpen hOpenB₀ hQcp_sm 2
  have ht1 := pderiv4_1_twice_mul_eq_zero hOpenB₀ hu1_sm hpd1Q_sm hw₀ hu1w hpdu1w hpd1Qw
  have ht2 := pderiv4_1_twice_mul_eq_zero hOpenB₀ hpd2Q_sm hu2_sm hw₀ hpd2Qw hpd12Qw hu2w
  let F₁ : Vec4 → ℝ := fun u => u_cp u 1 * pderiv4 1 Q_cp u
  let F₂ : Vec4 → ℝ := fun u => pderiv4 2 Q_cp u * u_cp u 2
  have hF₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₁ B₀ := hu1_sm.mul hpd1Q_sm
  have hF₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₂ B₀ := hpd2Q_sm.mul hu2_sm
  have hev_Ψ : (fun u => Ψ_u (χ u)) =ᶠ[𝓝 w] fun u => F₁ u + F₂ u := by
    filter_upwards [hOpenB₀.mem_nhds hw₀] with u hu
    rw [hΨ_formula u hu]; dsimp only [F₁, F₂]; ring
  have hΨ0 : Ψ_u (χ w) = 0 := by
    rw [hΨ_formula w hw₀, hu1w, hu2w, zero_mul, zero_mul, add_zero]
  have hev_pd1Ψ : pderiv4 1 (fun u => Ψ_u (χ u)) =ᶠ[𝓝 w]
      fun u => pderiv4 1 F₁ u + pderiv4 1 F₂ u := by
    obtain ⟨V, hVB, hOpenV, hVw⟩ := _root_.mem_nhds_iff.mp (hOpenB₀.mem_nhds hw₀)
    have hV_eq : ∀ u ∈ V, Ψ_u (χ u) = F₁ u + F₂ u := fun u hu => by
      rw [hΨ_formula u (hVB hu)]; dsimp only [F₁, F₂]; ring
    filter_upwards [hOpenV.mem_nhds hVw] with u huV
    have hev_u : (fun x => Ψ_u (χ x)) =ᶠ[𝓝 u] fun x => F₁ x + F₂ x :=
      Filter.eventuallyEq_of_mem (hOpenV.mem_nhds huV) hV_eq
    have hc : pderiv4 1 (fun x => Ψ_u (χ x)) u = pderiv4 1 (fun x => F₁ x + F₂ x) u := by
      change fderiv ℝ (fun x => Ψ_u (χ x)) u (basisVec4 1) =
        fderiv ℝ (fun x => F₁ x + F₂ x) u (basisVec4 1)
      rw [hev_u.fderiv_eq]
    rw [hc]
    have hd1 : DifferentiableAt ℝ F₁ u :=
      (hF₁_sm.contDiffAt (hOpenB₀.mem_nhds (hVB huV))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ F₂ u :=
      (hF₂_sm.contDiffAt (hOpenB₀.mem_nhds (hVB huV))).differentiableAt (by simp)
    change fderiv ℝ (fun x => F₁ x + F₂ x) u (basisVec4 1) =
      fderiv ℝ F₁ u (basisVec4 1) + fderiv ℝ F₂ u (basisVec4 1)
    rw [(hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, _root_.add_apply]
  have hpd1Ψ : pderiv4 1 (fun u => Ψ_u (χ u)) w = 0 := by
    rw [Filter.Eventually.self_of_nhds hev_pd1Ψ]
    exact add_eq_zero_iff_eq_neg.mpr (by rw [ht1.2.1, ht2.2.1, neg_zero])
  have hpd2Ψ : pderiv4 1 (pderiv4 1 (fun u => Ψ_u (χ u))) w = 0 := by
    have hc : pderiv4 1 (pderiv4 1 (fun u => Ψ_u (χ u))) w =
        pderiv4 1 (fun u => pderiv4 1 F₁ u + pderiv4 1 F₂ u) w := by
      change fderiv ℝ (pderiv4 1 (fun u => Ψ_u (χ u))) w (basisVec4 1) =
        fderiv ℝ (fun u => pderiv4 1 F₁ u + pderiv4 1 F₂ u) w (basisVec4 1)
      rw [hev_pd1Ψ.fderiv_eq]
    rw [hc]
    have hd1 : DifferentiableAt ℝ (pderiv4 1 F₁) w :=
      ((contDiffOn_pderiv4_of_isOpen hOpenB₀ hF₁_sm 1).contDiffAt
        (hOpenB₀.mem_nhds hw₀)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (pderiv4 1 F₂) w :=
      ((contDiffOn_pderiv4_of_isOpen hOpenB₀ hF₂_sm 1).contDiffAt
        (hOpenB₀.mem_nhds hw₀)).differentiableAt (by simp)
    have hp : pderiv4 1 (fun u => pderiv4 1 F₁ u + pderiv4 1 F₂ u) w =
        pderiv4 1 (pderiv4 1 F₁) w + pderiv4 1 (pderiv4 1 F₂) w := by
      change fderiv ℝ (fun u => pderiv4 1 F₁ u + pderiv4 1 F₂ u) w (basisVec4 1) =
        fderiv ℝ (pderiv4 1 F₁) w (basisVec4 1) + fderiv ℝ (pderiv4 1 F₂) w (basisVec4 1)
      rw [(hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, _root_.add_apply]
    rw [hp]
    exact add_eq_zero_iff_eq_neg.mpr (by rw [ht1.2.2, ht2.2.2, neg_zero])
  exact ⟨hQcp_eq w hw₀ ▸ hQw, hpdQW_zero, hΨ0, hpd1Ψ, hpd2Ψ⟩

/-- Positive-definiteness of `g_W` on the transverse plane `{v : Vec4 | v 0 = 0 ∧ v 3 = 0}` at
both horizon axis poles `mkShell4 0 ((2 + 0) • mkVec3 0 0 s)` (`s ∈ {1, -1}`). -/
private lemma modelShell_axis_pole_pos_perp
    {g_W : Sym2Field4} {a₀ r₂ s : ℝ}
    (hr₂_pos : 0 < r₂) (hs : s = 1 ∨ s = -1)
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
        bilinForm4 (g_W (modelShellPsi04 0 q))
          (fderiv ℝ (modelShellPsi04 0) q u) (fderiv ℝ (modelShellPsi04 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
          a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
            (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) :
    let z_s0 : Vec4 := mkShell4 0 ((2 + (0 : ℝ)) • mkVec3 0 0 s)
    ∀ v : Vec4, v 0 = 0 → v 3 = 0 →
      (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W z_s0) v := by
  intro z_s0 v hv0 hv3
  let q_s : Vec3 := mkVec3 0 0 s
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hqs_norm : ‖q_s‖ = 1 := by
    have h1 : ‖q_s‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, q_s,
        mkVec3_zero, mkVec3_one, mkVec3_two]
      rw [hs_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
  have hqs_S2 : q_s ∈ unitSphere2 := hqs_norm
  have hqs_O : q_s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hqs_S2
  have hzs_psi0 : modelShellPsi04 0 q_s = z_s0 := by
    unfold modelShellPsi04 radProjS2
    rw [hqs_norm, inv_one, one_smul]
  let u : Vec3 := mkVec3 (v 1 / 2) (v 2 / 2) 0
  have hqu : @inner ℝ Vec3 _ q_s u = 0 := by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, q_s, u]
  have hd_psi0 : fderiv ℝ (modelShellPsi04 0) q_s u = v := by
    have hlin : HasDerivAt (fun t : ℝ => q_s + t • u) u (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) q_s).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const u)
    have hpsi_d : DifferentiableAt ℝ (modelShellPsi04 0) q_s := by
      have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry modelShellPsi04)
          (Ioo (-r₂) r₂ ×ˢ shellO_S2) := contDiffOn_modelShellPsi04 r₂
      have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec3 => ((0 : ℝ), x)) shellO_S2 :=
        contDiffOn_const.prodMk contDiffOn_id
      have hmaps : MapsTo (fun x : Vec3 => ((0 : ℝ), x)) shellO_S2
          (Ioo (-r₂) r₂ ×ˢ shellO_S2) :=
        fun x hx => ⟨⟨by linarith only [hr₂_pos], hr₂_pos⟩, hx⟩
      have hcur : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellPsi04 0) shellO_S2 :=
        hsm.comp hpair hmaps
      exact (hcur.contDiffAt (isOpen_shellO_S2.mem_nhds hqs_O)).differentiableAt (by simp)
    have hnorm_t : ∀ t : ℝ, ‖q_s + t • u‖ =
        Real.sqrt (1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2)) := by
      intro t
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      congr 1
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, q_s, u, mkVec3_zero, mkVec3_one, mkVec3_two]
      calc (0 + t * (v 1 / 2)) ^ 2 + (0 + t * (v 2 / 2)) ^ 2 + (s + t * 0) ^ 2
          = s ^ 2 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2) := by ring
        _ = 1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2) := by rw [hs_sq]
    let d_fn : ℝ → ℝ := fun t =>
      (Real.sqrt (1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2)))⁻¹
    have hd_dfn : HasDerivAt d_fn (0 : ℝ) (0 : ℝ) := by
      have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) (0 : ℝ) := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2))
          (0 : ℝ) (0 : ℝ) := by
        simpa only [zero_mul, add_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          (ht2.mul_const ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2))
      have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2)))
          (0 : ℝ) (0 : ℝ) := by
        simpa only [zero_div] using h1.sqrt (by positivity)
      have hrt_ne : Real.sqrt (1 + (0 : ℝ) ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2)) ≠ 0 := by norm_num
      have hc := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hrt hrt_ne
      have hfn : (fun t : ℝ => (1 : ℝ) / Real.sqrt (1 + t ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2))) = d_fn := by
        ext t; exact one_div _
      have hdv : ((0 : ℝ) * Real.sqrt (1 + (0 : ℝ) ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2)) - 1 * 0) /
          (Real.sqrt (1 + (0 : ℝ) ^ 2 * ((v 1 / 2) ^ 2 + (v 2 / 2) ^ 2))) ^ 2 = 0 := by ring
      rwa [hfn, hdv] at hc
    have hd0_val : d_fn 0 = 1 := by simp [d_fn]
    have hc2_all : ∀ μ : Fin 4,
        HasDerivAt (fun t : ℝ => (modelShellPsi04 0 (q_s + t • u)) μ) (v μ) (0 : ℝ) := by
      refine forall_fin4_cc ?_ ?_ ?_ ?_
      · have hfn : (fun t : ℝ => (modelShellPsi04 0 (q_s + t • u)) 0) = fun _ => 0 := rfl
        rw [hfn, hv0]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · have hfn : (fun t : ℝ => (modelShellPsi04 0 (q_s + t • u)) 1) =
            fun t : ℝ => (t * v 1) * d_fn t := by
          ext t; unfold modelShellPsi04 radProjS2; rw [hnorm_t t]
          simp [q_s, u, d_fn]; ring
        rw [hfn]
        have hlin1 : HasDerivAt (fun t : ℝ => t * v 1) (v 1) (0 : ℝ) := by
          simpa only [id, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (v 1)
        have hp := hlin1.fun_mul hd_dfn
        rw [hd0_val] at hp
        have hdv : v 1 * 1 + 0 * v 1 * 0 = v 1 := by ring
        rwa [hdv] at hp
      · have hfn : (fun t : ℝ => (modelShellPsi04 0 (q_s + t • u)) 2) =
            fun t : ℝ => (t * v 2) * d_fn t := by
          ext t; unfold modelShellPsi04 radProjS2; rw [hnorm_t t]
          simp [q_s, u, d_fn]; ring
        rw [hfn]
        have hlin2 : HasDerivAt (fun t : ℝ => t * v 2) (v 2) (0 : ℝ) := by
          simpa only [id, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (v 2)
        have hp := hlin2.fun_mul hd_dfn
        rw [hd0_val] at hp
        have hdv : v 2 * 1 + 0 * v 2 * 0 = v 2 := by ring
        rwa [hdv] at hp
      · have hfn : (fun t : ℝ => (modelShellPsi04 0 (q_s + t • u)) 3) =
            fun t : ℝ => (2 * s) * d_fn t := by
          ext t; unfold modelShellPsi04 radProjS2; rw [hnorm_t t]
          simp [q_s, u, d_fn]; ring
        rw [hfn, hv3]
        have hp := hd_dfn.const_mul (2 * s)
        rw [mul_zero] at hp; exact hp
    have hc0 : HasDerivAt (fun t : ℝ => modelShellPsi04 0 (q_s + t • u))
        (fderiv ℝ (modelShellPsi04 0) q_s u) (0 : ℝ) := by
      have hd0 : HasFDerivAt (modelShellPsi04 0)
          (fderiv ℝ (modelShellPsi04 0) q_s) (q_s + (0 : ℝ) • u) := by
        simpa only [zero_smul, add_zero] using hpsi_d.hasFDerivAt
      change HasDerivAt ((modelShellPsi04 0) ∘ fun t : ℝ => q_s + t • u) _ (0 : ℝ)
      exact hd0.comp_hasDerivAt (0 : ℝ) hlin
    ext μ
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
    have hc1 : HasDerivAt (fun t : ℝ => pr (modelShellPsi04 0 (q_s + t • u)))
        (pr (fderiv ℝ (modelShellPsi04 0) q_s u)) (0 : ℝ) := by
      change HasDerivAt (pr ∘ fun t : ℝ => modelShellPsi04 0 (q_s + t • u)) _ (0 : ℝ)
      exact (pr.hasFDerivAt (x := modelShellPsi04 0 (q_s + (0 : ℝ) • u))).comp_hasDerivAt (0 : ℝ) hc0
    exact hc1.unique (hc2_all μ)
  have hnhek := hNHEK q_s hqs_S2 u u hqu hqu
  rw [hzs_psi0, hd_psi0] at hnhek
  unfold quadForm4
  rw [hnhek]
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, q_s, u, mkVec3_zero, mkVec3_one, mkVec3_two,
    RCLike.inner_apply, conj_trivial]
  rw [hs_sq]; norm_num
  have hv12_nn : 0 ≤ (v 1) ^ 2 + (v 2) ^ 2 := by positivity
  have ha2_nn : 0 ≤ a₀ ^ 2 := sq_nonneg a₀
  nlinarith only [hv12_nn, ha2_nn]

/-- Exact axis-pole Rainich projector `P_+(z_s r) = diag(1, 0, 0, 1)`, projected vector
`u_+(z_s r) = e₀`, cubic radial estimate `|Q_W(z_s r) - (-2 a₀² r²)| ≤ 2 a₀² C_collar |r|³`,
and horizon pole metric structure along both rotation-axis rays
`z_s(r) = mkShell4 0 ((2 + r) • mkVec3 0 0 s)` (`s ∈ {1, -1}`, `r ∈ (-r_0, r_0)`). -/
private lemma modelShell_axis_pole_rainich_eval
    {g_W A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ r_0 C_collar σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hr₀_pos : 0 < r_0) (hr₀_le : r_0 ≤ r₂ / 2)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    (htr_pos : ∀ z ∈ modelShellCollar4 r_0,
      Ω_rot ^ 4 ≤ (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z))
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let z_s : ℝ → Vec4 := fun r => mkShell4 0 ((2 + r) • mkVec3 0 0 s)
    let P_W := papapetrouProjPlus4 g_W modelShellT4
    let u_W := papapetrouProjVec4 g_W modelShellT4
    let Q_W := papapetrouNormScalar4 g_W modelShellT4
    let Ψ_u : Vec4 → ℝ := fun z => fderiv ℝ Q_W z (u_W z)
    (∀ r ∈ Ioo (-r_0) r_0,
      z_s r ∈ modelShellCollar4 r_0 ∧
      P_W (z_s r) =
        !![(1 : ℝ), 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 1] ∧
      u_W (z_s r) = basisVec4 0 ∧
      Q_W (z_s r) = g_W (z_s r) 0 0 ∧
      |Q_W (z_s r) - (-2 * a₀ ^ 2 * r ^ 2)| ≤ 2 * a₀ ^ 2 * C_collar * |r| ^ 3 ∧
      Ψ_u (z_s r) = 0) ∧
    g_W (z_s 0) 0 0 = 0 ∧
    g_W (z_s 0) 0 3 = 2 * s * a₀ ^ 2 ∧
    g_W (z_s 0) 3 3 = 0 ∧
    (∀ v : Vec4, v 0 = 0 → v 3 = 0 →
      (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W (z_s 0)) v) := by
  intro z_s P_W u_W Q_W Ψ_u
  let U₂ := modelShellCollar4 r₂
  let U₀ := modelShellCollar4 r_0
  let q_s : Vec3 := mkVec3 0 0 s
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hr₀_half : r_0 ≤ 1 / 2 := le_trans hr₀_le_r2 hr₂_half
  have hU₀_sub : U₀ ⊆ U₂ := modelShellCollar4_mono hr₀_le_r2
  have hOpenU₂ := isOpen_modelShellCollar4 r₂
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  have hgW_det : ∀ x ∈ U₂, (g_W x).det ≠ 0 :=
    fun x hx => (hVacW.lorentzian x hx).det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 U₂ := contDiffOn_const
  have hΩ4_pos : 0 < Ω_rot ^ 4 := by
    have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
    positivity
  have hpap_W := contDiffOn_papapetrou_fields hOpenU₂ hVacW.smooth hgW_det hT_sm
  rcases hpap_W.2.2 hU₀_sub (fun z hz => lt_of_lt_of_le hΩ4_pos (htr_pos z hz)) with
    ⟨hμW_sm, hPW_sm, huW_sm, hQW_sm⟩
  have hqs_norm : ‖q_s‖ = 1 := by
    have h1 : ‖q_s‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [q_s, Fin.sum_univ_three, hs_sq]
    nlinarith [norm_nonneg q_s, h1]
  have hqs_S2 : q_s ∈ unitSphere2 := hqs_norm
  have hqs_O : q_s ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hqs_S2
  have hzs_psi : ∀ r : ℝ, modelShellPsi04 r q_s = z_s r := by
    intro r
    unfold modelShellPsi04 radProjS2
    rw [hqs_norm, inv_one, one_smul]
  have hzs_rad : ∀ r ∈ Ioo (-r_0) r_0,
      2 + r > 0 ∧ shellRadius4 (z_s r) = 2 + r ∧
      modelShellRfn4 (z_s r) = r ∧ z_s r ∈ U₀ := by
    intro r hr
    have h2r : 2 + r > 0 := by linarith [hr.1, hr₀_half]
    have hsh : shellRadius4 (z_s r) = 2 + r := by
      unfold shellRadius4
      dsimp only [z_s]
      rw [spatialVec3_mkShell4, norm_smul, hqs_norm, mul_one, Real.norm_of_nonneg h2r.le]
    have hrf : modelShellRfn4 (z_s r) = r := by unfold modelShellRfn4; linarith [hsh]
    have hmem : z_s r ∈ U₀ := by
      change |shellRadius4 (z_s r) - 2| < r_0
      rw [hsh]; simpa using abs_lt.mpr hr
    exact ⟨h2r, hsh, hrf, hmem⟩
  have hzs_cont : Continuous z_s := by
    have hfn : z_s = fun r : ℝ => ((2 + r) * s) • basisVec4 3 := by
      ext r μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [z_s, mkShell4, basisVec4]
    rw [hfn]
    exact (((continuous_const.add continuous_id).mul continuous_const).smul continuous_const)
  -- Explicit Jacobian `R_Z θ = rotZMat4_cc θ` of `modelShellFlowZ4 θ` and pole fixed-point property
  let R_Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ := rotZMat4_cc
  have hjac_flZ : ∀ (θ : ℝ) (u : Vec4), jacobianMat4 (modelShellFlowZ4 θ) u = R_Z θ :=
    jacobianMat4_modelShellFlowZ4
  have hflZ_fix : ∀ (θ r : ℝ), modelShellFlowZ4 θ (z_s r) = z_s r := by
    intro θ r
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      simp [z_s, modelShellFlowZ4, rotZ3, spatialVec3, mkShell4]
  have hflow_props := modelShell_flow_and_invariance_properties r₂ a₀
  have hRZ_equiv : ∀ r ∈ Ioo (-r_0) r_0, ∀ θ : ℝ,
      (R_Z θ).transpose * g_W (z_s r) * R_Z θ = g_W (z_s r) ∧
      P_W (z_s r) * R_Z θ = R_Z θ * P_W (z_s r) := by
    intro r hr θ
    have hmem2 : z_s r ∈ U₂ := hU₀_sub (hzs_rad r hr).2.2.2
    have hpb_all := hflowZ_g θ
    have hg_conj : (R_Z θ).transpose * g_W (z_s r) * R_Z θ = g_W (z_s r) := by
      have h1 := hpb_all (z_s r) hmem2
      unfold pullbackSym2_4 at h1
      rwa [hjac_flZ θ (z_s r), hflZ_fix θ r] at h1
    have hflZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellFlowZ4 θ) U₂ :=
      (contDiff_modelShellFlowZ4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hflZ_maps : MapsTo (modelShellFlowZ4 θ) U₂ U₂ := hflow_props.2.2.2.2.1 θ
    have hflZ_det : ∀ u ∈ U₂, (jacobianMat4 (modelShellFlowZ4 θ) u).det ≠ 0 := by
      intro u hu
      have hd : ((jacobianMat4 (modelShellFlowZ4 θ) u).transpose *
          g_W (modelShellFlowZ4 θ u) * jacobianMat4 (modelShellFlowZ4 θ) u).det ≠ 0 := by
        change (pullbackSym2_4 (modelShellFlowZ4 θ) g_W u).det ≠ 0
        rw [hpb_all u hu]; exact hgW_det u hu
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      exact right_ne_zero_of_mul hd
    have hflZ_T : ∀ u ∈ U₂, fderiv ℝ (modelShellFlowZ4 θ) u (modelShellT4 u) =
        modelShellT4 (modelShellFlowZ4 θ u) := by
      intro u _
      have hd : DifferentiableAt ℝ (modelShellFlowZ4 θ) u :=
        ((contDiff_modelShellFlowZ4.comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) u
      ext μ
      let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
      have hc : HasFDerivAt (fun w => pr (modelShellFlowZ4 θ w))
          (pr.comp (fderiv ℝ (modelShellFlowZ4 θ) u)) u :=
        pr.hasFDerivAt.comp u hd.hasFDerivAt
      have hcoord : jacobianMat4 (modelShellFlowZ4 θ) u μ 0 =
          pr (fderiv ℝ (modelShellFlowZ4 θ) u (basisVec4 0)) := by
        change fderiv ℝ (fun w => pr (modelShellFlowZ4 θ w)) u (basisVec4 0) = _
        rw [hc.fderiv]; rfl
      change pr (fderiv ℝ (modelShellFlowZ4 θ) u (basisVec4 0)) = (basisVec4 0) μ
      rw [← hcoord, hjac_flZ θ u]
      revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;> simp [R_Z, rotZMat4_cc, basisVec4_coord_cc]
    have hev_pb : pullbackSym2_4 (modelShellFlowZ4 θ) g_W =ᶠ[𝓝 (z_s r)] g_W :=
      Filter.eventuallyEq_of_mem (hOpenU₂.mem_nhds hmem2) hpb_all
    have hF_eq : papapetrouForm4 (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) modelShellT4 (z_s r) =
        papapetrouForm4 g_W modelShellT4 (z_s r) := by
      ext a b
      rw [papapetrouForm4_modelShellT4, papapetrouForm4_modelShellT4]
      have hev_b : (fun y => pullbackSym2_4 (modelShellFlowZ4 θ) g_W y 0 b) =ᶠ[𝓝 (z_s r)]
          fun y => g_W y 0 b := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) b
      have hev_a : (fun y => pullbackSym2_4 (modelShellFlowZ4 θ) g_W y 0 a) =ᶠ[𝓝 (z_s r)]
          fun y => g_W y 0 a := hev_pb.mono fun y hy => congr_fun (congr_fun hy 0) a
      unfold pderiv4
      rw [hev_b.fderiv_eq, hev_a.fderiv_eq]
    have hP_loc : papapetrouProjPlus4 (pullbackSym2_4 (modelShellFlowZ4 θ) g_W)
        modelShellT4 (z_s r) = P_W (z_s r) := by
      unfold P_W papapetrouProjPlus4 papapetrouMu4 papapetrouStress4
      rw [hpb_all (z_s r) hmem2, hF_eq]
    have hP_conj := (papapetrou_pullback_invariance hOpenU₂ hOpenU₂ hflZ_sm hflZ_maps hflZ_det
      hVacW.smooth hgW_det hT_sm hflZ_T (z_s r) hmem2).2.2.2.1
    rw [hflZ_fix θ r, hjac_flZ θ (z_s r), hP_loc] at hP_conj
    exact ⟨hg_conj, hP_conj⟩
  -- Unpack `hWit` for `L₀` and `K_W` along `z_s r` and NHEK metric at `z_s 0`
  rcases hWit.witness with
    ⟨_, _, _, _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, hboost_norm,
     _, _, _, _, _, _, _, _, _, _,
     _, _, hL₀_null, _, _, _, _,
     _, hK_null, _, _, _,
     _, _, _, _, _, _, _, hΨ₀_deriv, _, _,
     hKL₀, _, hΓ_nhek, hNHEK, _,
     _, _, _, _, _⟩
  -- Metric entries `g_W (z_s r)` and Rainich projector algebra at `z_s r`
  have hzs_block : ∀ r ∈ Ioo (-r_0) r_0,
      let G := g_W (z_s r)
      let P := P_W (z_s r)
      G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 1 0 = 0 ∧ G 2 0 = 0 ∧
      G 3 1 = 0 ∧ G 3 2 = 0 ∧ G 1 3 = 0 ∧ G 2 3 = 0 ∧
      G 1 2 = 0 ∧ G 2 1 = 0 ∧ G 2 2 = G 1 1 ∧ G 1 1 ≠ 0 ∧
      G 0 3 = 2 * s * a₀ ^ 2 ∧ G 3 0 = 2 * s * a₀ ^ 2 ∧ G 3 3 = 0 ∧
      P 0 1 = 0 ∧ P 0 2 = 0 ∧ P 1 0 = 0 ∧ P 2 0 = 0 ∧
      P 3 1 = 0 ∧ P 3 2 = 0 ∧ P 1 3 = 0 ∧ P 2 3 = 0 ∧
      P 1 2 = 0 ∧ P 2 1 = 0 ∧ P 2 2 = P 1 1 ∧
      (P 1 1 = 0 ∨ P 1 1 = 1) ∧ P * P = P ∧ Matrix.trace P = 2 := by
    intro r hr G P
    have hmem0 : z_s r ∈ U₀ := (hzs_rad r hr).2.2.2
    have hmem2 : z_s r ∈ U₂ := hU₀_sub hmem0
    have hsymG : G.IsSymm := (hVacW.lorentzian (z_s r) hmem2).isSymm
    have hdetG : G.det ≠ 0 := hgW_det (z_s r) hmem2
    rcases hRZ_equiv r hr Real.pi with ⟨hg_pi, hP_pi⟩
    rcases hRZ_equiv r hr (Real.pi / 2) with ⟨hg_p2, hP_p2⟩
    have hR_pi : R_Z Real.pi =
        !![(1 : ℝ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
      dsimp only [R_Z, rotZMat4_cc]; rw [Real.cos_pi, Real.sin_pi]; norm_num
    have hR_p2 : R_Z (Real.pi / 2) =
        !![(1 : ℝ), 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
      dsimp only [R_Z, rotZMat4_cc]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hR_pi] at hg_pi hP_pi
    rw [hR_p2] at hg_p2 hP_p2
    have hg_entry : ∀ i j : Fin 4,
        ((!![(1 : ℝ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]).transpose * G *
          !![(1 : ℝ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]) i j = G i j :=
      fun i j => congr_fun (congr_fun hg_pi i) j
    have hg01 : G 0 1 = 0 := by have h := hg_entry 0 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hg02 : G 0 2 = 0 := by have h := hg_entry 0 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hg10 : G 1 0 = 0 := by rw [hsymG.apply 0 1, hg01]
    have hg20 : G 2 0 = 0 := by rw [hsymG.apply 0 2, hg02]
    have hg31 : G 3 1 = 0 := by have h := hg_entry 3 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hg32 : G 3 2 = 0 := by have h := hg_entry 3 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hg13 : G 1 3 = 0 := by rw [hsymG.apply 3 1, hg31]
    have hg23 : G 2 3 = 0 := by rw [hsymG.apply 3 2, hg32]
    have hgp2_11 := congr_fun (congr_fun hg_p2 1) 1
    have hgp2_12 := congr_fun (congr_fun hg_p2 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val'] at hgp2_11 hgp2_12
    norm_num at hgp2_11 hgp2_12
    have hg22 : G 2 2 = G 1 1 := by linarith
    have hg12 : G 1 2 = 0 := by have hs12 : G 2 1 = G 1 2 := hsymG.apply 1 2; linarith
    have hg21 : G 2 1 = 0 := by rw [hsymG.apply 1 2, hg12]
    -- Evaluate `G 0 3` and `G 3 3` from `modelShellPsi04` radial geodesic identity
    have hr2 : r ∈ Ioo (-r₂) r₂ := ⟨by linarith [hr.1, hr₀_le_r2], by linarith [hr.2, hr₀_le_r2]⟩
    have hd_psi1 := hΨ₀_deriv r hr2 q_s hqs_O
    rw [hΓ_nhek q_s hqs_S2] at hd_psi1
    have hqs2_sq : (q_s 2) ^ 2 = 1 := by simp [q_s, hs_sq]
    rw [hqs2_sq] at hd_psi1
    have hd_psi2 : HasDerivAt (fun t : ℝ => z_s t) (s • basisVec4 3) r := by
      have hfn : (fun t : ℝ => z_s t) = fun t : ℝ => ((2 + t) * s) • basisVec4 3 := by
        ext t μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
          simp [z_s, mkShell4, basisVec4]
      rw [hfn]
      have h1 : HasDerivAt (fun t : ℝ => (2 + t) * s) s r := by
        have h2 := ((hasDerivAt_const r (2 : ℝ)).fun_add (hasDerivAt_id r)).mul_const s
        simpa using h2
      simpa using h1.smul_const (basisVec4 3)
    have hfn_psi : (fun t : ℝ => modelShellPsi04 t q_s) = z_s := funext hzs_psi
    rw [hfn_psi] at hd_psi1
    have hL0_eq : (2 * a₀ ^ 2) • modelShellL04 a₀ (z_s r) = s • basisVec4 3 := by
      have h1 := hd_psi1.unique hd_psi2
      have h2 : a₀ ^ 2 * (1 + 1) = 2 * a₀ ^ 2 := by ring
      rwa [h2, hzs_psi r] at h1
    have he3_eq : basisVec4 3 = (2 * s * a₀ ^ 2) • modelShellL04 a₀ (z_s r) := by
      calc basisVec4 3 = s • (s • basisVec4 3) := by rw [smul_smul, ← sq, hs_sq, one_smul]
        _ = s • ((2 * a₀ ^ 2) • modelShellL04 a₀ (z_s r)) := by rw [← hL0_eq]
        _ = (2 * s * a₀ ^ 2) • modelShellL04 a₀ (z_s r) := by rw [smul_smul]; congr 1; ring
    have hZ_zero : modelShellZ4 (z_s r) = 0 := by
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [z_s, modelShellZ4, mkShell4]
    have hK_eq : collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (z_s r) = basisVec4 0 := by
      unfold collarHorizonGen4; rw [hZ_zero, smul_zero, sub_zero]; rfl
    have hg03 : G 0 3 = 2 * s * a₀ ^ 2 := by
      have hb := hKL₀ r hr2 q_s hqs_O
      rw [hzs_psi r, hK_eq] at hb
      have h03_bil : G 0 3 = bilinForm4 G (basisVec4 0) (basisVec4 3) := by
        unfold bilinForm4; simp [basisVec4_coord_cc]
      rw [h03_bil, he3_eq]
      have hlin : bilinForm4 G (basisVec4 0) ((2 * s * a₀ ^ 2) • modelShellL04 a₀ (z_s r)) =
          (2 * s * a₀ ^ 2) * bilinForm4 G (basisVec4 0) (modelShellL04 a₀ (z_s r)) := by
        unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hlin]; change (2 * s * a₀ ^ 2) * bilinForm4 (g_W (z_s r)) _ _ = _
      rw [hb, mul_one]
    have hg30 : G 3 0 = 2 * s * a₀ ^ 2 := by rw [hsymG.apply 0 3, hg03]
    have hg33 : G 3 3 = 0 := by
      have h0 := hL₀_null (z_s r) hmem2
      have h33_q : G 3 3 = quadForm4 G (basisVec4 3) := by
        unfold quadForm4 bilinForm4; simp [basisVec4_coord_cc]
      rw [h33_q, he3_eq]
      have hlin : quadForm4 G ((2 * s * a₀ ^ 2) • modelShellL04 a₀ (z_s r)) =
          (2 * s * a₀ ^ 2) ^ 2 * quadForm4 G (modelShellL04 a₀ (z_s r)) := by
        unfold quadForm4 bilinForm4
        simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hlin]; change (2 * s * a₀ ^ 2) ^ 2 * quadForm4 (g_W (z_s r)) _ = 0
      rw [h0, mul_zero]
    have hg11_ne : G 1 1 ≠ 0 := by
      intro h0
      have hcol1 : ∀ i : Fin 4, G i 1 = 0 := by
        intro i; revert i; exact forall_fin4_cc hg01 h0 (by rw [hg21]) hg31
      have hdet0 : G.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 1 hcol1
      exact hdetG hdet0
    -- Block structure & idempotency of `P = P_W (z_s r)`
    have hP_entry : ∀ i j : Fin 4,
        (P * !![(1 : ℝ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]) i j =
        ((!![(1 : ℝ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]) * P) i j :=
      fun i j => congr_fun (congr_fun hP_pi i) j
    have hP01 : P 0 1 = 0 := by have h := hP_entry 0 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP02 : P 0 2 = 0 := by have h := hP_entry 0 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP10 : P 1 0 = 0 := by have h := hP_entry 1 0; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP20 : P 2 0 = 0 := by have h := hP_entry 2 0; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP31 : P 3 1 = 0 := by have h := hP_entry 3 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP32 : P 3 2 = 0 := by have h := hP_entry 3 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP13 : P 1 3 = 0 := by have h := hP_entry 1 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hP23 : P 2 3 = 0 := by have h := hP_entry 2 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at h; linarith
    have hPp2_11 := congr_fun (congr_fun hP_p2 1) 1
    have hPp2_12 := congr_fun (congr_fun hP_p2 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val'] at hPp2_11 hPp2_12
    norm_num at hPp2_11 hPp2_12
    have hP22 : P 2 2 = P 1 1 := by linarith
    -- Rainich projector identities at `z_s r`
    have hμ_pos : 0 < papapetrouMu4 g_W modelShellT4 (z_s r) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hΩ4_pos (htr_pos (z_s r) hmem0))
    have hGinv_symm : G⁻¹.IsSymm := by
      have hGGi : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdetG)
      have h1 : (G * G⁻¹).transpose = (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose :=
        congr_arg Matrix.transpose hGGi
      rw [Matrix.transpose_mul, hsymG.eq, Matrix.transpose_one] at h1
      calc (G⁻¹).transpose = (G⁻¹).transpose * (G * G⁻¹) := by rw [hGGi, Matrix.mul_one]
        _ = ((G⁻¹).transpose * G) * G⁻¹ := by rw [Matrix.mul_assoc]
        _ = G⁻¹ := by rw [h1, Matrix.one_mul]
    have hTM_sq : papapetrouStress4 g_W modelShellT4 (z_s r) *
        papapetrouStress4 g_W modelShellT4 (z_s r) =
        (papapetrouMu4 g_W modelShellT4 (z_s r) ^ 2) • 1 := by
      have h1 := maxwellStressOp4_sq_eq_trace_smul_one hGinv_symm
        (papapetrouForm4_transpose g_W modelShellT4 (z_s r))
      have h2 : papapetrouMu4 g_W modelShellT4 (z_s r) ^ 2 =
          (1 / 4 : ℝ) * Matrix.trace (papapetrouStress4 g_W modelShellT4 (z_s r) *
            papapetrouStress4 g_W modelShellT4 (z_s r)) :=
        Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hΩ4_pos (htr_pos (z_s r) hmem0)))
      rw [h2]; exact h1
    have hsa_TM : G * papapetrouStress4 g_W modelShellT4 (z_s r) =
        (papapetrouStress4 g_W modelShellT4 (z_s r)).transpose * G :=
      maxwellStressOp4_selfAdjoint hsymG hdetG (papapetrouForm4_transpose g_W modelShellT4 (z_s r))
    have hrp := rainichProj_identities hμ_pos.ne' hTM_sq hsa_TM
    have hP_idem : P * P = P := hrp.2.1
    have hsa_P : G * P = P.transpose * G := hrp.2.2.2.2.2.1
    have hsa_12 := congr_fun (congr_fun hsa_P 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      hg10, hg12, hg13, hg02, hg22, hg32] at hsa_12
    have hP12_eq_21 : P 1 2 = P 2 1 :=
      mul_left_cancel₀ hg11_ne (by linarith)
    have hP12 : P 1 2 = 0 := by linarith
    have hP21 : P 2 1 = 0 := by linarith
    have hP11_idem : P 1 1 = 0 ∨ P 1 1 = 1 := by
      have h := congr_fun (congr_fun hP_idem 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_four, hP10, hP12, hP13] at h
      have hfac : P 1 1 * (P 1 1 - 1) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have htrP : Matrix.trace P = 2 := by
      dsimp only [P, P_W]
      unfold papapetrouProjPlus4 rainichProjPlus4
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, Nat.cast_ofNat]
      have htrTM : Matrix.trace (papapetrouStress4 g_W modelShellT4 (z_s r)) = 0 :=
        maxwellStressOp4_trace_eq_zero _ _
      rw [htrTM, smul_eq_mul, smul_eq_mul]
      field_simp [hμ_pos.ne']; ring
    exact ⟨hg01, hg02, hg10, hg20, hg31, hg32, hg13, hg23, hg12, hg21, hg22, hg11_ne,
      hg03, hg30, hg33, hP01, hP02, hP10, hP20, hP31, hP32, hP13, hP23, hP12, hP21, hP22,
      hP11_idem, hP_idem, htrP⟩
  -- Helper for `{0, 1}`-valued continuous functions on `Ioo (-r_0) r_0`
  have hidem_const : ∀ (f : ℝ → ℝ), ContinuousOn f (Ioo (-r_0) r_0) →
      (∀ r ∈ Ioo (-r_0) r_0, f r = 0 ∨ f r = 1) →
      ∀ r ∈ Ioo (-r_0) r_0, f r = f 0 := by
    intro f hf h01 r hr
    have h0_mem : (0 : ℝ) ∈ Ioo (-r_0) r_0 := ⟨by linarith, hr₀_pos⟩
    by_contra hne
    have hmid : (1 / 2 : ℝ) ∈ Set.uIcc (f 0) (f r) := by
      rcases h01 0 h0_mem with h0 | h0 <;> rcases h01 r hr with h1 | h1
      · exact False.elim (hne (h1.trans h0.symm))
      · rw [h0, h1, Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num
      · rw [h0, h1, Set.uIcc_of_ge (by norm_num)]; constructor <;> norm_num
      · exact False.elim (hne (h1.trans h0.symm))
    have hsub : Set.uIcc 0 r ⊆ Ioo (-r_0) r_0 := by
      intro t ht
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [h0_mem.1, h1], by linarith [hr.2, h2]⟩
      · exact ⟨by linarith [hr.1, h1], by linarith [h0_mem.2, h2]⟩
    rcases intermediate_value_uIcc (hf.mono hsub) hmid with ⟨c, hc_u, hfc⟩
    rcases h01 c (hsub hc_u) with hc0 | hc1 <;> linarith
  -- Evaluate `P_W (z_s 0)` at `r = 0`
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_0) r_0 := ⟨by linarith, hr₀_pos⟩
  have hzs0_H2 : z_s 0 ∈ modelShellHorizon4 r₂ :=
    ⟨hU₀_sub (hzs_rad 0 h0_mem).2.2.2, (hzs_rad 0 h0_mem).2.2.1⟩
  have hK_zs0 : collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (z_s 0) = basisVec4 0 := by
    have hZ0 : modelShellZ4 (z_s 0) = 0 := by
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [z_s, modelShellZ4, mkShell4]
    unfold collarHorizonGen4; rw [hZ0, smul_zero, sub_zero]; rfl
  have hg00_zs0 : g_W (z_s 0) 0 0 = 0 := by
    have h := hK_null (z_s 0) hzs0_H2
    change quadForm4 (g_W (z_s 0)) (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (z_s 0)) = 0 at h
    rw [hK_zs0] at h
    unfold quadForm4 bilinForm4 at h
    simpa [Fin.sum_univ_four, basisVec4_coord_cc] using h
  have hP00_0 : P_W (z_s 0) 0 0 = 1 := by
    rcases modelShell_horizon_rainich_eval hr₂_pos hr₂_half ha₀ hσ_sign
      hVacW hflowT_g hflowZ_g hKZ_deriv hWit (z_s 0) hzs0_H2 with ⟨_, hμ0, hTMK0, _, _⟩
    dsimp only at hμ0 hTMK0
    rw [hK_zs0] at hTMK0
    have hy0_sq : ((radProjS2 (spatialVec3 (z_s 0))) 2) ^ 2 = 1 := by
      have hsp : radProjS2 (spatialVec3 (z_s 0)) = q_s := by
        dsimp only [z_s]; rw [spatialVec3_mkShell4]
        unfold radProjS2
        rw [norm_smul, hqs_norm, mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 + 0),
            smul_smul, show (2 + (0 : ℝ))⁻¹ * (2 + 0) = 1 by norm_num, one_smul]
      rw [hsp]; simp [q_s, hs_sq]
    rw [hy0_sq] at hμ0 hTMK0
    have hPe0 : matAct4 (P_W (z_s 0)) (basisVec4 0) = basisVec4 0 := by
      dsimp only [P_W]
      unfold papapetrouProjPlus4 rainichProjPlus4
      rw [matAct4_smul_mat, matAct4_add, matAct4_smul_mat, matAct4_one, hTMK0, hμ0, ← add_smul,
          smul_smul]
      have h1 : (2 * (8 * Ω_rot ^ 2 / (1 + 1) ^ 2))⁻¹ *
          (8 * Ω_rot ^ 2 / (1 + 1) ^ 2 + 8 * Ω_rot ^ 2 / (1 + 1) ^ 2) = 1 := by
        field_simp [hΩ_ne]; ring
      rw [h1, one_smul]
    have h0 := congr_arg (fun v : Vec4 => v 0) hPe0
    simpa [matAct4_apply, Fin.sum_univ_four, basisVec4_coord_cc] using h0
  have hP11_0 : P_W (z_s 0) 1 1 = 0 := by
    rcases hzs_block 0 h0_mem with
      ⟨_, _, hg10_0, hg20_0, hg31_0, hg32_0, _, _, _, _, _, _,
       _, hg30_0, hg33_0, _, _, _, _, _, _, _, _, _, _, hP22_0, _, _, htr0⟩
    have hP30_0 : P_W (z_s 0) 3 0 = 0 := by
      rcases modelShell_horizon_rainich_eval hr₂_pos hr₂_half ha₀ hσ_sign
        hVacW hflowT_g hflowZ_g hKZ_deriv hWit (z_s 0) hzs0_H2 with ⟨_, _, hTMK0, _, _⟩
      dsimp only at hTMK0; rw [hK_zs0] at hTMK0
      have h3 := congr_arg (fun v : Vec4 => v 3) hTMK0
      simp only [matAct4_apply, Fin.sum_univ_four, basisVec4_coord_cc,
        PiLp.smul_apply, smul_eq_mul] at h3
      norm_num at h3
      dsimp only [P_W]; unfold papapetrouProjPlus4 rainichProjPlus4
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      rw [h3]; norm_num
    have hdet0 : (g_W (z_s 0)).det ≠ 0 := hgW_det (z_s 0) hzs0_H2.1
    have hsym0 : (g_W (z_s 0)).IsSymm := (hVacW.lorentzian (z_s 0) hzs0_H2.1).isSymm
    have hsa0 : g_W (z_s 0) * P_W (z_s 0) = (P_W (z_s 0)).transpose * g_W (z_s 0) := by
      dsimp only [P_W]; unfold papapetrouProjPlus4 rainichProjPlus4 papapetrouStress4
      rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_add,
          Matrix.transpose_add, Matrix.add_mul,
          maxwellStressOp4_selfAdjoint hsym0 hdet0 (papapetrouForm4_transpose g_W modelShellT4 (z_s 0))]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.smul_mul, Matrix.one_mul]
    have hsa_30 := congr_fun (congr_fun hsa0 3) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      hg30_0, hg31_0, hg32_0, hg33_0, hg00_zs0, hg10_0, hg20_0, hP00_0, hP30_0] at hsa_30
    have h2sa_ne : 2 * s * a₀ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) (sq_pos_of_pos ha₀).ne'
    have hP33_0 : P_W (z_s 0) 3 3 = 1 := mul_right_cancel₀ h2sa_ne (by linarith only [hsa_30])
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, hP00_0, hP33_0, hP22_0] at htr0
    linarith only [htr0]
  have hP_entry_cont : ∀ a b : Fin 4,
      ContinuousOn (fun r : ℝ => P_W (z_s r) a b) (Ioo (-r_0) r_0) := fun a b =>
    (hPW_sm a b).continuousOn.comp hzs_cont.continuousOn fun r hr => (hzs_rad r hr).2.2.2
  have hP11_all : ∀ r ∈ Ioo (-r_0) r_0, P_W (z_s r) 1 1 = 0 := by
    intro r hr
    have h01 : ∀ t ∈ Ioo (-r_0) r_0, P_W (z_s t) 1 1 = 0 ∨ P_W (z_s t) 1 1 = 1 := by
      intro t ht
      rcases hzs_block t ht with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h11_t, _, _⟩
      exact h11_t
    rw [hidem_const (fun t => P_W (z_s t) 1 1) (hP_entry_cont 1 1) h01 r hr, hP11_0]
  have hP_mat_all : ∀ r ∈ Ioo (-r_0) r_0,
      P_W (z_s r) =
        !![(1 : ℝ), 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 1] := by
    have hP00_idem_all : ∀ t ∈ Ioo (-r_0) r_0,
        P_W (z_s t) 0 3 = 0 ∧ P_W (z_s t) 3 0 = 0 ∧
        P_W (z_s t) 3 3 = 2 - P_W (z_s t) 0 0 ∧
        (P_W (z_s t) 0 0 = 0 ∨ P_W (z_s t) 0 0 = 1) := by
      intro t ht
      rcases hzs_block t ht with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         hP01, hP02, hP10, hP20, hP31, hP32, hP13, hP23, _, _, hP22, _, hidem_t, htr_t⟩
      have ha_t := hP11_all t ht
      have h22_t : P_W (z_s t) 2 2 = 0 := by rw [hP22, ha_t]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, ha_t, h22_t] at htr_t
      have h33_t : P_W (z_s t) 3 3 = 2 - P_W (z_s t) 0 0 := by linarith only [htr_t]
      have h03_eq := congr_fun (congr_fun hidem_t 0) 3
      have h30_eq := congr_fun (congr_fun hidem_t 3) 0
      have h00_eq := congr_fun (congr_fun hidem_t 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_four,
        hP01, hP02, hP10, hP20, hP31, hP32, hP13, hP23, h33_t] at h03_eq h30_eq h00_eq
      have h03_z : P_W (z_s t) 0 3 = 0 := by nlinarith only [h03_eq]
      have h30_z : P_W (z_s t) 3 0 = 0 := by nlinarith only [h30_eq]
      rw [h03_z, h30_z] at h00_eq
      have hfac : P_W (z_s t) 0 0 * (P_W (z_s t) 0 0 - 1) = 0 := by nlinarith only [h00_eq]
      have h01_t : P_W (z_s t) 0 0 = 0 ∨ P_W (z_s t) 0 0 = 1 := by
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      exact ⟨h03_z, h30_z, h33_t, h01_t⟩
    intro r hr
    have hP00_r : P_W (z_s r) 0 0 = 1 := by
      rw [hidem_const (fun t => P_W (z_s t) 0 0) (hP_entry_cont 0 0)
        (fun t ht => (hP00_idem_all t ht).2.2.2) r hr, hP00_0]
    rcases hzs_block r hr with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       hP01, hP02, hP10, hP20, hP31, hP32, hP13, hP23, hP12, hP21, hP22, _, _, _⟩
    have ha_r := hP11_all r hr
    have h22_r : P_W (z_s r) 2 2 = 0 := by rw [hP22, ha_r]
    rcases hP00_idem_all r hr with ⟨h03_r, h30_r, h33_r, _⟩
    have h33_val : P_W (z_s r) 3 3 = 1 := by linarith only [h33_r, hP00_r]
    ext i j; revert i j
    refine forall_fin4_cc
      (forall_fin4_cc (by simp; exact hP00_r) (by simp; exact hP01)
        (by (conv_rhs => norm_num); exact hP02) (by (conv_rhs => norm_num); exact h03_r))
      (forall_fin4_cc (by simp; exact hP10) (by simp; exact ha_r)
        (by (conv_rhs => norm_num); exact hP12) (by (conv_rhs => norm_num); exact hP13))
      (forall_fin4_cc (by (conv_rhs => norm_num); exact hP20) (by (conv_rhs => norm_num); exact hP21)
        (by (conv_rhs => norm_num); exact h22_r) (by (conv_rhs => norm_num); exact hP23))
      (forall_fin4_cc (by (conv_rhs => norm_num); exact h30_r) (by (conv_rhs => norm_num); exact hP31)
        (by (conv_rhs => norm_num); exact hP32) (by (conv_rhs => norm_num); exact h33_val))
  -- Deduce `u_W (z_s r) = e₀`, `Q_W (z_s r) = g_W (z_s r) 0 0`, cubic bound, and `Ψ_u (z_s r) = 0`
  rcases exists_pos_rainich_subcollar hr₂_pos hr₂_half ha₀ hΩ_ne hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit with ⟨hflT_W, _, _⟩
  have hmain_r : ∀ r ∈ Ioo (-r_0) r_0,
      z_s r ∈ U₀ ∧
      P_W (z_s r) = !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧
      u_W (z_s r) = basisVec4 0 ∧
      Q_W (z_s r) = g_W (z_s r) 0 0 ∧
      |Q_W (z_s r) - (-2 * a₀ ^ 2 * r ^ 2)| ≤ 2 * a₀ ^ 2 * C_collar * |r| ^ 3 ∧
      Ψ_u (z_s r) = 0 := by
    intro r hr
    rcases hzs_rad r hr with ⟨h2r_pos, hsh_r, hrf_r, hmem0⟩
    have hmem2 : z_s r ∈ U₂ := hU₀_sub hmem0
    have hP_r := hP_mat_all r hr
    have hu_r : u_W (z_s r) = basisVec4 0 := by
      change matAct4 (P_W (z_s r)) (modelShellT4 (z_s r)) = basisVec4 0
      rw [hP_r]
      ext i; revert i; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [matAct4_apply, modelShellT4, basisVec4_coord_cc]
    have hQ_r : Q_W (z_s r) = g_W (z_s r) 0 0 := by
      change quadForm4 (g_W (z_s r)) (u_W (z_s r)) = g_W (z_s r) 0 0
      rw [hu_r]
      unfold quadForm4 bilinForm4
      simp [basisVec4_coord_cc]
    have hΨ_r : Ψ_u (z_s r) = 0 := by
      dsimp only [Ψ_u]; rw [hu_r]
      change pderiv4 0 Q_W (z_s r) = 0
      apply pderiv4_eq_of_hasDerivAt_line 0
        ((hQW_sm.contDiffAt (hOpenU₀.mem_nhds hmem0)).differentiableAt (by simp))
      have hev : (fun t : ℝ => Q_W (z_s r + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => Q_W (z_s r) :=
        Eventually.of_forall fun t => (hflT_W t (z_s r) hmem2).2.2.2.2.2
      exact (hasDerivAt_const (0 : ℝ) (Q_W (z_s r))).congr_of_eventuallyEq hev
    -- Cubic bound via `(g_W (z_s r))⁻¹ 3 3 = -g_W (z_s r) 0 0 / (4 * a₀ ^ 4)` and `hboost_norm`
    rcases hzs_block r hr with
      ⟨hg01, hg02, hg10, hg20, hg31, hg32, hg13, hg23, hg12, hg21, hg22, hg11_ne,
       hg03, hg30, hg33, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    let G := g_W (z_s r)
    have h2sa_ne : 2 * s * a₀ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) (sq_pos_of_pos ha₀).ne'
    let Ginv_exp : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(0 : ℝ), 0, 0, (2 * s * a₀ ^ 2)⁻¹;
         0, (G 1 1)⁻¹, 0, 0;
         0, 0, (G 1 1)⁻¹, 0;
         (2 * s * a₀ ^ 2)⁻¹, 0, 0, -G 0 0 / (4 * a₀ ^ 4)]
    have hG_mul : G * Ginv_exp = 1 := by
      ext i j; revert i j
      refine forall_fin4_cc (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_)
        (forall_fin4_cc ?_ ?_ ?_ ?_) (forall_fin4_cc ?_ ?_ ?_ ?_) <;>
        (simp only [Ginv_exp, G, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
           Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.empty_val',
           hg01, hg02, hg10, hg20, hg31, hg32, hg13, hg23, hg12, hg21, hg22, hg03, hg30, hg33];
         try (conv_lhs => norm_num); try (conv_rhs => norm_num);
         try (field_simp [h2sa_ne, hg11_ne, ha₀.ne', hs_ne]; try rw [hs_sq]; ring))
    have hGinv_eq : G⁻¹ = Ginv_exp := by
      have hGiG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr (hgW_det (z_s r) hmem2))
      calc G⁻¹ = G⁻¹ * (G * Ginv_exp) := by rw [hG_mul, Matrix.mul_one]
        _ = (G⁻¹ * G) * Ginv_exp := by rw [Matrix.mul_assoc]
        _ = Ginv_exp := by rw [hGiG, Matrix.one_mul]
    have hrf_sm := (contDiffOn_modelShell_fields hr₂_half ha₀).1
    have hrf_d : DifferentiableAt ℝ modelShellRfn4 (z_s r) :=
      (hrf_sm.contDiffAt (hOpenU₂.mem_nhds hmem2)).differentiableAt (by simp)
    have hpd_rf : ∀ μ : Fin 4, pderiv4 μ modelShellRfn4 (z_s r) = if μ = 3 then s else 0 := by
      intro μ; revert μ
      refine forall_fin4_cc ?_ ?_ ?_ ?_
      · apply pderiv4_eq_of_hasDerivAt_line 0 hrf_d
        have hev : (fun t : ℝ => modelShellRfn4 (z_s r + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => r := by
          refine Eventually.of_forall fun t => ?_
          dsimp only
          have hsp : spatialVec3 (z_s r + t • basisVec4 0) = spatialVec3 (z_s r) := by
            ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
              (dsimp only [spatialVec3]; simp only [mkVec3_coord_cc];
               rw [add_smul_basisVec4_coord_cc]; simp)
          unfold modelShellRfn4 shellRadius4; rw [hsp]; exact hrf_r
        simpa using (hasDerivAt_const (0 : ℝ) r).congr_of_eventuallyEq hev
      · apply pderiv4_eq_of_hasDerivAt_line 1 hrf_d
        have hev : (fun t : ℝ => modelShellRfn4 (z_s r + t • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => Real.sqrt (t ^ 2 + (2 + r) ^ 2) - 2 := by
          refine Eventually.of_forall fun t => ?_
          dsimp only
          unfold modelShellRfn4 shellRadius4
          congr 1
          rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
          congr 1
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialVec3,
            add_smul_basisVec4_coord_cc, z_s, mkShell4, PiLp.smul_apply, smul_eq_mul]
          norm_num
          calc ((2 + r) * s) ^ 2 = (2 + r) ^ 2 * s ^ 2 := by ring
            _ = (2 + r) ^ 2 := by rw [hs_sq, mul_one]
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + (2 + r) ^ 2) (0 : ℝ) (0 : ℝ) := by
          have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) (0 : ℝ) := by
            simpa using hasDerivAt_pow 2 (0 : ℝ)
          simpa using ht2.fun_add (hasDerivAt_const (0 : ℝ) ((2 + r) ^ 2))
        have hrt := (hsq.sqrt (by positivity)).fun_sub (hasDerivAt_const (0 : ℝ) (2 : ℝ))
        simpa using hrt.congr_of_eventuallyEq hev
      · apply pderiv4_eq_of_hasDerivAt_line 2 hrf_d
        have hev : (fun t : ℝ => modelShellRfn4 (z_s r + t • basisVec4 2)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => Real.sqrt (t ^ 2 + (2 + r) ^ 2) - 2 := by
          refine Eventually.of_forall fun t => ?_
          dsimp only
          unfold modelShellRfn4 shellRadius4
          congr 1
          rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
          congr 1
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialVec3,
            add_smul_basisVec4_coord_cc, z_s, mkShell4, PiLp.smul_apply, smul_eq_mul]
          norm_num
          calc ((2 + r) * s) ^ 2 = (2 + r) ^ 2 * s ^ 2 := by ring
            _ = (2 + r) ^ 2 := by rw [hs_sq, mul_one]
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + (2 + r) ^ 2) (0 : ℝ) (0 : ℝ) := by
          have ht2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) (0 : ℝ) := by
            simpa using hasDerivAt_pow 2 (0 : ℝ)
          simpa using ht2.fun_add (hasDerivAt_const (0 : ℝ) ((2 + r) ^ 2))
        have hrt := (hsq.sqrt (by positivity)).fun_sub (hasDerivAt_const (0 : ℝ) (2 : ℝ))
        simpa using hrt.congr_of_eventuallyEq hev
      · apply pderiv4_eq_of_hasDerivAt_line 3 hrf_d
        have hev : (fun t : ℝ => modelShellRfn4 (z_s r + t • basisVec4 3)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => r + s * t := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h2r_pos] with t ht
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          have hpos_t : 0 ≤ 2 + r + s * t := by
            have habs_st : |s * t| = |t| := by
              rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
            linarith [neg_abs_le (s * t), habs_st, ht]
          unfold modelShellRfn4 shellRadius4
          have hsq : ‖spatialVec3 (z_s r + t • basisVec4 3)‖ ^ 2 = (2 + r + s * t) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialVec3,
              add_smul_basisVec4_coord_cc, z_s, mkShell4, PiLp.smul_apply, smul_eq_mul]
            norm_num
            calc ((2 + r) * s + t) ^ 2
                = (2 + r) ^ 2 * s ^ 2 + 2 * (2 + r) * s * t + t ^ 2 * 1 := by ring
              _ = (2 + r) ^ 2 * 1 + 2 * (2 + r) * s * t + t ^ 2 * s ^ 2 := by rw [hs_sq]
              _ = (2 + r + s * t) ^ 2 := by ring
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hpos_t]
          ring
        have hlin : HasDerivAt (fun t : ℝ => r + s * t) s (0 : ℝ) := by
          have h1 := (hasDerivAt_const (0 : ℝ) r).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul s)
          simpa using h1
        simpa using hlin.congr_of_eventuallyEq hev
    have hgrad_r : gradNormSq4 g_W modelShellRfn4 (z_s r) = -Q_W (z_s r) / (4 * a₀ ^ 4) := by
      unfold gradNormSq4
      simp_rw [hpd_rf]
      change ∑ μ : Fin 4, ∑ ν : Fin 4, G⁻¹ μ ν * _ * _ = _
      rw [hGinv_eq]
      simp only [Ginv_exp, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val']
      norm_num
      rw [hQ_r]
      change (-G 0 0 / (4 * a₀ ^ 4)) * s * s = -G 0 0 / (4 * a₀ ^ 4)
      calc (-G 0 0 / (4 * a₀ ^ 4)) * s * s = (-G 0 0 / (4 * a₀ ^ 4)) * s ^ 2 := by ring
        _ = -G 0 0 / (4 * a₀ ^ 4) := by rw [hs_sq, mul_one]
    have hΓ_r : modelShellGamma4 a₀ (z_s r) = 2 * a₀ ^ 2 := by
      unfold modelShellGamma4
      have hsp : radProjS2 (spatialVec3 (z_s r)) = q_s := by
        dsimp only [z_s]; rw [spatialVec3_mkShell4]
        unfold radProjS2
        rw [norm_smul, hqs_norm, mul_one, Real.norm_of_nonneg h2r_pos.le, smul_smul,
            inv_mul_cancel₀ h2r_pos.ne', one_smul]
      rw [hsp]; dsimp only [q_s]; rw [mkVec3_two, hs_sq]; ring
    have hbn := hboost_norm (z_s r) hmem2
    rw [hΓ_r, hgrad_r, hrf_r] at hbn
    have hcub : |Q_W (z_s r) - (-2 * a₀ ^ 2 * r ^ 2)| ≤ 2 * a₀ ^ 2 * C_collar * |r| ^ 3 := by
      have ha2_pos : 0 < 2 * a₀ ^ 2 := by positivity
      have hrew : Q_W (z_s r) - (-2 * a₀ ^ 2 * r ^ 2) =
          -(2 * a₀ ^ 2) * (2 * a₀ ^ 2 * (-Q_W (z_s r) / (4 * a₀ ^ 4)) - r ^ 2) := by
        field_simp [ha₀.ne']; ring
      rw [hrew, abs_mul, abs_neg, abs_of_pos ha2_pos]
      calc 2 * a₀ ^ 2 * |2 * a₀ ^ 2 * (-Q_W (z_s r) / (4 * a₀ ^ 4)) - r ^ 2|
          ≤ 2 * a₀ ^ 2 * (C_collar * |r| ^ 3) :=
            mul_le_mul_of_nonneg_left hbn ha2_pos.le
        _ = 2 * a₀ ^ 2 * C_collar * |r| ^ 3 := by ring
    exact ⟨hmem0, hP_r, hu_r, hQ_r, hcub, hΨ_r⟩
  -- Positive-definiteness of `g_W (z_s 0)` on `{v : Vec4 | v 0 = 0 ∧ v 3 = 0}` via `hNHEK`
  have hpos_perp : ∀ v : Vec4, v 0 = 0 → v 3 = 0 →
      (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W (z_s 0)) v :=
    modelShell_axis_pole_pos_perp hr₂_pos hs hNHEK
  rcases hzs_block 0 h0_mem with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hg03_0, _, hg33_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨hmain_r, hg00_zs0, hg03_0, hg33_0, hpos_perp⟩

/-- Complete Papapetrou–Rainich collar calibration on a subcollar `modelShellCollar4 r_0`
(`0 < r_0 ≤ r₂ / 2`), packaging positivity, smoothness, `modelShellFlowT4` slice invariance,
exact axis-pole values, and uniform off-axis Taylor limits of `Q_W`, `r⁻¹ • dQ_W`, and `Ψ_u / r³`
as `z → z_s(0)` (`z 0 = 0`, `modelShellRfn4 z ≠ 0`). -/
lemma modelShell_rainich_collar_calibration
    {g_W A_aux_W : Sym2Field4} {Ω_rot a₀ r₂ C_collar σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar) :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ r₂ / 2 ∧
      let U₀ := modelShellCollar4 r_0
      let P_W := papapetrouProjPlus4 g_W modelShellT4
      let u_W := papapetrouProjVec4 g_W modelShellT4
      let Q_W := papapetrouNormScalar4 g_W modelShellT4
      let Ψ_u : Vec4 → ℝ := fun z => fderiv ℝ Q_W z (u_W z)
      (∀ z ∈ U₀,
        Ω_rot ^ 4 ≤ (1 / 4 : ℝ) * Matrix.trace
          (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z)) ∧
      (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P_W z a b) U₀) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) u_W U₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q_W U₀ ∧
      (∀ z ∈ U₀,
        let zb := mkShell4 0 (spatialVec3 z)
        zb ∈ U₀ ∧
        g_W z = g_W zb ∧
        papapetrouMixed4 g_W modelShellT4 z = papapetrouMixed4 g_W modelShellT4 zb ∧
        papapetrouStress4 g_W modelShellT4 z = papapetrouStress4 g_W modelShellT4 zb ∧
        papapetrouMu4 g_W modelShellT4 z = papapetrouMu4 g_W modelShellT4 zb ∧
        P_W z = P_W zb ∧
        u_W z = u_W zb ∧
        Q_W z = Q_W zb ∧
        fderiv ℝ Q_W z = fderiv ℝ Q_W zb) ∧
      (∀ s : ℝ, (s = 1 ∨ s = -1) →
        let p_s := mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s)
        P_W p_s = !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧
        u_W p_s = basisVec4 0 ∧
        g_W p_s 0 0 = 0 ∧
        g_W p_s 0 3 = 2 * s * a₀ ^ 2 ∧
        g_W p_s 3 3 = 0 ∧
        (∀ v : Vec4, v 0 = 0 → v 3 = 0 →
          (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W p_s) v) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ z ∈ U₀, z 0 = 0 → modelShellRfn4 z ≠ 0 → ‖z - p_s‖ < δ →
          |Q_W z / (modelShellRfn4 z) ^ 2 - (-2 * a₀ ^ 2)| < ε ∧
          (∀ μ : Fin 4,
            |(modelShellRfn4 z)⁻¹ * pderiv4 μ Q_W z -
              (-4 * s * a₀ ^ 2 * (if μ = 3 then 1 else 0))| < ε) ∧
          |Ψ_u z / (modelShellRfn4 z) ^ 3| < ε)) := by
  rcases exists_pos_rainich_subcollar hr₂_pos hr₂_half ha₀ hΩ_ne hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit with ⟨hflT_W, _, r_0, hr₀_pos, hr₀_le, htr_pos⟩
  refine ⟨r_0, hr₀_pos, hr₀_le, ?_⟩
  intro U₀ P_W u_W Q_W Ψ_u
  let U₂ := modelShellCollar4 r₂
  let H₀ := modelShellHorizon4 r_0
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hr₀_half : r_0 ≤ 1 / 2 := le_trans hr₀_le_r2 hr₂_half
  have hU₀_sub : U₀ ⊆ U₂ := modelShellCollar4_mono hr₀_le_r2
  have hH₀_sub : H₀ ⊆ U₀ := fun _ hz => hz.1
  have hOpenU₂ := isOpen_modelShellCollar4 r₂
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  have hgW_det : ∀ x ∈ U₂, (g_W x).det ≠ 0 :=
    fun x hx => (hVacW.lorentzian x hx).det_neg.ne
  have hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellT4 U₂ := contDiffOn_const
  have hΩ4_pos : 0 < Ω_rot ^ 4 := by
    have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
    positivity
  have hpap_W := contDiffOn_papapetrou_fields hOpenU₂ hVacW.smooth hgW_det hT_sm
  rcases hpap_W.2.2 hU₀_sub (fun z hz => lt_of_lt_of_le hΩ4_pos (htr_pos z hz)) with
    ⟨hμW_sm, hPW_sm, huW_sm, hQW_sm⟩
  have hΨu_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_u U₀ := by
    have hfn : Ψ_u = fun z => ∑ μ : Fin 4, u_W z μ * pderiv4 μ Q_W z := by
      ext z
      by_cases hz : z ∈ U₀
      · have hd : DifferentiableAt ℝ Q_W z :=
          (hQW_sm.contDiffAt (hOpenU₀.mem_nhds hz)).differentiableAt (by simp)
        dsimp only [Ψ_u]
        have hv : u_W z = ∑ μ : Fin 4, (u_W z μ) • basisVec4 μ := vec4_eq_sum_basis (u_W z)
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      · unfold pderiv4
        have hv : u_W z = ∑ μ : Fin 4, (u_W z μ) • basisVec4 μ := vec4_eq_sum_basis (u_W z)
        dsimp only [Ψ_u]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_smul, smul_eq_mul]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn huW_sm).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm μ)
  -- `modelShellFlowT4`-slice invariance on `U₀`
  have hslice_inv : ∀ z ∈ U₀,
      let zb := mkShell4 0 (spatialVec3 z)
      zb ∈ U₀ ∧ g_W z = g_W zb ∧
      papapetrouMixed4 g_W modelShellT4 z = papapetrouMixed4 g_W modelShellT4 zb ∧
      papapetrouStress4 g_W modelShellT4 z = papapetrouStress4 g_W modelShellT4 zb ∧
      papapetrouMu4 g_W modelShellT4 z = papapetrouMu4 g_W modelShellT4 zb ∧
      P_W z = P_W zb ∧ u_W z = u_W zb ∧ Q_W z = Q_W zb ∧
      fderiv ℝ Q_W z = fderiv ℝ Q_W zb := by
    intro z hz zb
    have hzb_mem : zb ∈ U₀ := by
      change |‖spatialVec3 (mkShell4 0 (spatialVec3 z))‖ - 2| < r_0
      rw [spatialVec3_mkShell4]; exact hz
    have hfl_eq : modelShellFlowT4 (z 0) zb = z := by
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        simp [zb, modelShellFlowT4, mkShell4, spatialVec3, basisVec4]
    have hzb_U2 : zb ∈ U₂ := hU₀_sub hzb_mem
    have hg_eq : g_W z = g_W zb := by
      conv_lhs => rw [← hfl_eq]; exact hflowT_g (z 0) zb hzb_U2
    rcases hflT_W (z 0) zb hzb_U2 with ⟨hM, hTM, hμ, hP, hu, hQ⟩
    rw [hfl_eq] at hM hTM hμ hP hu hQ
    have hfd_eq : fderiv ℝ Q_W z = fderiv ℝ Q_W zb := by
      have hpd_eq : ∀ μ : Fin 4, pderiv4 μ Q_W z = pderiv4 μ Q_W zb := by
        intro μ
        have hdz : DifferentiableAt ℝ Q_W z :=
          (hQW_sm.contDiffAt (hOpenU₀.mem_nhds hz)).differentiableAt (by simp)
        have hdzb : DifferentiableAt ℝ Q_W zb :=
          (hQW_sm.contDiffAt (hOpenU₀.mem_nhds hzb_mem)).differentiableAt (by simp)
        apply pderiv4_eq_of_hasDerivAt_line μ hdz
        have hline_zb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), zb + t • basisVec4 μ ∈ U₀ := by
          have hc : ContinuousAt (fun t : ℝ => zb + t • basisVec4 μ) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have h0 : zb + (0 : ℝ) • basisVec4 μ ∈ U₀ := by simpa using hzb_mem
          exact hc.eventually (hOpenU₀.mem_nhds h0)
        have hev : (fun t : ℝ => Q_W (z + t • basisVec4 μ)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => Q_W (zb + t • basisVec4 μ) := by
          filter_upwards [hline_zb] with t ht
          have hsh : z + t • basisVec4 μ = modelShellFlowT4 (z 0) (zb + t • basisVec4 μ) := by
            conv_lhs => rw [← hfl_eq]
            unfold modelShellFlowT4
            ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hsh]
          exact (hflT_W (z 0) (zb + t • basisVec4 μ) (hU₀_sub ht)).2.2.2.2.2
        exact (hasDerivAt_line_pderiv4 hdzb μ).congr_of_eventuallyEq hev
      ext v
      rw [vec4_eq_sum_basis v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact congr_arg (v μ * ·) (hpd_eq μ)
    exact ⟨hzb_mem, hg_eq, hM, hTM, hμ, hP, hu, hQ, hfd_eq⟩
  -- Smooth radial vector field `e_r(z) = mkShell4 0 (radProjS2 (spatialVec3 z))` and radial derivative `D_r`
  let e_r : Vec4 → Vec4 := fun z => mkShell4 0 (radProjS2 (spatialVec3 z))
  let D_r : (Vec4 → ℝ) → Vec4 → ℝ := fun F z => ∑ μ : Fin 4, e_r z μ * pderiv4 μ F z
  have her_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => e_r z μ) U₀ := by
    have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => radProjS2 (spatialVec3 z)) U₀ :=
      contDiffOn_radProjS2_spatialVec3 fun z hz =>
        (modelShellCollar4_radius_bounds hr₀_half hz).2.2.1
    intro μ; revert μ
    refine forall_fin4_cc contDiffOn_const ?_ ?_ ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hrad_sm
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hrad_sm
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hrad_sm
  have hDr_sm : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F U₀ →
      ContDiffOn ℝ (⊤ : ℕ∞) (D_r F) U₀ := by
    intro F hF
    exact ContDiffOn.sum fun μ _ => (her_sm μ).mul (contDiffOn_pderiv4_of_isOpen hOpenU₀ hF μ)
  -- Along any radial ray `γ(t) = π_H z + t • e_r z` (`z ∈ U₀`, `|t| < r_0`), `HasDerivAt (F ∘ γ) (D_r F (γ t)) t`
  let π_H : Vec4 → Vec4 := fun z => mkShell4 (z 0) ((2 : ℝ) • radProjS2 (spatialVec3 z))
  have hray_props : ∀ z ∈ U₀,
      π_H z ∈ H₀ ∧
      π_H z + (modelShellRfn4 z) • e_r z = z ∧
      (∀ t : ℝ, |t| < r_0 → π_H z + t • e_r z ∈ U₀ ∧ e_r (π_H z + t • e_r z) = e_r z) := by
    intro z hz
    have hnz : spatialVec3 z ≠ 0 := (modelShellCollar4_radius_bounds hr₀_half hz).2.2.1
    let q := radProjS2 (spatialVec3 z)
    have hq_norm : ‖q‖ = 1 := radProjS2_mem_unitSphere2 hnz
    have hπ_sh : shellRadius4 (π_H z) = 2 := by
      unfold shellRadius4; dsimp only [π_H]
      rw [spatialVec3_mkShell4, norm_smul, hq_norm, mul_one,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hπ_H0 : π_H z ∈ H₀ :=
      ⟨by change |shellRadius4 (π_H z) - 2| < r_0; rw [hπ_sh]; simpa using hr₀_pos,
       by unfold modelShellRfn4; linarith [hπ_sh]⟩
    have hsp_eq : (2 + modelShellRfn4 z) • q = spatialVec3 z := by
      have h1 : 2 + modelShellRfn4 z = ‖spatialVec3 z‖ := by
        unfold modelShellRfn4 shellRadius4; ring
      rw [h1]; dsimp only [q]; unfold radProjS2
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnz), one_smul]
    have hsum_z : π_H z + (modelShellRfn4 z) • e_r z = z := by
      have hc0 := congr_arg (fun v : Vec3 => v 0) hsp_eq
      have hc1 := congr_arg (fun v : Vec3 => v 1) hsp_eq
      have hc2 := congr_arg (fun v : Vec3 => v 2) hsp_eq
      have hsp0 : (spatialVec3 z) 0 = z 1 := rfl
      have hsp1 : (spatialVec3 z) 1 = z 2 := rfl
      have hsp2 : (spatialVec3 z) 2 = z 3 := rfl
      rw [hsp0] at hc0; rw [hsp1] at hc1; rw [hsp2] at hc2
      dsimp only [q] at hc0 hc1 hc2
      simp only [PiLp.smul_apply, smul_eq_mul] at hc0 hc1 hc2
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        (dsimp only [π_H, e_r];
         simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkShell4_zero,
           mkShell4_one, mkShell4_two, mkShell4_three];
         linarith only [hc0, hc1, hc2])
    have hray_t : ∀ t : ℝ, |t| < r_0 →
        π_H z + t • e_r z ∈ U₀ ∧ e_r (π_H z + t • e_r z) = e_r z := by
      intro t ht
      have h2t : 0 < 2 + t := by linarith [(abs_lt.mp ht).1, hr₀_half]
      have hsp_t : spatialVec3 (π_H z + t • e_r z) = (2 + t) • q := by
        ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
          (simp only [spatialVec3, π_H, e_r, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
             mkShell4_one, mkShell4_two, mkShell4_three, mkVec3_zero, mkVec3_one, mkVec3_two];
           ring)
      have hsh_t : shellRadius4 (π_H z + t • e_r z) = 2 + t := by
        unfold shellRadius4; rw [hsp_t, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg h2t.le]
      have hmem_t : π_H z + t • e_r z ∈ U₀ := by
        change |shellRadius4 (π_H z + t • e_r z) - 2| < r_0
        rw [hsh_t]; simpa using ht
      have her_t : e_r (π_H z + t • e_r z) = e_r z := by
        have hrad_t : radProjS2 (spatialVec3 (π_H z + t • e_r z)) = q := by
          rw [hsp_t]; unfold radProjS2
          rw [norm_smul, hq_norm, mul_one, Real.norm_of_nonneg h2t.le, smul_smul,
              inv_mul_cancel₀ h2t.ne', one_smul]
        dsimp only [e_r]; rw [hrad_t]
      exact ⟨hmem_t, her_t⟩
    exact ⟨hπ_H0, hsum_z, hray_t⟩
  have hray_hasDeriv : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F U₀ →
      ∀ z ∈ U₀, ∀ t : ℝ, |t| < r_0 →
        HasDerivAt (fun s : ℝ => F (π_H z + s • e_r z)) (D_r F (π_H z + t • e_r z)) t := by
    intro F hF z hz t ht
    rcases (hray_props z hz).2.2 t ht with ⟨hmem_t, her_t⟩
    have hdF : DifferentiableAt ℝ F (π_H z + t • e_r z) :=
      (hF.contDiffAt (hOpenU₀.mem_nhds hmem_t)).differentiableAt (by simp)
    have hlin : HasDerivAt (fun s : ℝ => π_H z + s • e_r z) (e_r z) t := by
      have h1 := (hasDerivAt_const t (π_H z)).fun_add ((hasDerivAt_id t).smul_const (e_r z))
      simpa using h1
    have hc := hdF.hasFDerivAt.comp_hasDerivAt t hlin
    have hfd_eq : fderiv ℝ F (π_H z + t • e_r z) (e_r z) = D_r F (π_H z + t • e_r z) := by
      dsimp only [D_r]
      rw [her_t]
      have hv : e_r z = ∑ μ : Fin 4, (e_r z μ) • basisVec4 μ := vec4_eq_sum_basis (e_r z)
      rw [congr_arg (fderiv ℝ F (π_H z + t • e_r z)) hv, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    rwa [hfd_eq] at hc
  -- Extend horizon vanishing of `Q_W`, `pderiv4 μ Q_W`, `D_r Q_W`, `Ψ_u`, `D_r Ψ_u`, `D_r (D_r Ψ_u)` to all `H₀`
  have hjets_np := modelNonpole_horizon_Q_and_Psi_jets hr₂_pos hr₂_half ha₀ hΩ_ne
    hr₀_pos hr₀_le hσ_sign hVacW hflowT_g hflowZ_g hKZ_deriv hWit htr_pos
  have hnp₀ := modelNonpoleChart4_properties hr₀_pos hr₀_half
  have hcols₀ := modelNonpoleChart4_surj_and_columns hr₀_pos hr₀_half ha₀
  have hQW_H0 : ∀ z ∈ H₀, Q_W z = 0 :=
    modelShellHorizon_eq_zero_of_nonpole hr₀_pos (hQW_sm.continuousOn.mono hH₀_sub)
      fun z hz hy => by
        rcases hcols₀.1 z hz.1 hy with ⟨w, hw, hχw⟩
        have hw1 : w 1 = 0 := by rw [← (hnp₀.2.2 w hw).1, hχw, hz.2]
        rw [← hχw]; exact (hjets_np w hw hw1).1
  have hpdQW_H0 : ∀ μ : Fin 4, ∀ z ∈ H₀, pderiv4 μ Q_W z = 0 := fun μ =>
    modelShellHorizon_eq_zero_of_nonpole hr₀_pos
      ((contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm μ).continuousOn.mono hH₀_sub)
      fun z hz hy => by
        rcases hcols₀.1 z hz.1 hy with ⟨w, hw, hχw⟩
        have hw1 : w 1 = 0 := by rw [← (hnp₀.2.2 w hw).1, hχw, hz.2]
        rw [← hχw]; exact (hjets_np w hw hw1).2.1 μ
  have hDrQW_H0 : ∀ z ∈ H₀, D_r Q_W z = 0 := by
    intro z hz; dsimp only [D_r]; simp_rw [hpdQW_H0 _ z hz, mul_zero, Finset.sum_const_zero]
  -- Non-pole relation `pderiv4 1 (F ∘ χ) (w + r • e₁) = D_r F (χ (w + r • e₁))`
  have hDr_comp_χ : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F U₀ →
      ∀ w ∈ modelNonpoleBox4 r_0, w 1 = 0 →
        ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
          pderiv4 1 (fun u => F (modelNonpoleChart4 u)) (w + r • basisVec4 1) =
            D_r F (modelNonpoleChart4 (w + r • basisVec4 1)) := by
    intro F hF w hw hw1
    have hOpenB₀ := isOpen_modelNonpoleBox4 r_0
    have hline : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), w + r • basisVec4 1 ∈ modelNonpoleBox4 r_0 ∧ |r| < r_0 := by
      have hc : ContinuousAt (fun r : ℝ => w + r • basisVec4 1) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • basisVec4 1 ∈ modelNonpoleBox4 r_0 := by simpa using hw
      filter_upwards [hc.eventually (hOpenB₀.mem_nhds h0),
        Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with r hrB hr_ball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr_ball
      exact ⟨hrB, hr_ball⟩
    filter_upwards [hline] with r ⟨hrB, hr_abs⟩
    let z0 := modelNonpoleChart4 w
    have hz0_U0 : z0 ∈ U₀ := hnp₀.2.1 hw
    have hray_eq : ∀ s : ℝ, modelNonpoleChart4 (w + s • basisVec4 1) = π_H z0 + s • e_r z0 := by
      intro s
      have hsp_w : radProjS2 (spatialVec3 z0) = sphereChart2 (w 2) (w 3) := (hnp₀.2.2 w hw).2.1
      have hz0_0 : z0 0 = w 0 := rfl
      ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        (dsimp only [π_H, e_r];
         rw [hsp_w, hz0_0];
         dsimp only [modelNonpoleChart4];
         simp only [hw1, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
           basisVec4_coord_cc, mkShell4_zero, mkShell4_one, mkShell4_two, mkShell4_three];
         norm_num;
         try ring)
    have hd1 : HasDerivAt (fun s : ℝ => F (modelNonpoleChart4 (w + (r + s) • basisVec4 1)))
        (pderiv4 1 (fun u => F (modelNonpoleChart4 u)) (w + r • basisVec4 1)) (0 : ℝ) := by
      have hadd : ∀ s : ℝ, w + (r + s) • basisVec4 1 = (w + r • basisVec4 1) + s • basisVec4 1 :=
        fun s => by rw [add_smul, add_assoc]
      simp_rw [hadd]
      exact hasDerivAt_line_pderiv4 (((hF.comp hnp₀.1 hnp₀.2.1).contDiffAt
        (hOpenB₀.mem_nhds hrB)).differentiableAt (by simp)) 1
    have hd2 : HasDerivAt (fun s : ℝ => F (modelNonpoleChart4 (w + (r + s) • basisVec4 1)))
        (D_r F (modelNonpoleChart4 (w + r • basisVec4 1))) (0 : ℝ) := by
      simp_rw [hray_eq]
      have hc := (hray_hasDeriv hF z0 hz0_U0 (r + 0) (by simpa using hr_abs)).comp (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) r).fun_add (hasDerivAt_id (0 : ℝ)))
      have hfn : ((fun s => F (π_H z0 + s • e_r z0)) ∘ fun s => r + s) =
          fun s : ℝ => F (π_H z0 + (r + s) • e_r z0) := rfl
      have hdv : D_r F (π_H z0 + (r + 0) • e_r z0) * ((0 : ℝ) + 1) =
          D_r F (π_H z0 + r • e_r z0) := by
        rw [add_zero, zero_add, mul_one]
      rwa [hfn, hdv] at hc
    exact hd1.unique hd2
  have hΨ_H0 : ∀ z ∈ H₀, Ψ_u z = 0 :=
    modelShellHorizon_eq_zero_of_nonpole hr₀_pos (hΨu_sm.continuousOn.mono hH₀_sub)
      fun z hz hy => by
        rcases hcols₀.1 z hz.1 hy with ⟨w, hw, hχw⟩
        have hw1 : w 1 = 0 := by rw [← (hnp₀.2.2 w hw).1, hχw, hz.2]
        rw [← hχw]; exact (hjets_np w hw hw1).2.2.1
  have hDrΨ_H0 : ∀ z ∈ H₀, D_r Ψ_u z = 0 :=
    modelShellHorizon_eq_zero_of_nonpole hr₀_pos ((hDr_sm hΨu_sm).continuousOn.mono hH₀_sub)
      fun z hz hy => by
        rcases hcols₀.1 z hz.1 hy with ⟨w, hw, hχw⟩
        have hw1 : w 1 = 0 := by rw [← (hnp₀.2.2 w hw).1, hχw, hz.2]
        have hev := Filter.Eventually.self_of_nhds (hDr_comp_χ hΨu_sm w hw hw1)
        simp only [zero_smul, add_zero, hχw] at hev
        rw [← hev]; exact (hjets_np w hw hw1).2.2.2.1
  have hDr2Ψ_H0 : ∀ z ∈ H₀, D_r (D_r Ψ_u) z = 0 :=
    modelShellHorizon_eq_zero_of_nonpole hr₀_pos
      ((hDr_sm (hDr_sm hΨu_sm)).continuousOn.mono hH₀_sub)
      fun z hz hy => by
        rcases hcols₀.1 z hz.1 hy with ⟨w, hw, hχw⟩
        have hw1 : w 1 = 0 := by rw [← (hnp₀.2.2 w hw).1, hχw, hz.2]
        have hOpenB₀ := isOpen_modelNonpoleBox4 r_0
        have hev1 : (fun r : ℝ => pderiv4 1 (fun u => Ψ_u (modelNonpoleChart4 u)) (w + r • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
            fun r : ℝ => D_r Ψ_u (modelNonpoleChart4 (w + r • basisVec4 1)) :=
          hDr_comp_χ hΨu_sm w hw hw1
        have hev2 := Filter.Eventually.self_of_nhds (hDr_comp_χ (hDr_sm hΨu_sm) w hw hw1)
        simp only [zero_smul, add_zero, hχw] at hev2
        rw [← hev2]
        have hd_lhs : HasDerivAt
            (fun r : ℝ => pderiv4 1 (fun u => Ψ_u (modelNonpoleChart4 u)) (w + r • basisVec4 1))
            (pderiv4 1 (pderiv4 1 (fun u => Ψ_u (modelNonpoleChart4 u))) w) (0 : ℝ) :=
          hasDerivAt_line_pderiv4
            (((contDiffOn_pderiv4_of_isOpen hOpenB₀ (hΨu_sm.comp hnp₀.1 hnp₀.2.1) 1).contDiffAt
              (hOpenB₀.mem_nhds hw)).differentiableAt (by simp)) 1
        have hd_rhs : HasDerivAt
            (fun r : ℝ => D_r Ψ_u (modelNonpoleChart4 (w + r • basisVec4 1)))
            (pderiv4 1 (fun u => D_r Ψ_u (modelNonpoleChart4 u)) w) (0 : ℝ) :=
          hasDerivAt_line_pderiv4
            ((((hDr_sm hΨu_sm).comp hnp₀.1 hnp₀.2.1).contDiffAt
              (hOpenB₀.mem_nhds hw)).differentiableAt (by simp)) 1
        rw [← (hd_lhs.congr_of_eventuallyEq hev1.symm).unique hd_rhs]
        exact (hjets_np w hw hw1).2.2.2.2
  -- Assemble the output, proving the uniform off-axis Taylor limits at both poles `s ∈ {1, -1}`
  refine ⟨htr_pos, hPW_sm, huW_sm, hQW_sm, hslice_inv, ?_⟩
  intro s hs p_s
  have hpole := modelShell_axis_pole_rainich_eval hr₂_pos hr₂_half ha₀ hΩ_ne
    hr₀_pos hr₀_le hσ_sign hVacW hflowT_g hflowZ_g hKZ_deriv hWit htr_pos hs
  let z_s : ℝ → Vec4 := fun r => mkShell4 0 ((2 + r) • mkVec3 0 0 s)
  have hps_eq : z_s 0 = p_s := by dsimp only [z_s, p_s]; norm_num
  have hps_raw : mkShell4 0 ((2 + (0 : ℝ)) • mkVec3 0 0 s) = p_s := hps_eq
  have h0_mem : (0 : ℝ) ∈ Ioo (-r_0) r_0 := ⟨by linarith, hr₀_pos⟩
  rcases hpole.1 0 h0_mem with ⟨hps_U0, hP_ps, hu_ps, _, _, _⟩
  dsimp only at hps_U0 hP_ps hu_ps
  rw [hps_raw] at hps_U0 hP_ps hu_ps
  have hg00_ps : g_W p_s 0 0 = 0 := by rw [← hps_raw]; exact hpole.2.1
  have hg03_ps : g_W p_s 0 3 = 2 * s * a₀ ^ 2 := by rw [← hps_raw]; exact hpole.2.2.1
  have hg33_ps : g_W p_s 3 3 = 0 := by rw [← hps_raw]; exact hpole.2.2.2.1
  have hperp_ps : ∀ v : Vec4, v 0 = 0 → v 3 = 0 →
      (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W p_s) v := by
    rw [← hps_raw]; exact hpole.2.2.2.2
  refine ⟨hP_ps, hu_ps, hg00_ps, hg03_ps, hg33_ps, hperp_ps, ?_⟩
  -- Evaluate `(D_r (D_r Q_W)) p_s = -4 * a₀ ^ 2`, `(D_r (pderiv4 μ Q_W)) p_s`, and `(D_r^[3] Ψ_u) p_s = 0`
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hπ_ps : π_H p_s = p_s ∧ e_r p_s = s • basisVec4 3 := by
    have hsp_ps : radProjS2 (spatialVec3 p_s) = mkVec3 0 0 s := by
      dsimp only [p_s]; rw [spatialVec3_mkShell4]
      unfold radProjS2
      have hn : ‖mkVec3 0 0 s‖ = 1 := by
        have h1 : ‖mkVec3 0 0 s‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three, hs_sq]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_smul]
      norm_num
    refine ⟨?_, ?_⟩
    · dsimp only [π_H]; rw [hsp_ps]; rfl
    · ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
        (dsimp only [e_r]; rw [hsp_ps]; simp [mkShell4, basisVec4])
  have hzs_ray : ∀ r : ℝ, z_s r = π_H p_s + r • e_r p_s := by
    intro r
    rw [hπ_ps.1, hπ_ps.2]
    ext μ; revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
      (dsimp only [z_s, p_s]; simp [mkShell4, basisVec4]; try ring)
  have hDr2Q_ps : D_r (D_r Q_W) p_s = -4 * a₀ ^ 2 := by
    let L₂ := D_r (D_r Q_W) p_s
    -- By continuity of `D_r (D_r Q_W)` at `p_s` and 2nd-order MVT along `z_s r`, `Q_W (z_s r) / r ^ 2 → L₂ / 2`
    -- while cubic bound gives `Q_W (z_s r) / r ^ 2 → -2 * a₀ ^ 2`!
    by_contra hne
    let ε₀ := |L₂ / 2 - (-2 * a₀ ^ 2)| / 3
    have hε₀_pos : 0 < ε₀ := by
      dsimp only [ε₀]
      have : L₂ / 2 - (-2 * a₀ ^ 2) ≠ 0 := by intro h0; apply hne; linarith
      positivity
    have hc_at : ContinuousAt (D_r (D_r Q_W)) p_s :=
      (hDr_sm (hDr_sm hQW_sm)).continuousOn.continuousAt (hOpenU₀.mem_nhds hps_U0)
    rcases Metric.continuousAt_iff.mp hc_at ε₀ hε₀_pos with ⟨δ₁, hδ₁_pos, hδ₁_bd⟩
    let r_test := min (r_0 / 2) (min (δ₁ / 2) (ε₀ / (2 * a₀ ^ 2 * C_collar + 1)))
    have hr_pos : 0 < r_test := by
      have hC_nn : 0 < 2 * a₀ ^ 2 * C_collar + 1 := by
        rcases hWit.witness with ⟨_, _, _, _, _, _, hCc, _⟩
        positivity
      dsimp only [r_test]; positivity
    have hr_lt_r0 : r_test < r_0 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr_Ioo : r_test ∈ Ioo (-r_0) r_0 := ⟨by linarith, hr_lt_r0⟩
    have hnorm_er : ‖e_r p_s‖ = 1 := by
      rw [hπ_ps.2, norm_smul, Real.norm_eq_abs,
          show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
      have h1 : ‖basisVec4 3‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [basisVec4_coord_cc]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
    have hd2_bd : ∀ t ∈ Icc (-|r_test|) |r_test|,
        |D_r (D_r Q_W) (π_H p_s + t • e_r p_s) - L₂| ≤ 2 * ε₀ := by
      intro t ht
      have ht_abs : |t| ≤ r_test := by rw [abs_of_pos hr_pos] at ht; exact abs_le.mpr ht
      have ht_lt_r0 : |t| < r_0 := lt_of_le_of_lt ht_abs hr_lt_r0
      have hdist : dist (π_H p_s + t • e_r p_s) p_s < δ₁ := by
        rw [hπ_ps.1, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm_er, mul_one,
            Real.norm_eq_abs]
        have hr_le_d : r_test ≤ δ₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith only [ht_abs, hr_le_d, hδ₁_pos]
      have hb := hδ₁_bd hdist
      rw [Real.dist_eq] at hb
      linarith only [hb, hε₀_pos]
    have hd1_bd : ∀ t ∈ Icc (-|r_test|) |r_test|,
        |D_r Q_W (π_H p_s + t • e_r p_s) - L₂ * t| ≤ 2 * ε₀ * |t| ^ 1 := by
      intro t ht
      have ht_abs : |t| ≤ |r_test| := abs_le.mpr ht
      have hsub : Icc (-|t|) |t| ⊆ Icc (-|r_test|) |r_test| :=
        fun u hu => ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩
      refine abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 0)
        (f := fun u => D_r Q_W (π_H p_s + u • e_r p_s) - L₂ * u)
        (f' := fun u => D_r (D_r Q_W) (π_H p_s + u • e_r p_s) - L₂)
        (by
          have hp_H0 : p_s ∈ H₀ := by rw [← hπ_ps.1]; exact (hray_props p_s hps_U0).1
          simp [hπ_ps.1, hDrQW_H0 p_s hp_H0])
        (by linarith)
        (fun u hu => by
          have hu_r0 : |u| < r_0 :=
            lt_of_le_of_lt (abs_le.mpr (hsub hu)) (by rwa [abs_of_pos hr_pos])
          have h1 := hray_hasDeriv (hDr_sm hQW_sm) p_s hps_U0 u hu_r0
          have h2 : HasDerivAt (fun x : ℝ => L₂ * x) L₂ u := by
            simpa using (hasDerivAt_id u).const_mul L₂
          exact h1.fun_sub h2)
        (fun u hu => by simpa using hd2_bd u (hsub hu))
    have hd0_bd : |Q_W (π_H p_s + r_test • e_r p_s) - (L₂ / 2) * r_test ^ 2| ≤
        2 * ε₀ * |r_test| ^ 2 := by
      have hp_H0 : p_s ∈ H₀ := by rw [← hπ_ps.1]; exact (hray_props p_s hps_U0).1
      exact abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 1)
        (f := fun u => Q_W (π_H p_s + u • e_r p_s) - (L₂ / 2) * u ^ 2)
        (f' := fun u => D_r Q_W (π_H p_s + u • e_r p_s) - L₂ * u)
        (by simp [hπ_ps.1, hQW_H0 p_s hp_H0])
        (by linarith)
        (fun u hu => by
          have hu_r0 : |u| < r_0 :=
            lt_of_le_of_lt (abs_le.mpr hu) (by rwa [abs_of_pos hr_pos])
          have h1 := hray_hasDeriv hQW_sm p_s hps_U0 u hu_r0
          have h2 : HasDerivAt (fun x : ℝ => (L₂ / 2) * x ^ 2) (L₂ * u) u := by
            have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
              simpa using (hasDerivAt_pow 2 u)
            have hc := hsq.const_mul (L₂ / 2)
            have hdv : (L₂ / 2) * (2 * u) = L₂ * u := by ring
            rwa [hdv] at hc
          exact h1.fun_sub h2)
        hd1_bd
    rw [← hzs_ray r_test, sq_abs] at hd0_bd
    have hcub := (hpole.1 r_test hr_Ioo).2.2.2.2.1
    have hr2_pos : 0 < r_test ^ 2 := sq_pos_of_pos hr_pos
    have hq1 : |Q_W (z_s r_test) / r_test ^ 2 - L₂ / 2| ≤ 2 * ε₀ := by
      have hrew : Q_W (z_s r_test) / r_test ^ 2 - L₂ / 2 =
          (Q_W (z_s r_test) - L₂ / 2 * r_test ^ 2) / r_test ^ 2 := by
        field_simp [hr_pos.ne']
      rw [hrew, abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
      exact hd0_bd
    have hq2 : |Q_W (z_s r_test) / r_test ^ 2 - (-2 * a₀ ^ 2)| < ε₀ := by
      rw [abs_of_pos hr_pos] at hcub
      have hC_pos : 0 < 2 * a₀ ^ 2 * C_collar + 1 := by
        rcases hWit.witness with ⟨_, _, _, _, _, _, hCc, _⟩; positivity
      have hr_le_c : r_test ≤ ε₀ / (2 * a₀ ^ 2 * C_collar + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hrew : Q_W (z_s r_test) / r_test ^ 2 - (-2 * a₀ ^ 2) =
          (Q_W (z_s r_test) - (-2 * a₀ ^ 2 * r_test ^ 2)) / r_test ^ 2 := by
        field_simp [hr_pos.ne']
      rw [hrew, abs_div, abs_of_pos hr2_pos, div_lt_iff₀ hr2_pos]
      have hCc_nn : 0 ≤ 2 * a₀ ^ 2 * C_collar := by
        rcases hWit.witness with ⟨_, _, _, _, _, _, hCc, _⟩; positivity
      calc |Q_W (z_s r_test) - (-2 * a₀ ^ 2 * r_test ^ 2)|
          ≤ 2 * a₀ ^ 2 * C_collar * r_test ^ 3 := hcub
        _ = (2 * a₀ ^ 2 * C_collar * r_test) * r_test ^ 2 := by ring
        _ < ((2 * a₀ ^ 2 * C_collar + 1) * r_test) * r_test ^ 2 := by
            nlinarith only [hr_pos, hr2_pos]
        _ ≤ ε₀ * r_test ^ 2 := by
            have h1 : (2 * a₀ ^ 2 * C_collar + 1) * r_test ≤ ε₀ :=
              (le_div_iff₀' hC_pos).mp hr_le_c
            exact mul_le_mul_of_nonneg_right h1 hr2_pos.le
    have htri : |L₂ / 2 - (-2 * a₀ ^ 2)| ≤
        |Q_W (z_s r_test) / r_test ^ 2 - L₂ / 2| +
        |Q_W (z_s r_test) / r_test ^ 2 - (-2 * a₀ ^ 2)| := by
      have h1 := abs_sub_le (L₂ / 2) (Q_W (z_s r_test) / r_test ^ 2) (-2 * a₀ ^ 2)
      rw [abs_sub_comm (L₂ / 2) (Q_W (z_s r_test) / r_test ^ 2)] at h1; exact h1
    have h3ε : |L₂ / 2 - (-2 * a₀ ^ 2)| = 3 * ε₀ := by dsimp only [ε₀]; ring
    linarith only [hq1, hq2, htri, h3ε]
  -- Evaluate `D_r (pderiv4 μ Q_W) p_s` for all `μ : Fin 4`
  have hDr_pdQ_ps : ∀ μ : Fin 4,
      D_r (pderiv4 μ Q_W) p_s = -4 * s * a₀ ^ 2 * (if μ = 3 then 1 else 0) := by
    have her_coord : ∀ α : Fin 4, e_r p_s α = if α = 3 then s else 0 := by
      intro α; rw [hπ_ps.2]; simp [basisVec4_coord_cc]
    have hp33_ps : pderiv4 3 (pderiv4 3 Q_W) p_s = -4 * a₀ ^ 2 := by
      have hray3 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
          D_r Q_W (z_s r) = s * pderiv4 3 Q_W (z_s r) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with r hr_ball
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr_ball
        dsimp only [D_r]
        rw [hzs_ray r, ((hray_props p_s hps_U0).2.2 r hr_ball).2]
        simp_rw [her_coord]
        simp
      have hd_lhs : HasDerivAt (fun r : ℝ => D_r Q_W (z_s r)) (D_r (D_r Q_W) p_s) (0 : ℝ) := by
        simp_rw [hzs_ray]
        have h1 := hray_hasDeriv (hDr_sm hQW_sm) p_s hps_U0 0 (by simpa using hr₀_pos)
        simpa [hπ_ps.1] using h1
      have hd_rhs : HasDerivAt (fun r : ℝ => s * pderiv4 3 Q_W (z_s r))
          (s * (s * pderiv4 3 (pderiv4 3 Q_W) p_s)) (0 : ℝ) := by
        simp_rw [hzs_ray]
        have h1 := (hray_hasDeriv (contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm 3)
          p_s hps_U0 0 (by simpa using hr₀_pos)).const_mul s
        have hval : D_r (pderiv4 3 Q_W) (π_H p_s + (0 : ℝ) • e_r p_s) =
            s * pderiv4 3 (pderiv4 3 Q_W) p_s := by
          rw [zero_smul, add_zero, hπ_ps.1]; dsimp only [D_r]; simp_rw [her_coord]; simp
        rwa [hval] at h1
      have heq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hray3)
      rw [hDr2Q_ps] at heq
      calc pderiv4 3 (pderiv4 3 Q_W) p_s
          = s ^ 2 * pderiv4 3 (pderiv4 3 Q_W) p_s := by rw [hs_sq, one_mul]
        _ = s * (s * pderiv4 3 (pderiv4 3 Q_W) p_s) := by ring
        _ = -4 * a₀ ^ 2 := heq.symm
    let G₃ := pderiv4 3 Q_W
    have hG₃_sm : ContDiffOn ℝ (⊤ : ℕ∞) G₃ U₀ := contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm 3
    have hG₃_d : DifferentiableAt ℝ G₃ p_s :=
      (hG₃_sm.contDiffAt (hOpenU₀.mem_nhds hps_U0)).differentiableAt (by simp)
    intro μ
    have hDr_eq : D_r (pderiv4 μ Q_W) p_s = s * pderiv4 μ G₃ p_s := by
      dsimp only [D_r, G₃]; simp_rw [her_coord]
      simp only [Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false, zero_mul]
      rw [pderiv4_comm_of_contDiffOn hOpenU₀ hQW_sm hps_U0 3 μ]; ring
    rw [hDr_eq]; clear hDr_eq
    revert μ; refine forall_fin4_cc ?_ ?_ ?_ ?_
    · -- `μ = 0`
      have hp0 : pderiv4 0 G₃ p_s = 0 := by
        apply pderiv4_eq_of_hasDerivAt_line 0 hG₃_d
        have hev : (fun t : ℝ => G₃ (p_s + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
          refine Eventually.of_forall fun t => ?_
          have hsp : spatialVec3 (p_s + t • basisVec4 0) = spatialVec3 p_s := by
            ext i; revert i; refine forall_fin3_cc ?_ ?_ ?_ <;>
              simp [spatialVec3, basisVec4_coord_cc]
          have hp_H0 : p_s ∈ H₀ := by rw [← hπ_ps.1]; exact (hray_props p_s hps_U0).1
          have ht_H0 : p_s + t • basisVec4 0 ∈ H₀ :=
            ⟨by change |‖spatialVec3 _‖ - 2| < r_0; rw [hsp]; exact hp_H0.1,
             by unfold modelShellRfn4 shellRadius4; rw [hsp]; exact hp_H0.2⟩
          exact hpdQW_H0 3 _ ht_H0
        exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
      rw [hp0]; norm_num
    · -- `μ = 1`
      let γ₁ : ℝ → Vec4 := fun t =>
        mkVec4 0 (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) 0 (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹)
      have hγ₁_0 : γ₁ 0 = p_s := by
        ext α; revert α; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
          (simp [γ₁, p_s, mkVec4, mkShell4];
           try (rw [show Real.sqrt 4 = 2 by
             rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring))
      have hγ₁_H0 : ∀ t : ℝ, γ₁ t ∈ H₀ := by
        intro t
        have hpos : 0 < 4 + t ^ 2 := by positivity
        have hsh : shellRadius4 (γ₁ t) = 2 := by
          unfold shellRadius4
          have hsq : ‖spatialVec3 (γ₁ t)‖ ^ 2 = 4 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialVec3, γ₁,
              mkVec3_zero, mkVec3_one, mkVec3_two, mkVec4_one, mkVec4_two, mkVec4_three]
            have hrt_ne : Real.sqrt (4 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            have hrt_sq : Real.sqrt (4 + t ^ 2) ^ 2 = 4 + t ^ 2 := Real.sq_sqrt hpos.le
            calc (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) ^ 2 + 0 ^ 2 +
                  (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹) ^ 2
                = (4 * t ^ 2 + 16 * s ^ 2) / (Real.sqrt (4 + t ^ 2) ^ 2) := by
                    field_simp [hrt_ne]; ring
              _ = 4 := by rw [hs_sq, hrt_sq]; field_simp [hpos.ne']; ring
          have h1 : ‖spatialVec3 (γ₁ t)‖ ^ 2 = 2 ^ 2 := by linarith
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
        exact ⟨by change |shellRadius4 (γ₁ t) - 2| < r_0; rw [hsh]; simpa using hr₀_pos,
               by unfold modelShellRfn4; linarith [hsh]⟩
      have hd_inv_rt : HasDerivAt (fun t : ℝ => (Real.sqrt (4 + t ^ 2))⁻¹) (0 : ℝ) (0 : ℝ) := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) (0 : ℝ) := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have ht2 : HasDerivAt (fun t : ℝ => 4 + t ^ 2) (0 : ℝ) (0 : ℝ) := by
          simpa only [add_zero] using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add hsq
        have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (4 + t ^ 2)) (0 : ℝ) (0 : ℝ) := by
          simpa only [zero_div] using ht2.sqrt (by positivity)
        have hrt2 : Real.sqrt (4 + (0 : ℝ) ^ 2) ≠ 0 := by norm_num
        have hc := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hrt hrt2
        have hfn : (fun t : ℝ => (1 : ℝ) / Real.sqrt (4 + t ^ 2)) =
            fun t : ℝ => (Real.sqrt (4 + t ^ 2))⁻¹ := by
          ext t; exact one_div _
        have hdv : ((0 : ℝ) * Real.sqrt (4 + (0 : ℝ) ^ 2) - 1 * 0) /
            (Real.sqrt (4 + (0 : ℝ) ^ 2)) ^ 2 = 0 := by ring
        rwa [hfn, hdv] at hc
      have hd_γ₁ : HasDerivAt γ₁ (basisVec4 1) (0 : ℝ) := by
        have h2t : HasDerivAt (fun t : ℝ => 2 * t) (2 : ℝ) (0 : ℝ) := by
          simpa only [id, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
        have h1 := h2t.fun_mul hd_inv_rt
        have hrt0 : (Real.sqrt (4 + (0 : ℝ) ^ 2))⁻¹ = 1 / 2 := by
          rw [show (4 + (0 : ℝ) ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        have hdv : (2 : ℝ) * (Real.sqrt (4 + (0 : ℝ) ^ 2))⁻¹ + (2 * 0) * 0 = 1 := by
          rw [hrt0]; ring
        rw [hdv] at h1
        have h2 := (hd_inv_rt.const_mul (4 * s)).smul_const (basisVec4 3)
        rw [mul_zero, zero_smul] at h2
        have hsum := (h1.smul_const (basisVec4 1)).fun_add h2
        rw [one_smul, add_zero] at hsum
        have hfn : (fun t : ℝ => (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) • basisVec4 1 +
            (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹) • basisVec4 3) = γ₁ := by
          ext t α; revert α; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
            simp [γ₁, mkVec4, basisVec4_coord_cc]
        rwa [hfn] at hsum
      have hc1 : HasDerivAt (fun t : ℝ => G₃ (γ₁ t)) (pderiv4 1 G₃ p_s) (0 : ℝ) := by
        have hd0 : HasFDerivAt G₃ (fderiv ℝ G₃ p_s) (γ₁ 0) := by
          rw [hγ₁_0]; exact hG₃_d.hasFDerivAt
        exact hd0.comp_hasDerivAt (0 : ℝ) hd_γ₁
      have hc2 : HasDerivAt (fun t : ℝ => G₃ (γ₁ t)) (0 : ℝ) (0 : ℝ) := by
        have hfn : (fun t : ℝ => G₃ (γ₁ t)) = fun _ => 0 :=
          funext fun t => hpdQW_H0 3 (γ₁ t) (hγ₁_H0 t)
        rw [hfn]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      rw [hc1.unique hc2]; norm_num
    · -- `μ = 2`
      let γ₂ : ℝ → Vec4 := fun t =>
        mkVec4 0 0 (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹)
      have hγ₂_0 : γ₂ 0 = p_s := by
        ext α; revert α; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
          (simp [γ₂, p_s, mkVec4, mkShell4];
           try (rw [show Real.sqrt 4 = 2 by
             rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; ring))
      have hγ₂_H0 : ∀ t : ℝ, γ₂ t ∈ H₀ := by
        intro t
        have hpos : 0 < 4 + t ^ 2 := by positivity
        have hsh : shellRadius4 (γ₂ t) = 2 := by
          unfold shellRadius4
          have hsq : ‖spatialVec3 (γ₂ t)‖ ^ 2 = 4 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, spatialVec3, γ₂,
              mkVec3_zero, mkVec3_one, mkVec3_two, mkVec4_one, mkVec4_two, mkVec4_three]
            have hrt_ne : Real.sqrt (4 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            have hrt_sq : Real.sqrt (4 + t ^ 2) ^ 2 = 4 + t ^ 2 := Real.sq_sqrt hpos.le
            calc 0 ^ 2 + (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) ^ 2 +
                  (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹) ^ 2
                = (4 * t ^ 2 + 16 * s ^ 2) / (Real.sqrt (4 + t ^ 2) ^ 2) := by
                    field_simp [hrt_ne]; ring
              _ = 4 := by rw [hs_sq, hrt_sq]; field_simp [hpos.ne']; ring
          have h1 : ‖spatialVec3 (γ₂ t)‖ ^ 2 = 2 ^ 2 := by linarith
          exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
        exact ⟨by change |shellRadius4 (γ₂ t) - 2| < r_0; rw [hsh]; simpa using hr₀_pos,
               by unfold modelShellRfn4; linarith [hsh]⟩
      have hd_inv_rt : HasDerivAt (fun t : ℝ => (Real.sqrt (4 + t ^ 2))⁻¹) (0 : ℝ) (0 : ℝ) := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) (0 : ℝ) := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have ht2 : HasDerivAt (fun t : ℝ => 4 + t ^ 2) (0 : ℝ) (0 : ℝ) := by
          simpa only [add_zero] using (hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_add hsq
        have hrt : HasDerivAt (fun t : ℝ => Real.sqrt (4 + t ^ 2)) (0 : ℝ) (0 : ℝ) := by
          simpa only [zero_div] using ht2.sqrt (by positivity)
        have hrt2 : Real.sqrt (4 + (0 : ℝ) ^ 2) ≠ 0 := by norm_num
        have hc := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hrt hrt2
        have hfn : (fun t : ℝ => (1 : ℝ) / Real.sqrt (4 + t ^ 2)) =
            fun t : ℝ => (Real.sqrt (4 + t ^ 2))⁻¹ := by
          ext t; exact one_div _
        have hdv : ((0 : ℝ) * Real.sqrt (4 + (0 : ℝ) ^ 2) - 1 * 0) /
            (Real.sqrt (4 + (0 : ℝ) ^ 2)) ^ 2 = 0 := by ring
        rwa [hfn, hdv] at hc
      have hd_γ₂ : HasDerivAt γ₂ (basisVec4 2) (0 : ℝ) := by
        have h2t : HasDerivAt (fun t : ℝ => 2 * t) (2 : ℝ) (0 : ℝ) := by
          simpa only [id, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
        have h1 := h2t.fun_mul hd_inv_rt
        have hrt0 : (Real.sqrt (4 + (0 : ℝ) ^ 2))⁻¹ = 1 / 2 := by
          rw [show (4 + (0 : ℝ) ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        have hdv : (2 : ℝ) * (Real.sqrt (4 + (0 : ℝ) ^ 2))⁻¹ + (2 * 0) * 0 = 1 := by
          rw [hrt0]; ring
        rw [hdv] at h1
        have h2 := (hd_inv_rt.const_mul (4 * s)).smul_const (basisVec4 3)
        rw [mul_zero, zero_smul] at h2
        have hsum := (h1.smul_const (basisVec4 2)).fun_add h2
        rw [one_smul, add_zero] at hsum
        have hfn : (fun t : ℝ => (2 * t * (Real.sqrt (4 + t ^ 2))⁻¹) • basisVec4 2 +
            (4 * s * (Real.sqrt (4 + t ^ 2))⁻¹) • basisVec4 3) = γ₂ := by
          ext t α; revert α; refine forall_fin4_cc ?_ ?_ ?_ ?_ <;>
            simp [γ₂, mkVec4, basisVec4_coord_cc]
        rwa [hfn] at hsum
      have hc1 : HasDerivAt (fun t : ℝ => G₃ (γ₂ t)) (pderiv4 2 G₃ p_s) (0 : ℝ) := by
        have hd0 : HasFDerivAt G₃ (fderiv ℝ G₃ p_s) (γ₂ 0) := by
          rw [hγ₂_0]; exact hG₃_d.hasFDerivAt
        exact hd0.comp_hasDerivAt (0 : ℝ) hd_γ₂
      have hc2 : HasDerivAt (fun t : ℝ => G₃ (γ₂ t)) (0 : ℝ) (0 : ℝ) := by
        have hfn : (fun t : ℝ => G₃ (γ₂ t)) = fun _ => 0 :=
          funext fun t => hpdQW_H0 3 (γ₂ t) (hγ₂_H0 t)
        rw [hfn]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      rw [hc1.unique hc2]; norm_num
    · -- `μ = 3`
      change s * pderiv4 3 (pderiv4 3 Q_W) p_s = _
      rw [hp33_ps]; norm_num; ring
  have hDr3Ψ_ps : D_r (D_r (D_r Ψ_u)) p_s = 0 := by
    have hΨ_ray0 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), Ψ_u (z_s r) = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀_pos] with r hr_ball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr_ball
      exact (hpole.1 r (abs_lt.mp hr_ball)).2.2.2.2.2
    have hDr1_ray0 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), D_r Ψ_u (z_s r) = 0 := by
      obtain ⟨V, hVB, hOpenV, hV0⟩ := _root_.mem_nhds_iff.mp
        (Filter.inter_mem hΨ_ray0 (Metric.ball_mem_nhds (0 : ℝ) hr₀_pos))
      filter_upwards [hOpenV.mem_nhds hV0] with r hrV
      have hr_abs : |r| < r_0 := by
        have hb := (hVB hrV).2; rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      have hd1 : HasDerivAt (fun t : ℝ => Ψ_u (z_s t)) (D_r Ψ_u (z_s r)) r := by
        simp_rw [hzs_ray]; exact hray_hasDeriv hΨu_sm p_s hps_U0 r hr_abs
      have hev_r : (fun t : ℝ => Ψ_u (z_s t)) =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (hOpenV.mem_nhds hrV) fun t ht => (hVB ht).1
      exact hd1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev_r)
    have hDr2_ray0 : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), D_r (D_r Ψ_u) (z_s r) = 0 := by
      obtain ⟨V, hVB, hOpenV, hV0⟩ := _root_.mem_nhds_iff.mp
        (Filter.inter_mem hDr1_ray0 (Metric.ball_mem_nhds (0 : ℝ) hr₀_pos))
      filter_upwards [hOpenV.mem_nhds hV0] with r hrV
      have hr_abs : |r| < r_0 := by
        have hb := (hVB hrV).2; rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      have hd1 : HasDerivAt (fun t : ℝ => D_r Ψ_u (z_s t)) (D_r (D_r Ψ_u) (z_s r)) r := by
        simp_rw [hzs_ray]; exact hray_hasDeriv (hDr_sm hΨu_sm) p_s hps_U0 r hr_abs
      have hev_r : (fun t : ℝ => D_r Ψ_u (z_s t)) =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (hOpenV.mem_nhds hrV) fun t ht => (hVB ht).1
      exact hd1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev_r)
    have hd1 : HasDerivAt (fun t : ℝ => D_r (D_r Ψ_u) (z_s t))
        (D_r (D_r (D_r Ψ_u)) p_s) (0 : ℝ) := by
      simp_rw [hzs_ray]
      have h1 := hray_hasDeriv (hDr_sm (hDr_sm hΨu_sm)) p_s hps_U0 0 (by simpa using hr₀_pos)
      simpa [hπ_ps.1] using h1
    exact hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hDr2_ray0)
  -- Uniform off-axis `ε-δ` limits near `p_s` via `ContinuousAt` of `D_r^2 Q_W`, `D_r (pderiv4 μ Q_W)`, `D_r^3 Ψ_u`
  intro ε hε
  have hc_Q2 : ContinuousAt (D_r (D_r Q_W)) p_s :=
    (hDr_sm (hDr_sm hQW_sm)).continuousOn.continuousAt (hOpenU₀.mem_nhds hps_U0)
  have hc_Ψ3 : ContinuousAt (D_r (D_r (D_r Ψ_u))) p_s :=
    (hDr_sm (hDr_sm (hDr_sm hΨu_sm))).continuousOn.continuousAt (hOpenU₀.mem_nhds hps_U0)
  have hc_pdQ : ∀ μ : Fin 4, ContinuousAt (D_r (pderiv4 μ Q_W)) p_s := fun μ =>
    (hDr_sm (contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm μ)).continuousOn.continuousAt
      (hOpenU₀.mem_nhds hps_U0)
  rcases Metric.continuousAt_iff.mp hc_Q2 (ε / 2) (half_pos hε) with ⟨δ_Q, hδQ_pos, hδQ⟩
  rcases Metric.continuousAt_iff.mp hc_Ψ3 (ε / 2) (half_pos hε) with ⟨δ_Ψ, hδΨ_pos, hδΨ⟩
  rcases Metric.continuousAt_iff.mp (hc_pdQ 0) (ε / 2) (half_pos hε) with ⟨δ0, hδ0_pos, hδ0⟩
  rcases Metric.continuousAt_iff.mp (hc_pdQ 1) (ε / 2) (half_pos hε) with ⟨δ1, hδ1_pos, hδ1⟩
  rcases Metric.continuousAt_iff.mp (hc_pdQ 2) (ε / 2) (half_pos hε) with ⟨δ2, hδ2_pos, hδ2⟩
  rcases Metric.continuousAt_iff.mp (hc_pdQ 3) (ε / 2) (half_pos hε) with ⟨δ3, hδ3_pos, hδ3⟩
  let δ_min := min δ_Q (min δ_Ψ (min (min δ0 δ1) (min δ2 δ3)))
  have hδmin_pos : 0 < δ_min := by dsimp only [δ_min]; positivity
  refine ⟨δ_min / 4, by positivity, ?_⟩
  intro z hz _hz0 hrf_ne hdist_z
  let r := modelShellRfn4 z
  have hr_abs_lt_r0 : |r| < r_0 := hz
  have hray_z := hray_props z hz
  have hr_le_norm : |r| ≤ ‖z - p_s‖ := by
    have hps_sh : ‖spatialVec3 p_s‖ = 2 := by
      have h1 : p_s ∈ H₀ := by rw [← hπ_ps.1]; exact (hray_props p_s hps_U0).1
      have h12 : modelShellRfn4 p_s = 0 := h1.2
      unfold modelShellRfn4 shellRadius4 at h12; linarith only [h12]
    have hr_eq : r = ‖spatialVec3 z‖ - ‖spatialVec3 p_s‖ := by rw [hps_sh]; rfl
    rw [hr_eq]
    refine le_trans (abs_norm_sub_norm_le (spatialVec3 z) (spatialVec3 p_s)) ?_
    have hsq : ‖spatialVec3 z - spatialVec3 p_s‖ ^ 2 ≤ ‖z - p_s‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, spatialVec3, mkVec3_zero, mkVec3_one, mkVec3_two]
      linarith only [sq_nonneg (z 0 - p_s 0)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm_erz : ‖e_r z‖ = 1 := by
    have hq_n : ‖radProjS2 (spatialVec3 z)‖ = 1 :=
      radProjS2_mem_unitSphere2 (modelShellCollar4_radius_bounds hr₀_half hz).2.2.1
    have hsq : ‖e_r z‖ ^ 2 = 1 := by
      have hq_sq : ‖radProjS2 (spatialVec3 z)‖ ^ 2 = 1 := by rw [hq_n]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at hq_sq ⊢
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, e_r,
        mkShell4_zero, mkShell4_one, mkShell4_two, mkShell4_three] at hq_sq ⊢
      norm_num; linarith only [hq_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith only [hsq])
  have hray_dist : ∀ t ∈ Icc (-|r|) |r|, dist (π_H z + t • e_r z) p_s < δ_min := by
    intro t ht
    have ht_abs : |t| ≤ |r| := abs_le.mpr ht
    rw [dist_eq_norm]
    have hrew : (π_H z + t • e_r z) - p_s = (z - p_s) + (t - r) • e_r z := by
      have hz_eq : z = π_H z + r • e_r z := hray_z.2.1.symm
      ext μ
      have hμ := congr_arg (fun v : Vec4 => v μ) hz_eq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hμ ⊢
      linarith only [hμ]
    rw [hrew]
    calc ‖(z - p_s) + (t - r) • e_r z‖
        ≤ ‖z - p_s‖ + ‖(t - r) • e_r z‖ := norm_add_le _ _
      _ = ‖z - p_s‖ + |t - r| := by rw [norm_smul, hnorm_erz, mul_one, Real.norm_eq_abs]
      _ ≤ ‖z - p_s‖ + (|t| + |r|) := by linarith [abs_sub t r]
      _ ≤ 3 * ‖z - p_s‖ := by linarith only [ht_abs, hr_le_norm]
      _ < δ_min := by linarith only [hdist_z, hδmin_pos]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hrf_ne
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hrf_ne
  -- 1. `|Q_W z / r ^ 2 - (-2 * a₀ ^ 2)| < ε`
  have hlim_Q : |Q_W z / r ^ 2 - (-2 * a₀ ^ 2)| < ε := by
    have hd2_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r (D_r Q_W) (π_H z + t • e_r z) - (-4 * a₀ ^ 2)| ≤ ε / 2 := by
      intro t ht
      have hb := hδQ (lt_of_lt_of_le (hray_dist t ht) (min_le_left _ _))
      rw [Real.dist_eq, hDr2Q_ps] at hb; exact hb.le
    have hd1_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r Q_W (π_H z + t • e_r z) - (-4 * a₀ ^ 2) * t| ≤ (ε / 2) * |t| ^ 1 := by
      intro t ht
      have ht_abs : |t| ≤ |r| := abs_le.mpr ht
      have hsub : Icc (-|t|) |t| ⊆ Icc (-|r|) |r| :=
        fun u hu => ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩
      refine abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 0)
        (f := fun u => D_r Q_W (π_H z + u • e_r z) - (-4 * a₀ ^ 2) * u)
        (f' := fun u => D_r (D_r Q_W) (π_H z + u • e_r z) - (-4 * a₀ ^ 2))
        (by simp [hDrQW_H0 (π_H z) hray_z.1])
        (half_pos hε).le
        (fun u hu => by
          have hu_r0 : |u| < r_0 := lt_of_le_of_lt (abs_le.mpr (hsub hu)) hr_abs_lt_r0
          have h2 : HasDerivAt (fun x : ℝ => (-4 * a₀ ^ 2) * x) (-4 * a₀ ^ 2) u := by
            simpa only [id, mul_one] using (hasDerivAt_id u).const_mul (-4 * a₀ ^ 2)
          exact (hray_hasDeriv (hDr_sm hQW_sm) z hz u hu_r0).fun_sub h2)
        (fun u hu => by simpa using hd2_bd u (hsub hu))
    have hd0_bd : |Q_W (π_H z + r • e_r z) - (-2 * a₀ ^ 2) * r ^ 2| ≤ (ε / 2) * |r| ^ 2 :=
      abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 1)
        (f := fun u => Q_W (π_H z + u • e_r z) - (-2 * a₀ ^ 2) * u ^ 2)
        (f' := fun u => D_r Q_W (π_H z + u • e_r z) - (-4 * a₀ ^ 2) * u)
        (by simp [hQW_H0 (π_H z) hray_z.1])
        (half_pos hε).le
        (fun u hu => by
          have hu_r0 : |u| < r_0 := lt_of_le_of_lt (abs_le.mpr hu) hr_abs_lt_r0
          have h1 := hray_hasDeriv hQW_sm z hz u hu_r0
          have h2 : HasDerivAt (fun x : ℝ => (-2 * a₀ ^ 2) * x ^ 2) ((-4 * a₀ ^ 2) * u) u := by
            have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
              simpa using (hasDerivAt_pow 2 u)
            have hc := hsq.const_mul (-2 * a₀ ^ 2)
            have hdv : (-2 * a₀ ^ 2) * (2 * u) = (-4 * a₀ ^ 2) * u := by ring
            rwa [hdv] at hc
          exact h1.fun_sub h2)
        hd1_bd
    rw [hray_z.2.1, sq_abs] at hd0_bd
    have hrew : Q_W z / r ^ 2 - (-2 * a₀ ^ 2) = (Q_W z - (-2 * a₀ ^ 2) * r ^ 2) / r ^ 2 := by
      rw [sub_div, mul_div_cancel_right₀ _ hr2_pos.ne']
    rw [hrew, abs_div, abs_of_pos hr2_pos, div_lt_iff₀ hr2_pos]
    calc |Q_W z - (-2 * a₀ ^ 2) * r ^ 2|
        ≤ (ε / 2) * r ^ 2 := hd0_bd
      _ < ε * r ^ 2 := by nlinarith only [hε, hr2_pos]
  -- 2. `|r⁻¹ * pderiv4 μ Q_W z - (-4 * s * a₀ ^ 2 * (if μ = 3 then 1 else 0))| < ε`
  have hlim_pdQ : ∀ μ : Fin 4,
      |r⁻¹ * pderiv4 μ Q_W z - (-4 * s * a₀ ^ 2 * (if μ = 3 then 1 else 0))| < ε := by
    intro μ
    let L_μ := -4 * s * a₀ ^ 2 * (if μ = 3 then (1 : ℝ) else 0)
    have hd1_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r (pderiv4 μ Q_W) (π_H z + t • e_r z) - L_μ| ≤ ε / 2 := by
      intro t ht
      have hdist_t := hray_dist t ht
      have hrem := lt_of_lt_of_le hdist_t
        (le_trans (min_le_right _ _) (min_le_right _ _))
      have hall : ∀ α : Fin 4,
          |D_r (pderiv4 α Q_W) (π_H z + t • e_r z) -
            (-4 * s * a₀ ^ 2 * (if α = 3 then (1 : ℝ) else 0))| ≤ ε / 2 :=
        forall_fin4_cc
          (by have hb := hδ0 (lt_of_lt_of_le hrem (le_trans (min_le_left _ _) (min_le_left _ _)))
              rw [Real.dist_eq, hDr_pdQ_ps 0] at hb; exact hb.le)
          (by have hb := hδ1 (lt_of_lt_of_le hrem (le_trans (min_le_left _ _) (min_le_right _ _)))
              rw [Real.dist_eq, hDr_pdQ_ps 1] at hb; exact hb.le)
          (by have hb := hδ2 (lt_of_lt_of_le hrem (le_trans (min_le_right _ _) (min_le_left _ _)))
              rw [Real.dist_eq, hDr_pdQ_ps 2] at hb; exact hb.le)
          (by have hb := hδ3 (lt_of_lt_of_le hrem (le_trans (min_le_right _ _) (min_le_right _ _)))
              rw [Real.dist_eq, hDr_pdQ_ps 3] at hb; exact hb.le)
      exact hall μ
    have hd0_bd : |pderiv4 μ Q_W (π_H z + r • e_r z) - L_μ * r| ≤ (ε / 2) * |r| ^ 1 :=
      abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 0)
        (f := fun u => pderiv4 μ Q_W (π_H z + u • e_r z) - L_μ * u)
        (f' := fun u => D_r (pderiv4 μ Q_W) (π_H z + u • e_r z) - L_μ)
        (by simp [hpdQW_H0 μ (π_H z) hray_z.1])
        (half_pos hε).le
        (fun u hu => by
          have hu_r0 : |u| < r_0 := lt_of_le_of_lt (abs_le.mpr hu) hr_abs_lt_r0
          have h2 : HasDerivAt (fun x : ℝ => L_μ * x) L_μ u := by
            simpa only [id, mul_one] using (hasDerivAt_id u).const_mul L_μ
          exact (hray_hasDeriv (contDiffOn_pderiv4_of_isOpen hOpenU₀ hQW_sm μ) z hz u hu_r0).fun_sub h2)
        (fun u hu => by simpa using hd1_bd u hu)
    rw [hray_z.2.1, pow_one] at hd0_bd
    have hrew : r⁻¹ * pderiv4 μ Q_W z - L_μ = (pderiv4 μ Q_W z - L_μ * r) / r := by
      rw [inv_mul_eq_div, sub_div, mul_div_cancel_right₀ _ hrf_ne]
    rw [hrew, abs_div, div_lt_iff₀ hr_abs_pos]
    calc |pderiv4 μ Q_W z - L_μ * r|
        ≤ (ε / 2) * |r| := hd0_bd
      _ < ε * |r| := by nlinarith only [hε, hr_abs_pos]
  -- 3. `|Ψ_u z / r ^ 3| < ε`
  have hlim_Ψ : |Ψ_u z / r ^ 3| < ε := by
    have hd3_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r (D_r (D_r Ψ_u)) (π_H z + t • e_r z)| ≤ ε / 2 := by
      intro t ht
      have hb := hδΨ (lt_of_lt_of_le (hray_dist t ht)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
      rw [Real.dist_eq, hDr3Ψ_ps, sub_zero] at hb; exact hb.le
    have hd2_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r (D_r Ψ_u) (π_H z + t • e_r z)| ≤ (ε / 2) * |t| ^ 1 := by
      intro t ht
      have ht_abs : |t| ≤ |r| := abs_le.mpr ht
      have hsub : Icc (-|t|) |t| ⊆ Icc (-|r|) |r| :=
        fun u hu => ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩
      exact abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 0)
        (f := fun u => D_r (D_r Ψ_u) (π_H z + u • e_r z))
        (f' := fun u => D_r (D_r (D_r Ψ_u)) (π_H z + u • e_r z))
        (by simpa using hDr2Ψ_H0 (π_H z) hray_z.1)
        (half_pos hε).le
        (fun u hu => hray_hasDeriv (hDr_sm (hDr_sm hΨu_sm)) z hz u
          (lt_of_le_of_lt (abs_le.mpr (hsub hu)) hr_abs_lt_r0))
        (fun u hu => by simpa using hd3_bd u (hsub hu))
    have hd1_bd : ∀ t ∈ Icc (-|r|) |r|,
        |D_r Ψ_u (π_H z + t • e_r z)| ≤ (ε / 2) * |t| ^ 2 := by
      intro t ht
      have ht_abs : |t| ≤ |r| := abs_le.mpr ht
      have hsub : Icc (-|t|) |t| ⊆ Icc (-|r|) |r| :=
        fun u hu => ⟨by linarith [hu.1, ht_abs], by linarith [hu.2, ht_abs]⟩
      exact abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 1)
        (f := fun u => D_r Ψ_u (π_H z + u • e_r z))
        (f' := fun u => D_r (D_r Ψ_u) (π_H z + u • e_r z))
        (by simpa using hDrΨ_H0 (π_H z) hray_z.1)
        (half_pos hε).le
        (fun u hu => hray_hasDeriv (hDr_sm hΨu_sm) z hz u
          (lt_of_le_of_lt (abs_le.mpr (hsub hu)) hr_abs_lt_r0))
        (fun u hu => hd2_bd u (hsub hu))
    have hd0_bd : |Ψ_u (π_H z + r • e_r z)| ≤ (ε / 2) * |r| ^ 3 :=
      abs_le_mul_pow_of_hasDerivAt_zero_cc (k := 2)
        (f := fun u => Ψ_u (π_H z + u • e_r z))
        (f' := fun u => D_r Ψ_u (π_H z + u • e_r z))
        (by simpa using hΨ_H0 (π_H z) hray_z.1)
        (half_pos hε).le
        (fun u hu => hray_hasDeriv hΨu_sm z hz u (lt_of_le_of_lt (abs_le.mpr hu) hr_abs_lt_r0))
        hd1_bd
    rw [hray_z.2.1] at hd0_bd
    have hr3_pos : 0 < |r| ^ 3 := pow_pos hr_abs_pos 3
    rw [abs_div, abs_pow, div_lt_iff₀ hr3_pos]
    calc |Ψ_u z| ≤ (ε / 2) * |r| ^ 3 := hd0_bd
      _ < ε * |r| ^ 3 := by nlinarith only [hε, hr3_pos]
  exact ⟨hlim_Q, hlim_pdQ, hlim_Ψ⟩

private lemma forall_fin4_sc {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma basisVec4_coord_sc (b c : Fin 4) :
    (basisVec4 b) c = if c = b then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [basisVec4, EuclideanSpace.single]

private lemma continuousOn_mkShell4_sc {s : Set ℝ} {f : ℝ → ℝ} {g : ℝ → Vec3}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => mkShell4 (f t) (g t)) s := by
  have hfn : (fun t => mkShell4 (f t) (g t)) =
      fun t => f t • basisVec4 0 + (g t 0) • basisVec4 1 +
        (g t 1) • basisVec4 2 + (g t 2) • basisVec4 3 := by
    ext t μ; revert μ; refine forall_fin4_sc ?_ ?_ ?_ ?_ <;>
      simp [mkShell4, basisVec4_coord_sc]
  rw [hfn]
  have hg_c : ∀ i : Fin 3, ContinuousOn (fun t => g t i) s :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hg
  exact (((hf.smul continuousOn_const).add ((hg_c 0).smul continuousOn_const)).add
    ((hg_c 1).smul continuousOn_const)).add ((hg_c 2).smul continuousOn_const)

def matEntrySum4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, |A i j|

lemma matEntrySum4_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) :
    0 ≤ matEntrySum4 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_entry_le_matEntrySum4 (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    |A i j| ≤ matEntrySum4 A := by
  have h1 : |A i j| ≤ ∑ k : Fin 4, |A i k| :=
    Finset.single_le_sum (f := fun k : Fin 4 => |A i k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact le_trans h1
    (Finset.single_le_sum (f := fun r : Fin 4 => ∑ k : Fin 4, |A r k|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))

lemma matEntrySum4_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    matEntrySum4 (c • A) = |c| * matEntrySum4 A := by
  unfold matEntrySum4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [abs_mul]

lemma matEntrySum4_eq_zero_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    matEntrySum4 A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hle := abs_entry_le_matEntrySum4 A i j
    rw [h] at hle
    exact abs_nonpos_iff.mp hle
  · rintro rfl
    unfold matEntrySum4
    simp

lemma continuous_matEntrySum4 :
    Continuous matEntrySum4 := by
  unfold matEntrySum4
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).abs

lemma matEntrySum4_mul_le (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    matEntrySum4 (A * B) ≤ matEntrySum4 A * matEntrySum4 B := by
  unfold matEntrySum4
  calc ∑ i : Fin 4, ∑ j : Fin 4, |(A * B) i j|
      ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        calc |∑ k : Fin 4, A i k * B k j|
            ≤ ∑ k : Fin 4, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin 4, |A i k| * |B k j| :=
              Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, |A i k| * (∑ r : Fin 4, |B r j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun r : Fin 4 => |B r j|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) (abs_nonneg _)
    _ = (∑ i : Fin 4, ∑ k : Fin 4, |A i k|) * (∑ r : Fin 4, ∑ j : Fin 4, |B r j|) := by
        conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r j => |B r j|)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

private lemma norm_matAct4_le_matEntrySum4 (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    ‖matAct4 A v‖ ≤ matEntrySum4 A * ‖v‖ := by
  have hcoord_v : ∀ j : Fin 4, |v j| ≤ ‖v‖ := by
    intro j
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    revert j; refine forall_fin4_sc ?_ ?_ ?_ ?_ <;>
      nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hsum_vec : matAct4 A v =
      ∑ i : Fin 4, (∑ j : Fin 4, A i j * v j) • basisVec4 i := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, matAct4, basisVec4]
  have hbasis_norm : ∀ i : Fin 4, ‖basisVec4 i‖ = 1 := by
    intro i
    have h1 : ‖basisVec4 i‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases i <;> simp [basisVec4_coord_sc]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
  rw [hsum_vec]
  calc ‖∑ i : Fin 4, (∑ j : Fin 4, A i j * v j) • basisVec4 i‖
      ≤ ∑ i : Fin 4, ‖(∑ j : Fin 4, A i j * v j) • basisVec4 i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, |∑ j : Fin 4, A i j * v j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, hbasis_norm i, mul_one]
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |A i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |∑ j : Fin 4, A i j * v j|
            ≤ ∑ j : Fin 4, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin 4, |A i j| * |v j| :=
              Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin 4, |A i j| * ‖v‖ :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hcoord_v j) (abs_nonneg _)
    _ = matEntrySum4 A * ‖v‖ := by
        unfold matEntrySum4
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

private lemma modelShell_fW_join_pole_sign
    {f_W : Vec4 → ℝ} {r_0 c_f : ℝ}
    (hr₀_half : r_0 ≤ 1 / 2) (hcf_pos : 0 < c_f)
    (hfW_cont : ContinuousOn f_W (modelShellCollar4 r_0))
    (hfW_lb : ∀ z ∈ modelShellCollar4 r_0, c_f * |modelShellRfn4 z| ≤ |f_W z|) :
    let z_pole : ℝ → Vec4 := fun r => mkShell4 0 ((2 + r) • mkVec3 0 0 1)
    (∀ z ∈ modelShellCollar4 r_0, modelShellRfn4 z ≠ 0 →
      0 < f_W z * f_W (z_pole (modelShellRfn4 z))) ∧
    (∀ r₁ r₂ : ℝ, |r₁| < r_0 → |r₂| < r_0 → 0 < r₁ * r₂ →
      0 < f_W (z_pole r₁) * f_W (z_pole r₂)) := by
  intro z_pole
  let U₀ := modelShellCollar4 r_0
  let e₃ : Vec3 := mkVec3 0 0 1
  have he₃_norm : ‖e₃‖ = 1 := by
    have h1 : ‖e₃‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, e₃, mkVec3_zero, mkVec3_one, mkVec3_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
  have hfW_ne : ∀ z ∈ U₀, modelShellRfn4 z ≠ 0 → f_W z ≠ 0 := by
    intro z hz hrf h0
    have hb := hfW_lb z hz
    rw [h0, abs_zero] at hb
    have hp : 0 < c_f * |modelShellRfn4 z| := mul_pos hcf_pos (abs_pos.mpr hrf)
    linarith only [hb, hp]
  have hpath_sign : ∀ γ : ℝ → Vec4, ContinuousOn γ (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U₀ ∧ modelShellRfn4 (γ t) ≠ 0) →
        0 < f_W (γ 0) * f_W (γ 1) := by
    intro γ hγ_cont hγ_mem
    have hg_cont : ContinuousOn (fun t => f_W (γ t)) (Icc (0 : ℝ) 1) :=
      hfW_cont.comp hγ_cont fun t ht => (hγ_mem t ht).1
    have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, f_W (γ t) ≠ 0 :=
      fun t ht => hfW_ne (γ t) (hγ_mem t ht).1 (hγ_mem t ht).2
    by_contra hnot
    have hle : f_W (γ 0) * f_W (γ 1) ≤ 0 := not_lt.mp hnot
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc (f_W (γ 0)) (f_W (γ 1)) := by
      rw [Set.mem_uIcc]
      by_cases h0 : 0 ≤ f_W (γ 0)
      · right
        have h0_pos : 0 < f_W (γ 0) := lt_of_le_of_ne h0 (hg_ne 0 ⟨le_rfl, zero_le_one⟩).symm
        exact ⟨by nlinarith only [hle, h0_pos], h0⟩
      · left
        have h0_neg : f_W (γ 0) < 0 := not_le.mp h0
        exact ⟨h0_neg.le, by nlinarith only [hle, h0_neg]⟩
    have hiv := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (by rwa [uIcc_of_le (zero_le_one' ℝ)]) h0_uIcc
    rcases hiv with ⟨t, ht, hgt⟩
    rw [uIcc_of_le (zero_le_one' ℝ)] at ht
    exact hg_ne t ht hgt
  have hchord_sign : ∀ (r : ℝ) (hr_abs : |r| < r_0) (hr_ne : r ≠ 0) (q₁ q₂ : Vec3),
      ‖q₁‖ = 1 → ‖q₂‖ = 1 → 0 ≤ @inner ℝ Vec3 _ q₁ q₂ →
        0 < f_W (mkShell4 0 ((2 + r) • q₁)) * f_W (mkShell4 0 ((2 + r) • q₂)) := by
    intro r hr_abs hr_ne q₁ q₂ hq₁ hq₂ hinn
    have h2r_pos : 0 < 2 + r := by
      have h1 := (abs_lt.mp hr_abs).1; linarith only [h1, hr₀_half]
    let ξ : ℝ → Vec3 := fun t => (1 - t) • q₁ + t • q₂
    have hq₁_sq : (q₁ 0) ^ 2 + (q₁ 1) ^ 2 + (q₁ 2) ^ 2 = 1 := by
      have h1 : ‖q₁‖ ^ 2 = 1 := by rw [hq₁]; norm_num
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
           Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h1
    have hq₂_sq : (q₂ 0) ^ 2 + (q₂ 1) ^ 2 + (q₂ 2) ^ 2 = 1 := by
      have h1 : ‖q₂‖ ^ 2 = 1 := by rw [hq₂]; norm_num
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
           Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs] at h1
    have hinn_sum : q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 + q₁ 2 * q₂ 2 = @inner ℝ Vec3 _ q₁ q₂ := by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    have hξ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ξ t ≠ 0 := by
      intro t ht h0
      have hsq : ‖ξ t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * @inner ℝ Vec3 _ q₁ q₂ := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, ξ,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc ((1 - t) * q₁ 0 + t * q₂ 0) ^ 2 + ((1 - t) * q₁ 1 + t * q₂ 1) ^ 2 +
              ((1 - t) * q₁ 2 + t * q₂ 2) ^ 2
            = (1 - t) ^ 2 * ((q₁ 0) ^ 2 + (q₁ 1) ^ 2 + (q₁ 2) ^ 2) +
              t ^ 2 * ((q₂ 0) ^ 2 + (q₂ 1) ^ 2 + (q₂ 2) ^ 2) +
              2 * (1 - t) * t * (q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 + q₁ 2 * q₂ 2) := by ring
          _ = (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * @inner ℝ Vec3 _ q₁ q₂ := by
              rw [hq₁_sq, hq₂_sq, hinn_sum]; ring
      rw [h0, norm_zero] at hsq
      have ht_nn : 0 ≤ 2 * (1 - t) * t * @inner ℝ Vec3 _ q₁ q₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [ht.2])) ht.1) hinn
      have hhalf : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by
        have h1 : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg _
        nlinarith only [h1]
      linarith only [hsq, ht_nn, hhalf]
    let γ : ℝ → Vec4 := fun t => mkShell4 0 ((2 + r) • radProjS2 (ξ t))
    have hξ_cont : Continuous ξ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hrad_cont : ContinuousOn (fun t => radProjS2 (ξ t)) (Icc (0 : ℝ) 1) :=
      (contDiffOn_radProjS2 (U := {x : Vec3 | x ≠ 0}) (fun _ hx => hx)).continuousOn.comp
        hξ_cont.continuousOn fun t ht => hξ_ne t ht
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
      continuousOn_mkShell4_sc continuousOn_const (hrad_cont.const_smul (2 + r))
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U₀ ∧ modelShellRfn4 (γ t) ≠ 0 := by
      intro t ht
      have hq_t : ‖radProjS2 (ξ t)‖ = 1 := radProjS2_mem_unitSphere2 (hξ_ne t ht)
      have hsh : shellRadius4 (γ t) = 2 + r := by
        unfold shellRadius4; dsimp only [γ]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2r_pos.le, hq_t, mul_one]
      exact ⟨by change |shellRadius4 (γ t) - 2| < r_0; rw [hsh, add_sub_cancel_left]; exact hr_abs,
             by unfold modelShellRfn4; rw [hsh, add_sub_cancel_left]; exact hr_ne⟩
    have hp := hpath_sign γ hγ_cont hγ_mem
    have hγ0 : γ 0 = mkShell4 0 ((2 + r) • q₁) := by dsimp only [γ, ξ]; simp [radProjS2, hq₁]
    have hγ1 : γ 1 = mkShell4 0 ((2 + r) • q₂) := by dsimp only [γ, ξ]; simp [radProjS2, hq₂]
    rwa [hγ0, hγ1] at hp
  refine ⟨?_, ?_⟩
  · intro z hz hr_ne
    let r := modelShellRfn4 z
    have hr_abs : |r| < r_0 := hz
    have h2r_pos : 0 < 2 + r := by
      have h1 := (abs_lt.mp hr_abs).1; linarith only [h1, hr₀_half]
    have hsp_ne : spatialVec3 z ≠ 0 := (modelShellCollar4_radius_bounds hr₀_half hz).2.2.1
    let q : Vec3 := radProjS2 (spatialVec3 z)
    have hq_norm : ‖q‖ = 1 := radProjS2_mem_unitSphere2 hsp_ne
    have hsp_eq : spatialVec3 z = (2 + r) • q := by
      dsimp only [q, radProjS2, r, modelShellRfn4, shellRadius4]
      have hR : 2 + (‖spatialVec3 z‖ - 2) = ‖spatialVec3 z‖ := by ring
      rw [hR, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsp_ne), one_smul]
    let γ_a : ℝ → Vec4 := fun t => mkShell4 ((1 - t) * z 0) ((2 + r) • q)
    have hγa_cont : ContinuousOn γ_a (Icc (0 : ℝ) 1) :=
      continuousOn_mkShell4_sc
        (((continuous_const.sub continuous_id).mul continuous_const).continuousOn)
        continuousOn_const
    have hγa_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_a t ∈ U₀ ∧ modelShellRfn4 (γ_a t) ≠ 0 := by
      intro t _
      have hsh : shellRadius4 (γ_a t) = 2 + r := by
        unfold shellRadius4; dsimp only [γ_a]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2r_pos.le, hq_norm, mul_one]
      exact ⟨by change |shellRadius4 (γ_a t) - 2| < r_0; rw [hsh, add_sub_cancel_left]; exact hr_abs,
             by unfold modelShellRfn4; rw [hsh, add_sub_cancel_left]; exact hr_ne⟩
    have hpa := hpath_sign γ_a hγa_cont hγa_mem
    have hγa0 : γ_a 0 = z := by
      dsimp only [γ_a]; rw [sub_zero, one_mul, ← hsp_eq, mkShell4_spatialVec3]
    have hγa1 : γ_a 1 = mkShell4 0 ((2 + r) • q) := by dsimp only [γ_a]; rw [sub_self, zero_mul]
    rw [hγa0, hγa1] at hpa
    let q_eq : Vec3 := if 0 ≤ q 0 then mkVec3 1 0 0 else mkVec3 (-1) 0 0
    have hqeq_norm : ‖q_eq‖ = 1 := by
      have h1 : ‖q_eq‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        by_cases hq0 : 0 ≤ q 0 <;>
          simp [q_eq, hq0, Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
    have hinn1 : 0 ≤ @inner ℝ Vec3 _ q q_eq := by
      rw [PiLp.inner_apply]
      by_cases hq0 : 0 ≤ q 0
      · simp [q_eq, hq0, Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
      · have hq0_neg : q 0 < 0 := not_le.mp hq0
        simp only [q_eq, hq0, ↓reduceIte, Fin.sum_univ_three, mkVec3_zero, mkVec3_one,
          mkVec3_two, RCLike.inner_apply, conj_trivial]
        linarith only [hq0_neg]
    have hinn2 : 0 ≤ @inner ℝ Vec3 _ q_eq e₃ := by
      rw [PiLp.inner_apply]
      by_cases hq0 : 0 ≤ q 0 <;>
        simp [q_eq, hq0, e₃, Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
    have hpb := hchord_sign r hr_abs hr_ne q q_eq hq_norm hqeq_norm hinn1
    have hpc := hchord_sign r hr_abs hr_ne q_eq e₃ hqeq_norm he₃_norm hinn2
    have hmid_sq : 0 < (f_W (mkShell4 0 ((2 + r) • q))) ^ 2 *
        (f_W (mkShell4 0 ((2 + r) • q_eq))) ^ 2 := by
      have hne1 : f_W (mkShell4 0 ((2 + r) • q)) ≠ 0 := by
        rw [← hγa1]; exact hfW_ne _ (hγa_mem 1 ⟨zero_le_one, le_rfl⟩).1 (hγa_mem 1 ⟨zero_le_one, le_rfl⟩).2
      have hne2 : f_W (mkShell4 0 ((2 + r) • q_eq)) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hpb; exact lt_irrefl 0 hpb
      positivity
    nlinarith only [hpa, hpb, hpc, hmid_sq]
  · intro r₁ r₂ hr₁ hr₂ hprod
    let γ_r : ℝ → Vec4 := fun t => z_pole ((1 - t) * r₁ + t * r₂)
    have hγr_cont : ContinuousOn γ_r (Icc (0 : ℝ) 1) :=
      continuousOn_mkShell4_sc continuousOn_const
        (((continuous_const.add (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).smul continuous_const).continuousOn)
    have hγr_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_r t ∈ U₀ ∧ modelShellRfn4 (γ_r t) ≠ 0 := by
      rintro t ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      let rt := (1 - t) * r₁ + t * r₂
      have hrt_abs : |rt| < r_0 := by
        rcases abs_lt.mp hr₁ with ⟨hl1, hu1⟩
        rcases abs_lt.mp hr₂ with ⟨hl2, hu2⟩
        dsimp only [rt]
        by_cases ht0_eq : t = 0
        · subst ht0_eq; simpa using hr₁
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0_eq)
          have h1 : (1 - t) * (-r_0) ≤ (1 - t) * r₁ :=
            mul_le_mul_of_nonneg_left hl1.le h1t
          have h2 : t * (-r_0) < t * r₂ := mul_lt_mul_of_pos_left hl2 ht_pos
          have h3 : (1 - t) * r₁ ≤ (1 - t) * r_0 :=
            mul_le_mul_of_nonneg_left hu1.le h1t
          have h4 : t * r₂ < t * r_0 := mul_lt_mul_of_pos_left hu2 ht_pos
          exact abs_lt.mpr ⟨by linarith only [h1, h2], by linarith only [h3, h4]⟩
      have hrt_ne : rt ≠ 0 := by
        intro h0
        have h1 : rt * r₁ = 0 := by rw [h0, zero_mul]
        dsimp only [rt] at h1
        have hr1_sq : 0 < r₁ ^ 2 := sq_pos_of_ne_zero fun h => by
          rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
        have h2 : (1 - t) * r₁ ^ 2 + t * (r₁ * r₂) = 0 := by
          calc (1 - t) * r₁ ^ 2 + t * (r₁ * r₂) = ((1 - t) * r₁ + t * r₂) * r₁ := by ring
            _ = 0 := h1
        by_cases ht0_eq : t = 0
        · subst ht0_eq; linarith only [h2, hr1_sq]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0_eq)
          have hp1 : 0 ≤ (1 - t) * r₁ ^ 2 := mul_nonneg h1t hr1_sq.le
          have hp2 : 0 < t * (r₁ * r₂) := mul_pos ht_pos hprod
          linarith only [h2, hp1, hp2]
      have h2rt_pos : 0 < 2 + rt := by
        have h1 := (abs_lt.mp hrt_abs).1; linarith only [h1, hr₀_half]
      have hsh : shellRadius4 (γ_r t) = 2 + rt := by
        unfold shellRadius4; dsimp only [γ_r, z_pole]
        rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2rt_pos.le, he₃_norm, mul_one]
      exact ⟨by change |shellRadius4 (γ_r t) - 2| < r_0; rw [hsh, add_sub_cancel_left]; exact hrt_abs,
             by unfold modelShellRfn4; rw [hsh, add_sub_cancel_left]; exact hrt_ne⟩
    have hp := hpath_sign γ_r hγr_cont hγr_mem
    have h0 : γ_r 0 = z_pole r₁ := by dsimp only [γ_r]; simp
    have h1 : γ_r 1 = z_pole r₂ := by dsimp only [γ_r]; simp
    rwa [h0, h1] at hp

private lemma modelShell_fW_same_radial_sign
    {f_W : Vec4 → ℝ} {r_0 c_f C_f : ℝ}
    (hr₀_pos : 0 < r_0) (hr₀_half : r_0 ≤ 1 / 2)
    (hcf_pos : 0 < c_f)
    (hfW_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_W (modelShellCollar4 r_0))
    (hfW_bds : ∀ z ∈ modelShellCollar4 r_0,
      c_f * |modelShellRfn4 z| ≤ |f_W z| ∧ |f_W z| ≤ C_f * |modelShellRfn4 z|) :
    ∀ z₁ ∈ modelShellCollar4 r_0, ∀ z₂ ∈ modelShellCollar4 r_0,
      f_W z₁ = f_W z₂ → modelShellRfn4 z₁ ≠ 0 →
        0 < modelShellRfn4 z₁ * modelShellRfn4 z₂ := by
  let U₀ := modelShellCollar4 r_0
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  let e₃ : Vec3 := mkVec3 0 0 1
  have he₃_norm : ‖e₃‖ = 1 := by
    have h1 : ‖e₃‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, e₃, mkVec3_zero, mkVec3_one, mkVec3_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
  let z_pole : ℝ → Vec4 := fun r => mkShell4 0 ((2 + r) • e₃)
  have hz_pole_rfn : ∀ r : ℝ, |r| < r_0 → z_pole r ∈ U₀ ∧ modelShellRfn4 (z_pole r) = r := by
    intro r hr
    have h2r_pos : 0 < 2 + r := by
      have h1 := (abs_lt.mp hr).1; linarith only [h1, hr₀_half]
    have hsh : shellRadius4 (z_pole r) = 2 + r := by
      unfold shellRadius4; dsimp only [z_pole]
      rw [spatialVec3_mkShell4, norm_smul, Real.norm_of_nonneg h2r_pos.le, he₃_norm, mul_one]
    exact ⟨by change |shellRadius4 (z_pole r) - 2| < r_0; rw [hsh, add_sub_cancel_left]; exact hr,
           by unfold modelShellRfn4; linarith only [hsh]⟩
  rcases modelShell_fW_join_pole_sign hr₀_half hcf_pos hfW_sm.continuousOn
      (fun z hz => (hfW_bds z hz).1) with ⟨hjoin_pole, hjoin_rad⟩
  have hfW_ne : ∀ z ∈ U₀, modelShellRfn4 z ≠ 0 → f_W z ≠ 0 := by
    intro z hz hrf h0
    have hb := (hfW_bds z hz).1
    rw [h0, abs_zero] at hb
    have hp : 0 < c_f * |modelShellRfn4 z| := mul_pos hcf_pos (abs_pos.mpr hrf)
    linarith only [hb, hp]
  have hopp_pole : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < r_0 ∧
      f_W (z_pole t₀) * f_W (z_pole (-t₀)) < 0 := by
    have hz0_U0 : z_pole 0 ∈ U₀ := (hz_pole_rfn 0 (by simpa using hr₀_pos)).1
    have hf0 : f_W (z_pole 0) = 0 := by
      have hb := (hfW_bds (z_pole 0) hz0_U0).2
      rw [(hz_pole_rfn 0 (by simpa using hr₀_pos)).2, abs_zero, mul_zero] at hb
      exact abs_nonpos_iff.mp hb
    have hd_fW : DifferentiableAt ℝ f_W (z_pole 0) :=
      (hfW_sm.contDiffAt (hOpenU₀.mem_nhds hz0_U0)).differentiableAt (by simp)
    have hlin_zp : HasDerivAt z_pole (mkShell4 0 e₃) (0 : ℝ) := by
      have heq : z_pole = fun t : ℝ => z_pole 0 + t • mkShell4 0 e₃ := by
        ext t μ; revert μ; refine forall_fin4_sc ?_ ?_ ?_ ?_ <;>
          simp [z_pole, e₃, mkShell4, mkVec3]
      rw [heq]
      simpa using (hasDerivAt_const (0 : ℝ) (z_pole 0)).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (mkShell4 0 e₃))
    have hd_φ : HasDerivAt (fun t : ℝ => f_W (z_pole t))
        (fderiv ℝ f_W (z_pole 0) (mkShell4 0 e₃)) (0 : ℝ) := by
      change HasDerivAt (f_W ∘ z_pole) _ (0 : ℝ)
      exact hd_fW.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin_zp
    let d := fderiv ℝ f_W (z_pole 0) (mkShell4 0 e₃)
    have hsl : Tendsto (fun t : ℝ => f_W (z_pole t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
      have h1 := hd_φ.tendsto_slope_zero
      simpa [slope_def_field, hf0, div_eq_inv_mul] using h1
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hsl0 : Tendsto (fun t : ℝ => f_W (z_pole t) / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa only [hd0] using hsl
      have hev := hsl0.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hcf_pos))
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
      let t₁ := min (r_0 / 2) (δ / 2)
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
      have ht₁_r0 : |t₁| < r_0 := by
        rw [abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
      have ht₁_δ : dist t₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hlt := hδ ht₁_δ ht₁_pos.ne'
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht₁_pos, div_lt_iff₀ ht₁_pos] at hlt
      have hge := (hfW_bds (z_pole t₁) (hz_pole_rfn t₁ ht₁_r0).1).1
      rw [(hz_pole_rfn t₁ ht₁_r0).2, abs_of_pos ht₁_pos] at hge
      nlinarith only [hlt, hge, hcf_pos, ht₁_pos]
    have hd_abs_pos : 0 < |d| / 2 := half_pos (abs_pos.mpr hd_ne)
    have hev := hsl.eventually (Metric.ball_mem_nhds d hd_abs_pos)
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
    let t₀ := min (r_0 / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
    have ht₀_lt : t₀ < r_0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
    have hpos_d : ∀ s : ℝ, s ≠ 0 → |s| < δ → 0 < (f_W (z_pole s) / s) * d := by
      intro s hs_ne hs_δ
      have hb := hδ (by rwa [Real.dist_eq, sub_zero]) hs_ne
      rw [Real.dist_eq] at hb
      rcases abs_lt.mp hb with ⟨hl, hu⟩
      by_cases hd_pos : 0 < d
      · rw [abs_of_pos hd_pos] at hl
        exact mul_pos (by linarith only [hl, hd_pos]) hd_pos
      · have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd_ne
        rw [abs_of_neg hd_neg] at hu
        exact mul_pos_of_neg_of_neg (by linarith only [hu, hd_neg]) hd_neg
    have ht₀_δ : |t₀| < δ := by
      rw [abs_of_pos ht₀_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hp1 := hpos_d t₀ ht₀_pos.ne' ht₀_δ
    have hp2 := hpos_d (-t₀) (neg_ne_zero.mpr ht₀_pos.ne') (by rwa [abs_neg])
    have hprod_q : 0 < (f_W (z_pole t₀) / t₀) * (f_W (z_pole (-t₀)) / (-t₀)) := by
      have hm := mul_pos hp1 hp2
      have hrew : ((f_W (z_pole t₀) / t₀) * d) * ((f_W (z_pole (-t₀)) / (-t₀)) * d) =
          ((f_W (z_pole t₀) / t₀) * (f_W (z_pole (-t₀)) / (-t₀))) * d ^ 2 := by ring
      rw [hrew] at hm
      exact pos_of_mul_pos_left hm (sq_nonneg d)
    have hrew2 : (f_W (z_pole t₀) / t₀) * (f_W (z_pole (-t₀)) / (-t₀)) =
        -(f_W (z_pole t₀) * f_W (z_pole (-t₀))) / t₀ ^ 2 := by
      field_simp [ht₀_pos.ne']
    rw [hrew2, div_pos_iff_of_pos_right (sq_pos_of_pos ht₀_pos)] at hprod_q
    exact ⟨t₀, ht₀_pos, ht₀_lt, by linarith only [hprod_q]⟩
  intro z₁ hz₁ z₂ hz₂ hfeq hr₁_ne
  have hr₂_ne : modelShellRfn4 z₂ ≠ 0 := by
    intro hr₂0
    have hb := (hfW_bds z₂ hz₂).2
    rw [hr₂0, abs_zero, mul_zero] at hb
    exact hfW_ne z₁ hz₁ hr₁_ne (hfeq.trans (abs_nonpos_iff.mp hb))
  rcases hopp_pole with ⟨t₀, ht₀_pos, ht₀_lt, hopp⟩
  have ht₀_abs : |t₀| < r_0 := by rwa [abs_of_pos ht₀_pos]
  have hnt₀_abs : |-t₀| < r_0 := by rwa [abs_neg]
  by_contra hnot
  have hle : modelShellRfn4 z₁ * modelShellRfn4 z₂ ≤ 0 := not_lt.mp hnot
  have hr₁_abs : |modelShellRfn4 z₁| < r_0 := hz₁
  have hr₂_abs : |modelShellRfn4 z₂| < r_0 := hz₂
  by_cases hr₁_pos : 0 < modelShellRfn4 z₁
  · have hr₂_neg : modelShellRfn4 z₂ < 0 :=
      lt_of_le_of_ne (by nlinarith only [hle, hr₁_pos]) hr₂_ne
    have h1 := hjoin_pole z₁ hz₁ hr₁_ne
    have h2 := hjoin_rad (modelShellRfn4 z₁) t₀ hr₁_abs ht₀_abs (mul_pos hr₁_pos ht₀_pos)
    have h3 := hjoin_pole z₂ hz₂ hr₂_ne
    have h4 := hjoin_rad (modelShellRfn4 z₂) (-t₀) hr₂_abs hnt₀_abs
      (mul_pos_of_neg_of_neg hr₂_neg (neg_lt_zero.mpr ht₀_pos))
    rw [← hfeq] at h3
    have hsq1 : 0 < (f_W (z_pole (modelShellRfn4 z₁))) ^ 2 :=
      sq_pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
    have hsq2 : 0 < (f_W (z_pole (modelShellRfn4 z₂))) ^ 2 :=
      sq_pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h3; exact lt_irrefl 0 h3
    have hs1 : 0 < f_W z₁ * f_W (z_pole t₀) := by nlinarith only [h1, h2, hsq1]
    have hs2 : 0 < f_W z₁ * f_W (z_pole (-t₀)) := by nlinarith only [h3, h4, hsq2]
    have hf1_sq : 0 ≤ (f_W z₁) ^ 2 := sq_nonneg _
    nlinarith only [hs1, hs2, hopp, hf1_sq]
  · have hr₁_neg : modelShellRfn4 z₁ < 0 := lt_of_le_of_ne (not_lt.mp hr₁_pos) hr₁_ne
    have hr₂_pos : 0 < modelShellRfn4 z₂ :=
      lt_of_le_of_ne (by nlinarith only [hle, hr₁_neg]) hr₂_ne.symm
    have h1 := hjoin_pole z₁ hz₁ hr₁_ne
    have h2 := hjoin_rad (modelShellRfn4 z₁) (-t₀) hr₁_abs hnt₀_abs
      (mul_pos_of_neg_of_neg hr₁_neg (neg_lt_zero.mpr ht₀_pos))
    have h3 := hjoin_pole z₂ hz₂ hr₂_ne
    have h4 := hjoin_rad (modelShellRfn4 z₂) t₀ hr₂_abs ht₀_abs (mul_pos hr₂_pos ht₀_pos)
    rw [← hfeq] at h3
    have hsq1 : 0 < (f_W (z_pole (modelShellRfn4 z₁))) ^ 2 :=
      sq_pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
    have hsq2 : 0 < (f_W (z_pole (modelShellRfn4 z₂))) ^ 2 :=
      sq_pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h3; exact lt_irrefl 0 h3
    have hs1 : 0 < f_W z₁ * f_W (z_pole (-t₀)) := by nlinarith only [h1, h2, hsq1]
    have hs2 : 0 < f_W z₁ * f_W (z_pole t₀) := by nlinarith only [h3, h4, hsq2]
    have hf1_sq : 0 ≤ (f_W z₁) ^ 2 := sq_nonneg _
    nlinarith only [hs1, hs2, hopp, hf1_sq]

private lemma modelShell_fderiv_psi0_orthog
    {q v : Vec3} (hq : q ∈ unitSphere2) (hqv : @inner ℝ Vec3 _ q v = 0) :
    fderiv ℝ (modelShellPsi04 0) q v = mkShell4 0 ((2 : ℝ) • v) := by
  have hq_norm : ‖q‖ = 1 := hq
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq_norm; norm_num at hq_norm
  let L_sh : Vec3 →ₗ[ℝ] Vec4 :=
    { toFun := fun x => mkShell4 0 ((2 : ℝ) • x)
      map_add' := fun x y => by rw [smul_add, ← mkShell4_add, add_zero]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [smul_comm, ← mkShell4_smul, mul_zero] }
  let L_clm : Vec3 →L[ℝ] Vec4 := L_sh.toContinuousLinearMap
  have hfn : modelShellPsi04 0 = fun x : Vec3 => L_clm (radProjS2 x) := by
    ext x μ; simp [modelShellPsi04, L_clm, L_sh]
  have hd_rad : DifferentiableAt ℝ radProjS2 q :=
    ((contDiffOn_radProjS2 (U := {x : Vec3 | x ≠ 0}) (fun _ hx => hx)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hq_ne)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (modelShellPsi04 0) (L_clm.comp (fderiv ℝ radProjS2 q)) q := by
    rw [hfn]; exact L_clm.hasFDerivAt.comp q hd_rad.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_radProjS2 hq_ne v,
      hqv, zero_div, zero_smul, sub_zero, hq_norm, inv_one, one_smul]
  rfl

private lemma modelShell_horizon_null_cone_pole_rigidity
    {g_W A_aux_W : Sym2Field4} {f_W : Vec4 → ℝ}
    {Ω_rot a₀ r₂ r_0 C_collar c_f C_f σ_sign : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hr₀_pos : 0 < r_0) (hr₀_le : r_0 ≤ r₂ / 2)
    (hcf_pos : 0 < c_f)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂, g_W (modelShellFlowT4 s z) = g_W z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar)
    (hfW_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_W (modelShellCollar4 r_0))
    (hfW_bds : ∀ z ∈ modelShellCollar4 r_0,
      c_f * |modelShellRfn4 z| ≤ |f_W z| ∧ |f_W z| ≤ C_f * |modelShellRfn4 z|)
    {w₁ w₂ : Vec4} (hw₁ : w₁ ∈ modelShellHorizon4 r_0) (hw₂ : w₂ ∈ modelShellHorizon4 r_0)
    (hw₁_0 : w₁ 0 = 0) (hw₂_0 : w₂ 0 = 0)
    {L_inf : Matrix (Fin 4) (Fin 4) ℝ} (hL_ne : L_inf ≠ 0)
    (hdf_L : ∀ v : Vec4, fderiv ℝ f_W w₂ (matAct4 L_inf v) = 0)
    (hdf_Linv : ∀ u : Vec4,
      fderiv ℝ f_W w₁ (matAct4 ((g_W w₁)⁻¹ * L_inf.transpose * g_W w₂) u) = 0)
    (hiso_L : L_inf.transpose * g_W w₂ * L_inf = 0)
    (hiso_Linv :
      let L_inv := (g_W w₁)⁻¹ * L_inf.transpose * g_W w₂
      L_inv.transpose * g_W w₁ * L_inv = 0)
    (hM_comm : papapetrouMixed4 g_W modelShellT4 w₂ * L_inf =
      L_inf * papapetrouMixed4 g_W modelShellT4 w₁)
    (hμ_eq : papapetrouMu4 g_W modelShellT4 w₁ = papapetrouMu4 g_W modelShellT4 w₂) :
    ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧
    ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧
      w₁ = mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₁) ∧
      w₂ = mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₂) := by
  let U₀ := modelShellCollar4 r_0
  let H₀ := modelShellHorizon4 r_0
  let U₂ := modelShellCollar4 r₂
  let H₂ := modelShellHorizon4 r₂
  let K_W := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hr₀_half : r_0 ≤ 1 / 2 := le_trans hr₀_le_r2 hr₂_half
  have hU₀_sub : U₀ ⊆ U₂ := modelShellCollar4_mono hr₀_le_r2
  have hH₀_sub2 : H₀ ⊆ H₂ := fun z hz => ⟨hU₀_sub hz.1, hz.2⟩
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  have hOpenU₂ := isOpen_modelShellCollar4 r₂
  have hgW_symm : ∀ z ∈ U₂, (g_W z).IsSymm := fun z hz => (hVacW.lorentzian z hz).isSymm
  have hgW_det : ∀ z ∈ U₂, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  rcases hWit.witness with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, hKL₀_H2, _, _, _, _, _, _, hK_null_H2, hK_norm_H2,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNHEK, _⟩
  have hfW_H0 : ∀ z ∈ H₀, f_W z = 0 := by
    intro z hz
    have hb := (hfW_bds z hz.1).2
    rw [hz.2, abs_zero, mul_zero] at hb
    exact abs_nonpos_iff.mp hb
  have hcone : ∀ w ∈ H₀, w 0 = 0 → ∀ u : Vec4,
      fderiv ℝ f_W w u = 0 → quadForm4 (g_W w) u = 0 → u = (u 0) • K_W w := by
    intro w hw hw0 u hdf_u hq_u
    have hw2 : w ∈ H₂ := hH₀_sub2 hw
    have hsp_ne : spatialVec3 w ≠ 0 := (modelShellCollar4_radius_bounds hr₀_half hw.1).2.2.1
    have hR_w : shellRadius4 w = 2 := by
      have h1 : modelShellRfn4 w = 0 := hw.2
      unfold modelShellRfn4 at h1; linarith only [h1]
    let q : Vec3 := radProjS2 (spatialVec3 w)
    have hq_S2 : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hsp_ne
    have hq_norm : ‖q‖ = 1 := hq_S2
    have hsp_w : spatialVec3 w = (2 : ℝ) • q := by
      dsimp only [q, radProjS2]
      change spatialVec3 w = (2 : ℝ) • ((shellRadius4 w)⁻¹ • spatialVec3 w)
      rw [hR_w, smul_smul]; norm_num
    have hw_psi : modelShellPsi04 0 q = w := by
      unfold modelShellPsi04
      rw [add_zero, radProjS2_eq_self hq_S2, ← hsp_w, ← hw0, mkShell4_spatialVec3]
    let c_r : ℝ := @inner ℝ Vec3 _ q (spatialVec3 u)
    let v_tan : Vec3 := (1 / 2 : ℝ) • (spatialVec3 u - c_r • q)
    have hqv_tan : @inner ℝ Vec3 _ q v_tan = 0 := by
      dsimp only [v_tan, c_r]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hq_norm]
      ring
    have hu_decomp : u = (u 0) • basisVec4 0 + c_r • mkShell4 0 q + mkShell4 0 ((2 : ℝ) • v_tan) := by
      have hsp_sum : c_r • q + (2 : ℝ) • v_tan = spatialVec3 u := by
        dsimp only [v_tan]; rw [smul_smul]; norm_num
      ext μ; revert μ; refine forall_fin4_sc ?_ ?_ ?_ ?_
      · simp [basisVec4_coord_sc, mkShell4_zero]
      · have h0 := congr_arg (fun x : Vec3 => x 0) hsp_sum
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialVec3, mkVec3_zero] at h0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_sc, mkShell4_one]
        norm_num; linarith only [h0]
      · have h1 := congr_arg (fun x : Vec3 => x 1) hsp_sum
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialVec3, mkVec3_one] at h1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_sc, mkShell4_two]
        norm_num; linarith only [h1]
      · have h2 := congr_arg (fun x : Vec3 => x 2) hsp_sum
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialVec3, mkVec3_two] at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_sc, mkShell4_three]
        norm_num; linarith only [h2]
    have hd_fW : DifferentiableAt ℝ f_W w :=
      (hfW_sm.contDiffAt (hOpenU₀.mem_nhds hw.1)).differentiableAt (by simp)
    have hdf_e0 : fderiv ℝ f_W w (basisVec4 0) = 0 := by
      have hlin : HasDerivAt (fun t : ℝ => w + t • basisVec4 0) (basisVec4 0) (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) w).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0))
      have hc1 : HasDerivAt (fun t : ℝ => f_W (w + t • basisVec4 0))
          (fderiv ℝ f_W w (basisVec4 0)) (0 : ℝ) := by
        have hd0 : HasFDerivAt f_W (fderiv ℝ f_W w) (w + (0 : ℝ) • basisVec4 0) := by
          simpa using hd_fW.hasFDerivAt
        change HasDerivAt (f_W ∘ fun t : ℝ => w + t • basisVec4 0) _ (0 : ℝ)
        exact hd0.comp_hasDerivAt (0 : ℝ) hlin
      have hfn : (fun t : ℝ => f_W (w + t • basisVec4 0)) = fun _ => 0 := by
        ext t
        have hsp_t : spatialVec3 (w + t • basisVec4 0) = spatialVec3 w := by
          ext i; fin_cases i <;> simp [spatialVec3, basisVec4_coord_sc]
        have hmem : w + t • basisVec4 0 ∈ H₀ :=
          ⟨by change |‖spatialVec3 (w + t • basisVec4 0)‖ - 2| < r_0; rw [hsp_t]; exact hw.1,
           by unfold modelShellRfn4 shellRadius4; rw [hsp_t]; exact hw.2⟩
        exact hfW_H0 _ hmem
      have hc2 : HasDerivAt (fun t : ℝ => f_W (w + t • basisVec4 0)) (0 : ℝ) (0 : ℝ) := by
        rw [hfn]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      exact hc1.unique hc2
    have hdf_tan : fderiv ℝ f_W w (mkShell4 0 ((2 : ℝ) • v_tan)) = 0 := by
      rw [← modelShell_fderiv_psi0_orthog hq_S2 hqv_tan]
      have hq_O : q ∈ shellO_S2 := unitSphere2_subset_shellO_S2 hq_S2
      have hlin : HasDerivAt (fun t : ℝ => q + t • v_tan) v_tan (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) q).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const v_tan)
      have hd_psi := differentiableAt_modelShellPsi04_snd 0
        (show q ≠ 0 from fun h0 => by rw [h0, norm_zero] at hq_norm; norm_num at hq_norm)
      have hc_psi : HasDerivAt (fun t : ℝ => modelShellPsi04 0 (q + t • v_tan))
          (fderiv ℝ (modelShellPsi04 0) q v_tan) (0 : ℝ) := by
        have hd0 : HasFDerivAt (modelShellPsi04 0) (fderiv ℝ (modelShellPsi04 0) q)
            (q + (0 : ℝ) • v_tan) := by simpa using hd_psi.hasFDerivAt
        change HasDerivAt ((modelShellPsi04 0) ∘ fun t : ℝ => q + t • v_tan) _ (0 : ℝ)
        exact hd0.comp_hasDerivAt (0 : ℝ) hlin
      have hc1 : HasDerivAt (fun t : ℝ => f_W (modelShellPsi04 0 (q + t • v_tan)))
          (fderiv ℝ f_W w (fderiv ℝ (modelShellPsi04 0) q v_tan)) (0 : ℝ) := by
        have hd0 : HasFDerivAt f_W (fderiv ℝ f_W w)
            (modelShellPsi04 0 (q + (0 : ℝ) • v_tan)) := by
          simpa [hw_psi] using hd_fW.hasFDerivAt
        change HasDerivAt (f_W ∘ fun t : ℝ => modelShellPsi04 0 (q + t • v_tan)) _ (0 : ℝ)
        exact hd0.comp_hasDerivAt (0 : ℝ) hc_psi
      have hev : (fun t : ℝ => f_W (modelShellPsi04 0 (q + t • v_tan))) =ᶠ[𝓝 (0 : ℝ)]
          fun _ : ℝ => (0 : ℝ) := by
        have hcont_l : ContinuousAt (fun t : ℝ => q + t • v_tan) (0 : ℝ) :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        filter_upwards [hcont_l.eventually (isOpen_shellO_S2.mem_nhds
          (by simpa using hq_O))] with t ht
        exact hfW_H0 _ ((modelShellPsi04_properties hr₀_pos hr₀_half ha₀).2.1 _ ht)
      exact hc1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    have hdf_rad_ne : fderiv ℝ f_W w (mkShell4 0 q) ≠ 0 := by
      intro hd0
      have hlin : HasDerivAt (fun t : ℝ => w + t • mkShell4 0 q) (mkShell4 0 q) (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) w).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (mkShell4 0 q))
      have hc1_raw : HasDerivAt (fun t : ℝ => f_W (w + t • mkShell4 0 q))
          (fderiv ℝ f_W w (mkShell4 0 q)) (0 : ℝ) := by
        have hd0' : HasFDerivAt f_W (fderiv ℝ f_W w) (w + (0 : ℝ) • mkShell4 0 q) := by
          simpa using hd_fW.hasFDerivAt
        change HasDerivAt (f_W ∘ fun t : ℝ => w + t • mkShell4 0 q) _ (0 : ℝ)
        exact hd0'.comp_hasDerivAt (0 : ℝ) hlin
      have hc1 : HasDerivAt (fun t : ℝ => f_W (w + t • mkShell4 0 q)) (0 : ℝ) (0 : ℝ) := by
        rwa [hd0] at hc1_raw
      have hsl : Tendsto (fun t : ℝ => f_W (w + t • mkShell4 0 q) / t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h1 := hc1.tendsto_slope_zero
        simpa [slope_def_field, hfW_H0 w hw, div_eq_inv_mul] using h1
      have hev := hsl.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hcf_pos))
      rw [eventually_nhdsWithin_iff] at hev
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
      let t₁ := min (r_0 / 2) (δ / 2)
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
      have ht₁_lt : t₁ < r_0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
      have ht₁_δ : dist t₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hlt := hδ ht₁_δ ht₁_pos.ne'
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht₁_pos, div_lt_iff₀ ht₁_pos] at hlt
      have hsh_t1 : shellRadius4 (w + t₁ • mkShell4 0 q) = 2 + t₁ := by
        unfold shellRadius4
        rw [spatialVec3_add, spatialVec3_smul, spatialVec3_mkShell4, hsp_w, ← add_smul,
            norm_smul, Real.norm_of_nonneg (by linarith only [ht₁_pos]), hq_norm, mul_one]
      have hmem_t1 : w + t₁ • mkShell4 0 q ∈ U₀ := by
        change |shellRadius4 (w + t₁ • mkShell4 0 q) - 2| < r_0
        rw [hsh_t1, add_sub_cancel_left, abs_of_pos ht₁_pos]; exact ht₁_lt
      have hge := (hfW_bds _ hmem_t1).1
      unfold modelShellRfn4 at hge
      rw [hsh_t1, add_sub_cancel_left, abs_of_pos ht₁_pos] at hge
      nlinarith only [hlt, hge, hcf_pos, ht₁_pos]
    have hcr_zero : c_r = 0 := by
      have h1 := congr_arg (fderiv ℝ f_W w) hu_decomp
      rw [hdf_u, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          hdf_e0, hdf_tan, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hdf_rad_ne
    have hq_u_orth : @inner ℝ Vec3 _ q (spatialVec3 u) = 0 := hcr_zero
    have hq_K_orth : @inner ℝ Vec3 _ q (spatialVec3 (K_W w)) = 0 := by
      have hsp_K : spatialVec3 (K_W w) = (-2 * Ω_rot) • mkVec3 (-q 1) (q 0) 0 := by
        have hw1 : w 1 = 2 * q 0 := by
          have h := congr_arg (fun x : Vec3 => x 0) hsp_w; simpa [spatialVec3] using h
        have hw2' : w 2 = 2 * q 1 := by
          have h := congr_arg (fun x : Vec3 => x 1) hsp_w; simpa [spatialVec3] using h
        ext i; fin_cases i <;>
          (simp [K_W, collarHorizonGen4, modelShellT4, modelShellZ4, spatialVec3,
             basisVec4_coord_sc, mkVec4, mkVec3, hw1, hw2']; try ring)
      rw [hsp_K, real_inner_smul_right, PiLp.inner_apply]
      simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two,
        RCLike.inner_apply, conj_trivial]
      ring
    let u' : Vec4 := u - (u 0) • K_W w
    have hu'0 : u' 0 = 0 := by
      simp [u', K_W, collarHorizonGen4, modelShellT4, modelShellZ4, basisVec4_coord_sc, mkVec4]
    let v_p : Vec3 := (1 / 2 : ℝ) • spatialVec3 u'
    have hqv_p : @inner ℝ Vec3 _ q v_p = 0 := by
      have hsp_u' : spatialVec3 u' = spatialVec3 u - (u 0) • spatialVec3 (K_W w) := by
        ext i; fin_cases i <;> simp [u', spatialVec3]
      dsimp only [v_p]
      rw [hsp_u', real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          hq_u_orth, hq_K_orth]
      ring
    have hu'_eq : u' = fderiv ℝ (modelShellPsi04 0) q v_p := by
      rw [modelShell_fderiv_psi0_orthog hq_S2 hqv_p]
      dsimp only [v_p]
      rw [smul_smul]; norm_num
      conv_lhs => rw [← mkShell4_spatialVec3 u', hu'0]
    have hKW_def : K_W w = modelShellT4 w - Ω_rot • modelShellZ4 w := rfl
    have hKu'_orth : bilinForm4 (g_W w) (K_W w) u' = 0 := by
      rcases hK_norm_H2 w hw2 with ⟨α, _, hα_eq⟩
      have hbil : bilinForm4 (g_W w) (K_W w) u' =
          α * ∑ ν : Fin 4, u' ν * pderiv4 ν modelShellRfn4 w := by
        unfold bilinForm4
        calc ∑ μ : Fin 4, ∑ ν : Fin 4, g_W w μ ν * K_W w μ * u' ν
            = ∑ ν : Fin 4, (∑ μ : Fin 4, g_W w μ ν * (modelShellT4 w - Ω_rot • modelShellZ4 w) μ) * u' ν := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [← hKW_def, ← Finset.sum_mul]
          _ = α * ∑ ν : Fin 4, u' ν * pderiv4 ν modelShellRfn4 w := by
                simp_rw [hα_eq]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ν _ => by ring
      rw [hbil]
      have hrf_d : DifferentiableAt ℝ modelShellRfn4 w :=
        (((contDiffOn_modelShell_fields hr₂_half ha₀).1).contDiffAt
          (hOpenU₂.mem_nhds hw2.1)).differentiableAt (by simp)
      have hsum_fd : (∑ ν : Fin 4, u' ν * pderiv4 ν modelShellRfn4 w) =
          fderiv ℝ modelShellRfn4 w u' := by
        have hv : u' = ∑ ν : Fin 4, (u' ν) • basisVec4 ν := vec4_eq_sum_basis u'
        conv_rhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      rw [hsum_fd, hu'_eq]
      have hd_psi := differentiableAt_modelShellPsi04_snd 0
        (show q ≠ 0 from fun h0 => by rw [h0, norm_zero] at hq_norm; norm_num at hq_norm)
      have hlin : HasDerivAt (fun t : ℝ => q + t • v_p) v_p (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) q).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const v_p)
      have hc_psi : HasDerivAt (fun t : ℝ => modelShellPsi04 0 (q + t • v_p))
          (fderiv ℝ (modelShellPsi04 0) q v_p) (0 : ℝ) := by
        have hd0 : HasFDerivAt (modelShellPsi04 0) (fderiv ℝ (modelShellPsi04 0) q)
            (q + (0 : ℝ) • v_p) := by simpa using hd_psi.hasFDerivAt
        change HasDerivAt ((modelShellPsi04 0) ∘ fun t : ℝ => q + t • v_p) _ (0 : ℝ)
        exact hd0.comp_hasDerivAt (0 : ℝ) hlin
      have hc1 : HasDerivAt (fun t : ℝ => modelShellRfn4 (modelShellPsi04 0 (q + t • v_p)))
          (fderiv ℝ modelShellRfn4 w (fderiv ℝ (modelShellPsi04 0) q v_p)) (0 : ℝ) := by
        have hd0 : HasFDerivAt modelShellRfn4 (fderiv ℝ modelShellRfn4 w)
            (modelShellPsi04 0 (q + (0 : ℝ) • v_p)) := by
          simpa [hw_psi] using hrf_d.hasFDerivAt
        change HasDerivAt (modelShellRfn4 ∘ fun t : ℝ => modelShellPsi04 0 (q + t • v_p)) _ (0 : ℝ)
        exact hd0.comp_hasDerivAt (0 : ℝ) hc_psi
      have hev : (fun t : ℝ => modelShellRfn4 (modelShellPsi04 0 (q + t • v_p))) =ᶠ[𝓝 (0 : ℝ)]
          fun _ : ℝ => (0 : ℝ) := by
        have hcont_l : ContinuousAt (fun t : ℝ => q + t • v_p) (0 : ℝ) :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        filter_upwards [hcont_l.eventually (isOpen_shellO_S2.mem_nhds
          (by simpa using unitSphere2_subset_shellO_S2 hq_S2))] with t ht
        exact (modelShellPsi04_properties hr₀_pos hr₀_half ha₀).2.2.1 0
          ⟨by linarith only [hr₀_pos], hr₀_pos⟩ _ ht
      rw [hc1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev), mul_zero]
    have hu'K_orth : bilinForm4 (g_W w) u' (K_W w) = 0 := by
      unfold bilinForm4 at hKu'_orth ⊢
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_).trans hKu'_orth
      rw [(hgW_symm w hw2.1).apply μ ν]; ring
    have hq_u' : quadForm4 (g_W w) u' = 0 := by
      have hu_sum : u = (u 0) • K_W w + u' := by dsimp only [u']; abel
      have hexp : quadForm4 (g_W w) ((u 0) • K_W w + u') =
          (u 0) ^ 2 * quadForm4 (g_W w) (K_W w) +
          (u 0) * bilinForm4 (g_W w) (K_W w) u' +
          (u 0) * bilinForm4 (g_W w) u' (K_W w) +
          quadForm4 (g_W w) u' := by
        unfold quadForm4 bilinForm4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      have hK_null_w : quadForm4 (g_W w) (K_W w) = 0 := hK_null_H2 w hw2
      rw [← hu_sum, hq_u, hK_null_w, hKu'_orth, hu'K_orth] at hexp
      linarith only [hexp]
    have hnhek := hNHEK q hq_S2 v_p v_p hqv_p hqv_p
    rw [hw_psi, ← hu'_eq] at hnhek
    change quadForm4 (g_W w) u' = _ at hnhek
    rw [hq_u', real_inner_self_eq_norm_sq] at hnhek
    have hpos1 : 0 < a₀ ^ 2 * (1 + (q 2) ^ 2) := by positivity
    have hnn2 : 0 ≤ a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
        (q 0 * v_p 1 - q 1 * v_p 0) * (q 0 * v_p 1 - q 1 * v_p 0) := by
      have h1 : (q 0 * v_p 1 - q 1 * v_p 0) * (q 0 * v_p 1 - q 1 * v_p 0) =
          (q 0 * v_p 1 - q 1 * v_p 0) ^ 2 := (sq _).symm
      have h2 : 0 ≤ a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) := by positivity
      nlinarith only [h1, h2, sq_nonneg (q 0 * v_p 1 - q 1 * v_p 0)]
    have hvp_sq : ‖v_p‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith only [hnhek, hpos1, hnn2, sq_nonneg ‖v_p‖]) (sq_nonneg _)
    have hvp_zero : v_p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hvp_sq)
    have hu'_zero : u' = 0 := by
      rw [hu'_eq, modelShell_fderiv_psi0_orthog hq_S2 hqv_p, hvp_zero, smul_zero]
      ext μ; revert μ; refine forall_fin4_sc rfl rfl rfl rfl
    exact sub_eq_zero.mp hu'_zero
  let L_inv := (g_W w₁)⁻¹ * L_inf.transpose * g_W w₂
  have hzero_quad : ∀ v : Vec4, quadForm4 (0 : Matrix (Fin 4) (Fin 4) ℝ) v = 0 := by
    intro v; unfold quadForm4 bilinForm4; simp
  have hL_rank1 : ∀ v : Vec4, matAct4 L_inf v = ((matAct4 L_inf v) 0) • K_W w₂ := by
    intro v
    apply hcone w₂ hw₂ hw₂_0 (matAct4 L_inf v) (hdf_L v)
    unfold quadForm4
    rw [bilinForm4_matAct4_both, hiso_L]
    exact hzero_quad v
  have hLinv_rank1 : ∀ u : Vec4, matAct4 L_inv u = ((matAct4 L_inv u) 0) • K_W w₁ := by
    intro u
    apply hcone w₁ hw₁ hw₁_0 (matAct4 L_inv u) (hdf_Linv u)
    unfold quadForm4
    rw [bilinForm4_matAct4_both, hiso_Linv]
    exact hzero_quad u
  let u₀ := modelShellL04 a₀ w₂
  let c₀ : ℝ := (matAct4 L_inv u₀) 0
  have hL_form : ∀ v : Vec4,
      matAct4 L_inf v = (c₀ * bilinForm4 (g_W w₁) (K_W w₁) v) • K_W w₂ := by
    intro v
    have h1 : bilinForm4 (g_W w₂) (matAct4 L_inf v) u₀ = (matAct4 L_inf v) 0 := by
      conv_lhs => rw [hL_rank1 v]
      have hbil_sm : bilinForm4 (g_W w₂) (((matAct4 L_inf v) 0) • K_W w₂) u₀ =
          ((matAct4 L_inf v) 0) * bilinForm4 (g_W w₂) (K_W w₂) u₀ := by
        unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      have hKL2 : bilinForm4 (g_W w₂) (K_W w₂) u₀ = 1 := hKL₀_H2 w₂ (hH₀_sub2 hw₂)
      rw [hbil_sm, hKL2, mul_one]
    have h2 : bilinForm4 (g_W w₂) (matAct4 L_inf v) u₀ =
        c₀ * bilinForm4 (g_W w₁) (K_W w₁) v := by
      have hGi : g_W w₁ * (g_W w₁)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hgW_det w₁ (hU₀_sub hw₁.1)))
      have hadj : bilinForm4 (g_W w₁) v (matAct4 L_inv u₀) =
          bilinForm4 (g_W w₂) (matAct4 L_inf v) u₀ := by
        rw [bilinForm4_matAct4_right, bilinForm4_matAct4_left]
        dsimp only [L_inv]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGi, Matrix.one_mul]
      rw [← hadj, hLinv_rank1 u₀]
      unfold bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [(hgW_symm w₁ (hU₀_sub hw₁.1)).apply ν μ]; ring
    rw [hL_rank1 v, ← h1, h2]
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    apply hL_ne
    ext i j
    have hv := congr_arg (fun x : Vec4 => x i) (hL_form (basisVec4 j))
    rw [hc0, zero_mul, zero_smul] at hv
    simpa [matAct4, Fin.sum_univ_four, basisVec4_coord_sc] using hv
  have hev1 := modelShell_horizon_rainich_eval hr₂_pos hr₂_half ha₀ hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit w₁ (hH₀_sub2 hw₁)
  have hev2 := modelShell_horizon_rainich_eval hr₂_pos hr₂_half ha₀ hσ_sign
    hVacW hflowT_g hflowZ_g hKZ_deriv hWit w₂ (hH₀_sub2 hw₂)
  let y₁ := (radProjS2 (spatialVec3 w₁)) 2
  let y₂ := (radProjS2 (spatialVec3 w₂)) 2
  have h1y1_pos : 0 < 1 + y₁ ^ 2 := by positivity
  have h1y2_pos : 0 < 1 + y₂ ^ 2 := by positivity
  have hy_sq_eq : (1 + y₁ ^ 2) ^ 2 = (1 + y₂ ^ 2) ^ 2 := by
    have hμ : 8 * Ω_rot ^ 2 / (1 + y₁ ^ 2) ^ 2 = 8 * Ω_rot ^ 2 / (1 + y₂ ^ 2) ^ 2 := by
      rw [← hev1.2.1, ← hev2.2.1]; exact hμ_eq
    rw [div_eq_div_iff (pow_ne_zero 2 h1y1_pos.ne') (pow_ne_zero 2 h1y2_pos.ne')] at hμ
    have h8Ω : 8 * Ω_rot ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩ_ne)
    exact mul_left_cancel₀ h8Ω hμ.symm
  have hy12_sq : y₁ ^ 2 = y₂ ^ 2 := by
    have h1 := (sq_eq_sq₀ h1y1_pos.le h1y2_pos.le).mp hy_sq_eq
    linarith only [h1]
  have hcomm_vec : matAct4 (papapetrouMixed4 g_W modelShellT4 w₂)
      (matAct4 L_inf (modelShellL04 a₀ w₁)) =
      matAct4 L_inf
        (matAct4 (papapetrouMixed4 g_W modelShellT4 w₁) (modelShellL04 a₀ w₁)) := by
    rw [← matAct4_mul, ← matAct4_mul, hM_comm]
  have hKL1 : bilinForm4 (g_W w₁) (K_W w₁) (modelShellL04 a₀ w₁) = 1 :=
    hKL₀_H2 w₁ (hH₀_sub2 hw₁)
  rw [hL_form (modelShellL04 a₀ w₁), hKL1, mul_one,
      matAct4_smul_vec, hev2.2.2.2.1, smul_smul,
      hL_form (matAct4 (papapetrouMixed4 g_W modelShellT4 w₁) (modelShellL04 a₀ w₁)),
      hev1.2.2.2.2] at hcomm_vec
  have hcomm_v := congr_arg (fun v : Vec4 => v 0) hcomm_vec
  have hKw2_0 : (K_W w₂) 0 = 1 := by
    simp [K_W, collarHorizonGen4, modelShellT4, modelShellZ4, basisVec4_coord_sc, mkVec4]
  have hKw2_0' : (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot w₂) 0 = 1 := hKw2_0
  simp only [PiLp.smul_apply, smul_eq_mul, hKw2_0, hKw2_0', mul_one] at hcomm_v
  change c₀ * (σ_sign * Ω_rot * 4 * (1 - y₂ ^ 2) / (1 + y₂ ^ 2) ^ 2) =
      c₀ * -(σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) ^ 2) at hcomm_v
  rw [← hy12_sq] at hcomm_v
  have hσ_ne : σ_sign ≠ 0 := by rcases hσ_sign with rfl | rfl <;> norm_num
  have h1y1_zero : 1 - y₁ ^ 2 = 0 := by
    have h1 : c₀ * (σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) ^ 2) -
        c₀ * -(σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) ^ 2) = 0 :=
      sub_eq_zero.mpr hcomm_v
    have h2 : (2 * c₀ * σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2)) / (1 + y₁ ^ 2) ^ 2 = 0 := by
      have hrw : c₀ * (σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) ^ 2) -
          c₀ * -(σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) ^ 2) =
          (2 * c₀ * σ_sign * Ω_rot * 4 * (1 - y₁ ^ 2)) / (1 + y₁ ^ 2) ^ 2 := by ring
      rwa [hrw] at h1
    rw [div_eq_zero_iff] at h2
    have hnum := h2.resolve_right (pow_ne_zero 2 h1y1_pos.ne')
    have hfac : 2 * c₀ * σ_sign * Ω_rot * 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc₀_ne) hσ_ne) hΩ_ne)
        (by norm_num)
    exact (mul_eq_zero.mp hnum).resolve_left hfac
  have hy1_sq1 : y₁ ^ 2 = 1 := by linarith only [h1y1_zero]
  have hy2_sq1 : y₂ ^ 2 = 1 := by linarith only [hy1_sq1, hy12_sq]
  have hpole_of_ysq : ∀ w ∈ H₀, w 0 = 0 → ((radProjS2 (spatialVec3 w)) 2) ^ 2 = 1 →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ w = mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s) := by
    intro w hw hw0 hysq
    have hsp_ne : spatialVec3 w ≠ 0 := (modelShellCollar4_radius_bounds hr₀_half hw.1).2.2.1
    let q := radProjS2 (spatialVec3 w)
    have hq_norm : ‖q‖ = 1 := radProjS2_mem_unitSphere2 hsp_ne
    have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
      have h1 : ‖q‖ ^ 2 = 1 := by rw [hq_norm]; norm_num
      rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
           Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
           sq_abs, sq_abs, sq_abs] at h1
    change (q 2) ^ 2 = 1 at hysq
    have hq0 : q 0 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith only [hq_sum, hysq, sq_nonneg (q 1)]) (sq_nonneg _))
    have hq1 : q 1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith only [hq_sum, hysq, sq_nonneg (q 0)]) (sq_nonneg _))
    have hs_cases : q 2 = 1 ∨ q 2 = -1 := sq_eq_one_iff.mp hysq
    have hq_mk : q = mkVec3 0 0 (q 2) := by
      ext i; fin_cases i <;> simp [mkVec3, hq0, hq1]
    have hR_w : shellRadius4 w = 2 := by
      have h1 : modelShellRfn4 w = 0 := hw.2
      unfold modelShellRfn4 at h1; linarith only [h1]
    have hsp_w : spatialVec3 w = (2 : ℝ) • q := by
      dsimp only [q, radProjS2]
      change spatialVec3 w = (2 : ℝ) • ((shellRadius4 w)⁻¹ • spatialVec3 w)
      rw [hR_w, smul_smul]; norm_num
    refine ⟨q 2, hs_cases, ?_⟩
    rw [← hq_mk, ← hsp_w, ← hw0, mkShell4_spatialVec3]
  rcases hpole_of_ysq w₁ hw₁ hw₁_0 hy1_sq1 with ⟨s₁, hs₁, hw₁_eq⟩
  rcases hpole_of_ysq w₂ hw₂ hw₂_0 hy2_sq1 with ⟨s₂, hs₂, hw₂_eq⟩
  exact ⟨s₁, hs₁, s₂, hs₂, hw₁_eq, hw₂_eq⟩

private lemma matAct4_add_vec (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) :
    matAct4 A (u + v) = matAct4 A u + matAct4 A v := by
  ext i; simp only [matAct4_apply, PiLp.add_apply, Fin.sum_univ_four]; ring

private def poleRainichFrameMat4 (P : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match j with
    | ⟨0, _⟩ => u i
    | ⟨1, _⟩ => (matAct4 (1 - P) (basisVec4 1)) i
    | ⟨2, _⟩ => (matAct4 (1 - P) (basisVec4 2)) i
    | ⟨3, _⟩ => (matAct4 P (basisVec4 3)) i

private lemma poleRainichFrameMat4_properties
    {P : Matrix (Fin 4) (Fin 4) ℝ} {u : Vec4}
    (hP_idem : P * P = P) (hu_P : matAct4 P u = u) :
    poleRainichFrameMat4 !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
        (basisVec4 0) = 1 ∧
    (∀ j : Fin 4, matAct4 (poleRainichFrameMat4 P u) (basisVec4 j) =
      match j with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => matAct4 (1 - P) (basisVec4 1)
      | ⟨2, _⟩ => matAct4 (1 - P) (basisVec4 2)
      | ⟨3, _⟩ => matAct4 P (basisVec4 3)) ∧
    ((poleRainichFrameMat4 P u).det ≠ 0 →
      let F := poleRainichFrameMat4 P u
      (∀ x : Vec4, matAct4 P x = x →
        x = ((matAct4 F⁻¹ x) 0) • u + ((matAct4 F⁻¹ x) 3) • matAct4 P (basisVec4 3)) ∧
      (∀ y : Vec4, matAct4 P y = 0 →
        y = ((matAct4 F⁻¹ y) 1) • matAct4 (1 - P) (basisVec4 1) +
            ((matAct4 F⁻¹ y) 2) • matAct4 (1 - P) (basisVec4 2)) ∧
      (∀ L : Matrix (Fin 4) (Fin 4) ℝ, L = (L * F) * F⁻¹)) := by
  have hP_1mP : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  have h1mP_P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self]
  have h0_act : ∀ v : Vec4, matAct4 (0 : Matrix (Fin 4) (Fin 4) ℝ) v = 0 := by
    intro v; ext i; simp [matAct4]
  have hF_one : poleRainichFrameMat4 !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
      (basisVec4 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [poleRainichFrameMat4, matAct4, basisVec4_coord_sc, Matrix.one_apply]
  have hF_cols : ∀ j : Fin 4, matAct4 (poleRainichFrameMat4 P u) (basisVec4 j) =
      match j with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => matAct4 (1 - P) (basisVec4 1)
      | ⟨2, _⟩ => matAct4 (1 - P) (basisVec4 2)
      | ⟨3, _⟩ => matAct4 P (basisVec4 3) := by
    intro j; fin_cases j <;>
      (ext i; simp [matAct4, basisVec4_coord_sc, poleRainichFrameMat4])
  refine ⟨hF_one, hF_cols, ?_⟩
  intro hdet F
  have hFFi : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hdet)
  have hexpand : ∀ v : Vec4,
      v = ((matAct4 F⁻¹ v) 0) • u +
          ((matAct4 F⁻¹ v) 1) • matAct4 (1 - P) (basisVec4 1) +
          ((matAct4 F⁻¹ v) 2) • matAct4 (1 - P) (basisVec4 2) +
          ((matAct4 F⁻¹ v) 3) • matAct4 P (basisVec4 3) := by
    intro v
    let c := matAct4 F⁻¹ v
    have hFc : matAct4 F c = v := by rw [← matAct4_mul, hFFi, matAct4_one]
    have hc_sum : c = (c 0) • basisVec4 0 + (c 1) • basisVec4 1 +
        (c 2) • basisVec4 2 + (c 3) • basisVec4 3 := by
      ext i; fin_cases i <;> simp [basisVec4_coord_sc]
    change v = (c 0) • u + (c 1) • matAct4 (1 - P) (basisVec4 1) +
        (c 2) • matAct4 (1 - P) (basisVec4 2) + (c 3) • matAct4 P (basisVec4 3)
    rw [← hFc]
    conv_lhs => rw [hc_sum]
    rw [matAct4_add_vec, matAct4_add_vec, matAct4_add_vec,
        matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec,
        hF_cols 0, hF_cols 1, hF_cols 2, hF_cols 3]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h1 := congr_arg (matAct4 P) (hexpand x)
    rw [hx, matAct4_add_vec, matAct4_add_vec, matAct4_add_vec,
        matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec,
        hu_P, ← matAct4_mul, hP_1mP, h0_act, ← matAct4_mul, hP_1mP, h0_act,
        ← matAct4_mul, hP_idem] at h1
    simpa only [smul_zero, add_zero] using h1
  · intro y hy
    have h1mP_y : matAct4 (1 - P) y = y := by
      rw [matAct4_sub, matAct4_one, hy, sub_zero]
    have h1mP_u : matAct4 (1 - P) u = 0 := by
      rw [matAct4_sub, matAct4_one, hu_P, sub_self]
    have h1mP_idem : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, hP_1mP, sub_zero]
    have h1 := congr_arg (matAct4 (1 - P)) (hexpand y)
    rw [h1mP_y, matAct4_add_vec, matAct4_add_vec, matAct4_add_vec,
        matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec, matAct4_smul_vec,
        h1mP_u, smul_zero, zero_add, ← matAct4_mul, h1mP_idem, ← matAct4_mul, h1mP_idem,
        ← matAct4_mul, h1mP_P, h0_act] at h1
    simpa only [smul_zero, zero_add, add_zero] using h1
  · intro L
    rw [Matrix.mul_assoc, hFFi, Matrix.mul_one]

private lemma pole_beta_sign_of_bounds
    {a₀ s₁ s₂ α β Q B₁ B₂ Ψ_t rat X Y : ℝ}
    (ha₀ : 0 < a₀) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hb1 : B₁ = α * Q + β * B₂)
    (hβsq_b : |β ^ 2 - 1| < 1 / 8)
    (hB1_b : |B₁ - 2 * s₁ * a₀ ^ 2| < a₀ ^ 2 / 2)
    (hB2_b : |B₂ - 2 * s₂ * a₀ ^ 2| < a₀ ^ 2 / 2)
    (hΨ_b : |Ψ_t| < 1 / 12)
    (hrat_b : |rat - 1| < 1 / 16)
    (hfd1_b : |X - (-4 * s₁ * a₀ ^ 2)| < a₀ ^ 2)
    (hfd2_b : |Y - (-4 * s₂ * a₀ ^ 2)| < a₀ ^ 2 / 4)
    (hfd_eq : X = (α * Q) * Ψ_t + β * rat * Y) :
    0 ≤ β * (s₁ * s₂) := by
  have ha2_pos : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  by_contra hneg_not
  have hneg : β * (s₁ * s₂) < 0 := not_le.mp hneg_not
  have hs12_sq : (s₁ * s₂) ^ 2 = 1 := by rw [mul_pow, hs₁_sq, hs₂_sq, mul_one]
  have hβ_close : |β + s₁ * s₂| < 1 / 8 := by
    have hprod_pos : 1 ≤ |β - s₁ * s₂| := by
      have hsq_diff : (β - s₁ * s₂) ^ 2 = β ^ 2 - 2 * (β * (s₁ * s₂)) + 1 := by
        calc (β - s₁ * s₂) ^ 2 = β ^ 2 - 2 * (β * (s₁ * s₂)) + (s₁ * s₂) ^ 2 := by ring
          _ = β ^ 2 - 2 * (β * (s₁ * s₂)) + 1 := by rw [hs12_sq]
      have hge1 : 1 ^ 2 ≤ |β - s₁ * s₂| ^ 2 := by
        rw [sq_abs, hsq_diff]
        rcases abs_lt.mp hβsq_b with ⟨hl, _⟩
        nlinarith only [hl, hneg]
      exact (sq_le_sq₀ zero_le_one (abs_nonneg _)).mp hge1
    have hfac : |β ^ 2 - 1| = |β + s₁ * s₂| * |β - s₁ * s₂| := by
      have h1 : β ^ 2 - 1 = (β + s₁ * s₂) * (β - s₁ * s₂) := by
        calc β ^ 2 - 1 = β ^ 2 - (s₁ * s₂) ^ 2 := by rw [hs12_sq]
          _ = (β + s₁ * s₂) * (β - s₁ * s₂) := by ring
      rw [h1, abs_mul]
    nlinarith only [hβsq_b, hprod_pos, hfac, abs_nonneg (β + s₁ * s₂)]
  have hβ_abs : |β| < 9 / 8 := by
    have hs12_abs : |s₁ * s₂| = 1 := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hs12_sq, Real.sqrt_one]
    have h1 := abs_sub_abs_le_abs_sub β (-(s₁ * s₂))
    rw [sub_neg_eq_add, abs_neg, hs12_abs] at h1
    linarith only [h1, hβ_close]
  have hB1_abs : |B₁| < 3 * a₀ ^ 2 := by
    have hs1_abs : |2 * s₁ * a₀ ^ 2| = 2 * a₀ ^ 2 := by
      rcases hs₁ with rfl | rfl <;> simp [abs_of_pos ha2_pos]
    have h1 := abs_sub_abs_le_abs_sub B₁ (2 * s₁ * a₀ ^ 2)
    rw [hs1_abs] at h1; linarith only [h1, hB1_b, ha2_pos]
  have hB2_abs : |B₂| < 3 * a₀ ^ 2 := by
    have hs2_abs : |2 * s₂ * a₀ ^ 2| = 2 * a₀ ^ 2 := by
      rcases hs₂ with rfl | rfl <;> simp [abs_of_pos ha2_pos]
    have h1 := abs_sub_abs_le_abs_sub B₂ (2 * s₂ * a₀ ^ 2)
    rw [hs2_abs] at h1; linarith only [h1, hB2_b, ha2_pos]
  have hαQ_bd : |α * Q| < 7 * a₀ ^ 2 := by
    have h1 : α * Q = B₁ - β * B₂ := by linarith only [hb1]
    rw [h1]
    calc |B₁ - β * B₂| ≤ |B₁| + |β| * |B₂| := by
          simpa only [abs_mul] using abs_sub B₁ (β * B₂)
      _ < 3 * a₀ ^ 2 + (9 / 8) * (3 * a₀ ^ 2) := by
          nlinarith only [hB1_abs, hβ_abs, hB2_abs, abs_nonneg β, ha2_pos]
      _ < 7 * a₀ ^ 2 := by linarith only [ha2_pos]
  have hterm1_bd : |(α * Q) * Ψ_t| < a₀ ^ 2 := by
    rw [abs_mul]
    nlinarith only [hαQ_bd, hΨ_b, abs_nonneg (α * Q), abs_nonneg Ψ_t, ha2_pos]
  have hterm2_close : |β * rat * Y - 4 * s₁ * a₀ ^ 2| < 2 * a₀ ^ 2 := by
    have hY_abs : |Y| < 5 * a₀ ^ 2 := by
      have hs2_4 : |-4 * s₂ * a₀ ^ 2| = 4 * a₀ ^ 2 := by
        rcases hs₂ with rfl | rfl <;> simp [abs_mul, abs_of_pos ha2_pos]
      have h1 := abs_sub_abs_le_abs_sub Y (-4 * s₂ * a₀ ^ 2)
      rw [hs2_4] at h1; linarith only [h1, hfd2_b, ha2_pos]
    have hrat_abs : |rat| < 17 / 16 := by
      have h1 := abs_sub_abs_le_abs_sub rat 1
      norm_num at h1; linarith only [h1, hrat_b]
    have h4s : (-(s₁ * s₂)) * 1 * (-4 * s₂ * a₀ ^ 2) = 4 * s₁ * a₀ ^ 2 := by
      calc (-(s₁ * s₂)) * 1 * (-4 * s₂ * a₀ ^ 2) = 4 * s₁ * s₂ ^ 2 * a₀ ^ 2 := by ring
        _ = 4 * s₁ * a₀ ^ 2 := by rw [hs₂_sq]; ring
    have hsplit : β * rat * Y - 4 * s₁ * a₀ ^ 2 =
        (β + s₁ * s₂) * rat * Y +
        (-(s₁ * s₂)) * (rat - 1) * Y +
        (-(s₁ * s₂)) * 1 * (Y - (-4 * s₂ * a₀ ^ 2)) := by
      rw [← h4s]; ring
    have hs12_abs : |-(s₁ * s₂)| = 1 := by
      rw [abs_neg, ← Real.sqrt_sq (abs_nonneg _), sq_abs, hs12_sq, Real.sqrt_one]
    rw [hsplit]
    have htri1 := abs_add_le
      ((β + s₁ * s₂) * rat * Y + (-(s₁ * s₂)) * (rat - 1) * Y)
      ((-(s₁ * s₂)) * 1 * (Y - (-4 * s₂ * a₀ ^ 2)))
    have htri2 := abs_add_le
      ((β + s₁ * s₂) * rat * Y)
      ((-(s₁ * s₂)) * (rat - 1) * Y)
    simp only [abs_mul, hs12_abs, abs_one, one_mul] at htri1 htri2
    have hp1 : |β + s₁ * s₂| * |rat| * |Y| < (1 / 8) * (17 / 16) * (5 * a₀ ^ 2) := by
      have h12 : |β + s₁ * s₂| * |rat| < (1 / 8) * (17 / 16) := by
        nlinarith only [hβ_close, hrat_abs, abs_nonneg (β + s₁ * s₂), abs_nonneg rat]
      nlinarith only [h12, hY_abs, abs_nonneg (β + s₁ * s₂), abs_nonneg rat,
        abs_nonneg Y, ha2_pos]
    have hp2 : |rat - 1| * |Y| < (1 / 16) * (5 * a₀ ^ 2) := by
      nlinarith only [hrat_b, hY_abs, abs_nonneg (rat - 1), abs_nonneg Y, ha2_pos]
    nlinarith only [htri1, htri2, hp1, hp2, hfd2_b, ha2_pos]
  have h8a2 : |(-4 * s₁ * a₀ ^ 2) - (4 * s₁ * a₀ ^ 2)| = 8 * a₀ ^ 2 := by
    have hrw : (-4 * s₁ * a₀ ^ 2) - (4 * s₁ * a₀ ^ 2) = -(8 * a₀ ^ 2) * s₁ := by ring
    rw [hrw, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hs1_abs : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    rw [hs1_abs, mul_one]
  have hgap : |(-4 * s₁ * a₀ ^ 2) - (4 * s₁ * a₀ ^ 2)| ≤
      |X - (-4 * s₁ * a₀ ^ 2)| + |(α * Q) * Ψ_t| + |β * rat * Y - 4 * s₁ * a₀ ^ 2| := by
    have hrw : (-4 * s₁ * a₀ ^ 2) - (4 * s₁ * a₀ ^ 2) =
        -(X - (-4 * s₁ * a₀ ^ 2)) + ((α * Q) * Ψ_t) + (β * rat * Y - 4 * s₁ * a₀ ^ 2) := by
      linarith only [hfd_eq]
    rw [hrw]
    have ht1 := abs_add_le
      (-(X - (-4 * s₁ * a₀ ^ 2)) + ((α * Q) * Ψ_t))
      (β * rat * Y - 4 * s₁ * a₀ ^ 2)
    have ht2 := abs_add_le
      (-(X - (-4 * s₁ * a₀ ^ 2)))
      ((α * Q) * Ψ_t)
    rw [abs_neg] at ht2
    linarith only [ht1, ht2]
  rw [h8a2] at hgap
  linarith only [hgap, hfd1_b, hterm1_bd, hterm2_close, ha2_pos]

private lemma modelShell_pole_blowup_contradiction
    {g_W : Sym2Field4} {a₀ r_0 s₁ s₂ : ℝ}
    (ha₀ : 0 < a₀) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hgW_cont : ∀ a b : Fin 4, ContinuousOn (fun z => g_W z a b) (modelShellCollar4 r_0))
    (hgW_symm : ∀ z ∈ modelShellCollar4 r_0, (g_W z).IsSymm)
    (hPW_cont : ∀ a b : Fin 4,
      ContinuousOn (fun z => papapetrouProjPlus4 g_W modelShellT4 z a b) (modelShellCollar4 r_0))
    (huW_cont : ContinuousOn (papapetrouProjVec4 g_W modelShellT4) (modelShellCollar4 r_0))
    (hPW_idem : ∀ z ∈ modelShellCollar4 r_0,
      papapetrouProjPlus4 g_W modelShellT4 z * papapetrouProjPlus4 g_W modelShellT4 z =
        papapetrouProjPlus4 g_W modelShellT4 z)
    (hpole : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      let U₀ := modelShellCollar4 r_0
      let P_W := papapetrouProjPlus4 g_W modelShellT4
      let u_W := papapetrouProjVec4 g_W modelShellT4
      let Q_W := papapetrouNormScalar4 g_W modelShellT4
      let Ψ_u : Vec4 → ℝ := fun z => fderiv ℝ Q_W z (u_W z)
      let p_s := mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s)
      P_W p_s = !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] ∧
      u_W p_s = basisVec4 0 ∧
      g_W p_s 0 0 = 0 ∧
      g_W p_s 0 3 = 2 * s * a₀ ^ 2 ∧
      g_W p_s 3 3 = 0 ∧
      (∀ v : Vec4, v 0 = 0 → v 3 = 0 →
        (a₀ ^ 2 / 2) * ((v 1) ^ 2 + (v 2) ^ 2) ≤ quadForm4 (g_W p_s) v) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ U₀, z 0 = 0 → modelShellRfn4 z ≠ 0 → ‖z - p_s‖ < δ →
        |Q_W z / (modelShellRfn4 z) ^ 2 - (-2 * a₀ ^ 2)| < ε ∧
        (∀ μ : Fin 4,
          |(modelShellRfn4 z)⁻¹ * pderiv4 μ Q_W z -
            (-4 * s * a₀ ^ 2 * (if μ = 3 then 1 else 0))| < ε) ∧
        |Ψ_u z / (modelShellRfn4 z) ^ 3| < ε))
    {z₁ z₂ : ℕ → Vec4} {L : ℕ → Matrix (Fin 4) (Fin 4) ℝ}
    (hz_mem : ∀ k : ℕ,
      z₁ k ∈ modelShellCollar4 r_0 ∧ z₂ k ∈ modelShellCollar4 r_0 ∧
      (z₁ k) 0 = 0 ∧ (z₂ k) 0 = 0 ∧
      modelShellRfn4 (z₁ k) ≠ 0 ∧ modelShellRfn4 (z₂ k) ≠ 0 ∧
      0 < modelShellRfn4 (z₁ k) * modelShellRfn4 (z₂ k))
    (hp₁_mem : mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₁) ∈ modelShellCollar4 r_0)
    (hp₂_mem : mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₂) ∈ modelShellCollar4 r_0)
    (hz₁_lim : Tendsto z₁ atTop (𝓝 (mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₁))))
    (hz₂_lim : Tendsto z₂ atTop (𝓝 (mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₂))))
    (hM_top : Tendsto (fun k => matEntrySum4 (L k)) atTop atTop)
    (hL_props : ∀ k : ℕ,
      (L k).transpose * g_W (z₂ k) * L k = g_W (z₁ k) ∧
      papapetrouProjPlus4 g_W modelShellT4 (z₂ k) * L k =
        L k * papapetrouProjPlus4 g_W modelShellT4 (z₁ k) ∧
      papapetrouProjVec4 g_W modelShellT4 (z₂ k) =
        matAct4 (L k) (papapetrouProjVec4 g_W modelShellT4 (z₁ k)) ∧
      papapetrouNormScalar4 g_W modelShellT4 (z₁ k) =
        papapetrouNormScalar4 g_W modelShellT4 (z₂ k) ∧
      (∀ v : Vec4,
        fderiv ℝ (papapetrouNormScalar4 g_W modelShellT4) (z₂ k) (matAct4 (L k) v) =
          fderiv ℝ (papapetrouNormScalar4 g_W modelShellT4) (z₁ k) v)) :
    False := by
  let U₀ := modelShellCollar4 r_0
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  let P_W := papapetrouProjPlus4 g_W modelShellT4
  let u_W := papapetrouProjVec4 g_W modelShellT4
  let Q_W := papapetrouNormScalar4 g_W modelShellT4
  let Ψ_u : Vec4 → ℝ := fun z => fderiv ℝ Q_W z (u_W z)
  let p₁ := mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₁)
  let p₂ := mkShell4 0 ((2 : ℝ) • mkVec3 0 0 s₂)
  let r₁ : ℕ → ℝ := fun k => modelShellRfn4 (z₁ k)
  let r₂ : ℕ → ℝ := fun k => modelShellRfn4 (z₂ k)
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  rcases hpole s₁ hs₁ with ⟨hP_p1, hu_p1, hg00_p1, hg03_p1, hg33_p1, _, hlim_p1⟩
  rcases hpole s₂ hs₂ with ⟨hP_p2, hu_p2, hg00_p2, hg03_p2, hg33_p2, hperp_p2, hlim_p2⟩
  change P_W p₁ = _ at hP_p1
  change u_W p₁ = _ at hu_p1
  change g_W p₁ 0 0 = 0 at hg00_p1
  change g_W p₁ 0 3 = 2 * s₁ * a₀ ^ 2 at hg03_p1
  change g_W p₁ 3 3 = 0 at hg33_p1
  change P_W p₂ = _ at hP_p2
  change u_W p₂ = _ at hu_p2
  change g_W p₂ 0 0 = 0 at hg00_p2
  change g_W p₂ 0 3 = 2 * s₂ * a₀ ^ 2 at hg03_p2
  change g_W p₂ 3 3 = 0 at hg33_p2
  have hQ1_r2 : Tendsto (fun k => Q_W (z₁ k) / (r₁ k) ^ 2) atTop (𝓝 (-2 * a₀ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hlim_p1 ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.tendsto_atTop.mp hz₁_lim δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hd : ‖z₁ k - p₁‖ < δ := by simpa [dist_eq_norm] using hN k hk
    exact (hδ (z₁ k) (hz_mem k).1 (hz_mem k).2.2.1 (hz_mem k).2.2.2.2.1 hd).1
  have hQ2_r2 : Tendsto (fun k => Q_W (z₂ k) / (r₂ k) ^ 2) atTop (𝓝 (-2 * a₀ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hlim_p2 ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.tendsto_atTop.mp hz₂_lim δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hd : ‖z₂ k - p₂‖ < δ := by simpa [dist_eq_norm] using hN k hk
    exact (hδ (z₂ k) (hz_mem k).2.1 (hz_mem k).2.2.2.1 (hz_mem k).2.2.2.2.2.1 hd).1
  have hpdQ1_lim : ∀ μ : Fin 4,
      Tendsto (fun k => (r₁ k)⁻¹ * pderiv4 μ Q_W (z₁ k)) atTop
        (𝓝 (-4 * s₁ * a₀ ^ 2 * (if μ = 3 then 1 else 0))) := by
    intro μ; rw [Metric.tendsto_atTop]; intro ε hε
    rcases hlim_p1 ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.tendsto_atTop.mp hz₁_lim δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hd : ‖z₁ k - p₁‖ < δ := by simpa [dist_eq_norm] using hN k hk
    exact (hδ (z₁ k) (hz_mem k).1 (hz_mem k).2.2.1 (hz_mem k).2.2.2.2.1 hd).2.1 μ
  have hpdQ2_lim : ∀ μ : Fin 4,
      Tendsto (fun k => (r₂ k)⁻¹ * pderiv4 μ Q_W (z₂ k)) atTop
        (𝓝 (-4 * s₂ * a₀ ^ 2 * (if μ = 3 then 1 else 0))) := by
    intro μ; rw [Metric.tendsto_atTop]; intro ε hε
    rcases hlim_p2 ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.tendsto_atTop.mp hz₂_lim δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hd : ‖z₂ k - p₂‖ < δ := by simpa [dist_eq_norm] using hN k hk
    exact (hδ (z₂ k) (hz_mem k).2.1 (hz_mem k).2.2.2.1 (hz_mem k).2.2.2.2.2.1 hd).2.1 μ
  have hΨ2_lim : Tendsto (fun k => Ψ_u (z₂ k) / (r₂ k) ^ 3) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases hlim_p2 ε hε with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.tendsto_atTop.mp hz₂_lim δ hδ_pos with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hd : ‖z₂ k - p₂‖ < δ := by simpa [dist_eq_norm] using hN k hk
    exact (hδ (z₂ k) (hz_mem k).2.1 (hz_mem k).2.2.2.1 (hz_mem k).2.2.2.2.2.1 hd).2.2
  have hm2a_ne : -2 * a₀ ^ 2 ≠ 0 := by have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀; linarith only [hp]
  have hrat_sq : Tendsto (fun k => (r₂ k / r₁ k) ^ 2) atTop (𝓝 1) := by
    have hquot : Tendsto (fun k => (Q_W (z₁ k) / (r₁ k) ^ 2) / (Q_W (z₂ k) / (r₂ k) ^ 2))
        atTop (𝓝 ((-2 * a₀ ^ 2) / (-2 * a₀ ^ 2))) := hQ1_r2.div hQ2_r2 hm2a_ne
    rw [div_self hm2a_ne] at hquot
    have hev_q2 : ∀ᶠ k in atTop, Q_W (z₂ k) / (r₂ k) ^ 2 ≠ 0 :=
      hQ2_r2.eventually_ne hm2a_ne
    refine hquot.congr' ?_
    filter_upwards [hev_q2] with k hq2_ne
    have hQ_ne : Q_W (z₂ k) ≠ 0 := fun h0 => by rw [h0, zero_div] at hq2_ne; exact hq2_ne rfl
    have hr1_ne : r₁ k ≠ 0 := (hz_mem k).2.2.2.2.1
    have hr2_ne : r₂ k ≠ 0 := (hz_mem k).2.2.2.2.2.1
    dsimp only [Q_W] at hQ_ne ⊢
    rw [(hL_props k).2.2.2.1]
    field_simp [hQ_ne, hr1_ne, hr2_ne]
  have hrat_lim : Tendsto (fun k => r₂ k / r₁ k) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hrat_sq ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hb := hN k hk
    rw [Real.dist_eq] at hb ⊢
    have hpos : 0 < r₂ k / r₁ k := by
      have hpr : 0 < r₁ k * r₂ k := (hz_mem k).2.2.2.2.2.2
      have hr1_sq : 0 < (r₁ k) ^ 2 := sq_pos_of_ne_zero (hz_mem k).2.2.2.2.1
      have hrw : r₂ k / r₁ k = (r₁ k * r₂ k) / (r₁ k) ^ 2 := by
        field_simp [(hz_mem k).2.2.2.2.1]
      rw [hrw]; exact div_pos hpr hr1_sq
    have hle : |r₂ k / r₁ k - 1| ≤ |(r₂ k / r₁ k) ^ 2 - 1| := by
      have hfac : (r₂ k / r₁ k) ^ 2 - 1 = (r₂ k / r₁ k - 1) * (r₂ k / r₁ k + 1) := by ring
      have h1 : 1 ≤ |r₂ k / r₁ k + 1| := by
        rw [abs_of_pos (by linarith only [hpos])]; linarith only [hpos]
      calc |r₂ k / r₁ k - 1|
          = |r₂ k / r₁ k - 1| * 1 := (mul_one _).symm
        _ ≤ |r₂ k / r₁ k - 1| * |r₂ k / r₁ k + 1| :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |(r₂ k / r₁ k) ^ 2 - 1| := by rw [hfac, abs_mul]
    exact lt_of_le_of_lt hle hb
  have hg1_lim : ∀ a b : Fin 4, Tendsto (fun k => g_W (z₁ k) a b) atTop (𝓝 (g_W p₁ a b)) :=
    fun a b => ((hgW_cont a b).continuousAt (hOpenU₀.mem_nhds hp₁_mem)).tendsto.comp hz₁_lim
  have hg2_lim : ∀ a b : Fin 4, Tendsto (fun k => g_W (z₂ k) a b) atTop (𝓝 (g_W p₂ a b)) :=
    fun a b => ((hgW_cont a b).continuousAt (hOpenU₀.mem_nhds hp₂_mem)).tendsto.comp hz₂_lim
  have hP1_lim : ∀ a b : Fin 4, Tendsto (fun k => P_W (z₁ k) a b) atTop (𝓝 (P_W p₁ a b)) :=
    fun a b => ((hPW_cont a b).continuousAt (hOpenU₀.mem_nhds hp₁_mem)).tendsto.comp hz₁_lim
  have hP2_lim : ∀ a b : Fin 4, Tendsto (fun k => P_W (z₂ k) a b) atTop (𝓝 (P_W p₂ a b)) :=
    fun a b => ((hPW_cont a b).continuousAt (hOpenU₀.mem_nhds hp₂_mem)).tendsto.comp hz₂_lim
  have hu1_lim : Tendsto (fun k => u_W (z₁ k)) atTop (𝓝 (basisVec4 0)) := by
    rw [← hu_p1]; exact (huW_cont.continuousAt (hOpenU₀.mem_nhds hp₁_mem)).tendsto.comp hz₁_lim
  have hu2_lim : Tendsto (fun k => u_W (z₂ k)) atTop (𝓝 (basisVec4 0)) := by
    rw [← hu_p2]; exact (huW_cont.continuousAt (hOpenU₀.mem_nhds hp₂_mem)).tendsto.comp hz₂_lim
  let w₁ : ℕ → Vec4 := fun k => matAct4 (P_W (z₁ k)) (basisVec4 3)
  let w₂ : ℕ → Vec4 := fun k => matAct4 (P_W (z₂ k)) (basisVec4 3)
  have hmatAct_lim : ∀ {A : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {A₀ : Matrix (Fin 4) (Fin 4) ℝ}
      (hA : ∀ a b : Fin 4, Tendsto (fun k => A k a b) atTop (𝓝 (A₀ a b))) (v : Vec4),
      Tendsto (fun k => matAct4 (A k) v) atTop (𝓝 (matAct4 A₀ v)) := by
    intro A A₀ hA v
    have hfn : ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
        matAct4 B v = ∑ i : Fin 4, (∑ j : Fin 4, B i j * v j) • basisVec4 i := by
      intro B; ext i; fin_cases i <;> simp [Fin.sum_univ_four, matAct4, basisVec4]
    simp_rw [hfn]
    exact tendsto_finsetSum _ fun i _ =>
      (tendsto_finsetSum _ fun j _ => (hA i j).mul_const (v j)).smul_const (basisVec4 i)
  have hw1_lim : Tendsto w₁ atTop (𝓝 (basisVec4 3)) := by
    have h0 : matAct4 (P_W p₁) (basisVec4 3) = basisVec4 3 := by
      rw [hP_p1]; ext i; fin_cases i <;> simp [matAct4, basisVec4_coord_sc]
    rw [← h0]; exact hmatAct_lim hP1_lim (basisVec4 3)
  have hw2_lim : Tendsto w₂ atTop (𝓝 (basisVec4 3)) := by
    have h0 : matAct4 (P_W p₂) (basisVec4 3) = basisVec4 3 := by
      rw [hP_p2]; ext i; fin_cases i <;> simp [matAct4, basisVec4_coord_sc]
    rw [← h0]; exact hmatAct_lim hP2_lim (basisVec4 3)
  let F₁ : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => poleRainichFrameMat4 (P_W (z₁ k)) (u_W (z₁ k))
  let F₂ : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => poleRainichFrameMat4 (P_W (z₂ k)) (u_W (z₂ k))
  have hF1_lim : Tendsto F₁ atTop (𝓝 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [← (poleRainichFrameMat4_properties (u := u_W (z₁ 0)) (hPW_idem (z₁ 0) (hz_mem 0).1)
      (by dsimp only [u_W]; unfold papapetrouProjVec4; rw [← matAct4_mul, hPW_idem (z₁ 0) (hz_mem 0).1])).1]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp hu1_lim
    · have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₁ k)) a b)
          atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
        intro a b; rw [← hP_p1]; exact tendsto_const_nhds.sub (hP1_lim a b)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim h1mP (basisVec4 1))
    · have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₁ k)) a b)
          atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
        intro a b; rw [← hP_p1]; exact tendsto_const_nhds.sub (hP1_lim a b)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim h1mP (basisVec4 2))
    · have hP' : ∀ a b : Fin 4, Tendsto (fun k => P_W (z₁ k) a b)
          atTop (𝓝 ((!![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) a b)) := by
        intro a b; rw [← hP_p1]; exact hP1_lim a b
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim hP' (basisVec4 3))
  have hF2_lim : Tendsto F₂ atTop (𝓝 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [← (poleRainichFrameMat4_properties (u := u_W (z₂ 0)) (hPW_idem (z₂ 0) (hz_mem 0).2.1)
      (by dsimp only [u_W]; unfold papapetrouProjVec4; rw [← matAct4_mul, hPW_idem (z₂ 0) (hz_mem 0).2.1])).1]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp hu2_lim
    · have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₂ k)) a b)
          atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
        intro a b; rw [← hP_p2]; exact tendsto_const_nhds.sub (hP2_lim a b)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim h1mP (basisVec4 1))
    · have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₂ k)) a b)
          atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
        intro a b; rw [← hP_p2]; exact tendsto_const_nhds.sub (hP2_lim a b)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim h1mP (basisVec4 2))
    · have hP' : ∀ a b : Fin 4, Tendsto (fun k => P_W (z₂ k) a b)
          atTop (𝓝 ((!![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) a b)) := by
        intro a b; rw [← hP_p2]; exact hP2_lim a b
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp (hmatAct_lim hP' (basisVec4 3))
  have hdet_cont : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => A.det) := continuous_id.matrix_det
  have hinv_contAt1 : ContinuousAt (fun A : Matrix (Fin 4) (Fin 4) ℝ => A⁻¹) 1 := by
    have hfn : (fun A : Matrix (Fin 4) (Fin 4) ℝ => A⁻¹) =
        fun A => Ring.inverse A.det • A.adjugate := funext Matrix.inv_def
    rw [hfn]
    have hdet1 : (1 : Matrix (Fin 4) (Fin 4) ℝ).det ≠ 0 := by simp
    have hrinv : ContinuousAt (fun A : Matrix (Fin 4) (Fin 4) ℝ => Ring.inverse A.det) 1 := by
      have hev : (fun A : Matrix (Fin 4) (Fin 4) ℝ => Ring.inverse A.det) =ᶠ[𝓝 1]
          fun A => (A.det)⁻¹ := by
        filter_upwards [(hdet_cont.continuousAt).eventually_ne hdet1] with A hA
        simp [Ring.inverse, hA]
      exact ((hdet_cont.continuousAt).inv₀ hdet1).congr hev.symm
    exact hrinv.smul continuous_id.matrix_adjugate.continuousAt
  have hF1_det_ev : ∀ᶠ k in atTop, (F₁ k).det ≠ 0 :=
    (hdet_cont.tendsto 1 |>.comp hF1_lim).eventually_ne (by simp)
  have hF2_det_ev : ∀ᶠ k in atTop, (F₂ k).det ≠ 0 :=
    (hdet_cont.tendsto 1 |>.comp hF2_lim).eventually_ne (by simp)
  have hF1_inv_lim : Tendsto (fun k => (F₁ k)⁻¹) atTop (𝓝 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := by simp
    rw [← h1]
    exact hinv_contAt1.tendsto.comp hF1_lim
  let α : ℕ → ℝ := fun k => (matAct4 (F₂ k)⁻¹ (matAct4 (L k) (w₁ k))) 0
  let β : ℕ → ℝ := fun k => (matAct4 (F₂ k)⁻¹ (matAct4 (L k) (w₁ k))) 3
  have hx_decomp_ev : ∀ᶠ k in atTop,
      matAct4 (L k) (w₁ k) = (α k) • u_W (z₂ k) + (β k) • w₂ k := by
    filter_upwards [hF2_det_ev] with k hdet2
    have hfp := poleRainichFrameMat4_properties (u := u_W (z₂ k)) (hPW_idem (z₂ k) (hz_mem k).2.1)
      (by dsimp only [u_W]; unfold papapetrouProjVec4; rw [← matAct4_mul, hPW_idem (z₂ k) (hz_mem k).2.1])
    apply (hfp.2.2 hdet2).1
    dsimp only [w₁, P_W]
    rw [← matAct4_mul, (hL_props k).2.1, ← matAct4_mul, Matrix.mul_assoc, hPW_idem (z₁ k) (hz_mem k).1, matAct4_mul]
  let Q_seq : ℕ → ℝ := fun k => Q_W (z₂ k)
  let B₁ : ℕ → ℝ := fun k => bilinForm4 (g_W (z₁ k)) (u_W (z₁ k)) (w₁ k)
  let B₂ : ℕ → ℝ := fun k => bilinForm4 (g_W (z₂ k)) (u_W (z₂ k)) (w₂ k)
  let C₁ : ℕ → ℝ := fun k => quadForm4 (g_W (z₁ k)) (w₁ k)
  let C₂ : ℕ → ℝ := fun k => quadForm4 (g_W (z₂ k)) (w₂ k)
  have hbil_lim : ∀ {M : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {M₀ : Matrix (Fin 4) (Fin 4) ℝ}
      {x y : ℕ → Vec4} {x₀ y₀ : Vec4}
      (hM : ∀ a b : Fin 4, Tendsto (fun k => M k a b) atTop (𝓝 (M₀ a b)))
      (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)),
      Tendsto (fun k => bilinForm4 (M k) (x k) (y k)) atTop (𝓝 (bilinForm4 M₀ x₀ y₀)) := by
    intro M M₀ x y x₀ y₀ hM hx hy
    unfold bilinForm4
    exact tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
      ((hM μ ν).mul (((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.tendsto _).comp hx)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) ν).continuous.tendsto _).comp hy)
  have hQ_lim0 : Tendsto Q_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => quadForm4 (g_W (z₂ k)) (u_W (z₂ k))) atTop
        (𝓝 (quadForm4 (g_W p₂) (basisVec4 0))) := hbil_lim hg2_lim hu2_lim hu2_lim
    have h0 : quadForm4 (g_W p₂) (basisVec4 0) = 0 := by
      unfold quadForm4 bilinForm4
      simp [basisVec4_coord_sc, hg00_p2]
    rwa [h0] at h1
  have hB1_lim : Tendsto B₁ atTop (𝓝 (2 * s₁ * a₀ ^ 2)) := by
    have h1 := hbil_lim hg1_lim hu1_lim hw1_lim
    have h0 : bilinForm4 (g_W p₁) (basisVec4 0) (basisVec4 3) = 2 * s₁ * a₀ ^ 2 := by
      unfold bilinForm4; simp [basisVec4_coord_sc, hg03_p1]
    rwa [h0] at h1
  have hB2_lim : Tendsto B₂ atTop (𝓝 (2 * s₂ * a₀ ^ 2)) := by
    have h1 := hbil_lim hg2_lim hu2_lim hw2_lim
    have h0 : bilinForm4 (g_W p₂) (basisVec4 0) (basisVec4 3) = 2 * s₂ * a₀ ^ 2 := by
      unfold bilinForm4; simp [basisVec4_coord_sc, hg03_p2]
    rwa [h0] at h1
  have hC1_lim : Tendsto C₁ atTop (𝓝 0) := by
    have h1 := hbil_lim hg1_lim hw1_lim hw1_lim
    have h0 : bilinForm4 (g_W p₁) (basisVec4 3) (basisVec4 3) = 0 := by
      unfold bilinForm4; simp [basisVec4_coord_sc, hg33_p1]
    rwa [h0] at h1
  have hC2_lim : Tendsto C₂ atTop (𝓝 0) := by
    have h1 := hbil_lim hg2_lim hw2_lim hw2_lim
    have h0 : bilinForm4 (g_W p₂) (basisVec4 3) (basisVec4 3) = 0 := by
      unfold bilinForm4; simp [basisVec4_coord_sc, hg33_p2]
    rwa [h0] at h1
  have hBC_rels : ∀ᶠ k in atTop,
      B₁ k = α k * Q_seq k + β k * B₂ k ∧
      C₁ k = (α k) ^ 2 * Q_seq k + 2 * α k * β k * B₂ k + (β k) ^ 2 * C₂ k := by
    filter_upwards [hx_decomp_ev] with k hxk
    have h1 : B₁ k = bilinForm4 (g_W (z₂ k)) (u_W (z₂ k)) (matAct4 (L k) (w₁ k)) := by
      dsimp only [B₁, u_W]
      rw [← (hL_props k).1, ← bilinForm4_matAct4_both, ← (hL_props k).2.2.1]
    have h2 : C₁ k = quadForm4 (g_W (z₂ k)) (matAct4 (L k) (w₁ k)) := by
      dsimp only [C₁]; unfold quadForm4
      rw [← (hL_props k).1, ← bilinForm4_matAct4_both]
    have hsym : ∀ a b : Fin 4, g_W (z₂ k) b a = g_W (z₂ k) a b :=
      fun a b => (hgW_symm (z₂ k) (hz_mem k).2.1).apply a b
    rw [h1, h2, hxk]
    constructor
    · dsimp only [Q_seq, Q_W, papapetrouNormScalar4, B₂]
      unfold quadForm4 bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    · dsimp only [Q_seq, Q_W, papapetrouNormScalar4, B₂, C₂]
      unfold quadForm4 bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
      ring
  have hβ_sq_lim : Tendsto (fun k => (β k) ^ 2) atTop (𝓝 1) := by
    have hnum : Tendsto (fun k => (B₁ k) ^ 2 - Q_seq k * C₁ k) atTop (𝓝 (4 * a₀ ^ 4)) := by
      have h := (hB1_lim.pow 2).sub (hQ_lim0.mul hC1_lim)
      have hv : (2 * s₁ * a₀ ^ 2) ^ 2 - 0 * 0 = 4 * a₀ ^ 4 := by
        calc (2 * s₁ * a₀ ^ 2) ^ 2 - 0 * 0 = 4 * s₁ ^ 2 * a₀ ^ 4 := by ring
          _ = 4 * a₀ ^ 4 := by rw [hs₁_sq]; ring
      rwa [hv] at h
    have hden : Tendsto (fun k => (B₂ k) ^ 2 - Q_seq k * C₂ k) atTop (𝓝 (4 * a₀ ^ 4)) := by
      have h := (hB2_lim.pow 2).sub (hQ_lim0.mul hC2_lim)
      have hv : (2 * s₂ * a₀ ^ 2) ^ 2 - 0 * 0 = 4 * a₀ ^ 4 := by
        calc (2 * s₂ * a₀ ^ 2) ^ 2 - 0 * 0 = 4 * s₂ ^ 2 * a₀ ^ 4 := by ring
          _ = 4 * a₀ ^ 4 := by rw [hs₂_sq]; ring
      rwa [hv] at h
    have h4a4_ne : 4 * a₀ ^ 4 ≠ 0 := by positivity
    have hq := hnum.div hden h4a4_ne
    rw [div_self h4a4_ne] at hq
    refine hq.congr' ?_
    filter_upwards [hBC_rels, hden.eventually_ne h4a4_ne] with k ⟨hb1, hc1⟩ hden_ne
    have hid : (β k) ^ 2 * ((B₂ k) ^ 2 - Q_seq k * C₂ k) = (B₁ k) ^ 2 - Q_seq k * C₁ k := by
      rw [hb1, hc1]; ring
    exact ((eq_div_iff hden_ne).mpr hid).symm
  have hfd_w1_lim : Tendsto (fun k => (r₁ k)⁻¹ * fderiv ℝ Q_W (z₁ k) (w₁ k))
      atTop (𝓝 (-4 * s₁ * a₀ ^ 2)) := by
    have hrew : ∀ k : ℕ, (r₁ k)⁻¹ * fderiv ℝ Q_W (z₁ k) (w₁ k) =
        ∑ μ : Fin 4, w₁ k μ * ((r₁ k)⁻¹ * pderiv4 μ Q_W (z₁ k)) := by
      intro k
      have hv : w₁ k = ∑ μ : Fin 4, (w₁ k μ) • basisVec4 μ := vec4_eq_sum_basis (w₁ k)
      conv_lhs => rw [hv]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul]; dsimp only [pderiv4]; ring
    simp_rw [hrew]
    have h : Tendsto (fun k => ∑ μ : Fin 4, w₁ k μ * ((r₁ k)⁻¹ * pderiv4 μ Q_W (z₁ k)))
        atTop (𝓝 (∑ μ : Fin 4, (basisVec4 3) μ * (-4 * s₁ * a₀ ^ 2 * (if μ = 3 then 1 else 0)))) :=
      tendsto_finsetSum Finset.univ fun μ _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.tendsto (basisVec4 3)).comp hw1_lim).mul (hpdQ1_lim μ)
    have hv : (∑ μ : Fin 4, (basisVec4 3) μ * (-4 * s₁ * a₀ ^ 2 * (if μ = 3 then 1 else 0))) =
        -4 * s₁ * a₀ ^ 2 := by
      simp [basisVec4_coord_sc]
    rwa [hv] at h
  have hfd_w2_lim : Tendsto (fun k => (r₂ k)⁻¹ * fderiv ℝ Q_W (z₂ k) (w₂ k))
      atTop (𝓝 (-4 * s₂ * a₀ ^ 2)) := by
    have hrew : ∀ k : ℕ, (r₂ k)⁻¹ * fderiv ℝ Q_W (z₂ k) (w₂ k) =
        ∑ μ : Fin 4, w₂ k μ * ((r₂ k)⁻¹ * pderiv4 μ Q_W (z₂ k)) := by
      intro k
      have hv : w₂ k = ∑ μ : Fin 4, (w₂ k μ) • basisVec4 μ := vec4_eq_sum_basis (w₂ k)
      conv_lhs => rw [hv]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul]; dsimp only [pderiv4]; ring
    simp_rw [hrew]
    have h : Tendsto (fun k => ∑ μ : Fin 4, w₂ k μ * ((r₂ k)⁻¹ * pderiv4 μ Q_W (z₂ k)))
        atTop (𝓝 (∑ μ : Fin 4, (basisVec4 3) μ * (-4 * s₂ * a₀ ^ 2 * (if μ = 3 then 1 else 0)))) :=
      tendsto_finsetSum Finset.univ fun μ _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.tendsto (basisVec4 3)).comp hw2_lim).mul (hpdQ2_lim μ)
    have hv : (∑ μ : Fin 4, (basisVec4 3) μ * (-4 * s₂ * a₀ ^ 2 * (if μ = 3 then 1 else 0))) =
        -4 * s₂ * a₀ ^ 2 := by
      simp [basisVec4_coord_sc]
    rwa [hv] at h
  have ha2_pos : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
  have hβ_same_sign_ev : ∀ᶠ k in atTop, 0 ≤ β k * (s₁ * s₂) := by
    have hΨ_term : Tendsto (fun k =>
        ((Q_W (z₂ k) / (r₂ k) ^ 2)⁻¹) * (r₂ k / r₁ k) * (Ψ_u (z₂ k) / (r₂ k) ^ 3))
        atTop (𝓝 0) := by
      have h := ((hQ2_r2.inv₀ hm2a_ne).mul hrat_lim).mul hΨ2_lim
      simpa using h
    filter_upwards [hx_decomp_ev, hBC_rels,
      hβ_sq_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 8)),
      hB1_lim.eventually (Metric.ball_mem_nhds (2 * s₁ * a₀ ^ 2) (half_pos ha2_pos)),
      hB2_lim.eventually (Metric.ball_mem_nhds (2 * s₂ * a₀ ^ 2) (half_pos ha2_pos)),
      hQ2_r2.eventually_ne hm2a_ne,
      hΨ_term.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 12)),
      hrat_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 16)),
      hfd_w1_lim.eventually (Metric.ball_mem_nhds (-4 * s₁ * a₀ ^ 2) ha2_pos),
      hfd_w2_lim.eventually (Metric.ball_mem_nhds (-4 * s₂ * a₀ ^ 2) (by positivity : (0 : ℝ) < a₀ ^ 2 / 4))]
      with k hxk ⟨hb1, _⟩ hβsq_b hB1_b hB2_b hQ2r2_ne hΨ_b hrat_b hfd1_b hfd2_b
    rw [Real.dist_eq] at hβsq_b hB1_b hB2_b hΨ_b hrat_b hfd1_b hfd2_b
    rw [sub_zero] at hΨ_b
    have hfd_eq := congr_arg ((r₁ k)⁻¹ * ·) ((hL_props k).2.2.2.2 (w₁ k)).symm
    rw [hxk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfd_eq
    have hQ_ne : Q_seq k ≠ 0 := fun h0 => by
      dsimp only [Q_seq] at h0; rw [h0, zero_div] at hQ2r2_ne; exact hQ2r2_ne rfl
    have hr1_ne : r₁ k ≠ 0 := (hz_mem k).2.2.2.2.1
    have hr2_ne : r₂ k ≠ 0 := (hz_mem k).2.2.2.2.2.1
    have hterm1_eq : (r₁ k)⁻¹ * (α k * fderiv ℝ Q_W (z₂ k) (u_W (z₂ k))) =
        (α k * Q_seq k) * ((Q_W (z₂ k) / (r₂ k) ^ 2)⁻¹ * (r₂ k / r₁ k) *
          (Ψ_u (z₂ k) / (r₂ k) ^ 3)) := by
      dsimp only [Q_seq, Q_W, Ψ_u] at hQ_ne ⊢
      field_simp [hQ_ne, hr1_ne, hr2_ne]
    have hterm2_eq : (r₁ k)⁻¹ * (β k * fderiv ℝ Q_W (z₂ k) (w₂ k)) =
        β k * (r₂ k / r₁ k) * ((r₂ k)⁻¹ * fderiv ℝ Q_W (z₂ k) (w₂ k)) := by
      field_simp [hr1_ne, hr2_ne]
    have hrw_rhs : (r₁ k)⁻¹ * (α k * fderiv ℝ Q_W (z₂ k) (u_W (z₂ k)) +
        β k * fderiv ℝ Q_W (z₂ k) (w₂ k)) =
        (r₁ k)⁻¹ * (α k * fderiv ℝ Q_W (z₂ k) (u_W (z₂ k))) +
        (r₁ k)⁻¹ * (β k * fderiv ℝ Q_W (z₂ k) (w₂ k)) := by ring
    rw [hrw_rhs, hterm1_eq, hterm2_eq] at hfd_eq
    exact pole_beta_sign_of_bounds ha₀ hs₁ hs₂ hb1 hβsq_b hB1_b hB2_b hΨ_b hrat_b hfd1_b hfd2_b hfd_eq
  have hβ_lim : Tendsto β atTop (𝓝 (s₁ * s₂)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (hβ_sq_lim.eventually (Metric.ball_mem_nhds 1 hε)).and hβ_same_sign_ev
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rcases hN k hk with ⟨hsq_b, hsign⟩
    rw [Real.dist_eq] at hsq_b
    rw [Real.dist_eq]
    have hs12_sq : (s₁ * s₂) ^ 2 = 1 := by rw [mul_pow, hs₁_sq, hs₂_sq, mul_one]
    have hsum_ge1 : 1 ≤ |β k + s₁ * s₂| := by
      have hsq_sum : (β k + s₁ * s₂) ^ 2 = (β k) ^ 2 + 2 * (β k * (s₁ * s₂)) + 1 := by
        calc (β k + s₁ * s₂) ^ 2 = (β k) ^ 2 + 2 * (β k * (s₁ * s₂)) + (s₁ * s₂) ^ 2 := by ring
          _ = (β k) ^ 2 + 2 * (β k * (s₁ * s₂)) + 1 := by rw [hs12_sq]
      have hge1 : 1 ^ 2 ≤ |β k + s₁ * s₂| ^ 2 := by
        rw [sq_abs, hsq_sum]
        nlinarith only [hsign, sq_nonneg (β k)]
      exact (sq_le_sq₀ zero_le_one (abs_nonneg _)).mp hge1
    have hfac : |(β k) ^ 2 - 1| = |β k - s₁ * s₂| * |β k + s₁ * s₂| := by
      have h1 : (β k) ^ 2 - 1 = (β k - s₁ * s₂) * (β k + s₁ * s₂) := by
        calc (β k) ^ 2 - 1 = (β k) ^ 2 - (s₁ * s₂) ^ 2 := by rw [hs12_sq]
          _ = (β k - s₁ * s₂) * (β k + s₁ * s₂) := by ring
      rw [h1, abs_mul]
    nlinarith only [hsq_b, hsum_ge1, hfac, abs_nonneg (β k - s₁ * s₂)]
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hnum : Tendsto (fun k => C₁ k - (β k) ^ 2 * C₂ k) atTop (𝓝 0) := by
      simpa using hC1_lim.sub (hβ_sq_lim.mul hC2_lim)
    have hden : Tendsto (fun k => B₁ k + β k * B₂ k) atTop (𝓝 (4 * s₁ * a₀ ^ 2)) := by
      have h := hB1_lim.add (hβ_lim.mul hB2_lim)
      have hv : 2 * s₁ * a₀ ^ 2 + s₁ * s₂ * (2 * s₂ * a₀ ^ 2) = 4 * s₁ * a₀ ^ 2 := by
        calc 2 * s₁ * a₀ ^ 2 + s₁ * s₂ * (2 * s₂ * a₀ ^ 2) =
            2 * s₁ * a₀ ^ 2 * (1 + s₂ ^ 2) := by ring
          _ = 4 * s₁ * a₀ ^ 2 := by rw [hs₂_sq]; ring
      rwa [hv] at h
    have h4sa_ne : 4 * s₁ * a₀ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hs₁_ne) ha2_pos.ne'
    have hq := hnum.div hden h4sa_ne
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [hBC_rels, hden.eventually_ne h4sa_ne] with k ⟨hb1, hc1⟩ hden_ne
    have hid : α k * (B₁ k + β k * B₂ k) = C₁ k - (β k) ^ 2 * C₂ k := by
      rw [hb1, hc1]; ring
    exact ((eq_div_iff hden_ne).mpr hid).symm
  let q₁_v : Fin 4 → ℕ → Vec4 := fun j k => matAct4 (1 - P_W (z₁ k)) (basisVec4 j)
  let q₂_v : Fin 4 → ℕ → Vec4 := fun j k => matAct4 (1 - P_W (z₂ k)) (basisVec4 j)
  have hq1_lim : ∀ j : Fin 4, (j = 1 ∨ j = 2) → Tendsto (q₁_v j) atTop (𝓝 (basisVec4 j)) := by
    intro j hj
    have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₁ k)) a b)
        atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
      intro a b; rw [← hP_p1]; exact tendsto_const_nhds.sub (hP1_lim a b)
    have h := hmatAct_lim h1mP (basisVec4 j)
    have hv : matAct4 ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
        !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) (basisVec4 j) = basisVec4 j := by
      rcases hj with rfl | rfl <;> (ext i; fin_cases i <;> simp [matAct4, basisVec4_coord_sc])
    rwa [hv] at h
  have hq2_lim : ∀ j : Fin 4, (j = 1 ∨ j = 2) → Tendsto (q₂_v j) atTop (𝓝 (basisVec4 j)) := by
    intro j hj
    have h1mP : ∀ a b : Fin 4, Tendsto (fun k => ((1 : Matrix (Fin 4) (Fin 4) ℝ) - P_W (z₂ k)) a b)
        atTop (𝓝 (((1 : Matrix (Fin 4) (Fin 4) ℝ) - !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) a b)) := by
      intro a b; rw [← hP_p2]; exact tendsto_const_nhds.sub (hP2_lim a b)
    have h := hmatAct_lim h1mP (basisVec4 j)
    have hv : matAct4 ((1 : Matrix (Fin 4) (Fin 4) ℝ) -
        !![(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]) (basisVec4 j) = basisVec4 j := by
      rcases hj with rfl | rfl <;> (ext i; fin_cases i <;> simp [matAct4, basisVec4_coord_sc])
    rwa [hv] at h
  have hperp_col_bd : ∀ j : Fin 4, (j = 1 ∨ j = 2) →
      ∃ C_j : ℝ, 0 ≤ C_j ∧ ∀ᶠ k in atTop, ‖matAct4 (L k) (q₁_v j k)‖ ≤ C_j := by
    intro j hj
    let y : ℕ → Vec4 := fun k => matAct4 (L k) (q₁_v j k)
    let d₁ : ℕ → ℝ := fun k => (matAct4 (F₂ k)⁻¹ (y k)) 1
    let d₂ : ℕ → ℝ := fun k => (matAct4 (F₂ k)⁻¹ (y k)) 2
    have hy_decomp_ev : ∀ᶠ k in atTop,
        y k = (d₁ k) • q₂_v 1 k + (d₂ k) • q₂_v 2 k := by
      filter_upwards [hF2_det_ev] with k hdet2
      have hfp := poleRainichFrameMat4_properties (u := u_W (z₂ k)) (hPW_idem (z₂ k) (hz_mem k).2.1)
        (by dsimp only [u_W]; unfold papapetrouProjVec4; rw [← matAct4_mul, hPW_idem (z₂ k) (hz_mem k).2.1])
      apply (hfp.2.2 hdet2).2.1
      dsimp only [y, q₁_v, P_W]
      rw [← matAct4_mul, (hL_props k).2.1, ← matAct4_mul, Matrix.mul_assoc,
          Matrix.mul_sub, Matrix.mul_one, hPW_idem (z₁ k) (hz_mem k).1, sub_self, Matrix.mul_zero]
      ext i; simp [matAct4]
    have hG11_lim : Tendsto (fun k => quadForm4 (g_W (z₂ k)) (q₂_v 1 k))
        atTop (𝓝 (quadForm4 (g_W p₂) (basisVec4 1))) :=
      hbil_lim hg2_lim (hq2_lim 1 (Or.inl rfl)) (hq2_lim 1 (Or.inl rfl))
    have hG22_lim : Tendsto (fun k => quadForm4 (g_W (z₂ k)) (q₂_v 2 k))
        atTop (𝓝 (quadForm4 (g_W p₂) (basisVec4 2))) :=
      hbil_lim hg2_lim (hq2_lim 2 (Or.inr rfl)) (hq2_lim 2 (Or.inr rfl))
    have hG12_lim : Tendsto (fun k => bilinForm4 (g_W (z₂ k)) (q₂_v 1 k) (q₂_v 2 k))
        atTop (𝓝 (bilinForm4 (g_W p₂) (basisVec4 1) (basisVec4 2))) :=
      hbil_lim hg2_lim (hq2_lim 1 (Or.inl rfl)) (hq2_lim 2 (Or.inr rfl))
    have hG21_lim : Tendsto (fun k => bilinForm4 (g_W (z₂ k)) (q₂_v 2 k) (q₂_v 1 k))
        atTop (𝓝 (bilinForm4 (g_W p₂) (basisVec4 2) (basisVec4 1))) :=
      hbil_lim hg2_lim (hq2_lim 2 (Or.inr rfl)) (hq2_lim 1 (Or.inl rfl))
    have hRHS_lim : Tendsto (fun k => quadForm4 (g_W (z₁ k)) (q₁_v j k))
        atTop (𝓝 (quadForm4 (g_W p₁) (basisVec4 j))) :=
      hbil_lim hg1_lim (hq1_lim j hj) (hq1_lim j hj)
    let M_rhs := |quadForm4 (g_W p₁) (basisVec4 j)| + 1
    let R_bd := 2 * (4 * M_rhs / a₀ ^ 2 + 2)
    refine ⟨R_bd, by positivity, ?_⟩
    have hε8 : (0 : ℝ) < a₀ ^ 2 / 12 := by positivity
    filter_upwards [hy_decomp_ev,
      hG11_lim.eventually (Metric.ball_mem_nhds _ hε8),
      hG22_lim.eventually (Metric.ball_mem_nhds _ hε8),
      hG12_lim.eventually (Metric.ball_mem_nhds _ hε8),
      hG21_lim.eventually (Metric.ball_mem_nhds _ hε8),
      hRHS_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one),
      (hq2_lim 1 (Or.inl rfl)).eventually (Metric.ball_mem_nhds (basisVec4 1) zero_lt_one),
      (hq2_lim 2 (Or.inr rfl)).eventually (Metric.ball_mem_nhds (basisVec4 2) zero_lt_one)]
      with k hyk hb11 hb22 hb12 hb21 hb_rhs hq21_b hq22_b
    have hquad_eq : quadForm4 (g_W (z₂ k)) (y k) = quadForm4 (g_W (z₁ k)) (q₁_v j k) := by
      dsimp only [y]; unfold quadForm4
      rw [bilinForm4_matAct4_both, (hL_props k).1]
    have hquad_k : quadForm4 (g_W (z₂ k)) (y k) =
        (d₁ k) ^ 2 * quadForm4 (g_W (z₂ k)) (q₂_v 1 k) +
        (d₁ k) * (d₂ k) * (bilinForm4 (g_W (z₂ k)) (q₂_v 1 k) (q₂_v 2 k) +
          bilinForm4 (g_W (z₂ k)) (q₂_v 2 k) (q₂_v 1 k)) +
        (d₂ k) ^ 2 * quadForm4 (g_W (z₂ k)) (q₂_v 2 k) := by
      rw [hyk]; unfold quadForm4 bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    let v_p2 : Vec4 := (d₁ k) • basisVec4 1 + (d₂ k) • basisVec4 2
    have hquad_0 : quadForm4 (g_W p₂) v_p2 =
        (d₁ k) ^ 2 * quadForm4 (g_W p₂) (basisVec4 1) +
        (d₁ k) * (d₂ k) * (bilinForm4 (g_W p₂) (basisVec4 1) (basisVec4 2) +
          bilinForm4 (g_W p₂) (basisVec4 2) (basisVec4 1)) +
        (d₂ k) ^ 2 * quadForm4 (g_W p₂) (basisVec4 2) := by
      dsimp only [v_p2]; unfold quadForm4 bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hv_p2_lb : (a₀ ^ 2 / 2) * ((d₁ k) ^ 2 + (d₂ k) ^ 2) ≤ quadForm4 (g_W p₂) v_p2 := by
      have hp := hperp_p2 v_p2
        (by simp [v_p2, basisVec4_coord_sc]) (by simp [v_p2, basisVec4_coord_sc])
      have hv1 : v_p2 1 = d₁ k := by simp [v_p2, basisVec4_coord_sc]
      have hv2 : v_p2 2 = d₂ k := by simp [v_p2, basisVec4_coord_sc]
      rwa [hv1, hv2] at hp
    rw [Real.dist_eq] at hb11 hb22 hb12 hb21 hb_rhs
    have hl11 := (abs_lt.mp hb11).1
    have hl22 := (abs_lt.mp hb22).1
    rcases abs_lt.mp hb12 with ⟨hl12, hu12⟩
    rcases abs_lt.mp hb21 with ⟨hl21, hu21⟩
    have h2d12 : -(d₁ k ^ 2 + d₂ k ^ 2) ≤ 2 * (d₁ k * d₂ k) ∧
        2 * (d₁ k * d₂ k) ≤ d₁ k ^ 2 + d₂ k ^ 2 :=
      ⟨by nlinarith only [sq_nonneg (d₁ k + d₂ k)], by nlinarith only [sq_nonneg (d₁ k - d₂ k)]⟩
    have hdiff_lb : -(a₀ ^ 2 / 4) * ((d₁ k) ^ 2 + (d₂ k) ^ 2) ≤
        quadForm4 (g_W (z₂ k)) (y k) - quadForm4 (g_W p₂) v_p2 := by
      rw [hquad_k, hquad_0]
      by_cases hd12 : 0 ≤ d₁ k * d₂ k
      · nlinarith only [hl11, hl22, hl12, hl21, hd12, h2d12.2,
          sq_nonneg (d₁ k), sq_nonneg (d₂ k), ha2_pos]
      · have hd12_neg : d₁ k * d₂ k < 0 := not_le.mp hd12
        nlinarith only [hl11, hl22, hu12, hu21, hd12_neg, h2d12.1,
          sq_nonneg (d₁ k), sq_nonneg (d₂ k), ha2_pos]
    have hrhs_ub : quadForm4 (g_W (z₁ k)) (q₁_v j k) ≤ M_rhs := by
      have h1 := le_abs_self (quadForm4 (g_W p₁) (basisVec4 j))
      have h2 := (abs_lt.mp hb_rhs).2
      dsimp only [M_rhs]; linarith only [h1, h2]
    have hd_sq_ub : (d₁ k) ^ 2 + (d₂ k) ^ 2 ≤ 4 * M_rhs / a₀ ^ 2 := by
      have h1 : (a₀ ^ 2 / 4) * ((d₁ k) ^ 2 + (d₂ k) ^ 2) ≤ M_rhs := by
        linarith only [hv_p2_lb, hdiff_lb, hquad_eq, hrhs_ub]
      rw [le_div_iff₀ ha2_pos]
      linarith only [h1]
    have hd1_abs : |d₁ k| ≤ (d₁ k) ^ 2 + 1 := by
      have h1 : 0 ≤ (|d₁ k| - 1) ^ 2 := sq_nonneg _
      have h2 : |d₁ k| ^ 2 = (d₁ k) ^ 2 := sq_abs _
      nlinarith only [h1, h2, abs_nonneg (d₁ k)]
    have hd2_abs : |d₂ k| ≤ (d₂ k) ^ 2 + 1 := by
      have h1 : 0 ≤ (|d₂ k| - 1) ^ 2 := sq_nonneg _
      have h2 : |d₂ k| ^ 2 = (d₂ k) ^ 2 := sq_abs _
      nlinarith only [h1, h2, abs_nonneg (d₂ k)]
    have hq21_n : ‖q₂_v 1 k‖ ≤ 2 := by
      rw [dist_eq_norm] at hq21_b
      have hb1_n : ‖basisVec4 1‖ = 1 := by
        have h1 : ‖basisVec4 1‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [basisVec4_coord_sc]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
      have h1 := norm_sub_norm_le (q₂_v 1 k) (basisVec4 1)
      linarith only [h1, hq21_b, hb1_n]
    have hq22_n : ‖q₂_v 2 k‖ ≤ 2 := by
      rw [dist_eq_norm] at hq22_b
      have hb2_n : ‖basisVec4 2‖ = 1 := by
        have h1 : ‖basisVec4 2‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [basisVec4_coord_sc]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
      have h1 := norm_sub_norm_le (q₂_v 2 k) (basisVec4 2)
      linarith only [h1, hq22_b, hb2_n]
    change ‖y k‖ ≤ R_bd
    rw [hyk]
    calc ‖(d₁ k) • q₂_v 1 k + (d₂ k) • q₂_v 2 k‖
        ≤ ‖(d₁ k) • q₂_v 1 k‖ + ‖(d₂ k) • q₂_v 2 k‖ := norm_add_le _ _
      _ = |d₁ k| * ‖q₂_v 1 k‖ + |d₂ k| * ‖q₂_v 2 k‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ((d₁ k) ^ 2 + 1) * 2 + ((d₂ k) ^ 2 + 1) * 2 := by
          nlinarith only [hd1_abs, hd2_abs, hq21_n, hq22_n,
            norm_nonneg (q₂_v 1 k), norm_nonneg (q₂_v 2 k)]
      _ ≤ R_bd := by dsimp only [R_bd]; linarith only [hd_sq_ub]
  rcases hperp_col_bd 1 (Or.inl rfl) with ⟨C_1, hC1_nn, hbd1_ev⟩
  rcases hperp_col_bd 2 (Or.inr rfl) with ⟨C_2, hC2_nn, hbd2_ev⟩
  have hcol0_lim : Tendsto (fun k => matAct4 (L k) (u_W (z₁ k))) atTop (𝓝 (basisVec4 0)) := by
    dsimp only [u_W]; simp_rw [← (hL_props _).2.2.1]; exact hu2_lim
  have hcol3_lim : Tendsto (fun k => matAct4 (L k) (w₁ k)) atTop (𝓝 ((s₁ * s₂) • basisVec4 3)) := by
    have hsum : Tendsto (fun k => (α k) • u_W (z₂ k) + (β k) • w₂ k) atTop
        (𝓝 ((0 : ℝ) • basisVec4 0 + (s₁ * s₂) • basisVec4 3)) :=
      (hα_lim.smul hu2_lim).add (hβ_lim.smul hw2_lim)
    rw [zero_smul, zero_add] at hsum
    exact hsum.congr' (hx_decomp_ev.mono fun _ h => h.symm)
  have hF1inv_sum_lim : Tendsto (fun k => matEntrySum4 (F₁ k)⁻¹) atTop
      (𝓝 (matEntrySum4 (1 : Matrix (Fin 4) (Fin 4) ℝ))) :=
    (continuous_matEntrySum4.tendsto _).comp hF1_inv_lim
  have hM_one : matEntrySum4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by
    unfold matEntrySum4; simp [Fin.sum_univ_four, Matrix.one_apply]; norm_num
  rw [hM_one] at hF1inv_sum_lim
  let M_tot : ℝ := 5 * (4 * (2 + C_1 + C_2 + 3))
  have hev_bd : ∀ᶠ k in atTop, matEntrySum4 (L k) ≤ M_tot := by
    have hb0_n : ‖basisVec4 0‖ = 1 := by
      have h1 : ‖basisVec4 0‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [basisVec4_coord_sc]
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
    have hb3_n : ‖(s₁ * s₂) • basisVec4 3‖ = 1 := by
      have h1 : ‖basisVec4 3‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [basisVec4_coord_sc]
      have hn3 : ‖basisVec4 3‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h1
      have hs12_abs : |s₁ * s₂| = 1 := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, hs12_abs, hn3, mul_one]
    filter_upwards [hF1_det_ev, hbd1_ev, hbd2_ev,
      hcol0_lim.eventually (Metric.ball_mem_nhds (basisVec4 0) zero_lt_one),
      hcol3_lim.eventually (Metric.ball_mem_nhds ((s₁ * s₂) • basisVec4 3) zero_lt_one),
      hF1inv_sum_lim.eventually (Metric.ball_mem_nhds 4 zero_lt_one)]
      with k hdet1 hbd1 hbd2 hc0_b hc3_b hFi_b
    have hfp1 := poleRainichFrameMat4_properties (u := u_W (z₁ k)) (hPW_idem (z₁ k) (hz_mem k).1)
      (by dsimp only [u_W]; unfold papapetrouProjVec4; rw [← matAct4_mul, hPW_idem (z₁ k) (hz_mem k).1])
    have hL_fac : L k = (L k * F₁ k) * (F₁ k)⁻¹ := (hfp1.2.2 hdet1).2.2 (L k)
    have hFi_le : matEntrySum4 (F₁ k)⁻¹ ≤ 5 := by
      rw [Real.dist_eq] at hFi_b
      linarith only [(abs_lt.mp hFi_b).2]
    have hc0_le : ‖matAct4 (L k) (u_W (z₁ k))‖ ≤ 2 := by
      rw [dist_eq_norm] at hc0_b
      have h1 := norm_sub_norm_le (matAct4 (L k) (u_W (z₁ k))) (basisVec4 0)
      linarith only [h1, hc0_b, hb0_n]
    have hc3_le : ‖matAct4 (L k) (w₁ k)‖ ≤ 3 := by
      rw [dist_eq_norm] at hc3_b
      have h1 := norm_sub_norm_le (matAct4 (L k) (w₁ k)) ((s₁ * s₂) • basisVec4 3)
      linarith only [h1, hc3_b, hb3_n]
    have hcoord_le_norm : ∀ (v : Vec4) (i : Fin 4), |v i| ≤ ‖v‖ := by
      intro v i
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      revert i; refine forall_fin4_sc ?_ ?_ ?_ ?_ <;>
        nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hLF_entry : ∀ i j : Fin 4, |(L k * F₁ k) i j| ≤
        match j with
        | ⟨0, _⟩ => 2
        | ⟨1, _⟩ => C_1
        | ⟨2, _⟩ => C_2
        | ⟨3, _⟩ => 3 := by
      intro i j
      have hcol_eq : (L k * F₁ k) i j = (matAct4 (L k) (matAct4 (F₁ k) (basisVec4 j))) i := by
        rw [← matAct4_mul]; simp [matAct4, basisVec4_coord_sc]
      rw [hcol_eq]
      clear hcol_eq
      dsimp only [F₁, P_W]
      revert j; refine forall_fin4_sc ?_ ?_ ?_ ?_
      · rw [hfp1.2.1 0]; exact le_trans (hcoord_le_norm _ i) hc0_le
      · rw [hfp1.2.1 1]; exact le_trans (hcoord_le_norm _ i) hbd1
      · rw [hfp1.2.1 2]; exact le_trans (hcoord_le_norm _ i) hbd2
      · rw [hfp1.2.1 3]; exact le_trans (hcoord_le_norm _ i) hc3_le
    have hLF_sum : matEntrySum4 (L k * F₁ k) ≤ 4 * (2 + C_1 + C_2 + 3) := by
      unfold matEntrySum4
      calc ∑ i : Fin 4, ∑ j : Fin 4, |(L k * F₁ k) i j|
          ≤ ∑ _i : Fin 4, (2 + C_1 + C_2 + 3) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Fin.sum_univ_four]
            have h0 := hLF_entry i 0
            have h1 := hLF_entry i 1
            have h2 := hLF_entry i 2
            have h3 := hLF_entry i 3
            dsimp only at h0 h1 h2 h3
            linarith only [h0, h1, h2, h3]
        _ = 4 * (2 + C_1 + C_2 + 3) := by simp; norm_num; ring
    rw [hL_fac]
    calc matEntrySum4 ((L k * F₁ k) * (F₁ k)⁻¹)
        ≤ matEntrySum4 (L k * F₁ k) * matEntrySum4 (F₁ k)⁻¹ := matEntrySum4_mul_le _ _
      _ ≤ (4 * (2 + C_1 + C_2 + 3)) * 5 := by
          nlinarith only [hLF_sum, hFi_le, matEntrySum4_nonneg (L k * F₁ k),
            matEntrySum4_nonneg (F₁ k)⁻¹, hC1_nn, hC2_nn]
      _ = M_tot := by dsimp only [M_tot]; ring
  have hev_gt : ∀ᶠ k in atTop, M_tot + 1 ≤ matEntrySum4 (L k) :=
    hM_top.eventually_ge_atTop (M_tot + 1)
  rcases (hev_bd.and hev_gt).exists with ⟨k, hle, hge⟩
  linarith only [hle, hge]

lemma exists_uniform_transition_bound_modelShellCollar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ}
    {Ξ_shell : Vec4 → Vec4} {A_aux_W : Sym2Field4}
    {Ω_rot a₀ r₂ C_collar c_f C_f σ_sign : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hT_sm : ContDiffOn ℝ (⊤ : ℕ∞) T Ω)
    (hfH_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_H Ω)
    (hfH_stat : ∀ s : ℝ, ∀ x ∈ Ω, f_H (ΦT s x) = f_H x)
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2) (ha₀ : 0 < a₀) (hΩ_ne : Ω_rot ≠ 0)
    (hcf_pos : 0 < c_f) (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₂))
    (hΞ_maps : MapsTo Ξ_shell (modelShellCollar4 r₂) Ω)
    (hΞ_det : ∀ z ∈ modelShellCollar4 r₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞ_flowT : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      Ξ_shell (modelShellFlowT4 s z) = ΦT s (Ξ_shell z))
    (hΞ_T : ∀ z ∈ modelShellCollar4 r₂, fderiv ℝ Ξ_shell z (modelShellT4 z) = T (Ξ_shell z))
    (hfH_shell : ∀ z ∈ modelShellCollar4 r₂,
      c_f * |modelShellRfn4 z| ≤ |f_H (Ξ_shell z)| ∧
      |f_H (Ξ_shell z)| ≤ C_f * |modelShellRfn4 z|)
    (hpre_H2 : {z ∈ modelShellCollar4 r₂ | Ξ_shell z ∈ H} = modelShellHorizon4 r₂)
    (hbij_H2 : BijOn Ξ_shell (modelShellHorizon4 r₂) H)
    (hVacW : SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₂))
    (hflowT_g : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 Ξ_shell g (modelShellFlowT4 s z) = pullbackSym2_4 Ξ_shell g z)
    (hflowZ_g : ∀ θ : ℝ, ∀ z ∈ modelShellCollar4 r₂,
      pullbackSym2_4 (modelShellFlowZ4 θ) (pullbackSym2_4 Ξ_shell g) z =
        pullbackSym2_4 Ξ_shell g z)
    (hKZ_deriv : ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (pullbackSym2_4 Ξ_shell g (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0)
    (hWit : StationaryGaussianNullCollarWitness4 (pullbackSym2_4 Ξ_shell g)
      modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₂) (modelShellHorizon4 r₂) (modelShellCollar4 r₂)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar) :
    ∃ r_b : ℝ, 0 < r_b ∧ r_b ≤ r₂ / 2 ∧
      ∃ C_L : ℝ, 1 ≤ C_L ∧
        ∀ z₁ ∈ modelShellCollar4 r_b, ∀ z₂ ∈ modelShellCollar4 r_b,
          Ξ_shell z₁ = Ξ_shell z₂ →
            matEntrySum4 ((jacobianMat4 Ξ_shell z₂)⁻¹ * jacobianMat4 Ξ_shell z₁) ≤ C_L := by
  let U₂ := modelShellCollar4 r₂
  let H₂ := modelShellHorizon4 r₂
  let g_W := pullbackSym2_4 Ξ_shell g
  let f_W : Vec4 → ℝ := fun z => f_H (Ξ_shell z)
  have hOpenU₂ := isOpen_modelShellCollar4 r₂
  have hOpenΩ := hVac.isOpen_domain
  have hg_det : ∀ x ∈ Ω, (g x).det ≠ 0 := fun x hx => (hVac.lorentzian x hx).det_neg.ne
  rcases modelShell_rainich_collar_calibration hr₂_pos hr₂_half ha₀ hΩ_ne hσ_sign
      hVacW hflowT_g hflowZ_g hKZ_deriv hWit with
    ⟨r_0, hr₀_pos, hr₀_le, htr_pos, hPW_sm, huW_sm, hQW_sm, hslice_inv, hpole⟩
  let U₀ := modelShellCollar4 r_0
  let H₀ := modelShellHorizon4 r_0
  let P_W := papapetrouProjPlus4 g_W modelShellT4
  let u_W := papapetrouProjVec4 g_W modelShellT4
  let Q_W := papapetrouNormScalar4 g_W modelShellT4
  have hr₀_le_r2 : r_0 ≤ r₂ := le_trans hr₀_le (half_le_self hr₂_pos.le)
  have hr₀_half : r_0 ≤ 1 / 2 := le_trans hr₀_le_r2 hr₂_half
  have hU₀_sub : U₀ ⊆ U₂ := modelShellCollar4_mono hr₀_le_r2
  have hOpenU₀ := isOpen_modelShellCollar4 r_0
  have hfW_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_W U₀ :=
    hfH_sm.comp (hΞ_sm.mono hU₀_sub) (hΞ_maps.mono_left hU₀_sub)
  have hfW_bds : ∀ z ∈ U₀,
      c_f * |modelShellRfn4 z| ≤ |f_W z| ∧ |f_W z| ≤ C_f * |modelShellRfn4 z| :=
    fun z hz => hfH_shell z (hU₀_sub hz)
  have hsame_sign := modelShell_fW_same_radial_sign hr₀_pos hr₀_half hcf_pos hfW_sm hfW_bds
  have hfW_flow : ∀ (s : ℝ), ∀ z ∈ U₂, f_W (modelShellFlowT4 s z) = f_W z := by
    intro s z hz
    dsimp only [f_W]
    rw [hΞ_flowT s z hz, hfH_stat s (Ξ_shell z) (hΞ_maps hz)]
  have hfW_slice : ∀ z ∈ U₀,
      let zb := mkShell4 0 (spatialVec3 z)
      f_W z = f_W zb ∧ fderiv ℝ f_W z = fderiv ℝ f_W zb := by
    intro z hz zb
    have hzb_mem : zb ∈ U₀ := (hslice_inv z hz).1
    have hfl_eq : modelShellFlowT4 (z 0) zb = z := by
      ext μ; revert μ; refine forall_fin4_sc ?_ ?_ ?_ ?_ <;>
        simp [zb, modelShellFlowT4, mkShell4, spatialVec3, basisVec4]
    have hfeq : f_W z = f_W zb := by
      conv_lhs => rw [← hfl_eq]; exact hfW_flow (z 0) zb (hU₀_sub hzb_mem)
    have hfd_eq : fderiv ℝ f_W z = fderiv ℝ f_W zb := by
      have hdz : DifferentiableAt ℝ f_W z :=
        (hfW_sm.contDiffAt (hOpenU₀.mem_nhds hz)).differentiableAt (by simp)
      have hdzb : DifferentiableAt ℝ f_W zb :=
        (hfW_sm.contDiffAt (hOpenU₀.mem_nhds hzb_mem)).differentiableAt (by simp)
      have hpd_eq : ∀ μ : Fin 4, pderiv4 μ f_W z = pderiv4 μ f_W zb := by
        intro μ
        apply pderiv4_eq_of_hasDerivAt_line μ hdz
        have hline_zb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), zb + t • basisVec4 μ ∈ U₀ := by
          have hc : ContinuousAt (fun t : ℝ => zb + t • basisVec4 μ) 0 :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have h0 : zb + (0 : ℝ) • basisVec4 μ ∈ U₀ := by simpa using hzb_mem
          exact hc.eventually (hOpenU₀.mem_nhds h0)
        have hev_f : (fun t : ℝ => f_W (z + t • basisVec4 μ)) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => f_W (zb + t • basisVec4 μ) := by
          filter_upwards [hline_zb] with t ht
          have hsh : z + t • basisVec4 μ = modelShellFlowT4 (z 0) (zb + t • basisVec4 μ) := by
            conv_lhs => rw [← hfl_eq]
            unfold modelShellFlowT4
            ext α; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hsh, hfW_flow (z 0) _ (hU₀_sub ht)]
        have hd_line : HasDerivAt (fun t : ℝ => f_W (zb + t • basisVec4 μ)) (pderiv4 μ f_W zb) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => zb + t • basisVec4 μ) (basisVec4 μ) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) zb).fun_add
              ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 μ))
          have hd0 : HasFDerivAt f_W (fderiv ℝ f_W zb) (zb + (0 : ℝ) • basisVec4 μ) := by
            simpa using hdzb.hasFDerivAt
          change HasDerivAt (f_W ∘ fun t : ℝ => zb + t • basisVec4 μ) (fderiv ℝ f_W zb (basisVec4 μ)) 0
          exact hd0.comp_hasDerivAt 0 hlin
        exact hd_line.congr_of_eventuallyEq hev_f
      ext v
      rw [vec4_eq_sum_basis v, map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact congr_arg (v μ * ·) (hpd_eq μ)
    exact ⟨hfeq, hfd_eq⟩
  have hpap_pb := papapetrou_pullback_invariance hOpenU₂ hOpenΩ hΞ_sm hΞ_maps hΞ_det
    hVac.smooth hg_det hT_sm hΞ_T
  have hpap_Ω := contDiffOn_papapetrou_fields hOpenΩ hVac.smooth hg_det hT_sm
  let Ω_pos : Set Vec4 :=
    {x ∈ Ω | 0 < (1 / 4 : ℝ) * Matrix.trace
      (papapetrouStress4 g T x * papapetrouStress4 g T x)}
  have hOpenΩ_pos : IsOpen Ω_pos := by
    have hTM_cont : ContinuousOn (fun x =>
        (1 / 4 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
          papapetrouStress4 g T x a b * papapetrouStress4 g T x b a) Ω :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          (hpap_Ω.2.1 a b).continuousOn.mul (hpap_Ω.2.1 b a).continuousOn)
    exact hTM_cont.isOpen_inter_preimage hOpenΩ isOpen_Ioi
  have hQΩ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (papapetrouNormScalar4 g T) Ω_pos :=
    (hpap_Ω.2.2 (fun _ hx => hx.1) (fun _ hx => hx.2)).2.2.2
  have hΞ_maps_pos : MapsTo Ξ_shell U₀ Ω_pos := by
    intro z hz
    have hxΩ : Ξ_shell z ∈ Ω := hΞ_maps (hU₀_sub hz)
    have hμ := (hpap_pb z (hU₀_sub hz)).2.2.1
    have hΩ4_pos : 0 < Ω_rot ^ 4 := by
      have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
      positivity
    have htrW_pos : 0 < (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z) :=
      lt_of_lt_of_le hΩ4_pos (htr_pos z hz)
    have hμ_pos : 0 < papapetrouMu4 g T (Ξ_shell z) := by
      rw [← hμ]; unfold papapetrouMu4; exact Real.sqrt_pos.mpr htrW_pos
    unfold papapetrouMu4 at hμ_pos
    exact ⟨hxΩ, Real.sqrt_pos.mp hμ_pos⟩
  have hPW_idem : ∀ z ∈ U₀, P_W z * P_W z = P_W z := by
    intro z hz
    have hΩ4_pos : 0 < Ω_rot ^ 4 := by
      have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne
      positivity
    have htrW_pos : 0 < (1 / 4 : ℝ) * Matrix.trace
        (papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z) :=
      lt_of_lt_of_le hΩ4_pos (htr_pos z hz)
    have hμ_ne : papapetrouMu4 g_W modelShellT4 z ≠ 0 := (Real.sqrt_pos.mpr htrW_pos).ne'
    have hsq : papapetrouStress4 g_W modelShellT4 z * papapetrouStress4 g_W modelShellT4 z =
        (papapetrouMu4 g_W modelShellT4 z ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      unfold papapetrouMu4
      rw [Real.sq_sqrt htrW_pos.le]
      unfold papapetrouStress4
      exact maxwellStressOp4_sq_eq_trace_smul_one
        (by change ((g_W z)⁻¹).transpose = (g_W z)⁻¹
            rw [Matrix.transpose_nonsing_inv, (hVacW.lorentzian z (hU₀_sub hz)).isSymm.eq])
        (papapetrouForm4_transpose g_W modelShellT4 z)
    have hsa : g_W z * papapetrouStress4 g_W modelShellT4 z =
        (papapetrouStress4 g_W modelShellT4 z).transpose * g_W z :=
      maxwellStressOp4_selfAdjoint (hVacW.lorentzian z (hU₀_sub hz)).isSymm
        (hVacW.lorentzian z (hU₀_sub hz)).det_neg.ne
        (papapetrouForm4_transpose g_W modelShellT4 z)
    exact (rainichProj_identities hμ_ne hsq hsa).2.1
  have hchain_L : ∀ {F : Vec4 → ℝ} {z₁ z₂ : Vec4},
      z₁ ∈ U₀ → z₂ ∈ U₀ → Ξ_shell z₁ = Ξ_shell z₂ →
      DifferentiableAt ℝ F (Ξ_shell z₁) →
      ∀ v : Vec4,
        fderiv ℝ (fun w => F (Ξ_shell w)) z₂
          (matAct4 ((jacobianMat4 Ξ_shell z₂)⁻¹ * jacobianMat4 Ξ_shell z₁) v) =
        fderiv ℝ (fun w => F (Ξ_shell w)) z₁ v := by
    intro F z₁ z₂ hz₁ hz₂ hΞeq hdF v
    have hdΞ1 : DifferentiableAt ℝ Ξ_shell z₁ :=
      (hΞ_sm.contDiffAt (hOpenU₂.mem_nhds (hU₀_sub hz₁))).differentiableAt (by simp)
    have hdΞ2 : DifferentiableAt ℝ Ξ_shell z₂ :=
      (hΞ_sm.contDiffAt (hOpenU₂.mem_nhds (hU₀_sub hz₂))).differentiableAt (by simp)
    have hdF2 : DifferentiableAt ℝ F (Ξ_shell z₂) := by rwa [← hΞeq]
    have hJ_fd : ∀ z ∈ U₀, DifferentiableAt ℝ Ξ_shell z →
        ∀ u : Vec4, fderiv ℝ Ξ_shell z u = matAct4 (jacobianMat4 Ξ_shell z) u := by
      intro z _ hdz u
      ext μ
      let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
      have hc : HasFDerivAt (fun w => pr (Ξ_shell w)) (pr.comp (fderiv ℝ Ξ_shell z)) z :=
        pr.hasFDerivAt.comp z hdz.hasFDerivAt
      have hv : u = ∑ a : Fin 4, (u a) • basisVec4 a := vec4_eq_sum_basis u
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
        matAct4_apply]
      have hcoord : ∀ a : Fin 4, (fderiv ℝ Ξ_shell z (basisVec4 a)) μ = jacobianMat4 Ξ_shell z μ a := by
        intro a
        change pr (fderiv ℝ Ξ_shell z (basisVec4 a)) = fderiv ℝ (fun w => pr (Ξ_shell w)) z (basisVec4 a)
        rw [hc.fderiv]; rfl
      simp_rw [hcoord]; ring
    have h1 : fderiv ℝ (fun w => F (Ξ_shell w)) z₁ = (fderiv ℝ F (Ξ_shell z₁)).comp (fderiv ℝ Ξ_shell z₁) :=
      (hdF.hasFDerivAt.comp z₁ hdΞ1.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun w => F (Ξ_shell w)) z₂ = (fderiv ℝ F (Ξ_shell z₂)).comp (fderiv ℝ Ξ_shell z₂) :=
      (hdF2.hasFDerivAt.comp z₂ hdΞ2.hasFDerivAt).fderiv
    rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hJ_fd z₂ hz₂ hdΞ2, hJ_fd z₁ hz₁ hdΞ1, ← matAct4_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hΞ_det z₂ (hU₀_sub hz₂))),
        Matrix.one_mul, hΞeq]
  by_contra hnot
  have hseq_ex : ∀ k : ℕ,
      let r_k := r_0 / ((k : ℝ) + 2)
      ∃ z₁ ∈ modelShellCollar4 r_k, ∃ z₂ ∈ modelShellCollar4 r_k,
        Ξ_shell z₁ = Ξ_shell z₂ ∧
        (k : ℝ) + 5 < matEntrySum4 ((jacobianMat4 Ξ_shell z₂)⁻¹ * jacobianMat4 Ξ_shell z₁) := by
    intro k
    let r_k := r_0 / ((k : ℝ) + 2)
    have hrk_pos : 0 < r_k := div_pos hr₀_pos (by positivity)
    have hrk_le_r0_2 : r_k ≤ r_0 / 2 :=
      div_le_div_of_nonneg_left hr₀_pos.le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hrk_le_r2_2 : r_k ≤ r₂ / 2 :=
      le_trans hrk_le_r0_2 (le_trans (half_le_self hr₀_pos.le) hr₀_le)
    by_contra hk_all
    apply hnot
    refine ⟨r_k, hrk_pos, hrk_le_r2_2, (k : ℝ) + 5,
      by linarith only [Nat.cast_nonneg (α := ℝ) k], fun z₁ hz₁ z₂ hz₂ hΞ => ?_⟩
    by_contra hgt
    exact hk_all ⟨z₁, hz₁, z₂, hz₂, hΞ, not_le.mp hgt⟩
  choose z₁_raw hz₁_rk z₂_raw hz₂_rk hΞ_eq_raw hM_gt_raw using hseq_ex
  let L_seq : ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun k => (jacobianMat4 Ξ_shell (z₂_raw k))⁻¹ * jacobianMat4 Ξ_shell (z₁_raw k)
  let L_rev : ℕ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun k => (jacobianMat4 Ξ_shell (z₁_raw k))⁻¹ * jacobianMat4 Ξ_shell (z₂_raw k)
  let M_seq : ℕ → ℝ := fun k => matEntrySum4 (L_seq k)
  let zb₁ : ℕ → Vec4 := fun k => mkShell4 0 (spatialVec3 (z₁_raw k))
  let zb₂ : ℕ → Vec4 := fun k => mkShell4 0 (spatialVec3 (z₂_raw k))
  have hrk_lt_r0 : ∀ k : ℕ, r_0 / ((k : ℝ) + 2) < r_0 :=
    fun k => div_lt_self hr₀_pos (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hz1_U0 : ∀ k : ℕ, z₁_raw k ∈ U₀ :=
    fun k => lt_trans (hz₁_rk k) (hrk_lt_r0 k)
  have hz2_U0 : ∀ k : ℕ, z₂_raw k ∈ U₀ :=
    fun k => lt_trans (hz₂_rk k) (hrk_lt_r0 k)
  have hzb1_U0 : ∀ k : ℕ, zb₁ k ∈ U₀ := fun k => (hslice_inv (z₁_raw k) (hz1_U0 k)).1
  have hzb2_U0 : ∀ k : ℕ, zb₂ k ∈ U₀ := fun k => (hslice_inv (z₂_raw k) (hz2_U0 k)).1
  have hM_pos : ∀ k : ℕ, 0 < M_seq k :=
    fun k => lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 5) (hM_gt_raw k)
  have hneq_raw : ∀ k : ℕ, z₁_raw k ≠ z₂_raw k := by
    intro k heq
    have hL1 : L_seq k = 1 := by
      dsimp only [L_seq]; rw [heq]
      exact Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (hΞ_det (z₂_raw k) (hU₀_sub (hz2_U0 k))))
    have hM4 : M_seq k = 4 := by
      dsimp only [M_seq]; rw [hL1]; unfold matEntrySum4; simp [Fin.sum_univ_four, Matrix.one_apply]; norm_num
    have hgt := hM_gt_raw k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hM4, hgt, hk0]
  have hrf_ne_raw : ∀ k : ℕ,
      modelShellRfn4 (zb₁ k) ≠ 0 ∧ modelShellRfn4 (zb₂ k) ≠ 0 ∧
      0 < modelShellRfn4 (zb₁ k) * modelShellRfn4 (zb₂ k) := by
    intro k
    have hrf1_eq : modelShellRfn4 (zb₁ k) = modelShellRfn4 (z₁_raw k) := by
      unfold modelShellRfn4 shellRadius4; simp [zb₁]
    have hrf1_ne : modelShellRfn4 (z₁_raw k) ≠ 0 := by
      intro hr0
      have hz1_H2 : z₁_raw k ∈ H₂ := ⟨hU₀_sub (hz1_U0 k), hr0⟩
      have hx_H : Ξ_shell (z₁_raw k) ∈ H := hbij_H2.mapsTo hz1_H2
      have hz2_H2 : z₂_raw k ∈ H₂ := by
        dsimp only [H₂]; rw [← hpre_H2]
        exact ⟨hU₀_sub (hz2_U0 k), by rwa [← hΞ_eq_raw k]⟩
      exact hneq_raw k (hbij_H2.injOn hz1_H2 hz2_H2 (hΞ_eq_raw k))
    have hfeq_b : f_W (zb₁ k) = f_W (zb₂ k) := by
      rw [← (hfW_slice (z₁_raw k) (hz1_U0 k)).1, ← (hfW_slice (z₂_raw k) (hz2_U0 k)).1]
      dsimp only [f_W]; rw [hΞ_eq_raw k]
    rw [← hrf1_eq] at hrf1_ne
    have hprod := hsame_sign (zb₁ k) (hzb1_U0 k) (zb₂ k) (hzb2_U0 k) hfeq_b hrf1_ne
    have hrf2_ne : modelShellRfn4 (zb₂ k) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod
    exact ⟨hrf1_ne, hrf2_ne, hprod⟩
  have hgW_det2 : ∀ z ∈ U₂, (g_W z).det ≠ 0 :=
    fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  have hL_slice : ∀ k : ℕ,
      (L_seq k).transpose * g_W (zb₂ k) * L_seq k = g_W (zb₁ k) ∧
      (L_rev k).transpose * g_W (zb₁ k) * L_rev k = g_W (zb₂ k) ∧
      L_rev k = (g_W (zb₁ k))⁻¹ * (L_seq k).transpose * g_W (zb₂ k) ∧
      papapetrouMixed4 g_W modelShellT4 (zb₂ k) * L_seq k =
        L_seq k * papapetrouMixed4 g_W modelShellT4 (zb₁ k) ∧
      papapetrouMu4 g_W modelShellT4 (zb₁ k) = papapetrouMu4 g_W modelShellT4 (zb₂ k) ∧
      P_W (zb₂ k) * L_seq k = L_seq k * P_W (zb₁ k) ∧
      u_W (zb₂ k) = matAct4 (L_seq k) (u_W (zb₁ k)) ∧
      Q_W (zb₁ k) = Q_W (zb₂ k) ∧
      (∀ v : Vec4, fderiv ℝ Q_W (zb₂ k) (matAct4 (L_seq k) v) = fderiv ℝ Q_W (zb₁ k) v) ∧
      (∀ v : Vec4, fderiv ℝ f_W (zb₂ k) (matAct4 (L_seq k) v) = fderiv ℝ f_W (zb₁ k) v) ∧
      (∀ u : Vec4, fderiv ℝ f_W (zb₁ k) (matAct4 (L_rev k) u) = fderiv ℝ f_W (zb₂ k) u) := by
    intro k
    let z₁ := z₁_raw k
    let z₂ := z₂_raw k
    have hz₁_2 : z₁ ∈ U₂ := hU₀_sub (hz1_U0 k)
    have hz₂_2 : z₂ ∈ U₂ := hU₀_sub (hz2_U0 k)
    let J₁ := jacobianMat4 Ξ_shell z₁
    let J₂ := jacobianMat4 Ξ_shell z₂
    have hJ₁_inv : J₁ * J₁⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hΞ_det z₁ hz₁_2))
    have hJ₁_inv_l : J₁⁻¹ * J₁ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z₁ hz₁_2))
    have hJ₂_inv : J₂ * J₂⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hΞ_det z₂ hz₂_2))
    have hJ₂_inv_l : J₂⁻¹ * J₂ = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z₂ hz₂_2))
    have hsl1 := hslice_inv z₁ (hz1_U0 k)
    have hsl2 := hslice_inv z₂ (hz2_U0 k)
    have hp1 := hpap_pb z₁ hz₁_2
    have hp2 := hpap_pb z₂ hz₂_2
    have hg_eq : (L_seq k).transpose * g_W (zb₂ k) * L_seq k = g_W (zb₁ k) := by
      dsimp only [L_seq, g_W, zb₁, zb₂, z₁, z₂, J₁, J₂] at hsl1 hsl2 hJ₂_inv ⊢
      rw [← hsl1.2.1, ← hsl2.2.1]
      unfold pullbackSym2_4
      rw [Matrix.transpose_mul, hΞ_eq_raw k]
      calc (jacobianMat4 Ξ_shell (z₁_raw k)).transpose * ((jacobianMat4 Ξ_shell (z₂_raw k))⁻¹).transpose *
            ((jacobianMat4 Ξ_shell (z₂_raw k)).transpose * g (Ξ_shell (z₂_raw k)) * jacobianMat4 Ξ_shell (z₂_raw k)) *
            ((jacobianMat4 Ξ_shell (z₂_raw k))⁻¹ * jacobianMat4 Ξ_shell (z₁_raw k))
          = (jacobianMat4 Ξ_shell (z₁_raw k)).transpose *
              ((jacobianMat4 Ξ_shell (z₂_raw k) * (jacobianMat4 Ξ_shell (z₂_raw k))⁻¹).transpose *
                g (Ξ_shell (z₂_raw k)) *
                (jacobianMat4 Ξ_shell (z₂_raw k) * (jacobianMat4 Ξ_shell (z₂_raw k))⁻¹)) *
              jacobianMat4 Ξ_shell (z₁_raw k) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (jacobianMat4 Ξ_shell (z₁_raw k)).transpose * g (Ξ_shell (z₂_raw k)) *
              jacobianMat4 Ξ_shell (z₁_raw k) := by
              rw [hJ₂_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hg_rev_eq : (L_rev k).transpose * g_W (zb₁ k) * L_rev k = g_W (zb₂ k) := by
      dsimp only [L_rev, g_W, zb₁, zb₂, z₁, z₂, J₁, J₂] at hsl1 hsl2 hJ₁_inv ⊢
      rw [← hsl1.2.1, ← hsl2.2.1]
      unfold pullbackSym2_4
      rw [Matrix.transpose_mul, ← hΞ_eq_raw k]
      calc (jacobianMat4 Ξ_shell (z₂_raw k)).transpose * ((jacobianMat4 Ξ_shell (z₁_raw k))⁻¹).transpose *
            ((jacobianMat4 Ξ_shell (z₁_raw k)).transpose * g (Ξ_shell (z₁_raw k)) * jacobianMat4 Ξ_shell (z₁_raw k)) *
            ((jacobianMat4 Ξ_shell (z₁_raw k))⁻¹ * jacobianMat4 Ξ_shell (z₂_raw k))
          = (jacobianMat4 Ξ_shell (z₂_raw k)).transpose *
              ((jacobianMat4 Ξ_shell (z₁_raw k) * (jacobianMat4 Ξ_shell (z₁_raw k))⁻¹).transpose *
                g (Ξ_shell (z₁_raw k)) *
                (jacobianMat4 Ξ_shell (z₁_raw k) * (jacobianMat4 Ξ_shell (z₁_raw k))⁻¹)) *
              jacobianMat4 Ξ_shell (z₂_raw k) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (jacobianMat4 Ξ_shell (z₂_raw k)).transpose * g (Ξ_shell (z₁_raw k)) *
              jacobianMat4 Ξ_shell (z₂_raw k) := by
              rw [hJ₁_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hL_mul_rev : L_seq k * L_rev k = 1 := by
      dsimp only [L_seq, L_rev]
      calc J₂⁻¹ * J₁ * (J₁⁻¹ * J₂) = J₂⁻¹ * (J₁ * J₁⁻¹) * J₂ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hJ₁_inv, Matrix.mul_one, hJ₂_inv_l]
    have hrev_eq : L_rev k = (g_W (zb₁ k))⁻¹ * (L_seq k).transpose * g_W (zb₂ k) := by
      have hGi1 : (g_W (zb₁ k))⁻¹ * g_W (zb₁ k) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hgW_det2 _ (hU₀_sub (hzb1_U0 k))))
      calc L_rev k = ((g_W (zb₁ k))⁻¹ * g_W (zb₁ k)) * L_rev k := by rw [hGi1, Matrix.one_mul]
        _ = (g_W (zb₁ k))⁻¹ * ((L_seq k).transpose * g_W (zb₂ k) * L_seq k) * L_rev k := by
              rw [hg_eq]
        _ = (g_W (zb₁ k))⁻¹ * (L_seq k).transpose * g_W (zb₂ k) * (L_seq k * L_rev k) := by
              simp only [Matrix.mul_assoc]
        _ = (g_W (zb₁ k))⁻¹ * (L_seq k).transpose * g_W (zb₂ k) := by
              rw [hL_mul_rev, Matrix.mul_one]
    have hM_eq : papapetrouMixed4 g_W modelShellT4 (zb₂ k) * L_seq k =
        L_seq k * papapetrouMixed4 g_W modelShellT4 (zb₁ k) := by
      have h1 : papapetrouMixed4 g T (Ξ_shell z₁) * J₁ =
          J₁ * papapetrouMixed4 g_W modelShellT4 z₁ := hp1.1
      have h2 : papapetrouMixed4 g T (Ξ_shell z₂) * J₂ =
          J₂ * papapetrouMixed4 g_W modelShellT4 z₂ := hp2.1
      have hs1 : papapetrouMixed4 g_W modelShellT4 z₁ = papapetrouMixed4 g_W modelShellT4 (zb₁ k) :=
        hsl1.2.2.1
      have hs2 : papapetrouMixed4 g_W modelShellT4 z₂ = papapetrouMixed4 g_W modelShellT4 (zb₂ k) :=
        hsl2.2.2.1
      rw [← hs1, ← hs2]
      change papapetrouMixed4 g_W modelShellT4 z₂ * (J₂⁻¹ * J₁) =
        (J₂⁻¹ * J₁) * papapetrouMixed4 g_W modelShellT4 z₁
      have hΞ12 : Ξ_shell z₁ = Ξ_shell z₂ := hΞ_eq_raw k
      rw [hΞ12] at h1
      calc papapetrouMixed4 g_W modelShellT4 z₂ * (J₂⁻¹ * J₁)
          = (J₂⁻¹ * J₂) * papapetrouMixed4 g_W modelShellT4 z₂ * (J₂⁻¹ * J₁) := by
              rw [hJ₂_inv_l, Matrix.one_mul]
        _ = J₂⁻¹ * ((J₂ * papapetrouMixed4 g_W modelShellT4 z₂) * (J₂⁻¹ * J₁)) := by
              simp only [Matrix.mul_assoc]
        _ = J₂⁻¹ * (papapetrouMixed4 g T (Ξ_shell z₂) * (J₂ * J₂⁻¹) * J₁) := by
              rw [← h2]; simp only [Matrix.mul_assoc]
        _ = (J₂⁻¹ * J₁) * papapetrouMixed4 g_W modelShellT4 z₁ := by
              rw [hJ₂_inv, Matrix.mul_one, h1]; simp only [Matrix.mul_assoc]
    have hμ_eq : papapetrouMu4 g_W modelShellT4 (zb₁ k) = papapetrouMu4 g_W modelShellT4 (zb₂ k) := by
      dsimp only [g_W, zb₁, zb₂, z₁, z₂] at hsl1 hsl2 hp1 hp2 ⊢
      rw [← hsl1.2.2.2.2.1, ← hsl2.2.2.2.2.1, hp1.2.2.1, hp2.2.2.1, hΞ_eq_raw k]
    have hP_eq : P_W (zb₂ k) * L_seq k = L_seq k * P_W (zb₁ k) := by
      have h1 : papapetrouProjPlus4 g T (Ξ_shell z₁) * J₁ = J₁ * P_W z₁ := hp1.2.2.2.1
      have h2 : papapetrouProjPlus4 g T (Ξ_shell z₂) * J₂ = J₂ * P_W z₂ := hp2.2.2.2.1
      have hs1 : P_W z₁ = P_W (zb₁ k) := hsl1.2.2.2.2.2.1
      have hs2 : P_W z₂ = P_W (zb₂ k) := hsl2.2.2.2.2.2.1
      rw [← hs1, ← hs2]
      change P_W z₂ * (J₂⁻¹ * J₁) = (J₂⁻¹ * J₁) * P_W z₁
      have hΞ12 : Ξ_shell z₁ = Ξ_shell z₂ := hΞ_eq_raw k
      rw [hΞ12] at h1
      calc P_W z₂ * (J₂⁻¹ * J₁)
          = (J₂⁻¹ * J₂) * P_W z₂ * (J₂⁻¹ * J₁) := by
              rw [hJ₂_inv_l, Matrix.one_mul]
        _ = J₂⁻¹ * ((J₂ * P_W z₂) * (J₂⁻¹ * J₁)) := by
              simp only [Matrix.mul_assoc]
        _ = J₂⁻¹ * (papapetrouProjPlus4 g T (Ξ_shell z₂) * (J₂ * J₂⁻¹) * J₁) := by
              rw [← h2]; simp only [Matrix.mul_assoc]
        _ = (J₂⁻¹ * J₁) * P_W z₁ := by
              rw [hJ₂_inv, Matrix.mul_one, h1]; simp only [Matrix.mul_assoc]
    have hu_eq : u_W (zb₂ k) = matAct4 (L_seq k) (u_W (zb₁ k)) := by
      have hs1 : u_W z₁ = u_W (zb₁ k) := hsl1.2.2.2.2.2.2.1
      have hs2 : u_W z₂ = u_W (zb₂ k) := hsl2.2.2.2.2.2.2.1
      have h1 : papapetrouProjVec4 g T (Ξ_shell z₁) = matAct4 J₁ (u_W z₁) := hp1.2.2.2.2.1
      have h2 : papapetrouProjVec4 g T (Ξ_shell z₂) = matAct4 J₂ (u_W z₂) := hp2.2.2.2.2.1
      have hΞ12 : Ξ_shell z₁ = Ξ_shell z₂ := hΞ_eq_raw k
      rw [hΞ12] at h1
      rw [← hs1, ← hs2]
      change u_W z₂ = matAct4 (J₂⁻¹ * J₁) (u_W z₁)
      have h3 : matAct4 J₂ (u_W z₂) = matAct4 J₁ (u_W z₁) := h2.symm.trans h1
      have h4 := congr_arg (matAct4 J₂⁻¹) h3
      rwa [← matAct4_mul, hJ₂_inv_l, matAct4_one, ← matAct4_mul] at h4
    have hQ_eq : Q_W (zb₁ k) = Q_W (zb₂ k) := by
      have hs1 : Q_W z₁ = Q_W (zb₁ k) := hsl1.2.2.2.2.2.2.2.1
      have hs2 : Q_W z₂ = Q_W (zb₂ k) := hsl2.2.2.2.2.2.2.2.1
      have h1 : Q_W z₁ = papapetrouNormScalar4 g T (Ξ_shell z₁) := hp1.2.2.2.2.2
      have h2 : Q_W z₂ = papapetrouNormScalar4 g T (Ξ_shell z₂) := hp2.2.2.2.2.2
      have hΞ12 : Ξ_shell z₁ = Ξ_shell z₂ := hΞ_eq_raw k
      rw [← hs1, ← hs2, h1, h2, hΞ12]
    have hfdQ_eq : ∀ v : Vec4, fderiv ℝ Q_W (zb₂ k) (matAct4 (L_seq k) v) = fderiv ℝ Q_W (zb₁ k) v := by
      intro v
      rw [← hsl1.2.2.2.2.2.2.2.2, ← hsl2.2.2.2.2.2.2.2.2]
      have hev1 : Q_W =ᶠ[𝓝 z₁] fun w => papapetrouNormScalar4 g T (Ξ_shell w) := by
        filter_upwards [hOpenU₂.mem_nhds hz₁_2] with w hw using (hpap_pb w hw).2.2.2.2.2
      have hev2 : Q_W =ᶠ[𝓝 z₂] fun w => papapetrouNormScalar4 g T (Ξ_shell w) := by
        filter_upwards [hOpenU₂.mem_nhds hz₂_2] with w hw using (hpap_pb w hw).2.2.2.2.2
      rw [hev1.fderiv_eq, hev2.fderiv_eq]
      exact hchain_L (hz1_U0 k) (hz2_U0 k) (hΞ_eq_raw k)
        ((hQΩ_sm.contDiffAt (hOpenΩ_pos.mem_nhds (hΞ_maps_pos (hz1_U0 k)))).differentiableAt (by simp)) v
    have hfdf_eq : ∀ v : Vec4, fderiv ℝ f_W (zb₂ k) (matAct4 (L_seq k) v) = fderiv ℝ f_W (zb₁ k) v := by
      intro v
      rw [← (hfW_slice z₁ (hz1_U0 k)).2, ← (hfW_slice z₂ (hz2_U0 k)).2]
      exact hchain_L (hz1_U0 k) (hz2_U0 k) (hΞ_eq_raw k)
        ((hfH_sm.contDiffAt (hOpenΩ.mem_nhds (hΞ_maps hz₁_2))).differentiableAt (by simp)) v
    have hfdf_rev : ∀ u : Vec4, fderiv ℝ f_W (zb₁ k) (matAct4 (L_rev k) u) = fderiv ℝ f_W (zb₂ k) u := by
      intro u
      rw [← (hfW_slice z₁ (hz1_U0 k)).2, ← (hfW_slice z₂ (hz2_U0 k)).2]
      exact hchain_L (hz2_U0 k) (hz1_U0 k) (hΞ_eq_raw k).symm
        ((hfH_sm.contDiffAt (hOpenΩ.mem_nhds (hΞ_maps hz₂_2))).differentiableAt (by simp)) u
    exact ⟨hg_eq, hg_rev_eq, hrev_eq, hM_eq, hμ_eq, hP_eq, hu_eq, hQ_eq, hfdQ_eq, hfdf_eq, hfdf_rev⟩
  let K_mat : Set (Fin 4 × Fin 4 → ℝ) :=
    Set.pi Set.univ fun _ : Fin 4 × Fin 4 => Icc (-1 : ℝ) 1
  let K_tot : Set (Vec4 × Vec4 × (Fin 4 × Fin 4 → ℝ)) :=
    closedBall (0 : Vec4) 3 ×ˢ (closedBall (0 : Vec4) 3 ×ˢ K_mat)
  have hK_comp : IsCompact K_tot :=
    (isCompact_closedBall (0 : Vec4) 3).prod
      ((isCompact_closedBall (0 : Vec4) 3).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  let seq_tot : ℕ → Vec4 × Vec4 × (Fin 4 × Fin 4 → ℝ) :=
    fun k => (zb₁ k, (zb₂ k, fun p => ((M_seq k)⁻¹ • L_seq k) p.1 p.2))
  have hnorm_zb_le3 : ∀ z ∈ U₀, ‖mkShell4 0 (spatialVec3 z)‖ ≤ 3 := by
    intro z hz
    have hR : ‖spatialVec3 z‖ < 2 + r_0 := by
      have h1 : |‖spatialVec3 z‖ - 2| < r_0 := hz
      linarith only [(abs_lt.mp h1).2]
    have hsq : ‖mkShell4 0 (spatialVec3 z)‖ ^ 2 ≤ 3 ^ 2 := by
      have hsp_sq : ‖spatialVec3 z‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
        nlinarith only [hR, hr₀_half, norm_nonneg (spatialVec3 z)]
      rw [PiLp.norm_sq_eq_of_L2] at hsp_sq ⊢
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        mkShell4_zero, mkShell4_one, mkShell4_two, mkShell4_three, spatialVec3,
        mkVec3_zero, mkVec3_one, mkVec3_two] at hsp_sq ⊢
      linarith only [hsp_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hseq_mem_K : ∀ k : ℕ, seq_tot k ∈ K_tot := by
    intro k
    refine ⟨by simpa [mem_closedBall_zero_iff] using hnorm_zb_le3 (z₁_raw k) (hz1_U0 k),
            by simpa [mem_closedBall_zero_iff] using hnorm_zb_le3 (z₂_raw k) (hz2_U0 k), ?_⟩
    intro p _
    have hle : |((M_seq k)⁻¹ • L_seq k) p.1 p.2| ≤ 1 := by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hM_pos k))]
      rw [inv_mul_le_iff₀ (hM_pos k), mul_one]
      exact abs_entry_le_matEntrySum4 (L_seq k) p.1 p.2
    exact abs_le.mp hle
  rcases hK_comp.tendsto_subseq hseq_mem_K with ⟨⟨w₁, w₂, L_fn⟩, _, φ, hφ_mono, hφ_lim⟩
  let L_inf : Matrix (Fin 4) (Fin 4) ℝ := fun i j => L_fn (i, j)
  have hw₁_lim : Tendsto (zb₁ ∘ φ) atTop (𝓝 w₁) := (continuous_fst.tendsto _).comp hφ_lim
  have hw₂_lim : Tendsto (zb₂ ∘ φ) atTop (𝓝 w₂) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hL_norm_lim : ∀ i j : Fin 4,
      Tendsto (fun n => ((M_seq (φ n))⁻¹ • L_seq (φ n)) i j) atTop (𝓝 (L_inf i j)) := by
    intro i j
    exact (((continuous_apply (i, j)).comp (continuous_snd.comp continuous_snd)).tendsto _).comp hφ_lim
  have hL_mat_lim : Tendsto (fun n => (M_seq (φ n))⁻¹ • L_seq (φ n)) atTop (𝓝 L_inf) := by
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hL_norm_lim i j
  have hM_phi_top : Tendsto (fun n => M_seq (φ n)) atTop atTop := by
    refine tendsto_atTop.mpr fun B => ?_
    rcases Filter.eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop (Nat.ceil B)) with
      ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hN n hn)
    have h3 := hM_gt_raw (φ n)
    linarith only [h1, h2, h3]
  have hMinv_lim0 : Tendsto (fun n => (M_seq (φ n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hM_phi_top
  have hw₁_0 : w₁ 0 = 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto w₁).comp hw₁_lim
    have h0 : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ (zb₁ ∘ φ)) = fun _ => (0 : ℝ) := rfl
    rw [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hw₂_0 : w₂ 0 = 0 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto w₂).comp hw₂_lim
    have h0 : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ (zb₂ ∘ φ)) = fun _ => (0 : ℝ) := rfl
    rw [h0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hrf_cont : Continuous modelShellRfn4 :=
    (continuous_norm.comp contDiff_spatialVec3.continuous).sub continuous_const
  have hrk_phi_0 : Tendsto (fun n => r_0 / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
    have hden_top : Tendsto (fun n => (φ n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_top)
  have hw₁_rf0 : modelShellRfn4 w₁ = 0 := by
    have h1 : Tendsto (fun n => |modelShellRfn4 (zb₁ (φ n))|) atTop (𝓝 (|modelShellRfn4 w₁|)) :=
      ((hrf_cont.abs).tendsto w₁).comp hw₁_lim
    have h0 : Tendsto (fun n => |modelShellRfn4 (zb₁ (φ n))|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _)
        (fun n => by
          have hrf_eq : modelShellRfn4 (zb₁ (φ n)) = modelShellRfn4 (z₁_raw (φ n)) := by
            unfold modelShellRfn4 shellRadius4; simp [zb₁]
          rw [hrf_eq]; exact (hz₁_rk (φ n)).le)
        hrk_phi_0
    exact abs_eq_zero.mp (tendsto_nhds_unique h1 h0)
  have hw₂_rf0 : modelShellRfn4 w₂ = 0 := by
    have h1 : Tendsto (fun n => |modelShellRfn4 (zb₂ (φ n))|) atTop (𝓝 (|modelShellRfn4 w₂|)) :=
      ((hrf_cont.abs).tendsto w₂).comp hw₂_lim
    have h0 : Tendsto (fun n => |modelShellRfn4 (zb₂ (φ n))|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _)
        (fun n => by
          have hrf_eq : modelShellRfn4 (zb₂ (φ n)) = modelShellRfn4 (z₂_raw (φ n)) := by
            unfold modelShellRfn4 shellRadius4; simp [zb₂]
          rw [hrf_eq]; exact (hz₂_rk (φ n)).le)
        hrk_phi_0
    exact abs_eq_zero.mp (tendsto_nhds_unique h1 h0)
  have hw₁_H0 : w₁ ∈ H₀ :=
    ⟨by change |modelShellRfn4 w₁| < r_0; rw [hw₁_rf0, abs_zero]; exact hr₀_pos, hw₁_rf0⟩
  have hw₂_H0 : w₂ ∈ H₀ :=
    ⟨by change |modelShellRfn4 w₂| < r_0; rw [hw₂_rf0, abs_zero]; exact hr₀_pos, hw₂_rf0⟩
  have hL_inf_ne : L_inf ≠ 0 := by
    have h1 := (continuous_matEntrySum4.tendsto L_inf).comp hL_mat_lim
    have hconst1 : (matEntrySum4 ∘ fun n => (M_seq (φ n))⁻¹ • L_seq (φ n)) = fun _ => (1 : ℝ) := by
      ext n; dsimp only [Function.comp]
      rw [matEntrySum4_smul, abs_of_pos (inv_pos.mpr (hM_pos (φ n))),
          inv_mul_cancel₀ (hM_pos (φ n)).ne']
    rw [hconst1] at h1
    have hsum1 : matEntrySum4 L_inf = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    intro h0; rw [h0, (matEntrySum4_eq_zero_iff 0).mpr rfl] at hsum1; norm_num at hsum1
  have hdf_cont : ∀ μ : Fin 4, ContinuousOn (pderiv4 μ f_W) U₀ :=
    fun μ => (contDiffOn_pderiv4_of_isOpen hOpenU₀ hfW_sm μ).continuousOn
  have hgW_cont0 : ∀ a b : Fin 4, ContinuousOn (fun z => g_W z a b) U₀ :=
    fun a b => (hVacW.smooth a b).continuousOn.mono hU₀_sub
  have hgWinv_cont0 : ∀ a b : Fin 4, ContinuousOn (fun z => (g_W z)⁻¹ a b) U₀ :=
    fun a b => ((contDiffOn_matrix4_inv hVacW.smooth hgW_det2 a b).continuousOn).mono hU₀_sub
  have hpapW_sm := contDiffOn_papapetrou_fields (T := modelShellT4) hOpenU₂ hVacW.smooth hgW_det2 contDiffOn_const
  have hMW_cont0 : ∀ a b : Fin 4, ContinuousOn (fun z => papapetrouMixed4 g_W modelShellT4 z a b) U₀ :=
    fun a b => (hpapW_sm.1 a b).continuousOn.mono hU₀_sub
  have hμW_cont0 : ContinuousOn (papapetrouMu4 g_W modelShellT4) U₀ := by
    have hΩ4_pos : 0 < Ω_rot ^ 4 := by
      have h2 : 0 < Ω_rot ^ 2 := sq_pos_of_ne_zero hΩ_ne; positivity
    exact (hpapW_sm.2.2 hU₀_sub (fun z hz => lt_of_lt_of_le hΩ4_pos (htr_pos z hz))).1.continuousOn
  have hfd_fW_sum : ∀ z ∈ U₀, ∀ v : Vec4,
      fderiv ℝ f_W z v = ∑ μ : Fin 4, v μ * pderiv4 μ f_W z := by
    intro z _ v
    have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := vec4_eq_sum_basis v
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hmat_mul_lim : ∀ {A B : ℕ → Matrix (Fin 4) (Fin 4) ℝ}
      {A₀ B₀ : Matrix (Fin 4) (Fin 4) ℝ}
      (hA : ∀ i j : Fin 4, Tendsto (fun n => A n i j) atTop (𝓝 (A₀ i j)))
      (hB : ∀ i j : Fin 4, Tendsto (fun n => B n i j) atTop (𝓝 (B₀ i j)))
      (i j : Fin 4),
      Tendsto (fun n => (A n * B n) i j) atTop (𝓝 ((A₀ * B₀) i j)) := by
    intro A B A₀ B₀ hA hB i j
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun k _ => (hA i k).mul (hB k j)
  let L_inv_inf := (g_W w₁)⁻¹ * L_inf.transpose * g_W w₂
  have hLinv_norm_lim : ∀ i j : Fin 4,
      Tendsto (fun n => ((M_seq (φ n))⁻¹ • L_rev (φ n)) i j) atTop (𝓝 (L_inv_inf i j)) := by
    intro i j
    have hrew : ∀ n : ℕ, (M_seq (φ n))⁻¹ • L_rev (φ n) =
        (g_W (zb₁ (φ n)))⁻¹ * ((M_seq (φ n))⁻¹ • L_seq (φ n)).transpose * g_W (zb₂ (φ n)) := by
      intro n
      rw [(hL_slice (φ n)).2.2.1, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hrew]
    have hg1i : ∀ a b : Fin 4, Tendsto (fun n => (g_W (zb₁ (φ n)))⁻¹ a b) atTop (𝓝 ((g_W w₁)⁻¹ a b)) :=
      fun a b => ((hgWinv_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim
    have hg2 : ∀ a b : Fin 4, Tendsto (fun n => g_W (zb₂ (φ n)) a b) atTop (𝓝 (g_W w₂ a b)) :=
      fun a b => ((hgW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim
    have hLt : ∀ a b : Fin 4,
        Tendsto (fun n => ((M_seq (φ n))⁻¹ • L_seq (φ n)).transpose a b) atTop (𝓝 (L_inf.transpose a b)) :=
      fun a b => hL_norm_lim b a
    exact hmat_mul_lim (fun a b => hmat_mul_lim hg1i hLt a b) hg2 i j
  have hdf_L : ∀ v : Vec4, fderiv ℝ f_W w₂ (matAct4 L_inf v) = 0 := by
    intro v
    rw [hfd_fW_sum w₂ hw₂_H0.1]
    have hlim_l : Tendsto (fun n =>
        ∑ μ : Fin 4, (matAct4 ((M_seq (φ n))⁻¹ • L_seq (φ n)) v) μ * pderiv4 μ f_W (zb₂ (φ n)))
        atTop (𝓝 (∑ μ : Fin 4, (matAct4 L_inf v) μ * pderiv4 μ f_W w₂)) := by
      refine tendsto_finsetSum _ fun μ _ => ?_
      have h1 : Tendsto (fun n => (matAct4 ((M_seq (φ n))⁻¹ • L_seq (φ n)) v) μ)
          atTop (𝓝 ((matAct4 L_inf v) μ)) := by
        simp only [matAct4_apply]
        exact tendsto_finsetSum _ fun j _ => (hL_norm_lim μ j).mul_const (v j)
      exact h1.mul (((hdf_cont μ).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim)
    have hlim_r : Tendsto (fun n =>
        (M_seq (φ n))⁻¹ * ∑ μ : Fin 4, v μ * pderiv4 μ f_W (zb₁ (φ n)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ∑ μ : Fin 4, v μ * pderiv4 μ f_W (zb₁ (φ n)))
          atTop (𝓝 (∑ μ : Fin 4, v μ * pderiv4 μ f_W w₁)) :=
        tendsto_finsetSum _ fun μ _ =>
          tendsto_const_nhds.mul
            (((hdf_cont μ).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim)
      simpa using hMinv_lim0.mul h2
    have heq_n : ∀ n : ℕ,
        (∑ μ : Fin 4, (matAct4 ((M_seq (φ n))⁻¹ • L_seq (φ n)) v) μ * pderiv4 μ f_W (zb₂ (φ n))) =
        (M_seq (φ n))⁻¹ * ∑ μ : Fin 4, v μ * pderiv4 μ f_W (zb₁ (φ n)) := by
      intro n
      rw [← hfd_fW_sum (zb₂ (φ n)) (hzb2_U0 (φ n)),
          ← hfd_fW_sum (zb₁ (φ n)) (hzb1_U0 (φ n)),
          matAct4_smul_mat, map_smul, smul_eq_mul, (hL_slice (φ n)).2.2.2.2.2.2.2.2.2.1 v]
    exact tendsto_nhds_unique (hlim_l.congr heq_n) hlim_r
  have hdf_Linv : ∀ u : Vec4, fderiv ℝ f_W w₁ (matAct4 L_inv_inf u) = 0 := by
    intro u
    rw [hfd_fW_sum w₁ hw₁_H0.1]
    have hlim_l : Tendsto (fun n =>
        ∑ μ : Fin 4, (matAct4 ((M_seq (φ n))⁻¹ • L_rev (φ n)) u) μ * pderiv4 μ f_W (zb₁ (φ n)))
        atTop (𝓝 (∑ μ : Fin 4, (matAct4 L_inv_inf u) μ * pderiv4 μ f_W w₁)) := by
      refine tendsto_finsetSum _ fun μ _ => ?_
      have h1 : Tendsto (fun n => (matAct4 ((M_seq (φ n))⁻¹ • L_rev (φ n)) u) μ)
          atTop (𝓝 ((matAct4 L_inv_inf u) μ)) := by
        simp only [matAct4_apply]
        exact tendsto_finsetSum _ fun j _ => (hLinv_norm_lim μ j).mul_const (u j)
      exact h1.mul (((hdf_cont μ).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim)
    have hlim_r : Tendsto (fun n =>
        (M_seq (φ n))⁻¹ * ∑ μ : Fin 4, u μ * pderiv4 μ f_W (zb₂ (φ n)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ∑ μ : Fin 4, u μ * pderiv4 μ f_W (zb₂ (φ n)))
          atTop (𝓝 (∑ μ : Fin 4, u μ * pderiv4 μ f_W w₂)) :=
        tendsto_finsetSum _ fun μ _ =>
          tendsto_const_nhds.mul
            (((hdf_cont μ).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim)
      simpa using hMinv_lim0.mul h2
    have heq_n : ∀ n : ℕ,
        (∑ μ : Fin 4, (matAct4 ((M_seq (φ n))⁻¹ • L_rev (φ n)) u) μ * pderiv4 μ f_W (zb₁ (φ n))) =
        (M_seq (φ n))⁻¹ * ∑ μ : Fin 4, u μ * pderiv4 μ f_W (zb₂ (φ n)) := by
      intro n
      rw [← hfd_fW_sum (zb₁ (φ n)) (hzb1_U0 (φ n)),
          ← hfd_fW_sum (zb₂ (φ n)) (hzb2_U0 (φ n)),
          matAct4_smul_mat, map_smul, smul_eq_mul, (hL_slice (φ n)).2.2.2.2.2.2.2.2.2.2 u]
    exact tendsto_nhds_unique (hlim_l.congr heq_n) hlim_r
  have hiso_L : L_inf.transpose * g_W w₂ * L_inf = 0 := by
    ext i j
    have hg1 : ∀ a b : Fin 4, Tendsto (fun n => g_W (zb₁ (φ n)) a b) atTop (𝓝 (g_W w₁ a b)) :=
      fun a b => ((hgW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim
    have hg2 : ∀ a b : Fin 4, Tendsto (fun n => g_W (zb₂ (φ n)) a b) atTop (𝓝 (g_W w₂ a b)) :=
      fun a b => ((hgW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim
    have hlim_l := hmat_mul_lim
      (fun a b => hmat_mul_lim (fun p q => hL_norm_lim q p) hg2 a b) hL_norm_lim i j
    have hlim_r : Tendsto (fun n => ((M_seq (φ n))⁻¹ * (M_seq (φ n))⁻¹) * g_W (zb₁ (φ n)) i j)
        atTop (𝓝 0) := by
      simpa using (hMinv_lim0.mul hMinv_lim0).mul (hg1 i j)
    have heq_n : ∀ n : ℕ,
        (((M_seq (φ n))⁻¹ • L_seq (φ n)).transpose * g_W (zb₂ (φ n)) *
          ((M_seq (φ n))⁻¹ • L_seq (φ n))) i j =
        ((M_seq (φ n))⁻¹ * (M_seq (φ n))⁻¹) * g_W (zb₁ (φ n)) i j := by
      intro n
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, (hL_slice (φ n)).1, Matrix.smul_apply, smul_eq_mul]
    exact tendsto_nhds_unique (hlim_l.congr heq_n) hlim_r
  have hiso_Linv : L_inv_inf.transpose * g_W w₁ * L_inv_inf = 0 := by
    ext i j
    have hg1 : ∀ a b : Fin 4, Tendsto (fun n => g_W (zb₁ (φ n)) a b) atTop (𝓝 (g_W w₁ a b)) :=
      fun a b => ((hgW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim
    have hg2 : ∀ a b : Fin 4, Tendsto (fun n => g_W (zb₂ (φ n)) a b) atTop (𝓝 (g_W w₂ a b)) :=
      fun a b => ((hgW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim
    have hlim_l := hmat_mul_lim
      (fun a b => hmat_mul_lim (fun p q => hLinv_norm_lim q p) hg1 a b) hLinv_norm_lim i j
    have hlim_r : Tendsto (fun n => ((M_seq (φ n))⁻¹ * (M_seq (φ n))⁻¹) * g_W (zb₂ (φ n)) i j)
        atTop (𝓝 0) := by
      simpa using (hMinv_lim0.mul hMinv_lim0).mul (hg2 i j)
    have heq_n : ∀ n : ℕ,
        (((M_seq (φ n))⁻¹ • L_rev (φ n)).transpose * g_W (zb₁ (φ n)) *
          ((M_seq (φ n))⁻¹ • L_rev (φ n))) i j =
        ((M_seq (φ n))⁻¹ * (M_seq (φ n))⁻¹) * g_W (zb₂ (φ n)) i j := by
      intro n
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, (hL_slice (φ n)).2.1, Matrix.smul_apply, smul_eq_mul]
    exact tendsto_nhds_unique (hlim_l.congr heq_n) hlim_r
  have hM_comm : papapetrouMixed4 g_W modelShellT4 w₂ * L_inf =
      L_inf * papapetrouMixed4 g_W modelShellT4 w₁ := by
    ext i j
    have hM1 : ∀ a b : Fin 4, Tendsto (fun n => papapetrouMixed4 g_W modelShellT4 (zb₁ (φ n)) a b)
        atTop (𝓝 (papapetrouMixed4 g_W modelShellT4 w₁ a b)) :=
      fun a b => ((hMW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim
    have hM2 : ∀ a b : Fin 4, Tendsto (fun n => papapetrouMixed4 g_W modelShellT4 (zb₂ (φ n)) a b)
        atTop (𝓝 (papapetrouMixed4 g_W modelShellT4 w₂ a b)) :=
      fun a b => ((hMW_cont0 a b).continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim
    have hlim_l := hmat_mul_lim hM2 hL_norm_lim i j
    have hlim_r := hmat_mul_lim hL_norm_lim hM1 i j
    have heq_n : ∀ n : ℕ,
        (papapetrouMixed4 g_W modelShellT4 (zb₂ (φ n)) * ((M_seq (φ n))⁻¹ • L_seq (φ n))) i j =
        (((M_seq (φ n))⁻¹ • L_seq (φ n)) * papapetrouMixed4 g_W modelShellT4 (zb₁ (φ n))) i j := by
      intro n
      rw [Matrix.mul_smul, Matrix.smul_mul, (hL_slice (φ n)).2.2.2.1]
    exact tendsto_nhds_unique (hlim_l.congr heq_n) hlim_r
  have hμ_eq_lim : papapetrouMu4 g_W modelShellT4 w₁ = papapetrouMu4 g_W modelShellT4 w₂ := by
    have hlim1 := (hμW_cont0.continuousAt (hOpenU₀.mem_nhds hw₁_H0.1)).tendsto.comp hw₁_lim
    have hlim2 := (hμW_cont0.continuousAt (hOpenU₀.mem_nhds hw₂_H0.1)).tendsto.comp hw₂_lim
    have heq_n : (papapetrouMu4 g_W modelShellT4 ∘ (zb₁ ∘ φ)) =
        (papapetrouMu4 g_W modelShellT4 ∘ (zb₂ ∘ φ)) :=
      funext fun n => (hL_slice (φ n)).2.2.2.2.1
    rw [heq_n] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  rcases modelShell_horizon_null_cone_pole_rigidity hr₂_pos hr₂_half ha₀ hΩ_ne hr₀_pos hr₀_le
      hcf_pos hσ_sign hVacW hflowT_g hflowZ_g hKZ_deriv hWit hfW_sm hfW_bds
      hw₁_H0 hw₂_H0 hw₁_0 hw₂_0 hL_inf_ne hdf_L hdf_Linv hiso_L hiso_Linv hM_comm hμ_eq_lim with
    ⟨s₁, hs₁, s₂, hs₂, hw₁_pole, hw₂_pole⟩
  rw [hw₁_pole] at hw₁_lim hw₁_H0
  rw [hw₂_pole] at hw₂_lim hw₂_H0
  exact modelShell_pole_blowup_contradiction ha₀ hs₁ hs₂
    hgW_cont0 (fun z hz => (hVacW.lorentzian z (hU₀_sub hz)).isSymm)
    (fun a b => (hPW_sm a b).continuousOn) huW_sm.continuousOn hPW_idem hpole
    (z₁ := zb₁ ∘ φ) (z₂ := zb₂ ∘ φ) (L := L_seq ∘ φ)
    (fun n => ⟨hzb1_U0 (φ n), hzb2_U0 (φ n), rfl, rfl,
      (hrf_ne_raw (φ n)).1, (hrf_ne_raw (φ n)).2.1, (hrf_ne_raw (φ n)).2.2⟩)
    hw₁_H0.1 hw₂_H0.1 hw₁_lim hw₂_lim hM_phi_top
    (fun n => ⟨(hL_slice (φ n)).1, (hL_slice (φ n)).2.2.2.2.2.1,
      (hL_slice (φ n)).2.2.2.2.2.2.1, (hL_slice (φ n)).2.2.2.2.2.2.2.1,
      (hL_slice (φ n)).2.2.2.2.2.2.2.2.1⟩)

private lemma matAct4_apply_zero (M : Matrix (Fin 4) (Fin 4) ℝ) : matAct4 M 0 = 0 := by
  ext e; simp only [matAct4, WithLp.equiv_symm_apply, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero]

private lemma contDiffAt_differentiableAt_top
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

/-! ### Section 3: Radial Monodromy Injectivity and Smooth Global Collar Inverse -/

private lemma ite_of_pos {P : Prop} [Decidable P] {α : Type*} (h : P) {a b : α} :
    (if P then a else b) = a := by simp [h]

private lemma ite_of_neg {P : Prop} [Decidable P] {α : Type*} (h : ¬P) {a b : α} :
    (if P then a else b) = b := by simp [h]

private def matToCLM4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Vec4 →L[ℝ] Vec4 :=
  ∑ i : Fin 4, (∑ j : Fin 4, M i j • EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec4 i)

private lemma matToCLM4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    matToCLM4 M v = matAct4 M v := by
  ext i; fin_cases i <;>
    simp [matToCLM4, matAct4, Fin.sum_univ_four, basisVec4, EuclideanSpace.single]

private def matToCLE4 (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det ≠ 0) : Vec4 ≃L[ℝ] Vec4 :=
  ContinuousLinearEquiv.equivOfInverse (matToCLM4 M) (matToCLM4 M⁻¹)
    (fun v => by
      rw [matToCLM4_apply, matToCLM4_apply, ← matAct4_mul,
          Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), matAct4_one])
    (fun v => by
      rw [matToCLM4_apply, matToCLM4_apply, ← matAct4_mul,
          Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), matAct4_one])

private lemma fderiv_eq_matToCLM4_jacobianMat4 {Ξ : Vec4 → Vec4} {z : Vec4}
    (hd : DifferentiableAt ℝ Ξ z) :
    fderiv ℝ Ξ z = matToCLM4 (jacobianMat4 Ξ z) := by
  ext v μ
  rw [matToCLM4_apply]
  let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
  have hc : HasFDerivAt (fun w => pr (Ξ w)) (pr.comp (fderiv ℝ Ξ z)) z :=
    pr.hasFDerivAt.comp z hd.hasFDerivAt
  have hv : v = ∑ a : Fin 4, (v a) • basisVec4 a := by
    ext a; fin_cases a <;> simp [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    matAct4_apply]
  have hcoord : ∀ a : Fin 4, (fderiv ℝ Ξ z (basisVec4 a)) μ = jacobianMat4 Ξ z μ a := by
    intro a
    change pr (fderiv ℝ Ξ z (basisVec4 a)) = fderiv ℝ (fun w => pr (Ξ w)) z (basisVec4 a)
    rw [hc.fderiv]; rfl
  simp_rw [hcoord]; ring

private lemma exists_local_smooth_inv_on_open
    {U : Set Vec4} (hOpen : IsOpen U) {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ U)
    (hΞ_det : ∀ z ∈ U, (jacobianMat4 Ξ z).det ≠ 0)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U) :
    ∃ e : OpenPartialHomeomorph Vec4 Vec4,
      e.source ⊆ U ∧
      z₀ ∈ e.source ∧
      Ξ z₀ ∈ e.target ∧
      (∀ w, e w = Ξ w) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (Ξ z₀) ∧
      HasFDerivAt e.symm (matToCLM4 (jacobianMat4 Ξ z₀)⁻¹) (Ξ z₀) := by
  have hΞ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ξ z₀ := hΞ_sm.contDiffAt (hOpen.mem_nhds hz₀)
  have hd_at : DifferentiableAt ℝ Ξ z₀ := contDiffAt_differentiableAt_top hΞ_at
  let L_eq : Vec4 ≃L[ℝ] Vec4 := matToCLE4 (jacobianMat4 Ξ z₀) (hΞ_det z₀ hz₀)
  have hd_eq : HasFDerivAt Ξ (L_eq : Vec4 →L[ℝ] Vec4) z₀ := by
    change HasFDerivAt Ξ (matToCLM4 (jacobianMat4 Ξ z₀)) z₀
    rw [← fderiv_eq_matToCLM4_jacobianMat4 hd_at]
    exact hd_at.hasFDerivAt
  let e₀ := hΞ_at.toOpenPartialHomeomorph Ξ hd_eq (by simp)
  let e := e₀.restrOpen U hOpen
  have hz₀_src : z₀ ∈ e.source :=
    ⟨hΞ_at.mem_toOpenPartialHomeomorph_source hd_eq (by simp), hz₀⟩
  have hxz₀_tgt : Ξ z₀ ∈ e.target := e.map_source hz₀_src
  have hsymm_z₀ : e.symm (Ξ z₀) = z₀ := e.left_inv hz₀_src
  have hdy : HasFDerivAt e (L_eq : Vec4 →L[ℝ] Vec4) (e.symm (Ξ z₀)) := by
    change HasFDerivAt Ξ (L_eq : Vec4 →L[ℝ] Vec4) (e.symm (Ξ z₀))
    rw [hsymm_z₀]; exact hd_eq
  have hcy : ContDiffAt ℝ (⊤ : ℕ∞) e (e.symm (Ξ z₀)) := by
    change ContDiffAt ℝ (⊤ : ℕ∞) Ξ (e.symm (Ξ z₀))
    rw [hsymm_z₀]; exact hΞ_at
  have hcs : ContDiffAt ℝ (⊤ : ℕ∞) e.symm (Ξ z₀) := e.contDiffAt_symm hxz₀_tgt hdy hcy
  have hds : DifferentiableAt ℝ e.symm (Ξ z₀) := contDiffAt_differentiableAt_top hcs
  have hev_id : (e ∘ e.symm) =ᶠ[𝓝 (Ξ z₀)] id := by
    filter_upwards [e.open_target.mem_nhds hxz₀_tgt] with y hy using e.right_inv hy
  have hcomp_id : ((L_eq : Vec4 →L[ℝ] Vec4).comp (fderiv ℝ e.symm (Ξ z₀))) =
      ContinuousLinearMap.id ℝ Vec4 :=
    (hdy.comp (Ξ z₀) hds.hasFDerivAt).unique
      ((hasFDerivAt_id (Ξ z₀)).congr_of_eventuallyEq hev_id)
  have hfd_symm : fderiv ℝ e.symm (Ξ z₀) = (L_eq.symm : Vec4 →L[ℝ] Vec4) :=
    ContinuousLinearMap.ext fun v => by
      have hv := congr_arg (fun T : Vec4 →L[ℝ] Vec4 => L_eq.symm (T v)) hcomp_id
      simpa using hv
  have hd_symm : HasFDerivAt e.symm (L_eq.symm : Vec4 →L[ℝ] Vec4) (Ξ z₀) := by
    have h0 := hds.hasFDerivAt; rwa [hfd_symm] at h0
  exact ⟨e, fun _ hw => hw.2, hz₀_src, hxz₀_tgt, fun _ => rfl, hcs, hd_symm⟩

private lemma abs_modelShellRfn4_sub_le_norm (w z : Vec4) :
    |modelShellRfn4 w - modelShellRfn4 z| ≤ ‖w - z‖ := by
  have hrw : modelShellRfn4 w - modelShellRfn4 z = ‖spatialVec3 w‖ - ‖spatialVec3 z‖ := by
    unfold modelShellRfn4 shellRadius4; ring
  have hsp : spatialVec3 w - spatialVec3 z = spatialVec3 (w - z) := by
    ext i; fin_cases i <;> rfl
  have hsp_le : ‖spatialVec3 (w - z)‖ ≤ ‖w - z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (w - z))]
    apply Real.sqrt_le_sqrt
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
      spatialVec3, mkVec3_zero, mkVec3_one, mkVec3_two]
    nlinarith only [sq_nonneg ((w - z) 0)]
  rw [hrw]
  calc |‖spatialVec3 w‖ - ‖spatialVec3 z‖|
      ≤ ‖spatialVec3 w - spatialVec3 z‖ := abs_norm_sub_norm_le _ _
    _ = ‖spatialVec3 (w - z)‖ := by rw [hsp]
    _ ≤ ‖w - z‖ := hsp_le

private lemma lift_unique_on_Icc
    {U_b : Set Vec4} (hOpen : IsOpen U_b) {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ U_b)
    (hΞ_det : ∀ z ∈ U_b, (jacobianMat4 Ξ z).det ≠ 0)
    {T : ℝ} (_hT : 0 ≤ T) {γ₂ γ₂' : ℝ → Vec4}
    (hcont : ContinuousOn γ₂ (Icc 0 T)) (hcont' : ContinuousOn γ₂' (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, γ₂ t ∈ U_b) (_hmem' : ∀ t ∈ Icc 0 T, γ₂' t ∈ U_b)
    (h0 : γ₂ 0 = γ₂' 0)
    (heq_Ξ : ∀ t ∈ Icc 0 T, Ξ (γ₂ t) = Ξ (γ₂' t)) :
    ∀ t ∈ Icc 0 T, γ₂ t = γ₂' t := by
  intro t ht
  by_contra hne_t
  let D : Set ℝ := {s ∈ Icc 0 T | γ₂ s ≠ γ₂' s}
  have hD_ne : D.Nonempty := ⟨t, ht, hne_t⟩
  have hD_bdd : BddBelow D := ⟨0, fun s hs => hs.1.1⟩
  let t₀ : ℝ := sInf D
  have ht₀_ge : 0 ≤ t₀ := le_csInf hD_ne fun s hs => hs.1.1
  have ht₀_le : t₀ ≤ T := le_trans (csInf_le hD_bdd ⟨ht, hne_t⟩) ht.2
  have ht₀_Icc : t₀ ∈ Icc 0 T := ⟨ht₀_ge, ht₀_le⟩
  have hlt_eq : ∀ s ∈ Icc 0 T, s < t₀ → γ₂ s = γ₂' s := by
    intro s hs hslt
    by_contra hsne
    exact not_lt_of_ge (csInf_le hD_bdd ⟨hs, hsne⟩) hslt
  have heq_t₀ : γ₂ t₀ = γ₂' t₀ := by
    by_cases ht₀_zero : t₀ = 0
    · rw [ht₀_zero]; exact h0
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm ht₀_zero)
      let seq : ℕ → ℝ := fun n => t₀ * (1 - ((n : ℝ) + 2)⁻¹)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Icc 0 T ∧ seq n < t₀ := by
        intro n
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have hinv_lt1 : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
        refine ⟨⟨mul_nonneg ht₀_pos.le (by linarith only [hinv_lt1]),
          le_trans (mul_le_of_le_one_right ht₀_pos.le (by linarith only [hinv_pos])) ht₀_le⟩,
          mul_lt_of_lt_one_right ht₀_pos (by linarith only [hinv_pos])⟩
      have hseq_lim : Tendsto seq atTop (𝓝 t₀) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        dsimp only [seq]
        simpa using (tendsto_const_nhds (x := t₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      have hseq_nhdsW : Tendsto seq atTop (𝓝[Icc 0 T] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
          (Filter.Eventually.of_forall fun n => (hseq_mem n).1)
      have hlim2 : Tendsto (γ₂ ∘ seq) atTop (𝓝 (γ₂ t₀)) :=
        (hcont t₀ ht₀_Icc).tendsto.comp hseq_nhdsW
      have hlim2' : Tendsto (γ₂' ∘ seq) atTop (𝓝 (γ₂' t₀)) :=
        (hcont' t₀ ht₀_Icc).tendsto.comp hseq_nhdsW
      have hfun : γ₂ ∘ seq = γ₂' ∘ seq :=
        funext fun n => hlt_eq (seq n) (hseq_mem n).1 (hseq_mem n).2
      rw [hfun] at hlim2
      exact tendsto_nhds_unique hlim2 hlim2'
  rcases exists_local_smooth_inv_on_open hOpen hΞ_sm hΞ_det (hmem t₀ ht₀_Icc) with
    ⟨e, _, hz_src, _, he_eq, _, _⟩
  have hz'_src : γ₂' t₀ ∈ e.source := by rwa [← heq_t₀]
  have hev_src : {s : ℝ | γ₂ s ∈ e.source ∧ γ₂' s ∈ e.source} ∈ 𝓝[Icc 0 T] t₀ :=
    ((hcont t₀ ht₀_Icc).eventually (e.open_source.mem_nhds hz_src)).and
      ((hcont' t₀ ht₀_Icc).eventually (e.open_source.mem_nhds hz'_src))
  rcases Metric.mem_nhdsWithin_iff.mp hev_src with ⟨δ, hδ_pos, hδ⟩
  rcases exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right t₀ hδ_pos) with ⟨s, hsD, hs_lt⟩
  by_cases hst₀ : s < t₀
  · exact hsD.2 (hlt_eq s hsD.1 hst₀)
  · have ht₀_le_s : t₀ ≤ s := not_lt.mp hst₀
    have hdist : s ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_le_s)]
      linarith only [hs_lt]
    rcases hδ ⟨hdist, hsD.1⟩ with ⟨hs2, hs2'⟩
    have heq_s : γ₂ s = γ₂' s := by
      calc γ₂ s = e.symm (e (γ₂ s)) := (e.left_inv hs2).symm
        _ = e.symm (Ξ (γ₂ s)) := by rw [he_eq]
        _ = e.symm (Ξ (γ₂' s)) := by rw [heq_Ξ s hsD.1]
        _ = e.symm (e (γ₂' s)) := by rw [he_eq]
        _ = γ₂' s := e.left_inv hs2'
    exact hsD.2 heq_s

lemma injOn_modelShellCollar_of_uniform_transition_bound
    {H : Set Vec4} {Ξ_shell : Vec4 → Vec4} {r₂ r_b C_L : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_half : r₂ ≤ 1 / 2)
    (hrb_pos : 0 < r_b) (hrb_le : r_b ≤ r₂ / 2)
    (hCL_ge1 : 1 ≤ C_L)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₂))
    (hΞ_det : ∀ z ∈ modelShellCollar4 r₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hpre_H2 : {z ∈ modelShellCollar4 r₂ | Ξ_shell z ∈ H} = modelShellHorizon4 r₂)
    (hbij_H2 : BijOn Ξ_shell (modelShellHorizon4 r₂) H)
    (hbd : ∀ w₁ ∈ modelShellCollar4 r_b, ∀ w₂ ∈ modelShellCollar4 r_b,
      Ξ_shell w₁ = Ξ_shell w₂ →
        matEntrySum4 ((jacobianMat4 Ξ_shell w₂)⁻¹ * jacobianMat4 Ξ_shell w₁) ≤ C_L) :
    let r₃ := min (r_b / (4 * C_L)) (r_b / 2)
    0 < r₃ ∧ r₃ ≤ r₂ / 2 ∧ InjOn Ξ_shell (modelShellCollar4 r₃) := by
  intro r₃
  have hCL_pos : 0 < C_L := lt_of_lt_of_le zero_lt_one hCL_ge1
  have hr₃_pos : 0 < r₃ := lt_min (div_pos hrb_pos (by positivity)) (half_pos hrb_pos)
  have hr₃_le_rb2 : r₃ ≤ r_b / 2 := min_le_right _ _
  have hr₃_lt_rb : r₃ < r_b := lt_of_le_of_lt hr₃_le_rb2 (half_lt_self hrb_pos)
  have hr₃_le_CL : C_L * r₃ ≤ r_b / 4 := by
    have h1 : r₃ ≤ r_b / (4 * C_L) := min_le_left _ _
    have h2 : C_L * r₃ ≤ C_L * (r_b / (4 * C_L)) := mul_le_mul_of_nonneg_left h1 hCL_pos.le
    have h3 : C_L * (r_b / (4 * C_L)) = r_b / 4 := by field_simp [hCL_pos.ne']
    rwa [h3] at h2
  have hrb_le_r2 : r_b ≤ r₂ := le_trans hrb_le (half_le_self hr₂_pos.le)
  have hrb_half : r_b ≤ 1 / 2 := le_trans hrb_le_r2 hr₂_half
  have hr₃_le_r2_2 : r₃ ≤ r₂ / 2 := le_trans hr₃_lt_rb.le hrb_le
  let U_b := modelShellCollar4 r_b
  let U₂ := modelShellCollar4 r₂
  have hOpenUb : IsOpen U_b := isOpen_modelShellCollar4 r_b
  have hUb_sub : U_b ⊆ U₂ := modelShellCollar4_mono hrb_le_r2
  have hΞ_sm_b : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell U_b := hΞ_sm.mono hUb_sub
  have hΞ_det_b : ∀ z ∈ U_b, (jacobianMat4 Ξ_shell z).det ≠ 0 :=
    fun z hz => hΞ_det z (hUb_sub hz)
  refine ⟨hr₃_pos, hr₃_le_r2_2, ?_⟩
  intro z₁ hz₁ z₂ hz₂ hΞ12
  let r₁ : ℝ := modelShellRfn4 z₁
  have hr₁_lt : |r₁| < r₃ := hz₁
  have hsp1_bounds := modelShellCollar4_radius_bounds hrb_half (lt_trans hz₁ hr₃_lt_rb)
  have hR1_pos : 0 < shellRadius4 z₁ := lt_trans (by norm_num) hsp1_bounds.1
  let e_r : Vec4 := mkShell4 0 ((shellRadius4 z₁)⁻¹ • spatialVec3 z₁)
  have her_norm : ‖e_r‖ = 1 := by
    have hsq : ‖e_r‖ ^ 2 = 1 ^ 2 := by
      have hsp_n : ‖(shellRadius4 z₁)⁻¹ • spatialVec3 z₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR1_pos.le)]
        exact inv_mul_cancel₀ hR1_pos.ne'
      have hsp_sq : ‖(shellRadius4 z₁)⁻¹ • spatialVec3 z₁‖ ^ 2 = 1 := by rw [hsp_n]; norm_num
      rw [PiLp.norm_sq_eq_of_L2] at hsp_sq ⊢
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        e_r, mkShell4_zero, mkShell4_one, mkShell4_two, mkShell4_three] at hsp_sq ⊢
      linarith only [hsp_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  let γ₁ : ℝ → Vec4 := fun t => z₁ - (t * r₁) • e_r
  have hγ₁_0 : γ₁ 0 = z₁ := by dsimp only [γ₁]; simp
  have hγ₁_deriv : ∀ t : ℝ, HasDerivAt γ₁ ((-r₁) • e_r) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s * r₁) r₁ t := by
      simpa using (hasDerivAt_id t).mul_const r₁
    have h2 : HasDerivAt (fun s : ℝ => z₁ - (s * r₁) • e_r) (0 - r₁ • e_r) t :=
      (hasDerivAt_const t z₁).sub (h1.smul_const e_r)
    simpa [neg_smul] using h2
  have hγ₁_cont : Continuous γ₁ :=
    continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)
  have hγ₁_rfn : ∀ t ∈ Icc (0 : ℝ) 1, modelShellRfn4 (γ₁ t) = (1 - t) * r₁ := by
    rintro t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hR1_eq : shellRadius4 z₁ = 2 + r₁ := by dsimp only [r₁, modelShellRfn4]; ring
    have hsp_eq : spatialVec3 (γ₁ t) =
        ((2 + (1 - t) * r₁) * (shellRadius4 z₁)⁻¹) • spatialVec3 z₁ := by
      ext i; fin_cases i <;>
        simp [γ₁, e_r, spatialVec3, mkShell4] <;>
        (field_simp [hR1_pos.ne']; rw [hR1_eq]; ring)
    have h2r_pos : 0 < 2 + (1 - t) * r₁ := by
      have habs : |(1 - t) * r₁| < 1 / 2 := by
        rw [abs_mul, abs_of_nonneg h1t]
        have h1 : (1 - t) * |r₁| ≤ 1 * |r₁| := mul_le_mul_of_nonneg_right (by linarith only [ht0]) (abs_nonneg _)
        linarith only [h1, hr₁_lt, hr₃_lt_rb, hrb_half]
      linarith only [(abs_lt.mp habs).1]
    have hcoef_pos : 0 ≤ (2 + (1 - t) * r₁) * (shellRadius4 z₁)⁻¹ :=
      mul_nonneg h2r_pos.le (inv_nonneg.mpr hR1_pos.le)
    unfold modelShellRfn4 shellRadius4
    rw [hsp_eq, norm_smul, Real.norm_of_nonneg hcoef_pos]
    change (2 + (1 - t) * r₁) * (shellRadius4 z₁)⁻¹ * shellRadius4 z₁ - 2 = (1 - t) * r₁
    rw [inv_mul_cancel_right₀ hR1_pos.ne']; ring
  have hγ₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t ∈ U_b := by
    rintro t ⟨ht0, ht1⟩
    change |modelShellRfn4 (γ₁ t)| < r_b
    rw [hγ₁_rfn t ⟨ht0, ht1⟩, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1)]
    have h1 : (1 - t) * |r₁| ≤ 1 * |r₁| :=
      mul_le_mul_of_nonneg_right (by linarith only [ht0]) (abs_nonneg _)
    linarith only [h1, hr₁_lt, hr₃_lt_rb]
  have hlip_lift : ∀ {T : ℝ} (_hT0 : 0 ≤ T) (hT1 : T ≤ 1) {γ₂ : ℝ → Vec4},
      ContinuousOn γ₂ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, γ₂ t ∈ U_b ∧ Ξ_shell (γ₂ t) = Ξ_shell (γ₁ t)) →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖γ₂ t - γ₂ s‖ ≤ (r_b / 4) * |t - s| := by
    intro T hT0 hT1 γ₂ hγ₂_cont hγ₂_spec
    have hderiv_bd : ∀ t₀ ∈ Icc 0 T,
        ∃ v₀ : Vec4, HasDerivWithinAt γ₂ v₀ (Icc 0 T) t₀ ∧ ‖v₀‖ ≤ r_b / 4 := by
      intro t₀ ht₀
      have ht₀_01 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1, le_trans ht₀.2 hT1⟩
      rcases exists_local_smooth_inv_on_open hOpenUb hΞ_sm_b hΞ_det_b (hγ₂_spec t₀ ht₀).1 with
        ⟨e, _, hz_src, _, he_eq, _, hd_symm⟩
      let η : ℝ → Vec4 := fun t => e.symm (Ξ_shell (γ₁ t))
      have hd_Ξ1 : HasFDerivAt Ξ_shell (matToCLM4 (jacobianMat4 Ξ_shell (γ₁ t₀))) (γ₁ t₀) := by
        have hda : DifferentiableAt ℝ Ξ_shell (γ₁ t₀) :=
          contDiffAt_differentiableAt_top (hΞ_sm_b.contDiffAt (hOpenUb.mem_nhds (hγ₁_mem t₀ ht₀_01)))
        rw [← fderiv_eq_matToCLM4_jacobianMat4 hda]
        exact hda.hasFDerivAt
      have hd_comp1 : HasDerivAt (fun t => Ξ_shell (γ₁ t))
          (matToCLM4 (jacobianMat4 Ξ_shell (γ₁ t₀)) ((-r₁) • e_r)) t₀ :=
        hd_Ξ1.comp_hasDerivAt t₀ (hγ₁_deriv t₀)
      have hd_symm' : HasFDerivAt e.symm
          (matToCLM4 (jacobianMat4 Ξ_shell (γ₂ t₀))⁻¹) (Ξ_shell (γ₁ t₀)) := by
        rwa [← (hγ₂_spec t₀ ht₀).2]
      have hd_η : HasDerivAt η
          (matToCLM4 (jacobianMat4 Ξ_shell (γ₂ t₀))⁻¹
            (matToCLM4 (jacobianMat4 Ξ_shell (γ₁ t₀)) ((-r₁) • e_r))) t₀ :=
        hd_symm'.comp_hasDerivAt t₀ hd_comp1
      have hev_eq : γ₂ =ᶠ[𝓝[Icc 0 T] t₀] η := by
        filter_upwards [(hγ₂_cont t₀ ht₀).eventually (e.open_source.mem_nhds hz_src),
          self_mem_nhdsWithin] with t ht_src ht_Icc
        dsimp only [η]
        rw [← (hγ₂_spec t ht_Icc).2, ← he_eq (γ₂ t), e.left_inv ht_src]
      have hη_t₀ : γ₂ t₀ = η t₀ := by
        dsimp only [η]
        rw [← (hγ₂_spec t₀ ht₀).2, ← he_eq (γ₂ t₀), e.left_inv hz_src]
      let L₀_mat := (jacobianMat4 Ξ_shell (γ₂ t₀))⁻¹ * jacobianMat4 Ξ_shell (γ₁ t₀)
      have hv_eq : matToCLM4 (jacobianMat4 Ξ_shell (γ₂ t₀))⁻¹
          (matToCLM4 (jacobianMat4 Ξ_shell (γ₁ t₀)) ((-r₁) • e_r)) =
          matAct4 L₀_mat ((-r₁) • e_r) := by
        rw [matToCLM4_apply, matToCLM4_apply, ← matAct4_mul]
      refine ⟨matAct4 L₀_mat ((-r₁) • e_r), ?_, ?_⟩
      · rw [← hv_eq]
        exact (hd_η.hasDerivWithinAt).congr_of_eventuallyEq hev_eq hη_t₀
      · have hL_bd : matEntrySum4 L₀_mat ≤ C_L :=
          hbd (γ₁ t₀) (hγ₁_mem t₀ ht₀_01) (γ₂ t₀) (hγ₂_spec t₀ ht₀).1 (hγ₂_spec t₀ ht₀).2.symm
        have hnr : ‖(-r₁) • e_r‖ ≤ r₃ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, her_norm, mul_one]; exact hr₁_lt.le
        calc ‖matAct4 L₀_mat ((-r₁) • e_r)‖
            ≤ matEntrySum4 L₀_mat * ‖(-r₁) • e_r‖ := norm_matAct4_le_matEntrySum4 _ _
          _ ≤ C_L * r₃ := mul_le_mul hL_bd hnr (norm_nonneg _) hCL_pos.le
          _ ≤ r_b / 4 := hr₃_le_CL
    choose f' hf'_deriv hf'_bd using hderiv_bd
    intro s hs t ht
    have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ₂) (f' := fun u => if hu : u ∈ Icc 0 T then f' u hu else 0) (C := r_b / 4)
      (fun u hu => by simp only [hu, ↓reduceDIte]; exact hf'_deriv u hu)
      (fun u hu => by simp only [hu, ↓reduceDIte]; exact hf'_bd u hu)
      hs ht
    rwa [Real.norm_eq_abs] at hmvt
  let S : Set ℝ :=
    {T ∈ Icc (0 : ℝ) 1 | ∃ γ₂ : ℝ → Vec4,
      ContinuousOn γ₂ (Icc 0 T) ∧ γ₂ 0 = z₂ ∧
      ∀ t ∈ Icc 0 T, γ₂ t ∈ U_b ∧ Ξ_shell (γ₂ t) = Ξ_shell (γ₁ t)}
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => z₂, continuousOn_const, rfl, ?_⟩
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨lt_trans hz₂ hr₃_lt_rb, by rw [hγ₁_0, hΞ12]⟩
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun T hT => hT.1.2⟩
  let T_star : ℝ := sSup S
  have hTs_ge0 : 0 ≤ T_star := le_csSup hS_bdd h0_S
  have hTs_le1 : T_star ≤ 1 := csSup_le hS_ne fun T hT => hT.1.2
  have hTs_mem_S : T_star ∈ S := by
    by_cases hTs0 : T_star = 0
    · rwa [hTs0]
    · have hTs_pos : 0 < T_star := lt_of_le_of_ne hTs_ge0 (Ne.symm hTs0)
      have hex_lt : ∀ t < T_star, ∃ T ∈ S, t < T :=
        fun t ht => exists_lt_of_lt_csSup hS_ne ht
      choose T_of hT_of_S hlt_T_of using hex_lt
      have hγ_ex : ∀ T : ℝ, T ∈ S → ∃ γ₂ : ℝ → Vec4,
          ContinuousOn γ₂ (Icc 0 T) ∧ γ₂ 0 = z₂ ∧
          ∀ t ∈ Icc 0 T, γ₂ t ∈ U_b ∧ Ξ_shell (γ₂ t) = Ξ_shell (γ₁ t) :=
        fun _ hT => hT.2
      choose γ_of hγ_of_cont hγ_of_0 hγ_of_spec using hγ_ex
      let γ_open : ℝ → Vec4 := fun t =>
        if ht : t < T_star then γ_of (T_of t ht) (hT_of_S t ht) t else 0
      have hγ_open_agrees : ∀ {T : ℝ} (hTS : T ∈ S),
          ∀ t ∈ Icc 0 T, t < T_star → γ_open t = γ_of T hTS t := by
        intro T hTS t htI ht_lt
        dsimp only [γ_open]; simp only [ht_lt, ↓reduceDIte]
        let T₁ := T_of t ht_lt
        have hT₁S : T₁ ∈ S := hT_of_S t ht_lt
        let Tm := min T₁ T
        have hTm0 : 0 ≤ Tm := le_min hT₁S.1.1 hTS.1.1
        have hsub1 : Icc 0 Tm ⊆ Icc 0 T₁ := Icc_subset_Icc_right (min_le_left _ _)
        have hsub2 : Icc 0 Tm ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_right _ _)
        have ht_Tm : t ∈ Icc 0 Tm := ⟨htI.1, le_min (hlt_T_of t ht_lt).le htI.2⟩
        exact lift_unique_on_Icc hOpenUb hΞ_sm_b hΞ_det_b hTm0
          ((hγ_of_cont T₁ hT₁S).mono hsub1) ((hγ_of_cont T hTS).mono hsub2)
          (fun u hu => (hγ_of_spec T₁ hT₁S u (hsub1 hu)).1)
          (fun u hu => (hγ_of_spec T hTS u (hsub2 hu)).1)
          (by rw [hγ_of_0 T₁ hT₁S, hγ_of_0 T hTS])
          (fun u hu => by
            rw [(hγ_of_spec T₁ hT₁S u (hsub1 hu)).2, (hγ_of_spec T hTS u (hsub2 hu)).2])
          t ht_Tm
      have hγ_open_0 : γ_open 0 = z₂ := by
        dsimp only [γ_open]; simp only [hTs_pos, ↓reduceDIte]
        exact hγ_of_0 (T_of 0 hTs_pos) (hT_of_S 0 hTs_pos)
      have hγ_open_lip : ∀ s ∈ Ico 0 T_star, ∀ t ∈ Ico 0 T_star,
          ‖γ_open t - γ_open s‖ ≤ (r_b / 4) * |t - s| := by
        rintro s ⟨hs0, hs_lt⟩ t ⟨ht0, ht_lt⟩
        let m := max s t
        have hm_lt : m < T_star := max_lt hs_lt ht_lt
        let T := T_of m hm_lt
        have hTS : T ∈ S := hT_of_S m hm_lt
        have hsT : s ∈ Icc 0 T := ⟨hs0, le_trans (le_max_left s t) (hlt_T_of m hm_lt).le⟩
        have htT : t ∈ Icc 0 T := ⟨ht0, le_trans (le_max_right s t) (hlt_T_of m hm_lt).le⟩
        rw [hγ_open_agrees hTS t htT ht_lt, hγ_open_agrees hTS s hsT hs_lt]
        exact hlip_lift hTS.1.1 hTS.1.2 (hγ_of_cont T hTS) (hγ_of_spec T hTS) s hsT t htT
      have hγ_open_spec : ∀ t ∈ Ico 0 T_star,
          γ_open t ∈ U_b ∧ Ξ_shell (γ_open t) = Ξ_shell (γ₁ t) ∧
          |modelShellRfn4 (γ_open t)| ≤ (3 / 4) * r_b := by
        rintro t ⟨ht0, ht_lt⟩
        let T := T_of t ht_lt
        have hTS : T ∈ S := hT_of_S t ht_lt
        have htT : t ∈ Icc 0 T := ⟨ht0, (hlt_T_of t ht_lt).le⟩
        have hsp : γ_open t ∈ U_b ∧ Ξ_shell (γ_open t) = Ξ_shell (γ₁ t) := by
          dsimp only [γ_open]; simp only [ht_lt, ↓reduceDIte]; exact hγ_of_spec T hTS t htT
        have hlip0 := hγ_open_lip 0 ⟨le_rfl, hTs_pos⟩ t ⟨ht0, ht_lt⟩
        rw [hγ_open_0, sub_zero, abs_of_nonneg ht0] at hlip0
        have hr_diff := abs_modelShellRfn4_sub_le_norm (γ_open t) z₂
        have hr2_lt : |modelShellRfn4 z₂| < r₃ := hz₂
        have htri : |modelShellRfn4 (γ_open t)| ≤
            |modelShellRfn4 z₂| + |modelShellRfn4 (γ_open t) - modelShellRfn4 z₂| := by
          have h1 := abs_add_le (modelShellRfn4 z₂) (modelShellRfn4 (γ_open t) - modelShellRfn4 z₂)
          simpa using h1
        have hrb_bd : |modelShellRfn4 (γ_open t)| ≤ (3 / 4) * r_b := by
          have ht1 : t ≤ 1 := le_trans ht_lt.le hTs_le1
          nlinarith only [htri, hr2_lt, hr₃_le_rb2, hr_diff, hlip0, ht1, hrb_pos]
        exact ⟨hsp.1, hsp.2, hrb_bd⟩
      let t_seq : ℕ → ℝ := fun n => T_star * (1 - ((n : ℝ) + 2)⁻¹)
      have htseq_mem : ∀ n : ℕ, t_seq n ∈ Ico 0 T_star := by
        intro n
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
        have hinv_lt1 : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨mul_nonneg hTs_pos.le (by linarith only [hinv_lt1]),
          mul_lt_of_lt_one_right hTs_pos (by linarith only [hinv_pos])⟩
      have htseq_lim : Tendsto t_seq atTop (𝓝 T_star) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        dsimp only [t_seq]
        simpa using (tendsto_const_nhds (x := T_star)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      have hcauchy : CauchySeq (fun n => γ_open (t_seq n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hε' : 0 < ε / (r_b / 4) := div_pos hε (by positivity)
        rcases Metric.cauchySeq_iff.mp htseq_lim.cauchySeq (ε / (r_b / 4)) hε' with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := hγ_open_lip (t_seq n) (htseq_mem n) (t_seq m) (htseq_mem m)
        have h2 := hN m hm n hn
        rw [Real.dist_eq] at h2
        have h3 : (r_b / 4) * |t_seq m - t_seq n| < (r_b / 4) * (ε / (r_b / 4)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h3
        exact lt_of_le_of_lt h1 h3
      rcases cauchySeq_tendsto_of_complete hcauchy with ⟨w_star, hw_lim⟩
      let γ_ext : ℝ → Vec4 := fun t => if t < T_star then γ_open t else w_star
      have hdist_w : ∀ t ∈ Ico 0 T_star, ‖w_star - γ_open t‖ ≤ (r_b / 4) * (T_star - t) := by
        intro t ht
        have hlim_n : Tendsto (fun n => ‖γ_open (t_seq n) - γ_open t‖)
            atTop (𝓝 ‖w_star - γ_open t‖) :=
          ((continuous_id.sub continuous_const).norm.tendsto _).comp hw_lim
        have hlim_r : Tendsto (fun n => (r_b / 4) * |t_seq n - t|)
            atTop (𝓝 ((r_b / 4) * |T_star - t|)) :=
          tendsto_const_nhds.mul ((htseq_lim.sub tendsto_const_nhds).abs)
        have hle := le_of_tendsto_of_tendsto hlim_n hlim_r
          (Filter.Eventually.of_forall fun n => hγ_open_lip t ht (t_seq n) (htseq_mem n))
        rwa [abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hle
      have hγ_ext_lip : ∀ s ∈ Icc 0 T_star, ∀ t ∈ Icc 0 T_star,
          ‖γ_ext t - γ_ext s‖ ≤ (r_b / 4) * |t - s| := by
        rintro s ⟨hs0, hs_le⟩ t ⟨ht0, ht_le⟩
        dsimp only [γ_ext]
        by_cases ht_lt : t < T_star
        · rw [ite_of_pos ht_lt]
          by_cases hs_lt : s < T_star
          · rw [ite_of_pos hs_lt]; exact hγ_open_lip s ⟨hs0, hs_lt⟩ t ⟨ht0, ht_lt⟩
          · rw [ite_of_neg hs_lt]
            have hs_eq : s = T_star := le_antisymm hs_le (not_lt.mp hs_lt)
            rw [hs_eq, norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_lt.le)]
            exact hdist_w t ⟨ht0, ht_lt⟩
        · rw [ite_of_neg ht_lt]
          have ht_eq : t = T_star := le_antisymm ht_le (not_lt.mp ht_lt)
          by_cases hs_lt : s < T_star
          · rw [ite_of_pos hs_lt, ht_eq, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
            exact hdist_w s ⟨hs0, hs_lt⟩
          · rw [ite_of_neg hs_lt, sub_self, norm_zero]
            have hs_eq : s = T_star := le_antisymm hs_le (not_lt.mp hs_lt)
            rw [ht_eq, hs_eq, sub_self, abs_zero, mul_zero]
      have hγ_ext_cont : ContinuousOn γ_ext (Icc 0 T_star) := by
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        refine ⟨ε / (r_b / 4 + 1), div_pos hε (by positivity), fun t ht hdist => ?_⟩
        rw [dist_eq_norm]
        rw [Real.dist_eq] at hdist
        have h1 := hγ_ext_lip s hs t ht
        have h2 : (r_b / 4) * |t - s| ≤ (r_b / 4 + 1) * |t - s| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h3 : (r_b / 4 + 1) * |t - s| < (r_b / 4 + 1) * (ε / (r_b / 4 + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at h3
        exact lt_of_le_of_lt (le_trans h1 h2) h3
      have hw_Ub : w_star ∈ U_b := by
        have hrf_cont : Continuous (fun z : Vec4 => |modelShellRfn4 z|) :=
          ((continuous_norm.comp contDiff_spatialVec3.continuous).sub continuous_const).abs
        have hle : |modelShellRfn4 w_star| ≤ (3 / 4) * r_b :=
          le_of_tendsto ((hrf_cont.tendsto w_star).comp hw_lim)
            (Filter.Eventually.of_forall fun n => (hγ_open_spec (t_seq n) (htseq_mem n)).2.2)
        change |modelShellRfn4 w_star| < r_b
        linarith only [hle, hrb_pos]
      have hw_Ξ : Ξ_shell w_star = Ξ_shell (γ₁ T_star) := by
        have h1 : Tendsto (fun n => Ξ_shell (γ_open (t_seq n))) atTop (𝓝 (Ξ_shell w_star)) :=
          (hΞ_sm_b.continuousOn.continuousAt (hOpenUb.mem_nhds hw_Ub)).tendsto.comp hw_lim
        have h2 : Tendsto (fun n => Ξ_shell (γ₁ (t_seq n))) atTop (𝓝 (Ξ_shell (γ₁ T_star))) :=
          ((hΞ_sm_b.continuousOn.continuousAt
            (hOpenUb.mem_nhds (hγ₁_mem T_star ⟨hTs_ge0, hTs_le1⟩))).tendsto.comp
            (hγ₁_cont.tendsto T_star)).comp htseq_lim
        have heq_fn : (fun n => Ξ_shell (γ_open (t_seq n))) = fun n => Ξ_shell (γ₁ (t_seq n)) :=
          funext fun n => (hγ_open_spec (t_seq n) (htseq_mem n)).2.1
        rw [heq_fn] at h1
        exact tendsto_nhds_unique h1 h2
      refine ⟨⟨hTs_ge0, hTs_le1⟩, γ_ext, hγ_ext_cont, ?_, ?_⟩
      · dsimp only [γ_ext]; rw [ite_of_pos hTs_pos]; exact hγ_open_0
      · rintro t ⟨ht0, ht_le⟩
        dsimp only [γ_ext]
        by_cases ht_lt : t < T_star
        · rw [ite_of_pos ht_lt]
          exact ⟨(hγ_open_spec t ⟨ht0, ht_lt⟩).1, (hγ_open_spec t ⟨ht0, ht_lt⟩).2.1⟩
        · rw [ite_of_neg ht_lt]
          have ht_eq : t = T_star := le_antisymm ht_le (not_lt.mp ht_lt)
          rw [ht_eq]; exact ⟨hw_Ub, hw_Ξ⟩
  have hTs_eq1 : T_star = 1 := by
    by_contra hne1
    have hTs_lt1 : T_star < 1 := lt_of_le_of_ne hTs_le1 hne1
    rcases hTs_mem_S.2 with ⟨γ_star, hγs_cont, hγs_0, hγs_spec⟩
    have hTs_Icc : T_star ∈ Icc 0 T_star := ⟨hTs_ge0, le_rfl⟩
    rcases exists_local_smooth_inv_on_open hOpenUb hΞ_sm_b hΞ_det_b
        (hγs_spec T_star hTs_Icc).1 with
      ⟨e, he_sub, hws_src, _, he_eq, hcd_symm, _⟩
    have hγ1_tgt : Ξ_shell (γ₁ T_star) ∈ e.target := by
      rw [← (hγs_spec T_star hTs_Icc).2, ← he_eq]; exact e.map_source hws_src
    have hΞγ1_contAt : ContinuousAt (fun t => Ξ_shell (γ₁ t)) T_star :=
      (hΞ_sm_b.continuousOn.continuousAt
        (hOpenUb.mem_nhds (hγ₁_mem T_star ⟨hTs_ge0, hTs_le1⟩))).comp
        (hγ₁_cont.continuousAt)
    have hev_tgt : ∀ᶠ t in 𝓝 T_star, Ξ_shell (γ₁ t) ∈ e.target :=
      hΞγ1_contAt.eventually (e.open_target.mem_nhds hγ1_tgt)
    rcases Metric.eventually_nhds_iff.mp hev_tgt with ⟨δ, hδ_pos, hδ⟩
    let T' : ℝ := min 1 (T_star + δ / 2)
    have hTs_lt_T' : T_star < T' := lt_min hTs_lt1 (by linarith only [hδ_pos])
    have hT'_le1 : T' ≤ 1 := min_le_left _ _
    let γ_new : ℝ → Vec4 := fun t =>
      if t ≤ T_star then γ_star t else e.symm (Ξ_shell (γ₁ t))
    have htail_tgt : ∀ t ∈ Icc T_star T', Ξ_shell (γ₁ t) ∈ e.target := by
      rintro t ⟨ht_ge, ht_le⟩
      apply hδ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
      have hle : t ≤ T_star + δ / 2 := le_trans ht_le (min_le_right _ _)
      linarith only [hle, hδ_pos]
    have hmatch_Ts : γ_star T_star = e.symm (Ξ_shell (γ₁ T_star)) := by
      rw [← (hγs_spec T_star hTs_Icc).2, ← he_eq]; exact (e.left_inv hws_src).symm
    have hγ_new_cont : ContinuousOn γ_new (Icc 0 T') := by
      have hcov : Icc 0 T' = Icc 0 T_star ∪ Icc T_star T' :=
        (Icc_union_Icc_eq_Icc hTs_ge0 hTs_lt_T'.le).symm
      rw [hcov]
      have hc1 : ContinuousOn γ_new (Icc 0 T_star) :=
        hγs_cont.congr fun t ht => ite_of_pos ht.2
      have hc2_base : ContinuousOn (fun t => e.symm (Ξ_shell (γ₁ t))) (Icc T_star T') :=
        e.continuousOn_symm.comp
          (hΞ_sm_b.continuousOn.comp hγ₁_cont.continuousOn
            (fun t ht => hγ₁_mem t ⟨le_trans hTs_ge0 ht.1, le_trans ht.2 hT'_le1⟩))
          htail_tgt
      have hc2 : ContinuousOn γ_new (Icc T_star T') := by
        refine hc2_base.congr fun t ht => ?_
        dsimp only [γ_new]
        by_cases hle : t ≤ T_star
        · rw [ite_of_pos hle]
          have heq : t = T_star := le_antisymm hle ht.1
          rw [heq]; exact hmatch_Ts
        · exact ite_of_neg hle
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hT'_S : T' ∈ S := by
      refine ⟨⟨le_trans hTs_ge0 hTs_lt_T'.le, hT'_le1⟩, γ_new, hγ_new_cont, ?_, ?_⟩
      · dsimp only [γ_new]; rw [ite_of_pos hTs_ge0]; exact hγs_0
      · rintro t ⟨ht0, ht_le⟩
        dsimp only [γ_new]
        by_cases hle : t ≤ T_star
        · rw [ite_of_pos hle]; exact hγs_spec t ⟨ht0, hle⟩
        · rw [ite_of_neg hle]
          have ht_tail : t ∈ Icc T_star T' := ⟨(not_le.mp hle).le, ht_le⟩
          have htgt := htail_tgt t ht_tail
          exact ⟨he_sub (e.map_target htgt), by rw [← he_eq, e.right_inv htgt]⟩
    exact not_lt_of_ge (le_csSup hS_bdd hT'_S) hTs_lt_T'
  rw [hTs_eq1] at hTs_mem_S
  rcases hTs_mem_S.2 with ⟨γ₂, hγ₂_cont, hγ₂_0, hγ₂_spec⟩
  have h1_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγ₁_1_H2 : γ₁ 1 ∈ modelShellHorizon4 r₂ :=
    ⟨hUb_sub (hγ₁_mem 1 h1_Icc), by rw [hγ₁_rfn 1 h1_Icc, sub_self, zero_mul]⟩
  have hγ₂_1_H2 : γ₂ 1 ∈ modelShellHorizon4 r₂ := by
    rw [← hpre_H2]
    refine ⟨hUb_sub (hγ₂_spec 1 h1_Icc).1, ?_⟩
    rw [(hγ₂_spec 1 h1_Icc).2]
    exact hbij_H2.mapsTo hγ₁_1_H2
  have hγ_1_eq : γ₂ 1 = γ₁ 1 :=
    hbij_H2.injOn hγ₂_1_H2 hγ₁_1_H2 (hγ₂_spec 1 h1_Icc).2
  let rev : ℝ → ℝ := fun t => 1 - t
  have hrev_maps : MapsTo rev (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hrev_cont : Continuous rev := continuous_const.sub continuous_id
  have hback := lift_unique_on_Icc hOpenUb hΞ_sm_b hΞ_det_b zero_le_one
    (hγ₂_cont.comp hrev_cont.continuousOn hrev_maps)
    (hγ₁_cont.continuousOn.comp hrev_cont.continuousOn hrev_maps)
    (fun t ht => (hγ₂_spec (1 - t) (hrev_maps ht)).1)
    (fun t ht => hγ₁_mem (1 - t) (hrev_maps ht))
    (by change γ₂ (1 - 0) = γ₁ (1 - 0); simpa using hγ_1_eq)
    (fun t ht => (hγ₂_spec (1 - t) (hrev_maps ht)).2)
    1 h1_Icc
  change γ₂ (1 - 1) = γ₁ (1 - 1) at hback
  rw [sub_self, hγ₂_0, hγ₁_0] at hback
  exact hback.symm

lemma exists_smooth_inverse_on_modelShellCollar
    {Ω H : Set Vec4} {Ξ_shell : Vec4 → Vec4} {r₂ r₃ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₃_pos : 0 < r₃) (hr₃_le : r₃ ≤ r₂)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₂))
    (hΞ_maps : MapsTo Ξ_shell (modelShellCollar4 r₂) Ω)
    (hΞ_det : ∀ z ∈ modelShellCollar4 r₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hpre_H2 : {z ∈ modelShellCollar4 r₂ | Ξ_shell z ∈ H} = modelShellHorizon4 r₂)
    (hbij_H2 : BijOn Ξ_shell (modelShellHorizon4 r₂) H)
    (hInj : InjOn Ξ_shell (modelShellCollar4 r₃)) :
    let U₃ := modelShellCollar4 r₃
    let U_Ω := Ξ_shell '' U₃
    ∃ Ξ_inv : Vec4 → Vec4,
      IsOpen U_Ω ∧
      U_Ω ⊆ Ω ∧
      H ⊆ U_Ω ∧
      BijOn Ξ_shell U₃ U_Ω ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv U_Ω ∧
      MapsTo Ξ_inv U_Ω U₃ ∧
      (∀ z ∈ U₃, Ξ_inv (Ξ_shell z) = z) ∧
      (∀ x ∈ U_Ω, Ξ_shell (Ξ_inv x) = x) ∧
      (∀ z ∈ U₃, jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹) ∧
      (∀ x ∈ U_Ω, (jacobianMat4 Ξ_inv x).det ≠ 0) ∧
      (∀ x ∈ U_Ω, x ∈ H ↔ Ξ_inv x ∈ modelShellHorizon4 r₂) := by
  intro U₃ U_Ω
  have hU₃_sub : U₃ ⊆ modelShellCollar4 r₂ := modelShellCollar4_mono hr₃_le
  have hOpenU₃ : IsOpen U₃ := isOpen_modelShellCollar4 r₃
  have hΞ_sm3 : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell U₃ := hΞ_sm.mono hU₃_sub
  have hΞ_det3 : ∀ z ∈ U₃, (jacobianMat4 Ξ_shell z).det ≠ 0 :=
    fun z hz => hΞ_det z (hU₃_sub hz)
  let Ξ_inv : Vec4 → Vec4 := Function.invFunOn Ξ_shell U₃
  have hleft : ∀ z ∈ U₃, Ξ_inv (Ξ_shell z) = z := by
    intro z hz
    have hex : ∃ w ∈ U₃, Ξ_shell w = Ξ_shell z := ⟨z, hz, rfl⟩
    exact hInj (Function.invFunOn_mem hex) hz (Function.invFunOn_eq hex)
  have hmaps_inv : MapsTo Ξ_inv U_Ω U₃ := by
    rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]; exact hz
  have hright : ∀ x ∈ U_Ω, Ξ_shell (Ξ_inv x) = x := by
    rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]
  have hloc : ∀ z₀ ∈ U₃, ∃ V : Set Vec4,
      IsOpen V ∧ Ξ_shell z₀ ∈ V ∧ V ⊆ U_Ω ∧ ContDiffAt ℝ (⊤ : ℕ∞) Ξ_inv (Ξ_shell z₀) := by
    intro z₀ hz₀
    rcases exists_local_smooth_inv_on_open hOpenU₃ hΞ_sm3 hΞ_det3 hz₀ with
      ⟨e, he_sub, _, hxz₀_tgt, he_eq, hcd_symm, _⟩
    have htgt_sub : e.target ⊆ U_Ω := by
      intro y hy
      refine ⟨e.symm y, he_sub (e.map_target hy), ?_⟩
      rw [← he_eq, e.right_inv hy]
    have hev : Ξ_inv =ᶠ[𝓝 (Ξ_shell z₀)] e.symm := by
      filter_upwards [e.open_target.mem_nhds hxz₀_tgt] with y hy
      have h1 : Ξ_shell (e.symm y) = y := by rw [← he_eq, e.right_inv hy]
      calc Ξ_inv y = Ξ_inv (Ξ_shell (e.symm y)) := by rw [h1]
        _ = e.symm y := hleft (e.symm y) (he_sub (e.map_target hy))
    exact ⟨e.target, e.open_target, hxz₀_tgt, htgt_sub, hcd_symm.congr_of_eventuallyEq hev⟩
  have hOpenUΩ : IsOpen U_Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z₀, hz₀, rfl⟩
    rcases hloc z₀ hz₀ with ⟨V, hOpenV, hmemV, hVsub, _⟩
    exact mem_of_superset (hOpenV.mem_nhds hmemV) hVsub
  have hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv U_Ω := by
    rintro _ ⟨z₀, hz₀, rfl⟩
    rcases hloc z₀ hz₀ with ⟨_, _, _, _, hcd⟩
    exact hcd.contDiffWithinAt
  have hH2_eq_H3 : modelShellHorizon4 r₂ = modelShellHorizon4 r₃ := by
    rw [modelShellHorizon4_eq r₂ hr₂_pos, modelShellHorizon4_eq r₃ hr₃_pos]
  have hH_sub : H ⊆ U_Ω := by
    intro x hx
    rcases hbij_H2.surjOn hx with ⟨z, hzH2, rfl⟩
    have hzH3 : z ∈ modelShellHorizon4 r₃ := by rwa [← hH2_eq_H3]
    exact ⟨z, hzH3.1, rfl⟩
  have hJ_inv : ∀ z ∈ U₃, jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹ := by
    intro z hz
    have hd1 : DifferentiableAt ℝ Ξ_shell z :=
      contDiffAt_differentiableAt_top (hΞ_sm3.contDiffAt (hOpenU₃.mem_nhds hz))
    have hd2 : DifferentiableAt ℝ Ξ_inv (Ξ_shell z) :=
      contDiffAt_differentiableAt_top (hcd_inv.contDiffAt (hOpenUΩ.mem_nhds ⟨z, hz, rfl⟩))
    have hev_id : (Ξ_inv ∘ Ξ_shell) =ᶠ[𝓝 z] id := by
      filter_upwards [hOpenU₃.mem_nhds hz] with w hw using hleft w hw
    have hJ_id : jacobianMat4 (id : Vec4 → Vec4) z = 1 := by
      ext a b
      unfold jacobianMat4 pderiv4
      have hpr : (fun w : Vec4 => w a) = (EuclideanSpace.proj (𝕜 := ℝ) a : Vec4 → ℝ) := rfl
      change fderiv ℝ (fun w : Vec4 => w a) z (basisVec4 b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b
      rw [hpr, (EuclideanSpace.proj (𝕜 := ℝ) a).fderiv]
      fin_cases a <;> fin_cases b <;>
        simp [basisVec4, EuclideanSpace.single]
    have hmul : jacobianMat4 Ξ_inv (Ξ_shell z) * jacobianMat4 Ξ_shell z = 1 := by
      rw [← jacobianMat4_comp_eq hd1 hd2, jacobianMat4_congr_eventuallyEq hev_id, hJ_id]
    calc jacobianMat4 Ξ_inv (Ξ_shell z)
        = jacobianMat4 Ξ_inv (Ξ_shell z) *
            (jacobianMat4 Ξ_shell z * (jacobianMat4 Ξ_shell z)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hΞ_det3 z hz)), Matrix.mul_one]
      _ = (jacobianMat4 Ξ_inv (Ξ_shell z) * jacobianMat4 Ξ_shell z) *
            (jacobianMat4 Ξ_shell z)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (jacobianMat4 Ξ_shell z)⁻¹ := by rw [hmul, Matrix.one_mul]
  have hdet_inv : ∀ x ∈ U_Ω, (jacobianMat4 Ξ_inv x).det ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hJ_inv z hz]
    intro h0
    have h1 : ((jacobianMat4 Ξ_shell z)⁻¹ * jacobianMat4 Ξ_shell z).det = 1 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det3 z hz)), Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hH_iff : ∀ x ∈ U_Ω, x ∈ H ↔ Ξ_inv x ∈ modelShellHorizon4 r₂ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hleft z hz]
    constructor
    · intro hxH
      have hz2 : z ∈ {w ∈ modelShellCollar4 r₂ | Ξ_shell w ∈ H} := ⟨hU₃_sub hz, hxH⟩
      rwa [hpre_H2] at hz2
    · intro hzH2
      exact hbij_H2.mapsTo hzH2
  exact ⟨Ξ_inv, hOpenUΩ, (hΞ_maps.mono_left hU₃_sub).image_subset, hH_sub,
    hInj.bijOn_image, hcd_inv, hmaps_inv, hleft, hright, hJ_inv, hdet_inv, hH_iff⟩

/-! ### Section 4: Diffeomorphic Pushforward of the Axisymmetric Model Collar Witness -/

private lemma contDiffOn_pullbackVec4
    {U_Ω U₃ : Set Vec4} (hOpenUΩ : IsOpen U_Ω)
    {Ξ_inv : Vec4 → Vec4} (hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv U_Ω)
    (hmaps_inv : MapsTo Ξ_inv U_Ω U₃)
    (hdet_inv : ∀ x ∈ U_Ω, (jacobianMat4 Ξ_inv x).det ≠ 0)
    {X_W : VecField4} (hXW_sm : ContDiffOn ℝ (⊤ : ℕ∞) X_W U₃) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pullbackVec4 Ξ_inv X_W) U_Ω := by
  have hJ_sm := contDiffOn_jacobianMat4 hOpenUΩ hcd_inv
  have hJi_sm := contDiffOn_matrix4_inv hJ_sm hdet_inv
  have hXW_comp : ContDiffOn ℝ (⊤ : ℕ∞) (X_W ∘ Ξ_inv) U_Ω := hXW_sm.comp hcd_inv hmaps_inv
  have hfn : pullbackVec4 Ξ_inv X_W = fun x =>
      ∑ e : Fin 4, (∑ σ : Fin 4, (jacobianMat4 Ξ_inv x)⁻¹ e σ * X_W (Ξ_inv x) σ) •
        basisVec4 e := by
    ext x e
    unfold pullbackVec4
    fin_cases e <;> simp [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
  rw [hfn]
  exact ContDiffOn.sum fun e _ =>
    (ContDiffOn.sum fun σ _ =>
      (hJi_sm e σ).mul (((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.contDiffOn).comp
        hXW_comp (mapsTo_univ _ _))).smul contDiffOn_const

private lemma pullbackVec4_apply_image
    {Ξ_shell Ξ_inv : Vec4 → Vec4} {z : Vec4}
    (hleft : Ξ_inv (Ξ_shell z) = z)
    (hJ_inv : jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹)
    (hdet : (jacobianMat4 Ξ_shell z).det ≠ 0)
    (X_W : VecField4) :
    pullbackVec4 Ξ_inv X_W (Ξ_shell z) = matAct4 (jacobianMat4 Ξ_shell z) (X_W z) := by
  have hJi_inv : ((jacobianMat4 Ξ_shell z)⁻¹)⁻¹ = jacobianMat4 Ξ_shell z :=
    Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet))
  ext e
  unfold pullbackVec4 matAct4
  simp only [WithLp.equiv_symm_apply, hleft, hJ_inv, hJi_inv]

private lemma lieDerivMetric4_eq_covDerivVec10_4
    {V : Set Vec4} (hOpenV : IsOpen V) {h : Sym2Field4}
    (hSymm : ∀ y ∈ V, (h y).IsSymm) (hdet : ∀ y ∈ V, (h y).det ≠ 0)
    {y : Vec4} (hy : y ∈ V) (K : VecField4) (μ ν : Fin 4) :
    lieDerivMetric4 K h y μ ν =
      ∑ σ : Fin 4, (h y σ ν * covDerivVec10_4 h K y μ σ +
        h y μ σ * covDerivVec10_4 h K y ν σ) := by
  have hpd_sym : ∀ α a b : Fin 4,
      pderiv4 α (fun w => h w b a) y = pderiv4 α (fun w => h w a b) y := by
    intro α a b
    have hev : (fun w => h w b a) =ᶠ[𝓝 y] fun w => h w a b := by
      filter_upwards [hOpenV.mem_nhds hy] with w hw using (hSymm w hw).apply a b
    unfold pderiv4; rw [hev.fderiv_eq]
  have hhh_inv : ∀ a ρ : Fin 4,
      ∑ σ : Fin 4, h y a σ * (h y)⁻¹ σ ρ = if a = ρ then 1 else 0 := by
    intro a ρ
    have hm : (h y * (h y)⁻¹) a ρ = (1 : Matrix (Fin 4) (Fin 4) ℝ) a ρ :=
      congr_fun (congr_fun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet y hy))) a) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have hsym_y : ∀ a b : Fin 4, h y a b = h y b a := fun a b => (hSymm y hy).apply b a
  have hchr_sum : ∀ lam : Fin 4,
      (∑ σ : Fin 4, h y σ ν * christoffel4 h y σ μ lam) +
      (∑ σ : Fin 4, h y μ σ * christoffel4 h y σ ν lam) =
        pderiv4 lam (fun w => h w μ ν) y := by
    intro lam
    have h1 : ∑ σ : Fin 4, h y σ ν * christoffel4 h y σ μ lam =
        (1 / 2 : ℝ) * (pderiv4 μ (fun w => h w lam ν) y +
          pderiv4 lam (fun w => h w μ ν) y - pderiv4 ν (fun w => h w μ lam) y) := by
      unfold christoffel4
      simp_rw [hsym_y _ ν, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hs : (∑ ρ : Fin 4, ∑ x : Fin 4,
          h y ν x * ((1 / 2 : ℝ) * ((h y)⁻¹ x ρ *
            (pderiv4 μ (fun w => h w lam ρ) y + pderiv4 lam (fun w => h w μ ρ) y -
             pderiv4 ρ (fun w => h w μ lam) y)))) =
          (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ σ : Fin 4, h y ν σ * (h y)⁻¹ σ ρ) *
            (pderiv4 μ (fun w => h w lam ρ) y + pderiv4 lam (fun w => h w μ ρ) y -
             pderiv4 ρ (fun w => h w μ lam) y) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hs]
      simp_rw [hhh_inv, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_of_pos (Finset.mem_univ ν)]
    have h2 : ∑ σ : Fin 4, h y μ σ * christoffel4 h y σ ν lam =
        (1 / 2 : ℝ) * (pderiv4 ν (fun w => h w lam μ) y +
          pderiv4 lam (fun w => h w ν μ) y - pderiv4 μ (fun w => h w ν lam) y) := by
      unfold christoffel4
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hs : (∑ ρ : Fin 4, ∑ x : Fin 4,
          h y μ x * ((1 / 2 : ℝ) * ((h y)⁻¹ x ρ *
            (pderiv4 ν (fun w => h w lam ρ) y + pderiv4 lam (fun w => h w ν ρ) y -
             pderiv4 ρ (fun w => h w ν lam) y)))) =
          (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ σ : Fin 4, h y μ σ * (h y)⁻¹ σ ρ) *
            (pderiv4 ν (fun w => h w lam ρ) y + pderiv4 lam (fun w => h w ν ρ) y -
             pderiv4 ρ (fun w => h w ν lam) y) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hs]
      simp_rw [hhh_inv, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_of_pos (Finset.mem_univ μ)]
    rw [h1, h2, hpd_sym μ ν lam, hpd_sym ν μ lam, hpd_sym lam μ ν]
    ring
  have hrhs : (∑ σ : Fin 4, (h y σ ν * covDerivVec10_4 h K y μ σ +
      h y μ σ * covDerivVec10_4 h K y ν σ)) =
      (∑ σ : Fin 4, h y σ ν * pderiv4 μ (fun w => K w σ) y) +
      (∑ σ : Fin 4, h y μ σ * pderiv4 ν (fun w => K w σ) y) +
      ∑ lam : Fin 4, K y lam *
        ((∑ σ : Fin 4, h y σ ν * christoffel4 h y σ μ lam) +
         (∑ σ : Fin 4, h y μ σ * christoffel4 h y σ ν lam)) := by
    unfold covDerivVec10_4
    simp only [Fin.sum_univ_four]; ring
  rw [hrhs]
  simp_rw [hchr_sum]
  unfold lieDerivMetric4; ring

private lemma iterLieScalar4_zero_of_eqOn_open
    {U : Set Vec4} (hOpen : IsOpen U) (L : VecField4) {f : Vec4 → ℝ}
    (hf0 : ∀ x ∈ U, f x = 0) :
    ∀ m : ℕ, ∀ x ∈ U, iterLieScalar4 m L f x = 0
  | 0, x, hx => hf0 x hx
  | m + 1, x, hx => by
      have ih := iterLieScalar4_zero_of_eqOn_open hOpen L hf0 m
      have hev : iterLieScalar4 m L f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hOpen.mem_nhds hx] with y hy using ih y hy
      unfold iterLieScalar4 pderiv4
      simp_rw [hev.fderiv_eq]
      simp

private lemma fin4_term1_collapse
    (Ji J G D : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4)
    (hJiJ : ∀ c e : Fin 4, ∑ σ : Fin 4, Ji c σ * J σ e = if c = e then 1 else 0) :
    (∑ σ : Fin 4,
      (∑ c : Fin 4, ∑ b : Fin 4, Ji c σ * G c b * Ji b ν) *
      (∑ a : Fin 4, ∑ e : Fin 4, Ji a μ * J σ e * D a e)) =
    ∑ a : Fin 4, ∑ b : Fin 4, Ji a μ * Ji b ν * (∑ e : Fin 4, G e b * D a e) := by
  have h1 : ∀ σ : Fin 4,
      (∑ c : Fin 4, ∑ b : Fin 4, Ji c σ * G c b * Ji b ν) *
      (∑ a : Fin 4, ∑ e : Fin 4, Ji a μ * J σ e * D a e) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ e : Fin 4, ∑ c : Fin 4,
        Ji a μ * Ji b ν * ((Ji c σ * J σ e) * (G c b * D a e)) := by
    intro σ
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hba : (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ e : Fin 4,
        Ji c σ * G c b * Ji b ν * (Ji a μ * J σ e * D a e)) =
      ∑ b : Fin 4, ∑ a : Fin 4, ∑ e : Fin 4, ∑ c : Fin 4,
        Ji a μ * Ji b ν * ((Ji c σ * J σ e) * (G c b * D a e)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hba, Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  have hpull : (∑ σ : Fin 4, ∑ e : Fin 4, ∑ c : Fin 4,
      Ji a μ * Ji b ν * ((Ji c σ * J σ e) * (G c b * D a e))) =
      Ji a μ * Ji b ν * ∑ e : Fin 4, ∑ c : Fin 4,
        (∑ σ : Fin 4, Ji c σ * J σ e) * (G c b * D a e) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hpull]
  simp_rw [hJiJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma covDerivVec4_congr_nhds
    (g : Sym2Field4) {Y₁ Y₂ X₁ X₂ : VecField4} {x : Vec4}
    (hY : Y₁ x = Y₂ x) (hX : X₁ =ᶠ[𝓝 x] X₂) :
    covDerivVec4 g Y₁ X₁ x = covDerivVec4 g Y₂ X₂ x := by
  ext σ
  unfold covDerivVec4 covDerivAlongVec4 pderiv4
  simp only [WithLp.equiv_symm_apply]
  rw [hY, hX.self_of_nhds]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hXσ : (fun w => X₁ w σ) =ᶠ[𝓝 x] fun w => X₂ w σ :=
    hX.mono fun w hw => congr_arg (fun v : Vec4 => v σ) hw
  rw [hXσ.fderiv_eq]

private lemma lieBracket4_congr_nhds
    {X₁ X₂ Y₁ Y₂ : VecField4} {x : Vec4}
    (hX : X₁ =ᶠ[𝓝 x] X₂) (hY : Y₁ =ᶠ[𝓝 x] Y₂) :
    lieBracket4 X₁ Y₁ x = lieBracket4 X₂ Y₂ x := by
  ext σ
  unfold lieBracket4 pderiv4
  simp only [WithLp.equiv_symm_apply, hX.self_of_nhds, hY.self_of_nhds]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hXσ : (fun w => X₁ w σ) =ᶠ[𝓝 x] fun w => X₂ w σ :=
    hX.mono fun w hw => congr_arg (fun v : Vec4 => v σ) hw
  have hYσ : (fun w => Y₁ w σ) =ᶠ[𝓝 x] fun w => Y₂ w σ :=
    hY.mono fun w hw => congr_arg (fun v : Vec4 => v σ) hw
  rw [hXσ.fderiv_eq, hYσ.fderiv_eq]

private lemma fin4_vec_collapse
    (J Ji : Fin 4 → Fin 4 → ℝ) (v df : Fin 4 → ℝ)
    (hJiJ : ∀ a c : Fin 4, ∑ μ : Fin 4, Ji a μ * J μ c = if a = c then 1 else 0) :
    (∑ μ : Fin 4, (∑ c : Fin 4, J μ c * v c) * (∑ a : Fin 4, Ji a μ * df a)) =
    ∑ c : Fin 4, v c * df c := by
  have h1 : ∀ μ : Fin 4, (∑ c : Fin 4, J μ c * v c) * (∑ a : Fin 4, Ji a μ * df a) =
      ∑ c : Fin 4, ∑ a : Fin 4, (Ji a μ * J μ c) * (v c * df a) := by
    intro μ; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have h2 : (∑ a : Fin 4, ∑ μ : Fin 4, (Ji a μ * J μ c) * (v c * df a)) =
      ∑ a : Fin 4, (∑ μ : Fin 4, Ji a μ * J μ c) * (v c * df a) :=
    Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
  rw [h2]
  simp_rw [hJiJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma pushforward_collar_calculus_part1
    {g : Sym2Field4} {Ξ_shell Ξ_inv : Vec4 → Vec4}
    {U₂ U₃ : Set Vec4}
    (hOpenU₂ : IsOpen U₂) (hOpenU₃ : IsOpen U₃)
    (hOpenUΩ : IsOpen (Ξ_shell '' U₃))
    (hU₃_sub : U₃ ⊆ U₂)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell U₂)
    (hΞ_det : ∀ z ∈ U₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv (Ξ_shell '' U₃))
    (hmaps_inv : MapsTo Ξ_inv (Ξ_shell '' U₃) U₃)
    (hleft : ∀ z ∈ U₃, Ξ_inv (Ξ_shell z) = z)
    (hright : ∀ x ∈ Ξ_shell '' U₃, Ξ_shell (Ξ_inv x) = x)
    (hJ_inv : ∀ z ∈ U₃, jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹)
    (hdet_inv : ∀ x ∈ Ξ_shell '' U₃, (jacobianMat4 Ξ_inv x).det ≠ 0)
    (hgW_det : ∀ z ∈ U₂, (pullbackSym2_4 Ξ_shell g z).det ≠ 0) :
    (∀ x ∈ Ξ_shell '' U₃, pullbackSym2_4 Ξ_inv (pullbackSym2_4 Ξ_shell g) x = g x) ∧
    (∀ {f_W : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f_W U₂ →
      ∀ X_W : VecField4, ∀ z ∈ U₃,
      (∑ μ : Fin 4, (matAct4 (jacobianMat4 Ξ_shell z) (X_W z)) μ *
        pderiv4 μ (fun y => f_W (Ξ_inv y)) (Ξ_shell z)) =
      ∑ a : Fin 4, X_W z a * pderiv4 a f_W z) ∧
    (∀ {f_W : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f_W U₂ →
      ∀ z ∈ U₃,
      gradNormSq4 g (fun y => f_W (Ξ_inv y)) (Ξ_shell z) =
        gradNormSq4 (pullbackSym2_4 Ξ_shell g) f_W z) := by
  let U_Ω := Ξ_shell '' U₃
  let g_W := pullbackSym2_4 Ξ_shell g
  have hg_pb : ∀ x ∈ U_Ω, pullbackSym2_4 Ξ_inv g_W x = g x := by
    intro x hx
    have hz3 : Ξ_inv x ∈ U₃ := hmaps_inv hx
    have hd_i : DifferentiableAt ℝ Ξ_inv x :=
      contDiffAt_differentiableAt_top (hcd_inv.contDiffAt (hOpenUΩ.mem_nhds hx))
    have hd_s : DifferentiableAt ℝ Ξ_shell (Ξ_inv x) :=
      contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hz3))
    have hev_id : (Ξ_shell ∘ Ξ_inv) =ᶠ[𝓝 x] id := by
      filter_upwards [hOpenUΩ.mem_nhds hx] with y hy using hright y hy
    have hJ_id : jacobianMat4 (id : Vec4 → Vec4) x = 1 := by
      ext a b; unfold jacobianMat4 pderiv4
      have hpr : (fun w : Vec4 => w a) = (EuclideanSpace.proj (𝕜 := ℝ) a : Vec4 → ℝ) := rfl
      change fderiv ℝ (fun w : Vec4 => w a) x (basisVec4 b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b
      rw [hpr, (EuclideanSpace.proj (𝕜 := ℝ) a).fderiv]
      fin_cases a <;> fin_cases b <;> simp [basisVec4, EuclideanSpace.single]
    dsimp only [g_W]
    rw [pullbackSym2_4_comp_eq hd_i hd_s, pullbackSym2_4_congr_eventuallyEq hev_id]
    unfold pullbackSym2_4
    rw [hJ_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  have hdir_push : ∀ {f_W : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f_W U₂ →
      ∀ X_W : VecField4, ∀ z ∈ U₃,
      (∑ μ : Fin 4, (matAct4 (jacobianMat4 Ξ_shell z) (X_W z)) μ *
        pderiv4 μ (fun y => f_W (Ξ_inv y)) (Ξ_shell z)) =
      ∑ a : Fin 4, X_W z a * pderiv4 a f_W z := by
    intro f_W hfW X_W z hz
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    have hdf : DifferentiableAt ℝ f_W (Ξ_inv (Ξ_shell z)) := by
      rw [hleft z hz]
      exact contDiffAt_differentiableAt_top (hfW.contDiffAt (hOpenU₂.mem_nhds (hU₃_sub hz)))
    have hpd : ∀ μ : Fin 4, pderiv4 μ (fun y => f_W (Ξ_inv y)) (Ξ_shell z) =
        ∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z := by
      intro μ
      have hc := pderiv4_comp_vec4 hOpenUΩ hcd_inv hx hdf μ
      rwa [hleft z hz, hJ_inv z hz] at hc
    have hJiJ : ∀ a b : Fin 4,
        ∑ μ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * jacobianMat4 Ξ_shell z μ b =
          if a = b then 1 else 0 := by
      intro a b
      have hm := congr_fun (congr_fun
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz)))) a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    simp_rw [hpd, matAct4_apply]
    have hswap : (∑ μ : Fin 4, (∑ b : Fin 4, jacobianMat4 Ξ_shell z μ b * X_W z b) *
        (∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z)) =
        ∑ a : Fin 4, pderiv4 a f_W z *
          ∑ b : Fin 4, (∑ μ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ *
            jacobianMat4 Ξ_shell z μ b) * X_W z b := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    simp_rw [hJiJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hgrad_push : ∀ {f_W : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f_W U₂ →
      ∀ z ∈ U₃,
      gradNormSq4 g (fun y => f_W (Ξ_inv y)) (Ξ_shell z) = gradNormSq4 g_W f_W z := by
    intro f_W hfW z hz
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    have hdf : DifferentiableAt ℝ f_W (Ξ_inv (Ξ_shell z)) := by
      rw [hleft z hz]
      exact contDiffAt_differentiableAt_top (hfW.contDiffAt (hOpenU₂.mem_nhds (hU₃_sub hz)))
    have hpd : ∀ μ : Fin 4, pderiv4 μ (fun y => f_W (Ξ_inv y)) (Ξ_shell z) =
        ∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z := by
      intro μ
      have hc := pderiv4_comp_vec4 hOpenUΩ hcd_inv hx hdf μ
      rwa [hleft z hz, hJ_inv z hz] at hc
    have hginv : (g (Ξ_shell z))⁻¹ =
        jacobianMat4 Ξ_shell z * (g_W z)⁻¹ * (jacobianMat4 Ξ_shell z).transpose := by
      have hp := pullbackSym2_4_inv_eq (Ξ := Ξ_inv) (g := g_W) (z := Ξ_shell z)
        (hdet_inv _ hx) (by rw [hleft z hz]; exact hgW_det z (hU₃_sub hz))
      have hJi_inv : ((jacobianMat4 Ξ_shell z)⁻¹)⁻¹ = jacobianMat4 Ξ_shell z :=
        Matrix.inv_eq_right_inv
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz))))
      rw [hg_pb _ hx, hleft z hz, hJ_inv z hz, hJi_inv] at hp
      exact hp
    have hJiJ : ∀ a c : Fin 4,
        ∑ μ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * jacobianMat4 Ξ_shell z μ c =
          if a = c then 1 else 0 := by
      intro a c
      have hm := congr_fun (congr_fun
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz)))) a) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    unfold gradNormSq4
    rw [hginv]
    simp_rw [hpd, Matrix.mul_apply, Matrix.transpose_apply]
    have hnu : ∀ μ : Fin 4,
        (∑ ν : Fin 4,
          (∑ d : Fin 4, (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d) *
            jacobianMat4 Ξ_shell z ν d) *
          (∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z) *
          (∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ b ν * pderiv4 b f_W z)) =
        (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c *
          (∑ d : Fin 4, (g_W z)⁻¹ c d * pderiv4 d f_W z)) *
        (∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z) := by
      intro μ
      have hfactor : (∑ ν : Fin 4,
          (∑ d : Fin 4, (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d) *
            jacobianMat4 Ξ_shell z ν d) *
          (∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z) *
          (∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ b ν * pderiv4 b f_W z)) =
        (∑ a : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ a μ * pderiv4 a f_W z) *
          (∑ ν : Fin 4,
            (∑ d : Fin 4, jacobianMat4 Ξ_shell z ν d *
              (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d)) *
            (∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ b ν * pderiv4 b f_W z)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        have hd_comm : (∑ d : Fin 4, (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d) *
            jacobianMat4 Ξ_shell z ν d) =
          ∑ d : Fin 4, jacobianMat4 Ξ_shell z ν d *
            (∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d) :=
          Finset.sum_congr rfl fun d _ => mul_comm _ _
        rw [hd_comm]; ring
      rw [hfactor, fin4_vec_collapse (fun a b => jacobianMat4 Ξ_shell z a b)
        (fun a b => (jacobianMat4 Ξ_shell z)⁻¹ a b)
        (fun d => ∑ c : Fin 4, jacobianMat4 Ξ_shell z μ c * (g_W z)⁻¹ c d)
        (fun b => pderiv4 b f_W z) hJiJ, mul_comm]
      refine congr_arg (· * _) ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hnu]
    rw [fin4_vec_collapse (fun a b => jacobianMat4 Ξ_shell z a b)
      (fun a b => (jacobianMat4 Ξ_shell z)⁻¹ a b)
      (fun c => ∑ d : Fin 4, (g_W z)⁻¹ c d * pderiv4 d f_W z)
      (fun a => pderiv4 a f_W z) hJiJ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  exact ⟨hg_pb, hdir_push, hgrad_push⟩

private lemma pushforward_collar_calculus_part1b
    {g g_W : Sym2Field4} {Ξ_shell Ξ_inv : Vec4 → Vec4}
    {U₂ U₃ : Set Vec4}
    (hOpenU₂ : IsOpen U₂)
    (hOpenUΩ : IsOpen (Ξ_shell '' U₃))
    (hU₃_sub : U₃ ⊆ U₂)
    (hΞ_det : ∀ z ∈ U₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv (Ξ_shell '' U₃))
    (hleft : ∀ z ∈ U₃, Ξ_inv (Ξ_shell z) = z)
    (hJ_inv : ∀ z ∈ U₃, jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹)
    (hg_pb : ∀ x ∈ Ξ_shell '' U₃, pullbackSym2_4 Ξ_inv g_W x = g x)
    {f_W : Vec4 → ℝ} (hfW : ContDiffOn ℝ (⊤ : ℕ∞) f_W U₂)
    (K_W : VecField4) (α : ℝ) {z : Vec4} (hz : z ∈ U₃)
    (hα_eq : ∀ b : Fin 4, ∑ c : Fin 4, g_W z c b * K_W z c = α * pderiv4 b f_W z)
    (ν : Fin 4) :
    ∑ μ : Fin 4, g (Ξ_shell z) μ ν * (matAct4 (jacobianMat4 Ξ_shell z) (K_W z)) μ =
      α * pderiv4 ν (fun y => f_W (Ξ_inv y)) (Ξ_shell z) := by
  let U_Ω := Ξ_shell '' U₃
  have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
  have hdf : DifferentiableAt ℝ f_W (Ξ_inv (Ξ_shell z)) := by
    rw [hleft z hz]
    exact contDiffAt_differentiableAt_top (hfW.contDiffAt (hOpenU₂.mem_nhds (hU₃_sub hz)))
  have hpd : pderiv4 ν (fun y => f_W (Ξ_inv y)) (Ξ_shell z) =
      ∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ b ν * pderiv4 b f_W z := by
    have hc := pderiv4_comp_vec4 hOpenUΩ hcd_inv hx hdf ν
    rwa [hleft z hz, hJ_inv z hz] at hc
  have hg_entry : ∀ μ : Fin 4,
      g (Ξ_shell z) μ ν =
        ∑ c : Fin 4, ∑ b : Fin 4,
          (jacobianMat4 Ξ_shell z)⁻¹ c μ * g_W z c b * (jacobianMat4 Ξ_shell z)⁻¹ b ν := by
    intro μ
    rw [← hg_pb (Ξ_shell z) hx]; unfold pullbackSym2_4
    rw [hleft z hz, hJ_inv z hz]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hJiJ : ∀ c a : Fin 4,
      ∑ μ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ * jacobianMat4 Ξ_shell z μ a =
        if c = a then 1 else 0 := by
    intro c a
    have hm := congr_fun (congr_fun
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz)))) c) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  rw [hpd]
  have hlhs_exp : (∑ μ : Fin 4, g (Ξ_shell z) μ ν * (matAct4 (jacobianMat4 Ξ_shell z) (K_W z)) μ) =
      ∑ μ : Fin 4,
        (∑ c : Fin 4, ∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ * g_W z c b *
          (jacobianMat4 Ξ_shell z)⁻¹ b ν) *
        (∑ a : Fin 4, jacobianMat4 Ξ_shell z μ a * K_W z a) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hg_entry μ, matAct4_apply]
  rw [hlhs_exp]
  have hrew : (∑ μ : Fin 4,
      (∑ c : Fin 4, ∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ * g_W z c b *
        (jacobianMat4 Ξ_shell z)⁻¹ b ν) *
      (∑ a : Fin 4, jacobianMat4 Ξ_shell z μ a * K_W z a)) =
      ∑ b : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ b ν *
        ∑ c : Fin 4, g_W z c b *
          (∑ a : Fin 4, (∑ μ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ *
            jacobianMat4 Ξ_shell z μ a) * K_W z a) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hrew]
  simp_rw [hJiJ]
  have hsimp : ∀ b : Fin 4,
      (∑ c : Fin 4, g_W z c b *
        (∑ a : Fin 4, (if c = a then (1 : ℝ) else 0) * K_W z a)) =
      α * pderiv4 b f_W z := by
    intro b
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hα_eq b
  simp_rw [hsimp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

private lemma pushforward_collar_calculus_part2
    {g g_W : Sym2Field4} {Ξ_shell Ξ_inv : Vec4 → Vec4}
    {U₂ U₃ : Set Vec4}
    (hOpenU₂ : IsOpen U₂)
    (hOpenUΩ : IsOpen (Ξ_shell '' U₃))
    (hU₃_sub : U₃ ⊆ U₂)
    (hΞ_det : ∀ z ∈ U₂, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hcd_inv : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv (Ξ_shell '' U₃))
    (hmaps_inv2 : MapsTo Ξ_inv (Ξ_shell '' U₃) U₂)
    (hleft : ∀ z ∈ U₃, Ξ_inv (Ξ_shell z) = z)
    (hJ_inv : ∀ z ∈ U₃, jacobianMat4 Ξ_inv (Ξ_shell z) = (jacobianMat4 Ξ_shell z)⁻¹)
    (hdet_inv : ∀ x ∈ Ξ_shell '' U₃, (jacobianMat4 Ξ_inv x).det ≠ 0)
    (hg_pb : ∀ x ∈ Ξ_shell '' U₃, pullbackSym2_4 Ξ_inv g_W x = g x)
    (hg_symm_UΩ : ∀ x ∈ Ξ_shell '' U₃, (g x).IsSymm)
    (hg_det_UΩ : ∀ x ∈ Ξ_shell '' U₃, (g x).det ≠ 0)
    (hgW_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_W z μ ν) U₂)
    (hgW_symm : ∀ z ∈ U₂, (g_W z).IsSymm)
    (hgW_det : ∀ z ∈ U₂, (g_W z).det ≠ 0) :
    (∀ {Y_W X_W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) X_W U₂ →
      ∀ z ∈ U₃,
      covDerivVec4 g (pullbackVec4 Ξ_inv Y_W) (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) =
        matAct4 (jacobianMat4 Ξ_shell z) (covDerivVec4 g_W Y_W X_W z)) ∧
    (∀ {X_W Y_W : VecField4},
      ContDiffOn ℝ (⊤ : ℕ∞) X_W U₂ → ContDiffOn ℝ (⊤ : ℕ∞) Y_W U₂ →
      ∀ z ∈ U₃,
      lieBracket4 (pullbackVec4 Ξ_inv X_W) (pullbackVec4 Ξ_inv Y_W) (Ξ_shell z) =
        matAct4 (jacobianMat4 Ξ_shell z) (lieBracket4 X_W Y_W z)) ∧
    (∀ {Z_W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) Z_W U₂ →
      IsKillingField4 Z_W g_W U₂ →
      ∀ x ∈ Ξ_shell '' U₃, ∀ μ ν : Fin 4,
      lieDerivMetric4 (pullbackVec4 Ξ_inv Z_W) g x μ ν = 0) := by
  let U_Ω := Ξ_shell '' U₃
  have hchr_pb_eq : ∀ x ∈ U_Ω, ∀ σ μ ν : Fin 4,
      christoffel4 g x σ μ ν = christoffel4 (pullbackSym2_4 Ξ_inv g_W) x σ μ ν := by
    intro x hx σ μ ν
    unfold christoffel4 pderiv4
    rw [hg_pb x hx]
    have hev : ∀ a b : Fin 4,
        (fun w => g w a b) =ᶠ[𝓝 x] fun w => pullbackSym2_4 Ξ_inv g_W w a b := by
      intro a b
      filter_upwards [hOpenUΩ.mem_nhds hx] with w hw using
        congr_fun (congr_fun (hg_pb w hw).symm a) b
    refine congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ρ _ => ?_)
    rw [(hev ν ρ).fderiv_eq, (hev μ ρ).fderiv_eq, (hev μ ν).fderiv_eq]
  have hcov10_push : ∀ {X_W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) X_W U₂ →
      ∀ z ∈ U₃, ∀ c e : Fin 4,
      covDerivVec10_4 g (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) c e =
        ∑ α : Fin 4, ∑ σ : Fin 4,
          (jacobianMat4 Ξ_shell z)⁻¹ α c * jacobianMat4 Ξ_shell z e σ *
            covDerivVec10_4 g_W X_W z α σ := by
    intro X_W hXW z hz c e
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    have hc10 : covDerivVec10_4 g (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) c e =
        covDerivVec10_4 (pullbackSym2_4 Ξ_inv g_W) (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) c e := by
      unfold covDerivVec10_4
      simp_rw [hchr_pb_eq (Ξ_shell z) hx]
    rw [hc10]
    have hp := covDerivVec10_pullbackSym2_4_eq hOpenUΩ hOpenU₂ hcd_inv hmaps_inv2
      hgW_sm hgW_symm hgW_det hXW hx (hdet_inv _ hx) c e
    dsimp only at hp
    have hJi_inv : ((jacobianMat4 Ξ_shell z)⁻¹)⁻¹ = jacobianMat4 Ξ_shell z :=
      Matrix.inv_eq_right_inv
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz))))
    rw [hp, hleft z hz, hJ_inv z hz, hJi_inv]
  have hcovVec_push : ∀ {Y_W X_W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) X_W U₂ →
      ∀ z ∈ U₃,
      covDerivVec4 g (pullbackVec4 Ξ_inv Y_W) (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) =
        matAct4 (jacobianMat4 Ξ_shell z) (covDerivVec4 g_W Y_W X_W z) := by
    intro Y_W X_W hXW z hz
    have hJiJ : ∀ α β : Fin 4,
        ∑ c : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ α c * jacobianMat4 Ξ_shell z c β =
          if α = β then 1 else 0 := by
      intro α β
      have hm := congr_fun (congr_fun
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz)))) α) β
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    have hY_eq := pullbackVec4_apply_image (hleft z hz) (hJ_inv z hz) (hΞ_det z (hU₃_sub hz)) Y_W
    ext e
    have h1 : (covDerivVec4 g (pullbackVec4 Ξ_inv Y_W) (pullbackVec4 Ξ_inv X_W) (Ξ_shell z)) e =
        ∑ c : Fin 4, (pullbackVec4 Ξ_inv Y_W (Ξ_shell z)) c *
          covDerivVec10_4 g (pullbackVec4 Ξ_inv X_W) (Ξ_shell z) c e := rfl
    rw [h1, hY_eq]
    simp_rw [hcov10_push hXW z hz, matAct4_apply]
    have hrew : (∑ c : Fin 4, (∑ β : Fin 4, jacobianMat4 Ξ_shell z c β * Y_W z β) *
        (∑ α : Fin 4, ∑ σ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ α c *
          jacobianMat4 Ξ_shell z e σ * covDerivVec10_4 g_W X_W z α σ)) =
        ∑ σ : Fin 4, jacobianMat4 Ξ_shell z e σ *
          ∑ α : Fin 4, (∑ β : Fin 4, (∑ c : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ α c *
            jacobianMat4 Ξ_shell z c β) * Y_W z β) * covDerivVec10_4 g_W X_W z α σ := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrew]
    simp_rw [hJiJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hlie_push : ∀ {X_W Y_W : VecField4},
      ContDiffOn ℝ (⊤ : ℕ∞) X_W U₂ → ContDiffOn ℝ (⊤ : ℕ∞) Y_W U₂ →
      ∀ z ∈ U₃,
      lieBracket4 (pullbackVec4 Ξ_inv X_W) (pullbackVec4 Ξ_inv Y_W) (Ξ_shell z) =
        matAct4 (jacobianMat4 Ξ_shell z) (lieBracket4 X_W Y_W z) := by
    intro X_W Y_W hXW hYW z hz
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    rw [← covDerivVec4_sub_eq_lieBracket4 hOpenUΩ hg_symm_UΩ hx,
        ← covDerivVec4_sub_eq_lieBracket4 hOpenU₂ hgW_symm (hU₃_sub hz),
        hcovVec_push hYW z hz, hcovVec_push hXW z hz]
    ext e; simp [matAct4, Fin.sum_univ_four]; ring
  have hKill_push : ∀ {Z_W : VecField4}, ContDiffOn ℝ (⊤ : ℕ∞) Z_W U₂ →
      IsKillingField4 Z_W g_W U₂ →
      ∀ x ∈ U_Ω, ∀ μ ν : Fin 4, lieDerivMetric4 (pullbackVec4 Ξ_inv Z_W) g x μ ν = 0 := by
    rintro Z_W hZW_sm hKillZW _ ⟨z, hz, rfl⟩ μ ν
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    rw [lieDerivMetric4_eq_covDerivVec10_4 hOpenUΩ hg_symm_UΩ hg_det_UΩ hx
      (pullbackVec4 Ξ_inv Z_W) μ ν]
    have hg_entry : ∀ a b : Fin 4,
        g (Ξ_shell z) a b =
          ∑ c : Fin 4, ∑ d : Fin 4,
            (jacobianMat4 Ξ_shell z)⁻¹ c a * g_W z c d * (jacobianMat4 Ξ_shell z)⁻¹ d b := by
      intro a b
      rw [← hg_pb (Ξ_shell z) hx]
      unfold pullbackSym2_4
      rw [hleft z hz, hJ_inv z hz]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hJiJ : ∀ c e : Fin 4,
        ∑ σ : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c σ * jacobianMat4 Ξ_shell z σ e =
          if c = e then 1 else 0 := by
      intro c e
      have hm := congr_fun (congr_fun
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz)))) c) e
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    have hexp_sum : (∑ σ : Fin 4,
        (g (Ξ_shell z) σ ν * covDerivVec10_4 g (pullbackVec4 Ξ_inv Z_W) (Ξ_shell z) μ σ +
         g (Ξ_shell z) μ σ * covDerivVec10_4 g (pullbackVec4 Ξ_inv Z_W) (Ξ_shell z) ν σ)) =
      (∑ σ : Fin 4,
        ((∑ c : Fin 4, ∑ d : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c σ * g_W z c d *
            (jacobianMat4 Ξ_shell z)⁻¹ d ν) *
          (∑ α : Fin 4, ∑ e : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ α μ *
            jacobianMat4 Ξ_shell z σ e * covDerivVec10_4 g_W Z_W z α e) +
         (∑ c : Fin 4, ∑ d : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ * g_W z c d *
            (jacobianMat4 Ξ_shell z)⁻¹ d σ) *
          (∑ β : Fin 4, ∑ e : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ β ν *
            jacobianMat4 Ξ_shell z σ e * covDerivVec10_4 g_W Z_W z β e))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hg_entry σ ν, hg_entry μ σ, hcov10_push hZW_sm z hz μ σ, hcov10_push hZW_sm z hz ν σ]
    rw [hexp_sum, Finset.sum_add_distrib]
    have ht1 := fin4_term1_collapse (fun a b => (jacobianMat4 Ξ_shell z)⁻¹ a b)
      (fun a b => jacobianMat4 Ξ_shell z a b) (fun a b => g_W z a b)
      (fun a b => covDerivVec10_4 g_W Z_W z a b) μ ν hJiJ
    have ht2_prep : (∑ σ : Fin 4,
        (∑ c : Fin 4, ∑ d : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ c μ * g_W z c d *
          (jacobianMat4 Ξ_shell z)⁻¹ d σ) *
        (∑ β : Fin 4, ∑ e : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ β ν *
          jacobianMat4 Ξ_shell z σ e * covDerivVec10_4 g_W Z_W z β e)) =
      (∑ σ : Fin 4,
        (∑ d : Fin 4, ∑ c : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ d σ * (g_W z c d) *
          (jacobianMat4 Ξ_shell z)⁻¹ c μ) *
        (∑ β : Fin 4, ∑ e : Fin 4, (jacobianMat4 Ξ_shell z)⁻¹ β ν *
          jacobianMat4 Ξ_shell z σ e * covDerivVec10_4 g_W Z_W z β e)) := by
      refine Finset.sum_congr rfl fun σ _ => congr_arg (· * _) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    have ht2 := fin4_term1_collapse (fun a b => (jacobianMat4 Ξ_shell z)⁻¹ a b)
      (fun a b => jacobianMat4 Ξ_shell z a b) (fun d c => g_W z c d)
      (fun a b => covDerivVec10_4 g_W Z_W z a b) ν μ hJiJ
    rw [ht1, ht2_prep, ht2]
    have hswap_ba : (∑ b : Fin 4, ∑ a : Fin 4,
        (jacobianMat4 Ξ_shell z)⁻¹ b ν * (jacobianMat4 Ξ_shell z)⁻¹ a μ *
          ∑ e : Fin 4, g_W z a e * covDerivVec10_4 g_W Z_W z b e) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (jacobianMat4 Ξ_shell z)⁻¹ a μ * (jacobianMat4 Ξ_shell z)⁻¹ b ν *
          ∑ e : Fin 4, g_W z a e * covDerivVec10_4 g_W Z_W z b e := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hswap_ba, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib,
        ← lieDerivMetric4_eq_covDerivVec10_4 hOpenU₂ hgW_symm hgW_det (hU₃_sub hz) Z_W a b,
        hKillZW z (hU₃_sub hz) a b, mul_zero]
  exact ⟨hcovVec_push, hlie_push, hKill_push⟩

private def pushCollarZ (Ξ_inv : Vec4 → Vec4) : VecField4 :=
  pullbackVec4 Ξ_inv modelShellZ4

private def pushCollarL0 (Ξ_inv : Vec4 → Vec4) (a₀ : ℝ) : VecField4 :=
  pullbackVec4 Ξ_inv (modelShellL04 a₀)

private def pushCollarRaff (Ξ_inv : Vec4 → Vec4) (a₀ : ℝ) : Vec4 → ℝ :=
  fun x => modelShellRaff4 a₀ (Ξ_inv x)

private def pushCollarRfn (Ξ_inv : Vec4 → Vec4) : Vec4 → ℝ :=
  fun x => modelShellRfn4 (Ξ_inv x)

private def pushCollarGamma (Ξ_inv : Vec4 → Vec4) (a₀ : ℝ) : Vec4 → ℝ :=
  fun x => modelShellGamma4 a₀ (Ξ_inv x)

private def pushCollarFlowZ (Ξ_shell Ξ_inv : Vec4 → Vec4) (θ : ℝ) (x : Vec4) : Vec4 :=
  Ξ_shell (modelShellFlowZ4 θ (Ξ_inv x))

private def pushCollarPsi0 (Ξ_shell : Vec4 → Vec4) (r : ℝ) (q : Vec3) : Vec4 :=
  Ξ_shell (modelShellPsi04 r q)

private def zeroSym2Field4 : Sym2Field4 :=
  fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)

/-- **Smooth Horizon Collar Construction Theorem**:
Any smooth 4D stationary pure-vacuum spacetime `(Ω, g, T, ΦT)` admitting a rotating
mean-degenerate (`⟨κ⟩ = 0`) horizon component `H ⊆ Ω` with compact `S²` cross-sections
(`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι`) admits a genuine two-sided stationary
Gaussian null collar `StationaryGaussianNullCollar4 g T ΦT Ω H` around `H`. -/
theorem exists_stationary_gnc_collar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    StationaryGaussianNullCollar4 g T ΦT Ω H := by
  rcases exists_axisymmetric_modelShellCollar hData with
    ⟨Ξ_shell, _A_aux_W, Ω_rot, a₀, r₂, C_collar, c_f, C_f, σ_sign,
     hr₂_pos, hr₂_half, ha₀, hΩ_ne, hC_pos, hcf_pos, _hcf_le, hσ_sign,
     hΞ_sm, hΞ_maps, hΞ_det, hΞ_flowT, hΞ_T, hfH_shell, hpre_H2, hbij_H2,
     hVacW, _hKillT_W, hKillZ_W, hflowT_g, hflowZ_g, hKZ_deriv, hWit⟩
  rcases exists_uniform_transition_bound_modelShellCollar
      hData.vacuum hData.smooth_T hData.smooth_fH hData.fH_stationary
      hr₂_pos hr₂_half ha₀ hΩ_ne hcf_pos hσ_sign
      hΞ_sm hΞ_maps hΞ_det hΞ_flowT hΞ_T hfH_shell hpre_H2 hbij_H2
      hVacW hflowT_g hflowZ_g hKZ_deriv hWit with
    ⟨r_b, hrb_pos, hrb_le, C_L, hCL_ge1, hbd_CL⟩
  have hinj_res := injOn_modelShellCollar_of_uniform_transition_bound
    hr₂_pos hr₂_half hrb_pos hrb_le hCL_ge1 hΞ_sm hΞ_det hpre_H2 hbij_H2 hbd_CL
  let r₃ : ℝ := min (r_b / (4 * C_L)) (r_b / 2)
  have hr₃_pos : 0 < r₃ := hinj_res.1
  have hr₃_le_r2_2 : r₃ ≤ r₂ / 2 := hinj_res.2.1
  have hr₃_le_r2 : r₃ ≤ r₂ := le_trans hr₃_le_r2_2 (half_le_self hr₂_pos.le)
  have hInj3 : InjOn Ξ_shell (modelShellCollar4 r₃) := hinj_res.2.2
  rcases exists_smooth_inverse_on_modelShellCollar
      hr₂_pos hr₃_pos hr₃_le_r2 hΞ_sm hΞ_maps hΞ_det hpre_H2 hbij_H2 hInj3 with
    ⟨Ξ_inv, hOpenUΩ, hUΩ_sub, hH_sub, _hBij3, hcd_inv, hmaps_inv,
     hleft, hright, hJ_inv, hdet_inv, hH_iff⟩
  let U₂ := modelShellCollar4 r₂
  let H₂ := modelShellHorizon4 r₂
  let U₃ := modelShellCollar4 r₃
  let U_Ω := Ξ_shell '' U₃
  let g_W := pullbackSym2_4 Ξ_shell g
  have hOpenU₂ : IsOpen U₂ := isOpen_modelShellCollar4 r₂
  have hOpenU₃ : IsOpen U₃ := isOpen_modelShellCollar4 r₃
  have hU₃_sub : U₃ ⊆ U₂ := modelShellCollar4_mono hr₃_le_r2
  have hmaps_inv2 : MapsTo Ξ_inv U_Ω U₂ := hmaps_inv.mono_right hU₃_sub
  have hg_symm_UΩ : ∀ x ∈ U_Ω, (g x).IsSymm :=
    fun x hx => (hData.vacuum.lorentzian x (hUΩ_sub hx)).isSymm
  have hg_det_UΩ : ∀ x ∈ U_Ω, (g x).det ≠ 0 :=
    fun x hx => (hData.vacuum.lorentzian x (hUΩ_sub hx)).det_neg.ne
  have hgW_symm : ∀ z ∈ U₂, (g_W z).IsSymm := fun z hz => (hVacW.lorentzian z hz).isSymm
  have hgW_det : ∀ z ∈ U₂, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  rcases pushforward_collar_calculus_part1 hOpenU₂ hOpenU₃ hOpenUΩ hU₃_sub
      hΞ_sm hΞ_det hcd_inv hmaps_inv hleft hright hJ_inv hdet_inv hgW_det with
    ⟨hg_pb, hdir_push, hgrad_push⟩

  rcases pushforward_collar_calculus_part2 hOpenU₂ hOpenUΩ hU₃_sub
      hΞ_det hcd_inv hmaps_inv2 hleft hJ_inv hdet_inv hg_pb
      hg_symm_UΩ hg_det_UΩ hVacW.smooth hgW_symm hgW_det with
    ⟨hcovVec_push, hlie_push, hKill_push⟩
  have w_Z_sm := hWit.witness.2.2.2.2.2.2.2.2.1
  have w_L0_sm := hWit.witness.2.2.2.2.2.2.2.2.2.1
  have w_raff_sm := hWit.witness.2.2.2.2.2.2.2.2.2.2.1
  have w_rfn_sm := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Γ_sm := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_H_rfn := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_H_raff := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_drfn_nz := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_grad0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Γ_bds := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_rfn_div := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_raff_T := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_raff_Z := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Γ_T := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Γ_Z := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_T_Γ := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Z_Γ := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_L0_Γ := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_grad_cubic := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_H := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_add := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_2pi := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_eff := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_ΦZ_gen := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_br_TZ := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_flows_comm := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_L0_raff := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_KL0_H := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_L0_null := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_L0_geod := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_br_L0Z := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_br_L0T := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_K_nz := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_K_null := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_K_norm := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_K_geod := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_open_OS2 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_S2_sub := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_rot_OS2 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_sm := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_U2 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_H := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_rfn_Psi0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_deriv := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_eqv := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Psi0_cov := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_KL0_Psi0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_L0_orth_Psi0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_Γ_S2 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_sec_S2 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have w_dKtan_0 := hWit.witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Z : VecField4 := pushCollarZ Ξ_inv
  let L₀ : VecField4 := pushCollarL0 Ξ_inv a₀
  let r_aff : Vec4 → ℝ := pushCollarRaff Ξ_inv a₀
  let r_fn : Vec4 → ℝ := pushCollarRfn Ξ_inv
  let Γ_DL : Vec4 → ℝ := pushCollarGamma Ξ_inv a₀
  let ΦZ : ℝ → Vec4 → Vec4 := pushCollarFlowZ Ξ_shell Ξ_inv
  let Ψ₀ : ℝ → Vec3 → Vec4 := pushCollarPsi0 Ξ_shell
  let A_aux : Sym2Field4 := zeroSym2Field4
  have hvec_push : ∀ X_W : VecField4, ∀ z ∈ U₃,
      pullbackVec4 Ξ_inv X_W (Ξ_shell z) = matAct4 (jacobianMat4 Ξ_shell z) (X_W z) :=
    fun X_W z hz => pullbackVec4_apply_image (hleft z hz) (hJ_inv z hz) (hΞ_det z (hU₃_sub hz)) X_W
  have hT_pb : ∀ x ∈ U_Ω, T x = pullbackVec4 Ξ_inv modelShellT4 x := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hvec_push modelShellT4 z hz, ← hΞ_T z (hU₃_sub hz)]
    have hd_s : DifferentiableAt ℝ Ξ_shell z :=
      contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hz))
    rw [fderiv_eq_matToCLM4_jacobianMat4 hd_s, matToCLM4_apply]
  let K_W : VecField4 := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
  have hK_sm_W : ContDiffOn ℝ (⊤ : ℕ∞) K_W U₂ :=
    contDiff_modelShellT4.contDiffOn.sub ((contDiffOn_const (c := Ω_rot)).smul w_Z_sm)
  have hK_pb : ∀ x ∈ U_Ω, T x - Ω_rot • Z x = pullbackVec4 Ξ_inv K_W x := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [Z, pushCollarZ]
    rw [hT_pb (Ξ_shell z) ⟨z, hz, rfl⟩,
        hvec_push modelShellT4 z hz, hvec_push modelShellZ4 z hz, hvec_push K_W z hz]
    ext μ; unfold K_W collarHorizonGen4 matAct4
    simp only [Fin.sum_univ_four, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_apply]; ring
  have hbilin_push : ∀ z ∈ U₃, ∀ u_W v_W : Vec4,
      bilinForm4 (g (Ξ_shell z))
        (matAct4 (jacobianMat4 Ξ_shell z) u_W)
        (matAct4 (jacobianMat4 Ξ_shell z) v_W) =
      bilinForm4 (g_W z) u_W v_W := by
    intro z _ u_W v_W
    rw [bilinForm4_matAct4_both]; rfl
  have hKillZ_Ω : ∀ x ∈ U_Ω, ∀ μ ν : Fin 4, lieDerivMetric4 Z g x μ ν = 0 :=
    hKill_push w_Z_sm hKillZ_W
  have hflowT_U3 : ∀ s : ℝ, ∀ z ∈ U₃, modelShellFlowT4 s z ∈ U₃ := by
    intro s z hz
    have hsp : spatialVec3 (modelShellFlowT4 s z) = spatialVec3 z := by
      ext i; fin_cases i <;> simp [modelShellFlowT4, spatialVec3, basisVec4, EuclideanSpace.single]
    change |shellRadius4 (modelShellFlowT4 s z) - 2| < r₃
    unfold shellRadius4; rw [hsp]; exact hz
  have hΦT_maps_UΩ : ∀ s : ℝ, MapsTo (ΦT s) U_Ω U_Ω := by
    rintro s _ ⟨z, hz, rfl⟩
    rw [← hΞ_flowT s z (hU₃_sub hz)]
    exact ⟨modelShellFlowT4 s z, hflowT_U3 s z hz, rfl⟩
  have hΞinv_ΦT : ∀ s : ℝ, ∀ x ∈ U_Ω, Ξ_inv (ΦT s x) = modelShellFlowT4 s (Ξ_inv x) := by
    rintro s _ ⟨z, hz, rfl⟩
    rw [← hΞ_flowT s z (hU₃_sub hz), hleft _ (hflowT_U3 s z hz), hleft z hz]
  have hflowZ_U3 : ∀ θ : ℝ, ∀ z ∈ U₃, modelShellFlowZ4 θ z ∈ U₃ := by
    intro θ z hz
    have hnorm : ‖rotZ3 θ (spatialVec3 z)‖ = ‖spatialVec3 z‖ := by
      have hsq : ‖rotZ3 θ (spatialVec3 z)‖ ^ 2 = ‖spatialVec3 z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZ3,
          mkVec3_zero, mkVec3_one, mkVec3_two]
        have hcs := Real.sin_sq_add_cos_sq θ
        nlinarith only [hcs, sq_nonneg (spatialVec3 z 0), sq_nonneg (spatialVec3 z 1)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    change |shellRadius4 (modelShellFlowZ4 θ z) - 2| < r₃
    unfold shellRadius4 modelShellFlowZ4
    rw [spatialVec3_mkShell4, hnorm]; exact hz
  have hΦZ_maps_UΩ : ∀ θ : ℝ, MapsTo (ΦZ θ) U_Ω U_Ω :=
    fun θ x hx => ⟨modelShellFlowZ4 θ (Ξ_inv x), hflowZ_U3 θ _ (hmaps_inv hx), rfl⟩
  have hΞinv_ΦZ : ∀ θ : ℝ, ∀ x ∈ U_Ω, Ξ_inv (ΦZ θ x) = modelShellFlowZ4 θ (Ξ_inv x) :=
    fun θ x hx => hleft _ (hflowZ_U3 θ _ (hmaps_inv hx))
  have hIoo_sub : Ioo (-r₃) r₃ ⊆ Ioo (-r₂) r₂ :=
    fun _ hr => ⟨by linarith only [hr.1, hr₃_le_r2], by linarith only [hr.2, hr₃_le_r2]⟩
  have hPsi0_maps3 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2, modelShellPsi04 r q ∈ U₃ := by
    intro r hr q hq
    change |modelShellRfn4 (modelShellPsi04 r q)| < r₃
    rw [w_rfn_Psi0 r (hIoo_sub hr) q hq]
    exact abs_lt.mpr hr
  have hdiff_Psi0_snd : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2,
      DifferentiableAt ℝ (modelShellPsi04 r) q := by
    intro r _ q hq
    exact differentiableAt_modelShellPsi04_snd r (fun h0 => by
      have h1 : (1 / 2 : ℝ) < ‖q‖ := hq.1
      rw [h0, norm_zero] at h1; norm_num at h1)
  have c09 : ContDiffOn ℝ (⊤ : ℕ∞) Z U_Ω :=
    contDiffOn_pullbackVec4 hOpenUΩ hcd_inv hmaps_inv2 hdet_inv w_Z_sm
  have c10 : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U_Ω :=
    contDiffOn_pullbackVec4 hOpenUΩ hcd_inv hmaps_inv2 hdet_inv w_L0_sm
  have c11 : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U_Ω := w_raff_sm.comp hcd_inv hmaps_inv2
  have c12 : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U_Ω := w_rfn_sm.comp hcd_inv hmaps_inv2
  have c13 : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U_Ω := w_Γ_sm.comp hcd_inv hmaps_inv2
  have c14 : H = {x ∈ U_Ω | r_fn x = 0} := by
    ext x; constructor
    · intro hxH
      have hxU : x ∈ U_Ω := hH_sub hxH
      have hzH2 : Ξ_inv x ∈ modelShellHorizon4 r₂ := (hH_iff x hxU).mp hxH
      rw [w_H_rfn] at hzH2; exact ⟨hxU, hzH2.2⟩
    · rintro ⟨hxU, hrf0⟩
      apply (hH_iff x hxU).mpr; rw [w_H_rfn]; exact ⟨hmaps_inv2 hxU, hrf0⟩
  have c15 : H = {x ∈ U_Ω | r_aff x = 0} := by
    ext x; constructor
    · intro hxH
      have hxU : x ∈ U_Ω := hH_sub hxH
      have hzH2 : Ξ_inv x ∈ modelShellHorizon4 r₂ := (hH_iff x hxU).mp hxH
      rw [w_H_raff] at hzH2; exact ⟨hxU, hzH2.2⟩
    · rintro ⟨hxU, hraf0⟩
      apply (hH_iff x hxU).mpr; rw [w_H_raff]; exact ⟨hmaps_inv2 hxU, hraf0⟩
  have c16 : ∀ x ∈ U_Ω, |r_fn x| < r₃ := fun _ hx => hmaps_inv hx
  have c17 : ∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0 := by
    intro x hxH
    have hxU : x ∈ U_Ω := hH_sub hxH
    have hzH2 : Ξ_inv x ∈ H₂ := (hH_iff x hxU).mp hxH
    rcases hxU with ⟨z, hz, rfl⟩
    rw [hleft z hz] at hzH2
    rcases w_drfn_nz z hzH2 with ⟨a, ha_nz⟩
    by_contra hall0
    have hall0' : ∀ μ : Fin 4, pderiv4 μ r_fn (Ξ_shell z) = 0 :=
      fun μ => not_ne_iff.mp (fun h => hall0 ⟨μ, h⟩)
    have hdf_Ω : DifferentiableAt ℝ r_fn (Ξ_shell z) :=
      contDiffAt_differentiableAt_top (c12.contDiffAt (hOpenUΩ.mem_nhds ⟨z, hz, rfl⟩))
    have hev_comp : (fun w => r_fn (Ξ_shell w)) =ᶠ[𝓝 z] modelShellRfn4 := by
      filter_upwards [hOpenU₃.mem_nhds hz] with w hw
      dsimp only [r_fn, pushCollarRfn]; rw [hleft w hw]
    have hpa : pderiv4 a modelShellRfn4 z =
        ∑ μ : Fin 4, jacobianMat4 Ξ_shell z μ a * pderiv4 μ r_fn (Ξ_shell z) := by
      have h1 : pderiv4 a modelShellRfn4 z = pderiv4 a (fun w => r_fn (Ξ_shell w)) z := by
        unfold pderiv4; rw [hev_comp.fderiv_eq]
      rw [h1]
      exact pderiv4_comp_vec4 hOpenU₃ (hΞ_sm.mono hU₃_sub) hz hdf_Ω a
    rw [hpa] at ha_nz
    simp_rw [hall0', mul_zero, Finset.sum_const_zero] at ha_nz
    exact ha_nz rfl
  have c18 : ∀ x ∈ H, gradNormSq4 g r_fn x = 0 := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) ⟨z, hz, rfl⟩).mp hxH; rwa [hleft z hz] at h
    dsimp only [r_fn]; unfold pushCollarRfn; rw [hgrad_push w_rfn_sm z hz]; exact w_grad0 z hzH2
  have c19 : ∀ x ∈ U_Ω, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2 :=
    fun x hx => w_Γ_bds (Ξ_inv x) (hmaps_inv2 hx)
  have c20 : ∀ x ∈ U_Ω, r_fn x = r_aff x / Γ_DL x :=
    fun x hx => w_rfn_div (Ξ_inv x) (hmaps_inv2 hx)
  have c21 : ∀ s : ℝ, ∀ x ∈ U_Ω, r_aff (ΦT s x) = r_aff x := by
    intro s x hx; dsimp only [r_aff, pushCollarRaff]; rw [hΞinv_ΦT s x hx]; exact w_raff_T s _ (hmaps_inv2 hx)
  have c22 : ∀ θ : ℝ, ∀ x ∈ U_Ω, r_aff (ΦZ θ x) = r_aff x := by
    intro θ x hx; dsimp only [r_aff, pushCollarRaff]; rw [hΞinv_ΦZ θ x hx]; exact w_raff_Z θ _ (hmaps_inv2 hx)
  have c23 : ∀ s : ℝ, ∀ x ∈ U_Ω, Γ_DL (ΦT s x) = Γ_DL x := by
    intro s x hx; dsimp only [Γ_DL, pushCollarGamma]; rw [hΞinv_ΦT s x hx]; exact w_Γ_T s _ (hmaps_inv2 hx)
  have c24 : ∀ θ : ℝ, ∀ x ∈ U_Ω, Γ_DL (ΦZ θ x) = Γ_DL x := by
    intro θ x hx; dsimp only [Γ_DL, pushCollarGamma]; rw [hΞinv_ΦZ θ x hx]; exact w_Γ_Z θ _ (hmaps_inv2 hx)
  have c25 : ∀ x ∈ U_Ω, ∑ μ : Fin 4, T x μ * pderiv4 μ Γ_DL x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [Γ_DL]; unfold pushCollarGamma
    rw [hT_pb (Ξ_shell z) ⟨z, hz, rfl⟩, hvec_push modelShellT4 z hz,
        hdir_push w_Γ_sm modelShellT4 z hz]
    exact w_T_Γ z (hU₃_sub hz)
  have c26 : ∀ x ∈ U_Ω, ∑ μ : Fin 4, Z x μ * pderiv4 μ Γ_DL x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [Z, pushCollarZ, Γ_DL]; unfold pushCollarGamma
    rw [hvec_push modelShellZ4 z hz, hdir_push w_Γ_sm modelShellZ4 z hz]
    exact w_Z_Γ z (hU₃_sub hz)
  have c27 : ∀ x ∈ U_Ω, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [L₀, pushCollarL0, Γ_DL]; unfold pushCollarGamma
    rw [hvec_push (modelShellL04 a₀) z hz, hdir_push w_Γ_sm (modelShellL04 a₀) z hz]
    exact w_L0_Γ z (hU₃_sub hz)
  have c28 : ∀ x ∈ U_Ω, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤
      C_collar * |r_fn x| ^ 3 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [Γ_DL, pushCollarGamma, r_fn]; unfold pushCollarRfn
    rw [hleft z hz, hgrad_push w_rfn_sm z hz]
    exact w_grad_cubic z (hU₃_sub hz)
  have c29 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) (Set.univ ×ˢ U_Ω) := by
    have hinner : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => modelShellFlowZ4 p.1 (Ξ_inv p.2)) (Set.univ ×ˢ U_Ω) :=
      contDiff_modelShellFlowZ4.contDiffOn.comp
        (contDiffOn_fst.prodMk (hcd_inv.comp contDiffOn_snd (fun _ hp => hp.2)))
        (mapsTo_univ _ _)
    exact (hΞ_sm.mono hU₃_sub).comp hinner (fun p hp => hflowZ_U3 p.1 _ (hmaps_inv hp.2))
  have c31 : ∀ θ : ℝ, MapsTo (ΦZ θ) H H := by
    intro θ x hxH
    exact hbij_H2.mapsTo (w_ΦZ_H θ ((hH_iff x (hH_sub hxH)).mp hxH))
  have c32 : ∀ x ∈ U_Ω, ΦZ 0 x = x := by
    intro x hx; dsimp only [ΦZ, pushCollarFlowZ]; rw [w_ΦZ_0 _ (hmaps_inv2 hx), hright x hx]
  have c33 : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U_Ω, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x) := by
    intro θ₁ θ₂ x hx; dsimp only [ΦZ, pushCollarFlowZ]
    rw [hleft _ (hflowZ_U3 θ₂ _ (hmaps_inv hx)), w_ΦZ_add θ₁ θ₂ _ (hmaps_inv2 hx)]
  have c34 : ∀ x ∈ U_Ω, ΦZ (2 * Real.pi) x = x := by
    intro x hx; dsimp only [ΦZ, pushCollarFlowZ]; rw [w_ΦZ_2pi _ (hmaps_inv2 hx), hright x hx]
  have c35 : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x := by
    intro θ hθ
    rcases w_ΦZ_eff θ hθ with ⟨z, hzH2, hne⟩
    have hH2_eq_H3 : modelShellHorizon4 r₂ = modelShellHorizon4 r₃ := by
      rw [modelShellHorizon4_eq r₂ hr₂_pos, modelShellHorizon4_eq r₃ hr₃_pos]
    have hz3 : z ∈ U₃ := by
      have hzH3 : z ∈ modelShellHorizon4 r₃ := by rwa [← hH2_eq_H3]
      exact hzH3.1
    refine ⟨Ξ_shell z, hbij_H2.mapsTo hzH2, ?_⟩
    intro heq; dsimp only [ΦZ, pushCollarFlowZ] at heq; rw [hleft z hz3] at heq
    have h1 := congr_arg Ξ_inv heq
    rw [hleft _ (hflowZ_U3 θ z hz3), hleft z hz3] at h1
    exact hne h1
  have c36 : ∀ x ∈ U_Ω, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0 := by
    rintro _ ⟨z, hz, rfl⟩ σ
    have hd_fl : HasDerivAt (fun θ => modelShellFlowZ4 θ z) (modelShellZ4 z) 0 := by
      have hfn : (fun θ => modelShellFlowZ4 θ z) =
          fun θ => ∑ a : Fin 4, (modelShellFlowZ4 θ z a) • basisVec4 a :=
        funext fun θ => vec4_eq_sum_basis (modelShellFlowZ4 θ z)
      have hvec : modelShellZ4 z = ∑ a : Fin 4, (modelShellZ4 z a) • basisVec4 a :=
        vec4_eq_sum_basis (modelShellZ4 z)
      rw [hfn, hvec]
      exact HasDerivAt.fun_sum fun a _ => (w_ΦZ_gen z (hU₃_sub hz) a).smul_const (basisVec4 a)
    have hd_Ξ : HasFDerivAt Ξ_shell (matToCLM4 (jacobianMat4 Ξ_shell z)) z := by
      have hda : DifferentiableAt ℝ Ξ_shell z :=
        contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hz))
      rw [← fderiv_eq_matToCLM4_jacobianMat4 hda]; exact hda.hasFDerivAt
    have hd_Ξ' : HasFDerivAt Ξ_shell (matToCLM4 (jacobianMat4 Ξ_shell z))
        (modelShellFlowZ4 0 z) := by rwa [w_ΦZ_0 z (hU₃_sub hz)]
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) σ
    have hd_Ξ_fl : HasDerivAt (fun θ => Ξ_shell (modelShellFlowZ4 θ z))
        (matToCLM4 (jacobianMat4 Ξ_shell z) (modelShellZ4 z)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 hd_Ξ' hd_fl
    have hd_comp : HasDerivAt (fun θ => pr (Ξ_shell (modelShellFlowZ4 θ z)))
        (pr (matToCLM4 (jacobianMat4 Ξ_shell z) (modelShellZ4 z))) 0 :=
      (pr.hasFDerivAt (x := Ξ_shell (modelShellFlowZ4 0 z))).comp_hasDerivAt 0 hd_Ξ_fl
    have hval : pr (matToCLM4 (jacobianMat4 Ξ_shell z) (modelShellZ4 z)) = Z (Ξ_shell z) σ := by
      dsimp only [pr, Z, pushCollarZ]; rw [matToCLM4_apply, hvec_push modelShellZ4 z hz]; rfl
    dsimp only [ΦZ, pushCollarFlowZ]; rw [hleft z hz]; rwa [hval] at hd_comp
  have c37 : ∀ x ∈ U_Ω, lieBracket4 T Z x = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hevT : T =ᶠ[𝓝 (Ξ_shell z)] pullbackVec4 Ξ_inv modelShellT4 := by
      filter_upwards [hOpenUΩ.mem_nhds ⟨z, hz, rfl⟩] with y hy using hT_pb y hy
    dsimp only [Z, pushCollarZ]
    rw [lieBracket4_congr_nhds hevT Filter.EventuallyEq.rfl,
        hlie_push contDiff_modelShellT4.contDiffOn w_Z_sm z hz, w_br_TZ z (hU₃_sub hz)]
    exact matAct4_apply_zero _
  have c38 : ∀ s θ : ℝ, ∀ x ∈ U_Ω, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x) := by
    rintro s θ _ ⟨z, hz, rfl⟩; dsimp only [ΦZ, pushCollarFlowZ]
    rw [hleft z hz, ← hΞ_flowT s _ (hU₃_sub (hflowZ_U3 θ z hz)),
        ← hΞ_flowT s z (hU₃_sub hz), hleft _ (hflowT_U3 s z hz),
        w_flows_comm s θ z (hU₃_sub hz)]
  have c39 : ∀ x ∈ U_Ω, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [L₀, pushCollarL0, r_aff]; unfold pushCollarRaff
    rw [hvec_push (modelShellL04 a₀) z hz, hdir_push w_raff_sm (modelShellL04 a₀) z hz]
    exact w_L0_raff z (hU₃_sub hz)
  have c40 : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1 := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) ⟨z, hz, rfl⟩).mp hxH; rwa [hleft z hz] at h
    dsimp only [L₀, pushCollarL0]
    rw [hK_pb (Ξ_shell z) ⟨z, hz, rfl⟩,
        hvec_push K_W z hz, hvec_push (modelShellL04 a₀) z hz, hbilin_push z hz]
    exact w_KL0_H z hzH2
  have c41 : ∀ x ∈ U_Ω, quadForm4 (g x) (L₀ x) = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [L₀, pushCollarL0]; unfold quadForm4
    rw [hvec_push (modelShellL04 a₀) z hz, hbilin_push z hz]
    exact w_L0_null z (hU₃_sub hz)
  have c42 : ∀ x ∈ U_Ω, covDerivVec4 g L₀ L₀ x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [L₀, pushCollarL0]
    rw [hcovVec_push w_L0_sm z hz, w_L0_geod z (hU₃_sub hz)]
    exact matAct4_apply_zero _
  have c43 : ∀ x ∈ U_Ω, lieBracket4 L₀ Z x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [L₀, pushCollarL0, Z, pushCollarZ]
    rw [hlie_push w_L0_sm w_Z_sm z hz, w_br_L0Z z (hU₃_sub hz)]
    exact matAct4_apply_zero _
  have c44 : ∀ x ∈ U_Ω, lieBracket4 L₀ T x = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hevT : T =ᶠ[𝓝 (Ξ_shell z)] pullbackVec4 Ξ_inv modelShellT4 := by
      filter_upwards [hOpenUΩ.mem_nhds ⟨z, hz, rfl⟩] with y hy using hT_pb y hy
    dsimp only [L₀, pushCollarL0]
    rw [lieBracket4_congr_nhds Filter.EventuallyEq.rfl hevT,
        hlie_push w_L0_sm contDiff_modelShellT4.contDiffOn z hz, w_br_L0T z (hU₃_sub hz)]
    exact matAct4_apply_zero _
  have c45 : ∀ x ∈ U_Ω, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0 := by
    intro x hx ν; simp_rw [hKillZ_Ω x hx, mul_zero, Finset.sum_const_zero]
  have c46 : ∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0 := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) ⟨z, hz, rfl⟩).mp hxH; rwa [hleft z hz] at h
    rw [hK_pb (Ξ_shell z) ⟨z, hz, rfl⟩, hvec_push K_W z hz]
    intro h0
    have h1 := congr_arg (matAct4 (jacobianMat4 Ξ_shell z)⁻¹) h0
    have h0_act : matAct4 (jacobianMat4 Ξ_shell z)⁻¹ 0 = 0 := matAct4_apply_zero _
    rw [← matAct4_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hΞ_det z (hU₃_sub hz))),
        matAct4_one, h0_act] at h1
    exact w_K_nz z hzH2 h1
  have c47 : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0 := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) ⟨z, hz, rfl⟩).mp hxH; rwa [hleft z hz] at h
    unfold quadForm4
    rw [hK_pb (Ξ_shell z) ⟨z, hz, rfl⟩, hvec_push K_W z hz, hbilin_push z hz]
    exact w_K_null z hzH2
  have c48 : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) hx).mp hxH; rwa [hleft z hz] at h
    rcases w_K_norm z hzH2 with ⟨α, hα_nz, hα_eq⟩
    refine ⟨α, hα_nz, fun ν => ?_⟩
    rw [hK_pb (Ξ_shell z) hx, hvec_push K_W z hz]
    exact pushforward_collar_calculus_part1b hOpenU₂ hOpenUΩ hU₃_sub hΞ_det hcd_inv hleft hJ_inv hg_pb w_rfn_sm K_W α hz hα_eq ν
  have c49 : ∀ x ∈ H,
      covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0 := by
    intro x hxH
    rcases hH_sub hxH with ⟨z, hz, rfl⟩
    have hx : Ξ_shell z ∈ U_Ω := ⟨z, hz, rfl⟩
    have hzH2 : z ∈ H₂ := by
      have h := (hH_iff (Ξ_shell z) hx).mp hxH; rwa [hleft z hz] at h
    have hevK : (fun y => T y - Ω_rot • Z y) =ᶠ[𝓝 (Ξ_shell z)] pullbackVec4 Ξ_inv K_W := by
      filter_upwards [hOpenUΩ.mem_nhds hx] with y hy using hK_pb y hy
    rw [covDerivVec4_congr_nhds g (hK_pb (Ξ_shell z) hx) hevK, hcovVec_push hK_sm_W z hz]
    have hk_def : K_W = (fun u => modelShellT4 u - Ω_rot • modelShellZ4 u) := rfl
    rw [hk_def, w_K_geod z hzH2]; exact matAct4_apply_zero _
  have c50 : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0 :=
    fun m x hxH μ ν => iterLieScalar4_zero_of_eqOn_open hOpenUΩ L₀
      (fun y hy => hKillZ_Ω y hy μ ν) m x (hH_sub hxH)
  have c54 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₃) r₃ ×ˢ shellO_S2) :=
    (hΞ_sm.mono hU₃_sub).comp (w_Psi0_sm.mono (Set.prod_mono hIoo_sub Subset.rfl))
      (fun p hp => hPsi0_maps3 p.1 hp.1 p.2 hp.2)
  have c55 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2, Ψ₀ r q ∈ U_Ω :=
    fun r hr q hq => ⟨modelShellPsi04 r q, hPsi0_maps3 r hr q hq, rfl⟩
  have c56 : ∀ q ∈ shellO_S2, Ψ₀ 0 q ∈ H :=
    fun q hq => hbij_H2.mapsTo (w_Psi0_H q hq)
  have c57 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2, r_fn (Ψ₀ r q) = r := by
    intro r hr q hq; dsimp only [r_fn, pushCollarRfn, Ψ₀, pushCollarPsi0]
    rw [hleft _ (hPsi0_maps3 r hr q hq)]; exact w_rfn_Psi0 r (hIoo_sub hr) q hq
  have c58 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r := by
    intro r hr q hq
    have hz0 : modelShellPsi04 0 q ∈ U₃ :=
      hPsi0_maps3 0 ⟨neg_lt_zero.mpr hr₃_pos, hr₃_pos⟩ q hq
    have hzr : modelShellPsi04 r q ∈ U₃ := hPsi0_maps3 r hr q hq
    have hd_Ξ : HasFDerivAt Ξ_shell
        (matToCLM4 (jacobianMat4 Ξ_shell (modelShellPsi04 r q))) (modelShellPsi04 r q) := by
      have hda : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 r q) :=
        contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hzr))
      rw [← fderiv_eq_matToCLM4_jacobianMat4 hda]; exact hda.hasFDerivAt
    have hd_c := hd_Ξ.comp_hasDerivAt r (w_Psi0_deriv r (hIoo_sub hr) q hq)
    have hv_eq : matToCLM4 (jacobianMat4 Ξ_shell (modelShellPsi04 r q))
        (modelShellGamma4 a₀ (modelShellPsi04 0 q) • modelShellL04 a₀ (modelShellPsi04 r q)) =
        Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q) := by
      rw [map_smul, matToCLM4_apply]; dsimp only [Γ_DL, pushCollarGamma, L₀, pushCollarL0, Ψ₀, pushCollarPsi0]
      rw [hleft _ hz0, hvec_push (modelShellL04 a₀) _ hzr]
    rwa [hv_eq] at hd_c
  have c59 : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q) := by
    intro θ r hr q hq; dsimp only [ΦZ, pushCollarFlowZ, Ψ₀, pushCollarPsi0]
    rw [hleft _ (hPsi0_maps3 r hr q hq), w_Psi0_eqv θ r (hIoo_sub hr) q hq]
  have c60 : ∀ x ∈ U_Ω, ∃ v : ℝ, ∃ q ∈ unitSphere2, ΦT v (Ψ₀ (r_fn x) q) = x := by
    rintro _ ⟨z, hz, rfl⟩
    rcases w_Psi0_cov z (hU₃_sub hz) with ⟨v, q, hq, hvq⟩
    refine ⟨v, q, hq, ?_⟩; dsimp only [r_fn, pushCollarRfn, Ψ₀, pushCollarPsi0]; rw [hleft z hz]
    have hrf_mem : modelShellRfn4 z ∈ Ioo (-r₂) r₂ := abs_lt.mp (lt_of_lt_of_le hz hr₃_le_r2)
    rw [← hΞ_flowT v _ (w_Psi0_U2 _ hrf_mem q (w_S2_sub hq)), hvq]
  have c61 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1 := by
    intro r hr q hq
    have hzr : modelShellPsi04 r q ∈ U₃ := hPsi0_maps3 r hr q hq
    change bilinForm4 (g (Ξ_shell (modelShellPsi04 r q)))
      (T (Ξ_shell (modelShellPsi04 r q)) - Ω_rot • Z (Ξ_shell (modelShellPsi04 r q)))
      (L₀ (Ξ_shell (modelShellPsi04 r q))) = 1
    dsimp only [L₀, pushCollarL0]
    rw [hK_pb _ ⟨_, hzr, rfl⟩, hvec_push K_W _ hzr,
        hvec_push (modelShellL04 a₀) _ hzr, hbilin_push _ hzr]
    exact w_KL0_Psi0 r (hIoo_sub hr) q hq
  have c62 : ∀ r ∈ Ioo (-r₃) r₃, ∀ q ∈ shellO_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0 := by
    intro r hr q hq u hqu
    have hzr : modelShellPsi04 r q ∈ U₃ := hPsi0_maps3 r hr q hq
    have hd_Ψq : DifferentiableAt ℝ (modelShellPsi04 r) q := hdiff_Psi0_snd r hr q hq
    have hd_Ξ : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 r q) :=
      contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hzr))
    have hfd_c : fderiv ℝ (Ψ₀ r) q u =
        matAct4 (jacobianMat4 Ξ_shell (modelShellPsi04 r q)) (fderiv ℝ (modelShellPsi04 r) q u) := by
      change fderiv ℝ (Ξ_shell ∘ modelShellPsi04 r) q u = _
      rw [(hd_Ξ.hasFDerivAt.comp q hd_Ψq.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply,
          fderiv_eq_matToCLM4_jacobianMat4 hd_Ξ, matToCLM4_apply]
    rw [hfd_c]; dsimp only [Ψ₀, pushCollarPsi0, L₀, pushCollarL0]
    rw [hvec_push (modelShellL04 a₀) _ hzr, hbilin_push _ hzr]
    exact w_L0_orth_Psi0 r (hIoo_sub hr) q hq u hqu
  have c63 : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2) := by
    intro q hq
    have hz0 : modelShellPsi04 0 q ∈ U₃ :=
      hPsi0_maps3 0 ⟨neg_lt_zero.mpr hr₃_pos, hr₃_pos⟩ q (w_S2_sub hq)
    dsimp only [Γ_DL, pushCollarGamma, Ψ₀, pushCollarPsi0]; rw [hleft _ hz0]; exact w_Γ_S2 q hq
  have c64 : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0) := by
    intro q hq u w hqu hqw
    have hq_O : q ∈ shellO_S2 := w_S2_sub hq
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₃) r₃ := ⟨neg_lt_zero.mpr hr₃_pos, hr₃_pos⟩
    have hz0 : modelShellPsi04 0 q ∈ U₃ := hPsi0_maps3 0 h0_Ioo q hq_O
    have hd_Ψq : DifferentiableAt ℝ (modelShellPsi04 0) q := hdiff_Psi0_snd 0 h0_Ioo q hq_O
    have hd_Ξ : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 0 q) :=
      contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hz0))
    have hfd_c : ∀ v : Vec3, fderiv ℝ (Ψ₀ 0) q v =
        matAct4 (jacobianMat4 Ξ_shell (modelShellPsi04 0 q)) (fderiv ℝ (modelShellPsi04 0) q v) := by
      intro v; change fderiv ℝ (Ξ_shell ∘ modelShellPsi04 0) q v = _
      rw [(hd_Ξ.hasFDerivAt.comp q hd_Ψq.hasFDerivAt).fderiv,
          ContinuousLinearMap.comp_apply,
          fderiv_eq_matToCLM4_jacobianMat4 hd_Ξ, matToCLM4_apply]
    rw [hfd_c u, hfd_c w]; dsimp only [Ψ₀, pushCollarPsi0]; rw [hbilin_push _ hz0]
    exact w_sec_S2 q hq u w hqu hqw
  have c65 : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0 := by
    intro q hq u hqu hmer
    have hq_O : q ∈ shellO_S2 := w_S2_sub hq
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₃) r₃ := ⟨neg_lt_zero.mpr hr₃_pos, hr₃_pos⟩
    have hev : (fun r => bilinForm4 (g (Ψ₀ r q))
        (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u)) =ᶠ[𝓝 0]
        (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
          (fderiv ℝ (modelShellPsi04 r) q u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with r hr
      have hzr : modelShellPsi04 r q ∈ U₃ := hPsi0_maps3 r hr q hq_O
      have hd_Ψq : DifferentiableAt ℝ (modelShellPsi04 r) q := hdiff_Psi0_snd r hr q hq_O
      have hd_Ξ : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 r q) :=
        contDiffAt_differentiableAt_top ((hΞ_sm.mono hU₃_sub).contDiffAt (hOpenU₃.mem_nhds hzr))
      have hfd_c : fderiv ℝ (Ψ₀ r) q u =
          matAct4 (jacobianMat4 Ξ_shell (modelShellPsi04 r q)) (fderiv ℝ (modelShellPsi04 r) q u) := by
        change fderiv ℝ (Ξ_shell ∘ modelShellPsi04 r) q u = _
        rw [(hd_Ξ.hasFDerivAt.comp q hd_Ψq.hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply,
            fderiv_eq_matToCLM4_jacobianMat4 hd_Ξ, matToCLM4_apply]
      have hK_eq : collarHorizonGen4 T Z Ω_rot (Ψ₀ r q) =
          matAct4 (jacobianMat4 Ξ_shell (modelShellPsi04 r q))
            (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q)) := by
        change T (Ξ_shell (modelShellPsi04 r q)) - Ω_rot • Z (Ξ_shell (modelShellPsi04 r q)) = _
        rw [hK_pb _ ⟨_, hzr, rfl⟩, hvec_push K_W _ hzr]
      rw [hfd_c, hK_eq]; dsimp only [Ψ₀, pushCollarPsi0]; exact hbilin_push _ hzr _ _
    exact (w_dKtan_0 q hq u hqu hmer).congr_of_eventuallyEq hev
  have c66 : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U_Ω :=
    fun _ _ => contDiffOn_const
  have c67 : ∀ z ∈ U_Ω, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0 := by
    intro _ _ _ _; dsimp only [A_aux, zeroSym2Field4]; simp
  have c68 : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0 := by
    intro _ _ _ _; dsimp only [A_aux, zeroSym2Field4]; simp
  have c69 : ∀ s : ℝ, ∀ x ∈ U_Ω, ∀ μ ν : Fin 4,
      pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν := by
    intro _ _ _ _ _; unfold pullbackSym2_4; dsimp only [A_aux, zeroSym2Field4]; rw [Matrix.mul_zero, Matrix.zero_mul]
  have c70 : ∀ z ∈ U_Ω, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ) := by
    intro z hz ν τ
    have hA0 : ∀ w : Vec4, ∀ a b : Fin 4, A_aux w a b = 0 := fun _ _ _ => rfl
    have hcov0 : ∀ μ : Fin 4, covDerivSym2_4 g A_aux z μ ν τ = 0 := by
      intro μ; unfold covDerivSym2_4 pderiv4; simp_rw [hA0]; simp
    simp_rw [hcov0, mul_zero, Finset.sum_const_zero, hKillZ_Ω z hz, mul_zero,
      Finset.sum_const_zero, sub_self]
  have hWitness : StationaryGaussianNullCollarWitness4 g T ΦT Ω H U_Ω Z L₀ ΦZ
      r_aff r_fn Γ_DL A_aux Ψ₀ shellO_S2 Ω_rot a₀ r₃ C_collar :=
    StationaryGaussianNullCollarWitness4.mk (And.intro hOpenUΩ (And.intro hUΩ_sub (And.intro hH_sub (And.intro hΩ_ne (And.intro ha₀ (And.intro hr₃_pos (And.intro hC_pos (And.intro hΦT_maps_UΩ (And.intro c09 (And.intro c10 (And.intro c11 (And.intro c12 (And.intro c13 (And.intro c14 (And.intro c15 (And.intro c16 (And.intro c17 (And.intro c18 (And.intro c19 (And.intro c20 (And.intro c21 (And.intro c22 (And.intro c23 (And.intro c24 (And.intro c25 (And.intro c26 (And.intro c27 (And.intro c28 (And.intro c29 (And.intro hΦZ_maps_UΩ (And.intro c31 (And.intro c32 (And.intro c33 (And.intro c34 (And.intro c35 (And.intro c36 (And.intro c37 (And.intro c38 (And.intro c39 (And.intro c40 (And.intro c41 (And.intro c42 (And.intro c43 (And.intro c44 (And.intro c45 (And.intro c46 (And.intro c47 (And.intro c48 (And.intro c49 (And.intro c50 (And.intro w_open_OS2 (And.intro w_S2_sub (And.intro w_rot_OS2 (And.intro c54 (And.intro c55 (And.intro c56 (And.intro c57 (And.intro c58 (And.intro c59 (And.intro c60 (And.intro c61 (And.intro c62 (And.intro c63 (And.intro c64 (And.intro c65 (And.intro c66 (And.intro c67 (And.intro c68 (And.intro c69 (c70))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact hWitness.toStationaryGaussianNullCollar4

end TruthMines.Results.RotatingDegenerateHawkingRigidity
