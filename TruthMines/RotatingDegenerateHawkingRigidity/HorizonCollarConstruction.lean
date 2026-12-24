module

public import TruthMines.RotatingDegenerateHawkingRigidity.HorizonModelCollar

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

namespace TruthMines.RotatingDegenerateHawkingRigidity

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
private lemma differentiableAt_modelShellPsi04_snd (r : ℝ) {q : Vec3} (hq_ne : q ≠ 0) :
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
private lemma modelShell_horizon_rainich_eval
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
private lemma modelShell_rainich_collar_calibration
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


end TruthMines.RotatingDegenerateHawkingRigidity
