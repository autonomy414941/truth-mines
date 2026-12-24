module

public import TruthMines.RotatingDegenerateHawkingRigidity.HorizonModelShell
public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarWaveClosure

/-!
# Axisymmetric Model Shell Collar Witness and Subcollar Killing Closure

Given a smooth (`C^∞`) 4D stationary pure-vacuum rotating mean-degenerate (`⟨κ⟩ = 0`) horizon
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι`, this module verifies the complete
`StationaryGaussianNullCollarWitness4` package on a calibrated model shell collar
`(modelShellCollar4 r_col, g_W)` (`g_W = pullbackSym2_4 Ξ_shell g`) and applies
`subcollar_killing_of_vacuum_stationary_collar_witness` to conclude genuine `C^∞` axial Killing
symmetry `IsKillingField4 modelShellZ4 g_W (modelShellCollar4 r₂)` and exact `S¹` flow isometry
`pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z` on a subcollar `modelShellCollar4 r₂`
(`0 < r₂ ≤ r_col`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace TruthMines.RotatingDegenerateHawkingRigidity

open Filter Set Topology
open scoped Matrix Topology

private lemma forall_fin4_mc {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma basisVec4_coord_mc (b c : Fin 4) :
    (basisVec4 b) c = if c = b then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [basisVec4, EuclideanSpace.single]

private lemma add_smul_basisVec4_coord_mc (w : Vec4) (b c : Fin 4) (t : ℝ) :
    (w + t • basisVec4 b) c = w c + (if c = b then t else 0) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_coord_mc,
    mul_ite, mul_one, mul_zero]

private lemma pderiv4_add_mc {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (a : Fin 4) :
    pderiv4 a (fun w => f₁ w + f₂ w) z = pderiv4 a f₁ z + pderiv4 a f₂ z := by
  unfold pderiv4
  rw [(h₁.hasFDerivAt.fun_add h₂.hasFDerivAt).fderiv, add_apply]

/-! ### 1. Jacobian Chain Rule, Pullback Composition, and Non-Pole Chart Factorization -/

/-- Pointwise chain rule `jacobianMat4 (F ∘ G) x = jacobianMat4 F (G x) * jacobianMat4 G x`. -/
lemma jacobianMat4_comp_eq {F G : Vec4 → Vec4} {x : Vec4}
    (hdG : DifferentiableAt ℝ G x) (hdF : DifferentiableAt ℝ F (G x)) :
    jacobianMat4 (F ∘ G) x = jacobianMat4 F (G x) * jacobianMat4 G x := by
  have hcoord : ∀ (H : Vec4 → Vec4) (y : Vec4), DifferentiableAt ℝ H y →
      ∀ a b : Fin 4, jacobianMat4 H y a b = (fderiv ℝ H y (basisVec4 b)) a := by
    intro H y hdH a b
    let pr : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
    have hc : HasFDerivAt (fun w => pr (H w)) (pr.comp (fderiv ℝ H y)) y :=
      pr.hasFDerivAt.comp y hdH.hasFDerivAt
    change fderiv ℝ (fun w => pr (H w)) y (basisVec4 b) = pr (fderiv ℝ H y (basisVec4 b))
    rw [hc.fderiv]; rfl
  have hdFG : DifferentiableAt ℝ (F ∘ G) x := hdF.comp x hdG
  have hfd : fderiv ℝ (F ∘ G) x = (fderiv ℝ F (G x)).comp (fderiv ℝ G x) :=
    (hdF.hasFDerivAt.comp x hdG.hasFDerivAt).fderiv
  ext a b
  rw [hcoord (F ∘ G) x hdFG a b, hfd, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  simp_rw [hcoord F (G x) hdF, hcoord G x hdG]
  have hvec : fderiv ℝ G x (basisVec4 b) =
      ∑ k : Fin 4, ((fderiv ℝ G x (basisVec4 b)) k) • basisVec4 k := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_four, basisVec4]
  conv_lhs => rw [hvec]
  rw [map_sum]
  simp only [Fin.sum_univ_four, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Local eventual-equality invariance of `jacobianMat4`. -/
lemma jacobianMat4_congr_eventuallyEq {F₁ F₂ : Vec4 → Vec4} {x : Vec4}
    (hev : F₁ =ᶠ[𝓝 x] F₂) :
    jacobianMat4 F₁ x = jacobianMat4 F₂ x := by
  ext a b
  have hev_a : (fun w => F₁ w a) =ᶠ[𝓝 x] (fun w => F₂ w a) :=
    hev.mono fun w hw => congr_arg (fun v : Vec4 => v a) hw
  unfold jacobianMat4 pderiv4
  rw [hev_a.fderiv_eq]

/-- Composition law `pullbackSym2_4 G (pullbackSym2_4 F g) x = pullbackSym2_4 (F ∘ G) g x`. -/
lemma pullbackSym2_4_comp_eq {F G : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hdG : DifferentiableAt ℝ G x) (hdF : DifferentiableAt ℝ F (G x)) :
    pullbackSym2_4 G (pullbackSym2_4 F g) x = pullbackSym2_4 (F ∘ G) g x := by
  unfold pullbackSym2_4
  rw [Function.comp_apply, jacobianMat4_comp_eq hdG hdF, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Local eventual-equality invariance of `pullbackSym2_4`. -/
lemma pullbackSym2_4_congr_eventuallyEq {F₁ F₂ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hev : F₁ =ᶠ[𝓝 x] F₂) :
    pullbackSym2_4 F₁ g x = pullbackSym2_4 F₂ g x := by
  unfold pullbackSym2_4
  rw [jacobianMat4_congr_eventuallyEq hev, hev.self_of_nhds]

/-- On `modelNonpoleBox4 r₁`, the chart factorization `Ξ_shell ∘ modelNonpoleChart4 =
Ξ_aff ∘ modelToAffineChart4 a₀ Ω_rot` implies:
1. `pullbackSym2_4 modelNonpoleChart4 (pullbackSym2_4 Ξ_shell g) w =
   pullbackSym2_4 (modelToAffineChart4 a₀ Ω_rot) (pullbackSym2_4 Ξ_aff g) w`,
2. `modelToAffineChart4 a₀ Ω_rot w ∈ affineGncRegSet4 (pullbackSym2_4 Ξ_aff g) Ξ_aff r_aff0`, and
3. `(G_aff (modelToAffineChart4 a₀ Ω_rot w))⁻¹ = boostedGncInvMat4 1 1 ...`. -/
lemma modelNonpole_pullback_factorization_and_reg
    {g : Sym2Field4} {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0) :
    let G_aff := pullbackSym2_4 Ξ_aff g
    let g_W := pullbackSym2_4 Ξ_shell g
    let τ := modelToAffineChart4 a₀ Ω_rot
    ∀ w ∈ modelNonpoleBox4 r₁,
      pullbackSym2_4 modelNonpoleChart4 g_W w = pullbackSym2_4 τ G_aff w ∧
      τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 ∧
      (G_aff (τ w))⁻¹ =
        boostedGncInvMat4 1 1
          (G_aff (τ w) 0 0) (G_aff (τ w) 0 2) (G_aff (τ w) 0 3)
          (G_aff (τ w) 2 2) (G_aff (τ w) 2 3) (G_aff (τ w) 3 3) := by
  intro G_aff g_W τ w hw
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h1 : 2 * a₀ ^ 2 * r₁ ≤ 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left hr₁_fn (by positivity)
    have h2 : 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) = (2 / 3 : ℝ) * r_aff0 := by
      field_simp [ha₀.ne']
    have hr0_nn : 0 ≤ r_aff0 := by
      have h3 : 0 < r_aff0 / (3 * a₀ ^ 2) * (3 * a₀ ^ 2) :=
        mul_pos (lt_of_lt_of_le hr₁_pos hr₁_fn) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      exact h3.le
    linarith
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  have hz_U : modelNonpoleChart4 w ∈ modelShellCollar4 r₁ := hnp.2.1 hw
  have hza_box : τ w ∈ affineGncBox4 r_aff0 := hτ.2.1 hw
  have hd_χ : DifferentiableAt ℝ modelNonpoleChart4 w :=
    (hnp.1.contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
  have hd_Ξs : DifferentiableAt ℝ Ξ_shell (modelNonpoleChart4 w) :=
    (hΞs_sm.contDiffAt (hOpenU.mem_nhds hz_U)).differentiableAt (by simp)
  have hd_τ : DifferentiableAt ℝ τ w :=
    (hτ.1.differentiable (by simp)).differentiableAt
  have hd_Ξa : DifferentiableAt ℝ Ξ_aff (τ w) :=
    (hΞa_sm.contDiffAt (hOpenBox.mem_nhds hza_box)).differentiableAt (by simp)
  have hev_fact : (Ξ_shell ∘ modelNonpoleChart4) =ᶠ[𝓝 w] (Ξ_aff ∘ τ) := by
    filter_upwards [hOpenB.mem_nhds hw] with u hu using hfact u hu
  have hpb_eq : pullbackSym2_4 modelNonpoleChart4 g_W w = pullbackSym2_4 τ G_aff w := by
    rw [pullbackSym2_4_comp_eq hd_χ hd_Ξs, pullbackSym2_4_comp_eq hd_τ hd_Ξa]
    exact pullbackSym2_4_congr_eventuallyEq hev_fact
  have hJ_eq : jacobianMat4 Ξ_shell (modelNonpoleChart4 w) * jacobianMat4 modelNonpoleChart4 w =
      jacobianMat4 Ξ_aff (τ w) * jacobianMat4 τ w := by
    rw [← jacobianMat4_comp_eq hd_χ hd_Ξs, ← jacobianMat4_comp_eq hd_τ hd_Ξa]
    exact jacobianMat4_congr_eventuallyEq hev_fact
  have hdet_lhs : (jacobianMat4 Ξ_shell (modelNonpoleChart4 w) *
      jacobianMat4 modelNonpoleChart4 w).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hΞs_det _ hz_U) (hnp.2.2 w hw).2.2
  have hdet_Ξa : (jacobianMat4 Ξ_aff (τ w)).det ≠ 0 := by
    rw [hJ_eq, Matrix.det_mul] at hdet_lhs
    exact left_ne_zero_of_mul hdet_lhs
  have hG_eq_mat : G_aff (τ w) =
      boostedGncMat4 1 1
        (G_aff (τ w) 0 0) (G_aff (τ w) 0 2) (G_aff (τ w) 0 3)
        (G_aff (τ w) 2 2) (G_aff (τ w) 2 3) (G_aff (τ w) 3 3) := by
    have hgg : G_aff (τ w) 1 0 = 1 ∧ G_aff (τ w) 0 1 = 1 ∧ G_aff (τ w) 1 1 = 0 ∧
        G_aff (τ w) 1 2 = 0 ∧ G_aff (τ w) 2 1 = 0 ∧ G_aff (τ w) 1 3 = 0 ∧
        G_aff (τ w) 3 1 = 0 := hG_gauge (τ w) hza_box
    have hsym := hG_symm (τ w) hza_box
    have h20 : G_aff (τ w) 2 0 = G_aff (τ w) 0 2 := hsym.apply 0 2
    have h30 : G_aff (τ w) 3 0 = G_aff (τ w) 0 3 := hsym.apply 0 3
    have h32 : G_aff (τ w) 3 2 = G_aff (τ w) 2 3 := hsym.apply 2 3
    ext i j
    revert i j
    refine forall_fin4_mc (forall_fin4_mc ?_ ?_ ?_ ?_) (forall_fin4_mc ?_ ?_ ?_ ?_)
      (forall_fin4_mc ?_ ?_ ?_ ?_) (forall_fin4_mc ?_ ?_ ?_ ?_) <;>
      (simp only [boostedGncMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', one_pow, one_mul];
       try norm_num [hgg.1, hgg.2.1, hgg.2.2.1, hgg.2.2.2.1, hgg.2.2.2.2.1,
         hgg.2.2.2.2.2.1, hgg.2.2.2.2.2.2, h20, h30, h32])
  have hG_det_ne : (G_aff (τ w)).det ≠ 0 := by
    change ((jacobianMat4 Ξ_aff (τ w)).transpose * g (Ξ_aff (τ w)) *
      jacobianMat4 Ξ_aff (τ w)).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdet_Ξa (hVac.lorentzian _ (hΞa_maps hza_box)).det_neg.ne)
      hdet_Ξa
  have hΔ_ne : G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2 ≠ 0 := by
    have hdet_mat : (G_aff (τ w)).det =
        -(G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2) := by
      conv_lhs => rw [hG_eq_mat]
      rw [boostedGncMat4_det]; ring
    rw [hdet_mat] at hG_det_ne
    exact neg_ne_zero.mp hG_det_ne
  have hreg : τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 :=
    ⟨hza_box, hΔ_ne, hdet_Ξa⟩
  have hinv : (G_aff (τ w))⁻¹ =
      boostedGncInvMat4 1 1
        (G_aff (τ w) 0 0) (G_aff (τ w) 0 2) (G_aff (τ w) 0 3)
        (G_aff (τ w) 2 2) (G_aff (τ w) 2 3) (G_aff (τ w) 3 3) := by
    conv_lhs => rw [hG_eq_mat]
    exact boostedGncMat4_inv_eq one_ne_zero hΔ_ne
  exact ⟨hpb_eq, hreg, hinv⟩

/-- Explicit boosted Gaussian null structure of `g_χ = pullbackSym2_4 (modelToAffineChart4 a₀ Ω_rot) G_aff`
on `modelNonpoleBox4 r₁`:
1. `g_χ w 1 0 = Γ`, `g_χ w 0 1 = Γ`, `g_χ w 1 1 = 0`, `g_χ w 1 2 = 0`, `g_χ w 2 1 = 0`,
   `g_χ w 1 3 = 0`, `g_χ w 3 1 = 0` (`Γ = a₀² (1 + (w 2)²)`),
2. `christoffel4 g_χ w σ 1 1 = 0` for all `σ : Fin 4`,
3. `(g_χ w)⁻¹ 1 1 = Γ⁻² * ((G_aff (τ w))⁻¹ 1 1) - 2 * (2 * a₀² * w 2 * w 1 / Γ²) * ((G_aff (τ w))⁻¹ 1 2) +
   (2 * a₀² * w 2 * w 1 / Γ)² * ((G_aff (τ w))⁻¹ 2 2)`, and
4. at `w 1 = 0`, `∑ b, g_χ w b a * (if b = 0 then 1 else if b = 3 then -Ω_rot else 0) =
   (if a = 1 then Γ else 0)`. -/
lemma modelNonpole_boostedGnc_entries
    {G_aff : Sym2Field4} {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0)
    (_hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (G_aff z).IsSymm)
    (hG_det : ∀ w ∈ modelNonpoleBox4 r₁, (G_aff (modelToAffineChart4 a₀ Ω_rot w)).det ≠ 0)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor0 : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧ G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0) :
    let τ := modelToAffineChart4 a₀ Ω_rot
    let g_χ := pullbackSym2_4 τ G_aff
    ∀ w ∈ modelNonpoleBox4 r₁,
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      (g_χ w 1 0 = Γ ∧ g_χ w 0 1 = Γ ∧ g_χ w 1 1 = 0 ∧
       g_χ w 1 2 = 0 ∧ g_χ w 2 1 = 0 ∧ g_χ w 1 3 = 0 ∧ g_χ w 3 1 = 0) ∧
      (∀ σ : Fin 4, christoffel4 g_χ w σ 1 1 = 0) ∧
      ((g_χ w)⁻¹ 1 1 =
        Γ⁻¹ ^ 2 * (G_aff (τ w))⁻¹ 1 1 -
        2 * ((2 * a₀ ^ 2 * w 2 * w 1) / Γ ^ 2) * (G_aff (τ w))⁻¹ 1 2 +
        ((2 * a₀ ^ 2 * w 2 * w 1) / Γ) ^ 2 * (G_aff (τ w))⁻¹ 2 2) ∧
      (w 1 = 0 → ∀ a : Fin 4,
        g_χ w 0 a - Ω_rot * g_χ w 3 a = if a = 1 then Γ else 0) := by
  intro τ g_χ
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  have hg_entries : ∀ u ∈ modelNonpoleBox4 r₁,
      let Γu := a₀ ^ 2 * (1 + (u 2) ^ 2)
      g_χ u 1 0 = Γu ∧ g_χ u 0 1 = Γu ∧ g_χ u 1 1 = 0 ∧
      g_χ u 1 2 = 0 ∧ g_χ u 2 1 = 0 ∧ g_χ u 1 3 = 0 ∧ g_χ u 3 1 = 0 := by
    intro u hu
    have hza := hτ.2.1 hu
    have hgg := hG_gauge (τ u) hza
    have hJu := (hτ.2.2 u).1
    dsimp only [g_χ]
    unfold pullbackSym2_4
    rw [hJu]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [modelToAffineJacMat4, Matrix.mul_apply, Matrix.transpose_apply,
         Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
         hgg.1, hgg.2.1, hgg.2.2.1, hgg.2.2.2.1, hgg.2.2.2.2.1, hgg.2.2.2.2.2.1,
         hgg.2.2.2.2.2.2];
       norm_num)
  intro w hw
  dsimp only
  let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  have hza := hτ.2.1 hw
  refine ⟨hg_entries w hw, ?_, ?_, ?_⟩
  · intro σ
    unfold christoffel4
    have hev11 : (fun u => g_χ u 1 1) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hOpenB.mem_nhds hw] with u hu using (hg_entries u hu).2.2.1
    have hp1ρ : ∀ ρ : Fin 4, pderiv4 1 (fun u => g_χ u 1 ρ) w = 0 := by
      refine forall_fin4_mc ?_ ?_ ?_ ?_
      · have hev10 : (fun u => g_χ u 1 0) =ᶠ[𝓝 w]
            fun u => a₀ ^ 2 * (1 + (u 2) ^ 2) := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using (hg_entries u hu).1
        unfold pderiv4; rw [hev10.fderiv_eq]
        change pderiv4 1 (fun u : Vec4 => a₀ ^ 2 * (1 + (u 2) ^ 2)) w = 0
        have hd : DifferentiableAt ℝ (fun u : Vec4 => a₀ ^ 2 * (1 + (u 2) ^ 2)) w := by
          have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec4 => u 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
          exact ((contDiff_const.mul (contDiff_const.add (p2.pow 2))).differentiable
            (by simp)).differentiableAt
        apply pderiv4_eq_of_hasDerivAt_line 1 hd
        have hfn : (fun t : ℝ => a₀ ^ 2 * (1 + ((w + t • basisVec4 1) 2) ^ 2)) =
            fun _ => a₀ ^ 2 * (1 + (w 2) ^ 2) := by
          ext t; rw [add_smul_basisVec4_coord_mc]; simp
        rw [hfn]; exact hasDerivAt_const (0 : ℝ) _
      · unfold pderiv4; rw [hev11.fderiv_eq]; simp
      · have hev12 : (fun u => g_χ u 1 2) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using (hg_entries u hu).2.2.2.1
        unfold pderiv4; rw [hev12.fderiv_eq]; simp
      · have hev13 : (fun u => g_χ u 1 3) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using (hg_entries u hu).2.2.2.2.2.1
        unfold pderiv4; rw [hev13.fderiv_eq]; simp
    have hpd0 : ∀ ρ : Fin 4,
        pderiv4 1 (fun u => g_χ u 1 ρ) w +
        pderiv4 1 (fun u => g_χ u 1 ρ) w -
        pderiv4 ρ (fun u => g_χ u 1 1) w = 0 := by
      intro ρ
      have hp11 : pderiv4 ρ (fun u => g_χ u 1 1) w = 0 := by
        unfold pderiv4; rw [hev11.fderiv_eq]; simp
      rw [hp1ρ ρ, hp11]; ring
    simp_rw [hpd0, mul_zero]
    simp
  · have hpb_inv := pullbackSym2_4_symm_and_det_and_inv
      (hG_symm (τ w) hza) (hG_det w hw) (hτ.2.2 w).2.2.1
    have hmat_inv : ∀ (J M : Matrix (Fin 4) (Fin 4) ℝ),
        (J * M * J.transpose) 1 1 =
          ∑ a : Fin 4, ∑ b : Fin 4, J 1 a * M a b * J 1 b := by
      intro J M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have h11 : (g_χ w)⁻¹ 1 1 =
        ∑ a : Fin 4, ∑ b : Fin 4,
          modelToAffineInvJacMat4 a₀ Ω_rot w 1 a * (G_aff (τ w))⁻¹ a b *
            modelToAffineInvJacMat4 a₀ Ω_rot w 1 b := by
      rw [hpb_inv.2.2, (hτ.2.2 w).2.2.2, hmat_inv]
    rw [h11]
    let gi : Fin 4 → Fin 4 → ℝ := fun a b => (G_aff (τ w))⁻¹ a b
    have hgi21 : gi 2 1 = gi 1 2 := ((hG_symm (τ w) hza).inv).apply 1 2
    change (∑ a : Fin 4, ∑ b : Fin 4,
        modelToAffineInvJacMat4 a₀ Ω_rot w 1 a * gi a b *
          modelToAffineInvJacMat4 a₀ Ω_rot w 1 b) =
      (a₀ ^ 2 * (1 + (w 2) ^ 2))⁻¹ ^ 2 * gi 1 1 -
        2 * (2 * a₀ ^ 2 * w 2 * w 1 / (a₀ ^ 2 * (1 + (w 2) ^ 2)) ^ 2) * gi 1 2 +
        (2 * a₀ ^ 2 * w 2 * w 1 / (a₀ ^ 2 * (1 + (w 2) ^ 2))) ^ 2 * gi 2 2
    simp only [modelToAffineInvJacMat4, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val', hgi21]
    norm_num
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have h1y_ne : 1 + (w 2) ^ 2 ≠ 0 := by positivity
    field_simp [ha₀_ne, h1y_ne]
    ring
  · intro hw1
    have hza1 : (τ w) 1 = 0 := by simp [τ, modelToAffineChart4, hw1]
    have hh0 := hG_hor0 (τ w) hza hza1
    have hgg := hG_gauge (τ w) hza
    have hJw := (hτ.2.2 w).1
    refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
      (dsimp only [g_χ, Γ];
       unfold pullbackSym2_4;
       rw [hJw];
       simp only [modelToAffineJacMat4, Matrix.mul_apply, Matrix.transpose_apply,
         Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
         hw1, mul_zero,
         hgg.1, hgg.2.1, hgg.2.2.1, hgg.2.2.2.1, hgg.2.2.2.2.1, hgg.2.2.2.2.2.1,
         hgg.2.2.2.2.2.2, hh0.1, hh0.2.1, hh0.2.2.1, hh0.2.2.2.1, hh0.2.2.2.2];
       norm_num;
       try ring)


/-! ### 2. Stationary Invariance, Boosted Null Frame Identities, and Horizon Generator Properties -/

/-- Stationary invariance, Killing equation `IsKillingField4 modelShellT4 g_W`, and pushforward
identity `fderiv ℝ Ξ_shell z (modelShellT4 z) = T (Ξ_shell z)` on `modelShellCollar4 r₁`. -/
lemma modelShell_stationary_killing
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω : Set Vec4} {Ξ_shell : Vec4 → Vec4} {r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hKillT : IsKillingField4 T g Ω)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ Ω))
    (hΦT_maps : ∀ s : ℝ, MapsTo (ΦT s) Ω Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ Ω, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞ_maps : MapsTo Ξ_shell (modelShellCollar4 r₁) Ω)
    (hΞ_flowT : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₁,
      Ξ_shell (modelShellFlowT4 s z) = ΦT s (Ξ_shell z)) :
    let U := modelShellCollar4 r₁
    let g_W := pullbackSym2_4 Ξ_shell g
    (∀ s : ℝ, ∀ z ∈ U, g_W (modelShellFlowT4 s z) = g_W z) ∧
    IsKillingField4 modelShellT4 g_W U ∧
    (∀ z ∈ U, fderiv ℝ Ξ_shell z (modelShellT4 z) = T (Ξ_shell z)) := by
  intro U g_W
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenΩ := hVac.isOpen_domain
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hOpenΩ
  have hpb_ΦT := pullbackSym2_4_eq_of_isKillingField4 hOpenΩ hΦT_sm hΦT_maps hΦT_zero hΦT_add
    hΦT_gen (fun μ ν => (hVac.smooth μ ν).differentiableOn (by simp)) hKillT
  have hflowU := (modelShell_flow_and_invariance_properties r₁ 1).2.2.2.1
  have hinv_T : ∀ s : ℝ, ∀ z ∈ U, g_W (modelShellFlowT4 s z) = g_W z := by
    intro s z hz
    have hsz_U : modelShellFlowT4 s z ∈ U := hflowU s hz
    have hd_tr : DifferentiableAt ℝ (modelShellFlowT4 s) z :=
      ((contDiff_modelShellFlowT4.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt
    have hd_Ξ_sz : DifferentiableAt ℝ Ξ_shell (modelShellFlowT4 s z) :=
      (hΞ_sm.contDiffAt (hOpenU.mem_nhds hsz_U)).differentiableAt (by simp)
    have hd_Ξ_z : DifferentiableAt ℝ Ξ_shell z :=
      (hΞ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd_ΦT : DifferentiableAt ℝ (ΦT s) (Ξ_shell z) := by
      have hd_unc : DifferentiableAt ℝ (Function.uncurry ΦT) (s, Ξ_shell z) :=
        (hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hΞ_maps hz⟩)).differentiableAt (by simp)
      exact hd_unc.comp (Ξ_shell z) (hasFDerivAt_prodMk_right s (Ξ_shell z)).differentiableAt
    have hev : (Ξ_shell ∘ modelShellFlowT4 s) =ᶠ[𝓝 z] (ΦT s ∘ Ξ_shell) := by
      filter_upwards [hOpenU.mem_nhds hz] with w hw using hΞ_flowT s w hw
    have hpb_tr : pullbackSym2_4 (modelShellFlowT4 s) g_W z = g_W (modelShellFlowT4 s z) := by
      unfold pullbackSym2_4 modelShellFlowT4
      rw [jacobianMat4_add_const (s • basisVec4 0) z, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one]
    rw [← hpb_tr]
    dsimp only [g_W]
    rw [pullbackSym2_4_comp_eq hd_tr hd_Ξ_sz,
        pullbackSym2_4_congr_eventuallyEq hev,
        ← pullbackSym2_4_comp_eq hd_Ξ_z hd_ΦT]
    change (jacobianMat4 Ξ_shell z).transpose * pullbackSym2_4 (ΦT s) g (Ξ_shell z) *
      jacobianMat4 Ξ_shell z = _
    rw [hpb_ΦT s (Ξ_shell z) (hΞ_maps hz)]; rfl
  have hJ_sm := contDiffOn_jacobianMat4 hOpenU hΞ_sm
  have hgW_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_W z a b) U := by
    intro a b
    have hfn : (fun z => g_W z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ_shell z μ a * g (Ξ_shell z) μ ν * jacobianMat4 Ξ_shell z ν b := by
      ext z; dsimp only [g_W]; unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJ_sm μ a).mul ((hVac.smooth μ ν).comp hΞ_sm hΞ_maps)).mul (hJ_sm ν b)
  refine ⟨hinv_T, ?_, ?_⟩
  · intro z hz a b
    have hd_ab : DifferentiableAt ℝ (fun u => g_W u a b) z :=
      ((hgW_sm a b).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hpd0 : pderiv4 0 (fun u => g_W u a b) z = 0 := by
      apply pderiv4_eq_of_hasDerivAt_line 0 hd_ab
      have hfn : (fun t : ℝ => g_W (z + t • basisVec4 0) a b) = fun _ => g_W z a b := by
        ext t; exact congr_fun (congr_fun (hinv_T t z hz) a) b
      rw [hfn]; exact hasDerivAt_const 0 (g_W z a b)
    have hpdT : ∀ α σ : Fin 4, pderiv4 α (fun u => modelShellT4 u σ) z = 0 := by
      intro α σ; unfold modelShellT4 pderiv4; simp
    unfold lieDerivMetric4
    simp_rw [hpdT, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [Fin.sum_univ_four, modelShellT4, basisVec4_coord_mc, hpd0]
    norm_num
  · intro z hz
    have hd_Ξ : DifferentiableAt ℝ Ξ_shell z :=
      (hΞ_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hlin : HasDerivAt (fun s : ℝ => modelShellFlowT4 s z) (modelShellT4 z) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) z).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0))
      simpa [modelShellFlowT4, modelShellT4] using h1
    have h0_eq : modelShellFlowT4 0 z = z := by simp [modelShellFlowT4]
    have hd_Ξ0 : DifferentiableAt ℝ Ξ_shell (modelShellFlowT4 0 z) := by rwa [h0_eq]
    have hc := hd_Ξ0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    rw [h0_eq] at hc
    ext σ
    have hc_σ : HasDerivAt (fun s : ℝ => Ξ_shell (modelShellFlowT4 s z) σ)
        ((fderiv ℝ Ξ_shell z (modelShellT4 z)) σ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) σ).hasFDerivAt.comp_hasDerivAt 0 hc
    have hfn : (fun s : ℝ => Ξ_shell (modelShellFlowT4 s z) σ) =
        fun s : ℝ => ΦT s (Ξ_shell z) σ := by
      ext s; rw [hΞ_flowT s z hz]
    rw [hfn] at hc_σ
    exact hc_σ.unique (hΦT_gen (Ξ_shell z) (hΞ_maps hz) σ)

/-- Boosted null frame and horizon generator identities on `(modelShellCollar4 r₁, g_W)`:
`L₀_W^♭ = dv`, `g_W(L₀_W, L₀_W) = 0`, `g_W(K_W, L₀_W) = 1`, `g_W(L₀_W, d(Ψ₀_W r)_q u) = 0`,
`∇_{L₀_W} L₀_W = 0` on `modelShellCollar4 r₁`, and `K_W ≠ 0`, `K_W^♭ = Γ_DL_W dr_fn`,
`g_W(K_W, K_W) = 0`, `∇_{K_W} K_W = 0` on `modelShellHorizon4 r₁`. -/
private lemma modelShell_K_geodesic_aux
    {g : Sym2Field4} {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hVacW : SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁))
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => pullbackSym2_4 Ξ_aff g z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor0 : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 0 0 = 0 ∧ pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧ G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0) :
    ∀ x ∈ modelShellHorizon4 r₁,
      covDerivVec4 (pullbackSym2_4 Ξ_shell g)
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot)
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot) x = 0 := by
  let U := modelShellCollar4 r₁
  let H_W := modelShellHorizon4 r₁
  obtain ⟨g_W, hg_W_def⟩ : ∃ g_W, pullbackSym2_4 Ξ_shell g = g_W := ⟨_, rfl⟩
  rw [hg_W_def] at hVacW ⊢
  let L₀_W := modelShellL04 a₀
  let K_W := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
  let G_aff := pullbackSym2_4 Ξ_aff g
  let τ := modelToAffineChart4 a₀ Ω_rot
  let χ := modelNonpoleChart4
  let B := modelNonpoleBox4 r₁
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h1 : 2 * a₀ ^ 2 * r₁ ≤ 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left hr₁_fn (by positivity)
    have h2 : 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) = (2 / 3 : ℝ) * r_aff0 := by
      field_simp [ha₀.ne']
    have hr0_nn : 0 ≤ r_aff0 := by
      have h3 : 0 < r_aff0 / (3 * a₀ ^ 2) * (3 * a₀ ^ 2) :=
        mul_pos (lt_of_lt_of_le hr₁_pos hr₁_fn) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      exact h3.le
    linarith
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₁_pos hr₁_half ha₀
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  have hfac0 := modelNonpole_pullback_factorization_and_reg hVac ha₀ hr₁_pos hr₁_half hr₁_fn
    hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_symm hG_gauge
  have hfac : ∀ w ∈ B, pullbackSym2_4 χ g_W w = pullbackSym2_4 τ G_aff w ∧
      τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 := fun w hw => by
    rw [← hg_W_def]; exact ⟨(hfac0 w hw).1, (hfac0 w hw).2.1⟩
  have hG_det_B : ∀ w ∈ B, (G_aff (τ w)).det ≠ 0 := by
    intro w hw
    have hreg := (hfac w hw).2
    change ((jacobianMat4 Ξ_aff (τ w)).transpose * g (Ξ_aff (τ w)) *
      jacobianMat4 Ξ_aff (τ w)).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hreg.2.2 (hVac.lorentzian _ (hΞa_maps hreg.1)).det_neg.ne)
      hreg.2.2
  have hgnc := modelNonpole_boostedGnc_entries ha₀ hr₁_aff hG_sm hG_symm hG_det_B hG_gauge
    (fun z hz hz1 => ⟨(hG_hor0 z hz hz1).1, (hG_hor0 z hz hz1).2.2.1,
      (hG_hor0 z hz hz1).2.2.2.1, (hG_hor0 z hz hz1).2.2.2.2.1, (hG_hor0 z hz hz1).2.2.2.2.2⟩)
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨hrf_sm, hΓ_sm, _, hL₀_sm⟩
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K_W U :=
    contDiff_modelShellT4.contDiffOn.sub
      ((contDiffOn_const (c := Ω_rot)).smul contDiff_modelShellZ4.contDiffOn)
  have hgW_symm : ∀ z ∈ U, (g_W z).IsSymm := fun z hz => (hVacW.lorentzian z hz).isSymm
  have hgW_det : ∀ z ∈ U, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  have hΓ_χ : ∀ u ∈ B, modelShellGamma4 a₀ (χ u) = a₀ ^ 2 * (1 + (u 2) ^ 2) := by
    intro u hu
    unfold modelShellGamma4
    rw [(hnp.2.2 u hu).2.1]
    simp [sphereChart2]
  have hchrW_sm : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g_W z σ μ ν) U :=
    fun σ μ ν => contDiffOn_christoffel4 hOpenU hVacW.smooth hgW_det σ μ ν
  -- 4. Horizon geodesic equation covDerivVec4 g_W K_W K_W = 0 on H_W
  have hK_geod : ∀ x ∈ H_W, covDerivVec4 g_W K_W K_W x = 0 := by
    have hcoord0 : ∀ τ_idx : Fin 4, ∀ x ∈ H_W, (covDerivVec4 g_W K_W K_W x) τ_idx = 0 := by
      intro τ_idx
      have hcont : ContinuousOn (fun x => (covDerivVec4 g_W K_W K_W x) τ_idx) H_W := by
        have hfn : (fun x => (covDerivVec4 g_W K_W K_W x) τ_idx) =
            fun x => ∑ μ : Fin 4, K_W x μ *
              (pderiv4 μ (fun u => K_W u τ_idx) x +
               ∑ ν : Fin 4, christoffel4 g_W x τ_idx μ ν * K_W x ν) := by
          ext x; rfl
        rw [hfn]
        have hK_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => K_W u α) U :=
          fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hK_sm
        exact (continuousOn_finsetSum Finset.univ fun μ _ => (hK_coord μ).continuousOn.mul
          ((contDiffOn_pderiv4_of_isOpen hOpenU (hK_coord τ_idx) μ).continuousOn.add
            (continuousOn_finsetSum Finset.univ fun ν _ =>
              (hchrW_sm τ_idx μ ν).continuousOn.mul (hK_coord ν).continuousOn))).mono
          fun _ hx => hx.1
      refine modelShellHorizon_eq_zero_of_nonpole hr₁_pos hcont fun x hx hy => ?_
      rcases hcols.1 x hx.1 hy with ⟨w, hw, rfl⟩
      have hw1 : w 1 = 0 := by rw [← (hnp.2.2 w hw).1]; exact hx.2
      have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
      have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      let K_c : Fin 4 → ℝ := fun e =>
        (if e = 0 then (1 : ℝ) else 0) - Ω_rot * (if e = 3 then (1 : ℝ) else 0)
      have hpb_K : ∀ u ∈ B, ∀ e : Fin 4, pullbackVec4 χ K_W u e = K_c e := by
        intro u hu e
        have hJiJ : (jacobianMat4 χ u)⁻¹ * jacobianMat4 χ u = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hnp.2.2 u hu).2.2)
        have hKu : ∀ σ : Fin 4,
            K_W (χ u) σ = jacobianMat4 χ u σ 0 - Ω_rot * jacobianMat4 χ u σ 3 := by
          intro σ; rw [(hcols.2 u hu).1 σ, (hcols.2 u hu).2.2 σ]
          simp only [K_W, collarHorizonGen4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
        unfold pullbackVec4
        simp only [WithLp.equiv_symm_apply, hKu]
        calc (∑ σ : Fin 4, (jacobianMat4 χ u)⁻¹ e σ *
                (jacobianMat4 χ u σ 0 - Ω_rot * jacobianMat4 χ u σ 3))
            = ((jacobianMat4 χ u)⁻¹ * jacobianMat4 χ u) e 0 -
              Ω_rot * ((jacobianMat4 χ u)⁻¹ * jacobianMat4 χ u) e 3 := by
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          _ = K_c e := by
                rw [hJiJ]; revert e; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> simp [K_c]
      obtain ⟨g_χ, hg_χ_def⟩ : ∃ g_χ, pullbackSym2_4 τ G_aff = g_χ := ⟨_, rfl⟩
      have hgχ_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => g_χ u a b) B := by
        intro a b
        have hJτ_sm := contDiffOn_jacobianMat4 hOpenB hτ.1.contDiffOn
        have hGτ_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => G_aff (τ u) α β) B := by
          intro α β
          have hraw := (hG_sm α β).comp hτ.1.contDiffOn hτ.2.1
          exact hraw.congr fun _ _ => rfl
        have hfn : (fun u => g_χ u a b) =
            fun u => ∑ α : Fin 4, ∑ β : Fin 4,
              jacobianMat4 τ u α a * G_aff (τ u) α β * jacobianMat4 τ u β b := by
          ext u; rw [← hg_χ_def]; unfold pullbackSym2_4
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hfn]
        exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
          ((hJτ_sm α a).mul (hGτ_sm α β)).mul (hJτ_sm β b)
      have hgχ_d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun u => g_χ u a b) w := fun a b =>
        ((hgχ_sm a b).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
      have hev_g : pullbackSym2_4 χ g_W =ᶠ[𝓝 w] g_χ := by
        filter_upwards [hOpenB.mem_nhds hw] with u hu using (hfac u hu).1.trans (congr_fun hg_χ_def u)
      have hchr_eq : ∀ e c d : Fin 4,
          christoffel4 (pullbackSym2_4 χ g_W) w e c d = christoffel4 g_χ w e c d := by
        intro e c d
        unfold christoffel4
        rw [hev_g.self_of_nhds]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have h1 : (fun u => pullbackSym2_4 χ g_W u d ρ) =ᶠ[𝓝 w] fun u => g_χ u d ρ :=
          hev_g.mono fun u hu => congr_fun (congr_fun hu d) ρ
        have h2 : (fun u => pullbackSym2_4 χ g_W u c ρ) =ᶠ[𝓝 w] fun u => g_χ u c ρ :=
          hev_g.mono fun u hu => congr_fun (congr_fun hu c) ρ
        have h3 : (fun u => pullbackSym2_4 χ g_W u c d) =ᶠ[𝓝 w] fun u => g_χ u c d :=
          hev_g.mono fun u hu => congr_fun (congr_fun hu c) d
        unfold pderiv4; rw [h1.fderiv_eq, h2.fderiv_eq, h3.fderiv_eq]
      -- Show ∑ c d, christoffel4 g_χ w e c d * K_c c * K_c d = 0 at w 1 = 0
      have hchr_KK_zero : ∀ e : Fin 4,
          ∑ c : Fin 4, ∑ d : Fin 4, christoffel4 g_χ w e c d * K_c c * K_c d = 0 := by
        intro e
        have hρ_zero : ∀ ρ : Fin 4,
            ∑ c : Fin 4, ∑ d : Fin 4,
              (pderiv4 c (fun u => g_χ u d ρ) w +
               pderiv4 d (fun u => g_χ u c ρ) w -
               pderiv4 ρ (fun u => g_χ u c d) w) * K_c c * K_c d = 0 := by
          intro ρ
          let φ₁ : Vec4 → ℝ := fun u => g_χ u 0 ρ - Ω_rot * g_χ u 3 ρ
          let φ₂ : Vec4 → ℝ := fun u =>
            g_χ u 0 0 - Ω_rot * g_χ u 0 3 - Ω_rot * g_χ u 3 0 + Ω_rot ^ 2 * g_χ u 3 3
          have hφ₁_val : ∀ u ∈ B, u 1 = 0 →
              φ₁ u = if ρ = 1 then a₀ ^ 2 * (1 + (u 2) ^ 2) else 0 :=
            fun u hu hu1 => by dsimp only [φ₁]; rw [← hg_χ_def]; exact (hgnc u hu).2.2.2 hu1 ρ
          have hd_φ₁ : DifferentiableAt ℝ φ₁ w :=
            (hgχ_d 0 ρ).sub ((differentiableAt_const Ω_rot).mul (hgχ_d 3 ρ))
          have hpd0_φ₁ : pderiv4 0 φ₁ w = 0 := by
            apply pderiv4_eq_of_hasDerivAt_line 0 hd_φ₁
            have hev0 : (fun t : ℝ => φ₁ (w + t • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
                fun _ => if ρ = 1 then a₀ ^ 2 * (1 + (w 2) ^ 2) else 0 := by
              have hc0 : Continuous (fun t : ℝ => w + t • basisVec4 0) :=
                continuous_const.add (continuous_id.smul continuous_const)
              have hm0 : {t : ℝ | w + t • basisVec4 0 ∈ B} ∈ 𝓝 (0 : ℝ) :=
                hc0.continuousAt.preimage_mem_nhds (by simpa using hOpenB.mem_nhds hw)
              filter_upwards [hm0] with t ht
              have ht1 : (w + t • basisVec4 0) 1 = 0 := by
                rw [add_smul_basisVec4_coord_mc]; simp [hw1]
              have ht2 : (w + t • basisVec4 0) 2 = w 2 := by
                rw [add_smul_basisVec4_coord_mc]; simp
              rw [hφ₁_val _ ht ht1, ht2]
            exact (hasDerivAt_const 0 _).congr_of_eventuallyEq hev0
          have hpd3_φ₁ : pderiv4 3 φ₁ w = 0 := by
            apply pderiv4_eq_of_hasDerivAt_line 3 hd_φ₁
            have hev3 : (fun t : ℝ => φ₁ (w + t • basisVec4 3)) =ᶠ[𝓝 (0 : ℝ)]
                fun _ => if ρ = 1 then a₀ ^ 2 * (1 + (w 2) ^ 2) else 0 := by
              have hc3 : Continuous (fun t : ℝ => w + t • basisVec4 3) :=
                continuous_const.add (continuous_id.smul continuous_const)
              have hm3 : {t : ℝ | w + t • basisVec4 3 ∈ B} ∈ 𝓝 (0 : ℝ) :=
                hc3.continuousAt.preimage_mem_nhds (by simpa using hOpenB.mem_nhds hw)
              filter_upwards [hm3] with t ht
              have ht1 : (w + t • basisVec4 3) 1 = 0 := by
                rw [add_smul_basisVec4_coord_mc]; simp [hw1]
              have ht2 : (w + t • basisVec4 3) 2 = w 2 := by
                rw [add_smul_basisVec4_coord_mc]; simp
              rw [hφ₁_val _ ht ht1, ht2]
            exact (hasDerivAt_const 0 _).congr_of_eventuallyEq hev3
          have hφ₂_eq : ∀ u ∈ B, φ₂ u = G_aff (τ u) 0 0 := by
            intro u _
            have hmat00 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
                let P := (modelToAffineJacMat4 a₀ Ω_rot u).transpose * M *
                  modelToAffineJacMat4 a₀ Ω_rot u
                P 0 0 - Ω_rot * P 0 3 - Ω_rot * P 3 0 + Ω_rot ^ 2 * P 3 3 = M 0 0 := by
              intro M
              dsimp only
              simp only [modelToAffineJacMat4, Matrix.mul_apply, Matrix.transpose_apply,
                Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
              norm_num
              ring
            have hJu : jacobianMat4 τ u = modelToAffineJacMat4 a₀ Ω_rot u := (hτ.2.2 u).1
            dsimp only [φ₂]; rw [← hg_χ_def]
            change ((jacobianMat4 τ u).transpose * G_aff (τ u) * jacobianMat4 τ u) 0 0 -
              Ω_rot * ((jacobianMat4 τ u).transpose * G_aff (τ u) * jacobianMat4 τ u) 0 3 -
              Ω_rot * ((jacobianMat4 τ u).transpose * G_aff (τ u) * jacobianMat4 τ u) 3 0 +
              Ω_rot ^ 2 * ((jacobianMat4 τ u).transpose * G_aff (τ u) * jacobianMat4 τ u) 3 3 = _
            rw [hJu]
            exact hmat00 (G_aff (τ u))
          have hd_φ₂ : DifferentiableAt ℝ φ₂ w :=
            (((hgχ_d 0 0).sub ((differentiableAt_const Ω_rot).mul (hgχ_d 0 3))).sub
              ((differentiableAt_const Ω_rot).mul (hgχ_d 3 0))).add
              ((differentiableAt_const (Ω_rot ^ 2)).mul (hgχ_d 3 3))
          have hpdρ_φ₂ : pderiv4 ρ φ₂ w = 0 := by
            apply pderiv4_eq_of_hasDerivAt_line ρ hd_φ₂
            have hcρ : Continuous (fun t : ℝ => w + t • basisVec4 ρ) :=
              continuous_const.add (continuous_id.smul continuous_const)
            have hmρ : {t : ℝ | w + t • basisVec4 ρ ∈ B} ∈ 𝓝 (0 : ℝ) :=
              hcρ.continuousAt.preimage_mem_nhds (by simpa using hOpenB.mem_nhds hw)
            by_cases hρ1 : ρ = 1
            · subst hρ1
              let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
              have hza_box : τ w ∈ affineGncBox4 r_aff0 := hτ.2.1 hw
              have hza1 : (τ w) 1 = 0 := by simp [τ, modelToAffineChart4, hw1]
              have hd_G00 : DifferentiableAt ℝ (fun z => G_aff z 0 0) (τ w) :=
                ((hG_sm 0 0).contDiffAt (hOpenBox.mem_nhds hza_box)).differentiableAt (by simp)
              have hlin_τ : HasDerivAt (fun t : ℝ => τ w + (Γ * t) • basisVec4 1)
                  (Γ • basisVec4 1) 0 := by
                have h1 : HasDerivAt (fun t : ℝ => Γ * t) Γ 0 := by
                  simpa using (hasDerivAt_id (0 : ℝ)).const_mul Γ
                have h2 := (hasDerivAt_const (0 : ℝ) (τ w)).fun_add
                  (h1.smul_const (basisVec4 1))
                simpa using h2
              have hd_G00' : DifferentiableAt ℝ (fun z => G_aff z 0 0)
                  (τ w + (Γ * (0 : ℝ)) • basisVec4 1) := by simpa using hd_G00
              have hc_G := hd_G00'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin_τ
              simp only [mul_zero, zero_smul, add_zero, map_smul, smul_eq_mul] at hc_G
              change HasDerivAt (fun t : ℝ => G_aff (τ w + (Γ * t) • basisVec4 1) 0 0)
                (Γ * pderiv4 1 (fun z => G_aff z 0 0) (τ w)) 0 at hc_G
              rw [(hG_hor0 (τ w) hza_box hza1).2.1, mul_zero] at hc_G
              have hev1 : (fun t : ℝ => φ₂ (w + t • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
                  fun t : ℝ => G_aff (τ w + (Γ * t) • basisVec4 1) 0 0 := by
                filter_upwards [hmρ] with t ht
                rw [hφ₂_eq _ ht]
                have hτ_eq : τ (w + t • basisVec4 1) = τ w + (Γ * t) • basisVec4 1 := by
                  ext α; revert α; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
                    simp [τ, modelToAffineChart4, Γ, basisVec4_coord_mc, hw1]
                rw [hτ_eq]
              exact hc_G.congr_of_eventuallyEq hev1
            · have hev_tan : (fun t : ℝ => φ₂ (w + t • basisVec4 ρ)) =ᶠ[𝓝 (0 : ℝ)]
                  fun _ => (0 : ℝ) := by
                filter_upwards [hmρ] with t ht
                rw [hφ₂_eq _ ht]
                have hza_t : τ (w + t • basisVec4 ρ) ∈ affineGncBox4 r_aff0 := hτ.2.1 ht
                have hza_t1 : (τ (w + t • basisVec4 ρ)) 1 = 0 := by
                  have h1 : (w + t • basisVec4 ρ) 1 = 0 := by
                    rw [add_smul_basisVec4_coord_mc]
                    have hne : (1 : Fin 4) ≠ ρ := fun h => hρ1 h.symm
                    simp [hw1, hne]
                  simp [τ, modelToAffineChart4, h1]
                exact (hG_hor0 _ hza_t hza_t1).1
              exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev_tan
          have hp_φ₁ : ∀ c : Fin 4,
              pderiv4 c φ₁ w = pderiv4 c (fun u => g_χ u 0 ρ) w -
                Ω_rot * pderiv4 c (fun u => g_χ u 3 ρ) w := by
            intro c
            dsimp only [φ₁]
            rw [pderiv4_sub (hgχ_d 0 ρ) ((differentiableAt_const Ω_rot).fun_mul (hgχ_d 3 ρ)) c,
                pderiv4_mul (differentiableAt_const Ω_rot) (hgχ_d 3 ρ) c]
            have hc0 : pderiv4 c (fun _ : Vec4 => Ω_rot) w = 0 := by unfold pderiv4; rw [fderiv_const_apply, zero_apply]
            rw [hc0, zero_mul, zero_add]
          have hp_φ₂ : pderiv4 ρ φ₂ w =
              pderiv4 ρ (fun u => g_χ u 0 0) w - Ω_rot * pderiv4 ρ (fun u => g_χ u 0 3) w -
              Ω_rot * pderiv4 ρ (fun u => g_χ u 3 0) w +
              Ω_rot ^ 2 * pderiv4 ρ (fun u => g_χ u 3 3) w := by
            dsimp only [φ₂]
            have hd1 := (hgχ_d 0 0).fun_sub ((differentiableAt_const Ω_rot).fun_mul (hgχ_d 0 3))
            have hd2 := hd1.fun_sub ((differentiableAt_const Ω_rot).fun_mul (hgχ_d 3 0))
            rw [pderiv4_add_mc hd2 ((differentiableAt_const (Ω_rot ^ 2)).fun_mul (hgχ_d 3 3)) ρ,
                pderiv4_sub hd1 ((differentiableAt_const Ω_rot).fun_mul (hgχ_d 3 0)) ρ,
                pderiv4_sub (hgχ_d 0 0) ((differentiableAt_const Ω_rot).fun_mul (hgχ_d 0 3)) ρ,
                pderiv4_mul (differentiableAt_const Ω_rot) (hgχ_d 0 3) ρ,
                pderiv4_mul (differentiableAt_const Ω_rot) (hgχ_d 3 0) ρ,
                pderiv4_mul (differentiableAt_const (Ω_rot ^ 2)) (hgχ_d 3 3) ρ]
            have hc1 : pderiv4 ρ (fun _ : Vec4 => Ω_rot) w = 0 := by unfold pderiv4; rw [fderiv_const_apply, zero_apply]
            have hc2 : pderiv4 ρ (fun _ : Vec4 => Ω_rot ^ 2) w = 0 := by unfold pderiv4; rw [fderiv_const_apply, zero_apply]
            rw [hc1, hc2]; ring
          have hexp : (∑ c : Fin 4, ∑ d : Fin 4,
              (pderiv4 c (fun u => g_χ u d ρ) w +
               pderiv4 d (fun u => g_χ u c ρ) w -
               pderiv4 ρ (fun u => g_χ u c d) w) * K_c c * K_c d) =
              2 * (pderiv4 0 φ₁ w - Ω_rot * pderiv4 3 φ₁ w) - pderiv4 ρ φ₂ w := by
            let pdg : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b1 b2 => pderiv4 a (fun u => g_χ u b1 b2) w
            change (∑ c : Fin 4, ∑ d : Fin 4, (pdg c d ρ + pdg d c ρ - pdg ρ c d) * K_c c * K_c d) =
              2 * (pderiv4 0 φ₁ w - Ω_rot * pderiv4 3 φ₁ w) - pderiv4 ρ φ₂ w
            rw [hp_φ₁ 0, hp_φ₁ 3, hp_φ₂]
            change (∑ c : Fin 4, ∑ d : Fin 4, (pdg c d ρ + pdg d c ρ - pdg ρ c d) * K_c c * K_c d) =
              2 * ((pdg 0 0 ρ - Ω_rot * pdg 0 3 ρ) - Ω_rot * (pdg 3 0 ρ - Ω_rot * pdg 3 3 ρ)) -
              (pdg ρ 0 0 - Ω_rot * pdg ρ 0 3 - Ω_rot * pdg ρ 3 0 + Ω_rot ^ 2 * pdg ρ 3 3)
            simp only [Fin.sum_univ_four, K_c]
            norm_num
            ring
          rw [hexp, hpd0_φ₁, hpd3_φ₁, hpdρ_φ₂]; ring
        let ginv_e : Fin 4 → ℝ := fun ρ => (g_χ w)⁻¹ e ρ
        let kosz : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c d ρ =>
          pderiv4 c (fun u => g_χ u d ρ) w + pderiv4 d (fun u => g_χ u c ρ) w -
            pderiv4 ρ (fun u => g_χ u c d) w
        change (∑ c : Fin 4, ∑ d : Fin 4,
            ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv_e ρ * kosz c d ρ) * K_c c * K_c d) = 0
        calc (∑ c : Fin 4, ∑ d : Fin 4,
                ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv_e ρ * kosz c d ρ) * K_c c * K_c d)
            = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ginv_e ρ *
                (∑ c : Fin 4, ∑ d : Fin 4, kosz c d ρ * K_c c * K_c d) := by
                simp only [Fin.sum_univ_four]; ring
          _ = 0 := by rw [Finset.sum_eq_zero fun ρ _ => by dsimp only [kosz]; rw [hρ_zero ρ, mul_zero], mul_zero]
      have hcov_χ_KK : ∀ e : Fin 4,
          ∑ c : Fin 4, K_c c *
            covDerivVec10_4 (pullbackSym2_4 χ g_W) (pullbackVec4 χ K_W) w c e = 0 := by
        intro e
        have hpd_K : ∀ c : Fin 4, pderiv4 c (fun u => pullbackVec4 χ K_W u e) w = 0 := by
          intro c
          have hev_K : (fun u => pullbackVec4 χ K_W u e) =ᶠ[𝓝 w] fun _ => K_c e := by
            filter_upwards [hOpenB.mem_nhds hw] with u hu using hpb_K u hu e
          unfold pderiv4; rw [hev_K.fderiv_eq, fderiv_const_apply, zero_apply]
        let chr_e : Fin 4 → Fin 4 → ℝ := fun c lam => christoffel4 g_χ w e c lam
        unfold covDerivVec10_4
        simp_rw [hpd_K, zero_add, hchr_eq, hpb_K w hw]
        change (∑ c : Fin 4, K_c c * ∑ lam : Fin 4, chr_e c lam * K_c lam) = 0
        calc (∑ c : Fin 4, K_c c * ∑ lam : Fin 4, chr_e c lam * K_c lam)
            = ∑ c : Fin 4, ∑ lam : Fin 4, chr_e c lam * K_c c * K_c lam := by
                simp only [Fin.sum_univ_four]; ring
          _ = 0 := hchr_KK_zero e
      have hcov_pb := fun c e => covDerivVec10_pullbackSym2_4_eq hOpenB hOpenU hnp.1 hnp.2.1
        hVacW.smooth hgW_symm hgW_det hK_sm hw hdetJ c e
      have hJ_Kc : ∀ α : Fin 4, ∑ c : Fin 4, jacobianMat4 χ w α c * K_c c = K_W (χ w) α := by
        intro α
        simp only [Fin.sum_univ_four, K_c]
        rw [(hcols.2 w hw).1 α, (hcols.2 w hw).2.2 α]
        simp only [K_W, collarHorizonGen4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        norm_num
        ring
      let cvK : Fin 4 → ℝ := fun σ => (covDerivVec4 g_W K_W K_W (χ w)) σ
      have hinv_e : ∀ e : Fin 4,
          ∑ σ : Fin 4, (jacobianMat4 χ w)⁻¹ e σ * cvK σ = 0 := by
        intro e
        let J_m : Fin 4 → Fin 4 → ℝ := fun α c => jacobianMat4 χ w α c
        let Jinv_e : Fin 4 → ℝ := fun σ => (jacobianMat4 χ w)⁻¹ e σ
        let cdK : Fin 4 → Fin 4 → ℝ := fun α σ => covDerivVec10_4 g_W K_W (χ w) α σ
        have h1 : ∑ c : Fin 4, K_c c *
            (∑ α : Fin 4, ∑ σ : Fin 4, J_m α c * Jinv_e σ * cdK α σ) = 0 := by
          have h0 := hcov_χ_KK e
          refine (Finset.sum_congr rfl fun c _ => ?_).trans h0
          rw [hcov_pb c e]
        rw [← h1]
        change (∑ σ : Fin 4, Jinv_e σ * ∑ α : Fin 4, K_W (χ w) α * cdK α σ) =
          ∑ c : Fin 4, K_c c * ∑ α : Fin 4, ∑ σ : Fin 4, J_m α c * Jinv_e σ * cdK α σ
        simp_rw [← hJ_Kc]
        change (∑ σ : Fin 4, Jinv_e σ * ∑ α : Fin 4, (∑ c : Fin 4, J_m α c * K_c c) * cdK α σ) =
          ∑ c : Fin 4, K_c c * ∑ α : Fin 4, ∑ σ : Fin 4, J_m α c * Jinv_e σ * cdK α σ
        simp only [Fin.sum_univ_four]
        ring
      calc cvK τ_idx
          = ∑ σ : Fin 4, (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) τ_idx σ * cvK σ := by
              rw [hJ_inv]; simp [Matrix.one_apply]
        _ = ∑ e : Fin 4, jacobianMat4 χ w τ_idx e *
              (∑ σ : Fin 4, (jacobianMat4 χ w)⁻¹ e σ * cvK σ) := by
              let J_row : Fin 4 → ℝ := fun e => jacobianMat4 χ w τ_idx e
              let Jinv_m : Fin 4 → Fin 4 → ℝ := fun e σ => (jacobianMat4 χ w)⁻¹ e σ
              change (∑ σ : Fin 4, (∑ e : Fin 4, J_row e * Jinv_m e σ) * cvK σ) =
                ∑ e : Fin 4, J_row e * (∑ σ : Fin 4, Jinv_m e σ * cvK σ)
              simp only [Fin.sum_univ_four]; ring
        _ = 0 := Finset.sum_eq_zero fun e _ => by rw [hinv_e e, mul_zero]
    intro x hx
    ext τ_idx
    rw [PiLp.zero_apply]
    exact hcoord0 τ_idx x hx
  exact hK_geod

lemma modelShell_L0_and_K_properties
    {g : Sym2Field4} {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hVacW : SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁))
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => pullbackSym2_4 Ξ_aff g z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor0 : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 0 0 = 0 ∧ pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧ G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0) :
    let U := modelShellCollar4 r₁
    let H_W := modelShellHorizon4 r₁
    let g_W := pullbackSym2_4 Ξ_shell g
    let L₀_W := modelShellL04 a₀
    let K_W := collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot
    (∀ z ∈ U, ∀ ρ : Fin 4, ∑ μ : Fin 4, g_W z μ ρ * L₀_W z μ = if ρ = 0 then 1 else 0) ∧
    (∀ z ∈ U, ∀ V : Vec4, bilinForm4 (g_W z) (L₀_W z) V = V 0) ∧
    (∀ z ∈ U, quadForm4 (g_W z) (L₀_W z) = 0) ∧
    (∀ z ∈ U, bilinForm4 (g_W z) (K_W z) (L₀_W z) = 1) ∧
    (∀ r ∈ Ioo (-r₁) r₁, ∀ q ∈ shellO_S2, ∀ u : Vec3,
      bilinForm4 (g_W (modelShellPsi04 r q)) (L₀_W (modelShellPsi04 r q))
        (fderiv ℝ (modelShellPsi04 r) q u) = 0) ∧
    (∀ z ∈ U, covDerivVec4 g_W L₀_W L₀_W z = 0) ∧
    (∀ x ∈ H_W, K_W x ≠ 0) ∧
    (∀ x ∈ H_W, ∀ ν : Fin 4,
      (∑ μ : Fin 4, g_W x μ ν * K_W x μ) =
        modelShellGamma4 a₀ x * pderiv4 ν modelShellRfn4 x) ∧
    (∀ x ∈ H_W, quadForm4 (g_W x) (K_W x) = 0) ∧
    (∀ x ∈ H_W, covDerivVec4 g_W K_W K_W x = 0) := by
  intro U H_W g_W0 L₀_W K_W
  obtain ⟨g_W, hg_W_def⟩ : ∃ g_W, g_W0 = g_W := ⟨_, rfl⟩
  have hg_W_pb : pullbackSym2_4 Ξ_shell g = g_W := hg_W_def
  rw [hg_W_pb] at hVacW
  rw [hg_W_def]
  let G_aff := pullbackSym2_4 Ξ_aff g
  let τ := modelToAffineChart4 a₀ Ω_rot
  let χ := modelNonpoleChart4
  let B := modelNonpoleBox4 r₁
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h1 : 2 * a₀ ^ 2 * r₁ ≤ 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left hr₁_fn (by positivity)
    have h2 : 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) = (2 / 3 : ℝ) * r_aff0 := by
      field_simp [ha₀.ne']
    have hr0_nn : 0 ≤ r_aff0 := by
      have h3 : 0 < r_aff0 / (3 * a₀ ^ 2) * (3 * a₀ ^ 2) :=
        mul_pos (lt_of_lt_of_le hr₁_pos hr₁_fn) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      exact h3.le
    linarith
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₁_pos hr₁_half ha₀
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  have hfac0 := modelNonpole_pullback_factorization_and_reg hVac ha₀ hr₁_pos hr₁_half hr₁_fn
    hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_symm hG_gauge
  have hfac : ∀ w ∈ B, pullbackSym2_4 χ g_W w = pullbackSym2_4 τ G_aff w ∧
      τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 := fun w hw => by
    rw [← hg_W_pb]; exact ⟨(hfac0 w hw).1, (hfac0 w hw).2.1⟩
  have hG_det_B : ∀ w ∈ B, (G_aff (τ w)).det ≠ 0 := by
    intro w hw
    have hreg := (hfac w hw).2
    change ((jacobianMat4 Ξ_aff (τ w)).transpose * g (Ξ_aff (τ w)) *
      jacobianMat4 Ξ_aff (τ w)).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hreg.2.2 (hVac.lorentzian _ (hΞa_maps hreg.1)).det_neg.ne)
      hreg.2.2
  have hgnc := modelNonpole_boostedGnc_entries ha₀ hr₁_aff hG_sm hG_symm hG_det_B hG_gauge
    (fun z hz hz1 => ⟨(hG_hor0 z hz hz1).1, (hG_hor0 z hz hz1).2.2.1,
      (hG_hor0 z hz hz1).2.2.2.1, (hG_hor0 z hz hz1).2.2.2.2.1, (hG_hor0 z hz hz1).2.2.2.2.2⟩)
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨hrf_sm, hΓ_sm, _, hL₀_sm⟩
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K_W U :=
    contDiff_modelShellT4.contDiffOn.sub
      ((contDiffOn_const (c := Ω_rot)).smul contDiff_modelShellZ4.contDiffOn)
  have hgW_symm : ∀ z ∈ U, (g_W z).IsSymm := fun z hz => (hVacW.lorentzian z hz).isSymm
  have hgW_det : ∀ z ∈ U, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  have hΓ_χ : ∀ u ∈ B, modelShellGamma4 a₀ (χ u) = a₀ ^ 2 * (1 + (u 2) ^ 2) := by
    intro u hu
    unfold modelShellGamma4
    rw [(hnp.2.2 u hu).2.1]
    simp [sphereChart2]
  -- 1. L₀_W^♭ = dv on U
  have hL₀_cov : ∀ z ∈ U, ∀ ρ : Fin 4,
      ∑ μ : Fin 4, g_W z μ ρ * L₀_W z μ = if ρ = 0 then 1 else 0 := by
    have hpt : ∀ ρ : Fin 4, ∀ z ∈ U,
        (∑ μ : Fin 4, g_W z μ ρ * L₀_W z μ) - (if ρ = 0 then 1 else 0) = 0 := by
      intro ρ
      have hcont : ContinuousOn
          (fun z => (∑ μ : Fin 4, g_W z μ ρ * L₀_W z μ) - (if ρ = 0 then 1 else 0)) U :=
        (continuousOn_finsetSum Finset.univ fun μ _ => (hVacW.smooth μ ρ).continuousOn.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hL₀_sm).continuousOn)).sub
          continuousOn_const
      refine modelShell_eq_zero_of_nonpole hr₁_half hcont fun z hz hy => ?_
      rcases hcols.1 z hz hy with ⟨w, hw, rfl⟩
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
      have hΓ_eq : modelShellGamma4 a₀ (χ w) = Γ := hΓ_χ w hw
      have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
      have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      have hJ0 : ∀ b : Fin 4, jacobianMat4 χ w 0 b = if b = 0 then 1 else 0 := by
        intro b
        have hd0 : DifferentiableAt ℝ (fun u : Vec4 => χ u 0) w :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hnp.1).contDiffAt
            (hOpenB.mem_nhds hw)).differentiableAt (by simp)
        change pderiv4 b (fun u => χ u 0) w = if b = 0 then 1 else 0
        apply pderiv4_eq_of_hasDerivAt_line b hd0
        have hfn : (fun t : ℝ => χ (w + t • basisVec4 b) 0) =
            fun t : ℝ => w 0 + t * (if (0 : Fin 4) = b then 1 else 0) := by
          ext t; simp [χ, modelNonpoleChart4, basisVec4_coord_mc]
        rw [hfn]
        have h1 := (hasDerivAt_const (0 : ℝ) (w 0)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (if (0 : Fin 4) = b then (1 : ℝ) else 0))
        have hv : (0 : ℝ) + 1 * (if (0 : Fin 4) = b then (1 : ℝ) else 0) =
            if b = 0 then 1 else 0 := by
          revert b; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> norm_num
        rwa [hv] at h1
      have hcon_b : ∀ b : Fin 4,
          (∑ ν : Fin 4, (∑ μ : Fin 4, g_W (χ w) μ ν * L₀_W (χ w) μ) * jacobianMat4 χ w ν b) =
            jacobianMat4 χ w 0 b := by
        intro b
        have hcol1 := (hcols.2 w hw).2.1
        have hL_eq : ∀ μ : Fin 4, L₀_W (χ w) μ = Γ⁻¹ * jacobianMat4 χ w μ 1 := by
          intro μ
          have h1 := hcol1 μ
          rw [hΓ_eq] at h1
          field_simp [hΓ_pos.ne'] at h1 ⊢
          linarith
        have hpb : ∑ ν : Fin 4, (∑ μ : Fin 4, g_W (χ w) μ ν * L₀_W (χ w) μ) *
            jacobianMat4 χ w ν b = Γ⁻¹ * pullbackSym2_4 χ g_W w 1 b := by
          have hmat : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
              ((jacobianMat4 χ w).transpose * M * jacobianMat4 χ w) 1 b =
                ∑ μ : Fin 4, ∑ ν : Fin 4,
                  jacobianMat4 χ w μ 1 * M μ ν * jacobianMat4 χ w ν b := by
            intro M; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
          change _ = Γ⁻¹ * ((jacobianMat4 χ w).transpose * g_W (χ w) * jacobianMat4 χ w) 1 b
          rw [hmat (g_W (χ w))]
          simp_rw [hL_eq]
          simp only [Fin.sum_univ_four]
          ring
        have h1b : Γ⁻¹ * pullbackSym2_4 τ G_aff w 1 b = if b = 0 then 1 else 0 := by
          have hg1 := (hgnc w hw).1
          clear hpb
          revert b
          refine forall_fin4_mc ?_ ?_ ?_ ?_
          · simp only [↓reduceIte]; change Γ⁻¹ * pullbackSym2_4 τ G_aff w 1 0 = 1
            rw [hg1.1]; exact inv_mul_cancel₀ hΓ_pos.ne'
          · change Γ⁻¹ * pullbackSym2_4 τ G_aff w 1 1 = if (1 : Fin 4) = 0 then 1 else 0
            rw [hg1.2.2.1]; norm_num
          · change Γ⁻¹ * pullbackSym2_4 τ G_aff w 1 2 = if (2 : Fin 4) = 0 then 1 else 0
            rw [hg1.2.2.2.1]; norm_num
          · change Γ⁻¹ * pullbackSym2_4 τ G_aff w 1 3 = if (3 : Fin 4) = 0 then 1 else 0
            rw [hg1.2.2.2.2.2.1]; norm_num
        rw [hpb, (hfac w hw).1, h1b, hJ0 b]
      have hsum_inv : ∑ b : Fin 4, jacobianMat4 χ w 0 b * (jacobianMat4 χ w)⁻¹ b ρ =
          if ρ = 0 then 1 else 0 := by
        have h1 : ∑ b : Fin 4, jacobianMat4 χ w 0 b * (jacobianMat4 χ w)⁻¹ b ρ =
            (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) 0 ρ := rfl
        rw [h1, hJ_inv, Matrix.one_apply]
        revert ρ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> simp
      have hlhs_inv : ∑ b : Fin 4,
          (∑ ν : Fin 4, (∑ μ : Fin 4, g_W (χ w) μ ν * L₀_W (χ w) μ) * jacobianMat4 χ w ν b) *
            (jacobianMat4 χ w)⁻¹ b ρ =
          ∑ μ : Fin 4, g_W (χ w) μ ρ * L₀_W (χ w) μ := by
        let v_cov : Fin 4 → ℝ := fun ν => ∑ μ : Fin 4, g_W (χ w) μ ν * L₀_W (χ w) μ
        change (∑ b : Fin 4, (∑ ν : Fin 4, v_cov ν * jacobianMat4 χ w ν b) *
            (jacobianMat4 χ w)⁻¹ b ρ) = v_cov ρ
        calc (∑ b : Fin 4, (∑ ν : Fin 4, v_cov ν * jacobianMat4 χ w ν b) *
                (jacobianMat4 χ w)⁻¹ b ρ)
            = ∑ ν : Fin 4, v_cov ν *
                (∑ b : Fin 4, jacobianMat4 χ w ν b * (jacobianMat4 χ w)⁻¹ b ρ) := by
                simp only [Fin.sum_univ_four]; ring
          _ = ∑ ν : Fin 4, v_cov ν *
                (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) ν ρ := rfl
          _ = v_cov ρ := by rw [hJ_inv]; simp [Matrix.one_apply]
      have heq_ρ : ∑ μ : Fin 4, g_W (χ w) μ ρ * L₀_W (χ w) μ = if ρ = 0 then 1 else 0 := by
        rw [← hlhs_inv, ← hsum_inv]
        exact Finset.sum_congr rfl fun b _ => by rw [hcon_b b]
      linarith
    intro z hz ρ
    linarith [hpt ρ z hz]
  have hL₀_bilin : ∀ z ∈ U, ∀ V : Vec4, bilinForm4 (g_W z) (L₀_W z) V = V 0 := by
    intro z hz V
    unfold bilinForm4
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, g_W z μ ν * L₀_W z μ * V ν)
        = ∑ ν : Fin 4, (∑ μ : Fin 4, g_W z μ ν * L₀_W z μ) * V ν := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ => (Finset.sum_mul _ _ _).symm
      _ = V 0 := by
            simp_rw [hL₀_cov z hz]; simp
  have hL₀_null : ∀ z ∈ U, quadForm4 (g_W z) (L₀_W z) = 0 := by
    intro z hz
    unfold quadForm4
    rw [hL₀_bilin z hz]
    simp [L₀_W, modelShellL04]
  have hKL₀_one : ∀ z ∈ U, bilinForm4 (g_W z) (K_W z) (L₀_W z) = 1 := by
    intro z hz
    rw [bilinForm4_symm (hgW_symm z hz), hL₀_bilin z hz]
    simp [K_W, collarHorizonGen4, modelShellT4, modelShellZ4, basisVec4, EuclideanSpace.single]
  have hL₀_orth_psi : ∀ r ∈ Ioo (-r₁) r₁, ∀ q ∈ shellO_S2, ∀ u : Vec3,
      bilinForm4 (g_W (modelShellPsi04 r q)) (L₀_W (modelShellPsi04 r q))
        (fderiv ℝ (modelShellPsi04 r) q u) = 0 := by
    intro r hr q hq u
    have hψ_U : modelShellPsi04 r q ∈ U :=
      (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 r hr q hq
    rw [hL₀_bilin _ hψ_U]
    have hOpen_sh := isOpen_shellO_S2
    have hψr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellPsi04 r) shellO_S2 := by
      have hraw := (contDiffOn_modelShellPsi04 r₁).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨hr, hx⟩)
      exact hraw.congr fun _ _ => rfl
    have hd_ψr : DifferentiableAt ℝ (modelShellPsi04 r) q :=
      (hψr_sm.contDiffAt (hOpen_sh.mem_nhds hq)).differentiableAt (by simp)
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp q hd_ψr.hasFDerivAt
    have hfn : (fun x : Vec3 => modelShellPsi04 r x 0) = fun _ => (0 : ℝ) := by
      ext x; rfl
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) (fderiv ℝ (modelShellPsi04 r) q u) = 0
    have hc' : HasFDerivAt (fun x : Vec3 => modelShellPsi04 r x 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ (modelShellPsi04 r) q)) q := hc
    rw [hfn] at hc'
    have hfd0 := hc'.unique (hasFDerivAt_const (0 : ℝ) q)
    simpa using DFunLike.congr_fun hfd0 u
  -- 2. Geodesic equation covDerivVec4 g_W L₀_W L₀_W = 0 on U
  have hchrW_sm : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g_W z σ μ ν) U :=
    fun σ μ ν => contDiffOn_christoffel4 hOpenU hVacW.smooth hgW_det σ μ ν
  have hL₀_geod : ∀ z ∈ U, covDerivVec4 g_W L₀_W L₀_W z = 0 := by
    have hcoord0 : ∀ τ_idx : Fin 4, ∀ z ∈ U, (covDerivVec4 g_W L₀_W L₀_W z) τ_idx = 0 := by
      intro τ_idx
      have hcont : ContinuousOn (fun z => (covDerivVec4 g_W L₀_W L₀_W z) τ_idx) U := by
        have hfn : (fun z => (covDerivVec4 g_W L₀_W L₀_W z) τ_idx) =
            fun z => ∑ μ : Fin 4, L₀_W z μ *
              (pderiv4 μ (fun u => L₀_W u τ_idx) z +
               ∑ ν : Fin 4, christoffel4 g_W z τ_idx μ ν * L₀_W z ν) := by
          ext z; rfl
        rw [hfn]
        have hL_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => L₀_W u α) U :=
          fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hL₀_sm
        exact continuousOn_finsetSum Finset.univ fun μ _ => (hL_coord μ).continuousOn.mul
          ((contDiffOn_pderiv4_of_isOpen hOpenU (hL_coord τ_idx) μ).continuousOn.add
            (continuousOn_finsetSum Finset.univ fun ν _ =>
              (hchrW_sm τ_idx μ ν).continuousOn.mul (hL_coord ν).continuousOn))
      refine modelShell_eq_zero_of_nonpole hr₁_half hcont fun z hz hy => ?_
      rcases hcols.1 z hz hy with ⟨w, hw, rfl⟩
      have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
      have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      have hpb_L : ∀ u ∈ B, ∀ e : Fin 4,
          pullbackVec4 χ L₀_W u e =
            if e = 1 then (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ else 0 := by
        intro u hu e
        let Γu := a₀ ^ 2 * (1 + (u 2) ^ 2)
        have hΓu_pos : 0 < Γu := by dsimp only [Γu]; positivity
        have hcol1 := (hcols.2 u hu).2.1
        have hLu : ∀ σ : Fin 4, L₀_W (χ u) σ = Γu⁻¹ * jacobianMat4 χ u σ 1 := by
          intro σ
          have h1 := hcol1 σ
          rw [hΓ_χ u hu] at h1
          field_simp [hΓu_pos.ne'] at h1 ⊢
          linarith
        have hJiJ : (jacobianMat4 χ u)⁻¹ * jacobianMat4 χ u = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hnp.2.2 u hu).2.2)
        unfold pullbackVec4
        simp only [WithLp.equiv_symm_apply, hLu]
        calc (∑ σ : Fin 4, (jacobianMat4 χ u)⁻¹ e σ * (Γu⁻¹ * jacobianMat4 χ u σ 1))
            = Γu⁻¹ * ((jacobianMat4 χ u)⁻¹ * jacobianMat4 χ u) e 1 := by
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          _ = if e = 1 then Γu⁻¹ else 0 := by
                rw [hJiJ, Matrix.one_apply]
                revert e; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> simp
      have hcov_χ_zero : ∀ e : Fin 4,
          covDerivVec10_4 (pullbackSym2_4 χ g_W) (pullbackVec4 χ L₀_W) w 1 e = 0 := by
        intro e
        have hev_g : pullbackSym2_4 χ g_W =ᶠ[𝓝 w] pullbackSym2_4 τ G_aff := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using (hfac u hu).1
        have hchr_eq : ∀ lam : Fin 4,
            christoffel4 (pullbackSym2_4 χ g_W) w e 1 lam =
              christoffel4 (pullbackSym2_4 τ G_aff) w e 1 lam := by
          intro lam
          unfold christoffel4
          rw [hev_g.self_of_nhds]
          congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
          have hev_1l : (fun u => pullbackSym2_4 χ g_W u lam ρ) =ᶠ[𝓝 w]
              fun u => pullbackSym2_4 τ G_aff u lam ρ :=
            hev_g.mono fun u hu => congr_fun (congr_fun hu lam) ρ
          have hev_11 : (fun u => pullbackSym2_4 χ g_W u 1 ρ) =ᶠ[𝓝 w]
              fun u => pullbackSym2_4 τ G_aff u 1 ρ :=
            hev_g.mono fun u hu => congr_fun (congr_fun hu 1) ρ
          have hev_ρ : (fun u => pullbackSym2_4 χ g_W u 1 lam) =ᶠ[𝓝 w]
              fun u => pullbackSym2_4 τ G_aff u 1 lam :=
            hev_g.mono fun u hu => congr_fun (congr_fun hu 1) lam
          unfold pderiv4
          rw [hev_1l.fderiv_eq, hev_11.fderiv_eq, hev_ρ.fderiv_eq]
        have hev_X : (fun u => pullbackVec4 χ L₀_W u e) =ᶠ[𝓝 w]
            fun u : Vec4 => if e = 1 then (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ else 0 := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using hpb_L u hu e
        have hpd_X : pderiv4 1 (fun u => pullbackVec4 χ L₀_W u e) w = 0 := by
          unfold pderiv4; rw [hev_X.fderiv_eq]
          change pderiv4 1 (fun u : Vec4 => if e = 1 then (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ else 0) w = 0
          have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec4 => u 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
          have hden_sm : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec4 => a₀ ^ 2 * (1 + (u 2) ^ 2)) :=
            contDiff_const.mul (contDiff_const.add (p2.pow 2))
          have hd_e : DifferentiableAt ℝ
              (fun u : Vec4 => if e = 1 then (a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹ else 0) w := by
            by_cases he1 : e = 1
            · simp only [he1, ↓reduceIte]
              exact ((hden_sm.inv fun u => by positivity).differentiable (by simp)).differentiableAt
            · simp only [he1, ↓reduceIte]; exact differentiableAt_const 0
          apply pderiv4_eq_of_hasDerivAt_line 1 hd_e
          have hfn : (fun t : ℝ => if e = 1 then (a₀ ^ 2 * (1 + ((w + t • basisVec4 1) 2) ^ 2))⁻¹
              else 0) = fun _ => if e = 1 then (a₀ ^ 2 * (1 + (w 2) ^ 2))⁻¹ else 0 := by
            ext t; rw [add_smul_basisVec4_coord_mc]; simp
          rw [hfn]; exact hasDerivAt_const 0 _
        have hchr11 : christoffel4 (pullbackSym2_4 τ G_aff) w e 1 1 = 0 := (hgnc w hw).2.1 e
        unfold covDerivVec10_4
        rw [hpd_X, zero_add]
        simp_rw [hchr_eq, hpb_L w hw]
        simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]
        rw [hchr11, zero_mul]
      have hcov_pb := fun e => covDerivVec10_pullbackSym2_4_eq hOpenB hOpenU hnp.1 hnp.2.1
        hVacW.smooth hgW_symm hgW_det hL₀_sm hw hdetJ 1 e
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
      have hcol1 := (hcols.2 w hw).2.1
      let cvL : Fin 4 → ℝ := fun σ => (covDerivVec4 g_W L₀_W L₀_W (χ w)) σ
      have hsum_e : ∀ e : Fin 4,
          Γ * (∑ σ : Fin 4, (jacobianMat4 χ w)⁻¹ e σ * cvL σ) = 0 := by
        intro e
        let Jinv_e : Fin 4 → ℝ := fun σ => (jacobianMat4 χ w)⁻¹ e σ
        let cdL : Fin 4 → Fin 4 → ℝ := fun α σ => covDerivVec10_4 g_W L₀_W (χ w) α σ
        have h1 : ∑ α : Fin 4, ∑ σ : Fin 4,
            (Γ * L₀_W (χ w) α) * Jinv_e σ * cdL α σ = 0 := by
          have h0 := (hcov_pb e).symm.trans (hcov_χ_zero e)
          have hcol_Γ : ∀ α : Fin 4, jacobianMat4 χ w α 1 = Γ * L₀_W (χ w) α := by
            intro α; have hc := hcol1 α; rw [hΓ_χ w hw] at hc; exact hc
          refine (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_).trans h0
          dsimp only [Jinv_e, cdL]; rw [← hcol_Γ α]
        rw [← h1]
        change Γ * (∑ σ : Fin 4, Jinv_e σ * ∑ α : Fin 4, L₀_W (χ w) α * cdL α σ) =
          ∑ α : Fin 4, ∑ σ : Fin 4, (Γ * L₀_W (χ w) α) * Jinv_e σ * cdL α σ
        simp only [Fin.sum_univ_four]
        ring
      have hinv_e : ∀ e : Fin 4,
          ∑ σ : Fin 4, (jacobianMat4 χ w)⁻¹ e σ * cvL σ = 0 :=
        fun e => (mul_eq_zero.mp (hsum_e e)).resolve_left hΓ_pos.ne'
      calc cvL τ_idx
          = ∑ σ : Fin 4, (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) τ_idx σ * cvL σ := by
              rw [hJ_inv]; simp [Matrix.one_apply]
        _ = ∑ e : Fin 4, jacobianMat4 χ w τ_idx e *
              (∑ σ : Fin 4, (jacobianMat4 χ w)⁻¹ e σ * cvL σ) := by
              let J_row : Fin 4 → ℝ := fun e => jacobianMat4 χ w τ_idx e
              let Jinv_m : Fin 4 → Fin 4 → ℝ := fun e σ => (jacobianMat4 χ w)⁻¹ e σ
              change (∑ σ : Fin 4, (∑ e : Fin 4, J_row e * Jinv_m e σ) * cvL σ) =
                ∑ e : Fin 4, J_row e * (∑ σ : Fin 4, Jinv_m e σ * cvL σ)
              simp only [Fin.sum_univ_four]; ring
        _ = 0 := Finset.sum_eq_zero fun e _ => by rw [hinv_e e, mul_zero]
    intro z hz
    ext τ_idx
    rw [PiLp.zero_apply]
    exact hcoord0 τ_idx z hz
  -- 3. Horizon generator K_W properties on H_W
  have hK_ne : ∀ x ∈ H_W, K_W x ≠ 0 := by
    intro x _ h0
    have h00 := congr_arg (fun v : Vec4 => v 0) h0
    simp [K_W, collarHorizonGen4, modelShellT4, modelShellZ4, basisVec4,
      EuclideanSpace.single] at h00
  have hK_normal : ∀ x ∈ H_W, ∀ ν : Fin 4,
      (∑ μ : Fin 4, g_W x μ ν * K_W x μ) =
        modelShellGamma4 a₀ x * pderiv4 ν modelShellRfn4 x := by
    have hpt : ∀ ν : Fin 4, ∀ x ∈ H_W,
        (∑ μ : Fin 4, g_W x μ ν * K_W x μ) -
          modelShellGamma4 a₀ x * pderiv4 ν modelShellRfn4 x = 0 := by
      intro ν
      have hcont : ContinuousOn
          (fun x => (∑ μ : Fin 4, g_W x μ ν * K_W x μ) -
            modelShellGamma4 a₀ x * pderiv4 ν modelShellRfn4 x) H_W :=
        ((continuousOn_finsetSum Finset.univ fun μ _ => (hVacW.smooth μ ν).continuousOn.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hK_sm).continuousOn)).sub
          (hΓ_sm.continuousOn.mul
            (contDiffOn_pderiv4_of_isOpen hOpenU hrf_sm ν).continuousOn)).mono fun _ hx => hx.1
      refine modelShellHorizon_eq_zero_of_nonpole hr₁_pos hcont fun x hx hy => ?_
      rcases hcols.1 x hx.1 hy with ⟨w, hw, rfl⟩
      have hw1 : w 1 = 0 := by rw [← (hnp.2.2 w hw).1]; exact hx.2
      have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
      have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      have hK_col : ∀ μ : Fin 4,
          K_W (χ w) μ = jacobianMat4 χ w μ 0 - Ω_rot * jacobianMat4 χ w μ 3 := by
        intro μ
        rw [(hcols.2 w hw).1 μ, (hcols.2 w hw).2.2 μ]
        simp only [K_W, collarHorizonGen4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rfl
      have hrf_col : ∀ a : Fin 4,
          ∑ ρ : Fin 4, pderiv4 ρ modelShellRfn4 (χ w) * jacobianMat4 χ w ρ a =
            if a = 1 then 1 else 0 := by
        intro a
        have hev_rf : (fun u : Vec4 => modelShellRfn4 (modelNonpoleChart4 u)) =ᶠ[𝓝 w]
            fun u : Vec4 => u 1 := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu using (hnp.2.2 u hu).1
        have hd_rf : DifferentiableAt ℝ modelShellRfn4 (χ w) :=
          (hrf_sm.contDiffAt (hOpenU.mem_nhds hx.1)).differentiableAt (by simp)
        have hcomp := pderiv4_comp_vec4 hOpenB hnp.1 hw hd_rf a
        have hrhs : pderiv4 a (fun u : Vec4 => modelShellRfn4 (modelNonpoleChart4 u)) w =
            if a = 1 then 1 else 0 := by
          unfold pderiv4; rw [hev_rf.fderiv_eq]
          change pderiv4 a (fun u : Vec4 => u 1) w = if a = 1 then 1 else 0
          have hd1 : DifferentiableAt ℝ (fun u : Vec4 => u 1) w :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
          apply pderiv4_eq_of_hasDerivAt_line a hd1
          have hfn : (fun t : ℝ => (w + t • basisVec4 a) 1) =
              fun t : ℝ => w 1 + t * (if (1 : Fin 4) = a then 1 else 0) := by
            ext t; rw [add_smul_basisVec4_coord_mc]; split_ifs <;> ring
          rw [hfn]
          have h1 := (hasDerivAt_const (0 : ℝ) (w 1)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (if (1 : Fin 4) = a then (1 : ℝ) else 0))
          have hv : (0 : ℝ) + 1 * (if (1 : Fin 4) = a then (1 : ℝ) else 0) =
              if a = 1 then 1 else 0 := by
            revert a; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> norm_num
          rwa [hv] at h1
        rw [hrhs] at hcomp
        calc (∑ ρ : Fin 4, pderiv4 ρ modelShellRfn4 (χ w) * jacobianMat4 χ w ρ a)
            = ∑ ρ : Fin 4, jacobianMat4 χ w ρ a * pderiv4 ρ modelShellRfn4 (χ w) :=
                Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = if a = 1 then 1 else 0 := hcomp.symm
      have hmat_pb : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4),
          ((jacobianMat4 χ w).transpose * M * jacobianMat4 χ w) p q =
            ∑ μ : Fin 4, ∑ ρ : Fin 4,
              jacobianMat4 χ w μ p * M μ ρ * jacobianMat4 χ w ρ q := by
        intro M p q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      have hcon_a : ∀ a : Fin 4,
          ∑ ρ : Fin 4,
            ((∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ) -
              modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)) *
              jacobianMat4 χ w ρ a = 0 := by
        intro a
        have h1 : ∑ ρ : Fin 4, (∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ) *
            jacobianMat4 χ w ρ a =
            pullbackSym2_4 χ g_W w 0 a - Ω_rot * pullbackSym2_4 χ g_W w 3 a := by
          change _ = ((jacobianMat4 χ w).transpose * g_W (χ w) * jacobianMat4 χ w) 0 a -
            Ω_rot * ((jacobianMat4 χ w).transpose * g_W (χ w) * jacobianMat4 χ w) 3 a
          rw [hmat_pb (g_W (χ w)) 0 a, hmat_pb (g_W (χ w)) 3 a]
          simp_rw [hK_col]
          let GM : Fin 4 → Fin 4 → ℝ := fun μ ρ => g_W (χ w) μ ρ
          change (∑ ρ : Fin 4, (∑ μ : Fin 4, GM μ ρ *
              (jacobianMat4 χ w μ 0 - Ω_rot * jacobianMat4 χ w μ 3)) * jacobianMat4 χ w ρ a) =
            (∑ μ : Fin 4, ∑ ρ : Fin 4, jacobianMat4 χ w μ 0 * GM μ ρ * jacobianMat4 χ w ρ a) -
            Ω_rot * (∑ μ : Fin 4, ∑ ρ : Fin 4,
              jacobianMat4 χ w μ 3 * GM μ ρ * jacobianMat4 χ w ρ a)
          simp only [Fin.sum_univ_four]
          ring
        have h2 : ∑ ρ : Fin 4, (modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)) *
            jacobianMat4 χ w ρ a =
            if a = 1 then a₀ ^ 2 * (1 + (w 2) ^ 2) else 0 := by
          calc (∑ ρ : Fin 4, (modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)) *
                  jacobianMat4 χ w ρ a)
              = modelShellGamma4 a₀ (χ w) *
                  (∑ ρ : Fin 4, pderiv4 ρ modelShellRfn4 (χ w) * jacobianMat4 χ w ρ a) := by
                  simp only [Fin.sum_univ_four]; ring
            _ = if a = 1 then a₀ ^ 2 * (1 + (w 2) ^ 2) else 0 := by
                  rw [hrf_col a, hΓ_χ w hw]; split_ifs <;> ring
        have hsub : (∑ ρ : Fin 4,
            ((∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ) -
              modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)) *
              jacobianMat4 χ w ρ a) =
            (∑ ρ : Fin 4, (∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ) * jacobianMat4 χ w ρ a) -
            (∑ ρ : Fin 4, (modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)) *
              jacobianMat4 χ w ρ a) := by
          let A_fn : Fin 4 → ℝ := fun ρ => ∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ
          let B_fn : Fin 4 → ℝ := fun ρ => modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)
          change (∑ ρ : Fin 4, (A_fn ρ - B_fn ρ) * jacobianMat4 χ w ρ a) =
            (∑ ρ : Fin 4, A_fn ρ * jacobianMat4 χ w ρ a) -
            (∑ ρ : Fin 4, B_fn ρ * jacobianMat4 χ w ρ a)
          simp only [Fin.sum_univ_four]; ring
        rw [hsub, h1, h2, (hfac w hw).1, (hgnc w hw).2.2.2 hw1 a, sub_self]
      let diff_fn : Fin 4 → ℝ := fun ρ =>
        (∑ μ : Fin 4, g_W (χ w) μ ρ * K_W (χ w) μ) -
          modelShellGamma4 a₀ (χ w) * pderiv4 ρ modelShellRfn4 (χ w)
      change diff_fn ν = 0
      calc diff_fn ν
          = ∑ ρ : Fin 4, diff_fn ρ * (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) ρ ν := by
              rw [hJ_inv]; simp [Matrix.one_apply]
        _ = ∑ a : Fin 4,
              (∑ ρ : Fin 4, diff_fn ρ * jacobianMat4 χ w ρ a) * (jacobianMat4 χ w)⁻¹ a ν := by
              let J_m : Fin 4 → Fin 4 → ℝ := fun ρ a => jacobianMat4 χ w ρ a
              let Jinv_col : Fin 4 → ℝ := fun a => (jacobianMat4 χ w)⁻¹ a ν
              change (∑ ρ : Fin 4, diff_fn ρ * ∑ a : Fin 4, J_m ρ a * Jinv_col a) =
                ∑ a : Fin 4, (∑ ρ : Fin 4, diff_fn ρ * J_m ρ a) * Jinv_col a
              simp only [Fin.sum_univ_four]; ring
        _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hcon_a a, zero_mul]
    intro x hx ν
    linarith [hpt ν x hx]
  have hK_null : ∀ x ∈ H_W, quadForm4 (g_W x) (K_W x) = 0 := by
    intro x hx
    have hcont : ContinuousOn (fun z => quadForm4 (g_W z) (K_W z)) H_W := by
      have hfn : (fun z => quadForm4 (g_W z) (K_W z)) =
          fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, g_W z μ ν * K_W z μ * K_W z ν := by
        ext z; rfl
      rw [hfn]
      exact (continuousOn_finsetSum Finset.univ fun μ _ => continuousOn_finsetSum Finset.univ fun ν _ =>
        ((hVacW.smooth μ ν).continuousOn.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hK_sm).continuousOn)).mul
          (((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn hK_sm).continuousOn)).mono
          fun _ hy => hy.1
    refine modelShellHorizon_eq_zero_of_nonpole hr₁_pos hcont ?_ x hx
    intro z hz hy
    rcases hcols.1 z hz.1 hy with ⟨w, hw, rfl⟩
    have hw1 : w 1 = 0 := by rw [← (hnp.2.2 w hw).1]; exact hz.2
    have hK_col : ∀ μ : Fin 4,
        K_W (χ w) μ = jacobianMat4 χ w μ 0 - Ω_rot * jacobianMat4 χ w μ 3 := by
      intro μ; rw [(hcols.2 w hw).1 μ, (hcols.2 w hw).2.2 μ]
      simp only [K_W, collarHorizonGen4, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
    have hmat_pb : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4),
        ((jacobianMat4 χ w).transpose * M * jacobianMat4 χ w) p q =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 χ w μ p * M μ ν * jacobianMat4 χ w ν q := by
      intro M p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have hq_eq : quadForm4 (g_W (χ w)) (K_W (χ w)) =
        (pullbackSym2_4 χ g_W w 0 0 - Ω_rot * pullbackSym2_4 χ g_W w 3 0) -
        Ω_rot * (pullbackSym2_4 χ g_W w 0 3 - Ω_rot * pullbackSym2_4 χ g_W w 3 3) := by
      let GM : Matrix (Fin 4) (Fin 4) ℝ := g_W (χ w)
      change (∑ μ : Fin 4, ∑ ν : Fin 4, GM μ ν * K_W (χ w) μ * K_W (χ w) ν) =
        (((jacobianMat4 χ w).transpose * GM * jacobianMat4 χ w) 0 0 -
         Ω_rot * ((jacobianMat4 χ w).transpose * GM * jacobianMat4 χ w) 3 0) -
        Ω_rot * (((jacobianMat4 χ w).transpose * GM * jacobianMat4 χ w) 0 3 -
         Ω_rot * ((jacobianMat4 χ w).transpose * GM * jacobianMat4 χ w) 3 3)
      rw [hmat_pb GM 0 0, hmat_pb GM 3 0, hmat_pb GM 0 3, hmat_pb GM 3 3]
      simp_rw [hK_col]
      simp only [Fin.sum_univ_four]
      ring
    rw [hq_eq, (hfac w hw).1, (hgnc w hw).2.2.2 hw1 0, (hgnc w hw).2.2.2 hw1 3]
    norm_num
  have hK_geod : ∀ x ∈ H_W, covDerivVec4 g_W K_W K_W x = 0 := by
    rw [← hg_W_pb] at hVacW ⊢
    exact modelShell_K_geodesic_aux hVac hVacW ha₀ hr₁_pos hr₁_half hr₁_fn
      hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_sm hG_symm hG_gauge hG_hor0
  exact ⟨hL₀_cov, hL₀_bilin, hL₀_null, hKL₀_one, hL₀_orth_psi, hL₀_geod,
    hK_ne, hK_normal, hK_null, hK_geod⟩

/-- Pullback transfer of the exact NHEK cross-section metric and meridian shift derivative from
`(g, T, Ψ₀)` to `(pullbackSym2_4 Ξ_shell g, modelShellT4, modelShellZ4, modelShellPsi04)`. -/
lemma modelShell_nhek_section_and_meridian_transfer
    {g : Sym2Field4} {T : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ξ_shell : Vec4 → Vec4} {a₀ Ω_rot r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞ_T : ∀ z ∈ modelShellCollar4 r₁, fderiv ℝ Ξ_shell z (modelShellT4 z) = T (Ξ_shell z))
    (hΞ_psi : ∀ r ∈ Ioo (-r₁) r₁, ∀ x ∈ shellO_S2, Ξ_shell (modelShellPsi04 r x) = Ψ₀ r x)
    (hNHEK_Ψ₀ : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_Ψ₀ : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g (Ψ₀ r q))
          (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0))
          (fderiv ℝ (Ψ₀ r) q u))
        0 0) :
    let g_W := pullbackSym2_4 Ξ_shell g
    (∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g_W (modelShellPsi04 0 q))
        (fderiv ℝ (modelShellPsi04 0) q u) (fderiv ℝ (modelShellPsi04 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0)) ∧
    (∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
          (fderiv ℝ (modelShellPsi04 r) q u))
        0 0) := by
  intro g_W
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpen_sh := isOpen_shellO_S2
  have hpsi_props := modelShellPsi04_properties hr₁_pos hr₁_half ha₀
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hfd_psi_eq : ∀ r ∈ Ioo (-r₁) r₁, ∀ q ∈ unitSphere2,
      DifferentiableAt ℝ Ξ_shell (modelShellPsi04 r q) ∧
      DifferentiableAt ℝ (modelShellPsi04 r) q ∧
      ∀ v : Vec3, fderiv ℝ (Ψ₀ r) q v =
        fderiv ℝ Ξ_shell (modelShellPsi04 r q) (fderiv ℝ (modelShellPsi04 r) q v) := by
    intro r hr q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hψ_U : modelShellPsi04 r q ∈ modelShellCollar4 r₁ := hpsi_props.1 r hr q hq_sh
    have hd_Ξ : DifferentiableAt ℝ Ξ_shell (modelShellPsi04 r q) :=
      (hΞ_sm.contDiffAt (hOpenU.mem_nhds hψ_U)).differentiableAt (by simp)
    have hψr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (modelShellPsi04 r) shellO_S2 := by
      have hraw := (contDiffOn_modelShellPsi04 r₁).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨hr, hx⟩)
      exact hraw.congr fun _ _ => rfl
    have hd_ψ : DifferentiableAt ℝ (modelShellPsi04 r) q :=
      (hψr_sm.contDiffAt (hOpen_sh.mem_nhds hq_sh)).differentiableAt (by simp)
    have hev : (Ξ_shell ∘ modelShellPsi04 r) =ᶠ[𝓝 q] Ψ₀ r := by
      filter_upwards [hOpen_sh.mem_nhds hq_sh] with x hx using hΞ_psi r hr x hx
    refine ⟨hd_Ξ, hd_ψ, fun v => ?_⟩
    rw [← hev.fderiv_eq, (hd_Ξ.hasFDerivAt.comp q hd_ψ.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
  refine ⟨?_, ?_⟩
  · intro q hq u w hu hw
    rcases hfd_psi_eq 0 h0_Ioo q hq with ⟨hd_Ξ, _, hfd⟩
    dsimp only [g_W]
    rw [← bilinForm4_pullbackSym2_4_eq hd_Ξ, ← hfd u, ← hfd w,
        hΞ_psi 0 h0_Ioo q (unitSphere2_subset_shellO_S2 hq)]
    exact hNHEK_Ψ₀ q hq u w hu hw
  · intro q hq u hu hmer
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hZ_psi : ∀ r ∈ Ioo (-r₁) r₁,
        modelShellZ4 (modelShellPsi04 r q) =
          fderiv ℝ (modelShellPsi04 r) q (mkVec3 (-q 1) (q 0) 0) := by
      intro r hr
      rcases hfd_psi_eq r hr q hq with ⟨_, hd_ψ, _⟩
      have hrot_d : HasDerivAt (fun θ : ℝ => rotZ3 θ q) (mkVec3 (-q 1) (q 0) 0) 0 := by
        have heq : (fun θ : ℝ => rotZ3 θ q) = fun θ : ℝ =>
            (Real.cos θ * q 0 - Real.sin θ * q 1) • basisVec3 0 +
            (Real.sin θ * q 0 + Real.cos θ * q 1) • basisVec3 1 +
            (q 2) • basisVec3 2 := by
          ext θ i; fin_cases i <;> simp [rotZ3, mkVec3, basisVec3]
        have hv : mkVec3 (-q 1) (q 0) 0 =
            (-q 1) • basisVec3 0 + (q 0) • basisVec3 1 + (0 : ℝ) • basisVec3 2 := by
          ext i; fin_cases i <;> simp [mkVec3, basisVec3]
        rw [heq, hv]
        have hd0 : HasDerivAt (fun θ : ℝ => Real.cos θ * q 0 - Real.sin θ * q 1) (-q 1) 0 := by
          have h1 := ((Real.hasDerivAt_cos 0).mul_const (q 0)).fun_sub
            ((Real.hasDerivAt_sin 0).mul_const (q 1))
          have h2 : -Real.sin 0 * q 0 - Real.cos 0 * q 1 = -q 1 := by simp
          rwa [h2] at h1
        have hd1 : HasDerivAt (fun θ : ℝ => Real.sin θ * q 0 + Real.cos θ * q 1) (q 0) 0 := by
          have h1 := ((Real.hasDerivAt_sin 0).mul_const (q 0)).fun_add
            ((Real.hasDerivAt_cos 0).mul_const (q 1))
          have h2 : Real.cos 0 * q 0 + -Real.sin 0 * q 1 = q 0 := by simp
          rwa [h2] at h1
        exact ((hd0.smul_const _).add (hd1.smul_const _)).add
          ((hasDerivAt_const 0 (q 2)).smul_const _)
      have hrot0 : rotZ3 0 q = q := rotZ3_zero q
      have hd_ψ0 : DifferentiableAt ℝ (modelShellPsi04 r) (rotZ3 0 q) := by rwa [hrot0]
      have hc := hd_ψ0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot_d
      rw [hrot0] at hc
      have hgenZ := (modelShell_flow_generators_and_effectiveness hr₁_pos).2.1
        (modelShellPsi04 r q)
      ext σ
      have hc_σ : HasDerivAt (fun θ : ℝ => modelShellPsi04 r (rotZ3 θ q) σ)
          ((fderiv ℝ (modelShellPsi04 r) q (mkVec3 (-q 1) (q 0) 0)) σ) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) σ).hasFDerivAt.comp_hasDerivAt 0 hc
      have hfn : (fun θ : ℝ => modelShellPsi04 r (rotZ3 θ q) σ) =
          fun θ : ℝ => modelShellFlowZ4 θ (modelShellPsi04 r q) σ := by
        ext θ; rw [hpsi_props.2.2.2.2.1 θ r hr q hq_sh]
      rw [hfn] at hc_σ
      exact (hgenZ σ).unique hc_σ
    have hev_eq : (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (fderiv ℝ (modelShellPsi04 r) q u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => bilinForm4 (g (Ψ₀ r q))
        (T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0))
        (fderiv ℝ (Ψ₀ r) q u)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -r₁ < 0) hr₁_pos] with r hr
      rcases hfd_psi_eq r hr q hq with ⟨hd_Ξ, _, hfd⟩
      have hψ_U : modelShellPsi04 r q ∈ modelShellCollar4 r₁ := hpsi_props.1 r hr q hq_sh
      dsimp only [g_W]
      rw [← bilinForm4_pullbackSym2_4_eq hd_Ξ]
      have hK_push : fderiv ℝ Ξ_shell (modelShellPsi04 r q)
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q)) =
          T (Ψ₀ r q) - Ω_rot • fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0) := by
        unfold collarHorizonGen4
        rw [map_sub, map_smul, hΞ_T _ hψ_U, hZ_psi r hr, ← hfd, hΞ_psi r hr q hq_sh]
      rw [hK_push, ← hfd u, hΞ_psi r hr q hq_sh]
    exact (hMerid_Ψ₀ q hq u hu hmer).congr_of_eventuallyEq hev_eq

/-! ### 3. Axial Lie Derivative Radial Gauge and All-Order Transverse Horizon Jets -/

/-- On `modelNonpoleBox4 r₁`, the pullback of `lieDerivMetric4 modelShellZ4 g_W` by
`modelNonpoleChart4` is the azimuthal coordinate derivative `pderiv4 3` of the pulled-back metric. -/
lemma modelNonpole_pullback_lieDerivZ
    {g_W : Sym2Field4} {r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hgW_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_W z μ ν) (modelShellCollar4 r₁)) :
    ∀ w ∈ modelNonpoleBox4 r₁, ∀ a b : Fin 4,
      pullbackSym2_4 modelNonpoleChart4 (lieDerivMetric4 modelShellZ4 g_W) w a b =
        pderiv4 3 (fun u => pullbackSym2_4 modelNonpoleChart4 g_W u a b) w := by
  let U := modelShellCollar4 r₁
  let B := modelNonpoleBox4 r₁
  let χ := modelNonpoleChart4
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hχ_shift : ∀ (θ : ℝ) (u : Vec4), χ (u + θ • basisVec4 3) = modelShellFlowZ4 θ (χ u) := by
    intro θ u
    have hu0 : (u + θ • basisVec4 3) 0 = u 0 := by rw [add_smul_basisVec4_coord_mc]; simp
    have hu1 : (u + θ • basisVec4 3) 1 = u 1 := by rw [add_smul_basisVec4_coord_mc]; simp
    have hu2 : (u + θ • basisVec4 3) 2 = u 2 := by rw [add_smul_basisVec4_coord_mc]; simp
    have hu3 : (u + θ • basisVec4 3) 3 = u 3 + θ := by rw [add_smul_basisVec4_coord_mc]; simp
    have hrot_smul : ∀ (c : ℝ) (v : Vec3), rotZ3 θ (c • v) = c • rotZ3 θ v := by
      intro c v; ext i; fin_cases i <;> simp [rotZ3, mkVec3] <;> ring
    dsimp only [χ, modelNonpoleChart4, modelShellFlowZ4]
    rw [hu0, hu1, hu2, hu3, mkShell4_zero, spatialVec3_mkShell4, hrot_smul,
        rotZ3_sphereChart2]
  have hJχ_sm := contDiffOn_jacobianMat4 hOpenB hnp.1
  have hgχ_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => pullbackSym2_4 χ g_W u a b) B := by
    intro a b
    have hfn : (fun u => pullbackSym2_4 χ g_W u a b) =
        fun u => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 χ u μ a * g_W (χ u) μ ν * jacobianMat4 χ u ν b := by
      ext u; unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hJχ_sm μ a).mul ((hgW_sm μ ν).comp hnp.1 hnp.2.1)).mul (hJχ_sm ν b)
  intro w hw a b
  have hz_U : χ w ∈ U := hnp.2.1 hw
  have hpb_θ : ∀ θ : ℝ,
      pullbackSym2_4 χ g_W (w + θ • basisVec4 3) a b =
        pullbackSym2_4 χ (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) w a b := by
    intro θ
    have hwθ_B : w + θ • basisVec4 3 ∈ B := by
      refine ⟨?_, ?_⟩
      · change (w + θ • basisVec4 3) 1 ∈ Ioo (-r₁) r₁
        rw [add_smul_basisVec4_coord_mc]; simpa using hw.1
      · change (w + θ • basisVec4 3) 2 ∈ Ioo (-1 : ℝ) 1
        rw [add_smul_basisVec4_coord_mc]; simpa using hw.2
    have hd_sh : DifferentiableAt ℝ (fun u : Vec4 => u + θ • basisVec4 3) w :=
      (differentiableAt_id.add (differentiableAt_const _))
    have hd_χ_wθ : DifferentiableAt ℝ χ (w + θ • basisVec4 3) :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hwθ_B)).differentiableAt (by simp)
    have hd_χ_w : DifferentiableAt ℝ χ w :=
      (hnp.1.contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
    have hd_flZ : DifferentiableAt ℝ (modelShellFlowZ4 θ) (χ w) :=
      ((contDiff_modelShellFlowZ4.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt
    have htr_id : pullbackSym2_4 χ g_W (w + θ • basisVec4 3) =
        pullbackSym2_4 (fun u : Vec4 => u + θ • basisVec4 3) (pullbackSym2_4 χ g_W) w := by
      unfold pullbackSym2_4
      rw [jacobianMat4_add_const (θ • basisVec4 3) w, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one]
    have hcomp_fn : χ ∘ (fun u : Vec4 => u + θ • basisVec4 3) = modelShellFlowZ4 θ ∘ χ :=
      funext fun u => hχ_shift θ u
    have hmat_eq : pullbackSym2_4 χ g_W (w + θ • basisVec4 3) =
        pullbackSym2_4 χ (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) w := by
      rw [htr_id, pullbackSym2_4_comp_eq hd_sh hd_χ_wθ, hcomp_fn,
          ← pullbackSym2_4_comp_eq hd_χ_w hd_flZ]
    exact congr_fun (congr_fun hmat_eq a) b
  have hd_gχ : DifferentiableAt ℝ (fun u => pullbackSym2_4 χ g_W u a b) w :=
    ((hgχ_sm a b).contDiffAt (hOpenB.mem_nhds hw)).differentiableAt (by simp)
  have hlhs_d : HasDerivAt (fun θ : ℝ => pullbackSym2_4 χ g_W (w + θ • basisVec4 3) a b)
      (pderiv4 3 (fun u => pullbackSym2_4 χ g_W u a b) w) 0 := by
    have hlin : HasDerivAt (fun θ : ℝ => w + θ • basisVec4 3) (basisVec4 3) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) w).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 3))
      simpa only [id_eq, zero_add, one_smul] using h1
    have hd' : DifferentiableAt ℝ (fun u => pullbackSym2_4 χ g_W u a b)
        (w + (0 : ℝ) • basisVec4 3) := by
      have h0 : w + (0 : ℝ) • basisVec4 3 = w := by simp
      rwa [h0]
    have hc := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
    have h0 : w + (0 : ℝ) • basisVec4 3 = w := by simp
    rw [h0] at hc
    exact hc
  have hfl_props := modelShell_flow_and_invariance_properties r₁ 1
  have hgenZ := (modelShell_flow_generators_and_effectiveness hr₁_pos).2.1
  have hd_pbZ : ∀ μ ν : Fin 4,
      HasDerivAt (fun θ : ℝ => pullbackSym2_4 (modelShellFlowZ4 θ) g_W (χ w) μ ν)
        (lieDerivMetric4 modelShellZ4 g_W (χ w) μ ν) 0 :=
    fun μ ν => hasDerivAt_pullbackSym2_4_zero hOpenU contDiff_modelShellFlowZ4.contDiffOn
      (fun z _ => hfl_props.2.2.2.2.2.2.2.2.1 z)
      (fun z _ σ => hgenZ z σ)
      (fun p q => (hgW_sm p q).differentiableOn (by simp))
      hz_U μ ν
  have hrhs_d : HasDerivAt
      (fun θ : ℝ => pullbackSym2_4 χ (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) w a b)
      (pullbackSym2_4 χ (lieDerivMetric4 modelShellZ4 g_W) w a b) 0 := by
    have hmat_entry : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        ((jacobianMat4 χ w).transpose * M * jacobianMat4 χ w) a b =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 χ w μ a * (M μ ν * jacobianMat4 χ w ν b) := by
      intro M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have hfn : (fun θ : ℝ => pullbackSym2_4 χ (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) w a b) =
        fun θ : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 χ w μ a *
            (pullbackSym2_4 (modelShellFlowZ4 θ) g_W (χ w) μ ν * jacobianMat4 χ w ν b) :=
      funext fun θ => hmat_entry (pullbackSym2_4 (modelShellFlowZ4 θ) g_W (χ w))
    have hval : pullbackSym2_4 χ (lieDerivMetric4 modelShellZ4 g_W) w a b =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 χ w μ a *
            (lieDerivMetric4 modelShellZ4 g_W (χ w) μ ν * jacobianMat4 χ w ν b) :=
      hmat_entry (lieDerivMetric4 modelShellZ4 g_W (χ w))
    rw [hfn, hval]
    exact HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      ((hd_pbZ μ ν).mul_const (jacobianMat4 χ w ν b)).const_mul (jacobianMat4 χ w μ a)
  have hfn_eq : (fun θ : ℝ => pullbackSym2_4 χ g_W (w + θ • basisVec4 3) a b) =
      fun θ : ℝ => pullbackSym2_4 χ (pullbackSym2_4 (modelShellFlowZ4 θ) g_W) w a b :=
    funext hpb_θ
  rw [hfn_eq] at hlhs_d
  exact (hrhs_d.unique hlhs_d)

private def iterPderiv1_mc : ℕ → (Vec4 → ℝ) → Vec4 → ℝ
  | 0, h => h
  | m + 1, h => pderiv4 1 (iterPderiv1_mc m h)

private lemma iterPderiv1_mc_succ_right (m : ℕ) (h : Vec4 → ℝ) :
    iterPderiv1_mc (m + 1) h = iterPderiv1_mc m (pderiv4 1 h) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change pderiv4 1 (iterPderiv1_mc (m + 1) h) = pderiv4 1 (iterPderiv1_mc m (pderiv4 1 h))
      rw [ih]

/-- Radial gauge `(ℒ_{Z_W} g_W)(L₀_W, ·) = 0` on `modelShellCollar4 r₁` and all-order transverse
jet vanishing `iterLieScalar4 m L₀_W (ℒ_{Z_W} g_W) = 0` on `modelShellHorizon4 r₁`. -/
lemma modelShell_lieDerivZ_radial_and_jets
    {g : Sym2Field4} {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hVacW : SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁))
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => pullbackSym2_4 Ξ_aff g z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor0 : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 0 0 = 0 ∧ G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0)
    (hjets_aff : ∀ k : ℕ, ∀ α β : Fin 4,
      IsAxialFlatUpTo (affineGncRegSet4 (pullbackSym2_4 Ξ_aff g) Ξ_aff r_aff0) k
        (fun w => pullbackSym2_4 Ξ_aff g w α β)) :
    let U := modelShellCollar4 r₁
    let H_W := modelShellHorizon4 r₁
    let g_W := pullbackSym2_4 Ξ_shell g
    let L₀_W := modelShellL04 a₀
    (∀ z ∈ U, ∀ ν : Fin 4,
      ∑ μ : Fin 4, L₀_W z μ * lieDerivMetric4 modelShellZ4 g_W z μ ν = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H_W, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀_W (fun z => lieDerivMetric4 modelShellZ4 g_W z μ ν) x = 0) := by
  intro U H_W g_W L₀_W
  let G_aff := pullbackSym2_4 Ξ_aff g
  let τ := modelToAffineChart4 a₀ Ω_rot
  let χ := modelNonpoleChart4
  let B := modelNonpoleBox4 r₁
  let π_W : Sym2Field4 := lieDerivMetric4 modelShellZ4 g_W
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h1 : 2 * a₀ ^ 2 * r₁ ≤ 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left hr₁_fn (by positivity)
    have h2 : 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) = (2 / 3 : ℝ) * r_aff0 := by
      field_simp [ha₀.ne']
    have hr0_nn : 0 ≤ r_aff0 := by
      have h3 : 0 < r_aff0 / (3 * a₀ ^ 2) * (3 * a₀ ^ 2) :=
        mul_pos (lt_of_lt_of_le hr₁_pos hr₁_fn) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      exact h3.le
    linarith
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₁_pos hr₁_half ha₀
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  have hfac := modelNonpole_pullback_factorization_and_reg hVac ha₀ hr₁_pos hr₁_half hr₁_fn
    hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_symm hG_gauge
  have hG_det_B : ∀ w ∈ B, (G_aff (τ w)).det ≠ 0 := by
    intro w hw
    have hreg := (hfac w hw).2.1
    change ((jacobianMat4 Ξ_aff (τ w)).transpose * g (Ξ_aff (τ w)) *
      jacobianMat4 Ξ_aff (τ w)).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hreg.2.2 (hVac.lorentzian _ (hΞa_maps hreg.1)).det_neg.ne)
      hreg.2.2
  have hgnc := modelNonpole_boostedGnc_entries ha₀ hr₁_aff hG_sm hG_symm hG_det_B hG_gauge hG_hor0
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨_, _, _, hL₀_sm⟩
  have hpb_π := modelNonpole_pullback_lieDerivZ hr₁_pos hr₁_half hVacW.smooth
  have hπW_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => π_W z μ ν) U := by
    intro μ ν
    have hZ_coord : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => modelShellZ4 z σ) U :=
      fun σ => ((EuclideanSpace.proj (𝕜 := ℝ) σ).contDiff.comp contDiff_modelShellZ4).contDiffOn
    unfold π_W lieDerivMetric4
    exact ((ContDiffOn.sum fun σ _ =>
        (hZ_coord σ).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hVacW.smooth μ ν) σ)).add
      (ContDiffOn.sum fun σ _ =>
        (hVacW.smooth σ ν).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord σ) μ))).add
      (ContDiffOn.sum fun σ _ =>
        (hVacW.smooth μ σ).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord σ) ν))
  have hΓ_χ : ∀ u ∈ B, modelShellGamma4 a₀ (χ u) = a₀ ^ 2 * (1 + (u 2) ^ 2) := by
    intro u hu
    unfold modelShellGamma4
    rw [(hnp.2.2 u hu).2.1]
    simp [sphereChart2]
  -- 1. Radial gauge (ℒ_{Z_W} g_W)(L₀_W, ·) = 0 on U
  have hrad_gauge : ∀ z ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀_W z μ * π_W z μ ν = 0 := by
    have hpt : ∀ ν : Fin 4, ∀ z ∈ U, ∑ μ : Fin 4, L₀_W z μ * π_W z μ ν = 0 := by
      intro ν
      have hcont : ContinuousOn (fun z => ∑ μ : Fin 4, L₀_W z μ * π_W z μ ν) U :=
        continuousOn_finsetSum Finset.univ fun μ _ =>
          (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hL₀_sm).continuousOn).mul
            (hπW_sm μ ν).continuousOn
      refine modelShell_eq_zero_of_nonpole hr₁_half hcont fun z hz hy => ?_
      rcases hcols.1 z hz hy with ⟨w, hw, rfl⟩
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
      have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
      have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      have hL_eq : ∀ μ : Fin 4, L₀_W (χ w) μ = Γ⁻¹ * jacobianMat4 χ w μ 1 := by
        intro μ
        have h1 := (hcols.2 w hw).2.1 μ
        rw [hΓ_χ w hw] at h1
        dsimp only [Γ] at h1 ⊢
        field_simp [hΓ_pos.ne'] at h1 ⊢
        linarith
      have hcon_b : ∀ b : Fin 4,
          ∑ ρ : Fin 4, (∑ μ : Fin 4, L₀_W (χ w) μ * π_W (χ w) μ ρ) * jacobianMat4 χ w ρ b = 0 := by
        intro b
        have hpb : ∑ ρ : Fin 4, (∑ μ : Fin 4, L₀_W (χ w) μ * π_W (χ w) μ ρ) *
            jacobianMat4 χ w ρ b = Γ⁻¹ * pullbackSym2_4 χ π_W w 1 b := by
          simp_rw [hL_eq]
          unfold pullbackSym2_4
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
          ring
        rw [hpb, hpb_π w hw 1 b]
        have hev_1b : (fun u => pullbackSym2_4 χ g_W u 1 b) =ᶠ[𝓝 w]
            fun u : Vec4 => if b = 0 then a₀ ^ 2 * (1 + (u 2) ^ 2) else 0 := by
          filter_upwards [hOpenB.mem_nhds hw] with u hu
          rw [(hfac u hu).1]
          have hg1 := (hgnc u hu).1
          revert b; refine forall_fin4_mc ?_ ?_ ?_ ?_
          · simp [hg1.1]
          · simp [hg1.2.2.1]
          · simp [hg1.2.2.2.1]
          · simp [hg1.2.2.2.2.2.1]
        have hpd3_0 : pderiv4 3 (fun u => pullbackSym2_4 χ g_W u 1 b) w = 0 := by
          unfold pderiv4; rw [hev_1b.fderiv_eq]
          change pderiv4 3 (fun u : Vec4 => if b = 0 then a₀ ^ 2 * (1 + (u 2) ^ 2) else 0) w = 0
          have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec4 => u 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
          have hd_b : DifferentiableAt ℝ
              (fun u : Vec4 => if b = 0 then a₀ ^ 2 * (1 + (u 2) ^ 2) else 0) w := by
            by_cases hb0 : b = 0
            · simp only [hb0, ↓reduceIte]
              exact ((contDiff_const.mul (contDiff_const.add (p2.pow 2))).differentiable
                (by simp)).differentiableAt
            · simp only [hb0, ↓reduceIte]; exact differentiableAt_const 0
          apply pderiv4_eq_of_hasDerivAt_line 3 hd_b
          have hfn : (fun t : ℝ => if b = 0 then a₀ ^ 2 * (1 + ((w + t • basisVec4 3) 2) ^ 2)
              else 0) = fun _ => if b = 0 then a₀ ^ 2 * (1 + (w 2) ^ 2) else 0 := by
            ext t; rw [add_smul_basisVec4_coord_mc]; simp
          rw [hfn]; exact hasDerivAt_const 0 _
        rw [hpd3_0, mul_zero]
      calc (∑ μ : Fin 4, L₀_W (χ w) μ * π_W (χ w) μ ν)
          = ∑ ρ : Fin 4, (∑ μ : Fin 4, L₀_W (χ w) μ * π_W (χ w) μ ρ) *
              (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) ρ ν := by
              rw [hJ_inv]; simp [Matrix.one_apply]
        _ = ∑ b : Fin 4,
              (∑ ρ : Fin 4, (∑ μ : Fin 4, L₀_W (χ w) μ * π_W (χ w) μ ρ) *
                jacobianMat4 χ w ρ b) * (jacobianMat4 χ w)⁻¹ b ν := by
              simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
        _ = 0 := by simp_rw [hcon_b, zero_mul]; simp
    intro z hz ν; exact hpt ν z hz
  -- 2. All-order transverse jets on H_W
  have hiterLie_sm : ∀ (m : ℕ) {f : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) (iterLieScalar4 m L₀_W f) U := by
    intro m
    induction m with
    | zero => intro f hf; exact hf
    | succ m ih =>
        intro f hf
        have ihm := ih hf
        change ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => ∑ μ : Fin 4, L₀_W x μ * pderiv4 μ (iterLieScalar4 m L₀_W f) x) U
        exact ContDiffOn.sum fun μ _ =>
          (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hL₀_sm).mul
            (contDiffOn_pderiv4_of_isOpen hOpenU ihm μ))
  have hiter1_sm : ∀ (m : ℕ) {h : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) h B → ContDiffOn ℝ (⊤ : ℕ∞) (iterPderiv1_mc m h) B := by
    intro m
    induction m with
    | zero => intro h hh; exact hh
    | succ m ih => intro h hh; exact contDiffOn_pderiv4_of_isOpen hOpenB (ih hh) 1
  have hiterLie_χ : ∀ (m : ℕ) {f : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f U →
      ∀ u ∈ B, iterLieScalar4 m L₀_W f (χ u) =
        ((a₀ ^ 2 * (1 + (u 2) ^ 2))⁻¹) ^ m * iterPderiv1_mc m (f ∘ χ) u := by
    intro m
    induction m with
    | zero => intro f _ u _; simp [iterLieScalar4, iterPderiv1_mc]
    | succ m ih =>
        intro f hf u hu
        have hfm_sm := hiterLie_sm m hf
        have hfχ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ χ) B := hf.comp hnp.1 hnp.2.1
        have hit_sm := hiter1_sm m hfχ_sm
        let Γfn : Vec4 → ℝ := fun v => a₀ ^ 2 * (1 + (v 2) ^ 2)
        have hΓ_pos : ∀ v : Vec4, 0 < Γfn v := fun v => by dsimp only [Γfn]; positivity
        have hL_col : ∀ μ : Fin 4, L₀_W (χ u) μ = (Γfn u)⁻¹ * jacobianMat4 χ u μ 1 := by
          intro μ
          have h1 := (hcols.2 u hu).2.1 μ
          rw [hΓ_χ u hu] at h1
          dsimp only [Γfn]
          field_simp [(hΓ_pos u).ne'] at h1 ⊢
          linarith
        have hd_fm : DifferentiableAt ℝ (iterLieScalar4 m L₀_W f) (χ u) :=
          (hfm_sm.contDiffAt (hOpenU.mem_nhds (hnp.2.1 hu))).differentiableAt (by simp)
        have hstep1 : iterLieScalar4 (m + 1) L₀_W f (χ u) =
            (Γfn u)⁻¹ * pderiv4 1 ((iterLieScalar4 m L₀_W f) ∘ χ) u := by
          change (∑ μ : Fin 4, L₀_W (χ u) μ * pderiv4 μ (iterLieScalar4 m L₀_W f) (χ u)) =
            (Γfn u)⁻¹ * pderiv4 1 (fun w => iterLieScalar4 m L₀_W f (modelNonpoleChart4 w)) u
          rw [pderiv4_comp_vec4 hOpenB hnp.1 hu hd_fm 1]
          simp_rw [hL_col]
          simp only [Fin.sum_univ_four]; ring
        have hev_ih : ((iterLieScalar4 m L₀_W f) ∘ χ) =ᶠ[𝓝 u]
            fun v => ((Γfn v)⁻¹) ^ m * iterPderiv1_mc m (f ∘ χ) v := by
          filter_upwards [hOpenB.mem_nhds hu] with v hv using ih hf v hv
        have hc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => ((Γfn v)⁻¹) ^ m) := by
          have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => v 2) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
          exact ((contDiff_const.mul (contDiff_const.add (p2.pow 2))).inv
            fun v => (hΓ_pos v).ne').pow m
        have hd_c : DifferentiableAt ℝ (fun v : Vec4 => ((Γfn v)⁻¹) ^ m) u :=
          (hc_sm.differentiable (by simp)).differentiableAt
        have hpd_c : pderiv4 1 (fun v : Vec4 => ((Γfn v)⁻¹) ^ m) u = 0 := by
          apply pderiv4_eq_of_hasDerivAt_line 1 hd_c
          have hfn : (fun t : ℝ => ((Γfn (u + t • basisVec4 1))⁻¹) ^ m) =
              fun _ => ((Γfn u)⁻¹) ^ m := by
            ext t; dsimp only [Γfn]; rw [add_smul_basisVec4_coord_mc]; simp
          rw [hfn]; exact hasDerivAt_const 0 _
        have hd_it : DifferentiableAt ℝ (iterPderiv1_mc m (f ∘ χ)) u :=
          (hit_sm.contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)
        have hpd_rhs : pderiv4 1 ((iterLieScalar4 m L₀_W f) ∘ χ) u =
            ((Γfn u)⁻¹) ^ m * iterPderiv1_mc (m + 1) (f ∘ χ) u := by
          have h1 : pderiv4 1 ((iterLieScalar4 m L₀_W f) ∘ χ) u =
              pderiv4 1 (fun v => ((Γfn v)⁻¹) ^ m * iterPderiv1_mc m (f ∘ χ) v) u := by
            unfold pderiv4; rw [hev_ih.fderiv_eq]
          rw [h1, pderiv4_mul hd_c hd_it 1, hpd_c, zero_mul, zero_add]
          rfl
        rw [hstep1, hpd_rhs, pow_succ']
        ring
  -- Flatness predicate and closure under sums and C^∞ multiplication on B
  let IsFlat1B : ℕ → (Vec4 → ℝ) → Prop := fun m h =>
    ContDiffOn ℝ (⊤ : ℕ∞) h B ∧
    ∀ k ≤ m, ∀ w ∈ B, w 1 = 0 → iterPderiv1_mc k h w = 0
  have hiter1_add : ∀ (k : ℕ) {h₁ h₂ : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) h₁ B → ContDiffOn ℝ (⊤ : ℕ∞) h₂ B →
      ∀ u ∈ B, iterPderiv1_mc k (fun v => h₁ v + h₂ v) u =
        iterPderiv1_mc k h₁ u + iterPderiv1_mc k h₂ u := by
    intro k
    induction k with
    | zero => intro h₁ h₂ _ _ u _; rfl
    | succ k ih =>
        intro h₁ h₂ hh₁ hh₂ u hu
        have hev : iterPderiv1_mc k (fun v => h₁ v + h₂ v) =ᶠ[𝓝 u]
            fun v => iterPderiv1_mc k h₁ v + iterPderiv1_mc k h₂ v := by
          filter_upwards [hOpenB.mem_nhds hu] with v hv using ih hh₁ hh₂ v hv
        have hd₁ : DifferentiableAt ℝ (iterPderiv1_mc k h₁) u :=
          ((hiter1_sm k hh₁).contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)
        have hd₂ : DifferentiableAt ℝ (iterPderiv1_mc k h₂) u :=
          ((hiter1_sm k hh₂).contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)
        change pderiv4 1 (iterPderiv1_mc k (fun v => h₁ v + h₂ v)) u = _
        have heq_p : pderiv4 1 (iterPderiv1_mc k (fun v => h₁ v + h₂ v)) u =
            pderiv4 1 (fun v => iterPderiv1_mc k h₁ v + iterPderiv1_mc k h₂ v) u := by
          unfold pderiv4; rw [hev.fderiv_eq]
        rw [heq_p, pderiv4_add_mc hd₁ hd₂ 1]
        rfl
  have hzero_it : ∀ (k : ℕ) (w : Vec4), iterPderiv1_mc k (fun _ => (0 : ℝ)) w = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro w
        have hfn : iterPderiv1_mc k (fun _ : Vec4 => (0 : ℝ)) = fun _ => (0 : ℝ) := funext ih
        change pderiv4 1 (iterPderiv1_mc k (fun _ => (0 : ℝ))) w = 0
        rw [hfn]; unfold pderiv4; rw [fderiv_const_apply, zero_apply]
  have hFlat_zero : ∀ m : ℕ, IsFlat1B m (fun _ => (0 : ℝ)) :=
    fun _ => ⟨contDiffOn_const, fun k _ w _ _ => hzero_it k w⟩
  have hFlat_add : ∀ {m : ℕ} {h₁ h₂ : Vec4 → ℝ},
      IsFlat1B m h₁ → IsFlat1B m h₂ → IsFlat1B m (fun u => h₁ u + h₂ u) := by
    intro m h₁ h₂ hh₁ hh₂
    refine ⟨hh₁.1.add hh₂.1, fun k hk w hw hw1 => ?_⟩
    rw [hiter1_add k hh₁.1 hh₂.1 w hw, hh₁.2 k hk w hw hw1, hh₂.2 k hk w hw hw1, add_zero]
  have hFlat_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (m : ℕ) (F : ι → Vec4 → ℝ),
      (∀ i ∈ s, IsFlat1B m (F i)) → IsFlat1B m (fun u => ∑ i ∈ s, F i u) := by
    intro ι _ s m F
    refine Finset.induction_on s ?_ ?_
    · intro _; simpa using hFlat_zero m
    · intro a s has ih hall
      have h1 := hall a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hall i (Finset.mem_insert_of_mem hi)
      have hsum := hFlat_add h1 h2
      refine ⟨hsum.1.congr fun u _ => by simp [Finset.sum_insert has], fun k hk w hw hw1 => ?_⟩
      have hev : (fun u => ∑ i ∈ insert a s, F i u) = fun u => F a u + ∑ i ∈ s, F i u := by
        ext u; exact Finset.sum_insert has
      rw [hev]
      exact hsum.2 k hk w hw hw1
  have hFlat_mul : ∀ (m : ℕ) {c h : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) c B → IsFlat1B m h → IsFlat1B m (fun u => c u * h u) := by
    intro m
    induction m with
    | zero =>
        intro c h hc hh
        refine ⟨hc.mul hh.1, fun k hk w hw hw1 => ?_⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        have hh0 : h w = 0 := hh.2 0 le_rfl w hw hw1
        change c w * h w = 0
        rw [hh0, mul_zero]
    | succ m ih =>
        intro c h hc hh
        refine ⟨hc.mul hh.1, fun k hk w hw hw1 => ?_⟩
        cases k with
        | zero =>
            have hh0 : h w = 0 := hh.2 0 (Nat.zero_le _) w hw hw1
            change c w * h w = 0
            rw [hh0, mul_zero]
        | succ j =>
            have hj : j ≤ m := Nat.le_of_succ_le_succ hk
            have hh_m : IsFlat1B m h :=
              ⟨hh.1, fun l hl => hh.2 l (Nat.le_succ_of_le hl)⟩
            have hp1_h : IsFlat1B m (pderiv4 1 h) := by
              refine ⟨contDiffOn_pderiv4_of_isOpen hOpenB hh.1 1, fun l hl u hu hu1 => ?_⟩
              rw [← iterPderiv1_mc_succ_right l h]
              exact hh.2 (l + 1) (Nat.succ_le_succ hl) u hu hu1
            have hterm1 := ih (contDiffOn_pderiv4_of_isOpen hOpenB hc 1) hh_m
            have hterm2 := ih hc hp1_h
            have hcomb := hFlat_add hterm1 hterm2
            rw [iterPderiv1_mc_succ_right j (fun u => c u * h u)]
            have hev_p1 : ∀ u ∈ B, pderiv4 1 (fun v => c v * h v) u =
                pderiv4 1 c u * h u + c u * pderiv4 1 h u := fun u hu =>
              pderiv4_mul ((hc.contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp))
                ((hh.1.contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)) 1
            have hev_it : ∀ (l : ℕ), ∀ u ∈ B,
                iterPderiv1_mc l (pderiv4 1 (fun v => c v * h v)) u =
                  iterPderiv1_mc l (fun v => pderiv4 1 c v * h v + c v * pderiv4 1 h v) u := by
              intro l
              induction l with
              | zero => intro u hu; exact hev_p1 u hu
              | succ l ihl =>
                  intro u hu
                  have hev_loc : iterPderiv1_mc l (pderiv4 1 (fun v => c v * h v)) =ᶠ[𝓝 u]
                      iterPderiv1_mc l (fun v => pderiv4 1 c v * h v + c v * pderiv4 1 h v) := by
                    filter_upwards [hOpenB.mem_nhds hu] with v hv using ihl v hv
                  change (fderiv ℝ (iterPderiv1_mc l (pderiv4 1 (fun v => c v * h v))) u) (basisVec4 1) =
                      (fderiv ℝ (iterPderiv1_mc l (fun v => pderiv4 1 c v * h v + c v * pderiv4 1 h v)) u) (basisVec4 1)
                  rw [hev_loc.fderiv_eq]
            rw [hev_it j w hw]
            exact hcomb.2 j hj w hw hw1
  -- Transverse flatness of pderiv4 3 (G_aff · α β) ∘ τ on B
  have hFlat_G3 : ∀ (m : ℕ) (α β : Fin 4),
      IsFlat1B m (fun u => pderiv4 3 (fun z => G_aff z α β) (τ u)) := by
    intro m α β
    let F3 : Vec4 → ℝ := pderiv4 3 (fun z => G_aff z α β)
    have hF3_sm : ContDiffOn ℝ (⊤ : ℕ∞) F3 (affineGncBox4 r_aff0) :=
      contDiffOn_pderiv4_of_isOpen hOpenBox (hG_sm α β) 3
    have hcomp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (F3 ∘ τ) B := hF3_sm.comp hτ.1.contDiffOn hτ.2.1
    have hchain_k : ∀ (k : ℕ), ∀ u ∈ B,
        iterPderiv1_mc k (F3 ∘ τ) u =
          (a₀ ^ 2 * (1 + (u 2) ^ 2)) ^ k *
            iterPderiv4 (List.replicate k 1) F3 (τ u) := by
      intro k
      induction k with
      | zero => intro u _; simp [iterPderiv1_mc]
      | succ k ih =>
          intro u hu
          have hev_ih : iterPderiv1_mc k (F3 ∘ τ) =ᶠ[𝓝 u]
              fun v => (a₀ ^ 2 * (1 + (v 2) ^ 2)) ^ k *
                iterPderiv4 (List.replicate k 1) F3 (τ v) := by
            filter_upwards [hOpenB.mem_nhds hu] with v hv using ih v hv
          let Γfn : Vec4 → ℝ := fun v => a₀ ^ 2 * (1 + (v 2) ^ 2)
          have hΓpow_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => (Γfn v) ^ k) := by
            have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : Vec4 => v 2) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
            exact (contDiff_const.mul (contDiff_const.add (p2.pow 2))).pow k
          have hd_Γ : DifferentiableAt ℝ (fun v : Vec4 => (Γfn v) ^ k) u :=
            (hΓpow_sm.differentiable (by simp)).differentiableAt
          have hpd_Γ : pderiv4 1 (fun v : Vec4 => (Γfn v) ^ k) u = 0 := by
            apply pderiv4_eq_of_hasDerivAt_line 1 hd_Γ
            have hfn : (fun t : ℝ => (Γfn (u + t • basisVec4 1)) ^ k) =
                fun _ => (Γfn u) ^ k := by
              ext t; dsimp only [Γfn]; rw [add_smul_basisVec4_coord_mc]; simp
            rw [hfn]; exact hasDerivAt_const 0 _
          let Gk : Vec4 → ℝ := iterPderiv4 (List.replicate k 1) F3
          have hGk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Gk (affineGncBox4 r_aff0) :=
            contDiffOn_iterPderiv4 hOpenBox hF3_sm (List.replicate k 1)
          have hd_Gk_τ : DifferentiableAt ℝ (Gk ∘ τ) u :=
            (((hGk_sm.comp hτ.1.contDiffOn hτ.2.1).contDiffAt
              (hOpenB.mem_nhds hu)).differentiableAt (by simp))
          have hd_Gk : DifferentiableAt ℝ Gk (τ u) :=
            (hGk_sm.contDiffAt (hOpenBox.mem_nhds (hτ.2.1 hu))).differentiableAt (by simp)
          have hpd_Gk : pderiv4 1 (Gk ∘ τ) u = Γfn u * pderiv4 1 Gk (τ u) := by
            change pderiv4 1 (fun w => Gk (modelToAffineChart4 a₀ Ω_rot w)) u = _
            rw [pderiv4_comp_vec4 hOpenB hτ.1.contDiffOn hu hd_Gk 1, (hτ.2.2 u).1]
            simp only [modelToAffineJacMat4, Fin.sum_univ_four, Matrix.of_apply,
              Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Matrix.empty_val', zero_mul, zero_add]
            norm_num; dsimp only [Γfn, τ]
          change pderiv4 1 (iterPderiv1_mc k (F3 ∘ τ)) u = _
          have heq_p : pderiv4 1 (iterPderiv1_mc k (F3 ∘ τ)) u =
              pderiv4 1 (fun v => (Γfn v) ^ k * (Gk ∘ τ) v) u := by
            unfold pderiv4; rw [hev_ih.fderiv_eq]; rfl
          rw [heq_p, pderiv4_mul hd_Γ hd_Gk_τ 1, hpd_Γ, zero_mul, zero_add, hpd_Gk]
          dsimp only [Γfn, Gk]
          rw [List.replicate_succ, iterPderiv4_cons, pow_succ]
          ring
    refine ⟨hcomp_sm, fun k hk w hw hw1 => ?_⟩
    change iterPderiv1_mc k (F3 ∘ τ) w = 0
    rw [hchain_k k w hw]
    have hreg : τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 := (hfac w hw).2.1
    have hza1 : (τ w) 1 = 0 := by simp [τ, modelToAffineChart4, hw1]
    have hcnt : (List.replicate k (1 : Fin 4)).count 1 ≤ m := by
      rw [List.count_replicate_self]; exact hk
    have hzero := (hjets_aff m α β).2.2.2 (List.replicate k 1) hcnt (τ w) hreg hza1
    dsimp only [F3]; rw [hzero, mul_zero]
  -- Express π_W (χ u) μ ν on B in terms of pderiv4 3 (G_aff · α β) (τ u)
  have hJχ_sm := contDiffOn_jacobianMat4 hOpenB hnp.1
  have hJχ_inv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (jacobianMat4 χ u)⁻¹ a μ) B :=
    fun a μ => contDiffOn_matrix4_inv hJχ_sm (fun u hu => (hnp.2.2 u hu).2.2) a μ
  have hJτ_mat_sm : ∀ α a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun u => modelToAffineJacMat4 a₀ Ω_rot u α a) B := by
    intro α a
    have heq : (fun u => modelToAffineJacMat4 a₀ Ω_rot u α a) =
        fun u => jacobianMat4 τ u α a := by
      ext u; rw [(hτ.2.2 u).1]
    rw [heq]
    exact contDiffOn_jacobianMat4 hOpenB hτ.1.contDiffOn α a
  have hpb_π_formula : ∀ u ∈ B, ∀ a b : Fin 4,
      pullbackSym2_4 χ π_W u a b =
        ∑ α : Fin 4, ∑ β : Fin 4,
          modelToAffineJacMat4 a₀ Ω_rot u α a *
            pderiv4 3 (fun z => G_aff z α β) (τ u) *
            modelToAffineJacMat4 a₀ Ω_rot u β b := by
    intro u hu a b
    rw [hpb_π u hu a b]
    have hmat_τ : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, ∀ v : Vec4,
        ((modelToAffineJacMat4 a₀ Ω_rot v).transpose * M * modelToAffineJacMat4 a₀ Ω_rot v) a b =
          ∑ α : Fin 4, ∑ β : Fin 4,
            modelToAffineJacMat4 a₀ Ω_rot v α a * M α β *
              modelToAffineJacMat4 a₀ Ω_rot v β b := by
      intro M v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have hev : (fun v => pullbackSym2_4 χ g_W v a b) =ᶠ[𝓝 u]
        fun v => ∑ α : Fin 4, ∑ β : Fin 4,
          modelToAffineJacMat4 a₀ Ω_rot v α a * G_aff (τ v) α β *
            modelToAffineJacMat4 a₀ Ω_rot v β b := by
      filter_upwards [hOpenB.mem_nhds hu] with v hv
      rw [(hfac v hv).1]
      change ((jacobianMat4 τ v).transpose * G_aff (τ v) * jacobianMat4 τ v) a b = _
      rw [(hτ.2.2 v).1]
      exact hmat_τ (G_aff (τ v)) v
    have hpd_eq : pderiv4 3 (fun v => pullbackSym2_4 χ g_W v a b) u =
        pderiv4 3 (fun v => ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
          modelToAffineJacMat4 a₀ Ω_rot v p.1 a * G_aff (τ v) p.1 p.2 *
            modelToAffineJacMat4 a₀ Ω_rot v p.2 b) u := by
      have hev' : (fun v => pullbackSym2_4 χ g_W v a b) =ᶠ[𝓝 u]
          fun v => ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
            modelToAffineJacMat4 a₀ Ω_rot v p.1 a * G_aff (τ v) p.1 p.2 *
              modelToAffineJacMat4 a₀ Ω_rot v p.2 b :=
        hev.mono fun v hv =>
          hv.trans (Fintype.sum_prod_type fun p : Fin 4 × Fin 4 =>
            modelToAffineJacMat4 a₀ Ω_rot v p.1 a * G_aff (τ v) p.1 p.2 *
              modelToAffineJacMat4 a₀ Ω_rot v p.2 b).symm
      unfold pderiv4; rw [hev'.fderiv_eq]
    rw [hpd_eq]
    have hJτ_p3 : ∀ γ c : Fin 4,
        DifferentiableAt ℝ (fun v => modelToAffineJacMat4 a₀ Ω_rot v γ c) u ∧
        pderiv4 3 (fun v => modelToAffineJacMat4 a₀ Ω_rot v γ c) u = 0 := by
      intro γ c
      have hd : DifferentiableAt ℝ (fun v => modelToAffineJacMat4 a₀ Ω_rot v γ c) u :=
        ((hJτ_mat_sm γ c).contDiffAt (hOpenB.mem_nhds hu)).differentiableAt (by simp)
      refine ⟨hd, ?_⟩
      apply pderiv4_eq_of_hasDerivAt_line 3 hd
      have hfn : (fun t : ℝ => modelToAffineJacMat4 a₀ Ω_rot (u + t • basisVec4 3) γ c) =
          fun _ => modelToAffineJacMat4 a₀ Ω_rot u γ c := by
        ext t
        have h1 : (u + t • basisVec4 3) 1 = u 1 := by rw [add_smul_basisVec4_coord_mc]; simp
        have h2 : (u + t • basisVec4 3) 2 = u 2 := by rw [add_smul_basisVec4_coord_mc]; simp
        simp only [modelToAffineJacMat4, h1, h2]
      rw [hfn]; exact hasDerivAt_const 0 _
    have hG_p3 : ∀ α β : Fin 4,
        DifferentiableAt ℝ (fun v => G_aff (τ v) α β) u ∧
        pderiv4 3 (fun v => G_aff (τ v) α β) u = pderiv4 3 (fun z => G_aff z α β) (τ u) := by
      intro α β
      have hd_z : DifferentiableAt ℝ (fun z => G_aff z α β) (τ u) :=
        ((hG_sm α β).contDiffAt (hOpenBox.mem_nhds (hτ.2.1 hu))).differentiableAt (by simp)
      have hd_v : DifferentiableAt ℝ (fun v => G_aff (τ v) α β) u :=
        (((hG_sm α β).comp hτ.1.contDiffOn hτ.2.1).contDiffAt
          (hOpenB.mem_nhds hu)).differentiableAt (by simp)
      refine ⟨hd_v, ?_⟩
      rw [pderiv4_comp_vec4 hOpenB hτ.1.contDiffOn hu hd_z 3, (hτ.2.2 u).1]
      simp [modelToAffineJacMat4, Fin.sum_univ_four]
      rfl
    rw [pderiv4_sum Finset.univ (f := fun (p : Fin 4 × Fin 4) v =>
        modelToAffineJacMat4 a₀ Ω_rot v p.1 a * G_aff (τ v) p.1 p.2 *
          modelToAffineJacMat4 a₀ Ω_rot v p.2 b)
      (fun p _ => ((hJτ_p3 p.1 a).1.fun_mul (hG_p3 p.1 p.2).1).fun_mul (hJτ_p3 p.2 b).1) 3,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hJτ_p3 α a).1.fun_mul (hG_p3 α β).1) (hJτ_p3 β b).1 3,
        pderiv4_mul (hJτ_p3 α a).1 (hG_p3 α β).1 3,
        (hJτ_p3 α a).2, (hJτ_p3 β b).2, (hG_p3 α β).2]
    ring
  have hFlat_πχ : ∀ (m : ℕ) (μ ν : Fin 4), IsFlat1B m ((fun z => π_W z μ ν) ∘ χ) := by
    intro m μ ν
    let term : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Vec4 → ℝ := fun idx u =>
      ((jacobianMat4 χ u)⁻¹ idx.1 μ *
        modelToAffineJacMat4 a₀ Ω_rot u idx.2.1 idx.1 *
        modelToAffineJacMat4 a₀ Ω_rot u idx.2.2.1 idx.2.2.2 *
        (jacobianMat4 χ u)⁻¹ idx.2.2.2 ν) *
        pderiv4 3 (fun z => G_aff z idx.2.1 idx.2.2.1) (τ u)
    have hsum_flat : IsFlat1B m
        (fun u => ∑ idx ∈ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)), term idx u) := by
      refine hFlat_sum Finset.univ m term fun idx _ => ?_
      refine hFlat_mul m ?_ (hFlat_G3 m idx.2.1 idx.2.2.1)
      exact (((hJχ_inv_sm idx.1 μ).mul (hJτ_mat_sm idx.2.1 idx.1)).mul
        (hJτ_mat_sm idx.2.2.1 idx.2.2.2)).mul (hJχ_inv_sm idx.2.2.2 ν)
    have heq_B : ∀ u ∈ B, ((fun z => π_W z μ ν) ∘ χ) u =
        ∑ idx ∈ (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)), term idx u := by
      intro u hu
      have hdetJ : (jacobianMat4 χ u).det ≠ 0 := (hnp.2.2 u hu).2.2
      have hJ_inv : jacobianMat4 χ u * (jacobianMat4 χ u)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
      have hinv_π : π_W (χ u) μ ν =
          ∑ a : Fin 4, ∑ b : Fin 4,
            (jacobianMat4 χ u)⁻¹ a μ * pullbackSym2_4 χ π_W u a b *
              (jacobianMat4 χ u)⁻¹ b ν := by
        have hmat : ((jacobianMat4 χ u)⁻¹).transpose * pullbackSym2_4 χ π_W u *
            (jacobianMat4 χ u)⁻¹ = π_W (χ u) := by
          unfold pullbackSym2_4
          calc ((jacobianMat4 χ u)⁻¹).transpose *
                  ((jacobianMat4 χ u).transpose * π_W (χ u) * jacobianMat4 χ u) *
                  (jacobianMat4 χ u)⁻¹
              = (((jacobianMat4 χ u) * (jacobianMat4 χ u)⁻¹).transpose) * π_W (χ u) *
                  (jacobianMat4 χ u * (jacobianMat4 χ u)⁻¹) := by
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = π_W (χ u) := by
                  rw [hJ_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        rw [← hmat]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      change π_W (χ u) μ ν = _
      rw [hinv_π]
      simp_rw [hpb_π_formula u hu]
      dsimp only [term]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
      ring
    refine ⟨(hπW_sm μ ν).comp hnp.1 hnp.2.1, fun k hk w hw hw1 => ?_⟩
    have hev_it : ∀ (l : ℕ), ∀ u ∈ B,
        iterPderiv1_mc l ((fun z => π_W z μ ν) ∘ χ) u =
          iterPderiv1_mc l (fun v => ∑ idx ∈ Finset.univ, term idx v) u := by
      intro l
      induction l with
      | zero => intro u hu; exact heq_B u hu
      | succ l ihl =>
          intro u hu
          have hev_loc : iterPderiv1_mc l ((fun z => π_W z μ ν) ∘ χ) =ᶠ[𝓝 u]
              iterPderiv1_mc l (fun v => ∑ idx ∈ Finset.univ, term idx v) := by
            filter_upwards [hOpenB.mem_nhds hu] with v hv using ihl v hv
          change pderiv4 1 (iterPderiv1_mc l ((fun z => π_W z μ ν) ∘ χ)) u = _
          unfold pderiv4; rw [hev_loc.fderiv_eq]; rfl
    rw [hev_it k w hw]
    exact hsum_flat.2 k hk w hw hw1
  refine ⟨hrad_gauge, ?_⟩
  intro m x hx μ ν
  have hcont : ContinuousOn (iterLieScalar4 m L₀_W (fun z => π_W z μ ν)) H_W :=
    (hiterLie_sm m (hπW_sm μ ν)).continuousOn.mono fun _ hy => hy.1
  refine modelShellHorizon_eq_zero_of_nonpole hr₁_pos hcont ?_ x hx
  intro z hz hy
  rcases hcols.1 z hz.1 hy with ⟨w, hw, rfl⟩
  have hw1 : w 1 = 0 := by rw [← (hnp.2.2 w hw).1]; exact hz.2
  rw [hiterLie_χ m (hπW_sm μ ν) w hw, (hFlat_πχ m μ ν).2 m le_rfl w hw hw1, mul_zero]

/-! ### 4. Boosted Radial Gradient Norm Cubic Bound and Parametric Radial Auxiliary Tensor ODE -/

private lemma directional_sum_pderiv4_eq_deriv_mc {f : Vec4 → ℝ} {z v : Vec4}
    (hd : DifferentiableAt ℝ f z) :
    (∑ μ : Fin 4, v μ * pderiv4 μ f z) = fderiv ℝ f z v ∧
    HasDerivAt (fun t : ℝ => f (z + t • v)) (∑ μ : Fin 4, v μ * pderiv4 μ f z) 0 := by
  have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := vec4_eq_sum_basis v
  have hfd : fderiv ℝ f z v = ∑ μ : Fin 4, v μ * pderiv4 μ f z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa only [id_eq, zero_add, one_smul] using h1
  have hd_at : DifferentiableAt ℝ f (z + (0 : ℝ) • v) := by simpa using hd
  have hc := hd_at.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin
  simp only [zero_smul, add_zero] at hc
  rw [hfd] at hc
  exact ⟨hfd.symm, hc⟩

/-- Smoothness of `deriv f` on any open subset `s ⊆ ℝ` for `C^∞` `f : ℝ → ℝ`. -/
private lemma contDiffOn_deriv_of_isOpen_mc {f : ℝ → ℝ} {s : Set ℝ}
    (hOpen : IsOpen s) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) s :=
  (hf.fderiv_of_isOpen hOpen (by simp)).clm_apply (contDiffOn_const (c := (1 : ℝ)))

/-- Universal product second-derivative lemma at `0`: if `Q, A, B : ℝ → ℝ` are `C^∞` on an open
neighborhood `s` of `0` with `A 0 = 0` and `B 0 = 0`, then `P(r) := Q(r) * A(r) * B(r)` satisfies
`P 0 = 0`, `HasDerivAt P 0 0`, and `HasDerivAt (deriv P) (2 * Q 0 * deriv A 0 * deriv B 0) 0`
without expanding any derivatives of `Q`. -/
private lemma hasDerivAt2_mul_zero_zero {Q A B : ℝ → ℝ} {s : Set ℝ}
    (hOpen : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    (hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q s)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A s)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B s)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0) :
    let P := fun r => Q r * A r * B r
    P 0 = 0 ∧
    HasDerivAt P 0 0 ∧
    HasDerivAt (deriv P) (2 * Q 0 * deriv A 0 * deriv B 0) 0 := by
  intro P
  have hdQ : ∀ r ∈ s, HasDerivAt Q (deriv Q r) r := fun r hr =>
    ((hQ.contDiffAt (hOpen.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hdA : ∀ r ∈ s, HasDerivAt A (deriv A r) r := fun r hr =>
    ((hA.contDiffAt (hOpen.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hdB : ∀ r ∈ s, HasDerivAt B (deriv B r) r := fun r hr =>
    ((hB.contDiffAt (hOpen.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hQ'_sm := contDiffOn_deriv_of_isOpen_mc hOpen hQ
  have hA'_sm := contDiffOn_deriv_of_isOpen_mc hOpen hA
  have hB'_sm := contDiffOn_deriv_of_isOpen_mc hOpen hB
  have hdQ'0 : HasDerivAt (deriv Q) (deriv (deriv Q) 0) 0 :=
    ((hQ'_sm.contDiffAt (hOpen.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hdA'0 : HasDerivAt (deriv A) (deriv (deriv A) 0) 0 :=
    ((hA'_sm.contDiffAt (hOpen.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hdB'0 : HasDerivAt (deriv B) (deriv (deriv B) 0) 0 :=
    ((hB'_sm.contDiffAt (hOpen.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
  have hdP_formula : ∀ r ∈ s,
      HasDerivAt P
        (deriv Q r * (A r * B r) + Q r * (deriv A r * B r + A r * deriv B r)) r := by
    intro r hr
    have hAB := (hdA r hr).mul (hdB r hr)
    have hQAB := (hdQ r hr).mul hAB
    have heq : P = fun u => Q u * (A u * B u) := by ext u; dsimp only [P]; ring
    rw [heq]
    exact hQAB
  have hdP0 : HasDerivAt P 0 0 := by
    have h1 := hdP_formula 0 h0
    have hv : deriv Q 0 * (A 0 * B 0) + Q 0 * (deriv A 0 * B 0 + A 0 * deriv B 0) = 0 := by
      rw [hA0, hB0]; ring
    rwa [hv] at h1
  have hev_dP : deriv P =ᶠ[𝓝 0]
      fun r => deriv Q r * (A r * B r) + Q r * (deriv A r * B r + A r * deriv B r) := by
    filter_upwards [hOpen.mem_nhds h0] with r hr using (hdP_formula r hr).deriv
  have hAB0 : HasDerivAt (fun r => A r * B r) 0 0 := by
    have h1 := (hdA 0 h0).mul (hdB 0 h0)
    have hv : deriv A 0 * B 0 + A 0 * deriv B 0 = 0 := by rw [hA0, hB0]; ring
    rwa [hv] at h1
  have hterm1 : HasDerivAt (fun r => deriv Q r * (A r * B r)) 0 0 := by
    have h1 := hdQ'0.mul hAB0
    have hv : deriv (deriv Q) 0 * (A 0 * B 0) + deriv Q 0 * 0 = 0 := by rw [hA0, hB0]; ring
    rwa [hv] at h1
  have hinner : HasDerivAt (fun r => deriv A r * B r + A r * deriv B r)
      (2 * deriv A 0 * deriv B 0) 0 := by
    have h1 := (hdA'0.mul (hdB 0 h0)).fun_add ((hdA 0 h0).mul hdB'0)
    have hv : (deriv (deriv A) 0 * B 0 + deriv A 0 * deriv B 0) +
        (deriv A 0 * deriv B 0 + A 0 * deriv (deriv B) 0) =
        2 * deriv A 0 * deriv B 0 := by rw [hA0, hB0]; ring
    rwa [hv] at h1
  have hterm2 : HasDerivAt (fun r => Q r * (deriv A r * B r + A r * deriv B r))
      (2 * Q 0 * deriv A 0 * deriv B 0) 0 := by
    have h1 := (hdQ 0 h0).mul hinner
    have hv : deriv Q 0 * (deriv A 0 * B 0 + A 0 * deriv B 0) +
        Q 0 * (2 * deriv A 0 * deriv B 0) =
        2 * Q 0 * deriv A 0 * deriv B 0 := by rw [hA0, hB0]; ring
    rwa [hv] at h1
  have hd2_rhs : HasDerivAt
      (fun r => deriv Q r * (A r * B r) + Q r * (deriv A r * B r + A r * deriv B r))
      (2 * Q 0 * deriv A 0 * deriv B 0) 0 := by
    simpa only [zero_add] using hterm1.fun_add hterm2
  exact ⟨by dsimp only [P]; rw [hA0]; ring, hdP0, hd2_rhs.congr_of_eventuallyEq hev_dP⟩

/-- 1D power Taylor bound via Lagrange MVT (`exists_hasDerivAt_eq_slope`). -/
private lemma abs_le_mul_pow_of_hasDerivAt_zero {f f' : ℝ → ℝ} {r M : ℝ} {k : ℕ}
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
    rcases exists_hasDerivAt_eq_slope f f' hr_neg hcont hd_oo
      with ⟨c, hc, hslope⟩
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
    rcases exists_hasDerivAt_eq_slope f f' hr_pos hcont hd_oo
      with ⟨c, hc, hslope⟩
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

/-- Open Vec4 product tube `{z : Vec4 | z 0 ∈ Ioo (-r₁) r₁ ∧ spatialVec3 z ∈ shellO_S2}` avoiding
`ℝ × Vec3` product typeclass diamonds during iterated differentiation in `z 0`. -/
private def shellTube4 (r₁ : ℝ) : Set Vec4 :=
  {z : Vec4 | z 0 ∈ Ioo (-r₁) r₁ ∧ spatialVec3 z ∈ shellO_S2}

private lemma isOpen_shellTube4 (r₁ : ℝ) : IsOpen (shellTube4 r₁) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    (isOpen_shellO_S2.preimage contDiff_spatialVec3.continuous)

private lemma mkShell4_mem_shellTube4 {r₁ r : ℝ} {x : Vec3}
    (hr : r ∈ Ioo (-r₁) r₁) (hx : x ∈ shellO_S2) :
    mkShell4 r x ∈ shellTube4 r₁ :=
  ⟨by simpa [mkShell4] using hr, by rw [spatialVec3_mkShell4]; exact hx⟩

private lemma hasDerivAt_pderiv4_zero_mkShell4 {F : Vec4 → ℝ} {r₁ : ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (shellTube4 r₁)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 0 F) (shellTube4 r₁) ∧
    (∀ r ∈ Ioo (-r₁) r₁, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => F (mkShell4 s x)) (pderiv4 0 F (mkShell4 r x)) r) := by
  have hOpen := isOpen_shellTube4 r₁
  refine ⟨contDiffOn_pderiv4_of_isOpen hOpen hF 0, fun r hr x hx => ?_⟩
  have hz : mkShell4 r x ∈ shellTube4 r₁ := mkShell4_mem_shellTube4 hr hx
  have hd : DifferentiableAt ℝ F (mkShell4 r x) :=
    (hF.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
  have hlin : HasDerivAt (fun s : ℝ => mkShell4 s x) (basisVec4 0) r := by
    have heq : (fun s : ℝ => mkShell4 s x) =
        fun s : ℝ => mkShell4 0 x + s • basisVec4 0 := by
      ext s μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [mkShell4, mkVec4, basisVec4]
    rw [heq]
    simpa using (hasDerivAt_const r (mkShell4 0 x)).fun_add
      ((hasDerivAt_id r).smul_const (basisVec4 0))
  exact hd.hasFDerivAt.comp_hasDerivAt r hlin

private lemma modelNonpole_gradNormSq4_closed_form
    {g_W G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4}
    {r_aff0 a₀ Ω_rot r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) modelShellRfn4 (modelShellCollar4 r₁))
    (hgW_symm : ∀ z ∈ modelShellCollar4 r₁, (g_W z).IsSymm)
    (hgW_det : ∀ z ∈ modelShellCollar4 r₁, (g_W z).det ≠ 0)
    (hG_sm' : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) (affineGncBox4 r_aff0))
    (hG_symm' : ∀ z ∈ affineGncBox4 r_aff0, (G_aff z).IsSymm)
    (hG_det_B : ∀ w ∈ modelNonpoleBox4 r₁, (G_aff (modelToAffineChart4 a₀ Ω_rot w)).det ≠ 0)
    (hG_gauge' : ∀ z ∈ affineGncBox4 r_aff0,
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor0' : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧ G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0)
    (hfac : ∀ w ∈ modelNonpoleBox4 r₁,
      pullbackSym2_4 modelNonpoleChart4 g_W w =
        pullbackSym2_4 (modelToAffineChart4 a₀ Ω_rot) G_aff w ∧
      modelToAffineChart4 a₀ Ω_rot w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 ∧
      (G_aff (modelToAffineChart4 a₀ Ω_rot w))⁻¹ =
        boostedGncInvMat4 1 1
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 0 0)
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 0 2)
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 0 3)
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 2 2)
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 2 3)
          (G_aff (modelToAffineChart4 a₀ Ω_rot w) 3 3)) :
    ∀ w ∈ modelNonpoleBox4 r₁,
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      let za := modelToAffineChart4 a₀ Ω_rot w
      let Δ := G_aff za 2 2 * G_aff za 3 3 - (G_aff za 2 3) ^ 2
      let H₁ := G_aff za 0 2 + 2 * a₀ ^ 2 * w 2 * w 1
      let H₂ := G_aff za 0 3
      gradNormSq4 g_W modelShellRfn4 (modelNonpoleChart4 w) =
        Γ⁻¹ ^ 2 *
          ((G_aff za 3 3 / Δ) * H₁ * H₁ +
           (-2 * G_aff za 2 3 / Δ) * H₁ * H₂ +
           (G_aff za 2 2 / Δ) * H₂ * H₂ -
           G_aff za 0 0) := by
  let U := modelShellCollar4 r₁
  let B := modelNonpoleBox4 r₁
  let χ := modelNonpoleChart4
  let τ := modelToAffineChart4 a₀ Ω_rot
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hgnc := modelNonpole_boostedGnc_entries ha₀ hr₁_aff hG_sm' hG_symm' hG_det_B hG_gauge' hG_hor0'
  intro w hw
  dsimp only
  have hz_U : χ w ∈ U := hnp.2.1 hw
  have hdetJ : (jacobianMat4 χ w).det ≠ 0 := (hnp.2.2 w hw).2.2
  have hJ_inv : jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetJ)
  have hrf_col : ∀ a : Fin 4,
      ∑ ρ : Fin 4, pderiv4 ρ modelShellRfn4 (χ w) * jacobianMat4 χ w ρ a =
        if a = 1 then 1 else 0 := by
    intro a
    have hev_rf : (fun u : Vec4 => modelShellRfn4 (modelNonpoleChart4 u)) =ᶠ[𝓝 w]
        fun u : Vec4 => u 1 := by
      filter_upwards [hOpenB.mem_nhds hw] with u hu using (hnp.2.2 u hu).1
    have hd_rf : DifferentiableAt ℝ modelShellRfn4 (χ w) :=
      (hrf_sm.contDiffAt (hOpenU.mem_nhds hz_U)).differentiableAt (by simp)
    have hcomp := pderiv4_comp_vec4 hOpenB hnp.1 hw hd_rf a
    have hrhs : pderiv4 a (fun u : Vec4 => modelShellRfn4 (modelNonpoleChart4 u)) w =
        if a = 1 then 1 else 0 := by
      unfold pderiv4; rw [hev_rf.fderiv_eq]
      change pderiv4 a (fun u : Vec4 => u 1) w = if a = 1 then 1 else 0
      have hd1 : DifferentiableAt ℝ (fun u : Vec4 => u 1) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
      apply pderiv4_eq_of_hasDerivAt_line a hd1
      have hfn : (fun t : ℝ => (w + t • basisVec4 a) 1) =
          fun t : ℝ => w 1 + t * (if (1 : Fin 4) = a then 1 else 0) := by
        ext t; rw [add_smul_basisVec4_coord_mc]; split_ifs <;> ring
      rw [hfn]
      have h1 := (hasDerivAt_const (0 : ℝ) (w 1)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (if (1 : Fin 4) = a then (1 : ℝ) else 0))
      have hv : (0 : ℝ) + 1 * (if (1 : Fin 4) = a then (1 : ℝ) else 0) =
          if a = 1 then 1 else 0 := by
        revert a; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;> norm_num
      rwa [hv] at h1
    rw [hrhs] at hcomp
    calc (∑ ρ : Fin 4, pderiv4 ρ modelShellRfn4 (χ w) * jacobianMat4 χ w ρ a)
        = ∑ ρ : Fin 4, jacobianMat4 χ w ρ a * pderiv4 ρ modelShellRfn4 (χ w) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if a = 1 then 1 else 0 := hcomp.symm
  have hp_rf : ∀ μ : Fin 4, pderiv4 μ modelShellRfn4 (χ w) = (jacobianMat4 χ w)⁻¹ 1 μ := by
    intro μ
    let pr : Fin 4 → ℝ := fun ρ => pderiv4 ρ modelShellRfn4 (χ w)
    let Jm : Fin 4 → Fin 4 → ℝ := fun ρ a => jacobianMat4 χ w ρ a
    let Ji : Fin 4 → Fin 4 → ℝ := fun a σ => (jacobianMat4 χ w)⁻¹ a σ
    calc pr μ
        = ∑ ρ : Fin 4, pr ρ * (jacobianMat4 χ w * (jacobianMat4 χ w)⁻¹) ρ μ := by
            rw [hJ_inv]; simp [Matrix.one_apply]
      _ = ∑ a : Fin 4, (∑ ρ : Fin 4, pr ρ * Jm ρ a) * Ji a μ := by
            change (∑ ρ : Fin 4, pr ρ * ∑ a : Fin 4, Jm ρ a * Ji a μ) =
              ∑ a : Fin 4, (∑ ρ : Fin 4, pr ρ * Jm ρ a) * Ji a μ
            simp only [Fin.sum_univ_four]; ring
      _ = Ji 1 μ := by
            have hc : ∀ a : Fin 4, (∑ ρ : Fin 4, pr ρ * Jm ρ a) * Ji a μ =
                (if a = 1 then 1 else 0) * Ji a μ := fun a => by rw [hrf_col a]
            simp_rw [hc]; simp
  have hpb_inv_χ := pullbackSym2_4_symm_and_det_and_inv (hgW_symm _ hz_U) (hgW_det _ hz_U) hdetJ
  have hmat_11 : ∀ (J M : Matrix (Fin 4) (Fin 4) ℝ),
      (J * M * J.transpose) 1 1 =
        ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * J 1 μ * J 1 ν := by
    intro J M
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
  have hgrad_pb : gradNormSq4 g_W modelShellRfn4 (χ w) =
      (pullbackSym2_4 τ G_aff w)⁻¹ 1 1 := by
    rw [← (hfac w hw).1, hpb_inv_χ.2.2, hmat_11]
    unfold gradNormSq4
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
      rw [hp_rf μ, hp_rf ν]
  rw [hgrad_pb, (hgnc w hw).2.2.1]
  have hGinv_eq : (G_aff (τ w))⁻¹ =
      boostedGncInvMat4 1 1 (G_aff (τ w) 0 0) (G_aff (τ w) 0 2) (G_aff (τ w) 0 3)
        (G_aff (τ w) 2 2) (G_aff (τ w) 2 3) (G_aff (τ w) 3 3) := (hfac w hw).2.2
  have h11 : (G_aff (τ w))⁻¹ 1 1 =
      ((G_aff (τ w) 3 3 * (G_aff (τ w) 0 2) ^ 2 -
        2 * G_aff (τ w) 2 3 * G_aff (τ w) 0 2 * G_aff (τ w) 0 3 +
        G_aff (τ w) 2 2 * (G_aff (τ w) 0 3) ^ 2) /
       (G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2)) -
      G_aff (τ w) 0 0 := by
    rw [hGinv_eq]; simp [boostedGncInvMat4]
  have h12 : (G_aff (τ w))⁻¹ 1 2 =
      (G_aff (τ w) 2 3 * G_aff (τ w) 0 3 - G_aff (τ w) 3 3 * G_aff (τ w) 0 2) /
      (G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2) := by
    rw [hGinv_eq]; simp [boostedGncInvMat4]
  have h22 : (G_aff (τ w))⁻¹ 2 2 =
      G_aff (τ w) 3 3 /
      (G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2) := by
    rw [hGinv_eq]; simp [boostedGncInvMat4]
  rw [h11, h12, h22]
  have hΔ_ne : G_aff (τ w) 2 2 * G_aff (τ w) 3 3 - (G_aff (τ w) 2 3) ^ 2 ≠ 0 :=
    (hfac w hw).2.1.2.1
  have hΓ_ne : a₀ ^ 2 * (1 + (w 2) ^ 2) ≠ 0 := by positivity
  field_simp [hΔ_ne, hΓ_ne]
  ring

private lemma modelShell_boosted_radial_norm_nonpole_vanish
    {g_W G_aff : Sym2Field4} {Ξ_aff : Vec4 → Vec4}
    {P h_y h_φ : ℝ → ℝ}
    {r_aff0 R_0_sq a₀ σ_sign Ω_rot r₁ : ℝ}
    (ha₀ : 0 < a₀) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0)
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2))
    (hhy_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2))
    (hhφ_nhek : ∀ y ∈ Ioo (-1 : ℝ) 1,
      h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2))
    (hG_sm' : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β) (affineGncBox4 r_aff0))
    (hG_hor_cal' : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
      4 * a₀ ^ 2 * (1 - (z 2) ^ 2) / (1 + (z 2) ^ 2) -
        (a₀ ^ 2 * (1 + (z 2) ^ 2)) ^ 2 *
          ((1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z) =
        a₀ ^ 2 * (1 + (z 2) ^ 2))
    (hfac_reg : ∀ w ∈ modelNonpoleBox4 r₁,
      modelToAffineChart4 a₀ Ω_rot w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0)
    (hgrad_χ : ∀ w ∈ modelNonpoleBox4 r₁,
      let Γ := a₀ ^ 2 * (1 + (w 2) ^ 2)
      let za := modelToAffineChart4 a₀ Ω_rot w
      let Δ := G_aff za 2 2 * G_aff za 3 3 - (G_aff za 2 3) ^ 2
      let H₁ := G_aff za 0 2 + 2 * a₀ ^ 2 * w 2 * w 1
      let H₂ := G_aff za 0 3
      gradNormSq4 g_W modelShellRfn4 (modelNonpoleChart4 w) =
        Γ⁻¹ ^ 2 *
          ((G_aff za 3 3 / Δ) * H₁ * H₁ +
           (-2 * G_aff za 2 3 / Δ) * H₁ * H₂ +
           (G_aff za 2 2 / Δ) * H₂ * H₂ -
           G_aff za 0 0))
    {Φ_E : Vec4 → ℝ}
    (hΦ_def : ∀ r : ℝ, ∀ x : Vec3, Φ_E (mkShell4 r x) =
      modelShellGamma4 a₀ (modelShellPsi04 r x) *
        gradNormSq4 g_W modelShellRfn4 (modelShellPsi04 r x) - r ^ 2)
    (hd1_deriv : ∀ r ∈ Ioo (-r₁) r₁, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => Φ_E (mkShell4 s x)) (pderiv4 0 Φ_E (mkShell4 r x)) r)
    (hd2_deriv : ∀ r ∈ Ioo (-r₁) r₁, ∀ x ∈ shellO_S2,
      HasDerivAt (fun s => pderiv4 0 Φ_E (mkShell4 s x))
        (pderiv4 0 (pderiv4 0 Φ_E) (mkShell4 r x)) r) :
    ∀ q ∈ unitSphere2, q 2 ∈ Ioo (-1 : ℝ) 1 →
      Φ_E (mkShell4 0 q) = 0 ∧
      pderiv4 0 Φ_E (mkShell4 0 q) = 0 ∧
      pderiv4 0 (pderiv4 0 Φ_E) (mkShell4 0 q) = 0 := by
  let U := modelShellCollar4 r₁
  let B := modelNonpoleBox4 r₁
  let χ := modelNonpoleChart4
  let τ := modelToAffineChart4 a₀ Ω_rot
  let d1_E := pderiv4 0 Φ_E
  let d2_E := pderiv4 0 d1_E
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₁_pos hr₁_half ha₀
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  intro q hq hy
  have hq_sh := unitSphere2_subset_shellO_S2 hq
  let z₀_sh := modelShellPsi04 0 q
  have hz₀_U : z₀_sh ∈ U :=
    (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 0 h0_Ioo q hq_sh
  have hpr_z₀ : radProjS2 (spatialVec3 z₀_sh) = q := by
    unfold z₀_sh modelShellPsi04
    rw [spatialVec3_mkShell4, add_zero, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
        radProjS2_eq_self hq, radProjS2_eq_self hq]
  have hy_z₀ : (radProjS2 (spatialVec3 z₀_sh)) 2 ∈ Ioo (-1 : ℝ) 1 := by rwa [hpr_z₀]
  rcases hcols.1 z₀_sh hz₀_U hy_z₀ with ⟨w₀, hw₀, hw₀_eq⟩
  let φ := w₀ 3
  have hsph_eq : sphereChart2 (q 2) φ = q := by
    have h1 := (hnp.2.2 w₀ hw₀).2.1
    rw [hw₀_eq, hpr_z₀] at h1
    have hw₀2 : w₀ 2 = q 2 := by
      have h2 := congr_arg (fun v : Vec3 => v 2) h1
      simpa [sphereChart2] using h2.symm
    dsimp only [φ]
    rw [← hw₀2]
    exact h1.symm
  let y := q 2
  let Γ := a₀ ^ 2 * (1 + y ^ 2)
  have hΓ_pos : 0 < Γ := by dsimp only [Γ]; positivity
  let γ_aff : ℝ → Vec4 := fun r => mkVec4 0 (Γ * r) y φ
  have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ_aff := by
    have heq : γ_aff = fun r : ℝ =>
        (Γ * r) • basisVec4 1 + (y • basisVec4 2 + φ • basisVec4 3) := by
      ext r μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [γ_aff, mkVec4, basisVec4]
    rw [heq]
    exact ((contDiff_const.mul contDiff_id).smul (contDiff_const (c := basisVec4 1))).add
      contDiff_const
  have hγ_maps : MapsTo γ_aff (Ioo (-r₁) r₁) (affineGncBox4 r_aff0) := by
    intro r hr
    have hw_B : mkVec4 0 r y φ ∈ B := ⟨hr, hy⟩
    have hτ_eq : τ (mkVec4 0 r y φ) = γ_aff r := by
      ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [τ, modelToAffineChart4, γ_aff, Γ]
    rw [← hτ_eq]
    exact hτ.2.1 hw_B
  have hγ_reg : ∀ r ∈ Ioo (-r₁) r₁, γ_aff r ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 := by
    intro r hr
    have hw_B : mkVec4 0 r y φ ∈ B := ⟨hr, hy⟩
    have hτ_eq : τ (mkVec4 0 r y φ) = γ_aff r := by
      ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [τ, modelToAffineChart4, γ_aff, Γ]
    rw [← hτ_eq]
    exact hfac_reg _ hw_B
  have hΦ_eq_γ : ∀ r ∈ Ioo (-r₁) r₁,
      Φ_E (mkShell4 r q) =
        Γ⁻¹ *
          (((G_aff (γ_aff r) 3 3) /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) +
           ((-2 * G_aff (γ_aff r) 2 3) /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) *
            (G_aff (γ_aff r) 0 3) +
           ((G_aff (γ_aff r) 2 2) /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 3) * (G_aff (γ_aff r) 0 3) -
           G_aff (γ_aff r) 0 0) - r ^ 2 := by
    intro r hr
    let w : Vec4 := mkVec4 0 r y φ
    have hw_B : w ∈ B := ⟨hr, hy⟩
    have hχ_eq : χ w = modelShellPsi04 r q := by
      unfold χ modelNonpoleChart4 modelShellPsi04
      dsimp only [w, y]
      rw [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hsph_eq, radProjS2_eq_self hq]
    have hτ_eq : modelToAffineChart4 a₀ Ω_rot w = γ_aff r := by
      ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [modelToAffineChart4, w, γ_aff, Γ]
    have hΓ_psi : modelShellGamma4 a₀ (modelShellPsi04 r q) = Γ := by
      have h2r_pos : 0 < 2 + r := by linarith [hr.1, hr₁_half]
      unfold modelShellGamma4 modelShellPsi04
      rw [spatialVec3_mkShell4, radProjS2_smul_pos h2r_pos, radProjS2_eq_self hq,
          radProjS2_eq_self hq]
    have hg_val : gradNormSq4 g_W modelShellRfn4 (χ w) =
        (a₀ ^ 2 * (1 + y ^ 2))⁻¹ ^ 2 *
          ((G_aff (γ_aff r) 3 3 /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) +
           (-2 * G_aff (γ_aff r) 2 3 /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r) *
            (G_aff (γ_aff r) 0 3) +
           (G_aff (γ_aff r) 2 2 /
              (G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2)) *
            (G_aff (γ_aff r) 0 3) * (G_aff (γ_aff r) 0 3) -
           G_aff (γ_aff r) 0 0) := by
      have h1 := hgrad_χ w hw_B
      dsimp only at h1
      have hw1 : w 1 = r := rfl
      have hw2 : w 2 = y := rfl
      rw [hτ_eq, hw1, hw2] at h1
      exact h1
    rw [hΦ_def r q, hΓ_psi, ← hχ_eq, hg_val]
    have hΓ_ne : Γ ≠ 0 := hΓ_pos.ne'
    dsimp only [Γ] at hΓ_ne ⊢
    field_simp [hΓ_ne]
  let I₁ := Ioo (-r₁) r₁
  have hOpenI : IsOpen I₁ := isOpen_Ioo
  have hGγ_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun r => G_aff (γ_aff r) α β) I₁ :=
    fun α β => ((hG_sm' α β).comp hγ_sm.contDiffOn hγ_maps).congr fun _ _ => rfl
  let Δ_r : ℝ → ℝ := fun r =>
    G_aff (γ_aff r) 2 2 * G_aff (γ_aff r) 3 3 - (G_aff (γ_aff r) 2 3) ^ 2
  have hΔ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Δ_r I₁ :=
    ((hGγ_sm 2 2).mul (hGγ_sm 3 3)).sub ((hGγ_sm 2 3).pow 2)
  have hΔ_ne : ∀ r ∈ I₁, Δ_r r ≠ 0 := fun r hr => (hγ_reg r hr).2.1
  let Q₁ : ℝ → ℝ := fun r => G_aff (γ_aff r) 3 3 / Δ_r r
  let Q₂ : ℝ → ℝ := fun r => (-2 * G_aff (γ_aff r) 2 3) / Δ_r r
  let Q₃ : ℝ → ℝ := fun r => G_aff (γ_aff r) 2 2 / Δ_r r
  let H₁ : ℝ → ℝ := fun r => G_aff (γ_aff r) 0 2 + 2 * a₀ ^ 2 * y * r
  let H₂ : ℝ → ℝ := fun r => G_aff (γ_aff r) 0 3
  let F_r : ℝ → ℝ := fun r => G_aff (γ_aff r) 0 0
  have hQ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) Q₁ I₁ := (hGγ_sm 3 3).div hΔ_sm hΔ_ne
  have hQ₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) Q₂ I₁ :=
    (contDiffOn_const.mul (hGγ_sm 2 3)).div hΔ_sm hΔ_ne
  have hQ₃_sm : ContDiffOn ℝ (⊤ : ℕ∞) Q₃ I₁ := (hGγ_sm 2 2).div hΔ_sm hΔ_ne
  have hH₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) H₁ I₁ :=
    (hGγ_sm 0 2).add (contDiffOn_const.mul contDiffOn_id)
  have hH₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) H₂ I₁ := hGγ_sm 0 3
  -- Chain rule along γ_aff: d/dr (h (γ_aff r)) = Γ * pderiv4 1 h (γ_aff r)
  have hγ_deriv : ∀ {h : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) h (affineGncBox4 r_aff0) →
      ∀ r ∈ I₁, HasDerivAt (fun s => h (γ_aff s)) (Γ * pderiv4 1 h (γ_aff r)) r := by
    intro h hh_sm r hr
    have hlin : HasDerivAt γ_aff (Γ • basisVec4 1) r := by
      have heq : γ_aff = fun s : ℝ =>
          mkVec4 0 0 y φ + (Γ * s) • basisVec4 1 := by
        ext s μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
          simp [γ_aff, mkVec4, basisVec4]
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => Γ * s) Γ r := by
        simpa using (hasDerivAt_id r).const_mul Γ
      simpa using (hasDerivAt_const r (mkVec4 0 0 y φ)).fun_add (h1.smul_const (basisVec4 1))
    have hd_h : DifferentiableAt ℝ h (γ_aff r) :=
      (hh_sm.contDiffAt (hOpenBox.mem_nhds (hγ_maps hr))).differentiableAt (by simp)
    have hc := hd_h.hasFDerivAt.comp_hasDerivAt r hlin
    rw [map_smul, smul_eq_mul] at hc
    exact hc
  have hz0_box : γ_aff 0 ∈ affineGncBox4 r_aff0 := hγ_maps h0_Ioo
  have hz0_1 : (γ_aff 0) 1 = 0 := by simp [γ_aff]
  have hz0_2 : (γ_aff 0) 2 = y := by simp [γ_aff]
  have hhor := hG_hor_cal' (γ_aff 0) hz0_box hz0_1
  rcases hhor with ⟨hG00_0, hdG00_0, hG02_0, _, hG03_0, _,
    hG22_0, hG23_0, hG33_0, hdG02_0, hdG03_0, hRic00⟩
  rw [hz0_2] at hG22_0 hG33_0 hdG02_0 hdG03_0 hRic00
  have hH₁_0 : H₁ 0 = 0 := by dsimp only [H₁]; rw [hG02_0, mul_zero, add_zero]
  have hH₂_0 : H₂ 0 = 0 := hG03_0
  have hy_Icc : y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hy
  have h1y_pos : 0 < 1 + y ^ 2 := by positivity
  have h1my_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy.1, hy.2]
  have hdH₁_0 : deriv H₁ 0 = 0 := by
    have h1 := (hγ_deriv (hG_sm' 0 2) 0 h0_Ioo).add
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * a₀ ^ 2 * y))
    rw [hdG02_0, hhy_nhek y hy_Icc] at h1
    have hv : Γ * (-2 * y / (1 + y ^ 2)) + 2 * a₀ ^ 2 * y = 0 := by
      dsimp only [Γ]; field_simp [h1y_pos.ne']; ring
    rw [hv] at h1
    exact h1.deriv
  have hdH₂_0 : deriv H₂ 0 = Γ * h_φ y := by
    have h1 := hγ_deriv (hG_sm' 0 3) 0 h0_Ioo
    rw [hdG03_0] at h1
    exact h1.deriv
  rcases hasDerivAt2_mul_zero_zero hOpenI h0_Ioo hQ₁_sm hH₁_sm hH₁_sm hH₁_0 hH₁_0 with
    ⟨hP₁_0, hdP₁_0, hd2P₁_0⟩
  rcases hasDerivAt2_mul_zero_zero hOpenI h0_Ioo hQ₂_sm hH₁_sm hH₂_sm hH₁_0 hH₂_0 with
    ⟨hP₂_0, hdP₂_0, hd2P₂_0⟩
  rcases hasDerivAt2_mul_zero_zero hOpenI h0_Ioo hQ₃_sm hH₂_sm hH₂_sm hH₂_0 hH₂_0 with
    ⟨hP₃_0, hdP₃_0, hd2P₃_0⟩
  rw [hdH₁_0, mul_zero] at hd2P₁_0
  rw [hdH₁_0, mul_zero, zero_mul] at hd2P₂_0
  -- Derivatives of F_r(r) = G_aff (γ_aff r) 0 0 at r = 0
  have hdF_all : ∀ r ∈ I₁,
      HasDerivAt F_r (Γ * pderiv4 1 (fun w => G_aff w 0 0) (γ_aff r)) r :=
    fun r hr => hγ_deriv (hG_sm' 0 0) r hr
  have hdF_0 : HasDerivAt F_r 0 0 := by
    have h1 := hdF_all 0 h0_Ioo; rw [hdG00_0, mul_zero] at h1; exact h1
  have hd2F_0 : HasDerivAt (deriv F_r)
      (Γ ^ 2 * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) (γ_aff 0)) 0 := by
    have hp1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun w => G_aff w 0 0))
        (affineGncBox4 r_aff0) := contDiffOn_pderiv4_of_isOpen hOpenBox (hG_sm' 0 0) 1
    have h1 := (hγ_deriv hp1_sm 0 h0_Ioo).const_mul Γ
    have hv : Γ * (Γ * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) (γ_aff 0)) =
        Γ ^ 2 * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) (γ_aff 0) := by ring
    rw [hv] at h1
    have hev_dF : deriv F_r =ᶠ[𝓝 0]
        fun r => Γ * pderiv4 1 (fun w => G_aff w 0 0) (γ_aff r) := by
      filter_upwards [hOpenI.mem_nhds h0_Ioo] with r hr using (hdF_all r hr).deriv
    exact h1.congr_of_eventuallyEq hev_dF
  -- Combine into ψ_q(r) := Γ⁻¹ * (P₁ r + P₂ r + P₃ r - F_r r) - r ^ 2
  let P₁_fn := fun r => Q₁ r * H₁ r * H₁ r
  let P₂_fn := fun r => Q₂ r * H₁ r * H₂ r
  let P₃_fn := fun r => Q₃ r * H₂ r * H₂ r
  let S_fn := fun r => P₁_fn r + P₂_fn r + P₃_fn r - F_r r
  let ψ_q := fun r => Γ⁻¹ * S_fn r - r ^ 2
  have hP₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) P₁_fn I₁ := (hQ₁_sm.mul hH₁_sm).mul hH₁_sm
  have hP₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) P₂_fn I₁ := (hQ₂_sm.mul hH₁_sm).mul hH₂_sm
  have hP₃_sm : ContDiffOn ℝ (⊤ : ℕ∞) P₃_fn I₁ := (hQ₃_sm.mul hH₂_sm).mul hH₂_sm
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_r I₁ := hGγ_sm 0 0
  have hS_sm : ContDiffOn ℝ (⊤ : ℕ∞) S_fn I₁ :=
    ((hP₁_sm.add hP₂_sm).add hP₃_sm).sub hF_sm
  have hev_Φ_ψ : (fun r => Φ_E (mkShell4 r q)) =ᶠ[𝓝 0] ψ_q := by
    filter_upwards [hOpenI.mem_nhds h0_Ioo] with r hr using hΦ_eq_γ r hr
  have hΦ0 : Φ_E (mkShell4 0 q) = 0 := by
    rw [hΦ_eq_γ 0 h0_Ioo]
    change Γ⁻¹ * ((fun r => Q₁ r * H₁ r * H₁ r) 0 + (fun r => Q₂ r * H₁ r * H₂ r) 0 +
      (fun r => Q₃ r * H₂ r * H₂ r) 0 - F_r 0) - 0 ^ 2 = 0
    rw [hP₁_0, hP₂_0, hP₃_0]; dsimp only [F_r]; rw [hG00_0]; ring
  have hdS_0 : HasDerivAt S_fn 0 0 := by
    have h1 := ((hdP₁_0.fun_add hdP₂_0).fun_add hdP₃_0).fun_sub hdF_0
    have hv : (((0 : ℝ) + 0) + 0) - 0 = 0 := by ring
    rwa [hv] at h1
  have hd_sq_all : ∀ r : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    intro r
    have h1 := (hasDerivAt_id r).fun_pow 2
    have hv : (2 : ℕ) * id r ^ (2 - 1) * 1 = 2 * r := by dsimp; ring
    rwa [hv] at h1
  have hdψ_0 : HasDerivAt ψ_q 0 0 := by
    have h1 := (hdS_0.const_mul Γ⁻¹).fun_sub (hd_sq_all 0)
    have hv : Γ⁻¹ * 0 - 2 * 0 = 0 := by ring
    rwa [hv] at h1
  have hd1_0 : d1_E (mkShell4 0 q) = 0 :=
    (hd1_deriv 0 h0_Ioo q hq_sh).unique (hdψ_0.congr_of_eventuallyEq hev_Φ_ψ)
  -- Express deriv ψ_q near 0 in terms of deriv P₁_fn, deriv P₂_fn, deriv P₃_fn, deriv F_r
  have hev_d1 : (fun r => d1_E (mkShell4 r q)) =ᶠ[𝓝 0]
      fun r => Γ⁻¹ * (deriv P₁_fn r + deriv P₂_fn r + deriv P₃_fn r - deriv F_r r) - 2 * r := by
    filter_upwards [hOpenI.mem_nhds h0_Ioo] with r hr
    have hdP1 := ((hP₁_sm.contDiffAt (hOpenI.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hdP2 := ((hP₂_sm.contDiffAt (hOpenI.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hdP3 := ((hP₃_sm.contDiffAt (hOpenI.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hdFr := ((hF_sm.contDiffAt (hOpenI.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hd_rhs := ((((hdP1.fun_add hdP2).fun_add hdP3).fun_sub hdFr).const_mul Γ⁻¹).fun_sub
      (hd_sq_all r)
    have hev_r : (fun s => Φ_E (mkShell4 s q)) =ᶠ[𝓝 r] ψ_q := by
      filter_upwards [hOpenI.mem_nhds hr] with s hs using hΦ_eq_γ s hs
    exact (hd1_deriv r hr q hq_sh).unique (hd_rhs.congr_of_eventuallyEq hev_r)
  have hd_2r : HasDerivAt (fun r : ℝ => 2 * r) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hd2_rhs := ((((hd2P₁_0.fun_add hd2P₂_0).fun_add hd2P₃_0).fun_sub hd2F_0).const_mul
    Γ⁻¹).fun_sub hd_2r
  have hd2_val : d2_E (mkShell4 0 q) =
      Γ⁻¹ * (0 + 0 + 2 * Q₃ 0 * deriv H₂ 0 * deriv H₂ 0 -
        Γ ^ 2 * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) (γ_aff 0)) - 2 :=
    (hd2_deriv 0 h0_Ioo q hq_sh).unique (hd2_rhs.congr_of_eventuallyEq hev_d1)
  -- Evaluate 2 * Q₃ 0 * (deriv H₂ 0)² and cancel via the NHEK Ric_{00} calibration identity
  have hP_y : P y = 2 * (1 - y ^ 2) / (1 + y ^ 2) := hP_nhek y hy_Icc
  have hP_pos : 0 < P y := by rw [hP_y]; positivity
  have hR0_pos : 0 < R_0_sq := by rw [hR0_a0]; positivity
  have hQ₃_0 : Q₃ 0 = 1 / (R_0_sq * P y) := by
    dsimp only [Q₃, Δ_r]
    rw [hG22_0, hG23_0, hG33_0]
    have hPy_ne : P y ≠ 0 := hP_pos.ne'
    have hR0_ne : R_0_sq ≠ 0 := hR0_pos.ne'
    field_simp [hPy_ne, hR0_ne]
    ring
  have hσ_sq : σ_sign ^ 2 = 1 := by
    rcases hσ_sign with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hQ₃_H₂ : 2 * Q₃ 0 * deriv H₂ 0 * deriv H₂ 0 =
      2 * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
    rw [hQ₃_0, hdH₂_0, hhφ_nhek y hy, hR0_a0, hP_y]
    dsimp only [Γ]
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    field_simp [ha₀_ne, h1y_pos.ne', h1my_pos.ne']
    rw [hσ_sq]
    ring
  have hd2_0 : d2_E (mkShell4 0 q) = 0 := by
    rw [hd2_val, hQ₃_H₂]
    have hΓ_ne : Γ ≠ 0 := hΓ_pos.ne'
    have hcal : 2 * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) -
        Γ ^ 2 * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) (γ_aff 0) = 2 * Γ := by
      dsimp only [Γ] at hRic00 ⊢
      linarith [hRic00]
    rw [zero_add, zero_add, hcal]
    field_simp [hΓ_ne]
    ring
  exact ⟨hΦ0, hd1_0, hd2_0⟩

/-- **Exact NHEK Boosted Radial Gradient Norm Cubic Bound (`0 sorry`)**:
On `modelShellCollar4 (r₁ / 2)`, the NHEK `Ric_{00}` calibration identity forces the `r^0`, `r^1`,
and `r^2` Taylor coefficients of `Γ_DL_W · gradNormSq4 g_W r_fn - r_fn²` to vanish identically
across all of `unitSphere2` (including the poles `q 2 = ±1`), yielding a uniform constant
`C_collar > 0` with `|Γ_DL_W z * gradNormSq4 g_W r_fn z - (r_fn z)²| ≤ C_collar * |r_fn z|³` on
`modelShellCollar4 (r₁ / 2)` and `gradNormSq4 g_W r_fn x = 0` on `modelShellHorizon4 (r₁ / 2)`. -/
lemma modelShell_boosted_radial_norm_cubic_bound
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {P h_y h_φ : ℝ → ℝ}
    {r_aff0 R_0_sq a₀ σ_sign Ω_rot r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hVacW : SatisfiesEinsteinVacuum4 (pullbackSym2_4 Ξ_shell g) (modelShellCollar4 r₁))
    (hKillT : IsKillingField4 T g Ω)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ Ω))
    (hΦT_maps : ∀ s : ℝ, MapsTo (ΦT s) Ω Ω)
    (hΦT_zero : ∀ x ∈ Ω, ΦT 0 x = x)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ x ∈ Ω, ΦT (s₁ + s₂) x = ΦT s₁ (ΦT s₂ x))
    (hΦT_gen : ∀ x ∈ Ω, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (ha₀ : 0 < a₀) (hR0_a0 : R_0_sq = 2 * a₀ ^ 2)
    (hσ_sign : σ_sign = 1 ∨ σ_sign = -1)
    (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hP_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, P y = 2 * (1 - y ^ 2) / (1 + y ^ 2))
    (hhy_nhek : ∀ y ∈ Icc (-1 : ℝ) 1, h_y y = -2 * y / (1 + y ^ 2))
    (hhφ_nhek : ∀ y ∈ Ioo (-1 : ℝ) 1,
      h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_maps : MapsTo Ξ_shell (modelShellCollar4 r₁) Ω)
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞs_flowT : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₁,
      Ξ_shell (modelShellFlowT4 s z) = ΦT s (Ξ_shell z))
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_sm : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => pullbackSym2_4 Ξ_aff g z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hG_hor_cal : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 0 0 = 0 ∧
      pderiv4 1 (fun w => G_aff w 0 0) z = 0 ∧
      G_aff z 0 2 = 0 ∧ G_aff z 2 0 = 0 ∧
      G_aff z 0 3 = 0 ∧ G_aff z 3 0 = 0 ∧
      G_aff z 2 2 = R_0_sq / P (z 2) ∧
      G_aff z 2 3 = 0 ∧
      G_aff z 3 3 = R_0_sq * P (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 2) z = h_y (z 2) ∧
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) ∧
      4 * a₀ ^ 2 * (1 - (z 2) ^ 2) / (1 + (z 2) ^ 2) -
        (a₀ ^ 2 * (1 + (z 2) ^ 2)) ^ 2 *
          ((1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 (fun w => G_aff w 0 0)) z) =
        a₀ ^ 2 * (1 + (z 2) ^ 2)) :
    let g_W := pullbackSym2_4 Ξ_shell g
    ∃ C_collar : ℝ, 0 < C_collar ∧
      (∀ z ∈ modelShellCollar4 (r₁ / 2),
        |modelShellGamma4 a₀ z * gradNormSq4 g_W modelShellRfn4 z - (modelShellRfn4 z) ^ 2| ≤
          C_collar * |modelShellRfn4 z| ^ 3) ∧
      (∀ x ∈ modelShellHorizon4 (r₁ / 2),
        gradNormSq4 g_W modelShellRfn4 x = 0) := by
  intro g_W0
  obtain ⟨g_W, hg_W_def⟩ : ∃ g_W, g_W0 = g_W := ⟨_, rfl⟩
  have hg_W_pb : pullbackSym2_4 Ξ_shell g = g_W := hg_W_def
  rw [hg_W_pb] at hVacW
  rw [hg_W_def]
  obtain ⟨G_aff, hG_aff_def⟩ : ∃ G_aff, pullbackSym2_4 Ξ_aff g = G_aff := ⟨_, rfl⟩
  let U := modelShellCollar4 r₁
  let B := modelNonpoleBox4 r₁
  let χ := modelNonpoleChart4
  let τ := modelToAffineChart4 a₀ Ω_rot
  let V4 := shellTube4 r₁
  have hOpenU := isOpen_modelShellCollar4 r₁
  have hOpenB := isOpen_modelNonpoleBox4 r₁
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h1 : 2 * a₀ ^ 2 * r₁ ≤ 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left hr₁_fn (by positivity)
    have h2 : 2 * a₀ ^ 2 * (r_aff0 / (3 * a₀ ^ 2)) = (2 / 3 : ℝ) * r_aff0 := by
      field_simp [ha₀.ne']
    have hr0_nn : 0 ≤ r_aff0 := by
      have h3 : 0 < r_aff0 / (3 * a₀ ^ 2) * (3 * a₀ ^ 2) :=
        mul_pos (lt_of_lt_of_le hr₁_pos hr₁_fn) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h3
      exact h3.le
    linarith
  have hfac0 := modelNonpole_pullback_factorization_and_reg hVac ha₀ hr₁_pos hr₁_half hr₁_fn
    hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_symm hG_gauge
  have hfac : ∀ w ∈ B,
      pullbackSym2_4 χ g_W w = pullbackSym2_4 τ G_aff w ∧
      τ w ∈ affineGncRegSet4 G_aff Ξ_aff r_aff0 ∧
      (G_aff (τ w))⁻¹ =
        boostedGncInvMat4 1 1
          (G_aff (τ w) 0 0) (G_aff (τ w) 0 2) (G_aff (τ w) 0 3)
          (G_aff (τ w) 2 2) (G_aff (τ w) 2 3) (G_aff (τ w) 3 3) := by
    intro w hw
    rw [← hg_W_pb, ← hG_aff_def]
    exact hfac0 w hw
  have hG_sm' : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β)
      (affineGncBox4 r_aff0) := by
    intro α β; rw [← hG_aff_def]; exact hG_sm α β
  have hG_symm' : ∀ z ∈ affineGncBox4 r_aff0, (G_aff z).IsSymm := by
    intro z hz; rw [← hG_aff_def]; exact hG_symm z hz
  have hG_gauge' : ∀ z ∈ affineGncBox4 r_aff0,
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0 := by
    intro z hz; rw [← hG_aff_def]; exact hG_gauge z hz
  have hG_det_B : ∀ w ∈ B, (G_aff (τ w)).det ≠ 0 := by
    intro w hw
    have hreg := (hfac w hw).2.1
    rw [← hG_aff_def]
    change ((jacobianMat4 Ξ_aff (τ w)).transpose * g (Ξ_aff (τ w)) *
      jacobianMat4 Ξ_aff (τ w)).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hreg.2.2 (hVac.lorentzian _ (hΞa_maps hreg.1)).det_neg.ne)
      hreg.2.2
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨hrf_sm, hΓ_sm, _, _⟩
  have hgW_symm : ∀ z ∈ U, (g_W z).IsSymm := fun z hz => (hVacW.lorentzian z hz).isSymm
  have hgW_det : ∀ z ∈ U, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  -- Smoothness and stationary invariance of gradNormSq4 g_W modelShellRfn4 on U
  have hgrad_sm : ContDiffOn ℝ (⊤ : ℕ∞) (gradNormSq4 g_W modelShellRfn4) U := by
    have hinv_sm := fun μ ν => contDiffOn_matrix4_inv hVacW.smooth hgW_det μ ν
    have hp_sm := fun μ => contDiffOn_pderiv4_of_isOpen hOpenU hrf_sm μ
    unfold gradNormSq4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hinv_sm μ ν).mul (hp_sm μ)).mul (hp_sm ν)
  have hinv_T_gW : ∀ s : ℝ, ∀ z ∈ U, g_W (modelShellFlowT4 s z) = g_W z := by
    intro s z hz
    rw [← hg_W_pb]
    exact (modelShell_stationary_killing hVac hKillT hΦT_sm hΦT_maps hΦT_zero hΦT_add
      hΦT_gen hΞs_sm hΞs_maps hΞs_flowT).1 s z hz
  have hgrad_flowT : ∀ s : ℝ, ∀ z ∈ U,
      gradNormSq4 g_W modelShellRfn4 (modelShellFlowT4 s z) =
        gradNormSq4 g_W modelShellRfn4 z := by
    intro s z hz
    have hflowU := (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.1
    have hrfT := (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsz_U : modelShellFlowT4 s z ∈ U := hflowU s hz
    have hp_eq : ∀ μ : Fin 4,
        pderiv4 μ modelShellRfn4 (modelShellFlowT4 s z) = pderiv4 μ modelShellRfn4 z := by
      intro μ
      have hd1 : DifferentiableAt ℝ modelShellRfn4 (modelShellFlowT4 s z) :=
        (hrf_sm.contDiffAt (hOpenU.mem_nhds hsz_U)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ modelShellRfn4 z :=
        (hrf_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
      have hl1 := (directional_sum_pderiv4_eq_deriv_mc (v := basisVec4 μ) hd1).2
      have hl2 := (directional_sum_pderiv4_eq_deriv_mc (v := basisVec4 μ) hd2).2
      have hsum : ∀ u : Vec4,
          (∑ α : Fin 4, basisVec4 μ α * pderiv4 α modelShellRfn4 u) =
            pderiv4 μ modelShellRfn4 u := by
        intro u
        simp_rw [basisVec4_coord_mc]
        simp
      rw [hsum] at hl1 hl2
      have hfn : (fun t : ℝ => modelShellRfn4 (modelShellFlowT4 s z + t • basisVec4 μ)) =
          fun t : ℝ => modelShellRfn4 (z + t • basisVec4 μ) := by
        ext t
        have htr : modelShellFlowT4 s z + t • basisVec4 μ =
            modelShellFlowT4 s (z + t • basisVec4 μ) := by
          unfold modelShellFlowT4; abel
        rw [htr, hrfT s (z + t • basisVec4 μ)]
      rw [hfn] at hl1
      exact hl1.unique hl2
    unfold gradNormSq4
    rw [hinv_T_gW s z hz]
    simp_rw [hp_eq]
  -- Exact closed-form evaluation of gradNormSq4 g_W modelShellRfn4 (χ w) on B
  have hgrad_χ := modelNonpole_gradNormSq4_closed_form ha₀ hr₁_pos hr₁_half hr₁_aff
    hrf_sm hgW_symm hgW_det hG_sm' hG_symm' hG_det_B hG_gauge'
    (fun z hz hz1 => by
      have hh := hG_hor_cal z hz hz1
      dsimp only at hh
      rw [hG_aff_def] at hh
      exact ⟨hh.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩)
    hfac
  -- Smooth discrepancy function Φ_E : Vec4 → ℝ on V4 = shellTube4 r₁ (zero ℝ × Vec3 diamonds)
  let psiV4 : Vec4 → Vec4 := fun z => modelShellPsi04 (z 0) (spatialVec3 z)
  have hpsiV4_sm : ContDiffOn ℝ (⊤ : ℕ∞) psiV4 V4 := by
    have hnz_V4 : ∀ z ∈ V4, spatialVec3 z ≠ 0 := by
      intro z hz h0; have h1 : (1 / 2 : ℝ) < ‖spatialVec3 z‖ := hz.2.1; rw [h0, norm_zero] at h1
      norm_num at h1
    have hproj_V4 := contDiffOn_radProjS2_spatialVec3 hnz_V4
    have hp0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (2 : ℝ) + z 0) V4 :=
      contDiffOn_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
    exact contDiff_mkShell4.comp_contDiffOn (contDiffOn_const.prodMk (hp0.smul hproj_V4))
  have hpsiV4_maps : MapsTo psiV4 V4 U := fun z hz =>
    (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 (z 0) hz.1 (spatialVec3 z) hz.2
  let Φ_E : Vec4 → ℝ := fun z =>
    modelShellGamma4 a₀ (psiV4 z) * gradNormSq4 g_W modelShellRfn4 (psiV4 z) - (z 0) ^ 2
  have hΓ_comp_raw := hΓ_sm.comp hpsiV4_sm hpsiV4_maps
  have hgrad_comp_raw := hgrad_sm.comp hpsiV4_sm hpsiV4_maps
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ_E V4 :=
    ((hΓ_comp_raw.congr fun _ _ => rfl).mul (hgrad_comp_raw.congr fun _ _ => rfl)).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn).pow 2)
  have hΦ_mk : ∀ r : ℝ, ∀ x : Vec3, Φ_E (mkShell4 r x) =
      modelShellGamma4 a₀ (modelShellPsi04 r x) *
        gradNormSq4 g_W modelShellRfn4 (modelShellPsi04 r x) - r ^ 2 := by
    intro r x
    dsimp only [Φ_E, psiV4]
    rw [show mkShell4 r x 0 = r from rfl, spatialVec3_mkShell4]
  let d1_E := pderiv4 0 Φ_E
  let d2_E := pderiv4 0 d1_E
  let d3_E := pderiv4 0 d2_E
  rcases hasDerivAt_pderiv4_zero_mkShell4 hΦ_sm with ⟨hd1_sm, hd1_deriv⟩
  rcases hasDerivAt_pderiv4_zero_mkShell4 hd1_sm with ⟨hd2_sm, hd2_deriv⟩
  rcases hasDerivAt_pderiv4_zero_mkShell4 hd2_sm with ⟨hd3_sm, hd3_deriv⟩
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hnonpole_vanish := modelShell_boosted_radial_norm_nonpole_vanish
    ha₀ hR0_a0 hσ_sign hr₁_pos hr₁_half hr₁_aff hP_nhek hhy_nhek hhφ_nhek hG_sm'
    (fun z hz hz1 => by
      have hh := hG_hor_cal z hz hz1
      dsimp only at hh
      rw [hG_aff_def] at hh
      exact hh)
    (fun w hw => (hfac w hw).2.1)
    hgrad_χ hΦ_mk hd1_deriv hd2_deriv
  -- Extend Φ_E, d1_E, d2_E = 0 at r = 0 to all q ∈ unitSphere2 by continuity
  have hext_S2 : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F V4 →
      (∀ q ∈ unitSphere2, q 2 ∈ Ioo (-1 : ℝ) 1 → F (mkShell4 0 q) = 0) →
      ∀ q ∈ unitSphere2, F (mkShell4 0 q) = 0 := by
    intro F hF_sm hF_np q hq
    let gH : Vec4 → ℝ := fun z => F (mkShell4 0 (radProjS2 (spatialVec3 z)))
    have hnz_U : ∀ z ∈ U, spatialVec3 z ≠ 0 :=
      fun z hz => (modelShellCollar4_radius_bounds hr₁_half hz).2.2.1
    have hproj_sm := contDiffOn_radProjS2_spatialVec3 hnz_U
    have hmk0_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 => mkShell4 0 (radProjS2 (spatialVec3 z))) U :=
      contDiff_mkShell4.comp_contDiffOn ((contDiffOn_const (c := (0 : ℝ))).prodMk hproj_sm)
    have hraw := hF_sm.comp hmk0_sm fun z hz =>
      mkShell4_mem_shellTube4 h0_Ioo
        (unitSphere2_subset_shellO_S2 (radProjS2_mem_unitSphere2 (hnz_U z hz)))
    have hgH_sm : ContDiffOn ℝ (⊤ : ℕ∞) gH U := hraw.congr fun _ _ => rfl
    have hgH_cont : ContinuousOn gH (modelShellHorizon4 r₁) :=
      hgH_sm.continuousOn.mono fun _ hz => hz.1
    have hz₀_H : modelShellPsi04 0 q ∈ modelShellHorizon4 r₁ :=
      (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).2.1 q (unitSphere2_subset_shellO_S2 hq)
    have hval := modelShellHorizon_eq_zero_of_nonpole hr₁_pos hgH_cont
      (fun z hz hy => hF_np _ (radProjS2_mem_unitSphere2 (hnz_U z hz.1)) hy)
      (modelShellPsi04 0 q) hz₀_H
    have hpr : radProjS2 (spatialVec3 (modelShellPsi04 0 q)) = q := by
      unfold modelShellPsi04
      rw [spatialVec3_mkShell4, add_zero, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
          radProjS2_eq_self hq, radProjS2_eq_self hq]
    dsimp only [gH] at hval
    rwa [hpr] at hval
  have hΦ0_all : ∀ q ∈ unitSphere2, Φ_E (mkShell4 0 q) = 0 :=
    hext_S2 hΦ_sm fun q hq hy => (hnonpole_vanish q hq hy).1
  have hd1_0_all : ∀ q ∈ unitSphere2, d1_E (mkShell4 0 q) = 0 :=
    hext_S2 hd1_sm fun q hq hy => (hnonpole_vanish q hq hy).2.1
  have hd2_0_all : ∀ q ∈ unitSphere2, d2_E (mkShell4 0 q) = 0 :=
    hext_S2 hd2_sm fun q hq hy => (hnonpole_vanish q hq hy).2.2
  -- Bound |d3_E| on compact K_col ⊆ V4 (r_col = r₁ / 2)
  let r_col := r₁ / 2
  have hr_col_pos : 0 < r_col := half_pos hr₁_pos
  have hr_col_lt : r_col < r₁ := half_lt_self hr₁_pos
  let K_col : Set Vec4 := (Function.uncurry mkShell4) '' (Icc (-r_col) r_col ×ˢ unitSphere2)
  have hK_comp : IsCompact K_col :=
    (isCompact_Icc.prod isCompact_unitSphere2).image contDiff_mkShell4.continuous
  have hK_ne : K_col.Nonempty := ⟨mkShell4 0 (mkVec3 1 0 0),
    ⟨(0, mkVec3 1 0 0), ⟨⟨by linarith, by linarith⟩, by
      change ‖mkVec3 1 0 0‖ = 1
      have hsq : ‖mkVec3 1 0 0‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]
      nlinarith only [norm_nonneg (mkVec3 1 0 0), hsq]⟩, rfl⟩⟩
  have hK_sub : K_col ⊆ V4 := by
    rintro _ ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩
    exact mkShell4_mem_shellTube4
      ⟨by linarith [hr.1, hr_col_lt], by linarith [hr.2, hr_col_lt]⟩
      (unitSphere2_subset_shellO_S2 hq)
  have hd3_cont_K : ContinuousOn (fun z => |d3_E z|) K_col :=
    (hd3_sm.continuousOn.mono hK_sub).abs
  rcases hK_comp.exists_isMaxOn hK_ne hd3_cont_K with ⟨p_max, hp_max, hmax_d3⟩
  let M₃ : ℝ := |d3_E p_max|
  have hM₃_nn : 0 ≤ M₃ := abs_nonneg _
  let C_collar : ℝ := M₃ + 1
  have hC_pos : 0 < C_collar := by dsimp only [C_collar]; linarith
  have hΦ_bound : ∀ r ∈ Icc (-r_col) r_col, ∀ q ∈ unitSphere2,
      |Φ_E (mkShell4 r q)| ≤ C_collar * |r| ^ 3 := by
    intro r hr q hq
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    have hr_abs : |r| ≤ r_col := abs_le.mpr hr
    have hseg_Icc : ∀ s ∈ Icc (-|r|) |r|, s ∈ Icc (-r_col) r_col ∧ s ∈ Ioo (-r₁) r₁ := by
      intro s hs
      have h1 : s ∈ Icc (-r_col) r_col := ⟨by linarith [hs.1, hr_abs], by linarith [hs.2, hr_abs]⟩
      exact ⟨h1, ⟨by linarith [h1.1, hr_col_lt], by linarith [h1.2, hr_col_lt]⟩⟩
    have hb_d2 : ∀ s ∈ Icc (-|r|) |r|, |d2_E (mkShell4 s q)| ≤ M₃ * |s| ^ 1 := by
      intro s hs
      have hs_abs : |s| ≤ |r| := abs_le.mpr hs
      have hsub_s : Icc (-|s|) |s| ⊆ Icc (-|r|) |r| :=
        fun u hu => ⟨by linarith [hu.1, hs_abs], by linarith [hu.2, hs_abs]⟩
      exact abs_le_mul_pow_of_hasDerivAt_zero (k := 0) (hd2_0_all q hq) hM₃_nn
        (fun u hu => hd3_deriv u (hseg_Icc u (hsub_s hu)).2 q hq_sh)
        (fun u hu => by
          rw [pow_zero, mul_one]
          exact hmax_d3 ⟨(u, q), ⟨(hseg_Icc u (hsub_s hu)).1, hq⟩, rfl⟩)
    have hb_d1 : ∀ s ∈ Icc (-|r|) |r|, |d1_E (mkShell4 s q)| ≤ M₃ * |s| ^ 2 := by
      intro s hs
      have hs_abs : |s| ≤ |r| := abs_le.mpr hs
      have hsub_s : Icc (-|s|) |s| ⊆ Icc (-|r|) |r| :=
        fun u hu => ⟨by linarith [hu.1, hs_abs], by linarith [hu.2, hs_abs]⟩
      exact abs_le_mul_pow_of_hasDerivAt_zero (k := 1) (hd1_0_all q hq) hM₃_nn
        (fun u hu => hd2_deriv u (hseg_Icc u (hsub_s hu)).2 q hq_sh)
        (fun u hu => hb_d2 u (hsub_s hu))
    have hb_Φ : |Φ_E (mkShell4 r q)| ≤ M₃ * |r| ^ 3 :=
      abs_le_mul_pow_of_hasDerivAt_zero (k := 2) (hΦ0_all q hq) hM₃_nn
        (fun u hu => hd1_deriv u (hseg_Icc u hu).2 q hq_sh)
        (fun u hu => hb_d1 u hu)
    have hpow_nn : 0 ≤ |r| ^ 3 := pow_nonneg (abs_nonneg r) 3
    dsimp only [C_collar]
    nlinarith only [hb_Φ, hpow_nn]
  have hcol_bound : ∀ z ∈ modelShellCollar4 r_col,
      |modelShellGamma4 a₀ z * gradNormSq4 g_W modelShellRfn4 z - (modelShellRfn4 z) ^ 2| ≤
        C_collar * |modelShellRfn4 z| ^ 3 := by
    intro z hz
    have hr_col_half : r_col ≤ 1 / 2 := le_trans hr_col_lt.le hr₁_half
    rcases (modelShellPsi04_properties hr_col_pos hr_col_half ha₀).2.2.2.2.2.1 z hz with
      ⟨v, q, hq_S2, hv_eq⟩
    let r := modelShellRfn4 z
    have hr_Icc : r ∈ Icc (-r_col) r_col := abs_le.mp (le_of_lt hz)
    have hψ_U : modelShellPsi04 r q ∈ U :=
      (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 r
        ⟨by linarith [hr_Icc.1, hr_col_lt], by linarith [hr_Icc.2, hr_col_lt]⟩
        q (unitSphere2_subset_shellO_S2 hq_S2)
    have hΓT := (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    conv_lhs => rw [← hv_eq]
    rw [hΓT v (modelShellPsi04 r q), hgrad_flowT v (modelShellPsi04 r q) hψ_U]
    have hrf_z : modelShellRfn4 (modelShellFlowT4 v (modelShellPsi04 r q)) = r := by
      rw [hv_eq]
    rw [hrf_z]
    rw [← hΦ_mk r q]
    exact hΦ_bound r hr_Icc q hq_S2
  refine ⟨C_collar, hC_pos, hcol_bound, fun x hx => ?_⟩
  have hb0 := hcol_bound x hx.1
  rw [hx.2] at hb0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, abs_zero,
    mul_zero, abs_nonpos_iff] at hb0
  have hnz_x : spatialVec3 x ≠ 0 :=
    (modelShellCollar4_radius_bounds (le_trans hr_col_lt.le hr₁_half) hx.1).2.2.1
  have hΓ_pos_x : 0 < modelShellGamma4 a₀ x := by
    have hb := (modelShellGamma4_bounds ha₀ hnz_x).1
    have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
    linarith
  exact (mul_eq_zero.mp hb0).resolve_left hΓ_pos_x.ne'

/-- Stationary translation invariance (`modelShellFlowT4 s`) of coordinate partial derivatives
`pderiv4 α h` on `modelShellCollar4 r₁` for any smooth `modelShellFlowT4`-invariant scalar `h`. -/
private lemma modelShell_flowT_pderiv_invariance {h : Vec4 → ℝ} {r₁ : ℝ}
    (hh_sm : ContDiffOn ℝ (⊤ : ℕ∞) h (modelShellCollar4 r₁))
    (hh_inv : ∀ s : ℝ, ∀ u ∈ modelShellCollar4 r₁, h (modelShellFlowT4 s u) = h u) :
    ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₁, ∀ α : Fin 4,
      pderiv4 α h (modelShellFlowT4 s z) = pderiv4 α h z := by
  intro s z hz α
  let U := modelShellCollar4 r₁
  have hOpenU : IsOpen U := isOpen_modelShellCollar4 r₁
  have hflowU := (modelShell_flow_and_invariance_properties r₁ 1).2.2.2.1
  have hsz_U : modelShellFlowT4 s z ∈ U := hflowU s hz
  have hd1 : DifferentiableAt ℝ h (modelShellFlowT4 s z) :=
    (hh_sm.contDiffAt (hOpenU.mem_nhds hsz_U)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ h z :=
    (hh_sm.contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
  have hl1 := (directional_sum_pderiv4_eq_deriv_mc (v := basisVec4 α) hd1).2
  have hl2 := (directional_sum_pderiv4_eq_deriv_mc (v := basisVec4 α) hd2).2
  have hsum : ∀ u : Vec4,
      (∑ μ : Fin 4, basisVec4 α μ * pderiv4 μ h u) = pderiv4 α h u := by
    intro u; simp_rw [basisVec4_coord_mc]; simp
  rw [hsum] at hl1 hl2
  have hc : Continuous (fun t : ℝ => z + t • basisVec4 α) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hm : {t : ℝ | z + t • basisVec4 α ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hOpenU.mem_nhds hz)
  have hev : (fun t : ℝ => h (modelShellFlowT4 s z + t • basisVec4 α)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => h (z + t • basisVec4 α) := by
    filter_upwards [hm] with t ht
    have htr : modelShellFlowT4 s z + t • basisVec4 α =
        modelShellFlowT4 s (z + t • basisVec4 α) := by
      unfold modelShellFlowT4; abel
    rw [htr, hh_inv s (z + t • basisVec4 α) ht]
  exact (hl1.congr_of_eventuallyEq hev.symm).unique hl2

/-- Stationary translation invariance (`modelShellFlowT4 s`) of `modelShellL04 a₀`,
`modelShellZ4`, `christoffel4 g_W`, `covDerivVec10_4 g_W (modelShellL04 a₀)`, and
`lieDerivMetric4 modelShellZ4 g_W` on `modelShellCollar4 r₁`. -/
private lemma modelShell_flowT_chr_cov_lie_invariance
    {g_W : Sym2Field4} {a₀ r₁ : ℝ}
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₁))
    (ha₀ : 0 < a₀) (hr₁_half : r₁ ≤ 1 / 2)
    (hgW_inv : ∀ s : ℝ, ∀ u ∈ modelShellCollar4 r₁, g_W (modelShellFlowT4 s u) = g_W u) :
    let U := modelShellCollar4 r₁
    let L₀_W := modelShellL04 a₀
    (∀ s : ℝ, ∀ z : Vec4, L₀_W (modelShellFlowT4 s z) = L₀_W z) ∧
    (∀ s : ℝ, ∀ z : Vec4, modelShellZ4 (modelShellFlowT4 s z) = modelShellZ4 z) ∧
    (∀ s : ℝ, ∀ z ∈ U, ∀ σ μ ν : Fin 4,
      christoffel4 g_W (modelShellFlowT4 s z) σ μ ν = christoffel4 g_W z σ μ ν) ∧
    (∀ s : ℝ, ∀ z ∈ U, ∀ α μ : Fin 4,
      covDerivVec10_4 g_W L₀_W (modelShellFlowT4 s z) α μ =
        covDerivVec10_4 g_W L₀_W z α μ) ∧
    (∀ s : ℝ, ∀ z ∈ U, ∀ μ ν : Fin 4,
      lieDerivMetric4 modelShellZ4 g_W (modelShellFlowT4 s z) μ ν =
        lieDerivMetric4 modelShellZ4 g_W z μ ν) := by
  intro U L₀_W
  rcases modelShell_flow_and_invariance_properties r₁ a₀ with
    ⟨hspT, _, _, _, _, _, _, _, _, _, _, _, _, _, hΓT, _, _, _⟩
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨_, _, _, hL₀_sm⟩
  have hL₀_inv : ∀ s : ℝ, ∀ z : Vec4, L₀_W (modelShellFlowT4 s z) = L₀_W z := by
    intro s z; dsimp only [L₀_W, modelShellL04]; rw [hspT s z, hΓT s z]
  have hZ_inv : ∀ s : ℝ, ∀ z : Vec4, modelShellZ4 (modelShellFlowT4 s z) = modelShellZ4 z := by
    intro s z
    ext σ; revert σ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
      simp [modelShellZ4, modelShellFlowT4, mkVec4, basisVec4, EuclideanSpace.single]
  have hpg : ∀ s : ℝ, ∀ z ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => g_W u μ ν) (modelShellFlowT4 s z) =
        pderiv4 α (fun u => g_W u μ ν) z :=
    fun s z hz α μ ν => modelShell_flowT_pderiv_invariance (hVacW.smooth μ ν)
      (fun t u hu => congr_fun (congr_fun (hgW_inv t u hu) μ) ν) s z hz α
  have hpL : ∀ s : ℝ, ∀ z ∈ U, ∀ α μ : Fin 4,
      pderiv4 α (fun u => L₀_W u μ) (modelShellFlowT4 s z) =
        pderiv4 α (fun u => L₀_W u μ) z :=
    fun s z hz α μ => modelShell_flowT_pderiv_invariance
      ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn hL₀_sm)
      (fun t u _ => congr_arg (fun v : Vec4 => v μ) (hL₀_inv t u)) s z hz α
  have hpZ : ∀ s : ℝ, ∀ z ∈ U, ∀ α μ : Fin 4,
      pderiv4 α (fun u => modelShellZ4 u μ) (modelShellFlowT4 s z) =
        pderiv4 α (fun u => modelShellZ4 u μ) z :=
    fun s z hz α μ => modelShell_flowT_pderiv_invariance
      (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp contDiff_modelShellZ4).contDiffOn)
      (fun t u _ => congr_arg (fun v : Vec4 => v μ) (hZ_inv t u)) s z hz α
  have hchr : ∀ s : ℝ, ∀ z ∈ U, ∀ σ μ ν : Fin 4,
      christoffel4 g_W (modelShellFlowT4 s z) σ μ ν = christoffel4 g_W z σ μ ν := by
    intro s z hz σ μ ν
    unfold christoffel4
    rw [hgW_inv s z hz]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hpg s z hz μ ν ρ, hpg s z hz ν μ ρ, hpg s z hz ρ μ ν]
  refine ⟨hL₀_inv, hZ_inv, hchr, ?_, ?_⟩
  · intro s z hz α μ
    unfold covDerivVec10_4
    rw [hpL s z hz α μ, hL₀_inv s z]
    congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hchr s z hz μ α lam]
  · intro s z hz μ ν
    unfold lieDerivMetric4
    rw [hZ_inv s z, hgW_inv s z hz]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun α _ => by rw [hpg s z hz α μ ν]
      · refine Finset.sum_congr rfl fun α _ => by rw [hpZ s z hz μ α]
    · refine Finset.sum_congr rfl fun α _ => by rw [hpZ s z hz ν α]

private abbrev E20 : Type := EuclideanSpace ℝ (Fin 20)

private def fin20Idx (ν τ : Fin 4) : Fin 20 := ⟨4 + 4 * ν.val + τ.val, by omega⟩

private lemma fin20Idx_ne_low (ν τ : Fin 4) :
    fin20Idx ν τ ≠ 0 ∧ fin20Idx ν τ ≠ 1 ∧ fin20Idx ν τ ≠ 2 ∧ fin20Idx ν τ ≠ 3 := by
  simp only [fin20Idx, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 20).val = 3 := rfl
  rw [h3]
  omega

private lemma fin20Idx_inj (ν₁ τ₁ ν₂ τ₂ : Fin 4) :
    fin20Idx ν₁ τ₁ = fin20Idx ν₂ τ₂ ↔ ν₁ = ν₂ ∧ τ₁ = τ₂ := by
  constructor
  · intro h
    simp only [fin20Idx, Fin.ext_iff] at h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def vec3OfE20 (Y : E20) : Vec3 :=
  (Y 1) • basisVec3 0 + (Y 2) • basisVec3 1 + (Y 3) • basisVec3 2

private lemma contDiff_vec3OfE20 : ContDiff ℝ (⊤ : ℕ∞) vec3OfE20 :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 20)).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 20)).contDiff.smul contDiff_const)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 20)).contDiff.smul contDiff_const))

private def initVec20 (x : Vec3) : E20 :=
  (x 0) • EuclideanSpace.single (1 : Fin 20) (1 : ℝ) +
  (x 1) • EuclideanSpace.single (2 : Fin 20) (1 : ℝ) +
  (x 2) • EuclideanSpace.single (3 : Fin 20) (1 : ℝ)

private lemma contDiff_initVec20 : ContDiff ℝ (⊤ : ℕ∞) initVec20 :=
  ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.smul contDiff_const)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.smul contDiff_const))

private lemma e20_single_apply (i j : Fin 20) (a : ℝ) :
    (EuclideanSpace.single i a : E20) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma e20_sum_fin4_apply (g : Fin 4 → E20) (j : Fin 20) :
    (∑ a : Fin 4, g a) j = ∑ a : Fin 4, (g a) j := by
  simp [Fin.sum_univ_four]

private lemma initVec20_coords (x : Vec3) :
    (initVec20 x) 0 = 0 ∧
    (initVec20 x) 1 = x 0 ∧
    (initVec20 x) 2 = x 1 ∧
    (initVec20 x) 3 = x 2 ∧
    vec3OfE20 (initVec20 x) = x ∧
    (∀ ν τ : Fin 4, (initVec20 x) (fin20Idx ν τ) = 0) := by
  have h0 : (initVec20 x) 0 = 0 := by simp [initVec20]
  have h1 : (initVec20 x) 1 = x 0 := by simp [initVec20]
  have h2 : (initVec20 x) 2 = x 1 := by simp [initVec20]
  have h3 : (initVec20 x) 3 = x 2 := by simp [initVec20]
  have hv : vec3OfE20 (initVec20 x) = x := by
    ext i; fin_cases i <;> simp [vec3OfE20, h1, h2, h3, basisVec3, EuclideanSpace.single]
  refine ⟨h0, h1, h2, h3, hv, fun ν τ => ?_⟩
  rcases fin20Idx_ne_low ν τ with ⟨_, hne1, hne2, hne3⟩
  simp [initVec20, hne1, hne2, hne3]

/-- **Parametric Radial ODE Solution for the Skew-Symmetric Auxiliary Tensor `A_aux_W` (`0 sorry`)**:
Integrates the linear radial transport equation `∇_{L₀_W} A_aux_W = (∇ L₀_W) ∧ (ℒ_{Z_W} g_W)`
across a neighborhood `modelShellCollar4 r_col` (`0 < r_col ≤ r₁ / 2`) with `A_aux_W = 0` on
`modelShellHorizon4 r_col`, skew-symmetry `A_aux_W + A_aux_Wᵀ = 0`, and `modelShellFlowT4`-invariance. -/
lemma exists_modelShell_aux_tensor
    {g_W : Sym2Field4} {a₀ r₁ : ℝ}
    (hVacW : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₁))
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hgW_inv : ∀ s : ℝ, ∀ z ∈ modelShellCollar4 r₁, g_W (modelShellFlowT4 s z) = g_W z) :
    ∃ (r_col : ℝ) (A_aux_W : Sym2Field4),
      0 < r_col ∧ r_col ≤ r₁ / 2 ∧
      (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux_W z μ ν) (modelShellCollar4 r_col)) ∧
      (∀ z ∈ modelShellCollar4 r_col, ∀ p q : Fin 4, A_aux_W z p q + A_aux_W z q p = 0) ∧
      (∀ x ∈ modelShellHorizon4 r_col, ∀ ν τ : Fin 4, A_aux_W x ν τ = 0) ∧
      (∀ s : ℝ, ∀ x ∈ modelShellCollar4 r_col, ∀ μ ν : Fin 4,
        pullbackSym2_4 (modelShellFlowT4 s) A_aux_W x μ ν = A_aux_W x μ ν) ∧
      (∀ z ∈ modelShellCollar4 r_col, ∀ ν τ : Fin 4,
        ∑ μ : Fin 4, modelShellL04 a₀ z μ * covDerivSym2_4 g_W A_aux_W z μ ν τ =
          (∑ μ : Fin 4, covDerivVec10_4 g_W (modelShellL04 a₀) z τ μ *
            lieDerivMetric4 modelShellZ4 g_W z ν μ) -
          (∑ μ : Fin 4, covDerivVec10_4 g_W (modelShellL04 a₀) z ν μ *
            lieDerivMetric4 modelShellZ4 g_W z τ μ)) := by
  let U := modelShellCollar4 r₁
  let L₀_W := modelShellL04 a₀
  have hOpenU : IsOpen U := isOpen_modelShellCollar4 r₁
  rcases contDiffOn_modelShell_fields hr₁_half ha₀ with ⟨_, hΓ_sm, _, hL₀_sm⟩
  have hgW_det : ∀ z ∈ U, (g_W z).det ≠ 0 := fun z hz => (hVacW.lorentzian z hz).det_neg.ne
  have hchr_sm : ∀ σ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g_W z σ μ ν) U :=
    fun σ μ ν => contDiffOn_christoffel4 hOpenU hVacW.smooth hgW_det σ μ ν
  have hL_coord_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀_W z α) U :=
    fun α => (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hL₀_sm
  have hZ_coord_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => modelShellZ4 z α) U :=
    fun α => ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp contDiff_modelShellZ4).contDiffOn
  have hcovL_sm : ∀ α μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g_W L₀_W z α μ) U :=
    fun α μ => (contDiffOn_pderiv4_of_isOpen hOpenU (hL_coord_sm μ) α).add
      (ContDiffOn.sum fun lam _ => (hchr_sm μ α lam).mul (hL_coord_sm lam))
  have hlieZ_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => lieDerivMetric4 modelShellZ4 g_W z μ ν) U :=
    fun μ ν =>
      ((ContDiffOn.sum fun α _ =>
          (hZ_coord_sm α).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hVacW.smooth μ ν) α)).add
       (ContDiffOn.sum fun α _ =>
          (hVacW.smooth α ν).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord_sm α) μ))).add
       (ContDiffOn.sum fun α _ =>
          (hVacW.smooth μ α).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord_sm α) ν))
  let B_U : Fin 4 → Fin 4 → Vec4 → ℝ := fun lam ν z =>
    ∑ μ : Fin 4, L₀_W z μ * christoffel4 g_W z lam μ ν
  let S_U : Fin 4 → Fin 4 → Vec4 → ℝ := fun ν τ z =>
    (∑ μ : Fin 4, covDerivVec10_4 g_W L₀_W z τ μ * lieDerivMetric4 modelShellZ4 g_W z ν μ) -
    (∑ μ : Fin 4, covDerivVec10_4 g_W L₀_W z ν μ * lieDerivMetric4 modelShellZ4 g_W z τ μ)
  have hB_sm : ∀ lam ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (B_U lam ν) U :=
    fun lam ν => ContDiffOn.sum fun μ _ => (hL_coord_sm μ).mul (hchr_sm lam μ ν)
  have hS_sm : ∀ ν τ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (S_U ν τ) U :=
    fun ν τ =>
      (ContDiffOn.sum fun μ _ => (hcovL_sm τ μ).mul (hlieZ_sm ν μ)).sub
      (ContDiffOn.sum fun μ _ => (hcovL_sm ν μ).mul (hlieZ_sm τ μ))
  have hS_skew : ∀ ν τ : Fin 4, ∀ z : Vec4, S_U τ ν z = -S_U ν τ z := by
    intro ν τ z; dsimp only [S_U]; ring
  rcases modelShell_flowT_chr_cov_lie_invariance hVacW ha₀ hr₁_half hgW_inv with
    ⟨hL₀_invT, _, hchr_invT, hcovL_invT, hlieZ_invT⟩
  have hB_invT : ∀ s : ℝ, ∀ z ∈ U, ∀ lam ν : Fin 4,
      B_U lam ν (modelShellFlowT4 s z) = B_U lam ν z := by
    intro s z hz lam ν
    dsimp only [B_U]
    refine Finset.sum_congr rfl fun μ _ => by dsimp only [L₀_W]; rw [hL₀_invT s z, hchr_invT s z hz lam μ ν]
  have hS_invT : ∀ s : ℝ, ∀ z ∈ U, ∀ ν τ : Fin 4,
      S_U ν τ (modelShellFlowT4 s z) = S_U ν τ z := by
    intro s z hz ν τ
    dsimp only [S_U]
    congr 1
    · exact Finset.sum_congr rfl fun μ _ => by rw [hcovL_invT s z hz τ μ, hlieZ_invT s z hz ν μ]
    · exact Finset.sum_congr rfl fun μ _ => by rw [hcovL_invT s z hz ν μ, hlieZ_invT s z hz τ μ]
  -- Parametric autonomous ODE on Ω20 ⊆ E20
  let Ω20 : Set E20 := {Y : E20 | Y 0 ∈ Ioo (-r₁) r₁ ∧ vec3OfE20 Y ∈ shellO_S2}
  have hOpen20 : IsOpen Ω20 :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 20)).continuous).inter
      (isOpen_shellO_S2.preimage contDiff_vec3OfE20.continuous)
  let K20 : Set E20 := initVec20 '' unitSphere2
  have hK20_comp : IsCompact K20 := isCompact_unitSphere2.image contDiff_initVec20.continuous
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hK20_sub : K20 ⊆ Ω20 := by
    rintro _ ⟨q, hq, rfl⟩
    rcases initVec20_coords q with ⟨hc0, _, _, _, hcv, _⟩
    exact ⟨by rw [hc0]; exact h0_Ioo, by rw [hcv]; exact unitSphere2_subset_shellO_S2 hq⟩
  let ψ20 : E20 → Vec4 := fun Y => modelShellPsi04 (Y 0) (vec3OfE20 Y)
  have hψ20_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ20 Ω20 := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : E20 => (Y 0, vec3OfE20 Y)) Ω20 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 20)).contDiff.contDiffOn.prodMk
        contDiff_vec3OfE20.contDiffOn
    exact ((contDiffOn_modelShellPsi04 r₁).comp harg fun Y hY => hY).congr fun _ _ => rfl
  have hψ20_maps : MapsTo ψ20 Ω20 U := fun Y hY =>
    (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 (Y 0) hY.1 (vec3OfE20 Y) hY.2
  let F20 : E20 → E20 := fun Y =>
    EuclideanSpace.single (0 : Fin 20) (1 : ℝ) +
    ∑ ν : Fin 4, ∑ τ : Fin 4,
      (modelShellGamma4 a₀ (ψ20 Y) *
        ((∑ lam : Fin 4, B_U lam ν (ψ20 Y) * Y (fin20Idx lam τ)) +
         (∑ lam : Fin 4, B_U lam τ (ψ20 Y) * Y (fin20Idx ν lam)) +
         S_U ν τ (ψ20 Y))) •
        EuclideanSpace.single (fin20Idx ν τ) (1 : ℝ)
  have hF20_sm : ContDiffOn ℝ (⊤ : ℕ∞) F20 Ω20 := by
    have hΓ20 := hΓ_sm.comp hψ20_sm hψ20_maps
    have hB20 := fun lam ν => (hB_sm lam ν).comp hψ20_sm hψ20_maps
    have hS20 := fun ν τ => (hS_sm ν τ).comp hψ20_sm hψ20_maps
    have hproj20 : ∀ i : Fin 20, ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : E20 => Y i) Ω20 := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
    refine contDiffOn_const.add (ContDiffOn.sum fun ν _ => ContDiffOn.sum fun τ _ => ?_)
    refine (hΓ20.mul (((ContDiffOn.sum fun lam _ => (hB20 lam ν).mul
        (hproj20 (fin20Idx lam τ))).add
      (ContDiffOn.sum fun lam _ => (hB20 lam τ).mul
        (hproj20 (fin20Idx ν lam)))).add (hS20 ν τ))).smul contDiffOn_const
  have hF20_coords : ∀ Y : E20,
      (F20 Y) 0 = 1 ∧
      (F20 Y) 1 = 0 ∧ (F20 Y) 2 = 0 ∧ (F20 Y) 3 = 0 ∧
      (∀ ν τ : Fin 4,
        (F20 Y) (fin20Idx ν τ) =
          modelShellGamma4 a₀ (ψ20 Y) *
            ((∑ lam : Fin 4, B_U lam ν (ψ20 Y) * Y (fin20Idx lam τ)) +
             (∑ lam : Fin 4, B_U lam τ (ψ20 Y) * Y (fin20Idx ν lam)) +
             S_U ν τ (ψ20 Y))) := by
    intro Y
    let coeff : Fin 4 → Fin 4 → ℝ := fun ν τ =>
      modelShellGamma4 a₀ (ψ20 Y) *
        ((∑ lam : Fin 4, B_U lam ν (ψ20 Y) * Y (fin20Idx lam τ)) +
         (∑ lam : Fin 4, B_U lam τ (ψ20 Y) * Y (fin20Idx ν lam)) +
         S_U ν τ (ψ20 Y))
    have hF_eval : ∀ j : Fin 20,
        (F20 Y) j = (if j = 0 then (1 : ℝ) else 0) +
          ∑ ν : Fin 4, ∑ τ : Fin 4, coeff ν τ * (if j = fin20Idx ν τ then 1 else 0) := by
      intro j
      change (EuclideanSpace.single (0 : Fin 20) (1 : ℝ) : E20) j +
        (∑ ν : Fin 4, ∑ τ : Fin 4,
          coeff ν τ • (EuclideanSpace.single (fin20Idx ν τ) (1 : ℝ) : E20)) j = _
      rw [e20_single_apply, e20_sum_fin4_apply]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [e20_sum_fin4_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, e20_single_apply]
    have hlow_zero : ∀ j : Fin 20, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) →
        ∑ ν : Fin 4, ∑ τ : Fin 4, coeff ν τ * (if j = fin20Idx ν τ then 1 else 0) = 0 := by
      intro j hj
      refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun τ _ => ?_
      rcases fin20Idx_ne_low ν τ with ⟨h0, h1, h2, h3⟩
      have hne : j ≠ fin20Idx ν τ := by
        rcases hj with rfl | rfl | rfl | rfl
        · exact h0.symm
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
      simp [hne]
    have hc0 : (F20 Y) 0 = 1 := by rw [hF_eval 0, hlow_zero 0 (Or.inl rfl)]; simp
    have hc1 : (F20 Y) 1 = 0 := by rw [hF_eval 1, hlow_zero 1 (Or.inr (Or.inl rfl))]; simp
    have hc2 : (F20 Y) 2 = 0 := by rw [hF_eval 2, hlow_zero 2 (Or.inr (Or.inr (Or.inl rfl)))]; simp
    have hc3 : (F20 Y) 3 = 0 := by rw [hF_eval 3, hlow_zero 3 (Or.inr (Or.inr (Or.inr rfl)))]; simp
    refine ⟨hc0, hc1, hc2, hc3, fun ν₀ τ₀ => ?_⟩
    rcases fin20Idx_ne_low ν₀ τ₀ with ⟨hne0, _, _, _⟩
    rw [hF_eval (fin20Idx ν₀ τ₀)]
    simp only [hne0, ↓reduceIte, zero_add, fin20Idx_inj]
    rw [Finset.sum_eq_single ν₀]
    · rw [Finset.sum_eq_single τ₀]
      · simp [coeff]
      · intro τ _ hτ
        split_ifs with h
        · exact False.elim (hτ h.2.symm)
        · ring
      · intro habs; exact False.elim (habs (Finset.mem_univ τ₀))
    · intro ν _ hν
      refine Finset.sum_eq_zero fun τ _ => ?_
      split_ifs with h
      · exact False.elim (hν h.1.symm)
      · ring
    · intro habs; exact False.elim (habs (Finset.mem_univ ν₀))
  rcases exists_contDiffOn_ode_flow_on_compact hOpen20 hK20_comp hK20_sub hF20_sm with
    ⟨ε_ode, W20, Φ20, hε_pos, hOpenW20, hK20_W, _, hΦ20_sm, _, hΦ20_zero, hΦ20_ode, _⟩
  let r_col : ℝ := min (r₁ / 2) (ε_ode / 2)
  have hr_col_pos : 0 < r_col := lt_min (half_pos hr₁_pos) (half_pos hε_pos)
  have hr_col_le : r_col ≤ r₁ / 2 := min_le_left _ _
  have hr_col_lt_r1 : r_col < r₁ := lt_of_le_of_lt hr_col_le (half_lt_self hr₁_pos)
  have hr_col_lt_ε : r_col < ε_ode := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  have hr_col_half : r_col ≤ 1 / 2 := le_trans hr_col_lt_r1.le hr₁_half
  -- First four coordinates of Φ20 s (initVec20 q) for q ∈ unitSphere2 and s ∈ Ioo (-ε_ode) ε_ode
  have hΦ20_low : ∀ q ∈ unitSphere2, ∀ s ∈ Ioo (-ε_ode) ε_ode,
      (Φ20 s (initVec20 q)) 0 = s ∧ vec3OfE20 (Φ20 s (initVec20 q)) = q := by
    intro q hq s hs
    have hy0_W : initVec20 q ∈ W20 := hK20_W ⟨q, hq, rfl⟩
    rcases initVec20_coords q with ⟨hi0, hi1, hi2, hi3, _, _⟩
    have hs_abs : |s| < ε_ode := abs_lt.mpr hs
    have hseg : ∀ u ∈ Icc (-|s|) |s|, u ∈ Ioo (-ε_ode) ε_ode := fun u hu =>
      ⟨by linarith [hu.1, hs_abs], by linarith [hu.2, hs_abs]⟩
    have hcoord_ode : ∀ (i : Fin 20) (t : ℝ), t ∈ Ioo (-ε_ode) ε_ode →
        HasDerivAt (fun u => (Φ20 u (initVec20 q)) i) ((F20 (Φ20 t (initVec20 q))) i) t :=
      fun i t ht => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (hΦ20_ode t ht _ hy0_W)
    have h0_eq : (Φ20 s (initVec20 q)) 0 = s := by
      have hb := abs_le_mul_pow_of_hasDerivAt_zero (k := 0)
        (f := fun u => (Φ20 u (initVec20 q)) 0 - u) (f' := fun _ => 0) (M := 0)
        (by rw [hΦ20_zero _ hy0_W, hi0, sub_self]) le_rfl
        (fun u hu => by
          have hd := (hcoord_ode 0 u (hseg u hu)).sub (hasDerivAt_id u)
          rwa [(hF20_coords (Φ20 u (initVec20 q))).1, sub_self] at hd)
        (fun _ _ => by simp)
      simp only [zero_mul, abs_nonpos_iff] at hb
      exact sub_eq_zero.mp hb
    have h123 : (Φ20 s (initVec20 q)) 1 = q 0 ∧
        (Φ20 s (initVec20 q)) 2 = q 1 ∧ (Φ20 s (initVec20 q)) 3 = q 2 := by
      have hconst : ∀ (i : Fin 20) (c_val : ℝ), (initVec20 q) i = c_val →
          (∀ Y : E20, (F20 Y) i = 0) → (Φ20 s (initVec20 q)) i = c_val := by
        intro i c_val hinit hF0
        have hb := abs_le_mul_pow_of_hasDerivAt_zero (k := 0)
          (f := fun u => (Φ20 u (initVec20 q)) i - c_val) (f' := fun _ => 0) (M := 0)
          (by rw [hΦ20_zero _ hy0_W, hinit, sub_self]) le_rfl
          (fun u hu => by
            have hd := (hcoord_ode i u (hseg u hu)).sub_const c_val
            rwa [hF0 (Φ20 u (initVec20 q))] at hd)
          (fun _ _ => by simp)
        simp only [zero_mul, abs_nonpos_iff] at hb
        exact sub_eq_zero.mp hb
      exact ⟨hconst 1 (q 0) hi1 fun Y => (hF20_coords Y).2.1,
             hconst 2 (q 1) hi2 fun Y => (hF20_coords Y).2.2.1,
             hconst 3 (q 2) hi3 fun Y => (hF20_coords Y).2.2.2.1⟩
    refine ⟨h0_eq, ?_⟩
    ext j; fin_cases j <;>
      simp [vec3OfE20, h123.1, h123.2.1, h123.2.2, basisVec3, EuclideanSpace.single]
  -- Define A_raw and skew-symmetrized A_aux_W on modelShellCollar4 r_col
  let U_col := modelShellCollar4 r_col
  let H_col := modelShellHorizon4 r_col
  have hOpen_col : IsOpen U_col := isOpen_modelShellCollar4 r_col
  let A_raw : Sym2Field4 := fun z => Matrix.of fun ν τ =>
    (Φ20 (modelShellRfn4 z) (initVec20 (radProjS2 (spatialVec3 z)))) (fin20Idx ν τ)
  let A_aux_W : Sym2Field4 := fun z => Matrix.of fun ν τ =>
    (1 / 2 : ℝ) * (A_raw z ν τ - A_raw z τ ν)
  have hAraw_sm : ∀ ν τ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_raw z ν τ) U_col := by
    intro ν τ
    rcases contDiffOn_modelShell_fields hr_col_half ha₀ with ⟨hrf_col_sm, _, _, _⟩
    have hnz_col : ∀ z ∈ U_col, spatialVec3 z ≠ 0 :=
      fun z hz => (modelShellCollar4_radius_bounds hr_col_half hz).2.2.1
    have hproj_col_sm := contDiffOn_radProjS2_spatialVec3 hnz_col
    have harg_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 => (modelShellRfn4 z, initVec20 (radProjS2 (spatialVec3 z)))) U_col :=
      hrf_col_sm.prodMk (contDiff_initVec20.comp_contDiffOn hproj_col_sm)
    have harg_maps : MapsTo
        (fun z : Vec4 => (modelShellRfn4 z, initVec20 (radProjS2 (spatialVec3 z)))) U_col
        (Ioo (-ε_ode) ε_ode ×ˢ W20) := fun z hz =>
      ⟨abs_lt.mp (lt_trans hz hr_col_lt_ε),
       hK20_W ⟨radProjS2 (spatialVec3 z), radProjS2_mem_unitSphere2 (hnz_col z hz), rfl⟩⟩
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (fin20Idx ν τ)).contDiff.comp_contDiffOn
      (hΦ20_sm.comp harg_sm harg_maps)).congr fun _ _ => rfl
  have hAaux_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux_W z μ ν) U_col :=
    fun μ ν => contDiffOn_const.mul ((hAraw_sm μ ν).sub (hAraw_sm ν μ))
  have hAaux_skew : ∀ z ∈ U_col, ∀ p q : Fin 4, A_aux_W z p q + A_aux_W z q p = 0 := by
    intro z _ p q; dsimp only [A_aux_W]; simp only [Matrix.of_apply]; ring
  have hAaux_H : ∀ x ∈ H_col, ∀ ν τ : Fin 4, A_aux_W x ν τ = 0 := by
    intro x hx ν τ
    have hnz : spatialVec3 x ≠ 0 := (modelShellCollar4_radius_bounds hr_col_half hx.1).2.2.1
    let q := radProjS2 (spatialVec3 x)
    have hq : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
    have hy_W : initVec20 q ∈ W20 := hK20_W ⟨q, hq, rfl⟩
    have hraw0 : ∀ a b : Fin 4, A_raw x a b = 0 := by
      intro a b
      dsimp only [A_raw]; simp only [Matrix.of_apply]
      rw [hx.2, hΦ20_zero _ hy_W]
      exact (initVec20_coords q).2.2.2.2.2 a b
    dsimp only [A_aux_W]; simp only [Matrix.of_apply, hraw0]; ring
  have hAaux_flowT : ∀ s : ℝ, ∀ x ∈ U_col, ∀ μ ν : Fin 4,
      pullbackSym2_4 (modelShellFlowT4 s) A_aux_W x μ ν = A_aux_W x μ ν := by
    intro s x _ μ ν
    have hpb : pullbackSym2_4 (modelShellFlowT4 s) A_aux_W x = A_aux_W (modelShellFlowT4 s x) := by
      unfold pullbackSym2_4 modelShellFlowT4
      rw [jacobianMat4_add_const (s • basisVec4 0) x, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one]
    rw [hpb]
    rcases modelShell_flow_and_invariance_properties r_col a₀ with
      ⟨hspT, _, _, _, _, _, _, _, _, _, _, _, hrfT, _, _, _, _, _⟩
    dsimp only [A_aux_W, A_raw]
    simp only [Matrix.of_apply, hrfT s x, hspT s x]
  -- Radial ODE satisfaction for A_raw, then skew-symmetrization for A_aux_W
  have hAraw_ode : ∀ z ∈ U_col, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀_W z μ * covDerivSym2_4 g_W A_raw z μ ν τ = S_U ν τ z := by
    intro z hz ν τ
    have hz_U : z ∈ U := modelShellCollar4_mono hr_col_lt_r1.le hz
    rcases modelShellCollar4_radius_bounds hr_col_half hz with ⟨hR_lo, _, hnz, _⟩
    have hR_pos : 0 < shellRadius4 z := by linarith
    let r := modelShellRfn4 z
    let q := radProjS2 (spatialVec3 z)
    have hq : q ∈ unitSphere2 := radProjS2_mem_unitSphere2 hnz
    have hy0_W : initVec20 q ∈ W20 := hK20_W ⟨q, hq, rfl⟩
    have hr_col_mem : r ∈ Ioo (-r_col) r_col := abs_lt.mp hz
    have hr_ε : r ∈ Ioo (-ε_ode) ε_ode :=
      ⟨by linarith [hr_col_mem.1, hr_col_lt_ε], by linarith [hr_col_mem.2, hr_col_lt_ε]⟩
    have hsp_z : spatialVec3 z = (2 + r) • q := by
      have hnorm_pos : 0 < ‖spatialVec3 z‖ := hR_pos
      have h2r : 2 + r = ‖spatialVec3 z‖ := by dsimp only [r, modelShellRfn4, shellRadius4]; ring
      dsimp only [q, radProjS2]
      rw [h2r, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have hz_flow : z = modelShellFlowT4 (z 0) (modelShellPsi04 r q) := by
      unfold modelShellFlowT4 modelShellPsi04
      rw [radProjS2_eq_self hq, ← hsp_z]
      ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [mkShell4, spatialVec3, mkVec3, mkVec4, basisVec4]
    let γ_z : ℝ → Vec4 := fun s => z + (s - r) • mkShell4 0 q
    have hγ_at_r : γ_z r = z := by simp [γ_z]
    have hγ_eval : ∀ s ∈ Ioo (-r_col) r_col,
        A_raw (γ_z s) ν τ = (Φ20 s (initVec20 q)) (fin20Idx ν τ) := by
      intro s hs
      have h2s_pos : 0 < 2 + s := by linarith [hs.1, hr_col_half]
      have hsp_γ : spatialVec3 (γ_z s) = (2 + s) • q := by
        dsimp only [γ_z]
        rw [spatialVec3_add, spatialVec3_smul, spatialVec3_mkShell4, hsp_z, ← add_smul]
        congr 1; ring
      have hrf_γ : modelShellRfn4 (γ_z s) = s := by
        unfold modelShellRfn4 shellRadius4
        rw [hsp_γ, norm_smul, Real.norm_of_nonneg h2s_pos.le, show ‖q‖ = 1 from hq, mul_one]
        ring
      have hpr_γ : radProjS2 (spatialVec3 (γ_z s)) = q := by
        rw [hsp_γ, radProjS2_smul_pos h2s_pos, radProjS2_eq_self hq]
      dsimp only [A_raw]; simp only [Matrix.of_apply, hrf_γ, hpr_γ]
    have hΓ_pos : 0 < modelShellGamma4 a₀ z := by
      have hb := (modelShellGamma4_bounds ha₀ hnz).1
      have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
      linarith
    have hvec_L : mkShell4 0 q = modelShellGamma4 a₀ z • L₀_W z := by
      dsimp only [L₀_W, modelShellL04, q]
      rw [smul_smul, mul_inv_cancel₀ hΓ_pos.ne', one_smul]
    have hd_γ : HasDerivAt γ_z (modelShellGamma4 a₀ z • L₀_W z) r := by
      rw [← hvec_L]
      have h1 : HasDerivAt (fun s : ℝ => s - r) 1 r := by
        simpa using (hasDerivAt_id r).sub_const r
      simpa [γ_z] using (hasDerivAt_const r z).fun_add (h1.smul_const (mkShell4 0 q))
    let fA : Vec4 → ℝ := fun u => A_raw u ν τ
    have hd_A : DifferentiableAt ℝ fA z :=
      ((hAraw_sm ν τ).contDiffAt (hOpen_col.mem_nhds hz)).differentiableAt (by simp)
    have hd_A' : DifferentiableAt ℝ fA (γ_z r) := by rwa [hγ_at_r]
    have hlhs_deriv : HasDerivAt (fun s => fA (γ_z s))
        (modelShellGamma4 a₀ z * ∑ μ : Fin 4, L₀_W z μ * pderiv4 μ fA z) r := by
      have hc := hd_A'.hasFDerivAt.comp_hasDerivAt r hd_γ
      rw [hγ_at_r, map_smul, smul_eq_mul,
          ← (directional_sum_pderiv4_eq_deriv_mc (v := L₀_W z) hd_A).1] at hc
      exact hc
    have hrhs_deriv : HasDerivAt (fun s => (Φ20 s (initVec20 q)) (fin20Idx ν τ))
        ((F20 (Φ20 r (initVec20 q))) (fin20Idx ν τ)) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) (fin20Idx ν τ)).hasFDerivAt.comp_hasDerivAt r
        (hΦ20_ode r hr_ε _ hy0_W)
    have hev_γ : (fun s => fA (γ_z s)) =ᶠ[𝓝 r]
        fun s => (Φ20 s (initVec20 q)) (fin20Idx ν τ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr_col_mem] with s hs using hγ_eval s hs
    have hderiv_eq : modelShellGamma4 a₀ z *
        (∑ μ : Fin 4, L₀_W z μ * pderiv4 μ (fun u => A_raw u ν τ) z) =
        (F20 (Φ20 r (initVec20 q))) (fin20Idx ν τ) :=
      hlhs_deriv.unique (hrhs_deriv.congr_of_eventuallyEq hev_γ)
    rw [(hF20_coords (Φ20 r (initVec20 q))).2.2.2.2 ν τ] at hderiv_eq
    rcases hΦ20_low q hq r hr_ε with ⟨hYr0, hYrq⟩
    have hψ_eq : ψ20 (Φ20 r (initVec20 q)) = modelShellPsi04 r q := by
      dsimp only [ψ20]; rw [hYr0, hYrq]
    have hψ_U : modelShellPsi04 r q ∈ U :=
      (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 r
        ⟨by linarith [hr_col_mem.1, hr_col_lt_r1], by linarith [hr_col_mem.2, hr_col_lt_r1]⟩
        q (unitSphere2_subset_shellO_S2 hq)
    have hΓT := (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hΓ_eq : modelShellGamma4 a₀ (modelShellPsi04 r q) = modelShellGamma4 a₀ z := by
      conv_rhs => rw [hz_flow]; rw [hΓT (z 0) (modelShellPsi04 r q)]
    have hB_eq : ∀ a b : Fin 4, B_U a b (modelShellPsi04 r q) = B_U a b z := by
      intro a b
      rw [hz_flow]
      exact (hB_invT (z 0) _ hψ_U a b).symm
    have hS_eq : S_U ν τ (modelShellPsi04 r q) = S_U ν τ z := by
      rw [hz_flow]
      exact (hS_invT (z 0) _ hψ_U ν τ).symm
    have hY_A : ∀ a b : Fin 4, (Φ20 r (initVec20 q)) (fin20Idx a b) = A_raw z a b := by
      intro a b; dsimp only [A_raw, r, q]; simp only [Matrix.of_apply]
    rw [hψ_eq, hΓ_eq, hS_eq] at hderiv_eq
    simp_rw [hB_eq, hY_A] at hderiv_eq
    have hdir_eq : (∑ μ : Fin 4, L₀_W z μ * pderiv4 μ (fun u => A_raw u ν τ) z) =
        (∑ lam : Fin 4, B_U lam ν z * A_raw z lam τ) +
        (∑ lam : Fin 4, B_U lam τ z * A_raw z ν lam) + S_U ν τ z :=
      mul_left_cancel₀ hΓ_pos.ne' hderiv_eq
    have hexp_cov : (∑ μ : Fin 4, L₀_W z μ * covDerivSym2_4 g_W A_raw z μ ν τ) =
        (∑ μ : Fin 4, L₀_W z μ * pderiv4 μ (fun u => A_raw u ν τ) z) -
        (∑ lam : Fin 4, B_U lam ν z * A_raw z lam τ) -
        (∑ lam : Fin 4, B_U lam τ z * A_raw z ν lam) := by
      unfold covDerivSym2_4
      dsimp only [B_U]
      simp only [Fin.sum_univ_four]
      ring
    rw [hexp_cov, hdir_eq]; ring
  refine ⟨r_col, A_aux_W, hr_col_pos, hr_col_le, hAaux_sm, hAaux_skew, hAaux_H,
    hAaux_flowT, fun z hz ν τ => ?_⟩
  have hd_raw : ∀ a b : Fin 4, DifferentiableAt ℝ (fun u => A_raw u a b) z :=
    fun a b => ((hAraw_sm a b).contDiffAt (hOpen_col.mem_nhds hz)).differentiableAt (by simp)
  have hcov_lin : ∀ μ : Fin 4,
      covDerivSym2_4 g_W A_aux_W z μ ν τ =
        (1 / 2 : ℝ) * (covDerivSym2_4 g_W A_raw z μ ν τ - covDerivSym2_4 g_W A_raw z μ τ ν) := by
    intro μ
    have hp : pderiv4 μ (fun u => A_aux_W u ν τ) z =
        (1 / 2 : ℝ) * (pderiv4 μ (fun u => A_raw u ν τ) z -
          pderiv4 μ (fun u => A_raw u τ ν) z) := by
      change pderiv4 μ (fun u => (1 / 2 : ℝ) * (A_raw u ν τ - A_raw u τ ν)) z = _
      rw [pderiv4_mul (differentiableAt_const (1 / 2 : ℝ)) ((hd_raw ν τ).fun_sub (hd_raw τ ν)) μ,
          pderiv4_sub (hd_raw ν τ) (hd_raw τ ν) μ]
      have hc0 : pderiv4 μ (fun _ : Vec4 => (1 / 2 : ℝ)) z = 0 := by
        unfold pderiv4; rw [fderiv_const_apply, zero_apply]
      rw [hc0, zero_mul, zero_add]
    unfold covDerivSym2_4
    rw [hp]
    dsimp only [A_aux_W]
    simp only [Matrix.of_apply, Fin.sum_univ_four]
    ring
  calc (∑ μ : Fin 4, L₀_W z μ * covDerivSym2_4 g_W A_aux_W z μ ν τ)
      = (1 / 2 : ℝ) *
          ((∑ μ : Fin 4, L₀_W z μ * covDerivSym2_4 g_W A_raw z μ ν τ) -
           (∑ μ : Fin 4, L₀_W z μ * covDerivSym2_4 g_W A_raw z μ τ ν)) := by
          simp_rw [hcov_lin]; simp only [Fin.sum_univ_four]; ring
    _ = (1 / 2 : ℝ) * (S_U ν τ z - S_U τ ν z) := by
          rw [hAraw_ode z hz ν τ, hAraw_ode z hz τ ν]
    _ = S_U ν τ z := by rw [hS_skew ν τ z]; ring


/-! ### 5. Master Axisymmetric Model Shell Collar Construction (`exists_axisymmetric_modelShellCollar`) -/

/-- Monotonicity / radius-shrinking of `StationaryGaussianNullCollarWitness4` on `modelShellCollar4`:
restricting from `modelShellCollar4 r₀` to `modelShellCollar4 r_sub` (`0 < r_sub ≤ r₀ ≤ 1 / 2`)
and any ambient superset `Ω_W` (`modelShellCollar4 r_sub ⊆ Ω_W`) preserves the full witness. -/
lemma StationaryGaussianNullCollarWitness4_modelShell_mono
    {g_W A_aux_W : Sym2Field4} {Ω_₀ Ω_W : Set Vec4}
    {Ω_rot a₀ r₀ r_sub C_collar : ℝ}
    (hr_pos : 0 < r_sub) (hr_le : r_sub ≤ r₀) (hr₀_half : r₀ ≤ 1 / 2)
    (hsub_Ω : modelShellCollar4 r_sub ⊆ Ω_W)
    (hWit : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      Ω_₀ (modelShellHorizon4 r₀) (modelShellCollar4 r₀)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r₀ C_collar) :
    StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      Ω_W (modelShellHorizon4 r_sub) (modelShellCollar4 r_sub)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r_sub C_collar := by
  rcases hWit.witness with
    ⟨_, _, _, hΩ_ne, ha₀, _, hCcol, _,
     hZ_sm, hL₀_sm, hra_sm, hrf_sm, hΓ_sm,
     _, _, _, hrf_reg, hrf_null,
     hΓ_bds, hrf_def, hra_ΦT, hra_ΦZ, hΓ_ΦT, hΓ_ΦZ, hT_Γ, hZ_Γ, hL₀_Γ, hboost_norm,
     hΦZ_sm, _, _, hΦZ_zero, hΦZ_add, hΦZ_per, _, hΦZ_gen, hTZ, hFlows,
     hL₀_calU, hKL₀_H, hL₀_null, hL₀_geod, hL₀_Z, hL₀_T, hL₀_gauge,
     hK_ne, hK_null, hK_norm, hK_geod, hjets,
     hOpen_S2, hS2_S2, hrot_S2, _, _, _, _, _, _, _,
     hKL₀, hL₀_orth, hΓ_nhek, hNHEK, hMerid_deriv,
     hA_sm, hA_skew, hA_H, hA_ΦT, hA_ode⟩
  have hU_sub : modelShellCollar4 r_sub ⊆ modelShellCollar4 r₀ := modelShellCollar4_mono hr_le
  have hH_sub : modelShellHorizon4 r_sub ⊆ modelShellHorizon4 r₀ := fun x hx => ⟨hU_sub hx.1, hx.2⟩
  have hI_sub : Ioo (-r_sub) r_sub ⊆ Ioo (-r₀) r₀ :=
    fun r hr => ⟨by linarith [hr.1, hr_le], by linarith [hr.2, hr_le]⟩
  have hr_half : r_sub ≤ 1 / 2 := le_trans hr_le hr₀_half
  have hflow := modelShell_flow_and_invariance_properties r_sub a₀
  have hgen := modelShell_flow_generators_and_effectiveness hr_pos
  have hpsi := modelShellPsi04_properties hr_pos hr_half ha₀
  have hH_ra : modelShellHorizon4 r_sub =
      {x ∈ modelShellCollar4 r_sub | modelShellRaff4 a₀ x = 0} := by
    ext x
    change (x ∈ modelShellCollar4 r_sub ∧ modelShellRfn4 x = 0) ↔
      (x ∈ modelShellCollar4 r_sub ∧ modelShellRfn4 x * modelShellGamma4 a₀ x = 0)
    constructor
    · rintro ⟨hx, h0⟩; exact ⟨hx, by rw [h0, zero_mul]⟩
    · rintro ⟨hx, h0⟩
      have hΓ_pos : 0 < modelShellGamma4 a₀ x := by
        have hb := (hΓ_bds x (hU_sub hx)).1
        have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
        linarith
      exact ⟨hx, (mul_eq_zero.mp h0).resolve_right hΓ_pos.ne'⟩
  exact ⟨
    isOpen_modelShellCollar4 r_sub,
    hsub_Ω,
    fun _ hx => hx.1,
    hΩ_ne,
    ha₀,
    hr_pos,
    hCcol,
    hflow.2.2.2.1,
    hZ_sm.mono hU_sub,
    hL₀_sm.mono hU_sub,
    hra_sm.mono hU_sub,
    hrf_sm.mono hU_sub,
    hΓ_sm.mono hU_sub,
    rfl,
    hH_ra,
    fun _ hx => hx,
    fun x hx => hrf_reg x (hH_sub hx),
    fun x hx => hrf_null x (hH_sub hx),
    fun x hx => hΓ_bds x (hU_sub hx),
    fun x hx => hrf_def x (hU_sub hx),
    fun s x hx => hra_ΦT s x (hU_sub hx),
    fun θ x hx => hra_ΦZ θ x (hU_sub hx),
    fun s x hx => hΓ_ΦT s x (hU_sub hx),
    fun θ x hx => hΓ_ΦZ θ x (hU_sub hx),
    fun x hx => hT_Γ x (hU_sub hx),
    fun x hx => hZ_Γ x (hU_sub hx),
    fun x hx => hL₀_Γ x (hU_sub hx),
    fun x hx => hboost_norm x (hU_sub hx),
    hΦZ_sm.mono (Set.prod_mono Subset.rfl hU_sub),
    hflow.2.2.2.2.1,
    hflow.2.2.2.2.2.1,
    fun x hx => hΦZ_zero x (hU_sub hx),
    fun θ₁ θ₂ x hx => hΦZ_add θ₁ θ₂ x (hU_sub hx),
    fun x hx => hΦZ_per x (hU_sub hx),
    hgen.2.2,
    fun x hx => hΦZ_gen x (hU_sub hx),
    fun x hx => hTZ x (hU_sub hx),
    fun s θ x hx => hFlows s θ x (hU_sub hx),
    fun x hx => hL₀_calU x (hU_sub hx),
    fun x hx => hKL₀_H x (hH_sub hx),
    fun x hx => hL₀_null x (hU_sub hx),
    fun x hx => hL₀_geod x (hU_sub hx),
    fun x hx => hL₀_Z x (hU_sub hx),
    fun x hx => hL₀_T x (hU_sub hx),
    fun x hx => hL₀_gauge x (hU_sub hx),
    fun x hx => hK_ne x (hH_sub hx),
    fun x hx => hK_null x (hH_sub hx),
    fun x hx => hK_norm x (hH_sub hx),
    fun x hx => hK_geod x (hH_sub hx),
    fun m x hx => hjets m x (hH_sub hx),
    hOpen_S2,
    hS2_S2,
    hrot_S2,
    contDiffOn_modelShellPsi04 r_sub,
    hpsi.1,
    hpsi.2.1,
    hpsi.2.2.1,
    hpsi.2.2.2.1,
    hpsi.2.2.2.2.1,
    hpsi.2.2.2.2.2.1,
    fun r hr q hq => hKL₀ r (hI_sub hr) q hq,
    fun r hr q hq u hqu => hL₀_orth r (hI_sub hr) q hq u hqu,
    hΓ_nhek,
    hNHEK,
    hMerid_deriv,
    fun μ ν => (hA_sm μ ν).mono hU_sub,
    fun z hz => hA_skew z (hU_sub hz),
    fun x hx => hA_H x (hH_sub hx),
    fun s x hx => hA_ΦT s x (hU_sub hx),
    fun z hz => hA_ode z (hU_sub hz)⟩

/-- Exact horizon radial derivative `d/dr|_{r=0} g_W(Ψ₀ r q)(K_W, Z_W) =
σ_sign * 4 a₀² (1 - q₂²) / (1 + q₂²)` across the entire `2`-sphere `unitSphere2` (including both
poles `q₂ = ±1`). -/
private lemma modelShell_KZ_radial_deriv_at_horizon
    {g : Sym2Field4} {Ω : Set Vec4} {Ξ_shell Ξ_aff : Vec4 → Vec4}
    {h_φ : ℝ → ℝ} {r_aff0 a₀ Ω_rot σ_sign r₁ : ℝ}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (ha₀ : 0 < a₀) (hr₁_pos : 0 < r₁) (hr₁_half : r₁ ≤ 1 / 2)
    (hr₁_fn : r₁ ≤ r_aff0 / (3 * a₀ ^ 2))
    (hhφ_nhek : ∀ y ∈ Ioo (-1 : ℝ) 1, h_φ y = σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2))
    (hΞs_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell (modelShellCollar4 r₁))
    (hΞs_det : ∀ z ∈ modelShellCollar4 r₁, (jacobianMat4 Ξ_shell z).det ≠ 0)
    (hΞa_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_aff (affineGncBox4 r_aff0))
    (hΞa_maps : MapsTo Ξ_aff (affineGncBox4 r_aff0) Ω)
    (hfact : ∀ w ∈ modelNonpoleBox4 r₁,
      Ξ_shell (modelNonpoleChart4 w) = Ξ_aff (modelToAffineChart4 a₀ Ω_rot w))
    (hG_sm : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pullbackSym2_4 Ξ_aff g z α β) (affineGncBox4 r_aff0))
    (hG_symm : ∀ z ∈ affineGncBox4 r_aff0, (pullbackSym2_4 Ξ_aff g z).IsSymm)
    (hG_gauge : ∀ z ∈ affineGncBox4 r_aff0,
      let G_aff := pullbackSym2_4 Ξ_aff g
      G_aff z 1 0 = 1 ∧ G_aff z 0 1 = 1 ∧ G_aff z 1 1 = 0 ∧
      G_aff z 1 2 = 0 ∧ G_aff z 2 1 = 0 ∧ G_aff z 1 3 = 0 ∧ G_aff z 3 1 = 0)
    (hhdG03 : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      pderiv4 1 (fun w => pullbackSym2_4 Ξ_aff g w 0 3) z = h_φ (z 2)) :
    ∀ q ∈ unitSphere2,
      HasDerivAt (fun r => bilinForm4 (pullbackSym2_4 Ξ_shell g (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q)))
        (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0 := by
  obtain ⟨g_W, hg_W_def⟩ : ∃ g_W, pullbackSym2_4 Ξ_shell g = g_W := ⟨_, rfl⟩
  obtain ⟨G_aff, hG_def⟩ : ∃ G_aff, pullbackSym2_4 Ξ_aff g = G_aff := ⟨_, rfl⟩
  rw [hg_W_def]
  have hG_sm' : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G_aff z α β)
      (affineGncBox4 r_aff0) := by rwa [← hG_def]
  have hhdG03' : ∀ z ∈ affineGncBox4 r_aff0, z 1 = 0 →
      pderiv4 1 (fun w => G_aff w 0 3) z = h_φ (z 2) := by rwa [← hG_def]
  have hfac := modelNonpole_pullback_factorization_and_reg hVac ha₀ hr₁_pos hr₁_half hr₁_fn
    hΞs_sm hΞs_det hΞa_sm hΞa_maps hfact hG_symm hG_gauge
  rw [hg_W_def, hG_def] at hfac
  have hr₁_aff : 2 * a₀ ^ 2 * r₁ ≤ r_aff0 := by
    have h3 : (0 : ℝ) < 3 * a₀ ^ 2 := by positivity
    have h1 := (le_div_iff₀ h3).mp hr₁_fn
    nlinarith only [h1, hr₁_pos, sq_pos_of_pos ha₀]
  have hOpenBox := isOpen_affineGncBox4 r_aff0
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hnp := modelNonpoleChart4_properties hr₁_pos hr₁_half
  have hcols := modelNonpoleChart4_surj_and_columns hr₁_pos hr₁_half ha₀
  have hτ := modelToAffineChart4_properties (Ω_rot := Ω_rot) ha₀ hr₁_aff
  intro q hq
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by have hq1 : ‖q‖ = 1 := hq; rw [hq1]; norm_num
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  by_cases hpole : (q 2) ^ 2 = 1
  · have hq0 : q 0 = 0 := by nlinarith only [hq_sum, hpole, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hq1 : q 1 = 0 := by nlinarith only [hq_sum, hpole, sq_nonneg (q 0), sq_nonneg (q 1)]
    have hZ0 : ∀ r : ℝ, modelShellZ4 (modelShellPsi04 r q) = 0 := by
      intro r
      unfold modelShellPsi04
      rw [radProjS2_eq_self hq]
      ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
        simp [modelShellZ4, mkShell4, mkVec4, hq0, hq1]
    have hfn0 : (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q))) = fun _ : ℝ => (0 : ℝ) := by
      ext r; rw [hZ0 r]; simp [bilinForm4]
    have hval0 : σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2)) = 0 := by
      rw [hpole]; ring
    rw [hfn0, hval0]
    exact hasDerivAt_const 0 0
  · have hy2_lt : (q 2) ^ 2 < 1 := lt_of_le_of_ne
      (by nlinarith only [hq_sum, sq_nonneg (q 0), sq_nonneg (q 1)]) hpole
    have hy : q 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith only [hy2_lt], by nlinarith only [hy2_lt]⟩
    have hq_sh := unitSphere2_subset_shellO_S2 hq
    let z₀_sh := modelShellPsi04 0 q
    have hz₀_U : z₀_sh ∈ modelShellCollar4 r₁ :=
      (modelShellPsi04_properties hr₁_pos hr₁_half ha₀).1 0 h0_Ioo q hq_sh
    have hpr_z₀ : radProjS2 (spatialVec3 z₀_sh) = q := by
      unfold z₀_sh modelShellPsi04
      rw [spatialVec3_mkShell4, add_zero, radProjS2_smul_pos (by norm_num : (0 : ℝ) < 2),
          radProjS2_eq_self hq, radProjS2_eq_self hq]
    have hy_z₀ : (radProjS2 (spatialVec3 z₀_sh)) 2 ∈ Ioo (-1 : ℝ) 1 := by rwa [hpr_z₀]
    rcases hcols.1 z₀_sh hz₀_U hy_z₀ with ⟨w₀, hw₀, hw₀_eq⟩
    let φ := w₀ 3
    have hsph_eq : sphereChart2 (q 2) φ = q := by
      have h1 := (hnp.2.2 w₀ hw₀).2.1
      rw [hw₀_eq, hpr_z₀] at h1
      have hw₀2 : w₀ 2 = q 2 := by
        have h2 := congr_arg (fun v : Vec3 => v 2) h1
        simpa [sphereChart2] using h2.symm
      dsimp only [φ]; rw [← hw₀2]; exact h1.symm
    let y := q 2
    let Γ := a₀ ^ 2 * (1 + y ^ 2)
    let γ_aff : ℝ → Vec4 := fun r => mkVec4 0 (Γ * r) y φ
    have hγ_maps : MapsTo γ_aff (Ioo (-r₁) r₁) (affineGncBox4 r_aff0) := by
      intro r hr
      have hw_B : mkVec4 0 r y φ ∈ modelNonpoleBox4 r₁ := ⟨hr, hy⟩
      have hτ_eq : modelToAffineChart4 a₀ Ω_rot (mkVec4 0 r y φ) = γ_aff r := by
        ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
          simp [modelToAffineChart4, γ_aff, Γ]
      rw [← hτ_eq]; exact hτ.2.1 hw_B
    have hev : (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
        (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
        (modelShellZ4 (modelShellPsi04 r q))) =ᶠ[𝓝 (0 : ℝ)]
        (fun r => G_aff (γ_aff r) 0 3) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with r hr
      let w : Vec4 := mkVec4 0 r y φ
      have hw_B : w ∈ modelNonpoleBox4 r₁ := ⟨hr, hy⟩
      have hχ_eq : modelNonpoleChart4 w = modelShellPsi04 r q := by
        unfold modelNonpoleChart4 modelShellPsi04
        dsimp only [w, y]
        rw [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hsph_eq, radProjS2_eq_self hq]
      have hτ_eq : modelToAffineChart4 a₀ Ω_rot w = γ_aff r := by
        ext μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
          simp [modelToAffineChart4, w, γ_aff, Γ]
      rcases hcols.2 w hw_B with ⟨hJ0, _, hJ3⟩
      have hpb_eq := (hfac w hw_B).1
      have hJτ := (hτ.2.2 w).1
      rw [← hχ_eq]
      have hK_col : ∀ μ : Fin 4,
          collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelNonpoleChart4 w) μ =
            jacobianMat4 modelNonpoleChart4 w μ 0 -
              Ω_rot * jacobianMat4 modelNonpoleChart4 w μ 3 := by
        intro μ
        rw [hJ0 μ, hJ3 μ]
        rfl
      have hlhs : bilinForm4 (g_W (modelNonpoleChart4 w))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelNonpoleChart4 w))
          (modelShellZ4 (modelNonpoleChart4 w)) =
          pullbackSym2_4 modelNonpoleChart4 g_W w 0 3 -
            Ω_rot * pullbackSym2_4 modelNonpoleChart4 g_W w 3 3 := by
        unfold bilinForm4 pullbackSym2_4
        simp_rw [hK_col, ← hJ3]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      rw [hlhs, hpb_eq]
      unfold pullbackSym2_4
      rw [hJτ, hτ_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        modelToAffineJacMat4, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
      ring
    have hlin : HasDerivAt γ_aff (Γ • basisVec4 1) 0 := by
      have heq : γ_aff = fun s : ℝ => mkVec4 0 0 y φ + (Γ * s) • basisVec4 1 := by
        ext s μ; revert μ; refine forall_fin4_mc ?_ ?_ ?_ ?_ <;>
          simp [γ_aff, mkVec4, basisVec4]
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => Γ * s) Γ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul Γ
      simpa using (hasDerivAt_const (0 : ℝ) (mkVec4 0 0 y φ)).fun_add
        (h1.smul_const (basisVec4 1))
    have hd_G : DifferentiableAt ℝ (fun z => G_aff z 0 3) (γ_aff 0) :=
      ((hG_sm' 0 3).contDiffAt (hOpenBox.mem_nhds (hγ_maps h0_Ioo))).differentiableAt (by simp)
    have hc := hd_G.hasFDerivAt.comp_hasDerivAt 0 hlin
    rw [map_smul, smul_eq_mul] at hc
    change HasDerivAt (fun r => G_aff (γ_aff r) 0 3)
      (Γ * pderiv4 1 (fun w => G_aff w 0 3) (γ_aff 0)) 0 at hc
    have hz0_1 : (γ_aff 0) 1 = 0 := by simp [γ_aff]
    have hz0_2 : (γ_aff 0) 2 = y := by simp [γ_aff]
    rw [hhdG03' (γ_aff 0) (hγ_maps h0_Ioo) hz0_1, hz0_2, hhφ_nhek y hy] at hc
    have h1y_pos : 0 < 1 + y ^ 2 := by positivity
    have hv : Γ * (σ_sign * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) =
        σ_sign * (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) := by
      dsimp only [Γ]; field_simp [h1y_pos.ne']
    rw [hv] at hc
    exact hc.congr_of_eventuallyEq hev

/-- **Master Axisymmetric Model Shell Collar Construction (`0 sorry`)**:
For any smooth (`C^∞`) pure-vacuum rotating mean-degenerate Killing horizon
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι`, constructs a nonsingular local-diffeomorphism
model shell collar `Ξ_shell : modelShellCollar4 r₂ → Ω` (`0 < r₂ ≤ 1 / 2`) on which the pullback
metric `g_W := pullbackSym2_4 Ξ_shell g` is **genuinely `(modelShellT4, modelShellZ4)`-bi-invariant**
(`IsKillingField4 modelShellT4 g_W (modelShellCollar4 r₂)` and
`IsKillingField4 modelShellZ4 g_W (modelShellCollar4 r₂)`), satisfies uniform radial comparison
`c_f |r_fn| ≤ |f_H ∘ Ξ_shell| ≤ C_f |r_fn|`, maps `modelShellHorizon4 r₂` bijectively onto `H`,
carries the calibrated horizon twist radial derivative `d/dr|_{r=0} g_W(Ψ₀ r q)(K_W, Z_W) =
σ_sign * 4 a₀² (1 - q₂²) / (1 + q₂²)`, and carries a complete
`StationaryGaussianNullCollarWitness4`. -/
theorem exists_axisymmetric_modelShellCollar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ (Ξ_shell : Vec4 → Vec4) (A_aux_W : Sym2Field4)
      (Ω_rot a₀ r₂ C_collar c_f C_f σ_sign : ℝ),
      let U₂ := modelShellCollar4 r₂
      let H₂ := modelShellHorizon4 r₂
      let g_W := pullbackSym2_4 Ξ_shell g
      0 < r₂ ∧ r₂ ≤ 1 / 2 ∧
      0 < a₀ ∧ Ω_rot ≠ 0 ∧ 0 < C_collar ∧ 0 < c_f ∧ c_f ≤ C_f ∧
      (σ_sign = 1 ∨ σ_sign = -1) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_shell U₂ ∧
      MapsTo Ξ_shell U₂ Ω ∧
      (∀ z ∈ U₂, (jacobianMat4 Ξ_shell z).det ≠ 0) ∧
      (∀ s : ℝ, ∀ z ∈ U₂, Ξ_shell (modelShellFlowT4 s z) = ΦT s (Ξ_shell z)) ∧
      (∀ z ∈ U₂, fderiv ℝ Ξ_shell z (modelShellT4 z) = T (Ξ_shell z)) ∧
      (∀ z ∈ U₂,
        c_f * |modelShellRfn4 z| ≤ |f_H (Ξ_shell z)| ∧
        |f_H (Ξ_shell z)| ≤ C_f * |modelShellRfn4 z|) ∧
      {z ∈ U₂ | Ξ_shell z ∈ H} = H₂ ∧
      BijOn Ξ_shell H₂ H ∧
      SatisfiesEinsteinVacuum4 g_W U₂ ∧
      IsKillingField4 modelShellT4 g_W U₂ ∧
      IsKillingField4 modelShellZ4 g_W U₂ ∧
      (∀ s : ℝ, ∀ z ∈ U₂, g_W (modelShellFlowT4 s z) = g_W z) ∧
      (∀ θ : ℝ, ∀ z ∈ U₂, pullbackSym2_4 (modelShellFlowZ4 θ) g_W z = g_W z) ∧
      (∀ q ∈ unitSphere2,
        HasDerivAt (fun r => bilinForm4 (g_W (modelShellPsi04 r q))
          (collarHorizonGen4 modelShellT4 modelShellZ4 Ω_rot (modelShellPsi04 r q))
          (modelShellZ4 (modelShellPsi04 r q)))
          (σ_sign * (4 * a₀ ^ 2 * (1 - (q 2) ^ 2) / (1 + (q 2) ^ 2))) 0) ∧
      StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
        U₂ H₂ U₂ modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
        (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
        modelShellPsi04 shellO_S2 Ω_rot a₀ r₂ C_collar := by
  rcases exists_calibrated_affine_gnc_horizon_data hData with
    ⟨ι_HI, Φ_tilde, Z_rad, Ω_rot, p_minus, p_plus, _e₁, _e₂,
     m, _m', J_perp, R_jac, L_mer, E_minus, E_plus,
     r_aff0, Ψ_aff, V_aff, R_0_sq, a₀, σ_sign, y_of_s, s_of_y, P, h_y, h_φ,
     hData_HI, _hzero_HI, hΩ_ne, _hL_pos, _hp_minus, _hp_plus, hp_plus_ne_minus,
     hΦ_sm, _hZ_sm, _hΦ_norm, _hΦ_maps_sh, hΦ_S2, _hΦ_zero, hΦ_add, _hΦ_2pi, hΦ_add_2pi,
     _hΦ_deriv, _hZ_push, _hZ_S2, _hΦ_tan, hΦ_iso,
     hZ_minus, _hZ_plus, hΦ_poles,
     hm_sm, _hm'_sm, _hJ_sm, _hR_sm,
     hm_0, _hm'_0, _hJ_0, hm_L,
     hm_frame, _hZ_along_m, hZ_along_rot,
     _hR_0, _hR_L, _hR_d0, _hR_dL, hR_pos_Ioo,
     _hodd_minus, _hodd_plus,
     hEm_sm, hEp_sm, _hEm_00, _hEp_00, _hE_S2, hE_polar, hsurj_S2,
     hr0_pos, hΨ_sm, _hV_sm, hΨ_Ω, _hrad_inv, h0_val, hode_both, _hnull_all,
     _hR0_pos, ha₀_pos, hR0_a0, hσ_sign,
     _hy_sm, hy_0, hy_L, _hy_deriv, hy_strict,
     hs_cont, hs_sm, hs_neg1, hs_pos1, _hs_maps_Icc, hs_maps_Ioo,
     hs_left_inv, _hs_right_inv, hs_deriv,
     hP_eq, hP_nhek, hhy_nhek, hhφ_nhek,
     hΞa_sm, hΞa_maps, hG_sm, hG_symm, _hG_helix, _hG_per, hG_gauge, hG_hor, hjets_aff⟩
  let Ξ_aff := corotAffineMap4 ΦT Ψ_aff Φ_tilde m s_of_y Ω_rot
  let σ_S2 := nhekSphereMap3 Φ_tilde m s_of_y p_minus p_plus
  let Ψ₀ := nhekBoostedGeodesicMap4 Ψ_aff σ_S2 a₀
  let Ξ_shell := modelShellMap4 ΦT Ψ₀
  have hm_S2 : ∀ s : ℝ, m s ∈ unitSphere2 := fun s => (hm_frame s).1
  have hJ_unit : ∀ s : ℝ, bilin3 (cylMetricMat3 g ι_HI (m s)) (J_perp s) (J_perp s) = 1 :=
    fun s => (hm_frame s).2.2.2.2.1
  have hσ_alg := nhekSphereMap3_algebraic_properties hΦ_S2 hΦ_add hΦ_add_2pi hΦ_poles
    hm_S2 hm_0 hm_L hs_neg1 hs_pos1 hy_0 hy_L hy_strict hs_left_inv hsurj_S2
  have hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) σ_S2 shellO_S2 :=
    contDiffOn_nhekSphereMap3 ha₀_pos hR0_a0 hΦ_sm hΦ_add_2pi hΦ_poles hm_sm hm_S2
      hm_0 hm_L hR_pos_Ioo hs_cont hs_sm hs_neg1 hs_pos1 hs_maps_Ioo hs_deriv hP_eq hP_nhek
      hEm_sm hEp_sm hE_polar
  have hΨ₀_props := nhekBoostedGeodesicMap4_properties (Ω_rot := Ω_rot)
    ha₀_pos hr0_pos hR0_a0 hData_HI.vacuum.smooth
    (fun x hx => (hData_HI.vacuum.lorentzian x hx).isSymm)
    hData_HI.smooth_T hData_HI.flow_zero hData_HI.flow_generator hData_HI.vacuum.isOpen_domain
    hΨ_sm hΨ_Ω hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1 hσ_sm hσ_alg.1
    hP_nhek hhy_nhek hΞa_sm hG_sm
    (fun z hz => (hG_gauge z hz).2.1)
    (fun z hz hz1 => ⟨(hG_hor z hz hz1).2.2.2.2.2.2.1, (hG_hor z hz hz1).2.2.2.2.2.2.2.1,
      (hG_hor z hz hz1).2.2.2.2.2.2.2.2.2.1,
      (hG_hor z hz hz1).2.2.2.2.2.2.2.2.2.2.2.1⟩)
  have hΨ₀_zero_eq : ∀ x ∈ shellO_S2, Ψ₀ 0 x = ι_HI (σ_S2 x) := by
    intro x hx
    dsimp only [Ψ₀, nhekBoostedGeodesicMap4]
    rw [mul_zero, (h0_val (σ_S2 x) (hσ_alg.1 x hx)).1]
  have hsec_ισ : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (g (ι_HI (σ_S2 q)))
        (fderiv ℝ (ι_HI ∘ σ_S2) q u) (fderiv ℝ (ι_HI ∘ σ_S2) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0) := by
    intro q hq u w hqu hqw
    have hev : (Ψ₀ 0) =ᶠ[𝓝 q] (ι_HI ∘ σ_S2) := by
      filter_upwards [isOpen_shellO_S2.mem_nhds (unitSphere2_subset_shellO_S2 hq)] with x hx
      exact hΨ₀_zero_eq x hx
    rw [← hev.fderiv_eq, ← hΨ₀_zero_eq q (unitSphere2_subset_shellO_S2 hq)]
    exact hΨ₀_props.2.2.2.1 q hq u w hqu hqw
  have hσ_bij : BijOn σ_S2 unitSphere2 unitSphere2 :=
    bijOn_nhekSphereMap3_unitSphere2 ha₀_pos hData_HI.smooth_section hp_plus_ne_minus.symm
      hΦ_add_2pi hΦ_poles hΦ_iso hZ_minus hm_S2 hm_0 hm_L hJ_unit hZ_along_rot hR_pos_Ioo
      hs_neg1 hs_pos1 hs_maps_Ioo hσ_sm hσ_alg.1 hσ_alg.2.2.2 hsec_ισ
  rcases exists_nonsingular_modelShellCollar (Ω_rot := Ω_rot) hData_HI ha₀_pos hr0_pos
      hΨ_sm hΨ_Ω h0_val (fun r hr x hx => (hode_both r hr x hx).1)
      hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1 hσ_sm hσ_alg.1 hσ_bij
      hΨ₀_props.2.2.2.1 with
    ⟨r₁, c_f, C_f, hr₁_pos, hr₁_half, hr₁_fn, hcf_pos, hcf_le_Cf,
     hΞ1_sm, hΞ1_maps, hΞ1_det, _hfH_psi, hfH_shell, hpre_H1, hbij_H1, hVacW1⟩
  have hmap1 := modelShellMap4_properties (Ω_rot := Ω_rot) ha₀_pos hr0_pos hr₁_pos hr₁_half hr₁_fn
    hData_HI.smooth_flow_T hData_HI.flow_mapsTo hData_HI.flow_zero hData_HI.flow_add
    hΨ_sm hΨ_Ω hΦ_add_2pi hΦ_poles hm_S2 hm_0 hm_L hs_neg1 hs_pos1 hσ_sm hσ_alg.1
  have hstat1 := modelShell_stationary_killing hData_HI.vacuum hData_HI.killing_T
    hData_HI.smooth_flow_T hData_HI.flow_mapsTo hData_HI.flow_zero hData_HI.flow_add
    hData_HI.flow_generator hΞ1_sm hΞ1_maps hmap1.2.2.1
  have hLK1 := modelShell_L0_and_K_properties hData_HI.vacuum hVacW1 ha₀_pos hr₁_pos hr₁_half
    hr₁_fn hΞ1_sm hΞ1_det hΞa_sm hΞa_maps hmap1.2.2.2.2 hG_sm hG_symm hG_gauge
    (fun z hz hz1 => ⟨(hG_hor z hz hz1).1, (hG_hor z hz hz1).2.1, (hG_hor z hz hz1).2.2.1,
      (hG_hor z hz hz1).2.2.2.1, (hG_hor z hz hz1).2.2.2.2.1, (hG_hor z hz hz1).2.2.2.2.2.1⟩)
  have hnhek1 := modelShell_nhek_section_and_meridian_transfer (Ω_rot := Ω_rot)
    ha₀_pos hr₁_pos hr₁_half hΞ1_sm hstat1.2.2 hmap1.2.2.2.1
    hΨ₀_props.2.2.2.1 hΨ₀_props.2.2.2.2
  have hjets1 := modelShell_lieDerivZ_radial_and_jets hData_HI.vacuum hVacW1 ha₀_pos hr₁_pos
    hr₁_half hr₁_fn hΞ1_sm hΞ1_det hΞa_sm hΞa_maps hmap1.2.2.2.2 hG_sm hG_symm hG_gauge
    (fun z hz hz1 => ⟨(hG_hor z hz hz1).1, (hG_hor z hz hz1).2.2.1,
      (hG_hor z hz hz1).2.2.2.1, (hG_hor z hz hz1).2.2.2.2.1, (hG_hor z hz hz1).2.2.2.2.2.1⟩)
    hjets_aff
  rcases modelShell_boosted_radial_norm_cubic_bound hData_HI.vacuum hVacW1 hData_HI.killing_T
      hData_HI.smooth_flow_T hData_HI.flow_mapsTo hData_HI.flow_zero hData_HI.flow_add
      hData_HI.flow_generator ha₀_pos hR0_a0 hσ_sign hr₁_pos hr₁_half hr₁_fn
      hP_nhek hhy_nhek hhφ_nhek hΞ1_sm hΞ1_maps hΞ1_det hmap1.2.2.1 hΞa_sm hΞa_maps
      hmap1.2.2.2.2 hG_sm hG_symm hG_gauge
      (fun z hz hz1 => by
        have hh := hG_hor z hz hz1
        exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
          hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.1,
          hh.2.2.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩) with
    ⟨C_collar, hCcol_pos, hcubic_half, hnull_half⟩
  rcases exists_modelShell_aux_tensor hVacW1 ha₀_pos hr₁_pos hr₁_half hstat1.1 with
    ⟨r_col, A_aux_W, hr_col_pos, hr_col_le_half_r1, hA_sm, hA_skew, hA_H, hA_flowT, hA_ode⟩
  have hr_col_le_r1 : r_col ≤ r₁ := le_trans hr_col_le_half_r1 (half_le_self hr₁_pos.le)
  have hr_col_half : r_col ≤ 1 / 2 := le_trans hr_col_le_r1 hr₁_half
  -- Assemble StationaryGaussianNullCollarWitness4 on U_col = modelShellCollar4 r_col ⊆ modelShellCollar4 r₁
  let g_W := pullbackSym2_4 Ξ_shell g
  have hUcol_sub1 : modelShellCollar4 r_col ⊆ modelShellCollar4 r₁ :=
    modelShellCollar4_mono hr_col_le_r1
  have hUcol_sub_hr1 : modelShellCollar4 r_col ⊆ modelShellCollar4 (r₁ / 2) :=
    modelShellCollar4_mono hr_col_le_half_r1
  have hHcol_sub1 : modelShellHorizon4 r_col ⊆ modelShellHorizon4 r₁ :=
    fun x hx => ⟨hUcol_sub1 hx.1, hx.2⟩
  have hHcol_sub_hr1 : modelShellHorizon4 r_col ⊆ modelShellHorizon4 (r₁ / 2) :=
    fun x hx => ⟨hUcol_sub_hr1 hx.1, hx.2⟩
  have hIcol_sub1 : Ioo (-r_col) r_col ⊆ Ioo (-r₁) r₁ :=
    fun r hr => ⟨by linarith [hr.1, hr_col_le_r1], by linarith [hr.2, hr_col_le_r1]⟩
  rcases contDiffOn_modelShell_fields hr_col_half ha₀_pos with
    ⟨hrf_col_sm, hΓ_col_sm, hra_col_sm, hL₀_col_sm⟩
  have hflow_col := modelShell_flow_and_invariance_properties r_col a₀
  have hgen_col := modelShell_flow_generators_and_effectiveness hr_col_pos
  have hrad_col := modelShell_radial_and_bracket_identities hr_col_half ha₀_pos
  have hpsi_col := modelShellPsi04_properties hr_col_pos hr_col_half ha₀_pos
  have hΓ_bds_col : ∀ z ∈ modelShellCollar4 r_col,
      a₀ ^ 2 ≤ modelShellGamma4 a₀ z ∧ modelShellGamma4 a₀ z ≤ 2 * a₀ ^ 2 :=
    fun z hz => modelShellGamma4_bounds ha₀_pos
      (modelShellCollar4_radius_bounds hr_col_half hz).2.2.1
  have hHcol_ra : modelShellHorizon4 r_col =
      {x ∈ modelShellCollar4 r_col | modelShellRaff4 a₀ x = 0} := by
    ext x
    change (x ∈ modelShellCollar4 r_col ∧ modelShellRfn4 x = 0) ↔
      (x ∈ modelShellCollar4 r_col ∧ modelShellRfn4 x * modelShellGamma4 a₀ x = 0)
    constructor
    · rintro ⟨hx, h0⟩; exact ⟨hx, by rw [h0, zero_mul]⟩
    · rintro ⟨hx, h0⟩
      have hΓ_pos : 0 < modelShellGamma4 a₀ x := by
        have hb := (hΓ_bds_col x hx).1
        have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀_pos
        linarith
      exact ⟨hx, (mul_eq_zero.mp h0).resolve_right hΓ_pos.ne'⟩
  have hrf_div_col : ∀ x ∈ modelShellCollar4 r_col,
      modelShellRfn4 x = modelShellRaff4 a₀ x / modelShellGamma4 a₀ x := by
    intro x hx
    have hΓ_pos : 0 < modelShellGamma4 a₀ x := by
      have hb := (hΓ_bds_col x hx).1
      have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀_pos
      linarith
    unfold modelShellRaff4
    exact (mul_div_cancel_right₀ (modelShellRfn4 x) hΓ_pos.ne').symm
  have hrot_sh : ∀ θ : ℝ, MapsTo (rotZ3 θ) shellO_S2 shellO_S2 := by
    intro θ x hx
    exact ⟨by rw [norm_rotZ3]; exact hx.1, by rw [norm_rotZ3]; exact hx.2⟩
  have hWit_col : StationaryGaussianNullCollarWitness4 g_W modelShellT4 modelShellFlowT4
      (modelShellCollar4 r₁) (modelShellHorizon4 r_col) (modelShellCollar4 r_col)
      modelShellZ4 (modelShellL04 a₀) modelShellFlowZ4
      (modelShellRaff4 a₀) modelShellRfn4 (modelShellGamma4 a₀) A_aux_W
      modelShellPsi04 shellO_S2 Ω_rot a₀ r_col C_collar := ⟨⟨
    isOpen_modelShellCollar4 r_col,
    hUcol_sub1,
    fun _ hx => hx.1,
    hΩ_ne,
    ha₀_pos,
    hr_col_pos,
    hCcol_pos,
    hflow_col.2.2.2.1,
    contDiff_modelShellZ4.contDiffOn,
    hL₀_col_sm,
    hra_col_sm,
    hrf_col_sm,
    hΓ_col_sm,
    rfl,
    hHcol_ra,
    fun _ hx => hx,
    fun x hx => hrad_col.1 x hx.1,
    fun x hx => hnull_half x (hHcol_sub_hr1 hx),
    hΓ_bds_col,
    hrf_div_col,
    fun s x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s x,
    fun θ x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 θ x,
    fun s x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s x,
    fun θ x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 θ x,
    hrad_col.2.1,
    hrad_col.2.2.1,
    hrad_col.2.2.2.1,
    fun x hx => hcubic_half x (hUcol_sub_hr1 hx),
    contDiff_modelShellFlowZ4.contDiffOn,
    hflow_col.2.2.2.2.1,
    hflow_col.2.2.2.2.2.1,
    fun x _ => hflow_col.2.2.2.2.2.2.2.2.1 x,
    fun θ₁ θ₂ x _ => hflow_col.2.2.2.2.2.2.2.2.2.1 θ₁ θ₂ x,
    fun x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.1 x,
    hgen_col.2.2,
    fun x _ => hgen_col.2.1 x,
    hrad_col.2.2.2.2.2.1,
    fun s θ x _ => hflow_col.2.2.2.2.2.2.2.2.2.2.2.1 s θ x,
    hrad_col.2.2.2.2.1,
    fun x hx => hLK1.2.2.2.1 x (hUcol_sub1 hx.1),
    fun x hx => hLK1.2.2.1 x (hUcol_sub1 hx),
    fun x hx => hLK1.2.2.2.2.2.1 x (hUcol_sub1 hx),
    hrad_col.2.2.2.2.2.2.1,
    hrad_col.2.2.2.2.2.2.2,
    fun x hx => hjets1.1 x (hUcol_sub1 hx),
    fun x hx => hLK1.2.2.2.2.2.2.1 x (hHcol_sub1 hx),
    fun x hx => hLK1.2.2.2.2.2.2.2.2.1 x (hHcol_sub1 hx),
    fun x hx => ⟨modelShellGamma4 a₀ x,
      by
        have hb := (hΓ_bds_col x hx.1).1
        have hp : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀_pos
        linarith,
      hLK1.2.2.2.2.2.2.2.1 x (hHcol_sub1 hx)⟩,
    fun x hx => hLK1.2.2.2.2.2.2.2.2.2 x (hHcol_sub1 hx),
    fun m x hx => hjets1.2 m x (hHcol_sub1 hx),
    isOpen_shellO_S2,
    unitSphere2_subset_shellO_S2,
    hrot_sh,
    contDiffOn_modelShellPsi04 r_col,
    hpsi_col.1,
    hpsi_col.2.1,
    hpsi_col.2.2.1,
    hpsi_col.2.2.2.1,
    hpsi_col.2.2.2.2.1,
    hpsi_col.2.2.2.2.2.1,
    fun r hr q hq => hLK1.2.2.2.1 (modelShellPsi04 r q)
      (hUcol_sub1 (hpsi_col.1 r hr q hq)),
    fun r hr q hq u _ => hLK1.2.2.2.2.1 r (hIcol_sub1 hr) q hq u,
    hpsi_col.2.2.2.2.2.2,
    hnhek1.1,
    hnhek1.2,
    hA_sm,
    hA_skew,
    hA_H,
    hA_flowT,
    hA_ode⟩⟩
  -- Invoke the coupled hyperbolic wave + transport unique-continuation theorem on modelShellCollar4 r₁
  rcases subcollar_killing_of_vacuum_stationary_collar_witness
      hVacW1 contDiff_modelShellT4.contDiffOn hstat1.2.1 contDiff_modelShellFlowT4.contDiffOn
      (fun x _ => (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.2.2.2.1 x)
      (fun s₁ s₂ x _ => (modelShell_flow_and_invariance_properties r₁ a₀).2.2.2.2.2.2.2.1 s₁ s₂ x)
      (fun x _ => (modelShell_flow_generators_and_effectiveness hr₁_pos).1 x)
      hWit_col with
    ⟨r₂, hr₂_pos, hr₂_le_col, hKillZ_sub⟩
  rw [boostedSubcollar4_modelShellCollar4 hr₂_le_col] at hKillZ_sub
  have hr₂_le_r1 : r₂ ≤ r₁ := le_trans hr₂_le_col hr_col_le_r1
  have hr₂_half : r₂ ≤ 1 / 2 := le_trans hr₂_le_col hr_col_half
  have hU2_sub1 : modelShellCollar4 r₂ ⊆ modelShellCollar4 r₁ := modelShellCollar4_mono hr₂_le_r1
  have hVacW2 : SatisfiesEinsteinVacuum4 g_W (modelShellCollar4 r₂) :=
    satisfiesEinsteinVacuum4_pullbackSym2_4 (isOpen_modelShellCollar4 r₂)
      (hΞ1_sm.mono hU2_sub1) (hΞ1_maps.mono_left hU2_sub1)
      (fun z hz => hΞ1_det z (hU2_sub1 hz)) hData_HI.vacuum
  have hpb_Z2 := pullbackSym2_4_eq_of_isKillingField4 (isOpen_modelShellCollar4 r₂)
    contDiff_modelShellFlowZ4.contDiffOn
    (modelShell_flow_and_invariance_properties r₂ a₀).2.2.2.2.1
    (fun x _ => (modelShell_flow_and_invariance_properties r₂ a₀).2.2.2.2.2.2.2.2.1 x)
    (fun θ₁ θ₂ x _ => (modelShell_flow_and_invariance_properties r₂ a₀).2.2.2.2.2.2.2.2.2.1 θ₁ θ₂ x)
    (fun x _ => (modelShell_flow_generators_and_effectiveness hr₂_pos).2.1 x)
    (fun μ ν => (hVacW2.smooth μ ν).differentiableOn (by simp))
    hKillZ_sub
  have hpre_H2 : {z ∈ modelShellCollar4 r₂ | Ξ_shell z ∈ H} = modelShellHorizon4 r₂ := by
    ext z
    constructor
    · rintro ⟨hz2, hzH⟩
      have hz_H1 : z ∈ modelShellHorizon4 r₁ := by
        rw [← hpre_H1]; exact ⟨hU2_sub1 hz2, hzH⟩
      exact ⟨hz2, hz_H1.2⟩
    · intro hzH2
      have hz_H1 : z ∈ modelShellHorizon4 r₁ := ⟨hU2_sub1 hzH2.1, hzH2.2⟩
      rw [← hpre_H1] at hz_H1
      exact ⟨hzH2.1, hz_H1.2⟩
  have hH2_eq_H1 : modelShellHorizon4 r₂ = modelShellHorizon4 r₁ := by
    rw [modelShellHorizon4_eq r₂ hr₂_pos, modelShellHorizon4_eq r₁ hr₁_pos]
  have hbij_H2 : BijOn Ξ_shell (modelShellHorizon4 r₂) H := by rwa [hH2_eq_H1]
  have hKZ_deriv := modelShell_KZ_radial_deriv_at_horizon (Ω_rot := Ω_rot)
    hData_HI.vacuum ha₀_pos hr₁_pos hr₁_half hr₁_fn hhφ_nhek hΞ1_sm hΞ1_det
    hΞa_sm hΞa_maps hmap1.2.2.2.2 hG_sm hG_symm hG_gauge
    (fun z hz hz1 => (hG_hor z hz hz1).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hWit2 := StationaryGaussianNullCollarWitness4_modelShell_mono hr₂_pos hr₂_le_col
    hr_col_half Subset.rfl hWit_col
  exact ⟨Ξ_shell, A_aux_W, Ω_rot, a₀, r₂, C_collar, c_f, C_f, σ_sign,
    hr₂_pos, hr₂_half, ha₀_pos, hΩ_ne, hCcol_pos, hcf_pos, hcf_le_Cf, hσ_sign,
    hΞ1_sm.mono hU2_sub1, hΞ1_maps.mono_left hU2_sub1,
    fun z hz => hΞ1_det z (hU2_sub1 hz),
    fun s z hz => hmap1.2.2.1 s z (hU2_sub1 hz),
    fun z hz => hstat1.2.2 z (hU2_sub1 hz),
    fun z hz => hfH_shell z (hU2_sub1 hz),
    hpre_H2, hbij_H2, hVacW2,
    fun z hz μ ν => hstat1.2.1 z (hU2_sub1 hz) μ ν,
    hKillZ_sub,
    fun s z hz => hstat1.1 s z (hU2_sub1 hz),
    hpb_Z2,
    hKZ_deriv,
    hWit2⟩

end TruthMines.RotatingDegenerateHawkingRigidity
