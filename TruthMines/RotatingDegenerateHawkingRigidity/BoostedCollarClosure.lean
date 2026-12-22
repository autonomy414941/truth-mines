module

public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarGeometry
public import TruthMines.RotatingDegenerateHawkingRigidity.BoostedCollarWaveCoeffs

/-!
# Step 4E: Coupled 4D Variable-Coefficient Boosted-Frame Wave–Transport Unique Continuation Closure

Closes the coupled 4D variable-coefficient rotational Carleman unique-continuation loop on a
calibrated two-sided stationary Gaussian null collar (`StationaryGaussianNullCollar4`) around a
rotating mean-degenerate 4D pure-vacuum horizon `H ⊆ Ω` (`Ric(g) = 0`, `Ω_rot ≠ 0`, `⟨κ⟩ = 0`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### Part 1: Nonzero `SO(2)`-Invariant Sphere Shell and Diffeomorphism Pullback Naturality -/

/-- Open `rotZ3`-invariant nonzero shell `{q ∈ O_reg | 1/2 < q₀² + q₁² + q₂²}` around `unitSphere2`,
on which `boostScaleMat4 r q` and `boostScaleMat4 r⁻¹ q` are `C^∞` and mutually inverse for all
`r ≠ 0`. -/
def nonzeroSphereShell3 (O_reg : Set Vec3) : Set Vec3 :=
  {q ∈ O_reg | (1 / 2 : ℝ) < (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2}

lemma isOpen_nonzeroSphereShell3 {O_reg : Set Vec3} (hOpen : IsOpen O_reg) :
    IsOpen (nonzeroSphereShell3 O_reg) := by
  have hcont : Continuous (fun q : Vec3 => (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).pow 2)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).pow 2)
  exact hOpen.inter (isOpen_lt continuous_const hcont)

lemma nonzeroSphereShell3_subset (O_reg : Set Vec3) :
    nonzeroSphereShell3 O_reg ⊆ O_reg := fun _ hq => hq.1

lemma unitSphere2_subset_nonzeroSphereShell3 {O_reg : Set Vec3}
    (hS2 : unitSphere2 ⊆ O_reg) :
    unitSphere2 ⊆ nonzeroSphereShell3 O_reg := by
  intro q hq
  refine ⟨hS2 hq, ?_⟩
  rw [unitSphere2_sq_sum hq]
  norm_num

lemma mapsTo_rotZ3_nonzeroSphereShell3 {O_reg : Set Vec3}
    (hrot : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg) (θ : ℝ) :
    MapsTo (rotZ3 θ) (nonzeroSphereShell3 O_reg) (nonzeroSphereShell3 O_reg) := by
  intro q hq
  refine ⟨hrot θ hq.1, ?_⟩
  rw [rotZ3_norm_sq]
  exact hq.2

lemma norm_sq_ne_zero_of_mem_nonzeroSphereShell3 {O_reg : Set Vec3} {q : Vec3}
    (hq : q ∈ nonzeroSphereShell3 O_reg) :
    (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
  have hpos : (0 : ℝ) < (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := lt_trans (by norm_num) hq.2
  exact hpos.ne'

private lemma pderiv4_sum_cl {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {z : Vec4}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (a : Fin 4) :
    pderiv4 a (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, pderiv4 a (f i) z := by
  unfold pderiv4
  have h1 : HasFDerivAt (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, fderiv ℝ (f i) z) z :=
    HasFDerivAt.fun_sum fun i hi => (hd i hi).hasFDerivAt
  rw [h1.fderiv, _root_.sum_apply]

private lemma pderiv4_mul_cl {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (a : Fin 4) :
    pderiv4 a (fun w => f₁ w * f₂ w) z = pderiv4 a f₁ z * f₂ z + f₁ z * pderiv4 a f₂ z := by
  unfold pderiv4
  rw [(h₁.hasFDerivAt.fun_mul h₂.hasFDerivAt).fderiv]
  simp
  ring

/-- Forward `(0, 2)` covariant derivative pullback identity:
`∇^{Ξ^* g}_c (Ξ^* P)_{a b} = ∑_{α, μ, ν} J^α_c J^μ_a J^ν_b (∇^g_α P)_{μ ν}`. -/
theorem covDerivSym2_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g P : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    (hP : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x μ ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (c a b : Fin 4) :
    let J := jacobianMat4 Ξ
    covDerivSym2_4 (pullbackSym2_4 Ξ g) (pullbackSym2_4 Ξ P) z c a b =
      ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J z α c * J z μ a * J z ν b * covDerivSym2_4 g P (Ξ z) α μ ν := by
  intro J
  have hxU : Ξ z ∈ U := hMaps hz
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  have hJd : ∀ μ p : Fin 4, DifferentiableAt ℝ (fun w => J w μ p) z := fun μ p =>
    ((hJ_sm μ p).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hPd_U : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun x => P x μ ν) (Ξ z) := fun μ ν =>
    ((hP μ ν).contDiffAt (hOpenU.mem_nhds hxU)).differentiableAt (by simp)
  have hPd_V : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => P (Ξ w) μ ν) z := fun μ ν =>
    (((hP μ ν).comp hΞ hMaps).contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hPpb_eq : ∀ w p q, pullbackSym2_4 Ξ P w p q =
      ∑ μ : Fin 4, ∑ ν : Fin 4, J w μ p * P (Ξ w) μ ν * J w ν q := by
    intro w p q
    unfold pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hpd_Ppb : pderiv4 c (fun w => pullbackSym2_4 Ξ P w a b) z =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (pderiv4 c (fun w => J w μ a) z * P (Ξ z) μ ν * J z ν b +
         J z μ a * (∑ α : Fin 4, J z α c * pderiv4 α (fun x => P x μ ν) (Ξ z)) * J z ν b +
         J z μ a * P (Ξ z) μ ν * pderiv4 c (fun w => J w ν b) z) := by
    have hfn : (fun w => pullbackSym2_4 Ξ P w a b) =
        fun w => ∑ μ : Fin 4, ∑ ν : Fin 4, J w μ a * P (Ξ w) μ ν * J w ν b := by
      ext w; exact hPpb_eq w a b
    rw [hfn, pderiv4_sum_cl univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      ((hJd μ a).fun_mul (hPd_V μ ν)).fun_mul (hJd ν b)) c]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum_cl univ (fun ν _ => ((hJd μ a).fun_mul (hPd_V μ ν)).fun_mul (hJd ν b)) c]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul_cl ((hJd μ a).fun_mul (hPd_V μ ν)) (hJd ν b) c,
        pderiv4_mul_cl (hJd μ a) (hPd_V μ ν) c]
    have hcomp_p := pderiv4_comp_vec4 hOpenV hΞ hz (hPd_U μ ν) c
    dsimp only [J]; rw [hcomp_p]
    ring
  unfold covDerivSym2_4
  rw [hpd_Ppb]
  have hgam1 : ∀ μ : Fin 4, pderiv4 c (fun w => J w μ a) z =
      (∑ d : Fin 4, J z μ d * christoffel4 (pullbackSym2_4 Ξ g) z d c a) -
      (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) μ α lam * J z α c * J z lam a) :=
    fun μ => hgam.2.1 μ c a
  have hgam2 : ∀ ν : Fin 4, pderiv4 c (fun w => J w ν b) z =
      (∑ d : Fin 4, J z ν d * christoffel4 (pullbackSym2_4 Ξ g) z d c b) -
      (∑ α : Fin 4, ∑ lam : Fin 4, christoffel4 g (Ξ z) ν α lam * J z α c * J z lam b) :=
    fun ν => hgam.2.1 ν c b
  simp only [hPpb_eq z, hgam1, hgam2, Fin.sum_univ_four]
  ring

/-- Forward `(1, 2)` covariant derivative pullback identity:
`∇^{Ξ^* g}_f (Ξ^* S)^e_{c b} = ∑_{β, σ, α, ν} J^β_f (J⁻¹)^e_σ (∇^g_β S)^σ_{α ν} J^α_c J^ν_b`. -/
theorem covDeriv12_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4} (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ α ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S x σ α ν) U)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (f e c b : Fin 4) :
    let J := jacobianMat4 Ξ
    let S_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w e' c' b' =>
      ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        (J w)⁻¹ e' σ * S (Ξ w) σ α ν * J w α c' * J w ν b'
    covDeriv12_4 (pullbackSym2_4 Ξ g) S_pb z f e c b =
      ∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        J z β f * (J z)⁻¹ e σ * covDeriv12_4 g S (Ξ z) β σ α ν * J z α c * J z ν b := by
  intro J S_pb
  have hgam := christoffel4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  have hJ_sm := contDiffOn_jacobianMat4 hOpenV hΞ
  let V_nz : Set Vec4 := {w ∈ V | (J w).det ≠ 0}
  have hOpen_Vnz : IsOpen V_nz := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwV, hwnz⟩
    have hcAt : ContinuousAt (fun u => (J u).det) w :=
      ((contDiffOn_matrix4_det hJ_sm).contDiffAt (hOpenV.mem_nhds hwV)).continuousAt
    exact Filter.inter_mem (hOpenV.mem_nhds hwV) (hcAt.eventually_ne hwnz)
  have hz_Vnz : z ∈ V_nz := ⟨hz, hdet_J⟩
  let B_pb : Fin 4 → Vec4 → Fin 4 → Fin 4 → ℝ := fun α w e' b' =>
    ∑ σ : Fin 4, ∑ ν : Fin 4, (J w)⁻¹ e' σ * S (Ξ w) σ α ν * J w ν b'
  have hSpb_eq : ∀ w e' c' b',
      S_pb w e' c' b' = ∑ α : Fin 4, J w α c' * B_pb α w e' b' := by
    intro w e' c' b'
    dsimp [S_pb, B_pb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hJd : ∀ α c' : Fin 4, DifferentiableAt ℝ (fun w => J w α c') z := fun α c' =>
    ((hJ_sm α c').contDiffAt (hOpenV.mem_nhds hz)).differentiableAt (by simp)
  have hBpb_sm : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => B_pb α w e b) V_nz := fun α =>
    ContDiffOn.sum fun σ _ => ContDiffOn.sum fun ν _ =>
      ((contDiffOn_matrix4_inv (fun i j => (hJ_sm i j).mono (fun _ hw => hw.1))
            (fun _ hw => hw.2) e σ).mul
        (((hS σ α ν).comp hΞ hMaps).mono (fun _ hw => hw.1))).mul
        ((hJ_sm ν b).mono (fun _ hw => hw.1))
  have hBpb_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => B_pb α w e b) z := fun α =>
    ((hBpb_sm α).contDiffAt (hOpen_Vnz.mem_nhds hz_Vnz)).differentiableAt (by simp)
  have hcov11_α : ∀ α : Fin 4,
      covDeriv11_4 (pullbackSym2_4 Ξ g) (B_pb α) z f e b =
        ∑ β : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          J z β f * (J z)⁻¹ e σ * covDeriv11_4 g (fun x s n => S x s α n) (Ξ z) β σ ν * J z ν b :=
    fun α => covDeriv11_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g
      (fun s n => hS s α n) hz hdet_J f e b
  unfold covDeriv12_4
  have hpd_Spb : pderiv4 f (fun w => S_pb w e c b) z =
      ∑ α : Fin 4, (pderiv4 f (fun w => J w α c) z * B_pb α z e b +
        J z α c * pderiv4 f (fun w => B_pb α w e b) z) := by
    have hfn : (fun w => S_pb w e c b) = fun w => ∑ α : Fin 4, J w α c * B_pb α w e b := by
      ext w; exact hSpb_eq w e c b
    rw [hfn, pderiv4_sum_cl univ (fun α _ => (hJd α c).fun_mul (hBpb_d α)) f]
    refine Finset.sum_congr rfl fun α _ => pderiv4_mul_cl (hJd α c) (hBpb_d α) f
  rw [hpd_Spb]
  have hgam_fc : ∀ α : Fin 4, pderiv4 f (fun w => J w α c) z =
      (∑ d : Fin 4, J z α d * christoffel4 (pullbackSym2_4 Ξ g) z d f c) -
      (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) α μ ν * J z μ f * J z ν c) :=
    fun α => hgam.2.1 α f c
  simp only [hSpb_eq z, hgam_fc]
  have hgroup :
      (∑ α : Fin 4, (((∑ d : Fin 4, J z α d * christoffel4 (pullbackSym2_4 Ξ g) z d f c) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (Ξ z) α μ ν * J z μ f * J z ν c)) *
          B_pb α z e b +
        J z α c * pderiv4 f (fun w => B_pb α w e b) z)) +
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z e f lam *
        (∑ α : Fin 4, J z α c * B_pb α z lam b)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f c *
        (∑ α : Fin 4, J z α lam * B_pb α z e b)) -
      (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z lam f b *
        (∑ α : Fin 4, J z α c * B_pb α z e lam)) =
      (∑ α : Fin 4, J z α c * covDeriv11_4 (pullbackSym2_4 Ξ g) (B_pb α) z f e b) -
      (∑ α : Fin 4, (∑ μ : Fin 4, ∑ lam : Fin 4,
        christoffel4 g (Ξ z) α μ lam * J z μ f * J z lam c) * B_pb α z e b) := by
    unfold covDeriv11_4
    simp only [Fin.sum_univ_four]
    ring
  rw [hgroup]
  simp_rw [hcov11_α]
  dsimp only [B_pb]
  have hterm2_swap :
      (∑ lam : Fin 4, (∑ β : Fin 4, ∑ α : Fin 4,
        christoffel4 g (Ξ z) lam β α * J z β f * J z α c) *
        (∑ σ : Fin 4, ∑ ν : Fin 4, (J z)⁻¹ e σ * S (Ξ z) σ lam ν * J z ν b)) =
      ∑ α : Fin 4, J z α c *
        (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          J z β f * (J z)⁻¹ e σ *
            (∑ lam : Fin 4, christoffel4 g (Ξ z) lam β α * S (Ξ z) σ lam ν) * J z ν b) := by
    conv_lhs =>
      arg 2; ext lam
      rw [Finset.sum_mul]
      arg 2; ext β
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hterm2_swap, ← Finset.sum_sub_distrib]
  have halign :
      (∑ α : Fin 4,
        (J z α c *
          (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
            J z β f * (J z)⁻¹ e σ * covDeriv11_4 g (fun x s n => S x s α n) (Ξ z) β σ ν * J z ν b) -
         J z α c *
          (∑ β : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
            J z β f * (J z)⁻¹ e σ *
              (∑ lam : Fin 4, christoffel4 g (Ξ z) lam β α * S (Ξ z) σ lam ν) * J z ν b))) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        J z β f * (J z)⁻¹ e σ * covDeriv12_4 g S (Ξ z) β σ α ν * J z α c * J z ν b := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold covDeriv11_4 covDeriv12_4
    ring
  rw [halign, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => rfl

/-! ### Part 2: Pullback Naturality of the Ionescu–Klainerman System -/

/-- Matrix inverse of a `4 × 4` pullback metric: `(Jᵀ g J)⁻¹ = J⁻¹ g⁻¹ (J⁻¹)ᵀ`. -/
lemma pullbackSym2_4_inv_eq
    {Ξ : Vec4 → Vec4} {g : Sym2Field4} {z : Vec4}
    (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (hdet_g : (g (Ξ z)).det ≠ 0) :
    (pullbackSym2_4 Ξ g z)⁻¹ =
      (jacobianMat4 Ξ z)⁻¹ * (g (Ξ z))⁻¹ * ((jacobianMat4 Ξ z)⁻¹).transpose := by
  let J := jacobianMat4 Ξ z
  let G := g (Ξ z)
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_J
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet_g
  have hJt_unit : IsUnit J.transpose.det := by simpa [Matrix.det_transpose] using hJ_unit
  have hmul : (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹).transpose) = 1 := by
    calc (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹).transpose)
        = J.transpose * G * (J * J⁻¹) * G⁻¹ * (J⁻¹).transpose := by simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * G⁻¹) * (J⁻¹).transpose := by
            rw [Matrix.mul_nonsing_inv J hJ_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J.transpose * (J⁻¹).transpose := by
            rw [Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one]
      _ = (J⁻¹ * J).transpose := (Matrix.transpose_mul J⁻¹ J).symm
      _ = 1 := by rw [Matrix.nonsing_inv_mul J hJ_unit, Matrix.transpose_one]
  exact Matrix.inv_eq_right_inv hmul

/-- Forward pullback naturality of `ricci4`. -/
theorem ricci4_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (μ ν : Fin 4) :
    ricci4 (pullbackSym2_4 Ξ g) z μ ν =
      ∑ ρ : Fin 4, ∑ τ : Fin 4,
        jacobianMat4 Ξ z ρ μ * jacobianMat4 Ξ z τ ν * ricci4 g (Ξ z) ρ τ := by
  let J := jacobianMat4 Ξ z
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_J
  have hJJi : ∀ σ α : Fin 4, ∑ k : Fin 4, J⁻¹ k σ * J α k = (1 : Matrix (Fin 4) (Fin 4) ℝ) α σ := by
    intro σ α
    have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJ_unit) α) σ
    rw [Matrix.mul_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hR := riemann4_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hz hdet_J
  unfold ricci4
  simp_rw [hR]
  change (∑ k : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4,
    J⁻¹ k α * riemann4 g (Ξ z) α ρ β τ * J ρ μ * J β k * J τ ν) =
    ∑ ρ : Fin 4, ∑ τ : Fin 4, J ρ μ * J τ ν * (∑ α : Fin 4, riemann4 g (Ξ z) α ρ α τ)
  trans (∑ ρ : Fin 4, ∑ τ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    (∑ k : Fin 4, J⁻¹ k α * J β k) * (riemann4 g (Ξ z) α ρ β τ * J ρ μ * J τ ν))
  · calc (∑ k, ∑ α, ∑ ρ, ∑ β, ∑ τ,
            J⁻¹ k α * riemann4 g (Ξ z) α ρ β τ * J ρ μ * J β k * J τ ν)
        = ∑ α, ∑ ρ, ∑ β, ∑ τ, ∑ k,
            J⁻¹ k α * riemann4 g (Ξ z) α ρ β τ * J ρ μ * J β k * J τ ν := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ ρ, ∑ τ, ∑ α, ∑ β, ∑ k,
            J⁻¹ k α * riemann4 g (Ξ z) α ρ β τ * J ρ μ * J β k * J τ ν := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ => ?_
            conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ ρ, ∑ τ, ∑ α, ∑ β,
            (∑ k, J⁻¹ k α * J β k) * (riemann4 g (Ξ z) α ρ β τ * J ρ μ * J τ ν) := by
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ =>
              Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [hJJi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hite : (∑ β : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) β α *
        (riemann4 g (Ξ z) α ρ β τ * J ρ μ * J τ ν)) =
        riemann4 g (Ξ z) α ρ α τ * J ρ μ * J τ ν := by
      simp [Matrix.one_apply]
    rw [hite]; ring

/-- Forward pullback naturality of `ikDeformB4` given pullback naturality of `lieDerivMetric4`. -/
theorem ikDeformB4_pullbackSym2_4_eq
    {Ξ : Vec4 → Vec4} {g A_aux : Sym2Field4} {Z Z_pb : VecField4} {z : Vec4}
    (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (hdet_g : (g (Ξ z)).det ≠ 0)
    (hlie : ∀ p q : Fin 4,
      lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g) z p q =
        pullbackSym2_4 Ξ (lieDerivMetric4 Z g) z p q)
    (σ b : Fin 4) :
    let J := jacobianMat4 Ξ z
    ikDeformB4 (pullbackSym2_4 Ξ g) Z_pb (pullbackSym2_4 Ξ A_aux) z σ b =
      ∑ α : Fin 4, ∑ β : Fin 4, J⁻¹ σ α * ikDeformB4 g Z A_aux (Ξ z) α β * J β b := by
  intro J
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_J
  have hinv := pullbackSym2_4_inv_eq hdet_J hdet_g
  have hJtJ : ∀ p q : Fin 4, ∑ τ : Fin 4, J⁻¹ τ p * J q τ = (1 : Matrix (Fin 4) (Fin 4) ℝ) q p := by
    intro p q
    have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJ_unit) q) p
    rw [Matrix.mul_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  unfold ikDeformB4
  rw [hinv]
  have hsum :
      (∑ τ : Fin 4, (J⁻¹ * (g (Ξ z))⁻¹ * (J⁻¹).transpose) σ τ *
        (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g) z b τ +
         pullbackSym2_4 Ξ A_aux z b τ)) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        J⁻¹ σ α * (∑ γ : Fin 4, (g (Ξ z))⁻¹ α γ *
          (lieDerivMetric4 Z g (Ξ z) β γ + A_aux (Ξ z) β γ)) * J β b := by
    simp_rw [hlie]
    have hpb_add : ∀ τ : Fin 4,
        pullbackSym2_4 Ξ (lieDerivMetric4 Z g) z b τ + pullbackSym2_4 Ξ A_aux z b τ =
        ∑ q : Fin 4, ∑ β : Fin 4, J β b * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J q τ := by
      intro τ
      unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      change (∑ i : Fin 4, (jacobianMat4 Ξ z).transpose b i * lieDerivMetric4 Z g (Ξ z) i q) *
            jacobianMat4 Ξ z q τ +
          ∑ i : Fin 4, jacobianMat4 Ξ z i b * A_aux (Ξ z) i q * jacobianMat4 Ξ z q τ = _
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by simp only [Matrix.transpose_apply]; ring
    have hinv_exp : ∀ τ : Fin 4, (J⁻¹ * (g (Ξ z))⁻¹ * (J⁻¹).transpose) σ τ =
        ∑ p : Fin 4, ∑ α : Fin 4, J⁻¹ σ α * (g (Ξ z))⁻¹ α p * J⁻¹ τ p := by
      intro τ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    simp_rw [hinv_exp, hpb_add]
    have hrew :
        (∑ τ : Fin 4, (∑ p : Fin 4, ∑ α : Fin 4, J⁻¹ σ α * (g (Ξ z))⁻¹ α p * J⁻¹ τ p) *
          (∑ q : Fin 4, ∑ β : Fin 4, J β b * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J q τ)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (∑ τ : Fin 4, J⁻¹ τ p * J q τ) *
            (J⁻¹ σ α * (g (Ξ z))⁻¹ α p * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J β b) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ τ, ∑ p, ∑ α, ∑ q, ∑ β,
              J⁻¹ σ α * (g (Ξ z))⁻¹ α p * J⁻¹ τ p *
                (J β b * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J q τ))
          = ∑ p, ∑ α, ∑ q, ∑ β, ∑ τ,
              J⁻¹ σ α * (g (Ξ z))⁻¹ α p * J⁻¹ τ p *
                (J β b * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J q τ) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ p, ∑ q, ∑ τ,
              J⁻¹ τ p * J q τ *
                (J⁻¹ σ α * (g (Ξ z))⁻¹ α p * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J β b) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
              calc (∑ p, ∑ q, ∑ β, ∑ τ,
                      J⁻¹ σ α * (g (Ξ z))⁻¹ α p * J⁻¹ τ p *
                        (J β b * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J q τ))
                  = ∑ p, ∑ β, ∑ q, ∑ τ, _ := by
                      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ β, ∑ p, ∑ q, ∑ τ, _ := Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun p _ =>
                        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun τ _ => by ring
    rw [hrew]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp_rw [hJtJ, Matrix.one_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 : (∑ q : Fin 4,
        (if q = p then (1 : ℝ) else 0) *
          (J⁻¹ σ α * (g (Ξ z))⁻¹ α p * (lieDerivMetric4 Z g (Ξ z) β q + A_aux (Ξ z) β q) * J β b)) =
        J⁻¹ σ α * (g (Ξ z))⁻¹ α p * (lieDerivMetric4 Z g (Ξ z) β p + A_aux (Ξ z) β p) * J β b := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h2]
    ring
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- Forward pullback naturality of `ikCurlP4` given pullback naturality of `lieDerivMetric4`. -/
theorem ikCurlP4_pullbackSym2_4_eq
    {V U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {Ξ : Vec4 → Vec4} (hΞ : ContDiffOn ℝ (⊤ : ℕ∞) Ξ V) (hMaps : MapsTo Ξ V U)
    {g A_aux : Sym2Field4} {Z Z_pb : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm) (hdet_g : ∀ x ∈ U, (g x).det ≠ 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A_aux x μ ν) U)
    (hpi_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDerivMetric4 Z g x μ ν) U)
    (hlie : ∀ w ∈ V, ∀ p q : Fin 4,
      lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g) w p q =
        pullbackSym2_4 Ξ (lieDerivMetric4 Z g) w p q)
    {z : Vec4} (hz : z ∈ V) (hdet_J : (jacobianMat4 Ξ z).det ≠ 0) (σ b α : Fin 4) :
    let J := jacobianMat4 Ξ z
    ikCurlP4 (pullbackSym2_4 Ξ g) Z_pb (pullbackSym2_4 Ξ A_aux) z σ b α =
      ∑ s : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ σ s * ikCurlP4 g Z A_aux (Ξ z) s μ ν * J μ b * J ν α := by
  intro J
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_J
  have hinv := pullbackSym2_4_inv_eq hdet_J (hdet_g (Ξ z) (hMaps hz))
  have hJtJ : ∀ p q : Fin 4, ∑ τ : Fin 4, J⁻¹ τ p * J q τ = (1 : Matrix (Fin 4) (Fin 4) ℝ) q p := by
    intro p q
    have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJ_unit) q) p
    rw [Matrix.mul_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun τ _ => mul_comm _ _
  have hcov_congr : ∀ c p q : Fin 4,
      covDerivSym2_4 (pullbackSym2_4 Ξ g) (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g)) z c p q =
      covDerivSym2_4 (pullbackSym2_4 Ξ g) (pullbackSym2_4 Ξ (lieDerivMetric4 Z g)) z c p q := by
    intro c p q
    unfold covDerivSym2_4
    have hev : (fun w => lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g) w p q) =ᶠ[𝓝 z]
        (fun w => pullbackSym2_4 Ξ (lieDerivMetric4 Z g) w p q) :=
      Filter.eventually_of_mem (hOpenV.mem_nhds hz) fun w hw => hlie w hw p q
    have hpd : pderiv4 c (fun w => lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g) w p q) z =
        pderiv4 c (fun w => pullbackSym2_4 Ξ (lieDerivMetric4 Z g) w p q) z := by
      unfold pderiv4; rw [hev.fderiv_eq]
    simp_rw [hlie z hz]
    rw [hpd]
  have hcp := fun c p q =>
    covDerivSym2_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hpi_sm hz hdet_J c p q
  have hcA := fun c p q =>
    covDerivSym2_pullbackSym2_4_eq hOpenV hOpenU hΞ hMaps hg hSymm hdet_g hA hz hdet_J c p q
  unfold ikCurlP4
  rw [hinv]
  have hbr : ∀ τ : Fin 4,
      covDerivSym2_4 (pullbackSym2_4 Ξ g) (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g)) z b τ α -
      covDerivSym2_4 (pullbackSym2_4 Ξ g) (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g)) z τ b α -
      covDerivSym2_4 (pullbackSym2_4 Ξ g) (pullbackSym2_4 Ξ A_aux) z α b τ =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4,
        J μ b * J ν α * J q τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) μ q ν -
           covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) q μ ν -
           covDerivSym2_4 g A_aux (Ξ z) ν μ q) := by
    intro τ
    rw [hcov_congr b τ α, hcov_congr τ b α, hcp b τ α, hcp τ b α, hcA α b τ]
    have hs1 : (∑ μ : Fin 4, ∑ q : Fin 4, ∑ ν : Fin 4,
        J μ b * J q τ * J ν α * covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) μ q ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4,
        J μ b * J ν α * J q τ * covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) μ q ν := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun q _ => by ring
    have hs2 : (∑ q : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J q τ * J μ b * J ν α * covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) q μ ν) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4,
        J μ b * J ν α * J q τ * covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) q μ ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun q _ => by ring
    have hs3 : (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ q : Fin 4,
        J ν α * J μ b * J q τ * covDerivSym2_4 g A_aux (Ξ z) ν μ q) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4,
        J μ b * J ν α * J q τ * covDerivSym2_4 g A_aux (Ξ z) ν μ q := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun q _ => by ring
    rw [hs1, hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hexp1 : ∀ τ : Fin 4, (J⁻¹ * (g (Ξ z))⁻¹ * (J⁻¹).transpose) σ τ =
      ∑ p : Fin 4, ∑ s : Fin 4, J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p := by
    intro τ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  let B3 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun μ q ν =>
    covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) μ q ν -
    covDerivSym2_4 g (lieDerivMetric4 Z g) (Ξ z) q μ ν -
    covDerivSym2_4 g A_aux (Ξ z) ν μ q
  have hgoal_eq :
      (∑ τ : Fin 4, (∑ p : Fin 4, ∑ s : Fin 4, J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4, J μ b * J ν α * J q τ * B3 μ q ν)) =
      ∑ s : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ σ s * (∑ p : Fin 4, (g (Ξ z))⁻¹ s p * B3 μ p ν) * J μ b * J ν α := by
    have hrew :
        (∑ τ : Fin 4, (∑ p : Fin 4, ∑ s : Fin 4, J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p) *
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4, J μ b * J ν α * J q τ * B3 μ q ν)) =
        ∑ s : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (∑ τ : Fin 4, J⁻¹ τ p * J q τ) *
            (J⁻¹ σ s * (g (Ξ z))⁻¹ s p * B3 μ q ν * J μ b * J ν α) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ τ, ∑ p, ∑ s, ∑ μ, ∑ ν, ∑ q,
              J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p * (J μ b * J ν α * J q τ * B3 μ q ν))
          = ∑ p, ∑ s, ∑ μ, ∑ ν, ∑ q, ∑ τ,
              J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p * (J μ b * J ν α * J q τ * B3 μ q ν) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm
        _ = ∑ s, ∑ μ, ∑ ν, ∑ p, ∑ q, ∑ τ,
              J⁻¹ τ p * J q τ * (J⁻¹ σ s * (g (Ξ z))⁻¹ s p * B3 μ q ν * J μ b * J ν α) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
              calc (∑ p, ∑ μ, ∑ ν, ∑ q, ∑ τ,
                      J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p * (J μ b * J ν α * J q τ * B3 μ q ν))
                  = ∑ μ, ∑ p, ∑ ν, ∑ q, ∑ τ, _ := Finset.sum_comm
                _ = ∑ μ, ∑ ν, ∑ p, ∑ q, ∑ τ, _ := by
                      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
                _ = _ := by
                      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
                        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                        Finset.sum_congr rfl fun τ _ => by ring
    rw [hrew]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    simp_rw [hJtJ, Matrix.one_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hq_sum : (∑ q : Fin 4,
        (if q = p then (1 : ℝ) else 0) * (J⁻¹ σ s * (g (Ξ z))⁻¹ s p * B3 μ q ν * J μ b * J ν α)) =
        J⁻¹ σ s * (g (Ξ z))⁻¹ s p * B3 μ p ν * J μ b * J ν α := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hq_sum]
    ring
  have hlhs_eq :
      (∑ τ : Fin 4, (J⁻¹ * (g (Ξ z))⁻¹ * (J⁻¹).transpose) σ τ *
        (covDerivSym2_4 (pullbackSym2_4 Ξ g) (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g)) z b τ α -
         covDerivSym2_4 (pullbackSym2_4 Ξ g) (lieDerivMetric4 Z_pb (pullbackSym2_4 Ξ g)) z τ b α -
         covDerivSym2_4 (pullbackSym2_4 Ξ g) (pullbackSym2_4 Ξ A_aux) z α b τ)) =
      ∑ τ : Fin 4, (∑ p : Fin 4, ∑ s : Fin 4, J⁻¹ σ s * (g (Ξ z))⁻¹ s p * J⁻¹ τ p) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q : Fin 4, J μ b * J ν α * J q τ * B3 μ q ν) :=
    Finset.sum_congr rfl fun τ _ => by rw [hexp1 τ, hbr τ]
  rw [hlhs_eq, hgoal_eq]

private lemma sum_contract_Jinv_J {J : Matrix (Fin 4) (Fin 4) ℝ} (hdet_J : J.det ≠ 0)
    (f g : Fin 4 → ℝ) :
    (∑ lam : Fin 4, (∑ p : Fin 4, f p * J⁻¹ lam p) * (∑ q : Fin 4, J q lam * g q)) =
    ∑ p : Fin 4, f p * g p := by
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdet_J
  have hJJi : ∀ q p : Fin 4, ∑ lam : Fin 4, J q lam * J⁻¹ lam p = if q = p then 1 else 0 := by
    intro q p
    have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJ_unit) q) p
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  calc (∑ lam : Fin 4, (∑ p : Fin 4, f p * J⁻¹ lam p) * (∑ q : Fin 4, J q lam * g q))
      = ∑ lam : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, (J q lam * J⁻¹ lam p) * (f p * g q) := by
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin 4, ∑ q : Fin 4, (∑ lam : Fin 4, J q lam * J⁻¹ lam p) * (f p * g q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul ..).symm
    _ = ∑ p : Fin 4, f p * g p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hsum_q : (∑ q : Fin 4, (∑ lam : Fin 4, J q lam * J⁻¹ lam p) * (f p * g q)) =
              ∑ q : Fin 4, (if q = p then 1 else 0) * (f p * g q) :=
            Finset.sum_congr rfl fun q _ => by rw [hJJi q p]
          rw [hsum_q]
          simp [Finset.sum_ite_eq']

/-- Forward pullback naturality of `endomorphAct13_4`. -/
lemma endomorphAct13_4_pullback
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hdet_J : J.det ≠ 0)
    {M_pb : Vec4 → Fin 4 → Fin 4 → ℝ} {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {T_pb : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {z x : Vec4}
    (hM : ∀ s b : Fin 4, M_pb z s b = ∑ α : Fin 4, ∑ β : Fin 4, J⁻¹ s α * M x α β * J β b)
    (hT : ∀ s r m n : Fin 4, T_pb z s r m n =
      ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ s α * T x α ρ μ ν * J ρ r * J μ m * J ν n)
    (σ ρ μ ν : Fin 4) :
    endomorphAct13_4 M_pb T_pb z σ ρ μ ν =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        J⁻¹ σ α * endomorphAct13_4 M T x α β γ δ * J β ρ * J γ μ * J δ ν := by
  have ht1 : (∑ lam : Fin 4, M_pb z σ lam * T_pb z lam ρ μ ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (∑ p : Fin 4, M x α p * T x p β γ δ) := by
    have h1 := sum_contract_Jinv_J hdet_J
      (fun p => ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, T x p β γ δ * J β ρ * J γ μ * J δ ν)
      (fun q => ∑ α : Fin 4, J⁻¹ σ α * M x α q)
    have hlhs : (∑ lam : Fin 4, M_pb z σ lam * T_pb z lam ρ μ ν) =
        ∑ lam : Fin 4,
          (∑ p : Fin 4, (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, T x p β γ δ * J β ρ * J γ μ * J δ ν) * J⁻¹ lam p) *
          (∑ q : Fin 4, J q lam * (∑ α : Fin 4, J⁻¹ σ α * M x α q)) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hM, hT, mul_comm]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun δ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    rw [hlhs, h1]
    have hexp :
        (∑ p : Fin 4, (∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, T x p β γ δ * J β ρ * J γ μ * J δ ν) *
          (∑ α : Fin 4, J⁻¹ σ α * M x α p)) =
        ∑ p : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4,
          J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x α p * T x p β γ δ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun α _ => by ring
    rw [hexp]
    calc (∑ p, ∑ β, ∑ γ, ∑ δ, ∑ α, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x α p * T x p β γ δ))
        = ∑ α, ∑ p, ∑ β, ∑ γ, ∑ δ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x α p * T x p β γ δ) := by
            conv_lhs => arg 2; ext p; arg 2; ext β; arg 2; ext γ; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; arg 2; ext β; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ p, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x α p * T x p β γ δ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => (Finset.mul_sum ..).symm
  have ht2 : (∑ lam : Fin 4, M_pb z lam ρ * T_pb z σ lam μ ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (∑ p : Fin 4, M x p β * T x α p γ δ) := by
    have h1 := sum_contract_Jinv_J hdet_J
      (fun p => ∑ β : Fin 4, M x p β * J β ρ)
      (fun q => ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α q γ δ * J γ μ * J δ ν)
    have hlhs : (∑ lam : Fin 4, M_pb z lam ρ * T_pb z σ lam μ ν) =
        ∑ lam : Fin 4,
          (∑ p : Fin 4, (∑ β : Fin 4, M x p β * J β ρ) * J⁻¹ lam p) *
          (∑ q : Fin 4, J q lam * (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α q γ δ * J γ μ * J δ ν)) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hM, hT]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ =>
          Finset.sum_congr rfl fun δ _ => by ring
    rw [hlhs, h1]
    have hexp :
        (∑ p : Fin 4, (∑ β : Fin 4, M x p β * J β ρ) *
          (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α p γ δ * J γ μ * J δ ν)) =
        ∑ p : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p β * T x α p γ δ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hexp]
    calc (∑ p, ∑ β, ∑ α, ∑ γ, ∑ δ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p β * T x α p γ δ))
        = ∑ α, ∑ p, ∑ β, ∑ γ, ∑ δ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p β * T x α p γ δ) := by
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ p, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p β * T x α p γ δ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => (Finset.mul_sum ..).symm
  have ht3 : (∑ lam : Fin 4, M_pb z lam μ * T_pb z σ ρ lam ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (∑ p : Fin 4, M x p γ * T x α β p δ) := by
    have h1 := sum_contract_Jinv_J hdet_J
      (fun p => ∑ γ : Fin 4, M x p γ * J γ μ)
      (fun q => ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α β q δ * J β ρ * J δ ν)
    have hlhs : (∑ lam : Fin 4, M_pb z lam μ * T_pb z σ ρ lam ν) =
        ∑ lam : Fin 4,
          (∑ p : Fin 4, (∑ γ : Fin 4, M x p γ * J γ μ) * J⁻¹ lam p) *
          (∑ q : Fin 4, J q lam * (∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α β q δ * J β ρ * J δ ν)) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hM, hT]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by ring
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
        calc (∑ β, ∑ q, ∑ α, ∑ δ, J⁻¹ σ α * T x α β q δ * J β ρ * J q lam * J δ ν)
            = ∑ q, ∑ β, ∑ α, ∑ δ, J⁻¹ σ α * T x α β q δ * J β ρ * J q lam * J δ ν :=
                Finset.sum_comm
          _ = ∑ q, J q lam * (∑ α, ∑ β, ∑ δ, J⁻¹ σ α * T x α β q δ * J β ρ * J δ ν) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                  Finset.sum_congr rfl fun δ _ => by ring
    rw [hlhs, h1]
    have hexp :
        (∑ p : Fin 4, (∑ γ : Fin 4, M x p γ * J γ μ) *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, J⁻¹ σ α * T x α β p δ * J β ρ * J δ ν)) =
        ∑ p : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
          J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p γ * T x α β p δ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hexp]
    calc (∑ p, ∑ γ, ∑ α, ∑ β, ∑ δ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p γ * T x α β p δ))
        = ∑ α, ∑ p, ∑ γ, ∑ β, ∑ δ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p γ * T x α β p δ) := by
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ p, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p γ * T x α β p δ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => (Finset.mul_sum ..).symm
  have ht4 : (∑ lam : Fin 4, M_pb z lam ν * T_pb z σ ρ μ lam) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (∑ p : Fin 4, M x p δ * T x α β γ p) := by
    have h1 := sum_contract_Jinv_J hdet_J
      (fun p => ∑ δ : Fin 4, M x p δ * J δ ν)
      (fun q => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, J⁻¹ σ α * T x α β γ q * J β ρ * J γ μ)
    have hlhs : (∑ lam : Fin 4, M_pb z lam ν * T_pb z σ ρ μ lam) =
        ∑ lam : Fin 4,
          (∑ p : Fin 4, (∑ δ : Fin 4, M x p δ * J δ ν) * J⁻¹ lam p) *
          (∑ q : Fin 4, J q lam * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, J⁻¹ σ α * T x α β γ q * J β ρ * J γ μ)) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hM, hT]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun δ _ => by ring
      · calc (∑ α, ∑ β, ∑ γ, ∑ q, J⁻¹ σ α * T x α β γ q * J β ρ * J γ μ * J q lam)
            = ∑ q, ∑ α, ∑ β, ∑ γ, J⁻¹ σ α * T x α β γ q * J β ρ * J γ μ * J q lam := by
                conv_lhs => arg 2; ext α; arg 2; ext β; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
                exact Finset.sum_comm
          _ = ∑ q, J q lam * (∑ α, ∑ β, ∑ γ, J⁻¹ σ α * T x α β γ q * J β ρ * J γ μ) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
                  Finset.sum_congr rfl fun γ _ => by ring
    rw [hlhs, h1]
    have hexp :
        (∑ p : Fin 4, (∑ δ : Fin 4, M x p δ * J δ ν) *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, J⁻¹ σ α * T x α β γ p * J β ρ * J γ μ)) =
        ∑ p : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p δ * T x α β γ p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by ring
    rw [hexp]
    calc (∑ p, ∑ δ, ∑ α, ∑ β, ∑ γ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p δ * T x α β γ p))
        = ∑ α, ∑ p, ∑ δ, ∑ β, ∑ γ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p δ * T x α β γ p) := by
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, ∑ δ, ∑ p, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p δ * T x α β γ p) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            calc (∑ p, ∑ δ, ∑ β, ∑ γ, J⁻¹ σ α * J β ρ * J γ μ * J δ ν * (M x p δ * T x α β γ p))
                = ∑ p, ∑ β, ∑ δ, ∑ γ, _ := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              _ = ∑ β, ∑ p, ∑ δ, ∑ γ, _ := Finset.sum_comm
              _ = ∑ β, ∑ p, ∑ γ, ∑ δ, _ := by
                    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun p _ =>
                      Finset.sum_comm
              _ = ∑ β, ∑ γ, ∑ p, ∑ δ, _ := by
                    refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
              _ = ∑ β, ∑ γ, ∑ δ, ∑ p, _ := by
                    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ =>
                      Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => (Finset.mul_sum ..).symm
  unfold endomorphAct13_4
  rw [ht1, ht2, ht3, ht4]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  ring

end TruthMines.RotatingDegenerateHawkingRigidity
