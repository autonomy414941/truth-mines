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

/-! ### Part 3A: Sphere Radial Normalization, Flow Lie Derivatives, and Stationary Isometry Invariance -/

/-- Universal open shell `{q : Vec3 | 1/2 < q₀² + q₁² + q₂²}` around `unitSphere2`. -/
def openSphereShell3 : Set Vec3 :=
  nonzeroSphereShell3 Set.univ

lemma isOpen_openSphereShell3 : IsOpen openSphereShell3 :=
  isOpen_nonzeroSphereShell3 isOpen_univ

lemma unitSphere2_subset_openSphereShell3 : unitSphere2 ⊆ openSphereShell3 :=
  unitSphere2_subset_nonzeroSphereShell3 (subset_univ _)

lemma mapsTo_rotZ3_openSphereShell3 (θ : ℝ) :
    MapsTo (rotZ3 θ) openSphereShell3 openSphereShell3 :=
  mapsTo_rotZ3_nonzeroSphereShell3 (fun _ => mapsTo_univ _ _) θ

/-- Smooth degree-0 radial projection `q ↦ (√(q₀² + q₁² + q₂²))⁻¹ • q` onto `unitSphere2`. -/
def unitSphereProj3 (q : Vec3) : Vec3 :=
  ((Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2))⁻¹) • q

lemma unitSphereProj3_mem_unitSphere2 {q : Vec3} (hq : q ∈ openSphereShell3) :
    unitSphereProj3 q ∈ unitSphere2 := by
  have hpos : (0 : ℝ) < (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 := lt_trans (by norm_num) hq.2
  have hs_pos : 0 < Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm_q : ‖q‖ = Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change ‖unitSphereProj3 q‖ = 1
  unfold unitSphereProj3
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, hnorm_q, inv_mul_cancel₀ hs_pos.ne']

lemma unitSphereProj3_eq_self {q : Vec3} (hq : q ∈ unitSphere2) :
    unitSphereProj3 q = q := by
  unfold unitSphereProj3
  rw [unitSphere2_sq_sum hq, Real.sqrt_one, inv_one, one_smul]

lemma unitSphereProj3_rotZ3 (θ : ℝ) (q : Vec3) :
    unitSphereProj3 (rotZ3 θ q) = rotZ3 θ (unitSphereProj3 q) := by
  unfold unitSphereProj3
  rw [rotZ3_norm_sq]
  ext i
  fin_cases i <;> simp [rotZ3, mkVec3] <;> ring

lemma contDiffOn_unitSphereProj3 :
    ContDiffOn ℝ (⊤ : ℕ∞) unitSphereProj3 openSphereShell3 := by
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 => (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)
      openSphereShell3 :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).pow 2)).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn).pow 2)
  have hnz : ∀ q ∈ openSphereShell3, (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 :=
    fun _ hq => norm_sq_ne_zero_of_mem_nonzeroSphereShell3 hq
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2)) openSphereShell3 :=
    hsq.sqrt hnz
  have hsqrt_nz : ∀ q ∈ openSphereShell3,
      Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) ≠ 0 := fun q hq =>
    (Real.sqrt_pos.mpr (lt_trans (by norm_num) hq.2)).ne'
  exact (hsqrt.inv hsqrt_nz).smul contDiffOn_id

/-- Radial homogeneity: `fderiv ℝ (F ∘ unitSphereProj3) q q = 0` at every `q ∈ unitSphere2`. -/
lemma fderiv_comp_unitSphereProj3_self_eq_zero
    {F : Vec3 → ℝ} {q : Vec3} (hq : q ∈ unitSphere2) (hF : DifferentiableAt ℝ F q) :
    fderiv ℝ (fun w => F (unitSphereProj3 w)) q q = 0 := by
  have hq_sh : q ∈ openSphereShell3 := unitSphere2_subset_openSphereShell3 hq
  have hP_d : DifferentiableAt ℝ unitSphereProj3 q :=
    (contDiffOn_unitSphereProj3.contDiffAt
      (isOpen_openSphereShell3.mem_nhds hq_sh)).differentiableAt (by simp)
  have hF_d' : DifferentiableAt ℝ F (unitSphereProj3 q) := by
    rwa [unitSphereProj3_eq_self hq]
  have hγ : HasDerivAt (fun τ : ℝ => (1 + τ) • q) q (0 : ℝ) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q)
  have h0_pt : ((1 : ℝ) + 0) • q = q := by simp
  have hcomp : HasDerivAt (fun τ : ℝ => F (unitSphereProj3 ((1 + τ) • q)))
      (fderiv ℝ (fun w => F (unitSphereProj3 w)) q q) (0 : ℝ) := by
    let G : Vec3 → ℝ := fun w => F (unitSphereProj3 w)
    have hG_d : DifferentiableAt ℝ G q := hF_d'.comp q hP_d
    have hdf : HasFDerivAt G (fderiv ℝ G q) (((1 : ℝ) + 0) • q) := by
      rw [h0_pt]; exact hG_d.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := G) (f := fun τ : ℝ => (1 + τ) • q) (0 : ℝ) hdf hγ
  have hev : (fun τ : ℝ => F (unitSphereProj3 ((1 + τ) • q))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => F q := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with τ hτ
    have h1 : 0 < 1 + τ := by linarith
    have hproj : unitSphereProj3 ((1 + τ) • q) = q := by
      unfold unitSphereProj3
      have hsum : (((1 + τ) • q) 0) ^ 2 + (((1 + τ) • q) 1) ^ 2 + (((1 + τ) • q) 2) ^ 2 =
          (1 + τ) ^ 2 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination (1 + τ) ^ 2 * unitSphere2_sq_sum hq
      rw [hsum, Real.sqrt_sq h1.le, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    rw [hproj]
  have hconst : HasDerivAt (fun τ : ℝ => F (unitSphereProj3 ((1 + τ) • q))) 0 (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) (F q)).congr_of_eventuallyEq hev
  exact hcomp.unique hconst

/-- Flow Jacobian value `1`, derivative `∂Z`, and inverse derivative `-∂Z` at `h = 0`, together
with global invertibility `(jacobianMat4 (Φ h) y).det ≠ 0`. -/
lemma hasDerivAt_flow_jacobian_and_inv_zero
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦ_U : ∀ θ : ℝ, MapsTo (Φ θ) U U)
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, Φ (θ₁ + θ₂) z = Φ θ₁ (Φ θ₂ z))
    (hΦ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => Φ θ z σ) (Z z σ) 0)
    {y : Vec4} (hy : y ∈ U) :
    jacobianMat4 (Φ 0) y = 1 ∧
    (∀ h : ℝ, (jacobianMat4 (Φ h) y).det ≠ 0 ∧
      (jacobianMat4 (Φ h) y)⁻¹ = jacobianMat4 (Φ (-h)) (Φ h y)) ∧
    (∀ ρ μ : Fin 4,
      HasDerivAt (fun h => jacobianMat4 (Φ h) y ρ μ) (pderiv4 μ (fun z => Z z ρ) y) 0) ∧
    (∀ α σ : Fin 4,
      HasDerivAt (fun h => (jacobianMat4 (Φ h) y)⁻¹ α σ) (-pderiv4 σ (fun z => Z z α) y) 0) := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hJ0 : jacobianMat4 (Φ 0) y = 1 := by
    ext ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ 0 z ρ) =ᶠ[𝓝 y] fun z : Vec4 => proj z := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      rw [hproj, hΦ_zero z hz]
    change pderiv4 μ (fun z => Φ 0 z ρ) y = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ μ
    unfold pderiv4
    rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 μ)]
    fin_cases ρ <;> fin_cases μ <;> simp [basisVec4, EuclideanSpace.single]
  have hinv_all : ∀ h : ℝ, (jacobianMat4 (Φ h) y).det ≠ 0 ∧
      (jacobianMat4 (Φ h) y)⁻¹ = jacobianMat4 (Φ (-h)) (Φ h y) := by
    intro h
    have hmul := flow_jacobianMat4_mul_inv_on hOpen hΦ_sm hΦ_U hΦ_zero hΦ_add hy h
    have hdet1 : (jacobianMat4 (Φ h) y).det * (jacobianMat4 (Φ (-h)) (Φ h y)).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    have hdet_ne : (jacobianMat4 (Φ h) y).det ≠ 0 :=
      fun h0 => zero_ne_one (by rw [h0, zero_mul] at hdet1; exact hdet1)
    exact ⟨hdet_ne, Matrix.inv_eq_right_inv hmul⟩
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
      proj.contDiff.comp_contDiffOn hΦ_sm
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
    have hZ_eq : (fun z : Vec4 => Z z ρ) =ᶠ[𝓝 y]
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
  have hJinv_diff : ∀ α k : Fin 4,
      DifferentiableAt ℝ (fun h => (jacobianMat4 (Φ h) y)⁻¹ α k) 0 := by
    intro α k
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 α)
    have hproj : ∀ v : Vec4, proj v = v α := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 α) v = v α
      fin_cases α <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    let F : ℝ × Vec4 → ℝ := proj ∘ Function.uncurry Φ
    have hF_val : ∀ h z, F (h, z) = Φ h z α := fun h z => hproj (Φ h z)
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U) :=
      proj.contDiff.comp_contDiffOn hΦ_sm
    have hDF_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) ((Set.univ : Set ℝ) ×ˢ U) :=
      hF_cd.fderiv_of_isOpen hOpenP (by simp)
    let ev_k : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 k)
    have hfn : (fun h : ℝ => (jacobianMat4 (Φ h) y)⁻¹ α k) =
        fun h => ev_k (fderiv ℝ F (-h, Φ h y)) := by
      ext h
      rw [(hinv_all h).2]
      change pderiv4 k (fun z => Φ (-h) z α) (Φ h y) = _
      unfold pderiv4; simp_rw [← hF_val]
      have hd : DifferentiableAt ℝ F (-h, Φ h y) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hΦ_U h hy⟩)).differentiableAt (by simp)
      have hc := hd.hasFDerivAt.comp (Φ h y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (-h) (Φ h y))
      change (fderiv ℝ (F ∘ fun z => (-h, z)) (Φ h y)) (basisVec4 k) = _
      rw [hc.fderiv]; rfl
    rw [hfn]
    have hγ_d : DifferentiableAt ℝ (fun h : ℝ => (-h, Φ h y)) 0 := by
      have hΦy_d : DifferentiableAt ℝ (fun h : ℝ => Φ h y) 0 := by
        have hsum : HasDerivAt (fun h => ∑ s : Fin 4, (Φ h y s) • basisVec4 s)
            (∑ s : Fin 4, (Z y s) • basisVec4 s) 0 := by
          simpa [Finset.sum_fn] using HasDerivAt.sum
            (fun s (_ : s ∈ (univ : Finset (Fin 4))) => (hΦ_gen y hy s).smul_const (basisVec4 s))
        exact (by simpa [← vec4_eq_sum_basis] using hsum : HasDerivAt (fun h => Φ h y) (Z y) 0).differentiableAt
      exact differentiableAt_id.neg.prodMk hΦy_d
    have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) (-0, Φ 0 y) := by
      rw [neg_zero, hΦ_zero y hy]
      exact (hDF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)).differentiableAt (by simp)
    exact ev_k.differentiableAt.comp 0 (hDF_d.comp 0 hγ_d)
  refine ⟨hJ0, hinv_all, hJ_deriv0, fun α σ => ?_⟩
  let d_inv : Fin 4 → ℝ := fun k => deriv (fun h => (jacobianMat4 (Φ h) y)⁻¹ α k) 0
  have hd_inv : ∀ k : Fin 4,
      HasDerivAt (fun h => (jacobianMat4 (Φ h) y)⁻¹ α k) (d_inv k) 0 :=
    fun k => (hJinv_diff α k).hasDerivAt
  have hprod : HasDerivAt
      (fun h => ∑ k : Fin 4, (jacobianMat4 (Φ h) y)⁻¹ α k * jacobianMat4 (Φ h) y k σ)
      (∑ k : Fin 4, (d_inv k * jacobianMat4 (Φ 0) y k σ +
        (jacobianMat4 (Φ 0) y)⁻¹ α k * pderiv4 σ (fun z => Z z k) y)) 0 := by
    simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun k _ =>
      (hd_inv k).mul (hJ_deriv0 k σ)
  have hconst_fn : (fun h => ∑ k : Fin 4, (jacobianMat4 (Φ h) y)⁻¹ α k * jacobianMat4 (Φ h) y k σ) =
      fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) α σ := by
    ext h
    have hunit : IsUnit (jacobianMat4 (Φ h) y).det := isUnit_iff_ne_zero.mpr (hinv_all h).1
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (jacobianMat4 (Φ h) y) hunit) α) σ
    rwa [Matrix.mul_apply] at hm
  rw [hconst_fn] at hprod
  have h0_eq : (∑ k : Fin 4, (d_inv k * jacobianMat4 (Φ 0) y k σ +
      (jacobianMat4 (Φ 0) y)⁻¹ α k * pderiv4 σ (fun z => Z z k) y)) = 0 :=
    hprod.unique (hasDerivAt_const 0 _)
  rw [hJ0, inv_one] at h0_eq
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h0_eq
  have hd_val : d_inv σ = -pderiv4 σ (fun z => Z z α) y := by linarith
  rw [← hd_val]
  exact hd_inv σ

/-- Derivative at `h = 0` of the `(1, 3)` pullback of `riemann4 g` along any smooth flow `Φ`
generated by `Z` equals `lieDerivRiemann4 Z g`. -/
theorem hasDerivAt_pullback13_riemann4_zero
    {g : Sym2Field4} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦ_U : ∀ θ : ℝ, MapsTo (Φ θ) U U)
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, Φ (θ₁ + θ₂) z = Φ θ₁ (Φ θ₂ z))
    (hΦ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => Φ θ z σ) (Z z σ) 0)
    {y : Vec4} (hy : y ∈ U) (a b c d : Fin 4) :
    HasDerivAt
      (fun h => ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (jacobianMat4 (Φ h) y)⁻¹ a σ * riemann4 g (Φ h y) σ ρ μ ν *
          jacobianMat4 (Φ h) y ρ b * jacobianMat4 (Φ h) y μ c * jacobianMat4 (Φ h) y ν d)
      (lieDerivRiemann4 Z g y a b c d) 0 := by
  rcases hasDerivAt_flow_jacobian_and_inv_zero hOpen hΦ_sm hΦ_U hΦ_zero hΦ_add hΦ_gen hy with
    ⟨hJ0, _, hJd, hJinv_d⟩
  have hΓ_sm : ∀ s p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s p q) U :=
    fun s p q => contDiffOn_christoffel4 hOpen hg hdet s p q
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hΦ_vec : HasDerivAt (fun h => Φ h y) (Z y) 0 := by
    have hsum : HasDerivAt (fun h => ∑ s : Fin 4, (Φ h y s) • basisVec4 s)
        (∑ s : Fin 4, (Z y s) • basisVec4 s) 0 := by
      simpa [Finset.sum_fn] using HasDerivAt.sum
        (fun s (_ : s ∈ (univ : Finset (Fin 4))) => (hΦ_gen y hy s).smul_const (basisVec4 s))
    simpa [← vec4_eq_sum_basis] using hsum
  have hR_d : ∀ σ ρ μ ν : Fin 4,
      HasDerivAt (fun h => riemann4 g (Φ h y) σ ρ μ ν)
        (∑ α : Fin 4, Z y α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) y) 0 := by
    intro σ ρ μ ν
    have hd : DifferentiableAt ℝ (fun z => riemann4 g z σ ρ μ ν) (Φ 0 y) := by
      rw [hΦ_zero y hy]
      exact ((hR_sm σ ρ μ ν).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt 0 hΦ_vec
    rw [hΦ_zero y hy] at hc
    have hlin : fderiv ℝ (fun z => riemann4 g z σ ρ μ ν) y (Z y) =
        ∑ α : Fin 4, Z y α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) y := by
      conv_lhs => rw [vec4_eq_sum_basis (Z y)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
    rwa [hlin] at hc
  let D_term : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun σ ρ μ ν =>
    (((((-pderiv4 σ (fun z => Z z a) y) * riemann4 g (Φ 0 y) σ ρ μ ν +
        (jacobianMat4 (Φ 0) y)⁻¹ a σ *
          (∑ α : Fin 4, Z y α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) y)) *
          jacobianMat4 (Φ 0) y ρ b +
        ((jacobianMat4 (Φ 0) y)⁻¹ a σ * riemann4 g (Φ 0 y) σ ρ μ ν) *
          pderiv4 b (fun z => Z z ρ) y) *
        jacobianMat4 (Φ 0) y μ c +
        (((jacobianMat4 (Φ 0) y)⁻¹ a σ * riemann4 g (Φ 0 y) σ ρ μ ν *
          jacobianMat4 (Φ 0) y ρ b) * pderiv4 c (fun z => Z z μ) y)) *
      jacobianMat4 (Φ 0) y ν d +
      ((jacobianMat4 (Φ 0) y)⁻¹ a σ * riemann4 g (Φ 0 y) σ ρ μ ν *
        jacobianMat4 (Φ 0) y ρ b * jacobianMat4 (Φ 0) y μ c) *
        pderiv4 d (fun z => Z z ν) y)
  have hterm : ∀ σ ρ μ ν : Fin 4,
      HasDerivAt
        (fun h => (jacobianMat4 (Φ h) y)⁻¹ a σ * riemann4 g (Φ h y) σ ρ μ ν *
          jacobianMat4 (Φ h) y ρ b * jacobianMat4 (Φ h) y μ c * jacobianMat4 (Φ h) y ν d)
        (D_term σ ρ μ ν) 0 :=
    fun σ ρ μ ν =>
      ((((hJinv_d a σ).mul (hR_d σ ρ μ ν)).mul (hJd ρ b)).mul (hJd μ c)).mul (hJd ν d)
  have hsum : HasDerivAt
      (fun h => ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (jacobianMat4 (Φ h) y)⁻¹ a σ * riemann4 g (Φ h y) σ ρ μ ν *
          jacobianMat4 (Φ h) y ρ b * jacobianMat4 (Φ h) y μ c * jacobianMat4 (Φ h) y ν d)
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, D_term σ ρ μ ν) 0 := by
    have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun σ _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ρ _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun μ _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ν _ =>
            hterm σ ρ μ ν
    simpa [Finset.sum_fn] using hs
  suffices heq : (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, D_term σ ρ μ ν) =
      lieDerivRiemann4 Z g y a b c d by
    rwa [← heq]
  dsimp only [D_term]
  have hmat1_inv : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have hJ0_ap : ∀ i j : Fin 4, jacobianMat4 (Φ 0) y i j = if i = j then 1 else 0 :=
    fun i j => by rw [hJ0, Matrix.one_apply]
  have hJ0i_ap : ∀ i j : Fin 4, (jacobianMat4 (Φ 0) y)⁻¹ i j = if i = j then 1 else 0 :=
    fun i j => by rw [hJ0, hmat1_inv, Matrix.one_apply]
  simp_rw [hJ0_ap, hJ0i_ap, hΦ_zero y hy]
  have hexp : ∀ σ ρ μ ν : Fin 4,
      ((((-pderiv4 σ (fun z => Z z a) y) * riemann4 g y σ ρ μ ν +
          (if a = σ then (1 : ℝ) else 0) *
            (∑ α : Fin 4, Z y α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) y)) *
            (if ρ = b then (1 : ℝ) else 0) +
          ((if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν) *
            pderiv4 b (fun z => Z z ρ) y) *
          (if μ = c then (1 : ℝ) else 0) +
          (((if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν *
            (if ρ = b then (1 : ℝ) else 0)) * pderiv4 c (fun z => Z z μ) y)) *
        (if ν = d then (1 : ℝ) else 0) +
        ((if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν *
          (if ρ = b then (1 : ℝ) else 0) * (if μ = c then (1 : ℝ) else 0)) *
          pderiv4 d (fun z => Z z ν) y =
      (-pderiv4 σ (fun z => Z z a) y * riemann4 g y σ ρ μ ν) *
          (if ρ = b then (1 : ℝ) else 0) * (if μ = c then (1 : ℝ) else 0) *
          (if ν = d then (1 : ℝ) else 0) +
        (if a = σ then (1 : ℝ) else 0) *
          (∑ α : Fin 4, Z y α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) y) *
          (if ρ = b then (1 : ℝ) else 0) * (if μ = c then (1 : ℝ) else 0) *
          (if ν = d then (1 : ℝ) else 0) +
        (if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν *
          pderiv4 b (fun z => Z z ρ) y * (if μ = c then (1 : ℝ) else 0) *
          (if ν = d then (1 : ℝ) else 0) +
        (if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν *
          (if ρ = b then (1 : ℝ) else 0) * pderiv4 c (fun z => Z z μ) y *
          (if ν = d then (1 : ℝ) else 0) +
        (if a = σ then (1 : ℝ) else 0) * riemann4 g y σ ρ μ ν *
          (if ρ = b then (1 : ℝ) else 0) * (if μ = c then (1 : ℝ) else 0) *
          pderiv4 d (fun z => Z z ν) y := fun _ _ _ _ => by ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  unfold lieDerivRiemann4
  have h1 : (∑ x : Fin 4, -pderiv4 x (fun z => Z z a) y * riemann4 g y x b c d) =
      -(∑ x : Fin 4, riemann4 g y x b c d * pderiv4 x (fun z => Z z a) y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  ring

/-- Stationary Killing flow `ΦT s` preserves `lieDerivMetric4 Z g`:
`pullbackSym2_4 (ΦT s) (lieDerivMetric4 Z g) y = lieDerivMetric4 Z g y`. -/
theorem pullbackSym2_4_flowT_lieDerivMetric4_eq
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
    (s : ℝ) {y : Vec4} (hy : y ∈ U) (p q : Fin 4) :
    pullbackSym2_4 (ΦT s) (lieDerivMetric4 Z g) y p q = lieDerivMetric4 Z g y p q := by
  have hIsoT : ∀ t : ℝ, ∀ w ∈ U, pullbackSym2_4 (ΦT t) g w = g w :=
    pullbackSym2_4_eq_of_isKillingField4 hOpen hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hg_diff hKillT
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦT_d : ∀ t : ℝ, ∀ {w : Vec4}, w ∈ U → DifferentiableAt ℝ (ΦT t) w := fun t {w} hw =>
    ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hw⟩)).differentiableAt (by simp)).comp w
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t w).differentiableAt
  have hΦZ_d : ∀ θ : ℝ, ∀ {w : Vec4}, w ∈ U → DifferentiableAt ℝ (ΦZ θ) w := fun θ {w} hw =>
    ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hw⟩)).differentiableAt (by simp)).comp w
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ w).differentiableAt
  have hys : ΦT s y ∈ U := hΦT_U s hy
  have hconj : ∀ θ : ℝ,
      ((jacobianMat4 (ΦT s) y).transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s y) *
        jacobianMat4 (ΦT s) y) p q = pullbackSym2_4 (ΦZ θ) g y p q := by
    intro θ
    have h1 : (jacobianMat4 (ΦT s) y).transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s y) *
        jacobianMat4 (ΦT s) y = pullbackSym2_4 (ΦZ θ ∘ ΦT s) g y := by
      unfold pullbackSym2_4
      rw [jacobianMat4_comp (hΦZ_d θ hys) (hΦT_d s hy), Matrix.transpose_mul]
      simp only [Matrix.mul_assoc, Function.comp]
    have hev : (ΦZ θ ∘ ΦT s) =ᶠ[𝓝 y] (ΦT s ∘ ΦZ θ) := by
      filter_upwards [hOpen.mem_nhds hy] with w hw; exact (hFlows s θ w hw).symm
    have hJ_eq : jacobianMat4 (ΦZ θ ∘ ΦT s) y = jacobianMat4 (ΦT s ∘ ΦZ θ) y := by
      ext m a
      change fderiv ℝ (fun w => (ΦZ θ ∘ ΦT s) w m) y (basisVec4 a) =
        fderiv ℝ (fun w => (ΦT s ∘ ΦZ θ) w m) y (basisVec4 a)
      have hev_m : (fun w => (ΦZ θ ∘ ΦT s) w m) =ᶠ[𝓝 y] fun w => (ΦT s ∘ ΦZ θ) w m :=
        hev.mono fun _ hw => congr_arg (fun v : Vec4 => v m) hw
      rw [hev_m.fderiv_eq]
    have h2 : pullbackSym2_4 (ΦZ θ ∘ ΦT s) g y = pullbackSym2_4 (ΦT s ∘ ΦZ θ) g y := by
      unfold pullbackSym2_4; rw [hJ_eq]; simp [Function.comp, hFlows s θ y hy]
    have h3 : pullbackSym2_4 (ΦT s ∘ ΦZ θ) g y = pullbackSym2_4 (ΦZ θ) g y := by
      unfold pullbackSym2_4
      rw [jacobianMat4_comp (hΦT_d s (hΦZ_U θ hy)) (hΦZ_d θ hy), Matrix.transpose_mul]
      have hiso := hIsoT s (ΦZ θ y) (hΦZ_U θ hy)
      unfold pullbackSym2_4 at hiso
      calc ((jacobianMat4 (ΦZ θ) y).transpose * (jacobianMat4 (ΦT s) (ΦZ θ y)).transpose) *
            g ((ΦT s ∘ ΦZ θ) y) * (jacobianMat4 (ΦT s) (ΦZ θ y) * jacobianMat4 (ΦZ θ) y)
          = (jacobianMat4 (ΦZ θ) y).transpose *
              ((jacobianMat4 (ΦT s) (ΦZ θ y)).transpose * g (ΦT s (ΦZ θ y)) *
                jacobianMat4 (ΦT s) (ΦZ θ y)) * jacobianMat4 (ΦZ θ) y := by
            simp only [Function.comp, Matrix.mul_assoc]
        _ = pullbackSym2_4 (ΦZ θ) g y := by rw [hiso]; rfl
    rw [h1, h2, h3]
  have hd_rhs := hasDerivAt_pullbackSym2_4_zero hOpen hΦZ_sm hΦZ_zero hΦZ_gen hg_diff hy p q
  let J := jacobianMat4 (ΦT s) y
  have hd_lhs : HasDerivAt
      (fun θ => (J.transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s y) * J) p q)
      (pullbackSym2_4 (ΦT s) (lieDerivMetric4 Z g) y p q) 0 := by
    have hrew : ∀ Q : Fin 4 → Fin 4 → ℝ,
        (J.transpose * Matrix.of Q * J) p q =
          ∑ ρ : Fin 4, ∑ τ : Fin 4, J ρ p * Q ρ τ * J τ q := fun Q => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hfn : (fun θ => (J.transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s y) * J) p q) =
        fun θ => ∑ ρ : Fin 4, ∑ τ : Fin 4, J ρ p * pullbackSym2_4 (ΦZ θ) g (ΦT s y) ρ τ * J τ q :=
      funext fun θ => hrew (pullbackSym2_4 (ΦZ θ) g (ΦT s y))
    have htgt : pullbackSym2_4 (ΦT s) (lieDerivMetric4 Z g) y p q =
        ∑ ρ : Fin 4, ∑ τ : Fin 4, J ρ p * lieDerivMetric4 Z g (ΦT s y) ρ τ * J τ q :=
      hrew (lieDerivMetric4 Z g (ΦT s y))
    rw [hfn, htgt]
    simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ρ _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun τ _ =>
        (((hasDerivAt_pullbackSym2_4_zero hOpen hΦZ_sm hΦZ_zero hΦZ_gen hg_diff hys ρ τ).const_mul
          (J ρ p)).mul_const (J τ q))
  have hfn_eq : (fun θ => (J.transpose * pullbackSym2_4 (ΦZ θ) g (ΦT s y) * J) p q) =
      fun θ => pullbackSym2_4 (ΦZ θ) g y p q := funext hconj
  rw [hfn_eq] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-- Stationary Killing flow `ΦT s` preserves `lieDerivRiemann4 Z g`. -/
theorem pullback13_flowT_lieDerivRiemann4_eq
    {g : Sym2Field4} {T Z : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hKillT : IsKillingField4 T g U)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (s : ℝ) {y : Vec4} (hy : y ∈ U) (a b c d : Fin 4) :
    let J := jacobianMat4 (ΦT s) y
    (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      J⁻¹ a σ * lieDerivRiemann4 Z g (ΦT s y) σ ρ μ ν * J ρ b * J μ c * J ν d) =
    lieDerivRiemann4 Z g y a b c d := by
  intro J
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U :=
    fun μ ν => (hg μ ν).differentiableOn (by simp)
  have hIsoT : ∀ t : ℝ, ∀ w ∈ U, pullbackSym2_4 (ΦT t) g w = g w :=
    pullbackSym2_4_eq_of_isKillingField4 hOpen hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hg_diff hKillT
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦT_cd : ∀ t : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ΦT t) U := fun t =>
    hΦT_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨trivial, hw⟩
  have hΦZ_cd : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (ΦZ θ) U := fun θ =>
    hΦZ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨trivial, hw⟩
  have hJT_inv_all : ∀ {w : Vec4}, w ∈ U → _ := fun {w} hw =>
    hasDerivAt_flow_jacobian_and_inv_zero hOpen hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hw
  have hJZ_inv_all : ∀ {w : Vec4}, w ∈ U → _ := fun {w} hw =>
    hasDerivAt_flow_jacobian_and_inv_zero hOpen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hw
  have hys : ΦT s y ∈ U := hΦT_U s hy
  have hR_iso : ∀ t : ℝ, ∀ w ∈ U, ∀ e p q r : Fin 4,
      riemann4 g w e p q r =
        ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (jacobianMat4 (ΦT t) w)⁻¹ e σ * riemann4 g (ΦT t w) σ ρ μ ν *
            jacobianMat4 (ΦT t) w ρ p * jacobianMat4 (ΦT t) w μ q * jacobianMat4 (ΦT t) w ν r := by
    intro t w hw e p q r
    have hpb_eq : pullbackSym2_4 (ΦT t) g =ᶠ[𝓝 w] g :=
      Filter.eventually_of_mem (hOpen.mem_nhds hw) fun u hu => hIsoT t u hu
    have hR_congr : riemann4 (pullbackSym2_4 (ΦT t) g) w e p q r = riemann4 g w e p q r := by
      have hΓ_ev : ∀ s₁ a₁ b₁, (fun u => christoffel4 (pullbackSym2_4 (ΦT t) g) u s₁ a₁ b₁) =ᶠ[𝓝 w]
          fun u => christoffel4 g u s₁ a₁ b₁ := by
        intro s₁ a₁ b₁
        have hp_ev : ∀ μ ν α,
            pderiv4 α (fun u => pullbackSym2_4 (ΦT t) g u μ ν) =ᶠ[𝓝 w]
            pderiv4 α (fun u => g u μ ν) := by
          intro μ ν α
          filter_upwards [hOpen.mem_nhds hw] with u hu
          have hev_u : (fun v => pullbackSym2_4 (ΦT t) g v μ ν) =ᶠ[𝓝 u] fun v => g v μ ν :=
            Filter.eventually_of_mem (hOpen.mem_nhds hu) fun v hv =>
              congr_fun (congr_fun (hIsoT t v hv) μ) ν
          unfold pderiv4; rw [hev_u.fderiv_eq]
        filter_upwards [hOpen.mem_nhds hw,
          Filter.eventually_all.mpr fun μ => Filter.eventually_all.mpr fun ν =>
            Filter.eventually_all.mpr fun α => hp_ev μ ν α] with u hu hpu
        unfold christoffel4
        rw [hIsoT t u hu]
        simp_rw [hpu]
      unfold riemann4
      have hpΓ1 : pderiv4 q (fun u => christoffel4 (pullbackSym2_4 (ΦT t) g) u e r p) w =
          pderiv4 q (fun u => christoffel4 g u e r p) w := by
        unfold pderiv4; rw [(hΓ_ev e r p).fderiv_eq]
      have hpΓ2 : pderiv4 r (fun u => christoffel4 (pullbackSym2_4 (ΦT t) g) u e q p) w =
          pderiv4 r (fun u => christoffel4 g u e q p) w := by
        unfold pderiv4; rw [(hΓ_ev e q p).fderiv_eq]
      rw [hpΓ1, hpΓ2]
      have hself : ∀ s₁ a₁ b₁, christoffel4 (pullbackSym2_4 (ΦT t) g) w s₁ a₁ b₁ =
          christoffel4 g w s₁ a₁ b₁ := fun s₁ a₁ b₁ => (hΓ_ev s₁ a₁ b₁).self_of_nhds
      simp_rw [hself]
    rw [← hR_congr]
    exact riemann4_pullbackSym2_4_eq hOpen hOpen (hΦT_cd t) (hΦT_U t) hg hSymm hdet hw
      ((hJT_inv_all hw).2.1 t).1 e p q r
  have hconj : ∀ θ : ℝ,
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ a σ *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (jacobianMat4 (ΦZ θ) (ΦT s y))⁻¹ σ α * riemann4 g (ΦZ θ (ΦT s y)) α β γ δ *
              jacobianMat4 (ΦZ θ) (ΦT s y) β ρ * jacobianMat4 (ΦZ θ) (ΦT s y) γ μ *
              jacobianMat4 (ΦZ θ) (ΦT s y) δ ν) *
          J ρ b * J μ c * J ν d) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        (jacobianMat4 (ΦZ θ) y)⁻¹ a α * riemann4 g (ΦZ θ y) α β γ δ *
          jacobianMat4 (ΦZ θ) y β b * jacobianMat4 (ΦZ θ) y γ c * jacobianMat4 (ΦZ θ) y δ d) := by
    intro θ
    have h1 := riemann4_pullbackSym2_4_eq hOpen hOpen (hΦZ_cd θ) (hΦZ_U θ) hg hSymm hdet hys
      ((hJZ_inv_all hys).2.1 θ).1
    have h2 := riemann4_pullbackSym2_4_eq hOpen hOpen (hΦZ_cd θ) (hΦZ_U θ) hg hSymm hdet hy
      ((hJZ_inv_all hy).2.1 θ).1
    simp_rw [← h1, ← h2]
    -- Show pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) = pullbackSym2_4 (ΦZ θ) g on U
    have hpb_comm : ∀ w ∈ U,
        pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) w = pullbackSym2_4 (ΦZ θ) g w := by
      intro w hw
      ext p q
      have hΦT_dw : ∀ t : ℝ, ∀ {u : Vec4}, u ∈ U → DifferentiableAt ℝ (ΦT t) u := fun t {u} hu =>
        ((hΦT_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hu⟩)).differentiableAt (by simp)).comp u
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u).differentiableAt
      have hΦZ_dw : ∀ τ : ℝ, ∀ {u : Vec4}, u ∈ U → DifferentiableAt ℝ (ΦZ τ) u := fun τ {u} hu =>
        ((hΦZ_sm.contDiffAt (hOpenP.mem_nhds ⟨trivial, hu⟩)).differentiableAt (by simp)).comp u
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) τ u).differentiableAt
      have hc1 : pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) w =
          pullbackSym2_4 (ΦZ θ ∘ ΦT s) g w := by
        unfold pullbackSym2_4
        rw [jacobianMat4_comp (hΦZ_dw θ (hΦT_U s hw)) (hΦT_dw s hw), Matrix.transpose_mul]
        simp only [Matrix.mul_assoc, Function.comp]
      have hev : (ΦZ θ ∘ ΦT s) =ᶠ[𝓝 w] (ΦT s ∘ ΦZ θ) := by
        filter_upwards [hOpen.mem_nhds hw] with u hu; exact (hFlows s θ u hu).symm
      have hJ_eq : jacobianMat4 (ΦZ θ ∘ ΦT s) w = jacobianMat4 (ΦT s ∘ ΦZ θ) w := by
        ext m k
        change fderiv ℝ (fun u => (ΦZ θ ∘ ΦT s) u m) w (basisVec4 k) =
          fderiv ℝ (fun u => (ΦT s ∘ ΦZ θ) u m) w (basisVec4 k)
        have hev_m : (fun u => (ΦZ θ ∘ ΦT s) u m) =ᶠ[𝓝 w] fun u => (ΦT s ∘ ΦZ θ) u m :=
          hev.mono fun _ hu => congr_arg (fun v : Vec4 => v m) hu
        rw [hev_m.fderiv_eq]
      have hc2 : pullbackSym2_4 (ΦZ θ ∘ ΦT s) g w = pullbackSym2_4 (ΦT s ∘ ΦZ θ) g w := by
        unfold pullbackSym2_4; rw [hJ_eq]; simp [Function.comp, hFlows s θ w hw]
      have hc3 : pullbackSym2_4 (ΦT s ∘ ΦZ θ) g w = pullbackSym2_4 (ΦZ θ) g w := by
        unfold pullbackSym2_4
        rw [jacobianMat4_comp (hΦT_dw s (hΦZ_U θ hw)) (hΦZ_dw θ hw), Matrix.transpose_mul]
        have hiso := hIsoT s (ΦZ θ w) (hΦZ_U θ hw)
        unfold pullbackSym2_4 at hiso
        calc ((jacobianMat4 (ΦZ θ) w).transpose * (jacobianMat4 (ΦT s) (ΦZ θ w)).transpose) *
              g ((ΦT s ∘ ΦZ θ) w) * (jacobianMat4 (ΦT s) (ΦZ θ w) * jacobianMat4 (ΦZ θ) w)
            = (jacobianMat4 (ΦZ θ) w).transpose *
                ((jacobianMat4 (ΦT s) (ΦZ θ w)).transpose * g (ΦT s (ΦZ θ w)) *
                  jacobianMat4 (ΦT s) (ΦZ θ w)) * jacobianMat4 (ΦZ θ) w := by
              simp only [Function.comp, Matrix.mul_assoc]
          _ = pullbackSym2_4 (ΦZ θ) g w := by rw [hiso]; rfl
      rw [hc1, hc2, hc3]
    have hgZ_sm : ∀ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackSym2_4 (ΦZ θ) g w μ ν) U := by
      intro μ ν
      have hfn : (fun w => pullbackSym2_4 (ΦZ θ) g w μ ν) =
          fun w => ∑ p : Fin 4, ∑ q : Fin 4,
            jacobianMat4 (ΦZ θ) w p μ * g (ΦZ θ w) p q * jacobianMat4 (ΦZ θ) w q ν := by
        ext w; unfold pullbackSym2_4
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hfn]
      have hJ_sm := contDiffOn_jacobianMat4 hOpen (hΦZ_cd θ)
      exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
        ((hJ_sm p μ).mul ((hg p q).comp (hΦZ_cd θ) (hΦZ_U θ))).mul (hJ_sm q ν)
    have hgZ_symm : ∀ w ∈ U, (pullbackSym2_4 (ΦZ θ) g w).IsSymm := fun w hw =>
      (pullbackSym2_4_symm_and_det_and_inv (hSymm _ (hΦZ_U θ hw)) (hdet _ (hΦZ_U θ hw))
        ((hJZ_inv_all hw).2.1 θ).1).1
    have hgZ_det : ∀ w ∈ U, (pullbackSym2_4 (ΦZ θ) g w).det ≠ 0 := fun w hw =>
      (pullbackSym2_4_symm_and_det_and_inv (hSymm _ (hΦZ_U θ hw)) (hdet _ (hΦZ_U θ hw))
        ((hJZ_inv_all hw).2.1 θ).1).2.1
    have hR_pb := riemann4_pullbackSym2_4_eq hOpen hOpen (hΦT_cd s) (hΦT_U s)
      hgZ_sm hgZ_symm hgZ_det hy ((hJT_inv_all hy).2.1 s).1 a b c d
    dsimp only [J]
    rw [← hR_pb]
    -- riemann4 depends only on nhds y, where pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) = pullbackSym2_4 (ΦZ θ) g
    have hΓ_ev : ∀ s₁ a₁ b₁,
        (fun u => christoffel4 (pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g)) u s₁ a₁ b₁) =ᶠ[𝓝 y]
        fun u => christoffel4 (pullbackSym2_4 (ΦZ θ) g) u s₁ a₁ b₁ := by
      intro s₁ a₁ b₁
      have hp_ev : ∀ μ ν α,
          pderiv4 α (fun u => pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) u μ ν) =ᶠ[𝓝 y]
          pderiv4 α (fun u => pullbackSym2_4 (ΦZ θ) g u μ ν) := by
        intro μ ν α
        filter_upwards [hOpen.mem_nhds hy] with u hu
        have hev_u :
            (fun v => pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g) v μ ν) =ᶠ[𝓝 u]
            fun v => pullbackSym2_4 (ΦZ θ) g v μ ν :=
          Filter.eventually_of_mem (hOpen.mem_nhds hu) fun v hv =>
            congr_fun (congr_fun (hpb_comm v hv) μ) ν
        unfold pderiv4; rw [hev_u.fderiv_eq]
      filter_upwards [hOpen.mem_nhds hy,
        Filter.eventually_all.mpr fun μ => Filter.eventually_all.mpr fun ν =>
          Filter.eventually_all.mpr fun α => hp_ev μ ν α] with u hu hpu
      unfold christoffel4
      rw [hpb_comm u hu]
      simp_rw [hpu]
    unfold riemann4
    have hpΓ1 : pderiv4 c
        (fun u => christoffel4 (pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g)) u a d b) y =
        pderiv4 c (fun u => christoffel4 (pullbackSym2_4 (ΦZ θ) g) u a d b) y := by
      unfold pderiv4; rw [(hΓ_ev a d b).fderiv_eq]
    have hpΓ2 : pderiv4 d
        (fun u => christoffel4 (pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g)) u a c b) y =
        pderiv4 d (fun u => christoffel4 (pullbackSym2_4 (ΦZ θ) g) u a c b) y := by
      unfold pderiv4; rw [(hΓ_ev a c b).fderiv_eq]
    rw [hpΓ1, hpΓ2]
    have hself : ∀ s₁ a₁ b₁,
        christoffel4 (pullbackSym2_4 (ΦT s) (pullbackSym2_4 (ΦZ θ) g)) y s₁ a₁ b₁ =
        christoffel4 (pullbackSym2_4 (ΦZ θ) g) y s₁ a₁ b₁ :=
      fun s₁ a₁ b₁ => (hΓ_ev s₁ a₁ b₁).self_of_nhds
    simp_rw [hself]
  have hd_rhs := hasDerivAt_pullback13_riemann4_zero hOpen hg hdet hΦZ_sm hΦZ_U hΦZ_zero
    hΦZ_add hΦZ_gen hy a b c d
  have hd_lhs : HasDerivAt
      (fun θ => ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ a σ *
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (jacobianMat4 (ΦZ θ) (ΦT s y))⁻¹ σ α * riemann4 g (ΦZ θ (ΦT s y)) α β γ δ *
              jacobianMat4 (ΦZ θ) (ΦT s y) β ρ * jacobianMat4 (ΦZ θ) (ΦT s y) γ μ *
              jacobianMat4 (ΦZ θ) (ΦT s y) δ ν) *
          J ρ b * J μ c * J ν d)
      (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        J⁻¹ a σ * lieDerivRiemann4 Z g (ΦT s y) σ ρ μ ν * J ρ b * J μ c * J ν d) 0 := by
    simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun σ _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ρ _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun μ _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun ν _ =>
            (((((hasDerivAt_pullback13_riemann4_zero hOpen hg hdet hΦZ_sm hΦZ_U hΦZ_zero
              hΦZ_add hΦZ_gen hys σ ρ μ ν).const_mul (J⁻¹ a σ)).mul_const (J ρ b)).mul_const
              (J μ c)).mul_const (J ν d))
  rw [funext hconj] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-! ### Part 3B: Phase-Rotated Boosted-Frame Tensor Algebra, `S¹`-Orbit Weyl Bound, and `ΦT`-Invariance -/

/-- `(1, 1)` tensor evaluation in a frame `(E, E_inv)`: `(E_inv * M * E)_{A B}`. -/
def tensorFrame11 (E E_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) : ℝ :=
  ∑ σ : Fin 4, ∑ b : Fin 4, E_inv A σ * M σ b * E b B

/-- `(1, 2)` tensor evaluation in a frame `(E, E_inv)`. -/
def tensorFrame12 (E E_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) : ℝ :=
  ∑ σ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, E_inv A σ * S σ b c * E b B * E c C

/-- `(1, 3)` tensor evaluation in a frame `(E, E_inv)`. -/
def tensorFrame13 (E E_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) : ℝ :=
  ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    E_inv A σ * T σ ρ μ ν * E ρ B * E μ C * E ν D

/-- `(1, 4)` covariant-derivative-style `(c, σ, ρ, μ, ν)` evaluation in a frame `(E, E_inv)`:
first lower index `F` contracts `c`, upper index `A` contracts `σ`, lower `B, C, D` contract `ρ, μ, ν`. -/
def tensorFrameCov13 (E E_inv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (F A B C D : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    E α F * E_inv A σ * T α σ ρ μ ν * E ρ B * E μ C * E ν D

lemma collarPhaseFrame_two_pi
    (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) (ψ : ℝ) :
    collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ + 2 * Real.pi) =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ ∧
    collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ + 2 * Real.pi) =
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
  have hr3 : rotZ3 (ψ + 2 * Real.pi) q = rotZ3 ψ q := by
    rw [add_comm, rotZ3_add, rotZ3_two_pi]
  have hm1 : rotZMat4 (ψ + 2 * Real.pi) = rotZMat4 ψ := by
    rw [rotZMat4_add, rotZMat4_two_pi, Matrix.mul_one]
  have hm2 : rotZMat4 (-(ψ + 2 * Real.pi)) = rotZMat4 (-ψ) := by
    rw [show -(ψ + 2 * Real.pi) = -ψ + (-(2 * Real.pi)) by ring, rotZMat4_add]
    have hneg2pi : rotZMat4 (-(2 * Real.pi)) = 1 := by
      rw [← rotZMat4_transpose, rotZMat4_two_pi, Matrix.transpose_one]
    rw [hneg2pi, Matrix.mul_one]
  exact ⟨by unfold collarPhaseFrameMat4; rw [hr3, hm1],
         by unfold collarPhaseFrameInvMat4; rw [hr3, hm2]⟩

/-- `ΦZ`-flow shift law for `collarPhaseFrameMat4` and `collarPhaseFrameInvMat4`:
`E(r, q, ψ₀ + θ) = J_{ΦZ θ}(ΦZ ψ₀ (Ψ₀ r q)) * E(r, q, ψ₀)` and
`E_inv(r, q, ψ₀ + θ) = E_inv(r, q, ψ₀) * (J_{ΦZ θ}(ΦZ ψ₀ (Ψ₀ r q)))⁻¹`. -/
lemma collarPhaseFrame_shift_psi
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) (hr_ne : r ≠ 0)
    {q : Vec3} (hq : q ∈ O_S2) (hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : ∀ α : ℝ, (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q)).det ≠ 0)
    (ψ₀ θ : ℝ) :
    let x₀ := ΦZ ψ₀ (Ψ₀ r q)
    collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) =
      jacobianMat4 (ΦZ θ) x₀ * collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀ ∧
    collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) =
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀ * (jacobianMat4 (ΦZ θ) x₀)⁻¹ := by
  intro x₀
  have hq0 : rotZ3 ψ₀ q ∈ O_S2 := hrot_O ψ₀ hq
  have hx₀_eq : x₀ = Ψ₀ r (rotZ3 ψ₀ q) := hΨ₀_eq ψ₀ r hr q hq
  have hx₀_U : x₀ ∈ U := hΦZ_U ψ₀ (hΨ₀_U r hr q hq)
  have heq_E : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) =
      jacobianMat4 (ΦZ θ) x₀ * collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀ := by
    unfold collarPhaseFrameMat4
    rw [show ψ₀ + θ = θ + ψ₀ by ring, rotZ3_add, rotZMat4_add, ← Matrix.mul_assoc,
        ← boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_O ha₀ hr₀
          hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
          hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O θ hr hq0,
        ← hx₀_eq, Matrix.mul_assoc]
  refine ⟨heq_E, ?_⟩
  have hmul1 := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) (ψ₀ + θ) hr_ne hq_nsq (hdet (ψ₀ + θ))).1
  have hmul0 := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) ψ₀ hr_ne hq_nsq (hdet ψ₀)).2
  have hJZ_det := ((hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦZ_sm hΦZ_U hΦZ_zero
    hΦZ_add hΦZ_gen hx₀_U).2.1 θ).1
  have hJZ_unit : IsUnit (jacobianMat4 (ΦZ θ) x₀).det := isUnit_iff_ne_zero.mpr hJZ_det
  let E_sum := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ)
  let Ei_sum := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ)
  let E0 := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
  let Ei0 := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
  let JZ := jacobianMat4 (ΦZ θ) x₀
  have hleft : (Ei0 * JZ⁻¹) * E_sum = 1 := by
    change (Ei0 * JZ⁻¹) * collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) = 1
    rw [heq_E]
    calc (Ei0 * JZ⁻¹) * (JZ * E0)
        = Ei0 * (JZ⁻¹ * JZ) * E0 := by simp only [Matrix.mul_assoc]
      _ = Ei0 * E0 := by rw [Matrix.nonsing_inv_mul JZ hJZ_unit, Matrix.mul_one]
      _ = 1 := hmul0
  calc Ei_sum = 1 * Ei_sum := (Matrix.one_mul _).symm
    _ = ((Ei0 * JZ⁻¹) * E_sum) * Ei_sum := by rw [hleft]
    _ = (Ei0 * JZ⁻¹) * (E_sum * Ei_sum) := by simp only [Matrix.mul_assoc]
    _ = Ei0 * JZ⁻¹ := by rw [hmul1, Matrix.mul_one]

lemma tensorFrame13_mul_eq
    (P Q R S : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 (P * Q) (R * S) T A B C D =
      tensorFrame13 Q R (fun a b c d => tensorFrame13 P S T a b c d) A B C D := by
  unfold tensorFrame13
  simp only [Matrix.mul_apply]
  have h1 :
      (∑ σ, ∑ ρ, ∑ μ, ∑ ν,
        (∑ a, R A a * S a σ) * T σ ρ μ ν * (∑ b, P ρ b * Q b B) *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D)) =
      ∑ σ, ∑ ρ, ∑ μ, ∑ ν, ∑ a, ∑ b, ∑ c, ∑ d,
        R A a * (S a σ * T σ ρ μ ν * P ρ b * P μ c * P ν d) * Q b B * Q c C * Q d D := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [show (∑ a, R A a * S a σ) * T σ ρ μ ν * (∑ b, P ρ b * Q b B) *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D) =
        (∑ a, R A a * S a σ) * (T σ ρ μ ν * (∑ b, P ρ b * Q b B) *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (R A a * S a σ) * (T σ ρ μ ν * (∑ b, P ρ b * Q b B) *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D)) =
        (∑ b, P ρ b * Q b B) * (R A a * S a σ * T σ ρ μ ν *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (P ρ b * Q b B) * (R A a * S a σ * T σ ρ μ ν *
          (∑ c, P μ c * Q c C) * (∑ d, P ν d * Q d D)) =
        (∑ c, P μ c * Q c C) * (R A a * S a σ * T σ ρ μ ν * P ρ b * Q b B *
          (∑ d, P ν d * Q d D)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show (P μ c * Q c C) * (R A a * S a σ * T σ ρ μ ν * P ρ b * Q b B *
          (∑ d, P ν d * Q d D)) =
        (∑ d, P ν d * Q d D) * (R A a * S a σ * T σ ρ μ ν * P ρ b * Q b B *
          P μ c * Q c C) by ring, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h1]
  have hpull4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ s, ∑ a, ∑ b, ∑ c, ∑ d, F s a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ s, F s a b c d := by
    intro F
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  conv_lhs =>
    arg 2; ext σ; arg 2; ext ρ; arg 2; ext μ; rw [hpull4]
  conv_lhs =>
    arg 2; ext σ; arg 2; ext ρ; rw [hpull4]
  conv_lhs =>
    arg 2; ext σ; rw [hpull4]
  rw [hpull4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact `ψ`-derivative of `Riem_E(A, B, C, D)(r, q, ψ)` equals `(ℒ_Z Riem)_E(A, B, C, D)(r, q, ψ)`. -/
theorem hasDerivAt_riemann_phaseFrame_psi
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) (hr_ne : r ≠ 0)
    {q : Vec3} (hq : q ∈ O_S2) (hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : ∀ α : ℝ, (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q)).det ≠ 0)
    (A B C D : Fin 4) (ψ₀ : ℝ) :
    HasDerivAt
      (fun ψ => tensorFrame13
        (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (riemann4 g (ΦZ ψ (Ψ₀ r q))) A B C D)
      (tensorFrame13
        (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀)
        (lieDerivRiemann4 Z g (ΦZ ψ₀ (Ψ₀ r q))) A B C D) ψ₀ := by
  let x₀ := ΦZ ψ₀ (Ψ₀ r q)
  have hx₀_U : x₀ ∈ U := hΦZ_U ψ₀ (hΨ₀_U r hr q hq)
  let E0 := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
  let Ei0 := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
  have hshift : ∀ θ : ℝ,
      tensorFrame13
        (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
        (riemann4 g (ΦZ (ψ₀ + θ) (Ψ₀ r q))) A B C D =
      tensorFrame13 E0 Ei0
        (fun a b c d => tensorFrame13 (jacobianMat4 (ΦZ θ) x₀) (jacobianMat4 (ΦZ θ) x₀)⁻¹
          (riemann4 g (ΦZ θ x₀)) a b c d) A B C D := by
    intro θ
    rcases collarPhaseFrame_shift_psi hOpenU hOpen_O ha₀ hr₀ hΦT_zero hΦT_gen
      hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O hr hr_ne hq hq_nsq hdet ψ₀ θ with ⟨hE, hEi⟩
    have hx_sh : ΦZ (ψ₀ + θ) (Ψ₀ r q) = ΦZ θ x₀ := by
      dsimp [x₀]; rw [add_comm, hΦZ_add θ ψ₀ _ (hΨ₀_U r hr q hq)]
    rw [hE, hEi, hx_sh]
    exact tensorFrame13_mul_eq _ _ _ _ _ A B C D
  have hd0 : HasDerivAt
      (fun θ => tensorFrame13
        (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
        (riemann4 g (ΦZ (ψ₀ + θ) (Ψ₀ r q))) A B C D)
      (tensorFrame13 E0 Ei0 (lieDerivRiemann4 Z g x₀) A B C D) 0 := by
    rw [funext hshift]
    unfold tensorFrame13
    simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun a _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun b _ => by
        simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun c _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun d _ =>
            (((((hasDerivAt_pullback13_riemann4_zero hOpenU hg hdet_g hΦZ_sm hΦZ_U hΦZ_zero
              hΦZ_add hΦZ_gen hx₀_U a b c d).const_mul (Ei0 A a)).mul_const (E0 b B)).mul_const
              (E0 c C)).mul_const (E0 d D))
  let F_sh : ℝ → ℝ := fun θ => tensorFrame13
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ))
    (riemann4 g (ΦZ (ψ₀ + θ) (Ψ₀ r q))) A B C D
  let sub_fn : ℝ → ℝ := fun ψ => ψ - ψ₀
  have hsub : HasDerivAt sub_fn 1 ψ₀ := by
    simpa [sub_fn] using (hasDerivAt_id ψ₀).sub_const ψ₀
  have hd0' : HasDerivAt F_sh (tensorFrame13 E0 Ei0 (lieDerivRiemann4 Z g x₀) A B C D) (sub_fn ψ₀) := by
    simpa only [F_sh, sub_fn, sub_self] using hd0
  have hc := HasDerivAt.comp ψ₀ hd0' hsub
  rw [mul_one] at hc
  have hfn : (F_sh ∘ sub_fn) =
      (fun ψ => tensorFrame13
        (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (riemann4 g (ΦZ ψ (Ψ₀ r q))) A B C D) := by
    ext ψ; simp only [Function.comp_apply, F_sh, sub_fn, add_sub_cancel]
  rwa [← hfn]


/-- Derivative at `θ = 0` of the contravariant pullback metric `(pullbackSym2_4 (ΦZ θ) g x₀)⁻¹`
along the flow `ΦZ` generated by `Z`, expressed both via `lieDerivMetric4 Z g x₀` and via
`ikDeformB4 g Z A_aux x₀` (`0 sorry`). -/
lemma hasDerivAt_pullbackSym2_inv_zero
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    {x₀ : Vec4} (hx₀ : x₀ ∈ U) (β α : Fin 4) :
    HasDerivAt
      (fun θ => ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) β α)
      (-((∑ q : Fin 4, ikDeformB4 g Z A_aux x₀ β q * (g x₀)⁻¹ q α) +
         (∑ p : Fin 4, (g x₀)⁻¹ β p * ikDeformB4 g Z A_aux x₀ α p))) 0 := by
  have hJ := hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hx₀
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U := fun μ ν =>
    (hg μ ν).differentiableOn (by simp)
  have hdG : ∀ p q : Fin 4,
      HasDerivAt (fun θ => pullbackSym2_4 (ΦZ θ) g x₀ p q) (lieDerivMetric4 Z g x₀ p q) 0 :=
    fun p q => hasDerivAt_pullbackSym2_4_zero hOpenU hΦZ_sm hΦZ_zero hΦZ_gen hg_diff hx₀ p q
  have hG0 : pullbackSym2_4 (ΦZ 0) g x₀ = g x₀ := by
    ext p q
    unfold pullbackSym2_4
    rw [hJ.1, hΦZ_zero x₀ hx₀, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hG_det : ∀ θ : ℝ, (pullbackSym2_4 (ΦZ θ) g x₀).det ≠ 0 := fun θ => by
    unfold pullbackSym2_4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero ((hJ.2.1 θ).1) (hdet_g _ (hΦZ_U θ hx₀))) ((hJ.2.1 θ).1)
  have hginv_sm : ∀ r s : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ r s) U :=
    fun r s => contDiffOn_matrix4_inv hg hdet_g r s
  have hcurve_sm : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ΦZ θ x₀) := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (θ, x₀)) := contDiff_id.prodMk contDiff_const
    rw [contDiff_iff_contDiffAt]
    intro θ₀
    exact (hΦZ_sm.contDiffAt ((isOpen_univ.prod hOpenU).mem_nhds ⟨trivial, hx₀⟩)).comp
      θ₀ hp.contDiffAt
  have hd_ginv_curve : ∀ r s : Fin 4, DifferentiableAt ℝ (fun θ => (g (ΦZ θ x₀))⁻¹ r s) 0 := by
    intro r s
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ r s) (ΦZ 0 x₀) := by
      rw [hΦZ_zero x₀ hx₀]
      exact (hginv_sm r s).contDiffAt (hOpenU.mem_nhds hx₀)
    exact (hc.comp 0 hcurve_sm.contDiffAt).differentiableAt (by simp)
  have hd_inv : ∀ p q : Fin 4,
      DifferentiableAt ℝ (fun θ => ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) p q) 0 := by
    intro p q
    have hfn : (fun θ => ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) p q) =
        fun θ => ∑ r : Fin 4, ∑ s : Fin 4,
          ((jacobianMat4 (ΦZ θ) x₀)⁻¹) p r * (g (ΦZ θ x₀))⁻¹ r s *
            ((jacobianMat4 (ΦZ θ) x₀)⁻¹) q s := by
      ext θ
      rw [pullbackSym2_4_inv_eq ((hJ.2.1 θ).1) (hdet_g _ (hΦZ_U θ hx₀))]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
      (((hJ.2.2.2 p r).differentiableAt).fun_mul (hd_ginv_curve r s)).fun_mul
        ((hJ.2.2.2 q s).differentiableAt)
  let D_inv : Fin 4 → Fin 4 → ℝ := fun p q =>
    deriv (fun θ => ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) p q) 0
  have hprod_zero : ∀ p : Fin 4,
      (∑ r : Fin 4, lieDerivMetric4 Z g x₀ p r * (g x₀)⁻¹ r α) +
      (∑ r : Fin 4, g x₀ p r * D_inv r α) = 0 := by
    intro p
    have hid : (fun θ : ℝ => ∑ r : Fin 4,
        pullbackSym2_4 (ΦZ θ) g x₀ p r * ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) r α) =
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) p α := by
      ext θ
      change (pullbackSym2_4 (ΦZ θ) g x₀ * (pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) p α = _
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG_det θ))]
    have hd1 : HasDerivAt
        (fun θ : ℝ => ∑ r : Fin 4,
          pullbackSym2_4 (ΦZ θ) g x₀ p r * ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) r α)
        (∑ r : Fin 4,
          (lieDerivMetric4 Z g x₀ p r * ((pullbackSym2_4 (ΦZ 0) g x₀)⁻¹) r α +
           pullbackSym2_4 (ΦZ 0) g x₀ p r * D_inv r α)) 0 := by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun r _ =>
        (hdG p r).mul ((hd_inv r α).hasDerivAt)
    have hd2 : HasDerivAt
        (fun θ : ℝ => ∑ r : Fin 4,
          pullbackSym2_4 (ΦZ θ) g x₀ p r * ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) r α) 0 0 := by
      rw [hid]; exact hasDerivAt_const 0 _
    have hu := hd1.unique hd2
    rw [hG0, Finset.sum_add_distrib] at hu
    exact hu
  have hsolve : D_inv β α =
      -(∑ p : Fin 4, ∑ r : Fin 4, (g x₀)⁻¹ β p * lieDerivMetric4 Z g x₀ p r * (g x₀)⁻¹ r α) := by
    have hsum0 : ∑ p : Fin 4, (g x₀)⁻¹ β p *
        ((∑ r : Fin 4, lieDerivMetric4 Z g x₀ p r * (g x₀)⁻¹ r α) +
         (∑ r : Fin 4, g x₀ p r * D_inv r α)) = 0 :=
      Finset.sum_eq_zero fun p _ => by rw [hprod_zero p, mul_zero]
    have hinv_l : (g x₀)⁻¹ * g x₀ = 1 :=
      Matrix.nonsing_inv_mul (g x₀) (isUnit_iff_ne_zero.mpr (hdet_g x₀ hx₀))
    have hD_collapse : (∑ p : Fin 4, (g x₀)⁻¹ β p * ∑ r : Fin 4, g x₀ p r * D_inv r α) = D_inv β α := by
      calc (∑ p : Fin 4, (g x₀)⁻¹ β p * ∑ r : Fin 4, g x₀ p r * D_inv r α)
          = ∑ r : Fin 4, (((g x₀)⁻¹ * g x₀) β r) * D_inv r α := by
              simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
        _ = D_inv β α := by
              rw [hinv_l]; simp [Matrix.one_apply]
    have hexp : (∑ p : Fin 4, (g x₀)⁻¹ β p * ∑ r : Fin 4, lieDerivMetric4 Z g x₀ p r * (g x₀)⁻¹ r α) =
        ∑ p : Fin 4, ∑ r : Fin 4, (g x₀)⁻¹ β p * lieDerivMetric4 Z g x₀ p r * (g x₀)⁻¹ r α := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    simp_rw [mul_add] at hsum0
    rw [Finset.sum_add_distrib, hD_collapse, hexp] at hsum0
    linarith
  have hik := (lieDerivMetric4_eq_symm_ikDeformB4 (Z := Z) hOpenU hSymm hdet_g hx₀
    (hA_skew x₀ hx₀)).2 β α
  have hd_fin := (hd_inv β α).hasDerivAt
  change HasDerivAt _ (D_inv β α) 0 at hd_fin
  rwa [hsolve, hik] at hd_fin

/-- Exact `ψ`-derivative of the contravariant metric in the phase-rotated boosted frame `(E, E_inv)`:
`∂_ψ (E_inv * g⁻¹ * E_invᵀ)_{A B} = - ∑_C (B_E(A, C) * g_inv_E(C, B) + g_inv_E(A, C) * B_E(B, C))`
(`0 sorry`). -/
theorem hasDerivAt_invMetric_phaseFrame_psi
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) (hr_ne : r ≠ 0)
    {q : Vec3} (hq : q ∈ O_S2) (hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : ∀ α : ℝ, (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q)).det ≠ 0)
    (A B : Fin 4) (ψ₀ : ℝ) :
    let x₀ := ΦZ ψ₀ (Ψ₀ r q)
    let E0 := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
    let Ei0 := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ₀
    let g_inv_E0 := Ei0 * (g x₀)⁻¹ * Ei0.transpose
    HasDerivAt
      (fun ψ =>
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
          (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose) A B)
      (-(∑ C : Fin 4,
          (tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) A C * g_inv_E0 C B +
           g_inv_E0 A C * tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) B C))) ψ₀ := by
  intro x₀ E0 Ei0 g_inv_E0
  have hx₀_U : x₀ ∈ U := hΦZ_U ψ₀ (hΨ₀_U r hr q hq)
  have hJ := hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hx₀_U
  have hshift : ∀ θ : ℝ,
      (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) *
        (g (ΦZ (ψ₀ + θ) (Ψ₀ r q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ)).transpose) A B =
      ∑ a : Fin 4, ∑ b : Fin 4,
        Ei0 A a * ((pullbackSym2_4 (ΦZ θ) g x₀)⁻¹) a b * Ei0 B b := by
    intro θ
    rcases collarPhaseFrame_shift_psi hOpenU hOpen_O ha₀ hr₀ hΦT_zero hΦT_gen
      hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O hr hr_ne hq hq_nsq hdet ψ₀ θ with ⟨_, hEi⟩
    have hx_sh : ΦZ (ψ₀ + θ) (Ψ₀ r q) = ΦZ θ x₀ := by
      dsimp [x₀]; rw [add_comm, hΦZ_add θ ψ₀ _ (hΨ₀_U r hr q hq)]
    rw [hEi, hx_sh, Matrix.transpose_mul]
    have hpb_inv := pullbackSym2_4_inv_eq (Ξ := ΦZ θ) (g := g) (z := x₀)
      ((hJ.2.1 θ).1) (hdet_g _ (hΦZ_U θ hx₀_U))
    have hassoc : (Ei0 * (jacobianMat4 (ΦZ θ) x₀)⁻¹) * (g (ΦZ θ x₀))⁻¹ *
          (((jacobianMat4 (ΦZ θ) x₀)⁻¹).transpose * Ei0.transpose) =
        Ei0 * ((jacobianMat4 (ΦZ θ) x₀)⁻¹ * (g (ΦZ θ x₀))⁻¹ *
          ((jacobianMat4 (ΦZ θ) x₀)⁻¹).transpose) * Ei0.transpose := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, ← hpb_inv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hmul0 := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) ψ₀ hr_ne hq_nsq (hdet ψ₀)).1
  have halg : (∑ a : Fin 4, ∑ b : Fin 4,
        Ei0 A a * (-((∑ c : Fin 4, ikDeformB4 g Z A_aux x₀ a c * (g x₀)⁻¹ c b) +
                     (∑ c : Fin 4, (g x₀)⁻¹ a c * ikDeformB4 g Z A_aux x₀ b c))) * Ei0 B b) =
      -(∑ C : Fin 4,
          (tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) A C * g_inv_E0 C B +
           g_inv_E0 A C * tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) B C)) := by
    let Bmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a c => ikDeformB4 g Z A_aux x₀ a c
    have htf : ∀ P Q : Fin 4,
        tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) P Q = (Ei0 * Bmat * E0) P Q := by
      intro P Q; unfold tensorFrame11
      simp only [Bmat, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [htf]
    have hm1 : (Ei0 * Bmat * E0) * g_inv_E0 = Ei0 * (Bmat * (g x₀)⁻¹) * Ei0.transpose := by
      dsimp only [g_inv_E0]
      calc (Ei0 * Bmat * E0) * (Ei0 * (g x₀)⁻¹ * Ei0.transpose)
          = Ei0 * Bmat * (E0 * Ei0) * (g x₀)⁻¹ * Ei0.transpose := by simp only [Matrix.mul_assoc]
        _ = Ei0 * (Bmat * (g x₀)⁻¹) * Ei0.transpose := by
              rw [hmul0, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hm2 : g_inv_E0 * (Ei0 * Bmat * E0).transpose =
        Ei0 * ((g x₀)⁻¹ * Bmat.transpose) * Ei0.transpose := by
      dsimp only [g_inv_E0]
      have htr : (Ei0 * Bmat * E0).transpose = E0.transpose * Bmat.transpose * Ei0.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hmul0_tr : Ei0.transpose * E0.transpose = 1 := by
        rw [← Matrix.transpose_mul, hmul0, Matrix.transpose_one]
      rw [htr]
      calc (Ei0 * (g x₀)⁻¹ * Ei0.transpose) * (E0.transpose * Bmat.transpose * Ei0.transpose)
          = Ei0 * (g x₀)⁻¹ * (Ei0.transpose * E0.transpose) * Bmat.transpose * Ei0.transpose := by
              simp only [Matrix.mul_assoc]
        _ = Ei0 * ((g x₀)⁻¹ * Bmat.transpose) * Ei0.transpose := by
              rw [hmul0_tr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hsum_m : (∑ C : Fin 4,
          ((Ei0 * Bmat * E0) A C * g_inv_E0 C B + g_inv_E0 A C * (Ei0 * Bmat * E0) B C)) =
        (Ei0 * (Bmat * (g x₀)⁻¹ + (g x₀)⁻¹ * Bmat.transpose) * Ei0.transpose) A B := by
      rw [Finset.sum_add_distrib]
      have hp1 : (∑ C : Fin 4, (Ei0 * Bmat * E0) A C * g_inv_E0 C B) =
          ((Ei0 * Bmat * E0) * g_inv_E0) A B := rfl
      have hp2 : (∑ C : Fin 4, g_inv_E0 A C * (Ei0 * Bmat * E0) B C) =
          (g_inv_E0 * (Ei0 * Bmat * E0).transpose) A B := rfl
      rw [hp1, hp2, hm1, hm2]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    rw [hsum_m]
    have hLHS_neg : (∑ a : Fin 4, ∑ b : Fin 4,
          Ei0 A a * (-((∑ c : Fin 4, ikDeformB4 g Z A_aux x₀ a c * (g x₀)⁻¹ c b) +
                       (∑ c : Fin 4, (g x₀)⁻¹ a c * ikDeformB4 g Z A_aux x₀ b c))) * Ei0 B b) =
        -(∑ a : Fin 4, ∑ b : Fin 4,
          Ei0 A a * ((∑ c : Fin 4, ikDeformB4 g Z A_aux x₀ a c * (g x₀)⁻¹ c b) +
                     (∑ c : Fin 4, (g x₀)⁻¹ a c * ikDeformB4 g Z A_aux x₀ b c)) * Ei0 B b) := by
      simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [hLHS_neg]; congr 1
    simp only [Bmat, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    exact Finset.sum_comm
  have hd0 : HasDerivAt
      (fun θ => (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) *
        (g (ΦZ (ψ₀ + θ) (Ψ₀ r q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ)).transpose) A B)
      (-(∑ C : Fin 4,
          (tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) A C * g_inv_E0 C B +
           g_inv_E0 A C * tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) B C))) 0 := by
    rw [funext hshift, ← halg]
    simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun a _ => by
      simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4))) fun b _ =>
        (((hasDerivAt_pullbackSym2_inv_zero hOpenU hg hSymm hdet_g hA_skew hΦZ_sm hΦZ_U hΦZ_zero
          hΦZ_add hΦZ_gen hx₀_U a b).const_mul (Ei0 A a)).mul_const (Ei0 B b))
  let F_sh : ℝ → ℝ := fun θ =>
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ) *
      (g (ΦZ (ψ₀ + θ) (Ψ₀ r q)))⁻¹ *
      (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q (ψ₀ + θ)).transpose) A B
  let sub_fn : ℝ → ℝ := fun ψ => ψ - ψ₀
  have hsub : HasDerivAt sub_fn 1 ψ₀ := by
    simpa [sub_fn] using (hasDerivAt_id ψ₀).sub_const ψ₀
  have hd0' : HasDerivAt F_sh
      (-(∑ C : Fin 4,
          (tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) A C * g_inv_E0 C B +
           g_inv_E0 A C * tensorFrame11 E0 Ei0 (ikDeformB4 g Z A_aux x₀) B C)))
      (sub_fn ψ₀) := by
    simpa only [F_sh, sub_fn, sub_self] using hd0
  have hc := HasDerivAt.comp ψ₀ hd0' hsub
  rw [mul_one] at hc
  have hfn : (F_sh ∘ sub_fn) = fun ψ =>
      (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
        (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose) A B := by
    ext ψ; simp only [Function.comp_apply, F_sh, sub_fn, add_sub_cancel]
  rwa [← hfn]


private lemma integral_two_pi_sum_fin4 {F : Fin 4 → ℝ → ℝ}
    (hF : ∀ i : Fin 4, Continuous (F i)) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin 4, F i ψ) =
      ∑ i : Fin 4, (∫ ψ in (0 : ℝ)..(2 * Real.pi), F i ψ) := by
  have hi : ∀ i : Fin 4, IntervalIntegrable (F i) volume 0 (2 * Real.pi) :=
    fun i => (hF i).intervalIntegrable 0 (2 * Real.pi)
  simp only [Fin.sum_univ_four]
  rw [intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
      intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
      intervalIntegral.integral_add (hi 0) (hi 1)]

/-- Pointwise factorization of the phase-frame contravariant metric into `boostScaleMat4 r⁻¹ q`
and the `SO(2)`-conjugated regular-frame contravariant metric `regInvMetricMat4`, together with
its exact `S¹` average `circleAvg` in terms of `avgRegInvMetricMat4` (`0 sorry`). -/
lemma circleAvg_invMetric_phaseFrame_eq
    {U : Set Vec4} {g : Sym2Field4} {T Z L₀ : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot r₀ r_reg : ℝ} (hr_lt : r_reg ≤ r₀)
    (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    {r : ℝ} (hr : r ∈ Ioo (-r_reg) r_reg) {q : Vec3} (hq : q ∈ O_reg) :
    (∀ ψ : ℝ,
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
        (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose =
      boostScaleMat4 r⁻¹ q *
        (rotZMat4 (-ψ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ) *
        (boostScaleMat4 r⁻¹ q).transpose) ∧
    (∀ A B : Fin 4,
      circleAvg
        (fun ψ =>
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
            (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose) A B) =
      (boostScaleMat4 r⁻¹ q * avgRegInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r q *
        (boostScaleMat4 r⁻¹ q).transpose) A B) := by
  have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hpt : ∀ ψ : ℝ,
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
        (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose =
      boostScaleMat4 r⁻¹ q *
        (rotZMat4 (-ψ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ) *
        (boostScaleMat4 r⁻¹ q).transpose := by
    intro ψ
    have hcomm : rotZMat4 (-ψ) * boostScaleMat4 r⁻¹ (rotZ3 ψ q) =
        boostScaleMat4 r⁻¹ q * rotZMat4 (-ψ) := by
      calc rotZMat4 (-ψ) * boostScaleMat4 r⁻¹ (rotZ3 ψ q)
          = rotZMat4 (-ψ) * (boostScaleMat4 r⁻¹ (rotZ3 ψ q) * (rotZMat4 ψ * rotZMat4 (-ψ))) := by
              rw [rotZMat4_mul_neg, Matrix.mul_one]
        _ = rotZMat4 (-ψ) * (boostScaleMat4 r⁻¹ (rotZ3 ψ q) * rotZMat4 ψ) * rotZMat4 (-ψ) := by
              simp only [Matrix.mul_assoc]
        _ = (rotZMat4 (-ψ) * rotZMat4 ψ) * boostScaleMat4 r⁻¹ q * rotZMat4 (-ψ) := by
              rw [boostScaleMat4_rotZ3_comm]; simp only [Matrix.mul_assoc]
        _ = boostScaleMat4 r⁻¹ q * rotZMat4 (-ψ) := by
              rw [rotZMat4_neg_mul, Matrix.one_mul]
    have hEi : collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ =
        boostScaleMat4 r⁻¹ q * rotZMat4 (-ψ) *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q))⁻¹ := by
      unfold collarPhaseFrameInvMat4 boostFrameInvMat4
      rw [← Matrix.mul_assoc, hcomm]
    rw [hEi, hΨ₀_eq ψ r hr0 q (hO_sub hq), regInvMetricMat4_def]
    simp only [Matrix.transpose_mul, rotZMat4_transpose, neg_neg, Matrix.mul_assoc]
  refine ⟨hpt, fun A B => ?_⟩
  have hGreg_sm := contDiffOn_regInvMetricMat4 hr_lt hO_sub hg_sm hdet_g hΨ₀_sm hΨ₀_U hMinv_sm
  let H_mat : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun ψ =>
    rotZMat4 (-ψ) * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) * rotZMat4 ψ
  have hrot_q_cont : Continuous (fun ψ : ℝ => rotZ3 ψ q) := by
    apply continuous_mkVec3_of_coords
      ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))
      ((Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
      continuous_const
  have hH_cont : ∀ a b : Fin 4, Continuous (fun ψ => H_mat ψ a b) := by
    intro a b
    have hmap : Continuous (fun ψ : ℝ => (r, rotZ3 ψ q)) := continuous_const.prodMk hrot_q_cont
    have hGkl : ∀ m n : Fin 4,
        Continuous (fun ψ => regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) m n) :=
      fun m n => ((hGreg_sm m n).continuousOn).comp_continuous hmap fun ψ => ⟨hr, hrot_O ψ hq⟩
    have hfn : (fun ψ => H_mat ψ a b) = fun ψ =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          rotZMat4 (-ψ) a m * regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q) m n *
            rotZMat4 ψ n b := by
      ext ψ; dsimp [H_mat]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hfn]
    exact continuous_finsetSum univ fun m _ => continuous_finsetSum univ fun n _ =>
      (((contDiff_rotZMat4 a m).continuous.comp continuous_neg).mul (hGkl m n)).mul
        (contDiff_rotZMat4 n b).continuous
  let S_mat := boostScaleMat4 r⁻¹ q
  have hrew : (fun ψ : ℝ =>
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
          (g (ΦZ ψ (Ψ₀ r q)))⁻¹ *
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ).transpose) A B) =
      fun ψ => ∑ a : Fin 4, ∑ b : Fin 4, S_mat A a * H_mat ψ a b * S_mat B b := by
    ext ψ
    rw [hpt ψ]
    change (S_mat * H_mat ψ * S_mat.transpose) A B = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold circleAvg
  rw [hrew]
  have hint1 : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ∑ a : Fin 4, ∑ b : Fin 4, S_mat A a * H_mat ψ a b * S_mat B b) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        S_mat A a * (∫ ψ in (0 : ℝ)..(2 * Real.pi), H_mat ψ a b) * S_mat B b := by
    rw [integral_two_pi_sum_fin4 (F := fun a ψ => ∑ b : Fin 4, S_mat A a * H_mat ψ a b * S_mat B b)
      (fun a => continuous_finsetSum univ fun b _ =>
        (continuous_const.mul (hH_cont a b)).mul continuous_const)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_two_pi_sum_fin4 (F := fun b ψ => S_mat A a * H_mat ψ a b * S_mat B b)
      (fun b => (continuous_const.mul (hH_cont a b)).mul continuous_const)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hmul_c : (fun ψ => S_mat A a * H_mat ψ a b * S_mat B b) =
        fun ψ => (S_mat A a * S_mat B b) * H_mat ψ a b := by ext ψ; ring
    rw [hmul_c, intervalIntegral.integral_const_mul]
    ring
  rw [hint1, Finset.mul_sum]
  dsimp only [avgRegInvMetricMat4]
  change (∑ a : Fin 4, (1 / (2 * Real.pi)) * ∑ b : Fin 4,
      S_mat A a * (∫ ψ in (0 : ℝ)..(2 * Real.pi), H_mat ψ a b) * S_mat B b) =
    (S_mat * avgRotZMat4 (regInvMetricMat4 g T Z L₀ Ω_rot Ψ₀) r q * S_mat.transpose) A B
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [avgRotZMat4_apply]; dsimp only [H_mat]; ring

private lemma l2_circleAvg_and_pythagoras_of_pt_sq_le
    {W BR : ℝ → ℝ} {b : Fin 4 → Fin 4 → ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hW_cont : Continuous W) (hBR_cont : Continuous BR)
    (hb_cont : ∀ P Q : Fin 4, Continuous (b P Q))
    (hW_avg : circleAvg W = circleAvg BR)
    (hBR_sq : ∀ ψ : ℝ, (BR ψ) ^ 2 ≤ K * ∑ P : Fin 4, ∑ Q : Fin 4, (b P Q ψ) ^ 2) :
    (∫ _ψ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) ≤
      K * ∑ P : Fin 4, ∑ Q : Fin 4, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (b P Q ψ) ^ 2) ∧
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), (W ψ) ^ 2) ≤
      2 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (circleFluct W ψ) ^ 2) +
        (2 * K) * ∑ P : Fin 4, ∑ Q : Fin 4, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (b P Q ψ) ^ 2) := by
  have hRHS_cont : Continuous (fun ψ => K * ∑ P : Fin 4, ∑ Q : Fin 4, (b P Q ψ) ^ 2) :=
    continuous_const.mul (continuous_finsetSum univ fun P _ =>
      continuous_finsetSum univ fun Q _ => (hb_cont P Q).pow 2)
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    ((hBR_cont.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hRHS_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (fun ψ _ => hBR_sq ψ)
  rw [intervalIntegral.integral_const_mul,
      integral_two_pi_sum_fin4 (F := fun P ψ => ∑ Q : Fin 4, (b P Q ψ) ^ 2)
        (fun P => continuous_finsetSum univ fun Q _ => (hb_cont P Q).pow 2)] at hmono
  have hBR_int_le : (∫ ψ in (0 : ℝ)..(2 * Real.pi), (BR ψ) ^ 2) ≤
      K * ∑ P : Fin 4, ∑ Q : Fin 4, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (b P Q ψ) ^ 2) := by
    refine le_trans hmono (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) hK)
    rw [integral_two_pi_sum_fin4 (F := fun Q ψ => (b P Q ψ) ^ 2) (fun Q => (hb_cont P Q).pow 2)]
  have havg_int : (∫ _ψ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) ≤
      K * ∑ P : Fin 4, ∑ Q : Fin 4, (∫ ψ in (0 : ℝ)..(2 * Real.pi), (b P Q ψ) ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hW_avg]
    exact le_trans (circleAvg_sq_mul_two_pi_le_l2 hBR_cont) hBR_int_le
  refine ⟨havg_int, ?_⟩
  have hpyth := circleFluct_l2_pythagoras hW_cont
  have havg_eq : 2 * Real.pi * (circleAvg W) ^ 2 =
      ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hfluct_nn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), (circleFluct W ψ) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  have havg_nn : 0 ≤ ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
  linarith

/-- Exact `S¹`-average cancellation of `(ℒ_Z Riem)_E` inside `W_E = (ikModifiedCurvature4)_E`:
`circleAvg (W_E A B C D) = circleAvg ((endomorphAct13_4 B_IK Riem)_E A B C D)` identically, and
`∫_0^{2π} (W_E A B C D ψ)² dψ` is controlled by `2 ∫_0^{2π} (circleFluct (W_E A B C D) ψ)² dψ`
plus `O(C_geom²) ∑_{P, Q} ∫_0^{2π} (B_E P Q ψ)² dψ` (`0 sorry`). -/
theorem phaseFrame_weyl_circleAvg_eq_and_l2_bound
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hOpen_O : IsOpen O_S2)
    {Ω_rot a₀ r₀ C_geom : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCg : 0 ≤ C_geom)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΦT_zero : ∀ x ∈ U, ΦT 0 x = x)
    (hΦT_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s x σ) (T x σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) (hr_ne : r ≠ 0)
    {q : Vec3} (hq : q ∈ O_S2) (hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0)
    (hdet : ∀ α : ℝ, (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 α q)).det ≠ 0)
    (hE_cont : ∀ a b : Fin 4, Continuous (fun ψ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ a b))
    (hEi_cont : ∀ a b : Fin 4, Continuous (fun ψ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ a b))
    (hRiem_bd : ∀ ψ : ℝ, ∀ E_i A' B' C' : Fin 4,
      |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        (riemann4 g (ΦZ ψ (Ψ₀ r q))) E_i A' B' C'| ≤ C_geom)
    (A B C D : Fin 4) :
    let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q
    let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q
    let B_IK := ikDeformB4 g Z A_aux
    let W_IK := ikModifiedCurvature4 g Z A_aux
    let W_E : ℝ → ℝ := fun ψ => tensorFrame13 (E ψ) (Ei ψ) (W_IK (ΦZ ψ (Ψ₀ r q))) A B C D
    let BR_E : ℝ → ℝ := fun ψ =>
      tensorFrame13 (E ψ) (Ei ψ) (endomorphAct13_4 B_IK (riemann4 g) (ΦZ ψ (Ψ₀ r q))) A B C D
    circleAvg W_E = circleAvg BR_E ∧
    (∫ _ψ in (0 : ℝ)..(2 * Real.pi), (circleAvg W_E) ^ 2) ≤
      256 * C_geom ^ 2 *
        ∑ P : Fin 4, ∑ Q : Fin 4,
          (∫ ψ in (0 : ℝ)..(2 * Real.pi),
            (tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q) ^ 2) ∧
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), (W_E ψ) ^ 2) ≤
      2 * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (circleFluct W_E ψ) ^ 2) +
        512 * C_geom ^ 2 *
          ∑ P : Fin 4, ∑ Q : Fin 4,
            (∫ ψ in (0 : ℝ)..(2 * Real.pi),
              (tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q) ^ 2) := by
  intro E Ei B_IK W_IK W_E BR_E
  let R_E : ℝ → ℝ := fun ψ => tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) A B C D
  let R'_E : ℝ → ℝ := fun ψ => tensorFrame13 (E ψ) (Ei ψ) (lieDerivRiemann4 Z g (ΦZ ψ (Ψ₀ r q))) A B C D
  have hcurve_cont : Continuous (fun ψ : ℝ => ΦZ ψ (Ψ₀ r q)) :=
    (hΦZ_sm.continuousOn).comp_continuous (continuous_id.prodMk continuous_const)
      fun ψ => ⟨trivial, hΨ₀_U r hr q hq⟩
  have hcurve_U : ∀ ψ : ℝ, ΦZ ψ (Ψ₀ r q) ∈ U := fun ψ => hΦZ_U ψ (hΨ₀_U r hr q hq)
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpenU hg hdet_g s a c
  have hR_sm : ∀ s r' m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r' m n) U := by
    intro s r' m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r') m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r') n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r')).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r')))
  have hlieR_sm : ∀ s r' m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r' m n) U := by
    intro s r' m n; unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r' m n) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c r' m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) r'))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r' c n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) m))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r' m c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) n))
  have hpi_sm : ∀ p q' : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q') U := by
    intro p q'; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hg p q') s)).add
      (ContDiffOn.sum fun s _ => (hg s q').mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) q'))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s c) U := by
    intro s c; dsimp only [B_IK]; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix4_inv hg hdet_g s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hR'_cont : Continuous R'_E := by
    unfold R'_E tensorFrame13
    exact continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun r' _ =>
      continuous_finsetSum univ fun m _ => continuous_finsetSum univ fun n _ =>
        ((((hEi_cont A s).mul (((hlieR_sm s r' m n).continuousOn).comp_continuous hcurve_cont hcurve_U)).mul
          (hE_cont r' B)).mul (hE_cont m C)).mul (hE_cont n D)
  have hBR_cont : Continuous BR_E := by
    unfold BR_E tensorFrame13 endomorphAct13_4
    exact continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun r' _ =>
      continuous_finsetSum univ fun m _ => continuous_finsetSum univ fun n _ =>
        ((((hEi_cont A s).mul
          ((((continuous_finsetSum univ fun l _ =>
              (((hB_sm s l).continuousOn).comp_continuous hcurve_cont hcurve_U).mul
              (((hR_sm l r' m n).continuousOn).comp_continuous hcurve_cont hcurve_U)).sub
            (continuous_finsetSum univ fun l _ =>
              (((hB_sm l r').continuousOn).comp_continuous hcurve_cont hcurve_U).mul
              (((hR_sm s l m n).continuousOn).comp_continuous hcurve_cont hcurve_U))).sub
            (continuous_finsetSum univ fun l _ =>
              (((hB_sm l m).continuousOn).comp_continuous hcurve_cont hcurve_U).mul
              (((hR_sm s r' l n).continuousOn).comp_continuous hcurve_cont hcurve_U))).sub
            (continuous_finsetSum univ fun l _ =>
              (((hB_sm l n).continuousOn).comp_continuous hcurve_cont hcurve_U).mul
              (((hR_sm s r' m l).continuousOn).comp_continuous hcurve_cont hcurve_U)))).mul
          (hE_cont r' B)).mul (hE_cont m C)).mul (hE_cont n D)
  have hR_deriv : ∀ ψ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt R_E (R'_E ψ) ψ := fun ψ _ =>
    hasDerivAt_riemann_phaseFrame_psi hOpenU hOpen_O ha₀ hr₀ hg hdet_g hΦT_zero hΦT_gen
      hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_O hr hr_ne hq hq_nsq hdet A B C D ψ
  have hR_per : R_E (2 * Real.pi) = R_E 0 := by
    rcases collarPhaseFrame_two_pi T Z L₀ Ω_rot Ψ₀ r q 0 with ⟨hE_2pi, hEi_2pi⟩
    rw [zero_add] at hE_2pi hEi_2pi
    have hx_2pi : ΦZ (2 * Real.pi) (Ψ₀ r q) = ΦZ 0 (Ψ₀ r q) := by
      rw [hΦZ_per _ (hΨ₀_U r hr q hq), hΦZ_zero _ (hΨ₀_U r hr q hq)]
    dsimp [R_E, E, Ei]; rw [hE_2pi, hEi_2pi, hx_2pi]
  have hW_decomp : ∀ ψ : ℝ, W_E ψ = R'_E ψ + BR_E ψ := by
    intro ψ
    dsimp only [W_E, W_IK, R'_E, BR_E]
    unfold tensorFrame13
    have hpt_ik : ∀ s r' m n : Fin 4,
        ikModifiedCurvature4 g Z A_aux (ΦZ ψ (Ψ₀ r q)) s r' m n =
          lieDerivRiemann4 Z g (ΦZ ψ (Ψ₀ r q)) s r' m n +
            endomorphAct13_4 B_IK (riemann4 g) (ΦZ ψ (Ψ₀ r q)) s r' m n :=
      fun s r' m n => ikModifiedCurvature4_eq_add_endomorphAct13 g Z A_aux (ΦZ ψ (Ψ₀ r q)) s r' m n
    simp_rw [hpt_ik]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hR'_avg : circleAvg R'_E = 0 :=
    circle_average_deriv_periodic_eq_zero hR'_cont hR_deriv hR_per
  have hW_avg : circleAvg W_E = circleAvg BR_E := by
    unfold circleAvg
    simp_rw [hW_decomp]
    rw [intervalIntegral.integral_add (hR'_cont.intervalIntegrable _ _)
      (hBR_cont.intervalIntegrable _ _)]
    have h0 : (1 / (2 * Real.pi)) * (∫ ψ in (0 : ℝ)..(2 * Real.pi), R'_E ψ) = 0 := hR'_avg
    linarith
  -- Pointwise algebraic bound (BR_E ψ)² ≤ 64 * C_geom² * ∑ P, Q, (B_E P Q ψ)²
  have hBR_frame : ∀ ψ : ℝ,
      BR_E ψ =
        (∑ L : Fin 4, tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) A L *
          tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) L B C D) -
        (∑ L : Fin 4, tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) L B *
          tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) A L C D) -
        (∑ L : Fin 4, tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) L C *
          tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) A B L D) -
        (∑ L : Fin 4, tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) L D *
          tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) A B C L) := by
    intro ψ
    have hmul := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
      (Ψ₀ := Ψ₀) ψ hr_ne hq_nsq (hdet ψ))
    have hdet_E : (E ψ).det ≠ 0 := by
      have hd : (E ψ * Ei ψ).det = 1 := by rw [hmul.1, Matrix.det_one]
      rw [Matrix.det_mul] at hd
      exact left_ne_zero_of_mul (hd ▸ one_ne_zero)
    have hEi_inv : (E ψ)⁻¹ = Ei ψ := Matrix.inv_eq_right_inv hmul.1
    let M_fr : Vec4 → Fin 4 → Fin 4 → ℝ := fun _ P Q =>
      tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q
    let T_fr : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ a b c d =>
      tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) a b c d
    have hend := endomorphAct13_4_pullback (J := E ψ) hdet_E
      (M_pb := M_fr) (M := B_IK) (T_pb := T_fr) (T := riemann4 g)
      (z := 0) (x := ΦZ ψ (Ψ₀ r q))
      (fun P Q => by dsimp [M_fr, tensorFrame11]; rw [hEi_inv])
      (fun a b c d => by dsimp [T_fr, tensorFrame13]; rw [hEi_inv])
      A B C D
    rw [hEi_inv] at hend
    simpa only [BR_E, M_fr, T_fr, endomorphAct13_4, tensorFrame13] using hend.symm
  have hBR_sq : ∀ ψ : ℝ,
      (BR_E ψ) ^ 2 ≤
        256 * C_geom ^ 2 *
          ∑ P : Fin 4, ∑ Q : Fin 4,
            (tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q) ^ 2 := by
    intro ψ
    rw [hBR_frame ψ]
    let b_fn : Fin 4 → Fin 4 → ℝ := fun P Q =>
      tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q
    let r_fn4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d =>
      tensorFrame13 (E ψ) (Ei ψ) (riemann4 g (ΦZ ψ (Ψ₀ r q))) a b c d
    have h4sq : ∀ x₁ x₂ x₃ x₄ : ℝ,
        (x₁ - x₂ - x₃ - x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := fun x₁ x₂ x₃ x₄ => by
      nlinarith [sq_nonneg (x₁ + x₂), sq_nonneg (x₁ + x₃), sq_nonneg (x₁ + x₄),
        sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
    have hterm_le : ∀ (f_b : Fin 4 → ℝ) (f_r : Fin 4 → ℝ),
        (∀ L, |f_r L| ≤ C_geom) →
        (∀ L, (f_b L) ^ 2 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2) →
        (∑ L : Fin 4, f_b L * f_r L) ^ 2 ≤
          16 * C_geom ^ 2 * ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2 := by
      intro f_b f_r hr_le hb_le
      have hcs : (∑ L : Fin 4, f_b L * f_r L) ^ 2 ≤ 4 * ∑ L : Fin 4, (f_b L * f_r L) ^ 2 := by
        simp only [Fin.sum_univ_four]
        nlinarith [sq_nonneg (f_b 0 * f_r 0 - f_b 1 * f_r 1),
          sq_nonneg (f_b 0 * f_r 0 - f_b 2 * f_r 2), sq_nonneg (f_b 0 * f_r 0 - f_b 3 * f_r 3),
          sq_nonneg (f_b 1 * f_r 1 - f_b 2 * f_r 2), sq_nonneg (f_b 1 * f_r 1 - f_b 3 * f_r 3),
          sq_nonneg (f_b 2 * f_r 2 - f_b 3 * f_r 3)]
      have h1 : ∑ L : Fin 4, (f_b L * f_r L) ^ 2 ≤ ∑ L : Fin 4, C_geom ^ 2 * (f_b L) ^ 2 := by
        refine Finset.sum_le_sum fun L _ => ?_
        have hr2 : (f_r L) ^ 2 ≤ C_geom ^ 2 := by
          rw [← sq_abs (f_r L)]
          nlinarith [hr_le L, abs_nonneg (f_r L), hCg]
        nlinarith [sq_nonneg (f_b L), hr2]
      have h2 : ∑ L : Fin 4, (f_b L) ^ 2 ≤ 4 * ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2 := by
        calc ∑ L : Fin 4, (f_b L) ^ 2
            ≤ ∑ _L : Fin 4, (∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2) :=
              Finset.sum_le_sum fun L _ => hb_le L
          _ = 4 * ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2 := by simp
      rw [← Finset.mul_sum] at h1
      have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg C_geom)
      nlinarith [hcs, h1, hm]
    have hsub_P : ∀ P₀ L : Fin 4, (b_fn P₀ L) ^ 2 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2 := by
      intro P₀ L
      exact le_trans (Finset.single_le_sum (fun Q _ => sq_nonneg (b_fn P₀ Q)) (mem_univ L))
        (Finset.single_le_sum (fun P _ => Finset.sum_nonneg fun Q _ => sq_nonneg (b_fn P Q))
          (mem_univ P₀))
    have hsub_Q : ∀ L Q₀ : Fin 4, (b_fn L Q₀) ^ 2 ≤ ∑ P : Fin 4, ∑ Q : Fin 4, (b_fn P Q) ^ 2 := by
      intro L Q₀
      have h1 : (b_fn L Q₀) ^ 2 ≤ ∑ Q : Fin 4, (b_fn L Q) ^ 2 :=
        Finset.single_le_sum (fun Q _ => sq_nonneg (b_fn L Q)) (mem_univ Q₀)
      exact le_trans h1
        (Finset.single_le_sum (fun P _ => Finset.sum_nonneg fun Q _ => sq_nonneg (b_fn P Q))
          (mem_univ L))
    have t1 := hterm_le (fun L => b_fn A L) (fun L => r_fn4 L B C D)
      (fun L => hRiem_bd ψ L B C D) (fun L => hsub_P A L)
    have t2 := hterm_le (fun L => b_fn L B) (fun L => r_fn4 A L C D)
      (fun L => hRiem_bd ψ A L C D) (fun L => hsub_Q L B)
    have t3 := hterm_le (fun L => b_fn L C) (fun L => r_fn4 A B L D)
      (fun L => hRiem_bd ψ A B L D) (fun L => hsub_Q L C)
    have t4 := hterm_le (fun L => b_fn L D) (fun L => r_fn4 A B C L)
      (fun L => hRiem_bd ψ A B C L) (fun L => hsub_Q L D)
    have hcomb := h4sq (∑ L, b_fn A L * r_fn4 L B C D) (∑ L, b_fn L B * r_fn4 A L C D)
      (∑ L, b_fn L C * r_fn4 A B L D) (∑ L, b_fn L D * r_fn4 A B C L)
    exact le_trans hcomb (le_trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) (by norm_num))
      (le_of_eq (by dsimp only [b_fn]; ring)))
  have hBE_cont : ∀ P Q : Fin 4,
      Continuous (fun ψ => tensorFrame11 (E ψ) (Ei ψ) (B_IK (ΦZ ψ (Ψ₀ r q))) P Q) := by
    intro P Q; unfold tensorFrame11
    exact continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun b _ =>
      ((hEi_cont P s).mul (((hB_sm s b).continuousOn).comp_continuous hcurve_cont hcurve_U)).mul
        (hE_cont b Q)
  have hW_cont : Continuous W_E := by
    have hfn : W_E = fun ψ => R'_E ψ + BR_E ψ := funext hW_decomp
    rw [hfn]; exact hR'_cont.add hBR_cont
  have hl2 := l2_circleAvg_and_pythagoras_of_pt_sq_le (K := 256 * C_geom ^ 2)
    (by positivity) hW_cont hBR_cont hBE_cont hW_avg hBR_sq
  refine ⟨hW_avg, hl2.1, ?_⟩
  simpa only [show (2 : ℝ) * (256 * C_geom ^ 2) = 512 * C_geom ^ 2 by ring] using hl2.2


/-! ### Part 4A: `ΦT`-Isometry Invariance, Boosted-Dilation Pullback Factorization, and Row/Column-0 Null Gauge of `g_pb⁻¹` -/

/-- Stationary isometry `ΦT s` preserves `ikDeformB4`, `ikCurlP4`, and `ikModifiedCurvature4`
everywhere on `U` (`0 sorry`). -/
theorem ikSystem_flowT_pullback_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ΦT : ∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν)
    (hKillT : IsKillingField4 T g U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (s : ℝ) {y : Vec4} (hy : y ∈ U) :
    let J := jacobianMat4 (ΦT s) y
    (∀ σ b : Fin 4,
      tensorFrame11 J J⁻¹ (ikDeformB4 g Z A_aux (ΦT s y)) σ b =
        ikDeformB4 g Z A_aux y σ b) ∧
    (∀ σ b α : Fin 4,
      tensorFrame12 J J⁻¹ (ikCurlP4 g Z A_aux (ΦT s y)) σ b α =
        ikCurlP4 g Z A_aux y σ b α) ∧
    (∀ σ ρ μ ν : Fin 4,
      tensorFrame13 J J⁻¹ (ikModifiedCurvature4 g Z A_aux (ΦT s y)) σ ρ μ ν =
        ikModifiedCurvature4 g Z A_aux y σ ρ μ ν) := by
  intro J
  have hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U :=
    fun μ ν => (hg μ ν).differentiableOn (by simp)
  have hIsoT : ∀ t : ℝ, ∀ w ∈ U, pullbackSym2_4 (ΦT t) g w = g w :=
    pullbackSym2_4_eq_of_isKillingField4 hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hg_diff hKillT
  have hJT := hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hy
  have hdet_J : J.det ≠ 0 := (hJT.2.1 s).1
  have hdet_gy : (g (ΦT s y)).det ≠ 0 := hdet_g _ (hΦT_U s hy)
  have hΦT_s_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ΦT s) U :=
    hΦT_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨trivial, hw⟩
  have hg_ev : pullbackSym2_4 (ΦT s) g =ᶠ[nhds y] g := by
    filter_upwards [hOpenU.mem_nhds hy] with w hw using hIsoT s w hw
  have hA_ev : pullbackSym2_4 (ΦT s) A_aux =ᶠ[nhds y] A_aux := by
    filter_upwards [hOpenU.mem_nhds hy] with w hw
    ext μ ν; exact hA_ΦT s w hw μ ν
  have hlie_on : ∀ w ∈ U, ∀ p q : Fin 4,
      lieDerivMetric4 Z (pullbackSym2_4 (ΦT s) g) w p q =
        pullbackSym2_4 (ΦT s) (lieDerivMetric4 Z g) w p q := by
    intro w hw p q
    have hev_w : ∀ μ ν : Fin 4,
        (fun u => pullbackSym2_4 (ΦT s) g u μ ν) =ᶠ[nhds w] fun u => g u μ ν := by
      intro μ ν
      filter_upwards [hOpenU.mem_nhds hw] with u hu using congr_fun (congr_fun (hIsoT s u hu) μ) ν
    have hl_eq : lieDerivMetric4 Z (pullbackSym2_4 (ΦT s) g) w p q = lieDerivMetric4 Z g w p q := by
      unfold lieDerivMetric4
      rw [hIsoT s w hw]
      have hp : ∀ σ : Fin 4,
          pderiv4 σ (fun u => pullbackSym2_4 (ΦT s) g u p q) w = pderiv4 σ (fun u => g u p q) w :=
        fun σ => by unfold pderiv4; rw [(hev_w p q).fderiv_eq]
      simp_rw [hp]
    rw [hl_eq]
    exact (pullbackSym2_4_flowT_lieDerivMetric4_eq hOpenU hg_diff hΦT_sm hΦT_U hΦT_zero hΦT_add
      hΦT_gen hKillT hΦZ_sm hΦZ_U hΦZ_zero hΦZ_gen hFlows s hw p q).symm
  have hB_eq : ∀ σ b : Fin 4,
      tensorFrame11 J J⁻¹ (ikDeformB4 g Z A_aux (ΦT s y)) σ b =
        ikDeformB4 g Z A_aux y σ b := by
    intro σ b
    have h1 := ikDeformB4_pullbackSym2_4_eq (Ξ := ΦT s) (g := g) (A_aux := A_aux)
      (Z := Z) (Z_pb := Z) (z := y) hdet_J hdet_gy (hlie_on y hy) σ b
    have h2 : ikDeformB4 (pullbackSym2_4 (ΦT s) g) Z (pullbackSym2_4 (ΦT s) A_aux) y σ b =
        ikDeformB4 g Z A_aux y σ b := by
      unfold ikDeformB4
      rw [hIsoT s y hy]
      have hl : ∀ τ : Fin 4,
          lieDerivMetric4 Z (pullbackSym2_4 (ΦT s) g) y b τ = lieDerivMetric4 Z g y b τ := fun τ => by
        rw [hlie_on y hy b τ, pullbackSym2_4_flowT_lieDerivMetric4_eq hOpenU hg_diff hΦT_sm hΦT_U
          hΦT_zero hΦT_add hΦT_gen hKillT hΦZ_sm hΦZ_U hΦZ_zero hΦZ_gen hFlows s hy b τ]
      simp_rw [hl, hA_ΦT s y hy]
    unfold tensorFrame11
    linarith [h1, h2]
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun c _ => (hZ_coord c).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hg p q) c)).add
      (ContDiffOn.sum fun c _ => (hg c q).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) p))).add
      (ContDiffOn.sum fun c _ => (hg p c).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) q))
  have hP_eq : ∀ σ b α : Fin 4,
      tensorFrame12 J J⁻¹ (ikCurlP4 g Z A_aux (ΦT s y)) σ b α =
        ikCurlP4 g Z A_aux y σ b α := by
    intro σ b α
    have h1 := ikCurlP4_pullbackSym2_4_eq hOpenU hOpenU hΦT_s_sm (hΦT_U s)
      hg hSymm hdet_g hA hpi_sm hlie_on hy hdet_J σ b α
    have hcov_g : ∀ (S₁ S₂ : Sym2Field4), (S₁ =ᶠ[nhds y] S₂) →
        ∀ c p q : Fin 4, covDerivSym2_4 (pullbackSym2_4 (ΦT s) g) S₁ y c p q =
          covDerivSym2_4 g S₂ y c p q := by
      intro S₁ S₂ hS c p q
      unfold covDerivSym2_4
      have hΓ : ∀ l m n : Fin 4,
          christoffel4 (pullbackSym2_4 (ΦT s) g) y l m n = christoffel4 g y l m n := by
        intro l m n; unfold christoffel4
        rw [hg_ev.self_of_nhds]
        have hp : ∀ d e f : Fin 4,
            pderiv4 d (fun w => pullbackSym2_4 (ΦT s) g w e f) y = pderiv4 d (fun w => g w e f) y :=
          fun d e f => by
            unfold pderiv4
            have hef : (fun u => pullbackSym2_4 (ΦT s) g u e f) =ᶠ[nhds y] fun u => g u e f :=
              hg_ev.mono fun u hu => congr_fun (congr_fun hu e) f
            rw [hef.fderiv_eq]
        simp_rw [hp]
      have hpS : pderiv4 c (fun w => S₁ w p q) y = pderiv4 c (fun w => S₂ w p q) y := by
        unfold pderiv4
        have hpq : (fun u => S₁ u p q) =ᶠ[nhds y] fun u => S₂ u p q :=
          hS.mono fun u hu => congr_fun (congr_fun hu p) q
        rw [hpq.fderiv_eq]
      have hptS : ∀ m n : Fin 4, S₁ y m n = S₂ y m n :=
        fun m n => congr_fun (congr_fun hS.self_of_nhds m) n
      rw [hpS]; simp_rw [hΓ, hptS]
    have hlie_ev : lieDerivMetric4 Z (pullbackSym2_4 (ΦT s) g) =ᶠ[nhds y] lieDerivMetric4 Z g := by
      filter_upwards [hOpenU.mem_nhds hy] with w hw
      ext p q
      rw [hlie_on w hw p q, pullbackSym2_4_flowT_lieDerivMetric4_eq hOpenU hg_diff hΦT_sm hΦT_U
        hΦT_zero hΦT_add hΦT_gen hKillT hΦZ_sm hΦZ_U hΦZ_zero hΦZ_gen hFlows s hw p q]
    have h2 : ikCurlP4 (pullbackSym2_4 (ΦT s) g) Z (pullbackSym2_4 (ΦT s) A_aux) y σ b α =
        ikCurlP4 g Z A_aux y σ b α := by
      unfold ikCurlP4
      rw [hIsoT s y hy]
      simp_rw [hcov_g _ _ hlie_ev, hcov_g _ _ hA_ev]
    unfold tensorFrame12
    linarith [h1, h2]
  refine ⟨hB_eq, hP_eq, fun σ ρ μ ν => ?_⟩
  have hlieR := pullback13_flowT_lieDerivRiemann4_eq hOpenU hg hSymm hdet_g hΦT_sm hΦT_U
    hΦT_zero hΦT_add hΦT_gen hKillT hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows s hy σ ρ μ ν
  have hR_pb : tensorFrame13 J J⁻¹ (riemann4 g (ΦT s y)) = riemann4 g y := by
    ext a b c d
    have h1 := riemann4_pullbackSym2_4_eq hOpenU hOpenU hΦT_s_sm (hΦT_U s)
      hg hSymm hdet_g hy hdet_J a b c d
    have h2 : riemann4 (pullbackSym2_4 (ΦT s) g) y a b c d = riemann4 g y a b c d := by
      have hΓ_ev : ∀ l m n : Fin 4,
          (fun w => christoffel4 (pullbackSym2_4 (ΦT s) g) w l m n) =ᶠ[nhds y]
            fun w => christoffel4 g w l m n := by
        intro l m n
        filter_upwards [hOpenU.mem_nhds hy] with w hw
        unfold christoffel4
        rw [hIsoT s w hw]
        have hp : ∀ d' e' f' : Fin 4,
            pderiv4 d' (fun u => pullbackSym2_4 (ΦT s) g u e' f') w =
              pderiv4 d' (fun u => g u e' f') w := fun d' e' f' => by
          unfold pderiv4
          have hev_u : (fun u => pullbackSym2_4 (ΦT s) g u e' f') =ᶠ[nhds w] fun u => g u e' f' := by
            filter_upwards [hOpenU.mem_nhds hw] with u hu using congr_fun (congr_fun (hIsoT s u hu) e') f'
          rw [hev_u.fderiv_eq]
        simp_rw [hp]
      unfold riemann4
      have hpΓ : ∀ d' l m n : Fin 4,
          pderiv4 d' (fun w => christoffel4 (pullbackSym2_4 (ΦT s) g) w l m n) y =
            pderiv4 d' (fun w => christoffel4 g w l m n) y := fun d' l m n => by
        unfold pderiv4; rw [(hΓ_ev l m n).fderiv_eq]
      have hptΓ : ∀ l m n : Fin 4,
          christoffel4 (pullbackSym2_4 (ΦT s) g) y l m n = christoffel4 g y l m n :=
        fun l m n => (hΓ_ev l m n).self_of_nhds
      simp_rw [hpΓ, hptΓ]
    unfold tensorFrame13
    linarith [h1, h2]
  have hend := endomorphAct13_4_pullback (J := J) hdet_J
    (M_pb := ikDeformB4 g Z A_aux) (M := ikDeformB4 g Z A_aux)
    (T_pb := riemann4 g) (T := riemann4 g) (z := y) (x := ΦT s y)
    (fun a b => (hB_eq a b).symm)
    (fun a b c d => (congr_fun (congr_fun (congr_fun (congr_fun hR_pb a) b) c) d).symm)
    σ ρ μ ν
  unfold tensorFrame13
  have hpt : ∀ a b c d : Fin 4,
      ikModifiedCurvature4 g Z A_aux (ΦT s y) a b c d =
        lieDerivRiemann4 Z g (ΦT s y) a b c d +
          endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦT s y) a b c d :=
    fun a b c d => ikModifiedCurvature4_eq_add_endomorphAct13 g Z A_aux (ΦT s y) a b c d
  simp_rw [hpt]
  have hsplit :
      (∑ a, ∑ b, ∑ c, ∑ d,
        J⁻¹ σ a *
          (lieDerivRiemann4 Z g (ΦT s y) a b c d +
            endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦT s y) a b c d) *
          J b ρ * J c μ * J d ν) =
      (∑ a, ∑ b, ∑ c, ∑ d, J⁻¹ σ a * lieDerivRiemann4 Z g (ΦT s y) a b c d * J b ρ * J c μ * J d ν) +
      (∑ a, ∑ b, ∑ c, ∑ d,
        J⁻¹ σ a * endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦT s y) a b c d *
          J b ρ * J c μ * J d ν) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit, hlieR, ← hend, ← ikModifiedCurvature4_eq_add_endomorphAct13]

/-- Exact factorization of the `(1, 3)` boosted-dilation pullback of `ikModifiedCurvature4`
everywhere on `dilationBox4` into the `r_*`-independent chart adapter `sphereGraphAdapterMat4`
and the phase-frame evaluation `W_E(r_* w₁, κ(w₂, w₃), ψ - Ω_rot r_*⁻¹ w₀)` (`0 sorry`). -/
theorem boostDilation_pullback13_ikModifiedCurvature4_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ΦT : ∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν)
    (hKillT : IsKillingField4 T g U)
    (hΦT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦT) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦT_zero : ∀ z ∈ U, ΦT 0 z = z)
    (hΦT_add : ∀ s₁ s₂ : ℝ, ∀ z ∈ U, ΦT (s₁ + s₂) z = ΦT s₁ (ΦT s₂ z))
    (hΦT_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun s => ΦT s z σ) (T z σ) 0)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ z ∈ U, ΦZ 0 z = z)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, ΦZ (θ₁ + θ₂) z = ΦZ θ₁ (ΦZ θ₂ z))
    (hΦZ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ z σ) (Z z σ) 0)
    (hFlows : ∀ s θ : ℝ, ∀ z ∈ U, ΦT s (ΦZ θ z) = ΦZ θ (ΦT s z))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (k : Fin 3) (σ_s : Bool) (ψ : ℝ) {r_star : ℝ}
    (hr_ne : r_star ≠ 0) (hr_le : |r_star| ≤ r_reg / 3)
    {w : Vec4} (hw : w ∈ dilationBox4) (e a b d : Fin 4) :
    let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    let D := sphereGraphAdapterMat4 a₀ k σ_s w
    let r := r_star * w 1
    let q := sphereGraphChart k σ_s (w 2) (w 3)
    let θ := ψ - Ω_rot * r_star⁻¹ * w 0
    tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹
      (ikModifiedCurvature4 g Z A_aux (Ξ w)) e a b d =
    tensorFrame13 D D⁻¹
      (fun A B C F =>
        tensorFrame13
          (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q θ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q θ)
          (ikModifiedCurvature4 g Z A_aux (ΦZ θ (Ψ₀ r q))) A B C F)
      e a b d := by
  intro Ξ D r q θ
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hr_le_r0 : |r_star| ≤ r₀ / 2 := le_trans hr_le (by linarith)
  have hJac := (jacobianMat4_and_pullbackVec4_collarBoostDilation4_eq (Ω_rot := Ω_rot)
    hOpenU hOpen_S2 hS2_S2 ha₀ hr₀ hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
    hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
    hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 k σ_s ψ hr_ne hr_le_r0).1 w hw
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
  have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
  have hr_ne' : r ≠ 0 := mul_ne_zero hr_ne hw1_pos.ne'
  have hr_reg_pos : 0 < r_reg := by
    have h1 : 0 < |r_star| := abs_pos.mpr hr_ne
    linarith
  have hr_reg_mem : r ∈ Ioo (-r_reg) r_reg := by
    have hw1_abs : |w 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
    have hp : |r_star * w 1| < r_reg := by
      rw [abs_mul]
      calc |r_star| * |w 1| ≤ (r_reg / 3) * (3 / 2) :=
            mul_le_mul hr_le hw1_abs.le (abs_nonneg _) (by linarith)
        _ < r_reg := by linarith
    exact abs_lt.mp hp
  have hr_r0_mem : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  let s := r_star⁻¹ * w 0
  let p₁ := ΦZ θ (Ψ₀ r q)
  have hp₁_U : p₁ ∈ U := hΦZ_U θ (hΨ₀_U r hr_r0_mem q (hS2_S2 hq_S2))
  have hE_eq : jacobianMat4 (ΦZ θ) (Ψ₀ r q) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q θ := by
    rw [boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_S2 ha₀ hr₀
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 θ hr_r0_mem (hS2_S2 hq_S2)]
    rfl
  let JT := jacobianMat4 (ΦT s) p₁
  let Eθ := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q θ
  let Eiθ := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q θ
  have hJ_fact : jacobianMat4 Ξ w = (JT * Eθ) * D := by
    dsimp only [JT, Eθ, D, p₁, s, r, q, θ]
    have hj : jacobianMat4 Ξ w =
        jacobianMat4 (ΦT (r_star⁻¹ * w 0)) (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0) (Ψ₀ (r_star * w 1) q)) *
          (jacobianMat4 (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0)) (Ψ₀ (r_star * w 1) q) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1) q) *
          sphereGraphAdapterMat4 a₀ k σ_s w := by
      simpa only [Matrix.mul_assoc] using hJac
    rw [hj, hE_eq]
  have hJT_det : JT.det ≠ 0 :=
    ((hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hp₁_U).2.1 s).1
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hmulE := collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) θ hr_ne' hq_nsq (hdet_M r hr_reg_mem _ (hrot_O θ (hS2_O hq_S2)))
  have hD_det : D.det ≠ 0 := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw
  have hJ_inv : (jacobianMat4 Ξ w)⁻¹ = D⁻¹ * (Eiθ * JT⁻¹) := by
    have hright : ((JT * Eθ) * D) * (D⁻¹ * (Eiθ * JT⁻¹)) = 1 := by
      have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
      have hJT_mul : JT * JT⁻¹ = 1 := Matrix.mul_nonsing_inv JT (isUnit_iff_ne_zero.mpr hJT_det)
      calc ((JT * Eθ) * D) * (D⁻¹ * (Eiθ * JT⁻¹))
          = JT * Eθ * (D * D⁻¹) * Eiθ * JT⁻¹ := by simp only [Matrix.mul_assoc]
        _ = JT * (Eθ * Eiθ) * JT⁻¹ := by rw [hD_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = JT * JT⁻¹ := by rw [hmulE.1, Matrix.mul_one]
        _ = 1 := hJT_mul
    rw [hJ_fact]
    exact Matrix.inv_eq_right_inv hright
  have hΞ_pt : Ξ w = ΦT s p₁ := rfl
  rw [hJ_inv, hJ_fact, hΞ_pt,
      tensorFrame13_mul_eq (JT * Eθ) D D⁻¹ (Eiθ * JT⁻¹)]
  refine congr_arg (fun T_mid => tensorFrame13 D D⁻¹ T_mid e a b d) ?_
  ext A B C F
  rw [tensorFrame13_mul_eq JT Eθ Eiθ JT⁻¹]
  have hflowT := (ikSystem_flowT_pullback_eq hOpenU hg hSymm hdet_g hZ hA hA_ΦT hKillT
    hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows s hp₁_U).2.2
  have hcongr : (fun a' b' c' d' =>
        tensorFrame13 JT JT⁻¹ (ikModifiedCurvature4 g Z A_aux (ΦT s p₁)) a' b' c' d') =
      ikModifiedCurvature4 g Z A_aux p₁ := by
    ext a' b' c' d'; exact hflowT a' b' c' d'
  rw [hcongr]

/-- Exact `ψ`-independence of row `0` and column `0` of `(pullbackSym2_4 Ξ_ψ g z_base)⁻¹` on
`dilationBaseSlice4`, forcing `circleFluct ((g_pb(·) z_base)⁻¹ β α) = 0` whenever `β = 0` or `α = 0`
(`0 sorry`). -/
theorem boostDilation_gpb_inv_row0_col0_eq
    {U : Set Vec4} {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} (hS2_O : unitSphere2 ⊆ O_S2)
    {Ω_rot a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (_hr₀ : 0 < r₀)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (g (Ψ₀ r q)) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (k : Fin 3) (σ_s : Bool) {r_star : ℝ} (hr_mem : r_star ∈ Ioo (-r₀) r₀) (hr_ne : r_star ≠ 0)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_pt : ∀ ψ : ℝ,
      collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star z_base =
        ΦZ ψ (Ψ₀ r_star (sphereGraphChart k σ_s (z_base 2) (z_base 3))))
    (hJ_eq : ∀ ψ : ℝ,
      jacobianMat4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) z_base =
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star
          (sphereGraphChart k σ_s (z_base 2) (z_base 3)) ψ *
          sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hgpb_det : ∀ ψ : ℝ,
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base).det ≠ 0) :
    let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
    let Γ₀ := a₀ ^ 2 * (1 + (q 2) ^ 2)
    (∀ (ψ : ℝ) (b : Fin 4),
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base)⁻¹ 0 b =
        if b = 1 then Γ₀⁻¹ else 0) ∧
    (∀ (ψ : ℝ) (a : Fin 4),
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base)⁻¹ a 0 =
        if a = 1 then Γ₀⁻¹ else 0) ∧
    (∀ (ψ : ℝ) (β α : Fin 4), (β = 0 ∨ α = 0) →
      circleFluct
        (fun θ =>
          (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star) g z_base)⁻¹ β α)
        ψ = 0) := by
  intro q Γ₀
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hz1 : z_base 1 = 1 := hzb.2.1
  have hξ : (z_base 2) ^ 2 + (z_base 3) ^ 2 < 7 / 8 := by linarith [hzb.2.2]
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hξ])
  have horth := sphereGraphChart_orth_and_area k σ_s hξ
  let u₁ := sphereGraphDu1 k σ_s (z_base 2) (z_base 3)
  let u₂ := sphereGraphDu2 k σ_s (z_base 2) (z_base 3)
  let D := sphereGraphAdapterMat4 a₀ k σ_s z_base
  have hΓ₀_ne : Γ₀ ≠ 0 := by dsimp [Γ₀]; positivity
  have hgpb_col1 : ∀ (ψ : ℝ) (a : Fin 4),
      pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base a 1 =
        if a = 0 then Γ₀ else 0 := by
    intro ψ a
    let q' := rotZ3 ψ q
    have hq'_S2 : q' ∈ unitSphere2 := rotZ3_mem_unitSphere2 ψ hq_S2
    have hq'_sum : (q' 0) ^ 2 + (q' 1) ^ 2 + (q' 2) ^ 2 = 1 := unitSphere2_sq_sum hq'_S2
    have hx_eq : collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star z_base = Ψ₀ r_star q' := by
      rw [hΞ_pt ψ, hΨ₀_eq ψ r_star hr_mem q (hS2_O hq_S2)]
    have hx_U : Ψ₀ r_star q' ∈ U := hΨ₀_U r_star hr_mem q' (hS2_O hq'_S2)
    have hgs : ∀ m n : Fin 4, g (Ψ₀ r_star q') m n = g (Ψ₀ r_star q') n m := fun m n => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm _ hx_U) n) m
    let RD := rotZMat4 ψ * D
    have hJ_rew : jacobianMat4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) z_base =
        boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q' * RD := by
      rw [hJ_eq ψ]; dsimp only [collarPhaseFrameMat4, RD, D, q', q]; simp only [Matrix.mul_assoc]
    have hRD0 : ∀ c : Fin 4, RD c 0 = if c = 3 then 1 else 0 := fun c => by
      dsimp only [RD]; rw [Matrix.mul_apply, Fin.sum_univ_four]
      dsimp only [D, sphereGraphAdapterMat4]; rw [hz1]
      fin_cases c <;> simp [rotZMat4]
    have hRD1 : ∀ c : Fin 4, RD c 1 = Γ₀ * padVec3_4 q' c := fun c => by
      dsimp only [RD]; rw [Matrix.mul_apply, Fin.sum_univ_four]
      dsimp only [D, sphereGraphAdapterMat4, q', q, Γ₀]; rw [hz1, inv_one, one_mul]
      fin_cases c <;> simp [rotZMat4, rotZ3, mkVec3, padVec3_4] <;> ring
    have hRD2 : ∀ c : Fin 4, RD c 2 = padVec3_4 (rotZ3 ψ u₁) c := fun c => by
      dsimp only [RD]; rw [Matrix.mul_apply, Fin.sum_univ_four]
      dsimp only [D, sphereGraphAdapterMat4, u₁]
      fin_cases c <;> simp [rotZMat4, rotZ3, mkVec3, padVec3_4, sub_eq_add_neg]
    have hRD3 : ∀ c : Fin 4, RD c 3 = padVec3_4 (rotZ3 ψ u₂) c := fun c => by
      dsimp only [RD]; rw [Matrix.mul_apply, Fin.sum_univ_four]
      dsimp only [D, sphereGraphAdapterMat4, u₂]
      fin_cases c <;> simp [rotZMat4, rotZ3, mkVec3, padVec3_4, sub_eq_add_neg]
    let M_F := boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q'
    have hcol0 : ∀ ν : Fin 4, (M_F * RD) ν 0 =
        r_star⁻¹ * collarHorizonGen4 T Z Ω_rot (Ψ₀ r_star q') ν := fun ν => by
      dsimp only [M_F, boostFrameMat4]
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
      have hBS0 : ∀ b : Fin 4, (boostScaleMat4 r_star q' * RD) b 0 = if b = 3 then r_star⁻¹ else 0 :=
        fun b => by
          rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [hRD0]
          fin_cases b <;> simp [boostScaleMat4]
      simp [hBS0, collarRegFrameMat4, collarRegVec4, mul_comm]
    have hcol1 : ∀ ν : Fin 4, (M_F * RD) ν 1 =
        (r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν := fun ν => by
      have hSB_q' : ∀ b : Fin 4,
          (boostScaleMat4 r_star q' * RD) b 1 = (r_star * Γ₀) * padVec3_4 q' b := fun b => by
        rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [hRD1]
        dsimp only [boostScaleMat4]; rw [hq'_sum, div_one]
        fin_cases b <;> simp [padVec3_4] <;> linear_combination (r_star - 1) * Γ₀ * (q' _) * hq'_sum
      calc (M_F * RD) ν 1
          = (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q' * (boostScaleMat4 r_star q' * RD)) ν 1 := by
              dsimp only [M_F, boostFrameMat4]; simp only [Matrix.mul_assoc]
        _ = (r_star * Γ₀) *
              (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q' *ᵥ padVec3_4 q') ν := by
              rw [Matrix.mul_apply]; simp only [hSB_q', Matrix.mulVec, dotProduct, Fin.sum_univ_four]
              ring
        _ = (r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν := by
              rw [collarRegFrameMat4_mulVec_rad hq'_S2 ν]
    have hcol_tan : ∀ (v : Vec3) (col : Fin 4),
        (∀ c : Fin 4, RD c col = padVec3_4 v c) →
        @inner ℝ Vec3 _ q' v = 0 →
        ∀ ν : Fin 4, (M_F * RD) ν col = (fderiv ℝ (Ψ₀ r_star) q' v) ν := by
      intro v col hRDv hqv ν
      have hqv_dot : q' 0 * v 0 + q' 1 * v 1 + q' 2 * v 2 = 0 := by
        rwa [vec3_inner_eq_sum, Fin.sum_univ_three] at hqv
      have hSB_v : ∀ b : Fin 4, (boostScaleMat4 r_star q' * RD) b col = padVec3_4 v b := fun b => by
        rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [hRDv]
        dsimp only [boostScaleMat4]; rw [hq'_sum, div_one]
        fin_cases b <;> simp [padVec3_4] <;> linear_combination (r_star - 1) * (q' _) * hqv_dot
      calc (M_F * RD) ν col
          = (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q' * (boostScaleMat4 r_star q' * RD)) ν col := by
              dsimp only [M_F, boostFrameMat4]; simp only [Matrix.mul_assoc]
        _ = (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q' *ᵥ padVec3_4 v) ν := by
              rw [Matrix.mul_apply]; simp only [hSB_v]; rfl
        _ = (fderiv ℝ (Ψ₀ r_star) q' v) ν := collarRegFrameMat4_mulVec_tan hqv ν
    have horth1' : @inner ℝ Vec3 _ q' (rotZ3 ψ u₁) = 0 := by
      rw [rotZ3_inner]; exact horth.1
    have horth2' : @inner ℝ Vec3 _ q' (rotZ3 ψ u₂) = 0 := by
      rw [rotZ3_inner]; exact horth.2.1
    have hpb_entry :
        pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base a 1 =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ r_star q') μ ν * (M_F * RD) μ a * (M_F * RD) ν 1 := by
      unfold pullbackSym2_4
      rw [hJ_rew, hx_eq]
      generalize M_F * RD = L_mat
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [hpb_entry]; simp_rw [hcol1]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hcol0]
      have hpull : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ r_star q') μ ν *
              (r_star⁻¹ * collarHorizonGen4 T Z Ω_rot (Ψ₀ r_star q') μ) *
              ((r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν)) =
          (r_star⁻¹ * (r_star * Γ₀)) *
            bilinForm4 (g (Ψ₀ r_star q')) (collarHorizonGen4 T Z Ω_rot (Ψ₀ r_star q'))
              (L₀ (Ψ₀ r_star q')) := by
        unfold bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [hpull, hKL₀ r_star hr_mem q' (hS2_O hq'_S2)]
      field_simp [hr_ne]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, hcol1]
      have hpull : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ r_star q') μ ν *
              ((r_star * Γ₀) * L₀ (Ψ₀ r_star q') μ) *
              ((r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν)) =
          (r_star * Γ₀) ^ 2 * quadForm4 (g (Ψ₀ r_star q')) (L₀ (Ψ₀ r_star q')) := by
        unfold quadForm4 bilinForm4; simp only [Fin.sum_univ_four]; ring
      rw [hpull, hL₀_null _ hx_U, mul_zero]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hcol_tan (rotZ3 ψ u₁) 2 hRD2 horth1']
      have hpull : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ r_star q') μ ν *
              (fderiv ℝ (Ψ₀ r_star) q' (rotZ3 ψ u₁)) μ *
              ((r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν)) =
          (r_star * Γ₀) *
            bilinForm4 (g (Ψ₀ r_star q')) (L₀ (Ψ₀ r_star q'))
              (fderiv ℝ (Ψ₀ r_star) q' (rotZ3 ψ u₁)) := by
        unfold bilinForm4
        rw [Finset.mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by rw [hgs μ ν]; ring
      rw [hpull, hL₀_orth r_star hr_mem q' (hS2_O hq'_S2) _ horth1', mul_zero]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hcol_tan (rotZ3 ψ u₂) 3 hRD3 horth2']
      have hpull : (∑ μ : Fin 4, ∑ ν : Fin 4,
            g (Ψ₀ r_star q') μ ν *
              (fderiv ℝ (Ψ₀ r_star) q' (rotZ3 ψ u₂)) μ *
              ((r_star * Γ₀) * L₀ (Ψ₀ r_star q') ν)) =
          (r_star * Γ₀) *
            bilinForm4 (g (Ψ₀ r_star q')) (L₀ (Ψ₀ r_star q'))
              (fderiv ℝ (Ψ₀ r_star) q' (rotZ3 ψ u₂)) := by
        unfold bilinForm4
        rw [Finset.mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ => by rw [hgs μ ν]; ring
      rw [hpull, hL₀_orth r_star hr_mem q' (hS2_O hq'_S2) _ horth2', mul_zero]
  have hinv_col0 : ∀ (ψ : ℝ) (a : Fin 4),
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base)⁻¹ a 0 =
        if a = 1 then Γ₀⁻¹ else 0 := by
    intro ψ a
    let G := pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base
    have hmul : (G⁻¹ * G) a 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) a 1 := by
      rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr (hgpb_det ψ))]
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    simp only [G, hgpb_col1 ψ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hmul
    by_cases ha : a = 1
    · subst ha; simp only [↓reduceIte] at hmul ⊢
      exact eq_inv_of_mul_eq_one_left hmul
    · simp only [ha, ↓reduceIte] at hmul ⊢
      exact (mul_eq_zero.mp hmul).resolve_right hΓ₀_ne
  have hinv_row0 : ∀ (ψ : ℝ) (b : Fin 4),
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base)⁻¹ 0 b =
        if b = 1 then Γ₀⁻¹ else 0 := by
    intro ψ b
    let G := pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) g z_base
    have hG_symm : G.IsSymm := by
      change G.transpose = G
      unfold G pullbackSym2_4
      have hx_U : collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star z_base ∈ U := by
        rw [hΞ_pt ψ, hΨ₀_eq ψ r_star hr_mem q (hS2_O hq_S2)]
        exact hΨ₀_U r_star hr_mem _ (hS2_O (rotZ3_mem_unitSphere2 ψ hq_S2))
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hSymm _ hx_U).eq,
        Matrix.mul_assoc]
    have hGi_symm : (G⁻¹).transpose = G⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hG_symm.eq]
    have h1 : G⁻¹ 0 b = G⁻¹ b 0 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hGi_symm.symm 0) b
    rw [h1]
    exact hinv_col0 ψ b
  refine ⟨hinv_row0, hinv_col0, fun ψ β α h0 => ?_⟩
  have hconst : ∃ c₀ : ℝ, ∀ θ : ℝ,
      (pullbackSym2_4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star) g z_base)⁻¹ β α = c₀ := by
    rcases h0 with rfl | rfl
    · exact ⟨if α = 1 then Γ₀⁻¹ else 0, fun θ => hinv_row0 θ α⟩
    · exact ⟨if β = 1 then Γ₀⁻¹ else 0, fun θ => hinv_col0 θ β⟩
  rcases hconst with ⟨c₀, hc₀⟩
  unfold circleFluct circleAvg
  simp_rw [hc₀]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi_ne]; ring

/-! ### Part 4B: Coupled `256`-Wave / `480`-Transport Boosted Phase-Frame Profiles, Smoothness, Periodicity, and All-Order Horizon Decay -/

/-- Polynomial-in-`r` numerator `r • boostScaleMat4 r⁻¹ q` on `unitSphere2`, smooth across `r = 0`. -/
def scaledBoostInvMat4 (r : ℝ) (q : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b =>
    if a = 3 ∧ b = 3 then r ^ 2
    else (if a ≠ 3 ∧ a = b then r else 0) + (1 - r) * padVec3_4 q a * padVec3_4 q b

lemma boostScaleMat4_inv_eq_inv_mul_scaledBoostInvMat4 {r : ℝ} (hr : r ≠ 0) {q : Vec3}
    (hq : q ∈ unitSphere2) (a b : Fin 4) :
    boostScaleMat4 r⁻¹ q a b = r⁻¹ * scaledBoostInvMat4 r q a b := by
  have hq_sum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := unitSphere2_sq_sum hq
  dsimp only [boostScaleMat4, scaledBoostInvMat4]
  rw [hq_sum, div_one, inv_inv]
  fin_cases a <;> fin_cases b <;>
    simp [padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three] <;>
    field_simp [hr]

lemma collarPhaseFrame_eq_inv_mul_scaled
    {T Z L₀ : VecField4} {Ω_rot : ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {r : ℝ} (hr : r ≠ 0) {q : Vec3} (hq : q ∈ unitSphere2) (ψ : ℝ) :
    let q' := rotZ3 ψ q
    collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ =
      r⁻¹ • (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' * scaledBoostMat4 r q' * rotZMat4 ψ) ∧
    collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ =
      r⁻¹ • (rotZMat4 (-ψ) * scaledBoostInvMat4 r q' *
        (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q')⁻¹) := by
  intro q'
  have hq' : q' ∈ unitSphere2 := rotZ3_mem_unitSphere2 ψ hq
  refine ⟨?_, ?_⟩
  · unfold collarPhaseFrameMat4
    rw [boostFrameMat4_eq_inv_mul_reg_mul_scaled hr hq', Matrix.smul_mul]
  · ext a μ
    unfold collarPhaseFrameInvMat4 boostFrameInvMat4
    have hbinv : boostScaleMat4 r⁻¹ q' = r⁻¹ • scaledBoostInvMat4 r q' := by
      ext c d
      simpa [Matrix.smul_apply, smul_eq_mul] using
        boostScaleMat4_inv_eq_inv_mul_scaledBoostInvMat4 hr hq' c d
    change (rotZMat4 (-ψ) * (boostScaleMat4 r⁻¹ q' *
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q')⁻¹)) a μ = _
    rw [hbinv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]

/-- `256`-component index type `(A, B, C, D) ∈ (Fin 4)⁴` for `W_IK`. -/
abbrev WaveIdx4 : Type := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Explicit computable equivalence `WaveIdx4 ≃ Fin 256`. -/
def waveIdxEquiv : WaveIdx4 ≃ Fin 256 :=
  ((Equiv.prodCongrRight fun _ =>
      Equiv.prodCongrRight fun _ => finProdFinEquiv).trans
    ((Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv)).trans
    (finCongr rfl)

/-- `480`-component index type for `(B_E [16], (∇B)_E [64], r Ḃ_E [16], r (∇Ḃ)_E [64], P_E [64], (∇P)_E [256])`. -/
abbrev TransportIdx4 : Type :=
  (Fin 4 × Fin 4) ⊕
  (Fin 4 × Fin 4 × Fin 4) ⊕
  (Fin 4 × Fin 4) ⊕
  (Fin 4 × Fin 4 × Fin 4) ⊕
  (Fin 4 × Fin 4 × Fin 4) ⊕
  (Fin 4 × Fin 4 × Fin 4 × Fin 4)

def fin4x2Equiv : Fin 4 × Fin 4 ≃ Fin 16 :=
  finProdFinEquiv.trans (finCongr rfl)

def fin4x3Equiv : Fin 4 × Fin 4 × Fin 4 ≃ Fin 64 :=
  ((Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr rfl)

/-- Explicit computable equivalence `TransportIdx4 ≃ Fin 480`. -/
def transportIdxEquiv : TransportIdx4 ≃ Fin 480 :=
  let e5 : (Fin 4 × Fin 4 × Fin 4) ⊕ WaveIdx4 ≃ Fin 320 :=
    (Equiv.sumCongr fin4x3Equiv waveIdxEquiv).trans
      (finSumFinEquiv.trans (finCongr rfl))
  let e4 : (Fin 4 × Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4 × Fin 4) ⊕ WaveIdx4) ≃ Fin 384 :=
    (Equiv.sumCongr fin4x3Equiv e5).trans (finSumFinEquiv.trans (finCongr rfl))
  let e3 : (Fin 4 × Fin 4) ⊕
      ((Fin 4 × Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4 × Fin 4) ⊕ WaveIdx4)) ≃ Fin 400 :=
    (Equiv.sumCongr fin4x2Equiv e4).trans (finSumFinEquiv.trans (finCongr rfl))
  let e2 : (Fin 4 × Fin 4 × Fin 4) ⊕
      ((Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4 × Fin 4) ⊕ ((Fin 4 × Fin 4 × Fin 4) ⊕ WaveIdx4))) ≃
      Fin 464 :=
    (Equiv.sumCongr fin4x3Equiv e3).trans (finSumFinEquiv.trans (finCongr rfl))
  (Equiv.sumCongr fin4x2Equiv e2).trans (finSumFinEquiv.trans (finCongr rfl))

/-- Raw boosted phase-frame evaluation `W_E(r, q, ψ)_{A B C D}` at `x = Ψ₀ r (rotZ3 ψ q)`. -/
def collarWeylRaw4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (idx : WaveIdx4) (r : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  tensorFrame13
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (ikModifiedCurvature4 g Z A_aux (Ψ₀ r (rotZ3 ψ q)))
    idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

/-- Pole-free `256`-component zero-`S¹`-mean wave profile
`FW_i(t, q, ψ) = circleFluct (W_E(σ_side e^t, unitSphereProj3 q, ·)) ψ`. -/
def collarWaveProfile4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (σ_side : ℝ)
    (i : Fin 256) (t : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  circleFluct
    (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (waveIdxEquiv.symm i)
      (σ_side * Real.exp t) (unitSphereProj3 q))
    ψ

/-- Pole-free `480`-component boosted phase-frame transport profile `FU_j(t, q, ψ)` packaging
`(B_E, (∇B)_E, r Ḃ_E, r (∇Ḃ)_E, P_E, (∇P)_E)` at `r = σ_side e^t`, `q_u = unitSphereProj3 q`. -/
def collarTransportRaw4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (idx : TransportIdx4) (r : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let x := Ψ₀ r (rotZ3 ψ q)
  let B_IK := ikDeformB4 g Z A_aux
  let Bdot_IK := ikDeformBdot4 g Z L₀ A_aux
  let P_IK := ikCurlP4 g Z A_aux
  match idx with
  | Sum.inl (A, B) =>
      tensorFrame11 E Ei (B_IK x) A B
  | Sum.inr (Sum.inl (C, A, B)) =>
      tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g B_IK x c σ b) A C B
  | Sum.inr (Sum.inr (Sum.inl (A, B))) =>
      r * tensorFrame11 E Ei (Bdot_IK x) A B
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (C, A, B)))) =>
      r * tensorFrame12 E Ei (fun σ c b => covDeriv11_4 g Bdot_IK x c σ b) A C B
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, B, C))))) =>
      tensorFrame12 E Ei (P_IK x) A B C
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (F, A, B, C))))) =>
      tensorFrame13 E Ei (fun σ f b c => covDeriv12_4 g P_IK x f σ b c) A F B C

def collarTransportProfile4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (σ_side : ℝ)
    (j : Fin 480) (t : ℝ) (q : Vec3) (ψ : ℝ) : ℝ :=
  collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm j)
    (σ_side * Real.exp t) (unitSphereProj3 q) ψ

lemma collarWeylRaw4_two_pi
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (idx : WaveIdx4) (r : ℝ) (q : Vec3) (ψ : ℝ) :
    collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx r q (ψ + 2 * Real.pi) =
      collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx r q ψ := by
  unfold collarWeylRaw4
  rcases collarPhaseFrame_two_pi T Z L₀ Ω_rot Ψ₀ r q ψ with ⟨hE, hEi⟩
  have hrot : rotZ3 (ψ + 2 * Real.pi) q = rotZ3 ψ q := by
    rw [add_comm, rotZ3_add, rotZ3_two_pi]
  rw [hE, hEi, hrot]

lemma collarWaveProfile4_two_pi
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (σ_side : ℝ)
    (i : Fin 256) (t : ℝ) (q : Vec3) (ψ : ℝ) :
    collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q (ψ + 2 * Real.pi) =
      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ := by
  unfold collarWaveProfile4 circleFluct
  rw [collarWeylRaw4_two_pi]

lemma contDiff_scaledBoostMat4 (a b : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => scaledBoostMat4 p.1 p.2 a b) := by
  have cr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) := contDiff_fst
  have cpad : ∀ c : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => padVec3_4 p.2 c) := by
    intro c
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    · exact contDiff_const
  fin_cases a <;> fin_cases b <;> simp only [scaledBoostMat4, Fin.isValue, and_self]
  all_goals first
    | exact contDiff_const
    | exact contDiff_const.add (((cr.mul (cr.sub contDiff_const)).mul (cpad _)).mul (cpad _))
    | exact cr.add (((cr.mul (cr.sub contDiff_const)).mul (cpad _)).mul (cpad _))

lemma contDiff_scaledBoostInvMat4 (a b : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => scaledBoostInvMat4 p.1 p.2 a b) := by
  have cr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) := contDiff_fst
  have cpad : ∀ c : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => padVec3_4 p.2 c) := by
    intro c
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      padVec3_4_zero, padVec3_4_one, padVec3_4_two, padVec3_4_three]
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    · exact contDiff_const
  fin_cases a <;> fin_cases b <;> simp only [scaledBoostInvMat4, Fin.isValue, and_self]
  all_goals first
    | exact cr.pow 2
    | exact contDiff_const.add (((contDiff_const.sub cr).mul (cpad _)).mul (cpad _))
    | exact cr.add (((contDiff_const.sub cr).mul (cpad _)).mul (cpad _))

private lemma contDiffOn_sum_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 4 → E → ℝ} {s : Set E} {n : WithTop ℕ∞}
    (hf : ∀ a : Fin 4, ContDiffOn ℝ n (f a) s) :
    ContDiffOn ℝ n (fun x => ∑ a : Fin 4, f a x) s :=
  ((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).congr fun _ _ => by
    rw [Fin.sum_univ_four]

lemma contDiffOn_ikSystem_on_open
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {Z L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U) :
    (∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s d) U) ∧
    (∀ c s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z c s d) U) ∧
    (∀ s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformBdot4 g Z L₀ A_aux z s d) U) ∧
    (∀ c s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z c s d) U) ∧
    (∀ s b a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikCurlP4 g Z A_aux z s b a) U) ∧
    (∀ f s b a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z f s b a) U) ∧
    (∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikModifiedCurvature4 g Z A_aux z s r m n) U) := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hL₀_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hL₀_sm
  have hginv_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s d) U :=
    fun s d => contDiffOn_matrix4_inv hg hdet_g s d
  have hΓ_sm : ∀ s a d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a d) U :=
    fun s a d => contDiffOn_christoffel4 hOpenU hg hdet_g s a d
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (contDiffOn_sum_fin4 fun lam =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z a b) U := by
    intro a b; unfold lieDerivMetric4
    exact ((contDiffOn_sum_fin4 fun s => (hZ_coord s).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hg a b) s)).add
      (contDiffOn_sum_fin4 fun s => (hg s b).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) a))).add
      (contDiffOn_sum_fin4 fun s => (hg a s).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) b))
  have hB_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s d) U := by
    intro s d; unfold ikDeformB4
    exact contDiffOn_const.mul (contDiffOn_sum_fin4 fun τ =>
      (hginv_sm s τ).mul ((hpi_sm d τ).add (hA d τ)))
  have hcovB_sm : ∀ c s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z c s d) U := by
    intro c s d; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hB_sm s d) c).add
      (contDiffOn_sum_fin4 fun l => (hΓ_sm s c l).mul (hB_sm l d))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c d).mul (hB_sm s l))
  have hBdot_sm : ∀ s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformBdot4 g Z L₀ A_aux z s d) U := by
    intro s d; unfold ikDeformBdot4
    exact contDiffOn_sum_fin4 fun μ => (hL₀_coord μ).mul (hcovB_sm μ s d)
  have hcovBdot_sm : ∀ c s d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z c s d) U := by
    intro c s d; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hBdot_sm s d) c).add
      (contDiffOn_sum_fin4 fun l => (hΓ_sm s c l).mul (hBdot_sm l d))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c d).mul (hBdot_sm s l))
  have hcovPi_sm : ∀ c a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_4 g (lieDerivMetric4 Z g) z c a b) U := by
    intro c a b; unfold covDerivSym2_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hpi_sm a b) c).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c a).mul (hpi_sm l b))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c b).mul (hpi_sm a l))
  have hcovA_sm : ∀ c a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_4 g A_aux z c a b) U := by
    intro c a b; unfold covDerivSym2_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hA a b) c).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c a).mul (hA l b))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l c b).mul (hA a l))
  have hP_sm : ∀ s b a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikCurlP4 g Z A_aux z s b a) U := by
    intro s b a; unfold ikCurlP4
    exact contDiffOn_sum_fin4 fun τ => (hginv_sm s τ).mul
      (((hcovPi_sm b τ a).sub (hcovPi_sm τ b a)).sub (hcovA_sm a b τ))
  have hcovP_sm : ∀ f s b a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z f s b a) U := by
    intro f s b a; unfold covDeriv12_4
    exact (((contDiffOn_pderiv4_of_isOpen hOpenU (hP_sm s b a) f).add
      (contDiffOn_sum_fin4 fun l => (hΓ_sm s f l).mul (hP_sm l b a))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l f b).mul (hP_sm s l a))).sub
      (contDiffOn_sum_fin4 fun l => (hΓ_sm l f a).mul (hP_sm s b l))
  have hlieR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann4
    exact ((((contDiffOn_sum_fin4 fun c => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) c)).sub
      (contDiffOn_sum_fin4 fun c => (hR_sm c r m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
      (contDiffOn_sum_fin4 fun c => (hR_sm s c m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) r))).add
      (contDiffOn_sum_fin4 fun c => (hR_sm s r c n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) m))).add
      (contDiffOn_sum_fin4 fun c => (hR_sm s r m c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) n))
  have hW_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikModifiedCurvature4 g Z A_aux z s r m n) U := by
    intro s r m n
    have hfn : (fun z => ikModifiedCurvature4 g Z A_aux z s r m n) =
        fun z => lieDerivRiemann4 Z g z s r m n +
          endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z s r m n := by
      ext z; exact ikModifiedCurvature4_eq_add_endomorphAct13 g Z A_aux z s r m n
    rw [hfn]; unfold endomorphAct13_4
    exact (hlieR_sm s r m n).add
      ((((contDiffOn_sum_fin4 fun l => (hB_sm s l).mul (hR_sm l r m n)).sub
        (contDiffOn_sum_fin4 fun l => (hB_sm l r).mul (hR_sm s l m n))).sub
        (contDiffOn_sum_fin4 fun l => (hB_sm l m).mul (hR_sm s r l n))).sub
        (contDiffOn_sum_fin4 fun l => (hB_sm l n).mul (hR_sm s r m l)))
  exact ⟨hB_sm, hcovB_sm, hBdot_sm, hcovBdot_sm, hP_sm, hcovP_sm, hW_sm⟩

private lemma mat4_smul_mul3_apply (s : ℝ) (A B C : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (s • (A * B * C)) i j = s * ∑ c : Fin 4, ∑ d : Fin 4, A i c * B c d * C d j := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]; ring

private lemma contDiffOn_smul_mul3_mat4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Dom : Set E} {s : E → ℝ} {A B C : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) s Dom)
    (hA : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) Dom)
    (hB : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x i j) Dom)
    (hC : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => C x i j) Dom)
    (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (s x • (A x * B x * C x)) i j) Dom :=
  (hs.mul (contDiffOn_sum_fin4 fun c => contDiffOn_sum_fin4 fun d =>
    ((hA i c).mul (hB c d)).mul (hC d j))).congr fun x _ =>
      mat4_smul_mul3_apply (s x) (A x) (B x) (C x) i j

private lemma contDiffOn_comp_rq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Dom : Set E} {S : Set (ℝ × Vec3)} {F : ℝ × Vec3 → ℝ} {r : E → ℝ} {q : E → Vec3}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F S)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r Dom) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Dom)
    (hmaps : MapsTo (fun x => (r x, q x)) Dom S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F (r x, q x)) Dom :=
  hF.comp (hr.prodMk hq) hmaps

private lemma contDiffOn_qrot_on_dom (b_ext : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => rotZ3 p.2.2 (unitSphereProj3 p.2.1))
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hqu_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => unitSphereProj3 p.2.1) Dom :=
    contDiffOn_unitSphereProj3.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      (fun _ hp => hp.2.1)
  have hqu_c : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => unitSphereProj3 p.2.1 k) Dom := fun k =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) k)).clm_apply hqu_sm
  have hcos : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => Real.cos p.2.2) Dom :=
    (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hsin : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => Real.sin p.2.2) Dom :=
    (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine (((((hcos.mul (hqu_c 0)).sub (hsin.mul (hqu_c 1))).smul contDiffOn_const).add
    (((hsin.mul (hqu_c 0)).add (hcos.mul (hqu_c 1))).smul contDiffOn_const)).add
    ((hqu_c 2).smul contDiffOn_const) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        (Real.cos p.2.2 * unitSphereProj3 p.2.1 0 -
          Real.sin p.2.2 * unitSphereProj3 p.2.1 1) • basisVec3 0 +
        (Real.sin p.2.2 * unitSphereProj3 p.2.1 0 +
          Real.cos p.2.2 * unitSphereProj3 p.2.1 1) • basisVec3 1 +
        (unitSphereProj3 p.2.1 2) • basisVec3 2) Dom).congr fun p _ => ?_
  ext i
  fin_cases i <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single]

private lemma contDiffOn_collarE_on_dom
    {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4} {O_reg : Set Vec3}
    (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r_reg b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (μ a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2 μ a)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hrMap_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => σ_side * Real.exp p.1) Dom :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).contDiffOn
  have hrInvMap_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => σ_side⁻¹ * Real.exp (-p.1)) Dom :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).contDiffOn
  have hqrot_sm := contDiffOn_qrot_on_dom b_ext
  have hrq_maps_reg : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (σ_side * Real.exp p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      Dom (Ioo (-r_reg) r_reg ×ˢ O_reg) := fun p hp => by
    refine ⟨abs_lt.mp ?_, hS2_O (rotZ3_mem_unitSphere2 p.2.2 (unitSphereProj3_mem_unitSphere2 hp.2.1))⟩
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos p.1)]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hp.1) hb_reg
  have h1 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (rotZ3 p.2.2 (unitSphereProj3 p.2.1)) i j) Dom :=
    fun i j => contDiffOn_comp_rq (hM_sm i j) hrMap_sm hqrot_sm hrq_maps_reg
  have h2 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        scaledBoostMat4 (σ_side * Real.exp p.1)
          (rotZ3 p.2.2 (unitSphereProj3 p.2.1)) i j) Dom :=
    fun i j => contDiffOn_comp_rq (contDiff_scaledBoostMat4 i j).contDiffOn
      hrMap_sm hqrot_sm (fun _ _ => Set.mem_univ _)
  have h3 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => rotZMat4 p.2.2 i j) Dom :=
    fun i j => ((contDiff_rotZMat4 i j).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine (contDiffOn_smul_mul3_mat4 hrInvMap_sm h1 h2 h3 μ a).congr fun p hp => ?_
  have hr_ne : σ_side * Real.exp p.1 ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos p.1).ne'
  have hqu_S2 : unitSphereProj3 p.2.1 ∈ unitSphere2 := unitSphereProj3_mem_unitSphere2 hp.2.1
  have hrInv : (σ_side * Real.exp p.1)⁻¹ = σ_side⁻¹ * Real.exp (-p.1) := by
    rw [mul_inv, Real.exp_neg]
  exact (congr_fun (congr_fun (collarPhaseFrame_eq_inv_mul_scaled hr_ne hqu_S2 p.2.2).1 μ) a).trans
    (congr_fun (congr_fun (congr_arg (· • _) hrInv) μ) a)

private lemma contDiffOn_collarEi_on_dom
    {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4} {O_reg : Set Vec3}
    (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r_reg b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (a μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2 a μ)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hrMap_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => σ_side * Real.exp p.1) Dom :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).contDiffOn
  have hrInvMap_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => σ_side⁻¹ * Real.exp (-p.1)) Dom :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).contDiffOn
  have hqrot_sm := contDiffOn_qrot_on_dom b_ext
  have hrq_maps_reg : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (σ_side * Real.exp p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      Dom (Ioo (-r_reg) r_reg ×ˢ O_reg) := fun p hp => by
    refine ⟨abs_lt.mp ?_, hS2_O (rotZ3_mem_unitSphere2 p.2.2 (unitSphereProj3_mem_unitSphere2 hp.2.1))⟩
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos p.1)]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hp.1) hb_reg
  have h1 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => rotZMat4 (-p.2.2) i j) Dom :=
    fun i j => ((contDiff_rotZMat4 i j).comp (contDiff_snd.comp contDiff_snd).neg).contDiffOn
  have h2 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        scaledBoostInvMat4 (σ_side * Real.exp p.1)
          (rotZ3 p.2.2 (unitSphereProj3 p.2.1)) i j) Dom :=
    fun i j => contDiffOn_comp_rq (contDiff_scaledBoostInvMat4 i j).contDiffOn
      hrMap_sm hqrot_sm (fun _ _ => Set.mem_univ _)
  have h3 : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (rotZ3 p.2.2 (unitSphereProj3 p.2.1)))⁻¹ i j) Dom :=
    fun i j => contDiffOn_comp_rq (hMinv_sm i j) hrMap_sm hqrot_sm hrq_maps_reg
  refine (contDiffOn_smul_mul3_mat4 hrInvMap_sm h1 h2 h3 a μ).congr fun p hp => ?_
  have hr_ne : σ_side * Real.exp p.1 ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos p.1).ne'
  have hqu_S2 : unitSphereProj3 p.2.1 ∈ unitSphere2 := unitSphereProj3_mem_unitSphere2 hp.2.1
  have hrInv : (σ_side * Real.exp p.1)⁻¹ = σ_side⁻¹ * Real.exp (-p.1) := by
    rw [mul_inv, Real.exp_neg]
  exact (congr_fun (congr_fun (collarPhaseFrame_eq_inv_mul_scaled hr_ne hqu_S2 p.2.2).2 a) μ).trans
    (congr_fun (congr_fun (congr_arg (· • _) hrInv) a) μ)

lemma contDiffOn_collarPhaseFrame_and_xMap_on_dom
    {U : Set Vec4}
    {T Z L₀ : VecField4} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r₀ r_reg b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hr_lt : r_reg ≤ r₀) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    let xMap : ℝ × Vec3 × ℝ → Vec4 :=
      fun p => Ψ₀ (σ_side * Real.exp p.1) (rotZ3 p.2.2 (unitSphereProj3 p.2.1))
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => σ_side * Real.exp p.1) Dom ∧
    ContDiffOn ℝ (⊤ : ℕ∞) xMap Dom ∧
    MapsTo xMap Dom U ∧
    (∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2 μ a) Dom) ∧
    (∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2 a μ) Dom) := by
  intro Dom xMap
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hrMap_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => σ_side * Real.exp p.1) Dom :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).contDiffOn
  have hrq_maps_S2 : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (σ_side * Real.exp p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      Dom (Ioo (-r₀) r₀ ×ˢ O_S2) := fun p hp => by
    have habs : |σ_side * Real.exp p.1| < r_reg := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos p.1)]
      exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hp.1) hb_reg
    have hr := abs_lt.mp habs
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hO_sub (hS2_O (rotZ3_mem_unitSphere2 p.2.2 (unitSphereProj3_mem_unitSphere2 hp.2.1)))⟩
  exact ⟨hrMap_sm,
    hΨ₀_sm.comp (hrMap_sm.prodMk (contDiffOn_qrot_on_dom b_ext)) hrq_maps_S2,
    fun p hp => hΨ₀_U _ (hrq_maps_S2 hp).1 _ (hrq_maps_S2 hp).2,
    contDiffOn_collarE_on_dom hS2_O hσ hb_reg hM_sm,
    contDiffOn_collarEi_on_dom hS2_O hσ hb_reg hMinv_sm⟩

/-- Joint `C^∞` smoothness of the `256` wave profiles `FW`, `480` transport profiles `FU`, and
zero-`S¹`-mean property of `FW` on `Iio b_ext ×ˢ (openSphereShell3 ×ˢ univ)` (`0 sorry`). -/
theorem collarWaveTransportProfiles_smooth_and_zero_mean
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot r₀ r_reg b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hr_lt : r_reg ≤ r₀) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg)) :
    let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    (∀ idx : WaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2)
      Dom) ∧
    (∀ i : Fin 256, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
      Dom) ∧
    (∀ j : Fin 480, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
      Dom) ∧
    (∀ i : Fin 256, ∀ t < b_ext, ∀ q ∈ openSphereShell3,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ) = 0) := by
  intro Dom
  rcases contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA with
    ⟨hB_sm, hcovB_sm, hBdot_sm, hcovBdot_sm, hP_sm, hcovP_sm, hW_sm⟩
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with
    ⟨hrMap_sm, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
  have hWraw_sm : ∀ idx : WaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2) Dom := by
    intro idx
    unfold collarWeylRaw4 tensorFrame13
    refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ =>
      contDiffOn_sum_fin4 fun μ => contDiffOn_sum_fin4 fun ν => ?_
    exact (((((hEi_sm idx.1 σ).mul ((hW_sm σ ρ μ ν).comp hxMap_sm hxMap_maps)).mul
      (hE_sm ρ idx.2.1)).mul (hE_sm μ idx.2.2.1)).mul (hE_sm ν idx.2.2.2)).congr fun _ _ => by
      simp only [Function.comp_apply]
  have hFW_raw_sm : ∀ idx : WaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        circleFluct
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
            (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1)) p.2.2) Dom := by
    intro idx
    let S_tq := Iio b_ext ×ˢ openSphereShell3
    have hOpen_tq : IsOpen S_tq := isOpen_Iio.prod isOpen_openSphereShell3
    let reord : (ℝ × Vec3) × ℝ → ℝ × Vec3 × ℝ := fun p_α => (p_α.1.1, p_α.1.2, p_α.2)
    have hreord_sm : ContDiff ℝ (⊤ : ℕ∞) reord :=
      (contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hint_sm : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p_α : (ℝ × Vec3) × ℝ =>
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
            (σ_side * Real.exp p_α.1.1) (unitSphereProj3 p_α.1.2) p_α.2)
        (S_tq ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
      ((hWraw_sm idx).comp hreord_sm.contDiffOn
        (fun p_α hp_α => ⟨hp_α.1.1, hp_α.1.2, Set.mem_univ _⟩)).congr fun _ _ => by
        simp only [Function.comp_apply, reord]
    have havg_tq : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun pq : ℝ × Vec3 =>
          circleAvg (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
            (σ_side * Real.exp pq.1) (unitSphereProj3 pq.2))) S_tq :=
      contDiffOn_const (c := (1 / (2 * Real.pi) : ℝ)).mul
        (contDiffOn_intervalIntegral_r_vec3 hOpen_tq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          hint_sm)
    let proj12 : ℝ × Vec3 × ℝ → ℝ × Vec3 := fun p => (p.1, p.2.1)
    have hp12_sm : ContDiff ℝ (⊤ : ℕ∞) proj12 :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have havg_Dom : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 × ℝ =>
          circleAvg (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
            (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1))) Dom :=
      (havg_tq.comp hp12_sm.contDiffOn (fun p hp => ⟨hp.1, hp.2.1⟩)).congr fun _ _ => by
        simp only [Function.comp_apply, proj12]
    exact (hWraw_sm idx).sub havg_Dom
  have hFW_sm : ∀ i : Fin 256, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2) Dom :=
    fun i => hFW_raw_sm (waveIdxEquiv.symm i)
  have hFU_raw_sm : ∀ idx : TransportIdx4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
          (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2) Dom := by
    rintro (⟨A, B⟩ | ⟨C, A, B⟩ | ⟨A, B⟩ | ⟨C, A, B⟩ | ⟨A, B, C⟩ | ⟨F, A, B, C⟩)
    · dsimp only [collarTransportRaw4, tensorFrame11]
      refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun b => ?_
      exact (((hEi_sm A σ).mul ((hB_sm σ b).comp hxMap_sm hxMap_maps)).mul (hE_sm b B)).congr
        fun _ _ => by simp only [Function.comp_apply]
    · dsimp only [collarTransportRaw4, tensorFrame12]
      refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun c => contDiffOn_sum_fin4 fun b => ?_
      exact ((((hEi_sm A σ).mul ((hcovB_sm c σ b).comp hxMap_sm hxMap_maps)).mul
        (hE_sm c C)).mul (hE_sm b B)).congr fun _ _ => by
        simp only [Function.comp_apply]
    · dsimp only [collarTransportRaw4, tensorFrame11]
      refine hrMap_sm.mul (contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun b => ?_)
      exact (((hEi_sm A σ).mul ((hBdot_sm σ b).comp hxMap_sm hxMap_maps)).mul (hE_sm b B)).congr
        fun _ _ => by simp only [Function.comp_apply]
    · dsimp only [collarTransportRaw4, tensorFrame12]
      refine hrMap_sm.mul (contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun c =>
        contDiffOn_sum_fin4 fun b => ?_)
      exact ((((hEi_sm A σ).mul ((hcovBdot_sm c σ b).comp hxMap_sm hxMap_maps)).mul
        (hE_sm c C)).mul (hE_sm b B)).congr fun _ _ => by
        simp only [Function.comp_apply]
    · dsimp only [collarTransportRaw4, tensorFrame12]
      refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun b => contDiffOn_sum_fin4 fun c => ?_
      exact ((((hEi_sm A σ).mul ((hP_sm σ b c).comp hxMap_sm hxMap_maps)).mul
        (hE_sm b B)).mul (hE_sm c C)).congr fun _ _ => by
        simp only [Function.comp_apply]
    · dsimp only [collarTransportRaw4, tensorFrame13]
      refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun f =>
        contDiffOn_sum_fin4 fun b => contDiffOn_sum_fin4 fun c => ?_
      exact (((((hEi_sm A σ).mul ((hcovP_sm f σ b c).comp hxMap_sm hxMap_maps)).mul
        (hE_sm f F)).mul (hE_sm b B)).mul (hE_sm c C)).congr fun _ _ => by
        simp only [Function.comp_apply]
  have hFU_sm : ∀ j : Fin 480, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ =>
        collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2) Dom :=
    fun j => hFU_raw_sm (transportIdxEquiv.symm j)
  refine ⟨hWraw_sm, hFW_sm, hFU_sm, fun i t ht q hq => ?_⟩
  have hcont : Continuous (fun ψ : ℝ =>
      collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (waveIdxEquiv.symm i)
        (σ_side * Real.exp t) (unitSphereProj3 q) ψ) := by
    have hmap : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact ((hWraw_sm (waveIdxEquiv.symm i)).continuousOn.comp_continuous hmap
      fun ψ => ⟨ht, hq, Set.mem_univ ψ⟩).congr fun _ => by simp only [Function.comp_apply]
  exact circleFluct_integral_eq_zero hcont

/-- Operator-norm bound `‖fderiv ℝ f z‖ ≤ ∑ α : Fin 4, |pderiv4 α f z|` on `Vec4`. -/
lemma vec4_opNorm_fderiv_le_sum_pderiv4 {f : Vec4 → ℝ} {z : Vec4} :
    ‖fderiv ℝ f z‖ ≤ ∑ α : Fin 4, |pderiv4 α f z| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun α _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ α : Fin 4, (v α) • (EuclideanSpace.single α (1 : ℝ) : Vec4) := by
    ext β
    simp only [Fin.sum_univ_four]
    fin_cases β <;> simp [EuclideanSpace.single]
  have hval : fderiv ℝ f z v = ∑ α : Fin 4, v α * pderiv4 α f z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [Real.norm_eq_abs, hval]
  calc |∑ α : Fin 4, v α * pderiv4 α f z|
      ≤ ∑ α : Fin 4, |v α * pderiv4 α f z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α : Fin 4, |v α| * |pderiv4 α f z| :=
        Finset.sum_congr rfl fun α _ => abs_mul _ _
    _ ≤ ∑ α : Fin 4, ‖v‖ * |pderiv4 α f z| := by
        refine Finset.sum_le_sum fun α _ =>
          mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α
    _ = (∑ α : Fin 4, |pderiv4 α f z|) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- Second operator-norm bound `‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ∑ α, ∑ β, |pderiv4 β (pderiv4 α f) z|`
for any `C²` scalar function `f` on an open neighborhood of `z ∈ U`. -/
lemma vec4_opNorm_fderiv2_le_sum_pderiv4 {U : Set Vec4} (hOpen : IsOpen U)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {z : Vec4} (hz : z ∈ U) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤
      ∑ α : Fin 4, ∑ β : Fin 4, |pderiv4 β (pderiv4 α f) z| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _) fun u => ?_
  rw [mul_comm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg u)
      (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _)) fun v => ?_
  have hv : v = ∑ α : Fin 4, (v α) • (EuclideanSpace.single α (1 : ℝ) : Vec4) := by
    ext β; simp only [Fin.sum_univ_four]; fin_cases β <;> simp [EuclideanSpace.single]
  have hu : u = ∑ β : Fin 4, (u β) • (EuclideanSpace.single β (1 : ℝ) : Vec4) := by
    ext γ; simp only [Fin.sum_univ_four]; fin_cases γ <;> simp [EuclideanSpace.single]
  have hf_nhds : ContDiffAt ℝ (⊤ : ℕ∞) f z := hf.contDiffAt (hOpen.mem_nhds hz)
  have hdfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf_nhds.fderiv_right (m := 2) (by simp)).differentiableAt (by simp)
  have happly_v : ∀ α : Fin 4,
      (fderiv ℝ (fderiv ℝ f) z u) (EuclideanSpace.single α (1 : ℝ)) =
        fderiv ℝ (pderiv4 α f) z u := by
    intro α
    let evα : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α (1 : ℝ))
    have hcomp : pderiv4 α f = evα ∘ fderiv ℝ f := rfl
    rw [hcomp, fderiv_comp z evα.differentiableAt hdfd]
    simp [evα, ContinuousLinearMap.fderiv]
  have hval : (fderiv ℝ (fderiv ℝ f) z u) v =
      ∑ α : Fin 4, v α * ∑ β : Fin 4, u β * pderiv4 β (pderiv4 α f) z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul, happly_v α]
    congr 1
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [Real.norm_eq_abs, hval]
  calc |∑ α : Fin 4, v α * ∑ β : Fin 4, u β * pderiv4 β (pderiv4 α f) z|
      ≤ ∑ α : Fin 4, |v α| * |∑ β : Fin 4, u β * pderiv4 β (pderiv4 α f) z| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [abs_mul]
    _ ≤ ∑ α : Fin 4, ‖v‖ * (∑ β : Fin 4, ‖u‖ * |pderiv4 β (pderiv4 α f) z|) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hv_le : |v α| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α
        have hsum_u : |∑ β : Fin 4, u β * pderiv4 β (pderiv4 α f) z| ≤
            ∑ β : Fin 4, ‖u‖ * |pderiv4 β (pderiv4 α f) z| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u β
        exact mul_le_mul hv_le hsum_u (abs_nonneg _) (norm_nonneg v)
    _ = ‖u‖ * (∑ α : Fin 4, ∑ β : Fin 4, |pderiv4 β (pderiv4 α f) z|) * ‖v‖ := by
        simp_rw [← Finset.mul_sum]; ring

/-- General `C²` product-composition operator-norm bound for `x ↦ A x * f (X x)`. -/
lemma c2_mul_comp_opNorm_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {U : Set Vec4} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {A : E → ℝ} {f : Vec4 → ℝ} {X : E → Vec4}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A V)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X V)
    (hMaps : MapsTo X V U)
    {x : E} (hx : x ∈ V) :
    |A x * f (X x)| ≤ |A x| * |f (X x)| ∧
    ‖fderiv ℝ (fun y => A y * f (X y)) x‖ ≤
      ‖fderiv ℝ A x‖ * |f (X x)| + |A x| * ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => A y * f (X y))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ A) x‖ * |f (X x)| +
      2 * ‖fderiv ℝ A x‖ * (‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖) +
      |A x| * (‖fderiv ℝ (fderiv ℝ f) (X x)‖ * ‖fderiv ℝ X x‖ ^ 2 +
        ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x‖) := by
  have hxU : X x ∈ U := hMaps hx
  have hA_at : ContDiffAt ℝ (⊤ : ℕ∞) A x := hA.contDiffAt (hOpenV.mem_nhds hx)
  have hX_at : ContDiffAt ℝ (⊤ : ℕ∞) X x := hX.contDiffAt (hOpenV.mem_nhds hx)
  have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f (X x) := hf.contDiffAt (hOpenU.mem_nhds hxU)
  let g : E → ℝ := f ∘ X
  have hg_on : ContDiffOn ℝ (⊤ : ℕ∞) g V := hf.comp hX hMaps
  have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) g x := hg_on.contDiffAt (hOpenV.mem_nhds hx)
  have hAd : DifferentiableAt ℝ A x := hA_at.differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ X x := hX_at.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f (X x) := hf_at.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g x := hg_at.differentiableAt (by simp)
  have hdA_d : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA_at.fderiv_right (m := 2) (by simp)).differentiableAt (by simp)
  have hdX_d : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX_at.fderiv_right (m := 2) (by simp)).differentiableAt (by simp)
  have hdf_d : DifferentiableAt ℝ (fderiv ℝ f) (X x) :=
    (hf_at.fderiv_right (m := 2) (by simp)).differentiableAt (by simp)
  have hdg_d : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg_at.fderiv_right (m := 2) (by simp)).differentiableAt (by simp)
  have hfg_eq : fderiv ℝ g x = (fderiv ℝ f (X x)).comp (fderiv ℝ X x) :=
    fderiv_comp x hfd hXd
  have hfg_norm : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖ := by
    rw [hfg_eq]; exact ContinuousLinearMap.opNorm_comp_le _ _
  have hprod1 : fderiv ℝ (fun y => A y * g y) x =
      A x • fderiv ℝ g x + g x • fderiv ℝ A x := by
    change fderiv ℝ (A * g) x = _
    rw [fderiv_mul hAd hgd, add_comm]
  have h1 : ‖fderiv ℝ (fun y => A y * g y) x‖ ≤
      ‖fderiv ℝ A x‖ * |f (X x)| + |A x| * ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖ := by
    rw [hprod1]
    calc ‖A x • fderiv ℝ g x + g x • fderiv ℝ A x‖
        ≤ ‖A x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ A x‖ := norm_add_le _ _
      _ = |A x| * ‖fderiv ℝ g x‖ + |f (X x)| * ‖fderiv ℝ A x‖ := by
          simp [g, norm_smul, Real.norm_eq_abs]
      _ ≤ |A x| * (‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖) + |f (X x)| * ‖fderiv ℝ A x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hfg_norm (abs_nonneg _)) le_rfl
      _ = ‖fderiv ℝ A x‖ * |f (X x)| + |A x| * ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖ := by ring
  -- Second derivative bound
  have hprod1_ev : (fun y => fderiv ℝ (fun z => A z * g z) y) =ᶠ[nhds x]
      fun y => A y • fderiv ℝ g y + g y • fderiv ℝ A y := by
    filter_upwards [hOpenV.mem_nhds hx] with y hy
    have hAy := (hA.contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hgy := (hg_on.contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    change fderiv ℝ (A * g) y = _
    rw [fderiv_mul hAy hgy, add_comm]
  have hfg_ev : fderiv ℝ g =ᶠ[nhds x]
      fun y => (fderiv ℝ f (X y)).comp (fderiv ℝ X y) := by
    filter_upwards [hOpenV.mem_nhds hx] with y hy
    have hXy := (hX.contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hfy := (hf.contDiffAt (hOpenU.mem_nhds (hMaps hy))).differentiableAt (by simp)
    exact fderiv_comp y hfy hXy
  have hd2g_bound : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (X x)‖ * ‖fderiv ℝ X x‖ ^ 2 +
      ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x‖ := by
    rw [hfg_ev.fderiv_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hdfX_u : HasFDerivAt (fun y => fderiv ℝ f (X y))
        ((fderiv ℝ (fderiv ℝ f) (X x)).comp (fderiv ℝ X x)) x :=
      hdf_d.hasFDerivAt.comp x hXd.hasFDerivAt
    have hbil_eq := hdfX_u.clm_comp hdX_d.hasFDerivAt
    rw [hbil_eq.fderiv]
    change ‖(fderiv ℝ f (X x)).comp (fderiv ℝ (fderiv ℝ X) x u) +
        (fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u)).comp (fderiv ℝ X x)‖ ≤ _
    calc ‖(fderiv ℝ f (X x)).comp (fderiv ℝ (fderiv ℝ X) x u) +
            (fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u)).comp (fderiv ℝ X x)‖
        ≤ ‖(fderiv ℝ f (X x)).comp (fderiv ℝ (fderiv ℝ X) x u)‖ +
            ‖(fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u)).comp (fderiv ℝ X x)‖ :=
          norm_add_le _ _
      _ ≤ ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x u‖ +
            ‖fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u)‖ * ‖fderiv ℝ X x‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖fderiv ℝ f (X x)‖ * (‖fderiv ℝ (fderiv ℝ X) x‖ * ‖u‖) +
            (‖fderiv ℝ (fderiv ℝ f) (X x)‖ * (‖fderiv ℝ X x‖ * ‖u‖)) * ‖fderiv ℝ X x‖ := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg _))
      _ = (‖fderiv ℝ (fderiv ℝ f) (X x)‖ * ‖fderiv ℝ X x‖ ^ 2 +
            ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x‖) * ‖u‖ := by ring
  have h2 : ‖fderiv ℝ (fderiv ℝ (fun y => A y * g y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ A) x‖ * |f (X x)| +
      2 * ‖fderiv ℝ A x‖ * (‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖) +
      |A x| * (‖fderiv ℝ (fderiv ℝ f) (X x)‖ * ‖fderiv ℝ X x‖ ^ 2 +
        ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x‖) := by
    rw [hprod1_ev.fderiv_eq]
    have hsm1 := hAd.hasFDerivAt.smul hdg_d.hasFDerivAt
    have hsm2 := hgd.hasFDerivAt.smul hdA_d.hasFDerivAt
    have hsm12 : HasFDerivAt (fun y => A y • fderiv ℝ g y + g y • fderiv ℝ A y) _ x :=
      hsm1.add hsm2
    rw [hsm12.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply]
    calc ‖(A x • fderiv ℝ (fderiv ℝ g) x u + fderiv ℝ A x u • fderiv ℝ g x) +
            (g x • fderiv ℝ (fderiv ℝ A) x u + fderiv ℝ g x u • fderiv ℝ A x)‖
        ≤ (‖A x • fderiv ℝ (fderiv ℝ g) x u‖ + ‖fderiv ℝ A x u • fderiv ℝ g x‖) +
            (‖g x • fderiv ℝ (fderiv ℝ A) x u‖ + ‖fderiv ℝ g x u • fderiv ℝ A x‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ = |A x| * ‖fderiv ℝ (fderiv ℝ g) x u‖ + |fderiv ℝ A x u| * ‖fderiv ℝ g x‖ +
            (|f (X x)| * ‖fderiv ℝ (fderiv ℝ A) x u‖ + |fderiv ℝ g x u| * ‖fderiv ℝ A x‖) := by
          simp [g, norm_smul, Real.norm_eq_abs]
      _ ≤ |A x| * (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖u‖) +
            (‖fderiv ℝ A x‖ * ‖u‖) * ‖fderiv ℝ g x‖ +
            (|f (X x)| * (‖fderiv ℝ (fderiv ℝ A) x‖ * ‖u‖) +
              (‖fderiv ℝ g x‖ * ‖u‖) * ‖fderiv ℝ A x‖) := by
          have ha_u : |fderiv ℝ A x u| ≤ ‖fderiv ℝ A x‖ * ‖u‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ A x) u
          have hg_u : |fderiv ℝ g x u| ≤ ‖fderiv ℝ g x‖ * ‖u‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ g x) u
          refine add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right ha_u (norm_nonneg _)))
            (add_le_add
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hg_u (norm_nonneg _)))
      _ = (|A x| * ‖fderiv ℝ (fderiv ℝ g) x‖ +
            2 * ‖fderiv ℝ A x‖ * ‖fderiv ℝ g x‖ +
            ‖fderiv ℝ (fderiv ℝ A) x‖ * |f (X x)|) * ‖u‖ := by ring
      _ ≤ (‖fderiv ℝ (fderiv ℝ A) x‖ * |f (X x)| +
            2 * ‖fderiv ℝ A x‖ * (‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ X x‖) +
            |A x| * (‖fderiv ℝ (fderiv ℝ f) (X x)‖ * ‖fderiv ℝ X x‖ ^ 2 +
              ‖fderiv ℝ f (X x)‖ * ‖fderiv ℝ (fderiv ℝ X) x‖)) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
          have hm1 := mul_le_mul_of_nonneg_left hd2g_bound (abs_nonneg (A x))
          have hm2 := mul_le_mul_of_nonneg_left hfg_norm (by positivity : 0 ≤ 2 * ‖fderiv ℝ A x‖)
          linarith
  exact ⟨by rw [abs_mul], h1, h2⟩

private lemma uniform_fintype_jet_flatness_on_sphere
    {ι : Type*} [Fintype ι]
    {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {Γ_DL : Vec4 → ℝ} {F : ι → Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {a₀ r₀ r_max : ℝ} (ha₀ : 0 < a₀) (hr_max_nn : 0 ≤ r_max) (hr_max_lt : r_max < r₀)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hF_sm : ∀ a : ι, ContDiffOn ℝ (⊤ : ℕ∞) (F a) U)
    (hΨ₀_cont : ContinuousOn (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ unitSphere2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ unitSphere2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hjets : ∀ a : ι, ∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ (F a) x = 0)
    (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ (a : ι), ∀ r ∈ Icc (-r_max) r_max, ∀ q ∈ unitSphere2,
        |F a (Ψ₀ r q)| ≤ C_N * |r| ^ N := by
  have hex : ∀ a : ι, ∃ c : ℝ, 0 ≤ c ∧
      ∀ r ∈ Icc (-r_max) r_max, ∀ q ∈ unitSphere2, |F a (Ψ₀ r q)| ≤ c * |r| ^ N :=
    fun a => uniform_collar_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (hF_sm a) hΨ₀_cont hΨ₀_U hΨ₀_H hΨ₀_deriv hΓ_bds (hjets a) N
  choose c hc_nn hc_bd using hex
  refine ⟨∑ a : ι, c a, Finset.sum_nonneg fun a _ => hc_nn a, fun a r hr q hq => ?_⟩
  exact (hc_bd a r hr q hq).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun b _ => hc_nn b) (Finset.mem_univ a))
      (pow_nonneg (abs_nonneg r) N))

/-- Simultaneous all-order `O(|r|^N)` horizon decay across `[-r_max, r_max] × unitSphere2` for
`B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK, ∂²W_IK` (`0 sorry`). -/
theorem ikSystem_all_order_sphere_flatness
    {U H : Set Vec4} (hOpen : IsOpen U)
    {g A_aux : Sym2Field4} {Z L₀ : VecField4} {r_aff Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {a₀ r₀ r_max : ℝ} (ha₀ : 0 < a₀) (hr_max_nn : 0 ≤ r_max) (hr_max_lt : r_max < r₀)
    (hS2_O : unitSphere2 ⊆ O_S2)
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hA_H : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ r ∈ Icc (-r_max) r_max, ∀ q ∈ unitSphere2,
        let x := Ψ₀ r q
        (∀ σ b : Fin 4, |ikDeformB4 g Z A_aux x σ b| ≤ C_N * |r| ^ N) ∧
        (∀ c σ b : Fin 4, |covDeriv11_4 g (ikDeformB4 g Z A_aux) x c σ b| ≤ C_N * |r| ^ N) ∧
        (∀ σ b : Fin 4, |ikDeformBdot4 g Z L₀ A_aux x σ b| ≤ C_N * |r| ^ N) ∧
        (∀ c σ b : Fin 4, |covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b| ≤ C_N * |r| ^ N) ∧
        (∀ σ b α : Fin 4, |ikCurlP4 g Z A_aux x σ b α| ≤ C_N * |r| ^ N) ∧
        (∀ f σ b α : Fin 4, |covDeriv12_4 g (ikCurlP4 g Z A_aux) x f σ b α| ≤ C_N * |r| ^ N) ∧
        (∀ σ ρ μ ν : Fin 4, |ikModifiedCurvature4 g Z A_aux x σ ρ μ ν| ≤ C_N * |r| ^ N) ∧
        (∀ α σ ρ μ ν : Fin 4,
          |pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν) x| ≤ C_N * |r| ^ N) ∧
        (∀ β α σ ρ μ ν : Fin 4,
          |pderiv4 β (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) x| ≤
            C_N * |r| ^ N) := by
  rcases contDiffOn_ikSystem_on_open hOpen hg hdet hZ hL₀_sm hA with
    ⟨hB_sm, hcovB_sm, hBdot_sm, hcovBdot_sm, hP_sm, hcovP_sm, hW_sm⟩
  rcases all_transverse_jets_ikSystem_of_metric_jets hOpen hH_ra hg hZ hL₀_sm hA hra_sm
      hSymm hdet hL₀_cal hA_H hA_ode hjets with
    ⟨_, hB_j, hcovB_j, hBdot_j, hcovBdot_j, hP_j, hcovP_j, hW_j, hpW_j⟩
  have hpW_sm : ∀ α σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) U :=
    fun α σ ρ μ ν => contDiffOn_pderiv4_of_isOpen hOpen (hW_sm σ ρ μ ν) α
  have hp2W_sm : ∀ β α σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (pderiv4 β (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν))) U :=
    fun β α σ ρ μ ν => contDiffOn_pderiv4_of_isOpen hOpen (hpW_sm α σ ρ μ ν) β
  have hp2W_j : ∀ β α σ ρ μ ν : Fin 4, ∀ m : ℕ, ∀ x ∈ H,
      iterLieScalar4 m L₀
        (pderiv4 β (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν))) x = 0 :=
    fun β α σ ρ μ ν m x hxH =>
      all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
        (hpW_sm α σ ρ μ ν) (fun k y hyH => hpW_j k y hyH α σ ρ μ ν) m β x hxH
  have hΨ_c := hΨ₀_sm.continuousOn
  have hΨ_H' : ∀ q ∈ unitSphere2, Ψ₀ 0 q ∈ H := fun q hq => hΨ₀_H q (hS2_O hq)
  have hΨ_d' : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ unitSphere2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r :=
    fun r hr q hq => hΨ₀_deriv r hr q (hS2_O hq)
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 => hB_sm p.1 p.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hB_j m x hx p.1 p.2) N with ⟨C1, hC1, hB1⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 × Fin 4 => hcovB_sm p.1 p.2.1 p.2.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hcovB_j m x hx p.1 p.2.1 p.2.2) N with ⟨C2, hC2, hB2⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 => hBdot_sm p.1 p.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hBdot_j m x hx p.1 p.2) N with ⟨C3, hC3, hB3⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 × Fin 4 => hcovBdot_sm p.1 p.2.1 p.2.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hcovBdot_j m x hx p.1 p.2.1 p.2.2) N with ⟨C4, hC4, hB4⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 × Fin 4 => hP_sm p.1 p.2.1 p.2.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hP_j m x hx p.1 p.2.1 p.2.2) N with ⟨C5, hC5, hB5⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : WaveIdx4 => hcovP_sm p.1 p.2.1 p.2.2.1 p.2.2.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hcovP_j m x hx p.1 p.2.1 p.2.2.1 p.2.2.2) N with ⟨C6, hC6, hB6⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : WaveIdx4 => hW_sm p.1 p.2.1 p.2.2.1 p.2.2.2) hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hW_j m x hx p.1 p.2.1 p.2.2.1 p.2.2.2) N with ⟨C7, hC7, hB7⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × WaveIdx4 => hpW_sm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hpW_j m x hx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) N with ⟨C8, hC8, hB8⟩
  rcases uniform_fintype_jet_flatness_on_sphere hOpen ha₀ hr_max_nn hr_max_lt hS2_O hL₀_sm
      (fun p : Fin 4 × Fin 4 × WaveIdx4 =>
        hp2W_sm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      hΨ_c hΨ₀_U hΨ_H' hΨ_d' hΓ_bds
      (fun p m x hx => hp2W_j p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m x hx) N
    with ⟨C9, hC9, hB9⟩
  let C_tot := C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9
  have hCtot : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hCtot, fun r hr q hq => ?_⟩
  have hpow : 0 ≤ |r| ^ N := pow_nonneg (abs_nonneg r) N
  have hle : ∀ {c : ℝ}, c ≤ C_tot → c * |r| ^ N ≤ C_tot * |r| ^ N :=
    fun hc => mul_le_mul_of_nonneg_right hc hpow
  refine ⟨fun σ b => (hB1 (σ, b) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun c σ b => (hB2 (c, σ, b) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun σ b => (hB3 (σ, b) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun c σ b => (hB4 (c, σ, b) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun σ b α => (hB5 (σ, b, α) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun f σ b α => (hB6 (f, σ, b, α) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun σ ρ μ ν => (hB7 (σ, ρ, μ, ν) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun α σ ρ μ ν => (hB8 (α, σ, ρ, μ, ν) r hr q hq).trans (hle (by dsimp [C_tot]; linarith)),
    fun β α σ ρ μ ν =>
      (hB9 (β, α, σ, ρ, μ, ν) r hr q hq).trans (hle (by dsimp [C_tot]; linarith))⟩

end TruthMines.RotatingDegenerateHawkingRigidity
