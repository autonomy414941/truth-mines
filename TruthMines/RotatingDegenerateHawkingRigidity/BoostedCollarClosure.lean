module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
    {E F_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    {V : Set E} {U : Set F_sp} (hOpenV : IsOpen V) (hOpenU : IsOpen U)
    {A : E → ℝ} {f : F_sp → ℝ} {X : E → F_sp}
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
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (sq_nonneg _))
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
          (ContinuousLinearMap.opNorm_nonneg _))) fun u => ?_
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
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u)
              (ContinuousLinearMap.opNorm_nonneg _))
            (mul_le_mul_of_nonneg_right ?_ (ContinuousLinearMap.opNorm_nonneg _))
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ u)
              (ContinuousLinearMap.opNorm_nonneg _))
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
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg
        (add_nonneg
          (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (abs_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two (ContinuousLinearMap.opNorm_nonneg _))
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
              (ContinuousLinearMap.opNorm_nonneg _))))
        (mul_nonneg (abs_nonneg _)
          (add_nonneg
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (sq_nonneg _))
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
              (ContinuousLinearMap.opNorm_nonneg _))))) fun u => ?_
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


/-! ### Part 4B-3c: Master Compact `C²` Scaled Weyl Bounds, Uniform `dilationBox4` `C²` Bound, and All-Order System Horizon Flatness -/

private lemma exists_dual_span_vec4 :
    ∃ (e : Fin 4 → Vec4) (proj : Fin 4 → (Vec4 →L[ℝ] ℝ)),
      ∀ v : Vec4, v = ∑ k : Fin 4, (proj k v) • (e k) := by
  refine ⟨basisVec4, fun k => EuclideanSpace.proj (𝕜 := ℝ) k, fun v => ?_⟩
  ext i
  simp only [Fin.sum_univ_four]
  fin_cases i <;> simp [basisVec4, EuclideanSpace.single]

private lemma c2_add_opNorm_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hOpenV : IsOpen V) {g₁ g₂ : E → ℝ}
    (hg₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ V) (hg₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ V)
    {x : E} (hx : x ∈ V) :
    |g₁ x + g₂ x| ≤ |g₁ x| + |g₂ x| ∧
    ‖fderiv ℝ (fun y => g₁ y + g₂ y) x‖ ≤ ‖fderiv ℝ g₁ x‖ + ‖fderiv ℝ g₂ x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => g₁ y + g₂ y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ g₁) x‖ + ‖fderiv ℝ (fderiv ℝ g₂) x‖ := by
  have hev1 : (fun y => fderiv ℝ (fun z => g₁ z + g₂ z) y) =ᶠ[nhds x]
      fun y => fderiv ℝ g₁ y + fderiv ℝ g₂ y := by
    filter_upwards [hOpenV.mem_nhds hx] with y hy
    have hd1 := (hg₁.contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    have hd2 := (hg₂.contDiffAt (hOpenV.mem_nhds hy)).differentiableAt (by simp)
    exact fderiv_add hd1 hd2
  have h1_eq : fderiv ℝ (fun z => g₁ z + g₂ z) x = fderiv ℝ g₁ x + fderiv ℝ g₂ x :=
    hev1.self_of_nhds
  have h1 : ‖fderiv ℝ (fun y => g₁ y + g₂ y) x‖ ≤ ‖fderiv ℝ g₁ x‖ + ‖fderiv ℝ g₂ x‖ := by
    rw [h1_eq]; exact ContinuousLinearMap.opNorm_add_le _ _
  have hd2_1 : DifferentiableAt ℝ (fderiv ℝ g₁) x :=
    ((hg₁.contDiffAt (hOpenV.mem_nhds hx)).fderiv_right (m := 2) (by simp)).differentiableAt
      (by simp)
  have hd2_2 : DifferentiableAt ℝ (fderiv ℝ g₂) x :=
    ((hg₂.contDiffAt (hOpenV.mem_nhds hx)).fderiv_right (m := 2) (by simp)).differentiableAt
      (by simp)
  have h2 : ‖fderiv ℝ (fderiv ℝ (fun y => g₁ y + g₂ y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ g₁) x‖ + ‖fderiv ℝ (fderiv ℝ g₂) x‖ := by
    rw [hev1.fderiv_eq]
    have hadd : HasFDerivAt (fun y => fderiv ℝ g₁ y + fderiv ℝ g₂ y) _ x :=
      hd2_1.hasFDerivAt.add hd2_2.hasFDerivAt
    rw [hadd.fderiv]
    exact ContinuousLinearMap.opNorm_add_le _ _
  exact ⟨abs_add_le _ _, h1, h2⟩

private lemma c2_sum_fin4_opNorm_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hOpenV : IsOpen V) {g : Fin 4 → E → ℝ}
    (hg : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (g a) V)
    {x : E} (hx : x ∈ V) :
    |∑ a : Fin 4, g a x| ≤ ∑ a : Fin 4, |g a x| ∧
    ‖fderiv ℝ (fun y => ∑ a : Fin 4, g a y) x‖ ≤ ∑ a : Fin 4, ‖fderiv ℝ (g a) x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => ∑ a : Fin 4, g a y)) x‖ ≤
      ∑ a : Fin 4, ‖fderiv ℝ (fderiv ℝ (g a)) x‖ := by
  have hfn : (fun y => ∑ a : Fin 4, g a y) =
      fun y => ((g 0 y + g 1 y) + g 2 y) + g 3 y := by
    ext y; rw [Fin.sum_univ_four]
  have h01 := c2_add_opNorm_bounds hOpenV (hg 0) (hg 1) hx
  have h012 := c2_add_opNorm_bounds hOpenV ((hg 0).add (hg 1)) (hg 2) hx
  have h0123 := c2_add_opNorm_bounds hOpenV (((hg 0).add (hg 1)).add (hg 2)) (hg 3) hx
  have hfn_x : (∑ a : Fin 4, g a x) = g 0 x + g 1 x + g 2 x + g 3 x :=
    Fin.sum_univ_four _
  have ha0 : (∑ a : Fin 4, |g a x|) = |g 0 x| + |g 1 x| + |g 2 x| + |g 3 x| :=
    Fin.sum_univ_four _
  have ha1 : (∑ a : Fin 4, ‖fderiv ℝ (g a) x‖) =
      ‖fderiv ℝ (g 0) x‖ + ‖fderiv ℝ (g 1) x‖ + ‖fderiv ℝ (g 2) x‖ + ‖fderiv ℝ (g 3) x‖ :=
    Fin.sum_univ_four _
  have ha2 : (∑ a : Fin 4, ‖fderiv ℝ (fderiv ℝ (g a)) x‖) =
      ‖fderiv ℝ (fderiv ℝ (g 0)) x‖ + ‖fderiv ℝ (fderiv ℝ (g 1)) x‖ +
        ‖fderiv ℝ (fderiv ℝ (g 2)) x‖ + ‖fderiv ℝ (fderiv ℝ (g 3)) x‖ :=
    Fin.sum_univ_four _
  rw [hfn_x, hfn, ha0, ha1, ha2]
  have e01_1 : ‖fderiv ℝ (g 0 + g 1) x‖ = ‖fderiv ℝ (fun y => g 0 y + g 1 y) x‖ := rfl
  have e012_1 : ‖fderiv ℝ (g 0 + g 1 + g 2) x‖ =
      ‖fderiv ℝ (fun y => g 0 y + g 1 y + g 2 y) x‖ := rfl
  have e01_2 : ‖fderiv ℝ (fderiv ℝ (g 0 + g 1)) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fun y => g 0 y + g 1 y)) x‖ := rfl
  have e012_2 : ‖fderiv ℝ (fderiv ℝ (g 0 + g 1 + g 2)) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fun y => g 0 y + g 1 y + g 2 y)) x‖ := rfl
  refine ⟨by linarith [h01.1, h012.1, h0123.1],
    by linarith [h01.2.1, h012.2.1, h0123.2.1, e01_1, e012_1],
    by linarith [h01.2.2, h012.2.2, h0123.2.2, e01_2, e012_2]⟩

private lemma opNorm_le_of_dual_span
    {E F_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    {m : ℕ} (e : Fin m → E) (proj : Fin m → (E →L[ℝ] ℝ))
    (hSpan : ∀ v : E, v = ∑ k : Fin m, (proj k v) • (e k)) :
    (∀ L : E →L[ℝ] F_sp,
      ‖L‖ ≤ (∑ k : Fin m, ‖proj k‖) * (∑ k : Fin m, ‖L (e k)‖)) ∧
    (∀ B : E →L[ℝ] (E →L[ℝ] F_sp),
      ‖B‖ ≤ (∑ k : Fin m, ‖proj k‖) ^ 2 *
        (∑ j : Fin m, ∑ k : Fin m, ‖B (e j) (e k)‖)) := by
  let Cp : ℝ := ∑ k : Fin m, ‖proj k‖
  have hCp_nn : 0 ≤ Cp := Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _
  have h1 : ∀ L : E →L[ℝ] F_sp, ‖L‖ ≤ Cp * (∑ k : Fin m, ‖L (e k)‖) := by
    intro L
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hCp_nn (Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun v => ?_
    have hv : L v = ∑ k : Fin m, (proj k v) • L (e k) := by
      conv_lhs => rw [hSpan v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul L (proj k v) (e k)
    rw [hv]
    calc ‖∑ k : Fin m, (proj k v) • L (e k)‖
        ≤ ∑ k : Fin m, ‖(proj k v) • L (e k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, |proj k v| * ‖L (e k)‖ :=
          Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin m, (Cp * ‖v‖) * ‖L (e k)‖ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hp_le : ‖proj k‖ ≤ Cp :=
            Finset.single_le_sum (fun j _ => ContinuousLinearMap.opNorm_nonneg (proj j))
              (Finset.mem_univ k)
          calc |proj k v| ≤ ‖proj k‖ * ‖v‖ := by
                simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (proj k) v
            _ ≤ Cp * ‖v‖ := mul_le_mul_of_nonneg_right hp_le (norm_nonneg v)
      _ = Cp * (∑ k : Fin m, ‖L (e k)‖) * ‖v‖ := by
          rw [← Finset.mul_sum]; ring
  refine ⟨h1, fun B => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sq_nonneg Cp)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun u => ?_
  have hBu := h1 (B u)
  have hBu_k : ∀ k : Fin m, ‖B u (e k)‖ ≤ Cp * (∑ j : Fin m, ‖B (e j) (e k)‖) * ‖u‖ := by
    intro k
    let ev_k : (E →L[ℝ] F_sp) →L[ℝ] F_sp := ContinuousLinearMap.apply ℝ F_sp (e k)
    have hLk := h1 (ev_k.comp B)
    calc ‖B u (e k)‖ = ‖(ev_k.comp B) u‖ := rfl
      _ ≤ ‖ev_k.comp B‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ (Cp * ∑ j : Fin m, ‖B (e j) (e k)‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hLk (norm_nonneg u)
  calc ‖B u‖ ≤ Cp * (∑ k : Fin m, ‖B u (e k)‖) := hBu
    _ ≤ Cp * (∑ k : Fin m, (Cp * (∑ j : Fin m, ‖B (e j) (e k)‖) * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hBu_k k) hCp_nn
    _ = Cp ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖B (e j) (e k)‖) * ‖u‖ := by
        have hswap : (∑ k : Fin m, (Cp * (∑ j : Fin m, ‖B (e j) (e k)‖) * ‖u‖)) =
            Cp * ‖u‖ * (∑ j : Fin m, ∑ k : Fin m, ‖B (e j) (e k)‖) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hswap]; ring

private lemma exists_c2_normed_bounds_on_compact_of_span
    {ι : Type*} [Fintype ι]
    {E F_sp : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    {m : ℕ} (e : Fin m → E) (proj : Fin m → (E →L[ℝ] ℝ))
    (hSpan : ∀ v : E, v = ∑ k : Fin m, (proj k v) • (e k))
    {V K : Set E} (hOpenV : IsOpen V) (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hKV : K ⊆ V)
    {X : ι → E → F_sp} (hX : ∀ a : ι, ContDiffOn ℝ (⊤ : ℕ∞) (X a) V) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (a : ι), ∀ x ∈ K,
      ‖X a x‖ ≤ M ∧
      ‖fderiv ℝ (X a) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (X a)) x‖ ≤ M := by
  rcases opNorm_le_of_dual_span (F_sp := F_sp) e proj hSpan with ⟨hOp1, hOp2⟩
  let Cp : ℝ := 1 + ∑ k : Fin m, ‖proj k‖
  have hCp_ge1 : 1 ≤ Cp := by
    dsimp [Cp]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
      ContinuousLinearMap.opNorm_nonneg (proj k)]
  let d1 : ι → Fin m → E → F_sp := fun a k x => fderiv ℝ (X a) x (e k)
  let d2 : ι → Fin m → Fin m → E → F_sp := fun a j k x => fderiv ℝ (d1 a k) x (e j)
  have hd1_sm : ∀ a k, ContDiffOn ℝ (⊤ : ℕ∞) (d1 a k) V := fun a k =>
    (ContinuousLinearMap.apply ℝ F_sp (e k)).contDiff.comp_contDiffOn
      ((hX a).fderiv_of_isOpen hOpenV (by simp))
  have hd2_sm : ∀ a j k, ContDiffOn ℝ (⊤ : ℕ∞) (d2 a j k) V := fun a j k =>
    (ContinuousLinearMap.apply ℝ F_sp (e j)).contDiff.comp_contDiffOn
      ((hd1_sm a k).fderiv_of_isOpen hOpenV (by simp))
  have hd2_eq : ∀ a j k, ∀ x ∈ V, d2 a j k x = fderiv ℝ (fderiv ℝ (X a)) x (e j) (e k) := by
    intro a j k x hx
    let ev_k : (E →L[ℝ] F_sp) →L[ℝ] F_sp := ContinuousLinearMap.apply ℝ F_sp (e k)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (X a)) x :=
      (((hX a).contDiffAt (hOpenV.mem_nhds hx)).fderiv_right (m := 2) (by simp)).differentiableAt
        (by simp)
    change fderiv ℝ (ev_k ∘ fderiv ℝ (X a)) x (e j) = _
    rw [fderiv_comp x ev_k.differentiableAt hdiff]
    simp [ev_k, ContinuousLinearMap.fderiv]
  let term : ι → E → ℝ := fun a x =>
    ‖X a x‖ + Cp * (∑ k : Fin m, ‖d1 a k x‖) +
      Cp ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖)
  have hterm_nn : ∀ a x, 0 ≤ term a x := fun a x => by
    dsimp [term]
    have s1 : 0 ≤ ∑ k : Fin m, ‖d1 a k x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have s2 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hterm_cont : ∀ a : ι, ContinuousOn (term a) K := fun a => by
    have c0 : ContinuousOn (fun x => ‖X a x‖) V :=
      continuous_norm.comp_continuousOn (hX a).continuousOn
    have c1 : ContinuousOn (fun x => Cp * ∑ k : Fin m, ‖d1 a k x‖) V :=
      (continuousOn_const (c := Cp)).mul
        (continuousOn_finsetSum Finset.univ fun k _ =>
          continuous_norm.comp_continuousOn (hd1_sm a k).continuousOn)
    have c2 : ContinuousOn (fun x => Cp ^ 2 * ∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖) V :=
      (continuousOn_const (c := Cp ^ 2)).mul
        (continuousOn_finsetSum Finset.univ fun j _ =>
          continuousOn_finsetSum Finset.univ fun k _ =>
            continuous_norm.comp_continuousOn (hd2_sm a j k).continuousOn)
    exact ((c0.add c1).add c2).mono hKV
  let B_tot : E → ℝ := fun x => 1 + ∑ a : ι, term a x
  have hB_cont : ContinuousOn B_tot K :=
    continuousOn_const.add (continuousOn_finsetSum Finset.univ fun a _ => hterm_cont a)
  rcases hK_comp.exists_isMaxOn hK_ne hB_cont with ⟨x_max, _, hmax⟩
  refine ⟨B_tot x_max, ?_, fun a x hx => ?_⟩
  · have hnn : 0 ≤ ∑ b : ι, term b x_max := Finset.sum_nonneg fun b _ => hterm_nn b x_max
    dsimp [B_tot]; linarith
  · have hxV : x ∈ V := hKV hx
    have hle : term a x ≤ B_tot x_max := by
      have h1 : term a x ≤ ∑ b : ι, term b x :=
        Finset.single_le_sum (fun b _ => hterm_nn b x) (Finset.mem_univ a)
      have h2 : B_tot x ≤ B_tot x_max := hmax hx
      dsimp [B_tot] at h2; linarith
    dsimp [term] at hle
    have s1_nn : 0 ≤ ∑ k : Fin m, ‖d1 a k x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have s2_nn : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hCp_le : (∑ k : Fin m, ‖proj k‖) ≤ Cp := by dsimp [Cp]; linarith
    have hCp2_le : (∑ k : Fin m, ‖proj k‖) ^ 2 ≤ Cp ^ 2 :=
      pow_le_pow_left₀
        (Finset.sum_nonneg fun k _ => ContinuousLinearMap.opNorm_nonneg (proj k)) hCp_le 2
    have hfd1_le : ‖fderiv ℝ (X a) x‖ ≤ Cp * (∑ k : Fin m, ‖d1 a k x‖) :=
      (hOp1 (fderiv ℝ (X a) x)).trans (mul_le_mul_of_nonneg_right hCp_le s1_nn)
    have hfd2_le : ‖fderiv ℝ (fderiv ℝ (X a)) x‖ ≤
        Cp ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖) := by
      have heq_sum : (∑ j : Fin m, ∑ k : Fin m, ‖fderiv ℝ (fderiv ℝ (X a)) x (e j) (e k)‖) =
          ∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖ :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          rw [hd2_eq a j k x hxV]
      calc ‖fderiv ℝ (fderiv ℝ (X a)) x‖
          ≤ (∑ k : Fin m, ‖proj k‖) ^ 2 *
              (∑ j : Fin m, ∑ k : Fin m, ‖fderiv ℝ (fderiv ℝ (X a)) x (e j) (e k)‖) :=
            hOp2 (fderiv ℝ (fderiv ℝ (X a)) x)
        _ = (∑ k : Fin m, ‖proj k‖) ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖) := by
            rw [heq_sum]
        _ ≤ Cp ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖) :=
            mul_le_mul_of_nonneg_right hCp2_le s2_nn
    have p1_nn : 0 ≤ Cp * (∑ k : Fin m, ‖d1 a k x‖) := by positivity
    have p2_nn : 0 ≤ Cp ^ 2 * (∑ j : Fin m, ∑ k : Fin m, ‖d2 a j k x‖) := by positivity
    exact ⟨by linarith [norm_nonneg (X a x)],
      by linarith [norm_nonneg (X a x), hfd1_le],
      by linarith [norm_nonneg (X a x), hfd2_le]⟩

/-- Non-singular `r⁴`-rescaled boosted phase-frame Weyl component `r⁴ W_E(r, proj(q), ψ)`,
smooth across `r = 0` on `(-r_reg, r_reg) × openSphereShell3 × ℝ`. -/
def scaledWeylRaw4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (idx : WaveIdx4) (p : ℝ × Vec3 × ℝ) : ℝ :=
  let r := p.1
  let q' := rotZ3 p.2.2 (unitSphereProj3 p.2.1)
  let numE := collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q' * scaledBoostMat4 r q' * rotZMat4 p.2.2
  let numEi := rotZMat4 (-p.2.2) * scaledBoostInvMat4 r q' *
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q')⁻¹
  tensorFrame13 numE numEi (ikModifiedCurvature4 g Z A_aux (Ψ₀ r q'))
    idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

lemma collarWeylRaw4_eq_inv_pow4_mul_scaledWeylRaw4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (idx : WaveIdx4)
    {r : ℝ} (hr : r ≠ 0) {q : Vec3} (hq : q ∈ openSphereShell3) (ψ : ℝ) :
    collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx r (unitSphereProj3 q) ψ =
      (r⁻¹) ^ 4 * scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (r, q, ψ) := by
  have hqu : unitSphereProj3 q ∈ unitSphere2 := unitSphereProj3_mem_unitSphere2 hq
  rcases collarPhaseFrame_eq_inv_mul_scaled (T := T) (Z := Z) (L₀ := L₀)
      (Ω_rot := Ω_rot) (Ψ₀ := Ψ₀) hr hqu ψ with ⟨hE, hEi⟩
  unfold collarWeylRaw4 scaledWeylRaw4 tensorFrame13
  dsimp only
  rw [hE, hEi]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise `C²` jet norm of `ikModifiedCurvature4 g Z A_aux` at `x : Vec4`. -/
def ikWeylJet2Norm4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4) (x : Vec4) : ℝ :=
  ∑ s : Fin 4, ∑ r' : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
    (|ikModifiedCurvature4 g Z A_aux x s r' m n| +
     (∑ a : Fin 4, |pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x|) +
     (∑ a : Fin 4, ∑ b : Fin 4,
       |pderiv4 b (pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x|))

/-- Master compact `C²` operator-norm bound for `scaledWeylRaw4` on
`[-r_max, r_max] × unitSphere2 × [0, 2π]` in terms of `ikWeylJet2Norm4`. -/
lemma scaledWeylRaw4_c2_bounds_on_compact
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {Ω_rot r₀ r_reg r_max : ℝ}
    (hr_max_nn : 0 ≤ r_max) (hr_max_lt : r_max < r_reg) (hr_lt : r_reg ≤ r₀)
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
    let V_m : Set (ℝ × Vec3 × ℝ) :=
      Ioo (-r_reg) r_reg ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    let K_m : Set (ℝ × Vec3 × ℝ) :=
      Icc (-r_max) r_max ×ˢ (unitSphere2 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
    ∃ C_sc : ℝ, 1 ≤ C_sc ∧
      (∀ idx : WaveIdx4,
        ContDiffOn ℝ (⊤ : ℕ∞) (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) V_m) ∧
      ∀ (idx : WaveIdx4), ∀ p ∈ K_m,
        let jet2W := ikWeylJet2Norm4 g Z A_aux (Ψ₀ p.1 (rotZ3 p.2.2 p.2.1))
        |scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx p| ≤ C_sc * jet2W ∧
        ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) p‖ ≤ C_sc * jet2W ∧
        ‖fderiv ℝ (fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx)) p‖ ≤ C_sc * jet2W := by
  intro V_m K_m
  have hOpenVm : IsOpen V_m := isOpen_Ioo.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hS2_eq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext q; simp [unitSphere2]
  have hKm_comp : IsCompact K_m := by
    dsimp [K_m]; rw [hS2_eq]
    exact isCompact_Icc.prod ((isCompact_sphere (0 : Vec3) 1).prod isCompact_Icc)
  have hKm_ne : K_m.Nonempty :=
    ⟨(0, sphereChart2 0 0, 0), ⟨by linarith, hr_max_nn⟩,
      sphereChart2_mem_unitSphere2 (by norm_num) 0, le_rfl, Real.two_pi_pos.le⟩
  have hKm_sub : K_m ⊆ V_m := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      unitSphere2_subset_openSphereShell3 hp.2.1, trivial⟩
  have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
  have hqrot_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => rotZ3 p.2.2 (unitSphereProj3 p.2.1)) V_m :=
    (contDiffOn_qrot_on_dom r_reg).mono (fun p hp => ⟨hp.1.2, hp.2.1, trivial⟩)
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => p.1) V_m :=
    contDiff_fst.contDiffOn
  have hrq_reg : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      V_m (Ioo (-r_reg) r_reg ×ˢ O_reg) := fun p hp =>
    ⟨hp.1, hS2_O (rotZ3_mem_unitSphere2 p.2.2 (unitSphereProj3_mem_unitSphere2 hp.2.1))⟩
  have hrq_S2 : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      V_m (Ioo (-r₀) r₀ ×ˢ O_S2) := fun p hp =>
    ⟨⟨by linarith [hp.1.1, hr_lt], by linarith [hp.1.2, hr_lt]⟩, hO_sub (hrq_reg hp).2⟩
  let xMaster : ℝ × Vec3 × ℝ → Vec4 :=
    fun p => Ψ₀ p.1 (rotZ3 p.2.2 (unitSphereProj3 p.2.1))
  have hxM_sm : ContDiffOn ℝ (⊤ : ℕ∞) xMaster V_m :=
    hΨ₀_sm.comp (hr_sm.prodMk hqrot_sm) hrq_S2
  have hxM_maps : MapsTo xMaster V_m U :=
    fun p hp => hΨ₀_U _ (hrq_S2 hp).1 _ (hrq_S2 hp).2
  let numE : ℝ × Vec3 × ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    let q' := rotZ3 p.2.2 (unitSphereProj3 p.2.1)
    collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 q' * scaledBoostMat4 p.1 q' * rotZMat4 p.2.2
  let numEi : ℝ × Vec3 × ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    let q' := rotZ3 p.2.2 (unitSphereProj3 p.2.1)
    rotZMat4 (-p.2.2) * scaledBoostInvMat4 p.1 q' *
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 q')⁻¹
  have hnumE_sm : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => numE p i j) V_m := by
    intro i j
    have h1 := fun a b => contDiffOn_comp_rq (hM_sm a b) hr_sm hqrot_sm hrq_reg
    have h2 := fun a b => contDiffOn_comp_rq (contDiff_scaledBoostMat4 a b).contDiffOn
      hr_sm hqrot_sm (fun _ _ => Set.mem_univ _)
    have h3 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => rotZMat4 p.2.2 a b) V_m :=
      fun a b => ((contDiff_rotZMat4 a b).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (contDiffOn_smul_mul3_mat4 (contDiffOn_const (c := (1 : ℝ))) h1 h2 h3 i j).congr
      fun p _ => by simp [numE]
  have hnumEi_sm : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => numEi p i j) V_m := by
    intro i j
    have h1 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => rotZMat4 (-p.2.2) a b) V_m :=
      fun a b => ((contDiff_rotZMat4 a b).comp (contDiff_snd.comp contDiff_snd).neg).contDiffOn
    have h2 := fun a b => contDiffOn_comp_rq (contDiff_scaledBoostInvMat4 a b).contDiffOn
      hr_sm hqrot_sm (fun _ _ => Set.mem_univ _)
    have h3 := fun a b => contDiffOn_comp_rq (hMinv_sm a b) hr_sm hqrot_sm hrq_reg
    exact (contDiffOn_smul_mul3_mat4 (contDiffOn_const (c := (1 : ℝ))) h1 h2 h3 i j).congr
      fun p _ => by simp [numEi]
  let A_coeff : WaveIdx4 × WaveIdx4 → ℝ × Vec3 × ℝ → ℝ := fun q_idx p =>
    numEi p q_idx.1.1 q_idx.2.1 * numE p q_idx.2.2.1 q_idx.1.2.1 *
      numE p q_idx.2.2.2.1 q_idx.1.2.2.1 * numE p q_idx.2.2.2.2 q_idx.1.2.2.2
  have hA_sm : ∀ q_idx, ContDiffOn ℝ (⊤ : ℕ∞) (A_coeff q_idx) V_m := fun q_idx =>
    (((hnumEi_sm _ _).mul (hnumE_sm _ _)).mul (hnumE_sm _ _)).mul (hnumE_sm _ _)
  have hsc_eq : ∀ idx : WaveIdx4, scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx =
      fun p => ∑ s : Fin 4, ∑ r' : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        A_coeff (idx, (s, r', m, n)) p *
          ikModifiedCurvature4 g Z A_aux (xMaster p) s r' m n := by
    intro idx; ext p
    unfold scaledWeylRaw4 tensorFrame13
    dsimp only [A_coeff, numE, numEi, xMaster]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r' _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  have hsc_sm : ∀ idx : WaveIdx4,
      ContDiffOn ℝ (⊤ : ℕ∞) (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) V_m := by
    intro idx; rw [hsc_eq idx]
    refine contDiffOn_sum_fin4 fun s => contDiffOn_sum_fin4 fun r' =>
      contDiffOn_sum_fin4 fun m => contDiffOn_sum_fin4 fun n => ?_
    exact (hA_sm (idx, (s, r', m, n))).mul
      (((hW_sm s r' m n).comp hxM_sm hxM_maps).congr fun _ _ => rfl)
  rcases exists_dual_span_domVec3Phase with ⟨e_dom, proj_dom, hSpan_dom⟩
  rcases exists_c2_normed_bounds_on_compact_of_span e_dom proj_dom hSpan_dom
      hOpenVm hKm_comp hKm_ne hKm_sub hA_sm with ⟨M_A, hMA_ge1, hA_bds⟩
  rcases exists_c2_normed_bounds_on_compact_of_span e_dom proj_dom hSpan_dom
      hOpenVm hKm_comp hKm_ne hKm_sub (fun _ : Unit => hxM_sm) with ⟨M_X, hMX_ge1, hX_bds⟩
  let C_term : ℝ := M_A * (1 + 2 * M_X + M_X ^ 2 + M_X)
  have hCt_ge1 : 1 ≤ C_term := by dsimp [C_term]; nlinarith
  refine ⟨C_term, hCt_ge1, hsc_sm, fun idx p hp => ?_⟩
  intro jet2W
  let x : Vec4 := Ψ₀ p.1 (rotZ3 p.2.2 p.2.1)
  have hp_V : p ∈ V_m := hKm_sub hp
  have hx_eq : xMaster p = x := by
    dsimp [xMaster, x]; rw [unitSphereProj3_eq_self hp.2.1]
  have hx_U : x ∈ U := hx_eq ▸ hxM_maps hp_V
  have hX_p := (hX_bds () p hp).2
  let termf : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ × Vec3 × ℝ → ℝ := fun s r' m n q =>
    A_coeff (idx, (s, r', m, n)) q * ikModifiedCurvature4 g Z A_aux (xMaster q) s r' m n
  have htf_sm : ∀ s r' m n, ContDiffOn ℝ (⊤ : ℕ∞) (termf s r' m n) V_m := fun s r' m n =>
    (hA_sm (idx, (s, r', m, n))).mul (((hW_sm s r' m n).comp hxM_sm hxM_maps).congr fun _ _ => rfl)
  have htf_bd : ∀ s r' m n : Fin 4,
      let w0 := |ikModifiedCurvature4 g Z A_aux x s r' m n|
      let w1 := ∑ a : Fin 4, |pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x|
      let w2 := ∑ a : Fin 4, ∑ b : Fin 4,
        |pderiv4 b (pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x|
      |termf s r' m n p| ≤ C_term * (w0 + w1 + w2) ∧
      ‖fderiv ℝ (termf s r' m n) p‖ ≤ C_term * (w0 + w1 + w2) ∧
      ‖fderiv ℝ (fderiv ℝ (termf s r' m n)) p‖ ≤ C_term * (w0 + w1 + w2) := by
    intro s r' m n w0 w1 w2
    have hAb := hA_bds (idx, (s, r', m, n)) p hp
    have hmc := c2_mul_comp_opNorm_bounds hOpenVm hOpenU (hA_sm (idx, (s, r', m, n)))
      (hW_sm s r' m n) hxM_sm hxM_maps hp_V
    rw [hx_eq] at hmc
    have hdf1 : ‖fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x‖ ≤ w1 :=
      vec4_opNorm_fderiv_le_sum_pderiv4
    have hdf2 : ‖fderiv ℝ (fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x‖ ≤ w2 :=
      vec4_opNorm_fderiv2_le_sum_pderiv4 hOpenU (hW_sm s r' m n) hx_U
    have hw0_nn : 0 ≤ w0 := abs_nonneg _
    have hw1_nn : 0 ≤ w1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw2_nn : 0 ≤ w2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hfn0 : |A_coeff (idx, (s, r', m, n)) p| ≤ M_A := by
      simpa [Real.norm_eq_abs] using hAb.1
    have hfn1 : ‖fderiv ℝ (A_coeff (idx, (s, r', m, n))) p‖ ≤ M_A := hAb.2.1
    have hfn2 : ‖fderiv ℝ (fderiv ℝ (A_coeff (idx, (s, r', m, n)))) p‖ ≤ M_A := hAb.2.2
    refine ⟨?_, ?_, ?_⟩
    · have hm0 : |termf s r' m n p| ≤ |A_coeff (idx, (s, r', m, n)) p| * w0 := by
        dsimp [termf, w0]; rw [hx_eq]; exact hmc.1
      calc |termf s r' m n p| ≤ |A_coeff (idx, (s, r', m, n)) p| * w0 := hm0
        _ ≤ M_A * w0 := mul_le_mul_of_nonneg_right hfn0 hw0_nn
        _ ≤ C_term * (w0 + w1 + w2) := by
          have hMA_nn : 0 ≤ M_A := by linarith
          have hMX_nn : 0 ≤ M_X := by linarith
          have hsub : 0 ≤ C_term * (w0 + w1 + w2) - M_A * w0 := by
            rw [show C_term * (w0 + w1 + w2) - M_A * w0 =
              M_A * ((3 * M_X + M_X ^ 2) * w0 + (1 + 3 * M_X + M_X ^ 2) * (w1 + w2)) by
              dsimp [C_term]; ring]
            positivity
          linarith
    · have hprod_fx :
          ‖fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x‖ *
            ‖fderiv ℝ xMaster p‖ ≤ w1 * M_X :=
        mul_le_mul hdf1 hX_p.1 (ContinuousLinearMap.opNorm_nonneg _) hw1_nn
      calc ‖fderiv ℝ (termf s r' m n) p‖
          ≤ ‖fderiv ℝ (A_coeff (idx, (s, r', m, n))) p‖ * w0 +
              |A_coeff (idx, (s, r', m, n)) p| *
                (‖fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x‖ *
                  ‖fderiv ℝ xMaster p‖) := by
            dsimp [termf, w0]; linarith [hmc.2.1]
        _ ≤ M_A * w0 + M_A * (w1 * M_X) :=
            add_le_add (mul_le_mul_of_nonneg_right hfn1 hw0_nn)
              (mul_le_mul hfn0 hprod_fx
                (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
                  (ContinuousLinearMap.opNorm_nonneg _))
                (by linarith))
        _ ≤ C_term * (w0 + w1 + w2) := by
          have hMA_nn : 0 ≤ M_A := by linarith
          have hMX_nn : 0 ≤ M_X := by linarith
          have hsub : 0 ≤ C_term * (w0 + w1 + w2) - (M_A * w0 + M_A * (w1 * M_X)) := by
            rw [show C_term * (w0 + w1 + w2) - (M_A * w0 + M_A * (w1 * M_X)) =
              M_A * ((3 * M_X + M_X ^ 2) * w0 + (1 + 2 * M_X + M_X ^ 2) * w1 +
                (1 + 3 * M_X + M_X ^ 2) * w2) by dsimp [C_term]; ring]
            positivity
          linarith
    · have hX_sq : ‖fderiv ℝ xMaster p‖ ^ 2 ≤ M_X ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hX_p.1 2
      have hp_fx :
          ‖fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x‖ *
            ‖fderiv ℝ xMaster p‖ ≤ w1 * M_X :=
        mul_le_mul hdf1 hX_p.1 (ContinuousLinearMap.opNorm_nonneg _) hw1_nn
      have hp_f2x :
          ‖fderiv ℝ (fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x‖ *
            ‖fderiv ℝ xMaster p‖ ^ 2 +
          ‖fderiv ℝ (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x‖ *
            ‖fderiv ℝ (fderiv ℝ xMaster) p‖ ≤
          w2 * M_X ^ 2 + w1 * M_X :=
        add_le_add
          (mul_le_mul hdf2 hX_sq (sq_nonneg _) hw2_nn)
          (mul_le_mul hdf1 hX_p.2 (ContinuousLinearMap.opNorm_nonneg _) hw1_nn)
      calc ‖fderiv ℝ (fderiv ℝ (termf s r' m n)) p‖
          ≤ M_A * w0 + 2 * M_A * (w1 * M_X) + M_A * (w2 * M_X ^ 2 + w1 * M_X) := by
            have t1 := mul_le_mul_of_nonneg_right hfn2 hw0_nn
            have t2 := mul_le_mul
              (by linarith : 2 * ‖fderiv ℝ (A_coeff (idx, (s, r', m, n))) p‖ ≤ 2 * M_A)
              hp_fx
              (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
                (ContinuousLinearMap.opNorm_nonneg _))
              (by linarith)
            have t3 := mul_le_mul hfn0 hp_f2x
              (add_nonneg
                (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (sq_nonneg _))
                (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
                  (ContinuousLinearMap.opNorm_nonneg _)))
              (by linarith)
            dsimp [termf, w0]; linarith [hmc.2.2, t1, t2, t3]
        _ ≤ C_term * (w0 + w1 + w2) := by
          have hMA_nn : 0 ≤ M_A := by linarith
          have hMX_nn : 0 ≤ M_X := by linarith
          have hsub : 0 ≤ C_term * (w0 + w1 + w2) -
              (M_A * w0 + 2 * M_A * (w1 * M_X) + M_A * (w2 * M_X ^ 2 + w1 * M_X)) := by
            rw [show C_term * (w0 + w1 + w2) -
                (M_A * w0 + 2 * M_A * (w1 * M_X) + M_A * (w2 * M_X ^ 2 + w1 * M_X)) =
              M_A * ((3 * M_X + M_X ^ 2) * w0 + (1 + M_X ^ 2) * w1 + (1 + 3 * M_X) * w2) by
              dsimp [C_term]; ring]
            positivity
          linarith
  have hs4 := c2_sum_fin4_opNorm_bounds hOpenVm
    (fun s => contDiffOn_sum_fin4 fun r' => contDiffOn_sum_fin4 fun m =>
      contDiffOn_sum_fin4 fun n => htf_sm s r' m n) hp_V
  have hs3 := fun s => c2_sum_fin4_opNorm_bounds hOpenVm
    (fun r' => contDiffOn_sum_fin4 fun m => contDiffOn_sum_fin4 fun n => htf_sm s r' m n) hp_V
  have hs2 := fun s r' => c2_sum_fin4_opNorm_bounds hOpenVm
    (fun m => contDiffOn_sum_fin4 fun n => htf_sm s r' m n) hp_V
  have hs1 := fun s r' m => c2_sum_fin4_opNorm_bounds hOpenVm
    (fun n => htf_sm s r' m n) hp_V
  have hsum_ident :
      (∑ s : Fin 4, ∑ r' : Fin 4, ∑ m : Fin 4, ∑ n : Fin 4,
        C_term * (|ikModifiedCurvature4 g Z A_aux x s r' m n| +
          (∑ a : Fin 4, |pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x|) +
          (∑ a : Fin 4, ∑ b : Fin 4,
            |pderiv4 b (pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x|))) =
      C_term * jet2W := by
    dsimp only [jet2W, ikWeylJet2Norm4, x]
    simp_rw [← Finset.mul_sum]
  rw [hsc_eq idx]
  refine ⟨?_, ?_, ?_⟩
  · calc |∑ s, ∑ r', ∑ m, ∑ n, termf s r' m n p|
        ≤ ∑ s, ∑ r', ∑ m, ∑ n, |termf s r' m n p| :=
          hs4.1.trans (Finset.sum_le_sum fun s _ => (hs3 s).1.trans
            (Finset.sum_le_sum fun r' _ => (hs2 s r').1.trans
              (Finset.sum_le_sum fun m _ => (hs1 s r' m).1)))
      _ ≤ ∑ s, ∑ r', ∑ m, ∑ n, C_term * _ :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r' _ =>
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => (htf_bd s r' m n).1
      _ = C_term * jet2W := hsum_ident
  · calc ‖fderiv ℝ (fun q => ∑ s, ∑ r', ∑ m, ∑ n, termf s r' m n q) p‖
        ≤ ∑ s, ∑ r', ∑ m, ∑ n, ‖fderiv ℝ (termf s r' m n) p‖ :=
          hs4.2.1.trans (Finset.sum_le_sum fun s _ => (hs3 s).2.1.trans
            (Finset.sum_le_sum fun r' _ => (hs2 s r').2.1.trans
              (Finset.sum_le_sum fun m _ => (hs1 s r' m).2.1)))
      _ ≤ ∑ s, ∑ r', ∑ m, ∑ n, C_term * _ :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r' _ =>
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => (htf_bd s r' m n).2.1
      _ = C_term * jet2W := hsum_ident
  · calc ‖fderiv ℝ (fderiv ℝ (fun q => ∑ s, ∑ r', ∑ m, ∑ n, termf s r' m n q)) p‖
        ≤ ∑ s, ∑ r', ∑ m, ∑ n, ‖fderiv ℝ (fderiv ℝ (termf s r' m n)) p‖ :=
          hs4.2.2.trans (Finset.sum_le_sum fun s _ => (hs3 s).2.2.trans
            (Finset.sum_le_sum fun r' _ => (hs2 s r').2.2.trans
              (Finset.sum_le_sum fun m _ => (hs1 s r' m).2.2)))
      _ ≤ ∑ s, ∑ r', ∑ m, ∑ n, C_term * _ :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r' _ =>
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => (htf_bd s r' m n).2.2
      _ = C_term * jet2W := hsum_ident

private lemma ikWeylJet2Norm4_le_of_pointwise
    {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4} {x : Vec4} {B : ℝ}
    (h0 : ∀ s r' m n : Fin 4, |ikModifiedCurvature4 g Z A_aux x s r' m n| ≤ B)
    (h1 : ∀ a s r' m n : Fin 4,
      |pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n) x| ≤ B)
    (h2 : ∀ b a s r' m n : Fin 4,
      |pderiv4 b (pderiv4 a (fun z => ikModifiedCurvature4 g Z A_aux z s r' m n)) x| ≤ B) :
    ikWeylJet2Norm4 g Z A_aux x ≤ 5376 * B := by
  unfold ikWeylJet2Norm4
  calc _ ≤ ∑ _s : Fin 4, ∑ _r' : Fin 4, ∑ _m : Fin 4, ∑ _n : Fin 4,
          (B + (∑ _a : Fin 4, B) + (∑ _a : Fin 4, ∑ _b : Fin 4, B)) := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun r' _ =>
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
        exact add_le_add
          (add_le_add (h0 s r' m n) (Finset.sum_le_sum fun a _ => h1 a s r' m n))
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h2 b a s r' m n)
    _ = 5376 * B := by simp; ring

private noncomputable def dilationAdapterWeylCoeff4
    (a₀ : ℝ) (idx : Fin 3 × Bool × WaveIdx4 × WaveIdx4) (w : Vec4) : ℝ :=
  ((w 1)⁻¹) ^ 4 *
    (sphereGraphAdapterMat4 a₀ idx.1 idx.2.1 w)⁻¹ idx.2.2.1.1 idx.2.2.2.1 *
    (sphereGraphAdapterMat4 a₀ idx.1 idx.2.1 w) idx.2.2.2.2.1 idx.2.2.1.2.1 *
    (sphereGraphAdapterMat4 a₀ idx.1 idx.2.1 w) idx.2.2.2.2.2.1 idx.2.2.1.2.2.1 *
    (sphereGraphAdapterMat4 a₀ idx.1 idx.2.1 w) idx.2.2.2.2.2.2 idx.2.2.1.2.2.2

private noncomputable def dilationPullbackWeyl4
    (g A_aux : Sym2Field4) (Z : VecField4) (Ξ : Vec4 → Vec4)
    (e a b d : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹
    (ikModifiedCurvature4 g Z A_aux (Ξ w)) e a b d

private noncomputable def dilationProj123L : Vec4 →L[ℝ] Vec4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 2 (1 : ℝ)) +
  (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single 3 (1 : ℝ))

private noncomputable def dilationScaledTerm4
    (g A_aux : Sym2Field4) (T Z L₀ : VecField4) (Ω_rot a₀ : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (k : Fin 3) (σ_s : Bool)
    (e a b d A B C F_i : Fin 4) (Φ_dil : Vec4 → ℝ × Vec3 × ℝ) (w : Vec4) : ℝ :=
  dilationAdapterWeylCoeff4 a₀ (k, σ_s, (e, a, b, d), (A, B, C, F_i)) w *
    scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i) (Φ_dil w)

private noncomputable def dilationScaledSum4
    (g A_aux : Sym2Field4) (T Z L₀ : VecField4) (Ω_rot a₀ : ℝ)
    (Ψ₀ : ℝ → Vec3 → Vec4) (k : Fin 3) (σ_s : Bool)
    (e a b d : Fin 4) (Φ_dil : Vec4 → ℝ × Vec3 × ℝ) (w : Vec4) : ℝ :=
  ∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ F_i : Fin 4,
    dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil w

/-- Uniform bound on `pderiv4 β (pderiv4 α (W_pb ψ · e a b d)) z_base` across all `6` hemisphere
charts `(k, σ_s)`, all `z_base ∈ dilationBaseSlice4`, all `0 < |r_star| ≤ min 1 (r_reg / 3)`,
all `ψ ∈ [0, 2π]`, and all `9` spatial coordinate pairs `α, β ∈ {1, 2, 3}` (`0 sorry`). -/
theorem boostDilation_pderiv2_weyl_uniform_bound
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {r_aff Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3} (hOpen_S2 : IsOpen O_S2)
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_reg : 0 < r_reg) (hr_lt : r_reg ≤ r₀)
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_ΦT : ∀ s : ℝ, ∀ x ∈ U, ∀ μ ν : Fin 4, pullbackSym2_4 (ΦT s) A_aux x μ ν = A_aux x μ ν)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hA_H : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0)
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
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hdet_M : ∀ r ∈ Ioo (-r_reg) r_reg, ∀ q ∈ O_reg,
      (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r q).det ≠ 0)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hΞ_sm_all : ∀ (r_star : ℝ), r_star ≠ 0 → |r_star| ≤ min 1 (r_reg / 3) →
      ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool),
        ContDiffOn ℝ (⊤ : ℕ∞) (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) dilationBox4 ∧
        MapsTo (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) dilationBox4 U ∧
        ∀ w ∈ dilationBox4,
          (jacobianMat4 (collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star) w).det ≠ 0) :
    ∃ M_DW : ℝ, 0 ≤ M_DW ∧
      ∀ {r_star : ℝ}, r_star ≠ 0 → |r_star| ≤ min 1 (r_reg / 3) →
        ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
          ∀ (k : Fin 3) (σ_s : Bool), ∀ z_base ∈ dilationBaseSlice4,
            ∀ (e a b d α β : Fin 4), α ≠ 0 → β ≠ 0 →
              let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
              |pderiv4 β (pderiv4 α (fun w =>
                tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹
                  (ikModifiedCurvature4 g Z A_aux (Ξ w)) e a b d)) z_base| ≤ M_DW := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  let r_max : ℝ := r_reg / 2
  have hrm_nn : 0 ≤ r_max := by dsimp [r_max]; positivity
  have hrm_lt_reg : r_max < r_reg := by dsimp [r_max]; linarith
  have hrm_lt_r0 : r_max < r₀ := lt_of_lt_of_le hrm_lt_reg hr_lt
  rcases scaledWeylRaw4_c2_bounds_on_compact hOpenU hO_sub hS2_O hrm_nn hrm_lt_reg hr_lt
      hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with
    ⟨C_sc, hCsc_ge1, hsc_sm, hsc_bds⟩
  rcases ikSystem_all_order_sphere_flatness hOpenU ha₀ hrm_nn hrm_lt_r0 hS2_S2 hH_ra
      hg hSymm hdet_g hZ hL₀_sm hA hra_sm hL₀_cal hA_H hA_ode hjets
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_deriv hΓ_bds 4 with ⟨C_4, hC4_nn, hFlat4⟩
  rcases exists_dual_span_vec4 with ⟨e_v4, proj_v4, hSpan_v4⟩
  have hDc_sm : ∀ idx, ContDiffOn ℝ (⊤ : ℕ∞) (dilationAdapterWeylCoeff4 a₀ idx) dilationBox4 := by
    intro idx; unfold dilationAdapterWeylCoeff4
    rcases contDiffOn_sphereGraphAdapterMat4 ha₀ idx.1 idx.2.1 with ⟨hD, hDi⟩
    have hw1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => ((w 1)⁻¹) ^ 4) dilationBox4 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn).inv
        fun w hw => by change w 1 ≠ 0; linarith [hw.2.1.1]).pow 4
    exact (((hw1.mul (hDi _ _)).mul (hD _ _)).mul (hD _ _)).mul (hD _ _)
  rcases exists_c2_normed_bounds_on_compact_of_span e_v4 proj_v4 hSpan_v4
      isOpen_dilationBox4 isCompact_dilationBaseSlice4
      nonempty_dilationBaseSlice4 dilationBaseSlice4_subset_dilationBox4 hDc_sm with
    ⟨M_D, hMD_ge1, hD_bds⟩
  let Φ_κ : Fin 3 × Bool → Vec4 → ℝ × Vec3 × ℝ := fun ks w =>
    ((0 : ℝ), sphereGraphChart ks.1 ks.2 (w 2) (w 3), (0 : ℝ))
  have hΦκ_sm : ∀ ks, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_κ ks) dilationBox4 := fun ks =>
    contDiffOn_const.prodMk
      ((contDiffOn_sphereGraph_on_box ks.1 ks.2).1.prodMk contDiffOn_const)
  rcases exists_c2_normed_bounds_on_compact_of_span e_v4 proj_v4 hSpan_v4
      isOpen_dilationBox4 isCompact_dilationBaseSlice4
      nonempty_dilationBaseSlice4 dilationBaseSlice4_subset_dilationBox4 hΦκ_sm with
    ⟨M_κ, hMκ_ge1, hκ_bds⟩
  let C_dil : ℝ := M_D * (1 + 2 * (1 + M_κ) + (1 + M_κ) ^ 2 + M_κ)
  let M_DW : ℝ := 256 * C_dil * (C_sc * (5376 * C_4))
  have hMDW_nn : 0 ≤ M_DW := by
    have hMD_nn : 0 ≤ M_D := by linarith
    have hMκ_nn : 0 ≤ M_κ := by linarith
    have hCsc_nn : 0 ≤ C_sc := by linarith
    dsimp [M_DW, C_dil]; positivity
  refine ⟨M_DW, hMDW_nn, ?_⟩
  intro r_star hr_ne hr_le ψ hψ k σ_s z_base hzb e a b d α β hα hβ Ξ
  have hr_le_1 : |r_star| ≤ 1 := le_trans hr_le (min_le_left _ _)
  have hr_le_3 : |r_star| ≤ r_reg / 3 := le_trans hr_le (min_le_right _ _)
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hp123_val : ∀ w : Vec4, dilationProj123L w = mkVec4 0 (w 1) (w 2) (w 3) := fun w => by
    ext i; fin_cases i <;> simp [dilationProj123L, mkVec4, EuclideanSpace.single]
  have hp123_maps : MapsTo dilationProj123L dilationBox4 dilationBox4 := fun w hw => by
    rw [hp123_val w]
    exact ⟨by simp [mkVec4], by simpa [mkVec4] using hw.2.1, by simpa [mkVec4] using hw.2.2⟩
  have hp123_fix : ∀ u : Vec4, u 0 = 0 → dilationProj123L u = u := fun u hu0 => by
    rw [hp123_val u]; ext i; fin_cases i <;> simp [mkVec4, hu0]
  have hp123_basis : ∀ γ : Fin 4, γ ≠ 0 → dilationProj123L (basisVec4 γ) = basisVec4 γ := by
    intro γ hγ
    exact hp123_fix _ (by simp [basisVec4, EuclideanSpace.single, hγ.symm])
  rcases hΞ_sm_all r_star hr_ne hr_le ψ k σ_s with ⟨hΞ_sm, hΞ_maps, hJ_det⟩
  have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
  have hJ_sm : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat4 Ξ w i j) dilationBox4 :=
    fun i j => contDiffOn_pderiv4_of_isOpen isOpen_dilationBox4
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hΞ_sm) j
  have hJi_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (dilationPullbackWeyl4 g A_aux Z Ξ e a b d) dilationBox4 := by
    unfold dilationPullbackWeyl4 tensorFrame13
    refine contDiffOn_sum_fin4 fun s => contDiffOn_sum_fin4 fun r' =>
      contDiffOn_sum_fin4 fun m => contDiffOn_sum_fin4 fun n => ?_
    exact ((((hJi_sm e s).mul (((hW_sm s r' m n).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul
      (hJ_sm r' a)).mul (hJ_sm m b)).mul (hJ_sm n d)
  have hG_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) dilationBox4 :=
    hF_sm.comp dilationProj123L.contDiff.contDiffOn hp123_maps
  have hp_eq :
      pderiv4 β (pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d)) z_base =
      pderiv4 β (pderiv4 α
        (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base := by
    have hp1_on : ∀ u ∈ dilationBox4, u 0 = 0 →
        pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) u =
        pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d) u := by
      intro u hu hu0
      have hFd : DifferentiableAt ℝ (dilationPullbackWeyl4 g A_aux Z Ξ e a b d)
          (dilationProj123L u) := by
        rw [hp123_fix u hu0]
        exact (hF_sm.contDiffAt (isOpen_dilationBox4.mem_nhds hu)).differentiableAt (by simp)
      unfold pderiv4
      rw [fderiv_comp u hFd dilationProj123L.differentiableAt, ContinuousLinearMap.comp_apply,
        dilationProj123L.fderiv, hp123_fix u hu0, hp123_basis α hα]
    let eβ : Vec4 := basisVec4 β
    have hγ_d : HasDerivAt (fun t : ℝ => z_base + t • eβ) eβ 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) z_base).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const eβ)
      rwa [zero_add, one_smul] at h0
    have hγ_cont : Continuous (fun t : ℝ => z_base + t • eβ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev_line :
        (fun t : ℝ => pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d) (z_base + t • eβ)) =ᶠ[nhds 0]
        fun t : ℝ => pderiv4 α
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) (z_base + t • eβ) := by
      have hmem0 : (0 : ℝ) ∈ (fun t : ℝ => z_base + t • eβ) ⁻¹' dilationBox4 := by
        simpa using hzb_box
      filter_upwards [(isOpen_dilationBox4.preimage hγ_cont).mem_nhds hmem0] with t ht
      refine (hp1_on _ ht ?_).symm
      have heβ0 : eβ 0 = 0 := by simp [eβ, basisVec4, EuclideanSpace.single, hβ.symm]
      simp [hzb.1, heβ0]
    have hzb0 : z_base + (0 : ℝ) • eβ = z_base := by simp
    have hdF : DifferentiableAt ℝ
        (pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d)) (z_base + (0 : ℝ) • eβ) := by
      rw [hzb0]
      exact ((contDiffOn_pderiv4_of_isOpen isOpen_dilationBox4 hF_sm α).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ
        (pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L))
        (z_base + (0 : ℝ) • eβ) := by
      rw [hzb0]
      exact ((contDiffOn_pderiv4_of_isOpen isOpen_dilationBox4 hG_sm α).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
    have h1 : HasDerivAt
        (fun t : ℝ => pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d) (z_base + t • eβ))
        (pderiv4 β (pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d)) z_base) 0 := by
      have hc := hdF.hasFDerivAt.comp_hasDerivAt 0 hγ_d
      rwa [hzb0] at hc
    have h2 : HasDerivAt
        (fun t : ℝ => pderiv4 α
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) (z_base + t • eβ))
        (pderiv4 β (pderiv4 α
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base) 0 := by
      have hc := hdG.hasFDerivAt.comp_hasDerivAt 0 hγ_d
      rwa [hzb0] at hc
    exact h1.unique (h2.congr_of_eventuallyEq hev_line)
  have hp_le_op :
      |pderiv4 β (pderiv4 α
        (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base| ≤
      ‖fderiv ℝ (fderiv ℝ
        (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base‖ := by
    let eα : Vec4 := basisVec4 α
    let eβ : Vec4 := basisVec4 β
    let evα : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ eα
    have hdG1 : DifferentiableAt ℝ
        (fderiv ℝ (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base :=
      (((hG_sm.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).fderiv_right
        (m := 2) (by simp))).differentiableAt (by simp)
    have happly :
        pderiv4 β (pderiv4 α
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base =
        (fderiv ℝ (fderiv ℝ
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base eβ) eα := by
      change fderiv ℝ (evα ∘ fderiv ℝ
        (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base eβ = _
      rw [fderiv_comp z_base evα.differentiableAt hdG1]
      simp [evα, ContinuousLinearMap.fderiv]
    have hnα : ‖eα‖ = 1 := by simp [eα, basisVec4]
    have hnβ : ‖eβ‖ = 1 := by simp [eβ, basisVec4]
    rw [happly, ← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ
            (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base eβ) eα‖
        ≤ ‖fderiv ℝ (fderiv ℝ
            (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base eβ‖ * ‖eα‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ
            (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base‖ * ‖eβ‖) * ‖eα‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ
            (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base‖ := by
          rw [hnα, hnβ]; ring
  let L₁ : Vec4 →L[ℝ] ℝ × Vec3 × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight ((1 : ℝ), (0 : Vec3), (0 : ℝ))
  let Φ_dil : Vec4 → ℝ × Vec3 × ℝ := fun w =>
    ((0 : ℝ), (0 : Vec3), ψ) + r_star • L₁ w + Φ_κ (k, σ_s) w
  have hΦ_val : ∀ w : Vec4, Φ_dil w = (r_star * w 1, sphereGraphChart k σ_s (w 2) (w 3), ψ) := by
    intro w; ext <;> simp [Φ_dil, L₁, Φ_κ]
  let V_m : Set (ℝ × Vec3 × ℝ) :=
    Ioo (-r_reg) r_reg ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenVm : IsOpen V_m := isOpen_Ioo.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ_dil dilationBox4 :=
    (contDiffOn_const.add (L₁.contDiff.contDiffOn.const_smul r_star)).add (hΦκ_sm (k, σ_s))
  have hΦ_maps : MapsTo Φ_dil dilationBox4 V_m := fun w hw => by
    rw [hΦ_val w]
    have hw1_abs : |w 1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
    have hrw_abs : |r_star * w 1| < r_reg := by
      rw [abs_mul]
      calc |r_star| * |w 1| ≤ (r_reg / 3) * (3 / 2) :=
            mul_le_mul hr_le_3 hw1_abs.le (abs_nonneg _) (by linarith)
        _ < r_reg := by linarith
    exact ⟨abs_lt.mp hrw_abs,
      unitSphere2_subset_openSphereShell3
        (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])),
      trivial⟩
  have hL1_norm : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    simpa [L₁, Prod.norm_def, Real.norm_eq_abs] using hv1
  have hΦ_d1_bd : ‖fderiv ℝ Φ_dil z_base‖ ≤ 1 + M_κ := by
    have hd_cst : HasFDerivAt (fun w : Vec4 => ((0 : ℝ), (0 : Vec3), ψ) + r_star • L₁ w)
        (r_star • L₁) z_base := by
      have h0 := (hasFDerivAt_const ((0 : ℝ), (0 : Vec3), ψ) z_base).add
        (L₁.hasFDerivAt.const_smul r_star)
      rwa [zero_add] at h0
    have hd_κ : DifferentiableAt ℝ (Φ_κ (k, σ_s)) z_base :=
      ((hΦκ_sm (k, σ_s)).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt
        (by simp)
    have hd_tot : HasFDerivAt Φ_dil (r_star • L₁ + fderiv ℝ (Φ_κ (k, σ_s)) z_base) z_base :=
      hd_cst.add hd_κ.hasFDerivAt
    rw [hd_tot.fderiv]
    calc ‖r_star • L₁ + fderiv ℝ (Φ_κ (k, σ_s)) z_base‖
        ≤ ‖r_star • L₁‖ + ‖fderiv ℝ (Φ_κ (k, σ_s)) z_base‖ :=
          ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ |r_star| * ‖L₁‖ + M_κ := add_le_add
          (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le r_star L₁)
          (hκ_bds (k, σ_s) z_base hzb).2.1
      _ ≤ 1 * 1 + M_κ := add_le_add
          (mul_le_mul hr_le_1 hL1_norm (ContinuousLinearMap.opNorm_nonneg _) zero_le_one) le_rfl
      _ = 1 + M_κ := by ring
  have hΦ_d2_bd : ‖fderiv ℝ (fderiv ℝ Φ_dil) z_base‖ ≤ M_κ := by
    have hev_d1 : fderiv ℝ Φ_dil =ᶠ[nhds z_base]
        fun y => r_star • L₁ + fderiv ℝ (Φ_κ (k, σ_s)) y := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with y hy
      have hdc : HasFDerivAt (fun w : Vec4 => ((0 : ℝ), (0 : Vec3), ψ) + r_star • L₁ w)
          (r_star • L₁) y := by
        have h0 := (hasFDerivAt_const ((0 : ℝ), (0 : Vec3), ψ) y).add
          (L₁.hasFDerivAt.const_smul r_star)
        rwa [zero_add] at h0
      have hdk : DifferentiableAt ℝ (Φ_κ (k, σ_s)) y :=
        ((hΦκ_sm (k, σ_s)).contDiffAt (isOpen_dilationBox4.mem_nhds hy)).differentiableAt
          (by simp)
      exact (hdc.add hdk.hasFDerivAt).fderiv
    rw [hev_d1.fderiv_eq]
    have hd2k : DifferentiableAt ℝ (fderiv ℝ (Φ_κ (k, σ_s))) z_base :=
      (((hΦκ_sm (k, σ_s)).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).fderiv_right
        (m := 2) (by simp)).differentiableAt (by simp)
    have hadd2 : HasFDerivAt (fun y => r_star • L₁ + fderiv ℝ (Φ_κ (k, σ_s)) y) _ z_base :=
      (hasFDerivAt_const (r_star • L₁) z_base).add hd2k.hasFDerivAt
    rw [hadd2.fderiv, zero_add]
    exact (hκ_bds (k, σ_s) z_base hzb).2.2
  have hG_eq_S : EqOn (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)
      (fun w => (r_star⁻¹) ^ 4 *
        dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil w)
      dilationBox4 := by
    intro w hw
    have hpw : dilationProj123L w ∈ dilationBox4 := hp123_maps hw
    have hfac := boostDilation_pullback13_ikModifiedCurvature4_eq hOpenU hOpen_S2 hO_sub hS2_O
      hrot_S2 hrot_O ha₀ hr₀ hr_lt hg hSymm hdet_g hZ hL₀_sm hL₀_T hA hA_ΦT hKillT
      hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
      hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M
      k σ_s ψ hr_ne hr_le_3 hpw e a b d
    dsimp only [Function.comp_apply, dilationPullbackWeyl4]
    rw [hfac]
    have h0 : (dilationProj123L w) 0 = 0 := by rw [hp123_val w]; simp [mkVec4]
    have h1 : (dilationProj123L w) 1 = w 1 := by rw [hp123_val w]; simp [mkVec4]
    have h2 : (dilationProj123L w) 2 = w 2 := by rw [hp123_val w]; simp [mkVec4]
    have h3 : (dilationProj123L w) 3 = w 3 := by rw [hp123_val w]; simp [mkVec4]
    have hD_eq : sphereGraphAdapterMat4 a₀ k σ_s (dilationProj123L w) =
        sphereGraphAdapterMat4 a₀ k σ_s w := by
      ext i j; dsimp only [sphereGraphAdapterMat4]; rw [h1, h2, h3]
    have hθ_eq : ψ - Ω_rot * r_star⁻¹ * (dilationProj123L w) 0 = ψ := by rw [h0]; ring
    rw [hD_eq, h1, h2, h3, hθ_eq]
    have hq_S2 : sphereGraphChart k σ_s (w 2) (w 3) ∈ unitSphere2 :=
      sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
    have hq_sh : sphereGraphChart k σ_s (w 2) (w 3) ∈ openSphereShell3 :=
      unitSphere2_subset_openSphereShell3 hq_S2
    have hw1_ne : w 1 ≠ 0 := by linarith [hw.2.1.1]
    have hrw_ne : r_star * w 1 ≠ 0 := mul_ne_zero hr_ne hw1_ne
    have hrw_reg : r_star * w 1 ∈ Ioo (-r_reg) r_reg := by
      have hm := (hΦ_maps hw).1
      rwa [hΦ_val w] at hm
    have hrw_r0 : r_star * w 1 ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hrw_reg.1, hr_lt], by linarith [hrw_reg.2, hr_lt]⟩
    have hinner : ∀ A B C F_i : Fin 4,
        tensorFrame13
          (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1)
            (sphereGraphChart k σ_s (w 2) (w 3)) ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1)
            (sphereGraphChart k σ_s (w 2) (w 3)) ψ)
          (ikModifiedCurvature4 g Z A_aux
            (ΦZ ψ (Ψ₀ (r_star * w 1) (sphereGraphChart k σ_s (w 2) (w 3))))) A B C F_i =
        (r_star⁻¹) ^ 4 * (((w 1)⁻¹) ^ 4 *
          scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i) (Φ_dil w)) := by
      intro A B C F_i
      have hraw := collarWeylRaw4_eq_inv_pow4_mul_scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
        (A, B, C, F_i) hrw_ne hq_sh ψ
      rw [unitSphereProj3_eq_self hq_S2] at hraw
      have htf_raw : tensorFrame13
          (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1)
            (sphereGraphChart k σ_s (w 2) (w 3)) ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ (r_star * w 1)
            (sphereGraphChart k σ_s (w 2) (w 3)) ψ)
          (ikModifiedCurvature4 g Z A_aux
            (ΦZ ψ (Ψ₀ (r_star * w 1) (sphereGraphChart k σ_s (w 2) (w 3))))) A B C F_i =
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i)
            (r_star * w 1) (sphereGraphChart k σ_s (w 2) (w 3)) ψ := by
        unfold collarWeylRaw4
        rw [hΨ₀_eq ψ (r_star * w 1) hrw_r0 _ (hS2_S2 hq_S2)]
      rw [htf_raw, hraw, ← hΦ_val w, mul_inv]
      ring
    simp_rw [hinner]
    unfold tensorFrame13 dilationScaledSum4 dilationScaledTerm4 dilationAdapterWeylCoeff4
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun F_i _ => ?_
    ring
  have htS_sm : ∀ A B C F_i, ContDiffOn ℝ (⊤ : ℕ∞)
      (dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil)
      dilationBox4 :=
    fun A B C F_i =>
      (hDc_sm _).mul (((hsc_sm (A, B, C, F_i)).comp hΦ_sm hΦ_maps).congr fun _ _ => rfl)
  have hq_zb_S2 : sphereGraphChart k σ_s (z_base 2) (z_base 3) ∈ unitSphere2 :=
    sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hr_rm : r_star ∈ Icc (-r_max) r_max :=
    abs_le.mp (le_trans hr_le_3 (by dsimp [r_max]; linarith))
  have hΦ_zb_Km : Φ_dil z_base ∈
      Icc (-r_max) r_max ×ˢ (unitSphere2 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    rw [hΦ_val z_base, hzb.2.1, mul_one]
    exact ⟨hr_rm, hq_zb_S2, hψ⟩
  have hjet_le :
      ikWeylJet2Norm4 g Z A_aux
        (Ψ₀ (Φ_dil z_base).1 (rotZ3 (Φ_dil z_base).2.2 (Φ_dil z_base).2.1)) ≤
      5376 * (C_4 * |r_star| ^ 4) := by
    have hx_eq : Ψ₀ (Φ_dil z_base).1 (rotZ3 (Φ_dil z_base).2.2 (Φ_dil z_base).2.1) =
        Ψ₀ r_star (rotZ3 ψ (sphereGraphChart k σ_s (z_base 2) (z_base 3))) := by
      rw [hΦ_val z_base, hzb.2.1, mul_one]
    rw [hx_eq]
    have hfl := hFlat4 r_star hr_rm (rotZ3 ψ (sphereGraphChart k σ_s (z_base 2) (z_base 3)))
      (rotZ3_mem_unitSphere2 ψ hq_zb_S2)
    exact ikWeylJet2Norm4_le_of_pointwise hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2
  have htS_d2_bd : ∀ A B C F_i : Fin 4,
      ‖fderiv ℝ (fderiv ℝ
        (dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil)) z_base‖ ≤
        C_dil * (C_sc * (5376 * C_4 * |r_star| ^ 4)) := by
    intro A B C F_i
    have hmc := (c2_mul_comp_opNorm_bounds isOpen_dilationBox4 hOpenVm
      (hDc_sm (k, σ_s, (e, a, b, d), (A, B, C, F_i)))
      (hsc_sm (A, B, C, F_i)) hΦ_sm hΦ_maps hzb_box).2.2
    have hDb := hD_bds (k, σ_s, (e, a, b, d), (A, B, C, F_i)) z_base hzb
    have hDb0 :
        |dilationAdapterWeylCoeff4 a₀ (k, σ_s, (e, a, b, d), (A, B, C, F_i)) z_base| ≤ M_D := by
      simpa [Real.norm_eq_abs] using hDb.1
    have hsc_b := hsc_bds (A, B, C, F_i) (Φ_dil z_base) hΦ_zb_Km
    set B_sc : ℝ := C_sc * (5376 * C_4 * |r_star| ^ 4)
    have hBsc_nn : 0 ≤ B_sc := by dsimp [B_sc]; positivity
    have hjet_le' : C_sc * ikWeylJet2Norm4 g Z A_aux
        (Ψ₀ (Φ_dil z_base).1 (rotZ3 (Φ_dil z_base).2.2 (Φ_dil z_base).2.1)) ≤ B_sc :=
      calc C_sc * ikWeylJet2Norm4 g Z A_aux
            (Ψ₀ (Φ_dil z_base).1 (rotZ3 (Φ_dil z_base).2.2 (Φ_dil z_base).2.1))
          ≤ C_sc * (5376 * (C_4 * |r_star| ^ 4)) :=
            mul_le_mul_of_nonneg_left hjet_le (by linarith)
        _ = B_sc := by dsimp only [B_sc]; ring
    have hw0 : |scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i) (Φ_dil z_base)| ≤ B_sc :=
      hsc_b.1.trans hjet_le'
    have hw1 : ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i))
        (Φ_dil z_base)‖ ≤ B_sc :=
      hsc_b.2.1.trans hjet_le'
    have hw2 : ‖fderiv ℝ (fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i)))
        (Φ_dil z_base)‖ ≤ B_sc :=
      hsc_b.2.2.trans hjet_le'
    have hp1 : ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i)) (Φ_dil z_base)‖ *
        ‖fderiv ℝ Φ_dil z_base‖ ≤ B_sc * (1 + M_κ) :=
      mul_le_mul hw1 hΦ_d1_bd (ContinuousLinearMap.opNorm_nonneg _) hBsc_nn
    have hΦ_sq : ‖fderiv ℝ Φ_dil z_base‖ ^ 2 ≤ (1 + M_κ) ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hΦ_d1_bd 2
    have hp2 : ‖fderiv ℝ (fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i)))
          (Φ_dil z_base)‖ * ‖fderiv ℝ Φ_dil z_base‖ ^ 2 +
        ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (A, B, C, F_i)) (Φ_dil z_base)‖ *
          ‖fderiv ℝ (fderiv ℝ Φ_dil) z_base‖ ≤
        B_sc * (1 + M_κ) ^ 2 + B_sc * M_κ :=
      add_le_add (mul_le_mul hw2 hΦ_sq (sq_nonneg _) hBsc_nn)
        (mul_le_mul hw1 hΦ_d2_bd (ContinuousLinearMap.opNorm_nonneg _) hBsc_nn)
    have t1 := mul_le_mul hDb.2.2 hw0 (abs_nonneg _) (by linarith)
    have t2 := mul_le_mul (by linarith [hDb.2.1] :
      2 * ‖fderiv ℝ
        (dilationAdapterWeylCoeff4 a₀ (k, σ_s, (e, a, b, d), (A, B, C, F_i))) z_base‖ ≤ 2 * M_D)
      hp1
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
      (by linarith)
    have t3 := mul_le_mul hDb0 hp2
      (add_nonneg
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (sq_nonneg _))
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)))
      (by linarith)
    calc ‖fderiv ℝ (fderiv ℝ
            (dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil))
            z_base‖
        ≤ M_D * B_sc + 2 * M_D * (B_sc * (1 + M_κ)) +
            M_D * (B_sc * (1 + M_κ) ^ 2 + B_sc * M_κ) := by
          unfold dilationScaledTerm4; linarith [hmc, t1, t2, t3]
      _ = C_dil * B_sc := by dsimp only [C_dil]; ring
  have hs4 := (c2_sum_fin4_opNorm_bounds isOpen_dilationBox4
    (fun A => contDiffOn_sum_fin4 fun B => contDiffOn_sum_fin4 fun C =>
      contDiffOn_sum_fin4 fun F_i => htS_sm A B C F_i) hzb_box).2.2
  have hs3 := fun A => (c2_sum_fin4_opNorm_bounds isOpen_dilationBox4
    (fun B => contDiffOn_sum_fin4 fun C => contDiffOn_sum_fin4 fun F_i => htS_sm A B C F_i)
    hzb_box).2.2
  have hs2 := fun A B => (c2_sum_fin4_opNorm_bounds isOpen_dilationBox4
    (fun C => contDiffOn_sum_fin4 fun F_i => htS_sm A B C F_i) hzb_box).2.2
  have hs1 := fun A B C => (c2_sum_fin4_opNorm_bounds isOpen_dilationBox4
    (fun F_i => htS_sm A B C F_i) hzb_box).2.2
  have hS_d2_bd :
      ‖fderiv ℝ (fderiv ℝ
        (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base‖ ≤
      256 * C_dil * (C_sc * (5376 * C_4 * |r_star| ^ 4)) := by
    unfold dilationScaledSum4
    calc ‖fderiv ℝ (fderiv ℝ (fun w => ∑ A, ∑ B, ∑ C, ∑ F_i,
            dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil w))
            z_base‖
        ≤ ∑ A, ∑ B, ∑ C, ∑ F_i, ‖fderiv ℝ (fderiv ℝ
            (dilationScaledTerm4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d A B C F_i Φ_dil))
            z_base‖ :=
          hs4.trans (Finset.sum_le_sum fun A _ => (hs3 A).trans
            (Finset.sum_le_sum fun B _ => (hs2 A B).trans
              (Finset.sum_le_sum fun C _ => hs1 A B C)))
      _ ≤ ∑ _A : Fin 4, ∑ _B : Fin 4, ∑ _C : Fin 4, ∑ _F_i : Fin 4,
            (C_dil * (C_sc * (5376 * C_4 * |r_star| ^ 4))) :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ =>
            Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun F_i _ => htS_d2_bd A B C F_i
      _ = 256 * C_dil * (C_sc * (5376 * C_4 * |r_star| ^ 4)) := by simp; ring
  have hS_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil) dilationBox4 :=
    contDiffOn_sum_fin4 fun A => contDiffOn_sum_fin4 fun B =>
      contDiffOn_sum_fin4 fun C => contDiffOn_sum_fin4 fun F_i => htS_sm A B C F_i
  have hev_d1 :
      fderiv ℝ (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) =ᶠ[nhds z_base]
      fun w => ((r_star⁻¹) ^ 4) • fderiv ℝ
        (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil) w := by
    have h1 :
        fderiv ℝ (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) =ᶠ[nhds z_base]
        fderiv ℝ (fun w => (r_star⁻¹) ^ 4 *
          dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil w) := by
      rcases Metric.isOpen_iff.mp isOpen_dilationBox4 z_base hzb_box with ⟨ε, hε, hball⟩
      filter_upwards [Metric.ball_mem_nhds z_base hε] with y hy
      have hev_y :
          (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L) =ᶠ[nhds y]
          fun w => (r_star⁻¹) ^ 4 *
            dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil w :=
        Filter.eventuallyEq_of_mem (isOpen_dilationBox4.mem_nhds (hball hy)) hG_eq_S
      exact hev_y.fderiv_eq
    filter_upwards [h1, isOpen_dilationBox4.mem_nhds hzb_box] with y hy1 hy2
    rw [hy1]
    have hdS : DifferentiableAt ℝ
        (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil) y :=
      (hS_sm.contDiffAt (isOpen_dilationBox4.mem_nhds hy2)).differentiableAt (by simp)
    exact (hdS.hasFDerivAt.const_mul ((r_star⁻¹) ^ 4)).fderiv
  have hd2S : DifferentiableAt ℝ
      (fderiv ℝ (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base :=
    (((hS_sm.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).fderiv_right
      (m := 2) (by simp))).differentiableAt (by simp)
  have hG_d2_eq :
      fderiv ℝ (fderiv ℝ
        (dilationPullbackWeyl4 g A_aux Z Ξ e a b d ∘ dilationProj123L)) z_base =
      ((r_star⁻¹) ^ 4) • fderiv ℝ (fderiv ℝ
        (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base := by
    rw [hev_d1.fderiv_eq]
    exact (hd2S.hasFDerivAt.const_smul ((r_star⁻¹) ^ 4)).fderiv
  change |pderiv4 β (pderiv4 α (dilationPullbackWeyl4 g A_aux Z Ξ e a b d)) z_base| ≤ M_DW
  rw [hp_eq]
  refine hp_le_op.trans ?_
  rw [hG_d2_eq]
  have hr_abs_ne : |r_star| ≠ 0 := abs_ne_zero.mpr hr_ne
  calc ‖((r_star⁻¹) ^ 4) • fderiv ℝ (fderiv ℝ
          (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base‖
      ≤ ‖(r_star⁻¹) ^ 4‖ * ‖fderiv ℝ (fderiv ℝ
          (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
    _ = (|r_star|⁻¹) ^ 4 * ‖fderiv ℝ (fderiv ℝ
          (dilationScaledSum4 g A_aux T Z L₀ Ω_rot a₀ Ψ₀ k σ_s e a b d Φ_dil)) z_base‖ := by
        rw [Real.norm_eq_abs, abs_pow, abs_inv]
    _ ≤ (|r_star|⁻¹) ^ 4 * (256 * C_dil * (C_sc * (5376 * C_4 * |r_star| ^ 4))) :=
        mul_le_mul_of_nonneg_left hS_d2_bd (by positivity)
    _ = M_DW := by
        dsimp only [M_DW]; field_simp [hr_abs_ne]

private noncomputable def scaledPhaseFrameNumE4
    (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (p : ℝ × Vec3 × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q' := rotZ3 p.2.2 (unitSphereProj3 p.2.1)
  collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 q' * scaledBoostMat4 p.1 q' * rotZMat4 p.2.2

private noncomputable def scaledPhaseFrameNumEi4
    (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (p : ℝ × Vec3 × ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q' := rotZ3 p.2.2 (unitSphereProj3 p.2.1)
  rotZMat4 (-p.2.2) * scaledBoostInvMat4 p.1 q' *
    (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 q')⁻¹

private noncomputable def scaledPhaseFrameNormSum4
    (T Z L₀ : VecField4) (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (p : ℝ × Vec3 × ℝ) : ℝ :=
  1 + ∑ i : Fin 4, ∑ j : Fin 4,
    (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j| +
      |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j|)

private noncomputable def collarWeylRawDom4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4) (σ_side : ℝ) (idx : WaveIdx4)
    (p : DomVec3Phase) : ℝ :=
  collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
    (σ_side * Real.exp p.1) (unitSphereProj3 p.2.1) p.2.2

private lemma circleFluct_c1_bound_of_raw
    {b_ext : ℝ} (Wraw : DomVec3Phase → ℝ)
    (hWraw_sm : ContDiffOn ℝ (⊤ : ℕ∞) Wraw
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    {t : ℝ} {q₀ : Vec3} {ψ B : ℝ}
    (ht : t < b_ext) (hq₀ : q₀ ∈ openSphereShell3) (hψ : ψ ∈ Icc (0 : ℝ) (2 * Real.pi))
    (hB_nn : 0 ≤ B)
    (hc1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |Wraw (t, q₀, θ)| ≤ B ∧ ‖fderiv ℝ Wraw (t, q₀, θ)‖ ≤ 5 * B) :
    |(Wraw (t, q₀, ψ) -
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (t, q₀, θ))| ≤ 10 * B ∧
    ‖fderiv ℝ (fun p : DomVec3Phase =>
      Wraw p - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (p.1, p.2.1, θ))
      (t, q₀, ψ)‖ ≤ 10 * B := by
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  refine ⟨?_, ?_⟩
  · have hcont_θ : Continuous (fun θ : ℝ => Wraw (t, q₀, θ)) := by
      have hmap : Continuous (fun θ : ℝ => (t, q₀, θ)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact hWraw_sm.continuousOn.comp_continuous hmap fun θ => ⟨ht, hq₀, trivial⟩
    have hint_abs : |∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (t, q₀, θ)| ≤
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), B := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
      exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hcont_θ.norm.intervalIntegrable 0 (2 * Real.pi))
        intervalIntegrable_const
        fun θ hθ => by simpa [Real.norm_eq_abs] using (hc1 θ hθ).1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_abs
    have havg_abs : |(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (t, q₀, θ)| ≤ B := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have hpi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (t, q₀, θ)|
          ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * B) :=
            mul_le_mul_of_nonneg_left hint_abs (by positivity)
        _ = B := by field_simp [hpi_ne]
    have h1 := (hc1 ψ hψ).1
    have htri := abs_sub (Wraw (t, q₀, ψ))
      ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (t, q₀, θ))
    linarith
  · let S_tq : Set (ℝ × Vec3) := Iio b_ext ×ˢ openSphereShell3
    have hOpen_tq : IsOpen S_tq := isOpen_Iio.prod isOpen_openSphereShell3
    let reordL : ((ℝ × Vec3) × ℝ) →L[ℝ] DomVec3Phase :=
      ((ContinuousLinearMap.fst ℝ ℝ Vec3).comp
        (ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec3).comp
        (ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × Vec3) ℝ))
    let F_int : (ℝ × Vec3) × ℝ → ℝ := Wraw ∘ reordL
    have hFint_C1 : ContDiffOn ℝ 1 F_int
        (S_tq ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
      (hWraw_sm.of_le (by simp)).comp reordL.contDiff.contDiffOn
        fun pq_θ hpq => ⟨hpq.1.1, hpq.1.2, trivial⟩
    rcases exists_dual_span_r_vec3 with ⟨e_rv, proj_rv, hSpan_rv⟩
    have hpq0 : (t, q₀) ∈ S_tq := ⟨ht, hq₀⟩
    rcases hasFDerivAt_intervalIntegral_of_span e_rv proj_rv hSpan_rv hOpen_tq
      Real.two_pi_pos.le hFint_C1 hpq0 with ⟨hInt_fd, hInt_apply⟩
    let proj12L : DomVec3Phase →L[ℝ] ℝ × Vec3 :=
      (ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ)))
    have hAvg_fd : HasFDerivAt
        (fun p : DomVec3Phase =>
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int (proj12L p, θ))
        ((1 / (2 * Real.pi)) • ((fderiv ℝ (fun pq => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F_int (pq, θ)) (t, q₀)).comp proj12L)) (t, q₀, ψ) := by
      have hcomp := hInt_fd.comp (t, q₀, ψ) proj12L.hasFDerivAt
      rw [← hInt_fd.fderiv] at hcomp
      exact hcomp.const_mul (1 / (2 * Real.pi))
    have hp0_dom : (t, q₀, ψ) ∈ Dom := ⟨ht, hq₀, trivial⟩
    have hWraw_fd : DifferentiableAt ℝ Wraw (t, q₀, ψ) :=
      ((hWraw_sm.contDiffAt (hOpenDom.mem_nhds hp0_dom)).differentiableAt (by simp))
    have hGi_eq :
        (fun p : DomVec3Phase =>
          Wraw p - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Wraw (p.1, p.2.1, θ)) =
        (Wraw - fun p =>
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int (proj12L p, θ)) := rfl
    rw [hGi_eq, (hWraw_fd.hasFDerivAt.sub hAvg_fd).fderiv]
    refine (norm_sub_le _ _).trans ?_
    have hAvg_norm :
        ‖(1 / (2 * Real.pi)) • ((fderiv ℝ (fun pq => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F_int (pq, θ)) (t, q₀)).comp proj12L)‖ ≤ 5 * B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, Real.norm_eq_abs]
      rw [hInt_apply (proj12L v), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have hpt_θ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          ‖fderiv ℝ F_int ((t, q₀), θ) (proj12L v, 0)‖ ≤ (5 * B) * ‖v‖ := by
        intro θ hθ
        have hpθ_dom : (t, q₀, θ) ∈ Dom := ⟨ht, hq₀, trivial⟩
        have hdW_θ : DifferentiableAt ℝ Wraw (reordL ((t, q₀), θ)) :=
          ((hWraw_sm.contDiffAt (hOpenDom.mem_nhds hpθ_dom)).differentiableAt (by simp))
        have hfc : fderiv ℝ F_int ((t, q₀), θ) (proj12L v, 0) =
            fderiv ℝ Wraw (t, q₀, θ) (v.1, v.2.1, 0) := by
          dsimp only [F_int]
          rw [fderiv_comp ((t, q₀), θ) hdW_θ reordL.differentiableAt,
            ContinuousLinearMap.comp_apply, reordL.fderiv]
          rfl
        rw [hfc]
        have hvn : ‖(v.1, v.2.1, (0 : ℝ))‖ ≤ ‖v‖ := by
          simp only [Prod.norm_def, norm_zero]
          exact max_le (le_max_left _ _)
            (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg v))
        calc ‖fderiv ℝ Wraw (t, q₀, θ) (v.1, v.2.1, 0)‖
            ≤ ‖fderiv ℝ Wraw (t, q₀, θ)‖ * ‖(v.1, v.2.1, (0 : ℝ))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (5 * B) * ‖v‖ :=
              mul_le_mul (hc1 θ hθ).2 hvn (norm_nonneg _) (by positivity)
      have hcont_dθ : ContinuousOn
          (fun θ : ℝ => ‖fderiv ℝ F_int ((t, q₀), θ) (proj12L v, 0)‖)
          (Icc (0 : ℝ) (2 * Real.pi)) := by
        let ev_v : (((ℝ × Vec3) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (proj12L v, 0)
        have hOpenP : IsOpen (S_tq ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)) :=
          hOpen_tq.prod isOpen_Ioo
        have hc1' := ev_v.continuous.comp_continuousOn
          (hFint_C1.continuousOn_fderiv_of_isOpen hOpenP le_rfl)
        exact continuous_norm.comp_continuousOn
          (hc1'.comp (continuousOn_const.prodMk continuousOn_id)
            fun θ hθ => ⟨hpq0, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩)
      have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_int ((t, q₀), θ) (proj12L v, 0)| ≤
          ∫ _θ in (0 : ℝ)..(2 * Real.pi), ((5 * B) * ‖v‖) := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
        exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hcont_dθ.intervalIntegrable_of_Icc Real.two_pi_pos.le)
          intervalIntegrable_const hpt_θ
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      have hpi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      calc (1 / (2 * Real.pi)) *
            |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_int ((t, q₀), θ) (proj12L v, 0)|
          ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * ((5 * B) * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (5 * B) * ‖v‖ := by field_simp [hpi_ne]
    linarith [(hc1 ψ hψ).2, hAvg_norm]

private lemma uncutoffVarWaveModeJet4D_le_of_dir_bounds
    {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W_i : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hb0 : b ≤ 0) {t y φ ψ B₀ : ℝ} {N : ℕ}
    (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (hB0_nn : 0 ≤ B₀)
    (hw0 : |W_i.w t y φ ψ| ≤ B₀ * (Real.exp t) ^ (N + 2))
    (hwt0 : |W_i.wt t y φ ψ| ≤ B₀ * (Real.exp t) ^ (N + 2))
    (hws0 : |W_i.ws t y φ ψ| ≤ B₀ * (Real.exp t) ^ (N + 2))
    (hwy0 : |W_i.wy_norm t y φ ψ| ≤ B₀ * (Real.exp t) ^ (N + 2))
    (hwp0 : |W_i.wp_norm t y φ ψ| ≤ B₀ * (Real.exp t) ^ (N + 2)) :
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    uncutoffVarWaveModeJet4D W_i t y φ ψ ≤
      (B₀ ^ 2 * (1 + (3 * C_dt) ^ 2 + C.Ω_rot ^ 2 + 1 + 1)) * (Real.exp t) ^ (2 * N) := by
  intro C_dt
  have ht0 : t ≤ 0 := le_trans ht hb0
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
  have hexp_neg_ge1 : 1 ≤ Real.exp (-t) := by rw [Real.one_le_exp_iff]; linarith
  have hCσ_abs : |C.σ_side| = 1 := sq_eq_one_iff.mp C.hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hexp_cancel1 : ∀ m : ℕ, Real.exp (-t) * (Real.exp t) ^ (m + 1) = (Real.exp t) ^ m := by
    intro m
    rw [pow_succ]
    calc Real.exp (-t) * ((Real.exp t) ^ m * Real.exp t)
        = (Real.exp (-t) * Real.exp t) * (Real.exp t) ^ m := by ring
      _ = (Real.exp t) ^ m := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hexp_pow_le : ∀ {a b_p : ℕ}, a ≤ b_p → (Real.exp t) ^ b_p ≤ (Real.exp t) ^ a :=
    fun hab => pow_le_pow_of_le_one hexp_pos.le hexp_le1 hab
  let B_w : ℝ := B₀ * (Real.exp t) ^ (N + 2)
  have hBw_leN : B_w ≤ B₀ * (Real.exp t) ^ N :=
    mul_le_mul_of_nonneg_left (hexp_pow_le (by omega)) hB0_nn
  have hBw_exp_leN : Real.exp (-t) * B_w ≤ B₀ * (Real.exp t) ^ N := by
    dsimp only [B_w]
    have h1 : Real.exp (-t) * (B₀ * (Real.exp t) ^ (N + 2)) =
        B₀ * (Real.exp (-t) * (Real.exp t) ^ ((N + 1) + 1)) := by
      rw [show N + 2 = (N + 1) + 1 by omega]; ring
    rw [h1, hexp_cancel1 (N + 1)]
    exact mul_le_mul_of_nonneg_left (hexp_pow_le (by omega)) hB0_nn
  have hw_abs : |W_i.w t y φ ψ| ≤ B₀ * (Real.exp t) ^ N := hw0.trans hBw_leN
  have hdr_abs : |varAxialDrift C t y| ≤ C_dt * Real.exp (-t) := by
    unfold varAxialDrift
    have hk := (C.bds_k t ht y hy_c).1
    have hKv : 1 ≤ C.K_var := C.hKv
    calc |-C.σ_side * C.Ω_rot * Real.exp (-t) - C.k_var t y|
        ≤ |-C.σ_side * C.Ω_rot * Real.exp (-t)| + |C.k_var t y| := abs_sub _ _
      _ = |C.Ω_rot| * Real.exp (-t) + |C.k_var t y| := by
          rw [abs_mul, abs_mul, abs_neg, hCσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t) := by
          refine add_le_add le_rfl ?_
          calc |C.k_var t y| ≤ C.K₀ * 1 := by linarith
            _ ≤ C.K₀ * Real.exp (-t) :=
              mul_le_mul_of_nonneg_left hexp_neg_ge1 (by linarith [C.hK₀])
      _ ≤ C_dt * Real.exp (-t) := by
          have hsub : |C.Ω_rot| + C.K₀ ≤ C_dt := by dsimp only [C_dt]; linarith
          calc |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t)
              = (|C.Ω_rot| + C.K₀) * Real.exp (-t) := by ring
            _ ≤ C_dt * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hsub (Real.exp_pos (-t)).le
  have hcty_abs : |Real.sqrt (1 - y ^ 2) * C.cty t y| ≤ C_dt * Real.exp (-t) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg y]
    have hcty_b := (C.bds_cty t ht y hy_c).1
    have hKv_nn : 0 ≤ C.K_var := by linarith [C.hKv]
    calc Real.sqrt (1 - y ^ 2) * |C.cty t y|
        ≤ 1 * (C.K_var * Real.exp t) :=
          mul_le_mul hs_le1 hcty_b (abs_nonneg _) zero_le_one
      _ = C.K_var * Real.exp t := one_mul _
      _ ≤ C.K_var * 1 := mul_le_mul_of_nonneg_left hexp_le1 hKv_nn
      _ ≤ C.K_var * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hexp_neg_ge1 hKv_nn
      _ ≤ C_dt * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C_dt]; linarith [C.hK₀, abs_nonneg C.Ω_rot])
            (Real.exp_pos (-t)).le
  have hdt_abs : |uncutoffVarWaveDt4D W_i t y φ ψ| ≤
      3 * C_dt * (B₀ * (Real.exp t) ^ N) := by
    unfold uncutoffVarWaveDt4D
    have hCdt_ge1 : 1 ≤ C_dt := by dsimp only [C_dt]; linarith [C.hK₀, C.hKv, abs_nonneg C.Ω_rot]
    have h1 : |W_i.wt t y φ ψ| ≤ C_dt * (B₀ * (Real.exp t) ^ N) := by
      calc |W_i.wt t y φ ψ| ≤ 1 * (B₀ * (Real.exp t) ^ N) := by
            rw [one_mul]; exact hwt0.trans hBw_leN
        _ ≤ C_dt * (B₀ * (Real.exp t) ^ N) :=
            mul_le_mul_of_nonneg_right hCdt_ge1 (by positivity)
    have h2 : |varAxialDrift C t y * W_i.ws t y φ ψ| ≤ C_dt * (B₀ * (Real.exp t) ^ N) := by
      rw [abs_mul]
      calc |varAxialDrift C t y| * |W_i.ws t y φ ψ|
          ≤ (C_dt * Real.exp (-t)) * B_w :=
            mul_le_mul hdr_abs hws0 (abs_nonneg _) (by positivity)
        _ = C_dt * (Real.exp (-t) * B_w) := by ring
        _ ≤ C_dt * (B₀ * (Real.exp t) ^ N) :=
            mul_le_mul_of_nonneg_left hBw_exp_leN (by linarith)
    have h3 : |Real.sqrt (1 - y ^ 2) * C.cty t y * W_i.wy_norm t y φ ψ| ≤
        C_dt * (B₀ * (Real.exp t) ^ N) := by
      rw [abs_mul]
      calc |Real.sqrt (1 - y ^ 2) * C.cty t y| * |W_i.wy_norm t y φ ψ|
          ≤ (C_dt * Real.exp (-t)) * B_w :=
            mul_le_mul hcty_abs hwy0 (abs_nonneg _) (by positivity)
        _ = C_dt * (Real.exp (-t) * B_w) := by ring
        _ ≤ C_dt * (B₀ * (Real.exp t) ^ N) :=
            mul_le_mul_of_nonneg_left hBw_exp_leN (by linarith)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [h1, h2, h3]
  unfold uncutoffVarWaveModeJet4D
  let Q : ℝ := B₀ * (Real.exp t) ^ N
  have hsq_of_abs : ∀ {z M_z : ℝ}, |z| ≤ M_z → z ^ 2 ≤ M_z ^ 2 := fun hz => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have s1 : (W_i.w t y φ ψ) ^ 2 ≤ Q ^ 2 := hsq_of_abs hw_abs
  have s2 : (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 ≤ (3 * C_dt) ^ 2 * Q ^ 2 := by
    calc (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 ≤ (3 * C_dt * Q) ^ 2 := hsq_of_abs hdt_abs
      _ = (3 * C_dt) ^ 2 * Q ^ 2 := by ring
  have s3 : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 ≤ C.Ω_rot ^ 2 * Q ^ 2 := by
    have hexp2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp2]
    have hws_exp : |Real.exp (-t) * W_i.ws t y φ ψ| ≤ Q := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hws0 (Real.exp_pos _).le).trans hBw_exp_leN
    calc C.Ω_rot ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2
        = C.Ω_rot ^ 2 * (Real.exp (-t) * W_i.ws t y φ ψ) ^ 2 := by ring
      _ ≤ C.Ω_rot ^ 2 * Q ^ 2 :=
          mul_le_mul_of_nonneg_left (hsq_of_abs hws_exp) (sq_nonneg _)
  have s4 : (W_i.wy_norm t y φ ψ) ^ 2 ≤ Q ^ 2 := hsq_of_abs (hwy0.trans hBw_leN)
  have s5 : (W_i.wp_norm t y φ ψ) ^ 2 ≤ Q ^ 2 := hsq_of_abs (hwp0.trans hBw_leN)
  have hQ2 : Q ^ 2 = B₀ ^ 2 * (Real.exp t) ^ (2 * N) := by
    dsimp only [Q]; rw [mul_pow, ← pow_mul]; ring
  calc (W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
        (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2
      ≤ Q ^ 2 + (3 * C_dt) ^ 2 * Q ^ 2 + C.Ω_rot ^ 2 * Q ^ 2 + Q ^ 2 + Q ^ 2 := by
        linarith
    _ = (B₀ ^ 2 * (1 + (3 * C_dt) ^ 2 + C.Ω_rot ^ 2 + 1 + 1)) * (Real.exp t) ^ (2 * N) := by
        rw [hQ2]; ring

private lemma uncutoffVarWaveModeJet4D_le_of_c1_bound
    {b b_ext : ℝ} (C : VarCoeffSphereWaveCoeffs b) {q_diff : ℝ → ℝ → ℝ}
    (F : ℝ → Vec3 → ℝ → ℝ)
    (hb0 : b ≤ 0) (hb_ext : b + 1 / 2 < b_ext)
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hC2 : ContDiffOn ℝ 2 (fun p : ℝ × Vec3 × ℝ => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hper : ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ, F t q (ψ + 2 * Real.pi) = F t q ψ)
    (hmean : ∀ t ≤ b, ∀ q ∈ unitSphere2, (∫ ψ in (0 : ℝ)..(2 * Real.pi), F t q ψ) = 0)
    {t y φ ψ B₀ : ℝ} {N : ℕ}
    (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (hB0_nn : 0 ≤ B₀)
    (hF0 : |F t (sphereChart2 y φ) ψ| ≤ B₀ * (Real.exp t) ^ (N + 2))
    (hF1 : ‖fderiv ℝ (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (t, sphereChart2 y φ, ψ)‖ ≤ B₀ * (Real.exp t) ^ (N + 2)) :
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    uncutoffVarWaveModeJet4D
      (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext
        isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont hC2 hper hmean)
      t y φ ψ ≤
      (B₀ ^ 2 * (1 + (3 * C_dt) ^ 2 + C.Ω_rot ^ 2 + 1 + 1)) * (Real.exp t) ^ (2 * N) := by
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hWi_eq := (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C F hb_ext
    isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 hwp_decomp hqdiff_cont
    hC2 hper hmean ht).1 hy_c φ ψ
  have hBw_nn : 0 ≤ B₀ * (Real.exp t) ^ (N + 2) := by positivity
  have hdir_le : ∀ v : DomVec3Phase, ‖v‖ ≤ 1 →
      |fderiv ℝ (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2) (t, sphereChart2 y φ, ψ) v| ≤
        B₀ * (Real.exp t) ^ (N + 2) :=
    fun v hv => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2) (t, sphereChart2 y φ, ψ) v‖
          ≤ ‖fderiv ℝ (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2) (t, sphereChart2 y φ, ψ)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (B₀ * (Real.exp t) ^ (N + 2)) * 1 := mul_le_mul hF1 hv (norm_nonneg _) hBw_nn
        _ = B₀ * (Real.exp t) ^ (N + 2) := mul_one _
  have hn_mer : ‖((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ))‖ ≤ 1 := by
    have hm1 : ‖sphereMeridianVec3 y φ‖ = 1 := by
      have hsq : ‖sphereMeridianVec3 y φ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        unfold sphereMeridianVec3
        rw [clampLat1_eq_of_mem hy_c]
        have hs2 : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
          Real.sq_sqrt (by nlinarith [hy_c.1, hy_c.2])
        have hcs := Real.cos_sq_add_sin_sq φ
        simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two,
          Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg (sphereMeridianVec3 y φ)]
    simp [Prod.norm_def, hm1]
  have hn_azi : ‖((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ))‖ ≤ 1 := by
    have ha1 : ‖sphereAzimuthVec3 φ‖ = 1 := by
      have hsq : ‖sphereAzimuthVec3 φ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        unfold sphereAzimuthVec3
        have hcs := Real.cos_sq_add_sin_sq φ
        simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two,
          Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg (sphereAzimuthVec3 φ)]
    simp [Prod.norm_def, ha1]
  exact uncutoffVarWaveModeJet4D_le_of_dir_bounds
    (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext
      isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      hwp_decomp hqdiff_cont hC2 hper hmean)
    hb0 ht hy hB0_nn
    (by rw [hWi_eq.1]; exact hF0)
    (by rw [hWi_eq.2.1]; exact hdir_le (1, 0, 0) (by simp [Prod.norm_def]))
    (by rw [hWi_eq.2.2.1]; exact hdir_le (0, 0, 1) (by simp [Prod.norm_def]))
    (by rw [hWi_eq.2.2.2.1]; exact hdir_le _ hn_mer)
    (by rw [hWi_eq.2.2.2.2]; exact hdir_le _ hn_azi)

/-- All-order `O(e^{2 N t})` horizon flatness of `uncutoffVarSystemJetDensity4D` for the coupled
`256`-wave / `480`-transport boosted phase-frame system (`0 sorry`). -/
theorem collarWaveTransport_all_order_flatness
    {U H : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {r_aff Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4}
    {O_S2 O_reg : Set Vec3}
    (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg b b_ext : ℝ}
    {C : VarCoeffSphereWaveCoeffs b} {q_diff : ℝ → ℝ → ℝ}
    (hσ : σ_side ^ 2 = 1) (ha₀ : 0 < a₀) (hr_lt : r_reg ≤ r₀)
    (hb0 : b ≤ 0) (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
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
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ H)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hFW_C2 : ∀ i : Fin 256, ContDiffOn ℝ 2
      (fun p : ℝ × Vec3 × ℝ =>
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hFW_per : ∀ i : Fin 256, ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ,
      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q (ψ + 2 * Real.pi) =
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ)
    (hFW_mean : ∀ i : Fin 256, ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ) = 0)
    (hFU_C1 : ∀ j : Fin 480, ContDiffOn ℝ 1
      (fun p : ℝ × Vec3 × ℝ =>
        collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ)))) :
    ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
        ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
          uncutoffVarSystemJetDensity4D
            (fun i => mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
              (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i) hb_ext
              isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
              hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
            (fun l => mkUncutoffTransportProfile4D_of_C1Vec3Phase
              (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side l) hb_ext
              isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 l))
            t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N) := by
  intro N
  let Dom := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hprof := collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O
    hσ hr_lt hb_reg hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  let r_max : ℝ := Real.exp b
  have hrm_nn : 0 ≤ r_max := (Real.exp_pos b).le
  have hrm_lt_reg : r_max < r_reg :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hb_reg
  have hrm_lt_r0 : r_max < r₀ := lt_of_lt_of_le hrm_lt_reg hr_lt
  rcases scaledWeylRaw4_c2_bounds_on_compact hOpenU hO_sub hS2_O hrm_nn hrm_lt_reg hr_lt
      hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with
    ⟨C_sc, hCsc_ge1, hsc_sm, hsc_bds⟩
  rcases ikSystem_all_order_sphere_flatness hOpenU ha₀ hrm_nn hrm_lt_r0 hS2_S2 hH_ra
      hg hSymm hdet_g hZ hL₀_sm hA hra_sm hL₀_cal hA_H hA_ode hjets
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_deriv hΓ_bds (N + 6) with ⟨C_M, hCM_nn, hFlatM⟩
  let V_m : Set (ℝ × Vec3 × ℝ) :=
    Ioo (-r_reg) r_reg ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  let K_m : Set (ℝ × Vec3 × ℝ) :=
    Icc (-r_max) r_max ×ˢ (unitSphere2 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  have hOpenVm : IsOpen V_m := isOpen_Ioo.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hS2_eq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext q; simp [unitSphere2]
  have hKm_comp : IsCompact K_m := by
    dsimp [K_m]; rw [hS2_eq]
    exact isCompact_Icc.prod ((isCompact_sphere (0 : Vec3) 1).prod isCompact_Icc)
  have hKm_ne : K_m.Nonempty :=
    ⟨(0, sphereChart2 0 0, 0), ⟨by linarith, hrm_nn⟩,
      sphereChart2_mem_unitSphere2 (by norm_num) 0, le_rfl, Real.two_pi_pos.le⟩
  have hKm_sub : K_m ⊆ V_m := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      unitSphere2_subset_openSphereShell3 hp.2.1, trivial⟩
  have hqrot_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 × ℝ => rotZ3 p.2.2 (unitSphereProj3 p.2.1)) V_m :=
    (contDiffOn_qrot_on_dom r_reg).mono (fun p hp => ⟨hp.1.2, hp.2.1, trivial⟩)
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => p.1) V_m :=
    contDiff_fst.contDiffOn
  have hrq_reg : MapsTo
      (fun p : ℝ × Vec3 × ℝ => (p.1, rotZ3 p.2.2 (unitSphereProj3 p.2.1)))
      V_m (Ioo (-r_reg) r_reg ×ˢ O_reg) := fun p hp =>
    ⟨hp.1, hS2_O (rotZ3_mem_unitSphere2 p.2.2 (unitSphereProj3_mem_unitSphere2 hp.2.1))⟩
  have hnumE_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j) V_m := by
    intro i j
    have h1 := fun a b => contDiffOn_comp_rq (hM_sm a b) hr_sm hqrot_sm hrq_reg
    have h2 := fun a b => contDiffOn_comp_rq (contDiff_scaledBoostMat4 a b).contDiffOn
      hr_sm hqrot_sm (fun _ _ => Set.mem_univ _)
    have h3 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => rotZMat4 p.2.2 a b) V_m :=
      fun a b => ((contDiff_rotZMat4 a b).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (contDiffOn_smul_mul3_mat4 (contDiffOn_const (c := (1 : ℝ))) h1 h2 h3 i j).congr
      fun p _ => by simp [scaledPhaseFrameNumE4]
  have hnumEi_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j) V_m := by
    intro i j
    have h1 : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 × ℝ => rotZMat4 (-p.2.2) a b) V_m :=
      fun a b => ((contDiff_rotZMat4 a b).comp (contDiff_snd.comp contDiff_snd).neg).contDiffOn
    have h2 := fun a b => contDiffOn_comp_rq (contDiff_scaledBoostInvMat4 a b).contDiffOn
      hr_sm hqrot_sm (fun _ _ => Set.mem_univ _)
    have h3 := fun a b => contDiffOn_comp_rq (hMinv_sm a b) hr_sm hqrot_sm hrq_reg
    exact (contDiffOn_smul_mul3_mat4 (contDiffOn_const (c := (1 : ℝ))) h1 h2 h3 i j).congr
      fun p _ => by simp [scaledPhaseFrameNumEi4]
  -- Simple C⁰ maximum of scaledPhaseFrameNumE4 and scaledPhaseFrameNumEi4 on compact K_m
  have hBnum_cont : ContinuousOn (scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀) K_m := by
    unfold scaledPhaseFrameNormSum4
    exact (continuousOn_const.add
      (continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ =>
          (continuous_abs.comp_continuousOn (hnumE_sm i j).continuousOn).add
            (continuous_abs.comp_continuousOn (hnumEi_sm i j).continuousOn))).mono hKm_sub
  have hMfr_ex : ∃ M_fr : ℝ, 1 ≤ M_fr ∧
      (∀ p ∈ K_m, ∀ i j : Fin 4, |scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j| ≤ M_fr) ∧
      (∀ p ∈ K_m, ∀ i j : Fin 4, |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j| ≤ M_fr) := by
    rcases hKm_comp.exists_isMaxOn hKm_ne hBnum_cont with ⟨p_max, _, hp_max⟩
    refine ⟨scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀ p_max, ?_, ?_, ?_⟩
    · have hnn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p_max i j| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p_max i j|) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      unfold scaledPhaseFrameNormSum4; linarith
    · intro p hp i j
      have h1 :
          |scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j| ≤
          ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|) :=
        Finset.single_le_sum
          (f := fun j' => |scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      have h2 :
          (∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|)) ≤
          ∑ i' : Fin 4, ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i' j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i' j'|) :=
        Finset.single_le_sum
          (f := fun i' => ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i' j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i' j'|))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ i)
      have h3 : scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀ p ≤
          scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀ p_max := hp_max hp
      unfold scaledPhaseFrameNormSum4 at h3 ⊢
      linarith [abs_nonneg (scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j)]
    · intro p hp i j
      have h1 :
          |scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j| ≤
          ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|) :=
        Finset.single_le_sum
          (f := fun j' => |scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      have h2 :
          (∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i j'|)) ≤
          ∑ i' : Fin 4, ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i' j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i' j'|) :=
        Finset.single_le_sum
          (f := fun i' => ∑ j' : Fin 4, (|scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i' j'| +
            |scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ p i' j'|))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ i)
      have h3 : scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀ p ≤
          scaledPhaseFrameNormSum4 T Z L₀ Ω_rot Ψ₀ p_max := hp_max hp
      unfold scaledPhaseFrameNormSum4 at h3 ⊢
      linarith [abs_nonneg (scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ p i j)]
  rcases hMfr_ex with ⟨M_fr, hMfr_ge1, hnumE_le, hnumEi_le⟩
  let C_U1 : ℝ := 256 * M_fr ^ 4 * C_M
  let C_W0 : ℝ := C_sc * (5376 * C_M)
  let C_dt : ℝ := 1 + |C.Ω_rot| + C.K₀ + C.K_var
  let C_W1 : ℝ := (10 * C_W0) ^ 2 * (1 + (3 * C_dt) ^ 2 + C.Ω_rot ^ 2 + 1 + 1)
  let C_tot : ℝ := 480 * C_U1 ^ 2 + 256 * C_W1
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp [C_tot, C_W1, C_dt, C_W0, C_U1]
    have hK0 : 1 ≤ C.K₀ := C.hK₀
    have hKv : 1 ≤ C.K_var := C.hKv
    positivity
  refine ⟨C_tot, hCtot_nn, fun t ht y hy φ hφ ψ hψ => ?_⟩
  have ht0 : t ≤ 0 := le_trans ht hb0
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
  have hexp_neg_ge1 : 1 ≤ Real.exp (-t) := by
    rw [Real.one_le_exp_iff]; linarith
  have hexp_cancel : ∀ k m : ℕ,
      (Real.exp (-t)) ^ k * (Real.exp t) ^ (m + k) = (Real.exp t) ^ m := by
    intro k m
    rw [pow_add, mul_comm ((Real.exp t) ^ m), ← mul_assoc, ← mul_pow,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow, one_mul]
  have hexp_pow_le : ∀ {a b_p : ℕ}, a ≤ b_p → (Real.exp t) ^ b_p ≤ (Real.exp t) ^ a :=
    fun hab => pow_le_pow_of_le_one hexp_pos.le hexp_le1 hab
  let q₀ : Vec3 := sphereChart2 y φ
  have hq₀_S2 : q₀ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hq₀_sh : q₀ ∈ openSphereShell3 := unitSphere2_subset_openSphereShell3 hq₀_S2
  let r : ℝ := σ_side * Real.exp t
  have hr_abs : |r| = Real.exp t := by
    dsimp [r]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos hexp_pos]
  have hr_ne : r ≠ 0 := mul_ne_zero hσ_ne hexp_pos.ne'
  have hr_rm : r ∈ Icc (-r_max) r_max :=
    abs_le.mp (by rw [hr_abs]; exact Real.exp_le_exp.mpr ht)
  -- 1. Transport bound
  have hU_bd : ∀ l : Fin 480,
      ((mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side l) hb_ext
        isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 l)).u
        t y φ ψ) ^ 2 ≤ C_U1 ^ 2 * (Real.exp t) ^ (2 * N) := by
    intro l
    have hu_eq := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar
      (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side l) hb_ext
      isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 l) ht hy_c φ ψ).1
    rw [hu_eq]
    dsimp only [collarTransportProfile4]
    change (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm l)
      r (unitSphereProj3 q₀) ψ) ^ 2 ≤ _
    rw [unitSphereProj3_eq_self hq₀_S2]
    have hp_Km : (r, q₀, ψ) ∈ K_m := ⟨hr_rm, hq₀_S2, hψ⟩
    rcases collarPhaseFrame_eq_inv_mul_scaled (T := T) (Z := Z) (L₀ := L₀)
        (Ω_rot := Ω_rot) (Ψ₀ := Ψ₀) hr_ne hq₀_S2 ψ with ⟨hE_sc, hEi_sc⟩
    let B_fr : ℝ := M_fr * Real.exp (-t)
    have hBfr_ge1 : 1 ≤ B_fr := by dsimp [B_fr]; nlinarith
    have hE_le : ∀ μ a : Fin 4,
        |collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ μ a| ≤ B_fr := fun μ a => by
      rw [hE_sc]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, hr_abs, ← Real.exp_neg]
      have hne_eq : (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q₀) *
          scaledBoostMat4 r (rotZ3 ψ q₀) * rotZMat4 ψ) μ a =
          scaledPhaseFrameNumE4 T Z L₀ Ω_rot Ψ₀ (r, q₀, ψ) μ a := by
        unfold scaledPhaseFrameNumE4; rw [unitSphereProj3_eq_self hq₀_S2]
      rw [hne_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hnumE_le (r, q₀, ψ) hp_Km μ a) (Real.exp_pos _).le
    have hEi_le : ∀ a μ : Fin 4,
        |collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ a μ| ≤ B_fr := fun a μ => by
      rw [hEi_sc]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, hr_abs, ← Real.exp_neg]
      have hnei_eq : (rotZMat4 (-ψ) * scaledBoostInvMat4 r (rotZ3 ψ q₀) *
          (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ r (rotZ3 ψ q₀))⁻¹) a μ =
          scaledPhaseFrameNumEi4 T Z L₀ Ω_rot Ψ₀ (r, q₀, ψ) a μ := by
        unfold scaledPhaseFrameNumEi4; rw [unitSphereProj3_eq_self hq₀_S2]
      rw [hnei_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hnumEi_le (r, q₀, ψ) hp_Km a μ) (Real.exp_pos _).le
    have hfl := hFlatM r hr_rm (rotZ3 ψ q₀) (rotZ3_mem_unitSphere2 ψ hq₀_S2)
    set B_ik : ℝ := C_M * |r| ^ (N + 6)
    have hBik_nn : 0 ≤ B_ik := by dsimp [B_ik]; positivity
    have htf11_le : ∀ {M : Fin 4 → Fin 4 → ℝ}, (∀ s b', |M s b'| ≤ B_ik) →
        ∀ A B : Fin 4,
          |tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ) M A B| ≤
            256 * B_fr ^ 4 * B_ik := by
      intro M hM A B; unfold tensorFrame11
      have h1 : |∑ s : Fin 4, ∑ b' : Fin 4,
          collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ A s * M s b' *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ b' B| ≤
          ∑ _s : Fin 4, ∑ _b' : Fin 4, (B_fr * B_ik * B_fr) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hEi_le A s) (hM s b') (abs_nonneg _) (by linarith))
          (hE_le b' B) (abs_nonneg _) (by positivity)
      have h2 : (∑ _s : Fin 4, ∑ _b' : Fin 4, (B_fr * B_ik * B_fr)) = 16 * (B_fr ^ 2 * B_ik) := by
        simp only [Fin.sum_univ_four]; ring
      have hpow : B_fr ^ 2 ≤ B_fr ^ 4 := pow_le_pow_right₀ hBfr_ge1 (by omega)
      have h2_nn : 0 ≤ B_fr ^ 2 * B_ik := by positivity
      calc _ ≤ 16 * (B_fr ^ 2 * B_ik) := h1.trans (le_of_eq h2)
        _ ≤ 256 * (B_fr ^ 4 * B_ik) := by linarith [mul_le_mul_of_nonneg_right hpow hBik_nn, h2_nn]
        _ = 256 * B_fr ^ 4 * B_ik := by ring
    have htf12_le : ∀ {M : Fin 4 → Fin 4 → Fin 4 → ℝ}, (∀ c s b', |M c s b'| ≤ B_ik) →
        ∀ A C' B : Fin 4,
          |tensorFrame12 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ) M A C' B| ≤
            256 * B_fr ^ 4 * B_ik := by
      intro M hM A C' B; unfold tensorFrame12
      have h1 : |∑ s : Fin 4, ∑ c : Fin 4, ∑ b' : Fin 4,
          collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ A s * M s c b' *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ c C' *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ b' B| ≤
          ∑ _s : Fin 4, ∑ _c : Fin 4, ∑ _b' : Fin 4, (B_fr * B_ik * B_fr * B_fr) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
        rw [abs_mul, abs_mul, abs_mul]
        have p1 := mul_le_mul (hEi_le A s) (hM s c b') (abs_nonneg _) (by linarith)
        have p2 := mul_le_mul p1 (hE_le c C') (abs_nonneg _) (by positivity)
        exact mul_le_mul p2 (hE_le b' B) (abs_nonneg _) (by positivity)
      have h2 : (∑ _s : Fin 4, ∑ _c : Fin 4, ∑ _b' : Fin 4, (B_fr * B_ik * B_fr * B_fr)) =
          64 * (B_fr ^ 3 * B_ik) := by simp only [Fin.sum_univ_four]; ring
      have hpow : B_fr ^ 3 ≤ B_fr ^ 4 := pow_le_pow_right₀ hBfr_ge1 (by omega)
      have h3_nn : 0 ≤ B_fr ^ 3 * B_ik := by positivity
      calc _ ≤ 64 * (B_fr ^ 3 * B_ik) := h1.trans (le_of_eq h2)
        _ ≤ 256 * (B_fr ^ 4 * B_ik) := by linarith [mul_le_mul_of_nonneg_right hpow hBik_nn, h3_nn]
        _ = 256 * B_fr ^ 4 * B_ik := by ring
    have htf13_le : ∀ {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ},
        (∀ s f b' c, |M s f b' c| ≤ B_ik) →
        ∀ A F_i B C' : Fin 4,
          |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ) M A F_i B C'| ≤
            256 * B_fr ^ 4 * B_ik := by
      intro M hM A F_i B C'; unfold tensorFrame13
      have h1 : |∑ s : Fin 4, ∑ f : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4,
          collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ A s * M s f b' c *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ f F_i *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ b' B *
            collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q₀ ψ c C'| ≤
          ∑ _s : Fin 4, ∑ _f : Fin 4, ∑ _b' : Fin 4, ∑ _c : Fin 4,
            (B_fr * B_ik * B_fr * B_fr * B_fr) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have p1 := mul_le_mul (hEi_le A s) (hM s f b' c) (abs_nonneg _) (by linarith)
        have p2 := mul_le_mul p1 (hE_le f F_i) (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hE_le b' B) (abs_nonneg _) (by positivity)
        exact mul_le_mul p3 (hE_le c C') (abs_nonneg _) (by positivity)
      have h2 : (∑ _s : Fin 4, ∑ _f : Fin 4, ∑ _b' : Fin 4, ∑ _c : Fin 4,
          (B_fr * B_ik * B_fr * B_fr * B_fr)) = 256 * B_fr ^ 4 * B_ik := by
        simp only [Fin.sum_univ_four]; ring
      exact h1.trans (le_of_eq h2)
    have hraw_abs :
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm l) r q₀ ψ| ≤
          256 * B_fr ^ 4 * B_ik := by
      rcases h : transportIdxEquiv.symm l with
        (⟨A, B⟩ | ⟨C', A, B⟩ | ⟨A, B⟩ | ⟨C', A, B⟩ | ⟨A, B, C'⟩ | ⟨F_i, A, B, C'⟩) <;>
        dsimp only [collarTransportRaw4]
      · exact htf11_le hfl.1 A B
      · exact htf12_le (fun s c b' => hfl.2.1 c s b') A C' B
      · rw [abs_mul, hr_abs]
        calc Real.exp t * _ ≤ 1 * (256 * B_fr ^ 4 * B_ik) :=
              mul_le_mul hexp_le1 (htf11_le hfl.2.2.1 A B) (abs_nonneg _) zero_le_one
          _ = 256 * B_fr ^ 4 * B_ik := one_mul _
      · rw [abs_mul, hr_abs]
        calc Real.exp t * _ ≤ 1 * (256 * B_fr ^ 4 * B_ik) :=
              mul_le_mul hexp_le1 (htf12_le (fun s c b' => hfl.2.2.2.1 c s b') A C' B)
                (abs_nonneg _) zero_le_one
          _ = 256 * B_fr ^ 4 * B_ik := one_mul _
      · exact htf12_le hfl.2.2.2.2.1 A B C'
      · exact htf13_le (fun s f b' c => hfl.2.2.2.2.2.1 f s b' c) A F_i B C'
    have hU_abs :
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm l) r q₀ ψ| ≤
          C_U1 * (Real.exp t) ^ N := by
      refine hraw_abs.trans ?_
      dsimp [B_fr, B_ik, C_U1]
      rw [hr_abs]
      have h1 : 256 * (M_fr * Real.exp (-t)) ^ 4 * (C_M * (Real.exp t) ^ (N + 6)) =
          (256 * M_fr ^ 4 * C_M) * ((Real.exp (-t)) ^ 4 * (Real.exp t) ^ ((N + 2) + 4)) := by
        rw [show N + 6 = (N + 2) + 4 by omega]; ring
      rw [h1, hexp_cancel 4 (N + 2)]
      exact mul_le_mul_of_nonneg_left (hexp_pow_le (by omega)) (by positivity)
    calc (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm l) r q₀ ψ) ^ 2
        = |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (transportIdxEquiv.symm l) r q₀ ψ| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (C_U1 * (Real.exp t) ^ N) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hU_abs 2
      _ = C_U1 ^ 2 * (Real.exp t) ^ (2 * N) := by rw [mul_pow, ← pow_mul]; ring
  -- 2. Wave mode 1-jet bound
  have hW_bd : ∀ i : Fin 256,
      uncutoffVarWaveModeJet4D
        (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
          (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i) hb_ext
          isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
          hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
        t y φ ψ ≤ C_W1 * (Real.exp t) ^ (2 * N) := by
    intro i
    let idx := waveIdxEquiv.symm i
    let A_exp : DomVec3Phase → ℝ := fun p => Real.exp (-4 * p.1)
    let Ψ_exp : DomVec3Phase → ℝ × Vec3 × ℝ := fun p => (σ_side * Real.exp p.1, p.2.1, p.2.2)
    have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
    have hAexp_sm : ContDiffOn ℝ (⊤ : ℕ∞) A_exp Dom :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn
    have hΨexp_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_exp Dom :=
      ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
    have hΨexp_maps : MapsTo Ψ_exp Dom V_m := fun p hp => by
      refine ⟨abs_lt.mp ?_, hp.2.1, trivial⟩
      rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos p.1)]
      exact lt_of_lt_of_le (Real.exp_lt_exp.mpr hp.1) hb_reg
    have hWraw_eq : EqOn (collarWeylRawDom4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side idx)
        (fun p => A_exp p * scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp p)) Dom := by
      intro p hp
      have hrp_ne : σ_side * Real.exp p.1 ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos p.1).ne'
      dsimp only [collarWeylRawDom4, A_exp, Ψ_exp]
      rw [collarWeylRaw4_eq_inv_pow4_mul_scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx hrp_ne hp.2.1 p.2.2]
      have hpow4 : ((σ_side * Real.exp p.1)⁻¹) ^ 4 = Real.exp (-4 * p.1) := by
        rw [mul_inv, mul_pow, inv_pow]
        have hs4 : σ_side ^ 4 = 1 := by linear_combination (σ_side ^ 2 + 1) * hσ
        rw [hs4, inv_one, one_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hpow4]
    have hWraw_c1 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |collarWeylRawDom4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side idx (t, q₀, θ)| ≤
          (C_W0 * (Real.exp t) ^ (N + 2)) ∧
        ‖fderiv ℝ (collarWeylRawDom4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side idx) (t, q₀, θ)‖ ≤
          5 * (C_W0 * (Real.exp t) ^ (N + 2)) := by
      intro θ hθ
      have hp_dom : (t, q₀, θ) ∈ Dom := ⟨lt_of_le_of_lt ht (by linarith), hq₀_sh, trivial⟩
      have hev_p : (collarWeylRawDom4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side idx) =ᶠ[nhds (t, q₀, θ)]
          fun p => A_exp p * scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp p) :=
        Filter.eventuallyEq_of_mem (hOpenDom.mem_nhds hp_dom) hWraw_eq
      have hmc := c2_mul_comp_opNorm_bounds hOpenDom hOpenVm hAexp_sm (hsc_sm idx)
        hΨexp_sm hΨexp_maps hp_dom
      have hΨ_Km : Ψ_exp (t, q₀, θ) ∈ K_m := ⟨hr_rm, hq₀_S2, hθ⟩
      have hsc_b := hsc_bds idx (Ψ_exp (t, q₀, θ)) hΨ_Km
      have hjet_θ :
          ikWeylJet2Norm4 g Z A_aux (Ψ₀ r (rotZ3 θ q₀)) ≤
            5376 * (C_M * (Real.exp t) ^ (N + 6)) := by
        have hfl := hFlatM r hr_rm (rotZ3 θ q₀) (rotZ3_mem_unitSphere2 θ hq₀_S2)
        have h1 := ikWeylJet2Norm4_le_of_pointwise hfl.2.2.2.2.2.2.1
          hfl.2.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2
        rwa [hr_abs] at h1
      have hsc0 : |scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp (t, q₀, θ))| ≤
          C_W0 * (Real.exp t) ^ (N + 6) :=
        calc |scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp (t, q₀, θ))|
            ≤ C_sc * ikWeylJet2Norm4 g Z A_aux (Ψ₀ r (rotZ3 θ q₀)) := hsc_b.1
          _ ≤ C_sc * (5376 * (C_M * (Real.exp t) ^ (N + 6))) :=
              mul_le_mul_of_nonneg_left hjet_θ (by linarith)
          _ = C_W0 * (Real.exp t) ^ (N + 6) := by dsimp only [C_W0]; ring
      have hsc1 : ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) (Ψ_exp (t, q₀, θ))‖ ≤
          C_W0 * (Real.exp t) ^ (N + 6) :=
        calc ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) (Ψ_exp (t, q₀, θ))‖
            ≤ C_sc * ikWeylJet2Norm4 g Z A_aux (Ψ₀ r (rotZ3 θ q₀)) := hsc_b.2.1
          _ ≤ C_sc * (5376 * (C_M * (Real.exp t) ^ (N + 6))) :=
              mul_le_mul_of_nonneg_left hjet_θ (by linarith)
          _ = C_W0 * (Real.exp t) ^ (N + 6) := by dsimp only [C_W0]; ring
      have hA_val : |A_exp (t, q₀, θ)| = Real.exp (-4 * t) :=
        abs_of_pos (Real.exp_pos _)
      have hA_d1 : ‖fderiv ℝ A_exp (t, q₀, θ)‖ ≤ 4 * Real.exp (-4 * t) := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
          have h0 := ((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp
          have heq : Real.exp (-4 * t) * (-4 * 1) = -4 * Real.exp (-4 * t) := by ring
          rwa [heq] at h0
        have hd0 := h1.comp_hasFDerivAt (t, q₀, θ)
          (ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)).hasFDerivAt
        have hd : HasFDerivAt A_exp
            ((-4 * Real.exp (-4 * t)) • ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)) (t, q₀, θ) := hd0
        rw [hd.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        change ‖(-4 * Real.exp (-4 * t)) * v.1‖ ≤ 4 * Real.exp (-4 * t) * ‖v‖
        rw [Real.norm_eq_abs, abs_mul,
          show |-4 * Real.exp (-4 * t)| = 4 * Real.exp (-4 * t) by
            rw [show -4 * Real.exp (-4 * t) = -(4 * Real.exp (-4 * t)) by ring,
              abs_neg, abs_of_pos (by positivity)]]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      have hΨ_d1 : ‖fderiv ℝ Ψ_exp (t, q₀, θ)‖ ≤ 1 := by
        have h1 : HasDerivAt (fun s : ℝ => σ_side * Real.exp s) (σ_side * Real.exp t) t :=
          (Real.hasDerivAt_exp t).const_mul σ_side
        have hd10 := h1.comp_hasFDerivAt (t, q₀, θ)
          (ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)).hasFDerivAt
        have hd1 : HasFDerivAt (fun p : DomVec3Phase => σ_side * Real.exp p.1)
            ((σ_side * Real.exp t) • ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)) (t, q₀, θ) := hd10
        have hdΨ : HasFDerivAt Ψ_exp
            (((σ_side * Real.exp t) • ContinuousLinearMap.fst ℝ ℝ (Vec3 × ℝ)).prod
              (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ))) (t, q₀, θ) :=
          hd1.prodMk (ContinuousLinearMap.snd ℝ ℝ (Vec3 × ℝ)).hasFDerivAt
        rw [hdΨ.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        change max ‖(σ_side * Real.exp t) * v.1‖ ‖v.2‖ ≤ ‖v‖
        refine max_le ?_ (le_max_right _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hexp_pos]
        calc Real.exp t * |v.1| ≤ 1 * |v.1| :=
              mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)
          _ ≤ ‖v‖ := by rw [one_mul]; exact le_max_left _ _
      have hexp4_mul : Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6)) =
          C_W0 * (Real.exp t) ^ (N + 2) := by
        have h1 : Real.exp (-4 * t) = (Real.exp (-t)) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h1, show N + 6 = (N + 2) + 4 by omega]
        calc (Real.exp (-t)) ^ 4 * (C_W0 * (Real.exp t) ^ ((N + 2) + 4))
            = C_W0 * ((Real.exp (-t)) ^ 4 * (Real.exp t) ^ ((N + 2) + 4)) := by ring
          _ = C_W0 * (Real.exp t) ^ (N + 2) := by rw [hexp_cancel 4 (N + 2)]
      refine ⟨?_, ?_⟩
      · rw [hWraw_eq hp_dom]
        calc |A_exp (t, q₀, θ) * scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp (t, q₀, θ))|
            ≤ Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6)) := by
              rw [← hA_val]
              exact hmc.1.trans (mul_le_mul_of_nonneg_left hsc0 (abs_nonneg _))
          _ = C_W0 * (Real.exp t) ^ (N + 2) := hexp4_mul
      · rw [hev_p.fderiv_eq]
        have hp1 := mul_le_mul hA_d1 hsc0 (abs_nonneg _) (by positivity)
        have hp2 := mul_le_mul hsc1 hΨ_d1 (ContinuousLinearMap.opNorm_nonneg _)
          (by dsimp [C_W0]; positivity)
        have hp3 : |A_exp (t, q₀, θ)| *
            ‖fderiv ℝ (scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx) (Ψ_exp (t, q₀, θ))‖ *
            ‖fderiv ℝ Ψ_exp (t, q₀, θ)‖ ≤
            Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6)) := by
          rw [hA_val, mul_assoc]
          have hm := mul_le_mul_of_nonneg_left hp2 (Real.exp_pos (-4 * t)).le
          linarith
        calc ‖fderiv ℝ (fun p => A_exp p * scaledWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx (Ψ_exp p))
              (t, q₀, θ)‖
            ≤ 4 * Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6)) +
                Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6)) := by
              linarith [hmc.2.1, hp1, hp3]
          _ = 5 * (Real.exp (-4 * t) * (C_W0 * (Real.exp t) ^ (N + 6))) := by ring
          _ = 5 * (C_W0 * (Real.exp t) ^ (N + 2)) := by rw [hexp4_mul]
    have hfluct := circleFluct_c1_bound_of_raw
      (collarWeylRawDom4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side idx)
      (hprof.1 idx) (lt_of_le_of_lt ht (by linarith)) hq₀_sh hψ
      (by dsimp [C_W0]; positivity) hWraw_c1
    have hfl0 : |collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q₀ ψ| ≤
        (10 * C_W0) * (Real.exp t) ^ (N + 2) := by
      have h0 : |collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q₀ ψ| ≤
          10 * (C_W0 * (Real.exp t) ^ (N + 2)) := hfluct.1
      linarith
    have hfl1 : ‖fderiv ℝ
        (fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
        (t, q₀, ψ)‖ ≤ (10 * C_W0) * (Real.exp t) ^ (N + 2) := by
      have h1 : ‖fderiv ℝ
          (fun p : DomVec3Phase =>
            collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
          (t, q₀, ψ)‖ ≤ 10 * (C_W0 * (Real.exp t) ^ (N + 2)) := hfluct.2
      linarith
    exact uncutoffVarWaveModeJet4D_le_of_c1_bound C
      (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i)
      hb0 hb_ext hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i)
      ht hy (by dsimp [C_W0]; positivity) hfl0 hfl1
  unfold uncutoffVarSystemJetDensity4D
  have hsumU : (∑ l : Fin 480, ((mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side l) hb_ext
        isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 l)).u
        t y φ ψ) ^ 2) ≤ 480 * (C_U1 ^ 2 * (Real.exp t) ^ (2 * N)) :=
    (Finset.sum_le_sum fun l _ => hU_bd l).trans
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; exact le_rfl)
  have hsumW : (∑ i : Fin 256, uncutoffVarWaveModeJet4D
        (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
          (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i) hb_ext
          isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
          hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
        t y φ ψ) ≤ 256 * (C_W1 * (Real.exp t) ^ (2 * N)) :=
    (Finset.sum_le_sum fun i _ => hW_bd i).trans
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; exact le_rfl)
  dsimp only [C_tot]; linarith

/-! ### Part 4C-1: Boosted-Dilation Radial Derivative Operator Bounds for `(1, 1)`, `(1, 2)`, and `(1, 3)` Phase-Frame Tensors -/

lemma tensorFrame11_mul_eq
    (P Q R S : Matrix (Fin 4) (Fin 4) ℝ)
    (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 (P * Q) (R * S) M A B =
      tensorFrame11 Q R (fun a b => tensorFrame11 P S M a b) A B := by
  unfold tensorFrame11
  simp only [Matrix.mul_apply]
  have h1 :
      (∑ σ, ∑ ν, (∑ a, R A a * S a σ) * M σ ν * (∑ b, P ν b * Q b B)) =
      ∑ σ, ∑ ν, ∑ a, ∑ b, R A a * (S a σ * M σ ν * P ν b) * Q b B := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [show (∑ a, R A a * S a σ) * M σ ν * (∑ b, P ν b * Q b B) =
        (∑ a, R A a * S a σ) * (M σ ν * (∑ b, P ν b * Q b B)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (R A a * S a σ) * (M σ ν * (∑ b, P ν b * Q b B)) =
        (∑ b, P ν b * Q b B) * (R A a * S a σ * M σ ν) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  have hswap2 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ν, ∑ a, ∑ b, f σ ν a b) = ∑ a, ∑ b, ∑ σ, ∑ ν, f σ ν a b := by
    intro f
    trans (∑ σ, ∑ a, ∑ b, ∑ ν, f σ ν a b)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma tensorFrame12_mul_eq
    (P Q R S : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 (P * Q) (R * S) T A B C =
      tensorFrame12 Q R (fun a b c => tensorFrame12 P S T a b c) A B C := by
  unfold tensorFrame12
  simp only [Matrix.mul_apply]
  have h1 :
      (∑ σ, ∑ ρ, ∑ ν,
        (∑ a, R A a * S a σ) * T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) =
      ∑ σ, ∑ ρ, ∑ ν, ∑ a, ∑ b, ∑ c,
        R A a * (S a σ * T σ ρ ν * P ρ b * P ν c) * Q b B * Q c C := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    rw [show (∑ a, R A a * S a σ) * T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C) =
        (∑ a, R A a * S a σ) * (T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (R A a * S a σ) * (T σ ρ ν * (∑ b, P ρ b * Q b B) * (∑ c, P ν c * Q c C)) =
        (∑ b, P ρ b * Q b B) * (R A a * S a σ * T σ ρ ν * (∑ c, P ν c * Q c C)) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (P ρ b * Q b B) * (R A a * S a σ * T σ ρ ν * (∑ c, P ν c * Q c C)) =
        (∑ c, P ν c * Q c C) * (R A a * S a σ * T σ ρ ν * P ρ b * Q b B) by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [h1]
  have hswap3 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ σ, ∑ ρ, ∑ ν, ∑ a, ∑ b, ∑ c, f σ ρ ν a b c) =
      ∑ a, ∑ b, ∑ c, ∑ σ, ∑ ρ, ∑ ν, f σ ρ ν a b c := by
    intro f
    trans (∑ σ, ∑ ρ, ∑ a, ∑ b, ∑ c, ∑ ν, f σ ρ ν a b c)
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    trans (∑ σ, ∑ a, ∑ b, ∑ c, ∑ ρ, ∑ ν, f σ ρ ν a b c)
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hswap3]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

lemma tensorFrame11_one_eq (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    tensorFrame11 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 M A B = M A B := by
  simp [tensorFrame11, Matrix.one_apply]

lemma tensorFrame12_one_eq (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    tensorFrame12 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 T A B C = T A B C := by
  simp [tensorFrame12, Matrix.one_apply]

lemma tensorFrame13_one_eq (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    tensorFrame13 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 R A B C D = R A B C D := by
  simp [tensorFrame13, Matrix.one_apply]

private lemma abs_tensorFrame11_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (M : Fin 4 → Fin 4 → ℝ) (A B : Fin 4) :
    |tensorFrame11 E Ei M A B| ≤ K ^ 2 * ∑ σ : Fin 4, ∑ ν : Fin 4, |M σ ν| := by
  unfold tensorFrame11
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul]
  calc |Ei A σ| * |M σ ν| * |E ν B|
      = (|Ei A σ| * |E ν B|) * |M σ ν| := by ring
    _ ≤ (K * K) * |M σ ν| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hEi A σ) (hE ν B) (abs_nonneg _) hK)
          (abs_nonneg _)
    _ = K ^ 2 * |M σ ν| := by ring

private lemma abs_tensorFrame12_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) :
    |tensorFrame12 E Ei T A B C| ≤
      K ^ 3 * ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ ν : Fin 4, |T σ ρ ν| := by
  unfold tensorFrame12
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have p1 := mul_le_mul (hEi A σ) (hE ρ B) (abs_nonneg _) hK
  have p2 := mul_le_mul p1 (hE ν C) (abs_nonneg _) (by positivity)
  calc |Ei A σ| * |T σ ρ ν| * |E ρ B| * |E ν C|
      = (|Ei A σ| * |E ρ B| * |E ν C|) * |T σ ρ ν| := by ring
    _ ≤ (K * K * K) * |T σ ρ ν| := mul_le_mul_of_nonneg_right p2 (abs_nonneg _)
    _ = K ^ 3 * |T σ ρ ν| := by ring

private lemma abs_tensorFrame13_le_sum
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ a b, |E a b| ≤ K) (hEi : ∀ a b, |Ei a b| ≤ K)
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C D : Fin 4) :
    |tensorFrame13 E Ei R A B C D| ≤
      K ^ 4 * ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, |R σ ρ μ ν| := by
  unfold tensorFrame13
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have p1 := mul_le_mul (hEi A σ) (hE ρ B) (abs_nonneg _) hK
  have p2 := mul_le_mul p1 (hE μ C) (abs_nonneg _) (by positivity)
  have p3 := mul_le_mul p2 (hE ν D) (abs_nonneg _) (by positivity)
  calc |Ei A σ| * |R σ ρ μ ν| * |E ρ B| * |E μ C| * |E ν D|
      = (|Ei A σ| * |E ρ B| * |E μ C| * |E ν D|) * |R σ ρ μ ν| := by ring
    _ ≤ (K * K * K * K) * |R σ ρ μ ν| := mul_le_mul_of_nonneg_right p3 (abs_nonneg _)
    _ = K ^ 4 * |R σ ρ μ ν| := by ring

private lemma exp_mem_half_three_halves_of_abs_lt_quarter
    {s : ℝ} (hs : s ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    Real.exp s ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have h1 : (3 / 4 : ℝ) < Real.exp s := by
    have ha := Real.add_one_le_exp s
    linarith [hs.1]
  have h2 : Real.exp s < 3 / 2 := by
    have hb := Real.add_one_le_exp (-s)
    have hpos : (3 / 4 : ℝ) < Real.exp (-s) := by linarith [hs.2]
    have hmul : Real.exp s * (3 / 4) < Real.exp s * Real.exp (-s) :=
      mul_lt_mul_of_pos_left hpos (Real.exp_pos s)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  exact ⟨by linarith, h2⟩

private lemma fderiv_et_eq_pderiv4_one_of_exp_curve
    {b_ext : ℝ} {G : DomVec3Phase → ℝ} {H : Vec4 → ℝ}
    (hG : ContDiffOn ℝ 1 G (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hH : ContDiffOn ℝ 1 H dilationBox4)
    {t : ℝ} (ht : t < b_ext) {q : Vec3} (hq : q ∈ openSphereShell3) (ψ : ℝ)
    {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 < 7 / 8)
    (heq : ∀ s ∈ Ioo (-1 / 4 : ℝ) (1 / 4), t + s < b_ext →
      G (t + s, q, ψ) = H (mkVec4 0 (Real.exp s) ξ₁ ξ₂)) :
    fderiv ℝ G (t, q, ψ) ((1 : ℝ), (0 : Vec3), (0 : ℝ)) =
      pderiv4 1 H (mkVec4 0 1 ξ₁ ξ₂) := by
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hp0 : (t, q, ψ) ∈ Dom := ⟨ht, hq, trivial⟩
  have hGd : DifferentiableAt ℝ G (t, q, ψ) :=
    (hG.contDiffAt (hOpenDom.mem_nhds hp0)).differentiableAt one_ne_zero
  have hzb : mkVec4 0 1 ξ₁ ξ₂ ∈ dilationBox4 :=
    ⟨by simp [mkVec4], by norm_num [mkVec4], by simpa [mkVec4] using hξ⟩
  have hHd : DifferentiableAt ℝ H (mkVec4 0 1 ξ₁ ξ₂) :=
    (hH.contDiffAt (isOpen_dilationBox4.mem_nhds hzb)).differentiableAt one_ne_zero
  have hγ1 : HasDerivAt (fun s : ℝ => (t + s, q, ψ)) ((1 : ℝ), (0 : Vec3), (0 : ℝ)) 0 := by
    have hts : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      have h0 := (hasDerivAt_const (0 : ℝ) t).fun_add (hasDerivAt_id' (0 : ℝ))
      rwa [zero_add] at h0
    exact hasDerivAt_geom_pair hts
      (hasDerivAt_geom_pair (hasDerivAt_const (0 : ℝ) q) (hasDerivAt_const (0 : ℝ) ψ))
  have hd1 : HasDerivAt (fun s : ℝ => G (t + s, q, ψ))
      (fderiv ℝ G (t, q, ψ) ((1 : ℝ), (0 : Vec3), (0 : ℝ))) 0 := by
    have ht0 : (t + (0 : ℝ), q, ψ) = (t, q, ψ) := by simp
    have hGd' : HasFDerivAt G (fderiv ℝ G (t, q, ψ)) (t + (0 : ℝ), q, ψ) := by
      rw [ht0]; exact hGd.hasFDerivAt
    exact hGd'.comp_hasDerivAt 0 hγ1
  have hγ2 : HasDerivAt (fun s : ℝ => mkVec4 0 (Real.exp s) ξ₁ ξ₂) (basisVec4 1) 0 := by
    have hrew : (fun s : ℝ => mkVec4 0 (Real.exp s) ξ₁ ξ₂) =
        fun s : ℝ => (Real.exp s) • basisVec4 1 + (ξ₁ • basisVec4 2 + ξ₂ • basisVec4 3) := by
      ext s i; fin_cases i <;> simp [mkVec4, basisVec4, EuclideanSpace.single]
    rw [hrew]
    have hexp0 : HasDerivAt (fun s : ℝ => (Real.exp s) • basisVec4 1) (basisVec4 1) 0 := by
      have h0 := (Real.hasDerivAt_exp 0).smul_const (basisVec4 1)
      rwa [Real.exp_zero, one_smul] at h0
    have hsum := hexp0.fun_add
      (hasDerivAt_const (0 : ℝ) (ξ₁ • basisVec4 2 + ξ₂ • basisVec4 3))
    rwa [add_zero] at hsum
  have hd2 : HasDerivAt (fun s : ℝ => H (mkVec4 0 (Real.exp s) ξ₁ ξ₂))
      (pderiv4 1 H (mkVec4 0 1 ξ₁ ξ₂)) 0 := by
    have h0 : mkVec4 0 (Real.exp 0) ξ₁ ξ₂ = mkVec4 0 1 ξ₁ ξ₂ := by simp [Real.exp_zero]
    have hHd' : HasFDerivAt H (fderiv ℝ H (mkVec4 0 1 ξ₁ ξ₂)) (mkVec4 0 (Real.exp 0) ξ₁ ξ₂) := by
      rw [h0]; exact hHd.hasFDerivAt
    exact hHd'.comp_hasDerivAt 0 hγ2
  have hev : (fun s : ℝ => G (t + s, q, ψ)) =ᶠ[nhds 0]
      fun s : ℝ => H (mkVec4 0 (Real.exp s) ξ₁ ξ₂) := by
    have hI1 : Ioo (-1 / 4 : ℝ) (1 / 4) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hI2 : Iio (b_ext - t) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (by linarith)
    filter_upwards [hI1, hI2] with s hs1 hs2
    exact heq s hs1 (by linarith [mem_Iio.mp hs2])
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Exact boosted-dilation Jacobian and frame identity on the `w₀ = 0` hyperplane of
`dilationBox4` (`0 sorry`, needing no `ΦT`-invariance of the target tensor). -/
lemma boostDilation_z0_zero_frame_eq
    {U : Set Vec4} (hOpenU : IsOpen U)
    {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {Γ_DL : Vec4 → ℝ}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {Ω_rot a₀ r₀ r_reg : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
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
    {w : Vec4} (hw : w ∈ dilationBox4) (hw0 : w 0 = 0) :
    let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    let D := sphereGraphAdapterMat4 a₀ k σ_s w
    let r := r_star * w 1
    let q := sphereGraphChart k σ_s (w 2) (w 3)
    Ξ w = Ψ₀ r (rotZ3 ψ q) ∧
    jacobianMat4 Ξ w = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D ∧
    (jacobianMat4 Ξ w)⁻¹ = D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
  intro Ξ D r q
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
  have hp1_U : ΦZ ψ (Ψ₀ r q) ∈ U := hΦZ_U ψ (hΨ₀_U r hr_r0_mem q (hS2_S2 hq_S2))
  have hs0 : r_star⁻¹ * w 0 = 0 := by rw [hw0, mul_zero]
  have hθ0 : ψ - Ω_rot * r_star⁻¹ * w 0 = ψ := by rw [hw0]; ring
  have hΞ_eq : Ξ w = Ψ₀ r (rotZ3 ψ q) := by
    dsimp only [Ξ, collarBoostDilation4]
    rw [hs0, hθ0, hΦT_zero _ hp1_U, hΨ₀_eq ψ r hr_r0_mem q (hS2_S2 hq_S2)]
  have hJT0 : jacobianMat4 (ΦT 0) (ΦZ ψ (Ψ₀ r q)) = 1 :=
    (hasDerivAt_flow_jacobian_and_inv_zero hOpenU hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hp1_U).1
  have hE_eq : jacobianMat4 (ΦZ ψ) (Ψ₀ r q) * boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [boostFrameMat4_rotZ3_equivariant (Ω_rot := Ω_rot) hOpenU hOpen_S2 ha₀ hr₀
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 ψ hr_r0_mem (hS2_S2 hq_S2)]
    rfl
  have hJ_eq : jacobianMat4 Ξ w = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D := by
    have hj : jacobianMat4 Ξ w =
        jacobianMat4 (ΦT (r_star⁻¹ * w 0)) (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0) (Ψ₀ r q)) *
          (jacobianMat4 (ΦZ (ψ - Ω_rot * r_star⁻¹ * w 0)) (Ψ₀ r q) *
            boostFrameMat4 T Z L₀ Ω_rot Ψ₀ r q) * D := by
      simpa only [Matrix.mul_assoc] using hJac
    rw [hj, hs0, hθ0, hJT0, Matrix.one_mul, hE_eq]
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hmulE := collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
    (Ψ₀ := Ψ₀) ψ hr_ne' hq_nsq (hdet_M r hr_reg_mem _ (hrot_O ψ (hS2_O hq_S2)))
  have hD_det : D.det ≠ 0 := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw
  have hJ_inv : (jacobianMat4 Ξ w)⁻¹ = D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [hJ_eq]
    refine Matrix.inv_eq_right_inv ?_
    have hD_mul : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD_det)
    calc collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * D *
          (D⁻¹ * collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ * (D * D⁻¹) *
            collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_mul, Matrix.mul_one, hmulE.1]
  exact ⟨hΞ_eq, hJ_eq, hJ_inv⟩

private lemma jacobian_col1_eq_gamma_r_L0
    {Ξ : Vec4 → Vec4} {L₀ : VecField4} {z : Vec4} {r_star Γ₀ : ℝ}
    (hΓ₀ : Γ₀ ≠ 0) (hJ_det : (jacobianMat4 Ξ z).det ≠ 0)
    (hLpb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z = mkVec4 0 (Γ₀⁻¹) 0 0) :
    ∀ α : Fin 4, jacobianMat4 Ξ z α 1 = Γ₀ * (r_star * L₀ (Ξ z) α) := by
  intro α
  have hpe : ∀ e : Fin 4,
      (∑ σ : Fin 4, (jacobianMat4 Ξ z)⁻¹ e σ * (r_star * L₀ (Ξ z) σ)) =
        mkVec4 0 (Γ₀⁻¹) 0 0 e := by
    intro e
    have hc := congr_arg (fun v : Vec4 => v e) hLpb
    simpa [pullbackVec4, PiLp.smul_apply, smul_eq_mul] using hc
  have hJ_mul : jacobianMat4 Ξ z * (jacobianMat4 Ξ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ_det)
  have hsum : (∑ e : Fin 4, jacobianMat4 Ξ z α e *
      (∑ σ : Fin 4, (jacobianMat4 Ξ z)⁻¹ e σ * (r_star * L₀ (Ξ z) σ))) =
      r_star * L₀ (Ξ z) α := by
    trans (∑ σ : Fin 4, (∑ e : Fin 4, jacobianMat4 Ξ z α e * (jacobianMat4 Ξ z)⁻¹ e σ) *
      (r_star * L₀ (Ξ z) σ))
    · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    · have hrow : ∀ σ : Fin 4,
          (∑ e : Fin 4, jacobianMat4 Ξ z α e * (jacobianMat4 Ξ z)⁻¹ e σ) =
            (1 : Matrix (Fin 4) (Fin 4) ℝ) α σ :=
        fun σ => by rw [← Matrix.mul_apply, hJ_mul]
      simp_rw [hrow, Matrix.one_apply]; simp
  have hrhs : (∑ e : Fin 4, jacobianMat4 Ξ z α e * mkVec4 0 (Γ₀⁻¹) 0 0 e) =
      jacobianMat4 Ξ z α 1 * Γ₀⁻¹ := by
    simp [Fin.sum_univ_four, mkVec4]
  simp_rw [hpe] at hsum
  rw [hrhs] at hsum
  calc jacobianMat4 Ξ z α 1 = Γ₀ * (jacobianMat4 Ξ z α 1 * Γ₀⁻¹) := by field_simp [hΓ₀]
    _ = Γ₀ * (r_star * L₀ (Ξ z) α) := by rw [hsum]

private noncomputable def pullbackTensor11
    (Ξ : Vec4 → Vec4) (M : Vec4 → Fin 4 → Fin 4 → ℝ) (w : Vec4) (e b : Fin 4) : ℝ :=
  tensorFrame11 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (M (Ξ w)) e b

private noncomputable def pullbackTensor12
    (Ξ : Vec4 → Vec4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (w : Vec4) (e a b : Fin 4) : ℝ :=
  tensorFrame12 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (S (Ξ w)) e a b

private noncomputable def pullbackTensor13
    (Ξ : Vec4 → Vec4) (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (w : Vec4) (e a b d : Fin 4) : ℝ :=
  tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (R (Ξ w)) e a b d

private noncomputable def adapterPullback11
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (M : Vec4 → Fin 4 → Fin 4 → ℝ) (A B : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor11 Ξ M w) A B

private noncomputable def adapterPullback12
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor12 Ξ S w) A B C

private noncomputable def adapterPullback13
    (a₀ : ℝ) (k : Fin 3) (σ_s : Bool) (Ξ : Vec4 → Vec4)
    (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C F : Fin 4) (w : Vec4) : ℝ :=
  tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ (sphereGraphAdapterMat4 a₀ k σ_s w)
    (pullbackTensor13 Ξ R w) A B C F

private lemma contDiffOn_pullbackTensor11
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) :
    ∀ e b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor11 Ξ M w e b) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e b; unfold pullbackTensor11 tensorFrame11
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ν => ?_
  exact ((hJi_sm e σ).mul (((hM σ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul (hJ_sm ν b)

private lemma contDiffOn_pullbackTensor12
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) :
    ∀ e a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor12 Ξ S w e a b) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e a b; unfold pullbackTensor12 tensorFrame12
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ => contDiffOn_sum_fin4 fun ν => ?_
  exact (((hJi_sm e σ).mul (((hS σ ρ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul
    (hJ_sm ρ a)).mul (hJ_sm ν b)

private lemma contDiffOn_pullbackTensor13
    {U : Set Vec4} {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4) (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) :
    ∀ e a b d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackTensor13 Ξ R w e a b d) dilationBox4 := by
  have hJ_sm := contDiffOn_jacobianMat4 isOpen_dilationBox4 hΞ_sm
  have hJi_sm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (jacobianMat4 Ξ w)⁻¹ i j) dilationBox4 :=
    fun i j => contDiffOn_matrix4_inv hJ_sm hJ_det i j
  intro e a b d; unfold pullbackTensor13 tensorFrame13
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ =>
    contDiffOn_sum_fin4 fun μ => contDiffOn_sum_fin4 fun ν => ?_
  exact ((((hJi_sm e σ).mul (((hR σ ρ μ ν).comp hΞ_sm hΞ_maps).congr fun _ _ => rfl)).mul
    (hJ_sm ρ a)).mul (hJ_sm μ b)).mul (hJ_sm ν d)

private lemma contDiffOn_adapterPullback11
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) (A B : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback11 a₀ k σ_s Ξ M A B) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hM
  unfold adapterPullback11 tensorFrame11
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun b =>
    ((hD A e).mul (hpb e b)).mul (hDi b B)

private lemma contDiffOn_adapterPullback12
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) (A B C : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback12 a₀ k σ_s Ξ S A B C) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor12 hΞ_sm hΞ_maps hJ_det hS
  unfold adapterPullback12 tensorFrame12
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun a => contDiffOn_sum_fin4 fun b =>
    (((hD A e).mul (hpb e a b)).mul (hDi a B)).mul (hDi b C)

private lemma contDiffOn_adapterPullback13
    {U : Set Vec4} {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) (A B C F : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (adapterPullback13 a₀ k σ_s Ξ R A B C F) dilationBox4 := by
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD, hDi⟩
  have hpb := contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR
  unfold adapterPullback13 tensorFrame13
  exact contDiffOn_sum_fin4 fun e => contDiffOn_sum_fin4 fun a =>
    contDiffOn_sum_fin4 fun b => contDiffOn_sum_fin4 fun d =>
      ((((hD A e).mul (hpb e a b d)).mul (hDi a B)).mul (hDi b C)).mul (hDi d F)

private lemma adapterPullback_eq_phaseFrame_of_fact
    {a₀ : ℝ} (ha₀ : 0 < a₀) (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4} {w : Vec4} (hw : w ∈ dilationBox4)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : jacobianMat4 Ξ w = E * sphereGraphAdapterMat4 a₀ k σ_s w)
    (hJi : (jacobianMat4 Ξ w)⁻¹ = (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ * Ei) :
    (∀ (M : Vec4 → Fin 4 → Fin 4 → ℝ) (A B : Fin 4),
      adapterPullback11 a₀ k σ_s Ξ M A B w = tensorFrame11 E Ei (M (Ξ w)) A B) ∧
    (∀ (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C : Fin 4),
      adapterPullback12 a₀ k σ_s Ξ S A B C w = tensorFrame12 E Ei (S (Ξ w)) A B C) ∧
    (∀ (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (A B C F : Fin 4),
      adapterPullback13 a₀ k σ_s Ξ R A B C F w = tensorFrame13 E Ei (R (Ξ w)) A B C F) := by
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hw
  have hDDi : sphereGraphAdapterMat4 a₀ k σ_s w * (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det)
  refine ⟨fun M A B => ?_, fun S A B C => ?_, fun R A B C F => ?_⟩
  · unfold adapterPullback11 pullbackTensor11
    have h1 : (fun e b => tensorFrame11 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (M (Ξ w)) e b) =
        fun e b => tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q => tensorFrame11 E Ei (M (Ξ w)) p q) e b := by
      ext e b; rw [hJi, hJ, tensorFrame11_mul_eq]
    rw [h1, ← tensorFrame11_mul_eq, hDDi, tensorFrame11_one_eq]
  · unfold adapterPullback12 pullbackTensor12
    have h1 : (fun e a b => tensorFrame12 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (S (Ξ w)) e a b) =
        fun e a b => tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q r => tensorFrame12 E Ei (S (Ξ w)) p q r) e a b := by
      ext e a b; rw [hJi, hJ, tensorFrame12_mul_eq]
    rw [h1, ← tensorFrame12_mul_eq, hDDi, tensorFrame12_one_eq]
  · unfold adapterPullback13 pullbackTensor13
    have h1 : (fun e a b d =>
        tensorFrame13 (jacobianMat4 Ξ w) (jacobianMat4 Ξ w)⁻¹ (R (Ξ w)) e a b d) =
        fun e a b d => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun p q r s => tensorFrame13 E Ei (R (Ξ w)) p q r s) e a b d := by
      ext e a b d; rw [hJi, hJ, tensorFrame13_mul_eq]
    rw [h1, ← tensorFrame13_mul_eq, hDDi, tensorFrame13_one_eq]

private lemma pderiv4_one_adapterPullback11_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z σ ν) U) (A B : Fin 4) :
    |pderiv4 1 (adapterPullback11 a₀ k σ_s Ξ M A B) z_base| ≤
      (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (M (Ξ z_base)) P Q|) +
         (∑ P : Fin 4, ∑ Q : Fin 4,
           |tensorFrame11 E Ei
             (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)
             P Q|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb]
    refine Matrix.inv_eq_right_inv ?_
    calc E * sphereGraphAdapterMat4 a₀ k σ_s z_base *
          ((sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei)
        = E * (sphereGraphAdapterMat4 a₀ k σ_s z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹) * Ei := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.mul_one, hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ = ∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (M (Ξ z_base)) P Q|) with
    ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ = ∑ P : Fin 4, ∑ Q : Fin 4,
    |tensorFrame11 E Ei
      (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν) P Q|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMpb_le : ∀ e b : Fin 4, |pullbackTensor11 Ξ M z_base e b| ≤ C_chart ^ 2 * S₀ := by
    intro e b
    have h1 : pullbackTensor11 Ξ M z_base e b =
        tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q => tensorFrame11 E Ei (M (Ξ z_base)) P Q) e b := by
      unfold pullbackTensor11; rw [hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1) (fun a c => (hD_bd a c).2.1) _ e b
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq2_le1 : (q_zb 2) ^ 2 ≤ 1 := by
    have hsum := unitSphere2_sq_sum hq_S2
    nlinarith [sq_nonneg (q_zb 0), sq_nonneg (q_zb 1)]
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  have hΓ0_pos : 0 < Γ₀ := by dsimp [Γ₀]; positivity
  have hΓ0_le : Γ₀ ≤ 2 * a₀ ^ 2 := by dsimp [Γ₀]; nlinarith
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e b : Fin 4,
      |covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b| ≤
        2 * a₀ ^ 2 * C_chart ^ 2 * S₁ := by
    intro e b
    have hpb : covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv11_4 g M (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν b :=
      covDeriv11_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hM hzb_box (hJ_det z_base hzb_box) 1 e b
    rw [hpb]
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv11_4 g M (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν b) =
        Γ₀ * tensorFrame11 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)
          e b := by
      simp_rw [hJ_col1]
      unfold tensorFrame11
      trans (∑ σ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν)) *
            jacobianMat4 Ξ z_base ν b))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    have htf : |tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q => tensorFrame11 E Ei
          (fun σ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv11_4 g M (Ξ z_base) α σ ν) P Q)
        e b| ≤ C_chart ^ 2 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1)
        (fun a c => (hD_bd a c).2.1) _ e b
    calc Γ₀ * |tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e b|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 2 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 2 * S₁ := by ring
  have hpd_Mpb : ∀ e b : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀ := by
    intro e b
    have hdef : pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base =
        covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ M) z_base 1 e b -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor11 Ξ M z_base l b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor11 Ξ M z_base e l) := by
      unfold covDeriv11_4; ring
    rw [hdef]
    have hg1 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
        pullbackTensor11 Ξ M z_base l b| ≤ 4 * C_chart ^ 3 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 2 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd e 1 l) (hMpb_le l b) (abs_nonneg _) hCc_nn
    have hg2 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
        pullbackTensor11 Ξ M z_base e l| ≤ 4 * C_chart ^ 3 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 2 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 b) (hMpb_le e l) (abs_nonneg _) hCc_nn
    have hc := hcov_le e b
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hMpb_sm := contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hM
  have hdD : ∀ a c, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a c) z_base :=
    fun a c => ((hD_sm a c).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ a c,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a c) z_base :=
    fun a c => ((hDi_sm a c).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdM : ∀ e b, DifferentiableAt ℝ (fun w => pullbackTensor11 Ξ M w e b) z_base :=
    fun e b => ((hMpb_sm e b).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback11 tensorFrame11
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun b _ => ((hdD A e).fun_mul (hdM e b)).fun_mul (hdDi b B)) 1]
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ b : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor11 Ξ M w e b *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b B) z_base|
      ≤ ∑ _e : Fin 4, ∑ _b : Fin 4,
          (C_chart * (C_chart ^ 2 * S₀) * C_chart +
           C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
           C_chart * (C_chart ^ 2 * S₀) * C_chart) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => ((hdD A e).fun_mul (hdM e b)).fun_mul (hdDi b B)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_mul_cl ((hdD A e).fun_mul (hdM e b)) (hdDi b B) 1,
          pderiv4_mul_cl (hdD A e) (hdM e b) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor11 Ξ M z_base e b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b B| ≤
            C_chart * (C_chart ^ 2 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).2.2.1 (hMpb_le e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.1 (abs_nonneg _) (by positivity)
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor11 Ξ M w e b) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b B| ≤
            C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).1 (hpd_Mpb e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.1 (abs_nonneg _) (by positivity)
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor11 Ξ M z_base e b *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b B) z_base| ≤
            C_chart * (C_chart ^ 2 * S₀) * C_chart := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul (hD_bd A e).1 (hMpb_le e b) (abs_nonneg _) hCc_nn)
            (hD_bd b B).2.2.2 (abs_nonneg _) (by positivity)
        rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        linarith
    _ ≤ (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC45 : C_chart ^ 4 ≤ C_chart ^ 5 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (C_chart * (C_chart ^ 2 * S₀) * C_chart +
              C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
              C_chart * (C_chart ^ 2 * S₀) * C_chart)) := by
          rw [show (160 * C_chart ^ 5 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (C_chart * (C_chart ^ 2 * S₀) * C_chart +
                C_chart * (2 * a₀ ^ 2 * C_chart ^ 2 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart +
                C_chart * (C_chart ^ 2 * S₀) * C_chart)) =
            32 * (C_chart ^ 5 - C_chart ^ 4) * S₀ +
            (160 * C_chart ^ 5 * (2 * a₀ ^ 2) * S₀) +
            160 * C_chart ^ 5 * S₁ +
            16 * (10 * C_chart ^ 5 - C_chart ^ 4) * (2 * a₀ ^ 2) * S₁ by ring]
          have h1 : 0 ≤ C_chart ^ 5 - C_chart ^ 4 := by linarith
          have h2 : 0 ≤ 10 * C_chart ^ 5 - C_chart ^ 4 := by
            have hnn : 0 ≤ C_chart ^ 5 := by positivity
            linarith
          positivity
        linarith

private lemma pderiv4_one_adapterPullback12_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS : ∀ σ ρ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z σ ρ ν) U) (A B C : Fin 4) :
    |pderiv4 1 (adapterPullback12 a₀ k σ_s Ξ S A B C) z_base| ≤
      (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (S (Ξ z_base)) P Q R'|) +
         (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
           |tensorFrame12 E Ei
             (fun σ ρ ν =>
               r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv12_4 g S (Ξ z_base) α σ ρ ν)
             P Q R'|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb]
    refine Matrix.inv_eq_right_inv ?_
    calc E * sphereGraphAdapterMat4 a₀ k σ_s z_base *
          ((sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei)
        = E * (sphereGraphAdapterMat4 a₀ k σ_s z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹) * Ei := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.mul_one, hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, |tensorFrame12 E Ei (S (Ξ z_base)) P Q R'|) with
    ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4,
      |tensorFrame12 E Ei
        (fun σ ρ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv12_4 g S (Ξ z_base) α σ ρ ν)
        P Q R'|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSpb_le : ∀ e a b : Fin 4, |pullbackTensor12 Ξ S z_base e a b| ≤ C_chart ^ 3 * S₀ := by
    intro e a b
    have h1 : pullbackTensor12 Ξ S z_base e a b =
        tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q R' => tensorFrame12 E Ei (S (Ξ z_base)) P Q R') e a b := by
      unfold pullbackTensor12; rw [hJi_zb, hJ_zb, tensorFrame12_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ e a b
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq2_le1 : (q_zb 2) ^ 2 ≤ 1 := by
    have hsum := unitSphere2_sq_sum hq_S2
    nlinarith [sq_nonneg (q_zb 0), sq_nonneg (q_zb 1)]
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  have hΓ0_pos : 0 < Γ₀ := by dsimp [Γ₀]; positivity
  have hΓ0_le : Γ₀ ≤ 2 * a₀ ^ 2 := by dsimp [Γ₀]; nlinarith
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e a b : Fin 4,
      |covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b| ≤
        2 * a₀ ^ 2 * C_chart ^ 3 * S₁ := by
    intro e a b
    have hpb : covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b =
        ∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base β 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv12_4 g S (Ξ z_base) β σ α ν *
            jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b :=
      covDeriv12_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hS hzb_box (hJ_det z_base hzb_box) 1 e a b
    rw [hpb]
    have hrew : (∑ β : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base β 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv12_4 g S (Ξ z_base) β σ α ν *
          jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b) =
        Γ₀ * tensorFrame12 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ α ν =>
            r_star * ∑ β : Fin 4, L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)
          e a b := by
      simp_rw [hJ_col1]
      unfold tensorFrame12
      trans (∑ σ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)) *
            jacobianMat4 Ξ z_base α a * jacobianMat4 Ξ z_base ν b))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun β _ => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame12_mul_eq]
    have htf : |tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q R' => tensorFrame12 E Ei
          (fun σ α ν => r_star * ∑ β : Fin 4, L₀ (Ξ z_base) β * covDeriv12_4 g S (Ξ z_base) β σ α ν)
          P Q R') e a b| ≤ C_chart ^ 3 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
        (fun i j => (hD_bd i j).2.1) _ e a b
    calc Γ₀ * |tensorFrame12 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e a b|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 3 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 3 * S₁ := by ring
  have hpd_Spb : ∀ e a b : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀ := by
    intro e a b
    have hdef : pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base =
        covDeriv12_4 (pullbackSym2_4 Ξ g) (pullbackTensor12 Ξ S) z_base 1 e a b -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor12 Ξ S z_base l a b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
          pullbackTensor12 Ξ S z_base e l b) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor12 Ξ S z_base e a l) := by
      unfold covDeriv12_4; ring
    rw [hdef]
    have hg1 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
        pullbackTensor12 Ξ S z_base l a b| ≤ 4 * C_chart ^ 4 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 3 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd e 1 l) (hSpb_le l a b) (abs_nonneg _) hCc_nn
    have hg2 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
        pullbackTensor12 Ξ S z_base e l b| ≤ 4 * C_chart ^ 4 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 3 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 a) (hSpb_le e l b) (abs_nonneg _) hCc_nn
    have hg3 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
        pullbackTensor12 Ξ S z_base e a l| ≤ 4 * C_chart ^ 4 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 3 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 b) (hSpb_le e a l) (abs_nonneg _) hCc_nn
    have hc := hcov_le e a b
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hSpb_sm := contDiffOn_pullbackTensor12 hΞ_sm hΞ_maps hJ_det hS
  have hdD : ∀ i j, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base :=
    fun i j => ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base :=
    fun i j => ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdS : ∀ e a b, DifferentiableAt ℝ (fun w => pullbackTensor12 Ξ S w e a b) z_base :=
    fun e a b => ((hSpb_sm e a b).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback12 tensorFrame12
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
  have heq3 : ((C_chart * (C_chart ^ 3 * S₀)) * C_chart) * C_chart = C_chart ^ 6 * S₀ := by ring
  have heq_pd2 : ((C_chart * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)) * C_chart) *
      C_chart = C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ a : Fin 4, ∑ b : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor12 Ξ S w e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4,
          (3 * (C_chart ^ 6 * S₀) +
           C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ =>
            (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)).fun_mul (hdDi b C)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_mul_cl (((hdD A e).fun_mul (hdS e a b)).fun_mul (hdDi a B)) (hdDi b C) 1,
          pderiv4_mul_cl ((hdD A e).fun_mul (hdS e a b)) (hdDi a B) 1,
          pderiv4_mul_cl (hdD A e) (hdS e a b) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor12 Ξ S z_base e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤ C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).2.2.1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor12 Ξ S w e a b) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤
            C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hpd_Spb e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd2] at p3
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor12 Ξ S z_base e a b *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C| ≤ C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor12 Ξ S z_base e a b *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base| ≤
            C_chart ^ 6 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hSpb_le e a b) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq3] at p3
        iterate 3 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC67 : C_chart ^ 6 ≤ C_chart ^ 7 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (4 * (3 * (C_chart ^ 6 * S₀) +
              C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)))) := by
          rw [show (1024 * C_chart ^ 7 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (4 * (3 * (C_chart ^ 6 * S₀) +
                C_chart ^ 3 * (2 * a₀ ^ 2 * C_chart ^ 3 * S₁ + 12 * C_chart ^ 4 * S₀)))) =
            (256 * C_chart ^ 7 - 192 * C_chart ^ 6) * S₀ +
            (1024 * C_chart ^ 7 * (2 * a₀ ^ 2) * S₀) +
            1024 * C_chart ^ 7 * S₁ +
            64 * (16 * C_chart ^ 7 - C_chart ^ 6) * (2 * a₀ ^ 2) * S₁ by ring]
          have hnn : 0 ≤ C_chart ^ 7 := by positivity
          have h1 : 0 ≤ 256 * C_chart ^ 7 - 192 * C_chart ^ 6 := by linarith
          have h2 : 0 ≤ 16 * C_chart ^ 7 - C_chart ^ 6 := by linarith
          positivity
        linarith

private lemma pderiv4_one_adapterPullback13_le
    {U : Set Vec4} (hOpenU : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    {a₀ C_chart r_star : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hE_mul : E * Ei = 1 ∧ Ei * E = 1)
    (hLpb_zb : pullbackVec4 Ξ (fun y => r_star • L₀ y) z_base =
      mkVec4 0 ((a₀ ^ 2 * (1 + (sphereGraphChart k σ_s (z_base 2) (z_base 3) 2) ^ 2))⁻¹) 0 0)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hR : ∀ σ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R z σ ρ μ ν) U) (A B C F : Fin 4) :
    |pderiv4 1 (adapterPullback13 a₀ k σ_s Ξ R A B C F) z_base| ≤
      (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) *
        ((∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
            |tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T'|) +
         (∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
           |tensorFrame13 E Ei
             (fun σ ρ μ ν =>
               r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
             P Q R' T'|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb]
    refine Matrix.inv_eq_right_inv ?_
    calc E * sphereGraphAdapterMat4 a₀ k σ_s z_base *
          ((sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei)
        = E * (sphereGraphAdapterMat4 a₀ k σ_s z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹) * Ei := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.mul_one, hE_mul.1]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T'|) with ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ Q : Fin 4, ∑ R' : Fin 4, ∑ T' : Fin 4,
      |tensorFrame13 E Ei
        (fun σ ρ μ ν =>
          r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
        P Q R' T'|) with ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hRpb_le : ∀ e a b d : Fin 4, |pullbackTensor13 Ξ R z_base e a b d| ≤ C_chart ^ 4 * S₀ := by
    intro e a b d
    have h1 : pullbackTensor13 Ξ R z_base e a b d =
        tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q R' T' => tensorFrame13 E Ei (R (Ξ z_base)) P Q R' T') e a b d := by
      unfold pullbackTensor13; rw [hJi_zb, hJ_zb, tensorFrame13_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ e a b d
  let q_zb := sphereGraphChart k σ_s (z_base 2) (z_base 3)
  have hq_S2 : q_zb ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq2_le1 : (q_zb 2) ^ 2 ≤ 1 := by
    have hsum := unitSphere2_sq_sum hq_S2
    nlinarith [sq_nonneg (q_zb 0), sq_nonneg (q_zb 1)]
  let Γ₀ : ℝ := a₀ ^ 2 * (1 + (q_zb 2) ^ 2)
  have hΓ0_pos : 0 < Γ₀ := by dsimp [Γ₀]; positivity
  have hΓ0_le : Γ₀ ≤ 2 * a₀ ^ 2 := by dsimp [Γ₀]; nlinarith
  have hJ_col1 := jacobian_col1_eq_gamma_r_L0 hΓ0_pos.ne' (hJ_det z_base hzb_box) hLpb_zb
  have hcov_le : ∀ e a b d : Fin 4,
      |covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d| ≤
        2 * a₀ ^ 2 * C_chart ^ 4 * S₁ := by
    intro e a b d
    have hpb : covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
            covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν *
            jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d :=
      covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hR hzb_box (hJ_det z_base hzb_box) 1 e a b d
    rw [hpb]
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α 1 * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν *
          jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d) =
        Γ₀ * tensorFrame13 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ ρ μ ν =>
            r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
          e a b d := by
      simp_rw [hJ_col1]
      unfold tensorFrame13
      trans (∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Γ₀ * ((jacobianMat4 Ξ z_base)⁻¹ e σ *
            (r_star * (L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)) *
            jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
      · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, abs_mul, abs_of_pos hΓ0_pos, hJi_zb, hJ_zb, tensorFrame13_mul_eq]
    have htf : |tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
        (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
        (fun P Q R' T' => tensorFrame13 E Ei
          (fun σ ρ μ ν => r_star * ∑ α : Fin 4, L₀ (Ξ z_base) α * covDeriv13_4 g R (Ξ z_base) α σ ρ μ ν)
          P Q R' T') e a b d| ≤ C_chart ^ 4 * S₁ := by
      rw [hS₁_def]
      exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd i j).1)
        (fun i j => (hD_bd i j).2.1) _ e a b d
    calc Γ₀ * |tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ _ e a b d|
        ≤ (2 * a₀ ^ 2) * (C_chart ^ 4 * S₁) :=
          mul_le_mul hΓ0_le htf (abs_nonneg _) (by positivity)
      _ = 2 * a₀ ^ 2 * C_chart ^ 4 * S₁ := by ring
  have hpd_Rpb : ∀ e a b d : Fin 4,
      |pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base| ≤
        2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀ := by
    intro e a b d
    have hdef : pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base =
        covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base 1 e a b d -
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
          pullbackTensor13 Ξ R z_base l a b d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
          pullbackTensor13 Ξ R z_base e l b d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
          pullbackTensor13 Ξ R z_base e a l d) +
        (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 d *
          pullbackTensor13 Ξ R z_base e a b l) := by
      unfold covDeriv13_4; ring
    rw [hdef]
    have hg1 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base e 1 l *
        pullbackTensor13 Ξ R z_base l a b d| ≤ 4 * C_chart ^ 5 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 4 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd e 1 l) (hRpb_le l a b d) (abs_nonneg _) hCc_nn
    have hg2 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 a *
        pullbackTensor13 Ξ R z_base e l b d| ≤ 4 * C_chart ^ 5 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 4 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 a) (hRpb_le e l b d) (abs_nonneg _) hCc_nn
    have hg3 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 b *
        pullbackTensor13 Ξ R z_base e a l d| ≤ 4 * C_chart ^ 5 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 4 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 b) (hRpb_le e a l d) (abs_nonneg _) hCc_nn
    have hg4 : |∑ l : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base l 1 d *
        pullbackTensor13 Ξ R z_base e a b l| ≤ 4 * C_chart ^ 5 * S₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart * (C_chart ^ 4 * S₀)) fun l _ => ?_).trans
        (by simp; ring_nf; exact le_rfl)
      rw [abs_mul]; exact mul_le_mul (hΓ_bd l 1 d) (hRpb_le e a b l) (abs_nonneg _) hCc_nn
    have hc := hcov_le e a b d
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hRpb_sm := contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR
  have hdD : ∀ i j, DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base :=
    fun i j => ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base :=
    fun i j => ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdR : ∀ e a b d, DifferentiableAt ℝ (fun w => pullbackTensor13 Ξ R w e a b d) z_base :=
    fun e a b d =>
      ((hRpb_sm e a b d).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback13 tensorFrame13
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        DifferentiableAt.fun_sum fun d _ =>
          ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
            (hdDi d F)) 1]
  have heq4 : (((C_chart * (C_chart ^ 4 * S₀)) * C_chart) * C_chart) * C_chart =
      C_chart ^ 8 * S₀ := by ring
  have heq_pd3 :
      (((C_chart * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀)) * C_chart) * C_chart) *
        C_chart =
      C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 1 (fun w => ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A e * pullbackTensor13 Ξ R w e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F) z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
          (4 * (C_chart ^ 8 * S₀) +
           C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ =>
              ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
                (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => DifferentiableAt.fun_sum fun d _ =>
            ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
              (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun d _ =>
            ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C)).fun_mul
              (hdDi d F)) 1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [pderiv4_mul_cl
              ((((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)).fun_mul (hdDi b C))
              (hdDi d F) 1,
          pderiv4_mul_cl (((hdD A e).fun_mul (hdR e a b d)).fun_mul (hdDi a B)) (hdDi b C) 1,
          pderiv4_mul_cl ((hdD A e).fun_mul (hdR e a b d)) (hdDi a B) 1,
          pderiv4_mul_cl (hdD A e) (hdR e a b d) 1]
        have t1 : |pderiv4 1 (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A e) z_base *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).2.2.1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pderiv4 1 (fun w => pullbackTensor13 Ξ R w e a b d) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤
            C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hpd_Rpb e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd3] at p4
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F| ≤ C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.2.2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t5 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A e *
            pullbackTensor13 Ξ R z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C *
            pderiv4 1 (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F) z_base| ≤
            C_chart ^ 8 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A e).1 (hRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B).2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C).2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F).2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        iterate 6 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC89 : C_chart ^ 8 ≤ C_chart ^ 9 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
            4 * (4 * (4 * (4 * (4 * (C_chart ^ 8 * S₀) +
              C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀))))) := by
          rw [show (5120 * C_chart ^ 9 * (1 + 2 * a₀ ^ 2)) * (S₀ + S₁) -
              4 * (4 * (4 * (4 * (4 * (C_chart ^ 8 * S₀) +
                C_chart ^ 4 * (2 * a₀ ^ 2 * C_chart ^ 4 * S₁ + 16 * C_chart ^ 5 * S₀))))) =
            1024 * (C_chart ^ 9 - C_chart ^ 8) * S₀ +
            (5120 * C_chart ^ 9 * (2 * a₀ ^ 2) * S₀) +
            5120 * C_chart ^ 9 * S₁ +
            256 * (20 * C_chart ^ 9 - C_chart ^ 8) * (2 * a₀ ^ 2) * S₁ by ring]
          have hnn : 0 ≤ C_chart ^ 9 := by positivity
          have h1 : 0 ≤ C_chart ^ 9 - C_chart ^ 8 := by linarith
          have h2 : 0 ≤ 20 * C_chart ^ 9 - C_chart ^ 8 := by linarith
          positivity
        linarith

private lemma pderiv4_one_w1_mul_eq
    {H : Vec4 → ℝ} {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hHd : DifferentiableAt ℝ H z_base) :
    pderiv4 1 (fun w : Vec4 => w 1 * H w) z_base = H z_base + pderiv4 1 H z_base := by
  have hw1_d : DifferentiableAt ℝ (fun w : Vec4 => w 1) z_base :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt
  rw [pderiv4_mul_cl hw1_d hHd 1]
  have hp1 : pderiv4 1 (fun w : Vec4 => w 1) z_base = 1 := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z_base (basisVec4 1) = 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).fderiv]
    simp [basisVec4, EuclideanSpace.single]
  rw [hp1, hzb.2.1, one_mul, one_mul]

/-! ### Part 4C-2: `S¹`-Projected `L²` Bound on Boosted Phase-Frame Covariant Derivatives `(∇ W_IK)_E` -/

private lemma vec3_tangent_decomp_sphereChart2
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) {u : Vec3}
    (horth : @inner ℝ Vec3 _ (sphereChart2 y φ) u = 0) :
    u = (@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) u) • sphereMeridianVec3 y φ +
        (@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) u) • sphereAzimuthVec3 φ := by
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy
  have hs_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hs_nn
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hqu : s * Real.cos φ * u 0 + s * Real.sin φ * u 1 + y * u 2 = 0 := by
    simpa only [vec3_inner_eq_sum, Fin.sum_univ_three, sphereChart2, mkVec3_zero, mkVec3_one,
      mkVec3_two, s] using horth
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, vec3_inner_eq_sum, Fin.sum_univ_three, sphereMeridianVec3, sphereAzimuthVec3,
      hcl, mkVec3_zero, mkVec3_one, mkVec3_two]
  · linear_combination
      (s * Real.cos φ) * hqu -
      (u 0 * Real.cos φ ^ 2 + u 1 * Real.sin φ * Real.cos φ) * hs_sq -
      u 0 * htrig
  · linear_combination
      (s * Real.sin φ) * hqu -
      (u 0 * Real.sin φ * Real.cos φ + u 1 * Real.sin φ ^ 2) * hs_sq -
      u 1 * htrig
  · linear_combination y * hqu - u 2 * hs_sq

private lemma abs_inner_sphereTangent_sphereGraphDu_le
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4) :
    (|@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)| ≤ 3 ∧
     |@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)| ≤ 3) ∧
    (|@inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)| ≤ 3 ∧
     |@inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)| ≤ 3) := by
  have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
  have hem_le : ∀ i : Fin 3, |sphereMeridianVec3 y φ i| ≤ 1 := by
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereMeridianVec3, hcl,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_mul, abs_neg]
      calc |y| * |Real.cos φ| ≤ 1 * 1 :=
            mul_le_mul hy_abs (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [abs_mul, abs_neg]
      calc |y| * |Real.sin φ| ≤ 1 * 1 :=
            mul_le_mul hy_abs (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hea_le : ∀ i : Fin 3, |sphereAzimuthVec3 φ i| ≤ 1 := by
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereAzimuthVec3,
        mkVec3_zero, mkVec3_one, mkVec3_two]
    · rw [abs_neg]; exact Real.abs_sin_le_one φ
    · exact Real.abs_cos_le_one φ
    · norm_num
  have hsq_pos : 0 < Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsq_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsgn_abs : |sphereGraphSign σ_s| = 1 :=
    (sq_eq_one_iff.mp (sphereGraphSign_sq σ_s)).elim
      (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hξ1_abs : |ξ₁| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₂, sq_nonneg (ξ₁ + 1)],
    by nlinarith [sq_nonneg ξ₂, sq_nonneg (ξ₁ - 1)]⟩
  have hξ2_abs : |ξ₂| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ₁, sq_nonneg (ξ₂ + 1)],
    by nlinarith [sq_nonneg ξ₁, sq_nonneg (ξ₂ - 1)]⟩
  have hds1 : |-(sphereGraphSign σ_s * ξ₁ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))| ≤ 2 := by
    rw [abs_neg, abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    linarith
  have hds2 : |-(sphereGraphSign σ_s * ξ₂ / Real.sqrt (1 - ξ₁ ^ 2 - ξ₂ ^ 2))| ≤ 2 := by
    rw [abs_neg, abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    linarith
  have hu1_sum : |sphereGraphDu1 k σ_s ξ₁ ξ₂ 0| + |sphereGraphDu1 k σ_s ξ₁ ξ₂ 1| +
      |sphereGraphDu1 k σ_s ξ₁ ξ₂ 2| ≤ 3 := by
    fin_cases k <;>
      simp only [sphereGraphDu1, mkVec3_zero, mkVec3_one, mkVec3_two, abs_one, abs_zero] <;>
      linarith
  have hu2_sum : |sphereGraphDu2 k σ_s ξ₁ ξ₂ 0| + |sphereGraphDu2 k σ_s ξ₁ ξ₂ 1| +
      |sphereGraphDu2 k σ_s ξ₁ ξ₂ 2| ≤ 3 := by
    fin_cases k <;>
      simp only [sphereGraphDu2, mkVec3_zero, mkVec3_one, mkVec3_two, abs_one, abs_zero] <;>
      linarith
  have hdot_le : ∀ {e u : Vec3}, (∀ i : Fin 3, |e i| ≤ 1) →
      |u 0| + |u 1| + |u 2| ≤ 3 → |@inner ℝ Vec3 _ e u| ≤ 3 := by
    intro e u he hu
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    have t0 : |e 0 * u 0| ≤ |u 0| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 0) (abs_nonneg _)
    have t1 : |e 1 * u 1| ≤ |u 1| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 1) (abs_nonneg _)
    have t2 : |e 2 * u 2| ≤ |u 2| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (he 2) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  exact ⟨⟨hdot_le hem_le hu1_sum, hdot_le hea_le hu1_sum⟩,
    ⟨hdot_le hem_le hu2_sum, hdot_le hea_le hu2_sum⟩⟩

private lemma waveProfile_wt_sq_le_jet
    {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W_i : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (hb0 : b ≤ 0) (hΩ : C.Ω_rot ≠ 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    (W_i.wt t y φ ψ) ^ 2 ≤
      (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
        uncutoffVarWaveModeJet4D W_i t y φ ψ := by
  intro C_dt
  have ht0 : t ≤ 0 := le_trans ht hb0
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
  have hexp_neg_ge1 : 1 ≤ Real.exp (-t) := by rw [Real.one_le_exp_iff]; linarith
  have hCσ_abs : |C.σ_side| = 1 := sq_eq_one_iff.mp C.hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hdr_abs : |varAxialDrift C t y| ≤ C_dt * Real.exp (-t) := by
    unfold varAxialDrift
    have hk := (C.bds_k t ht y hy_c).1
    calc |-C.σ_side * C.Ω_rot * Real.exp (-t) - C.k_var t y|
        ≤ |-C.σ_side * C.Ω_rot * Real.exp (-t)| + |C.k_var t y| := abs_sub _ _
      _ = |C.Ω_rot| * Real.exp (-t) + |C.k_var t y| := by
          rw [abs_mul, abs_mul, abs_neg, hCσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t) := by
          refine add_le_add le_rfl ?_
          calc |C.k_var t y| ≤ C.K₀ * 1 := by linarith
            _ ≤ C.K₀ * Real.exp (-t) :=
              mul_le_mul_of_nonneg_left hexp_neg_ge1 (by linarith [C.hK₀])
      _ ≤ C_dt * Real.exp (-t) := by
          have hsub : |C.Ω_rot| + C.K₀ ≤ C_dt := by dsimp only [C_dt]; linarith [C.hKv]
          calc |C.Ω_rot| * Real.exp (-t) + C.K₀ * Real.exp (-t)
              = (|C.Ω_rot| + C.K₀) * Real.exp (-t) := by ring
            _ ≤ C_dt * Real.exp (-t) :=
                mul_le_mul_of_nonneg_right hsub (Real.exp_pos (-t)).le
  have hcty_abs : |Real.sqrt (1 - y ^ 2) * C.cty t y| ≤ C.K_var := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
    have hcty_b := (C.bds_cty t ht y hy_c).1
    calc Real.sqrt (1 - y ^ 2) * |C.cty t y|
        ≤ 1 * (C.K_var * Real.exp t) :=
          mul_le_mul hs_le1 hcty_b (abs_nonneg _) zero_le_one
      _ = C.K_var * Real.exp t := one_mul _
      _ ≤ C.K_var * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by linarith [C.hKv])
      _ = C.K_var := mul_one _
  have hwt_eq : W_i.wt t y φ ψ =
      uncutoffVarWaveDt4D W_i t y φ ψ -
        varAxialDrift C t y * W_i.ws t y φ ψ -
        (Real.sqrt (1 - y ^ 2) * C.cty t y) * W_i.wy_norm t y φ ψ := by
    unfold uncutoffVarWaveDt4D; ring
  have hsq3 : ∀ a b c : ℝ, (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]
  have hb2 : (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 ≤
      (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
        (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) := by
    have h1 : |varAxialDrift C t y * W_i.ws t y φ ψ| ≤
        C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|) := by
      rw [abs_mul]
      calc |varAxialDrift C t y| * |W_i.ws t y φ ψ|
          ≤ (C_dt * Real.exp (-t)) * |W_i.ws t y φ ψ| :=
            mul_le_mul_of_nonneg_right hdr_abs (abs_nonneg _)
        _ = C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|) := by ring
    have h2 : (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 ≤
        C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hs
      calc (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2
          ≤ (C_dt * (Real.exp (-t) * |W_i.ws t y φ ψ|)) ^ 2 := hs
        _ = C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
    have hexp2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hid : (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
        (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) =
        C_dt ^ 2 * (Real.exp (-t)) ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by
      rw [hexp2]; field_simp [hΩ]
    rwa [hid]
  have hc2 : ((Real.sqrt (1 - y ^ 2) * C.cty t y) * W_i.wy_norm t y φ ψ) ^ 2 ≤
      C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcty_abs 2
  unfold uncutoffVarWaveModeJet4D
  have hw0_nn : 0 ≤ (W_i.w t y φ ψ) ^ 2 := sq_nonneg _
  have hdt_nn : 0 ≤ (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 := sq_nonneg _
  have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
  have hwy_nn : 0 ≤ (W_i.wy_norm t y φ ψ) ^ 2 := sq_nonneg _
  have hwp_nn : 0 ≤ (W_i.wp_norm t y φ ψ) ^ 2 := sq_nonneg _
  have hcoef1 : 0 ≤ C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 := by positivity
  have hcoef2 : 0 ≤ C.K_var ^ 2 := sq_nonneg _
  rw [hwt_eq]
  calc (uncutoffVarWaveDt4D W_i t y φ ψ -
          varAxialDrift C t y * W_i.ws t y φ ψ -
          Real.sqrt (1 - y ^ 2) * C.cty t y * W_i.wy_norm t y φ ψ) ^ 2
      ≤ 3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
          (varAxialDrift C t y * W_i.ws t y φ ψ) ^ 2 +
          (Real.sqrt (1 - y ^ 2) * C.cty t y * W_i.wy_norm t y φ ψ) ^ 2) := hsq3 _ _ _
    _ ≤ 3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
          (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
            (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
          C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) := by linarith
    _ ≤ (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
          ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
            C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
            (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
        have hdiff : 0 ≤ (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
              ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
                (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) -
            3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
              (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
                (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
              C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) := by
          have hid2 : (3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)) *
                ((W_i.w t y φ ψ) ^ 2 + (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                  C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 +
                  (W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) -
              3 * ((uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
                (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
                  (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
                C.K_var ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2) =
            3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2) *
              ((W_i.w t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) +
            3 * (C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2) *
              (uncutoffVarWaveDt4D W_i t y φ ψ) ^ 2 +
            3 * (1 + C.K_var ^ 2) *
              (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2) +
            3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2) *
              (W_i.wy_norm t y φ ψ) ^ 2 := by ring
          rw [hid2]
          positivity
        linarith

private noncomputable def dilationWaveCurve4
    (t ψ Ω_rot r_star : ℝ) (k : Fin 3) (σ_s : Bool) (w : Vec4) : DomVec3Phase :=
  (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3), ψ - Ω_rot * r_star⁻¹ * w 0)

private lemma contDiffOn_dilationWaveCurve4_and_maps
    {b b_ext t : ℝ} (ht : t ≤ b) (hb_ext : b + 1 / 2 < b_ext)
    (ψ Ω_rot r_star : ℝ) (k : Fin 3) (σ_s : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) dilationBox4 ∧
    MapsTo (dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) dilationBox4
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  have hw1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 1) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
  have hw0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 0) dilationBox4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  have hlog_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.log (w 1)) dilationBox4 :=
    Real.contDiffOn_log.comp hw1_sm fun w hw => by
      change w 1 ≠ 0; linarith [hw.2.1.1]
  refine ⟨(contDiffOn_const.add hlog_sm).prodMk
    ((contDiffOn_sphereGraph_on_box k σ_s).1.prodMk
      (contDiffOn_const.sub (contDiffOn_const.mul hw0_sm))), ?_⟩
  intro w hw
  have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
  have hlog_lt : Real.log (w 1) < 1 / 2 :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos hw1_pos) (by linarith [hw.2.1.2])
  refine ⟨?_,
    unitSphere2_subset_openSphereShell3
      (sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])),
    trivial⟩
  change t + Real.log (w 1) < b_ext
  linarith

private lemma pderiv4_waveProfile_on_dilationBaseSlice_sq_le
    {b b_ext : ℝ} (hb0 : b ≤ 0) (hb_ext : b + 1 / 2 < b_ext)
    (C : VarCoeffSphereWaveCoeffs b) (hΩ : C.Ω_rot ≠ 0)
    (F : ℝ → Vec3 → ℝ → ℝ) {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
    (hC2 : ContDiffOn ℝ 2 (fun p : DomVec3Phase => F p.1 p.2.1 p.2.2)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (h_per_s : ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ, F t q (ψ + 2 * Real.pi) = F t q ψ)
    (h_zero_mean_s : ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), F t q ψ) = 0)
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ)
    (k : Fin 3) (σ_s : Bool) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ 3 / 4)
    (hq_eq : sphereGraphChart k σ_s ξ₁ ξ₂ = sphereChart2 y φ) :
    let z_base := mkVec4 0 1 ξ₁ ξ₂
    let r_star := C.σ_side * Real.exp t
    let γ := dilationWaveCurve4 t ψ C.Ω_rot r_star k σ_s
    let G : DomVec3Phase → ℝ := fun p => F p.1 p.2.1 p.2.2
    let W_i := mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C F hb_ext
      isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
      hwp_decomp hqdiff_cont hC2 h_per_s h_zero_mean_s
    let C_dt := 1 + |C.Ω_rot| + C.K₀ + C.K_var
    let K_jet := 18 + 3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)
    DifferentiableAt ℝ (G ∘ γ) z_base ∧
    ∀ c_pb : Fin 4,
      (pderiv4 c_pb (G ∘ γ) z_base) ^ 2 ≤ K_jet * uncutoffVarWaveModeJet4D W_i t y φ ψ := by
  intro z_base r_star γ G W_i C_dt K_jet
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hzb_slice : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb_slice
  rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext ψ C.Ω_rot r_star k σ_s with
    ⟨hγ_sm, hγ_maps⟩
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hOpenDom : IsOpen Dom := isOpen_Iio.prod (isOpen_openSphereShell3.prod isOpen_univ)
  have hγ_zb : γ z_base = (t, sphereChart2 y φ, ψ) := by
    dsimp [γ, dilationWaveCurve4, z_base]
    simp [hq_eq]
  have hp0_dom : (t, sphereChart2 y φ, ψ) ∈ Dom := by
    rw [← hγ_zb]; exact hγ_maps hzb_box
  have hGd : DifferentiableAt ℝ G (t, sphereChart2 y φ, ψ) :=
    (hC2.contDiffAt (hOpenDom.mem_nhds hp0_dom)).differentiableAt (by norm_num)
  have hcomp_C2 : ContDiffOn ℝ 2 (G ∘ γ) dilationBox4 :=
    hC2.comp (hγ_sm.of_le (by simp)) hγ_maps
  have hcomp_d : DifferentiableAt ℝ (G ∘ γ) z_base :=
    (hcomp_C2.contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by norm_num)
  have hW_on := (mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C F hb_ext
    isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
    hwp_decomp hqdiff_cont hC2 h_per_s h_zero_mean_s ht).1 hy_c φ ψ
  have hjet_nn : 0 ≤ uncutoffVarWaveModeJet4D W_i t y φ ψ := by
    unfold uncutoffVarWaveModeJet4D; positivity
  have hpair3 : ∀ {f1 : ℝ → ℝ} {f2 : ℝ → Vec3} {f3 : ℝ → ℝ} {d1 : ℝ} {d2 : Vec3} {d3 : ℝ},
      HasDerivAt f1 d1 0 → HasDerivAt f2 d2 0 → HasDerivAt f3 d3 0 →
      HasDerivAt (fun s => (f1 s, f2 s, f3 s)) (d1, d2, d3) 0 := by
    intro f1 f2 f3 d1 d2 d3 h1 h2 h3
    have hp := (h1.hasFDerivAt.prodMk (h2.hasFDerivAt.prodMk h3.hasFDerivAt)).hasDerivAt
    have heq : (((ContinuousLinearMap.toSpanSingleton ℝ d1).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ d2).prod
          (ContinuousLinearMap.toSpanSingleton ℝ d3))) 1) = (d1, d2, d3) := by
      ext <;> simp
    rwa [heq] at hp
  have hpderiv_via_line : ∀ (c_pb : Fin 4) (v : DomVec3Phase),
      HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 c_pb)) v 0 →
      pderiv4 c_pb (G ∘ γ) z_base = fderiv ℝ G (t, sphereChart2 y φ, ψ) v := by
    intro c_pb v hv
    have hz0 : z_base + (0 : ℝ) • basisVec4 c_pb = z_base := by simp
    have hline : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
      have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
      rwa [one_smul] at h0
    have hf1 : HasFDerivAt (G ∘ γ) (fderiv ℝ (G ∘ γ) z_base) (z_base + (0 : ℝ) • basisVec4 c_pb) := by
      rw [hz0]; exact hcomp_d.hasFDerivAt
    have hd1 : HasDerivAt ((G ∘ γ) ∘ fun s : ℝ => z_base + s • basisVec4 c_pb)
        (pderiv4 c_pb (G ∘ γ) z_base) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf1 hline
    have hf2 : HasFDerivAt G (fderiv ℝ G (t, sphereChart2 y φ, ψ))
        (γ (z_base + (0 : ℝ) • basisVec4 c_pb)) := by
      rw [hz0, hγ_zb]; exact hGd.hasFDerivAt
    have hd2 : HasDerivAt (G ∘ fun s : ℝ => γ (z_base + s • basisVec4 c_pb))
        (fderiv ℝ G (t, sphereChart2 y φ, ψ) v) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf2 hv
    exact hd1.unique hd2
  have hK1 : 1 ≤ K_jet := by
    dsimp [K_jet]; linarith [sq_nonneg (C_dt * C.Ω_rot⁻¹), sq_nonneg C.K_var]
  have hK18 : 18 ≤ K_jet := by
    dsimp [K_jet]; linarith [sq_nonneg (C_dt * C.Ω_rot⁻¹), sq_nonneg C.K_var]
  refine ⟨hcomp_d, fun c_pb => ?_⟩
  fin_cases c_pb <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hv0 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 0))
        ((-(C.Ω_rot * r_star⁻¹)) • ((0 : ℝ), (0 : Vec3), (1 : ℝ))) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 0)) =
          fun s : ℝ => (t, sphereChart2 y φ, ψ - C.Ω_rot * r_star⁻¹ * s) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single, hq_eq]
      rw [hfn]
      have h3 : HasDerivAt (fun s : ℝ => ψ - C.Ω_rot * r_star⁻¹ * s)
          (-(C.Ω_rot * r_star⁻¹)) 0 := by
        have h0 := (hasDerivAt_const (0 : ℝ) ψ).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul (C.Ω_rot * r_star⁻¹))
        have heq3 : (0 : ℝ) - C.Ω_rot * r_star⁻¹ * 1 = -(C.Ω_rot * r_star⁻¹) := by ring
        rwa [heq3] at h0
      have hp := hpair3 (hasDerivAt_const (0 : ℝ) t)
        (hasDerivAt_const (0 : ℝ) (sphereChart2 y φ)) h3
      have heq_v0 : ((0 : ℝ), (0 : Vec3), -(C.Ω_rot * r_star⁻¹)) =
          (-(C.Ω_rot * r_star⁻¹)) • ((0 : ℝ), (0 : Vec3), (1 : ℝ)) := by
        ext <;> simp
      rwa [heq_v0] at hp
    rw [hpderiv_via_line 0 _ hv0, map_smul, smul_eq_mul, ← hW_on.2.2.1]
    have hCσ_sq : C.σ_side ^ 2 = 1 := C.hσ
    have hCσ_ne : C.σ_side ≠ 0 := by intro h0; rw [h0] at hCσ_sq; norm_num at hCσ_sq
    have hsq0 : (-(C.Ω_rot * r_star⁻¹) * W_i.ws t y φ ψ) ^ 2 =
        C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by
      dsimp [r_star]
      have hexp2 : Real.exp (-2 * t) = (Real.exp t)⁻¹ ^ 2 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hσi2 : (C.σ_side⁻¹) ^ 2 = 1 := by field_simp [hCσ_ne]; linarith
      rw [mul_inv, hexp2]
      calc (-(C.Ω_rot * (C.σ_side⁻¹ * (Real.exp t)⁻¹)) * W_i.ws t y φ ψ) ^ 2
          = (C.σ_side⁻¹) ^ 2 * (C.Ω_rot ^ 2 * (Real.exp t)⁻¹ ^ 2 * (W_i.ws t y φ ψ) ^ 2) := by ring
        _ = C.Ω_rot ^ 2 * (Real.exp t)⁻¹ ^ 2 * (W_i.ws t y φ ψ) ^ 2 := by rw [hσi2, one_mul]
    rw [hsq0]
    have hle1 : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 ≤
        1 * uncutoffVarWaveModeJet4D W_i t y φ ψ := by
      unfold uncutoffVarWaveModeJet4D
      linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ),
        sq_nonneg (W_i.wy_norm t y φ ψ), sq_nonneg (W_i.wp_norm t y φ ψ)]
    exact hle1.trans (mul_le_mul_of_nonneg_right hK1 hjet_nn)
  · have hv1 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 1))
        ((1 : ℝ), (0 : Vec3), (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 1)) =
          fun s : ℝ => (t + Real.log (1 + s), sphereChart2 y φ, ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single, hq_eq]
      rw [hfn]
      have h1 : HasDerivAt (fun s : ℝ => t + Real.log (1 + s)) 1 0 := by
        have hl : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have hlg0 : HasDerivAt Real.log (((1 : ℝ) + 0)⁻¹) ((1 : ℝ) + 0) :=
          Real.hasDerivAt_log (by norm_num)
        have hlg : HasDerivAt (fun s : ℝ => Real.log ((1 : ℝ) + s)) (((1 : ℝ) + 0)⁻¹ * 1) 0 :=
          hlg0.comp (0 : ℝ) hl
        have hlg' := hlg.const_add t
        have heq1 : ((1 : ℝ) + 0)⁻¹ * 1 = 1 := by norm_num
        rwa [heq1] at hlg'
      exact hpair3 h1 (hasDerivAt_const (0 : ℝ) (sphereChart2 y φ)) (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 1 _ hv1, ← hW_on.2.1]
    refine (waveProfile_wt_sq_le_jet W_i hb0 hΩ ht hy φ ψ).trans
      (mul_le_mul_of_nonneg_right ?_ hjet_nn)
    dsimp [K_jet, C_dt]; linarith
  · have hv2 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 2))
        ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 2)) =
          fun s : ℝ => (t, sphereGraphChart k σ_s (ξ₁ + s) ξ₂, ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single]
      rw [hfn]
      have hc : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s (ξ₁ + s) ξ₂)
          (sphereGraphDu1 k σ_s ξ₁ ξ₂) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => ξ₁ + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add ξ₁
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s u ξ₂)
            (sphereGraphDu1 k σ_s ξ₁ ξ₂) (ξ₁ + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s (by linarith)).1
        have hc0 := h0.scomp (0 : ℝ) hlin
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const (0 : ℝ) t) hc (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 2 _ hv2]
    have horth1 : @inner ℝ Vec3 _ (sphereChart2 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂) = 0 := by
      rw [← hq_eq]; exact (sphereGraphChart_orth_and_area k σ_s (by linarith)).1
    have hdec := vec3_tangent_decomp_sphereChart2 hy_c φ horth1
    set c_m := @inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)
    set c_a := @inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu1 k σ_s ξ₁ ξ₂)
    have hv_dec : ((0 : ℝ), sphereGraphDu1 k σ_s ξ₁ ξ₂, (0 : ℝ)) =
        c_m • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) +
        c_a • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
      rw [hdec]; ext <;> simp [c_m, c_a]
    rw [hv_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hW_on.2.2.2.1, ← hW_on.2.2.2.2]
    rcases (abs_inner_sphereTangent_sphereGraphDu_le hy_c φ k σ_s hξ).1 with ⟨hcm, hca⟩
    have hcm2 : c_m ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm 2).trans (by norm_num)
    have hca2 : c_a ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hca 2).trans (by norm_num)
    have hsq2 : (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2 ≤
        18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
      calc (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2
          ≤ 2 * ((c_m * W_i.wy_norm t y φ ψ) ^ 2 + (c_a * W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [sq_nonneg (c_m * W_i.wy_norm t y φ ψ - c_a * W_i.wp_norm t y φ ψ)]
        _ = 2 * (c_m ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 + c_a ^ 2 * (W_i.wp_norm t y φ ψ) ^ 2) := by
            ring
        _ ≤ 18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hcm2 (sq_nonneg (W_i.wy_norm t y φ ψ)),
              mul_le_mul_of_nonneg_right hca2 (sq_nonneg (W_i.wp_norm t y φ ψ))]
    refine hsq2.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hK18 hjet_nn))
    unfold uncutoffVarWaveModeJet4D
    have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
    linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ)]
  · have hv3 : HasDerivAt (fun s : ℝ => γ (z_base + s • basisVec4 3))
        ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) 0 := by
      have hfn : (fun s : ℝ => γ (z_base + s • basisVec4 3)) =
          fun s : ℝ => (t, sphereGraphChart k σ_s ξ₁ (ξ₂ + s), ψ) := by
        ext s <;> simp [γ, dilationWaveCurve4, z_base, mkVec4, basisVec4,
          EuclideanSpace.single]
      rw [hfn]
      have hc : HasDerivAt (fun s : ℝ => sphereGraphChart k σ_s ξ₁ (ξ₂ + s))
          (sphereGraphDu2 k σ_s ξ₁ ξ₂) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => ξ₂ + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add ξ₂
        have h0 : HasDerivAt (fun u : ℝ => sphereGraphChart k σ_s ξ₁ u)
            (sphereGraphDu2 k σ_s ξ₁ ξ₂) (ξ₂ + 0) := by
          rw [add_zero]; exact (hasDerivAt_sphereGraphChart k σ_s (by linarith)).2
        have hc0 := h0.scomp (0 : ℝ) hlin
        rwa [one_smul] at hc0
      exact hpair3 (hasDerivAt_const (0 : ℝ) t) hc (hasDerivAt_const (0 : ℝ) ψ)
    rw [hpderiv_via_line 3 _ hv3]
    have horth2 : @inner ℝ Vec3 _ (sphereChart2 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂) = 0 := by
      rw [← hq_eq]; exact (sphereGraphChart_orth_and_area k σ_s (by linarith)).2.1
    have hdec := vec3_tangent_decomp_sphereChart2 hy_c φ horth2
    set c_m := @inner ℝ Vec3 _ (sphereMeridianVec3 y φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)
    set c_a := @inner ℝ Vec3 _ (sphereAzimuthVec3 φ) (sphereGraphDu2 k σ_s ξ₁ ξ₂)
    have hv_dec : ((0 : ℝ), sphereGraphDu2 k σ_s ξ₁ ξ₂, (0 : ℝ)) =
        c_m • ((0 : ℝ), sphereMeridianVec3 y φ, (0 : ℝ)) +
        c_a • ((0 : ℝ), sphereAzimuthVec3 φ, (0 : ℝ)) := by
      rw [hdec]; ext <;> simp [c_m, c_a]
    rw [hv_dec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hW_on.2.2.2.1, ← hW_on.2.2.2.2]
    rcases (abs_inner_sphereTangent_sphereGraphDu_le hy_c φ k σ_s hξ).2 with ⟨hcm, hca⟩
    have hcm2 : c_m ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcm 2).trans (by norm_num)
    have hca2 : c_a ^ 2 ≤ 9 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hca 2).trans (by norm_num)
    have hsq2 : (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2 ≤
        18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
      calc (c_m * W_i.wy_norm t y φ ψ + c_a * W_i.wp_norm t y φ ψ) ^ 2
          ≤ 2 * ((c_m * W_i.wy_norm t y φ ψ) ^ 2 + (c_a * W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [sq_nonneg (c_m * W_i.wy_norm t y φ ψ - c_a * W_i.wp_norm t y φ ψ)]
        _ = 2 * (c_m ^ 2 * (W_i.wy_norm t y φ ψ) ^ 2 + c_a ^ 2 * (W_i.wp_norm t y φ ψ) ^ 2) := by
            ring
        _ ≤ 18 * ((W_i.wy_norm t y φ ψ) ^ 2 + (W_i.wp_norm t y φ ψ) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hcm2 (sq_nonneg (W_i.wy_norm t y φ ψ)),
              mul_le_mul_of_nonneg_right hca2 (sq_nonneg (W_i.wp_norm t y φ ψ))]
    refine hsq2.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hK18 hjet_nn))
    unfold uncutoffVarWaveModeJet4D
    have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W_i.ws t y φ ψ) ^ 2 := by positivity
    linarith [sq_nonneg (W_i.w t y φ ψ), sq_nonneg (uncutoffVarWaveDt4D W_i t y φ ψ)]

private lemma pderiv4_sub_cl {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) (c : Fin 4) :
    pderiv4 c (fun w => f₁ w - f₂ w) z = pderiv4 c f₁ z - pderiv4 c f₂ z := by
  unfold pderiv4
  change fderiv ℝ (f₁ - f₂) z (basisVec4 c) = _
  rw [fderiv_sub hf₁ hf₂, _root_.sub_apply]

private lemma pderiv4_adapterPullback13_endomorphAct_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g : Sym2Field4} {a₀ C_chart : ℝ}
    (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    {E Ei : Matrix (Fin 4) (Fin 4) ℝ} (hE_mul : E * Ei = 1)
    (hJ_zb : jacobianMat4 Ξ z_base = E * sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (c_pb : Fin 4)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4,
      |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    (hRpb_bd : ∀ s r m n : Fin 4,
      |riemann4 (pullbackSym2_4 Ξ g) z_base s r m n| ≤ C_chart)
    (hdRpb_bd : ∀ s r m n : Fin 4,
      |covDeriv13_4 (pullbackSym2_4 Ξ g) (riemann4 (pullbackSym2_4 Ξ g))
        z_base c_pb s r m n| ≤ C_chart)
    {B : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ σ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B z σ ν) U)
    (A' B' C' F' : Fin 4) :
    |pderiv4 c_pb
      (adapterPullback13 a₀ k σ_s Ξ (endomorphAct13_4 B (riemann4 g)) A' B' C' F') z_base| ≤
    (131072 * C_chart ^ 8) *
      ((∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B (Ξ z_base)) P Q|) +
       (∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
         |tensorFrame12 E Ei (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) P C_i Q|)) := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei := by
    rw [hJ_zb]
    refine Matrix.inv_eq_right_inv ?_
    calc E * sphereGraphAdapterMat4 a₀ k σ_s z_base *
          ((sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ * Ei)
        = E * (sphereGraphAdapterMat4 a₀ k σ_s z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹) * Ei := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.mul_one, hE_mul]
  rcases (⟨_, rfl⟩ : ∃ S₀, S₀ =
    ∑ P : Fin 4, ∑ Q : Fin 4, |tensorFrame11 E Ei (B (Ξ z_base)) P Q|) with ⟨S₀, hS₀_def⟩
  rcases (⟨_, rfl⟩ : ∃ S₁, S₁ =
    ∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
      |tensorFrame12 E Ei (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) P C_i Q|) with
    ⟨S₁, hS₁_def⟩
  rw [← hS₀_def, ← hS₁_def]
  have hS0_nn : 0 ≤ S₀ := by
    rw [hS₀_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS1_nn : 0 ≤ S₁ := by
    rw [hS₁_def]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBpb_le : ∀ s l : Fin 4, |pullbackTensor11 Ξ B z_base s l| ≤ C_chart ^ 2 * S₀ := by
    intro s l
    have h1 : pullbackTensor11 Ξ B z_base s l =
        tensorFrame11 (sphereGraphAdapterMat4 a₀ k σ_s z_base)
          (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
          (fun P Q => tensorFrame11 E Ei (B (Ξ z_base)) P Q) s l := by
      unfold pullbackTensor11; rw [hJi_zb, hJ_zb, tensorFrame11_mul_eq]
    rw [h1, hS₀_def]
    exact abs_tensorFrame11_le_sum hCc_nn (fun a c => (hD_bd a c).1)
      (fun a c => (hD_bd a c).2.1) _ s l
  have hcovB_le : ∀ s l : Fin 4,
      |covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l| ≤
        C_chart ^ 3 * S₁ := by
    intro s l
    have hpb : covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l =
        ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ s σ *
            covDeriv11_4 g B (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν l :=
      covDeriv11_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hB hzb_box (hJ_det z_base hzb_box) c_pb s l
    have hrew : (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ s σ *
          covDeriv11_4 g B (Ξ z_base) α σ ν * jacobianMat4 Ξ z_base ν l) =
        tensorFrame12 (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
          (fun σ α ν => covDeriv11_4 g B (Ξ z_base) α σ ν) s c_pb l := by
      unfold tensorFrame12
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun ν _ => by ring
    rw [hpb, hrew, hJi_zb, hJ_zb, tensorFrame12_mul_eq, hS₁_def]
    exact abs_tensorFrame12_le_sum hCc_nn (fun i j => (hD_bd i j).1)
      (fun i j => (hD_bd i j).2.1) _ s c_pb l
  have hpd_Bpb : ∀ s l : Fin 4,
      |pderiv4 c_pb (fun w => pullbackTensor11 Ξ B w s l) z_base| ≤
        C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀ := by
    intro s l
    have hdef : pderiv4 c_pb (fun w => pullbackTensor11 Ξ B w s l) z_base =
        covDeriv11_4 (pullbackSym2_4 Ξ g) (pullbackTensor11 Ξ B) z_base c_pb s l -
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
            pullbackTensor11 Ξ B z_base lam l) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb l *
            pullbackTensor11 Ξ B z_base s lam) := by
      unfold covDeriv11_4; ring
    have heq_c : C_chart * (C_chart ^ 2 * S₀) = C_chart ^ 3 * S₀ := by ring
    have hs1 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
        pullbackTensor11 Ξ B z_base lam l| ≤ 4 * (C_chart ^ 3 * S₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd s c_pb lam) (hBpb_le lam l) (abs_nonneg _) hCc_nn
      rwa [heq_c] at p
    have hs2 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb l *
        pullbackTensor11 Ξ B z_base s lam| ≤ 4 * (C_chart ^ 3 * S₀) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb l) (hBpb_le s lam) (abs_nonneg _) hCc_nn
      rwa [heq_c] at p
    rw [hdef]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith [hcovB_le s l, hs1, hs2]
  have hpd_Rpb : ∀ s r m n : Fin 4,
      |pderiv4 c_pb (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base| ≤
        17 * C_chart ^ 2 := by
    intro s r m n
    have hdef : pderiv4 c_pb (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base =
        covDeriv13_4 (pullbackSym2_4 Ξ g) (riemann4 (pullbackSym2_4 Ξ g)) z_base c_pb s r m n -
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
            riemann4 (pullbackSym2_4 Ξ g) z_base lam r m n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb r *
            riemann4 (pullbackSym2_4 Ξ g) z_base s lam m n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb m *
            riemann4 (pullbackSym2_4 Ξ g) z_base s r lam n) +
          (∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb n *
            riemann4 (pullbackSym2_4 Ξ g) z_base s r m lam) := by
      unfold covDeriv13_4; ring
    have heq_c2 : C_chart * C_chart = C_chart ^ 2 := by ring
    have hs1 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base s c_pb lam *
        riemann4 (pullbackSym2_4 Ξ g) z_base lam r m n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd s c_pb lam) (hRpb_bd lam r m n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs2 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb r *
        riemann4 (pullbackSym2_4 Ξ g) z_base s lam m n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb r) (hRpb_bd s lam m n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs3 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb m *
        riemann4 (pullbackSym2_4 Ξ g) z_base s r lam n| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb m) (hRpb_bd s r lam n) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hs4 : |∑ lam : Fin 4, christoffel4 (pullbackSym2_4 Ξ g) z_base lam c_pb n *
        riemann4 (pullbackSym2_4 Ξ g) z_base s r m lam| ≤ 4 * C_chart ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 2) fun lam _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hΓ_bd lam c_pb n) (hRpb_bd s r m lam) (abs_nonneg _) hCc_nn
      rwa [heq_c2] at p
    have hC12 : C_chart ≤ C_chart ^ 2 := by nlinarith
    rw [hdef]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith [hdRpb_bd s r m n, hs1, hs2, hs3, hs4, hC12]
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    have hΓg := contDiffOn_christoffel4 hOpenU hg hdet_g
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s m r) n)).add
      (contDiffOn_sum_fin4 fun l =>
        ((hΓg s m l).mul (hΓg l n r)).sub ((hΓg s n l).mul (hΓg l m r)))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((contDiffOn_sum_fin4 fun l => (hB s l).mul (hR_sm l r m n)).sub
      (contDiffOn_sum_fin4 fun l => (hB l r).mul (hR_sm s l m n))).sub
      (contDiffOn_sum_fin4 fun l => (hB l m).mul (hR_sm s r l n))).sub
      (contDiffOn_sum_fin4 fun l => (hB l n).mul (hR_sm s r m l))
  have hRpb_eq : ∀ (s r m n : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      riemann4 (pullbackSym2_4 Ξ g) w s r m n =
        pullbackTensor13 Ξ (riemann4 g) w s r m n := by
    intro s r m n w hw
    have h1 := riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
      hg hSymm hdet_g hw (hJ_det w hw) s r m n
    rw [h1]; unfold pullbackTensor13 tensorFrame13
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hRpb_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) dilationBox4 :=
    fun s r m n =>
      (contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hR_sm s r m n).congr
        fun _ hw => hRpb_eq s r m n hw
  have hdBpb : ∀ s l : Fin 4,
      DifferentiableAt ℝ (fun w => pullbackTensor11 Ξ B w s l) z_base := fun s l =>
    ((contDiffOn_pullbackTensor11 hΞ_sm hΞ_maps hJ_det hB s l).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdRpb : ∀ s r m n : Fin 4,
      DifferentiableAt ℝ (fun w => riemann4 (pullbackSym2_4 Ξ g) w s r m n) z_base :=
    fun s r m n =>
      ((hRpb_sm s r m n).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hBRpb_eq : ∀ (e a b d : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d =
        endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d := by
    intro e a b d w hw
    have hend := endomorphAct13_4_pullback (J := jacobianMat4 Ξ w) (hJ_det w hw)
      (M_pb := pullbackTensor11 Ξ B) (M := B)
      (T_pb := riemann4 (pullbackSym2_4 Ξ g)) (T := riemann4 g)
      (z := w) (x := Ξ w)
      (fun _ _ => rfl)
      (fun s r m n => riemann4_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hw (hJ_det w hw) s r m n)
      e a b d
    exact hend.symm
  have hBRpb_le : ∀ e a b d : Fin 4,
      |pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d| ≤
        16 * C_chart ^ 3 * S₀ := by
    intro e a b d
    rw [hBRpb_eq e a b d hzb_box]
    unfold endomorphAct13_4
    have heq_br : (C_chart ^ 2 * S₀) * C_chart = C_chart ^ 3 * S₀ := by ring
    have hsum4 : ∀ (f1 : Fin 4 → ℝ) (f2 : Fin 4 → ℝ),
        (∀ l, |f1 l| ≤ C_chart ^ 2 * S₀) → (∀ l, |f2 l| ≤ C_chart) →
        |∑ l : Fin 4, f1 l * f2 l| ≤ 4 * (C_chart ^ 3 * S₀) := by
      intro f1 f2 hf1 hf2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 3 * S₀) fun l _ => ?_).trans
        (by simp)
      rw [abs_mul]
      have p := mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) (by positivity)
      rwa [heq_br] at p
    have s1 := hsum4 (fun l => pullbackTensor11 Ξ B z_base e l)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base l a b d)
      (fun l => hBpb_le e l) (fun l => hRpb_bd l a b d)
    have s2 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l a)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e l b d)
      (fun l => hBpb_le l a) (fun l => hRpb_bd e l b d)
    have s3 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l b)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e a l d)
      (fun l => hBpb_le l b) (fun l => hRpb_bd e a l d)
    have s4 := hsum4 (fun l => pullbackTensor11 Ξ B z_base l d)
      (fun l => riemann4 (pullbackSym2_4 Ξ g) z_base e a b l)
      (fun l => hBpb_le l d) (fun l => hRpb_bd e a b l)
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  have hpd_BRpb : ∀ e a b d : Fin 4,
      |pderiv4 c_pb
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base| ≤
        16 * C_chart ^ 4 * (S₁ + 25 * S₀) := by
    intro e a b d
    have hev : (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) =ᶠ[nhds z_base]
        (fun w => endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d) := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact hBRpb_eq e a b d hw
    have hp_eq : pderiv4 c_pb
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base =
        pderiv4 c_pb (fun w => endomorphAct13_4 (pullbackTensor11 Ξ B)
          (riemann4 (pullbackSym2_4 Ξ g)) w e a b d) z_base := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq]
    have heq_p1 : (C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀) * C_chart =
        C_chart ^ 4 * S₁ + 8 * C_chart ^ 4 * S₀ := by ring
    have heq_p2 : (C_chart ^ 2 * S₀) * (17 * C_chart ^ 2) = 17 * C_chart ^ 4 * S₀ := by ring
    have hsum_pd : ∀ (f1 f2 : Fin 4 → Vec4 → ℝ),
        (∀ l, DifferentiableAt ℝ (f1 l) z_base) →
        (∀ l, DifferentiableAt ℝ (f2 l) z_base) →
        (∀ l, |f1 l z_base| ≤ C_chart ^ 2 * S₀) →
        (∀ l, |pderiv4 c_pb (f1 l) z_base| ≤ C_chart ^ 3 * S₁ + 8 * C_chart ^ 3 * S₀) →
        (∀ l, |f2 l z_base| ≤ C_chart) →
        (∀ l, |pderiv4 c_pb (f2 l) z_base| ≤ 17 * C_chart ^ 2) →
        DifferentiableAt ℝ (fun w => ∑ l : Fin 4, f1 l w * f2 l w) z_base ∧
        |pderiv4 c_pb (fun w => ∑ l : Fin 4, f1 l w * f2 l w) z_base| ≤
          4 * C_chart ^ 4 * (S₁ + 25 * S₀) := by
      intro f1 f2 hdf1 hdf2 hf1 hpf1 hf2 hpf2
      refine ⟨DifferentiableAt.fun_sum fun l _ => (hdf1 l).fun_mul (hdf2 l), ?_⟩
      rw [pderiv4_sum_cl Finset.univ (fun l _ => (hdf1 l).fun_mul (hdf2 l)) c_pb]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 4 * (S₁ + 25 * S₀)) fun l _ => ?_).trans
        (by simp; linarith)
      rw [pderiv4_mul_cl (hdf1 l) (hdf2 l) c_pb]
      have q1 : |pderiv4 c_pb (f1 l) z_base * f2 l z_base| ≤
          C_chart ^ 4 * S₁ + 8 * C_chart ^ 4 * S₀ := by
        rw [abs_mul]
        have p := mul_le_mul (hpf1 l) (hf2 l) (abs_nonneg _) (by positivity)
        rwa [heq_p1] at p
      have q2 : |f1 l z_base * pderiv4 c_pb (f2 l) z_base| ≤ 17 * C_chart ^ 4 * S₀ := by
        rw [abs_mul]
        have p := mul_le_mul (hf1 l) (hpf2 l) (abs_nonneg _) (by positivity)
        rwa [heq_p2] at p
      refine (abs_add_le _ _).trans ?_
      linarith
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w e l)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w l a b d)
        (fun l => hdBpb e l) (fun l => hdRpb l a b d)
        (fun l => hBpb_le e l) (fun l => hpd_Bpb e l)
        (fun l => hRpb_bd l a b d) (fun l => hpd_Rpb l a b d) with ⟨hd1, hb1⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l a)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e l b d)
        (fun l => hdBpb l a) (fun l => hdRpb e l b d)
        (fun l => hBpb_le l a) (fun l => hpd_Bpb l a)
        (fun l => hRpb_bd e l b d) (fun l => hpd_Rpb e l b d) with ⟨hd2, hb2⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l b)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e a l d)
        (fun l => hdBpb l b) (fun l => hdRpb e a l d)
        (fun l => hBpb_le l b) (fun l => hpd_Bpb l b)
        (fun l => hRpb_bd e a l d) (fun l => hpd_Rpb e a l d) with ⟨hd3, hb3⟩
    rcases hsum_pd (fun l w => pullbackTensor11 Ξ B w l d)
        (fun l w => riemann4 (pullbackSym2_4 Ξ g) w e a b l)
        (fun l => hdBpb l d) (fun l => hdRpb e a b l)
        (fun l => hBpb_le l d) (fun l => hpd_Bpb l d)
        (fun l => hRpb_bd e a b l) (fun l => hpd_Rpb e a b l) with ⟨hd4, hb4⟩
    unfold endomorphAct13_4
    rw [pderiv4_sub_cl ((hd1.fun_sub hd2).fun_sub hd3) hd4 c_pb,
      pderiv4_sub_cl (hd1.fun_sub hd2) hd3 c_pb,
      pderiv4_sub_cl hd1 hd2 c_pb]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
    linarith
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hdD : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base := fun i j =>
    ((hD_sm i j).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base := fun i j =>
    ((hDi_sm i j).contDiffAt
      (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdBR : ∀ e a b d : Fin 4,
      DifferentiableAt ℝ
        (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base :=
    fun e a b d =>
      ((contDiffOn_pullbackTensor13 hΞ_sm hΞ_maps hJ_det hBR_sm e a b d).contDiffAt
        (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  unfold adapterPullback13 tensorFrame13
  rw [pderiv4_sum_cl Finset.univ
    (fun e _ => DifferentiableAt.fun_sum fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        DifferentiableAt.fun_sum fun d _ =>
          ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul (hdDi b C')).fun_mul
            (hdDi d F')) c_pb]
  have heq4 : (((C_chart * (16 * C_chart ^ 3 * S₀)) * C_chart) * C_chart) * C_chart =
      16 * C_chart ^ 7 * S₀ := by ring
  have heq_pd3 :
      (((C_chart * (16 * C_chart ^ 4 * (S₁ + 25 * S₀))) * C_chart) * C_chart) * C_chart =
      16 * C_chart ^ 8 * (S₁ + 25 * S₀) := by ring
  calc |∑ e : Fin 4, pderiv4 c_pb (fun w => ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          sphereGraphAdapterMat4 a₀ k σ_s w A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F') z_base|
      ≤ ∑ _e : Fin 4, ∑ _a : Fin 4, ∑ _b : Fin 4, ∑ _d : Fin 4,
          (4 * (16 * C_chart ^ 7 * S₀) + 16 * C_chart ^ 8 * (S₁ + 25 * S₀)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            DifferentiableAt.fun_sum fun d _ =>
              ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
                (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun b _ => DifferentiableAt.fun_sum fun d _ =>
            ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
              (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [pderiv4_sum_cl Finset.univ
          (fun d _ =>
            ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul
              (hdDi b C')).fun_mul (hdDi d F')) c_pb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [pderiv4_mul_cl
              ((((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')).fun_mul (hdDi b C'))
              (hdDi d F') c_pb,
          pderiv4_mul_cl (((hdD A' e).fun_mul (hdBR e a b d)).fun_mul (hdDi a B')) (hdDi b C') c_pb,
          pderiv4_mul_cl ((hdD A' e).fun_mul (hdBR e a b d)) (hdDi a B') c_pb,
          pderiv4_mul_cl (hdD A' e) (hdBR e a b d) c_pb]
        have t1 : |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w A' e) z_base *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).2.2.1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t2 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pderiv4 c_pb
              (fun w => pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) w e a b d) z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤
            16 * C_chart ^ 8 * (S₁ + 25 * S₀) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hpd_BRpb e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq_pd3] at p4
        have t3 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a B') z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.2.2 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t4 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ b C') z_base *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ d F'| ≤ 16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.2.2 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.1 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        have t5 : |sphereGraphAdapterMat4 a₀ k σ_s z_base A' e *
            pullbackTensor13 Ξ (endomorphAct13_4 B (riemann4 g)) z_base e a b d *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a B' *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ b C' *
            pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ d F') z_base| ≤
            16 * C_chart ^ 7 * S₀ := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have p1 := mul_le_mul (hD_bd A' e).1 (hBRpb_le e a b d) (abs_nonneg _) hCc_nn
          have p2 := mul_le_mul p1 (hD_bd a B').2.1 (abs_nonneg _) (by positivity)
          have p3 := mul_le_mul p2 (hD_bd b C').2.1 (abs_nonneg _) (by positivity)
          have p4 := mul_le_mul p3 (hD_bd d F').2.2.2 (abs_nonneg _) (by positivity)
          rwa [heq4] at p4
        iterate 6 rw [add_mul]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
        linarith
    _ ≤ (131072 * C_chart ^ 8) * (S₀ + S₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        have hC78 : C_chart ^ 7 ≤ C_chart ^ 8 := pow_le_pow_right₀ hCc (by omega)
        have hsub : 0 ≤ (131072 * C_chart ^ 8) * (S₀ + S₁) -
            4 * (4 * (4 * (4 * (4 * (16 * C_chart ^ 7 * S₀) +
              16 * C_chart ^ 8 * (S₁ + 25 * S₀))))) := by
          rw [show (131072 * C_chart ^ 8) * (S₀ + S₁) -
              4 * (4 * (4 * (4 * (4 * (16 * C_chart ^ 7 * S₀) +
                16 * C_chart ^ 8 * (S₁ + 25 * S₀))))) =
            16384 * (C_chart ^ 8 - C_chart ^ 7) * S₀ +
            12288 * C_chart ^ 8 * S₀ +
            126976 * C_chart ^ 8 * S₁ by ring]
          have h1 : 0 ≤ C_chart ^ 8 - C_chart ^ 7 := by linarith
          positivity
        linarith

private lemma sq_sum_univ_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ i : ι, (∑ j : ι, (f i - f j) ^ 2) =
      (Fintype.card ι : ℝ) * (f i) ^ 2 - (2 * f i) * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
    intro i
    trans (∑ j : ι, ((f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2))
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hexp : (∑ i : ι, ∑ j : ι, (f i - f j) ^ 2) =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
    have h2 : (∑ i : ι, 2 * f i) = 2 * ∑ i : ι, f i := (Finset.mul_sum _ _ _).symm
    rw [h2]; ring
  linarith

/-- Boosted phase-frame covariant derivative component `(∇ W_IK)_E(r, q, ψ)_{F_i A B C_i D_i}`. -/
def covWeylPhase4 (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (r : ℝ) (q : Vec3) (ψ : ℝ) (F_i A B C_i D_i : Fin 4) : ℝ :=
  let E := collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let Ei := collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ
  let x := Ψ₀ r (rotZ3 ψ q)
  ∑ α : Fin 4, E α F_i *
    tensorFrame13 E Ei
      (fun σ ρ μ ν => covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) x α σ ρ μ ν)
      A B C_i D_i

private lemma covFrame13_eq_adapter_contract
    (J Ji E Ei D Di : Matrix (Fin 4) (Fin 4) ℝ)
    (hDDi : D * Di = 1) (hJ : J = E * D) (hJi : Ji = Di * Ei)
    (T_cov : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F_i A B C_i D_i : Fin 4) :
    (∑ α : Fin 4, E α F_i *
      tensorFrame13 E Ei (fun σ ρ μ ν => T_cov α σ ρ μ ν) A B C_i D_i) =
    ∑ c_pb : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * J ν d) *
        Di a B * Di b C_i * Di d D_i := by
  have hJDi : ∀ α m : Fin 4, (∑ c : Fin 4, J α c * Di c m) = E α m := fun α m => by
    change (J * Di) α m = E α m
    rw [hJ, Matrix.mul_assoc, hDDi, Matrix.mul_one]
  have hDJi : ∀ m σ : Fin 4, (∑ e : Fin 4, D m e * Ji e σ) = Ei m σ := fun m σ => by
    change (D * Ji) m σ = Ei m σ
    rw [hJi, ← Matrix.mul_assoc, hDDi, Matrix.one_mul]
  -- Contract RHS index-by-index: d, b, a, e, c_pb
  have step_d : ∀ c_pb e a b : Fin 4,
      (∑ d : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * J ν d) *
          Di a B * Di b C_i * Di d D_i) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * E ν D_i) *
        Di a B * Di b C_i := by
    intro c_pb e a b
    simp_rw [← hJDi _ D_i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun d _ => by ring
  have step_b : ∀ c_pb e a : Fin 4,
      (∑ b : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * J μ b * E ν D_i) *
          Di a B * Di b C_i) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * E μ C_i * E ν D_i) *
        Di a B := by
    intro c_pb e a
    simp_rw [← hJDi _ C_i]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun b _ => by ring
  have step_a : ∀ c_pb e : Fin 4,
      (∑ a : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * J ρ a * E μ C_i * E ν D_i) *
          Di a B) =
      Di c_pb F_i * D A e *
        (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          J α c_pb * Ji e σ * T_cov α σ ρ μ ν * E ρ B * E μ C_i * E ν D_i) := by
    intro c_pb e
    simp_rw [← hJDi _ B]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => by ring
  have step_e : ∀ c_pb : Fin 4,
      (∑ e : Fin 4,
        Di c_pb F_i * D A e *
          (∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            J α c_pb * Ji e σ * T_cov α σ ρ μ ν * E ρ B * E μ C_i * E ν D_i)) =
      Di c_pb F_i *
        (∑ α : Fin 4, J α c_pb *
          tensorFrame13 E Ei (fun σ ρ μ ν => T_cov α σ ρ μ ν) A B C_i D_i) := by
    intro c_pb
    unfold tensorFrame13
    simp_rw [← hDJi A]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun e _ => by ring
  simp_rw [step_d, step_b, step_a, step_e, ← hJDi _ F_i]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c_pb _ => by ring

private lemma covWeylPhase4_le_pullback_sum
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4}
    {Ψ₀ : ℝ → Vec3 → Vec4}
    {Ω_rot a₀ C_chart r ψ : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    {q : Vec3} (k : Fin 3) (σ_s : Bool)
    {Ξ : Vec4 → Vec4}
    (hΞ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4)
    (hΞ_maps : MapsTo Ξ dilationBox4 U)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hJ_det : ∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0)
    {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hΞ_zb : Ξ z_base = Ψ₀ r (rotZ3 ψ q))
    (hE_mul : collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
      collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ = 1)
    (hJ_zb : jacobianMat4 Ξ z_base =
      collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
        sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (hD_bd : ∀ a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart)
    (F_i A B C_i D_i : Fin 4) :
    |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r q ψ F_i A B C_i D_i| ≤
      C_chart ^ 5 *
        ∑ c_pb : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          |covDeriv13_4 (pullbackSym2_4 Ξ g)
            (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d| := by
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hCc_nn : 0 ≤ C_chart := by linarith
  have hD_det := sphereGraphAdapterMat4_det_ne_zero ha₀ k σ_s hzb_box
  have hDDi : sphereGraphAdapterMat4 a₀ k σ_s z_base *
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD_det)
  have hJi_zb : (jacobianMat4 Ξ z_base)⁻¹ =
      (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ *
        collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by
    rw [hJ_zb]
    refine Matrix.inv_eq_right_inv ?_
    calc collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
          sphereGraphAdapterMat4 a₀ k σ_s z_base *
          ((sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ *
            collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
        = collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ *
            (sphereGraphAdapterMat4 a₀ k σ_s z_base *
              (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹) *
            collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDi, Matrix.mul_one, hE_mul]
  have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
  have hpb : ∀ c_pb e a b d : Fin 4,
      covDeriv13_4 (pullbackSym2_4 Ξ g)
        (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d =
      ∑ α : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        jacobianMat4 Ξ z_base α c_pb * (jacobianMat4 Ξ z_base)⁻¹ e σ *
          covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) (Ξ z_base) α σ ρ μ ν *
          jacobianMat4 Ξ z_base ρ a * jacobianMat4 Ξ z_base μ b * jacobianMat4 Ξ z_base ν d :=
    fun c_pb e a b d =>
      covDeriv13_pullbackSym2_4_eq isOpen_dilationBox4 hOpenU hΞ_sm hΞ_maps
        hg hSymm hdet_g hW_sm hzb_box (hJ_det z_base hzb_box) c_pb e a b d
  unfold covWeylPhase4
  dsimp only
  rw [← hΞ_zb, covFrame13_eq_adapter_contract
    (jacobianMat4 Ξ z_base) (jacobianMat4 Ξ z_base)⁻¹
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q ψ)
    (sphereGraphAdapterMat4 a₀ k σ_s z_base)
    (sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹
    hDDi hJ_zb hJi_zb]
  simp_rw [← hpb]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c_pb _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rcases (⟨_, rfl⟩ : ∃ X, X = |covDeriv13_4 (pullbackSym2_4 Ξ g)
    (pullbackTensor13 Ξ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e a b d|) with ⟨X, hX⟩
  have hX_nn : 0 ≤ X := by rw [hX]; exact abs_nonneg _
  have heq5 : (((((C_chart * C_chart) * X) * C_chart) * C_chart) * C_chart) =
      C_chart ^ 5 * X := by ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, ← hX]
  have p1 := mul_le_mul (hD_bd c_pb F_i).2 (hD_bd A e).1 (abs_nonneg _) hCc_nn
  have p2 := mul_le_mul_of_nonneg_right p1 hX_nn
  have p3 := mul_le_mul p2 (hD_bd a B).2 (abs_nonneg _) (by positivity)
  have p4 := mul_le_mul p3 (hD_bd b C_i).2 (abs_nonneg _) (by positivity)
  have p5 := mul_le_mul p4 (hD_bd d D_i).2 (abs_nonneg _) (by positivity)
  rwa [heq5] at p5

private noncomputable def collarBRDom4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot σ_side : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (idx : WaveIdx4) (p : DomVec3Phase) : ℝ :=
  let r := σ_side * Real.exp p.1
  let q := unitSphereProj3 p.2.1
  tensorFrame13
    (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r q p.2.2)
    (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r q p.2.2)
    (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (Ψ₀ r (rotZ3 p.2.2 q)))
    idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

private lemma contDiffOn_collarBRDom4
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
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (idx : WaveIdx4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx)
      (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))) := by
  have hB_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).1
  have hΓ_sm := contDiffOn_christoffel4 hOpenU hg hdet_g
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (contDiffOn_sum_fin4 fun l =>
        ((hΓ_sm s m l).mul (hΓ_sm l n r)).sub ((hΓ_sm s n l).mul (hΓ_sm l m r)))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((contDiffOn_sum_fin4 fun l => (hB_sm s l).mul (hR_sm l r m n)).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l r).mul (hR_sm s l m n))).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l m).mul (hR_sm s r l n))).sub
      (contDiffOn_sum_fin4 fun l => (hB_sm l n).mul (hR_sm s r m l))
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with
    ⟨_, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
  unfold collarBRDom4 tensorFrame13
  refine contDiffOn_sum_fin4 fun σ => contDiffOn_sum_fin4 fun ρ =>
    contDiffOn_sum_fin4 fun μ => contDiffOn_sum_fin4 fun ν => ?_
  exact (((((hEi_sm idx.1 σ).mul ((hBR_sm σ ρ μ ν).comp hxMap_sm hxMap_maps)).mul
    (hE_sm ρ idx.2.1)).mul (hE_sm μ idx.2.2.1)).mul (hE_sm ν idx.2.2.2)).congr fun _ _ => by
    simp only [Function.comp_apply]

private noncomputable def collarAvgBRBox4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot σ_side t : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (k : Fin 3) (σ_s : Bool) (idx : WaveIdx4) (w : Vec4) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx
      (t + Real.log (w 1), sphereGraphChart k σ_s (w 2) (w 3), θ)

private lemma pderiv4_avgBR_on_dilationBaseSlice_le
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg C_chart b b_ext t : ℝ}
    (hσ : σ_side ^ 2 = 1) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hCc : 1 ≤ C_chart) (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (ht : t ≤ b) (hr_le3 : Real.exp t ≤ r_reg / 3)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hL₀_T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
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
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (k : Fin 3) (σ_s : Bool) {z_base : Vec4} (hzb : z_base ∈ dilationBaseSlice4)
    (hChart_θ : ∀ θ : ℝ,
      let r_star := σ_side * Real.exp t
      let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star
      let g_pb := pullbackSym2_4 Ξ g
      let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
      MapsTo Ξ dilationBox4 U ∧
      (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
      Ξ z_base = Ψ₀ r_star (rotZ3 θ q) ∧
      jacobianMat4 Ξ z_base =
        collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q θ *
          sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
      (∀ c_pb a b : Fin 4,
        |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
        |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
        |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
        |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
      (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
      (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
      (∀ c_pb s r m n : Fin 4,
        |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (idx : WaveIdx4) :
    let r_star := σ_side * Real.exp t
    let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
    let S_B : ℝ → ℝ := fun θ =>
      (∑ P : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) +
      (∑ P : Fin 4, ∑ C_i : Fin 4, ∑ Q : Fin 4,
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_i, P, Q))) r_star q θ|)
    DifferentiableAt ℝ (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base ∧
    ∀ c_pb : Fin 4,
      |pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base| ≤
        (131072 * C_chart ^ 8) * circleAvg S_B := by
  intro r_star q S_B
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hr_le : |r_star| ≤ r_reg / 3 := by rwa [hr_abs]
  have hq_S2 : q ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hzb.2.2])
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  have hr_reg_pos : 0 < r_reg := by
    have h1 : 0 < Real.exp t := Real.exp_pos t
    linarith
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (by rw [hr_abs]; linarith)
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  have hBR_dom_sm := contDiffOn_collarBRDom4 hOpenU hO_sub hS2_O hσ hr_lt hb_reg
    hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm idx
  let ψMap : Vec4 × ℝ → DomVec3Phase := fun wθ =>
    (t + Real.log (wθ.1 1), sphereGraphChart k σ_s (wθ.1 2) (wθ.1 3), wθ.2)
  let OpenP : Set (Vec4 × ℝ) := dilationBox4 ×ˢ Ioo ((0 : ℝ) - 1) (2 * Real.pi + 1)
  have hOpenP : IsOpen OpenP := isOpen_dilationBox4.prod isOpen_Ioo
  have hψMap_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψMap OpenP := by
    rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext 0 0 1 k σ_s with ⟨hγ0_sm, _⟩
    have h12 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun wθ : Vec4 × ℝ =>
          (t + Real.log (wθ.1 1), sphereGraphChart k σ_s (wθ.1 2) (wθ.1 3))) OpenP := by
      have hpr : ContDiff ℝ (⊤ : ℕ∞) (fun p : DomVec3Phase => (p.1, p.2.1)) :=
        contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      exact (hpr.comp_contDiffOn hγ0_sm).comp contDiff_fst.contDiffOn fun wθ hwθ => hwθ.1
    exact (contDiff_fst.comp_contDiffOn h12).prodMk
      ((contDiff_snd.comp_contDiffOn h12).prodMk contDiff_snd.contDiffOn)
  let F_BR : Vec4 × ℝ → ℝ := collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx ∘ ψMap
  have hψMap_maps : MapsTo ψMap OpenP Dom := by
    rcases contDiffOn_dilationWaveCurve4_and_maps ht hb_ext 0 0 1 k σ_s with ⟨_, hγ0_maps⟩
    intro wθ hwθ
    have hm := hγ0_maps hwθ.1
    exact ⟨hm.1, hm.2.1, trivial⟩
  have hF_C1 : ContDiffOn ℝ 1 F_BR OpenP :=
    (hBR_dom_sm.of_le (by simp)).comp (hψMap_sm.of_le (by simp)) hψMap_maps
  rcases exists_dual_span_vec4 with ⟨e_v4, proj_v4, hSpan_v4⟩
  rcases hasFDerivAt_intervalIntegral_of_span e_v4 proj_v4 hSpan_v4 isOpen_dilationBox4
    Real.two_pi_pos.le hF_C1 hzb_box with ⟨hInt_fd, hInt_apply⟩
  have hAvg_fd : HasFDerivAt
      (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx)
      ((1 / (2 * Real.pi)) • fderiv ℝ (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), F_BR (w, θ)) z_base)
      z_base := by
    have h0 := hInt_fd.const_mul (1 / (2 * Real.pi))
    rwa [← hInt_fd.fderiv] at h0
  have hB_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).1
  have hSB_cont : Continuous S_B := by
    rcases (collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O hσ hr_lt hb_reg
      hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm) with ⟨_, _, hFU_sm, _⟩
    have hmap : Continuous (fun θ : ℝ => (t, q, θ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_dom : ∀ θ : ℝ, (t, q, θ) ∈ Dom := fun θ =>
      ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
    have hraw_cont : ∀ tidx : TransportIdx4,
        Continuous (fun θ : ℝ =>
          |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ|) := by
      intro tidx
      have hc := (hFU_sm (transportIdxEquiv tidx)).continuousOn.comp_continuous hmap hpt_dom
      refine continuous_abs.comp (hc.congr fun θ => ?_)
      dsimp only [Function.comp_apply, collarTransportProfile4, r_star]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    dsimp only [S_B]
    exact (continuous_finsetSum Finset.univ fun P _ =>
      continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inl (P, Q))).add
      (continuous_finsetSum Finset.univ fun P _ =>
        continuous_finsetSum Finset.univ fun C_i _ =>
          continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inr (Sum.inl (C_i, P, Q))))
  refine ⟨hAvg_fd.differentiableAt, fun c_pb => ?_⟩
  have hpd_eq : pderiv4 c_pb
      (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx) z_base =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0) := by
    unfold pderiv4
    rw [hAvg_fd.fderiv, _root_.smul_apply, smul_eq_mul, hInt_apply (basisVec4 c_pb)]
  rw [hpd_eq]
  have hpt_θ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)‖ ≤ (131072 * C_chart ^ 8) * S_B θ := by
    intro θ hθ
    rw [Real.norm_eq_abs]
    have hpθ_mem : (z_base, θ) ∈ OpenP :=
      ⟨hzb_box, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    have hFd_θ : DifferentiableAt ℝ F_BR (z_base, θ) :=
      (hF_C1.contDiffAt (hOpenP.mem_nhds hpθ_mem)).differentiableAt one_ne_zero
    have hline_θ : HasDerivAt (fun s : ℝ => (z_base + s • basisVec4 c_pb, θ))
        (basisVec4 c_pb, (0 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
        rwa [one_smul] at h0
      have hp := (h1.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) θ).hasFDerivAt).hasDerivAt
      have heq : (((ContinuousLinearMap.toSpanSingleton ℝ (basisVec4 c_pb)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) 1) = (basisVec4 c_pb, (0 : ℝ)) := by
        ext <;> simp
      rwa [heq] at hp
    have hz0 : (z_base + (0 : ℝ) • basisVec4 c_pb, θ) = (z_base, θ) := by simp
    have hf_at : HasFDerivAt F_BR (fderiv ℝ F_BR (z_base, θ))
        (z_base + (0 : ℝ) • basisVec4 c_pb, θ) := by
      rw [hz0]; exact hFd_θ.hasFDerivAt
    have hd_F : HasDerivAt (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 c_pb, θ))
        (fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf_at hline_θ
    have hSB_nn : 0 ≤ S_B θ := by
      dsimp only [S_B]
      refine add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
    by_cases hc0 : c_pb = 0
    · subst hc0
      have hconst : (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 0, θ)) =
          fun _ => F_BR (z_base, θ) := by
        ext s
        dsimp only [Function.comp_apply, F_BR, ψMap]
        simp [basisVec4, EuclideanSpace.single]
      have hd0 : HasDerivAt (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 0, θ)) 0 0 := by
        rw [hconst]; exact hasDerivAt_const (0 : ℝ) (F_BR (z_base, θ))
      rw [hd_F.unique hd0, abs_zero]
      positivity
    · rcases hChart_θ θ with
        ⟨hΞ_sm, hΞ_maps, hJ_det, hΞ_zb, hJ_zb, hD_bd, hΓ_bd, hRpb_bd, hdRpb_bd⟩
      let Ξ_θ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s θ r_star
      let AP := adapterPullback13 a₀ k σ_s Ξ_θ
        (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g))
        idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
      have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
        have hΓg := contDiffOn_christoffel4 hOpenU hg hdet_g
        intro s r m n; unfold riemann4
        exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s n r) m).sub
          (contDiffOn_pderiv4_of_isOpen hOpenU (hΓg s m r) n)).add
          (contDiffOn_sum_fin4 fun l =>
            ((hΓg s m l).mul (hΓg l n r)).sub ((hΓg s n l).mul (hΓg l m r)))
      have hBR_U_sm : ∀ s r m n : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun z => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z s r m n) U := by
        intro s r m n; unfold endomorphAct13_4
        exact (((contDiffOn_sum_fin4 fun l => (hB_sm s l).mul (hR_sm l r m n)).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l r).mul (hR_sm s l m n))).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l m).mul (hR_sm s r l n))).sub
          (contDiffOn_sum_fin4 fun l => (hB_sm l n).mul (hR_sm s r m l))
      have hAP_d : DifferentiableAt ℝ AP z_base :=
        ((contDiffOn_adapterPullback13 ha₀ k σ_s hΞ_sm hΞ_maps hJ_det hBR_U_sm
          idx.1 idx.2.1 idx.2.2.1 idx.2.2.2).contDiffAt
          (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
      have hline_w : HasDerivAt (fun s : ℝ => z_base + s • basisVec4 c_pb) (basisVec4 c_pb) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 c_pb)).const_add z_base
        rwa [one_smul] at h0
      have hz0_w : z_base + (0 : ℝ) • basisVec4 c_pb = z_base := by simp
      have hAP_at : HasFDerivAt AP (fderiv ℝ AP z_base) (z_base + (0 : ℝ) • basisVec4 c_pb) := by
        rw [hz0_w]; exact hAP_d.hasFDerivAt
      have hd_AP : HasDerivAt (AP ∘ fun s : ℝ => z_base + s • basisVec4 c_pb)
          (pderiv4 c_pb AP z_base) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hAP_at hline_w
      have hev_eq : (F_BR ∘ fun s : ℝ => (z_base + s • basisVec4 c_pb, θ)) =ᶠ[nhds (0 : ℝ)]
          (AP ∘ fun s : ℝ => z_base + s • basisVec4 c_pb) := by
        have hcont_line : Continuous (fun s : ℝ => z_base + s • basisVec4 c_pb) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hopen_s : IsOpen {s : ℝ | z_base + s • basisVec4 c_pb ∈ dilationBox4} :=
          isOpen_dilationBox4.preimage hcont_line
        have h0_mem : (0 : ℝ) ∈ {s : ℝ | z_base + s • basisVec4 c_pb ∈ dilationBox4} := by
          change z_base + (0 : ℝ) • basisVec4 c_pb ∈ dilationBox4
          rwa [hz0_w]
        filter_upwards [hopen_s.mem_nhds h0_mem] with s hs
        set w_s := z_base + s • basisVec4 c_pb
        have hws_box : w_s ∈ dilationBox4 := hs
        have hws0 : w_s 0 = 0 := by
          change z_base 0 + s * basisVec4 c_pb 0 = 0
          rw [hzb.1, zero_add]
          have hb0 : basisVec4 c_pb 0 = 0 := by
            simp [basisVec4, EuclideanSpace.single, Ne.symm hc0]
          rw [hb0, mul_zero]
        rcases boostDilation_z0_zero_frame_eq hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
          ha₀ hr₀ hr_lt hL₀_sm hL₀_T hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen
          hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ hΓ_nhek
          hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M k σ_s θ hr_ne hr_le hws_box hws0 with
          ⟨hΞ_ws, hJ_ws, hJi_ws⟩
        have hap_eq := (adapterPullback_eq_phaseFrame_of_fact ha₀ k σ_s hws_box hJ_ws hJi_ws).2.2
          (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g))
          idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
        change F_BR (w_s, θ) = AP w_s
        dsimp only [AP]
        rw [hap_eq, hΞ_ws]
        dsimp only [F_BR, Function.comp_apply, ψMap, collarBRDom4]
        have hw1_pos : 0 < w_s 1 := by linarith [hws_box.2.1.1]
        have hr_eq : σ_side * Real.exp (t + Real.log (w_s 1)) = r_star * w_s 1 := by
          rw [Real.exp_add, Real.exp_log hw1_pos]; dsimp [r_star]; ring
        have hqs_S2 : sphereGraphChart k σ_s (w_s 2) (w_s 3) ∈ unitSphere2 :=
          sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hws_box.2.2])
        rw [hr_eq, unitSphereProj3_eq_self hqs_S2]
      have hderiv_eq : fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0) = pderiv4 c_pb AP z_base :=
        hd_F.unique (hd_AP.congr_of_eventuallyEq hev_eq)
      rw [hderiv_eq]
      have hmulE := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
        (Ψ₀ := Ψ₀) θ hr_ne hq_nsq (hdet_M r_star hr_reg_mem _ (hrot_O θ (hS2_O hq_S2)))).1
      have hbd := pderiv4_adapterPullback13_endomorphAct_le hOpenU ha₀ hCc k σ_s
        hΞ_sm hΞ_maps hg hSymm hdet_g hJ_det hzb hmulE hJ_zb c_pb (hD_bd c_pb)
        hΓ_bd hRpb_bd (hdRpb_bd c_pb) hB_sm idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
      rwa [hΞ_zb] at hbd
  have hcont_dθ : ContinuousOn
      (fun θ : ℝ => ‖fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)‖)
      (Icc (0 : ℝ) (2 * Real.pi)) := by
    let ev_c : ((Vec4 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (basisVec4 c_pb, 0)
    have hc1 := ev_c.continuous.comp_continuousOn
      (hF_C1.continuousOn_fderiv_of_isOpen hOpenP le_rfl)
    exact continuous_norm.comp_continuousOn
      (hc1.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ => ⟨hzb_box, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩)
  have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((131072 * C_chart ^ 8) * S_B θ) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_dθ.intervalIntegrable_of_Icc Real.two_pi_pos.le)
      ((continuous_const.mul hSB_cont).intervalIntegrable 0 (2 * Real.pi))
      hpt_θ
  rw [intervalIntegral.integral_const_mul] at hint_le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) *
        |∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F_BR (z_base, θ) (basisVec4 c_pb, 0)|
      ≤ (1 / (2 * Real.pi)) * ((131072 * C_chart ^ 8) * ∫ θ in (0 : ℝ)..(2 * Real.pi), S_B θ) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (131072 * C_chart ^ 8) * circleAvg S_B := by unfold circleAvg; ring

private noncomputable def collarWeylBox4
    (g : Sym2Field4) (T Z L₀ : VecField4) (A_aux : Sym2Field4)
    (Ω_rot r_star ψ : ℝ) (Ψ₀ : ℝ → Vec3 → Vec4)
    (k : Fin 3) (σ_s : Bool) (idx : WaveIdx4) (w : Vec4) : ℝ :=
  collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx
    (r_star * w 1) (sphereGraphChart k σ_s (w 2) (w 3))
    (ψ - Ω_rot * r_star⁻¹ * w 0)

private lemma sq_add2_le_cl (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add3_le_cl (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma covDeriv13_pullback_le_of_adapter_frame
    {g : Sym2Field4} {a₀ C_chart : ℝ} (ha₀ : 0 < a₀) (hCc : 1 ≤ C_chart)
    (k : Fin 3) (σ_s : Bool) {Ξ : Vec4 → Vec4} {z_base : Vec4}
    (hzb_box : z_base ∈ dilationBox4)
    {R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : WaveIdx4 → Vec4 → ℝ}
    (hpb_eq : ∀ (e' a' b' d' : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
      pullbackTensor13 Ξ R w e' a' b' d' =
        tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w) (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d')
    (hdH_all : ∀ idx' : WaveIdx4, DifferentiableAt ℝ (H idx') z_base)
    (hD_bd : ∀ c_pb a b : Fin 4,
      |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
      |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
      |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart)
    (hΓ_bd : ∀ s a b : Fin 4, |christoffel4 (pullbackSym2_4 Ξ g) z_base s a b| ≤ C_chart)
    (c_pb e' a' b' d' : Fin 4) :
    |covDeriv13_4 (pullbackSym2_4 Ξ g) (pullbackTensor13 Ξ R) z_base c_pb e' a' b' d'| ≤
      20 * C_chart ^ 5 * (∑ idx' : WaveIdx4, |H idx' z_base|) +
      C_chart ^ 4 * (∑ idx' : WaveIdx4, |pderiv4 c_pb (H idx') z_base|) := by
  have hCc_nn : 0 ≤ C_chart := by linarith
  rcases (⟨_, rfl⟩ : ∃ S0, S0 = ∑ idx' : WaveIdx4, |H idx' z_base|) with ⟨S0, hS0_def⟩
  rcases (⟨_, rfl⟩ : ∃ S1, S1 = ∑ idx' : WaveIdx4, |pderiv4 c_pb (H idx') z_base|) with
    ⟨S1, hS1_def⟩
  rw [← hS0_def, ← hS1_def]
  have hS0_nn : 0 ≤ S0 := by rw [hS0_def]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0_sum4 : (∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
      |H (A', B', C', F') z_base|) = S0 := by
    rw [hS0_def]; symm
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Fintype.sum_prod_type]
  have hS1_sum4 : (∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
      |pderiv4 c_pb (H (A', B', C', F')) z_base|) = S1 := by
    rw [hS1_def]; symm
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Fintype.sum_prod_type]
  have hpb_zb_le : ∀ e0 a0 b0 d0 : Fin 4,
      |pullbackTensor13 Ξ R z_base e0 a0 b0 d0| ≤ C_chart ^ 4 * S0 := by
    intro e0 a0 b0 d0
    rw [hpb_eq e0 a0 b0 d0 hzb_box, ← hS0_sum4]
    exact abs_tensorFrame13_le_sum hCc_nn (fun i j => (hD_bd 0 i j).1)
      (fun i j => (hD_bd 0 i j).2.1) _ e0 a0 b0 d0
  rcases contDiffOn_sphereGraphAdapterMat4 ha₀ k σ_s with ⟨hD_sm, hDi_sm⟩
  have hdD : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => sphereGraphAdapterMat4 a₀ k σ_s w i j) z_base := fun i j =>
    ((hD_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hdDi : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ i j) z_base := fun i j =>
    ((hDi_sm i j).contDiffAt (isOpen_dilationBox4.mem_nhds hzb_box)).differentiableAt (by simp)
  have hpd_le : |pderiv4 c_pb (fun w => pullbackTensor13 Ξ R w e' a' b' d') z_base| ≤
      4 * C_chart ^ 4 * S0 + C_chart ^ 4 * S1 := by
    have hev : (fun w => pullbackTensor13 Ξ R w e' a' b' d') =ᶠ[nhds z_base]
        (fun w => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d') := by
      filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
      exact hpb_eq e' a' b' d' hw
    have hp_eq : pderiv4 c_pb (fun w => pullbackTensor13 Ξ R w e' a' b' d') z_base =
        pderiv4 c_pb (fun w => tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w)
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
          (fun A' B' C' F' => H (A', B', C', F') w) e' a' b' d') z_base := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp_eq]
    unfold tensorFrame13
    have hdH : ∀ A' B' C' F' : Fin 4, DifferentiableAt ℝ (H (A', B', C', F')) z_base :=
      fun A' B' C' F' => hdH_all (A', B', C', F')
    rw [pderiv4_sum_cl Finset.univ
      (fun A' _ => DifferentiableAt.fun_sum fun B' _ =>
        DifferentiableAt.fun_sum fun C' _ =>
          DifferentiableAt.fun_sum fun F' _ =>
            ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
              (hdD C' b')).fun_mul (hdD F' d')) c_pb]
    have hterm_le : ∀ A' B' C' F' : Fin 4,
        |pderiv4 c_pb (fun w =>
          (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A' * H (A', B', C', F') w *
            sphereGraphAdapterMat4 a₀ k σ_s w B' a' *
            sphereGraphAdapterMat4 a₀ k σ_s w C' b' *
            sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base| ≤
        4 * C_chart ^ 4 * |H (A', B', C', F') z_base| +
          C_chart ^ 4 * |pderiv4 c_pb (H (A', B', C', F')) z_base| := by
      intro A' B' C' F'
      rcases (⟨_, rfl⟩ : ∃ X0, X0 = |H (A', B', C', F') z_base|) with ⟨X0, hX0⟩
      rcases (⟨_, rfl⟩ : ∃ X1, X1 = |pderiv4 c_pb (H (A', B', C', F')) z_base|) with ⟨X1, hX1⟩
      rw [← hX0, ← hX1]
      have hX0_nn : 0 ≤ X0 := by rw [hX0]; exact abs_nonneg _
      have hX1_nn : 0 ≤ X1 := by rw [hX1]; exact abs_nonneg _
      have heq_0 : (((C_chart * X0) * C_chart) * C_chart) * C_chart = C_chart ^ 4 * X0 := by ring
      have heq_1 : (((C_chart * X1) * C_chart) * C_chart) * C_chart = C_chart ^ 4 * X1 := by ring
      rw [pderiv4_mul_cl
            ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul (hdD C' b'))
            (hdD F' d') c_pb,
        pderiv4_mul_cl (((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a'))
          (hdD C' b') c_pb,
        pderiv4_mul_cl ((hdDi e' A').fun_mul (hdH A' B' C' F')) (hdD B' a') c_pb,
        pderiv4_mul_cl (hdDi e' A') (hdH A' B' C' F') c_pb]
      have t1 : |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A') z_base *
          H (A', B', C', F') z_base * sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.2.2 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t2 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' *
          pderiv4 c_pb (H (A', B', C', F')) z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX1]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX1_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_1] at p4
      have t3 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w B' a') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').2.2.1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t4 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w C' b') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base F' d'| ≤ C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').2.2.1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      have t5 : |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ e' A' * H (A', B', C', F') z_base *
          sphereGraphAdapterMat4 a₀ k σ_s z_base B' a' *
          sphereGraphAdapterMat4 a₀ k σ_s z_base C' b' *
          pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base| ≤
          C_chart ^ 4 * X0 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, ← hX0]
        have p1 := mul_le_mul_of_nonneg_right (hD_bd c_pb e' A').2.1 hX0_nn
        have p2 := mul_le_mul p1 (hD_bd c_pb B' a').1 (abs_nonneg _) (by positivity)
        have p3 := mul_le_mul p2 (hD_bd c_pb C' b').1 (abs_nonneg _) (by positivity)
        have p4 := mul_le_mul p3 (hD_bd c_pb F' d').2.2.1 (abs_nonneg _) (by positivity)
        rwa [heq_0] at p4
      iterate 6 rw [add_mul]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
      linarith
    calc |∑ A' : Fin 4, pderiv4 c_pb (fun w => ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
            (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ e' A' * H (A', B', C', F') w *
              sphereGraphAdapterMat4 a₀ k σ_s w B' a' *
              sphereGraphAdapterMat4 a₀ k σ_s w C' b' *
              sphereGraphAdapterMat4 a₀ k σ_s w F' d') z_base|
        ≤ ∑ A' : Fin 4, ∑ B' : Fin 4, ∑ C' : Fin 4, ∑ F' : Fin 4,
            (4 * C_chart ^ 4 * |H (A', B', C', F') z_base| +
             C_chart ^ 4 * |pderiv4 c_pb (H (A', B', C', F')) z_base|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun B' _ => DifferentiableAt.fun_sum fun C' _ =>
              DifferentiableAt.fun_sum fun F' _ =>
                ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                  (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun C' _ => DifferentiableAt.fun_sum fun F' _ =>
              ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C' _ => ?_)
          rw [pderiv4_sum_cl Finset.univ
            (fun F' _ =>
              ((((hdDi e' A').fun_mul (hdH A' B' C' F')).fun_mul (hdD B' a')).fun_mul
                (hdD C' b')).fun_mul (hdD F' d')) c_pb]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun F' _ => hterm_le A' B' C' F')
      _ = 4 * C_chart ^ 4 * S0 + C_chart ^ 4 * S1 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hS0_sum4, hS1_sum4]
  unfold covDeriv13_4
  have heq_g : C_chart * (C_chart ^ 4 * S0) = C_chart ^ 5 * S0 := by ring
  have hg_sum : ∀ (fΓ fW : Fin 4 → ℝ),
      (∀ l, |fΓ l| ≤ C_chart) → (∀ l, |fW l| ≤ C_chart ^ 4 * S0) →
      |∑ l : Fin 4, fΓ l * fW l| ≤ 4 * (C_chart ^ 5 * S0) := by
    intro fΓ fW hf1 hf2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 => C_chart ^ 5 * S0) fun l _ => ?_).trans
      (by simp)
    rw [abs_mul]
    have p := mul_le_mul (hf1 l) (hf2 l) (abs_nonneg _) hCc_nn
    rwa [heq_g] at p
  have g1 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base e' c_pb l)
    (fun l => pullbackTensor13 Ξ R z_base l a' b' d')
    (fun l => hΓ_bd e' c_pb l) (fun l => hpb_zb_le l a' b' d')
  have g2 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb a')
    (fun l => pullbackTensor13 Ξ R z_base e' l b' d')
    (fun l => hΓ_bd l c_pb a') (fun l => hpb_zb_le e' l b' d')
  have g3 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb b')
    (fun l => pullbackTensor13 Ξ R z_base e' a' l d')
    (fun l => hΓ_bd l c_pb b') (fun l => hpb_zb_le e' a' l d')
  have g4 := hg_sum (fun l => christoffel4 (pullbackSym2_4 Ξ g) z_base l c_pb d')
    (fun l => pullbackTensor13 Ξ R z_base e' a' b' l)
    (fun l => hΓ_bd l c_pb d') (fun l => hpb_zb_le e' a' b' l)
  have hC45 : C_chart ^ 4 ≤ C_chart ^ 5 := pow_le_pow_right₀ hCc (by omega)
  have h4S0 : 4 * C_chart ^ 4 * S0 ≤ 4 * C_chart ^ 5 * S0 := by
    have hm := mul_le_mul_of_nonneg_right hC45 hS0_nn
    linarith
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  linarith

/-- **Part 4C-2 Main Bound**: `S¹`-integrated `L²` control of every boosted phase-frame covariant
derivative `(∇ W_IK)_E(σ_side e^t, sphereChart2 y φ, ψ)_{F_i A B C_i D_i}` by
`C_dW * ∫_0^{2π} uncutoffVarSystemJetDensity4D W U_tr t y φ ψ dψ`, together with continuity in `ψ`
(`0 sorry`). -/
theorem phaseFrame_covDeriv_weyl_l2_bound
    {U : Set Vec4} (hOpenU : IsOpen U)
    {g A_aux : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 O_reg : Set Vec3}
    (hOpen_S2 : IsOpen O_S2) (hO_sub : O_reg ⊆ O_S2) (hS2_O : unitSphere2 ⊆ O_reg)
    (hrot_S2 : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_reg O_reg)
    {σ_side Ω_rot a₀ r₀ r_reg r_geom C_chart C_geom b b_ext : ℝ}
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hr_lt : r_reg ≤ r₀)
    (hrg_le : r_geom ≤ r_reg / 27)
    (hCc : 1 ≤ C_chart) (hCg : 1 ≤ C_geom)
    (hb0 : b ≤ 0) (hb_rg : Real.exp b ≤ r_geom / 2)
    (hb_ext : b + 1 / 2 < b_ext) (hb_reg : Real.exp b_ext ≤ r_reg)
    (C : VarCoeffSphereWaveCoeffs b)
    (hC_σ : C.σ_side = σ_side) (hC_Ω : C.Ω_rot = Ω_rot)
    {q_diff : ℝ → ℝ → ℝ}
    (hwp_decomp : ∀ t y : ℝ, C.wp t y = C.ayy t y + (1 - y ^ 2) * q_diff t y)
    (hqdiff_cont : Continuous (Function.uncurry q_diff))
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
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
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
    (hM_sm : ∀ μ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2 μ a)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hMinv_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => (collarRegFrameMat4 T Z L₀ Ω_rot Ψ₀ p.1 p.2)⁻¹ a μ)
      (Ioo (-r_reg) r_reg ×ˢ O_reg))
    (hChart : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ (ψ : ℝ) (k : Fin 3) (σ_s : Bool) {z_base : Vec4}, z_base ∈ dilationBaseSlice4 →
        let Ξ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
        let g_pb := pullbackSym2_4 Ξ g
        let q := sphereGraphChart k σ_s (z_base 2) (z_base 3)
        ContDiffOn ℝ (⊤ : ℕ∞) Ξ dilationBox4 ∧
        MapsTo Ξ dilationBox4 U ∧
        (∀ w ∈ dilationBox4, (jacobianMat4 Ξ w).det ≠ 0) ∧
        Ξ z_base = Ψ₀ r_star (rotZ3 ψ q) ∧
        jacobianMat4 Ξ z_base =
          collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ *
            sphereGraphAdapterMat4 a₀ k σ_s z_base ∧
        (∀ c_pb a b : Fin 4,
          |sphereGraphAdapterMat4 a₀ k σ_s z_base a b| ≤ C_chart ∧
          |(sphereGraphAdapterMat4 a₀ k σ_s z_base)⁻¹ a b| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => sphereGraphAdapterMat4 a₀ k σ_s w a b) z_base| ≤ C_chart ∧
          |pderiv4 c_pb (fun w => (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹ a b) z_base| ≤ C_chart) ∧
        (∀ s a b : Fin 4, |christoffel4 g_pb z_base s a b| ≤ C_chart) ∧
        (∀ s r m n : Fin 4, |riemann4 g_pb z_base s r m n| ≤ C_chart) ∧
        (∀ c_pb s r m n : Fin 4,
          |covDeriv13_4 g_pb (riemann4 g_pb) z_base c_pb s r m n| ≤ C_chart))
    (hRiem_E_bd : ∀ {r_star : ℝ}, r_star ∈ Icc (-r_geom) r_geom → r_star ≠ 0 →
      ∀ {q : Vec3}, q ∈ unitSphere2 → ∀ (ψ : ℝ) (E_i A' B' C' : Fin 4),
        |tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (riemann4 g (ΦZ ψ (Ψ₀ r_star q))) E_i A' B' C'| ≤ C_geom)
    (hFW_C2 : ∀ i : Fin 256,
      ContDiffOn ℝ 2
        (fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (hFW_per : ∀ i : Fin 256, ∀ t < b_ext, ∀ q ∈ openSphereShell3, ∀ ψ : ℝ,
      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q (ψ + 2 * Real.pi) =
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ)
    (hFW_mean : ∀ i : Fin 256, ∀ t ≤ b, ∀ q ∈ unitSphere2,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i t q ψ) = 0)
    (hFU_C1 : ∀ j : Fin 480,
      ContDiffOn ℝ 1
        (fun p : DomVec3Phase =>
          collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j p.1 p.2.1 p.2.2)
        (Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))))
    (W : Fin 256 → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U_tr : Fin 480 → UncutoffTransportProfile4D)
    (hW_def : ∀ i : Fin 256,
      W i = mkUncutoffVarWaveProfile4D_of_C2Vec3Phase C
        (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side i)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        hwp_decomp hqdiff_cont (hFW_C2 i) (hFW_per i) (hFW_mean i))
    (hU_def : ∀ j : Fin 480,
      U_tr j = mkUncutoffTransportProfile4D_of_C1Vec3Phase
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side j)
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3 (hFU_C1 j)) :
    ∃ C_dW : ℝ, 0 ≤ C_dW ∧
      ∀ {t : ℝ}, t ≤ b → ∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 → ∀ (φ : ℝ) (F_i A B C_i D_i : Fin 4),
        Continuous (fun ψ : ℝ =>
          covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀
            (σ_side * Real.exp t) (sphereChart2 y φ) ψ F_i A B C_i D_i) ∧
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀
            (σ_side * Real.exp t) (sphereChart2 y φ) ψ F_i A B C_i D_i) ^ 2) ≤
          C_dW *
            (∫ ψ in (0 : ℝ)..(2 * Real.pi),
              uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
  have hS2_S2 : unitSphere2 ⊆ O_S2 := Subset.trans hS2_O hO_sub
  have hCΩ_ne : C.Ω_rot ≠ 0 := hC_Ω.symm ▸ hΩ
  let C_dt : ℝ := 1 + |C.Ω_rot| + C.K₀ + C.K_var
  let K_jet : ℝ := 18 + 3 * (1 + C_dt ^ 2 * (C.Ω_rot⁻¹) ^ 2 + C.K_var ^ 2)
  let A_1 : ℝ := 20480 * C_chart ^ 10
  let A_2 : ℝ := 256 * C_chart ^ 9
  let A_3 : ℝ := (256 * 1024 * 131072 : ℝ) * C_chart ^ 17
  let C_dW : ℝ :=
    3 * A_1 ^ 2 * 256 * (256 * (2 + 8192 * C_geom ^ 2)) +
    3 * A_2 ^ 2 * 4096 * K_jet +
    3 * A_3 ^ 2 * 8704
  have hCdW_nn : 0 ≤ C_dW := by
    have hCc_nn : 0 ≤ C_chart := by linarith
    have hCg_nn : 0 ≤ C_geom := by linarith
    have hKj_nn : 0 ≤ K_jet := by
      dsimp only [K_jet, C_dt]; positivity
    dsimp only [C_dW, A_1, A_2, A_3]; positivity
  refine ⟨C_dW, hCdW_nn, ?_⟩
  intro t ht y hy φ F_i A B C_i D_i
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
    (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hσ_ne : σ_side ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  let r_star : ℝ := σ_side * Real.exp t
  have hr_ne : r_star ≠ 0 := mul_ne_zero hσ_ne (Real.exp_pos t).ne'
  have hr_abs : |r_star| = Real.exp t := by
    dsimp [r_star]; rw [abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos t)]
  have hexp_le_b : Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht
  have hr_le_rg2 : |r_star| ≤ r_geom / 2 := by rw [hr_abs]; exact le_trans hexp_le_b hb_rg
  have hrg_pos : 0 < r_geom := by
    have h1 : 0 < Real.exp t := Real.exp_pos t
    linarith [hr_abs]
  have hr_mem_rg : r_star ∈ Icc (-r_geom) r_geom :=
    abs_le.mp (le_trans hr_le_rg2 (by linarith))
  have hr_reg_pos : 0 < r_reg := by linarith
  have hr_le3 : Real.exp t ≤ r_reg / 3 := by
    have h1 : Real.exp t ≤ r_geom / 2 := le_trans hexp_le_b hb_rg
    linarith
  have hr_le3' : |r_star| ≤ r_reg / 3 := by rwa [hr_abs]
  have hr_reg_mem : r_star ∈ Ioo (-r_reg) r_reg :=
    abs_lt.mp (by rw [hr_abs]; linarith)
  have hr_r0_mem : r_star ∈ Ioo (-r₀) r₀ :=
    ⟨by linarith [hr_reg_mem.1], by linarith [hr_reg_mem.2]⟩
  let q : Vec3 := sphereChart2 y φ
  have hq_S2 : q ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy_c φ
  have hq_nsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 ≠ 0 := by
    rw [unitSphere2_sq_sum hq_S2]; exact one_ne_zero
  rcases exists_sphereGraphChart_of_mem_unitSphere2 hq_S2 with ⟨k, σ_s, ξ₁, ξ₂, hξ, hq_eq⟩
  let z_base : Vec4 := mkVec4 0 1 ξ₁ ξ₂
  have hzb : z_base ∈ dilationBaseSlice4 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [z_base, mkVec4, hξ]
  have hzb_box : z_base ∈ dilationBox4 := dilationBaseSlice4_subset_dilationBox4 hzb
  have hzb_q : sphereGraphChart k σ_s (z_base 2) (z_base 3) = q := by
    simpa [z_base, mkVec4] using hq_eq
  -- 1. Continuity of ψ ↦ covWeylPhase4 ... r_star q ψ F_i A B C_i D_i
  have hcovW_cont : Continuous (fun ψ : ℝ =>
      covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) := by
    let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, hxMap_sm, hxMap_maps, hE_sm, hEi_sm⟩
    have hW_sm := (contDiffOn_ikSystem_on_open hOpenU hg hdet_g hZ hL₀_sm hA).2.2.2.2.2.2
    have hΓ_sm := contDiffOn_christoffel4 hOpenU hg hdet_g
    have hcovW_U : ∀ α σ ρ μ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) z α σ ρ μ ν) U := by
      intro α σ ρ μ ν; unfold covDeriv13_4
      exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hW_sm σ ρ μ ν) α).add
        (contDiffOn_sum_fin4 fun l => (hΓ_sm σ α l).mul (hW_sm l ρ μ ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α ρ).mul (hW_sm σ l μ ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α μ).mul (hW_sm σ ρ l ν))).sub
        (contDiffOn_sum_fin4 fun l => (hΓ_sm l α ν).mul (hW_sm σ ρ μ l))
    have hmap : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_dom : ∀ ψ : ℝ, (t, q, ψ) ∈ Dom := fun _ =>
      ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
    have hE_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hE_sm a b).continuousOn.comp_continuous hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hEi_c : ∀ a b : Fin 4,
        Continuous (fun ψ : ℝ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := by
      intro a b
      refine ((hEi_sm a b).continuousOn.comp_continuous hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    have hcW_c : ∀ α σ ρ μ ν : Fin 4,
        Continuous (fun ψ : ℝ =>
          covDeriv13_4 g (ikModifiedCurvature4 g Z A_aux) (Ψ₀ r_star (rotZ3 ψ q)) α σ ρ μ ν) := by
      intro α σ ρ μ ν
      refine (((hcovW_U α σ ρ μ ν).comp hxMap_sm hxMap_maps).continuousOn.comp_continuous
        hmap hpt_dom).congr fun ψ => ?_
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
    unfold covWeylPhase4 tensorFrame13
    exact continuous_finsetSum Finset.univ fun α _ =>
      (hE_c α F_i).mul
        (continuous_finsetSum Finset.univ fun σ _ =>
          continuous_finsetSum Finset.univ fun ρ _ =>
            continuous_finsetSum Finset.univ fun μ _ =>
              continuous_finsetSum Finset.univ fun ν _ =>
                ((((hEi_c A σ).mul (hcW_c α σ ρ μ ν)).mul (hE_c ρ B)).mul (hE_c μ C_i)).mul
                  (hE_c ν D_i))
  refine ⟨hcovW_cont, ?_⟩
  -- 2. Pointwise bound on |covWeylPhase4 ... ψ| at each ψ : ℝ
  let S_B : ℝ → ℝ := fun θ =>
    (∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|) +
    (∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ|)
  have hAvgBR_all : ∀ idx' : WaveIdx4,
      DifferentiableAt ℝ (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base ∧
      ∀ c_pb : Fin 4,
        |pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base| ≤
          (131072 * C_chart ^ 8) * circleAvg S_B := by
    intro idx'
    have hbd := pderiv4_avgBR_on_dilationBaseSlice_le hOpenU hOpen_S2 hO_sub hS2_O hrot_S2 hrot_O
      hσ ha₀ hr₀ hr_lt hCc hb_ext hb_reg ht hr_le3 hg hSymm hdet_g hZ hL₀_sm hL₀_T hA
      hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
      hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M hM_sm hMinv_sm
      k σ_s hzb (fun θ => hChart hr_mem_rg hr_ne θ k σ_s hzb) idx'
    simpa only [hzb_q] using hbd
  -- Equivalence of collarWeylBox4 with FW ∘ dilationWaveCurve4 + collarAvgBRBox4 on dilationBox4
  have hWbox_decomp : ∀ (ψ : ℝ) (idx' : WaveIdx4) {w : Vec4}, w ∈ dilationBox4 →
      collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' w =
        ((fun p : DomVec3Phase =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2) ∘
          dilationWaveCurve4 t ψ Ω_rot r_star k σ_s) w +
        collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w := by
    intro ψ idx' w hw
    have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
    have hw1_lt : w 1 < 3 / 2 := hw.2.1.2
    let r_w := r_star * w 1
    let q_w := sphereGraphChart k σ_s (w 2) (w 3)
    have hrw_ne : r_w ≠ 0 := mul_ne_zero hr_ne hw1_pos.ne'
    have hrw_rg : r_w ∈ Icc (-r_geom) r_geom := by
      refine abs_le.mp ?_
      dsimp [r_w]
      rw [abs_mul, abs_of_pos hw1_pos]
      calc |r_star| * w 1 ≤ (r_geom / 2) * (3 / 2) :=
            mul_le_mul hr_le_rg2 hw1_lt.le hw1_pos.le (by linarith)
        _ ≤ r_geom := by linarith
    have hrw_reg : r_w ∈ Ioo (-r_reg) r_reg := by
      refine abs_lt.mp ?_
      have h1 : |r_w| ≤ r_geom := abs_le.mpr hrw_rg
      linarith
    have hrw_r0 : r_w ∈ Ioo (-r₀) r₀ :=
      ⟨by linarith [hrw_reg.1], by linarith [hrw_reg.2]⟩
    have hqw_S2 : q_w ∈ unitSphere2 := sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
    have hqw_nsq : (q_w 0) ^ 2 + (q_w 1) ^ 2 + (q_w 2) ^ 2 ≠ 0 := by
      rw [unitSphere2_sq_sum hqw_S2]; exact one_ne_zero
    have hrw_exp : σ_side * Real.exp (t + Real.log (w 1)) = r_w := by
      rw [Real.exp_add, Real.exp_log hw1_pos]; dsimp [r_w, r_star]; ring
    -- Continuity of E and Ei at (r_w, q_w) along θ
    let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
    rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
      hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, _, _, hE_sm, hEi_sm⟩
    have hlog_lt : Real.log (w 1) < 1 / 2 :=
      lt_of_le_of_lt (Real.log_le_sub_one_of_pos hw1_pos) (by linarith)
    have hmap_w : Continuous (fun θ : ℝ => (t + Real.log (w 1), q_w, θ)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hpt_w : ∀ θ : ℝ, (t + Real.log (w 1), q_w, θ) ∈ Dom := fun _ =>
      ⟨by change t + Real.log (w 1) < b_ext; linarith,
       unitSphere2_subset_openSphereShell3 hqw_S2, trivial⟩
    have hEw_c : ∀ a b : Fin 4,
        Continuous (fun θ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ a b) := fun a b =>
      ((hE_sm a b).continuousOn.comp_continuous hmap_w hpt_w).congr fun _ => by
        dsimp only [Function.comp_apply]; rw [hrw_exp, unitSphereProj3_eq_self hqw_S2]
    have hEiw_c : ∀ a b : Fin 4,
        Continuous (fun θ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ a b) := fun a b =>
      ((hEi_sm a b).continuousOn.comp_continuous hmap_w hpt_w).congr fun _ => by
        dsimp only [Function.comp_apply]; rw [hrw_exp, unitSphereProj3_eq_self hqw_S2]
    have havg_eq := (phaseFrame_weyl_circleAvg_eq_and_l2_bound hOpenU hOpen_S2
      ha₀ hr₀ (by linarith : (0 : ℝ) ≤ C_geom) hg hdet_g hZ hA
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 hΦZ_per hrw_r0 hrw_ne (hS2_S2 hqw_S2) hqw_nsq
      (fun α => hdet_M r_w hrw_reg _ (hrot_O α (hS2_O hqw_S2)))
      hEw_c hEiw_c (fun θ E_i A' B' C' => hRiem_E_bd hrw_rg hrw_ne hqw_S2 θ E_i A' B' C')
      idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2).1
    have hW_fn : (fun θ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (ikModifiedCurvature4 g Z A_aux (ΦZ θ (Ψ₀ r_w q_w)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w := by
      ext θ; unfold collarWeylRaw4
      rw [hΨ₀_eq θ r_w hrw_r0 q_w (hS2_S2 hqw_S2)]
    have hBR_fn : (fun θ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_w q_w θ)
          (endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦZ θ (Ψ₀ r_w q_w)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        fun θ : ℝ =>
          collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx'
            (t + Real.log (w 1), q_w, θ) := by
      ext θ; unfold collarBRDom4
      dsimp only
      rw [hrw_exp, unitSphereProj3_eq_self hqw_S2, hΨ₀_eq θ r_w hrw_r0 q_w (hS2_S2 hqw_S2)]
    rw [hW_fn, hBR_fn] at havg_eq
    dsimp only [Function.comp_apply, dilationWaveCurve4, collarWeylBox4,
      collarWaveProfile4, collarAvgBRBox4]
    rw [Equiv.symm_apply_apply, hrw_exp, unitSphereProj3_eq_self hqw_S2]
    change collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w (ψ - Ω_rot * r_star⁻¹ * w 0) =
      circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_w q_w)
        (ψ - Ω_rot * r_star⁻¹ * w 0) +
      circleAvg (fun θ => collarBRDom4 g T Z L₀ A_aux Ω_rot σ_side Ψ₀ idx'
        (t + Real.log (w 1), q_w, θ))
    rw [← havg_eq]; unfold circleFluct; ring
  have hpt_sq_ψ : ∀ ψ : ℝ,
      (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2 ≤
        (3 * A_1 ^ 2 * 256) *
          (∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
        (3 * A_2 ^ 2 * 4096 * K_jet) *
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
        (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2 := by
    intro ψ
    rcases hChart hr_mem_rg hr_ne ψ k σ_s hzb with
      ⟨hΞ_sm, hΞ_maps, hJ_det, hΞ_zb, hJ_zb, hD_bd, hΓ_bd, _, _⟩
    rw [hzb_q] at hΞ_zb hJ_zb
    let Ξ_ψ := collarBoostDilation4 ΦT ΦZ Ψ₀ Ω_rot k σ_s ψ r_star
    have hmulE := (collarPhaseFrameMat4_mul_inv (T := T) (Z := Z) (L₀ := L₀) (Ω_rot := Ω_rot)
      (Ψ₀ := Ψ₀) ψ hr_ne hq_nsq (hdet_M r_star hr_reg_mem _ (hrot_O ψ (hS2_O hq_S2)))).1
    have hcov_sum := covWeylPhase4_le_pullback_sum hOpenU ha₀ hCc k σ_s
      hΞ_sm hΞ_maps hg hSymm hdet_g hZ hL₀_sm hA hJ_det hzb hΞ_zb hmulE hJ_zb
      (fun a b => ⟨(hD_bd 0 a b).1, (hD_bd 0 a b).2.1⟩) F_i A B C_i D_i
    rcases (⟨_, rfl⟩ : ∃ SW, SW =
      ∑ idx' : WaveIdx4, |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|) with
      ⟨SW, hSW_def⟩
    have hSW_nn : 0 ≤ SW := by
      rw [hSW_def]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCc_nn : 0 ≤ C_chart := by linarith
    -- Pullback of W_IK on dilationBox4 equals tensorFrame13 D D⁻¹ collarWeylBox4
    have hWpb_eq : ∀ (e' a' b' d' : Fin 4) {w : Vec4}, w ∈ dilationBox4 →
        pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux) w e' a' b' d' =
          tensorFrame13 (sphereGraphAdapterMat4 a₀ k σ_s w) (sphereGraphAdapterMat4 a₀ k σ_s w)⁻¹
            (fun A' B' C' F' =>
              collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s (A', B', C', F') w)
            e' a' b' d' := by
      intro e' a' b' d' w hw
      have h1 := boostDilation_pullback13_ikModifiedCurvature4_eq hOpenU hOpen_S2 hO_sub hS2_O
        hrot_S2 hrot_O ha₀ hr₀ hr_lt hg hSymm hdet_g hZ hL₀_sm hL₀_T hA hA_ΦT hKillT
        hΦT_sm hΦT_U hΦT_zero hΦT_add hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen
        hFlows hΓ_bds hΓ_ΦZ hΓ_nhek hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hdet_M
        k σ_s ψ hr_ne hr_le3' hw e' a' b' d'
      unfold pullbackTensor13
      rw [h1]
      have hw1_pos : 0 < w 1 := by linarith [hw.2.1.1]
      have hrw_r0 : r_star * w 1 ∈ Ioo (-r₀) r₀ := by
        refine abs_lt.mp ?_
        rw [abs_mul, abs_of_pos hw1_pos]
        calc |r_star| * w 1 ≤ (r_reg / 3) * (3 / 2) :=
              mul_le_mul hr_le3' hw.2.1.2.le hw1_pos.le (by linarith)
          _ < r₀ := by linarith
      have hqw_S2 : sphereGraphChart k σ_s (w 2) (w 3) ∈ unitSphere2 :=
        sphereGraphChart_mem_unitSphere2 k σ_s (by linarith [hw.2.2])
      congr 1
      ext A' B' C' F'
      unfold collarWeylBox4 collarWeylRaw4
      dsimp only
      rw [hΨ₀_eq _ (r_star * w 1) hrw_r0 _ (hS2_S2 hqw_S2)]
    have hWbox_zb : ∀ idx' : WaveIdx4,
        collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' z_base =
          collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ := by
      intro idx'
      unfold collarWeylBox4
      rw [hzb.2.1, hzb.1, hzb_q, mul_one, mul_zero, sub_zero]
    have hcard_W : (Fintype.card WaveIdx4 : ℝ) = 256 := by
      simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]
      norm_num
    -- Differentiability and pderiv4 bound for collarWeylBox4 at z_base
    let γ_ψ := dilationWaveCurve4 t ψ C.Ω_rot (C.σ_side * Real.exp t) k σ_s
    have hγ_eq : dilationWaveCurve4 t ψ Ω_rot r_star k σ_s = γ_ψ := by
      dsimp [γ_ψ, r_star]; rw [hC_Ω, hC_σ]
    have hFW_pd : ∀ idx' : WaveIdx4,
        let G_i : DomVec3Phase → ℝ := fun p =>
          collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2
        DifferentiableAt ℝ (G_i ∘ γ_ψ) z_base ∧
        ∀ c_pb : Fin 4,
          (pderiv4 c_pb (G_i ∘ γ_ψ) z_base) ^ 2 ≤
            K_jet * uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ :=
      fun idx' => by
        rw [hW_def (waveIdxEquiv idx')]
        exact pderiv4_waveProfile_on_dilationBaseSlice_sq_le hb0 hb_ext C hCΩ_ne
          (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx'))
          hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv idx'))
          (hFW_per (waveIdxEquiv idx')) (hFW_mean (waveIdxEquiv idx'))
          ht hy φ ψ k σ_s hξ hq_eq
    have hWbox_d_and_pd : ∀ idx' : WaveIdx4,
        DifferentiableAt ℝ
          (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base ∧
        ∀ c_pb : Fin 4,
          |pderiv4 c_pb
            (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base| ≤
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base| +
            (131072 * C_chart ^ 8) * circleAvg S_B := by
      intro idx'
      let G_i : DomVec3Phase → ℝ := fun p =>
        collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx') p.1 p.2.1 p.2.2
      have hev : collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx' =ᶠ[nhds z_base]
          fun w => (G_i ∘ γ_ψ) w +
            collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w := by
        filter_upwards [isOpen_dilationBox4.mem_nhds hzb_box] with w hw
        have hd := hWbox_decomp ψ idx' hw
        rwa [hγ_eq] at hd
      have hd_sum : DifferentiableAt ℝ
          (fun w => (G_i ∘ γ_ψ) w +
            collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx' w) z_base :=
        (hFW_pd idx').1.fun_add (hAvgBR_all idx').1
      refine ⟨hd_sum.congr_of_eventuallyEq hev, fun c_pb => ?_⟩
      have hp_eq : pderiv4 c_pb
          (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base =
          pderiv4 c_pb (G_i ∘ γ_ψ) z_base +
            pderiv4 c_pb (collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base := by
        unfold pderiv4
        rw [hev.fderiv_eq]
        change fderiv ℝ ((G_i ∘ γ_ψ) +
          collarAvgBRBox4 g T Z L₀ A_aux Ω_rot σ_side t Ψ₀ k σ_s idx') z_base (basisVec4 c_pb) = _
        rw [fderiv_add (hFW_pd idx').1 (hAvgBR_all idx').1, _root_.add_apply]
      rw [hp_eq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((hAvgBR_all idx').2 c_pb))
    -- Combine into covDeriv13_4 g_pb W_pb bound via covDeriv13_pullback_le_of_adapter_frame
    have hcov_Wpb : ∀ c_pb e' a' b' d' : Fin 4,
        |covDeriv13_4 (pullbackSym2_4 Ξ_ψ g)
          (pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e' a' b' d'| ≤
        20 * C_chart ^ 5 * SW +
          C_chart ^ 4 *
            (∑ idx' : WaveIdx4,
              |pderiv4 c_pb
                ((fun p : DomVec3Phase =>
                  collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                    p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
          (256 * 131072 * C_chart ^ 12) * circleAvg S_B := by
      intro c_pb e' a' b' d'
      have hgen := covDeriv13_pullback_le_of_adapter_frame ha₀ hCc k σ_s hzb_box
        hWpb_eq (fun idx' => (hWbox_d_and_pd idx').1) hD_bd hΓ_bd c_pb e' a' b' d'
      simp_rw [hWbox_zb] at hgen
      rw [← hSW_def] at hgen
      have hsum_pd : (∑ idx' : WaveIdx4,
          |pderiv4 c_pb (collarWeylBox4 g T Z L₀ A_aux Ω_rot r_star ψ Ψ₀ k σ_s idx') z_base|) ≤
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
          (256 * 131072 * C_chart ^ 8) * circleAvg S_B := by
        refine (Finset.sum_le_sum fun idx' _ => (hWbox_d_and_pd idx').2 c_pb).trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard_W]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_pd (by positivity : (0 : ℝ) ≤ C_chart ^ 4)
      refine hgen.trans ?_
      linarith
    -- Sum over c_pb, e', a', b', d'
    rcases (⟨_, rfl⟩ : ∃ SFW, SFW =
      ∑ c_pb : Fin 4, ∑ idx' : WaveIdx4,
        |pderiv4 c_pb
          ((fun p : DomVec3Phase =>
            collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
              p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) with ⟨SFW, hSFW_def⟩
    have hcov_abs : |covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i| ≤
        A_1 * SW + A_2 * SFW + A_3 * circleAvg S_B := by
      refine hcov_sum.trans ?_
      have hsum_all : (∑ c_pb : Fin 4, ∑ e' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ d' : Fin 4,
          |covDeriv13_4 (pullbackSym2_4 Ξ_ψ g)
            (pullbackTensor13 Ξ_ψ (ikModifiedCurvature4 g Z A_aux)) z_base c_pb e' a' b' d'|) ≤
          ∑ c_pb : Fin 4, ∑ _e' : Fin 4, ∑ _a' : Fin 4, ∑ _b' : Fin 4, ∑ _d' : Fin 4,
            (20 * C_chart ^ 5 * SW +
              C_chart ^ 4 *
                (∑ idx' : WaveIdx4,
                  |pderiv4 c_pb
                    ((fun p : DomVec3Phase =>
                      collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                        p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) +
              (256 * 131072 * C_chart ^ 12) * circleAvg S_B) :=
        Finset.sum_le_sum fun c_pb _ => Finset.sum_le_sum fun e' _ =>
          Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ =>
            Finset.sum_le_sum fun d' _ => hcov_Wpb c_pb e' a' b' d'
      refine (mul_le_mul_of_nonneg_left hsum_all (by positivity)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum, ← hSFW_def]
      dsimp only [A_1, A_2, A_3]
      linarith
    have hsq_abs := pow_le_pow_left₀ (abs_nonneg _) hcov_abs 2
    rw [sq_abs] at hsq_abs
    have hsq3 : (A_1 * SW + A_2 * SFW + A_3 * circleAvg S_B) ^ 2 ≤
        3 * (A_1 ^ 2 * SW ^ 2 + A_2 ^ 2 * SFW ^ 2 + A_3 ^ 2 * (circleAvg S_B) ^ 2) := by
      have h0 := sq_add3_le_cl (A_1 * SW) (A_2 * SFW) (A_3 * circleAvg S_B)
      simpa only [mul_pow] using h0
    have hSW_sq : SW ^ 2 ≤
        256 * ∑ idx' : WaveIdx4,
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2 := by
      rw [hSW_def]
      have h1 := sq_sum_univ_le_card_mul_sum_sq
        (fun idx' : WaveIdx4 => |collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ|)
      rw [hcard_W] at h1
      simpa only [sq_abs] using h1
    have hSFW_sq : SFW ^ 2 ≤
        (4096 * K_jet) * uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
      rw [hSFW_def]
      have h1 := sq_sum_univ_le_card_mul_sum_sq
        (fun c_pb : Fin 4 => ∑ idx' : WaveIdx4,
          |pderiv4 c_pb
            ((fun p : DomVec3Phase =>
              collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|)
      rw [Fintype.card_fin, Nat.cast_ofNat] at h1
      have h2 : ∀ c_pb : Fin 4,
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) ^ 2 ≤
          (256 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by
        intro c_pb
        have hs := sq_sum_univ_le_card_mul_sum_sq
          (fun idx' : WaveIdx4 =>
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|)
        rw [hcard_W] at hs
        simp only [sq_abs] at hs
        have hle_sum : (∑ idx' : WaveIdx4,
            (pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base) ^ 2) ≤
            ∑ idx' : WaveIdx4, K_jet * uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ :=
          Finset.sum_le_sum fun idx' _ => (hFW_pd idx').2 c_pb
        rw [← Finset.mul_sum,
          Equiv.sum_comp waveIdxEquiv (fun i => uncutoffVarWaveModeJet4D (W i) t y φ ψ)] at hle_sum
        calc _ ≤ 256 * (K_jet * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) :=
              hs.trans (mul_le_mul_of_nonneg_left hle_sum (by norm_num))
          _ = (256 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by ring
      have h3 : 4 * (∑ c_pb : Fin 4,
          (∑ idx' : WaveIdx4,
            |pderiv4 c_pb
              ((fun p : DomVec3Phase =>
                collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx')
                  p.1 p.2.1 p.2.2) ∘ γ_ψ) z_base|) ^ 2) ≤
          (4096 * K_jet) * ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ := by
        have hs4 := Finset.sum_le_sum (fun c_pb (_ : c_pb ∈ Finset.univ) => h2 c_pb)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hs4
        linarith
      have h4 : (∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) ≤
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
        unfold uncutoffVarSystemJetDensity4D
        have hu_nn : 0 ≤ ∑ j : Fin 480, ((U_tr j).u t y φ ψ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hKj_nn : 0 ≤ 4096 * K_jet := by dsimp [K_jet, C_dt]; positivity
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hKj_nn))
    calc (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2
        ≤ 3 * (A_1 ^ 2 * SW ^ 2 + A_2 ^ 2 * SFW ^ 2 + A_3 ^ 2 * (circleAvg S_B) ^ 2) :=
          hsq_abs.trans hsq3
      _ ≤ (3 * A_1 ^ 2 * 256) *
            (∑ idx' : WaveIdx4,
              (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
          (3 * A_2 ^ 2 * 4096 * K_jet) *
            uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
          (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2 := by
          have m1 := mul_le_mul_of_nonneg_left hSW_sq (sq_nonneg A_1)
          have m2 := mul_le_mul_of_nonneg_left hSFW_sq (sq_nonneg A_2)
          linarith
  -- 3. Integrate hpt_sq_ψ over ψ ∈ [0, 2π] and bound the 3 integrals by ∫_0^{2π} JetDensity
  let Dom : Set DomVec3Phase := Iio b_ext ×ˢ (openSphereShell3 ×ˢ (Set.univ : Set ℝ))
  rcases (collarWaveTransportProfiles_smooth_and_zero_mean hOpenU hO_sub hS2_O hσ hr_lt hb_reg
    hg hdet_g hZ hL₀_sm hA hΨ₀_sm hΨ₀_U hM_sm hMinv_sm) with ⟨hWraw_sm, _, hFU_sm, _⟩
  have hmap_ψ : Continuous (fun ψ : ℝ => (t, q, ψ)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hpt_dom : ∀ ψ : ℝ, (t, q, ψ) ∈ Dom := fun _ =>
    ⟨lt_of_le_of_lt ht (by linarith), unitSphere2_subset_openSphereShell3 hq_S2, trivial⟩
  have hWraw_cont : ∀ idx' : WaveIdx4,
      Continuous (fun ψ : ℝ => collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) := by
    intro idx'
    refine ((hWraw_sm idx').continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => ?_
    dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hD_cont_ψ : Continuous (fun ψ : ℝ => uncutoffVarSystemJetDensity4D W U_tr t y φ ψ) := by
    have h1 := (continuous_uncutoffVarSystemJetDensity4D W U_tr).comp
      (f := fun ψ : ℝ => (t, y, φ, ψ))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact h1
  have hRHS_cont : Continuous (fun ψ : ℝ =>
      (3 * A_1 ^ 2 * 256) *
        (∑ idx' : WaveIdx4,
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
      (3 * A_2 ^ 2 * 4096 * K_jet) *
        uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
      (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2) :=
    ((continuous_const.mul
      (continuous_finsetSum Finset.univ fun idx' _ => (hWraw_cont idx').pow 2)).add
      (continuous_const.mul hD_cont_ψ)).add continuous_const
  have hint_mono :
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (covWeylPhase4 g T Z L₀ A_aux Ω_rot Ψ₀ r_star q ψ F_i A B C_i D_i) ^ 2) ≤
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((3 * A_1 ^ 2 * 256) *
          (∑ idx' : WaveIdx4,
            (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) +
        (3 * A_2 ^ 2 * 4096 * K_jet) *
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ +
        (3 * A_3 ^ 2) * (circleAvg S_B) ^ 2)) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hcovW_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
      (hRHS_cont.intervalIntegrable 0 (2 * Real.pi))
      (fun ψ _ => hpt_sq_ψ ψ)
  have hI1_int : IntervalIntegrable
      (fun ψ => (3 * A_1 ^ 2 * 256) *
        ∑ idx' : WaveIdx4, (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (continuous_finsetSum Finset.univ fun idx' _ =>
        (hWraw_cont idx').pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hI2_int : IntervalIntegrable
      (fun ψ => (3 * A_2 ^ 2 * 4096 * K_jet) * uncutoffVarSystemJetDensity4D W U_tr t y φ ψ)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul hD_cont_ψ).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hI1_int.add hI2_int) intervalIntegrable_const,
    intervalIntegral.integral_add hI1_int hI2_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
  let J_int : ℝ := ∫ ψ in (0 : ℝ)..(2 * Real.pi), uncutoffVarSystemJetDensity4D W U_tr t y φ ψ
  have hJ_nn : 0 ≤ J_int :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun ψ _ =>
      uncutoffVarSystemJetDensity4D_nonneg W U_tr t y φ ψ
  -- Bound I1: ∑ idx', ∫ (W_E)^2 ≤ 256 * (2 + 8192 * C_geom^2) * J_int
  rcases contDiffOn_collarPhaseFrame_and_xMap_on_dom hO_sub hS2_O hσ hr_lt hb_reg
    hΨ₀_sm hΨ₀_U hM_sm hMinv_sm with ⟨_, _, _, hE_sm0, hEi_sm0⟩
  have hE0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := fun a b =>
    ((hE_sm0 a b).continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => by
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hEi0_c : ∀ a b : Fin 4,
      Continuous (fun ψ => collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ a b) := fun a b =>
    ((hEi_sm0 a b).continuousOn.comp_continuous hmap_ψ hpt_dom).congr fun _ => by
      dsimp only [Function.comp_apply, r_star]; rw [unitSphereProj3_eq_self hq_S2]
  have hU_pt_le_J : ∀ (tidx : TransportIdx4) (θ : ℝ),
      (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ) ^ 2 ≤
        ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
    intro tidx θ
    have hu_eq : (U_tr (transportIdxEquiv tidx)).u t y φ θ =
        collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ := by
      have h1 := (mkUncutoffTransportProfile4D_of_C1Vec3Phase_on_collar
        (collarTransportProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (transportIdxEquiv tidx))
        hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
        (hFU_C1 (transportIdxEquiv tidx)) ht hy_c φ θ).1
      rw [hU_def (transportIdxEquiv tidx), h1]
      dsimp only [collarTransportProfile4, r_star, q]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    rw [← hu_eq]
    exact Finset.single_le_sum (f := fun j : Fin 480 => ((U_tr j).u t y φ θ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hW_idx_int_le : ∀ idx' : WaveIdx4,
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
      (2 + 8192 * C_geom ^ 2) * J_int := by
    intro idx'
    have hpyth := (phaseFrame_weyl_circleAvg_eq_and_l2_bound hOpenU hOpen_S2
      ha₀ hr₀ (by linarith : (0 : ℝ) ≤ C_geom) hg hdet_g hZ hA
      hΦT_zero hΦT_gen hΦZ_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_gen hFlows hΓ_bds hΓ_ΦZ
      hΨ₀_sm hΨ₀_U hΨ₀_deriv hΨ₀_eq hrot_S2 hΦZ_per hr_r0_mem hr_ne (hS2_S2 hq_S2) hq_nsq
      (fun α => hdet_M r_star hr_reg_mem _ (hrot_O α (hS2_O hq_S2)))
      hE0_c hEi0_c (fun ψ E_i A' B' C' => hRiem_E_bd hr_mem_rg hr_ne hq_S2 ψ E_i A' B' C')
      idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2).2.2
    have hW_fn0 : (fun ψ : ℝ =>
        tensorFrame13 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
          (ikModifiedCurvature4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q)))
          idx'.1 idx'.2.1 idx'.2.2.1 idx'.2.2.2) =
        collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q := by
      ext ψ; unfold collarWeylRaw4
      rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
    rw [hW_fn0] at hpyth
    have hfl_int_le : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ) ^ 2) ≤ J_int := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((hWraw_cont idx').sub continuous_const).pow 2 |>.intervalIntegrable 0 (2 * Real.pi))
        (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
      have hw_eq : (W (waveIdxEquiv idx')).w t y φ ψ =
          circleFluct (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q) ψ := by
        have h1 := ((mkUncutoffVarWaveProfile4D_of_C2Vec3Phase_on_collar C
          (collarWaveProfile4 g T Z L₀ A_aux Ω_rot Ψ₀ σ_side (waveIdxEquiv idx'))
          hb_ext isOpen_openSphereShell3 unitSphere2_subset_openSphereShell3
          hwp_decomp hqdiff_cont (hFW_C2 (waveIdxEquiv idx'))
          (hFW_per (waveIdxEquiv idx')) (hFW_mean (waveIdxEquiv idx')) ht).1 hy_c φ ψ).1
        rw [hW_def (waveIdxEquiv idx'), h1]; dsimp only [collarWaveProfile4, r_star, q]
        rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
      rw [← hw_eq]
      have h1 : ((W (waveIdxEquiv idx')).w t y φ ψ) ^ 2 ≤
          uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ := by
        unfold uncutoffVarWaveModeJet4D
        have hws_nn : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) *
            ((W (waveIdxEquiv idx')).ws t y φ ψ) ^ 2 := by positivity
        linarith [sq_nonneg (uncutoffVarWaveDt4D (W (waveIdxEquiv idx')) t y φ ψ),
          sq_nonneg ((W (waveIdxEquiv idx')).wy_norm t y φ ψ),
          sq_nonneg ((W (waveIdxEquiv idx')).wp_norm t y φ ψ)]
      have h2 : uncutoffVarWaveModeJet4D (W (waveIdxEquiv idx')) t y φ ψ ≤
          ∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ :=
        Finset.single_le_sum (f := fun i : Fin 256 => uncutoffVarWaveModeJet4D (W i) t y φ ψ)
          (fun i _ => uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ) (Finset.mem_univ _)
      have h3 : (∑ i : Fin 256, uncutoffVarWaveModeJet4D (W i) t y φ ψ) ≤
          uncutoffVarSystemJetDensity4D W U_tr t y φ ψ := by
        unfold uncutoffVarSystemJetDensity4D
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ((U_tr j).u t y φ ψ)]
      exact h1.trans (h2.trans h3)
    have hB_int_le : ∀ P Q : Fin 4,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2) ≤ J_int := by
      intro P Q
      have hB_fn : ∀ ψ : ℝ,
          tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q =
          collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q ψ := by
        intro ψ; unfold collarTransportRaw4
        rw [hΨ₀_eq ψ r_star hr_r0_mem q (hS2_S2 hq_S2)]
      simp_rw [hB_fn]
      have hraw_c : Continuous (fun ψ : ℝ =>
          collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q ψ) := by
        have hc := (hFU_sm (transportIdxEquiv (Sum.inl (P, Q)))).continuousOn.comp_continuous
          hmap_ψ hpt_dom
        refine hc.congr fun ψ => ?_
        dsimp only [Function.comp_apply, collarTransportProfile4, r_star]
        rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hraw_c.pow 2).intervalIntegrable 0 (2 * Real.pi))
        (hD_cont_ψ.intervalIntegrable 0 (2 * Real.pi)) fun ψ _ => ?_
      refine (hU_pt_le_J (Sum.inl (P, Q)) ψ).trans ?_
      unfold uncutoffVarSystemJetDensity4D
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ]
    have hsum_B : (∑ P : Fin 4, ∑ Q : Fin 4,
        (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (tensorFrame11 (collarPhaseFrameMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (collarPhaseFrameInvMat4 T Z L₀ Ω_rot Ψ₀ r_star q ψ)
            (ikDeformB4 g Z A_aux (ΦZ ψ (Ψ₀ r_star q))) P Q) ^ 2)) ≤ 16 * J_int := by
      refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ => hB_int_le P Q).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; linarith
    calc (∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
        ≤ 2 * J_int + 512 * C_geom ^ 2 * (16 * J_int) := by
          have hm := mul_le_mul_of_nonneg_left hsum_B (by positivity : (0 : ℝ) ≤ 512 * C_geom ^ 2)
          linarith
      _ = (2 + 8192 * C_geom ^ 2) * J_int := by ring
  have hI1_le : (∫ ψ in (0 : ℝ)..(2 * Real.pi),
      ∑ idx' : WaveIdx4, (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2) ≤
      (256 * (2 + 8192 * C_geom ^ 2)) * J_int := by
    rw [intervalIntegral.integral_finsetSum
      (f := fun idx' ψ => (collarWeylRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ idx' r_star q ψ) ^ 2)
      fun idx' _ => ((hWraw_cont idx').pow 2).intervalIntegrable 0 (2 * Real.pi)]
    refine (Finset.sum_le_sum fun idx' _ => hW_idx_int_le idx').trans ?_
    have hc : (Fintype.card WaveIdx4 : ℝ) = 256 := by
      simp only [WaveIdx4, Fintype.card_prod, Fintype.card_fin]
      norm_num
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    linarith
  -- Bound I3: 2π * (3 * A_3^2 * (circleAvg S_B)^2) ≤ 3 * A_3^2 * 8704 * J_int
  have hSB_cont : Continuous S_B := by
    have hraw_cont : ∀ tidx : TransportIdx4,
        Continuous (fun θ : ℝ =>
          |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ tidx r_star q θ|) := by
      intro tidx
      have hc := (hFU_sm (transportIdxEquiv tidx)).continuousOn.comp_continuous hmap_ψ hpt_dom
      refine continuous_abs.comp (hc.congr fun θ => ?_)
      dsimp only [Function.comp_apply, collarTransportProfile4, r_star]
      rw [Equiv.symm_apply_apply, unitSphereProj3_eq_self hq_S2]
    dsimp only [S_B]
    exact (continuous_finsetSum Finset.univ fun P _ =>
      continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inl (P, Q))).add
      (continuous_finsetSum Finset.univ fun P _ =>
        continuous_finsetSum Finset.univ fun C_k _ =>
          continuous_finsetSum Finset.univ fun Q _ => hraw_cont (Sum.inr (Sum.inl (C_k, P, Q))))
  have hSB_sq_le : ∀ θ : ℝ, (S_B θ) ^ 2 ≤ 8704 * uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
    intro θ
    dsimp only [S_B]
    set B0 := ∑ P : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ|
    set B1 := ∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
      |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ|
    have h2 : (B0 + B1) ^ 2 ≤ 2 * B0 ^ 2 + 2 * B1 ^ 2 := sq_add2_le_cl B0 B1
    have hB0_sq : B0 ^ 2 ≤ 256 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
      dsimp only [B0]
      have s1 := sq_sum_univ_le_card_mul_sum_sq (fun pq : Fin 4 × Fin 4 =>
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl pq) r_star q θ|)
      have hcard2 : (Fintype.card (Fin 4 × Fin 4) : ℝ) = 16 := by simp
      rw [hcard2, Fintype.sum_prod_type] at s1
      simp only [sq_abs, Fintype.sum_prod_type] at s1
      have s2 : (∑ P : Fin 4, ∑ Q : Fin 4,
          (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀ (Sum.inl (P, Q)) r_star q θ) ^ 2) ≤
          16 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
        refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ =>
          hU_pt_le_J (Sum.inl (P, Q)) θ).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; linarith
      linarith
    have hB1_sq : B1 ^ 2 ≤ 4096 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
      dsimp only [B1]
      have s1 := sq_sum_univ_le_card_mul_sum_sq (fun pcq : Fin 4 × Fin 4 × Fin 4 =>
        |collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
          (Sum.inr (Sum.inl (pcq.2.1, pcq.1, pcq.2.2))) r_star q θ|)
      have hcard3 : (Fintype.card (Fin 4 × Fin 4 × Fin 4) : ℝ) = 64 := by simp
      rw [hcard3, Fintype.sum_prod_type] at s1
      simp only [sq_abs, Fintype.sum_prod_type] at s1
      have s2 : (∑ P : Fin 4, ∑ C_k : Fin 4, ∑ Q : Fin 4,
          (collarTransportRaw4 g T Z L₀ A_aux Ω_rot Ψ₀
            (Sum.inr (Sum.inl (C_k, P, Q))) r_star q θ) ^ 2) ≤
          64 * ∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2 := by
        refine (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun C_k _ =>
          Finset.sum_le_sum fun Q _ => hU_pt_le_J (Sum.inr (Sum.inl (C_k, P, Q))) θ).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; linarith
      linarith
    have hU_le_D : (∑ j : Fin 480, ((U_tr j).u t y φ θ) ^ 2) ≤
        uncutoffVarSystemJetDensity4D W U_tr t y φ θ := by
      unfold uncutoffVarSystemJetDensity4D
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        uncutoffVarWaveModeJet4D_nonneg (W i) t y φ θ]
    linarith
  have hI3_le : 2 * Real.pi * ((3 * A_3 ^ 2) * (circleAvg S_B) ^ 2) ≤
      (3 * A_3 ^ 2 * 8704) * J_int := by
    have hcs := circleAvg_sq_mul_two_pi_le_l2 hSB_cont
    have hint_SB : (∫ θ in (0 : ℝ)..(2 * Real.pi), (S_B θ) ^ 2) ≤ 8704 * J_int := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hSB_cont.pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((continuous_const.mul hD_cont_ψ).intervalIntegrable 0 (2 * Real.pi))
        fun θ _ => hSB_sq_le θ
    have h1 : 2 * Real.pi * (circleAvg S_B) ^ 2 ≤ 8704 * J_int := hcs.trans hint_SB
    have hre : 2 * Real.pi * ((3 * A_3 ^ 2) * (circleAvg S_B) ^ 2) =
        (3 * A_3 ^ 2) * (2 * Real.pi * (circleAvg S_B) ^ 2) := by ring
    rw [hre]
    calc (3 * A_3 ^ 2) * (2 * Real.pi * (circleAvg S_B) ^ 2)
        ≤ (3 * A_3 ^ 2) * (8704 * J_int) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 * A_3 ^ 2 * 8704) * J_int := by ring
  have hI1_mul := mul_le_mul_of_nonneg_left hI1_le (by positivity : (0 : ℝ) ≤ 3 * A_1 ^ 2 * 256)
  dsimp only [C_dW, J_int, r_star, q] at hint_mono hI1_mul hI3_le ⊢
  linarith

end TruthMines.RotatingDegenerateHawkingRigidity
