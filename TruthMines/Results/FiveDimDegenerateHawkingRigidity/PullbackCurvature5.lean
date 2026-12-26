/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Coordinate Riemann & Ricci Pullback Laws and 5D Gaussian-Null Matrix Inverse

Builds directly on `TruthMines.Core.Geometry.Lorentzian.CoordinatePullback` (`christoffel_pullback`)
to establish:

1. **`riemann_pullback` & `ricci_pullback`**: finite-coordinate transformation laws for
   `Coordinate.riemann` and `Coordinate.ricci` under any smooth map `F : E → E` with
   `g(x) = J(x)ᵀ G(F(x)) J(x)`, proved generically over `[Fintype ι] [DecidableEq ι]` without
   coordinate case explosion.
2. **`ricci5_eq_zero_of_dense_chart_pullback`**: pure-vacuum (`Ric = 0`) transfer from dense local
   Gaussian-null charts to ambient `Vec5` collars across polar/axis coordinate loci.
3. **`gncBlockMat5` & `gncBlockInvMat5`**: exact closed-form `5 × 5` Gaussian-null matrix inverse
   valid for arbitrary `3 × 3` spatial blocks `γ` (`det(g) = -det(γ)`, `g^{00} = 0`, `g^{0A} = 0`,
   `g^{01} = 1`, `g^{1A} = -(γ⁻¹ b)_A`, `g^{11} = -g_{00} + bᵀ γ⁻¹ b`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Generic Finite-Coordinate Riemann and Ricci Pullback Laws -/

section GenericPullback

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma partialAlong_const (e : ι → E) (a : ι) (c : ℝ) (x : E) :
    Coordinate.partialAlong e a (fun _ => c) x = 0 := by
  unfold Coordinate.partialAlong
  simp

lemma partialAlong_add (e : ι → E) {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (a : ι) :
    Coordinate.partialAlong e a (fun z => f₁ z + f₂ z) x =
      Coordinate.partialAlong e a f₁ x + Coordinate.partialAlong e a f₂ x := by
  unfold Coordinate.partialAlong
  rw [fderiv_fun_add h₁ h₂]
  rfl

lemma partialAlong_sub (e : ι → E) {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (a : ι) :
    Coordinate.partialAlong e a (fun z => f₁ z - f₂ z) x =
      Coordinate.partialAlong e a f₁ x - Coordinate.partialAlong e a f₂ x := by
  unfold Coordinate.partialAlong
  rw [fderiv_fun_sub h₁ h₂]
  rfl

lemma partialAlong_mul (e : ι → E) {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (a : ι) :
    Coordinate.partialAlong e a (fun z => f₁ z * f₂ z) x =
      Coordinate.partialAlong e a f₁ x * f₂ x + f₁ x * Coordinate.partialAlong e a f₂ x := by
  unfold Coordinate.partialAlong
  rw [fderiv_fun_mul h₁ h₂]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma partialAlong_sum {α : Type*} (e : ι → E) (s : Finset α) {f : α → E → ℝ} {x : E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (a : ι) :
    Coordinate.partialAlong e a (fun z => ∑ k ∈ s, f k z) x =
      ∑ k ∈ s, Coordinate.partialAlong e a (f k) x := by
  unfold Coordinate.partialAlong
  rw [fderiv_fun_sum hf]
  simp

lemma partialAlong_congr_nhds (e : ι → E) {f₁ f₂ : E → ℝ} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (a : ι) :
    Coordinate.partialAlong e a f₁ x = Coordinate.partialAlong e a f₂ x := by
  unfold Coordinate.partialAlong
  rw [hev.fderiv_eq]

lemma smooth_jacobian_entry (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    {U : Set E} (hu : IsOpen U) {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (k b : ι) :
    ContDiffOn ℝ ∞ (fun z => Coordinate.jacobian e π F z k b) U := by
  unfold Coordinate.jacobian Coordinate.partialAlong
  exact (((π k).contDiff.comp_contDiffOn hf).fderiv_of_isOpen hu (by simp)).clm_apply
    contDiffOn_const

lemma partialAlong_comp [Fintype ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ ∞ φ V)
    {x : E} (hx : x ∈ U) (c : ι) :
    Coordinate.partialAlong e c (fun z => φ (F z)) x =
      ∑ m, Coordinate.jacobian e π F x m c * Coordinate.partialAlong e m φ (F x) := by
  have hF : DifferentiableAt ℝ F x := (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hy : DifferentiableAt ℝ φ (F x) :=
    (hφ.contDiffAt (hv.mem_nhds (hm hx))).differentiableAt (by simp)
  unfold Coordinate.partialAlong
  change fderiv ℝ (φ ∘ F) x (e c) = _
  rw [fderiv_comp x hy hF, ContinuousLinearMap.comp_apply, hframe (fderiv ℝ F x (e c)), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : π m (fderiv ℝ F x (e c)) = Coordinate.jacobian e π F x m c :=
    (congr_arg (fun L => L (e c)) ((π m).hasFDerivAt.comp x hF.hasFDerivAt).fderiv).symm
  rw [map_smul, he]
  rfl

/-- **Finite-Coordinate Riemann Tensor Pullback Identity**:
under `g(z) = J(z)ᵀ G(F(z)) J(z)`, `J(x)` intertwines `Coordinate.riemann` of `g` and `G` without
requiring an inverse map `F⁻¹`. -/
theorem riemann_pullback [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hdet_G : ∀ y ∈ V, (G y).det ≠ 0)
    {x : E} (hx : x ∈ U) (k b c a : ι) :
    (∑ s, Coordinate.jacobian e π F x k s *
      Coordinate.riemann (Coordinate.partialAlong e)
        (Coordinate.christoffel (Coordinate.partialAlong e) g) x s b c a) =
      ∑ p, ∑ i, ∑ q,
        Coordinate.jacobian e π F x p c *
        Coordinate.jacobian e π F x i a *
        Coordinate.jacobian e π F x q b *
          Coordinate.riemann (Coordinate.partialAlong e)
            (Coordinate.christoffel (Coordinate.partialAlong e) G) (F x) k q p i := by
  set D := Coordinate.partialAlong e
  set J := Coordinate.jacobian e π F
  set Γg := Coordinate.christoffel D g
  set ΓG := Coordinate.christoffel D G
  have hJ_sm : ∀ m r : ι, ContDiffOn ℝ ∞ (fun z => J z m r) U :=
    fun m r => smooth_jacobian_entry e π hu hf m r
  have hΓg_sm : ∀ r p q : ι, ContDiffOn ℝ ∞ (fun z => Γg z r p q) U :=
    fun r p q => Coordinate.smooth_christoffel e hu hg hdet_g r p q
  have hΓG_sm : ∀ r p q : ι, ContDiffOn ℝ ∞ (fun y => ΓG y r p q) V :=
    fun r p q => Coordinate.smooth_christoffel e hv hG hdet_G r p q
  have hJ_diff : ∀ m r : ι, DifferentiableAt ℝ (fun z => J z m r) x := fun m r =>
    ((hJ_sm m r).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hΓg_diff : ∀ r p q : ι, DifferentiableAt ℝ (fun z => Γg z r p q) x := fun r p q =>
    ((hΓg_sm r p q).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hΓGF_diff : ∀ r p q : ι, DifferentiableAt ℝ (fun z => ΓG (F z) r p q) x := fun r p q =>
    (((hΓG_sm r p q).comp hf hm).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hd2 : ∀ u₁ u₂ : ι,
      D u₁ (D u₂ (fun z => J z k b)) x =
        (∑ s, (D u₁ (fun z => J z k s) x * Γg x s u₂ b +
               J x k s * D u₁ (fun z => Γg z s u₂ b) x)) -
        (∑ i, ∑ q,
          ((∑ p, J x p u₁ * D p (fun y => ΓG y k i q) (F x)) * J x i u₂ * J x q b +
           ΓG (F x) k i q * D u₁ (fun z => J z i u₂) x * J x q b +
           ΓG (F x) k i q * J x i u₂ * D u₁ (fun z => J z q b) x)) := by
    intro u₁ u₂
    have hev : D u₂ (fun z => J z k b) =ᶠ[𝓝 x]
        fun z => (∑ s, J z k s * Γg z s u₂ b) -
          ∑ i, ∑ q, ΓG (F z) k i q * J z i u₂ * J z q b := by
      filter_upwards [hu.mem_nhds hx] with z hz
      exact Coordinate.christoffel_pullback e π hframe hu hv hf hm hG hs hpb hz
        (hdet_g z hz) (hdet_G (F z) (hm hz)) k u₂ b
    have hcongr : D u₁ (D u₂ (fun z => J z k b)) x =
        D u₁ (fun z => (∑ s, J z k s * Γg z s u₂ b) -
          ∑ i, ∑ q, ΓG (F z) k i q * J z i u₂ * J z q b) x :=
      partialAlong_congr_nhds e hev u₁
    rw [hcongr]
    have hd_s1 : DifferentiableAt ℝ (fun z => ∑ s, J z k s * Γg z s u₂ b) x :=
      DifferentiableAt.fun_sum fun s _ => (hJ_diff k s).fun_mul (hΓg_diff s u₂ b)
    have hd_s2 : DifferentiableAt ℝ
        (fun z => ∑ i, ∑ q, ΓG (F z) k i q * J z i u₂ * J z q b) x :=
      DifferentiableAt.fun_sum fun i _ =>
        DifferentiableAt.fun_sum fun q _ =>
          ((hΓGF_diff k i q).fun_mul (hJ_diff i u₂)).fun_mul (hJ_diff q b)
    rw [show D = Coordinate.partialAlong e from rfl]
    rw [partialAlong_sub e hd_s1 hd_s2 u₁]
    congr 1
    · rw [partialAlong_sum e univ (fun s _ => (hJ_diff k s).fun_mul (hΓg_diff s u₂ b)) u₁]
      exact Finset.sum_congr rfl fun s _ =>
        partialAlong_mul e (hJ_diff k s) (hΓg_diff s u₂ b) u₁
    · rw [partialAlong_sum e univ (fun i _ =>
        DifferentiableAt.fun_sum fun q _ =>
          ((hΓGF_diff k i q).fun_mul (hJ_diff i u₂)).fun_mul (hJ_diff q b)) u₁]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialAlong_sum e univ (fun q _ =>
        ((hΓGF_diff k i q).fun_mul (hJ_diff i u₂)).fun_mul (hJ_diff q b)) u₁]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [partialAlong_mul e ((hΓGF_diff k i q).fun_mul (hJ_diff i u₂)) (hJ_diff q b) u₁,
          partialAlong_mul e (hΓGF_diff k i q) (hJ_diff i u₂) u₁,
          partialAlong_comp e π hframe hu hv hf hm (hΓG_sm k i q) hx u₁]
      change _ = ((∑ p, J x p u₁ * D p (fun y => ΓG y k i q) (F x)) * J x i u₂ * J x q b +
        ΓG (F x) k i q * D u₁ (fun z => J z i u₂) x * J x q b +
        ΓG (F x) k i q * J x i u₂ * D u₁ (fun z => J z q b) x)
      ring
  have hcomm_J : D c (D a (fun z => J z k b)) x = D a (D c (fun z => J z k b)) x :=
    Coordinate.partial_comm e hu (hJ_sm k b) hx c a
  have hJ_symm : ∀ m u₁ u₂ : ι,
      D u₁ (fun z => J z m u₂) x = D u₂ (fun z => J z m u₁) x :=
    fun m u₁ u₂ => Coordinate.partial_comm e hu ((π m).contDiff.comp_contDiffOn hf) hx u₁ u₂
  have hpb_x : ∀ m u₁ u₂ : ι,
      D u₁ (fun z => J z m u₂) x =
        (∑ r, J x m r * Γg x r u₁ u₂) -
        ∑ p, ∑ q, ΓG (F x) m p q * J x p u₁ * J x q u₂ :=
    fun m u₁ u₂ => Coordinate.christoffel_pullback e π hframe hu hv hf hm hG hs hpb hx
      (hdet_g x hx) (hdet_G (F x) (hm hx)) m u₁ u₂
  have hzero : D c (D a (fun z => J z k b)) x - D a (D c (fun z => J z k b)) x = 0 :=
    sub_eq_zero.mpr hcomm_J
  rw [hd2 c a, hd2 a c] at hzero
  have hT3_eq :
      (∑ i, ∑ q, ΓG (F x) k i q * D c (fun z => J z i a) x * J x q b) =
      (∑ i, ∑ q, ΓG (F x) k i q * D a (fun z => J z i c) x * J x q b) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hJ_symm i c a]
  -- Clean sum-reindexing helper via Fintype.sum_prod_type:
  have hA : ∀ u₁ u₂ : ι,
      (∑ s, D u₁ (fun z => J z k s) x * Γg x s u₂ b) +
      (∑ i, ∑ q, ΓG (F x) k i q * J x i u₁ * D u₂ (fun z => J z q b) x) =
      (∑ s, J x k s * (∑ r, Γg x s u₁ r * Γg x r u₂ b)) -
      (∑ p, ∑ i, ∑ q, J x p u₁ * J x i u₂ * J x q b *
        (∑ j, ΓG (F x) k p j * ΓG (F x) j i q)) := by
    intro u₁ u₂
    simp_rw [hpb_x k u₁ _, hpb_x _ u₂ b, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have hcross :
        (∑ s, (∑ p, ∑ q, ΓG (F x) k p q * J x p u₁ * J x q s) * Γg x s u₂ b) =
        (∑ i, ∑ q, ΓG (F x) k i q * J x i u₁ * (∑ r, J x q r * Γg x r u₂ b)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
    have hmain1 :
        (∑ s, (∑ r, J x k r * Γg x r u₁ s) * Γg x s u₂ b) =
        (∑ s, J x k s * (∑ r, Γg x s u₁ r * Γg x r u₂ b)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    have hmain2 :
        (∑ p, ∑ j, ΓG (F x) k p j * J x p u₁ *
          (∑ i, ∑ q, ΓG (F x) j i q * J x i u₂ * J x q b)) =
        (∑ p, ∑ i, ∑ q, J x p u₁ * J x i u₂ * J x q b *
          (∑ j, ΓG (F x) k p j * ΓG (F x) j i q)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hmain1, hcross, hmain2]
    ring
  have hA1 := hA c a
  have hA2_raw := hA a c
  have hA2_swap :
      (∑ p, ∑ i, ∑ q, J x p a * J x i c * J x q b *
        (∑ j, ΓG (F x) k p j * ΓG (F x) j i q)) =
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b *
        (∑ j, ΓG (F x) k i j * ΓG (F x) j p q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have hA2 :
      (∑ s, D a (fun z => J z k s) x * Γg x s c b) +
      (∑ i, ∑ q, ΓG (F x) k i q * J x i a * D c (fun z => J z q b) x) =
      (∑ s, J x k s * (∑ r, Γg x s a r * Γg x r c b)) -
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b *
        (∑ j, ΓG (F x) k i j * ΓG (F x) j p q)) := by
    rw [hA2_raw, hA2_swap]
  have hD_G : ∀ u₁ u₂ : ι,
      (∑ i, ∑ q, (∑ p, J x p u₁ * D p (fun y => ΓG y k i q) (F x)) * J x i u₂ * J x q b) =
      (∑ p, ∑ i, ∑ q, J x p u₁ * J x i u₂ * J x q b * D p (fun y => ΓG y k i q) (F x)) := by
    intro u₁ u₂
    simp_rw [Finset.sum_mul]
    trans (∑ i, ∑ p, ∑ q, (J x p u₁ * D p (fun y => ΓG y k i q) (F x)) * J x i u₂ * J x q b)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun q _ => by ring
  have hD_G1 := hD_G c a
  have hD_G2_raw := hD_G a c
  have hD_G2_swap :
      (∑ p, ∑ i, ∑ q, J x p a * J x i c * J x q b * D p (fun y => ΓG y k i q) (F x)) =
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b * D i (fun y => ΓG y k p q) (F x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have hD_G2 :
      (∑ i, ∑ q, (∑ p, J x p a * D p (fun y => ΓG y k i q) (F x)) * J x i c * J x q b) =
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b * D i (fun y => ΓG y k p q) (F x)) :=
    hD_G2_raw.trans hD_G2_swap
  have hR_g :
      (∑ s, J x k s * Coordinate.riemann D Γg x s b c a) =
      (∑ s, J x k s * D c (fun z => Γg z s a b) x) -
      (∑ s, J x k s * D a (fun z => Γg z s c b) x) +
      (∑ s, J x k s * (∑ r, Γg x s c r * Γg x r a b)) -
      (∑ s, J x k s * (∑ r, Γg x s a r * Γg x r c b)) := by
    unfold Coordinate.riemann
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  have hR_G :
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b * Coordinate.riemann D ΓG (F x) k q p i) =
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b * D p (fun y => ΓG y k i q) (F x)) -
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b * D i (fun y => ΓG y k p q) (F x)) +
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b *
        (∑ j, ΓG (F x) k p j * ΓG (F x) j i q)) -
      (∑ p, ∑ i, ∑ q, J x p c * J x i a * J x q b *
        (∑ j, ΓG (F x) k i j * ΓG (F x) j p q)) := by
    unfold Coordinate.riemann
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  simp only [Finset.sum_add_distrib] at hzero
  linear_combination hzero + hT3_eq - hA1 + hA2 + hR_g - hR_G + hD_G1 - hD_G2

/-- **Finite-Coordinate Ricci Tensor Pullback Identity**:
whenever `g(z) = J(z)ᵀ G(F(z)) J(z)` with `det(g(x)) ≠ 0` and `det(G(F(x))) ≠ 0`,
`ricci_g(x) = J(x)ᵀ ricci_G(F(x)) J(x)`. -/
theorem ricci_pullback [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hdet_G : ∀ y ∈ V, (G y).det ≠ 0)
    {x : E} (hx : x ∈ U) (b a : ι) :
    Coordinate.ricci
        (Coordinate.riemann (Coordinate.partialAlong e)
          (Coordinate.christoffel (Coordinate.partialAlong e) g)) x b a =
      ∑ q, ∑ i,
        Coordinate.ricci
          (Coordinate.riemann (Coordinate.partialAlong e)
            (Coordinate.christoffel (Coordinate.partialAlong e) G)) (F x) q i *
          Coordinate.jacobian e π F x q b *
          Coordinate.jacobian e π F x i a := by
  set D := Coordinate.partialAlong e
  set J := Coordinate.jacobian e π F x
  have hdetJ : J.det ≠ 0 := by
    have hd := congrArg Matrix.det (hpb x hx)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro hz
    apply hdet_g x hx
    rw [hd]; change J.det * _ * J.det = 0; rw [hz]; ring
  have hJi_J : J⁻¹ * J = 1 :=
    Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdetJ)
  have hJ_Ji : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdetJ)
  let Rg := Coordinate.riemann D (Coordinate.christoffel D g) x
  let RG := Coordinate.riemann D (Coordinate.christoffel D G) (F x)
  have hriem : ∀ k c : ι,
      (∑ s, J k s * Rg s b c a) =
        ∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i :=
    fun k c => riemann_pullback e π hframe hu hv hf hm hG hs hg hpb hdet_g hdet_G hx k b c a
  have hstep : ∀ c : ι,
      Rg c b c a =
        ∑ k, J⁻¹ c k * (∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i) := by
    intro c
    have h1 : Rg c b c a = ∑ s, (J⁻¹ * J) c s * Rg s b c a := by
      rw [hJi_J]; simp [Matrix.one_apply]
    rw [h1]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (∑ s, J⁻¹ c k * J k s * Rg s b c a) = J⁻¹ c k * ∑ s, J k s * Rg s b c a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2, hriem k c]
  unfold Coordinate.ricci
  change (∑ c, Rg c b c a) = ∑ q, ∑ i, (∑ p, RG p q p i) * J q b * J i a
  simp_rw [hstep]
  -- Move ∑ c inside ∑ q, ∑ i, ∑ p, ∑ k via Fintype.sum_prod_type equivalence:
  have hreorder :
      (∑ c, ∑ k, J⁻¹ c k * ∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i) =
      ∑ q, ∑ i, ∑ p, ∑ k, ((∑ c, J p c * J⁻¹ c k) * RG k q p i * J q b * J i a) := by
    let e5_ok : (ι × ι) × (ι × ι × ι) ≃ (ι × ι × ι × ι) × ι :=
      { toFun := fun x => ((x.2.2.2, x.2.2.1, x.2.1, x.1.2), x.1.1)
        invFun := fun y => ((y.2, y.1.2.2.2), (y.1.2.2.1, y.1.2.1, y.1.1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    have hL :
        (∑ c, ∑ k, J⁻¹ c k * ∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i) =
        ∑ x : (ι × ι) × (ι × ι × ι),
          J⁻¹ x.1.1 x.1.2 * (J x.2.1 x.1.1 * J x.2.2.1 a * J x.2.2.2 b *
            RG x.1.2 x.2.2.2 x.2.1 x.2.2.1) := by
      simp_rw [Finset.mul_sum]
      simp only [Fintype.sum_prod_type]
    have hR :
        (∑ q, ∑ i, ∑ p, ∑ k, ((∑ c, J p c * J⁻¹ c k) * RG k q p i * J q b * J i a)) =
        ∑ y : (ι × ι × ι × ι) × ι,
          J y.1.2.2.1 y.2 * J⁻¹ y.2 y.1.2.2.2 * RG y.1.2.2.2 y.1.1 y.1.2.2.1 y.1.2.1 *
            J y.1.1 b * J y.1.2.1 a := by
      simp_rw [Finset.sum_mul]
      simp only [Fintype.sum_prod_type]
    rw [hL, hR, ← e5_ok.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [e5_ok]
    ring
  rw [hreorder]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  have hrhs_expand :
      (∑ p, RG p q p i) * J q b * J i a = ∑ p, (RG p q p i * (J q b * J i a)) := by
    rw [mul_assoc, Finset.sum_mul]
  rw [hrhs_expand]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpk : ∀ k : ι, (∑ c, J p c * J⁻¹ c k) = if p = k then (1 : ℝ) else 0 := by
    intro k
    have h1 : (∑ c, J p c * J⁻¹ c k) = (J * J⁻¹) p k := rfl
    rw [h1, hJ_Ji, Matrix.one_apply]
  trans ((∑ k, (if p = k then (1 : ℝ) else 0) * RG k q p i) * (J q b * J i a))
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpk k]; ring
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end GenericPullback

/-! ### 2. Smoothness of `ricci5`, `Vec5` Frame Reconstruction, and Dense-Chart Vacuum Transfer -/

lemma vec5_eq_sum_proj_basis (u : Vec5) :
    u = ∑ μ : Fin 5, proj5CLM μ u • basisVec5 μ := by
  ext ν
  simp [proj5CLM, basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
  fin_cases ν <;> simp

/-- Smoothness of `ricci5 G` on any open set where `G` is `C^∞` and nonsingular. -/
theorem smooth_ricci5 {Ω : Set Vec5} (hOpen : IsOpen Ω)
    {G : Sym2Field5}
    (hG : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (G x).det ≠ 0) (μ ν : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ricci5 G x μ ν) Ω := by
  have hΓ : ∀ σ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel5 G x σ a b) Ω :=
    fun σ a b => Coordinate.smooth_christoffel basisVec5 hOpen hG hdet σ a b
  have hdΓ : ∀ c σ a b : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pderiv5 c (fun y => christoffel5 G y σ a b) x) Ω :=
    fun c σ a b =>
      ((hΓ σ a b).fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  unfold ricci5 Coordinate.ricci riemann5 Coordinate.riemann
  refine ContDiffOn.sum fun σ _ => ?_
  refine (((hdΓ σ σ ν μ).sub (hdΓ ν σ σ μ)).add ?_)
  exact ContDiffOn.sum fun lam _ =>
    ((hΓ σ σ lam).mul (hΓ lam ν μ)).sub ((hΓ σ ν lam).mul (hΓ lam σ μ))

/-- If `G` is `C^∞`, symmetric, and nonsingular on `IsOpen Ω`, and pulls back via `F` on `IsOpen U`
(`MapsTo F U Ω`, `closure (F '' U) ⊇ Ω`) to a nonsingular chart metric `g` with `ricci5 g = 0` on
`U`, then `ricci5 G y μ ν = 0` everywhere on `Ω` (including across polar/axis coordinate loci). -/
theorem ricci5_eq_zero_of_dense_chart_pullback
    {U Ω : Set Vec5} (hu : IsOpen U) (hΩ : IsOpen Ω)
    {F : Vec5 → Vec5} (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hm : MapsTo F U Ω)
    (hdense : Ω ⊆ closure (F '' U))
    {G g : Sym2Field5}
    (hG : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y μ ν) Ω)
    (hs : ∀ y ∈ Ω, (G y).IsSymm)
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hpb : ∀ z ∈ U, g z = pullbackSym2_5 F G z)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hdet_G : ∀ y ∈ Ω, (G y).det ≠ 0)
    (hric_g : ∀ z ∈ U, ∀ b a : Fin 5, ricci5 g z b a = 0) :
    ∀ y ∈ Ω, ∀ μ ν : Fin 5, ricci5 G y μ ν = 0 := by
  have hzero_on_img : ∀ z ∈ U, ∀ μ ν : Fin 5, ricci5 G (F z) μ ν = 0 := by
    intro z hz
    let J := jacobianMat5 F z
    have hdetJ : J.det ≠ 0 := by
      have hd := congrArg Matrix.det (hpb z hz)
      unfold pullbackSym2_5 at hd
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      intro h0
      apply hdet_g z hz
      rw [hd]; change J.det * _ * J.det = 0; rw [h0]; ring
    let Rmat : Matrix (Fin 5) (Fin 5) ℝ := fun q i => ricci5 G (F z) q i
    have hmat0 : J.transpose * Rmat * J = 0 := by
      ext b a
      simp only [Matrix.zero_apply]
      rw [Coordinate.pullback_entry Rmat J b a]
      have hpb_ric := ricci_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis
        hu hΩ hf hm hG hs hg hpb hdet_g hdet_G hz b a
      change (∑ q, ∑ i, ricci5 G (F z) q i * J q b * J i a) = 0
      have hpb_ric' : ricci5 g z b a = ∑ q, ∑ i, ricci5 G (F z) q i * J q b * J i a := hpb_ric
      rw [← hpb_ric']
      exact hric_g z hz b a
    have hJt_det_unit : IsUnit J.transpose.det :=
      isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    have hJ_det_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr hdetJ
    have hR0 : Rmat = 0 := by
      have h1 : (J.transpose)⁻¹ * (J.transpose * Rmat * J) * J⁻¹ = 0 := by
        rw [hmat0, Matrix.mul_zero, Matrix.zero_mul]
      have h2 : (J.transpose)⁻¹ * J.transpose = 1 :=
        Matrix.nonsing_inv_mul J.transpose hJt_det_unit
      have h3 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det_unit
      calc
        Rmat = 1 * Rmat * 1 := by simp
        _ = ((J.transpose)⁻¹ * J.transpose) * Rmat * (J * J⁻¹) := by rw [h2, h3]
        _ = (J.transpose)⁻¹ * (J.transpose * Rmat * J) * J⁻¹ := by simp [Matrix.mul_assoc]
        _ = 0 := h1
    intro μ ν
    exact congr_fun (congr_fun hR0 μ) ν
  intro y hy μ ν
  have hcont : ContinuousOn (fun w => ricci5 G w μ ν) Ω :=
    (smooth_ricci5 hΩ hG hdet_G μ ν).continuousOn
  have hy_cl : y ∈ closure (F '' U) := hdense hy
  rw [Metric.mem_closure_iff] at hy_cl
  by_contra hne
  have hpos : 0 < |ricci5 G y μ ν| := abs_pos.mpr hne
  have hcAt : ContinuousAt (fun w => ricci5 G w μ ν) y :=
    hcont.continuousAt (hΩ.mem_nhds hy)
  rw [Metric.continuousAt_iff] at hcAt
  obtain ⟨δ, hδ_pos, hδ⟩ := hcAt (|ricci5 G y μ ν| / 2) (half_pos hpos)
  obtain ⟨w, ⟨z, hzU, rfl⟩, hdist⟩ := hy_cl δ hδ_pos
  have hlt := hδ (dist_comm y (F z) ▸ hdist)
  rw [hzero_on_img z hzU μ ν, Real.dist_eq, zero_sub, abs_neg] at hlt
  linarith

/-! ### 3. Closed-Form `5 × 5` Gaussian-Null Block Matrix Inverse -/

/-- Spatial index inclusion `Fin 3 → Fin 5` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 4`). -/
def spatialIdx5 (a : Fin 3) : Fin 5 :=
  ⟨a.1 + 2, by omega⟩

/-- General `5 × 5` Gaussian-null matrix with `g_{00} = F`, `g_{01} = g_{10} = 1`, `g_{11} = 0`,
`g_{0, a+2} = g_{a+2, 0} = b a`, `g_{1, a+2} = g_{a+2, 1} = 0`, and spatial `3 × 3` block `γ`. -/
def gncBlockMat5 (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ := fun μ ν =>
  match μ, ν with
  | ⟨0, _⟩, ⟨0, _⟩ => F
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨k + 2, hk⟩ => b ⟨k, by omega⟩
  | ⟨k + 2, hk⟩, ⟨0, _⟩ => b ⟨k, by omega⟩
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => 0
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => 0
  | ⟨j + 2, hj⟩, ⟨k + 2, hk⟩ => γ ⟨j, by omega⟩ ⟨k, by omega⟩

/-- Exact closed-form inverse of `gncBlockMat5 F b γ` given `γinv = γ⁻¹`:
`g^{00} = 0`, `g^{01} = g^{10} = 1`, `g^{0, a+2} = 0`, `g^{1, a+2} = -(γ⁻¹ b)_a`,
`g^{11} = -F + bᵀ γ⁻¹ b`, and spatial block `γinv`. -/
def gncBlockInvMat5 (F : ℝ) (b : Fin 3 → ℝ) (γinv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let w : Fin 3 → ℝ := fun a => ∑ c : Fin 3, γinv a c * b c
  let g11 : ℝ := -F + ∑ a : Fin 3, b a * w a
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => g11
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => 0
    | ⟨_ + 2, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨k + 2, hk⟩ => -(∑ c : Fin 3, b c * γinv c ⟨k, by omega⟩)
    | ⟨j + 2, hj⟩, ⟨1, _⟩ => -w ⟨j, by omega⟩
    | ⟨j + 2, hj⟩, ⟨k + 2, hk⟩ => γinv ⟨j, by omega⟩ ⟨k, by omega⟩

theorem gncBlockMat5_mul_inv (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : γ.IsSymm) (hdet : γ.det ≠ 0) :
    gncBlockMat5 F b γ * gncBlockInvMat5 F b γ⁻¹ = 1 := by
  have hmul : γ * γ⁻¹ = 1 := Matrix.mul_nonsing_inv γ (isUnit_iff_ne_zero.mpr hdet)
  have hinvSymm : (γ⁻¹).IsSymm := hSymm.inv
  have hγs : ∀ i j : Fin 3, γ i j = γ j i := fun i j =>
    congr_fun (congr_fun hSymm j) i
  have his : ∀ i j : Fin 3, γ⁻¹ i j = γ⁻¹ j i := fun i j =>
    congr_fun (congr_fun hinvSymm j) i
  have hEntry : ∀ i j : Fin 3,
      γ i 0 * γ⁻¹ 0 j + γ i 1 * γ⁻¹ 1 j + γ i 2 * γ⁻¹ 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have h := congr_fun (congr_fun hmul i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have h00 : γ 0 0 * γ⁻¹ 0 0 + γ 0 1 * γ⁻¹ 0 1 + γ 0 2 * γ⁻¹ 0 2 = 1 := by
    simpa [his 1 0, his 2 0] using hEntry 0 0
  have h01 : γ 0 0 * γ⁻¹ 0 1 + γ 0 1 * γ⁻¹ 1 1 + γ 0 2 * γ⁻¹ 1 2 = 0 := by
    simpa [his 2 1] using hEntry 0 1
  have h02 : γ 0 0 * γ⁻¹ 0 2 + γ 0 1 * γ⁻¹ 1 2 + γ 0 2 * γ⁻¹ 2 2 = 0 := by
    simpa using hEntry 0 2
  have h10 : γ 0 1 * γ⁻¹ 0 0 + γ 1 1 * γ⁻¹ 0 1 + γ 1 2 * γ⁻¹ 0 2 = 0 := by
    simpa [hγs 1 0, his 1 0, his 2 0] using hEntry 1 0
  have h11 : γ 0 1 * γ⁻¹ 0 1 + γ 1 1 * γ⁻¹ 1 1 + γ 1 2 * γ⁻¹ 1 2 = 1 := by
    simpa [hγs 1 0, his 2 1] using hEntry 1 1
  have h12 : γ 0 1 * γ⁻¹ 0 2 + γ 1 1 * γ⁻¹ 1 2 + γ 1 2 * γ⁻¹ 2 2 = 0 := by
    simpa [hγs 1 0] using hEntry 1 2
  have h20 : γ 0 2 * γ⁻¹ 0 0 + γ 1 2 * γ⁻¹ 0 1 + γ 2 2 * γ⁻¹ 0 2 = 0 := by
    simpa [hγs 2 0, hγs 2 1, his 1 0, his 2 0] using hEntry 2 0
  have h21 : γ 0 2 * γ⁻¹ 0 1 + γ 1 2 * γ⁻¹ 1 1 + γ 2 2 * γ⁻¹ 1 2 = 0 := by
    simpa [hγs 2 0, hγs 2 1, his 2 1] using hEntry 2 1
  have h22 : γ 0 2 * γ⁻¹ 0 2 + γ 1 2 * γ⁻¹ 1 2 + γ 2 2 * γ⁻¹ 2 2 = 1 := by
    simpa [hγs 2 0, hγs 2 1] using hEntry 2 2
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases μ <;> fin_cases ν <;>
    simp only [gncBlockMat5, gncBlockInvMat5, Fin.sum_univ_three, Matrix.one_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ite_true, ite_false, his 1 0, his 2 0, his 2 1, hγs 1 0, hγs 2 0, hγs 2 1]
  all_goals
    first
    | linear_combination -(b 0) * h00 - (b 1) * h01 - (b 2) * h02
    | linear_combination -(b 0) * h10 - (b 1) * h11 - (b 2) * h12
    | linear_combination -(b 0) * h20 - (b 1) * h21 - (b 2) * h22
    | linear_combination h00
    | linear_combination h01
    | linear_combination h02
    | linear_combination h10
    | linear_combination h11
    | linear_combination h12
    | linear_combination h20
    | linear_combination h21
    | linear_combination h22
    | ring

theorem gncBlockMat5_det (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (gncBlockMat5 F b γ).det = -γ.det := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, gncBlockMat5, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  rw [Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 0) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 1) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 2) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 3) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 4) Fin.succ)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, gncBlockMat5,
    Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num

theorem gncBlockMat5_inv_eq (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : γ.IsSymm) (hdet : γ.det ≠ 0) :
    (gncBlockMat5 F b γ)⁻¹ = gncBlockInvMat5 F b γ⁻¹ :=
  Matrix.inv_eq_right_inv (gncBlockMat5_mul_inv F b γ hSymm hdet)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
