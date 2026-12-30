/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinatePullback
import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-coordinate curvature pullback

The Riemann intertwining formula and Ricci pullback formula for arbitrary
finite coordinate index types extend the Levi-Civita transformation law
of `CoordinatePullback`. No smooth inverse map is assumed. A further
consequence transfers Ricci-flatness from dense nonsingular coordinate
charts to an open metric domain. The two horizon-rigidity results use
these same coordinate identities.

The MIT proofs are extracted from the established 5D degenerate Hawking
rigidity package; the dense-chart argument is stated in the general
coordinate frame already used by the two curvature laws.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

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

lemma partialAlong_comp_at [Fintype ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i) {F : E → E} {φ : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x) (hy : DifferentiableAt ℝ φ (F x)) (c : ι) :
    Coordinate.partialAlong e c (fun z => φ (F z)) x =
      ∑ m, Coordinate.jacobian e π F x m c * Coordinate.partialAlong e m φ (F x) := by
  unfold Coordinate.partialAlong
  change fderiv ℝ (φ ∘ F) x (e c) = _
  rw [fderiv_comp x hy hF, ContinuousLinearMap.comp_apply, hframe (fderiv ℝ F x (e c)), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : π m (fderiv ℝ F x (e c)) = Coordinate.jacobian e π F x m c :=
    (congr_arg (fun L => L (e c)) ((π m).hasFDerivAt.comp x hF.hasFDerivAt).fderiv).symm
  rw [map_smul, he]
  rfl

lemma partialAlong_comp [Fintype ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ ∞ φ V)
    {x : E} (hx : x ∈ U) (c : ι) :
    Coordinate.partialAlong e c (fun z => φ (F z)) x =
      ∑ m, Coordinate.jacobian e π F x m c * Coordinate.partialAlong e m φ (F x) :=
  partialAlong_comp_at e π hframe
    ((hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))
    ((hφ.contDiffAt (hv.mem_nhds (hm hx))).differentiableAt (by simp)) c

private lemma jacobian_entry_c2_at (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    {F : E → E} {x : E} (hf : ContDiffAt ℝ 3 F x) (k b : ι) :
    ContDiffAt ℝ 2 (fun z => Coordinate.jacobian e π F z k b) x := by
  unfold Coordinate.jacobian Coordinate.partialAlong
  exact (((π k).contDiff.contDiffAt.comp x hf).fderiv_right (m := 2) (by norm_num)).clm_apply
    contDiffAt_const

theorem christoffel_c1_at [Fintype ι] [DecidableEq ι] (e : ι → E)
    {G : E → Matrix ι ι ℝ} {x : E}
    (hG : ∀ a b, ContDiffAt ℝ 2 (fun y => G y a b) x) (hn : (G x).det ≠ 0)
    (a i j : ι) :
    ContDiffAt ℝ 1 (fun z => Coordinate.christoffel (Coordinate.partialAlong e) G z a i j) x := by
  have hp (k r s : ι) : ContDiffAt ℝ 1 (Coordinate.partialAlong e k (fun y => G y r s)) x :=
    ((hG r s).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hi (r s : ι) : ContDiffAt ℝ 1 (fun y => (G y)⁻¹ r s) x :=
    TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      (fun p q => (hG p q).of_le (by norm_num)) hn r s
  exact contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
    (hi a k).mul (((hp i j k).add (hp j i k)).sub (hp k i j)))

/-- **Finite-Coordinate Riemann Tensor Pullback Identity**:
under `g(z) = J(z)ᵀ G(F(z)) J(z)`, `J(x)` intertwines `Coordinate.riemann` of `g` and `G` without
requiring an inverse map `F⁻¹`. -/
theorem riemann_pullback_c3 [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 3 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z => g z i j) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    {x : E} (hx : x ∈ U) (hdet_g : (g x).det ≠ 0)
    (hdet_G : (G (F x)).det ≠ 0) (k b c a : ι) :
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
  have hF_at : ContDiffAt ℝ 3 F x := hf.contDiffAt (hu.mem_nhds hx)
  have hF_diff := hF_at.differentiableAt (by norm_num)
  have hg_at (i j : ι) := (hg i j).contDiffAt (hu.mem_nhds hx)
  have hG_at (i j : ι) := (hG i j).contDiffAt (hv.mem_nhds (hm hx))
  have hJ_sm : ∀ m r : ι, ContDiffAt ℝ 2 (fun z => J z m r) x :=
    fun m r => jacobian_entry_c2_at e π hF_at m r
  have hΓg_sm : ∀ r p q : ι, ContDiffAt ℝ 1 (fun z => Γg z r p q) x :=
    fun r p q => christoffel_c1_at e hg_at hdet_g r p q
  have hΓG_sm : ∀ r p q : ι, ContDiffAt ℝ 1 (fun y => ΓG y r p q) (F x) :=
    fun r p q => christoffel_c1_at e hG_at hdet_G r p q
  have hJ_diff : ∀ m r : ι, DifferentiableAt ℝ (fun z => J z m r) x := fun m r =>
    (hJ_sm m r).differentiableAt (by norm_num)
  have hΓg_diff : ∀ r p q : ι, DifferentiableAt ℝ (fun z => Γg z r p q) x := fun r p q =>
    (hΓg_sm r p q).differentiableAt one_ne_zero
  have hΓGF_diff : ∀ r p q : ι, DifferentiableAt ℝ (fun z => ΓG (F z) r p q) x := fun r p q =>
    ((hΓG_sm r p q).differentiableAt one_ne_zero).comp x hF_diff
  have hdetg_ev : ∀ᶠ z in 𝓝 x, (g z).det ≠ 0 :=
    (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det hg_at).continuousAt.eventually_ne hdet_g
  have hdetG_ev : ∀ᶠ z in 𝓝 x, (G (F z)).det ≠ 0 :=
    hF_at.continuousAt.eventually
      ((TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det hG_at).continuousAt.eventually_ne hdet_G)
  have hf2 : ContDiffOn ℝ 2 F U := hf.of_le (by norm_num)
  have hGdiff (i j : ι) : DifferentiableOn ℝ (fun y => G y i j) V :=
    (hG i j).differentiableOn (by norm_num)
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
      filter_upwards [hu.mem_nhds hx,hdetg_ev,hdetG_ev] with z hz hdg hdG
      exact Coordinate.christoffel_pullback_c2 e π hframe hu hv hf2 hm hGdiff hs hpb hz
        hdg hdG k u₂ b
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
          partialAlong_comp_at e π hframe hF_diff ((hΓG_sm k i q).differentiableAt one_ne_zero) u₁]
      change _ = ((∑ p, J x p u₁ * D p (fun y => ΓG y k i q) (F x)) * J x i u₂ * J x q b +
        ΓG (F x) k i q * D u₁ (fun z => J z i u₂) x * J x q b +
        ΓG (F x) k i q * J x i u₂ * D u₁ (fun z => J z q b) x)
      ring
  have hcomm_J : D c (D a (fun z => J z k b)) x = D a (D c (fun z => J z k b)) x :=
    Coordinate.partial_comm_at e (hJ_sm k b) c a
  have hJ_symm : ∀ m u₁ u₂ : ι,
      D u₁ (fun z => J z m u₂) x = D u₂ (fun z => J z m u₁) x :=
    fun m u₁ u₂ => Coordinate.partial_comm_at e ((π m).contDiff.contDiffAt.comp x (hF_at.of_le (by norm_num))) u₁ u₂
  have hpb_x : ∀ m u₁ u₂ : ι,
      D u₁ (fun z => J z m u₂) x =
        (∑ r, J x m r * Γg x r u₁ u₂) -
        ∑ p, ∑ q, ΓG (F x) m p q * J x p u₁ * J x q u₂ :=
    fun m u₁ u₂ => Coordinate.christoffel_pullback_c2 e π hframe hu hv hf2 hm hGdiff hs hpb hx
      hdet_g hdet_G m u₁ u₂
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

/-- Smooth specialization, retaining the original interface. -/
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
            (Coordinate.christoffel (Coordinate.partialAlong e) G) (F x) k q p i :=
  riemann_pullback_c3 e π hframe hu hv (hf.of_le (by simp)) hm
    (fun i j => (hG i j).of_le (by simp)) hs (fun i j => (hg i j).of_le (by simp))
    hpb hx (hdet_g x hx) (hdet_G (F x) (hm hx)) k b c a


/-- A C³ coordinate map and C² tensor give a C² coordinate pullback. -/
theorem pullback_contDiffOn_c2 [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    {U V : Set E} (hu : IsOpen U) {F : E → E} (hf : ContDiffOn ℝ 3 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) V) (a b : ι) :
    ContDiffOn ℝ 2 (fun z => ((Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z) a b) U := by
  let J := Coordinate.jacobian e π F
  have hJ (i j : ι) : ContDiffOn ℝ 2 (fun z => J z i j) U :=
    fun z hz => (jacobian_entry_c2_at e π (hf.contDiffAt (hu.mem_nhds hz)) i j).contDiffWithinAt
  have hh : (fun z => ((J z).transpose * G (F z) * J z) a b) =
      fun z => ∑ i, ∑ j, G (F z) i j * J z i a * J z j b :=
    funext fun z => Coordinate.pullback_entry (G (F z)) (J z) a b
  change ContDiffOn ℝ 2 (fun z => ((J z).transpose * G (F z) * J z) a b) U
  rw [hh]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (((hG i j).comp (hf.of_le (by norm_num)) hm).mul (hJ i a)).mul (hJ j b)

/-- The finite-regularity intertwining law in its equivalent
inverse-Jacobian form. -/
theorem riemann_pullback_inverse_c3 [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 3 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z => g z i j) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    {x : E} (hx : x ∈ U) (hdet_g : (g x).det ≠ 0) (hdet_G : (G (F x)).det ≠ 0)
    (r b c a : ι) :
    Coordinate.riemann (Coordinate.partialAlong e)
        (Coordinate.christoffel (Coordinate.partialAlong e) g) x r b c a =
      ∑ k, (Coordinate.jacobian e π F x)⁻¹ r k * ∑ q, ∑ p, ∑ i,
        Coordinate.riemann (Coordinate.partialAlong e)
          (Coordinate.christoffel (Coordinate.partialAlong e) G) (F x) k q p i *
          Coordinate.jacobian e π F x q b * Coordinate.jacobian e π F x p c *
          Coordinate.jacobian e π F x i a := by
  set D := Coordinate.partialAlong e
  set J := Coordinate.jacobian e π F x
  let Rg := Coordinate.riemann D (Coordinate.christoffel D g) x
  let RG := Coordinate.riemann D (Coordinate.christoffel D G) (F x)
  have hdetJ : J.det ≠ 0 := by
    have hd := congrArg Matrix.det (hpb x hx)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro hz
    apply hdet_g
    rw [hd]; change J.det * _ * J.det = 0; rw [hz]; ring
  have hJi_J : J⁻¹ * J = 1 :=
    Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdetJ)
  have hriem (k : ι) : (∑ s, J k s * Rg s b c a) =
      ∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i :=
    riemann_pullback_c3 e π hframe hu hv hf hm hG hs hg hpb hx hdet_g hdet_G k b c a
  change Rg r b c a = ∑ k, J⁻¹ r k * ∑ q, ∑ p, ∑ i, RG k q p i * J q b * J p c * J i a
  have h1 : Rg r b c a = ∑ s, (J⁻¹ * J) r s * Rg s b c a := by
    rw [hJi_J]; simp [Matrix.one_apply]
  rw [h1]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (∑ s, J⁻¹ r k * J k s * Rg s b c a) = J⁻¹ r k * ∑ s, J k s * Rg s b c a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h2,hriem k]
  congr 1
  trans ∑ p, ∑ q, ∑ i, J p c * J i a * J q b * RG k q p i
  · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun i _ => by ring

/-- **Finite-Coordinate Ricci Tensor Pullback Identity**:
whenever `g(z) = J(z)ᵀ G(F(z)) J(z)` with `det(g(x)) ≠ 0` and `det(G(F(x))) ≠ 0`,
`ricci_g(x) = J(x)ᵀ ricci_G(F(x)) J(x)`. -/
theorem ricci_pullback_c3 [Fintype ι] [DecidableEq ι] (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 3 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ 2 (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm)
    {g : E → Matrix ι ι ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun z => g z i j) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    {x : E} (hx : x ∈ U) (hdet_g : (g x).det ≠ 0)
    (hdet_G : (G (F x)).det ≠ 0) (b a : ι) :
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
    apply hdet_g
    rw [hd]; change J.det * _ * J.det = 0; rw [hz]; ring
  have hJ_Ji : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdetJ)
  let Rg := Coordinate.riemann D (Coordinate.christoffel D g) x
  let RG := Coordinate.riemann D (Coordinate.christoffel D G) (F x)
  have hstep : ∀ c : ι,
      Rg c b c a =
        ∑ k, J⁻¹ c k * (∑ p, ∑ i, ∑ q, J p c * J i a * J q b * RG k q p i) := by
    intro c
    calc
      _ = ∑ k, J⁻¹ c k * ∑ q, ∑ p, ∑ i, RG k q p i * J q b * J p c * J i a :=
        riemann_pullback_inverse_c3 e π hframe hu hv hf hm hG hs hg hpb hx hdet_g hdet_G c b c a
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        trans ∑ p, ∑ q, ∑ i, RG k q p i * J q b * J p c * J i a
        · exact Finset.sum_comm
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring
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

/-- Smooth specialization, retaining the original interface. -/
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
          Coordinate.jacobian e π F x i a :=
  ricci_pullback_c3 e π hframe hu hv (hf.of_le (by simp)) hm
    (fun i j => (hG i j).of_le (by simp)) hs (fun i j => (hg i j).of_le (by simp))
    hpb hx (hdet_g x hx) (hdet_G (F x) (hm hx)) b a

end GenericPullback

section DenseCharts

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- Smoothness of a coordinate Riemann component on a smooth
nonsingular metric domain. -/
theorem smooth_riemann (e : ι → E) {Ω : Set E} (hOpen : IsOpen Ω)
    {G : E → Matrix ι ι ℝ}
    (hG : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (G x).det ≠ 0) (σ ρ μ ν : ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G) x σ ρ μ ν) Ω := by
  have hΓ : ∀ r a b : ι, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Coordinate.christoffel (Coordinate.partialAlong e) G x r a b) Ω :=
    fun r a b => Coordinate.smooth_christoffel e hOpen hG hdet r a b
  have hdΓ : ∀ c r a b : ι,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Coordinate.partialAlong e c
        (fun y => Coordinate.christoffel (Coordinate.partialAlong e) G y r a b) x) Ω :=
    fun c r a b =>
      ((hΓ r a b).fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  unfold Coordinate.riemann
  refine (((hdΓ μ σ ν ρ).sub (hdΓ ν σ μ ρ)).add ?_)
  exact ContDiffOn.sum fun lam _ =>
    ((hΓ σ μ lam).mul (hΓ lam ν ρ)).sub ((hΓ σ ν lam).mul (hΓ lam μ ρ))

/-- Smoothness of the coordinate Ricci curvature on any open set where the metric is smooth and nonsingular. -/
theorem smooth_ricci (e : ι → E) {Ω : Set E} (hOpen : IsOpen Ω)
    {G : E → Matrix ι ι ℝ}
    (hG : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (G x).det ≠ 0) (μ ν : ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) x μ ν) Ω := by
  unfold Coordinate.ricci
  exact ContDiffOn.sum fun σ _ => smooth_riemann e hOpen hG hdet σ μ σ ν

/-- A smooth symmetric nonsingular metric on an open domain is Ricci-flat if its
pullback under a smooth chart map with dense image is nonsingular and Ricci-flat.
The nondegenerate pullback ensures pointwise invertibility of the Jacobian, so
no global inverse chart or extension across a coordinate singularity is assumed. -/
theorem ricci_eq_zero_of_dense_chart_pullback
    (e : ι → E) (π : ι → E →L[ℝ] ℝ)
    (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U Ω : Set E} (hu : IsOpen U) (hΩ : IsOpen Ω)
    {F : E → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hm : MapsTo F U Ω)
    (hdense : Ω ⊆ closure (F '' U))
    {G g : E → Matrix ι ι ℝ}
    (hG : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y μ ν) Ω)
    (hs : ∀ y ∈ Ω, (G y).IsSymm)
    (hg : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    (hdet_g : ∀ z ∈ U, (g z).det ≠ 0)
    (hdet_G : ∀ y ∈ Ω, (G y).det ≠ 0)
    (hric_g : ∀ z ∈ U, ∀ b a : ι, Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) g)) z b a = 0) :
    ∀ y ∈ Ω, ∀ μ ν : ι, Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) y μ ν = 0 := by
  have hzero_on_img : ∀ z ∈ U, ∀ μ ν : ι, Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) (F z) μ ν = 0 := by
    intro z hz
    let J := Coordinate.jacobian e π F z
    have hdetJ : J.det ≠ 0 := by
      have hd := congrArg Matrix.det (hpb z hz)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      intro h0
      apply hdet_g z hz
      rw [hd]; change J.det * _ * J.det = 0; rw [h0]; ring
    let Rmat : Matrix ι ι ℝ := fun q i => Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) (F z) q i
    have hmat0 : J.transpose * Rmat * J = 0 := by
      ext b a
      simp only [Matrix.zero_apply]
      rw [Coordinate.pullback_entry Rmat J b a]
      have hpb_ric := ricci_pullback e π hframe
        hu hΩ hf hm hG hs hg hpb hdet_g hdet_G hz b a
      change (∑ q, ∑ i, Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) (F z) q i * J q b * J i a) = 0
      have hpb_ric' : Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) g)) z b a = ∑ q, ∑ i, Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) (F z) q i * J q b * J i a := hpb_ric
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
  have hcont : ContinuousOn (fun w => Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) w μ ν) Ω :=
    (smooth_ricci e hΩ hG hdet_G μ ν).continuousOn
  have hy_cl : y ∈ closure (F '' U) := hdense hy
  rw [Metric.mem_closure_iff] at hy_cl
  by_contra hne
  have hpos : 0 < |Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) y μ ν| := abs_pos.mpr hne
  have hcAt : ContinuousAt (fun w => Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) w μ ν) y :=
    hcont.continuousAt (hΩ.mem_nhds hy)
  rw [Metric.continuousAt_iff] at hcAt
  obtain ⟨δ, hδ_pos, hδ⟩ := hcAt (|Coordinate.ricci (Coordinate.riemann (Coordinate.partialAlong e)
      (Coordinate.christoffel (Coordinate.partialAlong e) G)) y μ ν| / 2) (half_pos hpos)
  obtain ⟨w, ⟨z, hzU, rfl⟩, hdist⟩ := hy_cl δ hδ_pos
  have hlt := hδ (dist_comm y (F z) ▸ hdist)
  rw [hzero_on_img z hzU μ ν, Real.dist_eq, zero_sub, abs_neg] at hlt
  linarith

end DenseCharts

end TruthMines.Core.Geometry.Lorentzian.Coordinate
