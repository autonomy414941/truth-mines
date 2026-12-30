module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Pullback law for a finite-coordinate Levi-Civita connection

Differentiate the metric identity once. Metric compatibility writes its derivative
as the sum of two pairings. The Koszul combination isolates one pairing, and
nonsingularity cancels the pairing matrix. In particular this proof does not
expand the coordinates or require a smooth inverse map.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

variable {ι : Type*} [Fintype ι]

private theorem rotate_sum (v : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, v i j k = ∑ k, ∑ i, ∑ j, v i j k := by
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

/-- The covariant Hessian before subtracting the source connection term. -/
private def acceleration (J : Matrix ι ι ℝ) (H Γ : ι → ι → ι → ℝ) (a b l : ι) : ℝ :=
  H l a b + ∑ i, ∑ j, Γ l i j * J i a * J j b

private theorem pair_acceleration (G J : Matrix ι ι ℝ) (H Γ : ι → ι → ι → ℝ) (a b c : ι) :
    ((J.transpose * G).mulVec (acceleration J H Γ a b)) c =
      (∑ k, ∑ l, G k l * J k c * H l a b) +
      ∑ i, ∑ j, ∑ k, (∑ l, G k l * Γ l i j) * J i a * J j b * J k c := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, acceleration,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← rotate_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring

private theorem pullback_derivative (G J : Matrix ι ι ℝ) (H Γ dG : ι → ι → ι → ℝ)
    (hs : ∀ i j, G i j = G j i)
    (hd : ∀ i j k, dG i j k = (∑ l, G k l * Γ l i j) + ∑ l, G j l * Γ l i k)
    (a b c : ι) :
    (∑ j, ∑ k, ((∑ i, J i a * dG i j k) * J j b * J k c +
        G j k * H j a b * J k c + G j k * J j b * H k a c)) =
      ((J.transpose * G).mulVec (acceleration J H Γ a b)) c +
      ((J.transpose * G).mulVec (acceleration J H Γ a c)) b := by
  rw [pair_acceleration, pair_acceleration]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [rotate_sum]
  have h₁ : (∑ j, ∑ k, G j k * H j a b * J k c) =
      ∑ k, ∑ j, G k j * J k c * H j a b := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [hs k j]
    ring
  rw [h₁, add_add_add_comm]
  -- The two terms differentiated in the Jacobian are now identical on both sides.
  conv_lhs => rw [add_assoc, add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [← Finset.sum_mul, hd]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : ι → E) (π : ι → E →L[ℝ] ℝ)

/-- Jacobian with coordinate component first and differentiation direction second. -/
def jacobian (F : E → E) (x : E) : Matrix ι ι ℝ :=
  fun i a => partialAlong e a (fun z => π i (F z)) x

theorem pullback_entry (G J : Matrix ι ι ℝ) (a b : ι) :
    (J.transpose * G * J) a b = ∑ i, ∑ j, G i j * J i a * J j b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem partial_pullback_entry (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 2 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) V)
    {g : E → Matrix ι ι ℝ}
    (hpb : ∀ x ∈ U, g x = (jacobian e π F x).transpose * G (F x) * jacobian e π F x)
    {x : E} (hx : x ∈ U) (a b c : ι) :
    let J := jacobian e π F
    partialAlong e a (fun z => g z b c) x =
      ∑ j, ∑ k, ((∑ i, J x i a * partialAlong e i (fun y => G y j k) (F x)) * J x j b * J x k c +
        G (F x) j k * partialAlong e a (fun z => J z j b) x * J x k c +
        G (F x) j k * J x j b * partialAlong e a (fun z => J z k c) x) := by
  intro J
  have hF := (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by norm_num)
  have hJ (i m : ι) : DifferentiableAt ℝ (fun z => J z i m) x := by
    have hs := (((π i).contDiff.comp_contDiffOn hf).fderiv_of_isOpen hu
      (m := 1) (by norm_num)).clm_apply (contDiffOn_const (c := e m))
    exact (hs.contDiffAt (hu.mem_nhds hx)).differentiableAt (by norm_num)
  have hGF (j k : ι) : DifferentiableAt ℝ (fun z => G (F z) j k) x :=
    ((hG j k).differentiableAt (hv.mem_nhds (hm hx))).comp x hF
  have hcomp (j k : ι) : fderiv ℝ (fun z => G (F z) j k) x (e a) =
      ∑ i, J x i a * partialAlong e i (fun y => G y j k) (F x) := by
    have hy := (hG j k).differentiableAt (hv.mem_nhds (hm hx))
    change fderiv ℝ ((fun y => G y j k) ∘ F) x (e a) = _
    rw [fderiv_comp x hy hF, ContinuousLinearMap.comp_apply, hframe (fderiv ℝ F x (e a)), map_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : π i (fderiv ℝ F x (e a)) = J x i a :=
      (congr_arg (fun L => L (e a)) ((π i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv).symm
    rw [map_smul, he]
    rfl
  have hev : (fun z => g z b c) =ᶠ[𝓝 x]
      fun z => ∑ j, ∑ k, G (F z) j k * J z j b * J z k c := by
    filter_upwards [hu.mem_nhds hx] with z hz
    rw [hpb z hz, pullback_entry]
  have hd (j k : ι) := ((hGF j k).fun_mul (hJ j b)).fun_mul (hJ k c)
  unfold partialAlong
  rw [hev.fderiv_eq, fderiv_fun_sum (A := fun j z => ∑ k, G (F z) j k * J z j b * J z k c)
    (fun j _ => DifferentiableAt.fun_sum fun k _ => hd j k), _root_.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_sum (A := fun k z => G (F z) j k * J z j b * J z k c)
    (fun k _ => hd j k), _root_.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul ((hGF j k).fun_mul (hJ j b)) (hJ k c), fderiv_fun_mul (hGF j k) (hJ j b)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hcomp, partialAlong]
  ring

omit [Fintype ι] in
/-- Equality of second directional derivatives needs only C²
regularity at the evaluation point. -/
theorem partial_comm_at {f : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 f x) (a b : ι) :
    partialAlong e a (partialAlong e b f) x = partialAlong e b (partialAlong e a f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (i j : ι) : partialAlong e i (partialAlong e j f) x =
      fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hd.hasFDerivAt
    exact congr_arg (fun L => L (e i)) hcomp.fderiv
  rw [hp, hp]
  exact h.isSymmSndFDerivAt (by norm_num) (e a) (e b)

variable [DecidableEq ι]

/-- Transformation of a Levi-Civita connection for a smooth local pullback metric.
The reconstruction hypothesis expresses a tangent vector in the coordinate frame.
Only nonsingularity at the two points is required. -/
theorem christoffel_pullback_c2 (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 2 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm) {g : E → Matrix ι ι ℝ}
    (hpb : ∀ x ∈ U, g x = (jacobian e π F x).transpose * G (F x) * jacobian e π F x)
    {x : E} (hx : x ∈ U) (hn : (g x).det ≠ 0) (hN : (G (F x)).det ≠ 0) (k a b : ι) :
    let J := jacobian e π F
    partialAlong e a (fun z => J z k b) x =
      (∑ r, J x k r * christoffel (partialAlong e) g x r a b) -
      ∑ i, ∑ j, christoffel (partialAlong e) G (F x) k i j * J x i a * J x j b := by
  intro J
  let H := fun l i j => partialAlong e i (fun z => J z l j) x
  let Γ := christoffel (partialAlong e) G (F x)
  let A := (J x).transpose * G (F x)
  let W := acceleration (J x) H Γ
  let T := fun i j k => (A.mulVec (W i j)) k
  have hT (i j k : ι) : T i j k = T j i k := by
    suffices W i j = W j i by unfold T; rw [this]
    funext l
    have hH : H l i j = H l j i :=
      partial_comm_at e (((π l).contDiff.comp_contDiffOn hf).contDiffAt (hu.mem_nhds hx)) i j
    unfold W acceleration
    rw [hH, Finset.sum_comm]
    congr 1
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have hΓ : Γ l q p = Γ l p q := christoffel_symm e hv hs (hm hx) l q p
    rw [hΓ]
    ring
  have hD (i j k : ι) : partialAlong e i (fun z => g z j k) x = T i j k + T i k j := by
    rw [partial_pullback_entry e π hframe hu hv hf hm hG hpb hx]
    exact pullback_derivative (G (F x)) (J x) H Γ
      (fun u v w => partialAlong e u (fun y => G y v w) (F x))
      (fun u v => congr_fun (congr_fun (hs _ (hm hx)) v) u)
      (metric_compatible e hv hs (hm hx) hN) i j k
  -- The cyclic combination is the lowered source connection.
  let v := fun r => christoffel (partialAlong e) g x r a b
  have hpair : (g x).mulVec v = A.mulVec (W a b) := by
    funext c
    change ∑ r, g x c r * christoffel (partialAlong e) g x r a b = T a b c
    rw [lower_christoffel _ hn, hD, hD, hD, hT b a c, hT c a b, hT c b a]
    ring
  have hmat : g x = A * J x := hpb x hx
  have hA : A.det ≠ 0 := by
    rw [hmat, Matrix.det_mul] at hn
    exact left_ne_zero_of_mul hn
  rw [hmat, ← Matrix.mulVec_mulVec] at hpair
  have heq := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)) hpair
  exact eq_sub_of_add_eq (congr_fun heq k).symm


/-- Smooth specialization of the finite-regularity pullback law. -/
theorem christoffel_pullback (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm) {g : E → Matrix ι ι ℝ}
    (hpb : ∀ x ∈ U, g x = (jacobian e π F x).transpose * G (F x) * jacobian e π F x)
    {x : E} (hx : x ∈ U) (hn : (g x).det ≠ 0) (hN : (G (F x)).det ≠ 0) (k a b : ι) :
    let J := jacobian e π F
    partialAlong e a (fun z => J z k b) x =
      (∑ r, J x k r * christoffel (partialAlong e) g x r a b) -
      ∑ i, ∑ j, christoffel (partialAlong e) G (F x) k i j * J x i a * J x j b :=
  christoffel_pullback_c2 e π hframe hu hv (hf.of_le (by simp)) hm
    (fun i j => (hG i j).differentiableOn (by simp)) hs hpb hx hn hN k a b


/-- The same finite-regularity law solved for the source connection,
using the nonsingular Jacobian at the point. -/
theorem christoffel_pullback_inverse_c2 (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ 2 F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, DifferentiableOn ℝ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm) {g : E → Matrix ι ι ℝ}
    (hpb : ∀ x ∈ U, g x = (jacobian e π F x).transpose * G (F x) * jacobian e π F x)
    {x : E} (hx : x ∈ U) (hn : (g x).det ≠ 0) (hN : (G (F x)).det ≠ 0)
    (hJ : (jacobian e π F x).det ≠ 0) (c a b : ι) :
    christoffel (partialAlong e) g x c a b =
      ∑ k, (jacobian e π F x)⁻¹ c k *
        ((∑ p, ∑ q, christoffel (partialAlong e) G (F x) k p q *
          jacobian e π F x p a * jacobian e π F x q b) +
         partialAlong e a (partialAlong e b (fun z => π k (F z))) x) := by
  let J := jacobian e π F x
  let v : ι → ℝ := fun r => christoffel (partialAlong e) g x r a b
  let w : ι → ℝ := fun k =>
    (∑ p, ∑ q, christoffel (partialAlong e) G (F x) k p q * J p a * J q b) +
      partialAlong e a (partialAlong e b (fun z => π k (F z))) x
  have heq : J.mulVec v = w := by
    funext k
    have ht := christoffel_pullback_c2 e π hframe hu hv hf hm hG hs hpb hx hn hN k a b
    change (∑ r, J k r * v r) = w k
    change partialAlong e a (partialAlong e b (fun z => π k (F z))) x =
      (∑ r, J k r * v r) -
        ∑ p, ∑ q, christoffel (partialAlong e) G (F x) k p q * J p a * J q b at ht
    change _ = (∑ p, ∑ q, christoffel (partialAlong e) G (F x) k p q * J p a * J q b) +
      partialAlong e a (partialAlong e b (fun z => π k (F z))) x
    linarith
  have hvw := congrArg (fun t => J⁻¹.mulVec t) heq
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),
    Matrix.one_mulVec] at hvw
  exact congrFun hvw c

end TruthMines.Core.Geometry.Lorentzian.Coordinate
