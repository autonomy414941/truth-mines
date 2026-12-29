module
public import TruthMines.Results.MyersPerryRigidity.ComponentBounds
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeScalarDivergence5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! Scalar products and currents for a common wave identity in dimension five.
All second-order terms use the given metric. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Multiplier

open TruthMines.Core.Geometry.Lorentzian

abbrev Scalar := Vec5 → ℝ
abbrev Current := Vec5 → I → ℝ

/-- Smooth metric on the open region where the current is computed. -/
structure Patch (m : Sym2Field5) (U : Set Vec5) : Prop where
  ho : IsOpen U
  hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) U
  hs : ∀ x ∈ U, (m x).IsSymm
  hd : ∀ x ∈ U, (m x).det ≠ 0

theorem patch {g : MetricField} {V : Set E} (h : StationaryVacuum g V)
    {U : Set Vec5} (hu : IsOpen U) (hs : U ⊆ coords ⁻¹' V) : Patch (g ∘ coords) U :=
  ⟨hu, fun i j => (h.toIK.smooth i j).mono hs, fun _ hx => h.symmetric _ (hs hx),
    fun _ hx => (h.determinant _ (hs hx)).ne⟩

def grad (m : Sym2Field5) (f : Scalar) : Current :=
  fun x i => ∑ j, (m x)⁻¹ i j * pderiv5 j f x

def pair (m : Sym2Field5) (u v : Scalar) : Scalar :=
  fun x => ∑ i, grad m u x i * pderiv5 i v x

def Hess (m : Sym2Field5) (f : Scalar) (x : Vec5) (i j : I) : ℝ :=
  pderiv5 i (pderiv5 j f) x - ∑ k, christoffel5 m x k i j * pderiv5 k f x

def hessPair (m : Sym2Field5) (f u v : Scalar) (x : Vec5) :=
  ∑ i, ∑ j, grad m u x i * grad m v x j * Hess m f x i j

def div (J : Current) (x : Vec5) := ∑ i, pderiv5 i (fun z => J z i) x

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {f u v : Scalar}

theorem cd_deriv (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U) (i : I) :
    ContDiffOn ℝ ∞ (pderiv5 i u) U :=
  (hu.fderiv_of_isOpen h.ho (by simp)).clm_apply contDiffOn_const

theorem cd_grad (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U) (i : I) :
    ContDiffOn ℝ ∞ (fun z => grad m u z i) U :=
  ContDiffOn.sum fun j _ => (Coordinate.smooth_inv h.hg h.hd i j).mul (cd_deriv h hu j)

theorem cd_pair (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (pair m u v) U :=
  ContDiffOn.sum fun i _ => (cd_grad h hu i).mul (cd_deriv h hv i)

theorem inv_symm (h : Patch m U) (hx : x ∈ U) (i j : I) :
    (m x)⁻¹ i j = (m x)⁻¹ j i := congrFun (congrFun (h.hs x hx).inv j) i

theorem pair_symm (h : Patch m U) (hx : x ∈ U) (u v : Scalar) :
    pair m u v x = pair m v u x := by
  simp only [pair, grad, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inv_symm h hx j i]
  ring

theorem hess_symm (h : Patch m U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (i j : I) : Hess m f x i j = Hess m f x j i := by
  have he (k : I) : christoffel5 m x k i j = christoffel5 m x k j i :=
    Coordinate.christoffel_symm basisVec5 h.ho h.hs hx k i j
  unfold Hess
  simp only [he]
  rw [show pderiv5 i (pderiv5 j f) x = pderiv5 j (pderiv5 i f) x from
    Coordinate.partial_comm basisVec5 h.ho hf hx i j]

theorem hessPair_symm (h : Patch m U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (u v : Scalar) : hessPair m f u v x = hessPair m f v u x := by
  unfold hessPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hess_symm h hx hf j i, mul_comm (grad m u x j)]

theorem diff (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    DifferentiableAt ℝ u x := (hu.contDiffAt (h.ho.mem_nhds hx)).differentiableAt (by simp)

theorem pd_prod {u v : Scalar} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (i : I) : pderiv5 i (fun y => u y * v y) x =
      pderiv5 i u x * v x + u x * pderiv5 i v x :=
  Coordinate.partialAlong_mul basisVec5 hu hv i

theorem pd_sum (F : I → Scalar) (hd : ∀ i, DifferentiableAt ℝ (F i) x) (a : I) :
    pderiv5 a (fun y => ∑ i, F i y) x = ∑ i, pderiv5 a (F i) x :=
  Coordinate.partialAlong_sum basisVec5 _ (fun i _ => hd i) a

theorem pd_grad (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) (a i : I) :
    pderiv5 a (fun y => grad m u y i) x =
      (∑ j, (m x)⁻¹ i j * Hess m u x a j) -
      ∑ k, christoffel5 m x i a k * grad m u x k := by
  have hi (j : I) := diff h hx (Coordinate.smooth_inv h.hg h.hd i j)
  have hd (j : I) := diff h hx (cd_deriv h hu j)
  let F (j : I) (y : Vec5) := (m y)⁻¹ i j * pderiv5 j u y
  have hF (j : I) : pderiv5 a (F j) x =
      (m x)⁻¹ i j * pderiv5 a (pderiv5 j u) x -
      (∑ k, christoffel5 m x i a k * ((m x)⁻¹ k j * pderiv5 j u x)) -
      ∑ k, (m x)⁻¹ i k * (christoffel5 m x j a k * pderiv5 j u x) := by
    unfold F
    rw [pd_prod (hi j) (hd j), pderiv5_inv_metric5_eq h.ho h.hg h.hs h.hd hx]
    simp only [← mul_assoc, mul_comm ((m x)⁻¹ i _ : ℝ) (christoffel5 m x j a _),
      ← Finset.sum_mul]
    ring
  change pderiv5 a (fun y => ∑ j, F j y) x = _
  rw [pd_sum F (fun j => (hi j).mul (hd j))]
  simp only [hF, Hess, grad, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sub_right_comm]
  apply congrArg₂ (· - ·)
  · congr 1
    exact Finset.sum_comm
  · exact Finset.sum_comm

theorem pd_pair (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (a : I) :
    pderiv5 a (pair m u v) x =
      (∑ j, grad m v x j * Hess m u x a j) + ∑ i, grad m u x i * Hess m v x a i := by
  let F (i : I) (y : Vec5) := grad m u y i * pderiv5 i v y
  have hg (i : I) := diff h hx (cd_grad h hu i)
  have hd (i : I) := diff h hx (cd_deriv h hv i)
  have hF (i : I) : pderiv5 a (F i) x =
      (∑ j, (m x)⁻¹ j i * pderiv5 i v x * Hess m u x a j) -
      (∑ j, grad m u x j * (christoffel5 m x i a j * pderiv5 i v x)) +
        grad m u x i * pderiv5 a (pderiv5 i v) x := by
    unfold F
    rw [pd_prod (hg i) (hd i), pd_grad h hx hu, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 2
    · exact Finset.sum_congr rfl fun j _ => by rw [inv_symm h hx i j]; ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  change pderiv5 a (fun y => ∑ i, F i y) x = _
  rw [pd_sum F (fun i => (hg i).mul (hd i))]
  simp only [hF, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have he : (∑ i, ∑ j, (m x)⁻¹ j i * pderiv5 i v x * Hess m u x a j) =
      ∑ j, grad m v x j * Hess m u x a j := by
    rw [Finset.sum_comm]
    simp only [grad, Finset.sum_mul]
  rw [he, sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [Finset.sum_comm (f := fun i j => grad m u x j * (christoffel5 m x i a j * pderiv5 i v x))]
  simp only [Hess, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]

theorem pair_pair (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (f : Scalar) :
    pair m f (pair m u v) x = hessPair m u f v x + hessPair m v f u x := by
  rw [pair]
  unfold hessPair
  simp only [pd_pair h hx hu hv, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem pair_mul (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (f : Scalar) :
    pair m f (fun y => u y * v y) x = pair m f u x * v x + u x * pair m f v x := by
  unfold pair
  simp only [pd_prod (diff h hx hu) (diff h hx hv), mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cd_flux (h : Patch m U) (hu : ContDiffOn ℝ ∞ u U) (i : I) :
    ContDiffOn ℝ ∞ (fun x => nativeScalarFlux5 m u x i) U :=
  (nativeMetricDensity_smooth5 h.hg h.hd).mul (cd_grad h hu i)

theorem wave_div (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    div (nativeScalarFlux5 m u) x = nativeMetricDensity5 m x * scalarBox m u x := by
  rw [div, ← nativeScalarWave_divergence5 h.ho h.hg hu h.hs h.hd hx]
  unfold scalarBox nativeScalarWave5
  rw [Finset.sum_comm]

def weighted (m : Sym2Field5) (p u : Scalar) : Current :=
  fun y i => p y * nativeScalarFlux5 m u y i

theorem cd_weighted (h : Patch m U) (hf : ContDiffOn ℝ ∞ f U) (hu : ContDiffOn ℝ ∞ u U)
    (i : I) : ContDiffOn ℝ ∞ (fun z => weighted m f u z i) U := hf.mul (cd_flux h hu i)

theorem weighted_div (h : Patch m U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hu : ContDiffOn ℝ ∞ u U) :
    div (weighted m f u) x =
      nativeMetricDensity5 m x * (pair m u f x + f x * scalarBox m u x) := by
  have he (i : I) :
      pderiv5 i (fun z => weighted m f u z i) x =
        nativeMetricDensity5 m x * (grad m u x i * pderiv5 i f x) +
        f x * pderiv5 i (fun z => nativeScalarFlux5 m u z i) x := by
    unfold weighted
    rw [pd_prod (diff h hx hf) (diff h hx (cd_flux h hu i))]
    change pderiv5 i f x * (nativeMetricDensity5 m x * grad m u x i) + _ = _
    ring
  have hd := wave_div h hx hu
  unfold div at hd ⊢
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hd, pair]
  ring

theorem pair_sub (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) (f : Scalar) :
    pair m f (fun y => u y - v y) x = pair m f u x - pair m f v x := by
  unfold pair pderiv5
  simp only [Coordinate.partialAlong_sub basisVec5 (diff h hx hu) (diff h hx hv),
    mul_sub, Finset.sum_sub_distrib]

theorem pair_scale (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (c : ℝ) (f : Scalar) :
    pair m f (fun y => c*u y) x = c * pair m f u x := by
  rw [pair_mul h hx (contDiffOn_const (c := c)) hu]
  simp [pair, pderiv5, Coordinate.partialAlong_const]

theorem div_sum {J K : Current}
    (hj : ∀ i, DifferentiableAt ℝ (fun z => J z i) x)
    (hk : ∀ i, DifferentiableAt ℝ (fun z => K z i) x) :
    div (fun z i => J z i + K z i) x = div J x + div K x := by
  unfold div pderiv5
  simp only [Coordinate.partialAlong_add basisVec5 (hj _) (hk _), Finset.sum_add_distrib]

theorem div_congr {J K : Current} (ho : IsOpen U) (hx : x ∈ U) (he : EqOn J K U) :
    div J x = div K x := by
  refine Finset.sum_congr rfl fun i _ => Coordinate.partialAlong_congr_nhds _ ?_ _
  filter_upwards [ho.mem_nhds hx] with z hz
  exact congrFun (he hz) i

theorem scalarBox_mul (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U)
    (hv : ContDiffOn ℝ ∞ v U) :
    scalarBox m (fun y => u y * v y) x =
      v x * scalarBox m u x + u x * scalarBox m v x + 2 * pair m u v x := by
  have he : EqOn (nativeScalarFlux5 m (fun y => u y * v y))
      (fun y i => weighted m v u y i + weighted m u v y i) U := by
    intro y hy
    ext i
    simp only [nativeScalarFlux5, weighted, pd_prod (diff h hy hu) (diff h hy hv),
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  apply mul_left_cancel₀ (nativeMetricDensity_pos5 (h.hd x hx)).ne'
  rw [← wave_div h hx (hu.mul hv), div_congr h.ho hx he,
    div_sum (fun i => diff h hx (cd_weighted h hv hu i))
      (fun i => diff h hx (cd_weighted h hu hv i)),
    weighted_div h hx hv hu, weighted_div h hx hu hv, pair_symm h hx v u]
  ring

end Multiplier

end TruthMines.Results.MyersPerryRigidity
