module
public import TruthMines.Results.MyersPerryRigidity.ProductDifferential
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostMetricExtension5
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pull the positive section form and the squared parameter differential to the signed tube. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Form

def matrix (B : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ) : Matrix I I ℝ :=
  fun i j => B (basisVec5 i) (basisVec5 j)

theorem represent (B : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ) (u v : Vec5) :
    bilinForm5 (matrix B) u v = B u v := by
  conv_rhs => rw [vec5_eq_sum_proj_basis u,vec5_eq_sum_proj_basis v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  unfold bilinForm5
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change matrix B i j * u i * v j = v j * (u i * matrix B i j)
  ring

theorem nonsingular {M : Matrix I I ℝ} (h : ∀ v : Vec5, v ≠ 0 → 0 < bilinForm5 M v v) :
    M.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hp := h (coords.symm v)
    (fun h' => hv (coords.symm.injective (h'.trans (map_zero coords.symm).symm)))
  change 0 < form M v v at hp
  rw [Ref.form_dot,he,dotProduct_zero] at hp
  exact lt_irrefl _ hp

end Form

namespace HorizonTube

variable {g : MetricField} {G : Set E} {m : Sym2Field5} {V : VecField5} {δ : ℝ}
  (T : HorizonTube m V δ) {x : Vec5}

def productForm (x u v : Vec5) :=
  fderiv ℝ T.param x u * fderiv ℝ T.param x v +
  T.sectionForm (T.foot x) (fderiv ℝ T.foot x u) (fderiv ℝ T.foot x v)

def productMetric : Sym2Field5 :=
  fun x i j => T.productForm x (basisVec5 i) (basisVec5 j)

private def bilinear (x : Vec5) : Vec5 →ₗ[ℝ] Vec5 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (T.productForm x)
    (by intros; simp only [productForm,sectionForm,map_add,bilinForm5_add_left]; ring)
    (by intros; simp only [productForm,sectionForm,map_smul,bilinForm5_smul_left,smul_eq_mul]; ring)
    (by intros; simp only [productForm,sectionForm,map_add,bilinForm5_add_right,bilinForm5_add_left]; ring)
    (by intros; simp only [productForm,sectionForm,map_smul,bilinForm5_smul_right,bilinForm5_smul_left,smul_eq_mul]; ring)

theorem pair_product (x u v : Vec5) :
    bilinForm5 (T.productMetric x) u v = T.productForm x u v :=
  Form.represent (T.bilinear x) u v

variable (B : HorizonTube (g ∘ coords) V δ)

theorem positive_product (h : StationaryVacuum g G) (hx : x ∈ B.region) (v : Vec5)
    (hv : v ≠ 0) : 0 < bilinForm5 (B.productMetric x) v v := by
  rw [B.pair_product,productForm]
  by_cases hi : fderiv ℝ B.foot x v = 0
  · have hs : fderiv ℝ B.param x v ≠ 0 := fun hh => hv (B.separated hx hh hi)
    simpa [hi,sectionForm,bilinForm5] using mul_self_pos.mpr hs
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
    (B.positive_sectionForm h (B.base hx) _ (B.foot_tangent hx v) hi)

theorem symmetric_product (h : StationaryVacuum g G) (hx : x ∈ B.region) :
    (B.productMetric x).IsSymm := by
  have hs : ((g ∘ coords) (B.foot x)).IsSymm := h.symmetric _
    (h.covers _ (show radius (B.foot x) = 1 from B.base hx).ge)
  ext i j
  simp only [transpose_apply,productMetric,productForm,sectionForm]
  rw [bilinForm5_symm hs (fderiv ℝ B.foot x (basisVec5 j)) (fderiv ℝ B.foot x (basisVec5 i))]
  ring

theorem det_product (h : StationaryVacuum g G) (hx : x ∈ B.region) :
    (B.productMetric x).det ≠ 0 :=
  Form.nonsingular (B.positive_product h hx)

end HorizonTube

end TruthMines.Results.MyersPerryRigidity
