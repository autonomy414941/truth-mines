module

public import Scratch15.Gauss

/-! Scalar normalization of the height lattice theta function. -/
@[expose] public section

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology Real
open scoped MatrixOrder Matrix

namespace Projection.Thermal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G M : Matrix ι ι ℝ} {s : ℝ}

def bil (G : Matrix ι ι ℝ) (z : ι → ℤ) :=
  (fun i => (z i:ℝ)) ⬝ᵥ (G *ᵥ (fun i => (z i:ℝ)))

def lattice (G : Matrix ι ι ℝ) (s : ℝ) (z : ι → ℤ) :=
  exp (-π * bil G z / s^2)

theorem square (hG : G.PosDef) :
    ∃ M : Matrix ι ι ℝ, G = Mᵀ * M ∧ M.det ≠ 0 ∧ |M.det⁻¹| = (√G.det)⁻¹ := by
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hM
  have h : 0 < G.det := hG.det_pos
  have hd : G.det = M.det^2 := by rw [hM, Matrix.det_mul,Matrix.det_transpose,sq]
  rw [hd] at h
  refine ⟨M,hM,ne_of_apply_ne (fun x : ℝ => x^2) ?_,?_⟩
  · simpa using h.ne'
  rw [hd,Real.sqrt_sq_eq_abs,abs_inv]

theorem gau_grid (h : G = Mᵀ * M) (s : ℝ) (z : ι → ℤ) :
    gau M π (grid s z) = lattice G s z := by
  let x : ι → ℝ := fun i => z i
  have he : grid s z = s⁻¹ • x := by
    ext i
    simp [grid,x,div_eq_mul_inv,mul_comm]
  have hb : bil G z = quad M x := by
    change x ⬝ᵥ (G *ᵥ x) = _
    rw [h,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp only [dotProduct,quad,Matrix.toLin'_apply,sq]
  have hh : quad M (grid s z) = (s^2)⁻¹*quad M x := by
    simp only [quad,he,map_smul,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,Finset.mul_sum]
  rw [gau,lattice,hh,hb]
  ring_nf

theorem lattice_hasSum (hm : M.det ≠ 0) (h : G = Mᵀ * M) (hs : 1 ≤ s) :
    HasSum (lattice G s) ((∫ x, sampled M s x)*s^Fintype.card ι) := by
  have hi := sampled_int hm hs
  have hp := zero_lt_one.trans_le hs
  have hh := (grid_sum hp (f:=gau M π) hi).mul_right (s^Fintype.card ι)
  exact hh.congr_fun (fun z => by rw [gau_grid h, div_mul_cancel₀ _ (by positivity)])

theorem lattice_limit (hG : G.PosDef) :
    Tendsto (fun s : ℝ => (∑' z, lattice G s z)/s^Fintype.card ι)
      atTop (𝓝 (√G.det)⁻¹) := by
  obtain ⟨M,h,hm,he⟩ := square hG
  rw [← he]
  refine (sampled_limit hm).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hp := zero_lt_one.trans_le hs
  rw [(lattice_hasSum hm h hs).tsum_eq, mul_div_cancel_right₀ _ (by positivity)]

end Projection.Thermal
