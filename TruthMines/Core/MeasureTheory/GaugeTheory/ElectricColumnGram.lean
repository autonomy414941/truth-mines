module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumnMean
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A lower bound on an electric moment from many test vectors

A family of probes in a single sector need not be orthogonal. Its
full Gram square and trace suffice to quantify the multiplicity gain.
The spectral basis can be infinite. A larger Gram matrix can be used
via a Hilbert space dilation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

open scoped InnerProductSpace

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

def weight (b : HilbertBasis ι ℂ E) (v : J → E) (i : ι) : ℝ :=
  ∑ j, ‖⟪b i,v j⟫_ℂ‖^2

def frame (v : J → E) (x : E) : E :=
  ∑ j, ⟪v j,x⟫_ℂ • v j

private theorem real_pair (x y : E) :
    (⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ).re = ‖⟪x,y⟫_ℂ‖^2 := by
  change RCLike.re (⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ) = _
  rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm y x, sq]

private theorem real_diag (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem frame_symm (v : J → E) (x y : E) :
    ⟪frame v x,y⟫_ℂ = ⟪x,frame v y⟫_ℂ := by
  simp only [frame, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem frame_diag (v : J → E) (x : E) :
    (⟪x,frame v x⟫_ℂ).re = ∑ j, ‖⟪x,v j⟫_ℂ‖^2 := by
  simp only [frame,inner_sum,inner_smul_right,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm, real_pair]

theorem trace_frame (b : HilbertBasis ι ℂ E) (v : J → E) :
    HasSum (weight b v) (∑ j, ‖v j‖^2) := by
  have hs (j : J) : HasSum (fun i => ‖⟪b i,v j⟫_ℂ‖^2) (‖v j‖^2) := by
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (v j) (v j))
    rw [real_diag] at h
    exact h.congr_fun (fun i => by rw [mul_comm, real_pair])
  exact hasSum_sum (s := Finset.univ) (fun j _ => hs j)

theorem square_frame (b : HilbertBasis ι ℂ E) (v : J → E) :
    HasSum (fun i => ‖frame v (b i)‖^2) (∑ j, ∑ k, ‖⟪v j,v k⟫_ℂ‖^2) := by
  have hs (j : J) := Complex.hasSum_re (b.hasSum_inner_mul_inner (v j) (frame v (v j)))
  have h := hasSum_sum (s := Finset.univ) fun j _ => hs j
  simp only [frame_diag] at h
  refine h.congr_fun (fun i => ?_)
  rw [← real_diag]
  conv_lhs =>
    arg 1
    rhs
    unfold frame
  rw [inner_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, frame_symm]

theorem weight_bound (b : HilbertBasis ι ℂ E) (v : J → E) (i : ι) :
    weight b v i ≤ ‖frame v (b i)‖ := by
  rw [weight, ← frame_diag]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (by rw [b.orthonormal.norm_eq_one i,one_mul]))

/-- Column inequality with the sector sum bounded on all finite subsets.
The eigenvalue function may be set to zero off the chosen sector. -/
theorem gram_power (b : HilbertBasis ι ℂ E) (v : J → E) {t : ℕ} (ht : 2 ≤ t)
    {r : ι → ℝ} {S A : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hr₁ : ∀ s : Finset ι, (∑ i ∈ s, r i^t) ≤ S)
    (ha : HasSum (fun i => weight b v i * r i) A) :
    A^t ≤ (∑ j, ‖v j‖^2)^(t-2) * (∑ j, ∑ k, ‖⟪v j,v k⟫_ℂ‖^2) * S := by
  have hw (i : ι) : 0 ≤ weight b v i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine sum_power ht hw hr ?_ ?_ hr₁ ha
  · exact fun s => sum_le_hasSum s (fun i _ => hw i) (trace_frame b v)
  · intro s
    apply le_trans _ (sum_le_hasSum s (fun i _ => sq_nonneg _) (square_frame b v))
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hw i) (weight_bound b v i) 2

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
