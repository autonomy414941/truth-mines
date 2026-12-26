/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartEmpirical
public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing

/-! # Empirical Hermitian spectral stability in the Frobenius norm

The overlap of two genuine orthonormal eigenbases is a doubly stochastic
coupling of the actual empirical measures. Diagonalize the difference in
these two bases to compute its quadratic transportation cost exactly.
This is the spectral perturbation ingredient of the finite-variance
Wigner semicircle law, Tao, *Topics in Random Matrix Theory*, §2.4.1.
No eigenvalue-ordering or perturbation assertion is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Matrix MeasureTheory Complex Unitary
open TruthMines.Core
open scoped ENNReal Matrix BigOperators

namespace TruthMines.Core.Probability.GaussianWick.Wishart

variable {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)

/-- The actual overlap of two orthonormal eigenbases. -/
def eigenbasisTransport : Matrix (Fin N) (Fin N) ℂ :=
  (hA.eigenvectorUnitary.val)ᴴ * hB.eigenvectorUnitary.val

theorem eigenbasisTransport_unitary :
    eigenbasisTransport A B hA hB ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hU : hA.eigenvectorUnitary.valᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  exact mul_mem hU hB.eigenvectorUnitary.prop

/-- Nonnegative overlap weights, each row and column of total mass one. -/
def eigenOverlap (i j : Fin N) : ℝ :=
  ‖eigenbasisTransport A B hA hB i j‖ ^ 2

theorem eigenOverlap_row (i : Fin N) : ∑ j, eigenOverlap A B hA hB i j = 1 :=
  unitary_row_normSq_sum (eigenbasisTransport_unitary A B hA hB) i

theorem eigenOverlap_col (j : Fin N) : ∑ i, eigenOverlap A B hA hB i j = 1 :=
  unitary_col_normSq_sum (eigenbasisTransport_unitary A B hA hB) j

/-- The exact quadratic cost of the coupling. This follows by applying the
two actual unitary changes of basis to the matrix difference. -/
theorem eigenOverlap_hsNormSq :
    ∑ i, ∑ j, eigenOverlap A B hA hB i j *
      (hA.eigenvalues i-hB.eigenvalues j)^2 = hsNormSq (A-B) := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  let L := diagonal (fun i : Fin N => (hA.eigenvalues i:ℂ))
  let R := diagonal (fun i : Fin N => (hB.eigenvalues i:ℂ))
  let T := eigenbasisTransport A B hA hB
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hA.eigenvectorUnitary.prop
  have hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ := hB.eigenvectorUnitary.prop
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hAd : A = U*L*Uᴴ := by
    have h := hA.spectral_theorem
    rw [conjStarAlgAut_apply] at h
    simpa [U,L,Function.comp_def,Matrix.star_eq_conjTranspose] using h
  have hBd : B = V*R*Vᴴ := by
    have h := hB.spectral_theorem
    rw [conjStarAlgAut_apply] at h
    simpa [V,R,Function.comp_def,Matrix.star_eq_conjTranspose] using h
  have hleft : Uᴴ * A = L*Uᴴ := by
    rw [hAd]
    calc
      _ = (Uᴴ*U)*L*Uᴴ := by noncomm_ring
      _ = _ := by rw [hUU,one_mul]
  have hright : B*V = V*R := by
    rw [hBd]
    calc
      _ = V*R*(Vᴴ*V) := by noncomm_ring
      _ = _ := by rw [hVV,mul_one]
  have ht : Uᴴ*(A-B)*V = L*T-T*R := by
    calc
      _ = (Uᴴ*A)*V-Uᴴ*(B*V) := by noncomm_ring
      _ = _ := by
        rw [hleft,hright]
        change (L*Uᴴ)*V-Uᴴ*(V*R)=L*(Uᴴ*V)-(Uᴴ*V)*R
        noncomm_ring
  have hi : hsNormSq (Uᴴ*(A-B)*V)=hsNormSq (A-B) := by
    rw [hsNormSq_mul_right_unitary _ hV,hsNormSq_mul_left_unitary hUstar]
  rw [← hi,ht,hsNormSq]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  change eigenOverlap A B hA hB i j * (hA.eigenvalues i-hB.eigenvalues j)^2 =
    ‖(L*T-T*R) i j‖^2
  rw [Matrix.sub_apply]
  dsimp only [L,R]
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  change _ = ‖(hA.eigenvalues i:ℂ)*T i j-T i j*(hB.eigenvalues j:ℂ)‖^2
  rw [show (hA.eigenvalues i:ℂ)*T i j-T i j*(hB.eigenvalues j:ℂ)=
      T i j*((hA.eigenvalues i:ℂ)-(hB.eigenvalues j:ℂ)) by ring,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

private theorem empiricalEigenvalues_charFun [NeZero N] (t : ℝ) :
    charFun (empiricalEigenvalues N A hA : Measure ℝ) t =
      (N:ℂ)⁻¹ * ∑ i, Complex.exp ((t:ℂ)*(hA.eigenvalues i:ℂ)*I) := by
  rw [charFun_apply_real]
  change (∫ x : ℝ,Complex.exp ((t:ℂ)*(x:ℂ)*I) ∂
    Measure.sum (fun i : Fin N=>((N:ℝ≥0∞)⁻¹) • Measure.dirac (hA.eigenvalues i)))=_
  rw [integral_sum_dirac (fun _=>ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne N) ),
    tsum_fintype,mul_sum]
  simp [ENNReal.toReal_inv,Complex.ofReal_inv,RCLike.real_smul_eq_coe_mul]

private theorem phase_sub_bound (t a b : ℝ) :
    ‖Complex.exp ((t:ℂ)*(a:ℂ)*I)-Complex.exp ((t:ℂ)*(b:ℂ)*I)‖ ≤ |t| * |a-b| := by
  have he : Complex.exp ((t:ℂ)*(a:ℂ)*I)-Complex.exp ((t:ℂ)*(b:ℂ)*I) =
      Complex.exp ((t:ℂ)*(b:ℂ)*I)*(Complex.exp (I*((t*(a-b):ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 2
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_exp,
    show (((t:ℂ)*(b:ℂ)*I).re)=0 by simp [Complex.mul_re,Complex.mul_im],
    Real.exp_zero,one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*(a-b))).trans_eq
    (by rw [Real.norm_eq_abs,abs_mul])

/-- The actual empirical characteristic functions satisfy the squared
Frobenius perturbation bound, uniformly in the choice of eigenbasis. -/
theorem empiricalEigenvalues_charFun_sub_sq_le [NeZero N] (t : ℝ) :
    ‖charFun (empiricalEigenvalues N A hA : Measure ℝ) t -
      charFun (empiricalEigenvalues N B hB : Measure ℝ) t‖^2 ≤
      t^2*hsNormSq (A-B)/(N:ℝ) := by
  let w := eigenOverlap A B hA hB
  let lam := hA.eigenvalues
  let muval := hB.eigenvalues
  let f (i : Fin N) := Complex.exp ((t:ℂ)*(lam i:ℂ)*I)
  let g (j : Fin N) := Complex.exp ((t:ℂ)*(muval j:ℂ)*I)
  let S := ∑ i,∑ j,w i j * |lam i-muval j|
  have hw (i j : Fin N) : 0≤w i j := by unfold w eigenOverlap; positivity
  have hrow (i : Fin N) : ∑ j,w i j=1 := eigenOverlap_row A B hA hB i
  have hcol (j : Fin N) : ∑ i,w i j=1 := eigenOverlap_col A B hA hB j
  have e₁ : (∑ i,∑ j,(w i j:ℂ)*f i)=∑ i,f i := by
    apply sum_congr rfl
    intro i hi
    rw [← sum_mul,← Complex.ofReal_sum,hrow,Complex.ofReal_one,one_mul]
  have e₂ : (∑ i,∑ j,(w i j:ℂ)*g j)=∑ j,g j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← sum_mul,← Complex.ofReal_sum,hcol,Complex.ofReal_one,one_mul]
  have e : (∑ i,f i)-(∑ j,g j)=∑ i,∑ j,(w i j:ℂ)*(f i-g j) := by
    simp_rw [mul_sub,sum_sub_distrib,e₁,e₂]
  have hnorm : ‖∑ i,∑ j,(w i j:ℂ)*(f i-g j)‖ ≤ |t| * S := by
    calc
      _ ≤ ∑ i,‖∑ j,(w i j:ℂ)*(f i-g j)‖ := norm_sum_le _ _
      _ ≤ ∑ i,∑ j,‖(w i j:ℂ)*(f i-g j)‖ :=
        sum_le_sum fun i _=>norm_sum_le _ _
      _ ≤ _ := by
        unfold S
        simp_rw [mul_sum]
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i j)]
        calc
          _ ≤ w i j*(|t| * |lam i-muval j|) :=
            mul_le_mul_of_nonneg_left (phase_sub_bound t (lam i) (muval j)) (hw i j)
          _ = _ := by ring
  have hnorm' : ‖charFun (empiricalEigenvalues N A hA : Measure ℝ) t -
      charFun (empiricalEigenvalues N B hB : Measure ℝ) t‖ ≤ (N:ℝ)⁻¹ * (|t| * S) := by
    rw [empiricalEigenvalues_charFun,empiricalEigenvalues_charFun]
    change ‖(N:ℂ)⁻¹*(∑ i,f i)-(N:ℂ)⁻¹*(∑ i,g i)‖≤_
    rw [← mul_sub,e,norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hnorm (by positivity)
  have e₃ : (∑ p : Fin N×Fin N,Real.sqrt (w p.1 p.2)*
      (Real.sqrt (w p.1 p.2) * |lam p.1-muval p.2|))=S := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [← mul_assoc,Real.mul_self_sqrt (hw i j)]
  have e₄ : (∑ p : Fin N×Fin N, (Real.sqrt (w p.1 p.2))^2)=(N:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Real.sq_sqrt (hw _ _),hrow]
    simp
  have e₅ : (∑ p : Fin N×Fin N,(Real.sqrt (w p.1 p.2) * |lam p.1-muval p.2|)^2)=hsNormSq (A-B) := by
    rw [Fintype.sum_prod_type,← eigenOverlap_hsNormSq A B hA hB]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [mul_pow,Real.sq_sqrt (hw i j),sq_abs]
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N×Fin N))
    (fun p=>Real.sqrt (w p.1 p.2)) (fun p=>Real.sqrt (w p.1 p.2) * |lam p.1-muval p.2|)
  rw [e₃,e₄,e₅] at hCS
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  calc
    _ ≤ ((N:ℝ)⁻¹ * (|t| * S))^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
    _ = ((N:ℝ)⁻¹)^2*t^2*S^2 := by rw [mul_pow,mul_pow,sq_abs]; ring
    _ ≤ ((N:ℝ)⁻¹)^2*t^2*((N:ℝ)*hsNormSq (A-B)) := by gcongr
    _ = _ := by field_simp [hN] <;> ring

end TruthMines.Core.Probability.GaussianWick.Wishart
end
