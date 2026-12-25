/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Unitary
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The projection kernel and all finite CUE determinant marginals

Rank-one Haar monomial orthogonality yields the genuine Fourier projection
kernel. Its Gram determinant is the squared Weyl denominator at full
rank, nonnegative at every rank, and zero beyond the rank. Deleting one
vertex of each permutation cycle proves the exact marginal recursion
without inverses or noncollision assumptions.

Dyson CUE correlation identity: Forrester–Shen, *Finite size corrections
in the bulk for circular beta ensembles*, Forum of Mathematics, Sigma
(2026) 14:e105, §1.1, equations (1.1)–(1.4).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Topology ComplexOrder
open Matrix Finset MeasureTheory Filter
open TruthMines.Core
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

attribute [local fun_prop] continuous_un1Entry

variable {N k : ℕ}

def kernel (N : ℕ) (z w : UN 1) : ℂ :=
  ∑ m : Fin N, un1Entry z ^ (m:ℕ) * star (un1Entry w ^ (m:ℕ))

theorem continuous_kernel : Continuous (fun p : UN 1 × UN 1 => kernel N p.1 p.2) := by
  unfold kernel
  fun_prop

theorem kernel_self (z : UN 1) : kernel N z z = N := by
  unfold kernel
  simp_rw [complex_mul_star_eq_norm_sq,norm_pow,un1Entry_norm,one_pow]
  simp

theorem character_orthogonality (a b : ℕ) :
    (∫ z : UN 1, star (un1Entry z ^ a) * un1Entry z ^ b ∂unHaar 1) = if a=b then 1 else 0 := by
  have h (z : UN 1) : star (un1Entry z) = (un1Entry z)⁻¹ := by
    symm
    apply (mul_eq_one_iff_inv_eq₀ (un1Entry_ne_zero z)).1
    rw [complex_mul_star_eq_norm_sq,un1Entry_norm]
    norm_num
  have he (z : UN 1) : star (un1Entry z ^ a) * un1Entry z ^ b = un1Entry z ^ (-(a:ℤ)+(b:ℤ)) := by
    rw [star_pow,h,zpow_add₀ (un1Entry_ne_zero z),_root_.zpow_neg,zpow_natCast,zpow_natCast,inv_pow]
  simp_rw [he]
  rw [integral_un1Entry_zpow]
  have hz : -(a:ℤ)+(b:ℤ)=0 ↔ a=b := by omega
  simp only [hz]

theorem kernel_reproduce (z w : UN 1) :
    (∫ x, kernel N z x * kernel N x w ∂unHaar 1) = kernel N z w := by
  unfold kernel
  have he (x : UN 1) :
      (∑ m : Fin N, un1Entry z ^ (m:ℕ) * star (un1Entry x ^ (m:ℕ))) *
       (∑ m : Fin N, un1Entry x ^ (m:ℕ) * star (un1Entry w ^ (m:ℕ))) =
      ∑ a : Fin N, ∑ b : Fin N, un1Entry z ^ (a:ℕ) * star (un1Entry x ^ (a:ℕ)) *
            (un1Entry x ^ (b:ℕ) * star (un1Entry w ^ (b:ℕ))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · have he (b : Fin N) :
          (∫ x, un1Entry z ^ (a:ℕ) * star (un1Entry x ^ (a:ℕ)) *
            (un1Entry x ^ (b:ℕ) * star (un1Entry w ^ (b:ℕ))) ∂unHaar 1) =
          if a=b then un1Entry z ^ (a:ℕ) * star (un1Entry w ^ (b:ℕ)) else 0 := by
        calc
          _ = (∫ x, (un1Entry z ^ (a:ℕ) * star (un1Entry w ^ (b:ℕ))) *
              (star (un1Entry x ^ (a:ℕ)) * un1Entry x ^ (b:ℕ)) ∂unHaar 1) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          _ = _ := by rw [integral_const_mul,character_orthogonality]; simp [Fin.ext_iff]
      simp_rw [he]
      simp
    · intro b hb
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
  · intro a ha
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

def correlationDeterminant (N : ℕ) (z : FullTorus k) : ℂ := (Matrix.of fun i j => kernel N (z i) (z j)).det

theorem correlationDeterminant_full (z : FullTorus N) : correlationDeterminant N z = fullWeylWeight N z := by
  let V := Matrix.vandermonde fun i => un1Entry (z i)
  have he : (Matrix.of fun i j => kernel N (z i) (z j)) = V * Vᴴ := by
    ext i j
    simp [V,Matrix.mul_apply,Matrix.vandermonde,kernel]
  rw [correlationDeterminant,he,det_mul,det_conjTranspose]
  exact mul_comm _ _

/-- The actual Fourier feature matrix, including rectangular ranks k by N. -/
def features (N : ℕ) (z : FullTorus k) : Matrix (Fin k) (Fin N) ℂ :=
  Matrix.of fun i m => un1Entry (z i) ^ (m:ℕ)

theorem kernel_matrix_eq_gram (z : FullTorus k) :
    (Matrix.of fun i j => kernel N (z i) (z j)) = features N z * (features N z)ᴴ := by
  ext i j
  simp [features,kernel,Matrix.mul_apply]

/-- The determinantal density is real nonnegative in every rank. -/
theorem correlationDeterminant_nonneg (z : FullTorus k) : 0 ≤ correlationDeterminant N z := by
  rw [correlationDeterminant,kernel_matrix_eq_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).det_nonneg

/-- Higher factorial correlations vanish beyond the number of points. -/
theorem correlationDeterminant_zero_of_rank_lt (h : N < k) (z : FullTorus k) : correlationDeterminant N z = 0 := by
  rw [correlationDeterminant,kernel_matrix_eq_gram]
  by_contra hdet
  have hr := Matrix.rank_of_det_ne_zero hdet
  have hb := (Matrix.rank_mul_le_left (features N z) (features N z)ᴴ).trans
      (Matrix.rank_le_card_width (features N z))
  rw [hr,Fintype.card_fin,Fintype.card_fin] at hb
  omega

attribute [local fun_prop] continuous_kernel

private def term (N : ℕ) (z : FullTorus k) (σ : Equiv.Perm (Fin k)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, kernel N (z (σ i)) (z i)

private theorem correlationDeterminant_terms (z : FullTorus k) : correlationDeterminant N z = ∑ σ, term N z σ := by
  rw [correlationDeterminant,Matrix.det_apply']
  rfl

private theorem term_fixed (z : FullTorus k) (x : UN 1) (σ : Equiv.Perm (Fin k)) :
    term N (Fin.cons (α := fun _ => UN 1) x z) (Equiv.Perm.decomposeFin.symm (0,σ)) = (N:ℂ)*term N z σ := by
  unfold term
  rw [Equiv.Perm.decomposeFin.symm_sign,Fin.prod_univ_succ]
  simp only [ite_true,one_mul,Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero,
    kernel_self,Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply,Fin.cons_succ]
  ring

private theorem term_insert_integral (z : FullTorus k) (σ : Equiv.Perm (Fin k)) (s : Fin k) :
    (∫ x, term N (Fin.cons (α := fun _ => UN 1) x z) (Equiv.Perm.decomposeFin.symm (s.succ,σ)) ∂unHaar 1)
      = -term N z σ := by
  let i := σ.symm s
  have hi : σ i = s := σ.apply_symm_apply _
  let c := -((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ j ∈ (Finset.univ.erase i), kernel N (z (σ j)) (z j)
  have he (x : UN 1) :
      term N (Fin.cons (α := fun _ => UN 1) x z) (Equiv.Perm.decomposeFin.symm (s.succ,σ)) =
        c * (kernel N (z s) x * kernel N x (z i)) := by
    unfold term
    rw [Equiv.Perm.decomposeFin.symm_sign,Fin.prod_univ_succ]
    simp only [Fin.succ_ne_zero,ite_false,Units.val_neg,
      Int.cast_neg,neg_one_mul,Equiv.Perm.decomposeFin_symm_apply_zero,
      Fin.cons_succ,Fin.cons_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have he' : (∏ j ∈ (Finset.univ.erase i),
        kernel N (Fin.cons (α := fun _ => UN 1) x z (Equiv.swap 0 s.succ (σ j).succ)) (z j)) =
        ∏ j ∈ (Finset.univ.erase i), kernel N (z (σ j)) (z j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro h
        have hji : j=i := σ.injective (Fin.succ_injective _ h |>.trans hi.symm)
        exact (Finset.mem_erase.mp hj).1 hji),Fin.cons_succ]
    rw [he',hi,Equiv.swap_apply_right,Fin.cons_zero]
    dsimp [c]
    ring
  simp_rw [he]
  rw [integral_const_mul,kernel_reproduce]
  unfold term
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hi]
  dsimp [c]
  ring

private theorem continuous_term_cons (z : FullTorus k) (σ : Equiv.Perm (Fin (k+1))) :
    Continuous (fun x : UN 1 => term N (Fin.cons (α := fun _ => UN 1) x z) σ) := by
  have h (j : Fin (k+1)) : Continuous (fun x : UN 1 => Fin.cons (α := fun _ => UN 1) x z j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change Continuous (fun x : UN 1 => x)
      exact continuous_id
    · change Continuous (fun _ : UN 1 => z i)
      exact continuous_const
  unfold term
  apply continuous_const.mul
  apply continuous_finsetProd
  intro j hj
  exact continuous_kernel.comp ((h (σ j)).prodMk (h j))

theorem correlationDeterminant_integral_step (z : FullTorus k) :
    (∫ x, correlationDeterminant N (Fin.cons (α := fun _ => UN 1) x z) ∂unHaar 1) = ((N:ℂ)-(k:ℂ)) * correlationDeterminant N z := by
  simp_rw [correlationDeterminant_terms]
  rw [integral_finsetSum]
  · rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp_rw [term_fixed,integral_const,probReal_univ,one_smul,term_insert_integral]
    simp [Finset.mul_sum,Finset.sum_neg_distrib]
    conv_lhs => rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · intro σ hσ
    exact (continuous_term_cons z σ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_correlationDeterminant : Continuous (correlationDeterminant N (k:=k)) := by
  unfold correlationDeterminant
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun z : FullTorus k => kernel N (z i) (z j))
  have hi : Continuous (fun z : FullTorus k => z i) := continuous_apply i
  have hj : Continuous (fun z : FullTorus k => z j) := continuous_apply j
  exact (continuous_kernel (N:=N)).comp (hi.prodMk hj)

theorem correlationDeterminant_reindex {l : ℕ} (e : Fin k ≃ Fin l) (z : FullTorus l) :
    correlationDeterminant N (z ∘ e) = correlationDeterminant N z := by
  change (Matrix.submatrix (Matrix.of fun i j => kernel N (z i) (z j)) e e).det =
    (Matrix.of fun i j => kernel N (z i) (z j)).det
  exact Matrix.det_submatrix_equiv_self e _

private theorem continuous_consProd : Continuous
    (fun p : UN 1 × FullTorus k => Fin.cons (α := fun _ => UN 1) p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

private theorem integral_cons (f : FullTorus (k+1) → ℂ) (hf : Continuous f) :
    (∫ z, f z ∂fullHaar (k+1)) =
      ∫ z : FullTorus k, ∫ x : UN 1, f (Fin.cons (α := fun _ => UN 1) x z) ∂unHaar 1 ∂fullHaar k := by
  have h : Continuous (fun p : UN 1 × FullTorus k => f (Fin.cons (α := fun _ => UN 1) p.1 p.2)) :=
    hf.comp continuous_consProd
  calc
    _ = ∫ p : UN 1 × FullTorus k, f (Fin.cons (α := fun _ => UN 1) p.1 p.2)
        ∂(unHaar 1).prod (fullHaar k) := by
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => unHaar 1) 0).symm).integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_zero']
    _ = _ := integral_prod_symm _ (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem continuous_append_left {m : ℕ} (z : FullTorus k) :
    Continuous (fun x : FullTorus m => Fin.append x z) := by
  apply continuous_pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [Fin.append_left] using (continuous_apply i : Continuous (fun x : FullTorus m => x i))
  · simpa only [Fin.append_right] using (continuous_const : Continuous (fun _ : FullTorus m => z i))

theorem correlationDeterminant_marginal (m : ℕ) (h : m+k ≤ N) (z : FullTorus k) :
    (∫ x : FullTorus m, correlationDeterminant N (Fin.append x z) ∂fullHaar m) =
      ((N-k).descFactorial m:ℂ) * correlationDeterminant N z := by
  induction m with
  | zero =>
    have he (x : FullTorus 0) : correlationDeterminant N (Fin.append x z) = correlationDeterminant N z := by
      rw [Fin.append_left_nil _ _ rfl]
      exact correlationDeterminant_reindex (Fin.castOrderIso (Nat.zero_add k)).toEquiv z
    simp_rw [he]
    simp
  | succ m hm =>
    rw [integral_cons (fun x : FullTorus (m+1) => correlationDeterminant N (Fin.append x z))
      ((continuous_correlationDeterminant (N:=N)).comp (continuous_append_left z))]
    have he (x : UN 1) (y : FullTorus m) :
        correlationDeterminant N (Fin.append (Fin.cons (α := fun _ => UN 1) x y) z) =
          correlationDeterminant N (Fin.cons (α := fun _ => UN 1) x (Fin.append y z)) := by
      rw [Fin.append_cons]
      exact correlationDeterminant_reindex (Fin.castOrderIso (Nat.add_right_comm m 1 k)).toEquiv _
    simp_rw [he,correlationDeterminant_integral_step]
    rw [integral_const_mul,hm (by omega),Nat.descFactorial_succ,Nat.cast_mul]
    have hn : ((N-k-m:ℕ):ℂ) = (N:ℂ) - (m+k:ℕ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add]
      ring
    rw [hn]
    ring

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
