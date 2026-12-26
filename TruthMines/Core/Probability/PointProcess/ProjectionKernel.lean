/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.Ring
/-! # Finite-rank projection kernel: exact determinant marginals

Dyson integration by deleting a vertex in a permutation cycle. This
common argument applies to arbitrary integrable projection kernels,
including the native circular and Gaussian unitary ensembles. -/

@[expose] public section
set_option autoImplicit false
open Matrix Finset MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.ProjectionKernel
variable {X : Type*} [MeasurableSpace X] {k : ℕ} {K : X→X→ℂ} {μ : Measure X}

def correlationDeterminant (K : X→X→ℂ) (z : Fin k→X) : ℂ :=
  (Matrix.of fun i j=>K (z i) (z j)).det

private def term (K : X→X→ℂ) (z : Fin k→X) (σ : Equiv.Perm (Fin k)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, K (z (σ i)) (z i)

omit [MeasurableSpace X] in
private theorem correlationDeterminant_terms (z : Fin k→X) : correlationDeterminant K z = ∑ σ, term K z σ := by
  rw [correlationDeterminant,Matrix.det_apply']
  rfl

omit [MeasurableSpace X] in
private theorem term_fixed (z : Fin k→X) (x : X) (σ : Equiv.Perm (Fin k)) :
    term K (Fin.cons (α := fun _ => X) x z) (Equiv.Perm.decomposeFin.symm (0,σ)) = K x x*term K z σ := by
  unfold term
  rw [Equiv.Perm.decomposeFin.symm_sign,Fin.prod_univ_succ]
  simp only [ite_true,one_mul,Equiv.Perm.decomposeFin_symm_apply_zero,Fin.cons_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply,Fin.cons_succ]
  ring

omit [MeasurableSpace X] in
private theorem term_insert_factor (z : Fin k→X) (σ : Equiv.Perm (Fin k)) (s : Fin k) (x : X) :
      term K (Fin.cons (α := fun _ => X) x z) (Equiv.Perm.decomposeFin.symm (s.succ,σ)) =
        (-((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ j ∈ (Finset.univ.erase (σ.symm s)), K (z (σ j)) (z j)) *
          (K (z s) x * K x (z (σ.symm s))) := by
  let i := σ.symm s
  have hi : σ i = s := σ.apply_symm_apply _
  unfold term
  rw [Equiv.Perm.decomposeFin.symm_sign,Fin.prod_univ_succ]
  simp only [Fin.succ_ne_zero,ite_false,Units.val_neg,
    Int.cast_neg,neg_one_mul,Equiv.Perm.decomposeFin_symm_apply_zero,
    Fin.cons_succ,Fin.cons_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he' : (∏ j ∈ (Finset.univ.erase i),
      K (Fin.cons (α := fun _ => X) x z (Equiv.swap 0 s.succ (σ j).succ)) (z j)) =
      ∏ j ∈ (Finset.univ.erase i), K (z (σ j)) (z j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
      intro h
      have hji : j=i := σ.injective (Fin.succ_injective _ h |>.trans hi.symm)
      exact (Finset.mem_erase.mp hj).1 hji),Fin.cons_succ]
  rw [he',hi,Equiv.swap_apply_right,Fin.cons_zero]
  dsimp [i]
  ring

private theorem term_insert_integral (hrep : ∀ a b, (∫ x,K a x*K x b ∂μ)=K a b)
    (z : Fin k→X) (σ : Equiv.Perm (Fin k)) (s : Fin k) :
    (∫ x, term K (Fin.cons (α := fun _ => X) x z) (Equiv.Perm.decomposeFin.symm (s.succ,σ)) ∂μ) =
      -term K z σ := by
  let i := σ.symm s
  have hi : σ i = s := σ.apply_symm_apply _
  simp_rw [term_insert_factor]
  rw [integral_const_mul,hrep]
  unfold term
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hi]
  dsimp [i]
  ring

private theorem term_integrable (hdiag : Integrable (fun x=>K x x) μ)
    (hpair : ∀ a b, Integrable (fun x=>K a x*K x b) μ)
    (z : Fin k→X) (σ : Equiv.Perm (Fin (k+1))) :
    Integrable (fun x=>term K (Fin.cons (α := fun _=>X) x z) σ) μ := by
  obtain ⟨⟨i,τ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  refine Fin.cases ?_ (fun s=>?_) i
  · simp_rw [term_fixed]; exact hdiag.mul_const _
  · simp_rw [term_insert_factor]
    exact (hpair _ _).const_mul _

theorem integral_step (r : ℂ) (hdiag : Integrable (fun x=>K x x) μ)
    (htrace : (∫ x,K x x ∂μ)=r)
    (hpair : ∀ a b, Integrable (fun x=>K a x*K x b) μ)
    (hrep : ∀ a b, (∫ x,K a x*K x b ∂μ)=K a b)
    (z : Fin k→X) :
    (∫ x, correlationDeterminant K (Fin.cons (α := fun _=>X) x z) ∂μ)
      =(r-(k:ℂ))*correlationDeterminant K z := by
  simp_rw [correlationDeterminant_terms]
  rw [integral_finsetSum]
  · rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp_rw [term_fixed,integral_mul_const,htrace,term_insert_integral hrep]
    simp [Finset.mul_sum,Finset.sum_neg_distrib]
    conv_lhs => rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  · intro σ hσ
    exact term_integrable hdiag hpair z σ

variable {r m : ℕ}

def featureKernel (f : Fin r→X→ℂ) (a b : X) : ℂ :=
  ∑ j, f j a*star (f j b)

omit [MeasurableSpace X] in
private theorem term_feature_sum (f : Fin r→X→ℂ) (z : Fin k→X) (σ : Equiv.Perm (Fin k)) :
    term (featureKernel f) z σ=
      ((Equiv.Perm.sign σ : ℤ):ℂ)*∑ a : Fin k→Fin r,∏ i,
        f (a (σ.symm i)) (z i)*star (f (a i) (z i)) := by
  unfold term featureKernel
  rw [Fintype.prod_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,prod_mul_distrib]
  congr 1
  apply Fintype.prod_equiv σ
  intro i
  simp

theorem featureDet_integrable_append (f : Fin r→X→ℂ) [SigmaFinite μ]
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ) (z : Fin k→X) :
    Integrable (fun x : Fin m→X=>correlationDeterminant (featureKernel f) (Fin.append x z))
      (Measure.pi (fun _ : Fin m=>μ)) := by
  simp_rw [correlationDeterminant_terms,term_feature_sum]
  apply integrable_finsetSum
  intro σ _
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro a _
  have he (x : Fin m→X) :
      (∏ i : Fin (m+k), f (a (σ.symm i)) (Fin.append x z i)*star (f (a i) (Fin.append x z i)))=
        (∏ i : Fin m, f (a (σ.symm (Fin.castAdd k i))) (x i)*star (f (a (Fin.castAdd k i)) (x i)))*
        (∏ i : Fin k, f (a (σ.symm (Fin.natAdd m i))) (z i)*star (f (a (Fin.natAdd m i)) (z i))) := by
    rw [Fin.prod_univ_add]
    simp
  simp_rw [he]
  exact (Integrable.fintype_prod (fun i : Fin m=>hf (a (σ.symm (Fin.castAdd k i))) (a (Fin.castAdd k i)))).mul_const _

theorem featureKernel_diag_integrable (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ) :
    Integrable (fun x=>featureKernel f x x) μ := by
  unfold featureKernel
  exact integrable_finsetSum _ (fun i _=>hf i i)

theorem featureKernel_trace (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ)
    (ho : ∀ a b, (∫ x,f a x*star (f b x) ∂μ)=if a=b then 1 else 0) :
    (∫ x,featureKernel f x x ∂μ)=(r:ℂ) := by
  unfold featureKernel
  rw [integral_finsetSum _ (fun i _=>hf i i)]
  simp_rw [ho]
  simp

omit [MeasurableSpace X] in
private theorem featureKernel_pair_expand (f : Fin r→X→ℂ) (a b x : X) :
    featureKernel f a x*featureKernel f x b=
      ∑ i,∑ j,(f i a*star (f j b))*(f j x*star (f i x)) := by
  unfold featureKernel
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem featureKernel_pair_integrable (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ) (a b : X) :
    Integrable (fun x=>featureKernel f a x*featureKernel f x b) μ := by
  simp_rw [featureKernel_pair_expand]
  exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(hf j i).const_mul _))

theorem featureKernel_reproduce (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ)
    (ho : ∀ a b,(∫ x,f a x*star (f b x) ∂μ)=if a=b then 1 else 0)
    (a b : X) :
    (∫ x,featureKernel f a x*featureKernel f x b ∂μ)=featureKernel f a b := by
  simp_rw [featureKernel_pair_expand]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>(hf j i).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _=>(hf j _).const_mul _),integral_const_mul,ho,mul_ite,mul_one,mul_zero]
  simp [featureKernel]



omit [MeasurableSpace X] in
theorem correlationDeterminant_reindex {l : ℕ} (e : Fin k ≃ Fin l) (z : Fin l→X) :
    correlationDeterminant K (z ∘ e)=correlationDeterminant K z := by
  change (Matrix.submatrix (Matrix.of fun i j=>K (z i) (z j)) e e).det=
    (Matrix.of fun i j=>K (z i) (z j)).det
  exact Matrix.det_submatrix_equiv_self e _

private theorem integral_cons [SigmaFinite μ] (f : (Fin (k+1)→X)→ℂ)
    (hf : Integrable f (Measure.pi (fun _ : Fin (k+1)=>μ))) :
    (∫ z,f z ∂Measure.pi (fun _ : Fin (k+1)=>μ))=
      ∫ z : Fin k→X,∫ x : X,f (Fin.cons (α := fun _=>X) x z) ∂μ
        ∂Measure.pi (fun _ : Fin k=>μ) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (k+1)=>μ) 0).symm).integrable_comp_of_integrable hf
  have hi : Integrable (fun p : X×(Fin k→X)=>f (Fin.cons (α := fun _=>X) p.1 p.2))
      (μ.prod (Measure.pi (fun _ : Fin k=>μ))) := by
    simpa only [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Equiv.coe_fn_mk,Fin.insertNth_zero'] using h
  calc
    _=∫ p : X×(Fin k→X),f (Fin.cons (α := fun _=>X) p.1 p.2)
      ∂μ.prod (Measure.pi (fun _ : Fin k=>μ)) := by
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k+1)=>μ) 0).symm).integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_zero']
    _=_ := integral_prod_symm _ hi

theorem featureDet_marginal [SigmaFinite μ] (f : Fin r→X→ℂ)
    (hf : ∀ a b,Integrable (fun x=>f a x*star (f b x)) μ)
    (ho : ∀ a b,(∫ x,f a x*star (f b x) ∂μ)=if a=b then 1 else 0)
    (m : ℕ) (h : m+k≤r) (z : Fin k→X) :
    (∫ x : Fin m→X,correlationDeterminant (featureKernel f) (Fin.append x z)
      ∂Measure.pi (fun _ : Fin m=>μ))=
      ((r-k).descFactorial m:ℂ)*correlationDeterminant (featureKernel f) z := by
  induction m with
  | zero =>
    have he (x : Fin 0→X) : correlationDeterminant (featureKernel f) (Fin.append x z)=
        correlationDeterminant (featureKernel f) z := by
      rw [Fin.append_left_nil _ _ rfl]
      exact correlationDeterminant_reindex (Fin.castOrderIso (Nat.zero_add k)).toEquiv z
    simp_rw [he]
    simp [Measure.real]
  | succ m hm =>
    rw [integral_cons (fun x : Fin (m+1)→X=>correlationDeterminant (featureKernel f) (Fin.append x z))
      (featureDet_integrable_append f hf z)]
    have he (x : X) (y : Fin m→X) :
        correlationDeterminant (featureKernel f) (Fin.append (Fin.cons (α := fun _=>X) x y) z)=
          correlationDeterminant (featureKernel f) (Fin.cons (α := fun _=>X) x (Fin.append y z)) := by
      rw [Fin.append_cons]
      exact correlationDeterminant_reindex (Fin.castOrderIso (Nat.add_right_comm m 1 k)).toEquiv _
    simp_rw [he,integral_step (r:ℂ) (featureKernel_diag_integrable f hf) (featureKernel_trace f hf ho)
      (featureKernel_pair_integrable f hf) (featureKernel_reproduce f hf ho)]
    rw [integral_const_mul,hm (by omega),Nat.descFactorial_succ,Nat.cast_mul]
    have hn : ((r-k-m:ℕ):ℂ)=(r:ℂ)-(m+k:ℕ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add]
      ring
    rw [hn]
    ring

end TruthMines.Core.Probability.ProjectionKernel
