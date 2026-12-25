/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.ComplexGaussian
public import TruthMines.Core.Probability.FreeProbability.PairPartition
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Gaussian integration by parts and the exact Wick formula

The expectation is ordinary integration of actual polynomials in independent complex Gaussian coordinates and their conjugates. The complete Wick pairing expansion follows from polynomial integration by parts, not an assumed Gaussian-moment rule.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory MvPolynomial
open scoped BigOperators
open MeasureTheory Finset MvPolynomial
open scoped BigOperators
open TruthMines.Core.Probability.ComplexGaussian
noncomputable section
namespace TruthMines.Core.Probability.GaussianWick
variable {ι : Type*} [Fintype ι]

def iidComplexGaussian (ι : Type*) [Fintype ι] : Measure (ι→ℂ) :=
  Measure.pi (fun _ : ι=>cGaussian 1)

local instance cGaussianOneProbability : IsProbabilityMeasure (cGaussian 1) :=
  cGaussian_probability (by norm_num)

instance : IsProbabilityMeasure (iidComplexGaussian ι) := by
  unfold iidComplexGaussian
  infer_instance

abbrev GPoly (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ

def gaussianValues (z : ι→ℂ) : ι ⊕ ι → ℂ := Sum.elim z (fun j=>star (z j))
def realize (p : GPoly ι) (z : ι→ℂ) : ℂ := eval (gaussianValues z) p
def oneMoment (a b : ℕ) : ℂ := if a=b then (a.factorial:ℂ) else 0

theorem oneMoment_left (a b : ℕ) :
    oneMoment (a+1) b=(b:ℂ)*oneMoment a (b-1) := by
  cases b with
  | zero => simp [oneMoment]
  | succ b =>
    by_cases h : a=b
    · subst b
      simp [oneMoment,Nat.factorial_succ,Nat.cast_mul]
    · have hh : a+1≠b+1 := by omega
      simp [oneMoment,h,hh]

theorem oneMoment_right (a b : ℕ) :
    oneMoment a (b+1)=(a:ℂ)*oneMoment (a-1) b := by
  cases a with
  | zero => simp [oneMoment]
  | succ a =>
    by_cases h : a=b
    · subst b
      simp [oneMoment,Nat.factorial_succ,Nat.cast_mul]
    · have hh : a+1≠b+1 := by omega
      simp [oneMoment,h,hh]

theorem realize_monomial (m : (ι ⊕ ι) →₀ ℕ) (c : ℂ) (z : ι→ℂ) :
    realize (monomial m c) z =
      c*∏ j,z j^(m (Sum.inl j : ι ⊕ ι))*star (z j)^(m (Sum.inr j : ι ⊕ ι)) := by
  classical
  rw [realize,eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Fintype.prod_sum_type,Finset.prod_mul_distrib]
  rfl

theorem realize_integrable (p : GPoly ι) : Integrable (realize p) (iidComplexGaussian ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    change Integrable (fun z=>realize (monomial m c) z) _
    simp_rw [realize_monomial]
    exact (Integrable.fintype_prod (fun j=>gaussianMixed_integrable
      (by norm_num : 0<(1:ℝ)) (m (Sum.inl j : ι ⊕ ι)) (m (Sum.inr j : ι ⊕ ι)))).const_mul c
  | add p q hp hq =>
    change Integrable (fun z=>realize (p+q) z) _
    simp only [realize,map_add]
    exact hp.add hq

def expectation : GPoly ι →ₗ[ℂ] ℂ where
  toFun p := ∫ z,realize p z ∂iidComplexGaussian ι
  map_add' p q := by
    simpa only [realize,map_add] using integral_add (realize_integrable p) (realize_integrable q)
  map_smul' c p := by simp [realize,Algebra.smul_def,integral_const_mul]

theorem expectation_monomial (m : (ι ⊕ ι) →₀ ℕ) (c : ℂ) :
    expectation (monomial m c) = c*∏ j,oneMoment (m (Sum.inl j : ι ⊕ ι)) (m (Sum.inr j : ι ⊕ ι)) := by
  classical
  change (∫ z,realize (monomial m c) z ∂iidComplexGaussian ι)=_
  simp_rw [realize_monomial]
  rw [integral_const_mul]
  unfold iidComplexGaussian
  rw [integral_fintype_prod_eq_prod (fun j (z : ℂ)=>z^(m (Sum.inl j : ι ⊕ ι))*star z^(m (Sum.inr j : ι ⊕ ι)))]
  simp_rw [gaussianMixed (by norm_num : 0<(1:ℝ))]
  simp [oneMoment]

theorem expectation_one : expectation (1 : GPoly ι)=1 := by
  change (∫ z,realize (1 : GPoly ι) z ∂iidComplexGaussian ι)=_
  simp [realize]

theorem expectation_X_left (i : ι) (p : GPoly ι) :
    expectation (X (Sum.inl i : ι ⊕ ι)*p)=expectation (pderiv (Sum.inr i : ι ⊕ ι) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [mul_add,hp,hq]
  | monomial m c =>
    rw [X,monomial_mul_monomial,pderiv_monomial,one_mul,expectation_monomial,
      expectation_monomial,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_univ i)]
    have hp : (∏ j ∈ univ.erase i,
        oneMoment ((Finsupp.single (Sum.inl i : ι ⊕ ι) 1+m : (ι ⊕ ι) →₀ ℕ) (Sum.inl j : ι ⊕ ι)) ((Finsupp.single (Sum.inl i : ι ⊕ ι) 1+m : (ι ⊕ ι) →₀ ℕ) (Sum.inr j : ι ⊕ ι))) =
      ∏ j ∈ univ.erase i,oneMoment ((m-Finsupp.single (Sum.inr i : ι ⊕ ι) 1 : (ι ⊕ ι) →₀ ℕ) (Sum.inl j : ι ⊕ ι))
        ((m-Finsupp.single (Sum.inr i : ι ⊕ ι) 1 : (ι ⊕ ι) →₀ ℕ) (Sum.inr j : ι ⊕ ι)) := by
      apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      simp [Finsupp.single_apply,hji,hji.symm]
    rw [hp]
    simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,ite_true,ite_false,zero_add,tsub_zero]
    rw [add_comm 1,oneMoment_left]
    ring

theorem expectation_X_right (i : ι) (p : GPoly ι) :
    expectation (X (Sum.inr i : ι ⊕ ι)*p)=expectation (pderiv (Sum.inl i : ι ⊕ ι) p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [mul_add,hp,hq]
  | monomial m c =>
    rw [X,monomial_mul_monomial,pderiv_monomial,one_mul,expectation_monomial,
      expectation_monomial,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_univ i)]
    have hp : (∏ j ∈ univ.erase i,
        oneMoment ((Finsupp.single (Sum.inr i : ι ⊕ ι) 1+m : (ι ⊕ ι) →₀ ℕ) (Sum.inl j : ι ⊕ ι)) ((Finsupp.single (Sum.inr i : ι ⊕ ι) 1+m : (ι ⊕ ι) →₀ ℕ) (Sum.inr j : ι ⊕ ι))) =
      ∏ j ∈ univ.erase i,oneMoment ((m-Finsupp.single (Sum.inl i : ι ⊕ ι) 1 : (ι ⊕ ι) →₀ ℕ) (Sum.inl j : ι ⊕ ι))
        ((m-Finsupp.single (Sum.inl i : ι ⊕ ι) 1 : (ι ⊕ ι) →₀ ℕ) (Sum.inr j : ι ⊕ ι)) := by
      apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      simp [Finsupp.single_apply,hji,hji.symm]
    rw [hp]
    simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,ite_true,ite_false,zero_add,tsub_zero]
    rw [add_comm 1,oneMoment_right]
    ring

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

structure GaussianLinear (ι : Type*) where
  direct : ι → ℂ
  conjugate : ι → ℂ

def GaussianLinear.polynomial (f : GaussianLinear ι) : GPoly ι :=
  ∑ j,(C (f.direct j)*X (.inl j)+C (f.conjugate j)*X (.inr j))

def GaussianLinear.covariance (f g : GaussianLinear ι) : ℂ :=
  ∑ j,(f.direct j*g.conjugate j+f.conjugate j*g.direct j)

theorem GaussianLinear.covariance_symm (f g : GaussianLinear ι) :
    f.covariance g=g.covariance f := by
  apply sum_congr rfl
  intro j _
  ring

theorem GaussianLinear.pderiv_left (f : GaussianLinear ι) (i : ι) :
    pderiv (Sum.inl i) f.polynomial=C (f.direct i) := by
  classical
  simp only [GaussianLinear.polynomial,map_sum,map_add,pderiv_C_mul,pderiv_X,
    Pi.single_apply,Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,mul_zero,add_zero]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [h,h.symm]
  · simp

theorem GaussianLinear.pderiv_right (f : GaussianLinear ι) (i : ι) :
    pderiv (Sum.inr i) f.polynomial=C (f.conjugate i) := by
  classical
  simp only [GaussianLinear.polynomial,map_sum,map_add,pderiv_C_mul,pderiv_X,
    Pi.single_apply,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,mul_zero,zero_add]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [h,h.symm]
  · simp

theorem GaussianLinear.expectation_mul (f : GaussianLinear ι) (p : GPoly ι) :
    expectation (f.polynomial*p) =
      ∑ j,(f.direct j*expectation (pderiv (.inr j) p)+
        f.conjugate j*expectation (pderiv (.inl j) p)) := by
  simp only [GaussianLinear.polynomial,sum_mul,add_mul,map_sum,map_add,mul_assoc]
  apply sum_congr rfl
  intro j _
  simp only [C_mul',LinearMap.map_smul,smul_eq_mul,expectation_X_left,expectation_X_right]

private theorem pderiv_finset_prod (i : ι ⊕ ι) (f : κ → GPoly ι) (s : Finset κ) :
    pderiv i (∏ j∈s,f j)=∑ j∈s,pderiv i (f j)*(∏ k∈s.erase j,f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,pderiv_mul,ih,sum_insert hj,erase_insert hj,mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hne : j≠k := fun h=>hj (h ▸ hk)
    rw [erase_insert_of_ne hne,prod_insert (notMem_mono (erase_subset _ _) hj)]
    ring

theorem GaussianLinear.expectation_mul_prod (f : GaussianLinear ι) (g : κ → GaussianLinear ι)
    (s : Finset κ) :
    expectation (f.polynomial*∏ j∈s,(g j).polynomial) =
      ∑ j∈s,f.covariance (g j)*expectation (∏ k∈s.erase j,(g k).polynomial) := by
  classical
  rw [GaussianLinear.expectation_mul]
  simp only [pderiv_finset_prod,GaussianLinear.pderiv_left,GaussianLinear.pderiv_right,
    map_sum,C_mul',LinearMap.map_smul,smul_eq_mul,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [GaussianLinear.covariance,sum_mul]
  apply sum_congr rfl
  intro k _
  ring

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
variable {ι α : Type*} [Fintype ι] [LinearOrder α]

def blockCovariance (g : α → GaussianLinear ι) (B : Finset α) : ℂ :=
  if h : B.Nonempty then (g (B.min' h)).covariance (g (B.max' h)) else 0

theorem blockCovariance_pair (g : α → GaussianLinear ι) (a b : α) :
    blockCovariance g {a,b}=(g a).covariance (g b) := by
  classical
  have hne : ({a,b}:Finset α).Nonempty := by simp
  unfold blockCovariance
  rw [dif_pos hne]
  by_cases hab : a≤b
  · have hlo : ({a,b}:Finset α).min' hne=a := by
      apply le_antisymm (min'_le _ _ (by simp))
      exact le_min' _ _ _ (by simp [hab])
    have hhi : ({a,b}:Finset α).max' hne=b := by
      apply le_antisymm (max'_le _ _ _ (by simp [hab])) (le_max' _ _ (by simp))
    rw [hlo,hhi]
  · have hba : b≤a := le_of_not_ge hab
    have hlo : ({a,b}:Finset α).min' hne=b := by
      apply le_antisymm (min'_le _ _ (by simp))
      exact le_min' _ _ _ (by simp [hba])
    have hhi : ({a,b}:Finset α).max' hne=a := by
      apply le_antisymm (max'_le _ _ _ (by simp [hba])) (le_max' _ _ (by simp))
    rw [hlo,hhi,GaussianLinear.covariance_symm]

def pairingWeight (g : α → GaussianLinear ι) {s : Finset α} (P : PairPartition s) : ℂ :=
  ∏ B∈P.val.parts,blockCovariance g B

theorem pairingWeight_insert (g : α → GaussianLinear ι) {s : Finset α} {a b : α}
    (ha : a∈s) (hb : b∈s.erase a) (Q : PairPartition (pairResidual s a b)) :
    pairingWeight g (insertPair ha hb Q)=(g a).covariance (g b)*pairingWeight g Q := by
  unfold pairingWeight
  rw [insertPair_parts,prod_insert,blockCovariance_pair]
  intro hB
  have hsub := Q.val.subset hB
  exact (mem_sdiff.mp (hsub (show a∈({a,b}:Finset α) by simp))).2 (by simp)

theorem pairing_sum_split (g : α → GaussianLinear ι) {s : Finset α} {a : α} (ha : a∈s) :
    (∑ P : PairPartition s,pairingWeight g P)=
      ∑ b∈s.erase a,(g a).covariance (g b)*
        ∑ Q : PairPartition (pairResidual s a b),pairingWeight g Q := by
  classical
  rw [← Fintype.sum_equiv (pairingSplit ha).symm (fun q=>pairingWeight g ((pairingSplit ha).symm q))
    (fun P=>pairingWeight g P) (fun _=>rfl),Fintype.sum_sigma]
  change (∑ b : {b // b∈s.erase a},∑ Q : PairPartition (pairResidual s a b.val),
    pairingWeight g (insertPair ha b.property Q))=_
  simp_rw [pairingWeight_insert,← mul_sum]
  exact sum_attach (s.erase a) (fun b=> (g a).covariance (g b)*
    ∑ Q : PairPartition (pairResidual s a b),pairingWeight g Q)

theorem gaussian_wick (g : α → GaussianLinear ι) (s : Finset α) :
    expectation (∏ j∈s,(g j).polynomial)=∑ P : PairPartition s,pairingWeight g P := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      rw [← prod_erase_mul _ _ ha,mul_comm,GaussianLinear.expectation_mul_prod,pairing_sum_split g ha]
      apply sum_congr rfl
      intro b hb
      have he : (s.erase a).erase b=pairResidual s a b := by ext x; simp [pairResidual]; tauto
      have hstrict : pairResidual s a b ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun hEq=>by have hh := pairResidual_card ha hb; rw [hEq] at hh; omega⟩
      rw [he,ih (pairResidual s a b) hstrict]
    · have hs : s=∅ := not_nonempty_iff_eq_empty.mp h
      subst s
      rw [prod_empty,expectation_one]
      have hparts (P : Finpartition (∅ : Finset α)) : P.parts=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        exact P.ne_empty hB (Finset.subset_empty.mp (P.subset hB))
      let P : PairPartition (∅ : Finset α) := ⟨⊥,by simp⟩
      haveI : Unique (PairPartition (∅ : Finset α)) :=
        ⟨⟨P⟩,fun Q=>Subtype.ext (Finpartition.ext ((hparts Q.val).trans (hparts P.val).symm))⟩
      rw [Fintype.sum_unique]
      simp [pairingWeight,hparts]

end TruthMines.Core.Probability.GaussianWick
