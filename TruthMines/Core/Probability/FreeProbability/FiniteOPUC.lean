/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.LinearAlgebra.UnitarySpectrum

/-! # Finite orthogonal polynomials on the unit circle

For the actual positive atomic probability law with distinct unit-circle
support, monic orthogonal polynomials exist uniquely at every degree up
to the support size. The classical Szegő recurrences give complex
Verblunsky coefficients in the open disk, with terminal coefficient of
modulus one, and the exact weighted Vandermonde Gram determinant.

Reference: Killip–Nenciu, *Matrix models for circular ensembles*, IMRN
2004, §2 (2.1)–(2.3), Lemma 4.1. The subsequent CMV representation
uses the native normalized polynomials proved here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial Finset Complex Real
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

structure CircleData (n : ℕ) where
  z : Fin n→ℂ
  w : Fin n→ℝ
  distinct : Function.Injective z
  unit : ∀ i,Complex.normSq (z i)=1
  weight_pos : ∀ i,0<w i
  normed : ∑ i,w i=1

def pair {n : ℕ} (d : CircleData n) (p q : ℂ[X]) : ℂ :=
  ∑ i,(d.w i:ℂ)*star (p.eval (d.z i))*q.eval (d.z i)

def normPoly {n : ℕ} (d : CircleData n) (p : ℂ[X]) : ℝ :=
  ∑ i,d.w i*Complex.normSq (p.eval (d.z i))

theorem pair_self {n : ℕ} (d : CircleData n) (p : ℂ[X]) :
    pair d p p=(normPoly d p:ℂ) := by
  unfold pair normPoly
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,← Complex.mul_conj]
  simp only [star_def]
  ring

theorem pair_add_right {n : ℕ} (d : CircleData n) (p q r : ℂ[X]) :
    pair d p (q+r)=pair d p q+pair d p r := by
  simp [pair,Polynomial.eval_add,mul_add,Finset.sum_add_distrib]

theorem pair_sub_right {n : ℕ} (d : CircleData n) (p q r : ℂ[X]) :
    pair d p (q-r)=pair d p q-pair d p r := by
  simp [pair,Polynomial.eval_sub,mul_sub,Finset.sum_sub_distrib]

theorem pair_C_mul_right {n : ℕ} (d : CircleData n) (p q : ℂ[X]) (c : ℂ) :
    pair d p (C c*q)=c*pair d p q := by
  simp only [pair,Polynomial.eval_mul,Polynomial.eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by ring

theorem pair_conj {n : ℕ} (d : CircleData n) (p q : ℂ[X]) :
    star (pair d p q)=pair d q p := by
  unfold pair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [star_mul,star_star,Complex.star_def]
  ring

theorem pair_sub_left {n : ℕ} (d : CircleData n) (p q r : ℂ[X]) :
    pair d (p-q) r=pair d p r-pair d q r := by
  rw [← pair_conj, pair_sub_right,star_sub,pair_conj,pair_conj]

theorem pair_C_mul_left {n : ℕ} (d : CircleData n) (p q : ℂ[X]) (c : ℂ) :
    pair d (C c*p) q=star c*pair d p q := by
  rw [← pair_conj,pair_C_mul_right,star_mul,pair_conj]
  ring

theorem normPoly_nonneg {n : ℕ} (d : CircleData n) (p : ℂ[X]) : 0≤normPoly d p :=
  Finset.sum_nonneg fun i _=>mul_nonneg (d.weight_pos i).le (Complex.normSq_nonneg _)

theorem normPoly_zero_eval {n : ℕ} (d : CircleData n) (p : ℂ[X]) (h : normPoly d p=0) :
    ∀ i,p.eval (d.z i)=0 := by
  intro i
  have hle := Finset.single_le_sum (f:=fun i=>d.w i*Complex.normSq (p.eval (d.z i)))
    (fun i _=>mul_nonneg (d.weight_pos i).le (Complex.normSq_nonneg _)) (Finset.mem_univ i)
  change d.w i*Complex.normSq (p.eval (d.z i))≤normPoly d p at hle
  rw [h] at hle
  have he : Complex.normSq (p.eval (d.z i))=0 := by
    by_contra hn
    exact (not_lt_of_ge hle) (mul_pos (d.weight_pos i) (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hn)))
  exact Complex.normSq_eq_zero.mp he

theorem normPoly_pos {n : ℕ} (d : CircleData n) (p : ℂ[X]) (hp : p≠0) (hdeg : p.natDegree<n) :
    0<normPoly d p := by
  refine lt_of_le_of_ne (normPoly_nonneg d p) ?_
  intro h
  exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p d.distinct
    (normPoly_zero_eval d p h.symm) (by simpa using hdeg))

def starReverse (p : ℂ[X]) : ℂ[X] := p.reverse.map (starRingEnd ℂ)

theorem starReverse_coeff_zero (p : ℂ[X]) (hp : p.Monic) :
    (starReverse p).coeff 0=1 := by
  simp [starReverse,Polynomial.coeff_reverse,hp.leadingCoeff]

theorem starReverse_degree (p : ℂ[X]) : (starReverse p).natDegree≤p.natDegree :=
  (Polynomial.natDegree_map_le).trans (Polynomial.reverse_natDegree_le p)

theorem starReverse_eval (p : ℂ[X]) (z : ℂ) (hz : Complex.normSq z=1) :
    (starReverse p).eval z=z^p.natDegree*star (p.eval z) := by
  have hz' : z≠0 := by intro he; simp [he] at hz
  have hconj : star z=z⁻¹ := by
    rw [← one_div]; apply (eq_div_iff hz').2
    rw [mul_comm,Complex.star_def,Complex.mul_conj,hz,Complex.ofReal_one]
  have hzc : star z≠0 := by simpa using hz'
  letI : Invertible (star z) := invertibleOfNonzero hzc
  have h := Polynomial.eval₂_reverse_mul_pow (starRingEnd ℂ) (star z) p
  rw [invOf_eq_inv,hconj,inv_inv,← Polynomial.eval_map] at h
  have hr : Polynomial.eval₂ (starRingEnd ℂ) (star z) p=star (p.eval z) :=
    Polynomial.eval₂_at_apply (starRingEnd ℂ) z
  rw [hconj] at hr
  rw [hr] at h
  have hpow : (z⁻¹)^p.natDegree≠0 := pow_ne_zero _ (inv_ne_zero hz')
  calc
    _=star (p.eval z)/(z⁻¹)^p.natDegree := (eq_div_iff hpow).2 h
    _=_ := by rw [div_eq_mul_inv,inv_pow,inv_inv];ring

private def pairLinear {n : ℕ} (d : CircleData n) (p : ℂ[X]) : ℂ[X]→ₗ[ℂ]ℂ where
  toFun := pair d p
  map_add' := pair_add_right d p
  map_smul' c q := by rw [Polynomial.smul_eq_C_mul,pair_C_mul_right];rfl

theorem pair_sum_right {n k : ℕ} (d : CircleData n) (p : ℂ[X]) (q : Fin k→ℂ[X]) :
    pair d p (∑ i,q i)=∑ i,pair d p (q i) :=
  map_sum (pairLinear d p) q Finset.univ

private theorem degree_lt_span_orthogonal {n k : ℕ} (d : CircleData n) (p : ℂ[X])
    (P : Fin k→ℂ[X]) (hm : ∀ i,(P i).Monic) (hd : ∀ i,(P i).natDegree=i.val)
    (ho : ∀ i,pair d (P i) p=0) {q : ℂ[X]} (hq : q.natDegree<k) :
    pair d q p=0 := by
  classical
  let S : Polynomial.Sequence ℂ := ⟨fun i=>if h:i<k then P ⟨i,h⟩ else X^i,by
    intro i
    split_ifs with h
    · rw [Polynomial.degree_eq_natDegree (hm _).ne_zero,hd]
    · simp⟩
  have hs : ∀ i<k,IsUnit (S i).leadingCoeff := by
    intro i hi
    change IsUnit (if h:i<k then P ⟨i,h⟩ else X^i).leadingCoeff
    rw [dif_pos hi,(hm _).leadingCoeff]
    exact isUnit_one
  let L := pairLinear d p
  have hker : Submodule.span ℂ (S '' Set.Iio k)≤L.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,hi,rfl⟩
    have hik : i<k := hi
    change pair d p (if h:i<k then P ⟨i,h⟩ else X^i)=0
    rw [dif_pos hik,← pair_conj,ho,star_zero]
  have hmem : q∈Submodule.span ℂ (S '' Set.Iio k) := by
    rw [S.span_degreeLT hs,Polynomial.mem_degreeLT]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hq)
  have hq' : q∈L.ker := hker hmem
  change pair d p q=0 at hq'
  rw [← pair_conj,hq',star_zero]

def IsMonicOrthogonal {n : ℕ} (d : CircleData n) (k : ℕ) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree=k ∧ ∀ q : ℂ[X],q.natDegree<k→pair d q p=0

theorem monicOrthogonal_exists {n : ℕ} (d : CircleData n) (k : ℕ) (hk : k≤n) :
    ∃ p,IsMonicOrthogonal d k p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let P : Fin k→ℂ[X] := fun j=>Classical.choose (ih j j.isLt (j.isLt.le.trans hk))
    have hP (j : Fin k) : IsMonicOrthogonal d j.val (P j) :=
      Classical.choose_spec (ih j j.isLt (j.isLt.le.trans hk))
    let c : Fin k→ℂ := fun j=>pair d (P j) (X^k)/pair d (P j) (P j)
    let p : ℂ[X] := X^k-∑ j,C (c j)*P j
    have hnorm (j : Fin k) : pair d (P j) (P j)≠0 := by
      rw [pair_self]
      exact_mod_cast (normPoly_pos d (P j) (hP j).1.ne_zero (by rw [(hP j).2.1];omega)).ne'
    have hdegree : p.natDegree≤k := by
      unfold p
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le (by simp)
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _=>
        (Polynomial.natDegree_C_mul_le _ _).trans (by rw [(hP i).2.1];exact i.isLt.le)
    have hcoeff : p.coeff k=1 := by
      unfold p
      rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,if_pos rfl,Polynomial.finsetSum_coeff]
      have he (i : Fin k) : (C (c i)*P i).coeff k=0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [(hP i).2.1];exact i.isLt))
      simp_rw [he]
      simp
    have hpj (j : Fin k) : pair d (P j) p=0 := by
      unfold p
      rw [pair_sub_right,pair_sum_right,Finset.sum_eq_single j,pair_C_mul_right]
      · unfold c;rw [div_mul_cancel₀ _ (hnorm j),sub_self]
      · intro i _ hij
        rw [pair_C_mul_right]
        have he : pair d (P j) (P i)=0 := by
          rcases lt_or_gt_of_ne hij with h|h
          · rw [← pair_conj, (hP j).2.2 _ (by rw [(hP i).2.1];exact h),star_zero]
          · exact (hP i).2.2 _ (by rw [(hP j).2.1];exact h)
        rw [he,mul_zero]
      · simp
    exact ⟨p,Polynomial.monic_of_natDegree_le_of_coeff_eq_one k hdegree hcoeff,
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdegree (by rw [hcoeff];norm_num),
      fun q hq=>degree_lt_span_orthogonal d p P (fun j=>(hP j).1) (fun j=>(hP j).2.1) hpj hq⟩


theorem monicOrthogonal_unique {n k : ℕ} (d : CircleData n) (hk : k≤n) {p q : ℂ[X]}
    (hp : IsMonicOrthogonal d k p) (hq : IsMonicOrthogonal d k q) : p=q := by
  by_contra hne
  have hrne : p-q≠0 := sub_ne_zero.mpr hne
  have hd : p.degree=q.degree := by
    rw [Polynomial.degree_eq_natDegree hp.1.ne_zero,Polynomial.degree_eq_natDegree hq.1.ne_zero,
      hp.2.1,hq.2.1]
  have hrdeg : (p-q).natDegree<k := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hrne).2
    rw [← hp.2.1,← Polynomial.degree_eq_natDegree hp.1.ne_zero]
    exact Polynomial.degree_sub_lt_left hd hp.1.ne_zero (hp.1.leadingCoeff.trans hq.1.leadingCoeff.symm)
  have he : pair d (p-q) (p-q)=0 := by rw [pair_sub_right,hp.2.2 _ hrdeg,hq.2.2 _ hrdeg,sub_self]
  rw [pair_self] at he
  have hrnorm : normPoly d (p-q)=0 := by exact_mod_cast he
  exact (normPoly_pos d (p-q) hrne (hrdeg.trans_le hk)).ne' hrnorm

def circleOP {n : ℕ} (d : CircleData n) (k : Fin (n+1)) : ℂ[X] :=
  Classical.choose (monicOrthogonal_exists d k.val (Nat.le_of_lt_succ k.isLt))

theorem circleOP_spec {n : ℕ} (d : CircleData n) (k : Fin (n+1)) :
    IsMonicOrthogonal d k.val (circleOP d k) :=
  Classical.choose_spec (monicOrthogonal_exists d k.val (Nat.le_of_lt_succ k.isLt))

theorem circleOP_zero {n : ℕ} (d : CircleData n) : circleOP d 0=1 :=
  monicOrthogonal_unique d (Nat.zero_le _) (circleOP_spec d 0) (by
    refine ⟨monic_one,natDegree_one,?_⟩
    intro q hq;omega)

def supportPolynomial {n : ℕ} (d : CircleData n) : ℂ[X] :=
  ∏ i,(X-C (d.z i))

theorem supportPolynomial_eval {n : ℕ} (d : CircleData n) (i : Fin n) :
    (supportPolynomial d).eval (d.z i)=0 := by
  unfold supportPolynomial
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem circleOP_last {n : ℕ} (d : CircleData n) : circleOP d (Fin.last n)=supportPolynomial d := by
  apply monicOrthogonal_unique d le_rfl (circleOP_spec d (Fin.last n))
  refine ⟨?_,?_,?_⟩
  · unfold supportPolynomial
    exact Polynomial.monic_prod_of_monic _ _ fun _ _=>Polynomial.monic_X_sub_C _
  · unfold supportPolynomial
    rw [Polynomial.natDegree_prod _ _ (fun i _=> (Polynomial.monic_X_sub_C _).ne_zero)]
    simp
  · intro q hq
    unfold pair
    simp_rw [supportPolynomial_eval,mul_zero,Finset.sum_const_zero]

theorem circleOP_last_norm {n : ℕ} (d : CircleData n) :
    normPoly d (circleOP d (Fin.last n))=0 := by
  rw [circleOP_last]
  unfold normPoly
  simp_rw [supportPolynomial_eval,Complex.normSq_zero,mul_zero,Finset.sum_const_zero]


theorem circle_star_mul {n : ℕ} (d : CircleData n) (i : Fin n) :
    star (d.z i)*d.z i=1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,d.unit,Complex.ofReal_one]

theorem pair_mul_X {n : ℕ} (d : CircleData n) (p q : ℂ[X]) :
    pair d (X*p) (X*q)=pair d p q := by
  unfold pair
  simp only [Polynomial.eval_mul,Polynomial.eval_X,star_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (d.w i:ℂ)*(star (p.eval (d.z i))*star (d.z i))*(d.z i*q.eval (d.z i))=
    (d.w i:ℂ)*star (p.eval (d.z i))*q.eval (d.z i)*(star (d.z i)*d.z i) by ring,
    circle_star_mul d i,mul_one]

theorem pair_Xpow_shift {n : ℕ} (d : CircleData n) (j : ℕ) (p : ℂ[X]) :
    pair d (X^(j+1)) (X*p)=pair d (X^j) p := by
  rw [pow_succ',pair_mul_X]

theorem pair_reverse_Xpow {n : ℕ} (d : CircleData n) (p : ℂ[X]) (j : ℕ)
    (hj : j≤p.natDegree) :
    pair d (X^j) (starReverse p)=star (pair d (X^(p.natDegree-j)) p) := by
  unfold pair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.eval_pow,Polynomial.eval_X,starReverse_eval p (d.z i) (d.unit i),
    star_mul,star_star]
  have hw : star (d.w i:ℂ)=(d.w i:ℂ) := by simp
  rw [hw]
  have hpow : star (d.z i^j)*d.z i^j=1 := by
    rw [star_pow,← mul_pow,circle_star_mul d i,one_pow]
  calc
    _=(star (d.z i^j)*d.z i^j)*
      ((d.w i:ℂ)*d.z i^(p.natDegree-j)*star (p.eval (d.z i))) := by
        rw [show d.z i^p.natDegree=d.z i^j*d.z i^(p.natDegree-j) by
          rw [← pow_add];congr 1;omega]
        ring
    _=_ := by rw [hpow,one_mul];ring

theorem pair_reverse_orthogonal {n : ℕ} (d : CircleData n) (k : Fin (n+1)) (j : ℕ)
    (hj : 0<j) (hjk : j≤k.val) :
    pair d (X^j) (starReverse (circleOP d k))=0 := by
  have h := (circleOP_spec d k).2.1
  rw [pair_reverse_Xpow d _ j (by simpa [h] using hjk),h,
    (circleOP_spec d k).2.2 _ (by rw [Polynomial.natDegree_X_pow];omega),star_zero]

theorem pair_sum_left {n k : ℕ} (d : CircleData n) (q : Fin k→ℂ[X]) (p : ℂ[X]) :
    pair d (∑ i,q i) p=∑ i,pair d (q i) p := by
  simp_rw [← pair_conj d (p:=p),pair_sum_right,star_sum]

private theorem zero_constant_orthogonal {n k : ℕ} (d : CircleData n) (r : ℂ[X])
    (hdeg : r.natDegree≤k) (h0 : r.coeff 0=0)
    (h : ∀ j : ℕ,0<j→j≤k→pair d (X^j) r=0) (hk : k<n) : r=0 := by
  have hr : r=∑ j : Fin (k+1),C (r.coeff j.val)*X^j.val := by
    exact (Polynomial.as_sum_range_C_mul_X_pow' r (by omega : r.natDegree<k+1)).trans
      (Fin.sum_univ_eq_sum_range (fun j : ℕ=>C (r.coeff j)*X^j) (k+1)).symm
  have hn : pair d r r=0 := by
    rw [congrArg (fun q=>pair d q r) hr,pair_sum_left]
    apply Finset.sum_eq_zero
    intro j _
    rw [pair_C_mul_left]
    by_cases hj : j.val=0
    · simp [hj,h0]
    · rw [h j.val (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.isLt),mul_zero]
  rw [pair_self] at hn
  have hn' : normPoly d r=0 := by exact_mod_cast hn
  by_contra hrne
  exact (normPoly_pos d r hrne (hdeg.trans_lt hk)).ne' hn'

/-- Finite monic Szegő recurrence in the actual polynomial model. -/
theorem circleOP_szego {n : ℕ} (d : CircleData n) (k : Fin n) :
    circleOP d k.succ=X*circleOP d k.castSucc+
      C ((circleOP d k.succ).coeff 0)*starReverse (circleOP d k.castSucc) := by
  let p := circleOP d k.castSucc
  let q := circleOP d k.succ
  let Q := q-X*p
  let R := Q-C (q.coeff 0)*starReverse p
  have hp : IsMonicOrthogonal d k.val p := circleOP_spec d k.castSucc
  have hq : IsMonicOrthogonal d (k.val+1) q := circleOP_spec d k.succ
  have hXp : (X*p).natDegree=k.val+1 := by rw [Polynomial.natDegree_X_mul hp.1.ne_zero,hp.2.1]
  have hXpM : (X*p).Monic := Polynomial.monic_X.mul hp.1
  have hQdeg : Q.natDegree≤k.val := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    unfold Q
    rw [Polynomial.coeff_sub]
    by_cases he : m=k.val+1
    · have h₁ : q.coeff m=1 := by rw [he,← hq.2.1];exact hq.1
      have h₂ : (X*p).coeff m=1 := by rw [he,← hXp];exact hXpM
      rw [h₁,h₂,sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq.2.1];omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hXp];omega),sub_zero]
  have hRdeg : R.natDegree≤k.val :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hQdeg
      ((Polynomial.natDegree_C_mul_le _ _).trans ((starReverse_degree p).trans_eq hp.2.1)))
  have hR0 : R.coeff 0=0 := by
    unfold R Q
    rw [Polynomial.coeff_sub,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      starReverse_coeff_zero p hp.1,Polynomial.coeff_X_mul_zero,sub_zero,mul_one,sub_self]
  have hRorth (j : ℕ) (hj : 0<j) (hjk : j≤k.val) : pair d (X^j) R=0 := by
    unfold R Q
    rw [pair_sub_right,pair_sub_right,pair_C_mul_right,hq.2.2 _ (by
      rw [Polynomial.natDegree_X_pow];omega)]
    have he : pair d (X^j) (X*p)=0 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [pair_Xpow_shift,hp.2.2 _ (by rw [Polynomial.natDegree_X_pow];omega)]
    rw [he,pair_reverse_orthogonal d k.castSucc j hj hjk,mul_zero,sub_zero,sub_zero]
  have he := zero_constant_orthogonal d R hRdeg hR0 hRorth k.isLt
  change q-X*p-C (q.coeff 0)*starReverse p=0 at he
  exact sub_eq_zero.mp (by
    calc q-(X*p+C (q.coeff 0)*starReverse p)=q-X*p-C (q.coeff 0)*starReverse p := by abel
         _=0 := he)


theorem norm_reverse {n : ℕ} (d : CircleData n) (p : ℂ[X]) :
    normPoly d (starReverse p)=normPoly d p := by
  unfold normPoly
  apply Finset.sum_congr rfl
  intro i _
  rw [starReverse_eval p (d.z i) (d.unit i),map_mul,map_pow,d.unit,one_pow,one_mul]
  simp

theorem circleOP_norm_pos {n : ℕ} (d : CircleData n) (k : Fin n) :
    0<normPoly d (circleOP d k.castSucc) :=
  normPoly_pos d _ (circleOP_spec d k.castSucc).1.ne_zero
    (by rw [(circleOP_spec d k.castSucc).2.1];exact k.isLt)

/-- The actual finite Verblunsky coefficients. -/
def verblunsky {n : ℕ} (d : CircleData n) (k : Fin n) : ℂ :=
  -star ((circleOP d k.succ).coeff 0)

theorem circleOP_szego' {n : ℕ} (d : CircleData n) (k : Fin n) :
    circleOP d k.succ=X*circleOP d k.castSucc-
      C (star (verblunsky d k))*starReverse (circleOP d k.castSucc) := by
  rw [circleOP_szego]
  unfold verblunsky
  simp [sub_eq_add_neg]

theorem circleOP_norm_recurrence {n : ℕ} (d : CircleData n) (k : Fin n) :
    normPoly d (circleOP d k.succ)=
      (1-Complex.normSq (verblunsky d k))*normPoly d (circleOP d k.castSucc) := by
  let p := circleOP d k.castSucc
  let q := circleOP d k.succ
  let b := q.coeff 0
  let r := starReverse p
  have hq : IsMonicOrthogonal d (k.val+1) q := circleOP_spec d k.succ
  have hp : IsMonicOrthogonal d k.val p := circleOP_spec d k.castSucc
  have hrq : pair d r q=0 :=
    hq.2.2 _ ((starReverse_degree p).trans_lt (by rw [hp.2.1];omega))
  have hqr : pair d q r=0 := by rw [← pair_conj,hrq,star_zero]
  have he : X*p=q-C b*r := by
    have h := circleOP_szego d k
    change q=X*p+C b*r at h
    rw [h]; abel
  have h := pair_mul_X d p p
  rw [he,pair_sub_left,pair_sub_right,pair_sub_right,
    pair_C_mul_left,pair_C_mul_left,pair_C_mul_right,pair_C_mul_right,hqr,hrq,mul_zero,mul_zero,
    sub_zero,zero_sub,pair_self,pair_self,pair_self] at h
  have hnr : normPoly d r=normPoly d p := norm_reverse d p
  rw [hnr] at h
  change (normPoly d q:ℂ)- -(star b*(b*(normPoly d p:ℂ)))=(normPoly d p:ℂ) at h
  have hb : star b*b=(Complex.normSq b:ℂ) := by rw [mul_comm,Complex.star_def,Complex.mul_conj]
  rw [← mul_assoc,hb,← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_sub] at h
  have hr := Complex.ofReal_injective h
  change normPoly d q=(1-Complex.normSq (-star b))*normPoly d p
  rw [Complex.normSq_neg,Complex.star_def,Complex.normSq_conj]
  linarith

theorem verblunsky_normSq_inner {n : ℕ} (d : CircleData n) (k : Fin n)
    (hk : k.val+1<n) : Complex.normSq (verblunsky d k)<1 := by
  have hp := circleOP_norm_pos d k
  have hq : 0<normPoly d (circleOP d k.succ) :=
    normPoly_pos d _ (circleOP_spec d k.succ).1.ne_zero (by rw [(circleOP_spec d k.succ).2.1];exact hk)
  rw [circleOP_norm_recurrence] at hq
  linarith [pos_of_mul_pos_left hq hp.le]

theorem verblunsky_normSq_last {n : ℕ} (d : CircleData (n+1)) :
    Complex.normSq (verblunsky d (Fin.last n))=1 := by
  have hp := circleOP_norm_pos d (Fin.last n)
  have he := circleOP_norm_recurrence d (Fin.last n)
  have hs : (Fin.last n).succ=Fin.last (n+1) := by ext;rfl
  rw [hs,circleOP_last_norm] at he
  have hh := (mul_eq_zero.mp he.symm).resolve_right hp.ne'
  linarith


open Matrix
open scoped Matrix

/-- Coefficients of the monic orthogonal polynomials in increasing degree. -/
private def opCoeffMatrix {n : ℕ} (d : CircleData n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>(circleOP d j.castSucc).coeff i.val

private theorem opCoeffMatrix_upper_triangular {n : ℕ} (d : CircleData n) :
    (opCoeffMatrix d).IsUpperTriangular := by
  intro i j hij
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(circleOP_spec d j.castSucc).2.1];exact hij)

private theorem det_opCoeffMatrix {n : ℕ} (d : CircleData n) : (opCoeffMatrix d).det=1 := by
  rw [Matrix.det_of_isUpperTriangular (opCoeffMatrix_upper_triangular d)]
  apply Finset.prod_eq_one
  intro i _
  change (circleOP d i.castSucc).coeff (i.castSucc).val=1
  rw [← (circleOP_spec d i.castSucc).2.1]
  exact (circleOP_spec d i.castSucc).1

/-- Weighted evaluation matrix of the actual monic polynomials. -/
private def opEvalMatrix {n : ℕ} (d : CircleData n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>(Real.sqrt (d.w i):ℂ)*(circleOP d j.castSucc).eval (d.z i)

private theorem opEvalMatrix_factor {n : ℕ} (d : CircleData n) :
    opEvalMatrix d=Matrix.diagonal (fun i=>(Real.sqrt (d.w i):ℂ))*
      (Matrix.vandermonde d.z*opCoeffMatrix d) := by
  ext i j
  rw [Matrix.diagonal_mul]
  change _=_
  unfold opEvalMatrix
  congr 1
  rw [Matrix.mul_apply]
  change (circleOP d j.castSucc).eval (d.z i)=∑ k : Fin n,d.z i^k.val*(circleOP d j.castSucc).coeff k.val
  have h := Polynomial.eval_eq_sum_range' (p:=circleOP d j.castSucc)
    (n:=n) (by rw [(circleOP_spec d j.castSucc).2.1];exact j.isLt) (d.z i)
  rw [h,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem opEvalMatrix_gram {n : ℕ} (d : CircleData n) :
    (opEvalMatrix d)ᴴ*opEvalMatrix d=Matrix.diagonal (fun j=>(normPoly d (circleOP d j.castSucc):ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  have he (k : Fin n) : (opEvalMatrix d)ᴴ i k*opEvalMatrix d k j=
      (d.w k:ℂ)*star ((circleOP d i.castSucc).eval (d.z k))*(circleOP d j.castSucc).eval (d.z k) := by
    simp only [Matrix.conjTranspose_apply,opEvalMatrix,star_mul,Complex.star_def,Complex.conj_ofReal]
    have hw : (Real.sqrt (d.w k):ℂ)*(Real.sqrt (d.w k):ℂ)=(d.w k:ℂ) := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast Real.mul_self_sqrt (d.weight_pos k).le
    rw [← hw]
    ring
  simp_rw [he]
  change pair d (circleOP d i.castSucc) (circleOP d j.castSucc)=_
  by_cases hij : i=j
  · subst j;rw [Matrix.diagonal_apply_eq,pair_self]
  · rw [Matrix.diagonal_apply_ne _ hij]
    rcases lt_or_gt_of_ne hij with h|h
    · exact (circleOP_spec d j.castSucc).2.2 _ (by rw [(circleOP_spec d i.castSucc).2.1];exact h)
    · rw [← pair_conj,(circleOP_spec d i.castSucc).2.2 _ (by rw [(circleOP_spec d j.castSucc).2.1];exact h),star_zero]

/-- Killip–Nenciu Lemma 4.1's Gram determinant identity, first in monic
orthogonal norms. -/
theorem op_gram_determinant {n : ℕ} (d : CircleData n) :
    (∏ i : Fin n,normPoly d (circleOP d i.castSucc))=
      Complex.normSq (Matrix.vandermonde d.z).det*(∏ i,d.w i) := by
  have h := congrArg Matrix.det (opEvalMatrix_gram d)
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_diagonal] at h
  rw [mul_comm,Complex.star_def,Complex.mul_conj] at h
  rw [← Complex.ofReal_prod] at h
  have he := Complex.ofReal_injective h
  rw [← he,opEvalMatrix_factor,Matrix.det_mul,Matrix.det_mul,det_opCoeffMatrix,mul_one,
    Matrix.det_diagonal,map_mul,map_prod]
  simp_rw [Complex.normSq_ofReal,Real.mul_self_sqrt (d.weight_pos _).le]
  ring


def rho {n : ℕ} (d : CircleData n) (k : Fin n) : ℝ :=
  Real.sqrt (1-Complex.normSq (verblunsky d k))

theorem rho_pos {n : ℕ} (d : CircleData n) (k : Fin n)
    (hk : k.val+1<n) : 0<rho d k :=
  Real.sqrt_pos.2 (sub_pos.mpr (verblunsky_normSq_inner d k hk))

theorem rho_sq {n : ℕ} (d : CircleData n) (k : Fin n)
    (hk : k.val+1<n) : rho d k^2=1-Complex.normSq (verblunsky d k) :=
  Real.sq_sqrt (sub_nonneg.mpr (verblunsky_normSq_inner d k hk).le)

def opScale {n : ℕ} (d : CircleData n) (k : Fin n) : ℝ :=
  Real.sqrt (normPoly d (circleOP d k.castSucc))

theorem opScale_pos {n : ℕ} (d : CircleData n) (k : Fin n) :
    0<opScale d k := Real.sqrt_pos.2 (circleOP_norm_pos d k)

def opNext {n : ℕ} (k : Fin n) (hk : k.val+1<n) : Fin n := ⟨k.val+1,hk⟩

theorem opScale_next {n : ℕ} (d : CircleData n) (k : Fin n) (hk : k.val+1<n) :
    opScale d (opNext k hk)=rho d k*opScale d k := by
  unfold opScale rho opNext
  change Real.sqrt (normPoly d (circleOP d k.succ))=_
  rw [circleOP_norm_recurrence,Real.sqrt_mul (sub_nonneg.mpr (verblunsky_normSq_inner d k hk).le)]

/-- Normalized orthogonal polynomials evaluated at the actual spectral
support. -/
def phi {n : ℕ} (d : CircleData n) (k i : Fin n) : ℂ :=
  (circleOP d k.castSucc).eval (d.z i)/(opScale d k:ℂ)

def phiStar {n : ℕ} (d : CircleData n) (k i : Fin n) : ℂ :=
  (starReverse (circleOP d k.castSucc)).eval (d.z i)/(opScale d k:ℂ)

theorem szego_at_node {n : ℕ} (d : CircleData n) (k : Fin n) (i : Fin n) :
    (circleOP d k.succ).eval (d.z i)=
      d.z i*(circleOP d k.castSucc).eval (d.z i)-
      star (verblunsky d k)*(starReverse (circleOP d k.castSucc)).eval (d.z i) := by
  rw [circleOP_szego']
  simp

theorem szego_reverse_at_node {n : ℕ} (d : CircleData n) (k : Fin n) (i : Fin n) :
    (starReverse (circleOP d k.succ)).eval (d.z i)=
      (starReverse (circleOP d k.castSucc)).eval (d.z i)-
      verblunsky d k*d.z i*(circleOP d k.castSucc).eval (d.z i) := by
  rw [starReverse_eval _ _ (d.unit i),starReverse_eval _ _ (d.unit i),szego_at_node,
    (circleOP_spec d k.succ).2.1,(circleOP_spec d k.castSucc).2.1,star_sub,star_mul,star_mul,star_star,
    starReverse_eval _ _ (d.unit i),star_mul,star_pow,star_star]
  rw [(circleOP_spec d k.castSucc).2.1]
  simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
  have h1 := circle_star_mul d i
  have hp : (d.z i)^k.val*(star (d.z i))^k.val=1 := by
    rw [← mul_pow,mul_comm,h1,one_pow]
  calc
    _ = d.z i^k.val*star ((circleOP d k.castSucc).eval (d.z i))*(star (d.z i)*d.z i)-
      verblunsky d k*d.z i*(circleOP d k.castSucc).eval (d.z i)*
        (d.z i^k.val*(star (d.z i))^k.val) := by ring
    _=_ := by rw [h1,hp,mul_one,mul_one]

theorem phi_szego_first {n : ℕ} (d : CircleData n) (k : Fin n) (hk : k.val+1<n) (i : Fin n) :
    d.z i*phi d k i=star (verblunsky d k)*phiStar d k i+
      (rho d k:ℂ)*phi d (opNext k hk) i := by
  have hρ : (rho d k:ℂ)≠0 := by exact_mod_cast (rho_pos d k hk).ne'
  have hc : (opScale d k:ℂ)≠0 := by exact_mod_cast (opScale_pos d k).ne'
  unfold phi phiStar
  rw [opScale_next d k hk,Complex.ofReal_mul]
  change _=star (verblunsky d k)*((starReverse (circleOP d k.castSucc)).eval (d.z i)/(opScale d k:ℂ))+
    (rho d k:ℂ)*((circleOP d k.succ).eval (d.z i)/((rho d k:ℂ)*(opScale d k:ℂ)))
  rw [szego_at_node]
  field_simp [hρ,hc]
  <;> ring

theorem phi_szego_second {n : ℕ} (d : CircleData n) (k : Fin n) (hk : k.val+1<n) (i : Fin n) :
    phiStar d (opNext k hk) i=(rho d k:ℂ)*phiStar d k i-
      verblunsky d k*phi d (opNext k hk) i := by
  let a := verblunsky d k
  have hρ : (rho d k:ℂ)≠0 := by exact_mod_cast (rho_pos d k hk).ne'
  have hc : (opScale d k:ℂ)≠0 := by exact_mod_cast (opScale_pos d k).ne'
  have hα : a*star a=(Complex.normSq a:ℂ) := by rw [Complex.star_def,Complex.mul_conj]
  have hsq : (rho d k:ℂ)^2=1-(Complex.normSq a:ℂ) := by exact_mod_cast rho_sq d k hk
  unfold phiStar phi
  rw [opScale_next d k hk,Complex.ofReal_mul]
  change (starReverse (circleOP d k.succ)).eval (d.z i)/((rho d k:ℂ)*(opScale d k:ℂ))=
    (rho d k:ℂ)*((starReverse (circleOP d k.castSucc)).eval (d.z i)/(opScale d k:ℂ))-
    a*((circleOP d k.succ).eval (d.z i)/((rho d k:ℂ)*(opScale d k:ℂ)))
  rw [szego_reverse_at_node,szego_at_node]
  change (_-a*d.z i*_) / _ = _ - a* ((d.z i*_-star a*_)/_)
  field_simp [hρ,hc]
  calc
    _ = (1-a*star a)*(starReverse (circleOP d k.castSucc)).eval (d.z i)-
        a*(d.z i*(circleOP d k.castSucc).eval (d.z i)-star a*(starReverse (circleOP d k.castSucc)).eval (d.z i)) := by ring
    _=_ := by rw [hα,← hsq];ring

theorem phi_terminal {n : ℕ} (d : CircleData (n+1)) (i : Fin (n+1)) :
    d.z i*phi d (Fin.last n) i=star (verblunsky d (Fin.last n))*phiStar d (Fin.last n) i := by
  have h := szego_at_node d (Fin.last n) i
  rw [show (Fin.last n).succ=Fin.last (n+1) by ext;rfl,circleOP_last,supportPolynomial_eval] at h
  unfold phi phiStar
  field_simp [(by exact_mod_cast (opScale_pos d (Fin.last n)).ne' : (opScale d (Fin.last n):ℂ)≠0)]
  exact sub_eq_zero.mp h.symm



section Measure
open MeasureTheory
open scoped ENNReal
/-- The actual finite atomic probability measure on the complex plane,
supported on the unit circle. -/
def atomicMeasure {n : ℕ} (d : CircleData n) : Measure ℂ :=
  ∑ i,ENNReal.ofReal (d.w i) • Measure.dirac (d.z i)

theorem atomicMeasure_probability {n : ℕ} (d : CircleData n) :
    IsProbabilityMeasure (atomicMeasure d) := by
  constructor
  unfold atomicMeasure
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>(d.weight_pos i).le),d.normed,ENNReal.ofReal_one]

theorem atomicMeasure_supported {n : ℕ} (d : CircleData n) :
    ∀ᵐ z ∂atomicMeasure d,Complex.normSq z=1 := by
  rw [ae_iff]
  unfold atomicMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply]
  simp [d.unit]

theorem pair_atomicMeasure {n : ℕ} (d : CircleData n) (p q : ℂ[X]) :
    pair d p q=∫ z,star (p.eval z)*q.eval z ∂atomicMeasure d := by
  unfold atomicMeasure
  rw [integral_finsetSum_measure (fun i _=>
    (integrable_dirac (a:=d.z i) (f:=fun z=>star (p.eval z)*q.eval z) (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (d.weight_pos _).le,
    Complex.real_smul]
  unfold pair
  exact Finset.sum_congr rfl fun i _=>by ring

end Measure

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
