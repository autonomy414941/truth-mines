/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FiniteCMVSpectral
public import Mathlib.LinearAlgebra.Lagrange

/-! # Finite Verblunsky spectral bijection

The native CMV matrix has the prescribed endpoint moments; all those
moments determine the actual finite circle probability measure. This
completes the finite Szegő–Verblunsky correspondence independently of
any ordering of the atoms.

Reference: Killip–Nenciu, *Matrix models for circular ensembles*,
IMRN 2004, §2, (2.1)–(2.3).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial Finset Complex Real Matrix MeasureTheory
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

theorem chi_zero {n : ℕ} (d : CircleData (n+1)) (i : Fin (n+1)) :
    chi d 0 i=1 := by
  have h0 : (0 : Fin (n+1)).castSucc=0 := rfl
  have h : normPoly d 1=1 := by
    simp [normPoly,d.normed]
  unfold chi shiftedEval chiPoly opScale
  have hrev : (1:ℂ[X]).reverse=1 := by rw [← C_1,reverse_C]
  simp [h0,circleOP_zero,h,starReverse,hrev]

theorem chiMatrix_first_column {n : ℕ} (d : CircleData (n+1)) (i : Fin (n+1)) :
    chiMatrix d i 0=(Real.sqrt (d.w i):ℂ) := by
  simp [chiMatrix,chi_zero]

private theorem cmv_power_diagonalization {n : ℕ} (d : CircleData (n+1)) (k : ℕ) :
    cmvMatrix (verblunsky d)^k=
      (chiMatrix d)ᴴ*Matrix.diagonal (fun i=>d.z i^k)*chiMatrix d := by
  let B := chiMatrix d
  have hb : Bᴴ*B=1 := chiMatrix_gram d
  have hb' : B*Bᴴ=1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hb)
  change cmvMatrix (verblunsky d)^k=Bᴴ*Matrix.diagonal (fun i=>d.z i^k)*B
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [Matrix.diagonal_one,mul_one,hb]
  | succ k ih =>
    rw [pow_succ,ih,← cmv_diagonalization d]
    change (Bᴴ*diagonal (fun i=>d.z i^k)*B)*(Bᴴ*diagonal d.z*B)=_
    calc
      _=(Bᴴ*diagonal (fun i=>d.z i^k))*(B*Bᴴ)*(diagonal d.z*B) := by
        simp [Matrix.mul_assoc]
      _=Bᴴ*(diagonal (fun i=>d.z i^k)*diagonal d.z)*B := by
        rw [hb',mul_one];simp only [Matrix.mul_assoc]
      _=_ := by rw [Matrix.diagonal_mul_diagonal];rfl

/-- All analytic moments of the actual positive circle measure are the
endpoint matrix moments of its native five-diagonal CMV matrix. -/
theorem cmv_endpoint_moment {n : ℕ} (d : CircleData (n+1)) (k : ℕ) :
    (cmvMatrix (verblunsky d)^k) 0 0=∑ i,(d.w i:ℂ)*d.z i^k := by
  rw [cmv_power_diagonalization d k,Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diagonal_mul,Matrix.conjTranspose_apply,chiMatrix_first_column,
    Complex.star_def,Complex.conj_ofReal]
  have hs : ((Real.sqrt (d.w i):ℂ))^2=(d.w i:ℂ) := by
    exact_mod_cast Real.sq_sqrt (d.weight_pos i).le
  calc
    _=((Real.sqrt (d.w i):ℂ))^2*d.z i^k := by ring
    _=_ := by rw [hs]

private theorem polynomial_eval_sum_eq_of_moments {n : ℕ} (d e : CircleData (n+1))
    (h : ∀ k : ℕ,(∑ i,(d.w i:ℂ)*d.z i^k)=∑ i,(e.w i:ℂ)*e.z i^k)
    (p : ℂ[X]) : (∑ i,(d.w i:ℂ)*p.eval (d.z i))=∑ i,(e.w i:ℂ)*p.eval (e.z i) := by
  simp_rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.range (p.natDegree+1))]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _=p.coeff k*(∑ i,(d.w i:ℂ)*d.z i^k) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    _=p.coeff k*(∑ i,(e.w i:ℂ)*e.z i^k) := by rw [h k]
    _=_ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring

open scoped Classical in
private theorem atomicMeasure_apply_weight_sum {n : ℕ} (d : CircleData (n+1))
    (A : Set ℂ) (hA : MeasurableSet A) :
    atomicMeasure d A=ENNReal.ofReal (∑ i,if d.z i∈A then d.w i else 0) := by
  classical
  unfold atomicMeasure
  rw [Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg (fun i _=>by split_ifs;exact (d.weight_pos i).le;exact le_rfl)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply]
  by_cases h : d.z i∈A <;> simp [h]

/-- All analytic moments determine a finite atomic probability measure
on the circle. Lagrange interpolation on the union of the supports
separates the actual masses. -/
theorem atomicMeasure_eq_of_moments_eq {n : ℕ} (d e : CircleData (n+1))
    (hm : ∀ k : ℕ,(∑ i,(d.w i:ℂ)*d.z i^k)=∑ i,(e.w i:ℂ)*e.z i^k) :
    atomicMeasure d=atomicMeasure e := by
  classical
  ext A hA
  let S := Finset.univ.image d.z ∪ Finset.univ.image e.z
  let r : ℂ→ℂ := fun z=>if z∈A then 1 else 0
  let p := Lagrange.interpolate S id r
  have hd (i : Fin (n+1)) : p.eval (d.z i)=r (d.z i) := by
    apply Lagrange.eval_interpolate_at_node (v:=id) (r:=r) (s:=S)
    · exact fun _ _ _ _ h=>h
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have he (i : Fin (n+1)) : p.eval (e.z i)=r (e.z i) := by
    apply Lagrange.eval_interpolate_at_node (v:=id) (r:=r) (s:=S)
    · exact fun _ _ _ _ h=>h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hval := polynomial_eval_sum_eq_of_moments d e hm p
  simp_rw [hd,he,r] at hval
  have hweights : (∑ i,if d.z i∈A then d.w i else 0)=(∑ i,if e.z i∈A then e.w i else 0) := by
    have hcast (a : CircleData (n+1)) :
        (∑ i,(a.w i:ℂ)*(if a.z i∈A then 1 else 0))=
          ((∑ i,if a.z i∈A then a.w i else 0:ℝ):ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [hcast d,hcast e] at hval
    exact_mod_cast hval
  rw [atomicMeasure_apply_weight_sum d A hA,atomicMeasure_apply_weight_sum e A hA,hweights]

/-- The positive atomic measure is uniquely determined by the
Verblunsky coefficients, independently of atom ordering. -/
theorem atomicMeasure_eq_of_verblunsky_eq {n : ℕ} (d e : CircleData (n+1))
    (h : verblunsky d=verblunsky e) : atomicMeasure d=atomicMeasure e := by
  apply atomicMeasure_eq_of_moments_eq
  intro k
  rw [← cmv_endpoint_moment d,← cmv_endpoint_moment e,h]

/-- Conversely equal measures have equal Verblunsky parameters. -/
theorem verblunsky_eq_of_atomicMeasure_eq {n : ℕ} (d e : CircleData (n+1))
    (h : atomicMeasure d=atomicMeasure e) : verblunsky d=verblunsky e := by
  have hp (p q : ℂ[X]) : pair d p q=pair e p q := by rw [pair_atomicMeasure,pair_atomicMeasure,h]
  have he (k : Fin (n+2)) : circleOP d k=circleOP e k := by
    apply monicOrthogonal_unique d (Nat.le_of_lt_succ k.isLt) (circleOP_spec d k)
    obtain ⟨hm,hdeg,horth⟩ := circleOP_spec e k
    exact ⟨hm,hdeg,fun q hq=>by rw [hp];exact horth q hq⟩
  funext k
  simp [verblunsky,he]

theorem verblunsky_eq_iff_atomicMeasure_eq {n : ℕ} (d e : CircleData (n+1)) :
    verblunsky d=verblunsky e ↔ atomicMeasure d=atomicMeasure e :=
  ⟨atomicMeasure_eq_of_verblunsky_eq d e,verblunsky_eq_of_atomicMeasure_eq d e⟩

/-- The finite Verblunsky correspondence is a bijection between genuine
positive circle probability measures (up to ordering their atoms) and
admissible interior/terminal coefficient sequences. -/
theorem finite_verblunsky_bijection {n : ℕ} (α : Fin (n+1)→ℂ) :
    AdmissibleCMV α ↔
      ∃ d : CircleData (n+1),verblunsky d=α ∧
        ∀ e : CircleData (n+1),verblunsky e=α→atomicMeasure e=atomicMeasure d := by
  constructor
  · intro ha
    obtain ⟨d,_,_,_,hd⟩ := finite_verblunsky_inverse α ha
    exact ⟨d,hd,fun e he=>atomicMeasure_eq_of_verblunsky_eq e d (he.trans hd.symm)⟩
  · rintro ⟨d,hd,_⟩
    rw [← hd]
    exact verblunsky_admissible d

private theorem norm_rec_prod (a H : ℕ→ℝ) (m : ℕ) (h0 : H 0=1)
    (hstep : ∀ k<m,H (k+1)=a k*H k) :
    H m=∏ k∈range m,a k := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [hstep m (Nat.lt_succ_self _),ih (fun k hk=>hstep k (hk.trans (Nat.lt_succ_self _))),Finset.prod_range_succ,mul_comm]

private theorem prod_norm_rec (a H : ℕ→ℝ) (m : ℕ) (h0 : H 0=1)
    (hstep : ∀ k<m,H (k+1)=a k*H k) :
    (∏ k∈range m,H k)=∏ k∈range m,a k^(m-1-k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ (f:=H),ih (fun k hk=>hstep k (hk.trans (Nat.lt_succ_self _))),
      norm_rec_prod a H m h0 (fun k hk=>hstep k (hk.trans (Nat.lt_succ_self _))),
      ← Finset.prod_mul_distrib,Finset.prod_range_succ (f:=fun k=>a k^(m+1-1-k))]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    apply Finset.prod_congr rfl
    intro k hk
    have h : k<m := Finset.mem_range.mp hk
    rw [← pow_succ,show m-1-k+1=m-k by omega]

/-- Killip–Nenciu Lemma 4.1 (4.2), expressed as the exact native weighted
Vandermonde determinant, with the terminal zero multiplier occurring
only at exponent zero. -/
theorem verblunsky_gram_determinant {n : ℕ} (d : CircleData (n+1)) :
    (∏ k : Fin (n+1),(1-Complex.normSq (verblunsky d k))^(n-k.val))=
      Complex.normSq (Matrix.vandermonde d.z).det*(∏ i,d.w i) := by
  let H : ℕ→ℝ := fun k=>if h : k<n+2 then normPoly d (circleOP d ⟨k,h⟩) else 0
  let a : ℕ→ℝ := fun k=>if h : k<n+1 then 1-Complex.normSq (verblunsky d ⟨k,h⟩) else 0
  have h0 : H 0=1 := by
    have h : normPoly d 1=1 := by simp [normPoly,d.normed]
    simp [H,circleOP_zero,h]
  have hstep (k : ℕ) (hk : k<n+1) : H (k+1)=a k*H k := by
    have h1 : k+1<n+2 := by omega
    have h2 : k<n+2 := by omega
    have hs : (⟨k,hk⟩ : Fin (n+1)).succ=(⟨k+1,h1⟩ : Fin (n+2)) := Fin.ext rfl
    have hc : (⟨k,hk⟩ : Fin (n+1)).castSucc=(⟨k,h2⟩ : Fin (n+2)) := Fin.ext rfl
    simp only [H,a,dif_pos hk,dif_pos h1,dif_pos h2,← hs,← hc]
    exact circleOP_norm_recurrence d ⟨k,hk⟩
  have hp := prod_norm_rec a H (n+1) h0 hstep
  rw [← Fin.prod_univ_eq_prod_range,← Fin.prod_univ_eq_prod_range] at hp
  have h : (∏ k : Fin (n+1),H k.val)=∏ k : Fin (n+1),normPoly d (circleOP d k.castSucc) := by
    apply Finset.prod_congr rfl
    intro k _
    simp only [H,dif_pos (show k.val<n+2 by omega)]
    rfl
  have ha : (∏ k : Fin (n+1),a k.val^(n+1-1-k.val))=
      ∏ k : Fin (n+1),(1-Complex.normSq (verblunsky d k))^(n-k.val) := by
    apply Finset.prod_congr rfl
    intro k _
    simp only [a,dif_pos k.isLt,Nat.add_sub_cancel]
  rw [h,ha,op_gram_determinant] at hp
  exact hp.symm

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
