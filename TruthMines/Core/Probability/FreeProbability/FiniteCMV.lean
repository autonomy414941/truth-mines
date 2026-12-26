/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FiniteOPUC

/-! # Finite CMV matrices

The actual alternating Laurent orthonormal basis of a positive
unit-circle spectral measure represents multiplication by z as the
native five-diagonal CMV product of adjacent unitary blocks.

Cantero, Moral and Velázquez, *Five-diagonal matrices and zeros of
orthogonal polynomials on the unit circle*, LAA 362 (2003), 29–56.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial Finset Complex Real Matrix
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

def functionPair {n : ℕ} (d : CircleData n) (f g : Fin n→ℂ) : ℂ :=
  ∑ i,(d.w i:ℂ)*star (f i)*g i

theorem functionPair_conj {n : ℕ} (d : CircleData n) (f g : Fin n→ℂ) :
    star (functionPair d f g)=functionPair d g f := by
  unfold functionPair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [star_mul]
  ring

def shiftedEval {n : ℕ} (d : CircleData n) (k : ℕ) (p : ℂ[X]) (i : Fin n) : ℂ :=
  (d.z i)^(-(k:ℤ))*p.eval (d.z i)

theorem circle_nonzero {n : ℕ} (d : CircleData n) (i : Fin n) : d.z i≠0 := by
  intro h
  have h' := d.unit i
  rw [h,Complex.normSq_zero] at h'
  norm_num at h'

theorem shiftedEval_move {n : ℕ} (d : CircleData n) (l k : ℕ) (h : l≤k)
    (p : ℂ[X]) (i : Fin n) :
    shiftedEval d l p i=shiftedEval d k (X^(k-l)*p) i := by
  unfold shiftedEval
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    show -(l:ℤ)=-(k:ℤ)+((k-l:ℕ):ℤ) by omega,
    zpow_add₀ (circle_nonzero d i),zpow_natCast]
  ring

theorem functionPair_shifted {n : ℕ} (d : CircleData n) (k : ℕ) (p q : ℂ[X]) :
    functionPair d (shiftedEval d k p) (shiftedEval d k q)=pair d p q := by
  unfold functionPair pair shiftedEval
  apply Finset.sum_congr rfl
  intro i _
  have hunit : star (d.z i^(-(k:ℤ)))*d.z i^(-(k:ℤ))=1 := by
    rw [_root_.zpow_neg,zpow_natCast,star_inv₀,← mul_inv,star_pow,← mul_pow,circle_star_mul d i,one_pow,inv_one]
  rw [star_mul]
  calc
    _=(d.w i:ℂ)*star (p.eval (d.z i))*q.eval (d.z i)*
      (star (d.z i^(-(k:ℤ)))*d.z i^(-(k:ℤ))) := by ring
    _=_ := by rw [hunit,mul_one]

theorem functionPair_div {n : ℕ} (d : CircleData n) (f g : Fin n→ℂ) (a b : ℂ) :
    functionPair d (fun i=>f i/a) (fun i=>g i/b)=
      ((star a)⁻¹*b⁻¹)*functionPair d f g := by
  unfold functionPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (d.w i:ℂ)*star (f i/a)*(g i/b)=_
  rw [div_eq_mul_inv,div_eq_mul_inv,star_mul,star_inv₀]
  ring

theorem pair_positivePowers_left {n k : ℕ} (d : CircleData n) (r p : ℂ[X])
    (hdeg : r.natDegree≤k) (h0 : r.coeff 0=0)
    (h : ∀ j : ℕ,0<j→j≤k→pair d (X^j) p=0) : pair d r p=0 := by
  have hr : r=∑ j : Fin (k+1),C (r.coeff j.val)*X^j.val :=
    (Polynomial.as_sum_range_C_mul_X_pow' r (by omega : r.natDegree<k+1)).trans
      (Fin.sum_univ_eq_sum_range (fun j : ℕ=>C (r.coeff j)*X^j) (k+1)).symm
  rw [congrArg (fun q=>pair d q p) hr,pair_sum_left]
  apply Finset.sum_eq_zero
  intro j _
  rw [pair_C_mul_left]
  by_cases hj : j.val=0
  · simp [hj,h0]
  · rw [h j.val (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.isLt),mul_zero]

def chiPoly {n : ℕ} (d : CircleData n) (j : Fin n) : ℂ[X] :=
  if j.val%2=0 then starReverse (circleOP d j.castSucc) else circleOP d j.castSucc

theorem chiPoly_degree {n : ℕ} (d : CircleData n) (j : Fin n) :
    (chiPoly d j).natDegree≤j.val := by
  unfold chiPoly
  split_ifs
  · exact (starReverse_degree _).trans_eq (circleOP_spec d j.castSucc).2.1
  · exact (circleOP_spec d j.castSucc).2.1.le

/-- Canonical normalized alternating Laurent basis evaluated at the
actual support nodes. -/
def chi {n : ℕ} (d : CircleData n) (j i : Fin n) : ℂ :=
  shiftedEval d (j.val/2) (chiPoly d j) i/(opScale d j:ℂ)

theorem chi_orthogonal {n : ℕ} (d : CircleData n) (i j : Fin n) (hij : i<j) :
    functionPair d (chi d i) (chi d j)=0 := by
  have hijv : i.val<j.val := hij
  have hfloor : i.val/2≤j.val/2 := by omega
  let Q : ℂ[X] := X^(j.val/2-i.val/2)*chiPoly d i
  have hQ : ∀ t,shiftedEval d (i.val/2) (chiPoly d i) t=shiftedEval d (j.val/2) Q t :=
    shiftedEval_move d _ _ hfloor _
  have hdeg : Q.natDegree≤j.val/2-i.val/2+i.val :=
    (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_X_pow];gcongr;exact chiPoly_degree d i)
  have hpair : pair d Q (chiPoly d j)=0 := by
    unfold chiPoly
    split_ifs with hj
    · have hdeg' : Q.natDegree≤j.val := hdeg.trans (by omega)
      have hshift : 0<j.val/2-i.val/2 := by omega
      have hzero : Q.coeff 0=0 := by
        unfold Q
        rw [Polynomial.mul_coeff_zero,Polynomial.coeff_X_pow]
        simp [Nat.ne_of_lt hshift]
      exact pair_positivePowers_left d Q _ hdeg' hzero
        (fun k hk hkj=>pair_reverse_orthogonal d j.castSucc k hk hkj)
    · exact (circleOP_spec d j.castSucc).2.2 _ (by change Q.natDegree<j.val;omega)
  unfold chi
  simp_rw [hQ]
  rw [functionPair_div,functionPair_shifted,hpair,mul_zero]

theorem chi_norm {n : ℕ} (d : CircleData n) (j : Fin n) :
    functionPair d (chi d j) (chi d j)=1 := by
  unfold chi
  rw [functionPair_div,functionPair_shifted,pair_self]
  have hw : star (opScale d j:ℂ)=(opScale d j:ℂ) := by simp
  have hnorm : normPoly d (chiPoly d j)=normPoly d (circleOP d j.castSucc) := by
    unfold chiPoly
    split_ifs
    · exact norm_reverse d _
    · rfl
  have hs : (opScale d j:ℂ)^2=(normPoly d (circleOP d j.castSucc):ℂ) := by
    exact_mod_cast Real.sq_sqrt (circleOP_norm_pos d j).le
  rw [hw,hnorm,← hs,← mul_inv,← pow_two]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (opScale_pos d j).ne'))

/-- Actual weighted unitary change-of-basis matrix from the spectral
nodes to CMV coordinates. -/
def chiMatrix {n : ℕ} (d : CircleData n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>(Real.sqrt (d.w i):ℂ)*chi d j i

theorem chiMatrix_gram {n : ℕ} (d : CircleData n) :
    (chiMatrix d)ᴴ*chiMatrix d=1 := by
  ext i j
  rw [Matrix.mul_apply]
  have he (k : Fin n) : (chiMatrix d)ᴴ i k*chiMatrix d k j=
      (d.w k:ℂ)*star (chi d i k)*chi d j k := by
    simp only [Matrix.conjTranspose_apply,chiMatrix,star_mul,Complex.star_def,Complex.conj_ofReal]
    have hw : (Real.sqrt (d.w k):ℂ)*(Real.sqrt (d.w k):ℂ)=(d.w k:ℂ) := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast Real.mul_self_sqrt (d.weight_pos k).le
    rw [← hw]
    ring
  simp_rw [he]
  change functionPair d (chi d i) (chi d j)=_
  rcases lt_trichotomy i j with h|h|h
  · rw [Matrix.one_apply_ne h.ne,chi_orthogonal d i j h]
  · subst j;rw [Matrix.one_apply_eq,chi_norm]
  · rw [Matrix.one_apply_ne h.ne',← functionPair_conj,chi_orthogonal d j i h,star_zero]


def cmvRho {n : ℕ} (α : Fin n→ℂ) (i : Fin n) : ℝ :=
  Real.sqrt (1-Complex.normSq (α i))

def prevIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The block diagonal CMV factors. Parity zero starts blocks at even
indices; parity one leaves index zero as an unpaired scalar. -/
def cmvBlock {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>
    if i=j then
      if i.val%2=parity then star (α i)
      else if i.val=0 then 1 else -α (prevIndex i)
    else if i.val+1=j.val ∧ i.val%2=parity then (cmvRho α i:ℂ)
    else if j.val+1=i.val ∧ j.val%2=parity then (cmvRho α j:ℂ)
    else 0

theorem cmvBlock_symmetric {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) :
    (cmvBlock α parity)ᵀ=cmvBlock α parity := by
  ext i j
  by_cases hij : i=j
  · subst j;rfl
  · simp only [Matrix.transpose_apply,cmvBlock,if_neg hij,if_neg (Ne.symm hij)]
    split_ifs with h₁ h₂ h₃
    all_goals first | rfl | omega

theorem cmvBlock_start_pair {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i : Fin n)
    (hi : i.val%2=parity) (hn : i.val+1<n) (v : Fin n→ℂ) :
    (cmvBlock α parity*ᵥv) i=star (α i)*v i+
      (cmvRho α i:ℂ)*v (opNext i hn) := by
  let j := opNext i hn
  have hjv : j.val=i.val+1 := rfl
  have hji : j≠i := by intro h;have hv:=congrArg Fin.val h;change i.val+1=i.val at hv;omega
  have he (q : Fin n) : cmvBlock α parity i q=
      (if q=i then star (α i) else 0)+(if q=j then (cmvRho α i:ℂ) else 0) := by
    by_cases hq : q=i
    · subst q; simp [cmvBlock,hi,(Ne.symm hji)]
    · by_cases hqj : q=j
      · subst q; simp [cmvBlock,hji,(Ne.symm hji),hi,hjv]
      · have h₁ : i.val+1≠q.val := fun h=>hqj (Fin.ext (h.symm.trans hjv.symm))
        have h₂ : ¬(q.val+1=i.val ∧ q.val%2=parity) := by omega
        simp [cmvBlock,hq,(Ne.symm hq),hqj,h₁,h₂]
  simp [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,j]

theorem cmvBlock_start_last {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i : Fin n)
    (hi : i.val%2=parity) (hn : n ≤ i.val+1) (v : Fin n→ℂ) :
    (cmvBlock α parity*ᵥv) i=star (α i)*v i := by
  have he (q : Fin n) : cmvBlock α parity i q=if q=i then star (α i) else 0 := by
    by_cases hq : q=i
    · subst q; simp [cmvBlock,hi]
    · have h₁ : i.val+1≠q.val := by omega
      have h₂ : ¬(q.val+1=i.val ∧ q.val%2=parity) := by omega
      simp [cmvBlock,hq,(Ne.symm hq),h₁,h₂]
  simp [Matrix.mulVec,dotProduct,he]

theorem cmvBlock_end_pair {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (hp : parity<2) (i : Fin n)
    (hi : i.val%2≠parity) (h0 : 0 < i.val) (v : Fin n→ℂ) :
    (cmvBlock α parity*ᵥv) i=(cmvRho α (prevIndex i):ℂ)*v (prevIndex i)-
      α (prevIndex i)*v i := by
  let j := prevIndex i
  have hjv : j.val=i.val-1 := rfl
  have hj : j.val+1=i.val := by omega
  have hjp : j.val%2=parity := by omega
  have hji : j≠i := by intro h;have hv:=congrArg Fin.val h;omega
  have he (q : Fin n) : cmvBlock α parity i q=
      (if q=i then -α j else 0)+(if q=j then (cmvRho α j:ℂ) else 0) := by
    by_cases hq : q=i
    · subst q; simp [cmvBlock,hi,Nat.ne_of_gt h0,(Ne.symm hji),j]
    · by_cases hqj : q=j
      · subst q; simp [cmvBlock,hji,(Ne.symm hji),hi,hj,hjp]
      · have h₁ : q.val+1≠i.val := by
          intro h
          exact hqj (Fin.ext (by omega))
        simp [cmvBlock,hq,(Ne.symm hq),hqj,hi,h₁]
  simp [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,j,sub_eq_add_neg,add_comm]

def cmvMatrix {n : ℕ} (α : Fin n→ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cmvBlock α 0*cmvBlock α 1


def xPoly {n : ℕ} (d : CircleData n) (j : Fin n) : ℂ[X] :=
  if j.val%2=0 then circleOP d j.castSucc else starReverse (circleOP d j.castSucc)

def xLaurent {n : ℕ} (d : CircleData n) (j t : Fin n) : ℂ :=
  shiftedEval d ((j.val+1)/2) (xPoly d j) t/(opScale d j:ℂ)

theorem chi_even {n : ℕ} (d : CircleData n) (j t : Fin n) (hj : j.val%2=0) :
    chi d j t=(d.z t)^(-((j.val/2:ℕ):ℤ))*phiStar d j t := by
  unfold chi chiPoly shiftedEval phiStar
  rw [if_pos hj]
  ring

theorem chi_odd {n : ℕ} (d : CircleData n) (j t : Fin n) (hj : j.val%2≠0) :
    chi d j t=(d.z t)^(-((j.val/2:ℕ):ℤ))*phi d j t := by
  unfold chi chiPoly shiftedEval phi
  rw [if_neg hj]
  ring

theorem x_even {n : ℕ} (d : CircleData n) (j t : Fin n) (hj : j.val%2=0) :
    xLaurent d j t=(d.z t)^(-((j.val/2:ℕ):ℤ))*phi d j t := by
  unfold xLaurent xPoly shiftedEval phi
  rw [if_pos hj,show (j.val+1)/2=j.val/2 by omega]
  ring

theorem x_odd {n : ℕ} (d : CircleData n) (j t : Fin n) (hj : j.val%2≠0) :
    xLaurent d j t=(d.z t)^(-((j.val/2+1:ℕ):ℤ))*phiStar d j t := by
  unfold xLaurent xPoly shiftedEval phiStar
  rw [if_neg hj,show (j.val+1)/2=j.val/2+1 by omega]
  ring

private theorem mul_shift_succ (z f : ℂ) (hz : z≠0) (k : ℕ) :
    z*(z^(-((k+1:ℕ):ℤ))*f)=z^(-(k:ℤ))*f := by
  calc
    _=(z^(1:ℤ)*z^(-((k+1:ℕ):ℤ)))*f := by rw [zpow_one];ring
    _=_ := by rw [← zpow_add₀ hz];congr 2;omega

private theorem terminal_relation {n : ℕ} (d : CircleData n) (j t : Fin n)
    (hj : j.val+1=n) :
    d.z t*phi d j t=star (verblunsky d j)*phiStar d j t := by
  have hs : j.succ=Fin.last n := Fin.ext hj
  have h := szego_at_node d j t
  rw [hs,circleOP_last,supportPolynomial_eval] at h
  unfold phi phiStar
  field_simp [(by exact_mod_cast (opScale_pos d j).ne' : (opScale d j:ℂ)≠0)]
  exact sub_eq_zero.mp h.symm

theorem cmvBlock_unpaired {n : ℕ} (α : Fin n→ℂ) (i : Fin n) (hi : i.val=0)
    (v : Fin n→ℂ) : (cmvBlock α 1*ᵥv) i=v i := by
  have he (q : Fin n) : cmvBlock α 1 i q=if q=i then (1:ℂ) else 0 := by
    by_cases hq : q=i
    · rw [hq];simp [cmvBlock,hi]
    · have hh : ¬(q.val+1=i.val ∧ q.val%2=1) := by omega
      simp [cmvBlock,hi,hq,Ne.symm hq,hh]
  simp [Matrix.mulVec,dotProduct,he]

theorem cmv_L_laurent {n : ℕ} (d : CircleData n) (t : Fin n) :
    cmvBlock (verblunsky d) 0*ᵥ(fun j=>chi d j t)=fun j=>d.z t*xLaurent d j t := by
  funext j
  by_cases hj : j.val%2=0
  · by_cases hn : j.val+1<n
    · rw [cmvBlock_start_pair _ _ j hj hn]
      have hnext : (opNext j hn).val%2≠0 := by change (j.val+1)%2≠0;omega
      have hf : (opNext j hn).val/2=j.val/2 := by change (j.val+1)/2=j.val/2;omega
      rw [chi_even d j t hj,chi_odd d (opNext j hn) t hnext,hf,x_even d j t hj]
      change star (verblunsky d j)*((d.z t)^(-((j.val/2:ℕ):ℤ))*phiStar d j t)+
        (rho d j:ℂ)*((d.z t)^(-((j.val/2:ℕ):ℤ))*phi d (opNext j hn) t)=_
      calc
        _=(d.z t)^(-((j.val/2:ℕ):ℤ))*
          (star (verblunsky d j)*phiStar d j t+(rho d j:ℂ)*phi d (opNext j hn) t) := by ring
        _=_ := by rw [← phi_szego_first d j hn t];ring
    · rw [cmvBlock_start_last _ _ j hj (Nat.le_of_not_gt hn),chi_even d j t hj,x_even d j t hj]
      have hlast : j.val+1=n := by omega
      rw [← mul_assoc,mul_comm (star (verblunsky d j)) _,mul_assoc,← terminal_relation d j t hlast]
      ring
  · have h0 : 0 < j.val := by omega
    let p := prevIndex j
    have hpv : p.val+1=j.val := by change j.val-1+1=j.val;omega
    have heven : p.val%2=0 := by omega
    have hn : p.val+1<n := by rw [hpv];exact j.isLt
    have hnext : opNext p hn=j := Fin.ext hpv
    have hf : p.val/2=j.val/2 := by omega
    rw [cmvBlock_end_pair _ 0 (by norm_num) j hj h0]
    change (rho d p:ℂ)*chi d p t-verblunsky d p*chi d j t=d.z t*xLaurent d j t
    rw [chi_even d p t heven,chi_odd d j t hj,hf,x_odd d j t hj]
    calc
      _=(d.z t)^(-((j.val/2:ℕ):ℤ))*((rho d p:ℂ)*phiStar d p t-verblunsky d p*phi d j t) := by ring
      _=(d.z t)^(-((j.val/2:ℕ):ℤ))*phiStar d j t := by rw [← hnext,phi_szego_second d p hn t]
      _=_ := (mul_shift_succ (d.z t) _ (circle_nonzero d t) _).symm

theorem cmv_M_laurent {n : ℕ} (d : CircleData n) (t : Fin n) :
    cmvBlock (verblunsky d) 1*ᵥ(fun j=>xLaurent d j t)=fun j=>chi d j t := by
  funext j
  by_cases hj : j.val%2=1
  · have hodd : j.val%2≠0 := by omega
    by_cases hn : j.val+1<n
    · rw [cmvBlock_start_pair _ _ j hj hn]
      have hnext : (opNext j hn).val%2=0 := by change (j.val+1)%2=0;omega
      have hf : (opNext j hn).val/2=j.val/2+1 := by change (j.val+1)/2=j.val/2+1;omega
      rw [x_odd d j t hodd,x_even d (opNext j hn) t hnext,hf,chi_odd d j t hodd]
      change star (verblunsky d j)*((d.z t)^(-((j.val/2+1:ℕ):ℤ))*phiStar d j t)+
        (rho d j:ℂ)*((d.z t)^(-((j.val/2+1:ℕ):ℤ))*phi d (opNext j hn) t)=_
      calc
        _=(d.z t)^(-((j.val/2+1:ℕ):ℤ))*
          (star (verblunsky d j)*phiStar d j t+(rho d j:ℂ)*phi d (opNext j hn) t) := by ring
        _=(d.z t)*((d.z t)^(-((j.val/2+1:ℕ):ℤ))*phi d j t) := by rw [← phi_szego_first d j hn t];ring
        _=_ := mul_shift_succ _ _ (circle_nonzero d t) _
    · rw [cmvBlock_start_last _ _ j hj (Nat.le_of_not_gt hn),x_odd d j t hodd,chi_odd d j t hodd]
      have hlast : j.val+1=n := by omega
      calc
        _=(d.z t)^(-((j.val/2+1:ℕ):ℤ))*(star (verblunsky d j)*phiStar d j t) := by ring
        _=(d.z t)*((d.z t)^(-((j.val/2+1:ℕ):ℤ))*phi d j t) := by rw [← terminal_relation d j t hlast];ring
        _=_ := mul_shift_succ _ _ (circle_nonzero d t) _
  · have heven : j.val%2=0 := by omega
    by_cases h0 : j.val=0
    · rw [cmvBlock_unpaired _ j h0,chi_even d j t heven,x_even d j t heven]
      have hjzero : j.castSucc=0 := Fin.ext h0
      have hrev : (1:ℂ[X]).reverse=1 := by simpa only [Polynomial.C_1] using Polynomial.reverse_C (1:ℂ)
      simp [phi,phiStar,hjzero,circleOP_zero,starReverse,hrev,h0]
    · let p := prevIndex j
      have hpv : p.val+1=j.val := by change j.val-1+1=j.val;omega
      have hpodd : p.val%2≠0 := by omega
      have hn : p.val+1<n := by rw [hpv];exact j.isLt
      have hnext : opNext p hn=j := Fin.ext hpv
      have hf : p.val/2+1=j.val/2 := by omega
      rw [cmvBlock_end_pair _ 1 (by norm_num) j hj (Nat.pos_of_ne_zero h0)]
      change (rho d p:ℂ)*xLaurent d p t-verblunsky d p*xLaurent d j t=chi d j t
      rw [x_odd d p t hpodd,x_even d j t heven,hf,chi_even d j t heven]
      calc
        _=(d.z t)^(-((j.val/2:ℕ):ℤ))*((rho d p:ℂ)*phiStar d p t-verblunsky d p*phi d j t) := by ring
        _=_ := by rw [← hnext,phi_szego_second d p hn t]

theorem cmvMatrix_transpose {n : ℕ} (α : Fin n→ℂ) :
    (cmvMatrix α)ᵀ=cmvBlock α 1*cmvBlock α 0 := by
  unfold cmvMatrix
  rw [Matrix.transpose_mul,cmvBlock_symmetric,cmvBlock_symmetric]

theorem cmv_laurent_eigenrelation {n : ℕ} (d : CircleData n) (t : Fin n) :
    (cmvMatrix (verblunsky d))ᵀ*ᵥ(fun j=>chi d j t)=fun j=>d.z t*chi d j t := by
  rw [cmvMatrix_transpose,← Matrix.mulVec_mulVec,cmv_L_laurent]
  have h (i : Fin n) :
      (cmvBlock (verblunsky d) 1*ᵥ(fun j=>d.z t*xLaurent d j t)) i=
      d.z t*(cmvBlock (verblunsky d) 1*ᵥ(fun j=>xLaurent d j t)) i := by
    rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by ring
  funext i
  rw [h,cmv_M_laurent]

/-- The actual unitary diagonalization of the native CMV matrix in the
canonical Laurent basis of a positive finite circle spectral measure. -/
theorem cmv_diagonalization {n : ℕ} (d : CircleData n) :
    (chiMatrix d)ᴴ*Matrix.diagonal d.z*chiMatrix d=cmvMatrix (verblunsky d) := by
  have h : Matrix.diagonal d.z*chiMatrix d=chiMatrix d*cmvMatrix (verblunsky d) := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    change d.z i*((Real.sqrt (d.w i):ℂ)*chi d j i)=
      ∑ k,(Real.sqrt (d.w i):ℂ)*chi d k i*cmvMatrix (verblunsky d) k j
    have he := congrFun (cmv_laurent_eigenrelation d i) j
    change (∑ k,cmvMatrix (verblunsky d) k j*chi d k i)=d.z i*chi d j i at he
    calc
      _=(Real.sqrt (d.w i):ℂ)*(d.z i*chi d j i) := by ring
      _=(Real.sqrt (d.w i):ℂ)*(∑ k,cmvMatrix (verblunsky d) k j*chi d k i) := by rw [he]
      _=_ := by rw [Finset.mul_sum];exact Finset.sum_congr rfl fun k _=>by ring
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,chiMatrix_gram,one_mul]


end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
