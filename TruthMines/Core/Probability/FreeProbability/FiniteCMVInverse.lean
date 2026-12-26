/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FiniteCMV

/-! # Finite complex Verblunsky inverse construction

The genuine CMV product for arbitrary admissible disk coefficients and
terminal circle coefficient is unitary and cyclic at the initial basis
vector. Its spectral measure provides the inverse finite construction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial Finset Complex Real Matrix
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

/-- Standard finite Verblunsky parameter domain. -/
structure AdmissibleCMV {n : ℕ} (α : Fin n→ℂ) : Prop where
  interior : ∀ i,i.val+1<n→Complex.normSq (α i)<1
  terminal : ∀ i,n ≤ i.val+1→Complex.normSq (α i)=1

theorem verblunsky_admissible {n : ℕ} (d : CircleData n) : AdmissibleCMV (verblunsky d) := by
  refine ⟨fun i h=>verblunsky_normSq_inner d i h,?_⟩
  intro i hi
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n =>
    have he : i=Fin.last n := Fin.ext (by change i.val=n;omega)
    rw [he,verblunsky_normSq_last d]

theorem cmvRho_pos {n : ℕ} {α : Fin n→ℂ} (ha : AdmissibleCMV α) (i : Fin n)
    (hi : i.val+1<n) : 0<cmvRho α i := Real.sqrt_pos.2 (sub_pos.mpr (ha.interior i hi))

theorem cmvRho_sq {n : ℕ} {α : Fin n→ℂ} (ha : AdmissibleCMV α) (i : Fin n)
    (hi : i.val+1<n) : cmvRho α i^2=1-Complex.normSq (α i) :=
  Real.sq_sqrt (sub_nonneg.mpr (ha.interior i hi).le)

theorem cmvBlock_adjoint_action {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (v : Fin n→ℂ) :
    (cmvBlock α parity)ᴴ*ᵥv=fun i=>star ((cmvBlock α parity*ᵥ(fun j=>star (v j))) i) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A i j) (cmvBlock_symmetric α parity)
  change cmvBlock α parity j i=cmvBlock α parity i j at hs
  rw [hs,star_mul,star_star,mul_comm]

theorem cmvBlock_adjoint_start_pair {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i : Fin n)
    (hi : i.val%2=parity) (hn : i.val+1<n) (v : Fin n→ℂ) :
    ((cmvBlock α parity)ᴴ*ᵥv) i=α i*v i+(cmvRho α i:ℂ)*v (opNext i hn) := by
  rw [cmvBlock_adjoint_action]
  change star ((cmvBlock α parity*ᵥ(fun j=>star (v j))) i)=_
  rw [cmvBlock_start_pair _ _ i hi hn,star_add,star_mul,star_mul,star_star,star_star,star_star]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

theorem cmvBlock_adjoint_end_pair {n : ℕ} (α : Fin n→ℂ) (parity : ℕ)
    (hp : parity<2) (i : Fin n) (hi : i.val%2≠parity) (h0 : 0 < i.val) (v : Fin n→ℂ) :
    ((cmvBlock α parity)ᴴ*ᵥv) i=(cmvRho α (prevIndex i):ℂ)*v (prevIndex i)-
      star (α (prevIndex i))*v i := by
  rw [cmvBlock_adjoint_action]
  change star ((cmvBlock α parity*ᵥ(fun j=>star (v j))) i)=_
  rw [cmvBlock_end_pair _ _ hp i hi h0,star_sub,star_mul,star_mul,star_star,star_star]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

theorem cmvBlock_adjoint_start_last {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i : Fin n)
    (hi : i.val%2=parity) (hn : n ≤ i.val+1) (v : Fin n→ℂ) :
    ((cmvBlock α parity)ᴴ*ᵥv) i=α i*v i := by
  rw [cmvBlock_adjoint_action]
  change star ((cmvBlock α parity*ᵥ(fun j=>star (v j))) i)=_
  rw [cmvBlock_start_last α parity i hi hn,star_mul,star_star,star_star,mul_comm]

theorem cmvBlock_adjoint_unpaired {n : ℕ} (α : Fin n→ℂ) (i : Fin n) (hi : i.val=0)
    (v : Fin n→ℂ) : ((cmvBlock α 1)ᴴ*ᵥv) i=v i := by
  rw [cmvBlock_adjoint_action]
  change star ((cmvBlock α 1*ᵥ(fun j=>star (v j))) i)=_
  rw [cmvBlock_unpaired α i hi,star_star]

private theorem cmvBlock_mul_adjoint_action {n : ℕ} (α : Fin n→ℂ) (ha : AdmissibleCMV α)
    (parity : ℕ) (hp : parity<2) (v : Fin n→ℂ) :
    cmvBlock α parity*ᵥ((cmvBlock α parity)ᴴ*ᵥv)=v := by
  funext i
  by_cases hi : i.val%2=parity
  · by_cases hn : i.val+1<n
    · let j := opNext i hn
      have hjp : j.val%2≠parity := by change (i.val+1)%2≠parity;omega
      have hj0 : 0 < j.val := by change 0 < i.val+1;omega
      have hjprev : prevIndex j=i := by ext;change i.val+1-1=i.val;omega
      rw [cmvBlock_start_pair _ _ i hi hn,cmvBlock_adjoint_start_pair _ _ i hi hn,
        cmvBlock_adjoint_end_pair _ _ hp j hjp hj0,hjprev]
      have hα : star (α i)*α i=(Complex.normSq (α i):ℂ) := by rw [mul_comm,Complex.star_def,Complex.mul_conj]
      have hr : (cmvRho α i:ℂ)^2=1-(Complex.normSq (α i):ℂ) := by exact_mod_cast cmvRho_sq ha i hn
      calc
        _=(star (α i)*α i+(cmvRho α i:ℂ)^2)*v i := by ring
        _=_ := by rw [hα,hr];ring
    · have hlast : n ≤ i.val+1 := Nat.le_of_not_gt hn
      rw [cmvBlock_start_last _ _ i hi hlast,cmvBlock_adjoint_start_last _ _ i hi hlast,
        ← mul_assoc,mul_comm (star (α i)),Complex.star_def,Complex.mul_conj,ha.terminal i hlast,
        Complex.ofReal_one,one_mul]
  · by_cases h0 : i.val=0
    · have hp' : parity=1 := by omega
      subst parity
      rw [cmvBlock_unpaired _ i h0,cmvBlock_adjoint_unpaired _ i h0]
    · let j := prevIndex i
      have hjv : j.val+1=i.val := by change i.val-1+1=i.val;omega
      have hjp : j.val%2=parity := by omega
      have hn : j.val+1<n := by rw [hjv];exact i.isLt
      have hnext : opNext j hn=i := Fin.ext hjv
      rw [cmvBlock_end_pair _ _ hp i hi (Nat.pos_of_ne_zero h0)]
      change (cmvRho α j:ℂ)*((cmvBlock α parity)ᴴ*ᵥv) j-
        α j*((cmvBlock α parity)ᴴ*ᵥv) i=_
      rw [cmvBlock_adjoint_start_pair _ _ j hjp hn,hnext,
        cmvBlock_adjoint_end_pair _ _ hp i hi (Nat.pos_of_ne_zero h0)]
      change (cmvRho α j:ℂ)*(α j*v j+(cmvRho α j:ℂ)*v i)-
        α j*((cmvRho α j:ℂ)*v j-star (α j)*v i)=_
      have hα : α j*star (α j)=(Complex.normSq (α j):ℂ) := by rw [Complex.star_def,Complex.mul_conj]
      have hr : (cmvRho α j:ℂ)^2=1-(Complex.normSq (α j):ℂ) := by exact_mod_cast cmvRho_sq ha j hn
      calc
        _=((cmvRho α j:ℂ)^2+α j*star (α j))*v i := by ring
        _=_ := by rw [hr,hα];ring

theorem cmvBlock_unitary {n : ℕ} (α : Fin n→ℂ) (ha : AdmissibleCMV α) (parity : ℕ)
    (hp : parity<2) : cmvBlock α parity∈Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change cmvBlock α parity*(cmvBlock α parity)ᴴ=1
  ext i j
  have h := congrFun (cmvBlock_mul_adjoint_action α ha parity hp (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at h
  by_cases hij : i=j
  · subst j;simpa [Matrix.col_apply,Matrix.one_apply] using h
  · simpa [Matrix.col_apply,Matrix.one_apply,Pi.single_apply,hij,Ne.symm hij] using h

def cmvUnitary {n : ℕ} (α : Fin n→ℂ) (ha : AdmissibleCMV α) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  (⟨cmvBlock α 0,cmvBlock_unitary α ha 0 (by norm_num)⟩ :
    Matrix.unitaryGroup (Fin n) ℂ) *
  ⟨cmvBlock α 1,cmvBlock_unitary α ha 1 (by norm_num)⟩

theorem cmvUnitary_val {n : ℕ} (α : Fin n→ℂ) (ha : AdmissibleCMV α) :
    (cmvUnitary α ha).val=cmvMatrix α := rfl

theorem cmvBlock_zero_far {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i j : Fin n)
    (h : i.val+1< j.val ∨ j.val+1< i.val) : cmvBlock α parity i j=0 := by
  have hne : i≠j := by intro he;subst j;omega
  have h₁ : i.val+1≠j.val := by omega
  have h₂ : j.val+1≠i.val := by omega
  simp [cmvBlock,hne,h₁,h₂]

theorem cmvBlock_diag_start {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i : Fin n)
    (hi : i.val%2=parity) : cmvBlock α parity i i=star (α i) := by
  simp [cmvBlock,hi]

theorem cmvBlock_upper_adj {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i j : Fin n)
    (h : i.val+1=j.val) (hi : i.val%2=parity) :
    cmvBlock α parity i j=(cmvRho α i:ℂ) := by
  have hne : i≠j := by intro he;subst j;omega
  simp [cmvBlock,hne,h,hi]

theorem cmvBlock_lower_adj {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i j : Fin n)
    (h : j.val+1=i.val) (hj : j.val%2=parity) :
    cmvBlock α parity i j=(cmvRho α j:ℂ) := by
  have hne : i≠j := by intro he;subst j;omega
  have hf : i.val+1≠j.val := by omega
  simp [cmvBlock,hne,h,hj,hf]

theorem cmvBlock_upper_adj_zero {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i j : Fin n)
    (h : i.val+1=j.val) (hi : i.val%2≠parity) : cmvBlock α parity i j=0 := by
  have hne : i≠j := by intro he;subst j;omega
  have hf : j.val+1≠i.val := by omega
  simp [cmvBlock,hne,hi,hf]

theorem cmvBlock_lower_adj_zero {n : ℕ} (α : Fin n→ℂ) (parity : ℕ) (i j : Fin n)
    (h : j.val+1=i.val) (hj : j.val%2≠parity) : cmvBlock α parity i j=0 := by
  have hne : i≠j := by intro he;subst j;omega
  have hf : i.val+1≠j.val := by omega
  simp [cmvBlock,hne,hj,hf]

/-- Actual CMV matrices have bandwidth two. -/
theorem cmvMatrix_zero_far {n : ℕ} (α : Fin n→ℂ) (i j : Fin n)
    (h : i.val+2< j.val ∨ j.val+2< i.val) : cmvMatrix α i j=0 := by
  unfold cmvMatrix
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val+1< k.val ∨ k.val+1< i.val
  · rw [cmvBlock_zero_far _ _ _ _ hk,zero_mul]
  · have hk' : k.val+1< j.val ∨ j.val+1< k.val := by omega
    rw [cmvBlock_zero_far _ _ _ _ hk',mul_zero]

theorem cmvMatrix_lower_outer {n : ℕ} (α : Fin n→ℂ) (i j : Fin n)
    (h : j.val+2=i.val) (hj : j.val%2=1) :
    cmvMatrix α i j=(cmvRho α j:ℂ)*cmvRho α (opNext j (by omega)) := by
  let k := opNext j (by omega)
  have hkv : k.val=j.val+1 := rfl
  have hki : k.val+1=i.val := by omega
  have hkp : k.val%2=0 := by omega
  unfold cmvMatrix
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [cmvBlock_lower_adj _ _ _ _ hki hkp,cmvBlock_lower_adj _ _ _ _ hkv.symm hj]
    ring
  · intro b _ hbk
    have hbne : b.val≠k.val := fun he=>hbk (Fin.ext he)
    by_cases hb : b.val< k.val
    · rw [cmvBlock_zero_far α 0 i b (Or.inr (by omega)),zero_mul]
    · rw [cmvBlock_zero_far α 1 b j (Or.inr (by omega)),mul_zero]
  · simp

theorem cmvMatrix_upper_outer {n : ℕ} (α : Fin n→ℂ) (i j : Fin n)
    (h : i.val+2=j.val) (hi : i.val%2=0) :
    cmvMatrix α i j=(cmvRho α i:ℂ)*cmvRho α (opNext i (by omega)) := by
  let k := opNext i (by omega)
  have hkv : k.val=i.val+1 := rfl
  have hkj : k.val+1=j.val := by omega
  have hkp : k.val%2=1 := by omega
  unfold cmvMatrix
  rw [Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [cmvBlock_upper_adj _ _ _ _ hkv.symm hi,cmvBlock_upper_adj _ _ _ _ hkj hkp]
  · intro b _ hbk
    have hbne : b.val≠k.val := fun he=>hbk (Fin.ext he)
    by_cases hb : b.val< k.val
    · rw [cmvBlock_zero_far α 1 b j (Or.inl (by omega)),mul_zero]
    · rw [cmvBlock_zero_far α 0 i b (Or.inl (by omega)),zero_mul]
  · simp

theorem cmvBlock_first_column {n : ℕ} (α : Fin n→ℂ) (j : Fin n) (hj : j.val=0)
    (i : Fin n) : cmvBlock α 1 i j=if i=j then (1:ℂ) else 0 := by
  by_cases h : i=j
  · subst i;simp [cmvBlock,hj]
  · have hh : i.val+1≠j.val := by omega
    simp [cmvBlock,h,hj,hh]

theorem cmvMatrix_first_column {n : ℕ} (α : Fin n→ℂ) (j : Fin n) (hj : j.val=0)
    (i : Fin n) : cmvMatrix α i j=cmvBlock α 0 i j := by
  unfold cmvMatrix
  simp [Matrix.mul_apply,cmvBlock_first_column α j hj]

theorem cmvMatrix_recover_zero {n : ℕ} (α : Fin n→ℂ) (j : Fin n) (hj : j.val=0) :
    cmvMatrix α j j=star (α j) := by
  rw [cmvMatrix_first_column α j hj,cmvBlock_diag_start _ _ _ (by omega)]

theorem cmvMatrix_recover_odd {n : ℕ} (α : Fin n→ℂ) (j : Fin n) (hj : j.val%2=1) :
    cmvMatrix α (prevIndex j) j=(cmvRho α (prevIndex j):ℂ)*star (α j) := by
  let i := prevIndex j
  have hiv : i.val=j.val-1 := rfl
  have hij : i.val+1=j.val := by omega
  have hip : i.val%2=0 := by omega
  unfold cmvMatrix
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [cmvBlock_upper_adj _ _ _ _ hij hip,cmvBlock_diag_start _ _ _ hj]
  · intro k _ hkj
    by_cases hki : k=i
    · subst k;rw [cmvBlock_upper_adj_zero _ _ _ _ hij (by omega),mul_zero]
    · have h₁ : k.val≠i.val := fun h=>hki (Fin.ext h)
      have h₂ : k.val≠j.val := fun h=>hkj (Fin.ext h)
      by_cases hk : k.val< i.val
      · rw [cmvBlock_zero_far α 1 k j (Or.inl (by omega)),mul_zero]
      · rw [cmvBlock_zero_far α 0 i k (Or.inl (by omega)),zero_mul]
  · simp

theorem cmvMatrix_recover_even {n : ℕ} (α : Fin n→ℂ) (j : Fin n) (hj : j.val%2=0)
    (h0 : 0 < j.val) :
    cmvMatrix α j (prevIndex j)=star (α j)*(cmvRho α (prevIndex j):ℂ) := by
  let i := prevIndex j
  have hiv : i.val=j.val-1 := rfl
  have hij : i.val+1=j.val := by omega
  have hip : i.val%2=1 := by omega
  unfold cmvMatrix
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [cmvBlock_diag_start _ _ _ hj,cmvBlock_lower_adj _ _ _ _ hij hip]
  · intro k _ hkj
    by_cases hki : k=i
    · subst k;rw [cmvBlock_lower_adj_zero _ _ _ _ hij (by omega),zero_mul]
    · have h₁ : k.val≠i.val := fun h=>hki (Fin.ext h)
      have h₂ : k.val≠j.val := fun h=>hkj (Fin.ext h)
      by_cases hk : k.val< i.val
      · rw [cmvBlock_zero_far α 0 j k (Or.inr (by omega)),zero_mul]
      · rw [cmvBlock_zero_far α 1 k i (Or.inr (by omega)),mul_zero]
  · simp

/-- The admissible Verblunsky parameters are uniquely recoverable
from the native CMV matrix. -/
theorem cmvMatrix_parameters_injective {n : ℕ} {α β : Fin n→ℂ}
    (ha : AdmissibleCMV α) (hb : AdmissibleCMV β) (h : cmvMatrix α=cmvMatrix β) : α=β := by
  have he (k : ℕ) : ∀ j : Fin n,j.val=k→α j=β j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      by_cases h0 : k=0
      · have hj0 : j.val=0 := hj.trans h0
        have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A j j) h
        rw [cmvMatrix_recover_zero α j hj0,cmvMatrix_recover_zero β j hj0] at h'
        exact star_injective h'
      · let i := prevIndex j
        have hiv : i.val=j.val-1 := rfl
        have hi : i.val<k := by omega
        have ha' := ih i.val hi i rfl
        have hr : cmvRho α i=cmvRho β i := by simp [cmvRho,ha']
        have hpos : (cmvRho α i:ℂ)≠0 := by exact_mod_cast (cmvRho_pos ha i (by omega)).ne'
        by_cases hjp : j.val%2=0
        · have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A j i) h
          change cmvMatrix α j (prevIndex j)=cmvMatrix β j (prevIndex j) at h'
          rw [cmvMatrix_recover_even _ _ hjp (by omega),cmvMatrix_recover_even _ _ hjp (by omega)] at h'
          change star (α j)*(cmvRho α i:ℂ)=star (β j)*(cmvRho β i:ℂ) at h'
          rw [← hr] at h'
          exact star_injective (mul_right_cancel₀ hpos h')
        · have h' := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ=>A i j) h
          change cmvMatrix α (prevIndex j) j=cmvMatrix β (prevIndex j) j at h'
          rw [cmvMatrix_recover_odd _ _ (by omega),cmvMatrix_recover_odd _ _ (by omega)] at h'
          change (cmvRho α i:ℂ)*star (α j)=(cmvRho β i:ℂ)*star (β j) at h'
          rw [← hr] at h'
          exact star_injective (mul_left_cancel₀ hpos h')
  exact funext fun j=>he j.val j rfl


/-- Alternating Laurent exponents 0, 1, -1, 2, -2, ... . -/
def laurentExponent (j : ℕ) : ℤ :=
  if j%2=0 then -((j/2:ℕ):ℤ) else ((j/2+1:ℕ):ℤ)

def prevTwo {n : ℕ} (j : Fin n) : Fin n :=
  ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩

/-- Actual alternating Krylov columns in the finite native unitary model. -/
def cyclicVector {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) : Fin (n+1)→ℂ :=
  (cmvUnitary α ha ^ laurentExponent j.val).val*ᵥPi.single 0 1

theorem cyclicVector_zero {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) (hj : j.val=0) : cyclicVector α ha j=Pi.single 0 1 := by
  simp only [cyclicVector,laurentExponent,hj,Nat.zero_mod,ite_eq_left rfl,Nat.zero_div,Nat.cast_zero,neg_zero,zpow_zero,OneMemClass.coe_one]
  exact Matrix.one_mulVec _

theorem cyclicVector_one {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) (hj : j.val=1) :
    cyclicVector α ha j=cmvMatrix α*ᵥPi.single 0 1 := by
  simp [cyclicVector,laurentExponent,hj,cmvUnitary_val]

theorem cyclicVector_step_even {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) (hj : 2≤ j.val) (hp : j.val%2=0) :
    cyclicVector α ha j=(cmvMatrix α)ᴴ*ᵥcyclicVector α ha (prevTwo j) := by
  have he : laurentExponent j.val=(-1:ℤ)+laurentExponent (prevTwo j).val := by
    unfold laurentExponent prevTwo
    rw [if_pos hp,if_pos (by omega : (j.val-2)%2=0)]
    change -((j.val/2:ℕ):ℤ)= -1-(((j.val-2)/2:ℕ):ℤ)
    omega
  rw [cyclicVector,cyclicVector,he,_root_.zpow_add,_root_.zpow_neg_one]
  change ((cmvMatrix α)ᴴ*(cmvUnitary α ha ^ laurentExponent (prevTwo j).val).val)*ᵥPi.single 0 1=_
  rw [← Matrix.mulVec_mulVec]

theorem cyclicVector_step_odd {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) (hj : 2≤ j.val) (hp : j.val%2=1) :
    cyclicVector α ha j=cmvMatrix α*ᵥcyclicVector α ha (prevTwo j) := by
  have he : laurentExponent j.val=(1:ℤ)+laurentExponent (prevTwo j).val := by
    unfold laurentExponent prevTwo
    rw [if_neg (by omega : j.val%2≠0),if_neg (by omega : (j.val-2)%2≠0)]
    change ((j.val/2+1:ℕ):ℤ)=1+(((j.val-2)/2+1:ℕ):ℤ)
    omega
  rw [cyclicVector,cyclicVector,he,_root_.zpow_add,zpow_one]
  change (cmvMatrix α*(cmvUnitary α ha ^ laurentExponent (prevTwo j).val).val)*ᵥPi.single 0 1=_
  rw [← Matrix.mulVec_mulVec]

/-- Native cyclic columns are triangular with positive real leading
coordinates. This is the key cyclicity property of the finite CMV form. -/
theorem cyclicVector_triangular_positive {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α)
    (j : Fin (n+1)) :
    (∀ i : Fin (n+1),j.val< i.val→cyclicVector α ha j i=0) ∧
      ∃ r : ℝ,0<r∧cyclicVector α ha j j=(r:ℂ) := by
  have h (m : ℕ) : ∀ j : Fin (n+1),j.val=m→
      (∀ i : Fin (n+1),j.val< i.val→cyclicVector α ha j i=0) ∧
      ∃ r : ℝ,0<r∧cyclicVector α ha j j=(r:ℂ) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      by_cases h0 : m=0
      · have hj0 : j.val=0 := hj.trans h0
        have hj' : j=0 := Fin.ext hj0
        rw [cyclicVector_zero α ha j hj0]
        subst j
        refine ⟨?_,1,zero_lt_one,by simp⟩
        intro i hi
        have hi0 : i≠0 := by intro h;subst i;omega
        simp [Pi.single_apply,hi0,Ne.symm hi0]
      · by_cases h1 : m=1
        · have hj1 : j.val=1 := hj.trans h1
          rw [cyclicVector_one α ha j hj1,Matrix.mulVec_single_one]
          constructor
          · intro i hi
            change cmvMatrix α i 0=0
            rw [cmvMatrix_first_column α 0 rfl,cmvBlock_zero_far α 0 i 0 (Or.inr (by change 1 < i.val;omega))]
          · have h0i : (0:Fin (n+1)).val+1<n+1 := by change 1<n+1;omega
            refine ⟨cmvRho α 0,cmvRho_pos ha 0 h0i,?_⟩
            change cmvMatrix α j 0=_
            rw [cmvMatrix_first_column α 0 rfl,cmvBlock_lower_adj α 0 j 0 (by change 1=j.val;omega) rfl]
        · have hj2 : 2≤ j.val := by omega
          let p := prevTwo j
          have hpv : p.val=j.val-2 := rfl
          have hpj : p.val+2=j.val := by omega
          have hp' := ih p.val (by omega) p rfl
          obtain ⟨r,hr,hr'⟩ := hp'.2
          have hn : p.val+1<n+1 := by omega
          have hn' : (opNext p hn).val+1<n+1 := by change p.val+1+1<n+1;omega
          have hpos : 0<cmvRho α p*cmvRho α (opNext p hn)*r :=
            mul_pos (mul_pos (cmvRho_pos ha p hn) (cmvRho_pos ha _ hn')) hr
          by_cases hjp : j.val%2=0
          · have hp_even : p.val%2=0 := by omega
            rw [cyclicVector_step_even α ha j hj2 hjp]
            constructor
            · intro i hi
              rw [Matrix.mulVec,dotProduct]
              apply Finset.sum_eq_zero
              intro k _
              by_cases hk : p.val< k.val
              · rw [hp'.1 k hk,mul_zero]
              · rw [Matrix.conjTranspose_apply,cmvMatrix_zero_far _ _ _ (Or.inl (by omega)),star_zero,zero_mul]
            · refine ⟨_,hpos,?_⟩
              rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single p]
              · rw [Matrix.conjTranspose_apply,cmvMatrix_upper_outer _ _ _ hpj hp_even,hr']
                simp [Complex.star_def,Complex.conj_ofReal]
              · intro k _ hkp
                have hkv : k.val≠p.val := fun h=>hkp (Fin.ext h)
                by_cases hk : p.val< k.val
                · rw [hp'.1 k hk,mul_zero]
                · rw [Matrix.conjTranspose_apply,cmvMatrix_zero_far _ _ _ (Or.inl (by omega)),star_zero,zero_mul]
              · simp
          · have hjodd : j.val%2=1 := by omega
            have hp_odd : p.val%2=1 := by omega
            rw [cyclicVector_step_odd α ha j hj2 hjodd]
            constructor
            · intro i hi
              rw [Matrix.mulVec,dotProduct]
              apply Finset.sum_eq_zero
              intro k _
              by_cases hk : p.val< k.val
              · rw [hp'.1 k hk,mul_zero]
              · rw [cmvMatrix_zero_far _ _ _ (Or.inr (by omega)),zero_mul]
            · refine ⟨_,hpos,?_⟩
              rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single p]
              · rw [cmvMatrix_lower_outer _ _ _ hpj hp_odd,hr']
                push_cast;ring
              · intro k _ hkp
                have hkv : k.val≠p.val := fun h=>hkp (Fin.ext h)
                by_cases hk : p.val< k.val
                · rw [hp'.1 k hk,mul_zero]
                · rw [cmvMatrix_zero_far _ _ _ (Or.inr (by omega)),zero_mul]
              · simp
  exact h j.val j rfl

def cyclicMatrix {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i j=>cyclicVector α ha j i

/-- The distinguished endpoint is a cyclic vector, in the exact finite
matrix sense that the alternating Laurent Krylov columns form a basis. -/
theorem cyclicMatrix_det_ne_zero {n : ℕ} (α : Fin (n+1)→ℂ) (ha : AdmissibleCMV α) :
    (cyclicMatrix α ha).det≠0 := by
  have hu : (cyclicMatrix α ha).IsUpperTriangular := by
    intro i j hj
    exact (cyclicVector_triangular_positive α ha j).1 i hj
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  obtain ⟨r,hr,hj⟩ := (cyclicVector_triangular_positive α ha j).2
  change cyclicVector α ha j j≠0
  rw [hj]
  exact_mod_cast hr.ne'


end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
