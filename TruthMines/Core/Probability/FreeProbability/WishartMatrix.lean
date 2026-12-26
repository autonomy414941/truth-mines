/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WishartModel
public import TruthMines.Core.Probability.FreeProbability.WishartWeights

/-! # Rectangular Wishart matrices and the alternating-cycle Wick expansion -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick.Wishart

open TruthMines.Core.Probability.FreeProbability.WishartWeights
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction

def evVertex {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
def odVertex {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩
def oddSide {k : ℕ} (i : Fin (2*k)) : Bool := decide (i.val%2=1)

@[simp] theorem oddSide_ev {k : ℕ} (i : Fin k) : oddSide (evVertex i)=false := by
  simp [oddSide,evVertex,Nat.mul_mod_right]
@[simp] theorem oddSide_od {k : ℕ} (i : Fin k) : oddSide (odVertex i)=true := by
  simp [oddSide,odVertex]

theorem rotate_alternating (k : ℕ) : AlternatingCycle (finRotate (2*k)) oddSide := by
  intro i
  have h := rotate_flips i
  unfold oddSide
  by_cases hi : i.val%2=1
  · have hj : (finRotate (2*k) i).val%2≠1 := by omega
    simp only [hi,hj,decide_true,decide_false,Bool.not_true,Bool.not_false]
  · have hj : (finRotate (2*k) i).val%2=1 := by omega
    simp only [hi,hj,decide_true,decide_false,Bool.not_true,Bool.not_false]

theorem rotate_ev {k : ℕ} (i : Fin k) : finRotate (2*k) (evVertex i)=odVertex i := by
  apply Fin.ext
  rw [rotate_val_of_lt]
  · rfl
  · change 2*i.val+1<2*k
    omega

theorem rotate_od {k : ℕ} (i : Fin k) : finRotate (2*k) (odVertex i)=evVertex (finRotate k i) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    apply Fin.ext
    by_cases hi : i=Fin.last k
    · subst i
      have hj : odVertex (Fin.last k)=Fin.last (2*k+1) := by apply Fin.ext; rfl
      have h₁ : (finRotate (2*(k+1)) (odVertex (Fin.last k))).val=0 := by
        exact (coe_finRotate (odVertex (Fin.last k))).trans (ite_eq_left hj)
      rw [h₁,finRotate_last]
      rfl
    · have hlt : i.val+1<k+1 := by
        have hh : i.val≠k := fun h=>hi (Fin.ext h)
        omega
      rw [rotate_val_of_lt _ (by change 2*i.val+1+1<2*(k+1); omega)]
      change 2*i.val+1+1=2*(finRotate (k+1) i).val
      rw [rotate_val_of_lt _ hlt]
      omega

def parityEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2*k) where
  toFun := Sum.elim evVertex odVertex
  invFun i := if i.val%2=0 then Sum.inl ⟨i.val/2,by omega⟩ else Sum.inr ⟨i.val/2,by omega⟩
  left_inv i := by
    cases i with
    | inl i =>
      change (if (2*i.val)%2=0 then _ else _)=Sum.inl i
      rw [ite_eq_left (by omega)]
      congr 1
      apply Fin.ext
      change (2*i.val)/2=i.val
      omega
    | inr i =>
      change (if (2*i.val+1)%2=0 then _ else _)=Sum.inr i
      rw [ite_eq_right (by omega)]
      congr 1
      apply Fin.ext
      change (2*i.val+1)/2=i.val
      omega
  right_inv i := by
    dsimp
    split_ifs with h
    · apply Fin.ext
      change 2*(i.val/2)=i.val
      omega
    · apply Fin.ext
      change 2*(i.val/2)+1=i.val
      omega

def assignmentFromPair (N M k : ℕ) (xy : (Fin k→Fin N)×(Fin k→Fin M)) :
    Assignments N M (@oddSide k) :=
  ⟨fun i=>Sum.elim (fun j=>Sum.inl (xy.1 j)) (fun j=>Sum.inr (xy.2 j))
        ((parityEquiv k).symm i),by
    intro i
    obtain ⟨j,rfl⟩ := (parityEquiv k).surjective i
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases j <;> simp [parityEquiv,side]⟩

theorem assignmentFromPair_ev {N M k : ℕ} (xy : (Fin k→Fin N)×(Fin k→Fin M)) (i : Fin k) :
    (assignmentFromPair N M k xy).val (evVertex i)=Sum.inl (xy.1 i) := by
  change Sum.elim (fun j=>Sum.inl (xy.1 j)) (fun j=>Sum.inr (xy.2 j))
    ((parityEquiv k).symm ((parityEquiv k) (.inl i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem assignmentFromPair_od {N M k : ℕ} (xy : (Fin k→Fin N)×(Fin k→Fin M)) (i : Fin k) :
    (assignmentFromPair N M k xy).val (odVertex i)=Sum.inr (xy.2 i) := by
  change Sum.elim (fun j=>Sum.inl (xy.1 j)) (fun j=>Sum.inr (xy.2 j))
    ((parityEquiv k).symm ((parityEquiv k) (.inr i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

def alternatingAssignments (N M k : ℕ) :
    Assignments N M (@oddSide k) ≃ ((Fin k→Fin N)×(Fin k→Fin M)) where
  toFun x := (fun i=>row x (evVertex i) (oddSide_ev i),
    fun i=>col x (odVertex i) (oddSide_od i))
  invFun := assignmentFromPair N M k
  left_inv x := by
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := (parityEquiv k).surjective i
    cases j with
    | inl i =>
      change (assignmentFromPair N M k _).val (evVertex i)=_
      rw [assignmentFromPair_ev]
      exact (row_spec x (evVertex i) (oddSide_ev i)).symm
    | inr i =>
      change (assignmentFromPair N M k _).val (odVertex i)=_
      rw [assignmentFromPair_od]
      exact (col_spec x (odVertex i) (oddSide_od i)).symm
  right_inv xy := by
    apply Prod.ext
    · funext i
      have hh := row_spec (assignmentFromPair N M k xy) (evVertex i) (oddSide_ev i)
      rw [assignmentFromPair_ev] at hh
      exact (Sum.inl.inj hh).symm
    · funext i
      have hh := col_spec (assignmentFromPair N M k xy) (odVertex i) (oddSide_od i)
      rw [assignmentFromPair_od] at hh
      exact (Sum.inr.inj hh).symm

def rectangularMatrix (N M : ℕ) (z : Fin N×Fin M→ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  fun i j=>z (i,j)

/-- The actual sample covariance (XX^*/N), with unit-variance complex Gaussian entries in X. -/
def wishartMatrix (N M : ℕ) (z : Fin N×Fin M→ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (N:ℂ)⁻¹ • (rectangularMatrix N M z * (rectangularMatrix N M z)ᴴ)

def wishartMoment (N M k : ℕ) (z : Fin N×Fin M→ℂ) : ℂ :=
  (N:ℂ)⁻¹ * (wishartMatrix N M z ^ k).trace

theorem wishartMatrix_hermitian (N M : ℕ) (z : Fin N×Fin M→ℂ) :
    (wishartMatrix N M z).IsHermitian := by
  unfold wishartMatrix
  change _ᴴ=_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp

@[fun_prop] theorem wishartMatrix_continuous (N M : ℕ) : Continuous (wishartMatrix N M) := by
  unfold wishartMatrix rectangularMatrix
  fun_prop

theorem wishartMoment_continuous (N M k : ℕ) : Continuous (wishartMoment N M k) := by
  unfold wishartMoment
  fun_prop

theorem edgeCoordinate_ev {N M k : ℕ} (x : Assignments N M (@oddSide k)) (i : Fin k) :
    edgeCoordinate (finRotate (2*k)) (rotate_alternating k) x (evVertex i)=
      ((alternatingAssignments N M k x).1 i,(alternatingAssignments N M k x).2 i) := by
  unfold edgeCoordinate
  rw [dite_eq_left (oddSide_ev i)]
  congr 1
  unfold alternatingAssignments
  apply (col_eq_iff x (by rw [rotate_ev]; exact oddSide_od i) (oddSide_od i)).2
  rw [rotate_ev]

theorem edgeCoordinate_od {N M k : ℕ} (x : Assignments N M (@oddSide k)) (i : Fin k) :
    edgeCoordinate (finRotate (2*k)) (rotate_alternating k) x (odVertex i)=
      ((alternatingAssignments N M k x).1 (finRotate k i),(alternatingAssignments N M k x).2 i) := by
  unfold edgeCoordinate
  rw [dite_eq_right (by simp : oddSide (odVertex i)≠false)]
  congr 1
  unfold alternatingAssignments
  apply (row_eq_iff x (by rw [rotate_od]; exact oddSide_ev _) (oddSide_ev _)).2
  rw [rotate_od]

theorem wishTraceRaw_eq_permTrace (N M k : ℕ) (z : Fin N×Fin M→ℂ) :
    wishTraceRaw N M (finRotate (2*k)) (rotate_alternating k) z =
      permTrace (fun _ : Fin k=>rectangularMatrix N M z * (rectangularMatrix N M z)ᴴ) (finRotate k) := by
  classical
  unfold wishTraceRaw permTrace
  calc
    _ = ∑ xy : (Fin k→Fin N)×(Fin k→Fin M),∏ i : Fin k,
        z (xy.1 i,xy.2 i)*star (z (xy.1 (finRotate k i),xy.2 i)) := by
      apply Fintype.sum_equiv (alternatingAssignments N M k)
      intro x
      let g : Fin (2*k)→ℂ := fun i=>if oddSide i then
        star (z (edgeCoordinate (finRotate (2*k)) (rotate_alternating k) x i)) else
        z (edgeCoordinate (finRotate (2*k)) (rotate_alternating k) x i)
      change (∏ i,g i)=_
      have he : (∏ i,g i) = ∏ j : Fin k⊕Fin k,g (parityEquiv k j) :=
        (Fintype.prod_equiv (parityEquiv k) _ _ (fun _=>rfl)).symm
      rw [he,Fintype.prod_sum_type,prod_mul_distrib]
      congr 1
      · apply prod_congr rfl
        intro i _
        change g (evVertex i)=_
        simp only [g,oddSide_ev, Bool.false_eq_true,ite_false,edgeCoordinate_ev]
      · apply prod_congr rfl
        intro i _
        change g (odVertex i)=_
        simp only [g,oddSide_od,ite_true,edgeCoordinate_od]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      change (∑ y : Fin k→Fin M,∏ i : Fin k,z (x i,y i)*star (z (x (finRotate k i),y i)))=
        ∏ i : Fin k,(rectangularMatrix N M z * (rectangularMatrix N M z)ᴴ) (x i) (x (finRotate k i))
      rw [← Fintype.prod_sum (κ:=fun _ : Fin k=>Fin M) (fun i j=>z (x i,j)*star (z (x (finRotate k i),j)))]
      apply prod_congr rfl
      intro i _
      simp [Matrix.mul_apply,rectangularMatrix]

theorem wishartMoment_nonempty (N M k : ℕ) (hk : 0<k) (z : Fin N×Fin M→ℂ) :
    wishartMoment N M k z =
      ((N:ℂ)⁻¹)^(k+1)*wishTraceRaw N M (finRotate (2*k)) (rotate_alternating k) z := by
  rw [wishartMoment,wishartMatrix,smul_pow,Matrix.trace_smul,smul_eq_mul,← mul_assoc,mul_comm (a:=(N:ℂ)⁻¹),pow_succ,
    wishTraceRaw_eq_permTrace]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [permTrace_finRotate,List.ofFn_const,List.prod_replicate]

theorem wishartMoment_zero (N M : ℕ) [NeZero N] (z : Fin N×Fin M→ℂ) :
    wishartMoment N M 0 z=1 := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  simp [wishartMoment,Matrix.trace_one,hn]

theorem wishartMoment_real (N M k : ℕ) (z : Fin N×Fin M→ℂ) :
    star (wishartMoment N M k z)=wishartMoment N M k z := by
  unfold wishartMoment
  rw [star_mul,← Matrix.trace_conjTranspose,(wishartMatrix_hermitian N M z).pow k]
  simp [mul_comm]

end TruthMines.Core.Probability.GaussianWick.Wishart
