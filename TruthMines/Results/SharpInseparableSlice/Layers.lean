/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.FiniteWeights
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Integer words in a layer of a cube. Conditional resampling on two
coordinates is a symmetric Markov kernel and connects every two words
of the same sum. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Layers

open Finset FiniteWeights
open scoped Classical

noncomputable section

def Row (r M s : ℕ) := {x : Fin r → Fin (M+1) // ∑ j, (x j).val = s}

instance {r M s : ℕ} : Fintype (Row r M s) := by
  unfold Row
  infer_instance

variable {r M s : ℕ}

def val (x : Row r M s) (j : Fin r) : ℕ := (x.val j).val

theorem val_le (x : Row r M s) (j : Fin r) : val x j ≤ M :=
  Nat.lt_succ_iff.mp (x.val j).isLt

theorem val_sum (x : Row r M s) : ∑ j, val x j = s := x.prop

@[ext] theorem row_ext {x y : Row r M s} (he : ∀ j, val x j = val y j) : x = y :=
  Subtype.ext (funext fun j => Fin.ext (he j))

def lower (M b : ℕ) : ℕ := b - M
def width (M b : ℕ) : ℕ := b - 2 * lower M b

theorem lower_le {b : ℕ} (h : b ≤ 2*M) : 2 * lower M b ≤ b := by
  unfold lower
  omega

theorem lower_width {b : ℕ} (h : b ≤ 2*M) :
    2 * lower M b + width M b = b := by
  unfold width
  exact Nat.add_sub_of_le (lower_le h)

def pairTotal (x : Row r M s) (j k : Fin r) : ℕ := val x j + val x k

theorem pairTotal_le (x : Row r M s) (j k : Fin r) : pairTotal x j k ≤ 2*M := by
  unfold pairTotal
  have := val_le x j
  have := val_le x k
  omega

theorem sum_two {f : Fin r → ℕ} {j k : Fin r} (hjk : j ≠ k) :
    (∑ a, f a) = (∑ a ∈ (univ.erase j).erase k, f a) + f j + f k := by
  classical
  have h₁ := sum_erase_add univ f (mem_univ j)
  have h₂ := sum_erase_add (univ.erase j) f
    (mem_erase.mpr ⟨Ne.symm hjk,mem_univ k⟩)
  omega

/-- Exchange only the two indicated coordinates, conserving their sum. The
parameter runs through precisely all admissible first coordinates after
translation by their lower bound. -/
def redistribute (x : Row r M s) {j k : Fin r} (hjk : j ≠ k)
    (a : Fin (width M (pairTotal x j k)+1)) : Row r M s := by
  let b := pairTotal x j k
  let l := lower M b
  let v := l + a.val
  let w := b - v
  have hb : b ≤ 2*M := pairTotal_le x j k
  have hw : 2*l + width M b = b := lower_width hb
  have ha : a.val ≤ width M b := Nat.lt_succ_iff.mp a.isLt
  have hv : v ≤ M := by dsimp [v,l,lower] at *; omega
  have hw' : w ≤ M := by dsimp [w,v,l,lower] at *; omega
  let y (i : Fin r) : Fin (M+1) :=
    if i=j then ⟨v,Nat.lt_succ_of_le hv⟩
    else if i=k then ⟨w,Nat.lt_succ_of_le hw'⟩ else x.val i
  refine ⟨y,?_⟩
  rw [sum_two (f := fun i => (y i).val) hjk, ← val_sum x, sum_two (f := val x) hjk]
  have hother : (∑ i ∈ (univ.erase j).erase k, (y i).val) =
      ∑ i ∈ (univ.erase j).erase k, val x i := by
    apply sum_congr rfl
    intro i hi
    have hik := (mem_erase.mp hi).1
    have hij := (mem_erase.mp (mem_erase.mp hi).2).1
    simp only [y,if_neg hik,if_neg hij,val]
  have hyj : (y j).val=v := by simp only [y,if_pos rfl]
  have hyk : (y k).val=w := by simp only [y,if_neg (Ne.symm hjk),if_pos rfl,if_true]
  rw [hother,hyj,hyk]
  have hbw : v+w=b := by dsimp [v,w]; omega
  dsimp [b,pairTotal] at hbw
  omega

theorem redistribute_first (x : Row r M s) {j k : Fin r} (hjk : j ≠ k)
    (a : Fin (width M (pairTotal x j k)+1)) :
    val (redistribute x hjk a) j = lower M (pairTotal x j k) + a.val := by
  simp [redistribute,val]

theorem redistribute_second (x : Row r M s) {j k : Fin r} (hjk : j ≠ k)
    (a : Fin (width M (pairTotal x j k)+1)) :
    val (redistribute x hjk a) k =
      pairTotal x j k - (lower M (pairTotal x j k)+a.val) := by
  simp [redistribute,val,Ne.symm hjk]

theorem redistribute_other (x : Row r M s) {j k i : Fin r} (hjk : j ≠ k)
    (a : Fin (width M (pairTotal x j k)+1)) (hij : i ≠ j) (hik : i ≠ k) :
    val (redistribute x hjk a) i = val x i := by
  simp [redistribute,val,hij,hik]

def SameOutside (x y : Row r M s) (j k : Fin r) : Prop :=
  ∀ i, i ≠ j → i ≠ k → val x i = val y i

theorem pairTotal_eq {x y : Row r M s} {j k : Fin r} (hjk : j ≠ k)
    (h : SameOutside x y j k) : pairTotal x j k = pairTotal y j k := by
  have h₁ := sum_two (f := val x) hjk
  have h₂ := sum_two (f := val y) hjk
  rw [val_sum] at h₁ h₂
  have h₃ : (∑ i ∈ (univ.erase j).erase k, val x i) =
      ∑ i ∈ (univ.erase j).erase k, val y i := by
    apply sum_congr rfl
    intro i hi
    exact h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  unfold pairTotal
  omega

theorem redistribute_injective (x : Row r M s) {j k : Fin r} (hjk : j ≠ k) :
    Function.Injective (redistribute x hjk) := by
  intro a b he
  apply Fin.ext
  have hh := congrArg (fun y => val y j) he
  rw [redistribute_first,redistribute_first] at hh
  omega

theorem redistribute_surj {x y : Row r M s} {j k : Fin r} (hjk : j ≠ k)
    (h : SameOutside x y j k) :
    ∃ a, redistribute x hjk a = y := by
  have hb := pairTotal_eq hjk h
  have hvj := val_le y j
  have hvk := val_le y k
  let b := pairTotal x j k
  have hbe : b = val y j + val y k := hb
  have hl : lower M b ≤ val y j := by unfold lower; omega
  have hu : val y j ≤ lower M b + width M b := by
    have hw := lower_width (pairTotal_le x j k)
    change 2 * lower M b + width M b = b at hw
    unfold lower at *
    omega
  let a : Fin (width M b+1) := ⟨val y j - lower M b,by omega⟩
  refine ⟨a,row_ext fun i => ?_⟩
  by_cases hij : i=j
  · subst i
    rw [redistribute_first]
    change lower M b + (val y j - lower M b) = val y j
    omega
  by_cases hik : i=k
  · subst i
    rw [redistribute_second]
    change b - (lower M b + (val y j - lower M b)) = val y k
    omega
  rw [redistribute_other _ _ _ hij hik,h i hij hik]

/-- Resampling one ordered pair of coordinates uniformly, leaving a
coincident pair unchanged. -/
def rowPair (j k : Fin r) (x : Row r M s) : Row r M s → ℝ :=
  if h : j=k then push (fun _ : Unit => x) (uniform Unit)
  else push (redistribute x h) (uniform (Fin (width M (pairTotal x j k)+1)))

theorem rowPair_mass (j k : Fin r) (x : Row r M s) : IsMass (rowPair j k x) := by
  unfold rowPair
  split
  · exact push_mass _ uniform_mass
  · exact push_mass _ uniform_mass

theorem rowPair_eq (j k : Fin r) (x y : Row r M s) (hjk : j ≠ k) :
    rowPair j k x y =
      if SameOutside x y j k then ((width M (pairTotal x j k)+1 : ℕ) : ℝ)⁻¹ else 0 := by
  classical
  rw [rowPair,dif_neg hjk]
  unfold push
  by_cases he : SameOutside x y j k
  · rw [if_pos he]
    obtain ⟨a,ha⟩ := redistribute_surj hjk he
    rw [sum_eq_single a]
    · simp [ha,uniform]
    · intro b _ hba
      have hn : redistribute x hjk b ≠ y := by
        rw [← ha]
        exact (redistribute_injective x hjk).ne hba
      simp [hn]
    · simp
  · rw [if_neg he]
    apply sum_eq_zero
    intro a _
    have hn : redistribute x hjk a ≠ y := by
      intro hy
      apply he
      intro i hij hik
      rw [← hy,redistribute_other x hjk a hij hik]
    simp [hn]

theorem rowPair_symm (j k : Fin r) (x y : Row r M s) :
    rowPair j k x y = rowPair j k y x := by
  classical
  by_cases hjk : j = k
  · simp [rowPair,hjk,push,uniform,eq_comm]
  rw [rowPair_eq j k x y hjk,rowPair_eq j k y x hjk]
  by_cases h : SameOutside x y j k
  · have h' : SameOutside y x j k := fun i hi hk => (h i hi hk).symm
    rw [if_pos h,if_pos h',pairTotal_eq hjk h]
  · rw [if_neg h,if_neg (show ¬SameOutside y x j k from
      fun h' => h (fun i hi hk => (h' i hi hk).symm))]

/-- Average the coordinate-pair kernels with equal weights. -/
def rowKernel (x y : Row r M s) : ℝ :=
  (∑ a : Fin r × Fin r, rowPair a.1 a.2 x y) / (Fintype.card (Fin r × Fin r) : ℝ)

theorem rowKernel_mass (hr : 0 < r) (x : Row r M s) : IsMass (rowKernel x) := by
  refine ⟨fun y => div_nonneg (sum_nonneg fun a _ => (rowPair_mass a.1 a.2 x).1 y)
    (Nat.cast_nonneg _), ?_⟩
  unfold rowKernel
  rw [← sum_div,sum_comm]
  simp_rw [fun a : Fin r × Fin r => (rowPair_mass a.1 a.2 x).2]
  have hn : (Fintype.card (Fin r × Fin r) : ℝ) ≠ 0 := by
    simp [Nat.ne_of_gt hr]
  simpa [Finset.sum_const,nsmul_eq_mul] using div_self hn

theorem rowKernel_symm (x y : Row r M s) : rowKernel x y = rowKernel y x := by
  unfold rowKernel
  congr 1
  exact sum_congr rfl (fun a _ => rowPair_symm a.1 a.2 x y)

private theorem pair_pos_kernel {x y : Row r M s} {j k : Fin r} (hjk : j ≠ k)
    (h : SameOutside x y j k) : 0 < rowKernel x y := by
  have hp : 0 < rowPair j k x y := by
    rw [rowPair_eq j k x y hjk,if_pos h]
    positivity
  unfold rowKernel
  apply div_pos
  · exact hp.trans_le (single_le_sum (f := fun a : Fin r × Fin r => rowPair a.1 a.2 x y)
      (fun a _ => (rowPair_mass a.1 a.2 x).1 y) (mem_univ (j,k)))
  · have hr : 0 < r := Nat.zero_lt_of_lt j.isLt
    simp [Fintype.card_prod,Nat.mul_pos hr hr,Nat.ne_of_gt hr]

private theorem deficits {x y : Row r M s} (hne : x ≠ y) :
    (∃ j, val x j < val y j) ∧ ∃ k, val y k < val x k := by
  have aux {u v : Row r M s} (hn : u ≠ v) : ∃ j, val u j < val v j := by
    by_contra! h
    have he : ∀ j, val u j = val v j := by
      intro j
      by_contra hneq
      have hs := sum_lt_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) => h i)
        ⟨j,mem_univ _,lt_of_le_of_ne (h j) (Ne.symm hneq)⟩
      rw [val_sum,val_sum] at hs
      omega
    exact hn (row_ext he)
  exact ⟨aux hne,aux hne.symm⟩

private def dist (x y : Row r M s) : ℕ :=
  ∑ i, ((val x i - val y i) + (val y i - val x i))

private theorem transfer_toward {x y : Row r M s} (hne : x ≠ y) :
    ∃ z, 0 < rowKernel x z ∧ dist z y < dist x y := by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := deficits hne
  have hjk : j ≠ k := by
    intro h
    subst k
    omega
  let b := pairTotal x j k
  have hbe : b = val x j + val x k := rfl
  have hxj := val_le x j
  have hxk := val_le x k
  have hyj := val_le y j
  have hyk := val_le y k
  have hl : lower M b ≤ val x j + 1 := by unfold lower; omega
  have hu : val x j + 1 ≤ lower M b + width M b := by
    have hw := lower_width (pairTotal_le x j k)
    change 2 * lower M b + width M b = b at hw
    unfold lower at *
    omega
  let a : Fin (width M b+1) := ⟨val x j+1-lower M b,by omega⟩
  let z := redistribute x hjk a
  have hzj : val z j = val x j+1 := by
    rw [redistribute_first]
    change lower M b+(val x j+1-lower M b)=val x j+1
    omega
  have hzk : val z k = val x k-1 := by
    rw [redistribute_second]
    change b-(lower M b+(val x j+1-lower M b))=val x k-1
    omega
  have hzother : SameOutside x z j k := fun i hi hk' =>
    (redistribute_other x hjk a hi hk').symm
  refine ⟨z,pair_pos_kernel hjk hzother,?_⟩
  unfold dist
  apply sum_lt_sum
  · intro i _
    by_cases hij : i=j
    · subst i
      rw [hzj]
      omega
    by_cases hik : i=k
    · subst i
      rw [hzk]
      omega
    rw [← hzother i hij hik]
  · exact ⟨j,mem_univ _,by rw [hzj]; omega⟩

/-- The marginal pair-resampling chain connects the whole layer, not a
proper subset. The proof transfers one unit from a surplus coordinate to
a deficit until the target is reached. -/
theorem rowKernel_connected (x y : Row r M s) :
    Relation.ReflTransGen (fun x y => 0 < rowKernel x y) x y := by
  induction h : dist x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : x=y
    · subst x
      exact .refl
    obtain ⟨z,hxz,hzy⟩ := transfer_toward he
    rw [h] at hzy
    exact Relation.ReflTransGen.head hxz (ih _ hzy z rfl)

end
end TruthMines.Results.SharpInseparableSlice.Layers
