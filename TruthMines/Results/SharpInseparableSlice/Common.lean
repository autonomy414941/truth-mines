/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Leading
public import TruthMines.Core.Algebra.TensorStrength
public import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-! Common-box slice rank and the uniform descent inequality across a
finite simple extension. All operations select one box for the entire
space of forms. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Common

open Finset Module Core.Algebra.SliceRank Leading
open scoped Classical

noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
  {d : ℕ} [NeZero d]

theorem rank_le {W : Submodule K ((Fin d→ I)→ K)} {n : ℕ}
    (h : HasCommonCover W n) : commonRank W≤ n :=
  Nat.find_min' (commonCover_exists W) h

theorem optimal (W : Submodule K ((Fin d→ I)→ K)) :
    HasCommonCover W (commonRank W) := Nat.find_spec (commonCover_exists W)

def vanishingSpace {F : Type} [Field F] (U : Box (Fin d) I F) :
    Submodule F ((Fin d→ I)→ F) where
  carrier := {T | Vanishes T U}
  zero_mem' := by intro x hx; simp [form]
  add_mem' := by
    intro T T' hT hT' x hx
    simp only [form,Pi.add_apply,add_mul,sum_add_distrib]
    exact congrArg₂ (·+·) (hT x hx) (hT' x hx) |>.trans (zero_add _)
  smul_mem' := by
    intro c T hT x hx
    simp only [form,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [show (∑ j,T j*∏ i,x i (j i))=0 from hT x hx,mul_zero]

/-- It is enough to verify vanishing for all original forms; extension
to their full scalar span follows from linearity in the coefficient
array. -/
theorem span_vanishes (W : Submodule K ((Fin d→ I)→ K)) (U : Box (Fin d) I L)
    (h : ∀ T∈W,Vanishes (change L T) U) :
    ∀ T∈changeSpace L W,Vanishes T U := by
  have he : changeSpace L W ≤ vanishingSpace U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    exact h T hT
  exact fun T hT => he hT

theorem singleton_rank (T : (Fin d→ I)→ K) :
    commonRank (Submodule.span K ({T} : Set ((Fin d→ I)→ K)))=sliceRank T := by
  apply le_antisymm
  · obtain ⟨U,hU,hc⟩ := Core.Algebra.SliceRank.optimal T
    refine rank_le ⟨U,?_,hc⟩
    have he : Submodule.span K ({T} : Set ((Fin d→ I)→ K)) ≤ vanishingSpace U := by
      apply Submodule.span_le.mpr
      intro t ht
      have he : t=T := Set.mem_singleton_iff.mp ht
      subst t
      exact hU
    exact fun X hX => he hX
  · obtain ⟨U,hU,hc⟩ := optimal (Submodule.span K ({T} : Set ((Fin d→ I)→ K)))
    exact sliceRank_le ⟨U,hU T (Submodule.subset_span (Set.mem_singleton _)),hc⟩

theorem map_form (T : (Fin d→ I)→ K) (x : Fin d→ I→ K) :
    form (change L T) (fun i => Core.Algebra.TensorStrength.embed L (x i)) =
      algebraMap K L (form T x) := by
  simp [form,change,Core.Algebra.TensorStrength.embed]

theorem sum_embed_le {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (f : B→ℕ) :
    (∑ a,f (e a))≤∑ b,f b := by
  rw [← Finset.sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The ordinary common-box rank loses a factor at most d across an
arbitrary finite simple extension, including finite fields. -/
theorem simple_descent (b : PowerBasis K L) (W : Submodule K ((Fin d→ I)→ K)) :
    commonRank W≤ d*commonRank (changeSpace L W) := by
  classical
  let N := b.dim
  have hN : 0<N := by
    change 0<b.dim
    rw [← b.finrank]
    letI : FiniteDimensional K L := b.finite
    exact Module.finrank_pos
  have hd : 0<d := NeZero.pos d
  let h := (N-1)/d+1
  have hh : 0<h := by simp [h]
  have hhN : h≤ N := by
    have := Nat.div_le_self (N-1) d
    dsimp [h]
    omega
  have hcut : d*(h-1)<N := by
    have he := Nat.div_mul_le_self (N-1) d
    simp only [h,Nat.add_sub_cancel]
    rw [mul_comm]
    omega
  have hcover : N≤ d*h := by
    have he := Nat.mod_add_div (N-1) d
    have hr := Nat.mod_lt (N-1) hd
    simp only [h,mul_add,mul_one]
    omega
  obtain ⟨U,hU,hcost⟩ := optimal (changeSpace L W)
  let E : Fin h ↪ Fin N := ⟨fun j => ⟨j.val,j.isLt.trans_le hhN⟩,
    fun _ _ he => Fin.ext (congrArg (fun z : Fin N => z.val) he)⟩
  let f (i : Fin d) (j : Fin N) := codim (leading b.basis (U i) j)
  have hmin (i : Fin d) : ∃ m : Fin h, ∀ t, f i (E m)≤ f i (E t) := by
    letI : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
    obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset (Fin h)) (fun t => f i (E t)) univ_nonempty
    exact ⟨m,fun t => hm t (mem_univ _)⟩
  choose m hm using hmin
  let k (i : Fin d) := E (m i)
  have hk (i : Fin d) : (k i).val≤ h-1 := by
    have hlt := (m i).isLt
    change (m i).val≤ h-1
    omega
  have hsum : (∑ i,(k i).val)<N := by
    refine lt_of_le_of_lt ?_ hcut
    calc
      (∑ i,(k i).val)≤∑ _ : Fin d,(h-1) := sum_le_sum fun i _ => hk i
      _ = d*(h-1) := by simp
  let top : Fin N := ⟨∑ i,(k i).val,hsum⟩
  have hprod (t : Fin d→ Fin N) (ht : ∀ i,t i≤ k i) :
      b.basis.equivFun (∏ i,b.basis (t i)) top=(if t=k then 1 else 0) := by
    have hle : (∑ i,(t i).val)≤∑ i,(k i).val := sum_le_sum fun i _ => ht i
    let j : Fin N := ⟨∑ i,(t i).val,hle.trans_lt hsum⟩
    have hp : (∏ i,b.basis (t i))=b.basis j := by
      simp only [b.basis_eq_pow,j]
      rw [prod_pow_eq_pow_sum]
    rw [hp]
    have he : j=top ↔ t=k := by
      constructor
      · intro hEq
        by_contra hne
        obtain ⟨i,hi⟩ : ∃ i,t i≠k i := by
          by_contra! h
          exact hne (funext h)
        have hi' : (t i).val<(k i).val :=
          lt_of_le_of_ne (ht i) (fun he => hi (Fin.ext he))
        have hl : (∑ i,(t i).val)<∑ i,(k i).val :=
          sum_lt_sum (fun i (_ : i∈(univ : Finset (Fin d))) => ht i)
            ⟨i,mem_univ _,hi'⟩
        exact (ne_of_lt hl) (congrArg (fun z : Fin N => z.val) hEq)
      · rintro rfl
        rfl
    change b.basis.repr (b.basis j) top=_
    rw [Basis.repr_self,Finsupp.single_apply]
    by_cases htk : t=k
    · have hj := he.mpr htk
      simp [hj,htk]
    · have hj : j≠top := fun h => htk (he.mp h)
      simp [hj,Ne.symm hj,htk]
  have hV (T : (Fin d→ I)→ K) (hT : T∈W) :
      Vanishes T (fun i => leading b.basis (U i) (k i)) :=
    leading_vanishing b.basis T U
      (hU _ (Submodule.subset_span ⟨T,hT,rfl⟩)) k top hprod
  apply le_trans (rank_le ⟨_,hV,le_rfl⟩)
  have hbound (i : Fin d) : f i (k i) ≤ d*codim (U i) := by
    have he : h*f i (k i)≤∑ t : Fin h,f i (E t) := by
      simpa [k] using sum_le_sum (s:=univ) (fun t _ => hm i t)
    have he' := he.trans (sum_embed_le E (f i))
    rw [show (∑ j,f i j)=N*codim (U i) from codim_sum b.basis _] at he'
    have he'' := he'.trans (Nat.mul_le_mul_right (codim (U i)) hcover)
    have hlast : h*f i (k i)≤ h*(d*codim (U i)) := he''.trans_eq (by ring)
    exact Nat.le_of_mul_le_mul_left hlast hh
  refine (sum_le_sum (fun i _ => hbound i)).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left d hcost

end
end TruthMines.Results.SharpInseparableSlice.Common
