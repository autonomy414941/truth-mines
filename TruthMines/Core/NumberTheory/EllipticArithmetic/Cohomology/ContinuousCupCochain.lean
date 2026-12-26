/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.SuccPred

/-! The homogeneous continuous cup product for an equivariant bilinear
pairing, on the actual alternating complex of locally constant tuples. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k H : Type u} [CommRing k] [Group H]
variable {A B C : Rep.{u} k H}
variable (P : A →ₗ[k] B →ₗ[k] C)
variable (hP : ∀ (g : H) a b, P (A.ρ g a) (B.ρ g b) = C.ρ g (P a b))
variable {X : Type u} [TopologicalSpace X] [MulAction H X]

def cupFront (p q n : ℕ) (h : p+q=n) (i : Fin (p+1)) : Fin (n+1) :=
  ⟨i.val, by omega⟩

def cupBack (p q n : ℕ) (h : p+q=n) (i : Fin (q+1)) : Fin (n+1) :=
  ⟨p+i.val, by omega⟩

/-- The Alexander–Whitney cup cochain with the output degree written
explicitly. At degree p+q its shared vertex is p. -/
def continuousTupleCupAt (p q n : ℕ) (h : p+q=n) :
    equivariantTupleSubmodule A X p →ₗ[k] equivariantTupleSubmodule B X q →ₗ[k]
      equivariantTupleSubmodule C X n where
  toFun a := {
    toFun b := ⟨fun v => P (a.val (v ∘ cupFront p q n h)) (b.val (v ∘ cupBack p q n h)),
      (a.prop.1.comp_continuous (continuous_pi fun _ => continuous_apply _)).comp₂
        (b.prop.1.comp_continuous (continuous_pi fun _ => continuous_apply _)) fun a b => P a b,
      fun g v => by
        change P (a.val (fun i => g • v (cupFront p q n h i)))
          (b.val (fun i => g • v (cupBack p q n h i))) = _
        rw [a.prop.2,b.prop.2,hP]
        rfl⟩
    map_add' b b' := by
      apply Subtype.ext
      funext v
      change P (a.val _) (b.val _ + b'.val _) = P (a.val _) (b.val _) + P (a.val _) (b'.val _)
      rw [map_add]
    map_smul' r b := by
      apply Subtype.ext
      funext v
      change P (a.val _) (r • b.val _) = r • P (a.val _) (b.val _)
      rw [map_smul] }
  map_add' a a' := by
    ext b : 1
    apply Subtype.ext
    funext v
    change P (a.val _ + a'.val _) (b.val _) = P (a.val _) (b.val _) + P (a'.val _) (b.val _)
    rw [map_add,LinearMap.add_apply]
  map_smul' r a := by
    ext b : 1
    apply Subtype.ext
    funext v
    change P (r • a.val _) (b.val _) = r • P (a.val _) (b.val _)
    rw [map_smul,LinearMap.smul_apply]

/-- The standard homogeneous cup product in total degree p+q. -/
def continuousTupleCup (p q : ℕ) :
    equivariantTupleSubmodule A X p →ₗ[k] equivariantTupleSubmodule B X q →ₗ[k]
      equivariantTupleSubmodule C X (p+q) :=
  continuousTupleCupAt P hP p q (p+q) rfl

/-- Evaluation on a tuple is given by its front and back blocks. -/
theorem continuousTupleCupAt_eval (p q n : ℕ) (h : p+q=n)
    (a : equivariantTupleSubmodule A X p) (b : equivariantTupleSubmodule B X q)
    (v : Fin (n+1) → X) :
    (continuousTupleCupAt P hP p q n h a b).val v =
      P (a.val (fun i => v ⟨i.val,by omega⟩)) (b.val (fun i => v ⟨p+i.val,by omega⟩)) := rfl


private theorem deleteVal {m : ℕ} (i : Fin (m+1)) (j : Fin m) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt i j h,if_pos h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc i j (Nat.le_of_not_gt h),if_neg h]
    rfl

private theorem sumSplit {M : Type u} [AddCommMonoid M] {r s n : ℕ}
    (h : r+s=n) (f : Fin n → M) :
    (∑ i, f i) = (∑ i : Fin r, f ⟨i.val,by omega⟩) +
      ∑ j : Fin s, f ⟨r+j.val,by omega⟩ := by
  rw [← Fin.sum_congr' f h,Fin.sum_univ_add]
  rfl

set_option maxHeartbeats 800000 in
/-- Signed Leibniz rule for the genuine homogeneous alternating
cochain differential, with explicitly aligned target indices. -/
theorem continuousTupleCupAt_d (p q : ℕ)
    (a : equivariantTupleSubmodule A X p) (b : equivariantTupleSubmodule B X q) :
    (equivariantTupleComplex C X).d (p+q) (p+q+1)
      (continuousTupleCup P hP p q a b) =
      continuousTupleCupAt P hP (p+1) q (p+q+1) (by omega)
        ((equivariantTupleComplex A X).d p (p+1) a) b +
      (-1 : ℤ)^p • continuousTupleCupAt P hP p (q+1) (p+q+1) (by omega)
        a ((equivariantTupleComplex B X).d q (q+1) b) := by
  apply Subtype.ext
  funext v
  let F : Fin (p+2) → C := fun i => (-1 : ℤ)^i.val •
    P (a.val ((v ∘ cupFront (p+1) q (p+q+1) (by omega)) ∘ i.succAbove))
      (b.val (v ∘ cupBack (p+1) q (p+q+1) (by omega)))
  let J : Fin (q+2) → C := fun j => (-1 : ℤ)^(p+j.val) •
    P (a.val (v ∘ cupFront p (q+1) (p+q+1) (by omega)))
      (b.val ((v ∘ cupBack p (q+1) (p+q+1) (by omega)) ∘ j.succAbove))
  let L : Fin (p+q+2) → C := fun i => (-1 : ℤ)^i.val •
    P (a.val ((v ∘ i.succAbove) ∘ cupFront p q (p+q) rfl))
      (b.val ((v ∘ i.succAbove) ∘ cupBack p q (p+q) rfl))
  have hlow (i : Fin (p+1)) : L ⟨i.val,by omega⟩ = F i.castSucc := by
    have ha : (v ∘ (⟨i.val,by omega⟩ : Fin (p+q+2)).succAbove) ∘
        cupFront p q (p+q) rfl =
        (v ∘ cupFront (p+1) q (p+q+1) (by omega)) ∘ i.castSucc.succAbove := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [deleteVal,cupFront,Fin.val_castSucc]
    have hb : (v ∘ (⟨i.val,by omega⟩ : Fin (p+q+2)).succAbove) ∘
        cupBack p q (p+q) rfl = v ∘ cupBack (p+1) q (p+q+1) (by omega) := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [Function.comp_apply,deleteVal,cupBack]
      split <;> omega
    simp only [L,F,ha,hb,Fin.val_castSucc]
  have hhigh (j : Fin (q+1)) : L ⟨p+1+j.val,by omega⟩ = J j.succ := by
    have ha : (v ∘ (⟨p+1+j.val,by omega⟩ : Fin (p+q+2)).succAbove) ∘
        cupFront p q (p+q) rfl = v ∘ cupFront p (q+1) (p+q+1) (by omega) := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [Function.comp_apply,deleteVal,cupFront]
      split <;> omega
    have hb : (v ∘ (⟨p+1+j.val,by omega⟩ : Fin (p+q+2)).succAbove) ∘
        cupBack p q (p+q) rfl =
        (v ∘ cupBack p (q+1) (p+q+1) (by omega)) ∘ j.succ.succAbove := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [Function.comp_apply,deleteVal,cupBack,Fin.val_succ]
      split <;> split <;> omega
    have hsign : p+1+j.val = p+(j.succ).val := by simp; omega
    dsimp only [L,J]
    rw [ha,hb,hsign]
  have hcancel : F (Fin.last (p+1)) + J 0 = 0 := by
    have ha : (v ∘ cupFront (p+1) q (p+q+1) (by omega)) ∘
        (Fin.last (p+1)).succAbove = v ∘ cupFront p (q+1) (p+q+1) (by omega) := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [Function.comp_apply,deleteVal,cupFront,Fin.val_last]
      split <;> omega
    have hb : (v ∘ cupBack p (q+1) (p+q+1) (by omega)) ∘
        (0 : Fin (q+2)).succAbove = v ∘ cupBack (p+1) q (p+q+1) (by omega) := by
      funext t
      apply congrArg v
      apply Fin.ext
      simp only [Function.comp_apply,Fin.succAbove_zero,cupBack,Fin.val_succ]
      omega
    simp only [F,J,ha,hb,Fin.val_last,Fin.val_zero,Nat.add_zero,pow_succ]
    simp
  have hsum : (∑ i, L i) = (∑ i, F i) + ∑ j, J j := by
    rw [sumSplit (r := p+1) (s := q+1) (by omega) L,
      Fin.sum_univ_castSucc F,Fin.sum_univ_succ J]
    simp only [hlow,hhigh]
    abel_nf
    rw [hcancel,add_zero]
  have hL : ((equivariantTupleComplex C X).d (p+q) (p+q+1)
      (continuousTupleCup P hP p q a b)).val v = ∑ i,L i := by
    rw [equivariantTupleComplex_d_apply]
    rfl
  have hF : (continuousTupleCupAt P hP (p+1) q (p+q+1) (by omega)
        ((equivariantTupleComplex A X).d p (p+1) a) b).val v = ∑ i,F i := by
    change P (((equivariantTupleComplex A X).d p (p+1) a).val
      (v ∘ cupFront (p+1) q (p+q+1) (by omega)))
        (b.val (v ∘ cupBack (p+1) q (p+q+1) (by omega))) = _
    rw [equivariantTupleComplex_d_apply,map_sum]
    simp only [F,LinearMap.sum_apply,map_zsmul,LinearMap.smul_apply]
  have hJ : (-1 : ℤ)^p • (continuousTupleCupAt P hP p (q+1) (p+q+1) (by omega)
        a ((equivariantTupleComplex B X).d q (q+1) b)).val v = ∑ j,J j := by
    change (-1 : ℤ)^p • P (a.val (v ∘ cupFront p (q+1) (p+q+1) (by omega)))
      (((equivariantTupleComplex B X).d q (q+1) b).val
        (v ∘ cupBack p (q+1) (p+q+1) (by omega))) = _
    rw [equivariantTupleComplex_d_apply,map_sum,Finset.smul_sum]
    simp only [J,map_zsmul,smul_smul,← pow_add]
  change _ = (continuousTupleCupAt P hP (p+1) q (p+q+1) (by omega)
        ((equivariantTupleComplex A X).d p (p+1) a) b).val v +
      (-1 : ℤ)^p • (continuousTupleCupAt P hP p (q+1) (p+q+1) (by omega)
        a ((equivariantTupleComplex B X).d q (q+1) b)).val v
  rw [hL,hF,hJ,hsum]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
