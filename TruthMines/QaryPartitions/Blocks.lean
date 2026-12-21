module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# One-symbol changes over a finite field

Use one column per projective point and a zero column to allow a
change that preserves the syndrome. As in the binary construction,
combine groups of symbols using the lines of a plane over an unrelated
prime field. The labels can subsequently be mapped onto any smaller set.
-/

@[expose] public section

namespace TruthMines.HypercubePartitions.Qary

open Finset Function
open scoped LinearAlgebra.Projectivization
noncomputable section

variable {A I J W G L : Type}

def Flexible (A I L : Type) [DecidableEq I] : Prop :=
  ∃ g : (I → A) → L, ∀ x l, ∃ i a, a ≠ x i ∧ g (update x i a) = l

theorem Flexible.reduce [DecidableEq I] [Fintype L] [Fintype G] [Nonempty G]
    (flex : Flexible A I L) (size : Fintype.card G ≤ Fintype.card L) : Flexible A I G := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨g,hg⟩ := flex
  refine ⟨invFun e ∘ g,fun x c => ?_⟩
  obtain ⟨i,a,h,hi⟩ := hg x (e c)
  exact ⟨i,a,h,by rw [Function.comp_apply,hi,leftInverse_invFun e.injective c]⟩

private theorem sum_change [Fintype I] [AddCommMonoid G] (i : I)
    (f g : I → G) (a : G) (hi : f i = g i + a) (rest : ∀ k, k ≠ i → f k = g k) :
    ∑ k, f k = ∑ k, g k + a := by
  classical
  rw [← sum_erase_add univ f (mem_univ i), ← sum_erase_add univ g (mem_univ i), hi,
    add_assoc]
  exact congrArg (· + (g i + a)) (sum_congr rfl fun k hk => rest k (mem_erase.mp hk).1)

def blockSum [Fintype J] [AddCommMonoid G] (e : J × I ↪ W)
    (f : J → (I → A) → G) (x : W → A) : G :=
  ∑ j, f j (fun i => x (e (j,i)))

theorem block_change [Fintype J] [AddCommMonoid G] [DecidableEq I] [DecidableEq W]
    (e : J × I ↪ W) (f : J → (I → A) → G) (x : W → A) (j : J) (i : I) (a : A) (v : G)
    (h : let y := fun k => x (e (j,k))
         f j (update y i a) = f j y + v) :
    blockSum e f (update x (e (j,i)) a) = blockSum e f x + v := by
  refine sum_change j _ _ _ ?_ ?_
  · dsimp only at h
    rw [← h]
    congr 1
    funext k
    simp only [update_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
  · intro l hl
    simp [hl]

private theorem syndrome (A : Type) [Field A] [Fintype A] (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      Fintype.card I * (Fintype.card A - 1) = Fintype.card A^k + (Fintype.card A-2) ∧
      Flexible A I (Fin k → A) := by
  classical
  let V := Fin k → A
  let P := ℙ A V
  let _ : Fintype P := Fintype.ofFinite P
  let u : Option P → V := fun i => i.elim 0 Projectivization.rep
  let g (x : Option P → A) : V := ∑ i, x i • u i
  have move (v : V) : ∃ (i : Option P) (a : A), a ≠ 0 ∧ a • u i = v := by
    by_cases h : v = 0
    · exact ⟨none,1,one_ne_zero,by simp [u,h]⟩
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep A v h
    refine ⟨some (Projectivization.mk A v h),↑a⁻¹,a⁻¹.ne_zero,?_⟩
    change a⁻¹ • (Projectivization.mk A v h).rep = v
    rw [←ha,inv_smul_smul]
  refine ⟨Option P,inferInstance,inferInstance,?_,g,fun x c => ?_⟩
  · have size := Projectivization.card' A V
    simp only [Nat.card_eq_fintype_card,V,Fintype.card_fun,Fintype.card_fin] at size
    have qa : 1 < Fintype.card A := Fintype.one_lt_card
    rw [Fintype.card_option,add_mul,one_mul]
    unfold P V
    omega
  · obtain ⟨i,a,ha,eq⟩ := move (c-g x)
    refine ⟨i,x i+a,by simpa using ha,?_⟩
    have t : g (update x i (x i+a)) = g x + (c-g x) := by
      refine sum_change i _ _ _ ?_ (fun j hj => by simp [hj])
      simp [add_smul,eq]
    simpa using t

private def ray {F : Type} [Field F] : Option F → F → F × F
  | none, t => (0, t)
  | some s, t => (t, t*s)

private theorem plane {F : Type} [Field F] (u : F × F) :
    ∃ j : Option F, ∃ t, ray j t = u := by
  obtain ⟨a,b⟩ := u
  by_cases ha : a = 0
  · exact ⟨none, b, by simp [ray, ha]⟩
  · exact ⟨some (b/a), a, by simp [ray, mul_div_cancel₀ _ ha]⟩

private theorem plane_blocks {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup L] [DecidableEq I] (h : Flexible A I (F × L)) :
    Flexible A (Option F × I) ((F × F) × L) := by
  obtain ⟨g, hg⟩ := h
  let f (j : Option F) (x : I → A) := (ray j (g x).1, (g x).2)
  let c := blockSum (Function.Embedding.refl _) f
  refine ⟨c, fun x z => ?_⟩
  obtain ⟨j, t, ht⟩ := plane (z - c x).1
  let y : I → A := fun i => x (j,i)
  obtain ⟨i,a,ha,hi⟩ := hg y (g y + (t, (z - c x).2))
  refine ⟨(j,i),a,ha,?_⟩
  suffices c (update x (j,i) a) = c x + (z - c x) by simpa using this
  apply block_change (Function.Embedding.refl _) f x j i a
  change f j (update y i a) = f j y + (z - c x)
  apply Prod.ext
  · change ray j (g (update y i a)).1 = ray j (g y).1 + (z - c x).1
    rw [hi, ← ht]
    cases j <;> simp [ray, add_mul]
  · change (g (update y i a)).2 = (g y).2 + (z - c x).2
    rw [hi]
    rfl

theorem flexible_block (A : Type) [Field A] [Fintype A]
    {p k l : ℕ} (hp : p.Prime) (hl : 0 < l) (h : p*l ≤ Fintype.card A^k)
    [Fintype L] [Nonempty L] (size : Fintype.card L ≤ p^2*l) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
      Fintype.card I * (Fintype.card A-1) = (p+1)*(Fintype.card A^k+(Fintype.card A-2)) ∧
      Flexible A I L := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero l := ⟨hl.ne'⟩
  obtain ⟨J,jf,jd,card,flex⟩ := syndrome A k
  have pair : Flexible A J (ZMod p × ZMod l) := flex.reduce (by simpa [ZMod.card])
  refine ⟨Option (ZMod p) × J, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Fintype.card_prod,Fintype.card_option,ZMod.card,mul_assoc,card]
  · exact (plane_blocks pair).reduce (by simpa [ZMod.card, sq] using size)

end
end TruthMines.HypercubePartitions.Qary
