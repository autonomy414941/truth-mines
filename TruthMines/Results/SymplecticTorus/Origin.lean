module

public import TruthMines.Results.SymplecticTorus.Reconstruction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {P : Type} {D : Blocks G P} {i j k : P}

namespace KummerCoordinates

lemma ext (Q : KummerCoordinates A D) (he : ∀ i, Q.q i x = Q.q i y) : x = y := by
  apply sub_eq_zero.mp
  exact Q.injective _ fun i => by rw [map_sub,he,sub_self]

lemma faithful (Q : KummerCoordinates A D) : Function.Injective D.σ := by
  intro a b h
  apply A.faithful
  ext x
  apply Q.ext
  intro i
  obtain ⟨j,rfl⟩ := (D.σ a).surjective i
  rw [Q.equivariant,h,Q.equivariant]

lemma swap [DecidableEq P] (Q : KummerCoordinates A D) (he : D.σ g = Equiv.swap i j) (x : V) (k : P) :
    Q.q k (A.move g x) = pairRow i j (Q.q i x - Q.q j x) k := by
  rw [move_apply,map_sub]
  have e (a : P) : Q.q (Equiv.swap i j a) (A.ρ g x) = Q.q a x := by
    rw [← he, Q.equivariant]
  by_cases hk : i = k
  · subst k
    have hh := e j
    rw [Equiv.swap_apply_right] at hh
    by_cases hij : i = j
    · subst j; simp [pairRow,hh]
    simp [pairRow,hh,Ne.symm hij]
  by_cases hj : j = k
  · subst k
    have hh := e i
    rw [Equiv.swap_apply_left] at hh
    simp [pairRow,hh,hk]
  have hh := e k
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm hj)] at hh
  simp [pairRow,hh,hk,hj]

lemma shift_fixed [DecidableEq P] (Q : KummerCoordinates A D) (he : D.σ g = Equiv.swap i j)
    (hx : A.act g x - x ∈ Λ) (heq : Q.q i y - Q.q j y = Q.q i x - Q.q j x) :
    A.act g y - y ∈ Λ := by
  have hm : A.move g y = A.move g x := by
    exact Q.ext fun k => by rw [Q.swap he,Q.swap he,heq]
  have d : A.act g y - y = A.act g x - x := by
    change A.ρ g y + A.b g - y = A.ρ g x + A.b g - x
    rw [move_rho A g y,move_rho A g x,hm]
    abel
  exact d.symm ▸ hx

/-- Subtracting the mean independently in each block realizes arbitrary
values up to a blockwise additive constant. -/
lemma differences (Q : KummerCoordinates A D) (f : P → V) (hf : ∀ i, f i ∈ Q.L) :
    ∃ c, ∀ i j, j ∈ D.block i → Q.q i c - Q.q j c = f i - f j := by
  let mean (i : P) := ((D.block i).card : ℝ)⁻¹ • ∑ j ∈ D.block i, f j
  have hm (i j) (hj : j ∈ D.block i) : mean j = mean i := by
    unfold mean
    rw [D.same _ _ hj]
  have hz (i) : ∑ j ∈ D.block i, (f j - mean j) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_congr (s₂ := D.block i) (g := fun _ => mean i)
      (f := mean) rfl (hm i),Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    have hn : ((D.block i).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i,D.self i⟩).ne'
    unfold mean
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul,sub_self]
  obtain ⟨c,hc⟩ := Q.onto (fun i => f i - mean i)
    (fun i => Q.L.sub_mem (hf _) (Q.L.smul_mem _ (Q.L.sum_mem (fun j _ => hf j)))) hz
  refine ⟨c,fun i j hj => ?_⟩
  rw [hc,hc,hm _ _ hj]
  abel

/-- Prescribe all differences from the chosen vertex in each block. -/
lemma prescribe (Q : KummerCoordinates A D) (v : P → V) :
    ∃ c, ∀ i, Q.q i c - Q.q (D.pivot i) c = Q.q i (v i) - Q.q (D.pivot i) (v i) := by
  let f (i : P) := Q.q i (v i) - Q.q (D.pivot i) (v i)
  have hf (i) : f i ∈ Q.L := Q.L.sub_mem (Q.target _ _) (Q.target _ _)
  obtain ⟨c,hc⟩ := Q.differences f hf
  refine ⟨c,fun i => ?_⟩
  have he : f (D.pivot i) = 0 := by
    unfold f
    rw [Blocks.pivot_eq (D.pivot_mem i),sub_self]
  rw [hc _ _ (D.pivot_mem i),he,sub_zero]

end KummerCoordinates

end TruthMines.Results.SymplecticTorus.Action
