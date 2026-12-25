module

public import TruthMines.Results.UnitLengths.Cycle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Algebra.Rat

/-!
# Translates of any nonempty proper subset detect a centered vector

The regular representation of a prime cycle has irreducible augmentation
submodule over the rationals. We use Bézout directly on the shift.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Polynomial MulAction

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ V]

private def shift : Module.End ℚ (ZMod p → V) where
  toFun f x := f (x+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow (n : ℕ) (f : ZMod p → V) (x : ZMod p) :
    (shift^n) f x = f (x+n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (shift^n) f (x+1) = _
    rw [ih,Nat.cast_succ,add_right_comm,add_assoc]

private lemma shift_sum (f : ZMod p → V) (hf : ∑ x, f x = 0) :
    (aeval shift (cyclotomic p ℚ)) f = 0 := by
  funext x
  rw [cyclotomic_prime,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  simp only [map_pow,aeval_X,shift_pow,Pi.zero_apply]
  refine Eq.trans ?_ ((Equiv.sum_comp (Equiv.addLeft x) f).trans hf)
  apply Finset.sum_bij' (fun (i : ℕ) _ => (i : ZMod p)) (fun a _ => a.val)
  · intros; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr a.val_lt
  · intro i hi; rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  · intro a _; exact ZMod.natCast_zmod_val a
  · intros; rfl

lemma cycle_detects (f : ZMod p → V) (hf : ∑ x, f x = 0)
    (S : Finset (ZMod p)) (hS : S.Nonempty) (h0 : 0 ∉ S)
    (hs : ∀ x, ∑ s ∈ S, f (x+s) = 0) : f = 0 := by
  let Q : ℚ[X] := ∑ s ∈ S, X ^ (s.val-1)
  have hn : Q ≠ 0 := by
    intro he
    have hc := congrArg (eval 1) he
    simp [Q,eval_finsetSum,hS.card_pos.ne'] at hc
  have hd : Q.natDegree ≤ p-2 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    rw [natDegree_X_pow]
    have := i.val_lt
    omega
  have hc : IsCoprime (cyclotomic p ℚ) Q := by
    apply (cyclotomic.irreducible_rat hp.out.pos).coprime_iff_not_dvd.mpr
    intro hdv
    have := natDegree_le_of_dvd hdv hn
    rw [natDegree_cyclotomic,Nat.totient_prime hp.out] at this
    have := hp.out.two_le
    omega
  have hQ : (aeval shift Q) f = 0 := by
    funext x
    unfold Q
    rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun s h => ?_) (hs (x-1))
    have hpos : 1 ≤ s.val := ZMod.val_pos.mpr (fun he => h0 (he ▸ h))
    rw [map_pow,aeval_X,shift_pow,Nat.cast_sub hpos,ZMod.natCast_zmod_val,Nat.cast_one,
      ← add_sub_assoc,sub_add_eq_add_sub]
  obtain ⟨A,B,h⟩ := hc
  have he := congrArg (fun r : ℚ[X] => (aeval shift r) f) h
  simpa only [map_add,map_one,map_mul,LinearMap.add_apply,Module.End.mul_apply,
    shift_sum f hf,hQ,map_zero,add_zero,Module.End.one_apply] using he.symm

theorem subset_detects (G : Type*) [Group G] {U : Type*} [Fintype U]
    [MulAction G U] [IsPretransitive G U] (hU : Fintype.card U = p)
    (f : U → V) (hf : ∑ x, f x = 0) (S : Finset U)
    (hS : S.Nonempty) (x : U) (hx : x ∉ S)
    (hs : ∀ g : G, ∑ s ∈ S, f (g • s) = 0) : f = 0 := by
  classical
  obtain ⟨e,he,ht⟩ := coordinates G hU x
  suffices f ∘ e = 0 by
    ext a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact congrFun this b
  apply cycle_detects (f ∘ e) ((e.sum_comp f).trans hf) (S.image e.symm)
    (hS.image _)
  · simpa [Finset.mem_image,Equiv.symm_apply_eq,he]
  · intro a
    obtain ⟨g,hg⟩ := ht a
    rw [Finset.sum_image e.symm.injective.injOn]
    simpa only [Function.comp_apply,← hg,Equiv.apply_symm_apply] using hs g

end TruthMines.Results.UnitLengths
