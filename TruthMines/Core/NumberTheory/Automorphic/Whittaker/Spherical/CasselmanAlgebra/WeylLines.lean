module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.LaurentLines
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleRoots
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootLevels

/-! # Weyl Lines -/

@[expose] public section

open Set
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (puncturedDisk_infinite RationalOn)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

variable {n : ℕ}

theorem mem_positiveRootPairs {p : Fin n × Fin n} : p ∈ positiveRootPairs n ↔ p.1 < p.2 := by
  simp [positiveRootPairs]

def rootFactor (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n) : ℂ :=
  1 - c * (a p.1 / a p.2)

def denominator (c : ℂ) (a : Fin n → ℂ) : ℂ :=
  ∏ p ∈ positiveRootPairs n, rootFactor c a p

theorem rootFactor_lines (c : ℂ) (p : Fin n × Fin n) :
    HasLaurentLines (fun a => rootFactor c a p) := by
  intro a j
  simpa [rootFactor, div_eq_mul_inv, sub_eq_add_neg] using
    (RationalOn.const 1).add ((RationalOn.const (-c)).mul
      ((lines_coord p.1 1 a j).mul (lines_coord p.2 (-1) a j)))

theorem denominator_lines (c : ℂ) : HasLaurentLines (denominator (n := n) c) :=
  fun a j => RationalOn.finset_prod _ _ fun p _ => rootFactor_lines c p a j

private theorem rootFactor_ne_zero (c : ℂ) (hc : ‖c‖ < 1)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) (p : Fin n × Fin n) :
    rootFactor c a p ≠ 0 := by
  unfold rootFactor
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg norm h
  rw [norm_one,norm_mul,norm_div,ha,ha,div_one,mul_one] at hn
  exact (ne_of_gt hc) hn

theorem denominator_ne_zero (c : ℂ) (hc : ‖c‖ < 1)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) : denominator c a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => rootFactor_ne_zero c hc a ha p)

private theorem rootPart_eq_split (c : ℂ) (a : Fin n → ℂ) (i j : Fin n) (hij : i < j) :
    denominator c a = rootFactor c a (i,j) *
        ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  exact (Finset.mul_prod_erase _ _ (mem_positiveRootPairs.mpr hij)).symm

private theorem swapped_remaining_roots (c : ℂ) (a : Fin n → ℂ) (i j : Fin n)
    (hij : i.val+1 = j.val) :
    (∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c (a ∘ Equiv.swap i j) p) =
      ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  let t := Equiv.swap i j
  let e := Equiv.prodCongr t t
  exact Finset.prod_equiv e (fun p => (Intertwining.swapPair_mem_erase hij p).symm)
    (fun _ _ => rfl)

private theorem simple_relation_of_unit_circle (c : ℂ) (F : (Fin n → ℂ) → ℂ)
    (hF : HasLaurentLines F) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ a : Fin n → ℂ, (∀ k, a k ≠ 0) → ‖a i / a j‖ < 1 →
      rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a := by
  let H (b : Fin n → ℂ) :=
    rootFactor c b (i,j) * F (b ∘ Equiv.swap i j) - rootFactor c b (j,i) * F b
  have hH : HasLaurentLines H := by
    intro b k
    simpa only [H, sub_eq_add_neg, neg_one_mul] using
      ((rootFactor_lines c (i,j) b k).mul (lines_perm hF (Equiv.swap i j) b k)).add
        ((RationalOn.const (-1)).mul ((rootFactor_lines c (j,i) b k).mul (hF b k)))
  have ha0 (k : Fin n) : a k ≠ 0 := fun h => by simpa [h] using ha k
  have h := (hH a i).unique_from (RationalOn.const 0) (puncturedDisk_infinite 1 zero_lt_one)
    (by intro t ht; exact ht.1) (by
      intro t ht
      change t ≠ 0 ∧ ‖t‖ < 1 at ht
      refine sub_eq_zero.mpr (hf _ ?_ ?_)
      · intro k
        by_cases hki : k=i
        · subst k; simpa only [Function.update_self] using ht.1
        · rw [Function.update_of_ne hki]; exact ha0 k
      · rw [Function.update_self,Function.update_of_ne hij.symm,norm_div,ha,div_one]
        exact ht.2) (a i) (ha0 i)
  exact sub_eq_zero.mp (by simpa only [Function.update_eq_self] using h)

theorem quotient_invariant_of_simple (c : ℂ) (hc : ‖c‖ < 1) (F : (Fin n → ℂ) → ℂ)
    (hF : HasLaurentLines F)
    (hf : ∀ (a : Fin n → ℂ) (i j : Fin n), i.val+1 = j.val →
      (∀ k, a k ≠ 0) → ‖a i / a j‖ < 1 →
      rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a)
    (w : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    F (a ∘ w) / denominator c (a ∘ w) = F a / denominator c a := by
  let H : Submonoid (Equiv.Perm (Fin n)) := {
    carrier := {w | ∀ a : Fin n → ℂ, (∀ i, ‖a i‖ = 1) →
      F (a ∘ w) / denominator c (a ∘ w) = F a / denominator c a}
    one_mem' := fun _ _ => rfl
    mul_mem' := by
      intro u v hu hv a ha
      exact (hv (a ∘ u) (fun x => ha (u x))).trans (hu a ha) }
  have hs (i j : Fin n) (h : i.val+1 = j.val) : Equiv.swap i j ∈ H := by
    intro a ha
    have hlt : i < j := show i.val < j.val by omega
    have he := simple_relation_of_unit_circle c F hF i j hlt.ne (fun b hb hr => hf b i j h hb hr) a ha
    apply (div_eq_div_iff (denominator_ne_zero c hc _ (fun k => ha _))
      (denominator_ne_zero c hc a ha)).mpr
    change F (a ∘ Equiv.swap i j) * denominator c a =
      F a * denominator c (a ∘ Equiv.swap i j)
    rw [rootPart_eq_split c a i j hlt,rootPart_eq_split c (a ∘ Equiv.swap i j) i j hlt,
      swapped_remaining_roots c a i j h]
    have hfac : rootFactor c (a ∘ Equiv.swap i j) (i,j) = rootFactor c a (j,i) := by
      simp [rootFactor]
    rw [hfac]
    linear_combination
      (∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p) * he
  have hall : w ∈ H := by
    cases n with
    | zero =>
      have h : w = 1 := Subsingleton.elim _ _
      simpa only [h] using H.one_mem
    | succ m =>
      have hH : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤ H := by
        apply Submonoid.closure_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hs i.castSucc i.succ rfl
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hH
      exact hH (Submonoid.mem_top w)
  exact hall a ha

end CasselmanAlgebra
