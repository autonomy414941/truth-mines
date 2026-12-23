module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.LaurentLines
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination

/-!
# Adjacent Weyl relations and spherical Euler factors
-/

@[expose] public section

open Set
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
  simpa [rootFactor,div_eq_mul_inv] using
    lines_sub (lines_const 1) (lines_mul (lines_const c)
      (lines_mul (lines_coord p.1 1) (lines_coord p.2 (-1))))

theorem denominator_lines (c : ℂ) : HasLaurentLines (denominator (n := n) c) :=
  lines_prod _ _ fun p _ => rootFactor_lines c p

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

private def pairPerm (w : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  (w p.1,w p.2)

private theorem pairPerm_swap_mem_erase {i j : Fin n} (hij : i.val+1 = j.val)
    {p : Fin n × Fin n} (hp : p ∈ (positiveRootPairs n).erase (i,j)) :
    pairPerm (Equiv.swap i j) p ∈ (positiveRootPairs n).erase (i,j) := by
  obtain ⟨a,b⟩ := p
  simp only [Finset.mem_erase,mem_positiveRootPairs,pairPerm] at hp ⊢
  obtain ⟨hne,hab⟩ := hp
  have hj : i < j := show i.val < j.val by omega
  constructor
  · intro he
    have ha' : Equiv.swap i j a = i := congrArg Prod.fst he
    have hb' : Equiv.swap i j b = j := congrArg Prod.snd he
    have ha : a=j := by simpa using congrArg (Equiv.swap i j) ha'
    have hb : b=i := by simpa using congrArg (Equiv.swap i j) hb'
    exact (not_lt_of_ge hj.le) (ha ▸ hb ▸ hab)
  · have hh : ¬(a.val=i.val ∧ b.val=j.val) := fun he =>
      hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    have hab' : a.val < b.val := hab
    change (Equiv.swap i j a).val < (Equiv.swap i j b).val
    by_cases h1 : a=i <;> by_cases h2 : a=j <;> by_cases h3 : b=i <;> by_cases h4 : b=j <;>
      simp only [Equiv.swap_apply_def,h1,h2,h3,h4,hj.ne,hj.ne.symm,ite_true,ite_false] <;>
      simp only [Fin.ext_iff] at h1 h2 h3 h4 <;> omega

private theorem pairPerm_swap_involutive (i j : Fin n) :
    Function.Involutive (pairPerm (Equiv.swap i j)) := by
  rintro ⟨a,b⟩
  simp [pairPerm]

private theorem rootPart_eq_split (c : ℂ) (a : Fin n → ℂ) (i j : Fin n) (hij : i < j) :
    denominator c a = rootFactor c a (i,j) *
        ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  exact (Finset.mul_prod_erase _ _ (mem_positiveRootPairs.mpr hij)).symm

private theorem swapped_remaining_roots (c : ℂ) (a : Fin n → ℂ) (i j : Fin n)
    (hij : i.val+1 = j.val) :
    (∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c (a ∘ Equiv.swap i j) p) =
      ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  classical
  apply Finset.prod_bij (fun p _ => pairPerm (Equiv.swap i j) p)
  · intro p hp
    exact pairPerm_swap_mem_erase hij hp
  · intro p hp q hq h
    exact (pairPerm_swap_involutive i j).injective h
  · intro p hp
    exact ⟨pairPerm (Equiv.swap i j) p,pairPerm_swap_mem_erase hij hp,
      pairPerm_swap_involutive i j p⟩
  · intro p _
    rfl

private theorem infinite_punctured_unit_disk : {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}.Infinite := by
  have h : (Ioo (0:ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  refine (h.image Complex.ofReal_injective.injOn).mono ?_
  rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
  exact ⟨Complex.ofReal_ne_zero.mpr ht.ne',
    by simpa [Real.norm_eq_abs,abs_of_pos ht] using ht'⟩

private theorem simple_relation_of_unit_circle (c : ℂ) (F : (Fin n → ℂ) → ℂ)
    (hF : HasLaurentLines F) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ a : Fin n → ℂ, (∀ k, a k ≠ 0) → ‖a i / a j‖ < 1 →
      rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a := by
  let H (b : Fin n → ℂ) :=
    rootFactor c b (i,j) * F (b ∘ Equiv.swap i j) - rootFactor c b (j,i) * F b
  have hH : HasLaurentLines H := lines_sub (lines_mul (rootFactor_lines c (i,j)) (lines_perm hF _))
    (lines_mul (rootFactor_lines c (j,i)) hF)
  have ha0 (k : Fin n) : a k ≠ 0 := fun h => by simpa [h] using ha k
  have h := lines_zero_at hH a i infinite_punctured_unit_disk
    (by
      intro t ht
      change t ≠ 0 ∧ ‖t‖ < 1 at ht
      refine ⟨ht.1,sub_eq_zero.mpr (hf _ ?_ ?_)⟩
      · intro k
        by_cases hki : k=i
        · subst k; simpa only [Function.update_self] using ht.1
        · rw [Function.update_of_ne hki]; exact ha0 k
      · rw [Function.update_self,Function.update_of_ne hij.symm,norm_div,ha,div_one]
        exact ht.2) (ha0 i)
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
