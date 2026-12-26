module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-! # A finite Euler product majorant with a prime-power cutoff -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Finset ArithmeticFunction

def primesTo (N : ℕ) : Finset ℕ := (Icc 1 N).filter Nat.Prime

def primeBox (N : ℕ) : Finset (ℕ × ℕ) :=
  (primesTo N ×ˢ Icc 1 N).filter fun i => i.1 ^ i.2 ≤ N

theorem mem_primeBox {N p k : ℕ} :
    (p,k) ∈ primeBox N ↔ p.Prime ∧ 1 ≤ k ∧ p ^ k ≤ N := by
  simp only [primeBox, primesTo, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_,hp⟩,hk,_⟩,h⟩
    exact ⟨hp,hk,h⟩
  · rintro ⟨hp,hk,h⟩
    have h₁ : p ≤ p ^ k := Nat.le_self_pow (by omega) _
    have h₂ : k < p ^ k := Nat.lt_pow_self hp.one_lt
    exact ⟨⟨⟨⟨hp.pos,h₁.trans h⟩,hp⟩,hk,h₂.le.trans h⟩,h⟩

private theorem factor_subset {N n : ℕ} (hn : n ∈ Icc 1 N) :
    n.factorization.support ⊆ primesTo N := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  obtain ⟨h,dvd,_⟩ := Nat.mem_primeFactors.mp (by simpa using hp : p ∈ n.primeFactors)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos,(Nat.le_of_dvd ha dvd).trans hb⟩,h⟩

theorem finite_euler {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (h0 : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) ≤ Real.exp (∑ i ∈ primeBox N, f (i.1 ^ i.2)) := by
  classical
  let P := primesTo N
  let K := fun p : ℕ => (Icc 1 N).filter fun k => p ^ k ≤ N
  let t := fun p => insert 0 (K p)
  let u : ℕ → ((p : ℕ) → p ∈ P → ℕ) := fun n p _ => n.factorization p
  have hu : (Icc 1 N).image u ⊆ P.pi t := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    have hh : n ≠ 0 := by omega
    refine mem_pi.mpr fun p hp => ?_
    have h : p.Prime := (mem_filter.mp hp).2
    rcases eq_or_ne (n.factorization p) 0 with hb' | hb'
    · exact mem_insert.mpr (.inl hb')
    exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb', (Nat.factorization_lt p hh).le.trans hb⟩,
        (Nat.le_of_dvd ha ((h.pow_dvd_iff_le_factorization hh).mpr le_rfl)).trans hb⟩))
  have hinj : Set.InjOn u ↑(Icc 1 N) := by
    intro n hn m hm he
    have h1 := (mem_Icc.mp hn).1
    have h2 := (mem_Icc.mp hm).1
    apply Nat.factorization_inj (show n ≠ 0 by omega) (show m ≠ 0 by omega)
    ext p
    by_cases hp : p ∈ P
    · exact congrFun (congrFun he p) hp
    have hz (i : ℕ) (hi : i ∈ Icc 1 N) : i.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hp (factor_subset hi h))
    rw [hz _ hn, hz _ hm]
  let term := fun x : (p : ℕ) → p ∈ P → ℕ => ∏ p ∈ P.attach, f (p.val ^ x p.val p.property)
  have he (n : ℕ) (hn : n ∈ Icc 1 N) : f n = term (u n) := by
    have h1 := (mem_Icc.mp hn).1
    change f n = ∏ p ∈ P.attach, f (p.val ^ n.factorization p.val)
    rw [prod_attach P (fun p => f (p ^ n.factorization p))]
    rw [hf.multiplicative_factorization f (show n ≠ 0 by omega), Finsupp.prod]
    apply prod_subset (factor_subset hn)
    intro p _ hp
    rw [Finsupp.notMem_support_iff.mp hp, pow_zero, hf.1]
  have hk (p : ℕ) : (∑ k ∈ t p, f (p ^ k)) ≤ Real.exp (∑ k ∈ K p, f (p ^ k)) := by
    have hn : 0 ∉ K p := by simp [K]
    rw [show t p = insert 0 (K p) from rfl, sum_insert hn, pow_zero, hf.1, add_comm]
    exact Real.add_one_le_exp _
  calc
    _ = ∑ x ∈ (Icc 1 N).image u, term x := by
      rw [sum_image hinj]; exact sum_congr rfl he
    _ ≤ ∑ x ∈ P.pi t, term x := sum_le_sum_of_subset_of_nonneg hu fun x _ _ =>
      prod_nonneg fun p _ => h0 _
    _ = ∏ p ∈ P, ∑ k ∈ t p, f (p ^ k) := by
      rw [prod_sum P t (fun p k => f (p ^ k))]
    _ ≤ ∏ p ∈ P, Real.exp (∑ k ∈ K p, f (p ^ k)) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => h0 _) fun p _ => hk p
    _ = _ := by
      rw [← Real.exp_sum, primeBox, sum_filter, sum_product]
      simp only [K, sum_filter, P]

end TruthMines.Results.HybridDensity.LogFree
