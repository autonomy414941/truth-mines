module

public import TruthMines.Results.AngularFrobenius.Clearing

/-! # An algebraic equation by counting monomials -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open Finset Module

namespace Elim

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {a b n : ℕ} {x u z : A} {y : Fin b → A} {q m : ℕ}

def bound (b q m : ℕ) : ℕ := (m+3)^2 * (q+1)^b + 1

def layer (c : Fin n × Fin n → ℂ) (x u : A) : A :=
  ∑ i, c i • (x ^ i.1.val * u ^ i.2.val)

private theorem strict_bound (hn : n = bound b q m) :
    ((m+2)*n+1) * (((m+2)*n+1) * (q+1)^b) < n * (n * n) := by
  have hp : 0 < n := by rw [hn]; unfold bound; omega
  calc
    _ ≤ ((m+3)*n) * (((m+3)*n) * (q+1)^b) := by
      have h : (m+2)*n+1 ≤ (m+3)*n := by linarith
      gcongr
    _ = ((m+3)^2 * (q+1)^b) * (n*n) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (show (m+3)^2 * (q+1)^b < n by
      rw [hn]; exact Nat.lt_succ_self _) (by positivity)

theorem equation_exists (hz : Step x u y q m z) (hn : n = bound b q m) :
    ∃ c : Fin n → (Fin n × Fin n → ℂ), (∃ k, c k ≠ 0) ∧
      (∑ k, layer (c k) x u * z ^ k.val) = 0 := by
  let v := fun i : Fin n × Fin n × Fin n =>
    x ^ i.2.1.val * u ^ i.2.2.val * z ^ i.1.val
  let r := (m+2)*n
  have hv : Submodule.span ℂ (Set.range v) ≤ block x u y q r := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨k,i,j⟩,rfl⟩
    have hstep := (((Step.X x u y q).pow i.val).mul
      ((Step.U x u y q).pow j.val)).mul (hz.pow k.val)
    have hle : i.val*1 + j.val*1 + k.val*m ≤ r := by
      have h := Nat.mul_le_mul_right m k.isLt.le
      unfold r
      nlinarith [i.isLt, j.isLt]
    simpa [v] using (hstep.grow hle) 0 _ (one_mem x u y q 0)
  have hi : ¬ LinearIndependent ℂ v := by
    intro hi
    have : Module.Finite ℂ (block x u y q r) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range _)
    have hh := (Submodule.finrank_mono hv).trans
      (finrank_range_le_card (R := ℂ) (term x u y q r))
    rw [finrank_span_eq_card hi] at hh
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hh
    exact (strict_bound hn).not_ge hh
  obtain ⟨g, hg, ⟨k,i⟩, hk⟩ := Fintype.not_linearIndependent_iff.mp hi
  refine ⟨fun k i => g (k,i), ⟨k, fun he => hk (congrFun he i)⟩, ?_⟩
  rw [Fintype.sum_prod_type] at hg
  simpa only [layer, Finset.sum_mul, smul_mul_assoc, v] using hg

theorem stripped (hz : Step x u y q m z) (hn : n = bound b q m) :
    ∃ (c : Fin n × Fin n → ℂ) (k : ℕ) (a : A),
      c ≠ 0 ∧ z^k * (layer c x u + z*a) = 0 := by
  classical
  obtain ⟨c, ⟨j,hj⟩, he⟩ := equation_exists hz hn
  let S := univ.filter (fun i => c i ≠ 0)
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let k := S.min' hS
  have hk : k ∈ S := min'_mem S hS
  let v := fun i : Fin n => layer (c i) x u * z^i.val
  let t := fun i : Fin n => layer (c i) x u * z^(i.val - (k.val+1))
  refine ⟨c k, k.val, ∑ i ∈ univ.erase k, t i, (mem_filter.mp hk).2, ?_⟩
  change ∑ i, v i = 0 at he
  rw [← add_sum_erase _ _ (mem_univ k)] at he
  rw [mul_add, mul_comm (z^k.val) (layer ..), ← mul_assoc (z^k.val) z,
    ← pow_succ, Finset.mul_sum]
  apply Eq.trans _ he
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : c i = 0
  · simp [t, v, hc, layer]
  have hki : k < i := lt_of_le_of_ne (min'_le S i (mem_filter.mpr ⟨mem_univ _,hc⟩))
    (mem_erase.mp hi).1.symm
  unfold t v
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (show k.val + 1 ≤ i.val from hki)]

end Elim

end TruthMines.Results.AngularFrobenius
