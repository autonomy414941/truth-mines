module

public import TruthMines.Core.NumberTheory.PadicHodge.DividedPowerCompletion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expanding in topological generators

Finite generation of elements modulo a principal ideal lifts to convergent
expansions with coefficients tending to zero in the complete coefficient
ring. No linear independence of the generators is needed.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter

variable {R S : Type*} [CommRing R] [CommRing S]
  (q : R) [IsAdicComplete (span {q}) R] (f : R →+* S) (g : ℕ → S)

/-- An algebra with countably many specified generators as a module modulo q
admits restricted expansions in these generators over the complete
coefficient ring. -/
theorem exists_adic_expansion_of_finite_mod
    (hgen : ∀ x : S, ∃ N : ℕ, ∃ c : ℕ → R, ∃ r : S,
      x = (∑ j ∈ range N, f (c j)*g j) + f q*r) (x : S) :
    ∃ a : ℕ → R, IsAdicNull (span {q}) a ∧
      HasAdicSum (span {f q}) (fun j => f (a j)*g j) x := by
  classical
  choose N c r h using hgen
  let d (k j : ℕ) : R := if j < N (r^[k] x) then c (r^[k] x) j else 0
  let s (m j : ℕ) := ∑ k ∈ range m, q^k*d k j
  have hn (j : ℕ) : IsAdicNull (span {q}) fun k => q^k*d k j :=
    IsAdicNull.of_forall_mem_pow fun k => mem_span_singleton_pow.mpr
      (dvd_mul_right _ _)
  choose a ha using fun j => (hn j).exists_hasAdicSum
  have happ (m j : ℕ) : a j - s m j ∈ span {q}^m := by
    exact (ha j).sub_sum_range_mem fun k hk =>
      mem_span_singleton_pow.mpr ((pow_dvd_pow q hk).mul_right _)
  let B (m : ℕ) := (range m).sup fun k => N (r^[k] x)
  have hB (m k : ℕ) (hk : k < m) : N (r^[k] x) ≤ B m :=
    le_sup (f := fun k => N (r^[k] x)) (mem_range.mpr hk)
  have hD (m j : ℕ) (hj : B m ≤ j) : s m j = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [d,not_lt_of_ge ((hB m k (mem_range.mp hk)).trans hj)]
  refine ⟨a, fun m => (eventually_ge_atTop (B m)).mono fun j hj => ?_, ?_⟩
  · simpa [hD m j hj] using happ m j
  have hs (m : ℕ) :
      x = (∑ k ∈ range m, (f q)^k * (∑ j ∈ range (N (r^[k] x)), f (c (r^[k] x) j)*g j)) +
        (f q)^m*r^[m] x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Function.iterate_succ_apply',pow_succ]
      calc x = _ := ih
        _ = _ := by nth_rw 1 [h (r^[m] x)]; ring
  intro m
  filter_upwards [eventually_ge_atTop (B m)] with n hn'
  have hsum (k : ℕ) (hk : k < m) :
      (∑ j ∈ range n, f (d k j)*g j) =
        ∑ j ∈ range (N (r^[k] x)), f (c (r^[k] x) j)*g j := by
    have hN := (hB m k hk).trans hn'
    rw [← sum_range_add_sum_Ico _ hN]
    have ht : ∑ j ∈ Ico (N (r^[k] x)) n, f (d k j)*g j = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [d,not_lt_of_ge (mem_Ico.mp hj).1]
    rw [ht,add_zero]
    exact sum_congr rfl fun j hj => by simp [d,mem_range.mp hj]
  have hswap : (∑ j ∈ range n, f (s m j)*g j) =
      ∑ k ∈ range m, (f q)^k * (∑ j ∈ range (N (r^[k] x)), f (c (r^[k] x) j)*g j) := by
    simp only [s,map_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    simp only [map_mul,map_pow,mul_assoc,← mul_sum]
    rw [hsum k (mem_range.mp hk)]
  have hrem : x - ∑ j ∈ range n, f (s m j)*g j ∈ span {f q}^m := by
    rw [hswap]
    nth_rw 1 [hs m]
    rw [add_sub_cancel_left,mem_span_singleton_pow]
    exact dvd_mul_right _ _
  have hdiff : (∑ j ∈ range n, f (s m j)*g j) - (∑ j ∈ range n, f (a j)*g j) ∈
      span {f q}^m := by
    rw [← sum_sub_distrib]
    apply _root_.sum_mem
    intro j hj
    obtain ⟨z,hz⟩ := mem_span_singleton_pow.mp (neg_mem (happ m j))
    rw [neg_sub] at hz
    have he := congrArg f hz
    rw [map_sub,map_mul,map_pow] at he
    rw [← sub_mul,he,mem_span_singleton_pow]
    exact (dvd_mul_right _ _).mul_right _
  convert add_mem hrem hdiff using 1
  ring

/-- A finite linear combination of a countable family can be written over an
initial segment of its index set. -/
theorem exists_sum_range_of_mem_span {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (v : ℕ → V) {x : V} (hx : x ∈ Submodule.span K (Set.range v)) :
    ∃ N : ℕ, ∃ a : ℕ → K, (∑ j ∈ range N, a j • v j) = x := by
  classical
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let N := b.support.sup id+1
  have he : b.support ⊆ range N := fun k hk => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hk))
  refine ⟨N,b,?_⟩
  rw [← sum_subset he (fun k hk hnot => by simp [Finsupp.notMem_support_iff.mp hnot])]
  exact hb

/-- Deleting the first term of an adically convergent series. -/
theorem HasAdicSum.tail {T : Type*} [CommRing T] {I : Ideal T} {b : ℕ → T} {x : T}
    (hx : HasAdicSum I b x) : HasAdicSum I (fun n => b (n+1)) (x-b 0) := by
  intro m
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx m)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN (n+1) (hn.trans n.le_succ)
  rw [sum_range_succ'] at h
  convert h using 1
  ring

/-- The tail of a sequence tending to zero still tends to zero. -/
theorem IsAdicNull.tail {T : Type*} [CommRing T] {I : Ideal T} {b : ℕ → T}
    (hb : IsAdicNull I b) : IsAdicNull I (fun n => b (n+1)) := by
  intro m
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb m)
  exact (eventually_ge_atTop N).mono (fun n hn => hN (n+1) (hn.trans n.le_succ))

end TruthMines.Core.NumberTheory.PadicHodge
