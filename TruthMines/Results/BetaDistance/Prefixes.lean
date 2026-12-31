module

public import TruthMines.Results.BetaDistance.Correction

/-!
# Restoring the part before the cutoff

The first An terms are a single extra column. Multiplying the
representation of the remaining terms by α^(An) preserves the
allowed shifts.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods
open TruthMines.Core.Combinatorics.Words (Sampling)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

variable {K T : Type} [Field K] [NumberField K] [Sampling] {α : K}
  {d : ℕ → ℤ} {x : T → ℕ → K}

theorem prefix_moderate (α : K) (f : ℤ → K) (hd : (Set.range d).Finite) (A : ℕ) :
    Moderate (fun n => chunk α f d 0 (A*n)) := by
  obtain ⟨C,hC,-,-,h⟩ := chunk_height α f hd
  refine moderate_iff.mpr ⟨C*A+1,by positivity,.of_forall fun n => ?_⟩
  apply (h _ _).trans
  rw [Nat.cast_mul,← mul_assoc,add_mul]
  exact le_add_of_nonneg_right (by positivity)

private theorem push_shift {p u : ℕ → K} (hu : u ∈ powers α)
    (hp : p ∈ shiftedBy (powers α) x) {y : Option T → ℕ → K}
    (hy : ∀ t, y (some t) = x t) : p * u ∈ shiftedBy (powers α) y := by
  let V := shiftedBy (powers α) y
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t,v,hv,rfl⟩ := hp
    rw [mul_assoc,← hy]
    exact mem_shiftedBy y _ ((powers α).mul_mem hv hu)
  | zero => rw [zero_mul]; exact V.zero_mem
  | add p q _ _ hp hq => rw [add_mul]; exact V.add_mem hp hq
  | smul a p _ hp => rw [smul_mul_assoc]; exact V.smul_mem a hp

theorem Comparison.prefixes (H : Comparison d) (hd : (Set.range d).Finite)
    (ha : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1) (f : ℤ → K) :
    HasPrefixes α f d 0 := by
  obtain ⟨T,ht,x,hx,⟨t,ht'⟩,h⟩ := H.tail hd ha hα f (A := 1) one_pos
  let g (n : ℕ) := chunk α f d 0 (1*n)
  let y (a : Option T) := a.elim g x
  let V := shiftedBy (powers α) y
  have hg : g ∈ V := by
    have hm := mem_shiftedBy y none (powers α).one_mem
    rwa [mul_one] at hm
  refine ⟨_,inferInstance,y,?_,⟨some t,ht'⟩,fun L => ?_⟩
  · rintro (_|a)
    · exact prefix_moderate α f hd 1
    · exact hx a
  obtain ⟨p,hp,N,i,hi⟩ := h L
  have hu : (fun n : ℕ => α ^ (1*n)) ∈ powers α :=
    mem_powers ha (B := 1) (.of_forall fun _ => le_rfl)
  refine ⟨_,V.add_mem hg (push_shift hu hp (y := y) fun _ => rfl),1+N,fun n => 1*n+i n,?_⟩
  filter_upwards [hi] with n hn
  rw [add_mul,Pi.add_apply,Pi.mul_apply,hn.2.2,zero_mul,chunk_add,zero_add,mul_comm (chunk ..)]
  exact ⟨by omega,by omega,rfl⟩

end TruthMines.BetaDistance
