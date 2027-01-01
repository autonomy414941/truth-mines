module

public import TruthMines.Results.LowComplexityNumbers.Cost

/-!
# Amplifying a relation by shifts

Given any relation over finite shift sums, multiply by a large
independent family of shifts. The products of the coefficients with
these shifts use at most twice as many independent shifts. Consequently
at least half that latter dimension is lost to relations.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Module

variable {K A I : Type} [Field K] [NumberField K] [Sampling] [Fintype A] [Fintype I]

omit [NumberField K] in
private theorem multiply_li {c : ℕ → K} {u : I → ℕ → K}
    (hc : atScale c ≠ 0) (hu : LinearIndependent K (atScale ∘ u)) :
    LinearIndependent K (fun i => atScale (c * u i)) := by
  refine Fintype.linearIndependent_iff.mpr fun f hf => Fintype.linearIndependent_iff.mp hu f ?_
  have he : atScale (∑ i, f i • (c * u i)) = atScale 0 := by
    simpa only [map_sum,atScale_smul,map_zero] using hf
  suffices atScale (∑ i, f i • u i) = atScale 0 by
    simpa only [map_sum,atScale_smul,map_zero,Function.comp_apply] using this
  apply atScale_eq.mpr
  filter_upwards [atScale_eq.mp he,ne_along hc] with n hn hn'
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.zero_apply] at hn ⊢
  simp_rw [mul_left_comm (f _) (c n),← Finset.mul_sum] at hn
  exact (mul_eq_zero.mp hn).resolve_left hn'

variable {x c : A → ℕ → K}

private theorem nullity (T : Table (fun _ : Unit => (1 : ℕ → K)) c)
    (hz : atScale (∑ a, x a * c a) = 0) (a : A) (ha : atScale (c a) ≠ 0) :
    finrank K (space (fun b : A × T.J => x b.1 * T.v b.2)) + Fintype.card T.I ≤
      Fintype.card (A × T.J) := by
  let y (b : A × T.J) := x b.1 * T.v b.2
  let L := Fintype.linearCombination K (atScale ∘ y)
  let m (i : T.I) (b : A × T.J) := T.C b.1 i b.2
  have hm (i : T.I) : m i ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    suffices atScale (∑ b, m i b • y b) = atScale 0 by
      simpa only [L,Fintype.linearCombination_apply,map_sum,atScale_smul,map_zero,
        Function.comp_apply] using this
    apply atScale_eq.mpr
    filter_upwards [T.eval,atScale_eq.mp (hz.trans (map_zero _).symm)] with n he hn
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      y,m,Pi.mul_apply,Pi.zero_apply] at hn ⊢
    simp_rw [mul_left_comm (T.C _ i _) (x _ n),← Finset.mul_sum,he,← mul_assoc,
      ← Finset.sum_mul,hn,zero_mul]
  let F : (A × T.J → K) →ₗ[K] Germ along K :=
    (Fintype.linearCombination K (atScale ∘ T.v)).comp
      (LinearMap.funLeft K K fun j => (a,j))
  have hi : LinearIndependent K m := by
    refine LinearIndependent.of_comp F ?_
    suffices F ∘ m = fun i => atScale (c a * T.u i) by
      rw [this]
      exact multiply_li ha T.left
    funext i
    have e : atScale (∑ j, T.C a i j • T.v j) = atScale (c a * T.u i) := by
      apply atScale_eq.mpr
      filter_upwards [T.eval] with n hn
      simpa only [Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hn a i
    simp only [map_sum,atScale_smul] at e
    exact e
  have hs : Submodule.span K (Set.range m) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  have he := L.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination,finrank_pi] at he
  have h := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi] at h
  exact (Nat.add_le_add_left h _).trans he.le

theorem many_relations (h : ¬ TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Free x) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (t : J → ℕ → K),
      (∀ j, t j ∈ shifts K) ∧ LinearIndependent K (atScale ∘ t) ∧
        2 * finrank K (space fun b : A × J => x b.1 * t b.2) + Fintype.card J ≤
          2 * Fintype.card (A × J) := by
  unfold TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Free TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.FreeOn at h
  push Not at h
  obtain ⟨c,hc,hz,a,ha⟩ := h
  let b := fun _ : Unit => (1 : ℕ → K)
  have hb (i : A) : c i ∈ shifted b := by
    simpa only [b,one_mul] using mul_mem_shifted b () (hc i)
  obtain ⟨T⟩ := make_table b ⟨(),rfl⟩ c hb
  refine ⟨T.J,inferInstance,inferInstance,T.v,fun j => ?_,T.right,?_⟩
  · simpa only [T.decomp,b,one_mul] using T.factor j
  have h' := nullity T hz a ha
  have hd := T.dim
  rw [Fintype.card_unit,one_mul] at hd
  omega

end TruthMines.LowComplexityNumbers
