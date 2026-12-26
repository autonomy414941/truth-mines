module

public import TruthMines.Results.MahlerCount.Fourier
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Counting the sign descriptions by the Sauer–Shelah lemma
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

def record (I : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (x : E) : Finset ι :=
  I.filter fun i => 0 < L i x

def records (I : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) : Finset (Finset ι) :=
  I.powerset.filter fun A => ∃ x, record I L x = A

omit [DecidableEq ι] in
theorem mem_records (I : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (x : E) :
    record I L x ∈ records I L :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), x, rfl⟩

private theorem contained {I : Finset ι} {L : ι → E →ₗ[ℝ] ℝ}
    {s : Finset ι} (hs : (records I L).Shatters s) : s ⊆ I := by
  obtain ⟨t, ht, h⟩ := hs.exists_superset
  exact h.trans (mem_powerset.mp (mem_filter.mp ht).1)

private theorem realize {I : Finset ι} {L : ι → E →ₗ[ℝ] ℝ}
    {s : Finset ι} (hs : (records I L).Shatters s) (g : s → ℝ) :
    ∃ x : E, ∀ i : s, 0 < g i ↔ 0 < L i x := by
  let t := s.filter (fun i => ∃ h : i ∈ s, 0 < g ⟨i,h⟩)
  obtain ⟨u, hu, he⟩ := hs (show t ⊆ s from filter_subset ..)
  obtain ⟨_, x, rfl⟩ := mem_filter.mp hu
  refine ⟨x, fun i => ?_⟩
  have hh : i.val ∈ s ∩ record I L x ↔ i.val ∈ t := by rw [he]
  simpa [t, record, i.property, contained hs i.property] using hh.symm

private theorem nonpositive {I : Finset ι} {L : ι → E →ₗ[ℝ] ℝ}
    {s : Finset ι} (hs : (records I L).Shatters s) (g : s → ℝ)
    (hg : ∑ i : s, g i • L i = 0) (i : s) : g i ≤ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := realize hs g
  have hz : ∑ j : s, g j * L j x = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      using congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hg
  have hp : 0 < ∑ j : s, g j * L j x := by
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, mul_pos h ((hx i).mp h)⟩
    by_cases hj : 0 < g j
    · exact (mul_pos hj ((hx j).mp hj)).le
    exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hj) (not_lt.mp (hj ∘ (hx j).mpr))
  exact hp.ne' hz

theorem shatter_dim [Module.Finite ℝ E] {I : Finset ι} {L : ι → E →ₗ[ℝ] ℝ}
    {s : Finset ι} (hs : (records I L).Shatters s) : s.card ≤ Module.finrank ℝ E := by
  have hi : LinearIndependent ℝ (fun i : s => L i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j : s, (-g j) • L j = 0 := by
      rw [← neg_zero, ← hg, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => neg_smul (g j) (L j)
    have hm := nonpositive hs (fun j => -g j) hg' i
    exact le_antisymm (nonpositive hs g hg i) (neg_nonpos.mp hm)
  simpa [Module.finrank_linearMap] using hi.fintype_card_le_finrank

theorem record_count [Module.Finite ℝ E] (I : Finset ι) (L : ι → E →ₗ[ℝ] ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    ((records I L).card : ℝ) ≤
      Real.exp (Module.finrank ℝ E * t + I.card * Real.exp (-t)) := by
  let A := records I L
  let r := Real.exp (-t)
  have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hr0 : 0 < r := Real.exp_pos _
  let k := Module.finrank ℝ E
  have h : (A.card : ℝ) * r^k ≤ Real.exp (I.card * r) := by
    calc
      _ ≤ (A.shatterer.card : ℝ) * r^k := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card_shatterer A) (by positivity)
      _ = ∑ _s ∈ A.shatterer, r^k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ A.shatterer, r^s.card :=
        sum_le_sum fun s hs => pow_le_pow_of_le_one hr0.le hr (shatter_dim (mem_shatterer.mp hs))
      _ ≤ ∑ s ∈ I.powerset, r^s.card :=
        sum_le_sum_of_subset_of_nonneg
          (fun s hs => mem_powerset.mpr (contained (mem_shatterer.mp hs)))
          (fun _ _ _ => by positivity)
      _ = (1+r)^I.card := by
        simpa [prod_const] using (prod_one_add (f := fun _ => r) I).symm
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) _
  apply le_of_mul_le_mul_right _ (pow_pos hr0 k)
  apply h.trans
  change _ ≤ Real.exp (k*t + I.card * r) * Real.exp (-t)^k
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (k:ℝ)*t + I.card*r + k*(-t) = I.card*r by ring]

end TruthMines.Results.MahlerCount
