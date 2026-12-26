module

public import TruthMines.Results.AlternatingRank.Difference
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Use a single infinite field of characteristic two. Its valuation ring
has residue field exactly the binary field. Normalizing at a coordinate
of least valuation gives a nonzero binary residue.
-/

@[expose] public section

namespace TruthMines.AlternatingRank

noncomputable section

abbrev Series := PowerSeries Bit
abbrev Ext := FractionRing Series
def inc : Series →+* Ext := algebraMap Series Ext
def base : Bit →+* Ext := inc.comp PowerSeries.C

theorem inc_inj : Function.Injective inc := IsFractionRing.injective Series Ext

theorem ext_char : CharP Ext 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  rw [← map_ofNat base 2, show (2 : Bit) = 0 by decide, map_zero]

theorem ext_infinite : Infinite Ext := by
  apply Infinite.of_injective (fun n : ℕ => inc (PowerSeries.X ^ n))
  intro i j h
  have he := congrArg (PowerSeries.coeff i) (inc_inj h)
  by_contra hn
  simp [PowerSeries.coeff_X_pow, hn] at he

variable {ι : Type*}

private theorem normalize_at (x : ι → Ext) (j : ι) (hj : x j ≠ 0) (s : Finset ι) :
    ∃ k, x k ≠ 0 ∧ ∀ i ∈ s, IsLocalization.IsInteger Series (x i / x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨j,hj,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨k,hk,h⟩ := ih
    rcases ValuationRing.isInteger_or_isInteger Series (x a / x k) with hh | hh
    · refine ⟨k,hk, ?_⟩
      exact fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e.symm ▸ hh) (h i)
    · by_cases hx : x a = 0
      · refine ⟨k,hk, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hm
        · rw [hx, zero_div]
          exact IsLocalization.isInteger_zero
        · exact h i hm
      rw [inv_div] at hh
      refine ⟨a,hx, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · rw [div_self hx]
        exact IsLocalization.isInteger_one
      · rw [← div_mul_div_cancel₀ hk]
        exact IsLocalization.isInteger_mul (h i hm) hh

/-- All residues of integral vectors in U. -/
def reduceSpace (U : Submodule Ext (ι → Ext)) : Submodule Bit (Bits ι) where
  carrier := {x | ∃ v : ι → Series, inc ∘ v ∈ U ∧ PowerSeries.constantCoeff ∘ v = x}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩ <;> simp [Function.comp_def]
    · exact U.zero_mem
    · rfl
  add_mem' := by
    rintro x y ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v+w, ?_, ?_⟩
    · simpa [Function.comp_def, Pi.add_def] using U.add_mem hv hw
    · funext i; simp
  smul_mem' := by
    rintro t x ⟨v,hv,rfl⟩
    refine ⟨PowerSeries.C t • v, ?_, ?_⟩
    · simpa [Function.comp_def, Pi.smul_def] using U.smul_mem (inc (PowerSeries.C t)) hv
    · funext i; simp

theorem residue_nonzero [Fintype ι] (U : Submodule Ext (ι → Ext)) (h : U ≠ ⊥) :
    ∃ x ∈ reduceSpace U, ∃ i, x i ≠ 0 := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := not_forall.mp (fun hz => hne (funext hz))
  obtain ⟨k,hk,hi⟩ := normalize_at v j hj Finset.univ
  have hx (i : ι) : ∃ a : Series, inc a = v i / v k := hi i (Finset.mem_univ _)
  choose w hw using hx
  have he : inc ∘ w = (v k)⁻¹ • v := by
    funext i
    rw [Function.comp_apply, hw, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨_, ⟨w, he.symm ▸ U.smul_mem _ hv, rfl⟩, k, ?_⟩
  have ho : w k = 1 := inc_inj (by rw [hw, div_self hk, map_one])
  simp [ho]

end

end TruthMines.AlternatingRank
