module

public import TruthMines.ExponentialSubspace.Main
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.LindemannWeierstrass

/-!
# Recovering individual exponential values

The field in the Archimedean product estimate only contains sums with
rational Taylor moments by construction. The moments along a Galois orbit
recover each individual exponential over an algebraic extension.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialDigits

open Finset Core.NumberTheory.Transcendence ExponentialSubspace

/-- Adjoin all exponentials of algebraic numbers to the algebraic numbers. -/
def exponentialExtension : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar (Set.range fun a : qbar => Complex.exp (a : ℂ))

private lemma rational_moments (a : qbar) (k : ℕ) :
    ∃ r : ℚ, (r : ℂ) = ∑ z ∈ (Shared.finite_galois_range a).toFinset, (z : ℂ)^k := by
  let T := (Shared.finite_galois_range a).toFinset
  have mem (x) : x ∈ T ↔ ∃ σ : GQ, σ a = x := (Shared.finite_galois_range a).mem_toFinset
  have stable (σ : GQ) (x) (hx : x ∈ T) : σ x ∈ T := by
    obtain ⟨τ, rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  have he : ∃ q : ℚ, algebraMap ℚ qbar q = ∑ z ∈ T, z ^ k := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_sum]
    exact sum_bij' (fun x _ => σ x) (fun x _ => σ.symm x)
      (stable _) (stable _) (fun x _ => σ.symm_apply_apply x)
      (fun x _ => σ.apply_symm_apply x) (fun x _ => map_pow σ x k)
  obtain ⟨r, hr⟩ := he
  exact ⟨r, by simpa [T] using congrArg (algebraMap qbar ℂ) hr⟩

private lemma orbit_moment (a : qbar) (k : ℕ) :
    (∑ z ∈ (Shared.finite_galois_range a).toFinset, (z : ℂ)^k * Complex.exp z) ∈
      exponentialField := by
  let T := (Shared.finite_galois_range a).toFinset
  let S := T.map (⟨Subtype.val, Subtype.val_injective⟩ : qbar ↪ ℂ)
  have he (f : ℂ → ℂ) : ∑ z : S, f z.val = ∑ z ∈ T, f z := by
    rw [← Finset.attach_eq_univ, sum_attach]
    exact sum_map _ _ _
  apply IntermediateField.subset_adjoin
  refine ⟨S, fun z => z.val^k, fun n => ?_, (he (fun z => z^k * Complex.exp z)).symm⟩
  rw [he (fun z => z^k * z^n)]
  simpa only [pow_add] using rational_moments a (k+n)

private lemma base_mem (z : qbar) : (z : ℂ) ∈ algebraicClosure exponentialField ℂ :=
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp z.property).tower_top exponentialField)

private lemma weighted_moment (a : qbar) (S : Finset qbar) (k : ℕ) :
    (∑ z ∈ (Shared.finite_galois_range a).toFinset,
      ((z : ℂ)^k * ∏ w ∈ S, ((z : ℂ) - w)) * Complex.exp z) ∈
        algebraicClosure exponentialField ℂ := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty, mul_one]
    exact (algebraicClosure exponentialField ℂ).algebraMap_mem ⟨_, orbit_moment a k⟩
  | @insert w S hw ih =>
    have h := (algebraicClosure exponentialField ℂ).sub_mem (ih (k+1))
      ((algebraicClosure exponentialField ℂ).mul_mem (base_mem w) (ih k))
    rw [mul_sum, ← sum_sub_distrib] at h
    convert h using 1
    refine sum_congr rfl fun z _ => ?_
    rw [prod_insert hw]
    ring

/-- Interpolation at one member of a Galois orbit, over the algebraic
closure of the field occurring in the product estimate. -/
theorem exp_algebraic (a : qbar) : IsAlgebraic exponentialField (Complex.exp a) := by
  classical
  let T := (Shared.finite_galois_range a).toFinset
  have ha : a ∈ T := (Shared.finite_galois_range a).mem_toFinset.mpr ⟨1, rfl⟩
  let p (z : qbar) := ∏ w ∈ T.erase a, ((z : ℂ) - w)
  have hp : p a ≠ 0 := prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr
    (fun h => (mem_erase.mp hw).1 (Subtype.val_injective h.symm))
  have hm : p a ∈ algebraicClosure exponentialField ℂ :=
    (algebraicClosure exponentialField ℂ).prod_mem fun w _ =>
      (algebraicClosure exponentialField ℂ).sub_mem (base_mem a) (base_mem w)
  have hs : ∑ z ∈ T, p z * Complex.exp z = p a * Complex.exp a := by
    refine sum_eq_single_of_mem a ha fun z hz hza => ?_
    have : p z = 0 := prod_eq_zero (mem_erase.mpr ⟨hza, hz⟩) (sub_self _)
    rw [this, zero_mul]
  have hv := weighted_moment a (T.erase a) 0
  simp only [pow_zero, one_mul] at hv
  have h : p a * Complex.exp a ∈ algebraicClosure exponentialField ℂ := hs ▸ hv
  have hd := (algebraicClosure exponentialField ℂ).div_mem h hm
  rwa [mul_div_cancel_left₀ _ hp, mem_algebraicClosure_iff] at hd

theorem extension_le :
    exponentialExtension.restrictScalars ℚ ≤ exponentialField.acl := by
  rw [exponentialExtension, IntermediateField.restrictScalars_adjoin_eq_sup]
  refine sup_le (fun z hz => base_mem ⟨z, hz⟩) (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_algebraicClosure_iff.mpr (exp_algebraic a)

end TruthMines.ExponentialDigits
