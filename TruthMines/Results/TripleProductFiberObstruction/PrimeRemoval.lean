/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement

/-!
# Removing one prime from the bases of finite exponential sums

Dedekind independence applies after any common shift since the bases are
nonzero. Removing the 19-part is multiplicative, so this substitution respects
every eventual equality, including products of arbitrary local correction terms.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open Filter

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Multiplication by the rational 19-adic norm deletes the entire 19-part. -/
@[expose] public def strip : ℚ →*₀ ℚ where
  toFun r := r * padicNorm 19 r
  map_mul' r s := by simp only [padicNorm.mul]; ring
  map_one' := by rw [one_mul, padicNorm.one]
  map_zero' := zero_mul _

public lemma strip_prime : strip 19 = 1 := by
  have h : padicNorm 19 19 = (19 : ℚ)⁻¹ := by
    simpa using padicNorm.padicNorm_p (p := 19) (by decide)
  change (19 : ℚ) * padicNorm 19 19 = 1
  rw [h, mul_inv_cancel₀ (by norm_num)]

/-- Graph of the substitution, constructed on sums of exponentials. -/
public inductive Removes : (ℕ → ℂ) → (ℕ → ℂ) → Prop
  | term (c : ℂ) (r : ℚ) (hr : r ≠ 0) :
      Removes (fun n => c * (r : ℂ) ^ n) (fun n => c * (strip r : ℂ) ^ n)
  | add {a b a' b' : ℕ → ℂ} :
      Removes a a' → Removes b b' → Removes (a+b) (a'+b')

namespace Removes

variable {a b a' b' : ℕ → ℂ}

public lemma mul (ha : Removes a a') (hb : Removes b b') :
    Removes (a * b) (a' * b') := by
  induction ha with
  | add _ _ ih jh => rw [add_mul, add_mul]; exact ih.add jh
  | term c r hr =>
    induction hb with
    | add _ _ ih jh => rw [mul_add, mul_add]; exact ih.add jh
    | term d s hs =>
      convert term (c*d) (r*s) (mul_ne_zero hr hs) using 1 <;>
        funext n <;> simp only [Pi.mul_apply, map_mul, Rat.cast_mul, mul_pow] <;> ring

private def powerChar (r : ℚ) : Multiplicative ℕ →* ℂ where
  toFun n := (r : ℂ) ^ n.toAdd
  map_one' := pow_zero _
  map_mul' _ _ := pow_add _ _ _

private lemma interpolate (target : ℚ → ℂ) :
    ∃ L : (Multiplicative ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ r : ℚ, L (powerChar r) = target r := by
  have hi : Function.Injective powerChar := by
    intro r s h
    have ht := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    change (r : ℂ) ^ 1 = (s : ℂ) ^ 1 at ht
    exact Rat.cast_injective (α := ℂ) (by simpa using ht)
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ hi
  obtain ⟨L,hL⟩ := ((Finsupp.linearCombination ℂ target).comp li.repr).exists_extend
  refine ⟨L,fun r => ?_⟩
  let x : Submodule.span ℂ (Set.range fun s => ⇑(powerChar s)) :=
    ⟨powerChar r, Submodule.subset_span (Set.mem_range_self r)⟩
  have he := LinearMap.congr_fun hL x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, li.repr_eq_single r x rfl,
    Finsupp.linearCombination_single, one_smul] at he
  exact he

private lemma substitute (ha : Removes a a') (k n : ℕ)
    (L : (Multiplicative ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ r : ℚ, L (powerChar r) = (strip r : ℂ) ^ n / (r : ℂ) ^ k) :
    L (fun j => a (k + j.toAdd)) = a' n := by
  induction ha with
  | add _ _ ih jh => exact (map_add L _ _).trans (congrArg₂ (· + ·) ih jh)
  | term c r hr =>
    have h : (r : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr)
    rw [show (fun j : Multiplicative ℕ => c * (r : ℂ) ^ (k+j.toAdd)) =
        (c * (r : ℂ) ^ k) • (⇑(powerChar r)) by
          funext j
          simp [pow_add, powerChar, mul_assoc],
        map_smul, hL, smul_eq_mul]
    field_simp

public theorem respects (ha : Removes a a') (hb : Removes b b')
    (e : ∀ᶠ n in atTop, a n = b n) : a' = b' := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp e
  funext n
  obtain ⟨L,hL⟩ := interpolate (fun r => (strip r : ℂ) ^ n / (r : ℂ) ^ k)
  rw [← ha.substitute k n L hL, ← hb.substitute k n L hL]
  exact congrArg L (funext fun _ => hk _ (Nat.le_add_right _ _))

end Removes

end TruthMines.Results.TripleProductFiberObstruction
