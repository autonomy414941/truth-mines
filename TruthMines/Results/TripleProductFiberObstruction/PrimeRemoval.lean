/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Spectrum

/-!
# Specializing one prime from the bases of finite exponential sums

Dedekind independence applies after any common shift since the bases are
nonzero. Replacing the 19-part by an arbitrary phase is multiplicative, so this substitution respects
every eventual equality, including products of arbitrary local correction terms.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open Filter

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Keep rⁿ away from 19, and send the contribution of 19ⁿ to t. -/
@[expose] public def specialize (n : ℕ) (t : ℂ) (ht : t ≠ 0) : ℚ →*₀ ℂ where
  toFun r := if r = 0 then 0 else
    (r : ℂ) ^ n * (t / (19 : ℂ) ^ n) ^ padicValRat 19 r
  map_mul' r s := by
    by_cases hr : r = 0
    · simp [hr]
    by_cases hs : s = 0
    · simp [hs]
    simp only [ite_eq_right hr, ite_eq_right hs, ite_eq_right (mul_ne_zero hr hs), Rat.cast_mul,
      mul_pow, padicValRat.mul hr hs,
      zpow_add₀ (div_ne_zero ht (pow_ne_zero n (by norm_num : (19 : ℂ) ≠ 0)))]
    ring
  map_one' := by simp
  map_zero' := by simp

public lemma specialize_prime (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    specialize n t ht 19 = t := by
  have h : padicValRat 19 19 = 1 := by
    simpa using padicValRat.self (p := 19) (by decide)
  simp [specialize, h]
  field_simp

public lemma specialize_away (n : ℕ) {t : ℂ} (ht : t ≠ 0)
    {r : ℚ} (hr : r ≠ 0) (hu : padicValRat 19 r = 0) :
    specialize n t ht r = (r : ℂ) ^ n := by
  simp [specialize, hr, hu]

/-- Graph of a multiplicative substitution on finite sums of exponentials. -/
public inductive Subst (φ : ℚ →*₀ ℂ) : (ℕ → ℂ) → ℂ → Prop
  | term (c : ℂ) (r : ℚ) (hr : r ≠ 0) :
      Subst φ (fun n => c * (r : ℂ) ^ n) (c * φ r)
  | add {a b : ℕ → ℂ} {a' b' : ℂ} :
      Subst φ a a' → Subst φ b b' → Subst φ (a+b) (a'+b')

namespace Subst

variable {φ : ℚ →*₀ ℂ} {a b : ℕ → ℂ} {a' b' : ℂ}

public lemma mul (ha : Subst φ a a') (hb : Subst φ b b') :
    Subst φ (a * b) (a' * b') := by
  induction ha with
  | add _ _ ih jh => rw [add_mul, add_mul]; exact ih.add jh
  | term c r hr =>
    induction hb with
    | add _ _ ih jh => rw [mul_add, mul_add]; exact ih.add jh
    | term d s hs =>
      convert term (φ := φ) (c*d) (r*s) (mul_ne_zero hr hs) using 1
      · funext n
        simp only [Pi.mul_apply, Rat.cast_mul, mul_pow]
        ring
      · rw [map_mul]
        ring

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

private lemma substitute (ha : Subst φ a a') (k : ℕ)
    (L : (Multiplicative ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ r : ℚ, L (powerChar r) = φ r / (r : ℂ) ^ k) :
    L (fun j => a (k + j.toAdd)) = a' := by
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

public theorem respects (ha : Subst φ a a') (hb : Subst φ b b')
    (e : ∀ᶠ n in atTop, a n = b n) : a' = b' := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp e
  obtain ⟨L,hL⟩ := interpolate (fun r => φ r / (r : ℂ) ^ k)
  rw [← ha.substitute k L hL, ← hb.substitute k L hL]
  exact congrArg L (funext fun _ => hk _ (Nat.le_add_right _ _))

end Subst

end TruthMines.Results.TripleProductFiberObstruction
