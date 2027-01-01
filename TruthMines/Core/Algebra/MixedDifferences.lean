module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring

/-!
# Mixed differences and divisibility of integer linear functionals

A functional that kills q-periodic functions and vanishes on the first k
positive powers modulo M kills the kernel of Δ₁^k Δ_q modulo M after
multiplication by ∏_{j=1}^k (q j!). This single denominator works for
exact moments (M = 0) as well as finite-precision moments. Integrating a
pointwise multiple of a divisor then transfers that divisor to the functional.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Algebra.MixedDifferences

open Finset Function fwdDiff

variable {q k : ℕ}

private lemma period_one {f : ℤ → ℤ} (h : Periodic f 1) (x : ℤ) : f x = f 0 := by
  simpa using h.int_mul x 0

/-- One step of length q, followed by k unit steps. -/
def mixed (q k : ℕ) (f : ℤ → ℤ) : ℤ → ℤ := Δ_[1]^[k] (Δ_[(q : ℤ)] f)

lemma mixed_eq (q k : ℕ) (f : ℤ → ℤ) :
    mixed q k f = Δ_[(q : ℤ)] (Δ_[1]^[k] f) := by
  have hc : Function.Commute (Δ_[(1 : ℤ)] : (ℤ → ℤ) → _) (Δ_[(q : ℤ)]) := by
    intro g
    ext y
    simp only [fwdDiff, add_right_comm y (1 : ℤ) (q : ℤ)]
    ring
  exact hc.iterate_left k f

lemma mixed_monomial (q k : ℕ) (x : ℤ) :
    mixed q k (fun t => t ^ (k+1)) x = (q : ℤ) * (k+1).factorial := by
  let g := Δ_[(1 : ℤ)]^[k] (fun t : ℤ => t ^ (k+1))
  have hg (y : ℤ) : g (y+1) - g y = ((k+1).factorial : ℤ) := by
    have ht := congrFun (fwdDiff_iter_eq_factorial (R := ℤ) (n := k+1)) y
    rw [iterate_succ_apply'] at ht
    exact ht
  rw [mixed_eq]
  change g (x + ↑q) - g x = _
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, ← add_assoc]
    rw [sub_eq_iff_eq_add.mp (hg (x + q)), add_mul, one_mul]
    rw [sub_eq_iff_eq_add.mp ih]
    ring

private lemma int_smul (d x : ℤ) : d • x = d * x := by simp

/-- A common denominator for the successive monomial eliminations. -/
def denominator (q k : ℕ) : ℕ := ∏ j ∈ range k, (q * (j+1).factorial)

lemma denominator_ne_zero (hq : 0 < q) (k : ℕ) : denominator q k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero hq.ne' (Nat.factorial_ne_zero _)

variable (L : (ℤ → ℤ) →ₗ[ℤ] ℤ) {M : ℤ}

private lemma kernel (hb : ∀ f, Periodic f (q : ℤ) → L f = 0)
    (hm : ∀ j, 1 ≤ j → j ≤ k → M ∣ L (fun x => x^j))
    (f : ℤ → ℤ) (hf : mixed q k f = 0) :
    M ∣ (denominator q k : ℤ) * L f := by
  induction k generalizing f with
  | zero =>
    rw [hb f (fun x => sub_eq_zero.mp (congrFun hf x)), mul_zero]
    exact dvd_zero _
  | succ k ih =>
    have hp : Periodic (mixed q k f) 1 := by
      unfold mixed at hf
      rw [iterate_succ_apply'] at hf
      intro x
      exact sub_eq_zero.mp (congrFun hf x)
    let c := mixed q k f 0
    let d := (q : ℤ) * (k+1).factorial
    let g : ℤ → ℤ := fun x => x ^ (k+1)
    have hz : mixed q k (d • f + (-c) • g) = 0 := by
      ext x
      simp only [mixed, fwdDiff_add, fwdDiff_const_smul, fwdDiff_iter_add,
        fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, int_smul, Pi.zero_apply]
      change d * mixed q k f x + -c * mixed q k (fun t => t ^ (k+1)) x = 0
      rw [period_one hp x, mixed_monomial]
      change d * c + -c * d = 0
      ring
    have he := ih (fun j hj hjk => hm j hj (by omega)) _ hz
    rw [map_add, map_smul, map_smul, int_smul, int_smul, mul_add] at he
    have hg : M ∣ L g := hm (k+1) (by omega) le_rfl
    have hh := (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg _) _)).mp he
    rw [denominator, prod_range_succ, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact hh

/-- Integrate on each residue class, fixing the values on the first period at zero. -/
private def primitive (q : ℕ) (hq : 0 < q) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  if x < 0 then primitive q hq f (x + q) - f x
  else if x < q then 0 else primitive q hq f (x - q) + f (x - q)
termination_by (if x < 0 then (q : ℤ) - x else x).toNat
decreasing_by all_goals split_ifs <;> omega

private lemma step_surjective (hq : 0 < q) :
    Surjective (Δ_[(q : ℤ)] : (ℤ → ℤ) → _) := by
  intro f
  refine ⟨primitive q hq f, ?_⟩
  ext x
  change primitive q hq f (x + q) - primitive q hq f x = f x
  by_cases hx : x < 0
  · rw [primitive.eq_1 q hq f x, ite_eq_left hx]
    ring
  · rw [primitive.eq_1 q hq f (x + q), ite_eq_right (by omega),
      ite_eq_right (by omega), add_sub_cancel_right]
    ring

/-- Integrate the quotient by d and subtract d times its antidifference.
The remainder belongs to the kernel, with the displayed denominator. -/
private lemma transfer (hb : ∀ f, Periodic f (q : ℤ) → L f = 0)
    (hm : ∀ j, 1 ≤ j → j ≤ k → M ∣ L (fun x => x^j))
    (hq : 0 < q) (f : ℤ → ℤ) (d : ℤ) (hf : ∀ x, d ∣ mixed q k f x)
    (hc : ∀ z : ℤ, M ∣ (denominator q k : ℤ) * z → d ∣ z) : d ∣ L f := by
  choose u hu using hf
  obtain ⟨g, hg⟩ := (((step_surjective (q := 1) (by decide)).iterate k).comp
    (step_surjective hq)) u
  change mixed q k g = u at hg
  have hz : mixed q k ((1 : ℤ) • f + (-d) • g) = 0 := by
    ext x
    simp only [mixed, fwdDiff_add, fwdDiff_const_smul, fwdDiff_iter_add,
      fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, int_smul, Pi.zero_apply]
    change 1 * mixed q k f x + -d * mixed q k g x = 0
    rw [hg, hu]
    ring
  have he := hc _ (kernel L hb hm _ hz)
  rw [map_add, map_smul, map_smul, int_smul, int_smul, one_mul] at he
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)).mp he

/-- Exact moments lose no precision. -/
theorem dvd_of_mixed (hb : ∀ f, Periodic f (q : ℤ) → L f = 0)
    (hm : ∀ j, 1 ≤ j → j ≤ k → L (fun x => x^j) = 0)
    (hq : 0 < q) (f : ℤ → ℤ) (d : ℤ) (hf : ∀ x, d ∣ mixed q k f x) : d ∣ L f := by
  refine transfer L hb (M := 0) (fun j hj hk => zero_dvd_iff.mpr (hm j hj hk)) hq f d hf ?_
  intro z hz
  have he := (mul_eq_zero.mp (zero_dvd_iff.mp hz)).resolve_left
    (Nat.cast_ne_zero.mpr (denominator_ne_zero hq k))
  rw [he]
  exact dvd_zero _

/-- Finite precision loses at most the valuation of the common denominator. -/
theorem dvd_of_mixed_mod {p T : ℕ} (hp : p.Prime)
    (hb : ∀ f, Periodic f (q : ℤ) → L f = 0)
    (hm : ∀ j, 1 ≤ j → j ≤ k →
      (p : ℤ)^(T + (denominator q k).factorization p) ∣ L (fun x => x^j))
    (hq : 0 < q) (f : ℤ → ℤ) (hf : ∀ x, (p : ℤ)^T ∣ mixed q k f x) :
    (p : ℤ)^T ∣ L f := by
  refine transfer L hb hm hq f _ hf ?_
  intro z hz
  by_cases hx : z = 0
  · rw [hx]
    exact dvd_zero _
  have hn := denominator_ne_zero hq k
  have hnz := Int.natAbs_ne_zero.mpr hx
  rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hn hnz), Nat.factorization_mul hn hnz,
    Finsupp.add_apply] at hz
  rw [← Nat.cast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization hnz]
  omega

end TruthMines.Core.Algebra.MixedDifferences
