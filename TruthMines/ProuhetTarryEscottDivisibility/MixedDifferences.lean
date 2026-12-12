module

public import TruthMines.ProuhetTarryEscottDivisibility.PowerSums
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Periodic

/-!
# Mixed differences and divisibility

If the lists agree modulo q, the functional on test functions annihilates
q-periodic functions as well as the given monomials. It therefore annihilates
the kernel of the mixed difference with one step q and the other steps 1.
Surjectivity on integer-valued functions allows the same argument modulo any m.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n q k : ℕ} {a b : Fin n → ℤ}

/-- Agreement on every test function of period q. -/
def Balanced (a b : Fin n → ℤ) (q : ℕ) : Prop :=
  ∀ f : ℤ → ℤ, Periodic f (q : ℤ) → gap a b f = 0

private lemma period_one {f : ℤ → ℤ} (h : Periodic f 1) (x : ℤ) : f x = f 0 := by
  simpa using h.int_mul x 0

lemma balanced_one (a b : Fin n → ℤ) : Balanced a b 1 := by
  intro f hf
  have he : f = fun _ => f 0 := funext (period_one (by simpa using hf))
  rw [he]
  simp [gap]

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

private lemma mixed_monomial (q k : ℕ) (x : ℤ) :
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

private lemma gap_combination (a b : Fin n → ℤ) (d e : ℤ) (f g : ℤ → ℤ) :
    gap a b (d • f + e • g) = d * gap a b f + e * gap a b g := by
  simp only [gap, Pi.add_apply, Pi.smul_apply, int_smul, sum_add_distrib, ← mul_sum]
  ring

private lemma zero_of_mixed_zero (hm : Moments a b) (hb : Balanced a b q)
    (hq : 0 < q) (hk : k < n) (f : ℤ → ℤ) (hf : mixed q k f = 0) :
    gap a b f = 0 := by
  induction k generalizing f with
  | zero =>
    apply hb
    intro x
    exact sub_eq_zero.mp (congrFun hf x)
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
    have he := ih (by omega) _ hz
    have hg : gap a b g = 0 := hm.vanish hk
    rw [gap_combination, hg, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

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

/-- Transfer a pointwise divisibility through the moment and residue constraints. -/
theorem Moments.dvd_gap (hm : Moments a b) (hb : Balanced a b q)
    (hq : 0 < q) (hk : k < n) (f : ℤ → ℤ) (m : ℤ)
    (hf : ∀ x, m ∣ mixed q k f x) : m ∣ gap a b f := by
  choose u hu using hf
  obtain ⟨g, hg⟩ := (((step_surjective (q := 1) (by decide)).iterate k).comp
    (step_surjective hq)) u
  change mixed q k g = u at hg
  have hz : mixed q k ((1 : ℤ) • f + (-m) • g) = 0 := by
    ext x
    simp only [mixed, fwdDiff_add, fwdDiff_const_smul, fwdDiff_iter_add,
      fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, int_smul, Pi.zero_apply]
    change 1 * mixed q k f x + -m * mixed q k g x = 0
    rw [hg, hu]
    ring
  have he := zero_of_mixed_zero hm hb hq hk _ hz
  rw [gap_combination, one_mul, neg_mul, ← sub_eq_add_neg] at he
  exact ⟨gap a b g, sub_eq_zero.mp he⟩

/-- A full period of matched residue counts contributes a factor q in addition
to the factorial divisor. -/
theorem Moments.factorial_mul_dvd {a b : Fin (k+1) → ℤ} (hm : Moments a b)
    (hb : Balanced a b q) (hq : 0 < q) :
    (q : ℤ) * k.factorial ∣ constant a b := by
  have h := hm.dvd_gap hb hq (Nat.lt_succ_self k) (fun t => t ^ (k+1))
    ((q : ℤ) * (k+1).factorial) (fun x => dvd_of_eq (mixed_monomial q k x).symm)
  rw [hm.next_gap (Nat.succ_pos k), Nat.factorial_succ, Nat.cast_mul] at h
  have hi : (↑(k+1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  apply (mul_dvd_mul_iff_left hi).mp
  have hm' := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ (k+1+1))
  rw [← mul_assoc ((-1 : ℤ) ^ (k+1+1)), ← mul_assoc ((-1 : ℤ) ^ (k+1+1)),
    ← pow_add, Even.neg_one_pow ⟨k+1+1, rfl⟩, one_mul] at hm'
  rwa [mul_left_comm] at hm'

end TruthMines.ProuhetTarryEscottDivisibility
