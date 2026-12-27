module

public import TruthMines.Results.RingSpinMoments.Statement.Radial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A local pole of the radial equation must lie at a multiple zero. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {g b p q : ℂ[X]} {a : ℂ}

private lemma scale_ne {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (2:ℂ) * k + i ≠ 0 := by
  exact_mod_cast (show 2 * k + i ≠ 0 by omega)

private lemma peel (u v w : ℂ[X]) {k : ℕ} (hk : 0 < k) (hv : v.eval a ≠ 0)
    (hu : u.eval a = 2*k*v.eval a) (ha : q.eval a = 0)
    (e : g*u + (X-C a)*derivative g*v = (X-C a)*q*w) :
    g.eval a = 0 ∧ (derivative g).eval a = 0 ∧
      ((derivative q).eval a = 0 → (derivative (derivative g)).eval a = 0) := by
  have h₀ := congrArg (eval a) e
  simp [hu] at h₀
  have g₀ : g.eval a = 0 := by
    simpa [hk.ne', hv] using h₀
  have e₁ := congrArg (derivative (R := ℂ)) e
  simp only [map_add, derivative_mul, map_sub, derivative_X, derivative_C,
    sub_zero, one_mul] at e₁
  have h₁ := congrArg (eval a) e₁
  simp [g₀, hu, ha] at h₁
  have g₁ : (derivative g).eval a = 0 := by
    apply (mul_eq_zero.mp (show (derivative g).eval a * ((2*k+1)*v.eval a) = 0 from
      by rw [← h₁]; ring)).resolve_right
    exact mul_ne_zero (by simpa using scale_ne hk 1) hv
  refine ⟨g₀,g₁,fun hq => ?_⟩
  have h₂ := congrArg (fun t => eval a (derivative t)) e₁
  simp [derivative_mul, g₀, g₁, hu, ha, hq] at h₂
  apply (mul_eq_zero.mp (show (derivative (derivative g)).eval a * ((2*k+2)*v.eval a) = 0 from
    by rw [← h₂]; ring)).resolve_right
  exact mul_ne_zero (by simpa using scale_ne hk 2) hv

private lemma log_deriv (a : ℂ) (k : ℕ) (r : ℂ[X]) :
    (X-C a) * derivative ((X-C a)^k * r) =
    (X-C a)^k * (C (k:ℂ) * r + (X-C a)*derivative r) := by
  rcases k with _ | k
  · simp
  rw [derivative_mul, derivative_pow_succ, derivative_X_sub_C]
  simp only [Nat.cast_succ, pow_succ]
  ring

lemma Solves.pole (h : Solves g b p q) (hn : q ≠ 0) (hc : IsCoprime p q)
    (ha : q.eval a = 0) :
    g.eval a = 0 ∧ (derivative g).eval a = 0 ∧
      ((derivative q).eval a = 0 → (derivative (derivative g)).eval a = 0) := by
  have hp : p.eval a ≠ 0 := by
    obtain ⟨i,j,he⟩ := hc
    intro hz
    have ho := congrArg (eval a) he
    simp [ha,hz] at ho
  let k := q.rootMultiplicity a
  have hk : 0 < k := (rootMultiplicity_pos hn).mpr ha
  obtain ⟨r, he, hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hn a
  change q = (X-C a)^k * r at he
  have hv : eval a (p*r) ≠ 0 := (eval_mul.trans_ne <|
    mul_ne_zero hp (show eval a r ≠ 0 from fun hu => hr (dvd_iff_isRoot.mpr hu)))
  let t := X-C a
  let u := 2*p*(C (k:ℂ)*r+t*derivative r) - 2*derivative p*t*r
  apply peel u (p*r) (-b*r) hk hv (by simp [u,t]; ring) ha
  have hd : t * derivative q = t^k * (C (k:ℂ)*r+t*derivative r) := by
    rw [he]; exact log_deriv a k r
  apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a))
  change t^k * (g*u + t*derivative g*(p*r)) = t^k * (t*q*(-b*r))
  unfold Solves radial at h
  unfold u
  change q = t^k * r at he
  linear_combination -t*h + -2*g*p*hd + (2*g*derivative p*t -
    derivative g*p*t - b*t*q)*he

end TruthMines.Results.RingSpinMoments
