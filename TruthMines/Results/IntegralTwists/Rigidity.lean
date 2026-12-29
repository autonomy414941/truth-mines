module

public import TruthMines.Results.IntegralTwists.Symmetry

/-!
# Rigidity of affine families of collisions

If P(ax+b) = w P(x), comparing leading terms gives w = a^n.
If w ≠ 1 the affine map has a fixed point which is a root of P.
Simplicity of that root gives w = a by differentiation. Over the
rationals this leaves only slopes 1 and −1.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {a b w : ℚ} {p : ℚ[X]}

private lemma affine_lead (hn : 2 ≤ p.natDegree) (hw : w ≠ 0)
    (h : p.comp (C a * X + C b) = C w * p) : a^p.natDegree = w := by
  have ha : a ≠ 0 := by
    rintro rfl
    have hg := congrArg natDegree h
    rw [natDegree_C_mul hw, natDegree_comp, map_zero, zero_mul, zero_add,
      natDegree_C, mul_zero] at hg
    omega
  have hd : (C a * X + C b).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul ha, natDegree_X]
  have hl : (C a * X + C b).leadingCoeff = a := by
    rw [leadingCoeff,hd,coeff_add,coeff_C_mul,coeff_X,coeff_C]; simp
  have hg := congrArg leadingCoeff h
  rw [leadingCoeff_comp (by omega : (C a * X + C b).natDegree ≠ 0),
    hl, leadingCoeff_mul, leadingCoeff_C, mul_comm w] at hg
  exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (by omega : 0 < p.natDegree))) hg

private lemma affine_unit (hp : p.Separable) (hn : 2 ≤ p.natDegree) (hw : w ≠ 0)
    (h : p.comp (C a * X + C b) = C w * p) :
    |a| = 1 ∧ |w| = 1 := by
  have ht := affine_lead hn hw h
  suffices hu : |a| = 1 by rw [← ht, abs_pow, hu, one_pow]; exact ⟨rfl,rfl⟩
  by_cases hw' : w = 1
  · apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega : p.natDegree ≠ 0)).mp
    rw [← abs_pow, ht, hw', abs_one]
  have ha : a ≠ 1 := fun e => hw' (by rw [← ht, e, one_pow])
  let c := b/(1-a)
  have hc : a*c+b = c := by unfold c; field_simp; ring
  have hh := congrArg (eval c) h
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hc] at hh
  have hz : p.eval c = 0 := by
    by_contra he
    exact hw' (mul_right_cancel₀ he (hh.symm.trans (one_mul _).symm))
  have hd : p.derivative.eval c ≠ 0 := hp.eval₂_derivative_ne_zero (RingHom.id _) hz
  have hd' := congrArg (eval c) (congrArg derivative h)
  simp only [derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C,
    eval_mul, eval_comp, eval_add, eval_C, eval_X, mul_one, add_zero, hc] at hd'
  have he := mul_right_cancel₀ hd hd'
  have he' : a^(p.natDegree-1) = 1 := by
    apply mul_right_cancel₀ (show a ≠ 0 by rw [he]; exact hw)
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ht, one_mul, he]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega : p.natDegree-1 ≠ 0)).mp
    (by rw [← abs_pow, he', abs_one])

def rational (F : ℤ[X]) := F.map (algebraMap ℤ ℚ)

lemma rational_eval (F : ℤ[X]) (x : ℤ) :
    (rational F).eval (x : ℚ) = ↑(F.eval x) :=
  eval_map_apply (algebraMap ℤ ℚ) x

lemma rational_degree (F : ℤ[X]) : (rational F).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective F

variable {F : ℤ[X]} {k y v : ℕ} {u x z : ℤ}

def ratio (k y v : ℕ) (u : ℤ) : ℚ := u * (v : ℚ)^k / (y : ℚ)^k

theorem affine_collision (hF : Simple F) (hn : 2 ≤ F.natDegree)
    (hk : k ≠ 0) (hy : 0 < y) (hv : 0 < v) (hu : Sign k u)
    (hx : Side F k x) (hz : Side F k z) (hl : (z : ℚ) = a*x+b)
    (h : (rational F).comp (C a * X + C b) = C (ratio k y v u) * rational F) :
    y = v ∧ x = z := by
  have hm : 2 ≤ (rational F).natDegree := by rwa [rational_degree]
  have hab : |(u : ℚ)| = 1 := by exact_mod_cast hu.abs
  have hr : |ratio k y v u| = (v : ℚ)^k / (y : ℚ)^k := by
    rw [ratio, abs_div, abs_mul, hab, one_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
  have hw : ratio k y v u ≠ 0 := abs_ne_zero.mp (by rw [hr]; positivity)
  obtain ⟨ha,hw'⟩ := affine_unit hF hm hw h
  rw [hr, div_eq_one_iff_eq (by positivity), pow_left_inj₀ (by positivity) (by positivity) hk] at hw'
  have he : y = v := by exact_mod_cast hw'.symm
  subst v
  refine ⟨rfl,?_⟩
  rcases (abs_eq zero_le_one).mp ha with rfl | rfl
  · have hh := affine_lead hm hw h
    rw [one_pow] at hh
    have hb : b = 0 := by
      apply no_period (p := rational F) (by omega)
      intro t
      have ht := congrArg (eval t) h
      simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X, ← hh, one_mul] using ht
    rw [one_mul,hb,add_zero] at hl
    exact Int.cast_injective hl.symm
  · have hm' : Mirror F k (x+z) := by
      refine ⟨u,hu,?_⟩
      intro i
      have heval := congrArg (eval (i : ℚ)) h
      simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,rational_eval] at heval
      have heq : -1 * (i : ℚ) + b = ((x+z-i : ℤ) : ℚ) := by push_cast; linarith
      have hq : ratio k y y u = u := by unfold ratio; field_simp
      rw [heq, rational_eval, hq] at heval
      exact_mod_cast heval
    have := hx _ hm'
    have := hz _ hm'
    omega

end IntegralTwists
