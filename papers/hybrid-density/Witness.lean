import TruthMines.Results.HybridDensity.Statement
import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Completion
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TruthMines.Results.HybridDensity.Series
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A nonempty analytic test for log-free hybrid density

Standalone verification on primitive nonprincipal Dirichlet characters.
The square model has degree two and counts each zero of the degree-one
function twice. This checks the conventions, finite order and the
logarithmic prime-power hypothesis. No density estimate or zero-location
theorem is used to build the models.
-/

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open TruthMines.Results.HybridDensity
open Complex DirichletCharacter ArithmeticFunction Filter
open scoped ComplexConjugate Classical Topology
noncomputable section
namespace DirichletWitness

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem analytic (h : χ ≠ 1) :
    Differentiable ℂ (normalizedCompletion χ) := by
  have hp : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  exact ((differentiable_id.div_const _).const_cpow (.inl hp)).mul
    (differentiable_completedLFunction h)

lemma conj_nat_pow (q : ℕ) (s : ℂ) : conj ((q : ℂ) ^ conj s) = (q : ℂ) ^ s := by
  have ha : (q : ℂ).arg ≠ Real.pi := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  simpa only [map_natCast] using (Complex.conj_cpow (q : ℂ) s ha).symm

theorem conj_right (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    LFunction χ⁻¹ s = conj (LFunction χ (conj s)) := by
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ (show 1 < (conj s).re from hs)]
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_nat_pow,
    ← MulChar.star_eq_inv, MulChar.star_apply]
  rfl

theorem reflection (h : χ ≠ 1) (s : ℂ) :
    normalizedCompletion χ⁻¹ s = conj (normalizedCompletion χ (conj s)) := by
  let g : ℂ → ℂ := fun z => conj (normalizedCompletion χ (conj z))
  have hd : Differentiable ℂ g := by
    intro z
    simpa only [Function.comp_def, starRingEnd_self_apply, g] using
      (analytic h (conj z)).conj_conj
  have hI : χ⁻¹ ≠ 1 := inv_ne_one.mpr h
  have heq : normalizedCompletion χ⁻¹ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    have hz' : 1 < z.re := hz
    have h0 : 0 < z.re := by linarith
    dsimp only [g]
    rw [normalizedCompletion_eq _ h0,
      normalizedCompletion_eq _ (show 0 < (conj z).re from h0),
      archFactor, archFactor, gammaFactor_inv, gammaFactor_conj, conj_right _ _ hz',
      show conj z / 2 = conj (z / 2) by rw [map_div₀, map_ofNat], map_mul, map_mul, conj_nat_pow]
    simp
  have hl : AnalyticOnNhd ℂ (normalizedCompletion χ⁻¹) Set.univ := fun z _ => (analytic hI).analyticAt z
  have hr : AnalyticOnNhd ℂ g Set.univ := fun z _ => hd.analyticAt z
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnected_univ (Set.mem_univ _) heq (Set.mem_univ s)

local instance (x : Twist) : NeZero x.q := ⟨x.pos.ne'⟩

def model : Family 1 where
  a := (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  b := (ArithmeticFunction.moebius : ArithmeticFunction ℂ)
  twists := {x | x.χ ≠ 1}
  conductor x := x.q
  shift x _ := if x.χ.Even then 0 else 1
  root x := rootNumber x.χ
  «Λ» x := normalizedCompletion x.χ

theorem ordinary (x : Twist) (hx : x.χ ≠ 1) (s : ℂ) : model.L x s = LFunction x.χ s := by
  have hq : x.q ≠ 1 := fun he => hx (level_one' _ he)
  have hp : (x.q : ℂ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have ha : (x.q : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  rw [Family.L, LFunction_eq_completed_div_gammaFactor _ _ (.inr hq)]
  simp only [model, normalizedCompletion, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, Complex.ofReal_natCast, neg_div, cpow_neg]
  rw [mul_right_comm _ (completedLFunction x.χ s) ((x.q : ℂ) ^ (s / 2))⁻¹, mul_inv_cancel₀ ha, one_mul, div_eq_mul_inv]
  by_cases he : x.χ.Even <;> simp [gammaFactor, he]

theorem assemble (growth : ∀ (x : Twist), x.χ ≠ 1 → ∃ (b : ℝ) (m : ℕ), 0 < b ∧
    ∀ s : ℂ, ‖LFunction x.χ s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ m)) :
    model.Admissible := by
  refine ⟨isMultiplicative_zeta.natCast, isMultiplicative_moebius.intCast,
    coe_zeta_mul_coe_moebius, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k hk
    simp [model, moebius_apply_prime_pow hp (show k ≠ 0 by omega), hk.ne']
  · intro δ hδ
    refine (Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + δ by linarith)).congr ?_
    intro n
    by_cases hn : n = 0 <;> simp [model, zeta_apply, hn, Real.zero_rpow (by linarith : 1 + δ ≠ 0)]
  · refine ⟨1, le_rfl, fun x _ => ?_⟩
    simp [model, x.pos]
  · refine ⟨{0, 1}, fun x _ _ => ?_⟩
    by_cases he : x.χ.Even <;> norm_num [model, he]
  · exact fun _ hx => analytic hx
  · intro x hx
    obtain ⟨b, m, hb, hh⟩ := growth x hx
    exact ⟨b, m, hb, fun s => by rw [ordinary x hx]; exact hh s⟩
  · intro x hx s hs
    rw [ordinary x hx, LFunction_eq_LSeries _ hs]
    refine (LSeriesHasSum_congr _ _ (g := fun n : ℕ => x.χ n) ?_).mpr
      (x.χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
    intro n hn
    simp [model, zeta_apply, hn]
  · exact fun x _ => norm_rootNumber x.χ x.primitive
  · intro x hx s
    change normalizedCompletion x.χ s = rootNumber x.χ * conj (normalizedCompletion x.χ _)
    rw [normalizedCompletion_fe x.primitive, reflection hx]
    simp

theorem nonempty : model.twists.Nonempty := by
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (show (-1 : ZMod 3) ≠ 1 by decide)
  have hn : χ ≠ 1 := fun h => hχ (by rw [h]; exact MulChar.one_apply isUnit_one.neg)
  have hp : χ.IsPrimitive := by
    rw [isPrimitive_def]
    exact ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ χ.conductor_dvd_level).resolve_left
      (mt eq_one_iff_conductor_eq_one.mpr hn)
  exact ⟨⟨3, by decide, χ, hp⟩, hn⟩

open MeasureTheory in
theorem normGamma {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem gammaBound : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, 1 / 2 ≤ s.re →
    ‖Gamma s‖ ≤ Real.exp (B * ‖s‖ ^ 2) := by
  have hh : ContinuousOn Real.Gamma (Set.Icc (1/2 : ℝ) (3/2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx => by
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hx.1)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let B := 1 + 4 * |A|
  have hb : 1 ≤ B := by unfold B; linarith [abs_nonneg A]
  have aux (n : ℕ) (x : ℝ) (h : 1/2 ≤ x) (k : x ≤ 1/2 + n) :
      Real.Gamma x ≤ Real.exp (B * x ^ 2) := by
    induction n generalizing x with
    | zero =>
      have hk : x ≤ 3 / 2 := by norm_num at k; linarith
      refine (le_abs_self _).trans ((hA x ⟨h,hk⟩).trans ?_)
      refine le_trans ?_ (Real.add_one_le_exp _)
      have hx : 1 / 4 ≤ x ^ 2 := by nlinarith
      have hb' := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ B)
      unfold B at *
      linarith [le_abs_self A, abs_nonneg A]
    | succ n ih =>
      by_cases hk : x ≤ 3 / 2
      · refine (le_abs_self _).trans ((hA x ⟨h,hk⟩).trans ?_)
        refine le_trans ?_ (Real.add_one_le_exp _)
        have hx : 1 / 4 ≤ x ^ 2 := by nlinarith
        have hb' := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ B)
        unfold B at *
        linarith [le_abs_self A, abs_nonneg A]
      push_cast at k
      have he : Real.Gamma x = (x-1)*Real.Gamma (x-1) := by
        simpa using Real.Gamma_add_one (s := x-1) (by linarith)
      rw [he]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (x-1) (by linarith) (by linarith))
        (by linarith)) ?_
      refine le_trans (mul_le_mul_of_nonneg_right
        (show x - 1 ≤ Real.exp (x - 1) by linarith [Real.add_one_le_exp (x-1)])
        (Real.exp_pos _).le) ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (by linarith : 0 ≤ B-1) (by linarith : 0 ≤ 2*x-1)]
  refine ⟨B,hb,fun s hs => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  refine (normGamma (by linarith : 0 < s.re)).trans ((aux n _ hs (by linarith)).trans ?_)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by nlinarith [re_le_norm s]) (by linarith)

theorem trigBound (w : ℂ) :
    ‖sin w‖ ≤ Real.exp ‖w‖ ∧ ‖cos w‖ ≤ Real.exp ‖w‖ := by
  have h (z : ℂ) : ‖Complex.exp (z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa using re_le_norm (z*I)
  have hn := h (-w)
  rw [norm_neg] at hn
  constructor
  · rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
    linarith [norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I)),h w]
  · rw [Complex.cos, norm_div, norm_ofNat]
    linarith [norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I)),h w,hn]

omit [NeZero q] in
theorem realRatio (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 0 < s.re) :
    ‖gammaFactor χ⁻¹ s * (gammaFactor χ (1-s))⁻¹‖ ≤
    ‖Gammaℂ s‖ * Real.exp ‖(Real.pi : ℂ) * s / 2‖ := by
  have hy (n : ℕ) : s ≠ -n := by
    intro h
    rw [h] at hs
    simp at hs
    exact (Nat.cast_nonneg n).not_gt hs
  have hy' := gammaFactor_ne_of_re_pos χ hs
  rw [gammaFactor_inv]
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def] at hy'
    rw [he.gammaFactor_def,he.gammaFactor_def,inv_Gammaℝ_one_sub hy, ← mul_assoc,
      mul_comm (Gammaℝ s), mul_assoc, mul_inv_cancel₀ hy', mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (trigBound _).2 (norm_nonneg _)
  · rw [ho.gammaFactor_def] at hy'
    rw [ho.gammaFactor_def,ho.gammaFactor_def,show 1-s+1=2-s by ring,
      inv_Gammaℝ_two_sub hy, ← mul_assoc, mul_comm (Gammaℝ (s+1)), mul_assoc,
      mul_inv_cancel₀ hy', mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (trigBound _).1 (norm_nonneg _)

theorem sideEq (h : χ ≠ 1) (hp : χ.IsPrimitive) (s : ℂ) (hs : 0 < s.re) :
    LFunction χ (1-s) =
      (q:ℂ)^(s-1/2) * rootNumber χ * LFunction χ⁻¹ s *
        (gammaFactor χ⁻¹ s * (gammaFactor χ (1-s))⁻¹) := by
  have hn : q ≠ 1 := fun he => h (level_one' _ he)
  have h0 : s ≠ 0 := by intro he; simp [he] at hs
  have hne := gammaFactor_ne_of_re_pos χ⁻¹ hs
  rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hn), hp.completedLFunction_one_sub,
    LFunction_eq_completed_div_gammaFactor _ s (.inl h0)]
  field_simp

theorem rightSide (h : χ ≠ 1) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖LFunction χ s‖ ≤ (4*(q:ℝ)+2) * (1+‖s‖)^2 := by
  have ha := norm_poleFreeLFunction_le_of_re χ (by linarith : 0 < s.re)
    (show 1 ≤ 4 * (q:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) q])
    (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  simpa [poleFreeLFunction, h, add_comm (1:ℝ)] using ha

theorem leftSide (h : χ ≠ 1) (hp : χ.IsPrimitive)
    {B : ℝ} (hB : 1 ≤ B)
    (hG : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖Gamma w‖ ≤ Real.exp (B * ‖w‖ ^ 2))
    (s : ℂ) (hs : 1 / 2 ≤ s.re) (V : ℝ) (hV : 1 ≤ V) (hv : ‖s‖ ≤ V) :
    ‖LFunction χ (1-s)‖ ≤ Real.exp ((18*(q:ℝ)+B+15)*V^2) := by
  have vsq : V ≤ V^2 := by nlinarith
  have v1 : 1 ≤ V^2 := hV.trans vsq
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq' : (0:ℝ) < q := by linarith
  have hu : 0 < s.re := by linarith
  have hpow : ‖(q:ℂ)^(s-1/2)‖ ≤ Real.exp ((q:ℝ) * V^2) := by
    rw [show (q:ℂ)=((q:ℝ):ℂ) by simp, norm_cpow_eq_rpow_re_of_pos hq',
      Real.rpow_def_of_pos hq', Real.exp_le_exp]
    have h' : (s-1/2).re = s.re - 1/2 := by norm_num [div_ofNat_re]
    rw [h']
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos hq'])
      (by linarith [re_le_norm s]) (by linarith) hq'.le
  have hd : ‖LFunction χ⁻¹ s‖ ≤ Real.exp ((16*(q:ℝ)+8) * V^2) := by
    refine (rightSide (inv_ne_one.mpr h) _ hs).trans (le_trans ?_ (Real.add_one_le_exp _))
    have hsq : (1+‖s‖)^2 ≤ 4*V^2 := by nlinarith [norm_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 4*(q:ℝ)+2)]
  have ha : ‖Gammaℂ s‖ ≤ Real.exp ((B+2)*V^2) := by
    rw [Gammaℂ_def, norm_mul, norm_mul, norm_ofNat]
    have hpi := Real.pi_gt_three
    have hx : ‖(2 * (Real.pi:ℂ)) ^ (-s)‖ ≤ 1 := by
      rw [show 2*(Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h2 : (2:ℝ) * ‖(2 * (Real.pi:ℂ)) ^ (-s)‖ ≤ Real.exp (2 * V^2) := by
      linarith [Real.add_one_le_exp (2 * V^2)]
    refine le_trans (mul_le_mul h2 (hG _ hs) (norm_nonneg _) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left
      (show ‖s‖^2 ≤ V^2 by nlinarith [norm_nonneg s]) (by linarith : 0 ≤ B)]
  have ht : Real.exp ‖(Real.pi:ℂ) * s / 2‖ ≤ Real.exp (2 * V^2) := by
    rw [Real.exp_le_exp, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    nlinarith [Real.pi_lt_four, norm_nonneg s]
  rw [sideEq h hp s hu, norm_mul, norm_mul, norm_mul, norm_rootNumber χ hp, mul_one]
  refine le_trans (mul_le_mul (mul_le_mul hpow hd (norm_nonneg _) (Real.exp_pos _).le)
    ((realRatio χ s hu).trans (mul_le_mul ha ht (Real.exp_pos _).le (Real.exp_pos _).le))
    (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hq'.le (sq_nonneg V)]

theorem checked : model.Admissible := by
  apply assemble
  intro x hx
  obtain ⟨B, hB, hG⟩ := gammaBound
  have hq : (0 : ℝ) < x.q := by exact_mod_cast x.pos
  refine ⟨18*(x.q:ℝ)+B+15,2,by linarith,fun s => ?_⟩
  rcases le_total (1 / 2) s.re with hs | hs
  · refine (rightSide hx s hs).trans (le_trans ?_ (Real.add_one_le_exp _))
    nlinarith [mul_le_mul_of_nonneg_right (by linarith :
      (4*(x.q:ℝ)+2) ≤ 18*(x.q:ℝ)+B+15) (sq_nonneg (1+‖s‖))]
  · have h := leftSide hx x.primitive hB hG (1-s) (by simp; linarith) (1+‖s‖)
      (by simp) (by simpa using norm_sub_le (1:ℂ) s)
    simpa using h

open Finset

def squareModel : Family 2 where
  a := model.a * model.a
  b := model.b * model.b
  twists := model.twists
  conductor x := model.conductor x ^ 2
  shift x _ := model.shift x 0
  root x := model.root x ^ 2
  «Λ» x s := (model.Λ x s) ^ 2

theorem squareOrd (x : Twist) (s : ℂ) : squareModel.L x s = (model.L x s)^2 := by
  simp only [Family.L,squareModel,Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_one, Complex.ofReal_pow, mul_pow]
  have h : 0 ≤ model.conductor x := by simp [model]
  rw [sq ((model.conductor x:ℝ):ℂ), Complex.mul_cpow_ofReal_nonneg h h, ← sq]

theorem convFormula {p : ℕ} (hp : p.Prime) (k : ℕ) (u : ArithmeticFunction ℂ) :
    (u * u) (p^k) = ∑ i ∈ range (k+1), u (p^i) * u (p^(k-i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => u a * u b), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : p^k / p^i = p^(k-i) := by
    have hm : p^k = p^(k-i) * p^i := by rw [← pow_add, Nat.sub_add_cancel hik]
    rw [hm, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  rw [he]

theorem normSqSeries (g : ArithmeticFunction ℂ) (n : ℕ) :
    ‖(g*g) n‖ ≤ (absolute g * absolute g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, absolute_apply]

theorem sqAdmissible : squareModel.Admissible := by
  have h := checked
  refine ⟨h.mult.mul h.mult,h.invMult.mul h.invMult, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change model.a * model.a * (model.b * model.b) = 1
    rw [mul_mul_mul_comm, h.inverse, one_mul]
  · intro p hp k hk
    change (model.b * model.b) (p^k) = 0
    rw [convFormula hp]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : 1 < i
    · rw [h.localDegree p hp _ hi, zero_mul]
    · rw [h.localDegree p hp (k-i) (by omega), mul_zero]
  · intro δ hδ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.mean.mul h.mean δ hδ)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (normSqSeries _ n) _) (by positivity)
  · refine ⟨1, le_rfl, fun x _ => ?_⟩
    have := x.pos
    simp only [squareModel, model, one_mul, le_rfl, and_true]
    positivity
  · obtain ⟨S,hS⟩ := h.arch
    exact ⟨S,fun x hx _ => hS x hx 0⟩
  · exact fun x hx => (h.entire _ hx).pow 2
  · intro x hx
    obtain ⟨b,m,hb,hh⟩ := h.finiteOrder x hx
    refine ⟨2*b,m,by positivity,fun s => ?_⟩
    rw [squareOrd, norm_pow, mul_assoc, two_mul, Real.exp_add, sq]
    exact mul_self_le_mul_self (norm_nonneg _) (hh s)
  · intro x hx s hs
    change LSeriesHasSum (twist x ⇑(model.a * model.a)) s (squareModel.L x s)
    rw [← twist_product, squareOrd, sq]
    have hs' : LSeriesHasSum (twist x model.a) s (model.L x s) := h.series x hx _ hs
    exact hs'.convolution hs'
  · intro x hx
    change ‖model.root x ^ 2‖ = 1
    rw [norm_pow, h.unit x hx, one_pow]
  · intro x hx s
    simp only [squareModel, h.reflection x hx s, mul_pow, map_pow]

theorem primeSum (N : ℕ) (hN : 0 < N) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    ∑ p ∈ S, Real.log (p : ℝ)/(p:ℝ) ≤ 2 * Real.log N := by
  let F := N.factorial
  have hf : F ≠ 0 := Nat.factorial_ne_zero _
  have hnf : (0:ℝ) < N := by exact_mod_cast hN
  have hsum : (∑ p ∈ F.primeFactors, (F.factorization p:ℝ)*Real.log p) = Real.log F := by
    have hp (p : ℕ) (h : p ∈ F.primeFactors) : 0 < (p:ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
    calc
      _ = ∑ p ∈ F.primeFactors, Real.log ((p:ℝ)^F.factorization p) := by
        simp only [Real.log_pow]
      _ = Real.log (∏ p ∈ F.primeFactors, (p:ℝ)^F.factorization p) :=
        (Real.log_prod (fun p h => pow_ne_zero _ (hp p h).ne')).symm
      _ = _ := by
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hf).symm
  have hS : S ⊆ F.primeFactors := by
    intro p h
    obtain ⟨hp,hpN⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_factorial hp.pos hpN,hf⟩
  have hlog : Real.log F ≤ (N:ℝ)*Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast N.factorial_le_pow)
  apply le_of_mul_le_mul_left _ hnf
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ S, (2:ℝ)*((F.factorization p:ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p h
      obtain ⟨hp,hpN⟩ := hs p h
      have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hv : N / p ≤ F.factorization p := by
        unfold F
        rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
        simpa using Finset.single_le_sum (f := fun i : ℕ => N / p ^ i)
          (fun i _ => Nat.zero_le _) (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp)
      have hn : N ≤ 2 * F.factorization p * p := by
        have h1 : 1 ≤ N / p := Nat.div_pos hpN hp.pos
        have h2 : N < (N/p+1)*p := by
          have := Nat.mod_lt N hp.pos
          nlinarith [Nat.mod_add_div N p]
        exact le_trans h2.le (Nat.mul_le_mul_right p (by omega))
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have hr : (N:ℝ) ≤ 2 * (F.factorization p:ℝ) * p := by exact_mod_cast hn
      rw [← mul_div_assoc, div_le_iff₀ hpp]
      exact (mul_le_mul_of_nonneg_right hr hl).trans_eq (by ring)
    _ ≤ ∑ p ∈ F.primeFactors, (2:ℝ)*((F.factorization p:ℝ)*Real.log p) := by
      refine sum_le_sum_of_subset_of_nonneg hS fun p h _ => ?_
      have hl := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le :
        1 ≤ (p:ℝ))
      positivity
    _ ≤ _ := by rw [← Finset.mul_sum,hsum]; linarith

theorem localCoeff {u : ArithmeticFunction ℂ} (hu : ∀ n, ‖u n‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : ‖(u*u) (p^k)‖ ≤ (k:ℝ)+1 := by
  rw [convFormula hp]
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ _i ∈ range (k+1), (1:ℝ)) = k+1 := by simp
  apply le_trans _ h.le
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact (mul_le_mul (hu _) (hu _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

def envelope (k : ℕ) := (k:ℝ)^3*(1/2:ℝ)^k

theorem env_sum : Summable envelope := by
  exact summable_pow_mul_geometric_of_norm_lt_one 3 (by norm_num : ‖(1/2:ℝ)‖ < 1)

theorem boundMass {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    mass squareModel p k * Real.log ((p:ℝ)^k) ≤
    (16 * (Real.log p / p)) * envelope k := by
  have h1 : ∀ n, ‖model.a n‖ ≤ 1 := by
    intro n
    by_cases hn : n=0 <;> simp [model, zeta_apply,hn]
  have h2 : ∀ n, ‖model.b n‖ ≤ 1 := by
    intro n
    rcases moebius_eq_or n with h | h | h <;> simp [model,h]
  have h3 := localCoeff h1 hp k
  have h4 := localCoeff h2 hp k
  have kk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hu : ‖squareModel.a (p^k)‖^2 + ‖squareModel.b (p^k)‖^2 ≤ 8 * (k:ℝ)^2 := by
    change ‖(model.a * model.a) (p^k)‖^2 + ‖(model.b * model.b) (p^k)‖^2 ≤ _
    nlinarith [sq_le_sq' (show -((k:ℝ)+1) ≤ ‖(model.a * model.a) (p^k)‖ by
      linarith [norm_nonneg ((model.a * model.a) (p^k))]) h3,
      sq_le_sq' (show -((k:ℝ)+1) ≤ ‖(model.b * model.b) (p^k)‖ by
      linarith [norm_nonneg ((model.b * model.b) (p^k))]) h4]
  have hd : (p:ℝ) * 2^k ≤ 2 * (p:ℝ)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) pp j)
      (by linarith : (0:ℝ) ≤ p)]
  rw [mass,Real.log_pow]
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu (by positivity))
    (mul_nonneg (by positivity) hl)) ?_
  rw [envelope, div_pow, one_pow]
  have hp' : 0 < (p:ℝ) := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (k:ℝ)^3 * Real.log p)]

theorem boundPrimes : ∃ A : ℝ, 1 ≤ A ∧ PrimeBound squareModel A := by
  let C := ∑' k : ℕ, envelope k
  have henv (k : ℕ) : 0 ≤ envelope k := by unfold envelope; positivity
  have hc : 0 ≤ C := tsum_nonneg henv
  refine ⟨32*C+1,by linarith,fun R hR S hS => ?_⟩
  let P := S.image Prod.fst
  let K := S.image Prod.snd
  let N := ⌊Real.exp R⌋₊
  have hn : 0 < N := Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hR.le)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≤ N := by
    intro p hp
    obtain ⟨⟨a,k⟩,hh,he⟩ := mem_image.mp hp
    change a = p at he
    subst a
    obtain ⟨hp,hk,hr⟩ := hS _ hh
    have hp' : p.Prime := hp
    refine ⟨hp',Nat.le_floor ?_⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
    change Real.log ((p:ℝ)^k) ≤ R at hr
    exact (show (p:ℝ) ≤ p^k by
      simpa using pow_le_pow_right₀ (by exact_mod_cast hp'.one_le : (1:ℝ) ≤ p) hk).trans
        ((Real.log_le_iff_le_exp (pow_pos hp0 _)).mp hr)
  have hpL (p : ℕ) (h : p ∈ P) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (hP p h).1.one_le)
  have hf : S ⊆ P ×ˢ K := fun i h =>
    mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  have hnr : Real.log N ≤ R := (Real.log_le_iff_le_exp (by exact_mod_cast hn :
    (0:ℝ) < N)).mpr (Nat.floor_le (Real.exp_pos R).le)
  calc
    _ ≤ ∑ i ∈ S, 16 * (Real.log i.1 / i.1) * envelope i.2 :=
      sum_le_sum fun i hi => boundMass (hS _ hi).1 (hS _ hi).2.1
    _ ≤ ∑ i ∈ P ×ˢ K, 16 * (Real.log i.1 / i.1) * envelope i.2 := by
      refine sum_le_sum_of_subset_of_nonneg hf fun i hi _ => ?_
      have := hpL i.1 (mem_product.mp hi).1
      have := henv i.2
      positivity
    _ = 16*(∑ p ∈ P, Real.log p / p) * ∑ k ∈ K, envelope k := by
      rw [Finset.sum_product, Finset.mul_sum _ _ (16:ℝ), Finset.sum_mul]
      exact sum_congr rfl (fun p _ => (mul_sum K envelope (16 * (Real.log p / p))).symm)
    _ ≤ 16*(2*R)*C := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((primeSum N hn P hP).trans
        (by linarith)) (by norm_num)) (env_sum.sum_le_tsum K (fun k _ => henv k))
        (sum_nonneg (fun i _ => henv i)) (by positivity)
    _ ≤ _ := by linarith

theorem witnessed : (∃ x, x ∈ squareModel.twists) ∧ squareModel.Admissible ∧
    ∃ A : ℝ, 1 ≤ A ∧ PrimeBound squareModel A :=
  ⟨nonempty, sqAdmissible, boundPrimes⟩

end DirichletWitness
