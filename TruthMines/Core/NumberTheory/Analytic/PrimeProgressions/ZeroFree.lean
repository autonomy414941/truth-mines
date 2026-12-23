module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta

/-!
# Dirichlet `L`-functions have no zeros with real part greater than `1 / 2`

Core's critical-line theorem `dedekindZeta_criticalLine` concerns Dedekind zeta functions. We apply
it to the cyclotomic field `ℚ(ζ_N)` and deduce that `L(s, χ) ≠ 0` for `Re s > 1 / 2`, for every
Dirichlet character `χ` modulo `N` (`LFunction_ne_zero_of_half_lt_re`). The point `s = 1` is
excluded when `χ` is trivial.

The proof does not factor the Dedekind zeta function. Let `P` be the product of the pole-free
functions `poleFreeLFunction χ` over all `χ` modulo `N`. For `Re s > 1`, `-P' / P` is
`φ(N) ∑_{n ≡ 1 (N)} Λ(n) n⁻ˢ - 1 / (s - 1)`. The series over degree-one primes of `ℚ(ζ_N)`
continues to `Re s > 1 / 2` with its only pole at `s = 1`, and the two series differ by a series
that converges absolutely for `Re s > 1 / 2`. So `P' = G P` with `G` holomorphic on that half-plane,
and `P` has no zero there.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex Filter Topology DirichletCharacter
open scoped Classical

/-- The entire function attached to a Dirichlet character `χ` modulo `N`: it is `L(s, χ)` when `χ`
is nontrivial, and `(s - 1) L(s, χ)` with the removable singularity at `s = 1` filled in when `χ` is
trivial. -/
noncomputable def poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ N else LFunction χ

theorem differentiable_poleFreeLFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (poleFreeLFunction χ) := by
  unfold poleFreeLFunction
  split_ifs with h
  · exact differentiable_LFunctionTrivChar₁ N
  · exact differentiable_LFunction h

private theorem poleFreeLFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) : poleFreeLFunction χ s ≠ 0 := by
  unfold poleFreeLFunction
  split_ifs with h
  · rcases eq_or_ne s 1 with rfl | h1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re _ (.inr h1) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl h) hs

/-- A solution of `P' = G P` on a connected open set that is not identically zero has no zeros. -/
private theorem ne_zero_of_deriv_eq_mul {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {P G : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P U) (hG : AnalyticOnNhd ℂ G U)
    (h : ∀ s ∈ U, deriv P s = G s * P s) {w : ℂ} (hw : w ∈ U) (hPw : P w ≠ 0)
    {z : ℂ} (hz : z ∈ U) : P z ≠ 0 := by
  intro hPz
  have hfin : analyticOrderAt P z ≠ ⊤ :=
    hP.analyticOrderAt_ne_top_of_isPreconnected hc hw hz
      ((hP w hw).analyticOrderAt_eq_zero.mpr hPw ▸ ENat.zero_ne_top)
  have h1 : analyticOrderAt (deriv P) z + 1 = analyticOrderAt P z := by
    simpa [hPz] using (hP z hz).analyticOrderAt_deriv_add_one
  have h2 : analyticOrderAt (deriv P) z = analyticOrderAt G z + analyticOrderAt P z := by
    rw [← analyticOrderAt_mul (hG z hz) (hP z hz)]
    exact analyticOrderAt_congr ((hU.eventually_mem hz).mono fun s hs => h s hs)
  rw [h2, add_right_comm] at h1
  lift analyticOrderAt P z to ℕ using hfin with n
  have h3 : (n : ℕ∞) + 1 ≤ n := by
    calc (n : ℕ∞) + 1 ≤ analyticOrderAt G z + 1 + n := by
          rw [add_comm (n : ℕ∞) 1]; gcongr; exact le_add_self
      _ = n := h1
  exact absurd (by exact_mod_cast h3 : n + 1 ≤ n) (by omega)

section Cyclotomic

open NumberField ExtendedRiemannHypothesis ExtendedRiemannHypothesis.Primes Arith

variable (N : ℕ) [NeZero N]

/-- Degree-one places of the `N`-th cyclotomic field over a prime `p ∤ N`: there are `φ(N)` of them
when `p ≡ 1 (mod N)` and none otherwise. -/
private theorem card_ones_cyclotomic (p : Nat.Primes) (hp : ¬p.val ∣ N) :
    (Prime.PIT.ones (CyclotomicField N ℚ) p).card =
      if (p.val : ZMod N) = 1 then N.totient else 0 := by
  let K := CyclotomicField N ℚ
  change (Prime.PIT.ones K p).card = _
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : Fact p.val.Prime := ⟨p.property⟩
  have hef : ∀ v ∈ pPlaces K p.val, v.e = 1 ∧ v.f = orderOf (p.val : ZMod N) := by
    intro v hv
    have hv' := mem_pPlaces.mp hv
    have : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := ⟨by rw [v.under_int, hv']⟩
    exact ⟨IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p.val K v.asIdeal hp,
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p.val K v.asIdeal hp⟩
  split_ifs with h1
  · have hones : Prime.PIT.ones K p = pPlaces K p.val :=
      Finset.filter_true_of_mem fun v hv => by rw [(hef v hv).2, h1, orderOf_one]
    have hsum := sum_weight_pPlaces K p
    have hw : ∀ v ∈ pPlaces K p.val, v.place.weight = ((N.totient : ℕ) : ℝ)⁻¹ := by
      intro v hv
      rw [Place.weight, Place.deg_fin, FinPlace.deg, (hef v hv).1, (hef v hv).2, h1, orderOf_one,
        IsCyclotomicExtension.Rat.finrank N K]
      simp
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul] at hsum
    have hN : ((N.totient : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
    rw [hones]
    exact_mod_cast (mul_inv_eq_one₀ hN).mp hsum
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv hf => h1 ?_)
    exact orderOf_eq_one_iff.mp ((hef v hv).2 ▸ hf)

/-- The coefficients of the degree-one prime series of `ℚ(ζ_N)`. -/
private noncomputable def degreeOneCoeff (n : ℕ) : ℂ :=
  if h : n.Prime then
    ((Prime.PIT.ones (CyclotomicField N ℚ) ⟨n, h⟩).card : ℂ) * ((1 - (n : ℂ)⁻¹) * Real.log n)
  else 0

omit [NeZero N] in
/-- The degree-one prime series of `ℚ(ζ_N)` minus `1 / (s - 1)` continues analytically to the
half-plane `Re s > 1 / 2`. This is where the critical-line theorem enters. -/
private theorem exists_continuation_degreeOne :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → LSeriesHasSum (degreeOneCoeff N) s (F s + 1 / (s - 1)) := by
  have := Thesis.assemblyStepLTheory.{0}
  obtain ⟨g, hg, hg1, hgs, hline⟩ := dedekindZeta_criticalLine (CyclotomicField N ℚ)
  have hcont : IsContinuation (CyclotomicField N ℚ) g := ⟨hg, hg1, hgs⟩
  obtain ⟨F, hF, hFs⟩ := zeta_hasResidues hcont
  have hr (z : ℂ) (hz : 1 / 2 < z.re) :
      -((meromorphicOrderAt (meromorphicZeta g) z).untop₀ : ℂ) = if z = 1 then 1 else 0 := by
    by_cases h1 : 1 ≤ z.re
    · have := hecke_residue (1 : CFT.Hecke (CyclotomicField N ℚ)) h1
      rw [hcont.meromorphicZeta_eq_L]
      simpa using this
    · have hz1 : z ≠ 1 := by rintro rfl; simp at h1
      have hgz : g z ≠ 0 := fun h => by
        have := hline z (by linarith) (not_le.mp h1) h
        linarith
      have hne : meromorphicZeta g z ≠ 0 := fun h => hgz ((meromorphicZeta_zero_iff hz1).mp h)
      have hord : meromorphicOrderAt (meromorphicZeta g) z = 0 := by
        rw [(hcont.analyticAt hz1).meromorphicOrderAt_eq,
          (hcont.analyticAt hz1).analyticOrderAt_eq_zero.mpr hne]
        rfl
      simp [hord, hz1]
  refine ⟨fun s => F s - 1 / (s - 1), fun z hz => ?_, fun s hs => ?_⟩
  · have h := hF z hz
    simp only [hr z hz] at h
    by_cases h1 : z = 1
    · subst h1; simpa using h
    · simp only [h1, ite_false, zero_div, sub_zero] at h
      exact h.sub (analyticAt_const.div (by fun_prop) (sub_ne_zero.mpr h1))
  · have h := (hFs s hs).2
    rw [sub_add_cancel, LSeriesHasSum]
    have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.val_injective
    refine (hinj.hasSum_iff (f := LSeries.term (degreeOneCoeff N) s) ?_).mp ?_
    · intro n hn
      have : ¬n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      · simp [LSeries.term_of_ne_zero h0, degreeOneCoeff, this]
    · have he (p : Nat.Primes) : LSeries.term (degreeOneCoeff N) s p.val =
          (Prime.PIT.ones (CyclotomicField N ℚ) p).card * (dLog p : ℂ) *
            cexp ((1 - s) * (Real.log p.val : ℂ)) := by
        obtain ⟨p, hp⟩ := p
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hexp : cexp ((1 - s) * (Real.log p : ℂ)) = p * ((p : ℂ) ^ s)⁻¹ := by
          rw [sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
            Real.exp_log (by exact_mod_cast hp.pos), Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_neg, ← Complex.natCast_log]
          ring_nf
        dsimp only
        rw [LSeries.term_of_ne_zero hp.ne_zero, degreeOneCoeff, dite_eq_left hp, hexp]
        simp only [dLog]
        push_cast
        field_simp
      exact (congrArg (fun f : Nat.Primes → ℂ => HasSum f (F s)) (funext he)).mpr h

/-- The part of `φ(N) ∑_{n ≡ 1 (N)} Λ(n) n⁻ˢ` that is not in the degree-one prime series. -/
private noncomputable def remainderCoeff (n : ℕ) : ℂ :=
  N.totient * (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod N) n : ℂ) - degreeOneCoeff N n

/-- The non-prime part of `∑ Λ(n) n⁻ˢ` converges absolutely for `Re s > 1 / 2`. -/
private theorem lseriesSummable_nonprime {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (fun n => ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1 / 2) ?_ (fun n => ?_)
    (by norm_num) hs
  · have hO := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto tendsto_natCast_atTop_atTop
    refine (hO.congr' (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Real.sqrt_eq_rpow (n : ℝ)))
    rw [Function.comp_apply, Pi.sub_apply, Chebyshev.psi_sub_theta_eq_sum_not_prime,
      Nat.floor_natCast, Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp; omega) fun n _ => by simp [ite_not]
  · split_ifs
    exacts [le_rfl, ArithmeticFunction.vonMangoldt_nonneg]

private theorem lseriesSummable_remainderCoeff {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (remainderCoeff N) s := by
  have h1 := LSeriesSummable.smul (N.totient : ℂ) (lseriesSummable_nonprime hs)
  have h2 : LSeriesSummable (fun n => (N.totient : ℂ) *
      (ArithmeticFunction.vonMangoldt n * (n : ℂ)⁻¹)) s := by
    have := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s + 1) (by simp; linarith)
    refine LSeriesSummable.smul (N.totient : ℂ) (Summable.congr this fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn',
        Complex.cpow_one]
      field_simp
  have h12 := (h1.add h2).norm
  have key : LSeriesSummable (fun n => if n ≤ N then 0 else remainderCoeff N n) s := by
    refine Summable.of_norm_bounded h12 fun n => ?_
    rcases le_or_gt n N with hn | hn
    · simp [LSeries.term, hn]
    have hn0 : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div]
    gcongr
    simp only [hn.not_ge, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hrc : (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod N) n : ℝ) =
        if (n : ZMod N) = 1 then ArithmeticFunction.vonMangoldt n else 0 := by
      simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
    by_cases hp : n.Prime
    · have hdvd : ¬n ∣ N := fun h => hn.not_ge (Nat.le_of_dvd (NeZero.pos N) h)
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hc : remainderCoeff N n = if (n : ZMod N) = 1 then
          (N.totient : ℂ) * (ArithmeticFunction.vonMangoldt n * (n : ℂ)⁻¹) else 0 := by
        rw [remainderCoeff, degreeOneCoeff, dite_eq_left hp, card_ones_cyclotomic N ⟨n, hp⟩ hdvd,
          hrc, ArithmeticFunction.vonMangoldt_apply_prime hp]
        split_ifs
        · ring
        · simp
      rw [hc]
      simp only [hp, ite_true, Complex.ofReal_zero, mul_zero, zero_add]
      split_ifs
      exacts [le_rfl, by rw [norm_zero]; positivity]
    · rw [remainderCoeff, degreeOneCoeff, dite_eq_right hp, sub_zero, hrc]
      simp only [hp, ite_false]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast n, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg,
        Real.norm_of_nonneg (by positivity)]
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        gcongr
        split_ifs
        exacts [le_rfl, hΛ]
      · split_ifs <;> positivity
  refine key.congr' s ?_
  filter_upwards [eventually_gt_atTop N] with n hn
  simp [hn.not_ge]

/-- The logarithmic derivative of `∏_χ poleFreeLFunction χ` for `Re s > 1`. -/
private theorem logDeriv_prod_poleFreeLFunction {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun z => ∏ χ : DirichletCharacter ℂ N, poleFreeLFunction χ z) s =
      1 / (s - 1) - N.totient *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod N) n : ℂ)) s := by
  have hφ : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have h := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (isUnit_one : IsUnit (1 : ZMod N)) hs
  simp only [ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux, ZMod.inv_one, map_one,
    one_mul] at h
  rw [logDeriv_fun_prod, Fintype.sum_eq_add_sum_compl 1]
  · have h1 : logDeriv (poleFreeLFunction (1 : DirichletCharacter ℂ N)) s =
        deriv (LFunctionTrivChar₁ N) s / LFunctionTrivChar₁ N s := by
      rw [poleFreeLFunction, ite_eq_left rfl, logDeriv_apply]
    have h2 : ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N)), logDeriv (poleFreeLFunction χ) s =
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ N)),
          deriv (LFunction χ) s / LFunction χ s :=
      Finset.sum_congr rfl fun χ hχ => by
        rw [poleFreeLFunction, ite_eq_right (by simpa using hχ), logDeriv_apply]
    rw [h1, h2]
    field_simp at h ⊢
    linear_combination -h
  · exact fun χ _ => poleFreeLFunction_ne_zero_of_one_le_re χ hs.le
  · exact fun χ _ => (differentiable_poleFreeLFunction χ).differentiableAt

end Cyclotomic

/-- The pole-free `L`-function of a Dirichlet character has no zero with real part greater than
`1 / 2`. -/
theorem poleFreeLFunction_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) : poleFreeLFunction χ s ≠ 0 := by
  let U : Set ℂ := {s | 1 / 2 < s.re}
  let P : ℂ → ℂ := fun z => ∏ χ : DirichletCharacter ℂ N, poleFreeLFunction χ z
  obtain ⟨F, hF, hFs⟩ := exists_continuation_degreeOne N
  let G : ℂ → ℂ := fun z => -(F z + LSeries (remainderCoeff N) z)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hPd : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun χ _ => differentiable_poleFreeLFunction χ
  have hP : AnalyticOnNhd ℂ P U := fun z _ => hPd.analyticAt z
  have hE : AnalyticOnNhd ℂ (LSeries (remainderCoeff N)) U := by
    refine (LSeries_analyticOnNhd _).mono fun z hz => ?_
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
      (x := ((1 / 2 : ℝ) : EReal)) fun y hy => lseriesSummable_remainderCoeff N ?_)
      (EReal.coe_lt_coe_iff.mpr hz)
    simpa using EReal.coe_lt_coe_iff.mp hy
  have hG : AnalyticOnNhd ℂ G U := (hF.add hE).neg
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hPne (z : ℂ) (hz : 1 < z.re) : P z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun χ _ => poleFreeLFunction_ne_zero_of_one_le_re χ hz.le
  have hode1 (z : ℂ) (hz : 1 < z.re) : deriv P z = G z * P z := by
    have h1 := logDeriv_prod_poleFreeLFunction N hz
    have hsum : N.totient * LSeries
        (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod N) n : ℂ)) z =
          LSeries (remainderCoeff N) z + (F z + 1 / (z - 1)) := by
      rw [← (hFs z hz).LSeries_eq, ← LSeries_add (lseriesSummable_remainderCoeff N (by linarith))
        (hFs z hz).LSeriesSummable, ← LSeries_smul]
      congr 1
      funext n
      simp [remainderCoeff]
    rw [hsum, logDeriv_apply, div_eq_iff (hPne z hz)] at h1
    change deriv P z = _ at h1
    rw [h1]
    ring
  have hode : ∀ z ∈ U, deriv P z = G z * P z := by
    refine hP.deriv.eqOn_of_preconnected_of_eventuallyEq (hG.mul hP) hUc h2 ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using hode1 z hz
  have := ne_zero_of_deriv_eq_mul hU hUc hP hG hode h2 (hPne 2 (by norm_num)) (z := s) hs
  exact Finset.prod_ne_zero_iff.mp this χ (Finset.mem_univ χ)

/-- **Dirichlet `L`-functions have no zeros with real part greater than `1 / 2`.** For every
Dirichlet character `χ` modulo `N`, primitive or not, `L(s, χ) ≠ 0` whenever `Re s > 1 / 2`, except
that `s = 1` is excluded when `χ` is trivial, since `L(s, χ)` then has a pole there. -/
theorem LFunction_ne_zero_of_half_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) (h : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
  have hne := poleFreeLFunction_ne_zero χ hs
  unfold poleFreeLFunction at hne
  split_ifs at hne with hχ
  · have hs1 := h.resolve_left (not_not.mpr hχ)
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1] at hne
    exact hχ ▸ right_ne_zero_of_mul hne
  · exact hne

end TruthMines.Core.NumberTheory.Analytic
