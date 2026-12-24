module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.MangoldtPositivity
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RealPart
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The classical zero-free region for Dirichlet L-functions

The proof uses the ordinary logarithmic derivative with the true zero multiplicities,
the 3–4–1 von Mangoldt positivity inequality, and the two-function positivity
inequality on the real axis for the possible quadratic exceptional zero.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Topology Metric Set
open scoped ComplexConjugate

section SeriesConjugation

open scoped LSeries.notation

private theorem quadratic_term_conj {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (s : ℂ) (n : ℕ) :
    LSeries.term ↗χ (conj s) n = conj (LSeries.term ↗χ s n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hv : conj (χ n) = χ n := by rcases hχ (n:ZMod N) with h | h | h <;> simp [h]
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  have hp : conj ((n:ℂ)^s) = (n:ℂ)^(conj s) := by
    simpa using (Complex.conj_cpow (n:ℂ) (conj s) harg).symm
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀]
  change χ n / (n:ℂ)^(conj s) = conj (χ n) / conj ((n:ℂ)^s)
  rw [hv,hp]

/-- The actual L-function of a nonprincipal quadratic character is real under conjugation. -/
theorem dirichlet_quadratic_conj {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (hne : χ ≠ 1) (s : ℂ) :
    LFunction χ (conj s) = conj (LFunction χ s) := by
  let f := LFunction χ
  let g : ℂ → ℂ := fun z => conj (f (conj z))
  have hf : Differentiable ℂ f := differentiable_LFunction hne
  have hg : Differentiable ℂ g := by
    intro z
    simpa [g,Function.comp_def] using ((hf (conj z)).conj_conj)
  have hr (z : ℂ) (hz : 1 < z.re) : f z = g z := by
    have hc : 1 < (conj z).re := by simpa using hz
    dsimp [f,g]
    rw [LFunction_eq_LSeries χ hz,LFunction_eq_LSeries χ hc]
    unfold LSeries
    rw [Complex.conj_tsum]
    congr 1
    funext n
    simpa using quadratic_term_conj hχ (conj z) n
  have hfa : AnalyticOnNhd ℂ f univ := fun w _ => hf.analyticAt w
  have hga : AnalyticOnNhd ℂ g univ := fun w _ => hg.analyticAt w
  have he : EqOn f g univ := hfa.eqOn_of_preconnected_of_eventuallyEq
    hga isPreconnected_univ (mem_univ (2:ℂ)) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
      exact hr z hz)
  simpa [g,f] using he (mem_univ (conj s))

end SeriesConjugation

/-- The genuine zero kernel at a horizontal coordinate and a real ordinate. -/
theorem real_zero_kernel_shift (m : ℕ) (σ t : ℝ) (z : ℂ) :
    ((m:ℂ)/(((σ:ℂ)+I*(t:ℂ))-z)).re =
      (m:ℝ)*(σ-z.re)/((σ-z.re)^2+(t-z.im)^2) := by
  rw [real_zero_kernel_eq,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,pow_two]

/-- The principal-pole term at a horizontal coordinate and real ordinate. -/
theorem dirichlet_principal_pole_shift (N : ℕ) (σ t : ℝ) :
    dirichletPrincipalLogPole (1 : DirichletCharacter ℂ N) ((σ:ℂ)+I*(t:ℂ)) =
      (σ-1)/((σ-1)^2+t^2) := by
  classical
  rw [dirichletPrincipalLogPole,ite_eq_left rfl,← one_div]
  simpa using real_zero_kernel_shift 1 σ t (1:ℂ)

/-- An actual nontrivial zero has positive finite analytic multiplicity. -/
theorem dirichletNontrivialZeroOrder_pos {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) (hz : LFunction χ z = 0) :
    0 < dirichletNontrivialZeroOrder χ z := by
  rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]
  let f := poleFreeLFunction χ
  have hf := differentiable_poleFreeLFunction χ
  have hc : f 2 ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by norm_num)
  have hz' : f z = 0 := (poleFree_eq_zero_iff_strip χ h1).mpr hz
  have hfin := (show AnalyticOnNhd ℂ f univ from fun w _ => hf.analyticAt w).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ (2:ℂ)) (mem_univ z)
    (((hf.analyticAt (2:ℂ)).analyticOrderAt_eq_zero).mpr hc ▸ ENat.zero_ne_top)
  have hn := (hf.analyticAt z).analyticOrderAt_ne_zero.mpr hz'
  rw [← Nat.cast_analyticOrderNatAt hfin] at hn
  exact Nat.pos_of_ne_zero (by simpa using hn)

private theorem height_log_ge_two (N : ℕ) [NeZero N] (t : ℝ) :
    Real.log 2 ≤ Real.log ((N:ℝ)*(|t|+2)) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  exact Real.log_le_log (by norm_num)
    ((show (2:ℝ) ≤ |t|+2 by linarith [abs_nonneg t]).trans
      (le_mul_of_one_le_left (by positivity) hN))

private theorem height_log_double_le (N : ℕ) [NeZero N] (t : ℝ) :
    Real.log ((N:ℝ)*(|2*t|+2)) ≤ 2 * Real.log ((N:ℝ)*(|t|+2)) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ha : 0 < (N:ℝ)*(|t|+2) := by positivity
  calc Real.log ((N:ℝ)*(|2*t|+2)) ≤ Real.log (2*((N:ℝ)*(|t|+2))) := by
        apply Real.log_le_log (by positivity)
        rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]
        nlinarith
    _ = Real.log 2 + Real.log ((N:ℝ)*(|t|+2)) := Real.log_mul (by norm_num) ha.ne'
    _ ≤ _ := by linarith [height_log_ge_two N t]

private theorem zero_free_scale_properties {C a L : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hL : Real.log 2 ≤ L) (ha1 : a ≤ Real.log 2/8) (ha2 : a ≤ 1/(144*C)) :
    0 < a/L ∧ a/L ≤ 1/8 ∧ C*L*(a/L) ≤ 1/144 := by
  have hLp : 0 < L := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hL
  refine ⟨div_pos ha hLp, (div_le_iff₀ hLp).mpr (by linarith),?_⟩
  calc C*L*(a/L) = C*a := by field_simp [hLp.ne']
    _ ≤ C*(1/(144*C)) := mul_le_mul_of_nonneg_left ha2 hC.le
    _ = _ := by field_simp [hC.ne']

private theorem near_zero_mem_disc {z : ℂ} {t : ℝ} (hβ : 3/4 ≤ z.re) (hβ' : z.re < 1)
    (ht : |z.im-t| ≤ 1/4) : z ∈ closedBall (dirichletZeroCenter t) (7/4) := by
  rw [mem_closedBall_iff_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (z-dirichletZeroCenter t)
  rw [sub_re,sub_im,dirichletZeroCenter_re,dirichletZeroCenter_im,
    abs_of_neg (by linarith : z.re-2 < 0)] at h
  linarith

private theorem scaled_same_height_lower {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (hδx : δ ≤ x/64) (m k : ℕ) (hm : k ≤ m) :
    (k:ℝ)*(64/65) ≤ x*((m:ℝ)/(x+δ)) := by
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hm
  rw [← mul_div_assoc x (m:ℝ) (x+δ)]
  apply (le_div_iff₀ (by linarith : 0 < x+δ)).mpr
  have h1 := mul_le_mul_of_nonneg_left (show (64/65:ℝ)*(x+δ) ≤ x by linarith)
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_right hkm hx.le
  nlinarith only [h1,h2]

private theorem scaled_small_height_lower {x δ t : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (hδx : δ ≤ x/64) (ht : |t| ≤ x/2) (m : ℕ) (hm : 1 ≤ m) :
    (3/4:ℝ) ≤ x*((m:ℝ)*(x+δ)/((x+δ)^2+t^2)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hxs : 0 < x+δ := by linarith
  have hd : 0 < (x+δ)^2+t^2 := by positivity
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hd).mpr
  have hδsq : (x+δ)^2 ≤ (65*x/64)^2 := by
    gcongr; linarith
  have htsq : t^2 ≤ (x/2)^2 := by rw [← sq_abs t]; gcongr
  have hmx : x*(x+δ) ≤ x*((m:ℝ)*(x+δ)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxs.le hm') hx.le
  nlinarith [mul_nonneg hx.le hδ,sq_nonneg x]

private theorem scaled_principal_pole_upper {x t k : ℝ} (hx : 0 < x) (hk : 0 ≤ k)
    (ht : k*x ≤ |t|) : x*(x/(x^2+t^2)) ≤ 1/(1+k^2) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hs : (k*x)^2 ≤ t^2 := by rw [← sq_abs t]; gcongr
  nlinarith only [hs]

-- Private abbreviations keep the following estimates readable. They are entirely
-- expressed in terms of the already established ordinary logarithmic derivative.
private abbrev RightLogBound (C : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
    ∀ E : Finset ℂ, (∀ z ∈ E, 0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
      z ∈ closedBall (dirichletZeroCenter s.im) (7/4)) →
    -(logDeriv (LFunction χ) s).re ≤
      dirichletPrincipalLogPole χ s+C*Real.log ((N:ℝ)*(|s.im|+2))-
      ∑ z ∈ E, ((dirichletNontrivialZeroOrder χ z:ℂ)/(s-z)).re

private noncomputable abbrev shiftedPoint (x t : ℝ) : ℂ :=
  ((1+x:ℝ):ℂ)+I*(t:ℂ)

private noncomputable abbrev scaledNegRe {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x t : ℝ) : ℝ := x*(-(logDeriv (LFunction χ) (shiftedPoint x t)).re)

private noncomputable abbrev scaledPole {N : ℕ} (χ : DirichletCharacter ℂ N)
    (x t : ℝ) : ℝ := x*dirichletPrincipalLogPole χ (shiftedPoint x t)

private noncomputable abbrev scaledZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x t : ℝ) (z : ℂ) : ℝ :=
  x*((dirichletNontrivialZeroOrder χ z:ℂ)/(shiftedPoint x t-z)).re

private theorem scaled_log_bound {C : ℝ} (hb : RightLogBound C) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (t : ℝ) (E : Finset ℂ) (hE : ∀ z ∈ E, 0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
      z ∈ closedBall (dirichletZeroCenter t) (7/4)) :
    scaledNegRe χ x t ≤ scaledPole χ x t+x*(C*Real.log ((N:ℝ)*(|t|+2)))-
      ∑ z ∈ E, scaledZero χ x t z := by
  have hr : (shiftedPoint x t).re = 1+x := by simp [shiftedPoint,Complex.mul_re]
  have hi : (shiftedPoint x t).im = t := by simp [shiftedPoint,Complex.mul_im]
  have h := mul_le_mul_of_nonneg_left
    (hb χ (shiftedPoint x t) (by rwa [hr,lt_add_iff_pos_right])
      (by rw [hr]; linarith) E (by rw [hi]; exact hE)) hx.le
  rw [hi,mul_sub,mul_add,Finset.mul_sum] at h
  exact h

private theorem scaledPole_nonprincipal {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) (x t : ℝ) : scaledPole χ x t = 0 := by
  simp [scaledPole,dirichletPrincipalLogPole,hne]

private theorem scaledPole_principal (N : ℕ) (x t : ℝ) :
    scaledPole (1 : DirichletCharacter ℂ N) x t = x*(x/(x^2+t^2)) := by
  unfold scaledPole
  rw [shiftedPoint,dirichlet_principal_pole_shift]
  ring_nf

private theorem scaledPole_principal_axis (N : ℕ) {x : ℝ} (hx : 0 < x) :
    scaledPole (1 : DirichletCharacter ℂ N) x 0 = 1 := by
  rw [scaledPole_principal]
  simp only [zero_pow two_ne_zero,add_zero]
  field_simp [hx.ne']

private theorem scaled_three_four_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 ≤ 3*scaledNegRe (1 : DirichletCharacter ℂ 1) x 0+
      4*scaledNegRe χ x t+scaledNegRe (χ^2) x (2*t) := by
  have h := dirichlet_mangoldt_three_four_one χ (show 1 < (1+x:ℝ) by linarith) t
  unfold scaledNegRe
  simp only [shiftedPoint,ofReal_zero,mul_zero,add_zero]
  nlinarith [mul_nonneg hx.le h]

private theorem scaled_two_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ scaledNegRe (1 : DirichletCharacter ℂ 1) x 0+scaledNegRe χ x 0 := by
  have h := dirichlet_mangoldt_two_nonneg χ (show 1 < (1+x:ℝ) by linarith)
  unfold scaledNegRe
  simp only [shiftedPoint,ofReal_zero,mul_zero,add_zero]
  nlinarith [mul_nonneg hx.le h]

private theorem scaledZero_same_height_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (h1 : z.re < 1) (hnear : 1-z.re ≤ x/64)
    (k : ℕ) (hm : k ≤ dirichletNontrivialZeroOrder χ z) :
    (k:ℝ)*(64/65) ≤ scaledZero χ x z.im z := by
  have hpos : 0 < 1+x-z.re := by linarith
  unfold scaledZero shiftedPoint
  rw [real_zero_kernel_shift,sub_self,zero_pow two_ne_zero,add_zero,
    show (dirichletNontrivialZeroOrder χ z:ℝ)*(1+x-z.re)/(1+x-z.re)^2 =
      (dirichletNontrivialZeroOrder χ z:ℝ)/(1+x-z.re) by field_simp [hpos.ne']]
  have h := scaled_same_height_lower hx (show 0 ≤ 1-z.re by linarith) hnear _ k hm
  rwa [show x+(1-z.re) = 1+x-z.re by ring] at h

private theorem scaledZero_small_height_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (h1 : z.re < 1) (hnear : 1-z.re ≤ x/64)
    (ht : |z.im| ≤ x/2) (hm : 1 ≤ dirichletNontrivialZeroOrder χ z) :
    (3/4:ℝ) ≤ scaledZero χ x 0 z := by
  unfold scaledZero shiftedPoint
  rw [real_zero_kernel_shift,zero_sub,neg_sq]
  have h := scaled_small_height_lower hx (show 0 ≤ 1-z.re by linarith) hnear ht _ hm
  rwa [show x+(1-z.re) = 1+x-z.re by ring] at h

private theorem nonprincipal_zero_free_core {C a : ℝ} (hb : RightLogBound C)
    (hC : 0 < C) (ha : 0 < a) (ha1 : a ≤ Real.log 2/8) (ha2 : a ≤ 1/(144*C))
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : LFunction χ ρ = 0)
    (hnear : 1-(a/64)/Real.log ((N:ℝ)*(|ρ.im|+2)) ≤ ρ.re) :
    χ.IsQuadratic ∧ ρ.im = 0 ∧ dirichletNontrivialZeroOrder χ ρ = 1 := by
  classical
  let t := ρ.im
  let L := Real.log ((N:ℝ)*(|t|+2))
  let x := a/L
  have hL : Real.log 2 ≤ L := height_log_ge_two N t
  obtain ⟨hx,hx8,hCL⟩ := zero_free_scale_properties hC ha hL ha1 ha2
  change 0 < x at hx
  change x ≤ 1/8 at hx8
  change C*L*x ≤ 1/144 at hCL
  have hx1 : x ≤ 1 := by linarith
  have hgap : 1-ρ.re ≤ x/64 := by
    change 1-(a/64)/L ≤ ρ.re at hnear
    have he : (a/64)/L = x/64 := by dsimp [x]; ring
    linarith
  have hβ : 3/4 ≤ ρ.re := by linarith
  have hm : 1 ≤ dirichletNontrivialZeroOrder χ ρ := dirichletNontrivialZeroOrder_pos χ h0 h1 hz
  have heps : x*(C*L) ≤ 1/144 := by nlinarith only [hCL]
  have heps0 : x*(C*Real.log 2) ≤ 1/144 := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hC.le) hx.le).trans heps
  have heps2 : x*(C*Real.log ((N:ℝ)*(|2*t|+2))) ≤ 2/144 := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (height_log_double_le N t) hC.le) hx.le
    change x*(C*Real.log ((N:ℝ)*(|2*t|+2))) ≤ x*(C*(2*L)) at h
    nlinarith only [h,heps]
  have b0 := scaled_log_bound hb (1 : DirichletCharacter ℂ 1) hx hx1 0 ∅ (by simp)
  rw [scaledPole_principal_axis 1 hx] at b0
  simp only [Nat.cast_one,abs_zero,zero_add,one_mul,Finset.sum_empty,sub_zero] at b0
  have hζ : scaledNegRe (1 : DirichletCharacter ℂ 1) x 0 ≤ 1+1/144 := by
    linarith only [b0,heps0]
  have hE (z : ℂ) (h : z ∈ ({ρ}:Finset ℂ)) : 0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
      z ∈ closedBall (dirichletZeroCenter t) (7/4) := by
    rw [Finset.mem_singleton] at h
    subst z
    exact ⟨h0,h1,hz,near_zero_mem_disc hβ h1 (by simp [t])⟩
  have b1 := scaled_log_bound hb χ hx hx1 t {ρ} hE
  rw [scaledPole_nonprincipal hne,Finset.sum_singleton,zero_add] at b1
  change scaledNegRe χ x t ≤ x*(C*L)-scaledZero χ x t ρ at b1
  have hZ : (64/65:ℝ) ≤ scaledZero χ x t ρ := by
    simpa only [Nat.cast_one,one_mul] using scaledZero_same_height_lower χ hx h1 hgap 1 hm
  have hχbound : scaledNegRe χ x t ≤ 1/144-64/65 := by linarith only [b1,heps,hZ]
  have b2 := scaled_log_bound hb (χ^2) hx hx1 (2*t) ∅ (by simp)
  simp only [Finset.sum_empty,sub_zero] at b2
  have hthree := scaled_three_four_one χ hx t
  have hquad : χ.IsQuadratic := by
    by_contra hn
    have hsquare : χ^2 ≠ 1 := fun h => hn (MulChar.isQuadratic_iff_sq_eq_one.mpr h)
    rw [scaledPole_nonprincipal hsquare,zero_add] at b2
    linarith only [hζ,hχbound,b2,heps2,hthree]
  have hsmall : |t| < x/2 := by
    apply lt_of_not_ge
    intro ht
    have hs : 1*x ≤ |2*t| := by rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]; linarith
    have hp : x*(x/(x^2+(2*t)^2)) ≤ 1/2 := by
      have hh := scaled_principal_pole_upper hx (by norm_num : (0:ℝ) ≤ 1) hs
      norm_num at hh ⊢
      exact hh
    rw [hquad.sq_eq_one,scaledPole_principal] at b2
    rw [hquad.sq_eq_one] at hthree
    linarith only [hζ,hχbound,b2,heps2,hthree,hp]
  have hNp : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have haxisLog : Real.log ((N:ℝ)*(|(0:ℝ)|+2)) ≤ L := by
    dsimp [L]
    apply Real.log_le_log (by positivity)
    rw [abs_zero,zero_add]
    gcongr
    linarith [abs_nonneg t]
  have haxisErr : x*(C*Real.log ((N:ℝ)*(|(0:ℝ)|+2))) ≤ 1/144 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haxisLog hC.le) hx.le).trans heps
  have htwo := scaled_two_nonneg χ hx
  have htzero : t = 0 := by
    by_contra hn
    let ρ' := conj ρ
    have hneq : ρ ≠ ρ' := by
      intro hh
      have him := congrArg Complex.im hh
      change t = -t at him
      exact hn (by linarith)
    have h0' : 0 < ρ'.re := by simpa [ρ'] using h0
    have h1' : ρ'.re < 1 := by simpa [ρ'] using h1
    have hz' : LFunction χ ρ' = 0 := by
      dsimp [ρ']
      rw [dirichlet_quadratic_conj hquad hne,hz,map_zero]
    have hgap' : 1-ρ'.re ≤ x/64 := by simpa [ρ'] using hgap
    have hβ' : 3/4 ≤ ρ'.re := by simpa [ρ'] using hβ
    have ht' : |ρ'.im| ≤ x/2 := by simpa [ρ',t] using hsmall.le
    have hEpair (z : ℂ) (hh : z ∈ ({ρ,ρ'}:Finset ℂ)) :
        0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
          z ∈ closedBall (dirichletZeroCenter 0) (7/4) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hh | hh
      · subst z
        exact ⟨h0,h1,hz,near_zero_mem_disc hβ h1 (by rw [sub_zero]; change |t| ≤ 1/4; linarith)⟩
      · subst z
        exact ⟨h0',h1',hz',near_zero_mem_disc hβ' h1' (by rw [sub_zero]; linarith)⟩
    have bp := scaled_log_bound hb χ hx hx1 0 {ρ,ρ'} hEpair
    rw [scaledPole_nonprincipal hne,zero_add,
      Finset.sum_insert (by simpa using hneq),Finset.sum_singleton] at bp
    have hZ0 := scaledZero_small_height_lower χ hx h1 hgap (show |ρ.im| ≤ x/2 from hsmall.le) hm
    have hZ' := scaledZero_small_height_lower χ hx h1' hgap' ht'
      (dirichletNontrivialZeroOrder_pos χ h0' h1' hz')
    have hχaxis : scaledNegRe χ x 0 ≤ 1/144-3/4-3/4 := by
      exact bp.trans ((sub_le_sub haxisErr (add_le_add hZ0 hZ')).trans (by norm_num))
    linarith only [hζ,htwo,hχaxis]
  have hm1 : dirichletNontrivialZeroOrder χ ρ = 1 := by
    by_contra hn
    have hm2 : 2 ≤ dirichletNontrivialZeroOrder χ ρ := by omega
    have hZ2 : (2:ℝ)*(64/65) ≤ scaledZero χ x t ρ := by
      have hh := scaledZero_same_height_lower χ hx h1 hgap 2 hm2
      norm_num at hh ⊢
      exact hh
    rw [htzero] at b1 hZ2
    linarith only [hζ,htwo,b1,heps,hZ2]
  exact ⟨hquad,htzero,hm1⟩

private theorem nonprincipal_exception_unique_core {C a : ℝ} (hb : RightLogBound C)
    (hC : 0 < C) (ha : 0 < a) (ha1 : a ≤ Real.log 2/8) (ha2 : a ≤ 1/(144*C))
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (ρ τ : ℂ) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hρz : LFunction χ ρ = 0)
    (hτ0 : 0 < τ.re) (hτ1 : τ.re < 1) (hτz : LFunction χ τ = 0)
    (hρnear : 1-(a/64)/Real.log ((N:ℝ)*(|ρ.im|+2)) ≤ ρ.re)
    (hτnear : 1-(a/64)/Real.log ((N:ℝ)*(|τ.im|+2)) ≤ τ.re) : ρ = τ := by
  classical
  have hρt := (nonprincipal_zero_free_core hb hC ha ha1 ha2 χ hne ρ hρ0 hρ1 hρz hρnear).2.1
  have hτt := (nonprincipal_zero_free_core hb hC ha ha1 ha2 χ hne τ hτ0 hτ1 hτz hτnear).2.1
  by_contra hneq
  let L := Real.log ((N:ℝ)*2)
  let x := a/L
  have hL : Real.log 2 ≤ L := by simpa [L] using height_log_ge_two N 0
  obtain ⟨hx,hx8,hCL⟩ := zero_free_scale_properties hC ha hL ha1 ha2
  change 0 < x at hx
  change x ≤ 1/8 at hx8
  change C*L*x ≤ 1/144 at hCL
  have hx1 : x ≤ 1 := by linarith
  have he : (a/64)/L = x/64 := by dsimp [x]; ring
  have hgρ : 1-ρ.re ≤ x/64 := by
    rw [hρt,abs_zero,zero_add] at hρnear
    change 1-(a/64)/L ≤ ρ.re at hρnear
    linarith
  have hgτ : 1-τ.re ≤ x/64 := by
    rw [hτt,abs_zero,zero_add] at hτnear
    change 1-(a/64)/L ≤ τ.re at hτnear
    linarith
  have hβρ : 3/4 ≤ ρ.re := by linarith
  have hβτ : 3/4 ≤ τ.re := by linarith
  have heps : x*(C*L) ≤ 1/144 := by nlinarith only [hCL]
  have heps0 : x*(C*Real.log 2) ≤ 1/144 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hC.le) hx.le).trans heps
  have b0 := scaled_log_bound hb (1 : DirichletCharacter ℂ 1) hx hx1 0 ∅ (by simp)
  rw [scaledPole_principal_axis 1 hx] at b0
  simp only [Nat.cast_one,abs_zero,zero_add,one_mul,Finset.sum_empty,sub_zero] at b0
  have hζ : scaledNegRe (1 : DirichletCharacter ℂ 1) x 0 ≤ 1+1/144 := by linarith only [b0,heps0]
  have hp (z : ℂ) (hz : z ∈ ({ρ,τ}:Finset ℂ)) :
      0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
        z ∈ closedBall (dirichletZeroCenter 0) (7/4) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h | h
    · subst z
      exact ⟨hρ0,hρ1,hρz,near_zero_mem_disc hβρ hρ1 (by norm_num [hρt])⟩
    · subst z
      exact ⟨hτ0,hτ1,hτz,near_zero_mem_disc hβτ hτ1 (by norm_num [hτt])⟩
  have bp := scaled_log_bound hb χ hx hx1 0 {ρ,τ} hp
  rw [scaledPole_nonprincipal hne,zero_add,Finset.sum_insert (by simpa using hneq),
    Finset.sum_singleton,abs_zero,zero_add] at bp
  change scaledNegRe χ x 0 ≤ x*(C*L)-(scaledZero χ x 0 ρ+scaledZero χ x 0 τ) at bp
  have hZρ : (64/65:ℝ) ≤ scaledZero χ x 0 ρ := by
    simpa only [hρt,Nat.cast_one,one_mul] using
      scaledZero_same_height_lower χ hx hρ1 hgρ 1 (dirichletNontrivialZeroOrder_pos χ hρ0 hρ1 hρz)
  have hZτ : (64/65:ℝ) ≤ scaledZero χ x 0 τ := by
    simpa only [hτt,Nat.cast_one,one_mul] using
      scaledZero_same_height_lower χ hx hτ1 hgτ 1 (dirichletNontrivialZeroOrder_pos χ hτ0 hτ1 hτz)
  have hχaxis := bp.trans (sub_le_sub heps (add_le_add hZρ hZτ))
  linarith only [scaled_two_nonneg χ hx,hζ,hχaxis]

private theorem zeta_zero_free_core {C a r : ℝ} (hb : RightLogBound C)
    (hC : 0 < C) (ha : 0 < a) (ha1 : a ≤ Real.log 2/8) (ha2 : a ≤ 1/(144*C))
    (hr : 0 < r) (ha3 : a ≤ r*Real.log 2/4)
    (hball : ∀ z ∈ ball (1:ℂ) r, poleFreeLFunction (1 : DirichletCharacter ℂ 1) z ≠ 0)
    (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : LFunction (1 : DirichletCharacter ℂ 1) ρ = 0)
    (hnear : 1-(a/64)/Real.log (|ρ.im|+2) ≤ ρ.re) : False := by
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  let t := ρ.im
  let L := Real.log (|t|+2)
  let x := a/L
  have hL : Real.log 2 ≤ L := by simpa [L] using height_log_ge_two 1 t
  have hLp : 0 < L := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le hL
  obtain ⟨hx,hx8,hCL⟩ := zero_free_scale_properties hC ha hL ha1 ha2
  change 0 < x at hx
  change x ≤ 1/8 at hx8
  change C*L*x ≤ 1/144 at hCL
  have hx1 : x ≤ 1 := by linarith
  have hxR : x ≤ r/4 := (div_le_iff₀ hLp).mpr (by
    have hh := mul_le_mul_of_nonneg_left hL hr.le
    nlinarith only [hh,ha3])
  have hgap : 1-ρ.re ≤ x/64 := by
    change 1-(a/64)/L ≤ ρ.re at hnear
    have he : (a/64)/L = x/64 := by dsimp [x]; ring
    linarith
  have hβ : 3/4 ≤ ρ.re := by linarith
  by_cases ht : 2*x ≤ |t|
  · have heps : x*(C*L) ≤ 1/144 := by nlinarith only [hCL]
    have heps0 : x*(C*Real.log 2) ≤ 1/144 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hC.le) hx.le).trans heps
    have hlog2 : Real.log (|2*t|+2) ≤ 2*L := by simpa [L] using height_log_double_le 1 t
    have heps2 : x*(C*Real.log (|2*t|+2)) ≤ 2/144 := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hC.le) hx.le
      nlinarith only [h,heps]
    have b0 := scaled_log_bound hb χ hx hx1 0 ∅ (by simp)
    rw [scaledPole_principal_axis 1 hx] at b0
    simp only [Nat.cast_one,abs_zero,zero_add,one_mul,Finset.sum_empty,sub_zero] at b0
    have hζ : scaledNegRe χ x 0 ≤ 1+1/144 := by linarith only [b0,heps0]
    have hE (z : ℂ) (hh : z ∈ ({ρ}:Finset ℂ)) :
        0 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧
          z ∈ closedBall (dirichletZeroCenter t) (7/4) := by
      rw [Finset.mem_singleton] at hh
      subst z
      exact ⟨h0,h1,hz,near_zero_mem_disc hβ h1 (by simp [t])⟩
    have b1 := scaled_log_bound hb χ hx hx1 t {ρ} hE
    rw [scaledPole_principal,Finset.sum_singleton] at b1
    simp only [Nat.cast_one,one_mul] at b1
    change scaledNegRe χ x t ≤ x*(x/(x^2+t^2))+x*(C*L)-scaledZero χ x t ρ at b1
    have hP1 := scaled_principal_pole_upper hx (by norm_num : (0:ℝ) ≤ 2) ht
    norm_num at hP1
    have hZ : (64/65:ℝ) ≤ scaledZero χ x t ρ := by
      simpa only [Nat.cast_one,one_mul] using scaledZero_same_height_lower χ hx h1 hgap 1
        (dirichletNontrivialZeroOrder_pos χ h0 h1 hz)
    have hb1 : scaledNegRe χ x t ≤ 1/5+1/144-64/65 :=
      b1.trans (sub_le_sub (add_le_add hP1 heps) hZ)
    have b2 := scaled_log_bound hb χ hx hx1 (2*t) ∅ (by simp)
    rw [scaledPole_principal,Finset.sum_empty,sub_zero] at b2
    simp only [Nat.cast_one,one_mul] at b2
    have ht2 : 4*x ≤ |2*t| := by rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]; linarith
    have hP2 := scaled_principal_pole_upper hx (by norm_num : (0:ℝ) ≤ 4) ht2
    norm_num at hP2
    have hb2 : scaledNegRe χ x (2*t) ≤ 1/17+2/144 := b2.trans (add_le_add hP2 heps2)
    have hthree := scaled_three_four_one χ hx t
    change 0 ≤ 3*scaledNegRe χ x 0+4*scaledNegRe χ x t+scaledNegRe (χ^2) x (2*t) at hthree
    have hχsq : χ^2 = 1 := by simp [χ]
    rw [hχsq] at hthree
    change 0 ≤ 3*scaledNegRe χ x 0+4*scaledNegRe χ x t+scaledNegRe χ x (2*t) at hthree
    linarith only [hζ,hb1,hb2,hthree]
  · have hsmall : |t| < 2*x := lt_of_not_ge ht
    have hn := Complex.norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,sub_im,one_im,sub_zero,abs_of_neg (by linarith : ρ.re-1 < 0)] at hn
    change ‖ρ-1‖ ≤ -(ρ.re-1)+|t| at hn
    have hmem : ρ ∈ ball (1:ℂ) r := by rw [mem_ball_iff_norm]; linarith
    exact hball ρ hmem ((poleFree_eq_zero_iff_strip χ h1).mpr hz)

private theorem principal_zero_implies_zeta_zero {N : ℕ} [NeZero N] {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : LFunction (1 : DirichletCharacter ℂ N) s = 0) :
    LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
  classical
  have hne : s ≠ 1 := by rintro rfl; norm_num at h1
  have hprod : (∏ p ∈ N.primeFactors, (1-(p:ℂ)^(-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpr : 0 < (p:ℝ) := by linarith
    have hn : ‖(p:ℂ)^(-s)‖ = (p:ℝ)^(-s.re) := by
      rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith : (-s).re ≠ 0),neg_re]
    have hlt : (p:ℝ)^(-s.re) < 1 := by
      rw [Real.rpow_neg hpr.le,inv_lt_one_iff₀]
      exact .inr (Real.one_lt_rpow hp1 h0)
    intro hh
    have he : (p:ℂ)^(-s) = 1 := (sub_eq_zero.mp hh).symm
    rw [he,norm_one] at hn
    linarith
  change LFunctionTrivChar N s = 0 at hz
  rw [LFunctionTrivChar_eq_mul_riemannZeta hne] at hz
  rw [LFunction_modOne_eq]
  exact (mul_eq_zero.mp hz).resolve_left hprod

/-- **Classical Dirichlet zero-free region with a possible simple real exception.**
There is one absolute constant, for all positive moduli including imprimitive and
principal characters. Any nontrivial zero in the region belongs to a nonprincipal
quadratic character, is real and simple, and is the only zero in that region for
the character. The proof above uses the genuine von Mangoldt-series positivity,
the right-hand disc estimate, and the elementary principal-pole neighbourhood;
no ERH theorem or ERH-dependent prime progression estimate is imported.

Reference: A. Strömbergsson, *Analytic Number Theory*, §11, Theorems 11.1, 11.4 and 11.5.
-/
theorem dirichlet_classical_zero_free_region :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → LFunction χ ρ = 0 →
        1-c/Real.log ((N:ℝ)*(|ρ.im|+2)) ≤ ρ.re →
        χ ≠ 1 ∧ χ.IsQuadratic ∧ ρ.im = 0 ∧ dirichletNontrivialZeroOrder χ ρ = 1) ∧
      (∀ ρ τ : ℂ, 0 < ρ.re → ρ.re < 1 → LFunction χ ρ = 0 →
        0 < τ.re → τ.re < 1 → LFunction χ τ = 0 →
        1-c/Real.log ((N:ℝ)*(|ρ.im|+2)) ≤ ρ.re →
        1-c/Real.log ((N:ℝ)*(|τ.im|+2)) ≤ τ.re → ρ = τ) := by
  obtain ⟨C,hC,hb⟩ := dirichlet_neg_re_logDeriv_le
  change RightLogBound C at hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : poleFreeLFunction (1 : DirichletCharacter ℂ 1) 1 ≠ 0 :=
    poleFreeLFunction_ne_zero_of_one_le_re _ (by norm_num)
  have hev := ((differentiable_poleFreeLFunction (1 : DirichletCharacter ℂ 1) 1).continuousAt).eventually_ne hc
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hev
  let a := min (Real.log 2/8) (min (1/(144*C)) (r*Real.log 2/4))
  have ha : 0 < a := by dsimp [a]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ Real.log 2/8 := min_le_left _ _
  have ha2 : a ≤ 1/(144*C) := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ r*Real.log 2/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a/64,by positivity,?_⟩
  intro N _ χ
  have hregion (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : LFunction χ ρ = 0)
      (hnear : 1-(a/64)/Real.log ((N:ℝ)*(|ρ.im|+2)) ≤ ρ.re) :
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ρ.im = 0 ∧ dirichletNontrivialZeroOrder χ ρ = 1 := by
    by_cases hne : χ ≠ 1
    · exact ⟨hne,nonprincipal_zero_free_core hb hC ha ha1 ha2 χ hne ρ h0 h1 hz hnear⟩
    · have he : χ = 1 := not_ne_iff.mp hne
      subst χ
      have hz1 := principal_zero_implies_zeta_zero h0 h1 hz
      have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
      have hLsmall : 0 < Real.log (|ρ.im|+2) := Real.log_pos (by linarith [abs_nonneg ρ.im])
      have hLbig : Real.log (|ρ.im|+2) ≤ Real.log ((N:ℝ)*(|ρ.im|+2)) :=
        Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hN)
      have hd := div_le_div_of_nonneg_left (show 0 ≤ a/64 by positivity) hLsmall hLbig
      have hnear1 : 1-(a/64)/Real.log (|ρ.im|+2) ≤ ρ.re := by linarith
      exact (zeta_zero_free_core hb hC ha ha1 ha2 hr ha3 (fun z hz => hball hz) ρ h0 h1 hz1 hnear1).elim
  refine ⟨hregion,?_⟩
  intro ρ τ hρ0 hρ1 hρz hτ0 hτ1 hτz hρnear hτnear
  exact nonprincipal_exception_unique_core hb hC ha ha1 ha2 χ
    (hregion ρ hρ0 hρ1 hρz hρnear).1 ρ τ hρ0 hρ1 hρz hτ0 hτ1 hτz hρnear hτnear

/-- Two primitive real characters have principal native product exactly when they
are the same character, including equality of their levels. This makes the
distinctness condition for the pairwise Landau theorem precise across different types. -/
theorem primitive_quadratic_mul_eq_one_iff {N M : ℕ} [NeZero N] [NeZero M]
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hpχ : χ.IsPrimitive) (hpψ : ψ.IsPrimitive) (hqχ : χ.IsQuadratic) (hqψ : ψ.IsQuadratic) :
    χ.mul ψ = 1 ↔ N = M ∧ HEq χ ψ := by
  let _ : NeZero (N.lcm M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  constructor
  · intro h
    let χL := χ.changeLevel (Nat.dvd_lcm_left N M)
    let ψL := ψ.changeLevel (Nat.dvd_lcm_right N M)
    have hp : χL*ψL = 1 := h
    have hsq : ψL*ψL = 1 := by
      dsimp [ψL]
      rw [← pow_two,← map_pow,hqψ.sq_eq_one,map_one]
    have he : χL = ψL := by
      calc χL = χL*(ψL*ψL) := by rw [hsq,mul_one]
        _ = (χL*ψL)*ψL := by rw [mul_assoc]
        _ = ψL := by rw [hp,one_mul]
    have hn : χL.conductor = N := by
      dsimp [χL]
      rw [conductor_changeLevel]
      exact hpχ
    have hm : ψL.conductor = M := by
      dsimp [ψL]
      rw [conductor_changeLevel]
      exact hpψ
    have heq : N = M := hn.symm.trans ((congrArg conductor he).trans hm)
    subst M
    refine ⟨rfl,heq_of_eq ?_⟩
    apply changeLevel_injective (Nat.dvd_lcm_left N N)
    exact he
  · rintro ⟨hNM,hχψ⟩
    subst M
    have h : χ = ψ := eq_of_heq hχψ
    subst ψ
    unfold DirichletCharacter.mul
    rw [← pow_two,← map_pow,hqχ.sq_eq_one,map_one]

private theorem scaled_single_real_upper {C : ℝ} (hb : RightLogBound C)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    {x β : ℝ} (hx : 0 < x) (hx8 : x ≤ 1/8) (hβ : β < 1) (hgap : 1-β ≤ x/64)
    (hz : LFunction χ (β:ℂ) = 0) :
    scaledNegRe χ x 0 ≤ x*(C*Real.log ((N:ℝ)*2))-64/65 := by
  classical
  have hβ0 : 0 < β := by linarith
  have h3 : (3/4:ℝ) ≤ β := by linarith
  let z : ℂ := β
  have hE (w : ℂ) (hw : w ∈ ({z}:Finset ℂ)) :
      0 < w.re ∧ w.re < 1 ∧ LFunction χ w = 0 ∧
        w ∈ closedBall (dirichletZeroCenter 0) (7/4) := by
    rw [Finset.mem_singleton] at hw
    subst w
    exact ⟨by simpa [z] using hβ0,by simpa [z] using hβ,hz,
      near_zero_mem_disc (by simpa [z] using h3) (by simpa [z] using hβ) (by norm_num [z])⟩
  have b := scaled_log_bound hb χ hx (by linarith) 0 {z} hE
  rw [scaledPole_nonprincipal hne,zero_add,Finset.sum_singleton,abs_zero,zero_add] at b
  have hm := dirichletNontrivialZeroOrder_pos χ (z := z) (by simpa [z] using hβ0)
    (by simpa [z] using hβ) hz
  have hZ : (64/65:ℝ) ≤ scaledZero χ x 0 z := by
    simpa only [z,ofReal_re,ofReal_im,Nat.cast_one,one_mul] using
      scaledZero_same_height_lower χ hx (z := z) (by simpa [z] using hβ) (by simpa [z] using hgap) 1 hm
  exact b.trans (sub_le_sub_left hZ _)

/-- **Landau's pairwise exceptional-zero exclusion (1918).**
For two different nonprincipal primitive real characters, the minimum of their
actual real zeros is bounded away from one on the classical scale log(q₁q₂).
The hypothesis excludes exactly equality of the original primitive characters.
This statement and its Page consequence use the same ERH-independent route as
the classical zero-free region above.

Reference: Strömbergsson, *Analytic Number Theory*, Theorem 11.6.
-/
theorem dirichlet_landau_pair :
    ∃ c : ℝ, 0 < c ∧ ∀ {N M : ℕ} [NeZero N] [NeZero M]
      (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M),
      χ.IsPrimitive → ψ.IsPrimitive → χ ≠ 1 → ψ ≠ 1 → χ.IsQuadratic → ψ.IsQuadratic →
      ¬(N = M ∧ HEq χ ψ) → ∀ β γ : ℝ,
      LFunction χ (β:ℂ) = 0 → LFunction ψ (γ:ℂ) = 0 →
      min β γ < 1-c/Real.log ((N:ℝ)*(M:ℝ)) := by
  classical
  obtain ⟨C,hC,hb⟩ := dirichlet_neg_re_logDeriv_le
  change RightLogBound C at hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := min (Real.log 2/8) (1/(144*C))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ Real.log 2/8 := min_le_left _ _
  have ha2 : a ≤ 1/(144*C) := min_le_right _ _
  refine ⟨a/128,by positivity,?_⟩
  intro N M _ _ χ ψ hpχ hpψ hnχ hnψ hqχ hqψ hdist β γ hzβ hzγ
  let _ : NeZero (N.lcm M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have hNp := NeZero.pos N
  have hMp := NeZero.pos M
  have hN : 1 < N := by
    by_contra! h
    have he : N = 1 := by omega
    exact hnχ (eq_one_iff_conductor_eq_one.mpr (hpχ.trans he))
  have hM : 1 < M := by
    by_contra! h
    have he : M = 1 := by omega
    exact hnψ (eq_one_iff_conductor_eq_one.mpr (hpψ.trans he))
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hMr : (1:ℝ) < M := by exact_mod_cast hM
  have hprod : (2:ℝ) ≤ N*M := by
    have hNr2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    exact hNr2.trans (le_mul_of_one_le_right (by positivity) hMr.le)
  let L₀ := Real.log ((N:ℝ)*(M:ℝ))
  let L := Real.log (2*((N:ℝ)*(M:ℝ)))
  let x := a/L
  have hL₀ : Real.log 2 ≤ L₀ := Real.log_le_log (by norm_num) hprod
  have hL₀p : 0 < L₀ := hl2.trans_le hL₀
  have hLe : L = Real.log 2+L₀ := by dsimp [L,L₀]; exact Real.log_mul (by norm_num) (by positivity)
  have hL : Real.log 2 ≤ L := by linarith
  have hLp : 0 < L := hl2.trans_le hL
  obtain ⟨hx,hx8,hCL⟩ := zero_free_scale_properties hC ha hL ha1 ha2
  change 0 < x at hx
  change x ≤ 1/8 at hx8
  change C*L*x ≤ 1/144 at hCL
  have hx1 : x ≤ 1 := by linarith
  by_contra! hh
  have hh' : 1-(a/128)/L₀ ≤ min β γ := hh
  have hratio : (a/128)/L₀ ≤ (a/64)/L := by
    apply (div_le_div_iff₀ hL₀p hLp).mpr
    have hm := mul_le_mul_of_nonneg_left (show L ≤ 2*L₀ by linarith) (show 0 ≤ a/128 by positivity)
    nlinarith only [hm]
  have hβg : 1-β ≤ x/64 := by
    have he : (a/64)/L = x/64 := by dsimp [x]; ring
    linarith [le_min_iff.mp hh' |>.1]
  have hγg : 1-γ ≤ x/64 := by
    have he : (a/64)/L = x/64 := by dsimp [x]; ring
    linarith [le_min_iff.mp hh' |>.2]
  have hβ1 : β < 1 := by
    apply lt_of_not_ge
    intro h
    exact (LFunction_ne_zero_of_one_le_re χ (.inl hnχ) (by simpa using h)) hzβ
  have hγ1 : γ < 1 := by
    apply lt_of_not_ge
    intro h
    exact (LFunction_ne_zero_of_one_le_re ψ (.inl hnψ) (by simpa using h)) hzγ
  have hmul : χ.mul ψ ≠ 1 := fun h => hdist ((primitive_quadratic_mul_eq_one_iff χ ψ hpχ hpψ hqχ hqψ).mp h)
  have heps : x*(C*L) ≤ 1/144 := by nlinarith only [hCL]
  have hlog (q : ℕ) (hq : 0 < q) (hqd : (q:ℝ) ≤ N*M) : Real.log ((q:ℝ)*2) ≤ L := by
    dsimp [L]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hepsq (q : ℕ) (hq : 0 < q) (hqd : (q:ℝ) ≤ N*M) : x*(C*Real.log ((q:ℝ)*2)) ≤ 1/144 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlog q hq hqd) hC.le) hx.le).trans heps
  have b0 := scaled_log_bound hb (1 : DirichletCharacter ℂ 1) hx hx1 0 ∅ (by simp)
  rw [scaledPole_principal_axis 1 hx] at b0
  simp only [Nat.cast_one,abs_zero,zero_add,one_mul,Finset.sum_empty,sub_zero] at b0
  have hζ : scaledNegRe (1 : DirichletCharacter ℂ 1) x 0 ≤ 1+1/144 :=
    b0.trans (add_le_add (le_refl 1)
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hC.le) hx.le).trans heps))
  have b1 := scaled_single_real_upper hb χ hnχ hx hx8 hβ1 hβg hzβ
  have b2 := scaled_single_real_upper hb ψ hnψ hx hx8 hγ1 hγg hzγ
  have hχ : scaledNegRe χ x 0 ≤ 1/144-64/65 :=
    b1.trans (sub_le_sub_right (hepsq N (NeZero.pos N) (le_mul_of_one_le_right (by positivity) hMr.le)) _)
  have hψ : scaledNegRe ψ x 0 ≤ 1/144-64/65 :=
    b2.trans (sub_le_sub_right (hepsq M (NeZero.pos M) (le_mul_of_one_le_left (by positivity) hNr.le)) _)
  have b3 := scaled_log_bound hb (χ.mul ψ) hx hx1 0 ∅ (by simp)
  rw [scaledPole_nonprincipal hmul,zero_add,Finset.sum_empty,sub_zero,abs_zero,zero_add] at b3
  have hlcm : (N.lcm M : ℝ) ≤ N*M := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N) (NeZero.pos M)) (Nat.lcm_dvd_mul N M)
  have hχψ := b3.trans (hepsq (N.lcm M) (NeZero.pos _) hlcm)
  have hfour := dirichlet_mangoldt_four_nonneg χ ψ hqχ hqψ (show 1 < (1+x:ℝ) by linarith)
  have hpos : 0 ≤ scaledNegRe (1 : DirichletCharacter ℂ 1) x 0+
      scaledNegRe χ x 0+scaledNegRe ψ x 0+scaledNegRe (χ.mul ψ) x 0 := by
    unfold scaledNegRe
    simp only [shiftedPoint,ofReal_zero,mul_zero,add_zero]
    nlinarith [mul_nonneg hx.le hfour]
  linarith only [hζ,hχ,hψ,hχψ,hpos]

end TruthMines.Core.NumberTheory.Analytic
