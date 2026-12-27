module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticCorrectedContinuation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.QuadraticIntegralPresentation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.WeakPredicates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.AnalyticGerm
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.ShaBaseChange

/-! # Quadratic central-order additivity and genuine WeakBSD descent

The corrected Euler identity is unconditional and holds for every caller's
short model and quadratic square root. Meromorphic continuation of the
known functions is required only for statements about their central orders.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open NumberField WeierstrassCurve IntermediateField Module
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- For an arbitrary given quadratic presentation, the genuine L-series
factorization holds on the Hasse half-plane with an explicit meromorphic
factor that is an analytic unit throughout the central half-plane.
All denominator clearing and Weierstrass scaling are internal. -/
theorem actual_quadratic_euler_correction
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : s^2 = algebraMap K L e) (hsg : g s = -s) :
    ∃ (Q : ℂ → ℂ) (A₀ B₀ e₀ : 𝓞 K) (he₀ : e₀ ≠ 0)
      (hd₀ : (shortWeierstrassCurve A₀ B₀).Δ ≠ 0) (D E : VariableChange K),
      let I := shortWeierstrassCurve A₀ B₀
      let J := shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)
      let S := quadraticBadPlaces A₀ B₀ e₀ he₀ hd₀
      Q = badFiberProduct (L := L) (I.baseChange K) S /
        badBaseProduct (I.baseChange K) (J.baseChange K) S ∧
      D • W = I.baseChange K ∧
      E • shortWeierstrassCurve (e^2*A) (e^3*B) = J.baseChange K ∧
      Meromorphic Q ∧ (∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0) ∧
      ∀ z : ℂ, (3:ℝ)/2 < z.re →
        (W.baseChange L).LSeries z =
          Q z * (W.LSeries z * (shortWeierstrassCurve (e^2*A) (e^3*B)).LSeries z) := by
  letI : Algebra.IsQuadraticExtension K L := ⟨d⟩
  letI : IsGalois K L := inferInstance
  obtain ⟨u,A₀,B₀,hA₀,hB₀⟩ := exists_integral_short_scale A B
  obtain ⟨c,e₀,s₀,he₀,heq,hsq,hs₀⟩ := exists_integral_quadratic_scale e s he hs
  let D : VariableChange K := ⟨u⁻¹,0,0,0⟩
  let D' := D*C
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  let Dtw : VariableChange K := ⟨(c*u)⁻¹,0,0,0⟩
  let I := shortWeierstrassCurve A₀ B₀
  let J := shortWeierstrassCurve (e₀^2*A₀) (e₀^3*B₀)
  have hWI : D' • W = I.baseChange K := by
    change ((⟨u⁻¹,0,0,0⟩ : VariableChange K)*C) • W = I.baseChange K
    rw [mul_smul,hm,short_scale_change,← hA₀,← hB₀]
    exact (shortWeierstrassCurve_map_ringHom (algebraMap (𝓞 K) K) A₀ B₀).symm
  have hTJ : Dtw • T = J.baseChange K := by
    change (⟨(c*u)⁻¹,0,0,0⟩ : VariableChange K) • shortWeierstrassCurve (e^2*A) (e^3*B) = J.baseChange K
    rw [short_scale_change,show J.baseChange K = J.map (algebraMap (𝓞 K) K) from rfl]
    rw [shortWeierstrassCurve_map_ringHom]
    ext <;> simp [J,shortWeierstrassCurve,hA₀,hB₀,heq] <;> ring
  haveI : (shortWeierstrassCurve A B).IsElliptic :=
    hm ▸ (inferInstance : (C • W).IsElliptic)
  letI : T.IsElliptic := short_twist_elliptic A B e he
  have hd : I.Δ ≠ 0 := by
    intro h
    apply (D' • W).isUnit_Δ.ne_zero
    rw [hWI]
    change (I.map (algebraMap (𝓞 K) K)).Δ = 0
    rw [WeierstrassCurve.map_Δ,h,map_zero]
  have hsg₀ : g • s₀ = -s₀ := by
    apply RingOfIntegers.coe_injective
    change g (s₀:L) = -(s₀:L)
    rw [hsq,map_mul,g.commutes,hsg,mul_neg]
  let S := quadraticBadPlaces A₀ B₀ e₀ he₀ hd
  let Q : ℂ → ℂ := badFiberProduct (L := L) (I.baseChange K) S /
    badBaseProduct (I.baseChange K) (J.baseChange K) S
  have hQ₁ := badFiberProduct_unit (L:=L) (I.baseChange K) S
  have hQ₂ := badBaseProduct_unit (I.baseChange K) (J.baseChange K) S
  have hLSW : (I.baseChange K).LSeries = W.LSeries := by
    rw [← hWI,LSeries_variableChange W D']
  have hLST : (J.baseChange K).LSeries = T.LSeries := by
    rw [← hTJ,LSeries_variableChange T Dtw]
  have hbc := model_baseChange D' hWI (L:=L)
  have hLSL : ((I.baseChange K).baseChange L).LSeries = (W.baseChange L).LSeries := by
    rw [← hbc,LSeries_variableChange (W.baseChange L) (D'.baseChange L)]
  refine ⟨Q,A₀,B₀,e₀,he₀,hd,D',Dtw,rfl,hWI,hTJ,hQ₁.1.div hQ₂.1,?_,?_⟩
  · intro z hz
    exact ⟨(hQ₁.2 z hz).1.div (hQ₂.2 z hz).1 (hQ₂.2 z hz).2,
      div_ne_zero (hQ₁.2 z hz).2 (hQ₂.2 z hz).2⟩
  · intro z hz
    have hfac := quadratic_corrected_hasseWeil_product d g A₀ B₀ e₀ s₀ he₀ hd hs₀ hsg₀ z hz
    change ((I.baseChange K).baseChange L).LSeries z *
      badBaseProduct (I.baseChange K) (J.baseChange K) S z =
      ((I.baseChange K).LSeries z * (J.baseChange K).LSeries z) *
        badFiberProduct (L := L) (I.baseChange K) S z at hfac
    rw [hLSL,hLSW,hLST] at hfac
    change (W.baseChange L).LSeries z =
      (badFiberProduct (L := L) (I.baseChange K) S z /
        badBaseProduct (I.baseChange K) (J.baseChange K) S z) * (W.LSeries z * T.LSeries z)
    field_simp [(hQ₂.2 z (by linarith)).2]
    linear_combination hfac

/-- The central-order sum for the actual Hasse–Weil L-series of any
quadratic base change, with no independent factorization assumption. -/
theorem actual_quadratic_central_order_continuation
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : s^2 = algebraMap K L e) (hsg : g s = -s)
    {L₁ L₂ : ℂ → ℂ}
    (h₁ : HasMeromorphicHasseWeilL W L₁)
    (h₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂) :
    ∃ M, HasMeromorphicHasseWeilL (W.baseChange L) M ∧
      meromorphicOrderAt M 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  obtain ⟨Q,_,_,_,_,_,_,_,_,_,_,hQm,hQa,hQ⟩ := actual_quadratic_euler_correction d g W C A B e hm he s hs hsg
  refine ⟨Q*(L₁*L₂),⟨hQm.mul (h₁.1.mul h₂.1),
    (hQa 1 (by norm_num)).1.mul (h₁.2.1.mul h₂.2.1),?_⟩,?_⟩
  · intro z hz
    change Q z * (L₁ z * L₂ z) = (W.baseChange L).LSeries z
    rw [h₁.2.2 z hz,h₂.2.2 z hz]
    exact (hQ z hz).symm
  · rw [meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2,
      meromorphicOrderAt_mul (h₁.1 1) (h₂.1 1)]

/-- The usual quadratic central-order identity for any three specified
continuations holomorphic at one. The identity is independent of the
representatives of the continuations. -/
theorem actual_quadratic_central_order_eq
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hs : s^2 = algebraMap K L e) (hsg : g s = -s)
    {L₀ L₁ L₂ : ℂ → ℂ}
    (h₀ : HasMeromorphicHasseWeilL (W.baseChange L) L₀)
    (h₁ : HasMeromorphicHasseWeilL W L₁)
    (h₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂) :
    meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation d g W C A B e hm he s hs hsg h₁ h₂
  exact (continuation_meromorphicOrderAt_one_eq h₀ hM).trans hord


/-- Every elliptic curve and degree-two extension have a genuine quadratic
presentation for the central-order identity, without a choice of integral
model or presentation in the hypotheses. -/
theorem exists_quadratic_central_order_presentation
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    (d : Module.finrank K L = 2) (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (C : VariableChange K) (A B e : K) (s : L) (g : L ≃ₐ[K] L),
      C • W = shortWeierstrassCurve A B ∧ e ≠ 0 ∧
      s^2 = algebraMap K L e ∧ g s = -s ∧
      ∀ (L₀ L₁ L₂ : ℂ → ℂ),
        HasMeromorphicHasseWeilL (W.baseChange L) L₀ →
        HasMeromorphicHasseWeilL W L₁ →
        HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂ →
        meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₁ 1 + meromorphicOrderAt L₂ 1 := by
  obtain ⟨C,A,B,hm⟩ := exists_short_model W
  obtain ⟨g,_,s,e,_,he,hsg,hs⟩ := quadratic_extension_anti_fixed_sqrt (L:=L) d
  refine ⟨C,A,B,e,s,g,hm,he,hs,hsg,?_⟩
  intro L₀ L₁ L₂ h₀ h₁ h₂
  exact actual_quadratic_central_order_eq d g W C A B e hm he s hs hsg h₀ h₁ h₂

/-- A meromorphic quotient of the actual Euler products gives the missing
factor when the central-order difference is nonnegative. The quotient
is normalized at removable singularities, and agrees with the genuine
L-series on its convergence half-plane. -/
private theorem continuation_of_corrected_quotient
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    (W₀ : WeierstrassCurve L) (W₁ W₂ : WeierstrassCurve K)
    (Q : ℂ → ℂ) (hQm : Meromorphic Q)
    (hQa : ∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0)
    (hQ : ∀ z : ℂ, (3:ℝ)/2 < z.re →
      W₀.LSeries z = Q z * (W₁.LSeries z * W₂.LSeries z))
    {L₀ L₁ : ℂ → ℂ}
    (h₀ : HasMeromorphicHasseWeilL W₀ L₀)
    (h₁ : HasMeromorphicHasseWeilL W₁ L₁)
    (n : ℕ) (ho : meromorphicOrderAt L₀ 1 =
      meromorphicOrderAt L₁ 1 + ((n:ℤ):WithTop ℤ)) :
    ∃ L₂, HasMeromorphicHasseWeilL W₂ L₂ ∧
      meromorphicOrderAt L₂ 1 = ((n:ℤ):WithTop ℤ) := by
  let f : ℂ → ℂ := L₀/(Q*L₁)
  have hf : Meromorphic f := h₀.1.div (hQm.mul h₁.1)
  have hfo : meromorphicOrderAt f 1 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (L₀/(Q*L₁)) 1 = _
    rw [meromorphicOrderAt_div (h₀.1 1) ((hQm.mul h₁.1) 1),
      meromorphicOrderAt_mul_of_ne_zero (hQa 1 (by norm_num)).1 (hQa 1 (by norm_num)).2,ho]
    lift meromorphicOrderAt L₁ 1 to ℤ using continuation_meromorphicOrderAt_ne_top h₁ 1 with a ha
    rw [← WithTop.coe_add,← WithTop.LinearOrderedAddCommGroup.coe_sub,WithTop.coe_eq_coe]
    ring
  let L₂ := toMeromorphicNFOn f Set.univ
  have hNF (z : ℂ) : MeromorphicNFAt L₂ z :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ z)
  have hLo : meromorphicOrderAt L₂ 1 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (toMeromorphicNFOn f Set.univ) 1 = _
    rw [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (Set.mem_univ 1),hfo]
  refine ⟨L₂,⟨fun z => (hNF z).meromorphicAt,
    (hNF 1).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hLo]; simp),?_⟩,hLo⟩
  intro z hz
  have hQz := hQa z (by linarith)
  have hLz : L₁ z ≠ 0 := by
    rw [h₁.2.2 z hz]
    exact weierstrassLSeries_ne_zero W₁ hz
  have hfa : AnalyticAt ℂ f z :=
    (continuation_analyticAt_of_re_gt h₀ hz).div
      (hQz.1.mul (continuation_analyticAt_of_re_gt h₁ hz)) (mul_ne_zero hQz.2 hLz)
  change toMeromorphicNFOn f Set.univ z = W₂.LSeries z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn (Set.mem_univ z),
    toMeromorphicNFAt_eq_self.mpr hfa.meromorphicNFAt]
  change L₀ z / (Q z * L₁ z) = W₂.LSeries z
  rw [h₀.2.2 z hz,hQ z hz]
  exact (div_eq_iff (mul_ne_zero hQz.2 hLz)).mpr (by rw [h₁.2.2 z hz]; ring)

private theorem quadraticRoot_ne_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {e : K} {s : L} (he : e ≠ 0) (hs : s^2 = algebraMap K L e) : s ≠ 0 := by
  intro h
  apply he
  apply (algebraMap K L).injective
  simpa [h] using hs.symm

/-- The analytic-rank clauses of weak BSD synthesize independently of
Tate–Shafarevich finiteness. No L-series product is assumed. -/
theorem weakBSD_quadratic_synthesis
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hW : WeakBSD K W)
    (hT : WeakBSD K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    WeakBSD L (W.baseChange L) := by
  obtain ⟨L₁,h₁,ho₁⟩ := hW
  obtain ⟨L₂,h₂,ho₂⟩ := hT
  obtain ⟨M,hM,hord⟩ := actual_quadratic_central_order_continuation d g W C A B e hm he s hs hsg h₁ h₂
  refine ⟨M,hM,?_⟩
  rw [hord,ho₁,ho₂,finrank_quadratic_baseChange d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs,Nat.cast_add,WithTop.coe_add]

/-- Genuine two-out-of-three cancellation of weak BSD over abstract
number fields. The missing factor's normalized continuation is constructed
from the actual Euler identity and the known rank difference. -/
theorem weakBSD_quadratic_cancel
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hWL : WeakBSD L (W.baseChange L))
    (hOne : WeakBSD K W ∨ WeakBSD K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    WeakBSD K W ∧ WeakBSD K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs
  obtain ⟨L₀,h₀,ho₀⟩ := hWL
  obtain ⟨Q,_,_,_,_,_,_,_,_,_,_,hQm,hQa,hQ⟩ := actual_quadratic_euler_correction d g W C A B e hm he s hs hsg
  rcases hOne with hW | hT
  · obtain ⟨L₁,h₁,ho₁⟩ := hW
    have ho : meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₁ 1 +
        ((Module.finrank ℤ T.toAffine.Point : ℤ) : WithTop ℤ) := by
      rw [ho₀,ho₁,hrks,Nat.cast_add,WithTop.coe_add]
    obtain ⟨L₂,h₂,ho₂⟩ := continuation_of_corrected_quotient (W.baseChange L) W T Q
      hQm hQa hQ h₀ h₁ (Module.finrank ℤ T.toAffine.Point) ho
    exact ⟨⟨L₁,h₁,ho₁⟩,⟨L₂,h₂,ho₂⟩⟩
  · obtain ⟨L₂,h₂,ho₂⟩ := hT
    have ho : meromorphicOrderAt L₀ 1 = meromorphicOrderAt L₂ 1 +
        ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) := by
      rw [ho₀,ho₂,hrks,Nat.cast_add,WithTop.coe_add,add_comm]
    have hQ' (z : ℂ) (hz : (3:ℝ)/2 < z.re) :
        (W.baseChange L).LSeries z = Q z * (T.LSeries z * W.LSeries z) := by
      rw [hQ z hz,mul_comm (W.LSeries z) (T.LSeries z)]
    obtain ⟨L₁,h₁,ho₁⟩ := continuation_of_corrected_quotient (W.baseChange L) T W Q
      hQm hQa hQ' h₀ h₂ (Module.finrank ℤ W.toAffine.Point) ho
    exact ⟨⟨L₁,h₁,ho₁⟩,⟨L₂,h₂,ho₂⟩⟩

/-- When both factors have holomorphic central continuations and their
central orders each dominate the corresponding algebraic rank, equality
for the base change forces equality for both. This includes rank-zero
descent without any further analytic-rank comparison. -/
theorem weakBSD_quadratic_descent_of_rank_le_order
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (d : Module.finrank K L = 2) (g : L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂)
    (h₁ : ((Module.finrank ℤ W.toAffine.Point : ℤ):WithTop ℤ) ≤ meromorphicOrderAt L₁ 1)
    (h₂ : ((Module.finrank ℤ (shortWeierstrassCurve (e^2*A) (e^3*B)).toAffine.Point : ℤ):WithTop ℤ) ≤
      meromorphicOrderAt L₂ 1)
    (hWL : WeakBSD L (W.baseChange L)) :
    WeakBSD K W ∧ WeakBSD K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  let T := shortWeierstrassCurve (e^2*A) (e^3*B)
  obtain ⟨LB,hLB,hoB⟩ := hWL
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs
  have hsum := actual_quadratic_central_order_eq d g W C A B e hm he s hs hsg hLB hL₁ hL₂
  rw [hoB,hrks,Nat.cast_add,WithTop.coe_add] at hsum
  lift meromorphicOrderAt L₁ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₁ 1 with a₁ ha₁
  lift meromorphicOrderAt L₂ 1 to ℤ using continuation_meromorphicOrderAt_ne_top hL₂ 1 with a₂ ha₂
  have hsum' : (Module.finrank ℤ W.toAffine.Point : ℤ) +
      (Module.finrank ℤ T.toAffine.Point : ℤ) = a₁ + a₂ := by
    simp only [← WithTop.coe_add,WithTop.coe_eq_coe] at hsum
    exact hsum
  have ha₁' : (Module.finrank ℤ W.toAffine.Point : ℤ) ≤ a₁ := WithTop.coe_le_coe.mp h₁
  have ha₂' : (Module.finrank ℤ T.toAffine.Point : ℤ) ≤ a₂ := WithTop.coe_le_coe.mp h₂
  have he₁ : a₁ = (Module.finrank ℤ W.toAffine.Point : ℤ) := by omega
  have he₂ : a₂ = (Module.finrank ℤ T.toAffine.Point : ℤ) := by omega
  exact ⟨⟨L₁,hL₁,by rw [← ha₁,he₁]⟩,⟨L₂,hL₂,by rw [← ha₂,he₂]⟩⟩

/-- Weak BSD and finite Sha synthesize using the independently proved
analytic and arithmetic comparisons. -/
theorem weakBSDAndFiniteSha_quadratic_synthesis
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hW : WeakBSDAndFiniteSha K W)
    (hT : WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    letI := incAlg hKL
    WeakBSDAndFiniteSha L (W.baseChange L) := by
  letI := incAlg hKL
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  have hfin := (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs).mpr ⟨hW.1,hT.1⟩
  exact ⟨hfin,weakBSD_quadratic_synthesis d g W C A B e hm he s hsg hs hW.2 hT.2⟩

/-- Weak BSD plus finite Sha over the quadratic extension and just the
analytic-rank clause for either factor give both complete factor
predicates. Sha finiteness for the factors follows from the base change. -/
theorem weakBSDAndFiniteSha_quadratic_cancel
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hOne : WeakBSD K W ∨ WeakBSD K (shortWeierstrassCurve (e^2*A) (e^3*B))) :
    WeakBSDAndFiniteSha K W ∧ WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  letI := incAlg hKL
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  obtain ⟨hfin₁,hfin₂⟩ := (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs).mp hWL.1
  obtain ⟨h₁,h₂⟩ := weakBSD_quadratic_cancel d g W C A B e hm he s hsg hs hWL.2 hOne
  exact ⟨⟨hfin₁,h₁⟩,⟨hfin₂,h₂⟩⟩

/-- Rank-zero descent is the nonnegative-central-order instance of the
general one-sided comparison theorem, with independently descended
Sha finiteness. Both holomorphic factor continuations are explicit
hypotheses in this version. -/
theorem weakBSDAndFiniteSha_quadratic_rankZero_descent
    {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (hKL : K ≤ L) (d : letI := incAlg hKL; Module.finrank K L = 2)
    (g : letI := incAlg hKL; L ≃ₐ[K] L)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) (A B e : K)
    (hm : C • W = shortWeierstrassCurve A B) (he : e ≠ 0)
    (s : L) (hsg : g s = -s) (hs : letI := incAlg hKL; s^2 = algebraMap K L e)
    [(shortWeierstrassCurve (e^2*A) (e^3*B)).IsElliptic]
    {L₁ L₂ : ℂ → ℂ}
    (hL₁ : HasMeromorphicHasseWeilL W L₁)
    (hL₂ : HasMeromorphicHasseWeilL (shortWeierstrassCurve (e^2*A) (e^3*B)) L₂)
    (hWL : letI := incAlg hKL; WeakBSDAndFiniteSha L (W.baseChange L))
    (hrank0 : letI := incAlg hKL; Module.finrank ℤ (W.baseChange L).toAffine.Point = 0) :
    WeakBSDAndFiniteSha K W ∧ WeakBSDAndFiniteSha K (shortWeierstrassCurve (e^2*A) (e^3*B)) := by
  letI := incAlg hKL
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  have hrks := finrank_quadratic_baseChange d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs
  have hrk₁ : Module.finrank ℤ W.toAffine.Point = 0 := by omega
  have hrk₂ : Module.finrank ℤ (shortWeierstrassCurve (e^2*A) (e^3*B)).toAffine.Point = 0 := by omega
  have h₁ : ((Module.finrank ℤ W.toAffine.Point : ℤ):WithTop ℤ) ≤ meromorphicOrderAt L₁ 1 := by
    simpa [hrk₁] using hL₁.2.1.meromorphicOrderAt_nonneg
  have h₂ : ((Module.finrank ℤ (shortWeierstrassCurve (e^2*A) (e^3*B)).toAffine.Point : ℤ):WithTop ℤ) ≤ meromorphicOrderAt L₂ 1 := by
    simpa [hrk₂] using hL₂.2.1.meromorphicOrderAt_nonneg
  obtain ⟨hf₁,hf₂⟩ := (finite_pointSha_quadraticBaseChange_iff hKL d g W C A B e hm he s
    (quadraticRoot_ne_zero he hs) hsg hs).mp hWL.1
  obtain ⟨hw₁,hw₂⟩ := weakBSD_quadratic_descent_of_rank_le_order d g W C A B e hm he s hsg hs
    hL₁ hL₂ h₁ h₂ hWL.2
  exact ⟨⟨hf₁,hw₁⟩,⟨hf₂,hw₂⟩⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
