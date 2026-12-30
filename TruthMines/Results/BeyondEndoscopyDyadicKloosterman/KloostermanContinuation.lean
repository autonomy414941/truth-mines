-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.Statement
import TruthMines.Core.NumberTheory.Arith.Artin.DedekindNonvanishing
public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Meromorphic.NormalForm
public import TruthMines.Core.Combinatorics.GaussianBinomial

/-! Meromorphic continuation of the evaluated series, using the actual
Dedekind-zeta continuation and class number residue. The finite factors
are entire geometric polynomials, including at their removable zeros. -/
@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Topology
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

open TruthMines.Core.Combinatorics.GaussianBinomial

variable {K : Type} [Field K] [NumberField K]

theorem qBinom_one_right (e : ℕ) (x : ℂ) :
    qBinom e 1 x = ∑ j ∈ Finset.range (e+1), x^j := by
  induction e with
  | zero => simp [qBinom_zero_left]
  | succ e ih =>
    rw [qBinom_succ_succ e 0,qBinom_zero_right,ih,pow_one]
    have H := Finset.sum_range_succ' (fun j : ℕ=>x^j) (e+1)
    simp only [pow_succ',pow_zero,←Finset.mul_sum] at H
    rw [H]
    ring

def determinantGeom (c : 𝓞 K) (v : FinPlace K) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (multiplicity v.asIdeal (Ideal.span {c})+1),
    ((v.asIdeal.absNorm:ℂ)^(-z))^j

def determinantGeomProduct (c : 𝓞 K) (z : ℂ) : ℂ :=
  ∏ v ∈ (idealExponents (Ideal.span {c})).support, determinantGeom c v z

theorem primePower_norm_lt_one {z : ℂ} (hz : 0 < z.re) (v : FinPlace K) :
    ‖(v.asIdeal.absNorm : ℂ)^(-z)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)),Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) (by linarith)

theorem determinantGeom_eq_ratio (c : 𝓞 K) {z : ℂ} (hz : 0 < z.re) (v : FinPlace K) :
    determinantGeom c v z =
      (1-(v.asIdeal.absNorm:ℂ)^(-(((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*z)))/
        (1-(v.asIdeal.absNorm:ℂ)^(-z)) := by
  have hn := primePower_norm_lt_one hz v
  have h : (v.asIdeal.absNorm:ℂ)^(-z) ≠ 1 := by intro e; rw [e,norm_one] at hn; linarith
  unfold determinantGeom
  rw [geom_sum_eq h,←Complex.cpow_nat_mul]
  have e : ((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*(-z)=
    -(((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*z) := by ring
  rw [e]
  have H : 1-(v.asIdeal.absNorm:ℂ)^(-z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp [H,sub_ne_zero.mpr h]
  ring

theorem determinantGeomProduct_eq_ratio {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : 0 < z.re) :
    determinantGeomProduct c z =
      ∏ᶠ v : FinPlace K,
        (1-(v.asIdeal.absNorm:ℂ)^(-(((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*z)))/
          (1-(v.asIdeal.absNorm:ℂ)^(-z)) := by
  let s := (idealExponents (Ideal.span {c})).support
  rw [finprod_eq_prod_of_mulSupport_subset _ (s:=s)]
  · unfold determinantGeomProduct
    exact Finset.prod_congr rfl (fun v _=>determinantGeom_eq_ratio c hz v)
  · intro v hv
    by_contra h
    have E := Finsupp.notMem_support_iff.mp h
    rw [idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)] at E
    apply hv
    have H := primePower_norm_lt_one hz v
    have h0 : (v.asIdeal.absNorm:ℂ)^(-z) ≠ 1 := by intro e;rw [e,norm_one] at H;linarith
    simp [E,sub_ne_zero.mpr (Ne.symm h0)]

theorem determinantGeomProduct_analytic (c : 𝓞 K) (z : ℂ) :
    AnalyticAt ℂ (determinantGeomProduct c) z := by
  unfold determinantGeomProduct
  apply Finset.analyticAt_fun_prod
  intro v _
  have hpow : Differentiable ℂ (fun w : ℂ => (v.asIdeal.absNorm:ℂ)^(-w)) :=
    differentiable_id.neg.const_cpow (Or.inl (by exact_mod_cast
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'))
  unfold determinantGeom
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (hpow.pow j).analyticAt z

theorem determinantGeomProduct_ne_zero (c : 𝓞 K) {z : ℂ} (hz : 0 < z.re) :
    determinantGeomProduct c z ≠ 0 := by
  unfold determinantGeomProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  rw [determinantGeom_eq_ratio c hz v]
  have H := primePower_norm_lt_one hz v
  have hn : (v.asIdeal.absNorm:ℂ)^(-z) ≠ 1 := by intro e;rw [e,norm_one] at H;linarith
  have hN : (v.asIdeal.absNorm:ℂ)^(-(((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*z)) ≠ 1 := by
    have E := primePower_norm_lt_one (z:=((multiplicity v.asIdeal (Ideal.span {c})+1:ℕ):ℂ)*z)
      (by simp [Complex.mul_re]; positivity) v
    intro e
    rw [e,norm_one] at E
    linarith
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hN)) (sub_ne_zero.mpr (Ne.symm hn))

theorem continuation_at_one {g : ℂ→ℂ} (hg : IsContinuation K g) :
    g 1 = (dedekindZeta_residue K : ℂ) := by
  have h : Tendsto (fun s : ℝ=>g (s:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (g 1)) := by
    have C := (hg.entire.continuous.comp Complex.continuous_ofReal).continuousAt (x:=(1:ℝ))
    have E : (fun s:ℝ=>g (s:ℂ)) = g ∘ Complex.ofReal := by
      funext s
      rfl
    rw [E]
    simpa only [Function.comp_apply,Complex.ofReal_one] using C.tendsto.mono_left nhdsWithin_le_nhds
  have H := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  apply tendsto_nhds_unique h
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hS : 1 < s := hs
  exact (hg.eqOn (s:ℂ) (by simpa using hS)).symm

/-- The local numerator after removing the simple pole by multiplication
with z-1/2. The algebraic expression is also meaningful away from this
pole and allows possible poles in the left half-plane. -/
def bePoleRemoved (c : 𝓞 K) (g : ℂ→ℂ) (z : ℂ) : ℂ :=
  ((4:ℂ)^Module.finrank ℚ K * g (2*z) * z * determinantGeomProduct c z) /
    (2*g (z+1))

def beContinuation (c : 𝓞 K) (g : ℂ→ℂ) (z : ℂ) : ℂ :=
  bePoleRemoved c g z/(z-1/2)

theorem continuation_den_ne_zero {g : ℂ→ℂ} (hg : IsContinuation K g)
    {z : ℂ} (hz : 0 < z.re) : g (z+1) ≠ 0 := by
  have hs : 1 < (z+1).re := by simp; linarith
  rw [hg.eqOn _ hs,add_sub_cancel_right]
  exact mul_ne_zero (fun e=>by norm_num [e] at hz) (TruthMines.Core.NumberTheory.Artin.Dedekind.dedekindZeta_ne_zero_right hs)

theorem bePoleRemoved_num_analytic (c : 𝓞 K) {g : ℂ→ℂ}
    (hg : IsContinuation K g) (z : ℂ) :
    AnalyticAt ℂ (fun w => (4:ℂ)^Module.finrank ℚ K * g (2*w) * w * determinantGeomProduct c w) z :=
  (((analyticAt_const.mul ((hg.entire.analyticAt _).comp
    (analyticAt_const.mul analyticAt_id))).mul analyticAt_id).mul
    (determinantGeomProduct_analytic c z))

theorem bePoleRemoved_den_analytic {g : ℂ→ℂ} (hg : IsContinuation K g) (z : ℂ) :
    AnalyticAt ℂ (fun w => 2*g (w+1)) z :=
  analyticAt_const.mul ((hg.entire.analyticAt _).comp (analyticAt_id.add analyticAt_const))

theorem bePoleRemoved_analytic (c : 𝓞 K) {g : ℂ→ℂ}
    (hg : IsContinuation K g) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (bePoleRemoved c g) z :=
  (bePoleRemoved_num_analytic c hg z).div (bePoleRemoved_den_analytic hg z)
    (mul_ne_zero (by norm_num) (continuation_den_ne_zero hg hz))

theorem bePoleRemoved_meromorphic (c : 𝓞 K) {g : ℂ→ℂ} (hg : IsContinuation K g) :
    MeromorphicOn (bePoleRemoved c g) Set.univ := fun z _ =>
  (bePoleRemoved_num_analytic c hg z).meromorphicAt.div (bePoleRemoved_den_analytic hg z).meromorphicAt

theorem beContinuation_meromorphic (c : 𝓞 K) {g : ℂ→ℂ} (hg : IsContinuation K g) :
    MeromorphicOn (beContinuation c g) Set.univ := fun z _ =>
  (bePoleRemoved_meromorphic c hg z (Set.mem_univ _)).div
    (analyticAt_id.sub analyticAt_const).meromorphicAt

theorem beContinuation_analytic (c : 𝓞 K) {g : ℂ→ℂ} (hg : IsContinuation K g)
    {z : ℂ} (hz : 0 < z.re) (hne : z ≠ 1/2) :
    AnalyticAt ℂ (beContinuation c g) z :=
  (bePoleRemoved_analytic c hg hz).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)

theorem beContinuation_closed {c : 𝓞 K} (hc : c ≠ 0) {g : ℂ→ℂ}
    (hg : IsContinuation K g) {z : ℂ} (hz : 1/2 < z.re) :
    beContinuation c g z = beKloostermanClosedForm K c z := by
  have h0 : 0 < z.re := by linarith
  have h1 : 1 < (2*z).re := by simp [Complex.mul_re];linarith
  have h2 : 1 < (z+1).re := by simp;linarith
  have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have hz1 : z-1/2 ≠ 0 := by
    intro h
    have E := Complex.ext_iff.mp (sub_eq_zero.mp h)
    norm_num at E
    linarith [E.1]
  unfold beContinuation bePoleRemoved beKloostermanClosedForm
  rw [hg.eqOn _ h1,hg.eqOn _ h2,add_sub_cancel_right,determinantGeomProduct_eq_ratio hc h0]
  rw [show 2*z-1=2*(z-1/2) by ring]
  generalize hw : (z-1/2:ℂ)=w
  have hw0 : w≠0 := hw ▸ hz1
  field_simp [hz0,hw0,TruthMines.Core.NumberTheory.Artin.Dedekind.dedekindZeta_ne_zero_right h2]

theorem bePoleRemoved_residue {c : 𝓞 K} (hc : c ≠ 0) {g : ℂ→ℂ}
    (hg : IsContinuation K g) :
    bePoleRemoved c g (1/2) = beKloostermanResidue K c := by
  have e1 : (2:ℂ)*(1/2)=1 := by norm_num
  have e2 : (1:ℂ)/2+1=3/2 := by ring
  have e3 : 1 < ((3:ℂ)/2).re := by norm_num
  unfold bePoleRemoved beKloostermanResidue
  rw [e1,e2,continuation_at_one hg,hg.eqOn _ e3,determinantGeomProduct_eq_ratio hc (by norm_num)]
  field_simp [TruthMines.Core.NumberTheory.Artin.Dedekind.dedekindZeta_ne_zero_right e3]
  ring

theorem beContinuation_residue {c : 𝓞 K} (hc : c ≠ 0) {g : ℂ→ℂ}
    (hg : IsContinuation K g) :
    meromorphicOrderAt (beContinuation c g) (1/2) = (-1:ℤ) ∧
    beKloostermanResidue K c ≠ 0 ∧
    Tendsto (fun z=> (z-1/2)*beContinuation c g z) (𝓝[≠] (1/2:ℂ))
      (𝓝 (beKloostermanResidue K c)) := by
  have hH := bePoleRemoved_analytic c hg (z:=(1/2:ℂ)) (by norm_num)
  have hnH : bePoleRemoved c g (1/2) ≠ 0 := by
    unfold bePoleRemoved
    apply div_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simpa using hg.one_ne_zero)
        · norm_num
      · exact determinantGeomProduct_ne_zero c (by norm_num)
    · exact mul_ne_zero (by norm_num) (continuation_den_ne_zero hg (by norm_num))
  have hm := beContinuation_meromorphic c hg (1/2) (Set.mem_univ _)
  refine ⟨(meromorphicOrderAt_eq_int_iff hm).2 ⟨bePoleRemoved c g,hH,hnH,Eventually.of_forall ?_⟩,
    (bePoleRemoved_residue hc hg) ▸ hnH,?_⟩
  · intro z
    simp [beContinuation,div_eq_mul_inv,zpow_neg,smul_eq_mul,mul_comm]
  rw [←bePoleRemoved_residue hc hg]
  apply (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hZ : z-1/2 ≠ 0 := sub_ne_zero.mpr hz
  change bePoleRemoved c g z=(z-1/2)*(bePoleRemoved c g z/(z-1/2))
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ hZ]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
