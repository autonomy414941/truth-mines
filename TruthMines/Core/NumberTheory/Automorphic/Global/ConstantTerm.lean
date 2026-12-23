/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice
public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
public import Mathlib.RepresentationTheory.Basic
import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Adelic covolume one, unipotent Haar measures, and parabolic constant terms

1. Proves `adele_dx_domain_eq_one` (`Adele.dx K s = 1` for every additive
   fundamental domain `s` of `K` in `𝔸_K`) via Tate's standard Gaussian-indicator
   test tensor and adelic Poisson summation, and deduces unimodularity of
   multiplication by `α ∈ Kˣ` on `(𝔸_K, dx)`.
2. Equips every root-pattern unipotent group `r.grp (Adele K) ≤ AdelicGL n K`
   with its canonical left- and right-invariant Haar measure
   `PatternUnipotent.adelicHaar r K` (via measure-preserving triangular coordinate
   shears) normalized to have covolume `1` modulo its discrete `K`-rational
   unipotent lattice `PatternUnipotent.rationalSubgroup r K`.
3. Defines parabolic constant terms and the continuous function-level cuspidality
   predicate `IsCuspidalAutomorphicFunction` (with its complex submodule
   `cuspidalFunctionSubmodule` and right-translation `AdelicGL n K`-representation
   `cuspidalRightAction`), and proves the all-rank maximal-parabolic cuspidality
   reduction theorem `isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero`
   (Cogdell–Piatetski-Shapiro, *Publ. Math. IHÉS* 79 (1994), §6, p. 189).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

section AdelicHaarNormalization

open Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Transcendence
open scoped ENNReal

variable {K : Type*} [Field K] [NumberField K]

private theorem standard_one_eq_ofReal_nonneg (v : Place K) (y : v.Completion) :
    (1 : CFT.Hecke K).standard v y = (((1 : CFT.Hecke K).standard v y).re : ℂ) ∧
      0 ≤ ((1 : CFT.Hecke K).standard v y).re := by
  cases v with
  | inf w =>
    rcases w.isReal_or_isComplex with hw | hw
    · rw [CFT.Hecke.standard_real 1 hw, CFT.Hecke.parityBit_one]
      let r : ℝ := Wave.G 0 0 (Place.Infinity.equivReal hw y)
      have hr : Place.Infinity.wave hw 0 0 y = (r : ℂ) := rfl
      have hpos : 0 ≤ r := by
        dsimp [r, Wave.G, Wave.gaussian]
        rw [Wave.H_zero, one_mul]
        positivity
      rw [hr, Complex.ofReal_re]
      exact ⟨rfl, hpos⟩
    · rw [CFT.Hecke.standard_complex 1 hw]
      let r : ℝ := Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw y‖ ^ 2)
      change (r : ℂ) = (((r : ℂ).re : ℝ) : ℂ) ∧ 0 ≤ (r : ℂ).re
      rw [Complex.ofReal_re]
      exact ⟨rfl, by dsimp [r]; positivity⟩
  | fin w =>
    have hfun : (1 : CFT.Hecke K).standard (.fin w) = (Place.fin w).basic := by
      simp [CFT.Hecke.standard]
    rw [hfun]
    dsimp [Place.basic]
    by_cases hy : ‖y‖ ≤ 1
    · have hmem : y ∈ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := hy
      rw [Set.indicator_of_mem hmem]
      simp
    · have hnot : y ∉ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := hy
      rw [Set.indicator_of_notMem hnot]
      simp

private theorem standard_one_at_zero (v : Place K) :
    ((1 : CFT.Hecke K).standard v 0).re = 1 := by
  cases v with
  | inf w =>
    rcases w.isReal_or_isComplex with hw | hw
    · rw [CFT.Hecke.standard_real 1 hw, CFT.Hecke.parityBit_one]
      change ((Wave.G 0 0 (Place.Infinity.equivReal hw 0) : ℂ)).re = 1
      rw [Complex.ofReal_re, map_zero]
      simp [Wave.G, Wave.H_zero, Wave.gaussian]
    · rw [CFT.Hecke.standard_complex 1 hw, Complex.ofReal_re, map_zero]
      simp
  | fin w =>
    have hfun : (1 : CFT.Hecke K).standard (.fin w) = (Place.fin w).basic := by
      simp [CFT.Hecke.standard]
    rw [hfun]
    dsimp [Place.basic]
    have hmem : (0 : (Place.fin w).Completion) ∈ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := by
      simp
    rw [Set.indicator_of_mem hmem, Complex.one_re]

private theorem traceSum_standard_one_ne_zero :
    Thesis.traceSum (1 : CFT.Hecke K).standard ≠ 0 := by
  let f : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf : Thesis.Test f := (1 : CFT.Hecke K).test_standard
  let r : ∀ v : Place K, v.Completion → ℝ := fun v y => (f v y).re
  let R : K → ℝ := fun x => ∏ᶠ v : Place K, r v (algebraMap K (Adele K) x v)
  have htensor : ∀ x : K, Thesis.tensor f (algebraMap K (Adele K) x) = (R x : ℂ) := by
    intro x
    let z : Adele K := algebraMap K (Adele K) x
    have hfin : Function.HasFiniteMulSupport (fun v : Place K => r v (z v)) := by
      refine (hf.finite z).subset ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1
      apply hv
      dsimp only [r]
      rw [h1, Complex.one_re]
    change (∏ᶠ v : Place K, f v (z v)) = ((∏ᶠ v : Place K, r v (z v) : ℝ) : ℂ)
    have hpt : (fun v : Place K => f v (z v)) =
        (fun v : Place K => Complex.ofRealHom (r v (z v))) :=
      funext fun v => (standard_one_eq_ofReal_nonneg v (z v)).1
    rw [hpt]
    exact (map_finprod Complex.ofRealHom hfin).symm
  have hR_nonneg : ∀ x : K, 0 ≤ R x :=
    fun x => finprod_nonneg fun v => (standard_one_eq_ofReal_nonneg v _).2
  have hR_zero : R 0 = 1 := by
    have h0 : (fun v : Place K => r v (algebraMap K (Adele K) 0 v)) = fun _ => 1 := by
      funext v
      dsimp only [r, f]
      rw [map_zero]
      exact standard_one_at_zero v
    dsimp only [R]
    rw [h0]
    exact finprod_one
  have hsum_C : Summable (fun x : K => (R x : ℂ)) :=
    hf.summable.congr htensor
  have hsum_R : Summable R :=
    (Complex.reCLM.summable hsum_C).congr fun x => Complex.ofReal_re (R x)
  have hre_ge : (1 : ℝ) ≤ (Thesis.traceSum f).re := by
    have htr : Thesis.traceSum f = ∑' x : K, (R x : ℂ) := by
      dsimp [Thesis.traceSum]
      exact tsum_congr htensor
    have hre : (Thesis.traceSum f).re = ∑' x : K, R x := by
      rw [htr]
      change Complex.reCLM (∑' x : K, (R x : ℂ)) = ∑' x : K, R x
      rw [Complex.reCLM.map_tsum hsum_C]
      exact tsum_congr fun x => Complex.ofReal_re (R x)
    rw [hre, ← hR_zero]
    exact hsum_R.le_tsum 0 fun x _ => hR_nonneg x
  intro hzero
  rw [hzero, Complex.zero_re] at hre_ge
  linarith

/-- Every additive fundamental domain for `K` in `𝔸_K` has normalized Haar volume `1`. -/
theorem adele_dx_domain_eq_one {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s (dx K)) :
    dx K s = 1 := by
  obtain ⟨s₀, hs₀, hvol₀⟩ := exists_domain K
  have hhat := Thesis.traceSum_hat hs₀ hvol₀ (1 : CFT.Hecke K).test_standard
  rw [← Thesis.poisson (1 : CFT.Hecke K).test_standard] at hhat
  have hrealC : ((dx K).real s₀ : ℂ) = 1 := by
    apply mul_right_cancel₀ (traceSum_standard_one_ne_zero (K := K))
    rw [one_mul]
    exact hhat.symm
  have hreal : (dx K).real s₀ = 1 := by exact_mod_cast hrealC
  have hs₀_one : dx K s₀ = 1 := by
    rw [Measure.real] at hreal
    exact (ENNReal.toReal_eq_one_iff (dx K s₀)).mp hreal
  rw [hs.measure_eq hs₀, hs₀_one]

/-- Real-valued Haar covolume `1` for every additive fundamental domain of `K` in `𝔸_K`. -/
theorem adele_dx_domain_real_eq_one {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s (dx K)) :
    (dx K).real s = 1 := by
  rw [Measure.real, adele_dx_domain_eq_one hs, ENNReal.toReal_one]

/-- Exact measurable fundamental domain for `K` in `𝔸_K` contained in a compact set. -/
theorem exists_compact_exact_adele_domain (K : Type*) [Field K] [NumberField K] :
    ∃ s : Set (Adele K), MeasurableSet s ∧
      (∃ S : Set (Adele K), IsCompact S ∧ s ⊆ S) ∧
      ∀ x : Adele K, ∃! h : principal K, h +ᵥ x ∈ s := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hsub, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap K (Adele K) a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, hm, ⟨S, hc, hsub⟩, hu⟩

/-- Topological additive-group automorphism of `Adele K` given by multiplication by `α ∈ Kˣ`. -/
def mulRationalUnitAdeleEquiv (α : Kˣ) : Adele K ≃ₜ+ Adele K where
  toFun x := algebraMap K (Adele K) α.val * x
  invFun x := algebraMap K (Adele K) (α⁻¹ : Kˣ).val * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  map_add' x y := mul_add _ x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Dilation by `α ∈ Kˣ` maps any exact measurable fundamental domain `s` of
`Adele.principal K` in `Adele K` to an additive fundamental domain `(mulRationalUnitAdeleEquiv α) '' s`. -/
theorem isAddFundamentalDomain_image_mul_rationalUnit (α : Kˣ)
    {s : Set (Adele K)} (hs_meas : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : principal K, h +ᵥ a ∈ s) :
    IsAddFundamentalDomain (principal K) (mulRationalUnitAdeleEquiv α '' s) (dx K) := by
  let m := mulRationalUnitAdeleEquiv α
  have hs'_meas : MeasurableSet (m '' s) :=
    m.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hs_meas
  refine .mk' hs'_meas.nullMeasurableSet fun x => ?_
  let pEquiv : principal K ≃ principal K :=
    { toFun := fun h => ⟨m.symm h.val, by
        obtain ⟨a, ha⟩ := h.property
        exact ⟨(α⁻¹ : Kˣ).val * a, by change algebraMap K (Adele K) _ = m.symm h.val; rw [map_mul, ha]; rfl⟩⟩
      invFun := fun h => ⟨m h.val, by
        obtain ⟨a, ha⟩ := h.property
        exact ⟨α.val * a, by change algebraMap K (Adele K) _ = m h.val; rw [map_mul, ha]; rfl⟩⟩
      left_inv := fun h => Subtype.ext (m.apply_symm_apply h.val)
      right_inv := fun h => Subtype.ext (m.symm_apply_apply h.val) }
  have hiff : ∀ h : principal K, h +ᵥ x ∈ m '' s ↔ pEquiv h +ᵥ m.symm x ∈ s := by
    intro h
    change h.val + x ∈ m '' s ↔ m.symm h.val + m.symm x ∈ s
    have hadd : m.symm (h.val + x) = m.symm h.val + m.symm x := map_add m.symm h.val x
    rw [← hadd]
    exact ⟨by rintro ⟨z, hz, hmz⟩; rw [← hmz, m.symm_apply_apply]; exact hz,
      fun hz => ⟨m.symm (h.val + x), hz, m.apply_symm_apply _⟩⟩
  obtain ⟨h₀, hh₀, hunique⟩ := hu (m.symm x)
  refine ⟨pEquiv.symm h₀, ?_, ?_⟩
  · dsimp only
    rw [hiff, pEquiv.apply_symm_apply]
    exact hh₀
  · intro h hh
    apply pEquiv.injective
    rw [pEquiv.apply_symm_apply]
    exact hunique (pEquiv h) ((hiff h).mp hh)

/-- Multiplication by any nonzero rational `α ∈ Kˣ` preserves `Adele.dx K`
(the adelic product formula on additive Haar measure). -/
theorem adele_measurePreserving_mul_rationalUnit (α : Kˣ) :
    MeasurePreserving (fun x : Adele K => algebraMap K (Adele K) α.val * x) (dx K) (dx K) := by
  let m := mulRationalUnitAdeleEquiv α
  let f : Adele K → Adele K := m
  have hf_cont : Continuous f := m.continuous
  have hleft : Function.LeftInverse m.symm f := m.left_inv
  have hright : Function.RightInverse m.symm f := m.right_inv
  let ν : Measure (Adele K) := Measure.map f (dx K)
  have hfin : IsFiniteMeasureOnCompacts ν :=
    ⟨fun C hC => by
      dsimp [ν]
      rw [Measure.map_apply hf_cont.measurable hC.isClosed.measurableSet]
      exact (m.toHomeomorph.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hopen : ν.IsOpenPosMeasure :=
    ⟨fun U hU hn => by
      dsimp [ν]
      rw [Measure.map_apply hf_cont.measurable hU.measurableSet]
      exact (hU.preimage hf_cont).measure_ne_zero (dx K) (hn.preimage hright.surjective)⟩
  have hinv : ν.IsAddLeftInvariant :=
    ⟨fun z => by
      obtain ⟨w, rfl⟩ := hright.surjective z
      have hcomp : ((f w + ·) ∘ f) = (f ∘ (w + ·)) :=
        funext fun x => (map_add m w x).symm
      dsimp [ν]
      rw [Measure.map_map (measurable_const_add _) hf_cont.measurable, hcomp,
        ← Measure.map_map hf_cont.measurable (measurable_const_add _),
        map_add_left_eq_self]⟩
  have hhaar : ν.IsAddHaarMeasure := { toIsFiniteMeasureOnCompacts := hfin,
                                       toIsOpenPosMeasure := hopen,
                                       toIsAddLeftInvariant := hinv }
  have hsmul : ν = ν.addHaarScalarFactor (dx K) • dx K :=
    Measure.isAddLeftInvariant_eq_smul ν (dx K)
  obtain ⟨s, hs_meas, -, hu⟩ := exists_compact_exact_adele_domain K
  have hs_dom : IsAddFundamentalDomain (principal K) s (dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  let s' : Set (Adele K) := m '' s
  have hs'_meas : MeasurableSet s' :=
    m.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hs_meas
  have hs'_dom : IsAddFundamentalDomain (principal K) s' (dx K) :=
    isAddFundamentalDomain_image_mul_rationalUnit α hs_meas hu
  have hν_s' : ν s' = 1 := by
    change Measure.map f (dx K) s' = 1
    rw [Measure.map_apply hf_cont.measurable hs'_meas]
    have hpre : f ⁻¹' s' = s := by
      ext x
      simp only [s', Set.mem_preimage, Set.mem_image]
      exact ⟨by rintro ⟨z, hz, hzx⟩; have hxz : z = x := hleft.injective hzx; rwa [← hxz],
        fun hx => ⟨x, hx, rfl⟩⟩
    rw [hpre, adele_dx_domain_eq_one hs_dom]
  have hc_one : ν.addHaarScalarFactor (dx K) = 1 := by
    have heval := congrArg (fun μ : Measure (Adele K) => μ s') hsmul
    rw [hν_s', Measure.smul_apply, adele_dx_domain_eq_one hs'_dom] at heval
    change (1 : ℝ≥0∞) = (ν.addHaarScalarFactor (dx K) : ℝ≥0∞) * 1 at heval
    rw [mul_one] at heval
    exact ENNReal.coe_eq_one.mp heval.symm
  have hν_eq : ν = dx K := by
    rw [hsmul, hc_one, one_smul]
  exact ⟨hf_cont.measurable, hν_eq⟩

end AdelicHaarNormalization

open Matrix Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal Classical

section TriangularShear

private theorem measurePreserving_coordShear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] [NumberField K]
    (i₀ : ι) (δ : (ι → Adele K) → Adele K)
    (hδ_meas : Measurable δ)
    (hδ_indep : ∀ (x : ι → Adele K) (a : Adele K), δ (Function.update x i₀ a) = δ x) :
    MeasurePreserving (fun x : ι → Adele K => Function.update x i₀ (x i₀ + δ x))
      (Measure.pi fun _ : ι => Adele.dx K) (Measure.pi fun _ : ι => Adele.dx K) := by
  let μ : Measure (Adele K) := Adele.dx K
  let πμ : Measure (ι → Adele K) := Measure.pi fun _ : ι => μ
  let P : ι → Prop := fun i => i = i₀
  let _ : Fintype (Subtype P) := Subtype.fintype P
  let _ : Fintype {i : ι // ¬ P i} := Subtype.fintype fun i => ¬ P i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Adele K) P
  have hmp_e := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) P
  let μ₁ : Measure (Subtype P → Adele K) := Measure.pi fun _ => μ
  let μ₂ : Measure ({i : ι // ¬ P i} → Adele K) := Measure.pi fun _ => μ
  let δ₂ : ({i : ι // ¬ P i} → Adele K) → (Subtype P → Adele K) :=
    fun w _ => δ (e.symm (0, w))
  have hδ₂_meas : Measurable δ₂ :=
    Measurable.of_eval fun _ =>
      hδ_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  let Φ : ((Subtype P → Adele K) × ({i : ι // ¬ P i} → Adele K)) →
      ((Subtype P → Adele K) × ({i : ι // ¬ P i} → Adele K)) :=
    fun p => (p.1 + δ₂ p.2, p.2)
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.add (hδ₂_meas.comp measurable_snd)).prodMk measurable_snd
  have hΦ_mp : MeasurePreserving Φ (μ₁.prod μ₂) (μ₁.prod μ₂) := by
    refine ⟨hΦ_meas, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply_symm (hΦ_meas (hs.prod ht))]
    have hslice : ∀ w : {i : ι // ¬ P i} → Adele K,
        μ₁ ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ => μ₁ s) w := by
      intro w
      by_cases hw : w ∈ t
      · rw [Set.indicator_of_mem hw]
        have hpre : ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = (· + δ₂ w) ⁻¹' s := by
          ext u
          change (u + δ₂ w ∈ s ∧ w ∈ t) ↔ u + δ₂ w ∈ s
          exact and_iff_left hw
        rw [hpre, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem hw]
        have hpre : ((Prod.mk · w) ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = ∅ := by
          ext u
          change (u + δ₂ w ∈ s ∧ w ∈ t) ↔ False
          exact ⟨fun h => hw h.2, False.elim⟩
        rw [hpre, measure_empty]
    rw [lintegral_congr hslice, lintegral_indicator_const ht, mul_comm]
  have hcomp : (fun x : ι → Adele K => Function.update x i₀ (x i₀ + δ x)) =
      (e.symm ∘ Φ ∘ e) := by
    funext x
    have hupd : e.symm (0, (e x).2) = Function.update x i₀ 0 := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hP : P i := rfl
        change (if h : P i then (0 : Subtype P → Adele K) ⟨i, h⟩ else ((e x).2) ⟨i, h⟩) =
          Function.update x i 0 i
        rw [dite_eq_left hP, Function.update_self]
        rfl
      · have hP : ¬ P i := hi
        change (if h : P i then (0 : Subtype P → Adele K) ⟨i, h⟩ else ((e x).2) ⟨i, h⟩) =
          Function.update x i₀ 0 i
        rw [dite_eq_right hP, Function.update_of_ne hi]
        rfl
    have hδx : δ (e.symm (0, (e x).2)) = δ x := by
      rw [hupd, hδ_indep x 0]
    funext i
    by_cases hi : i = i₀
    · subst hi
      have hP : P i := rfl
      change Function.update x i (x i + δ x) i =
        (if h : P i then ((Φ (e x)).1) ⟨i, h⟩ else ((Φ (e x)).2) ⟨i, h⟩)
      rw [Function.update_self, dite_eq_left hP]
      change x i + δ x = x i + δ (e.symm (0, (e x).2))
      rw [hδx]
    · have hP : ¬ P i := hi
      change Function.update x i₀ (x i₀ + δ x) i =
        (if h : P i then ((Φ (e x)).1) ⟨i, h⟩ else ((Φ (e x)).2) ⟨i, h⟩)
      rw [Function.update_of_ne hi, dite_eq_right hP]
      rfl
  rw [hcomp]
  exact hmp_e.symm.comp (hΦ_mp.comp hmp_e)

open Classical in
private theorem measurePreserving_triangular_shear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] [NumberField K]
    (weight : ι → ℕ)
    (δ : ι → (ι → Adele K) → Adele K)
    (hδ_meas : ∀ i : ι, Measurable (δ i))
    (hδ_strict : ∀ (i : ι) (x y : ι → Adele K),
      (∀ j : ι, weight i < weight j → x j = y j) → δ i x = δ i y) :
    MeasurePreserving (fun x : ι → Adele K => fun i : ι => x i + δ i x)
      (Measure.pi fun _ : ι => Adele.dx K) (Measure.pi fun _ : ι => Adele.dx K) := by
  let πμ : Measure (ι → Adele K) := Measure.pi fun _ : ι => Adele.dx K
  let partialMap : Finset ι → (ι → Adele K) → (ι → Adele K) :=
    fun S x i => if i ∈ S then x i + δ i x else x i
  let stepSet : ℕ → Finset ι := fun k =>
    Nat.rec ∅ (fun _ S =>
      if h : (Finset.univ \ S).Nonempty then
        insert (Classical.choose (Finset.exists_min_image (Finset.univ \ S) weight h)) S
      else S) k
  have hstep : ∀ k : ℕ,
      (∀ a ∈ stepSet k, ∀ b : ι, b ∉ stepSet k → weight a ≤ weight b) ∧
      MeasurePreserving (partialMap (stepSet k)) πμ πμ ∧
      min k (Fintype.card ι) ≤ (stepSet k).card := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [stepSet], ?_, by simp [stepSet]⟩
      have hid : partialMap (stepSet 0) = id := by
        funext x i
        simp [partialMap, stepSet]
      rw [hid]
      exact MeasurePreserving.id πμ
    | succ k ih =>
      rcases ih with ⟨hord, hmp, hcard⟩
      have hdef : stepSet (k + 1) =
          if h : (Finset.univ \ stepSet k).Nonempty then
            insert (Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight h))
              (stepSet k)
          else stepSet k := rfl
      by_cases hne : (Finset.univ \ stepSet k).Nonempty
      · have hnext : stepSet (k + 1) =
            insert (Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne))
              (stepSet k) := by
          rw [hdef, dite_eq_left_of_eq_true (eq_true hne)]
        rw [hnext]
        let i₀ := Classical.choose (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne)
        have hi₀_spec := Classical.choose_spec
          (Finset.exists_min_image (Finset.univ \ stepSet k) weight hne)
        have hi₀_not : i₀ ∉ stepSet k := (Finset.mem_sdiff.mp hi₀_spec.1).2
        have hi₀_min : ∀ b : ι, b ∉ stepSet k → weight i₀ ≤ weight b :=
          fun b hb => hi₀_spec.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
        refine ⟨?_, ?_, ?_⟩
        · intro a ha b hb
          have hb_not_S : b ∉ stepSet k := fun hbs => hb (Finset.mem_insert_of_mem hbs)
          rcases Finset.mem_insert.mp ha with rfl | haS
          · exact hi₀_min b hb_not_S
          · exact hord a haS b hb_not_S
        · have hδ_indep : ∀ (x : ι → Adele K) (a : Adele K),
              δ i₀ (Function.update x i₀ a) = δ i₀ x := by
            intro x a
            refine hδ_strict i₀ _ _ fun j hj => ?_
            have hne_ji : j ≠ i₀ := fun h => hj.ne (congrArg weight h).symm
            exact Function.update_of_ne hne_ji a x
          have hshear := measurePreserving_coordShear i₀ (δ i₀) (hδ_meas i₀) hδ_indep
          have hcomp : partialMap (insert i₀ (stepSet k)) =
              ((fun y : ι → Adele K => Function.update y i₀ (y i₀ + δ i₀ y)) ∘
                partialMap (stepSet k)) := by
            funext x j
            dsimp only [Function.comp_apply]
            by_cases hji : j = i₀
            · rw [hji, Function.update_self]
              have hδ_eq : δ i₀ (partialMap (stepSet k) x) = δ i₀ x := by
                refine hδ_strict i₀ _ _ fun l hl => ?_
                have hl_not : l ∉ stepSet k := fun hls => hl.not_ge (hord l hls i₀ hi₀_not)
                dsimp only [partialMap]
                simp [hl_not]
              rw [hδ_eq]
              have hmem_ins : i₀ ∈ insert i₀ (stepSet k) := Finset.mem_insert_self i₀ (stepSet k)
              dsimp only [partialMap]
              simp [hmem_ins, hi₀_not]
            · rw [Function.update_of_ne hji]
              dsimp only [partialMap]
              have hmem_iff : (j ∈ insert i₀ (stepSet k)) ↔ (j ∈ stepSet k) := by
                rw [Finset.mem_insert]
                exact or_iff_right hji
              rcases Classical.em (j ∈ stepSet k) with hjS | hjS
              · have h1 : j ∈ insert i₀ (stepSet k) := hmem_iff.mpr hjS
                simp only [h1, hjS, ↓reduceIte]
              · have h1 : j ∉ insert i₀ (stepSet k) := mt hmem_iff.mp hjS
                simp only [h1, hjS, ↓reduceIte]
          rw [hcomp]
          exact hshear.comp hmp
        · rw [Finset.card_insert_of_notMem hi₀_not]
          have hlt : (stepSet k).card < Fintype.card ι := by
            have hsub : stepSet k ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_of_subset (Finset.subset_univ (stepSet k))]
              obtain ⟨w, hw⟩ := hne
              exact ⟨w, Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
            simpa using Finset.card_lt_card hsub
          omega
      · have hnext : stepSet (k + 1) = stepSet k := by
          rw [hdef, dite_eq_right_of_eq_false (eq_false hne)]
        rw [hnext]
        have hS_univ : stepSet k = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _)
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne))
        refine ⟨?_, hmp, ?_⟩
        · intro a _ b hb
          rw [hS_univ] at hb
          exact (hb (Finset.mem_univ b)).elim
        · rw [hS_univ, Finset.card_univ]
          exact min_le_right _ _
  obtain ⟨-, hmp_full, hcard_full⟩ := hstep (Fintype.card ι)
  have hfull_univ : stepSet (Fintype.card ι) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (stepSet (Fintype.card ι)).card ≤ Fintype.card ι := Finset.card_le_univ _
    have hge : Fintype.card ι ≤ (stepSet (Fintype.card ι)).card := by simpa using hcard_full
    omega
  have hmap_eq : partialMap (stepSet (Fintype.card ι)) =
      (fun x : ι → Adele K => fun i : ι => x i + δ i x) := by
    funext x i
    simp [partialMap, hfull_univ]
  rwa [← hmap_eq]

end TriangularShear

namespace PatternUnipotent

open Matrix Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal

section PatternUnipotentHaar

variable {n : ℕ} (r : Pattern n)

/-- Strictly ordered root coordinates `(i, j)` of a unipotent pattern `r`. -/
abbrev Index : Type := {ij : Fin n × Fin n // r.lt ij.1 ij.2}

open Classical in
noncomputable instance : Fintype (Index r) := Subtype.fintype _

open Classical in
/-- Assemble a unitriangular matrix fitting `r` from its root coordinates. -/
def matrixOfCoords {R : Type*} [CommRing R] (x : Index r → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if h : r.lt i j then x ⟨(i, j), h⟩ else (1 : Matrix (Fin n) (Fin n) R) i j

theorem fits_matrixOfCoords {R : Type*} [CommRing R] (x : Index r → R) :
    r.Fits (matrixOfCoords r x) := by
  intro i j hij
  simp [matrixOfCoords, hij]

/-- Assemble an element of `r.grp R` from its root coordinates using `det = 1` and `adjugate`. -/
def grpOfCoords {R : Type*} [CommRing R] (x : Index r → R) : r.grp R :=
  let A := matrixOfCoords r x
  have ha : r.Fits A := fits_matrixOfCoords r x
  ⟨⟨A, A.adjugate,
    by rw [Matrix.mul_adjugate, ha.det, one_smul],
    by rw [Matrix.adjugate_mul, ha.det, one_smul]⟩, ha⟩

@[simp] theorem grpOfCoords_apply_of_lt {R : Type*} [CommRing R]
    (x : Index r → R) {i j : Fin n} (hij : r.lt i j) :
    (grpOfCoords r x).val i j = x ⟨(i, j), hij⟩ := by
  change matrixOfCoords r x i j = _
  simp [matrixOfCoords, hij]

/-- Extract root coordinates from an element of `r.grp R`. -/
def coordsOfGrp {R : Type*} [CommRing R] (u : r.grp R) (ij : Index r) : R :=
  u.val ij.1.1 ij.1.2

/-- Coordinate bijection between `r.grp R` and `Index r → R`. -/
def equivCoords (R : Type*) [CommRing R] : r.grp R ≃ (Index r → R) where
  toFun := coordsOfGrp r
  invFun := grpOfCoords r
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    exact (fits_matrixOfCoords r (coordsOfGrp r u)).ext_mat u.property fun i j hij => by
      simp [matrixOfCoords, hij, coordsOfGrp]
  right_inv x := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [coordsOfGrp, hij]

/-- Homeomorphism between the adelic unipotent group `r.grp (Adele K)` and `Index r → Adele K`. -/
def homeomorphCoords (K : Type*) [Field K] [NumberField K] :
    r.grp (Adele K) ≃ₜ (Index r → Adele K) where
  toEquiv := equivCoords r (Adele K)
  continuous_toFun := by
    refine continuous_pi fun ij => ?_
    have hval : Continuous (fun u : r.grp (Adele K) => (u.val.val : Matrix (Fin n) (Fin n) (Adele K))) :=
      (Units.continuous_val : Continuous fun g : AdelicGL n K => g.val).comp continuous_subtype_val
    exact (continuous_apply ij.1.2).comp ((continuous_apply ij.1.1).comp hval)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    have hmat : Continuous (fun x : Index r → Adele K => matrixOfCoords r x) := by
      refine continuous_matrix fun i j => ?_
      classical
      by_cases hij : r.lt i j
      · have heq : (fun x : Index r → Adele K => matrixOfCoords r x i j) =
            fun x => x (⟨(i, j), hij⟩ : Index r) := by
          funext x
          simp [matrixOfCoords, hij]
        rw [heq]
        exact continuous_apply (⟨(i, j), hij⟩ : Index r)
      · have heq : (fun x : Index r → Adele K => matrixOfCoords r x i j) =
            fun _ => (1 : Matrix (Fin n) (Fin n) (Adele K)) i j := by
          funext x
          simp [matrixOfCoords, hij]
        rw [heq]
        exact continuous_const
    apply Units.continuous_iff.mpr
    constructor
    · exact hmat
    · exact hmat.matrix_adjugate

instance (K : Type*) [Field K] [NumberField K] : MeasurableSpace (r.grp (Adele K)) := borel _
instance (K : Type*) [Field K] [NumberField K] : BorelSpace (r.grp (Adele K)) :=
  { measurable_eq := rfl }

/-- Canonical normalized Haar measure on `r.grp (Adele K)` pushed forward from `(Adele.dx K)^(Index r)`. -/
def adelicHaar (K : Type*) [Field K] [NumberField K] : Measure (r.grp (Adele K)) :=
  Measure.map (homeomorphCoords r K).symm (Measure.pi fun _ : Index r => Adele.dx K)

theorem measurePreserving_homeomorphCoords_symm (K : Type*) [Field K] [NumberField K] :
    MeasurePreserving (homeomorphCoords r K).symm
      (Measure.pi fun _ : Index r => Adele.dx K) (adelicHaar r K) :=
  ⟨(homeomorphCoords r K).symm.continuous.measurable, rfl⟩

instance sigmaFinite_adelicHaar (K : Type*) [Field K] [NumberField K] :
    SigmaFinite (adelicHaar r K) :=
  (homeomorphCoords r K).symm.toMeasurableEquiv.sigmaFinite_map

instance isMulLeftInvariant_adelicHaar (K : Type*) [Field K] [NumberField K] :
    (adelicHaar r K).IsMulLeftInvariant := by
  classical
  refine ⟨fun v => ?_⟩
  let e := homeomorphCoords r K
  let πμ : Measure (Index r → Adele K) := Measure.pi fun _ : Index r => Adele.dx K
  let δ (ij : Index r) (x : Index r → Adele K) : Adele K :=
    v.val ij.1.1 ij.1.2 +
      ∑ k ∈ (r.between ij.1.1 ij.1.2).attach,
        v.val ij.1.1 k.1 * x ⟨(k.1, ij.1.2), ((r.mem_between ij.1.1 ij.1.2 k.1).mp k.2).2⟩
  have hδ_meas : ∀ ij : Index r, Measurable (δ ij) := by
    intro ij
    refine measurable_const.add ?_
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    exact (continuous_apply _).measurable
  have hδ_strict : ∀ (ij : Index r) (x y : Index r → Adele K),
      (∀ kl : Index r, r.rank ij.1.1 < r.rank kl.1.1 → x kl = y kl) → δ ij x = δ ij y := by
    intro ij x y hxy
    dsimp [δ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := (r.mem_between ij.1.1 ij.1.2 k.1).mp k.2
    rw [hxy ⟨(k.1, ij.1.2), hk.2⟩ (r.rank_lt hk.1)]
  have hmp_L := measurePreserving_triangular_shear (fun ij : Index r => r.rank ij.1.1)
    δ hδ_meas hδ_strict
  have hcomp : ((v * ·) ∘ e.symm) = (e.symm ∘ fun x : Index r → Adele K => fun ij => x ij + δ ij x) := by
    funext x
    dsimp only [Function.comp_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    funext ⟨⟨i, j⟩, hij⟩
    change (v.val.val * (e.symm x).val.val) i j = x ⟨(i, j), hij⟩ + δ ⟨(i, j), hij⟩ x
    rw [v.property.mul_apply_of_lt (e.symm x).property hij]
    have hxij : (e.symm x).val i j = x ⟨(i, j), hij⟩ :=
      congrFun (e.apply_symm_apply x) ⟨(i, j), hij⟩
    rw [hxij]
    dsimp [δ]
    rw [← Finset.sum_attach (r.between i j)]
    have hsum : (∑ k ∈ (r.between i j).attach, v.val i k.1 * (e.symm x).val k.1 j) =
        ∑ k ∈ (r.between i j).attach,
          v.val i k.1 * x ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hxk : (e.symm x).val k.1 j = x ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩ :=
        congrFun (e.apply_symm_apply x) ⟨(k.1, j), ((r.mem_between i j k.1).mp k.2).2⟩
      rw [hxk]
    rw [hsum]
    abel
  change Measure.map (v * ·) (Measure.map e.symm πμ) = Measure.map e.symm πμ
  rw [Measure.map_map (measurable_const_mul v) e.symm.continuous.measurable, hcomp,
    ← Measure.map_map e.symm.continuous.measurable hmp_L.measurable, hmp_L.map_eq]

instance isMulRightInvariant_adelicHaar (K : Type*) [Field K] [NumberField K] :
    (adelicHaar r K).IsMulRightInvariant := by
  classical
  refine ⟨fun v => ?_⟩
  let e := homeomorphCoords r K
  let πμ : Measure (Index r → Adele K) := Measure.pi fun _ : Index r => Adele.dx K
  let δ (ij : Index r) (x : Index r → Adele K) : Adele K :=
    v.val ij.1.1 ij.1.2 +
      ∑ k ∈ (r.between ij.1.1 ij.1.2).attach,
        x ⟨(ij.1.1, k.1), ((r.mem_between ij.1.1 ij.1.2 k.1).mp k.2).1⟩ * v.val k.1 ij.1.2
  have hδ_meas : ∀ ij : Index r, Measurable (δ ij) := by
    intro ij
    refine measurable_const.add ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((continuous_apply _).measurable).mul measurable_const
  have hrank_le : ∀ i : Fin n, r.rank i ≤ n := by
    intro i
    dsimp [Pattern.rank]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  have hδ_strict : ∀ (ij : Index r) (x y : Index r → Adele K),
      (∀ kl : Index r, n - r.rank ij.1.2 < n - r.rank kl.1.2 → x kl = y kl) → δ ij x = δ ij y := by
    intro ij x y hxy
    dsimp [δ]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := (r.mem_between ij.1.1 ij.1.2 k.1).mp k.2
    have hlt : r.rank k.1 < r.rank ij.1.2 := r.rank_lt hk.2
    have hle : r.rank ij.1.2 ≤ n := hrank_le ij.1.2
    have hle_k : r.rank k.1 ≤ n := hrank_le k.1
    have hsub_lt : n - r.rank ij.1.2 < n - r.rank k.1 := by omega
    exact congrArg (· * v.val k.1 ij.1.2) (hxy ⟨(ij.1.1, k.1), hk.1⟩ hsub_lt)
  have hmp_R := measurePreserving_triangular_shear (fun ij : Index r => n - r.rank ij.1.2)
    δ hδ_meas hδ_strict
  have hcomp : ((· * v) ∘ e.symm) = (e.symm ∘ fun x : Index r → Adele K => fun ij => x ij + δ ij x) := by
    funext x
    dsimp only [Function.comp_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    funext ⟨⟨i, j⟩, hij⟩
    change ((e.symm x).val.val * v.val.val) i j = x ⟨(i, j), hij⟩ + δ ⟨(i, j), hij⟩ x
    rw [(e.symm x).property.mul_apply_of_lt v.property hij]
    have hxij : (e.symm x).val i j = x ⟨(i, j), hij⟩ :=
      congrFun (e.apply_symm_apply x) ⟨(i, j), hij⟩
    rw [hxij]
    dsimp [δ]
    rw [← Finset.sum_attach (r.between i j)]
    have hsum : (∑ k ∈ (r.between i j).attach, (e.symm x).val i k.1 * v.val k.1 j) =
        ∑ k ∈ (r.between i j).attach,
          x ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩ * v.val k.1 j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hxk : (e.symm x).val i k.1 = x ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩ :=
        congrFun (e.apply_symm_apply x) ⟨(i, k.1), ((r.mem_between i j k.1).mp k.2).1⟩
      rw [hxk]
    rw [hsum]
    abel
  change Measure.map (· * v) (Measure.map e.symm πμ) = Measure.map e.symm πμ
  rw [Measure.map_map (measurable_mul_const v) e.symm.continuous.measurable, hcomp,
    ← Measure.map_map e.symm.continuous.measurable hmp_R.measurable, hmp_R.map_eq]

instance isHaarMeasure_adelicHaar (K : Type*) [Field K] [NumberField K] :
    (adelicHaar r K).IsHaarMeasure := by
  classical
  let e := homeomorphCoords r K
  let πμ : Measure (Index r → Adele K) := Measure.pi fun _ : Index r => Adele.dx K
  have hfin : IsFiniteMeasureOnCompacts (adelicHaar r K) :=
    ⟨fun C hC => by
      dsimp [adelicHaar]
      rw [Measure.map_apply e.symm.continuous.measurable hC.isClosed.measurableSet]
      exact (e.symm.isCompact_preimage.mpr hC).measure_lt_top⟩
  have hopen : (adelicHaar r K).IsOpenPosMeasure :=
    ⟨fun U hU hn => by
      dsimp [adelicHaar]
      rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet]
      exact (hU.preimage e.symm.continuous).measure_ne_zero πμ (hn.preimage e.symm.surjective)⟩
  exact { toIsFiniteMeasureOnCompacts := hfin,
          toIsOpenPosMeasure := hopen,
          toIsMulLeftInvariant := inferInstance }

/-- Diagonal embedding of `r.grp K` into `r.grp (Adele K)`. -/
def embedRational (K : Type*) [Field K] [NumberField K] :
    r.grp K →* r.grp (Adele K) where
  toFun γ := ⟨rationalGL n K γ.val, by
    intro i j hij
    change algebraMap K (Adele K) (γ.val i j) = (1 : Matrix (Fin n) (Fin n) (Adele K)) i j
    rw [γ.property hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (rationalGL n K)
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    exact map_mul (rationalGL n K) γ₁.val γ₂.val

/-- The `K`-rational lattice subgroup `(embedRational r K).range ≤ r.grp (Adele K)`. -/
def rationalSubgroup (K : Type*) [Field K] [NumberField K] :
    Subgroup (r.grp (Adele K)) :=
  (embedRational r K).range

instance discreteTopology_rationalSubgroup (K : Type*) [Field K] [NumberField K] :
    DiscreteTopology (rationalSubgroup r K) := by
  let ι : rationalSubgroup r K → (rationalGL n K).range :=
    fun g => ⟨g.val.val, by
      obtain ⟨γ, hγ⟩ := g.property
      exact ⟨γ.val, by rw [← hγ]; rfl⟩⟩
  have hcont : Continuous ι :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective ι := by
    intro g₁ g₂ h
    have hval : (ι g₁).val = (ι g₂).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval)
  apply discreteTopology_of_isOpen_singleton_one
  have he : ι ⁻¹' {ι 1} = ({1} : Set (rationalSubgroup r K)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hg => hinj hg, fun hg => hg ▸ rfl⟩
  rw [← he]
  exact (isOpen_discrete {ι 1}).preimage hcont

instance countable_rationalSubgroup (K : Type*) [Field K] [NumberField K] :
    Countable (rationalSubgroup r K) := by
  let φ : rationalSubgroup r K → (Fin n → Fin n → Adele.principal K) :=
    fun g i j => ⟨g.val.val i j, by
      obtain ⟨γ, hγ⟩ := g.property
      exact ⟨γ.val i j, by rw [← hγ]; rfl⟩⟩
  have hinj : Function.Injective φ := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j)
  exact hinj.countable

/-- Product coordinate domain in `r.grp (Adele K)` built from a subset `s ⊆ Adele K`. -/
def domainOfSet {K : Type*} [Field K] [NumberField K] (s : Set (Adele K)) :
    Set (r.grp (Adele K)) :=
  (homeomorphCoords r K) ⁻¹' (Set.pi Set.univ fun _ : Index r => s)

theorem measurableSet_domainOfSet {K : Type*} [Field K] [NumberField K]
    {s : Set (Adele K)} (hs : MeasurableSet s) :
    MeasurableSet (domainOfSet r s) := by
  classical
  exact (MeasurableSet.univ_pi fun _ => hs).preimage (homeomorphCoords r K).continuous.measurable

/-- Exact rational representatives for the adopted root-coordinate domain.
This is the pointwise triangular construction underlying the Haar
fundamental-domain theorem. -/
theorem existsUnique_rationalTranslate_domainOfSet {K : Type*} [Field K] [NumberField K]
    {s : Set (Adele K)}
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s)
    (u : r.grp (Adele K)) :
    ∃! h : rationalSubgroup r K, h • u ∈ domainOfSet r s := by
  classical
  let stepFn (i j : Fin n) (rec : ∀ k, r.lt k j → r.lt i k → K) (hij : r.lt i j) : K :=
    let target : Adele K :=
      u.val i j +
        ∑ k ∈ (r.between i j).attach,
          algebraMap K (Adele K)
            (rec k.1 ((r.mem_between i j k.1).mp k.2).2 ((r.mem_between i j k.1).mp k.2).1) *
            u.val k.1 j
    (Adele.principalEquiv K).symm (Classical.choose (hu target))
  let chooseCoeff (i : Fin n) : ∀ j : Fin n, r.lt i j → K :=
    r.wellFounded.fix (stepFn i)
  have hchoose_mem : ∀ (i j : Fin n) (hij : r.lt i j),
      algebraMap K (Adele K) (chooseCoeff i j hij) +
        (u.val i j +
          ∑ k ∈ (r.between i j).attach,
            algebraMap K (Adele K)
              (chooseCoeff i k.1 ((r.mem_between i j k.1).mp k.2).1) * u.val k.1 j) ∈ s := by
    intro i j hij
    have hfix : chooseCoeff i j hij =
        stepFn i j (fun k _ => chooseCoeff i k) hij :=
      congrFun (r.wellFounded.fix_eq (stepFn i) j) hij
    rw [hfix]
    dsimp only [stepFn]
    let target : Adele K :=
      u.val i j +
        ∑ k ∈ (r.between i j).attach,
          algebraMap K (Adele K)
            (chooseCoeff i k.1 ((r.mem_between i j k.1).mp k.2).1) * u.val k.1 j
    have hspec : (Classical.choose (hu target)).val + target ∈ s :=
      (Classical.choose_spec (hu target)).1
    have hval : (Classical.choose (hu target)).val =
        algebraMap K (Adele K) ((Adele.principalEquiv K).symm (Classical.choose (hu target))) := by
      have heq := (Adele.principalEquiv K).apply_symm_apply (Classical.choose (hu target))
      exact (congrArg Subtype.val heq).symm
    rwa [hval] at hspec
  let γ₀ : r.grp K := grpOfCoords r fun ij => chooseCoeff ij.1.1 ij.1.2 ij.2
  have hγ₀_in : (embedRational r K γ₀) * u ∈ domainOfSet r s := by
    intro ⟨⟨i, j⟩, hij⟩ _
    change ((embedRational r K γ₀).val.val * u.val.val) i j ∈ s
    rw [(embedRational r K γ₀).property.mul_apply_of_lt u.property hij]
    have hγij : (embedRational r K γ₀).val i j = algebraMap K (Adele K) (chooseCoeff i j hij) := by
      change algebraMap K (Adele K) (γ₀.val i j) = _
      simp [γ₀, hij]
    rw [hγij, ← Finset.sum_attach (r.between i j)]
    have hsum : (∑ k ∈ (r.between i j).attach, (embedRational r K γ₀).val i k.1 * u.val k.1 j) =
        ∑ k ∈ (r.between i j).attach,
          algebraMap K (Adele K)
            (chooseCoeff i k.1 ((r.mem_between i j k.1).mp k.2).1) * u.val k.1 j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := (r.mem_between i j k.1).mp k.2
      have hγik : (embedRational r K γ₀).val i k.1 =
          algebraMap K (Adele K) (chooseCoeff i k.1 hk.1) := by
        change algebraMap K (Adele K) (γ₀.val i k.1) = _
        simp [γ₀, hk.1]
      rw [hγik]
    rw [hsum, add_assoc]
    exact hchoose_mem i j hij
  refine ⟨⟨embedRational r K γ₀, ⟨γ₀, rfl⟩⟩, hγ₀_in, ?_⟩
  rintro ⟨_, ⟨γ₁, rfl⟩⟩ hγ₁_in
  apply Subtype.ext
  dsimp only
  congr 1
  have hγ₁_eq : ∀ (j i : Fin n) (hij : r.lt i j), γ₁.val i j = chooseCoeff i j hij := by
    intro j
    induction j using r.wellFounded.induction with
    | h j ih =>
      intro i hij
      have hmem1 : ((embedRational r K γ₁).val.val * u.val.val) i j ∈ s :=
        hγ₁_in ⟨(i, j), hij⟩ (Set.mem_univ _)
      rw [(embedRational r K γ₁).property.mul_apply_of_lt u.property hij,
        ← Finset.sum_attach (r.between i j)] at hmem1
      have hsum_eq : (∑ k ∈ (r.between i j).attach, (embedRational r K γ₁).val i k.1 * u.val k.1 j) =
          ∑ k ∈ (r.between i j).attach,
            algebraMap K (Adele K)
              (chooseCoeff i k.1 ((r.mem_between i j k.1).mp k.2).1) * u.val k.1 j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := (r.mem_between i j k.1).mp k.2
        change algebraMap K (Adele K) (γ₁.val i k.1) * u.val k.1 j = _
        rw [ih k.1 hk.2 i hk.1]
      rw [hsum_eq, add_assoc] at hmem1
      let target : Adele K :=
        u.val i j +
          ∑ k ∈ (r.between i j).attach,
            algebraMap K (Adele K)
              (chooseCoeff i k.1 ((r.mem_between i j k.1).mp k.2).1) * u.val k.1 j
      have hmem0 : Adele.principalEquiv K (chooseCoeff i j hij) +ᵥ target ∈ s :=
        hchoose_mem i j hij
      have hmem1' : Adele.principalEquiv K (γ₁.val i j) +ᵥ target ∈ s := hmem1
      have hun := (Classical.choose_spec (hu target)).2
      have heq_prin : Adele.principalEquiv K (γ₁.val i j) =
          Adele.principalEquiv K (chooseCoeff i j hij) :=
        (hun _ hmem1').trans (hun _ hmem0).symm
      exact (Adele.principalEquiv K).injective heq_prin
  apply Subtype.ext
  apply Units.ext
  exact γ₁.property.ext_mat γ₀.property fun i j hij => by
    rw [hγ₁_eq j i hij]
    simp [γ₀, hij]

theorem isFundamentalDomain_domainOfSet {K : Type*} [Field K] [NumberField K]
    {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s) :
    IsFundamentalDomain (rationalSubgroup r K) (domainOfSet r s) (adelicHaar r K) :=
  .mk' (measurableSet_domainOfSet r hs).nullMeasurableSet
    (existsUnique_rationalTranslate_domainOfSet r hu)

/-- Every fundamental domain of `rationalSubgroup r K` in `r.grp (Adele K)` has Haar volume `1`. -/
theorem adelicHaar_fundamentalDomain_eq_one {K : Type*} [Field K] [NumberField K]
    {D : Set (r.grp (Adele K))}
    (hD : IsFundamentalDomain (rationalSubgroup r K) D (adelicHaar r K)) :
    adelicHaar r K D = 1 := by
  classical
  obtain ⟨s, hs_meas, -, hu⟩ := exists_compact_exact_adele_domain K
  have hs_dom : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K) :=
    .mk' hs_meas.nullMeasurableSet hu
  have hD₀ : IsFundamentalDomain (rationalSubgroup r K) (domainOfSet r s) (adelicHaar r K) :=
    isFundamentalDomain_domainOfSet r hs_meas hu
  rw [hD.measure_eq hD₀]
  let e := homeomorphCoords r K
  let he_symm_meas : Measurable (e.symm : (Index r → Adele K) → r.grp (Adele K)) :=
    e.symm.continuous.measurable
  change Measure.map (e.symm : (Index r → Adele K) → r.grp (Adele K))
    (Measure.pi fun _ : Index r => Adele.dx K) (domainOfSet r s) = 1
  rw [Measure.map_apply he_symm_meas (measurableSet_domainOfSet r hs_meas)]
  have hpre : (e.symm : (Index r → Adele K) → r.grp (Adele K)) ⁻¹' (domainOfSet r s) =
      (Set.pi Set.univ fun _ : Index r => s) := by
    ext x
    change e (e.symm x) ∈ Set.pi Set.univ (fun _ : Index r => s) ↔ _
    rw [e.apply_symm_apply]
  rw [hpre, Measure.pi_pi]
  simp [adele_dx_domain_eq_one hs_dom]

/-- Chosen compact-bounded exact measurable fundamental domain for `rationalSubgroup r K \ r.grp (Adele K)`. -/
def fundamentalDomain (K : Type*) [Field K] [NumberField K] : Set (r.grp (Adele K)) :=
  domainOfSet r (exists_compact_exact_adele_domain K).choose

theorem measurableSet_fundamentalDomain (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (fundamentalDomain r K) :=
  measurableSet_domainOfSet r (exists_compact_exact_adele_domain K).choose_spec.1

theorem isFundamentalDomain_fundamentalDomain (K : Type*) [Field K] [NumberField K] :
    IsFundamentalDomain (rationalSubgroup r K) (fundamentalDomain r K) (adelicHaar r K) :=
  isFundamentalDomain_domainOfSet r (exists_compact_exact_adele_domain K).choose_spec.1
    (exists_compact_exact_adele_domain K).choose_spec.2.2

/-- Right translation of an exact fundamental domain on `r.grp (Adele K)` preserves
the integral of any left-`rationalSubgroup r K`-invariant function (using unimodularity
`IsMulRightInvariant` of `adelicHaar r K`, valid even when `r.grp` is non-abelian). -/
theorem setIntegral_mul_right_fundamentalDomain {K : Type*} [Field K] [NumberField K]
    (F : r.grp (Adele K) → ℂ)
    (hF_inv : ∀ (γ : rationalSubgroup r K) (u : r.grp (Adele K)), F (γ • u) = F u)
    (u₀ : r.grp (Adele K)) :
    (∫ u in fundamentalDomain r K, F (u * u₀) ∂(adelicHaar r K)) =
      ∫ u in fundamentalDomain r K, F u ∂(adelicHaar r K) := by
  let D := fundamentalDomain r K
  have hD := isFundamentalDomain_fundamentalDomain r K
  have emb : MeasurableEmbedding (· * u₀) := (MeasurableEquiv.mulRight u₀).measurableEmbedding
  have mp := (measurePreserving_mul_right (adelicHaar r K) u₀).restrict_image_emb emb D
  have hD' : IsFundamentalDomain (rationalSubgroup r K) ((· * u₀) '' D) (adelicHaar r K) :=
    hD.image_of_equiv (Equiv.mulRight u₀)
      (measurePreserving_mul_right (adelicHaar r K) u₀⁻¹).quasiMeasurePreserving (Equiv.refl _)
      fun γ u => mul_assoc γ.val u u₀
  exact (mp.integral_comp emb F).trans (hD'.setIntegral_eq hD hF_inv)

end PatternUnipotentHaar

section PatternConstantTerm

variable {n : ℕ} (r : Pattern n) {K : Type*} [Field K] [NumberField K]

/-- Normalized constant term of a function `φ : AdelicGL n K → ℂ` along the
unipotent pattern subgroup `r.grp (Adele K)` modulo `rationalSubgroup r K`. -/
def constantTerm (φ : AdelicGL n K → ℂ) (g : AdelicGL n K) : ℂ :=
  ∫ u in fundamentalDomain r K, φ (u.val * g) ∂(adelicHaar r K)

/-- For any left-`r.grp K`-invariant function `φ`, `constantTerm r φ g` equals the
integral over any fundamental domain `D` of `rationalSubgroup r K` in `r.grp (Adele K)`. -/
theorem constantTerm_eq_setIntegral
    {D : Set (r.grp (Adele K))}
    (hD : IsFundamentalDomain (rationalSubgroup r K) D (adelicHaar r K))
    {φ : AdelicGL n K → ℂ}
    (hφ : ∀ (γ : r.grp K) (h : AdelicGL n K), φ (rationalGL n K γ.val * h) = φ h)
    (g : AdelicGL n K) :
    constantTerm r φ g = ∫ u in D, φ (u.val * g) ∂(adelicHaar r K) := by
  refine (isFundamentalDomain_fundamentalDomain r K).setIntegral_eq hD ?_
  rintro ⟨_, ⟨γ, rfl⟩⟩ u
  change φ ((rationalGL n K γ.val * u.val) * g) = φ (u.val * g)
  rw [mul_assoc, hφ γ (u.val * g)]

/-- Coordinate-space formula for `constantTerm r φ g` over any exact measurable
fundamental domain `s` of `K` in `𝔸_K`. -/
theorem constantTerm_eq_coordIntegral
    {s : Set (Adele K)} (hs : MeasurableSet s)
    (hu : ∀ a : Adele K, ∃! h : Adele.principal K, h +ᵥ a ∈ s)
    {φ : AdelicGL n K → ℂ}
    (hφ : ∀ (γ : r.grp K) (h : AdelicGL n K), φ (rationalGL n K γ.val * h) = φ h)
    (g : AdelicGL n K) :
    constantTerm r φ g =
      ∫ x in Set.pi Set.univ (fun _ : Index r => s),
        φ ((grpOfCoords r x).val * g) ∂(Measure.pi fun _ : Index r => Adele.dx K) := by
  classical
  have hD : IsFundamentalDomain (rationalSubgroup r K) (domainOfSet r s) (adelicHaar r K) :=
    isFundamentalDomain_domainOfSet r hs hu
  rw [constantTerm_eq_setIntegral r hD hφ g]
  let e := (homeomorphCoords r K).symm.toMeasurableEquiv
  let S₀ : Set (Index r → Adele K) := Set.pi Set.univ fun _ : Index r => s
  have himg : e '' S₀ = domainOfSet r s := by
    ext u
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (homeomorphCoords r K) ((homeomorphCoords r K).symm x) ∈ S₀
      rwa [(homeomorphCoords r K).apply_symm_apply]
    · intro hu_mem
      exact ⟨homeomorphCoords r K u, hu_mem, (homeomorphCoords r K).symm_apply_apply u⟩
  have mp := (measurePreserving_homeomorphCoords_symm r K).restrict_image_emb
    e.measurableEmbedding S₀
  rw [← himg]
  exact (mp.integral_comp e.measurableEmbedding fun u : r.grp (Adele K) => φ (u.val * g)).symm

end PatternConstantTerm

end PatternUnipotent

open Matrix Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

section ParabolicCuspidality

variable {K : Type*} [Field K] [NumberField K]

/-- A function `f : Fin n → ℕ` defines the unipotent radical of a proper standard
parabolic subgroup of `GL_n` when it is monotone and non-constant (`∃ i j, f i < f j`). -/
def IsProperParabolicBlockFn {n : ℕ} (f : Fin n → ℕ) : Prop :=
  Monotone f ∧ ∃ i j : Fin n, f i < f j

/-- Block step function of the `(p, n - p)` standard maximal parabolic subgroup. -/
def maximalParabolicBlockFn (n p : ℕ) (i : Fin n) : ℕ :=
  if i.val < p then 0 else 1

/-- Unipotent radical pattern of the `(p, n - p)` standard maximal parabolic subgroup. -/
def maximalParabolicPattern (n p : ℕ) : Pattern n :=
  Pattern.ofLT (maximalParabolicBlockFn n p)

@[simp] theorem maximalParabolicPattern_lt {n p : ℕ} (i j : Fin n) :
    (maximalParabolicPattern n p).lt i j ↔ i.val < p ∧ p ≤ j.val := by
  simp only [maximalParabolicPattern, Pattern.ofLT_lt, maximalParabolicBlockFn]
  by_cases hi : i.val < p
  · by_cases hj : j.val < p
    · simp [hi, hj]
    · simp [hi, hj]
      omega
  · by_cases hj : j.val < p
    · simp [hi, hj]
    · simp [hi, hj]

theorem isProperParabolicBlockFn_maximal {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) :
    IsProperParabolicBlockFn (maximalParabolicBlockFn n p) := by
  refine ⟨?_, ⟨⟨0, by omega⟩, ⟨p, hpn⟩, ?_⟩⟩
  · intro i j hij
    dsimp [maximalParabolicBlockFn]
    have hij_val : i.val ≤ j.val := hij
    by_cases hi : i.val < p
    · by_cases hj : j.val < p <;> simp [hi, hj]
    · have hj : ¬ j.val < p := by omega
      simp [hi, hj]
  · dsimp [maximalParabolicBlockFn]
    have h0 : (0 : ℕ) < p := by omega
    simp [h0]

/-- Left invariance under the closed discrete rational subgroup `GL_n(K) ≤ AdelicGL n K`. -/
def IsLeftRationalGLInvariant {n : ℕ} (φ : AdelicGL n K → ℂ) : Prop :=
  ∀ (γ : GeneralLinearGroup (Fin n) K) (g : AdelicGL n K),
    φ (rationalGL n K γ * g) = φ g

/-- Continuous function-level cuspidality predicate on `AdelicGL n K`:
a continuous left-`GL_n(K)`-invariant function `φ : AdelicGL n K → ℂ` satisfies
`IsCuspidalAutomorphicFunction φ` when its constant term vanishes along every
`GL_n(K)`-conjugate of every proper standard parabolic unipotent radical
`(Pattern.ofLT f).grp (Adele K)` (i.e. along the unipotent radical of every proper
`K`-rational parabolic subgroup of `GL_n`).

This is the topological and parabolic-vanishing layer used for constant-term
reduction, Fourier–Whittaker expansion, and right-translation module structure;
archimedean `K_∞`- and `𝔷`-finiteness and moderate growth are not bundled here. -/
structure IsCuspidalAutomorphicFunction {n : ℕ} (φ : AdelicGL n K → ℂ) : Prop where
  continuous : Continuous φ
  left_invariant : IsLeftRationalGLInvariant φ
  parabolic_constantTerm_zero :
    ∀ (f : Fin n → ℕ), IsProperParabolicBlockFn f →
      ∀ (γ : GeneralLinearGroup (Fin n) K) (g : AdelicGL n K),
        (∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT f) K,
          φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g)
            ∂(PatternUnipotent.adelicHaar (Pattern.ofLT f) K)) = 0

theorem IsCuspidalAutomorphicFunction.constantTerm_ofLT_eq_zero {n : ℕ}
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {f : Fin n → ℕ} (hf : IsProperParabolicBlockFn f) (g : AdelicGL n K) :
    PatternUnipotent.constantTerm (Pattern.ofLT f) φ g = 0 := by
  have h1 := hφ.parabolic_constantTerm_zero f hf 1 g
  simpa [PatternUnipotent.constantTerm] using h1

theorem IsCuspidalAutomorphicFunction.maximalConstantTerm_eq_zero {n : ℕ}
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) (g : AdelicGL n K) :
    PatternUnipotent.constantTerm (maximalParabolicPattern n p) φ g = 0 :=
  hφ.constantTerm_ofLT_eq_zero (isProperParabolicBlockFn_maximal hp1 hpn) g

/-- **All-rank maximal-parabolic cuspidality reduction theorem**
(`[Gelfand–Graev–PS]`, `[CPS94, §6, p. 189]`):
a continuous left-`GL_n(K)`-invariant function `φ : AdelicGL n K → ℂ` is cuspidal
along *every* proper `K`-rational parabolic subgroup of `GL_n` if and only if
its `n - 1` standard maximal parabolic constant terms vanish identically. -/
theorem isCuspidalAutomorphicFunction_iff_maximalConstantTerms_eq_zero
    {n : ℕ} {φ : AdelicGL n K → ℂ}
    (hcont : Continuous φ) (hinv : IsLeftRationalGLInvariant φ) :
    IsCuspidalAutomorphicFunction φ ↔
      ∀ (p : ℕ), 1 ≤ p → p < n → ∀ g : AdelicGL n K,
        PatternUnipotent.constantTerm (maximalParabolicPattern n p) φ g = 0 := by
  constructor
  · intro hφ p hp1 hpn g
    exact hφ.maximalConstantTerm_eq_zero hp1 hpn g
  · intro hmax
    refine ⟨hcont, hinv, ?_⟩
    intro f hf γ g
    rcases hf with ⟨hf_mono, i₀, j₀, hij₀⟩
    let g' : AdelicGL n K := (rationalGL n K γ)⁻¹ * g
    have hconj_eq :
        (∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT f) K,
          φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g)
            ∂(PatternUnipotent.adelicHaar (Pattern.ofLT f) K)) =
        PatternUnipotent.constantTerm (Pattern.ofLT f) φ g' := by
      dsimp [PatternUnipotent.constantTerm]
      refine setIntegral_congr_fun (PatternUnipotent.measurableSet_fundamentalDomain (Pattern.ofLT f) K) fun u _ => ?_
      have hassoc : rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g =
          rationalGL n K γ * (u.val * g') := by
        simp [g', mul_assoc]
      rw [hassoc, hinv γ (u.val * g')]
    rw [hconj_eq]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i₀
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    let cmax : ℕ := f lastIdx
    have hle_cmax : ∀ i : Fin n, f i ≤ cmax :=
      fun i => hf_mono (Fin.le_iff_val_le_val.mpr (by dsimp [lastIdx]; omega))
    let lowSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => f i < cmax
    let p : ℕ := lowSet.card
    have hi₀_low : i₀ ∈ lowSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, lt_of_lt_of_le hij₀ (hle_cmax j₀)⟩
    have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨i₀, hi₀_low⟩
    have hlast_not : lastIdx ∉ lowSet := by
      simp [lowSet, cmax]
    have hpn : p < n := by
      have hsub : lowSet ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ lowSet)]
        exact ⟨lastIdx, Finset.mem_univ lastIdx, hlast_not⟩
      simpa using Finset.card_lt_card hsub
    have hlow_iff : ∀ i : Fin n, f i < cmax ↔ i.val < p := by
      intro i
      constructor
      · intro hi
        let ι₁ : Fin (i.val + 1) → {k : Fin n // k ∈ lowSet} := fun m =>
          ⟨⟨m.val, lt_of_le_of_lt (Nat.lt_succ_iff.mp m.isLt) i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_lt (hf_mono (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp m.isLt))) hi⟩⟩
        have hι₁_inj : Function.Injective ι₁ := by
          intro m₁ m₂ h
          exact Fin.ext (congrArg (fun x : {k : Fin n // k ∈ lowSet} => x.1.val) h)
        have hcard1 := Fintype.card_le_of_injective ι₁ hι₁_inj
        simp only [Fintype.card_fin, Fintype.card_coe] at hcard1
        change i.val + 1 ≤ p at hcard1
        omega
      · intro hip
        by_contra hnot
        have hge : cmax ≤ f i := Nat.le_of_not_lt hnot
        let ι₂ : {k : Fin n // k ∈ lowSet} → Fin i.val := fun k =>
          ⟨k.1.val, by
            have hk_lt : f k.1 < cmax := (Finset.mem_filter.mp k.2).2
            by_contra hge_k
            have hik : i ≤ k.1 := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt hge_k)
            exact (lt_of_lt_of_le hk_lt (hge.trans (hf_mono hik))).false⟩
        have hι₂_inj : Function.Injective ι₂ := by
          intro k₁ k₂ h
          exact Subtype.ext (Fin.ext (congrArg (fun z : Fin i.val => z.val) h))
        have hcard2 := Fintype.card_le_of_injective ι₂ hι₂_inj
        simp only [Fintype.card_coe, Fintype.card_fin] at hcard2
        change p ≤ i.val at hcard2
        omega
    let r : Pattern n := Pattern.ofLT f
    let rp : Pattern n := maximalParabolicPattern n p
    let rbot : Pattern n :=
      { lt := fun i j => f i < f j ∧ j.val < p
        irrefl := fun i h => lt_irrefl _ h.1
        trans := fun h1 h2 => ⟨lt_trans h1.1 h2.1, h2.2⟩ }
    classical
    obtain ⟨s, hs_meas, ⟨S_comp, hS_comp, hsS⟩, hu⟩ := exists_compact_exact_adele_domain K
    have hr_inv : ∀ (γ₀ : r.grp K) (h : AdelicGL n K), φ (rationalGL n K γ₀.val * h) = φ h :=
      fun γ₀ h => hinv γ₀.val h
    have hrp_inv : ∀ (γ₀ : rp.grp K) (h : AdelicGL n K), φ (rationalGL n K γ₀.val * h) = φ h :=
      fun γ₀ h => hinv γ₀.val h
    change PatternUnipotent.constantTerm r φ g' = 0
    rw [PatternUnipotent.constantTerm_eq_coordIntegral r hs_meas hu hr_inv g']
    let P_top : (PatternUnipotent.Index r) → Prop := fun ij => p ≤ ij.1.2.val
    let _ : Fintype (Subtype P_top) := Subtype.fintype P_top
    let _ : Fintype {ij : (PatternUnipotent.Index r) // ¬ P_top ij} := Subtype.fintype fun ij => ¬ P_top ij
    have htop_iff : ∀ i j : Fin n, (r.lt i j ∧ p ≤ j.val) ↔ rp.lt i j := by
      intro i j
      rw [maximalParabolicPattern_lt]
      simp only [r, Pattern.ofLT_lt]
      constructor
      · rintro ⟨hij, hjp⟩
        have hfj : f j = cmax := by
          have hnot_lt : ¬ f j < cmax := fun h => (hlow_iff j).mp h |>.not_ge hjp
          exact le_antisymm (hle_cmax j) (Nat.le_of_not_lt hnot_lt)
        rw [hfj] at hij
        exact ⟨(hlow_iff i).mp hij, hjp⟩
      · rintro ⟨hip, hjp⟩
        have hfj : f j = cmax := by
          have hnot_lt : ¬ f j < cmax := fun h => (hlow_iff j).mp h |>.not_ge hjp
          exact le_antisymm (hle_cmax j) (Nat.le_of_not_lt hnot_lt)
        rw [hfj]
        exact ⟨(hlow_iff i).mpr hip, hjp⟩
    let equivTop : Subtype P_top ≃ (PatternUnipotent.Index rp) :=
      { toFun := fun x => ⟨x.1.1, (htop_iff x.1.1.1 x.1.1.2).mp ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, ((htop_iff y.1.1 y.1.2).mpr y.2).1⟩,
          ((htop_iff y.1.1 y.1.2).mpr y.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let equivBot : {ij : (PatternUnipotent.Index r) // ¬ P_top ij} ≃ (PatternUnipotent.Index rbot) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, Nat.lt_of_not_le x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, Nat.not_le_of_lt y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let splitEquiv : ((PatternUnipotent.Index r) → Adele K) ≃ᵐ (((PatternUnipotent.Index rp) → Adele K) × ((PatternUnipotent.Index rbot) → Adele K)) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : (PatternUnipotent.Index r) => Adele K) P_top).trans
        ((MeasurableEquiv.piCongrLeft (fun _ : (PatternUnipotent.Index rp) => Adele K) equivTop).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ : (PatternUnipotent.Index rbot) => Adele K) equivBot))
    have hsplit_symm_apply :
        ∀ (xp : (PatternUnipotent.Index rp) → Adele K) (xbot : (PatternUnipotent.Index rbot) → Adele K) (ij : (PatternUnipotent.Index r)),
          splitEquiv.symm (xp, xbot) ij =
            if h : P_top ij then xp (equivTop ⟨ij, h⟩) else xbot (equivBot ⟨ij, h⟩) := by
      intro xp xbot ij
      change (if h : P_top ij then
        ((Equiv.piCongrLeft (fun _ : (PatternUnipotent.Index rp) => Adele K) equivTop).symm xp) ⟨ij, h⟩
      else
        ((Equiv.piCongrLeft (fun _ : (PatternUnipotent.Index rbot) => Adele K) equivBot).symm xbot) ⟨ij, h⟩) = _
      by_cases h : P_top ij
      · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
          Equiv.piCongrLeft_symm_apply]
      · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
          Equiv.piCongrLeft_symm_apply]
    have hmp_split : MeasurePreserving splitEquiv
        (Measure.pi fun _ : (PatternUnipotent.Index r) => Adele.dx K)
        ((Measure.pi fun _ : (PatternUnipotent.Index rp) => Adele.dx K).prod
          (Measure.pi fun _ : (PatternUnipotent.Index rbot) => Adele.dx K)) := by
      refine ((measurePreserving_piCongrLeft (fun _ : (PatternUnipotent.Index rp) => Adele.dx K) equivTop).prod
        (measurePreserving_piCongrLeft (fun _ : (PatternUnipotent.Index rbot) => Adele.dx K) equivBot)).comp ?_
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : (PatternUnipotent.Index r) => Adele.dx K) P_top
    let Sp : Set ((PatternUnipotent.Index rp) → Adele K) := Set.pi Set.univ fun _ : (PatternUnipotent.Index rp) => s
    let Sbot : Set ((PatternUnipotent.Index rbot) → Adele K) := Set.pi Set.univ fun _ : (PatternUnipotent.Index rbot) => s
    let Sr : Set ((PatternUnipotent.Index r) → Adele K) := Set.pi Set.univ fun _ : (PatternUnipotent.Index r) => s
    have himg_split : splitEquiv.symm '' (Sp ×ˢ Sbot) = Sr := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨⟨xp, xbot⟩, ⟨hxp, hxbot⟩, rfl⟩
        intro ij _
        rw [hsplit_symm_apply]
        by_cases hP : P_top ij
        · rw [dite_eq_left_of_eq_true (eq_true hP)]
          exact hxp _ (Set.mem_univ _)
        · rw [dite_eq_right_of_eq_false (eq_false hP)]
          exact hxbot _ (Set.mem_univ _)
      · intro hx
        refine ⟨splitEquiv x, ⟨?_, ?_⟩, splitEquiv.symm_apply_apply x⟩
        · intro y _
          have heval : (splitEquiv x).1 y = x (equivTop.symm y).1 := by
            change (Equiv.piCongrLeft (fun _ : (PatternUnipotent.Index rp) => Adele K) equivTop)
              (fun z : Subtype P_top => x z.1) y = _
            rw [Equiv.piCongrLeft_apply]
          rw [heval]
          exact hx _ (Set.mem_univ _)
        · intro y _
          have heval : (splitEquiv x).2 y = x (equivBot.symm y).1 := by
            change (Equiv.piCongrLeft (fun _ : (PatternUnipotent.Index rbot) => Adele K) equivBot)
              (fun z : {ij : (PatternUnipotent.Index r) // ¬ P_top ij} => x z.1) y = _
            rw [Equiv.piCongrLeft_apply]
          rw [heval]
          exact hx _ (Set.mem_univ _)
    have hmat_mul : ∀ (xp : (PatternUnipotent.Index rp) → Adele K) (xbot : (PatternUnipotent.Index rbot) → Adele K),
        (PatternUnipotent.grpOfCoords r (splitEquiv.symm (xp, xbot))).val =
          (PatternUnipotent.grpOfCoords rp xp).val * (PatternUnipotent.grpOfCoords rbot xbot).val := by
      intro xp xbot
      apply Units.ext
      refine Matrix.ext fun i j => ?_
      rw [Units.val_mul, Matrix.mul_apply]
      by_cases hjp : p ≤ j.val
      · have hcol_bot : ∀ k : Fin n,
            (PatternUnipotent.grpOfCoords rbot xbot).val k j = (1 : Matrix (Fin n) (Fin n) (Adele K)) k j := by
          intro k
          have hnot : ¬ rbot.lt k j := fun h => (Nat.not_le_of_lt h.2) hjp
          exact (PatternUnipotent.grpOfCoords rbot xbot).property hnot
        simp_rw [hcol_bot, ← Matrix.mul_apply, Matrix.mul_one]
        by_cases hrp_ij : rp.lt i j
        · have hr_ij : r.lt i j := ((htop_iff i j).mpr hrp_ij).1
          rw [PatternUnipotent.grpOfCoords_apply_of_lt r _ hr_ij, PatternUnipotent.grpOfCoords_apply_of_lt rp _ hrp_ij,
            hsplit_symm_apply]
          have hP : P_top ⟨(i, j), hr_ij⟩ := hjp
          rw [dite_eq_left_of_eq_true (eq_true hP)]
          rfl
        · have hr_not : ¬ r.lt i j := fun h => hrp_ij ((htop_iff i j).mp ⟨h, hjp⟩)
          rw [(PatternUnipotent.grpOfCoords r _).property hr_not, (PatternUnipotent.grpOfCoords rp _).property hrp_ij]
      · have hlt_jp : j.val < p := Nat.lt_of_not_le hjp
        have hterm : ∀ k : Fin n,
            (PatternUnipotent.grpOfCoords rp xp).val i k * (PatternUnipotent.grpOfCoords rbot xbot).val k j =
              (1 : Matrix (Fin n) (Fin n) (Adele K)) i k * (PatternUnipotent.grpOfCoords rbot xbot).val k j := by
          intro k
          by_cases hkp : k.val < p
          · have hnot_rp : ¬ rp.lt i k := by
              rw [maximalParabolicPattern_lt]
              omega
            rw [(PatternUnipotent.grpOfCoords rp xp).property hnot_rp]
          · have hnot_rbot : ¬ rbot.lt k j := fun h =>
              hkp ((hlow_iff k).mp (lt_trans h.1 ((hlow_iff j).mpr hlt_jp)))
            have hk_ne_j : k ≠ j := fun h => hkp (h ▸ hlt_jp)
            rw [(PatternUnipotent.grpOfCoords rbot xbot).property hnot_rbot, Matrix.one_apply_ne hk_ne_j,
              mul_zero, mul_zero]
        simp_rw [hterm, ← Matrix.mul_apply, Matrix.one_mul]
        by_cases hrbot_ij : rbot.lt i j
        · have hr_ij : r.lt i j := hrbot_ij.1
          rw [PatternUnipotent.grpOfCoords_apply_of_lt r _ hr_ij, PatternUnipotent.grpOfCoords_apply_of_lt rbot _ hrbot_ij,
            hsplit_symm_apply]
          have hP : ¬ P_top ⟨(i, j), hr_ij⟩ := hjp
          rw [dite_eq_right_of_eq_false (eq_false hP)]
          rfl
        · have hr_not : ¬ r.lt i j := fun h => hrbot_ij ⟨h, hlt_jp⟩
          rw [(PatternUnipotent.grpOfCoords r _).property hr_not, (PatternUnipotent.grpOfCoords rbot _).property hrbot_ij]
    have hmp_symm := hmp_split.symm.restrict_image_emb splitEquiv.symm.measurableEmbedding
      (Sp ×ˢ Sbot)
    change (∫ x in Sr, φ ((PatternUnipotent.grpOfCoords r x).val * g') ∂(Measure.pi fun _ : (PatternUnipotent.Index r) => Adele.dx K)) = 0
    rw [← himg_split,
      ← hmp_symm.integral_comp splitEquiv.symm.measurableEmbedding
        (fun x : (PatternUnipotent.Index r) → Adele K => φ ((PatternUnipotent.grpOfCoords r x).val * g'))]
    let F2 : ((PatternUnipotent.Index rp) → Adele K) × ((PatternUnipotent.Index rbot) → Adele K) → ℂ :=
      fun q => φ ((PatternUnipotent.grpOfCoords rp q.1).val * ((PatternUnipotent.grpOfCoords rbot q.2).val * g'))
    have hF2_eq : (fun q : ((PatternUnipotent.Index rp) → Adele K) × ((PatternUnipotent.Index rbot) → Adele K) =>
        φ ((PatternUnipotent.grpOfCoords r (splitEquiv.symm q)).val * g')) = F2 := by
      funext ⟨xp, xbot⟩
      dsimp [F2]
      rw [hmat_mul xp xbot, mul_assoc]
    rw [hF2_eq]
    have hF2_cont : Continuous F2 := by
      have hp_cont : Continuous (fun xp : (PatternUnipotent.Index rp) → Adele K => (PatternUnipotent.grpOfCoords rp xp).val) :=
        continuous_subtype_val.comp (PatternUnipotent.homeomorphCoords rp K).symm.continuous
      have hbot_cont : Continuous (fun xbot : (PatternUnipotent.Index rbot) → Adele K => (PatternUnipotent.grpOfCoords rbot xbot).val) :=
        continuous_subtype_val.comp (PatternUnipotent.homeomorphCoords rbot K).symm.continuous
      exact hcont.comp ((hp_cont.comp continuous_fst).mul
        ((hbot_cont.comp continuous_snd).mul continuous_const))
    have hF2_int : IntegrableOn F2 (Sp ×ˢ Sbot)
        ((Measure.pi fun _ : (PatternUnipotent.Index rp) => Adele.dx K).prod
          (Measure.pi fun _ : (PatternUnipotent.Index rbot) => Adele.dx K)) := by
      let Cp : Set ((PatternUnipotent.Index rp) → Adele K) := Set.pi Set.univ fun _ : (PatternUnipotent.Index rp) => S_comp
      let Cbot : Set ((PatternUnipotent.Index rbot) → Adele K) := Set.pi Set.univ fun _ : (PatternUnipotent.Index rbot) => S_comp
      have hcomp_prod : IsCompact (Cp ×ˢ Cbot) :=
        (isCompact_univ_pi fun _ => hS_comp).prod (isCompact_univ_pi fun _ => hS_comp)
      have hsub_prod : Sp ×ˢ Sbot ⊆ Cp ×ˢ Cbot :=
        Set.prod_mono (Set.pi_mono fun _ _ => hsS) (Set.pi_mono fun _ _ => hsS)
      exact (hF2_cont.continuousOn.integrableOn_compact hcomp_prod).mono_set hsub_prod
    change (∫ q, F2 q ∂(((Measure.pi fun _ : (PatternUnipotent.Index rp) => Adele.dx K).prod
      (Measure.pi fun _ : (PatternUnipotent.Index rbot) => Adele.dx K)).restrict (Sp ×ˢ Sbot))) = 0
    rw [← Measure.prod_restrict]
    have hF2_int_prod : Integrable F2
        (((Measure.pi fun _ : (PatternUnipotent.Index rp) => Adele.dx K).restrict Sp).prod
          ((Measure.pi fun _ : (PatternUnipotent.Index rbot) => Adele.dx K).restrict Sbot)) := by
      rw [Measure.prod_restrict]
      exact hF2_int
    rw [MeasureTheory.integral_prod_symm F2 hF2_int_prod]
    have hinner_zero : ∀ xbot : (PatternUnipotent.Index rbot) → Adele K,
        (∫ xp in Sp, F2 (xp, xbot) ∂(Measure.pi fun _ : (PatternUnipotent.Index rp) => Adele.dx K)) = 0 := by
      intro xbot
      dsimp [F2]
      rw [← PatternUnipotent.constantTerm_eq_coordIntegral rp hs_meas hu hrp_inv ((PatternUnipotent.grpOfCoords rbot xbot).val * g')]
      exact hmax p hp1 hpn ((PatternUnipotent.grpOfCoords rbot xbot).val * g')
    simp_rw [hinner_zero, integral_zero]

theorem isLeftRationalGLInvariant_const {n : ℕ} (c : ℂ) :
    IsLeftRationalGLInvariant (fun _ : AdelicGL n K => c) :=
  fun _ _ => rfl

/-- Non-vacuity witness for `IsCuspidalAutomorphicFunction` in every rank `n`. -/
theorem isCuspidalAutomorphicFunction_zero (n : ℕ) :
    IsCuspidalAutomorphicFunction (0 : AdelicGL n K → ℂ) where
  continuous := continuous_const
  left_invariant := isLeftRationalGLInvariant_const 0
  parabolic_constantTerm_zero _ _ _ _ := by simp

/-- At rank `1`, there are no proper parabolic subgroups, so every constant function
`c : ℂ` on `AdelicGL 1 K` satisfies `IsCuspidalAutomorphicFunction`. No nonzero
witness for `n ≥ 2` is constructed in this module. -/
theorem isCuspidalAutomorphicFunction_rankOne_const (c : ℂ) :
    IsCuspidalAutomorphicFunction (fun _ : AdelicGL 1 K => c) where
  continuous := continuous_const
  left_invariant := isLeftRationalGLInvariant_const c
  parabolic_constantTerm_zero f hf := by
    rcases hf with ⟨_, i, j, hij⟩
    rw [Subsingleton.elim i j] at hij
    exact (lt_irrefl _ hij).elim

/-- Nonzero rank-one satisfiability witness for `IsCuspidalAutomorphicFunction`
(at `n = 1`, where the proper-parabolic condition is empty; no nonzero witness for
`n ≥ 2` is constructed here). -/
theorem exists_ne_zero_isCuspidalAutomorphicFunction_rankOne :
    ∃ φ : AdelicGL 1 K → ℂ, φ ≠ 0 ∧ IsCuspidalAutomorphicFunction φ := by
  refine ⟨fun _ => 1, ?_, isCuspidalAutomorphicFunction_rankOne_const 1⟩
  intro h
  have h1 : (1 : ℂ) = 0 := congrFun h 1
  exact one_ne_zero h1

private theorem integrableOn_parabolicConjugate_of_continuous {n : ℕ}
    {φ : AdelicGL n K → ℂ} (hcont : Continuous φ)
    (f : Fin n → ℕ) (γ : GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) :
    IntegrableOn
      (fun u : (Pattern.ofLT f).grp (Adele K) =>
        φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g))
      (PatternUnipotent.fundamentalDomain (Pattern.ofLT f) K) (PatternUnipotent.adelicHaar (Pattern.ofLT f) K) := by
  classical
  let r := Pattern.ofLT f
  obtain ⟨S, hS_comp, hsS⟩ := (exists_compact_exact_adele_domain K).choose_spec.2.1
  let C : Set (r.grp (Adele K)) :=
    (PatternUnipotent.homeomorphCoords r K) ⁻¹' (Set.pi Set.univ fun _ : (PatternUnipotent.Index r) => S)
  have hC_comp : IsCompact C :=
    (PatternUnipotent.homeomorphCoords r K).isCompact_preimage.mpr (isCompact_univ_pi fun _ => hS_comp)
  have hsub : PatternUnipotent.fundamentalDomain r K ⊆ C := fun u hu ij _ => hsS (hu ij (Set.mem_univ _))
  have hF_cont : Continuous (fun u : r.grp (Adele K) =>
      φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g)) :=
    hcont.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
      continuous_const)
  exact (hF_cont.continuousOn.integrableOn_compact hC_comp).mono_set hsub

theorem IsCuspidalAutomorphicFunction.add {n : ℕ}
    {φ ψ : AdelicGL n K → ℂ}
    (hφ : IsCuspidalAutomorphicFunction φ) (hψ : IsCuspidalAutomorphicFunction ψ) :
    IsCuspidalAutomorphicFunction (φ + ψ) where
  continuous := hφ.continuous.add hψ.continuous
  left_invariant γ g := by
    change φ (rationalGL n K γ * g) + ψ (rationalGL n K γ * g) = φ g + ψ g
    rw [hφ.left_invariant γ g, hψ.left_invariant γ g]
  parabolic_constantTerm_zero f hf γ g := by
    change (∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT f) K,
      (φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g) +
        ψ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g))
          ∂(PatternUnipotent.adelicHaar (Pattern.ofLT f) K)) = 0
    rw [integral_add
      (integrableOn_parabolicConjugate_of_continuous hφ.continuous f γ g)
      (integrableOn_parabolicConjugate_of_continuous hψ.continuous f γ g),
      hφ.parabolic_constantTerm_zero f hf γ g,
      hψ.parabolic_constantTerm_zero f hf γ g, add_zero]

theorem IsCuspidalAutomorphicFunction.smul {n : ℕ} (c : ℂ)
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) :
    IsCuspidalAutomorphicFunction (c • φ) where
  continuous := continuous_const.mul hφ.continuous
  left_invariant γ g := by
    change c * φ (rationalGL n K γ * g) = c * φ g
    rw [hφ.left_invariant γ g]
  parabolic_constantTerm_zero f hf γ g := by
    change (∫ u in PatternUnipotent.fundamentalDomain (Pattern.ofLT f) K,
      c * φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g)
        ∂(PatternUnipotent.adelicHaar (Pattern.ofLT f) K)) = 0
    rw [integral_const_mul, hφ.parabolic_constantTerm_zero f hf γ g, mul_zero]

/-- `IsCuspidalAutomorphicFunction` is preserved by right translation under `AdelicGL n K`. -/
theorem IsCuspidalAutomorphicFunction.mulRight {n : ℕ}
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) (h : AdelicGL n K) :
    IsCuspidalAutomorphicFunction (fun g => φ (g * h)) where
  continuous := hφ.continuous.comp (continuous_id.mul continuous_const)
  left_invariant γ g := by
    dsimp only
    rw [mul_assoc, hφ.left_invariant γ (g * h)]
  parabolic_constantTerm_zero f hf γ g := by
    have hassoc : (fun u : (Pattern.ofLT f).grp (Adele K) =>
        φ ((rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * g) * h)) =
      fun u => φ (rationalGL n K γ * u.val * (rationalGL n K γ)⁻¹ * (g * h)) := by
      funext u
      simp only [mul_assoc]
    rw [hassoc]
    exact hφ.parabolic_constantTerm_zero f hf γ (g * h)

/-- The complex vector space of continuous cuspidal functions on `AdelicGL n K`. -/
def cuspidalFunctionSubmodule (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Submodule ℂ (AdelicGL n K → ℂ) where
  carrier := {φ | IsCuspidalAutomorphicFunction φ}
  zero_mem' := isCuspidalAutomorphicFunction_zero n
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' c _ hφ := hφ.smul c

/-- The right-translation representation of `AdelicGL n K` on `cuspidalFunctionSubmodule n K`. -/
def cuspidalRightAction (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Representation ℂ (AdelicGL n K) (cuspidalFunctionSubmodule n K) where
  toFun h :=
    { toFun := fun φ => ⟨fun g => φ.1 (g * h), φ.2.mulRight h⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := by
    ext φ g
    change φ.1 (g * 1) = φ.1 g
    rw [mul_one]
  map_mul' h₁ h₂ := by
    ext φ g
    change φ.1 (g * (h₁ * h₂)) = φ.1 ((g * h₁) * h₂)
    rw [mul_assoc]

end ParabolicCuspidality

end TruthMines.Core.NumberTheory.Automorphic
