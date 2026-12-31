/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAllGeneratorJets
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# All-order radial flatness and polynomial cylindrical tail moments

An actual smooth field whose full horizon jets vanish can be divided by
any finite power of the signed affine radius with a smooth flat
extension. Compactness then gives every polynomial vanishing order
uniformly. At a signed logarithmic radius (r=\pm\Gamma e^{-t}),
this provides integrability of every polynomially weighted square on
the product cylinder with finite transverse measure.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Full actual horizon flatness, reusing the established Euclidean
mixed-list jet predicate and the literal coordinate norm equivalence. -/
def AllRadialFlat (W : Set E) (f : E → ℝ) : Prop :=
  ∀ m : ℕ, IsHorFlatUpTo (euclideanCoordinates5 ⁻¹' W) m
    (f ∘ euclideanCoordinates5)

/-- Equivalence to smoothness and every signed radial Taylor coefficient
vanishing on the true radius-zero slice. -/
theorem allRadialFlat_iff {W : Set E} (hW : IsOpen W) {f : E → ℝ} :
    AllRadialFlat W f ↔ ContDiffOn ℝ ∞ f W ∧
      ∀ n : ℕ, ∀ z ∈ W, z 1 = 0 → (D 1)^[n] f z = 0 := by
  let V := euclideanCoordinates5 ⁻¹' W
  have hV : IsOpen V := hW.preimage euclideanCoordinates5.continuous
  constructor
  · intro h
    have hf : ContDiffOn ℝ ∞ f W := by
      have he : f = (f ∘ euclideanCoordinates5) ∘ euclideanCoordinates5.symm := by
        funext z
        simp
      rw [he]
      exact (h 0).1.comp euclideanCoordinates5.symm.contDiff.contDiffOn (fun z hz => by
        change euclideanCoordinates5 (euclideanCoordinates5.symm z) ∈ W
        simpa using hz)
    refine ⟨hf, ?_⟩
    intro n z hz h0
    let x := euclideanCoordinates5.symm z
    have hx : x ∈ V := by
      change euclideanCoordinates5 x ∈ W
      simpa [x] using hz
    have hx0 : x 1 = 0 := by
      rw [← euclideanCoordinates5_apply, show euclideanCoordinates5 x = z by simp [x], h0]
    have he := (h n).2 (List.replicate n 1) (by simp) x hx hx0
    rw [iterPderiv5_euclidean_chart hW hf _ (show euclideanCoordinates5 x ∈ W from hx),
      chartIterPartial_replicate] at he
    simpa [x] using he
  · rintro ⟨hf, hflat⟩ m
    refine isHorFlatUpTo_of_replicate5 hV
      (hf.comp euclideanCoordinates5.contDiff.contDiffOn (fun _ h => h)) ?_
    intro n _ x hx hx0
    rw [iterPderiv5_euclidean_chart hW hf _ (show euclideanCoordinates5 x ∈ W from hx),
      chartIterPartial_replicate]
    exact hflat n _ hx hx0

lemma AllRadialFlat.smooth {W : Set E} (hW : IsOpen W) {f : E → ℝ}
    (hf : AllRadialFlat W f) : ContDiffOn ℝ ∞ f W :=
  ((allRadialFlat_iff hW).mp hf).1

lemma AllRadialFlat.horizon_zero {W : Set E} (hW : IsOpen W) {f : E → ℝ}
    (hf : AllRadialFlat W f) {z : E} (hz : z ∈ W) (h0 : z 1 = 0) : f z = 0 :=
  ((allRadialFlat_iff hW).mp hf).2 0 z hz h0

lemma AllRadialFlat.mul_smooth {W : Set E} (hW : IsOpen W) {f g : E → ℝ}
    (hf : AllRadialFlat W f) (hg : ContDiffOn ℝ ∞ g W) :
    AllRadialFlat W (fun z => f z * g z) := fun m =>
  (hf m).mul_smooth_right (hW.preimage euclideanCoordinates5.continuous)
    (hg.comp euclideanCoordinates5.contDiff.contDiffOn (fun _ hz => hz))

lemma AllRadialFlat.add {W : Set E} (hW : IsOpen W) {f g : E → ℝ}
    (hf : AllRadialFlat W f) (hg : AllRadialFlat W g) :
    AllRadialFlat W (fun z => f z + g z) := fun m =>
  (hf m).add (hW.preimage euclideanCoordinates5.continuous) (hg m)

lemma AllRadialFlat.neg {W : Set E} (hW : IsOpen W) {f : E → ℝ}
    (hf : AllRadialFlat W f) : AllRadialFlat W (fun z => -f z) := fun m =>
  (hf m).neg (hW.preimage euclideanCoordinates5.continuous)

lemma AllRadialFlat.sum {ι : Type*} (s : Finset ι) {W : Set E} (hW : IsOpen W)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, AllRadialFlat W (f i)) :
    AllRadialFlat W (fun z => ∑ i ∈ s, f i z) := fun m =>
  IsHorFlatUpTo.sum s (hW.preimage euclideanCoordinates5.continuous)
    (fun i hi => hf i hi m)

lemma AllRadialFlat.D {W : Set E} (hW : IsOpen W) {f : E → ℝ}
    (hf : AllRadialFlat W f) (i : I) : AllRadialFlat W (D i f) := by
  intro m
  have hE : IsOpen (euclideanCoordinates5 ⁻¹' W) := hW.preimage euclideanCoordinates5.continuous
  have he : IsHorFlatUpTo (euclideanCoordinates5 ⁻¹' W) m
      (pderiv5 i (f ∘ euclideanCoordinates5)) := by
    by_cases hi : i = 1
    · subst i
      exact (hf (m + 1)).pderiv_one hE
    · exact (hf m).pderiv_tangential hE hi
  exact he.congr_on hE (fun z hz =>
    pderiv5_comp_euclideanCoordinates5
      (((hf.smooth hW).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)) i)

lemma AllGeneratorFlat.D0_radialFlat {W : Set E} (hW : IsOpen W) {f : E → ℝ}
    (hf : AllGeneratorFlat W f) : AllRadialFlat W (TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.D 0 f) := by
  have hs := ((allGeneratorFlat_iff hW).mp hf).1
  intro m
  exact (hf m).2.congr_on (hW.preimage euclideanCoordinates5.continuous)
    (fun z hz => pderiv5_comp_euclideanCoordinates5
      ((hs.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)) 0)

/-- The genuine signed radial division retains every vanishing order,
not just the generator jets. -/
lemma AllRadialFlat.divideRadial {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E → ℝ} (hf : AllRadialFlat (radialCylinder U R) f) :
    AllRadialFlat (radialCylinder U R) (radialDivision f) := by
  have hW := radialCylinder_open hU R
  obtain ⟨hs, hflat⟩ := (allRadialFlat_iff hW).mp hf
  refine (allRadialFlat_iff hW).mpr ⟨radialDivision_smooth hU hs, ?_⟩
  intro n z hz h0
  exact radialDivision_flat hU hs n (fun k _ => hflat k) n le_rfl z hz h0

lemma AllRadialFlat.iterate_radialDivision {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E → ℝ} (hf : AllRadialFlat (radialCylinder U R) f) (n : ℕ) :
    AllRadialFlat (radialCylinder U R) (radialDivision^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.divideRadial hU

theorem AllRadialFlat.factor_power {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E → ℝ} (hf : AllRadialFlat (radialCylinder U R) f)
    (n : ℕ) {z : E} (hz : z ∈ radialCylinder U R) :
    f z = (z 1)^n * (radialDivision^[n] f) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := hf.iterate_radialDivision hU n
    have hd := radialDivision_eq hU (hh.smooth (radialCylinder_open hU R)) hz
    have hz0 := radialCylinder_scale_unit hz (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    rw [hh.horizon_zero (radialCylinder_open hU R) hz0 (by simp), sub_zero] at hd
    rw [ih, hd, Function.iterate_succ_apply', pow_succ]
    ring

/-- Every signed affine radial power has a uniform bound on an actual
compact subset of the smooth cylinder. -/
theorem AllRadialFlat.compact_power_bound {U : Set E} {R : ℝ} (hU : IsOpen U)
    {f : E → ℝ} (hf : AllRadialFlat (radialCylinder U R) f)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ radialCylinder U R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, |f z| ≤ C * |z 1|^n := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (((hf.iterate_radialDivision hU n).smooth (radialCylinder_open hU R)).continuousOn.mono hKW)
  refine ⟨max 0 B, le_max_left .., ?_⟩
  intro z hz
  rw [hf.factor_power hU n (hKW hz), abs_mul, abs_pow]
  have hh : |(radialDivision^[n] f) z| ≤ max 0 B := by
    rw [← Real.norm_eq_abs]
    exact (hB z hz).trans (le_max_right _ _)
  calc
    _ ≤ |z 1|^n * max 0 B := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Arbitrarily strong exponential decay on the true product cylinder
gives every polynomial weight in its logarithmic radius. No terminal
weighted integrability assumption is used. -/
theorem logCylinder_polynomial_moments {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {G : ℝ × α → ℝ≥0∞} (hG : Measurable G)
    (hdecay : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ a,
      G (t,a) ≤ ENNReal.ofReal (C * Real.exp (-(q:ℝ)*t))) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal ((1 + Real.exp p.1)^n) * G p
      ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤ : ℝ≥0∞) := by
  obtain ⟨C,hC,hdec⟩ := hdecay (n+1)
  let μ := (volume : Measure ℝ).restrict (Ici t₀)
  let H : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((2:ℝ)^n*C*Real.exp (-t))
  have hH : Measurable H := by unfold H; fun_prop
  have hF : Measurable (fun p : ℝ×α => ENNReal.ofReal ((1+Real.exp p.1)^n)*G p) :=
    (by fun_prop : Measurable (fun p : ℝ×α => ENNReal.ofReal ((1+Real.exp p.1)^n))).mul hG
  have hbound (t:ℝ) (ht:t≥t₀) (a:α) :
      ENNReal.ofReal ((1+Real.exp t)^n)*G (t,a) ≤ H t := by
    have hte : 1≤Real.exp t := Real.one_le_exp (ht₀.trans ht)
    calc
      _ ≤ ENNReal.ofReal ((1+Real.exp t)^n) *
          ENNReal.ofReal (C*Real.exp (-((n+1:ℕ):ℝ)*t)) := by gcongr; exact hdec t ht a
      _ = ENNReal.ofReal (((1+Real.exp t)^n) * (C*Real.exp (-((n+1:ℕ):ℝ)*t))) := by
        exact (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ H t := by
        unfold H
        apply ENNReal.ofReal_le_ofReal
        have hp : (1+Real.exp t)^n ≤ (2*Real.exp t)^n := by
          exact pow_le_pow_left₀ (by positivity) (by linarith) n
        calc
          _ ≤ (2*Real.exp t)^n * (C*Real.exp (-((n+1:ℕ):ℝ)*t)) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _ := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            rw [show -((n:ℝ)+1)*t = -(n:ℝ)*t-t by ring, Real.exp_sub, Real.exp_neg]
            field_simp [Real.exp_ne_zero]
            rw [Real.exp_neg]
            field_simp [Real.exp_ne_zero]
  have hae : ∀ᵐ t ∂μ, t∈Ici t₀ := ae_restrict_mem measurableSet_Ici
  rw [lintegral_prod _ hF.aemeasurable]
  calc
    _ ≤ ∫⁻ t, H t * ν univ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hae] with t ht
      calc
        _ ≤ ∫⁻ a, H t ∂ν := lintegral_mono (hbound t ht)
        _ = _ := lintegral_const _
    _ < (⊤ : ℝ≥0∞) := by
      rw [lintegral_mul_const'' _ hH.aemeasurable]
      apply ENNReal.mul_lt_top
      · have hi : Integrable (fun t:ℝ=>Real.exp (-t)) μ := by
          change Integrable _ ((volume : Measure ℝ).restrict (Ici t₀))
          rw [← restrict_Ioi_eq_restrict_Ici]
          exact integrableOn_exp_neg_Ioi t₀
        exact (hi.const_mul ((2:ℝ)^n*C)).lintegral_lt_top
      · exact measure_lt_top ν univ

/-- On a genuine signed logarithmic parametrization, every flat
smooth scalar has all weighted square moments. The sole radius
hypothesis is the actual bounded calibration times exp(-t). -/
theorem AllRadialFlat.logCylinder_square_moments {α:Type*} [MeasurableSpace α]
    (ν:Measure α) [IsFiniteMeasure ν] {t₀:ℝ} (ht₀:0≤t₀)
    {U:Set E} {R:ℝ} (hU:IsOpen U) {f:E→ℝ}
    (hf:AllRadialFlat (radialCylinder U R) f) {K:Set E} (hK:IsCompact K)
    (hKW:K⊆radialCylinder U R) (φ:ℝ×α→E)
    (hφ:∀ t≥t₀,∀ a,φ (t,a)∈K) {M:ℝ}
    (hr:∀ t≥t₀,∀ a,|(φ (t,a)) 1|≤M*Real.exp (-t))
    (hMeas:Measurable (fun p=>f (φ p))) (n:ℕ) :
    (∫⁻ p, ENNReal.ofReal ((1+Real.exp p.1)^n) *
      ENNReal.ofReal ((f (φ p))^2) ∂((volume.restrict (Ici t₀)).prod ν)) < (⊤:ℝ≥0∞) := by
  apply logCylinder_polynomial_moments ν ht₀ (G:=fun p=>ENNReal.ofReal ((f (φ p))^2))
    (ENNReal.measurable_ofReal.comp (hMeas.pow_const 2)) _ n
  intro q
  obtain ⟨C,hC,hfC⟩:=hf.compact_power_bound hU hK hKW q
  refine ⟨(C*M^q)^2,by positivity,?_⟩
  intro t ht a
  have hpow: |(φ (t,a)) 1|^q≤(M*Real.exp (-t))^q :=
    pow_le_pow_left₀ (abs_nonneg _) (hr t ht a) q
  have hb : |f (φ (t,a))|≤C*M^q*Real.exp (-(q:ℝ)*t) := by
    calc
      _ ≤ C*|(φ (t,a)) 1|^q := hfC _ (hφ t ht a)
      _ ≤ C*(M*Real.exp (-t))^q := mul_le_mul_of_nonneg_left hpow hC
      _ = _ := by rw [mul_pow,←Real.exp_nat_mul, show (q:ℝ)*(-t)=-(q:ℝ)*t by ring, mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(q:ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg q)) (ht₀.trans ht))
  calc
    (f (φ (t,a)))^2 = |f (φ (t,a))|^2 := (sq_abs _).symm
    _ ≤ (C*M^q*Real.exp (-(q:ℝ)*t))^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = (C*M^q)^2*Real.exp (-(q:ℝ)*t)^2 := mul_pow _ _ _
    _ ≤ (C*M^q)^2*Real.exp (-(q:ℝ)*t) := mul_le_mul_of_nonneg_left
      (by nlinarith [Real.exp_pos (-(q:ℝ)*t)]) (by positivity)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
