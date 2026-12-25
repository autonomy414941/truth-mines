/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationLower

/-! # Genuine tilted Haar unitary empirical spectral law

The weakly continuous empirical spectral map descends the actual
unitary conjugation parametrization, including repeated eigenvalues.
For every continuous external field the tilted Haar measure has exactly
the finite-dimensional Vandermonde law used in the estimates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

theorem empiricalProb_relabel {N : ℕ} [NeZero N] (z : FullTorus N) (σ : Equiv.Perm (Fin N)) :
    empiricalProb (z∘σ)=empiricalProb z := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ u, f u ∂circleEmpirical (z∘σ))=∫ u,f u ∂circleEmpirical z
  rw [circleEmpirical_integral,circleEmpirical_integral]
  change (N:ℝ)⁻¹*(∑ i,f (z (σ i)))=(N:ℝ)⁻¹*(∑ i,f (z i))
  rw [Equiv.sum_comp σ (fun i => f (z i))]

/-- Spectral counting probability of the actual unitary matrix. The
parameter below is a choice of diagonalization, not a choice of law. -/
def unitaryEmpirical {N : ℕ} [NeZero N] (U : UN N) : ProbabilityMeasure (UN 1) :=
  empiricalProb (conjugationParam_surjective U).choose.2

theorem unitaryEmpirical_conjugationParam {N : ℕ} [NeZero N] (p : UN N × FullTorus N) :
    unitaryEmpirical (conjugationParam p)=empiricalProb p.2 := by
  unfold unitaryEmpirical
  obtain ⟨σ,hσ⟩ := matching_spectrum (conjugationParam_surjective (conjugationParam p)).choose_spec
  rw [hσ,empiricalProb_relabel]

theorem continuous_unitaryEmpirical {N : ℕ} [NeZero N] :
    Continuous (unitaryEmpirical (N:=N)) := by
  apply (Topology.IsQuotientMap.of_surjective_continuous conjugationParam_surjective
    continuous_conjugationParam).continuous_iff.mpr
  have he : unitaryEmpirical ∘ conjugationParam = empiricalProb ∘
      (Prod.snd : UN N × FullTorus N → FullTorus N) := funext unitaryEmpirical_conjugationParam
  rw [he]
  exact continuous_empiricalProb.comp continuous_snd

/-- The positive weight exp(N Tr V(U)) via the actual spectral functional
calculus; N² times the integral of V against the empirical probability. -/
def unitaryTiltWeight (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) (U : UN N) : ℝ :=
  Real.exp ((N:ℝ)^2*∫ u,V u ∂(unitaryEmpirical U).toMeasure)

theorem continuous_unitaryTiltWeight (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    Continuous (unitaryTiltWeight N V) := Real.continuous_exp.comp
  (continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap V).comp
    continuous_unitaryEmpirical))

theorem unitaryTiltWeight_conjugationParam {N : ℕ} [NeZero N] (V : C(UN 1,ℝ))
    (p : UN N × FullTorus N) :
    unitaryTiltWeight N V (conjugationParam p)=Real.exp ((N:ℝ)*∑ i,V (p.2 i)) := by
  rw [unitaryTiltWeight,unitaryEmpirical_conjugationParam]
  change Real.exp ((N:ℝ)^2*∫ u,V u ∂circleEmpirical p.2)=_
  rw [circleEmpirical_integral]
  congr 1
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem unitaryTilt_integral (N : ℕ) [NeZero N] (V : C(UN 1,ℝ))
    (g : C(ProbabilityMeasure (UN 1),ℝ)) :
    (∫ U : UN N, unitaryTiltWeight N V U*g (unitaryEmpirical U) ∂unHaar N)=
      (∫ z : FullTorus N, rawLogGasWeight N V z*g (empiricalProb z) ∂fullHaar N)/N.factorial := by
  let h : C(FullTorus N,ℂ) :=
    ⟨fun z => Complex.ofReal (Real.exp ((N:ℝ)*∑ i,V (z i))*g (empiricalProb z)),
      Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
          V.continuous.comp (continuous_apply i))))).mul (g.continuous.comp continuous_empiricalProb))⟩
  have hs : IsSymmetric h := by
    intro z σ
    change Complex.ofReal (Real.exp ((N:ℝ)*∑ i,V (z (σ i)))*g (empiricalProb (z∘σ)))=_
    rw [Equiv.sum_comp σ (fun i => V (z i)),empiricalProb_relabel]
    rfl
  obtain ⟨f,_,hf,hI⟩ := cue_spectral_law h hs
  have hF (U : UN N) : f U=Complex.ofReal (unitaryTiltWeight N V U*g (unitaryEmpirical U)) := by
    obtain ⟨p,rfl⟩ := conjugationParam_surjective U
    rw [hf,unitaryTiltWeight_conjugationParam,unitaryEmpirical_conjugationParam]
    rfl
  have hEq : (∫ U : UN N, Complex.ofReal (unitaryTiltWeight N V U*g (unitaryEmpirical U)) ∂unHaar N)=
      ∫ z : FullTorus N, Complex.ofReal (Real.exp ((N:ℝ)*∑ i,V (z i))*g (empiricalProb z)) ∂cueLaw N := by
    change _=(∫ z,h z ∂cueLaw N)
    rw [← hI]
    exact integral_congr_ae (ae_of_all _ fun U => (hF U).symm)
  rw [integral_complex_ofReal,integral_complex_ofReal] at hEq
  rw [Complex.ofReal_injective hEq,cueLaw,integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_div]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [ENNReal.toReal_ofReal (cueDensity_nonneg z),cueDensity,smul_eq_mul,rawLogGasWeight]
    ring
  · exact ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem unitaryTilt_partition (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    (∫ U : UN N, unitaryTiltWeight N V U ∂unHaar N)=logGasPartition N V := by
  simpa [logGasPartition,rawLogGasPartition] using unitaryTilt_integral N V (1:C(ProbabilityMeasure (UN 1),ℝ))

theorem logGasPartition_pos (N : ℕ) (V : C(UN 1,ℝ)) : 0<logGasPartition N V :=
  div_pos (rawLogGasPartition_pos N V.continuous) (by positivity)

def tiltedUnitaryHaar (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) : Measure (UN N) :=
  (unHaar N).withDensity (fun U => ENNReal.ofReal (unitaryTiltWeight N V U/logGasPartition N V))

def tiltedTorusLaw (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) : Measure (FullTorus N) :=
  (fullHaar N).withDensity (fun z => ENNReal.ofReal (rawLogGasWeight N V z/rawLogGasPartition N V))

theorem tiltedUnitaryHaar_probability (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    IsProbabilityMeasure (tiltedUnitaryHaar N V) := by
  have hcont := (continuous_unitaryTiltWeight N V).div_const (logGasPartition N V)
  have hi := hcont.integrable_of_hasCompactSupport (μ:=unHaar N) (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [tiltedUnitaryHaar,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun U =>
      div_nonneg (Real.exp_pos _).le (logGasPartition_pos N V).le),
    integral_div,unitaryTilt_partition,div_self (logGasPartition_pos N V).ne',ENNReal.ofReal_one]

theorem tiltedTorusLaw_probability (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    IsProbabilityMeasure (tiltedTorusLaw N V) := by
  have hcont := (continuous_rawLogGasWeight N V.continuous).div_const (rawLogGasPartition N V)
  have hi := hcont.integrable_of_hasCompactSupport (μ:=fullHaar N) (HasCompactSupport.of_compactSpace _)
  refine ⟨?_⟩
  rw [tiltedTorusLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z =>
      div_nonneg (rawLogGasWeight_nonneg N V z) (rawLogGasPartition_pos N V.continuous).le),
    integral_div]
  change ENNReal.ofReal (rawLogGasPartition N V/rawLogGasPartition N V)=1
  rw [div_self (rawLogGasPartition_pos N V.continuous).ne',ENNReal.ofReal_one]

/-- The Borel sigma algebra of the actual weak topology, made explicit
rather than replacing Mathlib's global Giry sigma-algebra instance. -/
abbrev spectralBorel : MeasurableSpace (ProbabilityMeasure (UN 1)) := borel _

attribute [local instance] spectralBorel
local instance : BorelSpace (ProbabilityMeasure (UN 1)) := ⟨rfl⟩

/-- The law of the actual empirical eigenvalue distribution under the tilted
Haar unitary probability. -/
def tiltedSpectralLaw (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    Measure (ProbabilityMeasure (UN 1)) :=
  Measure.map unitaryEmpirical (tiltedUnitaryHaar N V)

theorem tiltedSpectralLaw_probability (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    IsProbabilityMeasure (tiltedSpectralLaw N V) := by
  let := tiltedUnitaryHaar_probability N V
  unfold tiltedSpectralLaw
  infer_instance

theorem tiltedSpectralLaw_eq_torus (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    tiltedSpectralLaw N V=Measure.map empiricalProb (tiltedTorusLaw N V) := by
  let := tiltedSpectralLaw_probability N V
  let := tiltedTorusLaw_probability N V
  let : IsProbabilityMeasure (Measure.map (empiricalProb (N:=N)) (tiltedTorusLaw N V)) :=
    inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  let f : C(ProbabilityMeasure (UN 1),ℝ) := ⟨g,g.continuous⟩
  have hl := unitaryTilt_integral N V f
  rw [tiltedSpectralLaw,integral_map continuous_unitaryEmpirical.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map continuous_empiricalProb.aemeasurable g.continuous.aestronglyMeasurable,
    tiltedUnitaryHaar,tiltedTorusLaw,integral_withDensity_eq_integral_toReal_smul,
    integral_withDensity_eq_integral_toReal_smul]
  · have hu (U : UN N) : 0≤unitaryTiltWeight N V U/logGasPartition N V :=
      div_nonneg (Real.exp_pos _).le (logGasPartition_pos N V).le
    have hz (z : FullTorus N) : 0≤rawLogGasWeight N V z/rawLogGasPartition N V :=
      div_nonneg (rawLogGasWeight_nonneg N V z) (rawLogGasPartition_pos N V.continuous).le
    simp_rw [ENNReal.toReal_ofReal (hu _),ENNReal.toReal_ofReal (hz _),smul_eq_mul]
    have he₁ : (fun U : UN N => unitaryTiltWeight N V U/logGasPartition N V*g (unitaryEmpirical U)) =
        fun U => (unitaryTiltWeight N V U*g (unitaryEmpirical U))/logGasPartition N V := by
      funext U; ring
    have he₂ : (fun z : FullTorus N => rawLogGasWeight N V z/rawLogGasPartition N V*g (empiricalProb z)) =
        fun z => (rawLogGasWeight N V z*g (empiricalProb z))/rawLogGasPartition N V := by
      funext z; ring
    rw [he₁,he₂,integral_div,integral_div]
    change (∫ U : UN N, unitaryTiltWeight N V U*f (unitaryEmpirical U) ∂unHaar N)/
      logGasPartition N V=_
    rw [hl,logGasPartition]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N),(rawLogGasPartition_pos N V.continuous).ne']
    rfl
  · exact ENNReal.measurable_ofReal.comp ((continuous_rawLogGasWeight N V.continuous).div_const _).measurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  · exact ENNReal.measurable_ofReal.comp ((continuous_unitaryTiltWeight N V).div_const _).measurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

theorem tiltedSpectralLaw_apply (N : ℕ) [NeZero N] (V : C(UN 1,ℝ))
    {F : Set (ProbabilityMeasure (UN 1))} (hF : MeasurableSet F) :
    tiltedSpectralLaw N V F=ENNReal.ofReal (restrictedRawPartition N V F/rawLogGasPartition N V) := by
  rw [tiltedSpectralLaw_eq_torus,Measure.map_apply continuous_empiricalProb.measurable hF,
    tiltedTorusLaw,withDensity_apply _ (continuous_empiricalProb.measurable hF)]
  have hi := ((continuous_rawLogGasWeight N V.continuous).div_const (rawLogGasPartition N V)).integrable_of_hasCompactSupport
    (μ:=fullHaar N) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun z =>
    div_nonneg (rawLogGasWeight_nonneg N V z) (rawLogGasPartition_pos N V.continuous).le),integral_div]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
