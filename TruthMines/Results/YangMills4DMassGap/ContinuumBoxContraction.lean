/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Spectrum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Tactic

/-! # Conditional physical gap from a finite-box contraction

An actual positive transfer is tested at a period whose physical
length stays bounded. A strictly subunit reciprocal-purity defect
there selects a unique top mode and uniformly suppresses every other
mode. The genuine trace-power estimate then extends the decay to
arbitrarily long periods on that spatial box. The final abstract OS
gap criterion uses the native thermal covariance limit.

The contraction entry at the spatial boxes in the chosen refinement
is an input. This file does not assert UV scale transport, propagation
of a finite-coupling seed to all spatial boxes, or construction of the
continuum Schwinger family. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal InnerProductSpace ProbabilityTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

section Blocking

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- The purity ratio of unnormalized partition masses. It is not
the ratio of the total masses of normalized probability laws. -/
def barePurityDefect (μ : Measure X) (ν : Measure Y) : ℝ :=
  (μ univ).toReal^2/(ν univ).toReal-1

/-- Every normalized blocking kernel preserves the bare partition
ratio exactly; no positivity property of a coarse transfer and no
choice of RG scheme is used here. -/
theorem barePurityDefect_normalized_blocking (μ : Measure X) (ν : Measure Y)
    (K : Kernel X X') [IsMarkovKernel K] (K' : Kernel Y Y') [IsMarkovKernel K'] :
    barePurityDefect (K ∘ₘ μ) (K' ∘ₘ ν)=barePurityDefect μ ν := by
  unfold barePurityDefect
  rw [Measure.comp_apply_univ,Measure.comp_apply_univ]

end Blocking

section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual entry defect from a Schatten trace-tail bound, on the
same spatial box. The input is the normalized excited power trace,
not a proxy for a transfer. -/
theorem thermalEntry_of_traceTail (T : ThermalTransfer H) {i : T.Index}
    (hi : 0<T.value i) {p : ℕ} (hp : 0<p) {x b : ℝ}
    (hx : 0≤x) (htail : T.excess p i≤x) (hb : (2+x)*x≤b) :
    T.defect p≤b :=
  (T.defect_le_excess hi hp).trans ((mul_le_mul (add_le_add le_rfl htail) htail
    (T.excess_nonneg hi hp) (add_nonneg (by norm_num) hx)).trans hb)

/-- The logarithmic Rényi-2 defect gives exactly the same entry
criterion as the reciprocal-purity defect. -/
theorem thermalEntry_of_log_defect (T : ThermalTransfer H) {p : ℕ} (hp : 0<p)
    {b : ℝ} (hb : 0≤b)
    (hlog : Real.log (T.Z p^2/T.Z (2*p))≤Real.log (1+b)) :
    T.defect p≤b := by
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (sq_pos_of_pos (T.pos p hp)) (T.pos (2*p) (by omega))),
    Real.exp_log (by positivity : 0<1+b)] at he
  unfold ThermalTransfer.defect
  linarith

/-- If the real entry period has physical length at most R, a defect
at most exp(-2mR) gives actual excited eigenvalue suppression at the
rate 2m in physical time. No simplicity of the top mode is assumed. -/
theorem thermalEntry_select_vacuum (T : ThermalTransfer H) {a R m : ℝ}
    (ha : 0<a) (hm : 0<m) {p : ℕ} (hp : 0<p)
    (hscale : a*(p:ℝ)≤R) (hentry : T.defect p≤Real.exp (-2*m*R)) :
    ∃ i:T.Index,0<T.value i ∧ (∀ j,T.value j≤T.value i) ∧
      ∀ j,j≠i → T.value j≤Real.exp (-2*m*a)*T.value i := by
  have hb : 0<Real.exp (-2*m*a) := Real.exp_pos _
  have hb1 : Real.exp (-2*m*a)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpw : T.defect p≤(Real.exp (-2*m*a))^p := by
    apply hentry.trans
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hscale (show 0≤2*m by positivity)
    linarith
  obtain ⟨i,hi,hw⟩ := T.exists_heavy_mode hp
  have H (j : T.Index) (hj : j≠i) : T.value j≤Real.exp (-2*m*a)*T.value i :=
    T.suppress_other hp hb.le hpw hw hj
  refine ⟨i,hi,fun j=>?_,H⟩
  by_cases hj:j=i
  · rw [hj]
  · exact (H j hj).trans (mul_le_of_le_one_left hi.le hb1)

/-- Uniform extension of the entry defect to a long time period.
The factor 3 is a bound on the native trace-tail prefactor; there is
no multiplicity factor, no finite-rank truncation and no change of
spatial-volume transfer during period extension. -/
theorem thermalEntry_extend_period (T : ThermalTransfer H) {a R m : ℝ}
    (ha : 0<a) (hR : 0<R) (hm : 0<m) {p : ℕ} (hp : 0<p)
    (hscale : a*(p:ℝ)≤R) (hentry : T.defect p≤Real.exp (-2*m*R))
    (n : ℕ) :
    T.defect (p+n)≤3*Real.exp (-2*m*(a*(p+n:ℕ))) := by
  obtain ⟨i,hi,htop,hrest⟩ := thermalEntry_select_vacuum T ha hm hp hscale hentry
  let b := Real.exp (-2*m*a)
  have hb : 0≤b := (Real.exp_pos _).le
  have hb1 : b≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hD : T.defect p≤1 := hentry.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  have hpw : T.defect p≤b^p := by
    apply hentry.trans
    unfold b
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hscale (show 0≤2*m by positivity)
    linarith
  have H := T.defect_decay hi htop hb hb1 hrest hp n
  calc
    _ ≤ (2+T.defect p)*(b^n*T.defect p) := H
    _ ≤ 3*(b^n*b^p) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hpw (pow_nonneg hb _))
        (mul_nonneg (pow_nonneg hb _) (T.defect_nonneg hp))
        (by norm_num)
    _ = _ := by
      rw [←pow_add]
      unfold b
      rw [←Real.exp_nat_mul,Nat.cast_add]
      congr 2
      push_cast
      ring

end Transfer

section Scale

variable {I J : Type*} {l : Filter I} [l.NeBot]
variable {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
  [∀ i, CompleteSpace (G i)]

/-- Explicit endpoint entry with a fixed physical upper length. UVS
is a separate transport hypothesis; only its eventual scale window
and the finite-box contraction are used in this implication. -/
def UniformPhysicalBoxEntry (T : ∀ i,ThermalTransfer (G i)) (p₀ : I→ℕ)
    (a : I→ℝ) (R m : ℝ) (l : Filter I) : Prop :=
  ∀ᶠ i in l,0<p₀ i ∧ a i*(p₀ i:ℝ)≤R ∧ (T i).defect (p₀ i)≤Real.exp (-2*m*R)

omit [l.NeBot] in
theorem uniformPhysicalBoxEntry_purity (T : ∀ i,ThermalTransfer (G i)) (p₀ p : I→ℕ)
    {a : I→ℝ} (ha : ∀ i,0<a i) {R m : ℝ} (hR : 0<R) (hm : 0<m)
    (hentry : UniformPhysicalBoxEntry T p₀ a R m l)
    (hP : Tendsto (fun i=>a i*p i) l atTop) :
    ∀ᶠ i in l,(T i).defect (p i)≤Real.exp (-m*(a i*p i)) := by
  have hLarge : ∀ᶠ i in l,max R (Real.log 3/m)≤a i*p i :=
    (tendsto_atTop.1 hP) _
  filter_upwards [hentry,hLarge] with i he hi
  have hle : p₀ i≤p i := by
    exact_mod_cast (le_of_mul_le_mul_left (he.2.1.trans ((le_max_left _ _).trans hi)) (ha i))
  have H := thermalEntry_extend_period (T i) (ha i) hR hm he.1 he.2.1 he.2.2 (p i-p₀ i)
  rw [Nat.add_sub_of_le hle] at H
  apply H.trans
  have he' : (3:ℝ)≤Real.exp (m*(a i*p i)) := by
    rw [←Real.exp_log (show (0:ℝ)<3 by norm_num)]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hm).1 ((le_max_right _ _).trans hi)
    linarith
  calc
    3*Real.exp (-2*m*(a i*p i))≤Real.exp (m*(a i*p i))*Real.exp (-2*m*(a i*p i)) :=
      mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add];congr 1;ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Native continuum spectral gap from a true finite-box purity
entry, the long-period covariance limit on dense actual states,
and the vanishing thermal fourth-moment remainder. -/
theorem physical_gap_of_uniform_box_entry
    (U : ℝ≥0 → H →L[ℂ] H) (hU₀ : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = U s * U t) (hpos : ∀ t, (U t).IsPositive)
    (Ω : H) (hunit : ‖Ω‖ = 1) (hinv : ∀ t, U t Ω = Ω)
    (q : J → H) (hq : DenseRange q)
    (T : ∀ i,ThermalTransfer (G i)) (p₀ p : I→ℕ) (w : I→J→ℕ)
    (A : ∀ i,J→(G i→L[ℂ]G i)) {a : I→ℝ} (ha : ∀ i,0<a i)
    (ha₀ : Tendsto a l (𝓝 0)) (hP : Tendsto (fun i=>a i*p i) l atTop)
    (hw : ∀ j,∃ B:ℝ,∀ᶠ i in l,a i*w i j≤B)
    {R m : ℝ} (hR : 0<R) (hm : 0<m)
    (hentry : UniformPhysicalBoxEntry T p₀ a R m l)
    (hD : ∀ j,Tendsto (fun i=>(T i).defect (p i)*(T i).fourth (p i) (w i j) (A i j)) l (𝓝 0))
    (hconv : ∀ j (t : ℝ≥0),Tendsto (fun i=>(T i).covariance (p i) (w i j) ⌊(t:ℝ)/a i⌋₊ (A i j))
      l (𝓝 (connected U Ω (q j) t))) (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (U u) Ω)⊆Icc 0 (Real.exp (-m*(u:ℝ))) :=
  ThermalTransfer.physical_gap_of_purity U hU₀ hadd hpos Ω hunit hinv q hq T p w A ha ha₀ hP hw
    hm (uniformPhysicalBoxEntry_purity T p₀ p ha hR hm hentry hP) hD hconv u

end Scale
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
