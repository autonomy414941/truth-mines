/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPotentialDensityMoments
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPotentialDensityMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Conditional weighted polar tail integrability

The genuine full-window potential moment already carries the first
density moment to the required power. Its stipulated exponential decay
therefore leaves a summable geometric factor after the actual inverse
radius weight. No physical coordinate transformation or derivation of
the stipulated density decay is part of this theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem polar_tail_of_unit_geometric {T A r : ℝ} (hA : 0≤A)
    (hr : 0≤r) (hr' : r<1) (F : OrbitPlane→ℝ) (hF : Measurable F)
    (hF0 : ∀ q, 0≤F q)
    (hunit : ∀ j : ℕ, let U := Icc (T+j) (T+j+1) ×ˢ Icc 0 (Real.pi/2)
      IntegrableOn F U ∧ (∫q in U,F q)≤A*r^j) :
    let D := Ici T ×ˢ Icc 0 (Real.pi/2)
    IntegrableOn F D ∧ (∫q in D,F q)≤A*(1-r)⁻¹ := by
  intro D
  let U (j : ℕ) : Set OrbitPlane := Icc (T+j) (T+j+1) ×ˢ Icc 0 (Real.pi/2)
  have hcover : D⊆⋃j,U j := by
    intro q hq
    let j := ⌊q.1-T⌋₊
    have h1 := Nat.floor_le (sub_nonneg.mpr hq.1)
    have h2 := Nat.lt_floor_add_one (q.1-T)
    apply mem_iUnion.mpr
    refine ⟨j,⟨⟨?_,?_⟩,hq.2⟩⟩
    · dsimp [j]; linarith
    · dsimp [j]; linarith
  have hlin (j : ℕ) : (∫⁻q in U j,ENNReal.ofReal (F q))≤ENNReal.ofReal (A*r^j) := by
    obtain ⟨hi,hb⟩ := hunit j
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsum : Summable (fun j : ℕ=>A*r^j) :=
    (summable_geometric_of_lt_one hr hr').mul_left A
  have hb : (∫⁻q in D,ENNReal.ofReal (F q))≤ENNReal.ofReal (A*(1-r)⁻¹) := by
    calc
      _≤∫⁻q in ⋃j,U j,ENNReal.ofReal (F q):=
        lintegral_mono' (Measure.restrict_mono_set volume hcover) le_rfl
      _≤∑'j,∫⁻q in U j,ENNReal.ofReal (F q):=lintegral_iUnion_le U _
      _≤∑'j : ℕ,ENNReal.ofReal (A*r^j):=ENNReal.tsum_le_tsum hlin
      _=_:=by
        rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hsum,
          tsum_mul_left,tsum_geometric_of_lt_one hr hr']
  have hI : IntegrableOn F D := by
    refine ⟨hF.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hF0 _)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hF0)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)))).mp hb

/-- Conditional summability of the actual weighted conformal cube on
the entire late raw corner cylinder, uniformly for the admissible
class with the stipulated first-density exponential ceiling. -/
theorem nativeCorner_weighted_polar_tail_bound {Λ r0 δ B d Mmax C_D Tstar : ℝ}
    (hΛ : 0<Λ) (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ)
    (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax)
    (hCD : 0≤C_D) (left north : Bool) :
    ∃ Tmin≥max 2 Tstar, ∃ C≥0, ∀ (S : Space) (T : GlobalTwist S),
      S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      (∀t≥Tstar, nativeCornerDensityMoment S T left north r0 t≤C_D*Real.exp (-t)) →
      let F := fun p:OrbitPlane=>(logCornerRadius r0 p)⁻¹*Real.exp (3*logCornerSigma S left north r0 p)
      let D := Ici Tmin ×ˢ Icc 0 (Real.pi/2)
      IntegrableOn F D volume ∧ (∫p in D,F p)≤C := by
  obtain ⟨t0,ht0,N,hN,H0⟩:=nativeCorner_fullwindow_potential_moment_le_densityMoment
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (p:=3/2) (by norm_num) left north
  obtain ⟨t1,_,c,hc,_,_,_,_,H1⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let Tmin := max Tstar (max t0 t1)
  let Aq := (2*Λ)^(3/2:ℝ)
  have hAq : 0<Aq := by dsimp [Aq]; positivity
  let A := r0⁻¹*Aq⁻¹*N*C_D^(3/2:ℝ)*Real.exp (1/4-Tmin/2)
  have hA : 0≤A := by dsimp [A]; positivity
  let r := Real.exp (-(1:ℝ)/2)
  have hr0 : 0≤r := Real.exp_nonneg _
  have hr1 : r<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let C := A*(1-r)⁻¹
  have hC : 0≤C := mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
  refine ⟨Tmin, max_le (ht0.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (le_max_left _ _),C,hC,?_⟩
  intro S T hS hrx hb hM hdecay F D
  let E := fun p:OrbitPlane=>Real.exp (3*logCornerSigma S left north r0 p)
  let G := fun p:OrbitPlane=>|logCornerQ S left north r0 p|^(3/2:ℝ)
  have hE0 (p:OrbitPlane) : 0≤E p := Real.exp_nonneg _
  have hG (p:OrbitPlane) : G p=Aq*E p := by
    dsimp only [G,E,Aq]
    rw [logCornerQ,hS,abs_of_nonneg (by positivity),Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      ←Real.exp_mul]
    congr 2
    ring
  have heq : E=fun p=>Aq⁻¹*G p := by
    funext p
    rw [hG,←mul_assoc,inv_mul_cancel₀ hAq.ne',one_mul]
  have hcE : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul (logCornerSigma_smooth_reflected S left north hr).continuous)
  have hcF : Continuous F :=
    ((logCornerRadius_smooth r0).continuous.inv₀ (fun p=>(logCornerRadius_pos hr p).ne')).mul hcE
  have hF0(p:OrbitPlane):0≤F p :=
    mul_nonneg (inv_nonneg.mpr (logCornerRadius_pos hr p).le) (hE0 p)
  have hunit (j : ℕ) : let U := Icc (Tmin+j) (Tmin+j+1) ×ˢ Icc 0 (Real.pi/2)
      IntegrableOn F U ∧ (∫p in U,F p)≤A*r^j := by
    intro U
    let τ := Tmin+(j:ℝ)+1/2
    have ht0' : t0≤τ := by
      have H : t0≤Tmin := (le_max_left _ _).trans (le_max_right _ _)
      dsimp [τ]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have ht1' : t1≤τ := by
      have H : t1≤Tmin := (le_max_right _ _).trans (le_max_right _ _)
      dsimp [τ]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hτ : Tstar≤τ := by
      have H : Tstar≤Tmin := le_max_left _ _
      dsimp [τ]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have H := H0 S T τ ht0' hS hrx hb hM
    let D0 := nativeCornerDensityMoment S T left north r0 τ
    have hD0 : 0≤D0 := (mul_pos hc (Real.exp_pos _)).le.trans (H1 S T τ ht1' hS hrx hb hM).1
    have hpow : D0^(3/2:ℝ)≤C_D^(3/2:ℝ)*Real.exp (-(3/2)*τ) := by
      calc
        _≤(C_D*Real.exp (-τ))^(3/2:ℝ):=Real.rpow_le_rpow hD0 (hdecay τ hτ) (by norm_num)
        _=_:=by rw [Real.mul_rpow hCD (Real.exp_nonneg _),←Real.exp_mul];congr 2;ring
    have hU : Icc (τ+(-1/2)) (τ+1/2) ×ˢ Icc 0 (Real.pi/2)=U := by
      dsimp [U,τ];congr 1;ring_nf
    have htrans:=potentialMoment_window_transport G τ (-1/2) (1/2)
    rw [hU] at htrans
    have hGi : IntegrableOn G U := htrans.1.mp (by simpa [G,cornerNormalizedPull] using H.1)
    have hGb : (∫p in U,G p)≤N*D0^(3/2:ℝ) := by
      rw [←htrans.2]
      simpa [G,cornerNormalizedPull,D0] using H.2
    have hEi : IntegrableOn E U := by rw [heq];exact hGi.const_mul _
    have hEb : (∫p in U,E p)≤Aq⁻¹*N*(C_D^(3/2:ℝ)*Real.exp (-(3/2)*τ)) := by
      rw [heq,integral_const_mul]
      calc
        _≤Aq⁻¹*(N*D0^(3/2:ℝ)):=mul_le_mul_of_nonneg_left hGb (inv_nonneg.mpr hAq.le)
        _≤Aq⁻¹*(N*(C_D^(3/2:ℝ)*Real.exp (-(3/2)*τ))):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hN) (inv_nonneg.mpr hAq.le)
        _=_:=by ring
    let W := r0⁻¹*Real.exp (Tmin+j+1)
    have hW : 0≤W := by dsimp [W]; positivity
    have hWpoint (p:OrbitPlane) (hp:p∈U) : (logCornerRadius r0 p)⁻¹≤W := by
      have hex : (logCornerRadius r0 p)⁻¹=r0⁻¹*Real.exp p.1 := by
        rw [logCornerRadius,mul_inv_rev,←Real.exp_neg,neg_neg,mul_comm]
      rw [hex]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hp.1.2) (inv_nonneg.mpr hr.le)
    have hFi : IntegrableOn F U := hcF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine ⟨hFi,?_⟩
    calc
      _≤∫p in U,W*E p:=setIntegral_mono_on hFi (hEi.const_mul _) (measurableSet_Icc.prod measurableSet_Icc)
        (fun p hp=>mul_le_mul_of_nonneg_right (hWpoint p hp) (hE0 p))
      _=W*(∫p in U,E p):=integral_const_mul _ _
      _≤W*(Aq⁻¹*N*(C_D^(3/2:ℝ)*Real.exp (-(3/2)*τ))):=mul_le_mul_of_nonneg_left hEb hW
      _=(r0⁻¹*Aq⁻¹*N*C_D^(3/2:ℝ))*
          (Real.exp (Tmin+(j:ℝ)+1)*Real.exp (-(3/2)*τ)):=by dsimp [W];ring
      _=(r0⁻¹*Aq⁻¹*N*C_D^(3/2:ℝ))*(Real.exp (1/4-Tmin/2)*r^j):=by
        congr 1
        dsimp [r,τ]
        rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      _=A*r^j:=by dsimp [A];ring
  exact polar_tail_of_unit_geometric hA hr0 hr1 F hcF.measurable hF0 hunit

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
