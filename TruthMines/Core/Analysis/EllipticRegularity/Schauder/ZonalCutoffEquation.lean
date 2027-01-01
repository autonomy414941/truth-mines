/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalCutoffs
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.CutoffCommutator

/-! # Localized true elliptic equation with the exact lower-order error -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

open Set Filter InnerProductSpace
open scoped NNReal ContDiff Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}

local notation "P" => AngularAmbient i j

private def cutoffCommSumCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι→E) (hα : α≤1) {q χ : E→ℝ}
    (hq : ContDiff ℝ ∞ q) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    BoundedHolder E ℝ (m+1) α →L[ℝ] BoundedHolder E ℝ m α :=
  ∑ s, cutoffCommCLM hα (b s) hq hχ hc

private theorem cutoffCommSumCLM_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι→E) (hα : α≤1) {q χ : E→ℝ}
    (hq : ContDiff ℝ ∞ q) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (w : BoundedHolder E ℝ (m+1) α) (z : E) :
    cutoffCommSumCLM b hα hq hχ hc w z=∑ s,cutoffCommCLM hα (b s) hq hχ hc w z := by
  rw [cutoffCommSumCLM,sum_apply]
  change BoundedHolder.evalCLM z (∑ s,cutoffCommCLM hα (b s) hq hχ hc w)=_
  rw [map_sum]
  rfl

private def holderMapAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : BoundedHolder E ℝ (m+1) α →L[ℝ] BoundedHolder E ℝ m α) :
    BoundedHolder E ℝ (m+1) α →L[ℝ] BoundedHolder E ℝ m α := f+g

private theorem holderMapAdd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : BoundedHolder E ℝ (m+1) α →L[ℝ] BoundedHolder E ℝ m α)
    (w : BoundedHolder E ℝ (m+1) α) (z : E) :
    holderMapAdd f g w z=f w z+g w z := by
  rw [holderMapAdd,add_apply,BoundedHolder.add_apply]

/-- The actual compactly-supported order-one commutator for the two
ambient partial Laplacians. -/
@[no_expose] def angularCommCLM (hα : α≤1) (k : ℝ) {χ : P→ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    BoundedHolder P ℝ (m+1) α →L[ℝ] BoundedHolder P ℝ m α :=
  holderMapAdd (E:=P) (m:=m) (α:=α)
    (cutoffCommSumCLM (m:=m) (angularLeftBasis i j) hα (radialQX_smooth k) hχ hc)
    (cutoffCommSumCLM (m:=m) (angularRightBasis i j) hα radialQY_smooth hχ hc)

private theorem angularCommCLM_value (hα : α≤1) (k : ℝ) {χ : P→ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (w : BoundedHolder P ℝ (m+1) α) (z : P) :
    angularCommCLM hα k hχ hc w z =
      (∑ s,cutoffCommCLM hα (angularLeftBasis i j s) (radialQX_smooth k) hχ hc w z)+
      (∑ s,cutoffCommCLM hα (angularRightBasis i j s) radialQY_smooth hχ hc w z) := by
  rw [angularCommCLM,holderMapAdd_apply,cutoffCommSumCLM_value,cutoffCommSumCLM_value]

private theorem angularComm_identity (hα : α≤1) (k : ℝ) {χ U : P→ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (w₀ : BoundedHolder P ℝ (m+1) α)
    (hU : ∀ z∈tsupport χ,ContDiffAt ℝ 2 U z)
    (hw₀ : ∀ z∈tsupport χ,(w₀ : P→ℝ)=ᶠ[𝓝 z] U) (z : P) :
    radialQX k z*angularLapX (χ*U) z+radialQY z*angularLapY (χ*U) z =
      χ z*(radialQX k z*angularLapX U z+radialQY z*angularLapY U z)+
        angularCommCLM hα k hχ hc w₀ z := by
  rw [angularCommCLM_value]
  simp only [angularLapX,angularLapY,Finset.mul_sum,mul_add]
  have hx := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s (_ : s∈Finset.univ) => cutoffComm_identity (m:=m) hα (angularLeftBasis i j s)
      (radialQX_smooth k) hχ hc w₀ hU hw₀ z)
  have hy := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s (_ : s∈Finset.univ) => cutoffComm_identity (m:=m) hα (angularRightBasis i j s)
      radialQY_smooth hχ hc w₀ hU hw₀ z)
  rw [Finset.sum_add_distrib] at hx hy
  unfold secondAlong at hx hy
  rw [hx,hy]
  ring

private theorem angularLapX_zero_of_germ {f : P→ℝ} {z : P} (h : f=ᶠ[𝓝 z] 0) : angularLapX f z=0 := by
  rw [angularLapX,(h.iteratedFDeriv ℝ 2).eq_of_nhds]
  simp

private theorem angularLapY_zero_of_germ {f : P→ℝ} {z : P} (h : f=ᶠ[𝓝 z] 0) : angularLapY f z=0 := by
  rw [angularLapY,(h.iteratedFDeriv ℝ 2).eq_of_nhds]
  simp

theorem sumLapCLM_X_value (u : BoundedHolder P ℝ (m+2) α) (z : P) :
    sumLapCLM (angularLeftBasis i j) u z=angularLapX u z := by
  rw [sumLapCLM_apply,angularLapX]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  funext a
  fin_cases a <;> rfl

theorem sumLapCLM_Y_value (u : BoundedHolder P ℝ (m+2) α) (z : P) :
    sumLapCLM (angularRightBasis i j) u z=angularLapY u z := by
  rw [sumLapCLM_apply,angularLapY]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  funext a
  fin_cases a <;> rfl

/-- The complete localized equation. Small coefficient errors multiply
the true order-two terms; every cutoff derivative is contained in the
order-one map. This is an equality in the actual Hölder space. -/
theorem radial_cutoff_equation (hα₁ : α≤1) {k ν δ : ℝ}
    (U G : P→ℝ)
    {χ χ₀ : P→ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ⊆thinProduct k δ) (hone₀ : ∀ z∈tsupport χ,χ₀=ᶠ[𝓝 z] fun _=>1)
    (hU : ∀ z∈tsupport χ,ContDiffAt ℝ 2 U z)
    (heq : ∀ z∈tsupport χ,ambientAngular k ν U z=G z)
    (a b : BoundedHolder P ℝ m α)
    (hab : ∀ z∈thinProduct k δ,a z=1-radialQX k z ∧ b z=1-radialQY z)
    (w : BoundedHolder P ℝ (m+2) α) (w₀ : BoundedHolder P ℝ (m+1) α)
    (F : BoundedHolder P ℝ m α)
    (hw : (w : P→ℝ)=fun z=>χ z*U z)
    (hw₀ : (w₀ : P→ℝ)=fun z=>χ₀ z*U z)
    (hF : (F : P→ℝ)=fun z=>χ z*G z) :
    shiftedLaplaceCLM 1 hα₁ w=(1-ν) • w.lowerHolder (by omega : m≤m+2) hα₁-
      F-angularCommCLM hα₁ k hχ hc w₀-
      BoundedHolder.mulHolder hα₁ a (sumLapCLM (angularLeftBasis i j) w)-
      BoundedHolder.mulHolder hα₁ b (sumLapCLM (angularRightBasis i j) w) := by
  have hW₀ (z : P) (hz : z∈tsupport χ) : (w₀ : P→ℝ)=ᶠ[𝓝 z] U := by
    rw [hw₀]
    filter_upwards [hone₀ z hz] with x hx
    simp [hx]
  apply BoundedHolder.ext
  intro z
  have hc' := angularComm_identity hα₁ k hχ hc w₀ hU hW₀ z
  have hw' : (w : P→ℝ)=χ*U := hw
  rw [←hw'] at hc'
  have hF' : χ z*ambientAngular k ν U z=F z := by
    by_cases hz : z∈tsupport χ
    · rw [heq z hz,congrFun hF z]
    · have hzero := image_eq_zero_of_notMem_tsupport hz
      rw [congrFun hF z,hzero,zero_mul,zero_mul]
  have hwz : w z=χ z*U z := congrFun hw z
  have hQ : radialQX k z*angularLapX w z+radialQY z*angularLapY w z =
      F z+ν*w z+angularCommCLM hα₁ k hχ hc w₀ z := by
    simp only [ambientAngular,radialQX,radialQY] at hF' hc' ⊢
    rw [hwz]
    linarith [show χ z*(k^2*‖z.fst‖^2*angularLapX U z+‖z.snd‖^2*angularLapY U z-ν*U z)=
      χ z*(k^2*‖z.fst‖^2*angularLapX U z+‖z.snd‖^2*angularLapY U z)-ν*(χ z*U z) by ring]
  have ha : (1-radialQX k z)*angularLapX w z=a z*angularLapX w z := by
    by_cases hz : z∈tsupport χ
    · rw [(hab z (hs hz)).1]
    · have hw0 : (w : P→ℝ)=ᶠ[𝓝 z] 0 := by
        rw [hw]
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        simp [hy]
      rw [angularLapX_zero_of_germ hw0,mul_zero,mul_zero]
  have hb : (1-radialQY z)*angularLapY w z=b z*angularLapY w z := by
    by_cases hz : z∈tsupport χ
    · rw [(hab z (hs hz)).2]
    · have hw0 : (w : P→ℝ)=ᶠ[𝓝 z] 0 := by
        rw [hw]
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
        simp [hy]
      rw [angularLapY_zero_of_germ hw0,mul_zero,mul_zero]
  rw [shiftedLaplaceCLM_apply,angularLap_sum]
  change _ = BoundedHolder.evalCLM z ((1-ν) • w.lowerHolder (by omega : m≤m+2) hα₁-
      F-angularCommCLM hα₁ k hχ hc w₀-
      BoundedHolder.mulHolder hα₁ a (sumLapCLM (angularLeftBasis i j) w)-
      BoundedHolder.mulHolder hα₁ b (sumLapCLM (angularRightBasis i j) w))
  simp only [map_sub,map_smul,BoundedHolder.evalCLM_apply,BoundedHolder.coe_lowerHolder,
    BoundedHolder.mulHolder_apply,sumLapCLM_X_value,sumLapCLM_Y_value,smul_eq_mul]
  linarith [show (1-radialQX k z)*angularLapX w z=angularLapX w z-radialQX k z*angularLapX w z by ring,
    show (1-radialQY z)*angularLapY w z=angularLapY w z-radialQY z*angularLapY w z by ring,
    show (1-ν)*w z=w z-ν*w z by ring]

/-- The complete localized equation. Small coefficient errors multiply
the true order-two terms; every cutoff derivative is contained in the
order-one map. This is an equality in the actual Hölder space. -/
theorem zonal_cutoff_equation (hα : 0<α) (hα₁ : α≤1) {k ν δ : ℝ} (hδ : δ<1)
    (u : EvenPeriodic2 (m+2) α) (hu : IsCosinePolynomial (u : ℝ × ℝ→ℝ))
    {χ χ₀ : P→ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ⊆thinProduct k δ) (hone₀ : ∀ z∈tsupport χ,χ₀=ᶠ[𝓝 z] fun _=>1)
    (a b : BoundedHolder P ℝ m α)
    (hab : ∀ z∈thinProduct k δ,a z=1-radialQX k z ∧ b z=1-radialQY z)
    (w : BoundedHolder P ℝ (m+2) α) (w₀ : BoundedHolder P ℝ (m+1) α)
    (F : BoundedHolder P ℝ m α)
    (hw : (w : P→ℝ)=fun z=>χ z*zonalLift u z)
    (hw₀ : (w₀ : P→ℝ)=fun z=>χ₀ z*zonalLift u z)
    (hF : (F : P→ℝ)=fun z=>χ z*zonalLift (weightedAngularOperator hα hα₁ i j k ν u) z) :
    shiftedLaplaceCLM 1 hα₁ w=(1-ν) • w.lowerHolder (by omega : m≤m+2) hα₁-
      F-angularCommCLM hα₁ k hχ hc w₀-
      BoundedHolder.mulHolder hα₁ a (sumLapCLM (angularLeftBasis i j) w)-
      BoundedHolder.mulHolder hα₁ b (sumLapCLM (angularRightBasis i j) w) := by
  apply radial_cutoff_equation hα₁ (zonalLift u) (zonalLift (weightedAngularOperator hα hα₁ i j k ν u))
    hχ hc hs hone₀ ?_ ?_ a b hab w w₀ F hw hw₀ hF
  · intro z hz
    have h := thinProduct_nonzero hδ (hs hz)
    exact (hu.zonal_smooth h.1 h.2).of_le (by simp)
  · intro z hz
    have h := thinProduct_nonzero hδ (hs hz)
    exact (zonalLift_operator (i:=i) (j:=j) hα hα₁ k ν u hu).2 z h.1 h.2

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
