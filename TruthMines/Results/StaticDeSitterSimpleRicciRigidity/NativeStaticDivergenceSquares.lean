/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticFrameDivergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The all-Schwarzschild–de Sitter-saturating sum of squares

The final scalar combination of the actual moving-frame equations
and actual weighted divergences. The auxiliary fourth component is
retained in the squared norm. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U)

private theorem ell_md (hU : IsOpen U) {p : M} (hp : p ∈ U) (i : Fin 3) :
    MDifferentiableAt I3 𝓘(ℝ,ℝ) (F.ell i) p :=
  ((F.ell_smooth hU i p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)

private theorem ell_directional_sum (hU : IsOpen U) {p : M} (hp : p ∈ U) (i : Fin 3) :
    F.directional i (F.ell 0) p + F.directional i (F.ell 1) p +
      F.directional i (F.ell 2) p = 0 := by
  have he : F.ell 0 + F.ell 1 + F.ell 2 =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have hh := F.ell_sum hq
    simpa only [Fin.sum_univ_three, Pi.add_apply] using hh
  have hd : mvfderiv I3 (F.ell 0 + F.ell 1 + F.ell 2) p = 0 := by
    rw [show mvfderiv I3 (F.ell 0 + F.ell 1 + F.ell 2) p =
      mvfderiv I3 (fun _ => 0) p from he.mfderiv_eq, mvfderiv_const]
  rw [mvfderiv_add (F.ell_md hU hp 0 |>.add (F.ell_md hU hp 1)) (F.ell_md hU hp 2),
    mvfderiv_add (F.ell_md hU hp 0) (F.ell_md hU hp 1)] at hd
  have h := congrArg (fun L : TangentSpace I3 p →L[ℝ] ℝ => L (F.e i p)) hd
  simpa only [add_apply, zero_apply, directional] using h

/-- The spatial components of EZ2's first-order auxiliary vector relations. -/
theorem ell_xi_relations (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (i : Fin 3) :
    F.directional i (F.ell 0) p =
      (F.ell 0 p - F.ell 1 p) * F.xi 2 i p + (F.ell 0 p - F.ell 2 p) * F.xi 1 i p ∧
    F.directional i (F.ell 1) p =
      (F.ell 1 p - F.ell 0 p) * F.xi 2 i p + (F.ell 1 p - F.ell 2 p) * F.xi 0 i p ∧
    F.directional i (F.ell 2) p =
      (F.ell 2 p - F.ell 0 p) * F.xi 1 i p + (F.ell 2 p - F.ell 1 p) * F.xi 0 i p := by
  fin_cases i
  · have h₁ := F.eigenvalue_directional hU hp hV (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    have h₂ := F.eigenvalue_directional hU hp hV (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide)
    have hs := F.ell_directional_sum hU hp 0
    simp [xi]
    exact ⟨by linear_combination hs - h₁ - h₂, by linear_combination h₁, by linear_combination h₂⟩
  · have h₀ := F.eigenvalue_directional hU hp hV (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)
    have h₂ := F.eigenvalue_directional hU hp hV (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)
    have hs := F.ell_directional_sum hU hp 1
    simp [xi]
    exact ⟨by linear_combination h₀, by linear_combination hs - h₀ - h₂, by linear_combination h₂⟩
  · have h₀ := F.eigenvalue_directional hU hp hV (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)
    have h₁ := F.eigenvalue_directional hU hp hV (i := 2) (j := 1) (k := 0)
      (by decide) (by decide) (by decide)
    have hs := F.ell_directional_sum hU hp 2
    simp [xi]
    exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination hs - h₀ - h₁⟩

/-- The auxiliary fourth-coordinate relations vanish, by the undivided
off-diagonal Cotton equations. -/
theorem ell_xiExtra_relations (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) :
    (F.ell 0 p - F.ell 1 p) * F.xiExtra 2 p +
      (F.ell 0 p - F.ell 2 p) * F.xiExtra 1 p = 0 ∧
    (F.ell 1 p - F.ell 0 p) * F.xiExtra 2 p +
      (F.ell 1 p - F.ell 2 p) * F.xiExtra 0 p = 0 ∧
    (F.ell 2 p - F.ell 0 p) * F.xiExtra 1 p +
      (F.ell 2 p - F.ell 1 p) * F.xiExtra 0 p = 0 := by
  have h₁ := F.offDiagonal_Cotton hU hp hV (i:=0) (j:=1) (k:=2)
    (by decide) (by decide) (by decide)
  have h₂ := F.offDiagonal_Cotton hU hp hV (i:=2) (j:=0) (k:=1)
    (by decide) (by decide) (by decide)
  rw [F.connection_skew hU hp 0 2 1] at h₂
  simp [xiExtra]
  exact ⟨by linear_combination h₂ + h₁, by linear_combination -h₂, by linear_combination -h₁⟩

def gapWeight : M → ℝ := fun p => (F.ell 0 p) ^ (-(1/3 : ℝ))

def xiGap : Fin 3 → M → ℝ := fun i => F.xi 2 i - F.xi 1 i

def xiExtraGap : M → ℝ := F.xiExtra 2 - F.xiExtra 1

def gapFactor : M → ℝ := F.gapWeight * (F.ell 1 - F.ell 2)

def xiCurrent : Fin 3 → M → ℝ := fun i => F.gapFactor * F.xiGap i

def xiGapSquare (p : M) : ℝ :=
  (∑ i, (F.xiGap i p)^2) + (F.xiExtraGap p)^2

private theorem gapWeight_md (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (he : 0 < F.ell 0 p) : MDifferentiableAt I3 𝓘(ℝ,ℝ) F.gapWeight p := by
  have hd := (Real.hasDerivAt_rpow_const (p := -(1/3:ℝ)) (Or.inl he.ne')).differentiableAt
  exact hd.mdifferentiableAt.comp p (F.ell_md hU hp 0)

private theorem gapWeight_rate (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (he : 0 < F.ell 0 p) (i : Fin 3) :
    F.directional i F.gapWeight p =
      -(F.gapWeight p / (3 * F.ell 0 p)) * F.directional i (F.ell 0) p := by
  have hd := Real.hasDerivAt_rpow_const (p := -(1/3:ℝ)) (Or.inl he.ne')
  let f := fun x : ℝ => x ^ (-(1/3:ℝ))
  change mvfderiv I3 (f ∘ F.ell 0) p (F.e i p) = _
  change mfderiv I3 𝓘(ℝ,ℝ) (f ∘ F.ell 0) p (F.e i p) = _
  have hf : HasDerivAt f (-(1/3:ℝ) * (F.ell 0 p) ^ (-(1/3:ℝ) - 1)) (F.ell 0 p) := hd
  rw [mfderiv_comp_apply p hf.differentiableAt.mdifferentiableAt (F.ell_md hU hp 0),
    mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  change F.directional i (F.ell 0) p * (-(1/3:ℝ) * (F.ell 0 p) ^ (-(1/3:ℝ) - 1)) = _
  have hs : (F.ell 0 p) ^ (-(1/3:ℝ) - 1) = F.gapWeight p / F.ell 0 p := by
    unfold gapWeight
    rw [Real.rpow_sub he, Real.rpow_one]
  rw [hs]
  ring

private theorem gapFactor_md (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (he : 0 < F.ell 0 p) : MDifferentiableAt I3 𝓘(ℝ,ℝ) F.gapFactor p :=
  (F.gapWeight_md hU hp he).mul ((F.ell_md hU hp 1).sub (F.ell_md hU hp 2))

private theorem xiGap_md (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (i : Fin 3) : MDifferentiableAt I3 𝓘(ℝ,ℝ) (F.xiGap i) p :=
  (F.xi_mdifferentiableAt hU hp hV.ne' 2 i).sub (F.xi_mdifferentiableAt hU hp hV.ne' 1 i)

theorem xiCurrent_md (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) (i : Fin 3) :
    MDifferentiableAt I3 𝓘(ℝ,ℝ) (F.xiCurrent i) p :=
  (F.gapFactor_md hU hp he).mul (F.xiGap_md hU hp hV i)

/-- Scalar combination used in the source. -/
private theorem gap_coefficient_algebra (x y z a b c : ℝ) (hx : x ≠ 0) (hs : x+y+z=0) :
    ((y-x)*c+(x-z)*b+2*(y-z)*a) -
      (y-z)/(3*x)*((x-y)*c+(x-z)*b) =
    2*(y-z)*a - 2*(x-y)*(x-z)/(3*x)*(c-b) := by
  have hz : z = -x-y := by linarith
  rw [hz]
  field_simp [hx]
  ring

private theorem gapFactor_rate (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) (i : Fin 3) :
    F.directional i F.gapFactor p =
      F.gapWeight p * (2*(F.ell 1 p-F.ell 2 p)*F.xi 0 i p -
        2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiGap i p) := by
  obtain ⟨h₀,h₁,h₂⟩ := F.ell_xi_relations hU hp hV i
  have hsum := F.ell_sum hp
  rw [Fin.sum_univ_three] at hsum
  unfold directional gapFactor
  rw [mvfderiv_mul (F.gapWeight_md hU hp he) ((F.ell_md hU hp 1).sub (F.ell_md hU hp 2)),
    mvfderiv_sub (F.ell_md hU hp 1) (F.ell_md hU hp 2)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply]
  change F.gapWeight p * (F.directional i (F.ell 1) p - F.directional i (F.ell 2) p) +
    (F.ell 1 p-F.ell 2 p)*F.directional i F.gapWeight p = _
  rw [F.gapWeight_rate hU hp he, h₀,h₁,h₂]
  have ha := gap_coefficient_algebra (F.ell 0 p) (F.ell 1 p) (F.ell 2 p)
    (F.xi 0 i p) (F.xi 1 i p) (F.xi 2 i p) he.ne' hsum
  unfold xiGap
  simp only [Pi.sub_apply]
  linear_combination F.gapWeight p * ha

private theorem gapExtra_cancel (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) :
    2*(F.ell 1 p-F.ell 2 p)*F.xiExtra 0 p -
      2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiExtraGap p = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := F.ell_xiExtra_relations hU hp hV
  have hsum := F.ell_sum hp
  rw [Fin.sum_univ_three] at hsum
  have ha := gap_coefficient_algebra (F.ell 0 p) (F.ell 1 p) (F.ell 2 p)
    (F.xiExtra 0 p) (F.xiExtra 1 p) (F.xiExtra 2 p) he.ne' hsum
  unfold xiExtraGap
  simp only [Pi.sub_apply]
  linear_combination -ha + h₁ - h₂ - (F.ell 1 p-F.ell 2 p)/(3*F.ell 0 p)*h₀

theorem xi_weightedDiv_combination (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) :
    F.weightedDiv F.xiCurrent p =
      -F.gapWeight p * (2 * (F.ell 1 p-F.ell 2 p)^2 +
        2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiGapSquare p) := by
  have hsum : F.weightedDiv F.xiCurrent p =
      F.gapFactor p * (F.weightedDiv (F.xi 2) p - F.weightedDiv (F.xi 1) p) +
        ∑ i, F.directional i F.gapFactor p * F.xiGap i p := by
    unfold weightedDiv
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold directional xiCurrent
    rw [mvfderiv_mul (F.gapFactor_md hU hp he) (F.xiGap_md hU hp hV i)]
    unfold xiGap
    rw [mvfderiv_sub (F.xi_mdifferentiableAt hU hp hV.ne' 2 i)
        (F.xi_mdifferentiableAt hU hp hV.ne' 1 i)]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
    ring
  rw [hsum]
  obtain ⟨_,h₁,h₂⟩ := F.xi_weightedDiv hU hp hV
  rw [h₁,h₂]
  have hh : ∑ i, F.directional i F.gapFactor p * F.xiGap i p =
    F.gapWeight p * (2*(F.ell 1 p-F.ell 2 p)*(F.xiDot 0 2 p - F.xiDot 0 1 p) -
      2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiGapSquare p) := by
    simp_rw [F.gapFactor_rate hU hp hV he]
    have hx := F.gapExtra_cancel hU hp hV he
    simp only [xiDot, xiGapSquare, xiGap, xiExtraGap, Pi.sub_apply, Fin.sum_univ_three] at hx ⊢
    linear_combination -(F.gapWeight p * (F.xiExtra 2 p-F.xiExtra 1 p))*hx
  rw [hh]
  unfold gapFactor
  simp only [Pi.mul_apply, Pi.sub_apply, xiDot, Fin.sum_univ_three]
  ring

/-- The actual full squared norm in the source, including its fourth
auxiliary connection component. -/
theorem xiGapSquare_eq (p : M) :
    F.xiGapSquare p = (F.h 0 1 p-F.h 0 2 p)^2 +
      (F.h 1 0 p-F.v 1 p)^2 + (F.h 2 0 p-F.v 2 p)^2 +
      (F.connection 1 0 2 p+F.connection 2 0 1 p)^2 := by
  simp [xiGapSquare, xiGap, xiExtraGap, xi, xiExtra, Fin.sum_univ_three]
  ring

/-- The literal actual native divergence with its definite sign when the
top eigenvalue is positive and simple. This is the X = −3Y convention
in the source, before expressing Y using only the simple eigenline. -/
theorem xi_current_divergence (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (he : 0 < F.ell 0 p) :
    NullOptics.expansion S.cov (S.V • F.frameField F.xiCurrent) p =
      -S.V p * F.gapWeight p * (2 * (F.ell 1 p-F.ell 2 p)^2 +
        2*(F.ell 0 p-F.ell 1 p)*(F.ell 0 p-F.ell 2 p)/(3*F.ell 0 p)*F.xiGapSquare p) := by
  rw [F.weightedDiv_eq_expansion hU hp hV _ (F.xiCurrent_md hU hp hV he),
    F.xi_weightedDiv_combination hU hp hV he]
  ring

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
