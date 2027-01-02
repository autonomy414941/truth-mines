/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteEvenPeriodicDoubleRadialHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteLocalRadialHolder
import Mathlib.Tactic

/-! # Local quantitative finite double radial extension

Symmetrizing the genuine bounded Hölder representative in both
coordinates and composing with the fixed smooth arcsine-sine
map gives an actual even-even periodic function. Recovering it
on the two small radial coordinates preserves order and exponent.
The constants are independent of the admitted radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped NNReal ContDiff Topology BoundedContinuousFunction
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {X Y:Type*}[NormedAddCommGroup X][InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X][Nontrivial X]
  [NormedAddCommGroup Y][InnerProductSpace ℝ Y][FiniteDimensional ℝ Y][Nontrivial Y]

/-- A genuinely both-even local representative in the product
plane lifts through both axes, quantitatively at the same
finite order and exponent. -/
theorem exists_finiteLocal_doubleRadial_bound (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α≤1):
    ∃C≥0,∀(U:BoundedHolder (ℝ×ℝ) ℝ m α)(r:ℝ), 0 < r → r ≤ 1/4 →
      (∀x y, |x| ≤ r → |y| ≤ r → U (-x,y)=U (x,y))→
      (∀x y, |x| ≤ r → |y| ≤ r → U (x,-y)=U (x,y))→
      ∃V:BoundedHolder (X×Y) ℝ m α,
        EqOn V (doubleRadial (U:ℝ×ℝ→ℝ)) {z:X×Y|‖z.1‖≤r∧‖z.2‖≤r}∧‖V‖≤C*‖U‖:=by
  obtain ⟨ψ,hψ,hodd,hψeq⟩:=exists_odd_arcsin_cutoff
  let φ:ℝ×ℝ→ℝ×ℝ:=fun z=>(ψ (Real.sin z.1),ψ (Real.sin z.2))
  have hφ:ContDiff ℝ ∞ φ:=
    (hψ.comp (Real.contDiff_sin.comp contDiff_fst)).prodMk
      (hψ.comp (Real.contDiff_sin.comp contDiff_snd))
  have hφx(x y:ℝ):φ (x+2*Real.pi,y)=φ (x,y):=by simp [φ,Real.sin_add_two_pi]
  have hφy(x y:ℝ):φ (x,y+2*Real.pi)=φ (x,y):=by simp [φ,Real.sin_add_two_pi]
  obtain ⟨A,hA,hComp⟩:=exists_biperiodic_comp_bound φ hφ hφx hφy m α hα₁
  obtain ⟨B,hB,hLift⟩:=exists_finiteEvenPeriodic_doubleRadial_bound (X:=X) (Y:=Y) m α hα hα₁
  refine ⟨2*A*B,by positivity,?_⟩
  intro U r _hr hr' hx hyy
  let R: (ℝ×ℝ)→L[ℝ](ℝ×ℝ):=reflectLastCLM
  let R2:=reflectFirstCLM.comp R
  have hR:‖R‖≤1:=reflectLastCLM_norm_le
  have hR2:‖R2‖≤1:=(ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul reflectFirstCLM_norm_le hR (norm_nonneg _) zero_le_one).trans_eq (by norm_num))
  let Ux:=BoundedHolder.affineHolder reflectFirstCLM 0 reflectFirstCLM_norm_le hα₁ U
  let Uy:=BoundedHolder.affineHolder R 0 hR hα₁ U
  let Uxy:=BoundedHolder.affineHolder R2 0 hR2 hα₁ U
  let E:BoundedHolder (ℝ×ℝ) ℝ m α:=(1/4:ℝ)•(U+Ux+Uy+Uxy)
  have hE(z:ℝ×ℝ):E z=(U z+U (-z.1,z.2)+U (z.1,-z.2)+U (-z.1,-z.2))/4:=by
    simp [E,Ux,Uy,Uxy,R,R2,reflectFirstCLM_apply,reflectLastCLM_apply,
      BoundedHolder.add_apply,BoundedHolder.smul_apply]
    ring
  have hEx(x y:ℝ):E (-x,y)=E (x,y):=by
    rw [hE,hE]
    simp only [neg_neg]
    ring
  have hEy(x y:ℝ):E (x,-y)=E (x,y):=by
    rw [hE,hE]
    simp only [neg_neg]
    ring
  have hEeq(x y:ℝ)(h1:|x|≤r)(h2:|y|≤r):E (x,y)=U (x,y):=by
    rw [hE,hx x y h1 h2,hx x (-y) h1 (by rwa [abs_neg]),hyy x y h1 h2]
    ring
  have hEbound:‖E‖≤2*‖U‖:=by
    change ‖(1/4:ℝ)•(U+Ux+Uy+Uxy)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/4:ℝ))]
    have h0:=BoundedHolder.norm_affineHolder_le reflectFirstCLM 0 reflectFirstCLM_norm_le hα₁ U
    have h1:=BoundedHolder.norm_affineHolder_le R 0 hR hα₁ U
    have h2:=BoundedHolder.norm_affineHolder_le R2 0 hR2 hα₁ U
    change ‖Ux‖≤2*‖U‖ at h0
    change ‖Uy‖≤2*‖U‖ at h1
    change ‖Uxy‖≤2*‖U‖ at h2
    linarith [norm_add_le U Ux,norm_add_le (U+Ux) Uy,norm_add_le (U+Ux+Uy) Uxy,norm_nonneg U]
  obtain ⟨P,hP,hPbound⟩:=hComp E
  have hPeq(z:ℝ×ℝ):P z=E (φ z):=congrFun hP z
  have hPper:P∈evenPeriodicSubmodule2 m α (2*Real.pi):=by
    apply (mem_evenPeriodicSubmodule2_iff _ _).2
    refine ⟨?_,?_,?_,?_⟩
    · intro x y;rw [hPeq,hPeq,hφx]
    · intro x y;rw [hPeq,hPeq,hφy]
    · intro x y
      rw [hPeq,hPeq]
      change E (ψ (Real.sin (-x)),ψ (Real.sin y))=E (ψ (Real.sin x),ψ (Real.sin y))
      rw [Real.sin_neg,hodd,hEx]
    · intro x y
      rw [hPeq,hPeq]
      change E (ψ (Real.sin x),ψ (Real.sin (-y)))=E (ψ (Real.sin x),ψ (Real.sin y))
      rw [Real.sin_neg,hodd,hEy]
  let p:EvenPeriodic2 m α:=⟨P,hPper⟩
  obtain ⟨V,hV,hVbound⟩:=hLift p
  refine ⟨V,?_,?_⟩
  · intro z hz
    change ‖z.1‖≤r∧‖z.2‖≤r at hz
    have h1:|‖z.1‖|≤r:=by rw [abs_of_nonneg (norm_nonneg _)];exact hz.1
    have h2:|‖z.2‖|≤r:=by rw [abs_of_nonneg (norm_nonneg _)];exact hz.2
    change V z=U (‖z.1‖,‖z.2‖)
    rw [congrFun hV]
    change P (‖z.1‖,‖z.2‖)=_
    rw [hPeq]
    change E (ψ (Real.sin ‖z.1‖),ψ (Real.sin ‖z.2‖))=_
    rw [odd_arcsin_sin_local hψeq (h1.trans hr'),odd_arcsin_sin_local hψeq (h2.trans hr'),hEeq _ _ h1 h2]
  · calc
      ‖V‖≤B*‖p‖:=hVbound
      _≤B*(A*‖E‖):=mul_le_mul_of_nonneg_left hPbound hB
      _≤B*(A*(2*‖U‖)):=by gcongr
      _=_:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
