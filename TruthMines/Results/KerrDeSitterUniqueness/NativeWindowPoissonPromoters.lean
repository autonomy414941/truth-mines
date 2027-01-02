/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWindowCoupledHolderGain
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRadialPoissonPromotion
import Mathlib.Tactic

/-! Scalar promoter adapters preserving the exact lifted source and
the representative norm estimates on the actual matching ball. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem localWindowPoissonPromoter_of_representatives {m:ℕ}{α:ℝ≥0}{u f:E₂→ℝ}{b C:ℝ}
    (hC:0≤C)
    (H:∀(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      EqOn U u (closedBall 0 b)→EqOn F f (closedBall 0 b)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,EqOn W u (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖)):
    LocalWindowPoissonPromoter m α u f b C:=by
  rintro N M ⟨U,hU,hUn⟩ ⟨F,hF,hFn⟩
  obtain ⟨W,hW,hWn⟩:=H U F hU hF
  exact ⟨W,hW,hWn.trans (mul_le_mul_of_nonneg_left (add_le_add hUn hFn) hC)⟩

theorem exists_localWindow_planar_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b):
    ∃C≥0,∀u f:E₂→ℝ,ContDiff ℝ 2 u→
      (∀x∈ball (0:E₂) (b/2),Δ u x=f x)→LocalWindowPoissonPromoter m α u f b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_planar_poisson_promotion m α hα hα₁ hb
  refine ⟨C,hC,?_⟩
  intro u f hu he
  exact localWindowPoissonPromoter_of_representatives hC (fun U F hU hF=>H u f U F hU hF hu he)

theorem exists_localWindow_lift22_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift22 p)→
      (∀x∈ball (0:Euclidean 4) (b/2),Δ (lift22 p) x=lift22 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift22_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H p f U F hp hf hU (hF.trans hg.symm) hs he)

theorem exists_localWindow_lift6_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift6 p)→
      (∀x∈ball (0:Euclidean 6) (b/2),Δ (lift6 p) x=lift6 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift6_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H p f U F hp hf hU (hF.trans hg.symm) hs he)

theorem exists_localWindow_lift26_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift26 p)→
      (∀x∈ball (0:Euclidean 8) (b/2),Δ (lift26 p) x=lift26 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift26_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H p f U F hp hf hU (hF.trans hg.symm) hs he)

theorem exists_localWindow_lift3_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowSingleEvenOn p 0 b→UnitWindowSingleEvenOn f 0 b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift3 p)→
      (∀x∈ball (0:Euclidean 3) (b/2),Δ (lift3 p) x=lift3 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift3_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext j;fin_cases j <;> rfl
  have hP:(fun w:OrbitPlane=>p (w.1,0+w.2))=p:=by funext w;cases w;simp
  have hF:(fun w:OrbitPlane=>f (w.1,0+w.2))=f:=by funext w;cases w;simp
  have H0:=H 0 p f
  rw [hzero,hP,hF] at H0
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H0 U F hp hf hU (hF.trans hg.symm) hs he)

theorem exists_localWindow_lift4_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowSingleEvenOn p 0 b→UnitWindowSingleEvenOn f 0 b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift4 p)→
      (∀x∈ball (0:Euclidean 4) (b/2),Δ (lift4 p) x=lift4 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift4_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext j;fin_cases j <;> rfl
  have hP:(fun w:OrbitPlane=>p (w.1,0+w.2))=p:=by funext w;cases w;simp
  have hF:(fun w:OrbitPlane=>f (w.1,0+w.2))=f:=by funext w;cases w;simp
  have H0:=H 0 p f
  rw [hzero,hP,hF] at H0
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H0 U F hp hf hU (hF.trans hg.symm) hs he)

theorem exists_localWindow_lift61_promoter (m:ℕ){α:ℝ≥0}(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(g:E₂→ℝ),
      UnitWindowSingleEvenOn p 0 b→UnitWindowSingleEvenOn f 0 b→
      EqOn (f∘euclideanPlane) g (closedBall 0 b)→ContDiff ℝ 2 (lift61 p)→
      (∀x∈ball (0:Euclidean 7) (b/2),Δ (lift61 p) x=lift61 f x)→
      LocalWindowPoissonPromoter m α (p∘euclideanPlane) g b C:=by
  obtain ⟨C,hC,H⟩:=exists_finiteLocal_lift61_poisson_promotion m α hα hα₁ hb hbc
  refine ⟨C,hC,?_⟩
  intro p f g hp hf hg hs he
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext j;fin_cases j <;> rfl
  have hP:(fun w:OrbitPlane=>p (w.1,0+w.2))=p:=by funext w;cases w;simp
  have hF:(fun w:OrbitPlane=>f (w.1,0+w.2))=f:=by funext w;cases w;simp
  have H0:=H 0 p f
  rw [hzero,hP,hF] at H0
  exact localWindowPoissonPromoter_of_representatives hC
    (fun U F hU hF=>H0 U F hp hf hU (hF.trans hg.symm) hs he)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
