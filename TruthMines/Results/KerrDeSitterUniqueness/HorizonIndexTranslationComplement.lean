/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaSector
import Mathlib.Tactic

/-! # Orthogonal complement of the translated horizon displacement

The geometric index bound enters precisely as the exclusion of a
negative two-plane for the genuine weighted pair of Jacobi forms.
Translation supplies a strictly negative vector off the model
family. The additive constant in the harmonic conjugate permits
orthogonal projection onto its nonnegative complement.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def weightedHorizonIndex (S:Space)(D0 Dπ:ℝ→ℝ):ℝ:=
  surfaceGravityProfile S (0,0)*horizonGraphIndex S 0 D0+
    surfaceGravityProfile S (Real.pi,0)*horizonGraphIndex S Real.pi Dπ

def translationIndex (S:Space):ℝ:=
  weightedHorizonIndex S (fun _=>1) (fun _=> -1)

def translationIndexCross (S:Space)(D0 Dπ:ℝ→ℝ):ℝ:=
  surfaceGravityProfile S (0,0)*graphJacobiBilinear S 0 D0 (fun _=>1)+
    surfaceGravityProfile S (Real.pi,0)*graphJacobiBilinear S Real.pi Dπ (fun _=> -1)

/-- At most one negative direction of the true axisymmetric
weighted index form. The two-plane statement includes every smooth
pair of horizon displacement vectors, not only constant tests. -/
def HorizonIndexAtMostOne (S:Space):Prop:=
  ∀ (D0 Dπ E0 Eπ:ℝ→ℝ),
    ContDiff ℝ ∞ D0→ContDiff ℝ ∞ Dπ→ContDiff ℝ ∞ E0→ContDiff ℝ ∞ Eπ→
    ∃ a b:ℝ,(a≠0∨b≠0)∧
      0≤weightedHorizonIndex S (fun y=>a*D0 y+b*E0 y) (fun y=>a*Dπ y+b*Eπ y)

theorem graphIndex_const (S:Space)(x c:ℝ):
    horizonGraphIndex S x (fun _=>c)=c^2*horizonGraphIndex S x (fun _=>1):=by
  rw [graphIndex_constant_test]
  unfold horizonGraphIndex
  simp only [deriv_const,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  unfold graphJacobiPotential
  ring

theorem graphJacobiBilinear_const_right (S:Space)(x c:ℝ)(D:ℝ→ℝ):
    graphJacobiBilinear S x D (fun _=>c)=c*(∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y*D y):=by
  unfold graphJacobiBilinear
  simp only [deriv_const,mul_zero,zero_add]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  ring

theorem translationIndex_neg (S:Space)(hn:¬IsModel S):translationIndex S<0:=by
  obtain ⟨Q⟩:=globalTwist_exists S
  obtain ⟨P⟩:=ricci_to_reducedConformalRouthianPackage S
  have H:¬∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal Q.Y p=0:=by
    intro H
    apply hn
    apply model_of_longitudinal_independence S P
    intro p hp
    rw [package_nativeTwist_dx S P Q hp]
    exact H p hp
  have N:=nativeTranslation_weightedIndex_negative S Q H
  unfold translationIndex weightedHorizonIndex
  rw [graphIndex_const S Real.pi (-1)]
  simpa using N

theorem weightedIndex_translate (S:Space){D0 Dπ:ℝ→ℝ}
    (hs0:ContDiff ℝ ∞ D0)(hsπ:ContDiff ℝ ∞ Dπ)(t:ℝ):
    weightedHorizonIndex S (fun y=>D0 y+t) (fun y=>Dπ y-t)=
      weightedHorizonIndex S D0 Dπ+2*t*translationIndexCross S D0 Dπ+t^2*translationIndex S:=by
  have H0:=graphJacobiIndex_expansion S 0 t hs0 (contDiff_const (c:=(1:ℝ)))
  have Hπ:=graphJacobiIndex_expansion S Real.pi t hsπ (contDiff_const (c:=(-1:ℝ)))
  unfold translationIndex translationIndexCross weightedHorizonIndex
  rw [show (fun y=>D0 y+t)=(fun y=>D0 y+t*(1:ℝ)) by funext y;ring,
    show (fun y=>Dπ y-t)=(fun y=>Dπ y+t*(-1:ℝ)) by funext y;ring]
  rw [H0,Hπ]
  ring

theorem translationCross_shift (S:Space){D0 Dπ:ℝ→ℝ}
    (hs0:ContDiff ℝ ∞ D0)(hsπ:ContDiff ℝ ∞ Dπ)(t:ℝ):
    translationIndexCross S (fun y=>D0 y+t) (fun y=>Dπ y-t)=
      translationIndexCross S D0 Dπ+t*translationIndex S:=by
  have E (x:ℝ)(D:ℝ→ℝ)(h:ContDiff ℝ ∞ D)(a:ℝ):
      (∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y*(D y+a))=
      (∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y*D y)+
        a*(∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y):=by
    have c:Continuous (graphJacobiPotential S x):=(graphJacobiPotential_smooth S x).continuous
    simp_rw [mul_add]
    have I1:IntervalIntegrable (fun y=>graphJacobiPotential S x y*D y) volume 0 Real.pi:=(c.mul h.continuous).intervalIntegrable _ _
    have I2:IntervalIntegrable (fun y=>graphJacobiPotential S x y*a) volume 0 Real.pi:=(c.mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add I1 I2,intervalIntegral.integral_mul_const]
    ring
  unfold translationIndexCross translationIndex weightedHorizonIndex
  rw [graphJacobiBilinear_const_right,graphJacobiBilinear_const_right,
    graphJacobiBilinear_const_right,graphJacobiBilinear_const_right]
  rw [graphIndex_constant_test,graphIndex_const S Real.pi (-1),graphIndex_constant_test]
  rw [E 0 D0 hs0 t]
  simp_rw [sub_eq_add_neg]
  rw [E Real.pi Dπ hsπ (-t)]
  ring

theorem translationCross_scale (S:Space)(D0 Dπ:ℝ→ℝ)(a:ℝ):
    translationIndexCross S (fun y=>a*D0 y) (fun y=>a*Dπ y)=a*translationIndexCross S D0 Dπ:=by
  unfold translationIndexCross
  simp only [graphJacobiBilinear_const_right]
  have E (x:ℝ)(D:ℝ→ℝ):(∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y*(a*D y))=
      a*(∫y in (0:ℝ)..Real.pi,graphJacobiPotential S x y*D y):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [E,E]
  ring

theorem graphIndex_scale (S:Space)(x a:ℝ){D:ℝ→ℝ}(hs:ContDiff ℝ ∞ D):
    horizonGraphIndex S x (fun y=>a*D y)=a^2*horizonGraphIndex S x D:=by
  have hd(y:ℝ):deriv (fun t=>a*D t) y=a*deriv D y:=
    ((hs.differentiable (by simp) y).hasDerivAt.const_mul a).deriv
  unfold horizonGraphIndex
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [hd]
  ring

theorem weightedIndex_scale (S:Space){D0 Dπ:ℝ→ℝ}(hs0:ContDiff ℝ ∞ D0)
    (hsπ:ContDiff ℝ ∞ Dπ)(a:ℝ):
    weightedHorizonIndex S (fun y=>a*D0 y) (fun y=>a*Dπ y)=a^2*weightedHorizonIndex S D0 Dπ:=by
  unfold weightedHorizonIndex
  rw [graphIndex_scale S 0 a hs0,graphIndex_scale S Real.pi a hsπ]
  ring

theorem weightedIndex_translation_orthogonal_nonneg (S:Space)(hidx:HorizonIndexAtMostOne S)
    (hneg:translationIndex S<0){D0 Dπ:ℝ→ℝ}(hs0:ContDiff ℝ ∞ D0)(hsπ:ContDiff ℝ ∞ Dπ)
    (horth:translationIndexCross S D0 Dπ=0):
    0≤weightedHorizonIndex S D0 Dπ:=by
  by_contra! H
  obtain ⟨a,b,hab,hB⟩:=hidx D0 Dπ (fun _=>1) (fun _=> -1) hs0 hsπ contDiff_const contDiff_const
  have hE:=weightedIndex_translate S (D0:=fun y=>a*D0 y) (Dπ:=fun y=>a*Dπ y)
    (contDiff_const.mul hs0) (contDiff_const.mul hsπ) b
  rw [weightedIndex_scale S hs0 hsπ a,translationCross_scale S D0 Dπ a,horth,mul_zero,mul_zero,add_zero] at hE
  have hB':0≤weightedHorizonIndex S (fun y=>a*D0 y+b) (fun y=>a*Dπ y-b):=by
    convert hB using 2 <;> funext y <;> ring
  rw [hE] at hB'
  rcases hab with ha|hb
  · exact (not_lt_of_ge hB') (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) H)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hneg.le))
  · exact (not_lt_of_ge hB') (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) H.le) (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hneg))

theorem exists_translation_orthogonal_shift (S:Space)(hidx:HorizonIndexAtMostOne S)
    (hn:¬IsModel S){D0 Dπ:ℝ→ℝ}(hs0:ContDiff ℝ ∞ D0)(hsπ:ContDiff ℝ ∞ Dπ):
    ∃ t:ℝ,translationIndexCross S (fun y=>D0 y+t) (fun y=>Dπ y-t)=0∧
      0≤weightedHorizonIndex S (fun y=>D0 y+t) (fun y=>Dπ y-t):=by
  have hneg:=translationIndex_neg S hn
  let t:ℝ:= -translationIndexCross S D0 Dπ/translationIndex S
  have horth:translationIndexCross S (fun y=>D0 y+t) (fun y=>Dπ y-t)=0:=by
    rw [translationCross_shift S hs0 hsπ t]
    dsimp [t]
    rw [div_mul_cancel₀ _ hneg.ne,add_neg_cancel]
  exact ⟨t,horth,weightedIndex_translation_orthogonal_nonneg S hidx hneg
    (hs0.add contDiff_const) (hsπ.sub contDiff_const) horth⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
