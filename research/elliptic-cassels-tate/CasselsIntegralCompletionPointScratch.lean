import CasselsVerticalModelTransportScratch
import CasselsIntegralCompletionModelScratch

set_option autoImplicit false
noncomputable section

namespace CasselsIntegralCompletionPointScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsVerticalModelTransportScratch CasselsWeierstrassAnyTranslationScratch
open WeierstrassCurve Affine IsLocalRing
open scoped WithZero

variable {F : Type} [NormedField F] [IsUltrametricDist F]
local notation "R" => integers F
local notation "φ" => residue R

/-- Infinity, or a nonsingular affine point whose two given
coordinates are integral. -/
def IntegralPoint (C : WeierstrassCurve.Affine F) : C.Point → Prop
  | .zero => True
  | .some x y _ => ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1

variable [IsNoetherianRing (integers F)]
variable (W : WeierstrassCurve.Affine (integers F)) (C : WeierstrassCurve.Affine F)
variable (hC : W.map (algebraMap (integers F) F) = C)
variable [WeierstrassCurve.IsElliptic C]
variable [WeierstrassCurve.IsElliptic (W.map (IsLocalRing.residue (integers F)))]

/-- On the integral model at a good place the actual translation by
an integral point, including infinity, preserves the vertical value. -/
theorem modelValuation_translate_integral (π : R) (hπ : π ≠ 0)
    (hker : RingHom.ker φ = Ideal.span {π}) (P : C.Point) (hP : IntegralPoint C P)
    (z : C.FunctionFieldˣ) :
    modelValuation W C hC φ π hπ hker (translationHom C P z.val) =
      modelValuation W C hC φ π hπ hker z.val := by
  cases P with
  | zero =>
    exact modelValuation_translate_zero W C hC φ π hπ hker z
  | some x y h =>
    obtain ⟨hx,hy⟩ := hP
    let a : R := ⟨x,hx⟩
    let b : R := ⟨y,hy⟩
    have ha : algebraMap R F a = x := rfl
    have hb : algebraMap R F b = y := rfl
    have hg : C.Nonsingular (algebraMap R F a) (algebraMap R F b) := by rwa [ha,hb]
    have he : (W.map (algebraMap R F)).Equation (algebraMap R F a) (algebraMap R F b) := by
      rw [hC]
      exact hg.1
    have heR := (W.map_equation (f := algebraMap R F) (IsFractionRing.injective R F) a b).1 he
    have heS := heR.map φ
    have hs : (W.map φ).Nonsingular (φ a) (φ b) := Affine.equation_iff_nonsingular.mp heS
    have hf := modelValuation_translate_some W C hC φ π hπ hker
      IsLocalRing.residue_surjective a b hg hs z
    simpa only [ha,hb] using hf

#print axioms modelValuation_translate_integral

end CasselsIntegralCompletionPointScratch
