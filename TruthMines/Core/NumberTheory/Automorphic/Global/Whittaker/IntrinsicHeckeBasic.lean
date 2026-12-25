/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalFixedCharacter

/-! # Genuine Whittaker evaluation on fixed-character cusp functions -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Set NumberField _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open scoped Classical BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- An element with trivial component at a given place commutes with
the actual single-place image, including noncompact matrices. -/
theorem placeGLEmbed_commutes_of_eval_one (v : Place K) (g : (AdelicGL (n+1) K))
    (hg : adelicGLEval (n+1) v g=1) (x : PlaceGL (n+1) v) :
    Commute (placeGLEmbed (n+1) v x) g := by
  apply (adelicGLRestrictedProductEquiv (n+1) K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval (n+1) w (placeGLEmbed (n+1) v x*g)=
    adelicGLEval (n+1) w (g*placeGLEmbed (n+1) v x)
  rw [map_mul,map_mul]
  rcases eq_or_ne w v with rfl | h
  · rw [adelicGLEval_placeGLEmbed_same,hg,one_mul,mul_one]
  · rw [adelicGLEval_placeGLEmbed_ne (n+1) h,one_mul,mul_one]

namespace FixedCusp
variable {n : ℕ} (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)

/-- Evaluation of the actual Whittaker transform is linear on the genuine
square-integrable fixed-character space, with no continuity premise on
the corresponding Hilbert functional. -/
def whittakerAt (g : (AdelicGL (n+1) K)) : (squareCuspWithCharacter χ μ)→ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp
    ((globalWhittakerFunctionSubmodule (n+1) K).subtype.comp
      ((cuspidalWhittakerTransform (n+1) K).comp
        ((squareIntegrableCusp μ).subtype.comp (squareCuspWithCharacter χ μ).subtype)))

omit [μ.IsHaarMeasure] in
@[simp] theorem whittakerAt_apply (g : (AdelicGL (n+1) K)) (f : (squareCuspWithCharacter χ μ)) :
    whittakerAt μ χ g f=globalWhittakerCoeff f.val.val.val g := rfl

/-- Actual hyperspecial invariance on the Petersson vector implies the
pointwise right invariance of the original global cusp function. -/
theorem function_right_fixed (f : (squareCuspWithCharacter χ μ)) (a : (AdelicGL (n+1) K))
    (ha : (cuspHilbertAction μ (Nat.succ_pos n) χ) a (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f) :
    ∀ g, f.val.val.val (g*a)=f.val.val.val g := by
  obtain ⟨h,hh,hvec⟩ := cuspHilbertAction_intertwines (Nat.succ_pos n) χ μ f a
  have hhf : h=f :=
    centralCuspToL2_injective (Nat.succ_pos n) χ μ (congrArg Subtype.val (hvec.trans ha))
  simpa only [hhf] using fun g=>(hh g).symm

theorem whittaker_right_fixed (f : (squareCuspWithCharacter χ μ)) (a : (AdelicGL (n+1) K))
    (ha : (cuspHilbertAction μ (Nat.succ_pos n) χ) a (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f) :
    ∀ g,globalWhittakerCoeff f.val.val.val (g*a)=globalWhittakerCoeff f.val.val.val g := by
  intro g
  rw [←globalWhittakerCoeff_mulRight,show (fun x=>f.val.val.val (x*a))=f.val.val.val
    from funext (function_right_fixed μ χ f a ha)]



/-- Linear relations between finitely many translates of a genuine
fixed-character Petersson vector hold on the corresponding Whittaker
functions, by faithfulness of the continuous representative. -/
theorem whittaker_sum_of_petersson_sum {ι : Type*}
    (f : squareCuspWithCharacter χ μ) (D : Finset ι)
    (h : ι→AdelicGL (n+1) K) (e : ℂ)
    (hp : (∑ i∈D,cuspHilbertAction μ (Nat.succ_pos n) χ (h i)
        (cuspidalPeterssonVector χ μ f))=e • cuspidalPeterssonVector χ μ f)
    (g : AdelicGL (n+1) K) :
    (∑ i∈D,globalWhittakerCoeff f.val.val.val (g*h i))=e*globalWhittakerCoeff f.val.val.val g := by
  classical
  choose ft hfun hvec using fun i : ι=>cuspHilbertAction_intertwines (Nat.succ_pos n) χ μ f (h i)
  let P : squareCuspWithCharacter χ μ→ₗ[ℂ] cuspHilbert μ :=
    { toFun := cuspidalPeterssonVector χ μ
      map_add' := fun a b=>Subtype.ext (map_add (centralCuspToL2 χ μ) a b)
      map_smul' := fun c a=>Subtype.ext (map_smul (centralCuspToL2 χ μ) c a) }
  have hP : Function.Injective P := by
    intro a b hab
    exact centralCuspToL2_injective (Nat.succ_pos n) χ μ (congrArg Subtype.val hab)
  have hsum : (∑ i∈D,ft i)=e • f := by
    apply hP
    rw [map_sum,map_smul]
    calc
      _ = ∑ i∈D,cuspHilbertAction μ (Nat.succ_pos n) χ (h i)
          (cuspidalPeterssonVector χ μ f) := Finset.sum_congr rfl (fun i _=>hvec i)
      _ = _ := hp
  have hterm (i : ι) : whittakerAt μ χ g (ft i)=
      globalWhittakerCoeff f.val.val.val (g*h i) := by
    rw [whittakerAt_apply,show (ft i).val.val.val=(fun x=>f.val.val.val (x*h i)) from funext (hfun i),
      globalWhittakerCoeff_mulRight]
  calc
    _ = ∑ i∈D,whittakerAt μ χ g (ft i) :=
      Finset.sum_congr rfl (fun i _=>(hterm i).symm)
    _ = whittakerAt μ χ g (∑ i∈D,ft i) := (map_sum (whittakerAt μ χ g) _ _).symm
    _ = _ := by rw [hsum,map_smul,whittakerAt_apply,smul_eq_mul]


end FixedCusp
end TruthMines.Core.NumberTheory.Automorphic.Global
end
