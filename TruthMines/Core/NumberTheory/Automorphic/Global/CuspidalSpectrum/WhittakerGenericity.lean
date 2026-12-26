/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.DiscreteSpectrum
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel

/-! # Genuine global genericity on the actual discrete cuspidal spectrum

The canonical Whittaker period is nonzero on every nonzero closed
invariant cuspidal summand, not just on an abstract representation
purported to have an automorphic realization.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix _root_.MeasureTheory NumberField Set
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.InverseCoset
open Filter
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
variable (hn : 0<n) (χ : Multiplicative ℝ→*Circle)

set_option maxHeartbeats 900000 in
/-- Compact convolution produces a genuine nonzero cusp function that is
rapid and fixed by the hyperspecial group at almost every finite place;
its global Whittaker function is nonzero. -/
theorem cuspConstituent_exists_cofiniteFixed_genericRapidVector
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : squareCuspWithCharacter χ μ,
      cuspidalPeterssonVector χ μ f∈S ∧ cuspidalPeterssonVector χ μ f≠0 ∧
      HasQuotientHeightMoments μ f.val.val.val ∧
      (∀ᶠ v : FinPlace K in Filter.cofinite,
        ∀ k : finitePlaceIntegralSubgroup n v,
          cuspHilbertAction μ hn χ (placeGLEmbed n (.fin v) k.val)
            (cuspidalPeterssonVector χ μ f)=cuspidalPeterssonVector χ μ f) ∧
      ∃ g, globalWhittakerCoeff f.val.val.val g≠0 := by
  have hex := cuspConstituent_exists_rapidVector (K:=K) (n:=n) μ hn χ hχ S hS hS₀
  obtain ⟨T,x,f,_,hmem,hne,hvector,hrest,hm⟩ := hex
  have h0 : cuspidalPeterssonVector χ μ f≠0 := hvector ▸ hne
  have hf0 : f.val.val.val≠0 := by
    intro he
    have hf : f=0 := Subtype.ext (Subtype.ext (Subtype.ext he))
    apply h0
    rw [hf]
    exact Subtype.ext (map_zero (centralCuspToL2 χ μ))
  refine ⟨f,hvector ▸ hmem,h0,hm,?_,exists_globalWhittakerCoeff_ne_zero hn f.val.val.property hf0⟩
  filter_upwards [T.standard] with v hv k
  let a := placeGLEmbed n (.fin v) k.val
  have ha : determinantModulus n K a=1 :=
    Reduction.determinantModulus_adelicCompactGL (Reduction.mem_adelicCompactGL.mpr
      (fun w=>by
        rcases eq_or_ne w (.fin v) with rfl | hw
        · change adelicGLEval n (.fin v) (placeGLEmbed n (.fin v) k.val) ∈ finitePlaceIntegralSubgroup n v
          rw [adelicGLEval_placeGLEmbed_same]; exact k.property
        · rw [show a=placeGLEmbed n (.fin v) k.val from rfl,adelicGLEval_placeGLEmbed_ne n hw]
          exact (Reduction.localCompactGL n w).one_mem))
  let b : normOneGL n K := ⟨a,ha⟩
  have htest (g : AdelicGL n K) : T.eval (b⁻¹.val*g)=T.eval g := by
    let ki : finitePlaceIntegralSubgroup n v := k⁻¹
    change T.eval ((placeGLEmbed n (.fin v) k.val)⁻¹*g)=T.eval g
    rw [←map_inv (placeGLEmbed n (.fin v))]
    exact T.eval_mul_left_standard v hv ki g
  have hN (g : normOneGL n K) : f.val.val.val (g*b).val=f.val.val.val g.val := by
    rw [hrest,hrest]
    exact quotientConvolution_right_fixed_of_test μ T x.val b g htest
  have hF (g : AdelicGL n K) : f.val.val.val (g*a)=f.val.val.val g := by
    let p := normOneCenterHomeomorph (K:=K) hn g
    have he : p.1.val * splitCenter n p.2=g :=
      (normOneCenterHomeomorph (K:=K) hn).symm_apply_apply g
    calc
      _ = f.val.val.val ((p.1*b).val*splitCenter n p.2) := by
        rw [←he,Subgroup.coe_mul,mul_assoc p.1.val,splitCenter_central,←mul_assoc]
      _ = (χ (Multiplicative.ofAdd p.2) : ℂ)*f.val.val.val (p.1*b).val := f.property _ _
      _ = (χ (Multiplicative.ofAdd p.2) : ℂ)*f.val.val.val p.1.val := by rw [hN]
      _ = f.val.val.val (p.1.val*splitCenter n p.2) := (f.property _ _).symm
      _ = _ := by rw [he]
  obtain ⟨z,hz,hP⟩ := cuspHilbertAction_intertwines hn χ μ f a
  have hzf : z=f := Subtype.ext (Subtype.ext (Subtype.ext (funext fun g=>(hz g).trans (hF g))))
  exact hP.symm.trans (congrArg (cuspidalPeterssonVector χ μ) hzf)

/-- Actual nonzero rapid vectors in every nonzero closed invariant
summand are detected by the genuine global Whittaker coefficient. -/
theorem cuspConstituent_exists_genericRapidVector
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : squareCuspWithCharacter χ μ,
      cuspidalPeterssonVector χ μ f∈S ∧ cuspidalPeterssonVector χ μ f≠0 ∧
      HasQuotientHeightMoments μ f.val.val.val ∧
      ∃ g, globalWhittakerCoeff f.val.val.val g≠0 := by
  obtain ⟨f,hmem,hne,hm,_,hnon⟩ :=
    cuspConstituent_exists_cofiniteFixed_genericRapidVector μ hn χ hχ S hS hS₀
  exact ⟨f,hmem,hne,hm,hnon⟩

/-- The canonical Whittaker functional (evaluation at the identity)
is nonzero in the genuine fixed-character realization of every nonzero
invariant cuspidal summand. Right translation preserves that realization
and the actual original Hilbert subspace. -/
theorem cuspConstituent_whittakerFunctional_nonzero
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS : IsClosedInvariant (cuspHilbertAction μ hn χ) S) (hS₀ : S≠⊥) :
    ∃ f : squareCuspWithCharacter χ μ,
      cuspidalPeterssonVector χ μ f∈S ∧
      globalWhittakerCoeff f.val.val.val 1≠0 := by
  obtain ⟨f,hmem,_,_,g,hne⟩ := cuspConstituent_exists_genericRapidVector μ hn χ hχ S hS hS₀
  obtain ⟨h,he,hP⟩ := cuspHilbertAction_intertwines hn χ μ f g
  refine ⟨h,?_,?_⟩
  · rw [hP]
    exact hS g _ hmem
  · rw [show h.val.val.val = (fun x=>f.val.val.val (x*g)) from funext he,
      globalWhittakerCoeff_mulRight,one_mul]
    exact hne

end TruthMines.Core.NumberTheory.Automorphic.Global
end
