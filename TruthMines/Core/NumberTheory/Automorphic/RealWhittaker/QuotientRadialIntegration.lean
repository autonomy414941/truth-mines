module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentQuotientHaar
/-! # Integration of compact-invariant fields on the unipotent quotient -/
@[expose] public noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

/-- A radial integral is the actual Bochner integral over the left coset
space with the Weil normalization. Integrability is transported, not assumed
on the group. -/
theorem quotient_radial_integral (F:RealUnipotentQuotient n→ℂ)(hF:Measurable F)
    (R:positiveDiagonal n→ℂ)(hR:Measurable R)
    (he:∀(a:positiveDiagonal n)(k:orthInGL n),
      F (inverseCoset (Gn.N _ ℝ) (positiveDiagonalGL a*k.val))=R a)
    (hi:Integrable (fun h:Fin n→ℝ=>((logUpperModulus h:ℝ):ℂ)*R (expPositive h))):
    Integrable F (realUnipotentQuotientHaar n) ∧
      (∫q,F q ∂realUnipotentQuotientHaar n)=
        ∫h:Fin n→ℝ,((logUpperModulus h:ℝ):ℂ)*R (expPositive h):=by
  letI : IsProbabilityMeasure (realCompactHaar n):=realCompactHaar_isProbability n
  let A:=(positiveDiagonalLebesgue n).withDensity realIwasawaDensity
  let M:=A.prod (realCompactHaar n)
  let C:=fun p:positiveDiagonal n×orthInGL n=>inverseCoset (Gn.N _ ℝ) (quotientSection p)
  have hC:Measurable C:=(measurable_inverseCoset (Gn.N n ℝ)).comp (continuous_quotientSection n).measurable
  have pC:MeasurePreserving C M (realUnipotentQuotientHaar n):=⟨hC,rfl⟩
  have pf:MeasurePreserving Prod.fst M A:=measurePreserving_fst
  have E:F ∘ C=R ∘ Prod.fst:=by
    funext p;change F (inverseCoset (Gn.N _ ℝ) (quotientSection p))=R p.1
    rw [quotientSection_apply,he]
  let L:=positiveLogHomeomorph n
  have hL:=upper_log_measurePreserving n
  have hl (x:Fin n→ℝ):L x=expPositive x:=rfl
  have intL:Integrable (R ∘ L) (logUpperMeasure n):=by
    apply (integrable_withDensity_iff_integrable_coe_smul (g:=R ∘ L) (logUpperModulus_measurable n)).mpr
    simpa only [Complex.real_smul,Function.comp_apply,hl] using hi
  have intR:Integrable R A:=(hL.integrable_comp hR.aestronglyMeasurable).mp intL
  constructor
  · apply (pC.integrable_comp hF.aestronglyMeasurable).mp
    rw [E];exact pf.integrable_comp_of_integrable intR
  · calc
      (∫q,F q ∂realUnipotentQuotientHaar n) = ∫p,(F ∘ C) p ∂M := by
        rw [←pC.map_eq,integral_map hC.aemeasurable hF.aestronglyMeasurable];rfl
      _ = ∫p,R p.1 ∂M := by rw [E];rfl
      _ = ∫a,R a ∂A := by
        rw [←pf.map_eq,integral_map measurable_fst.aemeasurable hR.aestronglyMeasurable]
      _ = ∫x,(R ∘ L) x ∂logUpperMeasure n := (hL.integral_comp L.isOpenEmbedding.measurableEmbedding R).symm
      _ = _ := (integral_withDensity_eq_integral_smul (logUpperModulus_measurable n) (R ∘ L)).trans
        (integral_congr_ae (Filter.Eventually.of_forall (fun _=>rfl)))

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
