/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderIntegration
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapIntegralComparison

/-!
# Cylinder integrals in genuine Euclidean coordinates

The product measure used for the periodic cylinder is precisely the
native Euclidean volume restricted to the closed fundamental strip,
under the coordinate insertion equivalence. This allows the actual
overlap Jacobian formula to compare the same integrals as in the
periodic Carleman estimates.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def cylStrip (P:ℝ):Set E:={z|z 0∈Icc 0 P}

lemma cylStrip_measurable (P:ℝ):MeasurableSet (cylStrip P):=
  measurableSet_Icc.preimage (measurable_pi_apply _)

def embed4Equiv : (ℝ×E4) ≃ᵐ E :=
  (MeasurableEquiv.piFinSuccAbove (fun _:I=>ℝ) 0).symm

lemma embed4Equiv_apply (x:ℝ×E4):embed4Equiv x=embed4 x.1 x.2:=by
  funext a
  refine Fin.cases ?_ (fun b=>?_) a
  · simp [embed4Equiv,embed4]
  · change _=x.2 b
    change Fin.insertNth (α:=fun _:I=>ℝ) (0:I) x.1 x.2 b.succ=x.2 b
    exact Fin.insertNth_apply_succAbove (α:=fun _:I=>ℝ) (0:I) x.1 x.2 b

lemma embed4Equiv_preserving:MeasurePreserving embed4Equiv (volume:Measure (ℝ×E4)) (volume:Measure E):=
  (volume_preserving_piFinSuccAbove (fun _:I=>ℝ) 0).symm _

lemma embed4Equiv_preimage_strip (P:ℝ):embed4Equiv ⁻¹' cylStrip P=Icc 0 P×ˢ (univ:Set E4):=by
  ext x
  simp [cylStrip,embed4Equiv_apply]

lemma cylIntegral_eq_strip (P:ℝ) (f:E→ℝ):
    cylIntegral P f=∫ z in cylStrip P,f z:=by
  have h:∫ z in cylStrip P,f z=∫ x in embed4Equiv ⁻¹' cylStrip P,f (embed4Equiv x) :=by
    rw [←embed4Equiv_preserving.map_eq,setIntegral_map_equiv]
  rw [h,embed4Equiv_preimage_strip,Measure.volume_eq_prod,←Measure.restrict_prod_eq_prod_univ]
  simp only [embed4Equiv_apply,cylIntegral,cylMeasure]

lemma cylLIntegral_eq_strip (P:ℝ) (f:E→ℝ≥0∞):
    (∫⁻ x, f (embed4 x.1 x.2) ∂cylMeasure P)=∫⁻ z in cylStrip P,f z:=by
  rw [←embed4Equiv_preserving.setLIntegral_comp_preimage_emb embed4Equiv.measurableEmbedding
    f (cylStrip P),embed4Equiv_preimage_strip,Measure.volume_eq_prod,←Measure.restrict_prod_eq_prod_univ]
  simp only [embed4Equiv_apply,cylMeasure]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
