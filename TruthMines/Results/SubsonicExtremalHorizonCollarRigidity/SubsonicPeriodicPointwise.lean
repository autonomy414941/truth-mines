/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderIntegration
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# From cylindrical almost-everywhere vanishing to pointwise vanishing

The product measure on a complete closed generator period and
an open spatial chart has full support on that strip. Continuous
fields which vanish almost everywhere there vanish at every
point, including the generator endpoints. Actual periodicity
then gives the assertion for every generator time.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Function MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem periodic_cylinder_eq_zero {T:ℝ} (hT:0<T) {O:Set E4} (hO:IsOpen O)
    {f:E→ℝ} (hf:ContinuousOn f (proj4 ⁻¹' O))
    (hper:∀ v:ℝ,∀ y∈O,f (embed4 (v+T) y)=f (embed4 v y))
    (hae:(fun p:ℝ×E4=>f (embed4 p.1 p.2))=ᵐ[
      (volume.restrict (Icc 0 T)).prod (volume.restrict O)] (fun _=>0)):
    ∀ z:E,proj4 z∈O→f z=0 :=by
  let M:Measure (ℝ×E4):=(volume:Measure ℝ).prod (volume:Measure E4)
  let A:=Icc 0 T×ˢ O
  let F:=fun p:ℝ×E4=>f (embed4 p.1 p.2)
  have hA:A⊆closure (interior A):=by
    unfold A
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hT.ne,hO.interior_eq]
    exact prod_mono Subset.rfl subset_closure
  have hc:ContinuousOn F A:=
    hf.comp contDiff_embed4.continuous.continuousOn (fun _ h=>by
      simpa only [mem_preimage,proj4_embed4] using h.2)
  have he:F=ᵐ[M.restrict A](fun _=>0):=by
    rw [←Measure.prod_restrict]
    exact hae
  have hzero:EqOn F (fun _=>0) A:=
    Measure.eqOn_of_ae_eq he hc continuousOn_const hA
  intro z hz
  let y:=proj4 z
  let q:=toIcoMod hT 0 (z 0)
  let n:=toIcoDiv hT 0 (z 0)
  have hq:q∈Ico 0 T:=toIcoMod_mem_Ico' hT _
  have hq0:f (embed4 q y)=0:=hzero (show (q,y)∈A from ⟨⟨hq.1,hq.2.le⟩,hz⟩)
  have hp:Function.Periodic (fun v=>f (embed4 v y)) T:=fun v=>hper v y hz
  have hqeq:q=z 0-n • T:=rfl
  have h:=hp.sub_zsmul_eq n (z 0)
  change f (embed4 (z 0-n • T) y)=f (embed4 (z 0) y) at h
  rw [←hqeq,embed4_proj4] at h
  exact h.symm.trans hq0

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
