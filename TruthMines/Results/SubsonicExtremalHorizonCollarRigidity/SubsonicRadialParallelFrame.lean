/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonCalibratedChart
public import TruthMines.Core.Analysis.ODE.InvariantFlow

/-!
# Actual smooth affine-null parallel frame

Use the existing smooth compact-neighborhood ODE flow on the
genuine affine Gaussian-null coordinate connection. The state
consists of a coordinate point and five frame vectors. Its
position component is exactly the affine radial line; the other
components solve Levi-Civita parallel transport along that line.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S:HorizonShell4} (c:NormalChart4 S)

abbrev FrameColumns := I→E
abbrev RadialFrameState := E×FrameColumns

def radialFrameVectorField (g:MetricField) (p:RadialFrameState) : RadialFrameState :=
  (e 1, fun i a=>-∑ b:I,c.Γc g p.1 a 1 b*p.2 i b)

lemma radialFrameVectorField_smooth {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) :
    ContDiffOn ℝ ∞ (c.radialFrameVectorField g) (c.spacetimeDomain×ˢ (univ:Set FrameColumns)) := by
  unfold radialFrameVectorField
  apply contDiffOn_const.prodMk
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro a
  exact (ContDiffOn.sum fun b _=>
    ((c.connection_smooth hg a 1 b).comp contDiff_fst.contDiffOn (fun _ hp=>hp.1)).mul
      (((ContinuousLinearMap.proj b:E→L[ℝ]ℝ).contDiff.comp
        ((ContinuousLinearMap.proj i:FrameColumns→L[ℝ]E).contDiff.comp contDiff_snd)).contDiffOn)).neg

/-- A single smooth true parallel-frame map on a uniform radial
neighborhood of any compact set of initial coordinate points.
The input compact set may be the complete fundamental generator
strip of an angular chart piece. -/
theorem exists_radial_parallel_frame {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {K:Set E}
    (hK:IsCompact K) (hsub:K⊆c.spacetimeDomain) :
    ∃ ε>0,∃ W:Set E,IsOpen W ∧ K⊆W ∧ W⊆c.spacetimeDomain ∧
      ∃ F:ℝ→E→FrameColumns,
        ContDiffOn ℝ ∞ (fun p:ℝ×E=>F p.1 p.2) (Set.Ioo (-ε) ε×ˢ W) ∧
        (∀ z∈W,F 0 z=e) ∧
        (∀ r∈Set.Ioo (-ε) ε,∀ z∈W,z+r • e 1∈c.spacetimeDomain) ∧
        (∀ r∈Set.Ioo (-ε) ε,∀ z∈W,∀ i a:I,
          HasDerivAt (fun s=>F s z i a)
            (-∑ b:I,c.Γc g (z+r • e 1) a 1 b*F r z i b) r) := by
  let Dm:=c.spacetimeDomain×ˢ (univ:Set FrameColumns)
  let init:=fun z:E=>(z,e)
  let K':Set RadialFrameState:=init '' K
  have hK':IsCompact K' := hK.image (continuous_id.prodMk continuous_const)
  have hsub':K'⊆Dm := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hsub hz,trivial⟩
  obtain ⟨ε,O,Φ,hε,hO,hKO,hOD,hsm,hmap,hinit,hder,_⟩:=
    TruthMines.Core.Analysis.ODE.exists_contDiffOn_ode_flow_on_compact
      (c.spacetimeDomain_open.prod isOpen_univ) hK' hsub' (c.radialFrameVectorField_smooth hg)
  let W:=init ⁻¹' O
  have hW:IsOpen W := hO.preimage (continuous_id.prodMk continuous_const)
  let F:=fun r z=>(Φ r (init z)).2
  have hzero : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hpos (z:E) (hz:z∈W) (r:ℝ) (hr:r∈Set.Ioo (-ε) ε) :
      (Φ r (init z)).1=z+r • e 1 := by
    funext i
    have hder' (t:ℝ) (ht:t∈Set.Ioo (-ε) ε) :
        HasDerivAt (fun s=>(Φ s (init z)).1 i-(z i+s*e 1 i)) 0 t := by
      let L : RadialFrameState→L[ℝ]ℝ :=
        (ContinuousLinearMap.proj i:E→L[ℝ]ℝ).comp (ContinuousLinearMap.fst ℝ E FrameColumns)
      have h₁:HasDerivAt (fun s=>(Φ s (init z)).1 i) (e 1 i) t := by
        have h := L.hasFDerivAt.comp_hasDerivAt t (hder t ht (init z) hz)
        exact h
      have h₂ : HasDerivAt (fun s:ℝ=>z i+s*e 1 i) (e 1 i) t := by
        simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (e 1 i)).const_add (z i)
      have hh := h₁.sub h₂
      change HasDerivAt (fun s=>(Φ s (init z)).1 i-(z i+s*e 1 i)) (e 1 i-e 1 i) t at hh
      rw [sub_self] at hh
      exact hh
    have hconstant : (Φ r (init z)).1 i-(z i+r*e 1 i)=(Φ 0 (init z)).1 i-(z i+0*e 1 i) := by
      exact (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero
        (fun t ht=>(hder' t ht).differentiableAt.differentiableWithinAt)
        (fun t ht=>by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
            (hder' t ht).differentiableAt,(hder' t ht).hasFDerivAt.fderiv]
          simp) hr hzero
    rw [hinit (init z) hz] at hconstant
    change (Φ r (init z)).1 i=z i+r*e 1 i
    simpa only [init,zero_mul,add_zero,sub_self,sub_eq_zero] using hconstant
  refine ⟨ε,hε,W,hW,?_,?_,F,?_,?_,?_,?_⟩
  · intro z hz
    exact hKO ⟨z,hz,rfl⟩
  · intro z hz
    exact (hOD hz).1
  · exact (hsm.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        (fun _ h=>⟨h.1,h.2⟩)).snd
  · intro z hz
    simp [F,hinit _ hz,init]
  · intro r hr z hz
    exact hpos z hz r hr ▸ (hmap r hr (init z) hz).1
  · intro r hr z hz i a
    let L : RadialFrameState→L[ℝ]ℝ :=
      (ContinuousLinearMap.proj a:E→L[ℝ]ℝ).comp
        ((ContinuousLinearMap.proj i:FrameColumns→L[ℝ]E).comp (ContinuousLinearMap.snd ℝ E FrameColumns))
    have h:=L.hasFDerivAt.comp_hasDerivAt r (hder r hr (init z) hz)
    change HasDerivAt (fun s=>F s z i a) (-∑ b:I,
      c.Γc g (Φ r (init z)).1 a 1 b*F r z i b) r at h
    rw [hpos z hz r hr] at h
    exact h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

