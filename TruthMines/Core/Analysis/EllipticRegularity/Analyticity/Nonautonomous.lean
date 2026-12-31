/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.Semilinear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Analytic dependence on the base point

Adjoining the identity map as additional unknown components reduces the
nonautonomous semilinear system to the autonomous constant-principal
system, without any new estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped ContDiff Laplacian Topology
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {d:ℕ} {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Interior analytic regularity for the nonautonomous semilinear system
`Δ u = F(x,u,Du)`. The identity components have zero Laplacian, so the
autonomous result applies to the augmented solution. -/
theorem nonautonomous_semilinear_laplace_analyticAt
    {U:Set X} (hU:IsOpen U) {u:X→Z} (hu:ContDiffOn ℝ ∞ u U)
    {V:Set (X×Z×(X→L[ℝ]Z))} {F:X×Z×(X→L[ℝ]Z)→Z}
    (hF:AnalyticOnNhd ℝ F V) (hRange:∀ x∈U,(x,u x,fderiv ℝ u x)∈V)
    (hEq:∀ x∈U,(Δ u) x=F (x,u x,fderiv ℝ u x))
    {p:X} (hp:p∈U) : AnalyticAt ℝ u p := by
  let T:=Z×X
  let L: T→L[ℝ]Z := ContinuousLinearMap.fst ℝ Z X
  let R: T→L[ℝ]X := ContinuousLinearMap.snd ℝ Z X
  let S := ContinuousLinearMap.fst ℝ T (X→L[ℝ]T)
  let D := ContinuousLinearMap.snd ℝ T (X→L[ℝ]T)
  let A:(T×(X→L[ℝ]T))→L[ℝ](X×Z×(X→L[ℝ]Z)) :=
    (R.comp S).prod ((L.comp S).prod
      (((ContinuousLinearMap.compL ℝ X T Z) L).comp D))
  let v:=fun x:X=>(u x,x)
  have hv:ContDiffOn ℝ ∞ v U := hu.prodMk contDiff_id.contDiffOn
  let G:=fun q:T×(X→L[ℝ]T)=>(F (A q),(0:X))
  let W:=A ⁻¹' V
  have hg:AnalyticOnNhd ℝ G W := by
    intro q hq
    exact ((hF (A q) hq).comp (A.analyticAt q)).prod analyticAt_const
  have harg (x:X) (hx:x∈U) : A (v x,fderiv ℝ v x)=(x,u x,fderiv ℝ u x) := by
    have hd := ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fderiv_prodMk differentiableAt_id
    simp only [id_eq] at hd
    unfold v
    rw [hd]
    simp [A,R,L,S,D]
    exact ⟨rfl,rfl,by ext y; rfl⟩
  have hvr (x:X) (hx:x∈U) : (v x,fderiv ℝ v x)∈W := by
    change A _∈V
    rw [harg x hx]
    exact hRange x hx
  have hve (x:X) (hx:x∈U) : (Δ v) x=G (v x,fderiv ℝ v x) := by
    have hvc : ContDiffAt ℝ 2 v x := (hv.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hl := hvc.laplacian_CLM_comp_left (l:=L)
    have hr := hvc.laplacian_CLM_comp_left (l:=R)
    have hvl : L∘v=u := rfl
    have hvr' : R∘v=(fun x:X=>x) := rfl
    rw [hvl] at hl
    rw [hvr'] at hr
    have hz : (Δ (fun x:X=>x)) x=0 := by
      have hs : ContDiff ℝ ∞ (fun x:X=>x) := contDiff_id
      rw [laplace_along hs]
      have hh (i:Fin d) : along (EuclideanSpace.basisFun (Fin d) ℝ i) (fun x:X=>x)=
          fun _ : X=>EuclideanSpace.basisFun (Fin d) ℝ i := by
        funext y
        simp [along]
      simp only [hh]
      simp [along]
    rw [hz] at hr
    change (Δ v) x=(F (A (v x,fderiv ℝ v x)),0)
    rw [harg x hx]
    exact Prod.ext (hl.symm.trans (hEq x hx)) hr.symm
  have ha := autonomous_semilinear_laplace_analyticAt hU hv hg hvr hve hp
  exact (L.analyticAt (v p)).comp ha

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
