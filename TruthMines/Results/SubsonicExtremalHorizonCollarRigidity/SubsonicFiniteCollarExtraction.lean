/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicChartMetricVanishing
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedAngularPiece

/-!
# Extracting one full constant-radius collar from the finite cover

Each actual angular support supplies a positive normal
vanishing radius. A single smaller positive number works for
the whole finite partition and lies in its chart strip. At every
physical point at least one angular weight is nonzero. Its
genuine normal chart transfers metric generator vanishing back
to the original shell. At radius zero the proved horizon
generator jets give the same conclusion directly.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition)

theorem finiteCollar_time_zero {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    (hpiece:∀ i:Fin p.n,∃ rᵢ>0,∀ q∈p.supportSection i,
      ∀ r:ℝ,|r|<rᵢ → |r|<p.radius → r≠0 → ∀ v:ℝ,∀ a b:I,
      D 0 (fun y=>(p.chart i).metric g y a b)
        (embed4 v ((p.chart i).coord (S.normalRay r q)))=0):
    ∃ ε:ℝ,0<ε∧ε≤S.r₀∧∀ x∈S.collar ε,∀ a b:I,D 0 (fun y=>g y a b) x=0 :=by
  choose r hr hzero using hpiece
  let M:ℝ:=1+p.radius⁻¹+∑ i:Fin p.n,(r i)⁻¹
  let ε:=M⁻¹
  have hM:0<M:=by
    have hs:0≤∑ i:Fin p.n,(r i)⁻¹:=Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hr i).le
    unfold M
    linarith [inv_pos.mpr p.rad_pos]
  have hε:0<ε:=inv_pos.mpr hM
  have hεp:ε≤p.radius:=by
    have h:=Finset.sum_nonneg (s:=univ) (f:=fun i:Fin p.n=>(r i)⁻¹) (fun i _=>inv_nonneg.mpr (hr i).le)
    have hm:p.radius⁻¹≤M:=by unfold M;linarith
    exact (inv_le_inv₀ hM (inv_pos.mpr p.rad_pos)).2 hm |>.trans_eq (inv_inv _)
  have hεi(i:Fin p.n):ε≤r i:=by
    have h:=Finset.single_le_sum (s:=univ) (f:=fun j:Fin p.n=>(r j)⁻¹)
      (fun j _=>inv_nonneg.mpr (hr j).le) (Finset.mem_univ i)
    have hm:(r i)⁻¹≤M:=by unfold M;linarith [inv_nonneg.mpr p.rad_pos.le]
    exact (inv_le_inv₀ hM (inv_pos.mpr (hr i))).2 hm |>.trans_eq (inv_inv _)
  refine ⟨ε,hε,hεp.trans p.rad_le,?_⟩
  intro x hx a b
  let X:=proj4 x
  let q:=S.normalProjection X
  have hX:X∈S.U_shell:=hx.1
  have hq:q∈S.crossSection:=S.normalProjection_mem hX
  have hsum:=p.sum_one q hq
  have hex:∃ i:Fin p.n,p.weight i q≠0:=by
    by_contra! he
    simp only [he,Finset.sum_const_zero] at hsum
    norm_num at hsum
  obtain ⟨i,hi⟩:=hex
  have hqS:q∈p.supportSection i:=⟨hq,subset_closure (by simpa only [Function.mem_support] using hi)⟩
  let c:=p.chart i
  let t:=S.r_fn X
  have ht:|t|<ε:=hx.2
  have hP:|t|<p.radius:=ht.trans_le hεp
  have hR:|t|<r i:=ht.trans_le (hεi i)
  have hXeq:S.normalRay t q=X:=S.normalProjection_ray hX
  have hsrc:X∈c.coord.source:=by
    rw [←hXeq]
    exact p.subordinate_strip i q hq hqS.2 t hP
  let z:=embed4 (x 0) (c.coord X)
  have hz:z∈c.spacetimeDomain:=by
    change proj4 (embed4 (x 0) (c.coord X))∈c.coord.target
    rw [proj4_embed4]
    exact c.coord.map_source hsrc
  have hxinv:c.spacetimeInverse z=x:=by
    change embed4 (x 0) (c.coord.symm (c.coord X))=x
    rw [c.coord.left_inv hsrc]
    exact embed4_proj4 x
  have hchart:∀ a b:I,D 0 (fun y=>c.metric g y a b) z=0:=by
    intro a b
    by_cases h:t=0
    · have hz0:z 1=0:=by
        change c.coord X 0=0
        rw [c.fromNormal,S.normalCoordinates_zero]
        exact h
      have hf:=c.chartMetric_allGeneratorFlat hg.toGaussianNullVacuumData4 hΩ a b
      exact ((allGeneratorFlat_iff c.spacetimeDomain_open).mp hf).2 0 z hz hz0
    · have hh:=hzero i q hqS t hR hP h (x 0) a b
      rwa [hXeq] at hh
  simpa only [hxinv] using c.chartMetric_D0_zero_to_original hg.toGaussianNullVacuumData4 hz hchart a b

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
