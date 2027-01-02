module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalRadialBoundary
import Mathlib.Tactic

/-! # Regularity of the genuine rectangular minimizing geodesic

A local bump extension supplies the ordinary native normal chart.
At an interior point the usual local length theorem applies; at
either regular horizon the exact reflected half-domain theorem
applies. Their local neighborhoods agree on the same extended
metric. Thus a real distance-isometric curve is smooth and satisfies
the native Levi-Civita geodesic equation everywhere away from
the collapsed axes, including any possible horizon touch. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem rectangular_local_radial_data {μ a b c d:ℝ}(hm:0<μ)(ab:a<b)(cd:c<d)
    {F:Fields}
    (hF:ContinuousOn (completionDensity F) (Icc a b×ˢIcc c d))
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo c d))
    (pos:∀z∈Icc a b×ˢIoo c d,0<F.axial z)
    (left:∀x y:ℝ,y∈Ioo c d→F.k (2*a-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo c d→F.k (2*b-x,y)=F.k (x,y))
    {p:Plane}(pD:p∈Icc a b×ˢIcc c d)(yreg:p.2∈Ioo c d):
    let D:=Icc a b×ˢIcc c d
    ∃(k:Plane→ℝ)(hk:ContDiff ℝ ∞ k)(O:Set Plane),
      IsOpen O∧p∈O∧EqOn k F.k O∧(∀q∈O∩D,0<F.axial q)∧
      (∀q∈O∩D,HasLocalRadialDistance hm.ne' hk F D q) := by
  let D:=Icc a b×ˢIcc c d
  let Ω:=(univ:Set ℝ)×ˢIoo c d
  have oΩ:IsOpen Ω:=isOpen_univ.prod isOpen_Ioo
  have pΩ:p∈Ω:=⟨mem_univ _,yreg⟩
  obtain ⟨k,hk,same⟩:=local_smooth_extension oΩ kreg pΩ
  obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp (inter_mem (oΩ.mem_nhds pΩ) same)
  let O:=ball p r
  have oO:IsOpen O:=isOpen_ball
  have pO:p∈O:=mem_ball_self r0
  have OΩ:O⊆Ω:=fun z hz=>(rb hz).1
  have eq:EqOn k F.k O:=fun z hz=>(rb hz).2
  have hD:Convex ℝ D:=(convex_Icc a b).prod (convex_Icc c d)
  have hK:IsCompact D:=isCompact_Icc.prod isCompact_Icc
  have positive(z:Plane)(hz:z∈O∩D):0<F.axial z:=pos _ ⟨hz.2.1,(OΩ hz.1).2⟩
  have localDist(q:Plane)(hq:q∈O∩D):HasLocalRadialDistance hm.ne' hk F D q:=by
    by_cases hL:q.1=a
    · let W:=O∩{z:Plane|z.1<b}
      have Wo:IsOpen W:=oO.inter (isOpen_lt continuous_fst continuous_const)
      have qW:q∈W:=⟨hq.1,by simpa [hL] using ab⟩
      have half:∀z∈W,z∈D↔if true then q.1≤z.1 else z.1≤q.1:=by
        intro z hz
        have zy: z.2∈Ioo c d:=(OΩ hz.1).2
        simp only [if_true,hL]
        exact ⟨fun h=>h.1.1,fun h=>⟨⟨h,hz.2.le⟩,Ioo_subset_Icc_self zy⟩⟩
      have ev(y:ℝ)(hy:(q.1,y)∈W):
          (fun x:ℝ=>k (x,y))=ᶠ[𝓝 q.1] fun x=>k (2*q.1-x,y):=by
        have Y:y∈Ioo c d:=(OΩ hy.1).2
        have u:ContinuousAt (fun x:ℝ=>(x,y)) q.1:=(continuous_id.prodMk continuous_const).continuousAt
        have v:ContinuousAt (fun x:ℝ=>(2*q.1-x,y)) q.1:=
          ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt
        have V:W∈𝓝 ((fun x:ℝ=>(2*q.1-x,y)) q.1):=by
          simp only [show 2*q.1-q.1=q.1 by ring];exact Wo.mem_nhds hy
        filter_upwards [u.tendsto.eventually (Wo.mem_nhds hy),v.tendsto.eventually V] with x hx hx'
        rw [eq hx.1,eq hx'.1,hL,left x y Y]
      exact local_radial_reflected_boundary hm hk hD hK hF Wo qW hq.2
        (fun z hz=>positive z ⟨hz.1.1,hz.2⟩) (fun z hz=>eq hz.1.1) half ev
    · by_cases hR:q.1=b
      · let W:=O∩{z:Plane|a<z.1}
        have Wo:IsOpen W:=oO.inter (isOpen_lt continuous_const continuous_fst)
        have qW:q∈W:=⟨hq.1,by simpa [hR] using ab⟩
        have half:∀z∈W,z∈D↔if false then q.1≤z.1 else z.1≤q.1:=by
          intro z hz
          have zy:z.2∈Ioo c d:=(OΩ hz.1).2
          simp only [Bool.false_eq_true,if_false,hR]
          exact ⟨fun h=>h.1.2,fun h=>⟨⟨hz.2.le,h⟩,Ioo_subset_Icc_self zy⟩⟩
        have ev(y:ℝ)(hy:(q.1,y)∈W):
            (fun x:ℝ=>k (x,y))=ᶠ[𝓝 q.1] fun x=>k (2*q.1-x,y):=by
          have Y:y∈Ioo c d:=(OΩ hy.1).2
          have u:ContinuousAt (fun x:ℝ=>(x,y)) q.1:=(continuous_id.prodMk continuous_const).continuousAt
          have v:ContinuousAt (fun x:ℝ=>(2*q.1-x,y)) q.1:=
            ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt
          have V:W∈𝓝 ((fun x:ℝ=>(2*q.1-x,y)) q.1):=by
            simp only [show 2*q.1-q.1=q.1 by ring];exact Wo.mem_nhds hy
          filter_upwards [u.tendsto.eventually (Wo.mem_nhds hy),v.tendsto.eventually V] with x hx hx'
          rw [eq hx.1,eq hx'.1,hR,right x y Y]
        exact local_radial_reflected_boundary hm hk hD hK hF Wo qW hq.2
          (fun z hz=>positive z ⟨hz.1.1,hz.2⟩) (fun z hz=>eq hz.1.1) half ev
      · let W:=O∩(Ioo a b×ˢIoo c d)
        have Wo:IsOpen W:=oO.inter (isOpen_Ioo.prod isOpen_Ioo)
        have qW:q∈W:=⟨hq.1,⟨⟨lt_of_le_of_ne hq.2.1.1 (Ne.symm hL),lt_of_le_of_ne hq.2.1.2 hR⟩,(OΩ hq.1).2⟩⟩
        have WD:W⊆D:=fun z hz=>⟨Ioo_subset_Icc_self hz.2.1,Ioo_subset_Icc_self hz.2.2⟩
        exact local_radial_interior hm hk hD hK hF Wo qW WD
          (fun z hz=>positive z ⟨hz.1,WD hz⟩) (fun z hz=>eq hz.1)
  exact ⟨k,hk,O,oO,pO,eq,positive,localDist⟩

theorem rectangular_regular_geodesic {μ a b c d:ℝ}(hm:0<μ)(ab:a<b)(cd:c<d)
    {F:Fields}{I:Set ℝ}(hI:IsOpen I){γ:ℝ→Plane}
    (hF:ContinuousOn (completionDensity F) (Icc a b×ˢIcc c d))
    (kreg:ContDiffOn ℝ ∞ F.k ((univ:Set ℝ)×ˢIoo c d))
    (pos:∀z∈Icc a b×ˢIoo c d,0<F.axial z)
    (left:∀x y:ℝ,y∈Ioo c d→F.k (2*a-x,y)=F.k (x,y))
    (right:∀x y:ℝ,y∈Ioo c d→F.k (2*b-x,y)=F.k (x,y))
    (img:MapsTo γ I (Icc a b×ˢIcc c d))
    (isom:∀s∈I,∀t∈I,finiteAreaDistance μ F (Icc a b×ˢIcc c d) (γ s) (γ t)=|s-t|)
    {t:ℝ}(ht:t∈I)(yreg:(γ t).2∈Ioo c d):
    ContDiffAt ℝ ∞ γ t ∧
      areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=1 ∧
      HasDerivAt (deriv γ)
        (-(2*directional (deriv γ t) F.k (γ t))•deriv γ t+
          (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
          (μ⁻¹^2*orbitD 0 F.k (γ t),orbitD 1 F.k (γ t))) t := by
  obtain ⟨k,hk,O,oO,pO,eq,positive,localDist⟩:=rectangular_local_radial_data hm ab cd hF kreg pos left right (img ht) yreg
  obtain ⟨N⟩:=exists_conformalNormalChart hm.ne' k hk (γ t)
  exact N.isometric_path_regular_acceleration hm ((convex_Icc a b).prod (convex_Icc c d))
    (isCompact_Icc.prod isCompact_Icc) hF oO ⟨pO,img ht⟩ positive eq localDist hI img isom ht rfl

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
