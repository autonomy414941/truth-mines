/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapTail
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanDensityGeometry

/-!
# Uniform positive section density on each actual tail

The fixed density depends only on the radius-zero angular point.
Its lower and upper bounds are chosen on the compact support,
then hold over the full signed logarithmic collar.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem sectionDensity_tail_bound {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ m>0,∃ M≥1,∀ T:ℝ,∀ z∈A.tailRegion T,
      m≤(p.chart i).chartSectionDensity g z ∧ (p.chart i).chartSectionDensity g z≤M:=by
  let c:=p.chart i
  let B:=p.baseSpacetime i
  let μ:=c.chartSectionDensity g
  have hB:IsCompact B:=p.baseSpacetime_compact i
  have hW:B⊆A.P.W:=fun _ hb=>A.base_in_regular hb
  have hD:B⊆c.chartHorizonDomain:=
    hW.trans (c.radialCylinder_subset_chartHorizonDomain A.P.W_sub)
  have hμc:ContinuousOn μ B:=(c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).continuousOn.mono hD
  have hp(b:E)(hb:b∈B):0<μ b:=c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (hD hb)
  have hwrap(z:E)(hb:A.logBase z∈B):μ z=μ (A.logBase z):=by
    let b:=A.logBase z
    have hbD:=hD hb
    have htime:c.chartSectionDensity g (b+z 0 • e 0)=c.chartSectionDensity g b:=
      c.chartSectionDensity_shift hg.toGaussianNullVacuumData4 hΩ hbD _ 0 (Or.inl rfl)
    have hbD':b+z 0 • e 0∈c.chartHorizonDomain:=(c.chartHorizonDomain_time_shift_iff b _).mpr hbD
    have hrad:=c.chartSectionDensity_shift hg.toGaussianNullVacuumData4 hΩ hbD' (z 1) 1 (Or.inr rfl)
    change c.chartSectionDensity g z=c.chartSectionDensity g b
    rw [←A.logBase_reconstruct z,hrad,htime]
  obtain ⟨M,hM⟩:=hB.exists_bound_of_continuousOn hμc
  by_cases hn:B.Nonempty
  · obtain ⟨b,hb,hmin⟩:=hB.exists_isMinOn hn hμc
    refine ⟨μ b,hp b hb,max 1 M,le_max_left _ _,fun T z hz=>?_⟩
    change μ b≤μ z∧μ z≤max 1 M
    rw [hwrap z hz.1]
    exact ⟨hmin hz.1,(le_abs_self _ |>.trans (by simpa only [Real.norm_eq_abs] using hM _ hz.1)).trans
      (le_max_right _ _)⟩
  · exact ⟨1,zero_lt_one,1,le_rfl,fun T z hz=>False.elim (hn ⟨A.logBase z,hz.1⟩)⟩

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
