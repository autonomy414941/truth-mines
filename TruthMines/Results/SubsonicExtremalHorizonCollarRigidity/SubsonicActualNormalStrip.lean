/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTransport

/-!
# A radial coordinate cylinder is an actual normal strip

The genuine inverse chart sends the affine radius direction to
the physical eikonal normal. The actual normal projection has
zero derivative in that direction. Along each full coordinate
radial interval its composition with the inverse chart is
therefore constant. Consequently the radius-zero inverse chart
is precisely the physical retraction of every point in the
cylinder. This identifies the true normal section, verifies all
strip premises of the helical frame naturality theorem, and
removes any need to assume a geometric strip compatibility.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

theorem normalProjection_chart_radialCylinder {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R):
    S.normalProjection (proj4 (c.spacetimeInverse z))=c.horizonSectionPoint z :=by
  let z₀:=radialScale 0 z
  let F:=fun t:ℝ=>c.coord.symm (proj4 (z₀+t • e 1))
  have hr:z₀ 1=0:=by simp [z₀]
  have hline(t:ℝ)(ht:t∈Ioo (-R) R):z₀+t • e 1∈radialCylinder U R:=by
    refine ⟨?_,?_⟩
    · have he:radialScale 0 (z₀+t • e 1)=z₀:=by
        funext i
        by_cases hi:i=1
        · subst i;simp [hr]
        · rw [radialScale_other 0 _ hi];simp [e,hi]
      rw [he]
      exact hz.1
    · simpa [hr,e] using abs_lt.mpr ht
  have hdom(t:ℝ)(ht:t∈Ioo (-R) R):proj4 (z₀+t • e 1)∈c.coord.target:=hsub (hline t ht)
  have hF(t:ℝ)(ht:t∈Ioo (-R) R):HasDerivAt F (S.gradR (F t)) t:=by
    have hs:HasDerivAt (fun s:ℝ=>z₀+s • e 1) (e 1) t:=
      by simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (e 1)).const_add z₀
    have hd:=proj4CLM.hasFDerivAt.comp_hasDerivAt t hs
    have hD:=((c.smooth_inv.contDiffAt (c.coord.open_target.mem_nhds (hdom t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    have he:proj4CLM (e 1)=e4 0:=by
      change proj4 (e (0:I4).succ)=e4 0
      exact proj4_e_succ 0
    rw [he,c.inverse_fderiv_radial (hdom t ht)] at hD
    exact hD
  have hG(t:ℝ)(ht:t∈Ioo (-R) R):HasDerivAt (S.normalProjection∘F) 0 t:=by
    have hFdom:F t∈S.U_shell:=c.inverse_mem_shell (hdom t ht)
    have hD:=((S.normalProjection_smooth.contDiffAt (S.isOpen_shell.mem_nhds hFdom)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hF t ht)
    rw [S.normalProjection_fderiv_radial hFdom] at hD
    exact hD
  have h0:(0:ℝ)∈Ioo (-R) R:=⟨by linarith,hR⟩
  have he:(S.normalProjection∘F) (z 1)=(S.normalProjection∘F) 0:=
    (convex_Ioo (-R) R).is_const_of_fderivWithin_eq_zero
      (fun t ht=>(hG t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>by rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
          (hG t ht).differentiableAt,(hG t ht).hasFDerivAt.fderiv];simp)
      (abs_lt.mp hz.2) h0
  have hzadd:z₀+z 1 • e 1=z:=radialScale_add_self z
  have hq:c.horizonSectionPoint z∈S.crossSection:=c.horizonSectionPoint_mem hsub hz
  change S.normalProjection (c.coord.symm (proj4 (z₀+z 1 • e 1)))=
    S.normalProjection (c.coord.symm (proj4 (z₀+0 • e 1))) at he
  simp only [hzadd,zero_smul,add_zero] at he
  change S.normalProjection (c.coord.symm (proj4 z))=
    S.normalProjection (c.horizonSectionPoint z) at he
  rw [S.normalProjection_section hq] at he
  simpa only [spacetimeInverse,proj4_embed4] using he

theorem radialCylinder_is_helicalStrip {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain) {z:E} (hz:z∈radialCylinder U R):
    c.helicalStripPoint z :=by
  let X:=c.coord.symm (proj4 z)
  have hX:X∈S.U_shell:=c.inverse_mem_shell (hsub hz)
  have hx:c.coord.symm (proj4 (radialScale 0 z))=S.normalProjection X:=
    (c.normalProjection_chart_radialCylinder hR hsub hz).symm
  have hXr:S.r_fn X=z 1:=c.inverse_radius (hsub hz)
  refine ⟨?_,?_,?_⟩
  · rw [←proj4_radialScale_zero]
    exact hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)
  · rw [←hXr];exact S.r_bounds _ hX
  · rw [←proj4_radialScale_zero,hx,←hXr,S.normalProjection_ray hX]
    exact c.coord.map_target (hsub hz)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
