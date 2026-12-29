/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientNormalized5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTensorTypes5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma compact_crossSection (S : CompactT2HorizonShell3) : IsCompact S.crossSectionSet3 := by
  let box : Set (ℝ×ℝ×ℝ) := Icc (-1:ℝ) 1×ˢ (Icc 0 (2*Real.pi)×ˢ Icc 0 (2*Real.pi))
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have heq : S.crossSectionSet3=(fun p : ℝ×ℝ×ℝ => S.chart p.1 p.2.1 p.2.2) '' box := by
    ext q
    constructor
    · intro hq
      obtain ⟨y,hy,a,ha,b,hb,heq⟩ := S.chart_surj_section q hq.1 hq.2
      exact ⟨(y,a,b),⟨hy,ha,hb⟩,heq⟩
    · rintro ⟨p,hp,rfl⟩
      exact S.chart_mem_section p.1 hp.1 p.2.1 p.2.2
  rw [heq]
  exact hb.image S.cont_chart

lemma crossSection_rot (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.crossSectionSet3)
    (a b : ℝ) : rotT2_4 a b q∈S.crossSectionSet3 :=
  ⟨S.rot_invariant_shell a b hq.1,(S.rot_invariant_r a b q hq.1).trans hq.2⟩

lemma hasDerivAt_rotT2_4_path (a b : ℝ) (q : Vec4) (t : ℝ) :
    HasDerivAt (fun u : ℝ => rotT2_4 (u*a) (u*b) q)
      (stationaryTorusGen4 a b (rotT2_4 (t*a) (t*b) q)) t := by
  let p := rotT2_4 (t*a) (t*b) q
  have h := hasDerivAt_rotT2_4_at_zero a b p
  have hγ : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 := h.scomp_of_eq t hγ (by simp : (0:ℝ)=t-t)
  have h0' : HasDerivAt (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p)
      (stationaryTorusGen4 a b p) t := by
    change HasDerivAt (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p) _ t at h0
    simpa using h0
  have heq : (fun u : ℝ => rotT2_4 ((u-t)*a) ((u-t)*b) p)=
      fun u : ℝ => rotT2_4 (u*a) (u*b) q := by
    funext u
    dsimp [p]
    rw [←rotT2_4_add]
    congr 1 <;> ring
  rw [heq] at h0'
  exact h0'

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
