/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearTwist5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- A fixed point of the full torus action cannot lie on a smooth
invariant signed-distance shell: its invariant Euclidean unit
normal would have to be zero. This includes the axis endpoints. -/
lemma shell_point_nonzero5 (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell) :
    q≠0 := by
  intro h
  subst q
  have he := S.gradR4_rotT2_4 Real.pi Real.pi hq
  have hrot (v : Vec4) : rotT2_4 Real.pi Real.pi v= -v := by
    ext i; fin_cases i <;> simp [rotT2_4,mkVec4,Real.cos_pi,Real.sin_pi]
  rw [hrot,hrot,neg_zero] at he
  have hz : S.gradR4 0=0 := by
    ext i
    have hi := congr_arg (fun v : Vec4=>v i) he
    change S.gradR4 0 i= -S.gradR4 0 i at hi
    change S.gradR4 0 i=0
    linarith
  have hn := S.inner_gradR4_self hq
  rw [hz,inner_zero_left] at hn
  norm_num at hn

/-- For an irrational slope with nonzero first frequency, the actual
stationary angular vector is nowhere zero on the shell. -/
lemma nativeStationaryTorus_nonzero5 (S : CompactT2HorizonShell3) {Ω₁ Ω₂ : ℝ}
    (hΩ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.U_shell) :
    stationaryTorusGen4 Ω₁ Ω₂ q≠0 := by
  have hΩ₂ : Ω₂≠0 := by
    intro h
    rw [h,zero_div] at hIrr
    norm_num at hIrr
  intro he
  apply shell_point_nonzero5 S hq
  have h0 := congr_arg (fun w : Vec4=>w 0) he
  have h1 := congr_arg (fun w : Vec4=>w 1) he
  have h2 := congr_arg (fun w : Vec4=>w 2) he
  have h3 := congr_arg (fun w : Vec4=>w 3) he
  simp [stationaryTorusGen4,mkVec4,hΩ,hΩ₂] at h0 h1 h2 h3
  ext i; fin_cases i <;> simp_all

lemma nativeStationaryTorus_spacelike5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ : Ω₁≠0)
    (hIrr : Irrational (Ω₂/Ω₁)) {q : Vec4} (hq : q∈S.crossSectionSet3) :
    0<quadForm5 (g (embed4_5 0 q)) (embed4_5 0 (stationaryTorusGen4 Ω₁ Ω₂ q)) := by
  apply D.section_spacelike q hq
  · have he : stationaryTorusGen4 Ω₁ Ω₂ q=Ω₁ • orbitGenerator4 0 q+Ω₂ • orbitGenerator4 1 q := by
      rw [orbitGenerator4_coord,orbitGenerator4_coord]
      ext i; fin_cases i <;> simp [stationaryTorusGen4,mkVec4]
    rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      orbitGenerator4_tangent S hq 0,orbitGenerator4_tangent S hq 1]
    ring
  · exact nativeStationaryTorus_nonzero5 S hΩ hIrr hq.1

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
