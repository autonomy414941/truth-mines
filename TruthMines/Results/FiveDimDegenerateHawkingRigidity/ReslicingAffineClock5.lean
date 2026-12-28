/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingSecondPrimitive5
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar

@[expose] public noncomputable section

open Filter Function Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma smallerNativeShell_rot (S : CompactT2HorizonShell3) {q : Vec4}
    (hq : q∈smallerNativeShell S) (a b : ℝ) :
    rotT2_4 a b q∈smallerNativeShell S :=
  ⟨S.rot_invariant_shell a b hq.1,by
    change S.r_fn (rotT2_4 a b q)∈Ioo (-S.r₀/2) (S.r₀/2)
    rw [S.rot_invariant_r a b q hq.1]; exact hq.2⟩

lemma retractSection_drift (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell)
    (Ω₁ Ω₂ : ℝ) :
    fderiv ℝ (retractSection S) q (stationaryTorusGen4 Ω₁ Ω₂ q)=
      stationaryTorusGen4 Ω₁ Ω₂ (retractSection S q) := by
  have hd := ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hrot := hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ q
  have hd' : DifferentiableAt ℝ (retractSection S) (rotT2_4 ((0:ℝ)*Ω₁) ((0:ℝ)*Ω₂) q) := by
    simpa [rotT2_4_zero] using hd
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hrot
  have h1' : HasDerivAt (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q))
      (fderiv ℝ (retractSection S) q (stationaryTorusGen4 Ω₁ Ω₂ q)) 0 := by
    change HasDerivAt (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q)) _ 0 at h1
    simpa [rotT2_4_zero] using h1
  have he : (fun t : ℝ => retractSection S (rotT2_4 (t*Ω₁) (t*Ω₂) q))=
      fun t => rotT2_4 (t*Ω₁) (t*Ω₂) (retractSection S q) :=
    funext fun t => retractSection_rot S hq _ _
  rw [he] at h1'
  exact h1'.unique (hasDerivAt_rotT2_4_at_zero Ω₁ Ω₂ (retractSection S q))

lemma nativeSecondPrimitive_drift_all {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {q : Vec4} (hq : q∈smallerNativeShell S) :
    ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q := by
  have hU := smallerNativeShell_open S
  have hKU := section_subset_smallerNativeShell S
  have hrs : ContDiffOn ℝ (⊤ : ℕ∞) (retractSection S) (smallerNativeShell S) :=
    (retractSection_smooth S).mono (fun _ h => h.1)
  unfold ambientDrift
  rw [fderiv_radial_comp hU hKU (retractSection_on_smallerNativeShell S) hrs hw hwr hq,
    ContinuousLinearMap.comp_apply,retractSection_drift S hq.1]
  exact (hwd _ (retractSection_mem S hq.1)).trans (congr_arg (fun a : ℝ => 1-a) (radialConstantA_retract S g hq.1))

/-- New affine horizon coordinate preserving the stationary generator. -/
def affineClock (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (u : ℝ) (q : Vec4) : ℝ :=
  u+w (rotT2_4 (-u*Ω₁) (-u*Ω₂) q)

lemma affineClock_equivariant (w : Vec4→ℝ) (Ω₁ Ω₂ u s : ℝ) (q : Vec4) :
    affineClock w Ω₁ Ω₂ (u+s) (rotT2_4 (s*Ω₁) (s*Ω₂) q)=
      affineClock w Ω₁ Ω₂ u q+s := by
  unfold affineClock
  rw [←rotT2_4_add]
  have h1 : -(u+s)*Ω₁+s*Ω₁= -u*Ω₁ := by ring
  have h2 : -(u+s)*Ω₂+s*Ω₂= -u*Ω₂ := by ring
  rw [h1,h2]
  ring

lemma affineClock_hasDerivAt {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {q : Vec4} (hq : q∈smallerNativeShell S) (u : ℝ) :
    HasDerivAt (fun t => affineClock w Ω₁ Ω₂ t q)
      (radialConstantA S g (rotT2_4 (-u*Ω₁) (-u*Ω₂) q)) u := by
  let p := rotT2_4 (-u*Ω₁) (-u*Ω₂) q
  have hp : p∈smallerNativeShell S := smallerNativeShell_rot S hq _ _
  have hr0 := hasDerivAt_rotT2_4_path (-Ω₁) (-Ω₂) q u
  have hr : HasDerivAt (fun t : ℝ => rotT2_4 (-t*Ω₁) (-t*Ω₂) q)
      (-stationaryTorusGen4 Ω₁ Ω₂ p) u := by
    have he (x : Vec4) : stationaryTorusGen4 (-Ω₁) (-Ω₂) x= -stationaryTorusGen4 Ω₁ Ω₂ x := by
      ext i; fin_cases i <;> simp [stationaryTorusGen4,mkVec4]
    simpa [p,mul_neg,neg_mul,he] using hr0
  have hd := ((hw.contDiffAt ((smallerNativeShell_open S).mem_nhds hp)).differentiableAt (by simp))
  have h := (hasDerivAt_id u).add (hd.hasFDerivAt.comp_hasDerivAt u hr)
  change HasDerivAt (fun t => affineClock w Ω₁ Ω₂ t q)
    (1+fderiv ℝ w p (-stationaryTorusGen4 Ω₁ Ω₂ p)) u at h
  rw [map_neg,show fderiv ℝ w p (stationaryTorusGen4 Ω₁ Ω₂ p)=1-radialConstantA S g p from
    nativeSecondPrimitive_drift_all hw hwr hwd hp] at h
  convert h using 1
  ring

lemma affineClock_orderIso {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {q : Vec4} (hq : q∈smallerNativeShell S) :
    StrictMono (fun u => affineClock w Ω₁ Ω₂ u q) ∧ Surjective (fun u => affineClock w Ω₁ Ω₂ u q) := by
  have hd (u : ℝ) := affineClock_hasDerivAt hw hwr hwd hq u
  have hpos (u : ℝ) : 0<radialConstantA S g (rotT2_4 (-u*Ω₁) (-u*Ω₂) q) := by
    unfold radialConstantA ambientNormalizedA
    positivity
  have hm : StrictMono (fun u => affineClock w Ω₁ Ω₂ u q) :=
    strictMono_of_deriv_pos fun u => by rw [(hd u).deriv]; exact hpos u
  have hc : Continuous (fun u => affineClock w Ω₁ Ω₂ u q) :=
    continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨M,hM⟩ := (compact_crossSection S).exists_bound_of_continuousOn
    (hw.continuousOn.mono (section_subset_smallerNativeShell S))
  have hb (u : ℝ) : |w (rotT2_4 (-u*Ω₁) (-u*Ω₂) q)|≤M := by
    have hq' := smallerNativeShell_rot S hq (-u*Ω₁) (-u*Ω₂)
    rw [←hwr _ hq']
    exact hM _ (retractSection_mem S hq'.1)
  have ht : Tendsto (fun u => affineClock w Ω₁ Ω₂ u q) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a+M)] with u hu
    unfold affineClock
    linarith [(abs_le.mp (hb u)).1]
  have hb' : Tendsto (fun u => affineClock w Ω₁ Ω₂ u q) atBot atBot := by
    refine tendsto_atBot.2 fun a => ?_
    filter_upwards [eventually_le_atBot (a-M)] with u hu
    unfold affineClock
    linarith [(abs_le.mp (hb u)).2]
  exact ⟨hm,hc.surjective ht hb'⟩

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
