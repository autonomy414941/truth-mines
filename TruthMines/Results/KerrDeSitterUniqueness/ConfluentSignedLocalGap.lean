/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentNariaiSplit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The signed local split produces the physical separation itself as
a smooth coordinate at the double root. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J

private theorem localLevelMass_pos : 0<sqrt (H K.n) :=
  sqrt_pos.mpr (K.mass_levels.1.trans K.mass_levels.2)

theorem localLevelMass_smooth : ContDiffAt ℝ ∞ (fun t=>sqrt (K.localLevel t)) 0 :=
  K.localLevel_smooth.contDiffAt.sqrt
    (by simpa [localLevel] using (K.mass_levels.1.trans K.mass_levels.2).ne')

theorem localLevelMass_derivative_zero : HasDerivAt (fun t=>sqrt (K.localLevel t)) 0 0 := by
  have h := (hasDerivAt_sqrt (show K.localLevel 0≠0 by
    simpa [localLevel] using (K.mass_levels.1.trans K.mass_levels.2).ne')).comp 0
    K.localLevel_derivative_zero
  have h' : HasDerivAt (fun t=>sqrt (K.localLevel t)) ((1/(2*sqrt (K.localLevel 0)))*0) 0 := h
  rw [mul_zero] at h'
  exact h'

theorem localRadius_smooth_at_zero {g : ℝ→ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun t=>fixedSpinRadius Λ (sqrt (K.localLevel t)) (g t)) 0 := by
  have hd : ContDiffAt ℝ ∞ (fun t=>2*sqrt (K.localLevel t)) 0 :=
    contDiffAt_const.mul K.localLevelMass_smooth
  exact (hg.mul (contDiffAt_const.sub (contDiffAt_const.mul hg))).div hd
    (by simpa [localLevel] using mul_ne_zero (by norm_num : (2:ℝ)≠0) K.localLevelMass_pos.ne')

theorem localRadius_derivative_at_zero {g : ℝ→ℝ} {D : ℝ}
    (hg0 : g 0=K.n) (hg : HasDerivAt g D 0) :
    HasDerivAt (fun t=>fixedSpinRadius Λ (sqrt (K.localLevel t)) (g t))
      ((1-2*(Λ/3)*K.n)*D/(2*sqrt (H K.n))) 0 := by
  have hM := K.localLevelMass_derivative_zero.const_mul 2
  have h := (hg.mul ((hg.const_mul (Λ/3)).const_sub 1)).div hM
    (by simpa [localLevel] using mul_ne_zero (by norm_num : (2:ℝ)≠0) K.localLevelMass_pos.ne')
  convert h using 1
  · ext t
    simp [fixedSpinRadius]
  · simp [hg0,localLevel]
    field_simp [K.localLevelMass_pos.ne']
    ring

namespace NariaiSplit
variable {K} (N : K.NariaiSplit)

def leftRadius (t:ℝ) : ℝ := fixedSpinRadius Λ (sqrt (K.localLevel t)) (N.ρ (-t))
def rightRadius (t:ℝ) : ℝ := fixedSpinRadius Λ (sqrt (K.localLevel t)) (N.ρ t)
def signedGap (t:ℝ) : ℝ := (N.rightRadius t-N.leftRadius t)/2

theorem leftRadius_smooth : ContDiffAt ℝ ∞ N.leftRadius 0 := by
  have hneg : ContDiffAt ℝ ∞ (fun t:ℝ=>-t) 0 := contDiffAt_id.neg
  have hn : ContDiffAt ℝ ∞ N.ρ (-(0:ℝ)) := by simpa using N.smooth
  exact K.localRadius_smooth_at_zero (hn.comp (0:ℝ) hneg)

theorem rightRadius_smooth : ContDiffAt ℝ ∞ N.rightRadius 0 :=
  K.localRadius_smooth_at_zero N.smooth

theorem signedGap_zero : N.signedGap 0=0 := by simp [signedGap,leftRadius,rightRadius]

theorem signedGap_smooth : ContDiffAt ℝ ∞ N.signedGap 0 :=
  (N.rightRadius_smooth.sub N.leftRadius_smooth).div_const 2

theorem signedGap_derivative : HasDerivAt N.signedGap
    ((1-2*(Λ/3)*K.n)*(sqrt (K.nariaiRemainder K.n))⁻¹/(2*sqrt (H K.n))) 0 := by
  have d : HasDerivAt (fun t:ℝ=>N.ρ (-t)) (-(sqrt (K.nariaiRemainder K.n))⁻¹) 0 := by
    have hneg : HasDerivAt (fun t:ℝ=>-t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    have hn : HasDerivAt N.ρ (sqrt (K.nariaiRemainder K.n))⁻¹ (-(0:ℝ)) := by simpa using N.derivative
    have h := hn.comp (0:ℝ) hneg
    rw [mul_neg_one] at h
    exact h
  have dl := K.localRadius_derivative_at_zero (show N.ρ (-0)=K.n by simpa using N.zero) d
  have dr := K.localRadius_derivative_at_zero N.zero N.derivative
  convert (dr.sub dl).div_const 2 using 1
  · ext t
    simp [signedGap,rightRadius,leftRadius]
  · ring

theorem signedGap_derivative_pos :
    0<(1-2*(Λ/3)*K.n)*(sqrt (K.nariaiRemainder K.n))⁻¹/(2*sqrt (H K.n)) := by
  exact div_pos (mul_pos (by nlinarith [K.n_mem.2])
    (inv_pos.mpr (sqrt_pos.mpr K.nariaiRemainder_pos))) (mul_pos (by norm_num) K.localLevelMass_pos)

theorem signedGap_inverse_exists :
    ∃τ : ℝ→ℝ,τ 0=0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ ∀ᶠ d in 𝓝 0,N.signedGap (τ d)=d := by
  obtain ⟨τ,h0,hs,_,he⟩:=exists_scalar_smooth_localInverse N.signedGap_smooth
    N.signedGap_derivative (signedGap_derivative_pos (K:=K)).ne'
  rw [N.signedGap_zero] at h0 hs he
  exact ⟨τ,h0,hs,he⟩

theorem signedGap_matches (B : K.MassBranches) : ∀ᶠ t in 𝓝 0,
    K.localLevel t∈K.massInterval ∧
      B.separation (K.localLevel t)=|N.signedGap t| ∧
      (B.blackRadius (K.localLevel t)+B.cosmRadius (K.localLevel t))/2=
        (N.leftRadius t+N.rightRadius t)/2 := by
  filter_upwards [N.match_mass_branches B] with t ht
  obtain ⟨hv,hp,hn⟩:=ht
  have hsep := (B.separation_mem hv).1
  by_cases h : 0≤t
  · obtain ⟨hL,hR⟩:=hp h
    have eL : N.leftRadius t=B.blackRadius (K.localLevel t) := by simp [leftRadius,MassBranches.blackRadius,hL]
    have eR : N.rightRadius t=B.cosmRadius (K.localLevel t) := by simp [rightRadius,MassBranches.cosmRadius,hR]
    have e : N.signedGap t=B.separation (K.localLevel t) := by rw [signedGap,eL,eR,MassBranches.separation]
    exact ⟨hv,by rw [e,abs_of_nonneg hsep],by rw [eL,eR]⟩
  · obtain ⟨hL,hR⟩:=hn (le_of_not_ge h)
    have eL : N.leftRadius t=B.cosmRadius (K.localLevel t) := by simp [leftRadius,MassBranches.cosmRadius,hL]
    have eR : N.rightRadius t=B.blackRadius (K.localLevel t) := by simp [rightRadius,MassBranches.blackRadius,hR]
    have e : N.signedGap t= -B.separation (K.localLevel t) := by rw [signedGap,eL,eR,MassBranches.separation]; ring
    exact ⟨hv,by rw [e,abs_neg,abs_of_nonneg hsep],by rw [eL,eR]; ring⟩

end NariaiSplit
end FixedSpinAreaLevels
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
