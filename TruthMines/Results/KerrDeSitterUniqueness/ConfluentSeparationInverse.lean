/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentHorizonSeparation
import all TruthMines.Results.KerrDeSitterUniqueness.ConfluentMassBranches
import Mathlib.Tactic

/-! The positive separation parameter has a true continuous inverse
over the full closed mass interval and a smooth inverse on its interior. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} (B : K.MassBranches)
local notation "H" => fixedSpinAreaMassSq Λ J

def separationInterval : Set ℝ := Icc 0 B.coldSeparation
def interiorSeparationInterval : Set ℝ := Ioo 0 B.coldSeparation

structure SeparationInverse where
  level : ℝ→ℝ
  mem : MapsTo level B.separationInterval K.massInterval
  eq : ∀d∈B.separationInterval,B.separation (level d)=d

theorem separationInverse_exists : Nonempty B.SeparationInverse := by
  have he (d:ℝ) : ∃v : ℝ,d∈B.separationInterval→
      v∈K.massInterval ∧ B.separation v=d := by
    by_cases hd:d∈B.separationInterval
    · obtain ⟨v,hv,e⟩:=intermediate_value_Icc' K.mass_levels.2.le
        B.separation_continuous (show d∈Icc (B.separation (H K.n)) (B.separation (H K.c)) by
          rw [B.separation_n_zero]
          exact hd)
      exact ⟨v,fun _=>⟨hv,e⟩⟩
    · exact ⟨0,fun h=>False.elim (hd h)⟩
  choose v hv using he
  exact ⟨⟨v,fun d hd=>(hv d hd).1,fun d hd=>(hv d hd).2⟩⟩

theorem separation_mem {v : ℝ} (hv : v∈K.massInterval) :
    B.separation v∈B.separationInterval := by
  have ha:=B.separation_strictAnti.antitoneOn hv
    (show H K.n∈K.massInterval from ⟨K.mass_levels.2.le,le_rfl⟩) hv.2
  have hb:=B.separation_strictAnti.antitoneOn
    (show H K.c∈K.massInterval from ⟨le_rfl,K.mass_levels.2.le⟩) hv hv.1
  rw [B.separation_n_zero] at ha
  exact ⟨ha,hb⟩

theorem separation_mem_open {v : ℝ} (hv : v∈K.interiorMassInterval) :
    B.separation v∈B.interiorSeparationInterval := by
  have hc : v∈K.massInterval := Ioo_subset_Icc_self hv
  have ha:=B.separation_strictAnti hc
    (show H K.n∈K.massInterval from ⟨K.mass_levels.2.le,le_rfl⟩) hv.2
  have hb:=B.separation_strictAnti
    (show H K.c∈K.massInterval from ⟨le_rfl,K.mass_levels.2.le⟩) hc hv.1
  rw [B.separation_n_zero] at ha
  exact ⟨ha,hb⟩

namespace SeparationInverse
variable {B} (S : B.SeparationInverse)

theorem continuous : ContinuousOn S.level B.separationInterval :=
  continuousOn_compact_inverse isCompact_Icc B.separation_continuous B.separation_strictAnti.injOn S.mem S.eq

theorem left_inv {v : ℝ} (hv : v∈K.massInterval) :
    S.level (B.separation v)=v := by
  have hd:=B.separation_mem hv
  exact B.separation_strictAnti.injOn (S.mem hd) hv (S.eq _ hd)

theorem zero_eq : S.level 0=H K.n := by
  rw [←B.separation_n_zero]
  exact S.left_inv ⟨K.mass_levels.2.le,le_rfl⟩

theorem cold_eq : S.level B.coldSeparation=H K.c :=
  S.left_inv ⟨le_rfl,K.mass_levels.2.le⟩

theorem interior_mem {d : ℝ} (hd : d∈B.interiorSeparationInterval) :
    S.level d∈K.interiorMassInterval := by
  have hdc : d∈B.separationInterval := Ioo_subset_Icc_self hd
  have h := S.mem hdc
  have e := S.eq d hdc
  refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
  · intro h0
    rw [←h0] at e
    exact hd.2.ne e.symm
  · intro h0
    rw [h0,B.separation_n_zero] at e
    exact hd.1.ne e

theorem smooth_at {d : ℝ} (hd : d∈B.interiorSeparationInterval) :
    ContDiffAt ℝ ∞ S.level d ∧ HasDerivAt S.level
      (deriv B.separation (S.level d))⁻¹ d := by
  have hi:=S.interior_mem hd
  have hnear : ∀ᶠ x in 𝓝 d, x∈B.interiorSeparationInterval := isOpen_Ioo.mem_nhds hd
  have hgc := S.continuous.continuousAt (mem_of_superset hnear Ioo_subset_Icc_self)
  have hs : ContDiffAt ℝ ∞ B.separation (S.level d) := B.separation_smooth_at hi
  exact smooth_inverse_at hs (hs.differentiableAt (by simp)).hasDerivAt
    (B.separation_derivative_neg hi).ne hgc (S.eq d (Ioo_subset_Icc_self hd))
    (hnear.mono (fun x hx=>S.eq x (Ioo_subset_Icc_self hx)))

theorem derivative_neg {d : ℝ} (hd : d∈B.interiorSeparationInterval) :
    deriv S.level d<0 := by
  rw [(S.smooth_at hd).2.deriv]
  exact inv_lt_zero.mpr (B.separation_derivative_neg (S.interior_mem hd))

end SeparationInverse
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches
end
