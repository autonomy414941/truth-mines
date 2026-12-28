module

public import TruthMines.Results.NullFaceAttachment.Aligned
public import TruthMines.Results.NullFaceAttachment.NativeWeak
public import TruthMines.Results.NullFaceAttachment.Analytic
public import TruthMines.Results.NullFaceAttachment.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Local uniqueness and the patch obstruction in a continuous spacetime extension -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

theorem attachment : Claim.null_face_in_spacetime := by
  intro M _ _ _ N _ _ _ _ _ G G' ι g Φ γ H h hγ
  obtain ⟨c,hc,k,C,hk,hz,hz',hC,ht,ho⟩ := aligned H h hγ
  constructor
  · rintro ⟨D,hD,hg⟩ hl
    exact join_chart H hc hk hz hz' (geometry (hC.trans (le_max_left C D))
      (optical_mono hg (zero_lt_one.trans_le hD) (le_max_right C D))
      (target_mono ht (zero_lt_one.trans_le hC) (le_max_left C D)) ho hl)
  intro ha
  obtain ⟨ha',he⟩ := patch_energy hC ht ho ha
  exact ⟨join_chart H hc hk hz hz' ha',fun hw => he (one_sided H hc hk hw)⟩

end Atlas

end TruthMines.Results.NullFaceAttachment
