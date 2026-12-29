module
public import WCCResearch.FrontTransfer
public import TruthMines.Results.VacuumTrappedSurfaces.MaximalVacuumDevelopment

/-!
# Witnesses for censorship in the native 4D development theory

For each length one may use any globally hyperbolic vacuum development of the
marked initial datum. Its duration and its manifold can depend on the length.
The reference is one fixed cut of the original datum.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment

theorem native_exists (a : Data) :
    ∃ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D :=
  choquet_bruhat_geroch_mghd_exists a.datum

theorem trial_to_maximal {a : Data} {D E : Development a}
    (he : IsMaximalDevelopment.{0,0,0,0,0} E)
    {R : Cut a} {n : ℕ} (h : trial D R n) : trial E R n := by
  obtain ⟨_,hι,_⟩ := choquet_bruhat_geroch_mghd_extends he D
  exact Transfer.trial_of_embedding hι h

theorem verified_iff_witness (a : Data) (R : Cut a) (n : ℕ) :
    verifiedTrial a R n ↔ ∃ D : Development a, trial D R n := by
  constructor
  · rintro ⟨⟨D,hd⟩,h⟩
    exact ⟨D,h D hd⟩
  · rintro ⟨D,h⟩
    exact ⟨native_exists a,fun _ he => trial_to_maximal he h⟩

theorem complete_to_censored {a : Data} {D : Development a}
    (h : completeFutureNullInfinity D) : censored a := by
  obtain ⟨R,hr⟩ := (complete_iff_trials D).mp h
  exact censored_of_trials a R (fun n => (verified_iff_witness _ _ _).mpr ⟨D,hr n⟩)

theorem censored_iff_oneDevelopment (a : Data) :
    censored a ↔ ∃ D : Development a, completeFutureNullInfinity D := by
  constructor
  · rintro ⟨⟨D,hd⟩,h⟩
    exact ⟨D,h D hd⟩
  · rintro ⟨D,h⟩
    exact complete_to_censored h

theorem censored_iff_oneReference (a : Data) :
    censored a ↔ ∃ R : Cut a, ∀ n, ∃ D : Development a, trial D R n := by
  constructor
  · intro h
    obtain ⟨D,hd⟩ := (censored_iff_oneDevelopment a).mp h
    obtain ⟨R,hr⟩ := (complete_iff_trials D).mp hd
    exact ⟨R,fun n => ⟨D,hr n⟩⟩
  · rintro ⟨R,h⟩
    exact censored_of_trials a R (fun n => (verified_iff_witness _ _ _).mpr (h n))

theorem claim_iff_native :
    Claim.weakCosmicCensorship ↔
    ∀ᶠ a in residual Data, ∃ R : Cut a, ∀ n, ∃ D : Development a, trial D R n := by
  rw [claim_iff_residual]
  exact eventually_congr (Eventually.of_forall censored_iff_oneReference)

end Weighted
end TruthMines.Results.WeakCosmicCensorship
