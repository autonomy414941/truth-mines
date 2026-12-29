module

public import TruthMines.Results.ErnstFiberRigidity.Statement
import TruthMines.Results.ErnstFiberRigidity.Frozen

/-! # All null Ernst fibers outside Killing prehorizons are curve covered -/

namespace TruthMines.Results.ErnstFiberRigidity

public theorem null_ernst_fibers : Claim.null_ernst_fibers := by
  intro g U ψ hv hk hs hw t a
  have h := chart_of_volume ⟨hv,hk⟩ hs hw
  change CurveCovered (level g U ψ t a)
  apply covered_of_no_residual
  intro p hp
  have hr := h.reg hp.1
  obtain ⟨Z,hz⟩ := h.regular_lift hr
  exact hp.1.2.2.2.2.2 (prehorizon_of_flat h.toStationary hr hz (h.frozen_flat hp hz))

end TruthMines.Results.ErnstFiberRigidity
