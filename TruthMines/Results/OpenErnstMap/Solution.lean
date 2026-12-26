module

public import TruthMines.Results.OpenErnstMap.Statement
import TruthMines.Results.OpenErnstMap.Image

/-! # Openness at every simultaneous critical point off local prehorizons -/

open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

public theorem critical_ernst_open : Claim.critical_ernst_open := by
  intro g U ψ hv hk hs hw p hp ht hx hd hn
  have h := chart_of_volume ⟨hv,hk⟩ hs hw
  rw [h.sym hp 0 3] at ht
  have hr := h.regular_of_null hp hx ht
  obtain ⟨Z,hz⟩ := h.regular_lift hr
  exact (show Lifted g U ψ p Z from ⟨h,hr,hz,hx⟩).image_radius hd hn

end TruthMines.Results.OpenErnstMap
