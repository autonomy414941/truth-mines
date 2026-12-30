module

public import TruthMines.Results.SupportParity.Statement
import TruthMines.Results.SupportParity.Forms
import TruthMines.Results.SupportParity.Descent

/-! Parity and exceptional detection for a resolution square. -/

public section

namespace TruthMines.Results.SupportParity

theorem form : Claim.form := by
  intro w c X Z T D _ _ _ _ _ _ _ _ G z z'
  exact G.signed_form z z'

theorem injective : Claim.injective := by
  intro w c X Z T D _ _ _ _ _ _ _ _ G
  exact G.push_injective

theorem primitive : Claim.primitive := by
  intro w c X Z T D _ _ _ _ _ _ _ _ G hc
  exact G.odd_disjoint hc

theorem ambient : Claim.ambient := by
  intro w c X Z T D _ _ _ _ _ _ _ _ G P hc
  exact G.odd_ambient P hc

theorem factor : Claim.factor := by
  intro w c X Z T D Y B S _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P E hc
  exact E.split_factor P hc

theorem detect : Claim.detect := by
  intro w c X Z T D Y B S _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P E hc s hs
  exact E.detect_section P hc s hs

theorem bounds : Claim.bounds := by
  intro w c X Z T D Y B S _ _ _ _ _ _ _ _ _ _ _ _ _ _ G P E _ _ hc
  exact ⟨E.resolution_bound P hc, E.exceptional_bound P hc⟩


end TruthMines.Results.SupportParity
