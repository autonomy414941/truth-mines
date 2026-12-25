/-
Adapted from Green24/SharpGate.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.GateCombine
public import TruthMines.Results.AffineTriples.GateEstimate
public import TruthMines.Results.AffineTriples.GateTri

/-! # Boundary comparison for the high-price scalar problem -/

@[expose] public section

namespace TruthMines.Results.AffineTriples

/-- The aggregate comparison holds at the large-minority boundary and
whenever the gap is nonpositive with a strictly positive minority. -/
theorem gate (f : PhiFacts) : Gate := by
  intro a b t y z ha hb hta htb ht hty hz hzy h
  have H := GateClip.from_clipping f GateClip.estimate GateClip.combine ha hb hta htb ht hty hz hzy h
  refine H.trans (add_le_add le_rfl (max_le_max le_rfl (sub_le_self _ ?_)))
  have hy := ht.trans_le hty
  positivity

end TruthMines.Results.AffineTriples
