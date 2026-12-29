module

public import TruthMines.Results.PeriodCodimension.Statement
import TruthMines.Results.PeriodCodimension.Propagation

/-! The product and rank bounds for the polynomial ring. -/

public section

namespace TruthMines.Results.PeriodCodimension

theorem productGap : Claim.productGap := by
  intro σ K _ _ _ a b U V hu hv
  exact product_gap hu hv

theorem periodRanks : Claim.periodRanks := by
  intro σ K _ _ _ a d N j T φ hd hN ht hp
  induction j with
  | zero =>
    simpa using base_bound a d N T (φ 0) hd ht
  | succ j ih =>
    exact next_bound a d N j T _ (φ (j+1)) hN (ht.trans (slice_le _ _ _))
      (slice_le (φ j) a (N+j*d-a)) (hp j (Nat.lt_succ_self j))
      (ih (fun i hi => hp i (Nat.lt_succ_of_lt hi)))

end TruthMines.Results.PeriodCodimension
