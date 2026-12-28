module

public import TruthMines.Results.DihedralPoints.Statement
import TruthMines.Results.DihedralPoints.Asymptotic

/-!
# Proofs for Campana Points of Signature `(2, 2, k)` with `k`-Full Sum
-/

namespace TruthMines.Results.DihedralPoints

private lemma constant_eq {k : ℕ} (hk : 2 ≤ k) :
    constant k = _root_.DihedralPoints.constant k :=
  (_root_.DihedralPoints.asymptotic hk).limUnder_eq

/-- Power-saving asymptotic for `(2, 2, k)` Campana triples with `k`-full sum. -/
public theorem power_saving : Claim.power_saving := by
  intro k δ hk hδ hd
  rw [constant_eq hk]
  exact _root_.DihedralPoints.power_saving hk hδ hd

/-- Strict positivity of the leading asymptotic constant `C_k` for all `k ≥ 2`. -/
public theorem constant_pos : Claim.constant_pos := by
  intro k hk
  rw [constant_eq hk]
  exact _root_.DihedralPoints.constant_pos hk

/-- Normalized asymptotic count for `(2, 2, k)` Campana triples with `k`-full sum. -/
public theorem asymptotic : Claim.asymptotic := by
  intro k hk
  rw [constant_eq hk]
  exact _root_.DihedralPoints.asymptotic hk

end TruthMines.Results.DihedralPoints
