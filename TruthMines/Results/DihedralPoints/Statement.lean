module

public import Mathlib.Topology.Order.Basic
public import TruthMines.Core.NumberTheory.Campana.Powerful
public import TruthMines.Core.NumberTheory.ABC.Effective.Statement

/-!
# Statements for Campana Points of Signature `(2, 2, k)` with `k`-Full Sum

Defines `Good`, `triples`, `degree`, `radiusPower`, `heightPower`, `gain`, and the asymptotic
constant `constant` (defined via `limUnder` to keep `Statement.lean` independent of proof modules;
`Solution.lean` proves `constant k = _root_.DihedralPoints.constant k` for all `2 ≤ k`).

Declares the three headline claims:

* `Claim.power_saving`
* `Claim.constant_pos`
* `Claim.asymptotic`
-/

@[expose] public section

open Filter Finset TruthMines.Core.NumberTheory.ABC.Effective
open TruthMines.Core.NumberTheory.Campana (Full index)
open scoped Classical Topology

noncomputable section

namespace DihedralPoints

def Good (k : ℕ) (t : RawTriple) : Prop :=
  TruthMines.Core.NumberTheory.ABC.Effective.Admissible t ∧ Full 2 t.1 ∧ Full 2 t.2.1 ∧ Full k t.2.2

def triples (k : ℕ) (B : ℝ) : Finset RawTriple :=
  let s := range (⌊B⌋₊+1)
  (s ×ˢ s ×ˢ s).filter fun t => Good k t ∧ (t.2.2 : ℝ) ≤ B

def gain (k : ℕ) := (index k : ℝ)⁻¹

def degree (k : ℕ) := 2*k+3 + (k+2)*(2*k+7)

/-- At parameter T the radius in the count is T to this power. -/
def radiusPower (k : ℕ) := 2 * (degree k + 4)

def heightPower (k : ℕ) := radiusPower k * (2*k)

end DihedralPoints

namespace TruthMines.Results.DihedralPoints

open _root_.DihedralPoints

/-- Leading asymptotic constant `C_k` for `(2, 2, k)` Campana triples with `k`-full sum. -/
def constant (k : ℕ) : ℝ :=
  limUnder atTop (fun B : ℝ => (#(triples k B) : ℝ) / B^(1/(k : ℝ)))

/-- Power-saving asymptotic for `(2, 2, k)` Campana triples with `k`-full sum. -/
def Claim.power_saving : Prop :=
  ∀ {k : ℕ} {δ : ℝ}, 2 ≤ k → 0 < δ → heightPower k * δ < gain k →
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples k B) : ℝ) - constant k * B^(1/(k : ℝ))| ≤ K * B^(1/(k : ℝ)-δ)

/-- Strict positivity of the leading asymptotic constant `C_k` for all `k ≥ 2`. -/
def Claim.constant_pos : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → 0 < constant k

/-- Normalized asymptotic count for `(2, 2, k)` Campana triples with `k`-full sum. -/
def Claim.asymptotic : Prop :=
  ∀ {k : ℕ}, 2 ≤ k →
    Tendsto (fun B : ℝ => (#(triples k B) : ℝ) / B^(1/(k : ℝ))) atTop (𝓝 (constant k))

end TruthMines.Results.DihedralPoints

end
