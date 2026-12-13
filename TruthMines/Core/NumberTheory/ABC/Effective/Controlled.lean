-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Effective.Controlled, Effective.Price.Obstruction.
module

public import TruthMines.Core.NumberTheory.ABC.Effective.Params
public import TruthMines.Core.NumberTheory.ABC.Probes
public import TruthMines.Core.NumberTheory.ABC.Cost.Data

/-!
# Control conditions for probes

Shared by the statement of our version of the one-target
criterion and the statement of the underlying price obstruction.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Effective

open ABC NumberField
open Real (log)

/-- Conditions on a system of probes indexed by one target and its cheap
replacements. In particular: a price saving at the target, and congruences
for each replacement at its indexing prime. -/
structure Controlled (P : Params) {K : Type} [Field K] [NumberField K]
    (d : LooseProbeData K P.σ P.Label) : Prop where
  height : d.h = P.height
  row : log (Fintype.card d.Row) ≤ P.X ^ 5
  col : log (Fintype.card d.Col) ≤ P.X ^ 5
  saving : d.Saves none
  congr (ℓ : P.primes) (l : d.Alt) (r : d.Row) (c : d.Col) :
    (ℓ.val : 𝓞 K) ∣ d.probe none l r c - d.probe (some ℓ) l r c

end TruthMines.Core.NumberTheory.ABC.Effective
end

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC.Effective.Price
open ABC

/-- Incompatibility of decoding, saving at one target and a supply
of cheaper congruent replacements. -/
def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end TruthMines.Core.NumberTheory.ABC.Effective.Price
