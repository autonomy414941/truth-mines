-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Seed, Obstruction.
module

public import TruthMines.Core.NumberTheory.ABC.Scale
public import TruthMines.Core.NumberTheory.ABC.Probes
public import TruthMines.Core.NumberTheory.ABC.Witt.Defs

/-!
# Inputs for the finite obstruction
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ABC

/-- Small integer vectors at separated heights, as in Theorem
'Finite obstruction' (i), at scale `σ`. We choose a power of two `Q`
big enough for polarization, and `σ.n` divisible by `Q^2`. There is no
upper bound on `Q` or `n`; in particular `k` can be fixed before these. -/
structure Seed (σ : Scale) where
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Dimension of the integer-vector input. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  /-- Power of two big enough for the sign design. -/
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  /-- Digit parameter. -/
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  /-- Integer inputs. -/
  z : Fin σ.N → Axis → ℤ
  /-- Heights. -/
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)

attribute [instance] Seed.axisFin Seed.axisDec Seed.axisNe

end TruthMines.Core.NumberTheory.ABC
end
end

/-!
# Statement of the finite obstruction

This formulation fixes all the parameters of Theorem 'Finite obstruction'
except for the internal cutoffs on `T` and `p`. Our constants are deliberately
generous: e.g. `k ≥ exp(S^225)`. We always use a Witt length `s ≥ 10^6`.

Other minor differences:

* We allow any number field `K`, not necessarily totally imaginary;
  for Theorem A we use `ℚ`.
* One may use arbitrary reductions into `𝔽_p`; bad primes do not matter.
* Alternative row blocks need only be disjoint from the first.
* Full rank is not a hypothesis here.
* Arbitrarily large values of `T` suffice.

See the modules defining `Scale`, `Seed`, `ProbeData`, and `HasCert` for
details of the respective conventions.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ABC
open NumberField Filter

/-- Polynomial certificates as in Theorem 'Finite obstruction' (iii). -/
def Seed.Certified {σ : Scale} (seed : Seed σ) {K : Type} [Field K] [NumberField K]
    (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* ZMod p) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => (seed.z i x : Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (seed.s - 1))
      (σ.rho * T * (p : ℝ) ^ (seed.s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def Seed.GivesProbes {σ : Scale} (seed : Seed σ) (K : Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * seed.H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
          seed.Certified T d red

/-- Finite obstruction. -/
def FiniteObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    ¬ seed.GivesProbes K

end TruthMines.Core.NumberTheory.ABC
