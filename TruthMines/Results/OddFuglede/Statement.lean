module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Statement: Large-Prime and Quadratic-Prime Extensions for Odd Spectral Sizes
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

/-- Complex characters on the cyclic group, with frequencies in the same group. -/
def IsSpectralPair {N : ℕ} (S T : Finset (ZMod N)) : Prop :=
  S.Nonempty ∧ S.card = T.card ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * (((x - y) * t).val : ℂ) / N) = 0

/-- Unique additive factorization. -/
def Tiles {N : ℕ} (S D : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! q : S × D, q.1.val + q.2.val = x

/-- A common translation set for all spatial sets with the prescribed spectrum,
at every cardinality prime to `ℓ`. -/
def Shared (ℓ N : ℕ) : Prop :=
  ∀ T : Finset (ZMod N), ∃ D : Finset (ZMod N),
    ∀ S, IsSpectralPair S T → ¬ ℓ ∣ S.card → Tiles S D

/-- Starting at `R`, adjoin any finite sequence of odd prime powers, each
prime larger than the preceding odd order. -/
inductive Extensions (R : ℕ) : ℕ → Prop where
  | start : Extensions R R
  | adjoin {S p : ℕ} (e : Extensions R S) (hp : p.Prime) (ho : 2 < p) (hlt : S < p)
      (n : ℕ) : Extensions R (p ^ n * S)

/-- Every spectrum of prescribed cardinality `k` in `ZMod N` admits a single translation
set tiling `ZMod N` simultaneously with every spatial partner of that spectrum. -/
def SharedSize (k N : ℕ) : Prop :=
  ∀ T : Finset (ZMod N), T.card = k →
    ∃ D : Finset (ZMod N), ∀ S, IsSpectralPair S T → Tiles S D

/-- Starting at odd cardinality `k₀` and odd order `R`, adjoin any finite sequence of
coprime odd prime powers `p^n` in the quadratic regime `S < p^2` and
`(S + p)^2 < 4 * p^2 * k`, scaling both the odd order and the spectral cardinality
by `p^n` at each step. -/
inductive QuadraticExtensions (k₀ R : ℕ) : ℕ → ℕ → Prop where
  | start : QuadraticExtensions k₀ R k₀ R
  | adjoin {k S p : ℕ} (e : QuadraticExtensions k₀ R k S)
      (hp : p.Prime) (ho : 2 < p) (hcop : p.Coprime S) (hlt : S < p ^ 2)
      (hgt : (S + p) ^ 2 < 4 * p ^ 2 * k) (n : ℕ) :
      QuadraticExtensions k₀ R (p ^ n * k) (p ^ n * S)

/-- Adjoining any power of `p` costs only the prime-to-`ℓ` part of the old order. -/
def Claim.shared_adjoin : Prop :=
  ∀ {p R ℓ a : ℕ}, ℓ.Prime → p.Prime → 2 < p → ℓ.Coprime p → ℓ.Coprime R → 0 < R → R < p →
    Shared ℓ (ℓ ^ a * R) → ∀ n : ℕ, Shared ℓ (ℓ ^ a * (p ^ n * R))

/-- The odd part alone controls the prime comparison, even if the power of two
in the order is arbitrarily large. -/
def Claim.odd_extension_iff : Prop :=
  ∀ {R p : ℕ}, p.Prime → 2 < p → Odd R → R < p → ∀ a n : ℕ,
    Shared 2 (2 ^ a * (p ^ n * R)) ↔ Shared 2 (2 ^ a * R)

/-- Unconditional cyclic spectral-to-tiling families with an unbounded number of
repeated primes and no comparison with the power of two. -/
def Claim.odd_spectral_to_tile : Prop :=
  ∀ {S q r a n : ℕ}, q.Prime → r.Prime → 2 < q → 2 < r → q ≠ r →
    Extensions (r * q ^ n) S → ∀ T : Finset (ZMod (2 ^ a * S)),
      ∃ D : Finset (ZMod (2 ^ a * S)), ∀ A, IsSpectralPair A T → Odd A.card →
        Tiles A D ∧ A.card ∣ S

/-- In `ZMod (2^a * (p^n * R))` with `R` odd, `p` an odd prime coprime to `R`, and `R < p^2`,
every spectral set of odd cardinality above `(p^n * (R + p)^2) / (4 * p^2)` has cardinality
divisible by `p^n`. -/
def Claim.quadratic_pow_dvd_card : Prop :=
  ∀ {p R a n : ℕ}, p.Prime → 2 < p → Odd R → p.Coprime R → R < p ^ 2 →
    ∀ {S T : Finset (ZMod (2 ^ a * (p ^ n * R)))}, IsSpectralPair S T →
      Odd S.card → p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * S.card →
      p ^ n ∣ S.card

/-- Adjoining `p^n` with `p.Coprime R` and `R < p^2` preserves and reflects the
prescribed-size common-complement property when `(R + p)^2 < 4 * p^2 * k₀`. -/
def Claim.quadratic_extension_iff : Prop :=
  ∀ {p R k₀ : ℕ}, p.Prime → 2 < p → Odd R → p.Coprime R → R < p ^ 2 →
    Odd k₀ → (R + p) ^ 2 < 4 * p ^ 2 * k₀ → ∀ a n : ℕ,
      SharedSize (p ^ n * k₀) (2 ^ a * (p ^ n * R)) ↔ SharedSize k₀ (2 ^ a * R)

/-- Prescribed-size cyclic spectral-to-tiling and common-complement theorem for
large-prime followed by quadratic-prime extensions. -/
def Claim.quadratic_spectral_to_tile : Prop :=
  ∀ {q r m R k₀ k S a : ℕ}, q.Prime → r.Prime → 2 < q → 2 < r → q ≠ r →
    Extensions (r * q ^ m) R → Odd k₀ → QuadraticExtensions k₀ R k S →
    ∀ T : Finset (ZMod (2 ^ a * S)), T.card = k →
      ∃ D : Finset (ZMod (2 ^ a * S)), ∀ A, IsSpectralPair A T →
        Tiles A D ∧ A.card ∣ S

/-- Single quadratic step over any `Shared 2 (2^a * R)` base without assuming `p^n ∣ T.card`. -/
def Claim.quadratic_step_spectral_to_tile : Prop :=
  ∀ {R p a n : ℕ}, Shared 2 (2 ^ a * R) → Odd R → p.Prime → 2 < p →
    p.Coprime R → R < p ^ 2 →
    ∀ T : Finset (ZMod (2 ^ a * (p ^ n * R))),
      Odd T.card → p ^ n * (R + p) ^ 2 < 4 * p ^ 2 * T.card →
      ∃ D : Finset (ZMod (2 ^ a * (p ^ n * R))), ∀ A, IsSpectralPair A T →
        Tiles A D ∧ p ^ n ∣ A.card ∧ A.card ∣ p ^ n * R

/-- Prescribed-size instance in `ZMod (2^a * (73^n * 405))`. -/
def Claim.quadratic_example_73_405 : Prop :=
  ∀ a n : ℕ,
    (∃ S T : Finset (ZMod (2 ^ a * (73 ^ n * 405))),
      T.card = 73 ^ n * 45 ∧ IsSpectralPair S T) ∧
    ∀ {k₀ : ℕ}, Odd k₀ → 11 ≤ k₀ →
      ∀ T : Finset (ZMod (2 ^ a * (73 ^ n * 405))), T.card = 73 ^ n * k₀ →
        ∃ D : Finset (ZMod (2 ^ a * (73 ^ n * 405))), ∀ A, IsSpectralPair A T →
          Tiles A D ∧ A.card ∣ 73 ^ n * 405

end TruthMines.Results.OddFuglede
