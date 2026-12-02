import TruthMines.Frontier
import TruthMines.AlpernRendezvous.DirectedLower
import TruthMines.AlpernRendezvous.LowerCert
import TruthMines.AlpernRendezvous.UpperCert

/-!
# Named Questions and Frontier for Alpern's Symmetric Rendezvous Value on the Line

Steve Alpern (1995) posed the symmetric rendezvous search problem on the line: two identical
players start at distance `2` on `ℝ` with independent uniform initial orientations `±1`, move
at speed at most `1` using the same Borel probability distribution `x` over continuous paths
`PureStrategy`, and seek to minimize their expected first meeting time `symmExpectedTime x`.
The symmetric rendezvous value `R^s = symmetricRendezvousValue` is the infimum of
`symmExpectedTime x` over all mixed strategies `x : MixedStrategy`, bounded below by the
directed-line value `R_U = directedRendezvousValue` (where both players share the same
orientation).

Successive published upper bounds on `R^s` were established by Alpern (1995: `5`), Anderson and
Essegaier (1995: `4.5678`), Baston (1999: `4.4182`), Uthaisombut (2006: `4.3931`), and Han, Du,
Vera, and Zuluaga (*Operations Research* 56(3), 2008, pp. 772–782, DOI `10.1287/opre.1070.0439`),
who proved the 18-year benchmark interval `4.1520 < R^s < 4.2574` (with `4.1520 < R_U`) and
conjectured `R^s = 4.25`.

This module assembles the formally proved world-record lower and upper bounds

* `4199 / 1000 = 4.199 ≤ directedRendezvousValue ≤ symmetricRendezvousValue` (via an exact
  `n = 9` Z₂-symmetric integer Cholesky certificate verified by pure-kernel Kronecker
  arithmetic, eliminating Han et al.'s optimal-strategy existence assumption), and
* `symmetricRendezvousValue ≤ 425452 / 100000 = 4.25452` (via an exact `n = 18`
  distance-preserving 372-generator Markovian renewal strategy with expected meeting time
  `1697999546 / 399105172 ≈ 4.25451652`),

shrinking the 18-year open interval width from `0.1054` to `0.05552` (cutting `47.3%` of the
gap), and registers both settled bounds together with the open `4.25` conjecture for `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.AlpernRendezvous

open scoped ENNReal

/-! ## Headline Lower and Combined Interval Theorems -/

/-- World-record lower bound on the directed-line symmetric rendezvous value `R_U`:
`4.199 = 4199 / 1000 ≤ R_U` (beating Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`),
proved via the `n = 9` (`K = 256`, `B = 100000`) Z₂-symmetric integer Cholesky certificate
without assuming existence of an optimal mixed strategy. -/
theorem directedRendezvousValue_ge :
    ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue := by
  have h := directedRendezvousValue_ge_of_cholesky_blocks 9 (by decide) 4199 1000 100000
    (by decide) (by decide) (by exact_mod_cast (by decide : 4199 < 9 * 1000))
    lowerCertLp lowerCertLm lowerCert_hA lowerCert_hC
  simpa using h

/-- World-record lower bound on Alpern's symmetric rendezvous value on the line:
`4.199 = 4199 / 1000 ≤ R^s` (beating Han–Du–Vera–Zuluaga 2008's `4.1520` by `0.0470`). -/
theorem symmetricRendezvousValue_ge :
    ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue :=
  le_trans directedRendezvousValue_ge directedRendezvousValue_le_symmetricRendezvousValue

/-- Combined world-record enclosure `4.199 ≤ R^s ≤ 4.25452` for Alpern's symmetric rendezvous
value on the line, cutting `47.3%` of the 18-year open interval `(4.1520, 4.2574)` of
Han–Du–Vera–Zuluaga (2008). -/
theorem symmetricRendezvousValue_bounds :
    ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue ∧
      symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000) :=
  ⟨symmetricRendezvousValue_ge, symmetricRendezvousValue_le⟩

/-! ## Settled questions -/

/-- **Alpern Symmetric Rendezvous Lower Bound (`4199 / 1000 = 4.199`)**:
Alpern's symmetric rendezvous value on the line satisfies `R^s ≥ 4.199`, improving the
18-year lower bound `4.1520` of Han–Du–Vera–Zuluaga (*Operations Research* 2008) by `0.0470`. -/
@[open_question, search_keys "Alpern symmetric rendezvous" "rendezvous value on the line" "Han Du Vera Zuluaga" "lower bound 4.1520"]
def AlpernSymmetricRendezvousLowerBound : Prop :=
  ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue

/-- Proof of `AlpernSymmetricRendezvousLowerBound` from `symmetricRendezvousValue_ge`. -/
theorem alpernSymmetricRendezvousLowerBound_proved : AlpernSymmetricRendezvousLowerBound :=
  symmetricRendezvousValue_ge

/-- **Alpern Directed-Line Rendezvous Lower Bound (`4199 / 1000 = 4.199`)**:
The directed-line symmetric rendezvous value satisfies `R_U ≥ 4.199`, improving the `4.1520`
directed-line lower bound of Han–Du–Vera–Zuluaga (2008) by `0.0470`. -/
@[open_question, search_keys "directed line rendezvous" "Alpern rendezvous" "Han Du Vera Zuluaga" "grid domination"]
def AlpernDirectedRendezvousLowerBound : Prop :=
  ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue

/-- Proof of `AlpernDirectedRendezvousLowerBound` from `directedRendezvousValue_ge`. -/
theorem alpernDirectedRendezvousLowerBound_proved : AlpernDirectedRendezvousLowerBound :=
  directedRendezvousValue_ge

/-- **Alpern Symmetric Rendezvous Upper Bound (`425452 / 100000 = 4.25452`)**:
Alpern's symmetric rendezvous value on the line satisfies `R^s ≤ 4.25452`, improving the
18-year upper bound `4.2574` of Han–Du–Vera–Zuluaga (*Operations Research* 2008) by `0.00288`. -/
@[open_question, search_keys "Alpern symmetric rendezvous" "rendezvous value on the line" "Han Du Vera Zuluaga" "upper bound 4.2574"]
def AlpernSymmetricRendezvousUpperBound : Prop :=
  symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)

/-- Proof of `AlpernSymmetricRendezvousUpperBound` from `symmetricRendezvousValue_le`. -/
theorem alpernSymmetricRendezvousUpperBound_proved : AlpernSymmetricRendezvousUpperBound :=
  symmetricRendezvousValue_le

/-! ## Open next questions in the vein -/

/-- **Han–Du–Vera–Zuluaga Symmetric Rendezvous Conjecture (`R^s = 4.25`)**:
Does Alpern's symmetric rendezvous value on the line equal `17 / 4 = 4.25`, as conjectured by
Han, Du, Vera, and Zuluaga (*Operations Research* 56(3), 2008)? -/
@[open_question, search_keys "Alpern symmetric rendezvous conjecture" "4.25" "Han Du Vera Zuluaga" "symmetric rendezvous line"]
def AlpernSymmetricRendezvousConjecture : Prop :=
  symmetricRendezvousValue = ENNReal.ofReal (17 / 4)

/-- **Directed vs. Symmetric Rendezvous Equality Conjecture (`R_U = 4.25`)**:
Does the directed-line symmetric rendezvous value `R_U` also equal `17 / 4 = 4.25` (matching
the conjectured value of `R^s`)? -/
@[open_question, search_keys "directed rendezvous value" "Alpern rendezvous" "4.25" "Han Du Vera Zuluaga"]
def AlpernDirectedRendezvousConjecture : Prop :=
  directedRendezvousValue = ENNReal.ofReal (17 / 4)

end TruthMines.AlpernRendezvous
