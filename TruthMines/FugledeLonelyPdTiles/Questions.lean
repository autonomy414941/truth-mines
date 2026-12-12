import TruthMines.Frontier
import TruthMines.FugledeLonelyPdTiles.RealUnitIntervalNonSpectrality

/-!
# Named Questions and Frontier for Cyclic Lonely Positive-Definite Tiles and `1D` Non-Spectrality

Kolountzakis, Lev, and Matolcsi (*Weak tiling*, `arXiv:2506.23631`, §4.2, p. 14) asked whether weak
tiling implies proper translational tiling. Two December 2026 works reshaped the cyclic and `1D`
landscape around weak tilings and spectrality:
* Aditya Reddy Pullagurla (`https://doi.org/10.5281/zenodo.24881465`, Dec 6, 2026) gave a
  sixty-interval real union `Ω_pull = ⋃_{a ∈ 2 A₁ ∪ (2 A₂ + 1801)} (a, a + 1) ⊂ ℝ` (proving in his
  paper that `Ω_pull` is a positive-definite weak tile of `ℝ` that does not tile `ℝ` by translation,
  via a cyclic witness `A₀ ⊂ ZMod 1800` of cardinality `60`) and explicitly left open in Section 5.2
  whether `A₀ ⊂ ZMod 1800` or `Ω_pull ⊂ ℝ` is spectral.
* Shilei Fan and Gergely Kiss (*Positive-definite weak tilings in cyclic groups*,
  `arXiv:2612.15147`, Dec 9, 2026) introduced **lonely positive-definite tiles** in finite cyclic
  groups (positive-definite weak tiles that are neither tiles nor spectral), proved that
  `ZMod (p^K q^H)` is pd-flat (Theorem 1.2), and constructed a cyclic lonely pd-tile of cardinality
  `10,800` in `ZMod 324,000` (Theorem 1.3).

In this formalization, tiling, weak-tiling, and positive-definite weak-tiling predicates are proved
for finite cyclic groups `ZMod modulus`, while on `ℝ` the formalized theorems establish `L²(Ω)`
**non-spectrality** (`¬ IsRealUnitIntervalSpectral`) for the specified `60`-interval unions (the
real weak-tiling and real non-tiling properties of `Ω_pull` are external results of Pullagurla
`zenodo.24881465`).

This module registers five settled results and two open frontier questions:
1. **Negative settlement of Pullagurla's cyclic spectrality question**
   (`PullagurlaCyclicWitnessSpectralQuestion`, refuted by
   `pullagurlaCyclicWitnessSpectralQuestion_refuted`): `A₀ ⊂ ZMod 1800` (`|A₀| = 60`) is not
   spectral in `ZMod 1800`, establishing a cyclic lonely pd-tile (`pullagurlaCyclicTile_isLonelyPdTile`)
   that improves Fan–Kiss's `(10800, 324000)` record by `180×` in both set cardinality and group
   order.
2. **Negative settlement of Pullagurla's §5.2 real `60`-interval spectrality question**
   (`PullagurlaRealSixtyIntervalSpectralQuestion`, refuted by
   `pullagurlaRealSixtyIntervalSpectralQuestion_refuted`): `Ω_pull ⊂ ℝ` admits no orthogonal
   exponential basis `{x ↦ exp(2π i λ x) : λ ∈ Λ}` in `L²(Ω_pull)` over any real frequency set
   `Λ ⊆ ℝ` (`¬ IsRealUnitIntervalSpectral pullagurlaShiftedAnchors`).
3. **Real `L²` non-spectrality for the canonical `[0, 1800)` `60`-interval union**
   (`PullagurlaCanonicalSixtyIntervalSpectralQuestion`, refuted by
   `pullagurlaCanonicalSixtyIntervalSpectralQuestion_refuted`).
4. **Exact prime-triple phase transition `r < p * q` on `ZMod (p² q² r²)`**
   (`PrimeTripleCommonPdComplementPhaseTransition`, proved by
   `primeTripleCommonPdComplementPhaseTransition_proved`): both with positive-definiteness and
   without any positive-definiteness or `gcd`-invariance assumption.
5. **Infinite Bertrand family of cyclic lonely pd-tiles and `ZMod 1800` record**
   (`InfiniteBertrandLonelyPdTilesAndRecord`, proved by
   `infiniteBertrandLonelyPdTilesAndRecord_proved`).
6. **Surviving open frontier questions**: the `1D` cyclic Fuglede conjecture
   (`CyclicFugledeConjectureQuestion`) and the existence of a cyclic lonely pd-tile in an ambient
   group of order strictly below `1800` (`SubEighteenHundredLonelyPdTileExistenceQuestion`).
-/

set_option autoImplicit false

namespace FugledeLonelyPdTiles

/-! ## Settled questions -/

/-- **Pullagurla's `ZMod 1800` Cyclic Spectrality Question** (Pullagurla, Dec 2026, §5.2):
Is the `60`-element cyclic positive-definite non-tiling weak tile
`pullagurlaCyclicTile ⊂ ZMod 1800` spectral in `ZMod 1800`? Settled in the negative. -/
@[open_question, search_keys "Pullagurla cyclic spectrality" "Z_1800 positive-definite weak tile spectral" "lonely pd-tile Z_1800"]
def PullagurlaCyclicWitnessSpectralQuestion : Prop :=
  IsCyclicSpectral 1800 pullagurlaCyclicTile

/-- Refutation of `PullagurlaCyclicWitnessSpectralQuestion`. -/
theorem pullagurlaCyclicWitnessSpectralQuestion_refuted :
    ¬ PullagurlaCyclicWitnessSpectralQuestion :=
  pullagurlaCyclicTile_isLonelyPdTile.1.2.2

/-- **Pullagurla's Real `60`-Interval Union Spectrality Question**
(Pullagurla `zenodo.24881465`, Dec 2026, §5.2):
Does the `60`-interval union `Ω_pull = ⋃_{a ∈ 2 A₁ ∪ (2 A₂ + 1801)} (a, a + 1) ⊂ ℝ` (shown by
Pullagurla to be a real positive-definite weak tile that does not tile `ℝ` by translation) admit an
orthogonal exponential basis in `L²(Ω_pull)` for some real frequency set `Λ ⊆ ℝ`? Settled in the
negative (`¬ IsRealUnitIntervalSpectral pullagurlaShiftedAnchors`). -/
@[open_question, search_keys "Pullagurla sixty-interval spectrality" "unit-interval union non-spectrality L^2" "1D unit-interval union exponential basis"]
def PullagurlaRealSixtyIntervalSpectralQuestion : Prop :=
  IsRealUnitIntervalSpectral pullagurlaShiftedAnchors

/-- Refutation of `PullagurlaRealSixtyIntervalSpectralQuestion`. -/
theorem pullagurlaRealSixtyIntervalSpectralQuestion_refuted :
    ¬ PullagurlaRealSixtyIntervalSpectralQuestion :=
  not_isRealUnitIntervalSpectral_pullagurlaShifted

/-- **Canonical `[0, 1800)` `60`-Interval Union Spectrality Question**:
Does the canonical `60`-interval union `Ω_can = ⋃_{a ∈ 2 A₁ ∪ (2 A₂ + 1)} (a, a + 1) ⊂ [0, 1800)`
admit an orthogonal exponential basis in `L²(Ω_can)` for some real frequency set `Λ ⊆ ℝ`? Settled
in the negative (`¬ IsRealUnitIntervalSpectral pullagurlaCanonicalAnchors`). -/
@[open_question, search_keys "canonical sixty-interval union spectrality" "1D sixty-interval union non-spectrality"]
def PullagurlaCanonicalSixtyIntervalSpectralQuestion : Prop :=
  IsRealUnitIntervalSpectral pullagurlaCanonicalAnchors

/-- Refutation of `PullagurlaCanonicalSixtyIntervalSpectralQuestion`. -/
theorem pullagurlaCanonicalSixtyIntervalSpectralQuestion_refuted :
    ¬ PullagurlaCanonicalSixtyIntervalSpectralQuestion :=
  not_isRealUnitIntervalSpectral_pullagurlaCanonical

/-- **Exact Prime-Triple Phase Transition (`r < p * q`) for Common Positive-Definite Weak
Complements**:
For every prime triple `2 ≤ p < q < r`, the complementary product tiles
`A₁ = I_p × I_q × H_r` and `A₂ = H_p × H_q × I_r` in `ZMod (p² q² r²)` admit a common
positive-definite weak complement if and only if `r < p * q`. -/
@[open_question, search_keys "common positive-definite weak complement prime triple" "weak tiling ZMod p^2 q^2 r^2 phase transition" "Fan Kiss positive-definite weak tilings cyclic groups"]
def PrimeTripleCommonPdComplementPhaseTransition : Prop :=
  ∀ T : PrimeTriple,
    (∃ weight : ZMod (tripleMod T) → ℝ,
      IsPositiveDefiniteComplement (tripleMod T) (firstBranchTile T) weight ∧
      IsPositiveDefiniteComplement (tripleMod T) (secondBranchTile T) weight) ↔
    T.r < T.p * T.q

/-- Proof of `PrimeTripleCommonPdComplementPhaseTransition`. -/
theorem primeTripleCommonPdComplementPhaseTransition_proved :
    PrimeTripleCommonPdComplementPhaseTransition :=
  primeTriple_commonPdComplement_iff

/-- **Infinite Bertrand Family of Cyclic Lonely PD-Tiles and `180×` `ZMod 1800` Record**:
There exist cyclic lonely positive-definite tiles of arbitrarily large cardinality in cyclic groups
of arbitrarily large order `8 q² r²` (`3 ≤ q < r < 2 q`), with minimal instance of cardinality `60`
in `ZMod 1800` (improving Fan–Kiss's `10,800` in `ZMod 324,000`, `arXiv:2612.15147` Theorem 1.3,
by `180×`). -/
@[open_question, search_keys "lonely pd-tile cyclic group" "Fan Kiss arXiv:2612.15147" "smallest lonely positive-definite tile" "infinite family lonely pd-tiles"]
def InfiniteBertrandLonelyPdTilesAndRecord : Prop :=
  (∀ bound : ℕ, ∃ modulus : ℕ, ∃ _ : NeZero modulus,
    ∃ tile : Finset (ZMod modulus),
      bound < modulus ∧ bound < tile.card ∧ IsLonelyPdTile modulus tile) ∧
  IsLonelyPdTile 1800 pullagurlaCyclicTile ∧
  pullagurlaCyclicTile.card = 60

/-- Proof of `InfiniteBertrandLonelyPdTilesAndRecord`. -/
theorem infiniteBertrandLonelyPdTilesAndRecord_proved :
    InfiniteBertrandLonelyPdTilesAndRecord :=
  ⟨infinite_lonelyPdTiles,
    pullagurlaCyclicTile_isLonelyPdTile.1,
    pullagurlaCyclicTile_isLonelyPdTile.2.1⟩

/-! ## Open next questions in the vein -/

/-- **The Cyclic (`1D` Discrete) Fuglede Spectral-Set Conjecture**:
In every finite cyclic group `ZMod modulus` (`modulus ≥ 1`), is a subset `tile ⊆ ZMod modulus` a
translational tile if and only if it is spectral? Equivalently, is the `1`-dimensional Fuglede
conjecture on `ℝ` true for unions of unit intervals (Łaba 2001; Łaba–Wang 2026)? -/
@[open_question, search_keys "Fuglede conjecture cyclic groups" "1D Fuglede conjecture" "tiling implies spectral cyclic group" "spectral implies tiling Z_N"]
def CyclicFugledeConjectureQuestion : Prop :=
  ∀ (modulus : ℕ) [NeZero modulus] (tile : Finset (ZMod modulus)),
    IsCyclicTile modulus tile ↔ IsCyclicSpectral modulus tile

/-- **Existence of a Cyclic Lonely Positive-Definite Tile Below Modulus `1800`**:
Does there exist a cyclic lonely positive-definite tile `tile ⊆ ZMod modulus` in a cyclic group of
order `1 ≤ modulus < 1800`? By Fan–Kiss Theorem 1.2 (`arXiv:2612.15147`), every modulus of the form
`p^K q^H` with at most two prime divisors is pd-flat (admitting no lonely pd-tiles), so any
sub-`1800` witness must have at least three distinct prime factors (e.g., orders divisible by
`30` such as `180`, `300`, `360`, `450`, `600`, or `900`). -/
@[open_question, search_keys "minimum order lonely pd-tile" "smallest cyclic group lonely positive-definite tile" "lonely pd-tile below 1800" "Fan Kiss pd-flat cyclic groups"]
def SubEighteenHundredLonelyPdTileExistenceQuestion : Prop :=
  ∃ (modulus : ℕ) (_ : NeZero modulus) (tile : Finset (ZMod modulus)),
    modulus < 1800 ∧ IsLonelyPdTile modulus tile

end FugledeLonelyPdTiles
