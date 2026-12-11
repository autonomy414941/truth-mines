# SteinerTwoDesignFrontiers

Pure-kernel Lean 4 formalization of a constructive resolution of the undecided *Handbook of
Combinatorial Designs* case `S(2, 8, 1576)` (`2-(1576, 8, 1)`) together with four general
representation-independent finite-group obstruction theorems ruling out point-regular (`|G| = v`)
and one-rotational (`|G| = v - 1`) constructions across infinite families and small undecided
Handbook orders of Steiner two-designs `S(2, k, v)`.

## Mathematical Background

A **Steiner two-design** `S(2, k, v)` (equivalently, a `2-(v, k, 1)` balanced incomplete block
design) on a finite `v`-element point set `V` is a collection `ℬ` of `k`-element subsets (*blocks*)
of `V` with `2 ≤ k < v` such that every two distinct points of `V` lie in a unique block of `ℬ`.
Double counting forces the classical necessary conditions (`steiner_replication_mul_pred`,
`steiner_block_count_mul`, `steiner_admissibility_divisibility`, and Fisher's inequality
`steiner_fisher_block_lower_bound`):

- every point lies in `r = (v - 1) / (k - 1)` blocks, so `k - 1 ∣ v - 1`;
- the total number of blocks is `b = v (v - 1) / (k (k - 1))`, so `k (k - 1) ∣ v (v - 1)`;
- `v ≤ b` whenever `k < v`.

By Wilson's asymptotic existence theorem, these divisibility conditions are sufficient for every
fixed `k` once `v` is sufficiently large, leaving an explicit finite frontier of undecided orders
catalogued in C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed.
(2007), Section II.3 (Tables 3.4–3.9). Virtually all known constructions at large non-projective
orders proceed via **point-regular** (`G` acting sharply transitively on `V`, `|G| = v`) or
**one-rotational** (`G` fixing one infinity point `∞` and acting sharply transitively on
`V \ {∞}`, `|G| = v - 1`) difference families.

## Main Settled Theorems

1. **Constructive Resolution of Undecided Handbook Case `S(2, 8, 1576)`**
   ([NewHandbookSteinerSystems.lean](NewHandbookSteinerSystems.lean),
   `steiner_two_design_fifteen_hundred_seventy_six_eight_point_regular`,
   `exists_steiner_two_design_fifteen_hundred_seventy_six_eight`, registered as
   `SteinerTwoDesignFifteenHundredSeventySixEightExists` in [Questions.lean](Questions.lean)):
   Settles the undecided Table II.3.9 (`k = 8`, `t = 28`, `v = 56 * 28 + 8 = 1576`) case by
   constructing an explicit `44,325`-block point-regular `S(2, 8, 1576)` over the abelian group
   `G = (ℤ / 2ℤ)³ × (ℤ / 197ℤ) ≅ 𝔽₈ × ℤ₁₉₇`:
   - The `2`-torsion subgroup `H = 𝔽₈ × {0}` of order `8` contributes `197` short coset blocks
     covering all `7` non-zero differences inside `H`.
   - Under the group automorphism `φ(x, y) = (ω · x, 128 y mod 197)` where `ω` is a primitive root
     of `𝔽₈ = 𝔽₂[ω]/(ω³ + ω + 1)` and `128 ≡ 2⁷ (mod 197)` has multiplicative order `28` with
     `128¹⁴ ≡ -1 (mod 197)`, characteristic `2` on the first factor gives
     `φ¹⁴(x, y) = (x, -y) = -(x, y)`, so `⟨φ⟩` acts freely of order `14` on the `784` unordered
     difference pairs `(G \ H) / {±1}`.
   - Applying the `14` powers `φ⁰, …, φ¹³` to two `8`-element seed blocks
     `firstSeedCubePrimePairs = [(0, 0), (0, 2), (0, 52), (5, 162), (5, 168), (3, 21), (6, 97), (2, 99)]`
     and
     `secondSeedCubePrimePairs = [(0, 0), (0, 4), (3, 41), (4, 31), (4, 155), (5, 10), (6, 16), (6, 86)]`
     produces `28` full-length base blocks (`28 × 1576 = 44,128` translates) whose `28 × 56 = 1,568`
     non-zero ordered differences partition `G \ H` without repetition, yielding
     `197 + 44,128 = 44,325` blocks of size `8` verified strictly inside the Lean 4 kernel.

2. **Pillar I — Central Involution Subgroup Obstruction**
   ([TransitiveAndRotationalObstructions.lean](TransitiveAndRotationalObstructions.lean),
   `central_involution_point_regular_dvd`, `no_point_regular_steiner_of_central_involution`,
   `no_point_regular_steiner_six_of_two_group`, `central_involution_one_rotational_dvd`,
   `no_one_rotational_steiner_of_even_comm_group`):
   In any point-regular `S(2, k, |G|)` (for arbitrary `k ≥ 2`) or any one-rotational
   `S(2, k, |G| + 1)` (with `k` even) over a finite group `G` admitting a central involution
   `z ∈ Z(G)` (`z ≠ 1`, `z² = 1`), left translation by `z` swaps `1` and `z`, forcing the unique
   block `B` containing `{1, z}` to be closed under inversion and multiplication on `1 ∈ B` and
   hence a subgroup of `G` of order `k`, so `k ∣ |G|`. In particular:
   - because every nontrivial finite `2`-group has nontrivial center (`IsPGroup.center_nontrivial`),
     **no finite `2`-group** (`|G| = 2ⁿ`, `n ≥ 1`) admits a point-regular `S(2, 6, 2ⁿ)` — ruling
     out all `56,092` isomorphism classes of groups of order `256` for the open Handbook case
     `S(2, 6, 256)` without case enumeration;
   - no even-order finite commutative group `G` with `k ∤ |G|` (and `k` even) admits a
     one-rotational `S(2, k, |G| + 1)`.

3. **Pillar II — Involution Triple-Partition and Sylow-Two Obstruction**
   ([TransitiveAndRotationalObstructions.lean](TransitiveAndRotationalObstructions.lean),
   `three_dvd_card_involutions_of_steiner_six_gcd_two`, `card_involutions_dvd_odd_half`,
   `no_steiner_six_of_card_twice_odd_not_three_dvd`):
   Whenever `gcd(6, |G|) = 2`, every finite block `B ⊆ G` of size `6` satisfying unique non-zero
   quotient coverage outside `{1}` has stabilizer cardinality dividing `gcd(6, |G|) = 2`; when that
   stabilizer has order `2` (`{1, u}`), `B` partitions into `3` right `⟨u⟩`-cosets covering `3`
   distinct conjugates of `u` inside a single `6`-element `G`-orbit fiber, whereas order-`1`
   stabilizers contribute `0` involutions. Consequently, both point-regular `S(2, 6, |G|)` and
   one-rotational `S(2, 6, |G| + 1)` designs force `3 ∣ #{w ∈ G : w ≠ 1 ∧ w² = 1}`. When
   `|G| = 2 m` with `m` odd, the involutions of `G` biject onto `Sylow 2 G`, whose cardinality
   divides `m` (`card_sylow_dvd_index`). Hence whenever `m` is odd and `3 ∤ m`, **no finite group
   `G` of order `2 m`** admits either:
   - a point-regular `S(2, 6, 2 m)` (ruling out point-regular constructions over every group of
     order `v` for undecided Table II.3.4 orders `v ∈ {166, 286, 346, 406, 646}` and every
     `v = 60 s + 16`), or
   - a one-rotational `S(2, 6, 2 m + 1)` (ruling out one-rotational constructions over every group
     of order `v - 1` for `S(2, 6, 51)` at `|G| = 50`, for undecided Table II.3.4 orders
     `v ∈ {231, 351, 411, 471, 591, 651, 771}`, and for every `v = 60 s + 51`).

4. **Pillar III — Normal-Stabilizer Coset Obstruction and Unified Sylow-Three Cascade**
   ([TransitiveAndRotationalObstructions.lean](TransitiveAndRotationalObstructions.lean),
   `normal_blockStabilizer_card_eq_one_or_card`, `no_point_regular_or_one_rotational_steiner_fifty_one_six`,
   `normal_of_card_three_in_fifteen_mul_prime`, `no_one_rotational_steiner_six_of_fifteen_mul_prime`,
   `no_point_regular_or_one_rotational_steiner_six_small_even_handbook`,
   `no_abelian_one_rotational_steiner_sixty_one_six`):
   In any translation-invariant pair-linear family on `G`, no block `B ⊆ G` can have a **normal**
   stabilizer `S ◁ G` with `1 < |S| < |B|` (`normal_blockStabilizer_card_eq_one_or_card`):
   choosing `b₁ ∈ B` and `b₂ ∈ B \ (S · b₁)` alongside `1 ≠ s ∈ S` produces distinct elements
   `s · b₁ ≠ b₁` in `S · b₁` and `b₂' ∈ S · b₂` with `(s · b₁)⁻¹ · b₂' = b₁⁻¹ · b₂`, violating
   stabilizer characterization via unique pair determination. Combining this with a unified Sylow
   cascade on `|G| = 51` (`3 × 17`) and `|G| = 15 q` (`q > 5` prime, `q ≡ 2 (mod 3)`, no nontrivial
   divisor of `15` congruent to `1 (mod q)`, forcing `N_q ◁ G` of order `q`, quotient order `15`,
   and a unique normal subgroup of order `3` in `G`) establishes:
   - **complete all-group double impossibility** (neither point-regular over any group of order `v`
     nor one-rotational over any group of order `v - 1`) for **`S(2, 6, 51)`**
     (`NoPointRegularOrOneRotationalSteinerFiftyOneSix`) and for **`S(2, 6, 166)`**,
     **`S(2, 6, 256)`**, and **`S(2, 6, 346)`**
     (`NoPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders`);
   - **all-group one-rotational impossibility** (`|G| = 15 q`) for undecided Table II.3.4 orders
     `S(2, 6, 436)` (`q = 29`), `S(2, 6, 616)` (`q = 41`), and `S(2, 6, 796)` (`q = 53`);
   - **all-abelian-group one-rotational impossibility** (`|G| = 60`) for **`S(2, 6, 61)`**
     (`NoAbelianOneRotationalSteinerSixtyOneSix`): every subgroup of an abelian group of order `60`
     is normal, eliminating stabilizers of orders `2` and `3`, while unique `6`-block coverage of the
     `∞`-orbit leaves `54` non-identity elements that cannot be partitioned by free `30`-difference
     orbits.

5. **Pillar IV — Sylow-Seven Orbit-Budget Obstruction for `k = 7`**
   ([TransitiveAndRotationalObstructions.lean](TransitiveAndRotationalObstructions.lean),
   `six_le_card_sylow_seven_of_one_rotational_steiner_seven`,
   `no_one_rotational_steiner_seven_of_sylow_budget`,
   `no_one_rotational_steiner_seven_handbook_orders`):
   For every `t ≥ 1` with `7 ∤ t` and every finite group `G` of order `42 t`, any one-rotational
   `S(2, 7, 42 t + 1)` over `G` satisfies `6 ≤ Fintype.card (Sylow 7 G)`: the unique `G`-orbit
   through `∞` has stabilizer of order `6`, leaving `42 t - 6` non-identity elements to be tiled by
   blocks of size `7`, each having stabilizer of order `1` (`42` non-identity differences) or `7`
   (`6` non-identity differences in a distinct Sylow `7`-subgroup), so exact remainder mod `42`
   requires at least `6` distinct Sylow `7`-subgroups. Whenever no nontrivial divisor `d ∣ 6 t`
   satisfies `d ≡ 1 (mod 7)`, Sylow's third theorem forces `|Sylow 7 G| = 1 < 6`, ruling out
   one-rotational constructions over **every** finite group of order `v - 1` (registered in
   `NoOneRotationalSteinerSevenSmallHandbookOrders` for undecided Table II.3.5 cases
   **`S(2, 7, 85)`**, **`S(2, 7, 127)`**, and **`S(2, 7, 715)`**, and likewise covering `v = 1555` at
   `t = 37` and `v = 2479` at `t = 59`).

## Module Architecture

- [SteinerDesignFoundations.lean](SteinerDesignFoundations.lean): Faithful finite-combinatorial
  definitions of `IsSteinerTwoDesign`, multiplicative and additive point-regular
  (`IsPointRegularSteinerTwoDesign`, `IsAddPointRegularSteinerTwoDesign`) and one-rotational
  (`IsOneRotationalSteinerTwoDesign`, `IsAddOneRotationalSteinerTwoDesign`) Steiner systems; exact
  replication, block-count, admissibility, and Fisher linear-algebraic lower bounds; and the
  kernel-checkable encoded coset-plus-difference-family construction engine
  `isAddPointRegularSteinerTwoDesign_of_encoded_coset_difference_family`.
- [NewHandbookSteinerSystems.lean](NewHandbookSteinerSystems.lean): Pure-kernel construction and
  verification of `S(2, 8, 1576)` (`44,325` blocks of size `8`) over `(ℤ / 2ℤ)³ × (ℤ / 197ℤ)` using
  the order-`14` multiplier `φ(x, y) = (ω · x, 128 y mod 197)` and structural-recursion merge-sort
  permutation verification (`fuelMergeSortNat`), transported onto `Fin 1576` via `Fintype.equivFin`.
- [TransitiveAndRotationalObstructions.lean](TransitiveAndRotationalObstructions.lean):
  Representation-independent proofs of Pillars I–IV (`blockStabilizer`, `blockOrbit`, central
  involution subgroup closure, involution triple-partition and `Sylow 2 G` bijection, normal
  stabilizer exclusion, unified Sylow cascades on `|G| = 51` and `|G| = 15 q`, abelian order-`60`
  orbit exhaustion, and `Sylow 7 G` orbit-budget bounds).
- [Questions.lean](Questions.lean): `#frontier` registrations of the five settled propositions
  (`SteinerTwoDesignFifteenHundredSeventySixEightExists`,
  `NoPointRegularOrOneRotationalSteinerFiftyOneSix`,
  `NoAbelianOneRotationalSteinerSixtyOneSix`,
  `NoPointRegularOrOneRotationalSteinerSmallEvenHandbookOrders`,
  `NoOneRotationalSteinerSevenSmallHandbookOrders`) alongside the three classical unsettled
  existence frontiers `SteinerTwoDesignFiftyOneSixExists` (`S(2, 6, 51)`),
  `SteinerTwoDesignSixtyOneSixExists` (`S(2, 6, 61)`), and `SteinerTwoDesignEightyOneSixExists`
  (`S(2, 6, 81)`).

## Prior Work and Attribution

- **CRC Handbook Tables of Undecided Steiner `2`-Designs**: C. J. Colbourn and J. H. Dinitz (eds.),
  *Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC (2007), Section II.3, Tables 3.4
  (`k = 6`), 3.5–3.6 (`k = 7`), and 3.8–3.9 (`k = 8`, listing `t = 28`, `v = 1576` as undecided in
  Table 3.9).
- **Nonexistence of `S(2, 6, 46)`**: S. K. Houghten, C. W. H. Lam, L. H. Thiel, and J. A. Parker,
  *The extended quadratic residue code is the only `(48, 24, 12)` self-dual doubly-even code*,
  *IEEE Trans. Inform. Theory* **49**(1) (2003), 53–59, and A. Koval, *Nonexistence of `2-(46, 6, 1)`
  designs* (Zenodo `10.5281/zenodo.23209705`, 2026), making `v = 51` the smallest undecided order
  for `k = 6`.
- **Automorphism Restrictions on `S(2, 6, 51)`**: J. Šiftar, *On the automorphism groups of
  `2-(46, 6, 1)` and `2-(51, 6, 1)` designs*, *Glas. Mat. Ser. III* **22**(42) (1987), 3–11, proved
  via prime-order fixed-point counting that every prime dividing `|Aut(𝒟)|` for a putative
  `2-(51, 6, 1)` design lies in `{2, 3, 5}` (which in particular excludes automorphisms of order
  `17`, though `50 = 2 · 5²` has only prime factors `2` and `5`). Our Theorem
  `no_point_regular_or_one_rotational_steiner_fifty_one_six` recovers the `|G| = 51` exclusion and
  rules out all five finite groups of order `50` as direct special cases of the uniform all-`v`
  families `no_steiner_six_of_card_twice_odd_not_three_dvd` (`|G| = 2 m`, `3 ∤ m`) and
  `normal_blockStabilizer_card_eq_one_or_card`.
- **Recent Constructive Resolutions at Nearby Handbook Orders (2025–2026)**: T. Banakh, I. Hetman,
  and A. Ravsky (`arXiv:2507.16009`, `arXiv:2511.05191`) and I. Hetman (`arXiv:2509.10673`,
  `arXiv:2511.20708`, `arXiv:2604.04975`, and December 2026 Zenodo deposits `10.5281/zenodo.24750184`,
  `10.5281/zenodo.24761144`, `10.5281/zenodo.24781339`, `10.5281/zenodo.24781478`) constructed
  several previously undecided Handbook Steiner systems including `S(2, 6, 226)`, `S(2, 6, 316)`,
  `S(2, 6, 441)`, `S(2, 6, 676)`, `S(2, 7, 505)`, `S(2, 7, 589)`, `S(2, 7, 925)`, `S(2, 7, 1387)`,
  `S(2, 8, 225)`, `S(2, 8, 624)`, `S(2, 9, 289)`, and `S(2, 9, 369)`. None of those works resolve
  `S(2, 8, 1576)` or prove the all-group non-abelian obstruction cascades formalized here.

## Verification

From the repository root:

```bash
lake build TruthMines.SteinerTwoDesignFrontiers.Questions
python3 tools/verify_lean.py --compiled --jobs 2 TruthMines/SteinerTwoDesignFrontiers/*.lean
python3 tools/check_records.py TruthMines/SteinerTwoDesignFrontiers
```
