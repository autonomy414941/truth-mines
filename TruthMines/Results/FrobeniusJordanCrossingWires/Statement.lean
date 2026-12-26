/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statements for Frobenius–Jordan Crossing-Wire Compression, Ballot Filtration Dimension, Sharpened Clique Compression, and the Two-Partition `C₄`-Incidence Barrier

Formal specifications resolving the crossing-wire cut-rate question and `2`-orientation balanced
rectangle barrier in Ryan Williams's distributed-diagonalization framework (*"A Simpler Superlinear
Circuit Lower Bound for Linear Space"*, Dec 13, 2026, Sections 3, 4, 9, and Section 12 Open
Question 1):

1. **Crossing-Wire Cuts and the `2^w`-Dimensional Crossing Algebra (`Section 3` of Williams 2026)**:
   - `crossingWire w x y u v = [x = v][y = u]` over `𝔽₂ = ZMod 2`, row/column mod-`2` cuts
     (`HasRowCut`, `HasColCut`, `HasCrossingWireSplit`), single-bit factors `crossingF1`,
     `crossingG1`, homogeneous degree-`d` crossing matrices `crossingHomogMatrix`, the nested
     row-space filtration `crossingRowFiltration`, general crossing-algebra operators
     `crossingRowOp` and `crossingColOp`, and upward/dual Möbius transforms `mobiusUp` and
     `mobiusDual`.
   - Williams (2026, Lemma 3.1) proved `HasCrossingWireSplit w ⌈9w / 5⌉` (`1.8w` bits, from
     `|T| = ∑_{s ≤ w/2} C(w, s) 3^s = 2^{(1 + (1/2) log₂ 3 - o(1)) w} ≈ 2^{1.79248 w}`), yielding
     per-round clique compression ratio `19/20 = 0.95` and circuit lower-bound exponent
     `log₂(20/19) ≈ 0.07400` (Theorem 3), and asked in Section 12, Open Question 1 whether a
     sharper crossing-wire identity can beat `1.8w` or whether `2`-orientation compression can
     avoid quadratic site blow-up `k_{j+1} = Õ(k_j²)`.
   - **`Claim.frobeniusJordanCrossingFiltrationAndCut`** proves via simultaneous `GL₄(𝔽₂)` Jordan
     block-diagonalization and an integer Ballot Monomial Basis on Hamming slices that
     `Module.finrank (ZMod 2) (crossingRowFiltration b r) = ∑_{j ≤ r} C(2b + 1, j)` for every
     `b ≥ 1` and `r ≤ b`, establishes outer-support threshold uniqueness of
     `{S ⊆ Fin w | |S| ≤ w / 2}` in the crossing algebra (with exact outer-block rank lower bounds
     from `mobiusUp` and `mobiusDual`), proves the universal non-asymptotic integer inequality
     `27^w * (∑_{j ≤ w/2} C(2w + 1, j))² ≤ 256^w`, and establishes the **exact `ε`-free
     Crossing-Wire Lemma** `HasCrossingWireSplit w ⌈(4 - (3/2) log₂ 3) w⌉₊` (`≈ 1.622556 w` bits)
     for every `w ≥ 1`.
2. **Sharpened Mod-`2` Clique Compression Beyond `19/20` (`Sections 2, 4, 9` of Williams 2026)**:
   - `CliqueEdge`, `EdgeLabeling`, `PartyClique`, and `PartyClique.value` encode Williams's
     `N`-site width-`w` mod-`2` communication cliques (Definition 2.1).
   - **`Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths`** combines
     `Claim.frobeniusJordanCrossingFiltrationAndCut` with finite permutation concentration to prove
     exact mod-`2` clique compression (`K.value = ∑_χ (K_χ).value`) with site-function-independent
     balanced ownership fibers of size `k b²` (`b = q (C_b ⌈log₂ k⌉ + 1) = O_{p, q}(log k)`) for
     **every** rational compression ratio `p / q ∈ ((12 - 3 log₂ 3) / 8, 1)` (improving Williams's
     `19/20 = 0.95` threshold down to `(12 - 3 log₂ 3) / 8 ≈ 0.905639`, which increases the
     iterated `d`-round compression exponent from `log₂(20/19) ≈ 0.07400` to
     `3 - log₂(12 - 3 log₂ 3) ≈ 0.14299`).
3. **Tight Balanced Two-Partition `C₄`-Incidence Barrier (`Section 12, Open Question 1`)**:
   - **`Claim.balancedTwoPartitionRectangleBarrier`** proves that across **every** pair of balanced
     `k`-partitions `(P_A, P_C)` of `N = k s` clique sites (`k ≥ 2, s ≥ 1`), any family `𝓜` of
     pairwise edge-disjoint locally evaluable `(P_A, P_C)`-crossing rectangles satisfies
     `4 * |𝓜| ≤ N * (s - 1)²` (with **exact equality** achieved whenever `s ∣ k`), so at most a
     `(N/k - 1)² / (N - 1) < N / k²` fraction of clique edges participate in locally evaluable
     rectangles, proving that any `2`-orientation rectangle compression with ratio `ρ < 1`
     necessarily incurs quadratic site growth `N > (1 - ρ) k²`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Crossing-Wire Cuts and the `2^w`-Dimensional Crossing Algebra -/

/-- Two-diagonal crossing-wire predicate `[x = v][y = u]` over `𝔽₂ = ZMod 2` on four `w`-bit
corner strings `x, y, u, v : Fin w → ZMod 2`. -/
def crossingWire (w : ℕ) (x y u v : Fin w → ZMod 2) : ZMod 2 :=
  if x = v ∧ y = u then 1 else 0

/-- `T` admits a mod-`2` cut of bit-cost `L` across the horizontal row partition `(x, y) | (u, v)`
when `T(x, y, u, v) = ∑_{z ∈ 𝔽₂^L} A₁(x, y, z) · A₂(u, v, z)`. -/
def HasRowCut {w : ℕ} (L : ℕ)
    (T : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2) :
    Prop :=
  ∃ A₁ A₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L → ZMod 2) → ZMod 2,
    ∀ x y u v, T x y u v = ∑ z : Fin L → ZMod 2, A₁ x y z * A₂ u v z

/-- `T` admits a mod-`2` cut of bit-cost `L` across the vertical column partition `(x, u) | (y, v)`
when `T(x, y, u, v) = ∑_{z ∈ 𝔽₂^L} C₁(x, u, z) · C₂(y, v, z)`. -/
def HasColCut {w : ℕ} (L : ℕ)
    (T : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2) :
    Prop :=
  ∃ C₁ C₂ : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin L → ZMod 2) → ZMod 2,
    ∀ x y u v, T x y u v = ∑ z : Fin L → ZMod 2, C₁ x u z * C₂ y v z

/-- `HasCrossingWireSplit w L` holds when `crossingWire w` decomposes over `𝔽₂ = ZMod 2` as
`A + C` where `A` has a row cut of cost `L` and `C` has a column cut of cost `L`. -/
def HasCrossingWireSplit (w L : ℕ) : Prop :=
  ∃ A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2,
    HasRowCut L A ∧
    HasColCut L C ∧
    ∀ x y u v, crossingWire w x y u v = A x y u v + C x y u v

/-- Single-bit row-factorizable crossing term `F₁(x, y, u, v) = [x = y][u = v]`. -/
def crossingF1 (x y u v : ZMod 2) : ZMod 2 :=
  (if x = y then 1 else 0) * (if u = v then 1 else 0)

/-- Single-bit column-factorizable crossing term `G₁(x, y, u, v) = [x ≠ u][y ≠ v]`. -/
def crossingG1 (x y u v : ZMod 2) : ZMod 2 :=
  (if x ≠ u then 1 else 0) * (if y ≠ v then 1 else 0)

/-- Row-cut communication matrix `F^{Fin b \ S} G^S` on `((Fin b → ZMod 2) × (Fin b → ZMod 2))`
associated to a subset `S : Finset (Fin b)`. -/
def crossingTermMatrix (b : ℕ) (S : Finset (Fin b)) :
    Matrix ((Fin b → ZMod 2) × (Fin b → ZMod 2))
      ((Fin b → ZMod 2) × (Fin b → ZMod 2)) (ZMod 2) :=
  fun p q =>
    (∏ i ∈ Finset.univ \ S, crossingF1 (p.1 i) (p.2 i) (q.1 i) (q.2 i)) *
      (∏ i ∈ S, crossingG1 (p.1 i) (p.2 i) (q.1 i) (q.2 i))

/-- Degree-`d` homogeneous symmetric crossing matrix `H_{b, d} = ∑_{|S| = d} F^{Fin b \ S} G^S`. -/
def crossingHomogMatrix (b d : ℕ) :
    Matrix ((Fin b → ZMod 2) × (Fin b → ZMod 2))
      ((Fin b → ZMod 2) × (Fin b → ZMod 2)) (ZMod 2) :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun S => S.card = d),
    crossingTermMatrix b S

/-- Nested `𝔽₂`-row-space filtration `V_r^{(b)} = ∑_{d = 0}^r RowSpace(H_{b, d})` on `b`-bit
chunks. -/
def crossingRowFiltration (b r : ℕ) :
    Submodule (ZMod 2) (((Fin b → ZMod 2) × (Fin b → ZMod 2)) → ZMod 2) :=
  ⨆ d ∈ Finset.range (r + 1),
    Submodule.span (ZMod 2) (Set.range (crossingHomogMatrix b d))

/-- Row-cut matrix `A(𝓕) = ∑_{S ∈ 𝓕} F^{Fin w \ S} G^S` of an arbitrary family
`𝓕 : Finset (Finset (Fin w))` in the `2^w`-dimensional crossing algebra. -/
def crossingRowOp (w : ℕ) (𝓕 : Finset (Finset (Fin w))) :
    Matrix ((Fin w → ZMod 2) × (Fin w → ZMod 2))
      ((Fin w → ZMod 2) × (Fin w → ZMod 2)) (ZMod 2) :=
  ∑ S ∈ 𝓕, crossingTermMatrix w S

/-- Column-cut matrix of the complementary operator `C(𝓕) = T_2^{(w)} + A(𝓕)`, indexed across the
left column `(x, u)` and right column `(y, v)`. -/
def crossingColOp (w : ℕ) (𝓕 : Finset (Finset (Fin w))) :
    Matrix ((Fin w → ZMod 2) × (Fin w → ZMod 2))
      ((Fin w → ZMod 2) × (Fin w → ZMod 2)) (ZMod 2) :=
  fun xu yv =>
    crossingWire w xu.1 yv.1 xu.2 yv.2 + crossingRowOp w 𝓕 (xu.1, yv.1) (xu.2, yv.2)

/-- Upward Möbius transform `g(W) = ∑_{S ∈ 𝓕, W ⊆ S} 1` over `𝔽₂` governing the Jordan blocks of
`crossingRowOp w 𝓕`. -/
def mobiusUp {w : ℕ} (𝓕 : Finset (Finset (Fin w))) (W : Finset (Fin w)) : ZMod 2 :=
  ∑ _S ∈ 𝓕.filter (fun S => W ⊆ S), (1 : ZMod 2)

/-- Dual Möbius transform `g*(W) = [W = Fin w] + ∑_{Z ⊆ W} g(Z)` over `𝔽₂` governing the Jordan
blocks of `crossingColOp w 𝓕`. -/
def mobiusDual {w : ℕ} (𝓕 : Finset (Finset (Fin w))) (W : Finset (Fin w)) : ZMod 2 :=
  (if W = Finset.univ then 1 else 0) +
    ∑ Z ∈ (Finset.univ : Finset (Finset (Fin w))).filter (fun Z => Z ⊆ W), mobiusUp 𝓕 Z

/-! ## Mod-`2` Communication Cliques and Balanced Two-Partition Crossing Rectangles -/

/-- An undirected edge `{i, j}` (`i < j`) of the complete graph `K_N` on `Fin N`. -/
abbrev CliqueEdge (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 < p.2}

/-- Canonical undirected clique edge formed by two distinct vertices `u ≠ v` in `Fin N`. -/
def mkCliqueEdge {N : ℕ} (u v : Fin N) (h : u ≠ v) : CliqueEdge N :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

/-- Global assignment of `w`-bit labels to all unordered pairs of distinct sites in `K_N`. -/
abbrev EdgeLabeling (N w : ℕ) : Type :=
  CliqueEdge N → (Fin w → ZMod 2)

/-- View of `L : EdgeLabeling N w` seen by site `i : Fin N` across its `N - 1` incident edges. -/
def EdgeLabeling.incident {N w : ℕ} (L : EdgeLabeling N w) (i : Fin N) :
    {j : Fin N // j ≠ i} → (Fin w → ZMod 2) :=
  fun ⟨j, hne⟩ => L (mkCliqueEdge i j (Ne.symm hne))

/-- An `N`-site width-`w` communication clique over `𝔽₂ = ZMod 2` (Williams 2026, Definition 2.1):
each site `i` evaluates a local Boolean function of its `N - 1` incident `w`-bit edge labels. -/
structure PartyClique (N w : ℕ) where
  siteFn : (i : Fin N) → (({j : Fin N // j ≠ i} → (Fin w → ZMod 2)) → ZMod 2)

/-- Mod-`2` partition value `value(K) = ∑_L ∏_{i < N} f_i(L|_{incident(i)}) ∈ ZMod 2`. -/
def PartyClique.value {N w : ℕ} (K : PartyClique N w) : ZMod 2 :=
  ∑ L : EdgeLabeling N w, ∏ i : Fin N, K.siteFn i (EdgeLabeling.incident L i)

/-- Choice string assigning `A` (`false`) or `C` (`true`) to every grid rectangle `(r < r', c < c')`
of a `g × g` grid. -/
abbrev RectChoice (g : ℕ) : Type :=
  CliqueEdge g × CliqueEdge g → Bool

/-- `P : Fin N → Fin k` is a balanced `k`-partition of site size `s` when every part `r : Fin k`
has exact cardinality `s`. -/
def IsBalancedPartition {N k : ℕ} (s : ℕ) (P : Fin N → Fin k) : Prop :=
  ∀ r : Fin k, ((Finset.univ : Finset (Fin N)).filter (fun v => P v = r)).card = s

/-- An unordered pair of clique edges `rect : Finset (CliqueEdge N)` forms a locally evaluable
`(P_A, P_C)`-crossing rectangle when its four endpoints `(u00, u01, u10, u11)` share `P_A`-parts
along `(u00, u01)` and `(u10, u11)` (in distinct `P_A`-parts), share `P_C`-parts along `(u00, u10)`
and `(u01, u11)` (in distinct `P_C`-parts), and `rect` consists of the two crossing diagonals
`{u00, u11}` and `{u01, u10}`. -/
def IsTwoPartitionCrossingRect {N k : ℕ} (P_A P_C : Fin N → Fin k)
    (rect : Finset (CliqueEdge N)) : Prop :=
  ∃ u00 u01 u10 u11 : Fin N,
    P_A u00 = P_A u01 ∧ P_A u10 = P_A u11 ∧ P_A u00 ≠ P_A u10 ∧
    P_C u00 = P_C u10 ∧ P_C u01 = P_C u11 ∧ P_C u00 ≠ P_C u01 ∧
    ∃ (h1 : u00 ≠ u11) (h2 : u01 ≠ u10),
      rect = {mkCliqueEdge u00 u11 h1, mkCliqueEdge u01 u10 h2}

/-! ## Claims -/

/-- **Frobenius–Jordan Crossing-Wire Filtration Dimension, Crossing-Algebra Threshold Uniqueness,
and Exact `⌈(4 - (3/2) log₂ 3) w⌉₊`-Bit Crossing-Wire Cut**:
1. (*Exact Chunk Filtration Dimension*) For every chunk size `b ≥ 1` and threshold `r ≤ b`, the
   nested row-space filtration `crossingRowFiltration b r` has exact `𝔽₂`-dimension
   `∑_{j = 0}^r C(2b + 1, j)`.
2. (*Jordan Outer-Block Rank Lower Bounds & Threshold Uniqueness*) For every `w ≥ 1` and every
   `𝓕 : Finset (Finset (Fin w))` in the `2^w`-dimensional crossing algebra:
   - for every `θ : ℕ`, if `∀ W, θ < W.card → mobiusUp 𝓕 W = 0`, then
     `((Finset.univ.filter (fun W : Finset (Fin w) => W.card = θ ∧ mobiusUp 𝓕 W ≠ 0)).card) *
       2 ^ θ ≤ (crossingRowOp w 𝓕).rank`;
   - for every `θ' : ℕ`, if `∀ W, θ' < W.card → mobiusDual 𝓕 W = 0`, then
     `((Finset.univ.filter (fun W : Finset (Fin w) => W.card = θ' ∧ mobiusDual 𝓕 W ≠ 0)).card) *
       2 ^ θ' ≤ (crossingColOp w 𝓕).rank`;
   - no `𝓕` simultaneously satisfies `(∀ W, θ < W.card → mobiusUp 𝓕 W = 0)` and
     `(∀ W, θ' < W.card → mobiusDual 𝓕 W = 0)` when `θ + θ' + 1 < w`, and at
     `(θ, θ') = (w / 2, (w - 1) / 2)`, the symmetric threshold family
     `Finset.univ.filter (fun S : Finset (Fin w) => S.card ≤ w / 2)` is the unique `𝓕` achieving
     both bounds.
3. (*Non-Asymptotic Binomial-Power Bound & `⌈(4 - (3/2) log₂ 3) w⌉₊` Crossing-Wire Cut*) For every
   `w ≥ 1`, letting `𝓕_half := Finset.univ.filter (fun S : Finset (Fin w) => S.card ≤ w / 2)`,
   `(crossingRowOp w 𝓕_half).rank ≤ ∑_{j = 0}^{w / 2} C(2w + 1, j)`,
   `(crossingColOp w 𝓕_half).rank ≤ ∑_{j = 0}^{(w - 1) / 2} C(2w + 1, j)`,
   `27 ^ w * (∑_{j = 0}^{w / 2} C(2w + 1, j)) ^ 2 ≤ 256 ^ w`, and
   `HasCrossingWireSplit w ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊`. -/
def Claim.frobeniusJordanCrossingFiltrationAndCut : Prop :=
  (∀ {b r : ℕ}, 1 ≤ b → r ≤ b →
    Module.finrank (ZMod 2) (crossingRowFiltration b r) =
      ∑ j ∈ Finset.range (r + 1), Nat.choose (2 * b + 1) j) ∧
  (∀ {w : ℕ}, 1 ≤ w →
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ : ℕ),
      (∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) →
      ((Finset.univ : Finset (Finset (Fin w))).filter
          (fun W => W.card = θ ∧ mobiusUp 𝓕 W ≠ 0)).card * 2 ^ θ ≤
        (crossingRowOp w 𝓕).rank) ∧
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ' : ℕ),
      (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0) →
      ((Finset.univ : Finset (Finset (Fin w))).filter
          (fun W => W.card = θ' ∧ mobiusDual 𝓕 W ≠ 0)).card * 2 ^ θ' ≤
        (crossingColOp w 𝓕).rank) ∧
    (∀ (𝓕 : Finset (Finset (Fin w))) (θ θ' : ℕ),
      θ + θ' + 1 < w →
      ¬ ((∀ W : Finset (Fin w), θ < W.card → mobiusUp 𝓕 W = 0) ∧
         (∀ W : Finset (Fin w), θ' < W.card → mobiusDual 𝓕 W = 0))) ∧
    (∀ 𝓕 : Finset (Finset (Fin w)),
      ((∀ W : Finset (Fin w), w / 2 < W.card → mobiusUp 𝓕 W = 0) ∧
       (∀ W : Finset (Fin w), (w - 1) / 2 < W.card → mobiusDual 𝓕 W = 0)) ↔
      𝓕 = (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ w / 2))) ∧
  (∀ {w : ℕ}, 1 ≤ w →
    let 𝓕_half := (Finset.univ : Finset (Finset (Fin w))).filter (fun S => S.card ≤ w / 2)
    (crossingRowOp w 𝓕_half).rank ≤
        ∑ j ∈ Finset.range (w / 2 + 1), Nat.choose (2 * w + 1) j ∧
      (crossingColOp w 𝓕_half).rank ≤
        ∑ j ∈ Finset.range ((w - 1) / 2 + 1), Nat.choose (2 * w + 1) j ∧
      27 ^ w * (∑ j ∈ Finset.range (w / 2 + 1), Nat.choose (2 * w + 1) j) ^ 2 ≤ 256 ^ w ∧
      HasCrossingWireSplit w ⌈(4 - (3 / 2 : ℝ) * Real.logb 2 3) * (w : ℝ)⌉₊)

/-- **Sharpened Mod-`2` Clique Compression Down to Ratio `(12 - 3 log₂ 3) / 8 ≈ 0.905639`**:
For every rational width ratio `p / q` satisfying `1 ≤ p < q` and
`(12 - 3 log₂ 3) / 8 < (p : ℝ) / q` (improving Williams's `19 / 20 = 0.95` threshold), there exist
thresholds `k₀ ≥ 2`, `w₀ ≥ 1`, and a logarithmic group-size constant `C_b ≥ 1` such that for all
`k ≥ k₀` and `w ≥ w₀`, setting `b := q * (C_b * Nat.clog 2 k + 1)` (`b = O_{p, q}(log k)`),
`g := k * b`, `N := g ^ 2`, and `w' := p * k ^ 2 * b ^ 4 * w / q` (satisfying the exact integer
ratio `q * w' = p * (k * b ^ 2) ^ 2 * w`), there exist a site-function-independent balanced
ownership family `owner : RectChoice g → Fin N → Fin k` (of fiber size `k * b ^ 2`) and a
compression operator `compress : PartyClique N w → (χ : RectChoice g) → PartyClique k w'` such
that:
1. `K.value = ∑_{χ : RectChoice g} (compress K χ).value` in `ZMod 2` for every `K`; and
2. for every `χ`, every new site `s : Fin k`, and every `K₁, K₂ : PartyClique N w` agreeing on
   `{o : Fin N | owner χ o = s}`, `(compress K₁ χ).siteFn s = (compress K₂ χ).siteFn s`. -/
def Claim.sharpenedCliqueCompressionBeyondNineteenTwentieths : Prop :=
  ∀ {p q : ℕ}, 1 ≤ p → p < q →
    (12 - 3 * Real.logb 2 3) / 8 < (p : ℝ) / (q : ℝ) →
    ∃ k₀ w₀ C_b : ℕ, 2 ≤ k₀ ∧ 1 ≤ w₀ ∧ 1 ≤ C_b ∧
      ∀ {k w : ℕ}, k₀ ≤ k → w₀ ≤ w →
        let b := q * (C_b * Nat.clog 2 k + 1)
        let g := k * b
        let N := g ^ 2
        let w' := p * k ^ 2 * b ^ 4 * w / q
        q * w' = p * (k * b ^ 2) ^ 2 * w ∧
        ∃ (owner : RectChoice g → Fin N → Fin k)
          (compress : PartyClique N w → RectChoice g → PartyClique k w'),
          (∀ χ : RectChoice g, IsBalancedPartition (k * b ^ 2) (owner χ)) ∧
          (∀ K : PartyClique N w,
            K.value = ∑ χ : RectChoice g, (compress K χ).value) ∧
          (∀ (χ : RectChoice g) (s : Fin k) (K₁ K₂ : PartyClique N w),
            (∀ o : Fin N, owner χ o = s → K₁.siteFn o = K₂.siteFn o) →
            (compress K₁ χ).siteFn s = (compress K₂ χ).siteFn s)

/-- **Tight Balanced Two-Partition `C₄`-Incidence Barrier Forcing Quadratic Site Growth
`N = Ω(k²)`**:
1. (*Universal Upper Bound*) For every `k ≥ 2`, `s ≥ 1`, `N = k * s`, every pair of balanced
   `k`-partitions `P_A, P_C : Fin N → Fin k` of part size `s`, and every family
   `𝓜 : Finset (Finset (CliqueEdge N))` of pairwise edge-disjoint locally evaluable
   `(P_A, P_C)`-crossing rectangles in `K_N`, `4 * 𝓜.card ≤ N * (s - 1) ^ 2`.
2. (*Exact Extremal Realizability*) For every `k ≥ 2` and `s ≥ 1` with `s ∣ k` (`N = k * s`),
   there exist balanced `k`-partitions `P_A, P_C : Fin N → Fin k` of part size `s` and a family
   `𝓜 : Finset (Finset (CliqueEdge N))` of pairwise edge-disjoint locally evaluable
   `(P_A, P_C)`-crossing rectangles in `K_N` achieving exact equality
   `4 * 𝓜.card = N * (s - 1) ^ 2`. -/
def Claim.balancedTwoPartitionRectangleBarrier : Prop :=
  (∀ {k s N : ℕ}, 2 ≤ k → 1 ≤ s → N = k * s →
    ∀ (P_A P_C : Fin N → Fin k),
      IsBalancedPartition s P_A →
      IsBalancedPartition s P_C →
      ∀ 𝓜 : Finset (Finset (CliqueEdge N)),
        (∀ rect ∈ 𝓜, IsTwoPartitionCrossingRect P_A P_C rect) →
        (𝓜 : Set (Finset (CliqueEdge N))).PairwiseDisjoint id →
        4 * 𝓜.card ≤ N * (s - 1) ^ 2) ∧
  (∀ {k s N : ℕ}, 2 ≤ k → 1 ≤ s → s ∣ k → N = k * s →
    ∃ (P_A P_C : Fin N → Fin k) (𝓜 : Finset (Finset (CliqueEdge N))),
      IsBalancedPartition s P_A ∧
      IsBalancedPartition s P_C ∧
      (∀ rect ∈ 𝓜, IsTwoPartitionCrossingRect P_A P_C rect) ∧
      (𝓜 : Set (Finset (CliqueEdge N))).PairwiseDisjoint id ∧
      4 * 𝓜.card = N * (s - 1) ^ 2)

end TruthMines.Results.FrobeniusJordanCrossingWires
