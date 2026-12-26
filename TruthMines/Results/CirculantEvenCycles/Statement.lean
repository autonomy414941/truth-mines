module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Statements for Circulant Even Cycle Decompositions

Defines even-cycle decompositions (`activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`),
local `k`-ecd edge colourings (`IsKEcdColoring`, `classSupport`), circulant graphs
(`circulantGraph`, `circulant4Z`, `circulant4`), and registers the nine settled claims around
Conjecture 5 of Alex Diko and Ján Mazák (`arXiv:2611.41240v1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

open SimpleGraph

/-- The set of vertices incident to at least one edge of `G`. -/
def activeVerts {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | ∃ w, G.Adj v w}

open Classical in
/-- A subgraph `C` is an even cycle if its active vertex set is nonempty and of even size,
every active vertex has degree `2` in `C`, and any two active vertices are connected in `C`. -/
def IsEvenCycle {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  (activeVerts C).Nonempty ∧
  Even (Finset.univ.filter (fun v => v ∈ activeVerts C)).card ∧
  (∀ v ∈ activeVerts C, (C.neighborFinset v).card = 2) ∧
  (∀ u ∈ activeVerts C, ∀ w ∈ activeVerts C, C.Reachable u w)

/-- `G` admits an even cycle decomposition: an edge-disjoint partition into even cycles. -/
def HasEcd {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v)

/-- `G` admits a `k`-ecd: an even cycle decomposition whose cycles are partitioned into `k`
classes of pairwise vertex-disjoint cycles. -/
def HasKEcd {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V) (cls : Fin m → Fin k),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → cls j₁ = cls j₂ →
      Disjoint (activeVerts (C j₁)) (activeVerts (C j₂)))

/-- The ecd index of `G`: the least `k : ℕ` such that `G` admits a `k`-ecd, or `⊤` if `G`
admits no even cycle decomposition. -/
noncomputable def ecdIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasKEcd G n}

/-- A `2k`-edge-colouring `f : Sym2 V → Fin (2 * k)` is a local `k`-ecd colouring of `G`
if for every vertex `v` and colour class `i : Fin k`, either `v` is incident to no edge
of class `i` (colours `2 * i` and `2 * i + 1`), or `v` is incident to a unique edge of
colour `2 * i` and a unique edge of colour `2 * i + 1`. -/
def IsKEcdColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Fin (2 * k)) : Prop :=
  ∀ (v : V) (i : Fin k),
    (∀ w, G.Adj v w → (f s(v, w)).val / 2 ≠ i.val) ∨
    ((∃! w, G.Adj v w ∧ (f s(v, w)).val = 2 * i.val) ∧
     (∃! w, G.Adj v w ∧ (f s(v, w)).val = 2 * i.val + 1))

/-- The support of colour class `i` in `G` under `f`: the set of vertices incident to at
least one edge of class `i`. -/
noncomputable def classSupport {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin (2 * k)) (i : Fin k) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ w, G.Adj v w ∧ (f s(v, w)).val / 2 = i.val)

/-- The circulant graph on `ZMod n` with connection set `S ⊆ ZMod n`. -/
def circulantGraph (n : ℕ) (S : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelCirculantGraph (n : ℕ) (S : Finset (ZMod n)) :
    DecidableRel (circulantGraph n S).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (v - u ∈ S ∨ u - v ∈ S)))

/-- The 4-regular-type circulant graph on `ZMod n` with generators `a, b : ZMod n`. -/
def circulant4Z (n : ℕ) (a b : ZMod n) : SimpleGraph (ZMod n) :=
  circulantGraph n {a, b}

instance instDecidableRelCirculant4Z (n : ℕ) (a b : ZMod n) :
    DecidableRel (circulant4Z n a b).Adj :=
  instDecidableRelCirculantGraph n {a, b}

/-- The circulant graph `C_n(a, b)` on `ZMod n` with natural-number generators `a, b`. -/
def circulant4 (n a b : ℕ) : SimpleGraph (ZMod n) :=
  circulant4Z n (a : ZMod n) (b : ZMod n)

instance instDecidableRelCirculant4 (n a b : ℕ) :
    DecidableRel (circulant4 n a b).Adj :=
  instDecidableRelCirculant4Z n (a : ZMod n) (b : ZMod n)

/-- **Full Conjecture 5 of Diko and Mazák for `r ≥ 2`** (`arXiv:2611.41240v1`, Section 8):
every connected simple `4r`-regular circulant graph of odd order with `r ≥ 2` has ecd index
`2r + 1`. Used as the target proposition in `Claim.circulant4ROddConjecture_iff_short_steps`. -/
def CirculantFourROddConjecture : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    2 ≤ r → Odd n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n) →
    (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).Connected →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Complete `r = 1` case of Conjecture 5 of Diko and Mazák** (`arXiv:2611.41240v1`). -/
def Claim.circulantFourOddClassification : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 0 < a → a < b → 2 * b < n →
    (circulant4 n a b).Connected →
    (n = 5 ∧ a = 1 ∧ b = 2 ∧ ecdIndex (circulant4 n a b) = ⊤) ∨
    (7 ≤ n ∧ ecdIndex (circulant4 n a b) = (3 : ℕ))

/-- **Universal third-class support bound for invertible 4-regular odd-order circulants**. -/
def Claim.circulantFourInvertibleSupportEight : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    Nat.Coprime a n → Nat.Coprime b n →
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n a b) 3 F ∧
      (classSupport (circulant4 n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 8

/-- **Invertible `4r`-regular circulant ecd index for large odd order (`n > 64(r - 1)`)**. -/
def Claim.circulantFourRInvertibleLargeEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 64 * (r - 1) < n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Prime-order `4r`-regular circulant ecd index for `p > 64 * (r - 1)`**. -/
def Claim.circulantFourRPrimeLargeEcdIndex : Prop :=
  ∀ (p r : ℕ) [NeZero p],
    1 ≤ r → Nat.Prime p → 7 ≤ p → 64 * (r - 1) < p →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < p) →
    ecdIndex (circulantGraph p (S.image (fun x : ℕ => (x : ZMod p)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Universal bounded third-class support for all connected 4-regular odd-order circulants**. -/
def Claim.circulantFourUniversalBoundedSupport : Prop :=
  ∃ B : ℕ, ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    (circulant4 n a b).Connected →
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n a b) 3 F ∧
      (classSupport (circulant4 n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ B

/-- **Exact optimal single-square support `4` for all connected 4-regular odd-order circulants**. -/
def Claim.circulantFourUniversalExactSupportFour : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    (circulant4 n a b).Connected →
    (∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n a b) 3 F ∧
      (classSupport (circulant4 n a b) F (⟨2, by omega⟩ : Fin 3)).card = 4) ∧
    (∀ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulant4 n a b) 3 F →
      4 ≤ (classSupport (circulant4 n a b) F (⟨2, by omega⟩ : Fin 3)).card)

/-- **Paired-connected `4r`-regular circulant ecd index for `n > 16(r - 1)`**. -/
def Claim.circulantFourRPairedConnectedSixteenEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 16 * (r - 1) < n →
    ∀ a b : Fin r → ℕ,
    (∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n) →
    (∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂) →
    (∀ t : Fin r, (circulant4 n (a t) (b t)).Connected) →
    ecdIndex
      (circulantGraph n
        (Finset.univ.biUnion (fun t : Fin r =>
          ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Sharpened invertible `4r`-regular circulant ecd index for `n > 16(r - 1)`**. -/
def Claim.circulantFourRInvertibleSixteenEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 16 * (r - 1) < n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Short-step reduction of Conjecture 5 of Diko and Mazák for `r ≥ 2`**:
it suffices to handle step sets with some additive order at most `16(r - 1)` and fewer than `r`
additive orders above `32(r - 1)`. -/
def Claim.circulant4ROddConjecture_iff_short_steps : Prop :=
  CirculantFourROddConjecture ↔
    ∀ (n r : ℕ) [NeZero n], 2 ≤ r → Odd n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n) →
    (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).Connected →
    (∃ x ∈ S, addOrderOf (x : ZMod n) ≤ 16 * (r-1)) →
    (S.filter fun x : ℕ => 32 * (r-1) < addOrderOf (x : ZMod n)).card < r →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

end TruthMines.Results.CirculantEvenCycles
