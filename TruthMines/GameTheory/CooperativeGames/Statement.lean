/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Cooperative Games with Transferable Utility: Vocabulary and Claims

Public definitions and claim statements for finite cooperative games with transferable utility
(TU games) on arbitrary finite player sets `N`:

1. **Algebraic structure and core geometry** (`TUGame`, `core`,
   `Claim.tuGame_vector_space_evaluation_laws`,
   `Claim.core_bounds_convexity_and_compactness`): real vector-space structure on `TUGame N`
   together with coordinate bounds, convexity, closedness, and compactness of `core v`.
2. **Unanimity basis and Möbius inversion** (`unanimityGame`, `harsanyiDividend`,
   `Claim.unanimity_basis_and_mobius_inversion`): Harsanyi dividends, Möbius inversion on
   `Finset N`, and the Unanimity Basis Theorem (Shapley 1953; Harsanyi 1959).
3. **Player orderings, marginal vectors, and canonical Shapley value formulas**
   (`initialSegment`, `predecessors`, `marginalVector`, `shapleyValue`,
   `Claim.marginal_vector_telescoping_laws`, `Claim.shapley_value_canonical_formulas`):
   coalition-size weighted formula, uniform ordering average, and Harsanyi dividend formula.
4. **Axiomatic characterizations of the Shapley value** (`Claim.shapley_axiomatization`,
   `Claim.young_monotonicity_axiomatizations`): Shapley's (1953) four-axiom characterization
   (Efficiency, Symmetry, Null-Player, Additivity) and Young's (1985) three-axiom characterizations
   via Marginality and Strong Monotonicity without Additivity.
5. **Balanced games, Bondareva–Shapley, and convex games** (`IsBalanced`, `IsBalancedGame`,
   `IsConvexGame`, `Claim.bondareva_shapley_core_nonemptiness`,
   `Claim.convex_game_marginal_core_characterization`,
   `Claim.convex_game_core_convex_hull_marginal_vectors`): core nonemptiness via balancedness
   (Bondareva 1963; Shapley 1967), the Shapley–Ichiishi characterization of convex games
   (Shapley 1971; Ichiishi 1981), and the Edmonds–Shapley core vertex theorem
   (Edmonds 1970; Shapley 1971).
-/

@[expose] public section

universe u v

namespace TruthMines.GameTheory.CooperativeGames

/-- A finite cooperative game with transferable utility (TU game) on player set `N`:
a characteristic function `val : Finset N → ℝ` assigning worth `0` to the empty coalition. -/
structure TUGame (N : Type u) [Fintype N] [DecidableEq N] where
  /-- Worth assigned to each coalition. -/
  val : Finset N → ℝ
  /-- The empty coalition has worth zero. -/
  val_empty : val ∅ = 0

section Orderings

variable {N : Type u} [Fintype N]

/-- The initial segment of the first `k` players under an ordering `σ : Fin (Fintype.card N) ≃ N`. -/
def initialSegment (σ : Fin (Fintype.card N) ≃ N) (k : ℕ) : Finset N :=
  Finset.univ.filter fun j => (σ.symm j : ℕ) < k

/-- The set of players preceding `i` under an ordering `σ : Fin (Fintype.card N) ≃ N`. -/
def predecessors (σ : Fin (Fintype.card N) ≃ N) (i : N) : Finset N :=
  Finset.univ.filter fun j => σ.symm j < σ.symm i

end Orderings

section Vocabulary

variable {N : Type u} [Fintype N] [DecidableEq N]

instance : FunLike (TUGame N) (Finset N) ℝ where
  coe v := v.val
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases h
    rfl

instance : Zero (TUGame N) :=
  ⟨⟨0, rfl⟩⟩

instance : Add (TUGame N) :=
  ⟨fun v w => ⟨fun S => v S + w S, by change v.val ∅ + w.val ∅ = 0; simp [v.val_empty, w.val_empty]⟩⟩

instance : Neg (TUGame N) :=
  ⟨fun v => ⟨fun S => -v S, by change -v.val ∅ = 0; simp [v.val_empty]⟩⟩

instance : Sub (TUGame N) :=
  ⟨fun v w => ⟨fun S => v S - w S, by change v.val ∅ - w.val ∅ = 0; simp [v.val_empty, w.val_empty]⟩⟩

instance : SMul ℕ (TUGame N) :=
  ⟨fun n v => ⟨fun S => (n : ℝ) * v S, by change (n : ℝ) * v.val ∅ = 0; simp [v.val_empty]⟩⟩

instance : SMul ℤ (TUGame N) :=
  ⟨fun n v => ⟨fun S => (n : ℝ) * v S, by change (n : ℝ) * v.val ∅ = 0; simp [v.val_empty]⟩⟩

instance : SMul ℝ (TUGame N) :=
  ⟨fun c v => ⟨fun S => c * v S, by change c * v.val ∅ = 0; simp [v.val_empty]⟩⟩

instance : AddCommGroup (TUGame N) where
  add_assoc a b c := DFunLike.ext _ _ fun S => add_assoc (a S) (b S) (c S)
  zero_add a := DFunLike.ext _ _ fun S => zero_add (a S)
  add_zero a := DFunLike.ext _ _ fun S => add_zero (a S)
  nsmul := (· • ·)
  nsmul_zero a := DFunLike.ext _ _ fun S => by change ((0 : ℕ) : ℝ) * a S = 0; simp
  nsmul_succ n a := DFunLike.ext _ _ fun S => by
    change (((n + 1 : ℕ) : ℝ) * a S) = ((n : ℝ) * a S) + a S
    push_cast; ring
  zsmul := (· • ·)
  zsmul_zero' a := DFunLike.ext _ _ fun S => by change ((0 : ℤ) : ℝ) * a S = 0; simp
  zsmul_succ' n a := DFunLike.ext _ _ fun S => by
    change (((Nat.succ n : ℤ) : ℝ) * a S) = ((n : ℤ) : ℝ) * a S + a S
    push_cast; ring
  zsmul_neg' n a := DFunLike.ext _ _ fun S => by
    change (((Int.negSucc n : ℤ) : ℝ) * a S) = -(((Nat.succ n : ℤ) : ℝ) * a S)
    push_cast; ring
  neg_add_cancel a := DFunLike.ext _ _ fun S => neg_add_cancel (a S)
  sub_eq_add_neg a b := DFunLike.ext _ _ fun S => sub_eq_add_neg (a S) (b S)
  add_comm a b := DFunLike.ext _ _ fun S => add_comm (a S) (b S)

instance : Module ℝ (TUGame N) where
  one_smul a := DFunLike.ext _ _ fun S => one_mul (a S)
  mul_smul c d a := DFunLike.ext _ _ fun S => mul_assoc c d (a S)
  smul_zero c := DFunLike.ext _ _ fun _ => mul_zero c
  smul_add c a b := DFunLike.ext _ _ fun S => mul_add c (a S) (b S)
  add_smul c d a := DFunLike.ext _ _ fun S => add_mul c d (a S)
  zero_smul a := DFunLike.ext _ _ fun S => zero_mul (a S)

/-- The core of a TU game `v`: the set of payoff vectors `x : N → ℝ` that efficiently allocate
`v Finset.univ` and give every coalition `S` at least its worth `v S`. -/
def core (v : TUGame N) : Set (N → ℝ) :=
  {x | (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i}

/-- The unanimity game `u_T` of a coalition `T`: for nonempty `T`, it assigns `1` to every
coalition containing `T` and `0` otherwise; for `T = ∅`, it is the zero game. -/
def unanimityGame (T : Finset N) : TUGame N where
  val S := if T.Nonempty ∧ T ⊆ S then 1 else 0
  val_empty := by
    simp only [Finset.subset_empty]
    split_ifs with h
    · exact absurd h.2 h.1.ne_empty
    · rfl

/-- The Harsanyi dividend (Möbius inverse) of a TU game `v` at coalition `T`:
`d_v(T) = ∑_{R ⊆ T} (-1)^{|T| - |R|} v(R)`. -/
def harsanyiDividend (v : TUGame N) (T : Finset N) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R

/-- The marginal contribution vector of a TU game `v` associated with an ordering
`σ : Fin (Fintype.card N) ≃ N`. -/
def marginalVector (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N) (i : N) : ℝ :=
  v (insert i (predecessors σ i)) - v (predecessors σ i)

/-- The Shapley value of player `i` in a finite cooperative TU game `v`, defined via its
coalition-size weighted marginal contribution formula. -/
noncomputable def shapleyValue (v : TUGame N) (i : N) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((S.card.factorial * (Fintype.card N - S.card - 1).factorial : ℕ) : ℝ) /
      ((Fintype.card N).factorial : ℝ) * (v (insert i S) - v S)

/-- Efficiency axiom: a value `ψ` distributes the full worth `v Finset.univ` among all players. -/
def IsEfficient (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∑ i : N, ψ v i = v Finset.univ

/-- Two players `i` and `j` are symmetric in `v` if they make identical marginal contributions to
every coalition containing neither of them. -/
def AreSymmetricPlayers (v : TUGame N) (i j : N) : Prop :=
  ∀ S : Finset N, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)

/-- Symmetry (equal treatment of equals) axiom: symmetric players receive equal payoffs. -/
def IsSymmetric (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∀ i j : N, AreSymmetricPlayers v i j → ψ v i = ψ v j

/-- A player `i` is a null player in `v` if `i` adds zero marginal worth to every coalition. -/
def IsNullPlayer (v : TUGame N) (i : N) : Prop :=
  ∀ S : Finset N, i ∉ S → v (insert i S) = v S

/-- Null-player axiom: every null player receives payoff `0`. -/
def SatisfiesNullPlayer (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v : TUGame N, ∀ i : N, IsNullPlayer v i → ψ v i = 0

/-- Additivity axiom: `ψ (v + w) = ψ v + ψ w` for all TU games `v` and `w`. -/
def IsAdditive (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ψ (v + w) = ψ v + ψ w

/-- Marginality axiom (Young 1985): if player `i` has the same marginal contributions in `v` and
`w`, then `ψ v i = ψ w i`. -/
def SatisfiesMarginality (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ∀ i : N,
    (∀ S : Finset N, i ∉ S → v (insert i S) - v S = w (insert i S) - w S) →
    ψ v i = ψ w i

/-- Strong monotonicity axiom (Young 1985): if player `i`'s marginal contributions in `w` dominate
those in `v` for every coalition, then `ψ v i ≤ ψ w i`. -/
def IsStronglyMonotone (ψ : TUGame N → (N → ℝ)) : Prop :=
  ∀ v w : TUGame N, ∀ i : N,
    (∀ S : Finset N, i ∉ S → v (insert i S) - v S ≤ w (insert i S) - w S) →
    ψ v i ≤ ψ w i

/-- A coalition weight function `δ : Finset N → ℝ` is balanced if its weights are nonnegative,
`δ ∅ = 0`, and the weights of coalitions containing each player `i` sum to `1`. -/
def IsBalanced (δ : Finset N → ℝ) : Prop :=
  (∀ S : Finset N, 0 ≤ δ S) ∧ δ ∅ = 0 ∧
    ∀ i : N, ∑ S ∈ Finset.univ.filter (i ∈ ·), δ S = 1

/-- A TU game `v` is balanced if every balanced weight function `δ` satisfies
`∑ S, δ S * v S ≤ v Finset.univ`. -/
def IsBalancedGame (v : TUGame N) : Prop :=
  ∀ δ : Finset N → ℝ, IsBalanced δ → ∑ S : Finset N, δ S * v S ≤ v Finset.univ

/-- A TU game `v` is convex (supermodular) if `v S + v T ≤ v (S ∪ T) + v (S ∩ T)` for all
coalitions `S` and `T`. -/
def IsConvexGame (v : TUGame N) : Prop :=
  ∀ S T : Finset N, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

end Vocabulary

/-- Pointwise evaluation and finite-sum laws for the real vector space `TUGame N`
(Peleg & Sudhölter 2007, Chapter 2; Maschler, Solan & Zamir 2013, Chapter 16). -/
def Claim.tuGame_vector_space_evaluation_laws : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N],
    (∀ {v w : TUGame N}, (∀ S : Finset N, v S = w S) → v = w) ∧
    (∀ (f : Finset N → ℝ) (hf : f ∅ = 0), ((TUGame.mk f hf : TUGame N) : Finset N → ℝ) = f) ∧
    (∀ v : TUGame N, v ∅ = 0) ∧
    (∀ S : Finset N, (0 : TUGame N) S = 0) ∧
    (∀ (v w : TUGame N) (S : Finset N), (v + w) S = v S + w S) ∧
    (∀ (v : TUGame N) (S : Finset N), (-v) S = -v S) ∧
    (∀ (v w : TUGame N) (S : Finset N), (v - w) S = v S - w S) ∧
    (∀ (c : ℝ) (v : TUGame N) (S : Finset N), (c • v) S = c * v S) ∧
    (∀ {ι : Type v} (s : Finset ι) (f : ι → TUGame N) (S : Finset N),
      (∑ k ∈ s, f k) S = ∑ k ∈ s, f k S)

/-- Coordinate bounding-box inequalities, convexity, closedness, and compactness of `core v`
(Peleg & Sudhölter 2007, Chapter 3; Maschler, Solan & Zamir 2013, Chapter 17). -/
def Claim.core_bounds_convexity_and_compactness : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N],
    (∀ {v : TUGame N} {x : N → ℝ},
      x ∈ core v ↔ (∑ i, x i = v Finset.univ) ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i) ∧
    (∀ {v : TUGame N} {x : N → ℝ}, x ∈ core v → ∀ i : N, v {i} ≤ x i) ∧
    (∀ {v : TUGame N} {x : N → ℝ}, x ∈ core v →
      ∀ i : N, x i ≤ v Finset.univ - ∑ j ∈ Finset.univ.erase i, v {j}) ∧
    (∀ {v : TUGame N} {x : N → ℝ}, x ∈ core v →
      ∀ i : N, x i ≤ v Finset.univ - v (Finset.univ.erase i)) ∧
    (∀ v : TUGame N, Convex ℝ (core v) ∧ IsClosed (core v) ∧ IsCompact (core v))

/-- Unanimity Basis Theorem and Möbius inversion on `Finset N` (Shapley 1953; Harsanyi 1959;
Peleg & Sudhölter 2007, Chapter 8): linearity and Möbius inversion of `harsanyiDividend`, together
with unique expansion in and linear independence of the nonempty unanimity games. -/
def Claim.unanimity_basis_and_mobius_inversion : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N],
    unanimityGame (∅ : Finset N) = 0 ∧
    (∀ {T : Finset N}, T.Nonempty →
      ∀ S : Finset N, unanimityGame T S = if T ⊆ S then 1 else 0) ∧
    (∀ v : TUGame N, harsanyiDividend v ∅ = 0) ∧
    (∀ T : Finset N, harsanyiDividend (0 : TUGame N) T = 0) ∧
    (∀ (v w : TUGame N) (T : Finset N),
      harsanyiDividend (v + w) T = harsanyiDividend v T + harsanyiDividend w T) ∧
    (∀ (v w : TUGame N) (T : Finset N),
      harsanyiDividend (v - w) T = harsanyiDividend v T - harsanyiDividend w T) ∧
    (∀ (c : ℝ) (v : TUGame N) (T : Finset N),
      harsanyiDividend (c • v) T = c * harsanyiDividend v T) ∧
    (∀ {ι : Type v} (s : Finset ι) (f : ι → TUGame N) (T : Finset N),
      harsanyiDividend (∑ k ∈ s, f k) T = ∑ k ∈ s, harsanyiDividend (f k) T) ∧
    (∀ (v : TUGame N) (S : Finset N), ∑ T ∈ S.powerset, harsanyiDividend v T = v S) ∧
    (∀ {T : Finset N}, T.Nonempty →
      ∀ U : Finset N, harsanyiDividend (unanimityGame T) U = if U = T then 1 else 0) ∧
    (∀ v : TUGame N,
      v = ∑ T ∈ Finset.univ.filter Finset.Nonempty, harsanyiDividend v T • unanimityGame T) ∧
    (∀ (v : TUGame N) (c : Finset N → ℝ),
      v = ∑ T ∈ Finset.univ.filter Finset.Nonempty, c T • unanimityGame T →
      ∀ {T : Finset N}, T.Nonempty → c T = harsanyiDividend v T) ∧
    LinearIndependent ℝ (fun T : {T : Finset N // T.Nonempty} => unanimityGame T.1)

/-- Structural and telescoping laws for player orderings, initial segments, predecessor sets, and
marginal contribution vectors (Shapley 1953, 1971). -/
def Claim.marginal_vector_telescoping_laws : Prop :=
  (∀ {N : Type u} [Fintype N] (σ : Fin (Fintype.card N) ≃ N),
    (∀ {k : ℕ} {j : N}, j ∈ initialSegment σ k ↔ (σ.symm j : ℕ) < k) ∧
    (∀ {i j : N}, j ∈ predecessors σ i ↔ σ.symm j < σ.symm i) ∧
    (∀ i : N, i ∉ predecessors σ i) ∧
    initialSegment σ 0 = ∅ ∧
    initialSegment σ (Fintype.card N) = Finset.univ ∧
    (∀ k : Fin (Fintype.card N),
      predecessors σ (σ k) = initialSegment σ k.1 ∧ σ k ∉ initialSegment σ k.1)) ∧
  (∀ {N : Type u} [Fintype N] [DecidableEq N],
    (∀ (σ : Fin (Fintype.card N) ≃ N) (k : Fin (Fintype.card N)),
      insert (σ k) (initialSegment σ k.1) = initialSegment σ (k.1 + 1)) ∧
    (∀ (v : TUGame N) (σ : Fin (Fintype.card N) ≃ N),
      (∀ k : Fin (Fintype.card N),
        marginalVector v σ (σ k) = v (initialSegment σ (k.1 + 1)) - v (initialSegment σ k.1)) ∧
      (∀ {m : ℕ}, m ≤ Fintype.card N →
        ∑ i ∈ initialSegment σ m, marginalVector v σ i = v (initialSegment σ m)) ∧
      ∑ i : N, marginalVector v σ i = v Finset.univ))

/-- Equivalence of the coalition-size weighted, uniform-ordering average, and Harsanyi dividend
formulas for `shapleyValue`, together with linearity and satisfaction of Efficiency, Symmetry,
Null-Player, Additivity, Strong Monotonicity, and Marginality (Shapley 1953; Harsanyi 1959;
Young 1985). -/
def Claim.shapley_value_canonical_formulas : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N],
    (∀ i : N, shapleyValue (0 : TUGame N) i = 0) ∧
    (∀ (v w : TUGame N) (i : N), shapleyValue (v + w) i = shapleyValue v i + shapleyValue w i) ∧
    (∀ (c : ℝ) (v : TUGame N) (i : N), shapleyValue (c • v) i = c * shapleyValue v i) ∧
    (∀ {ι : Type v} (s : Finset ι) (f : ι → TUGame N) (i : N),
      shapleyValue (∑ k ∈ s, f k) i = ∑ k ∈ s, shapleyValue (f k) i) ∧
    (∀ (v : TUGame N) (i : N),
      shapleyValue v i =
        (1 / ((Fintype.card N).factorial : ℝ)) *
          ∑ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ i) ∧
    (∀ {T : Finset N}, T.Nonempty →
      ∀ i : N, shapleyValue (unanimityGame T) i = if i ∈ T then 1 / (T.card : ℝ) else 0) ∧
    (∀ (v : TUGame N) (i : N),
      shapleyValue v i = ∑ T ∈ Finset.univ.filter (i ∈ ·), harsanyiDividend v T / (T.card : ℝ)) ∧
    (∀ {ψ : TUGame N → (N → ℝ)}, IsStronglyMonotone ψ → SatisfiesMarginality ψ) ∧
    IsEfficient (shapleyValue (N := N)) ∧
    IsSymmetric (shapleyValue (N := N)) ∧
    SatisfiesNullPlayer (shapleyValue (N := N)) ∧
    IsAdditive (shapleyValue (N := N)) ∧
    IsStronglyMonotone (shapleyValue (N := N)) ∧
    SatisfiesMarginality (shapleyValue (N := N))

/-- Shapley's Axiomatization Theorem (Shapley 1953; Peleg & Sudhölter 2007, Theorem 8.1.3):
a value `ψ : TUGame N → (N → ℝ)` satisfies Efficiency, Symmetry, Null-Player, and Additivity if
and only if `ψ = shapleyValue`. -/
def Claim.shapley_axiomatization : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N] (ψ : TUGame N → (N → ℝ)),
    (IsEfficient ψ ∧ IsSymmetric ψ ∧ SatisfiesNullPlayer ψ ∧ IsAdditive ψ) ↔ ψ = shapleyValue

/-- Young's Monotonicity Axiomatization Theorems (Young 1985; Peleg & Sudhölter 2007, Chapter 8):
Efficiency, Symmetry, and Marginality (equivalently, Strong Monotonicity) uniquely characterize
`shapleyValue` without assuming Additivity. -/
def Claim.young_monotonicity_axiomatizations : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N] (ψ : TUGame N → (N → ℝ)),
    ((IsEfficient ψ ∧ IsSymmetric ψ ∧ SatisfiesMarginality ψ) ↔ ψ = shapleyValue) ∧
    ((IsEfficient ψ ∧ IsSymmetric ψ ∧ IsStronglyMonotone ψ) ↔ ψ = shapleyValue)

/-- Bondareva–Shapley Theorem (Bondareva 1963; Shapley 1967; Peleg & Sudhölter 2007,
Theorem 3.1.4): a finite cooperative TU game has a nonempty core if and only if it is balanced. -/
def Claim.bondareva_shapley_core_nonemptiness : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N] (v : TUGame N),
    (core v).Nonempty ↔ IsBalancedGame v

/-- Characterization of convex (supermodular) TU games via increasing marginal contributions and
membership of all marginal vectors in the core (Shapley 1971; Ichiishi 1981; Peleg & Sudhölter
2007, Section 3.5), together with core nonemptiness, balancedness, and Shapley value membership in
the core. -/
def Claim.convex_game_marginal_core_characterization : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N] (v : TUGame N),
    (IsConvexGame v ↔
      ∀ S T : Finset N, S ⊆ T → ∀ i : N, i ∉ T → v (insert i S) - v S ≤ v (insert i T) - v T) ∧
    (IsConvexGame v → ∀ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ ∈ core v) ∧
    (IsConvexGame v ↔ ∀ σ : Fin (Fintype.card N) ≃ N, marginalVector v σ ∈ core v) ∧
    (IsConvexGame v → (core v).Nonempty ∧ IsBalancedGame v ∧ shapleyValue v ∈ core v)

/-- Edmonds–Shapley Core Vertex Theorem (Edmonds 1970; Shapley 1971; Peleg & Sudhölter 2007,
Chapter 3): for any convex TU game `v`, `core v` equals the convex hull of the set of all marginal
contribution vectors `marginalVector v σ`. -/
def Claim.convex_game_core_convex_hull_marginal_vectors : Prop :=
  ∀ {N : Type u} [Fintype N] [DecidableEq N] {v : TUGame N},
    IsConvexGame v → core v = convexHull ℝ (Set.range (marginalVector v))

end TruthMines.GameTheory.CooperativeGames
