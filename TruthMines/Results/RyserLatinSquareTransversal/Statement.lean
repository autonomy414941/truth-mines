module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Statements for Signed Weights, Universal Abelian Quotients, and Transversals of Latin Squares

Declares the Latin square, integer cell-weight, cyclic block-pattern, universal abelian quotient,
and transversal/autotopism vocabulary together with the formally settled claims (`Claim.*`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.RyserLatinSquareTransversal

/-- A Latin square of order `n` is an `n × n` array over `Fin n` in which every row and every
column is a permutation of `Fin n`. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Bijective (L i)) ∧
  (∀ j : Fin n, Function.Bijective (fun i => L i j))

/-- A Latin square of positive order `n` is reduced if its `0`-th column and `0`-th row are the
identity on `Fin n`. -/
def IsReduced {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, L i 0 = i) ∧ (∀ j : Fin n, L 0 j = j)

/-- Row margin `u_i = ∑_j w_{i,j}` of an integer cell-weight assignment `w`. -/
def rowMargin {n : ℕ} (w : Fin n → Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n, w i j

/-- Column margin `v_j = ∑_i w_{i,j}` of an integer cell-weight assignment `w`. -/
def colMargin {n : ℕ} (w : Fin n → Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ i : Fin n, w i j

/-- Symbol margin `s_k = ∑_{L(i,j)=k} w_{i,j}` of an integer cell-weight assignment `w`. -/
def symMargin {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ) (k : Fin n) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if L i j = k then w i j else 0

/-- `HasMargins L w u v s` asserts that `w` has row sums `u`, column sums `v`, and symbol sums `s`. -/
def HasMargins {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ)
    (u v s : Fin n → ℤ) : Prop :=
  rowMargin w = u ∧ colMargin w = v ∧ symMargin L w = s

/-- `AttainableMargins L u v s` asserts the existence of an integer cell-weight assignment realizing
prescribed row, column, and symbol margins `(u, v, s)`. -/
def AttainableMargins {n : ℕ} (L : Fin n → Fin n → Fin n) (u v s : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → Fin n → ℤ, HasMargins L w u v s

/-- Transport an integer cell-weight assignment along row and column permutations `ρ, γ`. -/
def IsKWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ) (k : ℤ) : Prop :=
  HasMargins L w (fun _ => k) (fun _ => k) (fun _ => k)

/-- `HasKWeight L k` asserts that `L` admits an integer `k`-weight. -/
def HasKWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (k : ℤ) : Prop :=
  AttainableMargins L (fun _ => k) (fun _ => k) (fun _ => k)

/-- `HasOddWeight L` asserts that `L` admits an integer `k`-weight for some odd integer `k`. -/
def HasOddWeight {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  ∃ k : ℤ, Odd k ∧ HasKWeight L k

def nearOneVec {n : ℕ} (x₀ : Fin n) (x : Fin n) : ℤ :=
  if x = x₀ then 0 else 1

/-- `IsNearOneWeightAt L w i₀ j₀ k₀` asserts that `w` is an integer near `1`-weight on `L`
missing row `i₀`, column `j₀`, and symbol `k₀`. -/
def IsNearOneWeightAt {n : ℕ} (L : Fin n → Fin n → Fin n) (w : Fin n → Fin n → ℤ)
    (i₀ j₀ k₀ : Fin n) : Prop :=
  HasMargins L w (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)

/-- `HasNearOneWeight L i₀ j₀` asserts that `L` admits an integer near `1`-weight missing
prescribed row `i₀`, prescribed column `j₀`, and some symbol `k₀`. -/
def HasNearOneWeight {n : ℕ} (L : Fin n → Fin n → Fin n) (i₀ j₀ : Fin n) : Prop :=
  ∃ k₀ : Fin n, AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)

def HasCyclicBlockPattern {n : ℕ} (L : Fin n → Fin n → Fin n) (m q : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ q ∧ n = m * q ∧
    ∃ (ρ γ σ : Fin n ≃ ZMod m × Fin q),
      (∀ i j : Fin n, (σ (L i j)).1 = (ρ i).1 + (γ j).1) ∧
      (∀ x y : ZMod m,
        IsLatinSquare (fun r c : Fin q => (σ (L (ρ.symm (x, r)) (γ.symm (y, c)))).2))

/-- A transversal of `L` is given by a column-selection permutation `c : Fin n → Fin n` whose
selected symbols `i ↦ L i (c i)` also form a permutation of `Fin n`. -/
def IsTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) (c : Fin n → Fin n) : Prop :=
  Function.Bijective c ∧ Function.Bijective (fun i => L i (c i))

/-- `HasTransversal L` asserts that `L` possesses a full transversal (`1`-plex). -/
def HasTransversal {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  ∃ c : Fin n → Fin n, IsTransversal L c

/-- `(R, C, S)` is a Latin subsquare of `L` if `|R| = |C| = |S|` and `L` maps `R × C` into `S`. -/
def IsLatinSubsquare {n : ℕ} (L : Fin n → Fin n → Fin n)
    (R C S : Finset (Fin n)) : Prop :=
  R.card = C.card ∧ C.card = S.card ∧ ∀ i ∈ R, ∀ j ∈ C, L i j ∈ S

/-- A Latin subsquare `(R, C, S)` has a transversal if there is a map `c : Fin n → Fin n` sending
`R` bijectively onto `C` such that `i ↦ L i (c i)` sends `R` bijectively onto `S`. -/
def SubsquareHasTransversal {n : ℕ} (L : Fin n → Fin n → Fin n)
    (R C S : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → Fin n,
    Set.BijOn c (R : Set (Fin n)) (C : Set (Fin n)) ∧
    Set.BijOn (fun i => L i (c i)) (R : Set (Fin n)) (S : Set (Fin n))

/-- `(α, β, γ)` is an autotopism of `L` if `L (α i) (β j) = γ (L i j)` for all `i, j`. -/
def IsAutotopism {n : ℕ} (L : Fin n → Fin n → Fin n)
    (α β γ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, L (α i) (β j) = γ (L i j)

/-! ## Universal abelian quotient and autotopism fixed-point sets -/

/-- Standard basis vector `e_i : Fin n → ℤ` equal to `1` at `i` and `0` elsewhere. -/
def basisVec {n : ℕ} (i : Fin n) (x : Fin n) : ℤ :=
  if x = i then 1 else 0

/-- Generating relations `e_0` and `e_i + e_j - e_{L(i,j)}` of the reduced square `L`. -/
def relGens {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : Set (Fin n → ℤ) :=
  {basisVec 0} ∪ {v | ∃ i j : Fin n, v = basisVec i + basisVec j - basisVec (L i j)}

/-- Additive subgroup of `Fin n → ℤ` generated by `e_0` and `e_i + e_j - e_{L(i,j)}`. -/
def relSubgroup {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure (relGens L)

/-- The universal abelian group `H_L` associated with a reduced Latin square `L`. -/
abbrev UnivGroup {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : Type :=
  (Fin n → ℤ) ⧸ relSubgroup L

/-- Canonical generator `g_i ∈ H_L` corresponding to symbol/index `i ∈ Fin n`. -/
def gen {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) (i : Fin n) : UnivGroup L :=
  QuotientAddGroup.mk (basisVec i)

/-- The fiber `{x ∈ Fin n | gen L x = h}` of an element `h ∈ UnivGroup L`. -/
noncomputable def genFiber {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n)
    (h : UnivGroup L) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => gen L x = h

/-- The uniform fiber multiplicity `q = |{x ∈ Fin n | gen L x = 0}|` of `L`. -/
noncomputable def mult {n : ℕ} [NeZero n] (L : Fin n → Fin n → Fin n) : ℕ :=
  (genFiber L 0).card

/-- The fixed-point set `{x : Fin n | τ x = x}` of a permutation `τ`. -/
def fixSet {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => τ x = x

/-! ## Claims -/

/-- Exact integer margin criterion on reduced Latin squares via `UnivGroup L`. -/
def Claim.attainableMargins_iff_reduced : Prop :=
  ∀ {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n},
    IsReduced L → ∀ (u v s : Fin n → ℤ),
      AttainableMargins L u v s ↔
        (∑ i : Fin n, u i) = (∑ k : Fin n, s k) ∧
        (∑ j : Fin n, v j) = (∑ k : Fin n, s k) ∧
        (∑ i : Fin n, (u i + v i - s i) • gen L i) = 0

/-- Uniform fiber cardinality for attainable missing symbols of a near `1`-weight on a reduced square. -/
def Claim.card_nearOneWeight_missing_symbols_reduced : Prop :=
  ∀ {n : ℕ} [NeZero n] {L : Fin n → Fin n → Fin n},
    IsLatinSquare L → IsReduced L → ∀ (i₀ j₀ : Fin n),
      by classical exact
        (Finset.univ.filter fun k₀ : Fin n =>
          AttainableMargins L (nearOneVec i₀) (nearOneVec j₀) (nearOneVec k₀)).card = mult L

/-- Summary characterization of signed integer weights on Latin squares. -/
def Claim.signed_weights_complete_characterization : Prop :=
  ∀ {n : ℕ} {L : Fin n → Fin n → Fin n},
    IsLatinSquare L →
      HasKWeight L 2 ∧
      (Odd n → HasKWeight L 1) ∧
      (∀ i₀ j₀ : Fin n, HasNearOneWeight L i₀ j₀) ∧
      ((¬ HasOddWeight L ↔ ¬ HasKWeight L 1) ∧
       (¬ HasOddWeight L ↔ ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) ∧
       (¬ HasOddWeight L ↔
         ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q))

/-- Resolution of Pula's §5 Question (ii): every Latin square admits a near `1`-weight with
arbitrary prescribed missing row and column. -/
def Claim.every_latin_square_has_near_one_weight : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L → ∀ i₀ j₀ : Fin n, HasNearOneWeight L i₀ j₀

/-- Resolution of Pula's §5 Question (i): odd-weight obstruction characterization via
`2`-adic odd-sized cyclic block patterns. -/
def Claim.no_odd_weight_iff_odd_cyclic_block_pattern : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n),
    IsLatinSquare L →
      (¬ HasOddWeight L ↔ ¬ HasKWeight L 1) ∧
      (¬ HasOddWeight L ↔ ∃ m q : ℕ, 1 ≤ m ∧ Odd q ∧ HasCyclicBlockPattern L (2 * m) q) ∧
      (¬ HasOddWeight L ↔
        ∃ a q : ℕ, 1 ≤ a ∧ Odd q ∧ n = 2 ^ a * q ∧ HasCyclicBlockPattern L (2 ^ a) q)

/-- Heinrich's maximal-subsquare transversal extension (`n = 2f + 1`). -/
def Claim.transversal_of_maximal_subsquare : Prop :=
  ∀ (n : ℕ) (L : Fin n → Fin n → Fin n) (R C S : Finset (Fin n)),
    IsLatinSquare L → IsLatinSubsquare L R C S → n = 2 * R.card + 1 →
      SubsquareHasTransversal L R C S → HasTransversal L

/-- Odd-prime self-autotopism transversal theorem. -/
def Claim.transversal_of_odd_prime_self_autotopism : Prop :=
  ∀ (p : ℕ) (L : Fin p → Fin p → Fin p) (α β γ : Equiv.Perm (Fin p)),
    IsLatinSquare L → Nat.Prime p → Odd p → IsAutotopism L α β γ →
      α ^ p = 1 → β ^ p = 1 → γ ^ p = 1 → (α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) →
      HasTransversal L

/-- One-moving-cycle prime-order autotopism transversal extension (`n = p + f`, `1 ≤ f < p`). -/
def Claim.transversal_of_prime_autotopism_one_moving_cycle : Prop :=
  ∀ (n p f : ℕ) (L : Fin n → Fin n → Fin n) (α β γ : Equiv.Perm (Fin n)),
    IsLatinSquare L → Nat.Prime p → 1 ≤ f → f < p → n = p + f →
      IsAutotopism L α β γ → α ^ p = 1 → β ^ p = 1 → γ ^ p = 1 →
      (α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) →
      SubsquareHasTransversal L (fixSet α) (fixSet β) (fixSet γ) →
      HasTransversal L

/-- Two-moving-cycles prime-order autotopism transversal extension (`n = 2p + f`, `Odd f`, `f < p`). -/
def Claim.transversal_of_prime_autotopism_two_moving_cycles : Prop :=
  ∀ (n p f : ℕ) (L : Fin n → Fin n → Fin n) (α β γ : Equiv.Perm (Fin n)),
    IsLatinSquare L → Nat.Prime p → Odd f → f < p → n = 2 * p + f →
      IsAutotopism L α β γ → α ^ p = 1 → β ^ p = 1 → γ ^ p = 1 →
      (α ≠ 1 ∨ β ≠ 1 ∨ γ ≠ 1) →
      SubsquareHasTransversal L (fixSet α) (fixSet β) (fixSet γ) →
      HasTransversal L

end TruthMines.Results.RyserLatinSquareTransversal
