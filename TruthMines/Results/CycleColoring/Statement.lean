module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-!
# Symmetric finitely dependent proper colorings of cycles and the Mallows cycle analogue

Cylinder equations and Mallows building-number marginals for Holroyd, Hutchcroft
and Levy, *Finitely dependent cycle coloring* (Electron. Commun. Probab. **23**
(2018), Paper No. 64, §6, Problem 1, p. 11; `arXiv:1707.09374v1`, §6, Open
Problem (i), p. 13), together with the finite-interval Mallows coloring marginals
of Holroyd, Hutchcroft and Levy, *Mallows permutations and finite dependence*
(Ann. Probab. **48** (2020), no. 1, 343–379; `arXiv:1706.09526v1`, §2–§3).

The length of a word is the size of its cycle. While §6(i) is posed for cycle
lengths `n ≥ 3`, the construction works uniformly for all `n ≥ 2`, where for
`n = 2` the edge is read in both directions.
-/

@[expose] public section

namespace TruthMines.Results.CycleColoring

variable {α : Type} [Fintype α]

/-- Cylinder weight after summing over single missing sites in cyclic order.
The prefix is used only to accumulate the completed part of the word. -/
noncomputable def marginal (p : List α → ℝ) : List α → List (List α) → ℝ
  | u, [] => p u
  | u, w :: ws => ∑ i : α, marginal p (u ++ i :: w) ws

/-- A single dihedral- and color-invariant family for all cycle sizes `n ≥ 2`.
The last equation is one-dependence in joint cylinder form. In particular, if
two sets of sites have graph distance greater than one, each interval in their
union belongs to just one of the sets, so the joint probability is the product
of the two marginal probabilities. The all-empty instance gives total mass one
on each cycle of size at least two. -/
structure CycleLaws (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  rotate (i w) : p (i :: w) = p (w ++ [i])
  reverse (w) : p w.reverse = p w
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (List α))
      (h : 2 ≤ blocks.length + blocks.flatten.length) :
    marginal p [] blocks = (blocks.map c).prod

/-- For every `q ≥ 5` there are dihedral- and color-symmetric one-dependent
proper `q`-colorings of all cycles, with common interval marginals. -/
def Claim.one_dependent_cycles : Prop :=
  ∀ (q : ℕ), 5 ≤ q → ∃ p c : List (Fin q) → ℝ, CycleLaws p c

/-- The `t`-integer `[m]_t = 1 + t + ⋯ + t^{m - 1}`. -/
def qInt (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, t ^ j

/-- Inversion count `#{ (i, j) ∈ [n]² | i < j ∧ σ j < σ i }` of `σ ∈ S_n`. -/
def invCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- Proper building relation `σ ⊢ w` of Holroyd–Hutchcroft–Levy (`arXiv:1706.09526v1`, §2):
for every arrival threshold `m`, the subword `(w_i : σ(i) ≤ m)` has no adjacent equal colors. -/
def IsProperBuilding {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → α) : Prop :=
  ∀ m : Fin n,
    (((List.finRange n).filter fun i => decide (σ i ≤ m)).map w).IsChain (· ≠ ·)

/-- Building number `B_t(w) = ∑_{σ ∈ S_{|w|}} 1[σ ⊢ w] t^{inv(σ)}` (`arXiv:1706.09526v1`, §3). -/
noncomputable def buildingNumber (t : ℝ) (w : List α) : ℝ := by
  classical
  exact ∑ σ : Equiv.Perm (Fin w.length),
    if IsProperBuilding σ w.get then t ^ invCount σ else 0

/-- Partition function `Z(t, q, n) = ∑_{w ∈ [q]^n} B_t(w)` (`arXiv:1706.09526v1`, §3). -/
noncomputable def mallowsPartition (q : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin q, buildingNumber t (List.ofFn w)

/-- Finite-interval marginal `P^{col}_{t, q}(w) = B_t(w) / Z(t, q, |w|)` of the
Holroyd–Hutchcroft–Levy Mallows coloring process (`arXiv:1706.09526v1`, §3, eq. (8)). -/
noncomputable def mallowsColoring (q : ℕ) (t : ℝ) (w : List (Fin q)) : ℝ :=
  buildingNumber t w / mallowsPartition q t w.length

/-- Sum a word weight over `g` consecutive unspecified sites inserted between `u` and `v`. -/
noncomputable def sumGap (p : List α → ℝ) : ℕ → List α → List α → ℝ
  | 0, u, v => p (u ++ v)
  | g + 1, u, v => ∑ i : α, sumGap p g (u ++ [i]) v

/-- Joint cylinder weight on a cycle after summing over a run of `g` unspecified sites
preceding each observed interval `w` in `(g, w) :: ws`. -/
noncomputable def kmarginal (p : List α → ℝ) : List α → List (ℕ × List α) → ℝ
  | u, [] => p u
  | u, (g, w) :: ws => sumGap (fun pref => kmarginal p pref ws) g u w

/-- Total cycle length `(g₁ + |w₁|) + ⋯ + (gₘ + |wₘ|)` of a gap-and-interval specification. -/
def cycleLength : List (ℕ × List α) → ℕ
  | [] => 0
  | (g, w) :: ws => g + w.length + cycleLength ws

/-- A single dihedral- and color-invariant family of `k`-dependent proper colorings across
all cycle sizes `n ≥ 2` (in particular all `n ≥ 3`) with common interval marginal `c`.
Each entry `(g, w)` of `blocks` specifies `g ≥ k` consecutive unspecified sites followed by
an observed interval `w` in cyclic order. -/
structure KCycleLaws (k : ℕ) (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  total (n : ℕ) (hn : 2 ≤ n) : (∑ w : Fin n → α, p (List.ofFn w)) = 1
  rotate (i w) : p (i :: w) = p (w ++ [i])
  reverse (w) : p w.reverse = p w
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (ℕ × List α))
      (hgap : ∀ b ∈ blocks, k ≤ b.1)
      (hlen : 2 ≤ cycleLength blocks) :
    kmarginal p [] blocks = (blocks.map fun b => c b.2).prod

/-- Affirmative resolution of the Mallows cycle-analogue question in Holroyd, Hutchcroft
and Levy (`arXiv:1707.09374v1`, §6, Open Problem (i), p. 13): for every `k ≥ 1` and
`q ≥ 3` with `2 (k + 1) < q * k`—including `(1, 5)`, `(2, 4)`, `(3, 3)`, and all larger
`(k, q)` in the Mallows regime—there exist `t ∈ (0, 1)` solving the Mallows tuning
equation `q * t * [k]_t = (1 + t) * [k + 1]_t` (`arXiv:1706.09526v1`, §3, eq. (7)) and
dihedral- and color-symmetric `k`-dependent proper `q`-colorings of all cycles (`n ≥ 2`,
hence all `n ≥ 3`) whose contiguous-interval marginals agree with the Mallows coloring
law `P^{col}_{t, q}` (`mallowsColoring q t`). -/
def Claim.mallows_k_dependent_cycles : Prop :=
  ∀ (k q : ℕ), 1 ≤ k → 3 ≤ q → 2 * (k + 1) < q * k →
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t ∧
      ∃ p : List (Fin q) → ℝ, KCycleLaws k p (mallowsColoring q t)

end TruthMines.Results.CycleColoring
