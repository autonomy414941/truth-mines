module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements for Strict Asymptotic Wilf Density Gap and Zhai's Limiting Density

Defines numerical semigroups (`IsNumericalSemigroup`), their conductor `conductor`, left count
`leftCount`, multiplicity `multiplicity`, minimal generating set `minGens`, embedding dimension
`embeddingDim`, explicit rational constants (`wilfGap`, `conductorCutoff`), Zhai's density
function `zhaiF`, and the headline claims.
-/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.WilfKunzCertificates

/-- A numerical semigroup is a cofinite additive submonoid of `ℕ`. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (Set.univ \ (S : Set ℕ)).Finite

theorem isNumericalSemigroup_iff_eventually_mem (S : AddSubmonoid ℕ) :
    IsNumericalSemigroup S ↔ ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ∈ S := by
  constructor
  · intro hS
    refine ⟨hS.toFinset.sup id + 1, ?_⟩
    intro x hx
    by_contra hxS
    have hmem : x ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨Set.mem_univ x, hxS⟩
    have hle : x ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨K, hK⟩
    refine (Set.finite_lt_nat K).subset ?_
    intro x hx
    have hxnot : x ∉ S := hx.2
    change x < K
    by_contra hge
    exact hxnot (hK x (Nat.le_of_not_lt hge))

/-- The conductor `c(S)`: the least `c : ℕ` such that every `x ≥ c` belongs to `S`. -/
noncomputable def conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find ((isNumericalSemigroup_iff_eventually_mem S).mp hS)

theorem mem_of_conductor_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx : conductor S hS ≤ x) : x ∈ S :=
  Nat.find_spec ((isNumericalSemigroup_iff_eventually_mem S).mp hS) x hx

/-- The finite set of left (sporadic) elements `S ∩ [0, c(S))`. -/
noncomputable def leftElements (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS)).filter (· ∈ S)

/-- `n(S) = |S ∩ [0, c(S))|`, the number of elements of `S` strictly below the conductor. -/
noncomputable def leftCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (leftElements S hS).card

theorem exists_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ x : ℕ, 0 < x ∧ x ∈ S :=
  ⟨max 1 (conductor S hS), by positivity, mem_of_conductor_le S hS (le_max_right _ _)⟩

/-- The multiplicity `m(S)`: the least positive element of `S`. -/
noncomputable def multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find (exists_pos_mem S hS)

/-- An irreducible (minimal) positive generator of `S`. -/
def IsMinimalGen (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∈ S ∧ ∀ a b : ℕ, a ∈ S → b ∈ S → 0 < a → 0 < b → x ≠ a + b

/-- The unique finite minimal generating set of a numerical semigroup `S`. -/
noncomputable def minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS + multiplicity S hS + 1)).filter (IsMinimalGen S)

/-- Embedding dimension `e(S) = |minGens S|`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (minGens S hS).card

/-- `γ_d = 1 / (128 d (d + 1))`. -/
def wilfGamma (d : ℕ) : ℚ :=
  1 / (128 * (d : ℚ) * ((d : ℚ) + 1))

/-- `v_d = 1 / (4 (d + 1))`. -/
def wilfV (d : ℕ) : ℚ :=
  1 / (4 * ((d : ℚ) + 1))

/-- `r_d = v_d * γ_d / 32`. -/
def wilfR (d : ℕ) : ℚ :=
  wilfV d * wilfGamma d / 32

/-- `t_d = 1 - 1 / (16 d)`. -/
def wilfT (d : ℕ) : ℚ :=
  1 - 1 / (16 * (d : ℚ))

/-- `M_0(d) = (1 + 1 / r_d)^d`. -/
def wilfM0 (d : ℕ) : ℚ :=
  (1 + 1 / wilfR d) ^ d

/-- Explicit uniform relative deficit constant `δ_d`. -/
def wilfDelta (d : ℕ) : ℚ :=
  min (1 / (2 * wilfM0 d))
    (min (wilfV d)
      (min (2 * wilfV d * wilfR d)
        (wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d)))

/-- Explicit rational Wilf density gap `b_e = δ_{e-1} / (2 e) > 0` (`e ≥ 3`). -/
def wilfGap (e : ℕ) : ℚ :=
  wilfDelta (e - 1) / (2 * (e : ℚ))

/-- Symbolic rational conductor cutoff `C_e = (1 + 2 e / δ_{e-1})^e - 1` (`e ≥ 3`). -/
def conductorCutoff (e : ℕ) : ℚ :=
  (1 + 2 * (e : ℚ) / wilfDelta (e - 1)) ^ e - 1

/-- Set of Wilf densities `n(S) / c(S)` over all numerical semigroups `S` of embedding
dimension `e` and multiplicity `m(S) > M`. -/
def zhaiDensitySet (M e : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S),
    embeddingDim S hS = e ∧ M < multiplicity S hS ∧
    x = (leftCount S hS : ℝ) / (conductor S hS : ℝ)}

/-- Zhai's asymptotic density function `F(M, e) = inf { n(S)/c(S) : e(S) = e, m(S) > M }`. -/
noncomputable def zhaiF (M e : ℕ) : ℝ :=
  sInf (zhaiDensitySet M e)

/-- Strict rational Wilf density gap above `1 / e` for large conductors (`e ≥ 3`, `m > e`). -/
def Claim.strict_wilf_density_gap : Prop :=
  ∀ (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S),
    3 ≤ embeddingDim S hS →
    embeddingDim S hS < multiplicity S hS →
    conductorCutoff (embeddingDim S hS) < (conductor S hS : ℚ) →
    1 / (embeddingDim S hS : ℚ) + wilfGap (embeddingDim S hS) <
      (leftCount S hS : ℚ) / (conductor S hS : ℚ)

/-- Real-valued formulation of `Claim.strict_wilf_density_gap`. -/
def Claim.strict_wilf_density_gap_real : Prop :=
  ∀ (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S),
    3 ≤ embeddingDim S hS →
    embeddingDim S hS < multiplicity S hS →
    (conductorCutoff (embeddingDim S hS) : ℝ) < (conductor S hS : ℝ) →
    1 / (embeddingDim S hS : ℝ) + (wilfGap (embeddingDim S hS) : ℝ) <
      (leftCount S hS : ℝ) / (conductor S hS : ℝ)

/-- At every fixed embedding dimension `e`, only finitely many numerical semigroups violate
Wilf's inequality `c(S) ≤ e(S) n(S)`. -/
def FiniteWilfCounterexamplesAtFixedEmbeddingDim : Prop :=
  ∀ e : ℕ, ({S : AddSubmonoid ℕ | ∃ hS : IsNumericalSemigroup S,
    embeddingDim S hS = e ∧ e * leftCount S hS < conductor S hS}).Finite

def Claim.finiteWilfCounterexamplesAtFixedEmbeddingDim_proved : Prop :=
  FiniteWilfCounterexamplesAtFixedEmbeddingDim

/-- Zhai's equality question (Zhai, §5, Question 1). -/
def ZhaiLimitingDensityEqualsInverseEmbeddingDim : Prop :=
  ∀ e : ℕ, 3 ≤ e → ∀ L : ℝ,
    Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) → L = 1 / (e : ℝ)

def Claim.zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted : Prop :=
  ¬ ZhaiLimitingDensityEqualsInverseEmbeddingDim

/-- For every `e ≥ 3`, `lim_{M → ∞} F(M, e)` exists in `ℝ` and is at least `1 / e + b_e`. -/
def Claim.zhai_limit_exists_and_ge : Prop :=
  ∀ {e : ℕ}, 3 ≤ e →
    ∃ L : ℝ,
      Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) ∧
      1 / (e : ℝ) + (wilfGap e : ℝ) ≤ L

/-- For every `e ≥ 3`, the limit `L = lim_{M → ∞} F(M, e)` satisfies `L ≠ 1 / e`. -/
def Claim.zhai_limit_ne_inv : Prop :=
  ∀ {e : ℕ}, 3 ≤ e → ∀ {L : ℝ},
    Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) →
    L ≠ 1 / (e : ℝ)

end TruthMines.Results.WilfKunzCertificates
