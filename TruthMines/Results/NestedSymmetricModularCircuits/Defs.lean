module

public import TruthMines.Results.NestedSymmetricModularCircuits.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Nested Block-Symmetric Modular Circuits and Wreath-Product Tree Automorphisms

Core definitions for symmetric rooted trees `T_n^k`, their leaf automorphism groups
`TreeAut ks` (iterated wreath products `Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}`), target Boolean functions
(`boolAnd`, `boolOr`), weak representation over `ZMod m`, and rooted DAG modular counting circuits
`ModCircuit α m` following Benedikt Pago, *Optimal Lower Bounds for Symmetric Modular Circuits*,
ICALP 2026, LIPIcs Vol. 374, pp. 187:1–187:20 (`arXiv:2604.04760v2`, Sections 2.1–2.2).
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

/-- The number of leaves of `T_n^k` equals `∏_{j=1}^h k_j`. -/
theorem card_treeLeaf : ∀ ks : List ℕ, Fintype.card (TreeLeaf ks) = ks.prod
  | [] => by decide
  | k :: ks => by
    change Fintype.card (TreeLeaf ks × Fin k) = k * ks.prod
    rw [Fintype.card_prod, card_treeLeaf ks, Fintype.card_fin, mul_comm]

@[simp]
theorem wreathPerm_apply {α β : Type*} (ρ : Equiv.Perm α) (τ : α → Equiv.Perm β) (p : α × β) :
    wreathPerm ρ τ p = (ρ p.1, τ p.1 p.2) := rfl

theorem wreathPerm_mem_treeAut {k : ℕ} {ks : List ℕ}
    {ρ : Equiv.Perm (TreeLeaf ks)} (hρ : ρ ∈ TreeAut ks)
    (τ : TreeLeaf ks → Equiv.Perm (Fin k)) :
    wreathPerm ρ τ ∈ TreeAut (k :: ks) :=
  ⟨ρ, hρ, τ, rfl⟩

theorem basePerm_mem_treeAut {k : ℕ} {ks : List ℕ}
    (τ : TreeLeaf ks → Equiv.Perm (Fin k)) :
    wreathPerm (1 : Equiv.Perm (TreeLeaf ks)) τ ∈ TreeAut (k :: ks) :=
  wreathPerm_mem_treeAut (TreeAut ks).one_mem τ

theorem liftPerm_mem_treeAut {k : ℕ} {ks : List ℕ}
    {ρ : Equiv.Perm (TreeLeaf ks)} (hρ : ρ ∈ TreeAut ks) :
    wreathPerm ρ (fun _ => (1 : Equiv.Perm (Fin k))) ∈ TreeAut (k :: ks) :=
  wreathPerm_mem_treeAut hρ _

/-- `TreeAut ks` acts transitively on the leaves `TreeLeaf ks`. -/
theorem treeAut_transitive :
    ∀ (ks : List ℕ) (x y : TreeLeaf ks), ∃ π ∈ TreeAut ks, π x = y
  | [], (), () => ⟨1, trivial, rfl⟩
  | k :: ks, (u₁, v₁), (u₂, v₂) => by
    obtain ⟨ρ, hρ, rfl⟩ := treeAut_transitive ks u₁ u₂
    refine ⟨wreathPerm ρ (fun _ => Equiv.swap v₁ v₂),
      wreathPerm_mem_treeAut hρ _, ?_⟩
    change (ρ u₁, Equiv.swap v₁ v₂ v₁) = (ρ u₁, v₂)
    rw [Equiv.swap_apply_left]

/-- Embedding `{false, true} → ZMod m` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod (m : ℕ) (b : Bool) : ZMod m :=
  if b then 1 else 0

/-- A function `f : (α → Bool) → β` is `Γ`-invariant on Boolean inputs if `f (x ∘ π) = f x`
for every `π ∈ Γ` and `x : α → Bool`. -/
def IsBoolInvariant {α β : Type*} (Γ : Subgroup (Equiv.Perm α))
    (f : (α → Bool) → β) : Prop :=
  ∀ π ∈ Γ, ∀ x : α → Bool, f (fun i => x (π i)) = f x

/-- Weak representation of a Boolean function `target : (α → Bool) → Bool` by a map
`f : (α → Bool) → ZMod m` (Barrington–Beigel–Rudich, Comput. Complexity 4:367–382, 1994):
`f` separates `target⁻¹(true)` from `target⁻¹(false)`. -/
def WeaklyRepresents {α : Type*} (m : ℕ)
    (f : (α → Bool) → ZMod m) (target : (α → Bool) → Bool) : Prop :=
  ∀ x y : α → Bool, target x ≠ target y → f x ≠ f y

namespace ModCircuit

variable {α : Type*} {m : ℕ}

theorem numGates_le_size (C : ModCircuit α m) : C.numGates ≤ C.size :=
  Nat.le_add_right C.numGates C.numWires

theorem gateDepth_add_one_le (C : ModCircuit α m) {h g : C.Gate} (hw : 0 < C.wire h g) :
    C.gateDepth h + 1 ≤ C.gateDepth g := by
  conv_rhs => rw [gateDepth]
  have hmem : h ∈ Finset.univ.filter (fun u => 0 < C.wire u g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ h, hw⟩
  exact Finset.le_sup (f := fun u : { u // u ∈ Finset.univ.filter (fun u => 0 < C.wire u g) } =>
    C.gateDepth u.1 + 1) (Finset.mem_attach _ ⟨h, hmem⟩)

@[simp]
theorem evalGate_inputGate (C : ModCircuit α m) [Fintype α] [DecidableEq α]
    (i : α) (x : α → Bool) : C.evalGate (C.inputGate i) x = x i := by
  rw [evalGate]
  have hex : ∃ j : α, C.inputGate j = C.inputGate i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg x (C.inputGate.injective hex.choose_spec)

theorem evalGate_internal (C : ModCircuit α m) [Fintype α] [DecidableEq α]
    {g : C.Gate} (hg : ∀ i : α, C.inputGate i ≠ g) (x : α → Bool) :
    C.evalGate g x =
      decide ((∑ h : C.Gate, (C.wire h g : ZMod m) *
        (if C.evalGate h x then (1 : ZMod m) else 0)) ∈ C.accept g) := by
  have hnot : ¬ ∃ i : α, C.inputGate i = g := fun ⟨i, hi⟩ => hg i hi
  conv_lhs => rw [evalGate]
  simp only [hnot, ↓reduceDIte]
  congr 1
  congr 1
  rw [Finset.sum_attach (Finset.univ.filter fun u => 0 < C.wire u g)
    (fun h => (C.wire h g : ZMod m) * (if C.evalGate h x then (1 : ZMod m) else 0))]
  refine Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u : C.Gate => 0 < C.wire u g)) ?_
  intro h _ hh
  have hw : C.wire h g = 0 := by
    by_contra hne
    exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, Nat.pos_of_ne_zero hne⟩)
  simp [hw]

theorem IsCircuitAut.not_input_iff {C : ModCircuit α m} {π : Equiv.Perm α}
    {σ : Equiv.Perm C.Gate} (hσ : C.IsCircuitAut π σ) (g : C.Gate) :
    (∀ i : α, C.inputGate i ≠ σ g) ↔ (∀ i : α, C.inputGate i ≠ g) := by
  constructor
  · intro h i hi
    exact h (π i) (by rw [← hσ.map_input i, hi])
  · intro h i hi
    have h1 : σ (C.inputGate (π.symm i)) = σ g := by
      rw [hσ.map_input (π.symm i), Equiv.apply_symm_apply, hi]
    exact h (π.symm i) (σ.injective h1)

theorem IsCircuitAut.gateDepth_eq {C : ModCircuit α m} {π : Equiv.Perm α}
    {σ : Equiv.Perm C.Gate} (hσ : C.IsCircuitAut π σ) :
    ∀ g : C.Gate, C.gateDepth (σ g) = C.gateDepth g := by
  intro g
  induction hn : C.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    apply le_antisymm
    · conv_lhs => rw [gateDepth]
      apply Finset.sup_le
      rintro ⟨h', hh'⟩ _
      have hw' : 0 < C.wire h' (σ g) := (Finset.mem_filter.mp hh').2
      have hw : 0 < C.wire (σ.symm h') g := by
        rw [← hσ.map_wire (σ.symm h') g, Equiv.apply_symm_apply]
        exact hw'
      have hlt : C.level (σ.symm h') < n := by
        rw [← hn]; exact C.wire_lt_level _ g hw
      have heq : C.gateDepth h' = C.gateDepth (σ.symm h') := by
        have := ih (C.level (σ.symm h')) hlt (σ.symm h') rfl
        simpa using this
      rw [heq]
      exact C.gateDepth_add_one_le hw
    · conv_lhs => rw [gateDepth]
      apply Finset.sup_le
      rintro ⟨h, hh⟩ _
      have hw : 0 < C.wire h g := (Finset.mem_filter.mp hh).2
      have hw' : 0 < C.wire (σ h) (σ g) := by
        rw [hσ.map_wire h g]
        exact hw
      have hlt : C.level h < n := by
        rw [← hn]; exact C.wire_lt_level h g hw
      rw [← ih (C.level h) hlt h rfl]
      exact C.gateDepth_add_one_le hw'

end ModCircuit

end TruthMines.Results.NestedSymmetricModularCircuits
