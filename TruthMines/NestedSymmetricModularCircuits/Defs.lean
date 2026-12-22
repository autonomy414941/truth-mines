import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Nested Block-Symmetric Modular Circuits and Wreath-Product Tree Automorphisms

Core definitions for symmetric rooted trees `T_n^k`, their leaf automorphism groups
`TreeAut ks` (iterated wreath products `Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}`), target Boolean functions
(`boolAnd`, `boolOr`), weak representation over `ZMod m`, and rooted DAG modular counting circuits
`ModCircuit α m` following Benedikt Pago, *Optimal Lower Bounds for Symmetric Modular Circuits*,
ICALP 2026, LIPIcs Vol. 374, pp. 187:1–187:20 (`arXiv:2604.04760v2`, Sections 2.1–2.2).
-/

namespace TruthMines.NestedSymmetricModularCircuits

/-- Leaves of the symmetric rooted tree `T_n^k` with branching tuple `ks = [k₁, …, k_h]` listed
from the bottom level (`k₁`, immediately above the leaves) to the root level (`k_h`). -/
@[reducible] def TreeLeaf : List ℕ → Type
  | [] => Unit
  | k :: ks => TreeLeaf ks × Fin k

instance instFintypeTreeLeaf : (ks : List ℕ) → Fintype (TreeLeaf ks)
  | [] => inferInstanceAs (Fintype Unit)
  | k :: ks =>
    letI : Fintype (TreeLeaf ks) := instFintypeTreeLeaf ks
    inferInstanceAs (Fintype (TreeLeaf ks × Fin k))

instance instDecidableEqTreeLeaf : (ks : List ℕ) → DecidableEq (TreeLeaf ks)
  | [] => inferInstanceAs (DecidableEq Unit)
  | k :: ks =>
    letI : DecidableEq (TreeLeaf ks) := instDecidableEqTreeLeaf ks
    inferInstanceAs (DecidableEq (TreeLeaf ks × Fin k))

/-- The number of leaves of `T_n^k` equals `∏_{j=1}^h k_j`. -/
theorem card_treeLeaf : ∀ ks : List ℕ, Fintype.card (TreeLeaf ks) = ks.prod
  | [] => by decide
  | k :: ks => by
    change Fintype.card (TreeLeaf ks × Fin k) = k * ks.prod
    rw [Fintype.card_prod, card_treeLeaf ks, Fintype.card_fin, mul_comm]

/-- Wreath-product permutation `(u, v) ↦ (ρ u, τ u v)` on `α × β`. -/
def wreathPerm {α β : Type*} (ρ : Equiv.Perm α) (τ : α → Equiv.Perm β) :
    Equiv.Perm (α × β) where
  toFun p := (ρ p.1, τ p.1 p.2)
  invFun p := (ρ.symm p.1, (τ (ρ.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem wreathPerm_apply {α β : Type*} (ρ : Equiv.Perm α) (τ : α → Equiv.Perm β) (p : α × β) :
    wreathPerm ρ τ p = (ρ p.1, τ p.1 p.2) := rfl

theorem wreathPerm_one {α β : Type*} :
    wreathPerm (1 : Equiv.Perm α) (fun _ => (1 : Equiv.Perm β)) = 1 := by
  ext ⟨u, v⟩ <;> rfl

theorem wreathPerm_mul {α β : Type*}
    (ρ₁ ρ₂ : Equiv.Perm α) (τ₁ τ₂ : α → Equiv.Perm β) :
    wreathPerm ρ₁ τ₁ * wreathPerm ρ₂ τ₂ =
      wreathPerm (ρ₁ * ρ₂) (fun u => τ₁ (ρ₂ u) * τ₂ u) := by
  ext ⟨u, v⟩ <;> rfl

theorem wreathPerm_inv {α β : Type*} (ρ : Equiv.Perm α) (τ : α → Equiv.Perm β) :
    (wreathPerm ρ τ)⁻¹ = wreathPerm ρ⁻¹ (fun u => (τ (ρ⁻¹ u))⁻¹) := by
  ext ⟨u, v⟩ <;> rfl

/-- Automorphism group `Aut(T_n^k)` of the symmetric rooted tree with branching tuple `ks`,
realized via its faithful action on `TreeLeaf ks` as the iterated wreath product
`Sym_{k₁} ≀ Sym_{k₂} ≀ ⋯ ≀ Sym_{k_h}` (Pago, ICALP 2026, Section 2.1). -/
def TreeAut : (ks : List ℕ) → Subgroup (Equiv.Perm (TreeLeaf ks))
  | [] => ⊤
  | k :: ks =>
    { carrier := { π | ∃ ρ ∈ TreeAut ks, ∃ τ : TreeLeaf ks → Equiv.Perm (Fin k),
        π = wreathPerm ρ τ }
      one_mem' := ⟨1, (TreeAut ks).one_mem, fun _ => 1, wreathPerm_one.symm⟩
      mul_mem' := by
        rintro _ _ ⟨ρ₁, hρ₁, τ₁, rfl⟩ ⟨ρ₂, hρ₂, τ₂, rfl⟩
        exact ⟨ρ₁ * ρ₂, (TreeAut ks).mul_mem hρ₁ hρ₂,
          fun u => τ₁ (ρ₂ u) * τ₂ u, wreathPerm_mul ρ₁ ρ₂ τ₁ τ₂⟩
      inv_mem' := by
        rintro _ ⟨ρ, hρ, τ, rfl⟩
        exact ⟨ρ⁻¹, (TreeAut ks).inv_mem hρ,
          fun u => (τ (ρ⁻¹ u))⁻¹, wreathPerm_inv ρ τ⟩ }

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

/-- `n`-ary Boolean conjunction `AND` on a finite index type `α`. -/
def boolAnd {α : Type*} [Fintype α] (x : α → Bool) : Bool :=
  decide (∀ i : α, x i = true)

/-- `n`-ary Boolean disjunction `OR` on a finite index type `α`. -/
def boolOr {α : Type*} [Fintype α] (x : α → Bool) : Bool :=
  decide (∃ i : α, x i = true)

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

/-- Rooted DAG modular counting circuit (`MOD_m`-circuit) on input variables `α`
(Pago, ICALP 2026, Section 2.2):
a finite directed acyclic multigraph with a single designated root, one input gate per variable
`i : α` (with zero incoming wires), and each internal gate `g` computing `MOD_m^{accept g}`
on the multiplicity-weighted sum of its children. -/
structure ModCircuit (α : Type*) (m : ℕ) where
  Gate : Type
  [instFintypeGate : Fintype Gate]
  [instDecidableEqGate : DecidableEq Gate]
  inputGate : α ↪ Gate
  root : Gate
  accept : Gate → Finset (ZMod m)
  wire : Gate → Gate → ℕ
  input_no_in : ∀ (i : α) (h : Gate), wire h (inputGate i) = 0
  level : Gate → ℕ
  wire_lt_level : ∀ h g : Gate, 0 < wire h g → level h < level g

attribute [instance] ModCircuit.instFintypeGate ModCircuit.instDecidableEqGate

namespace ModCircuit

variable {α : Type*} {m : ℕ}

/-- Number of gates `|V(C)|`. -/
def numGates (C : ModCircuit α m) : ℕ :=
  Fintype.card C.Gate

/-- Total number of wires `|E(C)|`, counted with multiplicities. -/
def numWires (C : ModCircuit α m) : ℕ :=
  ∑ h : C.Gate, ∑ g : C.Gate, C.wire h g

/-- Total circuit size `|C| = |V(C)| + |E(C)|` (Pago, ICALP 2026, Section 2.2). -/
def size (C : ModCircuit α m) : ℕ :=
  C.numGates + C.numWires

theorem numGates_le_size (C : ModCircuit α m) : C.numGates ≤ C.size :=
  Nat.le_add_right C.numGates C.numWires

/-- Intrinsic DAG depth of a gate `g`: the maximum number of directed edges on any path ending
at `g`. -/
def gateDepth (C : ModCircuit α m) (g : C.Gate) : ℕ :=
  ((Finset.univ.filter fun h => 0 < C.wire h g).attach).sup fun h =>
    C.gateDepth h.1 + 1
termination_by C.level g
decreasing_by
  exact C.wire_lt_level h.1 g (Finset.mem_filter.mp h.2).2

/-- Intrinsic DAG depth of the circuit `C`, defined as the maximum path length to `C.root`. -/
def depth (C : ModCircuit α m) : ℕ :=
  C.gateDepth C.root

theorem gateDepth_add_one_le (C : ModCircuit α m) {h g : C.Gate} (hw : 0 < C.wire h g) :
    C.gateDepth h + 1 ≤ C.gateDepth g := by
  conv_rhs => rw [gateDepth]
  have hmem : h ∈ Finset.univ.filter (fun u => 0 < C.wire u g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ h, hw⟩
  exact Finset.le_sup (f := fun u : { u // u ∈ Finset.univ.filter (fun u => 0 < C.wire u g) } =>
    C.gateDepth u.1 + 1) (Finset.mem_attach _ ⟨h, hmem⟩)

/-- Boolean value computed at gate `g` on input assignment `x : α → Bool`. -/
noncomputable def evalGate (C : ModCircuit α m) [Fintype α] [DecidableEq α]
    (g : C.Gate) (x : α → Bool) : Bool :=
  if hg : ∃ i : α, C.inputGate i = g then
    x hg.choose
  else
    let s : ZMod m :=
      ∑ h ∈ (Finset.univ.filter fun u => 0 < C.wire u g).attach,
        (C.wire h.1 g : ZMod m) *
          (if C.evalGate h.1 x then (1 : ZMod m) else 0)
    decide (s ∈ C.accept g)
termination_by C.level g
decreasing_by
  exact C.wire_lt_level h.1 g (Finset.mem_filter.mp h.2).2

/-- Boolean value computed by `C` at its designated root gate. -/
noncomputable def eval (C : ModCircuit α m) [Fintype α] [DecidableEq α] (x : α → Bool) : Bool :=
  C.evalGate C.root x

/-- `C` computes the Boolean function `target : (α → Bool) → Bool`. -/
def Computes (C : ModCircuit α m) [Fintype α] [DecidableEq α]
    (target : (α → Bool) → Bool) : Prop :=
  ∀ x : α → Bool, C.eval x = target x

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

/-- `σ : Perm C.Gate` is a rooted circuit automorphism extending the input permutation `π`
(Pago, ICALP 2026, Section 2.2). -/
structure IsCircuitAut (C : ModCircuit α m) (π : Equiv.Perm α)
    (σ : Equiv.Perm C.Gate) : Prop where
  map_input : ∀ i : α, σ (C.inputGate i) = C.inputGate (π i)
  map_root : σ C.root = C.root
  map_accept : ∀ g : C.Gate, (∀ i : α, C.inputGate i ≠ g) → C.accept (σ g) = C.accept g
  map_wire : ∀ h g : C.Gate, C.wire (σ h) (σ g) = C.wire h g

/-- A `MOD_m`-circuit `C` is `Γ`-symmetric if every `π ∈ Γ` extends to a circuit automorphism
of `C` (without assuming rigidity / uniqueness of `σ`). -/
def IsSymmetric (C : ModCircuit α m) (Γ : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ π ∈ Γ, ∃ σ : Equiv.Perm C.Gate, C.IsCircuitAut π σ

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

/-- Pago's source-fidelity condition (ICALP 2026, Section 2.2): every non-input gate has positive
incoming wire multiplicity (equivalently, every source node of the circuit DAG is a variable input
gate rather than a constant gate). All lower bounds in this development hold even without this
condition, while all constructed upper-bound circuits satisfy it explicitly. -/
def HasNoConstantSources (C : ModCircuit α m) : Prop :=
  ∀ g : C.Gate, (∀ i : α, C.inputGate i ≠ g) → ∃ h : C.Gate, 0 < C.wire h g

end ModCircuit

end TruthMines.NestedSymmetricModularCircuits
