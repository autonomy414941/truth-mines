module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Statement: Depth-2 vs. Depth-`2h` Separations for Nested Block-Symmetric Modular Circuits
-/

@[expose] public section

namespace TruthMines.Results.NestedSymmetricModularCircuits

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

/-- Wreath-product permutation `(u, v) ↦ (ρ u, τ u v)` on `α × β`. -/
def wreathPerm {α β : Type*} (ρ : Equiv.Perm α) (τ : α → Equiv.Perm β) :
    Equiv.Perm (α × β) where
  toFun p := (ρ p.1, τ p.1 p.2)
  invFun p := (ρ.symm p.1, (τ (ρ.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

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

/-- `n`-ary Boolean conjunction `AND` on a finite index type `α`. -/
def boolAnd {α : Type*} [Fintype α] (x : α → Bool) : Bool :=
  decide (∀ i : α, x i = true)

/-- `n`-ary Boolean disjunction `OR` on a finite index type `α`. -/
def boolOr {α : Type*} [Fintype α] (x : α → Bool) : Bool :=
  decide (∃ i : α, x i = true)

/-- Rooted DAG modular counting circuit (`MOD_m`-circuit) on input variables `α`
(Pago, ICALP 2026, Section 2.2). -/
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

/-- Every non-input gate has positive incoming wire multiplicity. -/
def HasNoConstantSources (C : ModCircuit α m) : Prop :=
  ∀ g : C.Gate, (∀ i : α, C.inputGate i ≠ g) → ∃ h : C.Gate, 0 < C.wire h g

end ModCircuit

/-- Quantitative same-function size-depth tradeoff on balanced height-`h` trees
`T_{k^h}^{(k, …, k)}`. -/
def Claim.nested_symmetric_mod_size_depth_tradeoff : Prop :=
  ∀ {m : ℕ}, 2 ≤ m.primeFactors.card →
    ∀ {h : ℕ}, 2 ≤ h →
      ∀ {k : ℕ}, m * 2 ^ m.primeFactors.card ≤ k →
        ∃ s : ℕ,
          2 ≤ s ∧
          m * s ^ m.primeFactors.card ≤ k ∧
          k < m * (s + 1) ^ m.primeFactors.card ∧
          ∀ f : (TreeLeaf (List.replicate h k) → Bool) → Bool,
            (f = boolAnd ∨ f = boolOr) →
            (∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
              C_deep.depth ≤ 2 * h ∧
              C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
              C_deep.HasNoConstantSources ∧
              C_deep.Computes f ∧
              C_deep.size ≤ h * k ^ h * (2 * m * k + 2) ^ ((m + 2) * m * (s + 1) + 5)) ∧
            (∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
              C_shallow.depth ≤ 2 →
              C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
              C_shallow.Computes f →
              (k.choose (s + 1)) ^ ((s + 1) ^ (h - 1)) ≤ C_shallow.numGates)

/-- Super-polynomial depth-2 vs. depth-`2h` separation for nested block-symmetric `MOD_m`-circuits. -/
def Claim.nested_symmetric_mod_superpolynomial_depth_separation : Prop :=
  ∀ {m : ℕ}, 2 ≤ m.primeFactors.card →
    ∀ {h : ℕ}, 2 ≤ h →
      ∀ (E : ℕ),
        ∃ K₀ : ℕ, ∀ k ≥ K₀,
          ∀ f : (TreeLeaf (List.replicate h k) → Bool) → Bool,
            (f = boolAnd ∨ f = boolOr) →
            ∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
              C_deep.depth ≤ 2 * h ∧
              C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
              C_deep.HasNoConstantSources ∧
              C_deep.Computes f ∧
              ∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
                C_shallow.depth ≤ 2 →
                C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
                C_shallow.Computes f →
                C_deep.size ^ E < C_shallow.numGates ∧ C_deep.size ^ E < C_shallow.size

end TruthMines.Results.NestedSymmetricModularCircuits
