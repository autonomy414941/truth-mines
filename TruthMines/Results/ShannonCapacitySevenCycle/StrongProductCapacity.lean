module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import TruthMines.Results.ShannonCapacitySevenCycle.GrammarEvaluator
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Iterated Strong Products, Supermultiplicativity, and Seven-Cycle Separation

Reuses `strongProd`, `strongPower`, `WordSeparated`, `concatWords`, `shannonCapacity`, and the
rational root certificate `shannonCapacity_gt_of_indepSet` from
`TruthMines.Core.Combinatorics.StrongProductCapacity`. Adds the right-associated iterated binary
strong product isomorphism `strongPowerIsoIter`, supermultiplicativity of `indepNum` under word
concatenation, and the seven-cycle boolean separation bridge.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open SimpleGraph TruthMines.Core.Combinatorics

section IteratedStrongProducts

variable {α : Type*}

/-- Vertex type of the right-associated iterated binary strong product `G ⊠ (G ⊠ …)`. -/
def IterVertex (α : Type*) : ℕ → Type _
  | 0 => PUnit
  | 1 => α
  | d + 2 => α × IterVertex α (d + 1)

/-- Right-associated iterated binary strong product of `G`. -/
def iterStrongProd (G : SimpleGraph α) : (d : ℕ) → SimpleGraph (IterVertex α d)
  | 0 => ⊥
  | 1 => G
  | d + 2 => strongProd G (iterStrongProd G (d + 1))

def strongPowerCongr (G : SimpleGraph α) {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    strongPower G d₁ ≃g strongPower G d₂ :=
  h ▸ SimpleGraph.Iso.refl

/-- Canonical graph isomorphism between `strongPower G d` and the iterated binary strong product
`iterStrongProd G d` for every `d : ℕ`. -/
def strongPowerIsoIter (G : SimpleGraph α) : (d : ℕ) → strongPower G d ≃g iterStrongProd G d
  | 0 =>
      { toEquiv :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ i => i.elim0
            left_inv := fun f => by funext i; exact i.elim0
            right_inv := fun u => by cases u; rfl }
        map_rel_iff' := by
          intro f g
          simp only [iterStrongProd, bot_adj, strongPower, false_iff, not_and]
          intro hne
          exfalso
          apply hne
          funext i
          exact i.elim0 }
  | 1 => strongPowerOneIso G
  | d + 2 =>
      let eSplit : strongPower G (1 + (d + 1)) ≃g
          strongProd (strongPower G 1) (strongPower G (d + 1)) :=
        strongPowerAddIso G 1 (d + 1)
      let eCast : strongPower G (d + 2) ≃g strongPower G (1 + (d + 1)) :=
        strongPowerCongr G (by omega)
      eCast.trans (eSplit.trans (strongProdIso (strongPowerOneIso G) (strongPowerIsoIter G (d + 1))))

/-- Product of independent sets in `G^{\boxtimes d₁}` and `G^{\boxtimes d₂}` yields an independent
set of product cardinality in `G^{\boxtimes (d₁ + d₂)}`. -/
theorem mul_le_indepNum_strongPower_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : ℕ) :
    (strongPower G d₁).indepNum * (strongPower G d₂).indepNum ≤
      (strongPower G (d₁ + d₂)).indepNum := by
  rcases (strongPower G d₁).exists_isNIndepSet_indepNum with ⟨s₁, hs₁, hcard₁⟩
  rcases (strongPower G d₂).exists_isNIndepSet_indepNum with ⟨s₂, hs₂, hcard₂⟩
  let prodSet : Finset (Fin (d₁ + d₂) → V) :=
    (s₁ ×ˢ s₂).map ⟨fun p => concatWords p.1 p.2, concatWords_injective⟩
  have hInd : (strongPower G (d₁ + d₂)).IsIndepSet (prodSet : Set (Fin (d₁ + d₂) → V)) := by
    rw [isIndepSet_iff] at hs₁ hs₂ ⊢
    intro f hf g hg hne hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hf) with ⟨⟨u₁, v₁⟩, hp₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hg) with ⟨⟨u₂, v₂⟩, hp₂, rfl⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
    by_cases hu : u₁ = u₂
    · have hv : v₁ ≠ v₂ := by
        intro hv_eq
        apply hne
        simp [hu, hv_eq]
      apply hs₂ hv₁ hv₂ hv
      exact ⟨hv, fun j => by simpa using hadj.2 (Fin.natAdd d₁ j)⟩
    · apply hs₁ hu₁ hu₂ hu
      exact ⟨hu, fun i => by simpa using hadj.2 (Fin.castAdd d₂ i)⟩
  have hle : prodSet.card ≤ (strongPower G (d₁ + d₂)).indepNum := hInd.card_le_indepNum
  simpa [prodSet, Finset.card_map, Finset.card_product, hcard₁, hcard₂] using hle

/-- Block concatenation lower bound: `M ≤ α(G^{\boxtimes d})` implies `M ^ k ≤ α(G^{\boxtimes (d * k)})`
for all `k : ℕ`. -/
theorem pow_le_indepNum_strongPower_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d M : ℕ} (hM : M ≤ (strongPower G d).indepNum) :
    ∀ k : ℕ, M ^ k ≤ (strongPower G (d * k)).indepNum
  | 0 => by
      simp only [pow_zero, Nat.mul_zero]
      have hne : ({(fun i : Fin 0 => i.elim0)} : Finset (Fin 0 → V)).card = 1 := rfl
      have hInd : (strongPower G 0).IsIndepSet
          (({(fun i : Fin 0 => i.elim0)} : Finset (Fin 0 → V)) : Set (Fin 0 → V)) := by
        rw [isIndepSet_iff]
        intro f hf g hg hne'
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hf hg
        exact False.elim (hne' (hf.trans hg.symm))
      simpa [hne] using hInd.card_le_indepNum
  | k + 1 => by
      rw [pow_succ, Nat.mul_succ]
      calc
        M ^ k * M ≤ (strongPower G (d * k)).indepNum * (strongPower G d).indepNum :=
          Nat.mul_le_mul (pow_le_indepNum_strongPower_mul G hM k) hM
        _ ≤ (strongPower G (d * k + d)).indepNum :=
          mul_le_indepNum_strongPower_add G (d * k) d

end IteratedStrongProducts

section SevenCycle

theorem sevenCycleSepBool_iff {x y : Fin 7} :
    sevenCycleSepBool x.val y.val = true ↔
      x ≠ y ∧ ¬ (SimpleGraph.cycleGraph 7).Adj x y := by
  fin_cases x <;> fin_cases y <;> decide

theorem wordSeparated_sevenCycle_singleton {x y : Fin 7}
    (h : sevenCycleSepBool x.val y.val = true) :
    WordSeparated (SimpleGraph.cycleGraph 7) (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) := by
  rcases sevenCycleSepBool_iff.mp h with ⟨hne, hnadj⟩
  exact ⟨0, hne, hnadj⟩

end SevenCycle

end TruthMines.ShannonCapacitySevenCycle
