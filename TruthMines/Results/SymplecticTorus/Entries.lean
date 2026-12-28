module

public import TruthMines.Results.SymplecticTorus.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

def entry (w : A.orbSecond) (u v : Λ) : ℚ := w.val.1 ![u,v]

def col (w : A.orbSecond) (u : Λ) : Λ →ₗ[ℤ] ℚ where
  toFun v := entry w v u
  map_add' _ _ := w.val.1.map_vecCons_add _ _ _
  map_smul' _ _ := w.val.1.map_vecCons_smul _ _ _

lemma entry_swap (w : A.orbSecond) (u v : Λ) : entry w u v = -entry w v u := by
  have he : ![u,v] = ![v,u] ∘ Equiv.swap (0:Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  unfold entry
  rw [he, AlternatingMap.map_swap _ _ (by decide : (0:Fin 2) ≠ 1)]

lemma entry_same (w : A.orbSecond) (u : Λ) : entry w u u = 0 :=
  w.val.1.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

lemma entry_inv (w : A.orbSecond) (g : G) (u v : Λ) :
    entry w (A.onLattice g u) (A.onLattice g v) = entry w u v := by
  have he : ![A.onLattice g u, A.onLattice g v] = fun i => A.onLattice g (![u,v] i) := by
    funext i; fin_cases i <;> rfl
  unfold entry
  rw [he,w.property.1]

lemma Scale.row (hg : A.Scale g 4) {u : Λ} (hu : (u : V) ∈ A.normal g)
    (w : A.orbSecond) (h : ∀ v : Λ, (v : V) ∈ A.normal g → entry w u v = 0)
    (v : Λ) : entry w u v = 0 := by
  have he : A.onLattice g u = -u := Subtype.ext (hg.minus hu)
  have hi := entry_inv w g u v
  rw [he] at hi
  have h₀ : (col w u) (v - A.onLattice g v) = 0 := by
    change entry w (v - A.onLattice g v) u = 0
    rw [entry_swap,h _ (A.move_mem g v),neg_zero]
  rw [map_sub] at h₀
  change (col w (A.onLattice g v)) (-u) = _ at hi
  rw [map_neg] at hi
  change entry w v u - entry w (A.onLattice g v) u = 0 at h₀
  change -entry w u (A.onLattice g v) = entry w u v at hi
  rw [entry_swap w v,entry_swap w (A.onLattice g v)] at h₀
  linarith

variable [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {b : Fin 4 → Λ}

lemma Frame.entry_row (hb : A.Frame g b) (hg : A.Scale g 4) (w : A.orbSecond)
    {u : Λ} (hu : (u : V) ∈ A.normal g) (he : ∀ i, entry w u (b i) = 0)
    (v : Λ) : entry w u v = 0 := by
  apply hg.row hu w _ v
  intro y hy
  rw [entry_swap]
  have hc : ∀ i, col w u (b i) = 0 := by
    intro i
    change entry w (b i) u = 0
    rw [entry_swap, he, neg_zero]
  exact neg_eq_zero.mpr (hb.detect _ hc hy)

lemma Frame.entry_all (hb : A.Frame g b) (hg : A.Scale g 4) (w : A.orbSecond)
    (he : ∀ i j, entry w (b i) (b j) = 0) (u v : Λ) : entry w u v = 0 := by
  apply hg.mirror.detect (col w v) _ u
  intro k z hz
  have h₁ : (A.onLattice k⁻¹ z : V) ∈ A.normal g := by
    rw [normal_conj] at hz
    obtain ⟨a,ha,ha'⟩ := hz
    change A.ρ k⁻¹ (z : V) ∈ _
    change A.ρ k a = (z : V) at ha'
    rw [← ha', rho_inv_apply]
    exact ha
  change entry w z v = 0
  rw [← entry_inv w k⁻¹]
  apply hb.detect (col w (A.onLattice k⁻¹ v)) _ h₁
  intro i
  exact hb.entry_row hg w (hb.mem i) (he i) _

lemma sector_values (ht : A.hasThird) (hx : A.sector g x) (w : A.orbSecond)
    (e : w.val.2 g x = 0) : ∀ h y, w.val.2 h y = 0 := by
  intro h y
  by_cases hy : A.sector h y
  · obtain ⟨a,ha⟩ := (rigidity ht ⟨x,hx⟩).2.2 h ⟨y,hy⟩
    have hi := w.property.2.2.2 g a x
    have hx' := sector_conj hx a
    rw [ha] at hi hx'
    have hc := (rigidity ht ⟨y,hy⟩).2.1 y _ hy hx'
    rw [w.property.2.2.1 _ _ _ hc, hi,e]
  · exact w.property.2.1 h y hy

omit [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma second_zero {w : A.orbSecond} (he : ∀ u v, entry w u v = 0)
    (ht : ∀ h y, w.val.2 h y = 0) : w = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · ext v
    have h : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    change w.val.1 v = 0
    exact h ▸ (he (v 0) (v 1))
  · exact funext fun h => funext (ht h)

end TruthMines.Results.SymplecticTorus.Action
