module

public import TruthMines.Results.SymplecticTorus.Sectors
public import TruthMines.Results.SymplecticTorus.Four
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


lemma FixedVector.nonzero (hv : A.FixedVector g x) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ht : A.hasThird) (p : A.Adjacent g h) : A.move h x ≠ 0 := by
  obtain ⟨k,hk,hn⟩ := hv.some_move
  have q := hv.adjacent ht hk hn
  have he := hv.sign ht q p hn
  intro hz
  rw [hz,map_zero] at he
  have h₁ : A.move g (A.move k x) = 0 := he.elim Eq.symm (fun e => neg_eq_zero.mp e.symm)
  exact hn (by rw [← q.right _ (A.move_mem k x),h₁,map_zero])

lemma lower_fixed (hv : A.FixedVector g x) : 4 ≤ finrank ℝ (A.fixedPart g) := by
  let i := A.I.toLinearEquiv.toLinearMap.restrict (p := A.fixedPart g)
    (show ∀ u ∈ A.fixedPart g, A.I u ∈ A.fixedPart g from fun u hu k he => by
      rw [← A.commI, hu _ he])
  let j := A.J.toLinearEquiv.toLinearMap.restrict (p := A.fixedPart g)
    (show ∀ u ∈ A.fixedPart g, A.J u ∈ A.fixedPart g from fun u hu k he => by
      rw [← A.commJ, hu _ he])
  have e : (⟨x,hv.fixed⟩ : A.fixedPart g) ≠ 0 := fun h => hv.ne (congrArg Subtype.val h)
  refine four_le i j (fun u => Subtype.ext (A.sqI u)) (fun u => Subtype.ext (A.sqJ u)) ?_ e
  intro u
  apply Subtype.ext
  change A.J (A.I u) = -A.I (A.J u)
  rw [A.anti,neg_neg]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma fixed_dim (ht : A.hasThird) (hg : A.Mirror g) : finrank ℝ (A.fixedPart g) = 4 := by
  obtain ⟨v,hv⟩ := fixed_vector ht hg
  obtain ⟨h,hh,hn⟩ := hv.some_move
  have p := hv.adjacent ht hh hn
  let f : A.fixedPart g →ₗ[ℝ] A.normal h :=
    LinearMap.codRestrict _ ((A.move h).comp (A.fixedPart g).subtype) fun _ => A.move_mem _ _
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u e
    by_contra he
    have hu : A.FixedVector g u := ⟨hg,fun hz => he (Subtype.ext hz),u.property⟩
    exact hu.nonzero ht p (congrArg (fun w : A.normal h => (w : V)) e)
  have up := LinearMap.finrank_le_finrank_of_injective hf
  rw [hh.dim] at up
  exact le_antisymm up (lower_fixed hv)

lemma sector_dim (ht : A.hasThird) (hx : A.sector g x) :
    FiniteDimensional ℝ A.sectorForms ∧ finrank ℝ A.sectorForms = 4 := by
  have hg : A.Mirror g := ⟨x,hx⟩
  let e := LinearEquiv.ofBijective _ (sector_bijective ht hx (rigidity ht hg).2.1)
  exact ⟨FiniteDimensional.of_injective _ e.injective,e.finrank_eq.trans (fixed_dim ht hg)⟩

end TruthMines.Results.SymplecticTorus.Action
