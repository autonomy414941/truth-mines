module

public import TruthMines.Results.SymplecticTorus.Pairings
public import TruthMines.Results.SymplecticTorus.Entries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [FiniteDimensional ℝ V] in
lemma lattice_induction {P : V → Prop} (h : ∀ u : Λ, P u) (h₀ : P 0)
    (ha : ∀ u v, P u → P v → P (u+v)) (hs : ∀ (c : ℝ) v, P v → P (c • v)) (x : V) :
    P x := by
  have hx : x ∈ Submodule.span ℝ (Λ : Set V) := by rw [IsZLattice.span_top]; exact Submodule.mem_top
  exact Submodule.span_induction (p := fun y _ => P y) (fun u hu => h ⟨u,hu⟩)
    h₀ (fun v w _ _ => ha v w) (fun c u _ => hs c u) hx

/-- Metric representative of a rational two-form. With the first slot
of the form held fixed this is Riesz representation, followed by
extension from a lattice basis in the other slot. -/
lemma representative (w : A.orbSecond) :
    ∃ f : V →ₗ[ℝ] V, ∀ u v : Λ, ⟪f u, (v : V)⟫ = (entry w v u : ℝ) := by
  classical
  choose p hp using fun u : Λ => extend_lattice (col w u)
  let b := finBasis ℤ Λ
  let e := b.ofZLatticeBasis ℝ Λ
  let y (i) := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap (p (b i)))
  let f := e.constr ℝ y
  refine ⟨f,?_⟩
  intro u v
  let q : V →ₗ[ℝ] ℝ :=
    { toFun := fun z => ⟪f z,(v:V)⟫
      map_add' := fun a b => by rw [map_add,inner_add_left]
      map_smul' := fun c a => by rw [map_smul,real_inner_smul_left]; rfl }
  have he : q = -(p v) := by
    apply e.ext
    intro i
    change ⟪f (e i),(v:V)⟫ = -p v (e i)
    rw [show f (e i) = y i from e.constr_basis ℝ _ i,
        show ⟪y i,(v:V)⟫ = p (b i) v from InnerProductSpace.toDual_symm_apply,
        show e i = (b i : V) from b.ofZLatticeBasis_apply ℝ Λ i,hp,hp]
    change (entry w v (b i) : ℝ) = -(entry w (b i) v : ℝ)
    rw [entry_swap,Rat.cast_neg]
  change q u = _
  rw [he,LinearMap.neg_apply,hp]
  change -(entry w u v : ℝ) = _
  rw [entry_swap, Rat.cast_neg, neg_neg]

omit [FiniteDimensional ℝ V] in
lemma skew_of_entries (w : A.orbSecond) {f : V →ₗ[ℝ] V}
    (he : ∀ u v : Λ, ⟪f u,(v:V)⟫ = (entry w v u : ℝ)) : Skew f := by
  intro u v
  refine lattice_induction (Λ := Λ) (P := fun x => ⟪f x,v⟫ = -⟪x,f v⟫) ?_ (by simp) ?_ ?_ u
  · intro x
    refine lattice_induction (Λ := Λ) (P := fun y => ⟪f x,y⟫ = -⟪(x:V),f y⟫) ?_ (by simp) ?_ ?_ v
    · intro y
      rw [he, real_inner_comm (f y), he, entry_swap,Rat.cast_neg]
    · intro a b ha hb
      rw [map_add,inner_add_right,inner_add_right,ha,hb,neg_add]
    · intro c a ha
      rw [map_smul,real_inner_smul_right,real_inner_smul_right,ha,mul_neg]
  · intro a b ha hb
    rw [map_add,inner_add_left,inner_add_left,ha,hb,neg_add]
  · intro c a ha
    rw [map_smul,real_inner_smul_left,real_inner_smul_left,ha,mul_neg]

omit [FiniteDimensional ℝ V] in
lemma equivariant_of_entries (w : A.orbSecond) {f : V →ₗ[ℝ] V}
    (he : ∀ u v : Λ, ⟪f u,(v:V)⟫ = (entry w v u : ℝ)) : A.Equivariant f := by
  intro k u
  refine lattice_induction (Λ := Λ) (P := fun x => f (A.ρ k x) = A.ρ k (f x))
    ?_ (by simp) ?_ ?_ u
  · intro x
    apply ext_inner_right ℝ
    intro z
    obtain ⟨y,rfl⟩ := (A.ρ k).surjective z
    rw [A.iso]
    refine lattice_induction (Λ := Λ) (P := fun v =>
        ⟪f (A.ρ k x), A.ρ k v⟫ = ⟪f x,v⟫) ?_ (by simp) ?_ ?_ y
    · intro t
      change ⟪f (A.onLattice k x : Λ),(A.onLattice k t : V)⟫ = _
      rw [he,he,entry_inv]
    · intro a b ha hb
      rw [map_add,inner_add_right,inner_add_right,ha,hb]
    · intro c a ha
      rw [map_smul,real_inner_smul_right,real_inner_smul_right,ha]
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,map_smul,ha]

end TruthMines.Results.SymplecticTorus.Action
