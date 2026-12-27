module

public import TruthMines.Results.SymplecticTorus.Transport
public import TruthMines.Results.SymplecticTorus.Coordinates
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


/-- The full lattice on a normal space. -/
def slice (A : Action G V Λ) (g : G) : Submodule ℤ (A.normal g) :=
  Λ.comap ((A.normal g).subtype.restrictScalars ℤ)

def includeSlice (A : Action G V Λ) (g : G) : A.slice g →ₗ[ℤ] Λ where
  toFun u := ⟨u.val.val,u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference (A : Action G V Λ) (g : G) : Λ →ₗ[ℤ] A.slice g where
  toFun u := ⟨⟨A.move g u,A.move_mem _ _⟩,A.move_integral g u.property⟩
  map_add' u v := Subtype.ext (Subtype.ext (map_add (A.move g) (u:V) v))
  map_smul' c u := Subtype.ext (Subtype.ext (map_zsmul (A.move g) c (u:V)))

def linearPart (A : Action G V Λ) (k : G) : Λ →ₗ[ℤ] Λ where
  toFun := A.onLattice k
  map_add' u v := Subtype.ext (map_add (A.ρ k) (u:V) v)
  map_smul' c u := Subtype.ext (map_zsmul (A.ρ k) c (u:V))

omit [FiniteDimensional ℝ V] in
lemma linearPart_mul (A : Action G V Λ) (k h : G) (u : Λ) :
    A.linearPart k (A.onLattice h u) = A.linearPart (k*h) u :=
  Subtype.ext (A.rho_mul k h u).symm

variable [DiscreteTopology Λ]

instance slice_discrete (A : Action G V Λ) (g : G) : DiscreteTopology (A.slice g) := by
  exact DiscreteTopology.preimage_of_continuous_injective (Λ : Set V)
    (continuous_subtype_val (p := fun v => v ∈ A.normal g)) Subtype.val_injective

variable [IsZLattice ℝ Λ]

instance slice_lattice (A : Action G V Λ) (g : G) : IsZLattice ℝ (A.slice g) := by
  constructor
  apply Submodule.map_injective_of_injective (A.normal g).injective_subtype
  rw [Submodule.map_span,Submodule.map_subtype_top]
  have e : (A.normal g).subtype '' (A.slice g : Set (A.normal g)) =
      {v | v ∈ Λ ∧ v ∈ A.normal g} := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.property⟩
    · rintro ⟨hl,hv⟩
      exact ⟨⟨v,hv⟩,hl,rfl⟩
  rw [e,lattice_span]

lemma Mirror.basis (hg : A.Mirror g) : Nonempty (Basis (Fin 4) ℤ (A.slice g)) := by
  have h : finrank ℤ (A.slice g) = 4 := (ZLattice.rank ℝ _).trans hg.dim
  exact ⟨(finBasis ℤ (A.slice g)).reindex (finCongr h)⟩

def framePoints (A : Action G V Λ) (g : G) (b : Basis (Fin 4) ℤ (A.slice g)) : Fin 4 → Λ :=
  fun i => A.includeSlice g (b i)

lemma basis_frame (b : Basis (Fin 4) ℤ (A.slice g)) :
    A.Frame g (A.framePoints g b) := by
  refine ⟨fun i => (b i).val.property, ?_, ?_⟩
  · intro e
    exact b.ne_zero 0 (Subtype.ext (Subtype.ext (congrArg (fun u : Λ => (u : V)) e)))
  · have ev := congrArg (Submodule.map (A.normal g).subtype) (b.ofZLatticeBasis ℝ (A.slice g)).span_eq
    rw [Submodule.map_span,Submodule.map_subtype_top, ← Set.range_comp] at ev
    simp only [Function.comp_def, Basis.ofZLatticeBasis_apply] at ev
    exact ev

end TruthMines.Results.SymplecticTorus.Action
