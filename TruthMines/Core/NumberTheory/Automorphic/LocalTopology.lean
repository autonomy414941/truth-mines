module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TruthMines.Core.NumberTheory.Automorphic.LocalGL

public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The compact open integer subgroup at a finite place -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

variable {F : Type*} [Field F]

/-- The integer subgroup consists exactly of the units with integral matrices and inverses. -/
theorem integralSubgroup_eq_matrix_units (n : ℕ) (R : Subring F) :
    integralSubgroup n R = (R.matrix (n := Fin n)).toSubmonoid.units := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i j => (a i j).property, fun i j => ((a⁻¹) i j).property⟩
  · rintro ⟨hg, hi⟩
    let A : Matrix (Fin n) (Fin n) R := fun i j => ⟨g i j, hg i j⟩
    let B : Matrix (Fin n) (Fin n) R := fun i j => ⟨(g⁻¹) i j, hi i j⟩
    let φ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) F := R.subtype.mapMatrix
    have hinj : Function.Injective φ := Matrix.map_injective Subtype.val_injective
    have hA : φ A = g.val := rfl
    have hB : φ B = (g⁻¹).val := rfl
    have hAB : A * B = 1 := hinj (by rw [map_mul, map_one, hA, hB]; exact g.mul_inv)
    have hBA : B * A = 1 := hinj (by rw [map_mul, map_one, hA, hB]; exact g.inv_mul)
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

variable {K : Type*} [Field K] [NumberField K]

/-- The standard finite-place integer subgroup is open in the local matrix group. -/
theorem finitePlaceIntegralSubgroup_isOpen (n : ℕ) (v : FinPlace K) :
    IsOpen (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)) := by
  rw [finitePlaceIntegralSubgroup, integralSubgroup_eq_matrix_units]
  apply Submonoid.isOpen_units
  change IsOpen {A : Matrix (Fin n) (Fin n) (Place.fin v).Completion |
    ∀ i j, A i j ∈ (Place.fin v).subring}
  have h : {A : Matrix (Fin n) (Fin n) (Place.fin v).Completion |
      ∀ i j, A i j ∈ (Place.fin v).subring} =
      ⋂ i, ⋂ j, (fun A : Matrix (Fin n) (Fin n) (Place.fin v).Completion => A i j) ⁻¹'
        ((Place.fin v).subring : Set (Place.fin v).Completion) := by
    ext A
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (Place.fin v).isOpen_subring.preimage ((continuous_apply j).comp (continuous_apply i))

/-- The same finite-place integer subgroup is compact. -/
theorem finitePlaceIntegralSubgroup_isCompact (n : ℕ) (v : FinPlace K) :
    IsCompact (finitePlaceIntegralSubgroup n v : Set (FinitePlaceGL n v)) := by
  rw [finitePlaceIntegralSubgroup, integralSubgroup_eq_matrix_units]
  apply Submonoid.units_isCompact
  have h : ((Place.fin v).subring.matrix (n := Fin n) : Set
      (Matrix (Fin n) (Fin n) (Place.fin v).Completion)) =
      (Set.univ : Set (Fin n)).pi (fun _ =>
        (Set.univ : Set (Fin n)).pi fun _ => ((Place.fin v).subring : Set (Place.fin v).Completion)) := by
    ext A
    change (∀ i j, A i j ∈ (Place.fin v).subring) ↔ _
    constructor
    · intro hA
      exact fun i _ j _ => hA i j
    · intro hA i j
      exact hA i (Set.mem_univ i) j (Set.mem_univ j)
  change IsCompact ((Place.fin v).subring.matrix (n := Fin n) : Set
    (Matrix (Fin n) (Fin n) (Place.fin v).Completion))
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    (Place.fin v).isCompact_subring (by simp)

section CompactConjugation

open Filter Topology
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact set of conjugating elements contracts a common neighborhood
of the identity into any specified open subgroup. -/
theorem eventually_conjugate_mem_of_isCompact (H : OpenSubgroup G) {C : Set G}
    (hC : IsCompact C) : ∀ᶠ x : G in 𝓝 1, ∀ y ∈ C, y⁻¹*x*y ∈ H := by
  have hOne (y : G) (_ : y ∈ C) :
      ∀ᶠ p : G × G in 𝓝 ((1 : G),y), p.2⁻¹*p.1*p.2 ∈ H := by
    have hcont : Continuous (fun p : G × G => p.2⁻¹*p.1*p.2) :=
      (continuous_snd.inv.mul continuous_fst).mul continuous_snd
    have hy : y⁻¹*1*y ∈ H := by simp
    exact hcont.continuousAt.eventually (H.isOpen.mem_nhds hy)
  exact hC.eventually_forall_of_forall_eventually
    (P := fun x y : G => y⁻¹*x*y ∈ H) hOne

end CompactConjugation

end TruthMines.Core.NumberTheory.Automorphic
