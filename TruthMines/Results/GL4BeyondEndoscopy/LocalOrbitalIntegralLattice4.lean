-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrbitalLatticeRep4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderLatticeClassification4
public import Mathlib.Algebra.Module.Lattice

/-! # Full integral lattices in the genuine completed characteristic algebra -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Module Set Filter
open scoped Classical Matrix Polynomial BigOperators Topology TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Every actual full lattice over the local valuation ring is represented
by an actual invertible matrix. -/
theorem exists_matrixLattice4 {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [ProperSpace F] (L : Submodule (integers F) (Fin 4 → F))
    (hL : Submodule.IsLattice F L) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 4) F, matrixLattice g=L := by
  let : Submodule.IsLattice F L := hL
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := integers F) (M := L)
  let e := b.extendOfIsLattice F
  have hn : n=4 := by simpa using (Module.finrank_eq_card_basis e).symm
  subst n
  let A : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => e j i
  have hA : IsUnit A := Matrix.linearIndependent_col_iff_isUnit.mp (by
    change LinearIndependent F (fun j => e j)
    exact e.linearIndependent)
  obtain ⟨g,hg⟩ := hA
  refine ⟨g,?_⟩
  rw [matrixLattice,hg]
  have hcol : A.col = fun j => (b j : Fin 4 → F) := by
    funext j i
    change e j i = (b j : Fin 4 → F) i
    rw [Module.Basis.extendOfIsLattice_apply]
  rw [hcol]
  rw [show (fun j => (b j : Fin 4 → F))=L.subtype ∘ b from rfl,
    Set.range_comp, ←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "W" => Place.Above (algebraMap ℚ (monogenicRationalAlgebra4 P)) (Place.fin v)

@[reducible] local instance localIntegerLatticeAboveAlgebra4 (w : W) : NormedAlgebra F w.val.Completion := Place.Above.algebra w
attribute [local instance] Place.Above.finite
local instance localAboveUltra4 (w : W) : IsUltrametricDist w.val.Completion := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ (monogenicRationalAlgebra4 P)) v).surjective w
  change IsUltrametricDist (Place.Completion (Place.fin z.val))
  infer_instance

theorem localProduct_mem_integer4 (x : B) :
    x ∈ Z ↔ ∀ w : W, ‖x w‖ ≤ 1 := by
  change (∀ w : W, x w ∈ w.val.subring) ↔ _
  apply forall_congr'
  intro w
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ (monogenicRationalAlgebra4 P)) v).surjective w
  exact Place.mem_subring_fin z.val (x ((FinPlace.aboveEquiv _ v) z))

/-- The product-integer lattice as an integral linear submodule of the
actual étale algebra. -/
def localProductIntegerLattice4 : Submodule O B where
  carrier := Z
  zero_mem' := (monogenicLocalProductIntegers4 P v).zero_mem
  add_mem' := (monogenicLocalProductIntegers4 P v).add_mem
  smul_mem' a x hx := by
    apply (localProduct_mem_integer4 P v _).mpr
    intro w
    change ‖(a:F) • x w‖ ≤ 1
    exact (norm_smul_le _ _).trans
      (by
        have ha := Local.mem_integers.mp a.property
        have hx' := (localProduct_mem_integer4 P v x).mp hx w
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg (x w))])

theorem localProductIntegerLattice4_fg : (localProductIntegerLattice4 P v).FG := by
  let L := localProductIntegerLattice4 P v
  let f : ((w : W) → integers w.val.Completion) →ₗ[O] B :=
    { toFun := fun x w => (x w).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : LinearMap.range f=L := by
    ext x
    change (∃ y, f y=x) ↔ x ∈ Z
    rw [localProduct_mem_integer4]
    constructor
    · rintro ⟨y,rfl⟩ w
      exact Local.mem_integers.mp (y w).property
    · intro hx
      exact ⟨fun w => ⟨x w,Local.mem_integers.mpr (hx w)⟩,rfl⟩
  have hfin (w : W) : Module.Finite O (integers w.val.Completion) := inferInstance
  let : ∀ w : W, Module.Finite O (integers w.val.Completion) := hfin
  change L.FG
  rw [←he]
  exact Submodule.fg_range f

theorem localProductIntegerLattice4_full : Submodule.span F (localProductIntegerLattice4 P v : Set B)=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨u,hu,hun⟩ := NormedField.exists_norm_lt_one F
  let S := Submodule.span F (localProductIntegerLattice4 P v : Set B)
  have ht : Tendsto (fun k : ℕ => u^k • x) atTop (𝓝 (0:B)) := by
    apply tendsto_pi_nhds.mpr
    intro w
    change Tendsto (fun k : ℕ => u^k • x w) atTop (𝓝 (0:w.val.Completion))
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hun).smul_const (x w)
  have hn : (Z : Set B) ∈ 𝓝 (0:B) := (monogenicLocalProductIntegers4_isOpen P v).mem_nhds (monogenicLocalProductIntegers4 P v).zero_mem
  obtain ⟨k,hk⟩ := (ht.eventually_mem hn).exists
  have hy : u^k • x ∈ S := Submodule.subset_span hk
  have hu' : u^k≠0 := pow_ne_zero _ (norm_pos_iff.mp hu)
  have h := S.smul_mem (u^k)⁻¹ hy
  rwa [inv_smul_smul₀ hu'] at h

theorem localProductIntegerLattice4_isLattice : Submodule.IsLattice F (localProductIntegerLattice4 P v) :=
  ⟨localProductIntegerLattice4_fg P v,localProductIntegerLattice4_full P v⟩

end Local
end TruthMines.Results.GL4BeyondEndoscopy
