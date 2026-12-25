/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeCohomology
public import TruthMines.Core.Algebra.CentralSimple.CrossedTowerMatrices

/-!
# Relative Brauer classes are compatible with actual inflation

The inflated factor set is realized in the matrix stabilization of the
original crossed product, by the actual upper-field embedding and
implementing units constructed from semilinear matrices. The dimension
formula and the complete crossed presentation identify the original
and inflated Brauer class, not just their scalar extensions.
-/

@[expose] public noncomputable section

open CategoryTheory groupCohomology Module
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _
local instance : Fintype Gal(M/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(M/K) := Classical.decEq _
variable (z : FactorSet K L)

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the finite Galois splitting field replaces the old
crossed product by the actual matrix algebra of the relative field
degree. The inflated factor set is the native cohomological inflation. -/
theorem exists_inflatedCrossedMatrixEquiv :
    Nonempty (algebra (inflateFactorSet (M := M) z) ≃ₐ[K]
      Matrix (Fin (Module.finrank L M)) (Fin (Module.finrank L M)) (algebra z)) := by
  let : FiniteDimensional L M := FiniteDimensional.right K L M
  let n := Module.finrank L M
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := L) (M := M))
  let b : Module.Basis (Fin n) L M := Module.finBasis L M
  let : Module.Free K (algebra z) := Module.Free.of_divisionRing K (algebra z)
  have hd : Module.finrank K (Matrix (Fin n) (Fin n) (algebra z)) = Module.finrank K M ^ 2 := by
    rw [Module.finrank_matrix (R := K) (M := algebra z),Fintype.card_fin,finrank_algebra,← Module.finrank_mul_finrank K L M]
    dsimp only [n]
    ring
  let j : M →ₐ[K] Matrix (Fin n) (Fin n) (algebra z) := towerFieldEmbedding z b
  let w : Gal(M/K) → (Matrix (Fin n) (Fin n) (algebra z))ˣ := towerBasisUnit z b
  have ht (g : Gal(M/K)) (a : M) : (w g).val * j a = j (g a) * (w g).val := by
    simpa only [w,j,towerBasisUnit_val] using towerImplementer_twists z b g a
  have hp (g h : Gal(M/K)) : (w g).val * (w h).val =
      j (factor (inflateFactorSet (M := M) z) g h) * (w (g*h)).val := by
    simpa only [w,j,towerBasisUnit_val] using towerImplementer_mul z b g h
  obtain ⟨e,he⟩ := exists_crossedProduct_equiv_of_factorSet (K := K) (L := M)
    (A := Matrix (Fin n) (Fin n) (algebra z)) j w (inflateFactorSet z) ht hp (by exact hd)
  exact ⟨e⟩

/-- The crossed-product Brauer class is unchanged under genuine
inflation to any larger finite Galois extension. -/
theorem crossedRelativeClass_inflation :
    (crossedRelativeClass (inflateFactorSet (M := M) z)).val = (crossedRelativeClass z).val := by
  apply Quotient.sound
  let : FiniteDimensional L M := FiniteDimensional.right K L M
  let n := Module.finrank L M
  have hn : n ≠ 0 := ne_of_gt (Module.finrank_pos (R := L) (M := M))
  let e₀ : Matrix (Fin 1) (Fin 1) (algebra (inflateFactorSet (M := M) z)) ≃ₐ[K]
      algebra (inflateFactorSet (M := M) z) := by
    convert (Matrix.uniqueAlgEquiv (m := Fin 1) (R := K) (A := algebra (inflateFactorSet (M := M) z))) using 1 <;>
      congr <;> apply Subsingleton.elim
  obtain ⟨e⟩ := exists_inflatedCrossedMatrixEquiv (M := M) z
  exact ⟨1,n,one_ne_zero,hn,⟨e₀.trans e⟩⟩

/-- The finite relative Brauer/second-cohomology equivalence commutes
with the actual inflation maps and the inclusion of relative kernels
into the ground-field Brauer group. -/
theorem relativeBrauerMap_inflation (x : H2 (factorRep K L)) :
    (relativeBrauerMap (factorRepH2Inflation (K := K) (L := L) (M := M) x)).val =
      (relativeBrauerMap x).val := by
  obtain ⟨t,rfl⟩ := factorSet_surjective (K := K) (L := L) x
  rw [factorRepH2Inflation_π,relativeBrauerMap_π,relativeBrauerMap_π]
  exact crossedRelativeClass_inflation (M := M) t

end TruthMines.Core.Algebra.BrauerGroup
