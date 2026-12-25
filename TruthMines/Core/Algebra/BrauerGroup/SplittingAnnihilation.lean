/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeCorestriction
public import TruthMines.Core.Algebra.CentralSimple.SeparableSplitting

/-!
# Annihilation by separable splitting-field degrees

An arbitrary finite separable splitting field may be embedded in
the native separable closure, and its actual finite Galois normal
closure used for the relative transfer theorem. The class is
annihilated by the degree of the original, possibly nonnormal,
extension. The absolute Brauer group is consequently torsion.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.CentralSimple IntermediateField

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K E : Type u} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- Every finite separable splitting-field degree annihilates the
actual Brauer class. There is no assumption that the extension
itself is Galois. -/
theorem brauerGroup_pow_of_separable_split (x : _root_.BrauerGroup.{u,u} K)
    (hx : brauerBaseChange (K := K) (L := E) x = 1) :
    x ^ Module.finrank K E = 1 := by
  let Ω := SeparableClosure K
  let j : E →ₐ[K] Ω := IsSepClosed.lift
  let : Algebra E Ω := j.toRingHom.toAlgebra
  let : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let N := normalClosure K E Ω
  let : FiniteDimensional K N := normalClosure.is_finiteDimensional K E Ω
  let : IsGalois K N := inferInstance
  let : FiniteDimensional E N := FiniteDimensional.right K E N
  let : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  have hN : brauerBaseChange (K := K) (L := N) x = 1 := by
    rw [← brauerBaseChange_comp (L := E)]
    change brauerBaseChange (K := E) (L := N) (brauerBaseChange (K := K) (L := E) x) = 1
    rw [hx,map_one]
  let r : relativeBrauerGroup K N := ⟨x,hN⟩
  have hr : relativeBrauerRestriction (E := E) r = 1 := Subtype.ext hx
  exact congrArg Subtype.val (relativeBrauer_pow_of_restriction_eq_one (E := E) r hr)

/-- The period divides the degree of any finite separable splitting field. -/
theorem brauerGroup_order_dvd_of_separable_split (x : _root_.BrauerGroup.{u,u} K)
    (hx : brauerBaseChange (K := K) (L := E) x = 1) :
    orderOf x ∣ Module.finrank K E :=
  orderOf_dvd_of_pow_eq_one (brauerGroup_pow_of_separable_split x hx)

omit [Field E] [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E] in
/-- Gille–Szamuely, Corollary 4.4.8: every element of the actual
Brauer group of an arbitrary field has finite order. -/
theorem brauerGroup_isOfFinOrder (x : _root_.BrauerGroup.{u,u} K) : IsOfFinOrder x := by
  obtain ⟨B,hB⟩ := Quotient.exists_rep x
  obtain ⟨L,hL,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K B
  let : FiniteDimensional K L := hL
  let : IsGalois K L := hG
  have hs : brauerBaseChange (K := K) (L := L) x = 1 := by
    rw [← hB]
    exact (brauerBaseChange_eq_one_iff_split B).2 ⟨n,hn,⟨e⟩⟩
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨Module.finrank K L,Module.finrank_pos,
    brauerGroup_pow_of_separable_split x hs⟩

end TruthMines.Core.Algebra.BrauerGroup
