-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderConductorValuations4
public import TruthMines.Results.GL4BeyondEndoscopy.FiniteConductorAnnihilator4

/-! # Exact dual-lattice indices in the actual conductor quotient -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => (monogenicLocalProductIntegers4 P v)

@[reducible] local instance localAboveNormedAlgebraLatDual4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraLatDual4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "G" => (Z ⧸ C₀)
local notation "L" => localGorensteinPair4 P v hP
local notation "R₀" => (RingHom.range (monogenicLocalOrderIntoIntegers4 P v hP))

/-- The dual in the actual integer product. For a subgroup between the
conductor and the maximal order this is the full dual in the ambient
characteristic algebra (the two boundary lattices are dual). -/
def localConductorLatticeDual4 (M : AddSubgroup Z) : AddSubgroup Z where
  carrier := {x | ∀ y ∈ M, L x.val y.val ∈ O}
  zero_mem' y _ := by
    change L 0 y.val ∈ O
    rw [LinearMap.BilinForm.zero_left]
    exact zero_mem O
  add_mem' {x z} hx hz y hy := by
    change L (x.val+z.val) y.val ∈ O
    rw [LinearMap.BilinForm.add_left]
    exact add_mem (hx y hy) (hz y hy)
  neg_mem' {x} hx y hy := by
    change L (-x.val) y.val ∈ O
    rw [LinearMap.BilinForm.neg_left]
    exact neg_mem (hx y hy)

theorem localConductorLatticeDual4_containsConductor (M : AddSubgroup Z) :
    (C₀).toAddSubgroup ≤ localConductorLatticeDual4 P v hP M :=
  fun _ hx y _ => hx y

def localConductorQuotientMap4 : Z →+ G :=
  (Ideal.Quotient.mk C₀).toAddMonoidHom

private theorem localConductorQuotientMap4_surjective :
    Function.Surjective (localConductorQuotientMap4 P v hP) :=
  Ideal.Quotient.mk_surjective

theorem localConductorQuotientMap4_ker :
    (localConductorQuotientMap4 P v hP).ker = (C₀).toAddSubgroup := by
  ext x
  change Ideal.Quotient.mk C₀ x = 0 ↔ x ∈ C₀
  exact Ideal.Quotient.eq_zero_iff_mem

theorem localConductorCharacter4_comm (x y : G) :
    localConductorCharacter4 P v hP x y = localConductorCharacter4 P v hP y x :=
  localConductorPair4_comm P v hP x y

theorem localConductorLatticeDual4_map (M : AddSubgroup Z) :
    (localConductorLatticeDual4 P v hP M).map (localConductorQuotientMap4 P v hP) =
      conductorAnnihilator4 (localConductorCharacter4 P v hP)
        (localConductorCharacter4_comm P v hP) (M.map (localConductorQuotientMap4 P v hP)) := by
  let f := localConductorQuotientMap4 P v hP
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a) (Ideal.Quotient.mk C₀ b) = 1
    rw [localConductorPair4_mk]
    exact (rationalPlacePsi4_eq_one v _).mpr (ha b hb)
  · intro hx
    obtain ⟨a,rfl⟩ := localConductorQuotientMap4_surjective P v hP x
    refine ⟨a,?_,rfl⟩
    intro b hb
    have he := hx (f b) ⟨b,hb,rfl⟩
    change localConductorPair4 P v hP (Ideal.Quotient.mk C₀ a) (Ideal.Quotient.mk C₀ b) = 1 at he
    rw [localConductorPair4_mk] at he
    exact (rationalPlacePsi4_eq_one v _).mp he

theorem localConductorLatticeDual4_involutive (M : AddSubgroup Z)
    (hM : (C₀).toAddSubgroup ≤ M) :
    localConductorLatticeDual4 P v hP (localConductorLatticeDual4 P v hP M) = M := by
  let f := localConductorQuotientMap4 P v hP
  let N := localConductorLatticeDual4 P v hP (localConductorLatticeDual4 P v hP M)
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Fintype G := Fintype.ofFinite G
  have hmap : N.map f = M.map f := by
    dsimp only [N,f]
    rw [localConductorLatticeDual4_map,localConductorLatticeDual4_map]
    exact conductorAnnihilator4_involution (localConductorCharacter4 P v hP)
      (localConductorCharacter4_comm P v hP)
      (localConductorCharacter4_eq_one_iff P v hP) _
  have h := congrArg (fun S : AddSubgroup G => S.comap f) hmap
  rw [AddSubgroup.comap_map_eq,AddSubgroup.comap_map_eq,localConductorQuotientMap4_ker,
    sup_of_le_left (localConductorLatticeDual4_containsConductor P v hP _),
    sup_of_le_left hM] at h
  exact h

theorem localConductorLatticeDual4_index (M : AddSubgroup Z)
    (hM : (C₀).toAddSubgroup ≤ M) :
    M.index * (localConductorLatticeDual4 P v hP M).index = (C₀).toAddSubgroup.index := by
  let f := localConductorQuotientMap4 P v hP
  let N := localConductorLatticeDual4 P v hP M
  let K := M.map f
  let J := N.map f
  let : Finite G := localGorensteinFiniteQuotient4 P v hP
  let : Fintype G := Fintype.ofFinite G
  have hk : K.index = M.index :=
    AddSubgroup.index_map_eq M (localConductorQuotientMap4_surjective P v hP)
      (by rw [localConductorQuotientMap4_ker]; exact hM)
  have hj : J.index = N.index :=
    AddSubgroup.index_map_eq N (localConductorQuotientMap4_surjective P v hP)
      (by rw [localConductorQuotientMap4_ker]; exact localConductorLatticeDual4_containsConductor P v hP M)
  have he : J = conductorAnnihilator4 (localConductorCharacter4 P v hP)
      (localConductorCharacter4_comm P v hP) K :=
    localConductorLatticeDual4_map P v hP M
  have hc : Nat.card J * Nat.card K = Nat.card G := by
    rw [he]
    have h := conductorAnnihilator4_card (localConductorCharacter4 P v hP)
      (localConductorCharacter4_comm P v hP)
      (localConductorCharacter4_eq_one_iff P v hP) K
    simpa only [← Nat.card_eq_fintype_card] using h
  have hK := K.index_mul_card
  have hJ := J.index_mul_card
  have hKpos : 0 < Nat.card K := by
    let : Nonempty K := ⟨⟨0,K.zero_mem⟩⟩
    let : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
    exact Nat.card_pos
  have hcard : Nat.card J = K.index := Nat.eq_of_mul_eq_mul_right
    hKpos (hc.trans hK.symm)
  rw [hcard] at hJ
  change M.index * N.index = Nat.card G
  rw [←hk,←hj,mul_comm]
  exact hJ

theorem localConductorLatticeDual4_order :
    localConductorLatticeDual4 P v hP (R₀).toAddSubgroup = (R₀).toAddSubgroup := by
  ext x
  constructor
  · intro h
    have hx := (localGorensteinPair4_selfDual P v hP x.val).mp (by
      intro y hy
      obtain ⟨z,rfl⟩ := hy
      let y' := monogenicLocalOrderIntoIntegers4 P v hP z
      exact h y' ⟨z,rfl⟩)
    obtain ⟨u,hu⟩ := hx
    exact ⟨u,Subtype.ext hu⟩
  · intro h y hy
    obtain ⟨u,rfl⟩ := h
    obtain ⟨z,rfl⟩ := hy
    exact localGorensteinPair4_integral P v hP ⟨u,rfl⟩ ⟨z,rfl⟩

/-- The conductor length is twice the colength of the monogenic order,
using actual finite quotient duality, not a presumed discriminant
identity. -/
theorem localConductorValuations4_sum :
    (∑ w : W, localProductInertiaDegree4 P v w * localConductorValuations4 P v hP w) =
      2*monogenicLocalOrderColength4 P v hP := by
  have hi := localConductorLatticeDual4_index P v hP (R₀).toAddSubgroup
    (localConductor4_le_embeddedOrder P v hP)
  rw [localConductorLatticeDual4_order,monogenicLocalOrderColength4_spec,
    ←pow_add, localConductor4_index] at hi
  have hq := rationalLocalAbsNorm_prime4 v
  have he := (Nat.pow_right_injective hq.one_lt) hi.symm
  omega

end Local

end TruthMines.Results.GL4BeyondEndoscopy
