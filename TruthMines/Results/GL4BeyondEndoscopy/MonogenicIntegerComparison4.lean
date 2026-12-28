-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicLocalGoodOrder4
public import TruthMines.Results.GL4BeyondEndoscopy.YunConductorFunctional4

/-! # The actual global monogenic order and its local completions

Its integral power-basis coordinates are precisely those rational
coordinates which remain integral at every finite place. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module NumberField
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Global
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]
local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀

/-- The actual monogenic order lands in the integer ring of its
rational characteristic algebra. -/
def monogenicIntoRingOfIntegers4 (hP : P.Monic) : AdjoinRoot P →+* A := by
  letI : Algebra.IsIntegral ℤ (AdjoinRoot P) := AdjoinRoot.isIntegral_of_monic hP
  let f : AdjoinRoot P →ₐ[ℤ] E₀ :=
    { toRingHom := monogenicRatEmbed4 P
      commutes' := fun z => by simp [map_intCast] }
  exact
    { toFun := fun x => ⟨f x,(Algebra.IsIntegral.isIntegral x).map f⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x y) }

omit [NumberField E₀] in
theorem monogenicIntoRingOfIntegers4_injective (hP : P.Monic) :
    Function.Injective (monogenicIntoRingOfIntegers4 P hP) := by
  intro x y h
  exact monogenicRatEmbed4_injective P hP (congrArg Subtype.val h)

end Global

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v

@[reducible] local instance localAboveNormedAlgebraIntegerComparison4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w
@[reducible] local instance localProductAlgebraIntegerComparison4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))
attribute [local instance] Place.Above.finite

/-- Actual global integers map simultaneously into all completions
above a rational place, with no normalization choice. -/
def monogenicGlobalToLocalIntegers4 : A →+* Z := by
  let f := (monogenicGlobalToLocalProduct4 P v).comp (algebraMap A E₀)
  have hf (x : A) : f x ∈ Z := by
    intro w
    obtain ⟨u,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
    change algebraMap E₀ u.val.place.Completion (algebraMap A E₀ x) ∈ u.val.place.subring
    rw [Place.mem_subring_fin,Place.norm_algebraMap]
    exact u.val.abv_le_one x
  exact
    { toFun := fun x => ⟨f x,hf x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x y) }

variable (hP : P.Monic)

def localPowerIndex4 : Fin P.natDegree ≃ Fin (monogenicLocalIntegralPoly4 P v).natDegree :=
    finCongr (by unfold monogenicLocalIntegralPoly4; exact (hP.natDegree_map (algebraMap ℤ O)).symm)

/-- The rational global power-basis coordinates extend literally to
the actual local characteristic algebra. -/
theorem monogenicGlobalToLocalProduct4_repr (x : E₀) (i : Fin P.natDegree) :
    (monogenicLocalPowerBasis4 P v hP).repr (monogenicGlobalToLocalProduct4 P v x)
        (localPowerIndex4 P v hP i) =
      algebraMap ℚ F ((monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP).repr x i) := by
  let b := monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP
  let c := monogenicLocalPowerBasis4 P v hP
  let e := localPowerIndex4 P v hP
  let c' := c.reindex e.symm
  let diag := monogenicGlobalToLocalProduct4 P v
  have hb (j : Fin P.natDegree) : diag (b j)=c' j := by
    rw [monogenicMappedBasis4_apply,Basis.reindex_apply,Equiv.symm_symm,localGorensteinBasis4_pow,map_pow]
    congr 1
    funext w
    exact (monogenicLocalOrderEmbed4_root P v w).symm
  have hscalar (r : ℚ) : diag (algebraMap ℚ E₀ r) =
      algebraMap F B (algebraMap ℚ F r) := by
    funext w
    change algebraMap E₀ w.val.Completion (algebraMap ℚ E₀ r) =
      algebraMap F w.val.Completion (algebraMap ℚ F r)
    exact RingHom.congr_fun (Subsingleton.elim
      ((algebraMap E₀ w.val.Completion).comp (algebraMap ℚ E₀))
      ((algebraMap F w.val.Completion).comp (algebraMap ℚ F))) r
  have he : diag x = ∑ j : Fin P.natDegree, (algebraMap ℚ F (b.repr x j)) • c' j := by
    calc
      _ = diag (∑ j, (b.repr x j) • b j) := congrArg diag (b.sum_repr x).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Algebra.smul_def,map_mul,Algebra.smul_def]
        exact congrArg₂ (fun a b : B => a*b) (hscalar (b.repr x j)) (hb j)
  have hc : c'.repr (diag x) i = algebraMap ℚ F (b.repr x i) := by
    rw [he,c'.repr_sum_self]
  simpa only [c',Basis.repr_reindex_apply,Equiv.symm_symm] using hc

theorem monogenicGlobalToLocalProduct4_mem_local_iff (x : E₀) :
    monogenicGlobalToLocalProduct4 P v x ∈ Set.range (monogenicLocalOrderEmbed4 P v) ↔
      ∀ i : Fin P.natDegree, v.abv ((monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP).repr x i)≤1 := by
  rw [monogenicLocalOrderRange4_iff P v hP]
  constructor
  · intro h i
    have he := h (localPowerIndex4 P v hP i)
    rw [monogenicGlobalToLocalProduct4_repr P v hP] at he
    exact (Place.norm_algebraMap (Place.fin v) _).symm.trans_le he
  · intro h j
    obtain ⟨i,rfl⟩ := (localPowerIndex4 P v hP).surjective j
    rw [monogenicGlobalToLocalProduct4_repr P v hP]
    exact (Place.norm_algebraMap (Place.fin v) _).trans_le (h i)

end Local

section GlobalMembership
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]
local notation "E₀" => monogenicRationalAlgebra4 P

/-- Membership in the actual global order is equivalent to membership
in every actual finite completion, by rational integral coordinates. -/
theorem monogenicGlobalOrder4_mem_iff (hP : P.Monic) (x : E₀) :
    x ∈ Set.range (monogenicRatEmbed4 P) ↔
      ∀ v : FinPlace ℚ, monogenicGlobalToLocalProduct4 P v x ∈ Set.range (monogenicLocalOrderEmbed4 P v) := by
  rw [monogenicBaseMap4_mem_range_iff (algebraMap ℤ ℚ) P hP]
  simp_rw [monogenicGlobalToLocalProduct4_mem_local_iff P _ hP]
  rw [forall_comm]
  apply forall_congr'
  intro i
  let r := (monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP).repr x i
  rw [← FinPlace.isIntegral_iff r]
  constructor
  · rintro ⟨z,hz⟩
    change (algebraMap ℤ ℚ) z = r at hz
    rw [←hz]
    exact isIntegral_algebraMap
  · intro h
    exact ⟨Rat.ringOfIntegersEquiv ⟨r,h⟩,Rat.ringOfIntegersEquiv_apply_coe _⟩

end GlobalMembership
end TruthMines.Results.GL4BeyondEndoscopy
