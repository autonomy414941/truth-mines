import CasselsCyclicCarryNormKernelScratch
import Mathlib.RingTheory.Norm.Transitivity

set_option autoImplicit false
noncomputable section

namespace CasselsCyclicFieldBrauerNormScratch

open CategoryTheory Rep groupCohomology
open CasselsCyclicCarryScratch CasselsRationalCircleTorsionScratch CasselsBrauerBocksteinScratch
open CasselsCyclicCarryNormKernelScratch
open scoped BigOperators

variable (B T : Type) [Field B] [Field T] [Algebra B T]
    [FiniteDimensional B T] [IsGalois B T]

private abbrev includeUnits : Bˣ →* Tˣ := Units.map (algebraMap B T).toMonoidHom
private abbrev normUnits : Tˣ →* Bˣ := Units.map (Algebra.norm B (S := T))

variable {n : ℕ} [NeZero n] (g : Gal(T/B))
variable (q : Gal(T/B) →* Multiplicative (ZMod n)) (hq : q g = Multiplicative.ofAdd 1)

include hq in
private theorem exp_num (j : ℕ) : (q (g^j)).toAdd = (j : ZMod n) := by
  rw [map_pow,hq]
  change j • (1 : ZMod n) = _
  simp

include hq in
private def powerEquiv (qInj : Function.Injective q) : Fin n ≃ Gal(T/B) :=
  let a (j : Fin n) := g ^ j.val
  Equiv.ofBijective a ⟨fun u v h => by
    have he := congrArg (fun s : Gal(T/B) => (q s).toAdd.val) h
    change (q (g^u.val)).toAdd.val = (q (g^v.val)).toAdd.val at he
    rw [exp_num B T g q hq,exp_num B T g q hq,
      ZMod.val_natCast_of_lt u.prop,ZMod.val_natCast_of_lt v.prop] at he
    exact Fin.ext he, fun s => by
    refine ⟨⟨(q s).toAdd.val,ZMod.val_lt _⟩,?_⟩
    apply qInj
    apply Multiplicative.toAdd.injective
    rw [show a ⟨(q s).toAdd.val,ZMod.val_lt _⟩ = g^(q s).toAdd.val from rfl,
      exp_num B T g q hq,ZMod.natCast_zmod_val]⟩

include hq in
private theorem actual_field_norm_as_bar_sum (qInj : Function.Injective q) (y : Tˣ) :
    (∑ j ∈ Finset.range n, (Rep.ofAlgebraAutOnUnits B T).ρ (g^j) (Additive.ofMul y)) =
      Additive.ofMul (includeUnits B T (normUnits B T y)) := by
  letI : Fintype Gal(T/B) := AlgEquiv.fintype B T
  let A := Rep.ofAlgebraAutOnUnits B T
  let e := powerEquiv B T g q hq qInj
  have he : (∑ j : Fin n, A.ρ (g^j.val) (Additive.ofMul y)) =
      ∑ s : Gal(T/B), A.ρ s (Additive.ofMul y) :=
    Fintype.sum_equiv e _ _ (fun j => rfl)
  change (∑ j ∈ Finset.range n, (Additive.ofMul ((g^j) • y) : Additive Tˣ)) = _
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin n, A.ρ (g^j.val) (Additive.ofMul y)) = _
  rw [he]
  change (∑ s : Gal(T/B), (Additive.ofMul (s • y) : Additive Tˣ)) = _
  rw [← ofMul_prod]
  apply congrArg Additive.ofMul
  apply Units.ext
  change Units.coeHom T (∏ s : Gal(T/B), s • y) = _
  rw [map_prod]
  change (∏ s : Gal(T/B), s (y : T)) = algebraMap B T (Algebra.norm B (y : T))
  exact (Algebra.norm_eq_prod_automorphisms B (y : T)).symm

private theorem scalar_fixed (a : Bˣ) (g : Gal(T/B)) :
    (Rep.ofAlgebraAutOnUnits B T).ρ g (Additive.ofMul (includeUnits B T a)) =
      Additive.ofMul (includeUnits B T a) :=
  congrArg Additive.ofMul (Units.ext (g.commutes a.val))

include hq in
/-- The actual field-unit cyclic algebra has zero cohomology class
exactly on the arithmetic norm subgroup. The character is in the
normalized finite exponent coordinate of the given generator. -/
theorem characterBrauer_zero_iff_field_norm (hg : g^n = 1) (qInj : Function.Injective q)
    (a : Bˣ) :
    (characterBrauer Gal(T/B) (Rep.ofAlgebraAutOnUnits B T)
      (Additive.ofMul (includeUnits B T a)) (scalar_fixed B T a)
      ((finiteInvariantIntoRationalModIntegers n).toMultiplicative.comp q)).toAdd = 0 ↔
        a ∈ (normUnits B T).range := by
  let A := Rep.ofAlgebraAutOnUnits B T
  let z : A := Additive.ofMul (includeUnits B T a)
  let hz (s : Gal(T/B)) : A.ρ s z = z := scalar_fixed B T a s
  have he := characterBrauer_eq_carry A q z hz
  have hK := carry_class_zero_iff_norm A q g hq z hz hg qInj
  change (characterBrauer Gal(T/B) A z hz
    ((finiteInvariantIntoRationalModIntegers n).toMultiplicative.comp q)).toAdd = 0 ↔
      a ∈ (normUnits B T).range
  constructor
  · intro hZero
    obtain ⟨y,hy⟩ := hK.1 (he.symm.trans hZero)
    let y₀ : Additive Tˣ := y
    have h := actual_field_norm_as_bar_sum B T g q hq qInj y₀.toMul
    change (∑ j ∈ Finset.range n, A.ρ (g^j) y) = _ at h
    refine ⟨y₀.toMul,?_⟩
    have h' := congrArg (fun t : Additive Tˣ => t.toMul.val) (h.symm.trans hy)
    apply Units.ext
    exact (algebraMap B T).injective h'
  · rintro ⟨y,hy⟩
    refine he.trans (hK.2 ⟨Additive.ofMul y,?_⟩)
    exact (actual_field_norm_as_bar_sum B T g q hq qInj y).trans
      (congrArg (fun t => Additive.ofMul (includeUnits B T t)) hy)

#print axioms characterBrauer_zero_iff_field_norm

end CasselsCyclicFieldBrauerNormScratch
