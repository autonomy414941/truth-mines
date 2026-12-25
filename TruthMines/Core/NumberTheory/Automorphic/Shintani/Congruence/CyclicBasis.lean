module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.FinitePlaces
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cyclic normal bases at genuine unramified finite places

The arithmetic Frobenius enumerates the decomposition group. Reading
the normal basis gives both trace one and fixed-scalar descent, including
when the group order is zero in the residue field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IsLocalRing Module MulAction NumberField
open scoped BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

section NormalBasis

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G] [Fintype G]
variable (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S)
variable (hb : ∀ g h : G, act g (b h) = b (g * h))

include hb

omit [Fintype G] in
/-- Coordinate action in an equivariant normal basis. -/
theorem normalBasis_repr_act (g h : G) (x : S) :
    b.repr (act g x) (g * h) = b.repr x h := by
  let e := (act g).toLinearEquiv
  let p := Equiv.mulLeft g
  have hp : b.map e = b.reindex p.symm := by
    ext j
    rw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_symm]
    exact hb g j
  calc
    b.repr (act g x) (g * h) = (b.reindex p.symm).repr (act g x) h := by
      rw [Basis.repr_reindex_apply, Equiv.symm_symm]
      rfl
    _ = (b.map e).repr (act g x) h := by rw [hp]
    _ = b.repr x h := by
      change b.repr (e.symm (e x)) h = _
      rw [LinearEquiv.symm_apply_apply]

private theorem fixed_multiple_of_normalBasis_sum (x : S) (hx : ∀ g : G, act g x = x) :
    ∃ c : R, x = algebraMap R S c * ∑ g, b g := by
  let c := b.repr x (1 : G)
  have hc (g : G) : b.repr x g = c := by
    simpa only [hx g, mul_one, c] using normalBasis_repr_act act b hb g 1 x
  refine ⟨c, ?_⟩
  calc
    x = ∑ g, b.repr x g • b g := (b.sum_repr x).symm
    _ = ∑ g, c • b g := Finset.sum_congr rfl (fun g _ ↦ by rw [hc])
    _ = _ := by rw [← Finset.smul_sum, Algebra.smul_def]

/-- The trace has a preimage of one without dividing by the group
order, including when that order is zero in the base ring. -/
theorem exists_normalBasis_trace_one :
    ∃ z : S, ∑ g : G, act g z = 1 := by
  obtain ⟨c, hc⟩ := fixed_multiple_of_normalBasis_sum act b hb 1 (fun g ↦ map_one (act g))
  refine ⟨c • b 1, ?_⟩
  calc
    ∑ g, act g (c • b 1) = ∑ g, c • b g :=
      Finset.sum_congr rfl (fun g _ ↦ by rw [map_smul, hb, mul_one])
    _ = 1 := by rw [← Finset.smul_sum, Algebra.smul_def, ← hc]

omit hb [Fintype G] in
/-- A scalar inclusion into an algebra with a nonempty free basis is injective. -/
theorem normalBasis_algebraMap_injective (b : Basis G R S) : Function.Injective (algebraMap R S) := by
  intro x y h
  have hsmul : x • b (1 : G) = y • b 1 := by rw [Algebra.smul_def, Algebra.smul_def, h]
  have hcoeff := congrArg (fun z : S => b.repr z (1 : G)) hsmul
  simpa using hcoeff

/-- In a normal basis, the elements fixed by the entire group are
exactly the base scalars, including over a finite nonreduced base. -/
theorem mem_range_of_normalBasis_fixed (x : S)
    (hx : ∀ g : G, act g x = x) : ∃ r : R, algebraMap R S r = x := by
  obtain ⟨a, ha⟩ := fixed_multiple_of_normalBasis_sum act b hb 1 (fun g ↦ map_one (act g))
  obtain ⟨c, hc⟩ := fixed_multiple_of_normalBasis_sum act b hb x hx
  let W := ∑ g, b g
  let a' := b.repr (W * b (1 : G)) 1
  have hmul : a • (W * b (1 : G)) = b 1 := by
    rw [Algebra.smul_def, ← mul_assoc, ← ha, one_mul]
  have hInvR : a' * a = 1 := by
    have h := congrArg (fun s : S => b.repr s (1 : G)) hmul
    simpa [a', mul_comm] using h
  have hInv : algebraMap R S a' * algebraMap R S a = 1 := by
    rw [← map_mul, hInvR, map_one]
  have hW : (∑ g, b g) = algebraMap R S a' := by
    calc
      (∑ g, b g) = (algebraMap R S a' * algebraMap R S a) * (∑ g, b g) := by rw [hInv, one_mul]
      _ = algebraMap R S a' * (algebraMap R S a * (∑ g, b g)) := mul_assoc _ _ _
      _ = _ := by rw [← ha, mul_one]
  exact ⟨c * a', by rw [map_mul, ← hW, ← hc]⟩

end NormalBasis

section CyclicNormalBasis

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G] [Fintype G]

/-- For a cyclically enumerated normal basis, taking the group trace
is exactly summing the iterates of the generator. -/
theorem cyclic_normalBasis_trace_fixed
    (act : G →* (S ≃ₐ[R] S)) (b : Basis G R S) (hb : ∀ g h, act g (b h) = b (g * h))
    (g : G) (d : ℕ) (henum : Function.Bijective (fun j : Fin d => g ^ j.val)) :
    let σ := (act g).toRingEquiv
    Function.Injective (algebraMap R S) ∧
      (∃ z : S, ∑ j ∈ Finset.range d, (σ ^ j) z = 1) ∧
      (∀ x : S, σ x = x → ∃ r : R, algebraMap R S r = x) := by
  let σ := (act g).toRingEquiv
  have hpow (j : ℕ) (x : S) : (σ ^ j) x = act (g ^ j) x := by
    induction j with
    | zero => rw [pow_zero, pow_zero, map_one]; rfl
    | succ j ih => rw [pow_succ', pow_succ', RingAut.mul_apply, map_mul, AlgEquiv.mul_apply, ih]; rfl
  refine ⟨normalBasis_algebraMap_injective b, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := exists_normalBasis_trace_one act b hb
    refine ⟨z, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (Equiv.ofBijective _ henum) _ _ (fun j => hpow j.val z)).trans hz
  · intro x hx
    apply mem_range_of_normalBasis_fixed act b hb x
    intro y
    obtain ⟨j, rfl⟩ := henum.surjective y
    rw [← hpow]
    have hh (a : ℕ) : (σ ^ a) x = x := by
      induction a with
      | zero => rfl
      | succ a ih => rw [pow_succ', RingAut.mul_apply, ih, hx]
    exact hh j.val

end CyclicNormalBasis

section Arithmetic

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]
variable {v : FinPlace K} {w : FinPlace L}

variable [IsGalois K L]

/-- A cyclic enumeration of the actual unramified decomposition group,
using the given arithmetic Frobenius. -/
theorem bijective_arithmeticFrob_powers
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    Function.Bijective (fun j : Fin (w.relF (algebraMap K L)) =>
      (⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩ : stabilizer Gal(L/K) (Place.fin w)) ^
        j.val) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype k := Fintype.ofFinite _
  let T := actualResidueFrobHom hw
  let g₀ : stabilizer Gal(L/K) (Place.fin w) := ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  have hg₀ : T g₀ = f := actualResidueFrobHom_arithmetic hw hg
  let e := finCongr (actual_residue_finrank hw).symm
  have hcomp (i : Fin (w.relF (algebraMap K L))) : T (g₀ ^ i.val) = f ^ (e i).val := by
    rw [map_pow, hg₀]
    rfl
  have hB := actualResidueFrobHom_bijective hw he
  have hpow := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l
  refine ⟨fun i j hij => e.injective (hpow.1 ?_), fun x => ?_⟩
  · change f ^ (e i).val = f ^ (e j).val
    change g₀ ^ i.val = g₀ ^ j.val at hij
    rw [← hcomp i, ← hcomp j, hij]
  · obtain ⟨j, hj⟩ := hpow.2 (T x)
    refine ⟨e.symm j, hB.1 ?_⟩
    change T (g₀ ^ (e.symm j).val) = T x
    rw [hcomp, Equiv.apply_symm_apply]
    exact hj

theorem arithmeticFrob_pow_relF
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    (⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩ : stabilizer Gal(L/K) (Place.fin w)) ^
      w.relF (algebraMap K L) = 1 := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let k := res v.place.Completion
  let l := res w.place.Completion
  let : Fintype k := Fintype.ofFinite _
  apply (actualResidueFrobHom_bijective hw he).1
  rw [map_pow, map_one, actualResidueFrobHom_arithmetic hw hg, ← actual_residue_finrank hw,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k l, pow_orderOf_eq_one]

end Arithmetic

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
