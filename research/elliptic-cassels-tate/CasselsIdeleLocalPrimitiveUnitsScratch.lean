import TruthMines.Core.NumberTheory.Arith.Adele.Ray
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

set_option autoImplicit false
noncomputable section

namespace CasselsIdeleLocalPrimitiveUnitsScratch

open TruthMines.Core.NumberTheory.Arith
open MulAction

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
variable (K) (w : FinPlace L)

private abbrev D := stabilizer Gal(L/K) (Place.fin w)

private def act (s : D K w) (a : (Place.fin w).Completionˣ) :=
  Place.mapUnits (Place.stabilizer_comap s) a

private theorem ord_act (s : D K w) (a : (Place.fin w).Completionˣ) :
    w.ord (act K w s a) = w.ord a := by
  rw [FinPlace.ord_eq_iff,act,Place.norm_mapUnits]
  exact w.norm_eq a

/-- A local primitive of a unit-valued degree-two cocycle already
takes values in local units. The stabilizer is finite, and taking
valuation of the primitive gives a homomorphism to the torsion-free
group of integers. No unramified assumption is required here. -/
theorem local_primitive_unit
    (a : D K w → (Place.fin w).Completionˣ)
    (c : D K w → D K w → (Place.fin w).Completionˣ)
    (h : ∀ g k, a g * act K w g (a k) / a (g*k) = c g k)
    (hc : ∀ g k, c g k ∈ (Place.fin w).subgroup) (g : D K w) :
    a g ∈ (Place.fin w).subgroup := by
  have hadd (g k : D K w) : w.ord (a (g*k)) = w.ord (a g) + w.ord (a k) := by
    have h₀ := congrArg w.ord (h g k)
    rw [FinPlace.ord_div,FinPlace.ord_mul,ord_act,Idele.mem_subgroup_ord.2 (hc g k)] at h₀
    omega
  have h1 : w.ord (a 1) = 0 := by
    have he := hadd 1 1
    rw [one_mul] at he
    omega
  have hpow (n : ℕ) : w.ord (a (g^n)) = (n : ℤ) * w.ord (a g) := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ,hadd,ih,Nat.cast_succ,add_mul,one_mul]
  apply Idele.mem_subgroup_ord.1
  have H := hpow (orderOf g)
  rw [pow_orderOf_eq_one,h1] at H
  exact (mul_eq_zero.mp H.symm).resolve_left (Int.natCast_ne_zero.mpr (orderOf_pos g).ne')

#print axioms local_primitive_unit

end CasselsIdeleLocalPrimitiveUnitsScratch
