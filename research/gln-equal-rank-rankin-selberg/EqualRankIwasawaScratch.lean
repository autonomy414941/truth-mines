import EqualRankCutoffScratch
import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Bv" => finitePlaceBorel (n + 1) v
local notation "Kv" => finitePlaceIntegralSubgroup (n + 1) v
local notation "I" => integralRowSet v n

/-- The characteristic function of the genuine local integer row lattice. -/
def sphericalRowTest : (Fin (n + 1) → Fv) → ℂ :=
  (I).indicator fun _ => 1

theorem sphericalRowTest_isLocallyConstant :
    IsLocallyConstant (sphericalRowTest v n) := by
  classical
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  by_cases hx : x ∈ I
  · refine ⟨I, integralRowSet_isOpen v n, hx, fun y hy => ?_⟩
    simp [sphericalRowTest, hx, hy]
  · refine ⟨Iᶜ, (integralRowSet_isCompact v n).isClosed.isOpen_compl, hx, fun y hy => ?_⟩
    have hy' : y ∉ I := hy
    simp [sphericalRowTest, hx, hy']

theorem support_sphericalRowTest :
    Function.support (sphericalRowTest v n) = I := by
  classical
  ext x
  by_cases hx : x ∈ I <;> simp [Function.mem_support, sphericalRowTest, hx]

theorem sphericalRowTest_hasCompactSupport :
    HasCompactSupport (sphericalRowTest v n) := by
  change IsCompact (closure (Function.support (sphericalRowTest v n)))
  rw [support_sphericalRowTest, (integralRowSet_isCompact v n).isClosed.closure_eq]
  exact integralRowSet_isCompact v n

/-- The diagonal valuation coordinate of a genuine Iwasawa double coset. -/
def sphericalIwasawaOrders (g : Gv) : Fin (n + 1) → ℤ :=
  fun i => v.ord (upperBorelDiagonal (n + 1) (borelIntegralFactor v g).val.1 i)

theorem sphericalIwasawaOrders_of_factor (g : Gv) (b : Bv) (k : Kv)
    (hg : g = b.val * k.val) :
    sphericalIwasawaOrders v n g = fun i => v.ord (upperBorelDiagonal (n + 1) b i) := by
  funext i
  let q := borelIntegralFactor v g
  have he : q.val.1.val * q.val.2.val = b.val * k.val := q.property.symm.trans hg
  have hz := diagonalOrder_eq_zero_of_integral v (b⁻¹ * q.val.1)
    (borelIntegralOverlap_mem v he) i
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, FinPlace.ord_mul, FinPlace.ord_inv] at hz
  change v.ord (upperBorelDiagonal (n + 1) q.val.1 i) = _
  omega

theorem sphericalIwasawaOrders_mul_integral (g : Gv) (k : Kv) :
    sphericalIwasawaOrders v n (g * k.val) = sphericalIwasawaOrders v n g := by
  let q := borelIntegralFactor v g
  have hq : g * k.val = q.val.1.val * (q.val.2 * k).val := by
    change g * k.val = q.val.1.val * (q.val.2.val * k.val)
    rw [← mul_assoc, ← q.property]
  exact sphericalIwasawaOrders_of_factor v n _ _ _ hq

theorem sphericalIwasawaOrders_mul_upper_order_zero (g : Gv) (u : Bv)
    (hu : ∀ i, v.ord (upperBorelDiagonal (n + 1) u i) = 0) :
    sphericalIwasawaOrders v n (u.val * g) = sphericalIwasawaOrders v n g := by
  let q := borelIntegralFactor v g
  have hq : u.val * g = (u * q.val.1).val * q.val.2.val := by
    change u.val * g = (u.val * q.val.1.val) * q.val.2.val
    rw [mul_assoc, ← q.property]
  rw [sphericalIwasawaOrders_of_factor v n _ _ _ hq]
  funext i
  simp only [map_mul, Pi.mul_apply, FinPlace.ord_mul, hu i, zero_add]
  rfl

theorem sphericalIwasawaOrders_diagonal (ℓ : Fin (n + 1) → ℤ) :
    sphericalIwasawaOrders v n (diagonalInBorel (fun i => v.uniformizer ^ ℓ i)).val = ℓ := by
  let b : Bv := diagonalInBorel (fun i => v.uniformizer ^ ℓ i)
  have hb : b.val = b.val * (1 : Kv).val := by simp
  change sphericalIwasawaOrders v n b.val = ℓ
  calc
    _ = fun i => v.ord (upperBorelDiagonal (n + 1) b i) :=
      sphericalIwasawaOrders_of_factor v n b.val b (1 : Kv) hb
    _ = ℓ := by
      funext i
      simp [b, v.ord_zpow]

theorem lastRowIntegral_iff_nonneg_IwasawaOrder (g : Gv) :
    lastRowIntegral v n g ↔ 0 ≤ sphericalIwasawaOrders v n g (Fin.last n) := by
  let q := borelIntegralFactor v g
  have h₀ : lastRowIntegral v n g ↔ lastRowIntegral v n (q.val.1.val * q.val.2.val) :=
    iff_of_eq (congrArg (lastRowIntegral v n) q.property)
  rw [h₀, lastRowIntegral_mul_compact_iff v n _ _ q.val.2.property,
    lastRowIntegral_upper_iff v n _ q.val.1.property]
  change (↑(upperBorelDiagonal (n + 1) q.val.1 (Fin.last n)) : Fv) ∈ (Place.fin v).subring ↔
    0 ≤ v.ord (upperBorelDiagonal (n + 1) q.val.1 (Fin.last n))
  constructor
  · intro h
    exact (v.ord_nonneg_iff _).2 (((Place.fin v).mem_subring _).1 h (by simp))
  · intro h
    exact ((Place.fin v).mem_subring _).2 fun _ => (v.ord_nonneg_iff _).1 h

#print axioms sphericalRowTest_isLocallyConstant
#print axioms sphericalRowTest_hasCompactSupport
#print axioms sphericalIwasawaOrders_mul_upper_order_zero
#print axioms sphericalIwasawaOrders_diagonal
#print axioms lastRowIntegral_iff_nonneg_IwasawaOrder

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
