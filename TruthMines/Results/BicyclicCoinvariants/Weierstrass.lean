module

public import TruthMines.Results.BicyclicCoinvariants.Index
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Truncated reduction and p-saturation for power-series matrices
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

open PowerSeries Matrix

theorem mul_Y_pow (v : Vectors p s) (d : ℕ) :
    Y p s ^ d *ᵥ v = (X ^ d : Series p) • v := by
  rw [Y, ← map_pow, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

theorem coeff_p (u : Series p) (d : ℕ) :
    coeff d ((p : Series p) * u) = (p : ℤ_[p]) * coeff d u := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem mat_p (v : Vectors p s) (i : Fin s) :
    ((p : Mat p s) *ᵥ v) i = (p : Series p) * v i := by
  rw [natCast_mulVec, Pi.smul_apply, smul_eq_mul]

private theorem cancel_p {u v : Vectors p s}
    (he : (p : Mat p s) *ᵥ u = (p : Mat p s) *ᵥ v) : u = v := by
  funext i
  have h := congrFun he i
  rw [mat_p, mat_p] at h
  have hn : (p : Series p) ≠ 0 := by
    intro h₀
    have hn' := congrArg constantCoeff h₀
    rw [map_natCast, map_zero] at hn'
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hn'
  exact mul_left_cancel₀ hn h

private theorem div_of_shift {u v : Vectors p s} {d : ℕ}
    (he : (Y p s)^d *ᵥ u = (p : Mat p s) *ᵥ v) :
    u ∈ imageOf (p : Mat p s) := by
  refine mem_image.mpr ⟨fun i ↦ PowerSeries.mk (fun j ↦ coeff (j+d) (v i)), ?_⟩
  funext i
  rw [mat_p]
  apply PowerSeries.ext
  intro j
  have h := congrArg (coeff (j+d)) (congrFun he i)
  rw [mul_Y_pow, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul, mat_p, coeff_p] at h
  rw [coeff_p, coeff_mk]
  exact h.symm

private theorem sat_main {U : Mat p s} (hU : IsUnit U) (V : Mat p s) (d : ℕ)
    (v : Vectors p s)
    (hv : (p : Mat p s) *ᵥ v ∈ imageOf (Y p s^d * U + (p : Mat p s) * V)) :
    v ∈ imageOf (Y p s^d * U + (p : Mat p s) * V) := by
  obtain ⟨w, hw⟩ := mem_image.mp hv
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hw
  have he : Y p s^d *ᵥ U *ᵥ w = (p : Mat p s) *ᵥ (v - V *ᵥ w) := by
    rw [mulVec_sub]
    exact eq_sub_of_add_eq hw
  obtain ⟨q, hq⟩ := mem_image.mp (div_of_shift he)
  obtain ⟨D, hD⟩ := hU.exists_left_inv
  have hq' : (p : Mat p s) *ᵥ (D *ᵥ q) = w := by
    rw [mulVec_mulVec, Nat.cast_comm p D, ← mulVec_mulVec, hq, mulVec_mulVec, hD, one_mulVec]
  refine mem_image.mpr ⟨D *ᵥ q, cancel_p ?_⟩
  rw [mulVec_mulVec, Nat.cast_comm, ← mulVec_mulVec, hq']
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact hw

private def truncateAt (p s d : ℕ) [Fact p.Prime] :
    Vectors p s →+ Fin s → Fin d → ZMod p where
  toFun v i j := PadicInt.toZMod (coeff j.val (v i))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem truncate_surjective (p s d : ℕ) [Fact p.Prime] :
    Function.Surjective (truncateAt p s d) := by
  intro g
  refine ⟨fun i ↦ PowerSeries.mk
    (fun j ↦ if h : j < d then ((g i ⟨j,h⟩).val : ℤ_[p]) else 0), ?_⟩
  funext i j
  simp [truncateAt, j.isLt]

private theorem truncate_kernel (p s d : ℕ) [Fact p.Prime] :
    (truncateAt p s d).ker = imageOf (Y p s ^ d) ⊔ imageOf (p : Mat p s) := by
  ext v
  constructor
  · intro hv
    have h (i : Fin s) (j : ℕ) (hj : j < d) : (p : ℤ_[p]) ∣ coeff j (v i) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact congrFun (congrFun (AddMonoidHom.mem_ker.mp hv) i) ⟨j,hj⟩
    let w (i : Fin s) := PowerSeries.mk fun j ↦ if hj : j < d then (h i j hj).choose else 0
    have hd (i : Fin s) : X^d ∣ v i - (p : Series p) * w i := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [map_sub, coeff_p, sub_eq_zero]
      simpa only [w, coeff_mk, dite_eq_left hj] using (h i j hj).choose_spec
    choose q hq using hd
    refine AddSubgroup.mem_sup.mpr ⟨_, image_mem _ q, _, image_mem _ w, ?_⟩
    funext i
    rw [Pi.add_apply, mul_Y_pow, Pi.smul_apply, smul_eq_mul, mat_p, ← hq]
    exact sub_add_cancel _ _
  · intro hv
    obtain ⟨_, hu, _, hw, rfl⟩ := AddSubgroup.mem_sup.mp hv
    obtain ⟨u, rfl⟩ := mem_image.mp hu
    obtain ⟨w, rfl⟩ := mem_image.mp hw
    rw [AddMonoidHom.mem_ker]
    funext i j
    change PadicInt.toZMod (coeff j.val _) = 0
    rw [Pi.add_apply, mul_Y_pow, Pi.smul_apply, smul_eq_mul, map_add, coeff_X_pow_mul',
      mat_p, coeff_p]
    simp [not_le.mpr j.isLt]

theorem regular_of_shape {U : Mat p s} (hU : IsUnit U) (V : Mat p s) (d : ℕ) :
    Regular (Y p s^d * U + (p : Mat p s) * V) d := by
  refine ⟨sat_main hU V d, ?_⟩
  rw [sup_comm, image_pair', image_mul_unit _ hU, sup_comm, ← truncate_kernel]
  change (AddSubgroup.comap (truncateAt p s d) ⊥).index = _
  rw [AddSubgroup.index_comap_of_surjective _ (truncate_surjective _ _ _), AddSubgroup.index_bot,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm d]

end TruthMines.Results.BicyclicCoinvariants
