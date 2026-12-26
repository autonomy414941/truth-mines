module

public import TruthMines.Results.TotallyPadic.Branches

/-!
# Radicals of exact relative degree

For a uniformizer at just one embedding, taking any n-th root gives
relative degree n. The constant term of the relative minimal polynomial
detects this even when n is divisible by p.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TotallyPadic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {n : ℕ} {x b : A}

private lemma discrete {p : ℕ} [Fact p.Prime] {a : ℚ_[p]} (ha : ‖a‖ < 1) :
    ‖a‖ ≤ (p : ℝ)⁻¹ := by
  let z : ℤ_[p] := ⟨a,ha.le⟩
  obtain ⟨v,hv⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp ha
  change ‖z‖ ≤ _
  rw [hv, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one v)

lemma power_degree (σ : A →+* PadicAlgCl p.val) (hb : b ∈ totallyPadic p)
    (hu : ‖σ b‖ = (p.val : ℝ)⁻¹) (hn : 0 < n) (hx : x^n = b) :
    relativeDegree p x = n := by
  let c : totallyPadic p := ⟨b,hb⟩
  let P : (totallyPadic p)[X] := X^n - C c
  have hd : P.natDegree = n := natDegree_X_pow_sub_C
  have he (z : A) : aeval z P = z^n - b := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    rfl
  have hv := minpoly.dvd (totallyPadic p) x (show aeval x P = 0 by rw [he, hx, sub_self])
  refine le_antisymm ((natDegree_le_of_dvd hv
    (ne_zero_of_natDegree_gt (hn.trans_eq hd.symm))).trans_eq hd) ?_
  have hroot (y) (hy : y ∈ conjugates p x) : y^n = b := by
    obtain ⟨Q,hQ⟩ := hv
    rw [← sub_eq_zero, ← he, hQ, map_mul, (mem_conjugates.mp hy).aeval_eq_zero, zero_mul]
  let k := (minpoly (totallyPadic p) x).coeff 0
  obtain ⟨a,ha⟩ := mem_totallyPadic.mp k.property σ
  have hc : ‖a‖ ^ n = ((p.val : ℝ)⁻¹)^(relativeDegree p x) := by
    have H := congrArg (fun P : A[X] ↦ P.coeff 0) (factorization p x)
    simp only [coeff_map, coeff_zero_prod, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at H
    change (k : A) = ∏ y ∈ conjugates p x, -y at H
    rw [← norm_algebraMap' (PadicAlgCl p.val) a, ha, H, map_prod, norm_prod, ← prod_pow,
      ← card_conjugates, ← prod_const]
    apply prod_congr rfl
    intro y hy
    rw [map_neg, norm_neg, ← norm_pow, ← map_pow, hroot y hy, hu]
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp0 : 0 < (p.val : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp)
  have hp1 := inv_lt_one_of_one_lt₀ hp
  have hlt : ‖a‖ < 1 := by
    by_contra! h
    exact (pow_lt_one₀ hp0.le hp1 (relativeDegree_pos p x).ne').not_ge
      ((one_le_pow₀ h).trans_eq hc)
  apply (pow_le_pow_iff_right_of_lt_one₀ hp0 hp1).mp
  rw [← hc]
  exact pow_le_pow_left₀ (norm_nonneg _) (discrete hlt) _

private lemma nontorsion_radical (σ : A →+* PadicAlgCl p.val) (hu : ‖σ b‖ = (p.val : ℝ)⁻¹)
    (hn : 0 < n) (hx : x^n = b) : Nontorsion x := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [← hx] at hu
  constructor
  · intro h
    rw [h, zero_pow hn.ne', map_zero, norm_zero] at hu
    exact (inv_pos.mpr (zero_lt_one.trans hp)).ne hu
  · intro j hj he
    have H := pow_lt_one₀ (norm_nonneg _) (hu.trans_lt (inv_lt_one_of_one_lt₀ hp)) hj.ne'
    rw [← norm_pow, ← map_pow, pow_right_comm, he, one_pow, map_one, norm_one] at H
    exact lt_irrefl _ H

/-- Infinitely many nontorsion algebraic numbers of the specified exact degree,
with a uniform upper bound for the absolute logarithmic Weil height. -/
theorem relative_upper (p : Nat.Primes) (hn : 0 < n) :
    {x : A | Nontorsion x ∧ relativeDegree p x = n ∧ n * height x ≤ cap p}.Infinite := by
  let σ : A →+* PadicAlgCl p.val :=
    (IsAlgClosed.lift (R := ℚ) (S := A) (M := PadicAlgCl p.val)).toRingHom
  intro hfin
  apply many_uniformizers p σ
  refine (hfin.image fun x : A ↦ x^n).subset ?_
  rintro b ⟨hb,hc,hu⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  refine ⟨x, ⟨nontorsion_radical σ hu hn hx, power_degree σ hb hu hn hx, ?_⟩, hx⟩
  rwa [← height_pow, hx]

end TruthMines.Results.TotallyPadic
