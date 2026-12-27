module

public import TruthMines.Results.AngularFrobenius.LocalTests

/-! # A one-place smallness test for algebraic integers -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open NumberField TruthMines.Core.NumberTheory.Arith Finset

variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]

private theorem int_bound {N : ℤ} (hN : N ≠ 0) (p : ℕ) [hp : Fact p.Prime] :
    1 ≤ |(N : ℝ)| * ‖(N : PadicAlgCl p)‖ := by
  have hp0 : 0 < p := hp.out.pos
  have h := PadicAlgCl.norm_extends p (N : ℚ_[p])
  rw [map_intCast] at h
  rw [h, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hN),
    Padic.valuation_intCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    one_le_div (by positivity)]
  have e := Int.natAbs_le_of_dvd_ne_zero (padicValInt_dvd (p := p) N) hN
  simpa only [Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr e

private theorem int_norm_prod (a : 𝓞 E) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] :
    ((Algebra.norm ℤ a : ℤ) : F) = ∏ σ : E →ₐ[ℚ] F, σ a := by
  rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast]

private theorem at_place (a : 𝓞 E) (ι : E →+* PadicAlgCl p) :
    ‖((Algebra.norm ℤ a : ℤ) : PadicAlgCl p)‖ ≤ ‖ι a‖ := by
  classical
  let j := ι.toRatAlgHom
  rw [int_norm_prod, norm_prod,
    ← mul_prod_erase univ (fun σ : E →ₐ[ℚ] PadicAlgCl p => ‖σ a‖) (mem_univ j)]
  refine mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro σ _
  rw [show ‖σ a‖ = (PPlace.ofHom p σ.toRingHom).val.abv a from
    (PPlace.abv_ofHom p σ.toRingHom _).symm]
  exact FinPlace.abv_le_one _ a

theorem small_vanish (a : 𝓞 E) (ι : E →+* PadicAlgCl p) {A V : ℝ}
    (ha : ∀ σ : E →+* ℂ, ‖σ a‖ ≤ A) (hv : ‖ι a‖ ≤ V)
    (h : A ^ Module.finrank ℚ E * V < 1) : a = 0 := by
  by_contra hn
  have hc : |((Algebra.norm ℤ a : ℤ) : ℝ)| ≤ A ^ Module.finrank ℚ E := by
    rw [← Complex.norm_intCast, int_norm_prod, norm_prod]
    apply le_trans (b := ∏ _ : E →ₐ[ℚ] ℂ, A)
    · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => ha σ.toRingHom)
    · simp
  apply h.not_ge
  exact (int_bound (Algebra.norm_ne_zero_iff.mpr hn) p).trans
    (mul_le_mul hc ((at_place a ι).trans hv) (norm_nonneg _) ((abs_nonneg _).trans hc))

end TruthMines.Results.AngularFrobenius
