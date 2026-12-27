module

public import TruthMines.Results.AngularFrobenius.Small

/-! # Vanishing of all evaluation minors in a residue class -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set
open scoped ComplexConjugate

open NumberField Finset Matrix

variable {E : Type} [Field E] [NumberField E] {d p : ℕ} [Fact p.Prime]

private theorem arch_det (x y : Fin d → ℂ) (w : Fin d → ℕ × ℕ)
    {X Y : ℝ} (hX : ∀ j, ‖x j‖ ≤ X) (hY : ∀ j, ‖y j‖ ≤ Y) :
    ‖(Matrix.of fun i j => x j ^ (w i).1 * y j ^ (w i).2).det‖ ≤
      (d.factorial : ℝ) * ∏ i, (X ^ (w i).1 * Y ^ (w i).2) := by
  let B := fun i => X ^ (w i).1 * Y ^ (w i).2
  rw [det_apply']
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _ : Equiv.Perm (Fin d), ∏ i, B i)
  · refine Finset.sum_le_sum fun σ _ => ?_
    have he : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, he, one_mul, norm_prod, ← Equiv.prod_comp σ B]
    simp only [of_apply, norm_mul, norm_pow, B]
    gcongr with j
    · exact pow_nonneg ((norm_nonneg _).trans (hX j)) _
    · exact hX j
    · exact hY j
  · simp [B, Fintype.card_perm]

private def tests (x : Fin d → ℤ) (y : Fin d → 𝓞 E) (w : Fin d → ℕ × ℕ) :=
  Matrix.of fun i j => (x j : 𝓞 E) ^ (w i).1 * (y j) ^ (w i).2

omit [NumberField E] in
private theorem map_tests (x : Fin d → ℤ) (y : Fin d → 𝓞 E)
    (w : Fin d → ℕ × ℕ) {F : Type} [Field F] (σ : E →+* F) :
    σ ((tests x y w).det : E) =
      (Matrix.of fun i j => (x j : F) ^ (w i).1 * (σ (y j)) ^ (w i).2).det := by
  change (σ.comp (algebraMap (𝓞 E) E)) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, tests, Matrix.of_apply,
    map_mul, map_pow, map_intCast]
  rfl

set_option maxHeartbeats 600000 in
theorem singular (w : Fin d → ℕ × ℕ) {X Y : ℝ} (ι : E →+* PadicAlgCl p)
    {f g : Polynomial (PadicAlgCl p)} (hf : IntegralCoeffs f) (hg : IntegralCoeffs g)
    {k s : ℕ} (hb : Budget w (Module.finrank ℚ E) X Y (p ^ k) s)
    (m : ℤ) (t x : Fin d → ℤ) (y : Fin d → 𝓞 E)
    (hx : ∀ j, |(x j : ℝ)| ≤ X) (hy : ∀ j, house (y j : E) ≤ Y)
    (ha : ∀ j, ‖(x j : PadicAlgCl p) - f.eval (((p^k : ℕ) : PadicAlgCl p) * (t j : PadicAlgCl p) + (m : PadicAlgCl p))‖ ≤
      (1 / ((p^k : ℕ) : ℝ)) ^ s)
    (hc : ∀ j, ‖ι (y j) - g.eval (((p^k : ℕ) : PadicAlgCl p) * (t j : PadicAlgCl p) + (m : PadicAlgCl p))‖ ≤
      (1 / ((p^k : ℕ) : ℝ)) ^ s)
    (σ : E →+* ℂ) :
    (Matrix.of fun i j => (x j : ℂ) ^ (w i).1 * σ (y j) ^ (w i).2).det = 0 := by
  have h1 : ∀ ρ : E →+* ℂ, ‖ρ ((tests x y w).det : E)‖ ≤
      (d.factorial : ℝ) * ∏ i, (X ^ (w i).1 * Y ^ (w i).2) := by
    intro ρ
    rw [map_tests]
    exact arch_det _ _ _ (fun j => (Complex.norm_intCast _).le.trans (hx j))
      (fun j => (norm_embedding_le_house _ ρ).trans (hy j))
  have h2 : ‖ι ((tests x y w).det : E)‖ ≤
      (1 / ((p^k : ℕ) : ℝ)) ^ (∑ i : Fin d, min i.val s) := by
    rw [map_tests, ← norm_prime_power]
    refine local_det w hf hg s _ (m : PadicAlgCl p) (IsUltrametricDist.norm_intCast_le_one ..)
      (IsUltrametricDist.norm_natCast_le_one ..) (fun j => (t j : PadicAlgCl p)) (fun j => (x j : PadicAlgCl p)) (fun j => ι (y j))
      (fun j => IsUltrametricDist.norm_intCast_le_one ..) ?_ ?_
    · rwa [norm_prime_power]
    · rwa [norm_prime_power]
  rw [← map_tests, small_vanish _ ι h1 h2]
  · simp
  · rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one]
    · exact hb
    · have hp : 0 < p := (Fact.out : p.Prime).pos
      positivity

end TruthMines.Results.AngularFrobenius
