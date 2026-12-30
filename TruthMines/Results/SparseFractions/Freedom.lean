module

public import TruthMines.Results.SparseFractions.Matrices

/-!
# Independent parameters for continued-fraction prefixes

The diagonal step through a long constant block has high height because
the ratio of the two eigenvalues has absolute value strictly between
zero and one. Applying the recurrence argument to the prefix matrices
allows arbitrary terminal parameters simultaneously.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

variable {K I J : Type} [Field K] [NumberField K] {a : ℤ} {u : ℕ → ℕ}

theorem abs_le (σ : K →+* ℝ) (x : K) :
    |σ x| ≤ exp ((Module.finrank ℚ K : ℝ) * height x) := by
  have hn := norm_map_le (Complex.ofRealHom.comp σ) x
  simp only [RingHom.comp_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,norm_eq_abs] at hn
  exact hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (minpoly.natDegree_le (A := ℚ) x)) (height_nonneg _)))

namespace Root

variable (r : Root a K)

theorem ratio_height : 0 < height r.ratio := by
  have hv : |r.σ r.ratio| = (r.σ r.θ) ^ 2 := by
    rw [ratio,map_neg,map_pow,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have hp := r.pos
  have h : 0 < |r.σ r.ratio| := by rw [hv]; positivity
  have hl : |r.σ r.ratio| < 1 := by rw [hv]; nlinarith [r.lt_one]
  have hb := abs_le r.σ r.ratio⁻¹
  rw [map_inv₀,abs_inv,height_inv] at hb
  by_contra! hh
  exact ((one_lt_inv₀ h).mpr hl).not_ge (hb.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh)))

theorem huge (hu : Grid u) : Huge u (fun n => r.ratio ^ (u (n+1) - u n)) := by
  intro C
  filter_upwards [hu.gap (C / height r.ratio)] with n hn
  rw [height_pow, ← div_lt_iff₀ r.ratio_height, ← div_mul_eq_mul_div]
  exact hn

variable [Fintype J] {d : I → ℕ → ℤ}

def records (r : Root a K) (u : ℕ → ℕ) (d : I → ℕ → ℤ) (p : J → I) (n : ℕ) :
    Tensor J K := pack (fun j => r.state (d (p j)) (u n+1))

theorem free (hu : Grid u) (hd : ∀ i, Sparse u a (d i)) (p : J → I) :
    FreeGaps (r.records u d p) (fun n j => r.change (d (p j) (u (n+1)))) := by
  apply free_of_height (u := u) _ (r.huge hu)
  · intro n
    refine ⟨(r.leading ^ (u (n+1) - u n)) ^ Fintype.card J,
      pow_ne_zero _ (pow_ne_zero _ r.leading_ne),?_⟩
    simp only [records, r.advance hu (hd _), pack_scale, pack_mul]
  · intro i j
    simp only [records,pack_apply]
    exact Fits.prod _ fun k => r.state_fits (hd _) _ _

theorem terminal [Fintype I] (hu : Grid u) (hd : ∀ i, Sparse u a (d i))
    (hr : ∀ n i j, d i n + d j n = 2*a → d i n = d j n)
    (ha : ∀ i, ∃ᶠ n in atTop, d i n ≠ a)
    (hs : ∀ i j, i ≠ j → ∃ᶠ n in atTop, d i n ≠ d j n)
    (p : J → I) (f : Module.Dual K (Tensor J K))
    (hf : ∀ᶠ n in atTop, f (r.records u d p n) = 0) :
    ∀ᶠ n in atTop, ∀ w : I → K, f (pack (fun j => r.state (d (p j)) (u n+1) *
        (1 + lower (w (p j))))) = 0 := by
  simp only [pack_mul]
  let b (n : ℕ) (i : I) := r.change (d i (u (n+1)))
  refine flexible p b (r.free hu hd p) ?_ ?_ ?_ ?_ f hf
  · have hb (i : I) : (r.change '' Set.range (d i)).Finite := by
      obtain ⟨B,hB⟩ := (hd i).bounded
      exact hB.finite.image _
    apply (Set.Finite.pi' hb).subset
    rintro _ ⟨n,rfl⟩ i
    exact ⟨_,Set.mem_range_self (u (n+1)),rfl⟩
  · exact fun n => r.regular (hr _)
  · intro i
    simp only [b, ne_eq, r.change_zero]
    exact hu.often (ha i) (fun k hk h => h ((hd i).outside k hk))
  · intro i j hij
    simp only [b, ne_eq, r.change_inj]
    exact hu.often (hs i j hij) (fun k hk h =>
      h (((hd i).outside k hk).trans ((hd j).outside k hk).symm))

end Root

end TruthMines.SparseFractions
