module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Avoidance
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Elimination

/-!
# Rank retained at finite precision

Take independent rational germs whose common denominator and numerators
are bounded by `exp (H n)`. With coefficients satisfying the product bound, at least half the
dimension survives even after discarding errors of order `exp (-3 H n)`.
Indeed, if a majority of the coordinates can be eliminated, every such
elimination more than pays for a coordinate left unchanged.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale atScale_eq)

open Filter Module Core.NumberTheory.Transcendence

variable {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ} {p : ℕ → ι → ℤ}
  {d : ℕ → ℤ} {H w : ℝ}

variable [Sampling]

/-- Uniform exponential bound on integer representatives. -/
@[expose] def HeightBound (x : ι → ℕ → ℚ) (H : ℝ) : Prop :=
  ∃ (d : ℕ → ℤ) (p : ℕ → ι → ℤ), ∀ᶠ n in along,
    d n ≠ 0 ∧ ‖d n‖ ≤ scale H n ∧
      ∀ i, (p n i : ℚ) = d n * x i n ∧ ‖p n i‖ ≤ scale H n

omit [Fintype ι] in
theorem HeightBound.comp {κ : Type} (hx : HeightBound x H) (e : κ → ι) :
    HeightBound (x ∘ e) H := by
  obtain ⟨d, p, hp⟩ := hx
  refine ⟨d, fun n => p n ∘ e, ?_⟩
  filter_upwards [hp] with n hn
  exact ⟨hn.1, hn.2.1, fun i => hn.2.2 (e i)⟩

omit [Sampling] in
private theorem product_bound (hH : 0 < H) (n : ℕ) (s : Finset ι)
    (hs : 2 * s.card < Fintype.card ι) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i ∈ s, u i ≤ scale H n)
    (h' : ∀ i ∉ s, u i ≤ scale (-H) n) :
    (∏ i, u i) * scale H n ≤ 1 := by
  classical
  have hc : s.card + 1 ≤ sᶜ.card := by rw [Finset.card_compl]; omega
  have hb : (∏ i, u i) ≤ (scale H n) ^ s.card * (scale (-H) n) ^ sᶜ.card := by
    rw [← Finset.prod_mul_prod_compl s u, ← Finset.prod_const, ← Finset.prod_const]
    apply mul_le_mul
    · exact Finset.prod_le_prod₀ (fun i _ => hu i) h
    · exact Finset.prod_le_prod₀ (fun i _ => hu i) fun i hi => h' i (Finset.mem_compl.mp hi)
    · exact Finset.prod_nonneg (fun i _ => hu i)
    · exact Finset.prod_nonneg (fun _ _ => (scale_pos _ _).le)
  refine (mul_le_mul_of_nonneg_right hb (scale_pos _ n).le).trans ?_
  rw [scale_pow, scale_pow, ← scale_add, ← scale_add, ← scale_zero n]
  apply scale_mono
  have he : (s.card : ℝ) + 1 ≤ (sᶜ.card : ℝ) := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right he hH.le]

omit [Sampling] in
private theorem cast_norm (z : ℤ) : ‖(z : ℂ)‖ = ‖z‖ := by
  rw [Complex.norm_intCast, Int.norm_eq_abs]

private theorem small_row (hH : 0 < H) (hw : 3 * H ≤ w)
    (hp : ∀ᶠ n in along, ‖d n‖ ≤ scale H n ∧ ∀ i, (p n i : ℚ) = d n * x i n)
    (a : ι → ℂ) (ha : ∑ i, a i • sample w (complexify (x i)) = 0) :
    ∀ᶠ n in along, ‖a ⬝ᵥ (fun i => (p n i : ℂ))‖ ≤ scale (-H) n := by
  have he : sample w (∑ i, a i • complexify (x i)) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact ha
  have h := growth.bound (sample_eq_zero.mp he) (show -w < -(2 * H) by linarith)
  filter_upwards [hp, h] with n hn hb
  have e : a ⬝ᵥ (fun i => (p n i : ℂ)) =
      (d n : ℂ) * (∑ i, a i • complexify (x i)) n := by
    rw [dotProduct, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : (p n i : ℂ) = d n * (x i n : ℂ) := by exact_mod_cast hn.2 i
    rw [hpi, Pi.smul_apply, complexify_apply, smul_eq_mul, mul_left_comm]
  rw [e, norm_mul, cast_norm]
  refine (mul_le_mul hn.1 hb (norm_nonneg _) (scale_pos _ _).le).trans_eq ?_
  rw [← scale_add, show H + -(2 * H) = -H by ring]

private theorem sample_ne_zero (hH : 0 < H) (hw : 3 * H ≤ w)
    (hp : ∀ᶠ n in along, d n ≠ 0 ∧ ‖d n‖ ≤ scale H n ∧
      ∀ i, (p n i : ℚ) = d n * x i n ∧ ‖p n i‖ ≤ scale H n)
    (hx : LinearIndependent ℚ (atScale ∘ x)) (i : ι) :
    sample w (complexify (x i)) ≠ 0 := by
  classical
  intro hi
  have he : ∑ j, (Pi.single i (1 : ℂ) : ι → ℂ) j • sample w (complexify (x j)) = 0 := by
    simp [Pi.single_apply, ite_smul, hi]
  have h := small_row (p := p) (d := d) hH hw
    (hp.mono fun _ hn => ⟨hn.2.1, fun j => (hn.2.2 j).1⟩) _ he
  apply hx.ne_zero i
  refine ((atScale_eq (y := (0 : ℕ → ℚ))).mpr ?_).trans (map_zero _)
  filter_upwards [h, hp, (eventually_gt_atTop 0).filter_mono along_le] with n hn hm hn'
  rw [single_dotProduct, one_mul, cast_norm] at hn
  have hlt : scale (-H) n < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hH) (by exact_mod_cast hn'))
  have hz : p n i = 0 := by
    by_contra hne
    have hg : (1 : ℝ) ≤ ‖p n i‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hne
    exact hlt.not_ge (hg.trans hn)
  have he' := (hm.2.2 i).1
  rw [hz, Int.cast_zero] at he'
  exact (mul_eq_zero.mp he'.symm).resolve_left (by exact_mod_cast hm.1)

/-- At precision at least three times the logarithmic height bound, at
least half the rational dimension survives after extending scalars. -/
theorem sample_rank {L : Type} [Field L] [Algebra L ℂ] (hsub : ProductBound L)
    (hH : 0 < H) (hw : 3 * H ≤ w)
    (hb : HeightBound x H) (hx : LinearIndependent ℚ (atScale ∘ x)) :
    Fintype.card ι ≤ 2 * finrank L
      (Submodule.span L (Set.range (fun i => sample w (complexify (x i))))) := by
  classical
  obtain ⟨d, p, hp⟩ := hb
  let v := fun i => sample w (complexify (x i))
  obtain ⟨s, A, hs, ha, hA, hsA, hsA'⟩ := elimination (L := ℂ) L v
  change Fintype.card ι ≤ 2 * finrank L
    (Submodule.span L (Set.range v))
  rw [← hs]
  by_contra! hsmall
  have hn : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hn
  have hpos : 0 < s.card := by
    have : Module.Finite L (Submodule.span L (Set.range v)) :=
      Module.Finite.span_of_finite _ (Set.finite_range _)
    rw [hs, finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩,
      (fun he => sample_ne_zero hH hw hp hx i (congrArg Subtype.val he))⟩
  have hprod := hsub (d := d) (p := p) (by omega) hx
    (hp.mono fun _ hn => ⟨hn.1, fun j => (hn.2.2 j).1⟩) A ha hA
  have hoff : ∀ᶠ n in along, ∀ i : (sᶜ : Finset ι),
      ‖A.mulVec (fun j => (p n j : ℂ)) i‖ ≤ scale (-H) n := by
    refine eventually_all.mpr fun i => small_row (p := p) (d := d) hH hw
      (hp.mono fun _ hn => ⟨hn.2.1, fun j => (hn.2.2 j).1⟩) (A.row i) ?_
    exact hsA' i (Finset.mem_compl.mp i.property)
  obtain ⟨n, hn, hm, hq⟩ := (hprod.and (hp.and hoff)).exists
  have hpn : ‖p n‖ ≤ scale H n :=
    (pi_norm_le_iff_of_nonneg (scale_pos _ _).le).mpr fun j => (hm.2.2 j).2
  apply hn.not_ge
  refine (mul_le_mul_of_nonneg_left hpn (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  refine product_bound hH n s hsmall _ (fun j => norm_nonneg _) ?_ ?_
  · intro j hj
    rw [hsA j hj, cast_norm]
    exact (hm.2.2 j).2
  · intro j hj
    exact hq ⟨j, Finset.mem_compl.mpr hj⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
