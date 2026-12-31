module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.BoxRank

/-!
# Dimensions of sampled levels

Choose a rational basis of the germs represented by one mixed box. The size of
this basis is the correct scale for *both* dimension bounds, even if the
coordinates satisfy arbitrary polynomial relations along the ultrafilter.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale atScale_smul)

open Module Core.NumberTheory.Transcendence

variable {F : IntermediateField ℚ ℂ}

variable [Sampling] {ι τ : Type} {C : ℝ} {R : ResidueFamily C}
    {x : ι → ℕ → ℚ} {w H : ℝ} {D k m l : ℕ}

def observed (F : IntermediateField ℚ ℂ) (R : ResidueFamily C) (x : ι → ℕ → ℚ) (w : ℝ)
    (k m : ℕ) : Submodule F (Sample w) :=
  (level F x k * R.span F m).map ((sample w).restrictScalars F)

variable [Fintype ι]

theorem observed_finite (hx : generators F x ≤ (growth H).restrictScalars F)
    (R : ResidueFamily C) (w : ℝ) (k m : ℕ) :
    Module.Finite F (observed F R x w k m) := by
  classical
  obtain ⟨J, hJ⟩ := exists_nat_ge (k * H + w)
  have he : observed F R x w k m ≤
      (boxSpan F x (k + J) * R.span F m).map ((sample w).restrictScalars F) :=
    (truncate_level R.span_growth hx hJ).trans
      (Submodule.map_mono (mul_le_mul' pow_le_boxSpan le_rfl))
  have : Module.Finite F (boxSpan F x (k + J) * R.span F m) := by
    rw [boxSpan, ResidueFamily.span, Submodule.span_mul_span]
    exact Module.Finite.span_of_finite _ ((Set.finite_range _).mul (Set.finite_range _))
  exact Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem observed_lower {L : Type} [Field L] [Algebra L ℂ]
    (hsub : ProductBound L) (hH : 0 < H)
    (hD : 0 < D) (hw : 3 * (D * H + C) ≤ w)
    (hk : Fintype.card ι * D ≤ k) (hm : m ≤ l)
    (hb : ∀ d : ℕ, HeightBound (fun a : Powers ι d => powerProduct x _ a) (d * H))
    (hf : Module.Finite L (Submodule.span L (observed F R x w k l : Set (Sample w)))) :
    boxRank R x D m ≤ 2 * finrank L
      (Submodule.span L (observed F R x w k l : Set (Sample w))) := by
  classical
  obtain ⟨T⟩ := can_trim (fun p : Powers ι D × R.I m => mixed R x p)
  rw [show boxRank R x D m = Fintype.card T.I from T.card.symm]
  let z := fun j => sample w (complexify (mixed R x (T.idx j)))
  have ht : Set.range z ⊆ (observed F R x w k l : Set (Sample w)) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨_, Submodule.mul_mem_mul
      (level_mono hk (pow_le_level (boxSpan_le_pow (mem_boxSpan x (T.idx j).1))))
      (R.span_mono hm (R.mem F m (T.idx j).2)), ?_⟩
    simp only [LinearMap.restrictScalars_apply, z, mixed, map_mul]
  have hp := add_pos_of_pos_of_nonneg (show 0 < D * H by positivity) (R.nonneg)
  exact (sample_rank hsub hp hw ((height_mixed (R := R) (hb D)).comp T.idx) T.li).trans
    (Nat.mul_le_mul_left 2 (Submodule.finrank_mono (Submodule.span_mono ht)))

omit [Fintype ι] in
private theorem translate_span [Fintype τ] (v : ℕ → ℚ) {y : ℕ → ℚ} {z : τ → ℕ → ℚ}
    (hy : atScale y ∈ Submodule.span ℚ (Set.range (atScale ∘ z)))
    (P : Submodule F (Sample w))
    (hz : ∀ i, sample w (complexify (v * z i)) ∈ P) :
    sample w (complexify (v * y)) ∈ P := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have he : atScale (v * (y - ∑ i, c i • z i)) = 0 := by
    simp only [map_mul, map_sub, map_sum, atScale_smul]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr hc.symm)
  have h := sample_of_germ_eq_zero w he
  rw [mul_sub, map_sub, map_sub, sub_eq_zero] at h
  rw [h, Finset.mul_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm, map_smul, LinearMap.map_smul_of_tower]
  exact P.smul_of_tower_mem _ (hz i)

theorem observed_upper [DecidableEq ι] (hD : 0 < D)
    (hx : generators F x ≤ (growth H).restrictScalars F)
    (J L : ℕ) (hJ : k * H + w ≤ J) (hL : k + J ≤ L * D) :
    finrank F (observed F R x w k m) ≤ Fintype.card (Powers ι L) * boxRank R x D m := by
  classical
  obtain ⟨T⟩ := can_trim (fun p : Powers ι D × R.I m => mixed R x p)
  rw [show boxRank R x D m = Fintype.card T.I from T.card.symm]
  let z : Powers ι L × T.I → Sample w := fun p =>
    sample w (complexify (powerProduct x _ p.1 ^ D * mixed R x (T.idx p.2)))
  let P := Submodule.span F (Set.range z)
  have hP : Module.Finite F P := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hle : observed F R x w k m ≤ P := by
    refine (truncate_level R.span_growth hx hJ).trans ?_
    have hpow := (pow_le_pow_right' (one_le_generators (F := F) (x := x)) hL).trans pow_le_boxSpan
    refine (Submodule.map_mono (mul_le_mul' hpow le_rfl)).trans ?_
    rw [Submodule.map_le_iff_le_comap, boxSpan, ResidueFamily.span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
    obtain ⟨a, r, hr⟩ := split_monomial x hD L b
    change sample w (complexify (powerProduct x _ b) * complexify (R.v m c)) ∈ P
    rw [← map_mul, hr, mul_assoc]
    have hm : atScale (mixed R x (r, c)) ∈ Submodule.span ℚ
        (Set.range fun j => atScale (mixed R x (T.idx j))) := by
      rw [show Submodule.span ℚ (Set.range fun j => atScale (mixed R x (T.idx j))) = _ from T.span]
      exact Submodule.subset_span (Set.mem_range_self (r, c))
    exact translate_span (z := fun j => mixed R x (T.idx j)) _ hm P
      (fun j => Submodule.subset_span (Set.mem_range_self (a, j)))
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card z).trans_eq
    (Fintype.card_prod ..))

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
