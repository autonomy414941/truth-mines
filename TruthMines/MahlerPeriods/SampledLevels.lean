module

public import TruthMines.MahlerPeriods.BoxRank

/-!
# Dimensions of sampled levels

Choose a rational basis of the germs represented by one mixed box. The size of
this basis is the correct scale for *both* dimension bounds, even if the
coordinates satisfy arbitrary polynomial relations along the ultrafilter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Module Core.NumberTheory.Transcendence

variable {F : IntermediateField ℚ ℂ}

variable [Sampling] {ι κ τ : Type} [Fintype κ] {B : Finset Radix}
    {x : ι → ℕ → ℚ} {f : κ → Positions} {w H : ℝ} {D k m l : ℕ}

def observed (F : IntermediateField ℚ ℂ) (B : Finset Radix) (x : ι → ℕ → ℚ) (f : κ → Positions) (w : ℝ)
    (k m : ℕ) : Submodule F (Sample w) :=
  (level F x k * residueSpan F B f m).map ((sample w).restrictScalars F)

variable [Fintype ι]

theorem observed_finite (hx : generators F x ≤ (growth H).restrictScalars F)
    (B : Finset Radix) (f : κ → Positions) (w : ℝ) (k m : ℕ) :
    Module.Finite F (observed F B x f w k m) := by
  classical
  obtain ⟨J, hJ⟩ := exists_nat_ge (k * H + w)
  have he : observed F B x f w k m ≤
      (boxSpan F x (k + J) * residueSpan F B f m).map ((sample w).restrictScalars F) :=
    (truncate_level residueSpan_growth hx hJ).trans
      (Submodule.map_mono (mul_le_mul' pow_le_boxSpan le_rfl))
  have : Module.Finite F (boxSpan F x (k + J) * residueSpan F B f m) := by
    rw [boxSpan, residueSpan, Submodule.span_mul_span]
    exact Module.Finite.span_of_finite _ ((Set.finite_range _).mul (Set.finite_range _))
  exact Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem observed_lower {L : Type} [Field L] [Algebra L ℂ]
    (hsub : ProductBound L) (hH : 0 < H)
    (hD : 0 < D) (hw : 3 * (D * H + ∑ b ∈ B, b.cost) ≤ w)
    (hk : Fintype.card ι * D ≤ k) (hm : m ≤ l)
    (hb : ∀ d : ℕ, HeightBound (fun a : Box ι d => monomial x a) (d * H))
    (hf : Module.Finite L (Submodule.span L (observed F B x f w k l : Set (Sample w)))) :
    boxRank B x f D m ≤ 2 * finrank L
      (Submodule.span L (observed F B x f w k l : Set (Sample w))) := by
  classical
  obtain ⟨σ, e, he, hg, hi⟩ := exists_linearIndependent' ℚ
    (fun p : Box ι D × Box κ m => germ (mixed B x f p))
  let _ := Fintype.ofInjective e he
  rw [boxRank, ← hg, finrank_span_eq_card hi]
  let z := fun j => sample w (complexify (mixed B x f (e j)))
  have ht : Set.range z ⊆ (observed F B x f w k l : Set (Sample w)) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨_, Submodule.mul_mem_mul
      (level_mono hk (pow_le_level (boxSpan_le_pow (mem_boxSpan x (e j).1))))
      (residueSpan_mono hm (mem_residueSpan B f (e j).2)), ?_⟩
    simp only [LinearMap.restrictScalars_apply, z, mixed, map_mul]
  have hp := add_pos_of_pos_of_nonneg (show 0 < D * H by positivity) (cost_nonneg B)
  exact (sample_rank hsub hp hw ((height_mixed (hb D)).comp e) hi).trans
    (Nat.mul_le_mul_left 2 (Submodule.finrank_mono (Submodule.span_mono ht)))

omit [Fintype ι] [Fintype κ] in
private theorem translate_span [Fintype τ] (v : ℕ → ℚ) {y : ℕ → ℚ} {z : τ → ℕ → ℚ}
    (hy : germ y ∈ Submodule.span ℚ (Set.range (germ ∘ z)))
    (P : Submodule F (Sample w))
    (hz : ∀ i, sample w (complexify (v * z i)) ∈ P) :
    sample w (complexify (v * y)) ∈ P := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have he : germ (v * (y - ∑ i, c i • z i)) = 0 := by
    simp only [map_mul, map_sub, map_sum, germ_smul]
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
    finrank F (observed F B x f w k m) ≤ Fintype.card (Box ι L) * boxRank B x f D m := by
  classical
  obtain ⟨σ, e, he, hg, hi⟩ := exists_linearIndependent' ℚ
    (fun p : Box ι D × Box κ m => germ (mixed B x f p))
  let _ := Fintype.ofInjective e he
  rw [boxRank, ← hg, finrank_span_eq_card hi]
  let z : Box ι L × σ → Sample w := fun p =>
    sample w (complexify (monomial x p.1 ^ D * mixed B x f (e p.2)))
  let P := Submodule.span F (Set.range z)
  have hP : Module.Finite F P := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hle : observed F B x f w k m ≤ P := by
    refine (truncate_level residueSpan_growth hx hJ).trans ?_
    have hpow := (pow_le_pow_right' (one_le_generators (F := F) (x := x)) hL).trans pow_le_boxSpan
    refine (Submodule.map_mono (mul_le_mul' hpow le_rfl)).trans ?_
    rw [Submodule.map_le_iff_le_comap, boxSpan, residueSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
    obtain ⟨a, r, hr⟩ := split_monomial x hD L b
    change sample w (complexify (monomial x b) * complexify (residue B (total f c))) ∈ P
    rw [← map_mul, hr, mul_assoc]
    have hm : germ (mixed B x f (r, c)) ∈ Submodule.span ℚ
        (Set.range fun j => germ (mixed B x f (e j))) := by
      rw [show Submodule.span ℚ (Set.range fun j => germ (mixed B x f (e j))) = _ from hg]
      exact Submodule.subset_span (Set.mem_range_self (r, c))
    exact translate_span (z := fun j => mixed B x f (e j)) _ hm P
      (fun j => Submodule.subset_span (Set.mem_range_self (a, j)))
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card z).trans_eq
    (Fintype.card_prod ..))

end TruthMines.MahlerPeriods
