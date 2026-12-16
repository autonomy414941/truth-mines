module

public import TruthMines.HardSquareMixing.Gibbs
public import TruthMines.HardSquareMixing.SpatialMixing

/-!
# Uniqueness from the two finite certificates

The low activity grid controls even nonconstant fields. The shell checks use
homogeneity. Both imply uniqueness of the full family of Gibbs marginals.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing
noncomputable section

open Filter Topology Real

variable {ι : Type} {a : Site → ℝ} {g : Geometry ι} {A U α : ℝ}

lemma average_occupied (ha : 0 ≤ a) (V : Region) (v : Site) :
    average a V (occupied v) = marginal a V v := by
  have e : (configurations V).filter (fun I => v ∉ I) = configurations (V.erase v) := by
    ext I
    rw [Finset.mem_filter,mem_configurations,mem_configurations,Finset.subset_erase]
    tauto
  have z : partition a (V.erase v) = partition a V - mass a V (occupied v) := by
    unfold partition mass
    rw [← e,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro I _
    by_cases h : v ∈ I <;> simp [occupied,h]
  rw [average,marginal,z,sub_div,div_self (partition_pos ha V).ne',sub_sub_cancel]

lemma agree_large (a : Site → ℝ) (v : Site) (n : ℕ) :
    ∃ K : Region, ∀ V W, K ⊆ V → K ⊆ W → Agree a a v n V W := by
  let K := Finset.Icc (v.1-n) (v.1+n) ×ˢ Finset.Icc (v.2-n) (v.2+n)
  refine ⟨K,?_⟩
  intro V W hv hw z hz
  have hk : z ∈ K := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),
    Finset.mem_Icc.mpr (by omega)⟩
  exact ⟨rfl,iff_of_true (hv hk) (hw hk)⟩

lemma Grid.phases (G : Grid g A U α) (hα : α ∈ Set.Ico 0 1)
    (ha : 0 ≤ a) (ha' : ∀ z, a z ≤ A) (v : Site) :
    phase a true (occupied v) = phase a false (occupied v) := by
  have h (n : ℕ) : |phase a true (occupied v) - phase a false (occupied v)| ≤
      log (1+A) * α^n * U := by
    obtain ⟨K,hK⟩ := agree_large a v n
    apply le_of_tendsto ((((reads_occupied v).limit ha true).sub tendsto_const_nhds).abs)
    refine toward_iff.mpr ⟨K,fun V hv _ => ?_⟩
    apply le_of_tendsto ((tendsto_const_nhds.sub ((reads_occupied v).limit ha false)).abs)
    refine toward_iff.mpr ⟨K,fun W hw _ => ?_⟩
    rw [average_occupied ha,average_occupied ha]
    exact G.spatial_mixing hα ha ha' ha ha' (hK W V hw hv)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hα.1 hα.2).const_mul
    (log (1+A))).mul_const U
  have hz := ge_of_tendsto ht (Eventually.of_forall h)
  simpa only [mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] using hz

/-- The hypotheses are the objects checked by the grid and shell replays.
The conclusion includes existence and compares arbitrary Gibbs laws. -/
theorem square_lattice_uniqueness
    (G : Grid g (11/4) (10^8) (4999/5000))
    (bands : ∀ t : ℝ, 11/4 < t → t ≤ 72/25 → ∃ U B f, ShellTest t U B f)
    (t : ℝ) (ht : 0 < t) (hmax : t ≤ 72/25) :
    ∃! P : Law, Gibbs (uniform t) P := by
  have ha := uniform_nonneg ht.le
  apply unique_of_convergence ha
  intro K F hF
  rcases le_or_gt t (11/4) with h|h
  · have hα : (4999/5000 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
    exact local_convergence ha (G.phases hα ha (fun _ => h)) hF
  obtain ⟨U,B,f,test⟩ := bands t h hmax
  exact test.convergence ht.le hF

end
end TruthMines.HardSquareMixing
