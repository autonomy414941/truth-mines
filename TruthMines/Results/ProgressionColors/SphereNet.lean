/-
Adapted from Danil Pokulevskii, E160Upper/SphereNet.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Small nets on the real Euclidean unit sphere

Disjoint closed balls about any 1/100-separated set fit inside the
concentric ball of radius 201/200. Maximality gives the net.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors.Mixing

open MeasureTheory Metric Finset


variable {D : ℕ}

private theorem volume_bound (s : Finset (EuclideanSpace ℝ (Fin D)))
    (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hd : (s : Set (EuclideanSpace ℝ (Fin D))).PairwiseDisjoint (fun x => closedBall x (1/200))) :
    s.card ≤ 201^D := by
  let : MeasurableSpace (EuclideanSpace ℝ (Fin D)) := borel _
  let : BorelSpace (EuclideanSpace ℝ (Fin D)) := ⟨rfl⟩
  let μ : Measure (EuclideanSpace ℝ (Fin D)) := Measure.addHaar
  have hp : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hu : (⋃ x ∈ s, closedBall x (1/200)) ⊆ closedBall 0 (201/200) := by
    refine Set.iUnion₂_subset fun x hx => closedBall_subset_closedBall' ?_
    rw [dist_zero_right,hs x hx]
    norm_num
  have h := measureReal_mono (μ := μ) hu measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => isClosed_closedBall.measurableSet)
      (fun _ _ => measure_closedBall_lt_top.ne),
    Measure.addHaar_real_closedBall μ _ (by norm_num)] at h
  simp_rw [Measure.addHaar_real_closedBall μ _ (by norm_num : (0:ℝ) ≤ 1/200),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at h
  rw [show (201/200:ℝ) = 201 * (1/200) by norm_num, mul_pow, mul_assoc] at h
  exact_mod_cast (le_of_mul_le_mul_right h (by positivity))


private theorem net_l2 (D : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin D)), S.card ≤ 201^D ∧
      (∀ v ∈ S, ‖v‖ = 1) ∧ ∀ x : EuclideanSpace ℝ (Fin D), ‖x‖ = 1 →
        ∃ v ∈ S, dist x v ≤ 1/100 := by
  classical
  let P (n : ℕ) : Prop := ∃ s : Finset (EuclideanSpace ℝ (Fin D)), s.card = n ∧
    (∀ x ∈ s, ‖x‖ = 1) ∧ (s : Set (EuclideanSpace ℝ (Fin D))).PairwiseDisjoint (fun x => closedBall x (1/200))
  have p0 : P 0 := ⟨∅,rfl,by simp,by rw [coe_empty]; exact Set.pairwiseDisjoint_empty⟩
  obtain ⟨S,hc,hs,hd⟩ := Nat.findGreatest_spec (Nat.zero_le (201^D)) p0
  refine ⟨S,volume_bound S hs hd,hs,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ S := by
    intro hxs
    have := h x hxs
    rw [dist_self] at this
    norm_num at this
  have hs' : ∀ z ∈ insert x S, ‖z‖ = 1 := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · exact hs z hz
  have hd' : ((insert x S : Finset _) : Set (EuclideanSpace ℝ (Fin D))).PairwiseDisjoint
      (fun z => closedBall z (1/200)) := by
    rw [coe_insert]
    exact hd.insert fun z hz _ => closedBall_disjoint_closedBall (by linarith [h z hz])
  have hlt : Nat.findGreatest P (201^D) < (insert x S).card := by
    rw [card_insert_of_notMem hn, hc]
    exact Nat.lt_succ_self _
  exact Nat.findGreatest_is_greatest hlt (volume_bound _ hs' hd') ⟨_,rfl,hs',hd'⟩


/-- A Euclidean 1/100-net, written using ordinary coordinate arrays. The
centres are themselves unit vectors, including the vacuous case D = 0. -/
theorem sphere_net (D : ℕ) :
    ∃ S : Finset (Fin D → ℝ), S.card ≤ 201^D ∧
      (∀ v ∈ S, ∑ i, v i^2 = 1) ∧
      ∀ x : Fin D → ℝ, (∑ i, x i^2) = 1 →
        ∃ v ∈ S, ∑ i, (x i - v i)^2 ≤ (1/100:ℝ)^2 := by
  classical
  obtain ⟨S,hc,hs,hn⟩ := net_l2 D
  refine ⟨S.image (fun z => z.ofLp),card_image_le.trans hc,?_,?_⟩
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [← EuclideanSpace.real_norm_sq_eq,hs z hz,one_pow]
  · intro x hx
    let y : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
    have hy : ‖y‖ = 1 := (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp (by
      rw [EuclideanSpace.real_norm_sq_eq,one_pow]
      exact hx)
    obtain ⟨v,hv,hd⟩ := hn y hy
    refine ⟨v.ofLp,mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    have he := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/100)).mpr hd
    rw [EuclideanSpace.dist_sq_eq] at he
    simpa only [Real.dist_eq,sq_abs,y,WithLp.ofLp_toLp] using he

end TruthMines.Results.ProgressionColors.Mixing
