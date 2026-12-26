module

public import TruthMines.Results.WilsonSlabOverlap.Many
public import TruthMines.Results.WilsonSlabOverlap.WeakPair

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

abbrev Tests (N : ℕ) := Fin N × Bool

variable {n M N : ℕ} [NeZero n]

def directionEvent (X : Field n → Tests N → ℍ) (a : ℝ) : Set (Field n) :=
  frequent fun j : Fin N => {U | weakPair a (X U (j,true)) (X U (j,false))}

theorem direction_measurable {X : Field n → Tests N → ℍ} (hX : Continuous X) (a : ℝ) :
    MeasurableSet (directionEvent X a) :=
  frequent_meas fun j => (weak_open ((continuous_apply (j,true)).comp hX)
    ((continuous_apply (j,false)).comp hX) a).measurableSet

/-- A pair can fail in either order, according as its first or second member is shorter. -/
private theorem union_peel {Y Z B : Set (Field n)} {S : Finset (Edge n)} {r b : ℝ}
    (hy : Peels b r S Y) (hz : Peels b r S Z) (h : B ⊆ Y ∪ Z) :
    Peels b (2*r) S B := by
  intro A ha hb
  have hu : A ∩ B ⊆ (A ∩ Y) ∪ (A ∩ Z) :=
    fun _ he => (h he.2).imp (fun y => ⟨he.1,y⟩) (fun z => ⟨he.1,z⟩)
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hy A ha hb,hz A ha hb]

theorem direction_bound [NeZero N] (hn : 2 ≤ n) (hM : 0 < M)
    {t : ℝ} (ht : 1 ≤ t) {X : Field n → Tests N → ℍ}
    (hx : Continuous X) (hi : ∀ W i, (X W i).re = 0) (e : Tests N → Edge n)
    (h : ∀ j s U, ∃ p r : G, ∀ W, Off {e (j,s)} W U →
      X W (j,s) = (quat (p * W (e (j,s)) * r)).im ∧ X W (j,!s) = X U (j,!s)) :
    Peels (t^2) (24 * Real.exp 6 / M) (Finset.univ.image e) (directionEvent X (level M / t)) := by
  let r := 6 * Real.exp 6 / M
  rw [show 24 * Real.exp 6 / M = 2*(2*r) by unfold r; ring]
  have hc (i) : Continuous (fun W => X W i) := (continuous_apply i).comp hx
  have hs (j : Fin N) (s : Bool) :
      Peels (t^2) r (Finset.univ.image e)
        {W | weakSide (level M / t) (X W (j,s)) (X W (j,!s))} :=
    (weak_peels hn hM ht (e (j,s)) (hc _) (hc _) (fun W => hi W _) (h j s)).enlarge
      (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine frequent_peels (B:=fun j : Fin N =>
    {U | weakPair (level M / t) (X U (j,true)) (X U (j,false))})
    (fun j => (weak_open (hc _) (hc _) _).measurableSet) fun j => ?_
  exact union_peel (hs j true) (hs j false) (fun _ he => weak_or he)

omit [NeZero n] in
theorem direction_floor {X : Field n → Tests N → ℍ} {a : ℝ} {U : Field n}
    (h : U ∉ directionEvent X a) {w : ℍ} (hw : w.re = 0) (hn : ‖w‖ = 1) :
    (N : ℝ) / 2 * a ^ 2 ≤ ∑ i, ‖bracket w (X U i)‖ ^ 2 := by
  let B := fun j : Fin N => {V : Field n | weakPair a (X V (j,true)) (X V (j,false))}
  have hb : ¬ ((Fintype.card (Fin N) : ℝ) / 2 ≤ ∑ j, vote (B j) U) := h
  rw [Fintype.card_fin] at hb
  have hf (j : Fin N) :
      (1 - vote (B j) U) * a ^ 2 ≤ ∑ s : Bool, ‖bracket w (X U (j,s))‖ ^ 2 := by
    by_cases h' : U ∈ B j
    · rw [vote_of_mem h',sub_self,zero_mul]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [vote_of_notMem h',sub_zero,one_mul,Fintype.sum_bool]
      exact le_of_not_gt fun hh => h' ⟨w,hw,hn,hh⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hf j)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end TruthMines.Results.WilsonSlabOverlap
