module

public import TruthMines.Results.FourierCritical.Choice

/-!
# Keep every target layer away from a given source layer
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp

variable {d N : ℕ} [NeZero d] {p q E t : ℝ} {U : ℕ → Pair d}

def targetSet (U : ℕ → Pair d) (N : ℕ) : Set (Space d) :=
  {y | y = 0 ∨ ∃ j < N, y ∈ (move j (U j).r).region}

lemma zero_target (U : ℕ → Pair d) (N : ℕ) : (0:Space d) ∈ targetSet U N := Or.inl rfl

lemma target_full (U : ℕ → Pair d) (N : ℕ) :
    ∀ᵐ y ∂blend (fun i => (U i).r) q t N, y ∈ targetSet U N := by
  refine diracMixture_ae (ae_layers _ (zero_target U N) ?_) (zero_target U N)
  intro j hj
  filter_upwards [(move j (U j).r).full] with y hy using Or.inr ⟨j,hj,hy⟩

lemma away_of_placed {r : ℕ → ℝ} {c : ℝ}
    (placed : ∀ i < N, Placed (U i) (c * r i)) {i : ℕ} (hi : i < N)
    (hs : c * (radius i * r i) ≤ radius i) {x : Space d}
    (hx : x ∈ (move i (U i).l).region) :
    c * (radius i * r i) ≤ infDist x (targetSet U N) := by
  have ha := annulus (placed i hi).left hx
  refine (le_infDist ⟨0,zero_target U N⟩).mpr ?_
  rintro y (rfl|⟨j,hj,hy⟩)
  · rw [dist_zero_right]
    linarith [ha.1,radius_pos' i]
  have hb := annulus (placed j hj).right hy
  have hc := abs_norm_sub_norm_le x y
  rw [← dist_eq_norm] at hc
  rcases lt_trichotomy i j with hij|hij|hij
  · linarith [(abs_le.mp hc).1,ha.2,hb.1,radius_sep hij,radius_pos' i]
  · subst j
    obtain ⟨x,hxx,rfl⟩ := moved hx
    obtain ⟨y,hyy,rfl⟩ := moved hy
    rw [shift,shift,dist_smul₀,Real.norm_of_nonneg (radius_pos' i).le,dist_add_right,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((placed i hi).apart x hxx y hyy) (radius_pos' i).le
  linarith [(abs_le.mp hc).2,ha.1,hb.2,radius_sep hij]

lemma Pattern.away {r : ℕ → ℝ} (h : Pattern U p r N) {i : ℕ} (hi : i < N) {x : Space d} (hx : x ∈ (move i (U i).l).region) :
    Sharp.spacing d ⌈p⌉₊ * (radius i * r i) ≤ infDist x (targetSet U N) :=
  away_of_placed h.placed hi (h.separation_le hi) hx

lemma source_bound {s A c : ℝ} {P : ℕ → ℝ}
    (hl : Bounded (fun i => (U i).l) N) (hq : 0 < q)
    (hc' : 0 < c) (hp : ∀ i, 0 < P i)
    (away : ∀ {i}, i < N → ∀ {x : Space d}, x ∈ (move i (U i).l).region →
      c * P i ≤ infDist x (targetSet U N))
    (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    (hm : ∀ i < N, A ≤ mass q i * P i ^ s) :
    (t * N) * (c ^ s * A) ≤
      ∫ x, infDist x (targetSet U N) ^ s ∂blend (fun i => (U i).l) q t N := by
  have hc : Continuous (fun x => infDist x (targetSet U N) ^ s) :=
    (Real.continuous_rpow_const hs.le).comp (continuous_infDist_pt _)
  rw [blend_integral hl hq ht.1 hc
    (by rw [infDist_zero_of_mem (zero_target U N),Real.zero_rpow hs.ne']),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.1
  calc
    _ = ∑ _i ∈ Finset.range N, c ^ s * A := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hh := moved_inside i (hl i hi')
      refine (mul_le_mul_of_nonneg_left (hm i hi')
        (Real.rpow_nonneg hc'.le _)).trans ?_
      rw [mul_left_comm,← Real.mul_rpow hc'.le (hp i).le]
      refine mul_le_mul_of_nonneg_left ?_ (mass_pos_of_pos hq _).le
      refine le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const
        ((c * P i)^s)) (hh.int hc) ?_)
      · simp
      filter_upwards [(move i (U i).l).full] with x hx using
        Real.rpow_le_rpow (mul_nonneg hc'.le (hp i).le)
          (away hi' hx) hs.le

namespace Packed

variable (h : Packed U p q E N)

include h

lemma away {i : ℕ} (hi : i < N) {x : Space d} (hx : x ∈ (move i (U i).l).region) :
    Sharp.spacing d ⌈p⌉₊ * physical p (loss d) q E i ≤ infDist x (targetSet U N) :=
  h.pattern.away hi hx

lemma source_lower {s A : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    (hm : ∀ i < N, A ≤ mass q i * physical p (loss d) q E i ^ s) :
    (t * N) * (Sharp.spacing d ⌈p⌉₊ ^ s * A) ≤
      ∫ x, infDist x (targetSet U N) ^ s ∂blend (fun i => (U i).l) q t N :=
  source_bound h.left h.q_pos (Sharp.spacing_pos ..) h.physical_pos
    (fun hi _ hx => h.away hi hx) ht hs hm

end Packed

end Examples

end TruthMines.FourierCritical
