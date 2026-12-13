import TruthMines.SquarefulTriples.IntegralGap

/-!
# A lower bound for variation away from the axes
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

variable {B X σ ε : ℝ}

open scoped Classical in
def offError (σ B : ℝ) (f : Form) := if f.OffAxis then error σ B f else 0

lemma offError_nonneg (σ B : ℝ) (f : Form) : 0 ≤ offError σ B f := by
  unfold offError
  split
  · exact error_nonneg _ _ _
  · exact le_rfl

theorem off_upper (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → Summable (offError σ B) ∧
      (∑' f, offError σ B f) ≤ C * B^(1/3+σ/3+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := off_axis_variation hσ hs hε
  refine ⟨C,hC,?_⟩
  intro B hB
  have hh (S : Finset Form) : ∑ f ∈ S, offError σ B f ≤ C * B^(1/3+σ/3+ε) := by
    simp only [offError,← sum_filter]
    exact h B hB _ (fun _ hf => (mem_filter.mp hf).2)
  exact ⟨summable_of_sum_le (offError_nonneg σ B) hh,
    Real.tsum_le_of_sum_le (offError_nonneg σ B) hh⟩

namespace Rectangles

lemma from_boxes (hσ : 0 ≤ σ) (hs : σ < 1/2) (hX : 1 ≤ X) (j : Colour) :
    (#(boxes colour (Gap.block X) (Gap.block (2*X)) j) : ℝ) *
      ((X^4)^σ * (1/(262144*π))) ≤ ∑' f, offError σ (X^12) f := by
  classical
  obtain ⟨_,_,hh⟩ := off_upper hσ hs one_pos
  have he := (hh (X^12) (one_le_pow₀ hX)).1
  let S := boxes colour (Gap.block X) (Gap.block (2*X)) j
  let tag (b : Box) := if h : b ∈ S then (prime_box h).form else Gap.tag 1
  have ht (b : Box) (hb : b ∈ S) : tag b = (prime_box hb).form := by
    simp only [tag,dite_eq_left hb]
  have hi : Set.InjOn tag S := by
    intro b hb a ha h
    rw [ht b hb,ht a ha] at h
    exact (prime_box hb).inj (prime_box ha) h
  refine le_trans ?_ (he.sum_le_tsum (S.image tag) (fun f _ => offError_nonneg _ _ _))
  change (#S : ℝ) * _ ≤ _
  rw [sum_image hi,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  rw [ht b hb,offError,ite_eq_left (prime_box hb).off]
  obtain ⟨⟨hu,hv⟩,hm⟩ := (mem_boxes _ _ _).mp hb
  exact (prime_box hb).error_lower (zero_lt_one.trans_le hX) hσ hu hv hm

lemma large_blocks :
    ∀ᶠ X : ℝ in atTop, 2097152 ≤ X/log X ∧ X/log X ≤ (#(Gap.block X):ℝ) ∧
      X/log X ≤ (#(Gap.block (2*X)):ℝ) := by
  have ht : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 2,Gap.many_primes,ht.eventually Gap.many_primes,
    he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2097152 by norm_num))] with X hx h h' hu
  have hx' : 0 < X := by linarith
  have hl := log_pos (show 1 < X by linarith)
  change log X / X^(1:ℝ) < 1/2097152 at hu
  rw [rpow_one,div_lt_div_iff₀ hx' (by norm_num)] at hu
  refine ⟨(le_div_iff₀ hl).mpr (by linarith),h,le_trans ?_ h'⟩
  have hg := log_pos (show 1 < 2*X by linarith)
  rw [div_le_div_iff₀ hl hg,log_mul (by norm_num) hx'.ne']
  have := Real.log_le_log (by norm_num) hx.le
  nlinarith

end Rectangles

end SquarefulTriples
