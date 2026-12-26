module

public import TruthMines.Results.WilsonSlabOverlap.SlabGraph
public import TruthMines.Core.MeasureTheory.GaugeTheory.DobrushinComparison

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set
open scoped Quaternion
variable {n : ℕ} [NeZero n]

open Classical in
def touching (e : Edge n) : Finset (Face n) := Finset.univ.filter (touches e)

@[simp] theorem mem_touching {e : Edge n} {p : Face n} :
    p ∈ touching e ↔ touches e p := by simp [touching]

def term (U W : Field n) (p : Face n) : ℝ :=
  (quat (plaquetteHolonomy (refresh U W) p)).re

def localLog (b : ℝ) (U : Field n) (e : Edge n) (W : Field n) : ℝ :=
  b * ∑ p ∈ touching e, term U W p

theorem continuous_log (b : ℝ) (U : Field n) (e : Edge n) : Continuous (localLog b U e) := by
  have h : Continuous (fun W => refresh U W) := by
    refine continuous_pi fun f => ?_
    simp only [refresh]
    split
    · exact continuous_apply _
    · exact continuous_const
  exact continuous_const.mul (continuous_finsetSum _ fun p _ =>
    Quaternion.continuous_re.comp (continuous_quat.comp ((continuous_plaquetteHolonomy p).comp h)))

theorem touching_subset (e j : Edge n) (hne : j ≠ e) :
    touching e ∩ touching j ⊆
      (Finset.univ.filter fun k => neighbor e k = j).image (portFace e) := by
  intro p hp
  rw [Finset.mem_inter, mem_touching, mem_touching] at hp
  obtain ⟨k,hk,h⟩ := touch_port hp.1
  refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hk⟩
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hp.2.2.2 with h₃ | h₃ <;> grind

omit [NeZero n] in
theorem term_bdd (U W V : Field n) (p : Face n) :
    |term U W p - term U V p| ≤ 2 := by
  have h (T : Field n) : |term U T p| ≤ 1 :=
    (abs_re_le _).trans_eq (quat_norm _)
  exact (abs_sub _ _).trans ((add_le_add (h W) (h V)).trans (by norm_num))

theorem interaction {b : ℝ} (hb : 0 ≤ b) (U : Field n) :
    FiniteRangeInteraction (localLog b U) neighbor b := by
  refine ⟨continuous_log b U,hb,?_,?_⟩
  · intro e W V he
    refine congrArg (b * ·) (Finset.sum_congr rfl fun p hp => ?_)
    have ht := mem_touching.mp hp
    obtain ⟨k,hk,h⟩ := touch_port ht
    have h₁ := he e (Set.mem_insert _ _)
    have h₂ := he (neighbor e k) (Set.mem_insert_of_mem _ ⟨k,rfl⟩)
    refine congrArg (fun g => (quat g).re) (touch_congr U W V p fun j hj => ?_)
    rcases h with ⟨hl,hh⟩|⟨hl,hh⟩ <;> rcases hj.2.2 with rfl|rfl <;> grind
  · intro e j W t hne
    let V := Function.update W j t
    let F (p : Face n) := term U V p - term U W p
    have hz (p : Face n) (hp : p ∉ touching j) : F p = 0 := by
      apply sub_eq_zero.mpr
      refine congrArg (fun g => (quat g).re) (touch_congr U V W p fun k hk => ?_)
      exact Function.update_of_ne (by rintro rfl; exact hp (mem_touching.mpr hk)) _ _
    have hsub : ∑ p ∈ touching e, F p = ∑ p ∈ touching e ∩ touching j, F p := by
      refine (Finset.sum_subset Finset.inter_subset_left fun p hp hn => hz p ?_).symm
      exact fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)
    have hc := (Finset.card_le_card (touching_subset e j hne)).trans Finset.card_image_le
    have hc' : ((touching e ∩ touching j).card : ℝ) ≤
        (Finset.univ.filter fun k => neighbor e k = j).card := by exact_mod_cast hc
    rw [localLog,localLog,← mul_sub,← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hb]
    change b * |∑ p ∈ touching e, F p| ≤ _
    rw [hsub]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hb) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun p _ => term_bdd U V W p)) hb) ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc' hb]

end TruthMines.Results.WilsonSlabOverlap
