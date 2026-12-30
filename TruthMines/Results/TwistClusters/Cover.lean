module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Envelope

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A rightward covering at the scale of the cluster -/

open Metric

variable {ι : Type*} {S : Finset ι} {t L M κ D r a c : ℝ} {g : ι → ℂ → ℂ}

def Far (f : ℂ → ℂ) (a t r : ℝ) : Prop :=
  ∃ z : ℂ, f z = 0 ∧ a ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-t| ≤ r

def fee (κ c : ℝ) := 4 / (1 - Real.exp (-2*κ*c))

theorem fee_pos (hκ : 0 < κ) (hc : 0 < c) : 0 < fee κ c :=
  div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))

theorem coords {z : ℂ} {a t R : ℝ} (hz : dist z (line a t) ≤ R) :
    |z.re - a| ≤ R ∧ |z.im - t| ≤ R := by
  rw [dist_eq_norm] at hz
  simpa only [sub_re,sub_im,line_re,line_im] using
    And.intro ((abs_re_le_norm _).trans hz) ((abs_im_le_norm _).trans hz)

theorem within {z : ℂ} {a t R : ℝ} (hz : |z.re-a| + |z.im-t| ≤ R) :
    dist z (line a t) ≤ R := by
  rw [dist_eq_norm]
  exact (norm_le_abs_re_add_abs_im _).trans (by simpa using hz)

def splitCost (M κ L a r : ℝ) := M^2 * Real.exp (-2*κ*(a-4*r-1/2)*L)

private theorem slab (e : Envelope g S t L M κ D)
    (hr : 0 < r) (hr' : r ≤ 1/64) (ha : 1/2 + 4*r ≤ a) (ha' : a ≤ 1)
    (hz : ∀ i ∈ S, ∃ z : ℂ, g i z = 0 ∧ a ≤ z.re ∧ z.re ≤ a+r ∧ |z.im-t| ≤ r) :
    (S.card : ℝ) ≤ 4 * splitCost M κ L a r := by
  let B := M * Real.exp (-κ*(a-4*r-1/2)*L)
  have hi (z : ℂ) (h : z ∈ sphere (line a t) (2*(2*r))) : size S g z ≤ B := by
    obtain ⟨h₁,h₂⟩ := coords (mem_sphere.mp h).le
    rw [abs_le] at h₁
    refine (e.right z (by linarith) (by linarith) (by linarith)).trans ?_
    apply mul_le_mul_of_nonneg_left _ e.level.le
    apply Real.exp_le_exp.mpr
    have hk := e.rate
    have hl := e.scale
    apply mul_le_mul_of_nonneg_right _ hl.le
    nlinarith
  have hh := Envelope.disk_count e.diff (by positivity) (by norm_num : (0:ℝ)<1) hi
    (fun i h => by
      obtain ⟨z,hz,h₁,h₂,h₃⟩ := hz i h
      exact ⟨z,within (by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith),by simp [hz]⟩)
  refine hh.trans_eq ?_
  unfold B splitCost
  rw [div_one,mul_pow,mul_pow,← Real.exp_nat_mul]
  push_cast
  ring_nf

private theorem next_slab (e : Envelope g S t L M κ D)
    (hc : 0 < c) (h : c ≤ r*L) (a : ℝ) :
    4 * splitCost M κ L a r + fee κ c * splitCost M κ L (a+r) r ≤
    fee κ c * splitCost M κ L a r := by
  have hk := e.rate
  have hp : Real.exp (-2*κ*c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hfee : fee κ c * (1-Real.exp (-2*κ*c)) = 4 :=
    div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
  have step : splitCost M κ L (a+r) r ≤ Real.exp (-2*κ*c) * splitCost M κ L a r := by
    unfold splitCost
    rw [mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h hk.le]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left step (fee_pos hk hc).le)).trans_eq ?_
  linear_combination -splitCost M κ L a r * hfee

theorem Envelope.cover (e : Envelope g S t L M κ D)
    (hr : 0 < r) (hr' : r ≤ 1/64) (hc : 0 < c) (h : c ≤ r*L)
    (ha : 1/2 + 4*r ≤ a) (hz : ∀ i ∈ S, Far (g i) a t r) :
    (S.card : ℝ) ≤ fee κ c * splitCost M κ L a r := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-a)/r)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing a S with
  | zero =>
    have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      obtain ⟨_,_,h₁,h₂,_⟩ := hz i hi
      push_cast at hn
      linarith)
    have := fee_pos e.rate hc
    rw [hs,card_empty,Nat.cast_zero]
    unfold splitCost
    positivity
  | succ n ih =>
    by_cases ha' : 1 < a
    · have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
        obtain ⟨_,_,h₁,h₂,_⟩ := hz i hi
        linarith)
      have := fee_pos e.rate hc
      rw [hs,card_empty,Nat.cast_zero]
      unfold splitCost
      positivity
    let P := fun i => Far (g i) (a+r) t r
    have he : (S.card:ℝ) = ((S.filter (fun i => ¬ P i)).card:ℝ) + (S.filter P).card := by
      rw [add_comm,← Nat.cast_add,card_filter_add_card_filter_not]
    rw [he]
    refine le_trans (add_le_add ?_ ?_) (next_slab e hc h a)
    · refine slab (e.restrict (filter_subset _ _)) hr hr' ha (le_of_not_gt ha') ?_
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      obtain ⟨z,hz,hl,hr,ht⟩ := hz i hi
      exact ⟨z,hz,hl,le_of_not_gt (fun h => hp ⟨z,hz,h.le,hr,ht⟩),ht⟩
    refine ih (e.restrict (filter_subset _ _)) (by linarith)
      (fun _ hi => (mem_filter.mp hi).2) ?_
    push_cast at hn
    linarith

end TruthMines.Results.TwistClusters
