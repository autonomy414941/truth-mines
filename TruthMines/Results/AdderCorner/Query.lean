module

public import TruthMines.Results.AdderCorner.Scalar
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Updating the distribution after a noisy query

If a bit takes value z with probability t, give that event a likelihood
ratio 2−t and its complement a likelihood ratio 1−t. The two updated
laws average to the prior. Compared to revealing the bit half the time,
the noisy observation leaves at least as much entropy in *every*
projection of the message.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Real TruthMines.Core.InformationTheory
open scoped Classical

variable {Ω Γ : Type} [Fintype Ω] (p : Law Ω) (b : Ω → Bool)

theorem split_cell : p.cell b true + p.cell b false = 1 := by
  simpa only [Law.observe,Fintype.sum_bool] using (p.observe b).total

theorem mean_bit (g : Bool → ℝ) :
    p.mean (fun a ↦ g (b a)) = p.cell b true * g true + p.cell b false * g false := by
  rw [← p.mean_observe b g,Law.mean,Fintype.sum_bool]
  rfl

def ratio (z : Bool) (x : Bool) : ℝ := (1-p.cell b z) + if x = z then 1 else 0

private theorem le_one (z : Bool) : p.cell b z ≤ 1 := by
  cases z <;> linarith only [split_cell p b,p.cell_nonneg b true,p.cell_nonneg b false]

theorem ratio_nonneg (z x : Bool) : 0 ≤ ratio p b z x :=
  add_nonneg (sub_nonneg.mpr (le_one p b z)) (by split <;> norm_num)

theorem ratio_pos (z : Bool) {a : Ω} (ha : 0 < p.w a) : 0 < ratio p b z (b a) := by
  have hh := p.cell_pos b ha
  have ht := le_one p b z
  unfold ratio
  cases z <;> cases h : b a <;> simp only [h,↓reduceIte,Bool.false_eq_true,
    Bool.true_eq_false] at * <;> linarith only [ht,hh,split_cell p b]

def query (z : Bool) : Law Ω where
  w a := p.w a * ratio p b z (b a)
  nonneg a := mul_nonneg (p.nonneg a) (ratio_nonneg ..)
  total := by
    change p.mean (fun a ↦ ratio p b z (b a)) = 1
    rw [mean_bit]
    cases z <;> simp [ratio] <;> rw [eq_sub_of_add_eq (split_cell p b)] <;> ring

theorem query_pos (z : Bool) {a : Ω} (ha : 0 < p.w a) : 0 < (query p b z).w a :=
  mul_pos ha (ratio_pos p b z ha)

theorem query_mean (z : Bool) (g : Ω → ℝ) :
    (query p b z).mean g = p.mean (fun a ↦ ratio p b z (b a) * g a) := by
  simp only [Law.mean,query,mul_assoc]

theorem query_pair (f g : Ω → ℝ) :
    (query p b true).mean f + (query p b false).mean g =
      p.mean (fun a ↦ p.cell b false * f a) + p.mean (fun a ↦ p.cell b true * g a) +
      p.mean (fun a ↦ if b a then f a else g a) := by
  rw [query_mean,query_mean,← Law.add,← Law.add,← Law.add]
  apply p.congr
  intro a _
  cases h : b a <;> simp [ratio] <;> rw [eq_sub_of_add_eq (split_cell p b)] <;> ring

theorem query_average (g : Ω → ℝ) :
    (query p b true).mean g + (query p b false).mean g = 2 * p.mean g := by
  rw [query_pair,Law.mul,Law.mul]
  simp only [ite_self,eq_sub_of_add_eq (split_cell p b)]
  ring

theorem query_projection [Fintype Γ] (f : Ω → Γ) :
    p.info f + p.info (Law.join b f) - p.info b ≤
      (query p b true).info f + (query p b false).info f := by
  let q := fun z ↦ (query p b z).cell f
  have hh (z : Bool) : p.info f ≤ p.mean (fun a ↦ -log (q z (f a))) :=
    p.code f (q z) (fun _ ↦ Law.cell_nonneg ..) ((query p b z).observe f).total.le
      (fun a ha ↦ Law.cell_pos _ _ (query_pos p b z ha))
  have hc := p.code_cond b f q (fun _ _ ↦ Law.cell_nonneg ..)
    (fun z ↦ ((query p b z).observe f).total.le)
    (fun a ha ↦ Law.cell_pos _ _ (query_pos p b (b a) ha))
  have h' : (fun a ↦ -log (q (b a) (f a))) =
      fun a ↦ if b a then -log (q true (f a)) else -log (q false (f a)) := by
    funext a
    cases b a <;> rfl
  rw [h'] at hc
  change _ ≤ (query p b true).mean (fun a ↦ -log (q true (f a))) +
    (query p b false).mean (fun a ↦ -log (q false (f a)))
  rw [query_pair,Law.mul,Law.mul]
  linarith only [hc,mul_le_mul_of_nonneg_left (hh true) (p.cell_nonneg b false),
    mul_le_mul_of_nonneg_left (hh false) (p.cell_nonneg b true),
    congrArg (· * p.info f) (split_cell p b)]

end TruthMines.AdderCorner
