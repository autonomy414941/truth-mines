module

public import TruthMines.Results.HadwigerNelson.ArcCoverage

/-!
# Excess multiplicity

The excess of the count with multiplicity over coverage is monotone
under enlargement of the target, and superadditive on disjoint targets.
In particular several disjoint subarcs of a complicated target give
additive lower bounds. The direction set may have arbitrary gaps.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function
open scoped Classical

namespace TruthMines.Results.HadwigerNelson

def meets (S : Finset ℝ) (p : ℝ → Prop) (θ : ℝ) : Prop := ∃ φ ∈ S, p (θ + φ)

def excess (S : Finset ℝ) (p : ℝ → Prop) : ℝ :=
  S.card * sweep p - sweep (meets S p)

theorem meets_meas (S : Finset ℝ) {p : ℝ → Prop} (hp : Measurable p) : Measurable (meets S p) :=
  measurable_any S (p := fun φ θ => p (θ + φ)) (fun _ => hp.comp (by fun_prop))

theorem sweep_nonneg (p : ℝ → Prop) : 0 ≤ sweep p :=
  intervalIntegral.integral_nonneg turn_pos.le (fun _ _ => flag_nonneg _)

theorem sweep_union_inter {p q : ℝ → Prop} (hp : Measurable p) (hq : Measurable q) :
    sweep (fun θ => p θ ∨ q θ) + sweep (fun θ => p θ ∧ q θ) = sweep p + sweep q := by
  unfold sweep
  rw [← intervalIntegral.integral_add (ii_flag (hp.or hq) _ _) (ii_flag (hp.and hq) _ _),
    ← intervalIntegral.integral_add (ii_flag hp _ _) (ii_flag hq _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  by_cases h : p θ <;> simp [h, add_comm]

theorem excess_insert {S : Finset ℝ} {a : ℝ} (ha : a ∉ S) {p : ℝ → Prop}
    (hp : Measurable p) (pp : Periodic p turn) :
    excess (insert a S) p =
      excess S p + sweep (fun θ => p (θ + a) ∧ meets S p θ) := by
  have he : meets (insert a S) p = (fun θ => p (θ + a) ∨ meets S p θ) := by
    ext θ
    simp [meets]
  have h := sweep_union_inter (p := fun θ => p (θ + a))
    (hp.comp (by fun_prop)) (meets_meas S hp)
  rw [sweep_shift pp] at h
  unfold excess
  rw [he, Finset.card_insert_of_notMem ha]
  push_cast
  linarith

theorem excess_mono (S : Finset ℝ) {p q : ℝ → Prop}
    (hp : Measurable p) (hq : Measurable q) (pp : Periodic p turn) (pq : Periodic q turn)
    (h : ∀ θ, p θ → q θ) : excess S p ≤ excess S q := by
  induction S using Finset.induction_on with
  | empty => simp [excess, sweep, meets]
  | @insert a S ha ih =>
    rw [excess_insert ha hp pp, excess_insert ha hq pq]
    refine add_le_add ih (sweep_mono ((hp.comp ?_).and (meets_meas S hp))
      ((hq.comp ?_).and (meets_meas S hq)) ?_)
    · fun_prop
    · fun_prop
    · rintro θ ⟨hl, φ, hφ, hφ'⟩
      exact ⟨h _ hl, φ, hφ, h _ hφ'⟩

theorem excess_nonneg (S : Finset ℝ) {p : ℝ → Prop} (hp : Measurable p)
    (pp : Periodic p turn) : 0 ≤ excess S p := by
  simpa [excess, sweep, meets] using excess_mono S (p := fun _ => False) measurable_const hp
    (fun _ => rfl) pp (fun _ h => h.elim)

theorem excess_union (S : Finset ℝ) {p q : ℝ → Prop} (hp : Measurable p) (hq : Measurable q)
    (hd : ∀ θ, p θ → ¬ q θ) : excess S p + excess S q ≤ excess S (fun θ => p θ ∨ q θ) := by
  have h := sweep_union_inter hp hq
  have hz : (fun θ => p θ ∧ q θ) = (fun _ => False) := by
    ext θ
    exact iff_false_intro (fun h => hd θ h.1 h.2)
  rw [hz, show sweep (fun _ => False) = 0 by simp [sweep], add_zero] at h
  have he : meets S (fun θ => p θ ∨ q θ) =
      fun θ => meets S p θ ∨ meets S q θ := by
    ext θ
    simp only [meets, and_or_left, exists_or]
  unfold excess
  rw [he, h]
  linarith [sweep_or (meets_meas S hp) (meets_meas S hq)]

theorem sweep_arc {a b : ℝ} (hab : a ≤ b) (h : b - a ≤ turn) :
    sweep (InArc a b) = b - a := by
  have he : (fun θ => InArc a b (θ + a)) = InArc 0 (b - a) := by
    ext θ
    unfold InArc
    constructor <;> rintro ⟨k, hk, hk'⟩ <;> refine ⟨k, ?_, ?_⟩ <;> linarith
  rw [← sweep_shift (arc_periodic a b) a, he]
  refine le_antisymm ((sweep_inArc_le _).trans_eq (max_eq_left (sub_nonneg.mpr hab))) ?_
  have h₀ : (∫ θ in (0 : ℝ)..(b - a), flag (InArc 0 (b - a) θ)) = b - a := by
    have hc : EqOn (fun θ => flag (InArc 0 (b - a) θ)) (fun _ => 1)
        (uIcc (0 : ℝ) (b - a)) := by
      rw [uIcc_of_le (sub_nonneg.mpr hab)]
      intro θ hθ
      exact flag_of_true ⟨0, by simpa using hθ⟩
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  refine h₀.symm.trans_le ?_
  exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr hab) h
    (Filter.Eventually.of_forall fun _ => flag_nonneg _) (ii_flag (p := InArc 0 (b - a)) (by fun_prop) _ _)

theorem excess_arc (S : Finset ℝ) {a b : ℝ} (hab : a ≤ b) (h : b - a ≤ turn) :
    excess S (InArc a b) = overlap S (b - a) := by
  unfold excess overlap
  rw [sweep_arc hab h, ← sweep_hit_eq S a b]
  rfl

end TruthMines.Results.HadwigerNelson
