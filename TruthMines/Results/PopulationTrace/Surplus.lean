module

public import TruthMines.Results.PopulationTrace.Compression
public import TruthMines.Results.PopulationTrace.Evaluation

/-!
# Compressing one side of a difference of populations
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

variable {P Q : Population n}

def surplus (P Q : Population n) := (words 2 n).filter fun x => Q.mass x < P.mass x

def diff (P Q : Population n) (x : Bits) := P.mass x - Q.mass x

lemma surplus_subset (P Q : Population n) : surplus P Q ⊆ words 2 n := filter_subset _ _

lemma surplus_card (hp : Sparse P l) (Q : Population n) : (surplus P Q).card ≤ l := by
  refine le_trans (card_le_card ?_) hp
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,(Q.nonneg _).trans_lt he⟩

lemma surplus_mass (P Q : Population n) : ∑ x ∈ surplus Q P, diff Q P x = tv P Q := by
  rw [surplus,sum_filter,tv,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  calc
    _ = ∑ x ∈ words 2 n, (|P.mass x - Q.mass x| + Q.mass x - P.mass x) := by
      apply sum_congr rfl
      intro x _
      unfold diff
      split
      · rw [abs_of_neg (by linarith : P.mass x - Q.mass x < 0)]
        ring
      rw [abs_of_nonneg (by linarith : 0 ≤ P.mass x - Q.mass x)]
      ring
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,Q.normalized,P.normalized,add_sub_cancel_right]

lemma surplus_query (p : Parameter) (P Q : Population n) (q : Query) :
    (∑ x ∈ surplus Q P, diff Q P x * moments p q x) -
    (∑ x ∈ surplus P Q, diff P Q x * moments p q x) =
    (channel p Q).E (feature q) - (channel p P).E (feature q) := by
  rw [surplus,surplus,sum_filter,sum_filter,channel_mean,channel_mean,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold diff moments
  rcases lt_trichotomy (P.mass x) (Q.mass x) with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]
    ring
  · simp [h]
  rw [ite_eq_right h.not_gt,ite_eq_left h]
  ring

/-- Only the observable moments and total mass have to be preserved. -/
lemma reduce_surplus (p : Parameter) (P Q : Population n) (k : ℕ) :
    ∃ (T : Finset Bits) (w : Bits → ℝ), T ⊆ surplus Q P ∧
      T.card ≤ (queries n k).card + 1 ∧ (∀ x ∈ T, 0 ≤ w x) ∧
      (∑ x ∈ T, w x) = tv P Q ∧
      ∀ q ∈ queries n k, (∑ x ∈ T, w x * moments p q x) -
        (∑ x ∈ surplus P Q, diff P Q x * moments p q x) =
          (channel p Q).E (feature q) - (channel p P).E (feature q) := by
  let F : Option ↥(queries n k) → Bits → ℝ
    | none => fun _ => 1
    | some q => moments p q.val
  obtain ⟨T,w,ht,hc,hw,he⟩ := compress (surplus Q P) F (diff Q P)
    (fun x hx => sub_nonneg.mpr (mem_filter.mp hx).2.le)
  refine ⟨T,w,ht,by simpa using hc,hw,?_,fun q hq => ?_⟩
  · simpa only [F,mul_one,surplus_mass] using he none
  exact (congrArg (· - ∑ x ∈ surplus P Q, diff P Q x * moments p q x)
    (he (some ⟨q,hq⟩))).trans (surplus_query p P Q q)

end

end TruthMines.Results.PopulationTrace
