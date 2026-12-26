module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting complete shift sets from short samples

At each stage a subset of a known list determines another list containing
the entire target. The last stage names the target itself. An exponential
weight bounds the number of short subsets, including sizes below the cap.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real

variable {G : Type} [DecidableEq G]

/-- Subsets of cardinality at most a real threshold. -/
noncomputable def shortSubsets (U : Finset G) (m : ℝ) :=
  U.powerset.filter fun S => (S.card : ℝ) ≤ m

omit [DecidableEq G] in
lemma mem_shortSubsets {U S : Finset G} {m : ℝ} :
    S ∈ shortSubsets U m ↔ S ⊆ U ∧ (S.card : ℝ) ≤ m := by
  simp [shortSubsets]

lemma shortSubsets_bound (U : Finset G) (m : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ((shortSubsets U m).card : ℝ) ≤ exp (w * m + U.card * exp (-w)) := by
  have he : ∑ S ∈ U.powerset, exp (-w) ^ S.card = (exp (-w) + 1) ^ U.card := by
    simpa using (prod_add (fun _ => exp (-w)) (fun _ => (1 : ℝ)) U).symm
  rw [exp_add]
  have h : ((shortSubsets U m).card : ℝ) * exp (-(w * m)) ≤
      ∑ S ∈ U.powerset, exp (-w) ^ S.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show shortSubsets U m ⊆ U.powerset from filter_subset _ _)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun S hS => ?_
    rw [← exp_nat_mul, exp_le_exp, mul_neg, mul_comm (S.card : ℝ)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (mem_shortSubsets.mp hS).2 hw)
  rw [he, exp_neg (w * m), ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm] at h
  apply h.trans
  rw [exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _) (exp_pos _).le

/-- All members of F lie in one of at most exp(H) sets of size at most M. -/
def ListCover (F : Finset (Finset G)) (M H : ℝ) : Prop :=
  ∃ U : Finset (Finset G), (U.card : ℝ) ≤ exp H ∧
    (∀ R ∈ U, (R.card : ℝ) ≤ M) ∧ ∀ B ∈ F, ∃ R ∈ U, B ⊆ R

variable {F : Finset (Finset G)} {M H w m M' : ℝ}

private lemma lists_total (U : Finset (Finset G)) (hU : (U.card : ℝ) ≤ exp H)
    (hM : ∀ R ∈ U, (R.card : ℝ) ≤ M) (m : ℝ) (hw : 0 ≤ w) :
    ((U.biUnion fun R => shortSubsets R m).card : ℝ) ≤
      exp (H + (w * m + M * exp (-w))) := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum, exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hU (exp_pos _).le)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun R hR => (shortSubsets_bound R m hw).trans ?_
  exact exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right (hM R hR) (exp_pos _).le) _)

theorem ListCover.step (h : ListCover F M H) (hw : 0 ≤ w)
    (decode : Finset G → Finset G)
    (hsize : ∀ S, (S.card : ℝ) ≤ m → ((decode S).card : ℝ) ≤ M')
    (hdec : ∀ B ∈ F, ∃ S ⊆ B, (S.card : ℝ) ≤ m ∧ B ⊆ decode S) :
    ListCover F M' (H + (w * m + M * exp (-w))) := by
  obtain ⟨U, hU, hM, hcover⟩ := h
  let V := U.biUnion fun R => shortSubsets R m
  refine ⟨V.image decode, (Nat.cast_le.mpr card_image_le).trans
    (lists_total U hU hM m hw), ?_, ?_⟩
  · intro R hR
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hR
    obtain ⟨_, _, hs⟩ := mem_biUnion.mp hS
    exact hsize _ (mem_shortSubsets.mp hs).2
  · intro B hB
    obtain ⟨S, hS, hm, hd⟩ := hdec B hB
    obtain ⟨R, hR, hBR⟩ := hcover B hB
    exact ⟨_, mem_image.mpr ⟨S, mem_biUnion.mpr
      ⟨R, hR, mem_shortSubsets.mpr ⟨hS.trans hBR, hm⟩⟩, rfl⟩, hd⟩

theorem ListCover.finish (h : ListCover F M H) (hw : 0 ≤ w)
    (hm : ∀ B ∈ F, (B.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ exp (H + (w * m + M * exp (-w))) := by
  obtain ⟨U, hU, hM, hcover⟩ := h
  apply le_trans _ (lists_total U hU hM m hw)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro B hB
  obtain ⟨R, hR, hBR⟩ := hcover B hB
  exact mem_biUnion.mpr ⟨R, hR, mem_shortSubsets.mpr ⟨hBR, hm B hB⟩⟩

/-- Iterate the bound at arbitrary scales. M i bounds the size of the known
list before stage i. At the final stage n the full set is encoded. -/
theorem multiscale_count [Fintype G] (F : Finset (Finset G)) (n : ℕ)
    (M m w : ℕ → ℝ) (hM : (Fintype.card G : ℝ) ≤ M 0)
    (hw : ∀ i ≤ n, 0 ≤ w i)
    (hstage : ∀ i < n, ∃ decode : Finset G → Finset G,
      (∀ S, (S.card : ℝ) ≤ m i → ((decode S).card : ℝ) ≤ M (i + 1)) ∧
      ∀ B ∈ F, ∃ S ⊆ B, (S.card : ℝ) ≤ m i ∧ B ⊆ decode S)
    (hm : ∀ B ∈ F, (B.card : ℝ) ≤ m n) :
    (F.card : ℝ) ≤ exp (∑ i ∈ range (n + 1), (w i * m i + M i * exp (-w i))) := by
  have hc (j : ℕ) (hj : j ≤ n) :
      ListCover F (M j) (∑ i ∈ range j, (w i * m i + M i * exp (-w i))) := by
    induction j with
    | zero =>
      refine ⟨{univ}, by simp, ?_, fun B _ => ⟨univ, mem_singleton_self _, subset_univ B⟩⟩
      simpa using hM
    | succ i ih =>
      obtain ⟨decode, hs, hd⟩ := hstage i hj
      rw [sum_range_succ]
      exact (ih (Nat.le_of_succ_le hj)).step (hw i (Nat.le_of_succ_le hj)) decode hs hd
  rw [sum_range_succ]
  exact (hc n le_rfl).finish (hw n le_rfl) hm

end TruthMines.Results.RandomTranslateCoverage
