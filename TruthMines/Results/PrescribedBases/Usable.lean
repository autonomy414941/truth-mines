module

public import TruthMines.Results.PrescribedBases.Selection

/-! # Density of marks with safe representatives -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Buckets

variable {T : Type} {h : ℕ}

lemma covered {B : Layer T h} {ε : ℝ} (hB : (B.join B).Rich ε) (p : Band T h) (t : Choice B) :
    (1 - ε) * (B.join B).q ≤ ((outputs (place B t p)).card : ℝ) := by
  have he : place B t p = (scale t.2) ∘ ((B.join B).mark t.1 p) := rfl
  rw [he, card_outputs_comp _ (scale _).injective]
  exact Layer.covered hB p t.1

variable [Fintype T]

noncomputable def overhead (T : Type) (h b : ℕ) [Fintype T] : ℝ :=
  Fintype.card (Band T h) * (2 + loss T h b)

theorem clean {B : Layer T h} {ε : ℝ} (hB : (B.join B).Rich (2 * ε))
    (hs : Complete B ε) (hε : 0 < ε) (b : ℕ) :
    ∃ t, hits (fun s => ¬usable B b t s) ≤ overhead T h b * ε * (B.join B).q := by
  obtain ⟨t, ht⟩ := choose hs hε.le b
  refine ⟨t, ?_⟩
  let missing (s : Marks B) := ∃ p, s ∉ outputs (place B t p)
  let bad (s : Marks B) := ∃ c : (B.join B).Candidate, fails B b t c ∧ place B t c.1 c.2 = s
  have hfail (s : Marks B) (hs : ¬usable B b t s) : missing s ∨ bad s := by
    by_cases h : missing s
    · exact Or.inl h
    · right
      by_contra hb
      apply hs
      intro p
      obtain ⟨x, hx⟩ := mem_outputs.mp (by_contra fun hp => h ⟨p, hp⟩ :
        s ∈ outputs (place B t p))
      exact ⟨x, hx, fun hf => hb ⟨(p,x), hf, hx⟩⟩
  have hm : hits missing ≤ Fintype.card (Band T h) * (2 * ε * (B.join B).q) := by
    apply (hits_exists_le (fun p s => s ∉ outputs (place B t p))).trans
    have H (p : Band T h) : hits (fun s => s ∉ outputs (place B t p)) ≤ 2 * ε * (B.join B).q := by
      rw [hits_compl (fun s => s ∈ outputs (place B t p)), hits_mem, ZMod.card]
      linarith [covered hB p t]
    apply (Finset.sum_le_sum (fun p _ => H p)).trans
    simp
  have hb : hits bad ≤ (loss T h b * ε) *
      (Fintype.card (Band T h) * (B.join B).q : ℝ) := by
    apply (hits_image (fails B b t) (fun c => place B t c.1 c.2)).trans
    apply le_trans ht
    apply mul_le_mul_of_nonneg_left _ (by unfold loss; positivity)
    have hc : Fintype.card (B.join B).Candidate ≤ Fintype.card (Band T h) * (B.join B).q := by
      unfold Layer.Candidate Layer.Inputs
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (B.join B).size
    exact_mod_cast hc
  apply (hits_mono hfail).trans
  apply (hits_or_le _ _).trans
  apply (add_le_add hm hb).trans
  unfold overhead
  exact le_of_eq (by ring)

theorem clean_layer (hh : 2 ≤ h) (b L C : ℕ) :
    ∃ (B : Layer T h) (t : Choice B), L ≤ B.q * B.q ∧
      C * (univ.filter fun s => ¬usable B b t s).card ≤ B.q * B.q := by
  have hc : 0 ≤ overhead T h b := by unfold overhead loss; positivity
  let ε := 1 / (C * overhead T h b + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 := div_le_self (by norm_num) (by linarith [show 0 ≤ C * overhead T h b by positivity])
  obtain ⟨B, hL, hB, hs⟩ := simultaneous T hh hε he L
  obtain ⟨t, ht⟩ := clean (Layer.join_rich hB hB he (le_refl _)) hs hε b
  have hl := hL.trans ((Nat.le_self_pow (by omega : h ≠ 0) _).trans B.size)
  refine ⟨B, t, hl.trans (Nat.le_mul_of_pos_left _ B.pos), ?_⟩
  rw [hits_filter] at ht
  have hu : C * overhead T h b * ε ≤ 1 := by
    rw [show ε = _ from rfl, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hv := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) C)).trans
    (show (C : ℝ) * (overhead T h b * ε * (B.join B).q) ≤ (B.join B).q by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hu)
  exact_mod_cast hv

end TruthMines.Results.PrescribedBases.Buckets
