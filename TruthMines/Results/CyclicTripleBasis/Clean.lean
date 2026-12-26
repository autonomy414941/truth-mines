module

public import TruthMines.Results.CyclicTripleBasis.Forbidden

/-! # Almost all marks have safe representatives of every type -/

@[expose] public section

open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis.Block

variable {T : Type} [Fintype T]

noncomputable def overhead (T : Type) [Fintype T] : ℝ :=
  Fintype.card (Triple T) * (1 + (Fintype.card (Violation T) : ℝ))

theorem Ready.clean {B : Block T} {ε : ℝ} (hB : B.Ready ε) (hε : 0 < ε) :
    ∃ t, hits (fun s => ¬ B.usable t s) ≤ overhead T * ε * B.q := by
  obtain ⟨t, ht⟩ := hB.some_shift hε
  refine ⟨t, ?_⟩
  let missing (s : ZMod B.q) := ∃ p, s ∉ outputs (B.mark t p)
  let bad (s : ZMod B.q) := ∃ c : B.Candidate, B.fails t c ∧ B.mark t c.1 c.2 = s
  have h (s : ZMod B.q) (hs : ¬B.usable t s) : missing s ∨ bad s := by
    by_cases h : missing s
    · exact Or.inl h
    · right
      by_contra hb
      apply hs
      intro p
      obtain ⟨x, hx⟩ := mem_outputs.mp (by_contra fun hp => h ⟨p, hp⟩ :
        s ∈ outputs (B.mark t p))
      exact ⟨x, hx, fun hf => hb ⟨(p,x), hf, hx⟩⟩
  have hm : hits missing ≤ Fintype.card (Triple T) * (ε * B.q) := by
    apply (hits_exists_le (fun p s => s ∉ outputs (B.mark t p))).trans
    have H (p : Triple T) : hits (fun s => s ∉ outputs (B.mark t p)) ≤ ε * B.q := by
      rw [hits_compl (fun s => s ∈ outputs (B.mark t p)), hits_mem, ZMod.card]
      linarith [covered hB.1 p t]
    apply (Finset.sum_le_sum (fun p _ => H p)).trans
    simp
  have hb : hits bad ≤ (Fintype.card (Violation T) * ε) *
      (Fintype.card (Triple T) * B.q : ℝ) := by
    apply (hits_image (B.fails t) (fun c => B.mark t c.1 c.2)).trans
    apply le_trans ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc : Fintype.card B.Candidate ≤ Fintype.card (Triple T) * B.q := by
      unfold Candidate Inputs
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ B.size
    exact_mod_cast hc
  apply (hits_mono h).trans
  apply (hits_or_le _ _).trans
  apply (add_le_add hm hb).trans
  unfold overhead
  exact le_of_eq (by ring)

theorem clean_block [Nontrivial T] {η : ℝ} (hη : 0 < η) :
    ∃ (B : Block T) (t : T → ZMod B.q), hits (fun s => ¬B.usable t s) ≤ η * B.q := by
  have hc : 0 ≤ overhead T := by unfold overhead; positivity
  let ε := min 1 (η / (overhead T + 1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  obtain ⟨B, hn, hB, hs⟩ := simultaneous (T := T) hε (min_le_left _ _) L
  have hsize : 1 ≤ ε * Fintype.card B.U := by
    rw [div_lt_iff₀ hε, mul_comm] at hL
    exact hL.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hε.le)
  have ready : B.Ready ε := ⟨hB, hs, hsize⟩
  obtain ⟨t, ht⟩ := ready.clean hε
  refine ⟨B, t, ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have hh : ε * (overhead T + 1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith

end TruthMines.Results.CyclicTripleBasis.Block
