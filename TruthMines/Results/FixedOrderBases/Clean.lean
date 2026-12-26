module

public import TruthMines.Results.FixedOrderBases.Clashes

/-! # Almost all marks have safe representatives of every type -/

@[expose] public section

open scoped Classical

open TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Layer

variable {T : Type} {h : ℕ}

lemma covered {B : Layer T h} {ε : ℝ} (hB : B.Rich ε) (p : Band T h) (t : T → ZMod B.q) :
    (1 - ε) * B.q ≤ ((outputs (B.mark t p)).card : ℝ) := by
  have he : B.mark t p = (Equiv.addLeft (p.shift t)) ∘ (total B.A p.labels) :=
    funext fun x => B.mark_eq t p x
  rw [he, card_outputs_comp _ (Equiv.addLeft _).injective]
  exact hB p.labels

variable [Fintype T]

noncomputable def overhead (T : Type) (h : ℕ) [Fintype T] : ℝ :=
  Fintype.card (Band T h) * (1 + (Fintype.card (T → Band T h) : ℝ))

theorem clean {B : Layer T h} {ε : ℝ} (hB : B.Rich ε) (hs : Complete B ε) (hε : 0 < ε) :
    ∃ t, hits (fun s => ¬ B.usable t s) ≤ overhead T h * ε * B.q := by
  obtain ⟨t, ht⟩ := some_shift hs hε
  refine ⟨t, ?_⟩
  let missing (s : ZMod B.q) := ∃ p, s ∉ outputs (B.mark t p)
  let bad (s : ZMod B.q) := ∃ c : B.Candidate, B.fails t c ∧ B.mark t c.1 c.2 = s
  have hfail (s : ZMod B.q) (hs : ¬B.usable t s) : missing s ∨ bad s := by
    by_cases h : missing s
    · exact Or.inl h
    · right
      by_contra hb
      apply hs
      intro p
      obtain ⟨x, hx⟩ := mem_outputs.mp (by_contra fun hp => h ⟨p, hp⟩ :
        s ∈ outputs (B.mark t p))
      exact ⟨x, hx, fun hf => hb ⟨(p,x), hf, hx⟩⟩
  have hm : hits missing ≤ Fintype.card (Band T h) * (ε * B.q) := by
    apply (hits_exists_le (fun p s => s ∉ outputs (B.mark t p))).trans
    have H (p : Band T h) : hits (fun s => s ∉ outputs (B.mark t p)) ≤ ε * B.q := by
      rw [hits_compl (fun s => s ∈ outputs (B.mark t p)), hits_mem, ZMod.card]
      linarith [covered hB p t]
    apply (Finset.sum_le_sum (fun p _ => H p)).trans
    simp
  have hb : hits bad ≤ (Fintype.card (T → Band T h) * ε) *
      (Fintype.card (Band T h) * B.q : ℝ) := by
    apply (hits_image (B.fails t) (fun c => B.mark t c.1 c.2)).trans
    apply le_trans ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc : Fintype.card B.Candidate ≤ Fintype.card (Band T h) * B.q := by
      unfold Candidate Inputs
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ B.size
    exact_mod_cast hc
  apply (hits_mono hfail).trans
  apply (hits_or_le _ _).trans
  apply (add_le_add hm hb).trans
  unfold overhead
  exact le_of_eq (by ring)

theorem clean_layer (hh : 2 ≤ h) {η : ℝ} (hη : 0 < η) :
    ∃ (B : Layer T h) (t : T → ZMod B.q), hits (fun s => ¬B.usable t s) ≤ η * B.q := by
  have hc : 0 ≤ overhead T h := by unfold overhead; positivity
  let ε := min 1 (η / (overhead T h + 1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B, _, hB, hs⟩ := simultaneous T hh hε (min_le_left _ _) 0
  obtain ⟨t, ht⟩ := clean hB hs hε
  refine ⟨B, t, ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have hh : ε * (overhead T h + 1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith

end TruthMines.Results.FixedOrderBases.Layer
