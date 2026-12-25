module

public import TruthMines.Results.ModularSwitch.SwitchDegree

/-!
# Evaluation at the empty mask from a single Hamming layer
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {p a d : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

/-- Summing a low-degree monomial over this one layer gives zero
except for the empty monomial. -/
theorem mon_layer (K : Type) [Field K] [CharP K p] (hd : d < p^a)
    {I : Point (p^a + d)} (hI : I.card ≤ d) :
    ∑ S ∈ (univ : Point (p^a+d)).powersetCard (p^a), mon K I S = mon K I ∅ := by
  unfold mon
  rw [sum_boole, card_filter_powersetCard_subset I univ (p^a) (subset_univ _)
    (hI.trans hd.le), card_univ, Fintype.card_fin]
  have he : p^a + d - I.card = p^a + (d-I.card) := by omega
  rw [he, show p^a-I.card = p^a+(d-I.card)-d by omega, Nat.choose_symm (by omega),
    choose_step K hd]
  by_cases hz : I = ∅
  · simp [hz]
  · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    rw [Nat.choose_eq_zero_of_lt (by omega : d-I.card < d)]
    simp [hz]

theorem layer (hd : d < p^a) {f : Point (p^a+d) → K}
    (hf : (degree (p^a+d) K).mem d f) :
    ∑ S ∈ (univ : Point (p^a+d)).powersetCard (p^a), f S = f ∅ := by
  change InList (mon K) (small (p^a+d) d) f at hf
  induction hf with
  | empty => simp
  | gen I hi => exact mon_layer K hd ((mem_small _).mp hi)
  | add _ _ h₁ h₂ => rw [sum_add_distrib, h₁, h₂]
  | scale _ _ h₁ => rw [← mul_sum, h₁]

theorem exists_on_layer {t J : ℕ} (hJ : J = p^a) (ht : t = J+d)
    (hd : d < J) {f : Point t → K} (hf : (degree t K).mem d f) (h0 : f ∅ ≠ 0) :
    ∃ S : Point t, S.card = J ∧ f S ≠ 0 := by
  subst J
  subst t
  by_contra! h
  apply h0
  rw [← layer hd hf]
  exact sum_eq_zero fun S hs => h S (mem_powersetCard.mp hs).2


end TruthMines.Results.ModularSwitch
