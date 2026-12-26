module

public import TruthMines.Results.EDSFixedAlphabet.Marginals
public import TruthMines.Results.EDSFixedAlphabet.PermutationBridge

/-!
# Grounding the score at a missing output

No upper bound on the length of an inverse completion is needed.
The inverse is used only to reindex the uniform layer.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.Grounding

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.Costs
open TruthMines.Results.EDSFixedAlphabet.PermutationBridge
open TruthMines.Results.EDSFixedAlphabet.LayerSums
open TruthMines.Results.EDSFixedAlphabet.Marginals

variable {Q α : Type*} [DecidableEq Q]

theorem insert_layer_sum (X : Finset Q) (z : Q) (hz : z ∈ X) (j : ℕ)
    (r : Finset Q → ℝ) :
    (∑ S ∈ X.powersetCard j, if z ∉ S then r (insert z S)-r S else 0) =
      ∑ T ∈ (X.powersetCard (j+1)).filter (fun T => z ∈ T), (r T-r (T.erase z)) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun S _ => insert z S) (fun T _ => T.erase z) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have H := Finset.mem_filter.mp hS
    have h := Finset.mem_powersetCard.mp H.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hz h.1, by rw [Finset.card_insert_of_notMem H.2,h.2]⟩,
      Finset.mem_insert_self _ _⟩
  · intro T hT
    have h := Finset.mem_filter.mp hT
    have H := Finset.mem_powersetCard.mp h.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans H.1, by
        have e := Finset.card_erase_add_one h.2
        omega⟩, by simp⟩
  · intro S hS
    exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro S hS
    rw [Finset.erase_insert (Finset.mem_filter.mp hS).2]

/-- Normalize the exact grounding estimate using the insertion
bijection rather than informal conditional-probability syntax. -/
theorem layerMarginal_grounded (X : Finset Q) (z : Q) (hz : z ∈ X)
    (j : ℕ) (hj : j < X.card) (R before : Finset Q → ℝ)
    (hzero : ∑ S ∈ X.powersetCard (j+1), (before S-R S) = 0)
    (hupper : ∀ S ∈ X.powersetCard (j+1), before S-R S ≤ 1)
    (hstep : ∀ S ∈ (X.powersetCard (j+1)).filter (fun S => z ∈ S),
      before S ≤ 1 + R (S.erase z)) :
    layerMarginal X R j z ≤ 1/((j+1 : ℕ) : ℝ) := by
  let L := X.powersetCard j
  let T := (X.powersetCard (j+1)).filter (fun S => z ∈ S)
  let n : ℝ := (X.card-j : ℕ)
  have hL : 0 < (L.card : ℝ) := by
    exact_mod_cast (show 0 < L.card from (Finset.powersetCard_nonempty.mpr hj.le).card_pos)
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.sub_pos_of_lt hj
  have hcard' := grounded_layer_card X z hz j
  change X.card*T.card = (j+1)*(X.powersetCard (j+1)).card at hcard'
  have hcount : X.card*T.card = (X.card-j)*L.card := by
    rw [hcard']
    unfold L
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    exact (Nat.mul_comm _ _).trans ((Nat.choose_succ_right_eq X.card j).trans
      (Nat.mul_comm _ _))
  change (∑ S ∈ L, if z ∉ S then R (insert z S)-R S else 0)/(n*(L.card : ℝ))
    ≤ 1/((j+1 : ℕ) : ℝ)
  rw [insert_layer_sum X z hz j R]
  apply (div_le_div_iff₀ (mul_pos hn hL) (by positivity)).mpr
  rw [one_mul]
  -- The conditional estimate, rather than the unnormalized ground sum,
  -- is what removes the size of the sublayer containing z.
  have hA :
      (∑ S ∈ T, (R S-R (S.erase z)))/(T.card : ℝ) ≤ (X.card : ℝ)/((j+1 : ℕ) : ℝ) :=
    grounded_average X z hz j hj before R (fun S => R (S.erase z)) hzero hupper hstep
  have hTP : 0 < T.card := by
    by_contra! ht
    have ht0 : T.card = 0 := Nat.eq_zero_of_le_zero ht
    have hn' : 0 < X.card-j := Nat.sub_pos_of_lt hj
    have hL' : 0 < L.card := by exact_mod_cast hL
    rw [ht0, Nat.mul_zero] at hcount
    exact (Nat.ne_of_gt (Nat.mul_pos hn' hL')) hcount.symm
  have hXeq : (X.card : ℝ)*(T.card : ℝ) = n*(L.card : ℝ) := by
    unfold n
    exact_mod_cast hcount
  have he := (div_le_div_iff₀ (by exact_mod_cast hTP : 0 < (T.card : ℝ))
    (by positivity : 0 < ((j+1 : ℕ) : ℝ))).mp hA
  rw [hXeq] at he
  exact he

section Finite
variable [Fintype Q]

omit [DecidableEq Q] in
theorem map_univ_perm (P : Equiv.Perm Q) :
    (Finset.univ : Finset Q).map P.toEmbedding = Finset.univ := by
  ext x
  simp

omit [Fintype Q] [DecidableEq Q] in
theorem map_inverse_cancel (P : Equiv.Perm Q) (S : Finset Q) :
    (S.map P.symm.toEmbedding).map P.toEmbedding = S := by
  ext x
  simp

noncomputable def realCost (F : α → Q → Option Q) (S : Finset Q) : ℝ := cost F S

theorem completion_grounding (F : α → Q → Option Q) (P : α → Equiv.Perm Q)
    (hc : Completes F P) (hm : Mortal F) (z : Q) (hz : Ground F z)
    (j : ℕ) (hj : j < Fintype.card Q) :
    layerMarginal Finset.univ (realCost F) j z ≤ 1/((j+1 : ℕ) : ℝ) := by
  obtain ⟨a,ha⟩ := hz
  let e := P a
  let R := realCost F
  let pre (S : Finset Q) := S.map e.symm.toEmbedding
  let L := (Finset.univ : Finset Q).powersetCard (j+1)
  have hB (S : Finset Q) : R (pre S) ≤ R S+1 := by
    have h := cost_le_completion F hm (pre S) a e (hc a)
    have hh : (pre S).map e.toEmbedding = S := map_inverse_cancel e S
    rw [hh] at h
    unfold R realCost
    exact_mod_cast h
  have hn : (∑ S ∈ L, (R S - R (pre S))) = 0 :=
    permutation_drift_sum_zero _ e.symm (map_univ_perm e.symm) R (j+1)
  refine layerMarginal_grounded Finset.univ z (Finset.mem_univ z) j
    (by simpa using hj) R (fun S => R (pre S)) ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib] at hn ⊢
    linarith
  · intro S hS
    linarith [hB S]
  · intro S hS
    have hs : liveImage F [a] (pre S) ⊆ S.erase z := by
      intro y hy
      obtain ⟨x,hx,he⟩ := (mem_liveImage F [a] (pre S) y).mp hy
      have hd : F a x = some y := he
      obtain ⟨u,hu,hux⟩ := Finset.mem_map.mp hx
      have hEq : e x = u := by rw [← hux]; exact e.apply_symm_apply u
      apply Finset.mem_erase.mpr
      exact ⟨fun hyz => ha x (hyz ▸ hd), ((hc a x y hd).symm.trans hEq).symm ▸ hu⟩
    have hh := (bellman F hm (pre S) a).trans
      (Nat.add_le_add_right (cost_mono F hm hs) 1)
    change (cost F (pre S) : ℝ) ≤ 1 + (cost F (S.erase z) : ℝ)
    rw [add_comm]
    exact_mod_cast hh

end Finite
end TruthMines.Results.EDSFixedAlphabet.Grounding
