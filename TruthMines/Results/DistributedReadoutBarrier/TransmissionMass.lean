module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Transmission
public import TruthMines.Results.DistributedReadoutBarrier.PacketGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Maximally mixed checked systems and disjoint translates bound the exceptional mass. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


variable {k j owner : ℕ}

namespace Translates

omit [DecidableEq β] in
private theorem weight (C : Translates β k) (s : β → Bool) (v : β → ℂ) :
    sector s (C.filter v) =
      ‖C.scale‖^2 * sector s v + (1-‖C.scale‖^2) * sector (both s C.clean) v := by
  unfold sector
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  cases ha : s b <;> cases hb : C.clean b <;>
    simp [both,filter,ha,hb,mul_pow]
  ring

omit [DecidableEq β] in
private theorem disjoint_sum (C : Translates β k) (x : β → ℂ) :
    ∑ a, sector (C.group a) x ≤ vectorNormSq x := by
  unfold sector vectorNormSq
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  cases he : C.label b with
  | none => simp [group, he]
  | some p => simp [group, he, eq_comm]

omit [DecidableEq β] in
public theorem counted {C : Translates β k} {s : β → Bool} {K : (β → ℂ) → Prop}
    (hc : C.flat s K) {x : β → ℂ} (hx : K x) :
    8 * sector s x ≤ (1/(2:ℝ)^k)^2 * vectorNormSq x := by
  have eq (a) : sector s x = sector (C.group a) x := by
    obtain ⟨v,rfl,hh⟩ := hc x hx
    rw [weight, weight, (hh a).1, (hh a).2]
  have bound : (2:ℝ)^(2*k+3) * sector s x ≤ vectorNormSq x := by
    have h : (∑ _ : Fin (2^(2*k+3)), sector s x) ≤ vectorNormSq x := by
      exact (sum_congr rfl fun a _ => eq a).le.trans (disjoint_sum C x)
    simpa using h
  rw [pow_add, mul_comm 2 k, pow_mul] at bound
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  apply le_trans _ bound
  exact le_of_eq (by ring)

end Translates

@[expose] public def chargeAt (k j owner : ℕ) : ℝ := if j = owner then 1/(2:ℝ)^k else 0

public theorem row_charge (R : ChangeRow α β) {L M : Op α}
    (hc : R.transmission L M k j owner ∨ (L = M ∧ R.passive L)) :
    R.relates L M (chargeAt k j owner) := by
  refine ⟨by unfold chargeAt; split <;> positivity, ?_⟩
  apply Or.imp _ id hc
  rintro ⟨hL,hl,hM,hm,i,K,ρ,s,t,hρ,ht,hf,hc,h1,h2⟩
  refine ⟨hL,hl,hM,hm,i,K,ρ,s,t,hρ,ht,hf,?_,h1,h2⟩
  intro x hx
  rcases hc with rfl|⟨rfl,C,hC⟩
  · simp [sector,ChangeRow.rare]
    exact mul_nonneg (sq_nonneg _) (vnorm_nonneg _)
  · simp only [chargeAt, ite_true]
    exact Translates.counted hC hx

end
end TruthMines.Results.DistributedReadoutBarrier
