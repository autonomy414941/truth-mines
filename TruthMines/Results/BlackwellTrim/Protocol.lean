module

public import TruthMines.Results.BlackwellTrim.Finish

/-!
# A fixed-length protocol with early disclosure

The initial union is public. Each branch has a single time
allowance including the partial exchange and the final tests.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open Finset Real Feedback
open scoped Classical BigOperators
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {n m j k t : ℕ}

theorem branch [Nonempty (Msg n m)] (q : Slots n j k) (U : SetOf n)
    (hu : U.card = m+j) (hj : j ≤ m) (hk : k ≤ j)
    (hr : ResolveLabels (Msg n m) (bound n m j k) t) :
    On (fun a b : Msg n m ↦ block a ∪ block b = U) (t+(m-j+2*k)) := by
  obtain ⟨f,g,ht,he⟩ := exchange q U hu hr
  let dec (z : Msg n m × Label n j k) (w : Word Bool (m-j+2*k)) :=
    if h : ∃ b, block z.1 ∪ block b = U ∧ label q U b = z.2 ∧ transcript q U z.1 b = w then
      h.choose else z.1
  have hd (a b : Msg n m) (h : block a ∪ block b = U) :
      dec (a,label q U b) (transcript q U a b) = b := by
    have hh : ∃ c, block a ∪ block c = U ∧ label q U c = label q U b ∧
        transcript q U a c = transcript q U a b := ⟨b,h,rfl,rfl⟩
    rw [show dec (a,label q U b) (transcript q U a b) = hh.choose by
      simp only [dec,dite_eq_left hh]]
    exact identify q U hu hj hk hh.choose_spec.1 h hh.choose_spec.2.1 hh.choose_spec.2.2
  have hw := (ht.post Prod.mk Prod.mk).thenDo
    ((talk_word _ (send q U) (send q U)).post dec dec)
  refine ⟨_,_,hw,fun a b h ↦ ?_⟩
  obtain ⟨ha,hb⟩ := he a b h
  rw [ha,hb]
  have hc : transcript q U a b = transcript q U b a := by
    funext v
    exact Bool.and_comm ..
  exact ⟨hd a b h,show dec (b,label q U a) (transcript q U a b) = a by
    rw [hc,hd b a ((union_comm ..).trans h)]⟩

theorem construct [Nonempty (Msg n m)]
    (h : ∀ j ≤ m, ∃ k ≤ j, ∃ l, l+(m-j+2*k) ≤ t ∧
      ResolveLabels (Msg n m) (bound n m j k) l) : Exact (Msg n m) (n+t) := by
  apply Exact.of_on
  rw [← show (univ : SetOf n).card+t = n+t by simp]
  refine announce (fun _ _ : Msg n m ↦ True) (univ : SetOf n) block (fun _ ↦ subset_univ _) ?_
  intro U
  by_cases hu : m ≤ U.card ∧ U.card ≤ m+m
  · let j := U.card-m
    have hj : j ≤ m := by unfold j; omega
    have hs : U.card = m+j := by unfold j; omega
    obtain ⟨k,hk,l,hl,hr⟩ := h j hj
    obtain ⟨q⟩ := slots_exist n hk
    obtain ⟨f,g,ht,he⟩ := (branch q U hs hj hk hr).mono hl
    exact ⟨f,g,ht,fun a b hh ↦ he a b hh.2⟩
  refine ⟨_,_,Feedback.extend (Talk.done (id : Msg n m → _) id) (Nat.zero_le _),
    fun a b hh ↦ (hu ?_).elim⟩
  rw [← hh.2]
  constructor
  · simpa only [size] using card_le_card (subset_union_left (s₁ := block a) (s₂ := block b))
  simpa only [size] using card_union_le (block a) (block b)

end TruthMines.BMC.Payload.Trim
