module

public import TruthMines.Results.BlackwellFeedback.Silence
public import TruthMines.Results.BlackwellFeedback.Resolve

/-!
# Two ways to finish after the union is known

When the union fits in the remaining budget, query intersection
membership throughout the union. For larger unions, each terminal
has few enough neighbors that it can use a shorter perfect code
on colors and then ask for distinguishing coordinates.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {m k t L : ℕ}

theorem intersection (U : Finset (Fin (3*m))) (hu : U.card ≤ k) :
    On (fun a b : Source m ↦ a.val ∪ b.val = U) k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥U) (β := Fin k) (by simpa)
  let send (a : Source m) (j : Fin k) := decide (∃ i : ↥U, e i = j ∧ i.val ∈ a.val)
  have he (a : Source m) (i : ↥U) : send a (e i) = decide (i.val ∈ a.val) := by
    simp [send,e.injective.eq_iff]
  let dec (a : Source m) (w : Word Bool k) :=
    if h : ∃ b : Source m, a.val ∪ b.val = U ∧ output (send a) (send b) = w then
      h.choose else a
  have hd (a b : Source m) (h : a.val ∪ b.val = U) :
      dec a (output (send a) (send b)) = b := by
    have hh : ∃ c : Source m, a.val ∪ c.val = U ∧
        output (send a) (send c) = output (send a) (send b) := ⟨b,h,rfl⟩
    rw [show dec a (output (send a) (send b)) = hh.choose by simp only [dec,dite_eq_left hh]]
    apply uniquely (hh.choose_spec.1.trans h.symm)
    ext i
    by_cases ha : i ∈ a.val
    · have hi : i ∈ U := h ▸ mem_union_left _ ha
      have hk := congrFun hh.choose_spec.2 (e ⟨i,hi⟩)
      simpa only [output,he,ha,decide_true, Bool.true_and,decide_eq_decide,mem_inter,true_and] using hk
    · simp [ha]
  refine ⟨_,_,(talk_word k send send).post dec dec,fun a b h ↦ ⟨hd a b h,?_⟩⟩
  have hw : output (send a) (send b) = output (send b) (send a) := by
    funext j
    exact Bool.and_comm ..
  change dec b (output (send a) (send b)) = a
  rw [hw]
  exact hd b a ((union_comm ..).trans h)

theorem finish {C : Type} [Fintype C] [Nonempty C] [NeZero (3*m)]
    (hc : Exact C k) (hr : (3*m)^(L*L) ≤ 2^t) (hv : L*L ≤ t)
    (hd : ∀ i, i + k ≤ 2*m →
      Fintype.card (Source m) * (m.choose i)^(L+1) < Fintype.card C ^ L)
    (U : Finset (Fin (3*m))) :
    On (fun a b : Source m ↦ a.val ∪ b.val = U) (k+4*t) := by
  let : Nonempty (Source m) := source_nonempty m
  rcases le_or_gt U.card k with hu|hu
  · exact (intersection U hu).mono (by omega)
  have hi : k < 2*m ∨ 2*m ≤ k := lt_or_ge k (2*m)
  rcases hi with hi|hi
  · obtain ⟨f,g,ht,he⟩ := by_bins silence silence_injective (neighbors U) (degree U)
      (hd (2*m-U.card) (by omega)) hc hr hv
    exact ⟨f,g,ht,fun a b hh ↦ he _ _ ⟨mem_neighbors.mpr hh,
      mem_neighbors.mpr ((union_comm ..).trans hh)⟩⟩
  · have he (a b : Source m) : a.val ∪ b.val ≠ U := by
      intro h
      have hh := card_union_add_card_inter a.val b.val
      rw [h,size,size] at hh
      omega
    exact ⟨_,_,Talk.extend (Talk.done (id : Source m → _) id) (Nat.zero_le _),
      fun a b hh ↦ (he a b hh).elim⟩

theorem construct {C : Type} [Fintype C] [Nonempty C] [NeZero (3*m)]
    (hc : Exact C k) (hr : (3*m)^(L*L) ≤ 2^t) (hv : L*L ≤ t)
    (hd : ∀ i, i + k ≤ 2*m →
      Fintype.card (Source m) * (m.choose i)^(L+1) < Fintype.card C ^ L) :
    Exact (Source m) (3*m+(k+4*t)) := by
  choose f g ht he using fun w : Word Bool (3*m) ↦ finish hc hr hv hd (zeros w)
  exact Exact.of_on ⟨_,_,Talk.cascade silence silence f g ht,
    fun a b _ ↦ he _ a b (zeros_output a b).symm⟩


end TruthMines.BMC.Feedback
