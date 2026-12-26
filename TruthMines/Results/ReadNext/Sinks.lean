module

public import TruthMines.Results.ReadNext.Batches
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A stable caller at a sink of the written addresses
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

variable {P A W D S : Type} {E : A → A → Prop} [DecidableEq A]
  {M : Program P D S E W} {i j : Event P A W} {x y : A} {w v : W}

theorem unaffected (hi : i.2 = some (x,w)) (hj : j.2 = some (y,v))
    (no : ¬ E x y) : M.machine.Unaffected i j := by
  intro q u f eq hu m
  change (M.op i.1 q).encode = _ at eq
  cases ho : M.op i.1 q <;> rw [ho] at eq
  · contradiction
  · obtain ⟨l,h⟩ := hu
    rw [hi,← (Action.act.inj eq).1] at h
    contradiction
  case post a t r =>
    obtain ⟨l,h⟩ := hu
    rw [hi,← (Action.act.inj eq).1] at h
    cases h
    rw [← (Action.act.inj eq).2]
    apply congrArg r
    funext b e
    have ne : b ≠ y := by rintro rfl; exact no e
    simp [Protocol.effect,Program.machine,change,hj,ne]

def written (s : Finset (Event P A W)) : Finset A :=
  s.biUnion fun i => i.2.toFinset.image Prod.fst

variable {s : Finset (Event P A W)}

theorem mem_written : x ∈ written s ↔ ∃ e ∈ s, ∃ t, e.2 = some (x,t) := by
  simp only [written,mem_biUnion,mem_image,Option.mem_toFinset,Option.mem_def]
  constructor
  · rintro ⟨i,hi,⟨a,t⟩,h,rfl⟩
    exact ⟨i,hi,t,h⟩
  rintro ⟨i,hi,t,h⟩
  exact ⟨i,hi,(x,t),h,rfl⟩

theorem written_card (s : Finset (Event P A W)) : (written s).card ≤ s.card := by
  refine card_biUnion_le.trans ?_
  apply le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
  intro i _
  exact card_image_le.trans (by cases i.2 <;> simp)

variable [LinearOrder P]

theorem stable_sink (hx : x ∈ written s) (h : ∀ b ∈ written s, ¬ E x b) :
    ∃ i ∈ s, M.machine.Stable (plan M) s i := by
  let T := s.filter (fun i => ∃ t, i.2 = some (x,t))
  obtain ⟨b,hb,hw⟩ := mem_written.mp hx
  obtain ⟨i,hi,maxi⟩ := exists_max_image T Prod.fst ⟨b,mem_filter.mpr ⟨hb,hw⟩⟩
  obtain ⟨his,w,iw⟩ := mem_filter.mp hi
  refine ⟨i,his,?_⟩
  intro j hj _
  constructor
  · change ¬prior i j
    rintro ⟨a,u,ha,hn|⟨v,hv,lt⟩⟩
    · rw [iw] at hn; contradiction
    rw [iw] at hv
    cases hv
    exact (not_lt.mpr (maxi j (mem_filter.mpr ⟨hj,u,ha⟩))) lt
  cases he : j.2 with
  | none => exact fun _ _ _ _ _ _ => by rw [idle he]
  | some p =>
    obtain ⟨a,u⟩ := p
    exact unaffected iw he (h a (mem_written.mpr ⟨j,hj,u,he⟩))

theorem stable_small {d : ℕ} (bound : NoShort E d) (hs : s.Nonempty)
    (lt : s.card < d) : ∃ i ∈ s, M.machine.Stable (plan M) s i := by
  rcases (written s).eq_empty_or_nonempty with emp|ne
  · obtain ⟨i,hi⟩ := hs
    refine ⟨i,hi,?_⟩
    intro j hj _
    have hj0 : j.2 = none := by
      cases h : j.2 with
      | none => rfl
      | some p =>
        obtain ⟨x,v⟩ := p
        have : x ∈ written s := mem_written.mpr ⟨j,hj,v,h⟩
        simp [emp] at this
    refine ⟨?_,fun _ _ _ _ _ _ => by rw [idle hj0]⟩
    rintro ⟨a,t,e,_⟩
    rw [hj0] at e
    contradiction
  obtain ⟨x,hx,h⟩ := bound _ ne ((written_card s).trans_lt lt)
  exact stable_sink hx h

end TruthMines.Results.ReadNext
