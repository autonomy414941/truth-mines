module

public import TruthMines.Results.TwoShotSeparation.Diagonal

/-!
# Separate upper bounds on the two-shot consensus numbers
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type} {T : Object}

theorem third (x : Contest P T) {i j p : P} (h : i ≠ j) (hi : p ≠ i) (hj : p ≠ j) :
    View x p (x.team i) (nextState x p (nextState x j (nextState x i x.start)))
      (returned x p (nextState x j (nextState x i x.start))) := by
  let r : Replies P T :=
    update (update (fun _ => returned x i x.start) j (returned x j (nextState x i x.start)))
      p (returned x p (nextState x j (nextState x i x.start)))
  refine ⟨insert p (insert j (insert i ∅)),r,by simp,by simp [r],?_⟩
  intro _ _ _
  refine .first (.first (.first .nil i (by simp) (fun _ => rfl) ?_)
    j (by simp [h.symm]) (by simp) ?_) p (by simp [hi,hj]) (by
      intro he
      have hm : j ∈ insert j (insert i (∅ : Set P)) := by simp
      rw [he] at hm; exact False.elim hm) ?_
  · simp [r,hi.symm,h,returned]
  · simp [r,hj.symm,returned,nextState]
  · simp [r,returned,nextState]

theorem pair_comm (x : Contest P pair) (i j : P) :
    nextState x j (nextState x i x.start) = nextState x i (nextState x j x.start) := by
  generalize hs : x.start = s
  change Slot at s
  cases s <;> rfl

theorem no_pair_pass [Fintype P] (hP : 2 < Fintype.card P) : ¬Pass P pair := by
  rintro ⟨x,f,h⟩
  obtain ⟨i,hi⟩ := x.onto true
  obtain ⟨j,hj⟩ := x.onto false
  have ht : x.team i ≠ x.team j := by simp [hi,hj]
  have hij := ne_of_apply_ne _ ht
  have hp : ∃ p, p ≠ i ∧ p ≠ j := by
    by_contra! h
    have hu : ({i,j} : Finset P) = Finset.univ := Finset.eq_univ_of_forall (by
      intro p
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h p))
    have hc : ({i,j} : Finset P).card ≤ 2 := Finset.card_le_two
    rw [hu,Finset.card_univ] at hc
    omega
  obtain ⟨p,hpi,hpj⟩ := hp
  have ha := third x hij hpi hpj
  have hb := third x hij.symm hpj hpi
  rw [pair_comm x i j] at ha
  exact distinguish (r := fun _ => _) h ht ha hb rfl

theorem gate_limit [Fintype P] (hP : 1 < Fintype.card P) : ¬CanSolve P {gate} := by
  intro h
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (α := Bool) (β := P) (by simp; omega)
  obtain ⟨T,ht,hT⟩ := h.subtest j.injective
  obtain rfl : T = gate := ht
  exact no_gate_pass hT

theorem pair_limit [Fintype P] (hP : 2 < Fintype.card P) : ¬CanSolve P {pair} := by
  intro h
  let : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨T,ht,hT⟩ := h.subtest (injective_id (α := P))
  obtain rfl : T = pair := ht
  exact no_pair_pass hP hT

end TruthMines.Results.TwoShotSeparation
