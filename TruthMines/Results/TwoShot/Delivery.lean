module

public import TruthMines.Results.TwoShot.Wires

/-!
# Reads and ordered delivery on a helper channel
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {p q e : P} {t a b s : ℕ}
    {j : Tag P} {v : Data P T} {k : (device P T).Key}

theorem past (h : Start L) (hb : t ≤ L.len)
    (he : ((L.mem t).regs k).2 ≠ Data.blank) :
    ∃ p a, a < t ∧ L.At p a (.write k ((L.mem t).regs k)) := by
  induction t with
  | zero => exact (he (h.1 k)).elim
  | succ t ih =>
    have step : (L.mem (t+1)).regs k = (L.mem t).regs k ∨
        ∃ p, L.At p t (.write k ((L.mem (t+1)).regs k)) := by
      rw [L.step t hb]
      cases u : L.evt t with
      | none => exact .inl rfl
      | some a =>
        obtain ⟨p,c⟩ := a
        cases c with
        | read => exact .inl rfl
        | post => left; simp [Call.eval]; split <;> rfl
        | use => exact .inl rfl
        | write k' w =>
          by_cases eq : k = k'
          · subst k'
            right
            simp only [Call.eval,update_self]
            exact ⟨p,hb,u⟩
          · left; simp [Call.eval,eq]
    rcases step with r | ⟨p,hp⟩
    · rw [r] at he ⊢
      obtain ⟨i,a,ha,e⟩ := ih (by omega) he
      exact ⟨i,a,by omega,e⟩
    · exact ⟨p,t,by omega,hp⟩

theorem stored {w : (device P T).Msg} (h : L.At p s (.write k w))
    (no : ∀ t i v, L.At i t (.write k v) → v = w)
    (hs : s < t) (ht : t ≤ L.len) : (L.mem t).regs k = w := by
  induction t,hs using Nat.le_induction with
  | base =>
    rw [L.step s h.1,h.2]
    simp [Call.eval]
  | succ a _ ih =>
    rw [L.step a ht]
    specialize ih (by omega)
    cases e : L.evt a with
    | none => exact ih
    | some z =>
      obtain ⟨i,c⟩ := z
      cases c with
      | read => exact ih
      | post => simp [Call.eval]; split <;> exact ih
      | use => exact ih
      | write k' v =>
        by_cases eq : k = k'
        · subst k'; simp [Call.eval,no _ _ _ ⟨ht,e⟩]
        · simp [Call.eval,eq,ih]

noncomputable def channel (L : Log P T) (e : P) (j : Tag P) (t : ℕ) :=
  select j ((L.mem t).logs e)

@[simp] theorem select_nil (j : Tag P) :
    select (T := T) j [] = [] := rfl

theorem select_append (j k : Tag P) (l : List (P × Tag P × Data P T)) (r : P)
    (v : Data P T) :
    select j (l ++ [(r,k,v)]) = if k = j then select j l ++ [(r,v)] else select j l := by
  by_cases e : k = j <;> simp [select,List.filterMap_append,e]

theorem arrival (ht : t < L.len) (e : P) (j : Tag P) :
    channel L e j (t+1) = channel L e j t ∨
    ∃ p v, p ≠ e ∧ L.At p t (submit e j v) ∧
      channel L e j (t+1) = channel L e j t ++ [(p,v)] := by
  unfold channel
  rw [L.step t ht]
  cases u : L.evt t with
  | none => exact .inl rfl
  | some z =>
    obtain ⟨r,c⟩ := z
    cases c with
    | read | write | use => exact .inl rfl
    | post w m =>
      by_cases hw : r = w
      · left; simp [Call.eval,hw]
      by_cases he : e = w
      · subst w
        obtain ⟨k,v⟩ := m
        by_cases h : k = j
        · subst k
          right
          exact ⟨r,v,hw,⟨ht,u⟩,by simp [Call.eval,hw]; exact (select_append j j _ r v).trans (ite_eq_left rfl)⟩
        · left; simp [Call.eval,hw]; exact (select_append j k _ r v).trans (ite_eq_right h)
      · left; simp [Call.eval,hw,he]

theorem posted (h : L.At p t (submit e j v)) (hp : p ≠ e) :
    channel L e j (t+1) = channel L e j t ++ [(p,v)] := by
  unfold channel
  rw [L.step t h.1,h.2]
  simp [submit,Call.eval,hp]
  exact (select_append j j _ p v).trans (ite_eq_left rfl)

theorem grows (e : P) (j : Tag P) (hab : a ≤ b) (hb : b ≤ L.len) :
    channel L e j a <+: channel L e j b := by
  induction b,hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih =>
    specialize ih (by omega)
    rcases arrival hb e j with eq | ⟨p,v,_,_,eq⟩
    · rwa [eq]
    · rw [eq]; exact ih.trans (List.prefix_append _ _)

theorem came (h : Start L) (ht : t ≤ L.len) (hm : (p,v) ∈ channel L e j t) :
    p ≠ e ∧ ∃ a < t, L.At p a (submit e j v) := by
  induction t with
  | zero => simp [channel,h.2] at hm; exact False.elim (List.not_mem_nil hm)
  | succ t ih =>
    have prior (w : (p,v) ∈ channel L e j t) : p ≠ e ∧ ∃ a < t+1, L.At p a (submit e j v) := by
      obtain ⟨h,a,ha,h'⟩ := ih (by omega) w
      exact ⟨h,a,by omega,h'⟩
    rcases arrival ht e j with eq | ⟨q,w,hn,hq,eq⟩
    · exact prior (eq ▸ hm)
    · rw [eq,List.mem_append,List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact prior hm
      · cases hm; exact ⟨hn,t,by omega,hq⟩

theorem included (h : L.At p a (submit e j v)) (hp : p ≠ e)
    (hat : a < t) (ht : t ≤ L.len) : (p,v) ∈ channel L e j t :=
  (grows e j hat ht).subset (by rw [posted h hp]; simp)

noncomputable def electAt (L : Log P T) (e : P) (j : Tag P) (v : Data P T) (t : ℕ) :=
  elect j v ((L.mem t).logs e)

theorem elected (h : Start L) (ht : L.At p t (submit e j v)) (hp : p ≠ e) :
    ∃ q a, q ≠ e ∧ a ≤ t ∧ L.At q a (submit e j (electAt L e j v t)) := by
  unfold electAt elect
  change ∃ q a, q ≠ e ∧ a ≤ t ∧
    L.At q a (submit e j (((channel L e j t).head?.map Prod.snd).getD v))
  cases hx : channel L e j t with
  | nil => exact ⟨p,t,hp,le_rfl,ht⟩
  | cons z l =>
    obtain ⟨q,w⟩ := z
    obtain ⟨ne,a,ha,he⟩ := came (p := q) (v := w) h ht.1.le (by rw [hx]; simp)
    exact ⟨q,a,ne,ha.le,he⟩

theorem unanimous {w : Data P T} (ht : L.At p t (submit e j v)) (hp : p ≠ e)
    (hs : L.At q s (submit e j w)) (hq : q ≠ e) :
    electAt L e j v t = electAt L e j w s := by
  have compute {p : P} {t : ℕ} {v : Data P T}
      (h : L.At p t (submit e j v)) (he : p ≠ e) :
      some (electAt L e j v t) = (channel L e j L.len).head?.map Prod.snd := by
    obtain ⟨l,hl⟩ := grows e j (a := t+1) h.1 le_rfl
    rw [posted h he] at hl
    rw [← hl]
    unfold electAt elect
    change some (((channel L e j t).head?.map Prod.snd).getD v) = _
    cases channel L e j t <;> rfl
  exact Option.some.inj ((compute ht hp).trans (compute hs hq).symm)

end Wire

end TruthMines.Results.TwoShot
