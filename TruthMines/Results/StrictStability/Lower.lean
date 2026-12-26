module

public import TruthMines.Results.StrictStability.Reading
public import TruthMines.Results.StrictStability.Global

/-! All words read on a genuine paperfolding clock have a uniform
lower score. Boundary losses are summable along the sequence of squared
scales. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem shave (w : Word) : ∃ v t : Word, w = v++t ∧ Even v.length ∧ t.length ≤ 1 := by
  let k := 2*(w.length/2)
  have he : k ≤ w.length := by unfold k; omega
  refine ⟨w.take k,w.drop k,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_take,min_eq_left he]
    exact even_two_mul _
  rw [List.length_drop]
  unfold k
  omega

theorem legal_unpad {n : ℕ} {w : Word} (h : Legal (n+1) w) :
    ∃ (p : Word) (a : Bool) (v t : Word), w = p ++ pad a v ++ t ∧
      p.length ≤ 1 ∧ t.length ≤ 1 ∧ Legal n v := by
  obtain ⟨x,b,h⟩ := h
  have aux (u : Word) (y : Z) (hu : Spells (n+1) b (2*y) u) :
      ∃ (a : Bool) (v t : Word), u = pad a v ++ t ∧ t.length ≤ 1 ∧ Legal n v := by
    obtain ⟨v,t,rfl,hv,ht⟩ := shave u
    obtain ⟨e,he⟩ := odd_dir y
    obtain ⟨v',h₁,h₂⟩ := spells_unpad he rfl _ hv ((spells_append _ _ _ _ _).mp hu).1
    exact ⟨_,v',t,by rw [h₁],ht,_,_,h₂⟩
  rcases shift_parity x with ⟨y,rfl⟩|⟨y,hy⟩
  · obtain ⟨a,v,t,he,ht,hv⟩ := aux _ _ h
    exact ⟨[],a,v,t,he,by decide,ht,hv⟩
  cases w with
  | nil => exact ⟨[],false,[],[],rfl,by simp,by simp,legal_nil _⟩
  | cons i w =>
    have hh := h.2
    rw [hy] at hh
    obtain ⟨a,v,t,he,ht,hv⟩ := aux _ _ hh
    exact ⟨[i],a,v,t,congrArg (List.cons i) he,by simp,ht,hv⟩

namespace Fine

variable {C B δ s : ℝ} (h : Fine C B δ s)
include h

theorem single (p : Word) (hp : p.length ≤ 1) :
    |energy s p| ≤ budget C B*s := by
  have hp' : (p.length:ℝ) ≤ 1 := by exact_mod_cast hp
  have hc := h.scales.cpos
  have hb := h.scales.bpos
  have hs := h.pos
  refine (h.control.energy_bound p).trans ?_
  unfold budget
  linarith only [mul_le_mul_of_nonneg_right hp' (show 0 ≤ C*s by positivity),
    show 0 ≤ C*s by positivity,show 0 ≤ B*s by positivity]

theorem extend (p v t : Word) (hp : p.length ≤ 1) (ht : t.length ≤ 1) :
    energy s v - 4*(budget C B*s) ≤ energy s (p++v++t) := by
  linarith only [(abs_le.mp (h.quasi p v)).1,(abs_le.mp (h.quasi (p++v) t)).1,
    (abs_le.mp (h.single p hp)).1,(abs_le.mp (h.single t ht)).1]

theorem padded (a : Bool) (v : Word) :
    energy (s^2) v - 9*(budget C B*s) ≤ energy s (pad a v) := by
  let p : Word := if a then [false] else []
  let t : Word := if Even (p++v).length then [] else [false]
  have hp : p.length ≤ 1 := by unfold p; split <;> simp
  have ht : t.length ≤ 1 := by unfold t; split <;> simp
  have he : Even (p++v++t).length := by
    rw [List.length_append]
    unfold t
    split <;> simp only [List.length_nil,List.length_cons,Nat.add_zero,Nat.even_add_one] <;> assumption
  have hm := h.scale_cost _ he
  have hh : ∃ r q, pad false (p++v++t) = r ++ pad a v ++ q := by
    rw [pad_append,pad_append false p]
    have h₀ : (if Even p.length then false else !false) = a := by cases a <;> simp [p]
    rw [h₀]
    exact ⟨_,_,rfl⟩
  obtain ⟨r,q,hq⟩ := hh
  rw [hq] at hm
  have hs : s^2 ≤ s := pow_le_of_le_one h.pos.le h.le_one (by decide)
  linarith only [(abs_le.mp hm).1,h.sub_bound r (pad a v) q,h.square.extend p v t hp ht,
    mul_le_mul_of_nonneg_left hs h.budget_pos.le]

theorem legal_lower {n : ℕ} (w : Word) (hw : w.length ≤ 2^n) (hl : Legal n w) :
    -(26*(budget C B*s)) ≤ energy s w := by
  have hs := h.pos
  have hb := h.budget_pos
  induction n generalizing w s with
  | zero =>
    rw [pow_zero] at hw
    linarith only [(abs_le.mp (h.single w hw)).1,show 0 ≤ budget C B*s by positivity]
  | succ n ih =>
    obtain ⟨p,a,v,t,rfl,hp,ht,hv⟩ := legal_unpad hl
    rw [List.length_append,List.length_append,length_pad,pow_succ] at hw
    have hh : -(26*(budget C B*s^2)) ≤ energy (s^2) v :=
      ih h.square v (by omega) hv (by positivity)
    have h₂ : s^2 ≤ s/2 := by nlinarith [h.small]
    linarith only [h.extend p (pad a v) t hp ht,h.padded a v,hh,
      mul_le_mul_of_nonneg_left h₂ hb.le]

end Fine

end TruthMines.Results.StrictStability
