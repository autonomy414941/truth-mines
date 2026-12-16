import TruthMines.OddPeriodReset.Machine
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Lifting the odd period bound through the path

Order the states in each fiber by progress, and put the sink above
every state. Both letters respect this partial order. After 3d copies
of a word every state is comparable to its image. A periodic point of
an order-preserving map cannot move to a distinct comparable point.
-/

open Function TruthMines.CernyCubicResetBound

namespace TruthMines.OddPeriodReset

private lemma cycle {X : Type*} (R : X → X → Prop) (f : X → X) {x : X} {m : ℕ}
    (ht : ∀ {a b c}, R a b → R b c → R a c)
    (hf : ∀ {a b}, R a b → R (f a) (f b))
    (hm : 0 < m) (hp : IsPeriodicPt f m x) (h : R x (f x)) : R (f x) x ∨ f x = x := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  have he : f^[j+1] x = x := hp
  rcases j with _|i
  · exact .inr he
  have hh (n : ℕ) : R x (f^[n+1] x) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [iterate_succ_apply' f (n+1)]
      exact ht h (hf ih)
  have hc := hf (hh i)
  rw [← iterate_succ_apply' f (i+1) x,he] at hc
  exact .inl hc

variable {d k m : ℕ} {x y z : State d k}

private def Below (x y : State d k) :=
  y = sink d k ∨ loc x = loc y ∧ level x ≤ level y

private lemma top (h : Below (sink d k) x) : x = sink d k := by
  rcases h with he|⟨he,hp⟩
  · exact he
  exact state_ext he.symm (le_antisymm (level_le x) hp)

private lemma trans (h : Below x y) (g : Below y z) : Below x z := by
  rcases h with rfl|⟨he,hp⟩
  · exact .inl (top g)
  rcases g with rfl|⟨he',hp'⟩
  · exact .inl rfl
  exact .inr ⟨he.trans he',hp.trans hp'⟩

private lemma unique (h : Below x y) (g : Below y x) : x = y := by
  rcases h with rfl|⟨he,hp⟩
  · exact top g
  rcases g with rfl|⟨he',hp'⟩
  · exact (top (.inr ⟨he,hp⟩)).symm
  exact state_ext he (le_antisymm hp hp')

variable [NeZero d]

private lemma respect (h : Below x y) (b : Bool) :
    Below ((machine d k).step x b) ((machine d k).step y b) := by
  by_cases hy : y = sink d k
  · exact .inl (by simp [hy])
  have hx : x ≠ sink d k := fun he => hy (top (he ▸ h))
  obtain ⟨he,hp⟩ := h.resolve_left hy
  right
  refine ⟨by rw [slot_step hx,slot_step hy,he],?_⟩
  cases b <;> by_cases hz : loc y = 0 <;> simp [machine,hx,hy,he,hz]
  exact Or.inr hp

private lemma respects (h : Below x y) (w : List Bool) :
    Below ((machine d k).eval x w) ((machine d k).eval y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons b w ih => exact ih (respect h b)

def act (d k : ℕ) [NeZero d] (w : List Bool) (x : State d k) := (machine d k).eval x w

private lemma projection (w : List Bool) (m : ℕ) (h : (act d k w)^[m] x ≠ sink d k) :
    loc ((act d k w)^[m] x) = (fun z => (slots d).eval z w)^[m] (loc x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply'] at h ⊢
    have hh : (act d k w)^[m] x ≠ sink d k := fun he => h (by rw [he]; exact sink_eval w)
    rw [show loc (act d k w ((act d k w)^[m] x)) = _ from slot_eval h,ih hh,
      iterate_succ_apply']

theorem period (w : List Bool) (hm : 0 < m) (hp : IsPeriodicPt (act d k w) m x) :
    IsPeriodicPt (act d k w) (3*d) x := by
  let f := (act d k w)^[3*d]
  have hf {u v} (h : Below u v) : Below (f u) (f v) := by
    unfold f
    generalize 3*d = r
    induction r with
    | zero => exact h
    | succ r ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact respects ih w
  have he : Below x (f x) ∨ Below (f x) x := by
    by_cases hz : f x = sink d k
    · exact .inl (.inl hz)
    have hh : loc (f x) = loc x := (projection w (3*d) hz).trans (slots_power w _)
    rcases le_total (level x) (level (f x)) with ha|hb
    · exact .inl (.inr ⟨hh.symm,ha⟩)
    exact .inr (.inr ⟨hh,hb⟩)
  have hper : IsPeriodicPt f m x := hp.iterate (3*d)
  change f x = x
  rcases he with ha|ha
  · exact (cycle Below f trans hf hm hper ha).elim (fun h => unique h ha) id
  exact (cycle (fun a b => Below b a) f (fun a b => trans b a) (fun h => hf h)
    hm hper ha).elim (fun h => unique ha h) id

lemma no_involution (hd : Odd d) (w : List Bool) (x : State d k)
    (h : (machine d k).eval ((machine d k).eval x w) w = x) : (machine d k).eval x w = x := by
  have hp : IsPeriodicPt (act d k w) 2 x := h
  have hh := hp.gcd (period w (by decide) hp)
  have hc : Nat.Coprime 2 (3*d) := Nat.coprime_two_left.mpr ((by decide : Odd 3).mul hd)
  rw [hc.gcd_eq_one] at hh
  exact hh

end TruthMines.OddPeriodReset
