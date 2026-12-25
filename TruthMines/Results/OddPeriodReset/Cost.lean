module

public import TruthMines.Results.OddPeriodReset.Machine

@[expose] public section

/-!
# Charging one unit per letter

Start one point at each position. Live points stay at distinct
positions. Charge each point k minus its progress, with one more
unit if it is outside the path. A can reduce this cost only at zero.
B can reduce it only at the unique position translating to zero.
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.OddPeriodReset

variable {d k : ℕ} [NeZero d]

def cost (x : State d k) := k - level x + if loc x = 0 then 0 else 1

def gate (d : ℕ) (b : Bool) : Posn d := if b then -unitVec d else 0

private lemma one_step (x : State d k) (b : Bool) :
    cost x ≤ cost ((machine d k).step x b) +
      (if x ≠ sink d k ∧ loc x = gate d b then 1 else 0) := by
  by_cases hx : x = sink d k
  · simp [hx]
  cases b
  · by_cases he : loc x = 0
    · simp [cost,machine,gate,hx,he]
      omega
    have hr : rotate (loc x) ≠ 0 := fun h => he (rotate_inj h)
    simp [cost,machine,gate,hx,he,hr,off_path he]
  have he : loc x + unitVec d = 0 ↔ loc x = -unitVec d := add_eq_zero_iff_eq_neg
  by_cases ha : loc x = -unitVec d <;> simp [cost,machine,gate,hx,he,ha] <;> split_ifs <;> omega

def point (k : ℕ) (w : List Bool) (x : Posn d) :=
  (machine d k).eval (home x) w

def total (d k : ℕ) [NeZero d] (w : List Bool) :=
  ∑ x : Posn d, cost (point k w x)

lemma capacity (k : ℕ) (w : List Bool) {f : Posn d → Posn d} (hi : Function.Injective f) (z : Posn d) :
    (∑ x : Posn d, if point k w x ≠ sink d k ∧ f (loc (point k w x)) = z
      then 1 else 0) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hl,he⟩ := (mem_filter.mp hx).2
  obtain ⟨hr,hf⟩ := (mem_filter.mp hy).2
  unfold point at hl he hr hf
  rw [slot_eval hl,loc_home] at he
  rw [slot_eval hr,loc_home] at hf
  exact slots_inj w (hi (he.trans hf.symm))

lemma point_step (k : ℕ) (w : List Bool) (b : Bool) (x : Posn d) :
    point k (w++[b]) x = (machine d k).step (point k w x) b := by
  simp [point]

lemma total_step (d k : ℕ) [NeZero d] (w : List Bool) (b : Bool) :
    total d k w ≤ total d k (w++[b]) + 1 := by
  have hh := sum_le_sum (s := univ) (fun x _ => one_step (point (d := d) k w x) b)
  rw [sum_add_distrib] at hh
  unfold total
  simp only [point_step]
  exact hh.trans (Nat.add_le_add_left (capacity k w Function.injective_id (gate d b)) _)

lemma initial (d k : ℕ) [NeZero d] : total d k [] + 1 = 3^d * (k+1) := by
  have he (x : Posn d) : cost (point k [] x) + (if x = 0 then 1 else 0) = k+1 := by
    by_cases hx : x = 0 <;> simp [cost,point,hx]
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,sum_const,card_univ,positions_card,smul_eq_mul] at hh
  simpa only [total,sum_ite_eq',mem_univ,ite_true] using hh

def Busy (d k : ℕ) [NeZero d] (w : List Bool) :=
  ∃ x : Posn d, point k w x ≠ sink d k ∧ loc (point k w x) = 0

lemma idle_step {w : List Bool} (h : ¬ Busy d k w) :
    total d k w ≤ total d k (w++[false]) := by
  apply sum_le_sum
  intro x _
  rw [point_step]
  have hx : ¬(point k w x ≠ sink d k ∧ loc (point k w x) = 0) :=
    fun ht => h ⟨x,ht⟩
  simpa [gate,hx] using one_step (point k w x) false

private lemma unit_ne_zero (d : ℕ) : unitVec d ≠ 0 :=
  fun h => by simpa [unitVec] using congrFun h 0

lemma busy_step {w : List Bool} (h : Busy d k w) :
    total d k w ≤ total d k (w++[true]) := by
  obtain ⟨a,ha,ha'⟩ := h
  have hh (x : Posn d) : cost (point k w x) + (if a = x then 1 else 0) ≤
      cost (point k (w++[true]) x) +
        (if point k w x ≠ sink d k ∧ loc (point k w x) = gate d true then 1 else 0) := by
    rw [point_step]
    by_cases hx : a = x
    · subst x
      simp [cost,machine,ha,ha',gate,unit_ne_zero]
    rw [ite_eq_right hx,Nat.add_zero]
    exact one_step _ _
  have hs := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at hs
  have hcap := capacity k w Function.injective_id (gate d true)
  exact Nat.le_of_add_le_add_right
    (hs.trans (Nat.add_le_add_left hcap _))

end TruthMines.Results.OddPeriodReset
