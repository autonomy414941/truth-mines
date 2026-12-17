module

public import TruthMines.Martin.Shifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # The first nonzero coefficient separates translates in the dual -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


def support (x : Word n) := insert n ((Finset.univ.filter fun i => x i = 1).image Fin.val)
def order (x : Word n) := (support x).min' ⟨n, by simp [support]⟩

theorem order_le (x : Word n) : order x ≤ n := Finset.min'_le _ _ (by simp [support])

theorem order_one (x : Word n) {i : Fin n} (hi : x i = 1) : order x ≤ i.val :=
  Finset.min'_le _ _ (by simp [support, hi, ← Fin.ext_iff])

theorem before {x : Word n} (i : Fin n) (hi : i.val < order x) : x i = 0 :=
  (bit_cases _).resolve_right (fun h => hi.not_ge (order_one x h))

theorem at_order (x : Word n) (h : order x < n) : x ⟨order x,h⟩ = 1 := by
  have hm : order x ∈ support x := Finset.min'_mem _ _
  simp only [support, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hm
  obtain ⟨i,⟨_,hi⟩,he⟩ := hm.resolve_left h.ne
  rwa [show (⟨order x,h⟩ : Fin n) = i from Fin.ext he.symm]

theorem order_eq_top (x : Word n) : order x = n ↔ x = 0 := by
  constructor
  · intro h
    funext j
    exact before j (h.symm ▸ j.isLt : j.val < order x)
  · rintro rfl
    by_contra hn
    have := at_order (0 : Word n) (lt_of_le_of_ne (order_le _) hn)
    simp at this

theorem order_adv {x y : Word n} (h : order x ≤ order y) (hx : order x < n)
    {t : ℕ} (ht : 0 < t) (h4 : t ≤ order x) :
    order (y + adv t x) + t = order x := by
  let k : Fin n := ⟨order x - t,by omega⟩
  have hk : k.val + t = order x := Nat.sub_add_cancel h4
  have hp : (y + adv t x) k = 1 := by
    simp [adv, before k (show k.val < order y by omega), hk, hx, at_order]
  have hu := order_one _ hp
  by_contra hn
  have hz : order (y + adv t x) + t < order x := by omega
  have hs : order (y + adv t x) < n := by omega
  let j : Fin n := ⟨_,hs⟩
  have hj : j.val + t < order x := hz
  have hh : adv t x j = 0 := by
    rw [adv, dite_eq_left (show j.val + t < n by omega)]
    exact before _ hj
  have hb : (y + adv t x) j = 1 := at_order _ hs
  simp [hh, before j (show j.val < order y by omega)] at hb

def pivot (d : Twin n) : Bool := decide (order (d true) ≤ order (d false))

theorem pivot_le (d : Twin n) : order (d (pivot d)) ≤ order (d (!pivot d)) := by
  by_cases h : order (d true) ≤ order (d false)
  · simp [pivot, h]
  · simp [pivot, h, le_of_not_ge h]

theorem pivot_lt (d : Twin n) (hd : d ≠ 0) : order (d (pivot d)) < n := by
  refine lt_of_le_of_ne (order_le _) fun he => hd ?_
  have h := pivot_le d
  have ht := order_le (d (!pivot d))
  have he' : order (d (!pivot d)) = n := by omega
  rw [order_eq_top] at he he'
  funext b
  cases h : pivot d <;> rw [h] at he he' <;> cases b <;> first | exact he | exact he'

def regular (n : ℕ) := Finset.univ.filter (fun d : Twin n => d ≠ 0 ∧ 4 ≤ order (d (pivot d)))
def move (p : Twin n × Fin 4) := dual (pivot p.1) (p.2.val+1) p.1

theorem move_gap {d : Twin n} (hd : d ∈ regular n) (j : Fin 4) :
    order (move (d,j) (!pivot d)) + (j.val+1) = order (move (d,j) (pivot d)) := by
  obtain ⟨hn,h4⟩ := (Finset.mem_filter.mp hd).2
  simp only [move, dual, ite_true, Bool.not_eq_self, ite_false]
  exact order_adv (pivot_le d) (pivot_lt d hn) (by omega) (by omega)

theorem move_ne {d : Twin n} (hd : d ∈ regular n) (j : Fin 4) :
    move (d,j) ≠ 0 := by
  intro h
  have hg := move_gap hd j
  rw [h] at hg
  simp at hg

theorem move_inj : InjOn (move (n:=n)) (↑(regular n ×ˢ (Finset.univ : Finset (Fin 4)))) := by
  rintro ⟨d,j⟩ hd ⟨e,k⟩ he h
  have hp := move_gap (d:=d) (Finset.mem_product.mp hd).1 j
  have hq := move_gap (d:=e) (Finset.mem_product.mp he).1 k
  rw [h] at hp
  have hi : pivot d = pivot e := by
    cases h₁ : pivot d <;> cases h₂ : pivot e <;> simp only [h₁,h₂,Bool.not_false,Bool.not_true] at hp hq ⊢ <;> omega
  rw [hi] at hp
  have hj : j = k := Fin.ext (by omega)
  subst k
  simp only [move,hi] at h
  exact Prod.ext ((dual_sq _ _).injective h) rfl

end TruthMines.Martin
