module

public import TruthMines.Results.StrictCircle.Expansion
public import TruthMines.Results.FractionalSpectrum.Conversions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The part of a comparison landing in a single output copy.
For each rounded output word choose one preimage. Its confusable
neighbors inject into a product of three-letter input neighborhoods. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon TruthMines.Results.FractionalSpectrum Real
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {I : Type}

def linked (x y : Vec n) := ∀ i, Close (x i) (y i)

structure Block (I : Type) (n : ℕ) where
  tag : I → ℕ
  src : I → Vec n
  exactInput : ∀ x y, tag x = tag y → src x = src y → x = y
  dst : I → Vec n
  level : I → Fin n → ℝ
  reflect : ∀ x y, (∀ i, Close (dst x i) (dst y i) ∨
    Miss (dst x i) (dst y i) (level x i) (level y i)) →
      tag x = tag y ∧ linked (src x) (src y)

theorem weight_one (a b : Site) (u v : ℝ) :
    weight 1 a b u v = flag (Close a b ∨ Miss a b u v) := by
  by_cases e : Miss a b u v
  · simp [weight,flag,e,far_not_close _ _ e.1]
  · simp [weight,flag,e]

theorem close_card (a : Site) : #(univ.filter (Close a)) = 3 := by revert a; decide

theorem prod_flag (P : Fin n → Prop) : (∏ i, flag (P i)) = flag (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [flag,h]
  rw [show flag (∀ i, P i) = 0 by simp [flag,h]]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [flag,hi])

namespace Block

variable (B : Block I n)

theorem ordinary {x y : I} (e : linked (B.dst x) (B.dst y)) :
    B.tag x = B.tag y ∧ linked (B.src x) (B.src y) := B.reflect x y fun i => .inl (e i)

theorem inject_neighbors (x : I) {s : Finset I}
    (h : ∀ y ∈ s, B.tag x = B.tag y) : Set.InjOn B.src (↑s : Set I) :=
  fun y hy z hz => B.exactInput y z ((h y hy).symm.trans (h z hz))

variable [Fintype I]

def outputs := univ.image B.dst

theorem mem_outputs (y : Vec n) : y ∈ B.outputs ↔ ∃ x, B.dst x = y := by
  simp [outputs]

variable [Nonempty I]

theorem outputs_pos : B.outputs.Nonempty := univ_nonempty.image _

def select (y : Vec n) : I :=
  if h : y ∈ B.outputs then ((B.mem_outputs y).mp h).choose else Classical.arbitrary _

theorem section_eq {y : Vec n} (h : y ∈ B.outputs) : B.dst (B.select y) = y := by
  rw [select,dite_eq_left h]
  exact ((B.mem_outputs y).mp h).choose_spec

def offsets : Scores n := fun y => B.level (B.select y)

def around (x : Vec n) := B.outputs.filter fun y => ∀ i, Close (x i) (y i) ∨
  Miss (x i) (y i) (B.offsets x i) (B.offsets y i)

theorem neighbor {x y : Vec n} (hx : x ∈ B.outputs) (hy : y ∈ B.around x) :
    B.tag (B.select x) = B.tag (B.select y) ∧ linked (B.src (B.select x)) (B.src (B.select y)) := by
  obtain ⟨hy,p⟩ := mem_filter.mp hy
  apply B.reflect
  rw [B.section_eq hx, B.section_eq hy]
  exact p

theorem around_card {x : Vec n} (hx : x ∈ B.outputs) : #(B.around x) ≤ 3^n := by
  have inj : Set.InjOn (B.src ∘ B.select) (↑(B.around x) : Set (Vec n)) := by
    intro y hy z hz e
    have q := B.exactInput (B.select y) (B.select z)
      ((B.neighbor hx hy).1.symm.trans (B.neighbor hx hz).1) e
    exact (B.section_eq (mem_filter.mp hy).1).symm.trans
      ((congrArg B.dst q).trans (B.section_eq (mem_filter.mp hz).1))
  refine (size_product inj).trans ?_
  rw [show (3:ℕ)^n = ∏ _i : Fin n, (3:ℕ) by simp]
  apply prod_le_prod
  intro i _
  rw [← close_card (B.src (B.select x) i)]
  apply card_le_card
  intro a ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨mem_univ _,(B.neighbor hx hy).2 i⟩

theorem pairs_upper : pairsAt B.outputs B.outputs B.offsets B.offsets 1 ≤ 1 := by
  have e (x : Vec n) : (∑ y, term B.outputs B.outputs B.offsets B.offsets 1 x y) ≤ (3:ℝ)^n := by
    by_cases hx : x ∈ B.outputs
    · have h (y : Vec n) : term B.outputs B.outputs B.offsets B.offsets 1 x y =
          if y ∈ B.around x then 1 else 0 := by
        simp only [term,event,bit,weight_one,prod_flag,around,mem_filter]
        unfold flag
        by_cases hy : y ∈ B.outputs <;> simp [hx,hy]
      simp_rw [h]
      rw [← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast B.around_card hx
    simp [term,event,bit,hx]
  rw [pairsAt,totalPairs,div_le_iff₀ (by positivity),one_mul]
  refine (sum_le_sum (fun x _ => e x)).trans (le_of_eq ?_)
  rw [sum_const,card_univ,card_word,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  norm_num

theorem outputs_bound {k : ℕ} {r c : ℝ} (h : Tuning k r c) :
    (1+c)^n * mass B.outputs ^ (4*k) ≤ 1 :=
  (many_pairs h _ B.offsets).trans B.pairs_upper

end Block

end TruthMines.Results.StrictCircle
