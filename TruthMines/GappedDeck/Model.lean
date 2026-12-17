module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Finset.Sigma

/-!
# The deck of subsequences with no adjacent positions
-/

@[expose] public section

namespace TruthMines.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

/-- Positions preceding i with a gap of at least two, listed from nearest
to farthest. At each step any index from 0 through i−2 may be used. -/
def choices : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | i, j+1 => ((range (i-1)).sigma fun a => choices a j).image (fun p => p.1 :: p.2)

lemma length_choices {x' : List ℕ} (hu : x' ∈ choices i j) : (x' : List ℕ).length = j := by
  induction j generalizing i x' with
  | zero => simp [choices] at hu; simp [hu]
  | succ j ih =>
    rw [choices] at hu
    obtain ⟨⟨a,u⟩,ha,rfl⟩ := mem_image.mp hu
    exact congrArg Nat.succ (ih (mem_sigma.mp ha).2)

lemma sum_choose (j n : ℕ) :
    ∑ i ∈ range n, (i-j).choose j = (n-j).choose (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : j ≤ n
    · rw [show n+1-j = (n-j).succ by omega,Nat.choose_succ_succ,add_comm]
    rw [Nat.choose_eq_zero_of_lt (by omega : n-j < j),
      Nat.choose_eq_zero_of_lt (by omega : n-j < j+1),
      Nat.choose_eq_zero_of_lt (by omega : n+1-j < j+1),zero_add]

lemma choices_card (i j : ℕ) : (choices i j).card = (i-j).choose j := by
  induction j generalizing i with
  | zero => simp [choices]
  | succ j ih =>
    rw [choices,card_image_of_injective,card_sigma]
    · simp only [ih,sum_choose,show i-1-j = i-(j+1) by omega]
    intro a b he
    cases a
    cases b
    simpa using he

/-- The sum of a test over the cards of size j+1+t. Position i is the
(j+1)-st selected index. Reflecting the choices to the right about the
last position N gives the indices following i in increasing order. -/
def deck (N j t : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) :=
  ∑ i ∈ range (N+1), ∑ u ∈ choices i j, ∑ v ∈ choices (N-i) t,
    F ((u.reverse.map x) ++ x i :: v.map (fun b => x (N-b)))

/-- Equality as multisets is expressed by equality against every test on
the selected word. No positions or gap sizes are returned to the test. -/
def SameDeck (N k : ℕ) (x y : ℕ → Bool) :=
  ∀ j t : ℕ, j+t < k → ∀ F, deck N j t x F = deck N j t y F

def bit (b : Bool) : ℝ := if b then 1 else 0
def delta (x y : ℕ → Bool) (i : ℕ) := bit (x i) - bit (y i)
def count (j i : ℕ) : ℝ := (i-j).choose j

def dot (N : ℕ) (d f : ℕ → ℝ) := ∑ i ∈ range (N+1), d i * f i

def Moments (N k : ℕ) (d : ℕ → ℝ) :=
  ∀ j t : ℕ, j+t < k → dot N d (fun i => count j i * count t (N-i)) = 0

def readAt (j : ℕ) (w : List Bool) := bit (w[j]?.getD false)

lemma read_sum (N j t : ℕ) (x : ℕ → Bool) :
    deck N j t x (readAt j) =
      ∑ i ∈ range (N+1), bit (x i) * (count j i * count t (N-i)) := by
  apply sum_congr rfl
  intro i _
  have he (u : List ℕ) (hu : u ∈ choices i j) (v : List ℕ) :
      readAt j (u.reverse.map x ++ x i :: v.map (fun b => x (N-b))) = bit (x i) := by
    have hh : (u.reverse.map x).length = j := by simp [length_choices hu]
    rw [readAt,List.getElem?_append_right hh.le,hh,Nat.sub_self]
    rfl
  rw [sum_congr rfl (fun u hu => sum_congr rfl (fun v _ => he u hu v))]
  simp only [sum_const,nsmul_eq_mul,choices_card,count]
  ring

lemma SameDeck.moments (h : SameDeck N k x y) : Moments N k (delta x y) := by
  intro j t hj
  have he := h j t hj (readAt j)
  rw [read_sum,read_sum] at he
  simp only [dot,delta,sub_mul,sum_sub_distrib,he,sub_self]

end

end TruthMines.GappedDeck
