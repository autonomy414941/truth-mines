module

public import TruthMines.Results.MetricVoting.Four.Rows
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four ordered biases leave just one possible overlap

Two consecutive layers with only one intervening candidate can never require
separate inversions. If both are inverted there is an inversion across both.
The nonconsecutive layers can overlap by at most their smaller thickness. A
row with biases 0,1,1,2 accounts exactly for this overlap.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

/-- S contains the biases below a gap from s to t. -/
def Layer (x : C → ℝ) (S : Finset C) (s t : ℝ) : Prop :=
  (∀ a ∈ S, x a ≤ s) ∧ (∀ a ∉ S, t ≤ x a)

private theorem adjacent {x : C → ℝ} {S U : Finset C} {s t u H : ℝ} {r : Rank}
    (hH : 0 ≤ H) (h : ∀ i j, r i < r j → x i - x j ≤ H)
    (hs : Layer x S s t) (hu : Layer x U t u)
    {k : C} (hk : U = insert k S) :
    (t-s) * bad r univ S + (u-t) * bad r univ U ≤ H := by
  unfold bad
  split_ifs with h₁ h₂
  · obtain ⟨i,_,hi,j,hj,hij⟩ := h₁
    obtain ⟨l,_,hl,m,hm,hlm⟩ := h₂
    have hex : ∃ a ∉ U, ∃ b ∈ S, r a < r b := by
      by_cases hiu : i ∈ U
      · by_cases hms : m ∈ S
        · exact ⟨l,hl,m,hms,hlm⟩
        · rw [hk,mem_insert] at hiu hm
          have he : i = m := (hiu.resolve_right hi).trans (hm.resolve_right hms).symm
          exact ⟨l,hl,j,hj,hlm.trans (he ▸ hij)⟩
      · exact ⟨i,hiu,j,hj,hij⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hex
    push_cast
    linarith [hu.2 a ha, hs.1 b hb, h a b hab]
  · obtain ⟨a,_,ha,b,hb,hab⟩ := h₁
    push_cast
    linarith [hs.2 a ha, hs.1 b hb, h a b hab]
  · rename_i h₂
    obtain ⟨a,_,ha,b,hb,hab⟩ := h₂
    push_cast
    linarith [hu.2 a ha, hu.1 b hb, h a b hab]
  · simpa using hH

private theorem last_bad {r : Rank} (hr : Ordered r) (d : C) :
    bad r univ (univ.erase d) = if r d = 3 then 0 else 1 := by
  have he : (∃ j : C, j ≠ d ∧ r d < r j) ↔ r d ≠ 3 := by
    constructor
    · rintro ⟨j,_,hj⟩
      have h := hr.2 j
      omega
    · intro hd
      obtain ⟨j,hj⟩ := Ordered.has r hr 3
      have hh : r j = 3 := hj
      have h := hr.2 d
      exact ⟨j,fun he => hd (he ▸ hh),by omega⟩
  simp [bad,he]

private theorem split_gain {r : Rank} (hr : Ordered r) {a d : C} (had : a ≠ d) (j : C) :
    gain r a d j = win r {a} j + win r (univ.erase d) j := by
  have he : (∀ i ∈ univ.erase d, r i < r j) ↔ r d = 3 ∧ j = d := by
    constructor
    · intro h
      have hjd : j = d := by
        by_contra hn
        exact (lt_irrefl _) (h j (mem_erase.mpr ⟨hn,mem_univ _⟩))
      subst j
      obtain ⟨i,hi⟩ := Ordered.has r hr 3
      have hh : r i = 3 := hi
      have hd := hr.2 d
      by_cases hn : i = d
      · exact ⟨hn ▸ hh, rfl⟩
      have := h i (mem_erase.mpr ⟨hn,mem_univ _⟩)
      omega
    · rintro ⟨hd,rfl⟩ i hi
      have hn := mt (@hr.1 i j) (mem_erase.mp hi).1
      have hu := hr.2 i
      omega
  simp only [gain,win,he,mem_singleton,forall_eq,ne_eq,had,not_false_eq_true,true_and]

variable {x : C → ℝ} {a b c d : C} {A B D H : ℝ} {r : Rank}

/-- Four sorted labels, allowing ties in the bias values. -/
structure Levels (x : C → ℝ) (a b c d : C) (A B D : ℝ) : Prop where
  xa : x a = 0
  xb : x b = A
  xc : x c = B
  xd : x d = D
  hA : 0 ≤ A
  hB : A ≤ B
  hD : B ≤ D
  had : a ≠ d
  first : Layer x {a} 0 A
  pair : Layer x {a,b} A B
  triple : Layer x (univ.erase d) B D
  third : univ.erase d = insert c {a,b}

theorem levels_exist (x : C → ℝ) (hx : ∀ i, 0 ≤ x i) (h0 : ∃ i, x i = 0) :
    ∃ a b c d A B D, Levels x a b c d A B D := by
  let e := Tuple.sort x
  have hm : Monotone (x ∘ e) := Tuple.monotone_sort x
  have hl (i j : C) (hij : i ≤ j) : x (e i) ≤ x (e j) := hm hij
  have h₀ : x (e 0) = 0 := by
    obtain ⟨i,hi⟩ := h0
    obtain ⟨k,rfl⟩ := e.surjective i
    exact le_antisymm ((hl 0 k (Fin.zero_le k)).trans_eq hi) (hx _)
  have h₁ := hl 1 2 (by decide)
  have h₂ := hl 2 3 (by decide)
  have hn := hx (e 1)
  refine ⟨e 0,e 1,e 2,e 3,_,_,_,h₀,rfl,rfl,rfl,hn,h₁,h₂,
    e.injective.ne (by decide),?_,?_,?_,?_⟩
  · refine ⟨by simp [h₀],fun i hi => ?_⟩
    obtain ⟨l,rfl⟩ := e.surjective i
    exact hl 1 l (by fin_cases l <;> first | decide | simp at hi)
  · constructor
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [h₀,hn]
    intro i hi
    obtain ⟨l,rfl⟩ := e.surjective i
    exact hl 2 l (by fin_cases l <;> first | decide | norm_num at hi)
  · constructor
    · intro i hi
      obtain ⟨l,rfl⟩ := e.surjective i
      exact hl l 2 (by fin_cases l <;> first | decide | norm_num at hi)
    simp
  · ext i
    obtain ⟨l,rfl⟩ := e.surjective i
    simp only [mem_erase,mem_univ,mem_insert,mem_singleton,ne_eq,e.injective.eq_iff]
    fin_cases l <;> decide

private theorem charge (hs : Levels x a b c d A B D) (hr : Ordered r)
    (hH : 0 ≤ H) (h : ∀ i j, r i < r j → x i - x j ≤ H) :
    (A - min A (D-B)) * bad r univ {a} + (B-A) * bad r univ {a,b} +
    (D-B-min A (D-B)) * bad r univ (univ.erase d) +
    min A (D-B) * drop r a d ≤ H := by
  have h₁ := adjacent hH h hs.first hs.pair
    (k := b) (by ext; simp [or_comm])
  have h₂ := adjacent hH h hs.pair hs.triple hs.third
  have hmid : (bad r univ {a,b} : ℝ) ≤ 1 := by unfold bad; split <;> norm_num
  have hb : (B-A) * bad r univ {a,b} ≤ B-A :=
    mul_le_of_le_one_right (sub_nonneg.mpr hs.hB) hmid
  rw [first_bad hr, last_bad hr]
  rw [first_bad hr] at h₁
  rw [last_bad hr] at h₂
  simp only [drop,ite_eq_right hs.had]
  by_cases hda : r d < r a
  · have hD := h d a hda
    rw [hs.xd,hs.xa] at hD
    have hd := hr.2 a
    have hna : r a ≠ 0 := by omega
    have hnd : r d ≠ 3 := by omega
    simp [hda,hna,hnd]
    linarith
  · simp only [ite_eq_right hda]
    by_cases ha : r a = 0 <;> by_cases hd : r d = 3 <;>
      simp [ha,hd] at h₁ h₂ ⊢ <;> try linarith
    rcases le_total A (D-B) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith

private theorem suffix {j : C} {E : ℝ} (hs : Levels x a b c d A B D)
    (h : ∀ i, r j ≤ r i → E ≤ x i) :
    E ≤ A * win r {a} j + (B-A) * win r {a,b} j +
      (D-B) * win r (univ.erase d) j := by
  have hh {S : Finset C} {s t : ℝ} (hl : Layer x S s t)
      (hf : ¬ ∀ i ∈ S, r i < r j) : E ≤ s := by
    push Not at hf
    obtain ⟨i,hi,hr⟩ := hf
    exact (h i hr).trans (hl.1 i hi)
  have he : E ≤ D := by
    apply (h j le_rfl).trans
    by_cases hj : j = d
    · exact (hj ▸ hs.xd).le
    · exact (hs.triple.1 j (mem_erase.mpr ⟨hj,mem_univ _⟩)).trans hs.hD
  have n₂ := mul_nonneg (sub_nonneg.mpr hs.hB)
    (Nat.cast_nonneg (α := ℝ) (win r {a,b} j))
  have n₃ := mul_nonneg (sub_nonneg.mpr hs.hD)
    (Nat.cast_nonneg (α := ℝ) (win r (univ.erase d) j))
  by_cases h₁ : ∀ i ∈ ({a} : Finset C), r i < r j
  · rw [show win r {a} j = 1 from ite_eq_left h₁]
    by_cases h₂ : ∀ i ∈ ({a,b} : Finset C), r i < r j
    · rw [show win r {a,b} j = 1 from ite_eq_left h₂]
      by_cases h₃ : ∀ i ∈ univ.erase d, r i < r j
      · rw [show win r (univ.erase d) j = 1 from ite_eq_left h₃]
        push_cast
        linarith
      · push_cast
        linarith [hh hs.triple h₃]
    · push_cast
      linarith [hh hs.pair h₂]
  · have n₁ := mul_nonneg hs.hA (Nat.cast_nonneg (α := ℝ) (win r {a} j))
    exact (hh hs.first h₁).trans (add_nonneg (add_nonneg n₁ n₂) n₃)

theorem Levels.bound (hs : Levels x a b c d A B D) (hr : Ordered r)
    {L : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (h : ∀ i j, r i < r j → x i - x j ≤ H)
    {j : C} {E : ℝ} (hE : ∀ i, r j ≤ r i → E ≤ x i) :
    E - L * H ≤
      (A - min A (D-B)) * binary L r univ {a} j +
      (B-A) * binary L r univ {a,b} j +
      (D-B-min A (D-B)) * binary L r univ (univ.erase d) j +
      min A (D-B) * entry L r a d j := by
  have h₁ := suffix hs hE
  have h₂ := mul_le_mul_of_nonneg_left (charge hs hr hH h) hL
  unfold entry binary
  rw [split_gain hr hs.had, Nat.cast_add]
  linarith

end TruthMines.MetricVoting.Four
