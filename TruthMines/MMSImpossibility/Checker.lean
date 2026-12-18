/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import TruthMines.ThreeAgentMMS.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Kernel-checked impossibility certificates for maximin shares

An `n`-agent additive-goods instance is given by a list `cols` of item columns (agent values per
item). If the structurally recursive branch-and-bound checker `bnb θ cols (List.replicate n 0) rem` evaluates
to `true` (by `decide +kernel`), then every allocation leaves some agent with value `< θ`
(`bnb_sound`). Combined with hidden partitions certifying `maximinShare ≥ T` for each agent,
`not_alphaMMS_of_bnb` rules out `α`-MMS allocations for every `α > (θ - 1) / T`.

All recursion is structural so that the kernel can evaluate the checker.
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.ThreeAgentMMS
open scoped BigOperators

namespace TruthMines.MMSImpossibility


def anyBelow (θ : Nat) : List Nat → List Nat → Bool
  | c :: cs, r :: rs => Nat.blt (c + r) θ || anyBelow θ cs rs
  | _, _ => false

def addAt : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, x, c :: cs => (c + x) :: cs
  | k+1, x, c :: cs => c :: addAt k x cs

def subList : List Nat → List Nat → List Nat
  | r :: rs, x :: xs => (r - x) :: subList rs xs
  | _, _ => []

def allAgents (k : List Nat → Bool) : List Nat → Nat → List Nat → Bool
  | [], _, _ => true
  | x :: xs, i, cur => k (addAt i x cur) && allAgents k xs (i+1) cur

def bnb (θ : Nat) : List (List Nat) → List Nat → List Nat → Bool
  | [], cur, rem => anyBelow θ cur rem
  | col :: rest, cur, rem =>
    anyBelow θ cur rem || allAgents (fun c' => bnb θ rest c' (subList rem col)) col 0 cur

lemma length_addAt (a x : Nat) (cur : List Nat) : (addAt a x cur).length = cur.length := by
  induction cur generalizing a with
  | nil => simp [addAt]
  | cons c cs ih => cases a <;> simp [addAt, ih]

lemma getD_addAt (a x : Nat) (cur : List Nat) (i : Nat) (hi : i < cur.length) :
    (addAt a x cur).getD i 0 = cur.getD i 0 + if a = i then x else 0 := by
  induction cur generalizing a i with
  | nil => simp at hi
  | cons c cs ih =>
    cases a <;> cases i <;> simp_all [addAt]

lemma length_subList (r x : List Nat) : (subList r x).length = min r.length x.length := by
  induction r generalizing x with
  | nil => simp [subList]
  | cons a as ih => cases x <;> simp [subList, ih, Nat.min_def]; split_ifs <;> omega

lemma getD_subList (r x : List Nat) (i : Nat) (hr : i < r.length) (hx : i < x.length) :
    (subList r x).getD i 0 = r.getD i 0 - x.getD i 0 := by
  induction r generalizing x i with
  | nil => simp at hr
  | cons a as ih =>
    cases x with
    | nil => simp at hx
    | cons b bs => cases i <;> simp_all [subList]

lemma anyBelow_true (θ : Nat) (cur rem : List Nat) (h : anyBelow θ cur rem = true) :
    ∃ i, i < cur.length ∧ cur.getD i 0 + rem.getD i 0 < θ := by
  induction cur generalizing rem with
  | nil => simp [anyBelow] at h
  | cons c cs ih =>
    cases rem with
    | nil => simp [anyBelow] at h
    | cons r rs =>
      simp only [anyBelow, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨0, by simp, by simpa [Nat.blt_eq] using h⟩
      · obtain ⟨i, hi, hlt⟩ := ih rs h
        exact ⟨i + 1, by simpa using hi, by simpa using hlt⟩

lemma allAgents_true (k : List Nat → Bool) (col : List Nat) (i : Nat) (cur : List Nat)
    (h : allAgents k col i cur = true) (j : Nat) (hj : j < col.length) :
    k (addAt (i + j) (col.getD j 0) cur) = true := by
  induction col generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [allAgents, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih (i + 1) h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- Value of agent `i` from columns `cols` under assignment `g` (item `t` goes to agent `g t`). -/
def gainR (cols : List (List Nat)) (g : Nat → Nat) (i : Nat) : Nat :=
  ∑ t ∈ Finset.range cols.length, if g t = i then (cols.getD t []).getD i 0 else 0

def colSum (cols : List (List Nat)) (i : Nat) : Nat :=
  ∑ t ∈ Finset.range cols.length, (cols.getD t []).getD i 0

lemma gainR_le_colSum (cols : List (List Nat)) (g : Nat → Nat) (i : Nat) :
    gainR cols g i ≤ colSum cols i := by
  unfold gainR colSum
  exact Finset.sum_le_sum fun t _ => by split_ifs <;> omega

lemma gainR_cons (col : List Nat) (rest : List (List Nat)) (g : Nat → Nat) (i : Nat) :
    gainR (col :: rest) g i =
      gainR rest (fun t => g (t + 1)) i + if g 0 = i then col.getD i 0 else 0 := by
  unfold gainR
  rw [List.length_cons, Finset.sum_range_succ']
  simp

lemma colSum_cons (col : List Nat) (rest : List (List Nat)) (i : Nat) :
    colSum (col :: rest) i = colSum rest i + col.getD i 0 := by
  unfold colSum
  rw [List.length_cons, Finset.sum_range_succ']
  simp

lemma getD_replicate_zero : ∀ (n i : Nat), (List.replicate n 0).getD i 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => getD_replicate_zero n i

theorem bnb_sound (θ n : Nat) (cols : List (List Nat)) :
    ∀ (cur rem : List Nat), bnb θ cols cur rem = true → cur.length = n → rem.length = n →
      (∀ col ∈ cols, col.length = n) → (∀ i < n, colSum cols i ≤ rem.getD i 0) →
      ∀ g : Nat → Nat, (∀ t, g t < n) → ∃ i < n, cur.getD i 0 + gainR cols g i < θ := by
  induction cols with
  | nil =>
    intro cur rem h hc hr _ _ g _
    obtain ⟨i, hi, hlt⟩ := anyBelow_true θ cur rem (by simpa [bnb] using h)
    exact ⟨i, hc ▸ hi, by
      simp only [gainR, List.length_nil, Finset.range_zero, Finset.sum_empty]; omega⟩
  | cons col rest ih =>
    intro cur rem h hc hr hcols hsum g hg
    simp only [bnb, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, hlt⟩ := anyBelow_true θ cur rem h
      refine ⟨i, hc ▸ hi, ?_⟩
      have := gainR_le_colSum (col :: rest) g i
      have := hsum i (hc ▸ hi)
      omega
    · have hcolLen : col.length = n := hcols col (by simp)
      have hk := allAgents_true _ col 0 cur h (g 0) (hcolLen ▸ hg 0)
      simp only [Nat.zero_add] at hk
      obtain ⟨i, hi, hlt⟩ := ih _ _ hk (by rw [length_addAt, hc])
        (by rw [length_subList, hr, hcolLen, Nat.min_self])
        (fun c hc' => hcols c (by simp [hc']))
        (fun i hi => by
          rw [getD_subList _ _ _ (hr ▸ hi) (hcolLen ▸ hi)]
          have := hsum i hi
          rw [colSum_cons] at this
          omega)
        (fun t => g (t + 1)) (fun t => hg (t + 1))
      refine ⟨i, hi, ?_⟩
      rw [getD_addAt _ _ _ _ (hc ▸ hi)] at hlt
      rw [gainR_cons]
      split_ifs at hlt ⊢ with h1 <;> simp_all; omega


/-- Item weights read from columns: agent `i`'s value for item `j`. -/
def colW {n : Nat} (cols : List (List Nat)) (m : Nat) (i : Fin n) (j : Fin m) : Nat :=
  (cols.getD j []).getD i 0

lemma isPartition_fiber {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ} (f : M → Fin n) :
    IsPartition n (fun k => Finset.univ.filter (fun j => f j = k)) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hij (ha ▸ hb)
  · ext a
    simp

lemma bundleVal_eq_gainR {n m : Nat} (cols : List (List Nat)) (hlen : cols.length = m)
    (A : Fin n → Finset (Fin m)) (hA : IsPartition n A) (owner : Fin m → Fin n)
    (howner : ∀ j, j ∈ A (owner j)) (i : Fin n) :
    bundleVal (fun j => (colW cols m i j : ℝ)) (A i) =
      (gainR cols (fun t => if h : t < m then ((owner ⟨t, h⟩ : Fin n) : ℕ) else 0) i : ℝ) := by
  have hmem : ∀ j, j ∈ A i ↔ owner j = i := by
    intro j
    constructor
    · intro hj
      by_contra hne
      exact Finset.disjoint_left.mp (hA.1 _ _ hne) (howner j) hj
    · rintro rfl
      exact howner j
  have hAi : A i = Finset.univ.filter (fun j => owner j = i) := by
    ext j
    simp [hmem j]
  rw [bundleVal, hAi, Finset.sum_filter, gainR, hlen, Finset.sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, ↓reduceDIte, Fin.eta, colW]
  by_cases h : owner j = i
  · simp [h]
  · have : ((owner j : Fin n) : ℕ) ≠ (i : ℕ) := fun h' => h (Fin.ext h')
    simp [h, this]

/-- Generic impossibility: if the kernel checker certifies that every assignment leaves some
agent below `θ`, and every agent has a hidden partition into bundles worth at least `T`, then no
`α`-MMS allocation exists for `α > (θ - 1) / T`. -/
theorem not_alphaMMS_of_bnb {n m : Nat} (hn : 0 < n) (cols : List (List Nat)) (hlen : cols.length = m)
    (θ T : Nat) (hT : 0 < T) (rem : List Nat)
    (hcheck : bnb θ cols (List.replicate n 0) rem = true) (hrem : rem.length = n)
    (hcolLen : ∀ col ∈ cols, col.length = n) (hsum : ∀ i < n, colSum cols i ≤ rem.getD i 0)
    (hp : Fin n → Fin m → Fin n)
    (hpart : ∀ i k, T ≤ ∑ j ∈ Finset.univ.filter (fun j => hp i j = k), colW cols m i j)
    (α : ℝ) (hα : ((θ : ℝ) - 1) / T < α) :
    ¬ ∃ A : Fin n → Finset (Fin m), IsAlphaMMSGoods α (fun i j => (colW cols m i j : ℝ)) A := by
  rintro ⟨A, hA, hval⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hexists : ∀ j, ∃ i, j ∈ A i := hA.exists_mem
  choose owner howner using hexists
  obtain ⟨i, hi, hlt⟩ := bnb_sound θ n cols (List.replicate n 0) rem hcheck (by simp) hrem hcolLen hsum
    (fun t => if h : t < m then ((owner ⟨t, h⟩ : Fin n) : ℕ) else 0)
    (fun t => by split_ifs <;> first | exact Fin.is_lt _ | exact hn)
  set i' : Fin n := ⟨i, hi⟩
  have hmms : (T : ℝ) ≤ maximinShare n (fun j => (colW cols m i' j : ℝ)) := by
    refine le_maximinShare_of_isPartition hn (isPartition_fiber (hp i')) fun k => ?_
    rw [bundleVal, ← Nat.cast_sum]
    exact_mod_cast hpart i' k
  have hv := hval i'
  rw [bundleVal_eq_gainR cols hlen A hA owner howner i'] at hv
  have hg : gainR cols (fun t => if h : t < m then ((owner ⟨t, h⟩ : Fin n) : ℕ) else 0) i ≤ θ - 1 := by
    have : (List.replicate n 0).getD i 0 = 0 := getD_replicate_zero n i
    omega
  have hθ : 1 ≤ θ := by
    have : (List.replicate n 0).getD i 0 = 0 := getD_replicate_zero n i
    omega
  have hgR : (gainR cols (fun t => if h : t < m then ((owner ⟨t, h⟩ : Fin n) : ℕ) else 0) i : ℝ)
      ≤ (θ : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hg
    rw [Nat.cast_sub hθ] at this
    simpa using this
  have hαpos : 0 ≤ α := by
    have : (0 : ℝ) ≤ ((θ : ℝ) - 1) / T := by
      apply div_nonneg _ hTpos.le
      have : (1 : ℝ) ≤ θ := by exact_mod_cast hθ
      linarith
    linarith
  have h1 : α * T ≤ (θ : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hmms hαpos
    simp only [i'] at hv this
    linarith
  rw [div_lt_iff₀ hTpos] at hα
  linarith

end TruthMines.MMSImpossibility
