import TruthMines.MetricTSPFourThirds.SubdividedTriangularPrisms
import Mathlib.Algebra.BigOperators.Fin

/-!
# Subtour-LP Feasibility of Subdivided Triangular Prisms `𝓕₃(n)`

Proves full Held–Karp / Dantzig–Fulkerson–Johnson subtour-elimination polytope membership
`prism3Point_mem_subtourLP : prism3Point L₀ L₁ L₂ ∈ subtourLP (prism3Vertices L₀ L₁ L₂)`
for all unequal spoke lengths `L₀, L₁, L₂ ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

lemma cutSum_eq_lpCost_ind {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) :
    cutSum x S = lpCost (fun e => if e ∈ cutEdges S then 1 else 0) x := by
  dsimp only [cutSum, lpCost]
  rw [← Finset.sum_subset (cutEdges_subset_edgeFinset S)]
  · refine Finset.sum_congr rfl fun e he => by simp [he]
  · intro e _ he_not; simp [he_not]

private lemma path_cut_lower_bound {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (if (P 0 ↔ P m) then
      (if ∃ s < m, ¬ (P s ↔ P (s + 1)) then (2 : ℝ) else 0)
     else 1) ≤
      ∑ s : Fin m, (if ((P s.1 ∧ ¬ P (s.1 + 1)) ∨ (P (s.1 + 1) ∧ ¬ P s.1)) then (1 : ℝ) else 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    have hstep_iff :
        ((P k ∧ ¬ P (k + 1)) ∨ (P (k + 1) ∧ ¬ P k)) ↔ ¬ (P k ↔ P (k + 1)) := by
      tauto
    by_cases hflip : P k ↔ P (k + 1)
    · have hnot_step : ¬ ((P k ∧ ¬ P (k + 1)) ∨ (P (k + 1) ∧ ¬ P k)) := by tauto
      simp only [hnot_step, ↓reduceIte, add_zero]
      have h0eq : (P 0 ↔ P (k + 1)) ↔ (P 0 ↔ P k) := by tauto
      by_cases h0k : P 0 ↔ P k
      · have h0k1 : P 0 ↔ P (k + 1) := h0eq.mpr h0k
        simp only [h0k, ↓reduceIte] at ih
        simp only [h0k1, ↓reduceIte]
        by_cases hex : ∃ s < k, ¬ (P s ↔ P (s + 1))
        · rcases hex with ⟨s, hs, hns⟩
          have hex0 : ∃ s' < k, ¬ (P s' ↔ P (s' + 1)) := ⟨s, hs, hns⟩
          have hex1 : ∃ s' < k + 1, ¬ (P s' ↔ P (s' + 1)) := ⟨s, by omega, hns⟩
          simp only [hex0, ↓reduceIte] at ih
          simp only [hex1, ↓reduceIte]
          exact ih
        · have hex1 : ¬ ∃ s < k + 1, ¬ (P s ↔ P (s + 1)) := by
            rintro ⟨s, hs, hns⟩
            by_cases hsk : s < k
            · exact hex ⟨s, hsk, hns⟩
            · have heq : s = k := by omega
              subst heq; exact hns hflip
          simp only [hex, ↓reduceIte] at ih
          simp only [hex1, ↓reduceIte]
          exact ih
      · have h0k1 : ¬ (P 0 ↔ P (k + 1)) := fun h => h0k (h0eq.mp h)
        simp only [h0k, ↓reduceIte] at ih
        simp only [h0k1, ↓reduceIte]
        exact ih
    · have hstep_true : (P k ∧ ¬ P (k + 1)) ∨ (P (k + 1) ∧ ¬ P k) := hstep_iff.mpr hflip
      simp only [hstep_true, ↓reduceIte]
      have hnonneg :
          (0 : ℝ) ≤ ∑ i : Fin k,
            if (P i.1 ∧ ¬ P (i.1 + 1)) ∨ (P (i.1 + 1) ∧ ¬ P i.1) then 1 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases h0k : P 0 ↔ P k
      · have h0k1 : ¬ (P 0 ↔ P (k + 1)) := by tauto
        simp only [h0k1, ↓reduceIte]
        linarith
      · have h0k1 : P 0 ↔ P (k + 1) := by tauto
        have hex1 : ∃ s < k + 1, ¬ (P s ↔ P (s + 1)) := ⟨k, by omega, hflip⟩
        simp only [h0k, ↓reduceIte] at ih
        simp only [h0k1, hex1, ↓reduceIte]
        linarith

private lemma triangle_cut_eval (q0 q1 q2 : Bool) :
    (1 / 2 : ℝ) *
      ((if q0 ≠ q1 then (1 : ℝ) else 0) +
       (if q1 ≠ q2 then (1 : ℝ) else 0) +
       (if q2 ≠ q0 then (1 : ℝ) else 0)) =
      if (q0 = q1 ∧ q1 = q2) then 0 else 1 := by
  cases q0 <;> cases q1 <;> cases q2 <;> norm_num

private lemma prism3_cut_cases (t0 b0 t1 b1 t2 b2 f0 f1 f2 : Bool)
    (hnot : ¬ ((t0 = b0 ∧ f0 = false) ∧ (t1 = b1 ∧ f1 = false) ∧ (t2 = b2 ∧ f2 = false))) :
    (2 : ℝ) ≤
      (if t0 = b0 then (if f0 = true then 2 else 0) else 1) +
      (if t1 = b1 then (if f1 = true then 2 else 0) else 1) +
      (if t2 = b2 then (if f2 = true then 2 else 0) else 1) +
      ((if (t0 = t1 ∧ t1 = t2) then 0 else 1) +
       (if (b0 = b1 ∧ b1 = b2) then 0 else 1)) := by
  cases t0 <;> cases b0 <;> cases t1 <;> cases b1 <;> cases t2 <;> cases b2 <;>
    cases f0 <;> cases f1 <;> cases f2 <;> simp_all <;> norm_num

/-- For all spoke lengths `L₀, L₁, L₂ ≥ 1`, `prism3Point L₀ L₁ L₂` belongs to the
subtour-elimination polytope `subtourLP (prism3Vertices L₀ L₁ L₂)`. -/
theorem prism3Point_mem_subtourLP {L₀ L₁ L₂ : ℕ} (h₀ : 1 ≤ L₀) (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) :
    prism3Point L₀ L₁ L₂ ∈ subtourLP (prism3Vertices L₀ L₁ L₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    dsimp only [prism3Point]
    split_ifs <;> norm_num
  · intro v
    rw [cutSum_eq_lpCost_ind, lpCost_prism3Point h₀ h₁ h₂]
    obtain ⟨⟨i₀, ⟨s₀, hs₀⟩⟩, rfl⟩ := (prism3Equiv L₀ L₁ L₂).surjective v
    have hv_eq : prism3Equiv L₀ L₁ L₂ ⟨i₀, ⟨s₀, hs₀⟩⟩ =
        prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀) := rfl
    rw [hv_eq]
    have hcol_sum : ∀ i : Fin 3,
        (∑ s : Fin (prism3Len L₀ L₁ L₂ i),
          if prism3SpokeMap L₀ L₁ L₂ i s ∈
              cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)}
            then (1 : ℝ) else 0) =
        if i = i₀ then
          (if s₀ = 0 ∨ s₀ = prism3Len L₀ L₁ L₂ i₀ then 1 else 2)
        else 0 := by
      intro i
      by_cases hii : i = i₀
      · subst hii
        have hLi : 1 ≤ prism3Len L₀ L₁ L₂ i := by
          fin_cases i <;> dsimp [prism3Len] <;> omega
        have hterm : ∀ s : Fin (prism3Len L₀ L₁ L₂ i),
            (if prism3SpokeMap L₀ L₁ L₂ i s ∈
                cutEdges {prism3Node L₀ L₁ L₂ i s₀ (Nat.le_of_lt_succ hs₀)}
              then (1 : ℝ) else 0) =
            (if s.1 = s₀ then (1 : ℝ) else 0) + (if s.1 + 1 = s₀ then (1 : ℝ) else 0) := by
          intro s
          have hiff : prism3SpokeMap L₀ L₁ L₂ i s ∈
              cutEdges {prism3Node L₀ L₁ L₂ i s₀ (Nat.le_of_lt_succ hs₀)} ↔
              (s.1 = s₀ ∨ s.1 + 1 = s₀) := by
            rw [prism3SpokeMap, mem_cutEdges_iff]
            simp only [mem_singleton]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact Or.inl (prism3Node_inj h1).2
              · exact Or.inr (prism3Node_inj h1).2
            · rintro (h1 | h1)
              · left
                refine ⟨by congr 1, ?_⟩
                intro h2; have := (prism3Node_inj h2).2; omega
              · right
                refine ⟨by congr 1, ?_⟩
                intro h2; have := (prism3Node_inj h2).2; omega
          by_cases h1 : s.1 = s₀
          · have h2' : s₀ + 1 ≠ s₀ := by omega
            have hm : prism3SpokeMap L₀ L₁ L₂ i s ∈
                cutEdges {prism3Node L₀ L₁ L₂ i s₀ (Nat.le_of_lt_succ hs₀)} := hiff.mpr (Or.inl h1)
            simp only [hm, h1, h2', ↓reduceIte]; ring
          · by_cases h2 : s.1 + 1 = s₀
            · have hm : prism3SpokeMap L₀ L₁ L₂ i s ∈
                  cutEdges {prism3Node L₀ L₁ L₂ i s₀ (Nat.le_of_lt_succ hs₀)} := hiff.mpr (Or.inr h2)
              simp only [hm, h1, h2, ↓reduceIte]; ring
            · have hm : prism3SpokeMap L₀ L₁ L₂ i s ∉
                  cutEdges {prism3Node L₀ L₁ L₂ i s₀ (Nat.le_of_lt_succ hs₀)} :=
                fun h => (hiff.mp h).elim h1 h2
              simp only [hm, h1, h2, ↓reduceIte]; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsA : (∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s.1 = s₀ then (1 : ℝ) else 0) =
            if s₀ < prism3Len L₀ L₁ L₂ i then 1 else 0 := by
          by_cases hlt : s₀ < prism3Len L₀ L₁ L₂ i
          · simp only [hlt, ↓reduceIte]
            have hcongr : (∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s.1 = s₀ then (1 : ℝ) else 0) =
                ∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s = ⟨s₀, hlt⟩ then 1 else 0 :=
              Finset.sum_congr rfl fun s _ => by simp [Fin.ext_iff]
            rw [hcongr]; simp
          · simp only [hlt, ↓reduceIte]
            refine Finset.sum_eq_zero fun s _ => ?_
            have hne : s.1 ≠ s₀ := by have := s.2; omega
            simp [hne]
        have hsB : (∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s.1 + 1 = s₀ then (1 : ℝ) else 0) =
            if 0 < s₀ then 1 else 0 := by
          by_cases hpos : 0 < s₀
          · simp only [hpos, ↓reduceIte]
            have hlt' : s₀ - 1 < prism3Len L₀ L₁ L₂ i := by omega
            have hcongr : (∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s.1 + 1 = s₀ then (1 : ℝ) else 0) =
                ∑ s : Fin (prism3Len L₀ L₁ L₂ i), if s = ⟨s₀ - 1, hlt'⟩ then 1 else 0 :=
              Finset.sum_congr rfl fun s _ => by
                have : (s.1 + 1 = s₀) ↔ (s.1 = s₀ - 1) := by omega
                simp [Fin.ext_iff, this]
            rw [hcongr]; simp
          · simp only [hpos, ↓reduceIte]
            refine Finset.sum_eq_zero fun s _ => ?_
            have hne : s.1 + 1 ≠ s₀ := by omega
            simp [hne]
        rw [hsA, hsB]
        simp only [↓reduceIte]
        by_cases hz : s₀ = 0
        · subst hz
          have hpos : 0 < prism3Len L₀ L₁ L₂ i := by omega
          simp [hpos]
        · by_cases htop : s₀ = prism3Len L₀ L₁ L₂ i
          · subst htop
            have hpos : 0 < prism3Len L₀ L₁ L₂ i := by omega
            simp [hpos]
          · have hlt : s₀ < prism3Len L₀ L₁ L₂ i := by omega
            have hpos : 0 < s₀ := by omega
            simp [hz, htop, hlt, hpos]; norm_num
      · simp only [hii, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hnot : prism3SpokeMap L₀ L₁ L₂ i s ∉
            cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)} := by
          rw [prism3SpokeMap, mem_cutEdges_iff]
          simp only [mem_singleton]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact hii (prism3Node_inj h1).1
        simp [hnot]
    have hrim_sum :
        (1 / 2 : ℝ) *
          (∑ p : Fin 3 × Bool,
            if prism3RimMap L₀ L₁ L₂ p ∈
                cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)}
              then (1 : ℝ) else 0) =
        if s₀ = 0 ∨ s₀ = prism3Len L₀ L₁ L₂ i₀ then 1 else 0 := by
      have hp_sum :
          (∑ p : Fin 3 × Bool,
            if prism3RimMap L₀ L₁ L₂ p ∈
                cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)}
              then (1 : ℝ) else 0) =
          ∑ b : Bool, ∑ j : Fin 3,
            if prism3RimMap L₀ L₁ L₂ (j, b) ∈
                cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)}
              then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type_right]
      rw [hp_sum, Fintype.sum_bool, sum_fin3, sum_fin3]
      have hLi : 1 ≤ prism3Len L₀ L₁ L₂ i₀ := by
        fin_cases i₀ <;> dsimp [prism3Len] <;> omega
      have hend_iff : ∀ (b : Bool) (j : Fin 3),
          prism3RimMap L₀ L₁ L₂ (j, b) ∈
            cutEdges {prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀)} ↔
          ((if b then s₀ = prism3Len L₀ L₁ L₂ i₀ else s₀ = 0) ∧
            (j = i₀ ∨ nextCol3 j = i₀)) := by
        intro b j
        dsimp only [prism3RimMap]
        rw [mem_cutEdges_iff]
        simp only [mem_singleton]
        have hmatch : ∀ k : Fin 3,
            prism3End L₀ L₁ L₂ b k = prism3Node L₀ L₁ L₂ i₀ s₀ (Nat.le_of_lt_succ hs₀) ↔
            (k = i₀ ∧ (if b then s₀ = prism3Len L₀ L₁ L₂ i₀ else s₀ = 0)) := by
          intro k
          cases b <;> dsimp [prism3End, prism3Top, prism3Bot]
          · constructor
            · intro h; rcases prism3Node_inj h with ⟨rfl, hs⟩; exact ⟨rfl, hs.symm⟩
            · rintro ⟨rfl, rfl⟩; rfl
          · constructor
            · intro h; rcases prism3Node_inj h with ⟨rfl, hs⟩; exact ⟨rfl, hs.symm⟩
            · rintro ⟨rfl, rfl⟩; rfl
        have hne_jn : j ≠ nextCol3 j := by fin_cases j <;> decide
        have hboth : ¬ (j = i₀ ∧ nextCol3 j = i₀) := fun ⟨h1, h2⟩ => hne_jn (h1.trans h2.symm)
        rw [hmatch j, hmatch (nextCol3 j)]
        tauto
      simp only [hend_iff]
      by_cases hz : s₀ = 0
      · subst hz
        have hneL : (0 : ℕ) ≠ prism3Len L₀ L₁ L₂ i₀ := by omega
        fin_cases i₀ <;> dsimp at * <;> simp [hneL, nextCol3] <;> norm_num
      · by_cases htop : s₀ = prism3Len L₀ L₁ L₂ i₀
        · have hneL0 : prism3Len L₀ L₁ L₂ i₀ ≠ 0 := by omega
          fin_cases i₀ <;> dsimp at * <;> simp [htop, hneL0, nextCol3] <;> norm_num
        · fin_cases i₀ <;> dsimp at * <;> simp [hz, htop]
    rw [sum_fin3, hcol_sum 0, hcol_sum 1, hcol_sum 2, hrim_sum]
    by_cases hbd : s₀ = 0 ∨ s₀ = prism3Len L₀ L₁ L₂ i₀ <;>
      (fin_cases i₀ <;> dsimp at * <;> simp [hbd] <;> norm_num)
  · intro S hS_ne hS_univ
    rw [cutSum_eq_lpCost_ind, lpCost_prism3Point h₀ h₁ h₂]
    let P : Fin 3 → ℕ → Prop := fun i s =>
      if h : s ≤ prism3Len L₀ L₁ L₂ i then prism3Node L₀ L₁ L₂ i s h ∈ S else False
    have hSpokeLB : ∀ i : Fin 3,
        (if (P i 0 ↔ P i (prism3Len L₀ L₁ L₂ i)) then
          (if ∃ s < prism3Len L₀ L₁ L₂ i, ¬ (P i s ↔ P i (s + 1)) then (2 : ℝ) else 0)
         else 1) ≤
        ∑ s : Fin (prism3Len L₀ L₁ L₂ i),
          if prism3SpokeMap L₀ L₁ L₂ i s ∈ cutEdges S then (1 : ℝ) else 0 := by
      intro i
      refine le_trans (path_cut_lower_bound (P i)) (Finset.sum_le_sum fun s _ => ?_)
      have hs1 : s.1 ≤ prism3Len L₀ L₁ L₂ i := le_of_lt s.2
      have hs2 : s.1 + 1 ≤ prism3Len L₀ L₁ L₂ i := s.2
      have hP1 : P i s.1 ↔ prism3Node L₀ L₁ L₂ i s.1 hs1 ∈ S := by simp [P, hs1]
      have hP2 : P i (s.1 + 1) ↔ prism3Node L₀ L₁ L₂ i (s.1 + 1) hs2 ∈ S := by simp [P, hs2]
      have hmem : prism3SpokeMap L₀ L₁ L₂ i s ∈ cutEdges S ↔
          ((P i s.1 ∧ ¬ P i (s.1 + 1)) ∨ (P i (s.1 + 1) ∧ ¬ P i s.1)) := by
        rw [prism3SpokeMap, mem_cutEdges_iff, hP1, hP2]
      by_cases h : (P i s.1 ∧ ¬ P i (s.1 + 1)) ∨ (P i (s.1 + 1) ∧ ¬ P i s.1)
      · have hm : prism3SpokeMap L₀ L₁ L₂ i s ∈ cutEdges S := hmem.mpr h
        simp [h, hm]
      · have hm : prism3SpokeMap L₀ L₁ L₂ i s ∉ cutEdges S := fun hm => h (hmem.mp hm)
        simp [h, hm]
    let topB : Fin 3 → Bool := fun i => decide (prism3Top L₀ L₁ L₂ i ∈ S)
    let botB : Fin 3 → Bool := fun i => decide (prism3Bot L₀ L₁ L₂ i ∈ S)
    have hRimEq :
        (1 / 2 : ℝ) *
          (∑ p : Fin 3 × Bool, if prism3RimMap L₀ L₁ L₂ p ∈ cutEdges S then (1 : ℝ) else 0) =
        (if (topB 0 = topB 1 ∧ topB 1 = topB 2) then 0 else 1) +
        (if (botB 0 = botB 1 ∧ botB 1 = botB 2) then 0 else 1) := by
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool, mul_add]
      have hLayer : ∀ (b : Bool),
          (1 / 2 : ℝ) *
            (∑ j : Fin 3, if prism3RimMap L₀ L₁ L₂ (j, b) ∈ cutEdges S then (1 : ℝ) else 0) =
          if b then (if (botB 0 = botB 1 ∧ botB 1 = botB 2) then 0 else 1)
          else (if (topB 0 = topB 1 ∧ topB 1 = topB 2) then 0 else 1) := by
        intro b
        rw [sum_fin3]
        cases b
        · have hm : ∀ j : Fin 3,
              (if prism3RimMap L₀ L₁ L₂ (j, false) ∈ cutEdges S then (1 : ℝ) else 0) =
              if topB j ≠ topB (nextCol3 j) then 1 else 0 := by
            intro j
            have hiff : prism3RimMap L₀ L₁ L₂ (j, false) ∈ cutEdges S ↔
                topB j ≠ topB (nextCol3 j) := by
              dsimp only [prism3RimMap, prism3End, topB]
              rw [mem_cutEdges_iff]
              by_cases hj : prism3Top L₀ L₁ L₂ j ∈ S <;>
                by_cases hnj : prism3Top L₀ L₁ L₂ (nextCol3 j) ∈ S <;>
                simp [hj, hnj]
            by_cases hc : topB j ≠ topB (nextCol3 j)
            · have hmem' : prism3RimMap L₀ L₁ L₂ (j, false) ∈ cutEdges S := hiff.mpr hc
              simp [hmem', hc]
            · have hmem' : prism3RimMap L₀ L₁ L₂ (j, false) ∉ cutEdges S :=
                fun hm => hc (hiff.mp hm)
              simp [hmem', hc]
          rw [hm 0, hm 1, hm 2]
          exact triangle_cut_eval (topB 0) (topB 1) (topB 2)
        · have hm : ∀ j : Fin 3,
              (if prism3RimMap L₀ L₁ L₂ (j, true) ∈ cutEdges S then (1 : ℝ) else 0) =
              if botB j ≠ botB (nextCol3 j) then 1 else 0 := by
            intro j
            have hiff : prism3RimMap L₀ L₁ L₂ (j, true) ∈ cutEdges S ↔
                botB j ≠ botB (nextCol3 j) := by
              dsimp only [prism3RimMap, prism3End, botB]
              rw [mem_cutEdges_iff]
              by_cases hj : prism3Bot L₀ L₁ L₂ j ∈ S <;>
                by_cases hnj : prism3Bot L₀ L₁ L₂ (nextCol3 j) ∈ S <;>
                simp [hj, hnj]
            by_cases hc : botB j ≠ botB (nextCol3 j)
            · have hmem' : prism3RimMap L₀ L₁ L₂ (j, true) ∈ cutEdges S := hiff.mpr hc
              simp [hmem', hc]
            · have hmem' : prism3RimMap L₀ L₁ L₂ (j, true) ∉ cutEdges S :=
                fun hm => hc (hiff.mp hm)
              simp [hmem', hc]
          rw [hm 0, hm 1, hm 2]
          exact triangle_cut_eval (botB 0) (botB 1) (botB 2)
      rw [hLayer true, hLayer false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [sum_fin3, hRimEq]
    have h0_lb := hSpokeLB 0
    have h1_lb := hSpokeLB 1
    have h2_lb := hSpokeLB 2
    have hEndEq : ∀ i : Fin 3, (P i 0 ↔ P i (prism3Len L₀ L₁ L₂ i)) ↔ (topB i = botB i) := by
      intro i
      have hPt : P i 0 ↔ prism3Top L₀ L₁ L₂ i ∈ S := by simp [P, prism3Top]
      have hPb : P i (prism3Len L₀ L₁ L₂ i) ↔ prism3Bot L₀ L₁ L₂ i ∈ S := by simp [P, prism3Bot]
      rw [hPt, hPb]
      dsimp only [topB, botB]
      by_cases ht : prism3Top L₀ L₁ L₂ i ∈ S <;>
        by_cases hb : prism3Bot L₀ L₁ L₂ i ∈ S <;> simp [ht, hb]
    simp only [hEndEq] at h0_lb h1_lb h2_lb
    by_cases hall_mono :
        (topB 0 = botB 0 ∧ ¬ ∃ s < prism3Len L₀ L₁ L₂ 0, ¬ (P 0 s ↔ P 0 (s + 1))) ∧
        (topB 1 = botB 1 ∧ ¬ ∃ s < prism3Len L₀ L₁ L₂ 1, ¬ (P 1 s ↔ P 1 (s + 1))) ∧
        (topB 2 = botB 2 ∧ ¬ ∃ s < prism3Len L₀ L₁ L₂ 2, ¬ (P 2 s ↔ P 2 (s + 1)))
    · have hColConst : ∀ (i : Fin 3) (s : ℕ) (hs : s ≤ prism3Len L₀ L₁ L₂ i),
          (prism3Node L₀ L₁ L₂ i s hs ∈ S) ↔ (topB i = true) := by
        intro i s hs
        have hno : ¬ ∃ t < prism3Len L₀ L₁ L₂ i, ¬ (P i t ↔ P i (t + 1)) := by
          fin_cases i
          · exact hall_mono.1.2
          · exact hall_mono.2.1.2
          · exact hall_mono.2.2.2
        have hind : ∀ t ≤ prism3Len L₀ L₁ L₂ i, P i t ↔ P i 0 := by
          intro t ht
          induction t with
          | zero => rfl
          | succ k ih =>
            have hk_lt : k < prism3Len L₀ L₁ L₂ i := by omega
            have hstep : P i k ↔ P i (k + 1) := by
              by_contra hns; exact hno ⟨k, hk_lt, hns⟩
            exact hstep.symm.trans (ih (le_of_lt hk_lt))
        have hPs : P i s ↔ prism3Node L₀ L₁ L₂ i s hs ∈ S := by simp [P, hs]
        have hP0 : P i 0 ↔ topB i = true := by
          dsimp only [P, topB, prism3Top]
          simp only [Nat.zero_le, ↓reduceDIte]
          exact decide_eq_true_iff.symm
        exact hPs.symm.trans ((hind s hs).trans hP0)
      have hNotAllEq : ¬ (topB 0 = topB 1 ∧ topB 1 = topB 2) := by
        rintro ⟨e01, e12⟩
        cases hval : topB 0
        · rcases hS_ne with ⟨v, hv⟩
          obtain ⟨⟨i, ⟨s, hs⟩⟩, rfl⟩ := (prism3Equiv L₀ L₁ L₂).surjective v
          have hmem : prism3Node L₀ L₁ L₂ i s (Nat.le_of_lt_succ hs) ∈ S := hv
          rw [hColConst i s (Nat.le_of_lt_succ hs)] at hmem
          fin_cases i <;> simp_all
        · apply hS_univ
          ext v
          simp only [mem_univ, iff_true]
          obtain ⟨⟨i, ⟨s, hs⟩⟩, rfl⟩ := (prism3Equiv L₀ L₁ L₂).surjective v
          change prism3Node L₀ L₁ L₂ i s (Nat.le_of_lt_succ hs) ∈ S
          rw [hColConst i s (Nat.le_of_lt_succ hs)]
          fin_cases i <;> simp_all
      have hNotBotEq : ¬ (botB 0 = botB 1 ∧ botB 1 = botB 2) := by
        rw [← hall_mono.1.1, ← hall_mono.2.1.1, ← hall_mono.2.2.1]
        exact hNotAllEq
      simp only [hNotAllEq, hNotBotEq, ↓reduceIte]
      have z0 : (0 : ℝ) ≤ ∑ s : Fin (prism3Len L₀ L₁ L₂ 0),
          if prism3SpokeMap L₀ L₁ L₂ 0 s ∈ cutEdges S then 1 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have z1 : (0 : ℝ) ≤ ∑ s : Fin (prism3Len L₀ L₁ L₂ 1),
          if prism3SpokeMap L₀ L₁ L₂ 1 s ∈ cutEdges S then 1 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have z2 : (0 : ℝ) ≤ ∑ s : Fin (prism3Len L₀ L₁ L₂ 2),
          if prism3SpokeMap L₀ L₁ L₂ 2 s ∈ cutEdges S then 1 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    · let fB : Fin 3 → Bool := fun i =>
        decide (∃ s < prism3Len L₀ L₁ L₂ i, ¬ (P i s ↔ P i (s + 1)))
      have hf0 : (if ∃ s < prism3Len L₀ L₁ L₂ 0, ¬ (P 0 s ↔ P 0 (s + 1)) then (2 : ℝ) else 0) =
          if fB 0 = true then 2 else 0 := by
        dsimp [fB]; by_cases h : ∃ s < prism3Len L₀ L₁ L₂ 0, ¬ (P 0 s ↔ P 0 (s + 1)) <;> simp [h]
      have hf1 : (if ∃ s < prism3Len L₀ L₁ L₂ 1, ¬ (P 1 s ↔ P 1 (s + 1)) then (2 : ℝ) else 0) =
          if fB 1 = true then 2 else 0 := by
        dsimp [fB]; by_cases h : ∃ s < prism3Len L₀ L₁ L₂ 1, ¬ (P 1 s ↔ P 1 (s + 1)) <;> simp [h]
      have hf2 : (if ∃ s < prism3Len L₀ L₁ L₂ 2, ¬ (P 2 s ↔ P 2 (s + 1)) then (2 : ℝ) else 0) =
          if fB 2 = true then 2 else 0 := by
        dsimp [fB]; by_cases h : ∃ s < prism3Len L₀ L₁ L₂ 2, ¬ (P 2 s ↔ P 2 (s + 1)) <;> simp [h]
      rw [hf0] at h0_lb
      rw [hf1] at h1_lb
      rw [hf2] at h2_lb
      have hnotB : ¬ ((topB 0 = botB 0 ∧ fB 0 = false) ∧
          (topB 1 = botB 1 ∧ fB 1 = false) ∧ (topB 2 = botB 2 ∧ fB 2 = false)) := by
        intro hb
        apply hall_mono
        refine ⟨⟨hb.1.1, ?_⟩, ⟨hb.2.1.1, ?_⟩, ⟨hb.2.2.1, ?_⟩⟩
        · have := hb.1.2; dsimp [fB] at this; simpa using this
        · have := hb.2.1.2; dsimp [fB] at this; simpa using this
        · have := hb.2.2.2; dsimp [fB] at this; simpa using this
      have hcases := prism3_cut_cases (topB 0) (botB 0) (topB 1) (botB 1) (topB 2) (botB 2)
        (fB 0) (fB 1) (fB 2) hnotB
      linarith

end TruthMines.MetricTSPFourThirds
