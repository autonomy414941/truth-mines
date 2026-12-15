import TruthMines.MetricTSPFourThirds.CycleBijection

/-!
# Cyclic-Tour Cut Parity, Connectivity Lower Bound, and Finite-Slot Sum Identities

Proves that for every vertex bijection `σ : Fin n ≃ Fin n` (`3 ≤ n`) and every proper nonempty
subset `S ⊂ Fin n`, the set `cycCutSteps hn σ S` of cycle steps `k ∈ Fin n` crossing `δ(S)` has
**even** cardinality at least `2`, together with exact finite-interval indicator sums on `Fin L`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset

/-- Bijection `k ↦ cycNext hn k` on `Fin n` (`3 ≤ n`). -/
def cycNextEquiv {n : ℕ} (hn : 3 ≤ n) : Fin n ≃ Fin n where
  toFun := cycNext hn
  invFun := cycPrev hn
  left_inv := cycPrev_cycNext hn
  right_inv := cycNext_cycPrev hn

/-- Set of tour step indices `k ∈ Fin n` whose undirected edge `s(σ k, σ (cycNext hn k))`
crosses the cut `δ(S)`. -/
def cycCutSteps {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun k => s(σ k, σ (cycNext hn k)) ∈ cutEdges S

private lemma cut_step_indicator_eq {n : ℕ} (S : Finset (Fin n)) (u v : Fin n) :
    (if s(u, v) ∈ cutEdges S then (1 : ℕ) else 0) +
      2 * (if u ∈ S ∧ v ∈ S then (1 : ℕ) else 0) =
    (if u ∈ S then (1 : ℕ) else 0) + (if v ∈ S then (1 : ℕ) else 0) := by
  simp only [mem_cutEdges_iff]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- For every `σ : Fin n ≃ Fin n` and every `S : Finset (Fin n)`, the number of cyclic tour steps
crossing `δ(S)` is even. -/
theorem even_card_cycCutSteps {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n)
    (S : Finset (Fin n)) :
    Even (cycCutSteps hn σ S).card := by
  have hcard :
      (cycCutSteps hn σ S).card =
        ∑ k : Fin n, if s(σ k, σ (cycNext hn k)) ∈ cutEdges S then (1 : ℕ) else 0 := by
    simp [cycCutSteps]
  have hsum :
      (∑ k : Fin n, if s(σ k, σ (cycNext hn k)) ∈ cutEdges S then (1 : ℕ) else 0) +
        2 * (∑ k : Fin n, if σ k ∈ S ∧ σ (cycNext hn k) ∈ S then (1 : ℕ) else 0) =
      2 * (∑ k : Fin n, if σ k ∈ S then (1 : ℕ) else 0) := by
    have h1 :
        (∑ k : Fin n, if s(σ k, σ (cycNext hn k)) ∈ cutEdges S then (1 : ℕ) else 0) +
          2 * (∑ k : Fin n, if σ k ∈ S ∧ σ (cycNext hn k) ∈ S then (1 : ℕ) else 0) =
        ∑ k : Fin n,
          ((if σ k ∈ S then (1 : ℕ) else 0) +
           (if σ (cycNext hn k) ∈ S then (1 : ℕ) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact cut_step_indicator_eq S (σ k) (σ (cycNext hn k))
    rw [h1, Finset.sum_add_distrib]
    have hshift :
        (∑ k : Fin n, if σ (cycNext hn k) ∈ S then (1 : ℕ) else 0) =
          ∑ k : Fin n, if σ k ∈ S then (1 : ℕ) else 0 :=
      Equiv.sum_comp (cycNextEquiv hn) (fun k => if σ k ∈ S then (1 : ℕ) else 0)
    rw [hshift, two_mul]
  rw [hcard]
  refine ⟨(∑ k : Fin n, if σ k ∈ S then 1 else 0) -
    (∑ k : Fin n, if σ k ∈ S ∧ σ (cycNext hn k) ∈ S then 1 else 0), ?_⟩
  omega

/-- For every `σ : Fin n ≃ Fin n` and every nonempty proper subset `S ⊂ Fin n`, at least `2`
cyclic tour steps cross `δ(S)`. -/
theorem two_le_card_cycCutSteps {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n)
    {S : Finset (Fin n)} (hNe : S.Nonempty) (hProper : S ≠ Finset.univ) :
    2 ≤ (cycCutSteps hn σ S).card := by
  have hEven := even_card_cycCutSteps hn σ S
  have hPos : (cycCutSteps hn σ S).card ≠ 0 := by
    intro hZero
    have hNoCross : ∀ k : Fin n, σ k ∈ S ↔ σ (cycNext hn k) ∈ S := by
      intro k
      have hk_not : k ∉ cycCutSteps hn σ S := by
        rw [Finset.card_eq_zero.mp hZero]
        simp
      simp only [cycCutSteps, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_cutEdges_iff] at hk_not
      tauto
    have hConst : ∀ (j : ℕ) (hj : j < n), (σ ⟨j, hj⟩ ∈ S ↔ σ ⟨0, by omega⟩ ∈ S) := by
      intro j
      induction j with
      | zero => intro _; exact Iff.rfl
      | succ r ih =>
        intro hr1
        have hr0 : r < n := by omega
        have hstep := hNoCross ⟨r, hr0⟩
        rw [cycNext_of_lt hn ⟨r, hr0⟩ hr1] at hstep
        exact hstep.symm.trans (ih hr0)
    rcases hNe with ⟨u₀, hu₀⟩
    have hNotUniv : ∃ v₀ : Fin n, v₀ ∉ S := by
      by_contra hAll
      apply hProper
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact hAll ⟨x, hx⟩
    rcases hNotUniv with ⟨v₀, hv₀⟩
    let ku := σ.symm u₀
    let kv := σ.symm v₀
    have hu_eq : σ ⟨ku.1, ku.2⟩ = u₀ := σ.apply_symm_apply u₀
    have hv_eq : σ ⟨kv.1, kv.2⟩ = v₀ := σ.apply_symm_apply v₀
    have h0S : σ ⟨0, by omega⟩ ∈ S := (hConst ku.1 ku.2).mp (hu_eq.symm ▸ hu₀)
    have h0NotS : σ ⟨0, by omega⟩ ∉ S := fun h => hv₀ (hv_eq ▸ (hConst kv.1 kv.2).mpr h)
    exact h0NotS h0S
  rcases hEven with ⟨r, hr⟩
  omega

/-! ### Finite-Interval Indicator Sums on `Fin L` -/

lemma sum_fin_lt_nat (L : ℕ) :
    ∀ (a : ℕ), a ≤ L → (∑ s : Fin L, if s.1 < a then (1 : ℕ) else 0) = a
  | 0, _ => by simp
  | a + 1, ha => by
    have ih := sum_fin_lt_nat L a (by omega)
    have hsplit :
        (∑ s : Fin L, if s.1 < a + 1 then (1 : ℕ) else 0) =
          (∑ s : Fin L, if s.1 < a then (1 : ℕ) else 0) +
          (∑ s : Fin L, if s = ⟨a, ha⟩ then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : s.1 < a
      · have hne : s ≠ ⟨a, ha⟩ := fun h => by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        have hlt1 : s.1 < a + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : s.1 = a
        · have hs : s = ⟨a, ha⟩ := Fin.ext heq
          simp [hs]
        · have hne : s ≠ ⟨a, ha⟩ := fun h => heq (congrArg Fin.val h)
          have hnot1 : ¬ (s.1 < a + 1) := by omega
          simp [hlt, hnot1, hne]
    rw [hsplit, ih]
    simp

lemma sum_fin_lt_real (L a : ℕ) (ha : a ≤ L) :
    (∑ s : Fin L, if s.1 < a then (1 : ℝ) else 0) = (a : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (sum_fin_lt_nat L a ha)
  push_cast at h
  simpa using h

lemma sum_fin_ge_real (L a : ℕ) (ha : a ≤ L) :
    (∑ s : Fin L, if a ≤ s.1 then (1 : ℝ) else 0) = (L : ℝ) - (a : ℝ) := by
  have htot :
      (∑ s : Fin L, if s.1 < a then (1 : ℝ) else 0) +
        (∑ s : Fin L, if a ≤ s.1 then (1 : ℝ) else 0) = (L : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 :
        (∑ s : Fin L, ((if s.1 < a then (1 : ℝ) else 0) + (if a ≤ s.1 then (1 : ℝ) else 0))) =
          ∑ _s : Fin L, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : s.1 < a
      · have hnot : ¬ (a ≤ s.1) := by omega
        simp [h, hnot]
      · have hge : a ≤ s.1 := by omega
        simp [h, hge]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sum_fin_lt_real L a ha] at htot
  linarith

lemma sum_fin_between_real (L a b : ℕ) (ha : a ≤ L) (hb : b ≤ L) :
    (∑ s : Fin L, if (a ≤ s.1 ∧ s.1 < b) ∨ (b ≤ s.1 ∧ s.1 < a) then (1 : ℝ) else 0) =
      |(a : ℝ) - (b : ℝ)| := by
  by_cases hab : a ≤ b
  · have hadd :
        (∑ s : Fin L, if s.1 < a then (1 : ℝ) else 0) +
          (∑ s : Fin L, if (a ≤ s.1 ∧ s.1 < b) ∨ (b ≤ s.1 ∧ s.1 < a) then (1 : ℝ) else 0) =
        (∑ s : Fin L, if s.1 < b then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : s.1 < a
      · have h2 : s.1 < b := by omega
        simp [h1, h2]
      · by_cases h2 : s.1 < b
        · have hge : a ≤ s.1 := by omega
          simp [h1, h2, hge]
        · have hnot : ¬ (s.1 < a) := h1
          have hge_b : b ≤ s.1 := by omega
          have hnot_or : ¬ ((a ≤ s.1 ∧ s.1 < b) ∨ (b ≤ s.1 ∧ s.1 < a)) := by omega
          simp [h1, h2]
    rw [sum_fin_lt_real L a ha, sum_fin_lt_real L b hb] at hadd
    have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hba : b ≤ a := by omega
    have hadd :
        (∑ s : Fin L, if s.1 < b then (1 : ℝ) else 0) +
          (∑ s : Fin L, if (a ≤ s.1 ∧ s.1 < b) ∨ (b ≤ s.1 ∧ s.1 < a) then (1 : ℝ) else 0) =
        (∑ s : Fin L, if s.1 < a then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : s.1 < b
      · have h2 : s.1 < a := by omega
        simp [h1, h2]
      · by_cases h2 : s.1 < a
        · have hge : b ≤ s.1 := by omega
          simp [h1, h2, hge]
        · simp [h1, h2]
    rw [sum_fin_lt_real L a ha, sum_fin_lt_real L b hb] at hadd
    have hle : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
    rw [abs_of_nonneg (by linarith)]
    linarith

end TruthMines.MetricTSPFourThirds
