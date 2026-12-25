module

public import TruthMines.Results.CycleColoring.Interval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Mallows tuning roots, `t`-binomials, and building-number permutation recurrences

Self-contained proofs of:
- existence of the Mallows tuning root `t ∈ (0, 1)` solving `q * t * [k]_t = (1 + t) * [k + 1]_t`
  whenever `2 * (k + 1) < q * k`;
- Gaussian `t`-factorial and `t`-binomial identities;
- constraint-graph equivalence for `IsProperBuilding` and Lemma 15 recurrences `(10)` and `(11)`
  of Holroyd, Hutchcroft and Levy (`arXiv:1706.09526v1`, §3).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

section QAnalogue

@[simp] theorem qInt_zero (t : ℝ) : qInt 0 t = 0 := by
  simp [qInt]

@[simp] theorem qInt_one (t : ℝ) : qInt 1 t = 1 := by
  simp [qInt]

theorem qInt_succ (m : ℕ) (t : ℝ) : qInt (m + 1) t = qInt m t + t ^ m := by
  simp [qInt, Finset.sum_range_succ]

theorem qInt_succ' (m : ℕ) (t : ℝ) : qInt (m + 1) t = 1 + t * qInt m t := by
  unfold qInt
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']

theorem qInt_add (a b : ℕ) (t : ℝ) :
    qInt (a + b) t = qInt a t + t ^ a * qInt b t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, qInt_succ, ih, qInt_succ, pow_add]
    ring

theorem qInt_mul_sub (m : ℕ) (t : ℝ) :
    qInt m t * (1 - t) = 1 - t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qInt_succ, pow_succ]
    linear_combination ih

theorem qInt_pos {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) : 0 < qInt m t := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  rw [qInt_succ]
  have hnn : 0 ≤ qInt d t := Finset.sum_nonneg fun j _ => (pow_pos ht j).le
  exact add_pos_of_nonneg_of_pos hnn (pow_pos ht d)

theorem qInt_at_one (m : ℕ) : qInt m 1 = (m : ℝ) := by
  simp [qInt]

/-- Existence of a Mallows tuning parameter `t ∈ (0, 1)` whenever `2 * (k + 1) < q * k`. -/
theorem exists_mallows_tuning {k q : ℕ} (hk : 1 ≤ k) (_hq : 3 ≤ q)
    (hbound : 2 * (k + 1) < q * k) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t := by
  let f : ℝ → ℝ := fun t => (q : ℝ) * t * qInt k t - (1 + t) * qInt (k + 1) t
  have hcont : Continuous f := by
    unfold f qInt
    fun_prop
  have hf0 : f 0 = -1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [f, qInt_succ']
  have hf1 : 0 < f 1 := by
    simp only [f, qInt_at_one]
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) < ((q * k : ℕ) : ℝ) := by exact_mod_cast hbound
    push_cast at hcast ⊢
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0]
    exact ⟨by norm_num, hf1.le⟩
  obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, hf0] at hft
    norm_num at hft
  have ht1 : t ≠ 1 := by
    intro h
    rw [h] at hft
    linarith
  exact ⟨t, lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 ht1,
    sub_eq_zero.mp hft⟩

/-- The `t`-factorial `[n]_t! = [1]_t [2]_t ⋯ [n]_t`. -/
def qFac (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => qFac t n * qInt (n + 1) t

theorem qFac_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < qFac t n := by
  induction n with
  | zero => simp [qFac]
  | succ n ih => exact mul_pos ih (qInt_pos (Nat.succ_pos n) ht)

/-- Gaussian `t`-binomial coefficient defined by Pascal's recursion (`arXiv:1706.09526v1`, §3, eq. (20)). -/
def qBinom (t : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, s + 1 => qBinom t r (s + 1) + t ^ (r - s) * qBinom t r s

theorem qBinom_eq_zero_of_lt (t : ℝ) : ∀ {r s : ℕ}, r < s → qBinom t r s = 0
  | 0, _ + 1, _ => rfl
  | r + 1, s + 1, h => by
    rw [qBinom, qBinom_eq_zero_of_lt t (by omega : r < s + 1),
      qBinom_eq_zero_of_lt t (by omega : r < s), mul_zero, add_zero]

@[simp] theorem qBinom_self (t : ℝ) (r : ℕ) : qBinom t r r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [qBinom, qBinom_eq_zero_of_lt t (Nat.lt_succ_self r), Nat.sub_self, pow_zero,
      one_mul, zero_add, ih]

theorem qBinom_mul_qFac (t : ℝ) :
    ∀ {r s : ℕ}, s ≤ r → qBinom t r s * qFac t s * qFac t (r - s) = qFac t r
  | r, 0, _ => by simp [qBinom, qFac]
  | r + 1, s + 1, hsr => by
    rcases eq_or_lt_of_le hsr with heq | hlt
    · have hrs : r = s := by omega
      subst hrs
      simp [qFac]
    · have hs1 : s + 1 ≤ r := by omega
      have hs0 : s ≤ r := by omega
      obtain ⟨d, hd⟩ : ∃ d, r - s = d + 1 := ⟨r - s - 1, by omega⟩
      have hd' : r - (s + 1) = d := by omega
      have hsub : (r + 1) - (s + 1) = d + 1 := by omega
      rw [hsub, qBinom, add_mul, add_mul]
      have ih1 := qBinom_mul_qFac t hs1
      rw [hd'] at ih1
      have ih0 := qBinom_mul_qFac t hs0
      rw [hd] at ih0
      have hterm1 :
          qBinom t r (s + 1) * qFac t (s + 1) * qFac t (d + 1) =
            qFac t r * qInt (d + 1) t := by
        rw [show qFac t (d + 1) = qFac t d * qInt (d + 1) t from rfl]
        calc qBinom t r (s + 1) * qFac t (s + 1) * (qFac t d * qInt (d + 1) t)
            = (qBinom t r (s + 1) * qFac t (s + 1) * qFac t d) * qInt (d + 1) t := by ring
          _ = qFac t r * qInt (d + 1) t := by rw [ih1]
      have hterm2 :
          t ^ (r - s) * qBinom t r s * qFac t (s + 1) * qFac t (d + 1) =
            qFac t r * (t ^ (d + 1) * qInt (s + 1) t) := by
        rw [hd, show qFac t (s + 1) = qFac t s * qInt (s + 1) t from rfl]
        calc t ^ (d + 1) * qBinom t r s * (qFac t s * qInt (s + 1) t) * qFac t (d + 1)
            = (qBinom t r s * qFac t s * qFac t (d + 1)) * (t ^ (d + 1) * qInt (s + 1) t) := by
                ring
          _ = qFac t r * (t ^ (d + 1) * qInt (s + 1) t) := by rw [ih0]
      rw [hterm1, hterm2, ← mul_add, ← qInt_add (d + 1) (s + 1) t,
        show (d + 1) + (s + 1) = r + 1 by omega]
      rfl

theorem qBinom_dual_pascal {t : ℝ} (ht : 0 < t) (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    qBinom t (m + 1 + k) k =
      t ^ k * qBinom t (m + k) k + qBinom t (m + k) (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hden : qFac t (k' + 1) * qFac t (m + 1) ≠ 0 :=
    (mul_pos (qFac_pos ht (k' + 1)) (qFac_pos ht (m + 1))).ne'
  apply mul_right_cancel₀ hden
  have h1 := qBinom_mul_qFac t (r := m + 1 + (k' + 1)) (s := k' + 1) (by omega)
  rw [show m + 1 + (k' + 1) - (k' + 1) = m + 1 by omega] at h1
  have h2 := qBinom_mul_qFac t (r := m + (k' + 1)) (s := k' + 1) (by omega)
  rw [show m + (k' + 1) - (k' + 1) = m by omega] at h2
  have h3 := qBinom_mul_qFac t (r := m + (k' + 1)) (s := k') (by omega)
  rw [show m + (k' + 1) - k' = m + 1 by omega] at h3
  rw [← mul_assoc, h1, Nat.add_sub_cancel, add_mul]
  have hr1 : t ^ (k' + 1) * qBinom t (m + (k' + 1)) (k' + 1) *
      (qFac t (k' + 1) * qFac t (m + 1)) =
      qFac t (m + (k' + 1)) * (t ^ (k' + 1) * qInt (m + 1) t) := by
    rw [show qFac t (m + 1) = qFac t m * qInt (m + 1) t from rfl]
    calc t ^ (k' + 1) * qBinom t (m + (k' + 1)) (k' + 1) *
          (qFac t (k' + 1) * (qFac t m * qInt (m + 1) t))
        = (qBinom t (m + (k' + 1)) (k' + 1) * qFac t (k' + 1) * qFac t m) *
            (t ^ (k' + 1) * qInt (m + 1) t) := by ring
      _ = _ := by rw [h2]
  have hr2 : qBinom t (m + (k' + 1)) k' * (qFac t (k' + 1) * qFac t (m + 1)) =
      qFac t (m + (k' + 1)) * qInt (k' + 1) t := by
    rw [show qFac t (k' + 1) = qFac t k' * qInt (k' + 1) t from rfl]
    calc qBinom t (m + (k' + 1)) k' * ((qFac t k' * qInt (k' + 1) t) * qFac t (m + 1))
        = (qBinom t (m + (k' + 1)) k' * qFac t k' * qFac t (m + 1)) * qInt (k' + 1) t := by
            ring
      _ = _ := by rw [h3]
  rw [hr1, hr2, ← mul_add, add_comm (t ^ (k' + 1) * _), ← qInt_add (k' + 1) (m + 1) t,
    show (k' + 1) + (m + 1) = m + (k' + 1) + 1 by omega,
    show m + 1 + (k' + 1) = m + (k' + 1) + 1 by omega]
  rfl

end QAnalogue

section ConstraintGraph

variable {α : Type}

/-- Constraint-graph formulation of `σ ⊢ w` (`arXiv:1706.09526v1`, §2). -/
def IsConstraintColoring {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → α) : Prop :=
  ∀ i j : Fin n, i < j →
    (∀ r : Fin n, i < r → r < j → σ i < σ r ∧ σ j < σ r) → w i ≠ w j

private theorem pairwise_lt_finRange (n : ℕ) :
    (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp [hab]

private theorem isChain_map_of_adj {β : Type} (w : β → α) :
    ∀ (L : List β),
      (∀ (u : List β) (i j : β) (v : List β), L = u ++ i :: j :: v → w i ≠ w j) →
      (L.map w).IsChain (· ≠ ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: rest, h => by
    refine List.IsChain.cons_cons (h [] a b rest rfl) (isChain_map_of_adj w (b :: rest) ?_)
    intro u i j v heq
    exact h (a :: u) i j v (by simp [heq])

private theorem ne_of_isChain_map_split {β : Type} (w : β → α) :
    ∀ (u : List β) (i j : β) (v : List β),
      ((u ++ i :: j :: v).map w).IsChain (· ≠ ·) → w i ≠ w j
  | [], _, _, _, h => (List.isChain_cons_cons.mp h).1
  | [_], i, j, v, h => ne_of_isChain_map_split w [] i j v (List.isChain_cons_cons.mp h).2
  | _ :: b :: u, i, j, v, h =>
    ne_of_isChain_map_split w (b :: u) i j v (List.isChain_cons_cons.mp h).2

private theorem filter_split_of_pairwise_lt {n : ℕ} (P : Fin n → Bool) :
    ∀ {L : List (Fin n)}, L.Pairwise (· < ·) →
      ∀ (u : List (Fin n)) (i j : Fin n) (v : List (Fin n)),
        L.filter P = u ++ i :: j :: v →
        i < j ∧ P i = true ∧ P j = true ∧
          ∀ r ∈ L, i < r → r < j → P r = false
  | [], _, u, i, j, v, h => by
    have hlen : ([] : List (Fin n)).length = (u ++ i :: j :: v).length := by rw [← h]; rfl
    simp at hlen
  | x :: xs, hpw, u, i, j, v, h => by
    rcases List.pairwise_cons.mp hpw with ⟨hxl, hxs⟩
    by_cases hPx : P x = true
    · rw [List.filter_cons_of_pos hPx] at h
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        have hmem_j : j ∈ xs.filter P := by rw [htail]; simp
        rcases List.mem_filter.mp hmem_j with ⟨hj_xs, hPj⟩
        refine ⟨hxl j hj_xs, hPx, hPj, ?_⟩
        intro r hr hir hrj
        rcases List.mem_cons.mp hr with rfl | hr_xs
        · exact absurd hir (lt_irrefl _)
        · by_contra hPr_ne
          have hPr : P r = true := Bool.eq_true_of_not_eq_false hPr_ne
          have hrmem : r ∈ xs.filter P := List.mem_filter.mpr ⟨hr_xs, hPr⟩
          rw [htail] at hrmem
          rcases List.mem_cons.mp hrmem with rfl | hrv
          · exact absurd hrj (lt_irrefl _)
          · have hpw_f : (xs.filter P).Pairwise (· < ·) := hxs.filter P
            rw [htail] at hpw_f
            have hjr : j < r := (List.pairwise_cons.mp hpw_f).1 r hrv
            exact absurd (lt_trans hrj hjr) (lt_irrefl _)
      | cons u₀ us =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨hij, hPi, hPj, hmid⟩ := filter_split_of_pairwise_lt P hxs us i j v htail
        refine ⟨hij, hPi, hPj, ?_⟩
        intro r hr hir hrj
        rcases List.mem_cons.mp hr with rfl | hr_xs
        · have himem : i ∈ xs := (List.mem_filter.mp (by rw [htail]; simp)).1
          exact absurd (lt_trans (hxl i himem) hir) (lt_irrefl _)
        · exact hmid r hr_xs hir hrj
    · rw [List.filter_cons_of_neg hPx] at h
      obtain ⟨hij, hPi, hPj, hmid⟩ := filter_split_of_pairwise_lt P hxs u i j v h
      refine ⟨hij, hPi, hPj, ?_⟩
      intro r hr hir hrj
      rcases List.mem_cons.mp hr with rfl | hr_xs
      · have himem : i ∈ xs := (List.mem_filter.mp (by rw [h]; simp)).1
        exact absurd (lt_trans (hxl i himem) hir) (lt_irrefl _)
      · exact hmid r hr_xs hir hrj

private theorem exists_filter_adj_of_lt {n : ℕ} (P : Fin n → Bool) {i j : Fin n}
    (hij : i < j) (hPi : P i = true) (hPj : P j = true)
    (hmid : ∀ r : Fin n, i < r → r < j → P r = false) :
    ∃ u v : List (Fin n), (List.finRange n).filter P = u ++ i :: j :: v := by
  set L := List.finRange n
  set mid := (L.drop (i.val + 1)).take (j.val - i.val - 1)
  have hdecomp : L = L.take i.val ++ i :: mid ++ j :: L.drop (j.val + 1) := by
    have hi_lt : i.val < L.length := by simp [L]
    have hj_lt : j.val < L.length := by simp [L]
    have h1 : L.take (j.val + 1) ++ L.drop (j.val + 1) = L := List.take_append_drop _ _
    have h2 : L.take (j.val + 1) = L.take j.val ++ [j] := by
      rw [List.take_succ_eq_append_getElem hj_lt]; simp [L]
    have h3 : L.take j.val = L.take (i.val + 1) ++ (L.drop (i.val + 1)).take (j.val - (i.val + 1)) := by
      have hle : i.val + 1 ≤ j.val := hij
      conv_lhs => rw [← Nat.add_sub_of_le hle, List.take_add]
    have h4 : L.take (i.val + 1) = L.take i.val ++ [i] := by
      rw [List.take_succ_eq_append_getElem hi_lt]; simp [L]
    calc L = L.take (j.val + 1) ++ L.drop (j.val + 1) := h1.symm
      _ = (L.take j.val ++ [j]) ++ L.drop (j.val + 1) := by rw [h2]
      _ = ((L.take (i.val + 1) ++ (L.drop (i.val + 1)).take (j.val - (i.val + 1))) ++ [j]) ++
            L.drop (j.val + 1) := by rw [h3]
      _ = (((L.take i.val ++ [i]) ++ mid) ++ [j]) ++ L.drop (j.val + 1) := by
            rw [h4, show j.val - (i.val + 1) = j.val - i.val - 1 by omega]
      _ = L.take i.val ++ i :: mid ++ j :: L.drop (j.val + 1) := by simp [List.append_assoc]
  have hmid_nil : mid.filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rcases List.getElem_of_mem hr with ⟨k, hk, rfl⟩
    have hlen_mid : mid.length = j.val - i.val - 1 := by simp [mid, L]; omega
    have hval : (mid[k]'hk).val = i.val + 1 + k := by simp [mid, L]
    have h1 : i < mid[k]'hk := by rw [Fin.lt_def, hval]; omega
    have h2 : mid[k]'hk < j := by rw [Fin.lt_def, hval]; omega
    simp [hmid _ h1 h2]
  refine ⟨(L.take i.val).filter P, (L.drop (j.val + 1)).filter P, ?_⟩
  conv_lhs => rw [hdecomp]
  simp [List.filter_append, hPi, hPj, hmid_nil, List.append_assoc]

theorem isProperBuilding_iff_constraint {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → α) :
    IsProperBuilding σ w ↔ IsConstraintColoring σ w := by
  constructor
  · intro hpb i j hij hmid
    let m : Fin n := max (σ i) (σ j)
    let P : Fin n → Bool := fun x => decide (σ x ≤ m)
    have hPi : P i = true := decide_eq_true (le_max_left _ _)
    have hPj : P j = true := decide_eq_true (le_max_right _ _)
    have hPm : ∀ r : Fin n, i < r → r < j → P r = false := by
      intro r hir hrj
      rcases hmid r hir hrj with ⟨h1, h2⟩
      exact decide_eq_false (not_le.mpr (max_lt h1 h2))
    obtain ⟨u, v, huv⟩ := exists_filter_adj_of_lt P hij hPi hPj hPm
    have hch := hpb m
    change (((List.finRange n).filter P).map w).IsChain (· ≠ ·) at hch
    rw [huv] at hch
    exact ne_of_isChain_map_split w u i j v hch
  · intro hcc m
    let P : Fin n → Bool := fun x => decide (σ x ≤ m)
    refine isChain_map_of_adj w ((List.finRange n).filter P) ?_
    intro u i j v huv
    obtain ⟨hij, hPi, hPj, hmid⟩ :=
      filter_split_of_pairwise_lt P (pairwise_lt_finRange n) u i j v huv
    have hσi : σ i ≤ m := of_decide_eq_true hPi
    have hσj : σ j ≤ m := of_decide_eq_true hPj
    refine hcc i j hij fun r hir hrj => ?_
    have hPr : P r = false := hmid r (List.mem_finRange r) hir hrj
    have hmr : m < σ r := not_le.mp (of_decide_eq_false hPr)
    exact ⟨lt_of_le_of_lt hσi hmr, lt_of_le_of_lt hσj hmr⟩

end ConstraintGraph

section BuildingRecurrence

open scoped Classical

variable {α : Type}

private def predAt {n : ℕ} (i₀ j : Fin (n + 1)) (h : j ≠ i₀) : Fin n :=
  if hlt : j < i₀ then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have : ¬ (j.val < i₀.val) := hlt
    have : j.val ≠ i₀.val := fun he => h (Fin.ext he)
    omega⟩

private theorem succAbove_predAt {n : ℕ} (i₀ j : Fin (n + 1)) (h : j ≠ i₀) :
    i₀.succAbove (predAt i₀ j h) = j := by
  unfold predAt
  split_ifs with hlt
  · ext; simp [Fin.succAbove, hlt]
  · have hgt : i₀.val < j.val := by
      have : j.val ≠ i₀.val := fun he => h (Fin.ext he)
      omega
    have hx : ¬ ((⟨j.val - 1, by omega⟩ : Fin n).castSucc < i₀) := by
      rw [Fin.lt_def]; change ¬ (j.val - 1 < i₀.val); omega
    ext; simp only [Fin.succAbove, hx, ↓reduceIte, Fin.val_succ]
    omega

private theorem predAt_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (x : Fin n) :
    predAt i₀ (i₀.succAbove x) (Fin.succAbove_ne i₀ x) = x := by
  apply Fin.succAbove_right_injective (p := i₀)
  exact succAbove_predAt i₀ (i₀.succAbove x) (Fin.succAbove_ne i₀ x)

private def liftPermFun {n : ℕ} (i₀ : Fin (n + 1)) (τ : Fin n → Fin n)
    (j : Fin (n + 1)) : Fin (n + 1) :=
  if h : j = i₀ then Fin.last n else (τ (predAt i₀ j h)).castSucc

private def unliftPermFun {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n) : Fin n :=
  let i₀ := σ.symm (Fin.last n)
  have hne : σ (i₀.succAbove x) ≠ Fin.last n := by
    intro hlast
    have : i₀.succAbove x = i₀ := σ.injective (hlast.trans (σ.apply_symm_apply _).symm)
    exact Fin.succAbove_ne i₀ x this
  ⟨(σ (i₀.succAbove x)).val, by
    have := (σ (i₀.succAbove x)).isLt
    have : (σ (i₀.succAbove x)).val ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩

private def liftPerm {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := liftPermFun i₀ τ
  invFun k :=
    if hk : k = Fin.last n then i₀
    else i₀.succAbove (τ.symm ⟨k.val, by
      have : k.val ≠ n := fun hv => hk (Fin.ext hv)
      omega⟩)
  left_inv j := by
    dsimp only [liftPermFun]
    by_cases hj : j = i₀
    · subst hj; simp
    · simp only [hj, ↓reduceDIte]
      have hne : (τ (predAt i₀ j hj)).castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
      simp only [hne, ↓reduceDIte, Fin.val_castSucc, Fin.eta, Equiv.symm_apply_apply,
        succAbove_predAt]
  right_inv k := by
    dsimp only [liftPermFun]
    by_cases hk : k = Fin.last n
    · subst hk; simp
    · simp only [hk, ↓reduceDIte, Fin.succAbove_ne, predAt_succAbove, Equiv.apply_symm_apply]
      ext; rfl

private theorem liftPerm_at {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    liftPerm i₀ τ i₀ = Fin.last n := by
  change liftPermFun i₀ τ i₀ = Fin.last n
  simp [liftPermFun]

private theorem liftPerm_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (x : Fin n) :
    liftPerm i₀ τ (i₀.succAbove x) = (τ x).castSucc := by
  change liftPermFun i₀ τ (i₀.succAbove x) = (τ x).castSucc
  unfold liftPermFun
  simp [Fin.succAbove_ne, predAt_succAbove]

private def unliftPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun := unliftPermFun σ
  invFun y :=
    let i₀ := σ.symm (Fin.last n)
    have hne : σ.symm y.castSucc ≠ i₀ := by
      intro heq
      have := congrArg σ heq
      simp only [i₀, Equiv.apply_symm_apply] at this
      exact Fin.castSucc_ne_last y this
    predAt i₀ (σ.symm y.castSucc) hne
  left_inv x := by
    have hcast : (unliftPermFun σ x).castSucc =
        σ ((σ.symm (Fin.last n)).succAbove x) := by
      ext; rfl
    simp only [hcast, Equiv.symm_apply_apply, predAt_succAbove]
  right_inv y := by
    dsimp only [unliftPermFun]
    ext
    simp only [succAbove_predAt, Equiv.apply_symm_apply, Fin.val_castSucc]

private def permDecompEquiv (n : ℕ) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := liftPerm p.1 p.2
  invFun σ := (σ.symm (Fin.last n), unliftPerm σ)
  left_inv := by
    rintro ⟨i₀, τ⟩
    have hi : (liftPerm i₀ τ).symm (Fin.last n) = i₀ :=
      (liftPerm i₀ τ).symm_apply_eq.mpr (liftPerm_at i₀ τ).symm
    ext
    · exact congrArg Fin.val hi
    · rename_i x
      change (unliftPermFun (liftPerm i₀ τ) x).val = (τ x).val
      dsimp only [unliftPermFun]
      simp only [hi, liftPerm_succAbove, Fin.val_castSucc]
  right_inv σ := by
    ext j
    by_cases hj : j = σ.symm (Fin.last n)
    · rw [hj, liftPerm_at, σ.apply_symm_apply]
    · set i₀ := σ.symm (Fin.last n)
      rw [← succAbove_predAt i₀ j hj, liftPerm_succAbove]
      change (unliftPermFun σ (predAt i₀ j hj)).val = (σ (i₀.succAbove (predAt i₀ j hj))).val
      rfl

private theorem invCount_liftPerm {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    invCount (liftPerm i₀ τ) = (n - i₀.val) + invCount τ := by
  set σ := liftPerm i₀ τ
  set S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
  set S₁ := S.filter fun p => p.1 = i₀
  set S₂ := S.filter fun p => p.1 ≠ i₀
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S₁ ∪ S₂ = S := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    tauto
  have hpart : S.card = S₁.card + S₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change S.card = _
  rw [hpart]
  congr 1
  · have hS₁ : S₁ = (Finset.univ.filter fun b : Fin (n + 1) => i₀ < b).map
        ⟨fun b => (i₀, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨⟨hab, _⟩, rfl⟩
        exact ⟨b, hab, rfl⟩
      · rintro ⟨b', hb', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨⟨hb', ?_⟩, rfl⟩
        have hbne : b' ≠ i₀ := hb'.ne'
        have hσb : σ b' ≠ Fin.last n := by
          intro hlast
          apply hbne
          exact σ.injective (hlast.trans (liftPerm_at i₀ τ).symm)
        rw [show σ i₀ = Fin.last n from liftPerm_at i₀ τ]
        exact lt_of_le_of_ne (Fin.le_last _) hσb
    rw [hS₁, Finset.card_map]
    have hbij : ((Finset.univ : Finset (Fin (n + 1))).filter fun b => i₀ < b).card =
        (Finset.Ioo i₀.val (n + 1)).card := by
      refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_Ioo.mpr ⟨hb, b.isLt⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext h
      · intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hm1, hm2⟩
        exact ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  · unfold invCount
    have hp2_ne {p : Fin (n + 1) × Fin (n + 1)} (hp : p ∈ S₂) : p.2 ≠ i₀ := by
      intro hp2
      have hσ : σ p.2 < σ p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
      rw [hp2, show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at hσ
      exact not_lt.mpr (Fin.le_last _) hσ
    refine Finset.card_bij
      (fun p hp => (predAt i₀ p.1 (Finset.mem_filter.mp hp).2, predAt i₀ p.2 (hp2_ne hp)))
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp1⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, hab, hσab⟩
      set x := predAt i₀ p.1 hp1
      set y := predAt i₀ p.2 (hp2_ne hp)
      have ha : i₀.succAbove x = p.1 := succAbove_predAt i₀ p.1 hp1
      have hb : i₀.succAbove y = p.2 := succAbove_predAt i₀ p.2 (hp2_ne hp)
      rw [← ha, ← hb] at hab hσab
      have hxy : x < y := Fin.succAbove_lt_succAbove_iff.mp hab
      rw [show σ (i₀.succAbove y) = (τ y).castSucc from liftPerm_succAbove i₀ τ y,
          show σ (i₀.succAbove x) = (τ x).castSucc from liftPerm_succAbove i₀ τ x] at hσab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, Fin.castSucc_lt_castSucc_iff.mp hσab⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have h1 := congrArg i₀.succAbove hx
      have h2 := congrArg i₀.succAbove hy
      rw [succAbove_predAt, succAbove_predAt] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hxy, hτ⟩
      let p : Fin (n + 1) × Fin (n + 1) := (i₀.succAbove q.1, i₀.succAbove q.2)
      have hp1 : p.1 ≠ i₀ := Fin.succAbove_ne i₀ q.1
      have hpS : p ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succAbove_lt_succAbove_iff.mpr hxy, ?_⟩
        dsimp only [p, σ]
        rw [liftPerm_succAbove, liftPerm_succAbove]
        exact Fin.castSucc_lt_castSucc_iff.mpr hτ
      refine ⟨p, Finset.mem_filter.mpr ⟨hpS, hp1⟩, ?_⟩
      dsimp only [p]
      exact Prod.ext (predAt_succAbove i₀ q.1) (predAt_succAbove i₀ q.2)

private theorem isConstraintColoring_liftPerm {n : ℕ} (i₀ : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (w : Fin (n + 1) → α) :
    IsConstraintColoring (liftPerm i₀ τ) w ↔
      (∀ a : Fin n, w a.castSucc ≠ w a.succ) ∧
        IsConstraintColoring τ (w ∘ i₀.succAbove) := by
  set σ := liftPerm i₀ τ
  constructor
  · intro hcc
    refine ⟨fun a => ?_, fun x y hxy hmid => ?_⟩
    · refine hcc a.castSucc a.succ a.castSucc_lt_succ fun r h1 h2 => ?_
      rw [Fin.lt_def] at h1 h2
      change a.val < r.val at h1
      change r.val < a.val + 1 at h2
      omega
    · refine hcc (i₀.succAbove x) (i₀.succAbove y)
        (Fin.succAbove_lt_succAbove_iff.mpr hxy) fun r hr1 hr2 => ?_
      by_cases hri : r = i₀
      · rw [hri, show σ i₀ = Fin.last n from liftPerm_at i₀ τ,
            show σ (i₀.succAbove x) = (τ x).castSucc from liftPerm_succAbove i₀ τ x,
            show σ (i₀.succAbove y) = (τ y).castSucc from liftPerm_succAbove i₀ τ y]
        exact ⟨Fin.castSucc_lt_last _, Fin.castSucc_lt_last _⟩
      · set z := predAt i₀ r hri
        have hz : i₀.succAbove z = r := succAbove_predAt i₀ r hri
        rw [← hz] at hr1 hr2 ⊢
        have hxz : x < z := Fin.succAbove_lt_succAbove_iff.mp hr1
        have hzy : z < y := Fin.succAbove_lt_succAbove_iff.mp hr2
        rcases hmid z hxz hzy with ⟨h1, h2⟩
        dsimp only [σ]
        rw [liftPerm_succAbove, liftPerm_succAbove, liftPerm_succAbove]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr h1, Fin.castSucc_lt_castSucc_iff.mpr h2⟩
  · rintro ⟨hprop, hτ⟩ i j hij hmid
    have hij_val : i.val < j.val := hij
    by_cases hadj : i.val + 1 = j.val
    · let a : Fin n := ⟨i.val, by omega⟩
      have hi : i = a.castSucc := Fin.ext rfl
      have hj : j = a.succ := Fin.ext hadj.symm
      rw [hi, hj]
      exact hprop a
    · have hgap : ∃ r : Fin (n + 1), i < r ∧ r < j := by
        refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
        · rw [Fin.lt_def]; change i.val < i.val + 1; omega
        · rw [Fin.lt_def]; change i.val + 1 < j.val; omega
      have hni : i ≠ i₀ := by
        intro hi0
        rcases hgap with ⟨r, hir, hrj⟩
        have h1 := (hmid r hir hrj).1
        rw [hi0, show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at h1
        exact not_lt.mpr (Fin.le_last _) h1
      have hnj : j ≠ i₀ := by
        intro hj0
        rcases hgap with ⟨r, hir, hrj⟩
        have h2 := (hmid r hir hrj).2
        rw [hj0, show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at h2
        exact not_lt.mpr (Fin.le_last _) h2
      set x := predAt i₀ i hni
      set y := predAt i₀ j hnj
      have hxi : i₀.succAbove x = i := succAbove_predAt i₀ i hni
      have hyj : i₀.succAbove y = j := succAbove_predAt i₀ j hnj
      rw [← hxi, ← hyj] at hij hmid ⊢
      have hxy : x < y := Fin.succAbove_lt_succAbove_iff.mp hij
      refine hτ x y hxy fun z hxz hzy => ?_
      rcases hmid (i₀.succAbove z) (Fin.succAbove_lt_succAbove_iff.mpr hxz)
        (Fin.succAbove_lt_succAbove_iff.mpr hzy) with ⟨h1, h2⟩
      dsimp only [σ] at h1 h2
      rw [liftPerm_succAbove, liftPerm_succAbove] at h1 h2
      exact ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2⟩

@[simp] theorem buildingNumber_nil (t : ℝ) : buildingNumber t ([] : List α) = 1 := by
  unfold buildingNumber
  change (∑ σ : Equiv.Perm (Fin 0),
    if IsProperBuilding σ ([].get : Fin 0 → α) then t ^ invCount σ else 0) = 1
  rw [Fintype.sum_unique]
  have hpb : IsProperBuilding (default : Equiv.Perm (Fin 0)) ([].get : Fin 0 → α) :=
    fun m => m.elim0
  have hinv : invCount (default : Equiv.Perm (Fin 0)) = 0 := rfl
  simp only [hpb, ↓reduceIte, hinv, pow_zero]

theorem isChain_iff_adj_get {w : List α} :
    w.IsChain (· ≠ ·) ↔
      ∀ (a : ℕ) (ha : a + 1 < w.length),
        w.get ⟨a, by omega⟩ ≠ w.get ⟨a + 1, ha⟩ := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.isChain_singleton, List.length_singleton, true_iff]
      intro a ha; omega
    | cons y ys =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hxy, hrest⟩ a ha
        rcases a with _ | a
        · exact hxy
        · exact hrest a (by simp at ha ⊢; omega)
      · intro h
        refine ⟨h 0 (by simp), fun a ha => h (a + 1) (by simp at ha ⊢; omega)⟩

private theorem buildingNumber_eq_ofFn {n : ℕ} (t : ℝ) (w : List α) (hw : w.length = n) :
    buildingNumber t w =
      ∑ σ : Equiv.Perm (Fin n),
        if IsConstraintColoring σ (fun i : Fin n => w.get (i.cast hw.symm)) then
          t ^ invCount σ
        else 0 := by
  unfold buildingNumber
  simp only [isProperBuilding_iff_constraint]
  let eP : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin w.length) :=
    Equiv.permCongr (finCongr hw.symm)
  rw [← eP.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hinv : invCount (eP σ) = invCount σ := by
    unfold invCount
    refine Finset.card_bij
      (fun p _ => (p.1.cast hw, p.2.cast hw))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [eP, Equiv.permCongr_apply, finCongr] using h2)
      (fun p₁ _ p₂ _ h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hv1 : p₁.1.val = p₂.1.val := by simpa using congrArg Fin.val h1
        have hv2 : p₁.2.val = p₂.2.val := by simpa using congrArg Fin.val h2
        exact Prod.ext (Fin.ext hv1) (Fin.ext hv2))
      (fun q hq => ⟨(q.1.cast hw.symm, q.2.cast hw.symm), by
        rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [eP, Equiv.permCongr_apply, finCongr] using h2, by ext <;> rfl⟩)
  have hcc : IsConstraintColoring (eP σ) w.get ↔
      IsConstraintColoring σ (fun i : Fin n => w.get (i.cast hw.symm)) := by
    constructor
    · intro h1 i j hij hm
      refine h1 (i.cast hw.symm) (j.cast hw.symm) hij fun r hr1 hr2 => ?_
      rcases hm (r.cast hw) hr1 hr2 with ⟨m1, m2⟩
      simpa [eP, Equiv.permCongr_apply, finCongr] using And.intro m1 m2
    · intro h1 i j hij hm
      have := h1 (i.cast hw) (j.cast hw) hij fun r hr1 hr2 => by
        rcases hm (r.cast hw.symm) hr1 hr2 with ⟨m1, m2⟩
        simpa [eP, Equiv.permCongr_apply, finCongr] using And.intro m1 m2
      simpa using this
  rw [hinv]
  by_cases h : IsConstraintColoring σ (fun i : Fin n => w.get (i.cast hw.symm))
  · have h' := hcc.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ IsConstraintColoring (eP σ) w.get := fun hc => h (hcc.mp hc)
    simp only [h, h', ↓reduceIte]

/-- Holroyd–Hutchcroft–Levy Lemma 15, eq. (10) (`arXiv:1706.09526v1`, §3, `\eqref{eq:Brecurrence}`). -/
theorem buildingNumber_rec (t : ℝ) (w : List α) {n : ℕ} (hw : w.length = n + 1) :
    buildingNumber t w =
      if w.IsChain (· ≠ ·) then
        ∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)
      else 0 := by
  let wFn : Fin (n + 1) → α := fun i => w.get (i.cast hw.symm)
  rw [buildingNumber_eq_ofFn t w hw, ← (permDecompEquiv n).sum_comp, Fintype.sum_prod_type]
  have hchain_iff : w.IsChain (· ≠ ·) ↔ ∀ a : Fin n, wFn a.castSucc ≠ wFn a.succ := by
    rw [isChain_iff_adj_get]
    constructor
    · intro h a
      exact h a.val (by rw [hw]; omega)
    · intro h a ha
      exact h ⟨a, by omega⟩
  have herase (i₀ : Fin (n + 1)) :
      buildingNumber t (w.eraseIdx i₀.val) =
        ∑ τ : Equiv.Perm (Fin n),
          if IsConstraintColoring τ (wFn ∘ i₀.succAbove) then t ^ invCount τ else 0 := by
    have hlen_e : (w.eraseIdx i₀.val).length = n := by
      rw [List.length_eraseIdx]; split_ifs <;> omega
    rw [buildingNumber_eq_ofFn t (w.eraseIdx i₀.val) hlen_e]
    have hfun : (fun x : Fin n => (w.eraseIdx i₀.val).get (x.cast hlen_e.symm)) =
        wFn ∘ i₀.succAbove := by
      funext x
      change (w.eraseIdx i₀.val)[x.val]'(by omega) = wFn (i₀.succAbove x)
      rw [List.getElem_eraseIdx]
      by_cases hlt : x.val < i₀.val
      · have hlt' : x.castSucc < i₀ := hlt
        simp only [hlt, ↓reduceDIte, wFn, Fin.succAbove, hlt', ↓reduceIte]
        rfl
      · have hlt' : ¬ (x.castSucc < i₀) := hlt
        simp only [hlt, ↓reduceDIte, wFn, Fin.succAbove, hlt', ↓reduceIte]
        rfl
    rw [hfun]
  by_cases hch : w.IsChain (· ≠ ·)
  · simp only [hch, ↓reduceIte]
    have hprop := hchain_iff.mp hch
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [herase i₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change (if IsConstraintColoring (liftPerm i₀ τ) wFn then t ^ invCount (liftPerm i₀ τ) else 0) = _
    rw [isConstraintColoring_liftPerm, invCount_liftPerm, pow_add]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨hprop, h2⟩ h1
    · simp
  · simp only [hch, ↓reduceIte]
    have hnprop : ¬ ∀ a : Fin n, wFn a.castSucc ≠ wFn a.succ := fun h => hch (hchain_iff.mpr h)
    refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun τ _ => ?_
    change (if IsConstraintColoring (liftPerm i₀ τ) wFn then t ^ invCount (liftPerm i₀ τ) else 0) = 0
    rw [isConstraintColoring_liftPerm]
    simp only [hnprop, false_and, ↓reduceIte]

theorem buildingNumber_eq_zero_of_not_isChain (t : ℝ) {w : List α}
    (h : ¬ w.IsChain (· ≠ ·)) : buildingNumber t w = 0 := by
  cases w with
  | nil => exact absurd List.IsChain.nil h
  | cons a ws =>
    rw [buildingNumber_rec t (a :: ws) (n := ws.length) rfl]
    simp only [h, ↓reduceIte]

/-- Holroyd–Hutchcroft–Levy Lemma 15, eq. (11) (`arXiv:1706.09526v1`, §3, `\eqref{eq:Brecurrence2}`). -/
theorem buildingNumber_rec_sub (t : ℝ) (w : List α) {n : ℕ} (hw : w.length = n + 1) :
    buildingNumber t w =
      (∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)) -
      (1 + t) * ∑ j : Fin n,
        if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
          t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
        else 0 := by
  by_cases hch : w.IsChain (· ≠ ·)
  · rw [buildingNumber_rec t w hw]
    simp only [hch, ↓reduceIte]
    have hdup : (∑ j : Fin n,
        if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
          t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne := (isChain_iff_adj_get.mp hch) j.val (by omega)
      split_ifs with heq
      · exact absurd heq hne
      · rfl
    rw [hdup, mul_zero, sub_zero]
  · rw [buildingNumber_eq_zero_of_not_isChain t hch]
    set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hch
      rw [isChain_iff_adj_get]
      intro a ha heq
      have hmem : (⟨a, by omega⟩ : Fin n) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    have hnot_chain_erase (j : Fin n) (hj : j ∈ S) (i : Fin (n + 1))
        (hi1 : i.val ≠ j.val) (hi2 : i.val ≠ j.val + 1) :
        ¬ (w.eraseIdx i.val).IsChain (· ≠ ·) := by
      have hj_eq : w[j.val]'(by omega) = w[j.val + 1]'(by omega) :=
        (Finset.mem_filter.mp hj).2
      have hlen_e : (w.eraseIdx i.val).length = n := by
        rw [List.length_eraseIdx]; split_ifs <;> omega
      rw [isChain_iff_adj_get]
      intro hall
      by_cases hilt : i.val < j.val
      · refine hall (j.val - 1) (by omega) ?_
        change (w.eraseIdx i.val)[j.val - 1]'(by omega) =
          (w.eraseIdx i.val)[j.val - 1 + 1]'(by omega)
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
        have hn1 : ¬ (j.val - 1 < i.val) := by omega
        have hn2 : ¬ (j.val - 1 + 1 < i.val) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        simpa [show j.val - 1 + 1 = j.val by omega,
          show j.val - 1 + 1 + 1 = j.val + 1 by omega] using hj_eq
      · have higt : j.val + 1 < i.val := by omega
        refine hall j.val (by omega) ?_
        change (w.eraseIdx i.val)[j.val]'(by omega) =
          (w.eraseIdx i.val)[j.val + 1]'(by omega)
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
        have hp1 : j.val < i.val := by omega
        simp only [hp1, higt, ↓reduceDIte]
        exact hj_eq
    by_cases hcard : 2 ≤ S.card
    · obtain ⟨j₁, hj₁, j₂, hj₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hall_zero (i : Fin (n + 1)) : buildingNumber t (w.eraseIdx i.val) = 0 := by
        apply buildingNumber_eq_zero_of_not_isChain t
        by_cases h1 : i.val ≠ j₁.val ∧ i.val ≠ j₁.val + 1
        · exact hnot_chain_erase j₁ hj₁ i h1.1 h1.2
        · by_cases h2 : i.val ≠ j₂.val ∧ i.val ≠ j₂.val + 1
          · exact hnot_chain_erase j₂ hj₂ i h2.1 h2.2
          · have hlen_e : (w.eraseIdx i.val).length = n := by
              rw [List.length_eraseIdx]; split_ifs <;> omega
            have hj₁_eq : w[j₁.val]'(by omega) = w[j₁.val + 1]'(by omega) :=
              (Finset.mem_filter.mp hj₁).2
            have hj₂_eq : w[j₂.val]'(by omega) = w[j₂.val + 1]'(by omega) :=
              (Finset.mem_filter.mp hj₂).2
            have hne_val : j₁.val ≠ j₂.val := fun h => hne12 (Fin.ext h)
            rw [isChain_iff_adj_get]
            intro hall
            by_cases hlt12 : j₁.val < j₂.val
            · have hi_eq1 : i.val = j₁.val + 1 := by omega
              have hj2_eq1 : j₂.val = j₁.val + 1 := by omega
              refine hall j₁.val (by omega) ?_
              change (w.eraseIdx i.val)[j₁.val]'(by omega) =
                (w.eraseIdx i.val)[j₁.val + 1]'(by omega)
              rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
              have hp : j₁.val < i.val := by omega
              have hn : ¬ (j₁.val + 1 < i.val) := by omega
              simp only [hp, hn, ↓reduceDIte]
              calc w[j₁.val]'(by omega)
                  = w[j₁.val + 1]'(by omega) := hj₁_eq
                _ = w[j₂.val]'(by omega) := by congr 1; omega
                _ = w[j₂.val + 1]'(by omega) := hj₂_eq
                _ = w[j₁.val + 1 + 1]'(by omega) := by congr 1; omega
            · have hi_eq2 : i.val = j₂.val + 1 := by omega
              have hj1_eq2 : j₁.val = j₂.val + 1 := by omega
              refine hall j₂.val (by omega) ?_
              change (w.eraseIdx i.val)[j₂.val]'(by omega) =
                (w.eraseIdx i.val)[j₂.val + 1]'(by omega)
              rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
              have hp : j₂.val < i.val := by omega
              have hn : ¬ (j₂.val + 1 < i.val) := by omega
              simp only [hp, hn, ↓reduceDIte]
              calc w[j₂.val]'(by omega)
                  = w[j₂.val + 1]'(by omega) := hj₂_eq
                _ = w[j₁.val]'(by omega) := by congr 1; omega
                _ = w[j₁.val + 1]'(by omega) := hj₁_eq
                _ = w[j₂.val + 1 + 1]'(by omega) := by congr 1; omega
      have hs1 : (∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall_zero i, mul_zero]
      have hs2 : (∑ j : Fin n,
          if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
            t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
          else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hz := hall_zero ⟨j.val + 1, by omega⟩
          dsimp only at hz
          split_ifs <;> simp [hz]
      rw [hs1, hs2, mul_zero, sub_self]
    · obtain ⟨j₀, hj₀S⟩ : ∃ j₀, S = {j₀} :=
        Finset.card_eq_one.mp (by have := hSne.card_pos; omega)
      have hj₀_mem : j₀ ∈ S := by rw [hj₀S]; exact Finset.mem_singleton_self j₀
      have hj₀_eq : w[j₀.val]'(by omega) = w[j₀.val + 1]'(by omega) :=
        (Finset.mem_filter.mp hj₀_mem).2
      have herase_eq : w.eraseIdx j₀.val = w.eraseIdx (j₀.val + 1) := by
        have hlen1 : (w.eraseIdx j₀.val).length = n := by
          rw [List.length_eraseIdx]; split_ifs <;> omega
        have hlen2 : (w.eraseIdx (j₀.val + 1)).length = n := by
          rw [List.length_eraseIdx]; split_ifs <;> omega
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro m hm1 hm2
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
        by_cases hm_lt : m < j₀.val
        · have hm_lt2 : m < j₀.val + 1 := by omega
          simp only [hm_lt, hm_lt2, ↓reduceDIte]
        · by_cases hm_eq : m = j₀.val
          · subst hm_eq
            have h1 : ¬ (j₀.val < j₀.val) := lt_irrefl _
            have h2 : j₀.val < j₀.val + 1 := Nat.lt_succ_self _
            simp only [h1, h2, ↓reduceDIte]
            exact hj₀_eq.symm
          · have hn2 : ¬ (m < j₀.val + 1) := by omega
            simp only [hm_lt, hn2, ↓reduceDIte]
      let i₁ : Fin (n + 1) := ⟨j₀.val, by omega⟩
      let i₂ : Fin (n + 1) := ⟨j₀.val + 1, by omega⟩
      have hi12 : i₁ ≠ i₂ := fun h => by
        have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
      have hs1 : (∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)) =
          (1 + t) * (t ^ (n - 1 - j₀.val) * buildingNumber t (w.eraseIdx (j₀.val + 1))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
            t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rcases Finset.mem_erase.mp hi with ⟨h2, hi'⟩
          rcases Finset.mem_erase.mp hi' with ⟨h1, _⟩
          have hv1 : i.val ≠ j₀.val := fun h => h1 (Fin.ext h)
          have hv2 : i.val ≠ j₀.val + 1 := fun h => h2 (Fin.ext h)
          rw [buildingNumber_eq_zero_of_not_isChain t (hnot_chain_erase j₀ hj₀_mem i hv1 hv2),
            mul_zero]
        rw [hrest, add_zero]
        dsimp only [i₁, i₂]
        rw [herase_eq, show n - j₀.val = (n - 1 - j₀.val) + 1 by omega,
          show n - (j₀.val + 1) = n - 1 - j₀.val by omega, pow_succ]
        ring
      have hs2 : (∑ j : Fin n,
          if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
            t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
          else 0) =
          t ^ (n - 1 - j₀.val) * buildingNumber t (w.eraseIdx (j₀.val + 1)) := by
        rw [Finset.sum_eq_single j₀]
        · split_ifs with h
          · rfl
          · exact absurd hj₀_eq h
        · intro j _ hjne
          have hneq : w.get ⟨j.val, by omega⟩ ≠ w.get ⟨j.val + 1, by omega⟩ := by
            intro heq
            apply hjne
            have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
            rw [hj₀S] at hmem
            exact Finset.mem_singleton.mp hmem
          split_ifs with h
          · exact absurd h hneq
          · rfl
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hs1, hs2, sub_self]

end BuildingRecurrence

end TruthMines.Results.CycleColoring
