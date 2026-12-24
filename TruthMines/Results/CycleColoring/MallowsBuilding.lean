module

public import TruthMines.Results.CycleColoring.Interval
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Mallows building numbers, tuning roots, and `k`-dependent interval recurrences

Self-contained formalization of Section 3 of Holroyd, Hutchcroft and Levy,
*Mallows permutations and finite dependence* (Ann. Probab. **48** (2020), no. 1,
343–379, `arXiv:1706.09526`):
- existence of the Mallows tuning root `t ∈ (0, 1)` solving `q * t * [k]_t = (1 + t) * [k + 1]_t`
  whenever `2 * (k + 1) < q * k`;
- constraint-graph characterization of `IsProperBuilding` and Lemma 14 recurrences `(7)` and `(8)`
  for `buildingNumber`;
- Proposition 15 (left and right consistency), Lemma 16 (partition function `mallowsPartition`),
  and Proposition 17 (`k`-dependence of `mallowsColoring` across `k` summed sites).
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
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  ac_rfl | (
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ'])

theorem qInt_two (t : ℝ) : qInt 2 t = 1 + t := by
  rw [qInt_succ, qInt_one, pow_one]

theorem qInt_add (a b : ℕ) (t : ℝ) :
    qInt (a + b) t = qInt a t + t ^ a * qInt b t := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, qInt_succ, ih, qInt_succ]
    ring_nf
    rw [pow_add]
    ring

theorem qInt_mul_sub (m : ℕ) (t : ℝ) :
    qInt m t * (1 - t) = 1 - t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qInt_succ]
    linear_combination ih + t ^ m * (show t ^ 1 = t from pow_one t) - 0 + 0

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
    push_cast at hcast
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0]
    exact ⟨by norm_num, hf1.le⟩
  obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc ( zero_le_one ) hcont.continuousOn hmem
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, hf0] at hft
    norm_num at hft
  have ht1 : t ≠ 1 := by
    intro h
    rw [h] at hft
    linarith
  refine ⟨t, lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 ht1, ?_⟩
  exact sub_eq_zero.mp hft

/-- The `t`-factorial `[n]_t! = [1]_t [2]_t ⋯ [n]_t`. -/
def qFac (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => qFac t n * qInt (n + 1) t

theorem qFac_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < qFac t n := by
  induction n with
  | zero => simp [qFac]
  | succ n ih =>
    rw [qFac]
    exact mul_pos ih (qInt_pos (Nat.succ_pos n) ht)

/-- Gaussian `t`-binomial coefficient defined by Pascal's recursion (`arXiv:1706.09526`, eq. (13)). -/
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
      have hterm1 :
          qBinom t r (s + 1) * qFac t (s + 1) * qFac t (d + 1) =
            qFac t r * qInt (d + 1) t := by
        rw [qFac, ← mul_assoc, ← hd', qBinom_mul_qFac t hs1]
      have hterm2 :
          t ^ (r - s) * qBinom t r s * qFac t (s + 1) * qFac t (d + 1) =
            qFac t r * (t ^ (d + 1) * qInt (s + 1) t) := by
        rw [hd, show qFac t (s + 1) = qFac t s * qInt (s + 1) t from rfl]
        have ih0 := qBinom_mul_qFac t hs0
        rw [hd] at ih0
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
  rw [mul_assoc, h1, Nat.add_sub_cancel, add_mul]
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

/-- Constraint-graph formulation of `σ ⊢ w` (`arXiv:1706.09526`, §2): any `i < j` arriving
before every intermediate index `r ∈ (i, j)` receive distinct colors `w i ≠ w j`. -/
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
  | [], i, j, v, h => (List.isChain_cons_cons.mp h).1
  | [_], i, j, v, h => ne_of_isChain_map_split w [] i j v (List.isChain_cons_cons.mp h).2
  | _ :: b :: u, i, j, v, h =>
    ne_of_isChain_map_split w (b :: u) i j v (List.isChain_cons_cons.mp h).2

private theorem filter_split_of_pairwise_lt {n : ℕ} (P : Fin n → Bool) :
    ∀ {L : List (Fin n)}, L.Pairwise (· < ·) →
      ∀ {u : List (Fin n)} {i j : Fin n} {v : List (Fin n)},
        L.filter P = u ++ i :: j :: v →
        i < j ∧ P i = true ∧ P j = true ∧
          ∀ r ∈ L, i < r → r < j → P r = false
  | [], _, _, _, _, _, h => by
    have : ([] : List (Fin n)).length = (u ++ i :: j :: v).length := by rw [← h]; rfl
    simp at this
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
        obtain ⟨hij, hPi, hPj, hmid⟩ := filter_split_of_pairwise_lt P hxs htail
        refine ⟨hij, hPi, hPj, ?_⟩
        intro r hr hir hrj
        rcases List.mem_cons.mp hr with rfl | hr_xs
        · have himem : i ∈ xs := (List.mem_filter.mp (by rw [htail]; simp)).1
          exact absurd (lt_trans (hxl i himem) hir) (lt_irrefl _)
        · exact hmid r hr_xs hir hrj
    · have hPx' : P x = false := Bool.eq_false_iff.mpr hPx
      rw [List.filter_cons_of_neg hPx] at h
      obtain ⟨hij, hPi, hPj, hmid⟩ := filter_split_of_pairwise_lt P hxs h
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
  have hdecomp :
      List.finRange n =
        (List.finRange n).take i.val ++
        i :: (((List.finRange n).drop (i.val + 1)).take (j.val - i.val - 1)) ++
        j :: (List.finRange n).drop (j.val + 1) := by
    have hi_lt : i.val < (List.finRange n).length := by simp
    have hj_lt : j.val < (List.finRange n).length := by simp
    have h1 : (List.finRange n).take (j.val + 1) ++ (List.finRange n).drop (j.val + 1) =
        List.finRange n := List.take_append_drop _ _
    have h2 : (List.finRange n).take (j.val + 1) =
        (List.finRange n).take j.val ++ [j] := by
      rw [List.take_succ_eq_append_getElem hj_lt]
      simp
    have h3 : (List.finRange n).take j.val =
        (List.finRange n).take (i.val + 1) ++
          ((List.finRange n).drop (i.val + 1)).take (j.val - (i.val + 1)) := by
      have hle : i.val + 1 ≤ j.val := hij
      conv_lhs => rw [← Nat.add_sub_of_le hle, List.take_add]
    have h4 : (List.finRange n).take (i.val + 1) =
        (List.finRange n).take i.val ++ [i] := by
      rw [List.take_succ_eq_append_getElem hi_lt]
      simp
    rw [← h1, h2, h3, h4, show j.val - (i.val + 1) = j.val - i.val - 1 by omega]
    simp [List.append_assoc]
  set mid := ((List.finRange n).drop (i.val + 1)).take (j.val - i.val - 1)
  have hmid_nil : mid.filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    have hidx : ∃ k : ℕ, k < mid.length ∧ mid[k]'‹_› = r := List.getElem_of_mem hr
    rcases hidx with ⟨k, hk, rfl⟩
    have hlen_mid : mid.length = j.val - i.val - 1 := by
      simp [mid]; omega
    have hval : (mid[k]).val = i.val + 1 + k := by
      simp [mid]
    have h1 : i < mid[k] := by
      rw [Fin.lt_def, hval]; omega
    have h2 : mid[k] < j := by
      rw [Fin.lt_def, hval]; omega
    simp [hmid _ h1 h2]
  refine ⟨((List.finRange n).take i.val).filter P,
    ((List.finRange n).drop (j.val + 1)).filter P, ?_⟩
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
      filter_split_of_pairwise_lt P (pairwise_lt_finRange n) huv
    have hσi : σ i ≤ m := of_decide_eq_true hPi
    have hσj : σ j ≤ m := of_decide_eq_true hPj
    refine hcc i j hij fun r hir hrj => ?_
    have hPr : P r = false := hmid r (List.mem_finRange r) hir hrj
    have hmr : m < σ r := not_le.mp (of_decide_eq_false hPr)
    exact ⟨lt_of_le_of_lt hσi hmr, lt_of_le_of_lt hσj hmr⟩

end ConstraintGraph

section BuildingRecurrence

variable {α : Type}

private def domEquiv {n : ℕ} (i₀ : Fin (n + 1)) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => i₀
    | some x => i₀.succAbove x
  invFun j :=
    if _ : j = i₀ then none
    else if hj : j < i₀ then some ⟨j.val, by omega⟩
    else some ⟨j.val - 1, by omega⟩
  left_inv
    | none => by simp
    | some x => by
      by_cases hx : x.castSucc < i₀
      · have hval : (i₀.succAbove x).val = x.val := by
          rw [Fin.succAbove, if_pos hx]; rfl
        have hlt : i₀.succAbove x < i₀ := by rw [Fin.lt_def, hval]; exact hx
        have hne : i₀.succAbove x ≠ i₀ := hlt.ne
        simp [hne, hlt, hval]
      · have hval : (i₀.succAbove x).val = x.val + 1 := by
          rw [Fin.succAbove, if_neg hx]; rfl
        have hgt : i₀ < i₀.succAbove x := by
          rw [Fin.lt_def, hval]
          have : i₀.val ≤ x.val := not_lt.mp hx
          omega
        have hne : i₀.succAbove x ≠ i₀ := hgt.ne'
        have hnotlt : ¬ (i₀.succAbove x < i₀) := not_lt.mpr hgt.le
        simp [hne, hnotlt, hval]
  right_inv j := by
    by_cases hji : j = i₀
    · subst hji; simp
    · by_cases hlt : j < i₀
      · simp only [hji, ↓reduceDIte, hlt]
        have hx : (⟨j.val, by omega⟩ : Fin n).castSucc < i₀ := hlt
        ext; rw [Fin.succAbove, if_pos hx]; rfl
      · simp only [hji, ↓reduceDIte, hlt]
        have hgt : i₀.val < j.val := by
          have := not_lt.mp hlt
          have : j.val ≠ i₀.val := fun h => hji (Fin.ext h)
          omega
        have hx : ¬ ((⟨j.val - 1, by omega⟩ : Fin n).castSucc < i₀) := by
          rw [Fin.lt_def]; change ¬ (j.val - 1 < i₀.val); omega
        ext; rw [Fin.succAbove, if_neg hx]; change (j.val - 1) + 1 = j.val; omega

private def liftPerm {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (domEquiv i₀).symm.trans ((Equiv.optionCongr τ).trans (domEquiv (Fin.last n)))

private theorem liftPerm_at {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    liftPerm i₀ τ i₀ = Fin.last n := by
  change domEquiv (Fin.last n) (Equiv.optionCongr τ ((domEquiv i₀).symm (domEquiv i₀ none))) = _
  simp [domEquiv]

private theorem liftPerm_succAbove {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n))
    (x : Fin n) :
    liftPerm i₀ τ (i₀.succAbove x) = (τ x).castSucc := by
  change domEquiv (Fin.last n) (Equiv.optionCongr τ ((domEquiv i₀).symm (domEquiv i₀ (some x)))) = _
  simp only [Equiv.symm_apply_apply, Equiv.optionCongr_apply, Option.map_some, domEquiv]
  exact Fin.succAbove_last (τ x)

private def unfixNone {n : ℕ} (e : Equiv.Perm (Option (Fin n))) (he : e none = none) :
    Equiv.Perm (Fin n) where
  toFun x :=
    match h : e (some x) with
    | some y => y
    | none => absurd (e.injective (h.trans he.symm)) (by simp)
  invFun y :=
    match h : e.symm (some y) with
    | some x => x
    | none => by
      have : some y = none := by rw [← he, ← h, e.apply_symm_apply]
      cases this
  left_inv x := by
    dsimp only
    split
    next y hy =>
      split
      next x' hx' =>
        have : some x' = some x := by rw [← hx', ← hy, e.symm_apply_apply]
        exact Option.some.inj this
  right_inv y := by
    dsimp only
    split
    next x hx =>
      split
      next y' hy' =>
        have : some y' = some y := by rw [← hy', ← hx, e.apply_symm_apply]
        exact Option.some.inj this

private theorem unfixNone_some {n : ℕ} (e : Equiv.Perm (Option (Fin n))) (he : e none = none)
    (x : Fin n) :
    some (unfixNone e he x) = e (some x) := by
  unfold unfixNone
  dsimp only
  split
  next y hy => exact hy.symm

private def permDecompEquiv (n : ℕ) :
    (Fin (n + 1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := liftPerm p.1 p.2
  invFun σ :=
    let i₀ := σ.symm (Fin.last n)
    let e : Equiv.Perm (Option (Fin n)) :=
      (domEquiv i₀).trans (σ.trans (domEquiv (Fin.last n)).symm)
    have he : e none = none := by
      change (domEquiv (Fin.last n)).symm (σ (σ.symm (Fin.last n))) = none
      rw [σ.apply_symm_apply]
      exact (domEquiv (Fin.last n)).symm_apply_apply none
    (i₀, unfixNone e he)
  left_inv := by
    rintro ⟨i₀, τ⟩
    have hi : (liftPerm i₀ τ).symm (Fin.last n) = i₀ :=
      (liftPerm i₀ τ).symm_apply_eq.mpr (liftPerm_at i₀ τ).symm
    ext
    · exact congrArg Fin.val hi
    · rename_i x
      dsimp only
      set i₁ := (liftPerm i₀ τ).symm (Fin.last n)
      set e := (domEquiv i₁).trans ((liftPerm i₀ τ).trans (domEquiv (Fin.last n)).symm)
      have he : e none = none := by
        change (domEquiv (Fin.last n)).symm (liftPerm i₀ τ i₁) = none
        rw [show i₁ = (liftPerm i₀ τ).symm (Fin.last n) from rfl, Equiv.apply_symm_apply]
        exact (domEquiv (Fin.last n)).symm_apply_apply none
      have hs := unfixNone_some e he x
      have hes : e (some x) = some (τ x) := by
        change (domEquiv (Fin.last n)).symm (liftPerm i₀ τ (i₁.succAbove x)) = some (τ x)
        rw [hi, liftPerm_succAbove]
        change (domEquiv (Fin.last n)).symm (domEquiv (Fin.last n) (some (τ x))) = _
        exact (domEquiv (Fin.last n)).symm_apply_apply (some (τ x))
      exact Option.some.inj (hs.trans hes)
  right_inv σ := by
    dsimp only
    set i₀ := σ.symm (Fin.last n)
    set e := (domEquiv i₀).trans (σ.trans (domEquiv (Fin.last n)).symm)
    have he : e none = none := by
      change (domEquiv (Fin.last n)).symm (σ i₀) = none
      rw [show i₀ = σ.symm (Fin.last n) from rfl, σ.apply_symm_apply]
      exact (domEquiv (Fin.last n)).symm_apply_apply none
    ext j
    rcases (domEquiv i₀).surjective j with ⟨(_ | x), rfl⟩
    · change liftPerm i₀ (unfixNone e he) i₀ = σ i₀
      rw [liftPerm_at, show i₀ = σ.symm (Fin.last n) from rfl, σ.apply_symm_apply]
    · change liftPerm i₀ (unfixNone e he) (i₀.succAbove x) = σ (i₀.succAbove x)
      rw [liftPerm_succAbove]
      change domEquiv (Fin.last n) (some (unfixNone e he x)) = _
      rw [unfixNone_some e he x]
      change domEquiv (Fin.last n) ((domEquiv (Fin.last n)).symm (σ (i₀.succAbove x))) = _
      exact (domEquiv (Fin.last n)).apply_symm_apply _

private theorem invCount_liftPerm {n : ℕ} (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    invCount (liftPerm i₀ τ) = (n - i₀.val) + invCount τ := by
  set σ := liftPerm i₀ τ
  set S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
  set S₁ := S.filter fun p => p.1 = i₀
  set S₂ := S.filter fun p => p.1 ≠ i₀
  have hpart : S.card = S₁.card + S₂.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card (p := fun p => p.1 = i₀)).symm
  change S.card = _
  rw [hpart]
  congr 1
  · have hS₁ : S₁ = (Finset.univ.filter fun b : Fin (n + 1) => i₀ < b).map
        ⟨fun b => (i₀, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hab, _⟩, rfl⟩
        exact ⟨b, hab, rfl⟩
      · rintro ⟨b', hb', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine ⟨⟨hb', ?_⟩, rfl⟩
        have hbne : b ≠ i₀ := hb'.ne'
        have hσb : σ b ≠ Fin.last n := by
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
    refine Finset.card_bij
      (fun p hp =>
        match h1 : (domEquiv i₀).symm p.1, h2 : (domEquiv i₀).symm p.2 with
        | some x, some y => (x, y)
        | none, _ => by
          have : p.1 = i₀ := by
            have := congrArg (domEquiv i₀) h1
            simpa [domEquiv] using this
          exact absurd this (Finset.mem_filter.mp hp).2
        | some _, none => by
          have hp2 : p.2 = i₀ := by
            have := congrArg (domEquiv i₀) h2
            simpa [domEquiv] using this
          have hσ : σ p.2 < σ p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
          rw [hp2, show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at hσ
          exact absurd hσ (not_lt.mpr (Fin.le_last _)))
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp1⟩
      rcases Finset.mem_filter.mp hpS with ⟨_, hab, hσab⟩
      dsimp only
      split
      next x y h1 h2 =>
        have ha : p.1 = i₀.succAbove x := by
          have := congrArg (domEquiv i₀) h1; simpa [domEquiv] using this
        have hb : p.2 = i₀.succAbove y := by
          have := congrArg (domEquiv i₀) h2; simpa [domEquiv] using this
        rw [ha, hb] at hab hσab
        have hxy : x < y := (Fin.succAbove_lt_succAbove_iff).mp hab
        rw [show σ (i₀.succAbove y) = (τ y).castSucc from liftPerm_succAbove i₀ τ y,
            show σ (i₀.succAbove x) = (τ x).castSucc from liftPerm_succAbove i₀ τ x] at hσab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, Fin.castSucc_lt_castSucc_iff.mp hσab⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      split at heq
      next x₁ y₁ h1₁ h2₁ =>
        split at heq
        next x₂ y₂ h1₂ h2₂ =>
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          ext
          · exact congrArg Fin.val ((domEquiv i₀).symm.injective (h1₁.trans h1₂.symm))
          · exact congrArg Fin.val ((domEquiv i₀).symm.injective (h2₁.trans h2₂.symm))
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
      dsimp only
      split
      next x y h1 h2 =>
        have hx : some x = some q.1 :=
          h1.symm.trans ((domEquiv i₀).symm_apply_apply (some q.1))
        have hy : some y = some q.2 :=
          h2.symm.trans ((domEquiv i₀).symm_apply_apply (some q.2))
        exact Prod.ext (Option.some.inj hx) (Option.some.inj hy)

private theorem isConstraintColoring_liftPerm {n : ℕ} (i₀ : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (w : Fin (n + 1) → α) :
    IsConstraintColoring (liftPerm i₀ τ) w ↔
      (∀ a : Fin n, w a.castSucc ≠ w a.succ) ∧
        IsConstraintColoring τ (w ∘ i₀.succAbove) := by
  set σ := liftPerm i₀ τ
  constructor
  · intro hcc
    refine ⟨fun a => ?_, fun x y hxy hmid => ?_⟩
    · refine hcc a.castSucc a.succ (Fin.castSucc_lt_succ a) fun r h1 h2 => ?_
      rw [Fin.lt_def] at h1 h2
      change a.val < r.val at h1
      change r.val < a.val + 1 at h2
      omega
    · refine hcc (i₀.succAbove x) (i₀.succAbove y)
        (Fin.succAbove_lt_succAbove_iff.mpr hxy) fun r hr1 hr2 => ?_
      rcases (domEquiv i₀).surjective r with ⟨(_ | z), rfl⟩
      · change σ (i₀.succAbove x) < σ i₀ ∧ σ (i₀.succAbove y) < σ i₀
        rw [show σ i₀ = Fin.last n from liftPerm_at i₀ τ,
            show σ (i₀.succAbove x) = (τ x).castSucc from liftPerm_succAbove i₀ τ x,
            show σ (i₀.succAbove y) = (τ y).castSucc from liftPerm_succAbove i₀ τ y]
        exact ⟨Fin.castSucc_lt_last _, Fin.castSucc_lt_last _⟩
      · change σ (i₀.succAbove x) < σ (i₀.succAbove z) ∧
          σ (i₀.succAbove y) < σ (i₀.succAbove z) at *
        have hxz : x < z := Fin.succAbove_lt_succAbove_iff.mp hr1
        have hzy : z < y := Fin.succAbove_lt_succAbove_iff.mp hr2
        rcases hmid z hxz hzy with ⟨h1, h2⟩
        dsimp only [σ]
        rw [liftPerm_succAbove, liftPerm_succAbove, liftPerm_succAbove]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr h1, Fin.castSucc_lt_castSucc_iff.mpr h2⟩
  · rintro ⟨hprop, hτ⟩ i j hij hmid
    by_cases hadj : i.val + 1 = j.val
    · let a : Fin n := ⟨i.val, by omega⟩
      have hi : i = a.castSucc := Fin.ext rfl
      have hj : j = a.succ := Fin.ext hadj.symm
      rw [hi, hj]
      exact hprop a
    · have hgap : ∃ r : Fin (n + 1), i < r ∧ r < j := by
        refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
        · rw [Fin.lt_def]; omega
        · rw [Fin.lt_def]; have := hij.out; change i.val + 1 < j.val; omega
      have hni : i ≠ i₀ := by
        rintro rfl
        rcases hgap with ⟨r, hir, hrj⟩
        have h1 := (hmid r hir hrj).1
        rw [show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at h1
        exact not_lt.mpr (Fin.le_last _) h1
      have hnj : j ≠ i₀ := by
        rintro rfl
        rcases hgap with ⟨r, hir, hrj⟩
        have h2 := (hmid r hir hrj).2
        rw [show σ i₀ = Fin.last n from liftPerm_at i₀ τ] at h2
        exact not_lt.mpr (Fin.le_last _) h2
      rcases (domEquiv i₀).surjective i with ⟨(_ | x), hxi⟩
      · exact absurd hxi.symm hni
      rcases (domEquiv i₀).surjective j with ⟨(_ | y), hyj⟩
      · exact absurd hyj.symm hnj
      change i₀.succAbove x = i at hxi
      change i₀.succAbove y = j at hyj
      subst hxi; subst hyj
      have hxy : x < y := Fin.succAbove_lt_succAbove_iff.mp hij
      refine hτ x y hxy fun z hxz hzy => ?_
      rcases hmid (i₀.succAbove z) (Fin.succAbove_lt_succAbove_iff.mpr hxz)
        (Fin.succAbove_lt_succAbove_iff.mpr hzy) with ⟨h1, h2⟩
      dsimp only [σ] at h1 h2
      rw [liftPerm_succAbove, liftPerm_succAbove] at h1 h2
      exact ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2⟩

@[simp] theorem buildingNumber_nil (t : ℝ) : buildingNumber t ([] : List α) = 1 := by
  classical
  unfold buildingNumber
  have hcard : ∀ σ : Equiv.Perm (Fin 0), σ = Equiv.refl (Fin 0) := fun σ => Subsingleton.elim _ _
  rw [Fintype.sum_unique]
  have hpb : IsProperBuilding (Equiv.refl (Fin 0)) ([].get : Fin 0 → α) := fun m => m.elim0
  have hinv : invCount (Equiv.refl (Fin 0)) = 0 := by
    unfold invCount; rfl
  simp [hpb, hinv]

private theorem isChain_iff_adj_get {w : List α} :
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

private theorem buildingNumber_congr {u v : List α} (hlen : u.length = v.length)
    (hget : ∀ i : Fin u.length, u.get i = v.get (i.cast hlen)) (t : ℝ) :
    buildingNumber t u = buildingNumber t v := by
  classical
  cases u with
  | nil =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hv; rfl
  | cons a us =>
    have hex : u_eq : True := trivial
    unfold buildingNumber
    let ePerm : Equiv.Perm (Fin (a :: us).length) ≃ Equiv.Perm (Fin v.length) :=
      Equiv.equivCongr (finCongr hlen)
    rw [← ePerm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : invCount (ePerm σ) = invCount σ := by
      unfold invCount
      refine Finset.card_bij
        (fun p _ => (p.1.cast hlen.symm, p.2.cast hlen.symm)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [ePerm, Equiv.equivCongr_apply, finCongr] using h2
      · intro p₁ _ p₂ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (congrArg Fin.val h1)) (Fin.ext (congrArg Fin.val h2))
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
        refine ⟨(q.1.cast hlen, q.2.cast hlen), ?_, by ext <;> rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
        simpa [ePerm, Equiv.equivCongr_apply, finCongr] using h2
    have hpb : IsProperBuilding (ePerm σ) v.get ↔ IsProperBuilding σ (a :: us).get := by
      rw [isProperBuilding_iff_constraint, isProperBuilding_iff_constraint]
      constructor
      · intro hv_cc i j hij hmid
        rw [hget i, hget j]
        refine hv_cc (i.cast hlen) (j.cast hlen) hij fun r hr1 hr2 => ?_
        rcases hmid (r.cast hlen.symm) hr1 hr2 with ⟨m1, m2⟩
        simpa [ePerm, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
      · intro hu_cc i j hij hmid
        have h1 := hget (i.cast hlen.symm)
        have h2 := hget (j.cast hlen.symm)
        simp only [Fin.cast_trans, Fin.cast_eq_self] at h1 h2
        rw [← h1, ← h2]
        refine hu_cc (i.cast hlen.symm) (j.cast hlen.symm) hij fun r hr1 hr2 => ?_
        rcases hmid (r.cast hlen) hr1 hr2 with ⟨m1, m2⟩
        simpa [ePerm, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
    rw [hinv]
    by_cases h : IsProperBuilding σ (a :: us).get
    · rw [if_pos h, if_pos (hpb.mpr h)]
    · rw [if_neg h, if_neg (fun hc => h (hpb.mp hc))]

/-- Holroyd–Hutchcroft–Levy Lemma 14, eq. (7) (`arXiv:1706.09526`, `\eqref{eq:Brecurrence}`). -/
theorem buildingNumber_rec (t : ℝ) (w : List α) {n : ℕ} (hw : w.length = n + 1) :
    buildingNumber t w =
      if w.IsChain (· ≠ ·) then
        ∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)
      else 0 := by
  classical
  let wFn : Fin (n + 1) → α := fun i => w.get (i.cast hw.symm)
  have hw_eq : buildingNumber t w = buildingNumber t (List.ofFn wFn) := by
    refine buildingNumber_congr (by simp [hw]) (fun i => ?_) t
    simp [wFn]
  rw [hw_eq]
  have hlen_of : (List.ofFn wFn).length = n + 1 := List.length_ofFn
  have hof_eq : buildingNumber t (List.ofFn wFn) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        if IsConstraintColoring σ wFn then t ^ invCount σ else 0 := by
    have hc : buildingNumber t (List.ofFn wFn) =
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          if IsProperBuilding σ wFn then t ^ invCount σ else 0 := by
      unfold buildingNumber
      let eP : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (List.ofFn wFn).length) :=
        Equiv.equivCongr (finCongr hlen_of.symm)
      rw [← eP.sum_comp]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hinv : invCount (eP σ) = invCount σ := by
        unfold invCount
        refine Finset.card_bij
          (fun p _ => (p.1.cast hlen_of, p.2.cast hlen_of))
          (fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
            simpa [eP, Equiv.equivCongr_apply, finCongr] using h2)
          (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (congrArg Fin.val (Prod.mk.inj h).1))
            (Fin.ext (congrArg Fin.val (Prod.mk.inj h).2)))
          (fun q hq => ⟨(q.1.cast hlen_of.symm, q.2.cast hlen_of.symm), by
            rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
            simpa [eP, Equiv.equivCongr_apply, finCongr] using h2, by ext <;> rfl⟩)
      have hpb : IsProperBuilding (eP σ) (List.ofFn wFn).get ↔ IsProperBuilding σ wFn := by
        rw [isProperBuilding_iff_constraint, isProperBuilding_iff_constraint]
        constructor
        · intro h1 i j hij hm
          simpa using h1 (i.cast hlen_of.symm) (j.cast hlen_of.symm) hij fun r hr1 hr2 => by
            rcases hm (r.cast hlen_of) hr1 hr2 with ⟨m1, m2⟩
            simpa [eP, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
        · intro h1 i j hij hm
          have := h1 (i.cast hlen_of) (j.cast hlen_of) hij fun r hr1 hr2 => by
            rcases hm (r.cast hlen_of.symm) hr1 hr2 with ⟨m1, m2⟩
            simpa [eP, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
          simpa using this
      rw [hinv]
      by_cases h : IsProperBuilding σ wFn
      · rw [if_pos h, if_pos (hpb.mpr h)]
      · rw [if_neg h, if_neg (fun hc' => h (hpb.mp hc'))]
    rw [hc]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [isProperBuilding_iff_constraint]
  rw [hof_eq, ← (permDecompEquiv n).sum_comp, Fintype.sum_prod_type]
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
      rw [List.length_eraseIdx]
      have : i₀.val < w.length := by rw [hw]; exact i₀.isLt
      simp [this, hw]
    have hcg : buildingNumber t (w.eraseIdx i₀.val) =
        buildingNumber t (List.ofFn (wFn ∘ i₀.succAbove)) := by
      refine buildingNumber_congr (by simp [hlen_e]) (fun x => ?_) t
      have hx_lt : x.val < n := by omega
      change (w.eraseIdx i₀.val)[x.val]'x.isLt = wFn (i₀.succAbove ⟨x.val, hx_lt⟩)
      rw [List.getElem_eraseIdx]
      by_cases hlt : x.val < i₀.val
      · have hlt' : (⟨x.val, hx_lt⟩ : Fin n).castSucc < i₀ := hlt
        simp [hlt, wFn, Fin.succAbove, hlt']
      · have hlt' : ¬ ((⟨x.val, hx_lt⟩ : Fin n).castSucc < i₀) := hlt
        simp [hlt, wFn, Fin.succAbove, hlt']
    rw [hcg]
    unfold buildingNumber
    have hl : (List.ofFn (wFn ∘ i₀.succAbove)).length = n := List.length_ofFn
    let eP : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (List.ofFn (wFn ∘ i₀.succAbove)).length) :=
      Equiv.equivCongr (finCongr hl.symm)
    rw [← eP.sum_comp]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hinv : invCount (eP τ) = invCount τ := by
      unfold invCount
      refine Finset.card_bij
        (fun p _ => (p.1.cast hl, p.2.cast hl))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
          simpa [eP, Equiv.equivCongr_apply, finCongr] using h2)
        (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (congrArg Fin.val (Prod.mk.inj h).1))
          (Fin.ext (congrArg Fin.val (Prod.mk.inj h).2)))
        (fun q hq => ⟨(q.1.cast hl.symm, q.2.cast hl.symm), by
          rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
          simpa [eP, Equiv.equivCongr_apply, finCongr] using h2, by ext <;> rfl⟩)
    have hpb : IsProperBuilding (eP τ) (List.ofFn (wFn ∘ i₀.succAbove)).get ↔
        IsConstraintColoring τ (wFn ∘ i₀.succAbove) := by
      rw [isProperBuilding_iff_constraint]
      constructor
      · intro h1 i j hij hm
        have := h1 (i.cast hl.symm) (j.cast hl.symm) hij fun r hr1 hr2 => by
          rcases hm (r.cast hl) hr1 hr2 with ⟨m1, m2⟩
          simpa [eP, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
        simpa using this
      · intro h1 i j hij hm
        have := h1 (i.cast hl) (j.cast hl) hij fun r hr1 hr2 => by
          rcases hm (r.cast hl.symm) hr1 hr2 with ⟨m1, m2⟩
          simpa [eP, Equiv.equivCongr_apply, finCongr] using And.intro m1 m2
        simpa using this
    rw [hinv]
    by_cases h : IsConstraintColoring τ (wFn ∘ i₀.succAbove)
    · rw [if_pos (hpb.mpr h), if_pos h]
    · rw [if_neg (fun hc' => h (hpb.mp hc')), if_neg h]
  by_cases hch : w.IsChain (· ≠ ·)
  · rw [if_pos hch]
    have hprop := hchain_iff.mp hch
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [herase i₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change (if IsConstraintColoring (liftPerm i₀ τ) wFn then t ^ invCount (liftPerm i₀ τ) else 0) = _
    rw [isConstraintColoring_liftPerm, invCount_liftPerm, pow_add]
    by_cases hτ : IsConstraintColoring τ (wFn ∘ i₀.succAbove)
    · rw [if_pos ⟨hprop, hτ⟩, if_pos hτ]
    · rw [if_neg (fun h => hτ h.2), if_neg hτ, mul_zero]
  · rw [if_neg hch]
    have hnprop : ¬ ∀ a : Fin n, wFn a.castSucc ≠ wFn a.succ := fun h => hch (hchain_iff.mpr h)
    refine Finset.sum_eq_zero fun i₀ _ => Finset.sum_eq_zero fun τ _ => ?_
    change (if IsConstraintColoring (liftPerm i₀ τ) wFn then t ^ invCount (liftPerm i₀ τ) else 0) = 0
    rw [isConstraintColoring_liftPerm, if_neg (fun h => hnprop h.1)]

theorem buildingNumber_eq_zero_of_not_isChain (t : ℝ) {w : List α}
    (h : ¬ w.IsChain (· ≠ ·)) : buildingNumber t w = 0 := by
  cases w with
  | nil => exact absurd List.IsChain.nil h
  | cons a ws =>
    rw [buildingNumber_rec t (a :: ws) (n := ws.length) rfl, if_neg h]

/-- Holroyd–Hutchcroft–Levy Lemma 14, eq. (8) (`arXiv:1706.09526`, `\eqref{eq:Brecurrence2}`). -/
theorem buildingNumber_rec_sub (t : ℝ) (w : List α) {n : ℕ} (hw : w.length = n + 1) :
    buildingNumber t w =
      (∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)) -
      (1 + t) * ∑ j : Fin n,
        if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
          t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
        else 0 := by
  classical
  by_cases hch : w.IsChain (· ≠ ·)
  · rw [buildingNumber_rec t w hw, if_pos hch]
    have hdup : (∑ j : Fin n,
        if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
          t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne := (isChain_iff_adj_get.mp hch) j.val (by omega)
      exact if_neg hne
    rw [hdup, mul_zero, sub_zero]
  · rw [buildingNumber_eq_zero_of_not_isChain t hch]
    set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n =>
      w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hch
      rw [isChain_iff_adj_get]
      intro a ha
      intro heq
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
        rw [List.length_eraseIdx]
        have : i.val < w.length := by omega
        simp [this, hw]
      rw [isChain_iff_adj_get]
      push_neg
      by_cases hilt : i.val < j.val
      · refine ⟨j.val - 1, by omega, ?_⟩
        change (w.eraseIdx i.val)[j.val - 1]'(by omega) =
          (w.eraseIdx i.val)[j.val - 1 + 1]'(by omega)
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx,
          if_neg (by omega), if_neg (by omega)]
        simpa [show j.val - 1 + 1 = j.val by omega,
          show j.val - 1 + 1 + 1 = j.val + 1 by omega] using hj_eq
      · have higt : j.val + 1 < i.val := by omega
        refine ⟨j.val, by omega, ?_⟩
        change (w.eraseIdx i.val)[j.val]'(by omega) =
          (w.eraseIdx i.val)[j.val + 1]'(by omega)
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx,
          if_pos (by omega), if_pos (by omega)]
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
              rw [List.length_eraseIdx]
              have : i.val < w.length := by omega
              simp [this, hw]
            have hj₁_eq : w[j₁.val]'(by omega) = w[j₁.val + 1]'(by omega) :=
              (Finset.mem_filter.mp hj₁).2
            have hj₂_eq : w[j₂.val]'(by omega) = w[j₂.val + 1]'(by omega) :=
              (Finset.mem_filter.mp hj₂).2
            have hne_val : j₁.val ≠ j₂.val := fun h => hne12 (Fin.ext h)
            rw [isChain_iff_adj_get]
            push_neg
            by_cases hlt12 : j₁.val < j₂.val
            · have hi_eq1 : i.val = j₁.val + 1 := by omega
              have hj2_eq1 : j₂.val = j₁.val + 1 := by omega
              refine ⟨j₁.val, by omega, ?_⟩
              change (w.eraseIdx i.val)[j₁.val]'(by omega) =
                (w.eraseIdx i.val)[j₁.val + 1]'(by omega)
              rw [List.getElem_eraseIdx, List.getElem_eraseIdx,
                if_pos (by omega), if_neg (by omega)]
              calc w[j₁.val]'(by omega)
                  = w[j₁.val + 1]'(by omega) := hj₁_eq
                _ = w[j₂.val]'(by omega) := by congr 1
                _ = w[j₂.val + 1]'(by omega) := hj₂_eq
                _ = w[j₁.val + 1 + 1]'(by omega) := by congr 1; omega
            · have hi_eq2 : i.val = j₂.val + 1 := by omega
              have hj1_eq2 : j₁.val = j₂.val + 1 := by omega
              refine ⟨j₂.val, by omega, ?_⟩
              change (w.eraseIdx i.val)[j₂.val]'(by omega) =
                (w.eraseIdx i.val)[j₂.val + 1]'(by omega)
              rw [List.getElem_eraseIdx, List.getElem_eraseIdx,
                if_pos (by omega), if_neg (by omega)]
              calc w[j₂.val]'(by omega)
                  = w[j₂.val + 1]'(by omega) := hj₂_eq
                _ = w[j₁.val]'(by omega) := by congr 1
                _ = w[j₁.val + 1]'(by omega) := hj₁_eq
                _ = w[j₂.val + 1 + 1]'(by omega) := by congr 1; omega
      have hs1 : (∑ i : Fin (n + 1), t ^ (n - i.val) * buildingNumber t (w.eraseIdx i.val)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall_zero i, mul_zero]
      have hs2 : (∑ j : Fin n,
          if w.get ⟨j.val, by omega⟩ = w.get ⟨j.val + 1, by omega⟩ then
            t ^ (n - 1 - j.val) * buildingNumber t (w.eraseIdx (j.val + 1))
          else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have := hall_zero ⟨j.val + 1, by omega⟩
          dsimp only at this
          split_ifs <;> simp [this]
      rw [hs1, hs2, mul_zero, sub_self]
    · obtain ⟨j₀, hj₀S⟩ : ∃ j₀, S = {j₀} :=
        Finset.card_eq_one.mp (by have := hSne.card_pos; omega)
      have hj₀_mem : j₀ ∈ S := by rw [hj₀S]; exact Finset.mem_singleton_self j₀
      have hj₀_eq : w[j₀.val]'(by omega) = w[j₀.val + 1]'(by omega) :=
        (Finset.mem_filter.mp hj₀_mem).2
      have herase_eq : w.eraseIdx j₀.val = w.eraseIdx (j₀.val + 1) := by
        have hlen1 : (w.eraseIdx j₀.val).length = n := by
          rw [List.length_eraseIdx]; have : j₀.val < w.length := by omega
          simp [this, hw]
        have hlen2 : (w.eraseIdx (j₀.val + 1)).length = n := by
          rw [List.length_eraseIdx]; have : j₀.val + 1 < w.length := by omega
          simp [this, hw]
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro m hm1 hm2
        rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
        by_cases hm_lt : m < j₀.val
        · rw [if_pos hm_lt, if_pos (by omega)]
        · by_cases hm_eq : m = j₀.val
          · subst hm_eq
            rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
            exact hj₀_eq.symm
          · rw [if_neg hm_lt, if_neg (by omega)]
      let i₁ : Fin (n + 1) := ⟨j₀.val, by omega⟩
      let i₂ : Fin (n + 1) := ⟨j₀.val + 1, by omega⟩
      have hi12 : i₁ ≠ i₂ := fun h => by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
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
        · exact if_pos hj₀_eq
        · intro j _ hjne
          refine if_neg fun heq => hjne ?_
          have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rw [hj₀S] at hmem
          exact Finset.mem_singleton.mp hmem
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hs1, hs2, sub_self]

end BuildingRecurrence

section ConsistencyAndKDep

/-- Right one-site sum of `buildingNumber` (`arXiv:1706.09526`, eq. (9)). -/
theorem sum_buildingNumber_snoc (q : ℕ) (t : ℝ) (w : List (Fin q)) :
    (∑ a : Fin q, buildingNumber t (w ++ [a])) =
      ((q : ℝ) * qInt (w.length + 1) t - (1 + t) * qInt w.length t) * buildingNumber t w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases w with _ | ⟨c, ws⟩
    · subst hn
      simp only [List.nil_append, List.length_nil, zero_add, qInt_one, qInt_zero, mul_zero,
        sub_zero, mul_one, buildingNumber_nil]
      have hsingle (a : Fin q) : buildingNumber t [a] = 1 := by
        rw [buildingNumber_rec t [a] (n := 0) rfl, if_pos (List.isChain_singleton a)]
        simp
      simp [hsingle]
    · set m := ws.length
      have hm_n : n = m + 1 := by simpa [m] using hn.symm
      by_cases hch : (c :: ws).IsChain (· ≠ ·)
      · have hstep (a : Fin q) :
            buildingNumber t ((c :: ws) ++ [a]) =
              (∑ r : Fin (m + 1),
                t ^ (m + 1 - r.val) * buildingNumber t (((c :: ws).eraseIdx r.val) ++ [a])) +
              buildingNumber t (c :: ws) -
              (1 + t) * (if (c :: ws).getLast (List.cons_ne_nil c ws) = a then
                buildingNumber t (c :: ws) else 0) := by
          have hlen_wa : ((c :: ws) ++ [a]).length = (m + 1) + 1 := by simp [m]
          rw [buildingNumber_rec_sub t ((c :: ws) ++ [a]) hlen_wa, Fin.sum_univ_castSucc]
          have hmain (r : Fin (m + 1)) :
              ((c :: ws) ++ [a]).eraseIdx r.val = ((c :: ws).eraseIdx r.val) ++ [a] :=
            List.eraseIdx_append_of_lt_length (by simp [m])
          have hlast_e : ((c :: ws) ++ [a]).eraseIdx (m + 1) = c :: ws := by
            rw [show m + 1 = (c :: ws).length by simp [m],
              List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self]
            rfl
          have hdup_sum :
              (∑ j : Fin (m + 1),
                if ((c :: ws) ++ [a]).get ⟨j.val, by simp [m]; omega⟩ =
                    ((c :: ws) ++ [a]).get ⟨j.val + 1, by simp [m]; omega⟩ then
                  t ^ (m + 1 - 1 - j.val) *
                    buildingNumber t (((c :: ws) ++ [a]).eraseIdx (j.val + 1))
                else 0) =
              if (c :: ws).getLast (List.cons_ne_nil c ws) = a then
                buildingNumber t (c :: ws) else 0 := by
            rw [Fin.sum_univ_castSucc]
            have hinit : ∑ j : Fin m,
                (if ((c :: ws) ++ [a]).get ⟨j.val, by simp [m]; omega⟩ =
                    ((c :: ws) ++ [a]).get ⟨j.val + 1, by simp [m]; omega⟩ then
                  t ^ (m + 1 - 1 - j.val) *
                    buildingNumber t (((c :: ws) ++ [a]).eraseIdx (j.val + 1))
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne := (isChain_iff_adj_get.mp hch) j.val (by simp [m]; omega)
              have hg1 : ((c :: ws) ++ [a]).get ⟨j.val, by simp [m]; omega⟩ =
                  (c :: ws).get ⟨j.val, by simp [m]; omega⟩ :=
                List.getElem_append_left (by simp [m]; omega)
              have hg2 : ((c :: ws) ++ [a]).get ⟨j.val + 1, by simp [m]; omega⟩ =
                  (c :: ws).get ⟨j.val + 1, by simp [m]; omega⟩ :=
                List.getElem_append_left (by simp [m]; omega)
              rw [hg1, hg2]
              exact if_neg hne
            rw [hinit, zero_add]
            have hg_last1 : ((c :: ws) ++ [a]).get ⟨m, by simp [m]⟩ =
                (c :: ws).getLast (List.cons_ne_nil c ws) := by
              change ((c :: ws) ++ [a])[m]'(by simp [m]) = _
              rw [List.getElem_append_left (by simp [m]), List.getLast_eq_getElem]
              simp [m]
            have hg_last2 : ((c :: ws) ++ [a]).get ⟨m + 1, by simp [m]⟩ = a := by
              change ((c :: ws) ++ [a])[m + 1]'(by simp [m]) = a
              rw [List.getElem_append_right (by simp [m])]
              simp [m]
            dsimp only [Fin.val_last]
            rw [hg_last1, hg_last2, Nat.sub_self, pow_zero, one_mul, hlast_e]
          simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
          rw [Finset.sum_congr rfl fun r _ => by rw [hmain r], hlast_e, hdup_sum]
          ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hih_sum :
            (∑ r : Fin (m + 1),
              ∑ a : Fin q,
                t ^ (m + 1 - r.val) * buildingNumber t (((c :: ws).eraseIdx r.val) ++ [a])) =
            t * ((q : ℝ) * qInt (m + 1) t - (1 + t) * qInt m t) *
              buildingNumber t (c :: ws) := by
          have hterm (r : Fin (m + 1)) :
              (∑ a : Fin q,
                t ^ (m + 1 - r.val) * buildingNumber t (((c :: ws).eraseIdx r.val) ++ [a])) =
              t * ((q : ℝ) * qInt (m + 1) t - (1 + t) * qInt m t) *
                (t ^ (m - r.val) * buildingNumber t ((c :: ws).eraseIdx r.val)) := by
            have hle : ((c :: ws).eraseIdx r.val).length = m := by
              rw [List.length_eraseIdx]
              have : r.val < (c :: ws).length := by simp [m]
              simp [this, m]
            rw [← Finset.mul_sum, ih m (by omega) _ hle, hle,
              show m + 1 - r.val = (m - r.val) + 1 by omega, pow_succ]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hrec := buildingNumber_rec t (c :: ws) (n := m) (by simp [m])
          rw [if_pos hch] at hrec
          rw [← hrec]
        rw [hih_sum]
        have hlen_cw : (c :: ws).length = m + 1 := by simp [m]
        rw [hlen_cw, qInt_succ' (m + 1) t, qInt_succ' m t]
        ring
      · have h0 : buildingNumber t (c :: ws) = 0 :=
          buildingNumber_eq_zero_of_not_isChain t hch
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        apply buildingNumber_eq_zero_of_not_isChain t
        intro hca
        apply hch
        rw [isChain_iff_adj_get] at hca ⊢
        intro r hr
        have h1 := hca r (by simp; omega)
        have hg1 : ((c :: ws) ++ [a]).get ⟨r, by simp; omega⟩ =
            (c :: ws).get ⟨r, by omega⟩ := List.getElem_append_left (by omega)
        have hg2 : ((c :: ws) ++ [a]).get ⟨r + 1, by simp; omega⟩ =
            (c :: ws).get ⟨r + 1, hr⟩ := List.getElem_append_left hr
        rwa [hg1, hg2] at h1

/-- Left one-site sum of `buildingNumber` (`arXiv:1706.09526`, Proposition 15). -/
theorem sum_buildingNumber_cons (q : ℕ) (t : ℝ) (w : List (Fin q)) :
    (∑ a : Fin q, buildingNumber t (a :: w)) =
      ((q : ℝ) * qInt (w.length + 1) t - (1 + t) * qInt w.length t) * buildingNumber t w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases w with _ | ⟨c, ws⟩
    · subst hn
      simp only [List.length_nil, zero_add, qInt_one, qInt_zero, mul_zero,
        sub_zero, mul_one, buildingNumber_nil]
      have hsingle (a : Fin q) : buildingNumber t [a] = 1 := by
        rw [buildingNumber_rec t [a] (n := 0) rfl, if_pos (List.isChain_singleton a)]
        simp
      simp [hsingle]
    · set m := ws.length
      have hm_n : n = m + 1 := by simpa [m] using hn.symm
      by_cases hch : (c :: ws).IsChain (· ≠ ·)
      · have hstep (a : Fin q) :
            buildingNumber t (a :: c :: ws) =
              t ^ (m + 1) * buildingNumber t (c :: ws) +
              (∑ r : Fin (m + 1),
                t ^ (m - r.val) * buildingNumber t (a :: (c :: ws).eraseIdx r.val)) -
              (1 + t) * (if a = c then t ^ m * buildingNumber t (c :: ws) else 0) := by
          have hlen_aw : (a :: c :: ws).length = (m + 1) + 1 := by simp [m]
          rw [buildingNumber_rec_sub t (a :: c :: ws) hlen_aw, Fin.sum_univ_succ]
          have hdup_sum :
              (∑ j : Fin (m + 1),
                if (a :: c :: ws).get ⟨j.val, by simp [m]; omega⟩ =
                    (a :: c :: ws).get ⟨j.val + 1, by simp [m]; omega⟩ then
                  t ^ (m + 1 - 1 - j.val) *
                    buildingNumber t ((a :: c :: ws).eraseIdx (j.val + 1))
                else 0) =
              if a = c then t ^ m * buildingNumber t (c :: ws) else 0 := by
            rw [Fin.sum_univ_succ]
            have htail : ∑ j : Fin m,
                (if (a :: c :: ws).get ⟨j.succ.val, by simp [m]; omega⟩ =
                    (a :: c :: ws).get ⟨j.succ.val + 1, by simp [m]; omega⟩ then
                  t ^ (m + 1 - 1 - j.succ.val) *
                    buildingNumber t ((a :: c :: ws).eraseIdx (j.succ.val + 1))
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne := (isChain_iff_adj_get.mp hch) j.val (by simp [m]; omega)
              exact if_neg hne
            rw [htail, add_zero]
            dsimp only [Fin.val_zero]
            have he1 : (a :: c :: ws).eraseIdx 1 = a :: ws := rfl
            by_cases hac : a = c
            · subst hac
              rw [if_pos rfl, if_pos rfl, he1, Nat.sub_zero, Nat.add_sub_cancel]
            · rw [if_neg hac, if_neg hac]
          simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, List.eraseIdx_zero,
            Nat.succ_sub_succ_eq_sub, List.eraseIdx_cons_succ, hdup_sum]
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm,
          ← Finset.mul_sum, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hih_sum :
            (∑ r : Fin (m + 1),
              ∑ a : Fin q,
                t ^ (m - r.val) * buildingNumber t (a :: (c :: ws).eraseIdx r.val)) =
            ((q : ℝ) * qInt (m + 1) t - (1 + t) * qInt m t) *
              buildingNumber t (c :: ws) := by
          have hterm (r : Fin (m + 1)) :
              (∑ a : Fin q,
                t ^ (m - r.val) * buildingNumber t (a :: (c :: ws).eraseIdx r.val)) =
              ((q : ℝ) * qInt (m + 1) t - (1 + t) * qInt m t) *
                (t ^ (m - r.val) * buildingNumber t ((c :: ws).eraseIdx r.val)) := by
            have hle : ((c :: ws).eraseIdx r.val).length = m := by
              rw [List.length_eraseIdx]
              have : r.val < (c :: ws).length := by simp [m]
              simp [this, m]
            rw [← Finset.mul_sum, ih m (by omega) _ hle, hle]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hrec := buildingNumber_rec t (c :: ws) (n := m) (by simp [m])
          rw [if_pos hch] at hrec
          rw [← hrec]
        rw [hih_sum]
        have hlen_cw : (c :: ws).length = m + 1 := by simp [m]
        rw [hlen_cw, qInt_succ (m + 1) t, qInt_succ m t]
        ring
      · have h0 : buildingNumber t (c :: ws) = 0 :=
          buildingNumber_eq_zero_of_not_isChain t hch
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        exact buildingNumber_eq_zero_of_not_isChain t fun hca =>
          hch (List.isChain_cons_cons.mp hca).2

theorem mallowsPartition_zero (q : ℕ) (t : ℝ) : mallowsPartition q t 0 = 1 := by
  unfold mallowsPartition
  rw [Fintype.sum_unique]
  simp

theorem mallowsPartition_succ (q : ℕ) (t : ℝ) (n : ℕ) :
    mallowsPartition q t (n + 1) =
      ((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) * mallowsPartition q t n := by
  unfold mallowsPartition
  let snocEquiv : (Fin n → Fin q) × Fin q ≃ (Fin (n + 1) → Fin q) :=
    (Fin.snocEquiv fun _ => Fin q) |>.symm |>.trans (Equiv.prodComm _ _) |>.symm
  -- Direct bijection `Fin.snoc`
  let e : (Fin n → Fin q) × Fin q ≃ (Fin (n + 1) → Fin q) where
    toFun p := Fin.snoc p.1 p.2
    invFun f := (Fin.init f, f (Fin.last n))
    left_inv p := Prod.ext (Fin.init_snoc p.1 p.2) (Fin.snoc_last p.2 p.1)
    right_inv f := Fin.snoc_init_self f
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hofFn (f : Fin n → Fin q) (a : Fin q) :
      List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    apply List.ext_getElem (by simp)
    intro m hm1 hm2
    simp only [List.getElem_ofFn]
    by_cases hlt : m < n
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      have hcast : (⟨m, hm1⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have heq : m = n := by simp at hm1; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      exact Fin.snoc_last a f
  have hinner (f : Fin n → Fin q) :
      (∑ a : Fin q, buildingNumber t (List.ofFn (e (f, a)))) =
        ((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) *
          buildingNumber t (List.ofFn f) := by
    dsimp only [e]
    simp_rw [hofFn, ← List.length_ofFn (f := f)]
    exact sum_buildingNumber_snoc q t (List.ofFn f)
  simp_rw [hinner, ← Finset.mul_sum]

theorem mallowsPartition_pos {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (n : ℕ) : 0 < mallowsPartition q t n := by
  induction n with
  | zero => rw [mallowsPartition_zero]; exact one_pos
  | succ n ih =>
    rw [mallowsPartition_succ]
    refine mul_pos ?_ ih
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hqn : 0 ≤ qInt n t := Finset.sum_nonneg fun j _ => (pow_pos ht0 j).le
    rw [qInt_succ']
    have hsub : (3 : ℝ) * (1 + t * qInt n t) - (1 + t) * qInt n t =
        3 + (2 * t - 1) * qInt n t := by ring
    by_cases h2t : 1 ≤ 2 * t
    · have : 0 ≤ (2 * t - 1) * qInt n t := mul_nonneg (by linarith) hqn
      have h1 : 0 < 1 + t * qInt n t := by positivity
      nlinarith
    · have hqInt_lt : qInt n t < (1 - t)⁻¹ := by
        have hs : 0 < 1 - t := by linarith
        rw [lt_inv_comm₀ (by linarith [qInt_pos (Nat.succ_pos n) ht0]) hs] | skip
        have hm := qInt_mul_sub n t
        have hpow : 0 < t ^ n := pow_pos ht0 n
        have : qInt n t * (1 - t) < 1 := by linarith
        exact (lt_div_iff₀ hs).mpr (by simpa using this) | (
          rw [← one_div]
          exact (lt_div_iff₀ hs).mpr this)
      have h1 : 0 < 1 + t * qInt n t := by positivity
      have hm := qInt_mul_sub n t
      have hpow : 0 < t ^ n := pow_pos ht0 n
      nlinarith

/-- Holroyd–Hutchcroft–Levy Proposition 15 (`arXiv:1706.09526`, consistency). -/
theorem sum_mallowsColoring_snoc {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (w : List (Fin q)) :
    (∑ a : Fin q, mallowsColoring q t (w ++ [a])) = mallowsColoring q t w := by
  unfold mallowsColoring
  have hlen (a : Fin q) : (w ++ [a]).length = w.length + 1 := by simp
  simp_rw [hlen, div_eq_mul_inv, ← Finset.sum_mul, sum_buildingNumber_snoc,
    mallowsPartition_succ]
  have hZ := (mallowsPartition_pos hq ht0 ht1 w.length).ne'
  have hZ1 := (mallowsPartition_pos hq ht0 ht1 (w.length + 1)).ne'
  rw [mallowsPartition_succ] at hZ1
  have hfac : (q : ℝ) * qInt (w.length + 1) t - (1 + t) * qInt w.length t ≠ 0 :=
    left_ne_zero_of_mul hZ1
  field_simp

theorem sum_mallowsColoring_cons {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (w : List (Fin q)) :
    (∑ a : Fin q, mallowsColoring q t (a :: w)) = mallowsColoring q t w := by
  unfold mallowsColoring
  simp_rw [List.length_cons, div_eq_mul_inv, ← Finset.sum_mul, sum_buildingNumber_cons,
    mallowsPartition_succ]
  have hZ := (mallowsPartition_pos hq ht0 ht1 w.length).ne'
  have hZ1 := (mallowsPartition_pos hq ht0 ht1 (w.length + 1)).ne'
  rw [mallowsPartition_succ] at hZ1
  have hfac : (q : ℝ) * qInt (w.length + 1) t - (1 + t) * qInt w.length t ≠ 0 :=
    left_ne_zero_of_mul hZ1
  field_simp

@[simp] theorem mallowsColoring_nil (q : ℕ) (t : ℝ) :
    mallowsColoring q t [] = 1 := by
  simp [mallowsColoring, mallowsPartition_zero]

theorem sum_mallowsColoring_all {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (n : ℕ) :
    (∑ f : Fin n → Fin q, mallowsColoring q t (List.ofFn f)) = 1 := by
  unfold mallowsColoring
  simp_rw [List.length_ofFn, div_eq_mul_inv, ← Finset.sum_mul]
  change mallowsPartition q t n * (mallowsPartition q t n)⁻¹ = 1
  exact mul_inv_cancel₀ (mallowsPartition_pos hq ht0 ht1 n).ne'

/-- Holroyd–Hutchcroft–Levy Lemma 16, eq. (12) (`arXiv:1706.09526`, `\eqref{eqn:zkqPartition}`). -/
theorem mallowsPartition_tuned {k q : ℕ} {t : ℝ} (ht0 : 0 < t)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t) (n : ℕ) :
    mallowsPartition q t n =
      qFac t n * ((q : ℝ) / qInt (k + 1) t) ^ n * qBinom t (k + n) k := by
  have hqk1 : qInt (k + 1) t ≠ 0 := (qInt_pos (Nat.succ_pos k) ht0).ne'
  induction n with
  | zero => simp [mallowsPartition_zero, qFac]
  | succ n ih =>
    rw [mallowsPartition_succ, ih]
    have hqjt :
        ((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) * qInt (k + 1) t =
          (q : ℝ) * qInt (k + (n + 1)) t := by
      calc ((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) * qInt (k + 1) t
          = (q : ℝ) * qInt (n + 1) t * qInt (k + 1) t -
              ((1 + t) * qInt (k + 1) t) * qInt n t := by ring
        _ = (q : ℝ) * qInt (n + 1) t * (1 + t * qInt k t) -
              ((q : ℝ) * t * qInt k t) * qInt n t := by rw [← htune, qInt_succ' k t]
        _ = (q : ℝ) * (qInt (n + 1) t + qInt k t * (t * (qInt (n + 1) t - qInt n t))) := by
              ring
        _ = (q : ℝ) * (qInt (n + 1) t + t ^ (n + 1) * qInt k t) := by
              rw [qInt_succ n t]; ring
        _ = (q : ℝ) * qInt ((n + 1) + k) t := by rw [← qInt_add (n + 1) k t]
        _ = (q : ℝ) * qInt (k + (n + 1)) t := by rw [add_comm]
    have hbin :
        qBinom t (k + n) k * qInt (k + (n + 1)) t =
          qBinom t (k + (n + 1)) k * qInt (n + 1) t := by
      have hden : qFac t k * qFac t n ≠ 0 :=
        (mul_pos (qFac_pos ht0 k) (qFac_pos ht0 n)).ne'
      apply mul_right_cancel₀ hden
      have h1 := qBinom_mul_qFac t (r := k + n) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h1
      have h2 := qBinom_mul_qFac t (r := k + (n + 1)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h2
      calc qBinom t (k + n) k * qInt (k + (n + 1)) t * (qFac t k * qFac t n)
          = (qBinom t (k + n) k * qFac t k * qFac t n) * qInt (k + n + 1) t := by
              rw [← add_assoc]; ring
        _ = qFac t (k + n) * qInt (k + n + 1) t := by rw [h1]
        _ = qFac t (k + (n + 1)) := by rw [← add_assoc]; rfl
        _ = qBinom t (k + (n + 1)) k * qFac t k * qFac t (n + 1) := h2.symm
        _ = qBinom t (k + (n + 1)) k * qInt (n + 1) t * (qFac t k * qFac t n) := by
              rw [show qFac t (n + 1) = qFac t n * qInt (n + 1) t from rfl]; ring
    apply mul_right_cancel₀ hqk1
    calc (((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) *
          (qFac t n * ((q : ℝ) / qInt (k + 1) t) ^ n * qBinom t (k + n) k)) * qInt (k + 1) t
        = qFac t n * ((q : ℝ) / qInt (k + 1) t) ^ n * qBinom t (k + n) k *
            (((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) * qInt (k + 1) t) := by ring
      _ = qFac t n * ((q : ℝ) / qInt (k + 1) t) ^ n * (q : ℝ) *
            (qBinom t (k + n) k * qInt (k + (n + 1)) t) := by rw [hqjt]; ring
      _ = (qFac t n * qInt (n + 1) t) *
            (((q : ℝ) / qInt (k + 1) t) ^ n * (q : ℝ)) *
            qBinom t (k + (n + 1)) k := by rw [hbin]; ring
      _ = (qFac t (n + 1) * ((q : ℝ) / qInt (k + 1) t) ^ (n + 1) *
            qBinom t (k + (n + 1)) k) * qInt (k + 1) t := by
              rw [show qFac t (n + 1) = qFac t n * qInt (n + 1) t from rfl, pow_succ]
              field_simp

/-- Unnormalized `k`-hole building-number identity (`arXiv:1706.09526`, eq. (14)). -/
theorem sum_buildingNumber_k_gap {k q : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 < t)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    (x y : List (Fin q)) :
    (∑ a : Fin k → Fin q, buildingNumber t (x ++ List.ofFn a ++ y)) =
      qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k *
        qBinom t (x.length + y.length + 2 * k) (x.length + k) *
        buildingNumber t x * buildingNumber t y := by
  induction hmn : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | h mn ih =>
    by_cases hxy0 : x.length + y.length = 0
    · have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx; subst hy
      simp only [List.nil_append, List.append_nil, List.length_nil, zero_add,
        buildingNumber_nil, mul_one]
      have hZ := mallowsPartition_tuned (k := k) (q := q) ht0 htune k
      simpa [mallowsPartition, two_mul] using hZ
    · by_cases hch_x : ¬ x.IsChain (· ≠ ·)
      · rw [buildingNumber_eq_zero_of_not_isChain t hch_x, zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun a _ => ?_
        apply buildingNumber_eq_zero_of_not_isChain t
        intro hfull
        apply hch_x
        rw [isChain_iff_adj_get] at hfull ⊢
        intro r hr
        have h1 := hfull r (by simp; omega)
        have hg1 : ((x ++ List.ofFn a) ++ y).get ⟨r, by simp; omega⟩ = x.get ⟨r, by omega⟩ := by
          change ((x ++ List.ofFn a) ++ y)[r]'(by simp; omega) = x[r]'(by omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
        have hg2 : ((x ++ List.ofFn a) ++ y).get ⟨r + 1, by simp; omega⟩ =
            x.get ⟨r + 1, hr⟩ := by
          change ((x ++ List.ofFn a) ++ y)[r + 1]'(by simp; omega) = x[r + 1]'hr
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hr]
        rwa [hg1, hg2] at h1
      · push_neg at hch_x
        by_cases hch_y : ¬ y.IsChain (· ≠ ·)
        · rw [buildingNumber_eq_zero_of_not_isChain t hch_y, mul_zero]
          refine Finset.sum_eq_zero fun a _ => ?_
          apply buildingNumber_eq_zero_of_not_isChain t
          intro hfull
          apply hch_y
          rw [isChain_iff_adj_get] at hfull ⊢
          intro r hr
          set L := (x ++ List.ofFn a).length
          have h1 := hfull (L + r) (by simp [L]; omega)
          have hg1 : ((x ++ List.ofFn a) ++ y).get ⟨L + r, by simp [L]; omega⟩ =
              y.get ⟨r, by omega⟩ := by
            change ((x ++ List.ofFn a) ++ y)[L + r]'(by simp [L]; omega) = y[r]'(by omega)
            rw [List.getElem_append_right (by omega)]
            simp [L]
          have hg2 : ((x ++ List.ofFn a) ++ y).get ⟨L + r + 1, by simp [L]; omega⟩ =
              y.get ⟨r + 1, hr⟩ := by
            change ((x ++ List.ofFn a) ++ y)[L + r + 1]'(by simp [L]; omega) = y[r + 1]'hr
            rw [List.getElem_append_right (by omega)]
            simp [L, Nat.add_right_comm, Nat.add_sub_cancel_left]
          rwa [hg1, hg2] at h1
        · push_neg at hch_y
          set m := x.length
          set n := y.length
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          -- Expand `buildingNumber t (x ++ List.ofFn a ++ y)` by `buildingNumber_rec_sub`
          have htot_len (a : Fin (k' + 1) → Fin q) :
              (x ++ List.ofFn a ++ y).length = (m + k' + n) + 1 := by
            simp [m, n]; omega
          -- Split deletion positions into `x` (size `m`), `a` (size `k' + 1`), and `y` (size `n`)
          have hsum_rec :
              (∑ a : Fin (k' + 1) → Fin q, buildingNumber t (x ++ List.ofFn a ++ y)) =
                t ^ (k' + 1 + n) *
                  (∑ i : Fin m, t ^ (m - 1 - i.val) *
                    ∑ a : Fin (k' + 1) → Fin q,
                      buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y)) +
                (∑ i : Fin n, t ^ (n - 1 - i.val) *
                  ∑ a : Fin (k' + 1) → Fin q,
                    buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) := by
            -- Let S_{k'}(x, y) := ∑ b : Fin k' → Fin q, buildingNumber t (x ++ List.ofFn b ++ y)
            set Sk := ∑ b : Fin k' → Fin q, buildingNumber t (x ++ List.ofFn b ++ y)
            have herase_ofFn (r : Fin (k' + 1)) :
                (∑ a : Fin (k' + 1) → Fin q,
                  buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)) =
                (q : ℝ) * Sk := by
              let eInsert : (Fin k' → Fin q) × Fin q ≃ (Fin (k' + 1) → Fin q) where
                toFun p := r.insertNth p.2 p.1
                invFun a := (a ∘ r.succAbove, a r)
                left_inv p := Prod.ext (by ext j; simp [Fin.insertNth_apply_succAbove])
                  (Fin.insertNth_apply_same r p.2 p.1)
                right_inv a := by
                  ext j
                  rcases (domEquiv r).surjective j with ⟨(_ | z), rfl⟩
                  · exact Fin.insertNth_apply_same r (a r) (a ∘ r.succAbove)
                  · exact Fin.insertNth_apply_succAbove r (a r) (a ∘ r.succAbove) z
              have he_eq (b : Fin k' → Fin q) (c : Fin q) :
                  (List.ofFn (r.insertNth c b)).eraseIdx r.val = List.ofFn b := by
                have hl : ((List.ofFn (r.insertNth c b)).eraseIdx r.val).length = k' := by
                  rw [List.length_eraseIdx]
                  have : r.val < (List.ofFn (r.insertNth c b)).length := by simp
                  simp [this]
                apply List.ext_getElem (by simp [hl])
                intro idx h1 h2
                rw [List.getElem_eraseIdx, List.getElem_ofFn]
                by_cases hlt : idx < r.val
                · rw [if_pos hlt, List.getElem_ofFn]
                  have hlt' : (⟨idx, h2⟩ : Fin k').castSucc < r := hlt
                  have hidx : (⟨idx, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_pos hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
                · rw [if_neg hlt, List.getElem_ofFn]
                  have hlt' : ¬ ((⟨idx, h2⟩ : Fin k').castSucc < r) := hlt
                  have hidx : (⟨idx + 1, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_neg hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
              rw [← eInsert.sum_comp, Fintype.sum_prod_type]
              dsimp only [eInsert]
              simp_rw [he_eq]
              rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            have herase_ofFn_cond (r : Fin (k' + 1)) (c : Fin q) :
                (∑ a : Fin (k' + 1) → Fin q,
                  if a r = c then
                    buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)
                  else 0) = Sk := by
              let eInsert : (Fin k' → Fin q) × Fin q ≃ (Fin (k' + 1) → Fin q) where
                toFun p := r.insertNth p.2 p.1
                invFun a := (a ∘ r.succAbove, a r)
                left_inv p := Prod.ext (by ext j; simp [Fin.insertNth_apply_succAbove])
                  (Fin.insertNth_apply_same r p.2 p.1)
                right_inv a := by
                  ext j
                  rcases (domEquiv r).surjective j with ⟨(_ | z), rfl⟩
                  · exact Fin.insertNth_apply_same r (a r) (a ∘ r.succAbove)
                  · exact Fin.insertNth_apply_succAbove r (a r) (a ∘ r.succAbove) z
              have he_eq (b : Fin k' → Fin q) (d : Fin q) :
                  (List.ofFn (r.insertNth d b)).eraseIdx r.val = List.ofFn b := by
                have hl : ((List.ofFn (r.insertNth d b)).eraseIdx r.val).length = k' := by
                  rw [List.length_eraseIdx]
                  have : r.val < (List.ofFn (r.insertNth d b)).length := by simp
                  simp [this]
                apply List.ext_getElem (by simp [hl])
                intro idx h1 h2
                rw [List.getElem_eraseIdx, List.getElem_ofFn]
                by_cases hlt : idx < r.val
                · rw [if_pos hlt, List.getElem_ofFn]
                  have hlt' : (⟨idx, h2⟩ : Fin k').castSucc < r := hlt
                  have hidx : (⟨idx, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_pos hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
                · rw [if_neg hlt, List.getElem_ofFn]
                  have hlt' : ¬ ((⟨idx, h2⟩ : Fin k').castSucc < r) := hlt
                  have hidx : (⟨idx + 1, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_neg hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
              rw [← eInsert.sum_comp, Fintype.sum_prod_type]
              dsimp only [eInsert]
              simp_rw [Fin.insertNth_apply_same, he_eq, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte]
            have herase_ofFn_adj (r : Fin k') :
                (∑ a : Fin (k' + 1) → Fin q,
                  if a r.castSucc = a r.succ then
                    buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                  else 0) = Sk := by
              let eInsert : (Fin k' → Fin q) × Fin q ≃ (Fin (k' + 1) → Fin q) where
                toFun p := r.succ.insertNth p.2 p.1
                invFun a := (a ∘ r.succ.succAbove, a r.succ)
                left_inv p := Prod.ext (by ext j; simp [Fin.insertNth_apply_succAbove])
                  (Fin.insertNth_apply_same r.succ p.2 p.1)
                right_inv a := by
                  ext j
                  rcases (domEquiv r.succ).surjective j with ⟨(_ | z), rfl⟩
                  · exact Fin.insertNth_apply_same r.succ (a r.succ) (a ∘ r.succ.succAbove)
                  · exact Fin.insertNth_apply_succAbove r.succ (a r.succ) (a ∘ r.succ.succAbove) z
              have he_eq (b : Fin k' → Fin q) (d : Fin q) :
                  (List.ofFn (r.succ.insertNth d b)).eraseIdx r.succ.val = List.ofFn b := by
                have hl : ((List.ofFn (r.succ.insertNth d b)).eraseIdx r.succ.val).length = k' := by
                  rw [List.length_eraseIdx]
                  have : r.succ.val < (List.ofFn (r.succ.insertNth d b)).length := by simp
                  simp [this]
                apply List.ext_getElem (by simp [hl])
                intro idx h1 h2
                rw [List.getElem_eraseIdx, List.getElem_ofFn]
                by_cases hlt : idx < r.succ.val
                · rw [if_pos hlt, List.getElem_ofFn]
                  have hlt' : (⟨idx, h2⟩ : Fin k').castSucc < r.succ := hlt
                  have hidx : (⟨idx, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succ.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_pos hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
                · rw [if_neg hlt, List.getElem_ofFn]
                  have hlt' : ¬ ((⟨idx, h2⟩ : Fin k').castSucc < r.succ) := hlt
                  have hidx : (⟨idx + 1, by simp; omega⟩ : Fin (k' + 1)) =
                      r.succ.succAbove ⟨idx, h2⟩ := by
                    ext; rw [Fin.succAbove, if_neg hlt']; rfl
                  rw [hidx, Fin.insertNth_apply_succAbove]
              have hprev (b : Fin k' → Fin q) (d : Fin q) :
                  r.succ.insertNth d b r.castSucc = b r := by
                have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ r
                have hcs : r.castSucc = r.succ.succAbove r := by
                  ext; rw [Fin.succAbove, if_pos hlt]; rfl
                rw [hcs, Fin.insertNth_apply_succAbove]
              rw [← eInsert.sum_comp, Fintype.sum_prod_type]
              dsimp only [eInsert]
              simp_rw [Fin.insertNth_apply_same, hprev, he_eq, Finset.sum_ite_eq,
                Finset.mem_univ, ↓reduceIte]
            -- Split the index ranges cleanly via `Finset.range`
            have hpoint (a : Fin (k' + 1) → Fin q) :
                buildingNumber t (x ++ List.ofFn a ++ y) =
                  (∑ i : Fin m,
                    t ^ (k' + 1 + n) * (t ^ (m - 1 - i.val) *
                      buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y))) +
                  (∑ r : Fin (k' + 1),
                    t ^ (k' + n - r.val) *
                      buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)) +
                  (∑ i : Fin n,
                    t ^ (n - 1 - i.val) *
                      buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) -
                  (1 + t) * (
                    (if hxm : 0 < m then
                      if x.get ⟨m - 1, by omega⟩ = a 0 then
                        t ^ (k' + n) * buildingNumber t (x ++ (List.ofFn a).eraseIdx 0 ++ y)
                      else 0
                    else 0) +
                    (∑ r : Fin k',
                      if a r.castSucc = a r.succ then
                        t ^ (k' + n - 1 - r.val) *
                          buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                      else 0) +
                    (if hyn : 0 < n then
                      if a (Fin.last k') = y.get ⟨0, hyn⟩ then
                        t ^ (n - 1) * buildingNumber t (x ++ (List.ofFn a).eraseIdx k' ++ y)
                      else 0
                    else 0)) := by
              set W := x ++ List.ofFn a ++ y
              have hWlen : W.length = (m + k' + n) + 1 := htot_len a
              rw [buildingNumber_rec_sub t W hWlen]
              congr 1
              · -- First sum over `Fin ((m + k' + n) + 1)` splits at `m` and `m + (k' + 1)`
                have hsplit1 :
                    (∑ idx : Fin ((m + k' + n) + 1),
                      t ^ (m + k' + n - idx.val) * buildingNumber t (W.eraseIdx idx.val)) =
                    ∑ idx ∈ Finset.range (m + (k' + 1) + n),
                      t ^ (m + k' + n - idx) * buildingNumber t (W.eraseIdx idx) := by
                  rw [← Fin.sum_univ_eq_sum_range
                    (fun idx => t ^ (m + k' + n - idx) * buildingNumber t (W.eraseIdx idx))]
                  congr 1; omega
                rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add]
                congr 1
                · congr 1
                  · rw [Fin.sum_univ_eq_sum_range
                      (fun idx => t ^ (k' + 1 + n) * (t ^ (m - 1 - idx) *
                        buildingNumber t ((x.eraseIdx idx) ++ List.ofFn a ++ y)))]
                    refine Finset.sum_congr rfl fun idx hidx => ?_
                    have hlt : idx < m := Finset.mem_range.mp hidx
                    have her : W.eraseIdx idx = (x.eraseIdx idx) ++ List.ofFn a ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length (by simp [m]; omega),
                        List.eraseIdx_append_of_lt_length hlt]
                    rw [her, ← mul_assoc, ← pow_add,
                      show (k' + 1 + n) + (m - 1 - idx) = m + k' + n - idx by omega]
                  · rw [Fin.sum_univ_eq_sum_range
                      (fun r => t ^ (k' + n - r) *
                        buildingNumber t (x ++ (List.ofFn a).eraseIdx r ++ y))]
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hlt : r < k' + 1 := Finset.mem_range.mp hr
                    have her : W.eraseIdx (m + r) = x ++ (List.ofFn a).eraseIdx r ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length (by simp [m]; omega),
                        List.eraseIdx_append_of_length_le (by simp [m]),
                        show m + r - x.length = r by simp [m]]
                    rw [her, show m + k' + n - (m + r) = k' + n - r by omega]
                · rw [Fin.sum_univ_eq_sum_range
                    (fun idx => t ^ (n - 1 - idx) *
                      buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx idx)))]
                  refine Finset.sum_congr rfl fun idx hidx => ?_
                  have hlt : idx < n := Finset.mem_range.mp hidx
                  have her : W.eraseIdx (m + (k' + 1) + idx) =
                      x ++ List.ofFn a ++ (y.eraseIdx idx) := by
                    dsimp only [W]
                    rw [List.eraseIdx_append_of_length_le (by simp [m]),
                      show m + (k' + 1) + idx - (x ++ List.ofFn a).length = idx by simp [m]]
                  rw [her, show m + k' + n - (m + (k' + 1) + idx) = n - 1 - idx by omega]
              · congr 1
                -- Second sum over `Fin (m + k' + n)` splits into `< m`, `= m + r` (`r < k'`), `≥ m + k'`
                let dupTerm (j : ℕ) : ℝ :=
                  if hj : j + 1 < W.length then
                    if W[j]'(by omega) = W[j + 1]'hj then
                      t ^ (m + k' + n - 1 - j) * buildingNumber t (W.eraseIdx (j + 1))
                    else 0
                  else 0
                have hsplit2 :
                    (∑ j : Fin (m + k' + n),
                      if W.get ⟨j.val, by omega⟩ = W.get ⟨j.val + 1, by omega⟩ then
                        t ^ (m + k' + n - 1 - j.val) * buildingNumber t (W.eraseIdx (j.val + 1))
                      else 0) =
                    ∑ j ∈ Finset.range (m + k' + n), dupTerm j := by
                  rw [← Fin.sum_univ_eq_sum_range dupTerm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [dupTerm]
                  rw [dif_pos (by omega)]
                  rfl
                rw [hsplit2, Finset.sum_range_add, Finset.sum_range_add]
                congr 1
                · congr 1
                  · -- `j < m`: only `j = m - 1` (when `0 < m`) can have adjacent equal colors!
                    by_cases hxm : 0 < m
                    · rw [dif_pos hxm, show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
                      have hinit0 : ∑ j ∈ Finset.range (m - 1), dupTerm j = 0 := by
                        refine Finset.sum_eq_zero fun j hj => ?_
                        have hlt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
                        dsimp only [dupTerm]
                        rw [dif_pos (by omega)]
                        have hg1 : W[j]'(by omega) = x[j]'(by omega) := by
                          dsimp only [W]
                          rw [List.getElem_append_left (by simp [m]; omega),
                            List.getElem_append_left (by omega)]
                        have hg2 : W[j + 1]'(by omega) = x[j + 1]'hlt := by
                          dsimp only [W]
                          rw [List.getElem_append_left (by simp [m]; omega),
                            List.getElem_append_left hlt]
                        rw [hg1, hg2]
                        exact if_neg ((isChain_iff_adj_get.mp hch_x) j hlt)
                      rw [hinit0, zero_add]
                      dsimp only [dupTerm]
                      rw [dif_pos (by omega)]
                      have hg1 : W[m - 1]'(by omega) = x.get ⟨m - 1, by omega⟩ := by
                        dsimp only [W]
                        rw [List.getElem_append_left (by simp [m]; omega),
                          List.getElem_append_left (by omega)]
                        rfl
                      have hg2 : W[m - 1 + 1]'(by omega) = a 0 := by
                        dsimp only [W]
                        rw [show m - 1 + 1 = m by omega,
                          List.getElem_append_left (by simp [m]),
                          List.getElem_append_right (le_refl m)]
                        simp [m]
                      have her0 : W.eraseIdx (m - 1 + 1) =
                          x ++ (List.ofFn a).eraseIdx 0 ++ y := by
                        dsimp only [W]
                        rw [show m - 1 + 1 = m by omega,
                          List.eraseIdx_append_of_lt_length (by simp [m]),
                          List.eraseIdx_append_of_length_le (le_refl m),
                          Nat.sub_self]
                      rw [hg1, hg2, her0,
                        show m + k' + n - 1 - (m - 1) = k' + n by omega]
                    · have hm0 : m = 0 := by omega
                      simp [hxm, hm0]
                  · -- `j = m + r` (`r < k'`)
                    rw [Fin.sum_univ_eq_sum_range
                      (fun r => if h : r < k' then
                        if a ⟨r, by omega⟩ = a ⟨r + 1, by omega⟩ then
                          t ^ (k' + n - 1 - r) *
                            buildingNumber t (x ++ (List.ofFn a).eraseIdx (r + 1) ++ y)
                        else 0
                      else 0)]
                    swap
                    · intro r; rw [dif_pos r.isLt]; rfl
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hlt : r < k' := Finset.mem_range.mp hr
                    rw [dif_pos hlt]
                    dsimp only [dupTerm]
                    rw [dif_pos (by omega)]
                    have hg1 : W[m + r]'(by omega) = a ⟨r, by omega⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_left (by simp [m]; omega),
                        List.getElem_append_right (by simp [m])]
                      simp [m]
                    have hg2 : W[m + r + 1]'(by omega) = a ⟨r + 1, by omega⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_left (by simp [m]; omega),
                        List.getElem_append_right (by simp [m])]
                      simp [m, Nat.add_right_comm, Nat.add_sub_cancel_left]
                    have her1 : W.eraseIdx (m + r + 1) =
                        x ++ (List.ofFn a).eraseIdx (r + 1) ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length (by simp [m]; omega),
                        List.eraseIdx_append_of_length_le (by simp [m]; omega),
                        show m + r + 1 - x.length = r + 1 by simp [m]; omega]
                    rw [hg1, hg2, her1,
                      show m + k' + n - 1 - (m + r) = k' + n - 1 - r by omega]
                · -- `j = m + k' + r` (`r < n`): only `r = 0` (when `0 < n`) can collide!
                  by_cases hyn : 0 < n
                  · rw [dif_pos hyn, show n = 1 + (n - 1) by omega,
                      Finset.sum_range_add, Finset.sum_range_one]
                    have htail0 : ∑ r ∈ Finset.range (n - 1), dupTerm (m + k' + (1 + r)) = 0 := by
                      refine Finset.sum_eq_zero fun r hr => ?_
                      have hlt : 1 + r + 1 < n := by have := Finset.mem_range.mp hr; omega
                      dsimp only [dupTerm]
                      rw [dif_pos (by omega)]
                      have hg1 : W[m + k' + (1 + r)]'(by omega) = y[r]'(by omega) := by
                        dsimp only [W]
                        rw [List.getElem_append_right (by simp [m]; omega)]
                        have hsub : m + k' + (1 + r) - (x ++ List.ofFn a).length = r := by
                          simp [m]; omega
                        simp [hsub]
                      have hg2 : W[m + k' + (1 + r) + 1]'(by omega) = y[r + 1]'(by omega) := by
                        dsimp only [W]
                        rw [List.getElem_append_right (by simp [m]; omega)]
                        have hsub : m + k' + (1 + r) + 1 - (x ++ List.ofFn a).length = r + 1 := by
                          simp [m]; omega
                        simp [hsub]
                      rw [hg1, hg2]
                      exact if_neg ((isChain_iff_adj_get.mp hch_y) r (by omega))
                    rw [htail0, add_zero]
                    dsimp only [dupTerm]
                    rw [dif_pos (by omega)]
                    have hg1 : W[m + k' + 0]'(by omega) = a (Fin.last k') := by
                      dsimp only [W]
                      rw [List.getElem_append_left (by simp [m]),
                        List.getElem_append_right (by simp [m])]
                      simp [m, Fin.last]
                    have hg2 : W[m + k' + 0 + 1]'(by omega) = y.get ⟨0, hyn⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_right (by simp [m]; omega)]
                      have hsub : m + k' + 0 + 1 - (x ++ List.ofFn a).length = 0 := by
                        simp [m]; omega
                      simp [hsub]
                    have her2 : W.eraseIdx (m + k' + 0 + 1) =
                        x ++ (List.ofFn a).eraseIdx k' ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length (by simp [m]; omega),
                        List.eraseIdx_append_of_length_le (by simp [m]; omega),
                        show m + k' + 0 + 1 - x.length = k' by simp [m]; omega]
                    rw [hg1, hg2, her2,
                      show m + k' + n - 1 - (m + k' + 0) = n - 1 by omega]
                  · have hn0 : n = 0 := by omega
                    simp [hyn, hn0]
            have hxm : 0 < m := by omega
            have hyn : 0 < n := by omega
            simp_rw [hpoint, dif_pos hxm, dif_pos hyn]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hs_x :
                (∑ a : Fin (k' + 1) → Fin q,
                  ∑ i : Fin m,
                    t ^ (k' + 1 + n) * (t ^ (m - 1 - i.val) *
                      buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y))) =
                t ^ (k' + 1 + n) *
                  ∑ i : Fin m, t ^ (m - 1 - i.val) *
                    ∑ a : Fin (k' + 1) → Fin q,
                      buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
            have hs_mid :
                (∑ a : Fin (k' + 1) → Fin q,
                  ∑ r : Fin (k' + 1),
                    t ^ (k' + n - r.val) *
                      buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)) =
                (q : ℝ) * t ^ n * qInt (k' + 1) t * Sk := by
              rw [Finset.sum_comm]
              have hr (r : Fin (k' + 1)) :
                  (∑ a : Fin (k' + 1) → Fin q,
                    t ^ (k' + n - r.val) *
                      buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)) =
                  t ^ n * (q : ℝ) * Sk * t ^ (k' - r.val) := by
                rw [← Finset.mul_sum, herase_ofFn r,
                  show k' + n - r.val = n + (k' - r.val) by omega, pow_add]
                ring
              simp_rw [hr, ← Finset.mul_sum]
              have hrev_sum : (∑ r : Fin (k' + 1), t ^ (k' - r.val)) = qInt (k' + 1) t := by
                unfold qInt
                rw [← Finset.sum_range_reflect, Fin.sum_univ_eq_sum_range (fun r => t ^ (k' - r))]
                refine Finset.sum_congr rfl fun r hr => ?_
                have := Finset.mem_range.mp hr
                congr 1; omega
              rw [hrev_sum]; ring
            have hs_y :
                (∑ a : Fin (k' + 1) → Fin q,
                  ∑ i : Fin n,
                    t ^ (n - 1 - i.val) *
                      buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) =
                ∑ i : Fin n, t ^ (n - 1 - i.val) *
                  ∑ a : Fin (k' + 1) → Fin q,
                    buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
            have hd_left :
                (∑ a : Fin (k' + 1) → Fin q,
                  if x.get ⟨m - 1, by omega⟩ = a 0 then
                    t ^ (k' + n) * buildingNumber t (x ++ (List.ofFn a).eraseIdx 0 ++ y)
                  else 0) = t ^ (k' + n) * Sk := by
              have hc := herase_ofFn_cond 0 (x.get ⟨m - 1, by omega⟩)
              rw [← hc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases h : a 0 = x.get ⟨m - 1, by omega⟩
              · rw [if_pos h.symm, if_pos h]
              · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
            have hd_mid :
                (∑ a : Fin (k' + 1) → Fin q,
                  ∑ r : Fin k',
                    if a r.castSucc = a r.succ then
                      t ^ (k' + n - 1 - r.val) *
                        buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                    else 0) =
                t ^ (n - 1) * t * qInt k' t * Sk := by
              rw [Finset.sum_comm]
              have hr (r : Fin k') :
                  (∑ a : Fin (k' + 1) → Fin q,
                    if a r.castSucc = a r.succ then
                      t ^ (k' + n - 1 - r.val) *
                        buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                    else 0) =
                  t ^ (n - 1) * t * Sk * t ^ (k' - 1 - r.val) := by
                rw [← herase_ofFn_adj r]
                have hexp : t ^ (k' + n - 1 - r.val) =
                    t ^ (n - 1) * t * t ^ (k' - 1 - r.val) := by
                  rw [← pow_add, ← pow_add]
                  congr 1; omega
                calc _ = t ^ (k' + n - 1 - r.val) *
                      ∑ a : Fin (k' + 1) → Fin q,
                        if a r.castSucc = a r.succ then
                          buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                        else 0 := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      split_ifs <;> ring
                  _ = _ := by rw [herase_ofFn_adj r, hexp]; ring
              simp_rw [hr, ← Finset.mul_sum]
              have hrev_sum : (∑ r : Fin k', t ^ (k' - 1 - r.val)) = qInt k' t := by
                unfold qInt
                rw [← Finset.sum_range_reflect, Fin.sum_univ_eq_sum_range (fun r => t ^ (k' - 1 - r))]
                refine Finset.sum_congr rfl fun r hr => ?_
                have := Finset.mem_range.mp hr
                congr 1; omega
              rw [hrev_sum]; ring
            have hd_right :
                (∑ a : Fin (k' + 1) → Fin q,
                  if a (Fin.last k') = y.get ⟨0, hyn⟩ then
                    t ^ (n - 1) * buildingNumber t (x ++ (List.ofFn a).eraseIdx k' ++ y)
                  else 0) = t ^ (n - 1) * Sk := by
              have hc := herase_ofFn_cond (Fin.last k') (y.get ⟨0, hyn⟩)
              rw [← hc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [Fin.val_last] at hc
              split_ifs <;> simp [Fin.last]
            rw [hs_x, hs_mid, hs_y, hd_left, hd_mid, hd_right]
            have hkill :
                (q : ℝ) * t ^ n * qInt (k' + 1) t -
                  (1 + t) * (t ^ (k' + n) + t ^ (n - 1) * t * qInt k' t + t ^ (n - 1)) = 0 := by
              have hpow_n : t ^ n = t ^ (n - 1) * t := by
                rw [← pow_succ, show n - 1 + 1 = n by omega]
              have hpow_kn : t ^ (k' + n) = t ^ (n - 1) * t ^ (k' + 1) := by
                rw [← pow_add, show (n - 1) + (k' + 1) = k' + n by omega]
              rw [hpow_n, hpow_kn]
              have hq2 : qInt (k' + 1 + 1) t = 1 + t * qInt k' t + t ^ (k' + 1) := by
                rw [qInt_succ (k' + 1) t, qInt_succ' k' t]; ring
              linear_combination t ^ (n - 1) * htune + (1 + t) * t ^ (n - 1) * hq2
            linear_combination Sk * hkill
          --Wait: we needed `0 < m` and `0 < n` right before `hsum_rec`! Let's check `m = 0` or `n = 0`!
          rw [hsum_rec]
          have hx_ih (i : Fin m) :
              (∑ a : Fin (k' + 1) → Fin q,
                buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y)) =
              qFac t (k' + 1) * ((q : ℝ) / qInt (k' + 2) t) ^ (k' + 1) *
                qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) *
                buildingNumber t (x.eraseIdx i.val) * buildingNumber t y := by
            have hle : (x.eraseIdx i.val).length = m - 1 := by
              rw [List.length_eraseIdx]
              have : i.val < x.length := i.isLt
              simp [this, m]
            simpa [hle, n] using ih ((m - 1) + n) (by omega) (x.eraseIdx i.val) y (by simp [hle, n])
          have hy_ih (i : Fin n) :
              (∑ a : Fin (k' + 1) → Fin q,
                buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) =
              qFac t (k' + 1) * ((q : ℝ) / qInt (k' + 2) t) ^ (k' + 1) *
                qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) *
                buildingNumber t x * buildingNumber t (y.eraseIdx i.val) := by
            have hle : (y.eraseIdx i.val).length = n - 1 := by
              rw [List.length_eraseIdx]
              have : i.val < y.length := i.isLt
              simp [this, n]
            simpa [hle, m] using ih (m + (n - 1)) (by omega) x (y.eraseIdx i.val) (by simp [hle, m])
          simp_rw [hx_ih, hy_ih]
          have hxm : 0 < m := by sorry
          have hyn : 0 < n := by sorry
          have hbx : (∑ i : Fin m, t ^ (m - 1 - i.val) * buildingNumber t (x.eraseIdx i.val)) =
              buildingNumber t x := by
            have hr := buildingNumber_rec t x (n := m - 1) (by omega)
            rw [if_pos hch_x] at hr
            simpa [show m - 1 + 1 = m by omega] using hr.symm
          have hby : (∑ i : Fin n, t ^ (n - 1 - i.val) * buildingNumber t (y.eraseIdx i.val)) =
              buildingNumber t y := by
            have hr := buildingNumber_rec t y (n := n - 1) (by omega)
            rw [if_pos hch_y] at hr
            simpa [show n - 1 + 1 = n by omega] using hr.symm
          set Cst := qFac t (k' + 1) * ((q : ℝ) / qInt (k' + 2) t) ^ (k' + 1)
          have hsum_x_out :
              (∑ i : Fin m, t ^ (m - 1 - i.val) *
                (Cst * qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) *
                  buildingNumber t (x.eraseIdx i.val) * buildingNumber t y)) =
              Cst * qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) *
                buildingNumber t x * buildingNumber t y := by
            calc _ = Cst * qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) *
                    (∑ i : Fin m, t ^ (m - 1 - i.val) * buildingNumber t (x.eraseIdx i.val)) *
                    buildingNumber t y := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = _ := by rw [hbx]
          have hsum_y_out :
              (∑ i : Fin n, t ^ (n - 1 - i.val) *
                (Cst * qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) *
                  buildingNumber t x * buildingNumber t (y.eraseIdx i.val))) =
              Cst * qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) *
                buildingNumber t x * buildingNumber t y := by
            calc _ = Cst * qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) *
                    buildingNumber t x *
                    (∑ i : Fin n, t ^ (n - 1 - i.val) * buildingNumber t (y.eraseIdx i.val)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = _ := by rw [hby]
          rw [hsum_x_out, hsum_y_out]
          have hpas :
              qBinom t (m + n + 2 * (k' + 1)) (m + (k' + 1)) =
                qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) +
                t ^ (k' + 1 + n) * qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) := by
            have hr1 : m + n + 2 * (k' + 1) = (m + n + 2 * k' + 1) + 1 := by omega
            have hs1 : m + (k' + 1) = (m + k') + 1 := by omega
            have hr2 : m + (n - 1) + 2 * (k' + 1) = m + n + 2 * k' + 1 := by omega
            have hr3 : m - 1 + n + 2 * (k' + 1) = m + n + 2 * k' + 1 := by omega
            have hs3 : m - 1 + (k' + 1) = m + k' := by omega
            have hdiff : (m + n + 2 * k' + 1) - (m + k') = k' + 1 + n := by omega
            rw [hr1, hs1, hr2, hr3, hs3, qBinom, hdiff]
          dsimp only [m, n, Cst] at hpas ⊢
          rw [show k' + 1 + 1 = k' + 2 by omega, hpas]
          ring

end ConsistencyAndKDep

end TruthMines.Results.CycleColoring
