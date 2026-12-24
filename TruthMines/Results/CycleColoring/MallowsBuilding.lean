module

public import TruthMines.Results.CycleColoring.MallowsPerm

/-!
# Consistency, partition function, and `k`-dependence of the Mallows coloring marginals

Formalization of Propositions 16 and 18 and Lemma 17 of Holroyd, Hutchcroft and Levy,
*Mallows permutations and finite dependence* (Ann. Probab. **48** (2020), no. 1,
343–379; `arXiv:1706.09526v1`, §3).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open scoped Classical

/-- Right one-site sum of `buildingNumber` (`arXiv:1706.09526v1`, §3, eq. (13)). -/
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
        rw [buildingNumber_rec t [a] (n := 0) rfl]
        have hch : ([a] : List (Fin q)).IsChain (· ≠ ·) := List.isChain_singleton a
        simp [hch]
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
          have hmain (r : Fin (m + 1)) :
              ((c :: ws) ++ [a]).eraseIdx r.val = ((c :: ws).eraseIdx r.val) ++ [a] := by
            have hr_lt : r.val < (c :: ws).length := by simp [m]; omega
            exact List.eraseIdx_append_of_lt_length hr_lt [a]
          have hlast_e : ((c :: ws) ++ [a]).eraseIdx (m + 1) = c :: ws := by
            have hle : (c :: ws).length ≤ m + 1 := by simp [m]
            rw [List.eraseIdx_append_of_length_le hle,
              show m + 1 - (c :: ws).length = 0 by simp [m]]
            simp
          rw [buildingNumber_rec_sub t ((c :: ws) ++ [a]) hlen_wa]
          congr 1
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul, hlast_e]
            congr 1
            exact Finset.sum_congr rfl fun r _ => by rw [hmain r]
          · congr 1
            rw [Fin.sum_univ_castSucc]
            have hinit0 : ∀ j : Fin m,
                ((c :: ws) ++ [a]).get ⟨j.castSucc.val, by rw [hlen_wa]; omega⟩ ≠
                  ((c :: ws) ++ [a]).get ⟨j.castSucc.val + 1, by rw [hlen_wa]; omega⟩ := by
              intro j
              have hj_lt1 : j.val < (c :: ws).length := by
                simp only [List.length_cons]; exact Nat.lt_succ_of_lt j.isLt
              have hj_lt2 : j.val + 1 < (c :: ws).length := by
                simp only [List.length_cons]; exact Nat.succ_lt_succ j.isLt
              have hg1 : ((c :: ws) ++ [a]).get ⟨j.castSucc.val, by rw [hlen_wa]; omega⟩ =
                  (c :: ws).get ⟨j.val, hj_lt1⟩ := by
                change ((c :: ws) ++ [a])[j.val]'(by rw [hlen_wa]; omega) = (c :: ws)[j.val]'hj_lt1
                exact List.getElem_append_left hj_lt1
              have hg2 : ((c :: ws) ++ [a]).get ⟨j.castSucc.val + 1, by rw [hlen_wa]; omega⟩ =
                  (c :: ws).get ⟨j.val + 1, hj_lt2⟩ := by
                change ((c :: ws) ++ [a])[j.val + 1]'(by rw [hlen_wa]; omega) =
                  (c :: ws)[j.val + 1]'hj_lt2
                exact List.getElem_append_left hj_lt2
              rw [hg1, hg2]
              exact (isChain_iff_adj_get.mp hch) j.val hj_lt2
            rw [Finset.sum_eq_zero fun j _ => by
              have hne := hinit0 j
              split_ifs with heq
              · exact absurd heq hne
              · rfl, zero_add]
            have hm_lt : m < (c :: ws).length := by simp [m]
            have hg_last1 : ((c :: ws) ++ [a]).get ⟨(Fin.last m).val, by rw [hlen_wa]; omega⟩ =
                (c :: ws).getLast (List.cons_ne_nil c ws) := by
              change ((c :: ws) ++ [a])[m]'(by rw [hlen_wa]; omega) = _
              rw [List.getElem_append_left hm_lt, List.getLast_eq_getElem]
              simp [m]
            have hg_last2 : ((c :: ws) ++ [a]).get ⟨(Fin.last m).val + 1, by rw [hlen_wa]; omega⟩ = a := by
              change ((c :: ws) ++ [a])[m + 1]'(by rw [hlen_wa]; omega) = a
              rw [List.getElem_append_right (by simp [m])]
              simp [m]
            rw [hg_last1, hg_last2]
            simp only [Fin.val_last, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, hlast_e]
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
              split_ifs with h
              · rfl
              · exact absurd r.isLt h
            rw [← Finset.mul_sum, ih m (by omega) _ hle,
              show m + 1 - r.val = (m - r.val) + 1 by omega, pow_succ]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hrec := buildingNumber_rec t (c :: ws) (n := m) (by simp [m])
          simp only [hch, ↓reduceIte] at hrec
          rw [← hrec]
        rw [hih_sum, hm_n, qInt_succ' (m + 1) t, qInt_succ' m t]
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
        have hr1 : r < (c :: ws).length := by omega
        have hg1 : ((c :: ws) ++ [a]).get ⟨r, by simp; omega⟩ =
            (c :: ws).get ⟨r, hr1⟩ := by
          change ((c :: ws) ++ [a])[r]'(by simp; omega) = (c :: ws)[r]'hr1
          exact List.getElem_append_left hr1
        have hg2 : ((c :: ws) ++ [a]).get ⟨r + 1, by simp; omega⟩ =
            (c :: ws).get ⟨r + 1, hr⟩ := by
          change ((c :: ws) ++ [a])[r + 1]'(by simp; omega) = (c :: ws)[r + 1]'hr
          exact List.getElem_append_left hr
        rwa [hg1, hg2] at h1

/-- Left one-site sum of `buildingNumber` (`arXiv:1706.09526v1`, §3, Proposition 16). -/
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
        rw [buildingNumber_rec t [a] (n := 0) rfl]
        have hch : ([a] : List (Fin q)).IsChain (· ≠ ·) := List.isChain_singleton a
        simp [hch]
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
          rw [buildingNumber_rec_sub t (a :: c :: ws) hlen_aw]
          congr 1
          · rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, List.eraseIdx_zero,
              List.tail_cons, Nat.succ_sub_succ_eq_sub, List.eraseIdx_cons_succ]
          · congr 1
            rw [Fin.sum_univ_succ]
            have htail0 : ∀ j : Fin m,
                (a :: c :: ws).get ⟨j.succ.val, by rw [hlen_aw]; omega⟩ ≠
                  (a :: c :: ws).get ⟨j.succ.val + 1, by rw [hlen_aw]; omega⟩ := by
              intro j
              have hj1 : j.val < (c :: ws).length := by
                simp only [List.length_cons]; exact Nat.lt_succ_of_lt j.isLt
              have hj2 : j.val + 1 < (c :: ws).length := by
                simp only [List.length_cons]; exact Nat.succ_lt_succ j.isLt
              have hg1 : (a :: c :: ws).get ⟨j.succ.val, by rw [hlen_aw]; omega⟩ =
                  (c :: ws).get ⟨j.val, hj1⟩ := rfl
              have hg2 : (a :: c :: ws).get ⟨j.succ.val + 1, by rw [hlen_aw]; omega⟩ =
                  (c :: ws).get ⟨j.val + 1, hj2⟩ := rfl
              rw [hg1, hg2]
              exact (isChain_iff_adj_get.mp hch) j.val hj2
            rw [Finset.sum_eq_zero fun j _ => by
              have hne := htail0 j
              split_ifs with heq
              · exact absurd heq hne
              · rfl, add_zero]
            have hg0 : (a :: c :: ws).get ⟨(0 : Fin (m + 1)).val, by rw [hlen_aw]; omega⟩ = a := rfl
            have hg1 : (a :: c :: ws).get ⟨(0 : Fin (m + 1)).val + 1, by rw [hlen_aw]; omega⟩ = c := rfl
            have he1 : (a :: c :: ws).eraseIdx ((0 : Fin (m + 1)).val + 1) = a :: ws := rfl
            rw [hg0, hg1, he1]
            simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
            split_ifs with hac
            · rw [hac]
            · rfl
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
              split_ifs with h
              · rfl
              · exact absurd r.isLt h
            rw [← Finset.mul_sum, ih m (by omega) _ hle]
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hrec := buildingNumber_rec t (c :: ws) (n := m) (by simp [m])
          simp only [hch, ↓reduceIte] at hrec
          rw [← hrec]
        rw [hih_sum, hm_n, qInt_succ (m + 1) t, qInt_succ m t]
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
  let e : (Fin n → Fin q) × Fin q ≃ (Fin (n + 1) → Fin q) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun p => by ext <;> simp
      right_inv := fun f => Fin.snoc_init_self f }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hofFn (f : Fin n → Fin q) (a : Fin q) :
      List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    apply List.ext_getElem (by simp)
    intro m hm1 hm2
    have hm1' : m < n + 1 := by simpa using hm1
    simp only [List.getElem_ofFn]
    by_cases hlt : m < n
    · have hlt' : m < (List.ofFn f).length := by simp [hlt]
      rw [List.getElem_append_left hlt', List.getElem_ofFn]
      exact @Fin.snoc_castSucc n (fun _ => Fin q) a f ⟨m, hlt⟩
    · have heq : m = n := by omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      exact @Fin.snoc_last m (fun _ => Fin q) a f
  have hinner (f : Fin n → Fin q) :
      (∑ a : Fin q, buildingNumber t (List.ofFn (e (f, a)))) =
        ((q : ℝ) * qInt (n + 1) t - (1 + t) * qInt n t) *
          buildingNumber t (List.ofFn f) := by
    change (∑ a : Fin q, buildingNumber t (List.ofFn (Fin.snoc f a))) = _
    simp_rw [hofFn]
    rw [sum_buildingNumber_snoc q t (List.ofFn f), List.length_ofFn]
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
    have h1 : 0 < 1 + t * qInt n t := by positivity
    have hm := qInt_mul_sub n t
    have hpow : 0 < t ^ n := pow_pos ht0 n
    rw [qInt_succ']
    by_cases h2t : 1 ≤ 2 * t
    · have : 0 ≤ (2 * t - 1) * qInt n t := mul_nonneg (by linarith) hqn
      nlinarith
    · nlinarith

/-- Holroyd–Hutchcroft–Levy Proposition 16 (`arXiv:1706.09526v1`, §3, consistency). -/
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

theorem sum_mallowsColoring_cons_gap {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ (g : ℕ) (y : List (Fin q)),
      (∑ a : Fin g → Fin q, mallowsColoring q t (List.ofFn a ++ y)) = mallowsColoring q t y
  | 0, y => by rw [Fintype.sum_unique]; simp
  | g + 1, y => by
    let e : Fin q × (Fin g → Fin q) ≃ (Fin (g + 1) → Fin q) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hcons (c : Fin q) (b : Fin g → Fin q) :
        List.ofFn (e (c, b)) ++ y = c :: (List.ofFn b ++ y) := by
      simp [e]
    simp_rw [hcons, sum_mallowsColoring_cons hq ht0 ht1]
    exact sum_mallowsColoring_cons_gap hq ht0 ht1 g y

theorem sum_mallowsColoring_snoc_gap {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ (g : ℕ) (x : List (Fin q)),
      (∑ a : Fin g → Fin q, mallowsColoring q t (x ++ List.ofFn a)) = mallowsColoring q t x
  | 0, x => by rw [Fintype.sum_unique]; simp
  | g + 1, x => by
    let e : (Fin g → Fin q) × Fin q ≃ (Fin (g + 1) → Fin q) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last g))
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => Fin.snoc_init_self f }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsnoc (b : Fin g → Fin q) (c : Fin q) :
        x ++ List.ofFn (e (b, c)) = (x ++ List.ofFn b) ++ [c] := by
      have hof : List.ofFn (Fin.snoc b c) = List.ofFn b ++ [c] := by
        apply List.ext_getElem (by simp)
        intro m hm1 hm2
        have hm1' : m < g + 1 := by simpa using hm1
        simp only [List.getElem_ofFn]
        by_cases hlt : m < g
        · have hlt' : m < (List.ofFn b).length := by simp [hlt]
          rw [List.getElem_append_left hlt', List.getElem_ofFn]
          exact @Fin.snoc_castSucc g (fun _ => Fin q) c b ⟨m, hlt⟩
        · have heq : m = g := by omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
          exact @Fin.snoc_last m (fun _ => Fin q) c b
      change x ++ List.ofFn (Fin.snoc b c) = _
      rw [hof, List.append_assoc]
    simp_rw [hsnoc, sum_mallowsColoring_snoc hq ht0 ht1]
    exact sum_mallowsColoring_snoc_gap hq ht0 ht1 g x

theorem sum_mallowsColoring_all {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (n : ℕ) :
    (∑ f : Fin n → Fin q, mallowsColoring q t (List.ofFn f)) = 1 := by
  simpa using sum_mallowsColoring_cons_gap hq ht0 ht1 n []

/-- Holroyd–Hutchcroft–Levy Lemma 17, eq. (17) (`arXiv:1706.09526v1`, §3, `\eqref{eqn:zkqPartition}`). -/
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

private theorem partition_ratio_k {k q : ℕ} {t : ℝ} (ht0 : 0 < t)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t) (L : ℕ) :
    mallowsPartition q t (k + L) =
      qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k * qBinom t (L + 2 * k) k *
        mallowsPartition q t L ∧
    mallowsPartition q t (L + k) =
      qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k * qBinom t (L + 2 * k) (L + k) *
        mallowsPartition q t L := by
  have hZL := mallowsPartition_tuned ht0 htune L
  have hZkL := mallowsPartition_tuned ht0 htune (k + L)
  have h1 := qBinom_mul_qFac t (r := k + L) (s := k) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := qBinom_mul_qFac t (r := L + 2 * k) (s := k) (by omega)
  rw [show L + 2 * k - k = k + L by omega] at h2
  have h3 := qBinom_mul_qFac t (r := L + 2 * k) (s := L + k) (by omega)
  rw [show L + 2 * k - (L + k) = k by omega] at h3
  have hbin_symm : qBinom t (L + 2 * k) (L + k) = qBinom t (L + 2 * k) k := by
    have hden : qFac t (k + L) * qFac t k ≠ 0 :=
      (mul_pos (qFac_pos ht0 (k + L)) (qFac_pos ht0 k)).ne'
    apply mul_right_cancel₀ hden
    calc qBinom t (L + 2 * k) (L + k) * (qFac t (k + L) * qFac t k)
        = qBinom t (L + 2 * k) (L + k) * qFac t (L + k) * qFac t k := by
            rw [add_comm k L]; ring
      _ = qFac t (L + 2 * k) := h3
      _ = qBinom t (L + 2 * k) k * qFac t k * qFac t (k + L) := h2.symm
      _ = qBinom t (L + 2 * k) k * (qFac t (k + L) * qFac t k) := by ring
  have hkey :
      qFac t (k + L) * qBinom t (k + (k + L)) k =
        qFac t k * qBinom t (L + 2 * k) k * (qFac t L * qBinom t (k + L) k) := by
    have hfk : qFac t k ≠ 0 := (qFac_pos ht0 k).ne'
    apply mul_right_cancel₀ hfk
    have h4 := qBinom_mul_qFac t (r := k + (k + L)) (s := k) (by omega)
    rw [Nat.add_sub_cancel_left] at h4
    calc qFac t (k + L) * qBinom t (k + (k + L)) k * qFac t k
        = qBinom t (k + (k + L)) k * qFac t k * qFac t (k + L) := by ring
      _ = qFac t (k + (k + L)) := h4
      _ = qFac t (L + 2 * k) := by congr 1; omega
      _ = qBinom t (L + 2 * k) k * qFac t k * qFac t (k + L) := h2.symm
      _ = qFac t k * qBinom t (L + 2 * k) k *
            (qBinom t (k + L) k * qFac t k * qFac t L) := by rw [← h1]; ring
      _ = qFac t k * qBinom t (L + 2 * k) k * (qFac t L * qBinom t (k + L) k) * qFac t k := by
            ring
  have hleft : mallowsPartition q t (k + L) =
      qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k * qBinom t (L + 2 * k) k *
        mallowsPartition q t L := by
    rw [hZkL, hZL, pow_add]
    linear_combination (((q : ℝ) / qInt (k + 1) t) ^ k * ((q : ℝ) / qInt (k + 1) t) ^ L) * hkey
  refine ⟨hleft, ?_⟩
  rw [hbin_symm, add_comm L k]
  exact hleft

/-- Unnormalized `k`-hole building-number identity (`arXiv:1706.09526v1`, §3, eq. (21)). -/
theorem sum_buildingNumber_k_gap {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    (x y : List (Fin q)) :
    (∑ a : Fin k → Fin q, buildingNumber t (x ++ List.ofFn a ++ y)) =
      qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k *
        qBinom t (x.length + y.length + 2 * k) (x.length + k) *
        buildingNumber t x * buildingNumber t y := by
  induction hmn : x.length + y.length using Nat.strong_induction_on generalizing x y with
  | h mn ih =>
    by_cases hx0 : x = []
    · subst hx0; subst hmn
      simp only [List.nil_append, List.length_nil, zero_add, buildingNumber_nil, mul_one]
      have hcons := sum_mallowsColoring_cons_gap hq ht0 ht1 k y
      unfold mallowsColoring at hcons
      have hlen (a : Fin k → Fin q) : (List.ofFn a ++ y).length = k + y.length := by simp
      simp_rw [hlen, div_eq_mul_inv, ← Finset.sum_mul] at hcons
      have hZ1 := (mallowsPartition_pos hq ht0 ht1 (k + y.length)).ne'
      have hZ2 := (mallowsPartition_pos hq ht0 ht1 y.length).ne'
      have hmul : (∑ a : Fin k → Fin q, buildingNumber t (List.ofFn a ++ y)) *
          mallowsPartition q t y.length =
          buildingNumber t y * mallowsPartition q t (k + y.length) := by
        have h := congrArg (fun z => z * mallowsPartition q t (k + y.length) *
            mallowsPartition q t y.length) hcons
        have hl : (∑ a : Fin k → Fin q, buildingNumber t (List.ofFn a ++ y)) *
            (mallowsPartition q t (k + y.length))⁻¹ *
            mallowsPartition q t (k + y.length) * mallowsPartition q t y.length =
            (∑ a : Fin k → Fin q, buildingNumber t (List.ofFn a ++ y)) *
              mallowsPartition q t y.length := by
          rw [inv_mul_cancel_right₀ hZ1]
        have hr : buildingNumber t y * (mallowsPartition q t y.length)⁻¹ *
            mallowsPartition q t (k + y.length) * mallowsPartition q t y.length =
            buildingNumber t y * mallowsPartition q t (k + y.length) := by
          calc _ = buildingNumber t y * mallowsPartition q t (k + y.length) *
                  ((mallowsPartition q t y.length)⁻¹ * mallowsPartition q t y.length) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hZ2, mul_one]
        simpa only [hl, hr] using h
      apply mul_right_cancel₀ hZ2
      rw [hmul, (partition_ratio_k ht0 htune y.length).1]
      ring
    · by_cases hy0 : y = []
      · subst hy0; subst hmn
        simp only [List.append_nil, List.length_nil, add_zero, buildingNumber_nil, mul_one]
        have hsnoc := sum_mallowsColoring_snoc_gap hq ht0 ht1 k x
        unfold mallowsColoring at hsnoc
        have hlen (a : Fin k → Fin q) : (x ++ List.ofFn a).length = x.length + k := by simp
        simp_rw [hlen, div_eq_mul_inv, ← Finset.sum_mul] at hsnoc
        have hZ1 := (mallowsPartition_pos hq ht0 ht1 (x.length + k)).ne'
        have hZ2 := (mallowsPartition_pos hq ht0 ht1 x.length).ne'
        have hmul : (∑ a : Fin k → Fin q, buildingNumber t (x ++ List.ofFn a)) *
            mallowsPartition q t x.length =
            buildingNumber t x * mallowsPartition q t (x.length + k) := by
          have h := congrArg (fun z => z * mallowsPartition q t (x.length + k) *
              mallowsPartition q t x.length) hsnoc
          have hl : (∑ a : Fin k → Fin q, buildingNumber t (x ++ List.ofFn a)) *
              (mallowsPartition q t (x.length + k))⁻¹ *
              mallowsPartition q t (x.length + k) * mallowsPartition q t x.length =
              (∑ a : Fin k → Fin q, buildingNumber t (x ++ List.ofFn a)) *
                mallowsPartition q t x.length := by
            rw [inv_mul_cancel_right₀ hZ1]
          have hr : buildingNumber t x * (mallowsPartition q t x.length)⁻¹ *
              mallowsPartition q t (x.length + k) * mallowsPartition q t x.length =
              buildingNumber t x * mallowsPartition q t (x.length + k) := by
            calc _ = buildingNumber t x * mallowsPartition q t (x.length + k) *
                    ((mallowsPartition q t x.length)⁻¹ * mallowsPartition q t x.length) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hZ2, mul_one]
          simpa only [hl, hr] using h
        apply mul_right_cancel₀ hZ2
        rw [hmul, (partition_ratio_k ht0 htune x.length).2]
        ring
      · by_cases hch_x : ¬ x.IsChain (· ≠ ·)
        · rw [buildingNumber_eq_zero_of_not_isChain t hch_x]
          simp only [mul_zero, zero_mul]
          refine Finset.sum_eq_zero fun a _ => ?_
          apply buildingNumber_eq_zero_of_not_isChain t
          intro hfull
          apply hch_x
          rw [isChain_iff_adj_get] at hfull ⊢
          intro r hr
          have h1 := hfull r (by simp; omega)
          have hr1 : r < x.length := by omega
          have hg1 : ((x ++ List.ofFn a) ++ y).get ⟨r, by simp; omega⟩ = x.get ⟨r, hr1⟩ := by
            change ((x ++ List.ofFn a) ++ y)[r]'(by simp; omega) = x[r]'hr1
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hr1]
          have hg2 : ((x ++ List.ofFn a) ++ y).get ⟨r + 1, by simp; omega⟩ =
              x.get ⟨r + 1, hr⟩ := by
            change ((x ++ List.ofFn a) ++ y)[r + 1]'(by simp; omega) = x[r + 1]'hr
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hr]
          rwa [hg1, hg2] at h1
        · have hch_x' : x.IsChain (· ≠ ·) := Classical.not_not.mp hch_x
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
            have hr1 : r < y.length := by omega
            have hg1 : ((x ++ List.ofFn a) ++ y).get ⟨L + r, by simp [L]; omega⟩ =
                y.get ⟨r, hr1⟩ := by
              change ((x ++ List.ofFn a) ++ y)[L + r]'(by simp [L]; omega) = y[r]'hr1
              rw [List.getElem_append_right (by omega)]
              simp [L]
            have hg2 : ((x ++ List.ofFn a) ++ y).get ⟨L + r + 1, by simp [L]; omega⟩ =
                y.get ⟨r + 1, hr⟩ := by
              change ((x ++ List.ofFn a) ++ y)[L + r + 1]'(by simp [L]; omega) = y[r + 1]'hr
              rw [List.getElem_append_right (by simp [L]; omega)]
              have hsub : L + r + 1 - (x ++ List.ofFn a).length = r + 1 := by simp [L]; omega
              simp only [hsub]
            rwa [hg1, hg2] at h1
          · have hch_y' : y.IsChain (· ≠ ·) := Classical.not_not.mp hch_y
            set m := x.length
            set n := y.length
            have hxm : 0 < m := List.length_pos_iff.mpr hx0
            have hyn : 0 < n := List.length_pos_iff.mpr hy0
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have htot_len (a : Fin (k' + 1) → Fin q) :
                (x ++ List.ofFn a ++ y).length = (m + k' + n) + 1 := by
              simp [m, n]; omega
            set Sk := ∑ b : Fin k' → Fin q, buildingNumber t (x ++ List.ofFn b ++ y)
            have herase_eq_ofFn (r : Fin (k' + 1)) (b : Fin k' → Fin q) (c : Fin q) :
                (List.ofFn (r.insertNth c b)).eraseIdx r.val = List.ofFn b := by
              have hl : ((List.ofFn (r.insertNth c b)).eraseIdx r.val).length = k' := by
                rw [List.length_eraseIdx, List.length_ofFn]
                have hr_lt : r.val < k' + 1 := r.isLt
                simp only [hr_lt, ↓reduceIte, Nat.add_sub_cancel]
              apply List.ext_getElem (by rw [hl, List.length_ofFn])
              intro idx h1 h2
              have h2' : idx < k' := by simpa using h2
              rw [List.getElem_eraseIdx, List.getElem_ofFn]
              by_cases hlt : idx < r.val
              · simp only [hlt, ↓reduceDIte, List.getElem_ofFn]
                have hidx : (⟨idx, by omega⟩ : Fin (k' + 1)) =
                    r.succAbove ⟨idx, h2'⟩ := by
                  unfold Fin.succAbove
                  split_ifs with h
                  · rfl
                  · exact absurd hlt h
                rw [hidx, @Fin.insertNth_apply_succAbove _ (fun _ => Fin q)]
              · simp only [hlt, ↓reduceDIte, List.getElem_ofFn]
                have hidx : (⟨idx + 1, by omega⟩ : Fin (k' + 1)) =
                    r.succAbove ⟨idx, h2'⟩ := by
                  unfold Fin.succAbove
                  split_ifs with h
                  · exact absurd h hlt
                  · rfl
                rw [hidx, @Fin.insertNth_apply_succAbove _ (fun _ => Fin q)]
            let insertEquiv (r : Fin (k' + 1)) :
                (Fin k' → Fin q) × Fin q ≃ (Fin (k' + 1) → Fin q) :=
              { toFun := fun p => @Fin.insertNth _ (fun _ => Fin q) r p.2 p.1
                invFun := fun a => (fun i => a (r.succAbove i), a r)
                left_inv := fun p => by
                  dsimp
                  exact Prod.ext
                    (funext fun j =>
                      @Fin.insertNth_apply_succAbove _ (fun _ => Fin q) r p.2 p.1 j)
                    (@Fin.insertNth_apply_same _ (fun _ => Fin q) r p.2 p.1)
                right_inv := fun a => by
                  dsimp
                  funext j
                  by_cases hjr : j = r
                  · subst hjr
                    exact @Fin.insertNth_apply_same _ (fun _ => Fin q) j (a j)
                      (fun i => a (j.succAbove i))
                  · obtain ⟨z, rfl⟩ : ∃ z : Fin k', r.succAbove z = j := by
                      by_cases hlt : j.val < r.val
                      · refine ⟨⟨j.val, by omega⟩, ?_⟩
                        unfold Fin.succAbove
                        split_ifs with h
                        · rfl
                        · exact absurd hlt h
                      · refine ⟨⟨j.val - 1, by
                          have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                          omega⟩, ?_⟩
                        have hlt' : ¬ (j.val - 1 < r.val) := by
                          have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                          omega
                        unfold Fin.succAbove
                        split_ifs with h
                        · exact absurd h hlt'
                        · ext
                          simp only [Fin.val_succ]
                          have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                          omega
                    exact @Fin.insertNth_apply_succAbove _ (fun _ => Fin q) r (a r)
                      (fun i => a (r.succAbove i)) z }
            have herase_ofFn (r : Fin (k' + 1)) :
                (∑ a : Fin (k' + 1) → Fin q,
                  buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)) =
                (q : ℝ) * Sk := by
              rw [← (insertEquiv r).sum_comp, Fintype.sum_prod_type]
              change (∑ x_1 : Fin k' → Fin q, ∑ y_1 : Fin q,
                buildingNumber t
                  (x ++ (List.ofFn (@Fin.insertNth _ (fun _ => Fin q) r y_1 x_1)).eraseIdx r.val ++
                    y)) = _
              simp_rw [herase_eq_ofFn r]
              rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            have herase_ofFn_cond (r : Fin (k' + 1)) (c : Fin q) :
                (∑ a : Fin (k' + 1) → Fin q,
                  if a r = c then
                    buildingNumber t (x ++ (List.ofFn a).eraseIdx r.val ++ y)
                  else 0) = Sk := by
              rw [← (insertEquiv r).sum_comp, Fintype.sum_prod_type]
              change (∑ x_1 : Fin k' → Fin q, ∑ y_1 : Fin q,
                if @Fin.insertNth _ (fun _ => Fin q) r y_1 x_1 r = c then
                  buildingNumber t
                    (x ++ (List.ofFn (@Fin.insertNth _ (fun _ => Fin q) r y_1 x_1)).eraseIdx r.val ++
                      y)
                else 0) = Sk
              simp_rw [@Fin.insertNth_apply_same _ (fun _ => Fin q), herase_eq_ofFn r,
                Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
              rfl
            have herase_ofFn_adj (r : Fin k') :
                (∑ a : Fin (k' + 1) → Fin q,
                  if a r.castSucc = a r.succ then
                    buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                  else 0) = Sk := by
              rw [← (insertEquiv r.succ).sum_comp, Fintype.sum_prod_type]
              change (∑ x_1 : Fin k' → Fin q, ∑ y_1 : Fin q,
                if @Fin.insertNth _ (fun _ => Fin q) r.succ y_1 x_1 r.castSucc =
                    @Fin.insertNth _ (fun _ => Fin q) r.succ y_1 x_1 r.succ then
                  buildingNumber t
                    (x ++
                      (List.ofFn (@Fin.insertNth _ (fun _ => Fin q) r.succ y_1 x_1)).eraseIdx
                        r.succ.val ++ y)
                else 0) = Sk
              have hprev (b : Fin k' → Fin q) (d : Fin q) :
                  @Fin.insertNth _ (fun _ => Fin q) r.succ d b r.castSucc = b r := by
                have hcs : r.castSucc = r.succ.succAbove r := by
                  simp only [Fin.succAbove, r.castSucc_lt_succ, ↓reduceIte]
                rw [hcs, @Fin.insertNth_apply_succAbove _ (fun _ => Fin q)]
              simp_rw [@Fin.insertNth_apply_same _ (fun _ => Fin q), hprev, herase_eq_ofFn r.succ,
                Finset.sum_ite_eq]
              simp only [Finset.mem_univ, ↓reduceIte]
              rfl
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
                    (if x.get ⟨m - 1, by omega⟩ = a 0 then
                      t ^ (k' + n) * buildingNumber t (x ++ (List.ofFn a).eraseIdx 0 ++ y)
                    else 0) +
                    (∑ r : Fin k',
                      if a r.castSucc = a r.succ then
                        t ^ (k' + n - 1 - r.val) *
                          buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                      else 0) +
                    (if a (Fin.last k') = y.get ⟨0, hyn⟩ then
                      t ^ (n - 1) * buildingNumber t (x ++ (List.ofFn a).eraseIdx k' ++ y)
                    else 0)) := by
              set W := x ++ List.ofFn a ++ y
              have hWlen : W.length = (m + k' + n) + 1 := htot_len a
              rw [buildingNumber_rec_sub t W hWlen]
              congr 1
              · have hsplit1 :
                    (∑ idx : Fin ((m + k' + n) + 1),
                      t ^ (m + k' + n - idx.val) * buildingNumber t (W.eraseIdx idx.val)) =
                    ∑ idx ∈ Finset.range (m + (k' + 1) + n),
                      t ^ (m + k' + n - idx) * buildingNumber t (W.eraseIdx idx) := by
                  rw [← Fin.sum_univ_eq_sum_range
                    (fun idx => t ^ (m + k' + n - idx) * buildingNumber t (W.eraseIdx idx))]
                  have heq_len : (m + k' + n) + 1 = m + (k' + 1) + n := by omega
                  exact Fintype.sum_equiv (finCongr heq_len) _ _ fun _ => rfl
                rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add]
                congr 1
                · congr 1
                  · rw [Fin.sum_univ_eq_sum_range
                      (fun idx => t ^ (k' + 1 + n) * (t ^ (m - 1 - idx) *
                        buildingNumber t ((x.eraseIdx idx) ++ List.ofFn a ++ y)))]
                    refine Finset.sum_congr rfl fun idx hidx => ?_
                    have hlt : idx < m := Finset.mem_range.mp hidx
                    have hlt1 : idx < (x ++ List.ofFn a).length := by simp; omega
                    have her : W.eraseIdx idx = (x.eraseIdx idx) ++ List.ofFn a ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length hlt1 y,
                        List.eraseIdx_append_of_lt_length hlt (List.ofFn a)]
                    rw [her, ← mul_assoc, ← pow_add,
                      show (k' + 1 + n) + (m - 1 - idx) = m + k' + n - idx by omega]
                  · rw [Fin.sum_univ_eq_sum_range
                      (fun r => t ^ (k' + n - r) *
                        buildingNumber t (x ++ (List.ofFn a).eraseIdx r ++ y))]
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hlt : r < k' + 1 := Finset.mem_range.mp hr
                    have hlt1 : m + r < (x ++ List.ofFn a).length := by simp [m]; omega
                    have hle1 : x.length ≤ m + r := by simp [m]
                    have her : W.eraseIdx (m + r) = x ++ (List.ofFn a).eraseIdx r ++ y := by
                      dsimp only [W]
                      rw [List.eraseIdx_append_of_lt_length hlt1 y,
                        List.eraseIdx_append_of_length_le hle1,
                        show m + r - x.length = r by simp [m]]
                    rw [her, show m + k' + n - (m + r) = k' + n - r by omega]
                · rw [Fin.sum_univ_eq_sum_range
                    (fun idx => t ^ (n - 1 - idx) *
                      buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx idx)))]
                  refine Finset.sum_congr rfl fun idx hidx => ?_
                  have hle1 : (x ++ List.ofFn a).length ≤ m + (k' + 1) + idx := by simp [m]
                  have her : W.eraseIdx (m + (k' + 1) + idx) =
                      x ++ List.ofFn a ++ (y.eraseIdx idx) := by
                    dsimp only [W]
                    rw [List.eraseIdx_append_of_length_le hle1,
                      show m + (k' + 1) + idx - (x ++ List.ofFn a).length = idx by simp [m]]
                  rw [her, show m + k' + n - (m + (k' + 1) + idx) = n - 1 - idx by omega]
              · congr 1
                let dupTerm (j : ℕ) : ℝ :=
                  if hj : j + 1 < W.length then
                    if W[j]'(by omega) = W[j + 1]'hj then
                      t ^ (m + k' + n - 1 - j) * buildingNumber t (W.eraseIdx (j + 1))
                    else 0
                  else 0
                trans (∑ j ∈ Finset.range (m + k' + n), dupTerm j)
                · rw [← Fin.sum_univ_eq_sum_range dupTerm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hj_lt : j.val + 1 < W.length := by omega
                  dsimp only [dupTerm]
                  simp only [hj_lt, ↓reduceDIte]
                  split_ifs <;> simp_all
                rw [Finset.sum_range_add, Finset.sum_range_add]
                congr 1
                · congr 1
                  · conv_lhs => rw [show m = (m - 1) + 1 by omega]
                    rw [Finset.sum_range_succ]
                    have hinit0 : ∑ j ∈ Finset.range (m - 1), dupTerm j = 0 := by
                      refine Finset.sum_eq_zero fun j hj => ?_
                      have hlt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
                      have hjW : j + 1 < W.length := by omega
                      dsimp only [dupTerm]
                      simp only [hjW, ↓reduceDIte]
                      have hg1 : W[j]'(by omega) = x[j]'(by omega) := by
                        dsimp only [W]
                        rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_left (by omega)]
                      have hg2 : W[j + 1]'hjW = x[j + 1]'hlt := by
                        dsimp only [W]
                        rw [List.getElem_append_left (by simp; omega),
                          List.getElem_append_left hlt]
                      rw [hg1, hg2]
                      have hne := (isChain_iff_adj_get.mp hch_x') j hlt
                      split_ifs with heq
                      · exact absurd heq hne
                      · rfl
                    rw [hinit0, zero_add]
                    have hmW : (m - 1) + 1 < W.length := by omega
                    dsimp only [dupTerm]
                    simp only [hmW, ↓reduceDIte]
                    have hg1 : W[m - 1]'(by omega) = x.get ⟨m - 1, by omega⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_left (by simp [m]; omega),
                        List.getElem_append_left (by omega)]
                      rfl
                    have hg2 : W[(m - 1) + 1]'hmW = a 0 := by
                      have heqm : (m - 1) + 1 = m := by omega
                      change W[(m - 1) + 1]'hmW = a 0
                      have hsub : W[m]'(by omega) = a 0 := by
                        dsimp only [W]
                        rw [List.getElem_append_left (by simp [m]),
                          List.getElem_append_right (le_refl m)]
                        simp [m]
                      simpa [heqm] using hsub
                    have her0 : W.eraseIdx ((m - 1) + 1) =
                        x ++ (List.ofFn a).eraseIdx 0 ++ y := by
                      dsimp only [W]
                      have hlt1 : m < (x ++ List.ofFn a).length := by simp [m]
                      rw [show (m - 1) + 1 = m by omega,
                        List.eraseIdx_append_of_lt_length hlt1 y,
                        List.eraseIdx_append_of_length_le (le_refl m),
                        Nat.sub_self]
                    rw [hg1, hg2, her0,
                      show m + k' + n - 1 - (m - 1) = k' + n by omega]
                  · let midTerm (r : ℕ) : ℝ :=
                      if hr : r < k' then
                        if a ⟨r, by omega⟩ = a ⟨r + 1, by omega⟩ then
                          t ^ (k' + n - 1 - r) *
                            buildingNumber t (x ++ (List.ofFn a).eraseIdx (r + 1) ++ y)
                        else 0
                      else 0
                    have hmid_eq :
                        (∑ r : Fin k',
                          if a r.castSucc = a r.succ then
                            t ^ (k' + n - 1 - r.val) *
                              buildingNumber t (x ++ (List.ofFn a).eraseIdx r.succ.val ++ y)
                          else 0) =
                        ∑ r ∈ Finset.range k', midTerm r := by
                      rw [← Fin.sum_univ_eq_sum_range midTerm]
                      refine Finset.sum_congr rfl fun r _ => ?_
                      dsimp only [midTerm]
                      simp only [r.isLt, ↓reduceDIte]
                      rfl
                    rw [hmid_eq]
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hlt : r < k' := Finset.mem_range.mp hr
                    have hrW : m + r + 1 < W.length := by omega
                    dsimp only [dupTerm, midTerm]
                    simp only [hlt, hrW, ↓reduceDIte]
                    have hg1 : W[m + r]'(by omega) = a ⟨r, by omega⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_left
                        (by simp only [List.length_append, List.length_ofFn]; omega),
                        List.getElem_append_right (by omega), List.getElem_ofFn]
                      congr 1; ext; dsimp [m]; omega
                    have hg2 : W[m + r + 1]'hrW = a ⟨r + 1, by omega⟩ := by
                      dsimp only [W]
                      rw [List.getElem_append_left
                        (by simp only [List.length_append, List.length_ofFn]; omega),
                        List.getElem_append_right (by omega), List.getElem_ofFn]
                      congr 1; ext; dsimp [m]; omega
                    have her1 : W.eraseIdx (m + r + 1) =
                        x ++ (List.ofFn a).eraseIdx (r + 1) ++ y := by
                      dsimp only [W]
                      have hlt1 : m + r + 1 < (x ++ List.ofFn a).length := by
                        simp only [List.length_append, List.length_ofFn]; omega
                      have hle1 : x.length ≤ m + r + 1 := by omega
                      rw [List.eraseIdx_append_of_lt_length hlt1 y,
                        List.eraseIdx_append_of_length_le hle1,
                        show m + r + 1 - x.length = r + 1 by omega]
                    rw [hg1, hg2, her1,
                      show m + k' + n - 1 - (m + r) = k' + n - 1 - r by omega]
                · conv_lhs => rw [show n = 1 + (n - 1) by omega]
                  rw [Finset.sum_range_add, Finset.sum_range_one]
                  have htail0 : ∑ r ∈ Finset.range (n - 1), dupTerm (m + k' + (1 + r)) = 0 := by
                    refine Finset.sum_eq_zero fun r hr => ?_
                    have hlt : r + 1 < n := by have := Finset.mem_range.mp hr; omega
                    have hrW : m + k' + (1 + r) + 1 < W.length := by omega
                    dsimp only [dupTerm]
                    simp only [hrW, ↓reduceDIte]
                    have hg1 : W[m + k' + (1 + r)]'(by omega) = y[r]'(by omega) := by
                      dsimp only [W]
                      rw [List.getElem_append_right
                        (by simp only [List.length_append, List.length_ofFn]; omega)]
                      have hsub : m + k' + (1 + r) - (x ++ List.ofFn a).length = r := by
                        simp only [List.length_append, List.length_ofFn]; omega
                      simp only [hsub]
                    have hg2 : W[m + k' + (1 + r) + 1]'hrW = y[r + 1]'hlt := by
                      dsimp only [W]
                      rw [List.getElem_append_right
                        (by simp only [List.length_append, List.length_ofFn]; omega)]
                      have hsub : m + k' + (1 + r) + 1 - (x ++ List.ofFn a).length = r + 1 := by
                        simp only [List.length_append, List.length_ofFn]; omega
                      simp only [hsub]
                    rw [hg1, hg2]
                    have hne := (isChain_iff_adj_get.mp hch_y') r hlt
                    split_ifs with heq
                    · exact absurd heq hne
                    · rfl
                  rw [htail0, add_zero]
                  have h0W : m + k' + 0 + 1 < W.length := by omega
                  dsimp only [dupTerm]
                  simp only [h0W, ↓reduceDIte]
                  have hg1 : W[m + k' + 0]'(by omega) = a (Fin.last k') := by
                    dsimp only [W]
                    rw [List.getElem_append_left
                      (by simp only [List.length_append, List.length_ofFn]; omega),
                      List.getElem_append_right (by omega), List.getElem_ofFn]
                    congr 1; ext; dsimp [m, Fin.last]; omega
                  have hg2 : W[m + k' + 0 + 1]'h0W = y.get ⟨0, hyn⟩ := by
                    dsimp only [W]
                    rw [List.getElem_append_right
                      (by simp only [List.length_append, List.length_ofFn]; omega)]
                    have hsub : m + k' + 0 + 1 - (x ++ List.ofFn a).length = 0 := by
                      simp only [List.length_append, List.length_ofFn]; omega
                    simp only [hsub]; rfl
                  rw [hg1, hg2, show m + k' + n - 1 - (m + k' + 0) = n - 1 by omega]
                  split_ifs with heq
                  · congr 1
                    have hle_xa : (x ++ List.ofFn a).length ≤ m + k' + 0 + 1 := by
                      simp only [List.length_append, List.length_ofFn]; omega
                    have hsub_xa : m + k' + 0 + 1 - (x ++ List.ofFn a).length = 0 := by
                      simp only [List.length_append, List.length_ofFn]; omega
                    have hof_last :
                        (List.ofFn a).eraseIdx k' ++ [a (Fin.last k')] = List.ofFn a := by
                      have hlen_e : ((List.ofFn a).eraseIdx k').length = k' := by
                        rw [List.length_eraseIdx, List.length_ofFn]
                        have hk_lt : k' < k' + 1 := Nat.lt_succ_self k'
                        simp only [hk_lt, ↓reduceIte, Nat.add_sub_cancel]
                      apply List.ext_getElem
                        (by rw [List.length_append, hlen_e, List.length_singleton, List.length_ofFn])
                      intro idx h1 h2
                      by_cases hlt : idx < k'
                      · rw [List.getElem_append_left (by omega), List.getElem_eraseIdx]
                        simp only [hlt, ↓reduceDIte]
                      · have hidx_eq : idx = k' := by rw [List.length_ofFn] at h2; omega
                        subst hidx_eq
                        rw [List.getElem_append_right (by omega)]
                        simp only [hlen_e, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
                        rfl
                    dsimp only [W]
                    rw [List.eraseIdx_append_of_length_le hle_xa, hsub_xa]
                    obtain ⟨y0, ys, hy_eq⟩ := List.exists_cons_of_ne_nil hy0
                    have hy0_eq : y.get ⟨0, hyn⟩ = y0 := by simp [hy_eq]
                    conv_lhs => rw [← hof_last, heq, hy0_eq]
                    rw [hy_eq]
                    simp only [List.eraseIdx_zero, List.tail_cons, List.append_assoc,
                      List.singleton_append]
                  · rfl
            have hsum_rec :
                (∑ a : Fin (k' + 1) → Fin q, buildingNumber t (x ++ List.ofFn a ++ y)) =
                  t ^ (k' + 1 + n) *
                    (∑ i : Fin m, t ^ (m - 1 - i.val) *
                      ∑ a : Fin (k' + 1) → Fin q,
                        buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y)) +
                  (∑ i : Fin n, t ^ (n - 1 - i.val) *
                    ∑ a : Fin (k' + 1) → Fin q,
                      buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) := by
              simp_rw [hpoint]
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
                  rw [← Finset.sum_range_reflect,
                    Fin.sum_univ_eq_sum_range (fun r => t ^ (k' - r))]
                  rfl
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
                rcases eq_or_ne (a 0) (x.get ⟨m - 1, by omega⟩) with h | h
                · simp only [h, ↓reduceIte, Fin.val_zero]
                · have hs : x.get ⟨m - 1, by omega⟩ ≠ a 0 := Ne.symm h
                  simp only [h, hs, ↓reduceIte, mul_zero]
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
                  have hexp : t ^ (k' + n - 1 - r.val) =
                      t ^ (n - 1) * t * t ^ (k' - 1 - r.val) := by
                    rw [← pow_succ, ← pow_add]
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
                  rw [← Finset.sum_range_reflect,
                    Fin.sum_univ_eq_sum_range (fun r => t ^ (k' - 1 - r))]
                rw [hrev_sum]; ring
              have hd_right :
                  (∑ a : Fin (k' + 1) → Fin q,
                    if a (Fin.last k') = y.get ⟨0, hyn⟩ then
                      t ^ (n - 1) * buildingNumber t (x ++ (List.ofFn a).eraseIdx k' ++ y)
                    else 0) = t ^ (n - 1) * Sk := by
                have hc := herase_ofFn_cond (Fin.last k') (y.get ⟨0, hyn⟩)
                rw [← hc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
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
                  rw [qInt_succ (k' + 1) t, qInt_succ' k' t]
                linear_combination t ^ (n - 1) * htune + (1 + t) * t ^ (n - 1) * hq2
              linear_combination Sk * hkill
            rw [hsum_rec]
            have hx_ih (i : Fin m) :
                (∑ a : Fin (k' + 1) → Fin q,
                  buildingNumber t ((x.eraseIdx i.val) ++ List.ofFn a ++ y)) =
                qFac t (k' + 1) * ((q : ℝ) / qInt (k' + 2) t) ^ (k' + 1) *
                  qBinom t (m - 1 + n + 2 * (k' + 1)) (m - 1 + (k' + 1)) *
                  buildingNumber t (x.eraseIdx i.val) * buildingNumber t y := by
              have hle : (x.eraseIdx i.val).length = m - 1 := by
                rw [List.length_eraseIdx]
                have hi_lt : i.val < x.length := i.isLt
                simp only [hi_lt, ↓reduceIte]; rfl
              rw [ih ((m - 1) + n) (by omega) (x.eraseIdx i.val) y (by rw [hle]), hle,
                show k' + 1 + 1 = k' + 2 by rfl]
            have hy_ih (i : Fin n) :
                (∑ a : Fin (k' + 1) → Fin q,
                  buildingNumber t (x ++ List.ofFn a ++ (y.eraseIdx i.val))) =
                qFac t (k' + 1) * ((q : ℝ) / qInt (k' + 2) t) ^ (k' + 1) *
                  qBinom t (m + (n - 1) + 2 * (k' + 1)) (m + (k' + 1)) *
                  buildingNumber t x * buildingNumber t (y.eraseIdx i.val) := by
              have hle : (y.eraseIdx i.val).length = n - 1 := by
                rw [List.length_eraseIdx]
                have hi_lt : i.val < y.length := i.isLt
                simp only [hi_lt, ↓reduceIte]; rfl
              rw [ih (m + (n - 1)) (by omega) x (y.eraseIdx i.val) (by rw [hle])]
            simp_rw [hx_ih, hy_ih]
            have hbx : (∑ i : Fin m, t ^ (m - 1 - i.val) * buildingNumber t (x.eraseIdx i.val)) =
                buildingNumber t x := by
              have hr := buildingNumber_rec t x (n := m - 1) (by omega)
              simp only [hch_x', ↓reduceIte] at hr
              rw [hr]
              exact (Fintype.sum_equiv (finCongr (show m = m - 1 + 1 by omega)) _ _ fun _ => rfl)
            have hby : (∑ i : Fin n, t ^ (n - 1 - i.val) * buildingNumber t (y.eraseIdx i.val)) =
                buildingNumber t y := by
              have hr := buildingNumber_rec t y (n := n - 1) (by omega)
              simp only [hch_y', ↓reduceIte] at hr
              rw [hr]
              exact (Fintype.sum_equiv (finCongr (show n = n - 1 + 1 by omega)) _ _ fun _ => rfl)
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
            rw [← hmn]
            dsimp only [m, n, Cst] at hpas ⊢
            rw [show k' + 1 + 1 = k' + 2 by omega, hpas]
            ring

/-- Holroyd–Hutchcroft–Levy Proposition 18 (`arXiv:1706.09526v1`, §3, `k`-dependence on `ℤ`). -/
theorem sum_mallowsColoring_k_gap {k q : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (htune : (q : ℝ) * t * qInt k t = (1 + t) * qInt (k + 1) t)
    (x y : List (Fin q)) :
    (∑ a : Fin k → Fin q, mallowsColoring q t (x ++ List.ofFn a ++ y)) =
      mallowsColoring q t x * mallowsColoring q t y := by
  set m := x.length
  set n := y.length
  have hlen (a : Fin k → Fin q) : (x ++ List.ofFn a ++ y).length = m + k + n := by
    simp [m, n]; omega
  set C := qFac t k * ((q : ℝ) / qInt (k + 1) t) ^ k * qBinom t (m + n + 2 * k) (m + k)
  have hratio :
      C * mallowsPartition q t m * mallowsPartition q t n =
      mallowsPartition q t (m + k + n) := by
    dsimp only [C]
    rw [mallowsPartition_tuned ht0 htune m,
        mallowsPartition_tuned ht0 htune n,
        mallowsPartition_tuned ht0 htune (m + k + n)]
    have hpow : ((q : ℝ) / qInt (k + 1) t) ^ (m + k + n) =
        ((q : ℝ) / qInt (k + 1) t) ^ k * ((q : ℝ) / qInt (k + 1) t) ^ m *
          ((q : ℝ) / qInt (k + 1) t) ^ n := by
      rw [pow_add, pow_add]; ring
    rw [hpow]
    have hfac_eq :
        qFac t k * qBinom t (m + n + 2 * k) (m + k) *
          (qFac t m * qBinom t (k + m) k) * (qFac t n * qBinom t (k + n) k) =
        qFac t (m + k + n) * qBinom t (k + (m + k + n)) k := by
      have hden : qFac t k * qFac t k ≠ 0 :=
        (mul_pos (qFac_pos ht0 k) (qFac_pos ht0 k)).ne'
      apply mul_right_cancel₀ hden
      have h1 := qBinom_mul_qFac t (r := k + m) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h1
      have h2 := qBinom_mul_qFac t (r := k + n) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h2
      have h3 := qBinom_mul_qFac t (r := m + n + 2 * k) (s := m + k) (by omega)
      rw [show m + n + 2 * k - (m + k) = k + n by omega] at h3
      have h4 := qBinom_mul_qFac t (r := k + (m + k + n)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at h4
      calc qFac t k * qBinom t (m + n + 2 * k) (m + k) *
            (qFac t m * qBinom t (k + m) k) * (qFac t n * qBinom t (k + n) k) *
            (qFac t k * qFac t k)
          = qFac t k * qBinom t (m + n + 2 * k) (m + k) *
              (qBinom t (k + m) k * qFac t k * qFac t m) *
              (qBinom t (k + n) k * qFac t k * qFac t n) := by ring
        _ = qFac t k * (qBinom t (m + n + 2 * k) (m + k) * qFac t (m + k) * qFac t (k + n)) := by
              rw [h1, h2, show k + m = m + k by omega]; ring
        _ = qFac t k * qFac t (m + n + 2 * k) := by rw [h3]
        _ = qFac t k * qFac t (k + (m + k + n)) := by congr 2; omega
        _ = qFac t k * (qBinom t (k + (m + k + n)) k * qFac t k * qFac t (m + k + n)) := by
              rw [h4]
        _ = qFac t (m + k + n) * qBinom t (k + (m + k + n)) k * (qFac t k * qFac t k) := by
              ring
    linear_combination (((q : ℝ) / qInt (k + 1) t) ^ k *
      ((q : ℝ) / qInt (k + 1) t) ^ m * ((q : ℝ) / qInt (k + 1) t) ^ n) * hfac_eq
  unfold mallowsColoring
  simp_rw [hlen, div_eq_mul_inv, ← Finset.sum_mul, sum_buildingNumber_k_gap hk hq ht0 ht1 htune]
  change (C * buildingNumber t x * buildingNumber t y) * (mallowsPartition q t (m + k + n))⁻¹ =
    buildingNumber t x * (mallowsPartition q t m)⁻¹ *
      (buildingNumber t y * (mallowsPartition q t n)⁻¹)
  have hZm := (mallowsPartition_pos hq ht0 ht1 m).ne'
  have hZn := (mallowsPartition_pos hq ht0 ht1 n).ne'
  have hZtot := (mallowsPartition_pos hq ht0 ht1 (m + k + n)).ne'
  have hCne : C ≠ 0 := by
    intro hC0
    apply hZtot
    rw [← hratio, hC0, zero_mul, zero_mul]
  rw [← hratio, mul_inv, mul_inv]
  field_simp [hCne, hZm, hZn]

end TruthMines.Results.CycleColoring
