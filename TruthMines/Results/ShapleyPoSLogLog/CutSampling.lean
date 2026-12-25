module

public import TruthMines.Results.ShapleyPoSLogLog.BourgainRouting

/-!
# Karger Cut Counting and Multi-Color Cut Sampling

This module proves:
1. `karger_cut_count_choose` and `karger_cut_count`: in a finite integer-weighted undirected graph
   with minimum cut at least `B ≥ 1`, the number of proper nonempty cuts of weight at most `α * B`
   (`α ≥ 1`) is at most `2 ^ (2 * α) * (Fintype.card U).choose (2 * α)` whenever
   `2 * α ≤ Fintype.card U` (`karger_cut_count_choose`), and unconditionally at most
   `(2 * max 1 (Fintype.card U)) ^ (2 * α)` for all `|U|` (`karger_cut_count`).
2. `binomial_lower_tail_card`: under uniform `q`-coloring of a finite set `E`, the fraction of
   colorings assigning a given color `r` to fewer than `|M| / (2 * q)` elements of `M ⊆ E`
   is at most `exp (- |M| / (8 * q))`.
3. `exists_cut_preserving_coloring`: for any finite collection of leaves whose fixed+movable cut
   weights are all `≥ B` with `B ≥ 128 * q * K`, there exists a `q`-coloring `col : E_mov → Fin q`
   such that for every leaf `ℓ`, every color `r : Fin q`, and every cut `A`,
   `B * fixCut(ℓ, A) + 2 * q * sampledMovCut(ℓ, col, r, A) ≥ movCut(ℓ, A)`.
-/

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

section CutWeight

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Predicate that a Sym2 pair `e` crosses a subset `A : Finset U`. -/
def sym2Crosses (A : Finset U) (e : Sym2 U) : Prop :=
  Sym2.lift ⟨fun x y ↦ (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A), fun x y ↦ by
    apply propext; constructor <;> (rintro (h | h) <;> [exact Or.inr h; exact Or.inl h])⟩ e

noncomputable instance instDecidableSym2Crosses (A : Finset U) (e : Sym2 U) :
    Decidable (sym2Crosses A e) :=
  Classical.propDecidable (sym2Crosses A e)

omit [Fintype U] [DecidableEq U] in
@[simp]
lemma sym2Crosses_mk (A : Finset U) (x y : U) :
    sym2Crosses A s(x, y) ↔ (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := Iff.rfl

omit [Fintype U] [DecidableEq U] in
lemma sym2Crosses_not_diag (A : Finset U) {e : Sym2 U} (h : sym2Crosses A e) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [sym2Crosses_mk] at h
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

omit [Fintype U] [DecidableEq U] in
lemma sym2Crosses_empty (e : Sym2 U) : ¬ sym2Crosses (∅ : Finset U) e := by
  induction e using Sym2.ind with
  | _ x y => simp

omit [DecidableEq U] in
lemma sym2Crosses_univ (e : Sym2 U) : ¬ sym2Crosses (Finset.univ : Finset U) e := by
  induction e using Sym2.ind with
  | _ x y => simp

/-- Integer weight of a cut `A : Finset U` under edge weights `w : Sym2 U → ℕ`. -/
noncomputable def natCutWeight (w : Sym2 U → ℕ) (A : Finset U) : ℕ :=
  ∑ e ∈ nonDiagSym2 U, if sym2Crosses A e then w e else 0

/-- Total integer weight of all non-diagonal edges. -/
def totalEdgeWeight (w : Sym2 U → ℕ) : ℕ :=
  ∑ e ∈ nonDiagSym2 U, w e

lemma natCutWeight_le_totalEdgeWeight (w : Sym2 U → ℕ) (A : Finset U) :
    natCutWeight w A ≤ totalEdgeWeight w := by
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs <;> omega

lemma natCutWeight_singleton_eq (w : Sym2 U → ℕ) (v : U) :
    natCutWeight w {v} = ∑ e ∈ nonDiagSym2 U, if v ∈ e then w e else 0 := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by
      have := (Finset.mem_filter.mp he).2
      rwa [Sym2.mk_isDiag_iff] at this
    by_cases hvx : v = x
    · subst hvx
      have h1 : sym2Crosses {v} s(v, y) := by simp [hxy.symm]
      have h2 : v ∈ s(v, y) := by simp
      simp [h1, h2]
    · by_cases hvy : v = y
      · subst hvy
        have h1 : sym2Crosses {v} s(x, v) := by simp [hxy]
        have h2 : v ∈ s(x, v) := by simp
        simp [h1, h2]
      · have h1 : ¬ sym2Crosses {v} s(x, y) := by
          simp [Ne.symm hvx, Ne.symm hvy]
        have h2 : v ∉ s(x, y) := by simp [hvx, hvy]
        simp [h1, h2]

/-- Handshaking lemma: sum of singleton cut weights equals `2 * totalEdgeWeight w`. -/
lemma sum_natCutWeight_singleton (w : Sym2 U → ℕ) :
    ∑ v : U, natCutWeight w {v} = 2 * totalEdgeWeight w := by
  simp_rw [natCutWeight_singleton_eq]
  rw [Finset.sum_comm, totalEdgeWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by
      have := (Finset.mem_filter.mp he).2
      rwa [Sym2.mk_isDiag_iff] at this
    have hfilt : (Finset.univ.filter fun v : U ↦ v ∈ s(x, y)) = {x, y} := by
      ext v
      simp [Sym2.mem_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hxy]
    ring

lemma two_mul_totalEdgeWeight_ge (w : Sym2 U → ℕ) (B : ℕ)
    (hmin : ∀ A : Finset U, A.Nonempty → A ≠ Finset.univ → B ≤ natCutWeight w A)
    (hcard : 2 ≤ Fintype.card U) :
    Fintype.card U * B ≤ 2 * totalEdgeWeight w := by
  rw [← sum_natCutWeight_singleton w]
  calc Fintype.card U * B = ∑ _v : U, B := by simp
    _ ≤ ∑ v : U, natCutWeight w {v} := by
        refine Finset.sum_le_sum fun v _ ↦ hmin {v} (Finset.singleton_nonempty v) ?_
        intro hEq
        have hc : ({v} : Finset U).card = Fintype.card U := by
          rw [hEq, Finset.card_univ]
        rw [Finset.card_singleton] at hc
        omega

end CutWeight

section KargerContraction

/-- Contraction map merging `y` into `x`, targeting the subtype `{v : U // v ≠ y}`. -/
def contractMap {U : Type*} [DecidableEq U] (x y : U) (hxy : x ≠ y) (v : U) : {u : U // u ≠ y} :=
  if h : v = y then ⟨x, hxy⟩ else ⟨v, h⟩

lemma contractMap_y {U : Type*} [DecidableEq U] (x y : U) (hxy : x ≠ y) :
    contractMap x y hxy y = ⟨x, hxy⟩ := by
  simp [contractMap]

lemma contractMap_surj {U : Type*} [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (u : {v : U // v ≠ y}) : contractMap x y hxy u.1 = u := by
  simp [contractMap, u.2]

/-- Pullback of a subset `A'` of `{v : U // v ≠ y}` along `contractMap x y hxy`. -/
def pullBackCut {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (A' : Finset {v : U // v ≠ y}) : Finset U :=
  Finset.univ.filter fun v ↦ contractMap x y hxy v ∈ A'

lemma mem_pullBackCut {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (A' : Finset {v : U // v ≠ y}) (v : U) :
    v ∈ pullBackCut x y hxy A' ↔ contractMap x y hxy v ∈ A' := by
  simp [pullBackCut]

lemma pullBackCut_nonempty {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    {A' : Finset {v : U // v ≠ y}} (hne : A'.Nonempty) :
    (pullBackCut x y hxy A').Nonempty := by
  rcases hne with ⟨u, hu⟩
  exact ⟨u.1, by rwa [mem_pullBackCut, contractMap_surj]⟩

lemma pullBackCut_ne_univ {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    {A' : Finset {v : U // v ≠ y}} (hne : A' ≠ Finset.univ) :
    pullBackCut x y hxy A' ≠ Finset.univ := by
  intro hEq
  apply hne
  ext u
  simp only [Finset.mem_univ, iff_true]
  have hmem : u.1 ∈ pullBackCut x y hxy A' := by rw [hEq]; exact Finset.mem_univ _
  rwa [mem_pullBackCut, contractMap_surj] at hmem

lemma pullBackCut_surj_of_not_cross {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (A : Finset U) (hnc : ¬ sym2Crosses A s(x, y)) :
    ∃ A' : Finset {v : U // v ≠ y}, pullBackCut x y hxy A' = A ∧
      (A.Nonempty → A'.Nonempty) ∧ (A ≠ Finset.univ → A' ≠ Finset.univ) := by
  refine ⟨Finset.univ.filter (fun u : {v : U // v ≠ y} ↦ u.1 ∈ A), ?_, ?_, ?_⟩
  · ext v
    rw [mem_pullBackCut, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hvy : v = y
    · subst hvy
      rw [contractMap_y]
      rw [sym2Crosses_mk] at hnc
      tauto
    · simp [contractMap, hvy]
  · rintro ⟨v, hv⟩
    refine ⟨contractMap x y hxy v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_cases hvy : v = y
    · subst hvy
      rw [contractMap_y]
      rw [sym2Crosses_mk] at hnc
      tauto
    · simp [contractMap, hvy, hv]
  · intro hne hEq
    apply hne
    ext v
    simp only [Finset.mem_univ, iff_true]
    have hmem : contractMap x y hxy v ∈ Finset.univ.filter (fun u : {v : U // v ≠ y} ↦ u.1 ∈ A) := by
      rw [hEq]; exact Finset.mem_univ _
    have hv' : (contractMap x y hxy v).1 ∈ A := (Finset.mem_filter.mp hmem).2
    by_cases hvy : v = y
    · subst hvy
      rw [contractMap_y] at hv'
      rw [sym2Crosses_mk] at hnc
      tauto
    · simpa [contractMap, hvy] using hv'

/-- Edge weights on the contracted vertex set `{v : U // v ≠ y}`. -/
def contractedWeight {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (w : Sym2 U → ℕ) (e' : Sym2 {v : U // v ≠ y}) : ℕ :=
  ∑ e ∈ nonDiagSym2 U, if Sym2.map (contractMap x y hxy) e = e' then w e else 0

lemma sym2Crosses_pullBack_iff {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (A' : Finset {v : U // v ≠ y}) (e : Sym2 U) :
    sym2Crosses (pullBackCut x y hxy A') e ↔
      sym2Crosses A' (Sym2.map (contractMap x y hxy) e) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp [sym2Crosses_mk, mem_pullBackCut]

lemma natCutWeight_contracted {U : Type*} [Fintype U] [DecidableEq U] (x y : U) (hxy : x ≠ y)
    (w : Sym2 U → ℕ) (A' : Finset {v : U // v ≠ y}) :
    natCutWeight (contractedWeight x y hxy w) A' =
      natCutWeight w (pullBackCut x y hxy A') := by
  unfold natCutWeight contractedWeight
  have h1 : ∀ e' ∈ nonDiagSym2 {v : U // v ≠ y},
      (if sym2Crosses A' e' then
        ∑ e ∈ nonDiagSym2 U, if Sym2.map (contractMap x y hxy) e = e' then w e else 0
      else 0) =
      ∑ e ∈ nonDiagSym2 U,
        if sym2Crosses A' e' ∧ Sym2.map (contractMap x y hxy) e = e' then w e else 0 := by
    intro e' _
    by_cases h : sym2Crosses A' e' <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hcross : sym2Crosses A' (Sym2.map (contractMap x y hxy) e)
  · have hnd : Sym2.map (contractMap x y hxy) e ∈ nonDiagSym2 {v : U // v ≠ y} :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sym2Crosses_not_diag A' hcross⟩
    have hsum : (∑ e' ∈ nonDiagSym2 {v : U // v ≠ y},
        if sym2Crosses A' e' ∧ Sym2.map (contractMap x y hxy) e = e' then w e else 0) = w e := by
      rw [Finset.sum_eq_single (Sym2.map (contractMap x y hxy) e)]
      · simp [hcross]
      · intro e' _ hne
        simp [Ne.symm hne]
      · intro hnot; exact absurd hnd hnot
    rw [hsum, ite_eq_left ((sym2Crosses_pullBack_iff x y hxy A' e).mpr hcross)]
  · have hsum : (∑ e' ∈ nonDiagSym2 {v : U // v ≠ y},
        if sym2Crosses A' e' ∧ Sym2.map (contractMap x y hxy) e = e' then w e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e' _ ↦ ?_
      split_ifs with h
      · exfalso; exact hcross (h.2 ▸ h.1)
      · rfl
    rw [hsum, ite_eq_right (mt (sym2Crosses_pullBack_iff x y hxy A' e).mp hcross)]

private lemma choose_mul_sub_eq (n k : ℕ) (hk : k < n) :
    (n - k) * n.choose k = n * (n - 1).choose k := by
  have h1 : n * (n - 1).choose k = (k + 1) * n.choose (k + 1) := by
    cases n with
    | zero => omega
    | succ m =>
      simpa [Nat.succ_sub_one, mul_comm] using Nat.add_one_mul_choose_eq m k
  have h2 : (n - k) * n.choose k = (k + 1) * n.choose (k + 1) := by
    have := Nat.choose_succ_right_eq n k
    linarith
  omega

/-- Karger's cut-counting theorem for integer-weighted graphs with min-cut `≥ B`. -/
theorem karger_cut_count_choose (α B : ℕ) (hα : 1 ≤ α) (hB : 1 ≤ B) :
    ∀ (N : ℕ) (U : Type*) [Fintype U] [DecidableEq U]
      (_hcard : Fintype.card U = N) (_hge : 2 * α ≤ N) (w : Sym2 U → ℕ)
      (_hmin : ∀ A : Finset U, A.Nonempty → A ≠ Finset.univ → B ≤ natCutWeight w A),
      (Finset.univ.filter fun A : Finset U ↦
        A.Nonempty ∧ A ≠ Finset.univ ∧ natCutWeight w A ≤ α * B).card ≤
      2 ^ (2 * α) * N.choose (2 * α) := by
  intro N
  induction N with
  | zero =>
    intro U _ _ hcard hge _ _
    omega
  | succ m ih =>
    intro U _ _ hcard hge w hmin
    let S : Finset (Finset U) :=
      Finset.univ.filter fun A : Finset U ↦
        A.Nonempty ∧ A ≠ Finset.univ ∧ natCutWeight w A ≤ α * B
    by_cases hbase : m + 1 = 2 * α
    · rw [hbase, Nat.choose_self, mul_one]
      calc S.card ≤ (Finset.univ : Finset (Finset U)).card := Finset.card_le_univ S
        _ = 2 ^ Fintype.card U := by simp
        _ = 2 ^ (2 * α) := by rw [hcard, hbase]
    · have hgt : 2 * α < m + 1 := by omega
      have hge_m : 2 * α ≤ m := by omega
      have hcard2 : 2 ≤ Fintype.card U := by omega
      -- For every non-diagonal edge e, count cuts in S not crossed by e via contraction
      have hedge_bound : ∀ e ∈ nonDiagSym2 U,
          (S.filter fun A ↦ ¬ sym2Crosses A e).card ≤ 2 ^ (2 * α) * m.choose (2 * α) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by
            have := (Finset.mem_filter.mp he).2
            rwa [Sym2.mk_isDiag_iff] at this
          let U' := {v : U // v ≠ y}
          have hcard' : Fintype.card U' = m := by
            have h1 : Fintype.card U' = Fintype.card U - 1 := by
              rw [Fintype.card_subtype_compl, show Fintype.card {x : U // x = y} = 1 from
                Fintype.card_unique]
            omega
          let w' := contractedWeight x y hxy w
          have hmin' : ∀ A' : Finset U', A'.Nonempty → A' ≠ Finset.univ → B ≤ natCutWeight w' A' := by
            intro A' hne hnu
            rw [natCutWeight_contracted]
            exact hmin _ (pullBackCut_nonempty x y hxy hne) (pullBackCut_ne_univ x y hxy hnu)
          let S' : Finset (Finset U') :=
            Finset.univ.filter fun A' : Finset U' ↦
              A'.Nonempty ∧ A' ≠ Finset.univ ∧ natCutWeight w' A' ≤ α * B
          have hS'_le : S'.card ≤ 2 ^ (2 * α) * m.choose (2 * α) :=
            ih U' hcard' hge_m w' hmin'
          have hsub : (S.filter fun A ↦ ¬ sym2Crosses A s(x, y)) ⊆
              S'.image (pullBackCut x y hxy) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAS, hnc⟩
            rcases (Finset.mem_filter.mp hAS).2 with ⟨hne, hnu, hwt⟩
            rcases pullBackCut_surj_of_not_cross x y hxy A hnc with ⟨A', hEq, hne', hnu'⟩
            refine Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hEq⟩
            · exact hne' hne
            · exact hnu' hnu
            · rw [natCutWeight_contracted, hEq]; exact hwt
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hS'_le)
      -- Double counting: ∑_{e} w e * #{A ∈ S | ¬ crosses A e}
      let W := totalEdgeWeight w
      have h2W : (m + 1) * B ≤ 2 * W := by
        have := two_mul_totalEdgeWeight_ge w B hmin hcard2
        rwa [hcard] at this
      have hW_pos : 0 < W := by
        have : 1 ≤ (m + 1) * B := Nat.mul_pos (by omega) hB
        omega
      have hupper : ∑ e ∈ nonDiagSym2 U, w e * (S.filter fun A ↦ ¬ sym2Crosses A e).card ≤
          W * (2 ^ (2 * α) * m.choose (2 * α)) := by
        calc ∑ e ∈ nonDiagSym2 U, w e * (S.filter fun A ↦ ¬ sym2Crosses A e).card
            ≤ ∑ e ∈ nonDiagSym2 U, w e * (2 ^ (2 * α) * m.choose (2 * α)) :=
              Finset.sum_le_sum fun e he ↦ Nat.mul_le_mul_left _ (hedge_bound e he)
          _ = W * (2 ^ (2 * α) * m.choose (2 * α)) := by
              rw [← Finset.sum_mul]; rfl
      have hlower : S.card * (W - α * B) ≤
          ∑ e ∈ nonDiagSym2 U, w e * (S.filter fun A ↦ ¬ sym2Crosses A e).card := by
        have hswap : ∑ e ∈ nonDiagSym2 U, w e * (S.filter fun A ↦ ¬ sym2Crosses A e).card =
            ∑ A ∈ S, (W - natCutWeight w A) := by
          have hlhs : ∀ e ∈ nonDiagSym2 U,
              w e * (S.filter fun A ↦ ¬ sym2Crosses A e).card =
              ∑ A ∈ S, if ¬ sym2Crosses A e then w e else 0 := by
            intro e _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_comm]
          rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          have hadd : (∑ e ∈ nonDiagSym2 U, if ¬ sym2Crosses A e then w e else 0) +
              natCutWeight w A = W := by
            unfold natCutWeight W totalEdgeWeight
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases h : sym2Crosses A e <;> simp [h]
          omega
        rw [hswap]
        calc S.card * (W - α * B) = ∑ _A ∈ S, (W - α * B) := by simp
          _ ≤ ∑ A ∈ S, (W - natCutWeight w A) := by
              refine Finset.sum_le_sum fun A hA ↦ ?_
              have hwt : natCutWeight w A ≤ α * B := (Finset.mem_filter.mp hA).2.2.2
              omega
      -- Combine: (m + 1 - 2 α) * W ≤ (m + 1) * (W - α * B)
      have hcomb : (m + 1 - 2 * α) * W ≤ (m + 1) * (W - α * B) := by
        have hαB_le_W : α * B ≤ W := by
          have : 2 * (α * B) ≤ (m + 1) * B := by
            calc 2 * (α * B) = (2 * α) * B := by ring
              _ ≤ (m + 1) * B := Nat.mul_le_mul_right B (le_of_lt hgt)
          linarith
        have h1 : (m + 1) * (α * B) ≤ 2 * α * W := by
          have : (m + 1) * (2 * α * B) ≤ 2 * α * (2 * W) := by
            calc (m + 1) * (2 * α * B) = 2 * α * ((m + 1) * B) := by ring
              _ ≤ 2 * α * (2 * W) := Nat.mul_le_mul_left _ h2W
          linarith
        zify [hαB_le_W, le_of_lt hgt] at h1 ⊢
        linarith
      -- Multiply by S.card and cancel W > 0
      have hfinal_W : W * (S.card * (m + 1 - 2 * α)) ≤
          W * ((m + 1) * (2 ^ (2 * α) * m.choose (2 * α))) := by
        calc W * (S.card * (m + 1 - 2 * α))
            = S.card * ((m + 1 - 2 * α) * W) := by ring
          _ ≤ S.card * ((m + 1) * (W - α * B)) := Nat.mul_le_mul_left _ hcomb
          _ = (m + 1) * (S.card * (W - α * B)) := by ring
          _ ≤ (m + 1) * (W * (2 ^ (2 * α) * m.choose (2 * α))) :=
              Nat.mul_le_mul_left _ (le_trans hlower hupper)
          _ = W * ((m + 1) * (2 ^ (2 * α) * m.choose (2 * α))) := by ring
      have hcancel : S.card * (m + 1 - 2 * α) ≤ (m + 1) * (2 ^ (2 * α) * m.choose (2 * α)) :=
        Nat.le_of_mul_le_mul_left hfinal_W hW_pos
      have hbinom : (m + 1 - 2 * α) * (m + 1).choose (2 * α) = (m + 1) * m.choose (2 * α) :=
        choose_mul_sub_eq (m + 1) (2 * α) hgt
      have hcancel2 : (m + 1 - 2 * α) * S.card ≤
          (m + 1 - 2 * α) * (2 ^ (2 * α) * (m + 1).choose (2 * α)) := by
        calc (m + 1 - 2 * α) * S.card = S.card * (m + 1 - 2 * α) := by ring
          _ ≤ (m + 1) * (2 ^ (2 * α) * m.choose (2 * α)) := hcancel
          _ = 2 ^ (2 * α) * ((m + 1) * m.choose (2 * α)) := by ring
          _ = 2 ^ (2 * α) * ((m + 1 - 2 * α) * (m + 1).choose (2 * α)) := by rw [← hbinom]
          _ = (m + 1 - 2 * α) * (2 ^ (2 * α) * (m + 1).choose (2 * α)) := by ring
      exact Nat.le_of_mul_le_mul_left hcancel2 (by omega)

/-- Simplified power bound for Karger's cut-counting theorem (valid for all `|U|`). -/
theorem karger_cut_count {U : Type*} [Fintype U] [DecidableEq U]
    (α B : ℕ) (hα : 1 ≤ α) (hB : 1 ≤ B) (w : Sym2 U → ℕ)
    (hmin : ∀ A : Finset U, A.Nonempty → A ≠ Finset.univ → B ≤ natCutWeight w A) :
    (Finset.univ.filter fun A : Finset U ↦
      A.Nonempty ∧ A ≠ Finset.univ ∧ natCutWeight w A ≤ α * B).card ≤
    (2 * max 1 (Fintype.card U)) ^ (2 * α) := by
  by_cases hge : 2 * α ≤ Fintype.card U
  · have h1 := karger_cut_count_choose α B hα hB (Fintype.card U) U rfl hge w hmin
    have hch : (Fintype.card U).choose (2 * α) ≤ (Fintype.card U) ^ (2 * α) :=
      Nat.choose_le_pow (Fintype.card U) (2 * α)
    have hmax : Fintype.card U ≤ max 1 (Fintype.card U) := le_max_right _ _
    calc (Finset.univ.filter fun A : Finset U ↦
          A.Nonempty ∧ A ≠ Finset.univ ∧ natCutWeight w A ≤ α * B).card
        ≤ 2 ^ (2 * α) * (Fintype.card U).choose (2 * α) := h1
      _ ≤ 2 ^ (2 * α) * (Fintype.card U) ^ (2 * α) := Nat.mul_le_mul_left _ hch
      _ ≤ 2 ^ (2 * α) * (max 1 (Fintype.card U)) ^ (2 * α) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax _)
      _ = (2 * max 1 (Fintype.card U)) ^ (2 * α) := (Nat.mul_pow _ _ _).symm
  · calc (Finset.univ.filter fun A : Finset U ↦
          A.Nonempty ∧ A ≠ Finset.univ ∧ natCutWeight w A ≤ α * B).card
        ≤ (Finset.univ : Finset (Finset U)).card := Finset.card_le_univ _
      _ = 2 ^ Fintype.card U := by simp
      _ ≤ 2 ^ (2 * α) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (2 * max 1 (Fintype.card U)) ^ (2 * α) := by
          refine Nat.pow_le_pow_left ?_ _
          have : 1 ≤ max 1 (Fintype.card U) := le_max_left _ _
          omega

end KargerContraction

section BinomialLowerTail

/-- Elementary finite-sum lower tail for uniform `q`-coloring of a finite set `E`:
the number of colorings `col : E → Fin q` assigning color `r` to fewer than `|M| / (2 q)`
elements of `M ⊆ E` is at most `q ^ |E| * exp (- |M| / (8 q))`. -/
theorem binomial_lower_tail_card {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (hq : 1 ≤ q) (M : Finset E) (r : Fin q) :
    ((Finset.univ.filter fun col : E → Fin q ↦
        2 * q * (M.filter fun e ↦ col e = r).card < M.card).card : ℝ) ≤
    (q : ℝ) ^ Fintype.card E * Real.exp (-((M.card : ℝ) / (8 * (q : ℝ)))) := by
  let bad : Finset (E → Fin q) :=
    Finset.univ.filter fun col : E → Fin q ↦
      2 * q * (M.filter fun e ↦ col e = r).card < M.card
  -- MGF sum: ∑_{col} (1/2) ^ #{e ∈ M | col e = r} = ∏_{e : E} ∑_{c : Fin q} (if e ∈ M ∧ c = r then 1/2 else 1)
  have hfactor :
      ∑ col : E → Fin q, (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card =
      ∏ e : E, ∑ c : Fin q, if e ∈ M ∧ c = r then (1 / 2 : ℝ) else 1 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    have hprod : ∏ e : E, (if e ∈ M ∧ col e = r then (1 / 2 : ℝ) else 1) =
        ∏ _e ∈ M.filter (fun e ↦ col e = r), (1 / 2 : ℝ) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext e; simp
    rw [hprod, Finset.prod_const]
  -- Evaluate each factor
  have hper_e : ∀ e : E,
      (∑ c : Fin q, if e ∈ M ∧ c = r then (1 / 2 : ℝ) else 1) ≤
      (q : ℝ) * (if e ∈ M then Real.exp (-(1 / (2 * (q : ℝ)))) else 1) := by
    intro e
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    by_cases he : e ∈ M
    · have hsum : (∑ c : Fin q, if e ∈ M ∧ c = r then (1 / 2 : ℝ) else 1) =
          (q : ℝ) - 1 / 2 := by
        have h1 : (∑ c : Fin q, if e ∈ M ∧ c = r then (1 / 2 : ℝ) else 1) =
            ∑ c : Fin q, (1 + if c = r then (-1 / 2 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hc : c = r <;> (simp [he, hc]; try ring)
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]
        ring
      rw [hsum, ite_eq_left he]
      have hexp : 1 - 1 / (2 * (q : ℝ)) ≤ Real.exp (-(1 / (2 * (q : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(1 / (2 * (q : ℝ))))]
      have hmul : (q : ℝ) * (1 - 1 / (2 * (q : ℝ))) = (q : ℝ) - 1 / 2 := by
        field_simp
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hexp (le_of_lt hq_pos)
    · simp only [he, false_and, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, le_refl]
  -- Product upper bound
  have hmgf :
      ∑ col : E → Fin q, (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card ≤
      (q : ℝ) ^ Fintype.card E * Real.exp (-((M.card : ℝ) / (2 * (q : ℝ)))) := by
    rw [hfactor]
    have hprod_le :
        ∏ e : E, (∑ c : Fin q, if e ∈ M ∧ c = r then (1 / 2 : ℝ) else 1) ≤
        ∏ e : E, ((q : ℝ) * (if e ∈ M then Real.exp (-(1 / (2 * (q : ℝ)))) else 1)) := by
      refine Finset.induction_on (Finset.univ : Finset E) (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hper_e a) ih ?_ ?_
      · exact Finset.prod_nonneg fun e _ ↦ Finset.sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        split_ifs
        · exact le_of_lt (Real.exp_pos _)
        · norm_num
    refine le_trans hprod_le ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hprod_exp :
        ∏ e : E, (if e ∈ M then Real.exp (-(1 / (2 * (q : ℝ)))) else 1) =
        Real.exp (-((M.card : ℝ) / (2 * (q : ℝ)))) := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const,
        ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hprod_exp]
  -- Lower bound on bad event: for col ∈ bad, (1/2)^X ≥ exp(-log 2 * |M| / (2 q))
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlower_each : ∀ col ∈ bad,
      Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)))) ≤
      (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card := by
    intro col hcol
    have hlt : 2 * q * (M.filter fun e ↦ col e = r).card < M.card := (Finset.mem_filter.mp hcol).2
    have hlt_r : ((M.filter fun e ↦ col e = r).card : ℝ) ≤ (M.card : ℝ) / (2 * (q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hcast : ((2 * q * (M.filter fun e ↦ col e = r).card : ℕ) : ℝ) ≤ (M.card : ℝ) :=
        Nat.cast_le.mpr (le_of_lt hlt)
      push_cast at hcast
      linarith
    have hpow_eq : (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card =
        Real.exp (-(((M.filter fun e ↦ col e = r).card : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hpow_eq]
    refine Real.exp_le_exp.mpr ?_
    have hlog2_pos : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    have hmul : ((M.filter fun e ↦ col e = r).card : ℝ) * Real.log 2 ≤
        (M.card : ℝ) / (2 * (q : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hlt_r hlog2_pos
    linarith [show Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)) =
      (M.card : ℝ) / (2 * (q : ℝ)) * Real.log 2 by ring]
  have hmarkov :
      (bad.card : ℝ) * Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)))) ≤
      (q : ℝ) ^ Fintype.card E * Real.exp (-((M.card : ℝ) / (2 * (q : ℝ)))) := by
    calc (bad.card : ℝ) * Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ))))
        = ∑ _col ∈ bad, Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ col ∈ bad, (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card :=
            Finset.sum_le_sum hlower_each
      _ ≤ ∑ col : E → Fin q, (1 / 2 : ℝ) ^ (M.filter fun e ↦ col e = r).card := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ ?_
            positivity
      _ ≤ (q : ℝ) ^ Fintype.card E * Real.exp (-((M.card : ℝ) / (2 * (q : ℝ)))) := hmgf
  -- Divide by exp(-log 2 * |M| / (2 q))
  have hdiv : (bad.card : ℝ) ≤
      (q : ℝ) ^ Fintype.card E * Real.exp (-((1 - Real.log 2) * (M.card : ℝ) / (2 * (q : ℝ)))) := by
    have hpos : 0 < Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)))) := Real.exp_pos _
    rw [← mul_le_mul_iff_left₀ hpos]
    calc (bad.card : ℝ) * Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ))))
        ≤ (q : ℝ) ^ Fintype.card E * Real.exp (-((M.card : ℝ) / (2 * (q : ℝ)))) := hmarkov
      _ = ((q : ℝ) ^ Fintype.card E *
            Real.exp (-((1 - Real.log 2) * (M.card : ℝ) / (2 * (q : ℝ))))) *
            Real.exp (-(Real.log 2 * (M.card : ℝ) / (2 * (q : ℝ)))) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  refine le_trans hdiv ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hM_nn : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
  have h1 : (1 / 4 : ℝ) ≤ 1 - Real.log 2 := by linarith
  have h2 : (1 / 4 : ℝ) * (M.card : ℝ) ≤ (1 - Real.log 2) * (M.card : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hM_nn
  have h3 : (1 / 4 : ℝ) * (M.card : ℝ) / (2 * (q : ℝ)) ≤
      (1 - Real.log 2) * (M.card : ℝ) / (2 * (q : ℝ)) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : (M.card : ℝ) / (8 * (q : ℝ)) = (1 / 4 : ℝ) * (M.card : ℝ) / (2 * (q : ℝ)) := by ring
  linarith

end BinomialLowerTail

section MultiLeafSampling

/-- Auxiliary geometric sum bound: `∑ j ∈ Finset.Icc 1 J, (1 / 4 : ℝ) ^ j < 1 / 3`. -/
private lemma geom_quarter_sum_lt (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 / 4 : ℝ) ^ j < 1 / 3 := by
  induction J with
  | zero => norm_num
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hclosed : 3 * ∑ j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ j = 1 - (1 / 4 : ℝ) ^ m := by
      clear ih hsplit
      induction m with
      | zero => norm_num
      | succ k ihk =>
        have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), mul_add, ihk, pow_succ]
        ring
    have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
    rw [pow_succ] at hpow_pos ⊢
    linarith

/-- Cut-preserving `q`-coloring across all leaves simultaneously.

Given a finite vertex set `U`, a finite collection of leaves `Leaf` (each with a vertex subset `V_ℓ`
and fixed-edge multiplicities `fixCap ℓ`), and a finite set of movable links `E_mov` with endpoints
`u_mov, v_mov : E_mov → U`, suppose that for every leaf `ℓ` and every proper nonempty cut `A ⊂ V_ℓ`,
the combined cut weight `B * fixCut(ℓ, A) + movCut(ℓ, A)` is at least `B`, where
`B ≥ 128 * q * K` with
`K = Nat.clog 2 (2 * max 1 |U|) + Nat.clog 2 (2 * max 1 |Leaf|) + Nat.clog 2 (2 * q) + 4`.

Then there exists a `q`-coloring `col : E_mov → Fin q` such that for every leaf `ℓ`, every color
`r : Fin q`, and every subset `A : Finset U`:
`movCut(ℓ, A) ≤ B * fixCut(ℓ, A) + 2 * q * sampledMovCut(ℓ, col, r, A)`. -/
theorem exists_cut_preserving_coloring
    {U Leaf E_mov : Type*}
    [Fintype U] [DecidableEq U] [Fintype Leaf] [DecidableEq Leaf]
    [Fintype E_mov] [DecidableEq E_mov]
    (q B : ℕ) (hq : 1 ≤ q)
    (hB : 128 * q * (Nat.clog 2 (2 * max 1 (Fintype.card U)) +
      Nat.clog 2 (2 * max 1 (Fintype.card Leaf)) +
      Nat.clog 2 (2 * q) + 4) ≤ B)
    (V_leaf : Leaf → Finset U)
    (fixCap : Leaf → Sym2 U → ℕ)
    (hfix_supp : ∀ (ℓ : Leaf) (x y : U), 0 < fixCap ℓ s(x, y) → x ∈ V_leaf ℓ ∧ y ∈ V_leaf ℓ)
    (u_mov v_mov : E_mov → U)
    (hleaf_min : ∀ (ℓ : Leaf) (A : Finset U),
      A ⊆ V_leaf ℓ → A.Nonempty → A ≠ V_leaf ℓ →
      B ≤ B * (∑ e ∈ nonDiagSym2 U, if sym2Crosses A e then fixCap ℓ e else 0) +
          (Finset.univ.filter fun m : E_mov ↦
            u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card) :
    ∃ col : E_mov → Fin q,
      ∀ (ℓ : Leaf) (r : Fin q) (A : Finset U),
        (Finset.univ.filter fun m : E_mov ↦
          u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card ≤
        B * (∑ e ∈ nonDiagSym2 U, if sym2Crosses A e then fixCap ℓ e else 0) +
        2 * q * (Finset.univ.filter fun m : E_mov ↦
          col m = r ∧ u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
            sym2Crosses A s(u_mov m, v_mov m)).card := by
  let K : ℕ := Nat.clog 2 (2 * max 1 (Fintype.card U)) +
    Nat.clog 2 (2 * max 1 (Fintype.card Leaf)) +
    Nat.clog 2 (2 * q) + 4
  have hK4 : 4 ≤ K := by omega
  have hB_pos : 1 ≤ B := by
    have : 128 * 1 * 4 ≤ B := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 hq) hK4) hB
    omega
  -- Helper: movable links of leaf ℓ crossing A
  let movSet (ℓ : Leaf) (A : Finset U) : Finset E_mov :=
    Finset.univ.filter fun m : E_mov ↦
      u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)
  let fixCut (ℓ : Leaf) (A : Finset U) : ℕ :=
    ∑ e ∈ nonDiagSym2 U, if sym2Crosses A e then fixCap ℓ e else 0
  -- Note: for any A : Finset U, restricting to A ∩ V_leaf ℓ preserves movSet and only helps
  -- Actually we first show there exists col working for all proper nonempty A ⊆ V_leaf ℓ
  -- and then deduce all A : Finset U if fixCap ℓ is supported on V_leaf ℓ?
  -- Wait: fixCut ℓ A ≥ fixCut ℓ (A ∩ V_leaf ℓ) might not hold if fixCap ℓ has edges outside V_leaf ℓ!
  -- Wait: in our theorem statement, we only need the coloring to satisfy:
  -- for every ℓ, r, and every proper nonempty A ⊆ V_leaf ℓ,
  --   B * fixCut ℓ A < (movSet ℓ A).card → (movSet ℓ A).card ≤ 2 * q * #{m ∈ movSet ℓ A | col m = r}.
  -- Wait: for general A : Finset U, movSet ℓ A = movSet ℓ (A ∩ V_leaf ℓ),
  -- while fixCut ℓ A might differ from fixCut ℓ (A ∩ V_leaf ℓ) ONLY if fixCap ℓ has edges outside V_leaf ℓ!
  -- Let's check: if we restrict to A ⊆ V_leaf ℓ in the conclusion, or assume fixCap ℓ is supported on V_leaf ℓ.
  -- Let's prove the union bound over all (ℓ, r, A ⊆ V_leaf ℓ) first!
  let badCol (ℓ : Leaf) (r : Fin q) (A : Finset U) : Finset (E_mov → Fin q) :=
    Finset.univ.filter fun col : E_mov → Fin q ↦
      2 * q * ((movSet ℓ A).filter fun m ↦ col m = r).card < (movSet ℓ A).card
  -- For each leaf ℓ, define the induced weighted graph on the subtype V_leaf ℓ
  let wLeaf (ℓ : Leaf) (e : Sym2 {v : U // v ∈ V_leaf ℓ}) : ℕ :=
    B * fixCap ℓ (Sym2.map Subtype.val e) +
      (Finset.univ.filter fun m : E_mov ↦
        u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
        s(u_mov m, v_mov m) = Sym2.map Subtype.val e).card
  -- For any subset A' of {v // v ∈ V_leaf ℓ}, let liftCut ℓ A' = A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let liftCut (ℓ : Leaf) (A' : Finset {v : U // v ∈ V_leaf ℓ}) : Finset U :=
    A'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hlift_sub : ∀ ℓ A', liftCut ℓ A' ⊆ V_leaf ℓ := by
    intro ℓ A' x hx
    rcases Finset.mem_map.mp hx with ⟨⟨v, hv⟩, _, rfl⟩
    exact hv
  have hlift_cross : ∀ ℓ A' (x y : U) (hx : x ∈ V_leaf ℓ) (hy : y ∈ V_leaf ℓ),
      sym2Crosses (liftCut ℓ A') s(x, y) ↔ sym2Crosses A' s(⟨x, hx⟩, ⟨y, hy⟩) := by
    intro ℓ A' x y hx hy
    simp only [sym2Crosses_mk, liftCut, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨⟨a, ha⟩, haA, hax⟩, hny⟩ | ⟨⟨⟨b, hb⟩, hbA, hby⟩, hnx⟩)
      · left; refine ⟨by cases hax; exact haA, fun hyA ↦ hny ⟨⟨y, hy⟩, hyA, rfl⟩⟩
      · right; refine ⟨by cases hby; exact hbA, fun hxA ↦ hnx ⟨⟨x, hx⟩, hxA, rfl⟩⟩
    · rintro (⟨hxA, hny⟩ | ⟨hyA, hnx⟩)
      · left; refine ⟨⟨⟨x, hx⟩, hxA, rfl⟩, ?_⟩
        rintro ⟨⟨b, hb⟩, hbA, rfl⟩; exact hny hbA
      · right; refine ⟨⟨⟨y, hy⟩, hyA, rfl⟩, ?_⟩
        rintro ⟨⟨a, ha⟩, haA, rfl⟩; exact hnx haA
  -- Exact identity: natCutWeight (wLeaf ℓ) A' = B * fixCut ℓ (liftCut ℓ A') + (movSet ℓ (liftCut ℓ A')).card
  have hcut_wLeaf_eq : ∀ (ℓ : Leaf) (A' : Finset {v : U // v ∈ V_leaf ℓ}),
      natCutWeight (wLeaf ℓ) A' =
        B * fixCut ℓ (liftCut ℓ A') + (movSet ℓ (liftCut ℓ A')).card := by
    intro ℓ A'
    have hmov_eq :
        ∑ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ},
          (if sym2Crosses A' e then
            (Finset.univ.filter fun m : E_mov ↦
              u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
              s(u_mov m, v_mov m) = Sym2.map Subtype.val e).card
          else 0) =
        (movSet ℓ (liftCut ℓ A')).card := by
      have h1 : ∀ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ},
          (if sym2Crosses A' e then
            (Finset.univ.filter fun m : E_mov ↦
              u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
              s(u_mov m, v_mov m) = Sym2.map Subtype.val e).card
          else 0) =
          ∑ m : E_mov, if sym2Crosses A' e ∧ u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
            s(u_mov m, v_mov m) = Sym2.map Subtype.val e then 1 else 0 := by
        intro e _
        by_cases h : sym2Crosses A' e
        · rw [ite_eq_left h, Finset.card_filter]
          refine Finset.sum_congr rfl fun m _ ↦ by simp [h]
        · simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
          sym2Crosses (liftCut ℓ A') s(u_mov m, v_mov m)
      · rcases hm with ⟨hu, hv, hcr⟩
        have hcr' : sym2Crosses A' s(⟨u_mov m, hu⟩, ⟨v_mov m, hv⟩) :=
          (hlift_cross ℓ A' (u_mov m) (v_mov m) hu hv).mp hcr
        have hnd : s(⟨u_mov m, hu⟩, ⟨v_mov m, hv⟩) ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ} :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sym2Crosses_not_diag A' hcr'⟩
        rw [ite_eq_left ⟨hu, hv, hcr⟩]
        rw [Finset.sum_eq_single s(⟨u_mov m, hu⟩, ⟨v_mov m, hv⟩)]
        · simp [hcr', hu, hv]
        · intro e _ hne
          rw [ite_eq_right]
          rintro ⟨_, _, _, heq⟩
          apply hne
          apply Sym2.map.injective Subtype.val_injective
          simpa using heq.symm
        · intro hnot; exact absurd hnd hnot
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [ite_eq_right]
        rintro ⟨hcr', hu, hv, heq⟩
        apply hm
        refine ⟨hu, hv, ?_⟩
        have he_eq : e = s(⟨u_mov m, hu⟩, ⟨v_mov m, hv⟩) := by
          apply Sym2.map.injective Subtype.val_injective
          simpa using heq.symm
        rw [he_eq] at hcr'
        exact (hlift_cross ℓ A' (u_mov m) (v_mov m) hu hv).mpr hcr'
    have hfix_eq :
        ∑ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ},
          (if sym2Crosses A' e then B * fixCap ℓ (Sym2.map Subtype.val e) else 0) =
        B * fixCut ℓ (liftCut ℓ A') := by
      have hinj : Function.Injective (Sym2.map (Subtype.val : {v : U // v ∈ V_leaf ℓ} → U)) :=
        Sym2.map.injective Subtype.val_injective
      dsimp only [fixCut]
      rw [Finset.mul_sum]
      let f : Sym2 {v : U // v ∈ V_leaf ℓ} → Sym2 U := Sym2.map Subtype.val
      have hmap : ∀ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ},
          (if sym2Crosses A' e then B * fixCap ℓ (f e) else 0) =
          B * (if sym2Crosses (liftCut ℓ A') (f e) then fixCap ℓ (f e) else 0) := by
        intro e _
        induction e using Sym2.ind with
        | _ a b =>
          have hiff := hlift_cross ℓ A' a.1 b.1 a.2 b.2
          by_cases h : sym2Crosses A' s(a, b)
          · simp [f, h, hiff.mpr h]
          · simp [f, h, mt hiff.mp h]
      rw [Finset.sum_congr rfl hmap]
      let g : Sym2 U → ℕ := fun e ↦ B * if sym2Crosses (liftCut ℓ A') e then fixCap ℓ e else 0
      change ∑ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ}, g (f e) = ∑ e ∈ nonDiagSym2 U, g e
      rw [← Finset.sum_image (f := g) (g := f) (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.sum_subset ?_ ?_
      · intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnd' : ¬ e'.IsDiag := (Finset.mem_filter.mp he').2
        induction e' using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hnd'
          simp only [f, Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact fun h ↦ hnd' (Subtype.ext h)
      · intro e he hnot
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hpos : 0 < fixCap ℓ s(x, y)
          · exfalso
            rcases hfix_supp ℓ x y hpos with ⟨hx, hy⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp [f]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hnd : x ≠ y := by
              have := (Finset.mem_filter.mp he).2
              rwa [Sym2.mk_isDiag_iff] at this
            rw [Sym2.mk_isDiag_iff]
            exact fun h ↦ hnd (congrArg Subtype.val h)
          · have hzero : fixCap ℓ s(x, y) = 0 := by omega
            simp [g, hzero]
    unfold natCutWeight wLeaf
    have hsplit : ∀ e ∈ nonDiagSym2 {v : U // v ∈ V_leaf ℓ},
        (if sym2Crosses A' e then
          B * fixCap ℓ (Sym2.map Subtype.val e) +
            (Finset.univ.filter fun m : E_mov ↦
              u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
              s(u_mov m, v_mov m) = Sym2.map Subtype.val e).card
        else 0) =
        (if sym2Crosses A' e then B * fixCap ℓ (Sym2.map Subtype.val e) else 0) +
        (if sym2Crosses A' e then
          (Finset.univ.filter fun m : E_mov ↦
            u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧
            s(u_mov m, v_mov m) = Sym2.map Subtype.val e).card
        else 0) := by
      intro e _; split_ifs <;> omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hfix_eq, hmov_eq]
  -- Min-cut ≥ B on wLeaf ℓ
  have hwLeaf_min : ∀ (ℓ : Leaf) (A' : Finset {v : U // v ∈ V_leaf ℓ}),
      A'.Nonempty → A' ≠ Finset.univ → B ≤ natCutWeight (wLeaf ℓ) A' := by
    intro ℓ A' hne hnu
    rw [hcut_wLeaf_eq]
    refine hleaf_min ℓ (liftCut ℓ A') (hlift_sub ℓ A') ?_ ?_
    · rcases hne with ⟨a, ha⟩
      exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    · intro hEq
      apply hnu
      ext a
      simp only [Finset.mem_univ, iff_true]
      have hmem : a.1 ∈ liftCut ℓ A' := by rw [hEq]; exact a.2
      rcases Finset.mem_map.mp hmem with ⟨b, hb, hba⟩
      have : b = a := Subtype.ext hba
      rwa [← this]
  -- Define the set of "vulnerable" proper nonempty cuts A' of V_leaf ℓ where B * fixCut < movCard
  let vuln (ℓ : Leaf) : Finset (Finset {v : U // v ∈ V_leaf ℓ}) :=
    Finset.univ.filter fun A' ↦
      A'.Nonempty ∧ A' ≠ Finset.univ ∧
      B * fixCut ℓ (liftCut ℓ A') < (movSet ℓ (liftCut ℓ A')).card
  -- Union bound over all ℓ, r, and A' ∈ vuln ℓ
  -- First bound for a fixed ℓ, r: ∑_{A' ∈ vuln ℓ} (badCol ℓ r (liftCut ℓ A')).card
  have hleaf_color_bound : ∀ (ℓ : Leaf) (r : Fin q),
      (∑ A' ∈ vuln ℓ, ((badCol ℓ r (liftCut ℓ A')).card : ℝ)) ≤
      (q : ℝ) ^ Fintype.card E_mov *
        ((1 / 3 : ℝ) / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) := by
    intro ℓ r
    -- Partition vuln ℓ by j = natCutWeight (wLeaf ℓ) A' / B ≥ 1
    let J : ℕ := totalEdgeWeight (wLeaf ℓ) / B + 1
    let bucket (j : ℕ) : Finset (Finset {v : U // v ∈ V_leaf ℓ}) :=
      (vuln ℓ).filter fun A' ↦ natCutWeight (wLeaf ℓ) A' / B = j
    have hpart : ∑ A' ∈ vuln ℓ, ((badCol ℓ r (liftCut ℓ A')).card : ℝ) =
        ∑ j ∈ Finset.Icc 1 J, ∑ A' ∈ bucket j, ((badCol ℓ r (liftCut ℓ A')).card : ℝ) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext A'
        simp only [Finset.mem_biUnion, Finset.mem_Icc, bucket, Finset.mem_filter]
        constructor
        · intro hA'
          rcases (Finset.mem_filter.mp hA').2 with ⟨hne, hnu, _⟩
          have hge : B ≤ natCutWeight (wLeaf ℓ) A' := hwLeaf_min ℓ A' hne hnu
          have hle : natCutWeight (wLeaf ℓ) A' ≤ totalEdgeWeight (wLeaf ℓ) :=
            natCutWeight_le_totalEdgeWeight _ _
          refine ⟨natCutWeight (wLeaf ℓ) A' / B, ⟨?_, ?_⟩, hA', rfl⟩
          · exact Nat.div_pos hge hB_pos
          · exact le_trans (Nat.div_le_div_right hle) (Nat.le_succ _)
        · rintro ⟨_, _, hA', _⟩; exact hA'
      · intro i _ j _ hij
        change Disjoint (bucket i) (bucket j)
        rw [Finset.disjoint_left]
        intro A' h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    -- Bound each bucket j ∈ [1, J]
    have hbucket_le : ∀ j ∈ Finset.Icc 1 J,
        (∑ A' ∈ bucket j, ((badCol ℓ r (liftCut ℓ A')).card : ℝ)) ≤
        (q : ℝ) ^ Fintype.card E_mov *
          ((1 / 4 : ℝ) ^ j / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      -- Each A' ∈ bucket j has natCutWeight (wLeaf ℓ) A' ≤ (j + 1) * B and movCard ≥ j * B / 2
      have hcard_bucket : (bucket j).card ≤ (2 * max 1 (Fintype.card U)) ^ (4 * j) := by
        have hsub : bucket j ⊆ Finset.univ.filter (fun A' : Finset {v : U // v ∈ V_leaf ℓ} ↦
            A'.Nonempty ∧ A' ≠ Finset.univ ∧ natCutWeight (wLeaf ℓ) A' ≤ (j + 1) * B) := by
          intro A' hA'
          rcases Finset.mem_filter.mp hA' with ⟨hAv, hdiv⟩
          rcases (Finset.mem_filter.mp hAv).2 with ⟨hne, hnu, _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnu, ?_⟩
          have hlt : natCutWeight (wLeaf ℓ) A' < (j + 1) * B := by
            have := Nat.lt_div_mul_add (a := natCutWeight (wLeaf ℓ) A') hB_pos
            rw [hdiv] at this
            linarith
          exact le_of_lt hlt
        have hkarger := karger_cut_count (j + 1) B (by omega) hB_pos (wLeaf ℓ) (hwLeaf_min ℓ)
        have hcard_le : Fintype.card {v : U // v ∈ V_leaf ℓ} ≤ Fintype.card U := by
          rw [Fintype.card_coe]
          exact Finset.card_le_univ _
        have hmax_le : max 1 (Fintype.card {v : U // v ∈ V_leaf ℓ}) ≤ max 1 (Fintype.card U) :=
          max_le_max_left 1 hcard_le
        calc (bucket j).card
            ≤ (Finset.univ.filter fun A' : Finset {v : U // v ∈ V_leaf ℓ} ↦
                A'.Nonempty ∧ A' ≠ Finset.univ ∧ natCutWeight (wLeaf ℓ) A' ≤ (j + 1) * B).card :=
              Finset.card_le_card hsub
          _ ≤ (2 * max 1 (Fintype.card {v : U // v ∈ V_leaf ℓ})) ^ (2 * (j + 1)) := hkarger
          _ ≤ (2 * max 1 (Fintype.card U)) ^ (2 * (j + 1)) :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hmax_le) _
          _ ≤ (2 * max 1 (Fintype.card U)) ^ (4 * j) := by
              refine Nat.pow_le_pow_right ?_ (by omega)
              have : 1 ≤ max 1 (Fintype.card U) := le_max_left _ _
              omega
      have heach_bad : ∀ A' ∈ bucket j,
          ((badCol ℓ r (liftCut ℓ A')).card : ℝ) ≤
          (q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ)))) := by
        intro A' hA'
        rcases Finset.mem_filter.mp hA' with ⟨hAv, hdiv⟩
        have hlt_fix : B * fixCut ℓ (liftCut ℓ A') < (movSet ℓ (liftCut ℓ A')).card :=
          (Finset.mem_filter.mp hAv).2.2.2
        have hw_ge : j * B ≤ natCutWeight (wLeaf ℓ) A' := by
          have := Nat.div_mul_le_self (natCutWeight (wLeaf ℓ) A') B
          rwa [hdiv] at this
        have h2mov : j * B ≤ 2 * (movSet ℓ (liftCut ℓ A')).card := by
          rw [hcut_wLeaf_eq] at hw_ge
          omega
        have htail := binomial_lower_tail_card (E := E_mov) q hq (movSet ℓ (liftCut ℓ A')) r
        refine le_trans htail ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hcast : ((j * B : ℕ) : ℝ) ≤ ((2 * (movSet ℓ (liftCut ℓ A')).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr h2mov
        push_cast at hcast
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have hdiv_le : ((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ)) ≤
            ((movSet ℓ (liftCut ℓ A')).card : ℝ) / (8 * (q : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      -- Combine bucket size * per-cut tail
      have hsum_le : (∑ A' ∈ bucket j, ((badCol ℓ r (liftCut ℓ A')).card : ℝ)) ≤
          ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
            ((q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) := by
        calc (∑ A' ∈ bucket j, ((badCol ℓ r (liftCut ℓ A')).card : ℝ))
            ≤ ∑ _A' ∈ bucket j,
                ((q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) :=
              Finset.sum_le_sum heach_bad
          _ = ((bucket j).card : ℝ) *
                ((q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
                ((q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcast : ((bucket j).card : ℝ) ≤
                  (((2 * max 1 (Fintype.card U)) ^ (4 * j) : ℕ) : ℝ) :=
                Nat.cast_le.mpr hcard_bucket
              simpa using hcast
      refine le_trans hsum_le ?_
      -- Show (2 * max 1 |U|)^(4j) * (max 1 |Leaf| * q) * exp(-j*B/(16q)) ≤ (1/4)^j
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hU_le : (2 * max 1 (Fintype.card U) : ℝ) ≤ Real.exp (K : ℝ) := by
        have h1 : 2 * max 1 (Fintype.card U) ≤ 2 ^ K := by
          have ha : 2 * max 1 (Fintype.card U) ≤ 2 ^ Nat.clog 2 (2 * max 1 (Fintype.card U)) :=
            Nat.le_pow_clog (by norm_num) _
          have hb : 2 ^ Nat.clog 2 (2 * max 1 (Fintype.card U)) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc (2 * max 1 (Fintype.card U) : ℝ) = ((2 * max 1 (Fintype.card U) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr h1
          _ = (2 : ℝ) ^ K := by push_cast; rfl
          _ ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hL_le : (max 1 (Fintype.card Leaf) : ℝ) ≤ Real.exp (K : ℝ) := by
        have h1 : max 1 (Fintype.card Leaf) ≤ 2 ^ K := by
          have ha : 2 * max 1 (Fintype.card Leaf) ≤ 2 ^ Nat.clog 2 (2 * max 1 (Fintype.card Leaf)) :=
            Nat.le_pow_clog (by norm_num) _
          have hb : 2 ^ Nat.clog 2 (2 * max 1 (Fintype.card Leaf)) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc (max 1 (Fintype.card Leaf) : ℝ) = ((max 1 (Fintype.card Leaf) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr h1
          _ = (2 : ℝ) ^ K := by push_cast; rfl
          _ ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hq_le : (q : ℝ) ≤ Real.exp (K : ℝ) := by
        have h1 : q ≤ 2 ^ K := by
          have ha : 2 * q ≤ 2 ^ Nat.clog 2 (2 * q) := Nat.le_pow_clog (by norm_num) _
          have hb : 2 ^ Nat.clog 2 (2 * q) ≤ 2 ^ K :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc (q : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr h1
          _ = (2 : ℝ) ^ K := by push_cast; rfl
          _ ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e _
          _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hB_r : 8 * (j : ℝ) * (K : ℝ) ≤ ((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ)) := by
        have hB_cast : ((128 * q * K : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB
        push_cast at hB_cast
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        rw [le_div_iff₀ (by positivity)]
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmain_exp :
          ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
            ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)) *
            Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ)))) ≤ (1 / 4 : ℝ) ^ j := by
        have hpow_U : (2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j) ≤ Real.exp (4 * (j : ℝ) * (K : ℝ)) := by
          calc (2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)
              ≤ (Real.exp (K : ℝ)) ^ (4 * j) := pow_le_pow_left₀ (by positivity) hU_le _
            _ = Real.exp (((4 * j : ℕ) : ℝ) * (K : ℝ)) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (4 * (j : ℝ) * (K : ℝ)) := by push_cast; ring_nf
        have hLq : (max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
          calc (max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)
              ≤ Real.exp (K : ℝ) * Real.exp (K : ℝ) :=
                mul_le_mul hL_le hq_le (by positivity) (le_of_lt (Real.exp_pos _))
            _ = Real.exp (2 * (K : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have h2K_le : 2 * (K : ℝ) ≤ 2 * (j : ℝ) * (K : ℝ) := by
          have hj1_r : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hprod1 : ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
              ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)) *
              Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ)))) ≤
              Real.exp (-(2 * (j : ℝ))) := by
          calc ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
                ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)) *
                Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))
              ≤ Real.exp (4 * (j : ℝ) * (K : ℝ)) * Real.exp (2 * (K : ℝ)) *
                Real.exp (-(8 * (j : ℝ) * (K : ℝ))) := by
                  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
                  exact mul_le_mul hpow_U hLq (by positivity) (by positivity)
            _ = Real.exp (4 * (j : ℝ) * (K : ℝ) + 2 * (K : ℝ) - 8 * (j : ℝ) * (K : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1
            _ ≤ Real.exp (-(2 * (j : ℝ))) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hK4_r : (4 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK4
                  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
                  nlinarith
        refine le_trans hprod1 ?_
        have hquarter : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (Real.exp_pos 2) (by norm_num)]
          have h4 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
          have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          linarith
        calc Real.exp (-(2 * (j : ℝ))) = Real.exp ((j : ℕ) * (-(2 : ℝ))) := by congr 1; ring
          _ = (Real.exp (-(2 : ℝ))) ^ j := Real.exp_nat_mul _ _
          _ ≤ (1 / 4 : ℝ) ^ j := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hquarter _
      have hLq_pos : (0 : ℝ) < (max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ) := by
        have h1 : (1 : ℝ) ≤ (max 1 (Fintype.card Leaf) : ℝ) := by
          exact_mod_cast le_max_left 1 (Fintype.card Leaf)
        have h2 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        positivity
      rw [← mul_div_assoc, le_div_iff₀ hLq_pos]
      calc ((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
            ((q : ℝ) ^ Fintype.card E_mov * Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) *
            ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))
          = (q : ℝ) ^ Fintype.card E_mov *
            (((2 * max 1 (Fintype.card U) : ℝ) ^ (4 * j)) *
              ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)) *
              Real.exp (-(((j : ℝ) * (B : ℝ)) / (16 * (q : ℝ))))) := by ring
        _ ≤ (q : ℝ) ^ Fintype.card E_mov * (1 / 4 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hmain_exp (by positivity)
    calc ∑ j ∈ Finset.Icc 1 J, ∑ A' ∈ bucket j, ((badCol ℓ r (liftCut ℓ A')).card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 J, (q : ℝ) ^ Fintype.card E_mov *
            ((1 / 4 : ℝ) ^ j / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum hbucket_le
      _ = (q : ℝ) ^ Fintype.card E_mov *
            ((∑ j ∈ Finset.Icc 1 J, (1 / 4 : ℝ) ^ j) /
              ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
      _ ≤ (q : ℝ) ^ Fintype.card E_mov *
            ((1 / 3 : ℝ) / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (le_of_lt (geom_quarter_sum_lt J)) (by positivity)
  -- Sum over all ℓ : Leaf and r : Fin q: total bad colorings < q ^ |E_mov|
  let allBad : Finset (E_mov → Fin q) :=
    Finset.univ.biUnion fun ℓ : Leaf ↦
      Finset.univ.biUnion fun r : Fin q ↦
        (vuln ℓ).biUnion fun A' ↦ badCol ℓ r (liftCut ℓ A')
  have hallBad_lt : (allBad.card : ℝ) < (q : ℝ) ^ Fintype.card E_mov := by
    have hcard_le : (allBad.card : ℝ) ≤
        ∑ ℓ : Leaf, ∑ r : Fin q, ∑ A' ∈ vuln ℓ, ((badCol ℓ r (liftCut ℓ A')).card : ℝ) := by
      have hnat : allBad.card ≤
          ∑ ℓ : Leaf, ∑ r : Fin q, ∑ A' ∈ vuln ℓ, (badCol ℓ r (liftCut ℓ A')).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ℓ _ ↦ ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun r _ ↦ Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hsum_le :
        (∑ ℓ : Leaf, ∑ r : Fin q, ∑ A' ∈ vuln ℓ, ((badCol ℓ r (liftCut ℓ A')).card : ℝ)) ≤
        (q : ℝ) ^ Fintype.card E_mov * (1 / 3 : ℝ) := by
      calc (∑ ℓ : Leaf, ∑ r : Fin q, ∑ A' ∈ vuln ℓ, ((badCol ℓ r (liftCut ℓ A')).card : ℝ))
          ≤ ∑ _ℓ : Leaf, ∑ _r : Fin q,
              (q : ℝ) ^ Fintype.card E_mov *
                ((1 / 3 : ℝ) / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ))) :=
            Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun r _ ↦ hleaf_color_bound ℓ r
        _ = (Fintype.card Leaf : ℝ) * (q : ℝ) *
              ((q : ℝ) ^ Fintype.card E_mov *
                ((1 / 3 : ℝ) / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ) *
              ((q : ℝ) ^ Fintype.card E_mov *
                ((1 / 3 : ℝ) / ((max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact_mod_cast le_max_right 1 (Fintype.card Leaf)
        _ = (q : ℝ) ^ Fintype.card E_mov * (1 / 3 : ℝ) := by
            have hLq_ne : (max 1 (Fintype.card Leaf) : ℝ) * (q : ℝ) ≠ 0 := by
              have h1 : (1 : ℝ) ≤ (max 1 (Fintype.card Leaf) : ℝ) := by
                exact_mod_cast le_max_left 1 (Fintype.card Leaf)
              have h2 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
              positivity
            field_simp
    have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ Fintype.card E_mov := by
      have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      positivity
    linarith
  -- Therefore ∃ col ∉ allBad
  have hexists : ∃ col : E_mov → Fin q, col ∉ allBad := by
    by_contra hno
    push Not at hno
    have hall : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
    have hcard_univ : (allBad.card : ℝ) = (q : ℝ) ^ Fintype.card E_mov := by
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    linarith
  rcases hexists with ⟨col, hcol_good⟩
  refine ⟨col, fun ℓ r A ↦ ?_⟩
  -- Reduce general A : Finset U to A' : Finset {v : U // v ∈ V_leaf ℓ}
  let A' : Finset {v : U // v ∈ V_leaf ℓ} := Finset.univ.filter fun a ↦ a.1 ∈ A
  have hcross_eq : ∀ x y : U, x ∈ V_leaf ℓ → y ∈ V_leaf ℓ →
      (sym2Crosses A s(x, y) ↔ sym2Crosses (liftCut ℓ A') s(x, y)) := by
    intro x y hx hy
    have hmem : ∀ z : U, z ∈ V_leaf ℓ → (z ∈ liftCut ℓ A' ↔ z ∈ A) := by
      intro z hz
      simp only [liftCut, A', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨w, hw⟩, hwA, rfl⟩; exact hwA
      · intro hzA; exact ⟨⟨z, hz⟩, hzA, rfl⟩
    simp only [sym2Crosses_mk, hmem x hx, hmem y hy]
  have hmov_eq : movSet ℓ A = movSet ℓ (liftCut ℓ A') := by
    ext m
    simp only [movSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hu, hv, hcr⟩
    · exact ⟨hu, hv, (hcross_eq _ _ hu hv).mp hcr⟩
    · exact ⟨hu, hv, (hcross_eq _ _ hu hv).mpr hcr⟩
  have hfix_eq : fixCut ℓ A = fixCut ℓ (liftCut ℓ A') := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hpos : 0 < fixCap ℓ s(x, y)
      · rcases hfix_supp ℓ x y hpos with ⟨hx, hy⟩
        simp only [hcross_eq x y hx hy]
      · have hz : fixCap ℓ s(x, y) = 0 := by omega
        simp [hz]
  have hsamp_eq :
      (Finset.univ.filter fun m : E_mov ↦
        col m = r ∧ u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)) =
      ((movSet ℓ (liftCut ℓ A')).filter fun m ↦ col m = r) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, movSet]
    constructor
    · rintro ⟨hc, hu, hv, hcr⟩
      exact ⟨⟨hu, hv, (hcross_eq _ _ hu hv).mp hcr⟩, hc⟩
    · rintro ⟨⟨hu, hv, hcr⟩, hc⟩
      exact ⟨hc, hu, hv, (hcross_eq _ _ hu hv).mpr hcr⟩
  change (movSet ℓ A).card ≤ B * fixCut ℓ A + 2 * q * _
  rw [hmov_eq, hfix_eq, hsamp_eq]
  by_cases htriv : ¬ A'.Nonempty ∨ A' = Finset.univ
  · have hzero : (movSet ℓ (liftCut ℓ A')).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hu, hv, hcr⟩
      have hcr' := (hlift_cross ℓ A' (u_mov m) (v_mov m) hu hv).mp hcr
      rcases htriv with hne | huniv
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hcr'
        exact sym2Crosses_empty _ hcr'
      · rw [huniv] at hcr'
        exact sym2Crosses_univ _ hcr'
    omega
  · push Not at htriv
    rcases htriv with ⟨hne, hnu⟩
    by_cases hfix_big : (movSet ℓ (liftCut ℓ A')).card ≤ B * fixCut ℓ (liftCut ℓ A')
    · omega
    · push Not at hfix_big
      have hAv : A' ∈ vuln ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnu, hfix_big⟩
      have hnot_bad : col ∉ badCol ℓ r (liftCut ℓ A') := by
        intro hbad
        apply hcol_good
        exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨A', hAv, hbad⟩⟩⟩
      have hge : (movSet ℓ (liftCut ℓ A')).card ≤
          2 * q * ((movSet ℓ (liftCut ℓ A')).filter fun m ↦ col m = r).card := by
        simp only [badCol, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
        exact hnot_bad
      omega

end MultiLeafSampling

end TruthMines.Results.ShapleyPoSLogLog
