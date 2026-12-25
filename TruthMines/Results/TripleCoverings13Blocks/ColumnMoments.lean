module

public import TruthMines.Results.TripleCoverings13Blocks.WeightProfile

/-!
# A second moment obstruction for thirteen-block triple coverings

For the seven light and six heavy supports, let `a i` and `b i` count how
many contain label `i`. Two counts of the moments `P = ∑ a²` and `Q = ∑ ab`
give incompatible bounds on `P + 8 Q` at total mass above 25 and capacity 13.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks.ColumnMoments

open Finset

private abbrev Support := Finset (Fin 13)
private abbrev Family := Finset Support

private def count (T : Family) (i : Fin 13) : ℕ := (T.filter (i ∈ ·)).card

private lemma sum_count {T : Family} {d : ℕ} (ht : ∀ s ∈ T, s.card = d) :
    ∑ i, (count T i : ℝ) = T.card * (d : ℝ) := by
  have h := sum_labels_filter_eq_sum_inter univ T (fun _ => 1)
  have eq : (∑ s ∈ T, (s.card : ℝ)) = ∑ _s ∈ T, (d : ℝ) :=
    sum_congr rfl fun s hs => by rw [ht s hs]
  simp [sum_const, nsmul_eq_mul] at h eq
  exact h.trans eq

private lemma moment (L T : Family) :
    (∑ s ∈ L, ∑ t ∈ T, ((s ∩ t).card : ℝ)) = ∑ i, (count L i : ℝ) * count T i := by
  calc
    _ = ∑ s ∈ L, ∑ i ∈ s, (count T i : ℝ) := by
      apply sum_congr rfl
      intro s _
      simpa [count, sum_const, nsmul_eq_mul] using
        (sum_labels_filter_eq_sum_inter s T (fun _ => 1)).symm
    _ = ∑ s ∈ L, ∑ i : Fin 13, if i ∈ s then (count T i : ℝ) else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

/-- All distinct light pairs have weight sum above one. Symmetrize before
using this bound, so a light-light excess intersection costs at least half
a unit per ordered pair. -/
private lemma light_cost {L : Family} {w : Support → ℝ}
    (size : L.card = 7) (deg : ∀ s ∈ L, s.card = 6)
    (pairs : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → 1 < w s + w t ∧ 3 ≤ (s ∩ t).card) :
    168 ≤ (∑ i, (count L i : ℝ) * count L i) ∧
    (∑ i, (count L i : ℝ) * count L i) - 168 + 48 * (∑ s ∈ L, w s) ≤
      2 * ∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) * w t := by
  rw [← moment]
  have low : (∑ s ∈ L, ∑ t ∈ L, (3 + if t = s then 3 else 0 : ℝ)) ≤
      ∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) := by
    refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
    by_cases h : t = s
    · subst t
      norm_num [deg s hs]
    · rw [ite_eq_right h, add_zero]
      exact_mod_cast (pairs s hs t ht (Ne.symm h)).2
  have cost : (∑ s ∈ L, ∑ t ∈ L, (((s ∩ t).card : ℝ) - 3 + 3 * (w s + w t) +
      (if t = s then 6 * w s - 3 else 0))) ≤
      ∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) * (w s + w t) := by
    refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
    by_cases h : t = s
    · subst t
      simp only [inter_self, deg s hs, ite_true]
      norm_num
      linarith
    · rw [ite_eq_right h]
      obtain ⟨hw, hc⟩ := pairs s hs t ht (Ne.symm h)
      have hc' : (3 : ℝ) ≤ (s ∩ t).card := by exact_mod_cast hc
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hw.le)]
  have flip : (∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) * w s) =
      ∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) * w t := by
    rw [sum_comm]
    simp_rw [inter_comm]
  have diag (f : Support → ℝ) :
      (∑ s ∈ L, ∑ t ∈ L, if t = s then f s else 0) = ∑ s ∈ L, f s :=
    sum_congr rfl (fun s hs => by simp [hs])
  simp only [sum_add_distrib, diag (fun _ => 3), sum_const, nsmul_eq_mul, size] at low
  simp only [mul_add, sum_add_distrib, sum_sub_distrib, flip, diag (fun s => 6 * w s - 3),
    sum_const, nsmul_eq_mul, size, ← mul_sum] at cost
  norm_num at low cost
  constructor <;> linarith

private lemma heavy_cost {L H : Family} {w : Support → ℝ} {D : ℝ}
    (size : L.card = 7) (sizeH : H.card = 6)
    (heavy : ∀ t ∈ H, 1 + D ≤ w t)
    (pairs : ∀ s ∈ L, ∀ t ∈ H, 3 ≤ (s ∩ t).card) :
    126 ≤ (∑ i, (count L i : ℝ) * count H i) ∧
    (1 + D) * ((∑ i, (count L i : ℝ) * count H i) - 126) + 21 * (∑ t ∈ H, w t) ≤
      ∑ s ∈ L, ∑ t ∈ H, ((s ∩ t).card : ℝ) * w t := by
  rw [← moment]
  have low : (∑ _s ∈ L, ∑ _t ∈ H, (3 : ℝ)) ≤ ∑ s ∈ L, ∑ t ∈ H, ((s ∩ t).card : ℝ) :=
    sum_le_sum fun s hs => sum_le_sum fun t ht => by exact_mod_cast pairs s hs t ht
  have cost : (∑ s ∈ L, ∑ t ∈ H, ((1 + D) * (((s ∩ t).card : ℝ) - 3) + 3 * w t)) ≤
      ∑ s ∈ L, ∑ t ∈ H, ((s ∩ t).card : ℝ) * w t := by
    refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
    have hc : (3 : ℝ) ≤ (s ∩ t).card := by exact_mod_cast pairs s hs t ht
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (heavy t ht))]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    size, sizeH] at low cost
  norm_num at low cost
  constructor <;> linarith

private lemma round_moments (P : ℝ) (q : ℕ) {D : ℝ}
    (hD : 0 ≤ D) (hD' : D < 1) (hp : 168 ≤ P)
    (budget : P - 168 + 2 * (1 + D) * (q - 126 : ℝ) ≤ 6 * D) :
    P + 8 * q < 1186 := by
  have qlt : (q : ℝ) < 128 := by
    by_contra! h
    linarith [mul_nonneg hD (sub_nonneg.mpr h)]
  have qle : (q : ℝ) ≤ 127 := by
    have hn : q < 128 := by exact_mod_cast qlt
    exact_mod_cast (show q ≤ 127 by omega)
  linarith [mul_nonneg (show 0 ≤ 6 - 2 * D by linarith) (sub_nonneg.mpr qle)]

/-- A count by pairs of rows bounds the moments from above. -/
private lemma row_bound {S L H : Family} {w : Support → ℝ} {M D : ℝ}
    (hw : WeightingAt S w M 13) (hm : 25 < M)
    (part : L ∪ H = S) (dis : Disjoint L H)
    (size : L.card = 7) (sizeH : H.card = 6) (deg : ∀ s ∈ L, s.card = 6)
    (light : ∀ s ∈ L, w s ≤ 1) (heavy : ∀ t ∈ H, 1 + D ≤ w t)
    (deficit : (∑ s ∈ L, (1 - w s)) = D) (small : D < 1) :
    126 ≤ (∑ i, (count L i : ℝ) * count H i) ∧
    (∑ i, (count L i : ℝ) * count L i) + 8 * (∑ i, (count L i : ℝ) * count H i) < 1186 := by
  have nn : 0 ≤ D := deficit ▸ sum_nonneg (fun s hs => sub_nonneg.mpr (light s hs))
  have sub : L ⊆ S := part ▸ subset_union_left
  have subH : H ⊆ S := part ▸ subset_union_right
  have ll : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → 1 < w s + w t ∧ 3 ≤ (s ∩ t).card := by
    intro s hs t ht ne
    have hst : ({s, t} : Family) ⊆ L := by
      intro u hu
      rw [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have h := sum_le_sum_of_subset_of_nonneg (f := fun u => 1 - w u) hst
      (fun u hu _ => sub_nonneg.mpr (light u hu))
    rw [sum_pair ne, deficit] at h
    exact ⟨by linarith, three_le_inter_of_one_lt_add hw (sub hs) (sub ht) ne (by linarith)⟩
  have lh : ∀ s ∈ L, ∀ t ∈ H, 3 ≤ (s ∩ t).card :=
    fun s hs t ht => three_le_inter_of_one_lt_add hw (sub hs) (subH ht)
      (disjoint_iff_ne.mp dis s hs t ht) (by linarith [heavy t ht, hw.pos s (sub hs)])
  have hsum : (∑ s ∈ L, w s) + ∑ t ∈ H, w t = M := by
    rw [← sum_union dis, part, hw.sum_eq]
  have budget :
      (∑ s ∈ L, ∑ t ∈ L, ((s ∩ t).card : ℝ) * w t) +
      (∑ s ∈ L, ∑ t ∈ H, ((s ∩ t).card : ℝ) * w t) ≤ 546 := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _s ∈ L, (78 : ℝ) := by
        apply sum_le_sum
        intro s hs
        rw [← sum_union dis, part, ← sum_labels_filter_eq_sum_inter]
        have h : (∑ i ∈ s, labelLoad S w i) ≤ ∑ _i ∈ s, (13 : ℝ) :=
          sum_le_sum (fun i _ => hw.load_le i)
        norm_num [deg s hs, labelLoad] at h
        exact h
      _ = 546 := by norm_num [size]
  obtain ⟨hp, hl⟩ := light_cost size deg ll
  obtain ⟨hq, hh⟩ := heavy_cost size sizeH heavy lh
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, size] at deficit
  have hi : (∑ i, (count L i : ℝ) * count H i) =
      ((∑ i, count L i * count H i : ℕ) : ℝ) := by simp
  refine ⟨hq, ?_⟩
  rw [hi] at hh ⊢
  apply round_moments _ _ nn small hp
  norm_num at deficit
  linarith only [hm, deficit, hsum, budget, hl, hh]

/-- At most two heavy supports in a column or in its complement
can account for at most seven units of mass. -/
private lemma small_sum {S H : Family} {w : Support → ℝ} {M : ℝ}
    (hw : WeightingAt S w M 13)
    (sub : H ⊆ S) (heavy : ∀ s ∈ H, 1 < w s) (deg : ∀ s ∈ H, s.card = 7)
    {T : Family} (st : T ⊆ H) (ht : T.card ≤ 2) :
    (∑ s ∈ T, w s) ≤ 7 ∧ (T.card ≤ 1 → (∑ s ∈ T, w s) ≤ 4) := by
  by_cases two : T.card = 2
  · obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp two
    have hx := st (show x ∈ ({x, y} : Family) by simp)
    have hy := st (show y ∈ ({x, y} : Family) by simp)
    rw [sum_pair ne]
    have hp := pair_weight_le_of_card_seven hw (sub hx) (sub hy) ne
      (heavy x hx) (heavy y hy) (deg x hx) (deg y hy)
    exact ⟨by linarith, by omega⟩
  have hl : (∑ s ∈ T, w s) ≤ ∑ _s ∈ T, (4 : ℝ) :=
    sum_le_sum fun s hs => by
      linarith [weight_le_of_heavy_card_seven hw (sub (st hs)) (heavy s (st hs)) (deg s (st hs))]
  rw [sum_const, nsmul_eq_mul] at hl
  have hb : (T.card : ℝ) ≤ 1 := by exact_mod_cast (show T.card ≤ 1 by omega)
  constructor
  · linarith
  · intro _
    linarith

/-- The other twelve columns hold at most 156 units in total. -/
private lemma load_floor {S L H : Family} {w : Support → ℝ} {M : ℝ}
    (hw : WeightingAt S w M 13) (hm : 25 < M)
    (part : L ∪ H = S) (dis : Disjoint L H)
    (size : L.card = 7) (deg : ∀ s ∈ L, s.card = 6) (degH : ∀ s ∈ H, s.card = 7)
    (light : ∀ s ∈ L, w s ≤ 1) (i : Fin 13) :
    12 < labelLoad S w i := by
  have mass : (∑ s ∈ L, w s) + ∑ t ∈ H, w t = M := by
    rw [← sum_union dis, part, hw.sum_eq]
  have le : (∑ s ∈ L, w s) ≤ ∑ _s ∈ L, (1 : ℝ) := sum_le_sum light
  norm_num [size] at le
  have total : (∑ j, labelLoad S w j) =
      6 * (∑ s ∈ L, w s) + 7 * (∑ t ∈ H, w t) := by
    unfold labelLoad
    rw [sum_labels_filter_eq_sum_inter, ← part, sum_union dis, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun s hs => by simp [deg s hs]
    · exact sum_congr rfl fun s hs => by simp [degH s hs]
  have other : (∑ j ∈ univ.erase i, labelLoad S w j) ≤ ∑ _j ∈ univ.erase i, (13 : ℝ) :=
    sum_le_sum (fun j _ => hw.load_le j)
  norm_num [card_erase_of_mem] at other
  linarith

private lemma column_shape {S L H : Family} {w : Support → ℝ} {M : ℝ}
    (hw : WeightingAt S w M 13) (hm : 25 < M)
    (part : L ∪ H = S) (dis : Disjoint L H)
    (size : L.card = 7) (sizeH : H.card = 6) (deg : ∀ s ∈ L, s.card = 6)
    (degH : ∀ s ∈ H, s.card = 7)
    (light : ∀ s ∈ L, w s ≤ 1) (heavy : ∀ s ∈ H, 1 < w s) (i : Fin 13) :
    count H i ≤ 4 ∧ (count H i = 4 → count L i ≤ 1) ∧ (count H i ≤ 2 → 6 ≤ count L i) := by
  have sub : H ⊆ S := part ▸ subset_union_right
  have split : labelLoad S w i = labelLoad L w i + labelLoad H w i := by
    unfold labelLoad
    rw [← part, filter_union, sum_union (dis.mono (filter_subset _ _) (filter_subset _ _))]
  have low := load_floor hw hm part dis size deg degH light i
  rw [split] at low
  have le (p : Support → Prop) [DecidablePred p] :
      (∑ s ∈ L.filter p, w s) ≤ ((L.filter p).card : ℝ) := by
    simpa using sum_le_sum (s := L.filter p) (f := w) (g := fun _ => (1 : ℝ))
      (fun s hs => light s (mem_filter.mp hs).1)
  have few (h : count H i ≤ 2) : 6 ≤ count L i := by
    have hu : labelLoad H w i ≤ 7 := (small_sum hw sub heavy degH (filter_subset _ _) h).1
    have hl : labelLoad L w i ≤ count L i := le (i ∈ ·)
    have hc : (5 : ℝ) < count L i := by linarith
    have : 5 < count L i := by exact_mod_cast hc
    omega
  let T := H.filter (i ∉ ·)
  let U := L.filter (i ∉ ·)
  have omitted : (∑ s ∈ U, w s) + (∑ s ∈ T, w s) + labelLoad S w i = M := by
    have mass : (∑ s ∈ L, w s) + ∑ t ∈ H, w t = M := by
      rw [← sum_union dis, part, hw.sum_eq]
    have hL : labelLoad L w i + (∑ s ∈ U, w s) = ∑ s ∈ L, w s :=
      sum_filter_add_sum_filter_not L (i ∈ ·) w
    have hH : labelLoad H w i + (∑ s ∈ T, w s) = ∑ s ∈ H, w s :=
      sum_filter_add_sum_filter_not H (i ∈ ·) w
    linarith
  have cH : count H i + T.card = 6 := (card_filter_add_card_filter_not (s := H) (i ∈ ·)).trans sizeH
  have cL : count L i + U.card = 7 := (card_filter_add_card_filter_not (s := L) (i ∈ ·)).trans size
  have hl : (∑ s ∈ U, w s) ≤ U.card := le (i ∉ ·)
  have cap := hw.load_le i
  refine ⟨?_, ?_, few⟩
  · by_contra! h
    have ht : T.card ≤ 1 := by omega
    have hu : (U.card : ℝ) ≤ 7 := by exact_mod_cast (show U.card ≤ 7 by omega)
    have hb := (small_sum hw sub heavy degH (T := T) (filter_subset _ _) (by omega)).2 ht
    linarith
  · intro h
    by_contra! h'
    have hu : (U.card : ℝ) ≤ 5 := by exact_mod_cast (show U.card ≤ 5 by omega)
    have hb := (small_sum hw sub heavy degH (T := T) (filter_subset _ _) (by omega)).1
    linarith

/-- The mixed moment excludes a column with at most two heavy entries.
Then `(a-4)(a-5) ≥ 0` for integer `a` gives the second moment bound. -/
private lemma column_bound (a b : Fin 13 → ℕ)
    (sa : ∑ i, (a i : ℝ) = 42) (sb : ∑ i, (b i : ℝ) = 42)
    (mix : 126 ≤ ∑ i, (a i : ℝ) * b i)
    (shape : ∀ i, b i ≤ 4 ∧ (b i = 4 → a i ≤ 1) ∧ (b i ≤ 2 → 6 ≤ a i)) :
    1186 ≤ (∑ i, (a i : ℝ) * a i) + 8 * ∑ i, (a i : ℝ) * b i := by
  let f (i : Fin 13) : ℝ := 3 * a i + b i - (a i : ℝ) * b i - 3
  have pos (i : Fin 13) : 0 ≤ f i ∧ (b i ≤ 2 → 5 ≤ f i) := by
    obtain ⟨hb, h4, h2⟩ := shape i
    dsimp [f]
    by_cases h : b i ≤ 2
    · have ha' : (6 : ℝ) ≤ a i := by exact_mod_cast h2 h
      have hb' : (b i : ℝ) ≤ 2 := by exact_mod_cast h
      have aux := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
      constructor
      · linarith
      · intro _
        linarith
    · refine ⟨?_, fun hi => (h hi).elim⟩
      rcases (show b i = 3 ∨ b i = 4 by omega) with he | he
      · rw [he]; norm_num; linarith
      · have : (a i : ℝ) ≤ 1 := by exact_mod_cast h4 he
        rw [he]; norm_num; linarith
  have total : ∑ i, f i ≤ 3 := by
    simp only [f, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    norm_num
    linarith
  have floor_b (i : Fin 13) : 3 ≤ b i := by
    by_contra! h
    have hi := (pos i).2 (by omega)
    have hle : f i ≤ ∑ j, f j := single_le_sum (fun j _ => (pos j).1) (mem_univ i)
    linarith
  have bound : (∑ i, (9 * (a i : ℝ) + 20 * b i - 80)) ≤
      ∑ i, ((a i : ℝ) * a i + 8 * ((a i : ℝ) * b i) - 24 * a i) := by
    apply sum_le_sum
    intro i _
    have hb := floor_b i
    obtain ⟨h, h4, _⟩ := shape i
    rcases (show b i = 3 ∨ b i = 4 by omega) with he | he
    · rw [he]
      norm_num
      rcases (show a i ≤ 4 ∨ 5 ≤ a i by omega) with ha | ha
      · have ha' : (a i : ℝ) ≤ 4 := by exact_mod_cast ha
        nlinarith
      · have ha' : (5 : ℝ) ≤ a i := by exact_mod_cast ha
        nlinarith
    · have ha := h4 he
      rw [he]
      rcases (show a i = 0 ∨ a i = 1 by omega) with ha | ha <;> norm_num [ha]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin] at bound
  norm_num at bound
  linarith

/-- The two counts contradict each other for every compressed positive weighting
of mass strictly greater than 25 at capacity 13. -/
theorem mass_le {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {M : ℝ}
    (hw : WeightingAt S w M 13) (hs : S.card ≤ 13) : M ≤ 25 := by
  by_contra! hm
  let L := S.filter fun s => w s ≤ 1
  let H := S.filter fun s => 1 < w s
  let D := ∑ s ∈ L, (1 - w s)
  have split := force_mass_split hw hs (by linarith) le_rfl
  have part : L ∪ H = S := by
    ext s
    simp only [L, H, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (le_or_gt (w s) 1).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have dis : Disjoint L H := disjoint_filter.mpr (fun _ _ hle hlt => not_lt.mpr hle hlt)
  have light : ∀ s ∈ L, w s ≤ 1 := fun _ h => (mem_filter.mp h).2
  have heavy : ∀ s ∈ H, 1 < w s := fun _ h => (mem_filter.mp h).2
  have lower : ∀ s ∈ H, 1 + D ≤ w s := by
    intro s h
    dsimp [D, L]
    linarith [split.min_weight_H s h, split.deficit_eq]
  have small : D < 1 := by
    dsimp [D, L]
    linarith [split.deficit_le]
  obtain ⟨mix, upper⟩ := row_bound hw hm part dis split.card_L split.card_H split.deg_L
    light lower rfl small
  have shape := column_shape hw hm part dis split.card_L split.card_H split.deg_L split.deg_H
    light heavy
  have sa : ∑ i, (count L i : ℝ) = 42 := by
    rw [sum_count split.deg_L, split.card_L]
    norm_num
  have sb : ∑ i, (count H i : ℝ) = 42 := by
    rw [sum_count split.deg_H, split.card_H]
    norm_num
  exact upper.not_ge (column_bound _ _ sa sb mix shape)

end TruthMines.Results.TripleCoverings13Blocks.ColumnMoments
