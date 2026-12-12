import TruthMines.ThirteenBlockTripleCoverings.WeightProfile
import TruthMines.ThirteenBlockTripleCoverings.AffineAttainment

/-!
# Reduction and link inequalities at density 21/11

The two finite exclusions of compressed weightings at exactly this density
are checked separately in `heavy_prefixes.cpp` and `six_set_links.cpp`.
Here we derive the incidence bounds, the improved light caps used for pricing
and the signed excess inequality, including the case of a two-label intersection.
-/

set_option autoImplicit false

namespace TruthMines.ThirteenBlockTripleCoverings.SupportLinks

open Finset

abbrev Support := Finset (Fin 13)
abbrev Family := Finset Support

variable {S : Family} {w : Support → ℝ}

/-- The exact normalized instance tested by the finite verifiers. -/
def Compressed (S : Family) (w : Support → ℝ) : Prop :=
  S.card ≤ 13 ∧ PositiveWeighting S w 21 11

theorem reduction {K : ℝ} (h3 : IsThreeWiseIntersecting S)
    (hf : IsFeasibleWeighting S w K) (hk : 0 < K)
    (h : 21 * K ≤ 11 * ∑ s ∈ S, w s) :
    ∃ T v, Compressed T v := by
  obtain ⟨T, v, -, ht⟩ := rescale_positive (k := 11) (M := 21)
    (by norm_num) (by norm_num) h3 hf hk h
  obtain ⟨U, u, hc, hu⟩ := compress_positive_le_thirteen (by norm_num) (by norm_num) T.card le_rfl ht
  exact ⟨U, u, hc, hu⟩

/-- The fractional conclusion conditional on the finite exclusion. -/
theorem density_of_exclusion (excluded : ∀ T v, ¬ Compressed T v)
    {K : ℝ} (h3 : IsThreeWiseIntersecting S)
    (hf : IsFeasibleWeighting S w K) (hk : 0 < K) :
    11 * ∑ s ∈ S, w s < 21 * K := by
  by_contra! h
  obtain ⟨T, v, ht⟩ := reduction h3 hf hk h
  exact excluded T v ht

/-- On the boundary as well as above it, fourteen blocks suffice and are required. -/
theorem fourteen_of_exclusion (excluded : ∀ T v, ¬ Compressed T v)
    {v k : ℕ} (hk : 3 ≤ k) (hkv : k ≤ v) (hv : v ≤ 2 * k - 2)
    (hdens : 21 * k ≤ 11 * v) : coveringNumber3 v k = 14 := by
  refine le_antisymm (coveringNumber3_le_fourteen hk hkv hv) ?_
  apply le_coveringNumber3_of_forall_not
  · obtain ⟨blocks, hcov⟩ := exists_fourteen_block_covering hk hkv hv
    exact ⟨14, blocks, hcov⟩
  intro b hb blocks hcov
  obtain ⟨T, u, h3, hf, he⟩ :=
    tripleCovering_induces_feasibleWeighting hk hkv (by omega) hcov
  have h := density_of_exclusion excluded h3 hf (by positivity)
  rw [he] at h
  exact hdens.not_gt (by exact_mod_cast h)

theorem offset_of_exclusion (excluded : ∀ T v, ¬ Compressed T v)
    {c k : ℕ} (hc : 2 ≤ c) (hck : 11 * c ≤ k) :
    coveringNumber3 (2 * k - c) k = 14 :=
  fourteen_of_exclusion excluded (by omega) (by omega) (by omega) (by omega)

/-- All the price inequalities obtained by summing loads on a label set. -/
theorem price (hw : PositiveWeighting S w 21 11) (B : Support) (b : ℕ)
    (floor : ∀ s ∈ S, b ≤ (B ∩ s).card) {T : Family} (sub : T ⊆ S) :
    ∑ s ∈ T, (((B ∩ s).card : ℝ) - b) * w s ≤ 11 * B.card - 21 * b := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
  · intro s hs _
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast floor s hs)) (hw.pos s hs).le
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw.sum_eq,
    ← sum_labels_filter_eq_sum_inter]
  have h := sum_le_sum (fun i (_ : i ∈ B) => hw.load_le i)
  rw [sum_const, nsmul_eq_mul] at h
  unfold labelLoad at h
  linarith

theorem intersection_price (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) {T : Family} (sub : T ⊆ S) :
    ∑ u ∈ T, (((s ∩ t ∩ u).card : ℝ) - 1) * w u ≤ 11 * (s ∩ t).card - 21 := by
  simpa using price hw (s ∩ t) 1 (fun u hu => card_pos.mpr (hw.threeWise s hs t ht u hu)) sub

theorem two_le (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) : 2 ≤ (s ∩ t).card := by
  have h := intersection_price hw hs ht (empty_subset S)
  rw [sum_empty] at h
  by_contra hn
  have lt : ((s ∩ t).card : ℝ) ≤ 1 := by exact_mod_cast (show (s ∩ t).card ≤ 1 by omega)
  linarith

theorem pair_price (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) (ne : s ≠ t) :
    (((s ∩ t).card : ℝ) - 1) * (w s + w t) ≤ 11 * (s ∩ t).card - 21 := by
  have h := intersection_price hw hs ht (show ({s,t} : Family) ⊆ S from insert_subset hs (singleton_subset_iff.mpr ht))
  rw [sum_pair ne, inter_eq_left.mpr inter_subset_left,
    inter_eq_left.mpr inter_subset_right, ← mul_add] at h
  exact h

theorem three_of_mass (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) (ne : s ≠ t) (gt : 1 < w s + w t) :
    3 ≤ (s ∩ t).card := by
  by_contra hn
  have h := pair_price hw hs ht ne
  rw [show (s ∩ t).card = 2 by have := two_le hw hs ht; omega] at h
  norm_num at h
  linarith

/-- Two sets of rows avoiding opposite labels must meet one another on the
other labels of the fixed support. Double-count their product of masses. -/
theorem cross_bound (hw : PositiveWeighting S w 21 11) {X Y : Family}
    (sub : X ∪ Y ⊆ S) (dis : Disjoint X Y) (R : Support)
    (meet : ∀ s ∈ X, ∀ t ∈ Y, ((R ∩ s) ∩ t).Nonempty) :
    (∑ s ∈ X, w s) * (∑ t ∈ Y, w t) ≤ (R.card : ℝ) * (11 / 2) ^ 2 := by
  have bound (i : Fin 13) : labelLoad X w i * labelLoad Y w i ≤ (11 / 2) ^ 2 := by
    have h : labelLoad X w i + labelLoad Y w i ≤ 11 := by
      refine le_trans ?_ (hw.load_le i)
      unfold labelLoad
      rw [← sum_union (dis.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        fun t ht _ => (hw.pos t (mem_filter.mp ht).1).le
    have nn (T : Family) (subT : T ⊆ S) : 0 ≤ labelLoad T w i :=
      sum_nonneg fun t ht => (hw.pos t (subT (mem_filter.mp ht).1)).le
    have hn := add_nonneg (nn X (union_subset_iff.mp sub).1) (nn Y (union_subset_iff.mp sub).2)
    nlinarith only [pow_le_pow_left₀ hn h 2, sq_nonneg (labelLoad X w i - labelLoad Y w i)]
  have low (s : Support) (hs : s ∈ X) :
      ∑ t ∈ Y, w t ≤ ∑ i ∈ R ∩ s, labelLoad Y w i := by
    unfold labelLoad
    rw [sum_labels_filter_eq_sum_inter]
    refine sum_le_sum fun t ht => le_mul_of_one_le_left
      (hw.pos t ((union_subset_iff.mp sub).2 ht)).le ?_
    exact_mod_cast (show 1 ≤ (R ∩ s ∩ t).card from card_pos.mpr (meet s hs t ht))
  calc
    _ ≤ ∑ s ∈ X, w s * ∑ i ∈ R ∩ s, labelLoad Y w i := by
      rw [sum_mul]
      exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (low s hs)
        (hw.pos s ((union_subset_iff.mp sub).1 hs)).le
    _ = ∑ i ∈ R, labelLoad X w i * labelLoad Y w i := by
      simp_rw [show ∀ s : Support, R ∩ s = R.filter (· ∈ s) by intro s; ext; simp,
        sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      unfold labelLoad
      simp only [sum_mul, sum_filter, mul_ite, ite_mul, zero_mul, mul_zero]
    _ ≤ _ := by simpa using sum_le_sum fun i (_ : i ∈ R) => bound i

theorem six_floor (hw : PositiveWeighting S w 21 11) {s : Support}
    (hs : s ∈ S) : 6 ≤ s.card := by
  by_contra hn
  have small : (s.card : ℝ) ≤ 5 := by exact_mod_cast (show s.card ≤ 5 by omega)
  obtain ⟨t, ht, eq⟩ : ∃ t ∈ S, (s ∩ t).card = 2 := by
    by_contra! h
    have bound := price hw s 3 (fun t ht => by have := two_le hw hs ht; specialize h t ht; omega)
      (empty_subset S)
    norm_num at bound
    linarith
  obtain ⟨a, b, ne, pair⟩ := card_eq_two.mp eq
  let avoid (i : Fin 13) := S.filter fun t => i ∉ t
  have low (i : Fin 13) : 10 ≤ ∑ u ∈ avoid i, w u := by
    have eq := sum_filter_add_sum_filter_not S (fun u => i ∈ u) w
    have cap := hw.load_le i
    unfold labelLoad at cap
    unfold avoid
    linarith [hw.sum_eq]
  have sub : avoid a ∪ avoid b ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint (avoid a) (avoid b) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨i, hi⟩ := hw.threeWise s hs t ht u (mem_filter.mp hu).1
    rw [pair, mem_inter, mem_insert, mem_singleton] at hi
    rcases hi.1 with rfl | rfl
    · exact (mem_filter.mp hu).2 hi.2
    · exact (mem_filter.mp hv).2 hi.2
  have meet : ∀ u ∈ avoid a, ∀ v ∈ avoid b, (s \ {a,b} ∩ u ∩ v).Nonempty := by
    intro u hu v hv
    obtain ⟨i, hi⟩ := hw.threeWise s hs u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    rw [mem_inter, mem_inter] at hi
    have ia : i ≠ a := by rintro rfl; exact (mem_filter.mp hu).2 hi.1.2
    have ib : i ≠ b := by rintro rfl; exact (mem_filter.mp hv).2 hi.2
    exact ⟨i, by simp [hi, ia, ib]⟩
  have size : ((s \ {a,b}).card : ℝ) ≤ 3 := by
    rw [card_sdiff_of_subset (show ({a,b} : Support) ⊆ s from pair ▸ inter_subset_left),
      card_pair ne]
    exact_mod_cast (show s.card - 2 ≤ 3 by omega)
  have h := cross_bound hw sub dis _ meet
  linarith [mul_le_mul (low a) (low b) (by norm_num) (by linarith [low a])]

theorem heavy_meets (hw : PositiveWeighting S w 21 11) {s : Support} (hs : s ∈ S)
    (heavy : 1 < w s) : ∀ t ∈ S, 3 ≤ (s ∩ t).card := by
  intro t ht
  by_cases ne : s = t
  · rw [ne, inter_self]
    exact le_trans (by decide : 3 ≤ 6) (six_floor hw ht)
  exact three_of_mass hw hs ht ne (by linarith [hw.pos t ht])

theorem heavy_floor (hw : PositiveWeighting S w 21 11) {s : Support} (hs : s ∈ S)
    (heavy : 1 < w s) : 7 ≤ s.card := by
  by_contra hn
  have h := price hw s 3 (heavy_meets hw hs heavy) (singleton_subset_iff.mpr hs)
  rw [sum_singleton, inter_self, show s.card = 6 by have := six_floor hw hs; omega] at h
  norm_num at h
  linarith

/-- Column filter in the six-set search. A light seven-set satisfies the
same bounds as a heavy seven-set for groups of one, two or three. -/
theorem seven_weight (hw : PositiveWeighting S w 21 11) {s : Support}
    (hs : s ∈ S) (seven : s.card = 7) : w s ≤ 7 / 2 := by
  by_cases light : w s ≤ 1
  · linarith
  have h := price hw s 3 (heavy_meets hw hs (not_le.mp light)) (singleton_subset_iff.mpr hs)
  rw [sum_singleton, inter_self, seven] at h
  norm_num at h
  linarith

theorem seven_pair (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) (ne : s ≠ t)
    (ds : s.card = 7) (dt : t.card = 7) : w s + w t ≤ 6 := by
  by_contra! h
  have big (a b : Support) (ha : a ∈ S) (hb : b ∈ S)
      (na : a ≠ b) (da : a.card = 7) (wa : 1 < w a) (over : 4 ≤ (a ∩ b).card) :
      4 * w a + w b ≤ 14 := by
    have q := price hw a 3 (heavy_meets hw ha wa)
      (show ({a,b} : Family) ⊆ S from insert_subset ha (singleton_subset_iff.mpr hb))
    rw [sum_pair na, inter_self, da] at q
    norm_num at q
    have hr : (4 : ℝ) ≤ (a ∩ b).card := by exact_mod_cast over
    nlinarith [mul_le_mul_of_nonneg_right hr (hw.pos b hb).le]
  have ge := three_of_mass hw hs ht ne (by linarith)
  rcases ge.eq_or_lt with he | gt
  · have q := pair_price hw hs ht ne
    rw [← he] at q
    norm_num at q
    linarith
  have f := big s t hs ht ne ds (by linarith [seven_weight hw ht dt]) gt
  have g := big t s ht hs ne.symm dt (by linarith [seven_weight hw hs ds])
    (by rw [inter_comm]; exact gt)
  linarith

theorem seven_triple (hw : PositiveWeighting S w 21 11) {s t u : Support}
    (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (ds : s.card = 7) (dt : t.card = 7) (du : u.card = 7) : w s + w t + w u ≤ 9 := by
  linarith [seven_pair hw hs ht st ds dt, seven_pair hw hs hu su ds du,
    seven_pair hw ht hu tu dt du]

theorem total_load (hw : PositiveWeighting S w 21 11) :
    ∑ s ∈ S, (s.card : ℝ) * w s ≤ 143 := by
  have h := price hw univ 0 (fun _ _ => Nat.zero_le _) (Subset.refl S)
  norm_num at h
  exact h

theorem six_load (hw : PositiveWeighting S w 21 11) {s : Support}
    (hs : s ∈ S) (six : s.card = 6) :
    ∑ t ∈ S.erase s, (((s ∩ t).card : ℝ) - 3) * w t ≤ 3 - 3 * w s := by
  have h := price hw s 0 (fun _ _ => Nat.zero_le _) (Subset.refl S)
  simp only [Nat.cast_zero, sub_zero, mul_zero] at h
  have eq := hw.sum_eq
  rw [← sum_erase_add _ _ hs, inter_self, six] at h
  rw [← sum_erase_add _ _ hs] at eq
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  norm_num at h
  linarith

theorem budgets (hc : Compressed S w) :
    let H := S.filter fun s => 1 < w s
    let L := S.filter fun s => s.card = 6
    8 + (H.card : ℝ) ≤ ∑ s ∈ H, w s ∧
    (∑ s ∈ H, ((s.card : ℝ) - 6) * w s) ≤ 17 ∧
    4 ≤ ∑ s ∈ L, w s := by
  let H := S.filter fun s => 1 < w s
  let L := S.filter fun s => s.card = 6
  have sub : H ⊆ S := filter_subset _ _
  have hw := hc.2
  refine ⟨?_, ?_, ?_⟩
  · have hl : ∑ s ∈ S \ H, w s ≤ ∑ _s ∈ S \ H, (1 : ℝ) :=
      sum_le_sum fun s hs => le_of_not_gt fun h =>
        (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1, h⟩)
    rw [sum_const, nsmul_eq_mul] at hl
    have hcard : ((S \ H).card : ℝ) + H.card ≤ 13 :=
      by exact_mod_cast (card_sdiff_add_card_eq_card sub).trans_le hc.1
    linarith [(sum_sdiff (f := w) sub).trans hw.sum_eq]
  · have h := price hw univ 6 (by simpa using fun s hs => six_floor hw hs) sub
    norm_num at h
    exact h
  · have h : ∑ s ∈ S, (7 - (s.card : ℝ)) * w s ≤ ∑ s ∈ L, w s := by
      unfold L
      rw [sum_filter]
      refine sum_le_sum fun s hs => ?_
      split_ifs with he
      · norm_num [he]
      have h7 : (7 : ℝ) ≤ s.card := by
        exact_mod_cast (show 7 ≤ s.card by have := six_floor hw hs; omega)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw.pos s hs).le
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw.sum_eq] at h
    linarith [total_load hw]

/-- The weight needed on any prefix containing the regular heavies.
A future row of degree `d` contributes at least `d - 8` on the left. -/
theorem prefix_mass (hc : Compressed S w) {H P : Family}
    (defH : H = S.filter fun s => 1 < w s) (sub : P ⊆ H)
    (later : ∀ s ∈ H \ P, 8 ≤ s.card) :
    2 * (H.card : ℝ) - 1 + (∑ s ∈ P, ((s.card : ℝ) - 7)) +
      (∑ s ∈ H \ P, ((s.card : ℝ) - 8)) ≤ ∑ s ∈ P, w s := by
  have heavy (s : Support) (hs : s ∈ H) : s ∈ S ∧ 1 < w s :=
    mem_filter.mp (defH ▸ hs)
  have first : ∑ s ∈ P, ((s.card : ℝ) - 7) ≤
      ∑ s ∈ P, (((s.card : ℝ) - 6) * w s - w s) := by
    refine sum_le_sum fun s hs => ?_
    have h := heavy s (sub hs)
    have deg : (7 : ℝ) ≤ s.card := by exact_mod_cast heavy_floor hc.2 h.1 h.2
    nlinarith only [mul_nonneg (sub_nonneg.mpr deg) (sub_nonneg.mpr h.2.le)]
  have rest : ∑ s ∈ H \ P, ((s.card : ℝ) - 8) ≤
      ∑ s ∈ H \ P, (((s.card : ℝ) - 6) * w s - 2 * w s) := by
    refine sum_le_sum fun s hs => ?_
    have h := heavy s (mem_sdiff.mp hs).1
    have deg : (8 : ℝ) ≤ s.card := by exact_mod_cast later s hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr deg) (sub_nonneg.mpr h.2.le)]
  have lo : 8 + (H.card : ℝ) ≤ ∑ s ∈ H, w s := defH.symm ▸ (budgets hc).1
  have hi : ∑ s ∈ H, ((s.card : ℝ) - 6) * w s ≤ 17 := defH.symm ▸ (budgets hc).2.1
  rw [← sum_sdiff sub] at lo hi
  simp only [sum_sub_distrib, ← mul_sum] at first rest ⊢
  linarith

/-- Charging the reciprocal of each light cap counts at most the available rows.
The cap numerators are in thirds and the charge is doubled to keep it integral. -/
theorem count_charge (hc : Compressed S w) {H : Family} (sub : H ⊆ S)
    (p : Support → ℝ) (pos : ∀ t ∈ S \ H, 0 < p t)
    (cap : ∀ t ∈ S \ H, 3 * w t ≤ p t) :
    ∑ t ∈ S \ H, 6 / p t * w t ≤ 2 * (13 - (H.card : ℝ)) := by
  have size : ((S \ H).card : ℝ) + H.card ≤ 13 :=
    by exact_mod_cast (card_sdiff_add_card_eq_card sub).trans_le hc.1
  refine le_trans (b := ∑ _t ∈ S \ H, (2 : ℝ)) (sum_le_sum fun t ht => ?_) ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (pos t ht)]
    linarith [cap t ht]
  rw [sum_const, nsmul_eq_mul]
  linarith

/-- Dual check allowing a different upper bound on every light row.
Apply to heavy weights after the mandatory unit has been subtracted.
Unused light variables can be assigned weight zero. -/
theorem capped_dual {ι : Type*} (I : Finset ι) (T : Family)
    (x cap : Support → ℝ) (A : ι → Support → ℝ) (b y : ι → ℝ) (D : ℝ)
    (nonneg : ∀ t ∈ T, 0 ≤ x t)
    (feasible : ∀ i ∈ I, ∑ t ∈ T, A i t * x t ≤ b i)
    (prices : ∀ i ∈ I, 0 ≤ y i)
    (limits : ∀ t ∈ T, 0 ≤ cap t ∧ (D ≤ ∑ i ∈ I, y i * A i t ∨ x t ≤ cap t)) :
    D * ∑ t ∈ T, x t ≤ (∑ i ∈ I, y i * b i) +
      ∑ t ∈ T, cap t * max 0 (D - ∑ i ∈ I, y i * A i t) := by
  let p := fun t => ∑ i ∈ I, y i * A i t
  have h : (∑ t ∈ T, p t * x t) ≤ ∑ i ∈ I, y i * b i := by
    simp only [p, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_le_sum fun i hi => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (feasible i hi) (prices i hi)
  refine le_trans ?_ (add_le_add_left h _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  change D * x t ≤ p t * x t + cap t * max 0 (D - p t)
  rcases le_or_gt D (p t) with le | lt
  · exact (mul_le_mul_of_nonneg_right le (nonneg t ht)).trans
      (le_add_of_nonneg_right (mul_nonneg (limits t ht).1 (le_max_left _ _)))
  rw [max_eq_right (sub_nonneg.mpr lt.le)]
  have hc := (limits t ht).2.resolve_left lt.not_ge
  nlinarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr lt.le)]

/-- If a two-label intersection occurs, every heavy meets exactly one label. -/
theorem split_pair (hw : PositiveWeighting S w 21 11) {s t : Support}
    (hs : s ∈ S) (ht : t ∈ S) (pair : (s ∩ t).card = 2)
    {u : Support} (hu : u ∈ S) (heavy : 1 < w u) :
    (s ∩ t ∩ u).card = 1 := by
  have h := intersection_price hw hs ht (singleton_subset_iff.mpr hu)
  rw [sum_singleton, pair] at h
  norm_num at h
  rw [← inter_assoc] at h
  have lo : 1 ≤ (s ∩ t ∩ u).card := card_pos.mpr (hw.threeWise s hs t ht u hu)
  by_contra hn
  have hi : (2 : ℝ) ≤ (s ∩ t ∩ u).card := by
    exact_mod_cast (show 2 ≤ (s ∩ t ∩ u).card by omega)
  nlinarith [mul_le_mul_of_nonneg_right hi (hw.pos u hu).le]

noncomputable def excess (s t : Support) : ℝ := ((s ∩ t).card : ℝ) - 3

/-- The numerator of the light cap in thirds. A missing splitting pair
forces all mixed excess to be paid out of the three units of slack. -/
theorem light_cap (hw : PositiveWeighting S w 21 11) {s : Support}
    (hs : s ∈ S) (six : s.card = 6) {H : Family} (sub : H ⊆ S)
    (heavy : ∀ t ∈ H, 1 < w t)
    (noSplit : ¬ ∃ p ⊆ s, p.card = 2 ∧ ∀ t ∈ H, (p ∩ t).card = 1) :
    3 * w s + ∑ t ∈ H, excess s t ≤ 3 := by
  have floor (t : Support) (ht : t ∈ S) : 3 ≤ (s ∩ t).card := by
    by_contra hn
    have he : (s ∩ t).card = 2 := by have := two_le hw hs ht; omega
    exact noSplit ⟨s ∩ t, inter_subset_left, he,
      fun u hu => split_pair hw hs ht he (sub hu) (heavy u hu)⟩
  have nn (t : Support) (ht : t ∈ S) : 0 ≤ excess s t :=
    sub_nonneg.mpr (by exact_mod_cast floor t ht)
  have he : H ⊆ S.erase s := by
    intro t ht
    refine mem_erase.mpr ⟨?_, sub ht⟩
    rintro rfl
    have := heavy_floor hw hs (heavy _ ht)
    omega
  have h : ∑ t ∈ H, excess s t ≤ ∑ t ∈ S.erase s, excess s t * w t := by
    refine le_trans (sum_le_sum fun t ht =>
      le_mul_of_one_le_right (nn t (sub ht)) (heavy t ht).le) ?_
    exact sum_le_sum_of_subset_of_nonneg he fun t ht _ =>
      mul_nonneg (nn t (mem_erase.mp ht).2) (hw.pos t (mem_erase.mp ht).2).le
  have bound := six_load hw hs six
  unfold excess at *
  linarith

/-- If there are eight or more heavies, all rows have degree six or seven.
There are four or five six-sets. In the case of four, a single additional
light seven-set is allowed. -/
theorem large_shape (hc : Compressed S w)
    (many : 8 ≤ (S.filter fun s => 1 < w s).card) :
    let L := S.filter fun s => s.card = 6
    4 ≤ L.card ∧ L.card ≤ 5 ∧ 8 ≤ (S \ L).card ∧
    ∀ t ∈ S \ L, t.card = 7 := by
  let L := S.filter fun s => s.card = 6
  let H := S.filter fun s => 1 < w s
  have hw := hc.2
  have light (s : Support) (hs : s ∈ L) : w s ≤ 1 := by
    by_contra! h
    have := heavy_floor hw (mem_filter.mp hs).1 h
    have := (mem_filter.mp hs).2
    omega
  have sub : H ⊆ S \ L := fun s hs => mem_sdiff.mpr ⟨(mem_filter.mp hs).1,
    fun h => (mem_filter.mp hs).2.not_ge (light s h)⟩
  have ge : 8 ≤ (S \ L).card := many.trans (card_le_card sub)
  have size := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
  have mass : 4 ≤ ∑ s ∈ L, w s := (budgets hc).2.2
  have small : (∑ s ∈ L, w s) ≤ (L.card : ℝ) :=
    by simpa using sum_le_sum (fun s hs => light s hs)
  have low : 4 ≤ L.card := by exact_mod_cast mass.trans small
  have total := hc.1
  have high : L.card ≤ 5 := by omega
  refine ⟨low, high, ge, ?_⟩
  intro t ht
  have htS : t ∈ S := (mem_sdiff.mp ht).1
  have hne : t.card ≠ 6 := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨htS, h⟩)
  have floor := six_floor hw htS
  by_contra bad
  have deg : (8 : ℝ) ≤ t.card := by exact_mod_cast (show 8 ≤ t.card by omega)
  have cost : w t ≤ ∑ s ∈ S \ L, ((s.card : ℝ) - 7) * w s := by
    refine le_trans (le_mul_of_one_le_left (hw.pos t htS).le
      (show 1 ≤ (t.card : ℝ) - 7 by linarith))
      (single_le_sum (f := fun s : Support => ((s.card : ℝ) - 7) * w s) ?_ ht)
    intro s hs
    have hsS := (mem_sdiff.mp hs).1
    have hn : s.card ≠ 6 := fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨hsS, h⟩)
    have h7 : (7 : ℝ) ≤ s.card := by
      exact_mod_cast (show 7 ≤ s.card by have := six_floor hw hsS; omega)
    exact mul_nonneg (by linarith) (hw.pos s hsS).le
  have bound : 4 + w t ≤ ∑ s ∈ L, w s := by
    have inc := total_load hw
    have eq := hw.sum_eq
    have subL : L ⊆ S := filter_subset _ _
    rw [← sum_sdiff subL] at inc eq
    have six : ∑ s ∈ L, (s.card : ℝ) * w s = 6 * ∑ s ∈ L, w s := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => by rw [show s.card = 6 from (mem_filter.mp hs).2]; norm_num
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at cost
    linarith
  have five : (L.card : ℝ) ≤ 5 := by exact_mod_cast high
  have notH : t ∉ H := fun h => (mem_filter.mp h).2.not_ge (by linarith)
  have strict : H ⊂ S \ L := ⟨sub, fun rev => notH (rev ht)⟩
  have card := card_lt_card strict
  have h8 : 8 ≤ H.card := many
  have four : (L.card : ℝ) ≤ 4 := by exact_mod_cast (show L.card ≤ 4 by omega)
  linarith [hw.pos t htS]

/-- Signed excess inequality for the four- and five-light searches. The
diagonal is included. An off-diagonal term can be negative only for a
pair of combined weight exactly one. -/
theorem signed_excess (hw : PositiveWeighting S w 21 11)
    {L : Family} (sub : L ⊆ S) (six : ∀ s ∈ L, s.card = 6)
    (low : 4 ≤ ∑ s ∈ L, w s) (high : L.card ≤ 5) :
    (∑ s ∈ L, ∑ t ∈ L, excess s t) +
      2 * (∑ s ∈ L, ∑ t ∈ S \ L, excess s t * w t) ≤
      9 * (L.card : ℝ) - 6 * ∑ s ∈ L, w s := by
  have pair (s : Support) (hs : s ∈ L) (t : Support) (ht : t ∈ L) (ne : s ≠ t) :
      1 ≤ w s + w t := by
    have st : ({s, t} : Family) ⊆ L := by
      intro u hu
      rw [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have small : ∑ u ∈ L \ {s, t}, w u ≤ ∑ _u ∈ L \ {s, t}, (1 : ℝ) := by
      refine sum_le_sum fun u hu => ?_
      have mem := (mem_sdiff.mp hu).1
      by_contra! h
      have := heavy_floor hw (sub mem) h
      have := six u mem
      omega
    rw [sum_const, nsmul_eq_mul] at small
    have bound : ((L \ {s, t}).card : ℝ) ≤ 3 := by
      exact_mod_cast (show (L \ {s,t}).card ≤ 3 by
        rw [card_sdiff_of_subset st, card_pair ne]; omega)
    have eq := sum_sdiff st (f := w)
    rw [sum_pair ne] at eq
    linarith
  have cost : (∑ s ∈ L, ∑ t ∈ S \ L, excess s t * w t) +
      (∑ s ∈ L, ∑ t ∈ L, excess s t * w t) ≤ ∑ _s ∈ L, (3 : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    rw [sum_sdiff sub]
    have h := six_load hw (sub hs) (six s hs)
    unfold excess
    rw [← sum_erase_add _ _ (sub hs), inter_self, six s hs]
    norm_num at *
    linarith
  have flip : (∑ s ∈ L, ∑ t ∈ L, excess s t * w s) =
      ∑ s ∈ L, ∑ t ∈ L, excess s t * w t := by
    rw [sum_comm]
    unfold excess
    simp_rw [inter_comm]
  have diag : (∑ s ∈ L, ∑ t ∈ L, if t = s then 6*w s - 3 else 0) =
      ∑ s ∈ L, (6*w s - 3) := sum_congr rfl fun s hs => by simp [hs]
  have both : (∑ s ∈ L, ∑ t ∈ L, (excess s t + if t = s then 6*w s - 3 else 0)) ≤
      ∑ s ∈ L, ∑ t ∈ L, excess s t * (w s + w t) := by
    refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
    by_cases h : t = s
    · subst t
      norm_num [excess, six s hs]
      linarith
    rw [ite_eq_right h, add_zero]
    rcases (pair s hs t ht (Ne.symm h)).eq_or_lt with he | gt
    · rw [← he, mul_one]
    have hc := three_of_mass hw (sub hs) (sub ht) (Ne.symm h) gt
    exact le_mul_of_one_le_right (sub_nonneg.mpr (by exact_mod_cast hc)) gt.le
  simp only [mul_add, sum_add_distrib, diag, flip, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul] at both cost
  linarith

end TruthMines.ThirteenBlockTripleCoverings.SupportLinks
