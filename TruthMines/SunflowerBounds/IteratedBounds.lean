import TruthMines.SunflowerBounds.CenterDeletion

/-!
# Iterated upper bounds for sunflower-free families of triples

At each step we bound the same family twice. Counting incidences is most
effective when few anchors have large private families. Deleting the centers
of all such families is most effective when there are many. The exchange
theorem lets us repeat this argument on the undeleted family.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerBounds

variable {α : Type*} [DecidableEq α] {F M S : Finset (Finset α)} {D q : ℕ}

private lemma count_anchors (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (hm : M ⊆ F)
    (h : NoExchange F M q) (hq : 4 ≤ q) (hs : S ⊆ M)
    {t : ℕ} (small : ∀ T ∈ M \ S, (privateFamily F M T).card ≤ t) :
    2 * F.card ≤ (M \ S).card * (sunflowerB D + t) +
      S.card * (sunflowerB D + sunflowerH D) := by
  let f := fun T => (closedNeighborhood F T).card + (privateFamily F M T).card
  refine (anchor_cover_double_count F M (h.cover (by omega) h3)).trans ?_
  change ∑ T ∈ M, f T ≤ _
  rw [← Finset.sum_sdiff hs]
  apply Nat.add_le_add
  · rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro T ht
    exact Nat.add_le_add
      (closedNeighborhood_card_le (by omega) h3 hf (hm (Finset.mem_sdiff.mp ht).1)) (small T ht)
  · rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro T ht
    exact Nat.add_le_add (closedNeighborhood_card_le (by omega) h3 hf (hm (hs ht)))
      (intersecting_triples_card_le_h hD h3 hf (Finset.filter_subset _ F)
        (h.intersecting hq h3 (hs ht)))

/-- The factor on the right bounds twice the family size per anchor. -/
private lemma base_count (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (hm : M ⊆ F) (h : NoExchange F M 4) :
    2 * F.card ≤ M.card * (sunflowerB D + sunflowerH D) := by
  simpa using count_anchors hD h3 hf hm h le_rfl (Finset.Subset.refl M)
    (t := 0) (by simp)

private lemma split_anchors (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (hm : M ⊆ F) (hM : IsSetMatching M)
    (h : NoExchange F M (2 * q)) (hq : 4 ≤ q) :
    ∃ (R N : Finset (Finset α)) (l : ℕ),
      IsThreeUniform R ∧ IsSunflowerFree (D + 1) R ∧ N ⊆ R ∧ IsSetMatching N ∧
      NoExchange R N q ∧ N.card + l = M.card ∧
      2 * F.card ≤ N.card * (sunflowerB D + (2 * q - 2) * D) +
        l * (sunflowerB D + sunflowerH D) ∧
      F.card ≤ R.card + l * sunflowerH D := by
  by_cases hne : F.Nonempty
  · obtain ⟨A₀, ha⟩ := hne
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp (show 0 < A₀.card by rw [h3 A₀ ha]; decide)
    let S := M.filter fun T => (2 * q - 2) * D < (privateFamily F M T).card
    have hs : S ⊆ M := Finset.filter_subset _ M
    have hl : ∀ T ∈ S, (2 * q - 2) * D < (privateFamily F M T).card :=
      fun T ht => (Finset.mem_filter.mp ht).2
    have hex : ∀ T : Finset α, ∃ x, T ∈ S →
        x ∈ T ∧ ∀ A ∈ privateFamily F M T, x ∈ A := by
      intro T
      by_cases ht : T ∈ S
      · have hpriv : T ∈ privateFamily F M T := by
          refine Finset.mem_filter.mpr ⟨hm (hs ht), ?_, fun U hu hne' => hM (hs ht) hu hne'.symm⟩
          obtain ⟨x, hx⟩ := Finset.card_pos.mp
            (show 0 < T.card by rw [h3 T (hm (hs ht))]; decide)
          exact Finset.not_disjoint_iff.mpr ⟨x, hx, hx⟩
        obtain ⟨x, hx⟩ := intersecting_triples_star_of_gt_four_mul hD h3 hf
          (Finset.filter_subset _ F) (h.intersecting (by omega) h3 (hs ht))
          (lt_of_le_of_lt (Nat.mul_le_mul_right D (by omega)) (hl T ht))
        exact ⟨x, fun _ => ⟨hx T hpriv, hx⟩⟩
      · exact ⟨x₀, fun hts => (ht hts).elim⟩
    choose c hc using hex
    let R := F.filter fun A => Disjoint A (S.image c)
    have hr : R ⊆ F := Finset.filter_subset _ _
    have hn : M \ S ⊆ R := by
      intro T ht
      obtain ⟨htm, hts⟩ := Finset.mem_sdiff.mp ht
      refine Finset.mem_filter.mpr ⟨hm htm, Finset.disjoint_left.mpr ?_⟩
      intro x hx hxc
      obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hxc
      exact Finset.disjoint_left.mp (hM htm (hs hu) (fun he => hts (he ▸ hu))) hx (hc U hu).1
    obtain ⟨_, _, hp⟩ := (isSunflowerFree_iff_three_obstructions (by omega) h3).mp hf
    refine ⟨R, M \ S, S.card, fun T ht => h3 T (hr ht),
      fun P hpr => hf P (hpr.trans hr), hn, isSetMatching_subset Finset.sdiff_subset hM,
      h.delete_centers hD (by omega) h3 hM hp hs hl c hc, Finset.card_sdiff_add_card_eq_card hs,
      count_anchors hD h3 hf hm h (by omega) hs ?_, ?_⟩
    · intro T ht
      obtain ⟨htm, hts⟩ := Finset.mem_sdiff.mp ht
      exact le_of_not_gt fun hgt => hts (Finset.mem_filter.mpr ⟨htm, hgt⟩)
    · have hcut : F \ R ⊆ S.biUnion (fun T => F.filter (fun A => c T ∈ A)) := by
        intro A ha'
        obtain ⟨haf, har⟩ := Finset.mem_sdiff.mp ha'
        have hd : ¬ Disjoint A (S.image c) := fun hd => har (Finset.mem_filter.mpr ⟨haf, hd⟩)
        obtain ⟨x, hx, hxc⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp hxc
        exact Finset.mem_biUnion.mpr ⟨T, ht, Finset.mem_filter.mpr ⟨haf, hx⟩⟩
      have hdel := (Finset.card_le_card hcut).trans
        (Finset.card_biUnion_le_card_mul S _ (sunflowerH D) fun T _ =>
          vertexDegree_le_sunflowerH (by omega) h3 hf (c T))
      have := Finset.card_sdiff_add_card_eq_card hr
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hm h3 hf h ⊢
    have he := Finset.subset_empty.mp hm
    subst M
    exact ⟨∅, ∅, 0, h3, hf, hm, hM, (fun K hk _ _ _ _ _ => by
      rw [Finset.subset_empty.mp hk]; simp), by simp⟩

/-- Numerator and denominator of the bound on twice the family size per anchor.
At a useful step the two weights make the coefficients of retained and
removed anchors equal. If either weight would be nonpositive, skip the step. -/
def deletionRatio (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (sunflowerB D + sunflowerH D, 1)
  | k + 1 =>
    let p := deletionRatio D k
    let h := sunflowerH D
    let t := (2 * (4 * 2 ^ k) - 2) * D
    if 2 * h * p.2 < p.1 ∧ t < h then
      let x := p.1 - 2 * h * p.2
      let y := h - t
      (x * (sunflowerB D + t) + y * p.1, x + y * p.2)
    else p

private lemma balance {f r n l B h t a b : ℕ}
    (hc : 2 * f ≤ n * (B + t) + l * (B + h))
    (hd : f ≤ r + l * h) (hr : 2 * r * b ≤ n * a)
    (ha : 2 * h * b < a) (ht : t < h) :
    let x := a - 2 * h * b
    let y := h - t
    2 * f * (x + y * b) ≤ (n + l) * (x * (B + t) + y * a) := by
  intro x y
  have he : x * (B + h) + y * (2 * h * b) = x * (B + t) + y * a := by
    have hex : x + 2 * h * b = a := Nat.sub_add_cancel ha.le
    have hey : y + t = h := Nat.sub_add_cancel ht.le
    linarith only [congrArg (fun z => z * y) hex, congrArg (fun z => z * x) hey]
  have hres : 2 * f * b ≤ n * a + l * (2 * h * b) := by
    linarith only [Nat.mul_le_mul_right (2 * b) hd, hr]
  calc
    _ ≤ n * (x * (B + t) + y * a) + l * (x * (B + h) + y * (2 * h * b)) := by
      linarith only [Nat.mul_le_mul_left x hc, Nat.mul_le_mul_left y hres]
    _ = _ := by rw [he, Nat.add_mul]

private lemma iterated_count (hD : 4 ≤ D) (k : ℕ) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (hm : M ⊆ F) (hM : IsSetMatching M)
    (h : NoExchange F M (4 * 2 ^ k)) :
    0 < (deletionRatio D k).2 ∧
      2 * F.card * (deletionRatio D k).2 ≤ M.card * (deletionRatio D k).1 := by
  induction k generalizing F M with
  | zero =>
    simp only [pow_zero, mul_one] at h
    simpa [deletionRatio] using base_count hD h3 hf hm h
  | succ k ih =>
    rw [pow_succ, show 4 * (2 ^ k * 2) = 2 * (4 * 2 ^ k) by ring] at h
    rw [deletionRatio]
    dsimp only
    split
    · next hu =>
      obtain ⟨R, N, l, hr, hfr, hn, hN, hx, hc, hcount, hcut⟩ :=
        split_anchors hD h3 hf hm hM h (Nat.le_mul_of_pos_right _ (by positivity))
      have hres := (ih hr hfr hn hN hx).2
      refine ⟨Nat.add_pos_left (Nat.sub_pos_of_lt hu.1) _, ?_⟩
      rw [← hc]
      exact balance hcount hcut hres hu.1 hu.2
    · exact ih h3 hf hm hM fun K hk hK hw =>
        h K hk hK (hw.trans (by omega))

/-- An explicit bound for every depth. One can minimize over depths and
combine it with the older bound for small petal counts. -/
def iteratedUpperBound (D k : ℕ) : ℕ :=
  D * (deletionRatio D k).1 / (2 * (deletionRatio D k).2)

theorem iterated_sunflower_bound (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (k : ℕ) :
    F.card ≤ iteratedUpperBound D k := by
  obtain ⟨M, hm, hM, hmax⟩ := exists_max_matching F
  have hcard := ((isSunflowerFree_iff_three_obstructions (by omega) h3).mp hf).1 M hm hM
  obtain ⟨hb, hc⟩ := iterated_count hD k h3 hf hm hM (noExchange_of_maximum h3 hm hM hmax _)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * (deletionRatio D k).2)).mpr
  rw [← Nat.mul_assoc, Nat.mul_comm F.card]
  exact hc.trans (Nat.mul_le_mul_right _ hcard)

open TruthMines.Core.ChvatalHanson

private lemma degree_bounds (hD : 4 ≤ D) :
    D * D ≤ sunflowerH D ∧ sunflowerH D ≤ D * D + D ∧
    2 * sunflowerH D ≤ sunflowerB D ∧ sunflowerB D ≤ 3 * sunflowerH D := by
  have hh : D * D ≤ sunflowerH D := Nat.le_add_right _ _
  have hu : sunflowerH D ≤ D * D + D := by
    have hq : D / ((D + 1) / 2) ≤ 2 :=
      (Nat.div_le_iff_le_mul (by omega)).mpr (by omega)
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left (D / 2) hq).trans (by omega)) _
  have hg : sunflowerG D ≤ sunflowerH D :=
    Nat.add_le_add (Nat.mul_le_mul_left D (by omega))
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega)))
  have hgl : D * (D - 1) ≤ sunflowerG D := Nat.le_add_right _ _
  rw [Nat.mul_sub, mul_one] at hgl
  have := Nat.mul_le_mul_left D hD
  unfold sunflowerB
  omega

private lemma strict_gain {B h x y : ℕ} (hD : 11 ≤ D)
    (hh : D * D ≤ h) (hl : 2 * h ≤ B) (hu : B ≤ 3 * h)
    (hx : x + 2 * h = B + h) (hy : y + 6 * D = h) :
    D * (x * (B + 6 * D) + y * (B + h)) / (2 * (x + y)) <
      2 * h + (D - 2) * (B + h) / 2 := by
  have hpos : 0 < x := by have := Nat.mul_le_mul_left D hD; omega
  have he : x + h = B := by omega
  have hmargin : 2 * (x + y) + D ≤ D * y := by
    have hmul := Nat.mul_le_mul_left (D - 6) hh
    have hhstep : D * (D * D) + 6 * h ≤ D * h + 6 * (D * D) := by
      have heq : D - 6 + 6 = D := Nat.sub_add_cancel (by omega)
      linarith only [hmul, congrArg (· * (D * D)) heq, congrArg (· * h) heq]
    have hsq : 12 * D ≤ D * D + 11 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
      nlinarith
    linarith only [hhstep, Nat.mul_le_mul_left D hsq, hu, he, hy, congrArg (D * ·) hy]
  have hdiff : D * (x * (B + 6 * D) + y * (B + h)) + D * x ≤
      (4 * h + (D - 2) * (B + h)) * (x + y) := by
    have hd : (D - 2) * (B + h) + 2 * (B + h) = D * (B + h) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    linarith only [Nat.mul_le_mul_left x hmargin, congrArg (D * x * ·) hy,
      congrArg (fun z => z * (x + y)) he, congrArg (fun z => z * (x + y)) hd]
  have hround : 4 * h + (D - 2) * (B + h) ≤
      2 * (2 * h + (D - 2) * (B + h) / 2) + 1 := by omega
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have hgap : x + y < D * x := by
    have := Nat.mul_le_mul_right x hD
    omega
  linarith only [hgap, hdiff, Nat.mul_le_mul_right (x + y) hround]

/-- Already the first simultaneous deletion step strictly improves the previous
one- or two-center estimate for every petal count at least eleven. -/
theorem iteratedUpperBound_lt_sunflowerUpperBound (hD : 10 ≤ D) :
    iteratedUpperBound D 1 < sunflowerUpperBound D := by
  rcases hD.eq_or_lt with rfl | hD
  · decide
  have hD : 11 ≤ D := hD
  obtain ⟨hh, _, hl, hu⟩ := degree_bounds (D := D) (by omega)
  have := Nat.mul_le_mul_left D hD
  refine lt_of_lt_of_le ?_ (le_max_of_le_right (le_max_right (boundOne D) (boundTwo D)))
  simp only [iteratedUpperBound, deletionRatio, pow_zero, mul_one,
    show 2 * 4 - 2 = (6 : ℕ) by decide, ite_eq_left (show
      2 * sunflowerH D < sunflowerB D + sunflowerH D ∧ 6 * D < sunflowerH D by omega)]
  exact strict_gain hD hh hl hu (Nat.sub_add_cancel (by omega)) (Nat.sub_add_cancel (by omega))

/-- The published right-hand side from Axante et al., Theorem 4.2 (with
integer rounding), also exceeds the one-step estimate throughout this range. -/
theorem iteratedUpperBound_lt_axante (hD : 10 ≤ D) :
    iteratedUpperBound D 1 < D * (3 * sunflowerH D + sunflowerG D - 1) / 2 := by
  obtain ⟨hh, _, hl, _⟩ := degree_bounds (D := D) (by omega)
  have hg : sunflowerG D + D ≤ sunflowerH D := by
    unfold sunflowerG sunflowerH chvatalHanson
    rw [Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (D / 2)
      (Nat.div_le_div_right (c := (D + 1) / 2) (Nat.sub_le D 1))
    have := Nat.mul_le_mul_left D hD
    omega
  have hb : sunflowerB D + sunflowerH D ≤ 3 * sunflowerH D + sunflowerG D - 1 := by
    unfold sunflowerB
    omega
  refine (iteratedUpperBound_lt_sunflowerUpperBound hD).trans_le ?_
  refine le_trans (b := D * (sunflowerB D + sunflowerH D) / 2) ?_
    (Nat.div_le_div_right (Nat.mul_le_mul_left D hb))
  have hpriv := (Nat.mul_le_mul_right D (show 4 ≤ D by omega)).trans hh
  unfold sunflowerUpperBound boundNone boundOne boundTwo
  refine max_le (Nat.div_le_div_right (Nat.mul_le_mul_left D (by omega))) (max_le ?_ ?_)
  · apply min_le_of_left_le
    apply Nat.div_le_div_right
    have := Nat.mul_le_mul_left (D - 1) hpriv
    rw [Nat.mul_add]
    have he : (D - 1) * sunflowerH D + sunflowerH D = D * sunflowerH D := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  · have he : (D - 2) * (sunflowerB D + sunflowerH D) + 2 * (sunflowerB D + sunflowerH D) =
        D * (sunflowerB D + sunflowerH D) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

/-- Adding the two estimates at each split with equal weight gives a closed
formula at dyadic scale `s`. This loses some precision compared with balancing
the weights but allows an explicit square-root choice of scale. -/
private lemma dyadic_count (hD : 4 ≤ D) (k : ℕ) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) (hm : M ⊆ F) (hM : IsSetMatching M)
    (h : NoExchange F M (4 * 2 ^ k)) :
    let s := 2 ^ k
    6 * s * F.card + 8 * D * M.card ≤
      M.card * ((9 * s + 3) * sunflowerH D + 8 * s ^ 2 * D) := by
  obtain ⟨hd, _, _, hb⟩ := degree_bounds hD
  induction k generalizing F M with
  | zero =>
    simp only [pow_zero, mul_one, one_pow] at h ⊢
    linarith only [base_count hD h3 hf hm h, Nat.mul_le_mul_left M.card hb]
  | succ k ih =>
    rw [pow_succ, show 4 * (2 ^ k * 2) = 2 * (4 * 2 ^ k) by ring] at h
    obtain ⟨R, N, l, hr, hfr, hn, hN, hx, hc, hcount, hcut⟩ :=
      split_anchors hD h3 hf hm hM h (Nat.le_mul_of_pos_right _ (by positivity))
    have hres := ih hr hfr hn hN hx
    let s := 2 ^ k
    have hcoarse : 2 * F.card ≤ N.card * (3 * sunflowerH D + 8 * s * D) +
        l * (4 * sunflowerH D) := by
      apply hcount.trans
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        apply Nat.add_le_add hb
        exact Nat.mul_le_mul_right D (by dsimp [s]; omega)
      · exact Nat.mul_le_mul_left l (by omega)
    have hsmall : 8 * D ≤ 3 * sunflowerH D + 8 * (s * 2) ^ 2 * D := by
      have := Nat.mul_le_mul_left D hD
      omega
    dsimp only at hres ⊢
    rw [pow_succ, ← hc]
    dsimp only [s] at hcoarse hsmall
    linarith only [hres, Nat.mul_le_mul_left (3 * 2 ^ k) hcoarse,
      Nat.mul_le_mul_left (6 * 2 ^ k) hcut, Nat.mul_le_mul_left l hsmall]

private lemma choose_scale {n : ℕ} (hn : 2 ≤ n) (hd : D ≤ n * n) :
    ∃ k : ℕ, 6 * D + 16 * (2 ^ k) ^ 2 ≤ 21 * n * 2 ^ k := by
  let k := Nat.log 2 (6 * n / 7)
  refine ⟨k, ?_⟩
  have hlo : 3 * n ≤ 7 * 2 ^ k := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (6 * n / 7)
    rw [pow_succ] at hu
    unfold k
    omega
  have hhi : 7 * 2 ^ k ≤ 6 * n := by
    have := Nat.pow_log_le_self 2 (show 6 * n / 7 ≠ 0 by omega)
    unfold k
    omega
  -- Expand (7s - 3n)(6n - 7s) ≥ 0 for s = 2^k.
  nlinarith only [hd, hlo, hhi, Nat.zero_le ((2 ^ k) ^ 2)]

/-- A closed bound, with `n` any integer at least the square root of `D`.
Choosing the least such integer gives leading term `(3/2) D^3`. -/
theorem square_root_sunflower_bound (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hf : IsSunflowerFree (D + 1) F) {n : ℕ} (hd : D ≤ n * n) :
    4 * F.card ≤ D ^ 2 * (6 * D + 6 + 7 * n) := by
  obtain ⟨k, hk⟩ := choose_scale (D := D) (n := n) (by nlinarith) hd
  obtain ⟨M, hm, hM, hmax⟩ := exists_max_matching F
  have hcard := ((isSunflowerFree_iff_three_obstructions (by omega) h3).mp hf).1 M hm hM
  have hc := dyadic_count hD k h3 hf hm hM (noExchange_of_maximum h3 hm hM hmax _)
  let s := 2 ^ k
  have hu := (degree_bounds hD).2.1
  have hstep : 2 * ((9 * s + 3) * sunflowerH D + 8 * s ^ 2 * D) ≤
      3 * s * D * (6 * D + 6 + 7 * n) + 2 * (8 * D) := by
    dsimp [s]
    linarith only [Nat.mul_le_mul_left (2 * (9 * 2 ^ k + 3)) hu, Nat.mul_le_mul_right D hk,
      Nat.zero_le D]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 * s by positivity)
  dsimp only [s] at hc hstep ⊢
  linarith only [hc, Nat.mul_le_mul_left M.card hstep,
    Nat.mul_le_mul_right (3 * 2 ^ k * D * (6 * D + 6 + 7 * n)) hcard]

end TruthMines.SunflowerBounds
