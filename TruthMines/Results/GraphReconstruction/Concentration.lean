module

public import TruthMines.Results.GraphReconstruction.Tail

/-!
# Mass of a small family with bounded edge odds

A bound using only the heaviest graph would lose a logarithmic factor
in the required amount of noise. Instead split at one bit and use two
bounds on each child. When a child needs a larger bound than the parent,
the other child saves enough to pay for the difference, even with the
worst allowed ratio of their masses.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {q k m : ℕ}

private def cap (q m k s : ℕ) : ℝ :=
  2 ^ k * decay q ^ m + (s : ℝ) / (q : ℝ) ^ k

private theorem cap_step (hq : 1 ≤ q) (a b : ℕ) :
    (q : ℝ) * cap q m (k + 1) a + cap q m k b ≤
      ((q : ℝ) + 1) * cap q (m + 1) (k + 1) (a + b) := by
  have hd := decay_pair (q := q) hq (a := q) (b := 1) (by norm_num) (by simp)
  have he := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (show (0 : ℝ) ≤ 2 ^ (k + 1) by positivity) (pow_nonneg (decay_nonneg q) m))
  have hs : (q : ℝ) * (a / (q : ℝ) ^ (k + 1)) + b / (q : ℝ) ^ k ≤
      ((q : ℝ) + 1) * (((a : ℝ) + b) / (q : ℝ) ^ (k + 1)) := by
    have hq' : 0 < (q : ℝ) := by positivity
    rw [pow_succ]
    field_simp
    nlinarith
  unfold cap
  rw [Nat.cast_add, pow_succ (decay q), pow_succ 2 k]
  rw [pow_succ 2 k] at he
  linarith only [he, hs]

private theorem excess {A B L R F X Y : ℝ} (hb : 0 ≤ B) (ha : A ≤ q * B)
    (hl : L ≤ X * A) (hr : R ≤ Y * B)
    (hxy : (q : ℝ) * X + Y ≤ ((q : ℝ) + 1) * F) (hx : F ≤ X) :
    L + R ≤ F * (A + B) := by
  linarith only [hl, hr, mul_le_mul_of_nonneg_right hxy hb,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx)]

private theorem combine (hq : 1 ≤ q) {A B L R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : A ≤ q * B) (hb : B ≤ q * A) {a b : ℕ}
    (hl : ∀ i, L ≤ cap q m i a * A) (hr : ∀ i, R ≤ cap q m i b * B) :
    L + R ≤ cap q (m + 1) (k + 1) (a + b) * (A + B) := by
  by_cases hx : cap q m (k + 1) a ≤ cap q (m + 1) (k + 1) (a + b)
  · by_cases hy : cap q m (k + 1) b ≤ cap q (m + 1) (k + 1) (a + b)
    · rw [mul_add]
      exact add_le_add ((hl _).trans (mul_le_mul_of_nonneg_right hx hA))
        ((hr _).trans (mul_le_mul_of_nonneg_right hy hB))
    · rw [add_comm L, add_comm A]
      refine excess hA hb (hr (k + 1)) (hl k) ?_ (le_of_not_ge hy)
      rw [Nat.add_comm a b]
      exact cap_step hq b a
  · exact excess hB ha (hl _) (hr _) (cap_step hq a b) (le_of_not_ge hx)

variable {V : Type*} [Fintype V] {w : SimpleGraph V → ℝ} {T : Finset (Sym2 V)}

/-- Local odds on the test set. Other bits may be prescribed completely. -/
private def LocalOdds (w : SimpleGraph V → ℝ) (q : ℕ) (T : Finset (Sym2 V)) : Prop :=
  (∀ G, 0 ≤ w G) ∧ ∀ a b, s(a, b) ∈ T → ∀ G, w G ≤ q * w (toggle a b G)

private def restrictMass (w : SimpleGraph V → ℝ) (P : SimpleGraph V → Prop)
    (G : SimpleGraph V) : ℝ := if P G then w G else 0

omit [Fintype V] in
private theorem restrict_odds (hw : LocalOdds w q T) (P : SimpleGraph V → Prop)
    (hp : ∀ a b, s(a, b) ∈ T → ∀ G, P (toggle a b G) ↔ P G) :
    LocalOdds (restrictMass w P) q T := by
  refine ⟨fun G => ?_, fun a b he G => ?_⟩
  · unfold restrictMass
    split <;> simp [hw.1]
  · unfold restrictMass
    rw [hp a b he]
    split
    · exact hw.2 a b he G
    · simp

private theorem sum_toggle (P Q : SimpleGraph V → Prop) {a b : V}
    (hp : ∀ G, Q (toggle a b G) ↔ P G)
    (ho : ∀ G, w G ≤ q * w (toggle a b G)) :
    (∑ G, restrictMass w P G) ≤ q * ∑ G, restrictMass w Q G := by
  let e := (toggle_involutive a b).toPerm _
  rw [← Equiv.sum_comp e (restrictMass w Q), mul_sum]
  refine sum_le_sum fun G _ => ?_
  change (if P G then w G else 0) ≤ q * (if Q (toggle a b G) then w (toggle a b G) else 0)
  rw [hp]
  split
  · exact ho G
  · simp

omit [Fintype V] in
private theorem mass_split (w : SimpleGraph V → ℝ) (P : SimpleGraph V → Prop)
    (S : Finset (SimpleGraph V)) :
    ∑ G ∈ S, w G = ∑ G ∈ S.filter P, restrictMass w P G +
      ∑ G ∈ S.filter (fun G => ¬P G), restrictMass w (fun G => ¬P G) G := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun G _ => by by_cases h : P G <;> simp [restrictMass, h]

private theorem total_split (w : SimpleGraph V → ℝ) (P : SimpleGraph V → Prop) :
    ∑ G, w G = ∑ G, restrictMass w P G + ∑ G, restrictMass w (fun G => ¬P G) G := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun G _ => by by_cases h : P G <;> simp [restrictMass, h]

private theorem trivial_bound (hw : LocalOdds w q T) (S : Finset (SimpleGraph V))
    {c : ℝ} (hc : 1 ≤ c) : (∑ G ∈ S, w G) ≤ c * ∑ G, w G :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun G _ _ => hw.1 G)).trans
    (le_mul_of_one_le_left (sum_nonneg fun G _ => hw.1 G) hc)

private theorem small_mass (hq : 1 ≤ q) (hw : LocalOdds w q T)
    (ht : ∀ a b, s(a, b) ∈ T → a ≠ b) (S : Finset (SimpleGraph V)) (k : ℕ) :
    (∑ G ∈ S, w G) ≤ cap q T.card k S.card * ∑ G, w G := by
  induction T using Finset.induction_on generalizing w S k with
  | empty =>
    apply trivial_bound hw
    unfold cap
    rw [card_empty, pow_zero, mul_one]
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_add_of_nonneg_right (by positivity))
  | @insert e T he ih =>
    cases k with
    | zero =>
      by_cases hs : S.Nonempty
      · apply trivial_bound hw
        unfold cap
        rw [pow_zero, pow_zero, div_one]
        exact (show (1 : ℝ) ≤ S.card by exact_mod_cast card_pos.mpr hs).trans
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg (decay_nonneg q) _)))
      · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
        have := decay_nonneg q
        exact mul_nonneg (by unfold cap; positivity) (sum_nonneg fun G _ => hw.1 G)
    | succ k =>
      revert he hw ht
      refine Sym2.inductionOn e fun a b he hw ht => ?_
      let P (G : SimpleGraph V) := G.Adj a b
      let Q (G : SimpleGraph V) := ¬P G
      have hab := ht a b (mem_insert_self _ _)
      have hr := hw.2 a b (mem_insert_self _ _)
      have hsub : LocalOdds w q T :=
        ⟨hw.1, fun x y h => hw.2 x y (mem_insert_of_mem h)⟩
      have hrest : ∀ x y, s(x, y) ∈ T → x ≠ y :=
        fun x y h => ht x y (mem_insert_of_mem h)
      have hP (x y : V) (h : s(x, y) ∈ T) (G : SimpleGraph V) : P (toggle x y G) ↔ P G :=
        toggle_other G (fun h' => he (h'.symm ▸ h))
      have hp := restrict_odds hsub P hP
      have hq' := restrict_odds hsub Q (fun x y h G => not_congr (hP x y h G))
      rw [mass_split w P S, total_split w P, card_insert_of_notMem he,
        ← card_filter_add_card_filter_not (s := S) P]
      apply combine hq (sum_nonneg fun G _ => hp.1 G) (sum_nonneg fun G _ => hq'.1 G)
      · exact sum_toggle P Q (fun G => by simp [Q, P, toggle_self G hab]) hr
      · exact sum_toggle Q P (fun G => toggle_self G hab) hr
      · exact ih hp hrest _
      · exact ih hq' hrest _

private theorem scaled_mass (hq : 1 ≤ q) (hw : LocalOdds w q T)
    (ht : ∀ a b, s(a, b) ∈ T → a ≠ b) (S : Finset (SimpleGraph V)) {r : ℕ}
    (hs : 4 * q * (k + (r + 1)) ≤ T.card) (hc : 2 ^ (r + 1) * S.card ≤ q ^ k) :
    (2 : ℝ) ^ r * (∑ G ∈ S, w G) ≤ ∑ G, w G := by
  have hd := decay_pow hq hs
  rw [pow_add, pow_succ _ r] at hd
  have hq' : 0 < (q : ℝ) := by positivity
  have hc' : (2 : ℝ) ^ (r + 1) * (S.card / (q : ℝ) ^ k) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hc
  rw [pow_succ] at hc'
  have hu : (2 : ℝ) ^ r * cap q T.card k S.card ≤ 1 := by
    unfold cap
    linarith only [hd, hc']
  refine (mul_le_mul_of_nonneg_left (small_mass hq hw ht S k)
    (by positivity : 0 ≤ (2 : ℝ) ^ r)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sum_nonneg fun G _ => hw.1 G) hu

/-- Bound the mass of an event by counting completions of every exterior.
Parameter k trades the size of the event against the number of tested bits. -/
theorem mass_of_small_sections (hw : BoundedOdds w q) (hq : 1 ≤ q)
    (T : Finset (Sym2 V)) (ht : ∀ a b, s(a, b) ∈ T → a ≠ b)
    (P : SimpleGraph V → Prop) {r : ℕ} (hs : 4 * q * (k + (r + 1)) ≤ T.card)
    (hc : ∀ Z : Finset (Sym2 V), 2 ^ (r + 1) *
      (univ.filter fun G : SimpleGraph V => G.edgeFinset \ T = Z ∧ P G).card ≤ q ^ k) :
    (2 : ℝ) ^ r * (∑ G with P G, w G) ≤ ∑ G, w G := by
  let out (G : SimpleGraph V) := G.edgeFinset \ T
  let inZ (Z : Finset (Sym2 V)) (G : SimpleGraph V) := out G = Z
  let A (Z : Finset (Sym2 V)) := restrictMass w (inZ Z)
  have hlocal : LocalOdds w q T :=
    ⟨hw.1, fun a b he => hw.2 a b (ht a b he)⟩
  have ho (a b : V) (hab : s(a, b) ∈ T) (G : SimpleGraph V) :
      out (toggle a b G) = out G := by
    ext e
    by_cases h : e ∈ T
    · simp [out, h]
    revert h
    refine Sym2.inductionOn e fun x y h => ?_
    have hne : s(x, y) ≠ s(a, b) := fun he => h (he.symm ▸ hab)
    simp only [out, mem_sdiff, mem_edgeFinset, mem_edgeSet, toggle_other G hne]
  have hw' (Z : Finset (Sym2 V)) : LocalOdds (A Z) q T :=
    restrict_odds hlocal (inZ Z) fun a b h G => by unfold inZ; rw [ho a b h]
  let S (Z : Finset (Sym2 V)) := univ.filter fun G => inZ Z G ∧ P G
  have ha (Z) := scaled_mass hq (hw' Z) ht (S Z) hs (hc Z)
  have hsum := sum_le_sum (s := univ) (fun Z _ => ha Z)
  rw [← mul_sum, sum_comm (f := fun Z G => A Z G)] at hsum
  have h1 : (∑ Z, ∑ G ∈ S Z, A Z G) = ∑ G with P G, w G := by
    simp only [S, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    by_cases hp : P G <;> simp [hp, A, inZ, restrictMass]
  rw [h1] at hsum
  have h2 (G : SimpleGraph V) : ∑ Z, A Z G = w G := by
    rw [sum_eq_single (out G)]
    · simp [A, restrictMass, inZ]
    · intro Z _ hne
      simp [A, restrictMass, inZ, Ne.symm hne]
    · simp
  simpa only [h2] using hsum

end TruthMines.Results.GraphReconstruction
