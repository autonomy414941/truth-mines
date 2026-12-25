module

public import TruthMines.Results.TotallyRealFiniteFold.PellSequence
public import TruthMines.Results.TotallyRealFiniteFold.PairHeight

/-!
# Pell descent with one large conjugate

For a parameter large at one real place and small elsewhere, every solution
comes from the elementary Pell sequence, up to signs. The product formula
excludes a negative second coordinate after one step of reduction. This
avoids any assumption that the first coordinate is a rational integer.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField

private lemma descent_real {a x y D : ℝ} (h : Solves a x y) (ha : 2 + D ^ 2 ≤ a)
    (hx : 0 ≤ x) (hy : 0 < y) (hgap : 1 ≤ y * D)
    (hgap' : a * y - x ≠ 0 → 1 ≤ |a * y - x| * D) :
    0 ≤ a * x - (a ^ 2 - 1) * y ∧ 0 ≤ a * y - x ∧ 1 ≤ y ∧ a * y - x ≤ y / 2 := by
  have ha' : 2 ≤ a := by nlinarith
  have ha0 : 0 < a := by linarith
  unfold Solves at h
  have h1 : 0 ≤ a * y - x := by
    by_contra! hneg
    have hg := hgap' hneg.ne
    rw [abs_of_neg hneg] at hg
    have hp : 0 < (x - a * y) * y := mul_pos (by linarith) hy
    have hu : 1 < (x - a * y) * y * a := by
      have hh := one_le_mul_of_one_le_of_one_le hg hgap
      apply lt_of_le_of_lt (b := (x - a * y) * y * D ^ 2) (by linarith only [hh])
      exact mul_lt_mul_of_pos_left (by linarith) hp
    nlinarith [mul_nonneg (show 0 ≤ x - a * y by linarith) hx, sq_nonneg y]
  have h2 : 1 ≤ y := by
    nlinarith [mul_nonneg h1 (show 0 ≤ a * y + x by positivity)]
  have h3 : a * y - x ≤ y / 2 := by
    by_contra! hh
    have ht : x ^ 2 < (a * y - y / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) hx (by decide)
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (sq_nonneg y)]
  refine ⟨?_, h1, h2, h3⟩
  have hh : 0 < a * x + (a ^ 2 - 1) * y := by
    have : 0 < a ^ 2 - 1 := by nlinarith
    positivity
  apply nonneg_of_mul_nonneg_left _ hh
  have : 0 < a ^ 2 - 1 := by nlinarith
  nlinarith only [congrArg (fun z => a ^ 2 * z) h, sq_nonneg a, mul_nonneg this.le (sq_nonneg y)]

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- At every other place the conjugate lies in the compact Pell regime. -/
def Tall (v : InfinitePlace K) (a : 𝓞 K) : Prop :=
  2 + ((2 : ℝ) ^ places K) ^ 2 ≤ ev v a ∧ ∀ w, w ≠ v → |ev w a| ≤ 1 / 2

lemma Tall.large {v : InfinitePlace K} {a : 𝓞 K} (ha : Tall v a) : 2 ≤ ev v a := by
  nlinarith [ha.1, sq_nonneg ((2 : ℝ) ^ places K)]

lemma isolated_gap {x : 𝓞 K} {v : InfinitePlace K} (hx : x ≠ 0)
    (hh : ∀ w, w ≠ v → |ev w x| ≤ 2) : 1 ≤ |ev v x| * 2 ^ places K := by
  classical
  apply (prod_ev_ge_one hx).trans
  have he (w : InfinitePlace K) : |ev w x| ≤ (if w = v then |ev v x| else 1) * 2 := by
    by_cases hw : w = v
    · subst w
      rw [ite_eq_left rfl]
      linarith [abs_nonneg (ev v x)]
    · rw [ite_eq_right hw, one_mul]
      exact hh w hw
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    Finset.prod_const, Finset.card_univ, places] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => abs_nonneg (ev w x)) (fun w _ => he w)

variable {v : InfinitePlace K} {a x y : 𝓞 K}

lemma Solves.gap (h : Solves a x y) (ha : Tall v a) (hy : ev v y ≠ 0) :
    1 ≤ |ev v y| * 2 ^ places K :=
  isolated_gap ((map_ne_zero_iff (ev v) (ev_injective v)).mp hy)
    (fun w hw => ((h.map (ev w)).small (ha.2 w hw)).2)

private lemma descend (ha : Tall v a) (h : Solves a x y)
    (hx : 0 ≤ ev v x) (hy : 0 < ev v y) :
    0 ≤ ev v (a * x - (a ^ 2 - 1) * y) ∧ 0 ≤ ev v (a * y - x) ∧
      1 ≤ ev v y ∧ ev v (a * y - x) ≤ ev v y / 2 := by
  have hg := h.gap ha hy.ne'
  rw [abs_of_pos hy] at hg
  have hg' := h.reduce.gap ha
  simp only [map_sub, map_mul, map_pow, map_one] at hg' ⊢
  exact descent_real (h.map _) ha.1 hx hy hg hg'

private lemma nonnegative_pell (ha : Tall v a) (m : ℕ) :
    ∀ x y, Solves a x y → 0 ≤ ev v x → 0 ≤ ev v y → 2 * ev v y ≤ m →
      ∃ n, x = pellX a n ∧ y = pellY a n := by
  have base (x y : 𝓞 K) (h : Solves a x y) (hx : 0 ≤ ev v x) (hy : ev v y = 0) :
      ∃ n, x = pellX a n ∧ y = pellY a n := by
    refine ⟨0, ev_injective v ?_, ev_injective v ?_⟩
    · rw [pellX_zero, map_one]
      have hh := h.map (ev v)
      unfold Solves at hh
      rw [hy] at hh
      nlinarith
    · simpa using hy
  induction m with
  | zero =>
    intro x y h hx hy hm
    exact base x y h hx (by simpa using le_antisymm (by norm_num at hm; linarith) hy)
  | succ m ih =>
    intro x y h hx hy hm
    rcases hy.eq_or_lt with hz | hy'
    · exact base x y h hx hz.symm
    obtain ⟨hu, hw, hlarge, hsmall⟩ := descend ha h hx hy'
    rw [Nat.cast_succ] at hm
    obtain ⟨n, hn, hn'⟩ := ih _ _ h.reduce hu hw (by linarith)
    refine ⟨n + 1, ?_, ?_⟩
    · rw [pellX_succ, ← hn, ← hn']
      ring
    · rw [pellY_succ, ← hn, ← hn']
      ring

/-- The second coordinate of an arbitrary solution has an index, up to sign. -/
theorem Solves.index (h : Solves a x y) (ha : Tall v a) :
    ∃ n : ℕ, y = pellY a n ∨ y = -pellY a n := by
  have normalize (z : 𝓞 K) : ∃ w, 0 ≤ ev v w ∧ (z = w ∨ z = -w) := by
    rcases le_total 0 (ev v z) with hz | hz
    · exact ⟨z, hz, Or.inl rfl⟩
    · exact ⟨-z, by simpa using hz, Or.inr (neg_neg z).symm⟩
  obtain ⟨u, hu, he⟩ := normalize x
  obtain ⟨w, hw, hf⟩ := normalize y
  have hs : Solves a u w := by
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simpa [Solves] using h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ev v w)
  obtain ⟨n, _, hn⟩ := nonnegative_pell ha m u w hs hu hw hm.le
  exact ⟨n, hn ▸ hf⟩

end TruthMines.Results.TotallyRealFiniteFold
