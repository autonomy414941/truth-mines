module

public import TruthMines.CircleFillingArea.Zonotope
public import TruthMines.CircleFillingArea.Mesh
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Euclidean triangle cost from rectangle fillings

Choose a centrally symmetric inscribed polygon whose vertices include all the
directions of the finitely many gradient rows. Every row is a contraction of a
vertex of this polygon, so the half-edge representation is exact. The resulting
factor comparing a rectangular filling cost to Euclidean area is `π / 4`.
-/

@[expose] public noncomputable section

open Real Finset

namespace TruthMines.CircleFillingArea.Rectangles

private lemma polar_top (x y : ℝ) (hy : 0 ≤ y) (hd : x ^ 2 + y ^ 2 ≤ 1) :
    ∃ (r a : ℝ), |r| ≤ 1 ∧ a ∈ Set.Icc (0 : ℝ) π ∧ x = r * cos a ∧ y = r * sin a := by
  let r := √(x ^ 2 + y ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hl : |r| ≤ 1 := by rw [abs_of_nonneg hr]; nlinarith
  rcases hr.eq_or_lt with h | h
  · exact ⟨0, 0, by norm_num, ⟨le_rfl, pi_pos.le⟩, by simp; nlinarith [sq_nonneg y],
      by simp; nlinarith [sq_nonneg x]⟩
  have hx : |x| ≤ r := by
    rw [← abs_of_pos h]
    exact sq_le_sq.mp (by nlinarith [sq_nonneg y])
  let a := arccos (x / r)
  have ha : a ∈ Set.Icc (0 : ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hc : x = r * cos a := by
    unfold a
    rw [cos_arccos ((le_div_iff₀ h).mpr (by linarith [(abs_le.mp hx).1]))
      ((div_le_iff₀ h).mpr (by linarith [(abs_le.mp hx).2])), mul_div_cancel₀ _ h.ne']
  refine ⟨r, a, hl, ha, hc, ?_⟩
  have he : y ^ 2 = (r * sin a) ^ 2 := by
    have hh := congrArg (fun z : ℝ ↦ z ^ 2) hc
    nlinarith [congrArg (fun z : ℝ ↦ r ^ 2 * z) (sin_sq_add_cos_sq a)]
  nlinarith [mul_nonneg hr (sin_nonneg_of_mem_Icc ha)]

private lemma polar (x y : ℝ) (hd : x ^ 2 + y ^ 2 ≤ 1) :
    ∃ (r a : ℝ), |r| ≤ 1 ∧ a ∈ Set.Icc (0 : ℝ) π ∧ x = r * cos a ∧ y = r * sin a := by
  rcases le_total 0 y with h | h
  · exact polar_top x y h hd
  obtain ⟨r, a, hr, ha, hx, hy⟩ := polar_top (-x) (-y) (neg_nonneg.mpr h) (by simpa using hd)
  exact ⟨-r, a, by simpa using hr, ha, by rw [neg_mul]; linarith, by rw [neg_mul]; linarith⟩

variable {ι : Type*} [Fintype ι]

private lemma partition_angles (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) π) :
    ∃ (n : ℕ) (θ : ℕ → ℝ), Monotone θ ∧ θ 0 = 0 ∧ θ n = π ∧
      ∀ i, ∃ k, k ≤ n ∧ θ k = a i := by
  classical
  let s := univ.image a
  let t (j : ℕ) := if h : j < s.card then s.orderEmbOfFin rfl ⟨j, h⟩ else π
  have hs (j : Fin s.card) : s.orderEmbOfFin rfl j ∈ Set.Icc (0 : ℝ) π := by
    obtain ⟨i, -, hi⟩ := mem_image.mp (s.orderEmbOfFin_mem rfl j)
    exact hi ▸ ha i
  have ht : Monotone t := by
    intro i j hij
    unfold t
    split_ifs with hi hj hj
    · exact (s.orderEmbOfFin rfl).monotone (show (⟨i, hi⟩ : Fin s.card) ≤ ⟨j, hj⟩ from hij)
    · exact (hs _).2
    · omega
    · exact le_rfl
  let θ := Nat.rec (motive := fun _ ↦ ℝ) 0 (fun j _ ↦ t j)
  refine ⟨s.card + 1, θ, ?_, rfl, ?_, ?_⟩
  · apply monotone_nat_of_le_succ
    rintro (_ | j)
    · change 0 ≤ t 0
      unfold t
      split
      · exact (hs _).1
      · exact pi_pos.le
    · exact ht (Nat.le_succ j)
  · change t s.card = π
    simp [t]
  · intro i
    have hi : a i ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [s.range_orderEmbOfFin]
      exact mem_image_of_mem a (mem_univ i)
    obtain ⟨j, hj⟩ := hi
    refine ⟨j.val + 1, Nat.succ_le_succ j.isLt.le, ?_⟩
    change t j.val = _
    simpa [t, j.isLt] using hj

private lemma radial_sum {n k : ℕ} (hk : k ≤ n) (θ : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : f (θ n) = -f (θ 0)) (r : ℝ) :
    (∑ j ∈ range n, chord θ f j * (if j < k then r else -r)) = r * f (θ k) := by
  have he (j : ℕ) : chord θ f j * (if j < k then r else -r) =
      (if j < k then chord θ f j else 0) * (2 * r) - chord θ f j * r := by
    split <;> ring
  have hr : {j ∈ range n | j < k} = range k := by ext; simp; omega
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_filter, hr, sum_chord, sum_chord, hf]
  ring

theorem Budget.disk (B : Budget (ι → ℝ)) (p q : ι → ℝ)
    (hd : ∀ i, p i ^ 2 + q i ^ 2 ≤ 1) : B.Pair p q (π / 4) := by
  choose r a hr ha hp hq using fun i ↦ polar (p i) (q i) (hd i)
  obtain ⟨n, θ, hm, h₀, hn, hθ⟩ := partition_angles a ha
  choose k hk he using hθ
  let w (j : ℕ) (i : ι) := if j < k i then r i else -r i
  have hw (j : ℕ) : ‖w j‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    unfold w
    split <;> simpa using hr i
  have aux (f : ℝ → ℝ) (hf : f π = -f 0) :
      ∑ j ∈ range n, chord θ f j • w j = fun i ↦ r i * f (a i) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
    rw [radial_sum (hk i) θ f (by rwa [h₀, hn]), he]
  have hc := B.minors w hw (chord θ cos) (chord θ sin) n
  rw [aux cos (by simp), aux sin (by simp), ← funext hp, ← funext hq] at hc
  exact hc.mono (chord_area hm h₀ hn)

theorem Budget.frame (B : Budget (ι → ℝ)) {u v : ι → ℝ} {a : ℝ}
    (h : a ∈ areaOptions u v) : B.Pair u v (a * (π / 4)) := by
  obtain ⟨x, y, p, q, hd, rfl, rfl, rfl⟩ := h
  exact (B.disk p q hd).linear x.1 x.2 y.1 y.2

theorem Budget.triangle (B : Budget (ι → ℝ)) (t : Triangle (ι → ℝ)) :
    B.fits (tri t.a t.b t.c) (π / 4 * t.cost) := by
  apply B.close
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt (areaOptions_nonempty (t.b - t.a) (t.c - t.a))
    (show mass (t.b - t.a) (t.c - t.a) < mass (t.b - t.a) (t.c - t.a) + ε * 8 / π from
      lt_add_of_pos_right _ (by positivity))
  have hb := (B.frame hs).triangle t.a
  rw [add_sub_cancel, add_sub_cancel] at hb
  refine B.mono hb ?_
  unfold Triangle.cost
  have h := mul_lt_mul_of_pos_right hs' pi_pos
  rw [add_mul, div_mul_cancel₀ _ pi_pos.ne'] at h
  linarith

end TruthMines.CircleFillingArea.Rectangles
