import TruthMines.KingLocatingDominating.Periodic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Densities of doubly periodic vertex sets

For a set of vertices that is periodic under `(A, 0)` and `(0, P)`, the counts in the boxes
`[-n, n]²` satisfy `|A P · #(C ∩ [-n, n]²) - (2n+1)² T| = O(n)`, where `T` is the number of
points of `C` in the period rectangle `[0, A) × [0, P)`. Hence the box densities converge to
`T / (A P)` and the upper density equals this value.
-/

set_option autoImplicit false

namespace TruthMines.KingLocatingDominating

open Filter Topology Finset

/-- Sums of a periodic function over a full period do not depend on the starting point. -/
theorem sum_range_shift_of_periodic (g : ℤ → ℤ) (p : ℕ) (hg : ∀ x, g (x + p) = g x)
    (s : ℤ) : ∑ i ∈ range p, g (s + i) = ∑ i ∈ range p, g i := by
  have step : ∀ s : ℤ, ∑ i ∈ range p, g (s + 1 + i) = ∑ i ∈ range p, g (s + i) := by
    intro s
    have h1 := Finset.sum_range_succ (fun i : ℕ => g (s + i)) p
    have h2 := Finset.sum_range_succ' (fun i : ℕ => g (s + i)) p
    have h3 : ∑ i ∈ range p, g (s + 1 + i) = ∑ i ∈ range p, g (s + ((i + 1 : ℕ) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have h4 : g (s + ((0 : ℕ) : ℤ)) = g (s + (p : ℤ)) := by
      rw [hg s]
      simp
    rw [h3]
    linarith
  refine Int.induction_on s ?_ ?_ ?_
  · simp
  · intro k ih
    rw [step]
    exact ih
  · intro k ih
    have := step (-(k : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this]
    exact ih

/-- Counting a bounded periodic function on an interval of length `L` gives `L / p` times the
period sum, up to an error of `p B`, after multiplying by `p`. -/
theorem abs_sum_periodic_sub_le (g : ℤ → ℤ) (p : ℕ) (hp : 0 < p) (B : ℤ)
    (hg : ∀ x, g (x + p) = g x) (h0 : ∀ x, 0 ≤ g x) (hB : ∀ x, g x ≤ B) :
    ∀ (L : ℕ) (s : ℤ), |(p : ℤ) * ∑ i ∈ range L, g (s + i) -
      (L : ℤ) * ∑ i ∈ range p, g i| ≤ p * p * B := by
  have hB0 : 0 ≤ B := le_trans (h0 0) (hB 0)
  have hT0 : 0 ≤ ∑ i ∈ range p, g i := Finset.sum_nonneg (fun i _ => h0 _)
  have hT1 : ∑ i ∈ range p, g i ≤ p * B := by
    calc ∑ i ∈ range p, g i ≤ ∑ _i ∈ range p, B := Finset.sum_le_sum (fun i _ => hB _)
      _ = p * B := by simp
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro s
  by_cases hL : L < p
  · have hS0 : 0 ≤ ∑ i ∈ range L, g (s + i) := Finset.sum_nonneg (fun i _ => h0 _)
    have hS1 : ∑ i ∈ range L, g (s + i) ≤ L * B := by
      calc ∑ i ∈ range L, g (s + i) ≤ ∑ _i ∈ range L, B := Finset.sum_le_sum (fun i _ => hB _)
        _ = L * B := by simp
    have hLp : (L : ℤ) ≤ p := by exact_mod_cast hL.le
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have hL0 : (0 : ℤ) ≤ L := by positivity
    have e1 : (p : ℤ) * ∑ i ∈ range L, g (s + i) ≤ p * p * B := by
      calc (p : ℤ) * ∑ i ∈ range L, g (s + i) ≤ p * (L * B) :=
            mul_le_mul_of_nonneg_left hS1 hp0
        _ ≤ p * (p * B) := by
            apply mul_le_mul_of_nonneg_left _ hp0
            exact mul_le_mul_of_nonneg_right hLp hB0
        _ = p * p * B := by ring
    have e2 : (L : ℤ) * ∑ i ∈ range p, g i ≤ p * p * B := by
      calc (L : ℤ) * ∑ i ∈ range p, g i ≤ L * (p * B) := mul_le_mul_of_nonneg_left hT1 hL0
        _ ≤ p * (p * B) := by
            apply mul_le_mul_of_nonneg_right hLp
            positivity
        _ = p * p * B := by ring
    have e3 : 0 ≤ (p : ℤ) * ∑ i ∈ range L, g (s + i) := mul_nonneg hp0 hS0
    have e4 : 0 ≤ (L : ℤ) * ∑ i ∈ range p, g i := mul_nonneg hL0 hT0
    rw [abs_le]
    constructor <;> linarith
  · push Not at hL
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hL
    have hM : M < p + M := by omega
    have hsplit := Finset.sum_range_add (fun i : ℕ => g (s + i)) p M
    have hshift := sum_range_shift_of_periodic g p hg s
    have hrest : ∑ i ∈ range M, g (s + ((p + i : ℕ) : ℤ)) =
        ∑ i ∈ range M, g ((s + p) + i) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
    have := ih M hM (s + p)
    rw [hsplit, hshift, hrest]
    have hcast : ((p + M : ℕ) : ℤ) = p + M := by push_cast; ring
    rw [hcast]
    have hring : (p : ℤ) * (∑ i ∈ range p, g i + ∑ i ∈ range M, g (s + p + i)) -
        (p + M) * ∑ i ∈ range p, g i =
        (p : ℤ) * ∑ i ∈ range M, g (s + p + i) - M * ∑ i ∈ range p, g i := by ring
    rw [hring]
    exact this

/-- The centred box as the image of `range (2n+1) × range (2n+1)`. -/
theorem box_eq_map (n : ℕ) :
    box n = ↑((range (2 * n + 1) ×ˢ range (2 * n + 1)).image
      (fun q : ℕ × ℕ => ((-(n : ℤ) + q.1, -(n : ℤ) + q.2) : ℤ × ℤ))) := by
  ext ⟨x, y⟩
  simp only [box, Set.mem_prod, Set.mem_Icc, coe_image, coe_product, coe_range,
    Set.mem_image, Set.mem_Iio, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
    refine ⟨(x + n).toNat, (y + n).toNat, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl, rfl⟩
    omega

/-- Box counts as a double sum. -/
theorem ncard_inter_box (F : ℤ × ℤ → Bool) (n : ℕ) :
    (({p | F p = true} ∩ box n).ncard : ℤ) =
      ∑ i ∈ range (2 * n + 1), ∑ j ∈ range (2 * n + 1),
        (if F (-(n : ℤ) + i, -(n : ℤ) + j) = true then (1 : ℤ) else 0) := by
  set φ : ℕ × ℕ → ℤ × ℤ := fun q => ((-(n : ℤ) + q.1, -(n : ℤ) + q.2) : ℤ × ℤ) with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [hφ, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  set S := range (2 * n + 1) ×ˢ range (2 * n + 1) with hS
  have hset : {p | F p = true} ∩ box n = ↑((S.filter fun q => F (φ q) = true).image φ) := by
    rw [box_eq_map]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, coe_image, coe_filter, Set.mem_image,
      Set.mem_ofPred_eq, hS]
    constructor
    · rintro ⟨hp, q, hq, rfl⟩
      exact ⟨q, ⟨hq, hp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
      exact ⟨hp, q, hq, rfl⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injective _ hinj, card_filter, hS,
    sum_product]
  push_cast
  rfl

/-- Integer form of the box-count estimate for a doubly periodic set. -/
theorem abs_count_sub_le (F : ℤ × ℤ → Bool) (A P : ℕ) (hA : 0 < A) (hP : 0 < P)
    (hx : ∀ x y, F (x + A, y) = F (x, y)) (hy : ∀ x y, F (x, y + P) = F (x, y)) (T : ℤ)
    (hT : ∑ j ∈ range P, ∑ i ∈ range A, (if F (i, j) = true then (1 : ℤ) else 0) = T)
    (n : ℕ) :
    |(A : ℤ) * P * (({p | F p = true} ∩ box n).ncard : ℤ) -
        ((2 * n + 1 : ℕ) : ℤ) * ((2 * n + 1 : ℕ) : ℤ) * T| ≤
      ((2 * n + 1 : ℕ) : ℤ) * A * P * (A + P) := by
  set L := 2 * n + 1 with hLdef
  set f : ℤ → ℤ → ℤ := fun x y => if F (x, y) = true then 1 else 0 with hf
  have f0 : ∀ x y, 0 ≤ f x y := by
    intro x y
    simp only [hf]
    split_ifs <;> norm_num
  have f1 : ∀ x y, f x y ≤ 1 := by
    intro x y
    simp only [hf]
    split_ifs <;> norm_num
  have fx : ∀ x y, f (x + A) y = f x y := by
    intro x y
    simp only [hf, hx]
  have fy : ∀ x y, f x (y + P) = f x y := by
    intro x y
    simp only [hf, hy]
  set r : ℤ → ℤ := fun y => ∑ i ∈ range A, f i y with hr
  have r0 : ∀ y, 0 ≤ r y := fun y => sum_nonneg (fun i _ => f0 _ _)
  have r1 : ∀ y, r y ≤ A := by
    intro y
    calc r y ≤ ∑ _i ∈ range A, (1 : ℤ) := sum_le_sum (fun i _ => f1 _ _)
      _ = A := by simp
  have ry : ∀ y, r (y + P) = r y := by
    intro y
    simp only [hr, fy]
  have hrow : ∀ y, |(A : ℤ) * ∑ i ∈ range L, f (-(n : ℤ) + i) y - L * r y| ≤ A * A * 1 :=
    fun y => abs_sum_periodic_sub_le (fun x => f x y) A hA 1 (fun x => fx x y)
      (fun x => f0 x y) (fun x => f1 x y) L (-(n : ℤ))
  have hcol : |(P : ℤ) * ∑ j ∈ range L, r (-(n : ℤ) + j) - L * ∑ j ∈ range P, r j| ≤
      P * P * A :=
    abs_sum_periodic_sub_le r P hP A ry r0 r1 L (-(n : ℤ))
  have hT' : ∑ j ∈ range P, r j = T := by
    rw [← hT]
  rw [ncard_inter_box, sum_comm]
  have hcount : ∑ j ∈ range L, ∑ i ∈ range L,
      (if F (-(n : ℤ) + i, -(n : ℤ) + j) = true then (1 : ℤ) else 0) =
      ∑ j ∈ range L, ∑ i ∈ range L, f (-(n : ℤ) + i) (-(n : ℤ) + j) := rfl
  rw [hcount]
  have hdecomp : (A : ℤ) * P * (∑ j ∈ range L, ∑ i ∈ range L, f (-(n : ℤ) + i) (-(n : ℤ) + j)) -
      L * L * T =
      P * ∑ j ∈ range L, ((A : ℤ) * ∑ i ∈ range L, f (-(n : ℤ) + i) (-(n : ℤ) + j) -
        L * r (-(n : ℤ) + j)) +
      L * ((P : ℤ) * ∑ j ∈ range L, r (-(n : ℤ) + j) - L * ∑ j ∈ range P, r j) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT']
    ring
  rw [hdecomp]
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have hP0 : (0 : ℤ) ≤ P := by positivity
  have b1 : |(P : ℤ) * ∑ j ∈ range L, ((A : ℤ) * ∑ i ∈ range L, f (-(n : ℤ) + i) (-(n : ℤ) + j) -
        L * r (-(n : ℤ) + j))| ≤ P * (L * (A * A * 1)) := by
    rw [abs_mul, abs_of_nonneg hP0]
    apply mul_le_mul_of_nonneg_left _ hP0
    calc _ ≤ ∑ j ∈ range L, |(A : ℤ) * ∑ i ∈ range L, f (-(n : ℤ) + i) (-(n : ℤ) + j) -
          L * r (-(n : ℤ) + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range L, (A : ℤ) * A * 1 := sum_le_sum (fun j _ => hrow _)
      _ = L * (A * A * 1) := by simp
  have b2 : |(L : ℤ) * ((P : ℤ) * ∑ j ∈ range L, r (-(n : ℤ) + j) - L * ∑ j ∈ range P, r j)| ≤
      L * (P * P * A) := by
    rw [abs_mul, abs_of_nonneg hL0]
    exact mul_le_mul_of_nonneg_left hcol hL0
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (P : ℤ) * (L * (A * A * 1)) + L * (P * P * A) := add_le_add b1 b2
    _ = L * A * P * (A + P) := by ring

/-- Box densities of a doubly periodic set converge to its density over one period. -/
theorem tendsto_boxDensity (F : ℤ × ℤ → Bool) (A P : ℕ) (hA : 0 < A) (hP : 0 < P)
    (hx : ∀ x y, F (x + A, y) = F (x, y)) (hy : ∀ x y, F (x, y + P) = F (x, y)) (T : ℤ)
    (hT : ∑ j ∈ range P, ∑ i ∈ range A, (if F (i, j) = true then (1 : ℤ) else 0) = T) :
    Tendsto (fun n : ℕ => (({p | F p = true} ∩ box n).ncard : ℝ) / (2 * n + 1) ^ 2) atTop
      (𝓝 ((T : ℝ) / (A * P))) := by
  have key : ∀ n : ℕ, |(({p | F p = true} ∩ box n).ncard : ℝ) / (2 * n + 1) ^ 2 -
      (T : ℝ) / (A * P)| ≤ ((A : ℝ) + P) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hZ := abs_count_sub_le F A P hA hP hx hy T hT n
    have hR : |(A : ℝ) * P * (({p | F p = true} ∩ box n).ncard : ℝ) -
        ((2 * n + 1 : ℝ)) * (2 * n + 1 : ℝ) * T| ≤ (2 * n + 1 : ℝ) * A * P * (A + P) := by
      have := (Int.cast_le (R := ℝ)).mpr hZ
      push_cast at this
      exact this
    have hApos : (0 : ℝ) < A := by exact_mod_cast hA
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have hLpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : (({p | F p = true} ∩ box n).ncard : ℝ) / (2 * n + 1) ^ 2 - (T : ℝ) / (A * P) =
        ((A : ℝ) * P * (({p | F p = true} ∩ box n).ncard : ℝ) -
          ((2 * n + 1 : ℝ)) * (2 * n + 1 : ℝ) * T) / ((A * P) * (2 * n + 1) ^ 2) := by
      field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (A * P) * (2 * n + 1) ^ 2),
      div_le_iff₀ (by positivity : (0 : ℝ) < (A * P) * (2 * n + 1) ^ 2)]
    calc _ ≤ (2 * n + 1 : ℝ) * A * P * (A + P) := hR
      _ ≤ ((A : ℝ) + P) * (1 / ((n : ℝ) + 1)) * ((A * P) * (2 * n + 1) ^ 2) := by
        rw [div_eq_mul_inv, one_mul]
        have h2 : (2 * n + 1 : ℝ) * A * P * (A + P) * ((n : ℝ) + 1) ≤
            ((A : ℝ) + P) * ((A * P) * (2 * n + 1) ^ 2) := by
          have : (0 : ℝ) ≤ (2 * n + 1 : ℝ) * A * P * (A + P) * n := by positivity
          nlinarith
        have h3 : (2 * n + 1 : ℝ) * A * P * (A + P) =
            (2 * n + 1 : ℝ) * A * P * (A + P) * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := by
          field_simp
        rw [h3]
        have hinv : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
        calc (2 * n + 1 : ℝ) * A * P * (A + P) * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ ≤
            ((A : ℝ) + P) * ((A * P) * (2 * n + 1) ^ 2) * ((n : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_right h2 hinv
          _ = _ := by ring
  have hlim : Tendsto (fun n : ℕ => ((A : ℝ) + P) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((A : ℝ) + P)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (key n) h1

/-- The upper density of a doubly periodic set equals its density over one period. -/
theorem upperDensity_eq_of_periodic (F : ℤ × ℤ → Bool) (A P : ℕ) (hA : 0 < A) (hP : 0 < P)
    (hx : ∀ x y, F (x + A, y) = F (x, y)) (hy : ∀ x y, F (x, y + P) = F (x, y)) (T : ℤ)
    (hT : ∑ j ∈ range P, ∑ i ∈ range A, (if F (i, j) = true then (1 : ℤ) else 0) = T) :
    upperDensity {p | F p = true} = (T : ℝ) / (A * P) :=
  (tendsto_boxDensity F A P hA hP hx hy T hT).limsup_eq

end TruthMines.KingLocatingDominating

namespace TruthMines.KingLocatingDominating

open Finset

/-- A periodic code with lattice `⟨(a, 0), (c, d)⟩` whose two Boolean checks pass is a
radius-`r` locating-dominating code, and its upper density is `T / (a · a d)` where `T` counts
its points in the period rectangle `[0, a) × [0, a d)`. -/
theorem periodicCode_spec (a d : ℕ) (c : ℤ) (pat : List Bool) (r : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hdom : checkDom a c d pat r = true) (hsep : checkSep a c d pat r = true) (T : ℤ)
    (hT : ∑ j ∈ range (a * d), ∑ i ∈ range a,
      (if inCode a c d pat ((i : ℤ), (j : ℤ)) = true then (1 : ℤ) else 0) = T) :
    IsLocatingDominating r (periodicCode a c d pat) ∧
      upperDensity (periodicCode a c d pat) = (T : ℝ) / (a * (a * d : ℕ)) := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨isLocatingDominating_of_check a c d pat r (by exact_mod_cast ha)
    (by exact_mod_cast hd) hdom hsep, ?_⟩
  have hx : ∀ x y : ℤ, inCode a c d pat (x + (a : ℕ), y) = inCode a c d pat (x, y) := by
    intro x y
    have := inCode_translate (a := a) (c := c) (pat := pat) hd' (x, y) 1 0
    simpa using this
  have hy : ∀ x y : ℤ, inCode a c d pat (x, y + ((a * d : ℕ) : ℤ)) = inCode a c d pat (x, y) := by
    intro x y
    have := inCode_translate (a := a) (c := c) (pat := pat) hd' (x, y) (-c) a
    have e : ((x, y) : ℤ × ℤ) + (-c * (a : ℤ) + (a : ℤ) * c, (a : ℤ) * d) =
        (x, y + ((a * d : ℕ) : ℤ)) := by
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      push_cast
      constructor <;> ring
    rw [e] at this
    exact this
  exact upperDensity_eq_of_periodic (inCode a c d pat) a (a * d) ha (Nat.mul_pos ha hd) hx hy T hT

end TruthMines.KingLocatingDominating
