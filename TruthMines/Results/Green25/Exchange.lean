module

public import TruthMines.Results.Green25.Volume
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A partial coloring at one distance scale

Minimize the number of uncolored points plus a penalty for each allowed
midpoint. Test optimality by assigning a least-used color to the uncolored
points inside a ball and vacating that color in a buffer around the ball.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.Green25
noncomputable section

variable {X : Type} {d K : ℕ} {f : X → Space d} {s R r P : ℝ}

private theorem inner_ball {x y z p : Space d} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : R^2 ≤ r^2 + s^2 / 4) (hx : dist p x ≤ R) (hy : dist p y ≤ R)
    (hxy : s ≤ dist x y) (hz : x + y = z + z) : dist p z ≤ r := by
  have he := parallelogram_law_with_norm ℝ (p - x) (p - y)
  have he₁ : p - x + (p - y) = (2 : ℝ) • (p - z) := by
    rw [two_smul, show p - x + (p - y) = p + p - (x + y) by abel, hz]
    abel
  rw [he₁, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show p - x - (p - y) = y - x by abel, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm y x] at he
  nlinarith only [he, h, pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2,
    pow_le_pow_left₀ hs hxy 2, hr, dist_nonneg (x := p) (y := z)]

private def Valid (f : X → Space d) (s : ℝ) (U E : Finset X) (c : X → Fin K) : Prop :=
  ∀ x y z, x ∉ U → y ∉ U → c x = c y →
    s ≤ dist (f x) (f y) → dist (f x) (f y) ≤ 2*s → f x + f y = f z + f z → z ∈ E

variable [Fintype X]

private def fiber (c : X → Fin K) (i : Fin K) : Finset X := univ.filter fun x => c x = i

private theorem sparse_color (hK : 0 < K) (c : X → Fin K) :
    ∃ i, K * (fiber c i).card ≤ Fintype.card X := by
  have hsum : ∑ i, (fiber c i).card = Fintype.card X := by
    simpa [fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset X) univ c
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0,hK⟩, mem_univ _⟩
  have he : ∑ i, K * (fiber c i).card ≤ ∑ _i : Fin K, Fintype.card X := by
    rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le hne he
  exact ⟨i, hi⟩

private theorem exchange {U E : Finset X} {c : X → Fin K}
    (hv : Valid f s U E c)
    (hmin : ∀ (U' E' : Finset X) (c' : X → Fin K), Valid f s U' E' c' →
      (U.card : ℝ) + P * E.card ≤ U'.card + P * E'.card)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hP : 0 ≤ P) (h : R^2 ≤ r^2 + s^2 / 4)
    (i : Fin K) (p : Space d) :
    ((near f U R p).card : ℝ) ≤
      (near f (fiber c i) (R+2*s) p).card + P * (near f univ r p).card := by
  classical
  let A := near f U R p
  let B := near f (fiber c i) (R+2*s) p
  let W := near f univ r p
  let U' := (U \ A) ∪ B
  let c' := fun x => if x ∈ U then i else c x
  have ha (x) (hx : x ∉ U') (hu : x ∈ U) : dist p (f x) ≤ R := by
    by_contra hn
    exact hx (mem_union_left _ (mem_sdiff.mpr ⟨hu, fun he => hn (mem_filter.mp he).2⟩))
  have hb (x y) (hx : x ∉ U') (hy : y ∉ U') (hux : x ∈ U) (huy : y ∉ U)
      (hc : c' x = c' y) (hxy : dist (f x) (f y) ≤ 2*s) : False := by
    have hi : c y = i := by simpa [c', hux, huy] using hc.symm
    exact hy (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩,
      (dist_triangle p (f x) (f y)).trans (add_le_add (ha x hx hux) hxy)⟩))
  have hv' : Valid f s U' (E ∪ W) c' := by
    intro x y z hx hy hc h₁ h₂ hz
    by_cases hux : x ∈ U
    · by_cases huy : y ∈ U
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          inner_ball hs hr h (ha x hx hux) (ha y hy huy) h₁ hz⟩)
      exact (hb x y hx hy hux huy hc h₂).elim
    by_cases huy : y ∈ U
    · exact (hb y x hy hx huy hux hc.symm ((dist_comm _ _).le.trans h₂)).elim
    exact mem_union_left _ (hv x y z hux huy (by simpa [c', hux, huy] using hc) h₁ h₂ hz)
  have hu : U'.card + A.card ≤ U.card + B.card := by
    have hsub : A ⊆ U := filter_subset _ _
    have := card_sdiff_add_card_eq_card hsub
    have hl : U'.card ≤ (U \ A).card + B.card := card_union_le _ _
    omega
  have hu' : (U'.card : ℝ) + A.card ≤ U.card + B.card := by exact_mod_cast hu
  have hw : ((E ∪ W).card : ℝ) ≤ E.card + W.card := by exact_mod_cast card_union_le E W
  change (A.card : ℝ) ≤ B.card + P * W.card
  linarith only [hu', mul_le_mul_of_nonneg_left hw hP, hmin _ _ _ hv']

/-- For pairs at distances from s to 2s, obtain one coloring and one
exceptional set. It includes both uncolored points and allowed midpoints. -/
theorem one_scale (f : X → Space d) (hK : 0 < K) (hs : 0 < s) (hP : 0 < P)
    (hR : 0 < R) (hr : 0 ≤ r) (h : R^2 ≤ r^2 + s^2 / 4)
    (hB : P * (R+2*s)^d ≤ K * R^d) (hw : P^2 * r^d ≤ R^d) :
    ∃ (E : Finset X) (c : X → Fin K), P * E.card ≤ 3 * Fintype.card X ∧
      ∀ x y z, x ∉ E → y ∉ E → c x = c y →
        s ≤ dist (f x) (f y) → dist (f x) (f y) ≤ 2*s → f x + f y = f z + f z → z ∈ E := by
  classical
  let c₀ : X → Fin K := fun _ => ⟨0,hK⟩
  let D := univ.filter fun q : Finset X × Finset X × (X → Fin K) =>
    Valid f s q.1 q.2.1 q.2.2
  have h₀ : Valid f s univ ∅ c₀ := by simp [Valid]
  obtain ⟨⟨U,E,c⟩, hv, hopt⟩ := exists_min_image D
    (fun q => (q.1.card : ℝ) + P * q.2.1.card)
    ⟨(univ, ∅, c₀), mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  have hmin (U' E' : Finset X) (c' : X → Fin K) (ha : Valid f s U' E' c') :
      (U.card : ℝ) + P * E.card ≤ U'.card + P * E'.card :=
    hopt (U', E', c') (mem_filter.mpr ⟨mem_univ _, ha⟩)
  have hc : Valid f s U E c := (mem_filter.mp hv).2
  refine ⟨U ∪ E, c, ?_, ?_⟩
  · have he := hmin univ ∅ c₀ h₀
    simp only [card_univ, card_empty, Nat.cast_zero, mul_zero, add_zero] at he
    obtain ⟨i, hi⟩ := sparse_color hK c
    have hu := integrate_counts f U (fiber c i) univ hR.le (by positivity) hr
      (exchange hc hmin hs.le hr hP.le h i)
    rw [card_univ] at hu
    have hi' : (K : ℝ) * (fiber c i).card ≤ Fintype.card X := by exact_mod_cast hi
    have hU : P * U.card ≤ 2 * Fintype.card X := by
      apply le_of_mul_le_mul_right _ (pow_pos hR d)
      linarith only [mul_le_mul_of_nonneg_left hu hP.le,
        mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) (fiber c i).card),
        mul_le_mul_of_nonneg_right hi' (pow_pos hR d).le,
        mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]
    have hle : ((U ∪ E).card : ℝ) ≤ U.card + E.card := by exact_mod_cast card_union_le U E
    linarith only [hU, mul_le_mul_of_nonneg_left hle hP.le, he, Nat.cast_nonneg (α := ℝ) U.card]
  · intro x y z hx hy he h₁ h₂ hz
    exact mem_union_right _ (hc x y z (fun a => hx (mem_union_left _ a))
      (fun a => hy (mem_union_left _ a)) he h₁ h₂ hz)

end
end TruthMines.Results.Green25
