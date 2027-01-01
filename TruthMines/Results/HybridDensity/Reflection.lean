module

public import TruthMines.Results.HybridDensity.Archimedean
public import TruthMines.Results.HybridDensity.Completion
public import TruthMines.Results.HybridDensity.Series
public import TruthMines.Results.HybridDensity.Strip
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszSmoothing

/-!
# Reflection and growth of the ordinary functions

The uniform boundary estimate uses only the functional equation, the
archimedean and conductor data, and absolute convergence on the right.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (stripPolynomial)
open Complex Finset
open scoped ComplexConjugate

variable {d : ℕ} {F : Family d}

def reflects (F : Family d) (R a : ℝ) : Prop :=
  ∀ x ∈ F.twists, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 - a →
    ‖F.L x s‖ ≤ R * ((x.q : ℝ) * (1 + |s.im|)) ^ ((d : ℝ) * (1 / 2 - s.re)) *
      ‖F.L x (1 - conj s)‖

theorem twist_height_ge_one (x : Twist) (v : ℝ) : 1 ≤ (x.q : ℝ) * (1 + |v|) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast x.pos) (by simp)

private theorem shift_gap (S : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ κ ∈ S, -1/2 < κ.re → δ ≤ 1/2 + κ.re := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1/4,by norm_num,le_rfl,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨δ,hδ,hδ',h⟩ := ih
    by_cases ha : -1 / 2 < a.re
    · refine ⟨min δ (1/2+a.re),lt_min hδ (by linarith),(min_le_left _ _).trans hδ',?_⟩
      intro κ hκ hk
      rcases mem_insert.mp hκ with rfl | hm
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (h κ hm hk)
    refine ⟨δ,hδ,hδ',?_⟩
    intro κ hκ hk
    rcases mem_insert.mp hκ with rfl | hm
    · exact (ha hk).elim
    exact h κ hm hk

/-- The finite set of shifts gives uniformity as the abscissa tends to
the critical line from the left. -/
theorem Family.Admissible.uniform_reflection (h : F.Admissible) :
    ∃ R : ℝ, 1 ≤ R ∧ reflects F R (1/2) := by
  obtain ⟨A, hA, hq⟩ := h.level
  obtain ⟨S, hS⟩ := h.arch
  let K := 1 + ∑ κ ∈ S, ‖κ‖
  have hK : 1 ≤ K := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨δ,hδ,hδ',hgap⟩ := shift_gap S
  obtain ⟨C, hC, hΓ⟩ := archimedean_ratio_gap hδ hδ' hK
  refine ⟨A ^ 2 * C ^ d, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hC), ?_⟩
  intro x hx s hs hs'
  rcases lt_or_eq_of_le hs' with hlt | heq
  case inr =>
    have he : 1 - conj s = s := by apply Complex.ext <;> simp; linarith
    rw [he,heq,show (1/2:ℝ)-(1-1/2) = 0 by norm_num,mul_zero,Real.rpow_zero,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hC))
  let e := 1 / 2 - s.re
  have he : 0 ≤ e := by unfold e; linarith
  have he2 : e ≤ 2 := by unfold e; linarith
  have hlev : F.conductor x ^ e ≤ A ^ 2 * (x.q : ℝ) ^ ((d : ℝ) * e) := by
    refine (Real.rpow_le_rpow (hq _ hx).1.le (hq _ hx).2 he).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hA he2
  have hg : (∏ j : Fin d, ‖Gammaℝ (1 - conj s + F.shift x j) / Gammaℝ (s + F.shift x j)‖) ≤
      C ^ d * (1 + |s.im|) ^ ((d : ℝ) * e) := by
    have hb (j : Fin d) : ‖F.shift x j‖ ≤ K :=
      (single_le_sum (f := fun κ => ‖κ‖) (fun _ _ => norm_nonneg _) (hS x hx j).1).trans
        (le_add_of_nonneg_left zero_le_one)
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
      hΓ (F.shift x j) s (hS x hx j).2 (hb j) hs (by linarith)
        (by linarith [hgap _ (hS x hx j).1 (hS x hx j).2]))).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin, mul_pow, mul_comm (d : ℝ),
      Real.rpow_mul_natCast (by positivity)]
  rw [h.norm_reflection hx (by linarith : s.re < 1 / 2)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul hlev hg (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (x.q : ℝ)) (by positivity : 0 ≤ 1 + |s.im|)]
  unfold e
  exact le_of_eq (by ring)

theorem Family.Admissible.reflection_bound (h : F.Admissible)
    {a : ℝ} (ha : 1 / 2 < a) (_ha' : a ≤ 3 / 4) :
    ∃ R : ℝ, 1 ≤ R ∧ reflects F R a := by
  obtain ⟨R,hR,hr⟩ := h.uniform_reflection
  exact ⟨R,hR,fun x hx s hs hs' => hr x hx s hs (by linarith)⟩

def hasGrowth (F : Family d) (B : ℝ) : Prop :=
  ∀ x ∈ F.twists, ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 →
    ‖F.L x s‖ ≤ B * ((x.q : ℝ) * (1 + |s.im|)) ^ (2 * d)

private theorem boundary_estimate (h : F.Admissible) {R : ℝ} (hR : 1 ≤ R)
    (hr : reflects F R (3 / 4)) {x : Twist} (hx : x ∈ F.twists)
    (z : ℂ) (hz : z.re = -1 ∨ z.re = 4) :
    ‖F.L x z‖ ≤ R * weightTwo F.a * (x.q : ℝ) ^ (2 * d) * (1 + |z.im|) ^ (2 * d) := by
  rw [mul_assoc (R * weightTwo _), ← mul_pow]
  have ht := twist_height_ge_one x z.im
  have ha := weightTwo_nonneg F.a
  rcases hz with hleft | hright
  · refine (hr x hx z hleft.ge (by linarith)).trans ?_
    have hh : 2 ≤ (1 - conj z).re := by simp [hleft]; norm_num
    have hpow : ((x.q : ℝ) * (1 + |z.im|)) ^ ((d : ℝ) * (1 / 2 - z.re)) ≤
        ((x.q : ℝ) * (1 + |z.im|)) ^ (2 * d) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le ht
      rw [hleft]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
    rw [mul_right_comm R (weightTwo _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
      (h.right_upper hx hh) (norm_nonneg _) (by positivity)
  · exact (h.right_upper hx (by linarith : 2 ≤ z.re)).trans
      ((le_mul_of_one_le_left ha hR).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)))

theorem Family.Admissible.strip_bound (h : F.Admissible) :
    ∃ B : ℝ, 1 ≤ B ∧ hasGrowth F B ∧
      ∀ x ∈ F.twists, ∀ s : ℂ, s.re = 2 → 1 ≤ ‖F.L x s‖ * B := by
  obtain ⟨R, hR, hr⟩ := h.reflection_bound (by norm_num : (1:ℝ)/2 < 3/4) le_rfl
  let U := R * weightTwo F.a * 12 ^ (2 * d)
  let B := max (max 1 (weightTwo F.b)) U
  refine ⟨B, le_max_of_le_left (le_max_left _ _), ?_, ?_⟩
  · intro x hx s hs hs'
    have hw := weightTwo_nonneg F.a
    have hb := uniform_strip (h.differentiable_L hx) (h.finiteOrder x hx)
      (by positivity : 0 ≤ R * weightTwo F.a * (x.q : ℝ) ^ (2 * d))
      (boundary_estimate h hR hr hx) (by linarith : -1 ≤ s.re) hs'
    refine hb.trans ?_
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ U) (by positivity))
    unfold U
    exact le_of_eq (by ring)
  · intro x hx s hs
    exact (h.right_lower hx hs.ge).trans
      (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_max_right _ _)) (norm_nonneg _))

theorem hasGrowth.polynomial {B : ℝ} (hg : hasGrowth F B) (hB : 1 ≤ B)
    {x : Twist} (hx : x ∈ F.twists) : stripPolynomial (F.L x) (2 * d) := by
  refine ⟨B * (x.q : ℝ) ^ (2 * d), by positivity, ?_⟩
  intro z hz hz'
  simpa only [mul_pow, mul_assoc] using hg x hx z hz (by linarith)


end TruthMines.Results.HybridDensity
