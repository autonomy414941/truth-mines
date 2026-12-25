module

public import TruthMines.Results.ReciprocalRoth.Exceptional

/-!
# The cubic bound

Separate the exceptional index triples before applying Cauchy–Schwarz.
For the others, summing over normal forms loses at most the fiber bound.
Only the input g is required to have sum zero and vanish at infinity.
-/

@[expose] public section

namespace TruthMines.Results.ReciprocalRoth

open Finset

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pullbacks by inversions with weight h on the centers. -/
def op (c : F) (h : F → ℝ) (g : Option F → ℝ) (u : Option F) : ℝ :=
  ∑ x, h x * g (invAt c x u)

private def kernel (c : F) (f : Option F → ℝ) (g : F → ℝ) (p : F × F × F) :=
  ∑ u, f u * lift g (invAt c p.1 (invAt c p.2.1 (invAt c p.2.2 u)))

private theorem kernel_bound {c : F} (hc : c ≠ 0) (f : Option F → ℝ) (g : F → ℝ)
    (p : F × F × F) : kernel c f g p ^ 2 ≤ energy f * energy g := by
  let e (x : F) := (invAt_involutive hc x).toPerm _
  let a := ((e p.2.2).trans (e p.2.1)).trans (e p.1)
  have he := cauchy f (fun u => lift g (a u))
  rw [energy_perm, energy_lift] at he
  exact he

private theorem regular_moment {c : F} (hc : c ≠ 0) (f : Option F → ℝ)
    (g : F → ℝ) (hg : ∑ x, g x = 0)
    (s : Finset (F × F × F)) (hs : ∀ p ∈ s, Regular c p) :
    (∑ p ∈ s, kernel c f g p ^ 2) ≤
      4 * ((Fintype.card F : ℝ) ^ 2 * energy f * energy g) := by
  rw [← sum_fiberwise s (encode c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_moment f g hg) (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  let t := s.filter (fun p => encode c p = m)
  have ht (p) (hp : p ∈ t) : Regular c p ∧ encode c p = m :=
    ⟨hs p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have ht' : (t.card : ℝ) ≤ 4 := by exact_mod_cast fiber_bound t hc m ht
  calc
    _ = ∑ _p ∈ t, coeff f g m ^ 2 := by
      apply sum_congr rfl
      intro p hp
      rw [← (ht p hp).2]
      unfold kernel coeff encode
      simp only [triple hc _ _ _ (ht p hp).1.2.2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht' (sq_nonneg _)

private theorem regular_bound {c : F} (hc : c ≠ 0) (h : F → ℝ) (f : Option F → ℝ)
    (g : F → ℝ) (hg : ∑ x, g x = 0)
    (s : Finset (F × F × F)) (hs : ∀ p ∈ s, Regular c p) :
    (∑ p ∈ s, weight h p * kernel c f g p) ^ 2 ≤
      4 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 * (energy f * energy g) := by
  refine le_trans (sum_mul_sq_le_sq_mul_sq s _ _) ?_
  have hw : (∑ p ∈ s, weight h p ^ 2) ≤ energy h ^ 3 := by
    rw [← weight_energy]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hh := energy_nonneg h
  refine le_trans (mul_le_mul hw (regular_moment hc f g hg s hs)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

private theorem expand_cube (c : F) (h : F → ℝ) (f : Option F → ℝ) (g : F → ℝ) :
    (∑ u, f u * op c h (op c h (op c h (lift g))) u) =
      ∑ p, weight h p * kernel c f g p := by
  conv_rhs =>
    unfold kernel
    simp only [mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type_right, weight, op, mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

private theorem join_bounds {a b d : ℝ} (ha : a ^ 2 ≤ 4 * d) (hb : b ^ 2 ≤ 9 * d) :
    (a + b) ^ 2 ≤ 25 * d := by
  nlinarith [sq_nonneg (3 * a - 2 * b)]

theorem cubic_bound {c : F} (hc : c ≠ 0) (h : F → ℝ) (f : Option F → ℝ)
    (g : F → ℝ) (hg : ∑ x, g x = 0) :
    (∑ u, f u * op c h (op c h (op c h (lift g))) u) ^ 2 ≤
      25 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 * (energy f * energy g) := by
  classical
  rw [expand_cube, ← sum_filter_add_sum_filter_not univ (Regular c)]
  have ha := regular_bound hc h f g hg (univ.filter (Regular c))
    (fun _ hp => (mem_filter.mp hp).2)
  have hb := exceptional_bound hc h (univ.filter (fun p => ¬Regular c p))
    (fun _ hp => (mem_filter.mp hp).2) (kernel c f g) (kernel_bound hc f g)
  have hq : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hh := energy_nonneg h
  have hf := energy_nonneg f
  have hg' := energy_nonneg g
  have hb' := hb.trans (show _ ≤ 9 * (Fintype.card F : ℝ) ^ 2 * energy h ^ 3 *
      (energy f * energy g) from by
    gcongr
    nlinarith)
  simp only [mul_assoc] at ha hb' ⊢
  exact join_bounds ha hb'

end
end TruthMines.Results.ReciprocalRoth
