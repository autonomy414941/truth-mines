module

public import TruthMines.Results.WilsonWeakCoupling.Row

/-!
# Slab estimates in a tube of flat centers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal

variable {L : ℕ} [NeZero L]

private theorem square_small {A C s : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ A) (h : A ≤ C/s) :
    s^2 * A^2 ≤ C^2 := by
  rw [← mul_pow, mul_comm]
  have hs' : 0 < s := by linarith
  exact pow_le_pow_left₀ (mul_nonneg ha hs'.le) ((le_div_iff₀ hs').mp h) 2

omit [NeZero L] in
private theorem face_small {s : ℝ} (hs : 1 ≤ s) {V G : Slice L}
    (hg : ∀ i j x, bend (spatial G) i j x = 0)
    (hv : V ∈ box s G) (p : Face L) : s^2 * faceDefect V p ≤ 128 := by
  obtain ⟨⟨ij,x⟩,rfl⟩ := (faceEquiv L).surjective p
  have hd (i x) : chord (spatial G i x) (spatial V i x) ≤ 4/s :=
    box_near hs hv _
  have hb := nearby_bend hg hd ij.1.1 ij.1.2 x
  rw [show 4*(4/s) = 16/s by ring] at hb
  have he := square_small hs (chord_nonneg _ _) hb
  change s^2 * bend (spatial V) ij.1.1 ij.1.2 x ^2 ≤ _ at he
  rw [face_bend] at he
  linarith only [he]

theorem spatial_near {s : ℝ} (hs : 1 ≤ s) {V G : Slice L}
    (hg : ∀ i j x, bend (spatial G) i j x = 0)
    (hv : V ∈ box s G) :
    spatialActionOnSlice (s^2) (sliceLift V) ≤ 384 * (L:ℝ)^3 := by
  rw [spatial_sum, Finset.mul_sum]
  apply le_trans (b := ∑ _ : Face L, (128:ℝ))
  · exact Finset.sum_le_sum fun p _ => face_small hs hg hv p
  · simp only [Finset.sum_const, Finset.card_univ, face_count, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

theorem bend_small {s : ℝ} (hs : 1 ≤ s) {V : Slice L}
    (hv : spatialActionOnSlice (s^2) (sliceLift V) ≤ 30000 * (L:ℝ)^3) (i j : Fin 3) :
    ∑ x, bend (spatial V) i j x ^ 2 ≤ 1000000 * L^3 / s^2 := by
  rw [spatial_sum, ← Equiv.sum_comp (faceEquiv L), Fintype.sum_prod_type] at hv
  have hd (p : Plane) : ∑ x, bend (spatial V) p.1.1 p.1.2 x ^2 ≤
      1000000 * L^3 / s^2 := by
    have hu := Finset.single_le_sum
      (f := fun q : Plane => ∑ x, faceDefect V (faceEquiv L (q,x)))
      (fun _ _ => Finset.sum_nonneg fun _ _ => defect_nonneg _) (Finset.mem_univ p)
    simp only [face_bend, ← Finset.mul_sum]
    have hs' : 0 < s := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg s), hv,
      show 0 ≤ (L:ℝ)^3 by positivity]
  rcases lt_trichotomy i j with h|h|h
  · exact hd ⟨(i,j),h⟩
  · subst j
    simp only [bend, chord_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  · have he (x) : bend (spatial V) i j x = bend (spatial V) j i x := chord_comm _ _
    simp_rw [he]
    exact hd ⟨(j,i),h⟩

theorem adjacent_weight {s : ℝ} (hs : 1 ≤ s) {A B U V : Slice L}
    (ha : ∀ i j x, bend (spatial A) i j x = 0)
    (hb : ∀ i j x, bend (spatial B) i j x = 0)
    (h : ∀ e, chord (A e) (B e) ≤ 12/s)
    (hu : U ∈ box s A) (hv : V ∈ box s B) :
    Real.exp (-overhead L) ≤ (bare L s).K V U := by
  have hd (e) : s^2 * chord (U e) (V e)^2 ≤ 400 := by
    have hi := chord_tri (U e) (A e) (V e)
    rw [chord_comm (U e) (A e)] at hi
    have hk : chord (U e) (V e) ≤ 20/s := by
      exact (hi.trans (add_le_add (box_near hs hu e) ((chord_tri (A e) (B e) (V e)).trans
        (add_le_add (h e) (box_near hs hv e))))).trans_eq (by ring)
    exact (square_small hs (chord_nonneg _ _) hk).trans (by norm_num)
  have hsum : s^2 * (2 * moving V U) ≤ 1200 * (L:ℝ)^3 := by
    rw [moving_sq, Finset.mul_sum]
    exact (Finset.sum_le_card_nsmul _ _ 400 fun e _ => hd e).trans_eq (by
      rw [Finset.card_univ, link_count, nsmul_eq_mul]; push_cast; ring)
  rw [bare_eq, Real.exp_le_exp, overhead]
  linarith only [hsum, spatial_near hs ha hu, spatial_near hs hb hv,
    show 0 ≤ (L:ℝ)^3 by positivity]

end TruthMines.WilsonWeakCoupling
