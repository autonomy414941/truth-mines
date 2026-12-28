module

public import TruthMines.Results.IntegralTwists.Statement
public import TruthMines.Results.IntegralTwists.Lines
public import TruthMines.Results.IntegralTwists.Determinant

/-!
# Counting integral determinant levels

An absolute determinant in a bounded interval gives two strips,
each a union of boundedly many parallel lines. We count the integer
levels before solving the linear equation over the rationals.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

lemma mem_box {m : ℤ} {M : ℝ} : m ∈ box M ↔ |(m : ℝ)| ≤ M := by
  rw [box,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

lemma card_box {M : ℝ} (hm : 0 ≤ M) : (#(box M) : ℝ) ≤ 2*M+1 := by
  have hp := Int.floor_nonneg.mpr hm
  rw [box,Int.card_Icc,← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le M]

variable {F : ℤ[X]} {k y v : ℕ} {S : Finset (ℤ × ℤ)} {P Q : ℤ} {M : ℝ}

private lemma strip (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : k ≠ 0)
    (hy : 0 < y) (hv : 0 < v) (hq : Q ≠ 0)
    (hh : ∀ i ∈ S, Side F k i.1 ∧ Side F k i.2 ∧ i.1 ≠ i.2)
    (hc : ∀ i ∈ S, ∃ u, Sign k u ∧ Cross F k y v u i.1 i.2)
    (hb : ∀ i ∈ S, P*coord F i.1 + Q*coord F i.2 ∈ box M) :
    #S ≤ #(box M) * (2 * F.natDegree) := by
  let g (i : ℤ × ℤ) := P*coord F i.1 + Q*coord F i.2
  have hs : S.filter (fun i => g i ∈ box M) = S := filter_true_of_mem hb
  have hsum := sum_card_fiberwise_eq_card_filter S (box M) g
  rw [hs] at hsum
  rw [← hsum,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m _
  let a := -(P : ℚ)/Q
  let b := ((m : ℚ)-(P+Q : ℚ)*offset F) / ((Q : ℚ)*slope F)
  apply line_bound hF hn hk hy hv (a := a) (b := b) (fun i h => hh i (mem_filter.mp h).1)
    _ (fun i h => hc i (mem_filter.mp h).1)
  intro i hi
  have he : (P : ℚ)*((slope F : ℚ)*i.1 + offset F) +
      (Q : ℚ)*((slope F : ℚ)*i.2 + offset F) = m := by
    exact_mod_cast (show P*(slope F*i.1 + offset F) + Q*(slope F*i.2 + offset F) = m
      from (mem_filter.mp hi).2)
  have ht : (slope F : ℚ) ≠ 0 := by exact_mod_cast slope_ne_zero (show 0 < F.natDegree by omega)
  have hu : (Q : ℚ) ≠ 0 := by exact_mod_cast hq
  unfold a b
  field_simp
  linarith

private lemma split_det {x z R T : ℤ}
    (h : |((|x| * R - |z| * T : ℤ) : ℝ)| ≤ M) :
    R*x + T*z ∈ box M ∨ R*x + (-T)*z ∈ box M := by
  rw [mem_box,mem_box]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hx,abs_of_nonneg hz] at h
    right
    rwa [show R*x + -T*z = x*R-z*T by ring]
  · rw [abs_of_nonneg hx,abs_of_nonpos hz] at h
    left
    rwa [show R*x + T*z = x*R-(-z)*T by ring]
  · rw [abs_of_nonpos hx,abs_of_nonneg hz] at h
    left
    rwa [show R*x + T*z = -((-x)*R-z*T) by ring,Int.cast_neg,abs_neg]
  · rw [abs_of_nonpos hx,abs_of_nonpos hz] at h
    right
    rwa [show R*x + -T*z = -((-x)*R-(-z)*T) by ring,Int.cast_neg,abs_neg]

lemma determinant_levels (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : k ≠ 0)
    (hy : 0 < y) (hv : 0 < v) (hq : Q ≠ 0) (hm : 0 ≤ M)
    (hh : ∀ i ∈ S, Side F k i.1 ∧ Side F k i.2 ∧ i.1 ≠ i.2)
    (hc : ∀ i ∈ S, ∃ u, Sign k u ∧ Cross F k y v u i.1 i.2)
    (hb : ∀ i ∈ S, |((|coord F i.1| * P - |coord F i.2| * Q : ℤ) : ℝ)| ≤ M) :
    (#S : ℝ) ≤ (2*M+1) * (4 * F.natDegree) := by
  let f (i : ℤ × ℤ) := P*coord F i.1 + Q*coord F i.2 ∈ box M
  have h : #S ≤ #(box M)*(2*F.natDegree) + #(box M)*(2*F.natDegree) := by
    rw [← card_filter_add_card_filter_not f]
    apply Nat.add_le_add
    · exact strip hF hn hk hy hv hq (P := P)
        (fun i h => hh i (mem_filter.mp h).1) (fun i h => hc i (mem_filter.mp h).1)
        (fun _ h => (mem_filter.mp h).2)
    · apply strip hF hn hk hy hv (neg_ne_zero.mpr hq) (P := P)
        (fun i h => hh i (mem_filter.mp h).1) (fun i h => hc i (mem_filter.mp h).1)
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact (split_det (hb i hi)).resolve_left h
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  push_cast
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right (card_box hm)
    (show (0 : ℝ) ≤ 4 * F.natDegree by positivity))

end IntegralTwists
