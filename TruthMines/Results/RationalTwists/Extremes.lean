module

public import TruthMines.Results.RationalTwists.Transport
public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting

/-!
# Large squares and large heights

For height H above X we save (X/H)^3. Indeed the two bounds on the
size of the form, O(H^n) and X^n y², cross at y = (H/X)^(n/2).
Using the weaker threshold (H/X)^3 suffices in every degree n ≥ 6.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

theorem big_factors (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H Y : ℝ, 1 ≤ H → 0 < Y → ∀ s : Finset Point,
      (∀ p ∈ s, regular f p ∧ ht p ≤ 2*H ∧ ∃ y : ℕ, Y ≤ y ∧
        y^2 ∣ (form F n p).natAbs) →
      (#s : ℝ) ≤ C * H^(2+δ) / Y := by
  obtain ⟨C,hC,h⟩ := count_extractions f hn hu hd
  obtain ⟨A,hA,h'⟩ := form_upper F n
  refine ⟨C*A,by positivity,?_⟩
  intro H Y hH hY s hs
  apply (h H (A/Y) hH (by positivity) s ?_).trans_eq
  · ring
  intro p hp
  obtain ⟨hr,hh,y,hy,hv⟩ := hs p hp
  have ht' := zero_lt_one.trans_le (ht_one hr.1)
  refine ⟨hr,hh,y,Nat.cast_pos (α := ℝ) |>.mp (hY.trans_le hy),hv,(h' p ht').trans ?_⟩
  exact le_trans (le_of_eq (by field_simp : A * ht p^n = A/Y * ht p^n * Y))
    (mul_le_mul_of_nonneg_left hy (by positivity))

private lemma trade {X H t y A b : ℝ} (hX : 0 < X) (hH : X ≤ H) (ht : H ≤ t)
    (hy : 0 < y) (ha : 0 ≤ A) (hn : 6 ≤ n)
    (hb : b ≤ A*t^n) (hx : b ≤ X^n*y^2) :
    b ≤ ((A+1)*X^3/H^3)*t^n*y := by
  have hp := hX.trans_le hH
  have ht' := hp.trans_le ht
  rcases le_total (H^3) (X^3*y) with he | he
  · apply hb.trans
    field_simp
    linarith [mul_le_mul_of_nonneg_left he ha, show 0 < X^3*y by positivity]
  apply hx.trans
  have hi : X^n * H^6 ≤ X^6 * t^n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    calc
      _ = X^6 * (H^6 * X^m) := by ring
      _ ≤ _ := by gcongr; exact hH.trans ht
  apply le_of_mul_le_mul_left _ (show 0 < X^3 * H^3 by positivity)
  calc
    _ = X^n * H^3 * (X^3*y) * y := by ring
    _ ≤ X^n * H^3 * H^3 * y := by gcongr
    _ = X^n * H^6 * y := by ring
    _ ≤ X^6 * t^n * y := by gcongr
    _ ≤ X^3 * H^3 * ((A+1)*X^3/H^3*t^n*y) := by
      field_simp
      linarith

open TruthMines.Core.NumberTheory.PowerFree.FiniteCounting (dyadic_sum geometric geometric_pos)

theorem far_heights (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X L : ℝ, 1 ≤ X → X ≤ L → ∀ S : Finset Point,
      (∀ p ∈ S, regular f p ∧ L ≤ ht p ∧ ∃ y : ℕ, 0 < y ∧
        y^2 ∣ (form F n p).natAbs ∧ |(form F n p : ℝ)| ≤ X^n * (y : ℝ)^2) →
      (#S : ℝ) ≤ C * X^3 * L^(-1+δ) := by
  obtain ⟨C,hC,h⟩ := count_extractions f hn hu hd
  obtain ⟨A,hA,h'⟩ := form_upper F n
  have hq : -1 + δ < 0 := by linarith
  have hg := geometric_pos hq
  refine ⟨geometric (-1+δ) * (C*(A+1)),by positivity,?_⟩
  intro X L hX hL S hs
  have hx := zero_lt_one.trans_le hX
  have hb (H : ℝ) (hh : L ≤ H) (s : Finset Point) (hsub : s ⊆ S)
      (hs' : ∀ p ∈ s, H ≤ ht p ∧ ht p ≤ 2*H) :
      ∑ _p ∈ s, (1 : ℝ) ≤ C*(A+1)*X^3*H^(-1+δ) := by
    have hH := hL.trans hh
    have hp := hx.trans_le hH
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply (h H ((A+1)*X^3/H^3) (hX.trans hH) (by positivity) s ?_).trans_eq
    · rw [rpow_add hp,rpow_add hp,rpow_two,rpow_neg_one]
      field_simp
    intro p h₀
    obtain ⟨hr,_,y,hy,hv,hb'⟩ := hs p (hsub h₀)
    obtain ⟨h₁,h₂⟩ := hs' p h₀
    exact ⟨hr,h₂,y,hy,hv,trade hx hH h₁ (by positivity) hA.le h6 (h' p (hp.trans_le h₁)) hb'⟩
  have hh := dyadic_sum (fun _ => 1) ht hq (by positivity : 0 ≤ C*(A+1)*X^3)
    (hX.trans hL) S (fun p hp => (hs p hp).2.1) hb
  simpa only [sum_const,nsmul_eq_mul,mul_one,mul_assoc] using hh

end RationalTwists
