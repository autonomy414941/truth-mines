module

public import TruthMines.Results.TwistDensity.Solution
import all TruthMines.Core.NumberTheory.Analytic.LargeSieve.Farey

/-!
# Specializations of the spacing hypothesis

This module checks the specification by applying the completed proof.
It is separate from the dependency chain of the headline theorem.
A common multiple (which may vary with the pair) controls the circle
spacing. The unshifted specialization below has no selection or spacing
hypotheses and allows all primitive conductors dividing one modulus.
-/

public section

namespace TruthMines.Results.TwistDensity.Witness

open TruthMines.Results TruthMines.Results.HybridDensity TruthMines.Results.TwistDensity
open TruthMines.Core.NumberTheory.Analytic.LargeSieve

theorem common_multiple (D : Finset ℕ) (L : ℝ)
    (h : ∀ q ∈ D, ∀ r ∈ D, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ L ∧ q ∣ m ∧ r ∣ m) :
    Spaced D L := by
  intro q hq r hr a ha b hb haq hbr hne
  obtain ⟨m,hm,hL,⟨u,hu⟩,⟨v,hv⟩⟩ := h q hq r hr
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le b).trans_lt hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := farey_separation (le_max_left q r) (le_max_right q r) ha hb haq hbr hne
  have hmqr : 0 < max q r := (Nat.zero_le a).trans_lt (ha.trans_le (le_max_left q r))
  have hpos : 0 < ‖((a / q - b / r : ℝ) : UnitAddCircle)‖ :=
    lt_of_lt_of_le (by positivity) hp
  rw [UnitAddCircle.norm_eq] at hpos ⊢
  set k := round (a / q - b / r : ℝ)
  have he : (a / q - b / r - k : ℝ) * m = ((a*u - b*v - k*m : ℤ) : ℝ) := by
    push_cast
    rw [sub_mul, sub_mul, show (a / q * m : ℝ) = a*u by rw [hu, Nat.cast_mul]; field_simp,
      show (b / r * m : ℝ) = b*v by rw [hv, Nat.cast_mul]; field_simp]
  have hn : (a*u - b*v - k*m : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    exact mul_ne_zero (abs_pos.mp hpos) hm0.ne' he
  rw [← one_div]
  refine (one_div_le_one_div_of_le hm0 hL).trans ?_
  rw [div_le_iff₀ hm0, ← abs_of_pos hm0, ← abs_mul, he]
  exact_mod_cast Int.one_le_abs hn

noncomputable def divisorsBox (q : ℕ) (hq : 1 ≤ q) : Box where
  D := (Finset.Icc 1 q).filter (· ∣ q)
  L := q
  H := 1
  center := 0
  variablePart := id
  factor _ := 1
  positive := fun _ h => (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  one_le := by exact_mod_cast hq
  width := le_rfl
  spacing := common_multiple _ _ fun _ h _ h' =>
    ⟨q,hq,le_rfl,(Finset.mem_filter.mp h).2,(Finset.mem_filter.mp h').2⟩
  bounded := by simp

theorem degreeTwo (F : Family 2) (hf : F.Admissible) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ∀ Z : Finset (Twist × ℂ),
      (∀ z ∈ Z, z.1 ∈ F.twists ∧ z.1.q ∣ q ∧ |z.2.im| ≤ 1 ∧
        7 / 10 ≤ z.2.re ∧ z.2.re ≤ 1) →
      (∑ z ∈ Z, (analyticOrderNatAt (F.Λ z.1) z.2 : ℝ)) ≤
        C * (2 * (q : ℝ)) ^ ((3 : ℝ) / 4 + ε) := by
  obtain ⟨C,hC,H⟩ := localDensity 2 le_rfl F hf (7/10) 1 ε
    (by norm_num) (by norm_num) zero_le_one (by norm_num) he
  refine ⟨C,hC,?_⟩
  intro q hq Z hZ
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht := H (2 * q) (by linarith) (divisorsBox q hq)
    (by simp [divisorsBox]; linarith) Z (fun _ _ _ _ he => he)
  rw [show (3 : ℝ) / 4 = max ((2 : ℕ) : ℝ) (4 * 1 / (3 - 2 * (7/10))) * (1 - 7/10) by
    norm_num [max_def]]
  apply ht
  intro z hz
  obtain ⟨hx,hd,hi,hr⟩ := hZ z hz
  have hs := Nat.le_of_dvd hq hd
  have hm : (z.1.q : ℝ) ≤ q := by exact_mod_cast hs
  refine ⟨hx, ⟨?_,fun n => (one_mul _).symm⟩, ?_, by simpa [divisorsBox] using hi, hr⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨z.1.pos,hs⟩,hd⟩
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) z.1.q)]

end TruthMines.Results.TwistDensity.Witness
