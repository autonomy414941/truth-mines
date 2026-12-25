module

public import TruthMines.Results.Witsenhausen.Tail

/-!
# Achievability by a deterministic pair

The choice of shift can depend on the source law. The decoder uses the
same fixed shift as the encoder, without shared randomness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace TruthMines.Results.Witsenhausen

private lemma sum_loss_upper {a D h : ℝ} {n : ℕ} (ha : 0 < a) (hd : 4 ≤ D)
    (hh : 0 < h) (hh' : h ≤ 1) (heq : D = n*h)
    (hscale : D * exp (-(D^2) / 8) ≤ 4*a) (x : ℝ) :
    (∑ i ∈ range n, loss a (lattice D (i*h)) (lattice D (i*h)) x) ≤
      ENNReal.ofReal (n * (a * (D^2/12 + 17))) := by
  have hp : 0 < D := by linarith
  let c := 4 * D * exp (-(D^2)/8)
  have hc : 0 ≤ c := by unfold c; positivity
  let u := fun i : ℕ => a * (lattice D (i*h) x - x)^2 + c
  calc
    _ ≤ ∑ i ∈ range n, ENNReal.ofReal (u i) := by
      apply sum_le_sum
      intro i _
      unfold loss u
      rw [ENNReal.ofReal_add (by positivity) hc]
      exact add_le_add le_rfl (lattice_risk hd _ _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold u; positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold u
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (lattice_grid hp hh heq x) ha.le) (le_refl _)).trans ?_
      have hc' : c ≤ 16*a := by unfold c; linarith
      have hh2 : h^2/6 ≤ 1 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_left hh2 (show 0 ≤ n*a by positivity)]

lemma lattice_upper (σ : ℝ) {a D : ℝ} (ha : 0 < a) (hd : 4 ≤ D)
    (hscale : D * exp (-(D^2) / 8) ≤ 4*a) :
    ∃ t : ℝ, cost a σ (lattice D t) (lattice D t) ≤ ENNReal.ofReal (a * (D^2/12 + 17)) := by
  have hp : 0 < D := by linarith
  let n := ⌈D⌉₊
  let h := D / n
  let L := fun i : ℕ => lattice D (i*h)
  let μ := gaussianReal 0 (σ.toNNReal^2)
  have hn : 0 < n := Nat.ceil_pos.mpr hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := (div_le_one hn').mpr (Nat.le_ceil D)
  have heq : D = n*h := by unfold h; field_simp
  have hL (i : ℕ) : Measurable (L i) := lattice_measurable _ _
  obtain ⟨i, _, hi⟩ := exists_min_image (range n) (fun j => cost a σ (L j) (L j))
    (nonempty_range_iff.mpr hn.ne')
  refine ⟨i*h, (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hn.ne' : (n : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top n)).mp ?_⟩
  calc
    _ = ∑ _j ∈ range n, cost a σ (L i) (L i) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range n, cost a σ (L j) (L j) := sum_le_sum hi
    _ = ∫⁻ x, ∑ j ∈ range n, loss a (L j) (L j) x ∂μ := by
      rw [lintegral_finsetSum _ (f := fun j => loss a (L j) (L j))
        (fun j _ => loss_measurable a (hL j) (hL j))]
      rfl
    _ ≤ ∫⁻ _x : ℝ, ENNReal.ofReal (n * (a * (D^2/12 + 17))) ∂μ :=
      lintegral_mono (fun x => sum_loss_upper ha hd hh hh' heq hscale x)
    _ = _ := by
      rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul hn'.le, ENNReal.ofReal_natCast]

end TruthMines.Results.Witsenhausen
