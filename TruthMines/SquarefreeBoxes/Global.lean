import TruthMines.SquarefreeBoxes.Valuations

/-!
# Summing gains at different places

The product formula converts the contribution from finite places to
ordinary logarithms. A common modulus has multiplicity one less than the
number of samples because its nonunit penalty is paid just once.
-/

open Real NumberField Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian

noncomputable section
namespace SquarefreeBoxes

def contribution (m : ℕ) (v : Place ℚ) : ℝ := arch v (log m) + ord v m

lemma contribution_mean (m : ℕ) : HasMean (contribution m) (log m) := by
  unfold contribution ord
  simpa only [abv_place, neg_zero, add_zero, sub_eq_add_neg] using
    (hasMean_arch (P := Place ℚ) (log m)).sub (hasMean_log (m : ℚ))

lemma contribution_fin (v : FinPlace ℚ) (m : ℕ) :
    contribution m v.place = ord v.place m := by
  rw [contribution, arch_eq_zero (by simp [FinPlace.place, Place.IsInf]), zero_add]

lemma contribution_inf (v : InfinitePlace ℚ) (m : ℕ) :
    contribution m (.inf v) = 0 := by
  rw [contribution, arch_eq (by simp [Place.IsInf]), ord, AbcCounting.at_infinity, Rat.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), add_neg_cancel]

variable {σ ι A : Type} [Fintype σ] [Fintype ι] [Fintype A]

def gain (q : ι → Poly σ) (z : σ ⊕ ι → ℚ) (v : Place ℚ) :=
  log (v.abv (jac q z)) - penalty v (chart q z)

theorem compare {q : A → ι → Poly σ} {H R : ℝ} {x : σ ⊕ ι → ℕ}
    (b : ℕ) (g : ι → ℕ) (he : Estimate q H x) (hs : ∀ a, Smooth (q a) (point x))
    (hf : ∀ v : FinPlace ℚ, ∃ a,
      (Fintype.card ι - 1 : ℝ) * ord v.place b + ∑ j, ord v.place (g j) ≤
      gain (q a) (point x) v.place)
    (hi : ∀ v : InfinitePlace ℚ, ∃ a, -R ≤ gain (q a) (point x) (.inf v)) :
    (Fintype.card ι - 1 : ℝ) * log b + ∑ j, log (g j) ≤ R + log H := by
  classical
  let c : ℝ := Fintype.card ι - 1
  let l (v : Place ℚ) := c * contribution b v + (∑ j, contribution (g j) v) - arch v R
  have hm : HasMean l (c * log b + (∑ j, log (g j)) - R) :=
    (((contribution_mean b).const_mul c).add
      (hasMean_sum (f := fun j => contribution (g j))
        (m := fun j => log (g j)) (fun j _ => contribution_mean _))).sub (hasMean_arch R)
  have hl (v : Place ℚ) : ∃ a, l v ≤ gain (q a) (point x) v := by
    cases v with
    | inf v =>
      simpa only [l, contribution_inf, sum_const_zero, mul_zero, add_zero, zero_sub,
        arch_eq (show IsArch (.inf v : Place ℚ) by simp [Place.IsInf])] using hi v
    | fin v =>
      change ∃ a, l v.place ≤ gain (q a) (point x) v.place
      simpa only [l, c, contribution_fin, arch_eq_zero
        (show ¬ IsArch v.place by simp [Place.IsInf, FinPlace.place]), sub_zero] using hf v
  choose sel hsel using hl
  have hr : Regular q (point x) := by
    refine ⟨?_, fun a => (hs a).jac_ne⟩
    rintro a (i | j)
    · exact (hs a).base i
    · exact (hs a).val j
  let r (v : Place ℚ) := gain (q (sel v)) (point x) v
  have hm' : HasMean r (mean r) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (fun a => jac (q a) (point x)) sel).sub
      (finiteSupport_penalty hr.1 sel)
  rw [add_comm R, ← sub_le_iff_le_add]
  exact (hm.le hm' hsel).trans (he hr sel)

end SquarefreeBoxes
