import TruthMines.AbcCounting.Mean
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.RadicalProperties
import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# Comparing the global linear forms loss to the sum of abc defects

Select a frame independently at each place. The gain at infinity is
repeated for all satellites. After summation the joint radical appears
on **both** sides, so one common multiple of the individual radicals suffices.
-/

open Real TruthMines.Core.NumberTheory ABC.Effective Arith
open Arith.Gauge hiding height
open Vojta.Unbounded Vojta.Unbounded.LinearForms Finset

noncomputable section

namespace AbcCounting

variable {ι : Type} [Fintype ι]

private lemma select_frame {D : ℕ} (hD : 0 < D)
    {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hc : ∀ i, rad (y i) ∣ D)
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    (v : Place ℚ) :
    ∃ b, score (frac ∘ y) v (endpoints (frac ∘ y) v) + arch v (Fintype.card ι * L) +
      localRad (values (frac ∘ y)) v ≤
        score (frac ∘ y) v b + (arch v (log D) - log (v.abv (D : ℚ))) := by
  cases v with
  | inf w =>
    refine ⟨none, ?_⟩
    simp only [arch_eq (by simp [Place.IsInf] : IsArch (Place.inf w)), localRad_inf,
      at_infinity, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D), sub_self, add_zero]
    exact score_inf w (fun i => frac_pos (hy i))
      (fun i => frac_le_complement (hy i) (ho i)) hd hL h
  | fin w =>
    rw [arch_eq_zero (by simp [Place.IsInf]), arch_eq_zero (by simp [Place.IsInf]),
      add_zero, zero_sub]
    have hstep := (localRad_le (values (frac ∘ y)) w.place).trans_eq
      (Vojta.Geometry.ArithmeticJacobian.step_eq_log w)
    change ∃ b, _ + localRad _ w.place ≤ score _ w.place b + -log (w.abv (D : ℚ))
    rcases (nat_le w D).eq_or_lt with hu | hu
    · have hunit (i : Option ι) : w.abv (rad (y i) : ℚ) = 1 := by
        obtain ⟨k,hk⟩ := hc i
        rw [hk,Nat.cast_mul,map_mul] at hu
        exact (nat_le w _).antisymm
          (hu.symm.le.trans (mul_le_of_le_one_right (w.abv.nonneg _) (nat_le w k)))
      obtain ⟨b,hb⟩ := score_fin hy hd w _ hstep
        (fun h => localRad_eq_zero fun j k => (h j).trans (h k).symm)
      refine ⟨b, ?_⟩
      simpa only [bill_fin, hunit, hu, log_one, neg_zero, sum_const_zero] using hb
    · exact ⟨endpoints _ _,add_le_add le_rfl
        (hstep.trans (log_step_le w (by exact_mod_cast hD.ne') hu))⟩

omit [Fintype ι] in
lemma nonzero {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) :
    ∀ j, values (frac ∘ y) j ≠ 0 :=
  values_ne (fun i => (frac_pos (hy i)).ne') (fun i => (frac_lt (hy i)).ne) hd

/-- A common multiple of the radicals is paid for just once, regardless
of how often a given prime occurs among the samples. -/
theorem joint_loss {D : ℕ} (hD : 0 < D)
    {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hc : ∀ i, rad (y i) ∣ D)
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    {A : ℝ}
    (hbound : ∀ sel : Place ℚ → Choice ι,
      mean (fun v => ∑ j : Axis ι, lam (values (frac ∘ y)) v (index (sel v) j)) ≤
      Fintype.card (Axis ι) * projectiveHeight (values (frac ∘ y)) +
        radical (values (frac ∘ y)) + A) :
    Fintype.card ι * L ≤ log D - (∑ i, log (y i).2.2) + Fintype.card (Option ι) * log 2 + A := by
  let x := frac ∘ y
  let a := values x
  choose sel hsel using select_frame hD hy hc ho hd hL h
  have hm : HasMean (localRad a) (radical a) :=
    ⟨localRad_fin (nonzero hy hd), (radical_eq_mean a).symm⟩
  have h₁ := (ABC.hasMean_projectiveHeight (Set.finite_range a)).const_mul
    (Fintype.card (Axis ι) : ℝ)
  have h₂ := ((score_mean x).add (hasMean_arch (Fintype.card ι * L))).add hm
  have h₃ := (light_sum_lam a (fun v => index (sel v))).hasMean
  have h₄ := (hasMean_arch (P := Place ℚ) (log D)).sub (hasMean_log (D : ℚ))
  rw [sub_zero] at h₄
  have hs := (h₁.add h₂).le (h₃.add h₄) (by
    intro v
    dsimp only [a, x]
    rw [loss_eq]
    conv_rhs => rw [add_assoc]
    exact add_le_add le_rfl (hsel v))
  have hl := sum_le_sum (s := univ) (fun i _ => log_sum_le (hy i))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  dsimp only [a, x, Function.comp_apply] at hs
  have hu := hbound sel
  linarith only [hs, hu, hl]

/-- Each satellite earns the precision of the cluster. The cost is additive
in the individual logarithmic defects, including that of the centre. -/
theorem cluster_loss {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (ho : ∀ i, (y i).1 ≤ (y i).2.1)
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (frac (y none) : ℝ) - log (frac (y (some i)) : ℝ)| ≤ exp (-L) / 2)
    {A : ℝ}
    (hbound : ∀ sel : Place ℚ → Choice ι,
      mean (fun v => ∑ j : Axis ι, lam (values (frac ∘ y)) v (index (sel v) j)) ≤
      Fintype.card (Axis ι) * projectiveHeight (values (frac ∘ y)) +
        radical (values (frac ∘ y)) + A) :
    Fintype.card ι * L ≤ ∑ i, defect (y i) + Fintype.card (Option ι) * log 2 + A := by
  have hD : 0 < ∏ i, rad (y i) := prod_pos fun i _ => rad_pos _
  have hu := joint_loss hD hy (fun i => dvd_prod_of_mem _ (mem_univ i)) ho hd hL h hbound
  rw [Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (rad_pos (y i)).ne')] at hu
  simpa only [defect, sum_sub_distrib] using hu

end AbcCounting
