module

public import TruthMines.Results.IsingGap.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the nonconstant part of every discrete derivative uniformly
relative to the local signal. The diagonal Fourier cost absorbs the
terms in which both differences land on the eigenfunction. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

def scaledMax (f : Obs V) (w : V → ℝ) (W : Weight V) :=
  sSup (Set.range fun i => mass W (diff i f) / w i)

variable [Nonempty V] {J : Bonds V} {f : Obs V} {e : ℝ} {W : Weight V}

theorem scaledMax_attained (f : Obs V) (w : V → ℝ) (W : Weight V) :
    ∃ i, scaledMax f w W = mass W (diff i f) / w i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => mass W (diff i f) / w i) univ_nonempty
  have hh : IsGreatest (Set.range fun i => mass W (diff i f) / w i) (mass W (diff i f) / w i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi j (mem_univ _)
  exact ⟨i, hh.csSup_eq⟩

omit [Nonempty V] in
theorem scaledMax_bound (f : Obs V) {w : V → ℝ} (hw : ∀ i, 0 < w i) (W : Weight V) (i : V) :
    mass W (diff i f) ≤ scaledMax f w W * w i :=
  (div_le_iff₀ (hw i)).mp (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)

theorem scaledMax_nonneg (f : Obs V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hW : Controlled J W) : 0 ≤ scaledMax f w W := by
  obtain ⟨i, he⟩ := scaledMax_attained f w W
  rw [he]
  exact div_nonneg (mass_nonneg hW.nonneg _) (hw i).le

omit [Nonempty V] in
theorem Slow.gradient_identity (hf : Slow J f) (i : V) :
    orderPart (diff i f) + (1 - gap J) • diff i f =
    ∑ k, diff i (bias J k * diff k f) := by
  have hh := diff_generator J i f
  rw [hf.eigen, diff_scale] at hh
  rw [sub_smul, one_smul]
  exact (by abel : orderPart (diff i f) + (diff i f - gap J • diff i f) =
    orderPart (diff i f) + diff i f - gap J • diff i f).trans (by rw [hh]; abel)

theorem Slow.gradient_tail (hf : Slow J f) (hJ : Ferromagnetic J) (h : Weak J)
    (he : 0 < e) (hW : Controlled J W) (i : V) :
    tailMass W (diff i f) ≤ 1 / 12 * scaledMax f (site J f e) W * site J f e i := by
  let w := site J f e
  let K := scaledMax f w W
  have hw := hf.site_pos hJ he
  have hk : 0 ≤ K := scaledMax_nonneg f hw hW
  have hb : mass W (orderPart (diff i f) + (1 - gap J) • diff i f) ≤
      ∑ k, (1 / 10 * mass W (part k (diff i f)) + 2 * K * (strength J k i * w k)) := by
    rw [hf.gradient_identity i]
    refine (mass_sum hW.nonneg _ _).trans (sum_le_sum ?_)
    intro k _
    refine (differentiated hJ hW k i f).trans
      (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (scaledMax_bound f hw W k)
      (mul_nonneg (by norm_num) (hJ.strength_nonneg k i))).trans_eq (by unfold K w; ring)
  have hg := sub_nonneg.mpr (gap_le_one hJ)
  rw [mass_order W _ hg, sum_add_distrib, ← mul_sum, ← mul_sum] at hb
  have ha := mul_le_mul_of_nonneg_left (hf.flow hJ h he i) hk
  unfold w at hb
  change _ ≤ 1 / 12 * K * site J f e i
  unfold tailMass at *
  linarith [mul_nonneg hg (mass_nonneg hW.nonneg (diff i f)), mul_nonneg hk (hw i).le]

end TruthMines.Results.IsingGap
