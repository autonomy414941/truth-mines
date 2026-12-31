module

public import TruthMines.Results.MahlerPeriods.Subseries
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Recurrent columns and differentials

If a finite alphabet is read along an arbitrary infinite word, the
subseries for letters occurring only finitely often are constants
over the period field. For the other letters the differentials form
a linearly independent family. This computes the kernel explicitly.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps
open TruthMines.Core.Combinatorics.Words (along)

open Core.NumberTheory.Transcendence Filter Finset KaehlerDifferential

local notation "δ" => D Curves.periodField ℂ

variable {V : Type} [Fintype V] {q b : ℕ}

theorem sparseValue_mem_of_finite {A : Set ℕ} (hA : A.Finite) :
    sparseValue q b A ∈ Curves.periodField := by
  rw [sparseValue, tsum_eq_sum (s := hA.toFinset)]
  · apply Curves.periodField.sum_mem
    intro i hi
    rw [Set.indicator_of_mem (hA.mem_toFinset.mp hi)]
    exact Curves.periodField.pow_mem
      (Curves.periodField.inv_mem (Curves.periodField.natCast_mem b)) (q ^ i)
  · intro i hi
    exact Set.indicator_of_notMem (mt hA.mem_toFinset.mpr hi) _

private theorem finite_differential {A : Set ℕ} (hA : A.Finite) :
    δ (sparseValue q b A) = 0 :=
  (δ).map_algebraMap ⟨_, sparseValue_mem_of_finite hA⟩

private theorem eventually_iff (w : ℕ → V) (c : V → ℂ) :
    (∀ᶠ n in atTop, c (w n) = 0) ↔ ∀ v, {n | w n = v}.Infinite → c v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨m, hm, hmn⟩ := hv.exists_gt N
    exact (show w m = v from hm) ▸ hN m hmn.le
  · intro h
    have hh : ∀ᶠ n in atTop, ∀ v, w n = v → c v = 0 := by
      apply eventually_all.mpr
      intro v
      by_cases hv : {n | w n = v}.Finite
      · obtain ⟨N, hN⟩ := hv.bddAbove
        filter_upwards [eventually_gt_atTop N] with n hn he
        exact (not_le_of_gt hn (hN he)).elim
      · exact Eventually.of_forall fun _ _ => h v hv
    exact hh.mono (fun n hn => hn (w n) rfl)

omit [Fintype V] in
theorem recurrent_independent (hq : 1 < q) (hb : 1 < b) (w : ℕ → V) :
    AlgebraicIndependent Curves.periodField
      (fun v : {v : V // {n | w n = v}.Infinite} => sparseValue q b {n | w n = v.val}) := by
  refine sparseValue_algebraicIndependent hq hb (fun v => v.property) ?_
  intro i j hij
  apply Set.disjoint_left.mpr
  intro n h₁ h₂
  exact hij (Subtype.ext ((show w n = i.val from h₁).symm.trans h₂))

theorem recurrent_kernel (hq : 1 < q) (hb : 1 < b) (w : ℕ → V) (c : V → ℂ) :
    (∑ v, c v • δ (sparseValue q b {n | w n = v})) = 0 ↔
      ∀ᶠ n in atTop, c (w n) = 0 := by
  classical
  let A (v : V) := {n | w n = v}
  let T := {v : V // (A v).Infinite}
  let x (v : V) := sparseValue q b (A v)
  have he : (∑ v, c v • δ (x v)) = ∑ v : T, c v.val • δ (x v.val) := by
    let s := univ.filter (fun v => (A v).Infinite)
    have hs (v) : v ∈ s ↔ (A v).Infinite := by simp [s]
    rw [← sum_subtype s hs (fun v => c v • δ (x v))]
    refine (sum_subset (subset_univ s) ?_).symm
    intro v _ hv
    have hf : (A v).Finite := Set.not_infinite.mp (mt (hs v).mpr hv)
    rw [show δ (x v) = 0 from finite_differential hf, smul_zero]
  have hi := Fields.ai_iff_li_differential.mp (recurrent_independent hq hb w)
  rw [eventually_iff, he]
  exact ⟨fun h v hv => Fintype.linearIndependent_iff.mp hi (fun v => c v.val) h ⟨v, hv⟩,
    fun h => sum_eq_zero fun v _ => by rw [h v.val v.property, zero_smul]⟩

end TruthMines.MahlerPeriods.Gaps
