module

public import TruthMines.Results.SparseSeries.Convergence

/-!
# Enumerating the moving intervals

The sample fixes the size of each multiplicative interval. Each
selected coefficient still has height sublinear in the scale, even
if the enumeration of the series is highly nonmonotone.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Classical Topology

open TruthMines.LacunarySeries (Small)

variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [Sampling]
    {d : ℕ → ℕ} {u : ℕ → I → ℕ} {c : ℕ → K} {A W : ℕ}

theorem enumerate_sum (R : Type) [AddCommMonoid R] {S : ℕ → Finset ℕ} (h : ∃ B, ∀ᶠ n in along, #(S n) ≤ B) :
    ∃ (m : ℕ) (f : ℕ → Fin m → ℕ), ∀ᶠ n in along, (∀ j, f n j ∈ S n) ∧
      ∀ z : ℕ → R, ∑ j, z (f n j) = ∑ k ∈ S n, z k := by
  obtain ⟨B,hB⟩ := h
  have he : ∃ m : Fin (B+1), ∀ᶠ n in along, #(S n) = m.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [hB] with n hn
    exact ⟨⟨_,Nat.lt_succ_of_le hn⟩,rfl⟩
  obtain ⟨m,hm⟩ := he
  have aux (n) (hn : #(S n) = m.val) : ∃ f : Fin m.val → ℕ, (∀ j, f j ∈ S n) ∧
      ∀ z : ℕ → R, ∑ j, z (f j) = ∑ k ∈ S n, z k := by
    let e := (equivFinOfCardEq hn).symm
    refine ⟨fun j => e j,fun j => (e j).property,fun z => ?_⟩
    exact (e.sum_comp fun k => z k).trans (sum_coe_sort _ _)
  choose! f hf hg using aux
  refine ⟨m.val,f,?_⟩
  filter_upwards [hm] with n hn
  exact ⟨hf _ hn, hg _ hn⟩

theorem enumerate {S : ℕ → Finset ℕ} (h : ∃ B, ∀ᶠ n in along, #(S n) ≤ B) :
    ∃ (m : ℕ) (f : ℕ → Fin m → ℕ), ∀ᶠ n in along, (∀ j, f n j ∈ S n) ∧
      ∀ z : ℕ → ℂ, ∑ j, z (f n j) = ∑ k ∈ S n, z k :=
  enumerate_sum ℂ h

theorem interval {T : ℕ → ℕ} {M : ℝ} (hd : Sparse d)
    (hw : Window (fun t => hd.pre (2^t)) (fun k => d k + 1) T M)
    (hA : 0 < A) (hW : A ≤ W) :
    ∃ (m : ℕ) (f : ℕ → Fin m → ℕ), (∀ᶠ n in along, ∀ j, A*n ≤ d (f n j) ∧ d (f n j) ≤ W*n) ∧
      ∀ᶠ n in along, ∀ z : ℕ → ℂ,
        ∑ k ∈ hd.pre (A*n), z k + ∑ j, z (f n j) = ∑ k ∈ hd.pre (W*n), z k := by
  let S n := hd.pre (W*n) \ hd.pre (A*n)
  have he {k n} (hk : k ∈ S n) : A*n ≤ d k ∧ d k < W*n :=
    ⟨le_of_not_gt fun h => (mem_sdiff.mp hk).2 (hd.mem_pre.mpr h),
      hd.mem_pre.mp (mem_sdiff.mp hk).1⟩
  obtain ⟨B,hB⟩ := hw.middle W
  have hb : ∀ᶠ n in along, #(S n) ≤ B := by
    filter_upwards [hB, hw.fits W] with n hn hf
    apply hn _ (sdiff_subset.trans (hd.mono hf))
    intro k hk
    exact ⟨(Nat.le_mul_of_pos_left _ hA).trans ((he hk).1.trans (Nat.le_succ _)), (he hk).2⟩
  obtain ⟨m,f,hf⟩ := enumerate ⟨B,hb⟩
  refine ⟨m,f,?_,?_⟩
  · filter_upwards [hf] with n hn j
    exact ⟨(he (hn.1 j)).1,(he (hn.1 j)).2.le⟩
  · filter_upwards [hf] with n hn z
    rw [add_comm,hn.2]
    exact sum_sdiff (hd.mono (Nat.mul_le_mul_right _ hW))

theorem light {f : ℕ → J → ℕ} (hc : Small d c) (hA : 0 < A)
    (h : ∀ᶠ n in along, ∀ j, A*n ≤ d (f n j) ∧ d (f n j) ≤ W*n) :
    Light (fun n j => c (f n j)) := by
  intro j
  have h₁ : ∀ᶠ n in along, n ≤ d (f n j) :=
    h.mono fun n hn => (Nat.le_mul_of_pos_left _ hA).trans (hn j).1
  have ht : Tendsto (fun n => f n j) along atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [h₁, (eventually_large d (eventually_ge_atTop k)).filter_mono along_le]
      with n hn he
    exact he _ hn
  have hg := ((show Tendsto _ _ _ from hc).comp ht).mul_const (W : ℝ)
  rw [zero_mul] at hg
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (height_nonneg _) (Nat.cast_nonneg _)) ?_ hg
  filter_upwards [h,h₁,(eventually_gt_atTop 0).filter_mono along_le] with n hn hl hn'
  have hn₀ : (0 : ℝ) < d (f n j) := Nat.cast_pos.mpr (hn'.trans_le hl)
  have hu : (d (f n j) : ℝ) / n ≤ W := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn')).mpr
    exact_mod_cast (hn j).2
  exact (div_mul_div_cancel₀ hn₀.ne').symm.le.trans (mul_le_mul_of_nonneg_left hu
    (div_nonneg (height_nonneg _) hn₀.le))

end TruthMines.SparseSeries
