module

public import TruthMines.Results.BetaDistance.Sampling
public import TruthMines.Results.SparseSeries.Interval
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Accuracy

/-!
# Exact correction of a compressed word

Work in local coordinates relative to the starting position An.
On a fixed multiple of the scale there are only boundedly many
discrepancies. Each contributes a fixed scalar times one power
shift of the constant column.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Filter Real Finset
open scoped Classical Topology

open TruthMines.Core.Combinatorics.Words

variable {K T : Type} [Field K] [NumberField K] [Sampling] {α : K}
  {d : ℕ → ℤ} {A N : ℕ} {i : ℕ → ℕ} {x : T → ℕ → K}

private def offsets (H : Comparison d) (A : ℕ) (i : ℕ → ℕ) (n : ℕ) :=
  (range (i n)).filter fun k => d (A*n+k) ≠ H.w n (A*n+k)

private theorem few (H : Comparison d) (hA : 0 < A) (hi : ∀ᶠ n in along, i n ≤ N*n) :
    ∃ B, ∀ᶠ n in along, #(offsets H A i n) ≤ B := by
  let j := A+N
  have hj : A+N ≤ 2^j := Nat.lt_two_pow_self.le
  refine ⟨H.R*j,?_⟩
  filter_upwards [hi,H.count j] with n hn hc
  apply le_trans _ hc
  refine card_le_card_of_injOn (A*n+·) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro k hk
  obtain ⟨hk,he⟩ := mem_filter.mp hk
  have hl := Nat.le_mul_of_pos_left n hA
  have hu := Nat.mul_le_mul_right n hj
  rw [add_mul] at hu
  change A*n+k ∈ differences d (H.w n) n (2^j*n)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by have := mem_range.mp hk; omega⟩,he⟩

private theorem correct (H : Comparison d) (hd : (Set.range d).Finite)
    (ha : α ≠ 0) (f : ℤ → K) (hA : 0 < A) (hi : ∀ᶠ n in along, i n ≤ N*n)
    (hx : ∃ t, x t = 1) :
    ∃ q ∈ shiftedBy (powers α) x, ∀ᶠ n in along,
      chunk α f d (A*n) (i n) - chunk α f (H.w n) (A*n) (i n) = q n := by
  obtain ⟨m,k,hk⟩ := SparseSeries.enumerate_sum K (few H hA hi)
  obtain ⟨t,ht⟩ := hx
  let U := Set.range d
  let : Fintype U := hd.fintype
  let pair (n : ℕ) (j : Fin m) : U × U :=
    (⟨d (A*n+k n j),Set.mem_range_self _⟩,⟨H.w n (A*n+k n j),H.letters _ _⟩)
  obtain ⟨b,hb⟩ : ∃ b, ∀ᶠ n in along, pair n = b :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun n => ⟨pair n,rfl⟩)
  let c (j : Fin m) := f (b j).1.val - f (b j).2.val
  let S := shiftedBy (powers α) x
  refine ⟨∑ j, c j • (fun n => α ^ k n j),S.sum_mem fun j _ => S.smul_mem _ ?_,?_⟩
  · have h : ∀ᶠ n in along, k n j ≤ N*n := by
      filter_upwards [hi,hk] with n hn hk
      exact (mem_range.mp (mem_filter.mp (hk.1 j)).1).le.trans hn
    have hm := mem_shiftedBy x t (mem_powers ha h)
    rwa [ht,one_mul] at hm
  filter_upwards [hk,hb] with n hn hb
  let z (r : ℕ) := α^r * f (d (A*n+r)) - α^r * f (H.w n (A*n+r))
  have he : ∑ r ∈ offsets H A i n, z r = ∑ r ∈ range (i n), z r := by
    refine sum_filter_of_ne fun r _ h e => h ?_
    unfold z
    rw [e,sub_self]
  unfold chunk
  rw [← sum_sub_distrib,← he,← hn.2,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,c,← hb,pair,z,mul_comm _ (α ^ k n j),mul_sub]

omit [Sampling] in
private theorem words_suffix {w : ℕ → ℤ} (hw : (Set.range w).Finite) (a m : ℕ) :
    words (fun k => w (a+k)) m ≤ words w m := by
  refine Set.ncard_le_ncard ?_ (finite_blocks hw m)
  rintro _ ⟨i,rfl⟩
  exact ⟨a+i,funext fun j => by simp only [block, Nat.add_assoc]⟩

theorem Comparison.tail (H : Comparison d) (hd : (Set.range d).Finite)
    (ha : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1) (f : ℤ → K)
    (hA : 0 < A) : HasPrefixes α f d A := by
  let e (n k : ℕ) := H.w n (A*n+k)
  have he : ∀ᶠ n in along, words (e n) (4*n) ≤ H.B*n := by
    filter_upwards [H.bound] with n hn
    exact (words_suffix (hd.subset (Set.range_subset_iff.mpr (H.letters n))) _ _).trans hn
  obtain ⟨T,ht,x,hx,h₁,h⟩ :=
    varying_prefixes (e := e) ha hα f hd (fun _ _ => H.letters _ _) he
  refine ⟨T,ht,x,hx,h₁,fun L => ?_⟩
  obtain ⟨p,hp,i,hi⟩ := h L
  obtain ⟨q,hq,hc⟩ := correct H hd ha f hA (hi.mono fun _ h => h.2.1) h₁
  refine ⟨p+q,Submodule.add_mem _ hp hq,L*(H.B+2),i,?_⟩
  filter_upwards [hi,hc] with n hn hc
  refine ⟨hn.1,hn.2.1,?_⟩
  rw [Pi.add_apply,hn.2.2,← hc,add_comm]
  simp only [chunk,e,zero_add,sub_add_cancel]

end TruthMines.BetaDistance
