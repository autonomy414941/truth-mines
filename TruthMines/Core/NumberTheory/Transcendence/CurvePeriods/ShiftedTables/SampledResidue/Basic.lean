module

public import TruthMines.Core.NumberTheory.Transcendence.Arith.Scale.Residue
public import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
public import TruthMines.Core.NumberTheory.Transcendence.Shared.SamplingScale

/-!
# Exponential precision in a common field

The field contains the real constants as well as all sampled rational
sequences of linear logarithmic height. A strict rate bound ignores
multiplicative constants.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue

open Filter Real Topology
open scoped Classical

variable [Sampling]

open TruthMines.Core.NumberTheory.Transcendence.ExpScale (samplingScale)

abbrev Limit := samplingScale.Residue ℝ
abbrev MildSeq := samplingScale.mildAlgebra ℝ
abbrev takeSeq := samplingScale.residue ℝ

def real : ℝ →+* Limit := takeSeq.comp (algebraMap ℝ MildSeq)

instance : CharZero Limit := by
  constructor
  intro m n h
  apply Nat.cast_injective (R := ℝ)
  apply real.injective
  rwa [map_natCast,map_natCast]

theorem takeSeq_eq {x y : MildSeq} : takeSeq x = takeSeq y ↔
    ∀ c : ℝ, ∀ᶠ n in along, ‖x.val n - y.val n‖ ≤ scale c n := by
  rw [← sub_eq_zero,← map_sub,ExpScale.residue_eq_zero,samplingScale.tiny_iff]
  constructor
  · intro h c
    have ht := h (-c)
    rw [neg_neg] at ht
    exact ht
  · exact fun h c => h (-c)

def Small (r : ℝ) (x : Limit) :=
  ∃ (y : MildSeq) (c : ℝ), takeSeq y = x ∧ c < r ∧ ∀ᶠ n in along, ‖y.val n‖ ≤ scale c n

variable {x y : Limit} {r s : ℝ}

theorem Small.mono (h : Small r x) (hrs : r ≤ s) : Small s x := by
  obtain ⟨f,c,hf,hc,h⟩ := h
  exact ⟨f,c,hf,hc.trans_le hrs,h⟩

theorem Small.zero (r : ℝ) : Small r 0 :=
  ⟨0,r-1,map_zero _,by linarith,.of_forall fun n => by
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    exact (scale_pos _ _).le⟩

theorem Small.bound {f : MildSeq} (h : Small r (takeSeq f)) :
    ∀ᶠ n in along, ‖f.val n‖ ≤ scale r n := by
  obtain ⟨g,c,hg,hc,h⟩ := h
  filter_upwards [takeSeq_eq.mp hg.symm c,h,(absorb hc 2).filter_mono along_le] with n he hn ht
  rw [two_mul] at ht
  exact (norm_le_norm_sub_add _ (g.val n)).trans ((add_le_add he hn).trans ht)

theorem Small.neg (h : Small r x) : Small r (-x) := by
  obtain ⟨f,c,rfl,hc,h⟩ := h
  exact ⟨-f,c,map_neg _ _,hc,h.mono fun n hn => by
    change ‖-f.val n‖ ≤ _
    rwa [norm_neg]⟩

theorem Small.add (hx : Small r x) (hy : Small r y) : Small r (x+y) := by
  obtain ⟨f,c,rfl,hc,h⟩ := hx
  obtain ⟨g,d,rfl,hd,h'⟩ := hy
  obtain ⟨e,he,he'⟩ := exists_between (max_lt hc hd)
  refine ⟨f+g,e,map_add _ _ _,he',?_⟩
  filter_upwards [h,h',(absorb he 2).filter_mono along_le] with n hf hg h₂
  rw [two_mul] at h₂
  exact (norm_add_le (f.val n) (g.val n)).trans
    ((add_le_add (hf.trans (scale_mono (le_max_left ..) _))
      (hg.trans (scale_mono (le_max_right ..) _))).trans h₂)

theorem Small.sub (hx : Small r x) (hy : Small r y) : Small r (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Small.mul (hx : Small r x) (hy : Small s y) : Small (r+s) (x*y) := by
  obtain ⟨f,c,rfl,hc,h⟩ := hx
  obtain ⟨g,d,rfl,hd,h'⟩ := hy
  refine ⟨f*g,c+d,map_mul _ _ _,add_lt_add hc hd,?_⟩
  filter_upwards [h,h'] with n hf hg
  change ‖f.val n * g.val n‖ ≤ _
  rw [scale_add,norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (scale_pos _ _).le

theorem Small.sum {I : Type} {s : Finset I} {f : I → Limit}
    (h : ∀ i ∈ s, Small r (f i)) : Small r (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem bounded (x : Limit) : ∃ r, Small r x := by
  obtain ⟨f,rfl⟩ := samplingScale.residue_surjective ℝ x
  obtain ⟨c,-,h⟩ := samplingScale.mild_iff.mp (show samplingScale.Mild f.val from f.property)
  exact ⟨c+1,f,c,rfl,lt_add_one _,h⟩

theorem Small.vanish (h : ∀ r, Small r x) : x = 0 := by
  obtain ⟨f,rfl⟩ := samplingScale.residue_surjective ℝ x
  rw [ExpScale.residue_eq_zero,samplingScale.tiny_iff]
  exact fun c => (h (-c)).bound


/-! ## Convergence and the diagonal representative -/

variable {u t : ℕ → Limit}

def Converges (u : ℕ → Limit) (x : Limit) := ∀ r : ℝ, ∀ᶠ j in atTop, Small r (u j - x)

theorem Converges.const (x : Limit) : Converges (fun _ => x) x :=
  fun _ => .of_forall fun _ => by rw [sub_self]; exact Small.zero _

theorem Converges.add (h : Converges u x) (h' : Converges t y) :
    Converges (fun j => u j + t j) (x+y) := by
  intro r
  filter_upwards [h r,h' r] with j hj hj'
  rw [add_sub_add_comm]
  exact hj.add hj'

theorem Converges.mul (h : Converges u x) (h' : Converges t y) :
    Converges (fun j => u j * t j) (x*y) := by
  obtain ⟨a,ha⟩ := bounded x
  obtain ⟨b,hb⟩ := bounded y
  intro r
  filter_upwards [h a,h (r-b),h' (r-a)] with j hj hj' hj''
  have hu : Small a (u j) := by simpa using hj.add ha
  have ht := hu.mul hj''
  have hw := hj'.mul hb
  rw [add_sub_cancel] at ht
  rw [sub_add_cancel] at hw
  rw [show u j * t j - x * y = u j * (t j - y) + (u j - x) * y by ring]
  exact ht.add hw

theorem Converges.sum {I : Type} {s : Finset I} {f : I → ℕ → Limit} {x : I → Limit}
    (h : ∀ i ∈ s, Converges (f i) (x i)) :
    Converges (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, x i) := by
  intro r
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun i hi => h i hi r)] with j hj
  have ht := Small.sum (s := s) (f := fun i => f i j - x i) hj
  erw [Finset.sum_sub_distrib] at ht
  exact ht

theorem Converges.unique (h : Converges u x) (h' : Converges u y) : x = y := by
  apply sub_eq_zero.mp
  refine Small.vanish fun r => ?_
  obtain ⟨j,hj,hj'⟩ := ((h r).and (h' r)).exists
  simpa only [sub_sub_sub_cancel_left] using hj'.sub hj

theorem Converges.congr (h : Converges u x) (he : ∀ j, u j = t j) : Converges t x :=
  funext he ▸ h

theorem Converges.cauchy (h : Converges u x) :
    ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ k in atTop, Small r (u j - u k) := by
  intro r
  filter_upwards [h r] with j hj
  filter_upwards [h r] with k hk
  simpa only [sub_sub_sub_cancel_right] using hj.sub hk

private theorem diagonal (f : ℕ → MildSeq)
    (h : ∀ m : ℕ, ∃ g : MildSeq, ∀ i ≤ m,
      ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n) :
    ∃ g : MildSeq, ∀ i : ℕ, ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n := by
  choose t ht using h
  let P (n m : ℕ) := ∀ i ≤ m, ‖(f i).val n - (t m).val n‖ ≤ scale (-(i:ℝ)) n
  have hp (m : ℕ) : ∀ᶠ n in along, P n m := by
    exact (eventually_all_finite (Set.finite_Iic m)).mpr (fun i hi => ht m i hi)
  let k (n : ℕ) := Nat.findGreatest (P n) n
  let g (n : ℕ) := (t (k n)).val n
  have hg (i : ℕ) : ∀ᶠ n in along, ‖(f i).val n - g n‖ ≤ scale (-(i:ℝ)) n := by
    filter_upwards [hp i,(eventually_ge_atTop i).filter_mono along_le] with n hn hi
    exact Nat.findGreatest_spec hi hn i (Nat.le_findGreatest hi hn)
  have he : samplingScale.Mild (fun n => (f 0).val n - g n) :=
    ⟨0,samplingScale.big_of_eventually (by have h₀ := hg 0; rw [Nat.cast_zero,neg_zero] at h₀; exact h₀)⟩
  have hm := (show samplingScale.Mild (f 0).val from (f 0).property).sub he
  exact ⟨⟨g,hm.congr fun n => sub_sub_cancel ..⟩,hg⟩

theorem complete {u : ℕ → Limit}
    (h : ∀ r : ℝ, ∀ᶠ j in atTop, ∀ᶠ k in atTop, Small r (u j - u k)) :
    ∃ x, Converges u x := by
  choose j hj using fun i : ℕ => (h (-(i:ℝ))).exists
  choose f hf using fun i => samplingScale.residue_surjective ℝ (u (j i))
  have hs (m : ℕ) : ∃ g : MildSeq, ∀ i ≤ m,
      ∀ᶠ n in along, ‖(f i).val n - g.val n‖ ≤ scale (-(i:ℝ)) n := by
    obtain ⟨k,hk⟩ := ((eventually_all_finite (Set.finite_Iic m)).mpr
      (fun i _ => hj i)).exists
    obtain ⟨g,hg⟩ := samplingScale.residue_surjective ℝ (u k)
    refine ⟨g,fun i hi => ?_⟩
    have hu : Small (-(i:ℝ)) (takeSeq (f i - g)) := by
      rw [map_sub, hf, hg]
      exact hk i hi
    exact hu.bound
  obtain ⟨g,hg⟩ := diagonal f hs
  refine ⟨takeSeq g,fun r => ?_⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (-r)
  have hlt : -(i:ℝ) < r := neg_lt.mp hi
  have hu : Small r (u (j i) - takeSeq g) := by
    rw [← hf i,← map_sub]
    exact ⟨_,_,rfl,hlt,hg i⟩
  filter_upwards [hj i] with k hk
  simpa only [sub_sub_sub_cancel_left] using hu.sub (hk.mono hlt.le)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
