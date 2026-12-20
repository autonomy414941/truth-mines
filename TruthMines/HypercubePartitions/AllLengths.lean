module

public import TruthMines.HypercubePartitions.Lift
public import TruthMines.HypercubePartitions.Scales
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Partitions into covering codes at every sufficiently large length

See Green, *100 Open Problems*, Problem 40 (last two remarks), and
Östergård, *A coloring problem in Hamming spaces*.
-/
public section

namespace TruthMines.HypercubePartitions

open Filter Finset
open scoped Topology

private theorem volume_bound (n r : ℕ) :
    r.factorial * (∑ k ∈ range (r+1), n.choose k) ≤ (n+r)^r := by
  apply le_trans _ (Nat.descFactorial_le_pow _ _)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun k _ =>
    Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le r k)))

private theorem combine {r m d n s q : ℕ}
    (seed : (m*d)^r ≤ (m+5)^r*(r.factorial*2^s))
    (fit : m^4*(n+r) ≤ (m+1)^4*(d*q)) :
    m^(5*r)*(∑ k ∈ range (r+1), n.choose k) ≤ (m+5)^(5*r)*(2^s*q^r) := by
  have fit' := fit.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show m+1 ≤ m+5 by omega) 4))
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  calc
    _ = m^(5*r)*(r.factorial*(∑ k ∈ range (r+1), n.choose k)) := by ring
    _ ≤ m^(5*r)*(n+r)^r := Nat.mul_le_mul_left _ (volume_bound n r)
    _ = m^r*(m^4*(n+r))^r := by rw [pow_mul, ← mul_pow, ← mul_pow]; ring
    _ ≤ m^r*((m+5)^4*(d*q))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit' _)
    _ = ((m+5)^4)^r*q^r*(m*d)^r := by simp only [mul_pow]; ring
    _ ≤ ((m+5)^4)^r*q^r*((m+5)^r*(r.factorial*2^s)) := Nat.mul_le_mul_left _ seed
    _ = _ := by
      rw [pow_mul, show (m+5)^5 = (m+5)^4*(m+5) by ring, mul_pow _ (m+5)]
      ring

private theorem accuracy (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ((m:ℝ)+5)^(5*r) ≤ (1+ε) * (m:ℝ)^(5*r) := by
  have ht : Tendsto (fun m : ℕ => 5/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp := ((tendsto_const_nhds (x := (1:ℝ))).add ht).pow (5*r)
  rw [add_zero, one_pow] at hp
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop 0).and
    (hp.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith)))).exists
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨m, hm, ?_⟩
  have hx : (1 + 5/(m:ℝ))^(5*r) < 1+ε := h
  rw [show (1 + 5/(m:ℝ)) = ((m:ℝ)+5)/m by field_simp, div_pow] at hx
  exact ((div_lt_iff₀ (by positivity)).mp hx).le

/-- At every sufficiently large binary length there is a coloring in which
each sphere of radius exactly `r` sees every color. The number of colors
matches even the volume bound for the closed ball up to any fixed loss. -/
theorem all_lengths_partitions (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → ZMod 2) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c := by
  obtain ⟨m, hm, price⟩ := accuracy r hε
  obtain ⟨d,s,v,cover,seed⟩ := Green40Record.RFSpread.templates hr hm
  obtain ⟨pick,_⟩ := cover 0
  have hd : 0 < d := hr.trans_le (by simpa using Fintype.card_le_of_injective pick pick.injective)
  filter_upwards [fit_blocks hd hm r] with n hn
  obtain ⟨p,k,l,q,hp,hl,hpl,hq,lo,hi,room,fit⟩ := hn
  obtain ⟨color, hit⟩ := finite_partition cover hp hl hpl hq lo hi room
  refine ⟨2^s*q^r, color, ?_, hit⟩
  have bound : (m:ℝ)^(5*r)*↑(∑ k ∈ range (r+1), n.choose k) ≤
      ((m:ℝ)+5)^(5*r)*↑(2^s*q^r : ℕ) := by
    exact_mod_cast combine seed fit
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^(5*r))
  exact bound.trans ((mul_le_mul_of_nonneg_right price (by positivity)).trans_eq (by ring))

/-- The all-length upper bound for binary covering density
at every fixed positive radius, allowing arbitrary sets of centers. -/
theorem all_lengths_coverings (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → ZMod 2),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) ≤ (1+ε) * 2^n := by
  filter_upwards [all_lengths_partitions r hr ε hε] with n hn
  obtain ⟨M, color, price, hit⟩ := hn
  have : Nonempty (Fin M) := ⟨color 0⟩
  have hm : 0 < (M:ℝ) := by exact_mod_cast (color 0).pos
  have pool : (Fintype.card (Fin n → ZMod 2) : ℝ) ≤
      Fintype.card (Fin M) • ((2:ℝ)^n/M) := by
    simp [ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne']
  obtain ⟨z,hz⟩ := Fintype.exists_card_fiber_le_of_card_le_nsmul color pool
  refine ⟨univ.filter (fun y => color y = z), fun x => ?_, ?_⟩
  · obtain ⟨y,hy,eq⟩ := hit x z
    exact ⟨y, by simp [eq], hy.le⟩
  · apply (mul_le_mul hz price (by positivity) (by positivity)).trans
    exact le_of_eq (by field_simp)

/-- Minimum covering density over arbitrary binary codes of length n. -/
noncomputable def minDensity (n r : ℕ) : ℝ :=
  sInf {t | ∃ C : Finset (Fin n → ZMod 2),
    (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
    t = (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) / 2^n}

private theorem sphere_bound {n r : ℕ} (C : Finset (Fin n → ZMod 2))
    (h : ∀ x, ∃ y ∈ C, hammingDist x y ≤ r) :
    1 ≤ (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k) / 2^n := by
  let T := (range (r+1)).biUnion fun k => powersetCard k (univ : Finset (Fin n))
  let f (z : C × T) (i : Fin n) : ZMod 2 := if i ∈ z.2.val then z.1.val i + 1 else z.1.val i
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y, hy, near⟩ := h x
    let D := univ.filter (fun i => x i ≠ y i)
    have hD : D ∈ T := mem_biUnion.mpr
      ⟨D.card, mem_range.mpr (Nat.lt_succ_of_le near), mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    refine ⟨(⟨y,hy⟩,⟨D,hD⟩), ?_⟩
    funext i
    simp only [f, D, mem_filter, mem_univ, true_and]
    have bits : ∀ a b : ZMod 2, (if a ≠ b then b + 1 else b) = a := by decide
    exact bits _ _
  have bound : 2^n ≤ C.card * (∑ k ∈ range (r+1), n.choose k) := by
    have card : T.card ≤ ∑ k ∈ range (r+1), n.choose k := by
      simpa using (card_biUnion_le (s := range (r+1))
        (t := fun k => powersetCard k (univ : Finset (Fin n))))
    exact (show 2^n ≤ C.card * T.card by
      simpa [ZMod.card] using Fintype.card_le_of_surjective f onto).trans
      (Nat.mul_le_mul_left _ card)
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast bound

/-- At every fixed positive radius the minimum density tends to one
as the length tends to infinity through all natural numbers. -/
theorem tendsto_minDensity (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n => minDensity n r) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with n
    apply ha.trans_le
    unfold minDensity
    apply le_csInf
    · exact ⟨_, univ, fun x => ⟨x, mem_univ _, by simp⟩, rfl⟩
    · rintro _ ⟨C,hC,rfl⟩
      exact sphere_bound C hC
  · intro b hb
    filter_upwards [all_lengths_coverings r hr ((b-1)/2) (by linarith)] with n hn
    obtain ⟨C,hC,h⟩ := hn
    unfold minDensity
    have small := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr h
    refine lt_of_le_of_lt (csInf_le ?_ ⟨C, hC, rfl⟩) (small.trans_lt (by linarith))
    refine ⟨1, ?_⟩
    rintro _ ⟨D,hD,rfl⟩
    exact sphere_bound D hD

end TruthMines.HypercubePartitions
