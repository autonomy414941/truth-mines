module

public import TruthMines.QaryPartitions.Lift
public import TruthMines.QaryPartitions.Scales
import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Asymptotically sharp partitions and coverings of q-ary spaces
-/

public section

namespace TruthMines.HypercubePartitions.Qary

open Filter Finset

open scoped Topology

private theorem volume_bound (n r q : ℕ) (hq : 1 < q) :
    r.factorial * (∑ k ∈ range (r+1), n.choose k * (q-1)^k) ≤ ((n+r)*(q-1))^r := by
  rw [mul_pow]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_assoc,sum_mul]
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun k hk => Nat.mul_le_mul
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le r k))) ?_
  exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hk))

private theorem combine {r m d b n s t q : ℕ} (hq : 1 < q)
    (seed : (m*(d*(b-1)))^r ≤ (m+5)^r*(r.factorial*s))
    (fit : m^6*((n+r)*(q-1)) ≤ (m+1)^6*(d*(b-1)*t)) :
    m^(7*r)*(∑ k ∈ range (r+1), n.choose k*(q-1)^k) ≤ (m+5)^(7*r)*(s*t^r) := by
  have fit' := fit.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show m+1 ≤ m+5 by omega) 6))
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  calc
    _ = m^(7*r)*(r.factorial*(∑ k ∈ range (r+1), n.choose k*(q-1)^k)) := by ring
    _ ≤ m^(7*r)*((n+r)*(q-1))^r := Nat.mul_le_mul_left _ (volume_bound n r q hq)
    _ = m^r*(m^6*((n+r)*(q-1)))^r := by rw [pow_mul, ← mul_pow, ← mul_pow]; ring
    _ ≤ m^r*((m+5)^6*(d*(b-1)*t))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit' _)
    _ = ((m+5)^6)^r*t^r*(m*(d*(b-1)))^r := by simp only [mul_pow]; ring
    _ ≤ ((m+5)^6)^r*t^r*((m+5)^r*(r.factorial*s)) := Nat.mul_le_mul_left _ seed
    _ = _ := by
      rw [pow_mul, show (m+5)^7 = (m+5)^6*(m+5) by ring, mul_pow _ (m+5)]
      ring

private theorem accuracy (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ((m:ℝ)+5)^(7*r) ≤ (1+ε) * (m:ℝ)^(7*r) := by
  have ht : Tendsto (fun m : ℕ => 5/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp := ((tendsto_const_nhds (x := (1:ℝ))).add ht).pow (7*r)
  rw [add_zero, one_pow] at hp
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop 0).and
    (hp.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith)))).exists
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨m, hm, ?_⟩
  have hx : (1 + 5/(m:ℝ))^(7*r) < 1+ε := h
  rw [show (1 + 5/(m:ℝ)) = ((m:ℝ)+5)/m by field_simp, div_pow] at hx
  exact ((div_lt_iff₀ (by positivity)).mp hx).le

variable (A : Type) [Field A] [Fintype A] [DecidableEq A]

/-- Every sphere of exact radius r sees all colors, with the number of
colors asymptotic to the volume of the closed ball at fixed radius. -/
theorem all_lengths_partitions (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, ∃ color : (Fin n → A) → Fin M,
      (↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) : ℝ) ≤ (1+ε) * M ∧
      ∀ x c, ∃ y, hammingDist x y = r ∧ color y = c := by
  obtain ⟨m, hm, price⟩ := accuracy r hε
  let B := Fin (m+1) → ZMod 2
  have hb : m < Fintype.card B := by
    simp only [B,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  obtain ⟨J,G,jf,gg,gf,v,cover,seed⟩ := templates B hr hm
  obtain ⟨pick,_⟩ := mem_reachable.mp (cover 0)
  have hd : 0 < Fintype.card J :=
    hr.trans_le (by simpa using Fintype.card_le_of_injective pick pick.injective)
  have hq : 1 < Fintype.card A := Fintype.one_lt_card
  filter_upwards [fit_symbols hd hm hb hq r] with n hn
  obtain ⟨p,k,l,t,hp,hl,hpl,ht,lo,hi,room,fit⟩ := hn
  obtain ⟨color, hit⟩ := finite_partition A cover hp hl hpl ht lo hi room
  refine ⟨Fintype.card G*t^r, color, ?_, hit⟩
  have bound : (m:ℝ)^(7*r)*↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) ≤
      ((m:ℝ)+5)^(7*r)*↑(Fintype.card G*t^r : ℕ) := by
    exact_mod_cast combine hq seed fit
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^(7*r))
  exact bound.trans ((mul_le_mul_of_nonneg_right price (by positivity)).trans_eq (by ring))

/-- Sharp upper density through every sufficiently large length,
for every fixed finite field alphabet and every fixed positive radius. -/
theorem all_lengths_coverings (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Fin n → A),
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
      (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k) ≤
        (1+ε) * (Fintype.card A : ℝ)^n := by
  filter_upwards [all_lengths_partitions A r hr ε hε] with n hn
  obtain ⟨M, color, price, hit⟩ := hn
  have : Nonempty (Fin M) := ⟨color 0⟩
  have hm : 0 < (M:ℝ) := by exact_mod_cast (color 0).pos
  have pool : (Fintype.card (Fin n → A) : ℝ) ≤
      Fintype.card (Fin M) • ((Fintype.card A : ℝ)^n/M) := by
    simp [nsmul_eq_mul, mul_div_cancel₀ _ hm.ne']
  obtain ⟨z,hz⟩ := Fintype.exists_card_fiber_le_of_card_le_nsmul color pool
  refine ⟨univ.filter (fun y => color y = z), fun x => ?_, ?_⟩
  · obtain ⟨y,hy,eq⟩ := hit x z
    exact ⟨y, by simp [eq], hy.le⟩
  · apply (mul_le_mul hz price (by positivity) (by positivity)).trans
    exact le_of_eq (by field_simp)

/-- Minimum covering density over arbitrary codes on the given alphabet. -/
noncomputable def minDensity (n r : ℕ) : ℝ :=
  sInf {t | ∃ C : Finset (Fin n → A),
    (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧
    t = (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k)
      / (Fintype.card A : ℝ)^n}

private theorem sphere_bound {n r : ℕ} (C : Finset (Fin n → A))
    (h : ∀ x, ∃ y ∈ C, hammingDist x y ≤ r) :
    1 ≤ (C.card : ℝ) * ↑(∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k)
      / (Fintype.card A : ℝ)^n := by
  let T (k : ℕ) := (univ : Finset (Fin n)).powersetCard k
  let D := {a : A // a ≠ 0}
  let E := Σ k : Fin (r+1), Σ S : ↥(T k.val), ↥S.val → D
  have size : Fintype.card E = ∑ k ∈ range (r+1), n.choose k * (Fintype.card A - 1)^k := by
    unfold E
    rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range (fun k => n.choose k * (Fintype.card A-1)^k)]
    refine sum_congr rfl fun k _ => ?_
    have eq : n.choose k.val = (univ : Finset ↥(T k.val)).card := by simp [T]
    rw [Fintype.card_sigma,eq]
    apply sum_const_nat
    intro S _
    rw [Fintype.card_fun,Fintype.card_coe,(mem_powersetCard.mp S.property).2]
    simp [D]
  let f (z : C × E) (i : Fin n) : A := if hi : i ∈ z.2.2.1.val then
      z.1.val i + (z.2.2.2 ⟨i,hi⟩).val else z.1.val i
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,near⟩ := h x
    let S := univ.filter (fun i => x i ≠ y i)
    let e : ↥S → D := fun i =>
      ⟨x i.val - y i.val,sub_ne_zero.mpr (mem_filter.mp i.property).2⟩
    have mem : S ∈ T S.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
    refine ⟨(⟨y,hy⟩,⟨⟨S.card,Nat.lt_succ_of_le near⟩,⟨⟨S,mem⟩,e⟩⟩),?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [f,e,hi]
    · have eq : x i = y i := by simpa [S] using hi
      simp [f,hi,eq]
  have bound := Fintype.card_le_of_surjective f onto
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,size] at bound
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast bound

/-- At every fixed positive radius over a prime-power alphabet the minimum density tends to one
as the length tends to infinity through all natural numbers. -/
theorem tendsto_minDensity (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n => minDensity A n r) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with n
    apply ha.trans_le
    unfold minDensity
    apply le_csInf
    · exact ⟨_, univ, fun x => ⟨x, mem_univ _, by simp⟩, rfl⟩
    · rintro _ ⟨C,hC,rfl⟩
      exact sphere_bound A C hC
  · intro b hb
    filter_upwards [all_lengths_coverings A r hr ((b-1)/2) (by linarith)] with n hn
    obtain ⟨C,hC,h⟩ := hn
    unfold minDensity
    have small := (div_le_iff₀ (by positivity : 0 < (Fintype.card A : ℝ)^n)).mpr h
    refine lt_of_le_of_lt (csInf_le ?_ ⟨C, hC, rfl⟩) (small.trans_lt (by linarith))
    refine ⟨1, ?_⟩
    rintro _ ⟨D,hD,rfl⟩
    exact sphere_bound A D hD

end TruthMines.HypercubePartitions.Qary
