module

public import TruthMines.Results.IndependentBases.GridBound
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Subexponential common divisors of independent powers

A form of the common-divisor estimate for S-units in which
independence can be read from two growth rates. The divisor may
also include factors from S, provided their rates vanish.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.NumberTheory.Transcendence.CurvePeriods
open Grid

variable [Sampling] {v w : Place ℚ} {S : Marks ℚ} {X Y G A B : ℕ → ℚ}

theorem divisor_rate (hx : X ∈ shifts ℚ) (hy : Y ∈ shifts ℚ)
    (ht : TransverseRates v w X Y)
    (hs : ∀ n, Supported S (X n)) (hs' : ∀ n, Supported S (Y n))
    (hpos : ∀ᶠ n in along, 1 ≤ (X n:ℝ) ∧ 1 ≤ (Y n:ℝ))
    (hint : ∀ᶠ n in along, ∀ p : ℕ, ∀ [Fact p.Prime],
      (primePlace p).abv (X n) ≤ 1 ∧ (primePlace p).abv (Y n) ≤ 1)
    (hg : ∀ᶠ n in along, ∀ v : Place ℚ, v ∉ S →
      v.abv (X n-1) ≤ v.abv (G n) ∧ v.abv (Y n-1) ≤ v.abv (G n))
    (hm : Moderate G) :
    ∑ z : S, rate z.val G ≤ 0 := by
  let R := ∑ z : S, rate z.val G
  let C := rate realPlace X + rate realPlace Y
  by_contra! h
  have hr : 0 < R := h
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+1)/R)
  let D := k + 1
  have hD : 0 < D := Nat.succ_pos _
  have hlarge : C+1 < D * R :=
    (div_lt_iff₀ hr).mp (hk.trans (by simp [D]))
  let P := X^D * Y^D
  have hP : P ∈ shifts ℚ :=
    (shifts ℚ).mul_mem ((shifts ℚ).pow_mem hx D) ((shifts ℚ).pow_mem hy D)
  have he : rate realPlace P = D*C := by
    unfold P C
    rw [shift_rate_mul _ ((shifts ℚ).pow_mem hx D) ((shifts ℚ).pow_mem hy D),
      shift_rate_pow _ hx,shift_rate_pow _ hy,mul_add]
  have hlt : (Fintype.card (Index D):ℝ)*R ≤ rate realPlace P + 1 := by
    apply le_of_tendsto_of_tendsto ((marked_limit S hm).const_mul _)
      ((rate_limit realPlace hP.1).add_const 1)
    filter_upwards [grid_bound hD hx hy ht hs hs' hpos hint hg,
      scale_tendsto.eventually (eventually_gt_atTop 0)] with n hn hn'
    change _ * (_ / (n:ℝ)) ≤ log (realPlace.abv (P n)) / n + 1
    rw [← mul_div_assoc,div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',one_mul]
    exact hn
  have hcard : D*D ≤ Fintype.card (Index D) := by
    rw [card,show (D+1)*(D+1) = D*D+D+D+1 by ring]
    omega
  have hcard' : (D:ℝ)*D ≤ Fintype.card (Index D) := by exact_mod_cast hcard
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  rw [he] at hlt
  linarith only [mul_le_mul_of_nonneg_right hcard' hr.le,hlt,hD',
    mul_lt_mul_of_pos_left hlarge (by positivity : 0 < (D:ℝ))]

omit [Sampling] in
private theorem out_dvd {a x g : ℚ} (ha : Supported S a)
    (hd : ∃ d : ℤ, a*(x-1) = g*d) (v : Place ℚ) (hv : v ∉ S) :
    v.abv (x-1) ≤ v.abv g := by
  obtain ⟨d,hd⟩ := hd
  have hh := congrArg v.abv hd
  rw [map_mul,map_mul,ha.out v hv,one_mul] at hh
  rw [hh]
  refine mul_le_of_le_one_right (by positivity) ?_
  have hne : v ≠ realPlace := by rintro rfl; exact hv trivial
  obtain ⟨p,hp,rfl⟩ := prime_of_not_real hne
  exact prime_int p _

theorem common_divisor (hx : X ∈ shifts ℚ) (hy : Y ∈ shifts ℚ)
    (ha : A ∈ shifts ℚ) (hb : B ∈ shifts ℚ)
    (ht : TransverseRates v w X Y)
    (hx' : ∀ᶠ n in along, ∃ x : ℕ, X n = x)
    (hy' : ∀ᶠ n in along, ∃ y : ℕ, Y n = y)
    (hd : ∀ᶠ n in along, ∃ d : ℤ, A n * (X n - 1) = G n * d)
    (he : ∀ᶠ n in along, ∃ d : ℤ, B n * (Y n - 1) = G n * d)
    (hm : Moderate G) (hg : ∀ p : ℕ, ∀ [Fact p.Prime], rate (primePlace p) G = 0) :
    rate realPlace G ≤ 0 := by
  let u (i : Bool × Bool) :=
    if i.1 then (if i.2 then X else Y) else (if i.2 then A else B)
  have hu : ∀ i, u i ∈ shifts ℚ := by
    rintro ⟨i,j⟩
    cases i <;> cases j
    · exact hb
    · exact ha
    · exact hy
    · exact hx
  obtain ⟨S,hs⟩ := common_marks hu
  have h₁ : ∀ᶠ n in along, 1 ≤ (X n:ℝ) ∧ 1 ≤ (Y n:ℝ) := by
    filter_upwards [hx',hy'] with n hn hn'
    obtain ⟨x,hx₁⟩ := hn
    obtain ⟨y,hy₁⟩ := hn'
    have hnx := hx.2.1 n
    have hny := hy.2.1 n
    rw [hx₁,hy₁,Rat.cast_natCast,Rat.cast_natCast]
    rw [hx₁,Nat.cast_ne_zero] at hnx
    rw [hy₁,Nat.cast_ne_zero] at hny
    exact ⟨by exact_mod_cast Nat.pos_of_ne_zero hnx,by exact_mod_cast Nat.pos_of_ne_zero hny⟩
  have hs' : ∑ z : S, rate z.val G ≤ 0 := by
    refine divisor_rate hx hy ht (hs (true,true)) (hs (true,false)) h₁ ?_ ?_ hm
    · filter_upwards [hx',hy'] with n hn hn' p _
      obtain ⟨x,hx₁⟩ := hn
      obtain ⟨y,hy₁⟩ := hn'
      rw [hx₁,hy₁]
      exact ⟨prime_nat _ _,prime_nat _ _⟩
    · filter_upwards [hd,he] with n hn he' v hv
      exact ⟨out_dvd (hs (false,true) n) hn _ hv,out_dvd (hs (false,false) n) he' _ hv⟩
  exact (tendsto_nhds_unique (marked_limit_of_small_primes S hm hg) (marked_limit S hm)).le.trans hs'

end TruthMines.IndependentBases
