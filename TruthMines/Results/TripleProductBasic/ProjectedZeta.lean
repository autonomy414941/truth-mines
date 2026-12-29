/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AbsoluteTransfer
public import TruthMines.Results.TripleProductBasic.Budget

/-!
# Reassembling the interior and boundary zeta contributions
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Order-independent normalized moments strictly inside the boxes
-/

section

attribute [local instance] probability

variable {v} {x y : Base} {n : ℤ} (C : StratumValues)

private lemma scaled_ball (v : FinPlace K) (hx : n ≤ upperBound x) :
    q v ^ upperBound x * ((law v x).real (window v x 1 n) : ℂ) = q v ^ n := by
  rw [window_mass v x hx,Complex.ofReal_zpow,field_complex,← zpow_add₀ (q_ne_zero v)]
  rw [add_sub_cancel]

private lemma scaled_share (v : FinPlace K) (hx : n ≤ upperBound x) :
    q v ^ upperBound x * (share v x n : ℂ) = q v ^ n -
      (if n = lower (label x) then 0 else q v ^ (n-1)) := by
  unfold share stratum
  split
  · rw [sub_zero,scaled_ball v hx]
  · rw [measureReal_sdiff (window_mono v x 1 (show n-1 ≤ n by omega))
      (window_clopen v _ _ _).isClosed.measurableSet,Complex.ofReal_sub,mul_sub,
      scaled_ball v hx,scaled_ball v (show n-1 ≤ upperBound x by omega)]

public lemma scaled_moment (v : FinPlace K) (hi : x.integral) (hj : y.integral)
    (he : label x = label y) (hl : lower (label x) ≤ n) (hx : n ≤ upperBound x)
    (hy : n ≤ upperBound y) :
    q v ^ upperBound x * moment v (assemble v C) x n =
    q v ^ upperBound y * moment v (assemble v C) y n := by
  have hf := admissible_assemble v C
  have hp (j : ℤ) (hl : lower (label x) ≤ j) (hx : j ≤ upperBound x) (hy : j ≤ upperBound y) :
      q v ^ upperBound x * piece v (assemble v C) x j =
      q v ^ upperBound y * piece v (assemble v C) y j := by
    rw [projected_piece _ hi hl,projected_piece _ hj (by rwa [← he]),
      ← mul_assoc,← mul_assoc,scaled_share v hx,scaled_share v hy,he]
  induction n using Int.inductionOn' (b := lower (label x)) with
  | zero =>
    have ht := hp _ hl hx hy
    simpa only [piece_formula _ _ hf.support hf.regular,← he,ite_true] using ht
  | succ k hk ih =>
    have ht := hp _ hl hx hy
    simp only [piece_formula _ _ hf.support hf.regular,← he,ite_eq_right (show
      k+1 ≠ lower (label x) by omega),add_sub_cancel_right,mul_sub,
      ih hk (by omega) (by omega)] at ht
    exact sub_left_inj.mp ht
  | pred _ _ _ => omega

public lemma scaled_observation (ξ : Scale v) (hi : x.integral) (hj : y.integral)
    (he : label x = label y) (hl : lower (label x) ≤ n) (hx : n < upperBound x)
    (hy : n < upperBound y) :
    q v ^ upperBound x * observation v ξ (assemble v C) x n =
    q v ^ upperBound y * observation v ξ (assemble v C) y n := by
  have hf := admissible_assemble v C
  apply mul_left_cancel₀ (q_sub_ne v)
  rw [mul_left_comm,mul_left_comm (q v - 1) (q v ^ upperBound y),
    ← moment_step x ξ n hf.support hf.regular hf.radial,
    ← moment_step y ξ n hf.support hf.regular hf.radial,mul_sub,mul_sub,
    mul_left_comm (q v ^ upperBound x) (q v),mul_left_comm (q v ^ upperBound y) (q v),
    scaled_moment C v hi hj he hl hx.le hy.le,
    scaled_moment C v hi hj he (show lower (label x) ≤ n+1 by omega) hx hy]

end

/-!
## No loss of cancellation inside every box
-/

section

variable {v} {P : Parameters} {α : Satake} {W : Functions v} {ξ : Scale v}
  {f : Section v} {s : Label} {n : ℤ}

public lemma common_phase {ι : Type} (S : Finset ι) (F : ι → ℂ) (r : ι → ℤ)
    (he : ∀ i ∈ S, ∀ j ∈ S, q v ^ r i * F i = q v ^ r j * F j) :
    ∑ i ∈ S, ‖F i‖ = ‖∑ i ∈ S, F i‖ := by
  by_cases hs : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨j,hj⟩ := hs
  let z := q v ^ r j * F j
  let a := fun i => fieldSize v ^ (-r i)
  have h (i) (hi : i ∈ S) : F i = (a i : ℂ) * z := by
    unfold a z
    rw [Complex.ofReal_zpow,field_complex,zpow_neg,← he _ hi _ hj,
      inv_mul_cancel_left₀ (zpow_ne_zero _ (q_ne_zero v))]
  have ha (i) : 0 ≤ a i := (zpow_pos (field_pos v) _).le
  rw [sum_congr rfl (fun i hi => congrArg norm (h i hi)),sum_congr rfl h,
    ← sum_mul,← Complex.ofReal_sum,norm_mul,Complex.norm_of_nonneg (sum_nonneg fun i _ => ha i),
    sum_mul]
  exact sum_congr rfl fun i _ => by rw [norm_mul,Complex.norm_of_nonneg (ha i)]

public lemma interior_packet
    (hc : P.cone (rootQ v)) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v ξ α W) (hf : Admissible f) (hn : lower s ≤ n)
    (hint : ∀ x ∈ members s, n < upperBound x) :
    ∑ j ∈ packet s n, ‖zeta v ξ (project v f) P α W j‖ ≤
      ∑ j ∈ packet s n, ‖zeta v ξ f P α W j‖ := by
  have he : (∑ j ∈ packet s n, zeta v ξ (project v f) P α W j) =
      ∑ j ∈ packet s n, zeta v ξ f P α W j := by
    rw [zeta_packet hc hD hw _ hn,zeta_packet hc hD hw _ hn,projection_observations hf ξ s n hn]
  apply le_trans _ (norm_sum_le _ _)
  rw [← he,sum_packet,sum_packet]
  apply le_of_eq
  apply common_phase (v := v) _ _ upperBound
  intro x hx y hy
  rw [zeta_frequency hc hD hw _ hx hn,zeta_frequency hc hD hw _ hy hn,
    mul_left_comm,mul_left_comm (q v ^ upperBound y)]
  have h₁ := mem_members.mp hx
  have h₂ := mem_members.mp hy
  exact congrArg (spectrum v P W s n * ·) (scaled_observation (averageOf v f) ξ h₁.1 h₂.1
    (h₁.2.trans h₂.2.symm) (by rwa [h₁.2]) (hint x hx) (hint y hy))

end

/-!
## Absolute majorant wherever one frame is filled
-/

section

@[expose] public def geometricCost (C t : ℝ) (j : Indices) : ℝ :=
  C * ∑ a ∈ pool j.1, t ^ a.val.1.length * t ^ j.2.natAbs

variable {v} {P : Parameters} {R t C : ℝ} {α : Satake} {W : Functions v}
  {ξ : Scale v} {s : Label} {n : ℤ} {f : Section v}

public lemma admissible_basic (v : FinPlace K) (A : Weights) : Admissible (basic v A) :=
  ⟨basic_support v A,basic_smooth v A,basic_spherical v A⟩

public lemma zeta_expense (hf : Admissible f) (t : Indices) :
    ‖zeta v ξ f P α W t‖ ≤ expenseAt v f P α W t := by
  rw [zeta,expenseAt,norm_mul,orbital_free _ _ _ hf.support hf.regular hf.radial,
    fiber_free _ hf.support hf.regular hf.radial]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  exact le_of_eq (by simp only [localWave,norm_mul,oscillator,phase_norm,mul_one])

public lemma expense_contraction (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W)
    (hf : Admissible f) (hn : lower s ≤ n) :
    ∑ j ∈ packet s n, ‖zeta v ξ (project v f) P α W j‖ ≤
      ∑ j ∈ packet s n, expenseAt v f P α W j := by
  have hg : Admissible (project v f) := admissible_assemble v _
  apply (sum_le_sum (s := packet s n) fun j _ => zeta_expense hg j).trans
  rw [expense_packet hc hD hw hg hn,expense_packet hc hD hw hf hn]
  exact mul_le_mul_of_nonneg_left (contraction hf s) (norm_nonneg _)

public lemma raw_cost (A : Weights)
    (hc : P.cone (rootQ v)) (hR : 0 < R)
    (ht : 0 < t) (ht' : t < 1) (hb : Rate v P R t) (hC : 0 ≤ C)
    (he : ∀ (r : Raw) (p : ℤ) (A : Weights), r.anchor → r.point.dominant p →
      ‖weight v P α W r.point p‖ * r.expense v A ≤
        C * (P.budget v R r.point p * rootQ v ^ (-(size r.1.l : ℤ))))
    (hn : lower s ≤ n) (hw : ∃ x ∈ members s, upperBound x ≤ n)
    (j : Indices) (hj : j ∈ packet s n) :
    expenseAt v (basic v A) P α W j ≤ geometricCost C t j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  have hd := (active_frequency hx hn).2
  unfold expenseAt geometricCost
  simp only [atFrequency]
  apply (mul_le_mul_of_nonneg_left (norm_estimate v A x) (norm_nonneg _)).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro a ha
  have h := (mem_pool x a).mp ha
  subst x
  exact (he _ _ A a.property hd).trans (mul_le_mul_of_nonneg_left
    (boundary_budget hc hR ht ht' hb hn hw a.property (mem_members.mp hx).2) hC)

end

/-!
## The projected section on both convergence domains

In the interior use proportionality. At the boundary one may
discard the oscillation using the reallocated geometric majorant.
-/

section

variable {v} {P : Parameters} {α : Satake} {W : Functions v} {ξ : Scale v}
  (A : Weights) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W)
include hD hw

public theorem large_sum (hc : P.cone (rootQ v)) :
    HasSum (zeta v ξ (project v (basic v A)) P α W)
      (P.euler (rootQ v) A * ∏ i, W i 1) := by
  have hf := admissible_basic v A
  have hg : Admissible (project v (basic v A)) := admissible_assemble v _
  have hs := zeta_sum v A hc hD hw
  apply project_hasSum hc hD hw hf _ hs
  apply summable_norm_iff.mp
  obtain ⟨ρ,R,hρ,hr,hb,hx,hy,hz⟩ := hc.2.2
  obtain ⟨t,ht,ht',hb'⟩ := rate_exists hx hy hz
  obtain ⟨C,hC,he⟩ := expense_bound v hD hw hρ hr hb
  let G (j : Indices) := ‖zeta v ξ (basic v A) P α W j‖ +
    (if active j then geometricCost C t j else 0)
  have hp (j : Indices) : 0 ≤ geometricCost C t j := by
    unfold geometricCost
    exact mul_nonneg hC (sum_nonneg fun _ _ => by positivity)
  have hG : Summable G := by
    have ht₀ : Summable (geometricCost C t) := (pooled_series ht ht').mul_left C
    exact hs.summable.norm.add (ht₀.indicator active)
  have hq (j) : 0 ≤ G j := by
    refine add_nonneg (norm_nonneg _) ?_
    split
    · exact hp _
    · exact le_rfl
  have hv (j : Indices) (hj : ¬active j) : G j = 0 := by
    unfold G
    rw [zeta_support hf.support hw hj,ite_eq_right hj,norm_zero,zero_add]
  refine transfer_summable (fun _ => norm_nonneg _) hq
    (fun j hj => by rw [zeta_support hg.support hw hj,norm_zero]) hv hG ?_
  intro s n hn
  by_cases hi : ∀ x ∈ members s, n < upperBound x
  · apply (interior_packet hc hD hw hf hn hi).trans
    apply sum_le_sum
    intro j hj
    unfold G
    rw [ite_eq_left ((mem_packet hn).mp hj).1]
    exact le_add_of_nonneg_right (hp j)
  · push Not at hi
    apply (expense_contraction hc hD hw hf hn).trans
    apply sum_le_sum
    intro j hj
    unfold G
    rw [ite_eq_left ((mem_packet hn).mp hj).1]
    exact (raw_cost A hc (hρ.trans_lt hr) ht ht' hb' hC he hn hi j hj).trans
      (le_add_of_nonneg_left (norm_nonneg _))

public theorem small_absolute (hc : P.integralCone (rootQ v)) :
    absolute v (project v (basic v A)) P α W :=
  project_absolute (smaller_cone v hc) hD hw (admissible_basic v A) (basic_absolute v A hc hD hw)

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
