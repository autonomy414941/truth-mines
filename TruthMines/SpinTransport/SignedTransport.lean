import TruthMines.SpinTransport.SignedAlternative
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Superdiffusion of the signed spatial second moment of the XXX chain

Let C be the infinite-volume spin correlation in the normalized trace
state for H=½∑ σᵢ·σᵢ₊₁. At arbitrarily late dyadic times the second
moment ∑ₓ x² C(x,t) exceeds t^(3−√3) / (2^74 (log₂ t)^3). In particular
the time-dependent diffusivity defined by the second moment divided by
twice the elapsed time is unbounded. No positivity assumption on C is
needed. The expected second-moment exponent under KPZ scaling with
moment control is 4/3. Neither the scaling limit nor a lower bound for
the variance of spin crossing one cut follows here.

This is an independent proof for the model of
[Physics Open Problems 009](https://github.com/jgmcm/problems/blob/main/catalogue/problems/009_kpz_heisenberg_chain.txt).
The stronger [SU(d) scaling theorem](https://github.com/procrastinine/proofs/blob/8012e8a6ae7c40fdda97f29c06df9de8521e7b89/problems/su3-kpz/lean/Kpz/Headline/Scaling.lean)
already gives a positive asymptotic coefficient at order t^(4/3), with
a power error. At d=2 the swap is one half the Pauli dot product plus
one half the identity. This file records a shorter method for possible
reuse and makes no claim to a new transport bound.

For the bilocal spin charge and diffusion bounds see
[Prosen (2014)](https://doi.org/10.1103/PhysRevE.89.012142). For the
superdiffusion conjecture see [Ilievski et al. (2018)](https://doi.org/10.1103/PhysRevLett.121.230602)
and [Bulchandani, Gopalakrishnan and Ilievski (2021)](https://doi.org/10.1088/1742-5468/ac12c7).
The proof uses the ordered-area test developed for the positive moment
in this library, an energy iteration adapted from the work of
Alpöge–Anonymous–Claude (see `RampEnergy`), and spatial cancellation
by partial spin rotations (`LocalizedTail`).
-/

open Filter Real
noncomputable section
namespace TruthMines.SpinTransport

variable {r h j : ℕ} {u : ℝ}

private lemma budget_formula (r : ℕ) (u : ℝ) :
    allowance r u = ((2:ℝ)^r*u)^2 / (2^72 * (r:ℝ)^3) := by
  rw [allowance, gain, div_mul_eq_mul_div, div_pow, div_div]
  ring

private lemma enough : ∀ᶠ r : ℕ in atTop, (16+tailCost)*2^r ≤ allowance r 1 := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num : (1:ℝ) < 2)).const_mul ((2:ℝ)^72 * (16+tailCost))
  filter_upwards [hh.eventually (gt_mem_nhds (by simp : (2:ℝ)^72 * (16+tailCost) * 0 < 1)),
    eventually_ge_atTop 1] with r hr hp
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hp
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hr
  rw [budget_formula, mul_one, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr.le (by positivity : 0 ≤ (2:ℝ)^r)]

private lemma late_signed (hr : 100 ≤ r) (ha : (16+tailCost)*2^r ≤ allowance r 1)
    (hu : 1 ≤ u) (hs : allowance r u * 2^j < signedMoment (2^j)) : r < j := by
  by_contra! h
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  have hb : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hc := le_mul_of_one_le_right tail_nonneg
    (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)))
  have he := mul_le_mul_of_nonneg_right (ha.trans (allowance_mono hr hu))
    (by positivity : 0 ≤ (2:ℝ)^j)
  linarith only [hs, signed_ballistic (by positivity : 0 < (2:ℝ)^j), he, hc,
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)^j)]

private lemma exponent (hr : 100 ≤ r) (hs : allowance r u * 2^j < signedMoment (2^j))
    (he : (2:ℝ)^((j:ℝ)*(2-√3)) ≤ 4*((2:ℝ)^r*u)^2) :
    ((2:ℝ)^j)^(3-√3) < 2^74 * (r:ℝ)^3 * signedMoment (2^j) := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [budget_formula, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hs
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), show (j:ℝ)*(3-√3) =
    j*(2-√3) + j by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  linarith only [hs, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^j)]

/-- Balance the two alternatives. With h/r close to 2√3−3, the gains
(4r−4h)/(8r) and (2r+2h)/(10r+2h) are both close to 2−√3. -/
private lemma choose_horizon (r : ℕ) :
    ∃ h : ℕ, 2*h ≤ r ∧
      (∀ j ≤ 8*r, (2:ℝ)^((j:ℝ)*(2-√3)) ≤ 4*((2:ℝ)^r*(2^r/(2^h)^2))^2) ∧
      (∀ j ≤ 10*r+2*h, (2:ℝ)^((j:ℝ)*(2-√3)) ≤ 4*((2:ℝ)^r*2^h)^2) := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ha : 3/2 ≤ √3 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have hb : √3 ≤ 7/4 := by nlinarith
  let h := ⌊(2*√3-3)*r⌋₊
  have h₁ : (h:ℝ) ≤ (2*√3-3)*r :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg r))
  have h₂ : (2*√3-3)*r < h+1 := Nat.lt_floor_add_one _
  have hh : (2:ℝ)*h ≤ r := by
    linarith only [h₁, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg r)]
  refine ⟨h,by exact_mod_cast hh,?_,?_⟩
  · intro j hj
    have hj' : (j:ℝ) ≤ 8*r := by exact_mod_cast hj
    have he : (j:ℝ)*(2-√3) ≤ 4*r-4*h := by
      linarith only [h₁, mul_le_mul_of_nonneg_right hj' (by linarith : 0 ≤ 2-√3)]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans ?_
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2), mul_comm 4 (r:ℝ), mul_comm 4 (h:ℝ),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    field_simp
    nlinarith
  · intro j hj
    have hj' : (j:ℝ) ≤ 10*r+2*h := by exact_mod_cast hj
    have he : (j:ℝ)*(2-√3) ≤ 2+2*r+2*h := by
      linarith only [mul_le_mul_of_nonneg_right hj' (by linarith : 0 ≤ 2-√3),
        mul_le_mul_of_nonneg_left h₂.le (by linarith : 0 ≤ 2*√3-2),
        congrArg (· * (r:ℝ)) hsq, hb]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq ?_
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
      mul_comm 2 (r:ℝ), mul_comm 2 (h:ℝ),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    ring

/-- At every sufficiently large scale r, some time t=2^j in
(2^r,2^(11r)] has signed second moment above t^(3−√3)/(2^74 r³). -/
theorem signed_superdiffusion :
    ∀ᶠ r : ℕ in atTop, ∃ j : ℕ, r < j ∧ j ≤ 11*r ∧
      ((2:ℝ)^j)^(3-√3) < 2^74 * (r:ℝ)^3 * signedMoment (2^j) := by
  filter_upwards [enough, eventually_ge_atTop 100] with r ha hr
  have h₀ := le_mul_of_one_le_right (show 0 ≤ 16+tailCost by linarith [tail_nonneg])
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r))
  obtain ⟨h,hh,hs,hl⟩ := choose_horizon r
  rcases signed_alternative hr (by linarith [tail_nonneg]) (by linarith)
    hh rfl rfl with ⟨j,hj,he⟩ | ⟨j,hj,he⟩
  · have hu : (1:ℝ) ≤ 2^r / (2^h)^2 := by
      rw [one_le_div (by positivity), ← pow_mul, Nat.mul_comm h]
      exact pow_le_pow_right₀ (by norm_num) hh
    exact ⟨j,late_signed hr ha hu he,by omega,exponent hr he (hs j hj)⟩
  · exact ⟨j,late_signed hr ha (one_le_pow₀ (by norm_num)) he,by omega,exponent hr he (hl j hj)⟩

end TruthMines.SpinTransport
