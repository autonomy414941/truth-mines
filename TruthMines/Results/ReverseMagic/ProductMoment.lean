module

public import TruthMines.Results.ReverseMagic.MomentDefects
public import TruthMines.Results.ReverseMagic.MomentPatch
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sparse-commutator exponential moment

The estimate is stated in terms of local compression identities, so that
it also applies to other input vectors with these identities. For a product
input, Q tests a single factor for leaving the input ray, P fixes all
the factors of one probe patch, and K may be max(d,r sqrt(k)).
The moment is written as the squared norm of the half-time evolution.
For the opposite sign replace each probe by its negative.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Moment

open NormedSpace Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]

/-- The hypotheses contain the two commutation graphs and local
vacuum data only. There is no assumption about the tilted states. -/
structure LocalData (v : E) (A P : ι → EndR E) (Q : J → EndR E)
    (N : ι → Finset ι) (S : J → Finset ι) (d r k K : ℝ) : Prop where
  unit : ‖v‖ = 1
  patch : ∀ i, Patch (A i) (P i) v
  zero : ∀ j, Q j v = 0
  bound : ∀ j, ‖Q j‖ ≤ 1
  cover : ∀ u, (∑ i, ‖u - P i u‖^2) ≤ r * ∑ j, ‖Q j u‖^2
  probes : ∀ i, ∀ j ∉ N i, Commute (A j) (A i)
  symm : ∀ i j, i ∈ N j ↔ j ∈ N i
  tests : ∀ j, ∀ i ∉ S j, Commute (A i) (Q j)
  degree : ∀ i, ((N i).card : ℝ) ≤ d
  incidence : ∀ j, ((S j).card : ℝ) ≤ r
  size : ∀ i, ((Finset.univ.filter fun j => i ∈ S j).card : ℝ) ≤ k
  hr : 0 ≤ r
  hk : 0 ≤ k
  degree_le : d ≤ K
  incidence_le : r ≤ K
  scale : r^2 * k ≤ K^2

variable {v : E} {A P : ι → EndR E} {Q : J → EndR E}
variable {N : ι → Finset ι} {S : J → Finset ι} {d r k K : ℝ}

theorem cancel_vector (H : EndR E) (w : E) (t : ℝ) :
    exp (t • (-H)) (exp (t • H) w) = w := by
  rw [← mul_apply_eq_comp, exp_cancel, one_apply_eq_self]

theorem tilted_bound (p : LocalData v A P Q N S d r k K) (t : ℝ)
    (ht : 0 ≤ t) (hsmall : K * t ≤ 1/100) :
    let H := ∑ i, A i
    let u := exp (t • H) v
    inner ℝ u (H u) - inner ℝ v (H v) * ‖u‖^2 ≤
      20 * (K*t) * ((∑ i, ‖A i v‖^2) * ‖u‖^2) := by
  let H := ∑ i, A i
  let u := exp (t • H) v
  have hu : ∀ j, flow H (Q j) t u = 0 := by
    intro j
    unfold flow u
    rw [mul_apply_eq_comp, cancel_vector, mul_apply_eq_comp, p.zero, map_zero]
  have h := defect_bound A Q N S u d r k t (fun i => (p.patch i).contract)
    p.bound p.probes p.symm p.tests p.degree p.incidence p.size p.hr p.hk ht
    ((mul_le_mul_of_nonneg_right p.degree_le ht).trans hsmall)
    ((mul_le_mul_of_nonneg_right p.incidence_le ht).trans hsmall) hu
  have hc := (p.cover u).trans (mul_le_mul_of_nonneg_left h p.hr)
  have hm := mul_le_mul_of_nonneg_right p.scale (show 0 ≤ t^2 * ∑ i, ‖A i u‖^2 by positivity)
  apply local_sum A P v u p.unit p.patch (K*t) (mul_nonneg (p.hr.trans p.incidence_le) ht) hsmall
  linarith only [hc, hm]

theorem log_deriv (H : EndR E) (w : E) (hw : ‖w‖ = 1) (t : ℝ) :
    HasDerivAt (fun s => Real.log (‖exp (s • H) w‖^2))
      (2 * inner ℝ (exp (t • H) w) (H (exp (t • H) w)) / ‖exp (t • H) w‖^2) t := by
  have hne : exp (t • H) w ≠ 0 := by
    intro h
    have h₁ := cancel_vector H w t
    rw [h, map_zero] at h₁
    rw [← h₁, norm_zero] at hw
    exact zero_ne_one hw
  have hder : HasDerivAt (fun s => exp (s • H) w) (H (exp (t • H) w)) t := by
    simpa only [map_zero, add_zero, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' H t).clm_apply (hasDerivAt_const t w)
  exact hder.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

/-- Exponential moment bound for a family of local probes. -/
theorem sparse_moment (p : LocalData v A P Q N S d r k K) (s : ℝ)
    (hs : 0 ≤ s) (hsmall : K * s ≤ 1/50) :
    Real.log (‖exp ((s/2) • ∑ i, A i) v‖^2) ≤
      s * inner ℝ v ((∑ i, A i) v) + 5 * K * s^2 * ∑ i, ‖A i v‖^2 := by
  let H := ∑ i, A i
  let μ := ∑ i, ‖A i v‖^2
  let m := inner ℝ v (H v)
  let f (t : ℝ) := Real.log (‖exp (t • H) v‖^2)
  let g (t : ℝ) := 2*m*t + 20*K*μ*t^2
  have hg (t : ℝ) : HasDerivAt g (2*m + 40*K*μ*t) t := by
    unfold g
    convert ((hasDerivAt_id' t).const_mul (2*m)).add
      (((hasDerivAt_id' t).pow 2).const_mul (20*K*μ)) using 1
    ring
  have h0 : f 0 ≤ g 0 := by simp [f, g, p.unit]
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (log_deriv H v p.unit t).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hlo (t : ℝ) (ht : t ∈ Ico 0 (s/2)) :
      2 * inner ℝ (exp (t • H) v) (H (exp (t • H) v)) / ‖exp (t • H) v‖^2 ≤
        2*m + 40*K*μ*t := by
    have hkt : K*t ≤ 1/100 := by
      linarith only [hsmall, mul_le_mul_of_nonneg_left ht.2.le (p.hr.trans p.incidence_le)]
    have hpos : 0 < ‖exp (t • H) v‖^2 := by
      apply sq_pos_of_ne_zero
      rw [norm_ne_zero_iff]
      intro he
      have h₁ := cancel_vector H v t
      rw [he, map_zero] at h₁
      have h₂ := p.unit
      rw [← h₁, norm_zero] at h₂
      exact zero_ne_one h₂
    apply (div_le_iff₀ hpos).mpr
    have h := tilted_bound p t ht.1 hkt
    unfold m μ H
    linarith only [h]
  have h := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := s/2)
    hf.continuousOn (fun t _ => (log_deriv H v p.unit t).hasDerivWithinAt)
    h0 hgc.continuousOn (fun t _ => (hg t).hasDerivWithinAt) hlo
    (x := s/2) (right_mem_Icc.mpr (by positivity))
  unfold f g m μ H at h
  linarith only [h]

end TruthMines.Results.ReverseMagic.Moment
