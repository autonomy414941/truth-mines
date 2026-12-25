module

public import TruthMines.Results.Saari.Newton
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# From a fixed distance matrix to uniform rotation

Each complex edge product has at most two values from the distance
matrix and is continuous. Differentiating those fixed products gives
a common velocity multiplier. Its constancy follows from conservation
of angular momentum.

## Context and method

This is a partial result on Saari's constant-inertia conjecture for the
planar Newtonian problem. The restriction concerns the span of the
**whole orbit** in ℂᴺ. It is automatic for three centered bodies and
allows, for example, two evolving regular polygons in a common plane
with independent scale and angle variables.

* D. Saari, [Reflections on the Saari conjecture](https://doi.org/10.3934/dcdss.2008.1.653).
* R. Moeckel, [The three-body theorem](https://doi.org/10.3934/dcdss.2008.1.631).
* A. Mitra and P. Cao, [Four equal masses](https://arxiv.org/abs/2612.01111).
  Their proof also compares singular terms in complex configurations.
  The span in our hypothesis is different from the dimension of their
  algebraic distance closure.
* The method takes the two-place comparison of tensors and the
  projective-line viewpoint of [OpenAI, Families 382 and 385](https://github.com/openai/math/blob/main/CONTENTS.md#family-382)
  as inspiration. In this application each measurement is a rank-one
  Hermitian tensor. We need only elementary valuation comparisons and
  prove them directly. See `LocalFrame`, `Peak` and `NoPole`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari

private lemma alternatives {x y z w : ℂ} (hx : ‖x‖ = ‖z‖) (hy : ‖y‖ = ‖w‖)
    (hd : ‖x - y‖ = ‖z - w‖) :
    x * conj y = z * conj w ∨ x * conj y = conj (z * conj w) := by
  have H (a b : ℂ) (h : ‖a‖ = ‖b‖) : sq a = sq b := by rw [sq_real,sq_real,h]
  have hs : x * conj y + conj (x * conj y) = z * conj w + conj (z * conj w) := by
    have h₁ := H _ _ hx
    have h₂ := H _ _ hy
    have h₃ := H _ _ hd
    simp only [sq,map_sub,map_mul,starRingEnd_self_apply] at h₁ h₂ h₃ ⊢
    linear_combination h₁ + h₂ - h₃
  have hm := H (x * conj y) (z * conj w) (by simp [hx,hy])
  rw [sq,sq] at hm
  rw [← sub_eq_zero,← sub_eq_zero (a := x * _) (b := conj _),← mul_eq_zero]
  linear_combination x * conj y * hs - hm

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ}
variable {s : Set ℝ} {q v a : ℝ → B → ℂ}

private lemma common_factor (h : Solution m s q v a)
    (hd : ∀ t ∈ s, ∀ r ∈ s, ∀ i j, ‖q t i - q t j‖ = ‖q r i - q r j‖)
    {t : ℝ} (ht : t ∈ s) {i j : B} (hij : i ≠ j) :
    ∃ c : ℂ, c + conj c = 0 ∧ v t = c • q t := by
  let d (k : B) (r : ℝ) := q r k - q r j
  let u (k : B) := v t k - v t j
  have hn : d i t ≠ 0 := sub_ne_zero.mpr (fun he => hij (h.regular t ht he))
  have hc : conj (d i t) ≠ 0 := by simpa using hn
  have hed (k : B) (r : ℝ) (hr : r ∈ s) :
      HasDerivAt (d k) (v r k - v r j) r :=
    (h.position r hr k).sub (h.position r hr j)
  have he (k : B) : u k * conj (d i t) + d k t * conj (u i) = 0 := by
    let F (z : ℝ) := d k z * conj (d i z)
    have hF : ContinuousOn F s := by
      intro z hz
      exact ((hed k z hz).fun_mul (deriv_conj (hed i z hz))).continuousAt.continuousWithinAt
    have hfin : (F '' s).Finite := by
      apply (Set.finite_singleton (conj (F t)) |>.insert (F t)).subset
      rintro _ ⟨z,hz,rfl⟩
      exact alternatives (hd z hz t ht k j) (hd z hz t ht i j)
        (by simpa [d,sub_sub_sub_cancel_right] using hd z hz t ht k i)
    have hu := (h.interval.isPreconnected.image F hF).isDiscrete_iff_subsingleton.mp
      hfin.isDiscrete
    exact deriv_zero (f := F) h.domain ht
      (p := F t) (fun z hz => hu ⟨z,hz,rfl⟩ ⟨t,ht,rfl⟩)
      ((hed k t ht).fun_mul (deriv_conj (hed i t ht)))
  let c := -conj (u i) / conj (d i t)
  have hv (k : B) : u k = c * d k t := by
    unfold c
    field_simp
    linear_combination he k
  have hskew : c + conj c = 0 := by
    have H := he i
    rw [hv i,map_mul] at H
    apply mul_right_cancel₀ (mul_ne_zero hn hc)
    linear_combination H
  have ht0 : ∑ k, (m k : ℂ) * v t k = 0 :=
    deriv_zero h.domain ht h.centered
      (HasDerivAt.fun_sum fun k _ => (h.position t ht k).const_mul (m k : ℂ))
  have hconst (k : B) : v t j - c * q t j = v t k - c * q t k := by
    have H := hv k
    unfold u d at H
    linear_combination -H
  have hw : (∑ k, (m k : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (sum_pos (fun k _ => h.positive k)
      ⟨i,mem_univ i⟩).ne'
  have hj : v t j - c * q t j = 0 := by
    apply mul_left_cancel₀ hw
    calc
      _ = ∑ k, ((m k : ℂ) * v t k - c * ((m k : ℂ) * q t k)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro k _
        rw [hconst k]
        ring
      _ = _ := by rw [sum_sub_distrib,← mul_sum,ht0,h.centered t ht]; ring
  exact ⟨c,hskew,funext (fun k => sub_eq_zero.mp ((hconst k).symm.trans hj))⟩

private lemma integrate {f : ℝ → ℂ} {c : ℂ} (ho : IsOpen s) (hs : Convex ℝ s)
    (hf : ∀ z ∈ s, HasDerivAt f (c * f z) z)
    {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    f t = Complex.exp (c * (↑t - ↑r)) * f r := by
  have he := const_on (f := fun z => Complex.exp (-(c * z)) * f z) ho hs (by
    intro z hz
    have hd := (((hasDerivAt_id' z).ofReal_comp.const_mul c).neg).cexp
    apply (hd.fun_mul (hf z hz)).congr_deriv
    simp
    ring) ht hr
  rw [mul_sub,sub_eq_add_neg,Complex.exp_add,mul_assoc,← he,← mul_assoc,
    ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

/-- Every solution of constant inertia whose positions span at most two
complex dimensions rotates uniformly, with no bound on the number of bodies. -/
theorem saari_planar_rank_two_proof [Nontrivial B] (h : Solution m s q v a)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
    (hrank : Module.finrank ℂ (Submodule.span ℂ (q '' s)) ≤ 2) :
    ∃ ω : ℝ, ∀ t ∈ s, ∀ r ∈ s, ∀ i,
      q t i = Complex.exp ((ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))) * q r i := by
  by_cases hs : s.Nonempty
  · obtain ⟨r,hr⟩ := hs
    obtain ⟨i,j,hij⟩ := exists_pair_ne B
    have hd (y : ℝ) (hy : y ∈ s) (z : ℝ) (hz : z ∈ s) := (h.invariants hI hrank hy hz).2
    obtain ⟨c,hc,hv⟩ := common_factor h hd hr hij
    have hz : (c.im : ℂ) * Complex.I = c := by
      have hre := congrArg Complex.re hc
      simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at hre
      simpa [show c.re = 0 by linarith] using Complex.re_add_im c
    have hall (z : ℝ) (hz' : z ∈ s) : v z = c • q z := by
      obtain ⟨b,_,hb⟩ := common_factor h hd hz' hij
      have H := (h.invariants hI hrank hz' hr).1
      rw [hb,hv,mass_scale,mass_scale,mass_self,mass_self,hI z hz' r hr] at H
      have hn : q r ≠ 0 := fun h0 => hij (h.regular r hr (by rw [h0]; rfl))
      have he := mul_right_cancel₀
        (Complex.ofReal_ne_zero.mpr (inertia_pos h.positive hn).ne') H
      rwa [← he]
    refine ⟨c.im,fun t ht y hy k => ?_⟩
    rw [hz]
    exact integrate (f := fun z => q z k) h.domain h.interval
      (fun z hzt => (h.position z hzt k).congr_deriv (congrFun (hall z hzt) k)) ht hy
  exact ⟨0,fun t ht => (hs ⟨t,ht⟩).elim⟩

end TruthMines.Results.Saari
