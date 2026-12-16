module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.LinearCombination

/-!
# A polygon below the two power masses

For a fraction x of active inputs, the two masses are (1−x)^(17/16)
and x^(17/16). A segment between two certificate vertices gives a
lower approximation to both, via a single dual norm check on the
line containing the segment.

Each vertex also specifies how to split the active mass into two
amplitudes. Interpolation preserves the quadratic budget and any
lower bound on the pairing against a fixed opposite vertex.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical

def mass (x : ℝ) : ℝ := x ^ (17/16 : ℝ)

theorem mass_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ mass x := Real.rpow_nonneg h _

@[simp] theorem mass_zero : mass 0 = 0 := zero_rpow (by norm_num)

@[simp] theorem mass_one : mass 1 = 1 := one_rpow _

theorem mass_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mass (x * y) = mass x * mass y := Real.mul_rpow hx hy

private theorem young {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    17 * x ≤ 16 * (a * mass x) + (a⁻¹)^16 := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 16/17) (by norm_num : (0 : ℝ) ≤ 1/17)
    (mul_nonneg ha.le (mass_nonneg hx)) (by positivity : 0 ≤ (a⁻¹)^16) (by norm_num)
  rw [Real.mul_rpow ha.le (mass_nonneg hx), mass, ← Real.rpow_mul hx,
    ← Real.rpow_natCast_mul (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le] at h
  norm_num at h
  rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul] at h
  rw [inv_pow,mass]
  linarith

theorem support {x D C M Q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : 0 < D) (hc : 0 < C) (hm : 0 < M) (hq : 0 < Q)
    (h : M^16 * (D^16 + C^16) ≤ (D * C * Q)^16) :
    M ≤ D * (Q * mass (1-x)) + C * (Q * mass x) := by
  have he : ((D * Q / M)⁻¹)^16 + ((C * Q / M)⁻¹)^16 ≤ 1 := by
    rw [inv_div, inv_div, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    simp only [mul_pow] at h ⊢
    linear_combination Q^16 * h
  have h1 := young (sub_nonneg.mpr hx') (show 0 < D * Q / M by positivity)
  have h2 := young hx (show 0 < C * Q / M by positivity)
  have h3 : 1 ≤ D * Q / M * mass (1-x) + C * Q / M * mass x := by linarith
  field_simp at h3
  linarith

structure Point where
  c : ℝ
  r : ℝ
  u : ℝ
  v : ℝ

namespace Point

def Good (p : Point) : Prop :=
  0 ≤ p.c ∧ 0 ≤ p.r ∧ 0 ≤ p.u ∧ 0 ≤ p.v ∧ p.u^2 + p.v^2 ≤ p.r^2

def pair (p q : Point) : ℝ := p.c*q.c + p.u*q.c + p.c*q.u + p.v*q.v

theorem symm (p q : Point) : pair p q = pair q p := by unfold pair; ring

def mix (p q : Point) (t : ℝ) : Point :=
  ⟨(1-t)*p.c + t*q.c, (1-t)*p.r + t*q.r, (1-t)*p.u + t*q.u, (1-t)*p.v + t*q.v⟩

variable {p q : Point} {t : ℝ}

theorem mix_good (hp : p.Good) (hq : q.Good) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (mix p q t).Good := by
  obtain ⟨hc,hr,hu,hv,he⟩ := hp
  obtain ⟨hc',hr',hu',hv',he'⟩ := hq
  have hdot : p.u*q.u + p.v*q.v ≤ p.r*q.r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul he he' (by positivity) (by positivity),
      sq_nonneg (p.u*q.v-p.v*q.u)]
  have hs := sub_nonneg.mpr ht'
  simp only [Good, mix]
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_⟩
  linear_combination (1-t)^2 * he + t^2 * he' + (2*(1-t)*t) * hdot

theorem mix_pair {w : Point} {m : ℝ} (hp : m ≤ pair p w) (hq : m ≤ pair q w)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : m ≤ pair (mix p q t) w := by
  have hs := sub_nonneg.mpr ht'
  unfold pair at *
  simp only [mix]
  linear_combination (1-t) * hp + t * hq

/-- Adjacent vertices. The line through the two projected points
supports the entire power curve from below. -/
def Edge (p q : Point) (Q : ℝ) : Prop :=
  q.c < p.c ∧ p.r < q.r ∧
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    (q.r-p.r)*p.c + (p.c-q.c)*p.r ≤
      (q.r-p.r)*(Q * mass (1-x)) + (p.c-q.c)*(Q * mass x)

theorem Edge.interpolate {Q x : ℝ} (h : Edge p q Q) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : q.c ≤ Q * mass (1-x)) (hr : Q * mass (1-x) ≤ p.c) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (mix p q t).c ≤ Q * mass (1-x) ∧
      (mix p q t).r ≤ Q * mass x := by
  have hc := sub_pos.mpr h.1
  let t := (p.c - Q * mass (1-x)) / (p.c - q.c)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) hc.le
  have ht' : t ≤ 1 := (div_le_iff₀ hc).mpr (by linarith)
  have he : (mix p q t).c = Q * mass (1-x) := by
    simp only [mix,t]
    field_simp
    ring
  refine ⟨t,ht,ht',he.le,?_⟩
  apply le_of_mul_le_mul_left _ hc
  simp only [mix] at he ⊢
  linear_combination h.2.2 x hx hx' - (q.r-p.r) * he

end Point


end TruthMines.BMC.Perfect
