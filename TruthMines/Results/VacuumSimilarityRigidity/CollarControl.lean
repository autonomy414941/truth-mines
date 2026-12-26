module

public import TruthMines.Results.VacuumSimilarityRigidity.CausalRate
public import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence
public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Directional observer control in an affine null collar -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-! ## Gradients of the two affine null weights -/

section

namespace Collar

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} {p : M}
local notation "W" => TangentSpace I₄ p
variable (r : Region g D)
local notation "A" => Real.sqrt (-r.collar.u p)
local notation "B" => Real.sqrt (-r.collar.w p)
local notation "L" => r.collar.L p
local notation "R" => r.collar.R p
local notation "T" => r.observer p
local notation "F" => r.collar.F p

omit [IsManifold I₄ ∞ M] in
private theorem root_rate {u : M → ℝ} (hu : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) u p)
    (h : u p < 0) (X : W) :
    MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (Real.sqrt ∘ (-u)) p ∧
    mvfderiv I₄ (Real.sqrt ∘ (-u)) p X =
      -(mvfderiv I₄ u p X) * (1 / (2 * Real.sqrt (-(u p)))) := by
  have dr := Real.hasDerivAt_sqrt (neg_ne_zero.mpr h.ne)
  have hr : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.sqrt ((-u) p) :=
    dr.differentiableAt.mdifferentiableAt
  refine ⟨hr.comp p hu.neg, ?_⟩
  rw [mvfderiv_comp_apply p hr hu.neg]
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.sqrt (-u p) (mvfderiv I₄ (-u) p X) = _
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ Real.sqrt (-u p) (mvfderiv I₄ (-u) p X) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, dr.deriv, mvfderiv_neg, neg_apply]

/-- In the affine gauge the L-component is singular at the face.
No estimate of this boost enters the rate condition. -/
theorem height_rate (hp : p ∈ r.collar.side) (X : W) :
    mvfderiv I₄ r.h p X =
      g.form p ((1/(4*B)) • L + (1/(4*A) + F/(4*B)) • R) X := by
  obtain ⟨huw,hw,-⟩ := r.collar.scales p hp
  obtain ⟨hu,du⟩ := root_rate (r.collar.diff_u p hp) (huw.trans_lt hw) X
  obtain ⟨hv,dw⟩ := root_rate (r.collar.diff_w p hp) hw X
  have he : r.h =ᶠ[𝓝 p] (Real.sqrt ∘ (-r.collar.u)) + (Real.sqrt ∘ (-r.collar.w)) :=
    (r.collar.side_open.eventually_mem hp).mono fun y hy => r.collar.height y hy
  rw [same_deriv he, mvfderiv_add hu hv, add_apply, du, dw, r.collar.du p hp, r.collar.dw p hp]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  ring

theorem level_rate (hp : p ∈ r.collar.side) (X : W) :
    mvfderiv I₄ r.s p X =
      g.form p ((-r.collar.u p/2) • L + ((-r.collar.w p + -r.collar.u p * F)/2) • R) X := by
  have he : r.s =ᶠ[𝓝 p] r.collar.u * r.collar.w :=
    (r.collar.side_open.eventually_mem hp).mono fun y hy => r.collar.level y hy
  rw [same_deriv he, mvfderiv_mul (r.collar.diff_u p hp) (r.collar.diff_w p hp)]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, r.collar.du p hp, r.collar.dw p hp]
  ring

end Collar

end

/-! ## The incoming layer and the weighted causal rate -/

section

namespace Collar

/-- Write A = √(-u) and B = √(-w). Estimate the coefficients of ∇s
and ∇h in the null frame. The relative bound on F is essential here. -/
theorem weights {A B F c : ℝ} (hB : 0 < B) (hr : B ≤ A) (ha : A ≤ 1/4)
    (hc : 12*c < 1) (hf : |F| ≤ c/16 * (B/A)^2) :
    0 ≤ B^2 + A^2 * F ∧ 1/2 ≤ 1/(4*B) ∧
    1/2 ≤ 1/(8*A) ∧ 1/(8*A) ≤ 1/(4*A) + F/(4*B) := by
  have hA := hB.trans_le hr
  have hn : -(1/2 * (B/A)^2) ≤ F := by
    have := mul_le_mul_of_nonneg_right (show c/16 ≤ 1/2 by linarith) (sq_nonneg (B/A))
    linarith [neg_le_abs F]
  have ht : -(1/2 * B^2) ≤ F * A^2 := by
    rw [div_pow, ← mul_div_assoc, ← neg_div] at hn
    exact (div_le_iff₀ (by positivity : 0 < A^2)).mp hn
  refine ⟨by nlinarith only [ht, sq_nonneg B], ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 4 * B)).mpr
    linarith
  · apply (le_div_iff₀ (by positivity : 0 < 8 * A)).mpr
    linarith
  have hw : -B/2 ≤ F * A := by
    apply le_of_mul_le_mul_right _ hA
    nlinarith only [ht, mul_le_mul_of_nonneg_left hr hB.le]
  field_simp
  linarith only [hw]

/-- Control the angular part by the two oriented null components,
including directions tangent to a cone generator. -/
theorem angular {a d q e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hq : 0 < q)
    (he : e ≤ 4*a*d) :
    Real.sqrt e ≤ Real.sqrt q * (a + d/q) := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt hq.le]
  have h : 4*a*d ≤ q * (a + d/q)^2 := by
    field_simp
    nlinarith only [sq_nonneg (a*q - d)]
  exact he.trans h

private theorem sum_rates {a d k l n e r c : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hk : 0 < k)
    (hl : r*l ≤ c/16) (hn : r*k*n ≤ c/16)
    (he : r * Real.sqrt k * e ≤ c/16 * (Real.sqrt k * (a + d/k))) :
    r * (a*l + d*n + e) ≤ c/8 * (a + d/k) := by
  have hr : r * e ≤ c/16 * (a + d/k) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hk)
    linarith only [he]
  have hl' := mul_le_mul_of_nonneg_left hl ha
  have hn' : r * (d*n) ≤ c/16 * (d/k) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hk).mpr
    linarith only [mul_le_mul_of_nonneg_left hn hd]
  linarith only [hl',hn',hr]

/-- Here the null rates are l, n and the actual angular displacement
has squared length z. The coefficient b is the R-component of ∇h. -/
theorem absorb {a d b A B l n e z c : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hB : 0 < B) (hr : B ≤ A) (hc : 0 ≤ c)
    (hb : 1/(8*A) ≤ b) (hz : z ≤ 4*a*d) (hl : A^2 * l ≤ c/16)
    (hn : A^2 * (B/A) * n ≤ c/16)
    (he : A^2 * Real.sqrt (B/A) * e ≤ c/16 * Real.sqrt z) :
    (A+B) * (a*l + d*n + e) ≤ c * (b * (2*a) + 1/(4*B) * (2*d)) := by
  have hA := hB.trans_le hr
  have hk := div_pos hB hA
  have h := sum_rates ha hd hk hl hn
    (he.trans (mul_le_mul_of_nonneg_left (angular ha hd hk hz) (by positivity)))
  have hj : a*l + d*n + e ≤ c/8 * (a + d/(B/A)) / A^2 :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h)
  calc
    _ ≤ (A+A) * (c/8 * (a + d/(B/A)) / A^2) :=
      (mul_le_mul_of_nonneg_left hj (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = c * (1/(8*A) * (2*a) + 1/(8*B) * (2*d)) := by field_simp; ring
    _ ≤ _ := by
      have h' : 1/(8*B) ≤ 1/(4*B) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hb (by positivity))
        (mul_le_mul_of_nonneg_right h' (by positivity))) hc

end Collar

end

/-! ## Observer control through the incoming characteristic layer -/

section

namespace Collar

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} {p : M}
local notation "W" => TangentSpace I₄ p
variable (r : Region g D)
local notation "A" => Real.sqrt (-r.collar.u p)
local notation "B" => Real.sqrt (-r.collar.w p)
local notation "L" => r.collar.L p
local notation "R" => r.collar.R p
local notation "T" => r.observer p
local notation "F" => r.collar.F p

/-- The power of q in each directional estimate comes from the exact
null decomposition. The argument is pointwise on the entire collar. -/
theorem slow (hc : g.toPseudoRiemannianMetric.Compatible D) (hp : p ∈ r.collar.side)
    (hb : 1/(8*A) ≤ 1/(4*A) + F/(4*B)) :
    SlowVariation g D r.observer (r.h p) r.c
      ((1/(4*B)) • L + (1/(4*A) + F/(4*B)) • R) := by
  intro X hx
  obtain ⟨a,d,Y,ha,hd,eqn,hy,hv,hz⟩ := decompose r hp hx
  apply combine r hc hp X a d Y ha hd eqn
  obtain ⟨huw,hw,-⟩ := r.collar.scales p hp
  have hu := neg_pos.mpr (huw.trans_lt hw)
  have hw' := neg_pos.mpr hw
  have hrl : g.form p R L = -2 :=
    (g.symmetric p R L).trans (r.collar.null_frame p hp).2.2.1
  obtain ⟨hl,hr,hm,-⟩ := r.collar.null_frame p hp
  have hLX : g.form p L X = -(2*d) := by
    rw [eqn]
    simp only [map_add,map_smul,smul_eq_mul,hl,hm,hy]
    ring
  have hRX : g.form p R X = -(2*a) := by
    rw [eqn]
    simp only [map_add,map_smul,smul_eq_mul,hr,hrl,hv]
    ring
  have hform (m n : ℝ) : -g.form p (m • L + n • R) X = n*(2*a) + m*(2*d) := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,hLX,hRX]
    ring
  rw [hform, r.collar.height p hp]
  obtain ⟨-,h1,h2,he⟩ := r.collar.bounds p hp
  have he' := he Y hy hv
  rw [Real.sqrt_div hw'.le] at h2 he'
  apply absorb ha hd (Real.sqrt_pos.mpr hw') (Real.sqrt_le_sqrt (neg_le_neg huw))
    r.rate.1 hb hz
  · rwa [Real.sq_sqrt hu.le]
  · rwa [Real.sq_sqrt hu.le]
  · rwa [Real.sq_sqrt hu.le]

end Collar

open Collar

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} {p : M}
local notation "W" => TangentSpace I₄ p

/-- Use the direct test on the core. On the collar derive the two
gradient signs and directional inequality from the affine optical data. -/
theorem Region.control (r : Region g D) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (p : M) (hp : p ∈ r.domain) :
    ∃ v w : TangentSpace I₄ p,
    (∀ X, mvfderiv I₄ r.h p X = g.form p v X) ∧
    (∀ X, mvfderiv I₄ r.s p X = g.form p w X) ∧
    g.FutureCausalAt (r.observer p) (v - r.observer p) ∧
    g.FutureCausalAt (r.observer p) w ∧ SlowVariation g D r.observer (r.h p) r.c v := by
  by_cases hh : p ∈ r.collar.side
  · obtain ⟨huw,hw,hs⟩ := r.collar.scales p hh
    have hu := neg_pos.mpr (huw.trans_lt hw)
    have hw' := neg_pos.mpr hw
    have ha : Real.sqrt (-r.collar.u p) ≤ 1/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hf := (r.collar.bounds p hh).1
    rw [← Real.sq_sqrt (div_nonneg hw'.le hu.le), Real.sqrt_div hw'.le] at hf
    obtain ⟨hf',hl,hn,hb⟩ := weights (Real.sqrt_pos.mpr hw')
      (Real.sqrt_le_sqrt (neg_le_neg huw)) ha r.rate.2 hf
    rw [Real.sq_sqrt hw'.le, Real.sq_sqrt hu.le] at hf'
    refine ⟨_,_,height_rate r hh, level_rate r hh, gradient_future r hh hl (hn.trans hb),
      ?_, slow r hc hh hb⟩
    obtain ⟨fl,fr⟩ := null_future r hh
    exact causal_add (r.unit p hp) (causal_smul (half_pos hu).le fl)
      (causal_smul (div_nonneg hf' (by norm_num)) fr)
  exact r.core p hp hh

end

end TruthMines.Results.VacuumSimilarityRigidity
