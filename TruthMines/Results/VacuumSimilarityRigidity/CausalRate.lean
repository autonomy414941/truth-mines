module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the observer rates in a null frame -/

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

/-! ## Combining directional rates in the closed future cone -/

section

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} {p : M}
local notation "W" => TangentSpace I₄ p
namespace Collar

theorem causal_add {t X Y : W} (ht : g.form p t t = -1)
    (hx : g.FutureCausalAt t X) (hy : g.FutureCausalAt t Y) :
    g.FutureCausalAt t (X + Y) := by
  have h := g.future_pair_nonpos (by linarith) hx hy
  constructor
  · simp only [map_add, add_apply]
    linarith [hx.1, hy.1, g.symmetric p X Y]
  · rw [map_add]
    exact add_nonpos hx.2 hy.2

theorem causal_smul {t X : W} {b : ℝ} (hb : 0 ≤ b)
    (hx : g.FutureCausalAt t X) : g.FutureCausalAt t (b • X) := by
  constructor
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hb (mul_nonpos_of_nonneg_of_nonpos hb hx.1)
  · rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hb hx.2

/-- A rest-space displacement controlled by a future time component. -/
def Budget (g : LorentzianMetric I₄ M) (t Y : W) (b : ℝ) : Prop :=
  g.FutureCausalAt t (b • t + Y) ∧ g.FutureCausalAt t (b • t - Y)

namespace Budget
variable {t X Y : TangentSpace I₄ p} {a b : ℝ}

theorem add (hx : Budget g t X a) (hy : Budget g t Y b) (ht : g.form p t t = -1) :
    Budget g t (X + Y) (a + b) := by
  unfold Budget
  rw [add_smul, add_add_add_comm, show a • t + b • t - (X + Y) =
    (a • t - X) + (b • t - Y) by abel]
  exact ⟨causal_add ht hx.1 hy.1, causal_add ht hx.2 hy.2⟩

theorem scale (hx : Budget g t X a) (hb : 0 ≤ b) : Budget g t (b • X) (b*a) := by
  unfold Budget
  rw [mul_smul, ← smul_add, ← smul_sub]
  exact ⟨causal_smul hb hx.1, causal_smul hb hx.2⟩

theorem mono (hx : Budget g t X a) (ht : g.form p t t = -1) (hab : a ≤ b) :
    Budget g t X b := by
  have hf := causal_smul (sub_nonneg.mpr hab)
    (show g.FutureCausalAt t t from ⟨by linarith, by linarith⟩)
  have hz : Budget g t 0 (b-a) := by simpa [Budget] using hf
  simpa using (hz.add hx ht)

end Budget

theorem directional (r : Region g D) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (hp : p ∈ r.domain) (X : W) :
    Budget g (r.observer p) (D r.observer p X) (speed g D r.observer X) := by
  have ht := r.unit p hp
  have hd := (r.smooth_T p).mdifferentiableAt (by simp)
  have hc' := hc p r.observer r.observer hd hd X
  have he : g.toPseudoRiemannianMetric.pairField r.observer r.observer =ᶠ[𝓝 p]
      fun _ => (-1 : ℝ) := (r.domain_open.eventually_mem hp).mono fun y hy => r.unit y hy
  have hz : mfderiv I₄ 𝓘(ℝ,ℝ) (g.toPseudoRiemannianMetric.pairField r.observer r.observer) p = 0 := by
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  rw [hz, zero_apply] at hc'
  have ho : g.form p (D r.observer p X) (r.observer p) = 0 :=
    (show ∀ x : ℝ, 0 = x + x → x = 0 by intro x hx; linarith) _ hc'
  have ho' := (g.symmetric p _ _).trans ho
  have hs : g.form p (D r.observer p X) (D r.observer p X) ≤ (speed g D r.observer X)^2 :=
    (Real.sqrt_le_iff.mp (le_refl (speed g D r.observer X))).2
  have hn : 0 ≤ speed g D r.observer X := Real.sqrt_nonneg _
  constructor <;> constructor <;>
    simp only [map_add, map_sub, add_apply, sub_apply, map_smul, smul_apply, smul_eq_mul,
      ht, ho, ho'] <;> nlinarith only [hs, hn]
end Collar

end

/-! ## Null decomposition without choosing an angular chart -/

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

theorem null_future (hp : p ∈ r.collar.side) :
    g.FutureCausalAt T L ∧ g.FutureCausalAt T R := by
  obtain ⟨hl,hr,hm,ht⟩ := r.collar.null_frame p hp
  have hrl := (g.symmetric p R L).trans hm
  constructor
  · refine ⟨hl.le, ?_⟩
    rw [ht, map_smul, smul_apply, map_add, add_apply, hl, hrl, smul_eq_mul]
    norm_num
  · refine ⟨hr.le, ?_⟩
    rw [ht, map_smul, smul_apply, map_add, add_apply, hr, hm, smul_eq_mul]
    norm_num

theorem decompose (hp : p ∈ r.collar.side) {X : W} (hx : g.FutureCausalAt T X) :
    ∃ (a d : ℝ) (Y : W), 0 ≤ a ∧ 0 ≤ d ∧ X = a • L + d • R + Y ∧
      g.form p L Y = 0 ∧ g.form p R Y = 0 ∧ g.form p Y Y ≤ 4*a*d := by
  have ht : g.form p T T < 0 := by rw [r.unit p (r.collar.inside hp)]; norm_num
  obtain ⟨fl,fr⟩ := null_future r hp
  obtain ⟨hl,hr,hm,-⟩ := r.collar.null_frame p hp
  have hrl := (g.symmetric p R L).trans hm
  let a := -g.form p R X / 2
  let d := -g.form p L X / 2
  let Y := X - (a • L + d • R)
  have eqn : X = a • L + d • R + Y := (add_sub_cancel _ _).symm
  have hy : g.form p L Y = 0 := by
    simp only [Y,map_sub,map_add,map_smul,smul_eq_mul,hl,hm,d]
    ring
  have hv : g.form p R Y = 0 := by
    simp only [Y,map_sub,map_add,map_smul,smul_eq_mul,hr,hrl,a]
    ring
  refine ⟨a,d,Y,div_nonneg (neg_nonneg.mpr (g.future_pair_nonpos ht fr hx)) (by norm_num),
    div_nonneg (neg_nonneg.mpr (g.future_pair_nonpos ht fl hx)) (by norm_num),eqn,hy,hv,?_⟩
  have hxx := hx.1
  rw [eqn] at hxx
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hl,hr,hm,hrl,hy,hv,
    g.symmetric p Y L, g.symmetric p Y R] at hxx
  linarith only [hxx]

theorem gradient_future (hp : p ∈ r.collar.side) {l n : ℝ} (hl : 1/2 ≤ l) (hn : 1/2 ≤ n) :
    g.FutureCausalAt T (l • L + n • R - T) := by
  obtain ⟨fl,fr⟩ := null_future r hp
  have he : l • L + n • R - T = (l - 1/2) • L + (n - 1/2) • R := by
    rw [(r.collar.null_frame p hp).2.2.2, sub_smul, sub_smul, smul_add]
    abel
  rw [he]
  exact causal_add (r.unit p (r.collar.inside hp))
    (causal_smul (sub_nonneg.mpr hl) fl) (causal_smul (sub_nonneg.mpr hn) fr)

/-- The two null tests and the screen test pay for an arbitrary causal
direction. No observer variation in that direction is assumed. -/
theorem combine (hc : g.toPseudoRiemannianMetric.Compatible D) (hp : p ∈ r.collar.side)
    (X : W) {v : W} (a d : ℝ) (Y : W) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (eqn : X = a • L + d • R + Y)
    (bound : r.h p * (a*speed g D r.observer L + d*speed g D r.observer R +
        speed g D r.observer Y) ≤ r.c * (-g.form p v X)) :
    Budget g T (r.h p • D r.observer p X) (r.c * (-g.form p v X)) := by
  have hu := r.collar.inside hp
  have ht := r.unit p hu
  have h := directional r hc hu
  have m := (((h L).scale ha).add ((h R).scale hd) ht).add (h Y) ht
  have e : D r.observer p X =
      a • D r.observer p L + d • D r.observer p R + D r.observer p Y := by
    rw [eqn, map_add, map_add, map_smul, map_smul]
  rw [e]
  exact (m.scale (r.h_range p hu).1.le).mono ht bound

end Collar

end

end TruthMines.Results.VacuumSimilarityRigidity
