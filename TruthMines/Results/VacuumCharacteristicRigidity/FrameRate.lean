module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Differentiating the actual null connection table -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-- First derivative of a scalar in one specified tangent direction. -/
def Rate {p : M} (v : TangentSpace I₄ p) (f : M → ℝ) (x : ℝ) : Prop :=
  MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p ∧ mvfderiv I₄ f p v = x

namespace Rate
omit [IsManifold I₄ ∞ M]

variable {p : M} {v : TangentSpace I₄ p} {f g : M → ℝ} {x y : ℝ}

theorem self (v : TangentSpace I₄ p) (hf : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) f p) :
    Rate v f (mvfderiv I₄ f p v) := ⟨hf,rfl⟩

theorem const (v : TangentSpace I₄ p) (c : ℝ) : Rate v (fun _ => c) 0 :=
  ⟨mdifferentiableAt_const, by rw [mvfderiv_const]; rfl⟩

theorem add (hf : Rate v f x) (hg : Rate v g y) :
    Rate v (fun z => f z + g z) (x + y) :=
  ⟨hf.1.add hg.1, by rw [mvfderiv_fun_add hf.1 hg.1,add_apply,hf.2,hg.2]⟩

theorem sub (hf : Rate v f x) (hg : Rate v g y) :
    Rate v (fun z => f z - g z) (x - y) :=
  ⟨hf.1.sub hg.1, by rw [mvfderiv_fun_sub hf.1 hg.1,sub_apply,hf.2,hg.2]⟩

theorem neg (hf : Rate v f x) : Rate v (fun z => -f z) (-x) :=
  ⟨hf.1.neg, by rw [mvfderiv_fun_neg,neg_apply,hf.2]⟩

theorem mul (hf : Rate v f x) (hg : Rate v g y) :
    Rate v (fun z => f z * g z) (f p*y + g p*x) :=
  ⟨hf.1.mul hg.1, by
    rw [mvfderiv_fun_mul hf.1 hg.1,add_apply,smul_apply,smul_apply,hf.2,hg.2]
    rfl⟩

theorem scale (hf : Rate v f x) (c : ℝ) : Rate v (fun z => c * f z) (c*x) := by
  simpa using (const v c).mul hf

theorem half (hf : Rate v f x) : Rate v (fun z => f z / 2) (x/2) := by
  simpa only [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹] using hf.scale 2⁻¹

theorem square (hf : Rate v f x) : Rate v (fun z => f z ^ 2) (2*f p*x) := by
  simpa only [sq,two_mul,add_mul] using hf.mul hf

theorem replace (hf : Rate v f x) (he : g =ᶠ[𝓝 p] f) : Rate v g x :=
  ⟨hf.1.congr_of_eventuallyEq he, by
    have hh : mvfderiv I₄ g p = mvfderiv I₄ f p := he.mfderiv_eq
    rw [hh,hf.2]⟩

end Rate

namespace Frame
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : M → ℝ} {p : M} (B : Frame g D r p)

theorem dir (i j k t : Fin 4) :
    Rate (B.E i p) (fun y => (B.c.map (fun f => f y)).Γ 1 j k t)
      ((B.jet i).Γ 0 j k t) := by
  obtain ⟨ha,hx,hy,hl,hh,hk,hn,hp,hq,hf,hg,h₀,h₁,h₂,h₃⟩ := B.regular
  fin_cases j <;> fin_cases k <;> fin_cases t <;>
    simp only [Spin.Γ, jet, Spin.map, rate] <;>
    first
    | exact Rate.const _ _
    | exact Rate.self _ (by assumption)
    | repeat' first
      | exact Rate.const _ _
      | exact Rate.self _ (by assumption)
      | apply Rate.half
      | apply Rate.scale
      | apply Rate.sub
      | apply Rate.neg
      | apply Rate.add

end Frame

end TruthMines.Results.VacuumCharacteristicRigidity
