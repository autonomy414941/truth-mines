module
public import TruthMines.Results.VacuumCharacteristicRigidity.ObserverDerivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Three distinct weights in the observer test -/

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
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {T : PseudoRiemannianMetric.TangentField I₄ M} {A : Marking M}
  {S : Set M} {d ε : ℝ} {p : M}

/-- Squared length in the angular row. The normal part comes from
torsion, the tangential part from the sum of the two optical forms. -/
def Spin.angular (s : Spin ℝ) (u v : ℝ) : ℝ :=
  (s.p*u+s.q*v)^2 +
    ((s.a/2+s.x+s.l/2+s.h)*u+(s.y+s.k)*v)^2/4 +
    ((s.y+s.k)*u+(s.a/2-s.x+s.l/2-s.h)*v)^2/4

theorem angular_algebra (s : Spin ℝ) (u v : ℝ) :
    s.angular u v ≤ (s.torsionSq + s.square + s.l^2/2+s.shear)*(u^2+v^2) := by
  let a := s.a/2+s.x
  let b := s.a/2-s.x
  let c := s.l/2+s.h
  let e := s.l/2-s.h
  have row (x y z w : ℝ) :
      ((x+z)*u+(y+w)*v)^2/4 ≤ (x^2+y^2+z^2+w^2)*(u^2+v^2) := by
    linarith only [sq_nonneg (x*v-y*u),sq_nonneg (z*v-w*u),
      sq_nonneg (x*u+y*v-z*u-w*v),sq_nonneg (x*u+y*v),sq_nonneg (z*u+w*v)]
  have r₁ := row a s.y c s.k
  have r₂ := row s.y b s.k e
  unfold a c at r₁
  unfold b e at r₂
  unfold Spin.angular Spin.torsionSq Spin.square Spin.shear
  linarith only [r₁,r₂,sq_nonneg (s.p*v-s.q*u)]

namespace Calibrated

variable {B : Frame g D A.r p} (C : Calibrated g D T A ε p B)
  (P : NullPair g T A S) (hp : p ∈ S) (pr : 0 < A.r p)
  (hT : MDifferentiableAt I₄ (I₄).tangent (T% T) p)

include C P hp pr hT

theorem outgoing :
    g.form p (D T p (B.E 0 p)) (D T p (B.E 0 p)) = B.val.torsionSq := by
  rw [B.norm_scaled pr]
  simp [C.observer_coord P hp pr hT,Spin.observerRow,nullGram,Spin.Γ,Spin.torsionSq]

theorem incoming :
    g.form p (D T p (B.E 1 p)) (D T p (B.E 1 p)) =
      B.val.κ^2 + (B.val.p+B.val.f)^2 + (B.val.q+B.val.g)^2 := by
  rw [B.norm_scaled pr]
  simp [C.observer_coord P hp pr hT,Spin.observerRow,nullGram,Spin.Γ]
  ring

theorem screen_norm (u v : ℝ) :
    let w := u • B.E 2 p + v • B.E 3 p
    g.form p (D T p w) (D T p w) = B.val.angular u v := by
  have h (t : Fin 4) :
      B.basis.coord t (A.r p • D T p (u • B.E 2 p + v • B.E 3 p)) =
        u*B.val.observerRow 2 t + v*B.val.observerRow 3 t := by
    rw [map_add,map_smul (D T p),map_smul (D T p),smul_add,smul_comm (A.r p) u,smul_comm (A.r p) v,
      map_add,map_smul (B.basis.coord t) u,map_smul (B.basis.coord t) v,
      C.observer_coord P hp pr hT,C.observer_coord P hp pr hT]
    rfl
  dsimp only
  rw [B.norm_scaled pr]
  simp only [h]
  simp [Spin.observerRow,nullGram,Spin.Γ,Spin.angular]
  ring

end Calibrated

namespace Frame

variable {r : M → ℝ} (B : Frame g D r p)

theorem screen_coords (hp : 0 < r p) (x : TangentSpace I₄ p)
    (h₀ : g.form p (B.E 0 p) x = 0) (h₁ : g.form p (B.E 1 p) x = 0) :
    ∃ u v : ℝ, x = u • B.E 2 p + v • B.E 3 p ∧ g.form p x x = r p^2*(u^2+v^2) := by
  have h : -2 * r p ^ 2 ≠ 0 := by positivity
  rw [g.symmetric,B.null_coord₁] at h₀
  rw [g.symmetric,B.null_coord₀] at h₁
  have a := (mul_eq_zero.mp h₁).resolve_left h
  have b := (mul_eq_zero.mp h₀).resolve_left h
  refine ⟨B.basis.coord 2 x,B.basis.coord 3 x,?_,?_⟩
  · have ht : (∑ i, B.basis.coord i x • B.E i p) = x := by
      simp only [← B.basis_eq, Module.Basis.coord_apply,B.basis.sum_repr]
    simpa only [Fin.sum_univ_four,a,b,zero_smul,zero_add] using ht.symm
  · rw [B.quad,a,b]
    ring

end Frame

end TruthMines.Results.VacuumCharacteristicRigidity
