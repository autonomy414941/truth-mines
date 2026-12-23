module

public import TruthMines.SevenMonodromy.Marked

/-!
# The four finite degenerations

At each finite cone the chosen lift is a product of orthogonal
reflections. All reflecting roots are perpendicular to the limiting
period, and to the fixed polarization in the complementary hyperbolic
plane. At infinity the full involution squares to the identity.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Marked

variable {B : Rect 20 6} {A : Sq 20} {g : Sq 6}

theorem root_action {k : ℕ} {R : Rect 20 k} (h : OrthogonalRoots k3 A R) :
    (Rᵀ * k3) * A = -(Rᵀ * k3) := by
  rw [h.action, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h.orthogonal,
    Matrix.smul_mul, Matrix.one_mul]
  simp [two_smul]

theorem perpendicular {k : ℕ} {R : Rect 20 k} (h : OrthogonalRoots k3 A R)
    {v : Fin 20 → ℂ} (he : cast A *ᵥ v = v) :
    cast (Rᵀ * k3) *ᵥ v = 0 := by
  have e := congrArg cast (root_action h)
  have neg : cast (-(Rᵀ * k3)) = - cast (Rᵀ * k3) := by
    ext i j
    simp [cast_apply]
  rw [cast_mul, neg] at e
  have hh := congrArg (fun M => M *ᵥ v) e
  change (cast (Rᵀ * k3) * cast A) *ᵥ v = (- cast (Rᵀ * k3)) *ᵥ v at hh
  rw [← mulVec_mulVec, he, neg_mulVec] at hh
  funext i
  have h' := congrFun hh i
  apply neg_eq_self.mp
  exact h'.symm

def ConeAction (B : Rect 20 6) (A : Sq 20) (ε : ℂ) : Prop :=
  ∃ x : Fin 3 → ℝ, 0 < Period.discriminant x ∧
    (∀ z : ℂ, 0 < z.im → 0 < (Period.half x z).im ∧
      Period.half x (Period.half x z) = z ∧
      deriv (Period.half x) z • (cast A *ᵥ period B z) =
        ε • period B (Period.half x z)) ∧
    ∃ z : ℂ, 0 < z.im ∧ Period.half x z = z ∧ deriv (Period.half x) z = -1 ∧
      cast A *ᵥ period B z = (-ε) • period B z

theorem cone_action (h : LiftAt B g A) {ε : ℂ} (hg : Period.Cone g ε) :
    ConeAction B A ε := by
  obtain ⟨x,hx,he,z,hz,hf,hd,ha⟩ := hg
  refine ⟨x,hx,fun w hw => ?_, z,hz,hf,hd,?_⟩
  · obtain ⟨hu,hi,hm⟩ := he w hw
    refine ⟨hu,hi,?_⟩
    rw [equivariance h, ← mulVec_smul, hm, mulVec_smul]
    rfl
  · rw [equivariance h, ha, mulVec_smul]
    rfl

/-- An actual product of root reflections at a fixed limiting period. -/
def FiniteCone (B : Rect 20 6) (A : Sq 20) : Prop :=
  ConeAction B A (-1) ∧
    ∃ (z : ℂ) (k : ℕ) (R : Rect 20 k), 0 < z.im ∧
      cast A *ᵥ period B z = period B z ∧ OrthogonalRoots k3 A R ∧
      cast (Rᵀ * k3) *ᵥ period B z = 0

theorem finite_cone (h : FiniteLift B g A) (hg : Period.Cone g (-1)) :
    FiniteCone B A := by
  have c := cone_action h.toLiftAt hg
  refine ⟨c, ?_⟩
  obtain ⟨_,_,_,z,hz,_,_,he⟩ := c
  obtain ⟨k,R,hr⟩ := h.roots
  rw [neg_neg, one_smul] at he
  exact ⟨z,k,R,hz,he,hr,perpendicular hr he⟩

end Marked

end

end TruthMines.SevenMonodromy
