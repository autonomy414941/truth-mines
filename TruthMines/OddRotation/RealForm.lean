module

public import TruthMines.OddRotation.Synchronize

/-!
# The two real factors of a trace form
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

abbrev Slots := V × V

def negative : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -(x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3))
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem negative_apply (x y : V) :
    negative x y = -(x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := rfl

def realForm (p q : ℝ) : Slots →ₗ[ℝ] Slots →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => p * lorentz x.1 y.1 + q * negative x.2 y.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

@[simp] theorem realForm_apply (p q : ℝ) (x y : Slots) :
    realForm p q x y = p * lorentz x.1 y.1 + q * negative x.2 y.2 := rfl

theorem realForm_symm (p q : ℝ) (x y : Slots) :
    realForm p q x y = realForm p q y x := by
  simp only [realForm_apply, lorentz_apply, negative_apply]
  ring

def active : V →ₗ[ℝ] Slots := LinearMap.inl ℝ V V

theorem active_apply (v : V) : active v = (v,0) := rfl

theorem active_scale (p q : ℝ) (x y : V) :
    realForm p q (active x) (active y) = p * lorentz x y := by
  rw [realForm_apply, active_apply, active_apply]
  simp

def weight (p q : ℝ) : Slots →ₗ[ℝ] Slots where
  toFun x := (p • x.1, q • x.2)
  map_add' x y := by simp [smul_add]
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

theorem real_adjoint (p q : ℝ) (x y : Slots) :
    realForm p q ((LinearMap.id : Slots →ₗ[ℝ] Slots) x) y = realForm 1 1 x (weight p q y) := by
  simp [weight]

theorem real_eigen (p q : ℝ) (v : V) :
    weight p q ((LinearMap.id : Slots →ₗ[ℝ] Slots) (active v)) = p • active v := by
  simp [active_apply, weight]

end

end TruthMines.OddRotation
