module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.SharedAxis
public import Mathlib.Tactic.Module

/-!
# Joining any two positive planes by shared axes

Rotate the second orthonormal pair to make its first vector
perpendicular to the chosen initial axis. The product representing
the complex structure is exactly unchanged.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

namespace Sign

variable {W T : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup T] [Module ℝ T]
variable {p : QuadraticForm ℝ W} {A : W →ₗ[ℝ] Module.End ℝ T} {E : LinearMap.BilinForm ℝ T}

theorem choose_perp (a b : ℝ) :
    ∃ c d : ℝ, c*c + d*d = 1 ∧ c*a+d*b = 0 := by
  by_cases ha : a = 0
  · exact ⟨1,0,by norm_num,by simp [ha]⟩
  have hp : 0 < a*a+b*b := add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg _)
  let s := Real.sqrt (a*a+b*b)
  have h : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hh : s^2 = a*a+b*b := Real.sq_sqrt hp.le
  refine ⟨b/s,-a/s,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    ring

theorem pair_rotate {x y : W} (h : Square p A)
    (hx : p x = 1) (hy : p y = 1) (hxy : p.polarBilin x y = 0)
    {c d : ℝ} (hc : c*c+d*d = 1) :
    A (c • y - d • x) * A (c • x + d • y) = A y * A x := by
  apply LinearMap.ext
  intro u
  change A _ (A _ u) = A y (A x u)
  simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,h x,h y,hx,hy,h.anti hxy]
  calc
    _ = (c*c+d*d) • A y (A x u) := by module
    _ = A y (A x u) := by rw [hc,one_smul]

theorem plane_bridge {x y : W} (z : W) (h : Square p A)
    (hx : p x = 1) (hy : p y = 1) (hxy : p.polarBilin x y = 0) :
    ∃ u v : W, p u = 1 ∧ p v = 1 ∧ p.polarBilin z u = 0 ∧
      p.polarBilin u v = 0 ∧ A v * A u = A y * A x := by
  obtain ⟨c,d,hc,he⟩ := choose_perp (p.polarBilin z x) (p.polarBilin z y)
  have hyx := symm hxy
  have e (a b : ℝ) (v w : W) (hv : p v = 1) (hw : p w = 1)
      (hvw : p.polarBilin v w = 0) : p (a • v + b • w) = a*a+b*b := by
    rw [QuadraticMap.map_add p,← QuadraticMap.polarBilin_apply_apply,
      map_smul p.polarBilin,LinearMap.smul_apply,map_smul (p.polarBilin v),hvw,smul_zero,smul_zero,add_zero,
      QuadraticMap.map_smul,QuadraticMap.map_smul,hv,hw]
    simp [smul_eq_mul]
  refine ⟨c • x + d • y,c • y - d • x,?_,?_,?_,?_,pair_rotate h hx hy hxy hc⟩
  · exact (e c d x y hx hy hxy).trans hc
  · rw [sub_eq_add_neg,← neg_smul,e c (-d) y x hy hx hyx,neg_mul_neg,hc]
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he]
  · have hx' : p.polarBilin x x = 2 := by
      rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,hx,two_smul];norm_num
    have hy' : p.polarBilin y y = 2 := by
      rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_self,hy,two_smul];norm_num
    simp only [map_add,map_smul,map_sub,LinearMap.add_apply,LinearMap.smul_apply,
      hyx,hxy,hx',hy',smul_eq_mul]
    ring

theorem all_planes (h : Square p A) (hs : ∀ x, Skew E (A x)) {a b x y : W}
    (ha : p a = 1) (hb : p b = 1) (hab : p.polarBilin a b = 0)
    (hp : Definite E (A b * A a)) (hx : p x = 1) (hy : p y = 1)
    (hxy : p.polarBilin x y = 0) : Definite E (A y * A x) := by
  obtain ⟨u,v,hu,hv,hau,huv,hp'⟩ := plane_bridge a h hx hy hxy
  rw [← hp']
  have h₁ := shared h hs hb hu hab hau (swap h (symm hab) hp)
  have h₂ := shared h hs ha hv (symm hau) huv (swap h hau h₁)
  exact swap h huv h₂

end Sign

end KS

end

end TruthMines.MixedRamification
