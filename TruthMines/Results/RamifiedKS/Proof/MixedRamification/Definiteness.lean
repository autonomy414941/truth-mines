module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.RationalPairing

/-!
# Definiteness and anticommuting generators

To transport a positive pairing we keep track of a rational sign.
This avoids any analytic connectedness assumption.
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

def Square (p : QuadraticForm ℝ W) (A : W →ₗ[ℝ] Module.End ℝ T) :=
  ∀ x u, A x (A x u) = p x • u

def Skew (E : LinearMap.BilinForm ℝ T) (L : Module.End ℝ T) :=
  ∀ u v, E (L u) v = -(E u (L v))

def Definite (E : LinearMap.BilinForm ℝ T) (L : Module.End ℝ T) :=
  ∃ c : ℚ, ∀ u, u ≠ 0 → 0 < (c : ℝ) * E u (L u)

theorem Definite.neg {L : Module.End ℝ T} (h : Definite E L) : Definite E (-L) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨-c,fun u hu => by simpa using hc u hu⟩

theorem Definite.scale {L M : Module.End ℝ T} (h : Definite E L)
    (S : Module.End ℝ T) {c : ℝ} (hc : c ≠ 0) (hs : ∀ u, u ≠ 0 → S u ≠ 0)
    (he : ∀ u, E (S u) (L (S u)) = c * E u (M u)) : Definite E M := by
  obtain ⟨a,ha⟩ := h
  have h' (u : T) (hu : u ≠ 0) : 0 < c * ((a : ℝ) * E u (M u)) := by
    rw [mul_left_comm,← he]
    exact ha _ (hs u hu)
  rcases hc.lt_or_gt with hn|hp
  · refine ⟨-a,fun u hu => ?_⟩
    rw [Rat.cast_neg,neg_mul,neg_pos]
    exact neg_of_mul_pos_right (h' u hu) hn.le
  · exact ⟨a,fun u hu => pos_of_mul_pos_right (h' u hu) hp.le⟩

theorem Square.anti (h : Square p A) {x y : W} (he : p.polarBilin x y = 0) (u : T) :
    A x (A y u) = -(A y (A x u)) := by
  have e := h (x+y) u
  rw [QuadraticMap.polarBilin_apply_apply] at he
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,h x,h y,
    QuadraticMap.map_add p,he,add_zero,add_smul] at e
  exact eq_neg_of_add_eq_zero_left (by
    apply add_right_cancel (b := p x • u + p y • u)
    rw [zero_add]
    refine Eq.trans ?_ e
    abel)

theorem swap (h : Square p A) {x y : W} (he : p.polarBilin x y = 0)
    (hd : Definite E (A x * A y)) : Definite E (A y * A x) := by
  have hh : A y * A x = -(A x * A y) := by
    apply LinearMap.ext
    intro u
    change A y (A x u) = -(A x (A y u))
    rw [h.anti he,neg_neg]
  rw [hh]
  exact hd.neg

end Sign

end KS

end

end TruthMines.MixedRamification
