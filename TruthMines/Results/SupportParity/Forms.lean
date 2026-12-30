module

public import TruthMines.Results.SupportParity.Statement
import Mathlib.Tactic.Ring

/-! The Hodge–Riemann sign, self-intersection and the primitive image. -/

public section

namespace TruthMines.Results.SupportParity

open LinearMap Module

variable {w c : ℕ} {X Z T D Y B S : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
variable [AddCommGroup T] [Module ℝ T] [AddCommGroup D] [Module ℝ D]
variable [AddCommGroup Y] [Module ℝ Y] [AddCommGroup B] [Module ℝ B]
variable [AddCommGroup S] [Module ℝ S]

theorem hr_two (j : ℕ) : hr (j + 2) = -hr j := by
  have eq : (j + 2).choose 2 = j.choose 2 + (2 * j + 1) := by
    rw [Nat.choose_succ_succ (j+1) 1, Nat.choose_succ_succ j 1,
      Nat.choose_one_right, Nat.choose_one_right]
    change j + 1 + (j + j.choose 2) = j.choose 2 + (2 * j + 1)
    ring
  unfold hr
  rw [eq, pow_add, pow_succ, pow_mul]
  simp

theorem hr_shift (w c : ℕ) : hr (w + 2 * c) = (-1 : ℝ) ^ c * hr w := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hr_two, ih, pow_succ]
    ring

namespace Gysin

variable (G : Gysin w c X Z T D)

theorem signed_form (z z' : Z) :
    hr (w + 2 * c) * G.targetForm (G.push z) (G.push z') =
      (-1 : ℝ) ^ c * G.degree * (hr w * G.sourceForm z (G.cup z')) := by
  rw [G.adjoint, G.self, map_smul, smul_eq_mul, hr_shift]
  ring

theorem push_injective : Function.Injective G.push := by
  apply (injective_iff_map_eq_zero G.push).mpr
  intro z hz
  have h := G.self z
  rw [hz, map_zero, eq_comm, smul_eq_zero] at h
  exact G.lefschetz ((h.resolve_left G.positive.ne').trans (map_zero G.cup).symm)

theorem cup_primitive {z : Z} (hz : G.push z ∈ G.primitive) :
    G.up (G.cup z) = 0 := by
  have h := G.preserve _ hz
  rw [G.self, map_smul, smul_eq_zero] at h
  exact h.resolve_left G.positive.ne'

theorem odd_vanish (hc : Odd c) {z : Z} (hz : G.push z ∈ G.primitive) :
    z = 0 := by
  by_contra hne
  have hpush : G.push z ≠ 0 :=
    fun h => hne (G.push_injective (h.trans (map_zero G.push).symm))
  have hp := G.hrX _ hz hpush
  have hq := G.hrZ _ (G.cup_primitive hz) hne
  rw [G.signed_form, hc.neg_one_pow, neg_one_mul, neg_mul] at hp
  exact (not_lt_of_ge (neg_nonpos.mpr (mul_pos G.positive hq).le)) hp

theorem odd_disjoint (hc : Odd c) : G.push.range ⊓ G.primitive = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  rw [G.odd_vanish hc hz, map_zero]
  exact Submodule.zero_mem _

theorem odd_project (P : Projection G) (hc : Odd c) (z : Z) :
    P.proj (G.push z) = 0 := by
  have h : P.proj (G.push z) ∈ G.push.range := by
    have hh := G.push.range.sub_mem (show G.push z ∈ G.push.range from ⟨z, rfl⟩)
      (P.ambient (G.push z))
    rwa [sub_sub_cancel] at hh
  have hx : P.proj (G.push z) ∈ G.push.range ⊓ G.primitive := ⟨h, P.lands _⟩
  rwa [G.odd_disjoint hc, Submodule.mem_bot] at hx

theorem odd_ambient (P : Projection G) (hc : Odd c) : G.push.range = P.proj.ker := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact G.odd_project P hc z
  · intro x hx
    have h := P.ambient x
    rwa [LinearMap.mem_ker.mp hx, sub_zero] at h

end Gysin


end TruthMines.Results.SupportParity
