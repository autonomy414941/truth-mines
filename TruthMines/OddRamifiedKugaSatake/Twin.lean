module

public import TruthMines.OddRamifiedKugaSatake.Unchanged

/-!
# Shared coefficients of a pair of Clifford morphisms

Two real algebra morphisms have expressions with the same rational
coefficients and opposite signs on the radical. This is a simultaneous
identity of pairs, so the argument also works for a square norm.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- A pair of real elements having the same two rational coefficients
with opposite signs on the square root. -/
def Twin (a : ℝ) (q : QuadraticForm ℚ V) (u v : even (realForm q)) : Prop :=
  ∃ x y : even q, u = realize q x + a • realize q y ∧ v = realize q x - a • realize q y

namespace Twin

variable {s : ℝ} {u v w z : even (realForm q)}

theorem diagonal (c : even q) : Twin s q (realize q c) (realize q c) :=
  ⟨c, 0, by simp, by simp⟩

theorem add (h : Twin s q u v) (k : Twin s q w z) : Twin s q (u + w) (v + z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  refine ⟨a + c, b + d, ?_, ?_⟩ <;> simp only [map_add] <;> module

theorem mul {n : ℚ} (hn : s ^ 2 = n) (h : Twin s q u v) (k : Twin s q w z) :
    Twin s q (u * w) (v * z) := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := k
  have hs (x : even (realForm q)) : s • (s • x) = n • x := by
    rw [smul_smul, ← sq, hn, Rat.cast_smul_eq_qsmul]
  refine ⟨a * c + n • (b * d), a * d + b * c, ?_, ?_⟩ <;>
    simp only [map_add, map_mul, map_smul (realize q), mul_add, add_mul, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub] <;> rw [hs] <;> module

theorem first (h : Twin s q u v) : ∃ x : even q, (1 / 2 : ℝ) • (u + v) = realize q x := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  exact ⟨a, by module⟩

theorem second (s_ne : s ≠ 0) (h : Twin s q u v) :
    ∃ y : even q, (1 / (2 * s)) • (u - v) = realize q y := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨b, ?_⟩
  rw [show realize q a + s • realize q b - (realize q a - s • realize q b) =
    (2 * s) • realize q b by module, one_div, inv_smul_smul₀ (mul_ne_zero two_ne_zero s_ne)]

end Twin

/-- Rational constant and irrational coefficients of two conjugate
real intertwiners, with their exact values on every rational input. -/
theorem lift_pair {s : ℝ} (s_ne : s ≠ 0) (P : Frame (realForm q)) (T : Frame (realForm r))
    (f g : even (realForm q) →ₗ[ℝ] even (realForm r))
    (hf : ∀ c, f (P.J c) = T.J (f c))
    (hg : ∀ c, g (P.J c) = T.J (g c))
    (h : ∀ c : even q, Twin s r (f (realize q c)) (g (realize q c))) :
    ∃ F H : HodgeHom P T, ∀ c : even q,
      f (realize q c) = realize r (F.rational c) + s • realize r (H.rational c) ∧
      g (realize q c) = realize r (F.rational c) - s • realize r (H.rational c) := by
  let f₀ := (1 / 2 : ℝ) • (f + g)
  let f₁ := (1 / (2 * s)) • (f - g)
  let F := HodgeHom.descend P T f₀ (fun c => (h c).first) (by
    intro c
    simp only [f₀, LinearMap.smul_apply, LinearMap.add_apply, hf, hg, map_smul, map_add])
  let H := HodgeHom.descend P T f₁ (fun c => (h c).second s_ne) (by
    intro c
    simp only [f₁, LinearMap.smul_apply, LinearMap.sub_apply, hf, hg, map_smul, map_sub])
  refine ⟨F, H, fun c => ?_⟩
  rw [← F.agrees, ← H.agrees]
  let t := realize q c
  change f t = f₀ t + s • f₁ t ∧ g t = f₀ t - s • f₁ t
  simp only [f₀, f₁, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  rw [smul_smul s, show s * (1 / (2 * s)) = 1 / 2 by have := s_ne; field_simp]
  constructor <;> module

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
