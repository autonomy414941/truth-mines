module

public import TruthMines.OddRamifiedKugaSatake.Expansion

/-!
# Composition of conjugate real maps with rational coefficients

The rational coefficients of a composite are computed inside the
actual Clifford algebras. Injectivity of scalar extension identifies
the resulting identities over the rationals.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {q r t : QuadraticForm ℚ V}

/-- Rational coefficients for a pair of real maps, checked on every
rational input. -/
def Parts (f g : even (realForm q) →ₗ[ℝ] even (realForm r))
    (F G : even q →ₗ[ℚ] even r) : Prop :=
  ∀ c : even q, f (realize q c) = realize r (F c) + s • realize r (G c) ∧
    g (realize q c) = realize r (F c) - s • realize r (G c)

namespace Parts

variable {f g : even (realForm q) →ₗ[ℝ] even (realForm r)}
  {F G : even q →ₗ[ℚ] even r} {l m : even (realForm r) →ₗ[ℝ] even (realForm t)}
  {L M : even r →ₗ[ℚ] even t}

/-- The constant coefficient under composition. -/
def constant (L M : even r →ₗ[ℚ] even t) (F G : even q →ₗ[ℚ] even r) :=
  L.comp F + (2 : ℚ) • M.comp G

/-- The coefficient of √2 under composition. -/
def radical (L M : even r →ₗ[ℚ] even t) (F G : even q →ₗ[ℚ] even r) :=
  L.comp G + M.comp F

theorem constant_apply (c : even q) :
    constant L M F G c = L (F c) + (2 : ℚ) • M (G c) := rfl

theorem radical_apply (c : even q) :
    radical L M F G c = L (G c) + M (F c) := rfl

theorem compose (h : Parts l m L M) (k : Parts f g F G) :
    Parts (l.comp f) (m.comp g) (constant L M F G) (radical L M F G) := by
  intro c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (k c).1, (k c).2,
    map_add, map_sub, map_smul, map_smul,
    (h _).1, (h _).1, (h _).2, (h _).2, constant_apply, radical_apply]
  simp only [two_smul ℚ, map_add, smul_add, smul_sub, Expansion.double_s]
  constructor <;> module

theorem recover {x : even r} (h : Parts f g F G) (c : even q)
    (hf : f (realize q c) = realize r x) (hg : g (realize q c) = realize r x) :
    x = F c := by
  apply realize_injective r
  calc
    realize r x = (1 / 2 : ℝ) • (f (realize q c) + g (realize q c)) := by
      rw [hf, hg]
      module
    _ = realize r (F c) := by rw [(h c).1, (h c).2]; module

theorem retraction {l m : even (realForm r) →ₗ[ℝ] even (realForm q)}
    {L M : even r →ₗ[ℚ] even q} (h : Parts l m L M) (k : Parts f g F G)
    (hl : Function.LeftInverse l f) (hm : Function.LeftInverse m g) (c : even q) :
    L (F c) + (2 : ℚ) • M (G c) = c :=
  ((h.compose k).recover c (hl _) (hm _)).symm

end Parts

end KS

end TruthMines.OddRamifiedKugaSatake
