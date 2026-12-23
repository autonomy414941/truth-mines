module

public import TruthMines.KugaSatakeContractions.Locus

/-!
# The exact isogeny locus of a real quadratic twist

Let f identify two rational quadratic spaces of K3 type in dimension
at least six. The comparison A is defined by B_q(x,y) = B_r(f(Ax),f(y)).
Suppose A has irreducible quadratic polynomial with positive real roots.

There is a **single** rational linear equivalence U of their even
Clifford spaces with two simultaneous properties.

* Contract the two prescribed tensors after conjugating the first by U.
  For any nonzero fixed e this gives exactly the pairings of f·ℚ[A]
  as only the nonisotropic target auxiliary varies. No span is taken.
* For every pair of polarized periods and every pair of marked lattices,
  f preserves the Hodge decomposition if and only if the specified
  multiple of U is induced by a holomorphic isogeny on the quotients.
  The multiple depends solely on U and the two rational bases.

The map U is independent of both period frames. Special periods with
rational classes of type (1,1) are included. No hypothesis on the local
splitting of the even algebra or on the square class of the norm is used.
The Hodge test uses the oriented frame x,y with (2,0) line spanned by
x + i y. We use the full polar form.

Compare B. van Geemen, *Real multiplication on K3 surfaces and Kuga Satake
varieties*, §7.8, and M. Varesco, *Hodge similarities, algebraic classes,
and Kuga–Satake varieties*, Proposition 3.1 and Lemma 3.5. Here f need not
be a similarity, and contractions are tested after conjugation.
This is a statement about the prescribed tensors and isogenies of the
actual tori. It does not assert algebraicity of the tensors themselves.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra Descent Tori

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P₀ : Frame (realForm q)} {T₀ : Frame (realForm r)}

/-- A uniform, single-isogeny contraction theorem for a real quadratic
comparison. The two reference frames merely witness the signatures.
They need not be matched by f. -/
theorem quadratic_isogeny (f : V ≃ₗ[ℚ] W) (A : Module.End ℚ V) (D : Quadratic A)
    (hq : P₀.NegativeComplement) (hr : T₀.NegativeComplement)
    (hd : 6 ≤ Module.finrank ℚ V)
    (h : ∀ x y, QuadraticMap.polar r (f (A x)) (f y) = QuadraticMap.polar q x y) :
    ∃ U : even q ≃ₗ[ℚ] even r,
      (∀ e : V, e ≠ 0 → ∀ b : V → W → ℚ,
        (∃ d, r d ≠ 0 ∧ ∀ x y,
          LinearMap.trace ℚ (even r)
            (U.conj (Spin.kappa q e x) * Spin.kappa r d y) = b x y) ↔
        ∃ a c : ℚ, ∀ x y, b x y = QuadraticMap.polar r (f (a • x + c • A x)) y) ∧
      ∀ (P : Frame (realForm q)) (T : Frame (realForm r)), T.NegativeComplement →
        ∀ (M : KSTorus P) (N : KSTorus T),
          HodgeMap P T f.toLinearMap ↔
            ∃ F : M.Hom N, F.Isogeny ∧
              F.action = Model.multiplier M.basis N.basis U.toLinearMap • U.toLinearMap := by
  obtain ⟨U, him, he⟩ := uniform_map f D hq hr hd h
  exact ⟨U, him, fun P T ht M N => (he P T ht).trans (marked_isogeny M N U)⟩

end KS

end TruthMines.KugaSatakeContractions
