module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monomial

/-!
# Compatible residues of p-adic integers

Pointwise surjectivity onto the actual compatible ZMod tower follows
directly from Mathlib's universal property of the p-adic integers as a
projective limit of rings. Use the polynomial ring over the integers
to encode an arbitrary compatible family as ring-homomorphism values.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

variable (l : ℕ) [Fact l.Prime]

/-- Every compatible full sequence of actual finite residues has an
integral p-adic lift. -/
theorem exists_of_compatible_residues
    (a : ∀ n : ℕ, ZMod (l ^ n))
    (ha : ∀ m n : ℕ, ∀ h : m ≤ n,
      ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (a n) = a m) :
    ∃ z : ℤ_[l], ∀ n : ℕ, PadicInt.toZModPow n z = a n := by
  let f : ∀ n : ℕ, Polynomial ℤ →+* ZMod (l ^ n) :=
    fun n => Polynomial.eval₂RingHom (Int.castRingHom _) (a n)
  have hf : ∀ m n : ℕ, ∀ h : m ≤ n,
      (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m))).comp (f n) = f m := by
    intro m n h
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · simpa [f] using ha m n h
  refine ⟨PadicInt.lift hf Polynomial.X, ?_⟩
  intro n
  have e := congrArg (fun q : Polynomial ℤ →+* ZMod (l ^ n) => q Polynomial.X)
    (PadicInt.lift_spec hf n)
  simpa [f] using e

end TruthMines.Core.NumberTheory.PadicHodge
