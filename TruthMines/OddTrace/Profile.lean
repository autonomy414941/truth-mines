module

public import TruthMines.OddTrace.NoSplit
public import TruthMines.OddTrace.LocalFactors
public import TruthMines.OddTrace.Kummer
public import TruthMines.OddTrace.Signatures

/-!
# Arbitrary finite odd ramification for a single norm-five twist

Every finite set of odd primes not split in the real quadratic field
is realized exactly. Over selected completions both even factors have
division quaternion class. Over every other odd completion the algebra
splits upon adjoining a square root of the signed determinant. The
other trace form has an explicit embedding into three hyperbolic
planes and one negative line over the rationals.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

/-- Splitting after the discriminant becomes a square, tested on every
field containing a choice of that square root. -/
def Clears (N : ℕ) (h : 0 < N) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra ℚ_[p] F] (t : F), t^2 = -(Δ N : F) →
    Nonempty (CliffordAlgebra.even (traceForm F N h) ≃ₐ[F] Spin.Four F × Spin.Four F)

theorem exact_profile {S : Finset ℕ} {N : ℕ} (h : Prepared S N)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : p ∈ S ↔ ¬Clears N h.pos p := by
  constructor
  · intro he hclear
    obtain ⟨_,t,_,ht⟩ := Local.at_member h he
    obtain ⟨e⟩ := hclear ℚ_[p] t ht
    obtain ⟨⟨f⟩,hd⟩ := Local.division_factors h he
    exact (Spin.division_not_split hd).false (f.symm.trans e)
  · contrapose!
    intro he
    exact fun F _ _ _ t ht => Local.split_factors h hp he F t ht

theorem prescribed (S : Finset ℕ) (hS : Eligible S) :
    ∃ (N : ℕ) (h : 0 < N),
      signatures N ∧ (∀ v, ternary N v = ∑ i, diagonal N i * (v i)^2) ∧
      (∀ (x : Six ℚ), traceForm ℚ N h x = tr N x) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p ∈ S ↔ ¬Clears N h p)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        Nonempty (CliffordAlgebra.even (traceForm ℚ_[p] N h) ≃ₐ[ℚ_[p]]
          Spin.Block (N : ℚ_[p]) × Spin.Block (N : ℚ_[p])) ∧
        (∀ x : Spin.D (N : ℚ_[p]), x ≠ 0 → IsUnit x)) ∧
      ∃ m : ℤ, 0 < m ∧ ∃ f : Six ℚ →ₗ[ℚ] (Fin 7 → ℚ),
        Function.Injective f ∧ ∀ v, kummer m (f v) = twisted N v := by
  obtain ⟨N,h⟩ := prepare hS
  exact ⟨N,h.pos,signatures_of_pos h.pos,as_diagonal N,trace_eval h.pos,fun p _ => exact_profile h p,
    fun p _ => Local.division_factors h,partner h.pos⟩

end

end TruthMines.OddTrace
