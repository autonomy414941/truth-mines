module

public import TruthMines.Results.PairedTrees.Columns
public import TruthMines.Results.PairedTrees.Compression

/-! Expansion of arbitrary paired port subspaces.

The trace comparison uses the full path Gramians. Projecting each transition
onto the active directions first could introduce new paths. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]

/-- The energy identity for the sum of squared reduced paths. -/
structure Energy (U : (s : Letter T) → Matrix A (P s.2) ℂ) where
  iso (s : Letter T) : (U s)ᴴ * U s = 1
  F (s : Letter T) : Matrix (P s.2) (P s.2) ℂ
  psd (s : Letter T) : (F s).PosSemidef
  split (s : Letter T) :
    (U s)ᴴ * (1 + ∑ u, U u * F u * (U u)ᴴ) * U s = F s + F (rev s)

variable {U : (s : Letter T) → Matrix A (P s.2) ℂ}
  {K : T → Type} [∀ t, Fintype (K t)]

theorem Energy.charge (e : Energy U) {J : Type} [Fintype J]
    {Q : Matrix A J ℂ} (hq : Function.Injective Q.mulVec)
    (R : (t : T) → Matrix (P t) (K t) ℂ) (hr : ∀ t, Function.Injective (R t).mulVec)
    (hs : ∀ s : Letter T, ∃ C : Matrix J (K s.2) ℂ, Q * C = U s * R s.2) :
    (∑ t, Fintype.card (K t)) ≤ Fintype.card J ∧
      (Nonempty J → (∑ t, Fintype.card (K t)) < Fintype.card J) := by
  let G := fun s => U s * e.F s * (U s)ᴴ
  let H := 1 + ∑ s, G s
  have hp : H.PosDef := PosDef.one.add_posSemidef
    (posSemidef_sum _ (fun s _ => (e.psd s).mul_mul_conjTranspose_same (U s)))
  let Z := restrictedInv H Q
  have htotal : ((∑ t, Fintype.card (K t) : ℕ) : ℂ) ≤ (Z * ∑ s, G s).trace := by
    rw [Matrix.mul_sum, trace_sum, sum_letters, Nat.cast_sum]
    exact Finset.sum_le_sum fun t _ =>
      pair_bound hp hq (e.iso (false, t)) (e.iso (true, t)) (e.psd _) (e.psd _)
        (e.split (false, t)) (e.split (true, t)) (hr t) (hs (false, t)) (hs (true, t))
  have hz : 0 ≤ Z.trace := (restrictedInv_psd hp Q).trace_nonneg
  have he : Z.trace + (Z * ∑ s, G s).trace = (Fintype.card J : ℂ) := by
    simpa only [H, Matrix.mul_add, Matrix.mul_one, trace_add] using restrictedInv_trace hp hq
  have hle := htotal.trans ((le_add_of_nonneg_left hz).trans_eq he)
  constructor
  · have := Complex.re_le_re hle
    simpa only [Complex.natCast_re, Nat.cast_le] using this
  · intro hn
    have hpos : 0 < Z.trace := restrictedInv_trace_pos hp hq
    have hlt := htotal.trans_lt ((lt_add_of_pos_left _ hpos).trans_eq he)
    simpa only [Complex.natCast_re, Nat.cast_lt] using (Complex.lt_def.mp hlt).1

/-- The active span gains a full dimension over the half-rank threshold.
Allow each oriented family of columns to be independently negated. -/
theorem Energy.expansion (e : Energy U)
    (R : (t : T) → Matrix (P t) (K t) ℂ) (hr : ∀ t, Function.Injective (R t).mulVec)
    (X : (s : Letter T) → Matrix A (K s.2) ℂ)
    (hx : ∀ s, X s = U s * R s.2 ∨ X s = -(U s * R s.2))
    (hk : 0 < ∑ t, Fintype.card (K t)) :
    (∑ t, Fintype.card (K t)) < (pack X).rank := by
  obtain ⟨Q, hq, hs⟩ := pack_basis X
  have hc := e.charge hq R hr fun s => by
    obtain ⟨C, hC⟩ := hs s
    rcases hx s with h | h
    · exact ⟨C, hC.trans h⟩
    · exact ⟨-C, by rw [Matrix.mul_neg, hC, h, neg_neg]⟩
  have hj := Fintype.card_pos_iff.mp (hk.trans_le hc.1)
  simpa only [Fintype.card_fin] using hc.2 hj

end TruthMines.Results.PairedTrees
