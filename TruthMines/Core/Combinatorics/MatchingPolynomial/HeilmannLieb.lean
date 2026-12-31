module

public import TruthMines.Core.Combinatorics.MatchingPolynomial.MatchingSum
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The multivariate Heilmann–Lieb theorem

For a finite graph with nonnegative edge weights, its complementary
matching polynomial is nonzero when all monomer activities lie in the
open right half-plane. The ratio to any one-vertex deletion also lies
in that half-plane. The signed version of the proof also gives
nonvanishing on the open left half-plane; hence all roots for a common
monomer variable are imaginary.

See Heilmann–Lieb, *Commun. Math. Phys.* 25 (1972), Theorem 4.6 and
Lemma 4.7; Choe–Oxley–Sokal–Wagner, *Adv. Appl. Math.* 32 (2004),
Section 10.1, Theorem 10.1 and recursions (10.5)–(10.6).
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open SimpleGraph Classical
noncomputable section

namespace TruthMines.Core.Combinatorics.MatchingPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem signed_inv_re {z : ℂ} {σ : ℝ} (hz : 0 < σ * z.re) :
    0 < σ * (z⁻¹).re := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [Complex.inv_re, ← mul_div_assoc]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private theorem signedHalfPlane {G : SimpleGraph V} (edgeWeight : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ edgeWeight e) (x : V → ℂ) (σ : ℝ) (S : Finset V) :
    (∀ v ∈ S, 0 < σ * (x v).re) →
    complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0 ∧
    ∀ v ∈ S, 0 < σ * (complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x /
      complementaryMatchingSum G (S.erase v) (fun e ↦ (edgeWeight e : ℂ)) x).re := by
  let Z : Finset V → ℂ := fun S ↦ complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x
  change (∀ v ∈ S, 0 < σ * (x v).re) →
    Z S ≠ 0 ∧ ∀ v ∈ S, 0 < σ * (Z S / Z (S.erase v)).re
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hx
    have hRatio (v : V) (hv : v ∈ S) : 0 < σ * (Z S / Z (S.erase v)).re := by
      let D := S.erase v
      have hD := ih D (Finset.erase_ssubset hv)
        (fun w h ↦ hx w (Finset.mem_erase.mp h).2)
      have hrec : Z S = x v * Z D + ∑ w ∈ D, if G.Adj v w then
          (edgeWeight s(v,w) : ℂ) * Z (D.erase w) else 0 :=
        complementaryMatchingSum_erase hv _ x
      have hr : Z S / Z D = x v + ∑ w ∈ D, if G.Adj v w then
          (edgeWeight s(v,w) : ℂ) * (Z D / Z (D.erase w))⁻¹ else 0 := by
        rw [hrec, add_div, mul_div_cancel_right₀ _ hD.1, Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro w _
        by_cases hadj : G.Adj v w
        · rw [ite_eq_left hadj, ite_eq_left hadj, inv_div, mul_div_assoc]
        · simp [hadj]
      rw [hr, Complex.add_re, Complex.re_sum, mul_add, Finset.mul_sum]
      apply add_pos_of_pos_of_nonneg (hx v hv)
      apply Finset.sum_nonneg
      intro w hwd
      by_cases hadj : G.Adj v w
      · rw [ite_eq_left hadj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_left_comm]
        exact mul_nonneg (hw s(v,w) hadj) (le_of_lt (signed_inv_re (hD.2 w hwd)))
      · simp [hadj]
    refine ⟨?_, hRatio⟩
    intro hbad
    by_cases hS : S = ∅
    · simp [Z, hS] at hbad
    · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have h := hRatio v hv
      simp [hbad] at h

/-- **Heilmann–Lieb, multivariate half-plane theorem** (the four clauses
of Choe–Oxley–Sokal–Wagner, Theorem 10.1).
For nonnegative edge weights and monomer activities with strictly positive real
parts, the complementary matching sum, each vertex deletion
and the matched-vertex normalization are nonzero; each actual
deletion ratio has strictly positive real part.

Nonnegativity of edge weights is assumed on all ambient graph edges;
the strict real-part condition on the activities is required only on S.
In particular, S can be the entire vertex set or any induced subgraph. -/
theorem heilmannLieb_halfPlane {G : SimpleGraph V} (edgeWeight : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ edgeWeight e) (S : Finset V) (x : V → ℂ)
    (hx : ∀ v ∈ S, 0 < (x v).re) :
    complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0 ∧
    (∀ v ∈ S, complementaryMatchingSum G (S.erase v) (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0) ∧
    (∀ v ∈ S, 0 < (complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x /
      complementaryMatchingSum G (S.erase v) (fun e ↦ (edgeWeight e : ℂ)) x).re) ∧
    matchingSum G S (fun e ↦ (edgeWeight e : ℂ)) x ≠ 0 := by
  have h := signedHalfPlane edgeWeight hw x 1 S (by simpa using hx)
  refine ⟨h.1, ?_, by simpa using h.2, ?_⟩
  · intro v hv
    exact (signedHalfPlane edgeWeight hw x 1 (S.erase v)
      (fun w h ↦ by simpa using hx w (Finset.mem_erase.mp h).2)).1
  · have hx0 (v : V) (hv : v ∈ S) : x v ≠ 0 := by
      intro hh
      have hp := hx v hv
      simp [hh] at hp
    rw [matchingSum_eq_product_complementary _ _ hx0]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr hx0) ?_
    exact (signedHalfPlane edgeWeight hw (fun v ↦ (x v)⁻¹) 1 S
      (fun v hv ↦ signed_inv_re (by simpa using hx v hv))).1

/-- The genuine univariate monomer–dimer polynomial with common
complex monomer variable. Its coefficients arise from the weighted
matching sum, not from a recurrence or a root-location hypothesis. -/
def monomerMatchingPolynomial (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → ℝ) : Polynomial ℂ :=
  complementaryMatchingSum G S (fun e ↦ Polynomial.C (edgeWeight e : ℂ))
    (fun _ ↦ Polynomial.X)

/-- Evaluation at a common monomer activity recovers the complementary
matching sum literally. -/
theorem monomerMatchingPolynomial_eval (G : SimpleGraph V) (S : Finset V)
    (edgeWeight : Sym2 V → ℝ) (z : ℂ) :
    (monomerMatchingPolynomial G S edgeWeight).eval z =
      complementaryMatchingSum G S (fun e ↦ (edgeWeight e : ℂ)) (fun _ ↦ z) := by
  simp [monomerMatchingPolynomial, complementaryMatchingSum, complementaryWeight,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod]

/-- **Heilmann–Lieb imaginary-axis zeros.** Every complex root of a
common-monomer weighted matching polynomial is purely imaginary. Zero
edge weights and the empty graph are included. -/
theorem heilmannLieb_monomer_root_re_eq_zero {G : SimpleGraph V} (S : Finset V)
    (edgeWeight : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ edgeWeight e)
    {z : ℂ} (hz : (monomerMatchingPolynomial G S edgeWeight).IsRoot z) :
    z.re = 0 := by
  change (monomerMatchingPolynomial G S edgeWeight).eval z = 0 at hz
  rw [monomerMatchingPolynomial_eval] at hz
  rcases lt_trichotomy z.re 0 with hn | h | hp
  · exact ((signedHalfPlane edgeWeight hw (fun _ ↦ z) (-1) S
       (fun _ _ ↦ by simpa using neg_pos.mpr hn)).1 hz).elim
  · exact h
  · exact ((signedHalfPlane edgeWeight hw (fun _ ↦ z) 1 S
       (fun _ _ ↦ by simpa using hp)).1 hz).elim

end TruthMines.Core.Combinatorics.MatchingPolynomial
