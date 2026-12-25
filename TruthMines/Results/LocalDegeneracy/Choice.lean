module

public import TruthMines.Results.LocalDegeneracy.Preservation
public import TruthMines.Results.LocalDegeneracy.Average

/-!
# Choosing an outcome by the value of the full polynomial
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

namespace Zone

variable {Z : Zone V} {p : V → ℚ} {C : V → Prop} {K : Type*}
    (L : Law K) (q : K → V → ℚ)

/-- Within the changing clique the polynomial is affine, with negative
coefficients as long as all the old polynomials are positive. -/
theorem mean_poly (good : Z.Safe p) (h : Z.Together C)
    (fixed : ∀ i x, ¬C x → q i x = p x)
    (dec : ∀ x, L.mean (fun i => q i x) ≤ p x) (W : Finset V) :
    Z.poly p W ≤ L.mean (fun i => Z.poly (q i) W) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases ex : ∃ x ∈ W, C x
    · obtain ⟨x, hx, hc⟩ := ex
      let S := W.erase x
      let R := S \ Z.near x
      have del (a) : Z.poly a W = Z.poly a S - a x * Z.poly a R := by
        simpa only [R, S, insert_erase hx] using Z.deletion a _ (notMem_erase x W)
      have eq (i) : Z.poly (q i) R = Z.poly p R := h.fixed (fixed i) S hc
      simp_rw [del, eq]
      rw [L.sub, L.mul]
      exact sub_le_sub (ih S (erase_ssubset hx))
        (mul_le_mul_of_nonneg_right (dec x) (good R).le)
    push Not at ex
    have eq (i) : Z.poly (q i) W = Z.poly p W := Z.same p W fun x hx => fixed i x (ex x hx)
    simp [eq]

variable [Fintype V]

/-- A deterministic local lemma for one adaptive decision. -/
theorem choose (good : Z.Safe p) (old : ∀ x, 0 ≤ p x) (new : ∀ i x, 0 ≤ q i x)
    (h : Z.Together C) (fixed : ∀ i x, ¬C x → q i x = p x)
    (dec : ∀ x, L.mean (fun i => q i x) ≤ p x) :
    ∃ i ∈ L.choices, 0 < L.mass i ∧ Z.Safe (q i) := by
  obtain ⟨i, hi, pos, ok⟩ := L.pick (mean_poly L q good h fixed dec univ)
  exact ⟨i, hi, pos, preserve good old (new i) h (fixed i) ((good _).trans_le ok)⟩

end Zone

end TruthMines.Results.LocalDegeneracy
