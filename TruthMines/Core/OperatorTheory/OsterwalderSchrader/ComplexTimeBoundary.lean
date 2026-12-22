module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeAlgebra

/-!
# Unitary boundary of the supported time semigroup

On the whole Hilbert space, the forward and backward imaginary boundary operators
multiply to the support projection rather than the identity. Restricting to its
actual fixed submodule gives an honest strongly continuous unitary representation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem mem_fixed {P : H →L[ℂ] H} {x : H} : x ∈ fixedSpace P ↔ P x = x := by
  change P x - x = 0 ↔ P x = x
  exact sub_eq_zero

/-- A strongly continuous contractive half-plane semigroup (not required to be unital) has
a genuine strongly continuous unitary boundary on the fixed space of its value at zero. -/
theorem unitary_boundary (B : ℂ → H →L[ℂ] H)
    (hn : ∀ z ∈ closedHalf, ‖B z‖ ≤ 1)
    (ha : ∀ z ∈ closedHalf, ∀ w ∈ closedHalf, B (z+w) = B z * B w)
    (hc : ∀ x : H, ContinuousOn (fun z => B z x) closedHalf) :
    ∃ U : AddChar ℝ (fixedSpace (B 0) ≃ₗᵢ[ℂ] fixedSpace (B 0)),
      (∀ x, Continuous (fun r : ℝ => U r x)) ∧
      ∀ (r : ℝ) (x : fixedSpace (B 0)), (U r x : H) = B ((r : ℂ)*Complex.I) x := by
  let i (r : ℝ) : ℂ := (r : ℂ)*Complex.I
  have hi (r : ℝ) : i r ∈ closedHalf := by change 0 ≤ ((r:ℂ)*Complex.I).re; simp
  have ha' (r s : ℝ) : B (i (r+s)) = B (i r) * B (i s) := by
    simpa only [i, Complex.ofReal_add, add_mul] using ha (i r) (hi r) (i s) (hi s)
  have hi₀ : i 0 = 0 := by simp [i]
  have hfix (r : ℝ) (x : H) : B (i r) x ∈ fixedSpace (B 0) := by
    apply mem_fixed.mpr
    change ((B 0 * B (i r)) x) = _
    rw [← ha 0 zero_mem_half (i r) (hi r), zero_add]
  let V (r : ℝ) : fixedSpace (B 0) →ₗ[ℂ] fixedSpace (B 0) :=
    { toFun := fun x => ⟨B (i r) x, hfix r x⟩
      map_add' := fun x y => Subtype.ext (map_add (B (i r)) (x:H) (y:H))
      map_smul' := fun c x => Subtype.ext (map_smul (B (i r)) c (x:H)) }
  have hcomp (r s : ℝ) (x : fixedSpace (B 0)) : V r (V s x) = V (r+s) x := by
    apply Subtype.ext
    change ((B (i r) * B (i s)) (x : H)) = _
    change ((B (i r) * B (i s)) (x : H)) = B (i (r+s)) (x : H)
    rw [← ha' r s]
  have hzero (x : fixedSpace (B 0)) : V 0 x = x := by
    apply Subtype.ext
    change B (i 0) (x : H) = _
    rw [hi₀]
    exact mem_fixed.mp x.property
  have hnorm (r : ℝ) (x : fixedSpace (B 0)) : ‖V r x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖B (i r)‖ * ‖(x : H)‖ := (B (i r)).le_opNorm _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hn _ (hi r))
  let U (r : ℝ) : fixedSpace (B 0) ≃ₗᵢ[ℂ] fixedSpace (B 0) :=
    { toLinearEquiv :=
        { V r with
          invFun := V (-r)
          left_inv := fun x => by
            change V (-r) (V r x) = x
            rw [hcomp, neg_add_cancel, hzero]
          right_inv := fun x => by
            change V r (V (-r) x) = x
            rw [hcomp, add_neg_cancel, hzero] }
      norm_map' := fun x => le_antisymm (hnorm r x) (by
        have h := hnorm (-r) (V r x)
        rwa [hcomp, neg_add_cancel, hzero] at h) }
  refine ⟨⟨U, ?_, ?_⟩, ?_, ?_⟩
  · ext x
    exact congrArg Subtype.val (hzero x)
  · intro r s
    ext x
    exact congrArg Subtype.val (hcomp r s x).symm
  · intro x
    apply Continuous.subtype_mk
    exact (hc (x : H)).comp_continuous (by dsimp [i]; fun_prop) hi
  · intro r x
    rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
