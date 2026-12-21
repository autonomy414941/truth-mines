module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeCharacters
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.DenseSpectrum
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.CStarAlgebra.Fuglede
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The joint continuous calculus on the transfer interval times three circles

Fuglede and closure give one abelian C*-subalgebra. Its ordinary characters evaluate
the time and spatial generators inside the physical spectral box. Inverse Gelfand
after pullback is a single unital star homomorphism into the original operator algebra.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

open WeakDual
open scoped BigOperators CStarAlgebra IsMulCommutative

/-- Every spatial character is determined by its three unit-step values. -/
theorem space_character_product (ψ : AddChar (Fin 3 → ℤ) Circle) (a : Fin 3 → ℤ) :
    ψ a = ∏ i, (ψ (Pi.single i (1:ℤ)))^(a i) := by
  have h : a = (a 0) • Pi.single (0:Fin 3) (1:ℤ) + (a 1) • Pi.single (1:Fin 3) (1:ℤ)
      + (a 2) • Pi.single (2:Fin 3) (1:ℤ) := by
    funext i
    fin_cases i <;> simp
  calc
    _ = _ := congrArg ψ h
    _ = _ := by simp only [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, Fin.prod_univ_three, mul_assoc]

/-- Pull the continuous functions of spectral time and momentum into one commutative
unital C*-algebra with specified generators. The conditions are only on ordinary
character values of those generators and are derived from spectral permanence below. -/
private theorem calculus_on_character_space {A : Type*} [CommCStarAlgebra A] (t : A)
    (v : AddChar (Fin 3 → ℤ) A)
    (ht : ∀ φ : characterSpace ℂ A, (φ t = ((φ t).re : ℂ)) ∧ (φ t).re ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ (φ : characterSpace ℂ A) a, ‖φ (v a)‖ = 1) :
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] A, Φ lambda = t ∧ ∀ a, Φ (character a) = v a := by
  let z (φ : characterSpace ℂ A) : AddChar (Fin 3 → ℤ) Circle :=
    { toFun := fun a => ⟨φ (v a), mem_sphere_zero_iff_norm.mpr (hv φ a)⟩
      map_zero_eq_one' := Circle.ext (by change φ (v 0) = 1; simp)
      map_add_eq_mul' := fun a b => Circle.ext (by
        change φ (v (a+b)) = φ (v a) * φ (v b)
        rw [v.map_add_eq_mul, map_mul]) }
  let tm : C(characterSpace ℂ A, unitInterval) :=
    ⟨fun φ => ⟨(φ t).re, (ht φ).2⟩,
      (Complex.continuous_re.comp (gelfandTransform ℂ A t).continuous).subtype_mk _⟩
  let space (i : Fin 3) : C(characterSpace ℂ A, Circle) :=
    ⟨fun φ => z φ (Pi.single i 1),
      (gelfandTransform ℂ A (v (Pi.single i 1))).continuous.subtype_mk _⟩
  let c : C(characterSpace ℂ A, SpectralBox) :=
    ⟨fun φ => (tm φ, fun i => space i φ), tm.continuous.prodMk (continuous_pi fun i => (space i).continuous)⟩
  let γ := gelfandStarTransform A
  let Φ := γ.symm.toStarAlgHom.comp (c.compStarAlgHom' ℂ ℂ)
  have hl : lambda.comp c = γ t := by
    ext φ
    exact (ht φ).1.symm
  have hs (a : Fin 3 → ℤ) : (character a).comp c = γ (v a) := by
    ext φ
    exact (congrArg (fun u : Circle => (u : ℂ)) (space_character_product (z φ) a)).symm
  refine ⟨Φ, ?_, fun a => ?_⟩
  · change γ.symm (lambda.comp c) = t
    rw [hl, γ.symm_apply_apply]
  · change γ.symm ((character a).comp c) = v a
    rw [hs, γ.symm_apply_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- Joint continuous functional calculus of a genuine positive contraction and any commuting
unitary representation of the spatial lattice. Operators, not a diagonal ansatz, are inputs. -/
theorem joint_calculus (T : Op) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)
    (U : AddChar (Fin 3 → ℤ) (unitary Op))
    (hc : ∀ a, Commute T ((U a : unitary Op) : Op)) :
    ∃ Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ] Op, Φ lambda = T ∧
      ∀ a, Φ (character a) = ((U a : unitary Op) : Op) := by
  let V (a : Fin 3 → ℤ) : Op := U a
  have Vzero : V 0 = 1 := congrArg Subtype.val U.map_zero_eq_one
  have Vadd (a b : Fin 3 → ℤ) : V (a+b) = V a * V b :=
    congrArg Subtype.val (U.map_add_eq_mul a b)
  let s : Set Op := insert T (Set.range V)
  have hnormal : ∀ A ∈ s, IsStarNormal A := by
    rintro A (rfl | ⟨a,rfl⟩)
    · exact hT.isSelfAdjoint.isStarNormal
    · exact Unitary.coe_isStarNormal (U a)
  have hab : s.Pairwise Commute := by
    rintro A (rfl | ⟨a,rfl⟩) B (rfl | ⟨b,rfl⟩) _
    · exact Commute.refl _
    · exact hc b
    · exact (hc a).symm
    · exact (Vadd a b).symm.trans ((congrArg V (add_comm a b)).trans (Vadd b a))
  let S₀ := StarAlgebra.adjoin ℂ s
  let S := S₀.topologicalClosure
  let : IsMulCommutative S₀ := CStarAlgebra.isMulCommutative_adjoin hnormal hab
  let : IsMulCommutative S := StarSubalgebra.isMulCommutative_topologicalClosure S₀
  let : IsClosed (S : Set Op) := S₀.isClosed_topologicalClosure
  have memS {A : Op} (h : A ∈ s) : A ∈ S :=
    S₀.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s h)
  let t : S := ⟨T, memS (Set.mem_insert _ _)⟩
  let v : AddChar (Fin 3 → ℤ) S :=
    { toFun := fun a => ⟨V a, memS (Set.mem_insert_of_mem _ ⟨a,rfl⟩)⟩
      map_zero_eq_one' := Subtype.ext Vzero
      map_add_eq_mul' := fun a b => Subtype.ext (Vadd a b) }
  have ht' (φ : characterSpace ℂ S) : (φ t = ((φ t).re : ℂ)) ∧ (φ t).re ∈ Set.Icc (0:ℝ) 1 := by
    have hz : φ t ∈ spectrum ℂ T := S.mem_spectrum_iff.mp (AlgHom.apply_mem_spectrum φ t)
    exact ⟨hT.isSelfAdjoint.mem_spectrum_eq_re hz,
      (real_spectrum_subset_iff_norm_le T hT zero_le_one).mpr hn (hT.isSelfAdjoint.spectrumRestricts.apply_mem hz)⟩
  have hv' (φ : characterSpace ℂ S) (a : Fin 3 → ℤ) : ‖φ (v a)‖ = 1 := by
    have hz : φ (v a) ∈ spectrum ℂ (V a) := S.mem_spectrum_iff.mp (AlgHom.apply_mem_spectrum φ (v a))
    exact spectrum.norm_eq_one_of_unitary (U a).property hz
  obtain ⟨Φ, hΦt, hΦv⟩ := calculus_on_character_space t v ht' hv'
  exact ⟨S.subtype.comp Φ, congrArg Subtype.val hΦt, fun a => congrArg Subtype.val (hΦv a)⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
