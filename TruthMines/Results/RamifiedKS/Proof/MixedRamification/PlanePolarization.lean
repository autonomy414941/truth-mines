module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Bridge
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.SignatureBasis
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Polarizable

/-!
# A polarization at every positive plane

The same rational alternating form works for all planes up to a
rational sign. The proof uses two changes along shared axes.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

namespace SignatureBasis

variable [FiniteDimensional ℚ V] (B : SignatureBasis q)

theorem form_exists :
    ∃ E : Pairing (H q), Alternating E ∧ (∀ x, Sign.Skew E (B.gamma x)) ∧
      Sign.Definite E (B.basisOp 1 * B.basisOp 0) := by
  obtain ⟨g,hg,h₀,h₁,hn⟩ := B.metric
  have hu (u) : B.basisOp 0 (B.basisOp 0 u) = u := by
    rw [B.square_basis,B.one,Rat.cast_one,one_smul]
  have hv (u) : B.basisOp 1 (B.basisOp 1 u) = u := by
    rw [B.square_basis,B.two,Rat.cast_one,one_smul]
  refine ⟨alternatingPair g (B.basisOp 0) (B.basisOp 1),
    ⟨pair_rat hg (B.rat 0) (B.rat 1),pair_skew hg h₀ h₁ (B.anti (by decide))⟩,
    ?_,pair_definite hg hu hv⟩
  apply skew_basis B.realBasis
  intro i
  by_cases hi : i = 0
  · rw [hi]
    exact skew_first h₀ (B.anti (by decide : (1 : Fin 6) ≠ 0))
  by_cases hj : i = 1
  · rw [hj]
    exact skew_second h₁ (B.anti (by decide : (0 : Fin 6) ≠ 1))
  exact skew_other (hn i hi hj) (B.anti (Ne.symm hi)) (B.anti (Ne.symm hj))

include B in
theorem polarizable {x y : ℝ ⊗[ℚ] V} (h : UnitPlane q x y) :
    Polarizable (rotation q x y) := by
  obtain ⟨E,hE,hs,hp⟩ := B.form_exists
  apply Polarizable.of_definite hE
  · rw [← genOp_pair B.one]
    intro u v
    change E (B.gamma y (B.gamma x u)) v = -(E u (B.gamma y (B.gamma x v)))
    rw [hs,hs,B.square.anti h.perpendicular v,map_neg,neg_neg]
  · rw [← genOp_pair B.one]
    have e : q.baseChange ℝ (B.realBasis 0) = 1 := by rw [realBasis_value,B.one,Rat.cast_one]
    have e' : q.baseChange ℝ (B.realBasis 1) = 1 := by rw [realBasis_value,B.two,Rat.cast_one]
    exact Sign.all_planes B.square hs e e' (B.realBasis_orthogonal (by decide))
      hp h.first h.second h.perpendicular

end SignatureBasis

end KS

end

end TruthMines.MixedRamification
