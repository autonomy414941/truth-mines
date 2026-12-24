module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Definiteness

/-!
# Polarizability and rational changes of coordinates
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}

structure Alternating (E : Pairing X) : Prop where
  rat : Rational E
  skew : ∀ u v, E u v = -(E v u)

def Polarizable (J : Module.End ℝ (ℝ ⊗[ℚ] X)) :=
  ∃ E : Pairing X, Alternating E ∧ Sign.Skew E J.dualMap ∧
    ∀ u, u ≠ 0 → 0 < E u (J.dualMap u)

theorem Alternating.smul {E : Pairing X} (h : Alternating E) (c : ℚ) :
    Alternating ((c : ℝ) • E) := by
  constructor
  · intro u v hu hv
    obtain ⟨a,ha⟩ := h.rat _ _ hu hv
    exact ⟨c*a,by simp [ha]⟩
  · intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,h.skew u v,smul_neg]

theorem Polarizable.of_definite {E : Pairing X} (h : Alternating E) (hs : Sign.Skew E J.dualMap)
    (hd : Sign.Definite E J.dualMap) : Polarizable J := by
  obtain ⟨c,hc⟩ := hd
  refine ⟨_,h.smul c,?_,hc⟩
  intro u v
  change (c : ℝ) * E (J.dualMap u) v = -((c : ℝ) * E u (J.dualMap v))
  rw [hs,mul_neg]

theorem Polarizable.transfer (h : Polarizable J) (f : X ≃ₗ[ℚ] Y)
    (he : ∀ u, f.toLinearMap.baseChange ℝ (J u) = K (f.toLinearMap.baseChange ℝ u)) :
    Polarizable K := by
  let L := f.toLinearMap.baseChange ℝ
  let M := f.symm.toLinearMap.baseChange ℝ
  have hinv : L ∘ₗ M = LinearMap.id := by
    unfold L M
    rw [← LinearMap.baseChange_comp,show f.toLinearMap ∘ₗ f.symm.toLinearMap = LinearMap.id by
      apply LinearMap.ext; exact f.apply_symm_apply,LinearMap.baseChange_id]
  have hs (u : Tangent Y) : L.dualMap (K.dualMap u) = J.dualMap (L.dualMap u) := by
    apply LinearMap.ext
    intro v
    exact congrArg u (he v).symm
  have hn (u : Tangent Y) (hu : u ≠ 0) : L.dualMap u ≠ 0 := by
    intro h
    apply hu
    apply LinearMap.ext
    intro v
    have hv : L (M v) = v := DFunLike.congr_fun hinv v
    have hh : u (L (M v)) = 0 := LinearMap.congr_fun h (M v)
    rw [hv] at hh
    exact hh
  obtain ⟨E,hE,hJ,hp⟩ := h
  refine ⟨E.compl₁₂ L.dualMap L.dualMap,⟨?_,fun u v => hE.skew _ _⟩,?_,?_⟩
  · intro u v hu hv
    exact hE.rat _ _ (hu.transpose f.toLinearMap) (hv.transpose f.toLinearMap)
  · intro u v
    rw [LinearMap.compl₁₂_apply,LinearMap.compl₁₂_apply,hs,hs,hJ]
  · intro u hu
    rw [LinearMap.compl₁₂_apply,hs]
    exact hp _ (hn u hu)

end KS

end

end TruthMines.MixedRamification
