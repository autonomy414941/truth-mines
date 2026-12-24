module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Shift
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Dual

/-!
# Two fixed pairs of rational maps for all weight-two inputs

There is no change of input on the weight-two side. The only
arithmetic data used in this step are the common real multiplication
and the expansion of the multiplier in that quadratic algebra.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}
  {x y : ℝ ⊗[ℚ] V} {t : ℝ}


open Module

/-- Two pairs of maps on weight one realizing the full comparison. -/
theorem two_maps {v w : V} (h : RM r D d) (hw : r w ≠ 0)
    (e : Compares q r D C d v w) (hc : ∃ a b : ℚ, ∀ z, C z = a • z + b • D z)
    (ht : t^2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x)
    (hy : D.baseChange ℝ y = t • y) (hxy : UnitPlane q x y) :
    ∃ c : ℝ, 0 < c ∧ UnitPlane r (c • x) (c • y) ∧
    ∃ (p₁ p₂ : H r →ₗ[ℚ] H q) (q₁ q₂ : H q →ₗ[ℚ] H r),
      Compatible (rotation r (c • x) (c • y)) (rotation q x y) p₁ ∧
      Compatible (rotation r (c • x) (c • y)) (rotation q x y) p₂ ∧
      Compatible (rotation q x y) (rotation r (c • x) (c • y)) q₁ ∧
      Compatible (rotation q x y) (rotation r (c • x) (c • y)) q₂ ∧
      ∀ z : V, κ q v z =
        p₁ ∘ₗ κ r w z ∘ₗ q₁ + p₂ ∘ₗ κ r w z ∘ₗ q₂ := by
  obtain ⟨_,j,p,n,_,he,hP⟩ := e
  obtain ⟨a,b,hc⟩ := hc
  obtain ⟨c,hpos,hR,_,hj,hp,hn⟩ := hP x y t ht hx hy hxy
  let R := rotation r (c • x) (c • y)
  let Q := rotation q x y
  have h₁ : Compatible R Q j.symm.toLinearMap := hj
  have h₂ : Compatible Q R p := hp
  have h₃ : Compatible Q R n := hn
  have hx' : D.baseChange ℝ (c • x) = t • c • x := by rw [map_smul,hx,smul_comm]
  have hy' : D.baseChange ℝ (c • y) = t • c • y := by rw [map_smul,hy,smul_comm]
  have hi : Compatible R R (input h) := fixed_complex h (input_fixed h) ht hx' hy'
  have ho : Compatible R R (output h w) := fixed_complex h (output_fixed h w) ht hx' hy'
  refine ⟨c,hpos,hR,j.symm.toLinearMap,j.symm.toLinearMap ∘ₗ (b • output h w),
    p + a • n,input h ∘ₗ n, h₁,h₁.comp (ho.smul b), h₂.add (h₃.smul a),hi.comp h₃,?_⟩
  intro z
  apply LinearMap.ext
  intro u
  rw [he,shifted h hw hc,map_add]
  rfl

end

end TruthMines.ElevenTwist
