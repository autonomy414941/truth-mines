module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Reversal
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Represents

/-!
# Independence of the full Kuga–Satake class from the real multiplication twist

The test is on the product of a fixed manifold X with the two
projective tori. The surface classes and the input vectors remain
fixed. The result includes existence of projective presentations
of both factors, given a polarizable weight-one structure on one side.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct
open Module

attribute [local instance] torusChartedSpace torus_isRealManifold
attribute [local instance] closedGroup

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}
  {x y : ℝ ⊗[ℚ] V} {t : ℝ}

variable [FiniteDimensional ℚ V] {v w : V} {B : Module.End ℚ V}
variable {T X : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace X] [ChartedSpace T X] [IsManifold 𝓘(ℝ, T) ∞ X] [FiniteDimensional ℝ T]
variable {I S : Type} [Fintype I] [Fintype S]
  (P : Coordinates I X) (β : S → DR T X 2) (z : S → V)
attribute [local instance] finite_even


theorem Twists.pull (h : Twists q r D C B d) (hv : q v ≠ 0) (hw : r w ≠ 0)
    (ht : t^2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x)
    (hy : D.baseChange ℝ y = t • y) (hxy : UnitPlane q x y)
    {a : ℝ} (ha : 0 < a) {x' y' : ℝ ⊗[ℚ] V}
    (hx' : a • x' = x) (hy' : a • y' = y) (hr : UnitPlane r x' y')
    (M : Marking (H q) (rotation q x y)) (N : Marking (H r) (rotation r x' y')) :
    Represents N P β (fun i => κ r w (z i)) → Represents M P β (fun i => κ q v (z i)) := by
  obtain ⟨c,hc,hu,p₁,p₂,q₁,q₂,hp₁,hp₂,hq₁,hq₂,he⟩ := h.maps hv hw ht hx hy hxy
  have hac : c*a = 1 := by
    apply scaled_unit hr (mul_pos hc ha)
    rwa [mul_smul,mul_smul,hx',hy']
  have hcx : c • x = x' := by rw [← hx',smul_smul,hac,one_smul]
  have hcy : c • y = y' := by rw [← hy',smul_smul,hac,one_smul]
  rw [hcx,hcy] at hp₁ hp₂ hq₁ hq₂
  intro hn
  simp only [he]
  exact (hn.map M hp₁ hq₁).add (hn.map M hp₂ hq₂)

theorem Twists.period (h : Twists q r D C B d) (hv : q v ≠ 0) (hw : r w ≠ 0)
    (ht : t^2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x)
    (hy : D.baseChange ℝ y = t • y) (hxy : UnitPlane q x y)
    (hp : Polarizable (rotation q x y)) :
    ∃ c : ℝ, 0 < c ∧ UnitPlane r (c • x) (c • y) ∧
      Nonempty (Marking (H q) (rotation q x y)) ∧
      Nonempty (Marking (H r) (rotation r (c • x) (c • y))) ∧
      ∀ (M : Marking (H q) (rotation q x y)) (N : Marking (H r) (rotation r (c • x) (c • y))),
      Represents M P β (fun i => κ q v (z i)) ↔ Represents N P β (fun i => κ r w (z i)) := by
  obtain ⟨i,_,_,_,_,_,he⟩ := h.forward.compares h.backward h.left h.right h.pos hv hw
  obtain ⟨c,hc,hr,hi,_⟩ := he x y t ht hx hy hxy
  refine ⟨c,hc,hr,exists_marking hxy.complex_structure hp,
    exists_marking hr.complex_structure (hp.transfer i hi),fun M N => ⟨?_,?_⟩⟩
  · exact h.flip.pull P β z hw hv ht (by rw [map_smul,hx,smul_comm c t])
      (by rw [map_smul,hy,smul_comm c t]) hr hc rfl rfl hxy N M
  · exact h.pull P β z hv hw ht hx hy hxy (inv_pos.mpr hc)
      (inv_smul_smul₀ hc.ne' x) (inv_smul_smul₀ hc.ne' y) hr M N

end

end TruthMines.ElevenTwist
