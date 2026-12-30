module
public import TruthMines.Results.DistributedReadoutBarrier.ChoiKernel
public import TruthMines.Results.DistributedReadoutBarrier.CollapseProof

/-! Turn row symmetries of a unitary gate into the required two-word
chart directly from its raw, filtered and support projectors. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {m k : ℕ} {ε : ℝ} {D : ChoiTest α}


private abbrev Packed (D : ChoiTest α) :=
  Fin D.o × Fin (Fintype.card (Fin D.h × Fin D.t)) × Fin D.i

private def unpack (D : ChoiTest α) : Packed D ≃ α where
  toFun p := D.loc.symm ((Fintype.equivFin _).symm p.2.1,p.1,p.2.2)
  invFun x := ((D.loc x).2.1,Fintype.equivFin _ (D.loc x).1,(D.loc x).2.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem isometry {i : ℕ} (A : Op (Fin i)) (ha : Aᴴ * A = 1) (u : Fin i → ℂ) :
    vectorNormSq (A *ᵥ u) = vectorNormSq u := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ha,
    Matrix.one_mulVec]

omit [Fintype α] [DecidableEq α] in
private theorem terminal_of_gate (hD : D.valid) (a b : Fin D.s) (hab : a ≠ b) :
    ∃ T : Terminal D.o D.i D.h, T.covariant 2 ∧
      (∀ y, T.count y = distinguish a b (D.label y)) ∧
      ∀ y h x, T.U y h x = D.gate y (h,x) := by
  obtain ⟨_,_,_,_,_,_,_,_,hf⟩ := hD
  obtain ⟨π,ω,A,hA,hω,ha,hb,hu⟩ := hf a b hab
  let T : Terminal D.o D.i D.h := ⟨fun y => distinguish a b (D.label y),
    fun y h x => D.gate y (h,x),π,ω,A⟩
  refine ⟨T,⟨isometry A hA,?_,hω,?_⟩,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro y
    change distinguish a b (D.label y) + distinguish a b (D.label (π y)) = 2
    by_cases hay : D.label y = a
    · simp [distinguish,ha,hb,hay,hab]
    · by_cases hby : D.label y = b
      · simp [distinguish,ha,hby,Ne.symm hab]
      · simp [distinguish,ha,hb,hay,hby]
  · intro y h
    funext x
    exact hu y h x

public theorem gate_chart (hD : D.valid) (a b : Fin D.s) (hab : a ≠ b) :
    terminalChart (rowProjector D.pre) (fun p => distinguish a b (D.word p)) 2 id := by
  obtain ⟨T,ht,hw,hU⟩ := terminal_of_gate hD a b hab
  let B : Matrix (Packed D) α ℂ := Matrix.of fun p x => if unpack D p = x then 1 else 0
  have hap (v : α → ℂ) (p : Packed D) : (B *ᵥ v) p = v (unpack D p) := by
    simp [B, Matrix.mulVec, dotProduct, ite_mul]
  refine ⟨D.o,D.i,D.h,_,T,B,ht,?_,?_,?_⟩
  · intro v
    unfold vectorNormSq
    simp_rw [hap]
    exact (unpack D).sum_comp (fun x => ‖v x‖^2)
  · intro p x h
    have he : unpack D p = x := by
      by_contra hn
      simp [B,hn] at h
    subst x
    simp [ChoiTest.word, unpack, hw]
  · intro u hu
    obtain ⟨f,hf⟩ := boundary_expansion hD hu
    refine ⟨fun h z => f h ((Fintype.equivFin _).symm z),?_⟩
    intro y z x
    rw [hap]
    simp_rw [hU]
    exact hf y _ x

@[expose] public def ChoiTest.contact (D : ChoiTest α) : Contact α :=
  ⟨D.s, D.word, D.pass, D.tilt, D.parent, rowProjector D.pre, fun _ => true, 1⟩

public theorem choi_valid (hD : D.valid) : D.contact.valid := by
  have hn := hD.2.2.2.2.2.2.2.1
  refine ⟨row_herm _,row_idem _,row_herm _,row_idem _,one_pos,hn,?_,?_⟩
  · intro v
    simpa only [ChoiTest.contact, vertexFilter, ite_true] using tilted_boundary hD v
  · intro y z hyz
    have h := gate_chart hD y z hyz
    exact ⟨h,h⟩

end
end TruthMines.Results.DistributedReadoutBarrier
