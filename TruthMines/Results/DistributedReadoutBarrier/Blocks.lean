module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout

/-!
# Compression to a pair of records

The compressed check either vanishes, or is literally the lift of an operator
on the inspected private qubits. No assumption that the check is diagonal.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {W : Network n b d c q} {A : Instance n}
  {H : Op (Space b d c q)} {V : View b c q}

@[expose] public def pin (b d : ℕ) (y : Data c) (v : Data q → ℂ) : Space b d c q → ℂ :=
  fun p => if p.1 = 0 ∧ p.2.1 = y then v p.2.2 else 0

public theorem unit_candidate (hW : W.realizes A) : vectorNormSq W.candidate = 1 := by
  have he := hW.2.2.2.2.1 0 0
  unfold vectorNormSq at *
  rw [← he]
  simp [Network.candidate, Fintype.sum_prod_type, ite_and, apply_ite, sum_ite_irrel]

@[expose] public def block (H : Op (Space b d c q)) (y w : Data c) : Op (Data q) :=
  Matrix.of fun z u => H (0,y,z) (0,w,u)

public theorem pin_overlap (H : Op (Space b d c q)) (y w : Data c) (v u : Data q → ℂ) :
    overlap (pin b d y v) (H *ᵥ pin b d w u) =
      overlap v (block H y w *ᵥ u) := by
  simp [overlap, pin, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_and,
    apply_ite, ite_mul, sum_ite_irrel, block]

public theorem local_block (hV : V.supports H) (y w : Data c) :
    ∃ P : Op (On V.qubits), block H y w = lift V.qubits P := by
  obtain ⟨M,hM⟩ := hV
  by_cases he : sameOff V.reads y w
  · refine ⟨M (part V.groups 0) (part V.reads y) (part V.groups 0) (part V.reads w), ?_⟩
    ext z u
    exact (hM 0 y z 0 w u).trans (ite_eq_left ⟨fun _ _ => rfl,he⟩)
  · refine ⟨0,?_⟩
    ext z u
    rw [block, Matrix.of_apply, hM, ite_eq_right (fun h => he h.2)]
    simp [lift, inflate]

public theorem distinct_zero (hV : V.supports H) (hp : W.privateOn V.qubits)
    (hn : 0 < W.noise) (x : Input n) {y w : Data c} (hy : y ≠ w) :
    overlap (pin b d y (W.hidden x y)) (H *ᵥ pin b d w (W.hidden x w)) = 0 := by
  obtain ⟨P,hP⟩ := local_block hV y w
  rw [pin_overlap, hP]
  exact (hp P).2 hn x y w hy

public theorem diagonal_equal (hV : V.supports H) (hp : W.privateOn V.qubits)
    (x : Input n) (y : Data c) (hy : ∀ i ∈ V.reads, y i = 0) :
    energy H (pin b d y (W.hidden x y)) = energy H W.candidate := by
  have eq : block H y y = block H 0 0 := by
    obtain ⟨M,hM⟩ := hV
    have h0 : part V.reads y = part V.reads (0 : Data c) := funext fun i => hy i i.2
    have hdiag (v : Data c) (z u : Data q) :
        block H v v z u =
          lift V.qubits (M (part V.groups 0) (part V.reads v)
            (part V.groups 0) (part V.reads v)) z u :=
      (hM 0 v z 0 v u).trans (ite_eq_left ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
    ext z u
    rw [hdiag, hdiag, h0]
  obtain ⟨P,hP⟩ := local_block hV 0 0
  have hc : W.candidate = pin b d 0 (W.hidden 0 0) := rfl
  unfold energy
  rw [hc, pin_overlap, pin_overlap, eq, hP, (hp P).1]

end
end TruthMines.Results.DistributedReadoutBarrier
