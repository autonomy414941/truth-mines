module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Noisy
public import TruthMines.Results.DistributedReadoutBarrier.Privacy

/-! The private encoding has scalar compression on every visible operator. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


private theorem id_norm {α : Type} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    energy 1 v = vectorNormSq v := by
  unfold energy overlap vectorNormSq dotProduct
  rw [Matrix.one_mulVec, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem pin_norm (v : Data q → ℂ) :
    vectorNormSq (pin b d (0 : Data c) v) = vectorNormSq v := by
  simp [pin, vectorNormSq, Fintype.sum_prod_type, ite_and, apply_ite, sum_ite_irrel]

private theorem embed_sum (R : Run ι b d c q) (u : ι × Data c → ℂ) :
    R.embed u = ∑ i, u i • pin b d (0 : Data c) (R.code i) := by
  funext p
  simp [Run.embed, pin, Finset.sum_apply, mul_ite, sum_ite_irrel]

public theorem embed_norm (hR : R.valid) (u : ι × Data c → ℂ) :
    vectorNormSq (R.embed u) = vectorNormSq u := by
  rw [← id_norm, embed_sum]
  rw [diagonal_sum]
  · simp_rw [id_norm, pin_norm, hR.2.2.2.2.2.1, mul_one]
    rfl
  · intro x y hxy _ _
    rw [Matrix.one_mulVec]
    have he : overlap (R.code x) (R.code y) = 0 := hR.2.2.2.2.2.2.1 x y hxy
    simp [pin, overlap, dotProduct, Fintype.sum_prod_type, ite_and, apply_ite,
      ite_mul, sum_ite_irrel] at he ⊢
    exact he

omit [Fintype ι] in
public theorem private_cross (hs : V.supports H) (hc : R.corrects V.qubits)
    {i j : ι × Data c} (hij : i ≠ j) (y w : Data c) :
    overlap (pin b d y (R.code i)) (H *ᵥ pin b d w (R.code j)) = 0 := by
  obtain ⟨P,hP⟩ := local_block hs y w
  obtain ⟨a,_,h⟩ := hc P
  rw [pin_overlap, hP]
  exact h i j hij

omit [Fintype ι] in
public theorem private_diag (hs : V.supports H) (hc : R.corrects V.qubits)
    (i j : ι × Data c) {y : Data c} (hy : ∀ k ∈ V.reads, y k = 0) :
    energy H (pin b d y (R.code i)) = energy H (pin b d (0 : Data c) (R.code j)) := by
  have eq : block H y y = block H 0 0 := by
    obtain ⟨M,hM⟩ := hs
    have h0 : part V.reads y = part V.reads (0 : Data c) := funext fun k => hy k k.2
    have di (v : Data c) (z u : Data q) :
        block H v v z u =
          lift V.qubits (M (part V.groups 0) (part V.reads v)
            (part V.groups 0) (part V.reads v)) z u :=
      (hM 0 v z 0 v u).trans (ite_eq_left ⟨fun _ _ => rfl,fun _ _ => rfl⟩)
    ext z u
    rw [di, di, h0]
  obtain ⟨P,hP⟩ := local_block hs 0 0
  obtain ⟨a,h,_⟩ := hc P
  unfold energy
  rw [pin_overlap, pin_overlap, eq, hP, h i, h j]

public theorem embed_energy (hs : V.supports H) (hc : R.corrects V.qubits)
    (j : ι × Data c) (u : ι × Data c → ℂ) :
    energy H (R.embed u) =
      energy H (pin b d (0 : Data c) (R.code j)) * vectorNormSq u := by
  rw [embed_sum, diagonal_sum _ _ _ (fun _ _ h _ _ => private_cross hs hc h 0 0)]
  unfold vectorNormSq
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [private_diag hs hc i j (y := 0) (fun _ _ => rfl), mul_comm]

end
end TruthMines.Results.DistributedReadoutBarrier
