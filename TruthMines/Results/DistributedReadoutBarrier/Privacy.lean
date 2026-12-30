module
public import TruthMines.Results.DistributedReadoutBarrier.History
public import TruthMines.Results.DistributedReadoutBarrier.Blocks
public import TruthMines.Results.DistributedReadoutBarrier.Readout

/-!
# The zero-record lower bound

Local privacy suppresses cross terms between different clean records, including
ones differing only on inspected bits. Keep just the nonnegative diagonal
terms whose inspected bits are zero. Together they weigh (1 - γ)^s.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {W : Network n b d c q} {A : Instance n}
  {H : Op (Space b d c q)} {V : View b c q}

private theorem diagonal_sum {ι α : Type} [Fintype ι] [Fintype α]
    (L : Op ι) (v : α → ι → ℂ) (r : α → ℂ)
    (hc : ∀ i j, i ≠ j → r i ≠ 0 → r j ≠ 0 → overlap (v i) (L *ᵥ v j) = 0) :
    energy L (∑ i, r i • v i) = ∑ i, ‖r i‖^2 * energy L (v i) := by
  classical
  unfold energy overlap
  rw [star_sum, sum_dotProduct, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mulVec_sum, dotProduct_sum, sum_eq_single i]
  · rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro j _ h
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    by_cases hi : r i = 0
    · simp [hi]
    by_cases hj : r j = 0
    · simp [hj]
    have he := hc i j h.symm hi hj
    unfold overlap at he
    rw [he, mul_zero, mul_zero]
  · simp

private theorem clean_energy (hW : W.realizes A) (hV : V.supports H)
    (hp : W.privateOn V.qubits) (a : Bias c) (x : Input n) :
    energy H (W.clean V a x) =
      ∑ y : Data c, ‖tilt a V.reads y * W.readAmp A x y‖^2 *
        energy H (pin b d y (W.hidden x y)) := by
  have hdec : W.clean V a x = ∑ y : Data c,
      (tilt a V.reads y * W.readAmp A x y) • pin b d y (W.hidden x y) := by
    funext p
    rcases p with ⟨f,y,z⟩
    by_cases hf : f = 0
    · subst f
      simp [Network.clean, Finset.sum_apply, pin, mul_ite, hW.2.2.2.2.2, mul_assoc]
    · simp [Network.clean, Finset.sum_apply, pin, hf]
  rw [hdec]
  refine diagonal_sum H (fun y => pin b d y (W.hidden x y))
    (fun y => tilt a V.reads y * W.readAmp A x y) ?_
  intro y w hyw hy hw
  rcases hW.1.eq_or_lt with h | h
  · have ey := deterministic_read h.symm x y (right_ne_zero_of_mul hy)
    have ew := deterministic_read h.symm x w (right_ne_zero_of_mul hw)
    exact (hyw (ey.trans ew.symm)).elim
  · exact distinct_zero hV hp h x hyw

public theorem clean_lower (hW : W.realizes A) (he : effect H) (hV : V.supports H)
    (hp : W.privateOn V.qubits) (a : Bias c) (x : Input n)
    (hx : ∀ i ∈ V.reads, W.sent A x i = 0) :
    (1-W.noise)^V.reads.card * energy H W.candidate ≤ energy H (W.clean V a x) := by
  rw [clean_energy hW hV hp, ← zero_record_mass hW x _ hx, sum_mul]
  apply sum_le_sum
  intro y _
  split
  · next hy =>
      have h1 : tilt a V.reads y = 1 := by
        apply prod_eq_one
        intro i hi
        rw [ite_eq_left (hy i hi)]
      rw [h1, one_mul, diagonal_equal hV hp x y hy]
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg _) (he.2 _).1

end
end TruthMines.Results.DistributedReadoutBarrier
