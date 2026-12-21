import TruthMines.BellRealignment.Nonlocality
import Mathlib.Tactic.FinCases

/-!
# The cyclic two-qutrit Horodecki states

We use the family in Horodecki, Horodecki and Horodecki,
*Bound entanglement can be activated* (arXiv:quant-ph/9806058,
equation (4)), mixed with white noise. The dual witness shifts the three
diagonal entries of a matrix and fixes all six off-diagonal entries.
-/
noncomputable section
namespace TruthMines.BellRealignment
open Finset Matrix Filter
open scoped BigOperators ComplexOrder ComplexConjugate

/-- Transpose in the second subsystem alone. -/
def pt {A B : Type} (ρ : Bipartite A B) : Bipartite A B :=
  .of fun i j => ρ (i.1,j.2) (j.1,i.2)

namespace Horodecki

abbrev Q := Fin 3

def same (i : Q × Q) : ℂ := if i.1 = i.2 then 1 else 0
def forward (i : Q × Q) : ℂ := if i.1 + 1 = i.2 then 1 else 0
def backward (i : Q × Q) : ℂ := forward i.swap

def core (a : ℝ) : Bipartite Q Q :=
  (2:ℂ) • vecMulVec same (star same) + (a:ℂ) • diagonal forward +
    ((5-a:ℝ):ℂ) • diagonal backward

/-- The state with mixing fraction p of the maximally mixed two-qutrit state. -/
def noisy (a p : ℝ) : Bipartite Q Q :=
  ((p/9:ℝ):ℂ) • 1 + (((1-p)/21:ℝ):ℂ) • core a

private lemma ofReal_nn {t : ℝ} (h : 0 ≤ t) : (0:ℂ) ≤ t :=
  Complex.nonneg_iff.mpr (by simp [h])

private lemma core_psd {a : ℝ} (ha : 3 < a) (ha' : a ≤ 4) : (core a).PosSemidef := by
  have hf : (diagonal forward).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => by unfold forward; split <;> simp
  have hb : (diagonal backward).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => by unfold backward forward; split <;> simp
  exact (((posSemidef_vecMulVec_self_star same).smul (by norm_num : (0:ℂ) ≤ 2)).add
    (hf.smul (ofReal_nn (by linarith : 0 ≤ a)))).add
    (hb.smul (ofReal_nn (by linarith : 0 ≤ 5-a)))

private lemma core_trace (a : ℝ) : (core a).trace = 21 := by
  simp only [core, trace_add, trace_smul, trace_vecMulVec, trace_diagonal, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [same, forward, backward]
  ring

theorem state {a p : ℝ} (ha : 3 < a) (ha' : a ≤ 4) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    State (noisy a p) := by
  constructor
  · exact (PosSemidef.one.smul (ofReal_nn (by positivity : 0 ≤ p/9))).add
      ((core_psd ha ha').smul (ofReal_nn (by linarith : 0 ≤ (1-p)/21)))
  · norm_num [noisy, trace_add, trace_smul, trace_one, core_trace, Fintype.card_prod, Q]

theorem full_rank {a p : ℝ} (ha : 3 < a) (ha' : a ≤ 4) (hp : 0 < p) (hp' : p ≤ 1) :
    (noisy a p).PosDef := by
  have h : (0:ℂ) < ((p/9:ℝ):ℂ) := Complex.pos_iff.mpr (by simp [hp])
  exact (PosDef.one.smul h).add_posSemidef
    ((core_psd ha ha').smul (ofReal_nn (by linarith : 0 ≤ (1-p)/21)))

private def pair (k : Q) (b c : ℂ) (i : Q × Q) : ℂ :=
  if i = (k,k+1) then b else if i = (k+1,k) then c else 0

private def pairs (b c : ℂ) : Bipartite Q Q :=
  ∑ k, vecMulVec (pair k b c) (star (pair k b c))

private lemma pairs_psd (b c : ℂ) : (pairs b c).PosSemidef := by
  unfold pairs
  rw [Fin.sum_univ_three]
  exact ((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).add
    (posSemidef_vecMulVec_self_star _)

-- Each off-diagonal pair has block [[a,2],[2,5-a]], a convex combination
-- of the rank-one blocks at a = 1 and a = 4.
set_option maxHeartbeats 1200000 in
private lemma block_decomposition (a : ℝ) :
    pt (core a) = (2:ℂ) • diagonal same +
      (((a-1)/3:ℝ):ℂ) • pairs 2 1 + (((4-a)/3:ℝ):ℂ) • pairs 1 2 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt, core, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pairs,
    Fin.sum_univ_three, vecMulVec_apply, diagonal_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [same, forward, backward, pair]
  all_goals ring

private lemma pt_core {a : ℝ} (ha : 3 < a) (ha' : a ≤ 4) : (pt (core a)).PosSemidef := by
  rw [block_decomposition]
  have h : (diagonal same).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => by unfold same; split <;> simp
  exact ((h.smul (by norm_num : (0:ℂ) ≤ 2)).add
    ((pairs_psd 2 1).smul (ofReal_nn (by linarith : 0 ≤ (a-1)/3)))).add
    ((pairs_psd 1 2).smul (ofReal_nn (by linarith : 0 ≤ (4-a)/3)))

theorem ppt {a p : ℝ} (ha : 3 < a) (ha' : a ≤ 4) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (pt (noisy a p)).PosSemidef := by
  have he : pt (noisy a p) =
      ((p/9:ℝ):ℂ) • 1 + (((1-p)/21:ℝ):ℂ) • pt (core a) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [noisy, pt, Matrix.one_apply, eq_comm (a := l)]
  rw [he]
  exact (PosSemidef.one.smul (ofReal_nn (by positivity : 0 ≤ p/9))).add
    ((pt_core ha ha').smul (ofReal_nn (by linarith : 0 ≤ (1-p)/21)))

def shift (i : Q × Q) : Q × Q :=
  if i.1 = i.2 then (i.1 + 1, i.2 + 1) else i

def test : Witness Q Q := fun i j => if shift i = j then 1 else 0

private theorem unitary : Contraction test := by
  have hb : Function.Bijective shift := by decide
  intro v
  have he (i : Q × Q) : contract test v i = v (shift i) := by
    simp [contract, test, ite_mul]
  simp only [he]
  exact le_of_eq ((Equiv.ofBijective shift hb).sum_comp (fun i => ‖v i‖ ^ 2))

private theorem pairing (a p : ℝ) :
    score (noisy a p) test = ((p / 3 + (1-p) * (4+a) / 7 : ℝ) : ℂ) := by
  have he : score (noisy a p) test = ∑ i, realign (noisy a p) i (shift i) := by
    simp [score, test, ite_mul]
  rw [he]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, realign, shift, noisy,
    Matrix.one_apply, core, diagonal_apply, vecMulVec, same, forward, backward]
  ring

/-- Every member of the bound-entangled interval, with a positive margin
for white noise, violates a Bell inequality on all sufficiently large powers. -/
theorem horodecki_nonlocality {a p : ℝ} (ha : 3 < a) (ha' : a ≤ 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hgap : (5 + 3*a) * p < 3 * (a-3)) :
    State (noisy a p) ∧ (pt (noisy a p)).PosSemidef ∧
    (0 < p → (noisy a p).PosDef) ∧
    ∀ᶠ n : ℕ in atTop, Violates (copies (noisy a p) n) := by
  have hs := state ha ha' hp hp'
  refine ⟨hs, ppt ha ha' hp hp', fun h => full_rank ha ha' h hp',
    realignment_nonlocality hs ⟨test, unitary, ?_⟩⟩
  rw [hs.2, pairing, Complex.norm_real, Real.norm_eq_abs, Complex.one_re]
  exact lt_of_lt_of_le (by linarith : 1 < p / 3 + (1-p) * (4+a) / 7) (le_abs_self _)

end Horodecki
end TruthMines.BellRealignment
