module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.ContactBound
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both spectral bounds use the full physical tensor space. The upper
bound requires only an accepting basis string for all output tests. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G : Op α} {s k m : ℕ} {ε : ℝ}
  {D : Contact α}


public theorem paired_from_bound (ε : ℝ) (C : Fin m → Contact α) (p : Fin m → ℝ)
    (hc : ∀ i v, (1-ε) * vectorNormSq v ≤ energy (C i).prop v + energy (C i).output v)
    (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (v : α → ℂ) :
    (1-ε)/2 * vectorNormSq v ≤ energy (paired C p) v := by
  rw [paired, energy_weighted]
  apply le_trans (b := ∑ i, p i/2 * ((1-ε) * vectorNormSq v))
  · rw [← sum_mul, ← sum_div, hn]
    exact le_of_eq (by ring)
  apply sum_le_sum
  intro i _
  rw [output_pair_energy]
  exact mul_le_mul_of_nonneg_left (hc i v)
    (div_nonneg (hp i) (by norm_num))

public theorem paired_lower (he : 0 < ε) (C : Fin m → Contact α) (p : Fin m → ℝ)
    (hc : ∀ i, (C i).valid ∧ (C i).small ε) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (v : α → ℂ) :
    (1-ε)/2 * vectorNormSq v ≤ energy (paired C p) v :=
  paired_from_bound ε C p (fun i => contact_bound he (hc i).1 (hc i).2) hp hn v

public theorem paired_upper (C : Fin m → Contact α) (p : Fin m → ℝ)
    (hc : ∀ i, (C i).prop.IsHermitian ∧ (C i).prop * (C i).prop = (C i).prop)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∃ x, ∀ i, (C i).accepts x) :
    ∃ u, vectorNormSq u = 1 ∧ energy (paired C p) u ≤ 1/2 := by
  classical
  obtain ⟨x,hx⟩ := hx
  let u := fun t : α => if t = x then (1:ℂ) else 0
  have hu : vectorNormSq u = 1 := by
    simp [u,vectorNormSq,apply_ite]
  refine ⟨u,hu,?_⟩
  rw [paired, energy_weighted]
  apply le_trans (b := ∑ i, p i / 2) _ (le_of_eq (by rw [← sum_div, hn]))
  apply sum_le_sum
  intro i _
  have hz : energy (C i).output u = 0 := by
    rw [output_energy]
    apply sum_eq_zero
    intro y _
    by_cases h : y = x
    · subst y
      exact ite_eq_left (hx i)
    · simp [u,h]
  rw [output_pair_energy, hz, add_zero]
  exact mul_le_of_le_one_right (div_nonneg (hp i) (by norm_num))
    (((projection_effect (hc i).1 (hc i).2).2 u).2.trans_eq hu)

public theorem collapse_verified : Claim.report_collapse := by
  intro α _ m C p ε he hc hp hn hx
  exact ⟨paired_lower he C p hc hp hn,
    paired_upper C p (fun i => ⟨(hc i).1.1,(hc i).1.2.1⟩) hp hn hx⟩

omit [Fintype α] in
public theorem many_small (h : D.many k) : D.small ((2:ℝ)^k)⁻¹ := by
  obtain ⟨hc,y,hy,hl⟩ := h
  have hpow : ((2:ℝ)^k)^2 ≤ (D.symbols : ℝ) := by
    rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast hc
  rw [Contact.small, hy, sum_singleton, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
  apply le_trans (b := ∑ _z : Fin D.symbols, ‖D.tilt y‖^2)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hl z) _

public theorem or_collapse_verified : Claim.or_collapse := by
  intro α β _ _ m n k Y N p q hY hp hp' hN hq hq' hx v hv
  obtain ⟨u,hu,hn⟩ := paired_upper N q hN hq hq' hx
  have hy := paired_lower (show 0 < ((2:ℝ)^k)⁻¹ by positivity) Y p
    (fun i => ⟨(hY i).1, many_small (hY i).2⟩) hp hp' v
  rw [hv, mul_one] at hy
  refine ⟨u,hu,hn.trans ?_⟩
  rw [pow_succ, one_div, one_div, mul_inv_rev]
  linarith

end
end TruthMines.Results.DistributedReadoutBarrier
