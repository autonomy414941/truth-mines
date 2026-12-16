module

public import TruthMines.RecoveringSets.Orientation
public import TruthMines.RecoveringSets.Exposure

/-!
# Bounding the two output entropies with a common covariance

If a bit is absent with probability a, write b for the probability
that both samples miss it. Then both hit it with probability
1−2a+b. The quadratic remainder at one quarter absorbs the
effect of a−1/2, leaving only the covariance b−a².
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω I : Type} [Fintype Ω]

def unions (X : Ω → Finset I) (z : Ω × Ω) := X z.1 ∪ X z.2
def meets (X : Ω → Finset I) (z : Ω × Ω) := X z.1 ∩ X z.2

variable {p : Law Ω} (q : Controlled p) (X : Ω → Finset I)

private theorem absent_union (i : I) :
    q.joint.absent (unions X) i = productMean q.joint (miss X i) := by
  apply q.joint.congr
  intro z _
  by_cases ha : i ∈ X z.1 <;> by_cases hb : i ∈ X z.2 <;>
    simp [unions,miss,off,ha,hb]

private theorem present_meet (i : I) :
    1 - q.joint.absent (meets X) i =
      1 - 2*p.absent X i + productMean q.joint (miss X i) := by
  rw [← Law.mean_hit]
  have he (z : Ω × Ω) : hit i (meets X z) =
      1 - miss X i z.1 - miss X i z.2 + miss X i z.1 * miss X i z.2 := by
    by_cases ha : i ∈ X z.1 <;> by_cases hb : i ∈ X z.2 <;>
      simp [hit,meets,miss,off,ha,hb]
  simp only [he,Law.add,Law.sub,Law.const,q.left (miss X i),q.right (miss X i)]
  change 1 - p.absent X i - p.absent X i + productMean q.joint (miss X i) = _
  ring

private theorem combine {x y a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (he : y = 1 - 2*a + x) :
    binEntropy x + binEntropy y ≤
      2 * (0.562345 + 1.0986*(x-a^2)) := by
  have hh := quarter hy hy'
  rw [he] at hh ⊢
  linarith only [quarter hx hx',hh,sq_nonneg (x-a+1/4),sq_nonneg (a-1/2)]

theorem output_cost (i : I) :
    binEntropy (q.joint.absent (unions X) i) + binEntropy (q.joint.absent (meets X) i) ≤
      2 * (0.562345 + 1.0986/1024 + debit q X i) := by
  have hh := combine (q.joint.absent_nonneg (unions X) i) (q.joint.absent_le (unions X) i)
    (sub_nonneg.mpr (q.joint.absent_le (meets X) i))
    (sub_le_self 1 (q.joint.absent_nonneg (meets X) i)) (a := p.absent X i)
    (by rw [absent_union,present_meet])
  rw [binEntropy_one_sub] at hh
  refine hh.trans_eq ?_
  rw [absent_union]
  unfold debit
  ring

variable [Fintype I]

theorem outputs (hi : Function.Injective X) (hu : UniquePairs (unions X))
    (hm : UniquePairs (meets X)) :
    q.joint.entropy ≤ log 3 + (0.562345 + 1.0986/1024) * Fintype.card I +
      ∑ i, debit q X i := by
  have ha := pair_cost q.joint (unions X) hu (by simpa [unions] using hi)
  have hb := pair_cost q.joint (meets X) hm (by simpa [meets] using hi)
  have hh := sum_le_sum (s := univ) (fun i _ ↦ output_cost q X i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  linarith only [ha,hb,hh,q.joint.info_le_bits (unions X),q.joint.info_le_bits (meets X)]

theorem project [Nonempty Ω] (hi : Function.Injective X) (hu : UniquePairs (unions X))
    (hm : UniquePairs (meets X)) (s : Finset I) :
    2 * log (Fintype.card Ω) + 0.042 * (Law.uniform Ω).info (Law.proj X s) ≤
      log 3 + (0.562345 + 1.0986/1024) * Fintype.card I + 0.01583 * s.card := by
  obtain ⟨r,hr⟩ := coupled X s
  linarith only [hr,outputs r X hi hu hm]


end TruthMines.RecoveringSets
