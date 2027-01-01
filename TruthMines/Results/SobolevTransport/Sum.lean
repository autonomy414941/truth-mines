module

public import TruthMines.Results.SobolevTransport.Spectrum

/-!
# The square-sum budget pays for all scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (size total total_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.WeightedFourier

open Finset

variable {d k : ℕ} {h p a b u D F K L : ℝ} {μ ν : Measure (Space d)}
  {W : WeightedFourier.Profile}

lemma twice_power (hF : 0 < F) (u : ℝ) :
    F^(2*(1+u)) = (F * F^u)^2 := by
  rw [mul_comm,show F^((1+u)*2) = (F^(1+u))^2 by
    simpa using Real.rpow_mul_natCast hF.le (1+u) 2,Real.rpow_add hF,Real.rpow_one]

lemma Budget.balance (C : Budget W b u D F k) :
    (D/F^u)^2 / F * squares W b u k ≤ F := by
  have hf := C.pos
  have he := C.bound
  rw [twice_power hf,mul_pow] at he
  rw [div_pow]
  field_simp
  nlinarith only [he]

lemma Budget.total_charge (C : Budget W b (a/p) D F k)
    (H : Energy μ ν h D) (hD : 0 < D) (ha : 0 < a) (hK : 0 < K) (hL : 0 < L)
    (N : ℕ) :
    (∑ i ∈ range (N+1), charge W μ ν h p b a D F K k (size L i)) ≤
      K * (4 + total a) * F := by
  have hf := C.pos
  have hs := W.accumulate_sum p k (z := fun j => weight W b (a/p) j ^ 2)
    (fun _ => sq_nonneg _) hf ha hL N
  simp only [charge,sum_add_distrib,div_pow,← Finset.sum_div,← Finset.mul_sum]
  have hv : (∑ i ∈ range (N+1), level μ ν h (size L i) ^ 2) / D^2 ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (H.sum_sq hL N)
  have hc := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (D/F^(a/p))^2 / F))
  rw [← mul_assoc] at hc
  replace hc := hc.trans (mul_le_mul_of_nonneg_right C.balance (total_pos ha).le)
  rw [div_pow] at hc
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hv hf.le) hc) hK.le).trans_eq ?_
  ring

end TruthMines.SobolevTransport
