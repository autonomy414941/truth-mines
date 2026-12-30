module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TruthMines.Results.SlicingSharpness.Cloud

/-!
# Joining probability laws in translated boxes
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Probability.ProbabilityMixtures

namespace Sharp

/-- A law with a specified measurable carrier. -/
structure Law (d : ℕ) where
  μ : Measure (Space d)
  prob : IsProbabilityMeasure μ
  region : Set (Space d)
  meas : MeasurableSet region
  full : ∀ᵐ x ∂μ, x ∈ region

attribute [instance] Law.prob

variable {d : ℕ}

def atom (x : Space d) : Law d :=
  ⟨Measure.dirac x, inferInstance, {x}, measurableSet_singleton _, by simp⟩

def join (P Q : Law d) (v : Space d) : Law d where
  μ := half P.μ (Q.μ.map (· + v))
  prob := by
    have : IsProbabilityMeasure (Q.μ.map (· + v)) := ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩
    infer_instance
  region := P.region ∪ (fun x => x-v) ⁻¹' Q.region
  meas := P.meas.union (Q.meas.preimage (by fun_prop))
  full := by
    apply SlicingSharpness.ae_half
    · filter_upwards [P.full] with x hx using Or.inl hx
    apply ae_map_iff (by fun_prop) (P.meas.union (Q.meas.preimage (by fun_prop))) |>.mpr
    filter_upwards [Q.full] with x hx using Or.inr (by simpa using hx)

lemma join_cases {P Q : Law d} {v x : Space d} (h : x ∈ (join P Q v).region) :
    x ∈ P.region ∨ ∃ y ∈ Q.region, x = y+v := by
  rcases h with h|h
  · exact Or.inl h
  exact Or.inr ⟨x-v,h,(sub_add_cancel ..).symm⟩

lemma exp_int (P : Measure (Space d)) [IsFiniteMeasure P] (ξ : Space d) :
    Integrable (fun x => Complex.exp (↑⟪x,ξ⟫ * Complex.I)) P :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

lemma char_join (P Q : Law d) (v ξ : Space d) :
    charFun (join P Q v).μ ξ =
      (charFun P.μ ξ + charFun Q.μ ξ * Complex.exp (↑⟪v,ξ⟫ * Complex.I)) / 2 := by
  change charFun (half P.μ (Q.μ.map (· + v))) ξ = _
  rw [← charFun_map_add_const,half,charFun_apply,integral_smul_measure,
    integral_add_measure (exp_int _ _) (exp_int _ _)]
  simp only [charFun_apply,ENNReal.toReal_inv,ENNReal.toReal_ofNat,Complex.real_smul]
  push_cast
  ring

structure Pair (d : ℕ) where
  l : Law d
  r : Law d

def Pair.flip (P : Pair d) : Pair d := ⟨P.r,P.l⟩

def attach (P Q : Pair d) (v : Space d) : Pair d := ⟨join P.l Q.l v,join P.r Q.r v⟩

def Pair.diff (P : Pair d) (ξ : Space d) := charFun P.l.μ ξ - charFun P.r.μ ξ

lemma flip_diff (P : Pair d) (ξ : Space d) : P.flip.diff ξ = -P.diff ξ := neg_sub .. |>.symm

lemma attach_diff (P Q : Pair d) (v ξ : Space d) :
    (attach P Q v).diff ξ =
      (P.diff ξ + Q.diff ξ * Complex.exp (↑⟪v,ξ⟫ * Complex.I)) / 2 := by
  simp only [Pair.diff,attach,char_join]
  ring

end Sharp

end TruthMines.FourierTransport
