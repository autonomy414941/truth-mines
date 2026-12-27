module

public import TruthMines.Results.RingSpinMoments.AngularTest
import Mathlib.Tactic.Ring

/-! The radial and angular equations preclude a parallel line, even if the law is chosen separately on the individual exterior. -/
@[expose] public noncomputable section
open Matrix PowerSeries
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma strip_radial (T : MatFn) (hs : ∀ i j, T i j = T j i) (τ ε : Bool) (a b : ℂ)
    (hr : jet (direction ε) (evaluate T coord coord) = 0)
    (hm : jet (direction ε) (evaluate T coord (angular (sign τ))) = 0) :
    let n := direction ε
    let z := a • n + b • tangent τ ε
    X^2 * jet n (pair T z z) = b^2 • jet n (evaluate T (angular (sign τ)) (angular (sign τ))) := by
  dsimp only
  rw [evaluate_jet T (coord_jet _) (coord_jet _)] at hr
  rw [evaluate_jet T (coord_jet _) (angular_jet τ ε)] at hm
  rw [evaluate_jet T (angular_jet τ ε) (angular_jet τ ε),pair_combine T hs]
  simp only [map_add,map_smul,mul_add,mul_smul_comm,hr,hm,smul_zero,zero_add]

lemma RingEnd.no_line (h : RingEnd r H B x d) {A : Potential} (ha : SpinEnd H B A) :
    ¬ ParallelLine A := by
  intro hl
  obtain ⟨τ,ε,a,b,k,hb,he⟩ := ha.proportional hl
  have hm := (h.orthogonal (sign τ)).jet_eq (direction ε)
  have hs := (h.noRadialShift coord).jet_eq (direction ε)
  have ht := (h.noRadialShift (angular (sign τ))).jet_eq (direction ε)
  rw [map_zero] at hm hs ht
  have hH := strip_radial H.coeffs H.symm τ ε a b (h.no_radial ε) hm
  have hB := strip_radial B h.symmetric τ ε a b hs ht
  dsimp only at he hH hB
  rw [he,mul_smul_comm, hB, smul_comm k (b^2)] at hH
  apply h.no_angle τ ε k
  exact (smul_right_injective _ (pow_ne_zero 2 hb)) hH.symm

end Kelvin

end TruthMines.Results.RingSpinMoments
