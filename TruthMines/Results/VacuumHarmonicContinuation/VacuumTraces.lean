module

public import TruthMines.Results.VacuumHarmonicContinuation.ParallelLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Einstein contraction and differential Bianchi on the differentiated arrays -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

lemma zero_pair {B : Arr 2} (hz : ∀ i j : Idx, B ![i,j] = 0) : B = 0 := by
  funext I
  have h : I = ![I 0,I 1] := by funext k; fin_cases k <;> rfl
  rw [h]
  exact hz _ _

theorem ricci_zero (h : Region g U) (hp : p ∈ U) : crossTr (field g 0 p) = 0 := by
  apply zero_pair
  intro i j
  have hz : ∑ a, ∑ b, eta a b * entries (field g 0 p) a i b j = 0 :=
    (h.equations_view hp (h.jet_equations hp)).div ![i,j]
  simp only [eta,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hz
  exact hz

theorem ricci_row (h : Region g U) (hp : p ∈ U) (a : Idx) :
    crossTr (row (field g 1 p) a) = 0 :=
  para_cross.row_zero h hp (A := field g 0) (B := field g 1)
    (fun _ hq => stepW h hq 0) (fun _ hq => ricci_zero h hq) a

theorem ricci_slice (h : Region g U) (hp : p ∈ U) (a b : Idx) :
    crossTr (slice (field g 2 p) a b) = 0 :=
  para_cross.slice_zero h hp (A := field g 0) (B := field g 1) (C := field g 2)
    (fun _ hq => stepW h hq 0) (stepW h hp 1) (fun _ hq => ricci_zero h hq) a b

theorem bend_ricci (h : Region g U) (hp : p ∈ U) (b j : Idx) :
    ∑ a, sign a * bend (entries (field g 0 p)) a b a j = 0 := by
  have hz : ∑ a, sign a * entries (field g 0 p) a j a b = 0 :=
    congrFun (ricci_zero h hp) ![j,b]
  trans sign j * ∑ a, sign a * entries (field g 0 p) a j a b
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold bend
    rw [(h.field_sym hp).left j a]
    ring
  rw [hz,mul_zero]

theorem bend_bianchi (h : Region g U) (hp : p ∈ U) (b i j : Idx) :
    ∑ a, sign a * bend (entries (row (field g 1 p) a)) a b i j = 0 := by
  have hz : ∑ a, ∑ c, eta a c * entries (row (field g 1 p) a) j i c b = 0 :=
    (h.equations_view hp (h.diff_equations hp)).div ![j,i,b]
  simp only [eta,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hz
  unfold bend
  simp_rw [mul_left_comm (sign _) (-sign j),← Finset.mul_sum,hz,mul_zero]

theorem twist_one (W : Arr 4) (A : Arr 1) (i j k : Idx) :
    twist W A ![i,j,k] = ∑ l, bend (entries W) i j k l * A ![l] := by
  change twist W A (Fin.cons i (Fin.cons j ![k])) = _
  rw [twist_head]
  have hh (l : Idx) : Function.update ![k] 0 l = ![l] := by funext x; fin_cases x; simp
  simp [slots,hh]

theorem twist_two (W : Arr 4) (A : Arr 2) (i j k l : Idx) :
    twist W A ![i,j,k,l] = (∑ a, bend (entries W) i j k a * A ![a,l]) +
      ∑ a, bend (entries W) i j l a * A ![k,a] := by
  change twist W A (Fin.cons i (Fin.cons j ![k,l])) = _
  rw [twist_head,slots_two]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
