module

public import TruthMines.Results.VacuumCumulativeContinuation.Identities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Einstein's equation and Bianchi identities for the chart curvature -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

def skewPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def pairPerm : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

def entries (A : GenTensorVal4 4) : Entries := fun i j k l => A ![i,j,k,l]

structure Symmetries (A : GenTensorVal4 4) : Prop where
  skew : permutes skewPerm (-1) A
  exch : permutes pairPerm 1 A

theorem Symmetries.left {A : GenTensorVal4 4} (ha : Symmetries A) (i j k l : Idx) :
    entries A i j k l = -entries A j i k l := by
  have e : ![j,i,k,l] ∘ skewPerm = ![i,j,k,l] := by funext b; fin_cases b <;> rfl
  simpa only [entries,e,neg_one_mul] using ha.skew ![j,i,k,l]

theorem Symmetries.pair_eq {A : GenTensorVal4 4} (ha : Symmetries A) (i j k l : Idx) :
    entries A i j k l = entries A k l i j := by
  have e : ![k,l,i,j] ∘ pairPerm = ![i,j,k,l] := by funext b; fin_cases b <;> rfl
  simpa only [entries,e,one_mul] using ha.exch ![k,l,i,j]

theorem Region.jet_sym (h : Region g U) (hp : p ∈ U) : Symmetries (jet g 0 p) := by
  have hg (i j : Idx) := (h.smooth i j).of_le (show (3 : ℕ∞ω) ≤ ∞ from by simp)
  constructor
  · intro I
    rw [neg_one_mul]
    exact riemannCov4_skew_left h.domain hg h.vacuum.lorentzian hp (I 1) (I 0) (I 2) (I 3)
  · intro I
    rw [one_mul]
    exact riemannCov4_pair_symm h.domain hg h.vacuum.lorentzian hp (I 2) (I 3) (I 0) (I 1)

theorem Region.contracted (h : Region g U) (hp : p ∈ U) (i j : Idx) :
    ∑ a, ∑ b, inverseForm g p a b * riemannCov4 g p a i b j = 0 := by
  have hi := g4_mul_inv_of_lorentzian h.vacuum.lorentzian hp
  have eq (b c : Idx) : ∑ a, inverseForm g p a b * g p a c = if b = c then 1 else 0 := by
    have hs (a : Idx) : inverseForm g p a b = (g p)⁻¹ b a :=
      congrFun (congrFun hi.2.2.eq b) a
    simp_rw [hs]
    simpa only [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun hi.2.1 b) c
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (h.vacuum.ricci_eq_zero p hp i j)
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [riemannCov4,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,eq]
  simp

theorem Region.jet_equations (h : Region g U) (hp : p ∈ U) :
    Equations (inverseForm g p) (jet g 0 p) := by
  constructor
  · intro I
    change riemannCov4 g p (I 1) (I 0) (I 2) (I 3) +
      riemannCov4 g p (I 2) (I 0) (I 3) (I 1) +
      riemannCov4 g p (I 3) (I 0) (I 1) (I 2) = 0
    have hs := riemannCov4_skew_left h.domain (fun i j => (h.smooth i j).of_le (by simp))
      h.vacuum.lorentzian hp
    rw [hs (I 1) (I 0),hs (I 2) (I 0),hs (I 3) (I 0)]
    linarith only [riemannCov4_bianchi_first h.domain h.vacuum.lorentzian hp
      (I 0) (I 1) (I 2) (I 3)]
  · intro I
    exact h.contracted hp (I 0) (I 1)

theorem Region.diff_equations (h : Region g U) (hp : p ∈ U) :
    Equations (inverseForm g p) (jet g 1 p) := by
  have hg (i j : Idx) := (h.smooth i j).of_le (show (3 : ℕ∞ω) ≤ ∞ from by simp)
  exact ⟨congrFun (bianchiCurlField4_zero h.domain hg h.vacuum.lorentzian hp),
    congrFun (bianchiDivField4_zero h.domain hg h.vacuum hp)⟩

end TruthMines.Results.VacuumCumulativeContinuation
