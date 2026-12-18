import TruthMines.TruncatedRank.Pivots
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Weighted G-stable rank in the basis formulation of Derksen, Section 4. -/

open Finset Module

namespace TruthMines.TruncatedRank
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {D : ℕ}

abbrev Ix (D : ℕ) := Fin (D+1)

def plane (I : Type) [Fintype I] [DecidableEq I] (D : ℕ) : Finset (I → Ix D) :=
  univ.filter fun a => ∑ i, (a i).val = D

theorem mem_plane (a : I → Ix D) :
    a ∈ plane I D ↔ (∑ i, (a i).val) = D := by simp [plane]

/-- Coefficient of x^D in a product of truncated polynomials. The last
leg tests the output in the basis dual under the coefficient pairing. -/
def topCoeff (P : I → Ix D → K) : K := ∑ a ∈ plane I D, ∏ i, P i (a i)

abbrev LegBases (I K : Type) [Field K] (D : ℕ) :=
  I → Basis (Ix D) K (Ix D → K)

/-- Nonnegative fractional cover of all nonzero coordinates in some bases. -/
def Cover (b : LegBases I K D) (w : I → Ix D → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ ∀ z : I → Ix D, topCoeff (fun i => b i (z i)) ≠ 0 →
    1 ≤ ∑ i, w i (z i)

def costs (K : Type) [Field K] (D : ℕ) (α : I → ℝ) : Set ℝ :=
  {c | ∃ (b : LegBases I K D) (w : I → Ix D → ℝ), Cover b w ∧
    c = ∑ i, α i * ∑ j, w i j}

/-- G-stable rank of the truncated multiplication tensor, using all ground-field bases. -/
def stableRank (K : Type) [Field K] (D : ℕ) (α : I → ℝ) : ℝ :=
  sInf (costs K D α)

theorem leading_nonzero {P : I → Ix D → K} {a : I → Ix D} (ha : a ∈ plane I D)
    (hp : ∀ i, Leading (a i) (P i)) : topCoeff P ≠ 0 := by
  rw [topCoeff,sum_eq_single_of_mem a ha]
  · exact prod_ne_zero_iff.mpr fun i _ => (hp i).1
  · intro z hz hne
    by_contra hn
    have hl (i : I) (_ : i ∈ univ) : (a i).val ≤ (z i).val := by
      by_contra! h
      exact prod_ne_zero_iff.mp hn i (mem_univ i) ((hp i).2 (z i) h)
    have he := (sum_eq_sum_iff_of_le hl).mp
      (((mem_plane a).mp ha).trans ((mem_plane z).mp hz).symm)
    exact hne (funext fun i => Fin.ext (he i (mem_univ i)).symm)

theorem standard_nonzero (K : Type) [Field K] (z : I → Ix D) :
    topCoeff (fun i => Pi.basisFun K (Ix D) (z i)) ≠ 0 ↔ z ∈ plane I D := by
  constructor
  · intro hz
    obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero hz
    have he : z = a := by
      funext i
      have hi := prod_ne_zero_iff.mp hne i (mem_univ i)
      by_contra h
      simp [Pi.basisFun_apply,Ne.symm h] at hi
    exact he.symm ▸ ha
  · intro hz
    apply leading_nonzero hz
    intro i
    refine ⟨by simp,fun k hk => ?_⟩
    simp [hk.ne]

private theorem expansion (b : LegBases I K D) (P : I → Ix D → K) :
    topCoeff P = ∑ z : I → Ix D, (∏ i, (b i).repr (P i) (z i)) *
      topCoeff (fun i => b i (z i)) := by
  have he (i : I) (j : Ix D) : P i j = ∑ k, (b i).repr (P i) k * b i k j := by
    simpa [Finset.sum_apply] using (congrFun ((b i).sum_repr (P i)) j).symm
  simp only [topCoeff,mul_sum]
  rw [sum_comm (s := (univ : Finset (I → Ix D)))]
  apply sum_congr rfl
  intro a _
  simp_rw [he]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun z _ => prod_mul_distrib

theorem cover_cost {b : LegBases I K D} {w : I → Ix D → ℝ} (hc : Cover b w)
    {P : I → Ix D → K} (hp : topCoeff P ≠ 0) {c : I → ℝ}
    (hb : ∀ i, Budget (b i) (w i) (P i) (c i)) : 1 ≤ ∑ i, c i := by
  rw [expansion b] at hp
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hz
  exact (hc.2 z h2).trans (sum_le_sum fun i hi => hb i _ (prod_ne_zero_iff.mp h1 i hi))

end
end TruthMines.TruncatedRank
