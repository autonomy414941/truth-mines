module

public import TruthMines.Results.GeometricFractions.Box
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simultaneous polynomial approximation

One common polynomial denominator imposes an arbitrary fixed gap after
the truncation in all coordinates. Its degree can be restricted so as
to keep the product with one chosen nonzero series visible.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K J : Type} [Field K] [Fintype J]

def Pade (F : J → K⟦X⟧) (C : ℕ) (R : J → K[X]) :=
  ∃ (D : ℕ) (Q : K[X]), (∀ j, (R j).natDegree ≤ D) ∧
    ∀ j, PowerSeries.X ^ (D+C+1) ∣ (Q : K⟦X⟧) * F j - (R j : K⟦X⟧)

private theorem gap (F : J → K⟦X⟧) (D C : ℕ) :
    ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree ≤ Fintype.card J * C ∧
      ∀ j m, D < m → m ≤ D+C → PowerSeries.coeff m ((Q : K⟦X⟧) * F j) = 0 := by
  let m := Fintype.card J * C
  let A := Polynomial.degreeLT K (m+1)
  let L : A →ₗ[K] (J × Fin C → K) :=
    LinearMap.pi fun p => (PowerSeries.coeff (D+1+p.2.val)).comp
      ((LinearMap.mulRight K (F p.1)).comp
        ((Polynomial.coeToPowerSeries.algHom K).toLinearMap.comp A.subtype))
  have : FiniteDimensional K A := Module.Finite.equiv (Polynomial.degreeLTEquiv K (m+1)).symm
  have hh : Module.finrank K (J × Fin C → K) < Module.finrank K A := by
    rw [(Polynomial.degreeLTEquiv K (m+1)).finrank_eq]
    simp [m]
  obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hh)
  have hn : (P : K[X]) ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨P,hn,Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp P.property)),?_⟩
  intro j k hk hk'
  have he := congrFun (LinearMap.mem_ker.mp hP) (j,⟨k-(D+1),by omega⟩)
  simpa [L,Polynomial.coeToPowerSeries.algHom_apply,show D+1+(k-(D+1)) = k by omega] using he

def Independent (F : J → K⟦X⟧) :=
  ∀ W : J → K[X], W ≠ 0 → ∑ j, (W j : K⟦X⟧) * F j ≠ 0

def Separates (S : (J → K[X]) → Prop) :=
  ∀ W : J → K[X], W ≠ 0 → ∃ R, S R ∧ ∑ j, W j * R j ≠ 0

/-- Preserve one prescribed nonzero pairing. The extra degree needed to
ensure visibility is precisely the order of that pairing. -/
theorem pade_pair {F : J → K⟦X⟧} {W : J → K[X]}
    (hg : ∑ j, (W j : K⟦X⟧) * F j ≠ 0) (C : ℕ) :
    ∃ R, Pade F C R ∧ (∀ j, (R j).natDegree ≤
        Fintype.card J * C + (∑ j, (W j : K⟦X⟧) * F j).order.toNat) ∧
      (∀ j, F j = 0 → R j = 0) ∧ ∑ j, W j * R j ≠ 0 := by
  let G := ∑ j, (W j : K⟦X⟧) * F j
  change G ≠ 0 at hg
  let D := Fintype.card J * C + G.order.toNat
  obtain ⟨Q,hq,hd,hgap⟩ := gap F D C
  let R (j : J) := PowerSeries.trunc (D+1) ((Q : K⟦X⟧) * F j)
  have he (j : J) : PowerSeries.X ^ (D+C+1) ∣ (Q : K⟦X⟧) * F j - (R j : K⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    split
    · exact sub_self _
    · rw [hgap j m (by omega) (by omega),sub_zero]
  have hd' (j) : (R j).natDegree ≤ D :=
    Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  refine ⟨R,⟨D,Q,hd',he⟩,hd',?_,?_⟩
  · intro j hj
    simp [R,hj]
  intro hz
  have hz' : ∑ j, (W j : K⟦X⟧) * (R j : K⟦X⟧) = 0 := by
    simpa [Polynomial.coe_mul] using congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hz
  have hs : PowerSeries.X ^ (D+C+1) ∣ (Q : K⟦X⟧) * G := by
    have hh : (Q : K⟦X⟧) * G =
        ∑ j, (W j : K⟦X⟧) * ((Q : K⟦X⟧) * F j - (R j : K⟦X⟧)) := by
      simp only [G,mul_sum,mul_sub,sum_sub_distrib,hz',sub_zero]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    rw [hh]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (he j) _
  have hge := PowerSeries.nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hs)
  have hle : PowerSeries.order (Q : K⟦X⟧) ≤ ↑Q.natDegree := PowerSeries.order_le _
    (by rw [Polynomial.coeff_coe]; exact Polynomial.leadingCoeff_ne_zero.mpr hq)
  rw [PowerSeries.order_mul] at hge
  have hh : (↑(D+C+1) : ℕ∞) ≤ ↑D :=
    hge.trans (by
      unfold D
      rw [Nat.cast_add,PowerSeries.coe_toNat_order hg]
      exact add_le_add_left (hle.trans (by exact_mod_cast hd)) _)
  exact (show ¬ D+C+1 ≤ D by omega) (by exact_mod_cast hh)

theorem Independent.pade {F : J → K⟦X⟧} (h : Independent F) (C : ℕ) :
    Separates (Pade F C) := by
  intro W hw
  obtain ⟨R,hp,_,_,he⟩ := pade_pair (h W hw) C
  exact ⟨R,hp,he⟩

end TruthMines.GeometricFractions
