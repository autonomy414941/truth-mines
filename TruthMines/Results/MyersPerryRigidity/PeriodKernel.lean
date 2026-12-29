module
public import TruthMines.Results.MyersPerryRigidity.PeriodicGerm
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.Linarith

/-! Zero time winding and normalization on the invariant open tube.
A nontrivial periodic flow suffices. Its full kernel determines the
normalization, so no primitive lattice basis has to be chosen. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


namespace Lift

/-- Subtract the time loop from any independent lattice direction.
The two flows generating the closure may have irrational frequencies. -/
theorem zero_winding {Λ : Type*} [AddCommGroup Λ] (w : Λ →+ ℤ)
    (T v : Λ) (hT : w T = 1) (hv : ∀ n : ℤ, v ≠ n • T) :
    ∃ u : Λ, u ≠ 0 ∧ w u = 0 := by
  refine ⟨v - (w v) • T, sub_ne_zero.mpr (hv _), ?_⟩
  simp [map_zsmul,hT]

/-- The kernel is tested on the whole region, even when a circle
fixes a submanifold. -/
theorem normalize {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} {F : ℝ → X → X}
    (hz : ∀ x ∈ U, F 0 x = x)
    (ha : ∀ s t, ∀ x ∈ U, F (s + t) x = F s (F t x))
    (hc : ∀ x ∈ U, Continuous (fun s => F s x))
    (h1 : ∀ x ∈ U, F 1 x = x) (hne : ∃ t, ∃ x ∈ U, F t x ≠ x) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t : ℝ, (∀ x ∈ U, F (a*t) x = x) ↔ ∃ n : ℤ, t = n := by
  let H : AddSubgroup ℝ := {
    carrier := {s | ∀ x ∈ U, F s x = x}
    zero_mem' := hz
    add_mem' := by
      intro s t hs ht x hx
      rw [ha s t x hx,ht x hx,hs x hx]
    neg_mem' := by
      intro s hs x hx
      have h := ha (-s) s x hx
      rw [neg_add_cancel, hz x hx, hs x hx] at h
      exact h.symm }
  have hnd : ¬Dense (H : Set ℝ) := by
    intro hd
    obtain ⟨t,x,hx,h⟩ := hne
    have he : EqOn (fun s => F s x) (fun _ => x) (H : Set ℝ) :=
      fun _ hg => hg x hx
    exact h (he.closure (hc x hx) continuous_const (hd t))
  have hcyc := H.dense_or_isCyclic.resolve_left hnd
  obtain ⟨a,ha'⟩ := H.isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  have hmem (r : ℝ) : (∀ x ∈ U, F r x = x) ↔ ∃ n : ℤ, (n : ℝ) * a = r := by
    change r ∈ H ↔ _
    rw [← ha',AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul]
  have hp : a ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := (hmem 1).mp h1
    simp [h] at hn
  refine ⟨a,hp,fun t => ?_⟩
  rw [hmem, mul_comm a]
  exact exists_congr (fun n => (mul_left_inj' hp).trans eq_comm)

private theorem scale_killing {m : Sym2Field5} {U : Set Vec5} {Z : VecField5}
    (hk : IsKillingField5 Z m U) (a : ℝ) :
    IsKillingField5 (fun x => a • Z x) m U := by
  intro x hx i j
  have hd (k l : I) : pderiv5 k (fun z => (a • Z z) l) x =
      a * pderiv5 k (fun z => Z z l) x := by
    change fderiv ℝ (a • (fun z => Z z l)) x (basisVec5 k) = _
    rw [fderiv_const_smul_field]
    rfl
  calc
    _ = a * lieDerivMetric5 Z m x i j := by
      simp only [lieDerivMetric5,hd,mul_add,Finset.mul_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl (fun k _ => mul_assoc a (Z x k) _)
        · exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ a _)
      · exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ a _)
    _ = 0 := by rw [hk x hx,mul_zero]

/-- Supply the periodic lift before normalization. In particular no
orbit is assumed to be free and r need not be constant on orbits. -/
theorem of_period {m : Sym2Field5} {η : ℝ} (hp : 0 < η) {Z : VecField5}
    (hs : ContDiffOn ℝ ∞ Z (band (1-η) (1+η)))
    (ht : stationaryOn Z (band (1-η) (1+η)))
    (hr : ∀ x ∈ horizon, fderiv ℝ radius x (Z x) = 0)
    (hk : IsKillingField5 Z m (band 1 (1+η))) {U : Set Vec5}
    (ho : IsOpen U) (hi : U ⊆ band 1 (1+η))
    (hb : ∃ d : ℝ, 0 < d ∧ band 1 (1+d) ⊆ U)
    {F : ℝ → Vec5 → Vec5}
    (hz : ∀ x ∈ U, F 0 x = x)
    (ha : ∀ s t, ∀ x ∈ U, F (s+t) x = F s (F t x))
    (hf : ∀ t, MapsTo (F t) U U)
    (hd : ∀ x ∈ U, ∀ t, HasDerivAt (fun s => F s x) (Z (F t x)) t)
    (h1 : ∀ x ∈ U, F 1 x = x) (hne : ∃ t, ∃ x ∈ U, F t x ≠ x) :
    Nonempty (PeriodicGerm m) := by
  obtain ⟨a,_,he⟩ := normalize hz ha
    (fun x hx => continuous_iff_continuousAt.mpr fun t => (hd x hx t).continuousAt) h1 hne
  refine ⟨⟨η,hp,fun x => a • Z x,hs.const_smul a,?_,?_,scale_killing hk a,U,ho,hi,hb,
    fun s => F (a*s),?_,fun t => hf _,?_,he⟩⟩
  · exact fun x hx t => congrArg (a • ·) (ht x hx t)
  · intro x hx
    rw [map_smul,hr x hx,smul_zero]
  · simpa only [mul_zero] using hz
  · intro x hx t
    have h : HasDerivAt (fun s => a*s) a t := by
      simpa using (hasDerivAt_id' t).const_mul a
    exact (hd x hx (a*t)).scomp t h

end Lift

end TruthMines.Results.MyersPerryRigidity
