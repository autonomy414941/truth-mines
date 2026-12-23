/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice

/-! Finite-place-coordinate truncations in the actual adelic topology. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Matrix NumberField Filter Topology
open TruthMines.Core.NumberTheory.Arith
open scoped RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

open Classical in
/-- Keep precisely the selected coordinates in the restricted product. -/
def adelicGLOnFinsetPlaces (g : AdelicGL n K) (s : Finset (Place K)) :
    RestrictedAdelicGL n K :=
  ⟨fun v => if v ∈ s then adelicGLEval n v g else 1, by
    refine (adelicGLToPlaces g).property.mono fun v hv => ?_
    change adelicGLEval n v g ∈ placeGLSubgroup n v at hv
    change (if v ∈ s then adelicGLEval n v g else 1) ∈ placeGLSubgroup n v
    by_cases h : v ∈ s
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      exact (placeGLSubgroup n v).one_mem⟩

/-- Preserve the coordinates in a finite set, including any selected infinite
places, and put the identity elsewhere. -/
def adelicGLOnFinset (g : AdelicGL n K) (s : Finset (Place K)) : AdelicGL n K :=
  (adelicGLRestrictedProductEquiv n K).symm (adelicGLOnFinsetPlaces g s)

open Classical in
theorem adelicGLEval_onFinset (g : AdelicGL n K) (s : Finset (Place K)) (v : Place K) :
    adelicGLEval n v (adelicGLOnFinset g s) = if v ∈ s then adelicGLEval n v g else 1 := by
  exact congrArg (fun q : RestrictedAdelicGL n K => q v)
    ((adelicGLRestrictedProductEquiv n K).apply_symm_apply (adelicGLOnFinsetPlaces g s))

/-- Increasing finite-support truncations converge in the restricted product
topology, not only in the product of the individual local topologies. -/
theorem tendsto_adelicGLOnFinset (g : AdelicGL n K) :
    Tendsto (adelicGLOnFinset g) atTop (𝓝 g) := by
  classical
  let e := adelicGLRestrictedProductEquiv n K
  have ht : Tendsto (fun s => e (adelicGLOnFinset g s)) atTop (𝓝 (e g)) := by
    apply (RProd.tendsto_iff (placeGLSubgroup_isOpen n)).2
    refine ⟨fun v => ?_, {v | (e g) v ∈ placeGLSubgroup n v}, (e g).property, ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({v} : Finset (Place K))] with s hs
      have hm : v ∈ s := hs (by simp)
      have he : (e (adelicGLOnFinset g s)) v = (e g) v := by
        change adelicGLEval n v (adelicGLOnFinset g s) = adelicGLEval n v g
        rw [adelicGLEval_onFinset, ite_eq_left hm]
      simp only [he]
    · apply Eventually.of_forall
      intro s v hv
      change adelicGLEval n v (adelicGLOnFinset g s) ∈ placeGLSubgroup n v
      rw [adelicGLEval_onFinset]
      split
      · exact hv
      · exact (placeGLSubgroup n v).one_mem
  have hc : Tendsto (fun s => e.symm (e (adelicGLOnFinset g s))) atTop (𝓝 (e.symm (e g))) :=
    (e.symm.continuous.tendsto (e g)).comp ht
  have he : (fun s => e.symm (e (adelicGLOnFinset g s))) = adelicGLOnFinset g :=
    funext fun s => e.symm_apply_apply _
  rw [he, e.symm_apply_apply] at hc
  exact hc

@[simp] theorem adelicGLOnFinset_empty (g : AdelicGL n K) :
    adelicGLOnFinset g ∅ = 1 := by
  classical
  apply (adelicGLRestrictedProductEquiv n K).injective
  apply Subtype.ext
  funext v
  change adelicGLEval n v (adelicGLOnFinset g ∅) = adelicGLEval n v 1
  simp [adelicGLEval_onFinset]

open Classical in
theorem adelicGLOnFinset_insert (g : AdelicGL n K) (s : Finset (Place K)) (v : Place K)
    (hv : v ∉ s) :
    adelicGLOnFinset g (insert v s) =
      placeGLEmbed n v (adelicGLEval n v g) * adelicGLOnFinset g s := by
  classical
  apply (adelicGLRestrictedProductEquiv n K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval n w (adelicGLOnFinset g (insert v s)) =
    adelicGLEval n w (placeGLEmbed n v (adelicGLEval n v g) * adelicGLOnFinset g s)
  rw [map_mul, adelicGLEval_onFinset, adelicGLEval_onFinset]
  by_cases he : w = v
  · subst w
    simp [hv]
  · rw [adelicGLEval_placeGLEmbed_ne n he, one_mul]
    simp only [Finset.mem_insert, he, false_or]

/-- The adelic mirabolic condition is exactly its conditions at all places. -/
theorem mem_mirabolicSubgroup_iff_local {g : AdelicGL n K} :
    g ∈ mirabolicSubgroup n (Adele K) ↔
      ∀ v : Place K, adelicGLEval n v g ∈ mirabolicSubgroup n v.Completion := by
  constructor
  · intro hg v
    apply (mem_mirabolicSubgroup_iff _).mpr
    intro i hi j
    have hp := (mem_mirabolicSubgroup_iff g).mp hg hi j
    change (Adele.eval v) (g i j) = (1 : Matrix (Fin n) (Fin n) v.Completion) i j
    rw [hp, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · intro h
    apply (mem_mirabolicSubgroup_iff _).mpr
    intro i hi j
    apply Adele.ext
    intro v
    have hp := (mem_mirabolicSubgroup_iff (adelicGLEval n v g)).mp (h v) hi j
    change (Adele.eval v) (g i j) = (Adele.eval v) ((1 : Matrix (Fin n) (Fin n) (Adele K)) i j)
    rw [show (Adele.eval v) (g i j) = (adelicGLEval n v g) i j from rfl, hp,
      Matrix.one_apply, Matrix.one_apply]
    split <;> simp

theorem adelicGLOnFinset_mem_mirabolic {g : AdelicGL n K}
    (hg : g ∈ mirabolicSubgroup n (Adele K)) (s : Finset (Place K)) :
    adelicGLOnFinset g s ∈ mirabolicSubgroup n (Adele K) := by
  classical
  rw [mem_mirabolicSubgroup_iff_local]
  intro v
  rw [adelicGLEval_onFinset]
  split
  · exact mem_mirabolicSubgroup_iff_local.mp hg v
  · exact (mirabolicSubgroup n v.Completion).one_mem

end TruthMines.Core.NumberTheory.Automorphic.Global
