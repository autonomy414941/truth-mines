module

public import TruthMines.Results.OpenErnstMap.Capture

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Frozen gravity at an arbitrary twist-stationary point -/

open Frozen

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}

def frozenData (g : Sym2Field4) (p : Vec4) (Z : Height) :=
  slice (onDisk g Z).u (gravity g p,p)

def frozenComponent (g : Sym2Field4) (p : Vec4) (Z : Height) (i : Jx) :=
  component (onDisk g Z) (gravity g p,p) i.succ

def error (g : Sym2Field4) (p : Vec4) (Z : Height) :=
  slice (onDisk g Z).z (0,p)

structure Pole (g : Sym2Field4) (U : Set Vec4) (ψ : Scalar) (p : Vec4) (Z : Height) : Prop
    extends Lifted g U ψ p Z where
  still : ∀ i, pderiv4 i ψ p = 0

namespace Pole

variable (h : Pole g U ψ p Z)
include h

lemma tw_zero (i : Jx) : W g i p = 0 :=
  (h.twist p h.base.mem i.succ).symm.trans (h.still _)

lemma horizontal_zero : u g 1 p = 0 ∧ u g 2 p = 0 := by
  have he := horizontal_eq h.toChart h.base p
  have hi := congrArg Complex.im he
  have hr := congrArg Complex.re he
  simp [horizontalEntry,entry,symb,rhs,complexify,h.null,h.tw_zero] at hi hr
  have hv : part 1 (X g) p + A g 2 p * part 2 (X g) p = 0 :=
    hi.resolve_left h.base.scale_pos.ne'
  rw [hv,mul_zero,add_zero] at hr
  exact ⟨hr,hv⟩

lemma frozen_zero : state g (gravity g p) p = 0 := by
  obtain ⟨hu,hv⟩ := h.horizontal_zero
  apply h.zero_on_null h.base h.null hu hv
  rw [h.curvature_eq h.base, h.twistScreen_eq h.base]
  simp [hu,hv,h.null,h.tw_zero]

lemma equations : Model (onDisk g Z) (gravity g p,p) := by
  obtain ⟨K,hk,ht⟩ := h.disk_tests h.lift h.base (gravity g p)
  exact ⟨near_slice (h.smooth_disks h.lift h.base _), K, hk, near_slice ht⟩

lemma finite (hp : ¬ PrehorizonAt g U p) :
    ∃ k : ℕ, 0 < k ∧ Order k (frozenData g p Z) ∧ ¬ Order (k+1) (frozenData g p Z) := by
  apply last_order _ (fun hh => hp (prehorizon_of_flat h.toStationary h.base h.lift hh))
  apply one_of_zero h.equations.state_smooth
  change state g (gravity g p) (diskMap Z p 0) = 0
  rw [disk_zero h.lift,h.frozen_zero]

omit h in
lemma no_normal (ht : Xd g 3 p = 0) : normal g p Z = frozenComponent g p Z 2 := by
  rw [normal,entry_eq,frozenComponent,gravity,ht,neg_zero,zero_div]

lemma normal_smooth : DiscSmooth (normal g p Z) := by
  rw [normal,entry_eq]
  exact h.model.comp_smooth _

lemma normal_center : normal g p Z 0 = (Xd g 3 p : ℂ) := by
  rw [normal,Function.comp_apply,disk_zero h.lift,entry,h.tw_zero]
  rfl

lemma continuous_rhs : ContinuousAt (rhs g ∘ diskMap Z p) 0 := by
  rw [ContinuousAt,Function.comp_apply,disk_zero h.lift]
  exact (smoothComplex (h.smoothBr h.base) (h.smoothBi h.base)).continuousAt.tendsto.comp
    (disk_limit h.lift)

lemma scalar_cr {k m n : ℕ} (hu : Order k (frozenData g p Z)) (hv : Order m (normal g p Z))
    (hn : 0 < n) (hb : n ≤ k+1+m) (hf : Order n (restriction g ψ p Z)) :
    Order n (cr (symb g p) (restriction g ψ p Z)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha := h.model.coef_smooth
  have hz : Order (k+1) (error g p Z) := h.equations.defect_order hu
  have hd := discrepancy_order ha.self_of_nhds.continuousAt hz
  rw [← h.symbol_zero]
  apply freeze h.slice_smoothness ha hf
  have hr := order_mul_continuous_left h.continuous_rhs (mapped (mapped hf Complex.reCLM) Complex.ofRealCLM)
  have hg := order_mul hd hv
  refine (hr.add (order_weaken hg hb)).congr' ?_ Filter.EventuallyEq.rfl
  exact h.scalar_disk.mono fun _ hw => hw.symm

lemma first_term {k m : ℕ} (hu : Order k (frozenData g p Z)) (hv : Order m (normal g p Z))
    (he : ¬ Order (k+1+m+1) (restriction g ψ p Z)) :
    ∃ n, 0 < n ∧ Term (symb g p) (restriction g ψ p Z) n := by
  obtain ⟨n,hn,hf,hb⟩ := last_order (one_of_zero h.slice_smoothness h.zero)
    (fun hh => he (hh _))
  have hx : n ≤ k+1+m := by
    by_contra! hh
    exact he (order_weaken hf hh)
  exact ⟨n,hn,leading_nonzero h.slice_smoothness hf (h.scalar_cr hu hv hn hx hf) hb⟩

end Pole

end TruthMines.Results.OpenErnstMap
end
