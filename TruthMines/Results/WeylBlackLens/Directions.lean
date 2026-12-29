module

public import TruthMines.Results.WeylBlackLens.Infinity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered products across the two chains of intervals
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace End

def before (d : End) (x y : ℝ) : Prop :=
  match d with
  | left => x < y
  | right => y < x

instance (d : End) : DecidableRel d.before := by
  cases d <;> intro x y <;> simp only [before] <;> infer_instance

def side (d : End) (S : Finset ℝ) (x : ℝ) := S.filter fun y => d.before y x

@[simp] theorem mem_side {d : End} {S : Finset ℝ} {x y : ℝ} :
    y ∈ d.side S x ↔ y ∈ S ∧ d.before y x := Finset.mem_filter

theorem side_subset (d : End) (S : Finset ℝ) (x : ℝ) : d.side S x ⊆ S :=
  Finset.filter_subset _ _

theorem before_ne {d : End} {x y : ℝ} (h : d.before x y) : x ≠ y := by
  cases d
  · exact ne_of_lt h
  · exact ne_of_gt h

@[simp] theorem not_before (d : End) (x : ℝ) : ¬ d.before x x := fun h => before_ne h rfl

theorem before_other (d : End) (x y : ℝ) : d.other.before x y ↔ d.before y x := by
  cases d <;> rfl

theorem before_trans {d : End} {x y z : ℝ} (h : d.before x y) (g : d.before y z) :
    d.before x z := by
  cases d
  · exact lt_trans h g
  · exact lt_trans g h

theorem side_union (d : End) {S : Finset ℝ} {x : ℝ} (hx : x ∉ S) :
    d.side S x ∪ d.other.side S x = S := by
  ext i
  rw [Finset.mem_union,mem_side,mem_side,before_other]
  refine ⟨fun h => h.elim And.left And.left,fun hi => ?_⟩
  have hn : i ≠ x := fun he => hx (he ▸ hi)
  cases d <;> simp [hi,before,hn,hn.symm]

def order (d : End) (S : Finset ℝ) : List ℝ :=
  match d with
  | left => S.sort
  | right => S.sort (· ≥ ·)

@[simp] theorem mem_order {d : End} {S : Finset ℝ} {x : ℝ} :
    x ∈ d.order S ↔ x ∈ S := by cases d <;> simp [order]

@[simp] theorem order_empty (d : End) : d.order ∅ = [] := by cases d <;> simp [order]

@[simp] theorem order_singleton (d : End) (i : ℝ) : d.order {i} = [i] := by
  cases d <;> simp [order]

theorem order_append {d : End} {S T : Finset ℝ} (h : ∀ i ∈ S, ∀ j ∈ T, d.before i j) :
    d.order (S ∪ T) = d.order S ++ d.order T := by
  have hn : (d.order S ++ d.order T).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_,?_,fun i hi j hj => before_ne (h _ (mem_order.mp hi) _ (mem_order.mp hj))⟩ <;>
      cases d <;> simp [order]
  have ht : (d.order S ++ d.order T).toFinset = S ∪ T := by
    cases d <;> simp [order]
  rw [← ht]
  cases d with
  | left =>
    apply (List.toFinset_sort (· ≤ ·) hn).mpr
    exact List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _,Finset.pairwise_sort _ _,
      fun _ hi _ hj => le_of_lt (h _ (mem_order.mp hi) _ (mem_order.mp hj))⟩
  | right =>
    apply (List.toFinset_sort (· ≥ ·) hn).mpr
    exact List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _,Finset.pairwise_sort _ _,
      fun _ hi _ hj => le_of_lt (h _ (mem_order.mp hi) _ (mem_order.mp hj))⟩

theorem order_add {d : End} {S : Finset ℝ} {i : ℝ} (h : ∀ j ∈ S, d.before i j) :
    d.order (insert i S) = i :: d.order S ∧
    d.other.order (insert i S) = d.other.order S ++ [i] := by
  have h₁ : ∀ a ∈ ({i} : Finset ℝ), ∀ b ∈ S, d.before a b := by simpa using h
  have h₂ : ∀ a ∈ S, ∀ b ∈ ({i} : Finset ℝ), d.other.before a b := by
    simpa [before_other] using h
  constructor
  · simpa using order_append h₁
  · simpa [Finset.union_comm] using order_append h₂

/-- Induct from the chosen infinite axis towards the other. -/
theorem induction {p : Finset ℝ → Prop} (d : End) (S : Finset ℝ)
    (h₀ : p ∅) (step : ∀ i T, (∀ j ∈ T, d.before i j) → p T → p (insert i T)) : p S := by
  cases d
  · exact Finset.induction_on_min S h₀ step
  · exact Finset.induction_on_max S h₀ step

end End

/-! ## One-sided limits and the finite set of cuts -/

namespace End

variable {x i : ℝ} {S : Finset ℝ}

theorem germ_le (d : End) (x : ℝ) : d.germ x ≤ 𝓝 x := by
  cases d <;> exact nhdsWithin_le_nhds

theorem toward (d : End) (x : ℝ) : ∀ᶠ z in d.germ x, d.before z x := by
  cases d <;> exact self_mem_nhdsWithin

theorem away (d : End) (x : ℝ) : ∀ᶠ z in d.far, d.before z x := by
  cases d
  · exact eventually_lt_atBot x
  · exact eventually_gt_atTop x

theorem fixed (d : End) (hi : i ≠ x) :
    ∀ᶠ z in 𝓝 x, z ≠ i ∧ (d.before i z ↔ d.before i x) := by
  rcases lt_or_gt_of_ne hi with hh|hh
  · filter_upwards [eventually_gt_nhds hh] with z hz
    cases d <;> simp [before,hh,hz,hz.ne',hh.not_gt,hz.not_gt]
  · filter_upwards [eventually_lt_nhds hh] with z hz
    cases d <;> simp [before,hh,hz,hz.ne,hh.not_gt,hz.not_gt]

theorem interior (d : End) (hx : x ∉ S) :
    ∀ᶠ z in 𝓝 x, z ∉ S ∧ d.side S z = d.side S x := by
  have hs : ∀ᶠ z in 𝓝 x, ∀ i ∈ S, z ≠ i ∧ (d.before i z ↔ d.before i x) :=
    (eventually_all_finset S).mpr fun i hi => d.fixed (by rintro rfl; contradiction)
  filter_upwards [hs] with z hz
  refine ⟨fun he => (hz z he).1 rfl,?_⟩
  ext i
  simp only [mem_side]
  exact and_congr_right fun hi => (hz i hi).2

theorem nearby (d : End) (hx : x ∈ S) :
    ∀ᶠ z in d.germ x, z ∉ S ∧ d.side S z = d.side S x ∧
      d.other.side S z = insert x (d.other.side S x) := by
  have h₁ := d.interior (Finset.notMem_erase x S)
  have h₂ := d.other.interior (Finset.notMem_erase x S)
  filter_upwards [d.toward x,h₁.filter_mono (d.germ_le x),
    h₂.filter_mono (d.germ_le x)] with z hz h g
  have ha : ¬ d.before x z := fun he => not_before _ _ (before_trans hz he)
  have hb := (d.before_other x z).mpr hz
  have hc := before_ne hz
  rw [← Finset.insert_erase hx]
  simp only [side,Finset.filter_insert,ha,hb,not_before,ite_false,ite_true,
    Finset.mem_insert,hc,h.1,not_false_eq_true,or_self,true_and]
  exact ⟨h.2,congrArg (insert x) g.2⟩

theorem beyond (d : End) (S : Finset ℝ) : ∀ᶠ z in d.far, z ∉ S ∧ d.side S z = ∅ := by
  have hs : ∀ᶠ z in d.far, ∀ i ∈ S, d.before z i :=
    (eventually_all_finset S).mpr fun i _ => d.away i
  filter_upwards [hs] with z hz
  refine ⟨fun h => not_before _ _ (hz z h), Finset.eq_empty_of_forall_notMem ?_⟩
  intro i hi
  obtain ⟨h,h'⟩ := mem_side.mp hi
  exact not_before _ _ (before_trans (hz i h) h')

theorem continuous_both {f : ℝ → Mat} (d : End)
    (h : Tendsto f (d.germ x) (𝓝 (f x))) (g : Tendsto f (d.other.germ x) (𝓝 (f x))) :
    ContinuousAt f x := by
  rw [continuousAt_iff_continuous_left_right,← Iio_insert,← Ioi_insert,
    continuousWithinAt_insert_self,continuousWithinAt_insert_self]
  cases d
  · exact ⟨h,g⟩
  · exact ⟨g,h⟩

end End

/-! ## A pair of actual finite lists determines all one-sided generators -/

namespace VacuumExterior

variable {w : Weyl} {e : Pattern} {x i j : ℝ} {d : End}

theorem zero (h : VacuumExterior w e) : 0 ∈ e.endpoints := by
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_image.mpr ⟨e.h,(h.ends .left).start,sub_self e.h⟩)

theorem end_mem (h : VacuumExterior w e) : e.h ∈ e.endpoints :=
  Finset.mem_union.mpr (Or.inl (h.ends .right).start)

theorem compare {u v a : ℝ} (ha : a ∈ e.endpoints)
    (he : d.side e.endpoints u = d.side e.endpoints v) :
    d.before a u ↔ d.before a v := by
  have ht : a ∈ d.side e.endpoints u ↔ a ∈ d.side e.endpoints v := by rw [he]
  simpa [ha] using! ht

theorem same_generator (h : VacuumExterior w e) {z : ℝ}
    (hl : End.left.side e.endpoints x = End.left.side e.endpoints z)
    (hr : End.right.side e.endpoints x = End.right.side e.endpoints z) :
    e.n x = e.n z := by
  have h₀ : x < 0 ↔ z < 0 := compare h.zero hr
  have h₁ : e.h < x ↔ e.h < z := compare h.end_mem hl
  have ha : e.left.sites.filter (· < e.h-x) = e.left.sites.filter (· < e.h-z) := by
    ext a
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hm
    have he : x < e.h-a ↔ z < e.h-a :=
      compare (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hm,rfl⟩))) hr
    exact (lt_sub_comm).trans (he.trans lt_sub_comm)
  have hb : e.right.sites.filter (· < x) = e.right.sites.filter (· < z) := by
    ext a
    simp only [Finset.mem_filter]
    exact and_congr_right fun hm => compare (Finset.mem_union.mpr (Or.inl hm)) hl
  simp only [Pattern.n,h₀,h₁,Chain.direction,Chain.previous,ha,hb]

theorem local_n (h : VacuumExterior w e) (hx : x ∉ e.endpoints) :
    ∀ᶠ z in 𝓝 x, z ∉ e.endpoints ∧ e.n z = e.n x := by
  filter_upwards [End.left.interior hx,End.right.interior hx] with z hl hr
  exact ⟨hl.1,h.same_generator hl.2 hr.2⟩

theorem face_n (h : VacuumExterior w e) (d : End) (hi : i ∈ e.endpoints) :
    ∀ᶠ z in d.germ i, z ∉ e.endpoints ∧ e.n z = e.face d i := by
  let : (d.germ i).NeBot := by cases d <;> unfold End.germ <;> infer_instance
  have hh := d.nearby hi
  obtain ⟨x,hx,hl,hr⟩ := hh.exists
  have hc : ∀ᶠ z in d.germ i, z ∉ e.endpoints ∧ e.n z = e.n x := by
    filter_upwards [hh] with z hz
    have h₁ := hz.2.1.trans hl.symm
    have h₂ := hz.2.2.trans hr.symm
    exact ⟨hz.1,by
      cases d
      · exact h.same_generator h₁ h₂
      · exact h.same_generator h₂ h₁⟩
  have ht : Tendsto e.n (d.germ i) (𝓝 (e.n x)) :=
    tendsto_const_nhds.congr' (hc.mono fun _ hz => hz.2.symm)
  rwa [Pattern.face,ht.limUnder_eq]

theorem face_nonzero (h : VacuumExterior w e) (d : End) (hi : i ∈ e.endpoints) :
    e.face d i ≠ 0 := by
  let : (d.germ i).NeBot := by cases d <;> unfold End.germ <;> infer_instance
  obtain ⟨z,hz,he⟩ := (h.face_n d hi).exists
  rw [← he]
  exact (h.openRod z hz).nonzero

end VacuumExterior

end

end TruthMines.Results.WeylBlackLens
