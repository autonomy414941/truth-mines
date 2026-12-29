module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

/-! # Multiplicative stabilizer of a binary support kernel

For a subspace of binary masks containing the all-ones mask, the
multiplicative stabilizer is the finite function algebra on the
components distinguished by its masks. This is the actual algebra
(R(K)) in the binary cut decomposition. Component indicators act as
orthogonal coordinate projections on the original kernel.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

abbrev F₂ := ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {I : Type*} [Fintype I]
variable (K : Submodule F₂ (I → F₂)) (h1 : (1 : I → F₂) ∈ K)

/-- The masks in K preserving K under coordinatewise multiplication. -/
def stabilizer : Subalgebra F₂ (I → F₂) where
  carrier := {u | u ∈ K ∧ ∀ v ∈ K, u*v ∈ K}
  mul_mem' := by
    intro u v hu hv
    exact ⟨hu.2 v hv.1,fun w hw => by
      rw [mul_assoc]
      exact hu.2 _ (hv.2 _ hw)⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨K.add_mem hu.1 hv.1,fun w hw => by
      rw [add_mul]
      exact K.add_mem (hu.2 _ hw) (hv.2 _ hw)⟩
  algebraMap_mem' r := by
    refine ⟨?_,fun w hw => ?_⟩
    · have h := K.smul_mem r h1
      convert h using 1
      funext i
      simp
    · have h := K.smul_mem r hw
      convert h using 1
      funext i
      simp

omit [Fintype I] in
theorem mem_stabilizer {u : I → F₂} :
    u ∈ stabilizer K h1 ↔ u ∈ K ∧ ∀ v ∈ K, u*v ∈ K := Iff.rfl

/-- Two coordinates lie in the same component precisely when no
stabilizer mask separates them. -/
def componentSetoid : Setoid I where
  r i j := ∀ u : stabilizer K h1, u.val i = u.val j
  iseqv := ⟨fun _ _ => rfl,fun h u => (h u).symm,fun h h' u => (h u).trans (h' u)⟩

abbrev Components := Quotient (componentSetoid K h1)

instance : Fintype (Components K h1) := Fintype.ofFinite _

/-- The component containing an actual coordinate. -/
def componentOf (i : I) : Components K h1 := Quotient.mk _ i

omit [Fintype I] in
theorem componentOf_eq {i j : I} :
    componentOf K h1 i = componentOf K h1 j ↔
      ∀ u : stabilizer K h1, u.val i = u.val j := Quotient.eq

/-- The characteristic mask of one component, as a function on the
original coordinates. -/
def componentIndicator (c : Components K h1) : I → F₂ := by
  classical
  exact fun i => if componentOf K h1 i = c then 1 else 0

private theorem binary_cases (z : F₂) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

omit [Fintype I] in
private theorem exists_separator {i j : I}
    (h : componentOf K h1 i ≠ componentOf K h1 j) :
    ∃ u : stabilizer K h1, u.val i = 1 ∧ u.val j = 0 := by
  classical
  have h' : ¬ ∀ u : stabilizer K h1, u.val i = u.val j :=
    fun he => h (componentOf_eq K h1 |>.mpr he)
  obtain ⟨u,hu⟩ := not_forall.mp h'
  rcases binary_cases (u.val i) with hi | hi <;>
    rcases binary_cases (u.val j) with hj | hj
  · exact (hu (hi.trans hj.symm)).elim
  · refine ⟨1-u,?_⟩
    change (1-u.val i) = 1 ∧ (1-u.val j) = 0
    simp [hi,hj]
  · exact ⟨u,hi,hj⟩
  · exact (hu (hi.trans hj.symm)).elim

/-- Every component indicator actually belongs to the multiplicative
stabilizer: multiply separating binary masks for all outside coordinates. -/
theorem componentIndicator_mem_stabilizer (c : Components K h1) :
    componentIndicator K h1 c ∈ stabilizer K h1 := by
  classical
  obtain ⟨i,hi⟩ := Quotient.exists_rep c
  have hi' : componentOf K h1 i = c := hi
  let J := {j : I // componentOf K h1 j ≠ c}
  have he (j : J) : ∃ u : stabilizer K h1, u.val i = 1 ∧ u.val j = 0 :=
    exists_separator K h1 (by rw [hi']; exact j.property.symm)
  choose u hu using he
  let r : stabilizer K h1 := ∏ j : J,u j
  have hr (x : I) : r.val x = ∏ j : J,(u j).val x := by
    change ((stabilizer K h1).val (∏ j : J,u j)) x = _
    rw [map_prod,Finset.prod_apply]
    rfl
  have hEq : r.val = componentIndicator K h1 c := by
    funext x
    rw [hr,componentIndicator]
    by_cases hx : componentOf K h1 x = c
    · rw [ite_eq_left hx]
      apply Finset.prod_eq_one
      intro j _
      have hh := (componentOf_eq K h1).mp (hx.trans hi'.symm) (u j)
      exact hh.trans (hu j).1
    · rw [ite_eq_right hx]
      exact prod_eq_zero (mem_univ (⟨x,hx⟩ : J)) (hu ⟨x,hx⟩).2
  rw [← hEq]
  exact r.property

theorem componentIndicator_mem_kernel (c : Components K h1) :
    componentIndicator K h1 c ∈ K :=
  (mem_stabilizer K h1).mp (componentIndicator_mem_stabilizer K h1 c) |>.1

/-- Restrict a stabilizer mask to its well-defined value on a component. -/
def componentEval (u : stabilizer K h1) (c : Components K h1) : F₂ :=
  Quotient.lift u.val (fun _i _j h => (componentOf_eq K h1).mp (Quotient.sound h) u) c

omit [Fintype I] in
@[simp] theorem componentEval_componentOf (u : stabilizer K h1) (i : I) :
    componentEval K h1 u (componentOf K h1 i) = u.val i := rfl

/-- The stabilizer is the native vector space of binary functions on
its components. Its dimension is therefore exactly their number. -/
def stabilizerEquiv : stabilizer K h1 ≃ₗ[F₂] (Components K h1 → F₂) := by
  classical
  let f : stabilizer K h1 →ₗ[F₂] (Components K h1 → F₂) :=
    { toFun := componentEval K h1
      map_add' := by
        intro u v
        funext c
        induction c using Quotient.inductionOn
        rfl
      map_smul' := by
        intro r u
        funext c
        induction c using Quotient.inductionOn
        rfl }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    apply Subtype.ext
    funext i
    exact congrFun h (componentOf K h1 i)
  · intro z
    let ind (c : Components K h1) : stabilizer K h1 :=
      ⟨componentIndicator K h1 c,componentIndicator_mem_stabilizer K h1 c⟩
    refine ⟨∑ c,z c • ind c,?_⟩
    funext c
    obtain ⟨i,rfl⟩ := Quotient.exists_rep c
    change componentEval K h1 (∑ c,z c • ind c) (componentOf K h1 i) = z _
    rw [componentEval_componentOf]
    change ((stabilizer K h1).val.toLinearMap (∑ c,z c • ind c)) i = _
    rw [map_sum,Finset.sum_apply]
    simp [ind,Pi.smul_apply,componentIndicator,smul_eq_mul,mul_ite,eq_comm]
    rfl

theorem finrank_stabilizer :
    Module.finrank F₂ (stabilizer K h1) = Fintype.card (Components K h1) := by
  rw [(stabilizerEquiv K h1).finrank_eq,Module.finrank_pi]


/-- Component subkernel in the original coordinate space, with all
other components equal to zero. -/
def componentKernel (c : Components K h1) : Submodule F₂ (I → F₂) where
  carrier := {u | u ∈ K ∧ ∀ i,componentOf K h1 i ≠ c → u i = 0}
  add_mem' := by
    intro u v hu hv
    exact ⟨K.add_mem hu.1 hv.1,fun i hi => by simp [hu.2 i hi,hv.2 i hi]⟩
  zero_mem' := ⟨K.zero_mem,by simp⟩
  smul_mem' := by
    intro r u hu
    exact ⟨K.smul_mem r hu.1,fun i hi => by simp [hu.2 i hi]⟩

omit [Fintype I] in
theorem mem_componentKernel {c : Components K h1} {u : I → F₂} :
    u ∈ componentKernel K h1 c ↔ u ∈ K ∧ ∀ i,componentOf K h1 i ≠ c → u i = 0 := Iff.rfl

/-- The actual coordinate projection onto one component restricts the
original kernel because the component indicator lies in R(K). -/
def componentProjection (c : Components K h1) : K →ₗ[F₂] componentKernel K h1 c where
  toFun u :=
    ⟨componentIndicator K h1 c * u.val,
      ⟨(mem_stabilizer K h1).mp (componentIndicator_mem_stabilizer K h1 c) |>.2 _ u.property,
        fun i hi => by simp [componentIndicator,hi]⟩⟩
  map_add' u v := by
    apply Subtype.ext
    funext i
    change componentIndicator K h1 c i * (u.val i+v.val i) =
      componentIndicator K h1 c i * u.val i+componentIndicator K h1 c i * v.val i
    exact mul_add ..
  map_smul' r u := by
    apply Subtype.ext
    funext i
    change componentIndicator K h1 c i * (r*u.val i) =
      r*(componentIndicator K h1 c i*u.val i)
    ring

private theorem componentProjection_apply (c : Components K h1) (u : K) (i : I) :
    (componentProjection K h1 c u).val i = componentIndicator K h1 c i*u.val i := rfl

omit [Fintype I] in
theorem componentKernel_le (c : Components K h1) : componentKernel K h1 c ≤ K :=
  fun _ h => (mem_componentKernel K h1).mp h |>.1

/-- The original parity kernel is the direct product of its actual
component subkernels. No dimension relation is taken as a hypothesis. -/
def kernelEquivComponents : K ≃ₗ[F₂] (∀ c : Components K h1,componentKernel K h1 c) where
  toFun u c := componentProjection K h1 c u
  invFun v := ⟨∑ c,(v c).val,Submodule.sum_mem K (fun c _ =>
    componentKernel_le K h1 c (v c).property)⟩
  left_inv u := by
    classical
    apply Subtype.ext
    funext i
    change (∑ c,(componentProjection K h1 c u).val) i = u.val i
    rw [Finset.sum_apply]
    simp [componentProjection_apply,componentIndicator,ite_mul,eq_comm]
  right_inv v := by
    classical
    funext c
    apply Subtype.ext
    funext i
    change (componentProjection K h1 c ⟨∑ d,(v d).val,_⟩).val i = (v c).val i
    rw [componentProjection_apply]
    change componentIndicator K h1 c i * ((∑ d,(v d).val) i) = (v c).val i
    rw [Finset.sum_apply]
    by_cases hi : componentOf K h1 i = c
    · simp only [componentIndicator,hi,ite_true,one_mul]
      rw [sum_eq_single c]
      · intro d _ hd
        exact (mem_componentKernel K h1).mp (v d).property |>.2 i (hi ▸ Ne.symm hd)
      · simp
    · have hzero := (mem_componentKernel K h1).mp (v c).property |>.2 i hi
      simp [componentIndicator,hi,hzero]
  map_add' u v := by
    funext c
    exact (componentProjection K h1 c).map_add u v
  map_smul' r u := by
    funext c
    exact (componentProjection K h1 c).map_smul r u

theorem finrank_kernel_eq_sum :
    Module.finrank F₂ K =
      ∑ c : Components K h1,Module.finrank F₂ (componentKernel K h1 c) := by
  rw [(kernelEquivComponents K h1).finrank_eq,Module.finrank_pi_fintype]

theorem componentKernel_finrank_pos (c : Components K h1) :
    0 < Module.finrank F₂ (componentKernel K h1 c) := by
  classical
  let u : componentKernel K h1 c :=
    ⟨componentIndicator K h1 c,componentIndicator_mem_kernel K h1 c,
      fun i hi => by simp [componentIndicator,hi]⟩
  have hu : u ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := Quotient.exists_rep c
    have hi' : componentOf K h1 i = c := hi
    have hz := congrArg (fun v : componentKernel K h1 c => v.val i) he
    change componentIndicator K h1 c i = 0 at hz
    simp [componentIndicator,hi'] at hz
  let : Nontrivial (componentKernel K h1 c) := ⟨⟨u,0,hu⟩⟩
  exact Module.finrank_pos

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport
