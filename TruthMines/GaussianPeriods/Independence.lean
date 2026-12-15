module

public import TruthMines.GaussianPeriods.Lift
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core

/-!
# Numerical level-four multiple polylogarithms

Take all positive indices in the order of summation, largest summation
variable first. The phase is i to the power of that first variable.
This includes the convergent boundary case with first index one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor
open TruthMines.DeligneEulerSums IntermediateField

abbrev LyndonIndex := {s : List ℕ // LyndonList s}
abbrev Sequence := {s : List ℕ // Positive s}

def encoded (i : LyndonIndex) := word i.val
def pathWord (i : Sequence) := word i.val

theorem encoded_injective : Function.Injective encoded :=
  fun i j e => Subtype.ext (word_injective i.property.positive j.property.positive e)

theorem pathWord_injective : Function.Injective pathWord :=
  fun i j e => Subtype.ext (word_injective i.property j.property e)

theorem free :
    AlgebraicIndependent qbar (values atI encoded period) := by
  obtain ⟨r,k,u,v,h⟩ := motion mem_gaussian
  refine h.joint.independent shuffle.nil _ encoded_injective fun i => ?_
  exact i.property.test fun n hn => h.generator n (i.property.positive n hn)

theorem Motion.restricted {K : IntermediateField ℚ ℂ} [NumberField K]
    {r : Actor associator GausGal false} {k : Shift r}
    {u v : GausGal → Option K → ℂ} (h : Motion k K u v) (i : ℕ) (hi : 0 < i) :
    ∃ a s, s ∈ stabilizer r K ∧ Test k (word [i]) a s := by
  obtain ⟨a,s,t⟩ := h.generator i hi
  obtain ⟨n,hn,hs⟩ := fixes_power K s.val
  refine ⟨_,_,⟨?_,hs⟩, t.pow hn⟩
  rw [map_pow, t.level.ia.ker, one_pow]

theorem linear :
    LinearIndependent tateField fun i => atI (pathWord i) := by
  apply independent_of_separation _ tate
  intro T U
  obtain ⟨K,hK,hi,hT⟩ := parameter_field T
  obtain ⟨r,k,u,v,h⟩ := motion hi
  let H := stabilizer r K
  refine ⟨↥H, fun s i => k.point atI s.val (pathWord i), ?_, ?_⟩
  · intro s
    obtain ⟨G, ht, -, hb, he⟩ := h.joint s.val
    rw [s.property.1, map_one, one_mul] at ht
    refine ⟨G, ?_, fun _ _ => ht, fun _ => hb _⟩
    intro a ha
    let z : K := ⟨_,hT a ha⟩
    obtain ⟨hu,hv⟩ := h.fixed s.val s.property.2 z
    simpa only [hu, hv] using he (some z)
  · intro S l hl
    exact Shift.separate (k := k) (B := atI) (H := H) shuffle.nil pathWord_injective
      (fun i => Shift.list_pivots (P := fun n => 0 < n) h.restricted i.val i.property)
      (fun s hs => hl ⟨s,hs⟩)

theorem evaluation {s : List ℕ} (hs : Positive s) :
    atI (word s) = (-1:ℂ)^s.length * multipleLi Complex.I s := fourth.evaluation hs

/-- π together with the level-four Lyndon family. -/
def periods : Option LyndonIndex → ℂ
  | none => Real.pi
  | some i => multipleLi Complex.I i.val

/-- Joint algebraic independence of π and all the Lyndon-indexed
multiple polylogarithms at i over the algebraic numbers. -/
theorem algebraicIndependent_four : AlgebraicIndependent qbar periods := by
  apply free.replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none =>
    change period ∈ qbar⟮(Real.pi:ℂ)⟯
    exact mul_mem (mul_mem (by simp) (mem_adjoin_simple_self qbar _))
      ((qbar⟮(Real.pi:ℂ)⟯).algebraMap_mem ⟨_,I_mem⟩)
  | some i =>
    change atI (word i.val) ∈ qbar⟮multipleLi Complex.I i.val⟯
    rw [evaluation i.property.positive]
    exact mul_mem (pow_mem (by simp) _) (mem_adjoin_simple_self qbar _)

/-- Linear independence for all positive strings, including the empty
string, over the algebraic numbers with the Tate period adjoined. -/
theorem linearIndependent_four :
    LinearIndependent tateField fun i : Sequence => multipleLi Complex.I i.val := by
  let c : Sequence → tateFieldˣ := fun i => (-1)^i.val.length
  convert linear.units_smul c using 1
  funext i
  change _ = (c i).val • atI (word i.val)
  rw [evaluation i.property]
  simp [c, IntermediateField.smul_def, ← mul_assoc, ← mul_pow]

/-- Every nonnegative power of π is allowed in the linear theorem. -/
theorem linearIndependent_products :
    LinearIndependent qbar fun p : ℕ × Sequence =>
      (Real.pi : ℂ)^p.1 * multipleLi Complex.I p.2.val :=
  times_pi linearIndependent_four (free.transcendental none)

end TruthMines.GaussianPeriods
