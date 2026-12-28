module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.HomogeneousSpan
public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Construction
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Specialization of the universal circuit

A circuit with at most s gates has slots for all its input variables, gate
values, and designated output. The positive-slice span invariant yields one
coefficient assignment for all slots and degrees simultaneously. Substituting
these field scalars into the universal graph reproduces the output polynomial
as a formal polynomial, not merely as a function on field points.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial
open scoped BigOperators Classical

variable {K V : Type*} [CommRing K] [Fintype V]

/-- One slot for every input variable, each allowed gate, and the output. -/
abbrev GateSlots (V : Type*) (s : ℕ) := V ⊕ (Fin s ⊕ Unit)

def outputSlot (V : Type*) (s : ℕ) : GateSlots V s := .inr (.inr ())

noncomputable def targetSlot (C : ArithmeticCircuit K V) (s : ℕ) :
    GateSlots V s → MvPolynomial V K
  | .inl x => X x
  | .inr (.inl i) => if h : i.val < C.size then evalDag C.dag ⟨i.val, h⟩ else 0
  | .inr (.inr _) => C.eval

omit [Fintype V] in
private theorem targetSlot_gate (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (i : Fin C.size) :
    targetSlot C s (.inr (.inl (Fin.castLE hs i))) = evalDag C.dag i := by
  simp [targetSlot, i.isLt]

omit [Fintype V] in
private theorem component_const (j : ℕ) (hj : 0 < j) (c : K) :
    homogeneousComponent j (C c : MvPolynomial V K) = 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_C V c)]
  simp [hj.ne']

omit [Fintype V] in
private theorem component_X_one (x : V) :
    homogeneousComponent 1 (X x : MvPolynomial V K) = X x :=
  homogeneousComponent_eq_self (isHomogeneous_X K x)

omit [Fintype V] in
private theorem component_X_high (j : ℕ) (hj : 1 < j) (x : V) :
    homogeneousComponent j (X x : MvPolynomial V K) = 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_X K x)]
  simp [ne_of_gt hj]

omit [Fintype V] in
private theorem component_wire_slot (C : ArithmeticCircuit K V) {s j : ℕ}
    (hs : C.size ≤ s) (hj : 0 < j) (w : WireRef K V C.size) :
    homogeneousComponent j (evalWire C.dag w) = 0 ∨
      ∃ i : GateSlots V s, homogeneousComponent j (evalWire C.dag w) =
        homogeneousComponent j (targetSlot C s i) := by
  rcases w with x | (c | g)
  · exact Or.inr ⟨.inl x, rfl⟩
  · left
    rw [evalWire_const]
    exact component_const j hj c
  · right
    refine ⟨.inr (.inl (Fin.castLE hs g)), ?_⟩
    rw [targetSlot_gate C hs]
    rfl

omit [Fintype V] in
/-- All target slots' linear slices lie in the span of the input variables. -/
private theorem target_linear_mem (C : ArithmeticCircuit K V) (s : ℕ)
    (i : GateSlots V s) :
    homogeneousComponent 1 (targetSlot C s i) ∈ Submodule.span K (Set.range X) := by
  let W := Submodule.span K (Set.range (X : V → MvPolynomial V K))
  have hv (x : V) : homogeneousComponent 1 (X x : MvPolynomial V K) ∈ W := by
    rw [component_X_one]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hw := component_mem 1 (by omega) W C.dag hv
    (by intro a b ha hb hab; omega)
  change homogeneousComponent _ (targetSlot C s i) ∈ W
  rcases i with x | (g | u)
  · exact hv x
  · simp only [targetSlot]
    split
    · rename_i h
      change homogeneousComponent _ (evalWire C.dag (.inr (.inr ⟨g.val, h⟩))) ∈ W
      exact hw (.inr (.inr ⟨g.val, h⟩))
    · rw [map_zero]
      exact W.zero_mem
  · exact hw C.output

/-- The coefficient-free product associated with a candidate positive split
of a higher homogeneous component. Invalid splits contribute zero. -/
noncomputable def targetProduct (C : ArithmeticCircuit K V) (s d : ℕ)
    (k : Fin (d + 1)) (t : Terms (GateSlots V s) d) : MvPolynomial V K :=
  if validSplit d k t.1 then
    homogeneousComponent t.1.val (targetSlot C s t.2.1) *
      homogeneousComponent (complementDegree d k t.1).val (targetSlot C s t.2.2)
  else 0

omit [Fintype V] in
private theorem target_product_mem (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d : ℕ) (k : Fin (d + 1)) (hk : 1 < k.val)
    (i : GateSlots V s) :
    homogeneousComponent k.val (targetSlot C s i) ∈
      Submodule.span K (Set.range (targetProduct C s d k)) := by
  let W := Submodule.span K (Set.range (targetProduct C s d k))
  have hv (x : V) : homogeneousComponent k.val (X x : MvPolynomial V K) ∈ W := by
    rw [component_X_high _ hk]
    exact W.zero_mem
  have hp : ∀ (a b : ℕ), 0 < a → 0 < b → a + b = k.val →
      ∀ u v : WireRef K V C.size,
        homogeneousComponent a (evalWire C.dag u) *
          homogeneousComponent b (evalWire C.dag v) ∈ W := by
    intro a b ha hb hab u v
    rcases component_wire_slot C hs ha u with hu | ⟨i, hi⟩
    · rw [hu, zero_mul]
      exact W.zero_mem
    rcases component_wire_slot C hs hb v with hv' | ⟨l, hl⟩
    · rw [hv', mul_zero]
      exact W.zero_mem
    rw [hi, hl]
    let a' : Fin (d + 1) := ⟨a, by omega⟩
    have hg : validSplit d k a' := by
      change 0 < a ∧ a < k.val
      omega
    have hrest : (complementDegree d k a').val = b := by
      change k.val - a = b
      omega
    refine Submodule.subset_span ⟨(a', i, l), ?_⟩
    change (if validSplit d k a' then
      homogeneousComponent a (targetSlot C s i) *
        homogeneousComponent (complementDegree d k a').val (targetSlot C s l)
      else 0) = _
    rw [ite_eq_left hg, hrest]
  have hw := component_mem k.val (by omega) W C.dag hv hp
  change homogeneousComponent _ (targetSlot C s i) ∈ W
  rcases i with x | (g | u)
  · exact hv x
  · simp only [targetSlot]
    split
    · rename_i h
      change homogeneousComponent _ (evalWire C.dag (.inr (.inr ⟨g.val, h⟩))) ∈ W
      exact hw (.inr (.inr ⟨g.val, h⟩))
    · rw [map_zero]
      exact W.zero_mem
  · exact hw C.output

theorem existsLinearCoeff (C : ArithmeticCircuit K V) (s : ℕ)
    (i : GateSlots V s) :
    ∃ a : V → K, (∑ x, MvPolynomial.C (a x) * X x) =
      homogeneousComponent 1 (targetSlot C s i) := by
  obtain ⟨a, h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (target_linear_mem C s i)
  exact ⟨a, by simpa only [smul_eq_C_mul] using h⟩

theorem existsProductCoeff (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d : ℕ) (k : Fin (d + 1)) (hk : 1 < k.val)
    (i : GateSlots V s) :
    ∃ a : Terms (GateSlots V s) d → K,
      (∑ t, MvPolynomial.C (a t) * targetProduct C s d k t) =
        homogeneousComponent k.val (targetSlot C s i) := by
  obtain ⟨a, h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (target_product_mem C hs d k hk i)
  exact ⟨a, by simpa only [smul_eq_C_mul] using h⟩

noncomputable def linearCoeff (C : ArithmeticCircuit K V) (s : ℕ)
    (i : GateSlots V s) : V → K :=
  Classical.choose (existsLinearCoeff C s i)

private theorem linearCoeff_spec (C : ArithmeticCircuit K V) (s : ℕ)
    (i : GateSlots V s) :
    ∑ x, MvPolynomial.C (linearCoeff C s i x) * X x =
      homogeneousComponent 1 (targetSlot C s i) :=
  Classical.choose_spec (existsLinearCoeff C s i)

noncomputable def productCoeff (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d : ℕ) (k : Fin (d + 1)) (i : GateSlots V s) :
    Terms (GateSlots V s) d → K :=
  if hk : 1 < k.val then Classical.choose (existsProductCoeff C hs d k hk i)
  else 0

private theorem productCoeff_spec (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d : ℕ) (k : Fin (d + 1)) (hk : 1 < k.val)
    (i : GateSlots V s) :
    ∑ t, MvPolynomial.C (productCoeff C hs d k i t) * targetProduct C s d k t =
      homogeneousComponent k.val (targetSlot C s i) := by
  rw [productCoeff, dite_eq_left hk]
  exact Classical.choose_spec (existsProductCoeff C hs d k hk i)

/-- A single assignment specializes every universal component in every slot. -/
noncomputable def parametersOf (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d : ℕ) : Parameters V (GateSlots V s) d → K
  | .inl i => (targetSlot C s i).coeff 0
  | .inr (.inl (i, x)) => linearCoeff C s i x
  | .inr (.inr (k, i, t)) => productCoeff C hs d k i t

/-- Formal scalar specialization of the parameters, leaving the x variables. -/
noncomputable def specialize {J : Type*} {d : ℕ} (a : Parameters V J d → K) :
    MvPolynomial (Vars V J d) K →ₐ[K] MvPolynomial V K :=
  MvPolynomial.aeval (Sum.elim X (fun p => MvPolynomial.C (a p)))

omit [Fintype V] in
@[simp] theorem specialize_X_input {J : Type*} {d : ℕ}
    (a : Parameters V J d → K) (x : V) :
    specialize a (X (.inl x)) = X x := by simp [specialize]

omit [Fintype V] in
@[simp] theorem specialize_X_param {J : Type*} {d : ℕ}
    (a : Parameters V J d → K) (p : Parameters V J d) :
    specialize a (X (.inr p)) = MvPolynomial.C (a p) := by simp [specialize]

/-- Once a degree has been filled, that table entry specializes to exactly
the corresponding native homogeneous component of the supplied circuit. -/
theorem table_specializes (C : ArithmeticCircuit K V) {s : ℕ}
    (hs : C.size ≤ s) (d n : ℕ) (hn : n ≤ d) (i : GateSlots V s)
    (k : Fin (d + 1)) (hk : k.val ≤ n) :
    specialize (parametersOf C hs d)
        ((table K V (GateSlots V s) d n).eval (i, k)) =
      homogeneousComponent k.val (targetSlot C s i) := by
  induction n generalizing k i with
  | zero =>
      have h0 : k.val = 0 := by omega
      simp [table, initialTable_eval, h0, constVar, parametersOf]
  | succ n ih =>
      rw [table, dite_eq_left hn, stepTable_eval]
      have hnd : n ≤ d := by omega
      let j : Fin (d + 1) := ⟨n + 1, by omega⟩
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, hkj]
        by_cases hj : j.val = 1
        · rw [ite_eq_left hj, hj]
          simp only [map_sum, map_mul, linearVar, specialize_X_param, parametersOf,
            specialize_X_input]
          exact linearCoeff_spec C s i
        · rw [ite_eq_right hj, map_sum]
          have hhigh : 1 < j.val := by
            change n + 1 ≠ 1 at hj
            change 1 < n + 1
            omega
          rw [← productCoeff_spec C hs d j hhigh i]
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : validSplit d j t.1
          · rw [ite_eq_left ht, targetProduct, ite_eq_left ht, map_mul, map_mul]
            have ha : t.1.val ≤ n := by
              have := ht.2
              change t.1.val < n + 1 at this
              omega
            have hb : (complementDegree d j t.1).val ≤ n := by
              change n + 1 - t.1.val ≤ n
              have := ht.1
              omega
            rw [ih hnd t.2.1 t.1 ha, ih hnd t.2.2 _ hb]
            simp [productVar, parametersOf, mul_assoc]; rfl
          · rw [ite_eq_right ht, targetProduct, ite_eq_right ht, map_zero, mul_zero]
      · rw [ite_eq_right hkj]
        have hk' : k.val ≤ n := by
          have : k.val ≠ n + 1 := fun h => hkj (Fin.ext h)
          omega
        exact ih hnd i k hk'

/-- Every circuit of at most s gates and output degree at most d is obtained
by scalar specialization of the same universal circuit. -/
theorem specializes (C : ArithmeticCircuit K V) {s d : ℕ}
    (hs : C.size ≤ s) (hd : C.eval.totalDegree ≤ d) :
    specialize (parametersOf C hs d)
      ((circuit K V (GateSlots V s) d (outputSlot V s)).eval) = C.eval := by
  rw [circuit_eval, map_sum]
  trans (∑ k : Fin (d + 1), homogeneousComponent k.val C.eval)
  · apply Finset.sum_congr rfl
    intro k _
    exact table_specializes C hs d d le_rfl (outputSlot V s) k (Nat.le_of_lt_succ k.isLt)
  rw [Fin.sum_univ_eq_sum_range (fun n => homogeneousComponent n C.eval) (d+1)]
  calc
    _ = ∑ i ∈ Finset.range (C.eval.totalDegree + 1), homogeneousComponent i C.eval := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
      intro k hk hn
      have hlt : C.eval.totalDegree < k := by
        simp only [Finset.mem_range] at hn
        omega
      exact homogeneousComponent_eq_zero _ _ hlt
    _ = _ := sum_homogeneousComponent C.eval

end TruthMines.Core.Complexity.DivisionFree.Universal
