module

public import TruthMines.DeligneEulerSums.TransportPath
public import TruthMines.DeligneEulerSums.Endpoint
import TruthMines.Core.NumberTheory.Transcendence.Fields.Core

/-!
# Numerical coordinates at level two

The depth-one coordinates of the alternating series are minus log 2
and rational multiples of the odd zeta values. The empty string has
value one. We give both the uniform and the classical normalization.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence MixedTate.Hoffman
open Filter Topology IntermediateField
open scoped ComplexConjugate

def minusOne : Mark where
  ξ := -1
  small := by simp
  avoid := by norm_num
  log := Real.pi * Complex.I
  branch := by simp [Complex.exp_pi_mul_I]

theorem minusOne_eq {s : List ℕ} (hs : Positive s) :
    minusOne.path.val (word s) = (-1:ℂ)^s.length * euler s := by
  simpa only [euler, minusOne, Units.val_neg, Units.val_one] using minusOne.evaluation hs

theorem minusOne_single {k : ℕ} (hk : 0 < k) :
    minusOne.path.val (word [k]) = -euler [k] := by
  rw [minusOne_eq (by simpa [Positive] using hk)]
  simp

theorem minusOne_distribution : Distribution associator minusOne.path.val :=
  distribution_of_euler associator_kz fun _ hk => minusOne_single (by omega)

theorem minusOne_X : minusOne.path.val [false] = (1/2 : ℚ) * period := by
  rw [minusOne.letter_X]
  simp [minusOne, period]
  ring

theorem minusOne_Y : Complex.exp (minusOne.path.val [true]) = 2 := by
  rw [minusOne.letter_Y]
  norm_num [minusOne]

theorem harmonic_conj (s : List ℕ) (n) : conj (harmonic s n) = harmonic s n := by
  induction s generalizing n with
  | nil => simp [harmonic]
  | cons k s ih => simp [harmonic, map_sum, ih]

theorem euler_conj {s : List ℕ} (hs : Positive s) : conj (euler s) = euler s := by
  have ht := tendsto_euler hs
  apply tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_conj.tendsto _).comp ht) ht
  exact Eventually.of_forall fun n => by cases s <;> simp [partialLi, map_sum, harmonic_conj]

theorem euler_one : euler [1] = -Real.log 2 := by
  have he : Complex.exp (-euler [1]) = 2 := by
    rw [← minusOne_single (k := 1) (by decide)]
    exact minusOne_Y
  have hr := congrArg Complex.im (euler_conj (s := [1]) (by simp [Positive]))
  rw [Complex.conj_im] at hr
  have h0 : (-euler [1]).im = 0 := by rw [Complex.neg_im]; linarith
  have h := Complex.log_exp (x := -euler [1]) (by rw [h0]; exact neg_lt_zero.mpr Real.pi_pos)
    (by rw [h0]; exact Real.pi_pos.le)
  rw [he, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- All indices including the empty word, with arbitrary powers of π. -/
def products (i : ℕ × OddIndex) : ℂ := (Real.pi : ℂ)^i.1 * euler i.2.val

/-- An independent family with uniform series coordinates. -/
def alternating : Option Index → ℂ
  | none => Real.pi
  | some i => euler i.val

/-- The classical normalization. The singletons are log 2 and ζ(k)
for odd k ≥ 3. Longer strings are unchanged. -/
def normalized : List ℕ → ℂ
  | [k] => if k = 1 then Real.log 2 else riemannZeta k
  | s => euler s

def classicalValues : Option Index → ℂ
  | none => Real.pi
  | some i => normalized i.val

-- Check the order of the alphabet and the empty coordinate of the linear family.
example : Deligne [3, 1] := by
  have ho : AllOdd [3, 1] := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  refine ⟨⟨ho.positive, by decide, ?_⟩, ho⟩
  intro v hv hne hs
  have he : v = [1] := by simpa [List.suffix_cons_iff, hv, hne] using hs
  subst v
  decide

example : ¬ LyndonList [1, 3] := by
  intro h
  exact (by decide : ¬ word [1, 3] < word [3])
    (h.least [3] (by decide) (by decide) (List.suffix_cons 1 [3]))

example : products (0, ⟨[], by simp [AllOdd]⟩) = 1 := by simp [products]

theorem euler_mem_normalized (s : List ℕ) (hs : Positive s) :
    euler s ∈ qbar⟮normalized s⟯ := by
  cases s with
  | nil => exact mem_adjoin_simple_self qbar _
  | cons k s =>
    cases s with
    | cons j s => exact mem_adjoin_simple_self qbar _
    | nil =>
      have hk := hs k (by simp)
      by_cases h : k = 1
      · subst k
        rw [euler_one]
        exact neg_mem (mem_adjoin_simple_self qbar (normalized [1]))
      · have hk' : 2 ≤ k := by omega
        have hn : (2:ℂ)^(k-1) ≠ 0 := pow_ne_zero _ two_ne_zero
        have e : euler [k] = (1 - 2^(k-1)) * normalized [k] / 2^(k-1) := by
          rw [eq_div_iff hn, mul_comm, euler_single hk', normalized, ite_eq_right h]
        rw [e]
        exact div_mem (mul_mem (sub_mem (one_mem _) (pow_mem (by simp) _))
          (mem_adjoin_simple_self qbar _)) (pow_mem (by simp) _)

namespace EndpointData

variable (h : EndpointData associator minusOne.path.val)
include h

theorem independent_sums : LinearIndependent tateField fun i : OddIndex => euler i.val := by
  let c : OddIndex → tateFieldˣ := fun i => (-1)^i.val.length
  convert h.linear.units_smul c using 1
  funext i
  change _ = (c i).val • minusOne.path.val (word i.val)
  rw [minusOne_eq i.property.positive]
  simp [c, IntermediateField.smul_def, ← mul_assoc, ← mul_pow]

theorem independent_products : LinearIndependent qbar products :=
  times_pi h.independent_sums (h.algebraic.transcendental none)

theorem independent_alternating : AlgebraicIndependent qbar alternating := by
  apply h.algebraic.replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none =>
    change period ∈ qbar⟮(Real.pi:ℂ)⟯
    exact mul_mem (mul_mem (by simp) (mem_adjoin_simple_self qbar _))
      ((qbar⟮(Real.pi:ℂ)⟯).algebraMap_mem ⟨_,I_mem⟩)
  | some i =>
    change minusOne.path.val (word i.val) ∈ qbar⟮euler i.val⟯
    rw [minusOne_eq i.property.odd.positive]
    exact mul_mem (pow_mem (by simp) _) (mem_adjoin_simple_self qbar _)

theorem independent_classical : AlgebraicIndependent qbar classicalValues := by
  apply h.independent_alternating.replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none => exact mem_adjoin_simple_self qbar _
  | some i => exact euler_mem_normalized i.val i.property.odd.positive

end EndpointData

end TruthMines.DeligneEulerSums
