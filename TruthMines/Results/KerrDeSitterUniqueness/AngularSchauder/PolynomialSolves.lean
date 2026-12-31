/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosineOperator

/-! # Exact triangular polynomial solvability of the zonal operator -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

open Set
open scoped NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {m : ℕ} {α : ℝ≥0}

/-- The genuine constant-one element. -/
def angularOne (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) : EvenPeriodic2 m α :=
  cosineMonomialHolder m α hα 0 0

@[simp] theorem angularOne_apply (m : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (z : ℝ × ℝ) :
    angularOne m α hα z = 1 := by simp [angularOne,cosineMonomial]

/-- Center the actual weighted mean for zero shift. For nonzero shift
the map is the identity. -/
def angularCenter (hα : α ≤ 1) (i j : ℕ) (ν : ℝ) :
    EvenPeriodic2 m α →L[ℝ] EvenPeriodic2 m α :=
  if ν=0 then ContinuousLinearMap.id ℝ _ -
    (angularMeanCLM i j).smulRight (angularOne m α hα)
  else ContinuousLinearMap.id ℝ _

theorem angularCenter_apply (hα : α ≤ 1) (i j : ℕ) (ν : ℝ) (v : EvenPeriodic2 m α) :
    angularCenter hα i j ν v =
      if ν=0 then v-angularMeanCLM i j v • angularOne m α hα else v := by
  by_cases h : ν=0 <;> simp [angularCenter,h,ContinuousLinearMap.smulRight_apply]

theorem angularMeanCLM_one (hα : α ≤ 1) (i j : ℕ) :
    angularMeanCLM i j (angularOne m α hα) = 1 := by
  rw [angularMeanCLM_apply,show (angularOne m α hα : ℝ × ℝ → ℝ)=fun _=>1 from funext (angularOne_apply _ _ _),
    ← angularMass,div_self (angularMass_pos _ _).ne']

theorem angularCenter_operator (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) :
    angularCenter hα₁ i j ν (weightedAngularOperator hα hα₁ i j k ν u) =
      weightedAngularOperator hα hα₁ i j k ν u := by
  rw [angularCenter_apply]
  by_cases h : ν = 0
  · subst ν
    rw [ite_eq_left rfl,show weightedAngularOperator hα hα₁ i j k 0 u = weightedAngularLaplacian hα hα₁ i j k u by
      simp [weightedAngularOperator],weightedAngularLaplacian_mean_zero,zero_smul,sub_zero]
  · simp [h]

/-- The actual polynomial submodule of the native Hölder space. -/
def nativeCosineSubmodule (m : ℕ) (α : ℝ≥0) : Submodule ℝ (EvenPeriodic2 m α) :=
  { carrier := {u | IsCosinePolynomial (u : ℝ × ℝ → ℝ)}
    zero_mem' := cosinePolynomialSpace.zero_mem
    add_mem' := by
      intro u v hu hv
      change IsCosinePolynomial ((u+v : EvenPeriodic2 m α) : ℝ × ℝ → ℝ)
      rw [show ((u+v : EvenPeriodic2 m α) : ℝ × ℝ → ℝ) = (u : ℝ × ℝ → ℝ)+(v : ℝ × ℝ → ℝ) from
        funext (EvenPeriodic2.add_apply u v)]
      exact cosinePolynomialSpace.add_mem hu hv
    smul_mem' := by
      intro c u hu
      change IsCosinePolynomial ((c • u : EvenPeriodic2 m α) : ℝ × ℝ → ℝ)
      rw [show ((c • u : EvenPeriodic2 m α) : ℝ × ℝ → ℝ) = c • (u : ℝ × ℝ → ℝ) from
        funext (EvenPeriodic2.smul_apply c u)]
      exact cosinePolynomialSpace.smul_mem c hu }

theorem mem_nativeCosineSubmodule (u : EvenPeriodic2 m α) :
    u ∈ nativeCosineSubmodule m α ↔ IsCosinePolynomial (u : ℝ × ℝ → ℝ) := Iff.rfl

theorem cosineMonomialHolder_mem (hα : α ≤ 1) (a b : ℕ) :
    cosineMonomialHolder m α hα a b ∈ nativeCosineSubmodule m α := by
  rw [mem_nativeCosineSubmodule,show (cosineMonomialHolder m α hα a b : ℝ × ℝ → ℝ) = cosineMonomial a b from
    funext (cosineMonomialHolder_apply _ _ _ _ _)]
  exact cosineMonomial_mem a b

/-- Solve each centered monomial by a polynomial, using its strictly
negative diagonal except for the unshifted constant. -/
theorem exists_cosineMonomial_solution (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν) (a b : ℕ) :
    ∃ u ∈ nativeCosineSubmodule (m+2) α,
      weightedAngularOperator hα hα₁ i j k ν u =
      angularCenter hα₁ i j ν (cosineMonomialHolder m α hα₁ a b) := by
  let L := weightedAngularOperator (m := m) hα hα₁ i j k ν
  let P := angularCenter (m := m) hα₁ i j ν
  let M := fun a b : ℕ => cosineMonomialHolder m α hα₁ a b
  let N := fun a b : ℕ => cosineMonomialHolder (m+2) α hα₁ a b
  let S := nativeCosineSubmodule (m+2) α
  have hN (a b : ℕ) : N a b ∈ S := cosineMonomialHolder_mem hα₁ a b
  have hh : ∀ d : ℕ, ∀ a b : ℕ, a+b=d → ∃ u ∈ S, L u = P (M a b) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hab
      let A : ℝ := k^2*(a:ℝ)*((a:ℝ)-1)
      let B : ℝ := (b:ℝ)*((b:ℝ)-1)
      let w : ℝ := k^2*(a:ℝ)*((a:ℝ)+i)+(b:ℝ)*((b:ℝ)+j)+ν
      by_cases hw : w=0
      · have h₁ : 0 ≤ k^2*(a:ℝ)*((a:ℝ)+i) := by positivity
        have h₂ : 0 ≤ (b:ℝ)*((b:ℝ)+j) := by positivity
        have ha0 : a=0 := by
          by_contra ha
          have hapos : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_ne_zero ha
          have hpos : 0 < k^2*(a:ℝ)*((a:ℝ)+i) := by positivity
          dsimp [w] at hw
          linarith
        have hb0 : b=0 := by
          by_contra hb
          have hbpos : (0:ℝ)<b := by exact_mod_cast Nat.pos_of_ne_zero hb
          have hpos : 0 < (b:ℝ)*((b:ℝ)+j) := by positivity
          dsimp [w] at hw
          linarith
        have hν0 : ν=0 := by simpa [w,ha0,hb0] using hw
        refine ⟨0,S.zero_mem,?_⟩
        rw [map_zero,ha0,hb0]
        change 0 = angularCenter hα₁ i j ν (angularOne m α hα₁)
        rw [hν0,angularCenter_apply,ite_eq_left rfl,angularMeanCLM_one,one_smul,sub_self]
      · have hA : ∃ u ∈ S, L u = A • P (M (a-2) b) := by
          by_cases ha : 2 ≤ a
          · obtain ⟨u,hu,he⟩ := ih ((a-2)+b) (by omega) (a-2) b rfl
            exact ⟨A • u,S.smul_mem _ hu,by rw [map_smul,he]⟩
          · have hA0 : A=0 := by
              dsimp [A]
              have ha' : a=0 ∨ a=1 := by omega
              rcases ha' with h | h <;> simp [h]
            exact ⟨0,S.zero_mem,by rw [map_zero,hA0,zero_smul]⟩
        have hB : ∃ u ∈ S, L u = B • P (M a (b-2)) := by
          by_cases hb : 2 ≤ b
          · obtain ⟨u,hu,he⟩ := ih (a+(b-2)) (by omega) a (b-2) rfl
            exact ⟨B • u,S.smul_mem _ hu,by rw [map_smul,he]⟩
          · have hB0 : B=0 := by
              dsimp [B]
              have hb' : b=0 ∨ b=1 := by omega
              rcases hb' with h | h <;> simp [h]
            exact ⟨0,S.zero_mem,by rw [map_zero,hB0,zero_smul]⟩
        obtain ⟨u,hu,heu⟩ := hA
        obtain ⟨v,hv,hev⟩ := hB
        have he : L (N a b) = A • M (a-2) b+B • M a (b-2)-w • M a b :=
          weightedAngularOperator_monomial hα hα₁ i j a b k ν
        have he' := congrArg P he
        rw [show P (L (N a b)) = L (N a b) from angularCenter_operator hα hα₁ i j k ν _,
          map_sub,map_add,map_smul,map_smul,map_smul] at he'
        refine ⟨(-w⁻¹) • (N a b-u-v),S.smul_mem _ (S.sub_mem (S.sub_mem (hN a b) hu) hv),?_⟩
        rw [map_smul,map_sub,map_sub,he',heu,hev]
        have hcancel : A • P (M (a-2) b) + B • P (M a (b-2)) - w • P (M a b) -
            A • P (M (a-2) b) - B • P (M a (b-2)) = -w • P (M a b) := by
          calc
            _ = -(w • P (M a b)) := by abel
            _ = (-w) • P (M a b) := (neg_smul _ _).symm
        rw [hcancel,smul_smul,show -w⁻¹ * -w = 1 by field_simp,one_smul]
  exact hh (a+b) a b rfl

/-- Every actual cosine polynomial is solvable at positive shift; at
zero shift the exact weighted mean is subtracted. -/
theorem exists_cosinePolynomial_solution (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    {k ν : ℝ} (hk : 0 < k) (hν : 0 ≤ ν) (v : EvenPeriodic2 m α)
    (hv : IsCosinePolynomial (v : ℝ × ℝ → ℝ)) :
    ∃ u ∈ nativeCosineSubmodule (m+2) α,
      weightedAngularOperator hα hα₁ i j k ν u = angularCenter hα₁ i j ν v := by
  let L := weightedAngularOperator (m := m) hα hα₁ i j k ν
  let P := angularCenter (m := m) hα₁ i j ν
  let S := nativeCosineSubmodule (m+2) α
  let p : (ℝ × ℝ → ℝ) → Prop := fun f => IsCosinePolynomial f ∧
    ∀ v : EvenPeriodic2 m α, (v : ℝ × ℝ → ℝ) = f → ∃ u ∈ S, L u = P v
  have hp : p (v : ℝ × ℝ → ℝ) := by
    apply hv.induction
    · intro a b
      refine ⟨cosineMonomial_mem a b,?_⟩
      intro w hw
      have he : w = cosineMonomialHolder m α hα₁ a b := EvenPeriodic2.ext fun z =>
        (congrFun hw z).trans (cosineMonomialHolder_apply _ _ _ _ _ _).symm
      rw [he]
      exact exists_cosineMonomial_solution hα hα₁ i j hk hν a b
    · refine ⟨cosinePolynomialSpace.zero_mem,?_⟩
      intro w hw
      have h : w=0 := EvenPeriodic2.ext fun z => congrFun hw z
      exact ⟨0,S.zero_mem,by rw [h,map_zero,map_zero]⟩
    · intro f g hf hg
      refine ⟨cosinePolynomialSpace.add_mem hf.1 hg.1,?_⟩
      intro w hw
      obtain ⟨v₁,hv₁⟩ := hf.1.exists_holder m α hα₁
      obtain ⟨v₂,hv₂⟩ := hg.1.exists_holder m α hα₁
      obtain ⟨u₁,hu₁,he₁⟩ := hf.2 v₁ hv₁
      obtain ⟨u₂,hu₂,he₂⟩ := hg.2 v₂ hv₂
      have hww : w = v₁+v₂ := by
        ext z
        rw [congrFun hw z,EvenPeriodic2.add_apply,congrFun hv₁ z,congrFun hv₂ z]
        rfl
      exact ⟨u₁+u₂,S.add_mem hu₁ hu₂,by rw [map_add,he₁,he₂,hww,map_add]⟩
    · intro c f hf
      refine ⟨cosinePolynomialSpace.smul_mem c hf.1,?_⟩
      intro w hw
      obtain ⟨v₁,hv₁⟩ := hf.1.exists_holder m α hα₁
      obtain ⟨u,hu,he⟩ := hf.2 v₁ hv₁
      have hww : w = c • v₁ := by
        ext z
        rw [congrFun hw z,EvenPeriodic2.smul_apply,congrFun hv₁ z]
        rfl
      exact ⟨c • u,S.smul_mem c hu,by rw [map_smul,he,hww,map_smul]⟩
  exact hp.2 v rfl

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
