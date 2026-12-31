module
public import TruthMines.Results.ParityExtensionBarrier.MaxRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Many low-rank operators in a small linear family have a common null vector. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module
variable {n : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open LinearMap

public theorem common_null (T : F →ₗ[ℝ] E →ₗ[ℝ] E) (U : Submodule ℝ E) (S : Set F)
    {r : ℕ} (hU : finrank ℝ F * r < finrank ℝ U)
    (hr : ∀ a ∈ S, finrank ℝ (U.map (T a)) ≤ r) :
    ∃ z ∈ U, z ≠ 0 ∧ ∀ a ∈ S, T a z = 0 := by
  classical
  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent ℝ S
  have := hi.finite
  let := Fintype.ofFinite B
  let G := fun a : B => ↥(U.map (T a.val))
  let g : U →ₗ[ℝ] ((a : B) → G a) := LinearMap.pi fun a =>
    ((T a.val).domRestrict U).codRestrict _ (fun z => ⟨z.val,z.property,rfl⟩)
  have hn : ¬ Function.Injective g := by
    intro hinj
    apply hU.not_ge
    calc
      _ ≤ finrank ℝ ((a : B) → G a) := finrank_le_finrank_of_injective hinj
      _ = ∑ a : B, finrank ℝ (G a) := finrank_pi_fintype ℝ
      _ ≤ ∑ _ : B, r := sum_le_sum fun a _ => hr _ (hB a.property)
      _ = Fintype.card B * r := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi.fintype_card_le_finrank
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨x,y,he,hxy⟩ := hn
  let z := x.val - y.val
  refine ⟨z,U.sub_mem x.property y.property,sub_ne_zero.mpr (fun h => hxy (Subtype.ext h)),?_⟩
  have hk : Submodule.span ℝ S ≤ ker (T.flip z) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro a ha
    change T a (x.val - y.val) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun v : (b : B) → G b => (v ⟨a,ha⟩).val) he
  exact fun a ha => hk (Submodule.subset_span ha)

/- One parameter per mask, with a rank bound on the full accepting sector. -/
omit [FiniteDimensional ℝ E] in
public theorem choose_small {T : F →ₗ[ℝ] E →ₗ[ℝ] E} {V : Label n → E} (h : selective T V) :
    ∃ A : Label n → F, (∀ s, finrank ℝ ((sector V s 1).map (T (A s))) ≤ finrank ℝ F) ∧
      ∀ s, rejects (T (A s)) (sector V s (-1)) := by
  choose y hy hm using fun s => maximum_at T (sector V s 1)
  choose A ha hr using fun s => h s (y s) (hy s)
  exact ⟨A,fun s => small_on_sector T _ (hy s) (hm s) (ha s),hr⟩

end
end TruthMines.Results.ParityExtensionBarrier
