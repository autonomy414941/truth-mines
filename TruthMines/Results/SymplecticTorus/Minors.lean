module

public import TruthMines.Results.SymplecticTorus.Transfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


section

variable {M : Type} [AddCommGroup M]

def minor (b : Basis (Fin 4) ℤ M) (i j : Fin 4) : M [⋀^Fin 2]→ₗ[ℤ] ℚ where
  toFun v := (b.coord i (v 0) : ℚ) * b.coord j (v 1) - (b.coord i (v 1) : ℚ) * b.coord j (v 0)
  map_update_add' v l u w := by
    fin_cases l <;> simp [Function.update] <;> ring
  map_update_smul' v l c u := by
    fin_cases l <;> simp [Function.update,zsmul_eq_mul] <;> ring
  map_eq_zero_of_eq' v l m e h := by
    fin_cases l <;> fin_cases m <;> try exact (h rfl).elim
    · change v 0 = v 1 at e
      rw [e,sub_self]
    · change v 1 = v 0 at e
      rw [e,sub_self]

lemma minor_apply (b : Basis (Fin 4) ℤ M) (i j l m : Fin 4) :
    minor b i j ![b l,b m] =
      (if l = i ∧ m = j then 1 else 0) - (if m = i ∧ l = j then 1 else 0) := by
  change (b.coord i (b l) : ℚ) * ↑(b.coord j (b m)) -
      (b.coord i (b m) : ℚ) * ↑(b.coord j (b l)) = _
  simp only [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp [← ite_and, mul_ite, and_comm]

def fromEntries (b : Basis (Fin 4) ℤ M) (c : Fin 7 → ℚ) : M [⋀^Fin 2]→ₗ[ℤ] ℚ :=
  c 1 • minor b 0 1 + c 2 • minor b 0 2 + c 3 • minor b 0 3 +
    c 4 • minor b 1 2 + c 5 • minor b 1 3 + c 6 • minor b 2 3

end

variable [Finite G] [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma coordinates_surjective (ht : A.hasThird) (hx : A.sector g x)
    (b : Basis (Fin 4) ℤ (A.slice g)) :
    Function.Surjective (A.coordinates g x (A.framePoints g b)) := by
  classical
  let := Fintype.ofFinite G
  intro c
  obtain ⟨w,hw,hw'⟩ := extend_form ht hx (fromEntries b c) (c 0)
  have he (i j : Fin 4) : entry w (A.framePoints g b i) (A.framePoints g b j) =
      fromEntries b c ![b i,b j] := by
    have e : ![A.framePoints g b i,A.framePoints g b j] =
        fun k => A.includeSlice g (![b i,b j] k) := by
      funext u
      fin_cases u <;> rfl
    rw [entry,e,hw']
  refine ⟨w,?_⟩
  simp only [coordinates, LinearMap.coe_mk, AddHom.coe_mk, he, hw]
  funext i
  fin_cases i <;> simp [fromEntries, smul_apply, minor_apply]

lemma leading_surjective (ht : A.hasThird) (hx : A.sector g x)
    (b : Basis (Fin 4) ℤ (A.slice g)) :
    Function.Surjective (A.leading g x (A.framePoints g b)) := by
  intro c
  obtain ⟨w,h⟩ := coordinates_surjective ht hx b ![c 0,c 1,c 2,c 3,0,0,0]
  refine ⟨w,?_⟩
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

lemma exact_dimensions (ht : A.hasThird) (hx : A.sector g x) :
    FiniteDimensional ℚ A.orbSecond ∧ finrank ℚ A.orbSecond = 7 ∧
    ∃ v : Λ, v ≠ 0 ∧ (v : V) ∈ A.normal g ∧
      finrank ℚ (A.orbSecond ⧸ A.vanishing v) = 4 := by
  obtain ⟨b⟩ := Mirror.basis (show A.Mirror g from ⟨x,hx⟩)
  have hb := basis_frame b
  have hi := hb.injective ht hx
  let := FiniteDimensional.of_injective _ hi
  have e := LinearEquiv.ofBijective _ ⟨hi,coordinates_surjective ht hx b⟩
  refine ⟨inferInstance,?_,_,hb.ne,hb.mem 0,?_⟩
  · rw [e.finrank_eq,finrank_pi,Fintype.card_fin]
  · have h : LinearMap.ker (A.leading g x (A.framePoints g b)) =
        A.vanishing (A.framePoints g b 0) := by
      refine le_antisymm (hb.radical ht hx) ?_
      rintro w ⟨he,hr⟩
      rw [LinearMap.mem_ker]
      funext i
      fin_cases i
      · exact he _ _
      · exact hr _
      · exact hr _
      · exact hr _
    rw [← h,(LinearMap.quotKerEquivOfSurjective _ (leading_surjective ht hx b)).finrank_eq,
      finrank_pi,Fintype.card_fin]

end TruthMines.Results.SymplecticTorus.Action
