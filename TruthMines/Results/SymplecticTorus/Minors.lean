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

lemma exact_dimensions (ht : A.hasThird) (hx : A.sector g x) :
    FiniteDimensional ℚ A.orbSecond ∧ finrank ℚ A.orbSecond = 7 := by
  obtain ⟨b⟩ := Mirror.basis (show A.Mirror g from ⟨x,hx⟩)
  have hi := (basis_frame b).injective ht hx
  let e := LinearEquiv.ofBijective _ ⟨hi,coordinates_surjective ht hx b⟩
  exact ⟨FiniteDimensional.of_injective _ hi,
    by rw [e.finrank_eq,finrank_pi,Fintype.card_fin]⟩

omit [Finite G] in
lemma restriction_radical (ht : A.hasThird) (hx : A.sector g x) (w : A.orbSecond)
    (u : A.slice g) :
    (∀ v, (A.restriction g x w).2 ![u,v] = 0) ↔
    ∀ v : Λ, w.val.1 ![A.includeSlice g u,v] = 0 := by
  have e (v : A.slice g) : (A.restriction g x w).2 ![u,v] =
      entry w (A.includeSlice g u) (A.includeSlice g v) := by
    change w.val.1 (fun k => A.includeSlice g (![u,v] k)) = _
    unfold entry
    apply congrArg
    funext k
    fin_cases k <;> rfl
  simp only [e]
  constructor
  · intro h
    apply (involutions ht (show A.Mirror g from ⟨x,hx⟩)).row u.val.property w
    intro v hv
    exact h ⟨⟨v.val,hv⟩,v.property⟩
  · exact fun h v => h (A.includeSlice g v)

lemma canonical_restriction (ht : A.hasThird) (hx : A.sector g x) :
    Function.Bijective (A.restriction g x) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    obtain ⟨b⟩ := Mirror.basis (show A.Mirror g from ⟨x,hx⟩)
    apply second_zero _ (sector_values ht hx w (congrArg Prod.fst h))
    apply (basis_frame b).entry_all (involutions ht ⟨x,hx⟩)
    intro i j
    refine (restriction_radical ht hx w (b i)).mp ?_ (A.framePoints g b j)
    intro u
    rw [h]
    rfl
  · rintro ⟨t,f⟩
    let := Fintype.ofFinite G
    obtain ⟨w,h,he⟩ := extend_form ht hx f t
    exact ⟨w,Prod.ext h (AlternatingMap.ext he)⟩

end TruthMines.Results.SymplecticTorus.Action
