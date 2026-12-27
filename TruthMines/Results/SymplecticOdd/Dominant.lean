module

public import TruthMines.Results.SymplecticOdd.Statement
public import TruthMines.Results.SymplecticTorus.Minors
public import TruthMines.Results.SymplecticTorus.NoSector
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- One point is enough to test vanishing of the entire twisted part. -/
def Controls (A : Action G V Λ) (g : G) (x : V) : Prop :=
  ∀ (w : A.orbSecond), w.val.2 g x = 0 → ∀ h y, w.val.2 h y = 0

omit [FiniteDimensional ℝ V] in
lemma controls_of_orbit (hx : A.sector g x) (hc : A.ConnectedFixed g)
    (ho : ∀ h, A.Mirror h → ∃ a, a * g * a⁻¹ = h) : Controls A g x := by
  intro w e h y
  by_cases hy : A.sector h y
  · obtain ⟨a,rfl⟩ := ho h ⟨y,hy⟩
    rw [w.property.2.2.1 _ y (A.act a x)
      (hc.transport (a := a⁻¹) (by group) _ _ hy (sector_conj hx a)),w.property.2.2.2,e]
  · exact w.property.2.1 h y hy

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ] {b : Fin 4 → Λ}

lemma injective_of_control (hg : A.Scale g 4) (hc : Controls A g x)
    (hb : A.Frame g b) : Function.Injective (A.coordinates g x b) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w e
  have e₁ : entry w (b 0) (b 1) = 0 := congrFun e 1
  have e₂ : entry w (b 0) (b 2) = 0 := congrFun e 2
  have e₃ : entry w (b 0) (b 3) = 0 := congrFun e 3
  have e₄ : entry w (b 1) (b 2) = 0 := congrFun e 4
  have e₅ : entry w (b 1) (b 3) = 0 := congrFun e 5
  have e₆ : entry w (b 2) (b 3) = 0 := congrFun e 6
  apply second_zero _ (hc w (congrFun e 0))
  apply hb.entry_all hg
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | apply entry_same | assumption | rwa [entry_swap,neg_eq_zero]

/-- Four coordinates will suffice for the common radical condition. -/
def firstRow (A : Action G V Λ) (g : G) (x : V) (b : Fin 4 → Λ) :
    A.orbSecond →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun w := ![w.val.2 g x, entry w (b 0) (b 1), entry w (b 0) (b 2), entry w (b 0) (b 3)]
  map_add' := by intro u v; funext i; fin_cases i <;> rfl
  map_smul' := by intro c u; funext i; fin_cases i <;> rfl

lemma firstRow_zero (hg : A.Scale g 4) (hc : Controls A g x) (hb : A.Frame g b)
    (w : A.orbSecond) (hw : firstRow A g x b w = 0) :
    (∀ a y, w.val.2 a y = 0) ∧ ∀ v : Λ, w.val.1 ![b 0,v] = 0 := by
  refine ⟨hc w (congrFun hw 0),hb.entry_row hg w (hb.mem 0) ?_⟩
  intro i
  fin_cases i
  · exact entry_same _ _
  · exact congrFun hw 1
  · exact congrFun hw 2
  · exact congrFun hw 3

lemma two_subset {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (L : Submodule ℚ M)
    (h : 2 ≤ finrank ℚ L) : ∃ P : Submodule ℚ M, P ≤ L ∧ finrank ℚ P = 2 := by
  let b := finBasis ℚ L
  let v := b ∘ Fin.castLE h
  have hi : LinearIndependent ℚ v :=
    b.linearIndependent.comp _ (Fin.castLE_injective h)
  refine ⟨(Submodule.span ℚ (Set.range v)).map L.subtype, ?_, ?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hi, Fintype.card_fin]

lemma kill_four {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (F : M →ₗ[ℚ] Fin 4 → ℚ) (U : Submodule ℚ M) (hu : finrank ℚ U = 6) :
    ∃ Q : Submodule ℚ M, Q ≤ U ∧ finrank ℚ Q = 2 ∧ ∀ w ∈ Q, F w = 0 := by
  let f : U →ₗ[ℚ] Fin 4 → ℚ := F.comp U.subtype
  have e := LinearMap.finrank_range_add_finrank_ker (K := ℚ) (V := U) (V₂ := Fin 4 → ℚ) f
  have he := Submodule.finrank_le f.range
  rw [finrank_pi,Fintype.card_fin] at he
  have ek : 2 ≤ finrank ℚ f.ker := by omega
  obtain ⟨P,hp,ep⟩ := two_subset f.ker ek
  refine ⟨P.map U.subtype,?_,by rw [Submodule.finrank_map_subtype_eq,ep],?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    exact hp hy

omit [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma frame_ne (c : Basis (Fin 4) ℤ (A.slice g)) :
    A.framePoints g c 0 ≠ 0 := by
  intro hz
  apply c.ne_zero 0
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : Λ => (v : V)) hz

lemma conclusion (hg : A.Scale g 4) (hc : Controls A g x)
    (hd : 7 ≤ Module.rank ℚ A.orbSecond) :
    finrank ℚ A.orbSecond = 7 ∧
    ∀ U : Submodule ℚ A.orbSecond, finrank ℚ U = 6 → radicalPlane A U := by
  obtain ⟨c⟩ := hg.mirror.basis
  let b := A.framePoints g c
  have hb := basis_frame c
  have hi := injective_of_control hg hc hb
  have := Module.Finite.of_injective _ hi
  constructor
  · have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi,Fintype.card_fin] at h
    rw [← finrank_eq_rank] at hd
    exact le_antisymm h (by exact_mod_cast hd)
  intro U hu
  obtain ⟨Q,hq,eq,hk⟩ := kill_four (firstRow A g x b) U hu
  exact ⟨b 0,Q,frame_ne c,hq,eq,fun w hw => firstRow_zero hg hc hb w (hk w hw)⟩

end TruthMines.Results.SymplecticOdd
