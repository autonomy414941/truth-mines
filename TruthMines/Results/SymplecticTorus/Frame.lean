module

public import TruthMines.Results.SymplecticTorus.Rigidity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Extend a rational linear functional on the lattice to a real linear
functional on the tangent space. -/
lemma extend_lattice (p : Λ →ₗ[ℤ] ℚ) :
    ∃ P : V →ₗ[ℝ] ℝ, ∀ u : Λ, P u = (p u : ℝ) := by
  let b := finBasis ℤ Λ
  let e := b.ofZLatticeBasis ℝ Λ
  let P := e.constr ℝ (fun i => (p (b i) : ℝ))
  let q : Λ →ₗ[ℤ] ℝ :=
    { toFun := fun v => ↑(p v)
      map_add' := by intros; simp
      map_smul' := by intros; simp [zsmul_eq_mul] }
  have he : (P.restrictScalars ℤ).comp Λ.subtype = q := by
    apply b.ext
    intro i
    change P (b i) = (p (b i) : ℝ)
    rw [← b.ofZLatticeBasis_apply ℝ Λ i]
    exact e.constr_basis ℝ _ i
  exact ⟨P,fun u => LinearMap.congr_fun he u⟩

omit [FiniteDimensional ℝ V] in
lemma lattice_span (A : Action G V Λ) (g : G) :
    Submodule.span ℝ {v | v ∈ Λ ∧ v ∈ A.normal g} = A.normal g := by
  apply le_antisymm (Submodule.span_le.mpr fun _ hv => hv.2)
  have h : A.normal g = Submodule.span ℝ ((A.move g) '' (Λ : Set V)) := by
    rw [← Submodule.map_span, IsZLattice.span_top, Submodule.map_top]
    rfl
  conv_lhs => rw [h]
  apply Submodule.span_mono
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨A.move_integral g hv, A.move_mem _ _⟩

/-- Four integral points spanning the normal over the reals suffice. -/
structure Frame (A : Action G V Λ) (g : G) (b : Fin 4 → Λ) : Prop where
  mem : ∀ i, (b i : V) ∈ A.normal g
  ne : b 0 ≠ 0
  span : Submodule.span ℝ (Set.range fun i => (b i : V)) = A.normal g

lemma Mirror.frame (hg : A.Mirror g) : ∃ b, A.Frame g b := by
  classical
  obtain ⟨s,hs,hs',hi⟩ := exists_linearIndependent ℝ {v | v ∈ Λ ∧ v ∈ A.normal g}
  rw [lattice_span] at hs'
  let : Fintype s := hi.setFinite.fintype
  have hr := finrank_span_eq_card hi
  rw [Subtype.range_coe,hs',hg.dim] at hr
  let e := (Fintype.equivFinOfCardEq hr.symm).symm
  let b : Fin 4 → Λ := fun i => ⟨e i,(hs (e i).property).1⟩
  refine ⟨b,fun i => (hs (e i).property).2,?_,?_⟩
  · intro h
    exact hi.ne_zero (e 0) (congrArg Subtype.val h)
  · have eq : Set.range (fun i => (b i : V)) = s := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).property
      · intro hv
        obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
        exact ⟨i,congrArg Subtype.val hi⟩
    rw [eq, hs']

lemma Frame.detect {b : Fin 4 → Λ} (hb : A.Frame g b) (p : Λ →ₗ[ℤ] ℚ)
    (he : ∀ i, p (b i) = 0) {u : Λ} (hu : (u : V) ∈ A.normal g) : p u = 0 := by
  obtain ⟨P,hP⟩ := extend_lattice p
  have hz : A.normal g ≤ LinearMap.ker P := by
    rw [← hb.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change P (b i) = 0
    rw [hP, he, Rat.cast_zero]
  have hp := LinearMap.mem_ker.mp (hz hu)
  rw [hP] at hp
  exact_mod_cast hp

lemma Mirror.detect (hg : A.Mirror g) (p : Λ →ₗ[ℤ] ℚ)
    (he : ∀ k (u : Λ), (u : V) ∈ A.normal (k*g*k⁻¹) → p u = 0) (v : Λ) :
    p v = 0 := by
  obtain ⟨P,hP⟩ := extend_lattice p
  have h₁ (k : G) : A.normal (k*g*k⁻¹) ≤ LinearMap.ker P := by
    rw [← lattice_span A (k*g*k⁻¹)]
    apply Submodule.span_le.mpr
    rintro u ⟨hu,hu'⟩
    change P (⟨u,hu⟩ : Λ) = 0
    rw [hP, he k _ hu', Rat.cast_zero]
  have h₂ : (⊤ : Submodule ℝ V) ≤ LinearMap.ker P := by
    rw [← hg.orbit]
    exact iSup_le h₁
  have hp : P v = 0 := h₂ (Submodule.mem_top)
  rw [hP] at hp
  exact_mod_cast hp

end TruthMines.Results.SymplecticTorus.Action
