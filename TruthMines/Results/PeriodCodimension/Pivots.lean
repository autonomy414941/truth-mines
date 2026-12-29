module

public import TruthMines.Results.PeriodCodimension.Statement
public import TruthMines.Results.PeriodCodimension.Urn
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! Leading monomials count the dimension of a space of forms. -/

@[expose] public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function

variable {σ K : Type*} [Fintype σ] [Field K]

variable (m : MonomialOrder σ) {n : ℕ} {U : Submodule K (MvPolynomial σ K)}

open scoped Classical

theorem finite_forms (hU : U ≤ homogeneousSubmodule σ K n) : Module.Finite K U := by
  let : Module.Finite K (homogeneousSubmodule σ K n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective hU)

/-- Exponents attained as the leading exponent in a homogeneous system. -/
noncomputable def pivots (n : ℕ) (U : Submodule K (MvPolynomial σ K)) :
    Finset (σ →₀ ℕ) :=
  (layer σ n).filter fun x => ∃ p ∈ U, p ≠ 0 ∧ m.degree p = x

theorem mem_pivots {x : σ →₀ ℕ} (hU : U ≤ homogeneousSubmodule σ K n) :
    x ∈ pivots m n U ↔ ∃ p ∈ U, p ≠ 0 ∧ m.degree p = x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨p,hp,hn,rfl⟩ := h
  exact mem_layer.mpr ((mem_homogeneousSubmodule _ _).mp (hU hp) |>.degree_eq_sum_deg_support
    (m.degree_mem_support hn)).symm

private theorem enough_pivots (hU : U ≤ homogeneousSubmodule σ K n) :
    Module.finrank K U ≤ (pivots m n U).card := by
  let eval : U →ₗ[K] (↥(pivots m n U) → K) :=
    LinearMap.pi fun i => (lcoeff K i.val).comp U.subtype
  have hinj : Injective eval := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra h
    have hn : p.val ≠ 0 := fun h0 => h (Subtype.ext h0)
    have hi : m.degree p.val ∈ pivots m n U :=
      (mem_pivots m hU).mpr ⟨p.val,p.property,hn,rfl⟩
    exact hn (m.coeff_degree_eq_zero_iff.mp (congrFun hp ⟨_,hi⟩))
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective hinj)

omit [Fintype σ] in
private theorem independent (A : Finset (σ →₀ ℕ)) (v : ↥A → U)
    (nz : ∀ i, (v i).val ≠ 0) (lead : ∀ i, m.degree (v i).val = i.val) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let B := univ.filter (fun j => g j ≠ 0)
  obtain ⟨k,hk,hmax⟩ := B.exists_max_image (fun j => m.toSyn j.val)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let c : U →ₗ[K] K := (lcoeff K k.val).comp U.subtype
  have ht := congrArg c hg
  rw [map_sum, map_zero, sum_eq_single_of_mem k (mem_univ _)] at ht
  · rw [map_smul, smul_eq_mul] at ht
    have hv : c (v k) ≠ 0 := by
      change (v k).val.coeff k.val ≠ 0
      rw [← lead k, Ne, m.coeff_degree_eq_zero_iff]
      exact nz k
    exact mul_ne_zero (mem_filter.mp hk).2 hv ht
  · intro j _ hj
    rw [map_smul, smul_eq_mul]
    by_cases hz : g j = 0
    · rw [hz, zero_mul]
    apply mul_eq_zero.mpr
    right
    change (v j).val.coeff k.val = 0
    by_contra hh
    have hle := m.le_degree (MvPolynomial.mem_support_iff.mpr hh)
    rw [lead] at hle
    exact hj (Subtype.ext (m.toSyn.injective
      (le_antisymm (hmax j (mem_filter.mpr ⟨mem_univ _,hz⟩)) hle)))

theorem count_pivots (hU : U ≤ homogeneousSubmodule σ K n) :
    (pivots m n U).card = Module.finrank K U := by
  let := finite_forms hU
  refine le_antisymm ?_ (enough_pivots m hU)
  have hex (i : ↥(pivots m n U)) :
      ∃ v : U, v.val ≠ 0 ∧ m.degree v.val = i.val := by
    obtain ⟨p,hp,hp',he⟩ := (mem_pivots m hU).mp i.property
    exact ⟨⟨p,hp⟩,hp',he⟩
  choose v hn he using hex
  simpa only [Fintype.card_coe] using (independent m _ v hn he).fintype_card_le_finrank

theorem full_pivots (K : Type*) [Field K] (n : ℕ) :
    pivots m n (homogeneousSubmodule σ K n) = layer σ n := by
  ext x
  refine ⟨fun h => (mem_filter.mp h).1, fun hx => ?_⟩
  apply (mem_pivots m le_rfl).mpr
  refine ⟨monomial x 1, isHomogeneous_monomial _ (mem_layer.mp hx), ?_, ?_⟩
  · simp
  · simp [m.degree_monomial]

theorem size_eq_card (σ K : Type*) [Fintype σ] [Field K] (n : ℕ) :
    size σ K n = (layer σ n).card := by
  let := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  unfold size
  rw [← count_pivots MonomialOrder.lex (le_refl (homogeneousSubmodule σ K n)), full_pivots]

end TruthMines.Results.PeriodCodimension
