module

public import TruthMines.HodgeChernLifting.Coordinates
import Mathlib.Tactic.Abel

/-!
# Formal normal form in the presence of the minor traces

This is a statement about the actual Maurer–Cartan functor on the given
chart. All base changes are taken *after* finding the moving centre and
frame, and these do not depend on the transverse columns or on the test
algebra.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module
open scoped TensorProduct

variable {A R U W ι κ K : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Fintype ι] [Fintype κ]

namespace Frame

variable (C : Frame A U W ι)

/-- The transverse vectors are independent modulo the kernel of the
closed-fibre differential. -/
def transverse (h : κ → U) : Prop :=
  ∀ r : κ → A, C.d (mix r h) ∈ thick W (maximalIdeal A) →
    ∀ p, r p ∈ maximalIdeal A

private theorem columns_congr (x : U) (w : ι → U)
    (hx : x ∈ thick U (maximalIdeal A))
    (hw : ∀ i, w i - C.v i ∈ thick U (maximalIdeal A))
    (h : κ → U) (a : (κ ⊕ Sym2 ι) → A) :
    C.columns x w h a -
      (C.d (mix (fun p => a (.inl p)) h) +
        C.contract (fun i j => a (.inr s(i,j)))) ∈ thick W (maximalIdeal A) := by
  simp only [columns, LinearMap.coe_mk, AddHom.coe_mk, contract,
    mix_apply, map_sum, map_smul, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun p _ => ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  · rw [← smul_sub, show C.linearAt x (h p) = C.d (h p) + C.bracket x (h p) from rfl,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (thick_map (C.bracket.flip (h p)) hx)
  · rw [← smul_sub]
    apply Submodule.smul_mem
    rw [show C.prod (w i) (w j) - C.prod (C.v i) (C.v j) =
        C.prod (w i - C.v i) (w j) + C.prod (C.v i) (w j - C.v j) by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel]
    exact Submodule.add_mem _ (thick_map (C.prod.flip (w j)) (hw i))
      (thick_map (C.prod (C.v i)) (hw j))

end Frame

variable [Ring R] [Algebra A R] [Field K] [CharZero K] [Nontrivial ι]
  {C : Frame A U W ι} (P : Ambient C R)

theorem Ambient.columns_independent (ρ : A →+* K)
    (h₂ : IsUnit (2:A)) (hr : Residue ρ)
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ)
    (x : U) (w : ι → U) (hx : x ∈ thick U (maximalIdeal A))
    (hw : ∀ i, w i - C.v i ∈ thick U (maximalIdeal A))
    (h : κ → U) (hh : C.transverse h)
    (a : (κ ⊕ Sym2 ι) → A)
    (ha : C.columns x w h a ∈ thick W (maximalIdeal A)) :
    ∀ i, a i ∈ maximalIdeal A := by
  let u := mix (fun p => a (.inl p)) h
  let b := fun i j => a (.inr s(i,j))
  have he : C.d u + C.contract b ∈ thick W (maximalIdeal A) :=
    (Submodule.sub_mem_iff_right _ ha).mp (C.columns_congr x w hx hw h a)
  have hz : C.contract b ∈ C.boundaries := by
    rw [C.mem_boundaries]
    refine ⟨-u,?_⟩
    rw [map_neg, sub_neg_eq_add, add_comm]
    exact he
  have hb (i j : ι) : b i j ∈ maximalIdeal A :=
    (hr.kernel _).mp (P.independent_products ρ h₂ hr hv ht b
      (by intro i j; unfold b; rw [Sym2.eq_swap]) hz i j)
  rintro (p|q)
  · apply hh (fun p => a (.inl p)) _ p
    exact (Submodule.add_mem_iff_left _ (thick_map C.contract
      (thick_pi fun i => thick_pi fun j => by
        simpa only [thick, Ideal.smul_eq_mul, Ideal.mul_top] using hb i j))).mp he
  · induction q using Sym2.ind with
    | _ i j => exact hb i j

/-- Every nonzero central combination really has a nonzero primary
obstruction in degree two. In particular it cannot be the tangent of
a formal arc of solutions through the special point. -/
theorem Ambient.primary_nonzero (ρ : A →+* K)
    (h₂ : IsUnit (2:A)) (hr : Residue ρ)
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ) (r : ι → A) (hr' : ∃ i, ρ (r i) ≠ 0) :
    C.square r ∉ C.boundaries := by
  intro he
  obtain ⟨i,hi⟩ := hr'
  rw [Frame.square, ← C.contract_product] at he
  have hz := P.independent_products ρ h₂ hr hv ht _ (fun _ _ => mul_comm _ _) he i i
  rw [map_mul] at hz
  exact (mul_ne_zero hi hi) hz

universe v t

/-- The normal form is uniform in the choice of transverse space and
valid over arbitrary local test algebras, including nonreduced ones. -/
def Frame.normalForm (C : Frame A U W ι) (x : U) (w : ι → U) : Prop :=
  ∀ {κ : Type t} [Fintype κ] (h : κ → U), C.transverse h →
  ∀ {B : Type v} [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (t : ι → B) (y : κ → B), (∀ i, t i ∈ maximalIdeal B) → (∀ p, y p ∈ maximalIdeal B) →
    (C.curvature B (Frame.point A x w h t y) = 0 ↔ y = 0 ∧ ∀ i j, t i * t j = 0)

variable [Algebra K A] [Module K W] [IsScalarTower K A W] [Algebra ℚ A]
  [FiniteDimensional K P.obstructionSpace]
  [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]

/-- **Relative square-zero normal form.** The inequalities on the closed
fibre give a simultaneous solution over the original base. In its chart,
even before taking the reduction, the only tangent equations are the
products of all pairs of parameters. -/
theorem normal_form_of_bound (ρ : A →ₐ[K] K)
    (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A) (hs : SeparatesReduction A R)
    (hs' : SeparatesReduction A W)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ.toRingHom)
    (hd : finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2) :
    ∃ x ∈ thick U (maximalIdeal A), ∃ w : ι → U,
      C.f + C.d x + C.prod x x = 0 ∧
      (∀ i, w i - C.v i ∈ thick U (maximalIdeal A) ∧ C.linearAt x (w i) = 0) ∧
      C.normalForm x w := by
  obtain ⟨x,hx,he,hw⟩ := lift_of_bound P ρ hρ hs hf hv ht hd
  choose w h₁ h₂ using hw
  refine ⟨x,hx,w,he,fun i => ⟨h₁ i,h₂ i⟩,?_⟩
  intro κ _ h hh B _ _ _ _ t y
  classical
  have hr : Residue ρ.toRingHom := ⟨fun r => ⟨algebraMap K A r,ρ.commutes r⟩,hρ⟩
  have hu : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (show (2:K) ≠ 0 by norm_num)).map (algebraMap K A)
  exact C.curvature_iff ρ hρ hs' x w h he h₂
    (P.columns_independent ρ.toRingHom hu hr hv ht x w hx h₁ h hh) t y

end TruthMines.HodgeChernLifting
