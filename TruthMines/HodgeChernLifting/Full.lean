module

public import TruthMines.HodgeChernLifting.Hodge
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Abel

/-!
# Representability of the whole local solution functor

When the tangent and transverse vectors form coordinates, the chart
computes all small solutions to the actual scalar-extended equation.
No condition on gauges is needed for this statement about cochains.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module TensorProduct

universe r

variable {A U W ι : Type*} {κ : Type r} [CommRing A] [IsLocalRing A] [Fintype ι] [Fintype κ]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W] {C : Frame A U W ι}

private theorem basis_of_congr (b : Basis ι A U) (w : ι → U)
    (hw : ∀ i, w i - b i ∈ thick U (maximalIdeal A)) :
    ∃ c : Basis ι A U, ∀ i, c i = w i := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have hs : ⊤ ≤ Submodule.span A (Set.range w) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson _)
    conv_lhs => rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨w i, Submodule.subset_span (Set.mem_range_self i),
      -(w i-b i), Submodule.neg_mem _ (hw i), by rw [← sub_eq_add_neg,sub_sub_cancel]⟩
  have hc : Fintype.card ι = finrank A U := (finrank_eq_card_basis b).symm
  exact ⟨basisOfTopLeSpanOfCardEqFinrank w hs hc,
    fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank w hs hc) i⟩

variable {B : Type*} [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

private theorem centre_small {x : U} (hx : x ∈ thick U (maximalIdeal A)) :
    (1 : B) ⊗ₜ[A] x ∈ thick (B ⊗[A] U) (maximalIdeal B) := by
  refine Submodule.smul_induction_on hx (fun a ha v _ => ?_) (fun _ _ hy hz => ?_)
  · have h : algebraMap A B a ∈ maximalIdeal B := by
      change a ∈ Ideal.comap (algebraMap A B) (maximalIdeal B)
      rwa [maximalIdeal_comap]
    rw [← smul_tmul, Algebra.smul_def, mul_one]
    simpa only [smul_tmul',smul_eq_mul,mul_one] using
      (Submodule.smul_mem_smul h (show (1 : B) ⊗ₜ[A] v ∈
        (⊤ : Submodule B (B ⊗[A] U)) from Submodule.mem_top))
  · rw [tmul_add]
    exact Submodule.add_mem _ hy hz

namespace Frame

/-- The formal fibre at the zero cochain over a local test algebra. -/
def germ (C : Frame A U W ι) (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B] :=
  {z : B ⊗[A] U // z ∈ thick (B ⊗[A] U) (maximalIdeal B) ∧ C.curvature B z = 0}

variable {x : U} {w : ι → U} {h : κ → U}

omit [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
private theorem point_coordinates (x : U) (c : Basis (ι ⊕ κ) A U)
    (hc : ∀ i, c i = Sum.elim w h i) (t : ι → B) (y : κ → B) :
    point A x w h t y = (1 : B) ⊗ₜ[A] x + (c.baseChange B).equivFun.symm (Sum.elim t y) := by
  rw [Basis.equivFun_symm_apply, Fintype.sum_sum_type]
  simp only [Basis.baseChange_apply, hc, Sum.elim_inl, Sum.elim_inr, smul_tmul', smul_eq_mul,
    mul_one, point, add_assoc]

private def forgetCoordinates (hx : x ∈ thick U (maximalIdeal A)) :
    C.points x w h B → C.germ B := fun q =>
  ⟨point A x w h q.val.1 q.val.2,
    Submodule.add_mem _ (Submodule.add_mem _ (centre_small hx)
      (sum_thick _ _ _ q.property.1)) (sum_thick _ _ _ q.property.2.1), q.property.2.2⟩

private theorem forget_bijective (hx : x ∈ thick U (maximalIdeal A))
    (c : Basis (ι ⊕ κ) A U) (hc : ∀ i, c i = Sum.elim w h i) :
    Function.Bijective (forgetCoordinates (C := C) (B := B) (w := w) (h := h) hx) := by
  let b := c.baseChange B
  constructor
  · rintro ⟨⟨t,y⟩,ht⟩ ⟨⟨s,z⟩,hs⟩ he
    have h' : point A x w h t y = point A x w h s z := congrArg Subtype.val he
    rw [point_coordinates x c hc, point_coordinates x c hc] at h'
    have e := b.equivFun.symm.injective (add_left_cancel h')
    exact Subtype.ext (Prod.ext (funext fun i => congrFun e (.inl i))
      (funext fun p => congrFun e (.inr p)))
  · rintro ⟨z,hz,he⟩
    let u := z - (1 : B) ⊗ₜ[A] x
    let a := b.equivFun u
    have ha (i) : a i ∈ maximalIdeal B :=
      thick_coeff (b.coord i) (Submodule.sub_mem _ hz (centre_small hx))
    let t := fun i => a (.inl i)
    let y := fun p => a (.inr p)
    have ea : Sum.elim t y = a := funext fun i => by cases i <;> rfl
    have hp : point A x w h t y = z := by
      rw [point_coordinates x c hc, ea]
      change (1 : B) ⊗ₜ[A] x + b.equivFun.symm (b.equivFun u) = z
      rw [LinearEquiv.symm_apply_apply]
      unfold u
      abel
    exact ⟨⟨(t,y),fun i => ha (.inl i), fun p => ha (.inr p), hp.symm ▸ he⟩, Subtype.ext hp⟩

end Frame

universe s

/-- The full cochain germ, without any choice of coordinates on a
particular test algebra. The displayed formula gives naturality. -/
def Represented (C : Frame A U W ι) [DecidableEq ι] : Prop :=
  ∃ x ∈ thick U (maximalIdeal A), ∃ w : ι → U,
    C.f + C.d x + C.prod x x = 0 ∧
    (∀ i, w i - C.v i ∈ thick U (maximalIdeal A) ∧ C.linearAt x (w i) = 0) ∧
    ∀ {B : Type s} [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)],
      ∃ e : (ChartAlgebra A ι →ₐ[A] B) ≃ C.germ B,
        ∀ φ, (e φ).val = (1:B) ⊗ₜ[A] x + ∑ i, φ (parameter A i) ⊗ₜ[A] w i

/-- If the marked vectors and a family with independent differentials
form a basis, there are no missing solutions outside the chart. -/
theorem Propagates.full [DecidableEq ι] (H : Propagates.{r,s} C)
    (h : κ → U) (hh : C.transverse h)
    (b : Basis (ι ⊕ κ) A U) (hb : ∀ i, b i = Sum.elim C.v h i) :
    Represented.{s} C := by
  obtain ⟨x,hx,w,he,hw,ht⟩ := H.charts
  have hc (i) : Sum.elim w h i - b i ∈ thick U (maximalIdeal A) := by
    rw [hb]
    cases i with
    | inl i => exact (hw i).1
    | inr p => simp
  obtain ⟨c,hc⟩ := basis_of_congr b (Sum.elim w h) hc
  refine ⟨x,hx,w,he,hw,?_⟩
  intro B _ _ _ _
  obtain ⟨e,e₁⟩ := ht h hh (B := B)
  let g : C.points x w h B ≃ C.germ B :=
    Equiv.ofBijective _ (Frame.forget_bijective hx c hc)
  refine ⟨e.trans g,fun φ => ?_⟩
  change Frame.point A x w h (e φ).val.1 (e φ).val.2 = _
  rw [e₁]
  simp [Frame.point]

/-- In a minimal chart the marked cycles themselves are a basis. -/
theorem Propagates.of_basis [DecidableEq ι] (H : Propagates.{0,s} C)
    (b : Basis ι A U) (hb : ∀ i, b i = C.v i) : Represented.{s} C := by
  let h : Empty → U := Empty.elim
  have hh : C.transverse h := fun _ _ p => p.elim
  refine H.full h hh (b.reindex (Equiv.sumEmpty ι Empty).symm) ?_
  rintro (i|p)
  · rw [Basis.reindex_apply]
    exact hb i
  · exact p.elim

end TruthMines.HodgeChernLifting
