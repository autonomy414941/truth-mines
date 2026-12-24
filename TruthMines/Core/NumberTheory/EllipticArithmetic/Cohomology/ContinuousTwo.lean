/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Order.Filter.Finite
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Degree-two continuous bar classes

For discrete coefficients, identify the actual homogeneous continuous
resolution classes with locally constant inhomogeneous degree-two
cocycles, and identify their zero classes with locally constant
primitives. The comparison uses the existing degree-two
continuous cohomology type, not a parallel quotient.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section

open CategoryTheory ContRepresentation TopRep ContinuousMap Filter Set
open scoped Topology BigOperators
namespace NativeBar

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def resolutionEval (X : TopRep ℤ G) :
    (n : ℕ) → (_ : resolutionX X n) → (Fin n → G) → X
  | 0, c, _ => c
  | n+1, c, q => resolutionEval X n (c (q 0)) (fun i => q i.succ)

theorem resolutionEval_sub (X : TopRep ℤ G) (n : ℕ) (a b : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n (a - b) q = resolutionEval X n a q - resolutionEval X n b q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [resolutionEval, ContinuousMap.sub_apply, ih]

theorem resolutionEval_injective (X : TopRep ℤ G) (n : ℕ) :
    Function.Injective (resolutionEval X n) := by
  induction n with
  | zero =>
    intro a b h
    exact congrFun h (fun i => Fin.elim0 i)
  | succ n ih =>
    intro a b h
    apply ContinuousMap.ext
    intro x
    apply ih
    funext q
    simpa [resolutionEval, Fin.cons_zero, Fin.cons_succ] using congrFun h (Fin.cons x q)

theorem resolutionEval_action (X : TopRep ℤ G) (n : ℕ) (g : G)
    (a : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n ((resolutionX X n).ρ g a) q =
      X.ρ g (resolutionEval X n a (fun i => g⁻¹ * q i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [resolutionEval]
    change resolutionEval X n ((resolutionX X n).ρ g (a (g⁻¹ * q 0))) (fun i => q i.succ) = _
    exact ih _ _

theorem resolutionEval_d_succ (X : TopRep ℤ G) (n : ℕ) (a : resolutionX X (n+1))
    (q : Fin (n+2) → G) :
    resolutionEval X (n+2) ((d X (n+1)).hom a) q =
      resolutionEval X (n+1) a (fun i => q i.succ) -
      resolutionEval X (n+1) ((d X n).hom (a (q 0))) (fun i => q i.succ) := by
  rw [hom_d_succ]
  change resolutionEval X (n+2)
    (ContinuousMap.const G a - ((d X n).hom : ContinuousMap _ _).comp a) q = _
  rw [resolutionEval_sub]
  rfl

theorem resolutionEval_d (X : TopRep ℤ G) (n : ℕ) (a : resolutionX X n)
    (q : Fin (n+1) → G) :
    resolutionEval X (n+1) ((d X n).hom a) q =
      ∑ i : Fin (n+1), (-1 : ℤ)^i.val • resolutionEval X n a (fun j => q (i.succAbove j)) := by
  induction n with
  | zero => simp [resolutionEval, d_zero]
  | succ n ih =>
    rw [resolutionEval_d_succ, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 1
    simp only [resolutionEval, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)]
    apply congrArg (fun t => (-1 : ℤ)^i.val • resolutionEval X n (a (q 0)) t)
    funext j
    by_cases h : i ≤ j.castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_of_le_castSucc _ _
        ((Fin.succ_le_succ_iff).2 h)]
    · have h₁ : j.castSucc < i := lt_of_not_ge h
      rw [Fin.succAbove_of_castSucc_lt _ _ h₁, Fin.succAbove_of_castSucc_lt _ _
        ((Fin.succ_lt_succ_iff).2 h₁)]
      rfl

variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]

def mapCongrHomeomorph (e : X₁ ≃ₜ X₂) (e' : Y₁ ≃ₜ Y₂) :
    C(X₁,Y₁) ≃ₜ C(X₂,Y₂) where
  toEquiv := e.continuousMapCongr e'
  continuous_toFun := by
    change Continuous fun f : C(X₁,Y₁) =>
      (⟨e',e'.continuous⟩ : C(Y₁,Y₂)).comp (f.comp ⟨e.symm,e.symm.continuous⟩)
    exact (continuous_postcomp _).comp (continuous_precomp _)
  continuous_invFun := by
    change Continuous fun f : C(X₂,Y₂) =>
      (⟨e'.symm,e'.symm.continuous⟩ : C(Y₂,Y₁)).comp (f.comp ⟨e,e.continuous⟩)
    exact (continuous_postcomp _).comp (continuous_precomp _)

def splitTuple (n : ℕ) : (Fin (n+1) → G) ≃ₜ G × (Fin n → G) where
  toFun q := (q 0, fun i => q i.succ)
  invFun q := Fin.cons q.1 q.2
  left_inv q := funext fun j => Fin.cases (by simp) (fun i => by simp) j
  right_inv q := Prod.ext (by simp) (funext fun i => by simp)
  continuous_toFun := (continuous_apply (0 : Fin (n+1))).prodMk
    (continuous_pi (fun j => continuous_apply j.succ))
  continuous_invFun := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using
        (continuous_fst : Continuous (Prod.fst : G × (Fin n → G) → G))
    · simpa only [Fin.cons_succ, Function.comp_def] using
        ((continuous_apply i).comp (continuous_snd :
          Continuous (Prod.snd : G × (Fin n → G) → Fin n → G)))

/-- The finite product presentation of Mathlib's iterated coinduced coefficient object. -/
def resolutionHomeomorph [LocallyCompactSpace G] (X : TopRep ℤ G) :
    (n : ℕ) → ↥(resolutionX X n) ≃ₜ C(Fin n → G, X)
  | 0 => by
    letI : Unique (Fin 0 → G) := ⟨⟨fun i => Fin.elim0 i⟩,fun q => funext (fun i => Fin.elim0 i)⟩
    exact Homeomorph.continuousMapOfUnique
  | n+1 =>
    ((mapCongrHomeomorph (Homeomorph.refl G) (resolutionHomeomorph X n)).trans
      (Homeomorph.curry (X := G) (Y := Fin n → G) (Z := X)).symm).trans
        (mapCongrHomeomorph (splitTuple (G := G) n).symm (Homeomorph.refl X))

theorem resolutionHomeomorph_apply [LocallyCompactSpace G] (X : TopRep ℤ G) (n : ℕ)
    (c : resolutionX X n) (q : Fin n → G) :
    resolutionHomeomorph X n c q = resolutionEval X n c q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change resolutionHomeomorph X n (c (q 0)) (fun i => q i.succ) =
      resolutionEval X n (c (q 0)) (fun i => q i.succ)
    exact ih _ _

theorem homogeneousCochain_eval_surj [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) (n : ℕ)
    (f : C(Fin (n+1) → G, X))
    (he : ∀ g q, X.ρ g (f (fun i => g⁻¹ * q i)) = f q) :
    ∃ c : (homogeneousCochains X).X n, ∀ q, resolutionEval X (n+1) c.val q = f q := by
  let e := resolutionHomeomorph X (n+1)
  let r := e.symm f
  have hr (q : Fin (n+1) → G) : resolutionEval X (n+1) r q = f q := by
    rw [← resolutionHomeomorph_apply]
    exact congrFun (congrArg (fun u : C(Fin (n+1) → G, X) => ⇑u) (e.apply_symm_apply f)) q
  refine ⟨⟨r,?_⟩,hr⟩
  intro g
  apply resolutionEval_injective X (n+1)
  funext q
  rw [resolutionEval_action,hr,hr]
  exact he g q


end NativeBar

end

section

open CategoryTheory TopRep ContinuousMap Filter Set
open scoped Topology BigOperators
namespace ContinuousCocycles

open CategoryTheory TopRep ContinuousMap NativeBar
open Filter
open scoped Topology BigOperators

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def barTwo (X : TopRep.{0,0,0} ℤ G) (r : G → G → X) (q : Fin 3 → G) : X :=
  X.ρ (q 0) (r ((q 0)⁻¹ * q 1) ((q 1)⁻¹ * q 2))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barTwo_equivariant (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (g : G) (q : Fin 3 → G) : X.ρ g (barTwo X r (fun i => g⁻¹ * q i)) = barTwo X r q := by
  have h01 : (g⁻¹ * q 0)⁻¹ * (g⁻¹ * q 1) = (q 0)⁻¹*q 1 := by group
  have h12 : (g⁻¹ * q 1)⁻¹ * (g⁻¹ * q 2) = (q 1)⁻¹*q 2 := by group
  have h0 : X.ρ g * X.ρ (g⁻¹*q 0) = X.ρ (q 0) := by
    rw [← map_mul,mul_inv_cancel_left]
  simp only [barTwo,h01,h12]
  change (X.ρ g * X.ρ (g⁻¹*q 0)) (r ((q 0)⁻¹*q 1) ((q 1)⁻¹*q 2)) = _
  rw [h0]

theorem barTwo_locallyConstant (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y)) :
    IsLocallyConstant (barTwo X r) := by
  let k (q : Fin 3 → G) := ((q 0)⁻¹*q 1,(q 1)⁻¹*q 2)
  have hk : Continuous k :=
    ((continuous_apply 0).inv.mul (continuous_apply 1)).prodMk
      ((continuous_apply 1).inv.mul (continuous_apply 2))
  rw [IsLocallyConstant.iff_eventually_eq] at hr ⊢
  intro q
  have hloc := hk.continuousAt.eventually (hr (k q))
  have hact := ho (r (k q).1 (k q).2)
  rw [IsLocallyConstant.iff_eventually_eq] at hact
  have hgr := (continuous_apply (0 : Fin 3)).continuousAt.eventually (hact (q 0))
  filter_upwards [hloc,hgr] with z hz hz'
  change X.ρ (z 0) (r (k z).1 (k z).2) = X.ρ (q 0) (r (k q).1 (k q).2)
  rw [hz,hz']

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barTwo_alternating_sum_zero (X : TopRep.{0,0,0} ℤ G) (r : G → G → X)
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (q : Fin 4 → G) :
    ∑ i : Fin 4, (-1 : ℤ)^i.val • barTwo X r (fun j => q (i.succAbove j)) = 0 := by
  let g : G := (q 0)⁻¹*q 1
  let h : G := (q 1)⁻¹*q 2
  let k : G := (q 2)⁻¹*q 3
  have hg : q 0*g = q 1 := by dsimp [g]; group
  have hgh : g*h = (q 0)⁻¹*q 2 := by dsimp [g,h]; group
  have hhk : h*k = (q 1)⁻¹*q 3 := by dsimp [h,k]; group
  have hin : X.ρ (q 0) * X.ρ g = X.ρ (q 1) := by rw [← map_mul,hg]
  have h₀ : barTwo X r (fun j => q ((0 : Fin 4).succAbove j)) = X.ρ (q 0) (X.ρ g (r h k)) := by
    change X.ρ (q 1) (r h k) = X.ρ (q 0) (X.ρ g (r h k))
    change _ = (X.ρ (q 0) * X.ρ g) (r h k)
    rw [hin]
  have h₁ : barTwo X r (fun j => q ((1 : Fin 4).succAbove j)) = X.ρ (q 0) (r (g*h) k) := by
    change X.ρ (q 0) (r ((q 0)⁻¹*q 2) k) = _
    rw [hgh]
  have h₂ : barTwo X r (fun j => q ((2 : Fin 4).succAbove j)) = X.ρ (q 0) (r g (h*k)) := by
    change X.ρ (q 0) (r g ((q 1)⁻¹*q 3)) = _
    rw [hhk]
  have h₃ : barTwo X r (fun j => q ((3 : Fin 4).succAbove j)) = X.ρ (q 0) (r g h) := rfl
  rw [Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  have hor := congrArg (fun y : X => X.ρ (q 0) y) (hd g h k)
  simp only [sub_eq_add_neg,map_add,map_neg,map_zero] at hor
  simpa only [Fin.val_zero,show (1 : Fin 4).val = 1 from rfl,show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl,pow_zero,pow_one,
    show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
    one_smul,neg_one_smul] using hor

theorem native_homogeneous_two_cycle_exists [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0) :
    ∃ c : (homogeneousCochains X).X 2,
      ((homogeneousCochains X).d 2 3).hom c = 0 ∧
      ∀ q, resolutionEval X 3 c.val q = barTwo X r q := by
  let f : C(Fin 3 → G,X) := ⟨barTwo X r,(barTwo_locallyConstant X r hr ho).continuous⟩
  obtain ⟨c,hc⟩ := homogeneousCochain_eval_surj X 2 f (barTwo_equivariant X r)
  refine ⟨c,?_,hc⟩
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  apply resolutionEval_injective X 4
  funext q
  rw [resolutionEval_d]
  simp only [hc]
  change (∑ i : Fin 4, (-1 : ℤ)^i.val • barTwo X r (fun j => q (i.succAbove j))) = _
  rw [barTwo_alternating_sum_zero X r hd]
  rfl


/-- The actual Mathlib continuous H² class represented by the homogeneous residual. -/
def nativeTwoClass [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0) :
    continuousCohomology 2 X := by
  let hE := native_homogeneous_two_cycle_exists X r hr ho hd
  let D := homogeneousCochains X
  let iso := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  exact (ContinuousCohomology.π X 2).hom (iso.inv ⟨hE.choose,hE.choose_spec.1⟩)


end ContinuousCocycles

end

section

open CategoryTheory TopRep ContinuousMap Filter Set
open scoped Topology BigOperators
namespace ContinuousBoundaries

open Filter NativeBar ContinuousCocycles
open scoped Topology BigOperators

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def barOne (X : TopRep.{0,0,0} ℤ G) (u : G → X) (q : Fin 2 → G) : X :=
  X.ρ (q 0) (u ((q 0)⁻¹ * q 1))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barOne_equivariant (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (g : G) (q : Fin 2 → G) :
    X.ρ g (barOne X u (fun i => g⁻¹ * q i)) = barOne X u q := by
  have h₀ : (g⁻¹*q 0)⁻¹*(g⁻¹*q 1) = (q 0)⁻¹*q 1 := by group
  have h₁ : X.ρ g * X.ρ (g⁻¹*q 0) = X.ρ (q 0) := by rw [← map_mul,mul_inv_cancel_left]
  simp only [barOne,h₀]
  change (X.ρ g * X.ρ (g⁻¹*q 0)) (u ((q 0)⁻¹*q 1)) = _
  rw [h₁]

theorem barOne_locallyConstant (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (hu : IsLocallyConstant u) (ho : ∀ z : X, IsLocallyConstant (fun g => X.ρ g z)) :
    IsLocallyConstant (barOne X u) := by
  let k (q : Fin 2 → G) := (q 0)⁻¹*q 1
  have hk : Continuous k := (continuous_apply 0).inv.mul (continuous_apply 1)
  rw [IsLocallyConstant.iff_eventually_eq] at hu ⊢
  intro q
  have hloc := hk.continuousAt.eventually (hu (k q))
  have hact := ho (u (k q))
  rw [IsLocallyConstant.iff_eventually_eq] at hact
  have hgr := (continuous_apply (0 : Fin 2)).continuousAt.eventually (hact (q 0))
  filter_upwards [hloc,hgr] with z hz hz'
  change X.ρ (z 0) (u (k z)) = X.ρ (q 0) (u (k q))
  rw [hz,hz']

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barOne_alternating_sum (X : TopRep.{0,0,0} ℤ G) (u : G → X)
    (r : G → G → X) (hu : ∀ g h, X.ρ g (u h) - u (g*h) + u g = r g h)
    (q : Fin 3 → G) :
    (∑ i : Fin 3, (-1 : ℤ)^i.val • barOne X u (fun j => q (i.succAbove j))) = barTwo X r q := by
  let g : G := (q 0)⁻¹*q 1
  let h : G := (q 1)⁻¹*q 2
  have hg : q 0*g = q 1 := by dsimp [g]; group
  have hgh : g*h = (q 0)⁻¹*q 2 := by dsimp [g,h]; group
  have hin : X.ρ (q 0) * X.ρ g = X.ρ (q 1) := by rw [← map_mul,hg]
  have h₀ : barOne X u (fun j => q ((0 : Fin 3).succAbove j)) = X.ρ (q 0) (X.ρ g (u h)) := by
    change X.ρ (q 1) (u h) = (X.ρ (q 0) * X.ρ g) (u h)
    rw [hin]
  have h₁ : barOne X u (fun j => q ((1 : Fin 3).succAbove j)) = X.ρ (q 0) (u (g*h)) := by
    change X.ρ (q 0) (u ((q 0)⁻¹*q 2)) = _
    rw [hgh]
  have h₂ : barOne X u (fun j => q ((2 : Fin 3).succAbove j)) = X.ρ (q 0) (u g) := rfl
  rw [Fin.sum_univ_three,h₀,h₁,h₂]
  change _ = X.ρ (q 0) (r g h)
  rw [← hu g h,map_add,map_sub]
  simp only [Fin.val_zero,show (1 : Fin 3).val = 1 from rfl,show (2 : Fin 3).val = 2 from rfl,
    pow_zero,pow_one,show (-1 : ℤ)^2 = 1 from by decide,one_smul,neg_one_smul]
  abel

/-- Literal locally constant degree-one coboundaries give the zero class in
the actual Mathlib continuous degree-two group. -/
theorem nativeTwoClass_eq_zero_of_primitive [LocallyCompactSpace G]
    (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X] (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (u : G → X) (hu : IsLocallyConstant u)
    (hdu : ∀ g h, X.ρ g (u h) - u (g*h) + u g = r g h) :
    nativeTwoClass X r hr ho hd = 0 := by
  let D := homogeneousCochains X
  let hE := native_homogeneous_two_cycle_exists X r hr ho hd
  let iso := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z₀ : TopModuleCat.ker (D.d 2 3) := ⟨hE.choose,hE.choose_spec.1⟩
  let z : D.cycles 2 := iso.inv z₀
  let f : C(Fin 2 → G,X) := ⟨barOne X u,(barOne_locallyConstant X u hu ho).continuous⟩
  obtain ⟨c,hc⟩ := homogeneousCochain_eval_surj X 1 f (barOne_equivariant X u)
  have hdc : (D.d 1 2).hom c = hE.choose := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext q
    rw [homogeneousCochains.d_apply,resolutionEval_d,hE.choose_spec.2]
    simp only [hc]
    exact barOne_alternating_sum X u r hdu q
  have hxι : iso.inv ≫ D.iCycles 2 = TopModuleCat.kerι (D.d 2 3) := by
    have hι := Limits.KernelFork.mapOfIsLimit_ι
      (Limits.KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
    simpa [iso] using hι
  have hzι : (D.iCycles 2).hom z = hE.choose :=
    congrArg (fun u : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => u.hom z₀) hxι
  have hi : D.iCycles 2 = iso.hom ≫ TopModuleCat.kerι (D.d 2 3) := by
    calc
      _ = iso.hom ≫ (iso.inv ≫ D.iCycles 2) := (Iso.hom_inv_id_assoc iso _).symm
      _ = _ := congrArg (fun m : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => iso.hom ≫ m) hxι
  have hpair : (D.iCycles 2).hom ((D.toCycles 1 2).hom c) = (D.iCycles 2).hom z := by
    calc
      _ = (D.d 1 2).hom c :=
        congrArg (fun u : D.X 1 ⟶ D.X 2 => u.hom c) (D.toCycles_i 1 2)
      _ = hE.choose := hdc
      _ = _ := hzι.symm
  have hk (x : D.cycles 2) : (iso.hom x : TopModuleCat.ker (D.d 2 3)).val =
      (D.iCycles 2).hom x :=
    (congrArg (fun f : D.cycles 2 ⟶ D.X 2 => f.hom x) hi).symm
  have hz : (D.toCycles 1 2).hom c = z := by
    have hx : iso.hom ((D.toCycles 1 2).hom c) = iso.hom z :=
      Subtype.ext ((hk _).trans (hpair.trans (hk _).symm))
    have hl (x : D.cycles 2) : iso.inv (iso.hom x) = x :=
      congrArg (fun f : D.cycles 2 ⟶ D.cycles 2 => f.hom x) iso.hom_inv_id
    exact (hl _).symm.trans ((congrArg iso.inv hx).trans (hl _))
  change (D.homologyπ 2).hom z = 0
  rw [← hz]
  exact congrArg (fun u : D.X 1 ⟶ D.homology 2 => u.hom c) (D.toCycles_comp_homologyπ 1 2)


end ContinuousBoundaries

end

section

open CategoryTheory TopRep NativeBar ContinuousCocycles
open scoped Topology BigOperators


namespace ContinuousRepresentability

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]

private def triple (s t : G) : Fin 3 → G := ![1,s,s*t]

/-- Every actual Mathlib continuous H² class of discrete coefficients
is represented by an explicit locally constant inhomogeneous cocycle
under the existing homogeneous resolution. -/
theorem nativeTwoClass_surjective
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (x : continuousCohomology 2 X) :
    ∃ (r : G → G → X) (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
      (hd : ∀ s t u : G, X.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0),
      nativeTwoClass X r hr ho hd = x := by
  let D := homogeneousCochains X
  let π := ContinuousCohomology.π X 2
  let forgetT : TopModuleCat ℤ ⥤ ModuleCat ℤ := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hπ : Function.Surjective (fun z : D.cycles 2 => π.hom z) :=
    (ModuleCat.epi_iff_surjective (forgetT.map π)).1 inferInstance
  obtain ⟨cycle,rfl⟩ := hπ x
  let J := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z := J.hom.hom cycle
  let c : D.X 2 := z.val
  let F : (Fin 3 → G) → X := resolutionEval X 3 c.val
  let r (s t : G) : X := F (triple s t)
  have hF : Continuous F := by
    have hh : ⇑(resolutionHomeomorph X 3 c.val) = F :=
      funext (resolutionHomeomorph_apply X 3 c.val)
    rw [← hh]
    exact (resolutionHomeomorph X 3 c.val).continuous
  have hTuple : Continuous (fun p : G × G => triple p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_fst.mul continuous_snd
  have hr : IsLocallyConstant (fun p : G × G => r p.1 p.2) :=
    (IsLocallyConstant.iff_continuous _).2 (hF.comp hTuple)
  have hAct (a : G) (q : Fin 3 → G) : F (fun i => a * q i) = X.ρ a (F q) := by
    let q' (i : Fin 3) := a * q i
    have hFix : (resolutionX X 3).ρ a c.val = c.val := c.prop a
    have hInv : (fun i => a⁻¹ * q' i) = q := by funext i; simp [q']
    have h := resolutionEval_action X 3 a c.val q'
    rw [hFix,hInv] at h
    exact h
  have hBar (q : Fin 3 → G) : F q = barTwo X r q := by
    let a := (q 0)⁻¹ * q 1
    let b := (q 1)⁻¹ * q 2
    have hTuple : (fun i => q 0 * triple a b i) = q := by
      funext i
      fin_cases i
      · change q 0 * 1 = q 0
        simp
      · change q 0 * ((q 0)⁻¹*q 1) = q 1
        group
      · change q 0 * (((q 0)⁻¹*q 1)*((q 1)⁻¹*q 2)) = q 2
        group
    exact (congrArg F hTuple.symm).trans (hAct (q 0) (triple a b))
  have hSum (q : Fin 4 → G) :
      ∑ i : Fin 4, (-1 : ℤ)^i.val • F (fun j => q (i.succAbove j)) = 0 := by
    have hzero : (D.d 2 3).hom c = 0 := z.prop
    have hh := congrArg (fun y : D.X 3 => resolutionEval X 4 y.val q) hzero
    change resolutionEval X 4 ((D.d 2 3).hom c).val q = 0 at hh
    change resolutionEval X 4 ((homogeneousCochains X).d 2 3 c).val q = 0 at hh
    rw [homogeneousCochains.d_apply,resolutionEval_d] at hh
    exact hh
  have hd (s t u : G) : X.ρ s (r t u) - r (s*t) u + r s (t*u) - r s t = 0 := by
    let q : Fin 4 → G := ![1,s,s*t,(s*t)*u]
    have h0 : (fun j => q ((0 : Fin 4).succAbove j)) = fun j => s * triple t u j := by
      funext j
      fin_cases j
      · change s = s*1
        rw [mul_one]
      · rfl
      · change (s*t)*u = s*(t*u)
        exact mul_assoc _ _ _
    have h1 : (fun j => q ((1 : Fin 4).succAbove j)) = triple (s*t) u := by
      funext j
      fin_cases j <;> rfl
    have h2 : (fun j => q ((2 : Fin 4).succAbove j)) = triple s (t*u) := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · change (s*t)*u = s*(t*u)
        exact mul_assoc _ _ _
    have h3 : (fun j => q ((3 : Fin 4).succAbove j)) = triple s t := by
      funext j
      fin_cases j <;> rfl
    have h := hSum q
    rw [Fin.sum_univ_four,h0,h1,h2,h3,hAct] at h
    simpa only [r,sub_eq_add_neg,Fin.val_zero,show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl,pow_zero,pow_one,
      show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
      one_smul,neg_one_smul] using h
  refine ⟨r,hr,hd,?_⟩
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  have hc : P.choose = c := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext q
    exact (P.choose_spec.2 q).trans (hBar q).symm
  have heq : (⟨P.choose,P.choose_spec.1⟩ :
      (LinearMap.ker ((D.d 2 3).hom.toLinearMap))) = z := Subtype.ext hc
  change π.hom (J.inv.hom ⟨P.choose,P.choose_spec.1⟩) = π.hom cycle
  have hη : J.inv.hom z = cycle := by
    change J.inv.hom (J.hom.hom cycle) = cycle
    have e := congrArg (fun a : D.cycles 2 ⟶ D.cycles 2 => a.hom cycle) J.hom_inv_id
    exact e
  exact congrArg (fun u => π.hom (J.inv.hom u)) heq |>.trans (congrArg (fun u => π.hom u) hη)


end ContinuousRepresentability

end

section

open CategoryTheory CategoryTheory.Limits TopRep NativeBar ContinuousCocycles
open scoped Topology BigOperators


namespace ContinuousCoboundaryConverse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
variable (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]

/-- A zero class in the native continuous H² has an actual continuous
inhomogeneous primitive for the original cocycle. -/
theorem exists_primitive_of_nativeTwoClass_eq_zero
    (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (hzero : nativeTwoClass X r hr ho hd = 0) :
    ∃ (u : G → X), IsLocallyConstant u ∧
      ∀ s t, X.ρ s (u t) - u (s*t) + u s = r s t := by
  let D := homogeneousCochains X
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  let J := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let z₀ : TopModuleCat.ker (D.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  let z : D.cycles 2 := J.inv z₀
  let forgetT : TopModuleCat ℤ ⥤ ModuleCat ℤ := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  have hz : (D.homologyπ 2).hom z = 0 := hzero
  let S : ShortComplex (ModuleCat ℤ) :=
    ShortComplex.mk (forgetT.map (D.toCycles 1 2)) (forgetT.map (D.homologyπ 2))
      (by simp only [← forgetT.map_comp, D.toCycles_comp_homologyπ, Functor.map_zero])
  have hC : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    isColimitCoforkMapOfIsColimit' forgetT _ (D.homologyIsCokernel (i := 1) (j := 2) (by simp))
  obtain ⟨c,hc⟩ := (S.moduleCat_exact_iff.1 (S.exact_of_g_is_cokernel hC)) z hz
  have hxι : J.inv ≫ D.iCycles 2 = TopModuleCat.kerι (D.d 2 3) := by
    have hι := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
    simpa [J] using hι
  have hcD : (D.d 1 2).hom c = P.choose := by
    have hc' : (D.toCycles 1 2).hom c = z := hc
    calc
      _ = (D.iCycles 2).hom ((D.toCycles 1 2).hom c) :=
        (congrArg (fun u : D.X 1 ⟶ D.X 2 => u.hom c) (D.toCycles_i 1 2)).symm
      _ = (D.iCycles 2).hom z := congrArg (D.iCycles 2).hom hc'
      _ = _ := congrArg (fun u : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => u.hom z₀) hxι
  let F := resolutionEval X 2 c.val
  let pair (s : G) : Fin 2 → G := ![1,s]
  let u (s : G) := F (pair s)
  have hF : Continuous F := by
    have h : ⇑(resolutionHomeomorph X 2 c.val) = F :=
      funext (resolutionHomeomorph_apply X 2 c.val)
    rw [← h]
    exact (resolutionHomeomorph X 2 c.val).continuous
  have hPair : Continuous pair := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hu : IsLocallyConstant u := (IsLocallyConstant.iff_continuous _).2 (hF.comp hPair)
  have hAct (a : G) (q : Fin 2 → G) : F (fun i => a * q i) = X.ρ a (F q) := by
    let q' (i : Fin 2) := a * q i
    have hFix : (resolutionX X 2).ρ a c.val = c.val := c.prop a
    have hInv : (fun i => a⁻¹ * q' i) = q := by funext i; simp [q']
    have h := resolutionEval_action X 2 a c.val q'
    rw [hFix,hInv] at h
    exact h
  refine ⟨u,hu,fun s t => ?_⟩
  let q : Fin 3 → G := ![1,s,s*t]
  have h0 : (fun j => q ((0 : Fin 3).succAbove j)) = fun j => s * pair t j := by
    funext j
    fin_cases j
    · change s = s*1
      rw [mul_one]
    · rfl
  have h1 : (fun j => q ((1 : Fin 3).succAbove j)) = pair (s*t) := by
    funext j
    fin_cases j <;> rfl
  have h2 : (fun j => q ((2 : Fin 3).succAbove j)) = pair s := by
    funext j
    fin_cases j <;> rfl
  have he := congrArg (fun z : D.X 2 => resolutionEval X 3 z.val q) hcD
  change resolutionEval X 3 ((homogeneousCochains X).d 1 2 c).val q =
    resolutionEval X 3 P.choose.val q at he
  rw [homogeneousCochains.d_apply,resolutionEval_d,P.choose_spec.2] at he
  change (∑ i : Fin 3, (-1 : ℤ)^i.val • F (fun j => q (i.succAbove j))) = barTwo X r q at he
  rw [Fin.sum_univ_three,h0,h1,h2,hAct] at he
  have hBar : barTwo X r q = r s t := by
    change X.ρ 1 (r (1⁻¹*s) (s⁻¹*(s*t))) = r s t
    rw [map_one, inv_one, one_mul, inv_mul_cancel_left]
    rfl
  simpa only [hBar,u,sub_eq_add_neg,Fin.val_zero,show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl,pow_zero,pow_one,
      show (-1 : ℤ)^2 = 1 from by decide,one_smul,neg_one_smul] using he


end ContinuousCoboundaryConverse

end

section

open CategoryTheory CategoryTheory.Limits TopRep NativeBar ContinuousCocycles
open scoped Topology BigOperators


namespace ContinuousClassAdd

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (X : TopRep.{0,0,0} ℤ G)

theorem resolutionEval_add (n : ℕ) (a b : resolutionX X n) (q : Fin n → G) :
    resolutionEval X n (a+b) q = resolutionEval X n a q + resolutionEval X n b q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resolutionEval,ContinuousMap.add_apply,ih]

variable [LocallyCompactSpace G] [DiscreteTopology X]

/-- Linear compatibility of the native class map, stated so a syntactically
different representative of the pointwise sum can be used directly. -/
theorem nativeTwoClass_of_add
    (r s t : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hs : IsLocallyConstant (fun p : G × G => s p.1 p.2))
    (ht : IsLocallyConstant (fun p : G × G => t p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hDr : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (hDs : ∀ g h k, X.ρ g (s h k) - s (g*h) k + s g (h*k) - s g h = 0)
    (hDt : ∀ g h k, X.ρ g (t h k) - t (g*h) k + t g (h*k) - t g h = 0)
    (hAdd : ∀ a b, t a b = r a b + s a b) :
    nativeTwoClass X t ht ho hDt = nativeTwoClass X r hr ho hDr + nativeTwoClass X s hs ho hDs := by
  let D := homogeneousCochains X
  let J := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let P := native_homogeneous_two_cycle_exists X r hr ho hDr
  let Q := native_homogeneous_two_cycle_exists X s hs ho hDs
  let T := native_homogeneous_two_cycle_exists X t ht ho hDt
  let p : TopModuleCat.ker (D.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  let q : TopModuleCat.ker (D.d 2 3) := ⟨Q.choose,Q.choose_spec.1⟩
  let a : TopModuleCat.ker (D.d 2 3) := ⟨T.choose,T.choose_spec.1⟩
  have ha : T.choose = P.choose + Q.choose := by
    apply Subtype.ext
    apply resolutionEval_injective X 3
    funext w
    change resolutionEval X 3 T.choose.val w =
      resolutionEval X 3 (P.choose.val + Q.choose.val) w
    rw [T.choose_spec.2,resolutionEval_add,P.choose_spec.2,Q.choose_spec.2]
    simp only [barTwo,hAdd,map_add]
  have hb : a = p + q := Subtype.ext ha
  let π := ContinuousCohomology.π X 2
  change π.hom (J.inv.hom a) = π.hom (J.inv.hom p) + π.hom (J.inv.hom q)
  rw [hb,map_add,map_add]


end ContinuousClassAdd

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
