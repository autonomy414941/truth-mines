import CasselsNativeTwoCochainRepresentabilityScratch
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section

namespace CasselsNativeGlobalObstructionScratch

open CategoryTheory TopRep ContinuousMap NativeBarScratch
open Filter
open scoped Topology BigOperators


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def barThree (X : TopRep.{0,0,0} ℤ G) (r : G → G → G → X) (q : Fin 4 → G) : X :=
  X.ρ (q 0) (r ((q 0)⁻¹ * q 1) ((q 1)⁻¹ * q 2) ((q 2)⁻¹ * q 3))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barThree_equivariant (X : TopRep.{0,0,0} ℤ G) (r : G → G → G → X)
    (g : G) (q : Fin 4 → G) : X.ρ g (barThree X r (fun i => g⁻¹ * q i)) = barThree X r q := by
  have h01 : (g⁻¹ * q 0)⁻¹ * (g⁻¹ * q 1) = (q 0)⁻¹*q 1 := by group
  have h12 : (g⁻¹ * q 1)⁻¹ * (g⁻¹ * q 2) = (q 1)⁻¹*q 2 := by group
  have h23 : (g⁻¹ * q 2)⁻¹ * (g⁻¹ * q 3) = (q 2)⁻¹*q 3 := by group
  have h0 : X.ρ g * X.ρ (g⁻¹*q 0) = X.ρ (q 0) := by
    rw [← map_mul,mul_inv_cancel_left]
  simp only [barThree,h01,h12,h23]
  change (X.ρ g * X.ρ (g⁻¹*q 0)) (r ((q 0)⁻¹*q 1) ((q 1)⁻¹*q 2) ((q 2)⁻¹*q 3)) = _
  rw [h0]

theorem barThree_locallyConstant (X : TopRep.{0,0,0} ℤ G) (r : G → G → G → X)
    (hr : IsLocallyConstant (fun p : G × G × G => r p.1 p.2.1 p.2.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y)) :
    IsLocallyConstant (barThree X r) := by
  let k (q : Fin 4 → G) := ((q 0)⁻¹*q 1,(q 1)⁻¹*q 2,(q 2)⁻¹*q 3)
  have hk : Continuous k :=
    ((continuous_apply 0).inv.mul (continuous_apply 1)).prodMk
      (((continuous_apply 1).inv.mul (continuous_apply 2)).prodMk
        ((continuous_apply 2).inv.mul (continuous_apply 3)))
  rw [IsLocallyConstant.iff_eventually_eq] at hr ⊢
  intro q
  have hloc := hk.continuousAt.eventually (hr (k q))
  have hact := ho (r (k q).1 (k q).2.1 (k q).2.2)
  rw [IsLocallyConstant.iff_eventually_eq] at hact
  have hgr := (continuous_apply (0 : Fin 4)).continuousAt.eventually (hact (q 0))
  filter_upwards [hloc,hgr] with z hz hz'
  change X.ρ (z 0) (r (k z).1 (k z).2.1 (k z).2.2) =
    X.ρ (q 0) (r (k q).1 (k q).2.1 (k q).2.2)
  rw [hz,hz']

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem barThree_alternating_sum_zero (X : TopRep.{0,0,0} ℤ G) (r : G → G → G → X)
    (hd : ∀ g h k l, X.ρ g (r h k l) - r (g*h) k l + r g (h*k) l -
      r g h (k*l) + r g h k = 0) (q : Fin 5 → G) :
    ∑ i : Fin 5, (-1 : ℤ)^i.val • barThree X r (fun j => q (i.succAbove j)) = 0 := by
  let g : G := (q 0)⁻¹*q 1
  let h : G := (q 1)⁻¹*q 2
  let k : G := (q 2)⁻¹*q 3
  let l : G := (q 3)⁻¹*q 4
  have hg : q 0*g = q 1 := by dsimp [g]; group
  have hgh : g*h = (q 0)⁻¹*q 2 := by dsimp [g,h]; group
  have hhk : h*k = (q 1)⁻¹*q 3 := by dsimp [h,k]; group
  have hkl : k*l = (q 2)⁻¹*q 4 := by dsimp [k,l]; group
  have hin : X.ρ (q 0) * X.ρ g = X.ρ (q 1) := by rw [← map_mul,hg]
  have h₀ : barThree X r (fun j => q ((0 : Fin 5).succAbove j)) =
      X.ρ (q 0) (X.ρ g (r h k l)) := by
    change X.ρ (q 1) (r h k l) = (X.ρ (q 0) * X.ρ g) (r h k l)
    rw [hin]
  have h₁ : barThree X r (fun j => q ((1 : Fin 5).succAbove j)) = X.ρ (q 0) (r (g*h) k l) := by
    change X.ρ (q 0) (r ((q 0)⁻¹*q 2) k l) = _
    rw [hgh]
  have h₂ : barThree X r (fun j => q ((2 : Fin 5).succAbove j)) = X.ρ (q 0) (r g (h*k) l) := by
    change X.ρ (q 0) (r g ((q 1)⁻¹*q 3) l) = _
    rw [hhk]
  have h₃ : barThree X r (fun j => q ((3 : Fin 5).succAbove j)) = X.ρ (q 0) (r g h (k*l)) := by
    change X.ρ (q 0) (r g h ((q 2)⁻¹*q 4)) = _
    rw [hkl]
  have h₄ : barThree X r (fun j => q ((4 : Fin 5).succAbove j)) = X.ρ (q 0) (r g h k) := rfl
  let φ (i : Fin 5) := (-1 : ℤ)^i.val • barThree X r (fun j => q (i.succAbove j))
  have hsum : (∑ i : Fin 5, φ i) = φ 0 + (φ 1 + φ 2 + φ 3 + φ 4) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_four]
    rfl
  change (∑ i : Fin 5, φ i) = 0
  rw [hsum]
  dsimp only [φ]
  rw [h₀,h₁,h₂,h₃,h₄]
  have he := congrArg (fun y : X => X.ρ (q 0) y) (hd g h k l)
  simp only [sub_eq_add_neg,map_add,map_neg,_root_.map_zero] at he
  simpa only [Fin.val_zero,show (1 : Fin 5).val = 1 from rfl,
    show (2 : Fin 5).val = 2 from rfl,show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl,pow_zero,pow_one,
    show (-1 : ℤ)^2 = 1 from by decide,show (-1 : ℤ)^3 = -1 from by decide,
    show (-1 : ℤ)^4 = 1 from by decide,one_smul,neg_one_smul,add_assoc] using he

theorem native_homogeneous_three_cycle_exists [LocallyCompactSpace G]
    (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X] (r : G → G → G → X)
    (hr : IsLocallyConstant (fun p : G × G × G => r p.1 p.2.1 p.2.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k l, X.ρ g (r h k l) - r (g*h) k l + r g (h*k) l -
      r g h (k*l) + r g h k = 0) :
    ∃ c : (homogeneousCochains X).X 3,
      ((homogeneousCochains X).d 3 4).hom c = 0 ∧
      ∀ q, resolutionEval X 4 c.val q = barThree X r q := by
  let f : C(Fin 4 → G,X) := ⟨barThree X r,(barThree_locallyConstant X r hr ho).continuous⟩
  obtain ⟨c,hc⟩ := homogeneousCochain_eval_surj X 3 f (barThree_equivariant X r)
  refine ⟨c,?_,hc⟩
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  apply resolutionEval_injective X 5
  funext q
  rw [resolutionEval_d]
  simp only [hc]
  change (∑ i : Fin 5, (-1 : ℤ)^i.val • barThree X r (fun j => q (i.succAbove j))) = _
  rw [barThree_alternating_sum_zero X r hd]
  rfl

def nativeThreeClass [LocallyCompactSpace G] (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X]
    (r : G → G → G → X) (hr : IsLocallyConstant (fun p : G × G × G => r p.1 p.2.1 p.2.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k l, X.ρ g (r h k l) - r (g*h) k l + r g (h*k) l -
      r g h (k*l) + r g h k = 0) : continuousCohomology 3 X := by
  let hE := native_homogeneous_three_cycle_exists X r hr ho hd
  let D := homogeneousCochains X
  let iso := Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 3 4 (by simp))
    (TopModuleCat.isLimitKer (D.d 3 4)) (Iso.refl _)
  exact (ContinuousCohomology.π X 3).hom (iso.inv ⟨hE.choose,hE.choose_spec.1⟩)

#print axioms nativeThreeClass

end CasselsNativeGlobalObstructionScratch
