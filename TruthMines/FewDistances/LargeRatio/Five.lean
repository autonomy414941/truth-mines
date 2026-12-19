import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

open Finset
open Filter Topology
open Matrix
namespace TruthMines.FewDistances.LargeRatio
namespace SWFive

/-- In the closed barycentric range, normalized supporting slopes at a
marked apex either force an apex collision or yield a saturated separating line. -/
theorem projected_bipyramid_weak_slope_alternative
    (x y w : Fin 3 → ℝ) (θ : ℝ)
    (hw : ∀ i, 0 < w i) (hwt : ∑ i, w i = 1)
    (hbound : ∀ i, w i ≤ 1-θ)
    (hx : ∑ i, w i * x i = θ) (hy : ∑ i, w i * y i = 0)
    (xupper : ∀ i, x i≤1)
    (supports : ∀ i, ∃ a : ℝ, 1≤x i+a*y i ∧ ∀ j, 0≤x j+a*y j) :
    (∃ i, x i=1 ∧ y i=0) ∨
      ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
        ∃ s : ℝ, x i+s*y i=1 ∧ x j+s*y j=1 ∧ x k+s*y k=0 := by
  classical
  by_cases hz : ∃ i, y i=0
  · obtain ⟨i,hi⟩ := hz
    obtain ⟨a,ha,_⟩ := supports i
    exact Or.inl ⟨i,le_antisymm (xupper i) (by simpa [hi] using ha),hi⟩
  push_neg at hz
  have bad (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hi : (0<y i ∧ 0<y j) ∨ (y i<0 ∧ y j<0)) :
      w k=1-θ ∧ ∃ s : ℝ, x i+s*y i=1 ∧ x j+s*y j=1 ∧ x k+s*y k=0 := by
    obtain ⟨a,hai,ha⟩ := supports i
    obtain ⟨b,hbj,hb⟩ := supports j
    have cover : Finset.univ = ({i,j,k} : Finset (Fin 3)) :=
      (by decide : ∀ i j k : Fin 3, i≠j → i≠k → j≠k →
        Finset.univ = ({i,j,k} : Finset (Fin 3))) i j k hij hik hjk
    have useSlope (s : ℝ) (hsi : 1≤x i+s*y i) (hsj : 1≤x j+s*y j)
        (hsk : 0≤x k+s*y k) :
        w k=1-θ ∧ ∃ u : ℝ, x i+u*y i=1 ∧ x j+u*y j=1 ∧ x k+u*y k=0 := by
      have weighted : ∑ l, w l * (x l+s*y l) = θ := by
        simp_rw [mul_add, show ∀ l, w l*(s*y l)=s*(w l*y l) by intro; ring]
        rw [Finset.sum_add_distrib, ←Finset.mul_sum, hx,hy,mul_zero,add_zero]
      rw [cover] at weighted hwt
      simp [Finset.sum_insert,hij,hik,hjk] at weighted hwt
      have I := mul_le_mul_of_nonneg_left hsi (hw i).le
      have J := mul_le_mul_of_nonneg_left hsj (hw j).le
      have K := mul_nonneg (hw k).le hsk
      have ek : w k=1-θ := by linarith [hbound k]
      have Ii : w i * (x i+s*y i)=w i := by linarith
      have Jj : w j * (x j+s*y j)=w j := by linarith
      have Kk : w k * (x k+s*y k)=0 := by linarith
      refine ⟨ek,s,?_,?_,?_⟩
      · exact (mul_right_inj' (hw i).ne').mp (Ii.trans (mul_one _).symm)
      · exact (mul_right_inj' (hw j).ne').mp (Jj.trans (mul_one _).symm)
      · exact (mul_eq_zero.mp Kk).resolve_left (hw k).ne'
    rcases hi with ⟨pi,pj⟩|⟨ni,nj⟩
    · rcases le_total a b with hab|hba
      · exact useSlope b (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) pi.le])
          hbj (hb k)
      · exact useSlope a hai (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) pj.le])
          (ha k)
    · rcases le_total a b with hab|hba
      · exact useSlope a hai (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (neg_nonneg.mpr nj.le)])
          (ha k)
      · exact useSlope b (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (neg_nonneg.mpr ni.le)])
          hbj (hb k)
  right
  have finish (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
      (H : (0<y i ∧ 0<y j) ∨ (y i<0 ∧ y j<0)) :
      ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
        ∃ s : ℝ, x i+s*y i=1 ∧ x j+s*y j=1 ∧ x k+s*y k=0 :=
    ⟨i,j,k,hij,hik,hjk,bad i j k hij hik hjk H⟩
  have s0 := lt_or_gt_of_ne (hz 0)
  have s1 := lt_or_gt_of_ne (hz 1)
  have s2 := lt_or_gt_of_ne (hz 2)
  rcases s0 with n0|p0 <;> rcases s1 with n1|p1
  · exact finish 0 1 2 (by decide) (by decide) (by decide) (Or.inr ⟨n0,n1⟩)
  · rcases s2 with n2|p2
    · exact finish 0 2 1 (by decide) (by decide) (by decide) (Or.inr ⟨n0,n2⟩)
    · exact finish 1 2 0 (by decide) (by decide) (by decide) (Or.inl ⟨p1,p2⟩)
  · rcases s2 with n2|p2
    · exact finish 1 2 0 (by decide) (by decide) (by decide) (Or.inr ⟨n1,n2⟩)
    · exact finish 0 2 1 (by decide) (by decide) (by decide) (Or.inl ⟨p0,p2⟩)
  · exact finish 0 1 2 (by decide) (by decide) (by decide) (Or.inl ⟨p0,p1⟩)

#print axioms projected_bipyramid_weak_slope_alternative

/-- Edge-specific supporting functionals imply the closed barycentric
alternative, with no requirement of a common supporting functional. -/
theorem projected_bipyramid_from_separate_supports
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e u v : E) (x y h w : Fin 3 → ℝ) (θ : ℝ)
    (hθ : 0<θ) (hw : ∀ i, 0<w i) (hwt : ∑ i, w i = 1)
    (hbound : ∀ i, w i ≤ 1-θ)
    (hx : ∑ i, w i*x i=θ) (hy : ∑ i, w i*y i=0)
    (coord : ∀ j, P j=x j • e+y j • u+h j • v)
    (axial : ∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ g u=0 ∧ ∀ j, g (P j)≤1)
    (support : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f v=0 ∧ f e≤1 ∧
      ∀ j, f (P i-P j)≤1) :
    (∃ i, x i=1 ∧ y i=0) ∨
      ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
        ∃ s : ℝ, x i+s*y i=1 ∧ x j+s*y j=1 ∧ x k+s*y k=0 := by
  have ev (f : E →ₗ[ℝ] ℝ) (hv : f v=0) (j) :
      f (P j)=f e*x j+f u*y j := by
    rw [coord,map_add,map_add,map_smul,map_smul,map_smul,hv]
    simp only [smul_eq_mul]
    ring
  have xu (j) : x j≤1 := by
    obtain ⟨g,ge,gv,gu,H⟩ := axial
    simpa [ev g gv j,ge,gu] using H j
  apply projected_bipyramid_weak_slope_alternative x y w θ hw hwt hbound hx hy xu
  intro i
  obtain ⟨f,fi,fv,fe,F⟩ := support i
  have nonneg (j) : 0≤f (P j) := by
    have H := F j
    rw [map_sub,fi] at H
    linarith
  have weighted : ∑ j, w j*f (P j) = f e*θ := by
    have step (j) : w j * f (P j) = f e*(w j*x j)+f u*(w j*y j) := by
      rw [ev _ fv]
      ring
    simp_rw [step]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx,hy,mul_zero,add_zero]
  have fePos : 0<f e := by
    have lower : w i * f (P i) ≤ ∑ j, w j*f (P j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (nonneg j)) (mem_univ i)
    rw [fi,mul_one,weighted] at lower
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg H hθ.le)) ((hw i).trans_le lower)
  refine ⟨f u / f e,?_,?_⟩
  · have id : x i+f u/f e*y i=(f e*x i+f u*y i)/f e := by field_simp
    rw [id,←ev _ fv,fi]
    exact (le_div_iff₀ fePos).mpr (by simpa using fe)

  · intro j
    have H := nonneg j
    rw [ev _ fv] at H
    have id : x j+f u/f e*y j=(f e*x j+f u*y j)/f e := by field_simp
    rw [id]
    exact div_nonneg H fePos.le

#print axioms projected_bipyramid_from_separate_supports

/-- Lift the projected boundary alternative back to original edge directions
or a plane generated by two edges incident with the opposite apex. -/
theorem bipyramid_projected_alternative_lifts
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e u v : E) (x y h w : Fin 3 → ℝ) (θ : ℝ)
    (coord : ∀ j, P j=x j • e+y j • u+h j • v)
    (diff : ∀ j, P j≠e)
    (nonzeroY : ∀ j, y j≠0)
    (alt : (∃ i, x i=1 ∧ y i=0) ∨
      ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
        ∃ s : ℝ, x i+s*y i=1 ∧ x j+s*y j=1 ∧ x k+s*y k=0)
    (nparallel : ∀ i j, i≠j → ∀ t : ℝ, P j-e ≠ t • (P i-e)) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
      ∃ a b : ℝ, v=a • (P i-e)+b • (P j-e) := by
  rcases alt with ⟨i,_,hy⟩|⟨i,j,k,hij,hik,hjk,hk,s,hi,hj,_⟩
  · exact False.elim (nonzeroY i hy)
  refine ⟨i,j,k,hij,hik,hjk,hk,?_⟩
  let C := y i*h j-y j*h i
  have subid : y i • (P j-e)-y j • (P i-e)=C • v := by
    have Hx : y i*(x j-1)-y j*(x i-1)=0 := by
      rw [show x i-1= -s*y i by linarith, show x j-1= -s*y j by linarith]
      ring
    calc
      _ = (y i*(x j-1)-y j*(x i-1)) • e + C • v := by rw [coord i,coord j]; dsimp [C]; module
      _ = C • v := by rw [Hx,zero_smul,zero_add]
  have hn : C≠0 := by
    intro HC
    have Z := sub_eq_zero.mp (by simpa [HC] using subid)
    apply nparallel i j hij (y j/y i)
    have Y := congrArg (fun z : E => (y i)⁻¹ • z) Z
    simpa [smul_smul,inv_mul_cancel₀ (nonzeroY i),div_eq_mul_inv,mul_comm] using Y
  refine ⟨-(y j/C),y i/C,?_⟩
  have Y := congrArg (fun z : E => C⁻¹ • z) subid
  simp only [smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul] at Y
  rw [←Y]
  simp [div_eq_mul_inv,mul_comm,sub_eq_add_neg,neg_smul,add_comm]

#print axioms bipyramid_projected_alternative_lifts

/-- In the nonhorizontal coordinate analysis, lift both possible outcomes:
a line through the opposite apex, or a boundary-dependent plane. -/
theorem bipyramid_oblique_directions
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e u v : E) (x y h w : Fin 3 → ℝ) (θ : ℝ)
    (hθ : 0<θ) (hw : ∀ i, 0<w i) (hwt : ∑ i, w i=1)
    (hbound : ∀ i, w i≤1-θ) (hx : ∑ i, w i*x i=θ) (hy : ∑ i, w i*y i=0)
    (coord : ∀ j, P j=x j • e+y j • u+h j • v)
    (diff : ∀ j, P j≠e)
    (nparallel : ∀ i j, i≠j → ∀ t : ℝ, P j-e ≠ t • (P i-e))
    (axial : ∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ g u=0 ∧ ∀ j, g (P j)≤1)
    (support : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f v=0 ∧ f e≤1 ∧
      ∀ j, f (P i-P j)≤1) :
    (∃ i, ∃ a : ℝ, v=a • (P i-e)) ∨
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
      ∃ a b : ℝ, v=a • (P i-e)+b • (P j-e) := by
  by_cases hz : ∃ i, y i=0
  · obtain ⟨i,zi⟩ := hz
    obtain ⟨g,ge,gv,gu,H⟩ := axial
    have xle : x i≤1 := by
      specialize H i
      rw [coord,map_add,map_add,map_smul,map_smul,map_smul,ge,gv,gu] at H
      simpa [smul_eq_mul] using H
    obtain ⟨f',fi',fv',fe',F⟩ := support i
    have ef (j : Fin 3) : f' (P j)=f' e*x j+f' u*y j := by
      rw [coord,map_add,map_add,map_smul,map_smul,map_smul,fv']
      simp only [smul_eq_mul]; ring
    have nonneg (j : Fin 3) : 0≤f' (P j) := by
      have J := F j
      rw [map_sub,fi'] at J
      linarith
    have weighted : ∑ j, w j*f' (P j)=f' e*θ := by
      have step (j : Fin 3) : w j*f' (P j)=f' e*(w j*x j)+f' u*(w j*y j) := by rw [ef]; ring
      simp_rw [step]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx,hy,mul_zero,add_zero]
    have Fpos : 0<f' e := by
      have lower : w i*f' (P i)≤∑ j,w j*f' (P j) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (nonneg j)) (mem_univ i)
      rw [fi',mul_one,weighted] at lower
      by_contra! H
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg H hθ.le)) ((hw i).trans_le lower)
    have eq : f' e*x i=1 := by simpa [zi] using (ef i).symm.trans fi'
    have xpos : 0<x i := by
      by_contra! H
      have J := mul_nonpos_of_nonneg_of_nonpos Fpos.le H
      linarith
    have xi : x i=1 := by nlinarith [mul_nonneg (sub_nonneg.mpr fe') xpos.le]
    have Hcoord : P i-e=h i • v := by rw [coord i,xi,zi,one_smul,zero_smul,add_zero]; abel
    have hn : h i≠0 := by
      intro H; rw [H,zero_smul] at Hcoord
      exact diff i (sub_eq_zero.mp Hcoord)
    left
    refine ⟨i,(h i)⁻¹,?_⟩
    rw [Hcoord,smul_smul,inv_mul_cancel₀ hn,one_smul]
  · push Not at hz
    right
    exact bipyramid_projected_alternative_lifts P e u v x y h w θ coord diff hz
      (projected_bipyramid_from_separate_supports P e u v x y h w θ hθ hw hwt hbound hx hy coord axial support)
      nparallel

#print axioms bipyramid_oblique_directions
theorem quotient_axis_adapted_basis
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (g : E →ₗ[ℝ] ℝ) (e v : E)
    (he : g e=1) (hv : g v=0) (vn : v≠0) :
    ∃ u : E, g u=0 ∧ LinearIndependent ℝ ![e,u,v] := by
  have gs : Function.Surjective g := by
    intro t
    exact ⟨t • e,by simp [he,smul_eq_mul]⟩
  have rango : Module.finrank ℝ g.range=1 := by
    rw [LinearMap.range_eq_top.mpr gs,finrank_top,Module.finrank_self]
  have kerDim : Module.finrank ℝ g.ker=2 := by
    have H := g.finrank_range_add_finrank_ker
    omega
  have vl : (ℝ ∙ v) ≤ g.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  have strictly : (ℝ ∙ v)<g.ker := by
    apply lt_of_le_of_ne vl
    intro eq
    have H : Module.finrank ℝ (ℝ ∙ v)=1 := finrank_span_singleton vn
    rw [eq,kerDim] at H
    norm_num at H
  obtain ⟨u,hu,un⟩ := SetLike.exists_of_lt strictly
  change g u=0 at hu
  refine ⟨u,hu,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro s h i
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.empty_val'] at h
  have first := congrArg g h
  simp [he,hu,hv,smul_eq_mul] at first
  have H : s 1 • u+s 2 • v=0 := by simpa [first] using h
  have second : s 1=0 := by
    by_contra Q
    have R := congrArg (fun z : E => (s 1)⁻¹ • z) H
    simp only [smul_add,smul_zero,smul_smul,inv_mul_cancel₀ Q,one_smul] at R
    exact un (Submodule.mem_span_singleton.mpr
      ⟨-((s 1)⁻¹*s 2),by rw [neg_smul]; linear_combination (norm := module) -R⟩)
  have third : s 2=0 := by
    rw [second,zero_smul,zero_add] at H
    exact (smul_eq_zero.mp H).resolve_right vn
  fin_cases i <;> assumption

theorem quotient_axis_coordinate_representation
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (g : E →ₗ[ℝ] ℝ) (e v : E)
    (he : g e=1) (hv : g v=0) (vn : v≠0) :
    ∃ u : E, g u=0 ∧ ∃ C : E ≃ₗ[ℝ] (Fin 3 → ℝ),
       C e=![1,0,0] ∧ C u=![0,1,0] ∧ C v=![0,0,1] ∧
       ∀ p, p=C p 0 • e+C p 1 • u+C p 2 • v := by
  obtain ⟨u,hu,ind⟩ := quotient_axis_adapted_basis dim g e v he hv vn
  let B : Module.Basis (Fin 3) ℝ E := Module.Basis.mk ind
    (ind.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
  have Bv (i : Fin 3) : B i=![e,u,v] i := Module.Basis.mk_apply _ _ _
  refine ⟨u,hu,B.equivFun,?_,?_,?_,?_⟩
  · rw [show e=B 0 by rw [Bv]; rfl]
    ext i
    rw [Module.Basis.equivFun_self]
    fin_cases i <;> rfl
  · rw [show u=B 1 by rw [Bv]; rfl]
    ext i
    rw [Module.Basis.equivFun_self]
    fin_cases i <;> rfl
  · rw [show v=B 2 by rw [Bv]; rfl]
    ext i
    rw [Module.Basis.equivFun_self]
    fin_cases i <;> rfl
  · intro p
    have H := (B.sum_repr p).symm
    simpa [Fin.sum_univ_succ,Bv,Module.Basis.equivFun_apply,add_assoc] using H

#print axioms quotient_axis_coordinate_representation

/-- The direction alternative works for *every* nonzero short direction;
no nonhorizontal or distinct-projection assumption is needed. -/
theorem bipyramid_direction_alternative_without_coordinates
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 3 → E) (e v : E) (vn : v≠0)
    (w : Fin 3 → ℝ) (θ : ℝ) (hθ : 0<θ) (hw : ∀ i, 0<w i)
    (mass : ∑ i, w i=1) (bound : ∀ i, w i≤1-θ)
    (bary : ∑ i, w i • P i=θ • e)
    (diff : ∀ j, P j≠e)
    (parallel : ∀ i j, i≠j → ∀ t : ℝ, P j-e≠t • (P i-e))
    (axial : ∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ ∀ j, g (P j)≤1)
    (support : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f v=0 ∧ f e≤1 ∧
      ∀ j, f (P i-P j)≤1) :
    (∃ i, ∃ t : ℝ, v=t • (P i-e)) ∨
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ w k=1-θ ∧
      ∃ a b : ℝ, v=a • (P i-e)+b • (P j-e) := by
  obtain ⟨g,ge,gv,gP⟩ := axial
  obtain ⟨u,gu,C,Ce,_,_,coord⟩ := quotient_axis_coordinate_representation dim g e v ge gv vn
  have HX : ∑ i, w i*C (P i) 0=θ := by
    have H := congrArg (fun p => C p 0) bary
    change C (∑ i,w i • P i) 0=C (θ • e) 0 at H
    simpa [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Ce] using H
  have HY : ∑ i, w i*C (P i) 1=0 := by
    have H := congrArg (fun p => C p 1) bary
    change C (∑ i,w i • P i) 1=C (θ • e) 1 at H
    simpa [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Ce] using H
  exact bipyramid_oblique_directions P e u v (fun j => C (P j) 0) (fun j => C (P j) 1)
    (fun j => C (P j) 2) w θ hθ hw mass bound HX HY (fun j => coord (P j))
    diff parallel ⟨g,ge,gv,gu,gP⟩ support

#print axioms bipyramid_direction_alternative_without_coordinates
/-- Three independent lines do not contain the difference directions
of any equilateral triple. -/
theorem equilateral_triple_excluded_by_three_independent_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P R : Fin 3 → E) (ind : LinearIndependent ℝ R)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=1)
    (directions : ∀ i j, i≠j → ∃ k : Fin 3, ∃ t : ℝ, P i-P j=t • R k) : False := by
  classical
  obtain ⟨i,a,A⟩ := directions 1 0 (by decide)
  obtain ⟨j,b,B⟩ := directions 2 0 (by decide)
  obtain ⟨k,c,C⟩ := directions 2 1 (by decide)
  have A1 := unit 1 0 (by decide)
  have B1 := unit 2 0 (by decide)
  have C1 := unit 2 1 (by decide)
  have an : a≠0 := by intro H; simp [A,H] at A1
  have bn : b≠0 := by intro H; simp [B,H] at B1
  have cn : c≠0 := by intro H; simp [C,H] at C1
  have relation : b • R j-a • R i-c • R k=0 := by rw [←A,←B,←C]; abel
  have coefs (l : Fin 3) :
      (if l=j then b else 0)-(if l=i then a else 0)-(if l=k then c else 0)=0 := by
    refine (Fintype.linearIndependent_iff.mp ind) (fun l : Fin 3 => (if l=j then b else 0)-(if l=i then a else 0)-(if l=k then c else 0)) ?_ l
    simp_rw [sub_smul]
    simp only [Finset.sum_sub_distrib,ite_smul,zero_smul,Finset.sum_ite_eq',mem_univ,if_true]
    exact relation
  have eq : i=j := by
    by_contra neq
    by_cases H : j=k
    · have e := coefs i
      simp only [if_neg neq,if_pos rfl,neg_sub,zero_sub] at e
      have hik : i≠k := neq ∘ (fun l => l.trans H.symm)
      have ee := coefs i
      simp [neq,hik] at ee
      exact an ee
    · have ee := coefs j
      simp [Ne.symm neq,H] at ee
      exact bn ee
  subst j
  have ar : |a| *‖R i‖=1 := by simpa [A,norm_smul,Real.norm_eq_abs] using A1
  have br : |b| *‖R i‖=1 := by simpa [B,norm_smul,Real.norm_eq_abs] using B1
  have nz : ‖R i‖≠0 := by intro H; simp [H] at ar
  have same := mul_right_cancel₀ nz (br.trans ar.symm)
  have Z : P 2-P 1=(b-a) • R i := by rw [sub_smul,←B,←A]; abel
  rw [Z,norm_smul,Real.norm_eq_abs] at C1
  rcases abs_eq_abs.mp same with h|h
  · simp [h] at C1
  · have h' : b-a=(-2:ℝ)*a := by linarith
    rw [h',abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_assoc,ar] at C1
    norm_num at C1

#print axioms equilateral_triple_excluded_by_three_independent_rays

theorem independent_rays_not_parallel
    {E : Type*} [AddCommGroup E] [Module ℝ E] (R : Fin 3 → E)
    (ind : LinearIndependent ℝ R) (i j : Fin 3) (ne : i≠j) (t : ℝ) :
    R j≠t • R i := by
  intro h
  have H := (Fintype.linearIndependent_iff.mp ind)
    (fun l : Fin 3 => (if l=j then (1:ℝ) else 0)-(if l=i then t else 0))
  have Z : ∑ l : Fin 3, ((if l=j then (1:ℝ) else 0)-(if l=i then t else 0)) • R l=0 := by
    simp_rw [sub_smul]
    simp [sum_sub_distrib,ite_smul,h]
  have K := H Z j
  simp [ne.symm] at K

/-- Unlike the coarser tetrahedron-edge argument, strict barycentric
weights leave only the three edges incident with the opposite apex. -/
theorem strict_bipyramid_apex_class_card_le_two
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 3 → E) (e : E)
    (ind : LinearIndependent ℝ (fun j => P j-e))
    (w : Fin 3 → ℝ) (θ : ℝ) (hθ : 0<θ) (hw : ∀ i, 0<w i)
    (mass : ∑ i, w i=1) (bound : ∀ i, w i<1-θ)
    (bary : ∑ i, w i • P i=θ • e)
    (X : I → E) (unit : ∀ i j, i≠j → ‖X i-X j‖=1)
    (cert : ∀ i j, i≠j →
      let v := X i-X j
      (∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ ∀ k, g (P k)≤1) ∧
      ∀ k, ∃ f : E →ₗ[ℝ] ℝ, f (P k)=1 ∧ f v=0 ∧ f e≤1 ∧
        ∀ l, f (P k-P l)≤1) :
    Fintype.card I≤2 := by
  have rays (i j : I) (ne : i≠j) : ∃ k, ∃ t : ℝ, X i-X j=t • (P k-e) := by
    have nz : X i-X j≠0 := by
      intro z
      have U := unit i j ne
      rw [z,norm_zero] at U
      norm_num at U
    have diff (k : Fin 3) : P k≠e := by
      intro h
      exact ind.ne_zero k (sub_eq_zero.mpr h)
    obtain ⟨ax,su⟩ := cert i j ne
    rcases bipyramid_direction_alternative_without_coordinates dim P e (X i-X j)
      nz w θ hθ hw mass (fun k => (bound k).le) bary diff
      (independent_rays_not_parallel _ ind) ax su with yes|⟨i',j',k',_,_,_,Z,_⟩
    · exact yes
    · exact False.elim ((bound k').ne Z)
  by_contra! h
  let L : Fin 3 → I := (Fintype.equivFin I).symm ∘ Fin.castLE h
  have inj : Function.Injective L :=
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective h)
  exact equilateral_triple_excluded_by_three_independent_rays (X ∘ L) _ ind
    (fun i j ne => unit _ _ (inj.ne ne)) (fun i j ne => rays _ _ (inj.ne ne))

#print axioms strict_bipyramid_apex_class_card_le_two
theorem finite_equilateral_vertex_not_in_other_hull
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (A : I → E) (unit : ∀ i j, i≠j → ‖A i-A j‖=1) (p : I) :
    A p ∉ convexHull ℝ (A '' {q | q≠p}) := by
  classical
  let S := (Finset.univ : Finset I).erase p
  have support (q : I) : ∃ f : StrongDual ℝ E, ‖f‖≤1 ∧ f (A p-A q)=‖A p-A q‖ := by
    obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ (A p-A q)
    exact ⟨f,hf,he⟩
  choose f hf hmax using support
  let F : StrongDual ℝ E := ∑ q∈S, f q
  have bounded (q : I) (x : E) : f q x≤‖x‖ := by
    have H := ((f q).le_opNorm x).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf q) (norm_nonneg x))
    rw [Real.norm_eq_abs] at H
    exact (le_abs_self _).trans H
  have ev (q r : I) (hq : q≠p) : 0≤f q (A p-A r) := by
    have H := bounded q (A r-A q)
    have U := hmax q
    rw [unit _ _ hq.symm] at U
    by_cases e : r=q
    · subst r; linarith only [U]
    · rw [unit _ _ e] at H
      rw [map_sub] at H U ⊢
      linarith only [H,U]
  have strict (r : I) (hr : r≠p) : F (A r)<F (A p) := by
    have H : 1 ≤ ∑ q∈S, f q (A p-A r) := by
      have R : r∈S := Finset.mem_erase.mpr ⟨hr,Finset.mem_univ _⟩
      calc
        _ = f r (A p-A r) := by rw [hmax,unit _ _ hr.symm]
        _ ≤ _ := Finset.single_le_sum (fun q hq => ev q r (Finset.ne_of_mem_erase hq)) R
    have E : F (A p-A r)=∑ q∈S, f q (A p-A r) := by
      simp [F,ContinuousLinearMap.sum_apply]
    rw [←E,map_sub] at H
    linarith only [H]
  let C : Set E := {x | F x<F (A p)}
  have cv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change F x<F (A p) at hx
    change F y<F (A p) at hy
    change F (a • x+b • y)<F (A p)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    by_cases az : a=0
    · subst a; simp only [zero_add] at hab; rw [hab,zero_mul,zero_add,one_mul]; exact hy
    · have hlt := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm az))
      have hle := mul_le_mul_of_nonneg_left hy.le hb
      linarith only [hlt,hle,congrArg (fun t : ℝ => t*F (A p)) hab]
  have inc : convexHull ℝ (A '' {q | q≠p}) ⊆ C :=
    convexHull_min (by rintro _ ⟨i,hi,rfl⟩; exact strict i hi) cv
  intro h
  have H := inc h
  change F (A p)<F (A p) at H
  exact (lt_irrefl _) H


theorem four_indices_two_two_partition :
    ∀ S : Finset (Fin 4), 2≤S.card → 2≤Sᶜ.card →
      ∃ i j k l : Fin 4, S={i,j} ∧ Sᶜ={k,l} ∧ i≠j ∧ k≠l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by decide

theorem radon_pair_of_equilateral_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2)
    (A : Fin 4 → E) (unit : ∀ i j, i≠j → ‖A i-A j‖=1) :
    ∃ i j k l : Fin 4, i≠j ∧ k≠l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧
      ∃ p : E, p∈segment ℝ (A i) (A j) ∧ p∈segment ℝ (A k) (A l) := by
  classical
  have hdep : ¬ AffineIndependent ℝ A := by
    rw [←finrank_vectorSpan_le_iff_not_affineIndependent ℝ A (n:=2)]
    · exact (Submodule.finrank_le _).trans hdim
    · decide
  obtain ⟨S,p,hS,hSc⟩ := Convex.radon_partition hdep
  have two (U : Set (Fin 4)) (hU : p∈convexHull ℝ (A '' U))
      (hUc : p∈convexHull ℝ (A '' Uᶜ)) : 2≤(Finset.univ.filter (·∈U)).card := by
    by_contra! hlt
    have hne : U.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Set.image_empty,convexHull_empty] at hU
      exact hU
    obtain ⟨z,hz⟩ := hne
    have small : (Finset.univ.filter (·∈U)).card≤1 := by omega
    have one : ∀ y∈U, y=z := by
      intro y hy
      exact Finset.card_le_one.mp small y (by simp [hy]) z (by simp [hz])
    have only : U={z} := Set.eq_singleton_iff_unique_mem.mpr ⟨hz,one⟩
    rw [only,Set.image_singleton,convexHull_singleton,Set.mem_singleton_iff] at hU
    subst p
    have H := finite_equilateral_vertex_not_in_other_hull A unit z
    apply H
    exact convexHull_mono (Set.image_mono (by
      intro q hq
      simpa [only] using hq)) hUc
  let U := Finset.univ.filter (·∈S)
  have UC : Uᶜ = Finset.univ.filter (·∈Sᶜ) := by ext q; simp [U]
  have h₂ : 2≤U.card := two S hS hSc
  have h₂' : 2≤Uᶜ.card := by
    rw [UC]
    convert (two Sᶜ hSc (by simpa only [compl_compl] using hS)) using 2
    ext q; simp
  obtain ⟨i,j,k,l,eq,eq',hij,hkl,hik,hil,hjk,hjl⟩ := four_indices_two_two_partition U h₂ h₂'
  have S₁ : S=({i,j} : Set (Fin 4)) := by
    ext q
    have e := Finset.ext_iff.mp eq q
    simpa [U] using e
  have S₂ : Sᶜ=({k,l} : Set (Fin 4)) := by
    ext q
    have e := Finset.ext_iff.mp (UC.symm.trans eq') q
    simpa using e
  rw [S₁,Set.image_pair,convexHull_pair] at hS
  rw [S₂,Set.image_pair,convexHull_pair] at hSc
  exact ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,p,hS,hSc⟩
theorem balanced_diagonal_ratios {a b : ℝ}
    (h₁ : 1≤a+b) (h₂ : 1≤a+(1-b)) (h₃ : 1≤(1-a)+b) (h₄ : 1≤(1-a)+(1-b)) :
    a=1/2 ∧ b=1/2 := by
  constructor <;> linarith

theorem equilateral_quad_from_crossing_diagonals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h₁ : ‖a • u-b • v‖=1)
    (h₂ : ‖a • u+(1-b) • v‖=1)
    (h₃ : ‖(1-a) • u+b • v‖=1)
    (h₄ : ‖(1-a) • u-(1-b) • v‖=1) :
    a=1/2 ∧ b=1/2 := by
  have N (t : ℝ) (h : 0≤t) (x : E) (hx : ‖x‖=1) : ‖t • x‖=t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,hx,mul_one]
  have hA := norm_sub_le (a • u) (b • v)
  have hB := norm_add_le (a • u) ((1-b) • v)
  have hC := norm_add_le ((1-a) • u) (b • v)
  have hD := norm_sub_le ((1-a) • u) ((1-b) • v)
  rw [h₁,N _ ha.1.le _ hu,N _ hb.1.le _ hv] at hA
  rw [h₂,N _ ha.1.le _ hu,N _ (sub_nonneg.mpr hb.2.le) _ hv] at hB
  rw [h₃,N _ (sub_nonneg.mpr ha.2.le) _ hu,N _ hb.1.le _ hv] at hC
  rw [h₄,N _ (sub_nonneg.mpr ha.2.le) _ hu,N _ (sub_nonneg.mpr hb.2.le) _ hv] at hD
  exact balanced_diagonal_ratios hA hB hC hD


theorem equilateral_four_has_bisecting_diagonals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2)
    (A : Fin 4 → E) (unit : ∀ i j, i≠j → ‖A i-A j‖=1) :
    ∃ i j k l : Fin 4, i≠j ∧ k≠l ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧
      A i+A j=A k+A l := by
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,p,hp,hp'⟩ := radon_pair_of_equilateral_four hdim A unit
  have no (s t w : Fin 4) (ht : t≠s) (hw : w≠s) : A s ∉ segment ℝ (A t) (A w) := by
    intro H
    rw [←convexHull_pair] at H
    apply finite_equilateral_vertex_not_in_other_hull A unit s
    apply convexHull_mono _ H
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨t,ht,rfl⟩
    · exact ⟨w,hw,rfl⟩
  have pi : p≠A i := fun e => no i k l hik.symm hil.symm (e ▸ hp')
  have pj : p≠A j := fun e => no j k l hjk.symm hjl.symm (e ▸ hp')
  have pk : p≠A k := fun e => no k i j hik hjk (e ▸ hp)
  have pl : p≠A l := fun e => no l i j hil hjl (e ▸ hp)
  rw [segment_eq_image] at hp hp'
  obtain ⟨a,⟨ha₀,ha₁⟩,hap⟩ := hp
  obtain ⟨b,⟨hb₀,hb₁⟩,hbp⟩ := hp'
  have ha0 : 0<a := lt_of_le_of_ne ha₀ (fun e => by
    simp only [←e,sub_zero,one_smul,zero_smul,add_zero] at hap
    exact pi hap.symm)
  have ha1 : a<1 := lt_of_le_of_ne ha₁ (fun e => by
    simp only [e,sub_self,zero_smul,one_smul,zero_add] at hap
    exact pj hap.symm)
  have hb0 : 0<b := lt_of_le_of_ne hb₀ (fun e => by
    simp only [←e,sub_zero,one_smul,zero_smul,add_zero] at hbp
    exact pk hbp.symm)
  have hb1 : b<1 := lt_of_le_of_ne hb₁ (fun e => by
    simp only [e,sub_self,zero_smul,one_smul,zero_add] at hbp
    exact pl hbp.symm)
  let u := A i-A j
  let v := A k-A l
  have eI : a • u=A i-p := by rw [←hap]; dsimp [u]; simp only [smul_sub,sub_smul,one_smul]; abel
  have eJ : (1-a) • u=p-A j := by rw [←hap]; dsimp [u]; simp only [smul_sub,sub_smul,one_smul]; abel
  have eK : b • v=A k-p := by rw [←hbp]; dsimp [v]; simp only [smul_sub,sub_smul,one_smul]; abel
  have eL : (1-b) • v=p-A l := by rw [←hbp]; dsimp [v]; simp only [smul_sub,sub_smul,one_smul]; abel
  have h₁ : ‖a • u-b • v‖=1 := by rw [eI,eK,show (A i-p)-(A k-p)=A i-A k by abel,unit _ _ hik]
  have h₂ : ‖a • u+(1-b) • v‖=1 := by rw [eI,eL,show (A i-p)+(p-A l)=A i-A l by abel,unit _ _ hil]
  have h₃ : ‖(1-a) • u+b • v‖=1 := by rw [eJ,eK,show (p-A j)+(A k-p)=A k-A j by abel,unit _ _ hjk.symm]
  have h₄ : ‖(1-a) • u-(1-b) • v‖=1 := by rw [eJ,eL,show (p-A j)-(p-A l)=A l-A j by abel,unit _ _ hjl.symm]
  obtain ⟨ea,eb⟩ := equilateral_quad_from_crossing_diagonals u v ⟨ha0,ha1⟩ ⟨hb0,hb1⟩
    (unit _ _ hij) (unit _ _ hkl) h₁ h₂ h₃ h₄
  simp only [ea,show (1:ℝ)-1/2=1/2 by norm_num,←smul_add] at hap
  simp only [eb,show (1:ℝ)-1/2=1/2 by norm_num,←smul_add] at hbp
  refine ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,?_⟩
  have e := congrArg (fun z : E => (2:ℝ) • z) (hap.trans hbp.symm)
  simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using e

theorem abs_sum_diff_eq_twice_max (x y : ℝ) :
    |x+y|+|x-y|=2*max |x| |y| := by
  by_cases h₁ : 0≤x+y <;> by_cases h₂ : 0≤x-y
  · have hx : 0≤x := by linarith
    have H : |y|≤|x| := by rw [abs_of_nonneg hx]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂,max_eq_left H,abs_of_nonneg hx]; ring
  · have hy : 0≤y := by linarith
    have H : |x|≤|y| := by rw [abs_of_nonneg hy]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg h₁,abs_of_nonpos (le_of_not_ge h₂),max_eq_right H,abs_of_nonneg hy]; ring
  · have hy : y≤0 := by linarith
    have H : |x|≤|y| := by rw [abs_of_nonpos hy]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos (le_of_not_ge h₁),abs_of_nonneg h₂,max_eq_right H,abs_of_nonpos hy]; ring
  · have hx : x≤0 := by linarith
    have H : |y|≤|x| := by rw [abs_of_nonpos hx]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos (le_of_not_ge h₁),abs_of_nonpos (le_of_not_ge h₂),max_eq_left H,abs_of_nonpos hx]; ring

theorem square_coordinate_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : ‖u‖=1) (hp : ‖u+v‖≤1) (hm : ‖u-v‖≤1) (x y : ℝ) :
    |x|≤‖x • u+y • v‖ := by
  obtain ⟨f,hf,hs⟩ := exists_dual_vector'' ℝ u
  have H (z : E) : |f z|≤‖z‖ := by
    rw [←Real.norm_eq_abs]
    exact (f.le_opNorm z).trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hf (norm_nonneg z)))
  have eu : f u=1 := by rw [hs,hu]; norm_num
  have pv := (le_abs_self _).trans ((H (u+v)).trans hp)
  have mv := (le_abs_self _).trans ((H (u-v)).trans hm)
  rw [map_add,eu] at pv
  rw [map_sub,eu] at mv
  have ev : f v=0 := by linarith
  have R := H (x • u+y • v)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eu,ev,mul_one,mul_zero,add_zero] at R
  exact R

theorem equilateral_square_forces_sup_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) (hp : ‖u+v‖=1) (hm : ‖u-v‖=1)
    (x y : ℝ) : ‖x • u+y • v‖=max |x| |y| := by
  apply le_antisymm
  · have e : x • u+y • v=((x+y)/2) • (u+v)+((x-y)/2) • (u-v) := by
      rw [smul_add,smul_sub]
      module
    rw [e]
    calc
      _ ≤ ‖((x+y)/2) • (u+v)‖+‖((x-y)/2) • (u-v)‖ := norm_add_le _ _
      _ = max |x| |y| := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hp,hm,mul_one,mul_one,
          abs_div,abs_div,show |(2:ℝ)|=2 by norm_num,←add_div,abs_sum_diff_eq_twice_max]
        ring
  · apply max_le
    · exact square_coordinate_lower u v hu hp.le hm.le x y
    · rw [add_comm]
      apply square_coordinate_lower v u hv
      · rw [add_comm,hp]
      · rw [←norm_neg,neg_sub,hm]

theorem binary_corner_strict_nearer {x D : ℝ} (hD : 1/2<D)
    (h0 : |x|≤D) (h1 : |x-1|≤D) :
    ∃ s : Bool, |x-(if s then 1 else 0)|<D := by
  by_cases h : x≤1/2
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,ite_false,sub_zero]
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp h1).1],by linarith⟩
  · refine ⟨true,?_⟩
    simp only [ite_true]
    exact abs_lt.mpr ⟨by linarith,by linarith [(abs_le.mp h0).2]⟩

theorem no_equidistant_point_far_from_four_square_corners (x y D : ℝ) (hD : 1/2<D)
    (H : ∀ s t : Bool,
      max |x-(if s then 1 else 0)| |y-(if t then 1 else 0)|=D) : False := by
  have h0 := H false false
  have h1 := H true true
  simp only [Bool.false_eq_true,ite_false,sub_zero] at h0
  simp only [ite_true] at h1
  obtain ⟨s,hs⟩ := binary_corner_strict_nearer hD
    ((le_max_left _ _).trans_eq h0) ((le_max_left _ _).trans_eq h1)
  obtain ⟨t,ht⟩ := binary_corner_strict_nearer hD
    ((le_max_right _ _).trans_eq h0) ((le_max_right _ _).trans_eq h1)
  have h := max_lt hs ht
  rw [H s t] at h
  exact (lt_irrefl D) h

def squareCoordMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    (ℝ×ℝ) →ₗ[ℝ] E where
  toFun p := p.1 • u+p.2 • v
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' t x := by simp [Prod.smul_mk,smul_add,smul_smul,smul_eq_mul]

theorem square_spans_two_dimensional_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤2) {u v : E}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hp : ‖u+v‖=1) (hm : ‖u-v‖=1) :
    Function.Surjective (squareCoordMap u v) := by
  let L := squareCoordMap u v
  have Li : Function.Injective L := by
    intro x y e
    have h : L (x-y)=0 := by rw [map_sub,e,sub_self]
    have H := equilateral_square_forces_sup_norm u v hu hv hp hm (x.1-y.1) (x.2-y.2)
    change (x.1-y.1) • u+(x.2-y.2) • v=0 at h
    rw [h,norm_zero] at H
    have a := (le_max_left |x.1-y.1| |x.2-y.2|).trans_eq H.symm
    have b := (le_max_right |x.1-y.1| |x.2-y.2|).trans_eq H.symm
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm a (abs_nonneg _))))
      (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm b (abs_nonneg _))))
  have D : Module.finrank ℝ L.range=2 := by
    rw [LinearMap.finrank_range_of_inj Li,Module.finrank_prod]
    simp
  exact (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (D.trans
    (le_antisymm (D ▸ Submodule.finrank_le L.range) hdim))) : Function.Surjective L)

theorem planar_equilateral_four_excludes_coplanar_external_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤2)
    (A : Fin 4 → E) (unit : ∀ i j, i≠j → ‖A i-A j‖=1)
    (z : E) (D : ℝ) (hD : 1/2<D) (dist : ∀ i, ‖z-A i‖=D) : False := by
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,eq⟩ := equilateral_four_has_bisecting_diagonals hdim A unit
  let u := A k-A i
  let v := A l-A i
  have hu : ‖u‖=1 := unit k i hik.symm
  have hv : ‖v‖=1 := unit l i hil.symm
  have eplus : u+v=A j-A i := by
    calc
      _ = A k+A l-A i-A i := by dsimp [u,v]; abel
      _ = _ := by rw [←eq]; abel
  have eminus : u-v=A k-A l := by dsimp [u,v]; abel
  have hp : ‖u+v‖=1 := by rw [eplus,unit _ _ hij.symm]
  have hm : ‖u-v‖=1 := by rw [eminus,unit _ _ hkl]
  let L := squareCoordMap u v
  obtain ⟨⟨x,y⟩,hxy⟩ := square_spans_two_dimensional_space hdim hu hv hp hm (z-A i)
  have J (s t : Bool) : ∃ q, A q=A i+L ((if s then 1 else 0),(if t then 1 else 0)) := by
    cases s <;> cases t
    · exact ⟨i,by simp [L,squareCoordMap]⟩
    · refine ⟨l,?_⟩
      simp [L,squareCoordMap,v]
    · refine ⟨k,?_⟩
      simp [L,squareCoordMap,u]
    · refine ⟨j,?_⟩
      simp [L,squareCoordMap]
      rw [eplus]
      abel
  apply no_equidistant_point_far_from_four_square_corners x y D hD
  intro s t
  obtain ⟨q,H⟩ := J s t
  have e : z-A q=L ((x,y)-((if s then 1 else 0),(if t then 1 else 0))) := by
    rw [map_sub,hxy,H]
    abel
  have F := dist q
  rw [e] at F
  exact (equilateral_square_forces_sup_norm u v hu hv hp hm _ _).symm.trans F

theorem planar_four_with_arbitrary_short_distance_exclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤2)
    (A : Fin 4 → E) (r D : ℝ) (hr : 0<r) (hD : r/2<D)
    (unit : ∀ i j, i≠j → ‖A i-A j‖=r)
    (z : E) (dist : ∀ i, ‖z-A i‖=D) : False := by
  refine planar_equilateral_four_excludes_coplanar_external_point hdim (fun i => r⁻¹ • A i)
    ?_ (r⁻¹ • z) (r⁻¹*D) ?_ ?_
  · intro i j h
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),unit _ _ h,inv_mul_cancel₀ hr.ne']
  · have H := (lt_div_iff₀ hr).2 (by linarith : (1/2:ℝ)*r<D)
    simpa only [div_eq_mul_inv,mul_comm] using H
  · intro i
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist]

theorem planar_equilateral_with_external_same_distance_card
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤2) (P : I → E) (r D : ℝ)
    (hr : 0<r) (hD : r/2<D) (unit : ∀ i j, i≠j → ‖P i-P j‖=r)
    (z : E) (dist : ∀ i, ‖z-P i‖=D) : Fintype.card I≤3 := by
  classical
  by_contra! h
  let i : Fin 4 → I := (Fintype.equivFin I).symm ∘ Fin.castLE h
  have hi : Function.Injective i := (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective h)
  exact planar_four_with_arbitrary_short_distance_exclusion hdim (P ∘ i) r D hr hD
    (fun p q hp => unit _ _ (hi.ne hp)) z (fun j => dist (i j))

theorem planar_equilateral_card_le_four
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤2) (P : I → E) (r : ℝ) (hr : 0<r)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=r) : Fintype.card I≤4 := by
  classical
  by_contra! h
  let i : Fin 5 → I := (Fintype.equivFin I).symm ∘ Fin.castLE h
  have hi : Function.Injective i := (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective h)
  exact planar_four_with_arbitrary_short_distance_exclusion hdim (P ∘ i ∘ Fin.castSucc)
    r r hr (by linarith) (fun p q hp => unit _ _ (hi.ne ((fun e => hp (Fin.castSucc_injective _ e)))))
    (P (i (Fin.last 4))) (fun j => unit _ _ (hi.ne (by intro e; have H := congrArg Fin.val e; simp at H; omega)))

/-- Six points with at most three outside each occupied horizontal layer
are either all in one layer or consist of two layers of three. -/
theorem six_points_layer_dichotomy (h : Fin 6 → ℝ)
    (out : ∀ i, (Finset.univ.filter (fun j => h j≠h i)).card≤3) :
    (∀ j, h j=h 0) ∨
    ∃ i j, h i<h j ∧
      (Finset.univ.filter (fun k => h k=h i)).card=3 ∧
      (Finset.univ.filter (fun k => h k=h j)).card=3 ∧
      ∀ k, h k=h i ∨ h k=h j := by
  classical
  have atleast (i : Fin 6) : 3≤(Finset.univ.filter (fun j => h j=h i)).card := by
    have H := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6))) (fun j => h j=h i)
    have outi : (Finset.univ.filter (fun j => ¬h j=h i)).card≤3 := by
      convert out i using 2
    simp only [Finset.card_univ,Fintype.card_fin] at H
    omega
  by_cases all : ∀ j, h j=h 0
  · exact Or.inl all
  push Not at all
  obtain ⟨t,ht⟩ := all
  have close (i j : Fin 6) (hij : h i<h j) :
      ∃ a b, h a<h b ∧ (Finset.univ.filter (fun k => h k=h a)).card=3 ∧
        (Finset.univ.filter (fun k => h k=h b)).card=3 ∧
        ∀ k, h k=h a ∨ h k=h b := by
    let A := Finset.univ.filter (fun k => h k=h i)
    let B := Finset.univ.filter (fun k => h k=h j)
    have d : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro k u v
      have H₁ : h k=h i := (Finset.mem_filter.mp u).2
      have H₂ : h k=h j := (Finset.mem_filter.mp v).2
      exact hij.ne (H₁.symm.trans H₂)
    have cards := Finset.card_union_of_disjoint d
    have bound : (A∪B).card≤6 := by
      simpa using Finset.card_le_card (Finset.subset_univ (A∪B))
    have minA : 3≤A.card := atleast i
    have minB : 3≤B.card := atleast j
    have top : A∪B=Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by simp; omega)
    have cover (k : Fin 6) : h k=h i ∨ h k=h j := by
      have H : k∈A∪B := by rw [top]; exact Finset.mem_univ _
      simpa [A,B] using H
    exact ⟨i,j,hij,by change A.card=3; omega,by change B.card=3; omega,cover⟩
  right
  rcases lt_or_gt_of_ne ht with hh|hh
  · exact close t 0 hh
  · exact close 0 t hh

#print axioms six_points_layer_dichotomy

/-- Two distinct points cannot each see the same three upper-layer points
through just three possible difference vectors at a fixed height. -/
theorem repeated_three_vector_palette_impossible
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P R : Fin 3 → E) (inj : Function.Injective P)
    (a b : E) (hab : a≠b)
    (ha : ∀ i, ∃ k, P i-a=R k)
    (hb : ∀ i, ∃ k, P i-b=R k) : False := by
  classical
  have totals (c : E) (hc : ∀ i, ∃ k, P i-c=R k) :
      (∑ i, P i) - (3:ℝ) • c = ∑ i, R i := by
    choose g hg using hc
    have ginj : Function.Injective g := by
      intro i j H
      apply inj
      have eq := (hg i).trans ((congrArg R H).trans (hg j).symm)
      exact sub_left_inj.mp eq
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective g
      ⟨ginj,Finite.injective_iff_surjective.mp ginj⟩
    calc
      _ = ∑ i : Fin 3, (P i-c) := by simp [Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = ∑ i : Fin 3, R (e i) := Finset.sum_congr rfl (fun i _ => hg i)
      _ = _ := Equiv.sum_comp e R
  have Eq := (totals a ha).trans (totals b hb).symm
  have Eq' := sub_right_inj.mp Eq
  apply hab
  have Z : (3:ℝ) • (a-b)=0 := by rw [smul_sub,Eq',sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Z).resolve_left (by norm_num))

#print axioms repeated_three_vector_palette_impossible

/-- One line through a point of an equilateral set contains at most one other
point of that set. A palette of three lines can therefore meet at most three
other points in different layers. -/
theorem equilateral_outside_layer_card_le_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin 6 → E) (h : Fin 6 → ℝ) (R : Fin 3 → E)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=1)
    (rays : ∀ i j, h j≠h i → ∃ k : Fin 3, ∃ c : ℝ, P j-P i=c • R k)
    (i : Fin 6) : (Finset.univ.filter (fun j => h j≠h i)).card≤3 := by
  classical
  let S := Finset.univ.filter (fun j => h j≠h i)
  have membership (j : S) : h j.val≠h i := (Finset.mem_filter.mp j.property).2
  choose g c gh using fun j : S => rays i j (membership j)
  have ginj : Function.Injective g := by
    intro j k same
    apply Subtype.ext
    by_contra! neq
    have hji : j.val≠i := fun H => membership j (congrArg h H)
    have hki : k.val≠i := fun H => membership k (congrArg h H)
    have Hj := unit j i hji
    have Hk := unit k i hki
    rw [gh j, norm_smul, Real.norm_eq_abs] at Hj
    rw [gh k, ←same, norm_smul, Real.norm_eq_abs] at Hk
    have nonzero : ‖R (g j)‖≠0 := by intro H; simp [H] at Hj
    have eqabs : |c j|=|c k| := mul_right_cancel₀ nonzero (Hj.trans Hk.symm)
    have hd : P j-P k=(c j-c k) • R (g j) := by
      rw [sub_smul,←gh j,same,←gh k]
      abel
    rcases abs_eq_abs.mp eqabs with hEq|hOpp
    · have hu := unit j k neq
      rw [hd,hEq,sub_self,zero_smul,norm_zero] at hu
      norm_num at hu
    · have hu := unit j k neq
      rw [hd,hOpp] at hu
      have hc : -c k-c k=(-2:ℝ)*c k := by ring
      rw [hc,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hu
      rw [mul_assoc,Hk] at hu; norm_num at hu
  have H := Fintype.card_le_of_injective g ginj
  rw [Fintype.card_coe,Fintype.card_fin] at H
  convert H using 2

#print axioms equilateral_outside_layer_card_le_three

/-- The boundary-direction constraint (one horizontal plane and three
transverse lines) rules out six points, once the planar case is excluded. -/
theorem boundary_apex_six_impossible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin 6 → E) (L : E →ₗ[ℝ] ℝ) (R : Fin 3 → E)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=1)
    (rays : ∀ i j, L (P j)≠L (P i) → ∃ k : Fin 3, ∃ c : ℝ, P j-P i=c • R k)
    (nonplanar : ¬ ∀ j, L (P j)=L (P 0)) : False := by
  classical
  let h (i) := L (P i)
  have inj : Function.Injective P := by
    intro i j H
    by_contra! ne
    have hu := unit i j ne
    rw [H,sub_self,norm_zero] at hu
    norm_num at hu
  have out := equilateral_outside_layer_card_le_three P h R unit rays
  rcases six_points_layer_dichotomy h out with flat|⟨i,j,hij,hi,hj,_⟩
  · exact nonplanar flat
  let A := Finset.univ.filter (fun k => h k=h i)
  let B := Finset.univ.filter (fun k => h k=h j)
  let a : A ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; convert hi using 1)
  let b : B ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; convert hj using 1)
  let U (k : Fin 3) : E := P (b.symm k).val
  let V (k : Fin 3) : E := ((h j-h i)/L (R k)) • R k
  have Uinj : Function.Injective U := by
    intro k l Eq
    apply b.symm.injective
    exact Subtype.ext (inj Eq)
  have opposite (c : A) (k : Fin 3) : ∃ l, U k-P c.val=V l := by
    let d := b.symm k
    have hc : h c.val=h i := (Finset.mem_filter.mp c.property).2
    have hd : h d.val=h j := (Finset.mem_filter.mp d.property).2
    obtain ⟨l,t,H⟩ := rays c.val d.val (by change h d.val≠h c.val; rw [hc,hd]; exact hij.ne.symm)
    have scal := congrArg L H
    rw [map_sub,map_smul,smul_eq_mul] at scal
    change h d.val - h c.val = t * L (R l) at scal
    rw [hc,hd] at scal
    have nz : L (R l)≠0 := by
      intro Z
      rw [Z,mul_zero] at scal
      exact hij.ne.symm (sub_eq_zero.mp scal)
    exact ⟨l, H.trans (congrArg (fun s : ℝ => s • R l)
      ((div_eq_iff nz).mpr scal).symm)⟩
  apply repeated_three_vector_palette_impossible U V Uinj
    (P (a.symm 0).val) (P (a.symm 1).val) _ (opposite _) (opposite _)
  intro H
  exact (by decide : (0:Fin 3)≠1) (a.symm.injective (Subtype.ext (inj H)))

#print axioms boundary_apex_six_impossible

/-- An equilateral class with a planar kernel and three permissible off-plane
directions cannot contain six points. -/
theorem boundary_class_geometric_exclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Fin 6 → E) (L : E →ₗ[ℝ] ℝ) (R : Fin 3 → E)
    (rank : Module.finrank ℝ (LinearMap.ker L)≤2)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=1)
    (rays : ∀ i j, L (P j)≠L (P i) → ∃ k : Fin 3, ∃ c : ℝ, P j-P i=c • R k) :
    False := by
  apply boundary_apex_six_impossible P L R unit rays
  intro flat
  let X (i : Fin 6) : LinearMap.ker L := ⟨P i-P 0, by simp [LinearMap.mem_ker,map_sub,flat]⟩
  have U (i j : Fin 6) (h : i≠j) : ‖X i-X j‖=1 := by
    change ‖(P i-P 0)-(P j-P 0)‖=1
    convert unit i j h using 2 <;> abel
  have card := planar_equilateral_card_le_four rank X 1 (by norm_num) U
  simp at card

/-- Excludes the only remaining equality profile: three base classes, one of
size at most two, and two apex classes with the directional restriction at one. -/
theorem boundary_profile_total_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I] (P : I → E) (L : E →ₗ[ℝ] ℝ) (R : Fin 3 → E)
    (rank : Module.finrank ℝ (LinearMap.ker L)≤2)
    (unit : ∀ i j, i≠j → ‖P i-P j‖=1)
    (rays : ∀ i j, L (P j)≠L (P i) → ∃ k : Fin 3, ∃ c : ℝ, P j-P i=c • R k)
    (a b c d : ℕ) (ha : a≤2) (hb : b≤6) (hc : c≤6) (hd : d≤6) :
    a+b+c+d+Fintype.card I≤25 := by
  have H : Fintype.card I<6 := by
    by_contra! big
    let e : Fin 6 → I := (Fintype.equivFin I).symm ∘ Fin.castLE big
    have einj : Function.Injective e :=
      (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective big)
    exact boundary_class_geometric_exclusion (P ∘ e) L R rank
      (fun i j h => unit _ _ (einj.ne h)) (fun i j h => rays _ _ h)
  omega

#print axioms boundary_profile_total_le_twenty_five

/-- Assemble the geometric direction dichotomy with the exceptional
five-class count, singling out base 0 as the saturated weight. -/
theorem exceptional_bipyramid_profile_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I]
    (X : I → E) (P : Fin 3 → E) (e : E) (L : E →ₗ[ℝ] ℝ)
    (rank : Module.finrank ℝ (LinearMap.ker L)≤2)
    (planes : L (P 1-e)=0 ∧ L (P 2-e)=0)
    (unit : ∀ i j, i≠j → ‖X i-X j‖=1)
    (direction : ∀ i j, i≠j → L (X j-X i)=0 ∨
      (∃ k : Fin 3, ∃ t : ℝ, X j-X i=t • (P k-e)) ∨
      (∃ k l : Fin 3, ∃ t : ℝ, X j-X i=t • (P k-P l)))
    (a b c d : ℕ) (ha : a≤2) (hb : b≤6) (hc : c≤6) (hd : d≤6) :
    a+b+c+d+Fintype.card I≤25 := by
  let R : Fin 3 → E := ![P 0-e,P 0-P 1,P 0-P 2]
  apply boundary_profile_total_le_twenty_five X L R rank unit _ a b c d ha hb hc hd
  intro i j off
  have nz : L (X j-X i)≠0 := by rw [map_sub]; exact sub_ne_zero.mpr off
  have hL : L (P 1)=L (P 2) := by
    obtain ⟨h1,h2⟩ := planes
    rw [map_sub] at h1 h2
    linarith
  rcases direction i j (fun H => off (congrArg (fun t => L (X t)) H.symm)) with z|⟨k,t,H⟩|⟨k,l,t,H⟩
  · exact False.elim (nz z)
  · fin_cases k
    · exact ⟨0,t,by simpa [R] using H⟩
    · exact False.elim (nz (by change X j-X i=t • (P 1-e) at H; rw [H,map_smul,planes.1,smul_zero]))
    · exact False.elim (nz (by change X j-X i=t • (P 2-e) at H; rw [H,map_smul,planes.2,smul_zero]))
  · fin_cases k <;> fin_cases l
    · exact False.elim (nz (by rw [H,sub_self,smul_zero,map_zero]))
    · exact ⟨1,t,by simpa [R] using H⟩
    · exact ⟨2,t,by simpa [R] using H⟩
    · exact ⟨1,-t,by change X j-X i=t • (P 1-P 0) at H; simp [R]; rw [H]; module⟩
    · exact False.elim (nz (by rw [H,sub_self,smul_zero,map_zero]))
    · exact False.elim (nz (by change X j-X i=t • (P 1-P 2) at H; rw [H,map_smul,map_sub,hL,sub_self,smul_zero]))
    · exact ⟨2,-t,by change X j-X i=t • (P 2-P 0) at H; simp [R]; rw [H]; module⟩
    · exact False.elim (nz (by change X j-X i=t • (P 2-P 1) at H; rw [H,map_smul,map_sub,hL,sub_self,smul_zero]))
    · exact False.elim (nz (by rw [H,sub_self,smul_zero,map_zero]))

#print axioms exceptional_bipyramid_profile_le_twenty_five
/-- A saturated barycentric coefficient forces support equality on the four
face corners when the apex heights differ, and at least the upper two
corners when the heights are equal. -/
theorem saturated_bipyramid_face
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c e : E) (α μ ν : ℝ) (ha : 0<α) (ha' : α≤1/2)
    (hm : 0<μ) (hn : 0<ν) (mass : α+μ+ν=1)
    (bary : α • a+μ • b+ν • c=α • e)
    (f : E →ₗ[ℝ] ℝ) (fa : f a=1)
    (ab : f (a-b)≤1) (ac : f (a-c)≤1)
    (eb : f (e-b)≤1) (ec : f (e-c)≤1) :
    f (e-b)=1 ∧ f (e-c)=1 ∧ (α<1/2 → f (a-b)=1 ∧ f (a-c)=1) := by
  have L := congrArg f bary
  simp only [map_add,map_smul,smul_eq_mul,fa,mul_one] at L
  have ca : 0≤1-2*α := by linarith
  have H :
      (1-2*α)*(μ*(1-f (a-b))+ν*(1-f (a-c))) +
      α*(μ*(1-f (e-b))+ν*(1-f (e-c))) = 0 := by
    simp only [map_sub,fa]
    linear_combination (1-α)*L + α*(1-f e)*mass
  have p := mul_nonneg hm.le (sub_nonneg.mpr ab)
  have q := mul_nonneg hn.le (sub_nonneg.mpr ac)
  have r := mul_nonneg hm.le (sub_nonneg.mpr eb)
  have s := mul_nonneg hn.le (sub_nonneg.mpr ec)
  have h₁ := mul_nonneg ca (add_nonneg p q)
  have h₂ := mul_nonneg ha.le (add_nonneg r s)
  have h₃ : α*(μ*(1-f (e-b))+ν*(1-f (e-c)))=0 := by linarith
  have he := (mul_eq_zero.mp h₃).resolve_left ha.ne'
  have A : μ*(1-f (e-b))=0 := by linarith
  have B : ν*(1-f (e-c))=0 := by linarith
  refine ⟨by have Z := (mul_eq_zero.mp A).resolve_left hm.ne'; linarith,
    by have Z := (mul_eq_zero.mp B).resolve_left hn.ne'; linarith,?_⟩
  intro strict
  have hc : 0<1-2*α := by linarith
  have h₄ : (1-2*α)*(μ*(1-f (a-b))+ν*(1-f (a-c)))=0 := by linarith
  have he' := (mul_eq_zero.mp h₄).resolve_left hc.ne'
  have C : μ*(1-f (a-b))=0 := by linarith
  have D : ν*(1-f (a-c))=0 := by linarith
  exact ⟨by have Z := (mul_eq_zero.mp C).resolve_left hm.ne'; linarith,
    by have Z := (mul_eq_zero.mp D).resolve_left hn.ne'; linarith⟩

#print axioms saturated_bipyramid_face

/-- The five-class saturation branch needs no exceptional size case split:
the near side loses exposedness and the far side loses the sixth point. -/
theorem saturated_bipyramid_total_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I]
    (X : I → E) (P : Fin 3 → E) (e : E) (L : E →ₗ[ℝ] ℝ)
    (rank : Module.finrank ℝ (LinearMap.ker L)≤2)
    (planes : L (P 1)=0 ∧ L (P 2)=0)
    (unit : ∀ i j, i≠j → ‖X i-X j‖=1)
    (direction : ∀ i j, i≠j → L (X j-X i)=0 ∨
      (∃ k : Fin 3, ∃ t : ℝ, X j-X i=t • P k) ∨
      (∃ k l : Fin 3, ∃ t : ℝ, X j-X i=t • (P k-P l)))
    (α μ ν : ℝ) (hp : 0<α) (hh : α≤1/2)
    (hm : 0<μ) (hn : 0<ν) (mass : α+μ+ν=1)
    (bary : α • P 0+μ • P 1+ν • P 2=α • e)
    (distinct : P 1≠P 2)
    (a b c d : ℕ) (ha : a≤6) (hb : b≤6) (hc : c≤6) (hd : d≤6)
    (expose : (5≤a ∧ 3≤d ∨ 3≤a ∧ 5≤d) →
      ∃ f : E →ₗ[ℝ] ℝ, f (P 0)=1 ∧ f (P 0-P 1)≤1 ∧ f (P 0-P 2)≤1 ∧
        f (e-P 1)≤1 ∧ f (e-P 2)≤1 ∧
        (e-P 1≠P 0 → f (e-P 1)<1) ∧ (e-P 2≠P 0 → f (e-P 2)<1)) :
    a+b+c+d+Fintype.card I≤25 := by
  have bounds : Fintype.card I≤5 := by
    let P' (i) := P i-e
    have side (i) : P' i-(-e)=P i := by dsimp [P']; abel
    have base (i j) : P' i-P' j=P i-P j := by dsimp [P']; abel
    have dir (i j) (h : i≠j) : L (X j-X i)=0 ∨
        (∃ k : Fin 3, ∃ t : ℝ, X j-X i=t • (P' k-(-e))) ∨
        (∃ k l : Fin 3, ∃ t : ℝ, X j-X i=t • (P' k-P' l)) := by
      simpa only [side,base] using direction i j h
    have H := exceptional_bipyramid_profile_le_twenty_five X P' (-e) L rank
      (by simpa only [side] using planes) unit dir
      2 6 6 6 (by decide) (by decide) (by decide) (by decide)
    omega
  have bad : ¬ (5≤a ∧ 3≤d ∨ 3≤a ∧ 5≤d) := by
    intro H
    obtain ⟨f,fa,fab,fac,feb,fec,fsb,fsc⟩ := expose H
    obtain ⟨B,C,_⟩ := saturated_bipyramid_face (P 0) (P 1) (P 2) e α μ ν
      hp hh hm hn mass bary f fa fab fac feb fec
    by_cases eq : e-P 1=P 0
    · have ne : e-P 2≠P 0 := by
        intro Q
        exact distinct (sub_right_inj.mp (eq.trans Q.symm))
      exact (fsc ne).ne C
    · exact (fsb eq).ne B
  omega

#print axioms saturated_bipyramid_total_le_twenty_five

def MarkedBipyramidCertificate
    {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Fin 3 → E) (e v : E) : Prop :=
    (∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ ∀ j, g (P j)≤1) ∧
    (∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f v=0 ∧ f e≤1 ∧
      ∀ j, f (P i-P j)≤1)

theorem bipyramid_far_barycentric_translation
    {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Fin 3 → E) (e : E)
    (w : Fin 3 → ℝ) (α : ℝ) (mass : ∑ i, w i=1)
    (bary : ∑ i, w i • P i=α • e) :
    ∑ i, w i • (P i-e)=(1-α) • (-e) := by
  simp_rw [smul_sub]
  rw [sum_sub_distrib,←Finset.sum_smul,mass,bary]
  module

/-- Complete count for the unique-saturation normalized branch.
The far-apex supports use coordinates translated by the long apex edge. -/
theorem unique_saturation_bipyramid_le_twenty_five
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 3 → E) (e : E)
    (ind : LinearIndependent ℝ P)
    (w : Fin 3 → ℝ) (α : ℝ) (ha : 0<α) (hHalf : α≤1/2)
    (hw : ∀ i, 0<w i) (mass : ∑ i, w i=1)
    (bound : ∀ i, w i≤α) (sat : w 0=α) (only : ∀ i, w i=α → i=0)
    (bary : ∑ i, w i • P i=α • e)
    (X : I → E) (unit : ∀ i j, i≠j → ‖X i-X j‖=1)
    (cert : ∀ i j, i≠j → MarkedBipyramidCertificate (fun k => P k-e) (-e) (X i-X j))
    (a b c d : ℕ) (aa : a≤6) (bb : b≤6) (cc : c≤6) (dd : d≤6)
    (expose : (5≤a ∧ 3≤d ∨ 3≤a ∧ 5≤d) →
      ∃ f : E →ₗ[ℝ] ℝ, f (P 0)=1 ∧ f (P 0-P 1)≤1 ∧ f (P 0-P 2)≤1 ∧
        f (e-P 1)≤1 ∧ f (e-P 2)≤1 ∧
        (e-P 1≠P 0 → f (e-P 1)<1) ∧ (e-P 2≠P 0 → f (e-P 2)<1)) :
    a+b+c+d+Fintype.card I≤25 := by
  let B : Module.Basis (Fin 3) ℝ E := Module.Basis.mk ind
    (ind.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
  have BP (i : Fin 3) : B i=P i := Module.Basis.mk_apply _ _ _
  let L : E →ₗ[ℝ] ℝ := (LinearMap.proj 0) ∘ₗ B.equivFun.toLinearMap
  have eval (i : Fin 3) : L (P i)=if i=0 then 1 else 0 := by
    change B.equivFun (P i) 0=_
    rw [←BP,Module.Basis.equivFun_self]
  have LS : Function.Surjective L := by
    intro t
    refine ⟨t • P 0,?_⟩
    simp [eval,smul_eq_mul]
  have rank : Module.finrank ℝ L.ker≤2 := by
    have R : Module.finrank ℝ L.range=1 := by
      rw [LinearMap.range_eq_top.mpr LS,finrank_top,Module.finrank_self]
    have H := L.finrank_range_add_finrank_ker
    omega
  let P' (i : Fin 3) := P i-e
  have step (i : Fin 3) : P' i-(-e)=P i := by dsimp [P']; abel
  have direction (i j : I) (ne : i≠j) : L (X j-X i)=0 ∨
      (∃ k : Fin 3, ∃ t : ℝ, X j-X i=t • P k) ∨
      (∃ k l : Fin 3, ∃ t : ℝ, X j-X i=t • (P k-P l)) := by
    let v := X j-X i
    have nz : v≠0 := by
      intro H
      have J := unit j i ne.symm
      change X j-X i=0 at H
      rw [H,norm_zero] at J
      norm_num at J
    have diff (k : Fin 3) : P' k≠-e := by
      intro H
      exact ind.ne_zero k ((step k).symm.trans (sub_eq_zero.mpr H))
    have paral (k l : Fin 3) (h : k≠l) (t : ℝ) :
        P' l-(-e)≠t • (P' k-(-e)) := by
      rw [step,step]
      exact independent_rays_not_parallel P ind k l h t
    have wb (k : Fin 3) : w k≤1-(1-α) := by linarith [bound k]
    obtain ⟨ax,su⟩ := cert j i ne.symm
    rcases bipyramid_direction_alternative_without_coordinates dim P' (-e) v nz w
      (1-α) (by linarith) hw mass wb (bipyramid_far_barycentric_translation P e w α mass bary)
      diff paral ax su with ⟨k,t,H⟩|⟨k,l,m,_,km,lm,Z,A,D,H⟩
    · right; left; exact ⟨k,t,by simpa only [step] using H⟩
    · left
      have m0 : m=0 := only m (by linarith)
      have k0 : k≠0 := by rwa [m0] at km
      have l0 : l≠0 := by rwa [m0] at lm
      change L v=0
      rw [H,step,step,map_add,map_smul,map_smul,eval,eval,
        if_neg k0,if_neg l0,smul_zero,smul_zero,add_zero]
  have plane : L (P 1)=0 ∧ L (P 2)=0 := by simp [eval]
  have mass' : α+w 1+w 2=1 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,sat] at mass
    rw [add_assoc]; exact mass
  have bary' : α • P 0+w 1 • P 1+w 2 • P 2=α • e := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,sat] at bary
    rw [add_assoc]; exact bary
  have distinct : P 1≠P 2 := ind.injective.ne (by decide : (1:Fin 3)≠2)
  exact saturated_bipyramid_total_le_twenty_five X P e L rank plane unit direction
    α (w 1) (w 2) ha hHalf (hw 1) (hw 2) mass' bary' distinct a b c d aa bb cc dd expose

#print axioms unique_saturation_bipyramid_le_twenty_five
/-- Two saturated base weights cannot occur when the near apex has a
nonzero short direction. The two saturated supports kill its first two
coordinates; the remaining incident support kills the third. -/
theorem double_saturation_forces_short_direction_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c e v : E) (α ν : ℝ) (hp : 0<α) (hs : α<1/2)
    (hn : 0<ν) (mass : α+α+ν=1)
    (bary : α • a+α • b+ν • c=α • e)
    (x y z : ℝ) (coords : v=x • a+y • b+z • c)
    (fa fb fc : E →ₗ[ℝ] ℝ)
    (faa : fa a=1) (fab : fa (a-b)≤1) (fac : fa (a-c)≤1)
    (faeb : fa (e-b)≤1) (faec : fa (e-c)≤1)
    (fbb : fb b=1) (fba : fb (b-a)≤1) (fbc : fb (b-c)≤1)
    (fbea : fb (e-a)≤1) (fbec : fb (e-c)≤1)
    (fcc : fc c=1) (av : fa v=0) (bv : fb v=0) (cv : fc v=0) :
    v=0 := by
  have ⟨_,_,A⟩ := saturated_bipyramid_face a b c e α α ν hp hs.le hp hn mass bary fa faa fab fac faeb faec
  have bary' : α • b+α • a+ν • c=α • e := by simpa only [add_comm (α • b) (α • a)] using bary
  have ⟨_,_,B⟩ := saturated_bipyramid_face b a c e α α ν hp hs.le hp hn mass bary' fb fbb fba fbc fbea fbec
  have ⟨ab,ac⟩ := A hs
  have ⟨ba,bc⟩ := B hs
  rw [map_sub,faa] at ab ac
  rw [map_sub,fbb] at ba bc
  have ab0 : fa b=0 := by linarith
  have ac0 : fa c=0 := by linarith
  have ba0 : fb a=0 := by linarith
  have bc0 : fb c=0 := by linarith
  have xx : x=0 := by
    rw [coords,map_add,map_add,map_smul,map_smul,map_smul,faa,ab0,ac0] at av
    simpa [smul_eq_mul] using av
  have yy : y=0 := by
    rw [coords,map_add,map_add,map_smul,map_smul,map_smul,ba0,fbb,bc0] at bv
    simpa [smul_eq_mul] using bv
  have zz : z=0 := by
    rw [coords,xx,yy,zero_smul,zero_smul,zero_add,zero_add,map_smul,fcc] at cv
    simpa [smul_eq_mul] using cv
  simp [coords,xx,yy,zz]

#print axioms double_saturation_forces_short_direction_zero

def StrongMarkedBipyramidCertificate
    {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Fin 3 → E) (e v : E) : Prop :=
    (∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g v=0 ∧ ∀ j, g (P j)≤1) ∧
    (∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f v=0 ∧ f e≤1 ∧
      (∀ j, f (P i-P j)≤1) ∧ ∀ j, f (e-P j)≤1)

theorem StrongMarkedBipyramidCertificate.marked
    {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Fin 3 → E} {e v : E}
    (H : StrongMarkedBipyramidCertificate P e v) :
    MarkedBipyramidCertificate P e v := by
  refine ⟨H.1,?_⟩
  intro i
  obtain ⟨f,fi,fv,fe,F,_⟩ := H.2 i
  exact ⟨f,fi,fv,fe,F⟩

/-- Count all five normalized bipyramid classes: strict, unique saturation,
or repeated saturation. No profile of class sizes is assumed. -/
theorem normalized_five_bipyramid_classes_le_twenty_five
    {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 3 → E) (e : E)
    (ind : LinearIndependent ℝ P)
    (ind' : LinearIndependent ℝ (fun j => P j-e))
    (w : Fin 3 → ℝ) (α : ℝ) (ha : 0<α) (hHalf : α≤1/2)
    (hw : ∀ i, 0<w i) (mass : ∑ i, w i=1)
    (bound : ∀ i, w i≤α) (order₁ : w 1≤w 0) (order₂ : w 2≤w 1)
    (bary : ∑ i, w i • P i=α • e)
    (X : I → E) (Y : J → E)
    (Xu : ∀ i j, i≠j → ‖X i-X j‖=1) (Yu : ∀ i j, i≠j → ‖Y i-Y j‖=1)
    (Xc : ∀ i j, i≠j → StrongMarkedBipyramidCertificate P e (X i-X j))
    (Yc : ∀ i j, i≠j → MarkedBipyramidCertificate (fun k => P k-e) (-e) (Y i-Y j))
    (a b c : ℕ) (ac : a≤6) (bc : b≤6) (cc : c≤6)
    (xc : Fintype.card I≤6) (yc : Fintype.card J≤6)
    (expose : (5≤a ∧ 3≤Fintype.card I ∨ 3≤a ∧ 5≤Fintype.card I) →
      ∃ f : E →ₗ[ℝ] ℝ, f (P 0)=1 ∧ f (P 0-P 1)≤1 ∧ f (P 0-P 2)≤1 ∧
        f (e-P 1)≤1 ∧ f (e-P 2)≤1 ∧
        (e-P 1≠P 0 → f (e-P 1)<1) ∧ (e-P 2≠P 0 → f (e-P 2)<1)) :
    a+b+c+Fintype.card I+Fintype.card J≤25 := by
  by_cases strict : w 0<α
  · have strictAll (i : Fin 3) : w i<α := by
      fin_cases i
      · exact strict
      · exact order₁.trans_lt strict
      · exact order₂.trans_lt (order₁.trans_lt strict)
    have bn (i : Fin 3) : w i<1-α := by linarith [strictAll i]
    have xn := strict_bipyramid_apex_class_card_le_two dim P e ind' w α ha hw mass bn bary X Xu
      (fun i j H => (Xc i j H).marked)
    let P' (i : Fin 3) := P i-e
    have st (j : Fin 3) : P' j-(-e)=P j := by dsimp [P']; abel
    have IN : LinearIndependent ℝ (fun j => P' j-(-e)) := by simpa only [st] using ind
    have bf (i : Fin 3) : w i<1-(1-α) := by linarith [strictAll i]
    have yn := strict_bipyramid_apex_class_card_le_two dim P' (-e) IN w (1-α)
      (by linarith) hw mass bf (bipyramid_far_barycentric_translation P e w α mass bary) Y Yu Yc
    omega
  have sat : w 0=α := (bound 0).antisymm (not_lt.mp strict)
  by_cases unique : w 1<α
  · have only (i : Fin 3) (eq : w i=α) : i=0 := by
      fin_cases i
      · rfl
      · exact False.elim (unique.ne eq)
      · have K : w 2<α := lt_of_le_of_lt order₂ unique
        exact False.elim (K.ne eq)
    exact unique_saturation_bipyramid_le_twenty_five dim P e ind w α ha hHalf hw mass
      bound sat only bary Y Yu Yc a b c (Fintype.card I) ac bc cc xc expose
  have sat₂ : w 1=α := (bound 1).antisymm (not_lt.mp unique)
  have mass' : α+α+w 2=1 := by
    have D := mass
    rw [Fin.sum_univ_three,sat,sat₂] at D
    linarith
  have bary' : α • P 0+α • P 1+w 2 • P 2=α • e := by
    simpa [Fin.sum_univ_three,sat,sat₂,add_assoc] using bary
  have less : α<1/2 := by linarith [hw 2]
  have small : Fintype.card I≤1 := by
    by_contra! big
    let s : Fin 2 → I := (Fintype.equivFin I).symm ∘ Fin.castLE big
    have inj : Function.Injective s :=
      (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective big)
    have ne : s 0≠s 1 := inj.ne (by decide)
    let v := X (s 0)-X (s 1)
    let B : Module.Basis (Fin 3) ℝ E := Module.Basis.mk ind
      (ind.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
    have PB (i : Fin 3) : B i=P i := Module.Basis.mk_apply _ _ _
    have coord : v=B.repr v 0 • P 0+B.repr v 1 • P 1+B.repr v 2 • P 2 := by
      simpa [Fin.sum_univ_three,PB,add_assoc] using (B.sum_repr v).symm
    have all := (Xc (s 0) (s 1) ne).2
    obtain ⟨f,ff,fv,_,Fa,Fe⟩ := all 0
    obtain ⟨g,gg,gv,_,Ga,Ge⟩ := all 1
    obtain ⟨k,kk,kv,_,_,_⟩ := all 2
    have Z := double_saturation_forces_short_direction_zero (P 0) (P 1) (P 2) e v
      α (w 2) ha less (hw 2) mass' bary' _ _ _ coord f g k
      ff (Fa 1) (Fa 2) (Fe 1) (Fe 2) gg (Ga 0) (Ga 2) (Ge 0) (Ge 2) kk fv gv kv
    have H := Xu (s 0) (s 1) ne
    change ‖v‖=1 at H
    rw [Z,norm_zero] at H
    norm_num at H
  omega

#print axioms normalized_five_bipyramid_classes_le_twenty_five
theorem equilateral_triple_not_collinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) (ab : ‖b-a‖=1) (ac : ‖c-a‖=1) (bc : ‖c-b‖=1) (t : ℝ) :
    c-a≠t • (b-a) := by
  intro H
  rw [H,norm_smul,Real.norm_eq_abs,ab,mul_one] at ac
  have K : c-b=(t-1) • (b-a) := by
    calc
      c-b = (c-a)-(b-a) := by abel
      _ = (t-1) • (b-a) := by rw [H]; module
  rw [K,norm_smul,Real.norm_eq_abs,ab,mul_one] at bc
  rcases (abs_eq (show (0:ℝ)≤1 by norm_num)).mp ac with h|h <;> norm_num [h] at bc

def shortOffsetSpan
    {I E : Type*} [AddCommGroup E] [Module ℝ E] (X : I → E) (a : E) : Submodule ℝ E :=
    Submodule.span ℝ ((fun x => x-a) '' Set.range X)

theorem five_class_points_span_ambient
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (X : I → E) (a : E)
    (u : ∀ i j, i≠j → ‖X i-X j‖=1) (big : 5≤Fintype.card I) :
    shortOffsetSpan X a=⊤ := by
  let W := shortOffsetSpan X a
  have mem (i : I) : X i-a∈W := Submodule.subset_span ⟨X i,⟨i,rfl⟩,rfl⟩
  let Y (i : I) : W := ⟨X i-a,mem i⟩
  have Yu (i j : I) (ne : i≠j) : ‖Y i-Y j‖=1 := by
    change ‖(X i-a)-(X j-a)‖=1
    convert u i j ne using 2 <;> abel
  have d : ¬ Module.finrank ℝ W≤2 := by
    intro h
    have small := planar_equilateral_card_le_four h Y 1 (by norm_num) Yu
    omega
  apply Submodule.eq_top_of_finrank_eq
  have H := Submodule.finrank_mono (le_top : W≤⊤)
  rw [finrank_top,dim] at H
  rw [dim]
  change Module.finrank ℝ W=3
  omega

theorem three_class_points_span_at_least_plane
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (X : I → E) (a : E)
    (unit : ∀ i j, i≠j → ‖X i-X j‖=1) (big : 3≤Fintype.card I) :
    2≤Module.finrank ℝ (shortOffsetSpan X a) := by
  let W := shortOffsetSpan X a
  let s : Fin 3 → I := (Fintype.equivFin I).symm ∘ Fin.castLE big
  have si : Function.Injective s :=
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective big)
  have mem (i : I) : X i-a∈W := Submodule.subset_span ⟨X i,⟨i,rfl⟩,rfl⟩
  have pair (i j : I) : X i-X j∈W := by
    convert W.sub_mem (mem i) (mem j) using 1 <;> abel
  let V : Fin 2 → W := ![⟨X (s 2)-X (s 0),pair _ _⟩,⟨X (s 1)-X (s 0),pair _ _⟩]
  have ind : LinearIndependent ℝ V := by
    rw [linearIndependent_fin2]
    constructor
    · intro H
      have z : X (s 1)-X (s 0)=0 := congrArg Subtype.val H
      have H1 := unit (s 1) (s 0) (si.ne (by decide))
      rw [z,norm_zero] at H1
      norm_num at H1
    · intro t H
      have eq : t • (X (s 1)-X (s 0))=X (s 2)-X (s 0) := congrArg Subtype.val H
      exact equilateral_triple_not_collinear _ _ _
        (unit (s 1) (s 0) (si.ne (by decide))) (unit (s 2) (s 0) (si.ne (by decide)))
        (unit (s 2) (s 1) (si.ne (by decide))) t eq.symm
  have H := ind.fintype_card_le_finrank
  simpa [W] using H

#print axioms five_class_points_span_ambient
#print axioms three_class_points_span_at_least_plane


theorem rectangle_common_slope
    {a b p q l m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hla : 0 ≤ p + l*a) (hlb : q + l*b ≤ 0)
    (hma : p + m*a ≤ 0) (hmb : 0 ≤ q + m*b) :
    l = m ∧ p + l*a = 0 ∧ q + l*b = 0 := by
  have hmle : m ≤ l := by
    by_contra! h
    have hx : 0 < (m-l)*a := mul_pos (sub_pos.mpr h) ha
    nlinarith
  have hlle : l ≤ m := by
    by_contra! h
    have hx : 0 < (l-m)*b := mul_pos (sub_pos.mpr h) hb
    nlinarith
  have he : l = m := le_antisymm hlle hmle
  subst m
  exact ⟨rfl, le_antisymm hma hla, le_antisymm hlb hmb⟩

theorem common_slope_forces_zero
    {w q s l m : ℝ} (hlo : 0 ≤ w) (hhi : w ≤ s)
    (hl : q+l*w ≤ 0)
    (hmlo : 0 ≤ q+m*w)
    (hmhi : m*s-l*s ≤ q+m*w) :
    q+l*w = 0 := by
  apply le_antisymm hl
  rcases le_total m l with h | h
  · have hx := mul_nonneg (sub_nonneg.mpr h) hlo
    nlinarith
  · have hx := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi)
    nlinarith

theorem dual_segment_four_corners
    {a b p q l m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hla : 0 ≤ p + l*a) (hlb : q + l*b ≤ 0)
    (hma : p + m*a ≤ 0) (hmb : 0 ≤ q + m*b)
    {w z n : ℝ} (hw0 : 0 ≤ w) (hws : w ≤ a+b)
    (hzl : z+l*w ≤ 0)
    (hz0 : 0 ≤ z+n*w)
    (hzs : p+q+n*(a+b) ≤ z+n*w) :
    z+l*w = 0 := by
  obtain ⟨_, hp, hq⟩ := rectangle_common_slope ha hb hla hlb hma hmb
  apply common_slope_forces_zero hw0 hws hzl hz0
  nlinarith only [hp, hq, hzs]


theorem vector_support_common_kernel
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E →ₗ[ℝ] ℝ) (U : Set E) (a b : E)
    (h0 : 0 ∈ U) (hA : a ∈ U) (hB : b ∈ U) (hAB : a+b ∈ U)
    (ha : 0 < q a) (hb : 0 < q b)
    (hrange : ∀ w ∈ U, 0 ≤ q w ∧ q w ≤ q a + q b)
    (hs : ∀ u ∈ U, ∃ l : ℝ, ∀ v ∈ U,
      p (v-u) + l * q (v-u) ≤ 0) :
    ∃ l : ℝ, ∀ w ∈ U, p w + l * q w = 0 := by
  obtain ⟨l, hl⟩ := hs a hA
  obtain ⟨m, hm⟩ := hs b hB
  have hla : 0 ≤ p a + l*q a := by
    have h := hl 0 h0
    simp only [zero_sub, map_neg] at h
    linarith
  have hlb : p b + l*q b ≤ 0 := by
    simpa only [add_sub_cancel_left] using hl (a+b) hAB
  have hma : p a + m*q a ≤ 0 := by
    simpa only [add_sub_cancel_right] using hm (a+b) hAB
  have hmb : 0 ≤ p b + m*q b := by
    have h := hm 0 h0
    simp only [zero_sub, map_neg] at h
    linarith
  obtain ⟨_, hp, hq⟩ := rectangle_common_slope ha hb hla hlb hma hmb
  refine ⟨l, fun w hw => ?_⟩
  obtain ⟨n, hn⟩ := hs w hw
  have hwl : p w + l*q w ≤ 0 := by
    have h := hl w hw
    simp only [map_sub] at h
    linarith
  have hwn0 : 0 ≤ p w + n*q w := by
    have h := hn 0 h0
    simp only [zero_sub, map_neg] at h
    linarith
  have hwn1 : p a + p b + n*(q a+q b) ≤ p w+n*q w := by
    have h := hn (a+b) hAB
    simp only [map_sub, map_add] at h
    linarith
  exact dual_segment_four_corners ha hb hla hlb hma hmb
    (hrange w hw).1 (hrange w hw).2 hwl hwn0 hwn1


theorem cross_support_forces_common_kernel
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E →ₗ[ℝ] ℝ) (A B : Set E)
    {a0 a1 b0 b1 : E}
    (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (hb0 : b0 ∈ B) (hb1 : b1 ∈ B)
    (ha : q a0 < q a1) (hb : q b0 < q b1)
    (haR : ∀ x ∈ A, q a0 ≤ q x ∧ q x ≤ q a1)
    (hbR : ∀ y ∈ B, q b0 ≤ q y ∧ q y ≤ q b1)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∃ l : ℝ,
      ∀ x' ∈ A, ∀ y' ∈ B, p ((x'-y')-(x-y)) + l*q ((x'-y')-(x-y)) ≤ 0) :
    ∃ l : ℝ, (∀ x ∈ A, p (x-a0) + l*q (x-a0) = 0) ∧
      (∀ y ∈ B, p (y-b1) + l*q (y-b1) = 0) := by
  let U : Set E := {w | ∃ x ∈ A, ∃ y ∈ B, w = (x-y)-(a0-b1)}
  have h0 : 0 ∈ U := ⟨a0, ha0, b1, hb1, by abel⟩
  have hA : a1-a0 ∈ U := ⟨a1, ha1, b1, hb1, by abel⟩
  have hB : b1-b0 ∈ U := ⟨a0, ha0, b0, hb0, by abel⟩
  have hAB : (a1-a0)+(b1-b0) ∈ U := ⟨a1, ha1, b0, hb0, by abel⟩
  have hqa : 0 < q (a1-a0) := by simpa only [map_sub, sub_pos] using ha
  have hqb : 0 < q (b1-b0) := by simpa only [map_sub, sub_pos] using hb
  have hR : ∀ w ∈ U, 0 ≤ q w ∧ q w ≤ q (a1-a0) + q (b1-b0) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have ⟨hx0,hx1⟩ := haR x hx
    have ⟨hy0,hy1⟩ := hbR y hy
    simp only [map_sub]
    constructor <;> linarith
  have hSU : ∀ u ∈ U, ∃ l : ℝ, ∀ v ∈ U, p (v-u)+l*q (v-u) ≤ 0 := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨l,hl⟩ := hs x hx y hy
    refine ⟨l, ?_⟩
    rintro _ ⟨x',hx',y',hy',rfl⟩
    convert hl x' hx' y' hy' using 2 <;> congr 1 <;> abel
  obtain ⟨l,hl⟩ := vector_support_common_kernel p q U (a1-a0) (b1-b0)
    h0 hA hB hAB hqa hqb hR hSU
  refine ⟨l, ?_, ?_⟩
  · intro x hx
    exact hl (x-a0) ⟨x,hx,b1,hb1,by abel⟩
  · intro y hy
    have hz := hl (b1-y) ⟨a0,ha0,y,hy,by abel⟩
    simp only [map_sub] at hz ⊢
    linarith




theorem three_joint_supports_expose
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (t : E) (f g h : E →ₗ[ℝ] ℝ)
    (htf : f t=1) (htg : g t=1) (hth : h t=1)
    (hS : ∀ x∈S, f x≤1 ∧ g x≤1 ∧ h x≤1)
    (hinj : Function.Injective (fun x => (f x,g x,h x))) :
    ∃ p : E →ₗ[ℝ] ℝ, p t=3 ∧ ∀ x∈S, x≠t → p x<3 := by
  refine ⟨f+g+h, ?_, ?_⟩
  · simp only [LinearMap.add_apply,htf,htg,hth]
    linarith
  · intro x hx hne
    obtain ⟨hf,hg,hh⟩ := hS x hx
    simp only [LinearMap.add_apply]
    by_contra! H
    have hf' : f x=1 := by linarith
    have hg' : g x=1 := by linarith
    have hh' : h x=1 := by linarith
    exact hne (hinj (by simp only [hf',hg',hh',htf,htg,hth]))

theorem exposed_difference_strictly_separates
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (a b : E) (q : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hab : q (a-b)=c)
    (hstrict : ∀ x y, x∈A → y∈A → x-y≠a-b → q (x-y)<c)
    (ha : a∈A) (hb : b∈A) :
    ∀ z∈A, z≠a → z≠b → q b<q z ∧ q z<q a := by
  intro z hz hza hzb
  have h₁ : a-z≠a-b := by
    intro hh
    exact hzb (sub_right_inj.mp hh)
  have h₂ : z-b≠a-b := by
    intro hh
    exact hza (sub_left_inj.mp hh)
  have H₁ := hstrict a z ha hz h₁
  have H₂ := hstrict z b hz hb h₂
  simp only [map_sub] at hab H₁ H₂
  exact ⟨by linarith, by linarith⟩

theorem strict_support_max_is_extreme
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (t : E) (p : E →ₗ[ℝ] ℝ)
    (hle : ∀ x∈A, p x≤p t)
    (hstrict : ∀ x∈A, x≠t → p x<p t)
    {x y : E} (hx : x∈A) (hy : y∈A) {α : ℝ}
    (ha : 0<α) (ha' : α<1)
    (ht : t=α • x+(1-α) • y) : x=t ∧ y=t := by
  have hh : p t=α*p x+(1-α)*p y := by
    have H := congrArg p ht
    simpa only [map_add,map_smul,smul_eq_mul] using H
  have hu := mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr (hle y hy))
  have hv := mul_nonneg ha.le (sub_nonneg.mpr (hle x hx))
  constructor
  · by_contra H
    have hz := mul_pos ha (sub_pos.mpr (hstrict x hx H))
    nlinarith only [hh,hu,hz]
  · by_contra H
    have hz := mul_pos (sub_pos.mpr ha') (sub_pos.mpr (hstrict y hy H))
    nlinarith only [hh,hv,hz]


theorem face_pair_independent_makes_three_supports_independent
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : E) (f g h : E →ₗ[ℝ] ℝ)
    (hf : f t=1) (hg : g t=1) (hh : h t=1)
    (hi : LinearIndependent ℝ ![g-f, h-f]) :
    LinearIndependent ℝ ![f,g,h] := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at hc
  change c 0 • f + (c 1 • g + c 2 • h) = 0 at hc
  have hsum : c 0+c 1+c 2=0 := by
    have H := congrArg (fun p : E →ₗ[ℝ] ℝ => p t) hc
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply,hf,hg,hh,mul_one] at H
    linarith
  have hjoin : c 1 • (g-f)+c 2 • (h-f)=0 := by
    calc
      _ = (c 0 • f+(c 1 • g+c 2 • h)) - (c 0+c 1+c 2) • f := by module
      _ = 0 := by rw [hc,hsum,zero_smul,sub_zero]
  have h12 := hi ![c 1,c 2] (by simpa [Fin.sum_univ_succ] using hjoin)
  have h1 : c 1=0 := h12 0
  have h2 : c 2=0 := h12 1
  intro i
  fin_cases i <;> first | exact h1 | exact h2 | simpa using (show c 0=0 by linarith)


theorem three_independent_support_evaluations_injective
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E=3) (f g h : E →ₗ[ℝ] ℝ)
    (hi : LinearIndependent ℝ ![f,g,h]) :
    Function.Injective (fun x => (f x,g x,h x)) := by
  have hspan : Submodule.span ℝ (Set.range ![f,g,h])=⊤ :=
    hi.span_eq_top_of_card_eq_finrank <| by simp [hdim]
  intro x y H
  have Hf : f x=f y := congrArg Prod.fst H
  have Hg : g x=g y := congrArg (fun a => a.2.1) H
  have Hh : h x=h y := congrArg (fun a => a.2.2) H
  let K : Submodule ℝ (Module.Dual ℝ E) :=
    LinearMap.ker (Module.Dual.eval ℝ E (x-y))
  have hK : Submodule.span ℝ (Set.range ![f,g,h]) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (![f,g,h] i) (x-y)=0
    fin_cases i <;> simp [map_sub,Hf,Hg,Hh]
  apply (Module.Free.chooseBasis ℝ E).eval_injective
  ext q
  have hq : q ∈ Submodule.span ℝ (Set.range ![f,g,h]) := hspan ▸ Submodule.mem_top
  have HQ : q (x-y)=0 := hK hq
  simpa only [Module.Dual.eval_apply, map_sub, sub_eq_zero] using HQ


theorem support_family_trichotomy
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E=3)
    (S : Set E) (t : E) (F : Set (E →ₗ[ℝ] ℝ)) (f : E →ₗ[ℝ] ℝ)
    (hf : f∈F) (hFt : ∀ g∈F, g t=1)
    (hFS : ∀ g∈F, ∀ z∈S, g z≤1) :
    (∀ g∈F, g=f) ∨
    (∃ g∈F, g≠f ∧ ∀ h∈F, ∃ c : ℝ, h=f+c • (g-f)) ∨
    (∃ p : E →ₗ[ℝ] ℝ, p t=3 ∧ ∀ z∈S, z≠t → p z<3) := by
  classical
  by_cases hs : ∃ g∈F, g≠f
  · obtain ⟨g,hg,hgf⟩ := hs
    by_cases hl : ∀ h∈F, ∃ c : ℝ, h=f+c • (g-f)
    · exact Or.inr (Or.inl ⟨g,hg,hgf,hl⟩)
    · right
      right
      obtain ⟨h,hh⟩ := not_forall.mp hl
      have hhF : h∈F := by
        by_contra hnot
        exact hh (fun hpos => (hnot hpos).elim)
      have hd : LinearIndependent ℝ ![h-f,g-f] := by
        rw [linearIndependent_fin2]
        constructor
        · exact sub_ne_zero.mpr hgf
        · intro c he
          change c • (g-f) = h-f at he
          apply hh
          exact fun _ => ⟨c, by rw [he]; abel⟩
      have hi := face_pair_independent_makes_three_supports_independent
        t f h g (hFt f hf) (hFt h hhF) (hFt g hg) hd
      exact three_joint_supports_expose S t f h g
        (hFt f hf) (hFt h hhF) (hFt g hg)
        (fun z hz => ⟨hFS f hf z hz,hFS h hhF z hz,hFS g hg z hz⟩)
        (three_independent_support_evaluations_injective hdim f h g hi)
  · left
    intro g hg
    by_contra h
    exact hs ⟨g,hg,h⟩


theorem linear_map_zero_of_spanning_differences
    {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) (a : E)
    (p : E →ₗ[ℝ] ℝ)
    (hs : Submodule.span ℝ ((fun x => x-a) '' A)=⊤)
    (hp : ∀ x∈A, p (x-a)=0) (t : E) :
    p t=0 := by
  have H : Submodule.span ℝ ((fun x => x-a) '' A) ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (hp x hx)
  exact LinearMap.mem_ker.mp (H (hs ▸ Submodule.mem_top))

theorem line_support_contradiction_of_positive_widths
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Set E) (t : E) {a0 a1 b0 b1 : E}
    (ha0 : a0∈A) (ha1 : a1∈A) (hb0 : b0∈B) (hb1 : b1∈B)
    (p q : E →ₗ[ℝ] ℝ) (hp : p t=1) (hq : q t=0)
    (hspan : Submodule.span ℝ ((fun x => x-a0) '' A)=⊤)
    (ha : q a0<q a1) (hb : q b0<q b1)
    (haR : ∀ x∈A, q a0≤q x ∧ q x≤q a1)
    (hbR : ∀ y∈B, q b0≤q y ∧ q y≤q b1)
    (hs : ∀ x∈A, ∀ y∈B, ∃ l : ℝ,
      ∀ x'∈A, ∀ y'∈B, p ((x'-y')-(x-y))+l*q ((x'-y')-(x-y))≤0) :
    False := by
  obtain ⟨l,hA,_⟩ := cross_support_forces_common_kernel
    p q A B ha0 ha1 hb0 hb1 ha hb haR hbR hs
  let Q := p+l • q
  have hz := linear_map_zero_of_spanning_differences A a0 Q hspan hA t
  change p t+l*q t=0 at hz
  rw [hp,hq,mul_zero,add_zero] at hz
  exact one_ne_zero hz

theorem singleton_support_contradiction
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (a t : E) (ha : a∈A) (p : E →ₗ[ℝ] ℝ) (hp : p t=1)
    (hspan : Submodule.span ℝ ((fun x => x-a) '' A)=⊤)
    (hs : ∀ x∈A, ∀ y∈A, p (x-y)≤0) : False := by
  have H (x : E) (hx : x∈A) : p (x-a)=0 := by
    have H₁ := hs x hx a ha
    have H₂ := hs a ha x hx
    simp only [map_sub] at H₁ H₂ ⊢
    linarith
  exact one_ne_zero (hp.symm.trans
    (linear_map_zero_of_spanning_differences A a p hspan H t))


theorem no_two_annihilators_of_plane
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤3) (W : Submodule ℝ E)
    (hW : 2≤Module.finrank ℝ W) (t : E) (p q : E →ₗ[ℝ] ℝ)
    (hpW : p∈W.dualAnnihilator) (hqW : q∈W.dualAnnihilator)
    (hp : p t=1) (hq : q t=0) (hqne : q≠0) : False := by
  let P : W.dualAnnihilator := ⟨p,hpW⟩
  let Q : W.dualAnnihilator := ⟨q,hqW⟩
  have hlin : LinearIndependent ℝ ![P,Q] := by
    apply (linearIndependent_fin2 (K := ℝ) (f := ![P,Q])).mpr
    constructor
    · change Q ≠ 0
      intro H
      exact hqne (congrArg Subtype.val H)
    · intro c H
      change c • Q=P at H
      have H' : c • q=p := congrArg Subtype.val H
      have h := congrArg (fun f : E →ₗ[ℝ] ℝ => f t) H'
      simp only [LinearMap.smul_apply,smul_eq_mul,hp,hq,mul_zero] at h
      exact zero_ne_one h
  have hd' := hlin.fintype_card_le_finrank
  have hdim' := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have H : 2≤Module.finrank ℝ W.dualAnnihilator := by simpa using hd'
  omega

theorem line_support_contradiction_of_zero_width_plane
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E≤3)
    (A B : Set E) {a b t : E} (ha : a∈A) (hb : b∈B)
    (p q : E →ₗ[ℝ] ℝ) (hp : p t=1) (hq : q t=0) (hqne : q≠0)
    (hB : 2≤Module.finrank ℝ (Submodule.span ℝ ((fun y => y-b) '' B)))
    (hwidth : ∀ y∈B, q (y-b)=0)
    (hs : ∀ x∈A, ∀ y∈B, ∃ l : ℝ,
      ∀ x'∈A, ∀ y'∈B, p ((x'-y')-(x-y))+l*q ((x'-y')-(x-y))≤0) :
    False := by
  let W := Submodule.span ℝ ((fun y => y-b) '' B)
  have hpgen (y : E) (hy : y∈B) : p (y-b)=0 := by
    obtain ⟨m,hm⟩ := hs a ha y hy
    obtain ⟨l,hl⟩ := hs a ha b hb
    have H₁ := hm a ha b hb
    have H₂ := hl a ha y hy
    have e₁ : (a-b)-(a-y)=y-b := by abel
    have e₂ : (a-y)-(a-b)= -(y-b) := by abel
    rw [e₁,hwidth y hy,mul_zero,add_zero] at H₁
    rw [e₂,map_neg,map_neg,hwidth y hy,neg_zero,mul_zero,add_zero] at H₂
    linarith
  have mk (f : E →ₗ[ℝ] ℝ) (H : ∀ y∈B, f (y-b)=0) : f∈W.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator f).mpr
    have HH : W ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact LinearMap.mem_ker.mpr (H y hy)
    exact fun w hw => LinearMap.mem_ker.mp (HH hw)
  exact no_two_annihilators_of_plane hdim W hB t p q
    (mk p hpgen) (mk q hwidth) hp hq hqne


theorem full_to_plane_cross_support_exposes
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E=3)
    (A B S : Set E) (t : E) (F : Set (E →ₗ[ℝ] ℝ)) (f : E →ₗ[ℝ] ℝ)
    (hf : f∈F) (hFt : ∀ g∈F, g t=1) (hFS : ∀ g∈F, ∀ z∈S, g z≤1)
    (extA : ∀ q : E →ₗ[ℝ] ℝ, ∃ a0∈A, ∃ a1∈A, ∀ x∈A, q a0≤q x ∧ q x≤q a1)
    (extB : ∀ q : E →ₗ[ℝ] ℝ, ∃ b0∈B, ∃ b1∈B, ∀ y∈B, q b0≤q y ∧ q y≤q b1)
    (spanA : ∀ a∈A, Submodule.span ℝ ((fun x => x-a) '' A)=⊤)
    (spanB : ∀ b∈B, 2≤Module.finrank ℝ (Submodule.span ℝ ((fun y => y-b) '' B)))
    (witness : ∀ x∈A, ∀ y∈B, ∃ g∈F, ∀ x'∈A, ∀ y'∈B,
       g ((x'-y')-(x-y))≤0) :
    ∃ p : E →ₗ[ℝ] ℝ, p t=3 ∧ ∀ z∈S, z≠t → p z<3 := by
  rcases support_family_trichotomy hdim S t F f hf hFt hFS with single|line|done
  · obtain ⟨a,ha,_,_,_⟩ := extA f
    obtain ⟨b,hb,_,_,_⟩ := extB f
    exfalso
    apply singleton_support_contradiction A a t ha f (hFt f hf) (spanA a ha)
    intro x hx y hy
    obtain ⟨g,hg,H⟩ := witness y hy b hb
    rw [single g hg] at H
    convert H x hx b hb using 2 <;> abel
  · obtain ⟨g,hg,hgf,hl⟩ := line
    let q := g-f
    have hq : q t=0 := by change g t - f t = 0; rw [hFt g hg,hFt f hf]; norm_num
    have hqne : q≠0 := sub_ne_zero.mpr hgf
    have hs (x) (hx : x∈A) (y) (hy : y∈B) : ∃ l : ℝ,
        ∀ x'∈A, ∀ y'∈B, f ((x'-y')-(x-y))+l*q ((x'-y')-(x-y))≤0 := by
      obtain ⟨k,hk,H⟩ := witness x hx y hy
      obtain ⟨c,hc⟩ := hl k hk
      exact ⟨c,by simpa [hc,q,LinearMap.add_apply,LinearMap.smul_apply] using H⟩
    obtain ⟨a,ha,a',ha',haR⟩ := extA q
    obtain ⟨b,hb,b',hb',hbR⟩ := extB q
    have qa : q a<q a' := by
      by_contra! H
      have qzero (x) (hx : x∈A) : q (x-a)=0 := by
        rw [map_sub]
        have := haR x hx
        linarith [this.1,this.2]
      apply hqne
      ext x
      simpa using linear_map_zero_of_spanning_differences A a q (spanA a ha) qzero x
    exfalso
    by_cases qb : q b<q b'
    · exact line_support_contradiction_of_positive_widths A B t ha ha' hb hb'
        f q (hFt f hf) hq (spanA a ha) qa qb haR hbR hs
    · apply line_support_contradiction_of_zero_width_plane hdim.le A B ha hb f q
        (hFt f hf) hq hqne (spanB b hb) _ hs
      intro y hy
      rw [map_sub]
      have := hbR y hy
      linarith [this.1,this.2,not_lt.mp qb]
  · exact done

#print axioms full_to_plane_cross_support_exposes

def LongCrossWitness
    {I J E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : I → E) (Y : J → E) (t : E) (S : Set E) : Prop :=
    ∀ i j, ∃ f : E →ₗ[ℝ] ℝ, f t=1 ∧ (∀ z∈S, |f z|≤1) ∧
      ∀ i' j', f ((X i'-Y j')-(X i-Y j))≤0

theorem LongCrossWitness.reverse
    {I J E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : I → E} {Y : J → E} {t : E} {S : Set E}
    (W : LongCrossWitness X Y t S) :
    LongCrossWitness Y X (-t) S := by
  intro j i
  obtain ⟨f,ft,fs,h⟩ := W i j
  refine ⟨-f,by simp [ft],by simpa using fs,?_⟩
  intro j' i'
  rw [show (Y j'-X i')-(Y j-X i)= -((X i'-Y j')-(X i-Y j)) by abel,
    LinearMap.neg_apply,map_neg,neg_neg]
  exact h i' j'

theorem linear_map_attains_both_range_extrema
    {I E : Type*} [Fintype I] [Nonempty I] [AddCommGroup E] [Module ℝ E]
    (X : I → E) (q : E →ₗ[ℝ] ℝ) :
    ∃ a₀∈Set.range X, ∃ a₁∈Set.range X, ∀ x∈Set.range X, q a₀≤q x ∧ q x≤q a₁ := by
  classical
  obtain ⟨i,_,im⟩ := Finset.exists_min_image (Finset.univ : Finset I) (q ∘ X) Finset.univ_nonempty
  obtain ⟨j,_,jm⟩ := Finset.exists_max_image (Finset.univ : Finset I) (q ∘ X) Finset.univ_nonempty
  refine ⟨X i,Set.mem_range_self _,X j,Set.mem_range_self _,?_⟩
  rintro _ ⟨k,rfl⟩
  exact ⟨im k (Finset.mem_univ _),jm k (Finset.mem_univ _)⟩

theorem full_to_plane_long_cross_exposes_of_card
    {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (X : I → E) (Y : J → E) (t : E) (S : Set E)
    (Xu : ∀ i j, i≠j → ‖X i-X j‖=1) (Yu : ∀ i j, i≠j → ‖Y i-Y j‖=1)
    (cx : 5≤Fintype.card I) (cy : 3≤Fintype.card J)
    (W : LongCrossWitness X Y t S) :
    ∃ f : E →ₗ[ℝ] ℝ, f t=3 ∧ (∀ z∈S, f z≤3) ∧ ∀ z∈S, z≠t → f z<3 := by
  classical
  have ni : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have nj : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let F : Set (E →ₗ[ℝ] ℝ) := {f | f t=1 ∧ ∀ z∈S, |f z|≤1}
  obtain ⟨f,ft,fs,_⟩ := W (Classical.choice ni) (Classical.choice nj)
  have hw (a) (ha : a∈Set.range X) (b) (hb : b∈Set.range Y) :
      ∃ g∈F, ∀ a'∈Set.range X, ∀ b'∈Set.range Y, g ((a'-b')-(a-b))≤0 := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨g,gt,gs,H⟩ := W i j
    exact ⟨g,⟨gt,gs⟩,by rintro _ ⟨i',rfl⟩ _ ⟨j',rfl⟩; exact H i' j'⟩
  obtain ⟨p,pt,strict⟩ := full_to_plane_cross_support_exposes dim (Set.range X) (Set.range Y)
    S t F f ⟨ft,fs⟩ (fun _ H => H.1) (fun _ H z hz => (le_abs_self _).trans (H.2 z hz))
    (linear_map_attains_both_range_extrema X) (linear_map_attains_both_range_extrema Y)
    (fun a _ => five_class_points_span_ambient dim X a Xu cx)
    (fun b _ => three_class_points_span_at_least_plane Y b Yu cy) hw
  refine ⟨p,pt,?_,strict⟩
  intro z hz
  by_cases h : z=t
  · rw [h,pt]
  · exact (strict z hz h).le

#print axioms full_to_plane_long_cross_exposes_of_card
theorem common_support_annihilates_short_direction
    {E : Type*} [AddCommGroup E] [Module ℝ E] (t v : E) (W : Set E)
    (f g : E →ₗ[ℝ] ℝ)
    (hft : f t=1) (hgt : g t=1) (hfv : f v≤0) (hgv : 0≤g v)
    (hfw : ∀ w ∈ W, |f w|≤1) (hgw : ∀ w ∈ W, |g w|≤1) :
    ∃ h : E →ₗ[ℝ] ℝ, h t=1 ∧ h v=0 ∧ ∀ w ∈ W, |h w|≤1 := by
  by_cases hz : f v=0
  · exact ⟨f,hft,hz,hfw⟩
  have hfneg : f v<0 := lt_of_le_of_ne hfv hz
  let d := g v-f v
  have hd : 0<d := sub_pos.mpr (lt_of_lt_of_le hfneg hgv)
  let a := g v/d
  let b := -f v/d
  have ha : 0≤a := div_nonneg hgv hd.le
  have hb : 0≤b := div_nonneg (neg_nonneg.mpr hfv) hd.le
  have hab : a+b=1 := by
    change g v / d + -f v / d = 1
    rw [← add_div]
    have heq : g v + -f v = d := rfl
    rw [heq, div_self (ne_of_gt hd)]
  let h := a • f+b • g
  have he (x : E) : h x=a*f x+b*g x := rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [he,hft,hgt,mul_one,mul_one,hab]
  · rw [he]
    dsimp [a,b,d]
    field_simp
    ring
  · intro w hw
    rw [he]
    calc
      |a*f w+b*g w| ≤ |a*f w|+|b*g w| := abs_add_le _ _
      _ = a*|f w|+b*|g w| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hfw w hw) ha)
        (mul_le_mul_of_nonneg_left (hgw w hw) hb)
      _ = 1 := by simpa only [mul_one] using hab

theorem cross_support_quotient_certificate
    {E : Type*} [AddCommGroup E] [Module ℝ E] (t x y : E) (W : Set E)
    (f g : E →ₗ[ℝ] ℝ)
    (hft : f t=1) (hgt : g t=1)
    (hxy : f (y-x)≤0) (hyx : g (x-y)≤0)
    (hfw : ∀ w ∈ W, |f w|≤1) (hgw : ∀ w ∈ W, |g w|≤1) :
    ∃ h : E →ₗ[ℝ] ℝ, h t=1 ∧ h (y-x)=0 ∧ ∀ w ∈ W, |h w|≤1 := by
  apply common_support_annihilates_short_direction t (y-x) W f g hft hgt hxy _ hfw hgw
  simp only [map_sub] at hyx ⊢
  linarith


/-- Edgewise cross-offset witnesses at the marked apex provide precisely
the separate supports needed by the oblique and horizontal arguments. -/
theorem bipyramid_quotient_support_from_cross_offsets
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e : E) (x y : E)
    (A : Set E) (hx : x∈A) (hy : y∈A)
    (B : Fin 4 → Set E) (bn : ∀ i, (B i).Nonempty)
    (T : Fin 4 → E) (Te : T 0=e) (TP : ∀ i : Fin 3, T i.succ=P i)
    (W : Set E)
    (eW : e∈W) (pW : ∀ j, P j∈W) (diffW : ∀ i j, P i-P j∈W)
    (cert : ∀ i a, a∈A → ∀ b∈B i, ∃ f : E →ₗ[ℝ] ℝ,
      f (T i)=1 ∧ (∀ w∈W, |f w|≤1) ∧
      ∀ a'∈A, ∀ b'∈B i, f ((a'-b')-(a-b))≤0) :
    (∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g (y-x)=0 ∧ ∀ j, g (P j)≤1) ∧
    (∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f (y-x)=0 ∧ f e≤1 ∧
      (∀ j, f (P i-P j)≤1) ∧ ∀ j, f (P j)≤1) := by
  have edge (i : Fin 4) : ∃ f : E →ₗ[ℝ] ℝ,
      f (T i)=1 ∧ f (y-x)=0 ∧ ∀ w∈W, |f w|≤1 := by
    obtain ⟨b,hb⟩ := bn i
    obtain ⟨f,ft,fW,fmax⟩ := cert i x hx b hb
    obtain ⟨g,gt,gW,gmax⟩ := cert i y hy b hb
    have H₁ := fmax y hy b hb
    have H₂ := gmax x hx b hb
    rw [sub_sub_sub_cancel_right] at H₁ H₂
    exact cross_support_quotient_certificate (T i) x y W f g ft gt H₁ H₂ fW gW
  constructor
  · obtain ⟨f,ft,fv,F⟩ := edge 0
    rw [Te] at ft
    exact ⟨f,ft,fv,fun j => (le_abs_self _).trans (F _ (pW j))⟩
  · intro i
    obtain ⟨f,ft,fv,F⟩ := edge i.succ
    rw [TP] at ft
    exact ⟨f,ft,fv,(le_abs_self _).trans (F _ eW),
      fun j => (le_abs_self _).trans (F _ (diffW i j)),
      fun j => (le_abs_self _).trans (F _ (pW j))⟩

#print axioms bipyramid_quotient_support_from_cross_offsets

/-- The actual oriented cross offset is other-minus-marked. Swapping
the two witnesses gives the annihilator with the correct orientation. -/
theorem bipyramid_strong_quotient_from_other_minus_marked
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e : E) (x y : E)
    (A : Set E) (hx : x∈A) (hy : y∈A)
    (B : Fin 4 → Set E) (bn : ∀ i, (B i).Nonempty)
    (T : Fin 4 → E) (Te : T 0=e) (TP : ∀ i : Fin 3, T i.succ=P i)
    (W : Set E)
    (eW : e∈W) (pW : ∀ j, P j∈W) (diffW : ∀ i j, P i-P j∈W)
    (ediffW : ∀ i, e-P i∈W)
    (cert : ∀ i a, a∈A → ∀ b∈B i, ∃ f : E →ₗ[ℝ] ℝ,
      f (T i)=1 ∧ (∀ w∈W, |f w|≤1) ∧
      ∀ a'∈A, ∀ b'∈B i, f ((b'-a')-(b-a))≤0) :
    (∃ g : E →ₗ[ℝ] ℝ, g e=1 ∧ g (y-x)=0 ∧ ∀ j, g (P j)≤1) ∧
    (∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f (y-x)=0 ∧ f e≤1 ∧
      (∀ j, f (P i-P j)≤1) ∧ ∀ j, f (e-P j)≤1) := by
  have edge (i : Fin 4) : ∃ f : E →ₗ[ℝ] ℝ,
      f (T i)=1 ∧ f (y-x)=0 ∧ ∀ w∈W, |f w|≤1 := by
    obtain ⟨b,hb⟩ := bn i
    obtain ⟨f,ft,fW,fmax⟩ := cert i y hy b hb
    obtain ⟨g,gt,gW,gmax⟩ := cert i x hx b hb
    have H₁ := fmax x hx b hb
    have H₂ := gmax y hy b hb
    rw [show (b-x)-(b-y)=y-x by abel] at H₁
    rw [show (b-y)-(b-x)=x-y by abel] at H₂
    exact cross_support_quotient_certificate (T i) x y W f g ft gt H₁ H₂ fW gW
  constructor
  · obtain ⟨f,ft,fv,F⟩ := edge 0
    exact ⟨f,Te ▸ ft,fv,fun j => (le_abs_self _).trans (F _ (pW j))⟩
  · intro i
    obtain ⟨f,ft,fv,F⟩ := edge i.succ
    exact ⟨f,TP i ▸ ft,fv,(le_abs_self _).trans (F _ eW),
      fun j => (le_abs_self _).trans (F _ (diffW i j)),
      fun j => (le_abs_self _).trans (F _ (ediffW j))⟩

#print axioms bipyramid_strong_quotient_from_other_minus_marked

/-- Crown a fixed five-class limit with the cross-offset witness system.
There is no assumed individual apex support or exposed direction. -/
theorem bipyramid_count_from_all_cross_witnesses
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (X : ∀ i : Fin 5, I i → E) (R : Fin 5 → E)
    (r0 : R 0=0) (w : Fin 3 → ℝ) (α : ℝ) (ha : 0<α) (hHalf : α≤1/2)
    (hw : ∀ i, 0<w i) (mass : ∑ i, w i=1)
    (bound : ∀ i, w i≤α) (order₁ : w 1≤w 0) (order₂ : w 2≤w 1)
    (ind : LinearIndependent ℝ (fun i : Fin 3 => R i.succ.succ))
    (ind' : LinearIndependent ℝ (fun i : Fin 3 => R i.succ.succ-R 1))
    (bary : ∑ i : Fin 3, w i • R i.succ.succ=α • R 1)
    (size : ∀ i, Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i), p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j, ‖R i-R j‖≤1)
    (W : ∀ i j, i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1}) :
    ∑ i, Fintype.card (I i)≤25 := by
  classical
  let S : Set E := {z | ‖z‖≤1}
  let P (i : Fin 3) := R i.succ.succ
  let e := R 1

  have mark (i : Fin 5) (p q : I i) (j : Fin 5) (ne : j≠i) :
      ∃ f : E →ₗ[ℝ] ℝ, f (R j-R i)=1 ∧ f (X i p-X i q)=0 ∧ ∀ z∈S, |f z|≤1 := by
    let b : I j := Classical.choice inferInstance
    obtain ⟨f,ft,fs,H⟩ := W j i ne b p
    obtain ⟨g,gt,gs,K⟩ := W j i ne b q
    have F := H b q
    have G := K b p
    rw [show (X j b-X i q)-(X j b-X i p)=X i p-X i q by abel] at F
    rw [show (X j b-X i p)-(X j b-X i q)=X i q-X i p by abel] at G
    exact cross_support_quotient_certificate (R j-R i) (X i q) (X i p) S f g ft gt F G fs gs

  have differentBase₀ (j : Fin 3) : j.succ.succ ≠ (0 : Fin 5) :=
    Fin.succ_ne_zero _
  have differentBase₁ (j : Fin 3) : j.succ.succ ≠ (1 : Fin 5) := by
    intro eq
    have H := congrArg Fin.val eq
    change (j.val+1)+1=1 at H
    omega

  have C0 (p q : I 0) : StrongMarkedBipyramidCertificate P e (X 0 p-X 0 q) := by
    obtain ⟨g,ge,gv,G⟩ := mark 0 p q 1 (by decide)
    have sat : g e=1 := by simpa [e,r0] using ge
    refine ⟨⟨g,sat,gv,?_⟩,?_⟩
    · intro j
      exact (le_abs_self _).trans (G _ (by simpa [S,P,r0] using long j.succ.succ 0))
    · intro i
      obtain ⟨f,fi,fv,F⟩ := mark 0 p q i.succ.succ (differentBase₀ i)
      refine ⟨f,by simpa [P,r0] using fi,fv,
        (le_abs_self _).trans (F e (by simpa [S,e,r0] using long 1 0)), ?_,?_⟩
      · intro j
        exact (le_abs_self _).trans (F _ (long i.succ.succ j.succ.succ))
      · intro j
        exact (le_abs_self _).trans (F _ (long 1 j.succ.succ))

  have C1 (p q : I 1) : MarkedBipyramidCertificate (fun j => P j-e) (-e) (X 1 p-X 1 q) := by
    obtain ⟨g,ge,gv,G⟩ := mark 1 p q 0 (by decide)
    refine ⟨⟨g,by simpa [e,r0] using ge,gv,?_⟩,?_⟩
    · intro j
      exact (le_abs_self _).trans (G _ (long j.succ.succ 1))
    · intro i
      obtain ⟨f,fi,fv,F⟩ := mark 1 p q i.succ.succ (differentBase₁ i)
      refine ⟨f,fi,fv,(le_abs_self _).trans (F (-e) (by simpa [S,e,r0] using long 0 1)),?_⟩
      intro j
      have H : (P i-e)-(P j-e)=P i-P j := by abel
      exact H ▸ (le_abs_self _).trans (F _ (long i.succ.succ j.succ.succ))

  have expose (H : 5≤Fintype.card (I 2) ∧ 3≤Fintype.card (I 0) ∨
        3≤Fintype.card (I 2) ∧ 5≤Fintype.card (I 0)) :
      ∃ f : E →ₗ[ℝ] ℝ, f (P 0)=1 ∧ f (P 0-P 1)≤1 ∧ f (P 0-P 2)≤1 ∧
        f (e-P 1)≤1 ∧ f (e-P 2)≤1 ∧
        (e-P 1≠P 0 → f (e-P 1)<1) ∧ (e-P 2≠P 0 → f (e-P 2)<1) := by
    have HP : P 0=R 2-R 0 := by simpa [P,r0]
    have raw : ∃ f : E →ₗ[ℝ] ℝ, f (P 0)=3 ∧ (∀ z∈S, f z≤3) ∧
        ∀ z∈S, z≠P 0 → f z<3 := by
      rcases H with ⟨A,B⟩|⟨A,B⟩
      · rw [HP]
        exact full_to_plane_long_cross_exposes_of_card dim (X 2) (X 0) _ S
          (unit 2) (unit 0) A B (W 2 0 (by decide))
      · obtain ⟨f,ft,fb,fs⟩ := full_to_plane_long_cross_exposes_of_card dim (X 0) (X 2) _ S
          (unit 0) (unit 2) B A (W 0 2 (by decide))
        have neg : -P 0=R 0-R 2 := by rw [HP,neg_sub]
        refine ⟨-f,?_,?_,?_⟩
        · change -f (P 0)=3
          rw [←map_neg,neg,ft]
        · intro z hz
          have hz' : -z∈S := by simpa [S] using hz
          simpa using fb _ hz'
        · intro z hz neq
          have hz' : -z∈S := by simpa [S] using hz
          have n : -z≠R 0-R 2 := by rw [←neg]; exact fun H => neq (by simpa using congrArg Neg.neg H)
          simpa using fs _ hz' n
    obtain ⟨f,ft,fb,fs⟩ := raw
    let g := (1/3:ℝ) • f
    have b (z) (hz : z∈S) : g z≤1 := by
      change (1/3:ℝ)*f z≤1
      linarith [fb z hz]
    have st (z) (hz : z∈S) (hne : z≠P 0) : g z<1 := by
      change (1/3:ℝ)*f z<1
      linarith [fs z hz hne]
    exact ⟨g,by change (1/3:ℝ)*f (P 0)=1; rw [ft]; norm_num,
      b _ (long 2 3),b _ (long 2 4),b _ (long 1 3),b _ (long 1 4),
      st _ (long 1 3),st _ (long 1 4)⟩

  have H := normalized_five_bipyramid_classes_le_twenty_five dim P e ind ind' w α ha
    hHalf hw mass bound order₁ order₂ bary (X 0) (X 1) (unit 0) (unit 1)
    (fun p q _ => C0 p q) (fun p q _ => C1 p q)
    (Fintype.card (I 2)) (Fintype.card (I 3)) (Fintype.card (I 4))
    (size 2) (size 3) (size 4) (size 0) (size 1) expose
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change Fintype.card (I 0)+(Fintype.card (I 1)+(Fintype.card (I 2)+(Fintype.card (I 3)+Fintype.card (I 4))))≤25
  omega

#print axioms bipyramid_count_from_all_cross_witnesses
theorem equilateral_side_nontrivial_midpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E} (hs : a+b=c+d) (hn : ‖a-b‖=1)
    (hm : ‖d-c‖=1) (hne : a≠d) :
    ∃ u v : E, ‖u‖=1 ∧ ‖v‖=1 ∧ u≠v ∧
      a-c=(1/2 : ℝ) • (u+v) := by
  refine ⟨a-b,d-c,hn,hm,?_,?_⟩
  · intro H
    apply hne
    have HH : (2:ℝ) • (a-d) = 0 := by
      linear_combination (norm := module) H + hs
    rcases smul_eq_zero.mp HH with bad|good
    · norm_num at bad
    · exact sub_eq_zero.mp good
  · linear_combination (norm := module) (1/2:ℝ) • hs

/-- Four coplanar representatives cannot jointly represent twenty short-distance
points if full-to-plane directions are exposed. The thresholds 5 and 3
certify full and at least planar affine span for equilateral classes. -/
theorem coplanar_four_total_le_nineteen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ 2)
    (A : Fin 4 → E) (unit : ∀ i j, i≠j → ‖A i-A j‖=1)
    (sz : Fin 4 → ℕ) (cap : ∀ i, sz i≤6)
    (strong : ∀ i j, i≠j → (5≤sz i ∧ 3≤sz j ∨ 3≤sz i ∧ 5≤sz j) →
      ¬ ∃ u v : E, ‖u‖=1 ∧ ‖v‖=1 ∧ u≠v ∧ A i-A j=(1/2:ℝ) • (u+v)) :
    ∑ i, sz i ≤ 19 := by
  by_contra! big
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,h⟩ :=
    equilateral_four_has_bisecting_diagonals hdim A unit
  have all : Finset.univ = ({i,j,k,l} : Finset (Fin 4)) := by
    let test : ∀ i j k l : Fin 4, i≠j → k≠l → i≠k → i≠l → j≠k → j≠l →
        Finset.univ = ({i,j,k,l} : Finset (Fin 4)) := by decide
    exact test i j k l hij hkl hik hil hjk hjl
  rw [all] at big
  simp [Finset.sum_insert, hij,hik,hil,hjk,hjl,hkl] at big
  have ne (a b : Fin 4) (hab : a ≠ b) : A a ≠ A b := by
    intro H
    have h' := unit a b hab
    rw [H,sub_self,norm_zero] at h'
    norm_num at h'
  have side (a b c d : Fin 4) (hab : a≠b) (hcd : c≠d) (had : a≠d)
      (hac : a≠c) (hh : A a+A b=A c+A d) :
      ¬ (5≤sz a ∧ 3≤sz c ∨ 3≤sz a ∧ 5≤sz c) :=
    fun H => strong a c hac H (equilateral_side_nontrivial_midpoint hh (unit a b hab)
       (unit d c hcd.symm) (ne a d had))
  have s1 := side _ _ _ _ hij hkl hil hik h
  have s2 := side _ _ _ _ hij hkl.symm hik hil (h.trans (add_comm _ _))
  have s3 := side _ _ _ _ hij.symm hkl hjl hjk ((add_comm _ _).trans h)
  have s4 := side _ _ _ _ hij.symm hkl.symm hjk hjl
      (((add_comm _ _).trans h).trans (add_comm _ _))
  have ci := cap i
  have cj := cap j
  have ck := cap k
  have cl := cap l
  omega

#print axioms coplanar_four_total_le_nineteen

theorem full_or_plane_cross_direction_not_midpoint
    {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (X : I → E) (Y : J → E) (t : E)
    (Xu : ∀ i j, i≠j → ‖X i-X j‖=1) (Yu : ∀ i j, i≠j → ‖Y i-Y j‖=1)
    (cx : 5≤Fintype.card I ∧ 3≤Fintype.card J ∨ 3≤Fintype.card I ∧ 5≤Fintype.card J)
    (W : LongCrossWitness X Y t {z | ‖z‖≤1}) :
    ¬ ∃ u v : E, ‖u‖=1 ∧ ‖v‖=1 ∧ u≠v ∧ t=(1/2:ℝ) • (u+v) := by
  rintro ⟨u,v,nu,nv,ne,mid⟩
  let S : Set E := {z | ‖z‖≤1}
  have bad {p q s : E} (pp : p∈S) (pq : q∈S) (ne' : p≠q)
      (m : s=(1/2:ℝ) • (p+q))
      (f : E →ₗ[ℝ] ℝ) (ft : f s=3) (fb : ∀ z∈S, f z≤3)
      (fs : ∀ z∈S, z≠s → f z<3) : False := by
    have sum : f s=(1/2:ℝ)*(f p+f q) := by
      conv_lhs => rw [m,map_smul,map_add,smul_eq_mul]
    have sameP : p=s := by
      by_contra H
      linarith [fs p pp H,fb q pq]
    have sameQ : q=s := by
      by_contra H
      linarith [fs q pq H,fb p pp]
    exact ne' (sameP.trans sameQ.symm)
  have hU : u∈S := nu.le
  have hV : v∈S := nv.le
  rcases cx with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨f,ht,F,G⟩ := full_to_plane_long_cross_exposes_of_card dim X Y t S Xu Yu a b W
    exact bad hU hV ne mid f ht F G
  · obtain ⟨f,ht,F,G⟩ := full_to_plane_long_cross_exposes_of_card dim Y X (-t) S Yu Xu b a W.reverse
    have un : -u∈S := by simpa [S] using hU
    have vn : -v∈S := by simpa [S] using hV
    have m : -t=(1/2:ℝ) • (-u + -v) := by rw [mid]; module
    exact bad un vn (fun h => ne (by simpa using congrArg Neg.neg h)) m f ht F G

theorem four_coplanar_classes_total_le_nineteen_from_cross_witnesses
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)]
    (X : ∀ i : Fin 5, I i → E) (R : Fin 5 → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i), p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j, i≠j → ‖R i-R j‖=1)
    (W : ∀ i j, i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1})
    (p : Fin 4 → Fin 5) (inj : Function.Injective p) (z : E)
    (L : Submodule ℝ E) (rank : Module.finrank ℝ L≤2)
    (plane : ∀ i, R (p i)-z∈L) :
    ∑ i, Fintype.card (I (p i))≤19 := by
  let A (i : Fin 4) : L := ⟨R (p i)-z,plane i⟩
  have S (i j : Fin 4) : (↑(A i-A j) : E)=R (p i)-R (p j) := by
    change (R (p i)-z)-(R (p j)-z)=_
    abel
  have Au (i j : Fin 4) (h : i≠j) : ‖A i-A j‖=1 := by
    change ‖(↑(A i-A j) : E)‖=1
    rw [S]
    exact long _ _ (inj.ne h)
  refine coplanar_four_total_le_nineteen rank A Au (fun i => Fintype.card (I (p i)))
    (fun i => size (p i)) ?_
  intro i j h cap
  rintro ⟨u,v,un,vn,ne,mid⟩
  have cover : R (p i)-R (p j)=(1/2:ℝ) • ((↑u:E)+(↑v:E)) := by
    rw [←S,mid]
    rfl
  exact full_or_plane_cross_direction_not_midpoint dim (X (p i)) (X (p j))
    (R (p i)-R (p j)) (unit _) (unit _) cap (W _ _ (inj.ne h))
    ⟨u,v,un,vn,fun H => ne (Subtype.ext H),cover⟩

#print axioms four_coplanar_classes_total_le_nineteen_from_cross_witnesses

theorem four_selected_sizes_ge_twenty
    (s : Fin 5 → ℕ) (cap : ∀ i, s i≤6) (big : 26≤∑ i, s i)
    (p : Fin 4 → Fin 5) (inj : Function.Injective p) :
    20≤∑ i, s (p i) := by
  classical
  let A := Finset.univ.image p
  have card : A.card=4 := by simp [A,Finset.card_image_of_injective _ inj]
  have compl : Aᶜ.card=1 := by rw [Finset.card_compl,card,Fintype.card_fin]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp compl
  have sum := Finset.sum_add_sum_compl A s
  rw [hz,Finset.sum_singleton] at sum
  have image : ∑ i∈A, s i = ∑ i : Fin 4, s (p i) := by
    dsimp [A]
    exact Finset.sum_image (fun _ _ _ _ H => inj H)
  rw [image] at sum
  have cz := cap z
  omega

theorem counterexample_five_classes_no_four_coplanar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)]
    (X : ∀ i : Fin 5, I i → E) (R : Fin 5 → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i), p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j, i≠j → ‖R i-R j‖=1)
    (W : ∀ i j, i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1})
    (big : 26≤∑ i, Fintype.card (I i)) (p : Fin 4 → Fin 5) (inj : Function.Injective p) :
    AffineIndependent ℝ (R ∘ p) := by
  by_contra! h
  have rank : Module.finrank ℝ (vectorSpan ℝ (Set.range (R ∘ p)))≤2 := by
    rw [finrank_vectorSpan_le_iff_not_affineIndependent ℝ (R ∘ p) (n:=2) (by decide)]
    exact h
  have small := four_coplanar_classes_total_le_nineteen_from_cross_witnesses dim I X R
    size unit long W p inj (R (p 0)) _ rank
    (fun i => vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0))
  have lower := four_selected_sizes_ge_twenty (fun i => Fintype.card (I i)) size big p inj
  omega

#print axioms counterexample_five_classes_no_four_coplanar
theorem affine_independent_sum_coordinate_criterion
    {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] (A : I → E) :
    AffineIndependent ℝ A ↔
      ∀ w : I → ℝ, (∑ i, w i)=0 → (∑ i, w i • A i)=0 → ∀ i, w i=0 := by
  classical
  rw [affineIndependent_iff]
  constructor
  · intro H w hw hv i
    exact H Finset.univ w hw hv i (Finset.mem_univ _)
  · intro H s w hw hv i hi
    let w' (j : I) := if j∈s then w j else 0
    have hs : (∑ j, w' j)=0 := by
      simp [w',Finset.sum_filter] at *
      simpa [←Finset.sum_filter] using hw
    have hv' : (∑ j, w' j • A j)=0 := by
      simp only [w',ite_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact hv
    simpa [w',hi] using H w' hs hv' i

/-- In a noncoplanar five-point configuration, an affine dependence
uses every coordinate. Equilateral extremeness prohibits a singleton
positive side (and likewise a singleton negative side). -/
theorem equilateral_five_signed_radon_weights
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (R : Fin 5 → E)
    (unit : ∀ i j, i≠j → ‖R i-R j‖=1)
    (generic : ∀ p : Fin 4 → Fin 5, Function.Injective p → AffineIndependent ℝ (R ∘ p)) :
    ∃ w : Fin 5 → ℝ, (∑ i, w i)=0 ∧ (∑ i,w i • R i)=0 ∧
      (∀ i, w i≠0) ∧
      (∃ i j, i≠j ∧ 0<w i ∧ 0<w j) ∧ (∃ i j, i≠j ∧ w i<0 ∧ w j<0) := by
  classical
  have dep : ¬ AffineIndependent ℝ R := by
    rw [←finrank_vectorSpan_le_iff_not_affineIndependent ℝ R (n:=3) (by decide)]
    exact (Submodule.finrank_le _).trans_eq dim
  rw [affine_independent_sum_coordinate_criterion] at dep
  push Not at dep
  obtain ⟨w,mass,vec,k,kn⟩ := dep
  have nz (i : Fin 5) : w i≠0 := by
    intro hz
    have ind := generic (Fin.succAboveEmb i) (Fin.succAboveEmb i).injective
    have mass' := mass
    have vec' := vec
    rw [Fin.sum_univ_succAbove _ i,hz,zero_add] at mass'
    rw [Fin.sum_univ_succAbove _ i,hz,zero_smul,zero_add] at vec'
    have H := (affine_independent_sum_coordinate_criterion (R ∘ Fin.succAboveEmb i)).mp ind
      (fun j => w (i.succAbove j)) mass' vec'
    by_cases K : k=i
    · exact kn (K ▸ hz)
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq K
      exact kn (hj ▸ H j)
  have twoPositive (v : Fin 5 → ℝ) (mass : ∑ i,v i=0) (vec : ∑ i,v i • R i=0)
      (nz : ∀ i,v i≠0) : ∃ i j, i≠j ∧ 0<v i ∧ 0<v j := by
    have pos : ∃ i, 0<v i := by
      by_contra! h
      have K : ∑ i : Fin 5, v i < ∑ i : Fin 5, (0:ℝ) :=
        Finset.sum_lt_sum (fun i _ => h i)
          ⟨0,Finset.mem_univ _,lt_of_le_of_ne (h 0) (nz 0)⟩
      simp [mass] at K
    obtain ⟨i,hi⟩ := pos
    by_cases H : ∃ j, j≠i ∧ 0<v j
    · obtain ⟨j,neq,hj⟩ := H
      exact ⟨i,j,neq.symm,hi,hj⟩
    push Not at H
    let s := Finset.univ.erase i
    have ms : ∑ j∈s, -v j=v i := by
      rw [Finset.sum_neg_distrib]
      have A := Finset.sum_erase_add (s := Finset.univ) v (Finset.mem_univ i)
      change ∑ j∈s,v j+v i=∑ j,v j at A
      linarith
    have vs : ∑ j∈s, (-v j) • R j=v i • R i := by
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib]
      have A := Finset.sum_erase_add (s := Finset.univ) (fun j => v j • R j) (Finset.mem_univ i)
      change ∑ j∈s,v j • R j+v i • R i=∑ j,v j • R j at A
      rw [vec] at A
      linear_combination (norm := module) -A
    have c := s.centerMass_mem_convexHull (w := fun j => -v j)
      (fun j hj => neg_nonneg.mpr (H j (Finset.mem_erase.mp hj).1))
      (by rw [ms]; exact hi)
      (s := R '' {j | j≠i})
      (fun j hj => ⟨j,(Finset.mem_erase.mp hj).1,rfl⟩)
    have exactCenter : s.centerMass (fun j => -v j) R=R i := by
      unfold Finset.centerMass
      rw [ms,vs,smul_smul,inv_mul_cancel₀ hi.ne',one_smul]
    exact False.elim (finite_equilateral_vertex_not_in_other_hull R unit i (exactCenter ▸ c))
  have pos := twoPositive w mass vec nz
  have neg := twoPositive (fun i => -w i) (by simp [Finset.sum_neg_distrib,mass])
    (by simp [neg_smul,Finset.sum_neg_distrib,vec]) (fun i => neg_ne_zero.mpr (nz i))
  simp only [Left.neg_pos_iff] at neg
  exact ⟨w,mass,vec,nz,pos,neg⟩

#print axioms equilateral_five_signed_radon_weights
set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
theorem sign_partition_relabel_five :
    ∀ s : Finset (Fin 5), s.card=2 →
    ∃ σ : Equiv.Perm (Fin 5), σ 0∈s ∧ σ 1∈s ∧
        σ 2∉s ∧ σ 3∉s ∧ σ 4∉s := by decide

theorem order_three_indices (w : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), w (π 2)≤w (π 1) ∧ w (π 1)≤w (π 0) := by
  rcases le_total (w 1) (w 0) with h10|h01
  · rcases le_total (w 2) (w 1) with h21|h12
    · exact ⟨Equiv.refl _,h21,h10⟩
    · rcases le_total (w 2) (w 0) with h20|h02
      · exact ⟨Equiv.swap 1 2,h12,h20⟩
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2),?_,?_⟩
        · change w 1≤w 0; exact h10
        · change w 0≤w 2; exact h02
  · rcases le_total (w 2) (w 0) with h20|h02
    · exact ⟨Equiv.swap 0 1,h20,h01⟩
    · rcases le_total (w 2) (w 1) with h21|h12
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2),?_,?_⟩
        · change w 0≤w 2; exact h02
        · change w 2≤w 1; exact h21
      · exact ⟨Equiv.swap 0 2,h01,h12⟩

#print axioms sign_partition_relabel_five
#print axioms order_three_indices

def bipyramidBlockPerm (q : Equiv.Perm (Fin 2)) (r : Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 5) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr q r)).trans finSumFinEquiv

theorem bipyramidBlockPerm_apex (q : Equiv.Perm (Fin 2)) (r : Equiv.Perm (Fin 3)) (i : Fin 2) :
    bipyramidBlockPerm q r (i.castAdd 3)=(q i).castAdd 3 := by
  have H : finSumFinEquiv.symm (i.castAdd 3)=Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  unfold bipyramidBlockPerm
  simp only [Equiv.trans_apply,H,Equiv.sumCongr_apply,Sum.map_inl]
  exact finSumFinEquiv_apply_left (n := 3) (q i)

theorem bipyramidBlockPerm_base (q : Equiv.Perm (Fin 2)) (r : Equiv.Perm (Fin 3)) (i : Fin 3) :
    bipyramidBlockPerm q r i.succ.succ=(r i).succ.succ := by
  have e (j : Fin 3) : j.succ.succ=j.natAdd 2 := by
    apply Fin.ext
    change j.val+1+1=2+j.val
    omega
  have H (j : Fin 3) : finSumFinEquiv.symm (j.natAdd 2)=Sum.inr j := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
  rw [e,e]
  simp only [bipyramidBlockPerm,Equiv.trans_apply,H,Equiv.sumCongr_apply,Sum.map_inr]
  exact finSumFinEquiv_apply_right (m := 2) (r i)

theorem relabel_signed_bipyramid_weights
    {E : Type*} [AddCommGroup E] [Module ℝ E] (R : Fin 5 → E) (w : Fin 5 → ℝ)
    (mass : ∑ i,w i=0) (vec : ∑ i,w i • R i=0) (nz : ∀ i,w i≠0)
    (pos : ∃ i j, i≠j ∧ 0<w i ∧ 0<w j) (neg : ∃ i j, i≠j ∧ w i<0 ∧ w j<0) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ u : Fin 5 → ℝ, (∑ i,u i)=0 ∧
      (∑ i,u i • R (σ i))=0 ∧ 0<u 0 ∧ 0<u 1 ∧ u 1≤u 0 ∧
      (∀ i : Fin 3,u i.succ.succ<0) ∧ u 2≤u 3 ∧ u 3≤u 4 := by
  classical
  let S := Finset.univ.filter (fun i => 0<w i)
  have cap2 : 2≤S.card := by
    obtain ⟨i,j,ij,wi,wj⟩ := pos
    exact Finset.one_lt_card.mpr ⟨i,by simp [S,wi],j,by simp [S,wj],ij⟩
  have cap2' : 2≤Sᶜ.card := by
    obtain ⟨i,j,ij,wi,wj⟩ := neg
    exact Finset.one_lt_card.mpr ⟨i,by simpa [S] using wi.le,
      j,by simpa [S] using wj.le,ij⟩
  have C := Finset.card_compl S
  simp only [Fintype.card_fin] at C
  have chooseSign : ∃ v : Fin 5 → ℝ, (∑ i,v i)=0 ∧ (∑ i,v i • R i)=0 ∧
      (∀ i,v i≠0) ∧ (Finset.univ.filter (fun i => 0<v i)).card=2 := by
    by_cases c : S.card=2
    · exact ⟨w,mass,vec,nz,c⟩
    · have C' : (Finset.univ.filter (fun i => 0< -w i))=Sᶜ := by
        ext i
        simp [S]
        exact ⟨fun h => h.le,fun h => lt_of_le_of_ne h (nz i)⟩
      exact ⟨fun i => -w i,by simp [Finset.sum_neg_distrib,mass],
        by simp [neg_smul,Finset.sum_neg_distrib,vec],fun i => neg_ne_zero.mpr (nz i),
        by rw [C']; omega⟩
  obtain ⟨v,vm,vv,vn,Cv⟩ := chooseSign
  obtain ⟨σ,p0,p1,n2,n3,n4⟩ := sign_partition_relabel_five _ Cv
  have plus₀ : 0<v (σ 0) := (Finset.mem_filter.mp p0).2
  have plus₁ : 0<v (σ 1) := (Finset.mem_filter.mp p1).2
  have minus (i : Fin 3) : v (σ i.succ.succ)<0 := by
    have np : ¬ 0<v (σ i.succ.succ) := by
      fin_cases i
      · simpa using n2
      · simpa using n3
      · simpa using n4
    exact lt_of_le_of_ne (not_lt.mp np) (vn _)
  obtain ⟨π,hπ₂,hπ₁⟩ := order_three_indices (fun i => -v (σ i.succ.succ))
  have pick (q : Equiv.Perm (Fin 2)) (A : v (σ ((q 1).castAdd 3))≤v (σ ((q 0).castAdd 3))) :
      ∃ σ : Equiv.Perm (Fin 5), ∃ u : Fin 5 → ℝ, (∑ i,u i)=0 ∧
        (∑ i,u i • R (σ i))=0 ∧ 0<u 0 ∧ 0<u 1 ∧ u 1≤u 0 ∧
        (∀ i : Fin 3,u i.succ.succ<0) ∧ u 2≤u 3 ∧ u 3≤u 4 := by
    let τ := bipyramidBlockPerm q π
    let ρ := τ.trans σ
    let u (i : Fin 5) := v (ρ i)
    have ha (i : Fin 2) : u (i.castAdd 3)=v (σ ((q i).castAdd 3)) := by
      change v (σ (τ (i.castAdd 3)))=_
      rw [bipyramidBlockPerm_apex]
    have hb (i : Fin 3) : u i.succ.succ=v (σ ((π i).succ.succ)) := by
      change v (σ (τ i.succ.succ))=_
      rw [bipyramidBlockPerm_base]
    have pp (i : Fin 2) : 0<v (σ (i.castAdd 3)) := by fin_cases i <;> assumption
    refine ⟨ρ,u,(ρ.sum_comp v).trans vm,
      (ρ.sum_comp (fun i => v i • R i)).trans vv,?_⟩
    have ha0 : u 0=v (σ ((q 0).castAdd 3)) := ha 0
    have ha1 : u 1=v (σ ((q 1).castAdd 3)) := ha 1
    refine ⟨by rw [ha0]; exact pp (q 0),by rw [ha1]; exact pp (q 1),?_⟩
    refine ⟨by rw [ha0,ha1]; exact A,fun i => (hb i).symm ▸ minus (π i), ?_,?_⟩
    · have H : v (σ ((π 0).succ.succ))≤v (σ ((π 1).succ.succ)) := neg_le_neg_iff.mp hπ₁
      rw [←hb 0,←hb 1] at H
      exact H
    · have H : v (σ ((π 1).succ.succ))≤v (σ ((π 2).succ.succ)) := neg_le_neg_iff.mp hπ₂
      rw [←hb 1,←hb 2] at H
      exact H
  rcases le_total (v (σ 1)) (v (σ 0)) with H|H
  · exact pick (Equiv.refl _) H
  · exact pick (Equiv.swap 0 1) H

#print axioms relabel_signed_bipyramid_weights
theorem normalize_signed_bipyramid_relation
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : Fin 5 → E) (u : Fin 5 → ℝ)
    (mass : ∑ i,u i=0) (vec : ∑ i,u i • R i=0)
    (h0 : 0<u 0) (h1 : 0<u 1) (ord : u 1≤u 0)
    (nb : ∀ i : Fin 3,u i.succ.succ<0)
    (b1 : u 2≤u 3) (b2 : u 3≤u 4) :
    ∃ α : ℝ, ∃ w : Fin 3 → ℝ, 0<α ∧ α≤1/2 ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ w 1≤w 0 ∧ w 2≤w 1 ∧
      (∑ i : Fin 3, w i • (R i.succ.succ-R 0))=α • (R 1-R 0) := by
  let M := u 0+u 1
  have Mp : 0<M := add_pos h0 h1
  let α := u 1/M
  let w (i : Fin 3) := -(u i.succ.succ)/M
  have mb := mass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at mb
  change u 0+(u 1+∑ i : Fin 3,u i.succ.succ)=0 at mb
  have nm : (∑ i : Fin 3,-u i.succ.succ)=M := by rw [Finset.sum_neg_distrib]; dsimp [M]; linarith
  refine ⟨α,w,div_pos h1 Mp,(div_le_iff₀ Mp).mpr (by dsimp [M]; linarith),?_,?_,?_,?_,?_⟩
  · intro i
    exact div_pos (neg_pos.mpr (nb i)) Mp
  · dsimp [w]
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,nm,mul_inv_cancel₀ Mp.ne']
  · exact div_le_div_of_nonneg_right (neg_le_neg b1) Mp.le
  · exact div_le_div_of_nonneg_right (neg_le_neg b2) Mp.le
  · have V := vec
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at V
    change u 0 • R 0+(u 1 • R 1+∑ i : Fin 3,u i.succ.succ • R i.succ.succ)=0 at V
    have U : (∑ i : Fin 3, (-u i.succ.succ) • (R i.succ.succ-R 0))=
        u 1 • (R 1-R 0) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_smul,nm]
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib]
      dsimp [M]
      linear_combination (norm := module) -V
    change (∑ i : Fin 3, (-u i.succ.succ/M) • (R i.succ.succ-R 0))=
      (u 1/M) • (R 1-R 0)
    simp_rw [div_eq_inv_mul,←smul_smul,←Finset.smul_sum]
    rw [U]

#print axioms normalize_signed_bipyramid_relation
theorem bipyramid_weight_le_axial_height
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 3 → E) (e : E) (w : Fin 3 → ℝ) (α : ℝ) (ha : 0≤α)
    (nonneg : ∀ i, 0≤w i) (bary : ∑ i,w i • P i=α • e)
    (support : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f (P i)=1 ∧ f e≤1 ∧
      ∀ j, f (P i-P j)≤1) :
    ∀ i, w i≤α := by
  intro i
  obtain ⟨f,fi,fe,F⟩ := support i
  have all (j : Fin 3) : 0≤f (P j) := by
    have H := F j
    rw [map_sub,fi] at H
    linarith
  have wsum : ∑ j,w j*f (P j)=α*f e := by
    have H := congrArg f bary
    simpa only [map_sum,map_smul,smul_eq_mul] using H
  have lower : w i*f (P i)≤∑ j,w j*f (P j) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (nonneg j) (all j)) (mem_univ i)
  rw [fi,mul_one,wsum] at lower
  exact lower.trans (by simpa using mul_le_mul_of_nonneg_left fe ha)

#print axioms bipyramid_weight_le_axial_height

/-- Five limiting representatives with the common cross-offset witness
system have at most 25 points, without assuming a bipyramid normal form. -/
theorem five_class_fixed_limit_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (X : ∀ i : Fin 5, I i → E) (R : Fin 5 → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i), p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j, i≠j → ‖R i-R j‖=1)
    (W : ∀ i j, i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1}) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  by_contra! big
  have generic := counterexample_five_classes_no_four_coplanar dim I X R size unit long W
    (show 26≤∑ i,Fintype.card (I i) by omega)
  obtain ⟨v,vm,vv,vn,vpos,vneg⟩ := equilateral_five_signed_radon_weights dim R long generic
  obtain ⟨σ,u,um,uv,h0,h1,ord,nb,b1,b2⟩ :=
    relabel_signed_bipyramid_weights R v vm vv vn vpos vneg
  obtain ⟨α,w,ha,half,hw,ms,o1,o2,bar⟩ :=
    normalize_signed_bipyramid_relation (R ∘ σ) u um uv h0 h1 ord nb b1 b2
  let R' (i : Fin 5) := R (σ i)-R (σ 0)
  have zero : R' 0=0 := sub_self _
  have trans (i j : Fin 5) : R' i-R' j=R (σ i)-R (σ j) := by dsimp [R']; abel
  have L (i j : Fin 5) : ‖R' i-R' j‖≤1 := by
    rw [trans]
    by_cases h : i=j
    · rw [h,sub_self,norm_zero]; norm_num
    · exact (long _ _ (σ.injective.ne h)).le
  have base_ind (a : Fin 2) :
      LinearIndependent ℝ (fun i : Fin 3 => R' i.succ.succ-R' (a.castAdd 3)) := by
    let p : Fin 4 → Fin 5 := Fin.cases (a.castAdd 3) (fun i => i.succ.succ)
    have pi : Function.Injective p := by
      have H : ∀ b : Fin 2, Function.Injective
          (Fin.cases (b.castAdd 3) (fun i : Fin 3 => i.succ.succ)) := by decide
      exact H a
    have Aff := generic (σ ∘ p) (σ.injective.comp pi)
    have Lin := (affineIndependent_iff_linearIndependent_vsub ℝ (R ∘ (σ ∘ p)) 0).mp Aff
    have H := Lin.comp (fun i : Fin 3 => ⟨i.succ,Fin.succ_ne_zero _⟩)
      (fun i j h => Fin.succ_injective _ (congrArg Subtype.val h))
    simpa [p,Function.comp_def,trans] using H
  have i₀ : LinearIndependent ℝ (fun i : Fin 3 => R' i.succ.succ) := by
    have H := base_ind 0
    change LinearIndependent ℝ (fun i : Fin 3 => R' i.succ.succ-R' 0) at H
    simpa [zero] using H
  have i₁ : LinearIndependent ℝ (fun i : Fin 3 => R' i.succ.succ-R' 1) := base_ind 1
  have weight (i : Fin 3) : w i≤α := by
    apply bipyramid_weight_le_axial_height (fun j : Fin 3 => R' j.succ.succ)
      (R' 1) w α ha.le (fun j => (hw j).le) bar _ i
    intro j
    have U : ‖R' j.succ.succ‖=1 := by
      change ‖R (σ j.succ.succ)-R (σ 0)‖=1
      exact long _ _ (σ.injective.ne (Fin.succ_ne_zero _))
    obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ (R' j.succ.succ)
    have boundF (z : E) (hz : ‖z‖≤1) : f z≤1 := by
      have H : ‖f z‖≤1 := (f.le_opNorm _).trans (by nlinarith [norm_nonneg f,norm_nonneg z])
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using H)
    refine ⟨f.toLinearMap,by simpa [U] using fe,boundF _ ?_,?_⟩
    · simpa [zero] using L 1 0
    · intro k
      exact boundF _ (L j.succ.succ k.succ.succ)
  let I' (i : Fin 5) := I (σ i)
  let X' (i : Fin 5) : I' i → E := X (σ i)
  have score := bipyramid_count_from_all_cross_witnesses dim I' X' R' zero w α ha half hw
    ms weight o1 o2 i₀ i₁ bar (fun i => size (σ i)) (fun i => unit (σ i)) L
    (fun i j h => by rw [trans]; exact W _ _ (σ.injective.ne h))
  have Eq : (∑ i,Fintype.card (I' i))=∑ i,Fintype.card (I i) :=
    Equiv.sum_comp σ (fun j => Fintype.card (I j))
  omega

#print axioms five_class_fixed_limit_le_twenty_five
noncomputable def witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) : Seminorm ℝ E :=
  normSeminorm ℝ E ⊔ F.sup (fun j => (normSeminorm ℝ ℝ).comp (f j))

theorem norm_le_witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E) :
    ‖x‖ ≤ witnessedSeminorm F f x := by
  rw [witnessedSeminorm, Seminorm.sup_apply]
  exact le_max_left _ _

theorem witness_le_witnessedSeminorm
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    {i : J} (hi : i∈F) : |f i x| ≤ witnessedSeminorm F f x := by
  have h := Seminorm.le_finset_sup_apply
    (p := fun j => (normSeminorm ℝ ℝ).comp (f j)) (x := x) hi
  rw [witnessedSeminorm, Seminorm.sup_apply]
  change ‖f i x‖ ≤ _ at h
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_right _ _)

theorem witnessedSeminorm_eq_one
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    witnessedSeminorm F f x=1 := by
  apply le_antisymm
  · rw [witnessedSeminorm, Seminorm.sup_apply]
    apply max_le hx
    apply Seminorm.finset_sup_apply_le zero_le_one
    intro j hj
    change ‖f j x‖ ≤ 1
    simpa only [Real.norm_eq_abs] using hf j hj
  · have h := witness_le_witnessedSeminorm F f x hi
    rwa [hw,abs_one] at h

theorem witnessedSeminorm_eq_zero_implies
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : witnessedSeminorm F f x=0) : x=0 := by
  have h := norm_le_witnessedSeminorm F f x
  rw [hx] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))


theorem core_of_separating_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (hzero : ∀ x, p x=0 → x=0) :
    @NormedSpace.Core ℝ E _ _ _ ⟨p⟩ := by
  let _ : Norm E := ⟨p⟩
  exact { norm_nonneg := apply_nonneg p
          norm_smul := map_smul_eq_mul p
          norm_triangle := map_add_le_add p
          norm_eq_zero_iff := fun x => ⟨hzero x, fun hx => by subst x; exact map_zero p⟩ }

theorem witnessed_norm_core
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) :
    @NormedSpace.Core ℝ E _ _ _ ⟨witnessedSeminorm F f⟩ :=
  core_of_separating_seminorm (witnessedSeminorm F f)
    (witnessedSeminorm_eq_zero_implies F f)


@[instance_reducible] noncomputable def witnessedGroup
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) : NormedAddCommGroup E :=
  @NormedAddCommGroup.ofCore ℝ E _ _ _ ⟨witnessedSeminorm F f⟩
    (witnessed_norm_core F f)

@[instance_reducible] noncomputable def witnessedSpace
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    NormedSpace ℝ E := by
  let g := witnessedGroup F f
  let h := @witnessed_norm_core E J g₀ s₀ F f
  letI : NormedAddCommGroup E := g
  letI : Module ℝ E := s₀.toModule
  exact NormedSpace.ofCore h

theorem witnessedGroup_realizes
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    ‖x‖=1 :=
  witnessedSeminorm_eq_one F f x hx hf hi hw


theorem realized_norming_functional
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    (F : Finset J) (f : J → E →ₗ[ℝ] ℝ) (x : E)
    (hx : ‖x‖≤1) (hf : ∀ j ∈ F, |f j x|≤1)
    {i : J} (hi : i∈F) (hw : f i x=1) :
    letI : NormedAddCommGroup E := witnessedGroup F f
    letI : NormedSpace ℝ E := @witnessedSpace E J g₀ s₀ F f
    ∃ g : E →L[ℝ] ℝ, (∀ z, g z=f i z) ∧ ‖g‖=1 ∧ ‖x‖=1 := by
  have hdom (z : E) := witness_le_witnessedSeminorm F f z hi
  have hunit := witnessedGroup_realizes F f x hx hf hi hw
  let ns := @witnessedSpace E J g₀ s₀ F f
  let _ : NormedAddCommGroup E := @witnessedGroup E J g₀ s₀ F f
  let _ : NormedSpace ℝ E := ns
  have hb (z : E) : ‖f i z‖ ≤ 1 * ‖z‖ := by
    rw [Real.norm_eq_abs,one_mul]
    exact hdom z
  let g : E →L[ℝ] ℝ := (f i).mkContinuous 1 hb
  have hle : ‖g‖ ≤ 1 := (f i).mkContinuous_norm_le zero_le_one hb
  have hlower := g.le_opNorm x
  change ‖f i x‖≤‖g‖*‖x‖ at hlower
  rw [hw,norm_one,hunit,mul_one] at hlower
  exact ⟨g,fun _ => rfl,le_antisymm hle hlower,hunit⟩


/-- Build a norm realizing an arbitrary finite list of prescribed unit vectors,
without assuming they fit inside the reference unit ball. -/
theorem finite_witnesses_realize_unit_vectors
    {E J : Type*} [g₀ : NormedAddCommGroup E] [s₀ : NormedSpace ℝ E]
    [Fintype J] (x : J → E) (f : J → E →ₗ[ℝ] ℝ)
    (bound : ∀ i j, |f i (x j)|≤1) (sat : ∀ j, f j (x j)=1) :
    let M : ℝ := 1+∑ j, ‖x j‖
    let F : J → E →ₗ[ℝ] ℝ := fun i => M • f i
    let z : J → E := fun j => M⁻¹ • x j
    letI : NormedAddCommGroup E := @witnessedGroup E J g₀ s₀ Finset.univ F
    ∀ j, ‖z j‖=1 := by
  classical
  let M : ℝ := 1+∑ j, ‖x j‖
  have Mp : 0<M := by
    dsimp [M]
    have H : 0≤∑ j, ‖x j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  have bM (j : J) : ‖x j‖≤M := by
    have H := Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_univ j)
    dsimp [M]; linarith
  let F : J → E →ₗ[ℝ] ℝ := fun i => M • f i
  let T : E →ₗ[ℝ] E := M⁻¹ • LinearMap.id
  have eq (i j : J) : F i (T (x j)) = f i (x j) := by
    change M*f i (M⁻¹ • x j)=f i (x j)
    rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
  have nb (j : J) : ‖T (x j)‖≤1 := by
    change ‖M⁻¹ • x j‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Mp),←div_eq_inv_mul]
    exact (div_le_one Mp).mpr (bM j)
  change ∀ j, @norm E (@witnessedGroup E J g₀ s₀ Finset.univ F).toNorm (T (x j))=1
  intro j
  exact @witnessedGroup_realizes E J g₀ s₀ Finset.univ F (T (x j)) (nb j)
    (fun i _ => by rw [eq]; exact bound i j) j (Finset.mem_univ j) (by rw [eq,sat])

abbrev FiveLongIndex := {p : Fin 5 × Fin 5 // p.1≠p.2}
abbrev FiveShortIndex (I : Fin 5 → Type*) :=
    Σ i : Fin 5, {p : I i × I i // p.1≠p.2}
abbrev FiveCrossIndex (I : Fin 5 → Type*) :=
    Σ p : FiveLongIndex, I p.val.1 × I p.val.2
abbrev FiveUnitIndex (I : Fin 5 → Type*) := FiveLongIndex ⊕ FiveShortIndex I

def fiveUnitVectors
    {E : Type*} [AddCommGroup E] (I : Fin 5 → Type*) (R : Fin 5 → E)
    (X : ∀ i,I i → E) : FiveUnitIndex I → E
  | .inl p => R p.val.1-R p.val.2
  | .inr ⟨i,p⟩ => X i p.val.1-X i p.val.2

/-- Realize all long and short unit differences and all cross witnesses in
one actual limiting norm, preserving the size of the five classes. -/
theorem five_class_count_from_finite_witnesses
    {E : Type*} [g0 : NormedAddCommGroup E] [s0 : NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : Fin 5 → E) (X : ∀ i,I i → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (f : FiveUnitIndex I → E →ₗ[ℝ] ℝ)
    (fb : ∀ i j, |f i (fiveUnitVectors I R X j)|≤1)
    (fs : ∀ j, f j (fiveUnitVectors I R X j)=1)
    (g : FiveCrossIndex I → E →ₗ[ℝ] ℝ)
    (gb : ∀ i j, |g i (fiveUnitVectors I R X j)|≤1)
    (gs : ∀ i, g i (R i.1.val.1-R i.1.val.2)=1)
    (gm : ∀ i (p : I i.1.val.1) (q : I i.1.val.2),
      g i ((X i.1.val.1 p-X i.1.val.2 q)-
        (X i.1.val.1 i.2.1-X i.1.val.2 i.2.2))≤0) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let Z := fiveUnitVectors I R X
  let M : ℝ := 1+∑ j, ‖Z j‖
  have Mp : 0<M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (FiveUnitIndex I)))
      (fun j _ => norm_nonneg (Z j))]
  let K := FiveUnitIndex I ⊕ FiveCrossIndex I
  let H : K → E →ₗ[ℝ] ℝ := Sum.elim (fun i => M • f i) (fun j => M • g j)
  let y (j) := M⁻¹ • Z j
  have Hb (i : K) (j : FiveUnitIndex I) : |H i (y j)|≤1 := by
    cases i with
    | inl k =>
      change |M*f k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact fb k j
    | inr k =>
      change |M*g k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gb k j
  have Hs (j : FiveUnitIndex I) : H (Sum.inl j) (y j)=1 := by
    change M*f j (M⁻¹ • Z j)=1
    rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
    exact fs j
  have yb (j : FiveUnitIndex I) : ‖y j‖≤1 := by
    have B : ‖Z j‖≤∑ l, ‖Z l‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (Z k)) (Finset.mem_univ j)
    rw [show y j=M⁻¹ • Z j by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr Mp.le)]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ Mp).mpr (by dsimp [M]; linarith)

  have Uold (j : FiveUnitIndex I) : witnessedSeminorm Finset.univ H (y j)=1 :=
    witnessedSeminorm_eq_one Finset.univ H _ (yb j) (fun k _ => Hb k j)
      (Finset.mem_univ (Sum.inl j)) (Hs j)
  have Gold (i : FiveCrossIndex I) (z : E) :
      |H (Sum.inr i) z|≤witnessedSeminorm Finset.univ H z :=
    witness_le_witnessedSeminorm Finset.univ H z (Finset.mem_univ (Sum.inr i))
  letI : NormedAddCommGroup E := @witnessedGroup E K g0 s0 Finset.univ H
  letI : NormedSpace ℝ E := @witnessedSpace E K g0 s0 Finset.univ H
  let R' (i) := M⁻¹ • R i
  let X' (i) (j : I i) := M⁻¹ • X i j
  have short (i) (p q : I i) (ne : p≠q) : ‖X' i p-X' i q‖=1 := by
    have E' : X' i p-X' i q=y (Sum.inr ⟨i,⟨(p,q),ne⟩⟩) := by
      change M⁻¹ • X i p-M⁻¹ • X i q=M⁻¹ • (X i p-X i q)
      rw [smul_sub]
    rw [E']
    exact Uold _
  have long (i j : Fin 5) (ne : i≠j) : ‖R' i-R' j‖=1 := by
    have E' : R' i-R' j=y (Sum.inl ⟨(i,j),ne⟩) := by
      change M⁻¹ • R i-M⁻¹ • R j=M⁻¹ • (R i-R j)
      rw [smul_sub]
    rw [E']
    exact Uold _
  have C (i j : Fin 5) (ne : i≠j) :
      LongCrossWitness (X' i) (X' j) (R' i-R' j) {z | ‖z‖≤1} := by
    intro p q
    let k : FiveCrossIndex I := ⟨⟨(i,j),ne⟩,(p,q)⟩
    refine ⟨H (Sum.inr k),?_,?_,?_⟩
    · change M * g k (M⁻¹ • R i-M⁻¹ • R j)=1
      rw [←smul_sub,map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gs k
    · intro z hz
      exact (Gold k z).trans hz
    · intro p' q'
      change M*g k ((M⁻¹ • X i p'-M⁻¹ • X j q')-(M⁻¹ • X i p-M⁻¹ • X j q))≤0
      rw [←smul_sub,←smul_sub,←smul_sub,map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gm k p' q'
  exact five_class_fixed_limit_le_twenty_five dim I X' R' size short long C

#print axioms five_class_count_from_finite_witnesses
def pairing {I : Type*} [Fintype I] (f x : I → ℝ) : ℝ :=
  ∑ i, f i * x i

theorem pairing_tendsto {I N : Type*} [Fintype I]
    {L : Filter N} {fs xs : N → I → ℝ} {f x : I → ℝ}
    (hf : ∀ i, Tendsto (fun n => fs n i) L (𝓝 (f i)))
    (hx : ∀ i, Tendsto (fun n => xs n i) L (𝓝 (x i))) :
    Tendsto (fun n => pairing (fs n) (xs n)) L (𝓝 (pairing f x)) := by
  unfold pairing
  exact tendsto_finsetSum Finset.univ (fun i _ => (hf i).mul (hx i))

theorem support_limit {I N : Type*} [Fintype I]
    {L : Filter N} [NeBot L] {fs ts us vs : N → I → ℝ} {r : N → ℝ}
    {f t u v : I → ℝ}
    (hf : ∀ i, Tendsto (fun n => fs n i) L (𝓝 (f i)))
    (ht : ∀ i, Tendsto (fun n => ts n i) L (𝓝 (t i)))
    (hu : ∀ i, Tendsto (fun n => us n i) L (𝓝 (u i)))
    (hv : ∀ i, Tendsto (fun n => vs n i) L (𝓝 (v i)))
    (hr : Tendsto r L (𝓝 0))
    (hn : ∀ᶠ n in L, pairing (fs n) (ts n)+r n*pairing (fs n) (us n)=1)
    (ho : ∀ᶠ n in L, pairing (fs n) (vs n) ≤ pairing (fs n) (us n)) :
    pairing f t=1 ∧ pairing f v≤pairing f u := by
  have hT := pairing_tendsto hf ht
  have hU := pairing_tendsto hf hu
  have hV := pairing_tendsto hf hv
  have ht' : Tendsto (fun n => pairing (fs n) (ts n)+r n*pairing (fs n) (us n))
      L (𝓝 (pairing f t)) := by
    simpa only [zero_mul,add_zero] using hT.add (hr.mul hU)
  have hconst : Tendsto (fun n => pairing (fs n) (ts n)+r n*pairing (fs n) (us n))
      L (𝓝 (1:ℝ)) := (tendsto_congr' hn).2 tendsto_const_nhds
  exact ⟨tendsto_nhds_unique ht' hconst, le_of_tendsto_of_tendsto hV hU ho⟩

theorem finite_coordinate_subsequence {I : Type*} [Finite I]
    (xs : ℕ → I → ℝ) (lo hi : I → ℝ)
    (hb : ∀ n i, xs n i ∈ Set.Icc (lo i) (hi i)) :
    ∃ x : I → ℝ, (∀ i, x i ∈ Set.Icc (lo i) (hi i)) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ i, Tendsto (fun n => xs (k n) i) atTop (𝓝 (x i)) := by
  let K : Set (I → ℝ) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem (n : ℕ) : xs n ∈ K := fun i _ => hb n i
  obtain ⟨x,hx,k,hk,hconv⟩ := hK.tendsto_subseq hmem
  exact ⟨x, (fun i => hx i (Set.mem_univ i)), k, hk, tendsto_pi_nhds.mp hconv⟩


theorem pairing_of_linear_single (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 3 → ℝ) :
    pairing (fun i => f (Pi.single i 1)) x = f x := by
  have decomp : (∑ i : Fin 3, x i • Pi.single i (1:ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_rhs => rw [←decomp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul,mul_comm]

theorem endpoint_support_coefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin 3 → ℝ) →ₗ[ℝ] E) (haxis : ∀ i : Fin 3, ‖T (Pi.single i 1)‖ ≤ 1)
    (ts us vs : Fin 3 → ℝ) {r : ℝ} (hr : 0<r)
    (hn : ‖T (ts+r • us)‖ = 1) (hm : ‖T (ts+r • vs)‖ ≤ 1) :
    ∃ f : Fin 3 → ℝ, (∀ i, |f i|≤1) ∧
      pairing f ts + r*pairing f us = 1 ∧ pairing f vs≤pairing f us := by
  obtain ⟨g,hg,hng⟩ := exists_dual_vector'' ℝ (T (ts+r • us))
  let G := g.toLinearMap.comp T
  let f := fun i => G (Pi.single i 1)
  have hpair (x : Fin 3 → ℝ) : pairing f x = g (T x) := pairing_of_linear_single G x
  have hnorm (x : Fin 3 → ℝ) : |g (T x)| ≤ ‖T x‖ := by
    rw [←Real.norm_eq_abs]
    exact (g.le_opNorm (T x)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (T x)))
  refine ⟨f,fun i => (hnorm _).trans (haxis i), ?_, ?_⟩
  · rw [hpair,hpair,←smul_eq_mul,←map_smul,←map_add,←map_smul,←map_add,hng,hn]
    norm_num
  · have h2 := (le_abs_self _).trans ((hnorm (ts+r • vs)).trans hm)
    rw [hn] at hng
    norm_num at hng
    simp only [map_add,map_smul,smul_eq_mul] at h2 hng
    rw [hpair,hpair]
    exact le_of_mul_le_mul_left (by linarith [hng,h2] : r * g (T vs) ≤ r * g (T us)) hr

theorem finite_unit_directions_extract_supports
    {J : Type*} [Fintype J]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (X : ℕ → J → Fin 3 → ℝ) (x : J → Fin 3 → ℝ)
    (hX : ∀ j i, Tendsto (fun n => X n j i) atTop (𝓝 (x j i)))
    (unit : ∀ n j, ‖T n (X n j)‖=1) :
    ∃ f : J → Fin 3 → ℝ, (∀ i j, |pairing (f i) (x j)|≤1) ∧
      ∀ j, pairing (f j) (x j)=1 := by
  classical
  have witnesses (n : ℕ) (j : J) :
      ∃ f : Fin 3→ℝ, (∀ i, |f i|≤1) ∧ (∀ k, |pairing f (X n k)|≤1) ∧ pairing f (X n j)=1 := by
    obtain ⟨g,hg,hgx⟩ := exists_dual_vector'' ℝ (T n (X n j))
    let L := g.toLinearMap.comp (T n)
    let f := fun i => L (Pi.single i 1)
    have eq (z : Fin 3→ℝ) : pairing f z=g (T n z) := pairing_of_linear_single L z
    have le (z : Fin 3→ℝ) : |g (T n z)|≤‖T n z‖ := by
      rw [←Real.norm_eq_abs]
      exact (g.le_opNorm (T n z)).trans (by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hg (norm_nonneg (T n z))))
    refine ⟨f,(fun i => (le _).trans (axes n i)),(fun k => by rw [eq]; exact (le _).trans (unit n k).le),?_⟩
    rw [eq,hgx,unit]; norm_num
  choose F hF allF diagF using witnesses
  let Y (n : ℕ) (p : J × Fin 3) := F n p.1 p.2
  obtain ⟨z,hz,k,hk,cv⟩ := finite_coordinate_subsequence Y (fun _ => -1) (fun _ => 1)
    (fun n p => abs_le.mp (hF n p.1 p.2))
  let f (j : J) (i : Fin 3) := z (j,i)
  have hp (i j : J) : Tendsto (fun n => pairing (F (k n) i) (X (k n) j)) atTop
      (𝓝 (pairing (f i) (x j))) :=
    pairing_tendsto (fun q => cv (i,q)) (fun q => (hX j q).comp hk.tendsto_atTop)
  refine ⟨f,(fun i j => le_of_tendsto_of_tendsto (hp i j).abs tendsto_const_nhds
    (.of_forall (fun n => allF (k n) i j))),fun j => ?_⟩
  exact tendsto_nhds_unique (hp j j)
    ((tendsto_congr' (.of_forall (fun n => diagF (k n) j))).2 tendsto_const_nhds)

def rowFunctional (f : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := pairing f
    map_add' := by intro x y; simp [pairing,Finset.sum_add_distrib,mul_add]
    map_smul' := by
      intro a x
      change (∑ i, f i*(a*x i)) = a*(∑ i, f i*x i)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring) }

/-- Extract one supporting functional at a prescribed cross offset.  Its
inequalities on all normalized short and long directions are retained. -/
theorem finite_cross_offset_extract_witness
    {J K : Type*} [Fintype J] [Fintype K]
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (X : ℕ → J → Fin 3 → ℝ) (x : J → Fin 3 → ℝ)
    (xConv : ∀ j i, Tendsto (fun n => X n j i) atTop (𝓝 (x j i)))
    (unit : ∀ n j, ‖T n (X n j)‖=1)
    (t u : ℕ → Fin 3 → ℝ) (t₀ u₀ : Fin 3 → ℝ)
    (tConv : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (t₀ i)))
    (uConv : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (u₀ i)))
    (V : ℕ → K → Fin 3 → ℝ) (v : K → Fin 3 → ℝ)
    (vConv : ∀ j i, Tendsto (fun n => V n j i) atTop (𝓝 (v j i)))
    (r : ℕ → ℝ) (rPos : ∀ n, 0<r n) (rConv : Tendsto r atTop (𝓝 0))
    (main : ∀ n, ‖T n (t n+r n • u n)‖=1)
    (other : ∀ n j, ‖T n (t n+r n • V n j)‖≤1) :
    ∃ f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, f t₀=1 ∧ (∀ j, |f (x j)|≤1) ∧
       (∀ j, f (v j-u₀)≤0) := by
  classical
  have existsF (n : ℕ) : ∃ f : Fin 3 → ℝ, (∀ i, |f i|≤1) ∧
      (∀ j, |pairing f (X n j)|≤1) ∧
      pairing f (t n)+r n*pairing f (u n)=1 ∧
      ∀ j, pairing f (V n j)≤pairing f (u n) := by
    obtain ⟨g,hg,hng⟩ := exists_dual_vector'' ℝ (T n (t n+r n • u n))
    let F := g.toLinearMap.comp (T n)
    let f := fun i => F (Pi.single i 1)
    have pair (z : Fin 3 → ℝ) : pairing f z=g (T n z) := pairing_of_linear_single F z
    have gnorm (z : Fin 3 → ℝ) : |g (T n z)|≤‖T n z‖ := by
      rw [←Real.norm_eq_abs]
      exact (g.le_opNorm _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (T n z)))
    have linear (z : Fin 3 → ℝ) :
        pairing f (t n)+r n*pairing f z = g (T n (t n+r n • z)) := by
      rw [pair,pair,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    have sat : pairing f (t n)+r n*pairing f (u n)=1 := by rw [linear,hng,main]; norm_num
    refine ⟨f,fun i => (gnorm _).trans (axes _ _),?_,sat,?_⟩
    · intro j
      rw [pair]
      exact (gnorm _).trans_eq (unit n j)
    · intro j
      have H := (le_abs_self _).trans ((gnorm _).trans (other n j))
      rw [←linear] at H
      exact le_of_mul_le_mul_left (by linarith) (rPos n)
  choose F fb fX fmain fother using existsF
  obtain ⟨a,_,k,hk,cF⟩ :=
    finite_coordinate_subsequence F (fun _ => -1) (fun _ => 1)
      (fun n i => abs_le.mp (fb n i))
  have ct := pairing_tendsto cF (fun i => (tConv i).comp hk.tendsto_atTop)
  have cu := pairing_tendsto cF (fun i => (uConv i).comp hk.tendsto_atTop)
  have cr := rConv.comp hk.tendsto_atTop
  have eq : pairing a t₀=1 := by
    have hL : Tendsto (fun n => pairing (F (k n)) (t (k n))+
        r (k n)*pairing (F (k n)) (u (k n))) atTop (𝓝 (pairing a t₀)) := by
      simpa using ct.add (cr.mul cu)
    have hR : Tendsto (fun n => pairing (F (k n)) (t (k n))+
        r (k n)*pairing (F (k n)) (u (k n))) atTop (𝓝 1) :=
      (tendsto_congr' (.of_forall (fun n => fmain (k n)))).2 tendsto_const_nhds
    exact tendsto_nhds_unique hL hR
  refine ⟨rowFunctional a,eq,?_,?_⟩
  · intro j
    exact le_of_tendsto_of_tendsto
      (pairing_tendsto cF (fun i => (xConv j i).comp hk.tendsto_atTop)).abs
      tendsto_const_nhds (.of_forall (fun n => fX (k n) j))
  · intro j
    rw [map_sub]
    exact sub_nonpos.mpr (le_of_tendsto_of_tendsto
      (pairing_tendsto cF (fun i => (vConv j i).comp hk.tendsto_atTop)) cu
      (.of_forall (fun n => fother (k n) j)))

#print axioms finite_cross_offset_extract_witness

/-- A convergent large-ratio sequence with five fixed labeled short classes
of size at most six already has at most 25 points. The norms may vary. -/
theorem five_class_varying_norm_convergent_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 5 → Fin 3 → ℝ) (R₀ : Fin 5 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 5), I i → Fin 3 → ℝ)
    (X₀ : ∀ i : Fin 5, I i → Fin 3 → ℝ)
    (size : ∀ i, Fintype.card (I i)≤6)
    (Rcv : ∀ i j, Tendsto (fun n => R n i j) atTop (𝓝 (R₀ i j)))
    (Xcv : ∀ i (p : I i) j, Tendsto (fun n => X n i p j) atTop (𝓝 (X₀ i p j)))
    (unit : ∀ n i (p q : I i), p≠q → ‖T n (X n i p-X n i q)‖=1)
    (long : ∀ n i j, i≠j → ‖T n (R n i-R n j)‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖T n ((R n i-R n j)+r n • (X n i p-X n j q))‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let V (n : ℕ) := fiveUnitVectors I (R n) (X n)
  let V₀ := fiveUnitVectors I R₀ X₀
  have cv (j : FiveUnitIndex I) (i : Fin 3) :
      Tendsto (fun n => V n j i) atTop (𝓝 (V₀ j i)) := by
    cases j with
    | inl p => exact (Rcv _ _).sub (Rcv _ _)
    | inr p => exact (Xcv _ _ _).sub (Xcv _ _ _)
  have uv (n : ℕ) (j : FiveUnitIndex I) : ‖T n (V n j)‖=1 := by
    cases j with
    | inl p => exact long n _ _ p.property
    | inr p => exact unit n _ _ _ p.2.property
  obtain ⟨f,fb,fs⟩ := finite_unit_directions_extract_supports T axes V V₀ cv uv
  have gw (k : FiveCrossIndex I) :
      ∃ g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, g (R₀ k.1.val.1-R₀ k.1.val.2)=1 ∧
      (∀ j, |g (V₀ j)|≤1) ∧
      ∀ p : I k.1.val.1, ∀ q : I k.1.val.2,
        g ((X₀ k.1.val.1 p-X₀ k.1.val.2 q)-
          (X₀ k.1.val.1 k.2.1-X₀ k.1.val.2 k.2.2))≤0 := by
    let i := k.1.val.1
    let j := k.1.val.2
    let t (n : ℕ) := R n i-R n j
    let u (n : ℕ) := X n i k.2.1-X n j k.2.2
    let Z (n : ℕ) (p : I i × I j) := X n i p.1-X n j p.2
    obtain ⟨g,gt,gV,gM⟩ := finite_cross_offset_extract_witness T axes V V₀ cv uv
      t u (R₀ i-R₀ j) (X₀ i k.2.1-X₀ j k.2.2)
      (fun q => (Rcv i q).sub (Rcv j q)) (fun q => (Xcv i _ q).sub (Xcv j _ q))
      Z (fun p => X₀ i p.1-X₀ j p.2)
      (fun p q => (Xcv i p.1 q).sub (Xcv j p.2 q)) r rPos rCv
      (fun n => cross n i j k.1.property _ _)
      (fun n p => (cross n i j k.1.property p.1 p.2).le)
    exact ⟨g,gt,gV,fun p q => gM (p,q)⟩
  choose g gs gb gm using gw
  have dim : Module.finrank ℝ (Fin 3 → ℝ)=3 := by simp
  exact five_class_count_from_finite_witnesses dim I R₀ X₀ size (fun j => rowFunctional (f j)) fb fs g gb gs gm

#print axioms five_class_varying_norm_convergent_le_twenty_five

/-- No coordinate convergence assumption remains: a uniform chart bound
gives a simultaneous finite subsequence. -/
theorem five_class_varying_norm_bounded_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 5 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 5), I i → Fin 3 → ℝ)
    (size : ∀ i, Fintype.card (I i)≤6)
    (M : ℝ) (RB : ∀ n i j, |R n i j|≤M) (XB : ∀ n i (p : I i) j, |X n i p j|≤M)
    (unit : ∀ n i (p q : I i), p≠q → ‖T n (X n i p-X n i q)‖=1)
    (long : ∀ n i j, i≠j → ‖T n (R n i-R n j)‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖T n ((R n i-R n j)+r n • (X n i p-X n j q))‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  let J := (Fin 5 ⊕ (Σ i : Fin 5,I i)) × Fin 3
  let U (n : ℕ) (j : J) : ℝ :=
    match j.1 with
    | Sum.inl i => R n i j.2
    | Sum.inr ⟨i,p⟩ => X n i p j.2
  have Ub (n : ℕ) (j : J) : U n j ∈ Set.Icc (-M) M := by
    obtain ⟨j,k⟩ := j
    cases j with
    | inl i => exact abs_le.mp (RB n i k)
    | inr v => exact abs_le.mp (XB n v.1 v.2 k)
  obtain ⟨V,_,k,km,c⟩ := finite_coordinate_subsequence U (fun _ => -M) (fun _ => M) Ub
  exact five_class_varying_norm_convergent_le_twenty_five (fun n => T (k n))
    (fun n => axes (k n)) I (fun n => R (k n)) (fun i j => V (Sum.inl i,j))
    (fun n => X (k n)) (fun i p j => V (Sum.inr ⟨i,p⟩,j)) size
    (fun i j => c (Sum.inl i,j)) (fun i p j => c (Sum.inr ⟨i,p⟩,j))
    (fun n => unit (k n)) (fun n => long (k n))
    (fun n => r (k n)) (fun n => rPos (k n)) (rCv.comp km.tendsto_atTop)
    (fun n => cross (k n))

#print axioms five_class_varying_norm_bounded_le_twenty_five
theorem determinant_coordinate_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (v : I → ℝ) (hd : M.det ≠ 0)
    (hmax : ∀ i, |(M.updateCol i v).det|≤|M.det|) :
    ∃ x : I → ℝ, M *ᵥ x = v ∧ ∀ i, |x i|≤1 := by
  let x := M.det⁻¹ • Matrix.cramer M v
  refine ⟨x, ?_, ?_⟩
  · dsimp [x]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro i
    change |M.det⁻¹ * (M.updateCol i v).det| ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hd)).mpr (by simpa only [one_mul] using hmax i)


theorem bounded_basis_for_finite_vectors
    {I : Type*} [Fintype I] [DecidableEq I]
    (D : Finset (I → ℝ)) (B : Matrix I I ℝ)
    (hB : B.det ≠ 0) (hcol : ∀ j, (fun i => B i j) ∈ D) :
    ∃ M : Matrix I I ℝ, M.det ≠ 0 ∧ (∀ j, (fun i => M i j) ∈ D) ∧
      ∀ v ∈ D, ∃ x : I → ℝ, M *ᵥ x=v ∧ ∀ i, |x i|≤1 := by
  classical
  let colMatrix (s : I → {v : I → ℝ // v∈D}) : Matrix I I ℝ :=
    Matrix.of (fun i j => (s j).val i)
  let b : I → {v : I → ℝ // v∈D} := fun j => ⟨fun i => B i j, hcol j⟩
  have hb : colMatrix b=B := by ext i j; rfl
  obtain ⟨m,_,hm⟩ := (Finset.univ : Finset (I → {v : I → ℝ // v∈D})).exists_max_image
    (fun s => |(colMatrix s).det|) ⟨b,Finset.mem_univ _⟩
  have hD : (colMatrix m).det ≠ 0 := by
    intro h
    have H := hm b (Finset.mem_univ _)
    rw [hb,h,abs_zero] at H
    exact (not_le_of_gt (abs_pos.mpr hB)) H
  refine ⟨colMatrix m,hD,fun j => (m j).property, ?_⟩
  intro v hv
  apply determinant_coordinate_bound (colMatrix m) v hD
  intro j
  let s := Function.update m j ⟨v,hv⟩
  have hs : colMatrix s=(colMatrix m).updateCol j v := by
    ext i k
    by_cases h : k=j
    · subst k
      simp [s,colMatrix]
    · simp [s,colMatrix,Matrix.updateCol_ne h, Function.update_of_ne h]
  simpa only [hs] using hm s (Finset.mem_univ _)


theorem support_coordinates_of_linearMap
    {I : Type*} [Fintype I] (M : Matrix I I ℝ)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    f (M *ᵥ x)=∑ i, x i * f (fun j => M j i) := by
  rw [Matrix.mulVec_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : Mᵀ i = (fun j => M j i) := rfl
  simp only [op_smul_eq_smul, map_smul, smul_eq_mul, hi]

theorem bounded_coordinates_with_supports
    {I : Type*} [Fintype I] [DecidableEq I]
    (D : Finset (I → ℝ)) (B : Matrix I I ℝ)
    (hB : B.det ≠ 0) (hcol : ∀ j, (fun i => B i j) ∈ D) :
    ∃ C : {v : I → ℝ // v ∈ D} → I → ℝ,
      ∃ F : ((I → ℝ) →ₗ[ℝ] ℝ) → I → ℝ,
      (∀ v i, |C v i|≤1) ∧
      (∀ f, (∀ v ∈ D, |f v|≤1) → ∀ i, |F f i|≤1) ∧
      (∀ f v, f v.val = ∑ i, C v i * F f i) := by
  classical
  obtain ⟨M,_,hMc,hM⟩ := bounded_basis_for_finite_vectors D B hB hcol
  have hc (v : {v : I → ℝ // v ∈ D}) := hM v.val v.property
  choose C hCv hC using hc
  refine ⟨C,(fun f i => f (fun j => M j i)),hC, ?_, ?_⟩
  · exact fun f hf i => hf _ (hMc i)
  · intro f v
    rw [← hCv v, support_coordinates_of_linearMap]


theorem initial_basis_from_full_span
    {n : ℕ} (D : Finset (Fin n → ℝ))
    (hspan : Submodule.span ℝ (D : Set (Fin n → ℝ)) = ⊤) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧
      ∀ j, (fun i => B i j) ∈ D := by
  classical
  have hdim : Module.finrank ℝ (Submodule.span ℝ (D : Set (Fin n → ℝ)))=n := by
    rw [hspan, finrank_top, Module.finrank_pi]
    simp
  have hh := Submodule.exists_fun_fin_finrank_span_eq ℝ (D : Set (Fin n → ℝ))
  rw [hdim] at hh
  obtain ⟨v,hv,_,hli⟩ := hh
  have hv' : ∀ i, v i ∈ D := by simpa only [Finset.mem_coe] using hv
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => v j i)
  have hli' : LinearIndependent ℝ B.col := hli
  exact ⟨B,(B.isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hli')).ne_zero,hv'⟩


/-- A finite set of vectors in the unit ball admits a chart whose axes
are in the ball and whose coordinates on those vectors lie in [-1,1]. -/
theorem chart_for_finite_unit_ball_vectors
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (S : Finset E) (SB : ∀ x∈S, ‖x‖≤1) :
    ∃ T : (Fin 3 → ℝ) →ₗ[ℝ] E, (∀ i, ‖T (Pi.single i 1)‖≤1) ∧
      ∀ x∈S, ∃ c : Fin 3 → ℝ, T c=x ∧ ∀ i, |c i|≤1 := by
  classical
  let B := (Module.finBasis ℝ E).reindex (finCongr dim)
  let ξ (i : Fin 3) := (1+‖B i‖)⁻¹
  have xiPos (i : Fin 3) : 0<ξ i := inv_pos.mpr (by linarith [norm_nonneg (B i)])
  let U := S ∪ Finset.univ.image (fun i => ξ i • B i)
  have UB (x) (hx : x∈U) : ‖x‖≤1 := by
    rcases Finset.mem_union.mp hx with hS|hB
    · exact SB x hS
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (xiPos i)]
      change (1+‖B i‖)⁻¹ * ‖B i‖≤1
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ (by linarith [norm_nonneg (B i)])).mpr (by linarith)
  let D := U.image B.equivFun
  have coordAx (i : Fin 3) : B.equivFun (ξ i • B i)=ξ i • Pi.single i 1 := by
    rw [map_smul]
    congr 1
    ext j
    simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  have ax (i : Fin 3) : Pi.single i (1:ℝ)∈Submodule.span ℝ (D : Set (Fin 3 → ℝ)) := by
    have mem : B.equivFun (ξ i • B i)∈D := Finset.mem_image.mpr
      ⟨_,Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),rfl⟩
    have inside : B.equivFun (ξ i • B i)∈Submodule.span ℝ (D : Set (Fin 3→ℝ)) :=
      Submodule.subset_span mem
    rw [coordAx] at inside
    have H := (Submodule.span ℝ (D : Set (Fin 3→ℝ))).smul_mem (ξ i)⁻¹ inside
    rwa [smul_smul,inv_mul_cancel₀ (xiPos i).ne',one_smul] at H
  have span : Submodule.span ℝ (D : Set (Fin 3→ℝ))=⊤ := by
    apply top_unique
    intro z _
    have eq : (∑ i : Fin 3, z i • Pi.single i (1:ℝ))=z := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    rw [←eq]
    exact (Submodule.span ℝ (D : Set (Fin 3→ℝ))).sum_mem
      (fun i _ => (Submodule.span ℝ (D : Set (Fin 3→ℝ))).smul_mem (z i) (ax i))
  obtain ⟨C,Cdet,CD⟩ := initial_basis_from_full_span D span
  obtain ⟨M,_,MD,coords⟩ := bounded_basis_for_finite_vectors D C Cdet CD
  let T := B.equivFun.symm.toLinearMap.comp M.mulVecLin
  refine ⟨T,?_,?_⟩
  · intro i
    obtain ⟨x,hx,H⟩ := Finset.mem_image.mp (MD i)
    have eq : T (Pi.single i 1)=x := by
      change B.equivFun.symm (M *ᵥ Pi.single i 1)=x
      change B.equivFun x=M.col i at H
      rw [Matrix.mulVec_single_one,←H]
      exact B.equivFun.symm_apply_apply x
    exact eq.symm ▸ UB x hx
  · intro x hx
    have inside : B.equivFun x∈D := Finset.mem_image.mpr
      ⟨x,Finset.mem_union.mpr (Or.inl hx),rfl⟩
    obtain ⟨c,H,cB⟩ := coords _ inside
    refine ⟨c,?_,cB⟩
    change B.equivFun.symm (M *ᵥ c)=x
    rw [H,LinearEquiv.symm_apply_apply]

#print axioms chart_for_finite_unit_ball_vectors

/-- The complete five-class large-ratio sequence branch, for arbitrary
three-dimensional norms and fixed class sizes at most six. -/
theorem five_class_varying_norm_sequence_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] (dim : ∀ n, Module.finrank ℝ (E n)=3)
    (I : Fin 5 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ∀ n, Fin 5 → E n) (X : ∀ n i, I i → E n)
    (size : ∀ i, Fintype.card (I i)≤6)
    (RB : ∀ n i, ‖R n i‖≤1) (XB : ∀ n i (p : I i), ‖X n i p‖≤1)
    (unit : ∀ n i (p q : I i), p≠q → ‖X n i p-X n i q‖=1)
    (long : ∀ n i j, i≠j → ‖R n i-R n j‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖(R n i-R n j)+r n • (X n i p-X n j q)‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let J := Σ i : Fin 5, I i
  let S (n : ℕ) : Finset (E n) := Finset.univ.image (R n) ∪
    Finset.univ.image (fun p : J => X n p.1 p.2)
  have SB (n) (x : E n) (h : x∈S n) : ‖x‖≤1 := by
    rcases Finset.mem_union.mp h with H|H
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp H
      exact RB n i
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp H
      exact XB n _ _
  have charts (n : ℕ) := chart_for_finite_unit_ball_vectors (dim n) (S n) (SB n)
  choose T axes fit using charts
  have chooseR (n : ℕ) (i : Fin 5) : ∃ v : Fin 3 → ℝ, T n v=R n i ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have chooseX (n : ℕ) (i : Fin 5) (p : I i) : ∃ v : Fin 3 → ℝ, T n v=X n i p ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨i,p⟩,Finset.mem_univ _,rfl⟩)))
  choose RC rMap rcBound using chooseR
  choose XC xMap xcBound using chooseX
  exact five_class_varying_norm_bounded_le_twenty_five T axes I RC XC size 1 rcBound xcBound
    (fun n i p q ne => by simpa only [map_sub,xMap] using unit n i p q ne)
    (fun n i j ne => by simpa only [map_sub,rMap] using long n i j ne)
    r rPos rCv (fun n i j ne p q => by
      simpa only [map_add,map_smul,map_sub,rMap,xMap] using cross n i j ne p q)

#print axioms five_class_varying_norm_sequence_le_twenty_five

/-- A labeled configuration with all short lengths scaled to one in
offset coordinates, and with unscaled long length one. -/
structure FiveClassConfig (s : Fin 5 → Fin 6) where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E=3
  r : ℝ
  rPos : 0<r
  R : Fin 5 → E
  X : ∀ i : Fin 5, Fin ((s i).val+1) → E
  RB : ∀ i, ‖R i‖≤1
  XB : ∀ i p, ‖X i p‖≤1
  unit : ∀ i (p q : Fin ((s i).val+1)), p≠q → ‖X i p-X i q‖=1
  long : ∀ i j, i≠j → ‖R i-R j‖=1
  cross : ∀ i j, i≠j → ∀ p : Fin ((s i).val+1), ∀ q : Fin ((s j).val+1),
    ‖(R i-R j)+r • (X i p-X j q)‖=1

attribute [instance] FiveClassConfig.normed FiveClassConfig.space FiveClassConfig.finite

theorem five_class_profile_has_uniform_threshold (s : Fin 5 → Fin 6) :
    ∃ ε : ℝ, 0<ε ∧ ∀ C : FiveClassConfig s, C.r<ε →
      ∑ i : Fin 5, ((s i).val+1)≤25 := by
  classical
  by_contra! N
  have each (n : ℕ) : ∃ C : FiveClassConfig s, C.r<1/((n:ℝ)+1) ∧
      25<∑ i : Fin 5, ((s i).val+1) := N _ (by positivity)
  choose C small bad using each
  have rCv : Tendsto (fun n => (C n).r) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (C n).rPos.le) (fun n => (small n).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
  let I (i : Fin 5) := Fin ((s i).val+1)
  have size (i : Fin 5) : Fintype.card (I i)≤6 := by
    simp only [I,Fintype.card_fin]
    omega
  let e (n : ℕ) := (C n).E
  letI (n : ℕ) : NormedAddCommGroup (e n) := (C n).normed
  letI (n : ℕ) : NormedSpace ℝ (e n) := (C n).space
  letI (n : ℕ) : FiniteDimensional ℝ (e n) := (C n).finite
  have H := five_class_varying_norm_sequence_le_twenty_five (E := e) (fun n => (C n).dim)
    I (fun n => (C n).R) (fun n => (C n).X) size
    (fun n => (C n).RB) (fun n => (C n).XB) (fun n => (C n).unit) (fun n => (C n).long)
    (fun n => (C n).r) (fun n => (C n).rPos) rCv (fun n => (C n).cross)
  exact (not_le_of_gt (bad 0)) (by simpa [I] using H)

/-- One positive threshold works for all five-class size profiles and
all 3D real norms. -/
theorem five_class_sizes_at_most_six_uniform_threshold :
    ∃ ε : ℝ, 0<ε ∧ ∀ (s : Fin 5 → Fin 6) (C : FiveClassConfig s), C.r<ε →
      ∑ i : Fin 5, ((s i).val+1)≤25 := by
  classical
  choose ε ep H using five_class_profile_has_uniform_threshold
  obtain ⟨j,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5 → Fin 6))
    ε Finset.univ_nonempty
  exact ⟨ε j,ep j,fun s C h => H s C (h.trans_le (least s (Finset.mem_univ _)))⟩

#print axioms five_class_sizes_at_most_six_uniform_threshold

/-- For sufficiently large ratios, a 3D two-distance configuration with
exactly five nonempty short classes of size at most six has at most 25
points. This version takes the actual point coordinates. -/
theorem five_short_classes_large_ratio_le_twenty_five :
    ∃ ε : ℝ, 0<ε ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 →
      ∀ (s : Fin 5 → Fin 6) (Z : ∀ i : Fin 5, Fin ((s i).val+1) → E)
       (r : ℝ), 0<r → r<ε →
       (∀ i (p q : Fin ((s i).val+1)), p≠q → ‖Z i p-Z i q‖=r) →
       (∀ i j, i≠j → ∀ p q, ‖Z i p-Z j q‖=1) →
       ∑ i : Fin 5, ((s i).val+1)≤25 := by
  obtain ⟨ε,ep,H⟩ := five_class_sizes_at_most_six_uniform_threshold
  refine ⟨ε,ep,?_⟩
  intro E _ _ _ dim s Z r rp small short long
  let R (i : Fin 5) := Z i 0-Z 0 0
  let X (i : Fin 5) (p : Fin ((s i).val+1)) := r⁻¹ • (Z i p-Z i 0)
  have RB (i : Fin 5) : ‖R i‖≤1 := by
    by_cases h : i=0
    · subst i; simp [R]
    · exact (long i 0 h 0 0).le
  have XB (i : Fin 5) (p : Fin ((s i).val+1)) : ‖X i p‖≤1 := by
    by_cases h : p=0
    · subst p; simp [X]
    · change ‖r⁻¹ • (Z i p-Z i 0)‖≤1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p 0 h,
        inv_mul_cancel₀ rp.ne']
  have XU (i : Fin 5) (p q : Fin ((s i).val+1)) (ne : p≠q) : ‖X i p-X i q‖=1 := by
    have EQ : X i p-X i q=r⁻¹ • (Z i p-Z i q) := by dsimp [X]; module
    rw [EQ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p q ne,
      inv_mul_cancel₀ rp.ne']
  have RL (i j : Fin 5) (ne : i≠j) : ‖R i-R j‖=1 := by
    have EQ : R i-R j=Z i 0-Z j 0 := by dsimp [R]; abel
    rw [EQ]
    exact long i j ne 0 0
  have C (i j : Fin 5) (ne : i≠j) (p : Fin ((s i).val+1)) (q : Fin ((s j).val+1)) :
      ‖(R i-R j)+r • (X i p-X j q)‖=1 := by
    have EQ : (R i-R j)+r • (X i p-X j q)=Z i p-Z j q := by
      dsimp [R,X]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,one_smul]
      abel
    rw [EQ]
    exact long i j ne p q
  let A : FiveClassConfig s :=
    { E := E
      dim := dim
      r := r
      rPos := rp
      R := R
      X := X
      RB := RB
      XB := XB
      unit := XU
      long := RL
      cross := C }
  exact H s A small

#print axioms five_short_classes_large_ratio_le_twenty_five
end SWFive
end TruthMines.FewDistances.LargeRatio
