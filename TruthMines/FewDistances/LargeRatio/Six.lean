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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
open scoped BigOperators

open Finset
open Filter Topology Matrix
namespace TruthMines.FewDistances.LargeRatio
namespace SWSix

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
    ∀ S : Finset (Fin 4), 2≤S.card → 2≤(Sᶜ).card →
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

/-- If t is a positive convex combination of a spanning collection of
face generators, every linear witness at t agrees on the full space. -/
theorem positive_face_combination_gives_unique_witness
    {J E : Type*} [Fintype J] [AddCommGroup E] [Module ℝ E]
    (P : J → E) (w : J → ℝ) (t : E) (hw : ∀ j,0<w j) (mass : ∑ j,w j=1)
    (eq : ∑ j,w j • P j=t) (span : Submodule.span ℝ (Set.range P)=⊤)
    (f g : E →ₗ[ℝ] ℝ) (ft : f t=1) (gt : g t=1)
    (fb : ∀ j,f (P j)≤1) (gb : ∀ j,g (P j)≤1) : f=g := by
  have values (h : E →ₗ[ℝ] ℝ) (ht : h t=1) (hb : ∀ j,h (P j)≤1) (i : J) : h (P i)=1 := by
    classical
    have H := congrArg h eq
    simp only [map_sum,map_smul,smul_eq_mul,ht] at H
    have sum : ∑ j,w j*(1-h (P j))=0 := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mass,H,sub_self]
    have le : w i*(1-h (P i))≤∑ j,w j*(1-h (P j)) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sub_nonneg.mpr (hb j)))
        (Finset.mem_univ i)
    rw [sum] at le
    have K : w i*(1-h (P i))=0 := le.antisymm (mul_nonneg (hw i).le (sub_nonneg.mpr (hb i)))
    have Q := (mul_eq_zero.mp K).resolve_left (hw i).ne'
    linarith
  have H : Submodule.span ℝ (Set.range P) ≤ LinearMap.ker (f-g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    simp [LinearMap.mem_ker,values f ft fb j,values g gt gb j]
  ext z
  have hz := H (show z∈Submodule.span ℝ (Set.range P) by rw [span]; trivial)
  simpa [LinearMap.mem_ker,sub_eq_zero] using hz

/-- In the fixed limit, any long direction lying in the square's plane
already forbids four short offsets: its norming witnesses cannot all
maximize at the requested corners. -/
theorem planar_equilateral_four_cross_support_impossible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E≤2) (A : Fin 4 → E) (t : E)
    (unit : ∀ i j, i≠j → ‖A i-A j‖=1)
    (W : ∀ i, ∃ f : E →ₗ[ℝ] ℝ, f t=1 ∧ ∀ j, f (A j-A i)≤0) : False := by
  obtain ⟨i,j,k,l,hij,hkl,hik,hil,hjk,hjl,eq⟩ :=
    equilateral_four_has_bisecting_diagonals dim A unit
  let u := A k-A i
  let v := A l-A i
  have hu : ‖u‖=1 := unit k i hik.symm
  have hv : ‖v‖=1 := unit l i hil.symm
  have up : u+v=A j-A i := by dsimp [u,v]; linear_combination (norm := module) -eq
  have um : u-v=A k-A l := by dsimp [u,v]; abel
  obtain ⟨⟨x,y⟩,chosen⟩ := square_spans_two_dimensional_space dim hu hv
    (by rw [up]; exact unit _ _ hij.symm) (by rw [um]; exact unit _ _ hkl) t
  change x • u+y • v=t at chosen
  have KU : A j-A l=u := by dsimp [u]; linear_combination (norm := module) eq
  have KV : A j-A k=v := by dsimp [v]; linear_combination (norm := module) eq
  have close (a b c : Fin 4) (α β : ℝ) (ap : 0≤α) (bp : 0≤β)
      (H : t=α • (A b-A a)+β • (A c-A a)) : False := by
    obtain ⟨f,ft,F⟩ := W a
    have bound := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ap (F b))
      (mul_nonpos_of_nonneg_of_nonpos bp (F c))
    rw [H,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ft
    linarith
  rcases le_total 0 x with xp|xn <;> rcases le_total 0 y with yp|yn
  · exact close i k l x y xp yp chosen.symm
  · apply close l j i x (-y) xp (neg_nonneg.mpr yn)
    rw [KU,←chosen]
    dsimp [v]
    module
  · apply close k i j (-x) y (neg_nonneg.mpr xn) yp
    rw [KV,←chosen]
    dsimp [u]
    module
  · apply close j l k (-x) (-y) (neg_nonneg.mpr xn) (neg_nonneg.mpr yn)
    rw [←chosen]
    have K : A l-A j= -u := by rw [←KU]; abel
    have L : A k-A j= -v := by rw [←KV]; abel
    rw [K,L]
    module

#print axioms positive_face_combination_gives_unique_witness
#print axioms planar_equilateral_four_cross_support_impossible
theorem six_classes_le_twenty_five_of_four_confined
    (s t : Fin 3 → ℕ) (A B : Finset (Fin 3))
    (hs : ∀ i, s i≤6) (ht : ∀ i, t i≤6)
    (hfour : 4≤A.card+B.card)
    (hAs : ∀ i∈A, s i≤4) (hBt : ∀ i∈B, t i≤4)
    (hA2 : ∀ i∈A, ∀ j∈A, i≠j → s i≤3)
    (hB2 : ∀ i∈B, ∀ j∈B, i≠j → t i≤3) :
    (∑ i, s i)+(∑ i, t i)≤25 := by
  classical
  have bound (v : Fin 3→ℕ) (C : Finset (Fin 3)) (hv : ∀ i, v i≤6)
      (hc : ∀ i∈C, v i≤4) (hc2 : ∀ i∈C, ∀ j∈C, i≠j → v i≤3) :
      (∑ i, v i) ≤ (if 2≤C.card then 3 else 4)*C.card + 6*(3-C.card) := by
    have B1 : ∑ i∈C, v i ≤ (if 2≤C.card then 3 else 4)*C.card := by
      rw [Nat.mul_comm]
      calc
        _ ≤ ∑ _ ∈ C, (if 2≤C.card then 3 else 4) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases h : 2≤C.card
          · rw [if_pos h]
            have hs : 1 < C.card := h
            obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hs
            by_cases ee : i=j
            · exact hc2 i hi k hk (fun h => hjk (ee.symm.trans h))
            · exact hc2 i hi j hj ee
          · rw [if_neg h]
            exact hc i hi
        _ = _ := by simp
    have B2 : ∑ i∈Cᶜ, v i ≤ 6*(3-C.card) := by
      calc
        _ ≤ ∑ _ ∈ Cᶜ, (6:ℕ) := Finset.sum_le_sum (fun i _ => hv i)
        _ = _ := by simp [Finset.card_compl,Nat.mul_comm]
    have R := add_le_add B1 B2
    rwa [Finset.sum_add_sum_compl] at R
  have a := bound s A hs hAs hA2
  have b := bound t B ht hBt hB2
  have Ab : A.card≤3 := Finset.card_le_univ _
  have Bb : B.card≤3 := Finset.card_le_univ _
  split at a <;> split at b <;> omega


universe uClass

theorem unique_cross_witness_locks_offsets
    {I J E : Type*} [Nonempty I] [Nonempty J] [AddCommGroup E] [Module ℝ E]
    (X : I → E) (Y : J → E) (t : E) (S : Set E)
    (h : E →ₗ[ℝ] ℝ)
    (unique : ∀ f : E →ₗ[ℝ] ℝ, f t=1 → (∀ z∈S, |f z|≤1) → f=h)
    (W : LongCrossWitness X Y t S) :
    (∀ i j,h (X i-X j)=0) ∧ (∀ i j,h (Y i-Y j)=0) := by
  let a : I := Classical.choice inferInstance
  let b : J := Classical.choice inferInstance
  have all (i : I) (j : J) (i' : I) (j' : J) :
      h ((X i'-Y j')-(X i-Y j))≤0 := by
    obtain ⟨f,ft,fs,Wf⟩ := W i j
    rw [unique f ft fs] at Wf
    exact Wf i' j'
  constructor
  · intro i j
    have A := all i b j b
    have B := all j b i b
    rw [sub_sub_sub_cancel_right,map_sub] at A B
    rw [map_sub]
    linarith
  · intro i j
    have A := all a i a j
    have B := all a j a i
    rw [show (X a-Y j)-(X a-Y i)=Y i-Y j by abel,map_sub] at A
    rw [show (X a-Y i)-(X a-Y j)=Y j-Y i by abel,map_sub] at B
    rw [map_sub]
    linarith

theorem locked_class_card_le_four
    {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℝ E) (dim : Module.finrank ℝ L≤2)
    (X : I → E) (locks : ∀ i j, X i-X j∈L)
    (unit : ∀ i j, i≠j → ‖X i-X j‖=1) : Fintype.card I≤4 := by
  let a : I := Classical.choice inferInstance
  let P (i : I) : L := ⟨X i-X a,locks i a⟩
  apply planar_equilateral_card_le_four dim P 1 (by norm_num)
  intro i j k
  change ‖(X i-X a)-(X j-X a)‖=1
  convert unit i j k using 2 <;> abel

theorem locked_class_card_le_three_of_same_plane_witness
    {I J E : Type*} [Fintype I] [Nonempty I] [Nonempty J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℝ E) (dim : Module.finrank ℝ L≤2)
    (X : I → E) (Y : J → E) (t : E) (ht : t∈L)
    (locks : ∀ i j, X i-X j∈L) (unit : ∀ i j, i≠j → ‖X i-X j‖=1)
    (S : Set E) (W : LongCrossWitness X Y t S) : Fintype.card I≤3 := by
  by_contra! big
  let e : Fin 4 → I := (Fintype.equivFin I).symm ∘ Fin.castLE big
  have ei : Function.Injective e :=
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective big)
  let a : I := Classical.choice inferInstance
  let b : J := Classical.choice inferInstance
  let P (i : Fin 4) : L := ⟨X (e i)-X a,locks _ _⟩
  have U (i j : Fin 4) (ne : i≠j) : ‖P i-P j‖=1 := by
    change ‖(X (e i)-X a)-(X (e j)-X a)‖=1
    convert unit _ _ (ei.ne ne) using 2 <;> abel
  apply planar_equilateral_four_cross_support_impossible dim P ⟨t,ht⟩ U
  intro i
  obtain ⟨f,hf,_,H⟩ := W (e i) b
  refine ⟨f.comp L.subtype,hf,?_⟩
  intro j
  have K := H (e j) b
  change f ((X (e j)-X a)-(X (e i)-X a))≤0
  rw [show (X (e j)-X a)-(X (e i)-X a)=(X (e j)-Y b)-(X (e i)-Y b) by abel]
  exact K

/-- Six fixed-limit classes in two distinct layers, with four marked
vertices whose incident cross edges have the common unique face witness. -/
theorem six_fixed_face_classes_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I J : Fin 3 → Type*) [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
    [∀ i, Nonempty (I i)] [∀ j, Nonempty (J j)]
    (A B : Fin 3 → E) (X : ∀ i,I i → E) (Y : ∀ j,J j → E)
    (S : Set E) (h : E →ₗ[ℝ] ℝ) (rank : Module.finrank ℝ h.ker≤2)
    (a b : Finset (Fin 3)) (four : 4≤a.card+b.card)
    (XA : ∀ i (p q : I i), p≠q → ‖X i p-X i q‖=1)
    (YB : ∀ i (p q : J i), p≠q → ‖Y i p-Y i q‖=1)
    (sa : ∀ i,Fintype.card (I i)≤6) (sb : ∀ j,Fintype.card (J j)≤6)
    (layerA : ∀ i j,h (A i-A j)=0) (layerB : ∀ i j,h (B i-B j)=0)
    (cross : ∀ i j, LongCrossWitness (X i) (Y j) (A i-B j) S)
    (intraA : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (A i-A j) S)
    (intraB : ∀ i j,i≠j → LongCrossWitness (Y i) (Y j) (B i-B j) S)
    (markA : ∀ i∈a, ∃ j, ∀ f : E →ₗ[ℝ] ℝ,
      f (A i-B j)=1 → (∀ z∈S, |f z|≤1) → f=h)
    (markB : ∀ j∈b, ∃ i, ∀ f : E →ₗ[ℝ] ℝ,
      f (A i-B j)=1 → (∀ z∈S, |f z|≤1) → f=h) :
    (∑ i,Fintype.card (I i))+(∑ j,Fintype.card (J j))≤25 := by
  have la (i) (hi : i∈a) (p q : I i) : X i p-X i q∈h.ker := by
    obtain ⟨j,U⟩ := markA i hi
    exact (unique_cross_witness_locks_offsets _ _ _ _ h U (cross i j)).1 p q
  have lb (j) (hj : j∈b) (p q : J j) : Y j p-Y j q∈h.ker := by
    obtain ⟨i,U⟩ := markB j hj
    exact (unique_cross_witness_locks_offsets _ _ _ _ h U (cross i j)).2 p q
  exact six_classes_le_twenty_five_of_four_confined _ _ a b sa sb four
    (fun i hi => locked_class_card_le_four _ rank _ (la i hi) (XA i))
    (fun j hj => locked_class_card_le_four _ rank _ (lb j hj) (YB j))
    (fun i hi j _ ne => locked_class_card_le_three_of_same_plane_witness _ rank _ _
      (A i-A j) (layerA i j) (la i hi) (XA i) S (intraA i j ne))
    (fun i hi j _ ne => locked_class_card_le_three_of_same_plane_witness _ rank _ _
      (B i-B j) (layerB i j) (lb i hi) (YB i) S (intraB i j ne))

#print axioms six_fixed_face_classes_le_twenty_five

/-- Interior of the projected hull is enough to lock the fixed-limit
support, without any moving face or rank-stability hypothesis. -/
theorem interior_projected_face_unique_support
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E) (L : (ℝ×ℝ) →ₗ[ℝ] E) (G : Set (ℝ×ℝ)) (x : ℝ×ℝ)
    (inter : x∈interior (convexHull ℝ G))
    (span : Submodule.span ℝ (insert p (LinearMap.range L : Set E))=⊤)
    (f g : E →ₗ[ℝ] ℝ)
    (fx : f (p+L x)=1) (gx : g (p+L x)=1)
    (fb : ∀ z∈G, f (p+L z)≤1)
    (gb : ∀ z∈G, g (p+L z)≤1) : f=g := by
  have flat (h : E →ₗ[ℝ] ℝ) (hx : h (p+L x)=1) (hb : ∀ z∈G,h (p+L z)≤1) :
      h p=1 ∧ ∀ z, h (L z)=0 := by
    let K : Set (ℝ×ℝ) := {z | h (p+L z)≤1}
    have cv : Convex ℝ K := by
      intro z hz w hw a b ha hbb hab
      change h (p+L z)≤1 at hz
      change h (p+L w)≤1 at hw
      change h (p+L (a • z+b • w))≤1
      simp only [map_add,map_smul,smul_eq_mul] at hz hw ⊢
      nlinarith [mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left hw hbb,
        congrArg (fun t : ℝ => t*h p) hab]
    have subset : convexHull ℝ G⊆K := convexHull_min hb cv
    obtain ⟨δ,δp,nb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inter)
    have zero (z : ℝ×ℝ) : h (L z)=0 := by
      let d := δ/(1+‖z‖)
      have dp : 0<d := div_pos δp (by linarith [norm_nonneg z])
      have near : d*‖z‖<δ := by
        dsimp [d]
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith [norm_nonneg z])]
        nlinarith
      have H1 : x+d • z∈Metric.ball x δ := by
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
        exact near
      have H2 : x-d • z∈Metric.ball x δ := by
        rw [Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
        exact near
      have K1 := subset (nb H1)
      have K2 := subset (nb H2)
      change h (p+L (x+d • z))≤1 at K1
      change h (p+L (x-d • z))≤1 at K2
      simp only [map_add,map_sub,map_smul,smul_eq_mul] at hx K1 K2
      have Q : d*h (L z)=0 := by linarith
      exact (mul_eq_zero.mp Q).resolve_left dp.ne'
    rw [map_add,zero,add_zero] at hx
    exact ⟨hx,zero⟩
  obtain ⟨fp,fz⟩ := flat f fx fb
  obtain ⟨gp,gz⟩ := flat g gx gb
  have K : Submodule.span ℝ (insert p (LinearMap.range L : Set E)) ≤ LinearMap.ker (f-g) := by
    apply Submodule.span_le.mpr
    rintro q (rfl|⟨z,rfl⟩)
    · simp [LinearMap.mem_ker,fp,gp]
    · simp [LinearMap.mem_ker,fz z,gz z]
  ext z
  have H := K (show z∈Submodule.span ℝ (insert p (LinearMap.range L : Set E)) by rw [span]; trivial)
  simpa [LinearMap.mem_ker,sub_eq_zero] using H

#print axioms interior_projected_face_unique_support

theorem rotation_sweep_orientation {fx fy t : ℝ} (hf : fx≠0 ∨ fy≠0) :
    (-fy+t*fx)*fy-(fx+t*fy)*fx < 0 := by
  have p : 0<fx^2+fy^2 := by
    rcases hf with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  nlinarith only [p]

theorem clockwise_endpoint_orientation
    {nx ny fx fy dx dy : ℝ}
    (hn : nx≠0 ∨ ny≠0)
    (htie : nx*dx+ny*dy=0)
    (hor : nx*fy-ny*fx<0)
    (hstrict : 0<fx*dx+fy*dy) :
    nx*dy-ny*dx<0 := by
  have e : (nx^2+ny^2)*(fx*dx+fy*dy) =
      (nx*dx+ny*dy)*(nx*fx+ny*fy)+(nx*dy-ny*dx)*(nx*fy-ny*fx) := by ring
  rw [htie,zero_mul,zero_add] at e
  have p : 0<nx^2+ny^2 := by
    rcases hn with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  by_contra! K
  have A := mul_pos p hstrict
  have B := mul_nonpos_of_nonneg_of_nonpos K hor.le
  linarith only [e,A,B]

theorem opposite_endpoints_not_both_clockwise
    {nx ny mx my dx dy k : ℝ}
    (hk : 0<k) (hX : mx=k*nx) (hY : my=k*ny)
    (ha : nx*dy-ny*dx<0) (hb : mx*(-dy)-my*(-dx)<0) : False := by
  subst mx; subst my
  have H := mul_neg_of_pos_of_neg hk ha
  nlinarith only [H,hb]


theorem same_edge_outward_normals_positive_multiple
    {nx ny mx my dx dy qx qy : ℝ}
    (hd : dx≠0 ∨ dy≠0)
    (hn : nx*dx+ny*dy=0) (hm : mx*dx+my*dy=0)
    (hq : 0<nx*qx+ny*qy) (hQ : 0<mx*qx+my*qy) :
    ∃ k>0, mx=k*nx ∧ my=k*ny := by
  have det0 : nx*my-ny*mx=0 := by
    rcases hd with hx|hy
    · apply (mul_eq_zero.mp (show (nx*my-ny*mx)*dx=0 by
        calc
          _ = my*(nx*dx+ny*dy)-ny*(mx*dx+my*dy) := by ring
          _ = 0 := by rw [hn,hm]; ring)).resolve_right hx
    · apply (mul_eq_zero.mp (show (nx*my-ny*mx)*dy=0 by
        calc
          _ = nx*(mx*dx+my*dy)-mx*(nx*dx+ny*dy) := by ring
          _ = 0 := by rw [hn,hm]; ring)).resolve_right hy
  have mono (k : ℝ) (hX : mx=k*nx) (hY : my=k*ny) : 0<k := by
    have e : mx*qx+my*qy=k*(nx*qx+ny*qy) := by rw [hX,hY]; ring
    rw [e] at hQ
    by_contra! K
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg K hq.le)) hQ
  by_cases h : nx=0
  · have hy : ny≠0 := by intro he; simp [h,he] at hq
    have hx : mx=0 := by
      rw [h,zero_mul,zero_sub,neg_eq_zero] at det0
      exact (mul_eq_zero.mp det0).resolve_left hy
    let k := my/ny
    have hY : my=k*ny := (div_mul_cancel₀ my hy).symm
    have hX : mx=k*nx := by rw [hx,h,mul_zero]
    exact ⟨k,mono k hX hY,hX,hY⟩
  · let k := mx/nx
    have hX : mx=k*nx := (div_mul_cancel₀ mx h).symm
    have hY : my=k*ny := by
      apply (mul_right_cancel₀ h : my*nx=(k*ny)*nx → my=k*ny)
      calc
        _ = ny*mx := by linarith only [det0]
        _ = (k*ny)*nx := by rw [hX]; ring
    exact ⟨k,mono k hX hY,hX,hY⟩

theorem same_edge_cannot_be_entered_from_opposite_ends
    {nx ny mx my dx dy qx qy : ℝ}
    (hd : dx≠0 ∨ dy≠0)
    (hn : nx*dx+ny*dy=0) (hm : mx*dx+my*dy=0)
    (hq : 0<nx*qx+ny*qy) (hQ : 0<mx*qx+my*qy)
    (ha : nx*dy-ny*dx<0) (hb : mx*(-dy)-my*(-dx)<0) : False := by
  obtain ⟨k,hk,hX,hY⟩ := same_edge_outward_normals_positive_multiple hd hn hm hq hQ
  exact opposite_endpoints_not_both_clockwise hk hX hY ha hb

theorem first_tight_constraint_of_linear_sweep
    {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ)
    (ha : ∀ i, 0<a i) :
    ∃ t : ℝ, (∀ i, 0≤b i+t*a i) ∧ (∃ i, b i+t*a i=0) ∧
      (∀ s>t, ∀ i, 0<b i+s*a i) := by
  classical
  obtain ⟨k,_,hk⟩ := (Finset.univ : Finset I).exists_max_image
    (fun i => -b i/a i) Finset.univ_nonempty
  let t := -b k/a k
  have H (i : I) : -b i/a i≤t := hk i (Finset.mem_univ i)
  refine ⟨t, ?_, ⟨k,?_⟩, ?_⟩
  · intro i
    have u := (div_le_iff₀ (ha i)).mp (H i)
    linarith only [u]
  · have u : t*a k = -b k := div_mul_cancel₀ _ (ha k).ne'
    linarith only [u]
  · intro s hs i
    have u := (div_lt_iff₀ (ha i)).mp ((H i).trans_lt hs)
    linarith only [u]


abbrev Plane := ℝ × ℝ
def dot2 (f x : Plane) : ℝ := f.1*x.1+f.2*x.2
def det2 (f x : Plane) : ℝ := f.1*x.2-f.2*x.1
def rotate2 (x : Plane) : Plane := (-x.2,x.1)

theorem sweep_ne_zero (f : Plane) (hf : f≠0) (t : ℝ) : rotate2 f+t • f≠0 := by
  have h : f.1≠0 ∨ f.2≠0 := by
    by_contra! K
    exact hf (Prod.ext K.1 K.2)
  have H := rotation_sweep_orientation (t:=t) h
  intro e
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  change -f.2+t*f.1=0 at e₁
  change f.1+t*f.2=0 at e₂
  rw [e₁,e₂,zero_mul,zero_mul,sub_self] at H
  exact (lt_irrefl _) H

theorem strict_pair_has_boundary_event
    (A B : Fin 3 → Plane) (i j : Fin 3) (f : Plane) (hf : f≠0)
    (ha : ∀ k, k≠i → 0<dot2 f (A i-A k))
    (hb : ∀ k, k≠j → 0<dot2 f (B j-B k)) :
    ∃ n : Plane, n≠0 ∧
      (∀ k, 0≤dot2 n (A i-A k)) ∧ (∀ k, 0≤dot2 n (B j-B k)) ∧
      ((∃ k, k≠i ∧ dot2 n (A i-A k)=0 ∧ det2 n (A i-A k)<0) ∨
       (∃ k, k≠j ∧ dot2 n (B j-B k)=0 ∧ det2 n (B j-B k)<0)) := by
  classical
  let I := {k : Fin 3 // k≠i} ⊕ {k : Fin 3 // k≠j}
  have nonemptyI : Nonempty I := ⟨Sum.inl ⟨i+1,by omega⟩⟩
  let D : I → Plane := Sum.elim (fun k => A i-A k.1) (fun k => B j-B k.1)
  have strict (k : I) : 0<dot2 f (D k) := by
    rcases k with a|b
    · exact ha a.1 a.2
    · exact hb b.1 b.2
  obtain ⟨t,hn,⟨k,hk⟩,_⟩ := first_tight_constraint_of_linear_sweep
    (fun k => dot2 f (D k)) (fun k => dot2 (rotate2 f) (D k)) strict
  let n := rotate2 f+t • f
  have n0 : n≠0 := sweep_ne_zero f hf t
  have dn (x : Plane) : dot2 n x = dot2 (rotate2 f) x+t*dot2 f x := by
    simp [n,dot2,rotate2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]; ring
  have event : dot2 n (D k)=0 := (dn _).trans hk
  have hN : n.1≠0 ∨ n.2≠0 := by
    by_contra! K
    exact n0 (Prod.ext K.1 K.2)
  have hF : f.1≠0 ∨ f.2≠0 := by
    by_contra! K
    exact hf (Prod.ext K.1 K.2)
  have ort : det2 n f<0 := rotation_sweep_orientation (t:=t) hF
  have sign : det2 n (D k)<0 := clockwise_endpoint_orientation hN event ort (strict k)
  refine ⟨n,n0,?_,?_,?_⟩
  · intro a
    by_cases e : a=i
    · subst a; simp [dot2]
    · rw [dn]
      exact hn (Sum.inl ⟨a,e⟩)
  · intro b
    by_cases e : b=j
    · subst b; simp [dot2]
    · rw [dn]
      exact hn (Sum.inr ⟨b,e⟩)
  · rcases k with a|b
    · exact Or.inl ⟨a.1,a.2,event,sign⟩
    · exact Or.inr ⟨b.1,b.2,event,sign⟩
theorem unit_edges_same_oriented_normal_are_equal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) {n u v : Plane} (hn : n≠0)
    (hu : dot2 n u=0) (hv : dot2 n v=0)
    (dou : 0<det2 n u) (dov : 0<det2 n v)
    (un : ‖T u‖=1) (vn : ‖T v‖=1) : u=v := by
  have H : n.1≠0 ∨ n.2≠0 := by
    by_contra! e
    exact hn (Prod.ext e.1 e.2)
  have eu : 0<u.1*(-n.2)+u.2*n.1 := by
    dsimp [det2] at dou
    linarith only [dou]
  have ev : 0<v.1*(-n.2)+v.2*n.1 := by
    dsimp [det2] at dov
    linarith only [dov]
  have hU : u.1*n.1+u.2*n.2=0 := by simpa [dot2,mul_comm] using hu
  have hV : v.1*n.1+v.2*n.2=0 := by simpa [dot2,mul_comm] using hv
  obtain ⟨k,hk,kx,ky⟩ := same_edge_outward_normals_positive_multiple H hU hV eu ev
  have e : v=k • u := Prod.ext kx ky
  rw [e,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hk,un,mul_one] at vn
  rw [e,vn,one_smul]

theorem dot2_self_pos {d : Plane} (hd : d≠0) : 0<dot2 d d := by
  by_contra! H
  apply hd
  apply Prod.ext
  · change d.1=0
    have H' : d.1*d.1+d.2*d.2≤0 := H
    nlinarith [sq_nonneg d.1,sq_nonneg d.2]
  · change d.2=0
    have H' : d.1*d.1+d.2*d.2≤0 := H
    nlinarith [sq_nonneg d.1,sq_nonneg d.2]

theorem two_orthogonal_coordinates_separate {d n w : Plane}
    (hd : d≠0) (hn : n≠0) (h : dot2 d n=0)
    (hD : dot2 d w=0) (hN : dot2 n w=0) : w=0 := by
  have eq : (det2 d n)^2 = dot2 d d * dot2 n n - (dot2 d n)^2 := by
    simp only [det2,dot2]
    ring
  rw [h,zero_pow (by decide),sub_zero] at eq
  have q : det2 d n≠0 := by
    intro e
    rw [e,zero_pow (by decide)] at eq
    exact (mul_pos (dot2_self_pos hd) (dot2_self_pos hn)).ne' eq.symm
  have qx : det2 d n*w.1=0 := by
    calc
      _ = n.2*dot2 d w-d.2*dot2 n w := by simp only [det2,dot2]; ring
      _ = 0 := by rw [hD,hN]; ring
  have qy : det2 d n*w.2=0 := by
    calc
      _ = d.1*dot2 n w-n.1*dot2 d w := by simp only [det2,dot2]; ring
      _ = 0 := by rw [hD,hN]; ring
  exact Prod.ext ((mul_eq_zero.mp qx).resolve_left q) ((mul_eq_zero.mp qy).resolve_left q)

noncomputable def unitBaseChart (d n : Plane) (w : Plane) : Plane :=
  (dot2 d w / dot2 d d, -dot2 n w)

noncomputable def unitBaseChartLift (d n : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p.1 • d + (-p.2 / dot2 n n) • n
  map_add' p q := by
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,add_mul,div_eq_mul_inv,neg_add] <;> ring
  map_smul' c p := by
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,div_eq_mul_inv] <;> ring

theorem lift_unitBaseChart (d n w : Plane) (hd : d≠0) (hn : n≠0) (h : dot2 d n=0) :
    unitBaseChartLift d n (unitBaseChart d n w)=w := by
  have hnD : dot2 n d=0 := by simpa [dot2,mul_comm] using h
  have A : dot2 d (unitBaseChartLift d n (unitBaseChart d n w)-w)=0 := by
    have e : dot2 d (unitBaseChartLift d n (unitBaseChart d n w)-w) =
        (dot2 d w/dot2 d d)*dot2 d d + (-(-dot2 n w)/dot2 n n)*dot2 d n-dot2 d w := by
      simp [unitBaseChartLift,unitBaseChart,dot2,Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,
        smul_eq_mul,div_eq_mul_inv]; ring
    rw [e,h,mul_zero,add_zero,div_mul_cancel₀ _ (dot2_self_pos hd).ne',sub_self]
  have B : dot2 n (unitBaseChartLift d n (unitBaseChart d n w)-w)=0 := by
    have e : dot2 n (unitBaseChartLift d n (unitBaseChart d n w)-w) =
        (dot2 d w/dot2 d d)*dot2 n d + (-(-dot2 n w)/dot2 n n)*dot2 n n-dot2 n w := by
      simp [unitBaseChartLift,unitBaseChart,dot2,Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,
        smul_eq_mul,div_eq_mul_inv]; ring
    rw [e,hnD,mul_zero,zero_add,neg_neg,div_mul_cancel₀ _ (dot2_self_pos hn).ne',sub_self]
  exact sub_eq_zero.mp (two_orthogonal_coordinates_separate hd hn h A B)
theorem convex_horizontal_segment {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l u x y : ℝ} (hl : (l,y)∈C) (hu : (u,y)∈C)
    (hlx : l≤x) (hxu : x≤u) : (x,y)∈C := by
  by_cases q : l=u
  · have e : x=l := le_antisymm (q ▸ hxu) hlx
    simpa [e] using hl
  have z : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (hlx.trans hxu) q)
  let t := (x-l)/(u-l)
  have t0 : 0≤t := div_nonneg (sub_nonneg.mpr hlx) z.le
  have t1 : t≤1 := (div_le_one z).2 (sub_le_sub_right hxu l)
  have H := hc hl hu (sub_nonneg.mpr t1) t0 (show 1-t+t=1 by ring)
  have T : t*(u-l)=x-l := div_mul_cancel₀ (x-l) z.ne'
  convert H using 1
  ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> linarith only [T]

theorem chord_patch_one_side {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l u x y cap h t dx : ℝ} (hl : (l,y)∈C) (hu : (u,y)∈C) (hcap : (cap,y+h)∈C)
    (ht0 : 0≤t) (ht1 : t<1)
    (margin : |dx|+t*max |cap-l| |cap-u| ≤ min (x-l) (u-x)) :
    (x+dx,y+t*h)∈C := by
  have A : |dx|+t*|cap-l|≤x-l :=
    (add_le_add (le_refl |dx|) (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)).trans
      (margin.trans (min_le_left _ _))
  have B : |dx|+t*|cap-u|≤u-x :=
    (add_le_add (le_refl |dx|) (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)).trans
      (margin.trans (min_le_right _ _))
  let w := (x+dx-t*cap)/(1-t)
  have hpos : 0<1-t := sub_pos.mpr ht1
  have hw : w*(1-t)=x+dx-t*cap := div_mul_cancel₀ _ hpos.ne'
  have wl : l≤w := by
    have e := mul_le_mul_of_nonneg_left (le_abs_self (cap-l)) ht0
    apply le_of_mul_le_mul_right _ hpos
    rw [hw]
    linarith only [A,e,neg_abs_le dx]
  have wu : w≤u := by
    have e := mul_le_mul_of_nonneg_left (neg_abs_le (cap-u)) ht0
    apply le_of_mul_le_mul_right _ hpos
    rw [hw]
    linarith only [B,e,le_abs_self dx]
  have W := convex_horizontal_segment hc hl hu wl wu
  have M := hc W hcap hpos.le ht0 (show 1-t+t=1 by ring)
  convert M using 1
  ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> linarith only [hw]


theorem chord_patch_two_sides {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l u x y h upper lower dx dy : ℝ}
    (hl : (l,y)∈C) (hu : (u,y)∈C) (htop : (upper,y+h)∈C) (hbot : (lower,y-h)∈C)
    (hh : 0<h) (hdy : |dy|<h)
    (margin : |dx|+(|dy|/h)*max (max |upper-l| |upper-u|) (max |lower-l| |lower-u|)
      ≤ min (x-l) (u-x)) : (x+dx,y+dy)∈C := by
  let t := |dy|/h
  have t0 : 0≤t := div_nonneg (abs_nonneg _) hh.le
  have t1 : t<1 := (div_lt_one hh).2 hdy
  have th : t*h=|dy| := div_mul_cancel₀ _ hh.ne'
  by_cases s : 0≤dy
  · have H := chord_patch_one_side hc hl hu htop t0 t1
      ((add_le_add (le_refl |dx|) (mul_le_mul_of_nonneg_left (le_max_left _ _) t0)).trans margin)
    rwa [th,abs_of_nonneg s] at H
  · have hbot' : (lower,y+(-h))∈C := by simpa only [sub_eq_add_neg] using hbot
    have H := chord_patch_one_side hc hl hu hbot' t0 t1
      ((add_le_add (le_refl |dx|) (mul_le_mul_of_nonneg_left (le_max_right _ _) t0)).trans margin)
    rwa [mul_neg,th,abs_of_nonpos (le_of_not_ge s),neg_neg] at H

theorem chord_has_positive_stable_box {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l u x y h upper lower δ : ℝ}
    (hl : (l,y)∈C) (hu : (u,y)∈C) (htop : (upper,y+h)∈C) (hbot : (lower,y-h)∈C)
    (hh : 0<h) (hδ : 0<δ)
    (hheight : δ<h)
    (hroom : δ+(δ/h)*max (max |upper-l| |upper-u|) (max |lower-l| |lower-u|)
      ≤ min (x-l) (u-x)) :
    ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (x+dx,y+dy)∈C := by
  intro dx dy hx hy
  apply chord_patch_two_sides hc hl hu htop hbot hh (hy.trans_lt hheight)
  have K : 0 ≤ max (max |upper-l| |upper-u|) (max |lower-l| |lower-u|) :=
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact (add_le_add hx (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy hh.le) K)).trans hroom


theorem chord_has_box {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {l u x y h upper lower : ℝ}
    (hl : (l,y)∈C) (hu : (u,y)∈C) (htop : (upper,y+h)∈C) (hbot : (lower,y-h)∈C)
    (hh : 0<h) (hleft : l<x) (hright : x<u) :
    ∃ δ>0, ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (x+dx,y+dy)∈C := by
  let K := max (max |upper-l| |upper-u|) (max |lower-l| |lower-u|)
  let m := min (x-l) (u-x)
  let L := 1+K/h
  have K0 : 0≤K := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have m0 : 0<m := lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright)
  have L0 : 0<L := by dsimp [L]; positivity
  let δ := min (h/2) (m/(2*L))
  have δ0 : 0<δ := lt_min (by positivity) (by positivity)
  have δh : δ<h := (min_le_left _ _).trans_lt (by linarith)
  have δm : δ≤m/(2*L) := min_le_right _ _
  have hmult := (le_div_iff₀ (show 0<2*L by positivity)).mp δm
  refine ⟨δ,δ0,chord_has_positive_stable_box hc hl hu htop hbot hh δ0 δh ?_⟩
  change δ+δ/h*K≤m
  have eh : δ+δ/h*K=δ*L := by dsimp [L]; ring
  rw [eh]
  linarith only [hmult,m0]

theorem shared_base_two_sum_patches {C : Set (ℝ × ℝ)} (hc : Convex ℝ C)
    {a b h : ℝ} (hh : 0<h) (hab : a<b)
    (p0 : (0,0)∈C) (p2 : (a+b,2*h)∈C)
    (pL : (a,h)∈C) (pR : (b+1,h)∈C) :
    (∃ δ>0, ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (b+dx,h+dy)∈C) ∧
    (∃ δ>0, ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (a+1+dx,h+dy)∈C) := by
  have htop : (a+b,h+h)∈C := by simpa only [←two_mul] using p2
  have hbot : (0,h-h)∈C := by simpa only [sub_self] using p0
  exact ⟨chord_has_box hc pL pR htop hbot hh hab (by linarith),
    chord_has_box hc pL pR htop hbot hh (by linarith) (by linarith)⟩

theorem lower_apex_support_horizontal_nonzero
    {a h H f g : ℝ} (hh : 0<h) (hH : h<H)
    (hm : a*f+h*g=1) (high : ∃ b, b*f+H*g≤1) : f≠0 := by
  intro hf
  subst f
  obtain ⟨b,hhb⟩ := high
  simp only [mul_zero,zero_add] at hm hhb
  have hg : 0<g := by
    by_contra! K
    have hp := mul_nonpos_of_nonneg_of_nonpos hh.le K
    linarith
  have hk := mul_lt_mul_of_pos_right hH hg
  linarith

/-- If the endpoints of a horizontal unit chord are both normed and some
point lies at a greater height, the unit-ball chord cannot extend past them. -/
theorem lower_unit_chord_exact
    {x a h H f g u v : ℝ} (hh : 0<h) (hH : h<H)
    (right : a*f+h*g=1) (left : (a-1)*u+h*v=1)
    (hevalR : (a-1)*f+h*g≤1) (hevalL : a*u+h*v≤1)
    (highR : ∃ b, b*f+H*g≤1) (highL : ∃ b, b*u+H*v≤1)
    (boundR : x*f+h*g≤1) (boundL : x*u+h*v≤1) :
    a-1 ≤ x ∧ x ≤ a := by
  have hf0 : f≠0 := lower_apex_support_horizontal_nonzero hh hH right highR
  have hu0 : u≠0 := lower_apex_support_horizontal_nonzero hh hH left highL
  have hf : 0<f := lt_of_le_of_ne (by linarith only [right,hevalR]) (Ne.symm hf0)
  have hu : u<0 := lt_of_le_of_ne (by linarith only [left,hevalL]) hu0
  constructor
  · by_contra! K
    have h := mul_lt_mul_of_neg_right K hu
    linarith only [h,boundL,left]
  · exact le_of_mul_le_mul_left (by linarith only [boundR,right]) hf
theorem shared_base_lower_height_impossible {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {a b h H : ℝ} (hh : 0<h) (hH : h<H)
    (hneg : (-1,0)∈C) (hpos : (1,0)∈C)
    (upperR : (b,H)∈C) (upperL : (b-1,H)∈C)
    (lowerR : ∃ f g : ℝ, a*f+h*g=1 ∧ ∀ p∈C, p.1*f+p.2*g≤1)
    (lowerL : ∃ u v : ℝ, (a-1)*u+h*v=1 ∧ ∀ p∈C, p.1*u+p.2*v≤1)
    (lowR : (a,h)∈C) (lowL : (a-1,h)∈C) : False := by
  let t := h/H
  have H0 : 0<H := hh.trans hH
  have t0 : 0≤t := div_nonneg hh.le H0.le
  have t1 : t<1 := (div_lt_iff₀ H0).2 (by simpa using hH)
  have th : t*H=h := div_mul_cancel₀ h H0.ne'
  have R := hC hpos upperR (sub_nonneg.mpr t1.le) t0 (show 1-t+t=1 by ring)
  have L := hC hneg upperL (sub_nonneg.mpr t1.le) t0 (show 1-t+t=1 by ring)
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_one,mul_zero,zero_add,th] at R L
  obtain ⟨f,g,hf,Hf⟩ := lowerR
  obtain ⟨u,v,hu,Hu⟩ := lowerL
  have lock (x : ℝ) (hx : (x,h)∈C) : a-1≤x ∧ x≤a :=
    lower_unit_chord_exact hh hH hf hu (Hf _ lowL) (Hu _ lowR)
      ⟨b,Hf _ upperR⟩ ⟨b,Hu _ upperR⟩ (Hf _ hx) (Hu _ hx)
  have A := (lock _ L).1
  have B := (lock _ R).2
  linarith only [A,B,t1]

theorem equilateral_apices_over_shared_base_same_height
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (ℝ × ℝ) →ₗ[ℝ] E) (e : ‖T (1,0)‖=1)
    {a b h H : ℝ} (hh : 0<h) (hH : 0<H)
    (t₁ : ‖T (a,h)‖=1) (t₂ : ‖T (a-1,h)‖=1)
    (s₁ : ‖T (b,H)‖=1) (s₂ : ‖T (b-1,H)‖=1) : h=H := by
  let C : Set (ℝ × ℝ) := {p | ‖T p‖≤1}
  have hC : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    change ‖T p‖ ≤ 1 at hp
    change ‖T q‖ ≤ 1 at hq
    change ‖T (a • p+b • q)‖ ≤ 1
    rw [map_add,map_smul,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    calc
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
      _ = 1 := by simpa only [mul_one] using hab
  have neg : (-1,0)∈C := by
    change ‖T (-1,0)‖≤1
    rw [show ((-1,0):ℝ×ℝ) = -((1,0):ℝ×ℝ) from by ext <;> simp,map_neg,norm_neg,e]
  have pos : (1,0)∈C := e.le
  have support (x y : ℝ) (hn : ‖T (x,y)‖=1) :
      ∃ f g : ℝ, x*f+y*g=1 ∧ ∀ p∈C, p.1*f+p.2*g≤1 := by
    obtain ⟨l,hl,hlp⟩ := exists_dual_vector'' ℝ (T (x,y))
    have ep (p : ℝ × ℝ) : p.1*l (T (1,0))+p.2*l (T (0,1)) = l (T p) := by
      have ee : p.1 • ((1,0):ℝ×ℝ)+p.2 • ((0,1):ℝ×ℝ)=p := by
        ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
      have ee' := congrArg (fun v => l (T v)) ee
      simpa only [map_add,map_smul,smul_eq_mul] using ee'
    refine ⟨l (T (1,0)),l (T (0,1)), ?_,?_⟩
    · rw [ep (x,y),hlp,hn]; norm_num
    · intro p hp
      change ‖T p‖≤1 at hp
      rw [ep]
      have HH := (l.le_opNorm (T p)).trans (mul_le_mul hl hp (norm_nonneg _) (by norm_num))
      rw [one_mul] at HH
      rw [Real.norm_eq_abs] at HH
      exact (le_abs_self _).trans HH
  rcases lt_trichotomy h H with e|e|e
  · exact False.elim (shared_base_lower_height_impossible hC hh e neg pos s₁.le s₂.le
      (support a h t₁) (support (a-1) h t₂) t₁.le t₂.le)
  · exact e
  · exact False.elim (shared_base_lower_height_impossible hC hH e neg pos t₁.le t₂.le
      (support b H s₁) (support (b-1) H s₂) s₁.le s₂.le)

def baseTriangle (a h : ℝ) : Fin 3 → ℝ × ℝ := ![(0,0),(1,0),(a,h)]

def baseTriangleSumHull (a h b H : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range (fun q : Fin 3 × Fin 3 =>
    (baseTriangle a h q.1)+(baseTriangle b H q.2)))

def BoxAt (C : Set (ℝ × ℝ)) (x y : ℝ) : Prop :=
  ∃ δ>0, ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (x+dx,y+dy)∈C

theorem shared_unit_base_two_patch_dichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (ℝ × ℝ) →ₗ[ℝ] E) (e : ‖T (1,0)‖=1)
    {a b h H : ℝ} (hh : 0<h) (hH : 0<H)
    (t₁ : ‖T (a,h)‖=1) (t₂ : ‖T (a-1,h)‖=1)
    (s₁ : ‖T (b,H)‖=1) (s₂ : ‖T (b-1,H)‖=1) :
    (a=b ∧ h=H) ∨
    (BoxAt (baseTriangleSumHull a h b H) b H ∧ BoxAt (baseTriangleSumHull a h b H) (a+1) h) ∨
    (BoxAt (baseTriangleSumHull a h b H) a h ∧ BoxAt (baseTriangleSumHull a h b H) (b+1) H) := by
  have eH := equilateral_apices_over_shared_base_same_height T e hh hH t₁ t₂ s₁ s₂
  subst H
  let C := baseTriangleSumHull a h b h
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have mem (i j : Fin 3) : baseTriangle a h i+baseTriangle b h j∈C :=
    subset_convexHull ℝ _ ⟨(i,j),rfl⟩
  have h0 : (0,0)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Prod.mk_add_mk] using mem 0 0
  have h2 : (a+b,2*h)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Prod.mk_add_mk,two_mul] using mem 2 2
  have pa : (a,h)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Prod.mk_add_mk] using mem 2 0
  have pb : (b,h)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Prod.mk_add_mk] using mem 0 2
  have pa1 : (a+1,h)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Prod.mk_add_mk] using mem 2 1
  have pb1 : (b+1,h)∈C := by
    simpa [baseTriangle,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Prod.mk_add_mk,add_comm] using mem 1 2
  rcases lt_trichotomy a b with hab|hab|hab
  · exact Or.inr (Or.inl (shared_base_two_sum_patches hC hh hab h0 h2 pa pb1))
  · exact Or.inl ⟨hab,rfl⟩
  · rw [add_comm] at h2
    exact Or.inr (Or.inr (shared_base_two_sum_patches hC hh hab h0 h2 pb pa1))


theorem shared_normalizing_base_conclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) {n d e u v : Plane} (hn : n≠0)
    (hd : dot2 n d=0) (he : dot2 n e=0)
    (dd : 0<det2 n d) (de : 0<det2 n e)
    (ud : dot2 n u<0) (vd : dot2 n v<0)
    (nd : ‖T d‖=1) (ne : ‖T e‖=1)
    (nu : ‖T u‖=1) (nu' : ‖T (u-d)‖=1)
    (nv : ‖T v‖=1) (nv' : ‖T (v-e)‖=1) :
    let a := unitBaseChart d n u
    let b := unitBaseChart d n v
    ((u=v) ∨
      (BoxAt (baseTriangleSumHull a.1 a.2 b.1 b.2) b.1 b.2 ∧
       BoxAt (baseTriangleSumHull a.1 a.2 b.1 b.2) (a.1+1) a.2) ∨
      (BoxAt (baseTriangleSumHull a.1 a.2 b.1 b.2) a.1 a.2 ∧
       BoxAt (baseTriangleSumHull a.1 a.2 b.1 b.2) (b.1+1) b.2)) := by
  have eq : d=e := unit_edges_same_oriented_normal_are_equal T hn hd he dd de nd ne
  subst e
  have hd0 : d≠0 := by intro h; subst d; simp [det2] at dd
  have hnD : dot2 d n=0 := by simpa [dot2,mul_comm] using hd
  let L := unitBaseChartLift d n
  let a := unitBaseChart d n u
  let b := unitBaseChart d n v
  have e0 : L (1,0)=d := by
    simp [L,unitBaseChartLift]
  have au : L a=u := lift_unitBaseChart d n u hd0 hn hnD
  have bv : L b=v := lift_unitBaseChart d n v hd0 hn hnD
  have subt (x : Plane) : L (x.1-1,x.2)=L x-d := by
    rw [←e0,←map_sub]
    congr 1
    ext <;> simp
  have core := shared_unit_base_two_patch_dichotomy (T.comp L)
    (a:=a.1) (b:=b.1) (h:=a.2) (H:=b.2)
    (by change ‖T (L (1,0))‖=1; rwa [e0])
    (neg_pos.mpr ud) (neg_pos.mpr vd)
    (by change ‖T (L a)‖=1; rwa [au])
    (by change ‖T (L (a.1-1,a.2))‖=1; rwa [subt,au])
    (by change ‖T (L b)‖=1; rwa [bv])
    (by change ‖T (L (b.1-1,b.2))‖=1; rwa [subt,bv])
  rcases core with eq|H|H
  · exact Or.inl (au.symm.trans ((congrArg L (Prod.ext eq.1 eq.2)).trans bv))
  · exact Or.inr (Or.inl H)
  · exact Or.inr (Or.inr H)
theorem unitBaseChart_lift (d n p : Plane) (hd : d≠0) (hn : n≠0) (h : dot2 d n=0) :
    unitBaseChart d n (unitBaseChartLift d n p)=p := by
  have hnD : dot2 n d=0 := by simpa [dot2,mul_comm] using h
  have D : dot2 d (unitBaseChartLift d n p)
      = p.1*dot2 d d+(-p.2/dot2 n n)*dot2 d n := by
    simp [unitBaseChartLift,dot2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,div_eq_mul_inv]
    ring
  have N : dot2 n (unitBaseChartLift d n p)
      = p.1*dot2 n d+(-p.2/dot2 n n)*dot2 n n := by
    simp [unitBaseChartLift,dot2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,div_eq_mul_inv]
    ring
  apply Prod.ext
  · change dot2 d (unitBaseChartLift d n p)/dot2 d d=p.1
    rw [D,h,mul_zero,add_zero,mul_div_cancel_right₀ _ (dot2_self_pos hd).ne']
  · change -dot2 n (unitBaseChartLift d n p)=p.2
    rw [N,hnD,mul_zero,zero_add,div_mul_cancel₀ _ (dot2_self_pos hn).ne',neg_neg]

noncomputable def unitBaseChartLinearEquiv (d n : Plane) (hd : d≠0) (hn : n≠0) (h : dot2 d n=0) :
    Plane ≃ₗ[ℝ] Plane where
  toLinearMap := unitBaseChartLift d n
  invFun := unitBaseChart d n
  left_inv p := unitBaseChart_lift d n p hd hn h
  right_inv w := lift_unitBaseChart d n w hd hn h

theorem image_box_gives_interior {C D : Set Plane} (L : Plane ≃ₗ[ℝ] Plane)
    {x y δ : ℝ} (hδ : 0<δ) (himage : L '' C ⊆ D)
    (box : ∀ dx dy : ℝ, |dx|≤δ → |dy|≤δ → (x+dx,y+dy)∈C) :
    L (x,y) ∈ interior D := by
  have H : Metric.ball ((x,y):Plane) δ ⊆ C := by
    intro p hp
    have Hp := Metric.mem_ball.mp hp
    rw [Prod.dist_eq, max_lt_iff] at Hp
    have R := box (p.1-x) (p.2-y)
      (by exact (by simpa [Real.dist_eq] using Hp.1 : |p.1-x|<δ).le)
      (by exact (by simpa [Real.dist_eq] using Hp.2 : |p.2-y|<δ).le)
    convert R using 1 <;> ext <;> simp <;> linarith
  have O := L.toContinuousLinearEquiv.isOpenMap (Metric.ball ((x,y):Plane) δ) Metric.isOpen_ball
  have Hmem : L (x,y) ∈ L '' Metric.ball ((x,y):Plane) δ := ⟨(x,y),Metric.mem_ball_self hδ,rfl⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (O.mem_nhds Hmem)
    ((Set.image_mono H).trans himage))

def actualBaseTriangle (d u : Plane) : Fin 3 → Plane := ![0,d,u]

def actualTriangleSumHull (d e u v : Plane) : Set Plane :=
  convexHull ℝ (Set.range (fun q : Fin 3 × Fin 3 =>
    actualBaseTriangle d u q.1+actualBaseTriangle e v q.2))

theorem shared_normal_actual_hull_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) {n d e u v : Plane} (hn : n≠0)
    (hd : dot2 n d=0) (he : dot2 n e=0)
    (dd : 0<det2 n d) (de : 0<det2 n e)
    (ud : dot2 n u<0) (vd : dot2 n v<0)
    (nd : ‖T d‖=1) (ne : ‖T e‖=1)
    (nu : ‖T u‖=1) (nu' : ‖T (u-d)‖=1)
    (nv : ‖T v‖=1) (nv' : ‖T (v-e)‖=1) :
    (d=e ∧ u=v) ∨
    (v ∈ interior (actualTriangleSumHull d e u v) ∧
      u+e ∈ interior (actualTriangleSumHull d e u v)) ∨
    (u ∈ interior (actualTriangleSumHull d e u v) ∧
      d+v ∈ interior (actualTriangleSumHull d e u v)) := by
  have eq : d=e := unit_edges_same_oriented_normal_are_equal T hn hd he dd de nd ne
  subst e
  have D := shared_normalizing_base_conclusion T hn hd hd dd dd ud vd nd nd nu nu' nv nv'
  have hd0 : d≠0 := by intro h; subst d; simp [det2] at dd
  have hnD : dot2 d n=0 := by simpa [dot2,mul_comm] using hd
  let L := unitBaseChartLinearEquiv d n hd0 hn hnD
  let a := unitBaseChart d n u
  let b := unitBaseChart d n v
  have e0 : L (1,0)=d := by simp [L,unitBaseChartLinearEquiv,unitBaseChartLift]
  have au : L a=u := lift_unitBaseChart d n u hd0 hn hnD
  have bv : L b=v := lift_unitBaseChart d n v hd0 hn hnD
  have verts (w : Plane) (j : Fin 3) :
      L (baseTriangle (unitBaseChart d n w).1 (unitBaseChart d n w).2 j) = actualBaseTriangle d w j := by
    fin_cases j
    · change L 0=0
      exact map_zero L
    · exact e0
    · exact lift_unitBaseChart d n w hd0 hn hnD
  have image : L '' baseTriangleSumHull a.1 a.2 b.1 b.2 ⊆ actualTriangleSumHull d d u v := by
    rintro _ ⟨p,hp,rfl⟩
    have C : Convex ℝ (L ⁻¹' actualTriangleSumHull d d u v) :=
      (convex_convexHull ℝ _).linear_preimage L.toLinearMap
    apply convexHull_min _ C hp
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change L (baseTriangle a.1 a.2 i+baseTriangle b.1 b.2 j) ∈ actualTriangleSumHull d d u v
    rw [map_add,verts,verts]
    exact subset_convexHull ℝ _ ⟨(i,j),rfl⟩
  have go {x y : ℝ} (H : BoxAt (baseTriangleSumHull a.1 a.2 b.1 b.2) x y) :
      L (x,y) ∈ interior (actualTriangleSumHull d d u v) := by
    obtain ⟨δ,hδ,H⟩ := H
    exact image_box_gives_interior L hδ image H
  have addone (z : Plane) : L (z.1+1,z.2)=L z+d := by
    rw [←e0,←map_add]
    congr 1
    ext <;> simp
  rcases D with E|⟨H,K⟩|⟨H,K⟩
  · exact Or.inl ⟨rfl,E⟩
  · have hH := go H
    have hK := go K
    rw [show L (b.1,b.2)=v from bv] at hH
    rw [addone,au] at hK
    exact Or.inr (Or.inl ⟨hH,hK⟩)
  · have hH := go H
    have hK := go K
    rw [show L (a.1,a.2)=u from au] at hH
    rw [addone,bv,add_comm] at hK
    exact Or.inr (Or.inr ⟨hH,hK⟩)


theorem nonzero_orthogonal_det {n d : Plane} (hn : n≠0) (hd : d≠0) (h : dot2 n d=0) :
    det2 n d≠0 := by
  have e : (det2 n d)^2=dot2 n n*dot2 d d-(dot2 n d)^2 := by
    simp only [det2,dot2]; ring
  rw [h,zero_pow (by decide),sub_zero] at e
  intro H
  rw [H,zero_pow (by decide)] at e
  exact (mul_pos (dot2_self_pos hn) (dot2_self_pos hd)).ne' e.symm

theorem orient_supporting_base (A : Fin 3 → Plane) (Ai : Function.Injective A)
    (n : Plane) (hn : n≠0) (i k : Fin 3) (hik : i≠k)
    (top : ∀ l, dot2 n (A l-A i)≤0) (tie : dot2 n (A k-A i)=0)
    (no3 : ∀ l, l≠i → l≠k → dot2 n (A l-A i)≠0) :
    ∃ i' k' z : Fin 3, i'≠k' ∧ i'≠z ∧ k'≠z ∧
      ({i',k'} : Finset (Fin 3))={i,k} ∧
      dot2 n (A k'-A i')=0 ∧ 0<det2 n (A k'-A i') ∧ dot2 n (A z-A i')<0 := by
  have third : ∀ i k : Fin 3, i≠k → ∃ z : Fin 3, i≠z ∧ k≠z := by decide
  obtain ⟨z,zi,zk⟩ := third i k hik
  have d0 : A k-A i≠0 := by
    intro H
    exact hik (Ai (sub_eq_zero.mp H).symm)
  have nd := nonzero_orthogonal_det hn d0 tie
  have hz : dot2 n (A z-A i)<0 := lt_of_le_of_ne (top z) (no3 z zi.symm zk.symm)
  rcases lt_or_gt_of_ne nd with neg|pos
  · have E (f : Plane) (u v : Plane) : det2 f (u-v)=-det2 f (v-u) := by
      simp [det2]; ring
    have F (u v w : Plane) : dot2 n (u-v)=dot2 n (u-w)-dot2 n (v-w) := by
      simp [dot2]; ring
    refine ⟨k,i,z,hik.symm,zk,zi,by rw [Finset.pair_comm], ?_,?_,?_⟩
    · rw [F _ _ (A i),sub_self,dot2]
      simp [tie]
    · rw [E]
      linarith
    · rw [F _ _ (A i),tie,sub_zero]
      exact hz
  · exact ⟨i,k,z,hik,zi,zk,rfl,tie,pos,hz⟩

def wholeTriangleSumHull (A B : Fin 3 → Plane) : Set Plane :=
  convexHull ℝ (Set.range (fun q : Fin 3 × Fin 3 => A q.1+B q.2))

theorem triple_labels_exhaust :
    ∀ i j k : Fin 3, i≠j → i≠k → j≠k → ∀ l, l=i ∨ l=j ∨ l=k := by decide

theorem translated_interior_mono {C D : Set Plane} (a x : Plane)
    (h : x∈interior C) (H : (fun y : Plane => a+y) '' C ⊆ D) :
    a+x∈interior D := by
  obtain ⟨δ,hδ,W⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro p hp
  have e : dist (p-a) x=dist p (a+x) := by rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
  have hpc : p-a∈C := W (Metric.mem_ball.mpr (e ▸ Metric.mem_ball.mp hp))
  exact H ⟨p-a,hpc,by abel⟩

theorem shared_supporting_edges_shape_dichotomy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) (A B : Fin 3 → Plane)
    (Ai : Function.Injective A) (Bi : Function.Injective B)
    (unitA : ∀ i j, i≠j → ‖T (A i-A j)‖=1)
    (unitB : ∀ i j, i≠j → ‖T (B i-B j)‖=1)
    (n : Plane) (hn : n≠0)
    (i k j l : Fin 3) (hik : i≠k) (hjl : j≠l)
    (topA : ∀ q, dot2 n (A q-A i)≤0) (topB : ∀ q, dot2 n (B q-B j)≤0)
    (tieA : dot2 n (A k-A i)=0) (tieB : dot2 n (B l-B j)=0)
    (no3A : ∀ q, q≠i → q≠k → dot2 n (A q-A i)≠0)
    (no3B : ∀ q, q≠j → q≠l → dot2 n (B q-B j)≠0) :
    (∃ c : Plane, Set.range A = (fun b : Plane => c+b) '' Set.range B) ∨
    (∃ i₁ i₂ j₁ j₂, i₁≠i₂ ∧ j₁≠j₂ ∧
      A i₁+B j₁∈interior (wholeTriangleSumHull A B) ∧
      A i₂+B j₂∈interior (wholeTriangleSumHull A B)) := by
  obtain ⟨i',k',s,hi,hsi,hsk,_,ta,da,sa⟩ := orient_supporting_base A Ai n hn i k hik topA tieA no3A
  obtain ⟨j',l',t,hj,htj,htl,_,tb,db,sb⟩ := orient_supporting_base B Bi n hn j l hjl topB tieB no3B
  let d := A k'-A i'
  let e := B l'-B j'
  let u := A s-A i'
  let v := B t-B j'
  let c := A i'+B j'
  have U : u-d=A s-A k' := by dsimp [u,d]; abel
  have V : v-e=B t-B l' := by dsimp [v,e]; abel
  have result := shared_normal_actual_hull_interior T hn ta tb da db sa sb
    (unitA _ _ hi.symm) (unitB _ _ hj.symm)
    (unitA _ _ hsi.symm) (by rw [U]; exact unitA _ _ hsk.symm)
    (unitB _ _ htj.symm) (by rw [V]; exact unitB _ _ htl.symm)
  have im : (fun x : Plane => c+x) '' actualTriangleSumHull d e u v ⊆ wholeTriangleSumHull A B := by
    let F := (AffineEquiv.constVAdd ℝ Plane c).toAffineMap
    change F '' convexHull ℝ _ ⊆ convexHull ℝ _
    rw [F.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨_,⟨⟨p,q⟩,rfl⟩,rfl⟩
    have av : ∀ p, ∃ z, A i'+actualBaseTriangle d u p=A z := by
      intro p
      fin_cases p
      · exact ⟨i',by change A i'+0=A i'; simp⟩
      · exact ⟨k',by change A i'+(A k'-A i')=A k'; abel⟩
      · exact ⟨s,by change A i'+(A s-A i')=A s; abel⟩
    have bv : ∀ q, ∃ z, B j'+actualBaseTriangle e v q=B z := by
      intro q
      fin_cases q
      · exact ⟨j',by change B j'+0=B j'; simp⟩
      · exact ⟨l',by change B j'+(B l'-B j')=B l'; abel⟩
      · exact ⟨t,by change B j'+(B t-B j')=B t; abel⟩
    obtain ⟨p',hp⟩ := av p
    obtain ⟨q',hq⟩ := bv q
    refine ⟨(p',q'),?_⟩
    change A p'+B q'=c+(actualBaseTriangle d u p+actualBaseTriangle e v q)
    rw [←hp,←hq]
    dsimp [c]; abel
  rcases result with ⟨de,uv⟩|⟨g₀,g₁⟩|⟨g₀,g₁⟩
  · left
    refine ⟨A i'-B j',?_⟩
    change A k'-A i'=B l'-B j' at de
    change A s-A i'=B t-B j' at uv
    have a₁ : A i'-B j'+B l'=A k' := by
      calc
        _ = A i'+(B l'-B j') := by abel
        _ = A k' := by rw [←de]; abel
    have a₂ : A i'-B j'+B t=A s := by
      calc
        _ = A i'+(B t-B j') := by abel
        _ = A s := by rw [←uv]; abel
    have a₀ : A i'-B j'+B j'=A i' := by abel
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      rcases triple_labels_exhaust i' k' s hi hsi hsk q with rfl|rfl|rfl
      · exact ⟨B j',⟨j',rfl⟩,a₀⟩
      · exact ⟨B l',⟨l',rfl⟩,a₁⟩
      · exact ⟨B t,⟨t,rfl⟩,a₂⟩
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      rcases triple_labels_exhaust j' l' t hj htj htl q with rfl|rfl|rfl
      · exact ⟨i',a₀.symm⟩
      · exact ⟨k',a₁.symm⟩
      · exact ⟨s,a₂.symm⟩
  · right
    have H₀ := translated_interior_mono c v g₀ im
    have H₁ := translated_interior_mono c (u+e) g₁ im
    rw [show c+v=A i'+B t by dsimp [c,v]; abel] at H₀
    rw [show c+(u+e)=A s+B l' by dsimp [c,u,e]; abel] at H₁
    exact ⟨i',s,t,l',hsi,htl.symm,H₀,H₁⟩
  · right
    have H₀ := translated_interior_mono c u g₀ im
    have H₁ := translated_interior_mono c (d+v) g₁ im
    rw [show c+u=A s+B j' by dsimp [c,u]; abel] at H₀
    rw [show c+(d+v)=A k'+B t by dsimp [c,d,v]; abel] at H₁
    exact ⟨s,k',j',t,hsk.symm,htj,H₀,H₁⟩
def WeakTop (A : Fin 3 → Plane) (n : Plane) (i : Fin 3) : Prop :=
  ∀ k, 0≤dot2 n (A i-A k)

def EnteredEdge (A : Fin 3 → Plane) (n : Plane) (i k : Fin 3) : Prop :=
  i≠k ∧ WeakTop A n i ∧ dot2 n (A i-A k)=0 ∧ det2 n (A i-A k)<0

def NoTripleTie (A : Fin 3 → Plane) : Prop :=
  ∀ n : Plane, n≠0 → ∀ i j k, i≠j → i≠k → j≠k →
    dot2 n (A i-A j)=0 → dot2 n (A i-A k)≠0

def NoSharedTopEdge (A B : Fin 3 → Plane) : Prop :=
  ∀ n : Plane, n≠0 → ∀ i k, i≠k → WeakTop A n i → dot2 n (A i-A k)=0 →
    ∀ j l, WeakTop B n j → WeakTop B n l → j=l

theorem finite_edge_same_or_reversed :
    ∀ i k j l : Fin 3, i≠k → j≠l → ({i,k} : Finset (Fin 3))={j,l} →
      (i=j ∧ k=l) ∨ (i=l ∧ k=j) := by decide

theorem finite_third_vertex :
    ∀ i k : Fin 3, i≠k → ∃ z : Fin 3, i≠z ∧ k≠z := by decide

theorem entering_same_edge_determines_pair
    (A B : Fin 3 → Plane) (no3 : NoTripleTie A) (noShare : NoSharedTopEdge A B)
    {n m : Plane} (hn : n≠0) (hm : m≠0)
    {i k j l i' k' : Fin 3}
    (hA : EnteredEdge A n i k) (hA' : EnteredEdge A m i' k')
    (hB : WeakTop B n j) (hB' : WeakTop B m l)
    (same : ({i,k} : Finset (Fin 3))={i',k'}) : i=i' ∧ j=l := by
  obtain ⟨z,hiz,hkz⟩ := finite_third_vertex i k hA.1
  let d := A i-A k
  let q := A i-A z
  have t : dot2 n d=0 := hA.2.2.1
  have dn : d.1≠0 ∨ d.2≠0 := by
    by_contra! H
    have he : d=0 := Prod.ext H.1 H.2
    have H' := hA.2.2.2
    change det2 n d<0 at H'
    simp [he,det2] at H'
  have nq : 0<dot2 n q := lt_of_le_of_ne (hA.2.1 z) (Ne.symm (no3 n hn i k z hA.1 hiz hkz t))
  have flipDot (f : Plane) (u v : Plane) : dot2 f (u-v) = -dot2 f (v-u) := by
    simp [dot2,Prod.mk_sub_mk]; ring
  have flipDet (f : Plane) (u v : Plane) : det2 f (u-v) = -det2 f (v-u) := by
    simp [det2,Prod.mk_sub_mk]; ring
  rcases finite_edge_same_or_reversed i k i' k' hA.1 hA'.1 same with ⟨r,s⟩|⟨r,s⟩
  · subst i'; subst k'
    have tm : dot2 m d=0 := hA'.2.2.1
    have mq : 0<dot2 m q := lt_of_le_of_ne (hA'.2.1 z)
      (Ne.symm (no3 m hm i k z hA'.1 hiz hkz tm))
    obtain ⟨c,hc,cx,cy⟩ := same_edge_outward_normals_positive_multiple dn t tm nq mq
    have WB : WeakTop B n l := by
      intro w
      have H := hB' w
      unfold dot2 at H ⊢
      rw [cx,cy] at H
      apply nonneg_of_mul_nonneg_left _ hc
      linarith only [H]
    exact ⟨rfl,noShare n hn i k hA.1 hA.2.1 t j l hB WB⟩
  · subst i'; subst k'
    have tm : dot2 m d=0 := by
      rw [show d=A i-A k from rfl,flipDot, hA'.2.2.1,neg_zero]
    have mq' : 0<dot2 m (A k-A z) := lt_of_le_of_ne (hA'.2.1 z)
      (Ne.symm (no3 m hm k i z hA'.1 hkz hiz hA'.2.2.1))
    have mq : 0<dot2 m q := by
      have H : dot2 m q-dot2 m (A k-A z)=dot2 m d := by simp [q,d,dot2,Prod.mk_sub_mk]; ring
      linarith only [H,tm,mq']
    have dm : m.1*(-d.2)-m.2*(-d.1)<0 := by
      have E : m.1*(-d.2)-m.2*(-d.1)=det2 m (A k-A i) := by
        simp [d,det2]
      rw [E]
      exact hA'.2.2.2
    exact False.elim (same_edge_cannot_be_entered_from_opposite_ends dn t tm nq mq hA.2.2.2 dm)

theorem finite_weak_inequalities_strictify
    {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ)
    (ha : ∀ i, 0≤a i) (hz : ∀ i, a i=0 → 0<b i) :
    ∃ t>0, ∀ i, 0<a i+t*b i := by
  classical
  let c (i : I) := if a i=0 then 1 else a i/(1+|b i|)
  have cp (i : I) : 0<c i := by
    by_cases h : a i=0
    · simp [c,h]
    · rw [show c i=a i/(1+|b i|) by simp [c,h]]
      exact div_pos (lt_of_le_of_ne (ha i) (Ne.symm h)) (by positivity)
  obtain ⟨j,hj,hm⟩ := (Finset.univ : Finset I).exists_min_image c Finset.univ_nonempty
  let t := c j/2
  have ht : 0<t := div_pos (cp j) (by norm_num)
  refine ⟨t,ht,?_⟩
  intro i
  by_cases h : a i=0
  · rw [h,zero_add]
    exact mul_pos ht (hz i h)
  · have e : t<a i/(1+|b i|) := calc
      _ < c j := by dsimp [t]; linarith [cp j]
      _ ≤ c i := hm i (Finset.mem_univ i)
      _ = _ := by simp [c,h]
    have A := (lt_div_iff₀ (show 0<1+|b i| by positivity)).mp e
    have B := mul_le_mul_of_nonneg_left (neg_abs_le (b i)) ht.le
    linarith only [A,B,ht]

theorem tied_top (A : Fin 3 → Plane) (n : Plane) {i k : Fin 3}
    (hi : WeakTop A n i) (e : dot2 n (A i-A k)=0) : WeakTop A n k := by
  intro j
  have H := hi j
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at H e ⊢
  linarith only [H,e]

theorem weak_pair_has_strict_support
    (A B : Fin 3 → Plane) (Ai : Function.Injective A) (Bi : Function.Injective B)
    (no3A : NoTripleTie A) (no3B : NoTripleTie B)
    (noShare : NoSharedTopEdge A B)
    (i j : Fin 3) (n : Plane) (hn : n≠0)
    (hA : WeakTop A n i) (hB : WeakTop B n j) :
    ∃ f : Plane, f≠0 ∧ (∀ k, k≠i → 0<dot2 f (A i-A k)) ∧
      (∀ k, k≠j → 0<dot2 f (B j-B k)) := by
  classical
  let I := {k : Fin 3 // k≠i} ⊕ {k : Fin 3 // k≠j}
  have nonemptyI : Nonempty I := ⟨Sum.inl ⟨i+1,by omega⟩⟩
  let D : I → Plane := Sum.elim (fun k => A i-A k.1) (fun k => B j-B k.1)
  have nonneg (k : I) : 0≤dot2 n (D k) := by
    rcases k with a|b
    · exact hA a.1
    · exact hB b.1
  have none (k : I) : D k≠0 := by
    rcases k with a|b
    · exact fun h => a.2 (Ai (sub_eq_zero.mp h).symm)
    · exact fun h => b.2 (Bi (sub_eq_zero.mp h).symm)
  have at_most_one (k l : I) (hk : dot2 n (D k)=0) (hl : dot2 n (D l)=0) : k=l := by
    rcases k with a|b <;> rcases l with c|d
    · by_contra H
      have ne : a.1≠c.1 := fun he => H (congrArg Sum.inl (Subtype.ext he))
      exact no3A n hn i a.1 c.1 (Ne.symm a.2) (Ne.symm c.2) ne hk hl
    · exact False.elim (d.2 (noShare n hn i a.1 (Ne.symm a.2) hA hk j d.1 hB (tied_top B n hB hl)).symm)
    · exact False.elim (b.2 (noShare n hn i c.1 (Ne.symm c.2) hA hl j b.1 hB (tied_top B n hB hk)).symm)
    · by_contra H
      have ne : b.1≠d.1 := fun he => H (congrArg Sum.inr (Subtype.ext he))
      exact no3B n hn j b.1 d.1 (Ne.symm b.2) (Ne.symm d.2) ne hk hl
  have gs (g : Plane) (t : ℝ) (x : Plane) :
      dot2 (n + t • g) x=dot2 n x+t*dot2 g x := by
    simp [dot2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]; ring
  by_cases H : ∃ k : I, dot2 n (D k)=0
  · obtain ⟨k,hk⟩ := H
    have pos : 0<dot2 (D k) (D k) := by
      have x : (D k).1≠0 ∨ (D k).2≠0 := by
        by_contra! e
        exact none k (Prod.ext e.1 e.2)
      rcases x with a|b
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr a) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr b)
    have Z (l : I) (hl : dot2 n (D l)=0) : 0<dot2 (D k) (D l) := by
      rw [at_most_one l k hl hk]; exact pos
    obtain ⟨t,ht,ht'⟩ := finite_weak_inequalities_strictify _ _ nonneg Z
    let f := n+t • D k
    have all (l : I) : 0<dot2 f (D l) := by
      rw [show f=n+t • D k from rfl,gs]
      exact ht' l
    have hf : f≠0 := by intro e; have h := all k; simp [e,dot2] at h
    exact ⟨f,hf,(fun k hk => all (Sum.inl ⟨k,hk⟩)),fun k hk => all (Sum.inr ⟨k,hk⟩)⟩
  · have strict (k : I) : 0<dot2 n (D k) :=
      lt_of_le_of_ne (nonneg k) (Ne.symm (fun h => H ⟨k,h⟩))
    exact ⟨n,hn,(fun k hk => strict (Sum.inl ⟨k,hk⟩)),fun k hk => strict (Sum.inr ⟨k,hk⟩)⟩

def edgeCode (i k : Fin 3) : Fin 3 := -(i+k)

theorem edgeCode_determines_unordered_edge :
    ∀ i k j l : Fin 3, i≠k → j≠l → edgeCode i k=edgeCode j l →
      ({i,k} : Finset (Fin 3)) = {j,l} := by decide

theorem noSharedTopEdge_symm (A B : Fin 3 → Plane)
    (H : NoSharedTopEdge A B) : NoSharedTopEdge B A := by
  intro n hn i k hik hi ht j l hj hl
  by_contra h
  have a := hj l
  have b := hl j
  have tie : dot2 n (A j-A l)=0 := by
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at a b ⊢
    linarith only [a,b]
  exact hik (H n hn j l h hj tie i k hi (tied_top B n hi ht))

def SupportedPair (A B : Fin 3 → Plane) (p : Fin 3 × Fin 3) : Prop :=
  ∃ n : Plane, n≠0 ∧ WeakTop A n p.1 ∧ WeakTop B n p.2

def PairEdgeEvent (A B : Fin 3 → Plane) (p : Fin 3 × Fin 3) (e : Bool × Fin 3) : Prop :=
  ∃ n : Plane, n≠0 ∧
    if e.1 then ∃ k, EnteredEdge A n p.1 k ∧ WeakTop B n p.2 ∧ edgeCode p.1 k=e.2
    else ∃ k, EnteredEdge B n p.2 k ∧ WeakTop A n p.1 ∧ edgeCode p.2 k=e.2

theorem supportedPairs_card_le_six
    (A B : Fin 3 → Plane) (Ai : Function.Injective A) (Bi : Function.Injective B)
    (no3A : NoTripleTie A) (no3B : NoTripleTie B)
    (noShare : NoSharedTopEdge A B)
    (S : Finset (Fin 3 × Fin 3)) (hS : ∀ p∈S, SupportedPair A B p) : S.card≤6 := by
  classical
  have each (p : {p // p∈S}) : ∃ e, PairEdgeEvent A B p.1 e := by
    obtain ⟨n,hn,hA,hB⟩ := hS p.1 p.2
    obtain ⟨f,hf,fA,fB⟩ := weak_pair_has_strict_support A B Ai Bi no3A no3B noShare
      p.1.1 p.1.2 n hn hA hB
    obtain ⟨m,hm,mA,mB,E⟩ := strict_pair_has_boundary_event A B p.1.1 p.1.2 f hf fA fB
    rcases E with ⟨k,hk,htie,hor⟩|⟨k,hk,htie,hor⟩
    · exact ⟨(true,edgeCode p.1.1 k),m,hm,k,⟨hk.symm,mA,htie,hor⟩,mB,rfl⟩
    · exact ⟨(false,edgeCode p.1.2 k),m,hm,k,⟨hk.symm,mB,htie,hor⟩,mA,rfl⟩
  choose pick hp using each
  have inj : Function.Injective pick := by
    intro p q h
    have H1 := hp p
    have H2 := hp q
    rw [←h] at H2
    generalize E : pick p=e at H1 H2
    rcases e with ⟨b,c⟩
    obtain ⟨n,hn,H1⟩ := H1
    obtain ⟨m,hm,H2⟩ := H2
    cases b
    · obtain ⟨k,h1,h2,h3⟩ := H1
      obtain ⟨l,h4,h5,h6⟩ := H2
      have same := edgeCode_determines_unordered_edge _ _ _ _ h1.1 h4.1 (h3.trans h6.symm)
      have ⟨a,b⟩ := entering_same_edge_determines_pair B A no3B (noSharedTopEdge_symm A B noShare)
        hn hm h1 h4 h2 h5 same
      exact Subtype.ext (Prod.ext b a)
    · obtain ⟨k,h1,h2,h3⟩ := H1
      obtain ⟨l,h4,h5,h6⟩ := H2
      have same := edgeCode_determines_unordered_edge _ _ _ _ h1.1 h4.1 (h3.trans h6.symm)
      have ⟨a,b⟩ := entering_same_edge_determines_pair A B no3A noShare hn hm h1 h4 h2 h5 same
      exact Subtype.ext (Prod.ext a b)
  simpa using Fintype.card_le_of_injective pick inj

abbrev Cell := Fin 3 × Fin 3

theorem three_distinct_pairs_cover_four :
    ∀ a b c : Cell, a≠b → a≠c → b≠c →
      4 ≤ ({a.1,b.1,c.1} : Finset (Fin 3)).card + ({a.2,b.2,c.2} : Finset (Fin 3)).card := by decide

theorem six_boundary_pairs_leave_four_endpoints
    (boundary : Finset Cell) (h : boundary.card ≤ 6) :
    ∃ a b c : Cell, a∉boundary ∧ b∉boundary ∧ c∉boundary ∧
      4 ≤ ({a.1,b.1,c.1} : Finset (Fin 3)).card + ({a.2,b.2,c.2} : Finset (Fin 3)).card := by
  classical
  have H : 2 < boundaryᶜ.card := by
    rw [Finset.card_compl]
    change 2 < 9-boundary.card
    omega
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp H
  exact ⟨a,b,c,Finset.mem_compl.mp ha,Finset.mem_compl.mp hb,Finset.mem_compl.mp hc,
    three_distinct_pairs_cover_four a b c hab hac hbc⟩


def sumHull (A B : Fin 3 → Plane) : Set Plane :=
  convexHull ℝ (Set.range (fun p : Cell => A p.1+B p.2))

theorem boundary_sum_pair_supported
    (A B : Fin 3 → Plane) (hnon : (interior (sumHull A B)).Nonempty)
    (p : Cell) (h : A p.1+B p.2∉interior (sumHull A B)) :
    SupportedPair A B p := by
  obtain ⟨f,hf,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) h hnon
  let n : Plane := (f (1,0),f (0,1))
  have ev (x : Plane) : f x=dot2 n x := by
    have e : x.1 • ((1,0):Plane)+x.2 • ((0,1):Plane)=x := by
      ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
    have ee := congrArg f e
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ee
    simpa only [n,dot2,mul_comm] using ee.symm
  have hn : n≠0 := by
    intro hzero
    apply hf
    apply ContinuousLinearMap.ext
    intro z
    change f z=0
    rw [ev,hzero]
    simp [dot2]
  have H (q : Cell) : f (A q.1+B q.2)≤f (A p.1+B p.2) :=
    hmax _ (subset_convexHull ℝ _ ⟨q,rfl⟩)
  refine ⟨n,hn,?_,?_⟩
  · intro i
    have h := H (i,p.2)
    rw [map_add,map_add] at h
    rw [←ev,map_sub]
    linarith
  · intro j
    have h := H (p.1,j)
    rw [map_add,map_add] at h
    rw [←ev,map_sub]
    linarith

theorem disjoint_fans_four_labels_of_interior_pairs
    (A B : Fin 3 → Plane) (Ai : Function.Injective A) (Bi : Function.Injective B)
    (no3A : NoTripleTie A) (no3B : NoTripleTie B) (noShare : NoSharedTopEdge A B)
    (hnon : (interior (sumHull A B)).Nonempty) :
    ∃ a b c : Cell,
      A a.1+B a.2 ∈ interior (sumHull A B) ∧
      A b.1+B b.2 ∈ interior (sumHull A B) ∧
      A c.1+B c.2 ∈ interior (sumHull A B) ∧
      4 ≤ ({a.1,b.1,c.1} : Finset (Fin 3)).card + ({a.2,b.2,c.2} : Finset (Fin 3)).card := by
  classical
  let S := (Finset.univ : Finset Cell).filter (fun p => A p.1+B p.2∉interior (sumHull A B))
  have hs : S.card≤6 := supportedPairs_card_le_six A B Ai Bi no3A no3B noShare S
    (fun p hp => boundary_sum_pair_supported A B hnon p (Finset.mem_filter.mp hp).2)
  obtain ⟨a,b,c,ha,hb,hc,hd⟩ := six_boundary_pairs_leave_four_endpoints S hs
  exact ⟨a,b,c,by simpa [S] using ha,by simpa [S] using hb,by simpa [S] using hc,hd⟩


theorem equilateral_triangle_sum_classification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) (A B : Fin 3 → Plane)
    (Ai : Function.Injective A) (Bi : Function.Injective B)
    (unitA : ∀ i j, i≠j → ‖T (A i-A j)‖=1)
    (unitB : ∀ i j, i≠j → ‖T (B i-B j)‖=1)
    (no3A : NoTripleTie A) (no3B : NoTripleTie B)
    (hnon : (interior (sumHull A B)).Nonempty) :
    (∃ c : Plane, Set.range A = (fun b : Plane => c+b) '' Set.range B) ∨
    (∃ S : Finset Cell, (∀ p∈S, A p.1+B p.2 ∈ interior (sumHull A B)) ∧
       4 ≤ (S.image Prod.fst).card + (S.image Prod.snd).card) := by
  classical
  by_cases H : NoSharedTopEdge A B
  · obtain ⟨a,b,c,ha,hb,hc,hd⟩ :=
      disjoint_fans_four_labels_of_interior_pairs A B Ai Bi no3A no3B H hnon
    right
    refine ⟨{a,b,c},?_,?_⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    · simpa only [Finset.image_insert,Finset.image_singleton] using hd
  · unfold NoSharedTopEdge at H
    push_neg at H
    obtain ⟨n,hn,i,k,hik,topA,tieA,j,l,topB,topBl,hjl⟩ := H
    have tieB : dot2 n (B j-B l)=0 := by
      have a := topB l
      have b := topBl j
      simp only [dot2,Prod.fst_sub,Prod.snd_sub] at a b ⊢
      linarith only [a,b]
    have anti (u v : Plane) : dot2 n (u-v) = -dot2 n (v-u) := by
      simp [dot2]; ring
    have top₁ (q : Fin 3) : dot2 n (A q-A i)≤0 := by
      rw [anti]; linarith only [topA q]
    have top₂ (q : Fin 3) : dot2 n (B q-B j)≤0 := by
      rw [anti]; linarith only [topB q]
    have t₁ : dot2 n (A k-A i)=0 := by rw [anti,tieA,neg_zero]
    have t₂ : dot2 n (B l-B j)=0 := by rw [anti,tieB,neg_zero]
    have no₁ (q : Fin 3) (hqi : q≠i) (hqk : q≠k) : dot2 n (A q-A i)≠0 := by
      rw [anti]
      exact neg_ne_zero.mpr (no3A n hn i k q hik hqi.symm hqk.symm tieA)
    have no₂ (q : Fin 3) (hqj : q≠j) (hql : q≠l) : dot2 n (B q-B j)≠0 := by
      rw [anti]
      exact neg_ne_zero.mpr (no3B n hn j l q hjl hqj.symm hql.symm tieB)
    rcases shared_supporting_edges_shape_dichotomy T A B Ai Bi unitA unitB n hn i k j l hik hjl
      top₁ top₂ t₁ t₂ no₁ no₂ with E|⟨u,v,s,t,hu,hs,ha,hb⟩
    · exact Or.inl E
    · right
      refine ⟨{(u,s),(v,t)}, ?_,?_⟩
      · intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> assumption
      · simp [hu,hs]

theorem det_zero_vectors_proportional {u v : Plane} (hu : u≠0) (h : det2 u v=0) :
    ∃ k : ℝ, v=k • u := by
  by_cases hx : u.1=0
  · have hy : u.2≠0 := by intro H; exact hu (Prod.ext hx H)
    have vx : v.1=0 := by
      dsimp [det2] at h
      rw [hx,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hy
    refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩
    · change v.1=(v.2/u.2)*u.1
      rw [vx,hx,mul_zero]
    · exact (div_mul_cancel₀ _ hy).symm
  · refine ⟨v.1/u.1,Prod.ext (div_mul_cancel₀ _ hx).symm ?_⟩
    change v.2=(v.1/u.1)*u.2
    apply mul_right_cancel₀ hx
    calc
      _ = v.1*u.2 := by dsimp [det2] at h; linarith only [h]
      _ = (v.1/u.1*u.2)*u.1 := by
        rw [mul_right_comm (v.1/u.1) u.2 u.1,div_mul_cancel₀ _ hx]

theorem unit_equilateral_directions_have_nonzero_det
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) {u v : Plane}
    (hu : ‖T u‖=1) (hv : ‖T v‖=1) (hd : ‖T (u-v)‖=1) :
    det2 u v≠0 := by
  have hu0 : u≠0 := by intro e; rw [e,map_zero,norm_zero] at hu; norm_num at hu
  intro e
  obtain ⟨k,rfl⟩ := det_zero_vectors_proportional hu0 e
  rw [map_smul,norm_smul,Real.norm_eq_abs,hu,mul_one] at hv
  have eq : u-k • u=(1-k) • u := by rw [sub_smul,one_smul]
  rw [eq,map_smul,norm_smul,Real.norm_eq_abs,hu,mul_one] at hd
  rcases le_total 0 k with K|K
  · rw [abs_of_nonneg K] at hv
    rw [hv,sub_self,abs_zero] at hd
    norm_num at hd
  · rw [abs_of_nonpos K] at hv
    rw [abs_of_nonneg (by linarith : 0≤1-k)] at hd
    linarith

theorem unit_equilateral_no_triple_tie
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) (A : Fin 3 → Plane)
    (unitA : ∀ i j, i≠j → ‖T (A i-A j)‖=1) : NoTripleTie A := by
  intro f hf i j k hij hik hjk h₁ h₂
  let u := A i-A j
  let v := A i-A k
  have hneg : u-v=A k-A j := by dsimp [u,v]; abel
  have hd := unit_equilateral_directions_have_nonzero_det T (unitA i j hij) (unitA i k hik)
    (show ‖T (u-v)‖=1 by rw [hneg,unitA k j hjk.symm])
  have hx : det2 u v*f.1=0 := by
    calc
      _ = v.2*dot2 f u-u.2*dot2 f v := by simp only [det2,dot2]; ring
      _ = 0 := by change dot2 f u=0 at h₁; change dot2 f v=0 at h₂; rw [h₁,h₂]; ring
  have hy : det2 u v*f.2=0 := by
    calc
      _ = u.1*dot2 f v-v.1*dot2 f u := by simp only [det2,dot2]; ring
      _ = 0 := by change dot2 f u=0 at h₁; change dot2 f v=0 at h₂; rw [h₁,h₂]; ring
  exact hf (Prod.ext ((mul_eq_zero.mp hx).resolve_left hd) ((mul_eq_zero.mp hy).resolve_left hd))


noncomputable def edgeLinear (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p.1 • u+p.2 • v
  map_add' x y := by ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,add_mul] <;> ring
  map_smul' a x := by ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_add] <;> ring

noncomputable def edgeLinearEquiv (u v : Plane) (hd : det2 u v≠0) : Plane ≃ₗ[ℝ] Plane where
  toLinearMap := edgeLinear u v
  invFun p := (det2 p v/det2 u v,det2 u p/det2 u v)
  left_inv p := by
    apply Prod.ext
    · change det2 (p.1 • u+p.2 • v) v/det2 u v=p.1
      apply (div_eq_iff hd).2
      simp [det2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]; ring
    · change det2 u (p.1 • u+p.2 • v)/det2 u v=p.2
      apply (div_eq_iff hd).2
      simp [det2,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]; ring
  right_inv p := by
    apply Prod.ext
    · change (det2 p v/det2 u v)*u.1+(det2 u p/det2 u v)*v.1=p.1
      field_simp
      simp only [det2]; ring
    · change (det2 p v/det2 u v)*u.2+(det2 u p/det2 u v)*v.2=p.2
      field_simp
      simp only [det2]; ring

theorem triangle_with_independent_edges_has_interior {C : Set Plane} (hc : Convex ℝ C)
    {a b c : Plane} (ha : a∈C) (hb : b∈C) (hc' : c∈C)
    (h : det2 (b-a) (c-a)≠0) : (interior C).Nonempty := by
  let L := edgeLinearEquiv (b-a) (c-a) h
  let U : Set Plane := {p | 0<p.1 ∧ 0<p.2 ∧ p.1+p.2<1}
  have op : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have box : (fun p : Plane => a+p) '' (L '' U) ⊆ C := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨p₁,p₂,psum⟩ := hp
    let t := p.1+p.2
    have t0 : 0<t := add_pos p₁ p₂
    have t1 : t<1 := psum
    have s : p.1/t+p.2/t=1 := by rw [←add_div]; exact div_self t0.ne'
    have y := hc hb hc' (div_nonneg p₁.le t0.le) (div_nonneg p₂.le t0.le) s
    have z := hc ha y (sub_nonneg.mpr t1.le) t0.le (show 1-t+t=1 by ring)
    have f₁ : (p.1/t)*t=p.1 := div_mul_cancel₀ _ t0.ne'
    have f₂ : (p.2/t)*t=p.2 := div_mul_cancel₀ _ t0.ne'
    convert z using 1
    change a+(p.1 • (b-a)+p.2 • (c-a)) = (1-t) • a+t • ((p.1/t) • b+(p.2/t) • c)
    rw [smul_add,smul_smul,smul_smul,mul_comm t (p.1/t),f₁,mul_comm t (p.2/t),f₂]
    rw [sub_smul,one_smul,smul_sub,smul_sub,show t=p.1+p.2 by rfl,add_smul]
    abel
  have p0 : ((1/4,1/4):Plane)∈U := by norm_num [U]
  have oL : IsOpen (L '' U) := L.toContinuousLinearEquiv.isOpenMap U op
  have hL : L (1/4,1/4)∈interior (L '' U) :=
    by
      rw [oL.interior_eq]
      exact ⟨(1/4,1/4),p0,rfl⟩
  exact ⟨_,translated_interior_mono a _ hL box⟩

theorem unit_equilateral_triangle_sum_classification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Plane →ₗ[ℝ] E) (A B : Fin 3 → Plane)
    (unitA : ∀ i j, i≠j → ‖T (A i-A j)‖=1)
    (unitB : ∀ i j, i≠j → ‖T (B i-B j)‖=1) :
    (∃ c : Plane, Set.range A = (fun b : Plane => c+b) '' Set.range B) ∨
    (∃ S : Finset Cell, (∀ p∈S, A p.1+B p.2 ∈ interior (sumHull A B)) ∧
       4 ≤ (S.image Prod.fst).card + (S.image Prod.snd).card) := by
  have inj (Q : Fin 3 → Plane) (H : ∀ i j, i≠j → ‖T (Q i-Q j)‖=1) :
      Function.Injective Q := by
    intro i j e
    by_contra h
    have H' := H i j h
    rw [e,sub_self,map_zero,norm_zero] at H'
    norm_num at H'
  apply equilateral_triangle_sum_classification T A B (inj A unitA) (inj B unitB) unitA unitB
    (unit_equilateral_no_triple_tie T A unitA) (unit_equilateral_no_triple_tie T B unitB)
  have mem (j : Fin 3) : A j+B 0∈sumHull A B := subset_convexHull ℝ _ ⟨(j,0),rfl⟩
  apply triangle_with_independent_edges_has_interior (convex_convexHull ℝ _) (mem 0) (mem 1) (mem 2)
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  apply unit_equilateral_directions_have_nonzero_det T (unitA 1 0 (by decide)) (unitA 2 0 (by decide))
  rw [show (A 1-A 0)-(A 2-A 0)=A 1-A 2 by abel]
  exact unitA 1 2 (by decide)

/-- In the fixed limit, two parallel equilateral layers are either
mutual reflections, or the six classes total at most 25. No moving
face hypothesis is used. -/
theorem six_fixed_parallel_layers_count_or_reflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (I J : Fin 3 → Type*) [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
    [∀ i, Nonempty (I i)] [∀ j, Nonempty (J j)]
    (L : Plane →ₗ[ℝ] E) (p q : E) (P Q : Fin 3 → Plane)
    (span : Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))=⊤)
    (h : E →ₗ[ℝ] ℝ) (hp : h (p-q)=1) (hL : ∀ z,h (L z)=0)
    (rank : Module.finrank ℝ h.ker≤2)
    (X : ∀ i,I i → E) (Y : ∀ j,J j → E)
    (XA : ∀ i (a b : I i), a≠b → ‖X i a-X i b‖=1)
    (YB : ∀ i (a b : J i), a≠b → ‖Y i a-Y i b‖=1)
    (sa : ∀ i,Fintype.card (I i)≤6) (sb : ∀ j,Fintype.card (J j)≤6)
    (longA : ∀ i j,i≠j → ‖L (P i-P j)‖=1)
    (longB : ∀ i j,i≠j → ‖L (Q i-Q j)‖=1)
    (long : ∀ i j, ‖(p+L (P i))-(q+L (Q j))‖=1)
    (cross : ∀ i j, LongCrossWitness (X i) (Y j) ((p+L (P i))-(q+L (Q j))) {z | ‖z‖≤1})
    (intraA : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (L (P i-P j)) {z | ‖z‖≤1})
    (intraB : ∀ i j,i≠j → LongCrossWitness (Y i) (Y j) (L (Q i-Q j)) {z | ‖z‖≤1}) :
    (∑ i,Fintype.card (I i))+(∑ j,Fintype.card (J j))≤25 ∨
      ∃ t : Plane, Set.range P=(fun z : Plane => t+z) '' Set.range (fun j => -Q j) := by
  let Q' (j : Fin 3) := -Q j
  have uQ (i j : Fin 3) (ne : i≠j) : ‖L (Q' i-Q' j)‖=1 := by
    rw [show Q' i-Q' j=Q j-Q i by dsimp [Q']; abel]
    exact longB _ _ ne.symm
  rcases unit_equilateral_triangle_sum_classification L P Q' longA uQ with reflect|⟨F,intr,four⟩
  · exact Or.inr reflect
  left
  let A (i : Fin 3) := p+L (P i)
  let B (j : Fin 3) := q+L (Q j)
  let S : Set E := {z | ‖z‖≤1}
  have rep (i j : Fin 3) : A i-B j=(p-q)+L (P i+Q' j) := by
    dsimp [A,B,Q']
    rw [map_add,map_neg]
    abel
  have common (i j : Fin 3) (mem : (i,j)∈F) (f : E →ₗ[ℝ] ℝ)
      (sat : f (A i-B j)=1) (bd : ∀ z∈S, |f z|≤1) : f=h := by
    refine interior_projected_face_unique_support (p-q) L
      (Set.range (fun k : Cell => P k.1+Q' k.2)) (P i+Q' j) (intr (i,j) mem) span f h ?_ ?_ ?_ ?_
    · simpa only [rep] using sat
    · simp [hp,hL]
    · rintro _ ⟨⟨a,b⟩,rfl⟩
      rw [←rep]
      exact (le_abs_self _).trans (bd _ (long a b).le)
    · intro z _
      simp [hp,hL]
  have sameA (i j : Fin 3) : A i-A j=L (P i-P j) := by dsimp [A]; rw [map_sub]; abel
  have sameB (i j : Fin 3) : B i-B j=L (Q i-Q j) := by dsimp [B]; rw [map_sub]; abel
  exact six_fixed_face_classes_le_twenty_five I J A B X Y S h rank
    (F.image Prod.fst) (F.image Prod.snd) four XA YB sa sb
    (fun i j => by rw [sameA,hL]) (fun i j => by rw [sameB,hL])
    cross (fun i j H => by rw [sameA]; exact intraA i j H)
    (fun i j H => by rw [sameB]; exact intraB i j H)
    (by rintro i hi; obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hi
        exact ⟨b,common a b ha⟩)
    (by rintro j hj; obtain ⟨⟨a,b⟩,hb,rfl⟩ := Finset.mem_image.mp hj
        exact ⟨a,common a b hb⟩)

#print axioms six_fixed_parallel_layers_count_or_reflection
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
theorem two_signs_add_absolutes {x y M : ℝ}
    (hp : |x+y|≤M) (hm : |x-y|≤M) :
    |x|+|y|≤M := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith

theorem octahedral_offset_coordinates {x y z : ℝ}
    (h₁ : |x+y|≤|z|) (h₂ : |x-y|≤|z|)
    (h₃ : |x+z|≤|y|) (h₄ : |x-z|≤|y|) :
    x=0 ∧ |y|=|z| := by
  have hp := two_signs_add_absolutes h₁ h₂
  have hq := two_signs_add_absolutes h₃ h₄
  have hx : |x|=0 := le_antisymm (by linarith) (abs_nonneg _)
  exact ⟨abs_eq_zero.mp hx, by linarith⟩

theorem signed_midpoint_cap {s t a b : ℝ}
    (hs : s=-1 ∨ s=1) (ht : t=-1 ∨ t=1)
    (ha : |a|≤1) (hb : |b|≤1)
    (h : (s*a+t*b)/2=1) : a=s ∧ b=t := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases hs with hₛ|hₛ <;> rcases ht with hₜ|hₜ <;>
    subst s <;> subst t <;> constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2]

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

theorem edge_cross_witness_kills_short_difference
    {I J E : Type*} [Nonempty J] [AddCommGroup E] [Module ℝ E]
    (X : I → E) (Y : J → E) (t : E) (S : Set E)
    (W : LongCrossWitness X Y t S) (i j : I) :
    ∃ f : E →ₗ[ℝ] ℝ, f t=1 ∧ f (X j-X i)=0 ∧ ∀ z∈S, |f z|≤1 := by
  let b : J := Classical.choice inferInstance
  obtain ⟨f,ft,fs,F⟩ := W i b
  obtain ⟨g,gt,gs,G⟩ := W j b
  have H := F j b
  have K := G i b
  rw [sub_sub_sub_cancel_right] at H K
  exact cross_support_quotient_certificate t _ _ S f g ft gt H K fs gs

theorem fixed_octahedral_class_le_two
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (V : Fin 3 → E) (ind : LinearIndependent ℝ V)
    (X : I → E) (unit : ∀ i j,i≠j → ‖X i-X j‖=1)
    (cap : ∀ i j, ∀ k : Fin 3,k≠0 → ∀ s : ℝ,s=1 ∨ s= -1 →
      ∃ f : E →ₗ[ℝ] ℝ, f ((1/2:ℝ) • (V 0+s • V k))=1 ∧
        f (X i-X j)=0 ∧ ∀ l, |f (V l)|≤1) :
    Fintype.card I≤2 := by
  let B := Module.Basis.mk ind (ind.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
  have VB (i : Fin 3) : B i=V i := Module.Basis.mk_apply _ _ _
  let R : Fin 3 → E := ![V 1 + V 2,V 1 - V 2,V 0]
  have RI : LinearIndependent ℝ R := by
    rw [Fintype.linearIndependent_iff]
    intro c H k
    have D : (c 0+c 1) • V 1+(c 0-c 1) • V 2+c 2 • V 0=0 := by
      simp only [R,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ] at H
      change c 0 • (V 1+V 2)+c 1 • (V 1-V 2)+c 2 • V 0=0 at H
      linear_combination (norm := module) H
    have dsum : ∑ l : Fin 3, (![c 2,c 0+c 1,c 0-c 1] : Fin 3 → ℝ) l • V l=0 := by
      simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ]
      change c 2 • V 0+(c 0+c 1) • V 1+(c 0-c 1) • V 2=0
      linear_combination (norm := module) D
    have Z := (Fintype.linearIndependent_iff.mp ind) _ dsum
    have z0 : c 2=0 := Z 0
    have z1 : c 0+c 1=0 := Z 1
    have z2 : c 0-c 1=0 := Z 2
    fin_cases k
    · change c 0=0; linarith
    · change c 1=0; linarith
    · exact z0
  have directions (i j : I) : ∃ k : Fin 3, ∃ t : ℝ, X i-X j=t • R k := by
    let d := X i-X j
    let x := B.repr d 0
    let y := B.repr d 1
    let z := B.repr d 2
    have coords : d=x • V 0+y • V 1+z • V 2 := by
      simpa [x,y,z,Fin.sum_univ_three,VB,add_assoc] using (B.sum_repr d).symm
    have sy (s : ℝ) (hs : s=1 ∨ s= -1) : |x+s*y|≤|z| := by
      obtain ⟨f,ft,fd,fb⟩ := cap i j 1 (by decide) s hs
      have ft' : (1*f (V 0)+s*f (V 1))/2=1 := by
        simp only [map_smul,map_add,smul_eq_mul] at ft
        linarith
      obtain ⟨p,q⟩ := signed_midpoint_cap (Or.inr rfl) (hs.symm) (fb 0) (fb 1) ft'
      change f d=0 at fd
      rw [coords,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,p,q,mul_one] at fd
      have eq : x+s*y= -(z*f (V 2)) := by linarith
      rw [eq,abs_neg,abs_mul]
      simpa using mul_le_mul_of_nonneg_left (fb 2) (abs_nonneg z)
    have sz (s : ℝ) (hs : s=1 ∨ s= -1) : |x+s*z|≤|y| := by
      obtain ⟨f,ft,fd,fb⟩ := cap i j 2 (by decide) s hs
      have ft' : (1*f (V 0)+s*f (V 2))/2=1 := by
        simp only [map_smul,map_add,smul_eq_mul] at ft
        linarith
      obtain ⟨p,q⟩ := signed_midpoint_cap (Or.inr rfl) (hs.symm) (fb 0) (fb 2) ft'
      change f d=0 at fd
      rw [coords,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,p,q,mul_one] at fd
      have eq : x+s*z= -(y*f (V 1)) := by linarith
      rw [eq,abs_neg,abs_mul]
      simpa using mul_le_mul_of_nonneg_left (fb 1) (abs_nonneg y)
    obtain ⟨xz,eqabs⟩ := octahedral_offset_coordinates
      (by simpa using sy 1 (Or.inl rfl)) (by simpa [sub_eq_add_neg] using sy (-1) (Or.inr rfl))
      (by simpa using sz 1 (Or.inl rfl)) (by simpa [sub_eq_add_neg] using sz (-1) (Or.inr rfl))
    rcases abs_eq_abs.mp eqabs with e|e
    · refine ⟨0,y,?_⟩
      change d=y • (V 1+V 2)
      rw [coords,xz,←e]
      module
    · refine ⟨1,y,?_⟩
      change d=y • (V 1-V 2)
      rw [coords,xz,show z= -y by linarith]
      module
  by_contra! large
  let p : Fin 3 → I := (Fintype.equivFin I).symm ∘ Fin.castLE large
  have inj : Function.Injective p :=
    (Fintype.equivFin I).symm.injective.comp (Fin.castLE_injective large)
  exact equilateral_triple_excluded_by_three_independent_rays (X ∘ p) R RI
    (fun i j h => unit _ _ (inj.ne h)) (fun i j _ => directions (p i) (p j))

#print axioms fixed_octahedral_class_le_two

def octSign (b : Bool) : ℝ := if b then 1 else -1

theorem fixed_octahedral_six_classes_le_twelve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (V : Fin 3 → E) (ind : LinearIndependent ℝ V)
    (I : Bool → Fin 3 → Type*) [∀ b i,Fintype (I b i)] [∀ b i,Nonempty (I b i)]
    (X : ∀ b i,I b i → E)
    (unit : ∀ b i (p q : I b i),p≠q → ‖X b i p-X b i q‖=1)
    (Vn : ∀ i,‖V i‖=1)
    (c : E) (Q : Bool → Fin 3 → E)
    (rep : ∀ b i,Q b i=c+(octSign b/2) • V i)
    (W : ∀ b b' i i', (b,i)≠(b',i') →
      LongCrossWitness (X b i) (X b' i') (Q b i-Q b' i') {z | ‖z‖≤1}) :
    (∑ b : Bool,∑ i,Fintype.card (I b i))≤12 := by
  have bounds (b : Bool) (i : Fin 3) : Fintype.card (I b i)≤2 := by
    let π := Equiv.swap (0:Fin 3) i
    let U (j : Fin 3) := octSign b • V (π j)
    have pi0 : π 0=i := Equiv.swap_apply_left _ _
    have n0 : octSign b≠0 := by cases b <;> norm_num [octSign]
    have Un (j) : ‖U j‖=1 := by
      change ‖octSign b • V (π j)‖=1
      rw [norm_smul,Real.norm_eq_abs,Vn,mul_one]
      cases b <;> norm_num [octSign]
    have Ui : LinearIndependent ℝ U := by
      have B := ind.comp π π.injective
      rw [Fintype.linearIndependent_iff]
      intro w H k
      have Z : ∑ j,w j • V (π j)=0 := by
        have H' : octSign b • (∑ j,w j • V (π j))=0 := by
          rw [Finset.smul_sum]
          simpa only [U,smul_comm (octSign b)] using H
        exact (smul_eq_zero.mp H').resolve_left n0
      exact (Fintype.linearIndependent_iff.mp B) w Z k
    apply fixed_octahedral_class_le_two dim U Ui (X b i) (unit b i)
    intro a d k k0 s sign
    have pi_ne : π k≠i := by
      intro H
      exact k0 (π.injective (H.trans pi0.symm))
    have pairNe (b' : Bool) : (b,i)≠(b',π k) := by
      intro H
      exact pi_ne (congrArg Prod.snd H).symm
    have get (b' : Bool) (H : Q b i-Q b' (π k)=(1/2:ℝ) • (U 0+s • U k)) :
        ∃ f : E →ₗ[ℝ] ℝ, f ((1/2:ℝ) • (U 0+s • U k))=1 ∧
          f (X b i a-X b i d)=0 ∧ ∀ l, |f (U l)|≤1 := by
      obtain ⟨f,ft,fv,fs⟩ := edge_cross_witness_kills_short_difference
        (X b i) (X b' (π k)) _ _ (W b b' i (π k) (pairNe b')) d a
      exact ⟨f,H ▸ ft,fv,fun l => fs _ (Un l).le⟩
    rcases sign with h|h
    · apply get (!b)
      rw [rep,rep,h,one_smul]
      dsimp [U]
      rw [pi0]
      cases b <;> simp [octSign] <;> module
    · apply get b
      rw [rep,rep,h]
      dsimp [U]
      rw [pi0]
      cases b <;> simp [octSign,neg_smul] <;> module
  have H : (∑ b : Bool,∑ i,Fintype.card (I b i))≤∑ _ : Bool,∑ _ : Fin 3,(2:ℕ) :=
    Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun i _ => bounds b i))
  simpa using H

#print axioms fixed_octahedral_six_classes_le_twelve

theorem affine_octahedron_axes_independent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Fin 3 → E) (C : E) (paired : ∀ i,A i+B i=C)
    (h : E →ₗ[ℝ] ℝ) (hV : ∀ i,h (A i-B i)=1)
    (longA : ∀ i j,i≠j → ‖A i-A j‖=1) :
    LinearIndependent ℝ (fun i => A i-B i) := by
  have ip : LinearIndependent ℝ ![A 1-A 0,A 2-A 0] := by
    rw [linearIndependent_fin2]
    constructor
    · intro H
      have U := longA 2 0 (by decide)
      rw [show A 2-A 0=0 from H,norm_zero] at U
      norm_num at U
    · intro t H
      exact equilateral_triple_not_collinear (A 0) (A 2) (A 1)
        (longA 2 0 (by decide)) (longA 1 0 (by decide)) (longA 1 2 (by decide))
        t H.symm
  rw [Fintype.linearIndependent_iff]
  intro w H k
  have W := congrArg h H
  simp only [map_sum,map_smul,smul_eq_mul,hV,mul_one,map_zero] at W
  rw [Fin.sum_univ_three] at H W
  have E' (i : Fin 3) : A i-B i=(2:ℝ) • A i-C := by
    linear_combination (norm := module) -(paired i)
  simp_rw [E'] at H
  have T : w 1 • (A 1-A 0)+w 2 • (A 2-A 0)=0 := by
    have D : (w 0+w 1+w 2) • (A 0-(1/2:ℝ) • C)=0 := by rw [W,zero_smul]
    linear_combination (norm := module) (1/2:ℝ) • H - D
  have z := (Fintype.linearIndependent_iff.mp ip) ![w 1,w 2]
    (by simpa [Fin.sum_univ_two] using T)
  have z1 : w 1=0 := z 0
  have z2 : w 2=0 := z 1
  have z0 : w 0=0 := by linarith
  fin_cases k <;> assumption

universe uClasses

theorem reflected_fixed_six_classes_le_twelve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I J : Fin 3 → Type uClasses) [∀ i,Fintype (I i)] [∀ j,Fintype (J j)]
    [∀ i,Nonempty (I i)] [∀ j,Nonempty (J j)]
    (A B : Fin 3 → E) (X : ∀ i,I i → E) (Y : ∀ j,J j → E)
    (C : E) (σ : Equiv.Perm (Fin 3)) (pair : ∀ i, A i+B (σ i)=C)
    (h : E →ₗ[ℝ] ℝ) (hh : ∀ i,h (A i-B (σ i))=1)
    (longA : ∀ i j,i≠j → ‖A i-A j‖=1)
    (long : ∀ i j,‖A i-B j‖=1)
    (XA : ∀ i (a b : I i),a≠b → ‖X i a-X i b‖=1)
    (YB : ∀ j (a b : J j),a≠b → ‖Y j a-Y j b‖=1)
    (cross : ∀ i j, LongCrossWitness (X i) (Y j) (A i-B j) {z | ‖z‖≤1})
    (intraA : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (A i-A j) {z | ‖z‖≤1})
    (intraB : ∀ i j,i≠j → LongCrossWitness (Y i) (Y j) (B i-B j) {z | ‖z‖≤1}) :
    (∑ i,Fintype.card (I i))+(∑ j,Fintype.card (J j))≤12 := by
  let V (i : Fin 3) := A i-B (σ i)
  have Vi := affine_octahedron_axes_independent A (B ∘ σ) C pair h hh longA
  let K (b : Bool) (i : Fin 3) := if b then I i else J (σ i)
  let Z (b : Bool) (i : Fin 3) : K b i → E := by
    cases b
    · exact Y (σ i)
    · exact X i
  let R (b : Bool) (i : Fin 3) := if b then A i else B (σ i)
  have Rf (b : Bool) (i : Fin 3) : R b i=(1/2:ℝ) • C+(octSign b/2) • V i := by
    have H := pair i
    cases b <;> simp [R,V,octSign] <;> linear_combination (norm := module) (1/2:ℝ) • H
  have Zu (b : Bool) (i : Fin 3) (p q : K b i) (ne : p≠q) : ‖Z b i p-Z b i q‖=1 := by
    cases b
    · exact YB _ _ _ ne
    · exact XA _ _ _ ne
  have W (b b' : Bool) (i j : Fin 3) (ne : (b,i)≠(b',j)) :
      LongCrossWitness (Z b i) (Z b' j) (R b i-R b' j) {z | ‖z‖≤1} := by
    cases b <;> cases b'
    · exact intraB _ _ (fun H => ne (congrArg (Prod.mk false) (σ.injective H)))
    · have H := (cross j (σ i)).reverse
      change LongCrossWitness (Y (σ i)) (X j) (B (σ i)-A j) {z | ‖z‖≤1}
      simpa only [neg_sub] using H
    · exact cross i (σ j)
    · exact intraA _ _ (fun H => ne (congrArg (Prod.mk true) H))
  letI (b : Bool) (i : Fin 3) : Fintype (K b i) := by cases b <;> dsimp [K] <;> infer_instance
  letI (b : Bool) (i : Fin 3) : Nonempty (K b i) := by cases b <;> dsimp [K] <;> infer_instance
  have F := fixed_octahedral_six_classes_le_twelve dim V Vi K Z Zu
    (fun i => long i (σ i)) ((1/2:ℝ) • C) R Rf W
  rw [Fintype.sum_bool] at F
  have E' : ∑ i,Fintype.card (J (σ i))=∑ i,Fintype.card (J i) :=
    Equiv.sum_comp σ (fun i => Fintype.card (J i))
  change (∑ i,Fintype.card (I i))+(∑ i,Fintype.card (J (σ i)))≤12 at F
  rw [E'] at F
  exact F

#print axioms reflected_fixed_six_classes_le_twelve

/-- The fixed-limit six-class branch with representatives partitioned into
two parallel triples. Both reflected and nonreflected cases are covered. -/
theorem six_fixed_parallel_layers_complete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I J : Fin 3 → Type uClasses) [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
    [∀ i, Nonempty (I i)] [∀ j, Nonempty (J j)]
    (L : Plane →ₗ[ℝ] E) (p q : E) (P Q : Fin 3 → Plane)
    (span : Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))=⊤)
    (h : E →ₗ[ℝ] ℝ) (hp : h (p-q)=1) (hL : ∀ z,h (L z)=0)
    (rank : Module.finrank ℝ h.ker≤2)
    (X : ∀ i,I i → E) (Y : ∀ j,J j → E)
    (XA : ∀ i (a b : I i), a≠b → ‖X i a-X i b‖=1)
    (YB : ∀ i (a b : J i), a≠b → ‖Y i a-Y i b‖=1)
    (sa : ∀ i,Fintype.card (I i)≤6) (sb : ∀ j,Fintype.card (J j)≤6)
    (longA : ∀ i j,i≠j → ‖L (P i-P j)‖=1)
    (longB : ∀ i j,i≠j → ‖L (Q i-Q j)‖=1)
    (long : ∀ i j, ‖(p+L (P i))-(q+L (Q j))‖=1)
    (cross : ∀ i j, LongCrossWitness (X i) (Y j) ((p+L (P i))-(q+L (Q j))) {z | ‖z‖≤1})
    (intraA : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (L (P i-P j)) {z | ‖z‖≤1})
    (intraB : ∀ i j,i≠j → LongCrossWitness (Y i) (Y j) (L (Q i-Q j)) {z | ‖z‖≤1}) :
    (∑ i,Fintype.card (I i))+(∑ j,Fintype.card (J j))≤25 := by
  rcases six_fixed_parallel_layers_count_or_reflection I J L p q P Q span h hp hL rank
    X Y XA YB sa sb longA longB long cross intraA intraB with done|⟨c,H⟩
  · exact done
  classical
  have matched (i : Fin 3) : ∃ j,P i=c+ -Q j := by
    have mem : P i∈(fun z : Plane => c+z) '' Set.range (fun j => -Q j) :=
      H ▸ Set.mem_range_self i
    obtain ⟨_,⟨j,rfl⟩,E'⟩ := mem
    exact ⟨j,E'.symm⟩
  choose m hm using matched
  have mi : Function.Injective m := by
    intro a b K
    by_contra ne
    have Z : P a=P b := by rw [hm a,hm b,K]
    have U := longA a b ne
    rw [Z,sub_self,map_zero,norm_zero] at U
    norm_num at U
  let σ := Equiv.ofBijective m ⟨mi,Finite.injective_iff_surjective.mp mi⟩
  let A (i : Fin 3) := p+L (P i)
  let B (j : Fin 3) := q+L (Q j)
  have paired (i : Fin 3) : A i+B (σ i)=p+q+L c := by
    dsimp [A,B]
    change p+L (P i)+(q+L (Q (m i)))=_
    rw [hm,map_add,map_neg]
    abel
  have horizontalA (i j : Fin 3) : A i-A j=L (P i-P j) := by dsimp [A]; rw [map_sub]; abel
  have horizontalB (i j : Fin 3) : B i-B j=L (Q i-Q j) := by dsimp [B]; rw [map_sub]; abel
  have Hh (i) : h (A i-B (σ i))=1 := by
    have E : A i-B (σ i)=p-q+L (P i-Q (σ i)) := by
      dsimp [A,B]
      rw [map_sub]
      abel
    rw [E,map_add,hp,hL,add_zero]
  have M := reflected_fixed_six_classes_le_twelve dim I J A B X Y (p+q+L c) σ paired h Hh
    (fun i j ne => by rw [horizontalA]; exact longA i j ne) long XA YB cross
    (fun i j ne => by rw [horizontalA]; exact intraA i j ne)
    (fun i j ne => by rw [horizontalB]; exact intraB i j ne)
  omega

#print axioms six_fixed_parallel_layers_complete
def affineMoment {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (R : ι → E) : (ι → ℝ) →ₗ[ℝ] ℝ×E :=
  { toFun := fun w => (∑ i,w i,∑ i,w i • R i)
    map_add' := by
      intro a b
      ext
      · exact Finset.sum_add_distrib
      · simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c a
      ext
      · simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      · simp [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum] }

theorem affineMoment_single
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (R : ι → E) (i : ι) :
    affineMoment R (Pi.single i 1)=(1,R i) := by
  ext <;> simp [affineMoment,Pi.single_apply,ite_smul]

theorem affineMoment_surjective_of_equilateral
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (R : ι → E) (unit : ∀ i j,i≠j → ‖R i-R j‖=1) (big : 5≤Fintype.card ι) :
    Function.Surjective (affineMoment R) := by
  classical
  have ins : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let a : ι := Classical.choice ins
  let L := affineMoment R
  let M := L.range.comap (LinearMap.inr ℝ ℝ E)
  have col (i : ι) : ((1:ℝ),R i)∈L.range := ⟨Pi.single i 1,affineMoment_single R i⟩
  have incl : shortOffsetSpan R (R a)≤M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,⟨i,rfl⟩,rfl⟩
    change ((0:ℝ),R i-R a)∈L.range
    have K := L.range.sub_mem (col i) (col a)
    simpa using K
  have top : M=⊤ := top_unique ((five_class_points_span_ambient dim R (R a) unit big) ▸ incl)
  have zero (v : E) : ((0:ℝ),v)∈L.range :=
    show v∈M by rw [top]; trivial
  rintro ⟨r,v⟩
  have H := L.range.add_mem (L.range.smul_mem r (col a)) (zero (v-r • R a))
  have H' : (r,v)∈L.range := by
    convert H using 1
    · simp [Prod.smul_mk,smul_eq_mul]
  exact H'

theorem affineMoment_six_ker_finrank_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (R : Fin 6 → E) (unit : ∀ i j,i≠j → ‖R i-R j‖=1) :
    Module.finrank ℝ (affineMoment R).ker=2 := by
  have H := (affineMoment R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (affineMoment_surjective_of_equilateral dim R unit (by simp)),
    finrank_top,Module.finrank_prod,Module.finrank_self,dim,Module.finrank_pi] at H
  simp at H
  omega

/-- Every label occurs in some affine relation: the other five points
already have full affine span. -/
theorem affineMoment_kernel_uses_every_index
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (R : Fin 6 → E) (unit : ∀ i j,i≠j → ‖R i-R j‖=1) (i : Fin 6) :
    ∃ w : (affineMoment R).ker, (w.val i)=1 := by
  let S (j : Fin 5) := R (i.succAbove j)
  have sI : Function.Injective i.succAbove := (Fin.succAboveEmb i).injective
  obtain ⟨v,H⟩ := affineMoment_surjective_of_equilateral dim S
    (fun a b ne => unit _ _ (sI.ne ne)) (by simp) (1,R i)
  let w (j : Fin 6) : ℝ :=
    if h : j=i then 1 else -(v (Classical.choose (Fin.exists_succAbove_eq h)))
  have wi : w i=1 := by simp [w]
  have wj (j : Fin 5) : w (i.succAbove j)= -v j := by
    have ne := Fin.succAbove_ne i j
    simp only [w,dif_neg ne]
    congr 2
    exact sI (Classical.choose_spec (Fin.exists_succAbove_eq ne))
  refine ⟨⟨w,?_⟩,wi⟩
  have Hv1 : ∑ j,v j=1 := congrArg Prod.fst H
  have Hv2 : ∑ j,v j • S j=R i := congrArg Prod.snd H
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · change ∑ j,w j=0
    rw [Fin.sum_univ_succAbove _ i,wi]
    simp_rw [wj]
    rw [Finset.sum_neg_distrib,Hv1]
    norm_num
  · change ∑ j,w j • R j=0
    rw [Fin.sum_univ_succAbove _ i,wi,one_smul]
    simp_rw [wj,neg_smul]
    rw [Finset.sum_neg_distrib]
    change R i+ -(∑ j,v j • S j)=0
    rw [Hv2,add_neg_cancel]

#print axioms affineMoment_kernel_uses_every_index

def momentGaleDet (a b : ℝ×ℝ) : ℝ := a.1*b.2-a.2*b.1

theorem six_gale_representation_from_affine_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (R : Fin 6 → E)
    (unit : ∀ i j,i≠j → ‖R i-R j‖=1) :
    ∃ G : Fin 6 → ℝ×ℝ,
      (∀ i,G i≠0) ∧
      (∀ i,∃ j,momentGaleDet (G i) (G j)≠0) ∧
      (∀ i,(∑ j,momentGaleDet (G i) (G j))=0 ∧
        ∑ j,momentGaleDet (G i) (G j) • R j=0) ∧
      (∀ S : Finset (Fin 6), (∑ j∈S,G j)=0 →
        ∃ h : E →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ i,h (R i)+b=if i∈S then 1 else 0) := by
  classical
  let L := affineMoment R
  let K := L.ker
  have dimK : Module.finrank ℝ K=2 := affineMoment_six_ker_finrank_two dim R unit
  let B := (Module.finBasis ℝ K).reindex (finCongr dimK)
  let G (i : Fin 6) := ((B 0).val i,(B 1).val i)
  have expand (v : K) (i : Fin 6) :
      v.val i=B.repr v 0*(G i).1+B.repr v 1*(G i).2 := by
    have H := congrArg (fun a : K => a.val i) (B.sum_repr v).symm
    rw [Fin.sum_univ_two] at H
    exact H
  have nonzero (i : Fin 6) : G i≠0 := by
    intro H
    obtain ⟨v,vi⟩ := affineMoment_kernel_uses_every_index dim R unit i
    have e := expand v i
    rw [vi,H] at e
    norm_num at e
  let rel (i : Fin 6) : K := (G i).1 • B 1-(G i).2 • B 0
  have rel_eq (i j : Fin 6) : (rel i).val j=momentGaleDet (G i) (G j) := rfl
  have row (i : Fin 6) : ∃ j,momentGaleDet (G i) (G j)≠0 := by
    by_contra! H
    have zero : rel i=0 := by
      apply Subtype.ext
      funext j
      exact H j
    have a := congrArg (fun v : K => B.equivFun v 1) zero
    have b := congrArg (fun v : K => B.equivFun v 0) zero
    simp [rel,Module.Basis.equivFun_self,smul_eq_mul] at a b
    exact nonzero i (Prod.ext a b)
  refine ⟨G,nonzero,row,?_,?_⟩
  · intro i
    have H : L (rel i).val=0 := LinearMap.mem_ker.mp (rel i).property
    exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
  · intro S sumG
    let F : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => ∑ i∈S,w i
        map_add' := by intro a b; exact Finset.sum_add_distrib
        map_smul' := by intro c a; simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum] }
    have kills (v : K) : F v.val=0 := by
      change ∑ i∈S,v.val i=0
      simp_rw [expand v]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      have a := congrArg Prod.fst sumG
      have b := congrArg Prod.snd sumG
      simp only [Prod.fst_sum,Prod.snd_sum,Prod.fst_zero,Prod.snd_zero] at a b
      rw [a,b,mul_zero,mul_zero,add_zero]
    obtain ⟨T,hT⟩ := LinearMap.exists_rightInverse_of_surjective L
      (LinearMap.range_eq_top.mpr (affineMoment_surjective_of_equilateral dim R unit (by simp)))
    have eval (v : Fin 6 → ℝ) : F v=(F.comp T) (L v) := by
      have hz : L (v-T (L v))=0 := by
        rw [map_sub]
        have H := DFunLike.congr_fun hT (L v)
        change L (T (L v))=L v at H
        rw [H,sub_self]
      have H := kills ⟨v-T (L v),LinearMap.mem_ker.mpr hz⟩
      change F (v-T (L v))=0 at H
      rw [map_sub] at H
      exact sub_eq_zero.mp H
    let h := (F.comp T).comp (LinearMap.inr ℝ ℝ E)
    let b := (F.comp T) (1,0)
    refine ⟨h,b,?_⟩
    intro i
    have H := eval (Pi.single i 1)
    rw [show L (Pi.single i 1)=(1,R i) from affineMoment_single R i] at H
    have sumOne : (∑ j∈S, Pi.single i (1:ℝ) j)=if i∈S then 1 else 0 := by
      simp only [Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change (F.comp T) ((0:ℝ),R i)+(F.comp T) (1,0)=_
    rw [←map_add]
    rw [show ((0:ℝ),R i)+(1,0)=(1,R i) by simp]
    exact H.symm.trans sumOne

#print axioms six_gale_representation_from_affine_moment
def galeZero (z : Fin 6 → Bool) (i j : Fin 6) : Bool :=
  i == j || ((i.val+1 == j.val) && z i) || ((j.val+1 == i.val) && z j)

def galePlus (e : Fin 6 → Bool) (i j : Fin 6) : Bool :=
  if i<j then e i == e j else !(e i == e j)

def galeRowSide (e z : Fin 6 → Bool) (i : Fin 6) (s : Bool) : ℕ :=
  (Finset.univ.filter (fun j => galeZero z i j=false ∧ galePlus e i j=s)).card

def GaleAllRows (e z : Fin 6 → Bool) : Prop :=
  ∀ i, 2≤galeRowSide e z i true ∧ 2≤galeRowSide e z i false

instance (e z : Fin 6 → Bool) : Decidable (GaleAllRows e z) := by unfold GaleAllRows; infer_instance

def GaleAllDominates (e z : Fin 6 → Bool) (i j k : Fin 6) : Prop :=
  galeZero z i j=false ∧ galeZero z i k=false ∧
    ((galeRowSide e z i true=2 ∧ galeRowSide e z i false=2) ∨
      (galePlus e i j≠galePlus e i k ∧ galeRowSide e z i (galePlus e i j)=2))

instance (e z : Fin 6 → Bool) (i j k : Fin 6) : Decidable (GaleAllDominates e z i j k) := by
  unfold GaleAllDominates
  infer_instance

def GaleAllQuadruple (e z : Fin 6 → Bool) (i j k l : Fin 6) : Prop :=
  i<j ∧ j<k ∧ k<l ∧
    ((galeZero z i l=false ∧ galeZero z j k=false ∧
       ((GaleAllDominates e z i j k ∧ GaleAllDominates e z l k j) ∨
        (GaleAllDominates e z j i l ∧ GaleAllDominates e z k l i))) ∨
     (galeZero z i j=false ∧ galeZero z k l=false ∧
       ((GaleAllDominates e z i l k ∧ GaleAllDominates e z j k l) ∨
        (GaleAllDominates e z l i j ∧ GaleAllDominates e z k j i))))

instance (e z : Fin 6 → Bool) (i j k l : Fin 6) : Decidable (GaleAllQuadruple e z i j k l) := by
  unfold GaleAllQuadruple
  infer_instance

def GaleAllTriangle (e z : Fin 6 → Bool) (i j k : Fin 6) : Prop :=
  i<j ∧ j<k ∧ galePlus e i j=galePlus e j k ∧
    galePlus e i j≠galePlus e i k ∧
    ((GaleAllDominates e z i j k ∧ GaleAllDominates e z j k i ∧ GaleAllDominates e z k i j) ∨
     (GaleAllDominates e z i k j ∧ GaleAllDominates e z j i k ∧ GaleAllDominates e z k j i))

instance (e z : Fin 6 → Bool) (i j k : Fin 6) : Decidable (GaleAllTriangle e z i j k) := by
  unfold GaleAllTriangle
  infer_instance

inductive GaleCert where
  | quad (i j k l : Fin 6)
  | tri (i j k : Fin 6)
  | bad

def galeCertTable : ℕ → ℕ → GaleCert
  | 0, m => match m with
    | 10 => .quad 0 1 2 3
    | 12 => .tri 0 2 4
    | 18 => .quad 0 1 3 5
    | 20 => .quad 0 1 3 4
    | 21 => .quad 0 2 3 4
    | 22 => .quad 0 2 4 5
    | 25 => .tri 0 2 4
    | 26 => .quad 0 1 2 4
    | _ => .bad
  | 1, m => match m with
    | 12 => .tri 0 2 4
    | 20 => .quad 0 2 3 4
    | 21 => .quad 0 2 3 4
    | 22 => .quad 0 2 3 4
    | 25 => .tri 0 2 4
    | 26 => .tri 0 3 5
    | _ => .bad
  | 2, m => match m with
    | 10 => .tri 0 1 4
    | 12 => .tri 0 2 4
    | 18 => .quad 0 1 3 4
    | 20 => .quad 0 1 3 4
    | 22 => .quad 0 1 4 5
    | 25 => .tri 0 1 4
    | _ => .bad
  | 4, m => match m with
    | 12 => .tri 0 2 4
    | 18 => .quad 0 1 2 5
    | 21 => .tri 0 3 4
    | 22 => .quad 0 1 2 4
    | 25 => .tri 0 2 4
    | 26 => .quad 0 1 2 4
    | _ => .bad
  | 5, m => match m with
    | 12 => .quad 0 2 4 5
    | 21 => .quad 0 2 4 5
    | 22 => .quad 0 2 4 5
    | 25 => .quad 0 2 4 5
    | 26 => .quad 0 2 4 5
    | _ => .bad
  | 8, m => match m with
    | 10 => .quad 0 1 2 3
    | 12 => .tri 0 2 4
    | 18 => .quad 0 1 2 3
    | 20 => .tri 0 2 3
    | 25 => .tri 0 2 3
    | 26 => .quad 0 1 2 3
    | _ => .bad
  | 9, m => match m with
    | 12 => .tri 0 2 4
    | 20 => .tri 0 2 3
    | 25 => .tri 0 2 3
    | 26 => .tri 0 3 5
    | _ => .bad
  | 10, m => match m with
    | 10 => .quad 0 1 3 5
    | 12 => .quad 0 1 3 5
    | 18 => .quad 0 1 3 5
    | 20 => .quad 0 1 3 5
    | 25 => .quad 0 1 3 5
    | _ => .bad
  | 16, m => match m with
    | 10 => .quad 0 1 2 3
    | 12 => .tri 0 2 4
    | 21 => .quad 0 1 2 4
    | 22 => .tri 0 2 5
    | 25 => .tri 0 2 4
    | 26 => .quad 0 1 2 4
    | _ => .bad
  | 17, m => match m with
    | 12 => .quad 0 2 3 4
    | 21 => .quad 0 2 3 4
    | 22 => .quad 0 2 3 4
    | 25 => .quad 0 2 3 4
    | 26 => .quad 0 2 3 4
    | _ => .bad
  | 18, m => match m with
    | 10 => .tri 0 1 4
    | 12 => .tri 0 2 4
    | 22 => .tri 0 1 5
    | 25 => .tri 0 1 4
    | _ => .bad
  | 20, m => match m with
    | 12 => .quad 0 1 2 4
    | 21 => .quad 0 1 2 4
    | 22 => .quad 0 1 2 4
    | 25 => .quad 0 1 2 4
    | 26 => .quad 0 1 2 4
    | _ => .bad
  | 21, m => match m with
    | 12 => .tri 0 2 4
    | 21 => .tri 0 3 4
    | 22 => .tri 0 2 5
    | 25 => .tri 0 2 4
    | 26 => .tri 0 3 5
    | _ => .bad
  | _, _ => .bad

def galeCode (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+
  (if f 3 then 8 else 0)+(if f 4 then 16 else 0)

def galeLookup (e z : Fin 6 → Bool) : GaleCert :=
  galeCertTable (galeCode z) (galeCode (fun i => e i != e 5))

def GaleCertOK (e z : Fin 6 → Bool) : GaleCert → Prop
  | .quad i j k l => GaleAllQuadruple e z i j k l
  | .tri i j k => GaleAllTriangle e z i j k
  | .bad => False

instance (e z : Fin 6 → Bool) (C : GaleCert) : Decidable (GaleCertOK e z C) := by
  cases C <;> unfold GaleCertOK <;> infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem gale_cert_table_checked :
    ∀ e z : Fin 6 → Bool, GaleAllRows e z → GaleCertOK e z (galeLookup e z) := by decide

theorem gale_all_six_finite_pattern_dichotomy
    (e z : Fin 6 → Bool) (rows : GaleAllRows e z) :
    (∃ i j k l,GaleAllQuadruple e z i j k l) ∨
    ∃ i j k,GaleAllTriangle e z i j k := by
  have T := gale_cert_table_checked e z rows
  cases H : galeLookup e z with
  | quad i j k l => rw [H] at T; exact Or.inl ⟨i,j,k,l,T⟩
  | tri i j k => rw [H] at T; exact Or.inr ⟨i,j,k,T⟩
  | bad => rw [H] at T; exact False.elim T

#print axioms gale_all_six_finite_pattern_dichotomy

def galeDet (u v : ℝ×ℝ) : ℝ := u.1*v.2-u.2*v.1

theorem galeDet_swap (u v : ℝ×ℝ) : galeDet v u= -galeDet u v := by unfold galeDet; ring

theorem abs_galeDet_swap (u v : ℝ×ℝ) : |galeDet v u|=|galeDet u v| := by
  rw [galeDet_swap,abs_neg]

theorem gale_plucker (a b c d : ℝ×ℝ) :
    galeDet a c*galeDet b d=galeDet a b*galeDet c d+galeDet a d*galeDet b c := by
  unfold galeDet
  ring

theorem gale_zero_pairing_forces_zero {u v x : ℝ×ℝ} (uv : galeDet u v≠0)
    (a : galeDet u x=0) (b : galeDet v x=0) : x=0 := by
  have H : galeDet u v*x.1=0 := by
    unfold galeDet at *
    linear_combination v.1*a-u.1*b
  have K : galeDet u v*x.2=0 := by
    unfold galeDet at *
    linear_combination v.2*a-u.2*b
  exact Prod.ext ((mul_eq_zero.mp H).resolve_left uv) ((mul_eq_zero.mp K).resolve_left uv)

def galeSignVal (e : Bool) : ℝ := if e then 1 else -1

/-- The finite Gale patterns, plus a single Plücker identity for each
obstruction, force three columns to sum to zero. This includes zeros
from adjacent equal projective slopes. -/
theorem gale_six_zero_triple_of_signed_order
    (G : Fin 6 → ℝ×ℝ) (e z : Fin 6 → Bool)
    (Dzero : ∀ i j, galeZero z i j=false ↔ galeDet (G i) (G j)≠0)
    (order : ∀ i j,i<j →
      galeDet (G i) (G j)=if galePlus e i j then |galeDet (G i) (G j)| else -|galeDet (G i) (G j)|)
    (rows : GaleAllRows e z)
    (cmp : ∀ i j k,GaleAllDominates e z i j k →
      |galeDet (G i) (G k)|≤|galeDet (G i) (G j)|) :
    ∃ i j k : Fin 6, i<j ∧ j<k ∧ G i+G j+G k=0 := by
  let a (i j : Fin 6) := |galeDet (G i) (G j)|
  have cmp' (i j k) (C : GaleAllDominates e z i j k) : a i k≤a i j := cmp _ _ _ C
  have nn (i j) : 0≤a i j := abs_nonneg _
  have pp (i j) (h : galeZero z i j=false) : 0<a i j :=
    abs_pos.mpr ((Dzero _ _).mp h)
  have sym (i j) : a i j=a j i := abs_galeDet_swap (G j) (G i)
  let H (i) := galeSignVal (e i) • G i
  have Hab (i j) (lt : i<j) : galeDet (H i) (H j)=a i j := by
    have raw : galeDet (H i) (H j)=galeSignVal (e i)*galeSignVal (e j)*galeDet (G i) (G j) := by
      dsimp [H,galeDet]
      change (galeSignVal (e i)*(G i).1)*(galeSignVal (e j)*(G j).2)-
          (galeSignVal (e i)*(G i).2)*(galeSignVal (e j)*(G j).1)=_
      ring
    rw [raw,order i j lt]
    cases Ei : e i <;> cases Ej : e j <;> simp [galeSignVal,galePlus,lt,Ei,Ej,a]
  rcases gale_all_six_finite_pattern_dichotomy e z rows with
    ⟨i,j,k,l,hij,hjk,hkl,C⟩|⟨i,j,k,hij,hjk,same,opp,C⟩
  · exfalso
    have P := gale_plucker (H i) (H j) (H k) (H l)
    rw [Hab i k (hij.trans hjk),Hab j l (hjk.trans hkl),Hab i j hij,Hab k l hkl,
      Hab i l (hij.trans (hjk.trans hkl)),Hab j k hjk] at P
    rcases C with ⟨il,jk,⟨c₁,c₂⟩|⟨c₁,c₂⟩⟩|⟨ij,kl,⟨c₁,c₂⟩|⟨c₁,c₂⟩⟩
    · have A : a i k≤a i j := cmp _ _ _ c₁
      have B : a j l≤a k l := by simpa only [sym l j,sym l k] using cmp' _ _ _ c₂
      have M := mul_le_mul A B (nn _ _) (nn _ _)
      linarith [mul_pos (pp _ _ il) (pp _ _ jk)]
    · have A : a j l≤a i j := by simpa only [sym j i] using cmp' _ _ _ c₁
      have B : a i k≤a k l := by simpa only [sym k i] using cmp' _ _ _ c₂
      have M := mul_le_mul A B (nn _ _) (nn _ _)
      nlinarith [mul_pos (pp _ _ il) (pp _ _ jk)]
    · have A : a i k≤a i l := cmp _ _ _ c₁
      have B : a j l≤a j k := cmp _ _ _ c₂
      have M := mul_le_mul A B (nn _ _) (nn _ _)
      linarith [mul_pos (pp _ _ ij) (pp _ _ kl)]
    · have A : a j l≤a i l := by simpa only [sym l j,sym l i] using cmp' _ _ _ c₁
      have B : a i k≤a j k := by simpa only [sym k i,sym k j] using cmp' _ _ _ c₂
      have M := mul_le_mul A B (nn _ _) (nn _ _)
      nlinarith [mul_pos (pp _ _ ij) (pp _ _ kl)]
  · have equal : a i j=a j k ∧ a i k=a i j := by
      rcases C with ⟨c₁,c₂,c₃⟩|⟨c₁,c₂,c₃⟩
      · have A : a i k≤a i j := cmp _ _ _ c₁
        have B : a i j≤a j k := by simpa only [sym j i] using cmp' _ _ _ c₂
        have C : a j k≤a i k := by simpa only [sym k j,sym k i] using cmp' _ _ _ c₃
        exact ⟨by linarith,by linarith⟩
      · have A : a i j≤a i k := cmp _ _ _ c₁
        have B : a j k≤a i j := by simpa only [sym j i] using cmp' _ _ _ c₂
        have C : a i k≤a j k := by simpa only [sym k j,sym k i] using cmp' _ _ _ c₃
        exact ⟨by linarith,by linarith⟩
    have ne : galeDet (G i) (G j)≠0 := (Dzero _ _).mp (by
      rcases C with ⟨H,_,_⟩|⟨H,_,_⟩
      · exact H.1
      · exact H.2.1)
    have M : galeDet (G i) (G j)=galeDet (G j) (G k) := by
      rw [order i j hij,order j k hjk,same]
      change (if galePlus e j k then a i j else -a i j)=_
      rw [equal.1]
    have N : galeDet (G i) (G k)= -galeDet (G i) (G j) := by
      rw [order i k (hij.trans hjk),order i j hij]
      change (if galePlus e i k then a i k else -a i k)=_
      rw [equal.2]
      have boolEq (A B : Bool) (H : A≠B) (t : ℝ) :
          (if B then t else -t)= -(if A then t else -t) := by
        cases A <;> cases B
        · exact False.elim (H rfl)
        · simp only [Bool.false_eq_true,ite_false,ite_true,neg_neg]
        · simp only [Bool.false_eq_true,ite_false,ite_true,neg_neg]
        · exact False.elim (H rfl)
      exact boolEq _ _ opp _
    refine ⟨i,j,k,hij,hjk,gale_zero_pairing_forces_zero ne ?_ ?_⟩
    · unfold galeDet at N ⊢
      change (G i).1*((G i).2+(G j).2+(G k).2)-(G i).2*((G i).1+(G j).1+(G k).1)=0
      linear_combination N
    · unfold galeDet at M ⊢
      change (G j).1*((G i).2+(G j).2+(G k).2)-(G j).2*((G i).1+(G j).1+(G k).1)=0
      linear_combination -M

#print axioms gale_six_zero_triple_of_signed_order

noncomputable def galeSlope (g : ℝ×ℝ) := g.2/g.1

theorem galeDet_eq_slope_product (a b : ℝ×ℝ) (ha : a.1≠0) (hb : b.1≠0) :
    galeDet a b=a.1*b.1*(galeSlope b-galeSlope a) := by
  unfold galeDet galeSlope
  field_simp

/-- Equal projective slopes can only occur adjacently once each row is
known to have at most two zeros, including the diagonal. -/
theorem six_sorted_gale_sign_data
    (G : Fin 6 → ℝ×ℝ) (xNZ : ∀ i,(G i).1≠0)
    (mono : Monotone (fun i => galeSlope (G i)))
    (noTriple : ∀ i j k : Fin 6,i≠j → i≠k → j≠k →
      galeSlope (G i)=galeSlope (G j) → galeSlope (G i)≠galeSlope (G k)) :
    ∃ e z : Fin 6 → Bool,
      (∀ i j,galeZero z i j=false ↔ galeDet (G i) (G j)≠0) ∧
      (∀ i j,i<j → galeDet (G i) (G j)=if galePlus e i j then
        |galeDet (G i) (G j)| else -|galeDet (G i) (G j)|) ∧
      (∀ i j,galeZero z i j=false → (galePlus e i j=true ↔ 0<galeDet (G i) (G j))) := by
  classical
  let e (i : Fin 6) := decide (0<(G i).1)
  let next (i : Fin 6) : Fin 6 := if a : i.val+1<6 then ⟨i.val+1,a⟩ else i
  let z (i : Fin 6) := decide (galeSlope (G i)=galeSlope (G (next i)))
  have nextEq (i j : Fin 6) (h : i.val+1=j.val) : next i=j := by
    have H : i.val+1<6 := h ▸ j.isLt
    apply Fin.ext
    simp [next,H,h]
  have nonzero (i j : Fin 6) : galeDet (G i) (G j)≠0 ↔
      galeSlope (G i)≠galeSlope (G j) := by
    rw [galeDet_eq_slope_product _ _ (xNZ i) (xNZ j)]
    constructor
    · intro H K
      exact H (by rw [K,sub_self,mul_zero])
    · intro H
      exact mul_ne_zero (mul_ne_zero (xNZ i) (xNZ j)) (sub_ne_zero.mpr H.symm)
  have sep (i j : Fin 6) (lt : i<j) (gap : i.val+1≠j.val) :
      galeSlope (G i)≠galeSlope (G j) := by
    intro H
    have lt' : i.val < j.val := lt
    have mpos : i.val+1<j.val := by omega
    let m : Fin 6 := ⟨i.val+1,mpos.trans j.isLt⟩
    have im : i<m := by change i.val < i.val+1; omega
    have mj : m<j := mpos
    have eq : galeSlope (G i)=galeSlope (G m) :=
      (mono im.le).antisymm (by
        change galeSlope (G m)≤galeSlope (G i)
        rw [H]; exact mono mj.le)
    exact noTriple i m j im.ne lt.ne mj.ne eq H
  have zeroF (i j) : galeZero z i j=false ↔ galeDet (G i) (G j)≠0 := by
    rw [nonzero]
    by_cases eq : i=j
    · subst j
      simp [galeZero]
    have a (i j : Fin 6) (lt : i<j) :
        galeZero z i j=false ↔ galeSlope (G i)≠galeSlope (G j) := by
      have nej : j.val+1≠i.val := by have L : i.val < j.val := lt; omega
      by_cases gap : i.val+1=j.val
      · simp [galeZero,lt.ne,gap,nej,z,nextEq i j gap]
      · simp [galeZero,lt.ne,gap,nej,sep i j lt gap]
    rcases lt_or_gt_of_ne eq with h|h
    · exact a _ _ h
    · have gsym : galeZero z i j=galeZero z j i := by
        have Q : (i==j)=(j==i) := by
          by_cases Eq : i=j
          · subst j; rfl
          · simp [Eq,Ne.symm Eq]
        unfold galeZero
        rw [Q]
        ac_rfl
      rw [gsym,a j i h,ne_comm]
  have ordered (i j) (lt : i<j) :
      galeDet (G i) (G j)=if galePlus e i j then |galeDet (G i) (G j)| else -|galeDet (G i) (G j)| := by
    have base := galeDet_eq_slope_product (G i) (G j) (xNZ i) (xNZ j)
    have d : 0≤galeSlope (G j)-galeSlope (G i) := sub_nonneg.mpr (mono lt.le)
    by_cases A : 0<(G i).1 <;> by_cases B : 0<(G j).1
    · have D : 0≤galeDet (G i) (G j) := by
        rw [base]; exact mul_nonneg (mul_nonneg A.le B.le) d
      simp [galePlus,e,lt,A,B,abs_of_nonneg D]
    · have D : galeDet (G i) (G j)≤0 := by
        rw [base]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos A.le (not_lt.mp B)) d
      simp [galePlus,e,lt,A,B,abs_of_nonpos D]
    · have D : galeDet (G i) (G j)≤0 := by
        rw [base]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp A) B.le) d
      simp [galePlus,e,lt,A,B,abs_of_nonpos D]
    · have D : 0≤galeDet (G i) (G j) := by
        rw [base]; exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp A) (not_lt.mp B)) d
      simp [galePlus,e,lt,A,B,abs_of_nonneg D]
  refine ⟨e,z,zeroF,ordered,?_⟩
  intro i j h
  have ne : galeDet (G i) (G j)≠0 := (zeroF _ _).mp h
  have ij : i≠j := by intro eq; subst j; apply ne; simp [galeDet,mul_comm]
  have forward (i j) (lt : i<j) (nz : galeDet (G i) (G j)≠0) :
      galePlus e i j=true ↔ 0<galeDet (G i) (G j) := by
    have O := ordered i j lt
    have apos := abs_pos.mpr nz
    cases S : galePlus e i j
    · rw [S] at O
      simp only [Bool.false_eq_true,ite_false] at O
      have H : galeDet (G i) (G j)≤0 := by linarith
      simp [not_lt_of_ge H]
    · rw [S] at O
      simp only [ite_true] at O
      have H : 0<galeDet (G i) (G j) := by linarith
      simp [H]
  rcases lt_or_gt_of_ne ij with h|h
  · exact forward i j h ne
  · have adj : galePlus e i j= !(galePlus e j i) := by
      simp [galePlus,h,not_lt_of_ge h.le,eq_comm]
    rw [adj,galeDet_swap (G j) (G i)]
    have neq : galeDet (G j) (G i)≠0 := by
      rw [galeDet_swap]
      exact neg_ne_zero.mpr ne
    have Ch := forward j i h neq
    cases C : galePlus e j i
    · have D : galeDet (G j) (G i)≤0 := not_lt.mp (fun hp => by simpa [C] using Ch.mpr hp)
      simpa [C] using lt_of_le_of_ne D neq
    · have D : 0<galeDet (G j) (G i) := Ch.mp C
      simp [C,not_lt_of_ge (neg_nonpos.mpr D.le)]

#print axioms six_sorted_gale_sign_data
def posMass {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, max (w i) 0

def negMass {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, max (-w i) 0

theorem posMass_eq_negMass {ι : Type*} [Fintype ι] (w : ι → ℝ) (W : ∑ i,w i=0) :
    posMass w=negMass w := by
  have eq (i : ι) : max (w i) 0-max (-w i) 0=w i := by
    rcases le_total 0 (w i) with hp|hn
    · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),sub_zero]
    · rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_sub,neg_neg]
  apply sub_eq_zero.mp
  unfold posMass negMass
  rw [←Finset.sum_sub_distrib]
  simpa only [eq] using W

/-- Every opposite-sign pair in an affine dependence of equilateral
points has combined mass at most the common total positive mass. -/
theorem equilateral_affine_opposite_weight_bound
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ι → E) (w : ι → ℝ)
    (mass : ∑ i,w i=0) (vec : ∑ i,w i • R i=0)
    (U : ∀ i j,i≠j → ‖R i-R j‖=1)
    (x y : ι) (xp : 0<w x) (yn : w y<0) :
    w x-w y≤posMass w := by
  classical
  have ne : x≠y := by
    intro eq
    rw [eq] at xp
    exact (not_lt.mpr xp.le) yn
  obtain ⟨f,hn,ft⟩ := exists_dual_vector'' ℝ (R x-R y)
  rw [U x y ne] at ft
  norm_num at ft
  have N (i j : ι) : f (R i-R j)≤1 := by
    by_cases h : i=j
    · rw [h,sub_self,map_zero]; norm_num
    · have H : ‖f (R i-R j)‖≤1 := (f.le_opNorm _).trans (by rw [U i j h,mul_one]; exact hn)
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using H)
  let t (i : ι) := f (R i-R y)
  have tx : t x=1 := by simpa [t,map_sub] using ft
  have ty : t y=0 := by simp [t]
  have tB (i : ι) : 0≤t i ∧ t i≤1 := by
    refine ⟨?_,N i y⟩
    have H := N x i
    have hx : f (R x-R i)=t x-t i := by
      dsimp [t]
      rw [show R x-R i=(R x-R y)-(R i-R y) by abel,map_sub]
    rw [hx,tx] at H
    linarith
  have z : ∑ i,w i*t i=0 := by
    have E : ∑ i,w i • (R i-R y)=0 := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_smul,mass,vec,zero_smul,sub_zero]
    have H := congrArg f E
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using H
  let P (i : ι) := max (w i) 0
  let Q (i : ι) := max (-w i) 0
  have eq (i : ι) : P i-Q i=w i := by
    dsimp [P,Q]
    rcases le_total 0 (w i) with hp|hq
    · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),sub_zero]
    · rw [max_eq_right hq,max_eq_left (neg_nonneg.mpr hq),zero_sub,neg_neg]
  have eqS : (∑ i,P i*t i)=∑ i,Q i*t i := by
    apply sub_eq_zero.mp
    rw [←Finset.sum_sub_distrib]
    simp_rw [←sub_mul,eq]
    exact z
  have low : w x≤∑ i,P i*t i := by
    have K : P x*t x≤∑ i,P i*t i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (le_max_right _ _) (tB i).1) (Finset.mem_univ x)
    simpa [P,tx,max_eq_left xp.le] using K
  have high : (∑ i,Q i*t i)≤negMass w+w y := by
    have lowNeg : Q y≤∑ i, Q i*(1-t i) := by
      have K : Q y*(1-t y) ≤ ∑ i,Q i*(1-t i) :=
        Finset.single_le_sum (fun i _ => mul_nonneg (show 0≤Q i from le_max_right _ _) (sub_nonneg.mpr (tB i).2))
          (Finset.mem_univ y)
      simpa [ty] using K
    simp_rw [mul_sub,mul_one] at lowNeg
    rw [Finset.sum_sub_distrib] at lowNeg
    have Qy : Q y= -w y := max_eq_left (neg_nonneg.mpr yn.le)
    change Q y≤negMass w-(∑ i,Q i*t i) at lowNeg
    linarith
  rw [posMass_eq_negMass w mass]
  linarith

#print axioms equilateral_affine_opposite_weight_bound

noncomputable abbrev positiveIndices {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 0<w i)

noncomputable abbrev negativeIndices {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => w i<0)

theorem affine_sign_has_two_each
    {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (sum : ∑ i,w i=0) (nonzero : ∃ i,w i≠0)
    (op : ∀ i j,0<w i → w j<0 → w i-w j≤posMass w) :
    2≤(positiveIndices w).card ∧ 2≤(negativeIndices w).card := by
  classical
  have somePos (v : ι → ℝ) (zw : ∑ i,v i=0) (nw : ∃ i,v i≠0) : ∃ i,0<v i := by
    by_contra! H
    obtain ⟨k,K⟩ := nw
    have T : ∑ i,v i < ∑ i : ι,(0:ℝ) :=
      Finset.sum_lt_sum (fun i _ => H i) ⟨k,Finset.mem_univ _,lt_of_le_of_ne (H k) K⟩
    simpa [zw] using T
  obtain ⟨p,hp⟩ := somePos w sum nonzero
  obtain ⟨j,Hj⟩ := somePos (fun i => -w i) (by simp [Finset.sum_neg_distrib,sum])
    (by obtain ⟨i,h⟩ := nonzero; exact ⟨i,neg_ne_zero.mpr h⟩)
  have hj : w j<0 := neg_pos.mp Hj
  have one_pos (v : ι → ℝ) (i : ι) (hi : 0<v i) (sm : (positiveIndices v).card≤1) :
      posMass v=v i := by
    have si : i∈positiveIndices v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    unfold posMass
    rw [Finset.sum_eq_single i]
    · exact max_eq_left hi.le
    · intro k _ ne
      have nk : ¬ 0<v k := by
        intro hp
        apply ne
        exact Finset.card_le_one.mp sm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩) i si
      exact max_eq_right (not_lt.mp nk)
    · simp
  constructor
  · by_contra! bad
    have eq := one_pos w p hp (by omega)
    have bound := op p j hp hj
    linarith
  · by_contra! bad
    have eq := one_pos (fun i => -w i) j Hj (by
      have H : positiveIndices (fun i => -w i)=negativeIndices w := by ext i; simp
      rw [H]
      omega)
    change negMass w= -w j at eq
    have bound := op p j hp hj
    rw [posMass_eq_negMass w sum] at bound
    linarith

theorem mass_of_two_positive
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i j : ι) (ne : i≠j)
    (shape : positiveIndices w=({i,j} : Finset ι)) :
    posMass w=w i+w j := by
  classical
  have eq (k : ι) : max (w k) 0=(if k∈positiveIndices w then w k else 0) := by
    by_cases hp : 0<w k
    · simp [positiveIndices,hp,max_eq_left hp.le]
    · simp [positiveIndices,hp,max_eq_right (not_lt.mp hp)]
  unfold posMass
  simp_rw [eq]
  rw [←Finset.sum_filter]
  have H : Finset.univ.filter (fun k => k∈positiveIndices w)=positiveIndices w := by
    ext k; simp
  rw [H,shape,Finset.sum_insert (by simpa using ne),Finset.sum_singleton]

/-- A member of a two-element sign side dominates every member of the
opposite side. If both sides have two elements, all magnitudes agree. -/
theorem affine_sign_two_side_dominates
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (sum : ∑ i,w i=0)
    (op : ∀ i j,0<w i → w j<0 → w i-w j≤posMass w)
    (i j : ι) (wi : w i≠0) (wj : w j≠0)
    (count : (if 0<w i then positiveIndices w else negativeIndices w).card=2)
    (opp : (0<w i) ↔ ¬ (0<w j)) :
    |w j|≤|w i| := by
  classical
  have positive_case (v : ι → ℝ) (sm : ∑ k,v k=0)
      (oc : ∀ a b,0<v a → v b<0 → v a-v b≤posMass v)
      (vp : 0<v i) (vq : v j<0) (sz : (positiveIndices v).card=2) :
      |v j|≤|v i| := by
    obtain ⟨a,b,ab,shape⟩ := Finset.card_eq_two.mp sz
    have mem : i∈positiveIndices v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,vp⟩
    rw [shape] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have both (a b : ι) (neq : a≠b) (E : positiveIndices v=({a,b}:Finset ι)) (ia : i=a) :
        |v j|≤|v i| := by
      have B : b∈positiveIndices v := by simp [E]
      have vb := (Finset.mem_filter.mp B).2
      have H := oc b j vb vq
      rw [mass_of_two_positive v a b neq E] at H
      rw [abs_of_neg vq,abs_of_pos vp,ia]
      linarith
    rcases mem with A|B
    · exact both a b ab shape A
    · exact both b a ab.symm (by rw [shape]; ext k; simp [or_comm]) B
  by_cases hp : 0<w i
  · have hq : w j<0 := lt_of_le_of_ne (not_lt.mp (opp.mp hp)) wj
    exact positive_case w sum op hp hq (by simpa [hp] using count)
  · have hi : w i<0 := lt_of_le_of_ne (not_lt.mp hp) wi
    have hj : 0<w j := by
      by_contra H
      exact hp (opp.mpr H)
    have negsum : ∑ k,-w k=0 := by simp [Finset.sum_neg_distrib,sum]
    have negop (a b : ι) (ha : 0< -w a) (hb : -w b<0) :
        -w a- -w b≤posMass (fun i => -w i) := by
      have K := op b a (neg_neg_iff_pos.mp hb) (neg_pos.mp ha)
      rw [posMass_eq_negMass w sum] at K
      change -w a- -w b≤negMass w
      linarith
    have negcount : (positiveIndices (fun k => -w k)).card=2 := by
      have H : positiveIndices (fun k => -w k)=negativeIndices w := by ext k; simp
      rw [H]
      simpa [hp] using count
    simpa only [abs_neg] using positive_case (fun k => -w k) negsum negop
      (neg_pos.mpr hi) (neg_neg_of_pos hj) negcount

#print axioms affine_sign_has_two_each
#print axioms affine_sign_two_side_dominates

theorem six_weight_row_has_no_three_zeros
    (w : Fin 6 → ℝ)
    (pos : 2≤(positiveIndices w).card) (neg : 2≤(negativeIndices w).card)
    (i j k : Fin 6) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (zi : w i=0) (zj : w j=0) (zk : w k=0) : False := by
  classical
  let A : Finset (Fin 6) := {i,j,k}
  let P := positiveIndices w
  let N := negativeIndices w
  have d : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro l hp hn
    exact (not_lt_of_ge (Finset.mem_filter.mp hn).2.le) (Finset.mem_filter.mp hp).2
  have ad : Disjoint A (P∪N) := by
    apply Finset.disjoint_left.mpr
    intro l ha hp
    have zl : w l=0 := by
      change l∈({i,j,k} : Finset (Fin 6)) at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> assumption
    rcases Finset.mem_union.mp hp with P'|N'
    · have := (Finset.mem_filter.mp P').2; linarith
    · have := (Finset.mem_filter.mp N').2; linarith
  have hc : A.card=3 := by simp [A,ij,ik,jk]
  have bound : (A∪(P∪N)).card≤6 := by
    simpa using Finset.card_le_card (Finset.subset_univ (A∪(P∪N)))
  rw [Finset.card_union_of_disjoint ad,Finset.card_union_of_disjoint d,hc] at bound
  change 2≤P.card at pos
  change 2≤N.card at neg
  omega

theorem six_sorted_equilateral_gale_zero_triple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Fin 6 → E) (unit : ∀ i j,i≠j → ‖R i-R j‖=1)
    (G : Fin 6 → ℝ×ℝ) (xNZ : ∀ i,(G i).1≠0)
    (mono : Monotone (fun i => galeSlope (G i)))
    (nonzero : ∀ i,∃ j,galeDet (G i) (G j)≠0)
    (relations : ∀ i,(∑ j,galeDet (G i) (G j))=0 ∧
      (∑ j,galeDet (G i) (G j) • R j)=0) :
    ∃ i j k : Fin 6, i<j ∧ j<k ∧ G i+G j+G k=0 := by
  classical
  let w (i j : Fin 6) := galeDet (G i) (G j)
  have opp (i a b : Fin 6) (pa : 0<w i a) (nb : w i b<0) :
      w i a-w i b≤posMass (w i) :=
    equilateral_affine_opposite_weight_bound R (w i) (relations i).1 (relations i).2 unit a b pa nb
  have counts (i) : 2≤(positiveIndices (w i)).card ∧ 2≤(negativeIndices (w i)).card :=
    affine_sign_has_two_each (w i) (relations i).1 (nonzero i) (opp i)
  have noTriple (i j k : Fin 6) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (x : galeSlope (G i)=galeSlope (G j)) (y : galeSlope (G i)=galeSlope (G k)) : False := by
    have zj : w i j=0 := by
      change galeDet (G i) (G j)=0
      rw [galeDet_eq_slope_product _ _ (xNZ i) (xNZ j),←x,sub_self,mul_zero]
    have zk : w i k=0 := by
      change galeDet (G i) (G k)=0
      rw [galeDet_eq_slope_product _ _ (xNZ i) (xNZ k),←y,sub_self,mul_zero]
    exact six_weight_row_has_no_three_zeros _ (counts i).1 (counts i).2 i j k ij ik jk
      (by simp [w,galeDet,mul_comm]) zj zk
  obtain ⟨e,z,Dzero,O,Dpos⟩ := six_sorted_gale_sign_data G xNZ mono noTriple
  have sides (i : Fin 6) :
      (Finset.univ.filter (fun j => galeZero z i j=false ∧ galePlus e i j=true)) =
      positiveIndices (w i) ∧
      (Finset.univ.filter (fun j => galeZero z i j=false ∧ galePlus e i j=false)) =
      negativeIndices (w i) := by
    constructor
    · ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,positiveIndices]
      exact ⟨fun H => (Dpos i j H.1).mp H.2,
        fun H => ⟨(Dzero _ _).mpr H.ne', (Dpos i j ((Dzero _ _).mpr H.ne')).mpr H⟩⟩
    · ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,negativeIndices]
      constructor
      · rintro ⟨Q,F⟩
        have ne := (Dzero _ _).mp Q
        have NZ : w i j≠0 := ne
        have NP : ¬ 0<w i j := fun H => by have G' := (Dpos i j Q).mpr H; simp [F] at G'
        exact lt_of_le_of_ne (not_lt.mp NP) NZ
      · intro N
        have nz' : galeZero z i j=false := (Dzero _ _).mpr N.ne
        refine ⟨nz',?_⟩
        have H : galePlus e i j≠true := fun K => (not_lt_of_ge N.le) ((Dpos i j nz').mp K)
        cases B : galePlus e i j <;> simp_all
  have rowC (i) : galeRowSide e z i true=(positiveIndices (w i)).card ∧
      galeRowSide e z i false=(negativeIndices (w i)).card :=
    ⟨congrArg Finset.card (sides i).1,congrArg Finset.card (sides i).2⟩
  refine gale_six_zero_triple_of_signed_order G e z Dzero O
    (fun i => by rw [(rowC i).1,(rowC i).2]; exact counts i) ?_
  intro i j k H
  obtain ⟨jn,kn,c⟩ := H
  have nj : w i j≠0 := (Dzero _ _).mp jn
  have nk : w i k≠0 := (Dzero _ _).mp kn
  have labelJ := Dpos i j jn
  have labelK := Dpos i k kn
  have cardSide (l : Fin 6) (ln : galeZero z i l=false) :
      (if 0<w i l then positiveIndices (w i) else negativeIndices (w i)).card=
      galeRowSide e z i (galePlus e i l) := by
    cases s : galePlus e i l
    · have P : ¬0<w i l := fun p => by have F := (Dpos i l ln).mpr p; rw [s] at F; contradiction
      rw [if_neg P]; exact (rowC i).2.symm
    · have P : 0<w i l := (Dpos i l ln).mp s
      rw [if_pos P]; exact (rowC i).1.symm
  have comparison (j k : Fin 6) (jn : galeZero z i j=false) (kn : galeZero z i k=false)
      (sz : galeRowSide e z i (galePlus e i j)=2) (diff : galePlus e i j≠galePlus e i k) :
      |w i k|≤|w i j| := by
    have opp' : (0<w i j)↔¬0<w i k := by
      rw [←Dpos i j jn,←Dpos i k kn]
      cases A : galePlus e i j <;> cases B : galePlus e i k
      · exact False.elim (diff (A.trans B.symm))
      · simp
      · simp
      · exact False.elim (diff (A.trans B.symm))
    exact affine_sign_two_side_dominates (w i) (relations i).1 (opp i) j k
      ((Dzero _ _).mp jn) ((Dzero _ _).mp kn) ((cardSide j jn).trans sz) opp'
  change |w i k|≤|w i j|
  rcases c with ⟨p2,n2⟩|⟨D,K⟩
  · have all2 (b : Bool) : galeRowSide e z i b=2 := by cases b <;> assumption
    by_cases eq : galePlus e i j=galePlus e i k
    · have exist' : ∃ l, galeZero z i l=false ∧ galePlus e i l≠galePlus e i j := by
        have HH : 0<galeRowSide e z i (!(galePlus e i j)) := by rw [all2]; decide
        obtain ⟨l,hl⟩ := Finset.card_pos.mp HH
        obtain ⟨A,B⟩ := (Finset.mem_filter.mp hl).2
        exact ⟨l,A,by rw [B]; cases (galePlus e i j) <;> decide⟩
      obtain ⟨l,ln,el⟩ := exist'
      exact (comparison l k ln kn (all2 _) (el ∘ (fun H => H.trans eq.symm))).trans
        (comparison j l jn ln (all2 _) el.symm)
    · exact comparison j k jn kn (all2 _) eq
  · exact comparison j k jn kn K D

#print axioms six_sorted_equilateral_gale_zero_triple

def galeShear (t : ℝ) (g : ℝ×ℝ) : ℝ×ℝ := (g.1+t*g.2,g.2)

theorem gale_shear_preserves_det (t : ℝ) (a b : ℝ×ℝ) :
    galeDet (galeShear t a) (galeShear t b)=galeDet a b := by
  simp only [galeDet,galeShear]
  ring

theorem six_equilateral_gale_zero_triple_unsorted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Fin 6 → E) (unit : ∀ i j,i≠j → ‖R i-R j‖=1)
    (G : Fin 6 → ℝ×ℝ) (Gnz : ∀ i,G i≠0)
    (row : ∀ i,∃ j,galeDet (G i) (G j)≠0)
    (relations : ∀ i,(∑ j,galeDet (G i) (G j))=0 ∧
      (∑ j,galeDet (G i) (G j) • R j)=0) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧ G i+G j+G k=0 := by
  let M := 1+∑ i : Fin 6, |(G i).1/(G i).2|
  let U (i : Fin 6) := galeShear M (G i)
  have nz (i : Fin 6) : (U i).1≠0 := by
    intro H
    change (G i).1+M*(G i).2=0 at H
    by_cases h : (G i).2=0
    · rw [h,mul_zero,add_zero] at H
      exact Gnz i (Prod.ext H h)
    · have K : -(G i).1/(G i).2=M := (div_eq_iff h).mpr (by linarith)
      have B : |(G i).1/(G i).2|≤∑ j : Fin 6, |(G j).1/(G j).2| :=
        Finset.single_le_sum (fun j _ => (abs_nonneg ((G j).1/(G j).2))) (Finset.mem_univ i)
      have Q := neg_le_abs ((G i).1/(G i).2)
      rw [←neg_div,K] at Q
      dsimp [M] at Q
      linarith
  let σ := Tuple.sort (fun i => galeSlope (U i))
  let G' (i : Fin 6) := U (σ i)
  let R' (i : Fin 6) := R (σ i)
  have sorted : Monotone (fun i => galeSlope (G' i)) := by
    change Monotone ((fun i => galeSlope (U i)) ∘ σ)
    exact Tuple.monotone_sort _
  have same (i j : Fin 6) : galeDet (G' i) (G' j)=galeDet (G (σ i)) (G (σ j)) :=
    gale_shear_preserves_det _ _ _
  have row' (i : Fin 6) : ∃ j,galeDet (G' i) (G' j)≠0 := by
    obtain ⟨j,hj⟩ := row (σ i)
    exact ⟨σ.symm j,by rwa [same,Equiv.apply_symm_apply]⟩
  have rel' (i : Fin 6) :
      (∑ j,galeDet (G' i) (G' j))=0 ∧ (∑ j,galeDet (G' i) (G' j) • R' j)=0 := by
    simp_rw [same]
    exact ⟨(Equiv.sum_comp σ (fun j => galeDet (G (σ i)) (G j))).trans (relations (σ i)).1,
      (Equiv.sum_comp σ (fun j => galeDet (G (σ i)) (G j) • R j)).trans (relations (σ i)).2⟩
  obtain ⟨i,j,k,ij,jk,K⟩ := six_sorted_equilateral_gale_zero_triple R'
    (fun i j ne => unit _ _ (σ.injective.ne ne)) G' (fun i => nz (σ i)) sorted row' rel'
  refine ⟨σ i,σ j,σ k,σ.injective.ne ij.ne,σ.injective.ne (ij.trans jk).ne,σ.injective.ne jk.ne,?_⟩
  have A := congrArg Prod.fst K
  have B := congrArg Prod.snd K
  simp only [G',U,galeShear,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at A B
  apply Prod.ext
  · change (G (σ i)).1+(G (σ j)).1+(G (σ k)).1=0
    linear_combination A-M*B
  · exact B

#print axioms six_equilateral_gale_zero_triple_unsorted

/-- Six equilateral points in any normed 3-space partition into two
parallel triples. A two-dimensional Gale transform provides the
partition, including the cases with coplanar fours. -/
theorem six_equilateral_parallel_partition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (R : Fin 6 → E)
    (unit : ∀ i j,i≠j → ‖R i-R j‖=1) :
    ∃ S : Finset (Fin 6), S.card=3 ∧ ∃ h : E →ₗ[ℝ] ℝ, ∃ b : ℝ,
      ∀ i,h (R i)+b=if i∈S then 1 else 0 := by
  classical
  obtain ⟨G,nz,rows,rel,land⟩ := six_gale_representation_from_affine_moment dim R unit
  obtain ⟨i,j,k,ij,ik,jk,K⟩ := six_equilateral_gale_zero_triple_unsorted R unit G nz rows rel
  let S : Finset (Fin 6) := {i,j,k}
  have car : S.card=3 := by simp [S,ij,ik,jk]
  have sum : ∑ l∈S,G l=0 := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [ij,ik]),Finset.sum_insert (by simp [jk]),Finset.sum_singleton]
    simpa [add_assoc] using K
  exact ⟨S,car,land S sum⟩

/-- Complete six-class fixed-limit count, with no assumed partition or
normal form. -/
theorem six_class_fixed_limit_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 6 → Type uClasses) [∀ i,Fintype (I i)] [∀ i,Nonempty (I i)]
    (X : ∀ i : Fin 6,I i → E) (R : Fin 6 → E)
    (size : ∀ i,Fintype.card (I i)≤6)
    (unit : ∀ i (p q : I i),p≠q → ‖X i p-X i q‖=1)
    (long : ∀ i j,i≠j → ‖R i-R j‖=1)
    (W : ∀ i j,i≠j → LongCrossWitness (X i) (X j) (R i-R j) {z | ‖z‖≤1}) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  obtain ⟨S,SC,h,b,H⟩ := six_equilateral_parallel_partition dim R long
  have NC : (Sᶜ).card=3 := by rw [Finset.card_compl,SC,Fintype.card_fin]
  let a : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S |>.trans SC)).symm
  let c : Fin 3 ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe (Sᶜ) |>.trans NC)).symm
  let iA (i : Fin 3) := (a i).val
  let iB (i : Fin 3) := (c i).val
  let A (i : Fin 3) := R (iA i)
  let B (i : Fin 3) := R (iB i)
  have ai : Function.Injective iA := fun i j Z => a.injective (Subtype.ext Z)
  have bi : Function.Injective iB := fun i j Z => c.injective (Subtype.ext Z)
  have mix (i j) : iA i≠iB j := by
    intro eq
    have hb := Finset.mem_compl.mp (c j).property
    apply hb
    change iB j ∈ S
    rw [← eq]
    exact (a i).property
  have ha (i) : h (A i)+b=1 := by
    have H' := H (iA i)
    rw [if_pos (a i).property] at H'
    exact H'
  have hb (i) : h (B i)+b=0 := by
    have H' := H (iB i)
    rw [if_neg (Finset.mem_compl.mp (c i).property)] at H'
    exact H'
  let p := A 0
  let q := B 0
  have hp : h (p-q)=1 := by
    rw [map_sub]
    dsimp [p,q]
    linarith [ha 0,hb 0]
  have onto : Function.Surjective h := fun t => ⟨t • (p-q),by rw [map_smul,hp,smul_eq_mul,mul_one]⟩
  have rh : Module.finrank ℝ h.range=1 := by rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_self]
  have rk : Module.finrank ℝ h.ker=2 := by
    have J := h.finrank_range_add_finrank_ker
    omega
  let D := (Module.finBasis ℝ h.ker).reindex (finCongr rk)
  let L : Plane →ₗ[ℝ] E :=
    { toFun := fun z => z.1 • (D 0).val+z.2 • (D 1).val
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; module
      map_smul' := by
        intro c x
        change (c*x.1) • (D 0).val+(c*x.2) • (D 1).val =
          c • (x.1 • (D 0).val+x.2 • (D 1).val)
        rw [smul_add,smul_smul,smul_smul] }
  have hL (z) : h (L z)=0 := by
    have D0 := LinearMap.mem_ker.mp (D 0).property
    have D1 := LinearMap.mem_ker.mp (D 1).property
    change h (z.1 • (D 0).val+z.2 • (D 1).val)=0
    rw [map_add,map_smul,map_smul,D0,D1,smul_zero,smul_zero,add_zero]
  have onPlane (v : E) (hv : h v=0) : ∃ z : Plane,L z=v := by
    let u : h.ker := ⟨v,hv⟩
    refine ⟨(D.repr u 0,D.repr u 1),?_⟩
    have E := congrArg Subtype.val (D.sum_repr u)
    rw [Fin.sum_univ_two] at E
    exact E
  have span : Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))=⊤ := by
    apply top_unique
    intro v _
    let K := Submodule.span ℝ (insert (p-q) (LinearMap.range L : Set E))
    have extra : h (v-h v • (p-q))=0 := by rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self]
    obtain ⟨u,U⟩ := onPlane _ extra
    have E : v=h v • (p-q)+L u := by rw [U]; abel
    rw [E]
    apply K.add_mem
    · exact K.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (LinearMap.mem_range_self L _))
  have ca (i) : ∃ x : Plane,L x=A i-p :=
    onPlane _ (by rw [map_sub]; dsimp [p]; linarith [ha i,ha 0])
  have cb (i) : ∃ x : Plane,L x=B i-q :=
    onPlane _ (by rw [map_sub]; dsimp [q]; linarith [hb i,hb 0])
  choose P pEq using ca
  choose Q qEq using cb
  have longA (i j) (ne : i≠j) : ‖L (P i-P j)‖=1 := by
    rw [map_sub,pEq,pEq,sub_sub_sub_cancel_right]
    exact long _ _ (ai.ne ne)
  have longB (i j) (ne : i≠j) : ‖L (Q i-Q j)‖=1 := by
    rw [map_sub,qEq,qEq,sub_sub_sub_cancel_right]
    exact long _ _ (bi.ne ne)
  have mixed (i j) : (p+L (P i))-(q+L (Q j))=A i-B j := by rw [pEq,qEq]; abel
  let IA (i) := I (iA i)
  let IB (i) := I (iB i)
  have count := six_fixed_parallel_layers_complete dim IA IB L p q P Q span h hp hL (by omega)
    (fun i => X (iA i)) (fun j => X (iB j)) (fun i => unit (iA i)) (fun j => unit (iB j))
    (fun i => size (iA i)) (fun j => size (iB j)) longA longB
    (fun i j => by rw [mixed]; exact long _ _ (mix i j))
    (fun i j => by rw [mixed]; exact W _ _ (mix i j))
    (fun i j ne => by rw [map_sub,pEq,pEq,sub_sub_sub_cancel_right]; exact W _ _ (ai.ne ne))
    (fun i j ne => by rw [map_sub,qEq,qEq,sub_sub_sub_cancel_right]; exact W _ _ (bi.ne ne))
  have Ea : (∑ i,Fintype.card (IA i))=∑ j∈S,Fintype.card (I j) :=
    (Equiv.sum_comp a (fun j : S => Fintype.card (I j.val))).trans (Finset.sum_coe_sort S (fun j : Fin 6 => Fintype.card (I j)))
  have Eb : (∑ i,Fintype.card (IB i))=∑ j∈Sᶜ,Fintype.card (I j) :=
    (Equiv.sum_comp c (fun j : ↥(Sᶜ) => Fintype.card (I j.val))).trans (Finset.sum_coe_sort Sᶜ (fun j : Fin 6 => Fintype.card (I j)))
  rw [Ea,Eb,Finset.sum_add_sum_compl] at count
  exact count

#print axioms six_equilateral_parallel_partition
#print axioms six_class_fixed_limit_le_twenty_five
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

abbrev SixLongIndex := {p : Fin 6 × Fin 6 // p.1≠p.2}
abbrev SixShortIndex (I : Fin 6 → Type*) :=
    Σ i : Fin 6, {p : I i × I i // p.1≠p.2}
abbrev SixCrossIndex (I : Fin 6 → Type*) :=
    Σ p : SixLongIndex, I p.val.1 × I p.val.2
abbrev SixUnitIndex (I : Fin 6 → Type*) := SixLongIndex ⊕ SixShortIndex I

def sixUnitVectors
    {E : Type*} [AddCommGroup E] (I : Fin 6 → Type*) (R : Fin 6 → E)
    (X : ∀ i,I i → E) : SixUnitIndex I → E
  | .inl p => R p.val.1-R p.val.2
  | .inr ⟨i,p⟩ => X i p.val.1-X i p.val.2

/-- Realize all long and short unit differences and all cross witnesses in
one actual limiting norm, preserving the size of the six classes. -/
theorem six_class_count_from_finite_witnesses
    {E : Type*} [g0 : NormedAddCommGroup E] [s0 : NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : Fin 6 → E) (X : ∀ i,I i → E)
    (size : ∀ i, Fintype.card (I i)≤6)
    (f : SixUnitIndex I → E →ₗ[ℝ] ℝ)
    (fb : ∀ i j, |f i (sixUnitVectors I R X j)|≤1)
    (fs : ∀ j, f j (sixUnitVectors I R X j)=1)
    (g : SixCrossIndex I → E →ₗ[ℝ] ℝ)
    (gb : ∀ i j, |g i (sixUnitVectors I R X j)|≤1)
    (gs : ∀ i, g i (R i.1.val.1-R i.1.val.2)=1)
    (gm : ∀ i (p : I i.1.val.1) (q : I i.1.val.2),
      g i ((X i.1.val.1 p-X i.1.val.2 q)-
        (X i.1.val.1 i.2.1-X i.1.val.2 i.2.2))≤0) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let Z := sixUnitVectors I R X
  let M : ℝ := 1+∑ j, ‖Z j‖
  have Mp : 0<M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (SixUnitIndex I)))
      (fun j _ => norm_nonneg (Z j))]
  let K := SixUnitIndex I ⊕ SixCrossIndex I
  let H : K → E →ₗ[ℝ] ℝ := Sum.elim (fun i => M • f i) (fun j => M • g j)
  let y (j) := M⁻¹ • Z j
  have Hb (i : K) (j : SixUnitIndex I) : |H i (y j)|≤1 := by
    cases i with
    | inl k =>
      change |M*f k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact fb k j
    | inr k =>
      change |M*g k (M⁻¹ • Z j)|≤1
      rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
      exact gb k j
  have Hs (j : SixUnitIndex I) : H (Sum.inl j) (y j)=1 := by
    change M*f j (M⁻¹ • Z j)=1
    rw [map_smul,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ Mp.ne',one_mul]
    exact fs j
  have yb (j : SixUnitIndex I) : ‖y j‖≤1 := by
    have B : ‖Z j‖≤∑ l, ‖Z l‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (Z k)) (Finset.mem_univ j)
    rw [show y j=M⁻¹ • Z j by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr Mp.le)]
    rw [←div_eq_inv_mul]
    exact (div_le_iff₀ Mp).mpr (by dsimp [M]; linarith)

  have Uold (j : SixUnitIndex I) : witnessedSeminorm Finset.univ H (y j)=1 :=
    witnessedSeminorm_eq_one Finset.univ H _ (yb j) (fun k _ => Hb k j)
      (Finset.mem_univ (Sum.inl j)) (Hs j)
  have Gold (i : SixCrossIndex I) (z : E) :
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
  have long (i j : Fin 6) (ne : i≠j) : ‖R' i-R' j‖=1 := by
    have E' : R' i-R' j=y (Sum.inl ⟨(i,j),ne⟩) := by
      change M⁻¹ • R i-M⁻¹ • R j=M⁻¹ • (R i-R j)
      rw [smul_sub]
    rw [E']
    exact Uold _
  have C (i j : Fin 6) (ne : i≠j) :
      LongCrossWitness (X' i) (X' j) (R' i-R' j) {z | ‖z‖≤1} := by
    intro p q
    let k : SixCrossIndex I := ⟨⟨(i,j),ne⟩,(p,q)⟩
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
  exact six_class_fixed_limit_le_twenty_five dim I X' R' size short long C

#print axioms six_class_count_from_finite_witnesses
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

/-- A convergent large-ratio sequence with six fixed labeled short classes
of size at most six already has at most 25 points. The norms may vary. -/
theorem six_class_varying_norm_convergent_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 6 → Fin 3 → ℝ) (R₀ : Fin 6 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 6), I i → Fin 3 → ℝ)
    (X₀ : ∀ i : Fin 6, I i → Fin 3 → ℝ)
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
  let V (n : ℕ) := sixUnitVectors I (R n) (X n)
  let V₀ := sixUnitVectors I R₀ X₀
  have cv (j : SixUnitIndex I) (i : Fin 3) :
      Tendsto (fun n => V n j i) atTop (𝓝 (V₀ j i)) := by
    cases j with
    | inl p => exact (Rcv _ _).sub (Rcv _ _)
    | inr p => exact (Xcv _ _ _).sub (Xcv _ _ _)
  have uv (n : ℕ) (j : SixUnitIndex I) : ‖T n (V n j)‖=1 := by
    cases j with
    | inl p => exact long n _ _ p.property
    | inr p => exact unit n _ _ _ p.2.property
  obtain ⟨f,fb,fs⟩ := finite_unit_directions_extract_supports T axes V V₀ cv uv
  have gw (k : SixCrossIndex I) :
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
  exact six_class_count_from_finite_witnesses dim I R₀ X₀ size (fun j => rowFunctional (f j)) fb fs g gb gs gm

#print axioms six_class_varying_norm_convergent_le_twenty_five

/-- No coordinate convergence assumption remains: a uniform chart bound
gives a simultaneous finite subsequence. -/
theorem six_class_varying_norm_bounded_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    (T : ∀ n, (Fin 3 → ℝ) →ₗ[ℝ] E n)
    (axes : ∀ n (i : Fin 3), ‖T n (Pi.single i 1)‖≤1)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ℕ → Fin 6 → Fin 3 → ℝ)
    (X : ∀ (n : ℕ) (i : Fin 6), I i → Fin 3 → ℝ)
    (size : ∀ i, Fintype.card (I i)≤6)
    (M : ℝ) (RB : ∀ n i j, |R n i j|≤M) (XB : ∀ n i (p : I i) j, |X n i p j|≤M)
    (unit : ∀ n i (p q : I i), p≠q → ‖T n (X n i p-X n i q)‖=1)
    (long : ∀ n i j, i≠j → ‖T n (R n i-R n j)‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖T n ((R n i-R n j)+r n • (X n i p-X n j q))‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  let J := (Fin 6 ⊕ (Σ i : Fin 6,I i)) × Fin 3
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
  exact six_class_varying_norm_convergent_le_twenty_five (fun n => T (k n))
    (fun n => axes (k n)) I (fun n => R (k n)) (fun i j => V (Sum.inl i,j))
    (fun n => X (k n)) (fun i p j => V (Sum.inr ⟨i,p⟩,j)) size
    (fun i j => c (Sum.inl i,j)) (fun i p j => c (Sum.inr ⟨i,p⟩,j))
    (fun n => unit (k n)) (fun n => long (k n))
    (fun n => r (k n)) (fun n => rPos (k n)) (rCv.comp km.tendsto_atTop)
    (fun n => cross (k n))

#print axioms six_class_varying_norm_bounded_le_twenty_five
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

/-- The complete six-class large-ratio sequence branch, for arbitrary
three-dimensional norms and fixed class sizes at most six. -/
theorem six_class_varying_norm_sequence_le_twenty_five
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] (dim : ∀ n, Module.finrank ℝ (E n)=3)
    (I : Fin 6 → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (R : ∀ n, Fin 6 → E n) (X : ∀ n i, I i → E n)
    (size : ∀ i, Fintype.card (I i)≤6)
    (RB : ∀ n i, ‖R n i‖≤1) (XB : ∀ n i (p : I i), ‖X n i p‖≤1)
    (unit : ∀ n i (p q : I i), p≠q → ‖X n i p-X n i q‖=1)
    (long : ∀ n i j, i≠j → ‖R n i-R n j‖=1)
    (r : ℕ → ℝ) (rPos : ∀ n,0<r n) (rCv : Tendsto r atTop (𝓝 0))
    (cross : ∀ n i j, i≠j → ∀ p : I i, ∀ q : I j,
      ‖(R n i-R n j)+r n • (X n i p-X n j q)‖=1) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let J := Σ i : Fin 6, I i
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
  have chooseR (n : ℕ) (i : Fin 6) : ∃ v : Fin 3 → ℝ, T n v=R n i ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have chooseX (n : ℕ) (i : Fin 6) (p : I i) : ∃ v : Fin 3 → ℝ, T n v=X n i p ∧ ∀ k, |v k|≤1 :=
    fit n _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨i,p⟩,Finset.mem_univ _,rfl⟩)))
  choose RC rMap rcBound using chooseR
  choose XC xMap xcBound using chooseX
  exact six_class_varying_norm_bounded_le_twenty_five T axes I RC XC size 1 rcBound xcBound
    (fun n i p q ne => by simpa only [map_sub,xMap] using unit n i p q ne)
    (fun n i j ne => by simpa only [map_sub,rMap] using long n i j ne)
    r rPos rCv (fun n i j ne p q => by
      simpa only [map_add,map_smul,map_sub,rMap,xMap] using cross n i j ne p q)

#print axioms six_class_varying_norm_sequence_le_twenty_five

/-- A labeled configuration with all short lengths scaled to one in
offset coordinates, and with unscaled long length one. -/
structure SixClassConfig (s : Fin 6 → Fin 6) where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E=3
  r : ℝ
  rPos : 0<r
  R : Fin 6 → E
  X : ∀ i : Fin 6, Fin ((s i).val+1) → E
  RB : ∀ i, ‖R i‖≤1
  XB : ∀ i p, ‖X i p‖≤1
  unit : ∀ i (p q : Fin ((s i).val+1)), p≠q → ‖X i p-X i q‖=1
  long : ∀ i j, i≠j → ‖R i-R j‖=1
  cross : ∀ i j, i≠j → ∀ p : Fin ((s i).val+1), ∀ q : Fin ((s j).val+1),
    ‖(R i-R j)+r • (X i p-X j q)‖=1

attribute [instance] SixClassConfig.normed SixClassConfig.space SixClassConfig.finite

theorem six_class_profile_has_uniform_threshold (s : Fin 6 → Fin 6) :
    ∃ ε : ℝ, 0<ε ∧ ∀ C : SixClassConfig s, C.r<ε →
      ∑ i : Fin 6, ((s i).val+1)≤25 := by
  classical
  by_contra! N
  have each (n : ℕ) : ∃ C : SixClassConfig s, C.r<1/((n:ℝ)+1) ∧
      25<∑ i : Fin 6, ((s i).val+1) := N _ (by positivity)
  choose C small bad using each
  have rCv : Tendsto (fun n => (C n).r) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (C n).rPos.le) (fun n => (small n).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
  let I (i : Fin 6) := Fin ((s i).val+1)
  have size (i : Fin 6) : Fintype.card (I i)≤6 := by
    simp only [I,Fintype.card_fin]
    omega
  let e (n : ℕ) := (C n).E
  letI (n : ℕ) : NormedAddCommGroup (e n) := (C n).normed
  letI (n : ℕ) : NormedSpace ℝ (e n) := (C n).space
  letI (n : ℕ) : FiniteDimensional ℝ (e n) := (C n).finite
  have H := six_class_varying_norm_sequence_le_twenty_five (E := e) (fun n => (C n).dim)
    I (fun n => (C n).R) (fun n => (C n).X) size
    (fun n => (C n).RB) (fun n => (C n).XB) (fun n => (C n).unit) (fun n => (C n).long)
    (fun n => (C n).r) (fun n => (C n).rPos) rCv (fun n => (C n).cross)
  exact (not_le_of_gt (bad 0)) (by simpa [I] using H)

/-- One positive threshold works for all six-class size profiles and
all 3D real norms. -/
theorem six_class_sizes_at_most_six_uniform_threshold :
    ∃ ε : ℝ, 0<ε ∧ ∀ (s : Fin 6 → Fin 6) (C : SixClassConfig s), C.r<ε →
      ∑ i : Fin 6, ((s i).val+1)≤25 := by
  classical
  choose ε ep H using six_class_profile_has_uniform_threshold
  obtain ⟨j,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6 → Fin 6))
    ε Finset.univ_nonempty
  exact ⟨ε j,ep j,fun s C h => H s C (h.trans_le (least s (Finset.mem_univ _)))⟩

#print axioms six_class_sizes_at_most_six_uniform_threshold

/-- For sufficiently large ratios, a 3D two-distance configuration with
exactly six nonempty short classes of size at most six has at most 25
points. This version takes the actual point coordinates. -/
theorem six_short_classes_large_ratio_le_twenty_five :
    ∃ ε : ℝ, 0<ε ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 →
      ∀ (s : Fin 6 → Fin 6) (Z : ∀ i : Fin 6, Fin ((s i).val+1) → E)
       (r : ℝ), 0<r → r<ε →
       (∀ i (p q : Fin ((s i).val+1)), p≠q → ‖Z i p-Z i q‖=r) →
       (∀ i j, i≠j → ∀ p q, ‖Z i p-Z j q‖=1) →
       ∑ i : Fin 6, ((s i).val+1)≤25 := by
  obtain ⟨ε,ep,H⟩ := six_class_sizes_at_most_six_uniform_threshold
  refine ⟨ε,ep,?_⟩
  intro E _ _ _ dim s Z r rp small short long
  let R (i : Fin 6) := Z i 0-Z 0 0
  let X (i : Fin 6) (p : Fin ((s i).val+1)) := r⁻¹ • (Z i p-Z i 0)
  have RB (i : Fin 6) : ‖R i‖≤1 := by
    by_cases h : i=0
    · subst i; simp [R]
    · exact (long i 0 h 0 0).le
  have XB (i : Fin 6) (p : Fin ((s i).val+1)) : ‖X i p‖≤1 := by
    by_cases h : p=0
    · subst p; simp [X]
    · change ‖r⁻¹ • (Z i p-Z i 0)‖≤1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p 0 h,
        inv_mul_cancel₀ rp.ne']
  have XU (i : Fin 6) (p q : Fin ((s i).val+1)) (ne : p≠q) : ‖X i p-X i q‖=1 := by
    have EQ : X i p-X i q=r⁻¹ • (Z i p-Z i q) := by dsimp [X]; module
    rw [EQ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),short i p q ne,
      inv_mul_cancel₀ rp.ne']
  have RL (i j : Fin 6) (ne : i≠j) : ‖R i-R j‖=1 := by
    have EQ : R i-R j=Z i 0-Z j 0 := by dsimp [R]; abel
    rw [EQ]
    exact long i j ne 0 0
  have C (i j : Fin 6) (ne : i≠j) (p : Fin ((s i).val+1)) (q : Fin ((s j).val+1)) :
      ‖(R i-R j)+r • (X i p-X j q)‖=1 := by
    have EQ : (R i-R j)+r • (X i p-X j q)=Z i p-Z j q := by
      dsimp [R,X]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ rp.ne',one_smul,one_smul]
      abel
    rw [EQ]
    exact long i j ne p q
  let A : SixClassConfig s :=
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

#print axioms six_short_classes_large_ratio_le_twenty_five

end SWSix
end TruthMines.FewDistances.LargeRatio
