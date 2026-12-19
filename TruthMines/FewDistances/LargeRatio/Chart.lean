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
namespace TruthMines.FewDistances.LargeRatio
namespace SWChart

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


abbrev Point3 := ℝ × ℝ × ℝ
def sevenCorners (lam : ℝ) : Set Point3 :=
  {p | p=(0,0,lam) ∨ p=(1,0,0) ∨ p=(1,0,1) ∨ p=(0,1,0) ∨
    p=(0,1,1) ∨ p=(1,1,0) ∨ p=(1,1,1)}

/-- Relabel the missing edge to the z-axis, as in the two seven-point
counting lemmas. This is an exact affine chart, not a limit statement. -/
theorem rotate_near_cube_shape
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (o u v w : E) (t : ℝ) :
    ({o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w} : Set E) =
    (fun x : Point3 => o+w+x.1 • (-w)+x.2.1 • u+x.2.2 • v) '' sevenCorners t := by
  ext p
  constructor
  · intro H
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H
    rcases H with H|H|H|H|H|H|H
    · refine ⟨(1,0,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,1,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,0,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(1,1,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,0,t),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,1,0),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
    · refine ⟨(0,1,1),?_,?_⟩
      · simp [sevenCorners]
      · rw [H]; dsimp; module
  · rintro ⟨q,Q,rfl⟩
    simp only [sevenCorners,Set.mem_setOf_eq] at Q
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases Q with Q|Q|Q|Q|Q|Q|Q <;> rw [Q] <;> dsimp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by module)))))
    · exact Or.inl (by module)
    · exact Or.inr (Or.inr (Or.inl (by module)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by module))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by module))))))
    · exact Or.inr (Or.inl (by module))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by module))))

#print axioms rotate_near_cube_shape

/-- The set normal form supplies an invertible affine chart and retains
the ordinary unit distances between its seven labelled coordinates. -/
theorem near_cube_form_has_affine_linear_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (o u v w : E) (t : ℝ)
    (Q : Set.range P=({o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w} : Set E)) :
    ∃ T : Point3 →ₗ[ℝ] E, Function.Bijective T ∧
      Set.range P=(fun p=>o+w+T p) '' sevenCorners t ∧
      (∀ p∈sevenCorners t,∀ q∈sevenCorners t,p≠q → ‖T (p-q)‖=1) := by
  let V : Fin 3 → E := ![-w,u,v]
  let F := Submodule.span ℝ (Set.range V)
  have mu : u∈F := Submodule.subset_span ⟨1,rfl⟩
  have mv : v∈F := Submodule.subset_span ⟨2,rfl⟩
  have mw : w∈F := by
    have H : -w∈F := Submodule.subset_span ⟨0,rfl⟩
    simpa only [neg_neg] using F.neg_mem H
  have Lsp : shortOffsetSpan P o≤F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,mem,rfl⟩
    change p-o∈F
    rw [Q] at mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [sub_self]; exact F.zero_mem
    · simpa using mu
    · simpa using mv
    · convert F.add_mem mu mv using 1 <;> abel
    · convert F.add_mem (F.smul_mem t mv) mw using 1 <;> abel
    · convert F.add_mem mu mw using 1 <;> abel
    · convert F.add_mem (F.add_mem mu mv) mw using 1 <;> abel
  have span := five_class_points_span_ambient dim P o U (by decide)
  have I : LinearIndependent ℝ V :=
    linearIndependent_of_top_le_span_of_card_le_finrank (span ▸ Lsp) (by simp [dim])
  let B := basisOfLinearIndependentOfCardEqFinrank I (by simp [dim])
  have Be (k) : B k=V k := coe_basisOfLinearIndependentOfCardEqFinrank I _ ▸ rfl
  let T : Point3 →ₗ[ℝ] E :=
    { toFun := fun p=>p.1 • (-w)+p.2.1 • u+p.2.2 • v
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add]; module
      map_smul' := by
        intro c x
        change (c*x.1) • (-w)+(c*x.2.1) • u+(c*x.2.2) • v =
          c • (x.1 • (-w)+x.2.1 • u+x.2.2 • v)
        rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul] }
  have TI : Function.Injective T := by
    intro a b M
    have coordinates (i j : Fin 3) : (B.coord i) (V j)=(if j=i then 1 else 0) := by
      rw [←Be,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    have Q0 := congrArg (B.coord 0) M
    have Q1 := congrArg (B.coord 1) M
    have Q2 := congrArg (B.coord 2) M
    change (B.coord 0) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 0) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q0
    change (B.coord 1) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 1) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q1
    change (B.coord 2) (a.1 • V 0+a.2.1 • V 1+a.2.2 • V 2)=
      (B.coord 2) (b.1 • V 0+b.2.1 • V 1+b.2.2 • V 2) at Q2
    norm_num [map_add,map_smul,coordinates,smul_eq_mul] at Q0 Q1 Q2
    exact Prod.ext Q0 (Prod.ext Q1 Q2)
  have TS : Function.Surjective T := by
    intro p
    refine ⟨(B.repr p 0,B.repr p 1,B.repr p 2),?_⟩
    have H := B.sum_repr p
    rw [Fin.sum_univ_three,Be,Be,Be] at H
    exact H
  have QQ : Set.range P=(fun p=>o+w+T p) '' sevenCorners t := by
    rw [Q,rotate_near_cube_shape]
    congr 1
    funext p
    dsimp [T]
    abel
  refine ⟨T,⟨TI,TS⟩,QQ,?_⟩
  intro p pp q qp neq
  obtain ⟨i,Ip⟩ : o+w+T p∈Set.range P := by rw [QQ]; exact ⟨p,pp,rfl⟩
  obtain ⟨j,Iq⟩ : o+w+T q∈Set.range P := by rw [QQ]; exact ⟨q,qp,rfl⟩
  have ij : i≠j := by
    intro Eq
    apply neq
    apply TI
    exact add_left_cancel (Ip.symm.trans ((congrArg P Eq).trans Iq))
  have H := U i j ij
  rw [Ip,Iq] at H
  convert H using 2
  rw [map_sub]
  abel

#print axioms near_cube_form_has_affine_linear_chart

end SWChart
end TruthMines.FewDistances.LargeRatio
