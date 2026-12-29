module

public import TruthMines.Results.GenericCayleyOrderTwo.Statement
import TruthMines.Results.GenericCayleyOrderTwo.Coordinates
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finiteness of the ordinary critical group, via the maximum principle
and integral denominator clearing. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators Matrix
open Matrix

theorem laplacian_apply_diff (d : ℕ) (w : Vertex d → ℕ) (x : Vertex d → ℚ) (y : Vertex d) :
    (laplacian ℚ w *ᵥ x) y = ∑ v, (w v : ℚ)*(x y-x (y+v)) := by
  have hsum : ∑ z : Vertex d, (w (y+z) : ℚ)*x z = ∑ v : Vertex d, (w v : ℚ)*x (y+v) := by
    apply Fintype.sum_equiv (Equiv.addLeft y)
    intro z
    change _ = (w (y+z):ℚ)*x (y+(y+z))
    rw [← add_assoc,add_self_zero,zero_add]
  simp [Matrix.mulVec,dotProduct,laplacian,sub_mul,Finset.sum_sub_distrib,hsum,mul_sub,← Finset.sum_mul]

theorem laplacian_const (d : ℕ) (w : Vertex d → ℕ) (c : ℚ) :
    laplacian ℚ w *ᵥ (fun _ => c) = 0 := by
  ext y
  rw [laplacian_apply_diff]
  simp

theorem laplacian_kernel_constants (d : ℕ) (w : Vertex d → ℕ) (hw : connected w)
    (x : Vertex d → ℚ) (hx : laplacian ℚ w *ᵥ x=0) : ∀ y, x y=x 0 := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ x ⟨0,Finset.mem_univ _⟩
  let M := x z
  have hmax (y : Vertex d) : x y ≤ M := hz y (Finset.mem_univ _)
  have hstep (y v : Vertex d) (hy : x y=M) (hv : w v≠0) : x (y+v)=M := by
    have hsum : ∑ t : Vertex d, (w t:ℚ)*(M-x (y+t))=0 := by
      have h := congrFun hx y
      rw [laplacian_apply_diff,hy] at h
      exact h
    have hn (t : Vertex d) (_ : t∈Finset.univ) : 0≤(w t:ℚ)*(M-x (y+t)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hmax _))
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum v (Finset.mem_univ _)
    have hnz : (w v:ℚ)≠0 := by exact_mod_cast hv
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hnz)).symm
  let T : Submodule (ZMod 2) (Vertex d) :=
    { carrier := {v | ∀ y, x y=M → x (y+v)=M}
      zero_mem' := by intro y hy; simpa using hy
      add_mem' := by
        intro a b ha hb y hy
        rw [← add_assoc]
        exact hb _ (ha _ hy)
      smul_mem' := by
        intro c v hv y hy
        have h01 : ∀ c : ZMod 2, c=0 ∨ c=1 := by decide
        rcases h01 c with rfl|rfl
        · simpa using hy
        · simpa using hv y hy }
  have hT : Submodule.span (ZMod 2) {v : Vertex d | w v≠0} ≤ T :=
    Submodule.span_le.mpr fun v hv y hy => hstep y v hy hv
  rw [hw] at hT
  have hall (y : Vertex d) : x y=M := by
    have h := hT (Submodule.mem_top : z+y ∈ (⊤ : Submodule (ZMod 2) (Vertex d)))
    change ∀ t, x t=M → x (t+(z+y))=M at h
    have hh := h z rfl
    rw [← add_assoc,add_self_zero,zero_add] at hh
    exact hh
  intro y
  rw [hall y,hall 0]

def degreeLinear (K : Type*) [Field K] (d : ℕ) : (Vertex d → K) →ₗ[K] K where
  toFun x := ∑ v, x v
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem degreeLinear_surj (K : Type*) [Field K] (d : ℕ) : Function.Surjective (degreeLinear K d) := by
  intro c
  exact ⟨Pi.single 0 c,by simp [degreeLinear]⟩

def lapKerEquiv (d : ℕ) (w : Vertex d → ℕ) (hw : connected w) :
    LinearMap.ker (laplacian ℚ w).mulVecLin ≃ₗ[ℚ] ℚ where
  toFun x := x.val 0
  invFun c := ⟨fun _ => c,laplacian_const d w c⟩
  left_inv x := by
    apply Subtype.ext
    funext y
    exact (laplacian_kernel_constants d w hw x.val x.property y).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem laplacian_range_eq_degree_zero (d : ℕ) (w : Vertex d → ℕ) (hw : connected w) :
    LinearMap.range (laplacian ℚ w).mulVecLin = LinearMap.ker (degreeLinear ℚ d) := by
  let L := (laplacian ℚ w).mulVecLin
  let D := degreeLinear ℚ d
  have hL : LinearMap.range L ≤ LinearMap.ker D := by
    rintro a ⟨b,rfl⟩
    exact (lapIntoDegreeZero ℚ w b).property
  have hker : Module.finrank ℚ (LinearMap.ker L)=1 := by
    rw [(lapKerEquiv d w hw).finrank_eq,Module.finrank_self]
  have hdeg : Module.finrank ℚ (LinearMap.range D)=1 := by
    rw [LinearMap.range_eq_top.mpr (degreeLinear_surj ℚ d),finrank_top,Module.finrank_self]
  have hL' := L.finrank_range_add_finrank_ker
  have hD' := D.finrank_range_add_finrank_ker
  rw [hker] at hL'
  rw [hdeg] at hD'
  change LinearMap.range L=LinearMap.ker D
  exact Submodule.eq_of_le_of_finrank_eq hL (by omega)

theorem rational_clear_denominators {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℕ, m≠0 ∧ ∃ y : ι → ℤ, ∀ i, (y i : ℚ)=(m:ℚ)*x i := by
  let m := ∏ i, (x i).den
  have hm : m ≠ 0 := ne_of_gt (Finset.prod_pos fun i _ => (x i).den_pos)
  have hd i : (x i).den ∣ m := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨m,hm,fun i => (k i:ℤ)*(x i).num,?_⟩
  intro i
  rw [Int.cast_mul,Int.cast_natCast,hk i,Nat.cast_mul]
  have hn : ((x i).den:ℚ)≠0 := by exact_mod_cast (x i).den_nz
  have he : (x i).num = (x i)*((x i).den:ℚ) :=
    (div_eq_iff hn).mp (x i).num_div_den
  rw [he]
  ring

theorem integral_critical_torsion (d : ℕ) (w : Vertex d → ℕ) (hw : connected w)
    (a : CriticalGroup w) : ∃ m : ℕ, m≠0 ∧ m • a=0 := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (lapIntoDegreeZero ℤ w).range a
  let bQ : Vertex d → ℚ := fun v => (b.val v:ℚ)
  have hb : bQ∈LinearMap.ker (degreeLinear ℚ d) := by
    change ∑ v, (b.val v:ℚ)=0
    rw [← Int.cast_sum]
    exact_mod_cast b.property
  rw [← laplacian_range_eq_degree_zero d w hw] at hb
  obtain ⟨y,hy⟩ := hb
  obtain ⟨m,hm,z,hz⟩ := rational_clear_denominators y
  refine ⟨m,hm,?_⟩
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨z,?_⟩
  apply Subtype.ext
  ext i
  change (laplacian ℤ w *ᵥ z) i = (m:ℕ) • b.val i
  apply (Int.cast_injective (α:=ℚ))
  have h : (laplacian ℚ w *ᵥ y) i=(b.val i:ℚ) := congrFun hy i
  simp only [Matrix.mulVec,dotProduct,laplacian,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ite,
    Int.cast_natCast,Int.cast_zero,hz,nsmul_eq_mul] at *
  calc
    _ = ∑ j : Vertex d, (m:ℚ)*(( (if i=j then ∑ v, (w v:ℚ) else 0)-(w (i+j):ℚ))*y j) := by
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [← Finset.mul_sum,h]

theorem critical_finite (d : ℕ) (w : Vertex d → ℕ) (hw : connected w) : Finite (CriticalGroup w) := by
  let S := (degree ℤ d).ker.toIntSubmodule
  haveI : Module.Finite ℤ S := inferInstance
  haveI : Module.Finite ℤ (DegreeZero ℤ d) := inferInstanceAs (Module.Finite ℤ S)
  haveI : Module.Finite ℤ (CriticalGroup w) := Module.Finite.of_surjective
    (QuotientAddGroup.mk' (lapIntoDegreeZero ℤ w).range).toIntLinearMap
    (QuotientAddGroup.mk'_surjective _)
  apply Module.finite_of_fg_torsion
  intro a
  obtain ⟨m,hm,hma⟩ := integral_critical_torsion d w hw a
  refine ⟨⟨(m:ℤ),?_⟩,?_⟩
  · simpa using hm
  · simpa using hma

end TruthMines.Results.GenericCayleyOrderTwo
