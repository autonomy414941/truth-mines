module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-!
# Trailing Iwasawa minors on the longest unipotent orbit
-/

@[expose] public section

open Matrix
open scoped BigOperators

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion

variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "O" => Place.subring (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L

def tailRow (hr : r ≤ n) (i : Fin r) : Fin n :=
  ⟨n-r+i.val, by have := i.isLt; omega⟩

def headRow (hr : r ≤ n) (i : Fin r) : Fin n :=
  ⟨i.val, i.isLt.trans_le hr⟩

private theorem tailRow_injective (hr : r ≤ n) : Function.Injective (tailRow hr) := by
  intro a b h
  have he := congrArg Fin.val h
  change n-r+a.val = n-r+b.val at he
  exact Fin.ext (Nat.add_left_cancel he)

private theorem tailRow_lt (hr : r ≤ n) {a b : Fin r} (h : a < b) : tailRow hr a < tailRow hr b := by
  change n-r+a.val < n-r+b.val
  exact Nat.add_lt_add_left h _

private theorem tailRow_reverse (hr : r ≤ n) (i : Fin r) :
    Fin.rev (tailRow hr (Fin.rev i)) = headRow hr i := by
  apply Fin.ext
  simp only [Fin.val_rev,tailRow,headRow]
  have := i.isLt
  omega

private theorem low_if_outside_tail (hr : r ≤ n) (t : Fin n)
    (ht : ∀ i : Fin r, tailRow hr i ≠ t) : t.val < n-r := by
  by_contra hh
  let i : Fin r := ⟨t.val-(n-r),by have := t.isLt; omega⟩
  apply ht i
  apply Fin.ext
  change n-r+(t.val-(n-r)) = t.val
  omega

theorem tailSubmatrix_borel_mul (hr : r ≤ n) (b : Bv) (g : Gv) (cols : Fin r → Fin n) :
    (b.val*g).val.submatrix (tailRow hr) cols =
    b.val.val.submatrix (tailRow hr) (tailRow hr) * g.val.submatrix (tailRow hr) cols := by
  classical
  let e : Fin r ↪ Fin n := ⟨tailRow hr,tailRow_injective hr⟩
  ext i j
  simp only [Units.val_mul,Matrix.submatrix_apply,Matrix.mul_apply]
  calc
    _ = ∑ t ∈ Finset.univ.map e, b.val.val (tailRow hr i) t * g.val t (cols j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => ?_)
      have ht' (x : Fin r) : tailRow hr x ≠ t := by
        intro h
        apply ht
        exact Finset.mem_map.mpr ⟨x,Finset.mem_univ _,h⟩
      have hlt : t < tailRow hr i := by
        change t.val < n-r+i.val
        exact (low_if_outside_tail hr t ht').trans_le (Nat.le_add_right _ _)
      have hz : b.val.val (tailRow hr i) t = 0 := b.property.1 hlt
      change b.val.val (tailRow hr i) t * g.val t (cols j) = 0
      rw [hz,zero_mul]
    _ = _ := Finset.sum_map _ _ _

private theorem tailSubmatrix_borel_mul_reverse (hr : r ≤ n) (b : Bv) (g : Gv)
    (cols : Fin r → Fin n) :
    (b.val*g).val.submatrix (tailRow hr ∘ Fin.rev) cols =
     b.val.val.submatrix (tailRow hr ∘ Fin.rev) (tailRow hr ∘ Fin.rev) *
      g.val.submatrix (tailRow hr ∘ Fin.rev) cols := by
  classical
  ext i j
  have hh := congrFun (congrFun (tailSubmatrix_borel_mul v hr b g cols) (Fin.rev i)) j
  simp only [Matrix.submatrix_apply,Function.comp_apply,Matrix.mul_apply] at hh ⊢
  rw [hh]
  exact ((Equiv.Perm.sum_comp (Fin.revPerm (n := r)) Finset.univ
    (fun k => b.val.val (tailRow hr (Fin.rev i)) (tailRow hr k) * g.val (tailRow hr k) (cols j))
    (by intro k _; exact Finset.mem_univ k)).symm)

private theorem integral_det_minor (k : Kv) (a b : Fin r → Fin n) :
    (k.val.val.submatrix a b).det ∈ O := by
  classical
  have hk : ∀ i j, k.val.val i j ∈ O := by
    have h : k.val ∈ integralSubgroup n O := k.property
    rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at h
    exact h.1
  let A : Matrix (Fin r) (Fin r) O := fun i j => ⟨k.val.val (a i) (b j),hk _ _⟩
  have hA : ((Place.fin v).subring.subtype).mapMatrix A = k.val.val.submatrix a b := rfl
  rw [← hA,← RingHom.map_det]
  exact A.det.property

def tailDiagonalProduct (hr : r ≤ n) (b : Bv) : Fvˣ :=
  ∏ i : Fin r, upperBorelDiagonal n b (tailRow hr i)

theorem determinant_borel_tail (hr : r ≤ n) (b : Bv) :
    (b.val.val.submatrix (tailRow hr) (tailRow hr)).det = (tailDiagonalProduct v hr b : Fv) := by
  have hb : (b.val.val.submatrix (tailRow hr) (tailRow hr)).IsUpperTriangular := by
    intro i j hij
    exact b.property.1 (tailRow_lt hr hij)
  rw [Matrix.det_of_isUpperTriangular hb]
  change _ = Units.coeHom Fv (∏ i, upperBorelDiagonal n b (tailRow hr i))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => (upperBorelDiagonal_val b (tailRow hr i)).symm)

private theorem determinant_borel_tail_reverse (hr : r ≤ n) (b : Bv) :
    (b.val.val.submatrix (tailRow hr ∘ Fin.rev) (tailRow hr ∘ Fin.rev)).det =
      (tailDiagonalProduct v hr b : Fv) := by
  rw [← Matrix.submatrix_submatrix]
  exact (Matrix.det_submatrix_equiv_self Fin.revPerm _).trans (determinant_borel_tail v hr b)

theorem longest_reverse_tail_submatrix (hr : r ≤ n) (u : Nv) (cols : Fin r → Fin n) :
    (w₀*u.val).val.submatrix (tailRow hr ∘ Fin.rev) cols =
      u.val.val.submatrix (headRow hr) cols := by
  ext i j
  simp only [Units.val_mul,Matrix.submatrix_apply,Function.comp_apply,Gn.perm_mul,
    Fin.revPerm_symm]
  change u.val.val (Fin.rev (tailRow hr (Fin.rev i))) (cols j) = _
  rw [tailRow_reverse]

private theorem determinant_unipotent_head (hr : r ≤ n) (u : Nv) :
    (u.val.val.submatrix (headRow hr) (headRow hr)).det = 1 := by
  have hu := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  have he : (u.val.val.submatrix (headRow hr) (headRow hr)).IsUpperTriangular := by
    intro i j hij
    have hj : headRow hr j < headRow hr i := hij
    change u.val.val (headRow hr i) (headRow hr j) = 0
    rw [(Gn.mem_N u.val).mp hu hj.le,Matrix.one_apply_ne hj.ne']
  rw [Matrix.det_of_isUpperTriangular he]
  have hd (i : Fin r) :
      (u.val.val.submatrix (headRow hr) (headRow hr)) i i = 1 := by
    rw [Matrix.submatrix_apply,(Gn.mem_N u.val).mp hu le_rfl,Matrix.one_apply_eq]
  simp only [hd,Finset.prod_const_one]

/-- The actual Iwasawa pivot orders of the longest unipotent orbit lie in
the positive-root cone (all trailing sums are nonpositive). -/
theorem tailOrder_nonpos_of_isLongestOrbit (hr : r ≤ n) (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) : v.ord (tailDiagonalProduct v hr b) ≤ 0 := by
  let cols := headRow hr
  have hm := congrArg (fun g : Gv => (g.val.submatrix (tailRow hr ∘ Fin.rev) cols).det) h
  change ((w₀*u.val).val.submatrix (tailRow hr ∘ Fin.rev) cols).det =
    ((b.val*k.val).val.submatrix (tailRow hr ∘ Fin.rev) cols).det at hm
  rw [longest_reverse_tail_submatrix v hr,determinant_unipotent_head v hr,
    tailSubmatrix_borel_mul_reverse v hr,Matrix.det_mul,determinant_borel_tail_reverse v hr] at hm
  have hnorm := congrArg norm hm
  rw [norm_one,norm_mul] at hnorm
  have hk := Local.mem_integers.mp (integral_det_minor v k (tailRow hr ∘ Fin.rev) cols)
  have hD : 1 ≤ ‖(tailDiagonalProduct v hr b : Fv)‖ := by
    calc
      1 = _ := hnorm
      _ ≤ ‖(tailDiagonalProduct v hr b : Fv)‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = _ := mul_one _
  rw [v.norm_eq,← _root_.zpow_zero v.step] at hD
  have hp := (zpow_right_strictMono₀ v.one_lt_step).le_iff_le.mp hD
  omega

/-- Every trailing minor is integral when all the Borel pivot orders vanish. -/
private theorem longest_head_minor_integral_of_zero_orders (hr : r ≤ n) (u : Nv)
    (b : Bv) (k : Kv) (h : w₀*u.val = b.val*k.val)
    (hzero : ∀ i, v.ord (upperBorelDiagonal n b i) = 0) (cols : Fin r → Fin n) :
    (u.val.val.submatrix (headRow hr) cols).det ∈ O := by
  rw [← longest_reverse_tail_submatrix v hr u cols,h,tailSubmatrix_borel_mul_reverse v hr,
    Matrix.det_mul,determinant_borel_tail_reverse v hr]
  apply (Place.fin v).subring.mul_mem _ (integral_det_minor v k (tailRow hr ∘ Fin.rev) cols)
  change (Units.coeHom Fv (∏ i, upperBorelDiagonal n b (tailRow hr i))) ∈ O
  rw [map_prod]
  apply (Place.fin v).subring.prod_mem
  intro i _
  apply Local.mem_integers.mpr
  change ‖(↑(upperBorelDiagonal n b (tailRow hr i)) : Fv)‖ ≤ 1
  rw [v.norm_eq,hzero,neg_zero,zpow_zero]

private theorem longest_head_minor_entry (u : Nv) (i j : Fin n) :
    ∃ (cols : Fin (i.val+1) → Fin n),
      (u.val.val.submatrix (headRow (Nat.succ_le_of_lt i.isLt)) cols).det = u.val.val i j := by
  classical
  let h : i.val+1 ≤ n := Nat.succ_le_of_lt i.isLt
  let t : Fin (i.val+1) := Fin.last i.val
  let cols (a : Fin (i.val+1)) : Fin n := if a=t then j else headRow h a
  refine ⟨cols,?_⟩
  have hu := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  have he : (u.val.val.submatrix (headRow h) cols).IsUpperTriangular := by
    intro a b hab
    have hb : b ≠ t := by
      intro hEq
      subst b
      exact (Fin.le_last a).not_gt hab
    have hl : headRow h b < headRow h a := hab
    change u.val.val (headRow h a) (cols b) = 0
    rw [show cols b = headRow h b from ite_eq_right hb,(Gn.mem_N u.val).mp hu hl.le,
      Matrix.one_apply_ne hl.ne']
  rw [Matrix.det_of_isUpperTriangular he]
  rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ t)]
  · have ht : headRow h t = i := Fin.ext rfl
    simp [cols,ht]
  · intro a _ ha
    change u.val.val (headRow h a) (cols a) = 1
    rw [show cols a = headRow h a from ite_eq_right ha,(Gn.mem_N u.val).mp hu le_rfl,
      Matrix.one_apply_eq]

private theorem longest_integral_of_integral_entries (u : Nv)
    (hc : ∀ i j, u.val.val i j ∈ O) : u ∈ inversionUnipotentIntegers v L := by
  classical
  have hu := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  have hdet : u.val.val.det = 1 := by
    have htri : u.val.val.IsUpperTriangular := by
      intro i j h
      change j < i at h
      exact ((Gn.mem_N u.val).mp hu h.le).trans (Matrix.one_apply_ne h.ne')
    rw [Matrix.det_of_isUpperTriangular htri]
    have hd (i : Fin n) : u.val.val i i = 1 := by
      rw [(Gn.mem_N u.val).mp hu le_rfl,Matrix.one_apply_eq]
    simp [hd]
  let A : Matrix (Fin n) (Fin n) O := fun i j => ⟨_,hc i j⟩
  have hA : (Place.fin v).subring.subtype.mapMatrix A = u.val.val := rfl
  have ha : A.det = 1 := by
    apply Subtype.ext
    change (Place.fin v).subring.subtype A.det = 1
    rw [RingHom.map_det,hA,hdet]
  let UO := Matrix.GeneralLinearGroup.mk'' A (by rw [ha]; exact isUnit_one)
  change u.val ∈ integralSubgroup n O
  refine ⟨UO,?_⟩
  exact Units.ext hA

/-- Zero Iwasawa exponent on the actual open orbit corresponds exactly to
the integer unipotents. This identifies the constant Laurent coefficient. -/
theorem zeroIwasawa_exponents_iff_integral (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) :
    (∀ i, v.ord (upperBorelDiagonal n b i) = 0) ↔ u ∈ inversionUnipotentIntegers v L := by
  constructor
  · intro hzero
    apply longest_integral_of_integral_entries v u
    intro i j
    obtain ⟨cols,he⟩ := longest_head_minor_entry v u i j
    exact he ▸ longest_head_minor_integral_of_zero_orders v
      (Nat.succ_le_of_lt i.isLt) u b k h hzero cols
  · intro hu i
    have hG := (finitePlaceIntegralSubgroup n v).mul_mem (perm_mem_finitePlaceIntegralSubgroup v L) hu
    have hb : b.val ∈ Kv := by
      have hb' := (finitePlaceIntegralSubgroup n v).mul_mem hG
        ((finitePlaceIntegralSubgroup n v).inv_mem k.property)
      change w₀*u.val*k.val⁻¹ ∈ Kv at hb'
      rw [h,mul_assoc,mul_inv_cancel,mul_one] at hb'
      exact hb'
    exact diagonalOrder_eq_zero_of_integral v b hb i

end Spherical
