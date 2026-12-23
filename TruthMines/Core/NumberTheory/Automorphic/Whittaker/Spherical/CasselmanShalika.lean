module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.IntegralGroupVolume
import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry
import TruthMines.Core.NumberTheory.Arith.Place.ValuationProducts
import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.UnipotentCoordinates
import TruthMines.Core.NumberTheory.Automorphic.Whittaker.BruhatRanks
import TruthMines.Core.LinearAlgebra.Unitriangular.Determinant
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Factorization
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.Functional
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.JointRationality

/-! The finite-place Casselman–Shalika formula, from Iwasawa minors to the
Haar-normalized spherical value. The compact cutoffs stabilize, without
asserting whole-unipotent absolute integrability. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

section

section TailMinorsPart

open Matrix
open scoped BigOperators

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

/-- The last rows in descending order, so the longest permutation sends
them directly to the first rows in order. -/
def tailRow (hr : r ≤ n) (i : Fin r) : Fin n := (Fin.castLE hr i).rev

private theorem tailRow_injective (hr : r ≤ n) : Function.Injective (tailRow hr) := by
  intro a b h
  have he := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  simp only [tailRow, Fin.val_rev, Fin.val_castLE] at he
  exact Fin.ext (by omega)

private theorem tailRow_lt (hr : r ≤ n) {a b : Fin r} (h : a < b) : tailRow hr b < tailRow hr a := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def, tailRow, Fin.val_rev, Fin.val_castLE] at h ⊢
  omega

theorem tailSubmatrix_borel_mul (hr : r ≤ n) (b : Bv) (g : Gv) (cols : Fin r → Fin n) :
    (b.val*g).val.submatrix (tailRow hr) cols =
    b.val.val.submatrix (tailRow hr) (tailRow hr) * g.val.submatrix (tailRow hr) cols := by
  let e' (i : Fin r) : RankInvariance.Tail n (n-r) :=
    ⟨tailRow hr i, by
      simp only [tailRow, Fin.val_rev, Fin.val_castLE]
      have hi := i.isLt
      omega⟩
  let e : Fin r ≃ RankInvariance.Tail n (n-r) := Equiv.ofBijective e' ⟨by
    intro i j h
    exact tailRow_injective hr (congrArg Subtype.val h), by
    intro t
    have ht := t.property
    have hn := t.val.isLt
    let j : Fin r := ⟨n-1-t.val.val, by omega⟩
    refine ⟨j, Subtype.ext (Fin.ext ?_)⟩
    simp only [e', tailRow, Fin.val_rev, Fin.val_castLE, j]
    omega⟩
  have he := RankInvariance.submatrix_tail_mul_upper_left b.val.val g.val
    (fun _ _ hij => b.property.1 hij) (n-r) cols
  have he' := congrArg (fun A : Matrix (RankInvariance.Tail n (n-r)) (Fin r) Fv =>
    A.submatrix e id) he
  rw [Matrix.submatrix_mul _ _ e e id e.bijective] at he'
  exact he'

theorem integral_det_minor (k : Kv) (a b : Fin r → Fin n) :
    (k.val.val.submatrix a b).det ∈ O := by
  apply GodementJacquet.determinant_mem_subring_of_matrixUnitCube v
  apply (GodementJacquet.mem_matrixUnitCube_iff v _).mpr
  intro i j
  exact Minuscule.hasIntegralEntries_of_integralGroup v k (a i) (b j)

def tailDiagonalProduct (hr : r ≤ n) (b : Bv) : Fvˣ :=
  ∏ i : Fin r, upperBorelDiagonal n b (tailRow hr i)

theorem determinant_borel_tail (hr : r ≤ n) (b : Bv) :
    (b.val.val.submatrix (tailRow hr) (tailRow hr)).det = (tailDiagonalProduct v hr b : Fv) := by
  have hb : (b.val.val.submatrix (tailRow hr) (tailRow hr)).IsLowerTriangular := by
    intro i j hij
    exact b.property.1 (tailRow_lt hr hij)
  rw [Matrix.det_of_isLowerTriangular _ hb]
  change _ = Units.coeHom Fv (∏ i, upperBorelDiagonal n b (tailRow hr i))
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => (upperBorelDiagonal_val b (tailRow hr i)).symm)

theorem longest_tail_submatrix (hr : r ≤ n) (u : Nv) (cols : Fin r → Fin n) :
    (w₀*u.val).val.submatrix (tailRow hr) cols =
      u.val.val.submatrix (Fin.castLE hr) cols := by
  ext i j
  simp only [Units.val_mul, Matrix.submatrix_apply, Gn.perm_mul, Fin.revPerm_symm,
    tailRow, Fin.revPerm_apply, Fin.rev_rev]

private theorem determinant_unipotent_head (hr : r ≤ n) (u : Nv) :
    (u.val.val.submatrix (Fin.castLE hr) (Fin.castLE hr)).det = 1 :=
  LinearAlgebra.Unitriangular.det_toMatrix
    (LinearAlgebra.Unitriangular.leadingBlock hr ((RealWhittaker.longestUnipotentEquiv n Fv).symm u))

/-- The pivot exponents lie in the positive-root cone. -/
theorem tailOrder_nonpos_of_isLongestOrbit (hr : r ≤ n) (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) : v.ord (tailDiagonalProduct v hr b) ≤ 0 := by
  let cols := Fin.castLE hr
  have hm := congrArg (fun g : Gv => (g.val.submatrix (tailRow hr) cols).det) h
  change ((w₀*u.val).val.submatrix (tailRow hr) cols).det =
    ((b.val*k.val).val.submatrix (tailRow hr) cols).det at hm
  rw [longest_tail_submatrix v hr,determinant_unipotent_head v hr,
    tailSubmatrix_borel_mul v hr,Matrix.det_mul,determinant_borel_tail v hr] at hm
  have hnorm := congrArg norm hm
  rw [norm_one,norm_mul] at hnorm
  have hk := Local.mem_integers.mp (integral_det_minor v k (tailRow hr) cols)
  have hD : 1 ≤ ‖(tailDiagonalProduct v hr b : Fv)‖ := by
    calc
      1 = _ := hnorm
      _ ≤ ‖(tailDiagonalProduct v hr b : Fv)‖ * 1 := mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = _ := mul_one _
  rw [v.norm_eq,← _root_.zpow_zero v.step] at hD
  have hp := (zpow_right_strictMono₀ v.one_lt_step).le_iff_le.mp hD
  omega

private theorem longest_head_minor_integral_of_zero_orders (hr : r ≤ n) (u : Nv)
    (b : Bv) (k : Kv) (h : w₀*u.val = b.val*k.val)
    (hzero : ∀ i, v.ord (upperBorelDiagonal n b i) = 0) (cols : Fin r → Fin n) :
    (u.val.val.submatrix (Fin.castLE hr) cols).det ∈ O := by
  rw [← longest_tail_submatrix v hr u cols,h,tailSubmatrix_borel_mul v hr,
    Matrix.det_mul,determinant_borel_tail v hr]
  apply (Place.fin v).subring.mul_mem _ (integral_det_minor v k (tailRow hr) cols)
  change (Units.coeHom Fv (∏ i, upperBorelDiagonal n b (tailRow hr i))) ∈ O
  rw [map_prod]
  apply (Place.fin v).subring.prod_mem
  intro i _
  apply Local.mem_integers.mpr
  change ‖(↑(upperBorelDiagonal n b (tailRow hr i)) : Fv)‖ ≤ 1
  rw [v.norm_eq,hzero,neg_zero,zpow_zero]

private theorem longest_head_minor_entry (u : Nv) (i j : Fin n) :
    ∃ (cols : Fin (i.val+1) → Fin n),
      (u.val.val.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt)) cols).det = u.val.val i j := by
  classical
  let h : i.val+1 ≤ n := Nat.succ_le_of_lt i.isLt
  let t : Fin (i.val+1) := Fin.last i.val
  let cols (a : Fin (i.val+1)) : Fin n := if a=t then j else Fin.castLE h a
  refine ⟨cols,?_⟩
  have hu := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  have he : (u.val.val.submatrix (Fin.castLE h) cols).IsUpperTriangular := by
    intro a b hab
    have hb : b ≠ t := by
      intro hEq
      subst b
      exact (Fin.le_last a).not_gt hab
    have hl : Fin.castLE h b < Fin.castLE h a := hab
    change u.val.val (Fin.castLE h a) (cols b) = 0
    rw [show cols b = Fin.castLE h b from ite_eq_right hb,(Gn.mem_N u.val).mp hu hl.le,
      Matrix.one_apply_ne hl.ne']
  rw [Matrix.det_of_isUpperTriangular he]
  rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ t)]
  · have ht : Fin.castLE h t = i := Fin.ext rfl
    simp [cols,ht]
  · intro a _ ha
    change u.val.val (Fin.castLE h a) (cols a) = 1
    rw [show cols a = Fin.castLE h a from ite_eq_right ha,(Gn.mem_N u.val).mp hu le_rfl,
      Matrix.one_apply_eq]

theorem longest_unipotent_det_one (u : Nv) : Matrix.GeneralLinearGroup.det u.val = 1 := by
  apply Units.ext
  change u.val.val.det = 1
  exact Pattern.Fits.det u.property

private theorem longest_integral_of_integral_entries (u : Nv)
    (hc : ∀ i j, u.val.val i j ∈ O) : u ∈ inversionUnipotentIntegers v L := by
  change u.val ∈ Kv
  apply (GodementJacquet.mem_integralGroup_iff_cube_order v u.val).mpr
  exact ⟨(GodementJacquet.mem_matrixUnitCube_iff v _).mpr hc, by
    rw [longest_unipotent_det_one v u, v.ord_one]⟩

/-- Zero pivot orders characterize the integral unipotents. -/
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

end TailMinorsPart

section IwasawaExponentsPart

open Matrix Set Topology Filter
open scoped BigOperators

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Support
open Whittaker.Spherical.CasselmanAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Bv" => finitePlaceBorel n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L

def bOrders (b : Bv) : Exponent n := fun i => v.ord (upperBorelDiagonal n b i)

def iwasawaOrders (g : Gv) : Exponent n := bOrders v (borelIntegralFactor v g).val.1

theorem iwasawaOrders_eq_of_factorization {g : Gv} {b : Bv} {k : Kv}
    (h : g = b.val*k.val) : iwasawaOrders v g = bOrders v b := by
  funext i
  exact RankinSelberg.diagonalOrder_eq_of_hyperspecial_eq v
    ((borelIntegralFactor v g).property.symm.trans h) i

theorem iwasawaOrders_right_integral (g : Gv) (k : Kv) :
    iwasawaOrders v (g*k.val) = iwasawaOrders v g := by
  let z := borelIntegralFactor v g
  have he : g*k.val = z.val.1.val * (z.val.2*k).val := by
    exact (congrArg (fun x : Gv => x*k.val) z.property).trans (mul_assoc _ _ _)
  exact iwasawaOrders_eq_of_factorization v he

theorem iwasawaOrders_isLocallyConstant : IsLocallyConstant (iwasawaOrders (n := n) v) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hopen := (finitePlaceIntegralSubgroup_isOpen n v).preimage
    (continuous_const.mul continuous_id : Continuous fun x : Gv => g⁻¹*x)
  have hg : g ∈ {x : Gv | g⁻¹*x ∈ Kv} := by simp
  filter_upwards [hopen.mem_nhds hg] with x hx
  let k : Kv := ⟨g⁻¹*x,hx⟩
  have he : g*k.val = x := by change g*(g⁻¹*x)=x; group
  rw [← he,iwasawaOrders_right_integral]

private theorem bOrders_sum_zero (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) : (∑ i, bOrders v b i) = 0 := by
  have hK : w₀ ∈ Kv := perm_mem_finitePlaceIntegralSubgroup v L
  have he := congrArg (fun g : Gv => v.ord (Matrix.GeneralLinearGroup.det g)) h
  change v.ord (Matrix.GeneralLinearGroup.det (w₀*u.val)) =
    v.ord (Matrix.GeneralLinearGroup.det (b.val*k.val)) at he
  rw [map_mul,map_mul,v.ord_mul,v.ord_mul,longest_unipotent_det_one v u,
    v.ord_one, GodementJacquet.determinant_order_eq_zero_of_integral v w₀ hK,
    GodementJacquet.determinant_order_eq_zero_of_integral v k.val k.property,
    GodementJacquet.upperBorel_det_eq_prod v b, v.ord_prod] at he
  simpa [bOrders] using he.symm

private theorem tail_sum_eq_filter (e : Exponent n) (j : Fin n) :
    (∑ t : Fin (n-j.val), e (tailRow (Nat.sub_le _ _) t)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i<j), e i := by
  classical
  let R := n-j.val
  let hR : R ≤ n := Nat.sub_le _ _
  have hJ := j.isLt
  change (∑ t : Fin R,e (tailRow hR t)) = _
  apply Finset.sum_bij (fun t _ => tailRow hR t)
  · intro t _
    have ht := t.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, not_lt,
      tailRow, Fin.val_rev, Fin.val_castLE]
    dsimp only [R] at ht
    omega
  · intro i _ k _ he
    have hh := congrArg Fin.val he
    have hi := i.isLt
    have hk := k.isLt
    simp only [tailRow, Fin.val_rev, Fin.val_castLE] at hh
    exact Fin.ext (by omega)
  · intro i hi
    have hI := i.isLt
    have hb : j.val ≤ i.val := by simpa using (Finset.mem_filter.mp hi).2
    let t : Fin R := ⟨n-1-i.val,by dsimp [R]; omega⟩
    refine ⟨t,Finset.mem_univ _,Fin.ext ?_⟩
    simp only [tailRow, Fin.val_rev, Fin.val_castLE, t]
    omega
  · intro _ _; rfl

theorem iwasawaOrders_positiveCone (u : Nv) : PositiveCone (iwasawaOrders v (w₀*u.val)) := by
  let g := w₀*u.val
  let f := borelIntegralFactor v g
  let e := iwasawaOrders v g
  have he : e = bOrders v f.val.1 := rfl
  have hs : (∑ i,e i) = 0 := bOrders_sum_zero v u f.val.1 f.val.2 f.property
  refine ⟨hs,fun j => ?_⟩
  have ht := tailOrder_nonpos_of_isLongestOrbit v (Nat.sub_le n j.val) u f.val.1 f.val.2 f.property
  change v.ord (∏ i : Fin (n-j.val), upperBorelDiagonal n f.val.1
    (tailRow (Nat.sub_le n j.val) i)) ≤ 0 at ht
  rw [v.ord_prod] at ht
  have ht' : (∑ i : Fin (n-j.val), e (tailRow (Nat.sub_le n j.val) i)) ≤ 0 := ht
  rw [tail_sum_eq_filter] at ht'
  have hf := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n => i<j) (f := e)
  rw [hs] at hf
  change 0 ≤ ∑ i ∈ prefixSet j,e i
  unfold prefixSet
  omega

theorem iwasawaOrders_eq_zero_iff (u : Nv) :
    iwasawaOrders v (w₀*u.val) = 0 ↔ u ∈ inversionUnipotentIntegers v L := by
  let g := w₀*u.val
  let b := (borelIntegralFactor v g).val.1
  let k := (borelIntegralFactor v g).val.2
  have h : g = b.val*k.val := (borelIntegralFactor v g).property
  rw [iwasawaOrders_eq_of_factorization v h,← zeroIwasawa_exponents_iff_integral v u b k h]
  exact ⟨fun he i => congrFun he i,funext⟩

/-- The inducing parameter contributes one Laurent monomial. -/
theorem sphericalValue_laurent_factor (α : Fin n → ℂˣ) (g : Gv) :
    value v α g (normalizedSphericalVector v α).val =
      value v (fun _ : Fin n => 1) g (normalizedSphericalVector v (fun _ : Fin n => 1)).val *
        monomialValue (iwasawaOrders v g) (fun i => (α i : ℂ)) := by
  let z := borelIntegralFactor v g
  have hd (α : Fin n → ℂˣ) :
      value v α g (normalizedSphericalVector v α).val =
        (normalizedUnramifiedCharacter v α z.val.1 : ℂ) := by
    have h := normalizedSphericalVector_apply v α z.val.1 z.val.2
    rw [← z.property] at h
    exact h
  rw [hd,hd]
  change ((unramifiedBorelCharacter v α z.val.1) * (borelHalfModulus v n z.val.1) : ℂˣ).val =
    ((unramifiedBorelCharacter v (fun _ : Fin n => 1) z.val.1) *
      (borelHalfModulus v n z.val.1) : ℂˣ).val * _
  rw [Units.val_mul,Units.val_mul]
  have h₀ : unramifiedBorelCharacter v (fun _ : Fin n => 1) z.val.1 = 1 := by
    change (∏ i : Fin n, (1 : ℂˣ)^_) = _
    simp
  rw [h₀,Units.val_one,one_mul,mul_comm]
  unfold monomialValue
  congr 1
  change (Units.coeHom ℂ) (∏ i : Fin n, (α i)^v.ord (upperBorelDiagonal n z.val.1 i)) = _
  rw [map_prod]
  simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
  rfl

theorem sphericalValue_trivial_eq_one_of_zero_orders (g : Gv)
    (hg : iwasawaOrders v g = (0 : Exponent n)) :
    value v (fun _ : Fin n => 1) g (normalizedSphericalVector v (fun _ : Fin n => 1)).val = 1 := by
  let z := borelIntegralFactor v g
  have h := normalizedSphericalVector_apply v (fun _ : Fin n => 1) z.val.1 z.val.2
  rw [← z.property] at h
  change value v (fun _ : Fin n => 1) g (normalizedSphericalVector v (fun _ : Fin n => 1)).val =
    (normalizedUnramifiedCharacter v (fun _ : Fin n => 1) z.val.1 : ℂ) at h
  rw [h]
  have horders (i : Fin n) : v.ord (upperBorelDiagonal n z.val.1 i) = 0 := congrFun hg i
  simp [normalizedUnramifiedCharacter,unramifiedBorelCharacter,borelHalfModulus,horders]

end IwasawaExponentsPart

end

section

open Filter Matrix Set Topology _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet TruthMines.Core.NumberTheory.Automorphic.Whittaker.UniformJacquet


open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Exhaustion Whittaker.Genericity
open Whittaker.Support Whittaker.Spherical.CasselmanAlgebra

private theorem integral_eq_sum_over_finite_fibers
    {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (J : Set Ω) (hJ : MeasurableSet J)
    (E : Ω → T) (S : Finset T) (hS : ∀ u ∈ J, E u ∈ S)
    (hE : ∀ e, MeasurableSet (E ⁻¹' {e})) (W : Ω → ℂ) (hW : IntegrableOn W J μ)
    (χ : T → ℂ) :
    (∫ u in J, W u * χ (E u) ∂μ) =
      ∑ e ∈ S, (∫ u in J ∩ E ⁻¹' {e}, W u ∂μ) * χ e := by
  classical
  let C (e : T) := J ∩ E ⁻¹' {e}
  have hm (e : T) : MeasurableSet (C e) := hJ.inter (hE e)
  have heq (u : Ω) : J.indicator (fun u => W u * χ (E u)) u =
      ∑ e ∈ S, (C e).indicator W u * χ e := by
    by_cases hu : u ∈ J
    · rw [Set.indicator_of_mem hu,Finset.sum_eq_single_of_mem (E u) (hS u hu)]
      · rw [Set.indicator_of_mem (show u ∈ C (E u) from ⟨hu,rfl⟩)]
      · intro e he hne
        have hnot : u ∉ C e := fun h => hne h.2.symm
        rw [Set.indicator_of_notMem hnot,zero_mul]
    · rw [Set.indicator_of_notMem hu]
      symm
      apply Finset.sum_eq_zero
      intro e _
      rw [Set.indicator_of_notMem (fun h : u ∈ C e => hu h.1),zero_mul]
  rw [← integral_indicator hJ]
  simp only [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_mul_const,integral_indicator (hm e)]
  · intro e he
    apply Integrable.mul_const
    rw [integrable_indicator_iff (hm e)]
    exact hW.mono_set Set.inter_subset_left

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L
local notation "μ" => inversionUnipotentHaar v L

private theorem spherical_family_common_level :
    UniformRightFixed (n := n) v (fun α => α)
      (fun α => (normalizedSphericalVector v α).val) := by
  refine ⟨⟨Kv,finitePlaceIntegralSubgroup_isOpen n v⟩,fun α g hg => ?_⟩
  exact (normalizedSphericalVector v α).property ⟨g,hg⟩

/-- The spherical identity value has cone support and constant term one. -/
theorem exists_sphericalWhittaker_laurent (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ) :
    ∃ S : Finset (Exponent n), ∃ b : Exponent n → ℂ,
      (∀ e ∈ S, PositiveCone e) ∧ (0 : Exponent n) ∈ S ∧ b 0 = 1 ∧
      ∀ α : Fin n → ℂˣ, sphericalWhittaker v α ψ hψ.smoothGeneric 1 =
        laurentValue S b (fun i => (α i : ℂ)) := by
  classical
  obtain ⟨M,hM⟩ := uniform_stabilization v (fun α => α) ψ hψ.smoothGeneric
    (fun α => (normalizedSphericalVector v α).val) (spherical_family_common_level v)
  let J : Set Nv := ((unipotentLevel v M : OpenSubgroup Nv) : Set Nv)
  let E (u : Nv) := iwasawaOrders v (w₀ * u.val⁻¹)
  let W (u : Nv) := HaarIntegral.jacquetIntegrand v (fun _ : Fin n => 1) ψ (normalizedSphericalVector v (fun _ : Fin n => 1)).val u
  have hE : IsLocallyConstant E := (iwasawaOrders_isLocallyConstant v).comp_continuous
    (continuous_const.mul (continuous_inv.comp continuous_subtype_val))
  have hJc : IsCompact J := unipotentLevel_isCompact v M
  have hJo : IsOpen J := (unipotentLevel v M).isOpen
  have hf : (E '' J).Finite := isCompact_iff_finite.mp (hJc.image hE.continuous)
  let S := hf.toFinset
  let b (e : Exponent n) := ∫ u in J ∩ E ⁻¹' {e}, W u ∂μ
  let IntU := inversionUnipotentIntegers v L
  have hzero (u : Nv) : E u = 0 ↔ u ∈ IntU := by
    change iwasawaOrders v (w₀ * (u⁻¹).val) = 0 ↔ _
    rw [iwasawaOrders_eq_zero_iff v u⁻¹]
    exact IntU.inv_mem_iff
  have hIntU : (IntU : Set Nv) ⊆ J := by
    intro u hu
    apply unipotentLevel_monotone v (Nat.zero_le M)
    change contraction v 0 u ∈ (IntU : Set Nv)
    simpa only [contraction_zero] using hu
  have h0j : J ∩ E ⁻¹' {(0 : Exponent n)} = (IntU : Set Nv) := by
    ext u
    exact ⟨fun h => (hzero u).mp h.2,fun h => ⟨hIntU h,(hzero u).mpr h⟩⟩
  have h0S : (0 : Exponent n) ∈ S := hf.mem_toFinset.mpr
    ⟨1,hIntU IntU.one_mem,(hzero 1).mpr IntU.one_mem⟩
  have h0b : b 0 = 1 := by
    change (∫ u in J ∩ E ⁻¹' {0}, W u ∂μ) = _
    rw [h0j]
    have hmeas : MeasurableSet (IntU : Set Nv) := (inversionUnipotentIntegers_isOpen v L).measurableSet
    have hW1 (u : Nv) (hu : u ∈ IntU) : W u = 1 := by
      change (ψ u : ℂ)*value v (fun _ : Fin n => 1) (w₀*u.val⁻¹)
        (normalizedSphericalVector v (fun _ : Fin n => 1)).val = 1
      rw [hψ.trivial_integral u hu,Units.val_one,one_mul]
      exact sphericalValue_trivial_eq_one_of_zero_orders v _ ((hzero u).mpr hu)
    calc
      _ = ∫ _ in (IntU : Set Nv), (1:ℂ) ∂μ := setIntegral_congr_fun hmeas hW1
      _ = 1 := by
        rw [setIntegral_const,measureReal_def]
        have hm : μ (IntU : Set Nv) = 1 := inversionUnipotentHaar_integers v L
        exact congrArg (fun l : ENNReal => l.toReal • (1 : ℂ)) hm |>.trans (by simp)
  refine ⟨S,b,?_,h0S,h0b,?_⟩
  · intro e he
    obtain ⟨u,hu,heu⟩ := hf.mem_toFinset.mp he
    rw [← heu]
    exact iwasawaOrders_positiveCone v u⁻¹
  · intro α
    have hW (u : Nv) : HaarIntegral.jacquetIntegrand v α ψ (normalizedSphericalVector v α).val u =
        W u * monomialValue (E u) (fun i => (α i : ℂ)) := by
      change (ψ u : ℂ) * value v α (w₀*u.val⁻¹) (normalizedSphericalVector v α).val = _
      rw [sphericalValue_laurent_factor v α (w₀*u.val⁻¹),← mul_assoc]
      rfl
    have hWI : IntegrableOn W J μ := integrand_integrableOn v (fun _ : Fin n => 1)
      ψ hψ.smoothGeneric.1 (normalizedSphericalVector v (fun _ : Fin n => 1)).val M
    calc
      _ = whittakerFunctional v α ψ hψ.smoothGeneric (normalizedSphericalVector v α).val := by
        simp [sphericalWhittaker]
      _ = ∫ u in J, HaarIntegral.jacquetIntegrand v α ψ (normalizedSphericalVector v α).val u ∂μ :=
        (hM M le_rfl α).symm
      _ = ∫ u in J, W u * monomialValue (E u) (fun i => (α i : ℂ)) ∂μ := by simp only [hW]
      _ = _ := integral_eq_sum_over_finite_fibers μ J hJo.measurableSet E S
        (fun u hu => hf.mem_toFinset.mpr ⟨u,hu,rfl⟩) (fun e => ((IsLocallyConstant.iff_isOpen_fiber.mp hE) e).measurableSet)
        W hWI (fun e => monomialValue e (fun i => (α i : ℂ)))

end

section

open Matrix Set Topology
open scoped BigOperators


open RankinSelberg

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Genericity Whittaker.Support

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

def centralMonomial (α : Fin n → ℂˣ) (z : ℤ) : ℂ :=
  ∏ i, (α i : ℂ)^z

private theorem diagonalUniform_commute (z : ℤ) (g : Gv) :
    g * iwasawaDiagonal v (fun _ => z) = iwasawaDiagonal v (fun _ => z) * g := by
  apply Units.ext
  change g.val * Matrix.diagonal (fun _ : Fin n => ((v.uniformizer^z : Fvˣ) : Fv)) =
    Matrix.diagonal (fun _ : Fin n => ((v.uniformizer^z : Fvˣ) : Fv)) * g.val
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact mul_comm _ _

private theorem positiveRootOrderSum_uniform (m : Fin n → ℤ) (z : ℤ) :
    positiveRootOrderSum (m + fun _ => z) = positiveRootOrderSum m := by
  unfold positiveRootOrderSum
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Pi.add_apply]
  omega

private theorem torusHalf_uniform (m : Fin n → ℤ) (z : ℤ) :
    torusHalf v (m + fun _ => z) = torusHalf v m := by
  unfold torusHalf
  rw [borelHalfModulus_eq_zpow,borelHalfModulus_eq_zpow,borel_diag_orders,borel_diag_orders,
    positiveRootOrderSum_uniform]

private theorem center_character (α : Fin n → ℂˣ) (z : ℤ) :
    (normalizedUnramifiedCharacter v α
      (diagonalInBorel (torusUnits v (fun _ : Fin n => z))) : ℂ) = centralMonomial α z := by
  let b := diagonalInBorel (torusUnits v (fun _ : Fin n => z))
  have horders := borel_diag_orders v (fun _ : Fin n => z)
  have hHalf : borelHalfModulus v n b = 1 := by
    rw [borelHalfModulus_eq_zpow]
    change residueCardSqrt v ^ positiveRootOrderSum
      (fun i => v.ord (upperBorelDiagonal n (diagonalInBorel (torusUnits v (fun _ : Fin n => z))) i)) = 1
    rw [horders]
    simp [positiveRootOrderSum]
  change (normalizedUnramifiedCharacter v α b : ℂ) = centralMonomial α z
  rw [show normalizedUnramifiedCharacter v α b =
    unramifiedBorelCharacter v α b * borelHalfModulus v n b from rfl,hHalf,mul_one]
  change (Units.coeHom ℂ) (∏ i : Fin n, (α i)^v.ord (upperBorelDiagonal n b i)) = _
  rw [map_prod]
  simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val]
  unfold centralMonomial
  exact Finset.prod_congr rfl (fun i _ => by rw [congrFun horders i])

private theorem center_acts (α : Fin n → ℂˣ) (z : ℤ) (f : UnramifiedPrincipalSeriesSpace v α) :
    unramifiedPrincipalSeries v α (iwasawaDiagonal v (fun _ => z)) f =
      centralMonomial α z • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change value v α (g * iwasawaDiagonal v (fun _ => z)) f = centralMonomial α z * value v α g f
  rw [diagonalUniform_commute]
  let b := diagonalInBorel (torusUnits v (fun _ : Fin n => z))
  change value v α (b.val*g) f = _
  rw [value_borel_mul,center_character]

/-- Central translation in the true spherical Whittaker function. -/
theorem normalizedTorusValue_uniform_shift (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) (z : ℤ) :
    normalizedTorusValue v α ψ hψ (m + fun _ => z) =
      centralMonomial α z * normalizedTorusValue v α ψ hψ m := by
  unfold normalizedTorusValue
  rw [torusHalf_uniform]
  have hW :
      sphericalWhittaker v α ψ hψ (iwasawaDiagonal v (m + fun _ => z)) =
        centralMonomial α z * sphericalWhittaker v α ψ hψ (iwasawaDiagonal v m) := by
    rw [torusDiagonal_mul]
    unfold sphericalWhittaker
    rw [map_mul]
    change whittakerFunctional v α ψ hψ
      (unramifiedPrincipalSeries v α (iwasawaDiagonal v m)
        (unramifiedPrincipalSeries v α (iwasawaDiagonal v (fun _ => z))
          (normalizedSphericalVector v α).val)) = _
    rw [center_acts,LinearMap.map_smul,LinearMap.map_smul,smul_eq_mul]
  rw [hW,mul_div_assoc]

end

section

open Matrix Set Topology


open RankinSelberg

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Genericity
open Whittaker.Spherical.CasselmanAlgebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))
local notation "q" => (v.asIdeal.absNorm : ℂ)

/-- The Euler product dictated by the open-cell Haar normalization.
It is the existing normalized Weyl denominator for the longest element. -/
def casselmanShalikaEuler (α : Fin n → ℂˣ) : ℂ :=
  Intertwining.Smooth.normalizedWeylDenominator v (Fin.revPerm (n := n)) α

theorem casselmanShalikaEuler_eq_denominator (α : Fin n → ℂˣ) :
    casselmanShalikaEuler v α = denominator q⁻¹ (fun i => (α i : ℂ)) := by
  classical
  let e : Intertwining.WeylInversion (Fin.revPerm (n := n)) ≃
      {p : Fin n × Fin n // p ∈ positiveRootPairs n} :=
    { toFun p := ⟨(Fin.rev p.val.2, Fin.rev p.val.1), mem_positiveRootPairs.mpr (by
        have h : p.val.1 < p.val.2 := p.property.1
        change Fin.rev p.val.2 < Fin.rev p.val.1
        simpa using h)⟩
      invFun p := ⟨(Fin.rev p.val.2, Fin.rev p.val.1), by
        have h := mem_positiveRootPairs.mp p.property
        change Fin.rev p.val.2 < Fin.rev p.val.1 ∧
          Fin.rev (Fin.rev p.val.1) < Fin.rev (Fin.rev p.val.2)
        simpa using h⟩
      left_inv p := by apply Subtype.ext; ext <;> simp
      right_inv p := by apply Subtype.ext; ext <;> simp }
  rw [casselmanShalikaEuler, Intertwining.Smooth.normalizedWeylDenominator, denominator]
  rw [Finset.prod_subtype (positiveRootPairs n) (fun _ => Iff.rfl)]
  apply Fintype.prod_equiv e _ _
  intro p
  have he : (e p).val = (Fin.rev p.val.2, Fin.rev p.val.1) := rfl
  rw [rootFactor, Intertwining.inversionRootRatio, Fin.revPerm_symm, he]
  all_goals rfl

theorem sphericalWhittaker_at_one (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : IsConductorZero v ψ) :
    sphericalWhittaker v α ψ hψ.smoothGeneric 1 = casselmanShalikaEuler v α := by
  obtain ⟨S,b,hS,hzero,hb,hF⟩ := exists_sphericalWhittaker_laurent v ψ hψ
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq₀ : q ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans
      (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hq₁ : ‖q⁻¹‖ < 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq
  have hW (a : Fin n → ℂ) (i j : Fin n) (hij : i.val+1 = j.val)
      (ha : ∀ k, a k ≠ 0) (hr : ‖a i/a j‖ < 1) :
      rootFactor q⁻¹ a (i,j) * laurentValue S b (a ∘ Equiv.swap i j) =
        rootFactor q⁻¹ a (j,i) * laurentValue S b a := by
    let a' (k : Fin n) : ℂˣ := Units.mk0 (a k) (ha k)
    have he := simpleWeyl_exact_functional_relation v a' hij hr ψ hψ.smoothGeneric.1 hψ
    simp only [hF] at he
    have hw : (fun k => (weylTwist (Equiv.swap i j) a' k : ℂ)) = a ∘ Equiv.swap i j := by
      funext k
      simp [weylTwist,a']
    rw [hw] at he
    simpa only [rootFactor,a',Units.val_mk0,inv_div] using he
  rw [hF, casselmanShalikaEuler_eq_denominator]
  exact laurentValue_eq_denominator q⁻¹ (inv_ne_zero hq₀) hq₁ S b hS hzero hb hW
    (fun i => (α i : ℂ)) (fun i => (α i).ne_zero)

section PositiveRank

variable [NeZero n]

def centralShift (m : Fin n → ℤ) : ℤ :=
  m ⟨n-1,Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩

private theorem centralShift_le (m : Fin n → ℤ) (hm : Antitone m) (i : Fin n) :
    centralShift m ≤ m i := by
  apply hm
  change i.val ≤ n-1
  have hi := i.isLt
  omega

def shiftedPartition (m : Fin n → ℤ) (hm : Antitone m) : SchurPartition n :=
  ⟨fun i => (m i - centralShift m).toNat,
    fun _i _j hij => Int.toNat_le_toNat (sub_le_sub_right (hm hij) _)⟩

theorem castShape_shiftedPartition_add (m : Fin n → ℤ) (hm : Antitone m) :
    castShape (shiftedPartition m hm).val + (fun _ => centralShift m) = m := by
  funext i
  change ((m i-centralShift m).toNat : ℤ) + centralShift m = m i
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (centralShift_le m hm i))]
  ring

/-- The Laurent Schur character of an integral dominant highest weight. -/
def integralSchur (α : Fin n → ℂˣ) (m : Fin n → ℤ) (hm : Antitone m) : ℂ :=
  centralMonomial α (centralShift m) *
    MvPolynomial.eval (fun i => (α i : ℂ)) (schurPolynomial (shiftedPartition m hm))

omit [NeZero n] in
private theorem normalizedTorusValue_zero (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : SmoothGeneric ψ) :
    normalizedTorusValue v α ψ hψ 0 = sphericalWhittaker v α ψ hψ 1 := by
  have hT : iwasawaDiagonal v (0 : Fin n → ℤ) = 1 := by
    unfold iwasawaDiagonal
    have h : (fun i : Fin n => v.uniformizer ^ (0 : Fin n → ℤ) i) = 1 := by
      funext i
      change v.uniformizer ^ (0 : ℤ) = 1
      exact zpow_zero _
    rw [h,map_one]
  have hδ : torusHalf v (0 : Fin n → ℤ) = 1 := by
    unfold torusHalf
    simp [borelHalfModulus,torusUnits]
  rw [normalizedTorusValue,hT,hδ,div_one]

/-- The full Haar-normalized formula, including repeated parameters and off-chamber vanishing. -/
theorem casselmanShalika (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) :
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) =
      if hm : Antitone m then
        torusHalf v m * casselmanShalikaEuler v α * integralSchur α m hm
      else 0 := by
  classical
  have hW := torus_value_eq v α ψ hψ.smoothGeneric m
  by_cases hm : Antitone m
  · rw [dite_eq_left hm,hW]
    have hshift := normalizedTorusValue_uniform_shift v α ψ hψ.smoothGeneric
      (castShape (shiftedPartition m hm).val) (centralShift m)
    rw [castShape_shiftedPartition_add m hm,
      normalizedTorusValue_schur_shape α v ψ hψ (shiftedPartition m hm),
      normalizedTorusValue_zero v α ψ hψ.smoothGeneric,
      sphericalWhittaker_at_one v α ψ hψ] at hshift
    rw [hshift]
    unfold integralSchur
    rw [schurPolynomial_eq_triangular]
    ring
  · rw [dite_eq_right hm,hW, normalizedTorusValue_non_dominant v α ψ hψ m hm,mul_zero]

end PositiveRank

end

end Spherical
