module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.IntegralGroupVolume
import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Cone
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge

/-! # Iwasawa exponents from suffix minors

The actual longest-orbit suffix minors bound the Iwasawa exponents and detect the integral unipotents at exponent zero.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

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

private theorem low_if_outside_tail (hr : r ≤ n) (t : Fin n)
    (ht : ∀ i : Fin r, tailRow hr i ≠ t) : t.val < n-r := by
  by_contra hh
  have hT := t.isLt
  let i : Fin r := ⟨n-1-t.val,by omega⟩
  apply ht i
  apply Fin.ext
  simp only [tailRow, Fin.val_rev, Fin.val_castLE, i]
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
        have ht₀ := low_if_outside_tail hr t ht'
        have hi := i.isLt
        simp only [Fin.lt_def, tailRow, Fin.val_rev, Fin.val_castLE]
        omega
      have hz : b.val.val (tailRow hr i) t = 0 := b.property.1 hlt
      change b.val.val (tailRow hr i) t * g.val t (cols j) = 0
      rw [hz,zero_mul]
    _ = _ := Finset.sum_map _ _ _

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
    (u.val.val.submatrix (Fin.castLE hr) (Fin.castLE hr)).det = 1 := by
  have hu := (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  have he : (u.val.val.submatrix (Fin.castLE hr) (Fin.castLE hr)).IsUpperTriangular := by
    intro i j hij
    have hj : Fin.castLE hr j < Fin.castLE hr i := hij
    change u.val.val (Fin.castLE hr i) (Fin.castLE hr j) = 0
    rw [(Gn.mem_N u.val).mp hu hj.le,Matrix.one_apply_ne hj.ne']
  rw [Matrix.det_of_isUpperTriangular he]
  have hd (i : Fin r) :
      (u.val.val.submatrix (Fin.castLE hr) (Fin.castLE hr)) i i = 1 := by
    rw [Matrix.submatrix_apply,(Gn.mem_N u.val).mp hu le_rfl,Matrix.one_apply_eq]
  simp only [hd,Finset.prod_const_one]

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

private theorem ord_prod {T : Type*} (s : Finset T) (f : T → Fvˣ) :
    v.ord (∏ i ∈ s, f i) = ∑ i ∈ s, v.ord (f i) := by
  calc
    v.ord (∏ i ∈ s, f i) = (v.ordHom (∏ i ∈ s, f i)).toAdd := rfl
    _ = (∏ i ∈ s, v.ordHom (f i)).toAdd :=
      congrArg Multiplicative.toAdd (map_prod v.ordHom f s)
    _ = ∑ i ∈ s, (v.ordHom (f i)).toAdd := toAdd_prod s _
    _ = ∑ i ∈ s, v.ord (f i) := Finset.sum_congr rfl (fun _ _ => rfl)

private theorem bOrders_sum_zero (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) : (∑ i, bOrders v b i) = 0 := by
  have hK : w₀ ∈ Kv := perm_mem_finitePlaceIntegralSubgroup v L
  have he := congrArg (fun g : Gv => v.ord (Matrix.GeneralLinearGroup.det g)) h
  change v.ord (Matrix.GeneralLinearGroup.det (w₀*u.val)) =
    v.ord (Matrix.GeneralLinearGroup.det (b.val*k.val)) at he
  rw [map_mul,map_mul,v.ord_mul,v.ord_mul,longest_unipotent_det_one v u,
    v.ord_one, GodementJacquet.determinant_order_eq_zero_of_integral v w₀ hK,
    GodementJacquet.determinant_order_eq_zero_of_integral v k.val k.property,
    GodementJacquet.upperBorel_det_eq_prod v b, ord_prod v] at he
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
  rw [ord_prod v] at ht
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

end Spherical
