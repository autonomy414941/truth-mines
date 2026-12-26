module

import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.IntegralGroupVolume
import TruthMines.Core.NumberTheory.Arith.Place.ValuationProducts
import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.OppositeCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.FlagReindexing
import TruthMines.Core.LinearAlgebra.Unitriangular.Determinant
import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupHausdorffYoung
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape
import TruthMines.Core.NumberTheory.Automorphic.Spherical.CentralClass
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.Functional
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.JointRationality

/-! The finite-place Casselman–Shalika formula, from Iwasawa minors to the
Haar-normalized spherical value. The compact cutoffs stabilize, without
asserting whole-unipotent absolute integrability. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Matrix Set Topology LinearAlgebra.GeneralLinear Arith Intertwining RankinSelberg
open Whittaker.Exhaustion Whittaker.Spherical.CasselmanAlgebra
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "O" => Place.subring (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "w₀" => Gn.perm Fv L

section TailMinorsPart

variable {r : ℕ}
local notation "Bv" => upperBorel (F := Fv) n

/-- The last rows in descending order, so the longest permutation sends
them directly to the first rows in order. -/
def tailRow (hr : r ≤ n) (i : Fin r) : Fin n :=
  ((RealWhittaker.revPrefixEquiv hr) i).val

private theorem tailRow_apply (hr : r ≤ n) (i : Fin r) :
    tailRow hr i = (Fin.castLE hr i).rev := rfl

private theorem tailRow_lt (hr : r ≤ n) {a b : Fin r} (h : a < b) : tailRow hr b < tailRow hr a := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def, tailRow_apply, Fin.val_rev, Fin.val_castLE] at h ⊢
  omega

theorem tailSubmatrix_borel_mul (hr : r ≤ n) (b : Bv) (g : Gv) (cols : Fin r → Fin n) :
    (b.val*g).val.submatrix (tailRow hr) cols =
    b.val.val.submatrix (tailRow hr) (tailRow hr) * g.val.submatrix (tailRow hr) cols := by
  let e : Fin r ≃ RankInvariance.Tail n (n-r) :=
    (RealWhittaker.revPrefixEquiv hr).trans
      (Equiv.subtypeEquivRight (RealWhittaker.mem_revPrefix_iff_tail hr))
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
    tailRow_apply, Fin.revPerm_apply, Fin.rev_rev]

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
  refine mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v u.val
    (fun i j => Local.mem_integers.mp (hc i j)) ?_
  exact (congrArg (fun a : Fvˣ => ‖(a : Fv)‖) (longest_unipotent_det_one v u)).trans norm_one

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

open Filter

open Whittaker.Support

local notation "Bv" => finitePlaceBorel n v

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
  have he : RealWhittaker.revPrefix n R = Finset.univ.filter (fun i : Fin n => ¬ i<j) := by
    ext i
    rw [RealWhittaker.mem_revPrefix_iff_tail hR]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def]
    have hj := j.isLt
    dsimp only [R]
    omega
  change (∑ t : Fin R, e (tailRow hR t)) = _
  calc
    _ = ∑ i : ↥(RealWhittaker.revPrefix n R), e i.val :=
      Fintype.sum_equiv (RealWhittaker.revPrefixEquiv hR) _ _ (fun _ => rfl)
    _ = ∑ i ∈ RealWhittaker.revPrefix n R, e i :=
      Finset.sum_coe_sort _ _
    _ = _ := by rw [he]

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

section

open Filter _root_.MeasureTheory
open Whittaker.StableJacquet Whittaker.UniformJacquet

open Whittaker.Genericity Whittaker.Support

open TruthMines.Core.MeasureTheory.GaugeTheory.FourierInterpolation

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
  let F : SimpleFunc Nv (Exponent n) := by
    refine ⟨J.indicator E, fun e => ?_, (hf.insert 0).subset ?_⟩
    · exact (hE.continuous.measurable.indicator hJo.measurableSet) (measurableSet_singleton e)
    · rintro _ ⟨u,rfl⟩
      by_cases hu : u ∈ J
      · rw [Set.indicator_of_mem hu]
        exact Or.inr ⟨u,hu,rfl⟩
      · simp [Set.indicator_of_notMem hu]
  have hFE (u : Nv) (hu : u ∈ J) : F u = E u := Set.indicator_of_mem hu _
  let S := F.range
  let b (e : Exponent n) := ∫ u in F ⁻¹' {e}, W u ∂(Measure.restrict μ J)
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
  have h0j : F ⁻¹' {(0 : Exponent n)} ∩ J = (IntU : Set Nv) := by
    ext u
    exact ⟨fun ⟨he,hu⟩ => (hzero u).mp ((hFE u hu).symm.trans he),
      fun hu => ⟨(hFE u (hIntU hu)).trans ((hzero u).mpr hu), hIntU hu⟩⟩
  have hFone : F 1 = 0 := (hFE 1 (hIntU IntU.one_mem)).trans ((hzero 1).mpr IntU.one_mem)
  have h0S : (0 : Exponent n) ∈ S := hFone ▸ F.mem_range_self 1
  have h0b : b 0 = 1 := by
    change (∫ u in F ⁻¹' {0}, W u ∂(Measure.restrict μ J)) = _
    rw [Measure.restrict_restrict (F.measurableSet_fiber 0),h0j]
    have hmeas : MeasurableSet (IntU : Set Nv) := (inversionUnipotentIntegers_isOpen v L).measurableSet
    have hW1 (u : Nv) (hu : u ∈ IntU) : W u = 1 := by
      change (ψ u : ℂ)*value v (fun _ : Fin n => 1) (w₀*u.val⁻¹)
        (normalizedSphericalVector v (fun _ : Fin n => 1)).val = 1
      rw [hψ.trivial_integral u hu,Units.val_one,one_mul]
      exact sphericalValue_trivial_eq_one_of_zero_orders v _ ((hzero u).mpr hu)
    calc
      _ = ∫ _ in (IntU : Set Nv), (1:ℂ) ∂μ := setIntegral_congr_fun hmeas hW1
      _ = 1 := by
        rw [setIntegral_const,measureReal_def,
          show μ (IntU : Set Nv) = 1 from inversionUnipotentHaar_integers v L]
        simp
  refine ⟨S,b,?_,h0S,h0b,?_⟩
  · intro e he
    obtain ⟨u,rfl⟩ := SimpleFunc.mem_range.mp he
    by_cases hu : u ∈ J
    · rw [hFE u hu]
      exact iwasawaOrders_positiveCone v u⁻¹
    · change PositiveCone (J.indicator E u)
      simp [Set.indicator_of_notMem hu,PositiveCone]
  · intro α
    let χ (e : Exponent n) := monomialValue e (fun i => (α i : ℂ))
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
      _ = ∫ u in J, χ (F u) • W u ∂μ := by
        apply setIntegral_congr_fun hJo.measurableSet
        intro u hu
        change _ = χ (F u) * W u
        rw [hW u,hFE u hu]
        exact mul_comm _ _
      _ = ∑ e : fiberIndex F, χ e.val • ∫ u in fiberSet F e, W u ∂(Measure.restrict μ J) :=
        integral_fiberApply_smul F (fun e => χ e.val) hWI
      _ = _ := by
        change (∑ e : ↥S, χ e.val * b e.val) = ∑ e ∈ S, b e * χ e
        rw [Finset.sum_coe_sort S (fun e => χ e * b e)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

section

open Whittaker.Genericity Whittaker.Support

def centralMonomial (α : Fin n → ℂˣ) (z : ℤ) : ℂ :=
  ∏ i, (α i : ℂ)^z

private theorem borelHalfModulus_constant (z : ℤ) :
    borelHalfModulus v n (diagonalInBorel (torusUnits v (fun _ : Fin n => z))) = 1 := by
  rw [borelHalfModulus_eq_zpow, borel_diag_orders]
  simp [positiveRootOrderSum]

private theorem torusHalf_uniform (m : Fin n → ℤ) (z : ℤ) :
    torusHalf v (m + fun _ => z) = torusHalf v m := by
  rw [torusHalf_add]
  simp [torusHalf, borelHalfModulus_constant]

theorem IsSphericalWhittaker.central_one {ψ : Nv→*ℂˣ} {W : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (α : Fin n→ℂˣ)
    (hEigen : HasMinusculeEigenvalues v α W) (g : Gv) :
    W (g*iwasawaDiagonal v (fun _=>1))=(∏ i,(α i : ℂ))*W g := by
  classical
  let a := iwasawaDiagonal v (fun _ : Fin n=>1)
  have hD : minusculeDiagonal v (Finset.univ : Finset (Fin n))=a := by
    apply Units.ext
    rw [Minuscule.minusculeDiagonal_matrix]
    simp [a,iwasawaDiagonal]
  have hS : (sphericalCosetSupport_finite v (minusculeDiagonal v (Finset.univ : Finset (Fin n)))).toFinset={QuotientGroup.mk a} := by
    ext c
    simp only [Set.Finite.mem_toFinset,Finset.mem_singleton,sphericalCosetSupport]
    rw [hD]
    change c∈doubleCosetSupport (finitePlaceIntegralSubgroup n v)
      (Automorphic.Spherical.uniformizerDiagonal v
        (Automorphic.Spherical.constantCartanWeight n 1).val) ↔ _
    rw [Automorphic.Spherical.constantDoubleCosetSupport,Set.mem_singleton_iff]
    rfl
  have h := hEigen Finset.univ g
  rw [hS,Finset.sum_singleton] at h
  simp only [Finset.card_univ,Fintype.card_fin,Nat.sub_self,mul_zero,pow_zero,one_mul,
    minusculeEulerCoefficient_top] at h
  rw [hW.right_coset_eq v g (Quotient.out (QuotientGroup.mk a)) a (by simp)] at h
  exact h

/-- Central translation of any actual spherical eigenfunction. The single
central double coset forces this identity; a chosen principal-series model
or a separate hypothesis about its central character is unnecessary. -/
theorem IsSphericalWhittaker.uniform_shift {ψ : Nv→*ℂˣ} {W : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (α : Fin n→ℂˣ)
    (hEigen : HasMinusculeEigenvalues v α W) (m : Fin n→ℤ) (z : ℤ) :
    normalizedEigenTorusValue v W (m+fun _=>z)=
      centralMonomial α z*normalizedEigenTorusValue v W m := by
  classical
  let F := normalizedEigenTorusValue v W
  let P : ℂ := ∏ i,(α i : ℂ)
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>(α i).ne_zero
  have hstep (k : Fin n→ℤ) : F (k+fun _=>1)=P*F k := by
    unfold F normalizedEigenTorusValue
    rw [torusHalf_uniform,torusDiagonal_mul,hW.central_one v α hEigen,mul_div_assoc]
  change F (m+fun _=>z)=centralMonomial α z*F m
  rw [centralMonomial,Finset.prod_zpow]
  change F (m+fun _=>z)=P^z*F m
  induction z using Int.induction_on with
  | zero =>
    change F (m+0)=P^(0:ℤ)*F m
    simp
  | succ j ih =>
    change F (m+(fun _ : Fin n=>(j:ℤ)+1))=P^((j:ℤ)+1)*F m
    have he : m+(fun _ : Fin n=>(j:ℤ)+1)=
        (m+fun _ : Fin n=>(j:ℤ))+(fun _ : Fin n=>1) := by
      funext i
      simp only [Pi.add_apply]
      ring
    rw [he,hstep,ih,zpow_add_one₀ hP]
    ring
  | pred j ih =>
    change F (m+(fun _ : Fin n=>-(j:ℤ)-1))=P^(-(j:ℤ)-1)*F m
    have he : (m+(fun _ : Fin n=>-(j:ℤ)-1))+(fun _ : Fin n=>1)=
        m+(fun _ : Fin n=>-(j:ℤ)) := by
      funext i
      simp only [Pi.add_apply]
      ring
    have ht := hstep (m+fun _ : Fin n=>-(j:ℤ)-1)
    rw [he,ih] at ht
    apply mul_left_cancel₀ hP
    rw [←ht,zpow_sub_one₀ hP]
    field_simp

/-- Central translation in the true spherical Whittaker function. -/
theorem normalizedTorusValue_uniform_shift (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) (z : ℤ) :
    normalizedTorusValue v α ψ hψ (m + fun _ => z) =
      centralMonomial α z * normalizedTorusValue v α ψ hψ m :=
  (sphericalWhittaker_isSpherical v α ψ hψ).uniform_shift v α
    (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ) m z

end

section

open Whittaker.Genericity

local notation "q" => (v.asIdeal.absNorm : ℂ)

/-- The Euler product dictated by the open-cell Haar normalization.
It is the existing normalized Weyl denominator for the longest element. -/
def casselmanShalikaEuler (α : Fin n → ℂˣ) : ℂ :=
  Intertwining.Smooth.normalizedWeylDenominator v (Fin.revPerm (n := n)) α

theorem casselmanShalikaEuler_eq_denominator (α : Fin n → ℂˣ) :
    casselmanShalikaEuler v α = denominator q⁻¹ (fun i => (α i : ℂ)) := by
  classical
  let u : WeylInversion (Fin.revPerm (n := n)) ≃ LinearAlgebra.Unitriangular.UpperIndex n :=
    Equiv.subtypeEquivRight fun p => by
      change (p.1 < p.2 ∧ p.2.rev < p.1.rev) ↔ p.1 < p.2
      simp only [Fin.rev_lt_rev, and_self]
  let e := u.trans ((RealWhittaker.flipRoot n).trans
    (Equiv.subtypeEquivRight fun _ => mem_positiveRootPairs.symm))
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
theorem normalizedEigenTorusValue_zero (W : Gv→ℂ) :
    normalizedEigenTorusValue v W 0 = W 1 := by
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
  rw [normalizedEigenTorusValue,hT,hδ,div_one]

/-- The intrinsic Casselman--Shalika formula on every integral torus
weight, including repeated Satake values, negative weights, and the
case of vanishing value at one. No induced-model realization and no
nonvanishing unnormalized Jacquet integral are hypotheses. -/
theorem IsSphericalWhittaker.casselmanShalika {ψ : Nv→*ℂˣ} {W : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hψ : IsConductorZero v ψ)
    (α : Fin n→ℂˣ) (hEigen : HasMinusculeEigenvalues v α W) (m : Fin n→ℤ) :
    W (iwasawaDiagonal v m)=
      if hm : Antitone m then torusHalf v m * W 1 * integralSchur α m hm else 0 := by
  classical
  have hT := eigenTorus_value_eq v W m
  by_cases hm : Antitone m
  · rw [dite_eq_left hm,hT]
    have hshift := hW.uniform_shift v α hEigen (castShape (shiftedPartition m hm).val) (centralShift m)
    rw [castShape_shiftedPartition_add m hm,hW.schur_shape v α hψ hEigen,
      normalizedEigenTorusValue_zero] at hshift
    rw [hshift]
    unfold integralSchur
    rw [schurPolynomial_eq_triangular]
    ring
  · rw [dite_eq_right hm,hT,hW.normalized_non_dominant v hψ m hm,mul_zero]

/-- Two genuine spherical Whittaker eigenfunctions with the same
parameter and value at the identity agree everywhere by actual
unipotent--diagonal--hyperspecial Iwasawa decomposition. -/
theorem IsSphericalWhittaker.eq_of_one_eq {ψ : Nv→*ℂˣ} {W V : Gv→ℂ}
    (hW : IsSphericalWhittaker v ψ W) (hV : IsSphericalWhittaker v ψ V)
    (hψ : IsConductorZero v ψ) (α : Fin n→ℂˣ)
    (hw : HasMinusculeEigenvalues v α W) (hv : HasMinusculeEigenvalues v α V)
    (he : W 1=V 1) : W=V := by
  funext g
  obtain ⟨u,m,k,hg⟩ := exists_unipotent_diagonal_hyperspecial v g
  let u' : Nv := ⟨u.val,(longestInversion_eq_upperUnipotent (F:=Fv) (n:=n)).symm ▸ u.property⟩
  rw [hg]
  change W ((u'.val*iwasawaDiagonal v m)*k.val)=V ((u'.val*iwasawaDiagonal v m)*k.val)
  rw [hW.right,hV.right,hW.left,hV.left,
    hW.casselmanShalika v hψ α hw,hV.casselmanShalika v hψ α hv,he]

/-- The full Haar-normalized formula, including repeated parameters and off-chamber vanishing. -/
theorem casselmanShalika (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ) (hψ : IsConductorZero v ψ)
    (m : Fin n → ℤ) :
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) =
      if hm : Antitone m then
        torusHalf v m * casselmanShalikaEuler v α * integralSchur α m hm
      else 0 := by
  have h := (sphericalWhittaker_isSpherical v α ψ hψ.smoothGeneric).casselmanShalika v hψ α
    (sphericalWhittaker_hasMinusculeEigenvalues v α ψ hψ.smoothGeneric) m
  rw [sphericalWhittaker_at_one v α ψ hψ] at h
  exact h

end PositiveRank

end

end Spherical
