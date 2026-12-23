module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Cone
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.TailMinors

/-!
# Iwasawa exponents and Laurent monomials on the actual open orbit
-/

@[expose] public section

open Matrix Set Topology Filter
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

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
  let z := borelIntegralFactor v g
  have hb : (b⁻¹*z.val.1).val ∈ Kv := borelIntegralOverlap_mem v (z.property.symm.trans h)
  funext i
  have hz := diagonalOrder_eq_zero_of_integral v (b⁻¹*z.val.1) hb i
  rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,v.ord_mul] at hz
  have hx : v.ord ((upperBorelDiagonal n b i)⁻¹) =
      -v.ord (upperBorelDiagonal n b i) := by
    have h := v.ord_mul (upperBorelDiagonal n b i) ((upperBorelDiagonal n b i)⁻¹)
    rw [mul_inv_cancel,v.ord_one] at h
    omega
  rw [hx] at hz
  change v.ord (upperBorelDiagonal n z.val.1 i) = v.ord (upperBorelDiagonal n b i)
  omega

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
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs => rw [Finset.prod_insert hi,Finset.sum_insert hi,v.ord_mul,hs]

private theorem det_norm_le_one (k : Kv) :
    ‖(Matrix.GeneralLinearGroup.det k.val : Fv)‖ ≤ 1 := by
  have hk : k.val ∈ integralSubgroup n O := k.property
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hk
  let A : Matrix (Fin n) (Fin n) O := fun i j => ⟨_,hk.1 i j⟩
  have hm : (Place.fin v).subring.subtype.mapMatrix A = k.val.val := rfl
  change ‖k.val.val.det‖ ≤ 1
  apply Local.mem_integers.mp
  rw [← hm,← RingHom.map_det]
  exact (A.det).property

private theorem det_ord_integral (k : Kv) :
    v.ord (Matrix.GeneralLinearGroup.det k.val) = 0 := by
  have h₁ := det_norm_le_one v k
  have h₂ := det_norm_le_one v k⁻¹
  change ‖(Matrix.GeneralLinearGroup.det k.val⁻¹ : Fv)‖ ≤ 1 at h₂
  rw [map_inv,Units.val_inv_eq_inv_val,norm_inv,← one_div,
    div_le_iff₀ (norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det k.val).ne_zero),one_mul] at h₂
  rw [v.ord_eq_iff,neg_zero,zpow_zero]
  exact le_antisymm h₁ h₂

private theorem unipotent_det_one (u : Nv) : Matrix.GeneralLinearGroup.det u.val = 1 := by
  have hN : u.val ∈ Gn.N n Fv := by
    exact (congrArg (fun H : Subgroup Gv => u.val ∈ H)
      (longestInversion_eq_upperUnipotent (F := Fv) (n := n))).mp u.property
  apply Units.ext
  change u.val.val.det = 1
  have htri : u.val.val.IsUpperTriangular := by
    intro i j h
    change j < i at h
    exact ((Gn.mem_N u.val).mp hN h.le).trans (Matrix.one_apply_ne h.ne')
  rw [Matrix.det_of_isUpperTriangular htri]
  have hd (i : Fin n) : u.val.val i i = 1 := by
    rw [(Gn.mem_N u.val).mp hN le_rfl,Matrix.one_apply_eq]
  simp [hd]

private theorem borel_det_prod (b : Bv) :
    Matrix.GeneralLinearGroup.det b.val = ∏ i, upperBorelDiagonal n b i := by
  classical
  apply Units.ext
  change b.val.val.det = (Units.coeHom Fv) (∏ i, upperBorelDiagonal n b i)
  rw [map_prod,Matrix.det_of_isUpperTriangular]
  · rfl
  · intro i j hij
    exact b.property.1 hij

private theorem bOrders_sum_zero (u : Nv) (b : Bv) (k : Kv)
    (h : w₀*u.val = b.val*k.val) : (∑ i, bOrders v b i) = 0 := by
  have hK : w₀ ∈ Kv := perm_mem_finitePlaceIntegralSubgroup v L
  have he := congrArg (fun g : Gv => v.ord (Matrix.GeneralLinearGroup.det g)) h
  change v.ord (Matrix.GeneralLinearGroup.det (w₀*u.val)) =
    v.ord (Matrix.GeneralLinearGroup.det (b.val*k.val)) at he
  rw [map_mul,map_mul,v.ord_mul,v.ord_mul,unipotent_det_one v u,
    v.ord_one,det_ord_integral v ⟨w₀,hK⟩,det_ord_integral v k,borel_det_prod v b,ord_prod v] at he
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
  · intro t ht
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,tailRow]
    dsimp only [R]
    omega
  · intro i hi k hk he
    apply Fin.ext
    have hh := congrArg Fin.val he
    change n-R+i.val = n-R+k.val at hh
    omega
  · intro i hi
    have hI := i.isLt
    have hb : j.val ≤ i.val := by simpa using (Finset.mem_filter.mp hi).2
    let t : Fin R := ⟨i.val-j.val,by dsimp [R]; omega⟩
    refine ⟨t,Finset.mem_univ _,Fin.ext ?_⟩
    change n-R+(i.val-j.val)=i.val
    dsimp only [R]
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

/-- The inducing parameter enters a spherical value by one Laurent monomial:
the actual Iwasawa exponent of the argument. -/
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

end Spherical
