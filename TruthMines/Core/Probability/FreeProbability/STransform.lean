/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.STransformResolvent

/-! # Voiculescu’s S-transform: multiplicativity in formal power series

For arbitrary free elements of a complex unital algebra with a normalized linear expectation and nonzero first moments, the standard formal S-transform multiplies. No topology, traciality, positivity or extra transform identity is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}

def taggedPairs (i j : ι) (f g : A⟦X⟧) : ℕ→List (ι×A⟦X⟧)
  | 0 => []
  | n+1 => (i,f)::(j,g)::taggedPairs i j f g n

theorem taggedPairs_product (i j : ι) (f g : A⟦X⟧) (n : ℕ) :
    (taggedPairs i j f g n |>.map Prod.snd).prod=(f*g)^n := by
  induction n with
  | zero => simp [taggedPairs]
  | succ n ih => simp [taggedPairs,ih,pow_succ',mul_assoc]

theorem taggedPairs_mem (i j : ι) (f g : A⟦X⟧) (n : ℕ) (p : ι×A⟦X⟧)
    (h : p∈taggedPairs i j f g n) : p=(i,f)∨p=(j,g) := by
  induction n with
  | zero => simp [taggedPairs] at h
  | succ n ih =>
    simp only [taggedPairs,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih h

theorem taggedPairs_chain (i j : ι) (hij : i≠j) (f g : A⟦X⟧) (n : ℕ) :
    (taggedPairs i j f g n).IsChain (fun p q=>p.1≠q.1) := by
  induction n with
  | zero => simp [taggedPairs]
  | succ n ih =>
    cases n with
    | zero => simp [taggedPairs,hij]
    | succ n =>
      simp only [taggedPairs,List.isChain_cons_cons] at ih ⊢
      exact ⟨hij,hij.symm,ih⟩

theorem taggedPairs_append_chain (i j : ι) (hij : i≠j) (f g : A⟦X⟧) (n : ℕ) :
    (taggedPairs i j f g n++[(i,f)]).IsChain (fun p q=>p.1≠q.1) := by
  induction n with
  | zero => simp [taggedPairs]
  | succ n ih =>
    cases n with
    | zero => simp [taggedPairs,hij,hij.symm]
    | succ n =>
      simp only [taggedPairs,List.cons_append,List.isChain_cons_cons] at ih ⊢
      exact ⟨hij,hij.symm,ih⟩

theorem taggedPairs_prepend_chain (i j : ι) (hij : i≠j) (f g : A⟦X⟧) (n : ℕ) :
    ((j,g)::taggedPairs i j f g n).IsChain (fun p q=>p.1≠q.1) := by
  cases n with
  | zero => simp [taggedPairs]
  | succ n =>
    rw [taggedPairs,List.isChain_cons_cons]
    exact ⟨hij.symm,taggedPairs_chain i j hij f g (n+1)⟩

theorem taggedPairs_both_chain (i j : ι) (hij : i≠j) (f g : A⟦X⟧) (n : ℕ) :
    ((j,g)::(taggedPairs i j f g n++[(i,f)])).IsChain (fun p q=>p.1≠q.1) := by
  cases n with
  | zero => simp [taggedPairs,hij.symm]
  | succ n =>
    simp only [taggedPairs,List.cons_append,List.isChain_cons_cons]
    have h := taggedPairs_append_chain i j hij f g (n+1)
    simp only [taggedPairs,List.cons_append,List.isChain_cons_cons] at h
    exact ⟨hij.symm,h⟩

theorem seriesState_alternating_powers (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (f g : A⟦X⟧) (hf : CoeffsIn (S i) f) (hg : CoeffsIn (S j) g)
    (hzf : seriesState φ f=0) (hzg : seriesState φ g=0) (n : ℕ) :
    seriesState φ ((f*g)^n)=(if n=0 then 1 else 0) ∧
      seriesState φ (g*(f*g)^n)=0 ∧ seriesState φ ((f*g)^n*f)=0 ∧
      seriesState φ (g*(f*g)^n*f)=0 := by
  have hbase (w : List (ι×A⟦X⟧)) (hne : w≠[]) (hc : w.IsChain (fun p q=>p.1≠q.1))
      (hm : ∀ p∈w,p=(i,f)∨p=(j,g)) : seriesState φ (w.map Prod.snd).prod=0 := by
    apply series_alternating_centered_zero φ S hF w hne hc
    · intro p hp k
      rcases hm p hp with rfl|rfl
      · exact hf k
      · exact hg k
    · intro p hp
      rcases hm p hp with rfl|rfl
      · exact hzf
      · exact hzg
  refine ⟨?_,?_,?_,?_⟩
  · cases n with
    | zero => simp [seriesState_one φ hφ]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n),← taggedPairs_product i j]
      exact hbase _ (by simp [taggedPairs]) (taggedPairs_chain i j hij f g (n+1))
        (fun p hp=>taggedPairs_mem i j f g _ p hp)
  · rw [← taggedPairs_product i j f g n]
    exact hbase ((j,g)::taggedPairs i j f g n) (by simp) (taggedPairs_prepend_chain i j hij f g n)
      (fun p hp=>by
        rcases List.mem_cons.mp hp with rfl|hm
        · exact Or.inr rfl
        · exact taggedPairs_mem i j f g n p hm)
  · rw [← taggedPairs_product i j f g n]
    have h := hbase (taggedPairs i j f g n++[(i,f)]) (by simp)
      (taggedPairs_append_chain i j hij f g n) (fun p hp=>by
        rcases List.mem_append.mp hp with hm|hm
        · exact taggedPairs_mem i j f g n p hm
        · exact Or.inl (List.mem_singleton.mp hm))
    simpa using h
  · rw [← taggedPairs_product i j f g n]
    have h := hbase ((j,g)::(taggedPairs i j f g n++[(i,f)])) (by simp)
      (taggedPairs_both_chain i j hij f g n) (fun p hp=>by
        rcases List.mem_cons.mp hp with rfl|hm
        · exact Or.inr rfl
        · rcases List.mem_append.mp hm with hk|hk
          · exact taggedPairs_mem i j f g n p hk
          · exact Or.inl (List.mem_singleton.mp hk))
    simpa [mul_assoc] using h

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}

theorem seriesState_X_mul (φ : A→ₗ[ℂ] ℂ) (p : A⟦X⟧) :
    seriesState φ (X*p)=X*seriesState φ p := by
  rw [← scalarSeries_X (A:=A)]
  exact seriesState_scalar_mul φ X p

theorem seriesState_X_sq_mul (φ : A→ₗ[ℂ] ℂ) (p : A⟦X⟧) :
    seriesState φ (X^2*p)=X^2*seriesState φ p := by
  rw [pow_two,pow_two,mul_assoc,seriesState_X_mul,seriesState_X_mul,mul_assoc]

private theorem sandwich_expand (f g p : A⟦X⟧) :
    (1+X*g)*p*(1+X*f)=p+X*(g*p)+X*(p*f)+X^2*(g*p*f) := by
  have hp := (PowerSeries.commute_X p).eq
  have hgp := (PowerSeries.commute_X (g*p)).eq
  calc
    _ = p+X*(g*p)+(p*X)*f+X*((g*p)*X)*f := by noncomm_ring
    _ = _ := by rw [hp,hgp]; noncomm_ring

theorem seriesState_middle_power (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) (ha : φ a≠0) (hb : φ b≠0) (k : ℕ) :
    seriesState φ ((1+centeredResolvent φ b hb)*(middleTerm φ a b ha hb)^k*
      (1+centeredResolvent φ a ha))=(if k=0 then 1 else 0) := by
  let f := centeredShift φ a ha
  let g := centeredShift φ b hb
  let d : ℂ⟦X⟧ := X*(1+X)
  let p := (f*g)^k
  have hpow : (middleTerm φ a b ha hb)^k=scalarSeries A (d^k)*p := by
    change (scalarSeries A d*f*g)^k=_
    rw [mul_assoc,(scalarSeries_commute d (f*g)).mul_pow,← map_pow]
  have hXa : centeredResolvent φ a ha=X*f := (X_mul_centeredShift φ a ha).symm
  have hXb : centeredResolvent φ b hb=X*g := (X_mul_centeredShift φ b hb).symm
  obtain ⟨hP,hGP,hPF,hGPF⟩ := seriesState_alternating_powers φ hφ S hF i j hij f g
    (centeredShift_coeff_mem φ hφ haS ha) (centeredShift_coeff_mem φ hφ hbS hb)
    (centeredShift_expect_zero φ hφ a ha) (centeredShift_expect_zero φ hφ b hb) k
  rw [hpow,hXa,hXb,← mul_assoc (1+X*g) (scalarSeries A (d^k)) p,
    ← (scalarSeries_commute (d^k) (1+X*g)).eq,mul_assoc,mul_assoc,
    seriesState_scalar_mul,← mul_assoc (1+X*g) p (1+X*f),sandwich_expand,map_add,map_add,map_add,
    seriesState_X_mul,seriesState_X_mul,seriesState_X_sq_mul,hGP,hPF,hGPF,hP]
  by_cases h : k=0
  · subst k; simp
  · simp [h]

theorem seriesState_middle_sandwich (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) (ha : φ a≠0) (hb : φ b≠0) :
    seriesState φ ((1+centeredResolvent φ b hb)*geomInv (middleTerm φ a b ha hb)*
      (1+centeredResolvent φ a ha))=1 := by
  let P := 1+centeredResolvent φ b hb
  let Q := 1+centeredResolvent φ a ha
  let m := middleTerm φ a b ha hb
  change seriesState φ (P*geomInv m*Q)=1
  ext n
  rw [seriesState_coeff,geomInv_trunc m (middleTerm_const φ a b ha hb) (n+1)]
  have hsplit : P*((∑ k∈range (n+1),m^k)+m^(n+1)*geomInv m)*Q=
      P*(∑ k∈range (n+1),m^k)*Q+P*(m^(n+1)*geomInv m)*Q := by noncomm_ring
  rw [hsplit,map_add,map_add]
  have horder : (n:ℕ∞)<(P*(m^(n+1)*geomInv m)*Q).order := by
    have h₁ := PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n+1) (middleTerm_const φ a b ha hb)
    have h₂ : (n+1:ℕ)≤(m^(n+1)*geomInv m).order :=
      h₁.trans ((le_add_of_nonneg_right bot_le).trans (PowerSeries.le_order_mul _ _))
    have h₃ : (n+1:ℕ)≤(P*(m^(n+1)*geomInv m)).order :=
      h₂.trans ((le_add_of_nonneg_left bot_le).trans (PowerSeries.le_order_mul _ _))
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
      (h₃.trans ((le_add_of_nonneg_right bot_le).trans (PowerSeries.le_order_mul _ _)))
  rw [PowerSeries.coeff_of_lt_order _ horder,map_zero,add_zero]
  have hsum : P*(∑ k∈range (n+1),m^k)*Q=∑ k∈range (n+1),P*m^k*Q := by
    rw [mul_sum,sum_mul]
  rw [hsum,map_sum,map_sum]
  simp_rw [← seriesState_coeff,show ∀ k : ℕ,seriesState φ (P*m^k*Q)=if k=0 then 1 else 0
    from fun k=>seriesState_middle_power φ hφ S hF i j hij a b haS hbS ha hb k]
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

theorem seriesState_product_candidate (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) (ha : φ a≠0) (hb : φ b≠0) :
    seriesState φ (formalResolvent (a*b) (productInverseCandidate φ a b ha hb))=1+X := by
  rw [product_resolvent_inverse φ hφ a b ha hb,mul_assoc,mul_assoc,seriesState_scalar_mul]
  rw [← mul_assoc (1+centeredResolvent φ b hb) (geomInv (middleTerm φ a b ha hb)) (1+centeredResolvent φ a ha),
    seriesState_middle_sandwich φ hφ S hF i j hij a b haS hbS ha hb,mul_one]

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*}

theorem free_mean_product (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) :
    φ (a*b)=φ a*φ b := by
  let a₀ := a-algebraMap ℂ A (φ a)
  let b₀ := b-algebraMap ℂ A (φ b)
  have expect_scalar (c : ℂ) : φ (algebraMap ℂ A c)=c := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,hφ,smul_eq_mul,mul_one]
  have hza : φ a₀=0 := by simp [a₀,expect_scalar]
  have hzb : φ b₀=0 := by simp [b₀,expect_scalar]
  have haS₀ : a₀∈S i := (S i).sub_mem haS ((S i).algebraMap_mem _)
  have hbS₀ : b₀∈S j := (S j).sub_mem hbS ((S j).algebraMap_mem _)
  have h0 : φ (a₀*b₀)=0 := by
    simpa using hF [(i,a₀),(j,b₀)] (by simp) (by simp [hij])
      (by intro p hp; rcases List.mem_cons.mp hp with rfl|hp
          · exact haS₀
          · rw [List.mem_singleton] at hp; subst p; exact hbS₀)
      (by intro p hp; rcases List.mem_cons.mp hp with rfl|hp
          · exact hza
          · rw [List.mem_singleton] at hp; subst p; exact hzb)
  have he : a₀*b₀=a*b-(φ b) • a-(φ a) • b+algebraMap ℂ A (φ a*φ b) := by
    dsimp [a₀,b₀]
    rw [sub_mul,mul_sub,mul_sub,← Algebra.smul_def,← (Algebra.commutes (φ b) a),
      ← Algebra.smul_def,← map_mul]
    abel
  rw [he,map_add,map_sub,map_sub,map_smul,map_smul,expect_scalar,smul_eq_mul,smul_eq_mul] at h0
  linear_combination h0

theorem momentInverse_product (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) (ha : φ a≠0) (hb : φ b≠0) :
    let hab : φ (a*b)≠0 := by rw [free_mean_product φ hφ S hF i j hij a b haS hbS]; exact mul_ne_zero ha hb
    momentInverse φ (a*b) hab=productInverseCandidate φ a b ha hb := by
  dsimp
  let z := productInverseCandidate φ a b ha hb
  have hz := candidate_const φ a b ha hb
  have hE := seriesState_product_candidate φ hφ S hF i j hij a b haS hbS ha hb
  rw [seriesState_resolvent φ (a*b) _ hz] at hE
  have he : powerMoments φ (a*b)=1+momentSeries φ (a*b) := by unfold momentSeries; abel
  rw [he,PowerSeries.subst_add (PowerSeries.HasSubst.of_constantCoeff_zero' hz),
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hz),map_one,
    PowerSeries.coe_substAlgHom] at hE
  have hcomp : (momentSeries φ (a*b)).subst z=X := by
    exact add_left_cancel hE
  have hab : φ (a*b)≠0 := by rw [free_mean_product φ hφ S hF i j hij a b haS hbS]; exact mul_ne_zero ha hb
  change (momentSeries φ (a*b)).substInvOfIsUnit
      (by rw [momentSeries_linear]; exact isUnit_iff_ne_zero.mpr hab)=z
  symm
  apply PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X
      (hP:=momentSeries_const φ hφ (a*b))
  · exact PowerSeries.HasSubst.of_constantCoeff_zero' hz
  · exact hcomp

/-- The standard Voiculescu S-transform: (1+X) times the quotient of the
composition inverse of the positive-order moment series by X. -/
def sTransform (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) : ℂ⟦X⟧ :=
  (1+X)*seriesShift (momentInverse φ a ha)

theorem sTransform_mul (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : ι→Subalgebra ℂ A) (hF : FreelyIndependent φ S) (i j : ι) (hij : i≠j)
    (a b : A) (haS : a∈S i) (hbS : b∈S j) (ha : φ a≠0) (hb : φ b≠0) :
    let hab : φ (a*b)≠0 := by rw [free_mean_product φ hφ S hF i j hij a b haS hbS]; exact mul_ne_zero ha hb
    sTransform φ (a*b) hab=sTransform φ a ha*sTransform φ b hb := by
  dsimp only [sTransform]
  rw [momentInverse_product φ hφ S hF i j hij a b haS hbS ha hb]
  have he : seriesShift (productInverseCandidate φ a b ha hb)=
      (1+X)*seriesShift (momentInverse φ a ha)*seriesShift (momentInverse φ b hb) := by
    apply PowerSeries.X_mul_cancel
    rw [X_mul_shift _ (candidate_const φ a b ha hb)]
    unfold productInverseCandidate
    ring
  rw [he]
  ring

end TruthMines.Core.Probability.FreeProbability.STransform

namespace TruthMines.Core.Probability.FreeProbability.STransform
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem sTransform_X_mul (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (ha : φ a≠0) :
    X*sTransform φ a ha=(1+X)*momentInverse φ a ha := by
  rw [sTransform,← mul_assoc,mul_comm X (1+X),mul_assoc,
    X_mul_shift _ (momentInverse_const φ hφ a ha)]

theorem sTransform_const (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) :
    (sTransform φ a ha).constantCoeff=(φ a)⁻¹ := by
  rw [sTransform,map_mul,map_add,map_one,PowerSeries.constantCoeff_X,add_zero,one_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,seriesShift,PowerSeries.coeff_mk]
  change PowerSeries.coeff 1 (momentInverse φ a ha)=_
  rw [momentInverse,PowerSeries.coeff_one_substInvOfIsUnit]
  simp [momentSeries_linear]

theorem sTransform_isUnit (φ : A→ₗ[ℂ] ℂ) (a : A) (ha : φ a≠0) :
    IsUnit (sTransform φ a ha) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [sTransform_const]
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero ha)

end TruthMines.Core.Probability.FreeProbability.STransform
