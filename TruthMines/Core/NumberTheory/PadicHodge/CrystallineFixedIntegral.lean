module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineFrobeniusSurjectivity
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The fixed integral crystalline periods

The Frobenius-fixed elements of the genuine integral crystalline ring are
exactly the image of the p-adic integers. The proof uses reduction of the
cyclotomic divided-power expansion and successive p-adic digits.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal Finset Filter IsLocalRing Polynomial
open TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

/-- Over a nontrivial local ring of characteristic p, the fixed elements of
Frobenius are the prime field, even if the ring has nilpotents. -/
theorem exists_natCast_eq_of_pow_eq_local {S : Type*} [CommRing S] [IsLocalRing S]
    [CharP S p] (x : S) (hx : x^p=x) : ∃ n : ℕ, n<p ∧ (n : S)=x := by
  classical
  let η := ZMod.castHom (dvd_refl p) S
  let f := (X ^ p - X : (ZMod p)[X])
  have hm : f.Monic := by
    apply (monic_X_pow p).sub_of_left
    rw [degree_X_pow,degree_X]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hroot : f.roots = (Finset.univ : Finset (ZMod p)).val := by
    convert FiniteField.roots_X_pow_card_sub_X (ZMod p)
    simp [ZMod.card]
  have hprod := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic hm
  rw [hroot] at hprod
  have hh := congrArg (Polynomial.eval₂RingHom η x) hprod
  change eval₂ η x _ = eval₂ η x _ at hh
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_multiset_prod,Multiset.map_map,Function.comp_def,eval₂_C] at hh
  change x^p-x = ∏ c : ZMod p, (x-η c) at hh
  have hzero : ∏ c : ZMod p, (x-η c) = 0 := by rw [← hh,hx,sub_self]
  have hu (T : Finset (ZMod p)) (hT : ∀ c∈T, IsUnit (x-η c)) :
      IsUnit (∏ c ∈ T, (x-η c)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [prod_insert ha]
      exact (hT a (mem_insert_self _ _)).mul (ih fun c hc => hT c (mem_insert_of_mem hc))
  have hbad : ∃ c : ZMod p, ¬ IsUnit (x-η c) := by
    by_contra! h
    exact not_isUnit_zero (hzero ▸ hu univ fun c _ => h c)
  obtain ⟨c,hc⟩ := hbad
  have hU : IsUnit (∏ d ∈ (univ : Finset (ZMod p)).erase c, (x-η d)) := by
    apply hu
    intro d hd
    have hd' : d≠c := ne_of_mem_erase hd
    have h₁ : IsUnit (η (c-d)) := (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hd'.symm)).map η
    rw [map_sub,show η c-η d=(x-η d)+ -(x-η c) by ring] at h₁
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h₁ with h | h
    · exact h
    · exact (hc (by simpa using h.neg)).elim
  rw [← Finset.mul_prod_erase univ _ (mem_univ c)] at hzero
  have hxc : x-η c=0 := (hU.mul_left_eq_zero.mp hzero)
  refine ⟨c.val,ZMod.val_lt c,?_⟩
  have hcast : η c = (c.val : S) := by
    rw [← map_natCast η,ZMod.natCast_zmod_val]
  exact hcast.symm.trans (sub_eq_zero.mp hxc).symm

variable (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "O" => integers C
local notation "Q" => O ⧸ span {(p : O)}
local notation "R" => PreTilt O p
local notation "W" => WittVector p R
local notation "A" => ACris p C
local notation "ι" => wittToACris p C
local notation "φ" => WittVector.frobeniusEquiv p R
local notation "Φ" => frobeniusACris p C
local notation "θ" => thetaACris p C
local notation "δ" => dividedPowersACris p C
local notation "red" => Ideal.Quotient.mk (span {(p : O)})

variable (eps : PreTilt (integers C) p) (heps : IsTateGenerator eps)
local notation "ω" => cyclotomicOmega eps
local notation "z" => normalizedCyclotomicPi p C eps heps
local notation "γz" => normalizedCyclotomicDivPow p C eps heps

include heps

private theorem exists_fixed_digit (x : A) (hx : Φ x=x) :
    ∃ n : ℕ, n<p ∧ ∃ y : A, x = (n : A)+(p : A)*y ∧ Φ y=y := by
  obtain ⟨a,ha,hs⟩ := exists_crystalline_cyclotomic_expansion p C eps heps x
  have hz := normalizedCyclotomicPi_mem_ker p C eps heps
  have hθn (n : ℕ) (hn : n≠0) : θ (γz n)=0 := RingHom.mem_ker.mp
    ((δ).dpow_mem hn hz)
  have hθ0 : θ x = θ (ι (a 0)) := by
    have hsθ := hs.map θ ((span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))
    apply hsθ.unique
    have heq : (fun n => θ (ι (a n)*γz n)) = Pi.single 0 (θ (ι (a 0))) := by
      funext n
      by_cases hn : n=0
      · subst n; simp [normalizedCyclotomicDivPow,DividedPowers.dpow_zero δ hz]
      · simp [hθn n hn,hn]
    rw [heq]
    simpa using (hasAdicSum_of_forall_eq_zero (I := span {(p : O)})
      (b := Pi.single 0 (θ (ι (a 0)))) (n := 1) (fun k hk => by simp [Pi.single_eq_of_ne (show k≠0 by omega)]))
  obtain ⟨u,hu,hθu⟩ := exists_frobeniusCyclotomic_factor p C eps heps
  have hsΦ := hs.map Φ ((span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))
  have hmod := hsΦ.sub_sum_range_mem (m := 1) (n := 1) (fun k hk => by
    rw [map_mul,frobenius_normalizedCyclotomicDivPow p C eps heps u hu,pow_one,mem_span_singleton]
    have hp := (Fact.out : p.Prime).one_lt
    have he : 1≤(p-1)*k := Nat.mul_pos (by omega) (by omega)
    simpa only [pow_one,mul_assoc] using (((pow_dvd_pow (p : A) he).mul_right ((ι u+z)^((p-1)*k))).mul_right (γz k)).mul_left (Φ (ι (a k))))
  simp only [sum_range_one,normalizedCyclotomicDivPow,DividedPowers.dpow_zero δ hz,mul_one,
    hx,pow_one] at hmod
  have hθmod : θ x-θ (Φ (ι (a 0))) ∈ span {(p : O)} := by
    obtain ⟨w,hw⟩ := mem_span_singleton.mp hmod
    have h := congrArg θ hw
    rw [map_sub,map_mul,map_natCast] at h
    exact mem_span_singleton.mpr ⟨_,h⟩
  have hr : red (θ x) = red (θ (Φ (ι (a 0)))) := Ideal.Quotient.eq.mpr hθmod
  have he₀ : red (θ x) = PreTilt.coeff 0 ((a 0).coeff 0) := by
    rw [hθ0,thetaACris_wittToACris,WittVector.mk_fontaineTheta]
  have he₁ : red (θ (Φ (ι (a 0)))) = (PreTilt.coeff 0 ((a 0).coeff 0))^p := by
    rw [frobeniusACris_wittToACris,thetaACris_wittToACris,WittVector.mk_fontaineTheta,
      WittVector.coeff_frobenius_charP,map_pow]
  have hfix : (red (θ x))^p = red (θ x) := by
    calc
      _ = (PreTilt.coeff 0 ((a 0).coeff 0))^p := by rw [he₀]
      _ = _ := he₁.symm.trans hr.symm
  have : IsLocalRing Q := IsLocalRing.of_surjective' red Ideal.Quotient.mk_surjective
  obtain ⟨n,hn,hcn⟩ := exists_natCast_eq_of_pow_eq_local p (red (θ x)) hfix
  have hmem : θ (ι (a 0))-(n : O) ∈ span {(p : O)} := by
    rw [← hθ0,← Ideal.Quotient.eq,map_natCast,hcn]
  obtain ⟨w,hw⟩ := mem_span_singleton.mp hmem
  obtain ⟨v,hv⟩ := fontaineTheta_integers_surjective p C w
  have hW : a 0-(n : W)-(p : W)*v ∈ RingHom.ker (WittVector.fontaineTheta O p) := by
    rw [RingHom.mem_ker,map_sub,map_sub,map_mul,map_natCast,map_natCast,hv,
      ← thetaACris_wittToACris,hw,sub_self]
  rw [ker_fontaineTheta_eq_span_cyclotomicOmega heps,mem_span_singleton] at hW
  obtain ⟨e,he⟩ := hW
  have hEq : a 0 = (n : W)+(p : W)*v+ω*e := by rw [← he]; ring
  have hphi := congrArg ((Φ).comp ι) hEq
  simp only [RingHom.comp_apply,map_add,map_mul,map_natCast,hu] at hphi
  have hphi' : Φ (ι (a 0))-(n : A) ∈ span {(p : A)} := by
    rw [hphi,mem_span_singleton]
    refine ⟨Φ (ι v)+(ι u+z)*Φ (ι e),?_⟩
    ring
  have hxp : x-(n : A) ∈ span {(p : A)} := by
    have heq : x-(n : A) = (x-Φ (ι (a 0)))+(Φ (ι (a 0))-(n : A)) := by ring
    rw [heq]
    exact add_mem hmod hphi'
  obtain ⟨y,hy⟩ := mem_span_singleton.mp hxp
  have hxy : x = (n : A)+(p : A)*y := by rw [← hy]; ring
  refine ⟨n,hn,y,hxy,?_⟩
  have h := congrArg Φ hxy
  rw [hx,map_add,map_mul,map_natCast,map_natCast,hxy] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (add_left_cancel h)).symm

omit heps

/-- The canonical embedding of the p-adic integers in the integral
crystalline period ring. -/
noncomputable def padicIntToACris : ℤ_[p] →+* A := (ι).comp (padicIntToWitt p R)

theorem frobenius_padicIntToACris (z₀ : ℤ_[p]) :
    Φ (padicIntToACris p C z₀) = padicIntToACris p C z₀ := by
  have h := padicInt_ringHom_ext ((Φ).comp (padicIntToACris p C)) (padicIntToACris p C)
  exact RingHom.congr_fun h z₀

include heps

/-- The fixed elements of the integral crystalline ring are precisely the
native image of the p-adic integers. -/
theorem frobeniusACris_fixed_iff (x : A) : Φ x=x ↔ ∃ a : ℤ_[p], x=padicIntToACris p C a := by
  constructor
  · intro hx
    choose! n hn g hg hgf using fun b (hb : Φ b=b) => exists_fixed_digit p C eps heps b hb
    have hfix (k : ℕ) : Φ (g^[k] x)=g^[k] x := by
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact hgf _ ih
    let t (k : ℕ) : ℤ_[p] := (p : ℤ_[p])^k * (n (g^[k] x) : ℤ_[p])
    have hnull : IsAdicNull (span {(p : ℤ_[p])}) t :=
      IsAdicNull.of_forall_mem_pow fun k => mem_span_singleton_pow.mpr (dvd_mul_right _ _)
    have : IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] := by
      rw [← PadicInt.maximalIdeal_eq_span_p]
      infer_instance
    obtain ⟨a,ha⟩ := hnull.exists_hasAdicSum
    refine ⟨a,?_⟩
    have hs (k : ℕ) : x = (∑ i ∈ range k, (p : A)^i*(n (g^[i] x) : A))+(p : A)^k*g^[k] x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,Function.iterate_succ_apply',pow_succ]
        calc
          x = _ := ih
          _ = _ := by nth_rw 1 [hg _ (hfix k)]; ring
    have hmap := ha.map (padicIntToACris p C) ((span_singleton_le_iff_mem _).mpr (by
      rw [Ideal.mem_comap,map_natCast]; exact mem_span_singleton_self _))
    refine HasAdicSum.unique (b := fun k => padicIntToACris p C (t k)) ?_ hmap
    intro m
    filter_upwards [eventually_ge_atTop m] with k hk
    simp only [t,map_mul,map_pow,map_natCast]
    nth_rw 1 [hs k]
    rw [add_sub_cancel_left,mem_span_singleton_pow]
    exact (pow_dvd_pow _ hk).mul_right _
  · rintro ⟨a,rfl⟩
    exact frobenius_padicIntToACris p C a

end TruthMines.Core.NumberTheory.PadicHodge
