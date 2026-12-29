/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.HermitianEulerLog
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.SatakePowerTraceLower
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.PrimePowerLogCoefficients
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Abscissa bounds for genuine logarithmic Hermitian Euler series -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Filter Topology Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

private theorem norm_powerTrace_le (a : Multiset ℂ) (k : ℕ) {r : ℝ}
    (hr : 0≤r) (ha : ∀ z∈a,‖z‖≤r) :
    ‖powerTrace a k‖≤(a.card:ℝ)*r^k := by
  induction a using Multiset.induction_on with
  | empty => simp [powerTrace]
  | cons z a ih =>
    have hz := ha z (Multiset.mem_cons_self _ _)
    have h := ih (fun w hw=>ha w (Multiset.mem_cons_of_mem hw))
    simp only [powerTrace,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one] at *
    calc ‖z^k+(a.map (·^k)).sum‖≤ ‖z^k‖+‖(a.map (·^k)).sum‖ := norm_add_le _ _
         _≤r^k+(a.card:ℝ)*r^k := add_le_add (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _) h
         _=_ := by ring

private theorem exists_norm_powerTrace_ge_one (a : Multiset ℂ) (hcard : 0<a.card)
    (hd : ‖a.prod‖=1) : ∃ k : ℕ,0<k ∧ k≤a.card ∧ 1≤‖powerTrace a k‖ := by
  let l := a.toList
  let f (i : Fin l.length) := l.get i
  have he : Finset.univ.val.map f=a := by
    rw [Fin.univ_val_map, show List.ofFn f=l from List.ofFn_get l]
    exact Multiset.coe_toList a
  have hc : l.length=a.card := Multiset.length_toList a
  have hp : ‖∏ i,f i‖=1 := by
    change ‖(Finset.univ.val.map f).prod‖=1
    rw [he]
    exact hd
  letI : Nonempty (Fin l.length) := Fin.pos_iff_nonempty.mp (by rw [hc]; exact hcard)
  obtain ⟨k,hk,hkN,hp'⟩ := exists_norm_power_sum_ge_one_of_det_unit f hp
  refine ⟨k,hk,by simpa [hc] using hkN,?_⟩
  rw [←he]
  simpa [powerTrace,Multiset.map_map,Finset.sum,Function.comp_def] using hp'


variable {K : Type*} [Field K] [NumberField K]
variable (F : Finset (FinPlace K))
local notation "V" => {v : FinPlace K//v∉F}
variable (γ : {v : FinPlace K // v ∉ F}→Multiset ℂ)

def hermitianPrimePower (x : PrimePowerIndex F) : ℝ :=
  hermitianLogCoefficient (γ x.1) x.2

private theorem hermitianPrimePower_nonneg (x : PrimePowerIndex F) :
    0≤hermitianPrimePower F γ x := hermitianLogCoefficient_nonneg _ _

private theorem q_pos (v : V) : 0<(v.val.asIdeal.absNorm:ℝ) := by
  exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.val))

private theorem q_two_le (v : V) : (2:ℝ)≤v.val.asIdeal.absNorm := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.val)

private theorem power_term_bound (N : ℕ) (σ r : ℝ) (hr : 2*σ+1<r)
    (hcard : ∀ v,(γ v).card=N)
    (hγ : ∀ v z,z∈γ v→‖z‖≤(v.val.asIdeal.absNorm:ℝ)^σ) (x : PrimePowerIndex F) :
    hermitianPrimePower F γ x/(primePowerNorm F x:ℝ)^r ≤
      (N:ℝ)^2*((x.1.val.asIdeal.absNorm:ℝ)^(-(r-2*σ)))^(x.2+1) := by
  let q : ℝ := x.1.val.asIdeal.absNorm
  let k : ℕ := x.2+1
  have hq := q_pos F x.1
  have hk : (1:ℝ)≤k := by exact_mod_cast Nat.succ_pos x.2
  have htr := norm_powerTrace_le (γ x.1) k (Real.rpow_nonneg hq.le σ) (hγ x.1)
  rw [hcard] at htr
  have htr2 : ‖powerTrace (γ x.1) k‖^2≤((N:ℝ)*((q^σ)^k))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) htr _
  have hp : (primePowerNorm F x:ℝ)=q^k := by simp [primePowerNorm,q,k]
  rw [hp]
  change (‖powerTrace (γ x.1) k‖^2/(k:ℝ))/(q^k)^r≤_
  have hden : 0<(q^k)^r := Real.rpow_pos_of_pos (pow_pos hq _) _
  calc _≤ ((N:ℝ)*((q^σ)^k))^2/(q^k)^r :=
        div_le_div_of_nonneg_right
          ((div_le_self (sq_nonneg _) hk).trans htr2) hden.le
       _=(N:ℝ)^2*(q^(-(r-2*σ)))^k := by
        rw [mul_pow,mul_div_assoc,←Real.rpow_mul_natCast hq.le σ k,
          ←Real.rpow_mul_natCast hq.le (σ*k) 2,←Real.rpow_natCast_mul hq.le k r,
          ←Real.rpow_sub hq,←Real.rpow_mul_natCast hq.le (-(r-2*σ)) k]
        congr 2
        push_cast
        ring

/-- The logarithmic prime-power coefficients give an absolutely
convergent Dirichlet series on the usual conservative half-plane. -/
theorem hermitianPrimePower_summable (N : ℕ) (σ r : ℝ) (hr : 2*σ+1<r)
    (hcard : ∀ v,(γ v).card=N)
    (hγ : ∀ v z,z∈γ v→‖z‖≤(v.val.asIdeal.absNorm:ℝ)^σ) :
    Summable (fun x=>hermitianPrimePower F γ x/(primePowerNorm F x:ℝ)^r) := by
  let δ := r-2*σ
  have hδ : 1<δ := by dsimp [δ]; linarith
  let t (v : V) := (v.val.asIdeal.absNorm:ℝ)^(-δ)
  have ht (v : V) : 0<t v := Real.rpow_pos_of_pos (q_pos F v) _
  have ht₂ (v : V) : t v≤1/2 := by
    have hq : 1≤(v.val.asIdeal.absNorm:ℝ) := (by norm_num : (1:ℝ)≤2).trans (q_two_le F v)
    calc t v ≤ (v.val.asIdeal.absNorm:ℝ)^(-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq (by linarith)
         _≤1/2 := by rw [Real.rpow_neg_one,one_div]; exact (inv_le_inv₀ (q_pos F v) zero_lt_two).mpr (q_two_le F v)
  have hts : Summable t := (FinPlace.summable_absNorm K hδ).comp_injective Subtype.val_injective
  let B (x : V×ℕ) := (N:ℝ)^2*(t x.1)^(x.2+1)
  have hB : Summable B := by
    apply (summable_prod_of_nonneg (f:=B) (fun x=>mul_nonneg (sq_nonneg _) (pow_nonneg (ht x.1).le _))).mpr
    have hterm (v : V) (k : ℕ) : B (v,k) = ((N:ℝ)^2*t v)*(t v)^k := by
      dsimp [B]
      rw [pow_succ']
      ring
    have hrow (v : V) : Summable (fun k=>B (v,k)) := by
      have hgeo := summable_geometric_of_lt_one (ht v).le ((ht₂ v).trans_lt (by norm_num))
      exact (hgeo.mul_left ((N:ℝ)^2*t v)).congr (fun k => (hterm v k).symm)
    refine ⟨hrow,?_⟩
    have hbound : Summable (fun v : V => (2*(N:ℝ)^2)*t v) := hts.mul_left _
    refine Summable.of_nonneg_of_le (fun v=>tsum_nonneg fun k=>
      mul_nonneg (sq_nonneg _) (pow_nonneg (ht v).le _)) ?_ hbound
    intro v
    have he : (∑' k,B (v,k))=(N:ℝ)^2*t v*(1-t v)⁻¹ := by
      simp_rw [hterm,tsum_mul_left,tsum_geometric_of_lt_one (ht v).le
        ((ht₂ v).trans_lt (by norm_num))]
    rw [he]
    have hinv : (1-t v)⁻¹≤2 := by
      apply (inv_le_iff_one_le_mul₀ (by linarith [ht₂ v])).mpr
      linarith [ht₂ v]
    calc _≤(N:ℝ)^2*t v*2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg (sq_nonneg _) (ht v).le)
         _=_ := by ring
  exact Summable.of_nonneg_of_le
    (fun x=>div_nonneg (hermitianPrimePower_nonneg F γ x) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (power_term_bound F γ N σ r hr hcard hγ) hB

/-- At a positive real parameter depending only on the multiset
degree, determinant modulus one forces logarithmic divergence. -/
theorem hermitianPrimePower_not_summable (N : ℕ) (hN : 0<N)
    (hcard : ∀ v,(γ v).card=N) (hdet : ∀ v,‖(γ v).prod‖=1) :
    ¬Summable (fun x=>hermitianPrimePower F γ x/(primePowerNorm F x:ℝ)^(1/(N:ℝ))) := by
  intro h
  have htr (v : V) : ∃ k : ℕ,0<k ∧ k≤N ∧ 1≤‖powerTrace (γ v) k‖ := by
    have := exists_norm_powerTrace_ge_one (γ v) (by rw [hcard]; exact hN) (hdet v)
    rwa [hcard] at this
  choose k hk hkN hkn using htr
  let e (v : V) : PrimePowerIndex F := (v,k v-1)
  have he : Function.Injective e := fun _ _ h=>congrArg Prod.fst h
  have hs := h.comp_injective he
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hle (v : V) : ((v.val.asIdeal.absNorm:ℝ)⁻¹)/(N:ℝ)≤
      hermitianPrimePower F γ (e v)/(primePowerNorm F (e v):ℝ)^(1/(N:ℝ)) := by
    let q : ℝ := v.val.asIdeal.absNorm
    have hq := q_pos F v
    have hk' : (k v-1)+1=k v := by
      have hkpos := hk v
      omega
    have hc : (1:ℝ)/N≤hermitianPrimePower F γ (e v) := by
      change _≤‖powerTrace (γ v) ((k v-1)+1)‖^2/(((k v-1)+1:ℕ):ℝ)
      rw [hk']
      have hk0 : (0:ℝ)<k v := by exact_mod_cast hk v
      apply (le_div_iff₀ hk0).mpr
      calc (1/(N:ℝ))*(k v:ℝ)≤1 := by
            rw [div_mul_eq_mul_div,one_mul]
            exact (div_le_one hN').mpr (by exact_mod_cast hkN v)
           _≤_ := by nlinarith [hkn v]
    have hden : (primePowerNorm F (e v):ℝ)^(1/(N:ℝ))≤q := by
      change (((v.val.asIdeal.absNorm^(k v-1+1):ℕ):ℝ)^(1/(N:ℝ)))≤q
      rw [hk',Nat.cast_pow,←Real.rpow_natCast_mul hq.le]
      have hx : (k v:ℝ)*(1/(N:ℝ))≤1 := by
        rw [←mul_div_assoc,mul_one]
        exact (div_le_one hN').mpr (by exact_mod_cast hkN v)
      simpa [q,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        ((by norm_num : (1:ℝ)≤2).trans (q_two_le F v)) hx
    have hdpos : 0<(primePowerNorm F (e v):ℝ)^(1/(N:ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast primePowerNorm_pos F (e v)) _
    calc _=(1/(N:ℝ))/q := by dsimp [q]; ring
         _≤(1/(N:ℝ))/(primePowerNorm F (e v):ℝ)^(1/(N:ℝ)) :=
           div_le_div_of_nonneg_left (by positivity) hdpos hden
         _≤_ := div_le_div_of_nonneg_right hc hdpos.le
  have hd := Summable.of_nonneg_of_le (fun v=>div_nonneg (inv_nonneg.mpr (q_pos F v).le) hN'.le) hle hs
  have hd' := hd.mul_right (N:ℝ)
  apply not_summable_prime_reciprocal F
  simpa [div_mul_cancel₀ _ hN'.ne'] using hd'

/-- The actual nonnegative log Dirichlet series has a finite and
strictly positive abscissa, without any temperedness assumption. -/
theorem hermitianPrimePower_exists_abscissa (N : ℕ) (hN : 0<N) (σ : ℝ)
    (hcard : ∀ v,(γ v).card=N) (hdet : ∀ v,‖(γ v).prod‖=1)
    (hγ : ∀ v z,z∈γ v→‖z‖≤(v.val.asIdeal.absNorm:ℝ)^σ) :
    ∃ r : ℝ,0<r ∧ r≤2*σ+2 ∧
      LSeries.abscissaOfAbsConv (fun m=>(primePowerCoefficient F (hermitianPrimePower F γ) m:ℂ))=(r:EReal) := by
  let a (m : ℕ) := (primePowerCoefficient F (hermitianPrimePower F γ) m:ℂ)
  have hp : ∀ x,0≤hermitianPrimePower F γ x := hermitianPrimePower_nonneg F γ
  have htop : LSeries.abscissaOfAbsConv a≤((2*σ+2:ℝ):EReal) := by
    apply LSeriesSummable.abscissaOfAbsConv_le (s:=((2*σ+2:ℝ):ℂ))
    apply (primePower_LSeriesSummable_iff F (hermitianPrimePower F γ) hp (2*σ+2)).mpr
    exact hermitianPrimePower_summable F γ N σ (2*σ+2) (by linarith) hcard hγ
  have hbot : ((1/(N:ℝ):ℝ):EReal)≤LSeries.abscissaOfAbsConv a := by
    by_contra! h
    have hc := LSeriesSummable_of_abscissaOfAbsConv_lt_re (f:=a) (s:=((1/(N:ℝ):ℝ):ℂ)) (by simpa using h)
    exact hermitianPrimePower_not_summable F γ N hN hcard hdet
      ((primePower_LSeriesSummable_iff F (hermitianPrimePower F γ) hp _).mp hc)
  let r := (LSeries.abscissaOfAbsConv a).toReal
  have hr : LSeries.abscissaOfAbsConv a=(r:EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) htop)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hbot)).symm
  rw [hr] at htop hbot
  exact ⟨r,(div_pos one_pos (by exact_mod_cast hN)).trans_le (EReal.coe_le_coe_iff.mp hbot),
    EReal.coe_le_coe_iff.mp htop,hr⟩

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
end
