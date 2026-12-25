module

public import TruthMines.Core.NumberTheory.PadicHodge.SemistableLogarithm
public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineRepresentation
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Transcendence of Fontaine's semistable period

In the native de Rham period field of `ℂ_p`, the logarithm of the Teichmüller
lift of a compatible system of roots of `p` is transcendental over the fraction
field of the native crystalline period ring. The fractional obstruction is
proved in `SemistableLogarithm`; here the actual Galois action turns algebraicity
into fractional membership (Fontaine–Ouyang, Proposition 6.11).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "O" => integers ℂ_[p]
local notation "W♭" => WittVector p (PreTilt O p)
local notation "B⁺" => BDeRhamPlus O p
local notation "B" => BDeRham O p
local notation "ι" => wittToBDeRhamPlus O p
local notation "iDR" => algebraMap B⁺ B
local notation "𝔪" => maximalIdeal B⁺
local notation "β" => crystallineBeta p ℂ_[p]
local notation "L⁺" => semistableLog p ℂ_[p]
local notation "L" => iDR L⁺
local notation "A" => BCris p ℂ_[p]

/-- The fraction field of the actual crystalline period ring inside `B_dR`. -/
noncomputable def crystallineFractionField : Subfield B := Subfield.closure (A : Set B)

local notation "F" => crystallineFractionField p

theorem bCris_mem_crystallineFractionField {x : B} (hx : x ∈ A) : x ∈ F :=
  Subfield.subset_closure hx

theorem algebraMap_padic_mem_crystallineFractionField (a : ℚ_[p]) :
    algebraMap ℚ_[p] B a ∈ F :=
  bCris_mem_crystallineFractionField p (algebraMap_padic_mem_bCris (p := p) a)

private noncomputable def boundedFractionField : Subfield B :=
  Subfield.closure ((boundedPeriodRing p ℂ_[p]).map iDR : Set B)

private theorem bCris_le_boundedFractionField : (A : Set B) ⊆ boundedFractionField p := by
  intro x hx
  obtain ⟨n,y,hy,hxy⟩ := hx
  have ht : iDR (tCris p ℂ_[p]) ∈ boundedFractionField p :=
    Subfield.subset_closure ⟨_, aCris_le_boundedPeriodRing p ℂ_[p] (tCris p ℂ_[p]).2, rfl⟩
  have hy' : iDR y ∈ boundedFractionField p :=
    Subfield.subset_closure ⟨_, aCris_le_boundedPeriodRing p ℂ_[p] hy, rfl⟩
  have ht0 := pow_ne_zero n (algebraMap_tCris_ne_zero p ℂ_[p])
  have he : iDR y / (iDR (tCris p ℂ_[p]))^n = x := (div_eq_iff ht0).mpr (by rw [mul_comm]; exact hxy.symm)
  rw [← he]
  exact div_mem hy' (pow_mem ht _)

/-- The actual semistable logarithm does not lie in the crystalline fraction field. -/
theorem semistableLog_not_mem_crystallineFractionField : L ∉ F := by
  intro hL
  have hF : F ≤ boundedFractionField p := Subfield.closure_le.mpr (bCris_le_boundedFractionField p)
  have h := Subfield.mem_closure_iff.mp (hF hL)
  rw [Subring.closure_eq] at h
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,he⟩ := h
  have hL0 : L⁺ ≠ 0 := by
    intro he
    have h := semistableLog_mul_not_mem p ℂ_[p] (x := 1) (one_mem _) one_ne_zero
    rw [he, mul_zero] at h
    exact h (zero_mem _)
  have hv0 : iDR v ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    exact hL0 ((IsFractionRing.injective B⁺ B) (by simpa using he.symm))
  have hv' : v ≠ 0 := fun hz ↦ hv0 (by rw [hz, map_zero])
  have he' : v * L⁺ = u := (IsFractionRing.injective B⁺ B) (by
    rw [map_mul, mul_comm]
    exact ((div_eq_iff hv0).mp he).symm)
  exact semistableLog_mul_not_mem p ℂ_[p] hv hv' (by rw [he']; exact hu)

private theorem smul_mem_crystallineFractionField (g : GQp p) {x : B} (hx : x ∈ F) :
    g • x ∈ F := by
  let γ : B →+* B := MulSemiringAction.toRingHom (GQp p) B g
  have h : F ≤ Subfield.comap γ F := Subfield.closure_le.mpr fun y hy ↦
    bCris_mem_crystallineFractionField p (IsInvariantSubring.smul_mem g hy)
  exact h hx

private noncomputable def crystallineFractionMap (g : GQp p) : F →+* F :=
  ((MulSemiringAction.toRingHom (GQp p) B g).comp (Subfield.subtype F)).codRestrict F
    fun x ↦ smul_mem_crystallineFractionField p g x.2

private theorem normalizedTeich_pFlat :
    1+β = algebraMap ℚ_[p] B⁺ ((p : ℚ_[p])⁻¹) * ι (teichmuller p (pFlat p ℂ_[p])) := by
  have h : (p : B⁺) * algebraMap ℚ_[p] B⁺ ((p : ℚ_[p])⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] B⁺), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), map_one]
  rw [crystallineBeta, xi, map_sub, map_natCast, mul_sub, mul_comm _ (p : B⁺), h]
  ring

/-- The actual logarithm with a specified compatible root system, using
`log(p) = 0` for the normalization. -/
noncomputable def semistableLogOf (ϖ : PreTilt O p) : B⁺ :=
  adicLog 𝔪 (algebraMap ℚ_[p] B⁺ ((p : ℚ_[p])⁻¹) * ι (teichmuller p ϖ))

theorem semistableLogOf_pFlat : semistableLogOf p (pFlat p ℂ_[p]) = L⁺ := by
  rw [semistableLogOf, ← normalizedTeich_pFlat, semistableLog]

/-- Changing the compatible roots of `p` translates the logarithm by
a crystalline cyclotomic period. -/
theorem exists_semistableLogOf_eq {ϖ : PreTilt O p} (hϖ : ϖ.untilt = p) :
    ∃ ε : PreTilt O p, ε.untilt = 1 ∧ semistableLogOf p ϖ = L⁺ + periodLog ε := by
  have hdvd : pFlat p ℂ_[p] ∣ ϖ := by
    rw [dvd_iff_untilt_dvd, untilt_pFlat, hϖ]
  obtain ⟨ε,hε⟩ := hdvd
  have hε1 : ε.untilt = 1 := by
    have h := congrArg PreTilt.untilt hε
    rw [hϖ, map_mul, untilt_pFlat] at h
    exact mul_left_cancel₀ (p_int_ne_zero p ℂ_[p]) (by simpa using h.symm)
  refine ⟨ε,hε1,?_⟩
  have hβ : (1+β : B⁺)-1 ∈ 𝔪 := by simpa using crystallineBeta_mem_maximalIdeal p ℂ_[p]
  rw [semistableLogOf, hε, map_mul, map_mul, ← mul_assoc, ← normalizedTeich_pFlat,
    adicLog_mul 𝔪 hβ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε1)]
  rfl

/-- Galois translates the true logarithm by the crystalline logarithm of the quotient
of the two compatible root systems. -/
theorem exists_smul_semistableLog_eq (g : GQp p) :
    ∃ ε : PreTilt O p, ε.untilt = 1 ∧ g • L⁺ = L⁺ + periodLog ε := by
  let f : O →+* O := MulSemiringAction.toRingHom (GQp p) O g
  have hϖ : (tiltMap p f (pFlat p ℂ_[p])).untilt = p := by
    rw [untilt_tiltMap, untilt_pFlat, map_natCast]
  obtain ⟨ε,hε1,he⟩ := exists_semistableLogOf_eq p hϖ
  refine ⟨ε,hε1,?_⟩
  have hf : 𝔪 ≤ Ideal.comap (bDeRhamPlusMap p f) 𝔪 := by
    intro x hx
    rw [mem_comap, mem_maximalIdeal_bDeRhamPlus_iff]
    change thetaDeRham O p ℂ_[p] (g • x) = 0
    rw [thetaDeRham_smul_cp, mem_maximalIdeal_bDeRhamPlus_iff.mp hx, smul_zero]
  have hβ : (1+β : B⁺)-1 ∈ 𝔪 := by simpa using crystallineBeta_mem_maximalIdeal p ℂ_[p]
  change bDeRhamPlusMap p f (adicLog 𝔪 (1+β)) = _
  rw [map_adicLog 𝔪 _ hf hβ, normalizedTeich_pFlat, map_mul,
    bDeRhamPlusMap_algebraMap, bDeRhamPlusMap_wittToBDeRhamPlus, wittMap_teichmuller]
  exact he

/-- The translation of the semistable period is an actual element of `B_cris`. -/
noncomputable def semistableShift (g : GQp p) : A :=
  ⟨g • L - L, by
    obtain ⟨ε,hε,he⟩ := exists_smul_semistableLog_eq p g
    rw [smul_algebraMap_bDeRham, he, map_add, add_sub_cancel_left]
    exact algebraMap_mem_bCris (periodLog_mem_aCris hε)⟩

theorem smul_semistableLog (g : GQp p) : g • L = L + (semistableShift p g : B) := by
  change _ = L + (g • L - L)
  ring

theorem frobeniusBCris_semistableShift (g : GQp p) :
    frobeniusBCris p ℂ_[p] (semistableShift p g) = p * semistableShift p g := by
  obtain ⟨ε,hε,he⟩ := exists_smul_semistableLog_eq p g
  let u : ACris p ℂ_[p] := ⟨periodLog ε, periodLog_mem_aCris hε⟩
  have hs : semistableShift p g = algebraMap (ACris p ℂ_[p]) A u := by
    apply Subtype.ext
    change g • L - L = iDR (periodLog ε)
    rw [smul_algebraMap_bDeRham, he, map_add, add_sub_cancel_left]
  rw [hs, frobeniusBCris_algebraMap, frobeniusACris_periodLog hε, map_mul, map_natCast]

private theorem monic_coeff_taylor_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {P : R[X]} (hP : P.Monic) (hd : 0 < P.natDegree) (c : R) :
    (P.comp (X + C c)).coeff (P.natDegree-1) =
      P.coeff (P.natDegree-1) + (P.natDegree : R)*c := by
  rw [← taylor_apply, taylor_coeff]
  have h : hasseDeriv (P.natDegree-1) P =
      C (P.coeff (P.natDegree-1)) + C (P.natDegree : R)*X := by
    ext n
    rw [hasseDeriv_coeff, coeff_add, coeff_C_mul, coeff_X]
    rcases n with _ | n
    · simp
    rcases n with _ | n
    · have he : 1+P.natDegree-1 = P.natDegree := by omega
      have hchoose : P.natDegree.choose (P.natDegree-1) = P.natDegree := by
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        rw [hm, Nat.succ_sub_one, Nat.choose_succ_self_right]
      rw [show 1+(P.natDegree-1)=P.natDegree by omega, hchoose,
        coeff_natDegree, hP.leadingCoeff]
      simp
    · have hn : P.natDegree < n+1+1+(P.natDegree-1) := by omega
      rw [coeff_eq_zero_of_natDegree_lt hn, mul_zero]
      simp
  rw [h, eval_add, eval_mul, eval_C, eval_C, eval_X]


private theorem fixed_mem_crystallineFractionField {x : B}
    (hx : ∀ g : GQp p, g • x = x) : x ∈ F := by
  have h := forall_smul_eq_iff_mem_image_algebraicSection (p := p) ⊥ (x := x)
  obtain ⟨a,ha⟩ := h.mp fun g _ ↦ hx g
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp a.2
  have he : algebraMap ℚ_[p] B b = x := by rw [← ha, ← hb, AlgHom.commutes]; rfl
  rw [← he]
  exact algebraMap_padic_mem_crystallineFractionField p b

/-- The actual semistable logarithm is transcendental over the actual crystalline
fraction field (Fontaine–Ouyang, Proposition 6.11). -/
theorem transcendental_semistableLog : Transcendental F L := by
  let : CharZero B := charZero_of_injective_algebraMap (algebraMap ℚ_[p] B).injective
  intro halg
  have hi := halg.isIntegral
  let P := minpoly F L
  have hp : P.Monic := minpoly.monic hi
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hi
  let c := P.coeff (P.natDegree-1)
  have hfixed (g : GQp p) : g • ((c : B) + (P.natDegree : B)*L) =
      (c : B) + (P.natDegree : B)*L := by
    let s : F := ⟨semistableShift p g, bCris_mem_crystallineFractionField p (semistableShift p g).2⟩
    let γ := crystallineFractionMap p g
    let γB := MulSemiringAction.toRingHom (GQp p) B g
    have hcomp : (algebraMap F B).comp γ = γB.comp (algebraMap F B) := rfl
    have hroot : aeval (g • L) (P.map γ) = 0 := by
      have h := map_aeval_eq_aeval_map hcomp P L
      change γB (aeval L P) = _ at h
      rw [show aeval L P = 0 from minpoly.aeval _ _, map_zero] at h
      exact h.symm
    let Q := (P.map γ).comp (X+C s)
    have hQ : Q.Monic := (hp.map _).comp_X_add_C _
    have hdegMap : (P.map γ).natDegree = P.natDegree := hp.natDegree_map _
    have hdeg : Q.natDegree = P.natDegree := by
      change ((P.map γ).comp (X+C s)).natDegree = P.natDegree
      rw [natDegree_comp, natDegree_X_add_C, mul_one, hdegMap]
    have hQroot : aeval L Q = 0 := by
      change aeval L ((P.map γ).comp (X+C s)) = 0
      rw [aeval_comp, map_add, aeval_X, aeval_C]
      change aeval (L + (semistableShift p g : B)) (P.map γ) = 0
      rw [← smul_semistableLog p g]
      exact hroot
    have hQP : Q = P := minpoly.unique_of_degree_le_degree_minpoly _ _ hQ hQroot (by
      rw [degree_eq_natDegree hQ.ne_zero, degree_eq_natDegree hp.ne_zero, hdeg])
    have hc : γ c + (P.natDegree : F)*s = c := by
      have ht := monic_coeff_taylor_sub_one (hp.map γ) (hdegMap.symm ▸ hd) s
      change Q.coeff ((P.map γ).natDegree-1) = _ at ht
      rw [hQP, hdegMap, coeff_map] at ht
      exact ht.symm
    have hcB : g • (c : B) + (P.natDegree : B)*(semistableShift p g : B) = c :=
      congrArg Subtype.val hc
    have hgn : g • (P.natDegree : B) = (P.natDegree : B) := map_natCast γB _
    rw [smul_add, smul_mul', hgn, smul_semistableLog p g]
    calc
      _ = (g • (c : B) + (P.natDegree : B)*(semistableShift p g : B)) + (P.natDegree : B)*L := by ring
      _ = _ := by rw [hcB]
  have hz := fixed_mem_crystallineFractionField p hfixed
  have hdn : (P.natDegree : B) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hL : L ∈ F := by
    have he : (((c : B) + (P.natDegree : B)*L) - c) / (P.natDegree : B) = L := by
      rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hdn]
    rw [← he]
    exact div_mem (sub_mem hz c.2) (natCast_mem _ _)
  exact semistableLog_not_mem_crystallineFractionField p hL

end TruthMines.Core.NumberTheory.PadicHodge
