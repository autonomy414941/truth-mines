module

public import TruthMines.Results.YangMills4DMassGap.HighMomentDiagonal
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleTraceRates
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The high-moment contrast constant

The chord bound for the escort likelihood ratio gives the exact formula
of (4) and (16). At a fixed finite moment the root in the formula is
essential; no uniform linear-in-log-purity estimate is asserted at fixed
moment. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

noncomputable section

private theorem chord_bound {C r x : ℝ} (hC : 0≤C) (hr : 1≤r)
    (hl : -1≤x) (hu : x≤C) :
    |x|^r ≤ ((C-x)+(x+1)*C^r)/(1+C) := by
  let a := (C-x)/(1+C)
  let b := (x+1)/(1+C)
  have hd : 0<1+C := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hu) hd.le
  have hb : 0≤b := div_nonneg (by linarith) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hx : x= -a+b*C := by dsimp [a,b]; field_simp; ring
  have hnorm : |x|≤ a+b*C := by
    nth_rw 1 [hx]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg ha,abs_mul,
      abs_of_nonneg hb,abs_of_nonneg hC])
  have hc := (convexOn_rpow hr).2 (x:=1) (y:=C) (by simp) hC ha hb hab
  calc
    _ ≤ (a+b*C)^r := Real.rpow_le_rpow (abs_nonneg _) hnorm (by linarith)
    _ ≤ a+b*C^r := by simpa [smul_eq_mul] using hc
    _ = _ := by dsimp [a,b]; ring_nf

/-- Exact conjugate exponent for the chosen even moment. -/
def momentConjugate (m : ℕ) : ℝ := (m:ℝ)/((m:ℝ)-1)

def highMomentK (m : ℕ) (α : ℝ) : ℝ :=
  let C := Real.exp (α/2)-1
  let r := momentConjugate m
  ((C+C^r)/(1+C))^(1/r)

theorem highMomentK_formula {m : ℕ} (_hm : 1<m) {α : ℝ} (hα : 0≤α) :
    highMomentK m α =
      let q₀ := 1-Real.exp (-α/2)
      let r := momentConjugate m
      (q₀+q₀^r/(1-q₀)^(r-1))^(1/r) := by
  let C := Real.exp (α/2)-1
  let r := momentConjugate m
  have hC : 0≤C := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hC1 : 0<1+C := by linarith
  have hq : 1-Real.exp (-α/2) = C/(1+C) := by
    rw [show -α/2=-(α/2) by ring,Real.exp_neg]
    dsimp [C]
    field_simp [Real.exp_ne_zero (α/2)]
    ring
  change ((C+C^r)/(1+C))^(1/r) =
    ((1-Real.exp (-α/2))+(1-Real.exp (-α/2))^r/(1-(1-Real.exp (-α/2)))^(r-1))^(1/r)
  rw [hq,show 1-C/(1+C)=(1+C)⁻¹ by field_simp;ring,
    Real.div_rpow hC hC1.le,Real.inv_rpow hC1.le,div_inv_eq_mul]
  have hp : (1+C)^(r-1)=(1+C)^r/(1+C) := by rw [Real.rpow_sub hC1,Real.rpow_one]
  rw [hp]
  congr 1
  field_simp [(Real.rpow_pos_of_pos hC1 r).ne']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

private theorem mass_square_sum {p : ℕ} (hp : 0<p) :
    HasSum (fun i=>T.mass p i^2) (RenyiAngle.purity T p) := by
  unfold RenyiAngle.purity
  refine ((T.powers (2*p) (by omega)).div_const ((T.Z p)^2)).congr_fun fun i=>?_
  rw [ThermalTransfer.mass,div_pow,← pow_mul,Nat.mul_comm]

private theorem doubled_mass {p : ℕ} (hp : 0<p) (i : T.Index) :
    T.mass (2*p) i = T.mass p i^2/RenyiAngle.purity T p := by
  unfold RenyiAngle.purity ThermalTransfer.mass
  rw [div_pow,← pow_mul,Nat.mul_comm p 2]
  field_simp [(T.pos p hp).ne',(T.pos (2*p) (by omega)).ne']

/-- The centered likelihood ratio has an escort moment bounded by the exact
chord expression. This needs no isolated principal eigenvalue. -/
theorem escort_moment {p : ℕ} (hp : 0<p) {r : ℝ} (hr : 1≤r) :
    let s := RenyiAngle.purity T p
    let C := (Real.sqrt s)⁻¹-1
    Summable (fun i=>T.mass p i*|T.mass p i/s-1|^r) ∧
      (∑' i,T.mass p i*|T.mass p i/s-1|^r) ≤ (C+C^r)/(1+C) := by
  let s := RenyiAngle.purity T p
  let C := (Real.sqrt s)⁻¹-1
  let w := fun i=>T.mass p i/s-1
  have hs := RenyiAngle.purity_pos T hp
  have hroot := Real.sqrt_pos.2 hs
  have hC : 0≤C := sub_nonneg.mpr ((one_le_inv₀ hroot).mpr
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using RenyiAngle.purity_le_one T hp⟩))
  have hd : 0<1+C := by linarith
  have hm (i : T.Index) : T.mass p i≤Real.sqrt s := Real.le_sqrt_of_sq_le
    (le_hasSum (mass_square_sum T hp) i (fun j _=>sq_nonneg _))
  have hu (i : T.Index) : w i≤C := by
    have he : Real.sqrt s/s=(Real.sqrt s)⁻¹ := by
      have hs' : 0<s := hs
      field_simp [hs'.ne',hroot.ne']
      nlinarith [Real.sq_sqrt hs'.le]
    unfold w C
    rw [← he]
    exact sub_le_sub_right (div_le_div_of_nonneg_right (hm i) hs.le) _
  have hl (i : T.Index) : -1≤w i := by
    dsimp [w]
    linarith [div_nonneg (T.mass_nonneg hp i) hs.le]
  have hw (i : T.Index) : T.mass p i*w i=T.mass (2*p) i-T.mass p i := by
    rw [doubled_mass T hp]
    dsimp [w,s]; ring
  have hws : HasSum (fun i=>T.mass p i*w i) 0 := by
    simpa only [hw,sub_self] using (T.hasSum_mass (p:=2*p) (by omega)).sub (T.hasSum_mass hp)
  let A := (C+C^r)/(1+C)
  let B := (C^r-1)/(1+C)
  have Hsum : HasSum (fun i=>T.mass p i*A + (T.mass p i*w i)*B) A := by
    simpa only [one_mul,zero_mul,add_zero] using
      ((T.hasSum_mass hp).mul_right A).add (hws.mul_right B)
  have hle (i : T.Index) : T.mass p i*|w i|^r≤
      T.mass p i*A+(T.mass p i*w i)*B := by
    calc
      _ ≤ T.mass p i*((C-w i)+(w i+1)*C^r)/(1+C) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (chord_bound hC hr (hl i) (hu i)) (T.mass_nonneg hp i)
      _ = _ := by dsimp [A,B]; ring_nf
  have hh : Summable fun i=>T.mass p i*|w i|^r :=
    Summable.of_nonneg_of_le (fun i=>mul_nonneg (T.mass_nonneg hp i) (Real.rpow_nonneg (abs_nonneg _) _))
      hle Hsum.summable
  exact ⟨hh,hasSum_le hle hh.hasSum Hsum⟩

private theorem slabDiagonal_hasSum {p w : ℕ} (hp : w<p) (B : H→L[ℂ]H) :
    HasSum (fun i=>T.mass p i*slabDiagonal T w B i) (T.mean p w B).re := by
  refine (Complex.reCLM.hasSum (T.hasSum_mean hp B)).congr_fun fun i=>?_
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,ThermalTransfer.mass,slabDiagonal]
  by_cases hi : T.value i=0
  · simp [hi,zero_pow (by omega : p≠0),zero_pow (Nat.sub_ne_zero_of_lt hp)]
  · rw [show T.value i^p=T.value i^(p-w)*T.value i^w by
          rw [← pow_add,Nat.sub_add_cancel hp.le]]
    field_simp

theorem slabContrast_hasSum {p w : ℕ} (hp : w<p) (B : H→L[ℂ]H) (c : ℝ) :
    HasSum (fun i=>(T.mass p i-T.mass (2*p) i)*(slabDiagonal T w B i-c))
      ((T.mean p w B).re-(T.mean (2*p) w B).re) := by
  have h₁ := (slabDiagonal_hasSum T hp B).sub ((T.hasSum_mass (p:=p) (by omega)).mul_right c)
  have h₂ := (slabDiagonal_hasSum T (p:=2*p) (w:=w) (by omega) B).sub
    ((T.hasSum_mass (p:=2*p) (by omega)).mul_right c)
  have h : HasSum (fun i=>(T.mass p i-T.mass (2*p) i)*(slabDiagonal T w B i-c))
      (((T.mean p w B).re-1*c)-((T.mean (2*p) w B).re-1*c)) :=
    (h₁.sub h₂).congr_fun fun i=>by ring
  convert h using 1; ring

/-- The precise Hölder contrast (16), assuming the genuine insertion moment
and the source's common normalization of the slab mean at both periods.
The factor at fixed finite moment is not replaced by a linear estimate. -/
theorem slabContrast_highMoment {p w m : ℕ} (hp : w<p) (hm : 1<m)
    (B : H→L[ℂ]H) (c R : ℝ) (hR : 0≤R)
    (hs : Summable (fun i=>T.mass p i*|slabDiagonal T w B i-c|^m))
    (hM : (∑' i,T.mass p i*|slabDiagonal T w B i-c|^m)≤R^m) :
    |(T.mean p w B).re-(T.mean (2*p) w B).re| ≤
      R*highMomentK m (RenyiAngle.logPurity T p) := by
  let s := RenyiAngle.purity T p
  let C := (Real.sqrt s)⁻¹-1
  let r := momentConjugate m
  let X := fun i=>slabDiagonal T w B i-c
  let W := fun i=>T.mass p i/s-1
  have hm' : 1<(m:ℝ) := by exact_mod_cast hm
  have hmr : (m:ℝ).HolderConjugate r :=
    (Real.holderConjugate_iff_eq_conjExponent hm').2 rfl
  have hr := hmr.symm.lt
  have hp' : 0<p := by omega
  obtain ⟨hwS,hwM⟩ := escort_moment T hp' hr.le
  have hP (i : T.Index) := T.mass_nonneg hp' i
  let f := fun i=> (T.mass p i)^(1/(m:ℝ))*|X i|
  let g := fun i=> (T.mass p i)^(1/r)*|W i|
  have hf (i : T.Index) : 0≤f i := mul_nonneg (Real.rpow_nonneg (hP i) _) (abs_nonneg _)
  have hg (i : T.Index) : 0≤g i := mul_nonneg (Real.rpow_nonneg (hP i) _) (abs_nonneg _)
  have hfe (i : T.Index) : f i^(m:ℝ)=T.mass p i*|X i|^m := by
    dsimp [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (hP i) _) (abs_nonneg _),
      ← Real.rpow_mul (hP i),show 1/(m:ℝ)*(m:ℝ)=1 by field_simp,
      Real.rpow_one,Real.rpow_natCast]
  have hge (i : T.Index) : g i^r=T.mass p i*|W i|^r := by
    dsimp [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hP i) _) (abs_nonneg _),
      ← Real.rpow_mul (hP i),show 1/r*r=1 by field_simp,Real.rpow_one]
  have hprod (i : T.Index) : f i*g i=|(T.mass p i-T.mass (2*p) i)*X i| := by
    have hsum : 1/(m:ℝ)+1/r=1 := by
      simpa [one_div] using hmr.inv_add_inv_eq_one
    have he : T.mass p i-T.mass (2*p) i= -(T.mass p i*W i) := by
      rw [doubled_mass T hp']; dsimp [W,s]; ring
    dsimp [f,g]
    rw [he,abs_mul,abs_neg,abs_mul,abs_of_nonneg (hP i),
      show (T.mass p i)^(1/(m:ℝ))*|X i| * ((T.mass p i)^(1/r)*|W i|) =
        ((T.mass p i)^(1/(m:ℝ))*(T.mass p i)^(1/r))*|W i| * |X i| by ring,
      ← Real.rpow_add_of_nonneg (hP i) (by positivity : 0≤1/(m:ℝ)) (by positivity : 0≤1/r),
      hsum,Real.rpow_one]
  have hfs : Summable fun i=>f i^(m:ℝ) := by simpa only [hfe] using hs
  have hgs : Summable fun i=>g i^r := by simpa only [hge] using hwS
  obtain ⟨hsum,hholder⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hmr hf hg hfs hgs
  have hnorm : Summable fun i=>|(T.mass p i-T.mass (2*p) i)*X i| := by
    simpa only [hprod] using hsum
  have hK : highMomentK m (RenyiAngle.logPurity T p)=((C+C^r)/(1+C))^(1/r) := by
    unfold highMomentK
    rw [RenyiAngle.logPurity_factor T hp']
  rw [hK]
  have h₁ : (∑' i,f i^(m:ℝ))^(1/(m:ℝ)) ≤ R := by
    rw [show R=(R^m)^(1/(m:ℝ)) by
      rw [← Real.rpow_natCast,← Real.rpow_mul hR,show (m:ℝ)*(1/(m:ℝ))=1 by field_simp,Real.rpow_one]]
    apply Real.rpow_le_rpow (tsum_nonneg fun i=>Real.rpow_nonneg (hf i) _) _ (by positivity)
    simpa only [hfe] using hM
  have h₂ : (∑' i,g i^r)^(1/r)≤((C+C^r)/(1+C))^(1/r) := by
    apply Real.rpow_le_rpow (tsum_nonneg fun i=>Real.rpow_nonneg (hg i) _) _ (by positivity)
    simpa only [hge] using hwM
  calc
    _ = |∑' i,(T.mass p i-T.mass (2*p) i)*X i| :=
      congrArg abs (slabContrast_hasSum T hp B c).tsum_eq.symm
    _ ≤ ∑' i,|(T.mass p i-T.mass (2*p) i)*X i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun i=>(T.mass p i-T.mass (2*p) i)*X i) (by simpa only [Real.norm_eq_abs] using hnorm)
    _ = ∑' i,f i*g i := tsum_congr fun i=>(hprod i).symm
    _ ≤ _ := hholder.trans (mul_le_mul h₁ h₂ (Real.rpow_nonneg
      (tsum_nonneg fun i=>Real.rpow_nonneg (hg i) _) _) hR)

end
end TruthMines.Results.YangMills4DMassGap.HighMoment

