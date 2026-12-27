module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingAxialDivergence
public import TruthMines.Results.SubextremalKerrHorizonGluing.PathRestriction

/-!
# Local axial correction at a fixed point of the half-turn

A smooth half-turn invariant covector has odd coordinate components.
Its axial evaluation vanishes quadratically at the chart origin.
A radial integral therefore produces a smooth scalar memory whose
weighted rotated gradient has precisely that axial evaluation.
No solution of a global elliptic divergence equation is assumed.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness Parametric

def radialAverage (w : ℝ→ℝ) (f : Pt2→ℝ) (p : Pt2) :=
  ∫ t in (0:ℝ)..1,w t*f (t•p)

lemma radialAverage_smooth {w : ℝ→ℝ} {f : Pt2→ℝ}
    (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialAverage w f) := by
  let F (q : Pt2×ℝ) := w q.2*f (q.2•q.1)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  let Q := paths hF.continuous
  have hQ : ContDiff ℝ ∞ Q := paths_smooth hF
  have h : ContDiff ℝ ∞ (fun r : Path ℝ=>evaluate (F:=ℝ) last (primitive r)) :=
    (evaluate (F:=ℝ) last).contDiff.comp (primitive (Y:=ℝ)).contDiff
  have he : (evaluate (F:=ℝ) last ∘ primitive (Y:=ℝ)) ∘ Q=radialAverage w f := by
    funext p
    change (∫ t in (0:ℝ)..1,Q p (time t))=radialAverage w f p
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change F (p,(time t:ℝ))=w t*f (t•p)
    rw [coe_time ht]
  rw [← he]
  exact h.comp hQ

lemma radialAverage_even {w : ℝ→ℝ} {f : Pt2→ℝ}
    (hf : ∀ p,f (-p)=f p) (p : Pt2) :
    radialAverage w f (-p)=radialAverage w f p := by
  unfold radialAverage
  apply intervalIntegral.integral_congr
  intro t _
  change w t*f (t•(-p))=w t*f (t•p)
  rw [smul_neg,hf]

def radialSolve (f : Pt2→ℝ) := radialAverage id f

lemma radialSolve_smooth {f : Pt2→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialSolve f) := radialAverage_smooth contDiff_id hf

theorem radialSolve_balance {f : Pt2→ℝ} (hf : ContDiff ℝ ∞ f) (p : Pt2) :
    2*radialSolve f p+radial (radialSolve f) p=f p := by
  let F (q : ℝ×ℝ) := q.2*f ((q.2*q.1)•p)
  have hF : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have hS := radialSolve_smooth hf
  have h0 := radial_deriv (hS.differentiable (by simp) p)
  have he : (fun s : ℝ=>radialSolve f (s•p))=fun s=>∫ t in (0:ℝ)..1,F (s,t) := by
    funext s
    unfold radialSolve radialAverage
    simp [F,mul_smul]
  have hd : radial (radialSolve f) p=∫ t in (0:ℝ)..1,t^2*fderiv ℝ f (t•p) p := by
    rw [← h0.deriv,he,deriv,integral_partial (F:=F) (fun t _=>hF.contDiffAt.of_le (by simp)) 1]
    apply intervalIntegral.integral_congr
    intro t ht
    have hs : HasDerivAt (fun s : ℝ=>(t*s)•p) (t•p) 1 := by
      simpa using ((hasDerivAt_id (1:ℝ)).const_mul t).smul_const p
    have hh : HasFDerivAt f (fderiv ℝ f (t•p)) ((t*(1:ℝ))•p) := by
      simpa only [mul_one] using (hf.differentiable (by simp) (t•p)).hasFDerivAt
    have hd := (hh.comp_hasDerivAt (1:ℝ) hs).const_mul t
    have hd' : HasDerivAt (fun s=>F (s,t)) (t^2*fderiv ℝ f (t•p) p) 1 := by
      convert hd using 1
      · rfl
      · rw [(fderiv ℝ f (t•p)).map_smul]
        simp only [smul_eq_mul]
        ring
    exact hd'.deriv
  rw [hd,radialSolve,radialAverage,← intervalIntegral.integral_const_mul]
  have hu : Continuous (fun t : ℝ=>2*(id t*f (t•p))) := by
    have h := hf.continuous
    fun_prop
  have hw : Continuous (fun t : ℝ=>t^2*fderiv ℝ f (t•p) p) := by
    have h := (hf.fderiv_right (m:=0) (by simp)).continuous
    fun_prop
  rw [← intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  have hD (t : ℝ) :
      HasDerivAt (fun s : ℝ=>s^2*f (s•p))
        (2*(id t*f (t•p))+t^2*fderiv ℝ f (t•p) p) t := by
    have h₀ : HasDerivAt (fun s : ℝ=>s•p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    have he := (hf.differentiable (by simp) (t•p)).hasFDerivAt.comp_hasDerivAt t h₀
    convert (hasDerivAt_pow 2 t).fun_mul he using 1 <;> simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t)
    ((hu.add hw).intervalIntegrable _ _)]
  simp

def splitX (f : Pt2→ℝ) := radialAverage (fun _=>1) (pderivX f)
def splitY (f : Pt2→ℝ) := radialAverage (fun _=>1) (pderivY f)

lemma splitX_smooth {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ ∞ (splitX f) :=
  radialAverage_smooth contDiff_const (contDiff_pderivX (n:=⊤) (by simpa [smoothOrder] using hf))

lemma splitY_smooth {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ ∞ (splitY f) :=
  radialAverage_smooth contDiff_const (contDiff_pderivY (n:=⊤) (by simpa [smoothOrder] using hf))

lemma radial_split {f : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) (p : Pt2) :
    f p=f 0+p.1*splitX f p+p.2*splitY f p := by
  have hx : Continuous (fun t : ℝ=>p.1*(1*pderivX f (t•p))) := by
    have h : Continuous (pderivX f) := (contDiff_pderivX (n:=⊤) (by simpa [smoothOrder] using hf)).continuous
    fun_prop
  have hy : Continuous (fun t : ℝ=>p.2*(1*pderivY f (t•p))) := by
    have h : Continuous (pderivY f) := (contDiff_pderivY (n:=⊤) (by simpa [smoothOrder] using hf)).continuous
    fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ=>f (s•p))
      (p.1*(1*pderivX f (t•p))+p.2*(1*pderivY f (t•p))) t := by
    have h₀ : HasDerivAt (fun s : ℝ=>s•p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    have he := (hf.differentiable (by simp [smoothOrder]) (t•p)).hasFDerivAt.comp_hasDerivAt t h₀
    apply he.congr_deriv
    rw [fderiv_pt2_apply,one_mul,one_mul]
  unfold splitX splitY radialAverage
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,add_assoc,
    ← intervalIntegral.integral_add (hx.intervalIntegrable _ _) (hy.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) ((hx.add hy).intervalIntegrable _ _),
    zero_smul,one_smul]
  ring

/-- For odd covector components, the axial evaluation is an explicit
quadratic combination of smooth scalar functions. -/
lemma axial_split {f g : Pt2→ℝ} (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g)
    (hf₀ : f 0=0) (hg₀ : g 0=0) (p : Pt2) :
    -p.2*f p+p.1*g p =
      p.1^2*splitX g p+p.1*p.2*(splitY g p-splitX f p)-p.2^2*splitY f p := by
  rw [radial_split hf p,radial_split hg p,hf₀,hg₀]
  ring


lemma radial_add {f g : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    radial (fun q=>f q+g q) p=radial f p+radial g p :=
  (radial_deriv (hf.fun_add hg)).unique ((radial_deriv hf).fun_add (radial_deriv hg))

lemma radial_mul {f g : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    radial (fun q=>f q*g q) p=radial f p*g p+f p*radial g p := by
  apply (radial_deriv (hf.fun_mul hg)).unique
  simpa only [one_smul] using (radial_deriv hf).fun_mul (radial_deriv hg)

lemma radial_neg {f : Pt2→ℝ} {p : Pt2} (hf : DifferentiableAt ℝ f p) :
    radial (fun q=> -f q) p= -radial f p :=
  (radial_deriv hf.neg).unique (radial_deriv hf).neg

lemma radial_fst (p : Pt2) : radial Prod.fst p=p.1 := by
  apply (radial_deriv differentiableAt_fst).unique
  simpa using (hasDerivAt_id (1:ℝ)).mul_const p.1

lemma radial_snd (p : Pt2) : radial Prod.snd p=p.2 := by
  apply (radial_deriv differentiableAt_snd).unique
  simpa using (hasDerivAt_id (1:ℝ)).mul_const p.2

/-- The scalar radial antiderivative of a quadratic combination
of smooth coefficients. -/
def quadraticPotential (a b c : Pt2→ℝ) (p : Pt2) :=
  p.1^2*radialSolve a p+p.1*p.2*radialSolve b p+p.2^2*radialSolve c p

lemma quadraticPotential_smooth {a b c : Pt2→ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (quadraticPotential a b c) := by
  have h₁ := radialSolve_smooth ha
  have h₂ := radialSolve_smooth hb
  have h₃ := radialSolve_smooth hc
  unfold quadraticPotential
  fun_prop

lemma quadraticPotential_radial {a b c : Pt2→ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (p : Pt2) :
    radial (quadraticPotential a b c) p=p.1^2*a p+p.1*p.2*b p+p.2^2*c p := by
  have h₁ := (radialSolve_smooth ha).differentiable (by simp) p
  have h₂ := (radialSolve_smooth hb).differentiable (by simp) p
  have h₃ := (radialSolve_smooth hc).differentiable (by simp) p
  have hx := (differentiableAt_fst : DifferentiableAt ℝ (Prod.fst : Pt2→ℝ) p)
  have hy := (differentiableAt_snd : DifferentiableAt ℝ (Prod.snd : Pt2→ℝ) p)
  have xx := hx.fun_mul hx
  have xy := hx.fun_mul hy
  have yy := hy.fun_mul hy
  have he : quadraticPotential a b c=(fun q=>q.1*q.1*radialSolve a q+
      q.1*q.2*radialSolve b q+q.2*q.2*radialSolve c q) := by funext; unfold quadraticPotential; ring
  rw [he,radial_add ((xx.fun_mul h₁).fun_add (xy.fun_mul h₂)) (yy.fun_mul h₃),
    radial_add (xx.fun_mul h₁) (xy.fun_mul h₂),
    radial_mul xx h₁,radial_mul xy h₂,radial_mul yy h₃,
    radial_mul hx hx,radial_mul hx hy,radial_mul hy hy,radial_fst,radial_snd]
  linear_combination p.1^2*radialSolve_balance ha p+
    (p.1*p.2)*radialSolve_balance hb p+p.2^2*radialSolve_balance hc p

def localAxialPotential (f g : Pt2→ℝ) :=
  quadraticPotential (fun p=>2*roundAreaWeight2 p*splitX g p)
    (fun p=>2*roundAreaWeight2 p*(splitY g p-splitX f p))
    (fun p=> -(2*roundAreaWeight2 p*splitY f p))

lemma localAxialPotential_smooth {f g : Pt2→ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ ∞ (localAxialPotential f g) := by
  have hq := contDiff_roundAreaWeight2
  have fX := splitX_smooth hf
  have fY := splitY_smooth hf
  have gX := splitX_smooth hg
  have gY := splitY_smooth hg
  unfold localAxialPotential
  apply quadraticPotential_smooth <;> fun_prop

theorem localAxialPotential_radial {f g : Pt2→ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g)
    (hf₀ : f 0=0) (hg₀ : g 0=0) (p : Pt2) :
    radial (localAxialPotential f g) p=2*roundAreaWeight2 p*(-p.2*f p+p.1*g p) := by
  have hq := contDiff_roundAreaWeight2
  have fX := splitX_smooth hf
  have fY := splitY_smooth hf
  have gX := splitX_smooth hg
  have gY := splitY_smooth hg
  unfold localAxialPotential
  rw [quadraticPotential_radial (by fun_prop) (by fun_prop) (by fun_prop),axial_split hf hg hf₀ hg₀]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
