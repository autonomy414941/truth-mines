/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinCosineApproximation
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.LocalMinimumSecond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Explicit finite harmonic strip extension. The positive derivative
bound follows from the ordinary local second derivative test and the
reflections at the polar axes. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison

private theorem Dsum {ι:Type*}{s:Finset ι}{F:ι→OrbitPlane→ℝ}
    (hF:∀ k∈s,ContDiff ℝ ∞ (F k))(i:OrbitSlot)(p:OrbitPlane):
    orbD i (fun q=>∑ k∈s,F k q) p=∑ k∈s,orbD i (F k) p:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orbD]
  | @insert a s ha IH =>
    have hA:=hF a (Finset.mem_insert_self ..)
    have hs:∀k∈s,ContDiff ℝ ∞ (F k):=fun k hk=>hF k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [orbD_add hA (ContDiff.sum hs),IH hs]

private theorem orbD_fst {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(p:OrbitPlane):
    orbD 0 (f ∘ Prod.fst) p=deriv f p.1 ∧ orbD 1 (f ∘ Prod.fst) p=0:=by
  have d:=((hf.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  unfold orbD
  rw [d.fderiv]
  simp [planarBasis]
private theorem orbD_snd {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(p:OrbitPlane):
    orbD 0 (f ∘ Prod.snd) p=0 ∧ orbD 1 (f ∘ Prod.snd) p=deriv f p.2:=by
  have d:=((hf.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  unfold orbD
  rw [d.fderiv]
  simp [planarBasis]

/-- Hyperbolic-sine basis on the right side, and reflected on the left. -/
def stripFactor (μ:ℝ)(n:ℕ)(e b x:ℝ):ℝ:=
  sinh (μ*n*(e*x+b))/sinh (μ*n*π)
def stripTerm (μ:ℝ)(n:ℕ)(e b c:ℝ)(p:OrbitPlane):ℝ:=
  (c*stripFactor μ n e b p.1)*(sin (n*p.2)/n)
def stripRate (μ:ℝ)(n:ℕ)(e b c:ℝ)(p:OrbitPlane):ℝ:=
  (c*stripFactor μ n e b p.1)*cos (n*p.2)

theorem factor_smooth (μ:ℝ)(n:ℕ)(e b:ℝ):ContDiff ℝ ∞ (stripFactor μ n e b):=by
  unfold stripFactor
  exact (contDiff_sinh.comp ((contDiff_const.mul ((contDiff_const.mul contDiff_id).add
    contDiff_const)))).div_const _
theorem factor_first (μ:ℝ)(n:ℕ)(e b x:ℝ):
    HasDerivAt (stripFactor μ n e b)
      (μ*n*e*cosh (μ*n*(e*x+b))/sinh (μ*n*π)) x:=by
  have D:=(((((hasDerivAt_id x).const_mul e).add_const b).const_mul (μ*n)).sinh).div_const
    (sinh (μ*n*π))
  change HasDerivAt (fun x:ℝ=>sinh (μ*n*(e*x+b))/sinh (μ*n*π)) _ x
  simpa [id_eq,mul_comm,mul_assoc,mul_left_comm] using D
theorem factor_second (μ:ℝ)(n:ℕ)(e b x:ℝ):
    deriv (deriv (stripFactor μ n e b)) x=(μ*n*e)^2*stripFactor μ n e b x:=by
  have E:deriv (stripFactor μ n e b)=fun x=>μ*n*e*cosh (μ*n*(e*x+b))/sinh (μ*n*π):=
    funext fun x=>(factor_first μ n e b x).deriv
  rw [E]
  have D:=(((((hasDerivAt_id x).const_mul e).add_const b).const_mul (μ*n)).cosh).const_mul (μ*n*e)
  have DD:HasDerivAt (fun x=>μ*n*e*cosh (μ*n*(e*x+b))/sinh (μ*n*π))
      ((μ*n*e)^2*stripFactor μ n e b x) x:=by
    unfold stripFactor
    convert D.div_const (sinh (μ*n*π)) using 1
    · funext t
      rfl
    · simp only [id_eq,mul_one]
      ring
  exact DD.deriv

private theorem sinMode_D (n:ℕ)(y:ℝ):
    HasDerivAt (fun t:ℝ=>sin (n*t)) (n*cos (n*y)) y:=by
  simpa [id_eq,mul_comm] using ((hasDerivAt_id y).const_mul (n:ℝ)).sin
private theorem cosMode_D (n:ℕ)(y:ℝ):
    HasDerivAt (fun t:ℝ=>cos (n*t)) (-n*sin (n*y)) y:=by
  simpa [id_eq,mul_comm] using ((hasDerivAt_id y).const_mul (n:ℝ)).cos

theorem term_smooth (μ:ℝ)(n:ℕ)(e b c:ℝ):ContDiff ℝ ∞ (stripTerm μ n e b c):=by
  unfold stripTerm
  exact (contDiff_const.mul ((factor_smooth μ n e b).comp contDiff_fst)).mul
    ((contDiff_sin.comp (contDiff_const.mul contDiff_snd)).div_const _)
theorem rate_smooth (μ:ℝ)(n:ℕ)(e b c:ℝ):ContDiff ℝ ∞ (stripRate μ n e b c):=by
  unfold stripRate
  exact (contDiff_const.mul ((factor_smooth μ n e b).comp contDiff_fst)).mul
    (contDiff_cos.comp (contDiff_const.mul contDiff_snd))

private theorem sep_D {A B:ℝ→ℝ}(hA:ContDiff ℝ ∞ A)(hB:ContDiff ℝ ∞ B)(p:OrbitPlane):
    orbD 0 (fun q=>A q.1*B q.2) p=deriv A p.1*B p.2 ∧
    orbD 1 (fun q=>A q.1*B q.2) p=A p.1*deriv B p.2:=by
  change orbD 0 (fun q=>(A ∘ Prod.fst) q*(B ∘ Prod.snd) q) p=_ ∧ _
  rw [orbD_mul (hA.comp contDiff_fst) (hB.comp contDiff_snd),
    (orbD_fst hA p).1,(orbD_snd hB p).1,mul_zero,add_zero]
  refine ⟨rfl,?_⟩
  change orbD 1 (fun q=>(A ∘ Prod.fst) q*(B ∘ Prod.snd) q) p=_
  rw [orbD_mul (hA.comp contDiff_fst) (hB.comp contDiff_snd),
    (orbD_fst hA p).2,(orbD_snd hB p).2,zero_mul,zero_add]
  rfl
private theorem sep_second {A B:ℝ→ℝ}(hA:ContDiff ℝ ∞ A)(hB:ContDiff ℝ ∞ B)(p:OrbitPlane):
    orbD 0 (orbD 0 (fun q=>A q.1*B q.2)) p=deriv (deriv A) p.1*B p.2 ∧
    orbD 1 (orbD 1 (fun q=>A q.1*B q.2)) p=A p.1*deriv (deriv B) p.2:=by
  have E0:orbD 0 (fun q=>A q.1*B q.2)=fun q=>deriv A q.1*B q.2:=
    funext fun q=>(sep_D hA hB q).1
  have E1:orbD 1 (fun q=>A q.1*B q.2)=fun q=>A q.1*deriv B q.2:=
    funext fun q=>(sep_D hA hB q).2
  rw [E0,E1]
  exact ⟨(sep_D (ContDiff.deriv' (n:=∞) (by simpa using hA : ContDiff ℝ (∞+1) A)) hB p).1,(sep_D hA (ContDiff.deriv' (n:=∞) (by simpa using hB : ContDiff ℝ (∞+1) B)) p).2⟩

theorem term_rate (μ:ℝ){n:ℕ}(hn:n≠0)(e b c:ℝ)(p:OrbitPlane):
    orbD 1 (stripTerm μ n e b c) p=stripRate μ n e b c p:=by
  let A:=fun x:ℝ=>c*stripFactor μ n e b x
  let B:=fun y:ℝ=>sin (n*y)/n
  have As:ContDiff ℝ ∞ A:=contDiff_const.mul (factor_smooth μ n e b)
  have Bs:ContDiff ℝ ∞ B:=(contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  have D:deriv B p.2=cos (n*p.2):=by
    rw [((sinMode_D n p.2).div_const (n:ℝ)).deriv]
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn]
  change orbD 1 (fun q=>A q.1*B q.2) p=_
  rw [(sep_D As Bs p).2,D]
  rfl

private theorem factors_second (μ:ℝ)(n:ℕ)(e b c x:ℝ):
    deriv (deriv (fun t=>c*stripFactor μ n e b t)) x=
      (μ*n*e)^2*(c*stripFactor μ n e b x):=by
  have E:deriv (fun t=>c*stripFactor μ n e b t)=fun t=>c*
      (μ*n*e*cosh (μ*n*(e*t+b))/sinh (μ*n*π)):=funext fun t=>
      ((factor_first μ n e b t).const_mul c).deriv
  rw [E]
  have D:=(((((hasDerivAt_id x).const_mul e).add_const b).const_mul (μ*n)).cosh).const_mul (μ*n*e)
  have DD:HasDerivAt (fun t=>c*(μ*n*e*cosh (μ*n*(e*t+b))/sinh (μ*n*π)))
      ((μ*n*e)^2*(c*stripFactor μ n e b x)) x:=by
    unfold stripFactor
    convert (D.div_const (sinh (μ*n*π))).const_mul c using 1
    · funext t
      rfl
    · simp only [id_eq,mul_one]
      ring
  exact DD.deriv

theorem term_harmonic {μ:ℝ}(hμ:μ≠0)(n:ℕ)(e b c:ℝ)(he:e^2=1)(p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (stripTerm μ n e b c)) p+
      orbD 1 (orbD 1 (stripTerm μ n e b c)) p=0:=by
  let A:=fun x:ℝ=>c*stripFactor μ n e b x
  let B:=fun y:ℝ=>sin (n*y)/n
  have As:ContDiff ℝ ∞ A:=contDiff_const.mul (factor_smooth μ n e b)
  have Bs:ContDiff ℝ ∞ B:=(contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  have E:deriv B=fun y=>n*cos (n*y)/n:=funext fun y=>((sinMode_D n y).div_const _).deriv
  have E2:deriv (deriv B) p.2=-(n:ℝ)^2*B p.2:=by
    rw [E,(((cosMode_D n p.2).const_mul (n:ℝ)).div_const _).deriv]
    unfold B
    ring
  have h:=sep_second As Bs p
  change μ⁻¹^2*orbD 0 (orbD 0 (fun q=>A q.1*B q.2)) p+
      orbD 1 (orbD 1 (fun q=>A q.1*B q.2)) p=0
  rw [h.1,h.2,factors_second,E2]
  have Q:μ⁻¹^2*(μ*n*e)^2=(n:ℝ)^2:=by
    rw [mul_pow,mul_pow,he,mul_one]
    field_simp [hμ]
  change μ⁻¹^2*((μ*n*e)^2*A p.1*B p.2)+A p.1*(-(n:ℝ)^2*B p.2)=0
  calc
    _=(μ⁻¹^2*(μ*n*e)^2-(n:ℝ)^2)*A p.1*B p.2:=by ring
    _=0:=by rw [Q,sub_self,zero_mul,zero_mul]

theorem rate_harmonic {μ:ℝ}(hμ:μ≠0)(n:ℕ)(e b c:ℝ)(he:e^2=1)(p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (stripRate μ n e b c)) p+
      orbD 1 (orbD 1 (stripRate μ n e b c)) p=0:=by
  let A:=fun x:ℝ=>c*stripFactor μ n e b x
  let B:=fun y:ℝ=>cos (n*y)
  have As:ContDiff ℝ ∞ A:=contDiff_const.mul (factor_smooth μ n e b)
  have Bs:ContDiff ℝ ∞ B:=contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have E:deriv B=fun y=>-n*sin (n*y):=funext fun y=>(cosMode_D n y).deriv
  have E2:deriv (deriv B) p.2=-(n:ℝ)^2*B p.2:=by
    rw [E,((sinMode_D n p.2).const_mul (-(n:ℝ))).deriv]
    unfold B
    ring
  have h:=sep_second As Bs p
  change μ⁻¹^2*orbD 0 (orbD 0 (fun q=>A q.1*B q.2)) p+
      orbD 1 (orbD 1 (fun q=>A q.1*B q.2)) p=0
  rw [h.1,h.2,factors_second,E2]
  have Q:μ⁻¹^2*(μ*n*e)^2=(n:ℝ)^2:=by
    rw [mul_pow,mul_pow,he,mul_one]
    field_simp [hμ]
  change μ⁻¹^2*((μ*n*e)^2*A p.1*B p.2)+A p.1*(-(n:ℝ)^2*B p.2)=0
  calc
    _=(μ⁻¹^2*(μ*n*e)^2-(n:ℝ)^2)*A p.1*B p.2:=by ring
    _=0:=by rw [Q,sub_self,zero_mul,zero_mul]

def stripAngle (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane):ℝ :=
  p.2+∑ n∈(Finset.range N).erase 0,stripTerm μ n (-1) π (c n) p+
      ∑ n∈(Finset.range M).erase 0,stripTerm μ n 1 0 (d n) p
def stripDerivative (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane):ℝ :=
  1+∑ n∈(Finset.range N).erase 0,stripRate μ n (-1) π (c n) p+
      ∑ n∈(Finset.range M).erase 0,stripRate μ n 1 0 (d n) p

theorem angle_smooth (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ):ContDiff ℝ ∞ (stripAngle μ N M c d):=
  (contDiff_snd.add (ContDiff.sum (fun n _=>term_smooth μ n (-1) π (c n)))).add
    (ContDiff.sum (fun n _=>term_smooth μ n 1 0 (d n)))
theorem stripDerivative_smooth (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ):ContDiff ℝ ∞ (stripDerivative μ N M c d):=
  (contDiff_const.add (ContDiff.sum (fun n _=>rate_smooth μ n (-1) π (c n)))).add
    (ContDiff.sum (fun n _=>rate_smooth μ n 1 0 (d n)))
theorem angle_derivative (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane):
    orbD 1 (stripAngle μ N M c d) p=stripDerivative μ N M c d p:=by
  unfold stripAngle stripDerivative
  rw [orbD_add (contDiff_snd.add (ContDiff.sum (fun n _=>term_smooth μ n (-1) π (c n))))
    (ContDiff.sum (fun n _=>term_smooth μ n 1 0 (d n))),
    orbD_add contDiff_snd (ContDiff.sum (fun n _=>term_smooth μ n (-1) π (c n))),
    Dsum (fun n _=>term_smooth μ n (-1) π (c n)),Dsum (fun n _=>term_smooth μ n 1 0 (d n))]
  have E:orbD 1 Prod.snd p=1:=by
    simpa using (orbD_snd (f:=id) contDiff_id p).2
  rw [E]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro n hn
    exact term_rate μ (Finset.mem_erase.mp hn).1 _ _ _ _
  · apply Finset.sum_congr rfl
    intro n hn
    exact term_rate μ (Finset.mem_erase.mp hn).1 _ _ _ _

theorem angle_axes (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(x:ℝ):
    stripAngle μ N M c d (x,0)=0 ∧ stripAngle μ N M c d (x,π)=π:=by
  simp [stripAngle,stripTerm,sin_nat_mul_pi]

theorem derivative_horizons {μ:ℝ}(hμ:0<μ)(N M:ℕ)(c d:ℕ→ℝ)(y:ℝ):
    stripDerivative μ N M c d (0,y)=normalizedCosPoly N c y ∧
    stripDerivative μ N M c d (π,y)=normalizedCosPoly M d y:=by
  have H(n:ℕ)(hn:n≠0):sinh (μ*n*π)≠0:=
    (sinh_pos_iff.mpr (mul_pos (mul_pos hμ (by exact_mod_cast Nat.pos_of_ne_zero hn)) pi_pos)).ne'
  have a(n:ℕ)(hn:n∈(Finset.range N).erase 0):
      stripRate μ n (-1) π (c n) (0,y)=c n*cos (n*y):=by
    simp [stripRate,stripFactor,div_self (H n (Finset.mem_erase.mp hn).1)]
  have b(n:ℕ)(hn:n∈(Finset.range M).erase 0):
      stripRate μ n 1 0 (d n) (0,y)=0:=by simp [stripRate,stripFactor]
  have c'(n:ℕ)(hn:n∈(Finset.range N).erase 0):
      stripRate μ n (-1) π (c n) (π,y)=0:=by simp [stripRate,stripFactor]
  have d'(n:ℕ)(hn:n∈(Finset.range M).erase 0):
      stripRate μ n 1 0 (d n) (π,y)=d n*cos (n*y):=by
    simp [stripRate,stripFactor,div_self (H n (Finset.mem_erase.mp hn).1)]
  unfold stripDerivative normalizedCosPoly
  constructor
  · rw [Finset.sum_congr rfl a,Finset.sum_congr rfl b,Finset.sum_const_zero,add_zero]
  · rw [Finset.sum_congr rfl c',Finset.sum_congr rfl d',Finset.sum_const_zero,add_zero]

theorem derivative_reflected (μ:ℝ)(N M:ℕ)(c d:ℕ→ℝ)(x y:ℝ):
    stripDerivative μ N M c d (x,-y)=stripDerivative μ N M c d (x,y) ∧
    stripDerivative μ N M c d (x,2*π-y)=stripDerivative μ N M c d (x,y):=by
  constructor
  · simp [stripDerivative,stripRate,mul_neg,cos_neg]
  · have E(n:ℕ):cos ((n:ℝ)*(2*π-y))=cos (n*y):=by
      rw [show (n:ℝ)*(2*π-y)=n*(2*π)-n*y by ring,cos_nat_mul_two_pi_sub]
    simp [stripDerivative,stripRate,E]

private theorem lap_add (μ:ℝ){f g:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
      (p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (fun q=>f q+g q)) p+orbD 1 (orbD 1 (fun q=>f q+g q)) p=
    (μ⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p)+
    (μ⁻¹^2*orbD 0 (orbD 0 g) p+orbD 1 (orbD 1 g) p):=by
  have E(i:OrbitSlot):orbD i (fun q=>f q+g q)=fun q=>orbD i f q+orbD i g q:=
    funext fun q=>orbD_add hf hg q i
  rw [E 0,E 1,orbD_add (orbD_smooth hf 0) (orbD_smooth hg 0),
    orbD_add (orbD_smooth hf 1) (orbD_smooth hg 1)]
  ring

private theorem lap_sum {ι:Type*}{s:Finset ι}(μ:ℝ){F:ι→OrbitPlane→ℝ}
      (hF:∀n∈s,ContDiff ℝ ∞ (F n))(p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (fun q=>∑ n∈s,F n q)) p+
    orbD 1 (orbD 1 (fun q=>∑ n∈s,F n q)) p=
    ∑ n∈s,(μ⁻¹^2*orbD 0 (orbD 0 (F n)) p+orbD 1 (orbD 1 (F n)) p):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have E(i:OrbitSlot):orbD i (fun _ : OrbitPlane=>(0:ℝ))=fun _=>0:=by funext q;simp [orbD]
    rw [E 0,E 1]
    simp [orbD]
  | @insert a s ha IH =>
    have hA:=hF a (Finset.mem_insert_self ..)
    have hs:∀k∈s,ContDiff ℝ ∞ (F k):=fun k hk=>hF k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [lap_add μ hA (ContDiff.sum hs),IH hs]

theorem angle_harmonic {μ:ℝ}(hμ:μ≠0)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (stripAngle μ N M c d)) p+
    orbD 1 (orbD 1 (stripAngle μ N M c d)) p=0:=by
  unfold stripAngle
  rw [lap_add μ (contDiff_snd.add (ContDiff.sum (fun n _=>term_smooth μ n (-1) π (c n))))
    (ContDiff.sum (fun n _=>term_smooth μ n 1 0 (d n))),
    lap_add μ contDiff_snd (ContDiff.sum (fun n _=>term_smooth μ n (-1) π (c n))),
    lap_sum μ (fun n _=>term_smooth μ n (-1) π (c n)),lap_sum μ (fun n _=>term_smooth μ n 1 0 (d n))]
  have E0:orbD 0 Prod.snd = fun _=>0:=by funext q;simpa using (orbD_snd (f:=id) contDiff_id q).1
  have E1:orbD 1 Prod.snd = fun _=>1:=by funext q;simpa using (orbD_snd (f:=id) contDiff_id q).2
  simp only [E0,E1,show orbD 0 (fun _ : OrbitPlane => (0:ℝ)) p=0 by simp [orbD],
    show orbD 1 (fun _ : OrbitPlane => (1:ℝ)) p=0 by simp [orbD],mul_zero,
    term_harmonic hμ _ (-1) π _ (by norm_num),term_harmonic hμ _ 1 0 _ (by norm_num),Finset.sum_const_zero,add_zero]

theorem derivative_harmonic {μ:ℝ}(hμ:μ≠0)(N M:ℕ)(c d:ℕ→ℝ)(p:OrbitPlane):
    μ⁻¹^2*orbD 0 (orbD 0 (stripDerivative μ N M c d)) p+
    orbD 1 (orbD 1 (stripDerivative μ N M c d)) p=0:=by
  unfold stripDerivative
  rw [lap_add μ (contDiff_const.add (ContDiff.sum (fun n _=>rate_smooth μ n (-1) π (c n))))
    (ContDiff.sum (fun n _=>rate_smooth μ n 1 0 (d n))),
    lap_add μ contDiff_const (ContDiff.sum (fun n _=>rate_smooth μ n (-1) π (c n))),
    lap_sum μ (fun n _=>rate_smooth μ n (-1) π (c n)),lap_sum μ (fun n _=>rate_smooth μ n 1 0 (d n))]
  have E(i:OrbitSlot):orbD i (fun _ : OrbitPlane=>(1:ℝ))=fun _=>0:=by funext q;simp [orbD]
  simp only [E,show orbD 0 (fun _ : OrbitPlane=>(0:ℝ)) p=0 by simp [orbD],
    show orbD 1 (fun _ : OrbitPlane=>(0:ℝ)) p=0 by simp [orbD],mul_zero,
    rate_harmonic hμ _ (-1) π _ (by norm_num),rate_harmonic hμ _ 1 0 _ (by norm_num),
    Finset.sum_const_zero,add_zero]


open TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

private theorem sliceX_second_nonnegative {F:OrbitPlane→ℝ}
    (hF:ContDiff ℝ ∞ F)(x y:ℝ)(h:IsLocalMin (fun t=>F (x+t,y)) 0):
    0≤orbD 0 (orbD 0 F) (x,y) := by
  have D:deriv (fun t=>F (x+t,y))=fun t=>orbD 0 F (x+t,y):=by
    funext t
    have H:=(sliceX_hasDeriv hF (x+t) y).comp t ((hasDerivAt_id t).const_add x)
    simpa [Function.comp_def] using H.deriv
  have h2:HasDerivAt (deriv (fun t=>F (x+t,y))) (orbD 0 (orbD 0 F) (x,y)) 0:=by
    rw [D]
    have H:=(sliceX_hasDeriv (orbD_smooth hF 0) x y).comp_of_eq 0
      ((hasDerivAt_id (0:ℝ)).const_add x) (by simp)
    simpa [Function.comp_def] using H
  exact localMinimum_second_nonneg h (Eventually.of_forall fun t=>
    ((hF.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).differentiable (by simp) t)) h2
private theorem sliceY_second_nonnegative {F:OrbitPlane→ℝ}
    (hF:ContDiff ℝ ∞ F)(x y:ℝ)(h:IsLocalMin (fun t=>F (x,y+t)) 0):
    0≤orbD 1 (orbD 1 F) (x,y) := by
  have D:deriv (fun t=>F (x,y+t))=fun t=>orbD 1 F (x,y+t):=by
    funext t
    have H:=(sliceY_hasDeriv hF x (y+t)).comp t ((hasDerivAt_id t).const_add y)
    simpa [Function.comp_def] using H.deriv
  have h2:HasDerivAt (deriv (fun t=>F (x,y+t))) (orbD 1 (orbD 1 F) (x,y)) 0:=by
    rw [D]
    have H:=(sliceY_hasDeriv (orbD_smooth hF 1) x y).comp_of_eq 0
      ((hasDerivAt_id (0:ℝ)).const_add y) (by simp)
    simpa [Function.comp_def] using H
  exact localMinimum_second_nonneg h (Eventually.of_forall fun t=>
    ((hF.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))).differentiable (by simp) t)) h2

/-- Weak minimum principle on the doubled strip. Reflecting the
latitude coordinate allows minima on either polar axis to be tested
by the same ordinary local second derivative test. -/
theorem harmonic_minimum {μ:ℝ}(hμ:μ≠0){F:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ F)
    (harm:∀ p,μ⁻¹^2*orbD 0 (orbD 0 F) p+orbD 1 (orbD 1 F) p=0)
    (refl:∀ x y,F (x,-y)=F (x,y)∧F (x,2*π-y)=F (x,y))
    (m:ℝ)(ends:∀ y∈Icc 0 π,m≤F (0,y)∧m≤F (π,y))
    (p:OrbitPlane)(hp:p∈closedOrbitRect2):m≤F p:=by
  by_contra! h
  let ε:ℝ:=(m-F p)/(2*π^2)
  have ep:0<ε:=div_pos (sub_pos.mpr h) (by positivity)
  let G:OrbitPlane→ℝ:=fun q=>F q-ε*q.1^2
  have gs:ContDiff ℝ ∞ G:=hf.sub (contDiff_const.mul (contDiff_fst.pow 2))
  obtain ⟨q,hq,hmin⟩:=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (show (closedOrbitRect2).Nonempty from ⟨p,hp⟩)
      gs.continuous.continuousOn
  have H:G q≤G p:=hmin hp
  have gp:G p≤F p:=sub_le_self _ (mul_nonneg ep.le (sq_nonneg _))
  have E:ε*π^2=(m-F p)/2:=by unfold ε;field_simp [pi_ne_zero]
  have Q:F p<m-ε*π^2:=by rw [E];linarith
  have qx:q.1∈Ioo 0 π:=by
    constructor
    · rcases eq_or_lt_of_le hq.1.1 with a|a
      · exfalso
        have eq:q=(0,q.2):=Prod.ext a.symm rfl
        have z:= (ends q.2 hq.2).1
        rw [eq] at H
        change F (0,q.2)-ε*(0:ℝ)^2≤G p at H
        nlinarith
      · exact a
    · rcases eq_or_lt_of_le hq.1.2 with a|a
      · exfalso
        have eq:q=(π,q.2):=Prod.ext a rfl
        have z:=(ends q.2 hq.2).2
        rw [eq] at H
        change F (π,q.2)-ε*π^2≤G p at H
        linarith
      · exact a
  have hx:IsLocalMin (fun t=>G (q.1+t,q.2)) 0:=by
    have c:Continuous (fun t:ℝ=>q.1+t):=continuous_const.add continuous_id
    have ev:∀ᶠ t:ℝ in 𝓝 0,q.1+t∈Ioo 0 π:=
      c.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using qx))
    filter_upwards [ev] with t ht
    have b:G q≤G (q.1+t,q.2):=hmin (show (q.1+t,q.2)∈closedOrbitRect2 from
      ⟨Ioo_subset_Icc_self ht,hq.2⟩)
    simpa only [add_zero,Prod.mk.eta] using b
  have hy:IsLocalMin (fun t=>G (q.1,q.2+t)) 0:=Eventually.of_forall fun t=>by
    obtain ⟨z,hz,hzE⟩:=reflected_fold (f:=fun s=>F (q.1,s))
      (fun y=>(refl q.1 y).1) (fun y=>(refl q.1 y).2) (q.2+t)
    have ee:G (q.1,z)=G (q.1,q.2+t):=by unfold G;rw [hzE]
    have b:G q≤G (q.1,z):=hmin (show (q.1,z)∈closedOrbitRect2 from ⟨hq.1,hz⟩)
    rw [ee] at b
    simpa only [add_zero,Prod.mk.eta] using b
  have nx:=sliceX_second_nonnegative gs q.1 q.2 hx
  have ny:=sliceY_second_nonnegative gs q.1 q.2 hy
  have P:0≤μ⁻¹^2*orbD 0 (orbD 0 G) q+orbD 1 (orbD 1 G) q:=
    add_nonneg (mul_nonneg (sq_nonneg _) nx) ny
  let A:ℝ→ℝ:=fun x=> -ε*x^2
  have As:ContDiff ℝ ∞ A:=contDiff_const.mul (contDiff_id.pow 2)
  have D0:orbD 0 (A ∘ Prod.fst)=fun p=>deriv A p.1:=funext (fun p=>(orbD_fst As p).1)
  have D1:orbD 1 (A ∘ Prod.fst)=fun _=>0:=funext (fun p=>(orbD_fst As p).2)
  have A':deriv A=fun x=>-2*ε*x:=by
    funext x
    have H:=((hasDerivAt_id x).pow 2).const_mul (-ε)
    change deriv (fun t=> -ε*t^2) x=_
    have D:HasDerivAt (fun t=> -ε*t^2) (-2*ε*x) x:=by
      simpa [Pi.pow_apply,id_eq,mul_comm,mul_assoc,mul_left_comm] using H
    exact D.deriv
  have A'':deriv (deriv A) q.1= -2*ε:=by
    rw [A']
    have D:HasDerivAt (fun x=>-2*ε*x) (-2*ε) q.1:=by simpa using (hasDerivAt_id q.1).const_mul (-2*ε)
    exact D.deriv
  have J:μ⁻¹^2*orbD 0 (orbD 0 G) q+orbD 1 (orbD 1 G) q= -2*ε*μ⁻¹^2:=by
    have I:G = fun p=>F p+(A ∘ Prod.fst) p:=by funext p;unfold G A; simp only [Function.comp_apply];ring
    rw [I,lap_add μ hf (As.comp contDiff_fst),harm q,D0,D1,
      show orbD 0 (fun p=>deriv A p.1) q=deriv (deriv A) q.1 from (orbD_fst (ContDiff.deriv' (n:=∞) (by simpa using As : ContDiff ℝ (∞+1) A)) q).1,
      A'']
    simp [orbD]
    ring
  rw [J] at P
  have neg: -2*ε*μ⁻¹^2<0:=mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (inv_ne_zero hμ))
  linarith

theorem derivative_lower_bound {μ:ℝ}(hμ:0<μ)(N M:ℕ)(c d:ℕ→ℝ)(m:ℝ)
    (b:∀ y∈Icc 0 π,m≤normalizedCosPoly N c y∧m≤normalizedCosPoly M d y)
    (p:OrbitPlane)(hp:p∈closedOrbitRect2):m≤stripDerivative μ N M c d p:=by
  apply harmonic_minimum hμ.ne' (stripDerivative_smooth μ N M c d)
    (derivative_harmonic hμ.ne' N M c d) (derivative_reflected μ N M c d) m _ p hp
  intro y hy
  rw [(derivative_horizons hμ N M c d y).1,(derivative_horizons hμ N M c d y).2]
  exact b y hy

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison
