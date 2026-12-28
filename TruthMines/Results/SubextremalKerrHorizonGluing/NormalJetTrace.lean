module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion
public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl

/-!
# Recovering the normal trace from the vacuum constraint
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

/-!
## The transverse null constraint as an algebraic cut condition

The incoming second angular shear is not a freely specifiable
three-component tensor: its trace is fixed by the actual normal
Raychaudhuri constraint. This identity is independent of the
tangential shift and of derivatives along the outgoing generator.
-/

namespace Base

theorem normalRicci {A : Base} {U : Set Vec4} (ho : IsOpen U)
    (hΩ : ∀ z∈U,A.Ω z≠0) (hdet : ∀ z∈U,A.det z≠0)
    (β γ : Vec4→ℝ) {z : Vec4} (hz : z∈U) :
    let g := doubleNullMetric4 A.Ω β γ A.l A.m A.n
    ricci4 g z 0 0 =
      -pderiv4 0 (A.xx 0) z-pderiv4 0 (A.yy 0) z+
      (pderiv4 0 A.q z/A.q z)*(A.xx 0 z+A.yy 0 z)-
      (A.xx 0 z)^2-2*A.xy 0 z*A.yx 0 z-(A.yy 0 z)^2 := by
  let g := doubleNullMetric4 A.Ω β γ A.l A.m A.n
  have hi (p : Vec4) (hp : p∈U) :
      (g p)⁻¹=doubleNullInvMat4 A.Ω β γ A.l A.m A.n p :=
    inv_doubleNullMetric4 (hΩ p hp) (hdet p hp)
  have hcol (p : Vec4) (hp : p∈U) (σ : Fin 4) :
      christoffel4 g p σ 0 0=if σ=0 then pderiv4 0 A.q p/A.q p else 0 := by
    unfold christoffel4
    rw [hi p hp]
    fin_cases σ <;> simp [g,doubleNullMetric4,doubleNullInvMat4,q,Fin.sum_univ_four,pderiv4_const]
    field_simp [hΩ p hp]
    rw [show (fun w=>-(2*A.Ω w^2))=A.q by funext w; unfold q; ring]
    ring
  have hrow (p : Vec4) (hp : p∈U) (j : Fin 4) :
      christoffel4 g p 1 0 j=0 := by
    unfold christoffel4
    rw [hi p hp]
    fin_cases j <;> simp [g,doubleNullMetric4,doubleNullInvMat4,Fin.sum_univ_four,pderiv4_const]
  have hb (p : Vec4) (hp : p∈U) :
      christoffel4 g p 2 0 2=A.xx 0 p ∧ christoffel4 g p 2 0 3=A.xy 0 p ∧
      christoffel4 g p 3 0 2=A.yx 0 p ∧ christoffel4 g p 3 0 3=A.yy 0 p := by
    simp only [christoffel4,hi p hp,Fin.sum_univ_four]
    simp [g,doubleNullMetric4,doubleNullInvMat4,xx,xy,yx,yy,x,y,w,det,pderiv4_const]
    repeat' constructor <;> first | trivial | ring
  have hs (p : Vec4) (j k σ : Fin 4) :
      christoffel4 g p σ j k=christoffel4 g p σ k j := by
    unfold christoffel4
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have he (a b : Fin 4) : (fun w=>g w a b)=fun w=>g w b a := by
      funext w
      exact (isSymm_doubleNullMetric4 A.Ω β γ A.l A.m A.n w).apply b a
    rw [he j k]
    ring
  have hpd {f k : Vec4→ℝ} (he : ∀ p∈U,f p=k p) (i : Fin 4) :
      pderiv4 i f z=pderiv4 i k z :=
    pderiv4_eq_of_eventuallyEq (by filter_upwards [ho.mem_nhds hz] with p hp using he p hp) i
  have hcol1 := hpd (fun p hp=>by simpa using hcol p hp 1) 1
  have hcol2 := hpd (fun p hp=>by simpa using hcol p hp 2) 2
  have hcol3 := hpd (fun p hp=>by simpa using hcol p hp 3) 3
  have hd1 := hpd (fun p hp=>(hs p 1 0 1).trans (hrow p hp 1)) 0
  have hd2 := hpd (fun p hp=>(hs p 2 0 2).trans (hb p hp).1) 0
  have hd3 := hpd (fun p hp=>(hs p 3 0 3).trans (hb p hp).2.2.2) 0
  change ricci4 g z 0 0=_
  simp only [ricci4,riemann4,Fin.sum_univ_four,hs z 1 0,hs z 2 0,hs z 3 0]
  rw [hcol1,hcol2,hcol3,hd1,hd2,hd3]
  simp only [pderiv4_const,hcol z hz,hrow z hz,(hb z hz).1,(hb z hz).2.1,
    (hb z hz).2.2.1,(hb z hz).2.2.2,Fin.isValue,
    Fin.reduceEq,↓reduceIte,zero_mul,mul_zero,add_zero,sub_zero]
  ring

end Base

/-!
## Actual normal trace in terms of free lower cut data

The second transverse angular trace has no derivatives of tangential
data. Its value follows algebraically from the normal Ricci equation.
-/

def tracePair (l m n x y w : ℝ) :=
  (n*x-2*m*y+l*w)/(l*n-m^2)

def squarePair (l m n x y w : ℝ) :=
  ((n*x-m*y)/(l*n-m^2))^2+
    2*((n*y-m*w)/(l*n-m^2))*((-m*x+l*y)/(l*n-m^2))+
    ((-m*y+l*w)/(l*n-m^2))^2

namespace Base

lemma normalAlgebra {A : Base} {z : Vec4}
    (hl : ContDiffAt ℝ 2 A.l z) (hm : ContDiffAt ℝ 2 A.m z)
    (hn : ContDiffAt ℝ 2 A.n z) (hdet : A.det z≠0) :
    -pderiv4 0 (A.xx 0) z-pderiv4 0 (A.yy 0) z+
      (pderiv4 0 A.q z/A.q z)*(A.xx 0 z+A.yy 0 z)-
      (A.xx 0 z)^2-2*A.xy 0 z*A.yx 0 z-(A.yy 0 z)^2 =
      -(1/2)*tracePair (A.l z) (A.m z) (A.n z)
        (pderiv4 0 (pderiv4 0 A.l) z) (pderiv4 0 (pderiv4 0 A.m) z)
        (pderiv4 0 (pderiv4 0 A.n) z)+
      (1/2)*(pderiv4 0 A.q z/A.q z)*tracePair (A.l z) (A.m z) (A.n z)
        (pderiv4 0 A.l z) (pderiv4 0 A.m z) (pderiv4 0 A.n z)+
      (1/4)*squarePair (A.l z) (A.m z) (A.n z)
        (pderiv4 0 A.l z) (pderiv4 0 A.m z) (pderiv4 0 A.n z) := by
  have l := hl.differentiableAt (by norm_num)
  have m := hm.differentiableAt (by norm_num)
  have n := hn.differentiableAt (by norm_num)
  have L := (contDiffAt_pderiv4 (n:=1) 0 hl (by norm_num)).differentiableAt one_ne_zero
  have M := (contDiffAt_pderiv4 (n:=1) 0 hm (by norm_num)).differentiableAt one_ne_zero
  have N := (contDiffAt_pderiv4 (n:=1) 0 hn (by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ A.det z := (l.fun_mul n).fun_sub (m.pow 2)
  have hdd : pderiv4 0 A.det z=pderiv4 0 A.l z*A.n z+A.l z*pderiv4 0 A.n z-
      2*A.m z*pderiv4 0 A.m z := by
    unfold det
    rw [show (fun w=>A.l w*A.n w-A.m w^2)=(fun w=>A.l w*A.n w-A.m w*A.m w) by funext; ring,
      pderiv4_sub (l.fun_mul n) (m.fun_mul m),pderiv4_mul l n,pderiv4_mul m m]
    ring
  have hxx : A.xx 0=fun w=>(A.n w*pderiv4 0 A.l w-A.m w*pderiv4 0 A.m w)/(2*A.det w) := by
    funext w
    simp [xx,x,y,div_eq_mul_inv]
    ring
  have hyy : A.yy 0=fun w=>(A.l w*pderiv4 0 A.n w-A.m w*pderiv4 0 A.m w)/(2*A.det w) := by
    funext w
    simp [yy,y,Base.w,div_eq_mul_inv]
    ring
  have hx := (n.fun_mul L).fun_sub (m.fun_mul M)
  have hy := (l.fun_mul N).fun_sub (m.fun_mul M)
  rw [hxx,hyy,pderiv4_div_of_ne hx (hd.const_mul 2) (mul_ne_zero (by norm_num) hdet),
    pderiv4_div_of_ne hy (hd.const_mul 2) (mul_ne_zero (by norm_num) hdet)]
  rw [pderiv4_const_mul hd,hdd,
    pderiv4_sub (n.fun_mul L) (m.fun_mul M),pderiv4_sub (l.fun_mul N) (m.fun_mul M),
    pderiv4_mul n L,pderiv4_mul l N,pderiv4_mul m M]
  simp only [xy,yx,x,y,w,tracePair,squarePair]
  have hdet' : A.l z*A.n z-A.m z^2≠0 := hdet
  unfold det
  field_simp [hdet']
  ring

end Base

/-- Whole normal ray of a genuinely smooth polynomial angular jet. -/
lemma normalPolynomial {a b : ℝ} {f : Vec4→ℝ} {z : Vec4} (hz : z∈cylH4 a b)
    (hf : ContDiffOn ℝ 2 f (cylH4 a b)) (x y w r : ℝ)
    (he : ∀ t : ℝ,f (z+t•basisVec4 0)=x+t*y+(1/2:ℝ)*t^2*w+t^3*r) :
    f z=x ∧ pderiv4 0 f z=y ∧ pderiv4 0 (pderiv4 0 f) z=w := by
  have h0 := he 0
  simp at h0
  have hm (t : ℝ) : z+t•basisVec4 0∈cylH4 a b := by
    simpa only [cylH4,Set.mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,basisVec4_apply,
      Fin.isValue,Fin.reduceEq,↓reduceIte,smul_zero,add_zero] using hz
  have hd (t : ℝ) : pderiv4 0 f (z+t•basisVec4 0)=y+t*w+3*t^2*r := by
    have he' : (fun s : ℝ=>f (z+t•basisVec4 0+s•basisVec4 0))=
        fun s=>x+(t+s)*y+(1/2:ℝ)*(t+s)^2*w+(t+s)^3*r := by
      funext s
      rw [add_assoc,← add_smul,he]
    apply pderiv4_eq_of_hasDerivAt ((hf.contDiffAt ((isOpen_cylH4 _ _).mem_nhds (hm t))).differentiableAt (by norm_num))
    rw [he']
    have h := (hasDerivAt_id (0:ℝ)).const_add t
    have h₁ := (h.mul_const y).const_add x
    have h₂ := ((h.pow 2).const_mul (1/2:ℝ)).mul_const w
    have h₃ := (h.pow 3).mul_const r
    convert (h₁.fun_add h₂).fun_add h₃ using 1 <;> simp
  refine ⟨h0,by simpa using hd 0,?_⟩
  apply pderiv4_eq_of_hasDerivAt
    ((contDiffAt_pderiv4 (n:=1) 0 (hf.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz))
       (by norm_num)).differentiableAt one_ne_zero)
  have he' : (fun t : ℝ=>pderiv4 0 f (z+t•basisVec4 0))=fun t=>y+t*w+3*t^2*r := funext hd
  rw [he']
  have h := ((hasDerivAt_id (0:ℝ)).mul_const w).const_add y
  have h' := (((hasDerivAt_pow 2 (0:ℝ)).const_mul 3).mul_const r)
  simpa using h.fun_add h'

/-!
## Independent algebraic reconstruction of the missing normal component

The actual cubic double-null jet obeys the normal trace identity
using its zeroth, first and second angular coefficients. In vacuum,
the missing yy-entry is determined pointwise by the free entries and
the incoming lower data, without any transport or inverse assumption.
-/

def fullJetBase (J : DoubleNullJetData4) : Base :=
  ⟨jetOmega4 J,jetGamma22 J,jetGamma23 J,jetGamma33 J⟩

theorem normalJetTrace {a b : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 a b J)
    (hΩ : ∀ z∈cylH4 a b,0<J.Ω₀ z)
    (hl : ∀ z∈cylH4 a b,0<J.g22 z)
    (hd : ∀ z∈cylH4 a b,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0) :
    ricci4 (jetDoubleNullMetric4 J) z 0 0 =
      -(1/2)*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.h22 z) (J.h23 z) (J.h33 z)+
      J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)+
      (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z) := by
  let A := fullJetBase J
  let U := jetDoubleNullDomain4 a b J
  have hzU : z∈U := mem_jetDoubleNullDomain4_of_zero hz hz0 (hl z hz) (hd z hz)
  have hΩU (p : Vec4) (hp : p∈U) : A.Ω p≠0 :=
    (mul_pos (hΩ _ (projH4_mem_cylH4.mpr hp.1)) (Real.exp_pos _)).ne'
  have hdU (p : Vec4) (hp : p∈U) : A.det p≠0 := hp.2.2.ne'
  have hRic := Base.normalRicci (A:=A) (isOpen_jetDoubleNullDomain4 hJ) hΩU hdU
    (jetBeta2 J) (jetBeta3 J) hzU
  have hL : ContDiffOn ℝ 2 A.l (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 2 2
  have hM : ContDiffOn ℝ 2 A.m (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 2 3
  have hN : ContDiffOn ℝ 2 A.n (cylH4 a b) := contDiffOn_jetDoubleNullMetric4 hJ 3 3
  have hcalc := Base.normalAlgebra (hL.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz))
    (hM.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)) (hN.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)) (hdU z hzU)
  have hc (t : ℝ) : (z+t•basisVec4 0) 0=t := by
    simp [PiLp.add_apply,PiLp.smul_apply,basisVec4_apply,hz0]
  obtain ⟨L,L₁,L₂⟩ := normalPolynomial hz hL (J.g22 z) (J.k22 z) (J.h22 z) ((1/12:ℝ)*J.tau3 z*J.g22 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma22,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  obtain ⟨M,M₁,M₂⟩ := normalPolynomial hz hM (J.g23 z) (J.k23 z) (J.h23 z) ((1/12:ℝ)*J.tau3 z*J.g23 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma23,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  obtain ⟨N,N₁,N₂⟩ := normalPolynomial hz hN (J.g33 z) (J.k33 z) (J.h33 z) ((1/12:ℝ)*J.tau3 z*J.g33 z)
    (fun t=>by simp only [A,fullJetBase,jetGamma33,projH4_add_smul_basis0,projH4_eq_self hz0,hc]; ring)
  have hOC : ContDiffOn ℝ 2 A.Ω (cylH4 a b) := by
    have hu : ContDiffOn ℝ 2 (fun w : Vec4=>w 0) (cylH4 a b) := contDiffOn_coord4 0 _
    exact (contDiffOn_comp_projH4 hJ.hΩ₀).mul
      (((hu.mul (contDiffOn_comp_projH4 hJ.hw1)).add
        ((contDiffOn_const.mul (hu.pow 2)).mul (contDiffOn_comp_projH4 hJ.hw2))).exp)
  have ho := (hOC.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_num)
  have hO : A.Ω z=J.Ω₀ z := by simp [A,fullJetBase,jetOmega4,hz0,projH4_eq_self hz0]
  have hO₁ : pderiv4 0 A.Ω z=J.Ω₀ z*J.w1 z := by
    apply pderiv4_eq_of_hasDerivAt ho
    have he : (fun t : ℝ=>A.Ω (z+t•basisVec4 0))=
        fun t=>J.Ω₀ z*Real.exp (t*J.w1 z+(1/2:ℝ)*t^2*J.w2 z) := by
      funext t
      simp only [A,fullJetBase,jetOmega4,projH4_add_smul_basis0,projH4_eq_self hz0,hc]
    rw [he]
    have h := (hasDerivAt_id (0:ℝ)).mul_const (J.w1 z)
    have k := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (1/2:ℝ)).mul_const (J.w2 z)
    simpa using (h.fun_add k).exp.const_mul (J.Ω₀ z)
  have hq : pderiv4 0 A.q z/A.q z=2*J.w1 z := by
    have he : A.q=fun w=> -2*(A.Ω w*A.Ω w) := by funext w; unfold Base.q; ring
    rw [he,pderiv4_const_mul (ho.fun_mul ho),pderiv4_mul ho ho,hO₁,hO]
    dsimp only
    rw [hO]
    field_simp [(hΩ z hz).ne']
    ring
  change ricci4 (jetDoubleNullMetric4 J) z 0 0=_
  rw [show ricci4 (jetDoubleNullMetric4 J) z 0 0 =
     -pderiv4 0 (A.xx 0) z-pderiv4 0 (A.yy 0) z+
     (pderiv4 0 A.q z/A.q z)*(A.xx 0 z+A.yy 0 z)-
     (A.xx 0 z)^2-2*A.xy 0 z*A.yx 0 z-(A.yy 0 z)^2 from hRic,hcalc,
    L,M,N,L₁,M₁,N₁,L₂,M₂,N₂,hq]
  ring

def normalH33 (J : DoubleNullJetData4) (z : Vec4) :=
  (2*(J.g22 z*J.g33 z-(J.g23 z)^2)*
    (J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)+
      (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z))-
    J.g33 z*J.h22 z+2*J.g23 z*J.h23 z)/J.g22 z

theorem normalH33_eq {a b : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataContDiffOn4 2 a b J)
    (hΩ : ∀ z∈cylH4 a b,0<J.Ω₀ z)
    (hl : ∀ z∈cylH4 a b,0<J.g22 z)
    (hd : ∀ z∈cylH4 a b,0<J.g22 z*J.g33 z-(J.g23 z)^2)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0)
    (hr : ricci4 (jetDoubleNullMetric4 J) z 0 0=0) :
    J.h33 z=normalH33 J z := by
  rw [normalJetTrace hJ hΩ hl hd hz hz0] at hr
  rw [normalH33,eq_div_iff (hl z hz).ne']
  let T := J.w1 z*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)
  let Q := (1/4)*squarePair (J.g22 z) (J.g23 z) (J.g33 z) (J.k22 z) (J.k23 z) (J.k33 z)
  change J.h33 z*J.g22 z=2*(J.g22 z*J.g33 z-(J.g23 z)^2)*(T+Q)-
    J.g33 z*J.h22 z+2*J.g23 z*J.h23 z
  change -(1/2)*tracePair (J.g22 z) (J.g23 z) (J.g33 z) (J.h22 z) (J.h23 z) (J.h33 z)+T+Q=0 at hr
  unfold tracePair at hr
  have ht : (J.g33 z*J.h22 z-2*J.g23 z*J.h23 z+J.g22 z*J.h33 z)/
      (J.g22 z*J.g33 z-(J.g23 z)^2)=2*(T+Q) := by linarith only [hr]
  have he := (div_eq_iff (hd z hz).ne').mp ht
  linear_combination he

end TruthMines.SubextremalKerrHorizonGluing.Optics
