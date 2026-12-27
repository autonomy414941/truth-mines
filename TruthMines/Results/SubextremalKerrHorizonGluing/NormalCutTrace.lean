module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalRaychaudhuri
public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl

/-!
# Actual normal trace in terms of free lower cut data

The second transverse angular trace has no derivatives of tangential
data. Its value follows algebraically from the normal Ricci equation.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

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
    simpa only [cylH4,Set.mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,basisVec4_apply,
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
    convert (h₁.fun_add h₂).fun_add h₃ using 1 <;> simp <;> ring
  refine ⟨h0,by simpa using hd 0,?_⟩
  apply pderiv4_eq_of_hasDerivAt
    ((contDiffAt_pderiv4 (n:=1) 0 (hf.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz))
       (by norm_num)).differentiableAt one_ne_zero)
  have he' : (fun t : ℝ=>pderiv4 0 f (z+t•basisVec4 0))=fun t=>y+t*w+3*t^2*r := funext hd
  rw [he']
  have h := ((hasDerivAt_id (0:ℝ)).mul_const w).const_add y
  have h' := (((hasDerivAt_pow 2 (0:ℝ)).const_mul 3).mul_const r)
  simpa using h.fun_add h'

end TruthMines.SubextremalKerrHorizonGluing.Optics
