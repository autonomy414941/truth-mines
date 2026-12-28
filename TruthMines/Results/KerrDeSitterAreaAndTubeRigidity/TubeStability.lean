module
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HermitianMargin
import Mathlib.Tactic

/-! # Stability of four-current coercivity in a dimensionless coefficient neighborhood -/
@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

/-- The square-free real quadratic density of the two defects. -/
def minorForm (a b : ℝ) (k T U : ℂ) : ℝ :=
  a*Complex.normSq T+b*Complex.normSq U+(k*U*conj T).re

theorem form_nonneg_of_minors {a b : ℝ} {k : ℂ} (ha : 0<a) (hb : 0<b)
    (hk : Complex.normSq k≤4*a*b) (T U : ℂ) : 0 ≤ minorForm a b k T U := by
  have am := sq_nonneg (a*‖T‖^2-b*‖U‖^2)
  have sq := mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg ‖T‖) (sq_nonneg ‖U‖))
  rw [← Complex.sq_norm] at sq
  have e : (‖k‖*‖U‖*‖T‖)^2 ≤ (a*‖T‖^2+b*‖U‖^2)^2 := by nlinarith only [sq,am]
  have tri := Complex.abs_re_le_norm (k*U*conj T)
  rw [norm_mul,norm_mul,Complex.norm_conj] at tri
  have l := (sq_le_sq₀ (by positivity : 0≤‖k‖*‖U‖*‖T‖)
    (by positivity : 0≤a*‖T‖^2+b*‖U‖^2)).1 e
  unfold minorForm
  rw [← Complex.sq_norm,← Complex.sq_norm]
  linarith only [l,(abs_le.mp tri).1]

private theorem square_perturb {z z' : ℂ} {n e a b : ℝ}
    (eps : 0≤e) (eu : e≤1) (np : 0≤n) (_a0 : 0≤a) (b0 : 0≤b)
    (h : ‖z‖≤a*n) (d : ‖z'-z‖≤b*e*n) :
    |Complex.normSq z'-Complex.normSq z| ≤ b*(2*a+b)*e*n^2 := by
  have k := abs_norm_sub_norm_le z' z
  have va := abs_le.mp (k.trans d)
  have sum : ‖z'‖+‖z‖≤(2*a+b)*n := by
    nlinarith only [h,va.2,mul_nonneg (mul_nonneg b0 np) (sub_nonneg.mpr eu)]
  have hsum := add_nonneg (norm_nonneg z') (norm_nonneg z)
  rw [← Complex.sq_norm,← Complex.sq_norm, sq_sub_sq,abs_mul,abs_of_nonneg hsum]
  nlinarith only [mul_le_mul (k.trans d) sum hsum (mul_nonneg (mul_nonneg b0 eps) np)]

theorem product_perturb {u u' v v' : ℂ} {n e a b c d : ℝ}
    (en : 0≤e) (eu : e≤1) (np : 0≤n) (a0 : 0≤a) (c0 : 0≤c) (_d0 : 0≤d)
    (hu : ‖u‖≤a*n) (hv : ‖v‖≤b*n) (hdu : ‖u'-u‖≤c*e*n) (hdv : ‖v'-v‖≤d*e*n) :
    ‖u'*v'-u*v‖ ≤ (c*b+(a+c)*d)*e*n^2 := by
  have un : ‖u'‖≤(a+c)*n := by
    nlinarith only [hu,(abs_le.mp ((abs_norm_sub_norm_le u' u).trans hdu)).2,
      mul_nonneg (mul_nonneg c0 np) (sub_nonneg.mpr eu)]
  rw [show u'*v'-u*v=(u'-u)*v+u'*(v'-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  nlinarith only [mul_le_mul hdu hv (norm_nonneg v) (mul_nonneg (mul_nonneg c0 en) np),
    mul_le_mul un hdv (norm_nonneg _) (mul_nonneg (add_nonneg a0 c0) np)]

private theorem lin_norm (x y : ℂ) (k m : ℝ) (hk : 0≤k) (hm : 0≤m) :
    ‖(k:ℂ)*x+(m:ℂ)*y‖ ≤ k*‖x‖+m*‖y‖ := by
  simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk,abs_of_nonneg hm]
    using norm_add_le ((k:ℂ)*x) ((m:ℂ)*y)

private theorem lin_diff {x x' y y' : ℂ} {n e : ℝ}
    (dx : ‖x'-x‖≤e*n) (dy : ‖y'-y‖≤e*n) (k m : ℝ) (hk : 0≤k) (hm : 0≤m) :
    ‖((k:ℂ)*x'+(m:ℂ)*y')-((k:ℂ)*x+(m:ℂ)*y)‖ ≤ (k+m)*e*n := by
  rw [show ((k:ℂ)*x'+(m:ℂ)*y')-((k:ℂ)*x+(m:ℂ)*y)=(k:ℂ)*(x'-x)+(m:ℂ)*(y'-y) by ring]
  nlinarith only [lin_norm (x'-x) (y'-y) k m hk hm,mul_le_mul_of_nonneg_left dx hk,mul_le_mul_of_nonneg_left dy hm]

/-- The four separately perturbed coefficients of the reduced system.
The reference energy scale is held fixed when measuring the errors. -/
theorem coefficient_perturbation {n e n₂ n₂' : ℝ} {L A C B L' A' C' B' : ℂ}
    (he : 0≤e) (h₁ : e≤1) (hn : 0≤n)
    (hL : ‖L‖≤n) (hA : ‖A‖≤10*n) (hC : ‖C‖≤10*n) (hB : ‖B‖≤4*n)
    (dn : |n₂'-n₂|≤4*e*n^2)
    (dL : ‖L'-L‖≤e*n) (dA : ‖A'-A‖≤e*n) (dC : ‖C'-C‖≤e*n) (dB : ‖B'-B‖≤e*n) :
    |k₁ n₂' A' C' B'-k₁ n₂ A C B| ≤ 200*e*n^2 ∧
    |k₂ n₂' A' C' B'-k₂ n₂ A C B| ≤ 200*e*n^2 ∧
    ‖cross L' A' C' B'-cross L A C B‖ ≤ 200*e*n^2 := by
  have bn := square_perturb (a:=4) (b:=1) he h₁ hn (by norm_num) (by norm_num) hB (by simpa using dB)
  have conjdiff (s t : ℂ) : ‖conj s-conj t‖ = ‖s-t‖ := by rw [← map_sub,Complex.norm_conj]
  have negdiff (s t : ℂ) : ‖-conj s-(-conj t)‖=‖s-t‖ := by
    rw [neg_sub_neg,conjdiff,norm_sub_rev]
  have combo {a a' b b' : ℂ} (ha : ‖a‖≤10*n) (hb : ‖b‖≤10*n)
      (da : ‖a'-a‖≤e*n) (db : ‖b'-b‖≤e*n) (k m : ℝ) (hk : 0≤k) (hm : 0≤m) :
      ‖(k:ℂ)*a+(m:ℂ)*b‖≤((k+m)*10)*n ∧
      ‖((k:ℂ)*a'+(m:ℂ)*b')-((k:ℂ)*a+(m:ℂ)*b)‖ ≤ (k+m)*e*n :=
    ⟨by nlinarith only [lin_norm a b k m hk hm,mul_le_mul_of_nonneg_left ha hk,
      mul_le_mul_of_nonneg_left hb hm], lin_diff da db k m hk hm⟩
  have v₁ := combo (a:=A) (b:=-conj C) hA (by simpa using hC) dA
    (by rwa [negdiff]) 2 1 (by norm_num) (by norm_num)
  have v₂ := combo (a:=C) (b:=-conj A) hC (by simpa using hA) dC
    (by rwa [negdiff]) (3/2) 4 (by norm_num) (by norm_num)
  have v₃ := combo (a:=conj A) (b:=C) (by simpa using hA) hC
    (by rwa [conjdiff]) dC 8 3 (by norm_num) (by norm_num)
  have v₄ := combo (a:=conj C) (b:=A) (by simpa using hC) hA
    (by rwa [conjdiff]) dA (1/4) 1 (by norm_num) (by norm_num)
  have s₁ := square_perturb he h₁ hn (by norm_num) (by norm_num) v₁.1 v₁.2
  have s₂ := square_perturb he h₁ hn (by norm_num) (by norm_num) v₂.1 v₂.2
  have p₃ := product_perturb (a:=1) (c:=1) he h₁ hn (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hL) v₃.1 (by simpa using dL) v₃.2
  have p₄ := product_perturb (u:=conj B) (u':=conj B') (a:=4) (c:=1) he h₁ hn (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hB : ‖conj B‖≤4*n) v₄.1 (by simpa only [one_mul,conjdiff] using dB) v₄.2
  have e₀ : 0≤e*n^2 := mul_nonneg he (sq_nonneg n)
  have nn := abs_le.mp dn
  have bb := abs_le.mp bn
  have cast₁ (a b : ℂ) : ((2:ℝ):ℂ)*a+((1:ℝ):ℂ)*(-conj b)=2*a-conj b := by push_cast; ring
  have cast₂ (a b : ℂ) : (((3/2:ℝ):ℂ)*b+((4:ℝ):ℂ)*(-conj a))=3*b/2-4*conj a := by push_cast; ring
  simp only [cast₁] at s₁
  simp only [cast₂] at s₂
  have t₁ := abs_le.mp s₁
  have t₂ := abs_le.mp s₂
  refine ⟨?_,?_,?_⟩
  · unfold k₁
    apply abs_le.mpr
    constructor <;> linarith only [nn.1,nn.2,bb.1,bb.2,t₁.1,t₁.2,e₀]
  · unfold k₂
    apply abs_le.mpr
    constructor <;> linarith only [nn.1,nn.2,bb.1,bb.2,t₂.1,t₂.2,e₀]
  · have eq (l a c b : ℂ) : cross l a c b =
        l*(((8:ℝ):ℂ)*conj a+((3:ℝ):ℂ)*c) + conj b*((((1/4:ℝ):ℂ)*conj c)+((1:ℝ):ℂ)*a) := by
      unfold cross
      push_cast
      ring
    rw [eq,eq,add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith only [p₃,p₄,e₀])

/-- Stability is measured in units of the exact local background energy.
In particular this conclusion does not require a uniform unweighted bound on
the singular coefficients as a horizon or the rotation axis is approached. -/
theorem stable_energy {n e n₂' : ℝ} {L H B L' A' C' B' : ℂ}
    (hn : 0<n) (he : 0≤e) (hsmall : e≤1/16384)
    (hL : ‖L‖≤n) (hA : ‖conj (H+B)‖≤10*n) (hC : ‖H-B‖≤10*n) (hB : ‖B‖≤4*n)
    (margin : Margin (1/128) (n^2) L H B)
    (dn : |n₂'-n^2|≤4*e*n^2) (dL : ‖L'-L‖≤e*n)
    (dA : ‖A'-conj (H+B)‖≤e*n) (dC : ‖C'-(H-B)‖≤e*n) (dB : ‖B'-B‖≤e*n)
    (T U : ℂ) :
    n^2/64*(Complex.normSq T+Complex.normSq U) ≤
      minorForm (k₁ n₂' A' C' B') (k₂ n₂' A' C' B') (cross L' A' C' B') T U := by
  let A := conj (H+B)
  let C := H-B
  obtain ⟨dm₁,dm₂,dx⟩ := coefficient_perturbation he (by linarith) hn.le hL hA hC hB dn dL dA dC dB
  obtain ⟨m₁,m₂,det⟩ := margin
  have base := form_nonneg_of_minors m₁ m₂ det.le T U
  let k := cross L A C B
  let k' := cross L' A' C' B'
  have cro : |(k'*U*conj T).re-(k*U*conj T).re| ≤
      100*e*n^2*(Complex.normSq T+Complex.normSq U) := by
    rw [← Complex.sub_re,show k'*U*conj T-k*U*conj T=(k'-k)*U*conj T by ring]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj,← Complex.sq_norm,← Complex.sq_norm]
    have p := mul_le_mul_of_nonneg_right dx (mul_nonneg (norm_nonneg U) (norm_nonneg T))
    have q := mul_nonneg (by positivity : 0≤100*e*n^2) (sq_nonneg (‖U‖-‖T‖))
    dsimp [k',k,A,C] at *
    nlinarith only [p,q]
  have s₁ := mul_le_mul_of_nonneg_right (abs_le.mp dm₁).1 (Complex.normSq_nonneg T)
  have s₂ := mul_le_mul_of_nonneg_right (abs_le.mp dm₂).1 (Complex.normSq_nonneg U)
  have x₁ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (sq_nonneg n) (Complex.normSq_nonneg T))
  have x₂ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (sq_nonneg n) (Complex.normSq_nonneg U))
  have x₃ := mul_nonneg (sq_nonneg n) (Complex.normSq_nonneg T)
  have x₄ := mul_nonneg (sq_nonneg n) (Complex.normSq_nonneg U)
  dsimp only [minorForm,k,k',A,C] at base cro ⊢
  nlinarith only [base,s₁,s₂,(abs_le.mp cro).1,x₁,x₂,x₃,x₄]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
