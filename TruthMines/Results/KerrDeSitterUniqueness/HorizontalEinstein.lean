module

public import TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlockCalculus

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonDragging
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Horizontal components of the frozen Einstein equations

The horizontal Ricci tensor is its two-dimensional conformal Ricci
tensor minus the covariant Hessians of the lapse and axial radii,
plus the Lorentzian Gram shape-pair term. In particular neither of
the two trace-free orbit constraints is lost in the cyclic reduction. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.CircularAllBlock
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def horizGamma (S:Space)(p:OrbitPlane)(b i j:OrbitSlot) :=
  baseΓ (Q S p)⁻¹ (firstBlock (Q S) p) b i j

def horizRic (S:Space)(p:OrbitPlane)(i j:OrbitSlot) :=
  ∑ a, (orbD a (fun z=>horizGamma S z a i j) p -
    orbD i (fun z=>horizGamma S z a a j) p +
    ∑ b,(horizGamma S p a a b*horizGamma S p b i j -
      horizGamma S p a i b*horizGamma S p b a j))

def shape (S:Space)(p:OrbitPlane)(b i j:OrbitSlot) :=
  (1/2:ℝ)*∑ k, (G S p)⁻¹ b k * firstBlock (G S) p i j k

private theorem raw_horizontal (S:Space) {p:OrbitPlane}(hp:p∈Exterior)(i j:OrbitSlot):
    horizRic S p i j+∑ a, (-orbD i (fun z=>shape S z a j a) p+
      ∑ b,(horizGamma S p b i j*shape S p a b a -
        shape S p a i b*shape S p b j a)) =
      S.Λ * Q S p j i := by
  let q:=orbitSample p
  have hq:q∈exteriorRectDomain4:=hp
  have h:=S.einstein_de_sitter q hq (slotIndex (.inl j)) (slotIndex (.inl i))
  change ricci4 S.metric4 q (slotIndex (.inl j)) (slotIndex (.inl i)) =
    S.Λ*S.metric4 q (slotIndex (.inl j)) (slotIndex (.inl i)) at h
  have pEq:orbitProj q=p:=orbitProj_sample p
  have R:=orbit_ricci (Q S) (G S) (regularBlocks S) q
    (by rw [pEq];exact hp) (fun a b c=>by rw [pEq];exact orbit_symbol_diff S hp a b c)
    (.inl j) (.inl i)
  rw [pEq] at R
  rw [metric_eq S,R] at h
  have E:blockLift (Q S) (G S) q (slotIndex (.inl j)) (slotIndex (.inl i))=Q S p j i:=by
    simp [blockLift,Matrix.submatrix_apply,q,orbitSample]
  rw [E] at h
  rw [←h]
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,horizRic,horizGamma,baseΓ,shape,
    orbitSlotDerivative,orbitBlockChristoffel,blockSymbol]
  ring

private def shapeJet (u v z du dv dz:ℝ):OrbitMatrix :=
  let A:=dv/v
  let B:=du/u
  let C:=v^2*dz/(2*u^2)
  !![A+z*C, (B-A)*z-dz/2-z^2*C; C, B-z*C]

private theorem shape_eq (S:Space){p:OrbitPlane}(hp:p∈Exterior)(a i j:OrbitSlot):
    shape S p i a j=shapeJet (S.U p) (S.V p) (S.drag p)
      (orbD a S.U p) (orbD a S.V p) (orbD a S.drag p) i j:=by
  unfold shape
  rw [G_inv S hp,firstG S p]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,shapeJet,CircularNative.sym2] <;>
    field_simp [(U_pos S hp).ne',(V_pos S hp).ne'] <;> ring

private theorem trace_shape (S:Space){p:OrbitPlane}(hp:p∈Exterior)(a:OrbitSlot):
    (∑ i,shape S p i a i) = orbD a S.U p/S.U p+orbD a S.V p/S.V p:=by
  simp only [shape_eq S hp,Fin.sum_univ_two,shapeJet]
  simp;ring

private theorem pair_shape (S:Space){p:OrbitPlane}(hp:p∈Exterior)(a b:OrbitSlot):
    (∑ i,∑ j,shape S p j b i*shape S p i a j)=
      orbD a S.U p*orbD b S.U p/(S.U p)^2+
      orbD a S.V p*orbD b S.V p/(S.V p)^2-
      (S.V p)^2*orbD a S.drag p*orbD b S.drag p/(2*(S.U p)^2):=by
  simp only [shape_eq S hp,Fin.sum_univ_two]
  simp [shapeJet]
  field_simp [(U_pos S hp).ne',(V_pos S hp).ne']
  ring

def horizHess (S:Space)(f:OrbitPlane→ℝ)(i j:OrbitSlot)(p:OrbitPlane):ℝ:=
  orbDD i j f p-∑ b,horizGamma S p b i j*orbD b f p

theorem horizontal_einstein (S:Space){p:OrbitPlane}(hp:p∈Exterior)(i j:OrbitSlot):
    horizRic S p i j-horizHess S S.U i j p/S.U p-horizHess S S.V i j p/S.V p+
      S.V p^2*orbD i S.drag p*orbD j S.drag p/(2*S.U p^2)=S.Λ*Q S p j i:=by
  let K:=shape S
  let B:=horizGamma S p
  have dK(a:OrbitSlot):DifferentiableAt ℝ (fun z=>K z a j a) p:=
    orbit_symbol_diff S hp (.inr a) (.inl j) (.inr a)
  have hU:= (U_pos S hp).ne'
  have hV:= (V_pos S hp).ne'
  have r(f:OrbitPlane→ℝ)(hf:ContDiff ℝ ∞ f)(hn:f p≠0):
      DifferentiableAt ℝ (fun z=>orbD j f z/f z) p:=by
    simp only [div_eq_mul_inv]
    exact ((orbD_smooth hf j).differentiable (by simp) p).mul
      ((hasDerivAt_inv hn).differentiableAt.comp p (hf.differentiable (by simp) p))
  have Gm:(fun z=>∑ a,K z a j a)=ᶠ[𝓝 p] fun z=>orbD j S.U z/S.U z+orbD j S.V z/S.V z:=by
    filter_upwards [(regularBlocks S).isOpen.mem_nhds hp] with z hz
    exact trace_shape S hz j
  have DT:(∑ a,orbD i (fun z=>K z a j a) p)=
      orbD i (fun z=>orbD j S.U z/S.U z) p+
      orbD i (fun z=>orbD j S.V z/S.V z) p:=by
    have sum1:(orbD i (fun z=>K z 0 j 0+K z 1 j 1) p)=
        orbD i (fun z=>K z 0 j 0) p+orbD i (fun z=>K z 1 j 1) p:=by
      unfold orbD
      rw [fderiv_fun_add (dK 0) (dK 1)]
      rfl
    rw [Fin.sum_univ_two,←sum1]
    have e:(fun z=>K z 0 j 0+K z 1 j 1)=ᶠ[𝓝 p] fun z=>orbD j S.U z/S.U z+orbD j S.V z/S.V z:=by
      simpa only [Fin.sum_univ_two] using Gm
    unfold orbD
    rw [e.fderiv_eq,fderiv_fun_add (r S.U (U_smooth S) hU) (r S.V (V_smooth S) hV)]
    rfl
  have total:(∑ a,(-orbD i (fun z=>K z a j a) p+
      ∑ b,(B b i j*K p a b a-K p a i b*K p b j a)))=
      -(∑a,orbD i (fun z=>K z a j a) p)+(∑b,B b i j*(∑ a,K p a b a))-
      (∑a,∑b,K p b j a*K p a i b):=by simp [Fin.sum_univ_two];ring
  have trB:(∑ b,B b i j*(∑a,K p a b a))=
      ∑ b,B b i j*(orbD b S.U p/S.U p+orbD b S.V p/S.V p):=by
    apply Finset.sum_congr rfl
    intro b _
    rw [trace_shape S hp b]
  have H:=raw_horizontal S hp i j
  change horizRic S p i j+∑ a,(-orbD i (fun z=>K z a j a) p+
      ∑ b,(B b i j*K p a b a-K p a i b*K p b j a))= _ at H
  rw [total,DT,trB,show (∑a,∑b,K p b j a*K p a i b)=_ from pair_shape S hp i j,
    orbD_div_at ((orbD_smooth (U_smooth S) j).differentiable (by simp) p)
      ((U_smooth S).differentiable (by simp) p) hU,
    orbD_div_at ((orbD_smooth (V_smooth S) j).differentiable (by simp) p)
      ((V_smooth S).differentiable (by simp) p) hV] at H
  rw [←H]
  simp only [horizHess,Fin.sum_univ_two]
  dsimp only [B]
  field_simp [hU,hV]
  ring

def conformalSymbols (μ dx dy:ℝ)(s i j:OrbitSlot):ℝ:=
  ![(!![dx,dy;dy,-μ⁻¹^2*dx]:OrbitMatrix),(!![-μ^2*dy,dx;dx,dy]:OrbitMatrix)] s i j

theorem horizGamma_eq (S:Space)(p:OrbitPlane)(a i j:OrbitSlot):
    horizGamma S p a i j=conformalSymbols S.μ (orbD 0 S.a p) (orbD 1 S.a p) a i j:=by
  unfold horizGamma baseΓ
  rw [Q_inv S p,funext (firstQ S p)]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [blockSymbol,conformalSymbols,Fin.sum_univ_two,CircularNative.sym2] <;>
    field_simp [S.μ_pos.ne',(Real.exp_pos _).ne']

theorem orbDD_comm {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(p:OrbitPlane)(i j:OrbitSlot):
    orbDD i j f p=orbDD j i f p:=by
  have h:ContDiffAt ℝ 2 f p:=(hf.of_le (by simp)).contDiffAt
  have D(u v:OrbitSlot):orbDD u v f p=fderiv ℝ (fderiv ℝ f) p (planarBasis u) (planarBasis v):=
    directional_compL (planarBasis u) (ContinuousLinearMap.apply ℝ ℝ (planarBasis v))
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  rw [D,D]
  exact (h.isSymmSndFDerivAt (n:=2) (by norm_num)).eq _ _

private theorem horizGamma_rate (S:Space)(p:OrbitPlane)(a b i j:OrbitSlot):
    orbD a (fun z=>horizGamma S z b i j) p =
      conformalSymbols S.μ (orbDD a 0 S.a p) (orbDD a 1 S.a p) b i j:=by
  have E:(fun z=>horizGamma S z b i j)=
      fun z=>conformalSymbols S.μ (orbD 0 S.a z) (orbD 1 S.a z) b i j:=
    funext (fun z=>horizGamma_eq S z b i j)
  rw [E]
  have h(c:ℝ)(k:OrbitSlot):orbD a (fun z=>c*orbD k S.a z) p=c*orbDD a k S.a p:=by
    rw [orbD_mul contDiff_const (orbD_smooth S.a_smooth k)]
    change orbD a (fun _=>c) p*orbD k S.a p+c*orbDD a k S.a p=_
    simp [orbD]
  fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [conformalSymbols]
  · rw [orbD_neg (contDiff_const.mul (orbD_smooth S.a_smooth 0)),h]
  · rw [orbD_neg (contDiff_const.mul (orbD_smooth S.a_smooth 1)),h]

theorem horizRic_eq (S:Space)(p:OrbitPlane)(i j:OrbitSlot):
    horizRic S p i j =
      -(lap S.μ S.a p)*(if i=j then if i=0 then S.μ^2 else 1 else 0):=by
  simp only [horizRic,Fin.sum_univ_two]
  simp only [horizGamma_rate]
  simp only [horizGamma_eq]
  have H:=orbDD_comm S.a_smooth p 1 0
  fin_cases i <;> fin_cases j <;> simp [conformalSymbols,H] <;>
    field_simp [S.μ_pos.ne'] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
