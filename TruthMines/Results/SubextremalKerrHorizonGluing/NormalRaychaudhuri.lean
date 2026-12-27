module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion

/-!
# The transverse null constraint as an algebraic cut condition

The incoming second angular shear is not a freely specifiable
three-component tensor: its trace is fixed by the actual normal
Raychaudhuri constraint. This identity is independent of the
tangential shift and of derivatives along the outgoing generator.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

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
    (hb z hz).2.2.1,(hb z hz).2.2.2,Fin.isValue,Fin.zero_eta,Fin.mk_one,
    Fin.reduceEq,↓reduceIte,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
  ring

end Base

end TruthMines.SubextremalKerrHorizonGluing.Optics
