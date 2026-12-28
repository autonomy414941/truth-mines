module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.MetricCertificate
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CoerciveRectangle
import Mathlib.Tactic

/-! # From the Kerr–de Sitter coefficient certificate to the physical tube

The reference coefficients at every point are functions of the explicit
metric potentials. The input contains neither a positive-minor premise nor
a spectral or integral lower bound. -/
@[expose] public section
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open Radial Gauge FourCurrent

theorem metric_reference {l M a rm rp rc r u : ℝ} (hl : 0<l) (hm : 0≤rm) (hmr : rm≤rp)
    (hb : 0<rp) (hr : rp<r) (hc : r<rc) (ha : 0≤a)
    (hs : a^2=l*(rm*rp*rc*(rm+rp+rc))) (hM : 2*M=l*((rp+rc)*(rm+rp)*(rm+rc)))
    (hV : 1=l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2) (hu : |u|<1) :
    let L:=physicalL l M a r u; let B:=coulombConnection l M a r u; let H:=physicalH l M a r u
    let n:=Real.sqrt (physicalEnergy l M a r u)
    0<n ∧ ‖L‖≤n ∧ ‖conj (H+B)‖≤10*n ∧ ‖H-B‖≤10*n ∧ ‖B‖≤4*n ∧
      Margin (1/128) (n^2) L H B ∧
      chiralPair l M a r u=(conj (H+B),H-B) := by
  have rr:=hb.trans hr
  have rc0:=rr.trans hc
  have c:=chart_of_vieta hl hm hmr hb hr hc ha hs hM hV
  have d : 0<delta l M a r := Real.sqrt_pos.mp (by simpa using (lt_div_iff₀ rr).mp c.x_pos)
  have mm : 0≤M := by nlinarith only [hM,mul_nonneg hl.le (mul_nonneg (mul_nonneg
    (add_nonneg hb.le rc0.le) (add_nonneg hm hb.le)) (add_nonneg hm rc0.le))]
  have uu : u^2<1 := calc
    u^2=|u|^2 := (sq_abs u).symm
    _<1^2 := (sq_lt_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ)≤1)).2 hu
    _=1 := by norm_num
  have ⟨lc,hc',bc,nc⟩:=physical_chart hl.le mm rr uu d
  have ⟨hn,m⟩:=signed_vieta_margin hl hm hmr hb hr hc ha hs hM hV hu
  have e:=FourCurrent.margin_conj m
  dsimp only at lc hc' bc nc hn e ⊢
  simp only [dr] at lc hc' bc nc
  rw [←lc,←hc',←bc,←nc] at e
  rw [←nc] at hn
  let n:=Real.sqrt (physicalEnergy l M a r u)
  have hn0 : 0<physicalEnergy l M a r u := by linarith
  have hp : 0<n := Real.sqrt_pos.mpr hn0
  have nn : n^2=physicalEnergy l M a r u := Real.sq_sqrt hn0.le
  have n4 : 1≤4*n := by
    by_contra! small
    have bad := sq_lt_sq₀ hp.le (by norm_num : (0:ℝ)≤1/4) |>.2 (show n<1/4 by linarith)
    nlinarith only [bad,nn,hn]
  let R:=slope l M a r/(4*dr l M a r)
  let x:=dr l M a r/r
  let h:=l*r^2
  let ap:=a/r
  have eq : (a/rp)*(rp/r)=a/r := by field_simp [hb.ne',rr.ne']
  have fb:=field_bounds c (abs_nonneg u) hu
  rw [eq] at fb
  have bounds : ‖primitive x h ap u‖≤1 ∧ ‖connection x h ap u‖≤1 := by
    rcases le_or_gt 0 u with pos|neg
    · simpa only [x,h,ap,dr,abs_of_nonneg pos] using And.intro fb.1 fb.2.1
    · rw [abs_of_neg neg] at fb
      have ⟨_,G,B,_⟩:=Radial.reflection R x h ap u
      change ‖primitive x h ap (-u)‖≤1 ∧ ‖connection x h ap (-u)‖≤1 ∧ _ at fb
      rw [G,B,Complex.norm_conj,Complex.norm_conj] at fb
      exact ⟨fb.1,fb.2.1⟩
  have hlb : ‖physicalL l M a r u‖≤n := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]
    change _≤_+l*sig a r u
    exact le_add_of_nonneg_right (mul_nonneg hl.le
      (TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist.kdsSigma_pos (a:=a) (p:=(r,u)) rr).le)
  have hb' : ‖coulombConnection l M a r u‖≤1 := by
    rw [bc,Complex.norm_conj]; exact bounds.2
  have hh : ‖physicalH l M a r u‖≤1+n := by
    rw [hc',Complex.norm_conj]
    apply (norm_sub_le _ _).trans
    exact add_le_add bounds.1 (by simpa [lc] using hlb)
  refine ⟨hp,hlb,?_,?_,hb'.trans n4,?_,chiralPair_eq hl.le mm rr uu d⟩
  · rw [Complex.norm_conj]
    nlinarith only [hh,hb',n4,norm_add_le (physicalH l M a r u) (coulombConnection l M a r u)]
  · nlinarith only [hh,hb',n4,norm_sub_le (physicalH l M a r u) (coulombConnection l M a r u)]
  · simpa only [Real.sq_sqrt hn0.le] using e

/-- All-spin finite-weight tube. The orbit map supplies the actual
Boyer–Lindquist point to which the reduced fields are compared, pointwise.
No horizon flux limit, Weyl nonvanishing or positivity premise occurs. -/
theorem kerr_tube_kernel {l M a rm rp rc x₀ x₁ y₀ y₁ N : ℝ}
    (hl : 0<l) (hm : 0≤rm) (hmr : rm≤rp) (hb : 0<rp) (ha : 0≤a)
    (hs : a^2=l*(rm*rp*rc*(rm+rp+rc))) (hM : 2*M=l*((rp+rc)*(rm+rp)*(rm+rc)))
    (hV : 1=l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2)
    (xx : x₀<x₁) (yy : y₀<y₁) (hN : 0≤N) (f : Fields) (r u : ℝ×ℝ→ℝ)
    (domain : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, rp<r p ∧ r p<rc ∧ |u p|<1)
    (wp : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, 0<f.w (equivRealProdCLM.symm p))
    (js : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, Jet f (equivRealProdCLM.symm p))
    (nearby : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p; let n:=Real.sqrt (physicalEnergy l M a (r p) (u p))
      let ac:=chiralPair l M a (r p) (u p)
      |f.n₂ z-n^2|≤4*(1/16384:ℝ)*n^2 ∧
      ‖f.L z-physicalL l M a (r p) (u p)‖≤(1/16384:ℝ)*n ∧
      ‖f.A z-ac.1‖≤(1/16384:ℝ)*n ∧ ‖f.C z-ac.2‖≤(1/16384:ℝ)*n ∧
      ‖f.B z-coulombConnection l M a (r p) (u p)‖≤(1/16384:ℝ)*n)
    (reg : ∀ i, ContDiffOn ℝ 1 (flux f.left f.right i) (Ioo x₀ x₁ ×ˢ Ioo y₀ y₁))
    (edge : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁,
      let z:=equivRealProdCLM.symm p
      let t:=min (min (p.1-x₀) (x₁-p.1)) (min (p.2-y₀) (y₁-p.2))
      |f.w z|≤N ∧ ‖f.P z‖≤N ∧ ‖f.Q z‖≤N ∧ ‖f.T z‖≤N*t ∧ ‖f.U z‖≤N*t ∧
        t*‖f.A z‖≤N ∧ t*‖f.C z‖≤N) :
    ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo y₀ y₁, f.T (equivRealProdCLM.symm p)=0 ∧ f.U (equivRealProdCLM.symm p)=0 := by
  apply rectangle_kernel xx yy hN f wp js _ reg edge
  intro p ip
  obtain ⟨r₀,r₁,v⟩:=domain p ip
  obtain ⟨hp,lg,aa,cc,bb,mar,A⟩:=metric_reference hl hm hmr hb r₀ r₁ ha hs hM hV v
  have dif:=nearby p ip
  dsimp only at dif
  rw [A] at dif
  obtain ⟨dn,dl,da,dc,db⟩:=dif
  exact ⟨⟨_,_,_,_,hp,lg,aa,cc,bb,mar,dn,dl,da,dc,db⟩⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
