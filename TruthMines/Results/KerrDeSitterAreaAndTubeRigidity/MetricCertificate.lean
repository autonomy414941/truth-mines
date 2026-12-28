module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PrincipalFrame
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.SubextremalPositivity
import Mathlib.Tactic

/-! # The two Hermitian minors of the differentiated Kerr–de Sitter metric

Coordinates are signed on the whole open rotation interval, not just on the
equatorial half used for certification. Simultaneous conjugation represents
reflection and preserves the full Hermitian test. -/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace FourCurrent

theorem margin_conj {e n : ℝ} {L H B : ℂ} (m : Margin e n L H B) :
    Margin e n (conj L) (conj H) (conj B) := by
  have k (x y : ℂ) : k₁ n (conj x) (conj y) (conj B)=k₁ n x y B := by
    unfold k₁
    have t : 2*conj x-conj (conj y)=conj (2*x-conj y) := by simp only [map_sub,map_mul,map_ofNat]
    rw [t,Complex.normSq_conj,Complex.normSq_conj]
  have j (x y : ℂ) : k₂ n (conj x) (conj y) (conj B)=k₂ n x y B := by
    unfold k₂
    have t : 3*conj y/2-4*conj (conj x)=conj (3*y/2-4*conj x) := by simp only [map_sub,map_mul,map_div₀,map_ofNat]
    rw [t,Complex.normSq_conj,Complex.normSq_conj]
  have v (x y : ℂ) : cross (conj L) (conj x) (conj y) (conj B)=conj (cross L x y B) := by
    simp only [cross,map_add,map_mul,map_div₀,map_ofNat,Complex.conj_conj]
  unfold Margin at *
  dsimp only at *
  rw [← map_add,← map_sub,k,j,v]
  simpa using m

theorem positive_minors {e n : ℝ} {L H B : ℂ} (e₀ : 0≤e) (n₀ : 0≤n)
    (m : Margin e n L H B) :
    let A:=conj (H+B); let C:=H-B
    0<k₁ n A C B ∧ normSq (cross L A C B)<4*k₁ n A C B*k₂ n A C B := by
  dsimp only
  obtain ⟨h,j,d⟩ := m
  let A:=conj (H+B); let C:=H-B
  have u : 0≤12*e*n := by positivity
  have v : 0≤5*e*n := by positivity
  have p : 0<k₁ n A C B := by dsimp [A,C]; linarith
  refine ⟨p,lt_of_lt_of_le d ?_⟩
  have t := mul_le_mul (sub_le_self (k₁ n A C B) u) (sub_le_self (k₂ n A C B) v) j.le p.le
  dsimp only [A,C] at t
  linarith

end FourCurrent
namespace Radial

theorem reflection (R x h ap z : ℝ) :
    axialLog R h ap (-z)=conj (axialLog R h ap z) ∧
    primitive x h ap (-z)=conj (primitive x h ap z) ∧
    connection x h ap (-z)=conj (connection x h ap z) ∧ en R h ap (-z)=en R h ap z := by
  have s : sigma ap (-z)=sigma ap z := by simp [sigma]
  have p : polar h ap (-z)=polar h ap z := by simp [polar]
  have a : angular h ap (-z)= -(angular h ap z) := by
    simp [angular,angularNum,p] <;> ring
  have e : axialLog R h ap (-z)=conj (axialLog R h ap z) := by
    apply Complex.ext <;> simp [axialLog,a]
  refine ⟨e,?_,?_,?_⟩
  · apply Complex.ext <;> simp [primitive,s,p] <;> ring
  · apply Complex.ext <;> simp [connection,s,p] <;> ring
  · simp [en,e,s]

theorem signed_vieta_margin {l M a rm rp rc r u : ℝ} (hl : 0<l) (hm : 0≤rm)
    (hmr : rm≤rp) (hb : 0<rp) (hr : rp<r) (hc : r<rc) (ha : 0≤a)
    (hs : a^2=l*(rm*rp*rc*(rm+rp+rc))) (hM : 2*M=l*((rp+rc)*(rm+rp)*(rm+rc)))
    (hV : 1=l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2) (hu : |u|<1) :
    let x:=Real.sqrt (delta l M a r)/r
    let R:=slope l M a r/(4*Real.sqrt (delta l M a r))
    Enclosure.chartGoal x (l*r^2) (a/r) u R := by
  have h:=subextremal_vieta_margin hl hm hmr hb hr hc ha hs hM hV (abs_nonneg u) hu
  rcases le_or_gt 0 u with pos|neg
  · simpa only [abs_of_nonneg pos] using h
  · rw [abs_of_neg neg] at h
    dsimp only [Enclosure.chartGoal] at h ⊢
    obtain ⟨L,G,B,n⟩:=reflection (slope l M a r/(4*Real.sqrt (delta l M a r)))
      (Real.sqrt (delta l M a r)/r) (l*r^2) (a/r) u
    rw [L,G,B,n,← map_sub] at h
    exact ⟨h.1,by simpa using FourCurrent.margin_conj h.2⟩
end Radial
namespace Gauge
open Radial TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist

theorem physical_chart {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r)
    (hu : u^2<1) (hd : 0<delta l M a r) :
    let x:=dr l M a r/r; let h:=l*r^2; let ap:=a/r; let R:=slope l M a r/(4*dr l M a r)
    physicalL l M a r u=conj (axialLog R h ap u) ∧
    physicalH l M a r u=conj (primitive x h ap u-axialLog R h ap u) ∧
    coulombConnection l M a r u=conj (connection x h ap u) ∧
    physicalEnergy l M a r u=en R h ap u := by
  let S:=sig a r u
  have sn : S≠0 := (kdsSigma_pos (a:=a) (p:=(r,u)) hr).ne'
  have sa : sigma (a/r) u=S/r^2 := by unfold sigma S sig kdsSigma; field_simp [hr.ne']
  dsimp only [S] at sn sa
  have ha : l*r^2*(a/r)^2=l*a^2 := by field_simp [hr.ne']
  have po : polar (l*r^2) (a/r) u=v u*w l a u := by
    unfold polar v w; rw [ha,Real.sqrt_mul (sub_nonneg.mpr hu.le)]
  have an : angular (l*r^2) (a/r) u=u*(1+l*a^2*(2*u^2-1))/(2*(v u*w l a u)) := by
    unfold angular angularNum; rw [ha,po]
  dsimp only
  have lc : physicalL l M a r u=conj (axialLog (slope l M a r/(4*dr l M a r)) (l*r^2) (a/r) u) := by
    apply Complex.ext <;> simp [physicalL,axialLog,an]
  refine ⟨lc,?_,?_,?_⟩
  · unfold physicalH; rw [lc,map_sub]
    congr 1
    apply Complex.ext
    all_goals dsimp only [primitive,Complex.conj_re,Complex.conj_im]; rw [sa]
    · field_simp [hr.ne',sn]
    · rw [po]; field_simp [hr.ne',sn]
  · rw [coulombConnection_eq hl hM hr hu hd]
    apply Complex.ext
    all_goals dsimp only [connection,Complex.conj_re,Complex.conj_im]; rw [sa]
    · rw [po]; field_simp [hr.ne',sn]
    · field_simp [hr.ne',sn]
  · unfold physicalEnergy en
    rw [lc,Complex.normSq_conj,sa]
    field_simp [hr.ne']

end Gauge
end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
