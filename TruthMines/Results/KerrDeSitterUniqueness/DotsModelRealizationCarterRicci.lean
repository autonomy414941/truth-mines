/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterAlgebra
import Mathlib.Tactic
/-! Exact full off-shell Ricci of the separable Carter metric. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
open ScalarJet

theorem offshell_ricci (r u a xi Dr D1 D2 H H1 H2 kx ky vx vy : ℝ)
    (hs : sig r u a≠0) (hx : xi≠0) (hD : Dr≠0) (hH : H≠0)
    (hkx : kx≠0) (hky : ky≠0)
    (hvx : vx^2=kx^2*Dr) (hvy : vy^2=ky^2*H) (i j : CircularSlot) :
    let rJ := radialJet r vx kx D1
    let uJ := angularJet u vy ky H1
    let dJ := radPolyJet Dr D1 D2 vx kx
    let hJ := angPolyJet H H1 H2 vy ky
    let Q := baseJet a kx ky rJ uJ
    let G := cycJet a xi rJ uJ dJ hJ
    ricciJet (baseInv r u a kx ky) (cycInv r u a xi Dr H)
      (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) i j =
      expectedRicci r u a xi Dr D1 D2 H H1 H2 kx ky i j := by
  dsimp only
  let Q := baseJet a kx ky (radialJet r vx kx D1) (angularJet u vy ky H1)
  let G := cycJet a xi (radialJet r vx kx D1) (angularJet u vy ky H1)
    (radPolyJet Dr D1 D2 vx kx) (angPolyJet H H1 H2 vy ky)
  let s := cSigma r u a D1 H1 kx ky vx vy
  let IG := cycInv r u a xi Dr H
  let M := cFirst r u a xi Dr D1 H H1 vx vy
  let N := cSecond r u a xi Dr D1 D2 H H1 H2 kx ky vx vy
  let B := gramFrame r u a
  let C := gramFrameInv r u a
  let K := gramFrameMetricInv r u a xi Dr H
  have hSV : s.v=sig r u a := by change r*r+a^2*(u*u)=_; simp [sig,pow_two]
  have hs' : s.v≠0 := hSV.symm ▸ hs
  have hQ : conformalQJet s kx ky=Q := rfl
  have hIQ : conformalInv s.v kx ky=baseInv r u a kx ky := by rw [hSV]; rfl
  have hG : jetSym (G 0 0) (G 0 1) (G 1 1)=G := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  have hIG : sym2 (IG 0 0) (IG 0 1) (IG 1 1)=IG := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  have hdd : s.dd 0 1=s.dd 1 0 := by
    simp [s,cSigma,sigJ,radialJet,angularJet,ScalarJet.add,ScalarJet.mul,ScalarJet.sq,ScalarJet.const]
  have hM : jetFirst G=fun k=>gramCongruence B (M k) :=
    cycJet_first_frame r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx
  have hN : jetSecond G=fun k l=>gramCongruence B (N k l) :=
    cycJet_second_frame r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx
  have hBC : B*C=1 := gramFrame_mul_inv r u a hs
  have hInv : IG=C*K*Cᵀ := cycInv_frame r u a xi Dr H hs hx hD hH
  change ricciJet (baseInv r u a kx ky) IG (jetFirst Q) (jetFirst G)
    (jetSecond Q) (jetSecond G) i j=_
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have E := ricci_conformal_horizontal s (G 0 0) (G 0 1) (G 1 1) kx ky
        (IG 0 0) (IG 0 1) (IG 1 1) hs' hkx hky hdd i j
      dsimp only at E
      rw [hQ,hIQ,hG,hIG] at E
      rw [E,hInv,reducedHorizontal_frame s kx ky B C K G M N hBC hM hN]
      exact horizontal_formula r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy i j
    | inr j => rw [ricci_mixed_left]; rfl
  | inr i =>
    cases j with
    | inl j => rw [ricci_mixed_right]; rfl
    | inr j =>
      have E := ricci_conformal_cyclic s (G 0 0) (G 0 1) (G 1 1) kx ky
        (IG 0 0) (IG 0 1) (IG 1 1) hs' hkx hky i j
      dsimp only at E
      rw [hQ,hIQ,hG,hIG] at E
      rw [E,hInv,reducedCyclic_frame s kx ky B C K G M N hBC hM hN]
      change gramCongruence B (cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy) i j=_
      have F : cCyclic r u a xi Dr D1 D2 H H1 H2 kx ky vx vy =
          CExpected r u a xi Dr D1 D2 H H1 H2 := by
        ext l m
        exact cyclic_formula r u a xi Dr D1 D2 H H1 H2 kx ky vx vy hs hx hD hH hkx hky hvx hvy l m
      rw [F]
      exact expectedRicci_frame r u a xi Dr D1 D2 H H1 H2 kx ky i j

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
