module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalTorsion
public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionCovariance

/-! The actual normalized torsion as an angular Sobolev field, and its boost invariance. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {r k : ℕ} {J : X → DoubleNullJetData4} {R : Collar.Field X}

theorem History.physicalTorsion_rep (h : History P (r+1) J) (hk : 3≤k)
    (hJ : ∀ᶠ x in 𝓝 0,Einstein P k (J x)) (hR : Rep P r R) (c : Bool) :
    Rep P r (fun x z=>if c then (physicalTorsion (J x) (R x) z).1
      else (physicalTorsion (J x) (R x) z).2) := by
  let Ω : Collar.Field X:=fun x=>(J x).Ω₀
  let L : Collar.Field X:=fun x=>(J x).g22
  let M : Collar.Field X:=fun x=>(J x).g23
  let N : Collar.Field X:=fun x=>(J x).g33
  let U : Collar.Field X:=fun x=>(J x).b12
  let V : Collar.Field X:=fun x=>(J x).b13
  have hC := h.coeff.lower (r:=r) (by omega)
  have hU : Rep P r U := h.orders.b12.rep r (by omega)
  have hV : Rep P r V := h.orders.b13.rep r (by omega)
  have hlog : Rep P r (fun x z=>partialField (index c) Ω x z/Ω x z) :=
    (h.coeff.lapse.angular (h.coeff.lapse.diffFixed h.fixed.lapse) c).div hC.lapse hC.pos
  have hP₂ := ((hC.xx.mul hU).add (hC.xy.mul hV)).neg
  have hP₃ := ((hC.xy.mul hU).add (hC.yy.mul hV)).neg
  have hDen := hC.lapse.squared.scale 4
  have hp : Lower P (fun x z=>4*Ω x z^2) := hC.pos.sq.scale (by norm_num)
  cases c
  · apply (hR.mul ((hP₃.div hDen hp).add hlog)).congr
    apply near_iff.mpr
    filter_upwards [hJ] with x hx z hz
    have he := (hx.opticalChart hk).logD_eq hz.1 3
    change _=(physicalTorsion (J x) (R x) z).2
    simp only [physicalTorsion,Base.torsion]
    rw [he]
    simp [index,opticalBase,stage1P3,Ω,U,V,partialField]
  · apply (hR.mul ((hP₂.div hDen hp).add hlog)).congr
    apply near_iff.mpr
    filter_upwards [hJ] with x hx z hz
    have he := (hx.opticalChart hk).logD_eq hz.1 2
    change _=(physicalTorsion (J x) (R x) z).1
    simp only [physicalTorsion,Base.torsion]
    rw [he]
    simp [index,opticalBase,stage1P2,Ω,U,V,partialField]

lemma scaleUJet_logD_invariant {U : Set Vec4} {J : DoubleNullJetData4} {μ : ℝ}
    (hA : (opticalBase J).Chart U) (hμ : 0<μ) {z : Vec4} (hz : z∈U) (i : Fin 4) :
    (opticalBase (scaleUJetData4 μ J)).logD i z=(opticalBase J).logD i z := by
  have hQ : (opticalBase (scaleUJetData4 μ J)).q=fun w=>μ*(opticalBase J).q w := by
    funext w
    simp [Base.q,opticalBase,scaleUJetData4,mul_pow,Real.sq_sqrt hμ.le]
    ring
  rw [Base.logD,Base.logD,hQ,pderiv4_const_mul
    ((hA.cq.contDiffAt (hA.op.mem_nhds hz)).differentiableAt (by norm_num))]
  field_simp [hμ.ne',hA.nz hz]

theorem physicalTorsion_scaleU {U : Set Vec4} {J : DoubleNullJetData4} {μ : ℝ}
    (hA : (opticalBase J).Chart U) (hμ : 0<μ) {z : Vec4} (hz : z∈U) (R : Vec4 → ℝ) :
    physicalTorsion (scaleUJetData4 μ J) R z=physicalTorsion J R z := by
  apply Prod.ext
  · simp only [physicalTorsion,Base.torsion]
    rw [scaleUJet_logD_invariant hA hμ hz 2]
    simp only [stage1P2,opticalBase,scaleUJetData4,mul_pow,Real.sq_sqrt hμ.le]
    field_simp [hμ.ne',(hA.pos z hz).ne'] <;> ring
  · simp only [physicalTorsion,Base.torsion]
    rw [scaleUJet_logD_invariant hA hμ hz 3]
    simp only [stage1P3,opticalBase,scaleUJetData4,mul_pow,Real.sq_sqrt hμ.le]
    field_simp [hμ.ne',(hA.pos z hz).ne'] <;> ring

theorem physicalTorsion_injective_local {J K : DoubleNullJetData4} {z : Vec4} {R : Vec4 → ℝ}
    (h0 : J.Ω₀=ᶠ[𝓝 z] K.Ω₀)
    (h1 : J.g22 z=K.g22 z) (h2 : J.g23 z=K.g23 z) (h3 : J.g33 z=K.g33 z)
    (hr : R z≠0) (hΩ : J.Ω₀ z≠0) (hd : J.g22 z*J.g33 z-(J.g23 z)^2≠0)
    (he : physicalTorsion J R z=physicalTorsion K R z) :
    J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z := by
  have hQ : (opticalBase J).q=ᶠ[𝓝 z] (opticalBase K).q := h0.mono fun w hw=>by simp [Base.q,opticalBase,hw]
  have hlog (i : Fin 4) : (opticalBase J).logD i z=(opticalBase K).logD i z := by
    rw [Base.logD,Base.logD,pderiv4_eq_of_eventuallyEq hQ,hQ.eq_of_nhds]
  have e0 := h0.eq_of_nhds
  have hx : stage1P2 J z=stage1P2 K z := by
    have h := congrArg Prod.fst he
    simp only [physicalTorsion,Base.torsion] at h
    rw [hlog 2] at h
    have hh := add_right_cancel (mul_left_cancel₀ hr h)
    change _/(4*(J.Ω₀ z)^2)=_/(4*(K.Ω₀ z)^2) at hh
    rw [←e0] at hh
    field_simp [hΩ] at hh
    exact hh
  have hy : stage1P3 J z=stage1P3 K z := by
    have h := congrArg Prod.snd he
    simp only [physicalTorsion,Base.torsion] at h
    rw [hlog 3] at h
    have hh := add_right_cancel (mul_left_cancel₀ hr h)
    change _/(4*(J.Ω₀ z)^2)=_/(4*(K.Ω₀ z)^2) at hh
    rw [←e0] at hh
    field_simp [hΩ] at hh
    exact hh
  simp only [stage1P2,stage1P3,← h1,← h2,← h3] at hx hy
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination -J.g33 z*hx+J.g23 z*hy
  · linear_combination J.g23 z*hx-J.g22 z*hy

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
