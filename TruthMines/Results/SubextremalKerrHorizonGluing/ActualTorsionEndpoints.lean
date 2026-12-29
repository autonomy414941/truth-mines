module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralExactControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalizedShift
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullTransportIdentity

/-!
# Actual vacuum shifts and integrated torsion endpoints

The stage-one shift of every classical vacuum jet, on any open
generator interval, satisfies the exact intrinsic torsion
primitive. Integrating it gives the physical shift endpoint;
no separately assumed first-order transport is required.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Pulse Optics Polarization TruthMines.BlackHoleUniqueness

variable {P : Patch} {s : ℕ} {J : DoubleNullJetData4}

lemma Einstein.opticalChart (h : Einstein P s J) (hs : 3≤s) :
    (opticalBase J).Chart (cylH4 P.lo P.hi) := by
  let hc := h.cd.of_le (show 2≤s by omega)
  exact ⟨isOpen_cylH4 _ _,hc.hΩ₀,hc.hg22,hc.hg23,hc.hg33,h.lapse,h.det,
    fun z hz=>⟨(h.proj z hz).1,(h.proj z hz).2.1,(h.proj z hz).2.2.1,(h.proj z hz).2.2.2.1⟩⟩

theorem Einstein.shiftODE (h : Einstein P s J) (hs : 3≤s)
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi) (hz0 : z 0=0) :
    let A := opticalBase J
    pderiv4 1 (stage1P2 J) z=A.drift z*stage1P2 J z-
      4*A.Ω z^2*ricci4 (jetDoubleNullMetric4 A.jet) z 1 2 ∧
    pderiv4 1 (stage1P3 J) z=A.drift z*stage1P3 J z-
      4*A.Ω z^2*ricci4 (jetDoubleNullMetric4 A.jet) z 1 3 := by
  let A := opticalBase J
  have hc := h.cd.of_le (show 2≤s by omega)
  have hr (i : Fin 4) (hi : i≠0) : ricci4 (jetDoubleNullMetric4 J.toStage1) z 1 i=0 := by
    have h₂ := ricci4_jet_toStage2_sub_toStage1 hc h.lapse h.xx h.det hz hz0 (μ:=1) (ν:=i) (by decide) hi
    have h₃ := (ricci4_jet_toStage3_sub_toStage2 hc h.lapse h.xx h.det hz hz0).1 (μ:=1) (ν:=i) (by decide) hi
    have h₄ := ricci4_jet_sub_toStage3 hc h.lapse h.xx h.det hz hz0 1 i
    simp [stage2RicOp,hi] at h₂ h₄
    linarith [h₂,h₃,h₄,h.ricci z hz hz0 1 i]
  obtain ⟨_,hx,hy⟩ := ricci4_jet_toStage1_sub_toStage0 hc h.lapse h.xx h.det hz hz0
  have hd : -2*pderiv4 1 J.Ω₀ z/J.Ω₀ z+
      (J.g33 z*pderiv4 1 J.g22 z+J.g22 z*pderiv4 1 J.g33 z-2*J.g23 z*pderiv4 1 J.g23 z)/
        (2*(J.g22 z*J.g33 z-(J.g23 z)^2))= -A.drift z := by
    unfold A opticalBase Base.drift Base.det
    ring
  have hn := (h.lapse z hz).ne'
  rw [hr 2 (by decide),hd] at hx
  rw [hr 3 (by decide),hd] at hy
  have hA : A.jet=J.toStage0 := rfl
  change pderiv4 1 (stage1P2 J) z=A.drift z*stage1P2 J z-
      4*A.Ω z^2*ricci4 (jetDoubleNullMetric4 A.jet) z 1 2 ∧ _
  rw [hA]
  change _=A.drift z*stage1P2 J z-4*J.Ω₀ z^2*ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 2 ∧ _
  field_simp [hn] at hx hy
  constructor
  · linarith only [hx]
  · change pderiv4 1 (stage1P3 J) z=A.drift z*stage1P3 J z-4*J.Ω₀ z^2*ricci4 (jetDoubleNullMetric4 J.toStage0) z 1 3
    linarith only [hy]

lemma Einstein.shift_diff (h : Einstein P s J) (hs : 3≤s)
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi) :
    DifferentiableAt ℝ (stage1P2 J) z ∧ DifferentiableAt ℝ (stage1P3 J) z := by
  have hD {f : Vec4→ℝ} (hf : ContDiffOn ℝ ((s:ℕ∞):WithTop ℕ∞) f (cylH4 P.lo P.hi)) :=
    (hf.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz)).differentiableAt (by norm_cast; omega)
  exact ⟨((hD h.cd.hg22).fun_mul (hD h.cd.hb12) |>.add ((hD h.cd.hg23).fun_mul (hD h.cd.hb13))).neg,
    ((hD h.cd.hg23).fun_mul (hD h.cd.hb12) |>.add ((hD h.cd.hg33).fun_mul (hD h.cd.hb13))).neg⟩

theorem Einstein.torsion_derivative (h : Einstein P s J) (hs : 3≤s)
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi) (hz0 : z 0=0)
    {r : Vec4→ℝ} (hr : DifferentiableAt ℝ r z)
    (hvr : pderiv4 1 r z=r z*(opticalBase J).tr 1 z) :
    let A := opticalBase J
    pderiv4 1 (A.torsion r 2 (stage1P2 J)) z=Base.intrinsicForce A r 2 z ∧
    pderiv4 1 (A.torsion r 3 (stage1P3 J)) z=Base.intrinsicForce A r 3 z := by
  let A := opticalBase J
  have hA := h.opticalChart hs
  obtain ⟨hx,hy⟩ := h.shiftODE hs hz hz0
  obtain ⟨hPx,hPy⟩ := h.shift_diff hs hz
  obtain ⟨hGx,hGy⟩ := hA.gradient_eq_force hz r
  exact ⟨(hA.transport hz 2 (A.xx 1) (A.yx 1) (hA.ricci_x hz) hPx hr hvr hx).trans hGx,
    (hA.transport hz 3 (A.xy 1) (A.yy 1) (hA.ricci_y hz) hPy hr hvr hy).trans hGy⟩

lemma Einstein.torsion_diff (h : Einstein P s J) (hs : 3≤s)
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi) {r : Vec4→ℝ} (hr : DifferentiableAt ℝ r z) :
    let A := opticalBase J
    DifferentiableAt ℝ (A.torsion r 2 (stage1P2 J)) z ∧
      DifferentiableAt ℝ (A.torsion r 3 (stage1P3 J)) z := by
  let A := opticalBase J
  have hA := h.opticalChart hs
  have hd := (hA.cd.contDiffAt (hA.op.mem_nhds hz)).differentiableAt (by norm_num)
  have hn := mul_ne_zero (by norm_num : (4:ℝ)≠0) (pow_ne_zero 2 (hA.pos z hz).ne')
  obtain ⟨hx,hy⟩ := h.shift_diff hs hz
  exact ⟨hr.fun_mul ((diffAt_div4 hx ((hd.pow 2).const_mul 4) hn).fun_add (hA.diff hz 2).1),
    hr.fun_mul ((diffAt_div4 hy ((hd.pow 2).const_mul 4) hn).fun_add (hA.diff hz 3).1)⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
