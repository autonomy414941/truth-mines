module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpGauge

/-! The represented Sobolev vacuum history in the native exponential Killing coordinate. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch} {s : ℕ}
    {J : X→DoubleNullJetData4}

theorem History.generatorExp (h : History P s J) (hs : 9≤s) (hc : P.chart=Q.chart)
    {κ lam v : ℝ} (hκ : 0<κ) (hlam : 0<lam)
    (hf : MapsTo (neckV κ lam) (Ioo Q.lo Q.hi) (Ioo P.lo P.hi)) :
    History Q s (fun x=>generatorJet (neckV κ lam) (J x)) := by
  let f:=neckV κ lam
  let K:=fun x=>generatorJet f (J x)
  have hfs : ContDiff ℝ ∞ f := neckV_smooth κ lam
  have hfd (t : ℝ) : deriv f t=κ*f t := (neckV_deriv κ lam t).deriv
  have hp (t : ℝ) : 0<f t := mul_pos hlam (Real.exp_pos _)
  have hd (t : ℝ) : 0<deriv f t := by rw [hfd]; exact mul_pos hκ (hp t)
  have hds : ContDiff ℝ ∞ (deriv f) := by rw [show deriv f=(fun t=>κ*f t) from funext hfd]; exact contDiff_const.mul hfs
  have hsqrt : ContDiff ℝ ∞ (fun t=>Real.sqrt (deriv f t)) := hds.sqrt (fun t=>(hd t).ne')
  have hD : Rep Q s (fun (_:X) z=>deriv f (z 1)) :=
    Rep.scalar (a:=fun q:X×ℝ=>deriv f q.2) (hds.comp contDiff_snd)
  have hS : Rep Q s (fun (_:X) z=>Real.sqrt (deriv f (z 1))) :=
    Rep.scalar (a:=fun q:X×ℝ=>Real.sqrt (deriv f q.2)) (hsqrt.comp contDiff_snd)
  have hSp : Lower Q (fun (_:X) z=>Real.sqrt (deriv f (z 1))) := by
    refine ⟨Real.sqrt (κ*f Q.lo),Real.sqrt_pos.mpr (mul_pos hκ (hp _)),near_iff.mpr (Eventually.of_forall ?_)⟩
    intro x z hz
    change Real.sqrt (κ*f Q.lo)≤Real.sqrt (deriv f (z 1))
    rw [hfd]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hκ.le
    unfold f neckV
    apply mul_le_mul_of_nonneg_left _ hlam.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.1.1.1.le 20) hκ.le
  have h0 : Rep Q s (fun x=>(K x).Ω₀) := hS.mul (h.coeff.lapse.timeCompose hc hfs hf)
  have h1 : Rep Q s (fun x=>(K x).g22) := h.coeff.xx.timeCompose hc hfs hf
  have h2 : Rep Q s (fun x=>(K x).g23) := h.coeff.xy.timeCompose hc hfs hf
  have h3 : Rep Q s (fun x=>(K x).g33) := h.coeff.yy.timeCompose hc hfs hf
  have hSeed : Seed Q s (fun x=>(K x).Ω₀) (fun x=>(K x).g22) (fun x=>(K x).g23) (fun x=>(K x).g33) :=
    ⟨Order.of_rep h0 le_rfl (by omega),Order.of_rep h1 le_rfl (by omega),
      Order.of_rep h2 le_rfl (by omega),Order.of_rep h3 le_rfl (by omega),
      hSp.mul (h.coeff.pos.timeCompose hf),h.coeff.elliptic.timeCompose hf,h.coeff.det.timeCompose hf⟩
  have hFix : Invariant K := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x z
      simp only [K,generatorJet,generatorChange_proj,projH4_one]
      exact congrArg (fun a : ℝ=>Real.sqrt (deriv f (z 1))*a) (h.fixed.lapse x (generatorChange f z))
    · intro x z
      simp only [K,generatorJet,generatorChange_proj]
      exact h.fixed.xx x (generatorChange f z)
    · intro x z
      simp only [K,generatorJet,generatorChange_proj]
      exact h.fixed.xy x (generatorChange f z)
    · intro x z
      simp only [K,generatorJet,generatorChange_proj]
      exact h.fixed.yy x (generatorChange f z)
  have hC : Coeff Q s (fun x=>(K x).Ω₀) (fun x=>(K x).g22) (fun x=>(K x).g23) (fun x=>(K x).g33) := by
    have e0 : (fun x z=>(K x).Ω₀ (projH4 z))=(fun x=>(K x).Ω₀) :=
      funext fun x=>funext (hFix.lapse x)
    have e1 : (fun x z=>(K x).g22 (projH4 z))=(fun x=>(K x).g22) :=
      funext fun x=>funext (hFix.xx x)
    have e2 : (fun x z=>(K x).g23 (projH4 z))=(fun x=>(K x).g23) :=
      funext fun x=>funext (hFix.xy x)
    have e3 : (fun x z=>(K x).g33 (projH4 z))=(fun x=>(K x).g33) :=
      funext fun x=>funext (hFix.yy x)
    have h' := hSeed.projected
    rw [e0,e1,e2,e3] at h'
    exact h'
  exact ⟨hC,hFix,⟨hSeed,
    at_order (by omega : 1≤s) ((hD.lower (r:=s-1) (by omega)).mul ((h.orders.b12.rep (s-1) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 1≤s) ((hD.lower (r:=s-1) (by omega)).mul ((h.orders.b13.rep (s-1) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 2≤s) ((h.orders.k22.rep (s-2) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 2≤s) ((h.orders.k23.rep (s-2) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 2≤s) ((h.orders.k33.rep (s-2) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 2≤s) ((h.orders.w1.rep (s-2) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 3≤s) ((hD.lower (r:=s-3) (by omega)).mul ((h.orders.b22.rep (s-3) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 3≤s) ((hD.lower (r:=s-3) (by omega)).mul ((h.orders.b23.rep (s-3) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 4≤s) ((h.orders.h22.rep (s-4) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 4≤s) ((h.orders.h23.rep (s-4) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 4≤s) ((h.orders.h33.rep (s-4) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 4≤s) ((h.orders.w2.rep (s-4) (by omega)).timeCompose hc hfs hf),
    at_order (by omega : 5≤s) ((hD.lower (r:=s-5) (by omega)).mul ((h.orders.b32.rep (s-5) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 5≤s) ((hD.lower (r:=s-5) (by omega)).mul ((h.orders.b33.rep (s-5) (by omega)).timeCompose hc hfs hf)),
    at_order (by omega : 6≤s) ((h.orders.tau3.rep (s-6) (by omega)).timeCompose hc hfs hf)⟩⟩

lemma scaleUJet_one (J : DoubleNullJetData4) : scaleUJetData4 1 J=J := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [scaleUJetData4]

end TruthMines.SubextremalKerrHorizonGluing.Collar
