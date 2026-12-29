module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ReservoirAssembly
public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowBudgets

/-!
# Actual compact optical reservoir windows on both charts

Two zero-moment single windows per chart realize the signed
optical and scalar-potential residuals with one common positive
offset. Their intrinsic amplitudes are even and the quadrature
component is exactly zero in the source chart.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse Reservoir TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def reservoirCenter (o₁ o₂ : Bool→ℝ) (b : Bool) (j : Fin 2) :=
  (![o₁ b,o₂ b]:Fin 2→ℝ) j

theorem reservoir_windows {o₁ o₂ : Bool→ℝ} {m : ℝ}
    (hm₁ : ∀ b,potentialCoefficient (o₁ b)<m)
    (hm₂ : ∀ b,m<potentialCoefficient (o₂ b))
    {C V : Bool→Data X} (hC : ∀ b,CutRep b s (C b)) (hV : ∀ b,CutRep b s (V b))
    (hCe : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→C b x (halfTurn2 p)=C b x p)
    (hVe : ∀ b,∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→V b x (halfTurn2 p)=V b x p) :
    ∃ (L : ℝ) (R : Bool→Fin 2→SphereWindow X s),0<L ∧
      (∀ b j,(R b j).source=b ∧ (R b j).center=reservoirCenter o₁ o₂ b j ∧
        (R b j).f=Waveform.loop ∧ (R b j).g=Waveform.loop ∧ (R b j).EvenAmplitudes) ∧
      ∀ᶠ x in 𝓝 0,∀ b p,normSq2 p<4→
        (∀ j,(R b j).quadrature b x p=0) ∧
        (R b 0).costAt b x p+(R b 1).costAt b x p=leftWeight p^2*(L+C b x p) ∧
        (R b 0).potentialAt b x p+(R b 1).potentialAt b x p=
          leftWeight p^2*(m/costCoefficient*L+V b x p) := by
  obtain ⟨L,hL,hr⟩ := chart_reservoirs costCoefficient_pos hm₁ hm₂ hC hV hCe hVe
  choose A B hA hB hq he hb using hr
  have h (b : Bool) (j : Fin 2) :
      ∃ W : SphereWindow X s,W.source=b ∧
        W.pol=plus ∧ W.center=reservoirCenter o₁ o₂ b j ∧
        W.f=Waveform.loop ∧ W.g=Waveform.loop ∧ W.EvenAmplitudes ∧
        ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→
          W.amplitude b x p=(![A b,B b]:Fin 2→Data X) j x p ∧ W.quadrature b x p=0 := by
    let v := (![A b,B b]:Fin 2→Data X) j
    have hv : CutRep b s v := by fin_cases j; exact hA b; exact hB b
    have hvq (x : X) (p : Pt2) (hp : 7/2≤normSq2 p) : v x p=0 := by
      fin_cases j
      · exact (hq b x p (by linarith)).1
      · exact (hq b x p (by linarith)).2
    have hve : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→v x (halfTurn2 p)=v x p := by
      filter_upwards [he b] with x hx p hp
      fin_cases j
      · exact (hx p hp).1
      · exact (hx p hp).2
    exact SphereWindow.ofData plus (reservoirCenter o₁ o₂ b j) Waveform.loop Waveform.loop
      hv (CutRep.const 0) hvq (fun _ _ _=>rfl) hve (Eventually.of_forall fun _ _ _=>rfl)
  choose R hsrc hpol hcenter hf hg hEven hR using h
  refine ⟨L,R,hL,fun b j=>⟨hsrc b j,hcenter b j,hf b j,hg b j,hEven b j⟩,?_⟩
  have hR' := eventually_all.mpr (fun b=>eventually_all.mpr (hR b))
  filter_upwards [hR',eventually_all.mpr hb] with x hx hy b p hp
  have hzero (j : Fin 2) := (hx b j p hp).2
  have hAmp₀ : (R b 0).amplitude b x p=A b x p := (hx b 0 p hp).1
  have hAmp₁ : (R b 1).amplitude b x p=B b x p := (hx b 1 p hp).1
  have hcost (j : Fin 2) :
      (R b j).costAt b x p=costCoefficient*((R b j).amplitude b x p)^2 := by
    rw [SphereWindow.costAt,hf b j,hg b j,hzero j,Waveform.cost_mix,Waveform.bill]
    unfold costCoefficient
    ring
  have hpot (j : Fin 2) :
      (R b j).potentialAt b x p=potentialCoefficient (reservoirCenter o₁ o₂ b j)*((R b j).amplitude b x p)^2 := by
    rw [SphereWindow.potentialAt,hcenter b j,hf b j,hg b j,hzero j]
    unfold potentialCoefficient
    ring
  refine ⟨hzero,?_,?_⟩
  · rw [hcost,hcost,hAmp₀,hAmp₁,← mul_add]
    exact (hy b p hp).1
  · rw [hpot,hpot,hAmp₀,hAmp₁]
    exact (hy b p hp).2

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
