module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseExperiment

/-!
# Incident variations and linearity in the common control space

The first and second resonance experiments and their reference
combinations are curves in one solved nonlinear Banach-space
family. The transverse first variation is therefore linear in the
direction, even though the solved metric is not affine in it.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness Pulse

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Field X} {z : Vec4}

lemma variation_ray (hf : DifferentiableAt ℝ (Function.uncurry f) (0,z)) (w : X) :
    variation (fun t=>f (t•w)) z=fderiv ℝ (Function.uncurry f) (0,z) (w,0) := by
  have h₀ : HasDerivAt (fun t : ℝ=>(t•w,z)) (w,0) 0 := by
    simpa only [one_smul,id] using (((hasDerivAt_id (0:ℝ)).smul_const w).prodMk (hasDerivAt_const 0 z))
  have hf' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0,z)) ((0:ℝ)•w,z) := by
    simpa only [zero_smul] using hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt (0:ℝ) h₀
  have hL : DifferentiableAt ℝ (fun p : ℝ×Vec4=>(p.1•w,p.2)) (0,z) := by fun_prop
  have hk : DifferentiableAt ℝ (Function.uncurry fun t : ℝ=>f (t•w)) (0,z) := by
    exact hf'.differentiableAt.comp (0,z) hL
  exact (variation_spec hk).unique h

lemma variation_ray_add_smul (hf : DifferentiableAt ℝ (Function.uncurry f) (0,z))
    (u v : X) (t : ℝ) :
    variation (fun x=>f (x•(u+t•v))) z=
    variation (fun x=>f (x•u)) z+t*variation (fun x=>f (x•v)) z := by
  simp only [variation_ray hf]
  let L := fderiv ℝ (Function.uncurry f) (0,z)
  calc L (u+t•v,0)=L ((u,0)+t•(v,0)) := by congr 1; simp
    _=L (u,0)+t*L (v,0) := by rw [map_add,map_smul,smul_eq_mul]

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X →L[ℝ] Potentials (s+8))
variable {B : Correction.State X s→VacuumJetInitialData4} {a : ℝ}
variable (h : Incoming s c B) (ha : a∈Ioo (1/2:ℝ) (3/2)) (hs : 24≤s+1)

local instance stateSignalNormedSpace : NormedSpace ℝ (Correction.State X s) :=
  inferInstanceAs (NormedSpace ℝ (X × (((SphereEvenL2H (s+8) × SphereEvenL2H (s+8)) ×
    SphereEvenH (s+6)) × (SphereEvenL2H (s+8) × SphereEvenL2H (s+8)))))

def metricOf (J : DoubleNullJetData4) : Fin 3→Vec4→ℝ := triple J.g22 J.g23 J.g33

include h ha hs

theorem pulseFlow_metric_deriv (w : Correction.State X s) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    HasDerivAt (fun t : ℝ=>metricOf (pulseFlow b hb s c R B a (t•w)) i z)
      (angularDirection b hb s c R w i z) 0 := by
  apply (pulseMetric_deriv b hb s c R (by omega) w i hz).congr_of_eventuallyEq
  filter_upwards [(Collar.along w).eventually (pulseFlow_spec b hb s c R h ha 3 le_rfl hs).2,
    (Collar.along w).eventually (pulseMetric_proj (X:=X) b hb s c R)] with t ht hp
  fin_cases i
  · exact (ht.seed z).2.1.trans (hp 0 z)
  · exact (ht.seed z).2.2.1.trans (hp 1 z)
  · exact (ht.seed z).2.2.2.trans (hp 2 z)

theorem pulseFlow_lapse_deriv (w : Correction.State X s) (z : Vec4) :
    HasDerivAt (fun t : ℝ=>(pulseFlow b hb s c R B a (t•w)).Ω₀ z)
      (Real.exp (unitKerrKappa b/2*(z 1-1))*
        ((1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z))) 0 := by
  apply (pulseLapse_deriv b hb s c w z).congr_of_eventuallyEq
  filter_upwards [(Collar.along w).eventually (pulseFlow_spec b hb s c R h ha 3 le_rfl hs).2] with t ht
  exact (ht.seed z).1.trans (pulseLapse_proj b hb s c _ _)

theorem pulseFlow_metric_variation (w : Correction.State X s) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    variation (fun t=>metricOf (pulseFlow b hb s c R B a (t•w)) i) z=
      angularDirection b hb s c R w i z := by
  have hsp := pulseFlow_spec b hb s c R h ha 3 le_rfl hs
  have hp : ∀ᶠ x in 𝓝 0,∀ z∈strip,metricOf (pulseFlow b hb s c R B a x) i (projH4 z)=
      metricOf (pulseFlow b hb s c R B a x) i z := by
    filter_upwards [hsp.2] with x hx z hz'
    fin_cases i
    · exact (hx.proj z hz').2.1
    · exact (hx.proj z hz').2.2.1
    · exact (hx.proj z hz').2.2.2.1
  have he : Rep (Collar.center c) 2 (fun x=>metricOf (pulseFlow b hb s c R B a x) i) := by
    fin_cases i
    · exact hsp.1.orders.seed.xx.rep 2 (by omega)
    · exact hsp.1.orders.seed.xy.rep 2 (by omega)
    · exact hsp.1.orders.seed.yy.rep 2 (by omega)
  exact (variation_spec ((he.smoothStrip hp w z hz).differentiableAt (by norm_num))).unique
    (pulseFlow_metric_deriv b hb s c R h ha hs w i hz)

theorem pulseFlow_lapse_variation (w : Correction.State X s) {z : Vec4} (hz : z∈strip) :
    variation (fun t=>(pulseFlow b hb s c R B a (t•w)).Ω₀) z=
      Real.exp (unitKerrKappa b/2*(z 1-1))*
        ((1/2:ℝ)*Waveform.first (unitKerrKappa b) (z 1-1)*lapseAngular b hb s c w (angle z)) := by
  have hsp := pulseFlow_spec b hb s c R h ha 3 le_rfl hs
  have he := hsp.1.orders.seed.lapse.rep 2 (by omega)
  exact (variation_spec ((he.smoothStrip (hsp.2.mono fun _ hx q hq=>(hx.proj q hq).1)
    w z hz).differentiableAt (by norm_num))).unique (pulseFlow_lapse_deriv b hb s c R h ha hs w z)

theorem pulseFlow_K_linear (u v : Correction.State X s) (t : ℝ) (i : Fin 3) {z : Vec4} (hz : z∈strip) :
    variation (fun x=>K (pulseFlow b hb s c R B a (x•(u+t•v))) i) z=
    variation (fun x=>K (pulseFlow b hb s c R B a (x•u)) i) z+
      t*variation (fun x=>K (pulseFlow b hb s c R B a (x•v)) i) z := by
  have hsp := pulseFlow_spec b hb s c R h ha 3 le_rfl hs
  have hp : ∀ᶠ x in 𝓝 0,∀ z∈strip,K (pulseFlow b hb s c R B a x) i (projH4 z)=
      K (pulseFlow b hb s c R B a x) i z := by
    filter_upwards [hsp.2] with x hx z hz'
    fin_cases i
    · exact (hx.proj z hz').2.2.2.2.2.2.1
    · exact (hx.proj z hz').2.2.2.2.2.2.2.1
    · exact (hx.proj z hz').2.2.2.2.2.2.2.2.1
  have he : Rep (Collar.center c) 2 (fun x=>K (pulseFlow b hb s c R B a x) i) := by
    fin_cases i
    · exact hsp.1.orders.k22.rep 2 (by omega)
    · exact hsp.1.orders.k23.rep 2 (by omega)
    · exact hsp.1.orders.k33.rep 2 (by omega)
  exact @variation_ray_add_smul (Correction.State X s) inferInstance (stateSignalNormedSpace (X:=X) s)
    (fun x=>K (pulseFlow b hb s c R B a x) i) z
    ((he.parametric hp hz).differentiableAt (by norm_num)) u v t

end TruthMines.SubextremalKerrHorizonGluing.Correction
