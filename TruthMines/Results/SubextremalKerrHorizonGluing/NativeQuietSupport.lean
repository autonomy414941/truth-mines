module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietSecond

/-! Transfer true early affine support to the native Killing-time pulse. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)
variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem native_start_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool)
    {z : Vec4} (hz : z∈strip) (hEarly : z 1≤7/8) :
    (∀ i,variation (fun t=>K (shots (E.nativeHistory D C) w c t) i) z=0) ∧
      variation (fun t=>(shots (E.nativeHistory D C) w c t).w1) z=0 ∧
      ∀ i,variation (fun t=>Pulse.H (shots (E.nativeHistory D C) w c t) i) z=0 := by
  let F:=shots (E.affineHistory D C) w c
  let G:=shots (E.nativeHistory D C) w c
  let q:=generatorChange (killingTime (unitKerrKappa b)) z
  have hq : q∈quietAffine b :=
    ⟨⟨lt_trans (by norm_num) (Real.exp_pos _),Real.exp_lt_exp.mpr (by
      have hk:=unitKerrKappa_pos hb
      exact mul_lt_mul_of_pos_left (by linarith) hk)⟩,by simpa [q,generatorChange] using hz.2⟩
  have e:=E.native_experiment D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hK:=E.affine_K_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hW:=E.affine_w1_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hH:=E.affine_H_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hH33:=E.affine_H33_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  refine ⟨fun i=>?_,?_,fun i=>?_⟩
  · have he : SmoothStrip (fun t=>K (G t) i) := by
      fin_cases i
      · exact e.k22
      · exact e.k23
      · exact e.k33
    apply (variation_spec ((he z hz).differentiableAt (by norm_num))).unique
    fin_cases i
    · exact (hK 0).derivative hq
    · exact (hK 1).derivative hq
    · exact (hK 2).derivative hq
  · exact (variation_spec ((e.w1 z hz).differentiableAt (by norm_num))).unique (hW.derivative hq)
  · fin_cases i
    · exact (variation_spec ((e.h22 z hz).differentiableAt (by norm_num))).unique ((hH 0).derivative hq)
    · exact (variation_spec ((e.h23 z hz).differentiableAt (by norm_num))).unique ((hH 1).derivative hq)
    · exact (variation_spec ((e.h33 z hz).differentiableAt (by norm_num))).unique (hH33.derivative hq)

theorem native_supported (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    Supported (shots (E.nativeHistory D C) w c) :=
  ⟨fun z hz hz0 hq=>E.native_shift D C hM ha₁ hr₁ hμ ha ha0 hs w c hz hz0 hq,
    fun z hz _ hq=>let h:=E.native_start_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c hz hq
      ⟨h.1,h.2.1⟩⟩

local instance stateSignalNormedSpace : NormedSpace ℝ (Correction.State X s) :=
  inferInstanceAs (NormedSpace ℝ (X × (((SphereEvenL2H (s+8) × SphereEvenL2H (s+8)) ×
    SphereEvenH (s+6)) × (SphereEvenL2H (s+8) × SphereEvenL2H (s+8)))))

theorem native_K_linear (u v : State X s) (t : ℝ) (c : Bool) (i : Fin 3)
    {z : Vec4} (hz : z∈strip) :
    variation (fun x=>K (shots (E.nativeHistory D C) (u+t•v) c x) i) z=
      variation (fun x=>K (shots (E.nativeHistory D C) u c x) i) z+
      t*variation (fun x=>K (shots (E.nativeHistory D C) v c x) i) z := by
  have hsp := E.nativeHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  have hp : ∀ᶠ x in 𝓝 0,∀ z∈strip,K (E.nativeHistory D C x c) i (projH4 z)=
      K (E.nativeHistory D C x c) i z := by
    filter_upwards [hsp.2] with x hx z hz'
    fin_cases i
    · exact (hx.1 c).proj z hz' |>.2.2.2.2.2.2.1
    · exact (hx.1 c).proj z hz' |>.2.2.2.2.2.2.2.1
    · exact (hx.1 c).proj z hz' |>.2.2.2.2.2.2.2.2.1
  have he : Rep (Collar.center c) 2 (fun x=>K (E.nativeHistory D C x c) i) := by
    fin_cases i
    · exact (hsp.1 c).orders.k22.rep 2 (by omega)
    · exact (hsp.1 c).orders.k23.rep 2 (by omega)
    · exact (hsp.1 c).orders.k33.rep 2 (by omega)
  exact @variation_ray_add_smul (Correction.State X s) inferInstance (stateSignalNormedSpace (X:=X) (s:=s))
    (fun x=>K (E.nativeHistory D C x c) i) z
    ((he.parametric hp hz).differentiableAt (by norm_num)) u v t

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
