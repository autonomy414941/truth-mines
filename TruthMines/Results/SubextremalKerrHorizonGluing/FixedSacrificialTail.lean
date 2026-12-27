module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialMovingTail
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalMotionCovariance

/-!
# A small fixed sacrificial tail with a full positive expanding entrance

The fixed amplitude is chosen once, uniformly on both charts, and
the data at the late affine entrance determine both optical terminal
conditions. All moving optical data remain Sobolev-smooth.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

def fixedTail (κ : ℝ) (c : Bool) (R S : Data X) (ε : ℝ) (x : X) :=
  sacMoving pack b κ c R S (ε,x)

structure FixedTail (κ ε : ℝ) (R S : Bool→Data X) : Prop where
  coeff : ∀ c,Coeff (sacPatch c) s (fun (_:X)=>sacLapse κ)
    (fun _=>sacAngular pack b c ε 0) (fun _=>sacAngular pack b c ε 1) (fun _=>sacAngular pack b c ε 2)
  rep : ∀ c,VRep (sacPatch c) s (fixedTail pack b κ c (R c) (S c) ε)
  solution : ∀ᶠ x in 𝓝 0,∀ c,RadiusMotion 17 21 20 (s+1) (sacLapse κ)
    (sacAngular pack b c ε 0) (sacAngular pack b c ε 1) (sacAngular pack b c ε 2)
    (sacTerminal (R c) (S c) x) (fixedTail pack b κ c (R c) (S c) ε x)
  lower : ∀ c,Lower (sacPatch c) (fun x z=>fixedTail pack b κ c (R c) (S c) ε x z 0)
  speed : ∀ c,CutLower c (fun x p=>fixedTail pack b κ c (R c) (S c) ε x (mkVec4 0 (35/2) p.1 p.2) 1)
  rawpos : ∀ c z,z∈cylH4 17 21→0<angularDet (sacRaw pack b c ε z)
  detderiv : ∀ c z,z∈cylH4 17 21→
    sacAngular pack b c ε 2 z*pderiv4 1 (sacAngular pack b c ε 0) z+
    sacAngular pack b c ε 0 z*pderiv4 1 (sacAngular pack b c ε 2) z-
    2*sacAngular pack b c ε 1 z*pderiv4 1 (sacAngular pack b c ε 1) z=0

theorem exists_fixedTail {κ : ℝ} (hκ : 0≤κ) {R S : Bool→Data X}
    (hR : ∀ c,CutRep c s (R c)) (hS : ∀ c,CutRep c s (S c))
    (hR₀ : ∀ c p,normSq2 p<4→R c 0 p=1) (hS₀ : ∀ c p,normSq2 p<4→S c 0 p=0) :
    ∃ (pack : WindowPack ℝ s 2) (ε : ℝ),0<ε ∧
      (∀ i,(pack.W i).EvenAmplitudes) ∧
      (∀ i,(pack.W i).center=18 ∨ (pack.W i).center=19) ∧ FixedTail pack b κ ε R S := by
  obtain ⟨W,hW,hamp⟩ := exists_sacrificial_windows s
  let pack := sacrificialPack W (fun c=>(hW c).2.1)
  have hb (i : Fin 2) : (pack.W i).A 0=0 ∧ (pack.W i).B 0=0 := (hW (i=1)).2.2.2.2.2
  have heven (i : Fin 2) : (pack.W i).EvenAmplitudes := (hW (i=1)).2.2.2.2.1
  have hcent (i : Fin 2) : (pack.W i).center=18 ∨ (pack.W i).center=19 := by
    change (W (i=1)).center=18 ∨ (W (i=1)).center=19
    rw [(hW _).2.1]
    cases (decide (i=1)) <;> simp [sacCenter]
  let g (x : X) : ℝ×X := (0,x)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  have h₀ : g 0=0 := rfl
  have hε : Tendsto (fun ε:ℝ=>(ε,(0:X))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hc (c : Bool) := hε.eventually ((sacMoving_coeff (X:=X) pack b hb hκ c).rebase hg h₀)
  have hrep (c : Bool) (i : Fin 2) := hε.eventually
    ((sacMoving_rep pack b hb hκ (hR c) (hS c) i).rebase hg h₀)
  have hsol (c : Bool) := hε.eventually
    (eventual_parameter_translation (sacMoving_solution pack b hb hκ (hR c) (hS c)) hg.continuous.continuousAt h₀)
  have hY (c : Bool) := sacMoving_base pack b hb hκ (hR c) (hS c) (hR₀ c) (hS₀ c)
  have hraw (c : Bool) := near_iff.mp (sacRaw_lower pack b hb c).pos
  have hdt (c : Bool) := sacAngular_det_deriv pack b hb c (sacLapse_rep (s:=s) κ c) (sacLapse_lower hκ c)
  obtain ⟨d,hd,hlo⟩ : ∃ d>0,∀ᶠ ε : ℝ in 𝓝 0,∀ c z,z∈(sacPatch c).face→
      d≤sacRadius pack b κ c ε z 0 := by
    choose δ hδ hδ' using fun c=>sacRadius_lower pack b hb hκ c
    let d:=min (δ true) (δ false)
    refine ⟨d,lt_min (hδ _) (hδ _),?_⟩
    filter_upwards [eventually_all.mpr (fun c=>near_iff.mp (hδ' c))] with ε hε c z hz
    exact (show d≤δ c by cases c; exact min_le_right _ _; exact min_le_left _ _).trans (hε c z hz)
  have hall : ∀ᶠ ε : ℝ in 𝓝 0,0<ε→FixedTail pack b κ ε R S := by
    filter_upwards [eventually_all.mpr hc,eventually_all.mpr (fun c=>eventually_all.mpr (hrep c)),
      eventually_all.mpr hsol,eventually_all.mpr hY,hlo,eventually_all.mpr hraw,eventually_all.mpr hdt,
      sacRadius_entrance pack b hκ hW hamp rfl] with ε hC hR' hS' hY' hL hD hT hh he
    obtain ⟨m,hm,hM⟩ := hh he
    have hC' (c : Bool) : Coeff (sacPatch c) s (fun (_:X)=>sacLapse κ)
        (fun _=>sacAngular pack b c ε 0) (fun _=>sacAngular pack b c ε 1)
        (fun _=>sacAngular pack b c ε 2) := by simpa [g] using hC c
    have hR'' (c : Bool) : VRep (sacPatch c) s (fixedTail pack b κ c (R c) (S c) ε) :=
      fun i=>by simpa [g,fixedTail] using hR' c i
    refine ⟨hC',hR'',?_,?_,?_,?_,hT⟩
    · exact eventually_all.mpr fun c=>by simpa [g,fixedTail] using hS' c
    · intro c
      apply ((hR'' c) 0).lower_of_base (by norm_num [sacPatch]) (d:=d/2) (half_pos hd)
      intro z hz
      change 2*(d/2)≤sacMoving pack b κ c (R c) (S c) (ε,0) z 0
      rw [hY' c z hz.1]
      linarith [hL c z hz]
    · intro c
      have hcut := ((hR'' c) 1).freeze (a:=fun _=>35/2) contDiff_const (by norm_num [sacPatch]) (sacPatch c) rfl
      have hmargin := hcut.lower_of_base (by norm_num [sacPatch]) hm (fun z hz=>by
        change 2*m≤fixedTail pack b κ c (R c) (S c) ε 0 (initSlice4 (35/2) z) 1
        rw [fixedTail,hY' c _ (by
          rw [initSlice4_eq_mkVec4]
          exact ⟨by norm_num,by simpa [angle,normSq2] using hz.1.2⟩),initSlice4_eq_mkVec4]
        exact hM c (angle z) hz.1.2)
      obtain ⟨a,ha,hA⟩ := hmargin
      refine ⟨a,ha,?_⟩
      filter_upwards [near_iff.mp hA] with x hx p hp
      have hz : mkVec4 0 (35/2) p.1 p.2∈(sacPatch c).face :=
        ⟨⟨by norm_num [sacPatch],by simpa [normSq2] using hp⟩,by simp⟩
      simpa [initSlice4_eq_mkVec4,angle] using hx _ hz
    · intro c z hz
      have hh := hD c (projH4 z) (Patch.project (P:=sacPatch c) hz)
      simpa [sacRaw_proj] using hh
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hall
  let ε:=r/2
  have hp : 0<ε := half_pos hr
  have he : ε∈Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    linarith [show ε=r/2 from rfl]
  exact ⟨pack,ε,hp,heven,hcent,hball he hp⟩

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
