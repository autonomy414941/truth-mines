module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialEntrance

/-!
# Smooth perturbed terminal optical data on the same sacrificial tail

The shear amplitude is selected away from zero only after building the
full two-parameter optical family. This keeps the strictly expanding
entrance while the terminal optical radius and speed vary.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Patch} {s : ℕ}
  {Ω L M N : Field X} {g : Y→X}

theorem Coeff.pullZero (h : Coeff P s Ω L M N) (hg : ContDiff ℝ ∞ g) (h₀ : g 0=0) :
    Coeff P s (fun y=>Ω (g y)) (fun y=>L (g y)) (fun y=>M (g y)) (fun y=>N (g y)) :=
  ⟨h.lapse.pullZero hg h₀,h.xx.pullZero hg h₀,h.xy.pullZero hg h₀,h.yy.pullZero hg h₀,
    h.dlapse.pullZero hg h₀,h.dxx.pullZero hg h₀,h.dxy.pullZero hg h₀,h.dyy.pullZero hg h₀,
    h.pos.pullZero hg.continuous.continuousAt h₀,h.elliptic.pullZero hg.continuous.continuousAt h₀,
    h.det.pullZero hg.continuous.continuousAt h₀⟩

theorem Coeff.rebase (h : Coeff P s Ω L M N) (hg : ContDiff ℝ ∞ g) (h₀ : g 0=0) :
    ∀ᶠ x in 𝓝 0,Coeff P s (fun y=>Ω (x+g y)) (fun y=>L (x+g y))
      (fun y=>M (x+g y)) (fun y=>N (x+g y)) := by
  have hp : ContinuousAt g 0 := hg.continuous.continuousAt
  filter_upwards [h.lapse.rebase hg h₀,h.xx.rebase hg h₀,h.xy.rebase hg h₀,h.yy.rebase hg h₀,
    h.dlapse.rebase hg h₀,h.dxx.rebase hg h₀,h.dxy.rebase hg h₀,h.dyy.rebase hg h₀,
    h.pos.rebase hp h₀,h.elliptic.rebase hp h₀,h.det.rebase hp h₀]
    with x hΩ hl hm hn hΩd hld hmd hnd hΩp hlp hdp
  exact ⟨hΩ,hl,hm,hn,hΩd,hld,hmd,hnd,hΩp,hlp,hdp⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

def sacTerminal (R S : Data X) (x : X) (z : Vec4) : Fin 2→ℝ :=
  ![R x (angle z),S x (angle z)]

lemma sacTerminal_rep {R S : Data X} {c : Bool}
    (hR : CutRep c s R) (hS : CutRep c s S) :
    VRep (sacPatch c) s (sacTerminal R S) := by
  intro i; fin_cases i
  · exact hR.slab (sacPatch c) rfl
  · exact hS.slab (sacPatch c) rfl

def sacMoving (κ : ℝ) (c : Bool) (R S : Data X) (εx : ℝ×X) : Vec4→Fin 2→ℝ :=
  backwardMotion (sacPatch c) 20 (sacLapse κ)
    (sacAngular pack b c εx.1 0) (sacAngular pack b c εx.1 1)
    (sacAngular pack b c εx.1 2) (sacTerminal R S εx.2)

theorem sacMoving_coeff (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    Coeff (sacPatch c) s (fun (_:ℝ×X)=>sacLapse κ)
      (fun x=>sacAngular pack b c x.1 0) (fun x=>sacAngular pack b c x.1 1)
      (fun x=>sacAngular pack b c x.1 2) :=
  (sacCoeff pack b h hκ c).pullZero (g:=Prod.fst) contDiff_fst rfl

theorem sacMoving_rep (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) {c : Bool} {R S : Data X}
    (hR : CutRep c s R) (hS : CutRep c s S) :
    VRep (sacPatch c) s (sacMoving pack b κ c R S) := by
  have hI : VRep (sacPatch c) s (fun x:ℝ×X=>sacTerminal R S x.2) :=
    fun i=>(sacTerminal_rep hR hS i).pullZero (g:=Prod.snd) contDiff_snd rfl
  exact backwardMotion_rep (sacMoving_coeff (X:=X) pack b h hκ c) hI (by norm_num [sacPatch])

theorem sacMoving_solution (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) {c : Bool} {R S : Data X}
    (hR : CutRep c s R) (hS : CutRep c s S) :
    ∀ᶠ x : ℝ×X in 𝓝 0,RadiusMotion 17 21 20 (s+1)
      (sacLapse κ) (sacAngular pack b c x.1 0) (sacAngular pack b c x.1 1)
      (sacAngular pack b c x.1 2) (sacTerminal R S x.2) (sacMoving pack b κ c R S x) := by
  have ht : Tendsto (Prod.fst:ℝ×X→ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have hu : Tendsto (Prod.snd:ℝ×X→X) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have hI (i : Fin 2) := (sacTerminal_rep hR hS i).smoothFixed (k:=s+1) (by omega)
    (fun x z=>by simp [sacTerminal,angle])
  filter_upwards [ht.eventually (sacRegular pack b h hκ c (k:=s+2) le_rfl),
    ht.eventually (sacPositive pack b h hκ c),hu.eventually (eventually_all.mpr hI)] with x hr hp hi
  exact backwardMotion_spec (sacPatch c) (r:=s+1) (by omega) (by norm_num [sacPatch])
    hr.1 (hr.2 0) (hr.2 1) (hr.2 2) (contDiffOn_pi.mpr hi) (fun _ _=>Real.exp_pos _) hp.2

lemma sacRadius_toMotion {κ : ℝ} {c : Bool} {ε : ℝ}
    (h : RadiusSolution 17 21 20 (s+1) (sacLapse κ) (sacAngular pack b c ε 0)
      (sacAngular pack b c ε 1) (sacAngular pack b c ε 2) (fun _=>1) (sacRadius pack b κ c ε)) :
    RadiusMotion 17 21 20 (s+1) (sacLapse κ) (sacAngular pack b c ε 0)
      (sacAngular pack b c ε 1) (sacAngular pack b c ε 2) (fun _=>![1,0]) (sacRadius pack b κ c ε) := by
  refine ⟨h.regular,h.projected,fun z hz ht=>?_,h.first,h.second⟩
  rw [h.terminal z hz ht]
  ext i; fin_cases i <;> simp [initialRadius]

theorem sacMoving_base (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) {c : Bool} {R S : Data X}
    (hR : CutRep c s R) (hS : CutRep c s S)
    (hR₀ : ∀ p,normSq2 p<4→R 0 p=1) (hS₀ : ∀ p,normSq2 p<4→S 0 p=0) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ z∈cylH4 17 21,
      sacMoving pack b κ c R S (ε,0) z=sacRadius pack b κ c ε z := by
  have hm : Tendsto (fun ε:ℝ=>(ε,(0:X))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hm.eventually (sacMoving_solution pack b h hκ hR hS),
    sacRadius_solution pack b h hκ c,sacRegular pack b h hκ c (k:=1) (by omega),
    sacPositive pack b h hκ c] with ε hM hY hReg hp
  intro z hz
  have hY' := sacRadius_toMotion pack b hY
  apply hM.coordinate_change (by omega) hY' (W:=cylH4 17 21) (isOpen_cylH4 _ _) Subset.rfl
    (T:=id) contDiffOn_id (fun _ hw=>hw) (fun _ hw=>projH4_mem_cylH4.mpr hw)
    (fun _ _=>rfl) (fun _ _ h=>h) (fun _ _=>rfl) (fun _ _ _=>rfl)
    (radiusMatrix_reg (r:=0) hReg.1 (hReg.2 0) (hReg.2 1) (hReg.2 2)
      (fun _ _=>Real.exp_pos _) hp.2).continuousOn (fun _ _=>⟨rfl,rfl⟩) ?_ hz
    (fun _ hu=>rayToZ4_mem_cylH4 (by norm_num) hu hz)
  intro w hw hw0 ht
  have hp : normSq2 (angle w)<4 := hw.2
  simp [sacTerminal,angle]
  exact ⟨hR₀ (angle w) hp,hS₀ (angle w) hp⟩

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
