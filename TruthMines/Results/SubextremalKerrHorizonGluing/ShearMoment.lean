module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FirstStageResponse

/-!
# The common differential of the first and second shear transports
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

def dSweep (J V : DoubleNullJetData4) (m : Fin 3 → Vec4 → ℝ) (i : Fin 3)
    (r s : Vec4 → ℝ) (z : Vec4) :=
  (∑ j, dA J V i j z * m j z) - 2 * J.Ω₀ z ^ 2 * s z - 4 * J.Ω₀ z * V.Ω₀ z * r z

lemma Arc.k (a : Arc κ o F J) (i : Fin 3) :
    Reading κ o κ (fun x => K (F x) i) (K J i) := by
  fin_cases i
  · exact a.k22
  · exact a.k23
  · exact a.k33

lemma Arc.shear (a : Arc κ o F J) (i : Fin 3) :
    Reading κ o (2*κ) (fun x => H (F x) i) (H J i) := by
  fin_cases i
  · exact a.h22
  · exact a.h23
  · exact a.h33

lemma Input.sweep (a : Input κ μ o F J V)
    {M : DoubleNullJetData4 → Fin 3 → Vec4 → ℝ} {d e : ℝ}
    (hm : ∀ i, Reading κ o e (fun x => M (F x) i) (M J i))
    (i : Fin 3) {G : Family} {r s : Vec4 → ℝ} (h : Pair κ μ o 0 d G r s) (he : κ+d = e) :
    Pair κ μ o 0 e (fun x => Pulse.sweep (F x) (M (F x)) i (G x))
      (fun z => -(2 * J.Ω₀ z ^ 2 * r z)) (dSweep J V (M J) i r s) := by
  have hl := Pair.sum fun j => ((a.matrix i j).lower (by decide : 0 ≤ 2)).nil_left
    (((hm j).pair μ).lower (by decide : 0 ≤ 3))
  have hr := ((((a.om.lapse_prod 2).lower (by decide : 0 ≤ 3)).mul h).reindex he)
  apply (hl.sub hr).congr
  · exact Eventually.of_forall fun _ => by simp
  · exact Eventually.of_forall fun z => by unfold dSweep; ring

def dAngular (J V : DoubleNullJetData4) (i : Fin 3) :=
  dR J V (tanPairA i) (tanPairB i)

lemma Profile.angular (h : Profile κ μ o 3 F J V) (ha : Admissible o J) (i : Fin 3) :
    Pair κ μ o 1 0 (fun x => angularR (F x) i) (angularR J i) (dAngular J V i) := by
  obtain ⟨hi,hj⟩ := Vacuum.pairs i
  exact (h.ricci ha (tanPairA i) (tanPairB i)).reindex (by simp [rate,hi,hj])

def firstDrive (J V W : DoubleNullJetData4) (i : Fin 3) :=
  dSweep J V (K J) i (angularR J.toStage1 i) (dAngular J.toStage1 W i)

def secondDrive (J V W : DoubleNullJetData4) (i : Fin 3) :=
  dSweep J V (H J) i (pderiv4 0 (angularR J.toStage4 i)) (pderiv4 0 (dAngular J.toStage4 W i))

theorem Input.measure_k {W : DoubleNullJetData4} (a : Input κ μ o F J V)
    (h : Profile κ μ o 3 (fun x => (F x).toStage1) J.toStage1 W) (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment κ (κ + μ) (pd 1 (fun x => K (F x) i)) z = firstDrive J V W i z := by
  have ha : Admissible o J.toStage1 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  have hs := a.sweep (M := K) a.k i ((h.angular ha i).lower (by decide : 0 ≤ 1)) (add_zero _)
  have he := ((a.k i).pair μ).deriv 1
  have hr := (he.reindex (e := κ) (by simp [rate])).reg
  have hv := hr.same hs.reg (Along.of_strip a.center
    (a.vac.mono fun _ hx z hz h₀ => hx.k hz h₀ i)) (κ+μ)
  filter_upwards [hv,hs.signal] with z hm hu h₀
  exact (hm h₀).trans hu

theorem Input.measure_h {W : DoubleNullJetData4} (a : Input κ μ o F J V)
    (h : Profile κ μ o 3 (fun x => (F x).toStage4) J.toStage4 W) (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment κ (2*κ + μ) (pd 1 (fun x => H (F x) i)) z = secondDrive J V W i z := by
  have ha : Admissible o J.toStage4 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  have hd := ((h.angular ha i).deriv 0).reindex (e := κ) (by simp [rate])
  have hs := a.sweep (M := H) a.shear i hd (by ring)
  have hr := (((a.shear i).pair μ).deriv 1).reg
  have hv := hr.same hs.reg (Along.of_strip a.center
    (a.vac.mono fun _ hx z hz h₀ => hx.shear hz h₀ i)) (2*κ+μ)
  filter_upwards [hv,hs.signal] with z hm hu h₀
  exact (hm h₀).trans hu


end TruthMines.SubextremalKerrHorizonGluing.Pulse
