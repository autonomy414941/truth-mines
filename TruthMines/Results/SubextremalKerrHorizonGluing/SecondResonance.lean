module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FirstResonance

/-!
# Second resonance and transverse lapse
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## The first transverse lapse at the second resonance -/

section LapseMoment

variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

lemma Reading.bulk {G : Family} {d : ℝ} {f : Vec4 → ℝ}
    (h : Reading κ o d G f) (h₀ : o 0 = 0) (hc : Closed κ o G) {s g v : Vec4 → ℝ}
    {T : Family} {m : ℕ} (hT : Pair κ μ o m d T g v)
    (he : Along κ o (pd 1 G) T) (hn : d+μ ≠ 0) (hs : ∀ z, s z = v z / (d+μ)) :
    Pair κ μ o 3 d G f (fun z => s (projH4 z)) := by
  have hp := h.pair μ
  have hq := hp.transport hT he hc
  apply hp.extend h₀ h.proj
  filter_upwards [hq] with z hz hface
  rw [hs,eq_div_iff hn,mul_comm,hz hface]

lemma Arc.lapse_drive {W : DoubleNullJetData4} (a : Arc κ o F J)
    (h : Profile κ μ o 3 (fun x => (F x).toStage2) J.toStage2 W) :
    Pair κ μ o 1 κ (fun x z => 1/2 * R (F x).toStage2 0 1 z)
      (fun z => 1/2 * R J.toStage2 0 1 z) (fun z => 1/2 * dR J.toStage2 W 0 1 z) := by
  have hh : Admissible o J.toStage2 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  exact ((h.ricci hh 0 1).reindex (e := κ) (by simp [rate])).scale (1/2)

lemma Arc.lapse_eq (a : Arc κ o F J) :
    Along κ o (pd 1 (fun x => (F x).w1)) (fun x z => 1/2 * R (F x).toStage2 0 1 z) :=
  Along.of_strip a.center (a.vac.mono fun _ hx _ hz h₀ => hx.firstLapse hz h₀)

theorem Arc.lapse_terminal {W : DoubleNullJetData4} (a : Arc κ o F J)
    (h : Profile κ (-κ) o 3 (fun x => (F x).toStage2) J.toStage2 W) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      variation (fun x => (F x).w1) (boost κ (1/4) z) =
        variation (fun x => (F x).w1) (boost κ (-(1/4)) z) + 1/2 * dR J.toStage2 W 0 1 z :=
  (a.w1.pair (-κ)).extract (a.lapse_drive h) a.lapse_eq (add_neg_cancel _)

theorem Arc.third {b : ℝ} {hb : |b| < 1} {c : Bool} {W : DoubleNullJetData4}
    (a : Arc (unitKerrKappa b) o F (unitKerrVacJet b hb c))
    (h : Profile (unitKerrKappa b) (-2*unitKerrKappa b) o 3
      (fun x => (F x).toStage2) (unitKerrVacJet b hb c).toStage2 W)
    (hc : Closed (unitKerrKappa b) o (fun x => (F x).w1)) :
    Profile (unitKerrKappa b) (-2*unitKerrKappa b) o 3
      (fun x => (F x).toStage3) (unitKerrVacJet b hb c).toStage3
      (linStage3Step b hb c W) := by
  have he : unitKerrKappa b + -2*unitKerrKappa b = -unitKerrKappa b := by ring
  have hn := neg_ne_zero.mpr (unitKerrKappa_pos hb).ne'
  let f := fun z => 1/2 * dR (unitKerrVacJet b hb c).toStage2 W 0 1 z / (-unitKerrKappa b)
  have hw := a.w1.bulk a.center.face hc (a.lapse_drive h) a.lapse_eq
    (he.symm ▸ hn) (s := f) (by intro z; rw [he])
  have hw' := hw.response (v := (linStage3Step b hb c W).w1) (fun z => by
    simp only [linStage3Step,zero_mul,sub_zero]; rfl)
  exact ⟨h.lapse,h.g22,h.g23,h.g33,h.b12,h.b13,h.k22,h.k23,h.k33,hw',
    Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩

end LapseMoment

/-! ## The algebraic second shift on the pure shear channel -/

section SecondShiftMoment

variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

def bX (J W : DoubleNullJetData4) (z : Vec4) :=
  4 * J.Ω₀ z ^ 2 * dR J.toStage3 W 0 2 z + W.g22 z * J.b22 z + W.g23 z * J.b23 z

def bY (J W : DoubleNullJetData4) (z : Vec4) :=
  4 * J.Ω₀ z ^ 2 * dR J.toStage3 W 0 3 z + W.g23 z * J.b22 z + W.g33 z * J.b23 z

lemma Arc.secondShift (a : Arc κ o F J)
    (h : Profile κ μ o 3 (fun x => (F x).toStage3) J.toStage3 V)
    (hΩ : ∀ z, V.Ω₀ z = 0) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment κ (2*κ+μ) (fun x => (F x).b22) z =
        -(J.g33 z * bX J V z - J.g23 z * bY J V z) / (J.g22 z * J.g33 z - J.g23 z ^ 2) ∧
      moment κ (2*κ+μ) (fun x => (F x).b23) z =
        -(-J.g23 z * bX J V z + J.g22 z * bY J V z) / (J.g22 z * J.g33 z - J.g23 z ^ 2) := by
  have ha : Admissible o J.toStage3 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  have hl := ((h.lapse.lapse_prod 4).lower (by decide : 1 ≤ 3))
  have hr (i : Fin 4) (hi : i ≠ 0) :=
    (hl.mul ((h.ricci ha 0 i).reindex (e := κ) (by simp [rate,hi]))).neg.reindex
      (e := 2*κ) (by ring)
  have hx := a.b22.pair μ
  have hy := a.b23.pair μ
  have u := ((h.g22.mul hx).add (h.g23.mul hy)).reindex (zero_add _)
  have v := ((h.g23.mul hx).add (h.g33.mul hy)).reindex (zero_add _)
  have hu := u.identify (hr 2 (by decide))
    (Along.of_strip a.center (a.vac.mono fun _ ha _ hz h₀ => (ha.secondShift hz h₀).1))
  have hv := v.identify (hr 3 (by decide))
    (Along.of_strip a.center (a.vac.mono fun _ ha _ hz h₀ => (ha.secondShift hz h₀).2))
  filter_upwards [hu,hv,a.det_ne] with z ha hb hd h₀
  specialize ha h₀
  specialize hb h₀
  simp only [hΩ,mul_zero,zero_mul,zero_add,DoubleNullJetData4.toStage3] at ha hb
  refine solve_shift hd ?_ ?_
  · simp only [bX,dR,DoubleNullJetData4.toStage3]
    linear_combination ha
  · simp only [bY,dR,DoubleNullJetData4.toStage3]
    linear_combination hb

theorem Arc.fourth {b : ℝ} {hb : |b| < 1} {c : Bool}
    (a : Arc (unitKerrKappa b) o F (unitKerrVacJet b hb c))
    (h : Profile (unitKerrKappa b) μ o 3
      (fun x => (F x).toStage3) (unitKerrVacJet b hb c).toStage3 V)
    (hΩ : ∀ z, V.Ω₀ z = 0) :
    Profile (unitKerrKappa b) μ o 3
      (fun x => (F x).toStage4) (unitKerrVacJet b hb c).toStage4 (linStage4Step b hb c V) := by
  have hp := a.secondShift h hΩ
  have hx := (a.b22.pair μ).extend a.center.face a.b22.proj
    (hp.mono fun _ hz h₀ => (hz h₀).1)
  have hy := (a.b23.pair μ).extend a.center.face a.b23.proj
    (hp.mono fun _ hz h₀ => (hz h₀).2)
  exact ⟨h.lapse,h.g22,h.g23,h.g33,h.b12,h.b13,h.k22,h.k23,h.k33,h.w1,
    hx,hy,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩

end SecondShiftMoment

/-! ## The second resonance of a pure shear pulse -/

variable {b μ : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F : ℝ → DoubleNullJetData4} {V : DoubleNullJetData4}

lemma secondDrive_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (V : DoubleNullJetData4)
    (hΩ : ∀ z, V.Ω₀ z = 0) (z : Vec4) (i : Fin 3) :
    secondDrive (unitKerrVacJet b hb c) V V i (projH4 z) = linStage5SymRHS b hb c V z i := by
  simp only [secondDrive,dSweep,H,triple_at,dA,linStage5SymRHS,linStage2Mat4,
    angularR,dAngular,projH4_idem,hΩ,mul_zero,zero_mul,sub_zero]
  rfl

def cascade (b : ℝ) (hb : |b| < 1) (c : Bool) (V : DoubleNullJetData4) :=
  linStage4Step b hb c (linStage3Step b hb c
    (linStage2Step b hb c (linStage1Step (-2*unitKerrKappa b) b hb c V)))

/-- The intermediate first shear and lapse have no boundary contributions. -/
structure Quiet (κ : ℝ) (o : Vec4) (F : ℝ → DoubleNullJetData4) : Prop where
  k : ∀ i, Closed κ o (fun x => K (F x) i)
  w : Closed κ o (fun x => (F x).w1)

theorem Anchored.second_terminal
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) o F (unitKerrVacJet b hb c) V)
    (hΩ : ∀ z, V.Ω₀ z = 0) (hc : Quiet (unitKerrKappa b) o F) (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      variation (fun x => H (F x) i) (boost (unitKerrKappa b) (1/4) z) -
      variation (fun x => H (F x) i) (boost (unitKerrKappa b) (-(1/4)) z) =
        linStage5SymRHS b hb c (cascade b hb c V) z i := by
  have h₂ := a.second hc.k
  have h₃ := a.third h₂ hc.w
  have h₄ := a.fourth h₃ hΩ
  have he : 2 * unitKerrKappa b + -2*unitKerrKappa b = 0 := by ring
  filter_upwards [a.measure_h h₄ i,(a.shear i).reg.near] with z hz hr h₀
  specialize hz h₀
  rw [he] at hz
  have hd : ∀ z, (cascade b hb c V).Ω₀ z = 0 := hΩ
  rw [terminal (n := 2) hr h₀,add_sub_cancel_left,hz,
    ← secondDrive_eq b hb c _ hd,projH4_eq_self h₀]
  rfl

theorem second_pointwise {p : Pt2} {x y w : Pt2 → ℝ}
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) (slicePt4 p) F
      (unitKerrVacJet b hb c) (pSubInitJet b x y w))
    (hc : Quiet (unitKerrKappa b) (slicePt4 p) F) (i : Fin 3) :
    variation (fun r => H (F r) i) (boost (unitKerrKappa b) (1/4) (slicePt4 p)) -
    variation (fun r => H (F r) i) (boost (unitKerrKappa b) (-(1/4)) (slicePt4 p)) =
      kerrF5Pointwise b hb c x y w i p :=
  (a.second_terminal (fun _ => rfl) hc i).self_of_nhds (slicePt4_zero p)

end TruthMines.SubextremalKerrHorizonGluing.Pulse
