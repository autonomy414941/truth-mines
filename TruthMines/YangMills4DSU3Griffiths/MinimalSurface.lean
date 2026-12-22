module

public import TruthMines.YangMills4DSU3Griffiths.MinimalSurfaceBox

/-!
# Periodic 4D Torus Embedding `(ℤ / M ℤ)⁴` and Unconditional Global `ℤ₃` Minimal-Surface Uniqueness

Embeds the certified 62-link simple closed loop `C_4^(3)` (`witnessLoop M`) and its 56-plaquette
`ℤ₃` minimal spanning surface `Σ_4^(3)` (`sigmaTorus M`) into the periodic 4D hypercubic torus
`Site4D M = (ℤ / M ℤ)⁴`, proving:

1. `isSimpleClosedLoop_witnessLoop`: for all `M ≥ 8`, `witnessLoop M` is a non-self-intersecting
   simple closed lattice loop (`IsSimpleClosedLoop (witnessLoop M)`).
2. `minimal_z3_surface_unique`: for all `M ≥ 63`, every `ℤ₃` 2-chain `S : Plaquette4D M → ZMod 3`
   whose torus boundary cancels the `ℤ₃` flux of `witnessLoop M` satisfies
   `56 ≤ #{p | S p ≠ 0}`, with equality `≤ 56` uniquely at `S = sigmaTorus M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open Finset
open scoped BigOperators

/-! ## Section 1: Finite-Box Incidence Duality & Embedding `B_{4,4} ↪ (ℤ / M ℤ)⁴` -/

/-- Auxiliary Boolean membership check `(pa, c) ∈ pcs`. -/
def memPlaqCoeffB (pa : BoxAddr) (c : F3) (pcs : List (BoxAddr × F3)) : Bool :=
  pcs.any fun pc => BoxAddr.beq pc.1 pa && F3.beq pc.2 c

/-- Auxiliary Boolean membership check `(ea, b) ∈ sts`. -/
def memBoxStepB (ea : BoxAddr) (b : Bool) (sts : List BoxStep) : Bool :=
  sts.any fun st => BoxAddr.beq st.1 ea && Bool.beq st.2 b

/-- Kernel-checked (`:= rfl`) forward incidence check on all valid box plaquettes `pa`. -/
theorem cert_box_plaq_to_link_incidence :
    Grid5.allBox 6 (fun pa _ =>
      !isValidPlaqAddr pa ||
      (listNodupB ((boxPlaqWord pa true).map Prod.fst) &&
       ((boxPlaqWord pa true).all fun st =>
         isValidLinkAddr st.1 &&
         memPlaqCoeffB pa (if st.2 then .z1 else .z2) (linkIncidentPlaqs st.1))))
      sigmaGrid = true :=
  rfl

/-- Kernel-checked (`:= rfl`) backward incidence check on all valid box links `ea`. -/
theorem cert_box_link_to_plaq_incidence :
    Grid5.allBox 4 (fun ea _ =>
      !isValidLinkAddr ea ||
      (listNodupB ((linkIncidentPlaqs ea).map Prod.fst) &&
       ((linkIncidentPlaqs ea).all fun pc =>
         isValidPlaqAddr pc.1 &&
         F3.isNz pc.2 &&
         memBoxStepB ea (F3.beq pc.2 .z1) (boxPlaqWord pc.1 true))))
      cFluxGrid = true :=
  rfl

/-- Kernel-checked (`:= rfl`) match between `cFluxGrid` and `witnessLoopBoxIds` link flux. -/
theorem cert_cFluxGrid_eq_witnessLoopBox :
    Grid5.allBox 4 (fun ea cf =>
      !isValidLinkAddr ea ||
      F3.beq cf
        ((witnessLoopBoxIds.map fun st =>
          if BoxAddr.beq st.1 ea then (if st.2 then F3.z1 else F3.z2) else F3.z0).foldr
          F3.add .z0))
      cFluxGrid = true :=
  rfl

/-- Kernel-checked (`:= rfl`) consistency of `sigmaBoxEntries` orientation flag and `F3` sign. -/
theorem cert_sigmaBoxEntries_orient_match :
    (sigmaBoxEntries.all fun e => F3.beq e.2.2 (if e.2.1 then .z1 else .z2)) = true :=
  rfl

theorem planeDirs_lt (s : ℕ) : (planeDirs s).1 < (planeDirs s).2 ∧ (planeDirs s).2 < 4 := by
  rcases s with _ | _ | _ | _ | _ | n <;> simp [planeDirs]

theorem planeDirs_inj {s t : ℕ} (hs : s < 6) (ht : t < 6)
    (h1 : (planeDirs s).1 = (planeDirs t).1) (h2 : (planeDirs s).2 = (planeDirs t).2) :
    s = t := by
  match s, t with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp [planeDirs] at h1 h2
  | _ + 6, _ => omega
  | _, _ + 6 => omega

/-- Plane slot index `0..5` for `μ < ν < 4`. -/
def planeSlotOf (μ ν : Fin 4) : ℕ :=
  (encodePlane μ.val ν.val).1

theorem planeSlotOf_lt_six (μ ν : Fin 4) : planeSlotOf μ ν < 6 := by
  fin_cases μ <;> fin_cases ν <;> decide

theorem planeDirs_planeSlotOf {μ ν : Fin 4} (h : μ < ν) :
    planeDirs (planeSlotOf μ ν) = (μ.val, ν.val) := by
  fin_cases μ <;> fin_cases ν <;> simp [Fin.lt_def] at h <;> rfl

/-- Embeds a `BoxAddr`'s 4 coordinates `(x0, x1, x2, x3)` into `Site4D M = Fin 4 → ZMod M`. -/
def embedBoxSite (M : ℕ) (a : BoxAddr) : Site4D M :=
  fun d => (a.coord d.val : ZMod M)

theorem embedBoxSite_mk_s (M : ℕ) (a : BoxAddr) (newS : ℕ) :
    embedBoxSite M ⟨a.x0, a.x1, a.x2, a.x3, newS⟩ = embedBoxSite M a := by
  funext d; fin_cases d <;> rfl

theorem BoxAddr.shift_s (a : BoxAddr) (d newS : ℕ) :
    (a.shift d newS).s = newS := by
  unfold BoxAddr.shift; split <;> rfl

/-- Embeds a `BoxAddr` link (`s < 4`) into `Link4D M`. -/
def embedBoxLink (M : ℕ) (ea : BoxAddr) : Link4D M :=
  (embedBoxSite M ea, ⟨ea.s % 4, Nat.mod_lt _ (by decide)⟩)

/-- Embeds an oriented box step into `OrientedLink4D M`. -/
def embedBoxStep (M : ℕ) (st : BoxStep) : OrientedLink4D M :=
  (embedBoxLink M st.1, st.2)

/-- Embeds a `BoxAddr` plaquette (`s < 6`) into `Plaquette4D M`. -/
def embedBoxPlaq (M : ℕ) (pa : BoxAddr) : Plaquette4D M :=
  ⟨(embedBoxSite M pa,
    ⟨(planeDirs pa.s).1, lt_trans (planeDirs_lt pa.s).1 (planeDirs_lt pa.s).2⟩,
    ⟨(planeDirs pa.s).2, (planeDirs_lt pa.s).2⟩),
   (planeDirs_lt pa.s).1⟩

/-- The 62-link simple closed `SU(3)` witness loop `C_4^(3)` on `(ℤ / M ℤ)⁴`. -/
def witnessLoop (M : ℕ) : List (OrientedLink4D M) :=
  witnessLoopBoxIds.map (embedBoxStep M)

/-- Oriented 4-link boundary word of an elementary torus plaquette `p : Plaquette4D M`. -/
def plaquetteWord {M : ℕ} (p : Plaquette4D M) (fwd : Bool) : List (OrientedLink4D M) :=
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  if fwd then
    [((x, μ), true), ((shiftSite x μ, ν), true),
     ((shiftSite x ν, μ), false), ((x, ν), false)]
  else
    [((x, ν), true), ((shiftSite x ν, μ), true),
     ((shiftSite x μ, ν), false), ((x, μ), false)]

theorem loopHolonomy_plaquetteWord_true {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) :
    loopHolonomy U (plaquetteWord p true) = plaquetteHolonomy U p := by
  simp [plaquetteWord, loopHolonomy, stepHolonomy, plaquetteHolonomy,
    Core.MeasureTheory.GaugeTheory.plaquetteHolonomy, mul_assoc]

theorem loopHolonomy_plaquetteWord_false {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) :
    loopHolonomy U (plaquetteWord p false) = (plaquetteHolonomy U p)⁻¹ := by
  simp only [plaquetteWord, Bool.false_eq_true, ↓reduceIte, loopHolonomy, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, stepHolonomy, plaquetteHolonomy,
    Core.MeasureTheory.GaugeTheory.plaquetteHolonomy]
  group

theorem embedBoxSite_shift (M : ℕ) (a : BoxAddr) {d : ℕ} (hd : d < 4) (newS : ℕ) :
    embedBoxSite M (a.shift d newS) = shiftSite (embedBoxSite M a) ⟨d, hd⟩ := by
  funext ν
  match d with
  | 0 => fin_cases ν <;> simp [embedBoxSite, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite,
      BoxAddr.shift, BoxAddr.coord, Nat.cast_add]
  | 1 => fin_cases ν <;> simp [embedBoxSite, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite,
      BoxAddr.shift, BoxAddr.coord, Nat.cast_add]
  | 2 => fin_cases ν <;> simp [embedBoxSite, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite,
      BoxAddr.shift, BoxAddr.coord, Nat.cast_add]
  | 3 => fin_cases ν <;> simp [embedBoxSite, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite,
      BoxAddr.shift, BoxAddr.coord, Nat.cast_add]
  | _ + 4 => omega

theorem embedBoxPlaq_word (M : ℕ) (pa : BoxAddr) (fwd : Bool) :
    (boxPlaqWord pa fwd).map (embedBoxStep M) = plaquetteWord (embedBoxPlaq M pa) fwd := by
  have hlt := planeDirs_lt pa.s
  have hμ : (planeDirs pa.s).1 < 4 := lt_trans hlt.1 hlt.2
  have hν : (planeDirs pa.s).2 < 4 := hlt.2
  have hmμ : (planeDirs pa.s).1 % 4 = (planeDirs pa.s).1 := Nat.mod_eq_of_lt hμ
  have hmν : (planeDirs pa.s).2 % 4 = (planeDirs pa.s).2 := Nat.mod_eq_of_lt hν
  cases fwd <;>
    simp [boxPlaqWord, plaquetteWord, embedBoxPlaq, embedBoxStep, embedBoxLink,
      embedBoxSite_shift M pa hμ, embedBoxSite_shift M pa hν, hmμ, hmν,
      embedBoxSite_mk_s, BoxAddr.shift_s]

theorem embedBoxSite_coords_eq {M : ℕ} (hM : 8 ≤ M) {a b : BoxAddr}
    (ha : a.x0 < 8 ∧ a.x1 < 8 ∧ a.x2 < 8 ∧ a.x3 < 8)
    (hb : b.x0 < 8 ∧ b.x1 < 8 ∧ b.x2 < 8 ∧ b.x3 < 8)
    (heq : embedBoxSite M a = embedBoxSite M b) :
    a.x0 = b.x0 ∧ a.x1 = b.x1 ∧ a.x2 = b.x2 ∧ a.x3 = b.x3 := by
  have hcoord : ∀ (d : Fin 4) (ka kb : ℕ), ka < 8 → kb < 8 →
      (ka : ZMod M) = (kb : ZMod M) → ka = kb := by
    intro _ ka kb hka hkb hcast
    have : NeZero M := ⟨by omega⟩
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  dsimp [embedBoxSite, BoxAddr.coord] at h0 h1 h2 h3
  exact ⟨hcoord 0 _ _ ha.1 hb.1 h0, hcoord 1 _ _ ha.2.1 hb.2.1 h1,
    hcoord 2 _ _ ha.2.2.1 hb.2.2.1 h2, hcoord 3 _ _ ha.2.2.2 hb.2.2.2 h3⟩

theorem embedBoxLink_inj {M : ℕ} (hM : 8 ≤ M) {a b : BoxAddr}
    (ha : isValidLinkAddr a = true) (hb : isValidLinkAddr b = true)
    (heq : embedBoxLink M a = embedBoxLink M b) :
    a = b := by
  rcases isValidLinkAddr_bounds ha with ⟨ha0, ha1, ha2, ha3, has, _⟩
  rcases isValidLinkAddr_bounds hb with ⟨hb0, hb1, hb2, hb3, hbs, _⟩
  have hsite : embedBoxSite M a = embedBoxSite M b := congrArg Prod.fst heq
  have hdir : a.s % 4 = b.s % 4 := congrArg (fun e => e.2.val) heq
  rw [Nat.mod_eq_of_lt has, Nat.mod_eq_of_lt hbs] at hdir
  obtain ⟨e0, e1, e2, e3⟩ := embedBoxSite_coords_eq hM
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩ hsite
  cases a; cases b
  dsimp at e0 e1 e2 e3 hdir
  subst e0 e1 e2 e3 hdir; rfl

theorem embedBoxPlaq_inj {M : ℕ} (hM : 8 ≤ M) {a b : BoxAddr}
    (ha : a.x0 < 8 ∧ a.x1 < 8 ∧ a.x2 < 8 ∧ a.x3 < 8 ∧ a.s < 6)
    (hb : b.x0 < 8 ∧ b.x1 < 8 ∧ b.x2 < 8 ∧ b.x3 < 8 ∧ b.s < 6)
    (heq : embedBoxPlaq M a = embedBoxPlaq M b) :
    a = b := by
  have hsite : embedBoxSite M a = embedBoxSite M b := congrArg (fun p => p.1.1) heq
  have hp1 : (planeDirs a.s).1 = (planeDirs b.s).1 := congrArg (fun p => p.1.2.1.val) heq
  have hp2 : (planeDirs a.s).2 = (planeDirs b.s).2 := congrArg (fun p => p.1.2.2.val) heq
  have hs : a.s = b.s := planeDirs_inj ha.2.2.2.2 hb.2.2.2.2 hp1 hp2
  obtain ⟨e0, e1, e2, e3⟩ := embedBoxSite_coords_eq hM
    ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩ hsite
  cases a; cases b
  dsimp at e0 e1 e2 e3 hs
  subst e0 e1 e2 e3 hs; rfl

/-! ## Section 2: Simplicity of `witnessLoop M` and Exact Torus Boundary of `sigmaTorus M` -/

theorem startSite_embedBoxStep (M : ℕ) {st : BoxStep} (hs : st.1.s < 4) :
    startSite (embedBoxStep M st) = embedBoxSite M (boxStepStart st) := by
  rcases st with ⟨ea, b⟩
  dsimp at hs
  have hm : ea.s % 4 = ea.s := Nat.mod_eq_of_lt hs
  cases b
  · simp only [startSite, embedBoxStep, embedBoxLink, boxStepStart, Bool.false_eq_true, ↓reduceIte,
      embedBoxSite_shift M ea hs 0]
    congr 1
    exact Fin.ext hm
  · simp [startSite, embedBoxStep, embedBoxLink, boxStepStart, embedBoxSite_mk_s]

theorem endSite_embedBoxStep (M : ℕ) {st : BoxStep} (hs : st.1.s < 4) :
    endSite (embedBoxStep M st) = embedBoxSite M (boxStepEnd st) := by
  rcases st with ⟨ea, b⟩
  dsimp at hs
  have hm : ea.s % 4 = ea.s := Nat.mod_eq_of_lt hs
  cases b
  · simp [endSite, embedBoxStep, embedBoxLink, boxStepEnd, embedBoxSite_mk_s]
  · simp only [endSite, embedBoxStep, embedBoxLink, boxStepEnd, ↓reduceIte,
      embedBoxSite_shift M ea hs 0]
    congr 1
    exact Fin.ext hm

private theorem boxStepStart_bounds {st : BoxStep} (hv : isValidLinkAddr st.1 = true) :
    (boxStepStart st).x0 < 8 ∧ (boxStepStart st).x1 < 8 ∧
      (boxStepStart st).x2 < 8 ∧ (boxStepStart st).x3 < 8 ∧ (boxStepStart st).s = 0 := by
  rcases st with ⟨ea, b⟩
  dsimp at hv
  rcases isValidLinkAddr_bounds hv with ⟨h0, h1, h2, h3, _, _⟩
  cases b
  · unfold boxStepStart BoxAddr.shift
    dsimp
    split <;> exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, rfl⟩
  · unfold boxStepStart
    dsimp
    exact ⟨by omega, by omega, by omega, by omega, rfl⟩

private theorem walk_of_checkClosedBoxWalkAux (M : ℕ) (firstStart : BoxAddr) :
    ∀ (γ : List BoxStep),
      (∀ st ∈ γ, isValidLinkAddr st.1 = true) →
      ∀ {st0 : BoxStep}, (∃ tl, γ = st0 :: tl) →
      checkClosedBoxWalkAux firstStart γ = true →
      IsWalkFromTo (γ.map (embedBoxStep M))
        (embedBoxSite M (boxStepStart st0)) (embedBoxSite M firstStart)
  | [], _, _, ⟨_, h⟩, _ => by cases h
  | [st], hv, st0, ⟨tl, heq⟩, hchk => by
    simp only [List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hs : st.1.s < 4 := (isValidLinkAddr_bounds (hv st List.mem_cons_self)).2.2.2.2.1
    have hend : boxStepEnd st = firstStart := (BoxAddr.beq_iff_eq _ _).mp hchk
    simp [IsWalkFromTo, startSite_embedBoxStep M hs, endSite_embedBoxStep M hs, hend]
  | st1 :: st2 :: rest, hv, st0, ⟨_, heq⟩, hchk => by
    simp only [List.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    simp only [checkClosedBoxWalkAux, Bool.and_eq_true] at hchk
    have hs1 : st1.1.s < 4 := (isValidLinkAddr_bounds (hv st1 List.mem_cons_self)).2.2.2.2.1
    have hconn : boxStepEnd st1 = boxStepStart st2 := (BoxAddr.beq_iff_eq _ _).mp hchk.1
    have ih := walk_of_checkClosedBoxWalkAux M firstStart (st2 :: rest)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ⟨rest, rfl⟩ hchk.2
    simp only [List.map_cons, IsWalkFromTo, startSite_embedBoxStep M hs1,
      endSite_embedBoxStep M hs1, hconn, true_and]
    exact ih

/-- **Witness Loop Simplicity Theorem**:
For all `M ≥ 8`, `witnessLoop M` is a non-self-intersecting simple closed 62-link loop on
`(ℤ / M ℤ)⁴`. -/
theorem isSimpleClosedLoop_witnessLoop {M : ℕ} (hM : 8 ≤ M) :
    IsSimpleClosedLoop (witnessLoop M) := by
  have hc := cert_witnessLoopBox_simple
  unfold checkSimpleClosedBoxLoop at hc
  cases hγ : witnessLoopBoxIds with
  | nil => rw [hγ] at hc; cases hc
  | cons st0 tl =>
    rw [hγ] at hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    rcases hc with ⟨⟨⟨hval, hwalk⟩, hnd_v⟩, hnd_e⟩
    have hnd_v' : ((st0 :: tl).map boxStepStart).Nodup := (listNodupB_iff_nodup _).mp hnd_v
    have hnd_e' : ((st0 :: tl).map Prod.fst).Nodup := (listNodupB_iff_nodup _).mp hnd_e
    unfold witnessLoop
    rw [hγ]
    refine ⟨⟨by intro h; simp at h,
      ⟨embedBoxSite M (boxStepStart st0), ?_⟩⟩, ?_, ?_⟩
    · exact walk_of_checkClosedBoxWalkAux M (boxStepStart st0) (st0 :: tl) hval ⟨tl, rfl⟩ hwalk
    · have hmap_eq : ((st0 :: tl).map (embedBoxStep M)).map startSite =
          ((st0 :: tl).map boxStepStart).map (embedBoxSite M) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun st hst => ?_
        exact startSite_embedBoxStep M (isValidLinkAddr_bounds (hval st hst)).2.2.2.2.1
      rw [hmap_eq, List.nodup_map_iff_inj_on hnd_v']
      intro a ha b hb heq
      rcases List.mem_map.mp ha with ⟨sta, hsta, rfl⟩
      rcases List.mem_map.mp hb with ⟨stb, hstb, rfl⟩
      have ba := boxStepStart_bounds (hval sta hsta)
      have bb := boxStepStart_bounds (hval stb hstb)
      obtain ⟨e0, e1, e2, e3⟩ := embedBoxSite_coords_eq hM
        ⟨ba.1, ba.2.1, ba.2.2.1, ba.2.2.2.1⟩
        ⟨bb.1, bb.2.1, bb.2.2.1, bb.2.2.2.1⟩ heq
      have es : (boxStepStart sta).s = (boxStepStart stb).s := ba.2.2.2.2.trans bb.2.2.2.2.symm
      cases h1 : boxStepStart sta; cases h2 : boxStepStart stb
      rw [h1, h2] at e0 e1 e2 e3 es
      dsimp at e0 e1 e2 e3 es
      subst e0 e1 e2 e3 es; rfl
    · have hmap_eq : ((st0 :: tl).map (embedBoxStep M)).map Prod.fst =
          ((st0 :: tl).map Prod.fst).map (embedBoxLink M) := by
        rw [List.map_map, List.map_map]; rfl
      rw [hmap_eq, List.nodup_map_iff_inj_on hnd_e']
      intro ea hea eb heb heq
      rcases List.mem_map.mp hea with ⟨sta, hsta, rfl⟩
      rcases List.mem_map.mp heb with ⟨stb, hstb, rfl⟩
      exact embedBoxLink_inj hM (hval sta hsta) (hval stb hstb) heq

/-- Elementary `ℤ₃` incidence coefficient `∂p(e)` of plaquette `p` on link `e`. -/
def plaqBdryCoeff {M : ℕ} (p : Plaquette4D M) (e : Link4D M) : ZMod 3 :=
  wordLinkFlux e (plaquetteWord p true)

theorem wordLinkFlux_plaquetteWord {M : ℕ} (p : Plaquette4D M) (fwd : Bool) (e : Link4D M) :
    wordLinkFlux e (plaquetteWord p fwd) =
      (if fwd then (1 : ZMod 3) else -1) * plaqBdryCoeff p e := by
  have hneg : ∀ (P : Prop) [Decidable P],
      (if P then (-1 : ZMod 3) else 0) = -(if P then (1 : ZMod 3) else 0) := by
    intro P _; by_cases h : P <;> simp [h]
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, plaqBdryCoeff, wordLinkFlux,
      plaquetteWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hneg ((p.1.1, p.1.2.2) = e), hneg ((shiftSite p.1.1 p.1.2.2, p.1.2.1) = e),
        hneg ((shiftSite p.1.1 p.1.2.1, p.1.2.2) = e), hneg ((p.1.1, p.1.2.1) = e)]
    ring
  · simp [plaqBdryCoeff]

/-- Full-torus `ℤ₃` 2-chain boundary operator `∂_torus S : Link4D M → ZMod 3`. -/
def torusBdryZ {M : ℕ} [NeZero M] (S : Plaquette4D M → ZMod 3) (e : Link4D M) : ZMod 3 :=
  ∑ p : Plaquette4D M, S p * plaqBdryCoeff p e

/-- Embedded 56-plaquette `ℤ₃` minimal surface `Σ_4^(3)` on `Plaquette4D M`. -/
def sigmaTorus (M : ℕ) (p : Plaquette4D M) : ZMod 3 :=
  ∑ pa ∈ validPlaqFinset, if embedBoxPlaq M pa = p then sigmaBoxZ pa else 0

theorem sigmaTorus_embedBoxPlaq {M : ℕ} (hM : 8 ≤ M) {pa : BoxAddr}
    (hpa : isValidPlaqAddr pa = true) :
    sigmaTorus M (embedBoxPlaq M pa) = sigmaBoxZ pa := by
  unfold sigmaTorus
  have hmem : pa ∈ validPlaqFinset := (mem_validPlaqFinset_iff pa).mpr hpa
  rw [Finset.sum_eq_single pa]
  · simp
  · intro q hq hne
    have hqv := (mem_validPlaqFinset_iff q).mp hq
    rcases isValidPlaqAddr_bounds hpa with ⟨a0, a1, a2, a3, as, _, _⟩
    rcases isValidPlaqAddr_bounds hqv with ⟨b0, b1, b2, b3, bs, _, _⟩
    have hinj : embedBoxPlaq M q ≠ embedBoxPlaq M pa := fun heq =>
      hne (embedBoxPlaq_inj hM ⟨by omega, by omega, by omega, by omega, as⟩
        ⟨by omega, by omega, by omega, by omega, bs⟩ heq.symm).symm
    simp [hinj]
  · intro hnot; exact absurd hmem hnot

/-- Exact finite-box incidence duality: for every valid box plaquette `pa` and valid box link `ea`,
the `ZMod 3` coefficient of `ea` in `boxPlaqWord pa true` equals the coefficient of `pa` in
`linkIncidentPlaqs ea`. -/
theorem boxPlaqWord_flux_eq_linkIncidentPlaqs {pa ea : BoxAddr}
    (hpa : isValidPlaqAddr pa = true) (hea : isValidLinkAddr ea = true) :
    (((boxPlaqWord pa true).map fun st =>
        if st.1 = ea then (if st.2 then (1 : ZMod 3) else -1) else 0).sum) =
      (((linkIncidentPlaqs ea).map fun pc =>
        if pc.1 = pa then pc.2.toZMod else 0).sum) := by
  rcases isValidPlaqAddr_bounds hpa with ⟨p0, p1, p2, p3, ps, _, _⟩
  rcases isValidLinkAddr_bounds hea with ⟨e0, e1, e2, e3, es, _⟩
  have hf := Grid5.allBox_true (by decide : 6 ≤ 8) cert_box_plaq_to_link_incidence p0 p1 p2 p3 ps
  have hb := Grid5.allBox_true (by decide : 4 ≤ 8) cert_box_link_to_plaq_incidence e0 e1 e2 e3 es
  simp only [hpa, hea, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hf hb
  have hnd_w : ((boxPlaqWord pa true).map Prod.fst).Nodup := (listNodupB_iff_nodup _).mp hf.1
  have hnd_l : ((linkIncidentPlaqs ea).map Prod.fst).Nodup := (listNodupB_iff_nodup _).mp hb.1
  -- Auxiliary uniqueness evaluation on a Nodup-keyed list
  have heval_unique : ∀ {α β : Type} [DecidableEq α] (xs : List (α × β)) (k : α) (val : β → ZMod 3),
      (xs.map Prod.fst).Nodup →
      ((∀ kv ∈ xs, kv.1 ≠ k) → ((xs.map fun kv => if kv.1 = k then val kv.2 else 0).sum = 0)) ∧
      (∀ v, (k, v) ∈ xs → ((xs.map fun kv => if kv.1 = k then val kv.2 else 0).sum = val v)) := by
    intro α β _ xs k val hnd
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨ih0, ih1⟩ := ih hnd.2
      refine ⟨fun hall => ?_, fun v hmem => ?_⟩
      · have hne : hd.1 ≠ k := hall hd List.mem_cons_self
        simp [hne, ih0 (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      · rcases List.mem_cons.mp hmem with rfl | htl
        · simp [ih0 (fun x hx hxk => hnd.1 (List.mem_map.mpr ⟨x, hx, hxk⟩))]
        · have hne : hd.1 ≠ k := fun h => hnd.1 (List.mem_map.mpr ⟨(k, v), htl, h.symm⟩)
          simp [hne, ih1 v htl]
  by_cases hex : ∃ b : Bool, (ea, b) ∈ boxPlaqWord pa true
  · rcases hex with ⟨b, hmem_b⟩
    have hlhs := (heval_unique (boxPlaqWord pa true) ea
      (fun fl => if fl then (1 : ZMod 3) else -1) hnd_w).2 b hmem_b
    have hinc := (hf.2 (ea, b) hmem_b).2
    unfold memPlaqCoeffB at hinc
    rw [List.any_eq_true] at hinc
    rcases hinc with ⟨⟨q, c⟩, hqc, hbeq⟩
    simp only [Bool.and_eq_true, BoxAddr.beq_iff_eq, F3.beq_iff_eq] at hbeq
    rw [hbeq.1, hbeq.2] at hqc
    have hrhs := (heval_unique (linkIncidentPlaqs ea) pa F3.toZMod hnd_l).2
      (if b then .z1 else .z2) hqc
    rw [hlhs, hrhs]
    cases b <;> decide
  · have hno_w : ∀ st ∈ boxPlaqWord pa true, st.1 ≠ ea := by
      intro ⟨e', b'⟩ hst heq
      dsimp at heq
      rw [heq] at hst
      exact hex ⟨b', hst⟩
    have hno_l : ∀ pc ∈ linkIncidentPlaqs ea, pc.1 ≠ pa := by
      intro ⟨q, c⟩ hqc heq
      dsimp at heq
      rw [heq] at hqc
      have hback := (hb.2 (pa, c) hqc).2
      unfold memBoxStepB at hback
      rw [List.any_eq_true] at hback
      rcases hback with ⟨⟨e', b'⟩, hst, hbeq⟩
      simp only [Bool.and_eq_true, BoxAddr.beq_iff_eq] at hbeq
      rw [hbeq.1] at hst
      exact hex ⟨b', hst⟩
    have h0_w := (heval_unique (boxPlaqWord pa true) ea
      (fun fl : Bool => if fl then (1 : ZMod 3) else -1) hnd_w).1 hno_w
    have h0_l := (heval_unique (linkIncidentPlaqs ea) pa F3.toZMod hnd_l).1 hno_l
    exact h0_w.trans h0_l.symm

theorem wordLinkFlux_witnessLoop_eq_cFluxBoxZ {M : ℕ} (hM : 8 ≤ M) {ea : BoxAddr}
    (hea : isValidLinkAddr ea = true) :
    wordLinkFlux (embedBoxLink M ea) (witnessLoop M) = cFluxBoxZ ea := by
  have hc := cert_witnessLoopBox_simple
  unfold checkSimpleClosedBoxLoop at hc
  cases hγ : witnessLoopBoxIds with
  | nil => rw [hγ] at hc; cases hc
  | cons st0 tl =>
    rw [hγ] at hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have hval : ∀ st ∈ witnessLoopBoxIds, isValidLinkAddr st.1 = true := by
      rw [hγ]; exact hc.1.1.1
    rcases isValidLinkAddr_bounds hea with ⟨e0, e1, e2, e3, es, _⟩
    have hcf := Grid5.allBox_true (by decide : 4 ≤ 8) cert_cFluxGrid_eq_witnessLoopBox e0 e1 e2 e3 es
    simp only [hea, Bool.not_true, Bool.false_or] at hcf
    have heq := congrArg F3.toZMod ((F3.beq_iff_eq _ _).mp hcf)
    change cFluxBoxZ ea = _ at heq
    rw [heq]
    -- Compare list sums term-by-term
    have hfoldr : ∀ xs : List F3, (xs.foldr F3.add .z0).toZMod = (xs.map F3.toZMod).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xr ih => simp [List.foldr_cons, F3.toZMod_add, ih]
    rw [hfoldr, List.map_map]
    unfold wordLinkFlux witnessLoop
    rw [List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun st hst => ?_
    have hv_st := hval st hst
    have hinj_iff : embedBoxLink M st.1 = embedBoxLink M ea ↔ BoxAddr.beq st.1 ea = true := by
      rw [BoxAddr.beq_iff_eq]
      exact ⟨fun h => embedBoxLink_inj hM hv_st hea h, fun h => h ▸ rfl⟩
    by_cases hb : BoxAddr.beq st.1 ea = true
    · have he : embedBoxLink M st.1 = embedBoxLink M ea := hinj_iff.mpr hb
      rcases st with ⟨ste, stb⟩
      dsimp at hb he
      cases stb <;> simp [embedBoxStep, hb, he, F3.toZMod]
      exact (by decide : (-1 : ZMod 3) = 2)
    · have hbf : BoxAddr.beq st.1 ea = false := Bool.eq_false_iff.mpr hb
      have hne : embedBoxLink M st.1 ≠ embedBoxLink M ea := fun h => hb (hinj_iff.mp h)
      simp [embedBoxStep, hbf, hne, F3.toZMod]

/-! ## Section 3: Clamped-Unwrapping Torus Lift and Global `ℤ₃` Minimal-Surface Uniqueness (`M ≥ 63`) -/

theorem cert_sigmaSuppList_length :
    (tightPlaqAddrs100.filter fun pa => F3.isNz (Grid5.get sigmaGrid pa)).length = 56 :=
  rfl

theorem card_filter_sigmaBoxZ_ne_zero :
    (validPlaqFinset.filter fun pa => sigmaBoxZ pa ≠ 0).card = 56 := by
  have hpart := cert_tight_partition_and_sigma
  simp only [Bool.and_eq_true, List.all_eq_true] at hpart
  have hts_nd : tightPlaqAddrs100.Nodup := (listNodupB_iff_nodup _).mp hpart.1.1.1.1.1.1.1
  let L := tightPlaqAddrs100.filter fun pa => F3.isNz (Grid5.get sigmaGrid pa)
  have hL_nd : L.Nodup := List.Nodup.filter _ hts_nd
  have heq : validPlaqFinset.filter (fun pa => sigmaBoxZ pa ≠ 0) = L.toFinset := by
    ext pa
    rw [Finset.mem_filter, mem_validPlaqFinset_iff, List.mem_toFinset]
    dsimp only [L]
    rw [List.mem_filter, F3.isNz_iff]
    change (isValidPlaqAddr pa = true ∧ sigmaBoxZ pa ≠ 0) ↔
      (pa ∈ tightPlaqAddrs100 ∧ sigmaBoxZ pa ≠ 0)
    constructor
    · rintro ⟨_, hnz⟩
      refine ⟨?_, hnz⟩
      by_contra hnot
      exact hnz (sigmaBoxZ_eq_zero_of_not_tight hnot)
    · rintro ⟨hmem, hnz⟩
      exact ⟨(hpart.1.1.1.1.1.1.2 pa hmem).1, hnz⟩
  rw [heq, List.toFinset_card_of_nodup hL_nd]
  exact cert_sigmaSuppList_length

/-- Unwrapped coordinate in `{0, ..., M - 1}` with branch cut immediately after `hd : ZMod M`. -/
def unwrapCoord {M : ℕ} (hd : ZMod M) (z : ZMod M) : ℕ :=
  (z - (hd + 1)).val

private theorem unwrapCoord_inj {M : ℕ} [NeZero M] (hd : ZMod M) {z₁ z₂ : ZMod M}
    (h : unwrapCoord hd z₁ = unwrapCoord hd z₂) :
    z₁ = z₂ := by
  have hv : z₁ - (hd + 1) = z₂ - (hd + 1) := ZMod.val_injective M h
  exact sub_left_inj.mp hv

private theorem unwrapCoord_add_one {M : ℕ} [NeZero M] {hd z : ZMod M} (hne : z ≠ hd) :
    unwrapCoord hd (z + 1) = unwrapCoord hd z + 1 := by
  unfold unwrapCoord
  set w : ZMod M := z - (hd + 1)
  have hw_eq : z + 1 - (hd + 1) = w + 1 := by dsimp [w]; ring
  rw [hw_eq]
  have hw_lt : w.val < M := w.val_lt
  have hnot_max : w.val + 1 ≠ M := by
    intro hmax
    have hcast : ((w.val + 1 : ℕ) : ZMod M) = 0 := by
      rw [hmax, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hcast
    have hzh : z - hd = 0 := by
      have : w + 1 = z - hd := by dsimp [w]; ring
      rwa [← this]
    exact hne (sub_eq_zero.mp hzh)
  have hlt_succ : w.val + 1 < M := by omega
  have hw1 : w + 1 = ((w.val + 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hw1, ZMod.val_natCast_of_lt hlt_succ]

private theorem unwrapCoord_natCast {M : ℕ} [NeZero M] {hd : ZMod M}
    (hhd : ∀ (j : ℕ), j < 6 → hd ≠ (j : ZMod M)) {k : ℕ} (hk : k ≤ 6) :
    unwrapCoord hd (k : ZMod M) = unwrapCoord hd 0 + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hn6 : n < 6 := by omega
    have hne : (n : ZMod M) ≠ hd := (hhd n hn6).symm
    rw [Nat.cast_add, Nat.cast_one, unwrapCoord_add_one hne, ih (by omega)]
    omega

/-- Clamped box coordinate `min (boxMaxNat d) (unwrapCoord (h d) z - unwrapCoord (h d) 0)`. -/
def clampCoord (M : ℕ) (h : Fin 4 → ZMod M) (d : Fin 4) (z : ZMod M) : ℕ :=
  min (boxMaxNat d.val) (unwrapCoord (h d) z - unwrapCoord (h d) 0)

private theorem boxMaxNat_le_six (d : Fin 4) : boxMaxNat d.val ≤ 6 := by
  fin_cases d <;> decide

private theorem clampCoord_le_boxMaxNat (M : ℕ) (h : Fin 4 → ZMod M) (d : Fin 4) (z : ZMod M) :
    clampCoord M h d z ≤ boxMaxNat d.val :=
  Nat.min_le_left _ _

private theorem clampCoord_lt_bounds (M : ℕ) (h : Fin 4 → ZMod M) (x : Site4D M) :
    clampCoord M h 0 (x 0) < 5 ∧ clampCoord M h 1 (x 1) < 7 ∧
      clampCoord M h 2 (x 2) < 3 ∧ clampCoord M h 3 (x 3) < 3 := by
  have h0 : clampCoord M h 0 (x 0) ≤ 4 := clampCoord_le_boxMaxNat M h 0 (x 0)
  have h1 : clampCoord M h 1 (x 1) ≤ 6 := clampCoord_le_boxMaxNat M h 1 (x 1)
  have h2 : clampCoord M h 2 (x 2) ≤ 2 := clampCoord_le_boxMaxNat M h 2 (x 2)
  have h3 : clampCoord M h 3 (x 3) ≤ 2 := clampCoord_le_boxMaxNat M h 3 (x 3)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem clampCoord_natCast {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M) (d : Fin 4)
    (hhd : ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M)) {k : ℕ} (hk : k ≤ boxMaxNat d.val) :
    clampCoord M h d (k : ZMod M) = k := by
  have hk6 : k ≤ 6 := le_trans hk (boxMaxNat_le_six d)
  unfold clampCoord
  rw [unwrapCoord_natCast hhd hk6]
  omega

private theorem clampCoord_step_dichotomy {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M) (d : Fin 4)
    (hhd : ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M)) {z : ZMod M} (hz : z ≠ h d) :
    (clampCoord M h d (z + 1) = clampCoord M h d z + 1 ∧
      ∃ (k : ℕ), k < boxMaxNat d.val ∧ z = (k : ZMod M) ∧ clampCoord M h d z = k) ∨
    clampCoord M h d (z + 1) = clampCoord M h d z := by
  have hstep := unwrapCoord_add_one hz
  have hm6 : boxMaxNat d.val ≤ 6 := boxMaxNat_le_six d
  set a := unwrapCoord (h d) z
  set a0 := unwrapCoord (h d) 0
  set m := boxMaxNat d.val
  by_cases hin : a0 ≤ a ∧ a < a0 + m
  · left
    let k := a - a0
    have hk_lt : k < m := by omega
    have hk6 : k ≤ 6 := by omega
    have huk : unwrapCoord (h d) (k : ZMod M) = a := by
      rw [unwrapCoord_natCast hhd hk6]; dsimp [a0, k]; omega
    have hzk : z = (k : ZMod M) := unwrapCoord_inj (h d) huk.symm
    have hcz : clampCoord M h d z = k := by
      unfold clampCoord; change min m (a - a0) = k; dsimp [k]; omega
    have hcz1 : clampCoord M h d (z + 1) = k + 1 := by
      unfold clampCoord; rw [hstep]; change min m (a + 1 - a0) = k + 1; dsimp [k]; omega
    exact ⟨by omega, k, hk_lt, hzk, hcz⟩
  · right
    unfold clampCoord
    rw [hstep]
    change min m (a + 1 - a0) = min m (a - a0)
    omega

/-- Clamped `BoxAddr` with slot `s`. -/
def clampSiteAddr (M : ℕ) (h : Fin 4 → ZMod M) (x : Site4D M) (s : ℕ) : BoxAddr :=
  ⟨clampCoord M h 0 (x 0), clampCoord M h 1 (x 1),
   clampCoord M h 2 (x 2), clampCoord M h 3 (x 3), s⟩

private theorem clampSiteAddr_coord (M : ℕ) (h : Fin 4 → ZMod M) (x : Site4D M)
    (s : ℕ) (d : Fin 4) :
    (clampSiteAddr M h x s).coord d.val = clampCoord M h d (x d) := by
  fin_cases d <;> rfl

/-- Non-degenerate clamped link `Link4D M → Option BoxAddr`. -/
def clampLink (M : ℕ) (h : Fin 4 → ZMod M) (e : Link4D M) : Option BoxAddr :=
  if clampCoord M h e.2 (e.1 e.2 + 1) = clampCoord M h e.2 (e.1 e.2) + 1 then
    some (clampSiteAddr M h e.1 e.2.val)
  else
    none

/-- Non-degenerate clamped plaquette `Plaquette4D M → Option BoxAddr`. -/
def clampPlaq (M : ℕ) (h : Fin 4 → ZMod M) (p : Plaquette4D M) : Option BoxAddr :=
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  if clampCoord M h μ (x μ + 1) = clampCoord M h μ (x μ) + 1 ∧
     clampCoord M h ν (x ν + 1) = clampCoord M h ν (x ν) + 1 then
    some (clampSiteAddr M h x (planeSlotOf μ ν))
  else
    none

private theorem clampPlaq_isValid {M : ℕ} (h : Fin 4 → ZMod M) (p : Plaquette4D M)
    {pa : BoxAddr} (hcp : clampPlaq M h p = some pa) :
    isValidPlaqAddr pa = true := by
  unfold clampPlaq at hcp
  dsimp at hcp
  split_ifs at hcp with hcond
  simp only [Option.some.injEq] at hcp
  subst hcp
  obtain ⟨b0, b1, b2, b3⟩ := clampCoord_lt_bounds M h p.1.1
  have hs6 : planeSlotOf p.1.2.1 p.1.2.2 < 6 := planeSlotOf_lt_six p.1.2.1 p.1.2.2
  have hpdirs : planeDirs (planeSlotOf p.1.2.1 p.1.2.2) = (p.1.2.1.val, p.1.2.2.val) :=
    planeDirs_planeSlotOf p.2
  have hcμ := clampSiteAddr_coord M h p.1.1 (planeSlotOf p.1.2.1 p.1.2.2) p.1.2.1
  have hcν := clampSiteAddr_coord M h p.1.1 (planeSlotOf p.1.2.1 p.1.2.2) p.1.2.2
  have hleμ := clampCoord_le_boxMaxNat M h p.1.2.1 (p.1.1 p.1.2.1 + 1)
  have hleν := clampCoord_le_boxMaxNat M h p.1.2.2 (p.1.1 p.1.2.2 + 1)
  unfold isValidPlaqAddr
  have hs_eq : (clampSiteAddr M h p.1.1 (planeSlotOf p.1.2.1 p.1.2.2)).s =
      planeSlotOf p.1.2.1 p.1.2.2 := rfl
  rw [hs_eq, hpdirs]
  dsimp
  simp only [Bool.and_eq_true, Nat.ble_eq]
  change (((((clampCoord M h 0 (p.1.1 0) ≤ 4 ∧ clampCoord M h 1 (p.1.1 1) ≤ 6) ∧
    clampCoord M h 2 (p.1.1 2) ≤ 2) ∧ clampCoord M h 3 (p.1.1 3) ≤ 2) ∧
    planeSlotOf p.1.2.1 p.1.2.2 + 1 ≤ 6) ∧
    (clampSiteAddr M h p.1.1 (planeSlotOf p.1.2.1 p.1.2.2)).coord p.1.2.1.val + 1 ≤
      boxMaxNat p.1.2.1.val) ∧
    (clampSiteAddr M h p.1.1 (planeSlotOf p.1.2.1 p.1.2.2)).coord p.1.2.2.val + 1 ≤
      boxMaxNat p.1.2.2.val
  rw [hcμ, hcν]
  exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

private theorem clampLink_embedBoxLink {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M)
    (hh : ∀ d : Fin 4, ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M))
    {ea : BoxAddr} (hea : isValidLinkAddr ea = true) :
    clampLink M h (embedBoxLink M ea) = some ea := by
  rcases isValidLinkAddr_bounds hea with ⟨h0, h1, h2, h3, hs, hce⟩
  have hm : ea.s % 4 = ea.s := Nat.mod_eq_of_lt hs
  let μ : Fin 4 := ⟨ea.s % 4, Nat.mod_lt _ (by decide)⟩
  have hμ_val : μ.val = ea.s := hm
  have hc_site : ∀ d : Fin 4,
      clampCoord M h d (embedBoxSite M ea d) = ea.coord d.val := by
    intro ⟨dv, hdv⟩
    dsimp [embedBoxSite]
    apply clampCoord_natCast h ⟨dv, hdv⟩ (hh ⟨dv, hdv⟩)
    match dv with
    | 0 | 1 | 2 | 3 => simp only [BoxAddr.coord, boxMaxNat]; omega
    | _ + 4 => omega
  have hc_next : clampCoord M h μ (embedBoxSite M ea μ + 1) = ea.coord ea.s + 1 := by
    have hcast : embedBoxSite M ea μ + 1 = ((ea.coord ea.s + 1 : ℕ) : ZMod M) := by
      dsimp [embedBoxSite]; rw [hμ_val, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    apply clampCoord_natCast h μ (hh μ)
    rw [hμ_val]; exact hce
  unfold clampLink
  change (if clampCoord M h μ (embedBoxSite M ea μ + 1) =
      clampCoord M h μ (embedBoxSite M ea μ) + 1 then
      some (clampSiteAddr M h (embedBoxSite M ea) μ.val) else none) = some ea
  have hμc := hc_site μ
  rw [hμ_val] at hμc
  rw [hc_next, hμc]
  simp only [↓reduceIte, Option.some.injEq]
  unfold clampSiteAddr
  rw [hc_site 0, hc_site 1, hc_site 2, hc_site 3, hμ_val]
  cases ea; rfl

private theorem clampSiteAddr_shift_of_eq (M : ℕ) (h : Fin 4 → ZMod M)
    (x : Site4D M) (μ : Fin 4) (s : ℕ)
    (heq : clampCoord M h μ (x μ + 1) = clampCoord M h μ (x μ)) :
    clampSiteAddr M h (shiftSite x μ) s = clampSiteAddr M h x s := by
  rcases μ with ⟨m, hm⟩
  match m with
  | 0 | 1 | 2 | 3 =>
    dsimp at heq
    simp [clampSiteAddr, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, heq]
  | _ + 4 => omega

private theorem clampSiteAddr_shift_of_succ (M : ℕ) (h : Fin 4 → ZMod M)
    (x : Site4D M) (μ : Fin 4) (oldS newS : ℕ)
    (hsucc : clampCoord M h μ (x μ + 1) = clampCoord M h μ (x μ) + 1) :
    clampSiteAddr M h (shiftSite x μ) newS =
      (clampSiteAddr M h x oldS).shift μ.val newS := by
  rcases μ with ⟨m, hm⟩
  match m with
  | 0 | 1 | 2 | 3 =>
    dsimp at hsucc
    simp [clampSiteAddr, shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, BoxAddr.shift, hsucc]
  | _ + 4 => omega

/-- Pushed-forward `ℤ₃` box 2-chain `clamp_♯(S) : BoxAddr → ZMod 3`. -/
def push2Chain (M : ℕ) [NeZero M] (h : Fin 4 → ZMod M)
    (S : Plaquette4D M → ZMod 3) (pa : BoxAddr) : ZMod 3 :=
  ∑ p : Plaquette4D M, if clampPlaq M h p = some pa then S p else 0

private theorem push2Chain_eq_zero_of_invalid {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M)
    (S : Plaquette4D M → ZMod 3) {pa : BoxAddr} (hinv : isValidPlaqAddr pa = false) :
    push2Chain M h S pa = 0 := by
  unfold push2Chain
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hcp : clampPlaq M h p = some pa
  · have hv := clampPlaq_isValid h p hcp
    rw [hinv] at hv
    cases hv
  · simp [hcp]

private theorem sum_clampLink_wordLinkFlux {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M)
    (w : List (OrientedLink4D M)) (ea : BoxAddr) :
    (∑ e : Link4D M, if clampLink M h e = some ea then wordLinkFlux e w else 0) =
      ((w.map fun oe =>
        if clampLink M h oe.1 = some ea then (if oe.2 then (1 : ZMod 3) else -1) else 0).sum) := by
  induction w with
  | nil => simp [wordLinkFlux]
  | cons oe tl ih =>
    have hsplit : ∀ e : Link4D M,
        (if clampLink M h e = some ea then wordLinkFlux e (oe :: tl) else 0) =
        (if clampLink M h e = some ea then
          (if oe.1 = e then (if oe.2 then (1 : ZMod 3) else -1) else 0) else 0) +
        (if clampLink M h e = some ea then wordLinkFlux e tl else 0) := by
      intro e
      by_cases hc : clampLink M h e = some ea <;> simp [hc, wordLinkFlux]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hite : ∀ e : Link4D M,
        (if clampLink M h e = some ea then
          (if oe.1 = e then (if oe.2 then (1 : ZMod 3) else -1) else 0) else 0) =
        if oe.1 = e then
          (if clampLink M h oe.1 = some ea then (if oe.2 then (1 : ZMod 3) else -1) else 0)
        else 0 := by
      intro e
      by_cases he : oe.1 = e
      · subst he; simp
      · simp [he]
    simp_rw [hite]
    rw [Finset.sum_ite_eq]
    simp

private theorem single_plaq_clamp_boundary {M : ℕ} [NeZero M] (h : Fin 4 → ZMod M)
    (hh : ∀ d : Fin 4, ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M))
    (p : Plaquette4D M) (hpμ : p.1.1 p.1.2.1 ≠ h p.1.2.1) (hpν : p.1.1 p.1.2.2 ≠ h p.1.2.2)
    {ea : BoxAddr} (hea : isValidLinkAddr ea = true) :
    (∑ e : Link4D M, if clampLink M h e = some ea then plaqBdryCoeff p e else 0) =
      (((linkIncidentPlaqs ea).map fun pc =>
        if clampPlaq M h p = some pc.1 then pc.2.toZMod else 0).sum) := by
  unfold plaqBdryCoeff
  rw [sum_clampLink_wordLinkFlux]
  set x := p.1.1
  set μ := p.1.2.1
  set ν := p.1.2.2
  have hμ_ne_ν : μ ≠ ν := ne_of_lt p.2
  have hxν_μ : shiftSite x ν μ = x μ := by
    unfold shiftSite Core.MeasureTheory.GaugeTheory.shiftSite; exact Function.update_of_ne hμ_ne_ν _ _
  have hxμ_ν : shiftSite x μ ν = x ν := by
    unfold shiftSite Core.MeasureTheory.GaugeTheory.shiftSite; exact Function.update_of_ne hμ_ne_ν.symm _ _
  rcases clampCoord_step_dichotomy h μ (hh μ) hpμ with ⟨hμ_succ, _⟩ | hμ_eq
  · rcases clampCoord_step_dichotomy h ν (hh ν) hpν with ⟨hν_succ, _⟩ | hν_eq
    · -- Non-degenerate clamped plaquette `clampPlaq M h p = some pa`
      let pa := clampSiteAddr M h x (planeSlotOf μ ν)
      have hcp : clampPlaq M h p = some pa := by
        unfold clampPlaq
        simp [x, μ, ν, pa, hμ_succ, hν_succ]
      have hpa_val : isValidPlaqAddr pa = true := clampPlaq_isValid h p hcp
      have hcl1 : clampLink M h (x, μ) = some ⟨pa.x0, pa.x1, pa.x2, pa.x3, μ.val⟩ := by
        unfold clampLink
        simp [hμ_succ, pa, clampSiteAddr]
      have hcl2 : clampLink M h (shiftSite x μ, ν) = some (pa.shift μ.val ν.val) := by
        unfold clampLink
        simp [hxμ_ν, hν_succ, pa,
          clampSiteAddr_shift_of_succ M h x μ (planeSlotOf μ ν) ν.val hμ_succ]
      have hcl3 : clampLink M h (shiftSite x ν, μ) = some (pa.shift ν.val μ.val) := by
        unfold clampLink
        simp [hxν_μ, hμ_succ, pa,
          clampSiteAddr_shift_of_succ M h x ν (planeSlotOf μ ν) μ.val hν_succ]
      have hcl4 : clampLink M h (x, ν) = some ⟨pa.x0, pa.x1, pa.x2, pa.x3, ν.val⟩ := by
        unfold clampLink
        simp [hν_succ, pa, clampSiteAddr]
      have hpdirs : planeDirs pa.s = (μ.val, ν.val) := planeDirs_planeSlotOf p.2
      have hlhs : (((plaquetteWord p true).map fun oe =>
          if clampLink M h oe.1 = some ea then (if oe.2 then (1 : ZMod 3) else -1) else 0).sum) =
          (((boxPlaqWord pa true).map fun st =>
            if st.1 = ea then (if st.2 then (1 : ZMod 3) else -1) else 0).sum) := by
        unfold plaquetteWord boxPlaqWord
        rw [hpdirs]
        simp [x, μ, ν, hcl1, hcl2, hcl3, hcl4]
      rw [hlhs, boxPlaqWord_flux_eq_linkIncidentPlaqs hpa_val hea]
      apply congrArg List.sum
      refine List.map_congr_left fun pc _ => ?_
      rw [hcp]
      by_cases hpc : pa = pc.1
      · rw [← hpc]; simp
      · have hne : pc.1 ≠ pa := Ne.symm hpc
        simp [hpc, hne]
    · -- Degenerate along `ν`: `e2, e4` collapse and `e1 (+1)` cancels `e3 (-1)`
      have hnot_ν : clampCoord M h ν (x ν + 1) ≠ clampCoord M h ν (x ν) + 1 := by omega
      have hcp_none : clampPlaq M h p = none := by
        unfold clampPlaq; simp [x, ν, hnot_ν]
      have hcl2_none : clampLink M h (shiftSite x μ, ν) = none := by
        unfold clampLink; simp [hxμ_ν, hnot_ν]
      have hcl4_none : clampLink M h (x, ν) = none := by
        unfold clampLink; simp [hnot_ν]
      have hcl3_eq_1 : clampLink M h (shiftSite x ν, μ) = clampLink M h (x, μ) := by
        unfold clampLink
        simp [hxν_μ, clampSiteAddr_shift_of_eq M h x ν μ.val hν_eq]
      rw [hcp_none]
      unfold plaquetteWord
      simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change (if clampLink M h (x, μ) = some ea then (1 : ZMod 3) else 0) +
        ((if clampLink M h (shiftSite x μ, ν) = some ea then 1 else 0) +
        ((if clampLink M h (shiftSite x ν, μ) = some ea then -1 else 0) +
        ((if clampLink M h (x, ν) = some ea then -1 else 0) + 0))) =
        (List.map (fun _ => (0 : ZMod 3)) (linkIncidentPlaqs ea)).sum
      rw [hcl2_none, hcl4_none, hcl3_eq_1]
      have hzero_rhs : ∀ (pcs : List (BoxAddr × F3)),
          (List.map (fun _ => (0 : ZMod 3)) pcs).sum = 0 := by
        intro pcs; induction pcs <;> simp [*]
      rw [hzero_rhs]
      by_cases hc1 : clampLink M h (x, μ) = some ea <;> simp [hc1]
  · -- Degenerate along `μ`: `e1, e3` collapse and `e2 (+1)` cancels `e4 (-1)`
    have hnot_μ : clampCoord M h μ (x μ + 1) ≠ clampCoord M h μ (x μ) + 1 := by omega
    have hcp_none : clampPlaq M h p = none := by
      unfold clampPlaq; simp [x, μ, hnot_μ]
    have hcl1_none : clampLink M h (x, μ) = none := by
      unfold clampLink; simp [hnot_μ]
    have hcl3_none : clampLink M h (shiftSite x ν, μ) = none := by
      unfold clampLink; simp [hxν_μ, hnot_μ]
    have hcl2_eq_4 : clampLink M h (shiftSite x μ, ν) = clampLink M h (x, ν) := by
      unfold clampLink
      simp [hxμ_ν, clampSiteAddr_shift_of_eq M h x μ ν.val hμ_eq]
    rw [hcp_none]
    unfold plaquetteWord
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change (if clampLink M h (x, μ) = some ea then (1 : ZMod 3) else 0) +
      ((if clampLink M h (shiftSite x μ, ν) = some ea then 1 else 0) +
      ((if clampLink M h (shiftSite x ν, μ) = some ea then -1 else 0) +
      ((if clampLink M h (x, ν) = some ea then -1 else 0) + 0))) =
      (List.map (fun _ => (0 : ZMod 3)) (linkIncidentPlaqs ea)).sum
    rw [hcl1_none, hcl3_none, hcl2_eq_4]
    have hzero_rhs : ∀ (pcs : List (BoxAddr × F3)),
        (List.map (fun _ => (0 : ZMod 3)) pcs).sum = 0 := by
      intro pcs; induction pcs <;> simp [*]
    rw [hzero_rhs]
    by_cases hc4 : clampLink M h (x, ν) = some ea <;> simp [hc4]

private theorem push2Chain_cancels_cFluxBoxZ {M : ℕ} [NeZero M] (hM : 8 ≤ M)
    (h : Fin 4 → ZMod M)
    (hh_box : ∀ d : Fin 4, ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M))
    (S : Plaquette4D M → ZMod 3)
    (hh_supp : ∀ p : Plaquette4D M, S p ≠ 0 → ∀ d : Fin 4, p.1.1 d ≠ h d)
    (hbdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S e = 0)
    {ea : BoxAddr} (hea : isValidLinkAddr ea = true) :
    cFluxBoxZ ea + boxBdryZ (push2Chain M h S) ea = 0 := by
  have hsum0 : (∑ e : Link4D M,
      if clampLink M h e = some ea then
        (wordLinkFlux e (witnessLoop M) + torusBdryZ S e) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hbdry e, ite_self]
  have hsplit : ∀ e : Link4D M,
      (if clampLink M h e = some ea then
        (wordLinkFlux e (witnessLoop M) + torusBdryZ S e) else 0) =
      (if clampLink M h e = some ea then wordLinkFlux e (witnessLoop M) else 0) +
      (if clampLink M h e = some ea then torusBdryZ S e else 0) := by
    intro e
    by_cases hc : clampLink M h e = some ea <;> simp [hc]
  simp_rw [hsplit] at hsum0
  rw [Finset.sum_add_distrib] at hsum0
  -- First term equals `cFluxBoxZ ea`
  have hterm1 : (∑ e : Link4D M,
      if clampLink M h e = some ea then wordLinkFlux e (witnessLoop M) else 0) =
      cFluxBoxZ ea := by
    rw [sum_clampLink_wordLinkFlux, ← wordLinkFlux_witnessLoop_eq_cFluxBoxZ hM hea]
    have hval_loop : ∀ st ∈ witnessLoopBoxIds, isValidLinkAddr st.1 = true := by
      have hc := cert_witnessLoopBox_simple
      unfold checkSimpleClosedBoxLoop at hc
      cases hγ : witnessLoopBoxIds with
      | nil => rw [hγ] at hc; cases hc
      | cons st0 tl =>
        rw [hγ] at hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        exact hc.1.1.1
    unfold wordLinkFlux witnessLoop
    rw [List.map_map, List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun st hst => ?_
    have hv_st := hval_loop st hst
    simp only [Function.comp, embedBoxStep, clampLink_embedBoxLink h hh_box hv_st]
    by_cases hse : st.1 = ea
    · simp [hse]
    · have hne : embedBoxLink M st.1 ≠ embedBoxLink M ea := fun he =>
        hse (embedBoxLink_inj hM hv_st hea he)
      simp [hse, hne]
  -- Second term equals `boxBdryZ (push2Chain M h S) ea`
  have hterm2 : (∑ e : Link4D M,
      if clampLink M h e = some ea then torusBdryZ S e else 0) =
      boxBdryZ (push2Chain M h S) ea := by
    unfold torusBdryZ
    have hpush_ite : ∀ e : Link4D M,
        (if clampLink M h e = some ea then ∑ p : Plaquette4D M, S p * plaqBdryCoeff p e else 0) =
        ∑ p : Plaquette4D M,
          S p * (if clampLink M h e = some ea then plaqBdryCoeff p e else 0) := by
      intro e
      by_cases hc : clampLink M h e = some ea
      · simp [hc]
      · simp [hc]
    simp_rw [hpush_ite]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hper_p : ∀ p : Plaquette4D M,
        S p * (∑ e : Link4D M, if clampLink M h e = some ea then plaqBdryCoeff p e else 0) =
        (((linkIncidentPlaqs ea).map fun pc =>
          pc.2.toZMod * (if clampPlaq M h p = some pc.1 then S p else 0)).sum) := by
      intro p
      by_cases hSp : S p = 0
      · simp only [hSp, zero_mul, ite_self, mul_zero]
        have hz : ∀ (pcs : List (BoxAddr × F3)),
            (List.map (fun _ => (0 : ZMod 3)) pcs).sum = 0 := by
          intro pcs; induction pcs <;> simp [*]
        exact (hz (linkIncidentPlaqs ea)).symm
      · rw [single_plaq_clamp_boundary h hh_box p
          (hh_supp p hSp p.1.2.1) (hh_supp p hSp p.1.2.2) hea]
        have hmul : ∀ (pcs : List (BoxAddr × F3)),
            S p * ((pcs.map fun pc => if clampPlaq M h p = some pc.1 then pc.2.toZMod else 0).sum) =
            ((pcs.map fun pc =>
              pc.2.toZMod * (if clampPlaq M h p = some pc.1 then S p else 0)).sum) := by
          intro pcs; induction pcs with
          | nil => simp
          | cons pc tl ih =>
            simp only [List.map_cons, List.sum_cons, mul_add, ih]
            congr 1
            by_cases hc : clampPlaq M h p = some pc.1 <;> simp [hc, mul_comm]
        exact hmul (linkIncidentPlaqs ea)
    have hsum_eq : (∑ p : Plaquette4D M,
        S p * (∑ e : Link4D M, if clampLink M h e = some ea then plaqBdryCoeff p e else 0)) =
        ∑ p : Plaquette4D M,
          (((linkIncidentPlaqs ea).map fun pc =>
            pc.2.toZMod * (if clampPlaq M h p = some pc.1 then S p else 0)).sum) :=
      Finset.sum_congr rfl fun p _ => hper_p p
    rw [hsum_eq]
    unfold boxBdryZ push2Chain
    have hswap : ∀ (pcs : List (BoxAddr × F3)),
        ∑ p : Plaquette4D M,
          ((pcs.map fun pc => pc.2.toZMod * (if clampPlaq M h p = some pc.1 then S p else 0)).sum) =
        ((pcs.map fun pc =>
          pc.2.toZMod * ∑ p : Plaquette4D M, if clampPlaq M h p = some pc.1 then S p else 0).sum) := by
      intro pcs; induction pcs with
      | nil => simp
      | cons pc tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]
    exact hswap (linkIncidentPlaqs ea)
  rw [← hterm1, ← hterm2]
  exact hsum0

private theorem exists_avoiding_cut {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    (S : Plaquette4D M → ZMod 3)
    (hcard : (Finset.univ.filter fun p => S p ≠ 0).card ≤ 56) :
    ∃ h : Fin 4 → ZMod M,
      (∀ d : Fin 4, ∀ (j : ℕ), j < 6 → h d ≠ (j : ZMod M)) ∧
      (∀ p : Plaquette4D M, S p ≠ 0 → ∀ d : Fin 4, p.1.1 d ≠ h d) := by
  let suppS := Finset.univ.filter fun p : Plaquette4D M => S p ≠ 0
  have hex_d : ∀ d : Fin 4, ∃ hd : ZMod M,
      (∀ (j : ℕ), j < 6 → hd ≠ (j : ZMod M)) ∧ (∀ p ∈ suppS, p.1.1 d ≠ hd) := by
    intro d
    let box6 : Finset (ZMod M) := (Finset.range 6).image (fun j : ℕ => (j : ZMod M))
    let suppProj : Finset (ZMod M) := suppS.image (fun p => p.1.1 d)
    let bad : Finset (ZMod M) := box6 ∪ suppProj
    have hbad_lt : bad.card < (Finset.univ : Finset (ZMod M)).card := by
      have hc1 : box6.card ≤ 6 := (Finset.card_image_le).trans (by simp)
      have hc2 : suppProj.card ≤ 56 := (Finset.card_image_le).trans hcard
      have hcu : bad.card ≤ box6.card + suppProj.card := Finset.card_union_le _ _
      have huniv : (Finset.univ : Finset (ZMod M)).card = M := ZMod.card M
      omega
    obtain ⟨hd, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    refine ⟨hd, ?_, ?_⟩
    · intro j hj heq
      apply hnot
      subst heq
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · intro p hp heq
      apply hnot
      subst heq
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  refine ⟨fun d => Classical.choose (hex_d d), ?_, ?_⟩
  · intro d j hj
    exact (Classical.choose_spec (hex_d d)).1 j hj
  · intro p hSp d
    have hp : p ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hSp⟩
    exact (Classical.choose_spec (hex_d d)).2 p hp

private theorem torus_minimal_z3_lower_bound_aux {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    (V : Finset BoxAddr)
    (hV_box : ∀ (B : BoxAddr → ZMod 3),
      (∀ pa, isValidPlaqAddr pa = false → B pa = 0) →
      (∀ ea, isValidLinkAddr ea = true → cFluxBoxZ ea + boxBdryZ B ea = 0) →
      56 ≤ (V.filter fun pa => B pa ≠ 0).card)
    (S : Plaquette4D M → ZMod 3)
    (hbdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S e = 0) :
    56 ≤ (Finset.univ.filter fun p => S p ≠ 0).card := by
  by_cases h56 : 56 ≤ (Finset.univ.filter fun p => S p ≠ 0).card
  · exact h56
  · have hle56 : (Finset.univ.filter fun p => S p ≠ 0).card ≤ 56 := by omega
    obtain ⟨h, hh_box, hh_supp⟩ := exists_avoiding_cut hM S hle56
    have hbox := hV_box (push2Chain M h S)
      (fun _ hinv => push2Chain_eq_zero_of_invalid h S hinv)
      (fun _ hea => push2Chain_cancels_cFluxBoxZ (by omega) h hh_box S hh_supp hbdry hea)
    let suppBox := V.filter fun pa => push2Chain M h S pa ≠ 0
    let suppS := Finset.univ.filter fun p : Plaquette4D M => S p ≠ 0
    have hex_pre : ∀ pa ∈ suppBox, ∃ p ∈ suppS, clampPlaq M h p = some pa := by
      intro pa hpa
      have hnz : push2Chain M h S pa ≠ 0 := (Finset.mem_filter.mp hpa).2
      unfold push2Chain at hnz
      by_contra hnone
      simp only [not_exists, not_and] at hnone
      apply hnz
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hSp : S p = 0
      · simp [hSp]
      · have hp : p ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hSp⟩
        simp [hnone p hp]
    let f : BoxAddr → Plaquette4D M := fun pa =>
      if hpa : pa ∈ suppBox then Classical.choose (hex_pre pa hpa) else embedBoxPlaq M pa
    have hf_mem : ∀ pa ∈ suppBox, f pa ∈ suppS := fun pa hpa => by
      simp only [f, hpa, ↓reduceDIte]; exact (Classical.choose_spec (hex_pre pa hpa)).1
    have hf_cp : ∀ pa ∈ suppBox, clampPlaq M h (f pa) = some pa := fun pa hpa => by
      simp only [f, hpa, ↓reduceDIte]; exact (Classical.choose_spec (hex_pre pa hpa)).2
    have hf_inj : Set.InjOn f suppBox := by
      intro a ha b hb hab
      have h1 := hf_cp a ha
      have h2 := hf_cp b hb
      rw [hab] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hcard_le : suppBox.card ≤ suppS.card :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    exact le_trans hbox hcard_le

/-- **Global Periodic-Torus `ℤ₃` Spanning Lower Bound (`M ≥ 63`)**:
Every `ZMod 3` 2-chain `S : Plaquette4D M → ZMod 3` on `(ℤ / M ℤ)⁴` whose boundary cancels the
`ℤ₃` flux of `witnessLoop M` has support cardinality `≥ 56`. -/
theorem torus_minimal_z3_lower_bound {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    (S : Plaquette4D M → ZMod 3)
    (hbdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S e = 0) :
    56 ≤ (Finset.univ.filter fun p => S p ≠ 0).card :=
  torus_minimal_z3_lower_bound_aux hM validPlaqFinset
    (fun B h1 h2 => (box_minimal_z3_surface_unique B h1 h2).1) S hbdry

private theorem minimal_z3_surface_unique_aux {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    (V : Finset BoxAddr)
    (hV_iff : ∀ pa, pa ∈ V ↔ isValidPlaqAddr pa = true)
    (hV_box : ∀ (B : BoxAddr → ZMod 3),
      (∀ pa, isValidPlaqAddr pa = false → B pa = 0) →
      (∀ ea, isValidLinkAddr ea = true → cFluxBoxZ ea + boxBdryZ B ea = 0) →
      56 ≤ (V.filter fun pa => B pa ≠ 0).card ∧
        ((V.filter fun pa => B pa ≠ 0).card ≤ 56 → ∀ pa, B pa = sigmaBoxZ pa))
    (hV_card56 : (V.filter fun pa => sigmaBoxZ pa ≠ 0).card = 56)
    (sigT : Plaquette4D M → ZMod 3)
    (hsigT_def : ∀ p, sigT p = ∑ pa ∈ V, if embedBoxPlaq M pa = p then sigmaBoxZ pa else 0)
    (hsigT_emb : ∀ pa, isValidPlaqAddr pa = true → sigT (embedBoxPlaq M pa) = sigmaBoxZ pa)
    (S : Plaquette4D M → ZMod 3)
    (hbdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S e = 0) :
    56 ≤ (Finset.univ.filter fun p => S p ≠ 0).card ∧
      ((Finset.univ.filter fun p => S p ≠ 0).card ≤ 56 → ∀ p, S p = sigT p) := by
  have hmin := torus_minimal_z3_lower_bound_aux hM V (fun B h1 h2 => (hV_box B h1 h2).1) S hbdry
  refine ⟨hmin, fun hle56 => ?_⟩
  obtain ⟨h, hh_box, hh_supp⟩ := exists_avoiding_cut hM S hle56
  obtain ⟨hbox_min, hbox_uniq⟩ := hV_box (push2Chain M h S)
    (fun _ hinv => push2Chain_eq_zero_of_invalid h S hinv)
    (fun _ hea => push2Chain_cancels_cFluxBoxZ (by omega) h hh_box S hh_supp hbdry hea)
  let suppBox := V.filter fun pa => push2Chain M h S pa ≠ 0
  let suppS := Finset.univ.filter fun p : Plaquette4D M => S p ≠ 0
  have hsuppS_le : suppS.card ≤ 56 := hle56
  have hex_pre : ∀ pa ∈ suppBox, ∃ p ∈ suppS, clampPlaq M h p = some pa := by
    intro pa hpa
    have hnz : push2Chain M h S pa ≠ 0 := (Finset.mem_filter.mp hpa).2
    unfold push2Chain at hnz
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    apply hnz
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hSp : S p = 0
    · simp [hSp]
    · have hp : p ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hSp⟩
      simp [hnone p hp]
  let f : BoxAddr → Plaquette4D M := fun pa =>
    if hpa : pa ∈ suppBox then Classical.choose (hex_pre pa hpa) else embedBoxPlaq M pa
  have hf_mem : ∀ pa ∈ suppBox, f pa ∈ suppS := fun pa hpa => by
    simp only [f, hpa, ↓reduceDIte]; exact (Classical.choose_spec (hex_pre pa hpa)).1
  have hf_cp : ∀ pa ∈ suppBox, clampPlaq M h (f pa) = some pa := fun pa hpa => by
    simp only [f, hpa, ↓reduceDIte]; exact (Classical.choose_spec (hex_pre pa hpa)).2
  have hf_inj : Set.InjOn f suppBox := by
    intro a ha b hb hab
    have h1 := hf_cp a ha
    have h2 := hf_cp b hb
    rw [hab] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcard_le : suppBox.card ≤ suppS.card :=
    Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hpush_eq_sig : ∀ pa, push2Chain M h S pa = sigmaBoxZ pa :=
    hbox_uniq (le_trans hcard_le hsuppS_le)
  have hsuppBox_eq : suppBox = V.filter (fun pa => sigmaBoxZ pa ≠ 0) := by
    ext pa
    simp [suppBox, hpush_eq_sig]
  have hsuppBox_card : suppBox.card = 56 := by
    rw [hsuppBox_eq, hV_card56]
  have himg_sub : suppBox.image f ⊆ suppS :=
    Finset.image_subset_iff.mpr hf_mem
  have himg_card : (suppBox.image f).card = 56 := by
    rw [Finset.card_image_of_injOn hf_inj, hsuppBox_card]
  have himg_eq_suppS : suppBox.image f = suppS :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hf_val : ∀ pa ∈ suppBox, S (f pa) = sigmaBoxZ pa := by
    intro pa hpa
    rw [← hpush_eq_sig pa]
    unfold push2Chain
    rw [Finset.sum_eq_single (f pa)]
    · simp [hf_cp pa hpa]
    · intro q _ hqne
      by_cases hSq : S q = 0
      · simp [hSq]
      · have hq_in : q ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hSq⟩
        rw [← himg_eq_suppS, Finset.mem_image] at hq_in
        rcases hq_in with ⟨pa', hpa', rfl⟩
        have hpa'_ne : pa' ≠ pa := fun heq => hqne (heq ▸ rfl)
        rw [hf_cp pa' hpa']
        simp [hpa'_ne]
    · intro hnot; exact absurd (Finset.mem_univ (f pa)) hnot
  have hin_plane_coords : ∀ p ∈ suppS,
      (∃ (k : ℕ), k < boxMaxNat p.1.2.1.val ∧ p.1.1 p.1.2.1 = (k : ZMod M)) ∧
      (∃ (k : ℕ), k < boxMaxNat p.1.2.2.val ∧ p.1.1 p.1.2.2 = (k : ZMod M)) := by
    intro p hp
    have hSp : S p ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [← himg_eq_suppS, Finset.mem_image] at hp
    rcases hp with ⟨pa, hpa, rfl⟩
    have hcp := hf_cp pa hpa
    unfold clampPlaq at hcp
    dsimp at hcp
    split_ifs at hcp with hboth
    rcases clampCoord_step_dichotomy h (f pa).1.2.1 (hh_box _) (hh_supp _ hSp _) with
      ⟨_, k1, hk1, hz1, _⟩ | heq1
    · rcases clampCoord_step_dichotomy h (f pa).1.2.2 (hh_box _) (hh_supp _ hSp _) with
        ⟨_, k2, hk2, hz2, _⟩ | heq2
      · exact ⟨⟨k1, hk1, hz1⟩, ⟨k2, hk2, hz2⟩⟩
      · omega
    · omega
  have hall_coords_in_box : ∀ p ∈ suppS, ∀ ρ : Fin 4,
      ∃ (k : ℕ), k ≤ boxMaxNat ρ.val ∧ p.1.1 ρ = (k : ZMod M) := by
    intro p₀ hp₀ ρ
    by_contra hnot_box
    simp only [not_exists, not_and] at hnot_box
    set z_ρ : ZMod M := p₀.1.1 ρ
    have hz_not : ∀ (k : ℕ), k ≤ boxMaxNat ρ.val → z_ρ ≠ (k : ZMod M) := hnot_box
    let S' : Plaquette4D M → ZMod 3 := fun q => if q.1.1 ρ = z_ρ then 0 else S q
    have hS'_bdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S' e = 0 := by
      intro e
      by_cases he_z : e.1 ρ = z_ρ
      · have hw0 : wordLinkFlux e (witnessLoop M) = 0 := by
          have hc := cert_witnessLoopBox_simple
          unfold checkSimpleClosedBoxLoop at hc
          cases hγ : witnessLoopBoxIds with
          | nil => rw [hγ] at hc; cases hc
          | cons st0 tl =>
            rw [hγ] at hc
            simp only [Bool.and_eq_true, List.all_eq_true] at hc
            have hval : ∀ st ∈ witnessLoopBoxIds, isValidLinkAddr st.1 = true := by
              rw [hγ]; exact hc.1.1.1
            unfold wordLinkFlux witnessLoop
            rw [List.map_map]
            refine List.sum_eq_zero fun x hx => ?_
            rcases List.mem_map.mp hx with ⟨st, hst, rfl⟩
            rcases isValidLinkAddr_bounds (hval st hst) with ⟨b0, b1, b2, b3, _, _⟩
            have hst_ρ_le : st.1.coord ρ.val ≤ boxMaxNat ρ.val := by
              rcases ρ with ⟨rv, hrv⟩
              match rv with
              | 0 | 1 | 2 | 3 => simp only [BoxAddr.coord, boxMaxNat]; omega
              | _ + 4 => omega
            have hne_e : (embedBoxStep M st).1 ≠ e := by
              intro heq_e
              have h1 := congrFun (congrArg Prod.fst heq_e) ρ
              dsimp [embedBoxStep, embedBoxLink, embedBoxSite] at h1
              exact hz_not _ hst_ρ_le (he_z.symm.trans h1.symm)
            simp [hne_e]
        have hb0 : torusBdryZ S' e = 0 := by
          unfold torusBdryZ
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hqz : q.1.1 ρ = z_ρ
          · simp [S', hqz]
          · by_cases hSq : S q = 0
            · simp [S', hqz, hSq]
            · have hq_in : q ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hSq⟩
              have hpcoeff0 : plaqBdryCoeff q e = 0 := by
                obtain ⟨⟨k1, hk1, hq1⟩, ⟨k2, hk2, hq2⟩⟩ := hin_plane_coords q hq_in
                have hno_step : ∀ oe ∈ plaquetteWord q true, oe.1 ≠ e := by
                  intro oe hoe heq_oe
                  have hρ_eq : oe.1.1 ρ = z_ρ := (congrFun (congrArg Prod.fst heq_oe) ρ).trans he_z
                  unfold plaquetteWord at hoe
                  simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hoe
                  rcases hoe with rfl | rfl | rfl | rfl
                  · exact hqz hρ_eq
                  · by_cases hρμ : ρ = q.1.2.1
                    · rw [hρμ] at hρ_eq
                      simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_self] at hρ_eq
                      have hcast : q.1.1 q.1.2.1 + 1 = ((k1 + 1 : ℕ) : ZMod M) := by
                        rw [hq1, Nat.cast_add, Nat.cast_one]
                      have hk1_le : k1 + 1 ≤ boxMaxNat ρ.val := by rw [hρμ]; omega
                      exact hz_not (k1 + 1) hk1_le (hρ_eq.symm.trans hcast)
                    · simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_of_ne hρμ] at hρ_eq
                      exact hqz hρ_eq
                  · by_cases hρν : ρ = q.1.2.2
                    · rw [hρν] at hρ_eq
                      simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_self] at hρ_eq
                      have hcast : q.1.1 q.1.2.2 + 1 = ((k2 + 1 : ℕ) : ZMod M) := by
                        rw [hq2, Nat.cast_add, Nat.cast_one]
                      have hk2_le : k2 + 1 ≤ boxMaxNat ρ.val := by rw [hρν]; omega
                      exact hz_not (k2 + 1) hk2_le (hρ_eq.symm.trans hcast)
                    · simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_of_ne hρν] at hρ_eq
                      exact hqz hρ_eq
                  · exact hqz hρ_eq
                unfold plaqBdryCoeff wordLinkFlux
                refine List.sum_eq_zero fun x hx => ?_
                rcases List.mem_map.mp hx with ⟨oe, hoe, rfl⟩
                simp [hno_step oe hoe]
              rw [hpcoeff0, mul_zero]
        rw [hw0, hb0, add_zero]
      · rw [← hbdry e]
        congr 1
        unfold torusBdryZ
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hqz : q.1.1 ρ = z_ρ
        · by_cases hSq : S q = 0
          · simp [S', hqz, hSq]
          · have hq_in : q ∈ suppS := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hSq⟩
            obtain ⟨⟨k1, hk1, hq1⟩, ⟨k2, hk2, hq2⟩⟩ := hin_plane_coords q hq_in
            have hρ_ne_μ : ρ ≠ q.1.2.1 := fun h => by
              rw [h] at hqz hz_not; exact hz_not k1 (by omega) (hqz.symm.trans hq1)
            have hρ_ne_ν : ρ ≠ q.1.2.2 := fun h => by
              rw [h] at hqz hz_not; exact hz_not k2 (by omega) (hqz.symm.trans hq2)
            have hpcoeff0 : plaqBdryCoeff q e = 0 := by
              have hno_step : ∀ oe ∈ plaquetteWord q true, oe.1 ≠ e := by
                intro oe hoe heq_oe
                have hρ_eq : oe.1.1 ρ = e.1 ρ := congrFun (congrArg Prod.fst heq_oe) ρ
                unfold plaquetteWord at hoe
                simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hoe
                rcases hoe with rfl | rfl | rfl | rfl
                · exact he_z (hρ_eq.symm.trans hqz)
                · simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_of_ne hρ_ne_μ] at hρ_eq
                  exact he_z (hρ_eq.symm.trans hqz)
                · simp only [shiftSite, Core.MeasureTheory.GaugeTheory.shiftSite, Function.update_of_ne hρ_ne_ν] at hρ_eq
                  exact he_z (hρ_eq.symm.trans hqz)
                · exact he_z (hρ_eq.symm.trans hqz)
              unfold plaqBdryCoeff wordLinkFlux
              refine List.sum_eq_zero fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨oe, hoe, rfl⟩
              simp [hno_step oe hoe]
            simp [S', hqz, hpcoeff0]
        · simp [S', hqz]
    have hS'_min56 :=
      torus_minimal_z3_lower_bound_aux hM V (fun B h1 h2 => (hV_box B h1 h2).1) S' hS'_bdry
    have hS'_ssub : (Finset.univ.filter fun q => S' q ≠ 0) ⊂ suppS := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun q hq => ?_, fun heq_set => ?_⟩
      · have hnz := (Finset.mem_filter.mp hq).2
        dsimp [S'] at hnz
        split_ifs at hnz with hqz
        · exact absurd rfl hnz
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnz⟩
      · have hp₀_in' : p₀ ∈ Finset.univ.filter (fun q => S' q ≠ 0) := heq_set.symm ▸ hp₀
        have hnz := (Finset.mem_filter.mp hp₀_in').2
        simp [S', z_ρ] at hnz
    have hS'_lt : (Finset.univ.filter fun q => S' q ≠ 0).card < suppS.card :=
      Finset.card_lt_card hS'_ssub
    omega
  have hf_eq_embed : ∀ pa ∈ suppBox, f pa = embedBoxPlaq M pa := by
    intro pa hpa
    have hp_in : f pa ∈ suppS := hf_mem pa hpa
    have hcp := hf_cp pa hpa
    unfold clampPlaq at hcp
    dsimp at hcp
    split_ifs at hcp with hboth
    simp only [Option.some.injEq] at hcp
    apply Subtype.ext
    apply Prod.ext
    · funext d
      obtain ⟨kd, hkd_le, hkd_eq⟩ := hall_coords_in_box (f pa) hp_in d
      have hclamp_kd : clampCoord M h d ((f pa).1.1 d) = kd := by
        rw [hkd_eq]; exact clampCoord_natCast h d (hh_box d) hkd_le
      have hpa_coord : pa.coord d.val = kd := by
        rw [← hcp, clampSiteAddr_coord, hclamp_kd]
      dsimp [embedBoxPlaq, embedBoxSite]
      rw [hkd_eq, hpa_coord]
    · have hpa_s : pa.s = planeSlotOf (f pa).1.2.1 (f pa).1.2.2 :=
        congrArg BoxAddr.s hcp.symm
      have hpdirs : planeDirs pa.s = ((f pa).1.2.1.val, (f pa).1.2.2.val) := by
        rw [hpa_s]; exact planeDirs_planeSlotOf (f pa).2
      apply Prod.ext <;> apply Fin.ext <;> dsimp [embedBoxPlaq]
      · exact (congrArg Prod.fst hpdirs).symm
      · exact (congrArg Prod.snd hpdirs).symm
  intro p
  by_cases hp_in : p ∈ suppS
  · rw [← himg_eq_suppS, Finset.mem_image] at hp_in
    rcases hp_in with ⟨pa, hpa, rfl⟩
    have hval_S := hf_val pa hpa
    rw [hf_eq_embed pa hpa] at hval_S ⊢
    have hpa_valid : isValidPlaqAddr pa = true :=
      (hV_iff pa).mp (Finset.mem_filter.mp hpa).1
    rw [hval_S, hsigT_emb pa hpa_valid]
  · have hSp0 : S p = 0 := by
      by_contra hnz
      exact hp_in (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnz⟩)
    rw [hSp0, hsigT_def p]
    symm
    refine Finset.sum_eq_zero fun pa hpa => ?_
    by_cases hsig0 : sigmaBoxZ pa = 0
    · simp [hsig0]
    · have hpa_supp : pa ∈ suppBox := by
        rw [hsuppBox_eq]
        exact Finset.mem_filter.mpr ⟨hpa, hsig0⟩
      have hf_mem_p : embedBoxPlaq M pa ∈ suppS := by
        rw [← hf_eq_embed pa hpa_supp]; exact hf_mem pa hpa_supp
      have hne : embedBoxPlaq M pa ≠ p := fun heq => hp_in (heq ▸ hf_mem_p)
      simp [hne]

/-- **Global Periodic-Torus `ℤ₃` Minimal-Surface Uniqueness Theorem (`M ≥ 63`)**:
On `(ℤ / M ℤ)⁴` (`M ≥ 63`), every `ZMod 3` 2-chain `S` whose boundary cancels `witnessLoop M`
satisfies `56 ≤ #{p | S p ≠ 0}`, and `#{p | S p ≠ 0} ≤ 56` implies `S = sigmaTorus M`. -/
theorem minimal_z3_surface_unique {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    (S : Plaquette4D M → ZMod 3)
    (hbdry : ∀ e : Link4D M, wordLinkFlux e (witnessLoop M) + torusBdryZ S e = 0) :
    56 ≤ (Finset.univ.filter fun p => S p ≠ 0).card ∧
      ((Finset.univ.filter fun p => S p ≠ 0).card ≤ 56 → ∀ p, S p = sigmaTorus M p) :=
  minimal_z3_surface_unique_aux hM validPlaqFinset mem_validPlaqFinset_iff
    box_minimal_z3_surface_unique card_filter_sigmaBoxZ_ne_zero
    (sigmaTorus M) (fun _ => rfl) (fun _ hpa => sigmaTorus_embedBoxPlaq (by omega) hpa)
    S hbdry

end TruthMines.YangMills4DSU3Griffiths
