/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TruthMines.Results.YangMills4DStationaryGap.EulerLagrange

/-!
# Non-Stationary Single-Plaquette Dislocation Trigger Contrast Theorem on `ℤ⁴`

Proves constructively that **without stationarity (`IsStationaryWilsonZ4`)**, pinning an elementary
plaquette on `ℤ⁴` to the maximal center-flip holonomy `-I₂ ∈ Z(SU(2))` (`plaquetteDefectZ4 = 2`)
can be realized by a compactly supported `U(1) ⊂ SU(2)` link configuration (`fourLinkTriggerConfig`,
non-trivial on only the 4 boundary links of the origin plaquette) with exact closed-form total
Wilson defect action
`wilsonDefectActionZ4 fourLinkTriggerConfig = 22 - 10 * √2 ≈ 7.85786 < 8 < 12 * π² / 11`.

## Structural Role
1. **Sharpness of the stationarity hypothesis**: Demonstrates that `IsStationaryWilsonZ4 U` is
   strictly indispensable for the Pugh–Teper / DeGrand–Hasenfratz–Zhu `12 π² / 11` classical
   dislocation action threshold on `ℤ⁴` (in contrast to `centerFlipConfig` at `S_def = 12` and
   Clause 2's stationary vacuum isolation up to `12 π² / 11`).
2. **Multiscale UV renormalization-group interface**: Establishes in Lean 4 that a single-plaquette
   large-field trigger condition (`plaquetteDefectZ4 U p₀ ≥ δ₀`, even at the maximal threshold
   `δ₀ = 2`) never enforces `wilsonDefectActionZ4 U ≥ 12 π² / 11` on unconstrained finite-action
   `SU(2)` fields on `ℤ⁴`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-! ### 1. Group Homomorphism Laws for `su2RotSUN 0` -/

theorem su2RotMat_add (c : Fin 3) (s t : ℝ) :
    su2RotMat c s * su2RotMat c t = su2RotMat c (s + t) := by
  unfold su2RotMat
  have hcos : (Real.cos (s + t) : ℂ) =
      (Real.cos s : ℂ) * (Real.cos t : ℂ) - (Real.sin s : ℂ) * (Real.sin t : ℂ) := by
    exact_mod_cast Real.cos_add s t
  have hsin : (Real.sin (s + t) : ℂ) =
      (Real.sin s : ℂ) * (Real.cos t : ℂ) + (Real.cos s : ℂ) * (Real.sin t : ℂ) := by
    exact_mod_cast Real.sin_add s t
  calc ((Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s : ℂ) • su2Gen c) *
          ((Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin t : ℂ) • su2Gen c)
      = ((Real.cos s : ℂ) * (Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sin s : ℂ) * (Real.cos t : ℂ) + (Real.cos s : ℂ) * (Real.sin t : ℂ)) • su2Gen c +
          ((Real.sin s : ℂ) * (Real.sin t : ℂ)) • (su2Gen c * su2Gen c) := by
        ext i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = ((Real.cos s : ℂ) * (Real.cos t : ℂ) - (Real.sin s : ℂ) * (Real.sin t : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.sin s : ℂ) * (Real.cos t : ℂ) + (Real.cos s : ℂ) * (Real.sin t : ℂ)) • su2Gen c := by
        rw [su2Gen_sq]
        ext i j
        simp only [smul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = _ := by rw [← hcos, ← hsin]

theorem su2RotSUN_mul (c : Fin 3) (s t : ℝ) :
    su2RotSUN c s * su2RotSUN c t = su2RotSUN c (s + t) := by
  ext : 1
  exact su2RotMat_add c s t

theorem su2RotSUN_inv (c : Fin 3) (t : ℝ) :
    (su2RotSUN c t)⁻¹ = su2RotSUN c (-t) := by
  apply mul_left_cancel (a := su2RotSUN c t)
  rw [mul_inv_cancel, su2RotSUN_mul, add_neg_cancel, su2RotSUN_zero]

theorem su2RotSUN_trace_re (c : Fin 3) (t : ℝ) :
    (su2RotSUN c t).1.trace.re = 2 * Real.cos t := by
  have hgen_tr : (su2Gen c).trace.re = 0 := by
    fin_cases c <;> simp [su2Gen, Matrix.trace_fin_two]
  change (su2RotMat c t).trace.re = 2 * Real.cos t
  unfold su2RotMat
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hgen_tr, mul_zero, add_zero]
  have h2 : ((2 : ℂ)).re = 2 := by norm_num
  rw [h2]
  ring

/-- Any `U(1) ⊂ SU(2)` link field `e ↦ su2RotSUN c (θ e)` has plaquette defect
`1 - cos(θ(e₁) + θ(e₂) - θ(e₃) - θ(e₄))` on every plaquette `p : PlaquetteZ4`. -/
theorem plaquetteDefectZ4_su2RotSUN (c : Fin 3) (θ : LinkZ4 → ℝ) (p : PlaquetteZ4) :
    plaquetteDefectZ4 (fun e => su2RotSUN c (θ e)) p =
      1 - Real.cos (θ (p.1.1, p.1.2.1) + θ (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) -
        θ (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) - θ (p.1.1, p.1.2.2)) := by
  have hhol : plaquetteHolonomyZ4 (fun e => su2RotSUN c (θ e)) p =
      su2RotSUN c (θ (p.1.1, p.1.2.1) + θ (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) -
        θ (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) - θ (p.1.1, p.1.2.2)) := by
    unfold plaquetteHolonomyZ4
    rw [su2RotSUN_inv, su2RotSUN_inv, su2RotSUN_mul, su2RotSUN_mul, su2RotSUN_mul]
    congr 1
  unfold plaquetteDefectZ4
  rw [hhol, su2RotSUN_trace_re]
  ring

/-! ### 2. The 4-Link Compactly Supported Quarter-Turn Trigger Configuration -/

/-- Explicit integer-coordinate site constructor `(a, b, c, d) ∈ ℤ⁴`. -/
def mkSite4 (x₀ x₁ x₂ x₃ : ℤ) : SiteZ4
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

/-- The origin `(0, 1)`-plane plaquette `p₀ = ((0,0,0,0), 0, 1)`. -/
def originPlaq01 : PlaquetteZ4 := mkPlaq originSiteZ4 0 1 (by decide)

/-- The 4 boundary links of `originPlaq01`. -/
def triggerLink1 : LinkZ4 := (originSiteZ4, 0)
def triggerLink2 : LinkZ4 := (shiftSiteZ4 originSiteZ4 0, 1)
def triggerLink3 : LinkZ4 := (shiftSiteZ4 originSiteZ4 1, 0)
def triggerLink4 : LinkZ4 := (originSiteZ4, 1)

/-- Signed quarter-turn phase `± π / 4` on the 4 boundary links of `originPlaq01`, `0` elsewhere. -/
noncomputable def fourLinkTriggerPhase (e : LinkZ4) : ℝ :=
  if e = triggerLink1 ∨ e = triggerLink2 then Real.pi / 4
  else if e = triggerLink3 ∨ e = triggerLink4 then -(Real.pi / 4)
  else 0

/-- Compactly supported 4-link `SU(2)` configuration pinning `originPlaq01` to `-I₂`. -/
noncomputable def fourLinkTriggerConfig : LinkField (SUN 2) :=
  fun e => su2RotSUN 0 (fourLinkTriggerPhase e)

private def plaqKey (p : PlaquetteZ4) : ℤ × ℤ × ℤ × ℤ × ℕ × ℕ :=
  (p.1.1 0, p.1.1 1, p.1.1 2, p.1.1 3, p.1.2.1.1, p.1.2.2.1)

private theorem tuple6_eq {A B C D E F : Type*} {a a' : A} {b b' : B} {c c' : C}
    {d d' : D} {e e' : E} {f f' : F}
    (h : (a, b, c, d, e, f) = (a', b', c', d', e', f')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' :=
  ⟨congrArg Prod.fst h,
   congrArg (fun t => t.2.1) h,
   congrArg (fun t => t.2.2.1) h,
   congrArg (fun t => t.2.2.2.1) h,
   congrArg (fun t => t.2.2.2.2.1) h,
   congrArg (fun t => t.2.2.2.2.2) h⟩

private theorem tuple5_eq {A B C D E : Type*} {a a' : A} {b b' : B} {c c' : C}
    {d d' : D} {e e' : E}
    (h : (a, b, c, d, e) = (a', b', c', d', e')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' :=
  ⟨congrArg Prod.fst h,
   congrArg (fun t => t.2.1) h,
   congrArg (fun t => t.2.2.1) h,
   congrArg (fun t => t.2.2.2.1) h,
   congrArg (fun t => t.2.2.2.2) h⟩

private theorem plaq_eq_iff_key (p q : PlaquetteZ4) : p = q ↔ plaqKey p = plaqKey q := by
  constructor
  · rintro rfl; rfl
  · intro h
    rcases p with ⟨⟨xp, μp, νp⟩, _⟩
    rcases q with ⟨⟨xq, μq, νq⟩, _⟩
    dsimp [plaqKey] at h
    rcases tuple6_eq h with ⟨h0, h1, h2, h3, hμ, hν⟩
    apply Subtype.ext; apply Prod.ext
    · ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · exact Prod.ext (Fin.ext hμ) (Fin.ext hν)

private theorem link_eq_iff_key (e f : LinkZ4) :
    e = f ↔ (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (f.1 0, f.1 1, f.1 2, f.1 3, f.2.1) := by
  constructor
  · rintro rfl; rfl
  · intro h
    rcases e with ⟨xe, μe⟩; rcases f with ⟨xf, μf⟩
    rcases tuple5_eq h with ⟨h0, h1, h2, h3, hμ⟩
    refine Prod.ext ?_ (Fin.ext hμ)
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private def neighborPlaquettes20 : List PlaquetteZ4 :=
  [ -- 5 non-origin plaquettes incident to `triggerLink1 = ((0,0,0,0), 0)`
    mkPlaq (mkSite4 0 (-1) 0 0) 0 1 (by decide),
    mkPlaq (mkSite4 0 0 0 0) 0 2 (by decide),
    mkPlaq (mkSite4 0 0 (-1) 0) 0 2 (by decide),
    mkPlaq (mkSite4 0 0 0 0) 0 3 (by decide),
    mkPlaq (mkSite4 0 0 0 (-1)) 0 3 (by decide),
    -- 5 non-origin plaquettes incident to `triggerLink3 = ((0,1,0,0), 0)`
    mkPlaq (mkSite4 0 1 0 0) 0 1 (by decide),
    mkPlaq (mkSite4 0 1 0 0) 0 2 (by decide),
    mkPlaq (mkSite4 0 1 (-1) 0) 0 2 (by decide),
    mkPlaq (mkSite4 0 1 0 0) 0 3 (by decide),
    mkPlaq (mkSite4 0 1 0 (-1)) 0 3 (by decide),
    -- 5 non-origin plaquettes incident to `triggerLink4 = ((0,0,0,0), 1)`
    mkPlaq (mkSite4 (-1) 0 0 0) 0 1 (by decide),
    mkPlaq (mkSite4 0 0 0 0) 1 2 (by decide),
    mkPlaq (mkSite4 0 0 (-1) 0) 1 2 (by decide),
    mkPlaq (mkSite4 0 0 0 0) 1 3 (by decide),
    mkPlaq (mkSite4 0 0 0 (-1)) 1 3 (by decide),
    -- 5 non-origin plaquettes incident to `triggerLink2 = ((1,0,0,0), 1)`
    mkPlaq (mkSite4 1 0 0 0) 0 1 (by decide),
    mkPlaq (mkSite4 1 0 0 0) 1 2 (by decide),
    mkPlaq (mkSite4 1 0 (-1) 0) 1 2 (by decide),
    mkPlaq (mkSite4 1 0 0 0) 1 3 (by decide),
    mkPlaq (mkSite4 1 0 0 (-1)) 1 3 (by decide) ]

private def neighborFinset20 : Finset PlaquetteZ4 := neighborPlaquettes20.toFinset

private theorem nodup_neighborPlaquettes20 : neighborPlaquettes20.Nodup := by
  have hkeys : (neighborPlaquettes20.map plaqKey).Nodup := by decide
  exact List.Nodup.of_map plaqKey hkeys

private theorem card_neighborFinset20 : neighborFinset20.card = 20 := by
  unfold neighborFinset20
  rw [List.toFinset_card_of_nodup nodup_neighborPlaquettes20]
  rfl

private theorem originPlaq01_not_mem_neighborFinset20 : originPlaq01 ∉ neighborFinset20 := by
  intro hm
  unfold neighborFinset20 at hm
  rw [List.mem_toFinset] at hm
  have hk : plaqKey originPlaq01 ∈ neighborPlaquettes20.map plaqKey :=
    List.mem_map_of_mem (f := plaqKey) hm
  have hnot : plaqKey originPlaq01 ∉ neighborPlaquettes20.map plaqKey := by decide
  exact hnot hk

private def activeTriggerPlaquettes : Finset PlaquetteZ4 :=
  insert originPlaq01 neighborFinset20

theorem plaquetteDefectZ4_fourLinkTriggerConfig_origin :
    plaquetteDefectZ4 fourLinkTriggerConfig originPlaq01 = 2 := by
  unfold fourLinkTriggerConfig
  rw [plaquetteDefectZ4_su2RotSUN]
  have h1 : (originPlaq01.1.1, originPlaq01.1.2.1) = triggerLink1 := rfl
  have h2 : (shiftSiteZ4 originPlaq01.1.1 originPlaq01.1.2.1, originPlaq01.1.2.2) = triggerLink2 := rfl
  have h3 : (shiftSiteZ4 originPlaq01.1.1 originPlaq01.1.2.2, originPlaq01.1.2.1) = triggerLink3 := rfl
  have h4 : (originPlaq01.1.1, originPlaq01.1.2.2) = triggerLink4 := rfl
  rw [h1, h2, h3, h4]
  have hp1 : fourLinkTriggerPhase triggerLink1 = Real.pi / 4 := by
    unfold fourLinkTriggerPhase; simp
  have hp2 : fourLinkTriggerPhase triggerLink2 = Real.pi / 4 := by
    unfold fourLinkTriggerPhase; simp
  have h31 : triggerLink3 ≠ triggerLink1 := by rw [Ne, link_eq_iff_key]; decide
  have h32 : triggerLink3 ≠ triggerLink2 := by rw [Ne, link_eq_iff_key]; decide
  have h41 : triggerLink4 ≠ triggerLink1 := by rw [Ne, link_eq_iff_key]; decide
  have h42 : triggerLink4 ≠ triggerLink2 := by rw [Ne, link_eq_iff_key]; decide
  have hp3 : fourLinkTriggerPhase triggerLink3 = -(Real.pi / 4) := by
    unfold fourLinkTriggerPhase; simp [h31, h32]
  have hp4 : fourLinkTriggerPhase triggerLink4 = -(Real.pi / 4) := by
    unfold fourLinkTriggerPhase; simp [h41, h42]
  rw [hp1, hp2, hp3, hp4]
  have harg : Real.pi / 4 + Real.pi / 4 - -(Real.pi / 4) - -(Real.pi / 4) = Real.pi := by ring
  rw [harg, Real.cos_pi]
  norm_num

private theorem eval_triggerPhase_of_flags (e : LinkZ4) :
    fourLinkTriggerPhase e =
      if (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 0, 0, 0, 0) ∨
         (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (1, 0, 0, 0, 1) then Real.pi / 4
      else if (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 1, 0, 0, 0) ∨
              (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 0, 0, 0, 1) then -(Real.pi / 4)
      else 0 := by
  have hk1 : e = triggerLink1 ↔ (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 0, 0, 0, 0) := by
    rw [link_eq_iff_key]; rfl
  have hk2 : e = triggerLink2 ↔ (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (1, 0, 0, 0, 1) := by
    rw [link_eq_iff_key]; rfl
  have hk3 : e = triggerLink3 ↔ (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 1, 0, 0, 0) := by
    rw [link_eq_iff_key]; rfl
  have hk4 : e = triggerLink4 ↔ (e.1 0, e.1 1, e.1 2, e.1 3, e.2.1) = (0, 0, 0, 0, 1) := by
    rw [link_eq_iff_key]; rfl
  unfold fourLinkTriggerPhase
  simp only [hk1, hk2, hk3, hk4]

private theorem plaquetteDefectZ4_fourLinkTriggerConfig_of_mem_neighbor
    {p : PlaquetteZ4} (hp : p ∈ neighborFinset20) :
    plaquetteDefectZ4 fourLinkTriggerConfig p = 1 - Real.sqrt 2 / 2 := by
  unfold neighborFinset20 at hp
  rw [List.mem_toFinset] at hp
  unfold fourLinkTriggerConfig
  rw [plaquetteDefectZ4_su2RotSUN]
  simp only [eval_triggerPhase_of_flags]
  unfold neighborPlaquettes20 at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [mkPlaq, mkSite4, shiftSiteZ4, Function.update]
    norm_num [Real.cos_pi_div_four]

private theorem mem_activeTriggerPlaquettes_of_link_eq {p : PlaquetteZ4}
    (h : (p.1.1, p.1.2.1) = triggerLink1 ∨ (p.1.1, p.1.2.1) = triggerLink2 ∨
         (p.1.1, p.1.2.1) = triggerLink3 ∨ (p.1.1, p.1.2.1) = triggerLink4 ∨
         (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) = triggerLink1 ∨
         (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) = triggerLink2 ∨
         (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) = triggerLink3 ∨
         (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) = triggerLink4 ∨
         (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) = triggerLink1 ∨
         (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) = triggerLink2 ∨
         (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) = triggerLink3 ∨
         (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) = triggerLink4 ∨
         (p.1.1, p.1.2.2) = triggerLink1 ∨ (p.1.1, p.1.2.2) = triggerLink2 ∨
         (p.1.1, p.1.2.2) = triggerLink3 ∨ (p.1.1, p.1.2.2) = triggerLink4) :
    p ∈ activeTriggerPlaquettes := by
  -- Use `incidentPlaquettesZ4`? Even simpler: solve integer linear equations for `(x 0, x 1, x 2, x 3)`:
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  suffices hk : (x 0, x 1, x 2, x 3, μ.1, ν.1) = plaqKey originPlaq01 ∨
      (x 0, x 1, x 2, x 3, μ.1, ν.1) ∈ neighborPlaquettes20.map plaqKey by
    unfold activeTriggerPlaquettes neighborFinset20
    rw [Finset.mem_insert, List.mem_toFinset]
    rcases hk with h0 | hn
    · exact Or.inl ((plaq_eq_iff_key ⟨(x, μ, ν), hlt⟩ originPlaq01).mpr h0)
    · obtain ⟨q, hqm, hqk⟩ := List.mem_map.mp hn
      exact Or.inr (((plaq_eq_iff_key ⟨(x, μ, ν), hlt⟩ q).mpr hqk.symm) ▸ hqm)
  dsimp only at h
  rcases h with h1 | h1 | h1 | h1 | h2 | h2 | h2 | h2 |
                h3 | h3 | h3 | h3 | h4 | h4 | h4 | h4
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h2 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink1.1 μ := by
      dsimp [triggerLink1]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h2 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink2.1 μ := by
      dsimp [triggerLink2]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h2 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink3.1 μ := by
      dsimp [triggerLink3]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h2 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink4.1 μ := by
      dsimp [triggerLink4]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h3 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink1.1 ν := by
      dsimp [triggerLink1]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h3 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink2.1 ν := by
      dsimp [triggerLink2]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h3 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink3.1 ν := by
      dsimp [triggerLink3]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h3 with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 triggerLink4.1 ν := by
      dsimp [triggerLink4]; rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'; fin_cases ν <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; fin_cases μ <;> first | exact absurd hlt (by decide) | decide
  · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩; fin_cases μ <;> first | exact absurd hlt (by decide) | decide

private theorem fourLinkTriggerPhase_eq_zero_of_ne {e : LinkZ4}
    (h1 : e ≠ triggerLink1) (h2 : e ≠ triggerLink2)
    (h3 : e ≠ triggerLink3) (h4 : e ≠ triggerLink4) :
    fourLinkTriggerPhase e = 0 := by
  unfold fourLinkTriggerPhase
  simp [h1, h2, h3, h4]

private theorem plaquetteDefectZ4_fourLinkTriggerConfig_of_notMem
    {p : PlaquetteZ4} (hp : p ∉ activeTriggerPlaquettes) :
    plaquetteDefectZ4 fourLinkTriggerConfig p = 0 := by
  unfold fourLinkTriggerConfig
  rw [plaquetteDefectZ4_su2RotSUN]
  have hz1 : fourLinkTriggerPhase (p.1.1, p.1.2.1) = 0 :=
    fourLinkTriggerPhase_eq_zero_of_ne
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inl h)))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inl h))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inl h)))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hz2 : fourLinkTriggerPhase (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) = 0 :=
    fourLinkTriggerPhase_eq_zero_of_ne
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  have hz3 : fourLinkTriggerPhase (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) = 0 :=
    fourLinkTriggerPhase_eq_zero_of_ne
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  have hz4 : fourLinkTriggerPhase (p.1.1, p.1.2.2) = 0 :=
    fourLinkTriggerPhase_eq_zero_of_ne
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
      (fun h => hp (mem_activeTriggerPlaquettes_of_link_eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))))))))
  rw [hz1, hz2, hz3, hz4]
  simp

theorem hasFiniteWilsonActionZ4_fourLinkTriggerConfig :
    HasFiniteWilsonActionZ4 fourLinkTriggerConfig :=
  summable_of_ne_finset_zero fun _ hp => plaquetteDefectZ4_fourLinkTriggerConfig_of_notMem hp

/-- **Exact Closed-Form Action of the 4-Link Maximal-Defect Witness**:
`wilsonDefectActionZ4 fourLinkTriggerConfig = 22 - 10 * √2`. -/
theorem wilsonDefectActionZ4_fourLinkTriggerConfig :
    wilsonDefectActionZ4 fourLinkTriggerConfig = 22 - 10 * Real.sqrt 2 := by
  unfold wilsonDefectActionZ4
  rw [tsum_eq_sum fun _ hp => plaquetteDefectZ4_fourLinkTriggerConfig_of_notMem hp]
  unfold activeTriggerPlaquettes
  rw [Finset.sum_insert originPlaq01_not_mem_neighborFinset20,
      plaquetteDefectZ4_fourLinkTriggerConfig_origin]
  have hsum : ∑ p ∈ neighborFinset20, plaquetteDefectZ4 fourLinkTriggerConfig p =
      ∑ _p ∈ neighborFinset20, (1 - Real.sqrt 2 / 2 : ℝ) :=
    Finset.sum_congr rfl fun p hp => plaquetteDefectZ4_fourLinkTriggerConfig_of_mem_neighbor hp
  rw [hsum, Finset.sum_const, card_neighborFinset20]
  norm_num
  ring

theorem wilsonDefectActionZ4_fourLinkTriggerConfig_lt_eight :
    wilsonDefectActionZ4 fourLinkTriggerConfig < 8 := by
  rw [wilsonDefectActionZ4_fourLinkTriggerConfig]
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem wilsonDefectActionZ4_fourLinkTriggerConfig_lt_threshold :
    wilsonDefectActionZ4 fourLinkTriggerConfig < 12 * Real.pi ^ 2 / 11 := by
  have hlt8 := wilsonDefectActionZ4_fourLinkTriggerConfig_lt_eight
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  linarith

/-- **Non-Stationary Single-Plaquette Dislocation Trigger Contrast Theorem on `ℤ⁴`**:
There exists a finite-action (compactly supported) non-pure-gauge `SU(2)` link configuration on
`ℤ⁴` attaining the maximal elementary plaquette defect `2` (`U_{p₀} = -I₂`) while having total
Wilson defect action strictly below `8 < 12 * π² / 11`, proving that stationarity
(`IsStationaryWilsonZ4`) is strictly necessary for the `12 * π² / 11` dislocation action gap. -/
theorem exists_finiteAction_maximalPlaquetteDefect_lt_twelve_pi_sq_div_eleven :
    ∃ U : LinkField (SUN 2),
      HasFiniteWilsonActionZ4 U ∧
      ¬ IsPureGaugeZ4 U ∧
      (∃ p₀ : PlaquetteZ4, plaquetteDefectZ4 U p₀ = 2) ∧
      wilsonDefectActionZ4 U < 12 * Real.pi ^ 2 / 11 := by
  refine ⟨fourLinkTriggerConfig,
    hasFiniteWilsonActionZ4_fourLinkTriggerConfig,
    ?_,
    ⟨originPlaq01, plaquetteDefectZ4_fourLinkTriggerConfig_origin⟩,
    wilsonDefectActionZ4_fourLinkTriggerConfig_lt_threshold⟩
  intro hpg
  have h0 := plaquetteDefectZ4_eq_zero_of_isPureGaugeZ4 (by decide) hpg originPlaq01
  have h2 := plaquetteDefectZ4_fourLinkTriggerConfig_origin
  linarith

end TruthMines.Results.YangMills4DStationaryGap
