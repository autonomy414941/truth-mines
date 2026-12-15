module

public import TruthMines.YangMills4DMassGap.Lattice4DWilson

/-!
# 4D Hypercubic Plaquette-Link Incidence Geometry and Single-Link Perturbation Formula

Combinatorial incidence geometry and left-perturbation trace identity on 4D periodic tori:
- Every oriented 4D plaquette has `4` distinct boundary links (`card_boundaryFinset`), and every
  directed link belongs to at most `6` oriented 4D plaquettes (`card_incidentPlaquettes_le_six`);
- Double-counting identity `∑ e, ∑ p ∈ incidentPlaquettes e, f p = 4 * ∑ p, f p`;
- Unified single-link left-perturbation trace formula `re_trace_plaquette_singleLinkMultiplier`
  via `rootedIncidentHolonomy`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: 4D Plaquette-Link Incidence Geometry (`4` Links/Plaquette, `≤ 6` Plaquettes/Link) -/

/-- Backward unit lattice shift `x - e_μ` in direction `μ ∈ Fin 4`. -/
def unshiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

theorem shiftSite_ne_self {L : Fin 4 → ℕ} (hL : ∀ μ, 2 ≤ L μ) (x : Site4D L) (μ : Fin 4) :
    shiftSite x μ ≠ x := by
  intro heq
  have hcoord := congrFun heq μ
  unfold shiftSite at hcoord
  rw [Function.update_self] at hcoord
  have h1 : (1 : ZMod (L μ)) = 0 := by linear_combination hcoord
  have hFact : Fact (1 < L μ) := ⟨by have := hL μ; omega⟩
  have hval := congrArg ZMod.val h1
  rw [@ZMod.val_one (L μ) hFact] at hval
  have : NeZero (L μ) := ⟨by have := hL μ; omega⟩
  rw [ZMod.val_zero] at hval
  omega

/-- The 4 boundary links of an oriented 4D plaquette `p = (x, μ, ν)` (`μ < ν`). -/
def plaquetteBoundaryLinks {L : Fin 4 → ℕ} (p : Plaquette4D L) : Fin 4 → Link4D L
  | ⟨0, _⟩ => (p.1.1, p.1.2.1)
  | ⟨1, _⟩ => (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  | ⟨2, _⟩ => (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  | ⟨3, _⟩ => (p.1.1, p.1.2.2)

theorem plaquetteBoundaryLinks_injective {L : Fin 4 → ℕ} (hL : ∀ μ, 2 ≤ L μ)
    (p : Plaquette4D L) : Function.Injective (plaquetteBoundaryLinks p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt
  have hμν : μ ≠ ν := ne_of_lt hlt
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg Prod.snd hij) hμν
  · exact absurd (congrArg Prod.fst hij).symm (shiftSite_ne_self hL x ν)
  · exact absurd (congrArg Prod.snd hij) hμν
  · exact absurd (congrArg Prod.snd hij) hμν.symm
  · rfl
  · exact absurd (congrArg Prod.snd hij) hμν.symm
  · exact absurd (congrArg Prod.fst hij) (shiftSite_ne_self hL x μ)
  · exact absurd (congrArg Prod.fst hij) (shiftSite_ne_self hL x ν)
  · exact absurd (congrArg Prod.snd hij) hμν
  · rfl
  · exact absurd (congrArg Prod.snd hij) hμν
  · exact absurd (congrArg Prod.snd hij) hμν.symm
  · exact absurd (congrArg Prod.fst hij).symm (shiftSite_ne_self hL x μ)
  · exact absurd (congrArg Prod.snd hij) hμν.symm
  · rfl

/-- Finite set of 4 boundary links of plaquette `p`. -/
def boundaryFinset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (p : Plaquette4D L) :
    Finset (Link4D L) :=
  Finset.univ.image (plaquetteBoundaryLinks p)

theorem card_boundaryFinset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    (boundaryFinset p).card = 4 := by
  unfold boundaryFinset
  rw [Finset.card_image_of_injective _ (plaquetteBoundaryLinks_injective hL p),
    Finset.card_univ, Fintype.card_fin]

/-- Finite set of plaquettes incident to a directed link `e ∈ Link4D L`. -/
def incidentPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p => e ∈ boundaryFinset p)

/-- Explicit parametrization of the 6 oriented plaquettes incident to link `e = (y, ρ)` by
`(σ, b)` with `σ ∈ Fin 4 \ {ρ}` and `b ∈ Bool`. -/
private def mkIncidentPlaquette {L : Fin 4 → ℕ} (e : Link4D L)
    (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) : Plaquette4D L :=
  let y := e.1
  let ρ := e.2
  let σ := q.1.1
  let base : Site4D L := if q.2 then y else unshiftSite y σ
  if h : ρ < σ then
    ⟨(base, ρ, σ), h⟩
  else
    ⟨(base, σ, ρ), lt_of_le_of_ne (not_lt.mp h) q.1.2⟩

theorem card_incidentPlaquettes_le_six {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    (incidentPlaquettes e).card ≤ 6 := by
  let S : Finset ({ σ : Fin 4 // σ ≠ e.2 } × Bool) := Finset.univ
  have hsub : incidentPlaquettes e ⊆ S.image (mkIncidentPlaquette e) := by
    intro p hp
    rw [incidentPlaquettes, Finset.mem_filter] at hp
    rcases Finset.mem_image.mp hp.2 with ⟨k, _, hk⟩
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    dsimp only at hlt
    have hμν : μ ≠ ν := ne_of_lt hlt
    fin_cases k
    · dsimp only [plaquetteBoundaryLinks] at hk
      have hx : x = e.1 := congrArg Prod.fst hk
      have hμ : μ = e.2 := congrArg Prod.snd hk
      subst hx; subst hμ
      refine Finset.mem_image.mpr ⟨(⟨ν, hμν.symm⟩, true), Finset.mem_univ _, ?_⟩
      simp [mkIncidentPlaquette, hlt]
    · dsimp only [plaquetteBoundaryLinks] at hk
      have hx : shiftSite x μ = e.1 := congrArg Prod.fst hk
      have hν : ν = e.2 := congrArg Prod.snd hk
      subst hν
      have hx' : unshiftSite e.1 μ = x := by
        rw [← hx]
        ext τ
        unfold shiftSite unshiftSite
        by_cases hτ : τ = μ
        · subst hτ; simp
        · simp [Function.update_of_ne hτ]
      refine Finset.mem_image.mpr ⟨(⟨μ, hμν⟩, false), Finset.mem_univ _, ?_⟩
      have hnot : ¬(e.2 < μ) := not_lt.mpr (le_of_lt hlt)
      simp [mkIncidentPlaquette, hnot, hx']
    · dsimp only [plaquetteBoundaryLinks] at hk
      have hx : shiftSite x ν = e.1 := congrArg Prod.fst hk
      have hμ : μ = e.2 := congrArg Prod.snd hk
      subst hμ
      have hx' : unshiftSite e.1 ν = x := by
        rw [← hx]
        ext τ
        unfold shiftSite unshiftSite
        by_cases hτ : τ = ν
        · subst hτ; simp
        · simp [Function.update_of_ne hτ]
      refine Finset.mem_image.mpr ⟨(⟨ν, hμν.symm⟩, false), Finset.mem_univ _, ?_⟩
      simp [mkIncidentPlaquette, hlt, hx']
    · dsimp only [plaquetteBoundaryLinks] at hk
      have hx : x = e.1 := congrArg Prod.fst hk
      have hν : ν = e.2 := congrArg Prod.snd hk
      subst hx; subst hν
      refine Finset.mem_image.mpr ⟨(⟨μ, hμν⟩, true), Finset.mem_univ _, ?_⟩
      have hnot : ¬(e.2 < μ) := not_lt.mpr (le_of_lt hlt)
      simp [mkIncidentPlaquette, hnot]
  have hcardS : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hcardS))

theorem sum_incidentPlaquettes_eq_four_mul {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (g : Plaquette4D L → ℝ) :
    (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, g p) =
      4 * ∑ p : Plaquette4D L, g p := by
  have h1 : (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, g p) =
      ∑ e : Link4D L, ∑ p : Plaquette4D L, if e ∈ boundaryFinset p then g p else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [incidentPlaquettes, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ p : Plaquette4D L, ∑ e : Link4D L, if e ∈ boundaryFinset p then g p else 0) =
      ∑ p : Plaquette4D L, 4 * g p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun e => e ∈ boundaryFinset p) = boundaryFinset p := by
      ext e; simp
    rw [hfilt, Finset.sum_const, card_boundaryFinset hL p, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h2, ← Finset.mul_sum]

/-! ## Section 2: Unified Single-Link Left Perturbation Formula for Plaquette Traces -/

/-- Single-link left multiplier `M_{e₀, V}` equal to `V` at `e₀` and `1` elsewhere. -/
def singleLinkMultiplier {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (V : SUN N) : GaugeConfig N L :=
  fun e => if e = e₀ then V else 1

/-- Effective rooted `SU(N)` holonomy `W_{e₀, p}(U)` seen by single-link left perturbation at an
incident boundary link `e₀ ∈ boundaryFinset p`, satisfying
`Re Tr(U_p(M_{e₀, V} * U)) = Re Tr(W_{e₀, p}(U) * V)` for all `V ∈ SU(N)`. -/
def rootedIncidentHolonomy {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (e₀ : Link4D L) (p : Plaquette4D L) : SUN N :=
  if e₀ = (p.1.1, p.1.2.1) then
    U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
      (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹
  else if e₀ = (shiftSite p.1.1 p.1.2.1, p.1.2.2) then
    U (shiftSite p.1.1 p.1.2.1, p.1.2.2) * (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ *
      (U (p.1.1, p.1.2.2))⁻¹ * U (p.1.1, p.1.2.1)
  else if e₀ = (shiftSite p.1.1 p.1.2.2, p.1.2.1) then
    U (shiftSite p.1.1 p.1.2.2, p.1.2.1) * (U (shiftSite p.1.1 p.1.2.1, p.1.2.2))⁻¹ *
      (U (p.1.1, p.1.2.1))⁻¹ * U (p.1.1, p.1.2.2)
  else
    U (p.1.1, p.1.2.2) * U (shiftSite p.1.1 p.1.2.2, p.1.2.1) *
      (U (shiftSite p.1.1 p.1.2.1, p.1.2.2))⁻¹ * (U (p.1.1, p.1.2.1))⁻¹

theorem continuous_rootedIncidentHolonomy {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => (rootedIncidentHolonomy U e₀ p).1) := by
  refine continuous_subtype_val.comp ?_
  have c0 : Continuous (fun U : GaugeConfig N L => U (p.1.1, p.1.2.1)) :=
    continuous_apply (p.1.1, p.1.2.1)
  have c1 : Continuous (fun U : GaugeConfig N L => U (shiftSite p.1.1 p.1.2.1, p.1.2.2)) :=
    continuous_apply (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  have c2 : Continuous (fun U : GaugeConfig N L => U (shiftSite p.1.1 p.1.2.2, p.1.2.1)) :=
    continuous_apply (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  have c3 : Continuous (fun U : GaugeConfig N L => U (p.1.1, p.1.2.2)) :=
    continuous_apply (p.1.1, p.1.2.2)
  unfold rootedIncidentHolonomy
  by_cases h0 : e₀ = (p.1.1, p.1.2.1)
  · simp only [h0, ↓reduceIte]; exact ((c0.mul c1).mul c2.inv).mul c3.inv
  · simp only [h0, ↓reduceIte]
    by_cases h1 : e₀ = (shiftSite p.1.1 p.1.2.1, p.1.2.2)
    · simp only [h1, ↓reduceIte]; exact ((c1.mul c2.inv).mul c3.inv).mul c0
    · simp only [h1, ↓reduceIte]
      by_cases h2 : e₀ = (shiftSite p.1.1 p.1.2.2, p.1.2.1)
      · simp only [h2, ↓reduceIte]; exact ((c2.mul c1.inv).mul c0.inv).mul c3
      · simp only [h2, ↓reduceIte]; exact ((c3.mul c2).mul c1.inv).mul c0.inv

private theorem re_trace_inv_sun {N : ℕ} (W : SUN N) :
    ((W⁻¹).1.trace).re = (W.1.trace).re := by
  change (W.1ᴴ.trace).re = (W.1.trace).re
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem re_trace_rootedIncidentHolonomy {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (e₀ : Link4D L) (p : Plaquette4D L) :
    ((rootedIncidentHolonomy U e₀ p).1.trace).re = ((plaquetteHolonomy U p).1.trace).re := by
  unfold rootedIncidentHolonomy plaquetteHolonomy
  set A := U (p.1.1, p.1.2.1)
  set B := U (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  set C := U (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  set D := U (p.1.1, p.1.2.2)
  split_ifs
  · rfl
  · have hcyc : ((B * C⁻¹ * D⁻¹ * A).1.trace) = ((A * B * C⁻¹ * D⁻¹).1.trace) := by
      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm B.1]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm C⁻¹.1]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm D⁻¹.1]
      simp [Matrix.mul_assoc]
    rw [hcyc]
  · rw [← re_trace_inv_sun (C * B⁻¹ * A⁻¹ * D)]
    have hinv : (C * B⁻¹ * A⁻¹ * D)⁻¹ = D⁻¹ * A * B * C⁻¹ := by group
    rw [hinv]
    have hcyc : ((D⁻¹ * A * B * C⁻¹).1.trace) = ((A * B * C⁻¹ * D⁻¹).1.trace) := by
      simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm D⁻¹.1]
      simp [Matrix.mul_assoc]
    rw [hcyc]
  · rw [← re_trace_inv_sun (D * C * B⁻¹ * A⁻¹)]
    have hinv : (D * C * B⁻¹ * A⁻¹)⁻¹ = A * B * C⁻¹ * D⁻¹ := by group
    rw [hinv]

theorem re_trace_plaquette_singleLinkMultiplier {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (U : GaugeConfig N L) (e₀ : Link4D L) (V : SUN N) (p : Plaquette4D L) :
    ((plaquetteHolonomy (singleLinkMultiplier e₀ V * U) p).1.trace).re =
      if e₀ ∈ boundaryFinset p then
        (((rootedIncidentHolonomy U e₀ p).1 * V.1).trace).re
      else
        ((plaquetteHolonomy U p).1.trace).re := by
  have hinj := plaquetteBoundaryLinks_injective hL p
  have hne01 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 1 :=
    fun h => absurd (hinj h) (by decide)
  have hne02 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 2 :=
    fun h => absurd (hinj h) (by decide)
  have hne03 : plaquetteBoundaryLinks p 0 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  have hne12 : plaquetteBoundaryLinks p 1 ≠ plaquetteBoundaryLinks p 2 :=
    fun h => absurd (hinj h) (by decide)
  have hne13 : plaquetteBoundaryLinks p 1 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  have hne23 : plaquetteBoundaryLinks p 2 ≠ plaquetteBoundaryLinks p 3 :=
    fun h => absurd (hinj h) (by decide)
  set l0 := (p.1.1, p.1.2.1)
  set l1 := (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  set l2 := (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  set l3 := (p.1.1, p.1.2.2)
  change l0 ≠ l1 at hne01; change l0 ≠ l2 at hne02; change l0 ≠ l3 at hne03
  change l1 ≠ l2 at hne12; change l1 ≠ l3 at hne13; change l2 ≠ l3 at hne23
  by_cases hmem : e₀ ∈ boundaryFinset p
  · simp only [hmem, ↓reduceIte]
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    fin_cases k
    · dsimp only [plaquetteBoundaryLinks] at hk; subst hk
      unfold plaquetteHolonomy rootedIncidentHolonomy singleLinkMultiplier
      simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = l0 from rfl,
        show (shiftSite p.1.1 p.1.2.1, p.1.2.2) = l1 from rfl,
        show (shiftSite p.1.1 p.1.2.2, p.1.2.1) = l2 from rfl,
        show (p.1.1, p.1.2.2) = l3 from rfl,
        ↓reduceIte, hne01.symm, hne02.symm, hne03.symm, one_mul]
      have htr : ((V * U l0 * U l1 * (U l2)⁻¹ * (U l3)⁻¹).1.trace) =
          (((U l0 * U l1 * (U l2)⁻¹ * (U l3)⁻¹).1 * V.1).trace) := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm V.1]
        simp [Matrix.mul_assoc]
      rw [htr]
    · dsimp only [plaquetteBoundaryLinks] at hk; subst hk
      unfold plaquetteHolonomy rootedIncidentHolonomy singleLinkMultiplier
      simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = l0 from rfl,
        show (shiftSite p.1.1 p.1.2.1, p.1.2.2) = l1 from rfl,
        show (shiftSite p.1.1 p.1.2.2, p.1.2.1) = l2 from rfl,
        show (p.1.1, p.1.2.2) = l3 from rfl,
        ↓reduceIte, hne01, hne01.symm, hne12.symm, hne13.symm, one_mul]
      have htr : ((U l0 * (V * U l1) * (U l2)⁻¹ * (U l3)⁻¹).1.trace) =
          (((U l1 * (U l2)⁻¹ * (U l3)⁻¹ * U l0).1 * V.1).trace) := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (U l0).1]
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm V.1]
        simp [Matrix.mul_assoc]
      rw [htr]
    · dsimp only [plaquetteBoundaryLinks] at hk; subst hk
      unfold plaquetteHolonomy rootedIncidentHolonomy singleLinkMultiplier
      simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = l0 from rfl,
        show (shiftSite p.1.1 p.1.2.1, p.1.2.2) = l1 from rfl,
        show (shiftSite p.1.1 p.1.2.2, p.1.2.1) = l2 from rfl,
        show (p.1.1, p.1.2.2) = l3 from rfl,
        ↓reduceIte, hne02, hne02.symm, hne12, hne12.symm, hne23.symm, one_mul]
      rw [← re_trace_inv_sun (U l0 * U l1 * (V * U l2)⁻¹ * (U l3)⁻¹)]
      have hinv : (U l0 * U l1 * (V * U l2)⁻¹ * (U l3)⁻¹)⁻¹ =
          U l3 * (V * U l2) * (U l1)⁻¹ * (U l0)⁻¹ := by group
      rw [hinv]
      have htr : ((U l3 * (V * U l2) * (U l1)⁻¹ * (U l0)⁻¹).1.trace) =
          (((U l2 * (U l1)⁻¹ * (U l0)⁻¹ * U l3).1 * V.1).trace) := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (U l3).1]
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm V.1]
        simp [Matrix.mul_assoc]
      rw [htr]
    · dsimp only [plaquetteBoundaryLinks] at hk; subst hk
      unfold plaquetteHolonomy rootedIncidentHolonomy singleLinkMultiplier
      simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = l0 from rfl,
        show (shiftSite p.1.1 p.1.2.1, p.1.2.2) = l1 from rfl,
        show (shiftSite p.1.1 p.1.2.2, p.1.2.1) = l2 from rfl,
        show (p.1.1, p.1.2.2) = l3 from rfl,
        ↓reduceIte, hne03, hne03.symm, hne13, hne13.symm, hne23, hne23.symm, one_mul]
      rw [← re_trace_inv_sun (U l0 * U l1 * (U l2)⁻¹ * (V * U l3)⁻¹)]
      have hinv : (U l0 * U l1 * (U l2)⁻¹ * (V * U l3)⁻¹)⁻¹ =
          V * U l3 * U l2 * (U l1)⁻¹ * (U l0)⁻¹ := by group
      rw [hinv]
      have htr : ((V * U l3 * U l2 * (U l1)⁻¹ * (U l0)⁻¹).1.trace) =
          (((U l3 * U l2 * (U l1)⁻¹ * (U l0)⁻¹).1 * V.1).trace) := by
        simp only [Submonoid.coe_mul, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm V.1]
        simp [Matrix.mul_assoc]
      rw [htr]
  · simp only [hmem, ↓reduceIte]
    have hn0 : l0 ≠ e₀ := fun h => hmem (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h⟩)
    have hn1 : l1 ≠ e₀ := fun h => hmem (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h⟩)
    have hn2 : l2 ≠ e₀ := fun h => hmem (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, h⟩)
    have hn3 : l3 ≠ e₀ := fun h => hmem (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, h⟩)
    unfold plaquetteHolonomy singleLinkMultiplier
    simp only [Pi.mul_apply, show (p.1.1, p.1.2.1) = l0 from rfl,
      show (shiftSite p.1.1 p.1.2.1, p.1.2.2) = l1 from rfl,
      show (shiftSite p.1.1 p.1.2.2, p.1.2.1) = l2 from rfl,
      show (p.1.1, p.1.2.2) = l3 from rfl,
      hn0, hn1, hn2, hn3, ↓reduceIte, one_mul]


end TruthMines.YangMills4DMassGap
