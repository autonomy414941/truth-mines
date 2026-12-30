module

public import TruthMines.Results.BorsukLowDimension.AcuteChebyshevCore
public import TruthMines.Results.BorsukLowDimension.AcuteChebyshevCertificate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Unconditional `7 / 50` Chebyshev Five-Cover and Polar Acute Cap (`ρ ≥ 23 / 40`) Adaptive Split

Building on the acute three-witness Carathéodory geometry and acute Chebyshev–Jung inequality
of `AcuteChebyshevCore` together with the pure-kernel 4D simple and bipartite polytope
certificates of `AcuteChebyshevCertificate`, this module establishes two main results for
admissible diameter-one bodies `K ⊆ H₃(1/3)` (`Admissible K`) and minimal-radius Plane-2
enclosing disks `(c₂, c₃, ρ)` (`IsPlane2ChebyshevDisk K c₂ c₃ ρ`):

1. **Unconditional Plane-2 Chebyshev Five-Cover Down to `‖c_V‖ ≥ 7 / 50 = 0.14`
   (`unconditional_chebyshev_7_50_five_cover`)**:
   Whenever `(7 / 50)² ≤ c₂² + c₃²` — with *no* side hypothesis on `ρ` — `K` admits a
   five-part cover of Euclidean diameter at most `999 / 1000 < 1`, lowering the unconditional
   Plane-2 Chebyshev shift threshold from `7 / 40 = 0.175` down to `7 / 50 = 0.14`.
2. **Three-Contact Adaptive-Frame Splitting on the Polar Acute Cap `ρ ≥ 23 / 40 = 0.575`
   (`exists_frameSplits_of_chebyshev_radius_ge_23_40`)**:
   Whenever `23 / 40 ≤ ρ` (`ρ ∈ [23 / 40, 1 / √3]`), aligning the second-plane frame angle `θ₀`
   with the primary Chebyshev boundary witness direction `(u₂, u₃)` forces at least one of the
   three distinguished-contact frames `(0, θ₀), (1, θ₀), (2, θ₀)` to split `K` (`FrameSplits K k θ₀`),
   inducing a five-part cover of `K` with diameter strictly below `1`
   (`polar_cap_chebyshev_23_40_five_cover`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.PolarCapAdaptiveSplit

open Set
open DoubleTriangleSectors (contact)
open ThreeContactAdaptiveFrames
open ThreeContactCellBounds (InEquilateralHull admissible_subset_inEquilateralHull)
open TruthMines.Core.Geometry.QuaternionRotation (norm_sq_eq_four)
open TruthMines.BorsukLowDimension.SimplePolytopeCert
open TruthMines.BorsukLowDimension.ChebyshevJungStaircase
open TruthMines.BorsukLowDimension.AcuteChebyshevCore
  (AcuteThreeWitnesses chebyshev_disk_radius_le_inv_sqrt_three
   chebyshev_disk_radius_sq_le_1_over_3 chebyshev_disk_nonempty_acute_three_witnesses
   acute_chebyshev_jung_le)
open TruthMines.BorsukLowDimension.AcuteChebyshevCertificate

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ## Part I: Unconditional Plane-2 Chebyshev Five-Cover Down to `‖c_V‖ ≥ 7 / 50 = 0.14` -/

private lemma acute_rho_sq_le_1361_5000 {c2 c3 rho : ℝ}
    (hc : (7 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hj : Real.sqrt (c2 ^ 2 + c3 ^ 2) + Real.sqrt (rho ^ 2 - 1 / 4) ≤ 1 / (2 * Real.sqrt 3))
    (hrho : 1 / 2 ≤ rho) :
    rho ^ 2 ≤ 1361 / 5000 := by
  set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
  set dr : ℝ := Real.sqrt (rho ^ 2 - 1 / 4)
  have hrc_nn : 0 ≤ rc := Real.sqrt_nonneg _
  have hdr_nn : 0 ≤ dr := Real.sqrt_nonneg _
  have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hdr_sq : dr ^ 2 = rho ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
  have hrc_ge : (7 / 50 : ℝ) ≤ rc := by nlinarith
  have hdr_le : dr ≤ 1 / (2 * Real.sqrt 3) - 7 / 50 := by linarith
  have hinv_sq : (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 = 1 / 12 := by
    rw [div_pow, mul_pow, root_three_sq]; norm_num
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrat_sqrt : (1443 / 2500 : ℝ) * Real.sqrt 3 ≤ 1 := by
    have hsq : ((1443 / 2500 : ℝ) * Real.sqrt 3) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [mul_pow, root_three_sq]; norm_num
    nlinarith only [hsq, hs3_pos]
  have hinv_lb : (1443 / 5000 : ℝ) ≤ 1 / (2 * Real.sqrt 3) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)]
    linarith
  have hdr_sq_le : dr ^ 2 ≤ (1 / (2 * Real.sqrt 3) - 7 / 50) ^ 2 := by
    nlinarith [hdr_nn, hdr_le]
  have hstep : 1 / 4 + (1 / (2 * Real.sqrt 3) - 7 / 50) ^ 2 ≤ 1361 / 5000 := by
    have hexp : 1 / 4 + (1 / (2 * Real.sqrt 3) - 7 / 50) ^ 2 =
        1 / 4 + (1 / (2 * Real.sqrt 3)) ^ 2 + (49 / 2500 : ℝ) -
          (7 / 25 : ℝ) * (1 / (2 * Real.sqrt 3)) := by ring
    rw [hexp, hinv_sq]
    linarith [hinv_lb]
  linarith

/-- **Unconditional Plane-2 Chebyshev Five-Cover Down to `‖c_V‖ ≥ 7 / 50 = 0.14`**:
Every admissible body `K ⊆ H₃(1/3)` whose Plane-2 Chebyshev center `(c₂, c₃)` satisfies
`c₂² + c₃² ≥ (7 / 50)²` admits a five-part cover of Euclidean diameter at most `999 / 1000 < 1`
(with no side condition on the Chebyshev radius `ρ`). -/
theorem unconditional_chebyshev_7_50_five_cover {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho)
    (hc : (7 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  by_cases hrho : rho ≤ 1 / 2
  · exact admissible_chebyshev_phase_five_cover hK hcheb
      (Or.inr (Or.inr (Or.inl ⟨by linarith, hrho⟩)))
  · push Not at hrho
    by_cases htop : (7 / 40 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2
    · exact admissible_chebyshev_phase_five_cover hK hcheb (Or.inr (Or.inr (Or.inr htop)))
    · push Not at htop
      have hrho_sq : rho ^ 2 ≤ 1361 / 5000 :=
        acute_rho_sq_le_1361_5000 hc
          (acute_chebyshev_jung_le hK hcheb (le_of_lt hrho)) (le_of_lt hrho)
      exact staircaseBox_admissible_five_cover acuteChebyshev7_50Box_valid (by decide)
        hK hcheb.1
        (by norm_num [acuteChebyshev7_50Regime]; linarith)
        (by norm_num [acuteChebyshev7_50Regime]; linarith)
        (by norm_num [acuteChebyshev7_50Regime]; linarith)

/-! ## Part II: 4D Bipartite Polytope Soundness and Polar Cap Cut Evaluation -/

private lemma nat_beq_zero_eq_false_iff (n : Nat) : n.beq 0 = false ↔ n ≠ 0 := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro hne
    cases h : n.beq 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne

private lemma checkAllPosQ4_sound {ws : List VertexZ} (h : checkAllPosQ4 ws = true) :
    ∀ w ∈ ws, w.q > 0 := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons a tl ih =>
      simp only [checkAllPosQ4, Bool.and_eq_true, Bool.not_eq_true',
        nat_beq_zero_eq_false_iff] at h
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => rw [heq]; exact Nat.pos_of_ne_zero h.1
      | inr hmem => exact ih h.2 w hmem

private lemma checkCrossPairs4_sound {m : MetricBoundZ} (hgDen : m.gDen > 0) (hdDen : m.dDen > 0)
    {us ws : List VertexZ} (hws_q : ∀ w ∈ ws, w.q > 0)
    (h : checkCrossPairs4 m us ws = true) :
    ∀ u ∈ us, ∀ w ∈ ws, distSqG m.gR4 u.toR4 w.toR4 ≤ m.D2 := by
  induction us with
  | nil => intro u hu; cases hu
  | cons a tl ih =>
      simp only [checkCrossPairs4, Bool.and_eq_true, Bool.not_eq_true',
        nat_beq_zero_eq_false_iff] at h
      have ha_pos : a.q > 0 := Nat.pos_of_ne_zero h.1.1
      have hpa := checkPairsWith_sound h.1.2
      intro u hu w hw
      cases List.mem_cons.mp hu with
      | inl heq =>
          rw [heq]
          exact pairDistOkZ_sound m hgDen hdDen a w ha_pos (hws_q w hw) (hpa w hw)
      | inr hmem => exact ih h.2 u hmem w hw

private lemma simple_incidence_of_certs {ft : BTree HalfspaceZ} {certs : BTree VertexCertZ}
    (hall : certs.all (checkVertexCertZ ft (certs.map (fun vc => vc.v))) = true) :
    let vt := certs.map (fun vc => vc.v)
    let verts : List R4 := vt.toList.map VertexZ.toR4
    ∀ v ∈ verts,
      ∃ (a : Fin 4 → R4) (d : Fin 4 → ℝ) (w : Fin 4 → R4),
        (∀ r, ∀ z, (∀ h ∈ ft.toList, h.holds z) → dotR (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR (a r) (w s) = d r) ∧
        (∀ r, dotR (a r) (w r) < d r) := by
  dsimp only
  set vt := certs.map (fun vc => vc.v)
  have hvc_all := BTree.all_sound hall
  intro v hv
  simp only [vt, BTree.toList_map, List.map_map, List.mem_map, Function.comp_apply] at hv
  obtain ⟨vc, hvc_mem, rfl⟩ := hv
  have hvc : checkVertexCertZ ft vt vc = true := hvc_all vc hvc_mem
  unfold checkVertexCertZ at hvc
  cases hvq0 : Nat.beq vc.v.q 0 with
  | true => simp [hvq0] at hvc
  | false =>
    simp only [hvq0, Bool.false_eq_true, ↓reduceIte] at hvc
    have hvq : vc.v.q > 0 := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hvq0)
    cases hf0 : ft.get? vc.f0 with
    | none => simp [hf0] at hvc
    | some h0 =>
    cases hf1 : ft.get? vc.f1 with
    | none => simp [hf0, hf1] at hvc
    | some h1 =>
    cases hf2 : ft.get? vc.f2 with
    | none => simp [hf0, hf1, hf2] at hvc
    | some h2 =>
    cases hf3 : ft.get? vc.f3 with
    | none => simp [hf0, hf1, hf2, hf3] at hvc
    | some h3 =>
    cases hn0 : vt.get? vc.n0 with
    | none => simp [hf0, hf1, hf2, hf3, hn0] at hvc
    | some w0 =>
    cases hn1 : vt.get? vc.n1 with
    | none => simp [hf0, hf1, hf2, hf3, hn0, hn1] at hvc
    | some w1 =>
    cases hn2 : vt.get? vc.n2 with
    | none => simp [hf0, hf1, hf2, hf3, hn0, hn1, hn2] at hvc
    | some w2 =>
    cases hn3 : vt.get? vc.n3 with
    | none => simp [hf0, hf1, hf2, hf3, hn0, hn1, hn2, hn3] at hvc
    | some w3 =>
    rw [hf0, hf1, hf2, hf3, hn0, hn1, hn2, hn3] at hvc
    dsimp only at hvc
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_eq_false_iff] at hvc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0q, hw1q⟩, hw2q⟩, hw3q⟩,
      he0v⟩, he1v⟩, he2v⟩, he3v⟩,
      h00⟩, h01⟩, h02⟩, h03⟩,
      h10⟩, h11⟩, h12⟩, h13⟩,
      h20⟩, h21⟩, h22⟩, h23⟩,
      h30⟩, h31⟩, h32⟩, h33⟩ := hvc
    have hw0p : w0.q > 0 := Nat.pos_of_ne_zero hw0q
    have hw1p : w1.q > 0 := Nat.pos_of_ne_zero hw1q
    have hw2p : w2.q > 0 := Nat.pos_of_ne_zero hw2q
    have hw3p : w3.q > 0 := Nat.pos_of_ne_zero hw3q
    let hs : Fin 4 → HalfspaceZ := ![h0, h1, h2, h3]
    let ws : Fin 4 → VertexZ := ![w0, w1, w2, w3]
    refine ⟨fun r => (hs r).normalR, fun r => ((hs r).d : ℝ), fun s => (ws s).toR4,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r z hz
      fin_cases r
      · exact hz h0 (BTree.mem_toList_of_get? hf0)
      · exact hz h1 (BTree.mem_toList_of_get? hf1)
      · exact hz h2 (BTree.mem_toList_of_get? hf2)
      · exact hz h3 (BTree.mem_toList_of_get? hf3)
    · intro s
      fin_cases s
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn0)
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn1)
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn2)
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn3)
    · intro r
      fin_cases r
      · exact evalHS_eq_zero_imp h0 vc.v hvq he0v
      · exact evalHS_eq_zero_imp h1 vc.v hvq he1v
      · exact evalHS_eq_zero_imp h2 vc.v hvq he2v
      · exact evalHS_eq_zero_imp h3 vc.v hvq he3v
    · intro r s hrs
      fin_cases r <;> fin_cases s
      · exact absurd rfl hrs
      · exact evalHS_eq_zero_imp h0 w1 hw1p h01
      · exact evalHS_eq_zero_imp h0 w2 hw2p h02
      · exact evalHS_eq_zero_imp h0 w3 hw3p h03
      · exact evalHS_eq_zero_imp h1 w0 hw0p h10
      · exact absurd rfl hrs
      · exact evalHS_eq_zero_imp h1 w2 hw2p h12
      · exact evalHS_eq_zero_imp h1 w3 hw3p h13
      · exact evalHS_eq_zero_imp h2 w0 hw0p h20
      · exact evalHS_eq_zero_imp h2 w1 hw1p h21
      · exact absurd rfl hrs
      · exact evalHS_eq_zero_imp h2 w3 hw3p h23
      · exact evalHS_eq_zero_imp h3 w0 hw0p h30
      · exact evalHS_eq_zero_imp h3 w1 hw1p h31
      · exact evalHS_eq_zero_imp h3 w2 hw2p h32
      · exact absurd rfl hrs
    · intro r
      fin_cases r
      · exact evalHS_lt_zero_imp h0 w0 hw0p h00
      · exact evalHS_lt_zero_imp h1 w1 hw1p h11
      · exact evalHS_lt_zero_imp h2 w2 hw2p h22
      · exact evalHS_lt_zero_imp h3 w3 hw3p h33

theorem BipartitePolarBox.distSq_le (box : BipartitePolarBox) (cellIdx : Fin 5)
    (hval : box.valid cellIdx = true)
    {x y : R4}
    (hx : ∀ c ∈ box.cutsP.toList, (evalPolarCapCut cellIdx c).holds x)
    (hy : ∀ c ∈ box.cutsQ.toList, (evalPolarCapCut cellIdx c).holds y) :
    distSqG polarCapMetric.gR4 x y ≤ 999 / 1000 := by
  unfold BipartitePolarBox.valid at hval
  simp only [Bool.and_eq_true] at hval
  obtain ⟨⟨⟨⟨⟨hneP, hneQ⟩, hallP⟩, hallQ⟩, hposQ⟩, hcross⟩ := hval
  let ftP := box.cutsP.map (evalPolarCapCut cellIdx)
  let ftQ := box.cutsQ.map (evalPolarCapCut cellIdx)
  let vtP := box.certsP.map (fun vc => vc.v)
  let vtQ := box.certsQ.map (fun vc => vc.v)
  let vertsP : List R4 := vtP.toList.map VertexZ.toR4
  let vertsQ : List R4 := vtQ.toList.map VertexZ.toR4
  have hvertsP_ne : vertsP ≠ [] := by
    have h1 := BTree.toList_ne_nil_of_isNonempty hneP
    simp [vertsP, vtP, BTree.toList_map, h1]
  have hvertsQ_ne : vertsQ ≠ [] := by
    have h1 := BTree.toList_ne_nil_of_isNonempty hneQ
    simp [vertsQ, vtQ, BTree.toList_map, h1]
  have hxF : ∀ h ∈ ftP.toList, h.holds x := by
    intro h hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc, rfl⟩ := hh
    exact hx c hc
  have hyF : ∀ h ∈ ftQ.toList, h.holds y := by
    intro h hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc, rfl⟩ := hh
    exact hy c hc
  let g : R4 := polarCapMetric.gR4
  have hg : ∀ j, 0 ≤ g j := by
    intro j; fin_cases j <;> simp [g, polarCapMetric, MetricBoundZ.gR4] <;> positivity
  let c : R4 := fun j => g j * (x j - y j)
  let nc : R4 := fun j => -(c j)
  obtain ⟨uR, huR, hxu⟩ :=
    simple_polytope_linear_le hvertsP_ne (simple_incidence_of_certs hallP) c hxF
  obtain ⟨wR, hwR, hyw⟩ :=
    simple_polytope_linear_le hvertsQ_ne (simple_incidence_of_certs hallQ) nc hyF
  obtain ⟨uZ, huZ, rfl⟩ := List.mem_map.mp huR
  obtain ⟨wZ, hwZ, rfl⟩ := List.mem_map.mp hwR
  have huw_le : distSqG g uZ.toR4 wZ.toR4 ≤ 999 / 1000 := by
    have hraw := checkCrossPairs4_sound (by decide) (by decide)
      (checkAllPosQ4_sound hposQ) hcross uZ huZ wZ hwZ
    simpa [g, polarCapMetric, MetricBoundZ.D2] using hraw
  have hxy_le : distSqG g x y ≤ dotG g (fun j => x j - y j) (fun j => uZ.toR4 j - wZ.toR4 j) := by
    have hnc_eq : ∀ p : R4, dotR nc p = -dotR c p := fun p => by
      simp only [dotR, nc]; ring
    rw [hnc_eq, hnc_eq] at hyw
    have hlhs : distSqG g x y = dotR c x - dotR c y := by
      simp only [distSqG, dotR, c]; ring
    have hrhs : dotG g (fun j => x j - y j) (fun j => uZ.toR4 j - wZ.toR4 j) =
        dotR c uZ.toR4 - dotR c wZ.toR4 := by
      simp only [dotG, dotR, c]; ring
    linarith
  have hcs := dotG_cauchy_schwarz hg (fun j => x j - y j) (fun j => uZ.toR4 j - wZ.toR4 j)
  have hdiag : ∀ a b : R4, dotG g (fun j => a j - b j) (fun j => a j - b j) = distSqG g a b := by
    intro a b; simp only [dotG, distSqG]; ring
  rw [hdiag x y, hdiag uZ.toR4 wZ.toR4] at hcs
  have hdist_nn : 0 ≤ distSqG g x y := distSqG_nonneg hg x y
  by_cases hzero : distSqG g x y = 0
  · linarith
  · have hpos : 0 < distSqG g x y := lt_of_le_of_ne hdist_nn (Ne.symm hzero)
    have hsq : distSqG g x y ^ 2 ≤ distSqG g x y * (999 / 1000) := by
      calc distSqG g x y ^ 2
          ≤ dotG g (fun j => x j - y j) (fun j => uZ.toR4 j - wZ.toR4 j) ^ 2 :=
            pow_le_pow_left₀ hdist_nn hxy_le 2
        _ ≤ distSqG g x y * distSqG g uZ.toR4 wZ.toR4 := hcs
        _ ≤ distSqG g x y * (999 / 1000) := mul_le_mul_of_nonneg_left huw_le hdist_nn
    nlinarith

/-! ## Part III: Rational Polar Cap Envelope, Cut Soundness, and `D₃ × C₂` Invariance -/

private def InPolarBalls (z : R4) : Prop :=
  z 0 ^ 2 + 3 * z 1 ^ 2 + z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 4 ∧
  (z 0 - 2) ^ 2 + 3 * z 1 ^ 2 + z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 12 ∧
  (z 0 + 1) ^ 2 + 3 * (z 1 - 1) ^ 2 + z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 12 ∧
  (z 0 + 1) ^ 2 + 3 * (z 1 + 1) ^ 2 + z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 12

private def InWitnessBox (m : Fin 3) (wm : R4) : Prop :=
  let (r1Num, cLo, cHi, dLo, dHi) := polarWitnessBox m
  20000 * (wm 0 ^ 2 + 3 * wm 1 ^ 2) ≤ (r1Num : ℝ) ∧
  (cLo : ℝ) ≤ 10000 * wm 2 ∧ 10000 * wm 2 ≤ (cHi : ℝ) ∧
  (dLo : ℝ) ≤ 10000 * wm 3 ∧ 10000 * wm 3 ≤ (dHi : ℝ)

private def InPolarWitnesses (z : R4) : Prop :=
  ∀ m : Fin 3, ∃ wm : R4, InWitnessBox m wm ∧
    (z 0 - wm 0) ^ 2 + 3 * (z 1 - wm 1) ^ 2 + (z 2 - wm 2) ^ 2 + 3 * (z 3 - wm 3) ^ 2 ≤ 12

private def InPolarCapZ (z : R4) : Prop :=
  InPolarBalls z ∧ InPolarWitnesses z

private def polarScoreR4 (j : Fin 5) (z : R4) : ℝ :=
  let (a0, a1, a2, a3, d) := polarScoreRow j
  (a0 : ℝ) * z 0 + (a1 : ℝ) * z 1 + (a2 : ℝ) * z 2 + (a3 : ℝ) * z 3 + (d : ℝ)

private def InPolarCell (cellIdx : Fin 5) (z : R4) : Prop :=
  ∀ j : Fin 5, polarScoreR4 j z ≤ polarScoreR4 cellIdx z

private lemma relaxStaircaseHS_holds {h : HalfspaceZ} {z : R4}
    (hh : h.holds z) (m1 bump : Nat) :
    (relaxStaircaseHS h m1 bump).holds z := by
  unfold relaxStaircaseHS
  unfold HalfspaceZ.holds HalfspaceZ.normalR dotR at hh ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] at hh ⊢
  have hm : (0 : ℝ) ≤ (m1 : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  nlinarith

@[simp] private lemma polarScoreRow_zero : polarScoreRow 0 = (-20, 40, 10, 0, 0) := rfl
@[simp] private lemma polarScoreRow_one : polarScoreRow 1 = (-20, -40, 10, 0, 0) := rfl
@[simp] private lemma polarScoreRow_two : polarScoreRow 2 = (10, 0, -20, 40, 0) := rfl
@[simp] private lemma polarScoreRow_three : polarScoreRow 3 = (10, 0, -20, -40, 0) := rfl
@[simp] private lemma polarScoreRow_four : polarScoreRow 4 = (20, 0, 20, 0, -3) := rfl

@[simp] private lemma polarWitnessBox_zero :
    polarWitnessBox 0 = (650, 19910, 20000, -84, 84) := rfl
@[simp] private lemma polarWitnessBox_one :
    polarWitnessBox 1 = (1964, -10210, -9370, 9790, 10250) := rfl
@[simp] private lemma polarWitnessBox_two :
    polarWitnessBox 2 = (1964, -10210, -9370, -10250, -9790) := rfl

private lemma rawPolarWall_holds (cellIdx other : Fin 5) {z : R4}
    (hc : InPolarCell cellIdx z) :
    (rawPolarWall cellIdx other).holds z := by
  have hj := hc other
  fin_cases cellIdx <;> fin_cases other <;>
    (simp [rawPolarWall, polarScoreR4, HalfspaceZ.holds, HalfspaceZ.normalR, dotR] at hj ⊢;
     try linarith)

private lemma rawPolarBall_holds (m : Fin 4) (u v w t : Int) {z : R4}
    (hb : InPolarBalls z) :
    (rawPolarBall m u v w t).holds z := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  fin_cases m
  · unfold rawPolarBall polarBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_zero, add_zero]
    nlinarith [sq_nonneg (64 * z 0 - (u : ℝ)), sq_nonneg (64 * z 1 - (v : ℝ)),
      sq_nonneg (64 * z 2 - (w : ℝ)), sq_nonneg (64 * z 3 - (t : ℝ))]
  · unfold rawPolarBall polarBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_zero, add_zero]
    nlinarith [sq_nonneg (64 * (z 0 - 2) - (u : ℝ)), sq_nonneg (64 * z 1 - (v : ℝ)),
      sq_nonneg (64 * z 2 - (w : ℝ)), sq_nonneg (64 * z 3 - (t : ℝ))]
  · unfold rawPolarBall polarBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    nlinarith [sq_nonneg (64 * (z 0 + 1) - (u : ℝ)),
      sq_nonneg (64 * (z 1 - 1) - (v : ℝ)),
      sq_nonneg (64 * z 2 - (w : ℝ)), sq_nonneg (64 * z 3 - (t : ℝ))]
  · unfold rawPolarBall polarBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    nlinarith [sq_nonneg (64 * (z 0 + 1) - (u : ℝ)),
      sq_nonneg (64 * (z 1 + 1) - (v : ℝ)),
      sq_nonneg (64 * z 2 - (w : ℝ)), sq_nonneg (64 * z 3 - (t : ℝ))]

private lemma int_ite_box_le (w lo hi : Int) {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (w : ℝ) * x ≤ ((if (0 : Int) ≤ w then w * hi else w * lo : Int) : ℝ) := by
  by_cases hw : (0 : Int) ≤ w
  · have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    simp only [hw, ↓reduceIte, Int.cast_mul]; nlinarith
  · have hwR : (w : ℝ) < 0 := by push Not at hw; exact_mod_cast hw
    simp only [hw, ↓reduceIte, Int.cast_mul]; nlinarith

private lemma rawPolarWitness_holds (m : Fin 3) (u v w t : Int) (s1 : Nat) {z : R4}
    (hwit : InPolarWitnesses z) :
    (rawPolarWitness m u v w t s1).holds z := by
  obtain ⟨wm, hbox, hdist⟩ := hwit m
  unfold rawPolarWitness HalfspaceZ.holds HalfspaceZ.normalR dotR
  unfold InWitnessBox at hbox
  rcases hbox_eq : polarWitnessBox m with ⟨r1Num, cLo, cHi, dLo, dHi⟩
  rw [hbox_eq] at hbox
  dsimp only at hbox ⊢
  obtain ⟨hr1, hcLo, hcHi, hdLo, hdHi⟩ := hbox
  set sR : ℝ := (((s1 + 1 : Nat) : Int) : ℝ)
  have hs_pos : 0 < sR := by dsimp [sR]; positivity
  have hwc : (w : ℝ) * (10000 * wm 2) ≤
      ((if (0 : Int) ≤ w then w * cHi else w * cLo : Int) : ℝ) :=
    int_ite_box_le w cLo cHi hcLo hcHi
  have htd : (t : ℝ) * (10000 * wm 3) ≤
      ((if (0 : Int) ≤ t then t * dHi else t * dLo : Int) : ℝ) :=
    int_ite_box_le t dLo dHi hdLo hdHi
  have hdiff :
      128 * ((u : ℝ) * (z 0 - wm 0) + 3 * (v : ℝ) * (z 1 - wm 1) +
        (w : ℝ) * (z 2 - wm 2) + 3 * (t : ℝ) * (z 3 - wm 3)) ≤
      49152 + ((u : ℝ) ^ 2 + 3 * (v : ℝ) ^ 2 + (w : ℝ) ^ 2 + 3 * (t : ℝ) ^ 2) := by
    nlinarith [hdist,
      sq_nonneg (64 * (z 0 - wm 0) - (u : ℝ)),
      sq_nonneg (64 * (z 1 - wm 1) - (v : ℝ)),
      sq_nonneg (64 * (z 2 - wm 2) - (w : ℝ)),
      sq_nonneg (64 * (z 3 - wm 3) - (t : ℝ))]
  have hab :
      80000 * sR * ((u : ℝ) * wm 0 + 3 * (v : ℝ) * wm 1) ≤
      2 * (sR ^ 2 * (r1Num : ℝ) + 20000 * ((u : ℝ) ^ 2 + 3 * (v : ℝ) ^ 2)) := by
    have hcs : 80000 * sR * ((u : ℝ) * wm 0 + 3 * (v : ℝ) * wm 1) ≤
        2 * (sR ^ 2 * (20000 * (wm 0 ^ 2 + 3 * wm 1 ^ 2)) +
          20000 * ((u : ℝ) ^ 2 + 3 * (v : ℝ) ^ 2)) := by
      nlinarith [sq_nonneg (sR * wm 0 - (u : ℝ)), sq_nonneg (sR * wm 1 - (v : ℝ))]
    have hs2 : 0 ≤ sR ^ 2 := sq_nonneg sR
    nlinarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  change 80000 * sR * (u : ℝ) * z 0 + 240000 * sR * (v : ℝ) * z 1 +
      80000 * sR * (w : ℝ) * z 2 + 240000 * sR * (t : ℝ) * z 3 ≤
    625 * sR * (49152 + ((u : ℝ) * (u : ℝ) + 3 * (v : ℝ) * (v : ℝ) +
      (w : ℝ) * (w : ℝ) + 3 * (t : ℝ) * (t : ℝ))) +
    2 * (sR * sR * (r1Num : ℝ) + 20000 * ((u : ℝ) * (u : ℝ) + 3 * (v : ℝ) * (v : ℝ))) +
    8 * sR * ((if (0 : Int) ≤ w then w * cHi else w * cLo : Int) : ℝ) +
    24 * sR * ((if (0 : Int) ≤ t then t * dHi else t * dLo : Int) : ℝ)
  nlinarith

private def checkPolarExtraCuts (allowed : List HalfspaceZ) : PolarCapCut → Bool
  | .extra h _ _ => decide (h ∈ allowed)
  | _ => true

private lemma polarCapCuts_all_hold {cellIdx : Fin 5} {cuts : BTree PolarCapCut}
    {allowed : List HalfspaceZ}
    (hok : cuts.all (checkPolarExtraCuts allowed) = true)
    {z : R4} (hcap : InPolarCapZ z) (hcell : InPolarCell cellIdx z)
    (hex : ∀ h ∈ allowed, h.holds z) :
    ∀ c ∈ cuts.toList, (evalPolarCapCut cellIdx c).holds z := by
  have hall := BTree.all_sound hok
  intro c hc
  have hck := hall c hc
  cases c with
  | wall other m1 bump =>
      exact relaxStaircaseHS_holds (rawPolarWall_holds cellIdx other hcell) m1 bump
  | ball m u v w t m1 bump =>
      exact relaxStaircaseHS_holds (rawPolarBall_holds m u v w t hcap.1) m1 bump
  | witness m u v w t s1 m1 bump =>
      exact relaxStaircaseHS_holds (rawPolarWitness_holds m u v w t s1 hcap.2) m1 bump
  | extra h m1 bump =>
      simp only [checkPolarExtraCuts, decide_eq_true_eq] at hck
      exact relaxStaircaseHS_holds (hex h hck) m1 bump

private lemma mkPolarPoly_diam_le {cellIdx : Fin 5} {cuts : BTree PolarCapCut}
    {certs : BTree VertexCertZ} {allowed : List HalfspaceZ}
    (hval : (mkPolarPoly cellIdx cuts certs).check = true)
    (hok : cuts.all (checkPolarExtraCuts allowed) = true)
    {x y : R4}
    (hx_cap : InPolarCapZ x) (hx_cell : InPolarCell cellIdx x)
    (hx_ex : ∀ h ∈ allowed, h.holds x)
    (hy_cap : InPolarCapZ y) (hy_cell : InPolarCell cellIdx y)
    (hy_ex : ∀ h ∈ allowed, h.holds y) :
    distSqG polarCapMetric.gR4 x y ≤ 999 / 1000 := by
  have hxF : ∀ h ∈ (mkPolarPoly cellIdx cuts certs).facets.toList, h.holds x := by
    intro h hh
    change h ∈ (cuts.map (evalPolarCapCut cellIdx)).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc, rfl⟩ := hh
    exact polarCapCuts_all_hold hok hx_cap hx_cell hx_ex c hc
  have hyF : ∀ h ∈ (mkPolarPoly cellIdx cuts certs).facets.toList, h.holds y := by
    intro h hh
    change h ∈ (cuts.map (evalPolarCapCut cellIdx)).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc, rfl⟩ := hh
    exact polarCapCuts_all_hold hok hy_cap hy_cell hy_ex c hc
  have hd := (mkPolarPoly cellIdx cuts certs).diam_le hval hxF hyF
  simpa [mkPolarPoly, polarCapMetric, MetricBoundZ.D2] using hd

/-! ## Part IV: `D₃ × C₂` Symmetries and Refutation of Simultaneous Polar-Cap Unit Chords -/

private def rotAB (k : Fin 3) (z : R4) : R4 :=
  match k.val with
  | 0 => z
  | 1 => ![(-z 0 + 3 * z 1) / 2, (-z 0 - z 1) / 2, z 2, z 3]
  | _ => ![(-z 0 - 3 * z 1) / 2, (z 0 - z 1) / 2, z 2, z 3]

private def flipB (z : R4) : R4 := ![z 0, -z 1, z 2, z 3]
private def flipD (z : R4) : R4 := ![z 0, z 1, z 2, -z 3]

@[simp] private lemma rotAB_zero (z : R4) : rotAB 0 z = z := rfl
@[simp] private lemma rotAB_one (z : R4) :
    rotAB 1 z = ![(-z 0 + 3 * z 1) / 2, (-z 0 - z 1) / 2, z 2, z 3] := rfl
@[simp] private lemma rotAB_two (z : R4) :
    rotAB 2 z = ![(-z 0 - 3 * z 1) / 2, (z 0 - z 1) / 2, z 2, z 3] := rfl

private lemma rotAB_add (a b : Fin 3) (z : R4) : rotAB a (rotAB b z) = rotAB (a + b) z := by
  fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;>
    dsimp [rotAB] <;> norm_num <;> ring

private lemma rotAB_flipB (k : Fin 3) (z : R4) : rotAB k (flipB z) = flipB (rotAB (-k) z) := by
  fin_cases k
  · change rotAB 0 (flipB z) = flipB (rotAB 0 z); simp [flipB]
  · change rotAB 1 (flipB z) = flipB (rotAB 2 z)
    ext i; fin_cases i <;> simp [flipB] <;> ring
  · change rotAB 2 (flipB z) = flipB (rotAB 1 z)
    ext i; fin_cases i <;> simp [flipB]; ring

private lemma rotAB_flipD (k : Fin 3) (z : R4) : rotAB k (flipD z) = flipD (rotAB k z) := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    dsimp [rotAB, flipD]

private lemma rotAB_distSq (k : Fin 3) (u v : R4) :
    distSqG polarCapMetric.gR4 (rotAB k u) (rotAB k v) = distSqG polarCapMetric.gR4 u v := by
  fin_cases k <;>
    simp [distSqG, polarCapMetric, MetricBoundZ.gR4] <;> ring

private lemma flipB_distSq (u v : R4) :
    distSqG polarCapMetric.gR4 (flipB u) (flipB v) = distSqG polarCapMetric.gR4 u v := by
  simp only [flipB, distSqG, polarCapMetric, MetricBoundZ.gR4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma flipD_distSq (u v : R4) :
    distSqG polarCapMetric.gR4 (flipD u) (flipD v) = distSqG polarCapMetric.gR4 u v := by
  simp only [flipD, distSqG, polarCapMetric, MetricBoundZ.gR4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma rotAB_inPolarCapZ (k : Fin 3) {z : R4} (hz : InPolarCapZ z) :
    InPolarCapZ (rotAB k z) := by
  obtain ⟨⟨hb0, hb1, hb2, hb3⟩, hwit⟩ := hz
  refine ⟨?_, fun m => ?_⟩
  · fin_cases k
    · exact ⟨hb0, hb1, hb2, hb3⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      · have : ((-z 0 + 3 * z 1) / 2) ^ 2 + 3 * ((-z 0 - z 1) / 2) ^ 2 =
            z 0 ^ 2 + 3 * z 1 ^ 2 := by ring
        linarith
      · have : ((-z 0 + 3 * z 1) / 2 - 2) ^ 2 + 3 * ((-z 0 - z 1) / 2) ^ 2 =
            (z 0 + 1) ^ 2 + 3 * (z 1 - 1) ^ 2 := by ring
        linarith
      · have : ((-z 0 + 3 * z 1) / 2 + 1) ^ 2 + 3 * ((-z 0 - z 1) / 2 - 1) ^ 2 =
            (z 0 + 1) ^ 2 + 3 * (z 1 + 1) ^ 2 := by ring
        linarith
      · have : ((-z 0 + 3 * z 1) / 2 + 1) ^ 2 + 3 * ((-z 0 - z 1) / 2 + 1) ^ 2 =
            (z 0 - 2) ^ 2 + 3 * z 1 ^ 2 := by ring
        linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      · have : ((-z 0 - 3 * z 1) / 2) ^ 2 + 3 * ((z 0 - z 1) / 2) ^ 2 =
            z 0 ^ 2 + 3 * z 1 ^ 2 := by ring
        linarith
      · have : ((-z 0 - 3 * z 1) / 2 - 2) ^ 2 + 3 * ((z 0 - z 1) / 2) ^ 2 =
            (z 0 + 1) ^ 2 + 3 * (z 1 + 1) ^ 2 := by ring
        linarith
      · have : ((-z 0 - 3 * z 1) / 2 + 1) ^ 2 + 3 * ((z 0 - z 1) / 2 - 1) ^ 2 =
            (z 0 - 2) ^ 2 + 3 * z 1 ^ 2 := by ring
        linarith
      · have : ((-z 0 - 3 * z 1) / 2 + 1) ^ 2 + 3 * ((z 0 - z 1) / 2 + 1) ^ 2 =
            (z 0 + 1) ^ 2 + 3 * (z 1 - 1) ^ 2 := by ring
        linarith
  · obtain ⟨wm, hbox, hdist⟩ := hwit m
    refine ⟨rotAB k wm, ?_, ?_⟩
    · unfold InWitnessBox at hbox ⊢
      have hab : (rotAB k wm 0) ^ 2 + 3 * (rotAB k wm 1) ^ 2 = wm 0 ^ 2 + 3 * wm 1 ^ 2 := by
        fin_cases k <;> simp <;> ring
      have h2 : rotAB k wm 2 = wm 2 := by fin_cases k <;> rfl
      have h3 : rotAB k wm 3 = wm 3 := by fin_cases k <;> rfl
      rw [hab, h2, h3]; exact hbox
    · have hd : (rotAB k z 0 - rotAB k wm 0) ^ 2 + 3 * (rotAB k z 1 - rotAB k wm 1) ^ 2 +
          (rotAB k z 2 - rotAB k wm 2) ^ 2 + 3 * (rotAB k z 3 - rotAB k wm 3) ^ 2 =
          (z 0 - wm 0) ^ 2 + 3 * (z 1 - wm 1) ^ 2 + (z 2 - wm 2) ^ 2 + 3 * (z 3 - wm 3) ^ 2 := by
        fin_cases k <;> simp <;> ring
      linarith

private lemma flipB_inPolarCapZ {z : R4} (hz : InPolarCapZ z) : InPolarCapZ (flipB z) := by
  obtain ⟨⟨hb0, hb1, hb2, hb3⟩, hwit⟩ := hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun m => ?_⟩
  · simp [flipB]; linarith
  · simp [flipB]; linarith
  · simp only [flipB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [flipB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · obtain ⟨wm, hbox, hdist⟩ := hwit m
    refine ⟨flipB wm, ?_, ?_⟩
    · unfold InWitnessBox at hbox ⊢
      have hab : (flipB wm 0) ^ 2 + 3 * (flipB wm 1) ^ 2 = wm 0 ^ 2 + 3 * wm 1 ^ 2 := by
        simp [flipB]
      have h2 : flipB wm 2 = wm 2 := rfl
      have h3 : flipB wm 3 = wm 3 := rfl
      rw [hab, h2, h3]; exact hbox
    · simp only [flipB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith

private lemma flipD_inPolarCapZ {z : R4} (hz : InPolarCapZ z) : InPolarCapZ (flipD z) := by
  obtain ⟨⟨hb0, hb1, hb2, hb3⟩, hwit⟩ := hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun m => ?_⟩
  · simp [flipD]; linarith
  · simp [flipD]; linarith
  · simp [flipD]; linarith
  · simp [flipD]; linarith
  · let sw : Fin 3 → Fin 3 := ![0, 2, 1]
    obtain ⟨wm, hbox, hdist⟩ := hwit (sw m)
    refine ⟨flipD wm, ?_, ?_⟩
    · fin_cases m <;>
        (simp [InWitnessBox, sw, flipD] at hbox ⊢;
         obtain ⟨h1, h2, h3, h4, h5⟩ := hbox;
         exact ⟨h1, h2, h3, by linarith, by linarith⟩)
    · simp only [flipD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith

private lemma flipB_inPolarCell0_of_1 {z : R4} (hz : InPolarCell 1 z) : InPolarCell 0 (flipB z) := by
  let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
  have hsc : ∀ l : Fin 5, polarScoreR4 l (flipB z) = polarScoreR4 (perm l) z := by
    intro l; fin_cases l <;> simp [perm, flipB, polarScoreR4]
  intro j
  rw [hsc j, hsc 0]
  exact hz (perm j)

private lemma flipD_inPolarCell0 {z : R4} (hz : InPolarCell 0 z) : InPolarCell 0 (flipD z) := by
  let perm : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
  have hsc : ∀ l : Fin 5, polarScoreR4 l (flipD z) = polarScoreR4 (perm l) z := by
    intro l; fin_cases l <;> simp [perm, flipD, polarScoreR4]
  intro j
  rw [hsc j, hsc 0]
  exact hz (perm j)

private lemma flipD_inPolarCell2_of_3 {z : R4} (hz : InPolarCell 3 z) : InPolarCell 2 (flipD z) := by
  let perm : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
  have hsc : ∀ l : Fin 5, polarScoreR4 l (flipD z) = polarScoreR4 (perm l) z := by
    intro l; fin_cases l <;> simp [perm, flipD, polarScoreR4]
  intro j
  rw [hsc j, hsc 2]
  exact hz (perm j)

private lemma polar_unit_chord_cell0_or_cell1 {j : Fin 5} {u v : R4}
    (hu : InPolarCapZ u) (hv : InPolarCapZ v)
    (hcu : InPolarCell j u) (hcv : InPolarCell j v)
    (hd : distSqG polarCapMetric.gR4 u v = 1) :
    j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have hle := mkPolarPoly_diam_le polarCapCell2_valid (allowed := []) (by decide)
      hu hcu (by intro h hh; cases hh) hv hcv (by intro h hh; cases hh)
    linarith
  · exfalso
    have hle := mkPolarPoly_diam_le polarCapCell2_valid (allowed := []) (by decide)
      (flipD_inPolarCapZ hu) (flipD_inPolarCell2_of_3 hcu) (by intro h hh; cases hh)
      (flipD_inPolarCapZ hv) (flipD_inPolarCell2_of_3 hcv) (by intro h hh; cases hh)
    rw [flipD_distSq] at hle
    linarith
  · exfalso
    have hle := mkPolarPoly_diam_le polarCapCell4_valid (allowed := []) (by decide)
      hu hcu (by intro h hh; cases hh) hv hcv (by intro h hh; cases hh)
    linarith

private lemma polar_cell0_unit_chord_ordered {u v : R4}
    (hu : InPolarCapZ u) (hv : InPolarCapZ v)
    (hcu : InPolarCell 0 u) (hcv : InPolarCell 0 v)
    (hd : distSqG polarCapMetric.gR4 u v = 1) :
    ∃ u' v' : R4, (u' = u ∧ v' = v ∨ u' = v ∧ v' = u) ∧
      InPolarCapZ u' ∧ InPolarCapZ v' ∧
      InPolarCell 0 u' ∧ InPolarCell 0 v' ∧
      distSqG polarCapMetric.gR4 u' v' = 1 ∧
      1 / 2 ≤ u' 2 ∧ v' 2 ≤ -1 / 5 := by
  have hord : ∃ u' v' : R4, (u' = u ∧ v' = v ∨ u' = v ∧ v' = u) ∧ v' 2 ≤ u' 2 := by
    rcases le_total (v 2) (u 2) with hle | hge
    · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hle⟩
    · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hge⟩
  obtain ⟨u', v', hswap, hv2_le⟩ := hord
  have hprops : InPolarCapZ u' ∧ InPolarCapZ v' ∧ InPolarCell 0 u' ∧ InPolarCell 0 v' ∧
      distSqG polarCapMetric.gR4 u' v' = 1 := by
    rcases hswap with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
    · rw [hu_eq, hv_eq]; exact ⟨hu, hv, hcu, hcv, hd⟩
    · rw [hu_eq, hv_eq]
      refine ⟨hv, hu, hcv, hcu, ?_⟩
      have hsym : distSqG polarCapMetric.gR4 v u = distSqG polarCapMetric.gR4 u v := by
        simp only [distSqG]; ring
      rw [hsym, hd]
  refine ⟨u', v', hswap, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hex_u : ∀ h ∈ ([⟨0, 0, 2, 0, 1⟩] : List HalfspaceZ), h.holds u' := by
      intro h hh; simp only [List.mem_singleton] at hh; subst hh
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_ofNat, Int.cast_one, zero_mul, zero_add, add_zero]
      linarith
    have hex_v : ∀ h ∈ ([⟨0, 0, 2, 0, 1⟩] : List HalfspaceZ), h.holds v' := by
      intro h hh; simp only [List.mem_singleton] at hh; subst hh
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_ofNat, Int.cast_one, zero_mul, zero_add, add_zero]
      linarith
    have hle := mkPolarPoly_diam_le polarCapCell0CLeHalf_valid (by decide)
      hprops.1 hprops.2.2.1 hex_u hprops.2.1 hprops.2.2.2.1 hex_v
    linarith [hprops.2.2.2.2]
  · by_contra hgt
    push Not at hgt
    have hex_u : ∀ h ∈ ([⟨0, 0, -5, 0, 1⟩] : List HalfspaceZ), h.holds u' := by
      intro h hh; simp only [List.mem_singleton] at hh; subst hh
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one, zero_mul, zero_add, add_zero]
      linarith
    have hex_v : ∀ h ∈ ([⟨0, 0, -5, 0, 1⟩] : List HalfspaceZ), h.holds v' := by
      intro h hh; simp only [List.mem_singleton] at hh; subst hh
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one, zero_mul, zero_add, add_zero]
      linarith
    have hle := mkPolarPoly_diam_le polarCapCell0CGeNegFifth_valid (by decide)
      hprops.1 hprops.2.2.1 hex_u hprops.2.1 hprops.2.2.2.1 hex_v
    linarith [hprops.2.2.2.2]

private lemma polar_band_contradiction
    {boxTop boxBot : BipartitePolarBox}
    {A B C D Mp Mq LpA LpB gap : Int}
    {pCuts qCuts : List HalfspaceZ}
    (hTop : boxTop.valid 0 = true)
    (hBot : boxBot.valid 0 = true)
    (hTopP : boxTop.cutsP.all
      (checkPolarExtraCuts (⟨0, 0, -2, 0, -1⟩ :: ⟨A, 3 * B, C, 3 * D, Mp⟩ :: pCuts)) = true)
    (hTopQ : boxTop.cutsQ.all (checkPolarExtraCuts [⟨0, 0, 5, 0, -1⟩]) = true)
    (hBotP : boxBot.cutsP.all (checkPolarExtraCuts [⟨0, 0, -2, 0, -1⟩]) = true)
    (hBotQ : boxBot.cutsQ.all
      (checkPolarExtraCuts (⟨0, 0, 5, 0, -1⟩ :: ⟨-LpA, -LpB, -C, -3 * D, -Mq⟩ :: qCuts)) = true)
    (hLpA : 2 * LpA = -A - 3 * B)
    (hLpB : 2 * LpB = 3 * A - 3 * B)
    (hgap_eq : Mp - Mq = gap)
    (hgap_pos : 0 < gap)
    (hgap_sq : 12 * (A ^ 2 + 3 * B ^ 2 + C ^ 2 + 3 * D ^ 2) < gap ^ 2)
    {u0 v0 u2 v2 : R4}
    (hu0 : InPolarCapZ u0) (hv0 : InPolarCapZ v0)
    (hcu0 : InPolarCell 0 u0) (hcv0 : InPolarCell 0 v0)
    (hd0 : distSqG polarCapMetric.gR4 u0 v0 = 1)
    (hu0_c : 1 / 2 ≤ u0 2) (hv0_c : v0 2 ≤ -1 / 5)
    (hu0_p : ∀ h ∈ pCuts, h.holds u0)
    (hu2 : InPolarCapZ u2) (hv2 : InPolarCapZ v2)
    (hcu2 : InPolarCell 0 (rotAB 2 u2)) (hcv2 : InPolarCell 0 (rotAB 2 v2))
    (hd2 : distSqG polarCapMetric.gR4 u2 v2 = 1)
    (hu2_c : 1 / 2 ≤ u2 2) (hv2_c : v2 2 ≤ -1 / 5)
    (hv2_q : ∀ h ∈ qCuts, h.holds (rotAB 2 v2))
    (hcross : distSqG polarCapMetric.gR4 u0 v2 ≤ 1) :
    False := by
  have hc_half : ∀ {w : R4}, 1 / 2 ≤ w 2 → (⟨0, 0, -2, 0, -1⟩ : HalfspaceZ).holds w := by
    intro w hw; unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    linarith
  have hc_fifth : ∀ {w : R4}, w 2 ≤ -1 / 5 → (⟨0, 0, 5, 0, -1⟩ : HalfspaceZ).holds w := by
    intro w hw; unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    linarith
  let L : R4 → ℝ := fun z =>
    (A : ℝ) * z 0 + 3 * (B : ℝ) * z 1 + (C : ℝ) * z 2 + 3 * (D : ℝ) * z 3
  have hLu0_gt : (Mp : ℝ) < L u0 := by
    by_contra hle
    push Not at hle
    have hL_hs : (⟨A, 3 * B, C, 3 * D, Mp⟩ : HalfspaceZ).holds u0 := by
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_mul, Int.cast_ofNat]
      dsimp [L] at hle; linarith
    have hd_le := BipartitePolarBox.distSq_le boxTop 0 hTop
      (polarCapCuts_all_hold hTopP hu0 hcu0 (by
        intro h hh; rcases List.mem_cons.mp hh with rfl | hh2
        · exact hc_half hu0_c
        · rcases List.mem_cons.mp hh2 with rfl | hh3
          · exact hL_hs
          · exact hu0_p h hh3))
      (polarCapCuts_all_hold hTopQ hv0 hcv0 (by
        intro h hh; simp only [List.mem_singleton] at hh; subst hh; exact hc_fifth hv0_c))
    linarith
  have hLv2_lt : L v2 < (Mq : ℝ) := by
    by_contra hge
    push Not at hge
    have hLpA_R : 2 * (LpA : ℝ) = -(A : ℝ) - 3 * (B : ℝ) := by exact_mod_cast hLpA
    have hLpB_R : 2 * (LpB : ℝ) = 3 * (A : ℝ) - 3 * (B : ℝ) := by exact_mod_cast hLpB
    have hL_rot : (LpA : ℝ) * (rotAB 2 v2) 0 + (LpB : ℝ) * (rotAB 2 v2) 1 +
        (C : ℝ) * (rotAB 2 v2) 2 + 3 * (D : ℝ) * (rotAB 2 v2) 3 = L v2 := by
      simp only [rotAB_two, L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (-(v2 0 + 3 * v2 1) / 4) * hLpA_R + ((v2 0 - v2 1) / 4) * hLpB_R
    have hL_hs : (⟨-LpA, -LpB, -C, -3 * D, -Mq⟩ : HalfspaceZ).holds (rotAB 2 v2) := by
      unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
      linarith
    have hu2_rot_c : 1 / 2 ≤ (rotAB 2 u2) 2 := hu2_c
    have hv2_rot_c : (rotAB 2 v2) 2 ≤ -1 / 5 := hv2_c
    have hd_le := BipartitePolarBox.distSq_le boxBot 0 hBot
      (polarCapCuts_all_hold hBotP (rotAB_inPolarCapZ 2 hu2) hcu2 (by
        intro h hh; simp only [List.mem_singleton] at hh; subst hh; exact hc_half hu2_rot_c))
      (polarCapCuts_all_hold hBotQ (rotAB_inPolarCapZ 2 hv2) hcv2 (by
        intro h hh; rcases List.mem_cons.mp hh with rfl | hh2
        · exact hc_fifth hv2_rot_c
        · rcases List.mem_cons.mp hh2 with rfl | hh3
          · exact hL_hs
          · exact hv2_q h hh3))
    rw [rotAB_distSq] at hd_le
    linarith
  have hgap_R : (Mp : ℝ) - (Mq : ℝ) = (gap : ℝ) := by exact_mod_cast hgap_eq
  have hgap_pos_R : (0 : ℝ) < (gap : ℝ) := by exact_mod_cast hgap_pos
  have hgap_sq_R :
      12 * ((A : ℝ) ^ 2 + 3 * (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + 3 * (D : ℝ) ^ 2) < (gap : ℝ) ^ 2 := by
    exact_mod_cast hgap_sq
  have hdiff_gt : (gap : ℝ) < L u0 - L v2 := by linarith
  have hcs := dotG_cauchy_schwarz
    (g := ![1, 3, 1, 3])
    (by intro j; fin_cases j <;> norm_num)
    ![(A : ℝ), (B : ℝ), (C : ℝ), (D : ℝ)]
    ![u0 0 - v2 0, u0 1 - v2 1, u0 2 - v2 2, u0 3 - v2 3]
  have hdot_eq : dotG ![1, 3, 1, 3] ![(A : ℝ), (B : ℝ), (C : ℝ), (D : ℝ)]
      ![u0 0 - v2 0, u0 1 - v2 1, u0 2 - v2 2, u0 3 - v2 3] = L u0 - L v2 := by
    simp only [dotG, L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hnormA : dotG ![1, 3, 1, 3] ![(A : ℝ), (B : ℝ), (C : ℝ), (D : ℝ)]
      ![(A : ℝ), (B : ℝ), (C : ℝ), (D : ℝ)] =
      (A : ℝ) ^ 2 + 3 * (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + 3 * (D : ℝ) ^ 2 := by
    simp only [dotG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hnormU : dotG ![1, 3, 1, 3]
      ![u0 0 - v2 0, u0 1 - v2 1, u0 2 - v2 2, u0 3 - v2 3]
      ![u0 0 - v2 0, u0 1 - v2 1, u0 2 - v2 2, u0 3 - v2 3] =
      12 * distSqG polarCapMetric.gR4 u0 v2 := by
    simp only [dotG, distSqG, polarCapMetric, MetricBoundZ.gR4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hdot_eq, hnormA, hnormU] at hcs
  have hQA_nn : 0 ≤ (A : ℝ) ^ 2 + 3 * (B : ℝ) ^ 2 + (C : ℝ) ^ 2 + 3 * (D : ℝ) ^ 2 := by
    positivity
  have hgap_lt_diff_sq : (gap : ℝ) ^ 2 < (L u0 - L v2) ^ 2 := by
    nlinarith [hdiff_gt, hgap_pos_R]
  nlinarith

private lemma no_two_cell0_unit_chords_frame0_frame2
    {p0 q0 p2 q2 : R4}
    (hp0 : InPolarCapZ p0) (hq0 : InPolarCapZ q0)
    (hcp0 : InPolarCell 0 p0) (hcq0 : InPolarCell 0 q0)
    (hd0 : distSqG polarCapMetric.gR4 p0 q0 = 1)
    (hp2 : InPolarCapZ p2) (hq2 : InPolarCapZ q2)
    (hcp2 : InPolarCell 0 (rotAB 2 p2)) (hcq2 : InPolarCell 0 (rotAB 2 q2))
    (hd2 : distSqG polarCapMetric.gR4 p2 q2 = 1)
    (hmut : ∀ x ∈ ({p0, q0} : Set R4), ∀ y ∈ ({p2, q2} : Set R4),
      distSqG polarCapMetric.gR4 x y ≤ 1) :
    False := by
  obtain ⟨u0r, v0r, hsw0, hu0r_cap, hv0r_cap, hcu0r, hcv0r, hd0r, hu0r_c, hv0r_c⟩ :=
    polar_cell0_unit_chord_ordered hp0 hq0 hcp0 hcq0 hd0
  obtain ⟨u2p, v2p, hsw2, _, _, hcu2p, hcv2p, hd2p, hu2p_c, hv2p_c⟩ :=
    polar_cell0_unit_chord_ordered (rotAB_inPolarCapZ 2 hp2) (rotAB_inPolarCapZ 2 hq2)
      hcp2 hcq2 (by rw [rotAB_distSq]; exact hd2)
  have hex_u2v2 : ∃ u2r v2r : R4,
      (u2r = p2 ∧ v2r = q2 ∨ u2r = q2 ∧ v2r = p2) ∧
      u2p = rotAB 2 u2r ∧ v2p = rotAB 2 v2r ∧
      InPolarCapZ u2r ∧ InPolarCapZ v2r ∧
      distSqG polarCapMetric.gR4 u2r v2r = 1 ∧
      1 / 2 ≤ u2r 2 ∧ v2r 2 ≤ -1 / 5 := by
    rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p2, q2, Or.inl ⟨rfl, rfl⟩, rfl, rfl, hp2, hq2, hd2, hu2p_c, hv2p_c⟩
    · refine ⟨q2, p2, Or.inr ⟨rfl, rfl⟩, rfl, rfl, hq2, hp2, ?_, hu2p_c, hv2p_c⟩
      have : distSqG polarCapMetric.gR4 q2 p2 = distSqG polarCapMetric.gR4 p2 q2 := by
        simp only [distSqG]; ring
      rw [this, hd2]
  obtain ⟨u2r, v2r, hsw2r, hu2p_eq, hv2p_eq, hu2r_cap, hv2r_cap, hd2r, hu2r_c, hv2r_c⟩ :=
    hex_u2v2
  rw [hu2p_eq] at hcu2p
  rw [hv2p_eq] at hcv2p
  have hcross_raw : distSqG polarCapMetric.gR4 u0r v2r ≤ 1 := by
    have hm0 : u0r ∈ ({p0, q0} : Set R4) := by
      rcases hsw0 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hm2 : v2r ∈ ({p2, q2} : Set R4) := by
      rcases hsw2r with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    exact hmut u0r hm0 v2r hm2
  -- Enforce `v2 3 ≤ 0` via `flipD` if needed
  have hex_negD : ∃ u0 v0 u2 v2 : R4,
      InPolarCapZ u0 ∧ InPolarCapZ v0 ∧ InPolarCell 0 u0 ∧ InPolarCell 0 v0 ∧
      distSqG polarCapMetric.gR4 u0 v0 = 1 ∧ 1 / 2 ≤ u0 2 ∧ v0 2 ≤ -1 / 5 ∧
      InPolarCapZ u2 ∧ InPolarCapZ v2 ∧
      InPolarCell 0 (rotAB 2 u2) ∧ InPolarCell 0 (rotAB 2 v2) ∧
      distSqG polarCapMetric.gR4 u2 v2 = 1 ∧ 1 / 2 ≤ u2 2 ∧ v2 2 ≤ -1 / 5 ∧
      distSqG polarCapMetric.gR4 u0 v2 ≤ 1 ∧ v2 3 ≤ 0 := by
    by_cases hv3 : v2r 3 ≤ 0
    · exact ⟨u0r, v0r, u2r, v2r, hu0r_cap, hv0r_cap, hcu0r, hcv0r, hd0r, hu0r_c, hv0r_c,
        hu2r_cap, hv2r_cap, hcu2p, hcv2p, hd2r, hu2r_c, hv2r_c, hcross_raw, hv3⟩
    · push Not at hv3
      refine ⟨flipD u0r, flipD v0r, flipD u2r, flipD v2r,
        flipD_inPolarCapZ hu0r_cap, flipD_inPolarCapZ hv0r_cap,
        flipD_inPolarCell0 hcu0r, flipD_inPolarCell0 hcv0r,
        by rw [flipD_distSq]; exact hd0r, hu0r_c, hv0r_c,
        flipD_inPolarCapZ hu2r_cap, flipD_inPolarCapZ hv2r_cap,
        by rw [rotAB_flipD]; exact flipD_inPolarCell0 hcu2p,
        by rw [rotAB_flipD]; exact flipD_inPolarCell0 hcv2p,
        by rw [flipD_distSq]; exact hd2r, hu2r_c, hv2r_c,
        by rw [flipD_distSq]; exact hcross_raw,
        by simp [flipD]; linarith⟩
  obtain ⟨u0, v0, u2, v2, hu0, hv0, hcu0, hcv0, hd0', hu0_c, hv0_c,
    hu2, hv2, hcu2, hcv2, hd2', hu2_c, hv2_c, hcross, hv2_3_le0⟩ := hex_negD
  by_cases hb1 : -17 / 100 ≤ v2 3
  · -- Band HighD: `-17 / 100 ≤ v2 3 ≤ 0`, `(A, B, C, D) = (-191, 15, 304, 2), Mp = 630, Mq = -617`
    exact polar_band_contradiction
      polarCapHighDTop_valid polarCapHighDBot_valid
      (pCuts := []) (qCuts := [⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, -100, 17⟩])
      (A := -191) (B := 15) (C := 304) (D := 2)
      (Mp := 630) (Mq := -617) (LpA := 73) (LpB := -309) (gap := 1247)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hu0 hv0 hcu0 hcv0 hd0' hu0_c hv0_c (by intro h hh; cases hh)
      hu2 hv2 hcu2 hcv2 hd2' hu2_c hv2_c
      (by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh2
        · unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
          dsimp [rotAB]; norm_num; linarith
        · simp only [List.mem_singleton] at hh2; subst hh2
          unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
          dsimp [rotAB]; norm_num; linarith)
      hcross
  · push Not at hb1
    by_cases hb2 : -33 / 100 ≤ v2 3
    · -- Band MidD: `-33 / 100 ≤ v2 3 ≤ -17 / 100`, `(A, B, C, D) = (-190, 16, 296, 13), Mp = 605`
      exact polar_band_contradiction
        polarCapMidDTop_valid polarCapMidDBot_valid
        (pCuts := []) (qCuts := [⟨0, 0, 0, 100, -17⟩, ⟨0, 0, 0, -100, 33⟩])
        (A := -190) (B := 16) (C := 296) (D := 13)
        (Mp := 605) (Mq := -620) (LpA := 71) (LpB := -309) (gap := 1225)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hu0 hv0 hcu0 hcv0 hd0' hu0_c hv0_c (by intro h hh; cases hh)
        hu2 hv2 hcu2 hcv2 hd2' hu2_c hv2_c
        (by
          intro h hh
          rcases List.mem_cons.mp hh with rfl | hh2
          · unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
            dsimp [rotAB]; norm_num; linarith
          · simp only [List.mem_singleton] at hh2; subst hh2
            unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
            dsimp [rotAB]; norm_num; linarith)
        hcross
    · push Not at hb2
      by_cases hb3 : -15 / 100 ≤ u0 3
      · -- Band LowDUpperP: `v2 3 ≤ -33 / 100` and `-15 / 100 ≤ u0 3`
        exact polar_band_contradiction
          polarCapLowDUpperPTop_valid polarCapLowDUpperPBot_valid
          (pCuts := [⟨0, 0, 0, -100, 15⟩]) (qCuts := [⟨0, 0, 0, 100, -33⟩])
          (A := -190) (B := 16) (C := 286) (D := 36)
          (Mp := 593) (Mq := -620) (LpA := 71) (LpB := -309) (gap := 1213)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          hu0 hv0 hcu0 hcv0 hd0' hu0_c hv0_c
          (by
            intro h hh; simp only [List.mem_singleton] at hh; subst hh
            unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; norm_num; linarith)
          hu2 hv2 hcu2 hcv2 hd2' hu2_c hv2_c
          (by
            intro h hh; simp only [List.mem_singleton] at hh; subst hh
            unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
            dsimp [rotAB]; norm_num; linarith)
          hcross
      · push Not at hb3
        -- Band LowDLowerP: `v2 3 ≤ -33 / 100` and `u0 3 ≤ -15 / 100`
        exact polar_band_contradiction
          polarCapLowDLowerPTop_valid polarCapLowDLowerPBot_valid
          (pCuts := [⟨0, 0, 0, 100, -15⟩]) (qCuts := [⟨0, 0, 0, 100, -33⟩])
          (A := -176) (B := 8) (C := 285) (D := 22)
          (Mp := 578) (Mq := -591) (LpA := 76) (LpB := -276) (gap := 1169)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          hu0 hv0 hcu0 hcv0 hd0' hu0_c hv0_c
          (by
            intro h hh; simp only [List.mem_singleton] at hh; subst hh
            unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; norm_num; linarith)
          hu2 hv2 hcu2 hcv2 hd2' hu2_c hv2_c
          (by
            intro h hh; simp only [List.mem_singleton] at hh; subst hh
            unfold HalfspaceZ.holds HalfspaceZ.normalR dotR
            dsimp [rotAB]; norm_num; linarith)
          hcross

private lemma no_two_cell0_unit_chords_any_frames {k0 k2 : Fin 3} (hne : k2 = k0 + 2)
    {p0 q0 p2 q2 : R4}
    (hp0 : InPolarCapZ p0) (hq0 : InPolarCapZ q0)
    (hcp0 : InPolarCell 0 (rotAB k0 p0)) (hcq0 : InPolarCell 0 (rotAB k0 q0))
    (hd0 : distSqG polarCapMetric.gR4 p0 q0 = 1)
    (hp2 : InPolarCapZ p2) (hq2 : InPolarCapZ q2)
    (hcp2 : InPolarCell 0 (rotAB k2 p2)) (hcq2 : InPolarCell 0 (rotAB k2 q2))
    (hd2 : distSqG polarCapMetric.gR4 p2 q2 = 1)
    (hmut : ∀ x ∈ ({p0, q0} : Set R4), ∀ y ∈ ({p2, q2} : Set R4),
      distSqG polarCapMetric.gR4 x y ≤ 1) :
    False := by
  subst hne
  refine no_two_cell0_unit_chords_frame0_frame2
    (rotAB_inPolarCapZ k0 hp0) (rotAB_inPolarCapZ k0 hq0) hcp0 hcq0
    (by rw [rotAB_distSq]; exact hd0)
    (rotAB_inPolarCapZ k0 hp2) (rotAB_inPolarCapZ k0 hq2)
    (by rw [rotAB_add, add_comm 2 k0]; exact hcp2)
    (by rw [rotAB_add, add_comm 2 k0]; exact hcq2)
    (by rw [rotAB_distSq]; exact hd2) ?_
  intro x hx y hy
  rcases hx with rfl | hx1
  · rcases hy with rfl | hy1
    · rw [rotAB_distSq]; exact hmut p0 (by simp) p2 (by simp)
    · simp only [mem_singleton_iff] at hy1; subst hy1
      rw [rotAB_distSq]; exact hmut p0 (by simp) q2 (by simp)
  · simp only [mem_singleton_iff] at hx1; subst hx1
    rcases hy with rfl | hy1
    · rw [rotAB_distSq]; exact hmut q0 (by simp) p2 (by simp)
    · simp only [mem_singleton_iff] at hy1; subst hy1
      rw [rotAB_distSq]; exact hmut q0 (by simp) q2 (by simp)

private lemma no_three_polar_unit_chords
    (j : Fin 3 → Fin 5) (p q : Fin 3 → R4)
    (hcap_p : ∀ k, InPolarCapZ (p k))
    (hcap_q : ∀ k, InPolarCapZ (q k))
    (hcell_p : ∀ k, InPolarCell (j k) (rotAB k (p k)))
    (hcell_q : ∀ k, InPolarCell (j k) (rotAB k (q k)))
    (hunit : ∀ k, distSqG polarCapMetric.gR4 (p k) (q k) = 1)
    (hmut : ∀ k1 k2,
      distSqG polarCapMetric.gR4 (p k1) (p k2) ≤ 1 ∧
      distSqG polarCapMetric.gR4 (p k1) (q k2) ≤ 1 ∧
      distSqG polarCapMetric.gR4 (q k1) (p k2) ≤ 1 ∧
      distSqG polarCapMetric.gR4 (q k1) (q k2) ≤ 1) :
    False := by
  have hj01 : ∀ k : Fin 3, j k = 0 ∨ j k = 1 := fun k =>
    polar_unit_chord_cell0_or_cell1
      (rotAB_inPolarCapZ k (hcap_p k)) (rotAB_inPolarCapZ k (hcap_q k))
      (hcell_p k) (hcell_q k) (by rw [rotAB_distSq]; exact hunit k)
  have hmut_pair : ∀ k0 k2 : Fin 3,
      ∀ x ∈ ({p k0, q k0} : Set R4), ∀ y ∈ ({p k2, q k2} : Set R4),
        distSqG polarCapMetric.gR4 x y ≤ 1 := by
    intro k0 k2 x hx y hy
    obtain ⟨h1, h2, h3, h4⟩ := hmut k0 k2
    rcases hx with rfl | hx1 <;> (try simp only [mem_singleton_iff] at hx1; try subst hx1) <;>
    rcases hy with rfl | hy1 <;> (try simp only [mem_singleton_iff] at hy1; try subst hy1)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hmut_flipB : ∀ k0 k2 : Fin 3,
      ∀ x ∈ ({flipB (p k0), flipB (q k0)} : Set R4),
      ∀ y ∈ ({flipB (p k2), flipB (q k2)} : Set R4),
        distSqG polarCapMetric.gR4 x y ≤ 1 := by
    intro k0 k2 x hx y hy
    obtain ⟨h1, h2, h3, h4⟩ := hmut k0 k2
    rcases hx with rfl | hx1 <;> (try simp only [mem_singleton_iff] at hx1; try subst hx1) <;>
    rcases hy with rfl | hy1 <;> (try simp only [mem_singleton_iff] at hy1; try subst hy1) <;>
    rw [flipB_distSq]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hcell1_to_0 : ∀ k : Fin 3, j k = 1 →
      InPolarCell 0 (rotAB (-k) (flipB (p k))) ∧ InPolarCell 0 (rotAB (-k) (flipB (q k))) := by
    intro k hjk
    have hp1 : InPolarCell 1 (rotAB k (p k)) := hjk ▸ hcell_p k
    have hq1 : InPolarCell 1 (rotAB k (q k)) := hjk ▸ hcell_q k
    rw [rotAB_flipB, neg_neg, rotAB_flipB, neg_neg]
    exact ⟨flipB_inPolarCell0_of_1 hp1, flipB_inPolarCell0_of_1 hq1⟩
  rcases hj01 0 with h0 | h0 <;> rcases hj01 1 with h1 | h1 <;> rcases hj01 2 with h2 | h2
  · -- (0, 0, 0): frames 0 and 2 share Cell 0
    exact no_two_cell0_unit_chords_any_frames (k0 := 0) (k2 := 2) rfl
      (hcap_p 0) (hcap_q 0) (h0 ▸ hcell_p 0) (h0 ▸ hcell_q 0) (hunit 0)
      (hcap_p 2) (hcap_q 2) (h2 ▸ hcell_p 2) (h2 ▸ hcell_q 2) (hunit 2) (hmut_pair 0 2)
  · -- (0, 0, 1): frames 1 and 0 (`1 + 2 = 0`) share Cell 0
    exact no_two_cell0_unit_chords_any_frames (k0 := 1) (k2 := 0) (by decide)
      (hcap_p 1) (hcap_q 1) (h1 ▸ hcell_p 1) (h1 ▸ hcell_q 1) (hunit 1)
      (hcap_p 0) (hcap_q 0) (h0 ▸ hcell_p 0) (h0 ▸ hcell_q 0) (hunit 0) (hmut_pair 1 0)
  · -- (0, 1, 0): frames 0 and 2 share Cell 0
    exact no_two_cell0_unit_chords_any_frames (k0 := 0) (k2 := 2) rfl
      (hcap_p 0) (hcap_q 0) (h0 ▸ hcell_p 0) (h0 ▸ hcell_q 0) (hunit 0)
      (hcap_p 2) (hcap_q 2) (h2 ▸ hcell_p 2) (h2 ▸ hcell_q 2) (hunit 2) (hmut_pair 0 2)
  · -- (0, 1, 1): via `flipB`, `-1 = 2` and `-2 = 1` (`1 + 2 = 0`... wait: `2 + 2 = 1`!)
    exact no_two_cell0_unit_chords_any_frames (k0 := 2) (k2 := 1) (by decide)
      (flipB_inPolarCapZ (hcap_p 1)) (flipB_inPolarCapZ (hcap_q 1))
      (hcell1_to_0 1 h1).1 (hcell1_to_0 1 h1).2 (by rw [flipB_distSq]; exact hunit 1)
      (flipB_inPolarCapZ (hcap_p 2)) (flipB_inPolarCapZ (hcap_q 2))
      (hcell1_to_0 2 h2).1 (hcell1_to_0 2 h2).2 (by rw [flipB_distSq]; exact hunit 2)
      (hmut_flipB 1 2)
  · -- (1, 0, 0): frames 2 and 1 (`2 + 2 = 1`) share Cell 0
    exact no_two_cell0_unit_chords_any_frames (k0 := 2) (k2 := 1) (by decide)
      (hcap_p 2) (hcap_q 2) (h2 ▸ hcell_p 2) (h2 ▸ hcell_q 2) (hunit 2)
      (hcap_p 1) (hcap_q 1) (h1 ▸ hcell_p 1) (h1 ▸ hcell_q 1) (hunit 1) (hmut_pair 2 1)
  · -- (1, 0, 1): via `flipB`, `-0 = 0` and `-2 = 1` (`1 + 2 = 0`)
    exact no_two_cell0_unit_chords_any_frames (k0 := 1) (k2 := 0) (by decide)
      (flipB_inPolarCapZ (hcap_p 2)) (flipB_inPolarCapZ (hcap_q 2))
      (hcell1_to_0 2 h2).1 (hcell1_to_0 2 h2).2 (by rw [flipB_distSq]; exact hunit 2)
      (flipB_inPolarCapZ (hcap_p 0)) (flipB_inPolarCapZ (hcap_q 0))
      (hcell1_to_0 0 h0).1 (hcell1_to_0 0 h0).2 (by rw [flipB_distSq]; exact hunit 0)
      (hmut_flipB 2 0)
  · -- (1, 1, 0): via `flipB`, `-0 = 0` and `-1 = 2` (`0 + 2 = 2`)
    exact no_two_cell0_unit_chords_any_frames (k0 := 0) (k2 := 2) rfl
      (flipB_inPolarCapZ (hcap_p 0)) (flipB_inPolarCapZ (hcap_q 0))
      (hcell1_to_0 0 h0).1 (hcell1_to_0 0 h0).2 (by rw [flipB_distSq]; exact hunit 0)
      (flipB_inPolarCapZ (hcap_p 1)) (flipB_inPolarCapZ (hcap_q 1))
      (hcell1_to_0 1 h1).1 (hcell1_to_0 1 h1).2 (by rw [flipB_distSq]; exact hunit 1)
      (hmut_flipB 0 1)
  · -- (1, 1, 1): via `flipB`, `-0 = 0` and `-1 = 2` (`0 + 2 = 2`)
    exact no_two_cell0_unit_chords_any_frames (k0 := 0) (k2 := 2) rfl
      (flipB_inPolarCapZ (hcap_p 0)) (flipB_inPolarCapZ (hcap_q 0))
      (hcell1_to_0 0 h0).1 (hcell1_to_0 0 h0).2 (by rw [flipB_distSq]; exact hunit 0)
      (flipB_inPolarCapZ (hcap_p 1)) (flipB_inPolarCapZ (hcap_q 1))
      (hcell1_to_0 1 h1).1 (hcell1_to_0 1 h1).2 (by rw [flipB_distSq]; exact hunit 1)
      (hmut_flipB 0 1)

/-! ## Part V: Zero-Calculus Polar Cap Witness Enclosure and Main Theorem (`ρ ≥ 23 / 40`) -/

private lemma exists_angle_of_unit {u2 u3 : ℝ} (hu : u2 ^ 2 + u3 ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u2 ∧ Real.sin θ = u3 := by
  have hu2_lo : -1 ≤ u2 := by nlinarith [sq_nonneg u3]
  have hu2_hi : u2 ≤ 1 := by nlinarith [sq_nonneg u3]
  have h1m : 1 - u2 ^ 2 = u3 ^ 2 := by linarith
  by_cases hu3 : 0 ≤ u3
  · refine ⟨Real.arccos u2, Real.cos_arccos hu2_lo hu2_hi, ?_⟩
    rw [Real.sin_arccos, h1m, Real.sqrt_sq hu3]
  · push Not at hu3
    refine ⟨-Real.arccos u2, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu2_lo hu2_hi]
    · rw [Real.sin_neg, Real.sin_arccos, h1m,
        show u3 ^ 2 = (-u3) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      ring

private lemma frameCoords_eq_rotAB_zero (k : Fin 3) (θ : ℝ) (x : E) :
    frameCoords k θ x = rotAB k (frameCoords 0 θ x) := by
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [frameCoords, rotAB, hcos1, hsin1, hcos2, hsin2] <;>
    (ring_nf; try (rw [root_three_sq]; ring))

private lemma frameCoords_zero_apply (θ : ℝ) (x : E) :
    frameCoords 0 θ x =
      ![2 * Real.sqrt 3 * x 0, 2 * x 1,
        2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
        2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)] := by
  ext i; fin_cases i <;> simp [frameCoords]

private lemma frameCoords_zero_quad_diff (θ : ℝ) (x y : E) :
    (frameCoords 0 θ x 0 - frameCoords 0 θ y 0) ^ 2 +
      3 * (frameCoords 0 θ x 1 - frameCoords 0 θ y 1) ^ 2 +
      (frameCoords 0 θ x 2 - frameCoords 0 θ y 2) ^ 2 +
      3 * (frameCoords 0 θ x 3 - frameCoords 0 θ y 3) ^ 2 =
    12 * dist x y ^ 2 := by
  rw [frameCoords_zero_apply, frameCoords_zero_apply, dist_eq_norm_sub, norm_sq_eq_four]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
  ring_nf
  rw [root_three_sq]
  linear_combination 12 * ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) * hsc

private lemma frameCoords_zero_distSqG (θ : ℝ) (x y : E) :
    distSqG polarCapMetric.gR4 (frameCoords 0 θ x) (frameCoords 0 θ y) = dist x y ^ 2 := by
  have hq := frameCoords_zero_quad_diff θ x y
  unfold distSqG polarCapMetric MetricBoundZ.gR4
  simp only [Nat.cast_one, Nat.cast_ofNat]
  linarith

private lemma mem_cell_imp_inPolarCell {k : Fin 3} {θ : ℝ} {j : Fin 5} {x : E}
    (hx : x ∈ cell k θ j) :
    InPolarCell j (frameCoords k θ x) := by
  have hsc : ∀ l : Fin 5, polarScoreR4 l (frameCoords k θ x) = 10 * score k θ x l := by
    intro l
    fin_cases l <;>
      simp [polarScoreR4, score] <;> ring
  intro l
  rw [hsc l, hsc j]
  have h := hx l
  linarith

private lemma frameCoords_zero_inPolarBalls {x : E} (hx : InEquilateralHull x) (θ : ℝ) :
    InPolarBalls (frameCoords 0 θ x) := by
  have h0 := frameCoords_zero_quad_diff θ x 0
  have hc0 := frameCoords_zero_quad_diff θ x (contact false 0)
  have hc1 := frameCoords_zero_quad_diff θ x (contact false 1)
  have hc2 := frameCoords_zero_quad_diff θ x (contact false 2)
  have hf_zero : frameCoords 0 θ 0 = ![0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [frameCoords]
  have hf_c0 : frameCoords 0 θ (contact false 0) = ![2, 0, 0, 0] :=
    frameCoords_contact 0 θ
  have hf_c1 : frameCoords 0 θ (contact false 1) = ![-1, 1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [frameCoords, contact]; ring_nf; rw [root_three_sq]; norm_num
  have hf_c2 : frameCoords 0 θ (contact false 2) = ![-1, -1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [frameCoords, contact] <;> ring_nf; rw [root_three_sq]; norm_num
  rw [hf_zero, dist_zero_right] at h0
  rw [hf_c0] at hc0
  rw [hf_c1] at hc1
  rw [hf_c2] at hc2
  have hd0 : dist x (contact false 0) ^ 2 ≤ 1 := by
    have h := hx.2 0; nlinarith only [h, dist_nonneg (x := x) (y := contact false 0)]
  have hd1 : dist x (contact false 1) ^ 2 ≤ 1 := by
    have h := hx.2 1; nlinarith only [h, dist_nonneg (x := x) (y := contact false 1)]
  have hd2 : dist x (contact false 2) ^ 2 ≤ 1 := by
    have h := hx.2 2; nlinarith only [h, dist_nonneg (x := x) (y := contact false 2)]
  have hn : ‖x‖ ^ 2 ≤ 1 / 3 := hx.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 hc0 hc1 hc2 <;>
    linarith

private lemma polar_side_witness_bounds
    {rho rc cx cy xm ym : ℝ}
    (hrho_lo : 23 / 40 ≤ rho)
    (hrho_sq_hi : rho ^ 2 ≤ 1 / 3)
    (hrho_5774 : rho ≤ 5774 / 10000)
    (hrc_nn : 0 ≤ rc)
    (hrc_hi : rc ≤ 191 / 40000)
    (hrc_sq : cx ^ 2 + cy ^ 2 = rc ^ 2)
    (hcx_nn : 0 ≤ cx)
    (hcx_hi : cx ≤ 13 / 5520)
    (hcy_abs : 2 * |cy| ≤ 191 / 23000)
    (hunit : xm ^ 2 + ym ^ 2 = 1)
    (hxm_lo : -(1 / (2 * rho ^ 2) - 1) ≤ xm)
    (hxm_hi : xm ≤ 2 * (1 / (2 * rho ^ 2) - 1) ^ 2 - 1)
    (hym_ge : Real.sqrt (1 - (1 / (2 * rho ^ 2) - 1) ^ 2) ≤ ym) :
    20000 * (4 - 12 * ((cx + rho * xm) ^ 2 + (cy + rho * ym) ^ 2)) ≤ 1964 ∧
    20000 * (4 - 12 * ((cx + rho * xm) ^ 2 + (cy - rho * ym) ^ 2)) ≤ 1964 ∧
    (-10210 : ℝ) ≤ 10000 * (2 * Real.sqrt 3 * (cx + rho * xm)) ∧
    10000 * (2 * Real.sqrt 3 * (cx + rho * xm)) ≤ (-9370 : ℝ) ∧
    (9790 : ℝ) ≤ 10000 * (2 * (cy + rho * ym)) ∧
    10000 * (2 * (cy + rho * ym)) ≤ (10250 : ℝ) ∧
    (-10250 : ℝ) ≤ 10000 * (2 * (cy - rho * ym)) ∧
    10000 * (2 * (cy - rho * ym)) ≤ (-9790 : ℝ) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrho_pos : 0 < rho := by linarith
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
  set cStar : ℝ := 1 / (2 * rho ^ 2) - 1
  have hcStar_lo : 1 / 2 ≤ cStar := by
    dsimp [cStar]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2 * rho ^ 2)]
    linarith
  have hcStar_hi : cStar ≤ 271 / 529 := by
    dsimp [cStar]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * rho ^ 2)]
    have hrho2 : (23 / 40 : ℝ) ^ 2 ≤ rho ^ 2 := by nlinarith only [hrho_lo]
    linarith
  -- Radial lower bound `(rho - rc)² ≤ (cx + rho * xm)² + (cy ± rho * ym)²`
  have hrad_plus : (rho - rc) ^ 2 ≤ (cx + rho * xm) ^ 2 + (cy + rho * ym) ^ 2 := by
    have hcs : (cx * xm + cy * ym) ^ 2 ≤ rc ^ 2 := by
      have hid : (cx * xm + cy * ym) ^ 2 + (cx * ym - cy * xm) ^ 2 =
          (cx ^ 2 + cy ^ 2) * (xm ^ 2 + ym ^ 2) := by ring
      rw [hrc_sq, hunit, mul_one] at hid
      nlinarith only [hid, sq_nonneg (cx * ym - cy * xm)]
    have hdot_lo : -rc ≤ cx * xm + cy * ym := by
      by_contra hlt; push Not at hlt; nlinarith only [hcs, hlt, hrc_nn]
    have hexp : (cx + rho * xm) ^ 2 + (cy + rho * ym) ^ 2 =
        (cx ^ 2 + cy ^ 2) + rho ^ 2 * (xm ^ 2 + ym ^ 2) +
          2 * rho * (cx * xm + cy * ym) := by ring
    rw [hexp, hrc_sq, hunit, mul_one]
    nlinarith only [hdot_lo, hrho_pos]
  have hrad_minus : (rho - rc) ^ 2 ≤ (cx + rho * xm) ^ 2 + (cy - rho * ym) ^ 2 := by
    have hcs : (cx * xm - cy * ym) ^ 2 ≤ rc ^ 2 := by
      have hid : (cx * xm - cy * ym) ^ 2 + (cx * ym + cy * xm) ^ 2 =
          (cx ^ 2 + cy ^ 2) * (xm ^ 2 + ym ^ 2) := by ring
      rw [hrc_sq, hunit, mul_one] at hid
      nlinarith only [hid, sq_nonneg (cx * ym + cy * xm)]
    have hdot_lo : -rc ≤ cx * xm - cy * ym := by
      by_contra hlt; push Not at hlt; nlinarith only [hcs, hlt, hrc_nn]
    have hexp : (cx + rho * xm) ^ 2 + (cy - rho * ym) ^ 2 =
        (cx ^ 2 + cy ^ 2) + rho ^ 2 * (xm ^ 2 + ym ^ 2) +
          2 * rho * (cx * xm - cy * ym) := by ring
    rw [hexp, hrc_sq, hunit, mul_one]
    nlinarith only [hdot_lo, hrho_pos]
  have hdiff_ge : (22809 / 40000 : ℝ) ≤ rho - rc := by linarith
  have hdiff_sq : (22809 / 40000 : ℝ) ^ 2 ≤ (rho - rc) ^ 2 := by nlinarith only [hdiff_ge]
  -- `wm 2` bounds
  have hrxm_lo : (-271 / 920 : ℝ) ≤ rho * xm := by
    have h1 : rho - 1 / (2 * rho) ≤ rho * xm := by
      have : -(rho * cStar) ≤ rho * xm := by nlinarith only [hxm_lo, hrho_pos]
      have heq : -(rho * cStar) = rho - 1 / (2 * rho) := by
        dsimp [cStar]; field_simp [hrho_ne]; ring
      linarith
    have hinv : 1 / (2 * rho) ≤ 20 / 23 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * rho)]
      linarith
    linarith
  have hxm_num_hi : xm ≤ -132959 / 279841 := by
    have hcs2 : cStar ^ 2 ≤ (271 / 529 : ℝ) ^ 2 := by nlinarith only [hcStar_lo, hcStar_hi]
    linarith
  have hrxm_hi : rho * xm ≤ -132959 / 486680 := by
    have hxm_neg : xm ≤ 0 := by linarith
    have : rho * xm ≤ (23 / 40 : ℝ) * (-132959 / 279841 : ℝ) := by
      nlinarith only [hrho_lo, hxm_num_hi, hxm_neg]
    linarith
  have hwm2_lo : (-10210 : ℝ) ≤ 10000 * (2 * Real.sqrt 3 * (cx + rho * xm)) := by
    have hstep1 : 2 * Real.sqrt 3 * (-271 / 920 : ℝ) ≤ 2 * Real.sqrt 3 * (cx + rho * xm) := by
      nlinarith only [hs3_pos, hcx_nn, hrxm_lo]
    have hstep2 : (2 * Real.sqrt 3 * (271 / 920 : ℝ)) ≤ 10210 / 10000 := by
      have hsq : (2 * Real.sqrt 3 * (271 / 920 : ℝ)) ^ 2 ≤ (10210 / 10000 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, root_three_sq]; norm_num
      nlinarith only [hsq, hs3_pos]
    linarith
  have hwm2_hi : 10000 * (2 * Real.sqrt 3 * (cx + rho * xm)) ≤ (-9370 : ℝ) := by
    have hsum_hi : cx + rho * xm ≤ 13 / 5520 - 132959 / 486680 := by linarith
    have hstep1 : 2 * Real.sqrt 3 * (cx + rho * xm) ≤
        -(2 * Real.sqrt 3 * (132959 / 486680 - 13 / 5520 : ℝ)) := by
      nlinarith only [hs3_pos, hsum_hi]
    have hstep2 : (9370 / 10000 : ℝ) ≤ 2 * Real.sqrt 3 * (132959 / 486680 - 13 / 5520 : ℝ) := by
      have hsq : (9370 / 10000 : ℝ) ^ 2 ≤
          (2 * Real.sqrt 3 * (132959 / 486680 - 13 / 5520 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, root_three_sq]; norm_num
      nlinarith only [hsq, hs3_pos]
    linarith
  -- `wm 3` bounds
  have hym_num_lo : (4543 / 5290 : ℝ) ≤ ym := by
    have hsq : (4543 / 5290 : ℝ) ^ 2 ≤ 1 - cStar ^ 2 := by
      have hcs2 : cStar ^ 2 ≤ (271 / 529 : ℝ) ^ 2 := by nlinarith only [hcStar_lo, hcStar_hi]
      linarith
    have hrt : (4543 / 5290 : ℝ) ≤ Real.sqrt (1 - cStar ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4543 / 5290)]
      exact Real.sqrt_le_sqrt hsq
    exact le_trans hrt hym_ge
  have hym_num_hi : ym ≤ 8801 / 10000 := by
    have hxm_sq : (132959 / 279841 : ℝ) ^ 2 ≤ xm ^ 2 := by nlinarith only [hxm_num_hi]
    have hym_sq : ym ^ 2 ≤ (8801 / 10000 : ℝ) ^ 2 := by linarith [hunit]
    nlinarith only [hym_sq]
  have hcy_bounds := abs_le.mp (show |cy| ≤ 191 / 46000 by linarith)
  have hry_lo : (23 / 40 : ℝ) * (4543 / 5290 : ℝ) ≤ rho * ym := by
    nlinarith only [hrho_lo, hym_num_lo]
  have hry_hi : rho * ym ≤ (5774 / 10000 : ℝ) * (8801 / 10000 : ℝ) := by
    nlinarith only [hrho_pos, hrho_5774, hym_num_hi]
  refine ⟨by linarith, by linarith, hwm2_lo, hwm2_hi, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma frameCoords_zero_inPolarCapZ
    {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho)
    (hrho : 23 / 40 ≤ rho)
    (W : AcuteThreeWitnesses K c2 c3 rho)
    {θ₀ : ℝ} (hcos : Real.cos θ₀ = W.u2) (hsin : Real.sin θ₀ = W.u3)
    {x : E} (hx : x ∈ K) :
    InPolarCapZ (frameCoords 0 θ₀ x) := by
  refine ⟨frameCoords_zero_inPolarBalls (admissible_subset_inEquilateralHull hK x hx) θ₀, ?_⟩
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrho_sq_hi : rho ^ 2 ≤ 1 / 3 := chebyshev_disk_radius_sq_le_1_over_3 hK hcheb
  have hrho_inv : rho ≤ 1 / Real.sqrt 3 := chebyshev_disk_radius_le_inv_sqrt_three hK hcheb
  have hinv3_le : 1 / Real.sqrt 3 ≤ 5774 / 10000 := by
    rw [div_le_iff₀ hs3_pos]
    have hsq : (1 : ℝ) ^ 2 ≤ ((5774 / 10000 : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, root_three_sq]; norm_num
    nlinarith only [hsq, hs3_pos]
  have hrho_5774 : rho ≤ 5774 / 10000 := le_trans hrho_inv hinv3_le
  set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
  have hrc_nn : 0 ≤ rc := Real.sqrt_nonneg _
  have hrc_sq_raw : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc_hi : rc ≤ 191 / 40000 := by
    have hj := acute_chebyshev_jung_le hK hcheb (by linarith)
    have h2s3 : 1 / (2 * Real.sqrt 3) ≤ 2887 / 10000 := by
      have : 1 / (2 * Real.sqrt 3) = (1 / Real.sqrt 3) / 2 := by ring
      linarith
    have hdr_ge : (11357 / 40000 : ℝ) ≤ Real.sqrt (rho ^ 2 - 1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11357 / 40000)]
      refine Real.sqrt_le_sqrt ?_
      have hrho2 : (23 / 40 : ℝ) ^ 2 ≤ rho ^ 2 := by nlinarith only [hrho]
      linarith
    linarith
  set cx : ℝ := c2 * W.u2 + c3 * W.u3
  set cy : ℝ := -c2 * W.u3 + c3 * W.u2
  have hcx_cy_sq : cx ^ 2 + cy ^ 2 = rc ^ 2 := by
    rw [hrc_sq_raw]
    calc cx ^ 2 + cy ^ 2 = (c2 ^ 2 + c3 ^ 2) * (W.u2 ^ 2 + W.u3 ^ 2) := by dsimp [cx, cy]; ring
      _ = c2 ^ 2 + c3 ^ 2 := by rw [W.hu_unit, mul_one]
  have hnw0 : ‖W.w0‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 W.w0 W.hw0_mem
  rw [norm_sq_eq_four] at hnw0
  have hw0_2 : W.w0 2 = c2 + rho * W.u2 := by linarith [W.hw0_coords.1]
  have hw0_3 : W.w0 3 = c3 + rho * W.u3 := by linarith [W.hw0_coords.2]
  have hw0_p2 : W.w0 2 ^ 2 + W.w0 3 ^ 2 = (cx + rho) ^ 2 + cy ^ 2 := by
    rw [hw0_2, hw0_3]
    dsimp [cx, cy]
    linear_combination (rho ^ 2 - c2 ^ 2 - c3 ^ 2) * W.hu_unit
  have hcx_nn : 0 ≤ cx := W.hcx_nonneg
  have hcx_hi : cx ≤ 13 / 5520 := by
    have h1 : (cx + rho) ^ 2 ≤ 1 / 3 := by
      linarith [hnw0, hw0_p2, sq_nonneg (W.w0 0), sq_nonneg (W.w0 1), sq_nonneg cy]
    nlinarith only [h1, hcx_nn, hrho, sq_nonneg cx]
  have hcy_abs : 2 * |cy| ≤ 191 / 23000 := by
    have h1 := W.hcy_upper
    have h2 : 2 * (23 / 40) * |cy| ≤ 2 * rho * |cy| := by nlinarith only [hrho, abs_nonneg cy]
    change 2 * rho * |cy| ≤ rc at h1
    linarith
  intro m
  fin_cases m
  · -- Witness `m = 0` (`W.w0`)
    refine ⟨frameCoords 0 θ₀ W.w0, ?_, ?_⟩
    · dsimp only [InWitnessBox, polarWitnessBox]
      rw [frameCoords_zero_apply, hcos, hsin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_neg, Int.cast_ofNat]
      have hab : (2 * Real.sqrt 3 * W.w0 0) ^ 2 + 3 * (2 * W.w0 1) ^ 2 =
          12 * (W.w0 0 ^ 2 + W.w0 1 ^ 2) := by
        ring_nf; rw [root_three_sq]; ring
      have hu_dot : W.u2 * W.w0 2 + W.u3 * W.w0 3 = cx + rho := by
        rw [hw0_2, hw0_3]; dsimp [cx]; linear_combination rho * W.hu_unit
      have hv_dot : -W.u3 * W.w0 2 + W.u2 * W.w0 3 = cy := by
        rw [hw0_2, hw0_3]; dsimp [cy]; ring
      rw [hab, hu_dot, hv_dot]
      have hr1 : 20000 * (12 * (W.w0 0 ^ 2 + W.w0 1 ^ 2)) ≤ 650 := by
        have hcxr : (23 / 40 : ℝ) ^ 2 ≤ (cx + rho) ^ 2 := by
          nlinarith only [hcx_nn, hrho, sq_nonneg cx]
        linarith [hnw0, hw0_p2, hcxr, sq_nonneg cy]
      have hcLo : (19910 : ℝ) ≤ 10000 * (2 * Real.sqrt 3 * (cx + rho)) := by
        have h1 : (19910 / 10000 : ℝ) ≤ 2 * Real.sqrt 3 * (23 / 40) := by
          have hsq : (19910 / 10000 : ℝ) ^ 2 ≤ (2 * Real.sqrt 3 * (23 / 40 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, root_three_sq]; norm_num
          nlinarith only [hsq, hs3_pos]
        nlinarith only [h1, hs3_pos, hcx_nn, hrho]
      have hcHi : 10000 * (2 * Real.sqrt 3 * (cx + rho)) ≤ 20000 := by
        have hsq : (2 * Real.sqrt 3 * (cx + rho)) ^ 2 ≤ 4 := by
          have : (2 * Real.sqrt 3 * (cx + rho)) ^ 2 = 12 * (cx + rho) ^ 2 := by
            ring_nf; rw [root_three_sq]; ring
          rw [this]
          linarith [hnw0, hw0_p2, sq_nonneg (W.w0 0), sq_nonneg (W.w0 1), sq_nonneg cy]
        nlinarith only [hsq, hs3_pos, hcx_nn, hrho]
      have hd_abs := abs_le.mp (show |2 * cy| ≤ 84 / 10000 by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      exact ⟨hr1, hcLo, hcHi, by linarith, by linarith⟩
    · rw [frameCoords_zero_quad_diff]
      have hd : dist x W.w0 ≤ 1 := hK.2.2.2.2 x hx W.w0 W.hw0_mem
      nlinarith only [hd, dist_nonneg (x := x) (y := W.w0)]
  · -- Witness `m = 1` (`W.w1`)
    refine ⟨frameCoords 0 θ₀ W.w1, ?_, ?_⟩
    · obtain ⟨h1964, _, hcLo, hcHi, hdLo, hdHi, _, _⟩ :=
        polar_side_witness_bounds hrho hrho_sq_hi hrho_5774 hrc_nn hrc_hi hcx_cy_sq
          hcx_nn hcx_hi hcy_abs W.hv1_unit W.hx1_lo W.hx1_hi W.hy1_ge
      have hnw1 : ‖W.w1‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 W.w1 W.hw1_mem
      rw [norm_sq_eq_four] at hnw1
      have hw1_2 : W.w1 2 = c2 + rho * (W.x1 * W.u2 - W.y1 * W.u3) := by
        linarith [W.hw1_coords.1]
      have hw1_3 : W.w1 3 = c3 + rho * (W.x1 * W.u3 + W.y1 * W.u2) := by
        linarith [W.hw1_coords.2]
      have hu_dot : W.u2 * W.w1 2 + W.u3 * W.w1 3 = cx + rho * W.x1 := by
        rw [hw1_2, hw1_3]; dsimp [cx]; linear_combination rho * W.x1 * W.hu_unit
      have hv_dot : -W.u3 * W.w1 2 + W.u2 * W.w1 3 = cy + rho * W.y1 := by
        rw [hw1_2, hw1_3]; dsimp [cy]; linear_combination rho * W.y1 * W.hu_unit
      have hw1_p2 : W.w1 2 ^ 2 + W.w1 3 ^ 2 = (cx + rho * W.x1) ^ 2 + (cy + rho * W.y1) ^ 2 := by
        have hid : (W.u2 ^ 2 + W.u3 ^ 2) * (W.w1 2 ^ 2 + W.w1 3 ^ 2) =
            (W.u2 * W.w1 2 + W.u3 * W.w1 3) ^ 2 + (-W.u3 * W.w1 2 + W.u2 * W.w1 3) ^ 2 := by ring
        rw [W.hu_unit, one_mul, hu_dot, hv_dot] at hid
        exact hid
      dsimp only [InWitnessBox, polarWitnessBox]
      rw [frameCoords_zero_apply, hcos, hsin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_neg, Int.cast_ofNat]
      have hab : (2 * Real.sqrt 3 * W.w1 0) ^ 2 + 3 * (2 * W.w1 1) ^ 2 =
          12 * (W.w1 0 ^ 2 + W.w1 1 ^ 2) := by
        ring_nf; rw [root_three_sq]; ring
      rw [hab, hu_dot, hv_dot]
      refine ⟨by linarith [hnw1, hw1_p2, h1964], hcLo, hcHi, hdLo, hdHi⟩
    · rw [frameCoords_zero_quad_diff]
      have hd : dist x W.w1 ≤ 1 := hK.2.2.2.2 x hx W.w1 W.hw1_mem
      nlinarith only [hd, dist_nonneg (x := x) (y := W.w1)]
  · -- Witness `m = 2` (`W.w2`)
    refine ⟨frameCoords 0 θ₀ W.w2, ?_, ?_⟩
    · obtain ⟨_, h1964, hcLo, hcHi, _, _, hdLo, hdHi⟩ :=
        polar_side_witness_bounds hrho hrho_sq_hi hrho_5774 hrc_nn hrc_hi hcx_cy_sq
          hcx_nn hcx_hi hcy_abs
          (show W.x2 ^ 2 + (-W.y2) ^ 2 = 1 by rw [neg_sq]; exact W.hv2_unit)
          W.hx2_lo W.hx2_hi (by linarith [W.hy2_le])
      have hnw2 : ‖W.w2‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 W.w2 W.hw2_mem
      rw [norm_sq_eq_four] at hnw2
      have hw2_2 : W.w2 2 = c2 + rho * (W.x2 * W.u2 - W.y2 * W.u3) := by
        linarith [W.hw2_coords.1]
      have hw2_3 : W.w2 3 = c3 + rho * (W.x2 * W.u3 + W.y2 * W.u2) := by
        linarith [W.hw2_coords.2]
      have hu_dot : W.u2 * W.w2 2 + W.u3 * W.w2 3 = cx + rho * W.x2 := by
        rw [hw2_2, hw2_3]; dsimp [cx]; linear_combination rho * W.x2 * W.hu_unit
      have hv_dot : -W.u3 * W.w2 2 + W.u2 * W.w2 3 = cy - rho * (-W.y2) := by
        rw [hw2_2, hw2_3]; dsimp [cy]; linear_combination rho * W.y2 * W.hu_unit
      have hw2_p2 : W.w2 2 ^ 2 + W.w2 3 ^ 2 =
          (cx + rho * W.x2) ^ 2 + (cy - rho * (-W.y2)) ^ 2 := by
        have hid : (W.u2 ^ 2 + W.u3 ^ 2) * (W.w2 2 ^ 2 + W.w2 3 ^ 2) =
            (W.u2 * W.w2 2 + W.u3 * W.w2 3) ^ 2 + (-W.u3 * W.w2 2 + W.u2 * W.w2 3) ^ 2 := by ring
        rw [W.hu_unit, one_mul, hu_dot, hv_dot] at hid
        exact hid
      dsimp only [InWitnessBox, polarWitnessBox]
      rw [frameCoords_zero_apply, hcos, hsin]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_neg, Int.cast_ofNat]
      have hab : (2 * Real.sqrt 3 * W.w2 0) ^ 2 + 3 * (2 * W.w2 1) ^ 2 =
          12 * (W.w2 0 ^ 2 + W.w2 1 ^ 2) := by
        ring_nf; rw [root_three_sq]; ring
      rw [hab, hu_dot, hv_dot]
      refine ⟨by linarith [hnw2, hw2_p2, h1964], hcLo, hcHi, hdLo, hdHi⟩
    · rw [frameCoords_zero_quad_diff]
      have hd : dist x W.w2 ≤ 1 := hK.2.2.2.2 x hx W.w2 W.hw2_mem
      nlinarith only [hd, dist_nonneg (x := x) (y := W.w2)]

/-- **Three-Contact Adaptive-Frame Splitting on the Polar Acute Cap (`ρ ≥ 23 / 40 = 0.575`)**:
For every admissible body `K ⊆ H₃(1/3)` (`Admissible K`) whose Plane-2 Chebyshev radius satisfies
`23 / 40 ≤ ρ`, `ThreeContactAdaptiveFrames.Statement` holds for `K`: aligning `θ₀` with the
primary Chebyshev boundary witness direction forces at least one of `(0, θ₀), (1, θ₀), (2, θ₀)`
to split `K` (`FrameSplits K k θ₀`). -/
theorem exists_frameSplits_of_chebyshev_radius_ge_23_40 {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho)
    (hrho : 23 / 40 ≤ rho) :
    ∃ k θ, FrameSplits K k θ := by
  obtain ⟨W⟩ := chebyshev_disk_nonempty_acute_three_witnesses hK hcheb (by linarith)
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle_of_unit W.hu_unit
  by_contra hno
  have hall_not : ∀ k : Fin 3, ¬ FrameSplits K k θ₀ := fun k hk => hno ⟨k, θ₀, hk⟩
  have hex_chord : ∀ k : Fin 3,
      ∃ j : Fin 5, ∃ p ∈ K, ∃ q ∈ K, p ∈ cell k θ₀ j ∧ q ∈ cell k θ₀ j ∧ dist p q = 1 :=
    fun k => (not_frameSplits_iff_exists_unit_chord hK k θ₀).mp (hall_not k)
  choose j p hpK q hqK hpC hqC hdist using hex_chord
  refine no_three_polar_unit_chords j
    (fun k => frameCoords 0 θ₀ (p k))
    (fun k => frameCoords 0 θ₀ (q k))
    (fun k => frameCoords_zero_inPolarCapZ hK hcheb hrho W hcos hsin (hpK k))
    (fun k => frameCoords_zero_inPolarCapZ hK hcheb hrho W hcos hsin (hqK k))
    (fun k => by
      rw [← frameCoords_eq_rotAB_zero]
      exact mem_cell_imp_inPolarCell (hpC k))
    (fun k => by
      rw [← frameCoords_eq_rotAB_zero]
      exact mem_cell_imp_inPolarCell (hqC k))
    (fun k => by
      rw [frameCoords_zero_distSqG, hdist k]; norm_num)
    (fun k1 k2 => by
      have h1 := hK.2.2.2.2 (p k1) (hpK k1) (p k2) (hpK k2)
      have h2 := hK.2.2.2.2 (p k1) (hpK k1) (q k2) (hqK k2)
      have h3 := hK.2.2.2.2 (q k1) (hqK k1) (p k2) (hpK k2)
      have h4 := hK.2.2.2.2 (q k1) (hqK k1) (q k2) (hqK k2)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [frameCoords_zero_distSqG]
      · nlinarith [dist_nonneg (x := p k1) (y := p k2)]
      · nlinarith [dist_nonneg (x := p k1) (y := q k2)]
      · nlinarith [dist_nonneg (x := q k1) (y := p k2)]
      · nlinarith [dist_nonneg (x := q k1) (y := q k2)])

/-- Five-part strict-sub-unit cover corollary on the polar acute cap `ρ ≥ 23 / 40`. -/
theorem polar_cap_chebyshev_23_40_five_cover {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho)
    (hrho : 23 / 40 ≤ rho) :
    ∃ (parts : Fin 5 → Set E) (d : ℝ),
      d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d := by
  obtain ⟨k, θ, hsplit⟩ := exists_frameSplits_of_chebyshev_radius_ge_23_40 hK hcheb hrho
  obtain ⟨colour, d, hd_lt, hcol⟩ := exists_five_colouring_of_frameSplits hsplit
  refine ⟨fun i => {x ∈ K | colour x = i}, d, hd_lt, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨colour x, hx, rfl⟩
  · intro i x ⟨hxK, hxi⟩ y ⟨hyK, hyi⟩
    exact hcol x hxK y hyK (hxi.trans hyi.symm)

end

end TruthMines.BorsukLowDimension.PolarCapAdaptiveSplit
