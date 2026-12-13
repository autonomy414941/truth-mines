import TruthMines.BorsukLowDimension.PlaneTwoRotationallyInvariantCertificate
import TruthMines.BorsukLowDimension.SimplePolytopeCert
import TruthMines.BorsukLowDimension.ThreeContactCellBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Adaptive-Frame Splitting of Plane-2 `SO(2)`-Invariant Admissible Bodies on `H₃(1/3)`

Inside the near-centered core `(c_V = (0, 0), ρ_V ≤ 1/2)` left open by the four-step
Plane-2 Chebyshev-Jung staircase (`ChebyshevJungStaircase`, which covers centered
cylinders up to `r₀ = 89/200 = 0.445`), this module proves that
`ThreeContactAdaptiveFrames.Statement` holds unconditionally — and in fact at *every*
second-plane angle `θ ∈ ℝ` simultaneously — for every admissible body `K ⊆ H₃(1/3)`
that is `SO(2)`-invariant in the second coordinate plane (with completely arbitrary,
asymmetric first-plane cross-sections):

1. **Anti-parallel unit-chord law**: For any Plane-2 `SO(2)`-invariant admissible body `K`
   and any `p, q ∈ K`, rotating `q` in the second plane anti-parallel to `(p₂, p₃)` gives
   `(z₀ - w₀)² + 3 (z₁ - w₁)² + 3 (R_p + R_q)² ≤ 12` (`R_x = 2 √(x₂² + x₃²) ≤ 1`).
   Consequently, every unit chord `dist p q = 1` in `K` achieves exact anti-parallel
   alignment (`R_q z₂ + R_p w₂ = 0`, `R_q z₃ + R_p w₃ = 0`) along a common unit direction
   `(u₂, u₃)` in the second plane.
2. **Elimination of Cells `2, 3, 4` at `θ = 0`**:
   - Cells `2` and `3` are excluded algebraically (`3 · 12 = 36 ≤ 12 · (1/4) + 4 · 4 = 19`)
     with zero certificates because `z₃, w₃ ≥ 0` and `R_q z₃ + R_p w₃ = 0` force `z₃ = 0`
     and `0 ≤ z₂ ≤ z₀ ≤ 3/10`, `|z₁| ≤ 9/40` on one endpoint.
   - Cell `4` is excluded by the 2-box 3D bipartite Weierstrass certificate
     `c4Pos_cover_checked` (`max_d2 = 0.968879 ≤ 0.998 < 1`).
3. **Pigeonhole + `D₃` reduction of `{0, 1}³` and linear-functional separation**:
   Among `j₀, j₁, j₂ ∈ {0, 1}`, two adjacent contacts share chirality; `C₃` rotation and
   first-plane `x₁`-reflection (`(k = 1, Cell 1) ↦ (k = 2, Cell 0)`) reduce all `8` triples
   to the single pair `(k = 0, Cell 0) ∧ (k = 2, Cell 0)`. The 3D bipartite Weierstrass
   certificates `s1Pos_cover_checked`, `s2pPos_cover_checked`, `s2pNeg_cover_checked`,
   `s2qPos_cover_checked`, and `s2qNeg_cover_checked` prove that every blocking unit chord
   `(p, q)` of `(k, Cell 0)` ordered by `a_q ≤ a_p` satisfies
   `-a_p + 7 b_p + 11 R_p > 53 / 4` and `-4 a_q + 2 b_q + 11 R_q > 263 / 20`, forcing
   `(a(p₂) - a(q₀))² + 3 (b(p₂) - b(q₀))² + 3 (R_{p₂} + R_{q₀})² > 52272 / 4325 > 12`.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit

open Set
open DoubleTriangleSectors (contact)
open SimplePolytopeCert
open ThreeContactAdaptiveFrames
open ThreeContactCellBounds (InEquilateralHull admissible_subset_inEquilateralHull
  cell_firstPlane_dist_sq_le)
open TruthMines.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

private abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev R3 := Fin 3 → ℝ

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ## Soundness of the 3D Bipartite Simple-Polytope Checker (`checkBipartite3Z`) -/

def dotR3 (a b : R3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def distSq3 (x y : R3) : ℝ :=
  ((x 0 - y 0) ^ 2 + 3 * (x 1 - y 1) ^ 2 + 3 * (x 2 - y 2) ^ 2) / 12

def Halfspace3Z.normalR3 (h : Halfspace3Z) : R3 :=
  ![(h.a0 : ℝ), (h.a1 : ℝ), (h.a2 : ℝ)]

def Halfspace3Z.holds3 (h : Halfspace3Z) (z : R3) : Prop :=
  dotR3 h.normalR3 z ≤ (h.d : ℝ)

def Halfspace3Z.to4 (h : Halfspace3Z) : HalfspaceZ :=
  ⟨h.a0, h.a1, h.a2, 0, h.d⟩

def Vertex3Z.to4 (v : Vertex3Z) : VertexZ :=
  ⟨v.x0, v.x1, v.x2, 0, v.q⟩

def Vertex3Z.toR3 (v : Vertex3Z) : R3 :=
  ![(v.x0 : ℝ) / (v.q : ℝ), (v.x1 : ℝ) / (v.q : ℝ), (v.x2 : ℝ) / (v.q : ℝ)]

private def bipMetric : MetricBoundZ :=
  ⟨1, 3, 3, 0, 12, 998, 1000⟩

private lemma dotR3_eq_dotR_to4 (h : Halfspace3Z) (v : Vertex3Z) :
    dotR3 h.normalR3 v.toR3 = dotR h.to4.normalR v.to4.toR4 := by
  simp [dotR3, dotR, Halfspace3Z.normalR3, Vertex3Z.toR3, Halfspace3Z.to4, Vertex3Z.to4,
    HalfspaceZ.normalR, VertexZ.toR4]

private lemma evalHS3_eq_zero_imp (h : Halfspace3Z) (v : Vertex3Z) (hq : v.q > 0)
    (heq : evalHS3IsZero h v = true) : dotR3 h.normalR3 v.toR3 = (h.d : ℝ) := by
  have heq4 : evalHSIsZero h.to4 v.to4 = true := by
    simpa [evalHS3IsZero, evalHSIsZero, evalHS3Pos, evalHSPos, evalHS3Neg, evalHSNeg,
      Halfspace3Z.to4, Vertex3Z.to4, mulIntPos, mulIntNeg] using heq
  rw [dotR3_eq_dotR_to4]
  exact evalHS_eq_zero_imp h.to4 v.to4 hq heq4

private lemma evalHS3_lt_zero_imp (h : Halfspace3Z) (v : Vertex3Z) (hq : v.q > 0)
    (hlt : evalHS3IsNeg h v = true) : dotR3 h.normalR3 v.toR3 < (h.d : ℝ) := by
  have hlt4 : evalHSIsNeg h.to4 v.to4 = true := by
    simpa [evalHS3IsNeg, evalHSIsNeg, evalHS3Pos, evalHSPos, evalHS3Neg, evalHSNeg,
      Halfspace3Z.to4, Vertex3Z.to4, mulIntPos, mulIntNeg] using hlt
  rw [dotR3_eq_dotR_to4]
  exact evalHS_lt_zero_imp h.to4 v.to4 hq hlt4

private lemma pairDist3OkZ_sound (u w : Vertex3Z) (hu : u.q > 0) (hw : w.q > 0)
    (hok : pairDist3OkZ u w = true) :
    distSq3 u.toR3 w.toR3 ≤ 998 / 1000 := by
  have hok4 : pairDistOkZ bipMetric u.to4 w.to4 = true := by
    simpa [pairDist3OkZ, pairDistOkZ, bipMetric, Vertex3Z.to4, natAbsCrossDiff] using hok
  have hs := pairDistOkZ_sound bipMetric (by decide) (by decide) u.to4 w.to4 hu hw hok4
  have heq : distSqG bipMetric.gR4 u.to4.toR4 w.to4.toR4 = distSq3 u.toR3 w.toR3 := by
    simp [distSqG, distSq3, MetricBoundZ.gR4, bipMetric, Vertex3Z.to4, VertexZ.toR4,
      Vertex3Z.toR3]
    ring
  rw [heq] at hs
  simpa [MetricBoundZ.D2, bipMetric] using hs

private lemma nat_beq_zero_false_iff (n : Nat) : n.beq 0 = false ↔ n ≠ 0 := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro hne
    cases h : n.beq 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne

theorem simple_polytope3_linear_le
    {verts : List R3} (hne : verts ≠ [])
    {P : R3 → Prop}
    (hsimple : ∀ v ∈ verts,
      ∃ (a : Fin 3 → R3) (d : Fin 3 → ℝ) (w : Fin 3 → R3),
        (∀ r, ∀ z, P z → dotR3 (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR3 (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR3 (a r) (w s) = d r) ∧
        (∀ r, dotR3 (a r) (w r) < d r))
    (c : R3) {z : R3} (hz : P z) :
    ∃ v ∈ verts, dotR3 c z ≤ dotR3 c v := by
  classical
  have hne_fs : verts.toFinset.Nonempty := by
    cases verts with
    | nil => exact (hne rfl).elim
    | cons v vs => exact ⟨v, by simp⟩
  obtain ⟨v, hv_fs, hv_max⟩ :=
    Finset.exists_max_image verts.toFinset (fun u => dotR3 c u) hne_fs
  have hv : v ∈ verts := List.mem_toFinset.mp hv_fs
  obtain ⟨a, d, w, hP_le, hw_mem, hav, haw_eq, haw_lt⟩ := hsimple v hv
  let δ : Fin 3 → ℝ := fun r => d r - dotR3 (a r) (w r)
  have hδ_pos : ∀ r, 0 < δ r := fun r => sub_pos.mpr (haw_lt r)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r j => a r j
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j s => (v j - w s j) / δ s
  have hAB : A * B = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, A, B, Matrix.one_apply]
    have hsum : (∑ j : Fin 3, a r j * ((v j - w s j) / δ s)) =
        (dotR3 (a r) v - dotR3 (a r) (w s)) / δ s := by
      simp only [dotR3, Fin.sum_univ_three]
      ring
    rw [hsum, hav r]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, δ]
      exact div_self (ne_of_gt (hδ_pos r))
    · simp only [hrs, ↓reduceIte]
      rw [haw_eq r s hrs, sub_self, zero_div]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  let α : Fin 3 → ℝ := fun s => (d s - dotR3 (a s) z) / δ s
  have hα_nonneg : ∀ s, 0 ≤ α s := fun s =>
    div_nonneg (sub_nonneg.mpr (hP_le s z hz)) (le_of_lt (hδ_pos s))
  have hcoord : ∀ j : Fin 3, z j - v j = ∑ s : Fin 3, α s * (w s j - v j) := by
    intro j
    have hid : ((B * A).mulVec (fun k => z k - v k)) j = z j - v j := by
      rw [hBA, Matrix.one_mulVec]
    have h2 : ((B * A).mulVec (fun k => z k - v k)) j =
        ∑ s : Fin 3, B j s * (∑ k : Fin 3, A s k * (z k - v k)) := by
      rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [← hid, h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : (∑ k : Fin 3, A s k * (z k - v k)) = dotR3 (a s) z - d s := by
      simp only [A, Matrix.of_apply, dotR3, Fin.sum_univ_three, ← hav s]
      ring
    rw [hinner]
    simp only [B, Matrix.of_apply, α]
    ring
  have hdot : dotR3 c z - dotR3 c v = ∑ s : Fin 3, α s * (dotR3 c (w s) - dotR3 c v) := by
    have hsub : dotR3 c z - dotR3 c v = ∑ j : Fin 3, c j * (z j - v j) := by
      simp only [dotR3, Fin.sum_univ_three]; ring
    rw [hsub]
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [dotR3, Fin.sum_univ_three]
    ring
  have hle : dotR3 c z - dotR3 c v ≤ 0 := by
    rw [hdot]
    refine Finset.sum_nonpos fun s _ => ?_
    have hws_le : dotR3 c (w s) ≤ dotR3 c v :=
      hv_max (w s) (List.mem_toFinset.mpr (hw_mem s))
    exact mul_nonpos_of_nonneg_of_nonpos (hα_nonneg s) (sub_nonpos.mpr hws_le)
  exact ⟨v, hv, sub_nonpos.mp hle⟩

private lemma simple_shape3_of_certs {ft : BTree Halfspace3Z} {ct : BTree VertexCert3Z}
    (hall : ct.all (checkVertexCert3Z ft (ct.map (fun vc => vc.v))) = true) :
    let vt := ct.map (fun vc => vc.v)
    let verts : List R3 := vt.toList.map Vertex3Z.toR3
    ∀ v ∈ verts,
      ∃ (a : Fin 3 → R3) (d : Fin 3 → ℝ) (w : Fin 3 → R3),
        (∀ r, ∀ z, (∀ h ∈ ft.toList, h.holds3 z) → dotR3 (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR3 (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR3 (a r) (w s) = d r) ∧
        (∀ r, dotR3 (a r) (w r) < d r) := by
  dsimp only
  let vt := ct.map (fun vc => vc.v)
  have hvc_all := BTree.all_sound hall
  intro v hv
  change v ∈ (vt.toList).map Vertex3Z.toR3 at hv
  simp only [vt, BTree.toList_map, List.map_map, List.mem_map, Function.comp_apply] at hv
  obtain ⟨vc, hvc_mem, rfl⟩ := hv
  have hvc : checkVertexCert3Z ft vt vc = true := hvc_all vc hvc_mem
  unfold checkVertexCert3Z at hvc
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
    cases hn0 : vt.get? vc.n0 with
    | none => simp [hf0, hf1, hf2, hn0] at hvc
    | some w0 =>
    cases hn1 : vt.get? vc.n1 with
    | none => simp [hf0, hf1, hf2, hn0, hn1] at hvc
    | some w1 =>
    cases hn2 : vt.get? vc.n2 with
    | none => simp [hf0, hf1, hf2, hn0, hn1, hn2] at hvc
    | some w2 =>
    rw [hf0, hf1, hf2, hn0, hn1, hn2] at hvc
    dsimp only at hvc
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_false_iff] at hvc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0q, hw1q⟩, hw2q⟩, he0v⟩, he1v⟩, he2v⟩,
      h00⟩, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := hvc
    have hw0p : w0.q > 0 := Nat.pos_of_ne_zero hw0q
    have hw1p : w1.q > 0 := Nat.pos_of_ne_zero hw1q
    have hw2p : w2.q > 0 := Nat.pos_of_ne_zero hw2q
    let hs : Fin 3 → Halfspace3Z := ![h0, h1, h2]
    let ws : Fin 3 → Vertex3Z := ![w0, w1, w2]
    refine ⟨fun r => (hs r).normalR3, fun r => ((hs r).d : ℝ), fun s => (ws s).toR3,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r z hz
      fin_cases r
      · exact hz h0 (BTree.mem_toList_of_get? hf0)
      · exact hz h1 (BTree.mem_toList_of_get? hf1)
      · exact hz h2 (BTree.mem_toList_of_get? hf2)
    · intro s
      fin_cases s
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn0)
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn1)
      · exact List.mem_map_of_mem (BTree.mem_toList_of_get? hn2)
    · intro r
      fin_cases r
      · exact evalHS3_eq_zero_imp h0 vc.v hvq he0v
      · exact evalHS3_eq_zero_imp h1 vc.v hvq he1v
      · exact evalHS3_eq_zero_imp h2 vc.v hvq he2v
    · intro r s hrs
      fin_cases r <;> fin_cases s <;> simp at hrs ⊢
      · exact evalHS3_eq_zero_imp h0 w1 hw1p h01
      · exact evalHS3_eq_zero_imp h0 w2 hw2p h02
      · exact evalHS3_eq_zero_imp h1 w0 hw0p h10
      · exact evalHS3_eq_zero_imp h1 w2 hw2p h12
      · exact evalHS3_eq_zero_imp h2 w0 hw0p h20
      · exact evalHS3_eq_zero_imp h2 w1 hw1p h21
    · intro r
      fin_cases r
      · exact evalHS3_lt_zero_imp h0 w0 hw0p h00
      · exact evalHS3_lt_zero_imp h1 w1 hw1p h11
      · exact evalHS3_lt_zero_imp h2 w2 hw2p h22

private lemma checkPairs3With_sound {u : Vertex3Z} {ws : List Vertex3Z}
    (h : checkPairs3With u ws = true) :
    ∀ w ∈ ws, pairDist3OkZ u w = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons a tl ih =>
      simp only [checkPairs3With, Bool.and_eq_true] at h
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => subst heq; exact h.1
      | inr hmem => exact ih h.2 w hmem

private lemma checkAllPosQ3_sound {ws : List Vertex3Z}
    (h : checkAllPosQ3 ws = true) : ∀ w ∈ ws, w.q > 0 := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons a tl ih =>
      simp only [checkAllPosQ3, Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_false_iff] at h
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => subst heq; exact Nat.pos_of_ne_zero h.1
      | inr hmem => exact ih h.2 w hmem

private lemma checkCrossPairs3_sound {us ws : List Vertex3Z}
    (hwq : ∀ w ∈ ws, w.q > 0)
    (h : checkCrossPairs3 us ws = true) :
    ∀ u ∈ us, ∀ w ∈ ws, distSq3 u.toR3 w.toR3 ≤ 998 / 1000 := by
  induction us with
  | nil => intro u hu; cases hu
  | cons a tl ih =>
      simp only [checkCrossPairs3, Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_false_iff] at h
      have haq : a.q > 0 := Nat.pos_of_ne_zero h.1.1
      have hpw := checkPairs3With_sound h.1.2
      intro u hu w hw
      cases List.mem_cons.mp hu with
      | inl heq =>
          subst heq
          exact pairDist3OkZ_sound u w haq (hwq w hw) (hpw w hw)
      | inr hmem => exact ih h.2 u hmem w hw

theorem checkBipartite3Z_sound
    {fPos : BTree Halfspace3Z} {cPos : BTree VertexCert3Z}
    {fNeg : BTree Halfspace3Z} {cNeg : BTree VertexCert3Z}
    (hcheck : checkBipartite3Z fPos cPos fNeg cNeg = true)
    {x y : R3}
    (hx : ∀ h ∈ fPos.toList, h.holds3 x)
    (hy : ∀ h ∈ fNeg.toList, h.holds3 y) :
    distSq3 x y ≤ 998 / 1000 := by
  unfold checkBipartite3Z at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hneP, hneN⟩, hallP⟩, hallN⟩, hqN⟩, hcross⟩ := hcheck
  let vtP := cPos.map (fun vc => vc.v)
  let vtN := cNeg.map (fun vc => vc.v)
  let vertsP : List R3 := vtP.toList.map Vertex3Z.toR3
  let vertsN : List R3 := vtN.toList.map Vertex3Z.toR3
  have hne_vP : vertsP ≠ [] := by
    have h1 := BTree.toList_ne_nil_of_isNonempty hneP
    simp [vertsP, vtP, BTree.toList_map, h1]
  have hne_vN : vertsN ≠ [] := by
    have h1 := BTree.toList_ne_nil_of_isNonempty hneN
    simp [vertsN, vtN, BTree.toList_map, h1]
  have hsimpP := simple_shape3_of_certs hallP
  have hsimpN := simple_shape3_of_certs hallN
  let g3 : R3 := ![(1 : ℝ) / 12, 3 / 12, 3 / 12]
  let c : R3 := fun j => g3 j * (x j - y j)
  let nc : R3 := fun j => -(c j)
  obtain ⟨u, hu, hxu⟩ := simple_polytope3_linear_le hne_vP hsimpP c hx
  obtain ⟨w, hw, hyw⟩ := simple_polytope3_linear_le hne_vN hsimpN nc hy
  have hpair : distSq3 u w ≤ 998 / 1000 := by
    have hcross_s := checkCrossPairs3_sound (checkAllPosQ3_sound hqN) hcross
    simp only [vertsP, vertsN, List.mem_map] at hu hw
    obtain ⟨uz, huz, rfl⟩ := hu
    obtain ⟨wz, hwz, rfl⟩ := hw
    exact hcross_s uz huz wz hwz
  have hxy_le : distSq3 x y ≤
      ((x 0 - y 0) * (u 0 - w 0) + 3 * (x 1 - y 1) * (u 1 - w 1) +
        3 * (x 2 - y 2) * (u 2 - w 2)) / 12 := by
    have hnc_eq : ∀ p : R3, dotR3 nc p = -dotR3 c p := fun p => by
      simp only [dotR3, nc]; ring
    rw [hnc_eq, hnc_eq] at hyw
    have h1 : dotR3 c x - dotR3 c y ≤ dotR3 c u - dotR3 c w := by linarith
    have hl : distSq3 x y = dotR3 c x - dotR3 c y := by
      simp [distSq3, dotR3, c, g3]
      ring
    have hr : ((x 0 - y 0) * (u 0 - w 0) + 3 * (x 1 - y 1) * (u 1 - w 1) +
        3 * (x 2 - y 2) * (u 2 - w 2)) / 12 = dotR3 c u - dotR3 c w := by
      simp [dotR3, c, g3]
      ring
    linarith
  have hcs : (((x 0 - y 0) * (u 0 - w 0) + 3 * (x 1 - y 1) * (u 1 - w 1) +
      3 * (x 2 - y 2) * (u 2 - w 2)) / 12) ^ 2 ≤ distSq3 x y * distSq3 u w := by
    unfold distSq3
    nlinarith [sq_nonneg ((x 0 - y 0) * (u 1 - w 1) - (x 1 - y 1) * (u 0 - w 0)),
      sq_nonneg ((x 0 - y 0) * (u 2 - w 2) - (x 2 - y 2) * (u 0 - w 0)),
      sq_nonneg ((x 1 - y 1) * (u 2 - w 2) - (x 2 - y 2) * (u 1 - w 1))]
  have hnn : 0 ≤ distSq3 x y := by unfold distSq3; positivity
  by_cases hzero : distSq3 x y = 0
  · linarith
  · have hpos : 0 < distSq3 x y := lt_of_le_of_ne hnn (Ne.symm hzero)
    have hsq : distSq3 x y ^ 2 ≤ distSq3 x y * (998 / 1000) := by
      calc distSq3 x y ^ 2
          ≤ (((x 0 - y 0) * (u 0 - w 0) + 3 * (x 1 - y 1) * (u 1 - w 1) +
              3 * (x 2 - y 2) * (u 2 - w 2)) / 12) ^ 2 :=
            pow_le_pow_left₀ hnn hxy_le 2
        _ ≤ distSq3 x y * distSq3 u w := hcs
        _ ≤ distSq3 x y * (998 / 1000) := mul_le_mul_of_nonneg_left hpair hnn
    nlinarith

/-! ## Weierstrass Quarter-Circle Cut & Cover Soundness -/

def InBalls3 (z : R3) : Prop :=
  z 0 ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 ≤ 4 ∧
  (z 0 - 2) ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 ≤ 12 ∧
  (z 0 + 1) ^ 2 + 3 * (z 1 - 1) ^ 2 + 3 * z 2 ^ 2 ≤ 12 ∧
  (z 0 + 1) ^ 2 + 3 * (z 1 + 1) ^ 2 + 3 * z 2 ^ 2 ≤ 12

def weierstrassU2 (isPosSgn : Bool) (t : ℝ) : ℝ :=
  (if isPosSgn then (1 : ℝ) else -1) * (1 - t ^ 2) / (1 + t ^ 2)

def weierstrassU3 (t : ℝ) : ℝ :=
  (2 * t) / (1 + t ^ 2)

def InWeierstrassCell3 (cellIdx : Fin 5) (isPosSgn : Bool) (t : ℝ) (z : R3) : Prop :=
  ∀ other : Fin 5,
    let (ca0, cb0, cc0, cd0, k0) := scoreRow10 cellIdx
    let (ca, cb, cc, cd, kj) := scoreRow10 other
    ((ca - ca0 : Int) : ℝ) * z 0 + ((cb - cb0 : Int) : ℝ) * z 1 +
      (((cc - cc0 : Int) : ℝ) * Real.sqrt 3 * weierstrassU2 isPosSgn t +
        ((cd - cd0 : Int) : ℝ) * weierstrassU3 t) * z 2 ≤ ((k0 - kj : Int) : ℝ)

def SuiteExtraPos (suite : Fin 6) (z : R3) : Prop :=
  match suite.val with
  | 1 => -5 * z 0 ≤ 4
  | 2 => -4 * z 0 + 28 * z 1 + 44 * z 2 ≤ 53
  | 3 => -4 * z 0 + 28 * z 1 + 44 * z 2 ≤ 53
  | _ => True

def SuiteExtraNeg (suite : Fin 6) (z : R3) : Prop :=
  match suite.val with
  | 1 => -5 * z 0 ≤ 4
  | 2 => 5 * z 0 ≤ -4
  | 3 => 5 * z 0 ≤ -4
  | 4 => 5 * z 0 ≤ -4 ∧ -80 * z 0 + 40 * z 1 - 220 * z 2 ≤ 263
  | 5 => 5 * z 0 ≤ -4 ∧ -80 * z 0 + 40 * z 1 - 220 * z 2 ≤ 263
  | _ => True

private lemma sqrt_three_bounds :
    (34641 : ℝ) / 20000 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (34642 : ℝ) / 20000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 34641 / 20000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 34642 / 20000)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma relaxHS3_holds {h : Halfspace3Z} {z : R3} (hh : h.holds3 z)
    (m1 bump : Nat) : (relaxHS3 h m1 bump).holds3 z := by
  unfold Halfspace3Z.holds3 dotR3 Halfspace3Z.normalR3 at hh
  unfold relaxHS3 Halfspace3Z.holds3 dotR3 Halfspace3Z.normalR3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at hh ⊢
  have hm : (0 : ℝ) ≤ ((m1 + 1 : Nat) : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ (bump : ℝ) := by positivity
  nlinarith

private lemma weierstrass_monotone_bounds {tLo tHi : Nat} {t : ℝ}
    (hhi1000 : tHi ≤ 1000)
    (htLo : (tLo : ℝ) / 1000 ≤ t) (htHi : t ≤ (tHi : ℝ) / 1000) :
    let m : ℝ := 1000
    let tl : ℝ := (tLo : ℝ)
    let th : ℝ := (tHi : ℝ)
    let dLo : ℝ := m * m + tl * tl
    let dHi : ℝ := m * m + th * th
    0 ≤ (m * m - th * th) * dLo ∧
    (m * m - th * th) * dLo ≤ ((1 - t ^ 2) / (1 + t ^ 2)) * (dLo * dHi) ∧
    ((1 - t ^ 2) / (1 + t ^ 2)) * (dLo * dHi) ≤ (m * m - tl * tl) * dHi ∧
    (2 * m * tl) * dHi ≤ ((2 * t) / (1 + t ^ 2)) * (dLo * dHi) ∧
    ((2 * t) / (1 + t ^ 2)) * (dLo * dHi) ≤ (2 * m * th) * dLo := by
  dsimp only
  have hth_le : (tHi : ℝ) ≤ 1000 := by exact_mod_cast hhi1000
  have htl_nn : (0 : ℝ) ≤ (tLo : ℝ) := Nat.cast_nonneg tLo
  have hth_nn : (0 : ℝ) ≤ (tHi : ℝ) := Nat.cast_nonneg tHi
  have ht_nn : 0 ≤ t := le_trans (by positivity) htLo
  have ht_le1 : t ≤ 1 := le_trans htHi (by linarith)
  have h1pt : 0 < 1 + t ^ 2 := by positivity
  have hdLo : (0 : ℝ) < 1000 * 1000 + (tLo : ℝ) * (tLo : ℝ) := by positivity
  have hdHi : (0 : ℝ) < 1000 * 1000 + (tHi : ℝ) * (tHi : ℝ) := by positivity
  have htl_t : (tLo : ℝ) ≤ 1000 * t := by linarith
  have ht_th : 1000 * t ≤ (tHi : ℝ) := by linarith
  have hth_sq : (tHi : ℝ) * (tHi : ℝ) ≤ 1000 * 1000 := by nlinarith
  have htl_tsq : (tLo : ℝ) * (tLo : ℝ) ≤ 1000 * 1000 * t ^ 2 := by nlinarith
  have htsq_th : 1000 * 1000 * t ^ 2 ≤ (tHi : ℝ) * (tHi : ℝ) := by nlinarith
  refine ⟨mul_nonneg (by linarith) (le_of_lt hdLo), ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1pt]
    have hdiff : (1 - t ^ 2) * ((1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ))) -
        (1000 * 1000 - (tHi : ℝ) * (tHi : ℝ)) * (1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          (1 + t ^ 2) =
        2 * (1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          ((tHi : ℝ) * (tHi : ℝ) - 1000 * 1000 * t ^ 2) := by ring
    nlinarith [hdiff, hdLo, htsq_th]
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1pt]
    have hdiff : (1000 * 1000 - (tLo : ℝ) * (tLo : ℝ)) * (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)) *
          (1 + t ^ 2) -
        (1 - t ^ 2) * ((1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ))) =
        2 * (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)) *
          (1000 * 1000 * t ^ 2 - (tLo : ℝ) * (tLo : ℝ)) := by ring
    nlinarith [hdiff, hdHi, htl_tsq]
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1pt]
    have hdiff : 2 * t * ((1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ))) -
        2 * 1000 * (tLo : ℝ) * (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)) * (1 + t ^ 2) =
        2 * (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)) *
          (1000 * t - (tLo : ℝ)) * (1000 - (tLo : ℝ) * t) := by ring
    have hprod : 0 ≤ (1000 * t - (tLo : ℝ)) * (1000 - (tLo : ℝ) * t) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith [hdiff, hdHi, hprod]
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1pt]
    have hdiff : 2 * 1000 * (tHi : ℝ) * (1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) * (1 + t ^ 2) -
        2 * t * ((1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          (1000 * 1000 + (tHi : ℝ) * (tHi : ℝ))) =
        2 * (1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)) *
          ((tHi : ℝ) - 1000 * t) * (1000 - (tHi : ℝ) * t) := by ring
    have hprod : 0 ≤ ((tHi : ℝ) - 1000 * t) * (1000 - (tHi : ℝ) * t) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith [hdiff, hdLo, hprod]

private lemma wall_kbound_cast_neg {sgnB : Bool} {tLo tHi : Nat} {cc cc0 cd cd0 kb : Int}
    (hcv :
      let m : Int := 1000
      let tl : Int := (tLo : Int)
      let th : Int := (tHi : Int)
      let dLo : Int := m * m + tl * tl
      let dHi : Int := m * m + th * th
      let pDen : Int := dLo * dHi
      let absLo : Int := (m * m - th * th) * dLo
      let absHi : Int := (m * m - tl * tl) * dHi
      let (uLo, uHi) := if sgnB then (absLo * 34641, absHi * 34642) else (-absHi * 34642, -absLo * 34641)
      let vLo : Int := 20000 * (2 * m * tl) * dHi
      let vHi : Int := 20000 * (2 * m * th) * dLo
      let qc : Int := cc - cc0
      let qd : Int := cd - cd0
      let qcHi : Int := (if 0 ≤ qc then (qc * uLo, qc * uHi) else (qc * uHi, qc * uLo)).2
      let qdHi : Int := (if 0 ≤ qd then (qd * vLo, qd * vHi) else (qd * vHi, qd * vLo)).2
      2 * (qcHi + qdHi) ≤ kb * pDen) :
    let dLoR : ℝ := 1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)
    let dHiR : ℝ := 1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)
    let pDenR : ℝ := dLoR * dHiR
    let absLoR : ℝ := (1000 * 1000 - (tHi : ℝ) * (tHi : ℝ)) * dLoR
    let absHiR : ℝ := (1000 * 1000 - (tLo : ℝ) * (tLo : ℝ)) * dHiR
    let uLoR : ℝ := if sgnB then absLoR * 34641 else -absHiR * 34642
    let uHiR : ℝ := if sgnB then absHiR * 34642 else -absLoR * 34641
    let vLoR : ℝ := 20000 * (2 * 1000 * (tLo : ℝ)) * dHiR
    let vHiR : ℝ := 20000 * (2 * 1000 * (tHi : ℝ)) * dLoR
    let qcR : ℝ := ((cc - cc0 : Int) : ℝ)
    let qdR : ℝ := ((cd - cd0 : Int) : ℝ)
    let qcHiR : ℝ := if 0 ≤ cc - cc0 then qcR * uHiR else qcR * uLoR
    let qdHiR : ℝ := if 0 ≤ cd - cd0 then qdR * vHiR else qdR * vLoR
    2 * (qcHiR + qdHiR) ≤ (kb : ℝ) * pDenR := by
  dsimp only at hcv ⊢
  have hnum1 : (1000 : ℝ) * 1000 = 1000000 := by norm_num
  have hnum2 : (2 : ℝ) * 1000 = 2000 := by norm_num
  cases sgnB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcv ⊢ <;>
    split_ifs at hcv ⊢ <;> dsimp only at hcv ⊢ <;>
    (have hR := (Int.cast_le (R := ℝ)).mpr hcv
     push_cast at hR ⊢
     rw [hnum1, hnum2]
     linarith)

private lemma wall_kbound_cast_pos {sgnB : Bool} {tLo tHi : Nat} {cc cc0 cd cd0 kb : Int}
    (hcv :
      let m : Int := 1000
      let tl : Int := (tLo : Int)
      let th : Int := (tHi : Int)
      let dLo : Int := m * m + tl * tl
      let dHi : Int := m * m + th * th
      let pDen : Int := dLo * dHi
      let absLo : Int := (m * m - th * th) * dLo
      let absHi : Int := (m * m - tl * tl) * dHi
      let (uLo, uHi) := if sgnB then (absLo * 34641, absHi * 34642) else (-absHi * 34642, -absLo * 34641)
      let vLo : Int := 20000 * (2 * m * tl) * dHi
      let vHi : Int := 20000 * (2 * m * th) * dLo
      let qc : Int := cc - cc0
      let qd : Int := cd - cd0
      let qcLo : Int := (if 0 ≤ qc then (qc * uLo, qc * uHi) else (qc * uHi, qc * uLo)).1
      let qdLo : Int := (if 0 ≤ qd then (qd * vLo, qd * vHi) else (qd * vHi, qd * vLo)).1
      kb * pDen ≤ 2 * (qcLo + qdLo)) :
    let dLoR : ℝ := 1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)
    let dHiR : ℝ := 1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)
    let pDenR : ℝ := dLoR * dHiR
    let absLoR : ℝ := (1000 * 1000 - (tHi : ℝ) * (tHi : ℝ)) * dLoR
    let absHiR : ℝ := (1000 * 1000 - (tLo : ℝ) * (tLo : ℝ)) * dHiR
    let uLoR : ℝ := if sgnB then absLoR * 34641 else -absHiR * 34642
    let uHiR : ℝ := if sgnB then absHiR * 34642 else -absLoR * 34641
    let vLoR : ℝ := 20000 * (2 * 1000 * (tLo : ℝ)) * dHiR
    let vHiR : ℝ := 20000 * (2 * 1000 * (tHi : ℝ)) * dLoR
    let qcR : ℝ := ((cc - cc0 : Int) : ℝ)
    let qdR : ℝ := ((cd - cd0 : Int) : ℝ)
    let qcLoR : ℝ := if 0 ≤ cc - cc0 then qcR * uLoR else qcR * uHiR
    let qdLoR : ℝ := if 0 ≤ cd - cd0 then qdR * vLoR else qdR * vHiR
    (kb : ℝ) * pDenR ≤ 2 * (qcLoR + qdLoR) := by
  dsimp only at hcv ⊢
  have hnum1 : (1000 : ℝ) * 1000 = 1000000 := by norm_num
  have hnum2 : (2 : ℝ) * 1000 = 2000 := by norm_num
  cases sgnB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcv ⊢ <;>
    split_ifs at hcv ⊢ <;> dsimp only at hcv ⊢ <;>
    (have hR := (Int.cast_le (R := ℝ)).mpr hcv
     push_cast at hR ⊢
     rw [hnum1, hnum2]
     linarith)

private lemma evalCut3_wall_holds {suite : Fin 6} {isPos : Bool} {tLo tHi : Nat} {t : ℝ} {z : R3}
    (hhi1000 : tHi ≤ 1000)
    (htLo : (tLo : ℝ) / 1000 ≤ t) (htHi : t ≤ (tHi : ℝ) / 1000)
    (hcell : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t z)
    (htb : if isPos then 0 ≤ z 2 ∧ z 2 ≤ 1 else -1 ≤ z 2 ∧ z 2 ≤ 0)
    {other : Fin 5} {kb : Int} {m1 bump : Nat}
    (hcv : cutValid suite isPos tLo tHi (.wall other kb m1 bump) = true) :
    (evalCut3 suite (.wall other kb m1 bump)).holds3 z := by
  apply relaxHS3_holds _ m1 bump
  have ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have ⟨habs_nn, hu2_lo, hu2_hi, hu3_lo, hu3_hi⟩ :=
    weierstrass_monotone_bounds hhi1000 htLo htHi
  let dLoR : ℝ := 1000 * 1000 + (tLo : ℝ) * (tLo : ℝ)
  let dHiR : ℝ := 1000 * 1000 + (tHi : ℝ) * (tHi : ℝ)
  let pDenR : ℝ := dLoR * dHiR
  have hpDen_pos : 0 < pDenR := by positivity
  unfold cutValid wallKBoundOk at hcv
  unfold rawWall3 Halfspace3Z.holds3 dotR3 Halfspace3Z.normalR3
  generalize suiteCell suite = cIdx at hcell hcv ⊢
  generalize suiteIsPosSgn suite = sgnB at hcell hcv ⊢
  have hw_ineq := hcell other
  rcases h0 : scoreRow10 cIdx with ⟨ca0, cb0, cc0, cd0, k0⟩
  rcases h1 : scoreRow10 other with ⟨ca, cb, cc, cd, kj⟩
  simp only [h0, h1] at hw_ineq hcv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  let absLoR : ℝ := (1000 * 1000 - (tHi : ℝ) * (tHi : ℝ)) * dLoR
  let absHiR : ℝ := (1000 * 1000 - (tLo : ℝ) * (tLo : ℝ)) * dHiR
  have habsHi_nn : 0 ≤ absHiR := le_trans habs_nn (le_trans hu2_lo hu2_hi)
  let uLoR : ℝ := if sgnB then absLoR * 34641 else -absHiR * 34642
  let uHiR : ℝ := if sgnB then absHiR * 34642 else -absLoR * 34641
  have hU_bounds : uLoR ≤ 20000 * pDenR * (Real.sqrt 3 * weierstrassU2 sgnB t) ∧
      20000 * pDenR * (Real.sqrt 3 * weierstrassU2 sgnB t) ≤ uHiR := by
    unfold weierstrassU2 uLoR uHiR
    have hq_nn : 0 ≤ ((1 - t ^ 2) / (1 + t ^ 2)) * pDenR := le_trans habs_nn hu2_lo
    cases sgnB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : 20000 * pDenR * (Real.sqrt 3 * (-1 * (1 - t ^ 2) / (1 + t ^ 2))) =
          -(20000 * Real.sqrt 3) * (((1 - t ^ 2) / (1 + t ^ 2)) * pDenR) := by ring
      rw [heq]
      constructor <;> nlinarith
    · simp only [↓reduceIte]
      have heq : 20000 * pDenR * (Real.sqrt 3 * (1 * (1 - t ^ 2) / (1 + t ^ 2))) =
          (20000 * Real.sqrt 3) * (((1 - t ^ 2) / (1 + t ^ 2)) * pDenR) := by ring
      rw [heq]
      constructor <;> nlinarith
  let vLoR : ℝ := 20000 * (2 * 1000 * (tLo : ℝ)) * dHiR
  let vHiR : ℝ := 20000 * (2 * 1000 * (tHi : ℝ)) * dLoR
  have hV_bounds : vLoR ≤ 20000 * pDenR * weierstrassU3 t ∧
      20000 * pDenR * weierstrassU3 t ≤ vHiR := by
    unfold weierstrassU3 vLoR vHiR
    have heq : 20000 * pDenR * (2 * t / (1 + t ^ 2)) =
        20000 * (((2 * t) / (1 + t ^ 2)) * pDenR) := by ring
    rw [heq]
    constructor <;> linarith
  let qcR : ℝ := ((cc - cc0 : Int) : ℝ)
  let qdR : ℝ := ((cd - cd0 : Int) : ℝ)
  let qcLoR : ℝ := if 0 ≤ cc - cc0 then qcR * uLoR else qcR * uHiR
  let qcHiR : ℝ := if 0 ≤ cc - cc0 then qcR * uHiR else qcR * uLoR
  let qdLoR : ℝ := if 0 ≤ cd - cd0 then qdR * vLoR else qdR * vHiR
  let qdHiR : ℝ := if 0 ≤ cd - cd0 then qdR * vHiR else qdR * vLoR
  have hqc : qcLoR ≤ qcR * (20000 * pDenR * (Real.sqrt 3 * weierstrassU2 sgnB t)) ∧
      qcR * (20000 * pDenR * (Real.sqrt 3 * weierstrassU2 sgnB t)) ≤ qcHiR := by
    dsimp only [qcLoR, qcHiR, qcR]
    split_ifs with hsc
    · have hscR : (0 : ℝ) ≤ ((cc - cc0 : Int) : ℝ) := by exact_mod_cast hsc
      exact ⟨mul_le_mul_of_nonneg_left hU_bounds.1 hscR,
        mul_le_mul_of_nonneg_left hU_bounds.2 hscR⟩
    · have hscR : ((cc - cc0 : Int) : ℝ) ≤ 0 := by
        have hle0 : cc - cc0 ≤ 0 := by omega
        exact_mod_cast hle0
      exact ⟨mul_le_mul_of_nonpos_left hU_bounds.2 hscR,
        mul_le_mul_of_nonpos_left hU_bounds.1 hscR⟩
  have hqd : qdLoR ≤ qdR * (20000 * pDenR * weierstrassU3 t) ∧
      qdR * (20000 * pDenR * weierstrassU3 t) ≤ qdHiR := by
    dsimp only [qdLoR, qdHiR, qdR]
    split_ifs with hsd
    · have hsdR : (0 : ℝ) ≤ ((cd - cd0 : Int) : ℝ) := by exact_mod_cast hsd
      exact ⟨mul_le_mul_of_nonneg_left hV_bounds.1 hsdR,
        mul_le_mul_of_nonneg_left hV_bounds.2 hsdR⟩
    · have hsdR : ((cd - cd0 : Int) : ℝ) ≤ 0 := by
        have hle0 : cd - cd0 ≤ 0 := by omega
        exact_mod_cast hle0
      exact ⟨mul_le_mul_of_nonpos_left hV_bounds.2 hsdR,
        mul_le_mul_of_nonpos_left hV_bounds.1 hsdR⟩
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at htb hcv
    have hcvR : 2 * (qcHiR + qdHiR) ≤ (kb : ℝ) * pDenR := wall_kbound_cast_neg hcv
    have hcoeff_hi : 40000 * pDenR *
        (qcR * Real.sqrt 3 * weierstrassU2 sgnB t + qdR * weierstrassU3 t) ≤ (kb : ℝ) * pDenR := by
      linarith [hqc.2, hqd.2, hcvR]
    have hmul_z2 : (kb : ℝ) * pDenR * z 2 ≤
        40000 * pDenR * (qcR * Real.sqrt 3 * weierstrassU2 sgnB t + qdR * weierstrassU3 t) * z 2 :=
      mul_le_mul_of_nonpos_right hcoeff_hi htb.2
    have hscaled := mul_le_mul_of_nonneg_left hw_ineq (by positivity : (0 : ℝ) ≤ 40000 * pDenR)
    dsimp only [qcR, qdR] at hmul_z2
    push_cast at hscaled hmul_z2 ⊢
    exact le_of_mul_le_mul_left (a := pDenR) (by linarith [hscaled, hmul_z2]) hpDen_pos
  · simp only [↓reduceIte, decide_eq_true_eq] at htb hcv
    have hcvR : (kb : ℝ) * pDenR ≤ 2 * (qcLoR + qdLoR) := wall_kbound_cast_pos hcv
    have hcoeff_lo : (kb : ℝ) * pDenR ≤ 40000 * pDenR *
        (qcR * Real.sqrt 3 * weierstrassU2 sgnB t + qdR * weierstrassU3 t) := by
      linarith [hqc.1, hqd.1, hcvR]
    have hmul_z2 : (kb : ℝ) * pDenR * z 2 ≤
        40000 * pDenR * (qcR * Real.sqrt 3 * weierstrassU2 sgnB t + qdR * weierstrassU3 t) * z 2 :=
      mul_le_mul_of_nonneg_right hcoeff_lo htb.1
    have hscaled := mul_le_mul_of_nonneg_left hw_ineq (by positivity : (0 : ℝ) ≤ 40000 * pDenR)
    dsimp only [qcR, qdR] at hmul_z2
    push_cast at hscaled hmul_z2 ⊢
    exact le_of_mul_le_mul_left (a := pDenR) (by linarith [hscaled, hmul_z2]) hpDen_pos

private lemma evalCut3_holds {suite : Fin 6} {isPos : Bool} {tLo tHi : Nat} {t : ℝ} {z : R3}
    (hhi1000 : tHi ≤ 1000)
    (htLo : (tLo : ℝ) / 1000 ≤ t) (htHi : t ≤ (tHi : ℝ) / 1000)
    (hballs : InBalls3 z)
    (hcell : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t z)
    (htb : if isPos then 0 ≤ z 2 ∧ z 2 ≤ 1 else -1 ≤ z 2 ∧ z 2 ≤ 0)
    (hex : if isPos then SuiteExtraPos suite z else SuiteExtraNeg suite z)
    {cut : WeierstrassCut3} (hcv : cutValid suite isPos tLo tHi cut = true) :
    (evalCut3 suite cut).holds3 z := by
  cases cut with
  | tbound kind m1 bump =>
    apply relaxHS3_holds _ m1 bump
    unfold cutValid tboundAllowed at hcv
    cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at htb hcv
      fin_cases kind <;> simp at hcv <;>
        simp [rawTBound3, Halfspace3Z.holds3, dotR3, Halfspace3Z.normalR3] <;> linarith
    · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at htb hcv
      fin_cases kind <;> simp at hcv <;>
        simp [rawTBound3, Halfspace3Z.holds3, dotR3, Halfspace3Z.normalR3] <;> linarith
  | extra kind m1 bump =>
    apply relaxHS3_holds _ m1 bump
    unfold cutValid extraAllowed at hcv
    fin_cases suite <;> cases isPos <;> fin_cases kind <;>
      simp [SuiteExtraPos, SuiteExtraNeg] at hcv hex <;>
      simp [rawExtra3, Halfspace3Z.holds3, dotR3, Halfspace3Z.normalR3] <;> linarith
  | ball m u v w m1 bump =>
    apply relaxHS3_holds _ m1 bump
    rcases hballs with ⟨hb0, hb1, hb2, hb3⟩
    fin_cases m <;>
      simp [rawBall3, ballSite3, Halfspace3Z.holds3, dotR3, Halfspace3Z.normalR3]
    · nlinarith [hb0, sq_nonneg (128 * z 0 - (u : ℝ)),
        sq_nonneg (128 * z 1 - (v : ℝ)), sq_nonneg (128 * z 2 - (w : ℝ))]
    · nlinarith [hb1, sq_nonneg (128 * (z 0 - 2) - (u : ℝ)),
        sq_nonneg (128 * z 1 - (v : ℝ)), sq_nonneg (128 * z 2 - (w : ℝ))]
    · nlinarith [hb2, sq_nonneg (128 * (z 0 + 1) - (u : ℝ)),
        sq_nonneg (128 * (z 1 - 1) - (v : ℝ)), sq_nonneg (128 * z 2 - (w : ℝ))]
    · nlinarith [hb3, sq_nonneg (128 * (z 0 + 1) - (u : ℝ)),
        sq_nonneg (128 * (z 1 + 1) - (v : ℝ)), sq_nonneg (128 * z 2 - (w : ℝ))]
  | wall other kb m1 bump =>
    exact evalCut3_wall_holds hhi1000 htLo htHi hcell htb hcv
private lemma box_valid_sound {suite : Fin 6} {b : WeierstrassBipBox}
    (hv : b.valid suite = true) {t : ℝ}
    (htLo : (b.tLo : ℝ) / 1000 ≤ t) (htHi : t ≤ (b.tHi : ℝ) / 1000)
    {zPos zNeg : R3}
    (hbP : InBalls3 zPos) (hbN : InBalls3 zNeg)
    (hcP : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t zPos)
    (hcN : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t zNeg)
    (htP : 0 ≤ zPos 2 ∧ zPos 2 ≤ 1) (htN : -1 ≤ zNeg 2 ∧ zNeg 2 ≤ 0)
    (heP : SuiteExtraPos suite zPos) (heN : SuiteExtraNeg suite zNeg) :
    distSq3 zPos zNeg ≤ 998 / 1000 := by
  unfold WeierstrassBipBox.valid at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨_, hhi1000B⟩, hallP⟩, hallN⟩, hbip⟩ := hv
  have hhi1000 : b.tHi ≤ 1000 := Nat.le_of_ble_eq_true hhi1000B
  have hcutP := BTree.all_sound hallP
  have hcutN := BTree.all_sound hallN
  refine checkBipartite3Z_sound hbip ?_ ?_
  · intro h hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc_mem, rfl⟩ := hh
    exact evalCut3_holds hhi1000 htLo htHi hbP hcP (by simpa using htP) (by simpa using heP)
      (hcutP c hc_mem)
  · intro h hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, hc_mem, rfl⟩ := hh
    exact evalCut3_holds hhi1000 htLo htHi hbN hcN (by simpa using htN) (by simpa using heN)
      (hcutN c hc_mem)

theorem bipBoxesCover_sound {suite : Fin 6} {cur top : Nat} {bs : List WeierstrassBipBox}
    (hcov : bipBoxesCover suite cur top bs = true)
    {t : ℝ} (ht_cur : (cur : ℝ) / 1000 ≤ t) (ht_top : t ≤ (top : ℝ) / 1000)
    {zPos zNeg : R3}
    (hbP : InBalls3 zPos) (hbN : InBalls3 zNeg)
    (hcP : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t zPos)
    (hcN : InWeierstrassCell3 (suiteCell suite) (suiteIsPosSgn suite) t zNeg)
    (htP : 0 ≤ zPos 2 ∧ zPos 2 ≤ 1) (htN : -1 ≤ zNeg 2 ∧ zNeg 2 ≤ 0)
    (heP : SuiteExtraPos suite zPos) (heN : SuiteExtraNeg suite zNeg) :
    distSq3 zPos zNeg ≤ 998 / 1000 := by
  induction bs generalizing cur with
  | nil => simp [bipBoxesCover] at hcov
  | cons b tl ih =>
    cases tl with
    | nil =>
      simp only [bipBoxesCover, Bool.and_eq_true] at hcov
      have hlo : b.tLo ≤ cur := Nat.le_of_ble_eq_true hcov.1.1
      have hhi : top ≤ b.tHi := Nat.le_of_ble_eq_true hcov.1.2
      have hloR : (b.tLo : ℝ) / 1000 ≤ (cur : ℝ) / 1000 := by
        have : (b.tLo : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hlo
        linarith
      have hhiR : (top : ℝ) / 1000 ≤ (b.tHi : ℝ) / 1000 := by
        have : (top : ℝ) ≤ (b.tHi : ℝ) := by exact_mod_cast hhi
        linarith
      exact box_valid_sound hcov.2 (le_trans hloR ht_cur) (le_trans ht_top hhiR)
        hbP hbN hcP hcN htP htN heP heN
    | cons b' rest =>
      simp only [bipBoxesCover, Bool.and_eq_true] at hcov
      have hlo : b.tLo ≤ cur := Nat.le_of_ble_eq_true hcov.1.1
      have hloR : (b.tLo : ℝ) / 1000 ≤ (cur : ℝ) / 1000 := by
        have : (b.tLo : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hlo
        linarith
      rcases le_total t ((b.tHi : ℝ) / 1000) with hle | hge
      · exact box_valid_sound hcov.1.2 (le_trans hloR ht_cur) hle
          hbP hbN hcP hcN htP htN heP heN
      · exact ih hcov.2 hge

/-! ## Plane-2 `SO(2)` Isometries, First-Plane Reflection, and Anti-Parallel Chord Law -/

private def rotSecondPlaneFun (φ : ℝ) (x : E) : E :=
  mk4 (x 0) (x 1) (Real.cos φ * x 2 - Real.sin φ * x 3) (Real.sin φ * x 2 + Real.cos φ * x 3)

private lemma rotSecondPlaneFun_inv (φ : ℝ) (x : E) :
    rotSecondPlaneFun (-φ) (rotSecondPlaneFun φ x) = x := by
  have hsc := Real.sin_sq_add_cos_sq φ
  ext j; fin_cases j <;> simp [rotSecondPlaneFun, Real.cos_neg, Real.sin_neg]
  · linear_combination x 2 * hsc
  · linear_combination x 3 * hsc

private lemma rotSecondPlaneFun_dist (φ : ℝ) (x y : E) :
    dist (rotSecondPlaneFun φ x) (rotSecondPlaneFun φ y) = dist x y := by
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsq : dist (rotSecondPlaneFun φ x) (rotSecondPlaneFun φ y) ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
    simp only [rotSecondPlaneFun, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]
    linear_combination ((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) * hsc
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Rigid `SO(2)` rotation of the second coordinate plane by `+φ`, fixing the first plane. -/
def rotSecondPlane (φ : ℝ) : E ≃ᵢ E where
  toEquiv :=
    { toFun := rotSecondPlaneFun φ
      invFun := rotSecondPlaneFun (-φ)
      left_inv := rotSecondPlaneFun_inv φ
      right_inv := fun x => by simpa using rotSecondPlaneFun_inv (-φ) x }
  isometry_toFun := Isometry.of_dist_eq (rotSecondPlaneFun_dist φ)

@[simp] private lemma rotSecondPlane_apply (φ : ℝ) (x : E) :
    rotSecondPlane φ x = rotSecondPlaneFun φ x := rfl

/-- An admissible body (or subset of `ℝ⁴`) invariant under all Plane-2 `SO(2)` rotations. -/
def PlaneTwoRotInvariant (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ φ : ℝ, rotSecondPlane φ x ∈ K

theorem frameCoords_rotSecondPlane (k : Fin 3) (θ φ : ℝ) (x : E) :
    frameCoords k (θ + φ) (rotSecondPlane φ x) = frameCoords k θ x := by
  have hsc := Real.sin_sq_add_cos_sq φ
  ext j
  fin_cases j <;> simp [frameCoords, rotSecondPlaneFun]
  · rw [Real.cos_add, Real.sin_add]
    linear_combination (Real.cos θ * x 2 + Real.sin θ * x 3) * hsc
  · rw [Real.cos_add, Real.sin_add]
    linear_combination (-Real.sin θ * x 2 + Real.cos θ * x 3) * hsc

theorem mem_cell_rotSecondPlane_iff (k : Fin 3) (θ φ : ℝ) (j : Fin 5) (x : E) :
    rotSecondPlane φ x ∈ cell k (θ + φ) j ↔ x ∈ cell k θ j := by
  change (∀ j', score k (θ + φ) (rotSecondPlane φ x) j' ≤ score k (θ + φ) (rotSecondPlane φ x) j) ↔
    ∀ j', score k θ x j' ≤ score k θ x j
  simp only [score, frameCoords_rotSecondPlane]

theorem frameSplits_iff_zero_of_planeTwoRotInvariant {K : Set E}
    (hrot : PlaneTwoRotInvariant K) (k : Fin 3) (θ : ℝ) :
    FrameSplits K k θ ↔ FrameSplits K k 0 := by
  constructor
  · rintro ⟨d, hd, hsplit⟩
    refine ⟨d, hd, ?_⟩
    intro j x hx y hy hxc hyc
    have hx' : rotSecondPlane θ x ∈ cell k θ j := by
      simpa using (mem_cell_rotSecondPlane_iff k 0 θ j x).mpr hxc
    have hy' : rotSecondPlane θ y ∈ cell k θ j := by
      simpa using (mem_cell_rotSecondPlane_iff k 0 θ j y).mpr hyc
    have h := hsplit j (rotSecondPlane θ x) (hrot x hx θ) (rotSecondPlane θ y) (hrot y hy θ) hx' hy'
    rwa [(rotSecondPlane θ).dist_eq] at h
  · rintro ⟨d, hd, hsplit⟩
    refine ⟨d, hd, ?_⟩
    intro j x hx y hy hxc hyc
    have hx' : rotSecondPlane (-θ) x ∈ cell k 0 j := by
      have h1 := (mem_cell_rotSecondPlane_iff k θ (-θ) j x).mpr hxc
      simpa [add_neg_cancel] using h1
    have hy' : rotSecondPlane (-θ) y ∈ cell k 0 j := by
      have h1 := (mem_cell_rotSecondPlane_iff k θ (-θ) j y).mpr hyc
      simpa [add_neg_cancel] using h1
    have h := hsplit j (rotSecondPlane (-θ) x) (hrot x hx (-θ))
      (rotSecondPlane (-θ) y) (hrot y hy (-θ)) hx' hy'
    rwa [(rotSecondPlane (-θ)).dist_eq] at h

/-- Scaled second-plane radial coordinate `R(x) = 2 √(x₂² + x₃²)`. -/
def scaledRadius (x : E) : ℝ :=
  2 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2)

private lemma scaledRadius_nonneg (x : E) : 0 ≤ scaledRadius x := by
  unfold scaledRadius; positivity

private lemma frameCoords_zero_2 (k : Fin 3) (x : E) :
    frameCoords k 0 x 2 = 2 * Real.sqrt 3 * x 2 := by
  simp [frameCoords]

private lemma frameCoords_zero_3 (k : Fin 3) (x : E) :
    frameCoords k 0 x 3 = 2 * x 3 := by
  simp [frameCoords]

private lemma frameCoords_zero_secondPlane_sq (k : Fin 3) (x : E) :
    frameCoords k 0 x 2 ^ 2 + 3 * frameCoords k 0 x 3 ^ 2 = 3 * scaledRadius x ^ 2 := by
  have hnn : 0 ≤ x 2 ^ 2 + x 3 ^ 2 := by positivity
  rw [frameCoords_zero_2, frameCoords_zero_3]
  unfold scaledRadius
  calc (2 * Real.sqrt 3 * x 2) ^ 2 + 3 * (2 * x 3) ^ 2
      = 4 * Real.sqrt 3 ^ 2 * x 2 ^ 2 + 12 * x 3 ^ 2 := by ring
    _ = 12 * (x 2 ^ 2 + x 3 ^ 2) := by rw [root_sq]; ring
    _ = 12 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2) ^ 2 := by rw [Real.sq_sqrt hnn]
    _ = 3 * (2 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) ^ 2 := by ring

private lemma scaledRadius_le_one {K : Set E} (hK : Admissible K) (hrot : PlaneTwoRotInvariant K)
    {x : E} (hx : x ∈ K) : scaledRadius x ≤ 1 := by
  have hy : rotSecondPlane Real.pi x ∈ K := hrot x hx Real.pi
  have hd : dist x (rotSecondPlane Real.pi x) ≤ 1 := hK.2.2.2.2 x hx _ hy
  have hsq : dist x (rotSecondPlane Real.pi x) ^ 2 ≤ 1 := by
    nlinarith [dist_nonneg (x := x) (y := rotSecondPlane Real.pi x)]
  rw [dist_eq_norm_sub, norm_sq_eq_four] at hsq
  simp only [rotSecondPlane_apply, rotSecondPlaneFun, Real.cos_pi, Real.sin_pi,
    PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3] at hsq
  have hnn : 0 ≤ x 2 ^ 2 + x 3 ^ 2 := by positivity
  have hr2 : scaledRadius x ^ 2 ≤ 1 := by
    unfold scaledRadius
    calc (2 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) ^ 2
        = 4 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2) ^ 2 := by ring
      _ = 4 * (x 2 ^ 2 + x 3 ^ 2) := by rw [Real.sq_sqrt hnn]
      _ ≤ 1 := by linarith
  nlinarith [scaledRadius_nonneg x]

private lemma exists_angle_of_unit_circle {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin_acos : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [hsin_acos, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, ?_, ?_⟩
    · rw [Real.cos_neg]; exact Real.cos_arccos hc1 hc2
    · rw [Real.sin_neg, hsin_acos, abs_of_neg (lt_of_not_ge hs), neg_neg]

private lemma firstPlane_scaled_eq (k : Fin 3) (x y : E) :
    (frameCoords k 0 x 0 - frameCoords k 0 y 0) ^ 2 +
      3 * (frameCoords k 0 x 1 - frameCoords k 0 y 1) ^ 2 =
    12 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  have hrot := rotFirstPlane_firstPlane_dist_sq (-k) x y
  have hfx : frameCoords k 0 x = frameCoords 0 0 (rotFirstPlane (-k) x) := by
    simpa only [add_neg_cancel] using (frameCoords_rotFirstPlane k (-k) 0 x).symm
  have hfy : frameCoords k 0 y = frameCoords 0 0 (rotFirstPlane (-k) y) := by
    simpa only [add_neg_cancel] using (frameCoords_rotFirstPlane k (-k) 0 y).symm
  rw [hfx, hfy, ← hrot]
  simp [frameCoords]
  ring_nf; rw [root_sq]; ring

/-- Anti-parallel chord inequality in any frame `(k, 0)`: for any `p, q ∈ K` in a Plane-2
`SO(2)`-invariant admissible body, `(z₀ - w₀)² + 3 (z₁ - w₁)² + 3 (R_p + R_q)² ≤ 12`. -/
theorem antiparallel_scaled_dist_le {K : Set E} (hK : Admissible K)
    (hrot : PlaneTwoRotInvariant K) (k : Fin 3) {p q : E} (hp : p ∈ K) (hq : q ∈ K) :
    (frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
      3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 +
      3 * (scaledRadius p + scaledRadius q) ^ 2 ≤ 12 := by
  rw [firstPlane_scaled_eq]
  let rp : ℝ := Real.sqrt (p 2 ^ 2 + p 3 ^ 2)
  let rq : ℝ := Real.sqrt (q 2 ^ 2 + q 3 ^ 2)
  have hrp_sq : rp ^ 2 = p 2 ^ 2 + p 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrq_sq : rq ^ 2 = q 2 ^ 2 + q 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hbase : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (rp + rq) ^ 2 ≤ 1 := by
    by_cases hp0 : rp = 0
    · have hp23 : p 2 ^ 2 + p 3 ^ 2 = 0 := by
        have : rp ^ 2 = 0 := by rw [hp0]; ring
        linarith
      have hp2 : p 2 = 0 := by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      have hp3 : p 3 = 0 := by nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      have hd := hK.2.2.2.2 p hp q hq
      have hd2 : dist p q ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := p) (y := q)]
      rw [dist_eq_norm_sub, norm_sq_eq_four] at hd2
      simp only [PiLp.sub_apply, hp2, hp3, hp0, zero_add, zero_sub, neg_sq] at hd2 ⊢
      linarith [hrq_sq]
    · by_cases hq0 : rq = 0
      · have hq23 : q 2 ^ 2 + q 3 ^ 2 = 0 := by
          have : rq ^ 2 = 0 := by rw [hq0]; ring
          linarith
        have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
        have hq3 : q 3 = 0 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
        have hd := hK.2.2.2.2 p hp q hq
        have hd2 : dist p q ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := p) (y := q)]
        rw [dist_eq_norm_sub, norm_sq_eq_four] at hd2
        simp only [PiLp.sub_apply, hq2, hq3, hq0, add_zero, sub_zero] at hd2 ⊢
        linarith [hrp_sq]
      · let c : ℝ := -(p 2 * q 2 + p 3 * q 3) / (rp * rq)
        let s : ℝ := -(p 3 * q 2 - p 2 * q 3) / (rp * rq)
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]
          field_simp [hp0, hq0]
          have hlag : (p 2 * q 2 + p 3 * q 3) ^ 2 + (p 3 * q 2 - p 2 * q 3) ^ 2 =
              (p 2 ^ 2 + p 3 ^ 2) * (q 2 ^ 2 + q 3 ^ 2) := by ring
          rw [← hrp_sq, ← hrq_sq] at hlag
          linarith
        obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_unit_circle hcs
        have hq' : rotSecondPlane φ q ∈ K := hrot q hq φ
        have hd := hK.2.2.2.2 p hp (rotSecondPlane φ q) hq'
        have hd2 : dist p (rotSecondPlane φ q) ^ 2 ≤ 1 := by
          nlinarith [dist_nonneg (x := p) (y := rotSecondPlane φ q)]
        rw [dist_eq_norm_sub, norm_sq_eq_four] at hd2
        simp only [rotSecondPlane_apply, rotSecondPlaneFun, PiLp.sub_apply,
          mk4_0, mk4_1, mk4_2, mk4_3, hcos, hsin] at hd2
        have hrot_x2 : c * q 2 - s * q 3 = -(rq / rp) * p 2 := by
          dsimp only [c, s]
          field_simp [hp0, hq0]
          linear_combination p 2 * hrq_sq
        have hrot_x3 : s * q 2 + c * q 3 = -(rq / rp) * p 3 := by
          dsimp only [c, s]
          field_simp [hp0, hq0]
          linear_combination p 3 * hrq_sq
        have hplane2 :
            (p 2 - (c * q 2 - s * q 3)) ^ 2 + (p 3 - (s * q 2 + c * q 3)) ^ 2 = (rp + rq) ^ 2 := by
          rw [hrot_x2, hrot_x3]
          field_simp [hp0]
          linear_combination (rp + rq) ^ 2 * hrp_sq.symm
        linarith [hd2, hplane2]
  have hrad : (scaledRadius p + scaledRadius q) ^ 2 = 4 * (rp + rq) ^ 2 := by
    unfold scaledRadius; ring
  linarith

private lemma unit_chord_antiparallel_algebra
    {z0 z1 z2 z3 w0 w1 w2 w3 Rp Rq : ℝ}
    (hRp_nn : 0 ≤ Rp) (hRq_nn : 0 ≤ Rq)
    (hz_sq : z2 ^ 2 + 3 * z3 ^ 2 = 3 * Rp ^ 2)
    (hw_sq : w2 ^ 2 + 3 * w3 ^ 2 = 3 * Rq ^ 2)
    (hap : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2 ≤ 12)
    (hd12 : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + (z2 - w2) ^ 2 + 3 * (z3 - w3) ^ 2 = 12)
    (hp1_le : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 ≤ 12 * (179 / 200)) :
    0 < Rp + Rq ∧
    (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2 = 12 ∧
    Rq * z2 + Rp * w2 = 0 ∧
    Rq * z3 + Rp * w3 = 0 := by
  have hlag : (3 * Rp * Rq) ^ 2 - (z2 * w2 + 3 * z3 * w3) ^ 2 =
      3 * (z2 * w3 - z3 * w2) ^ 2 := by
    calc (3 * Rp * Rq) ^ 2 - (z2 * w2 + 3 * z3 * w3) ^ 2
        = (3 * Rp ^ 2) * (3 * Rq ^ 2) - (z2 * w2 + 3 * z3 * w3) ^ 2 := by ring
      _ = (z2 ^ 2 + 3 * z3 ^ 2) * (w2 ^ 2 + 3 * w3 ^ 2) - (z2 * w2 + 3 * z3 * w3) ^ 2 := by
          rw [← hz_sq, ← hw_sq]
      _ = 3 * (z2 * w3 - z3 * w2) ^ 2 := by ring
  have hcs_sq : (z2 * w2 + 3 * z3 * w3) ^ 2 ≤ (3 * Rp * Rq) ^ 2 := by
    linarith [hlag, sq_nonneg (z2 * w3 - z3 * w2)]
  have hcs_neg : -(3 * Rp * Rq) ≤ z2 * w2 + 3 * z3 * w3 :=
    (abs_le_of_sq_le_sq' hcs_sq (by positivity)).1
  have hspan_id : 3 * (Rp + Rq) ^ 2 - ((z2 - w2) ^ 2 + 3 * (z3 - w3) ^ 2) =
      2 * (3 * Rp * Rq + (z2 * w2 + 3 * z3 * w3)) := by
    linear_combination -hz_sq - hw_sq
  have hspan_le : (z2 - w2) ^ 2 + 3 * (z3 - w3) ^ 2 ≤ 3 * (Rp + Rq) ^ 2 := by
    linarith [hspan_id, hcs_neg]
  have heq12 : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2 = 12 := by linarith
  have hsum_sq_pos : 0 < (Rp + Rq) ^ 2 := by linarith [heq12, hp1_le]
  have hsum_ne : Rp + Rq ≠ 0 := fun h0 => by rw [h0] at hsum_sq_pos; norm_num at hsum_sq_pos
  have hsum_pos : 0 < Rp + Rq := lt_of_le_of_ne (by linarith) hsum_ne.symm
  have hdot_eq : z2 * w2 + 3 * z3 * w3 = -(3 * Rp * Rq) := by
    linarith [hspan_id, hd12, heq12]
  have hanti_sq : (Rq * z2 + Rp * w2) ^ 2 + 3 * (Rq * z3 + Rp * w3) ^ 2 = 0 := by
    calc (Rq * z2 + Rp * w2) ^ 2 + 3 * (Rq * z3 + Rp * w3) ^ 2
        = Rq ^ 2 * (z2 ^ 2 + 3 * z3 ^ 2) + Rp ^ 2 * (w2 ^ 2 + 3 * w3 ^ 2) +
            2 * Rp * Rq * (z2 * w2 + 3 * z3 * w3) := by ring
      _ = 0 := by rw [hz_sq, hw_sq, hdot_eq]; ring
  have hc0 : Rq * z2 + Rp * w2 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Rq * z3 + Rp * w3), hanti_sq]) (sq_nonneg _))
  have hd0 : Rq * z3 + Rp * w3 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Rq * z2 + Rp * w2), hanti_sq]) (sq_nonneg _))
  exact ⟨hsum_pos, heq12, hc0, hd0⟩

private lemma unit_chord_antiparallel_eq {K : Set E} (hK : Admissible K)
    (hrot : PlaneTwoRotInvariant K) {k : Fin 3} {j : Fin 5} {p q : E}
    (hp : p ∈ K) (hq : q ∈ K) (hpc : p ∈ cell k 0 j) (hqc : q ∈ cell k 0 j)
    (hd : dist p q = 1) :
    0 < scaledRadius p + scaledRadius q ∧
    (frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
      3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 +
      3 * (scaledRadius p + scaledRadius q) ^ 2 = 12 ∧
    scaledRadius q * frameCoords k 0 p 2 + scaledRadius p * frameCoords k 0 q 2 = 0 ∧
    scaledRadius q * frameCoords k 0 p 3 + scaledRadius p * frameCoords k 0 q 3 = 0 := by
  have hd12 :
      (frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
        3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 +
        (frameCoords k 0 p 2 - frameCoords k 0 q 2) ^ 2 +
        3 * (frameCoords k 0 p 3 - frameCoords k 0 q 3) ^ 2 = 12 := by
    have hd2 : dist p q ^ 2 = 1 := by rw [hd]; norm_num
    rw [dist_eq_norm_sub, norm_sq_eq_four] at hd2
    simp only [PiLp.sub_apply] at hd2
    have hf1 := firstPlane_scaled_eq k p q
    have hf2 : (frameCoords k 0 p 2 - frameCoords k 0 q 2) ^ 2 +
        3 * (frameCoords k 0 p 3 - frameCoords k 0 q 3) ^ 2 =
        12 * ((p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2) := by
      rw [frameCoords_zero_2, frameCoords_zero_2, frameCoords_zero_3, frameCoords_zero_3]
      ring_nf; rw [root_sq]; ring
    linarith
  have hhull := admissible_subset_inEquilateralHull hK
  have hp1_le : (frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
      3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 ≤ 12 * (179 / 200) := by
    rw [firstPlane_scaled_eq]
    have h := cell_firstPlane_dist_sq_le k 0 j (hhull p hp) (hhull q hq) hpc hqc
    linarith
  exact unit_chord_antiparallel_algebra (scaledRadius_nonneg p) (scaledRadius_nonneg q)
    (frameCoords_zero_secondPlane_sq k p) (frameCoords_zero_secondPlane_sq k q)
    (antiparallel_scaled_dist_le hK hrot k hp hq) hd12 hp1_le

/-! ## Bridging `InEquilateralHull` and `cell k 0 j` to `InBalls3` and `InWeierstrassCell3` -/

private lemma inBalls3_of_hull {x : E} (hx : InEquilateralHull x) (k : Fin 3) (s : ℝ)
    (hs : s ^ 2 = scaledRadius x ^ 2) :
    InBalls3 ![frameCoords k 0 x 0, frameCoords k 0 x 1, s] := by
  have hrot : InEquilateralHull (rotFirstPlane (-k) x) := by
    refine ⟨?_, ?_⟩
    · rw [rotFirstPlane_norm]; exact hx.1
    · intro i
      have hc : contact false i = rotFirstPlane (-k) (contact false (i - (-k))) := by
        rw [rotFirstPlane_contact, sub_add_cancel]
      rw [hc, (rotFirstPlane (-k)).dist_eq]
      exact hx.2 (i - (-k))
  let y := rotFirstPlane (-k) x
  have hfy : frameCoords k 0 x = frameCoords 0 0 y := by
    simpa only [add_neg_cancel] using (frameCoords_rotFirstPlane k (-k) 0 x).symm
  have hy23 : y 2 = x 2 ∧ y 3 = x 3 := rotFirstPlane_secondPlane (-k) x
  have hs_xy : 3 * s ^ 2 = 12 * (y 2 ^ 2 + y 3 ^ 2) := by
    rw [hs, hy23.1, hy23.2]
    unfold scaledRadius
    have hnn : 0 ≤ x 2 ^ 2 + x 3 ^ 2 := by positivity
    calc 3 * (2 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) ^ 2
        = 12 * Real.sqrt (x 2 ^ 2 + x 3 ^ 2) ^ 2 := by ring
      _ = 12 * (x 2 ^ 2 + x 3 ^ 2) := by rw [Real.sq_sqrt hnn]
  have hf0 : frameCoords 0 0 y 0 = 2 * Real.sqrt 3 * y 0 := by simp [frameCoords]
  have hf1 : frameCoords 0 0 y 1 = 2 * y 1 := by simp [frameCoords]
  have hnorm : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1 / 3 := by
    have h := hrot.1; rwa [norm_sq_eq_four] at h
  have hd : ∀ i : Fin 3, dist y (contact false i) ^ 2 ≤ 1 := fun i => by
    have h1 := hrot.2 i; nlinarith [dist_nonneg (x := y) (y := contact false i)]
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  rw [dist_eq_norm_sub, norm_sq_eq_four] at hd0 hd1 hd2
  simp [contact] at hd0 hd1 hd2
  rw [hfy, hf0, hf1]
  change (2 * Real.sqrt 3 * y 0) ^ 2 + 3 * (2 * y 1) ^ 2 + 3 * s ^ 2 ≤ 4 ∧
    (2 * Real.sqrt 3 * y 0 - 2) ^ 2 + 3 * (2 * y 1) ^ 2 + 3 * s ^ 2 ≤ 12 ∧
    (2 * Real.sqrt 3 * y 0 + 1) ^ 2 + 3 * (2 * y 1 - 1) ^ 2 + 3 * s ^ 2 ≤ 12 ∧
    (2 * Real.sqrt 3 * y 0 + 1) ^ 2 + 3 * (2 * y 1 + 1) ^ 2 + 3 * s ^ 2 ≤ 12
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp1 : (2 * Real.sqrt 3 * y 0) ^ 2 + 3 * (2 * y 1) ^ 2 = 12 * (y 0 ^ 2 + y 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have hp1 : (2 * Real.sqrt 3 * y 0 - 2) ^ 2 + 3 * (2 * y 1) ^ 2 =
        12 * ((y 0 - Real.sqrt 3 / 3) ^ 2 + y 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have hp1 : (2 * Real.sqrt 3 * y 0 + 1) ^ 2 + 3 * (2 * y 1 - 1) ^ 2 =
        12 * ((y 0 - -(Real.sqrt 3 / 6)) ^ 2 + (y 1 - 1 / 2) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have hd1' : (y 0 - -(Real.sqrt 3 / 6)) ^ 2 + (y 1 - 1 / 2) ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1 := by
      convert hd1 using 3; ring
    linarith
  · have hp1 : (2 * Real.sqrt 3 * y 0 + 1) ^ 2 + 3 * (2 * y 1 + 1) ^ 2 =
        12 * ((y 0 - -(Real.sqrt 3 / 6)) ^ 2 + (y 1 + 1 / 2) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have hd2' : (y 0 - -(Real.sqrt 3 / 6)) ^ 2 + (y 1 + 1 / 2) ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1 := by
      convert hd2 using 3; ring
    linarith

private lemma exists_weierstrass_param {u2 u3 : ℝ} (hu : u2 ^ 2 + u3 ^ 2 = 1) (hu3 : 0 ≤ u3) :
    ∃ (isPosSgn : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      weierstrassU2 isPosSgn t = u2 ∧ weierstrassU3 t = u3 := by
  by_cases hu2 : 0 ≤ u2
  · have hden : 0 < 1 + u2 := by linarith
    let t : ℝ := u3 / (1 + u2)
    have ht0 : 0 ≤ t := div_nonneg hu3 (le_of_lt hden)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hden]
      have hsq : u3 ^ 2 ≤ (1 + u2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 + u2 - u3)]
    have h1pt : 1 + t ^ 2 = 2 / (1 + u2) := by
      dsimp only [t]
      field_simp [ne_of_gt hden]
      linarith
    refine ⟨true, t, ht0, ht1, ?_, ?_⟩
    · unfold weierstrassU2
      simp only [↓reduceIte, one_mul, h1pt]
      dsimp only [t]
      field_simp [ne_of_gt hden]
      linarith
    · unfold weierstrassU3
      rw [h1pt]
      dsimp only [t]
      field_simp [ne_of_gt hden]
  · have hu2_lt : u2 < 0 := lt_of_not_ge hu2
    have hden : 0 < 1 - u2 := by linarith
    let t : ℝ := u3 / (1 - u2)
    have ht0 : 0 ≤ t := div_nonneg hu3 (le_of_lt hden)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hden]
      have hsq : u3 ^ 2 ≤ (1 - u2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - u2 - u3)]
    have h1pt : 1 + t ^ 2 = 2 / (1 - u2) := by
      dsimp only [t]
      field_simp [ne_of_gt hden]
      linarith
    refine ⟨false, t, ht0, ht1, ?_, ?_⟩
    · unfold weierstrassU2
      simp only [Bool.false_eq_true, ↓reduceIte, h1pt]
      dsimp only [t]
      field_simp [ne_of_gt hden]
      linarith
    · unfold weierstrassU3
      rw [h1pt]
      dsimp only [t]
      field_simp [ne_of_gt hden]

private lemma score_apply_vals (k : Fin 3) (θ : ℝ) (x : E) :
    let y := frameCoords k θ x
    score k θ x 0 = -2 * y 0 + 4 * y 1 + y 2 ∧
    score k θ x 1 = -2 * y 0 - 4 * y 1 + y 2 ∧
    score k θ x 2 = y 0 - 2 * y 2 + 4 * y 3 ∧
    score k θ x 3 = y 0 - 2 * y 2 - 4 * y 3 ∧
    score k θ x 4 = 2 * y 0 + 2 * y 2 - 3 / 10 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma inWeierstrassCell3_of_cell_side_or_mid {k : Fin 3} {j : Fin 5}
    (hj : j = 0 ∨ j = 4) {x : E} (hxc : x ∈ cell k 0 j)
    {s u2 u3 : ℝ} {isPosSgn : Bool} {t : ℝ}
    (hu2 : weierstrassU2 isPosSgn t = u2) (hu3 : weierstrassU3 t = u3)
    (hc_eq : frameCoords k 0 x 2 = s * Real.sqrt 3 * u2)
    (hd_abs : |frameCoords k 0 x 3| = |s * u3|) :
    InWeierstrassCell3 j isPosSgn t ![frameCoords k 0 x 0, frameCoords k 0 x 1, s] := by
  intro other
  rw [hu2, hu3]
  have ⟨hs0, hs1, hs2, hs3, hs4⟩ := score_apply_vals k 0 x
  have h0 := hxc 0; have h1 := hxc 1; have h2 := hxc 2; have h3 := hxc 3; have h4 := hxc 4
  rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
  have hd_cases : frameCoords k 0 x 3 = s * u3 ∨ frameCoords k 0 x 3 = -(s * u3) :=
    abs_eq_abs.mp hd_abs
  have hz0 : (![frameCoords k 0 x 0, frameCoords k 0 x 1, s] : R3) 0 = frameCoords k 0 x 0 := rfl
  have hz1 : (![frameCoords k 0 x 0, frameCoords k 0 x 1, s] : R3) 1 = frameCoords k 0 x 1 := rfl
  have hz2 : (![frameCoords k 0 x 0, frameCoords k 0 x 1, s] : R3) 2 = s := rfl
  rw [hz0, hz1, hz2]
  rcases hj with rfl | rfl
  · rw [hs0] at h0 h1 h2 h3 h4
    fin_cases other <;> dsimp only [scoreRow10, Fin.val_zero, Fin.val_one, Fin.val_two] <;> push_cast
    · linarith
    · linarith
    · rcases hd_cases with hd_p | hd_n <;> linarith [hc_eq]
    · rcases hd_cases with hd_p | hd_n <;> linarith [hc_eq]
    · linarith [hc_eq]
  · rw [hs4] at h0 h1 h2 h3 h4
    fin_cases other <;> dsimp only [scoreRow10, Fin.val_zero, Fin.val_one, Fin.val_two] <;> push_cast
    · linarith [hc_eq]
    · linarith [hc_eq]
    · rcases hd_cases with hd_p | hd_n <;> linarith [hc_eq]
    · rcases hd_cases with hd_p | hd_n <;> linarith [hc_eq]
    · linarith

/-- Common Weierstrass extraction for any unit chord `(p, q)` in `cell k 0 j` (`j ∈ {0, 4}`). -/
private lemma unit_chord_weierstrass_lift {K : Set E} (hK : Admissible K)
    (hrot : PlaneTwoRotInvariant K) {k : Fin 3} {j : Fin 5} (hj : j = 0 ∨ j = 4)
    {p q : E} (hp : p ∈ K) (hq : q ∈ K) (hpc : p ∈ cell k 0 j) (hqc : q ∈ cell k 0 j)
    (hd : dist p q = 1) :
    let zPos : R3 := ![frameCoords k 0 p 0, frameCoords k 0 p 1, scaledRadius p]
    let zNeg : R3 := ![frameCoords k 0 q 0, frameCoords k 0 q 1, -scaledRadius q]
    distSq3 zPos zNeg = 1 ∧
    InBalls3 zPos ∧ InBalls3 zNeg ∧
    (0 ≤ zPos 2 ∧ zPos 2 ≤ 1) ∧ (-1 ≤ zNeg 2 ∧ zNeg 2 ≤ 0) ∧
    ∃ (isPosSgn : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      InWeierstrassCell3 j isPosSgn t zPos ∧ InWeierstrassCell3 j isPosSgn t zNeg := by
  dsimp only
  obtain ⟨hsum_pos, heq12, hanti_c, hanti_d⟩ :=
    unit_chord_antiparallel_eq hK hrot hp hq hpc hqc hd
  let z0 := frameCoords k 0 p 0; let z1 := frameCoords k 0 p 1
  let z2 := frameCoords k 0 p 2; let z3 := frameCoords k 0 p 3
  let w0 := frameCoords k 0 q 0; let w1 := frameCoords k 0 q 1
  let w2 := frameCoords k 0 q 2; let w3 := frameCoords k 0 q 3
  let Rp := scaledRadius p
  let Rq := scaledRadius q
  have hhull := admissible_subset_inEquilateralHull hK
  have hRp0 : 0 ≤ Rp := scaledRadius_nonneg p
  have hRq0 : 0 ≤ Rq := scaledRadius_nonneg q
  have hRp1 : Rp ≤ 1 := scaledRadius_le_one hK hrot hp
  have hRq1 : Rq ≤ 1 := scaledRadius_le_one hK hrot hq
  have hdist1 : distSq3 ![z0, z1, Rp] ![w0, w1, -Rq] = 1 := by
    change ((z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp - -Rq) ^ 2) / 12 = 1
    linarith [heq12]
  have hbP : InBalls3 ![z0, z1, Rp] := inBalls3_of_hull (hhull p hp) k Rp rfl
  have hbN : InBalls3 ![w0, w1, -Rq] := inBalls3_of_hull (hhull q hq) k (-Rq) (neg_sq Rq)
  have hs3_ne : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsum_ne : Rp + Rq ≠ 0 := ne_of_gt hsum_pos
  let u2 : ℝ := (z2 - w2) / (Real.sqrt 3 * (Rp + Rq))
  let u3_raw : ℝ := (z3 - w3) / (Rp + Rq)
  let u3 : ℝ := |u3_raw|
  have hz_sq : z2 ^ 2 + 3 * z3 ^ 2 = 3 * Rp ^ 2 := frameCoords_zero_secondPlane_sq k p
  have hw_sq : w2 ^ 2 + 3 * w3 ^ 2 = 3 * Rq ^ 2 := frameCoords_zero_secondPlane_sq k q
  have hanti_c' : Rq * z2 + Rp * w2 = 0 := hanti_c
  have hanti_d' : Rq * z3 + Rp * w3 = 0 := hanti_d
  have hz2_eq : z2 = Rp * Real.sqrt 3 * u2 := by
    dsimp only [u2]
    field_simp [hs3_ne, hsum_ne]
    linarith [hanti_c']
  have hw2_eq : w2 = (-Rq) * Real.sqrt 3 * u2 := by
    dsimp only [u2]
    field_simp [hs3_ne, hsum_ne]
    linarith [hanti_c']
  have hz3_raw : z3 = Rp * u3_raw := by
    dsimp only [u3_raw]
    field_simp [hsum_ne]
    linarith [hanti_d']
  have hw3_raw : w3 = (-Rq) * u3_raw := by
    dsimp only [u3_raw]
    field_simp [hsum_ne]
    linarith [hanti_d']
  have hu_circle : u2 ^ 2 + u3 ^ 2 = 1 := by
    have hdot : z2 * w2 + 3 * z3 * w3 = -(3 * Rp * Rq) := by
      have h1 : (Rp + Rq) * (z2 * w2 + 3 * z3 * w3 + 3 * Rp * Rq) = 0 := by
        calc (Rp + Rq) * (z2 * w2 + 3 * z3 * w3 + 3 * Rp * Rq)
            = z2 * (Rq * z2 + Rp * w2) + 3 * z3 * (Rq * z3 + Rp * w3) +
                w2 * (Rq * z2 + Rp * w2) + 3 * w3 * (Rq * z3 + Rp * w3) -
                Rq * (z2 ^ 2 + 3 * z3 ^ 2 - 3 * Rp ^ 2) -
                Rp * (w2 ^ 2 + 3 * w3 ^ 2 - 3 * Rq ^ 2) := by ring
          _ = 0 := by rw [hanti_c', hanti_d', hz_sq, hw_sq]; ring
      have h2 := (mul_eq_zero.mp h1).resolve_left hsum_ne
      linarith
    have hraw : u2 ^ 2 + u3_raw ^ 2 = 1 := by
      dsimp only [u2, u3_raw]
      field_simp [hs3_ne, hsum_ne]
      rw [root_sq]
      linarith [hz_sq, hw_sq, hdot]
    simpa [u3, sq_abs] using hraw
  obtain ⟨isPosSgn, t, ht0, ht1, hwu2, hwu3⟩ := exists_weierstrass_param hu_circle (abs_nonneg _)
  have hz3_abs : |z3| = |Rp * u3| := by
    rw [hz3_raw, abs_mul, abs_mul, abs_abs]
  have hw3_abs : |w3| = |(-Rq) * u3| := by
    rw [hw3_raw, abs_mul, abs_mul, abs_abs]
  have htP : 0 ≤ (![z0, z1, Rp] : R3) 2 ∧ (![z0, z1, Rp] : R3) 2 ≤ 1 := ⟨hRp0, hRp1⟩
  have htN : -1 ≤ (![w0, w1, -Rq] : R3) 2 ∧ (![w0, w1, -Rq] : R3) 2 ≤ 0 := by
    change -1 ≤ -Rq ∧ -Rq ≤ 0
    exact ⟨by linarith, by linarith⟩
  exact ⟨hdist1, hbP, hbN, htP, htN,
    isPosSgn, t, ht0, ht1,
    inWeierstrassCell3_of_cell_side_or_mid hj hpc hwu2 hwu3 hz2_eq hz3_abs,
    inWeierstrassCell3_of_cell_side_or_mid hj hqc hwu2 hwu3 hw2_eq hw3_abs⟩

/-! ## Exclusion of Cells `2`, `3`, and `4`, and Linear Separation in Cell `0` -/

private lemma no_unit_chord_cell_two_endpoint {z0 z1 z2 z3 w0 w1 Rp Rq : ℝ}
    (_hz_orig : z0 ^ 2 + 3 * z1 ^ 2 + 3 * Rp ^ 2 ≤ 4)
    (hw_orig : w0 ^ 2 + 3 * w1 ^ 2 + 3 * Rq ^ 2 ≤ 4)
    (hz_r : z2 ^ 2 + 3 * z3 ^ 2 = 3 * Rp ^ 2)
    (hz20 : 3 * z0 - 4 * z1 - 3 * z2 + 4 * z3 ≥ 0)
    (hz21 : 3 * z0 + 4 * z1 - 3 * z2 + 4 * z3 ≥ 0)
    (hz24 : -z0 - 4 * z2 + 4 * z3 + 3 / 10 ≥ 0)
    (hz3_zero : z3 = 0) (hz2_nn : 0 ≤ z2)
    (heq12 : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2 = 12) : False := by
  subst hz3_zero
  have hz0_ge : z2 ≤ z0 := by linarith
  have hz0_le : z0 ≤ 3 / 10 := by linarith
  have hz2_le : z2 ≤ 3 / 50 := by linarith
  have hz1_p1 : 0 ≤ (z1 + 9 / 40) * (9 / 40 - z1) :=
    mul_nonneg (by linarith) (by linarith)
  have hz1_id : (9 / 40 : ℝ) ^ 2 - z1 ^ 2 = (z1 + 9 / 40) * (9 / 40 - z1) := by ring
  have hz0_sq : z0 ^ 2 ≤ (3 / 10) ^ 2 := by
    have h1 : 0 ≤ (z0 + 3 / 10) * (3 / 10 - z0) := mul_nonneg (by linarith) (by linarith)
    have h2 : (3 / 10 : ℝ) ^ 2 - z0 ^ 2 = (z0 + 3 / 10) * (3 / 10 - z0) := by ring
    linarith
  have hz2_sq : z2 ^ 2 ≤ (3 / 50) ^ 2 := by
    have h1 : 0 ≤ (z2 + 3 / 50) * (3 / 50 - z2) := mul_nonneg (by linarith) (by linarith)
    have h2 : (3 / 50 : ℝ) ^ 2 - z2 ^ 2 = (z2 + 3 / 50) * (3 / 50 - z2) := by ring
    linarith
  have hRp_sq : 3 * Rp ^ 2 ≤ (3 / 50) ^ 2 := by linarith [hz_r, hz2_sq]
  have hsmall : z0 ^ 2 + 3 * z1 ^ 2 + 3 * Rp ^ 2 ≤ 1 / 4 := by
    linarith [hz1_p1, hz1_id, hz0_sq, hRp_sq]
  have hid : 12 * (z0 ^ 2 + 3 * z1 ^ 2 + 3 * Rp ^ 2) +
      4 * (w0 ^ 2 + 3 * w1 ^ 2 + 3 * Rq ^ 2) -
      3 * ((z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2) =
      (3 * z0 + w0) ^ 2 + 3 * (3 * z1 + w1) ^ 2 + 3 * (3 * Rp - Rq) ^ 2 := by ring
  linarith [hid, sq_nonneg (3 * z0 + w0), sq_nonneg (3 * z1 + w1),
    sq_nonneg (3 * Rp - Rq), hsmall, hw_orig, heq12]

private lemma cell_two_algebra
    {z0 z1 z2 z3 w0 w1 w2 w3 Rp Rq : ℝ}
    (hRp0 : 0 ≤ Rp) (hRq0 : 0 ≤ Rq)
    (hz_orig : z0 ^ 2 + 3 * z1 ^ 2 + 3 * Rp ^ 2 ≤ 4)
    (hw_orig : w0 ^ 2 + 3 * w1 ^ 2 + 3 * Rq ^ 2 ≤ 4)
    (hz_r : z2 ^ 2 + 3 * z3 ^ 2 = 3 * Rp ^ 2)
    (hw_r : w2 ^ 2 + 3 * w3 ^ 2 = 3 * Rq ^ 2)
    (hz3_nn : 0 ≤ z3) (hw3_nn : 0 ≤ w3)
    (hz20 : 3 * z0 - 4 * z1 - 3 * z2 + 4 * z3 ≥ 0)
    (hz21 : 3 * z0 + 4 * z1 - 3 * z2 + 4 * z3 ≥ 0)
    (hz24 : -z0 - 4 * z2 + 4 * z3 + 3 / 10 ≥ 0)
    (hw20 : 3 * w0 - 4 * w1 - 3 * w2 + 4 * w3 ≥ 0)
    (hw21 : 3 * w0 + 4 * w1 - 3 * w2 + 4 * w3 ≥ 0)
    (hw24 : -w0 - 4 * w2 + 4 * w3 + 3 / 10 ≥ 0)
    (heq12 : (z0 - w0) ^ 2 + 3 * (z1 - w1) ^ 2 + 3 * (Rp + Rq) ^ 2 = 12)
    (hanti_c : Rq * z2 + Rp * w2 = 0)
    (hanti_d : Rq * z3 + Rp * w3 = 0) : False := by
  by_cases hRp_z : Rp = 0
  · have hz23 : z2 ^ 2 + 3 * z3 ^ 2 = 0 := by rw [hz_r, hRp_z]; ring
    have hz2 : z2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z3, hz23]) (sq_nonneg _))
    have hz3 : z3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg z2, hz23]) (sq_nonneg _))
    exact no_unit_chord_cell_two_endpoint hz_orig hw_orig hz_r hz20 hz21 hz24 hz3
      (by linarith) heq12
  · by_cases hRq_z : Rq = 0
    · have hw23 : w2 ^ 2 + 3 * w3 ^ 2 = 0 := by rw [hw_r, hRq_z]; ring
      have hw2 : w2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg w3, hw23]) (sq_nonneg _))
      have hw3 : w3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg w2, hw23]) (sq_nonneg _))
      have heq12' : (w0 - z0) ^ 2 + 3 * (w1 - z1) ^ 2 + 3 * (Rq + Rp) ^ 2 = 12 := by linarith
      exact no_unit_chord_cell_two_endpoint hw_orig hz_orig hw_r hw20 hw21 hw24 hw3
        (by linarith) heq12'
    · have hRp_pos : 0 < Rp := lt_of_le_of_ne hRp0 (Ne.symm hRp_z)
      have hRq_pos : 0 < Rq := lt_of_le_of_ne hRq0 (Ne.symm hRq_z)
      have h1 : 0 ≤ Rq * z3 := mul_nonneg hRq0 hz3_nn
      have h2 : 0 ≤ Rp * w3 := mul_nonneg hRp0 hw3_nn
      have hz3 : z3 = 0 := (mul_eq_zero.mp (by linarith : Rq * z3 = 0)).resolve_left hRq_z
      have hw3 : w3 = 0 := (mul_eq_zero.mp (by linarith : Rp * w3 = 0)).resolve_left hRp_z
      rcases le_total 0 z2 with hz2_nn | hz2_np
      · exact no_unit_chord_cell_two_endpoint hz_orig hw_orig hz_r hz20 hz21 hz24 hz3 hz2_nn heq12
      · have h3 : Rq * z2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hRq0 hz2_np
        have hw2_nn : 0 ≤ w2 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ Rp * w2) hRp_pos
        have heq12' : (w0 - z0) ^ 2 + 3 * (w1 - z1) ^ 2 + 3 * (Rq + Rp) ^ 2 = 12 := by linarith
        exact no_unit_chord_cell_two_endpoint hw_orig hz_orig hw_r hw20 hw21 hw24 hw3 hw2_nn heq12'

theorem no_unit_chord_cell_two {K : Set E} (hK : Admissible K) (hrot : PlaneTwoRotInvariant K)
    (k : Fin 3) {p q : E} (hp : p ∈ K) (hq : q ∈ K)
    (hpc : p ∈ cell k 0 2) (hqc : q ∈ cell k 0 2) (hd : dist p q = 1) : False := by
  obtain ⟨_, heq12, hanti_c, hanti_d⟩ :=
    unit_chord_antiparallel_eq hK hrot hp hq hpc hqc hd
  have hhull := admissible_subset_inEquilateralHull hK
  have hz_orig : frameCoords k 0 p 0 ^ 2 + 3 * frameCoords k 0 p 1 ^ 2 + 3 * scaledRadius p ^ 2 ≤ 4 :=
    (inBalls3_of_hull (hhull p hp) k (scaledRadius p) rfl).1
  have hw_orig : frameCoords k 0 q 0 ^ 2 + 3 * frameCoords k 0 q 1 ^ 2 + 3 * scaledRadius q ^ 2 ≤ 4 :=
    (inBalls3_of_hull (hhull q hq) k (scaledRadius q) rfl).1
  have hwalls : ∀ {u : E} (huc : u ∈ cell k 0 2),
      0 ≤ frameCoords k 0 u 3 ∧
      3 * frameCoords k 0 u 0 - 4 * frameCoords k 0 u 1 - 3 * frameCoords k 0 u 2 +
        4 * frameCoords k 0 u 3 ≥ 0 ∧
      3 * frameCoords k 0 u 0 + 4 * frameCoords k 0 u 1 - 3 * frameCoords k 0 u 2 +
        4 * frameCoords k 0 u 3 ≥ 0 ∧
      -frameCoords k 0 u 0 - 4 * frameCoords k 0 u 2 + 4 * frameCoords k 0 u 3 + 3 / 10 ≥ 0 := by
    intro u huc
    have ⟨hs0, hs1, hs2, hs3, hs4⟩ := score_apply_vals k 0 u
    have h0 := huc 0; have h1 := huc 1; have h3 := huc 3; have h4 := huc 4
    rw [hs0, hs2] at h0; rw [hs1, hs2] at h1; rw [hs3, hs2] at h3; rw [hs4, hs2] at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hz3_nn, hz20, hz21, hz24⟩ := hwalls hpc
  obtain ⟨hw3_nn, hw20, hw21, hw24⟩ := hwalls hqc
  exact cell_two_algebra (scaledRadius_nonneg p) (scaledRadius_nonneg q)
    hz_orig hw_orig (frameCoords_zero_secondPlane_sq k p) (frameCoords_zero_secondPlane_sq k q)
    hz3_nn hw3_nn hz20 hz21 hz24 hw20 hw21 hw24 heq12 hanti_c hanti_d

theorem no_unit_chord_cell_three {K : Set E} (hK : Admissible K) (hrot : PlaneTwoRotInvariant K)
    (k : Fin 3) {p q : E} (hp : p ∈ K) (hq : q ∈ K)
    (hpc : p ∈ cell k 0 3) (hqc : q ∈ cell k 0 3) (hd : dist p q = 1) : False := by
  let refl3 : E → E := fun x => mk4 (x 0) (x 1) (x 2) (-x 3)
  have hrefl_inv : ∀ x, refl3 (refl3 x) = x := fun x => by
    ext j; fin_cases j <;> simp [refl3]
  have hrefl_dist : ∀ x y, dist (refl3 x) (refl3 y) = dist x y := fun x y => by
    have hsq : dist (refl3 x) (refl3 y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
      simp only [refl3, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  let iso3 : E ≃ᵢ E :=
    { toEquiv := ⟨refl3, refl3, hrefl_inv, hrefl_inv⟩
      isometry_toFun := Isometry.of_dist_eq hrefl_dist }
  have hadm3 : Admissible (iso3 '' K) := by
    refine ⟨hK.1.image iso3.continuous, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hK.2.1 hx hy ha hb hab, ?_⟩
      ext j; fin_cases j <;> (simp [iso3, refl3]; try ring)
    · rintro _ ⟨x, hx, rfl⟩
      have h0 : iso3 0 = 0 := by ext j; fin_cases j <;> simp [iso3, refl3]
      have hn : ‖iso3 x‖ = ‖x‖ := by
        have h := iso3.dist_eq x 0; rwa [dist_zero_right, h0, dist_zero_right] at h
      rw [hn]; exact hK.2.2.1 x hx
    · intro i
      refine ⟨contact false i, hK.2.2.2.1 i, ?_⟩
      ext j; fin_cases i <;> fin_cases j <;> simp [iso3, refl3, contact]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [iso3.dist_eq]; exact hK.2.2.2.2 x hx y hy
  have hrot3 : PlaneTwoRotInvariant (iso3 '' K) := by
    rintro _ ⟨x, hx, rfl⟩ φ
    refine ⟨rotSecondPlane (-φ) x, hrot x hx (-φ), ?_⟩
    ext j; fin_cases j <;> (simp [iso3, refl3, rotSecondPlaneFun, Real.cos_neg, Real.sin_neg]; try ring)
  have hcell2 : ∀ {u : E}, u ∈ cell k 0 3 → iso3 u ∈ cell k 0 2 := by
    intro u huc j'
    let perm : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
    have hsc : ∀ l : Fin 5, score k 0 (iso3 u) l = score k 0 u (perm l) := by
      intro l; fin_cases l <;> (simp [perm, score, frameCoords, iso3, refl3]; try ring)
    rw [hsc j', hsc 2]
    exact huc (perm j')
  exact no_unit_chord_cell_two hadm3 hrot3 k ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    (hcell2 hpc) (hcell2 hqc) (by rw [iso3.dist_eq]; exact hd)

private lemma swap_inWeierstrassCell3_neg_to_pos {j : Fin 5} (hj : j = 0 ∨ j = 4)
    {t a b r : ℝ} (h : InWeierstrassCell3 j false t ![a, b, r]) :
    InWeierstrassCell3 j true t ![a, b, -r] := by
  intro other
  let swap23 : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
  have ho := h (swap23 other)
  have hw : weierstrassU2 false t = -weierstrassU2 true t := by
    unfold weierstrassU2; simp; ring
  have hr0 : (![a, b, r] : R3) 0 = a := rfl
  have hr1 : (![a, b, r] : R3) 1 = b := rfl
  have hr2 : (![a, b, r] : R3) 2 = r := rfl
  have hn0 : (![a, b, -r] : R3) 0 = a := rfl
  have hn1 : (![a, b, -r] : R3) 1 = b := rfl
  have hn2 : (![a, b, -r] : R3) 2 = -r := rfl
  rw [hr0, hr1, hr2, hw] at ho
  rw [hn0, hn1, hn2]
  rcases hj with rfl | rfl <;> fin_cases other <;>
    (simp only [swap23, scoreRow10] at ho ⊢
     norm_num at ho ⊢
     try linarith)

theorem no_unit_chord_cell_four {K : Set E} (hK : Admissible K) (hrot : PlaneTwoRotInvariant K)
    (k : Fin 3) {p q : E} (hp : p ∈ K) (hq : q ∈ K)
    (hpc : p ∈ cell k 0 4) (hqc : q ∈ cell k 0 4) (hd : dist p q = 1) : False := by
  obtain ⟨hd1, hbP, hbN, htP, htN, isPosSgn, t, ht0, ht1, hcP, hcN⟩ :=
    unit_chord_weierstrass_lift hK hrot (Or.inr rfl) hp hq hpc hqc hd
  have hRp0 : 0 ≤ scaledRadius p := scaledRadius_nonneg p
  have hRp1 : scaledRadius p ≤ 1 := scaledRadius_le_one hK hrot hp
  have hRq0 : 0 ≤ scaledRadius q := scaledRadius_nonneg q
  have hRq1 : scaledRadius q ≤ 1 := scaledRadius_le_one hK hrot hq
  cases isPosSgn
  · let zPos' : R3 := ![frameCoords k 0 q 0, frameCoords k 0 q 1, scaledRadius q]
    let zNeg' : R3 := ![frameCoords k 0 p 0, frameCoords k 0 p 1, -scaledRadius p]
    have hbP' : InBalls3 zPos' :=
      inBalls3_of_hull (admissible_subset_inEquilateralHull hK q hq) k (scaledRadius q) rfl
    have hbN' : InBalls3 zNeg' :=
      inBalls3_of_hull (admissible_subset_inEquilateralHull hK p hp) k (-scaledRadius p) (neg_sq _)
    have hcP' : InWeierstrassCell3 4 true t zPos' := by
      simpa [zPos'] using swap_inWeierstrassCell3_neg_to_pos (Or.inr rfl) hcN
    have hcN' : InWeierstrassCell3 4 true t zNeg' :=
      swap_inWeierstrassCell3_neg_to_pos (Or.inr rfl) hcP
    have htP' : 0 ≤ zPos' 2 ∧ zPos' 2 ≤ 1 := ⟨hRq0, hRq1⟩
    have htN' : -1 ≤ zNeg' 2 ∧ zNeg' 2 ≤ 0 := by
      change -1 ≤ -scaledRadius p ∧ -scaledRadius p ≤ 0
      exact ⟨by linarith, by linarith⟩
    have hle := bipBoxesCover_sound c4Pos_cover_checked
      (by simpa using ht0) (by simpa using ht1) hbP' hbN' hcP' hcN' htP' htN' trivial trivial
    have hsym : distSq3 zPos' zNeg' = distSq3
        ![frameCoords k 0 p 0, frameCoords k 0 p 1, scaledRadius p]
        ![frameCoords k 0 q 0, frameCoords k 0 q 1, -scaledRadius q] := by
      change ((frameCoords k 0 q 0 - frameCoords k 0 p 0) ^ 2 +
          3 * (frameCoords k 0 q 1 - frameCoords k 0 p 1) ^ 2 +
          3 * (scaledRadius q - -scaledRadius p) ^ 2) / 12 =
        ((frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
          3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 +
          3 * (scaledRadius p - -scaledRadius q) ^ 2) / 12
      ring
    linarith
  · have hle := bipBoxesCover_sound c4Pos_cover_checked
      (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN trivial trivial
    linarith

private lemma cell_zero_blocking_chord_bounds {K : Set E} (hK : Admissible K)
    (hrot : PlaneTwoRotInvariant K) {k : Fin 3} {p q : E}
    (hp : p ∈ K) (hq : q ∈ K) (hpc : p ∈ cell k 0 0) (hqc : q ∈ cell k 0 0)
    (hd : dist p q = 1) (hord : frameCoords k 0 q 0 ≤ frameCoords k 0 p 0) :
    frameCoords k 0 q 0 < -4 / 5 ∧
    -frameCoords k 0 p 0 + 7 * frameCoords k 0 p 1 + 11 * scaledRadius p > 53 / 4 ∧
    -4 * frameCoords k 0 q 0 + 2 * frameCoords k 0 q 1 + 11 * scaledRadius q > 263 / 20 := by
  obtain ⟨hd1, hbP, hbN, htP, htN, isPosSgn, t, ht0, ht1, hcP, hcN⟩ :=
    unit_chord_weierstrass_lift hK hrot (Or.inl rfl) hp hq hpc hqc hd
  have hRp0 : 0 ≤ scaledRadius p := scaledRadius_nonneg p
  have hRp1 : scaledRadius p ≤ 1 := scaledRadius_le_one hK hrot hp
  have hRq0 : 0 ≤ scaledRadius q := scaledRadius_nonneg q
  have hRq1 : scaledRadius q ≤ 1 := scaledRadius_le_one hK hrot hq
  let zPos : R3 := ![frameCoords k 0 p 0, frameCoords k 0 p 1, scaledRadius p]
  let zNeg : R3 := ![frameCoords k 0 q 0, frameCoords k 0 q 1, -scaledRadius q]
  have hzP0 : zPos 0 = frameCoords k 0 p 0 := rfl
  have hzP1 : zPos 1 = frameCoords k 0 p 1 := rfl
  have hzP2 : zPos 2 = scaledRadius p := rfl
  have hzN0 : zNeg 0 = frameCoords k 0 q 0 := rfl
  have hzN1 : zNeg 1 = frameCoords k 0 q 1 := rfl
  have hzN2 : zNeg 2 = -scaledRadius q := rfl
  -- Step 1: `frameCoords k 0 q 0 < -4 / 5` via `s1Pos_cover_checked`
  have haq_lt : frameCoords k 0 q 0 < -4 / 5 := by
    by_contra hge
    push Not at hge
    have hap_ge : -4 / 5 ≤ frameCoords k 0 p 0 := le_trans hge hord
    cases isPosSgn
    · let zPos' : R3 := ![frameCoords k 0 q 0, frameCoords k 0 q 1, scaledRadius q]
      let zNeg' : R3 := ![frameCoords k 0 p 0, frameCoords k 0 p 1, -scaledRadius p]
      have hbP' : InBalls3 zPos' :=
        inBalls3_of_hull (admissible_subset_inEquilateralHull hK q hq) k (scaledRadius q) rfl
      have hbN' : InBalls3 zNeg' :=
        inBalls3_of_hull (admissible_subset_inEquilateralHull hK p hp) k (-scaledRadius p) (neg_sq _)
      have hcP' : InWeierstrassCell3 0 true t zPos' := by
        simpa [zPos'] using swap_inWeierstrassCell3_neg_to_pos (Or.inl rfl) hcN
      have hcN' : InWeierstrassCell3 0 true t zNeg' :=
        swap_inWeierstrassCell3_neg_to_pos (Or.inl rfl) hcP
      have htP' : 0 ≤ zPos' 2 ∧ zPos' 2 ≤ 1 := ⟨hRq0, hRq1⟩
      have htN' : -1 ≤ zNeg' 2 ∧ zNeg' 2 ≤ 0 := by
        change -1 ≤ -scaledRadius p ∧ -scaledRadius p ≤ 0
        exact ⟨by linarith, by linarith⟩
      have heP' : SuiteExtraPos 1 zPos' := by
        change -5 * frameCoords k 0 q 0 ≤ 4; linarith
      have heN' : SuiteExtraNeg 1 zNeg' := by
        change -5 * frameCoords k 0 p 0 ≤ 4; linarith
      have hle := bipBoxesCover_sound s1Pos_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP' hbN' hcP' hcN' htP' htN' heP' heN'
      have hsym : distSq3 zPos' zNeg' = distSq3 zPos zNeg := by
        change ((frameCoords k 0 q 0 - frameCoords k 0 p 0) ^ 2 +
            3 * (frameCoords k 0 q 1 - frameCoords k 0 p 1) ^ 2 +
            3 * (scaledRadius q - -scaledRadius p) ^ 2) / 12 =
          ((frameCoords k 0 p 0 - frameCoords k 0 q 0) ^ 2 +
            3 * (frameCoords k 0 p 1 - frameCoords k 0 q 1) ^ 2 +
            3 * (scaledRadius p - -scaledRadius q) ^ 2) / 12
        ring
      change distSq3 zPos zNeg = 1 at hd1
      linarith
    · have heP : SuiteExtraPos 1 zPos := by
        change -5 * frameCoords k 0 p 0 ≤ 4; linarith
      have heN : SuiteExtraNeg 1 zNeg := by
        change -5 * frameCoords k 0 q 0 ≤ 4; linarith
      have hle := bipBoxesCover_sound s1Pos_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN heP heN
      change distSq3 zPos zNeg = 1 at hd1
      linarith
  -- Step 2: `-a_p + 7 b_p + 11 R_p > 53 / 4` via `s2pPos_cover_checked` / `s2pNeg_cover_checked`
  have hLp : -frameCoords k 0 p 0 + 7 * frameCoords k 0 p 1 + 11 * scaledRadius p > 53 / 4 := by
    by_contra hle_p
    push Not at hle_p
    change distSq3 zPos zNeg = 1 at hd1
    cases isPosSgn
    · have heP : SuiteExtraPos 3 zPos := by
        change -4 * zPos 0 + 28 * zPos 1 + 44 * zPos 2 ≤ 53
        rw [hzP0, hzP1, hzP2]; linarith
      have heN : SuiteExtraNeg 3 zNeg := by
        change 5 * zNeg 0 ≤ -4
        rw [hzN0]; linarith
      have hle := bipBoxesCover_sound s2pNeg_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN heP heN
      linarith
    · have heP : SuiteExtraPos 2 zPos := by
        change -4 * zPos 0 + 28 * zPos 1 + 44 * zPos 2 ≤ 53
        rw [hzP0, hzP1, hzP2]; linarith
      have heN : SuiteExtraNeg 2 zNeg := by
        change 5 * zNeg 0 ≤ -4
        rw [hzN0]; linarith
      have hle := bipBoxesCover_sound s2pPos_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN heP heN
      linarith
  -- Step 3: `-4 a_q + 2 b_q + 11 R_q > 263 / 20` via `s2qPos_cover_checked` / `s2qNeg_cover_checked`
  have hLq : -4 * frameCoords k 0 q 0 + 2 * frameCoords k 0 q 1 + 11 * scaledRadius q > 263 / 20 := by
    by_contra hle_q
    push Not at hle_q
    change distSq3 zPos zNeg = 1 at hd1
    cases isPosSgn
    · have heN : SuiteExtraNeg 5 zNeg := by
        change 5 * zNeg 0 ≤ -4 ∧ -80 * zNeg 0 + 40 * zNeg 1 - 220 * zNeg 2 ≤ 263
        rw [hzN0, hzN1, hzN2]; exact ⟨by linarith, by linarith⟩
      have hle := bipBoxesCover_sound s2qNeg_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN trivial heN
      linarith
    · have heN : SuiteExtraNeg 4 zNeg := by
        change 5 * zNeg 0 ≤ -4 ∧ -80 * zNeg 0 + 40 * zNeg 1 - 220 * zNeg 2 ≤ 263
        rw [hzN0, hzN1, hzN2]; exact ⟨by linarith, by linarith⟩
      have hle := bipBoxesCover_sound s2qPos_cover_checked
        (by simpa using ht0) (by simpa using ht1) hbP hbN hcP hcN htP htN trivial heN
      linarith
  exact ⟨haq_lt, hLp, hLq⟩

private lemma not_both_cell_zero_at_zero_and_two {K : Set E} (hK : Admissible K)
    (hrot : PlaneTwoRotInvariant K)
    {p0 q0 p2 q2 : E}
    (hp0 : p0 ∈ K) (hq0 : q0 ∈ K) (hp0c : p0 ∈ cell 0 0 0) (hq0c : q0 ∈ cell 0 0 0)
    (hd0 : dist p0 q0 = 1)
    (hp2 : p2 ∈ K) (hq2 : q2 ∈ K) (hp2c : p2 ∈ cell 2 0 0) (hq2c : q2 ∈ cell 2 0 0)
    (hd2 : dist p2 q2 = 1) : False := by
  have h0_ord : ∃ u0 ∈ K, ∃ v0 ∈ K,
      u0 ∈ cell 0 0 0 ∧ v0 ∈ cell 0 0 0 ∧ dist u0 v0 = 1 ∧
      frameCoords 0 0 v0 0 ≤ frameCoords 0 0 u0 0 := by
    rcases le_total (frameCoords 0 0 q0 0) (frameCoords 0 0 p0 0) with h | h
    · exact ⟨p0, hp0, q0, hq0, hp0c, hq0c, hd0, h⟩
    · exact ⟨q0, hq0, p0, hp0, hq0c, hp0c, by rwa [dist_comm], h⟩
  have h2_ord : ∃ u2 ∈ K, ∃ v2 ∈ K,
      u2 ∈ cell 2 0 0 ∧ v2 ∈ cell 2 0 0 ∧ dist u2 v2 = 1 ∧
      frameCoords 2 0 v2 0 ≤ frameCoords 2 0 u2 0 := by
    rcases le_total (frameCoords 2 0 q2 0) (frameCoords 2 0 p2 0) with h | h
    · exact ⟨p2, hp2, q2, hq2, hp2c, hq2c, hd2, h⟩
    · exact ⟨q2, hq2, p2, hp2, hq2c, hp2c, by rwa [dist_comm], h⟩
  obtain ⟨u0, hu0, v0, hv0, u0c, v0c, hdu0, hord0⟩ := h0_ord
  obtain ⟨u2, hu2, v2, hv2, u2c, v2c, hdu2, hord2⟩ := h2_ord
  have ⟨_, _, hLq0⟩ := cell_zero_blocking_chord_bounds hK hrot hu0 hv0 u0c v0c hdu0 hord0
  have ⟨_, hLp2, _⟩ := cell_zero_blocking_chord_bounds hK hrot hu2 hv2 u2c v2c hdu2 hord2
  have hcos2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * Real.pi * 2 / 3) = -Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  have hf2_0 : frameCoords 2 0 u2 0 = (-frameCoords 0 0 u2 0 - 3 * frameCoords 0 0 u2 1) / 2 := by
    simp only [frameCoords, Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero,
      mul_zero, zero_div, Real.cos_zero, Real.sin_zero, hcos2, hsin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; rw [root_sq]; ring
  have hf2_1 : frameCoords 2 0 u2 1 = (frameCoords 0 0 u2 0 - frameCoords 0 0 u2 1) / 2 := by
    simp only [frameCoords, Fin.val_two, Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero,
      mul_zero, zero_div, Real.cos_zero, Real.sin_zero, hcos2, hsin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hLp2_global :
      4 * frameCoords 0 0 u2 0 - 2 * frameCoords 0 0 u2 1 + 11 * scaledRadius u2 > 53 / 4 := by
    rw [hf2_0, hf2_1] at hLp2
    linarith
  let X : ℝ := frameCoords 0 0 u2 0 - frameCoords 0 0 v0 0
  let Y : ℝ := frameCoords 0 0 u2 1 - frameCoords 0 0 v0 1
  let Z : ℝ := scaledRadius u2 + scaledRadius v0
  have hlin_sum : 4 * X - 2 * Y + 11 * Z > 132 / 5 := by
    dsimp only [X, Y, Z]; linarith
  have hap_le : X ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2 ≤ 12 :=
    antiparallel_scaled_dist_le hK hrot 0 hu2 hv0
  have hlagrange :
      173 * (X ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2) - 3 * (4 * X - 2 * Y + 11 * Z) ^ 2 =
        (2 * X + 12 * Y) ^ 2 + (11 * X - 12 * Z) ^ 2 + 3 * (11 * Y + 2 * Z) ^ 2 := by
    ring
  nlinarith [sq_nonneg (2 * X + 12 * Y), sq_nonneg (11 * X - 12 * Z),
    sq_nonneg (11 * Y + 2 * Z), hlin_sum, hap_le, hlagrange]

/-! ## First-Plane `x₁`-Reflection and Full Three-Contact Adaptive-Frame Theorem -/

private def reflFirstPlaneFun (x : E) : E :=
  mk4 (x 0) (-x 1) (x 2) (x 3)

private lemma reflFirstPlaneFun_inv (x : E) : reflFirstPlaneFun (reflFirstPlaneFun x) = x := by
  ext j; fin_cases j <;> simp [reflFirstPlaneFun]

private lemma reflFirstPlaneFun_dist (x y : E) :
    dist (reflFirstPlaneFun x) (reflFirstPlaneFun y) = dist x y := by
  have hsq : dist (reflFirstPlaneFun x) (reflFirstPlaneFun y) ^ 2 = dist x y ^ 2 := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
    simp only [reflFirstPlaneFun, PiLp.sub_apply, mk4_0, mk4_1, mk4_2, mk4_3]; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private def reflFirstPlane : E ≃ᵢ E where
  toEquiv := ⟨reflFirstPlaneFun, reflFirstPlaneFun, reflFirstPlaneFun_inv, reflFirstPlaneFun_inv⟩
  isometry_toFun := Isometry.of_dist_eq reflFirstPlaneFun_dist

private lemma admissible_image_reflFirstPlane {K : Set E} (hK : Admissible K) :
    Admissible (reflFirstPlane '' K) := by
  refine ⟨hK.1.image reflFirstPlane.continuous, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.2.1 hx hy ha hb hab, ?_⟩
    ext j; fin_cases j <;> (simp [reflFirstPlane, reflFirstPlaneFun]; try ring)
  · rintro _ ⟨x, hx, rfl⟩
    have h0 : reflFirstPlane 0 = 0 := by ext j; fin_cases j <;> simp [reflFirstPlane, reflFirstPlaneFun]
    have hn : ‖reflFirstPlane x‖ = ‖x‖ := by
      have h := reflFirstPlane.dist_eq x 0; rwa [dist_zero_right, h0, dist_zero_right] at h
    rw [hn]; exact hK.2.2.1 x hx
  · intro i
    fin_cases i
    · refine ⟨contact false 0, hK.2.2.2.1 0, ?_⟩
      ext j; fin_cases j <;> simp [reflFirstPlane, reflFirstPlaneFun, contact]
    · refine ⟨contact false 2, hK.2.2.2.1 2, ?_⟩
      ext j; fin_cases j <;> (simp [reflFirstPlane, reflFirstPlaneFun, contact]; try ring)
    · refine ⟨contact false 1, hK.2.2.2.1 1, ?_⟩
      ext j; fin_cases j <;> (simp [reflFirstPlane, reflFirstPlaneFun, contact]; try ring)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [reflFirstPlane.dist_eq]; exact hK.2.2.2.2 x hx y hy

private lemma planeTwoRotInvariant_image_reflFirstPlane {K : Set E}
    (hrot : PlaneTwoRotInvariant K) : PlaneTwoRotInvariant (reflFirstPlane '' K) := by
  rintro _ ⟨x, hx, rfl⟩ φ
  refine ⟨rotSecondPlane φ x, hrot x hx φ, ?_⟩
  ext j; fin_cases j <;> simp [reflFirstPlane, reflFirstPlaneFun, rotSecondPlaneFun]

private lemma planeTwoRotInvariant_image_rotFirstPlane {K : Set E} (m : Fin 3)
    (hrot : PlaneTwoRotInvariant K) : PlaneTwoRotInvariant (rotFirstPlane m '' K) := by
  rintro _ ⟨x, hx, rfl⟩ φ
  refine ⟨rotSecondPlane φ x, hrot x hx φ, ?_⟩
  let u : E := rotFirstPlane m (rotSecondPlane φ x)
  let v : E := rotSecondPlane φ (rotFirstPlane m x)
  change u = v
  have hu_fc : frameCoords 0 0 u = frameCoords (-m) 0 (rotSecondPlane φ x) := by
    have h := frameCoords_rotFirstPlane (-m) m 0 (rotSecondPlane φ x)
    rw [neg_add_cancel] at h
    exact h
  have hx_fc : frameCoords 0 0 (rotFirstPlane m x) = frameCoords (-m) 0 x := by
    have h := frameCoords_rotFirstPlane (-m) m 0 x
    rw [neg_add_cancel] at h
    exact h
  have hfc0 : frameCoords (-m) 0 (rotSecondPlane φ x) 0 = frameCoords (-m) 0 x 0 := by
    simp [frameCoords, rotSecondPlaneFun]
  have hfc1 : frameCoords (-m) 0 (rotSecondPlane φ x) 1 = frameCoords (-m) 0 x 1 := by
    simp [frameCoords, rotSecondPlaneFun]
  have hs3_ne : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hu23 := rotFirstPlane_secondPlane m (rotSecondPlane φ x)
  have hx23 := rotFirstPlane_secondPlane m x
  ext j; fin_cases j
  · change u 0 = v 0
    have h0 : frameCoords 0 0 u 0 = frameCoords 0 0 (rotFirstPlane m x) 0 := by
      rw [hu_fc, hfc0, ← hx_fc]
    simp only [frameCoords, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Real.cos_zero, Real.sin_zero, Matrix.cons_val_zero] at h0
    have hv0 : v 0 = (rotFirstPlane m x) 0 := by simp [v, rotSecondPlaneFun]
    rw [hv0]
    exact mul_left_cancel₀ hs3_ne (by linarith)
  · change u 1 = v 1
    have h1 : frameCoords 0 0 u 1 = frameCoords 0 0 (rotFirstPlane m x) 1 := by
      rw [hu_fc, hfc1, ← hx_fc]
    simp only [frameCoords, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Real.cos_zero, Real.sin_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hv1 : v 1 = (rotFirstPlane m x) 1 := by simp [v, rotSecondPlaneFun]
    rw [hv1]; linarith
  · change u 2 = v 2
    have hv2 : v 2 = (rotSecondPlane φ x) 2 := by
      simp only [v, rotSecondPlane_apply, rotSecondPlaneFun, mk4_2, hx23.1, hx23.2]
    exact hu23.1.trans hv2.symm
  · change u 3 = v 3
    have hv3 : v 3 = (rotSecondPlane φ x) 3 := by
      simp only [v, rotSecondPlane_apply, rotSecondPlaneFun, mk4_3, hx23.1, hx23.2]
    exact hu23.2.trans hv3.symm

private lemma reflFirstPlane_cell_zero_one {x : E} (hx : x ∈ cell 0 0 1) :
    reflFirstPlane x ∈ cell 0 0 0 := by
  intro j'
  let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
  have hsc : ∀ l : Fin 5, score 0 0 (reflFirstPlane x) l = score 0 0 x (perm l) := by
    intro l; fin_cases l <;> (simp [perm, score, frameCoords, reflFirstPlane, reflFirstPlaneFun]; try ring)
  rw [hsc j', hsc 0]
  exact hx (perm j')

private lemma reflFirstPlane_cell_one_one {x : E} (hx : x ∈ cell 1 0 1) :
    reflFirstPlane x ∈ cell 2 0 0 := by
  have hcos1 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (Real.pi * (2 / 3)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos2 : Real.cos (Real.pi * (2 * (2 / 3))) = -1 / 2 := by
    rw [show Real.pi * (2 * (2 / 3)) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (Real.pi * (2 * (2 / 3))) = -Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 * (2 / 3)) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]; ring
  intro j'
  let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
  have hsc : ∀ l : Fin 5, score 2 0 (reflFirstPlane x) l = score 1 0 x (perm l) := by
    intro l
    fin_cases l <;>
      (simp [perm, score, frameCoords, reflFirstPlane, reflFirstPlaneFun,
        mul_div_assoc, mul_comm, mul_left_comm, hcos1, hsin1]
       rw [hcos2, hsin2]
       ring)
  rw [hsc j', hsc 0]
  exact hx (perm j')

/-- Every Plane-2 `SO(2)`-invariant admissible body `K ⊆ H₃(1/3)` is split at `θ = 0` by at
least one of the three canonical frames `(k, 0)` (`k ∈ Fin 3`). -/
theorem exists_zero_angle_frameSplits_of_planeTwoRotInvariant {K : Set E}
    (hK : Admissible K) (hrot : PlaneTwoRotInvariant K) :
    ∃ k : Fin 3, FrameSplits K k 0 := by
  by_contra hnone
  push Not at hnone
  have hchord : ∀ k : Fin 3, ∃ j : Fin 5, (j = 0 ∨ j = 1) ∧
      ∃ p ∈ K, ∃ q ∈ K, p ∈ cell k 0 j ∧ q ∈ cell k 0 j ∧ dist p q = 1 := by
    intro k
    obtain ⟨j, p, hp, q, hq, hpc, hqc, hd⟩ :=
      (not_frameSplits_iff_exists_unit_chord hK k 0).mp (hnone k)
    fin_cases j
    · exact ⟨0, Or.inl rfl, p, hp, q, hq, hpc, hqc, hd⟩
    · exact ⟨1, Or.inr rfl, p, hp, q, hq, hpc, hqc, hd⟩
    · exact (no_unit_chord_cell_two hK hrot k hp hq hpc hqc hd).elim
    · exact (no_unit_chord_cell_three hK hrot k hp hq hpc hqc hd).elim
    · exact (no_unit_chord_cell_four hK hrot k hp hq hpc hqc hd).elim
  obtain ⟨j0, hj0, p0, hp0, q0, hq0, hp0c, hq0c, hd0⟩ := hchord 0
  obtain ⟨j1, hj1, p1, hp1, q1, hq1, hp1c, hq1c, hd1⟩ := hchord 1
  obtain ⟨j2, hj2, p2, hp2, q2, hq2, hp2c, hq2c, hd2⟩ := hchord 2
  have hno_pair0 : ∀ (m : Fin 3) {K' : Set E} (hK' : Admissible K')
      (hrot' : PlaneTwoRotInvariant K') {a0 b0 a2 b2 : E},
      a0 ∈ K' → b0 ∈ K' → a0 ∈ cell m 0 0 → b0 ∈ cell m 0 0 → dist a0 b0 = 1 →
      a2 ∈ K' → b2 ∈ K' → a2 ∈ cell (m + 2) 0 0 → b2 ∈ cell (m + 2) 0 0 → dist a2 b2 = 1 →
      False := by
    intro m K' hK' hrot' a0 b0 a2 b2 ha0 hb0 ha0c hb0c hda0 ha2 hb2 ha2c hb2c hda2
    have hK'' := admissible_image_rotFirstPlane (-m) hK'
    have hrot'' := planeTwoRotInvariant_image_rotFirstPlane (-m) hrot'
    have hc0a : rotFirstPlane (-m) a0 ∈ cell 0 0 0 := by
      have h := (mem_cell_rotFirstPlane_iff m (-m) 0 0 a0).mpr ha0c
      simpa [add_neg_cancel] using h
    have hc0b : rotFirstPlane (-m) b0 ∈ cell 0 0 0 := by
      have h := (mem_cell_rotFirstPlane_iff m (-m) 0 0 b0).mpr hb0c
      simpa [add_neg_cancel] using h
    have hm2 : m + 2 + -m = (2 : Fin 3) := by fin_cases m <;> rfl
    have hc2a : rotFirstPlane (-m) a2 ∈ cell 2 0 0 := by
      have h := (mem_cell_rotFirstPlane_iff (m + 2) (-m) 0 0 a2).mpr ha2c
      simpa [hm2] using h
    have hc2b : rotFirstPlane (-m) b2 ∈ cell 2 0 0 := by
      have h := (mem_cell_rotFirstPlane_iff (m + 2) (-m) 0 0 b2).mpr hb2c
      simpa [hm2] using h
    exact not_both_cell_zero_at_zero_and_two hK'' hrot''
      ⟨a0, ha0, rfl⟩ ⟨b0, hb0, rfl⟩ hc0a hc0b (by rw [(rotFirstPlane (-m)).dist_eq]; exact hda0)
      ⟨a2, ha2, rfl⟩ ⟨b2, hb2, rfl⟩ hc2a hc2b (by rw [(rotFirstPlane (-m)).dist_eq]; exact hda2)
  have hno_pair1 : ∀ (m : Fin 3) {a0 b0 a1 b1 : E},
      a0 ∈ K → b0 ∈ K → a0 ∈ cell m 0 1 → b0 ∈ cell m 0 1 → dist a0 b0 = 1 →
      a1 ∈ K → b1 ∈ K → a1 ∈ cell (m + 1) 0 1 → b1 ∈ cell (m + 1) 0 1 → dist a1 b1 = 1 →
      False := by
    intro m a0 b0 a1 b1 ha0 hb0 ha0c hb0c hda0 ha1 hb1 ha1c hb1c hda1
    have hK1 := admissible_image_rotFirstPlane (-m) hK
    have hrot1 := planeTwoRotInvariant_image_rotFirstPlane (-m) hrot
    have hc0a : rotFirstPlane (-m) a0 ∈ cell 0 0 1 := by
      have h := (mem_cell_rotFirstPlane_iff m (-m) 0 1 a0).mpr ha0c
      simpa [add_neg_cancel] using h
    have hc0b : rotFirstPlane (-m) b0 ∈ cell 0 0 1 := by
      have h := (mem_cell_rotFirstPlane_iff m (-m) 0 1 b0).mpr hb0c
      simpa [add_neg_cancel] using h
    have hm1 : m + 1 + -m = (1 : Fin 3) := by fin_cases m <;> rfl
    have hc1a : rotFirstPlane (-m) a1 ∈ cell 1 0 1 := by
      have h := (mem_cell_rotFirstPlane_iff (m + 1) (-m) 0 1 a1).mpr ha1c
      simpa [hm1] using h
    have hc1b : rotFirstPlane (-m) b1 ∈ cell 1 0 1 := by
      have h := (mem_cell_rotFirstPlane_iff (m + 1) (-m) 0 1 b1).mpr hb1c
      simpa [hm1] using h
    exact not_both_cell_zero_at_zero_and_two
      (admissible_image_reflFirstPlane hK1)
      (planeTwoRotInvariant_image_reflFirstPlane hrot1)
      ⟨_, ⟨a0, ha0, rfl⟩, rfl⟩ ⟨_, ⟨b0, hb0, rfl⟩, rfl⟩
      (reflFirstPlane_cell_zero_one hc0a) (reflFirstPlane_cell_zero_one hc0b)
      (by rw [reflFirstPlane.dist_eq, (rotFirstPlane (-m)).dist_eq]; exact hda0)
      ⟨_, ⟨a1, ha1, rfl⟩, rfl⟩ ⟨_, ⟨b1, hb1, rfl⟩, rfl⟩
      (reflFirstPlane_cell_one_one hc1a) (reflFirstPlane_cell_one_one hc1b)
      (by rw [reflFirstPlane.dist_eq, (rotFirstPlane (-m)).dist_eq]; exact hda1)
  rcases hj0 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
  · exact hno_pair0 0 hK hrot hp0 hq0 hp0c hq0c hd0 hp2 hq2 hp2c hq2c hd2
  · exact hno_pair0 1 hK hrot hp1 hq1 hp1c hq1c hd1 hp0 hq0 hp0c hq0c hd0
  · exact hno_pair0 0 hK hrot hp0 hq0 hp0c hq0c hd0 hp2 hq2 hp2c hq2c hd2
  · exact hno_pair1 1 hp1 hq1 hp1c hq1c hd1 hp2 hq2 hp2c hq2c hd2
  · exact hno_pair0 2 hK hrot hp2 hq2 hp2c hq2c hd2 hp1 hq1 hp1c hq1c hd1
  · exact hno_pair1 2 hp2 hq2 hp2c hq2c hd2 hp0 hq0 hp0c hq0c hd0
  · exact hno_pair1 0 hp0 hq0 hp0c hq0c hd0 hp1 hq1 hp1c hq1c hd1
  · exact hno_pair1 0 hp0 hq0 hp0c hq0c hd0 hp1 hq1 hp1c hq1c hd1

/-- **All-Angle Adaptive-Frame Theorem on Plane-2 `SO(2)`-Invariant Bodies**:
For every Plane-2 `SO(2)`-invariant admissible body `K ⊆ H₃(1/3)` and *every* second-plane
angle `θ ∈ ℝ`, at least one of the three frames `(k, θ)` (`k ∈ Fin 3`) splits `K`. -/
theorem forall_angle_exists_frameSplits_of_planeTwoRotInvariant {K : Set E}
    (hK : Admissible K) (hrot : PlaneTwoRotInvariant K) (θ : ℝ) :
    ∃ k : Fin 3, FrameSplits K k θ := by
  obtain ⟨k, hk⟩ := exists_zero_angle_frameSplits_of_planeTwoRotInvariant hK hrot
  exact ⟨k, (frameSplits_iff_zero_of_planeTwoRotInvariant hrot k θ).mpr hk⟩

/-- `ThreeContactAdaptiveFrames.Statement` holds unconditionally on the entire class of Plane-2
`SO(2)`-invariant admissible bodies in `H₃(1/3)`. -/
theorem exists_frameSplits_of_planeTwoRotInvariant {K : Set E}
    (hK : Admissible K) (hrot : PlaneTwoRotInvariant K) :
    ∃ k θ, FrameSplits K k θ := by
  obtain ⟨k, hk⟩ := exists_zero_angle_frameSplits_of_planeTwoRotInvariant hK hrot
  exact ⟨k, 0, hk⟩

/-- Every Plane-2 `SO(2)`-invariant admissible body `K ⊆ H₃(1/3)` admits a five-part cover of
uniform Euclidean diameter strictly below `1`. -/
theorem five_part_cover_of_planeTwoRotInvariant {K : Set E}
    (hK : Admissible K) (hrot : PlaneTwoRotInvariant K) :
    ∃ (parts : Fin 5 → Set E) (d : ℝ),
      d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d := by
  obtain ⟨k, hsplit⟩ := exists_zero_angle_frameSplits_of_planeTwoRotInvariant hK hrot
  obtain ⟨colour, d, hd_lt, hcol⟩ := exists_five_colouring_of_frameSplits hsplit
  refine ⟨fun i => {x ∈ K | colour x = i}, d, hd_lt, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨colour x, hx, rfl⟩
  · intro i x ⟨hxK, hxi⟩ y ⟨hyK, hyi⟩
    exact hcol x hxK y hyK (hxi.trans hyi.symm)

end

end TruthMines.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit
