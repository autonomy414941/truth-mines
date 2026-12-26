module

public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCertData
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Topology-Free Biorthogonal Simple-Polytope Diameter Certification Engine

This module provides a completely elementary, zero-topology, `decide`-verifiable
certification engine for proving upper bounds on the diameter of 4D convex polytopes
(and intersections of quadratic/affine sets in `ℝ⁴`):

1. `simple_polytope_diam_le`: Given a finite list of halfspaces `⟨aᵢ, z⟩ ≤ dᵢ` in `ℝ⁴`
   and a nonempty finite list of vertices `v₀, ..., v_{N-1}` where each vertex `v_u`
   has 4 active facets `ι(u, r)` and 4 neighbor vertices `ν(u, s)` satisfying the
   biorthogonal incidence conditions (`⟨a_{ι(u,r)}, v_u⟩ = d_{ι(u,r)}`,
   `⟨a_{ι(u,r)}, v_{ν(u,s)}⟩ = d_{ι(u,r)}` for `r ≠ s`, and
   `⟨a_{ι(u,r)}, v_{ν(u,r)}⟩ < d_{ι(u,r)}`), every point `z` in the polytope satisfies
   `⟨c, z⟩ ≤ max_u ⟨c, v_u⟩` for every linear functional `c` (proved via `A * B = 1 → B * A = 1`
   on `4 × 4` matrices, with no topology, no convex hulls, and no Hahn–Banach).
   Consequently, for any nonnegative diagonal metric `g`, the `g`-squared diameter of
   the entire polytope equals the maximum `g`-squared distance between pairs of vertices.

2. `BTree` + `PolyCertZ.check`: Pure integer-cleared certificate checker with per-vertex
   denominators and balanced binary-tree lookup (`O(log N)` in the Lean kernel), sound
   for `simple_polytope_diam_le` via pure `decide` (zero `native_decide`, zero extra axioms).

3. `quad_tangent_le`: Rational square-root-free supporting tangent plane lemma for any
   nonnegative diagonal quadratic constraint `∑ cⱼ (zⱼ - pⱼ)² ≤ R²`.

4. `linear_width_dichotomy`: Quantifier-free width split for any unit-diameter subset
   of `ℝ⁴`: along any unit vector `w` and threshold `t`, either `w · x ≤ t` for all
   `x ∈ K` or `(-w) · x ≤ 1 - t` for all `x ∈ K`.

5. `five_affine_cover`: Every point `z ∈ ℝ⁴` belongs to at least one of the 5 affine
   Voronoi/argmax cells `{z | ∀ j, f j z ≤ f k z}`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.SimplePolytopeCert

/-! ## Core real-vector helpers on `Fin 4 → ℝ` -/

abbrev R4 := Fin 4 → ℝ

def dotR (a b : R4) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def distSqG (g : R4) (x y : R4) : ℝ :=
  g 0 * (x 0 - y 0) ^ 2 + g 1 * (x 1 - y 1) ^ 2 +
    g 2 * (x 2 - y 2) ^ 2 + g 3 * (x 3 - y 3) ^ 2

def dotG (g : R4) (x y : R4) : ℝ :=
  g 0 * x 0 * y 0 + g 1 * x 1 * y 1 + g 2 * x 2 * y 2 + g 3 * x 3 * y 3

lemma dotR_sum (a b : R4) : dotR a b = ∑ j : Fin 4, a j * b j := by
  simp [dotR, Fin.sum_univ_four]

lemma distSqG_nonneg {g : R4} (hg : ∀ j, 0 ≤ g j) (x y : R4) : 0 ≤ distSqG g x y := by
  unfold distSqG
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  positivity

lemma dotG_cauchy_schwarz {g : R4} (hg : ∀ j, 0 ≤ g j) (a b : R4) :
    dotG g a b ^ 2 ≤ dotG g a a * dotG g b b := by
  unfold dotG
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have h01 : 0 ≤ g 0 * g 1 * (a 0 * b 1 - a 1 * b 0) ^ 2 := by positivity
  have h02 : 0 ≤ g 0 * g 2 * (a 0 * b 2 - a 2 * b 0) ^ 2 := by positivity
  have h03 : 0 ≤ g 0 * g 3 * (a 0 * b 3 - a 3 * b 0) ^ 2 := by positivity
  have h12 : 0 ≤ g 1 * g 2 * (a 1 * b 2 - a 2 * b 1) ^ 2 := by positivity
  have h13 : 0 ≤ g 1 * g 3 * (a 1 * b 3 - a 3 * b 1) ^ 2 := by positivity
  have h23 : 0 ≤ g 2 * g 3 * (a 2 * b 3 - a 3 * b 2) ^ 2 := by positivity
  nlinarith

lemma dotR_sub_right (a x y : R4) : dotR a (fun j => x j - y j) = dotR a x - dotR a y := by
  unfold dotR; ring

/-! ## Biorthogonal Simple-Polytope Linear Maximization & Diameter Theorem -/

/-- If `verts` is a nonempty finite list of points where every vertex `v ∈ verts` has 4 active
facets `a_r · v = d_r` and 4 neighbor vertices `w_s ∈ verts` satisfying the biorthogonal
incidence equations (`a_r · w_s = d_r` for `r ≠ s`, `a_r · w_r < d_r`), then every point `z`
satisfying all facets achieves `⟨c, z⟩ ≤ ⟨c, v⟩` for some `v ∈ verts`. -/
theorem simple_polytope_linear_le
    {verts : List R4} (hne : verts ≠ [])
    {P : R4 → Prop}
    (hsimple : ∀ v ∈ verts,
      ∃ (a : Fin 4 → R4) (d : Fin 4 → ℝ) (w : Fin 4 → R4),
        (∀ r, ∀ z, P z → dotR (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR (a r) (w s) = d r) ∧
        (∀ r, dotR (a r) (w r) < d r))
    (c : R4) {z : R4} (hz : P z) :
    ∃ v ∈ verts, dotR c z ≤ dotR c v := by
  classical
  have hne_fs : verts.toFinset.Nonempty := by
    cases verts with
    | nil => exact (hne rfl).elim
    | cons v vs => exact ⟨v, by simp⟩
  obtain ⟨v, hv_fs, hv_max⟩ :=
    Finset.exists_max_image verts.toFinset (fun u => dotR c u) hne_fs
  have hv : v ∈ verts := List.mem_toFinset.mp hv_fs
  obtain ⟨a, d, w, hP_le, hw_mem, hav, haw_eq, haw_lt⟩ := hsimple v hv
  let δ : Fin 4 → ℝ := fun r => d r - dotR (a r) (w r)
  have hδ_pos : ∀ r, 0 < δ r := fun r => sub_pos.mpr (haw_lt r)
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r j => a r j
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j s => (v j - w s j) / δ s
  have hAB : A * B = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, A, B, Matrix.one_apply]
    have hsum : (∑ j : Fin 4, a r j * ((v j - w s j) / δ s)) =
        (dotR (a r) v - dotR (a r) (w s)) / δ s := by
      simp only [dotR, Fin.sum_univ_four]
      ring
    rw [hsum, hav r]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, δ]
      exact div_self (ne_of_gt (hδ_pos r))
    · simp only [hrs, ↓reduceIte]
      rw [haw_eq r s hrs, sub_self, zero_div]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  -- Express `z - v` in the dual basis of outgoing edges `w s - v`
  let α : Fin 4 → ℝ := fun s => (d s - dotR (a s) z) / δ s
  have hα_nonneg : ∀ s, 0 ≤ α s := fun s =>
    div_nonneg (sub_nonneg.mpr (hP_le s z hz)) (le_of_lt (hδ_pos s))
  have hcoord : ∀ j : Fin 4, z j - v j = ∑ s : Fin 4, α s * (w s j - v j) := by
    intro j
    -- Direct coordinate identity from `(B * A) *ᵥ (z - v) = z - v`
    have hid : ((B * A).mulVec (fun k => z k - v k)) j = z j - v j := by
      rw [hBA, Matrix.one_mulVec]
    have h2 : ((B * A).mulVec (fun k => z k - v k)) j =
        ∑ s : Fin 4, B j s * (∑ k : Fin 4, A s k * (z k - v k)) := by
      rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rw [← hid, h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hinner : (∑ k : Fin 4, A s k * (z k - v k)) = dotR (a s) z - d s := by
      simp only [A, Matrix.of_apply, dotR, Fin.sum_univ_four, ← hav s]
      ring
    rw [hinner]
    simp only [B, Matrix.of_apply, α]
    ring
  have hdot : dotR c z - dotR c v = ∑ s : Fin 4, α s * (dotR c (w s) - dotR c v) := by
    have hsub : dotR c z - dotR c v = ∑ j : Fin 4, c j * (z j - v j) := by
      simp only [dotR, Fin.sum_univ_four]; ring
    rw [hsub]
    simp_rw [hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [dotR, Fin.sum_univ_four]
    ring
  have hle : dotR c z - dotR c v ≤ 0 := by
    rw [hdot]
    refine Finset.sum_nonpos fun s _ => ?_
    have hws_le : dotR c (w s) ≤ dotR c v :=
      hv_max (w s) (List.mem_toFinset.mpr (hw_mem s))
    exact mul_nonpos_of_nonneg_of_nonpos (hα_nonneg s) (sub_nonpos.mpr hws_le)
  exact ⟨v, hv, sub_nonpos.mp hle⟩

/-- Diameter bound for any simple 4D polytope in any nonnegative diagonal metric `g`. -/
theorem simple_polytope_diam_le
    {verts : List R4} (hne : verts ≠ [])
    {P : R4 → Prop}
    (hsimple : ∀ v ∈ verts,
      ∃ (a : Fin 4 → R4) (d : Fin 4 → ℝ) (w : Fin 4 → R4),
        (∀ r, ∀ z, P z → dotR (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR (a r) (w s) = d r) ∧
        (∀ r, dotR (a r) (w r) < d r))
    {g : R4} (hg : ∀ j, 0 ≤ g j)
    {D2 : ℝ} (hD2_nonneg : 0 ≤ D2)
    (hdiam : ∀ u ∈ verts, ∀ w ∈ verts, distSqG g u w ≤ D2)
    {x y : R4} (hx : P x) (hy : P y) :
    distSqG g x y ≤ D2 := by
  let c : R4 := fun j => g j * (x j - y j)
  let nc : R4 := fun j => -(c j)
  obtain ⟨u, hu, hxu⟩ := simple_polytope_linear_le hne hsimple c hx
  obtain ⟨w, hw, hyw⟩ := simple_polytope_linear_le hne hsimple nc hy
  have hxy_le : distSqG g x y ≤ dotG g (fun j => x j - y j) (fun j => u j - w j) := by
    have h1 : dotR c x - dotR c y ≤ dotR c u - dotR c w := by
      have hnc : dotR nc y ≤ dotR nc w := hyw
      have hnc_eq : ∀ p : R4, dotR nc p = -dotR c p := fun p => by
        simp only [dotR, nc]; ring
      rw [hnc_eq, hnc_eq] at hnc
      linarith
    have hlhs : distSqG g x y = dotR c x - dotR c y := by
      simp only [distSqG, dotR, c]; ring
    have hrhs : dotG g (fun j => x j - y j) (fun j => u j - w j) = dotR c u - dotR c w := by
      simp only [dotG, dotR, c]; ring
    linarith
  have hcs := dotG_cauchy_schwarz hg (fun j => x j - y j) (fun j => u j - w j)
  have hdiag : ∀ a b : R4, dotG g (fun j => a j - b j) (fun j => a j - b j) = distSqG g a b := by
    intro a b; simp only [dotG, distSqG]; ring
  rw [hdiag x y, hdiag u w] at hcs
  have hdist_nonneg : 0 ≤ distSqG g x y := distSqG_nonneg hg x y
  have huw_le : distSqG g u w ≤ D2 := hdiam u hu w hw
  by_cases hzero : distSqG g x y = 0
  · linarith
  · have hpos : 0 < distSqG g x y := lt_of_le_of_ne hdist_nonneg (Ne.symm hzero)
    have hsq : distSqG g x y ^ 2 ≤ distSqG g x y * D2 := by
      calc distSqG g x y ^ 2
          ≤ dotG g (fun j => x j - y j) (fun j => u j - w j) ^ 2 :=
            pow_le_pow_left₀ hdist_nonneg hxy_le 2
        _ ≤ distSqG g x y * distSqG g u w := hcs
        _ ≤ distSqG g x y * D2 := mul_le_mul_of_nonneg_left huw_le hdist_nonneg
    nlinarith

/-! ## Integer-Cleared Binary-Tree Certificate Checker (Pure `decide`) -/

lemma BTree.mem_toList_of_get? {α : Type} {t : BTree α} {n : Nat} {a : α}
    (h : t.get? n = some a) : a ∈ t.toList := by
  induction t generalizing n with
  | empty => cases h
  | leaf x =>
      simp only [BTree.get?, Option.some.injEq] at h
      subst h
      simp [BTree.toList]
  | node l r ihl ihr =>
      simp only [BTree.get?] at h
      simp only [BTree.toList, List.mem_append]
      split_ifs at h
      · exact Or.inl (ihl h)
      · exact Or.inr (ihr h)

def HalfspaceZ.normalR (h : HalfspaceZ) : R4 :=
  ![(h.a0 : ℝ), (h.a1 : ℝ), (h.a2 : ℝ), (h.a3 : ℝ)]

def HalfspaceZ.holds (h : HalfspaceZ) (z : R4) : Prop :=
  dotR h.normalR z ≤ (h.d : ℝ)

noncomputable def VertexZ.toR4 (v : VertexZ) : R4 :=
  fun j =>
    match j with
    | ⟨0, _⟩ => (v.x0 : ℝ) / (v.q : ℝ)
    | ⟨1, _⟩ => (v.x1 : ℝ) / (v.q : ℝ)
    | ⟨2, _⟩ => (v.x2 : ℝ) / (v.q : ℝ)
    | ⟨3, _⟩ => (v.x3 : ℝ) / (v.q : ℝ)

lemma dotR_normalR_vertexZ (h : HalfspaceZ) (v : VertexZ) (hq : v.q > 0) :
    dotR h.normalR v.toR4 - (h.d : ℝ) = (evalHS h v : ℝ) / (v.q : ℝ) := by
  have hqR : (v.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  simp only [dotR, HalfspaceZ.normalR, VertexZ.toR4, evalHS,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hqR]

private lemma mulIntPos_sub_mulIntNeg (a b : Int) :
    (mulIntPos a b : Int) - (mulIntNeg a b : Int) = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [mulIntPos, mulIntNeg]
    | negSucc n =>
      simp only [mulIntPos, mulIntNeg, Nat.mul_eq, Nat.cast_zero, zero_sub,
        Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [mulIntPos, mulIntNeg, Nat.mul_eq, Nat.cast_zero, zero_sub,
        Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring
    | negSucc n =>
      simp only [mulIntPos, mulIntNeg, Nat.mul_eq, Nat.cast_zero, sub_zero,
        Int.negSucc_eq]
      push_cast; ring

private lemma evalHSPos_sub_evalHSNeg (h : HalfspaceZ) (v : VertexZ) :
    (evalHSPos h v : Int) - (evalHSNeg h v : Int) = evalHS h v := by
  have h0 := mulIntPos_sub_mulIntNeg h.a0 v.x0
  have h1 := mulIntPos_sub_mulIntNeg h.a1 v.x1
  have h2 := mulIntPos_sub_mulIntNeg h.a2 v.x2
  have h3 := mulIntPos_sub_mulIntNeg h.a3 v.x3
  have hd := mulIntPos_sub_mulIntNeg h.d (.ofNat v.q)
  simp only [evalHSPos, evalHSNeg, evalHS, Nat.add_eq, Int.ofNat_eq_natCast] at hd ⊢
  push_cast
  linarith

lemma evalHS_eq_zero_imp (h : HalfspaceZ) (v : VertexZ) (hq : v.q > 0)
    (heq : evalHSIsZero h v = true) : dotR h.normalR v.toR4 = (h.d : ℝ) := by
  have hpn : evalHSPos h v = evalHSNeg h v := Nat.eq_of_beq_eq_true heq
  have h0 : evalHS h v = 0 := by
    rw [← evalHSPos_sub_evalHSNeg, hpn, sub_self]
  have hd := dotR_normalR_vertexZ h v hq
  rw [h0, Int.cast_zero, zero_div] at hd
  linarith

lemma evalHS_lt_zero_imp (h : HalfspaceZ) (v : VertexZ) (hq : v.q > 0)
    (hlt : evalHSIsNeg h v = true) : dotR h.normalR v.toR4 < (h.d : ℝ) := by
  have hpn : Nat.succ (evalHSPos h v) ≤ evalHSNeg h v := Nat.le_of_ble_eq_true hlt
  have hltZ : evalHS h v < 0 := by
    rw [← evalHSPos_sub_evalHSNeg]
    omega
  have hltR : (evalHS h v : ℝ) < 0 := Int.cast_lt_zero.mpr hltZ
  have hqR : (0 : ℝ) < (v.q : ℝ) := Nat.cast_pos.mpr hq
  have hd := dotR_normalR_vertexZ h v hq
  have hdiv : (evalHS h v : ℝ) / (v.q : ℝ) < 0 := div_neg_of_neg_of_pos hltR hqR
  linarith

private lemma nat_beq_zero_eq_false_iff (n : Nat) : n.beq 0 = false ↔ n ≠ 0 := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro hne
    cases h : n.beq 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hne

private lemma natAbsDiffNat_eq_natAbs (p q : Nat) :
    natAbsDiffNat p q = ((p : Int) - (q : Int)).natAbs := by
  simp only [natAbsDiffNat, Nat.add_eq, Nat.sub_eq]
  omega

private lemma natAbsCrossDiff_eq_natAbs (ux : Int) (wq : Nat) (wx : Int) (uq : Nat) :
    natAbsCrossDiff ux wq wx uq = (ux * (wq : Int) - wx * (uq : Int)).natAbs := by
  cases ux with
  | ofNat a =>
    cases wx with
    | ofNat b =>
      simp only [natAbsCrossDiff, Nat.mul_eq, Int.ofNat_eq_natCast, natAbsDiffNat_eq_natAbs]
      push_cast; rfl
    | negSucc b =>
      have hnn : 0 ≤ (a : Int) * (wq : Int) + ((b : Int) + 1) * (uq : Int) := by positivity
      have heq : ((a * wq + b.succ * uq : Nat) : Int) =
          (a : Int) * (wq : Int) - Int.negSucc b * (uq : Int) := by
        simp only [Nat.succ_eq_add_one, Int.negSucc_eq]; push_cast; ring
      simp only [natAbsCrossDiff, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
      omega
  | negSucc a =>
    cases wx with
    | ofNat b =>
      have heq : ((a.succ * wq + b * uq : Nat) : Int) =
          -((Int.negSucc a) * (wq : Int) - (b : Int) * (uq : Int)) := by
        simp only [Nat.succ_eq_add_one, Int.negSucc_eq]; push_cast; ring
      simp only [natAbsCrossDiff, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]
      omega
    | negSucc b =>
      have heq : ((b.succ * uq : Nat) : Int) - ((a.succ * wq : Nat) : Int) =
          Int.negSucc a * (wq : Int) - Int.negSucc b * (uq : Int) := by
        simp only [Nat.succ_eq_add_one, Int.negSucc_eq]; push_cast; ring
      simp only [natAbsCrossDiff, Nat.mul_eq, natAbsDiffNat_eq_natAbs, heq]

noncomputable def MetricBoundZ.gR4 (m : MetricBoundZ) : R4 :=
  fun j =>
    match j with
    | ⟨0, _⟩ => (m.g0 : ℝ) / (m.gDen : ℝ)
    | ⟨1, _⟩ => (m.g1 : ℝ) / (m.gDen : ℝ)
    | ⟨2, _⟩ => (m.g2 : ℝ) / (m.gDen : ℝ)
    | ⟨3, _⟩ => (m.g3 : ℝ) / (m.gDen : ℝ)

noncomputable def MetricBoundZ.D2 (m : MetricBoundZ) : ℝ :=
  (m.dNum : ℝ) / (m.dDen : ℝ)

private lemma natAbs_mul_self_real (z : Int) :
    (z.natAbs : ℝ) * (z.natAbs : ℝ) = (z : ℝ) * (z : ℝ) := by
  have h : (z.natAbs : Int) * (z.natAbs : Int) = z * z := Int.natAbs_mul_self
  have hR := congrArg (fun t : Int => (t : ℝ)) h
  simp only [Int.cast_mul, Int.cast_natCast] at hR
  exact hR

lemma pairDistOkZ_sound (m : MetricBoundZ) (hgDen : m.gDen > 0) (hdDen : m.dDen > 0)
    (u w : VertexZ) (hu : u.q > 0) (hw : w.q > 0)
    (hok : pairDistOkZ m u w = true) :
    distSqG m.gR4 u.toR4 w.toR4 ≤ m.D2 := by
  have hleN : m.dDen *
      (m.g0 * ((u.x0 * (w.q : Int) - w.x0 * (u.q : Int)).natAbs *
               (u.x0 * (w.q : Int) - w.x0 * (u.q : Int)).natAbs) +
       m.g1 * ((u.x1 * (w.q : Int) - w.x1 * (u.q : Int)).natAbs *
               (u.x1 * (w.q : Int) - w.x1 * (u.q : Int)).natAbs) +
       m.g2 * ((u.x2 * (w.q : Int) - w.x2 * (u.q : Int)).natAbs *
               (u.x2 * (w.q : Int) - w.x2 * (u.q : Int)).natAbs) +
       m.g3 * ((u.x3 * (w.q : Int) - w.x3 * (u.q : Int)).natAbs *
               (u.x3 * (w.q : Int) - w.x3 * (u.q : Int)).natAbs)) ≤
      m.dNum * m.gDen * ((u.q * w.q) * (u.q * w.q)) := by
    have hraw := Nat.le_of_ble_eq_true hok
    simpa only [Nat.mul_eq, Nat.add_eq, natAbsCrossDiff_eq_natAbs] using hraw
  have hleRN : ((m.dDen *
      (m.g0 * ((u.x0 * (w.q : Int) - w.x0 * (u.q : Int)).natAbs *
               (u.x0 * (w.q : Int) - w.x0 * (u.q : Int)).natAbs) +
       m.g1 * ((u.x1 * (w.q : Int) - w.x1 * (u.q : Int)).natAbs *
               (u.x1 * (w.q : Int) - w.x1 * (u.q : Int)).natAbs) +
       m.g2 * ((u.x2 * (w.q : Int) - w.x2 * (u.q : Int)).natAbs *
               (u.x2 * (w.q : Int) - w.x2 * (u.q : Int)).natAbs) +
       m.g3 * ((u.x3 * (w.q : Int) - w.x3 * (u.q : Int)).natAbs *
               (u.x3 * (w.q : Int) - w.x3 * (u.q : Int)).natAbs)) : Nat) : ℝ) ≤
      ((m.dNum * m.gDen * ((u.q * w.q) * (u.q * w.q)) : Nat) : ℝ) := by
    exact_mod_cast hleN
  have hleR : ((m.dDen : Int) *
      ((m.g0 : Int) * ((u.x0 * (w.q : Int) - w.x0 * (u.q : Int)) *
                       (u.x0 * (w.q : Int) - w.x0 * (u.q : Int))) +
       (m.g1 : Int) * ((u.x1 * (w.q : Int) - w.x1 * (u.q : Int)) *
                       (u.x1 * (w.q : Int) - w.x1 * (u.q : Int))) +
       (m.g2 : Int) * ((u.x2 * (w.q : Int) - w.x2 * (u.q : Int)) *
                       (u.x2 * (w.q : Int) - w.x2 * (u.q : Int))) +
       (m.g3 : Int) * ((u.x3 * (w.q : Int) - w.x3 * (u.q : Int)) *
                       (u.x3 * (w.q : Int) - w.x3 * (u.q : Int)))) : ℝ) ≤
      ((m.dNum : Int) * (m.gDen : Int) *
        (((u.q : Int) * (w.q : Int)) * ((u.q : Int) * (w.q : Int))) : ℝ) := by
    push_cast at hleRN ⊢
    simp only [natAbs_mul_self_real] at hleRN
    push_cast at hleRN
    linarith
  have hgR : (0 : ℝ) < (m.gDen : ℝ) := Nat.cast_pos.mpr hgDen
  have hdR : (0 : ℝ) < (m.dDen : ℝ) := Nat.cast_pos.mpr hdDen
  have huR : (0 : ℝ) < (u.q : ℝ) := Nat.cast_pos.mpr hu
  have hwR : (0 : ℝ) < (w.q : ℝ) := Nat.cast_pos.mpr hw
  have hdenom : (0 : ℝ) < (m.dDen : ℝ) * (m.gDen : ℝ) * ((u.q : ℝ) * (w.q : ℝ)) ^ 2 := by
    positivity
  unfold distSqG MetricBoundZ.gR4 MetricBoundZ.D2 VertexZ.toR4
  simp only
  rw [← sub_nonneg]
  have hident :
      (m.dNum : ℝ) / (m.dDen : ℝ) -
        ((m.g0 : ℝ) / (m.gDen : ℝ) * ((u.x0 : ℝ) / (u.q : ℝ) - (w.x0 : ℝ) / (w.q : ℝ)) ^ 2 +
         (m.g1 : ℝ) / (m.gDen : ℝ) * ((u.x1 : ℝ) / (u.q : ℝ) - (w.x1 : ℝ) / (w.q : ℝ)) ^ 2 +
         (m.g2 : ℝ) / (m.gDen : ℝ) * ((u.x2 : ℝ) / (u.q : ℝ) - (w.x2 : ℝ) / (w.q : ℝ)) ^ 2 +
         (m.g3 : ℝ) / (m.gDen : ℝ) * ((u.x3 : ℝ) / (u.q : ℝ) - (w.x3 : ℝ) / (w.q : ℝ)) ^ 2) =
      ((m.dNum : ℝ) * (m.gDen : ℝ) * ((u.q : ℝ) * (w.q : ℝ)) ^ 2 -
        (m.dDen : ℝ) *
          ((m.g0 : ℝ) * ((u.x0 : ℝ) * (w.q : ℝ) - (w.x0 : ℝ) * (u.q : ℝ)) ^ 2 +
           (m.g1 : ℝ) * ((u.x1 : ℝ) * (w.q : ℝ) - (w.x1 : ℝ) * (u.q : ℝ)) ^ 2 +
           (m.g2 : ℝ) * ((u.x2 : ℝ) * (w.q : ℝ) - (w.x2 : ℝ) * (u.q : ℝ)) ^ 2 +
           (m.g3 : ℝ) * ((u.x3 : ℝ) * (w.q : ℝ) - (w.x3 : ℝ) * (u.q : ℝ)) ^ 2)) /
        ((m.dDen : ℝ) * (m.gDen : ℝ) * ((u.q : ℝ) * (w.q : ℝ)) ^ 2) := by
    field_simp [ne_of_gt hgR, ne_of_gt hdR, ne_of_gt huR, ne_of_gt hwR]
  rw [hident]
  refine div_nonneg ?_ (le_of_lt hdenom)
  push_cast at hleR
  linarith

lemma checkPairsWith_sound {m : MetricBoundZ} {u : VertexZ} {ws : List VertexZ}
    (h : checkPairsWith m u ws = true) :
    ∀ w ∈ ws, pairDistOkZ m u w = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons a tl ih =>
      simp only [checkPairsWith, Bool.and_eq_true] at h
      intro w hw
      cases List.mem_cons.mp hw with
      | inl heq => subst heq; exact h.1
      | inr hmem => exact ih h.2 w hmem

lemma checkAllPairs_q_pos {m : MetricBoundZ} {L : List VertexZ}
    (h : checkAllPairs m L = true) : ∀ u ∈ L, u.q > 0 := by
  induction L with
  | nil => intro u hu; cases hu
  | cons a tl ih =>
      simp only [checkAllPairs, Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_eq_false_iff] at h
      intro u hu
      cases List.mem_cons.mp hu with
      | inl heq => subst heq; exact Nat.pos_of_ne_zero h.1.1
      | inr hmem => exact ih h.2 u hmem

lemma pairDistOkZ_symm (m : MetricBoundZ) (u w : VertexZ) :
    pairDistOkZ m u w = pairDistOkZ m w u := by
  unfold pairDistOkZ
  have hcd : ∀ (ax bx : Int) (aq bq : Nat),
      natAbsCrossDiff ax bq bx aq = natAbsCrossDiff bx aq ax bq := fun ax bx aq bq => by
    rw [natAbsCrossDiff_eq_natAbs, natAbsCrossDiff_eq_natAbs, ← Int.natAbs_neg, neg_sub]
  simp only [Nat.mul_eq, Nat.add_eq, hcd, Nat.mul_comm u.q w.q]

lemma checkAllPairs_sound {m : MetricBoundZ} (hgDen : m.gDen > 0) (hdDen : m.dDen > 0)
    {L : List VertexZ} (h : checkAllPairs m L = true) :
    ∀ u ∈ L, ∀ w ∈ L, distSqG m.gR4 u.toR4 w.toR4 ≤ m.D2 := by
  induction L with
  | nil => intro u hu; cases hu
  | cons a tl ih =>
      simp only [checkAllPairs, Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_eq_false_iff] at h
      have hpa := checkPairsWith_sound h.1.2
      have ha_pos : a.q > 0 := Nat.pos_of_ne_zero h.1.1
      have htl_q : ∀ u ∈ tl, u.q > 0 := checkAllPairs_q_pos h.2
      intro u hu w hw
      cases List.mem_cons.mp hu with
      | inl hua =>
          rw [hua]
          cases List.mem_cons.mp hw with
          | inl hwa =>
              rw [hwa]
              unfold distSqG MetricBoundZ.D2
              simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                mul_zero, add_zero]
              positivity
          | inr hwt => exact pairDistOkZ_sound m hgDen hdDen a w ha_pos (htl_q w hwt) (hpa w hwt)
      | inr hut =>
          cases List.mem_cons.mp hw with
          | inl hwa =>
              rw [hwa]
              have hsym := hpa u hut
              rw [pairDistOkZ_symm] at hsym
              exact pairDistOkZ_sound m hgDen hdDen u a (htl_q u hut) ha_pos hsym
          | inr hwt => exact ih h.2 u hut w hwt

lemma BTree.toList_map {α β : Type} (f : α → β) (t : BTree α) :
    (t.map f).toList = t.toList.map f := by
  induction t with
  | empty => rfl
  | leaf a => rfl
  | node l r ihl ihr => simp [BTree.map, BTree.toList, ihl, ihr]

lemma BTree.all_sound {α : Type} {p : α → Bool} {t : BTree α}
    (h : t.all p = true) : ∀ a ∈ t.toList, p a = true := by
  induction t with
  | empty => intro a ha; cases ha
  | leaf x =>
      intro a ha
      simp only [BTree.toList, List.mem_singleton] at ha
      subst ha; exact h
  | node l r ihl ihr =>
      simp only [BTree.all, Bool.and_eq_true] at h
      intro a ha
      simp only [BTree.toList, List.mem_append] at ha
      cases ha with
      | inl hl => exact ihl h.1 a hl
      | inr hr => exact ihr h.2 a hr

lemma BTree.toList_ne_nil_of_isNonempty {α : Type} {t : BTree α}
    (h : t.isNonempty = true) : t.toList ≠ [] := by
  induction t with
  | empty => cases h
  | leaf a => simp [BTree.toList]
  | node l r ihl ihr =>
      simp only [BTree.isNonempty, Bool.or_eq_true] at h
      simp only [BTree.toList, ne_eq, List.append_eq_nil_iff, not_and]
      cases h with
      | inl hl => intro hln; exact (ihl hl hln).elim
      | inr hr => intro _ hrn; exact ihr hr hrn

/-- Master soundness theorem: if `C.check = true` (proved in one line by `decide`),
then any two points `x, y : Fin 4 → ℝ` satisfying every halfspace in `C.facets.toList`
have `g`-squared distance at most `C.metric.D2`. -/
theorem PolyCertZ.diam_le (C : PolyCertZ) (hcheck : C.check = true)
    {x y : R4}
    (hx : ∀ h ∈ C.facets.toList, h.holds x)
    (hy : ∀ h ∈ C.facets.toList, h.holds y) :
    distSqG C.metric.gR4 x y ≤ C.metric.D2 := by
  unfold PolyCertZ.check at hcheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_zero_eq_false_iff] at hcheck
  obtain ⟨⟨⟨⟨hgDen0, hdDen0⟩, hne_b⟩, hall_vc⟩, hpairs⟩ := hcheck
  have hgDen : C.metric.gDen > 0 := Nat.pos_of_ne_zero hgDen0
  have hdDen : C.metric.dDen > 0 := Nat.pos_of_ne_zero hdDen0
  let vt := C.certs.map (fun vc => vc.v)
  let verts : List R4 := vt.toList.map VertexZ.toR4
  have hne : verts ≠ [] := by
    have h1 : C.certs.toList ≠ [] := BTree.toList_ne_nil_of_isNonempty hne_b
    simp [verts, vt, BTree.toList_map, h1]
  have hvc_all := BTree.all_sound hall_vc
  have hsimple : ∀ v ∈ verts,
      ∃ (a : Fin 4 → R4) (d : Fin 4 → ℝ) (w : Fin 4 → R4),
        (∀ r, ∀ z, (∀ h ∈ C.facets.toList, h.holds z) → dotR (a r) z ≤ d r) ∧
        (∀ s, w s ∈ verts) ∧
        (∀ r, dotR (a r) v = d r) ∧
        (∀ r s, r ≠ s → dotR (a r) (w s) = d r) ∧
        (∀ r, dotR (a r) (w r) < d r) := by
    intro v hv
    simp only [verts, vt, BTree.toList_map, List.map_map, List.mem_map, Function.comp_apply] at hv
    obtain ⟨vc, hvc_mem, rfl⟩ := hv
    have hvc : checkVertexCertZ C.facets vt vc = true := hvc_all vc hvc_mem
    unfold checkVertexCertZ at hvc
    cases hvq0 : Nat.beq vc.v.q 0 with
    | true => simp [hvq0] at hvc
    | false =>
      simp only [hvq0, Bool.false_eq_true, ↓reduceIte] at hvc
      have hvq : vc.v.q > 0 := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false hvq0)
      cases hf0 : C.facets.get? vc.f0 with
      | none => simp [hf0] at hvc
      | some h0 =>
      cases hf1 : C.facets.get? vc.f1 with
      | none => simp [hf0, hf1] at hvc
      | some h1 =>
      cases hf2 : C.facets.get? vc.f2 with
      | none => simp [hf0, hf1, hf2] at hvc
      | some h2 =>
      cases hf3 : C.facets.get? vc.f3 with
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
        fin_cases r <;> fin_cases s <;> simp at hrs ⊢
        · exact evalHS_eq_zero_imp h0 w1 hw1p h01
        · exact evalHS_eq_zero_imp h0 w2 hw2p h02
        · exact evalHS_eq_zero_imp h0 w3 hw3p h03
        · exact evalHS_eq_zero_imp h1 w0 hw0p h10
        · exact evalHS_eq_zero_imp h1 w2 hw2p h12
        · exact evalHS_eq_zero_imp h1 w3 hw3p h13
        · exact evalHS_eq_zero_imp h2 w0 hw0p h20
        · exact evalHS_eq_zero_imp h2 w1 hw1p h21
        · exact evalHS_eq_zero_imp h2 w3 hw3p h23
        · exact evalHS_eq_zero_imp h3 w0 hw0p h30
        · exact evalHS_eq_zero_imp h3 w1 hw1p h31
        · exact evalHS_eq_zero_imp h3 w2 hw2p h32
      · intro r
        fin_cases r
        · exact evalHS_lt_zero_imp h0 w0 hw0p h00
        · exact evalHS_lt_zero_imp h1 w1 hw1p h11
        · exact evalHS_lt_zero_imp h2 w2 hw2p h22
        · exact evalHS_lt_zero_imp h3 w3 hw3p h33
  have hg_nonneg : ∀ j, 0 ≤ C.metric.gR4 j := by
    intro j; fin_cases j <;> simp [MetricBoundZ.gR4] <;> positivity
  have hD2_nonneg : 0 ≤ C.metric.D2 := by
    unfold MetricBoundZ.D2; positivity
  have hdiam_v : ∀ u ∈ verts, ∀ w ∈ verts, distSqG C.metric.gR4 u w ≤ C.metric.D2 := by
    have hpair_list := checkAllPairs_sound hgDen hdDen hpairs
    intro u hu w hw
    simp only [verts, List.mem_map] at hu hw
    obtain ⟨uz, huz, rfl⟩ := hu
    obtain ⟨wz, hwz, rfl⟩ := hw
    exact hpair_list uz huz wz hwz
  exact simple_polytope_diam_le hne hsimple hg_nonneg hD2_nonneg hdiam_v hx hy

/-! ## Square-Root-Free Supporting Tangent Plane, Linear Width Split, and 5-Affine Cover -/

/-- Exact rational square-root-free tangent plane lemma for any nonnegative diagonal quadratic
constraint `∑ cⱼ (zⱼ - pⱼ)² ≤ R2`: for ANY point `y ∈ ℝ⁴` (no normalization onto the
boundary required!), `2 ∑ cⱼ (yⱼ - pⱼ)(zⱼ - pⱼ) ≤ R2 + ∑ cⱼ (yⱼ - pⱼ)²`. -/
theorem quad_tangent_le {c p y z : R4} {R2 : ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (hQ : c 0 * (z 0 - p 0) ^ 2 + c 1 * (z 1 - p 1) ^ 2 +
          c 2 * (z 2 - p 2) ^ 2 + c 3 * (z 3 - p 3) ^ 2 ≤ R2) :
    2 * (c 0 * (y 0 - p 0) * (z 0 - p 0) + c 1 * (y 1 - p 1) * (z 1 - p 1) +
         c 2 * (y 2 - p 2) * (z 2 - p 2) + c 3 * (y 3 - p 3) * (z 3 - p 3)) ≤
      R2 + (c 0 * (y 0 - p 0) ^ 2 + c 1 * (y 1 - p 1) ^ 2 +
            c 2 * (y 2 - p 2) ^ 2 + c 3 * (y 3 - p 3) ^ 2) := by
  have h0 : 0 ≤ c 0 * (z 0 - y 0) ^ 2 := mul_nonneg (hc 0) (sq_nonneg _)
  have h1 : 0 ≤ c 1 * (z 1 - y 1) ^ 2 := mul_nonneg (hc 1) (sq_nonneg _)
  have h2 : 0 ≤ c 2 * (z 2 - y 2) ^ 2 := mul_nonneg (hc 2) (sq_nonneg _)
  have h3 : 0 ≤ c 3 * (z 3 - y 3) ^ 2 := mul_nonneg (hc 3) (sq_nonneg _)
  linarith

/-- Quantifier-free linear width dichotomy: for any subset `K` of `g`-diameter at most `1`,
any direction `w` of dual `g`-norm at most `1` (`∑ (w_j)² / g_j ≤ 1`, stated cleanly via
`g`-inner product as `dotG g u u ≤ 1`), and any threshold `t : ℝ`, either
`∀ x ∈ K, dotG g u x ≤ t` or `∀ x ∈ K, dotG g (fun j => -u j) x ≤ 1 - t`. -/
theorem linear_width_dichotomy {g : R4} (hg : ∀ j, 0 ≤ g j)
    {K : Set R4} (hdiam : ∀ x ∈ K, ∀ y ∈ K, distSqG g x y ≤ 1)
    {u : R4} (hu : dotG g u u ≤ 1) (t : ℝ) :
    (∀ x ∈ K, dotG g u x ≤ t) ∨ (∀ x ∈ K, -dotG g u x ≤ 1 - t) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyt⟩⟩ := h
  have hgt : 1 < dotG g u (fun j => x j - y j) := by
    have hlin : dotG g u (fun j => x j - y j) = dotG g u x - dotG g u y := by
      unfold dotG; ring
    linarith
  have hcs := dotG_cauchy_schwarz hg u (fun j => x j - y j)
  have hdiag : dotG g (fun j => x j - y j) (fun j => x j - y j) = distSqG g x y := by
    unfold dotG distSqG; ring
  rw [hdiag] at hcs
  have hxy : distSqG g x y ≤ 1 := hdiam x hx y hy
  have h1 : 1 < dotG g u (fun j => x j - y j) ^ 2 := by nlinarith
  have h2 : dotG g u u * distSqG g x y ≤ 1 := by
    have hnn : 0 ≤ distSqG g x y := distSqG_nonneg hg x y
    nlinarith
  linarith

/-- Every point `z ∈ ℝ⁴` belongs to at least one of `n` (`n > 0`) affine argmax cells. -/
theorem affine_argmax_cover {n : ℕ} (hn : 0 < n) (f : Fin n → R4 → ℝ) (z : R4) :
    ∃ k : Fin n, ∀ j : Fin n, f j z ≤ f k z := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => f j z) hne
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

end TruthMines.BorsukLowDimension.SimplePolytopeCert
