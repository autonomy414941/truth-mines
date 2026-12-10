import TruthMines.PlanarUnitDistanceFractionalBound.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Zero-Trigonometry Euclidean Forbidden Subgraphs in `ℝ × ℝ`

Every theorem in this file is proved purely algebraically over `ℝ × ℝ` via inner-product / Gram
identities and two-circle midpoint reflection (`diamond_sum_and_sqDist`), with zero trigonometry
and zero square roots:

1. `udg_k4_free`: `K₄`-freeness via `3 × 3` Gram determinant (`1 / 2 ≠ 0`).
2. `udg_k23_free`: `K_{2,3}`-freeness via two-circle perpendicularity.
3. `diamond_sum_and_sqDist`: in any unit diamond `{x, p, q, y}` (`p ~ q`, `x ≠ y`),
   `x + y = p + q` and `sqDist x y = 3`.
4. `udg_antipodalPathCap_free` (`A₆`-free) and corollary `udg_w5_free` (`W₅`-free).
5. `udg_extendedRhombusCap_free` (`C₇`-free: `7 ≤ 4` contradiction).
6. `udg_sevenPathWheel_free` (`P₇`-wheel-free: `u₆ = u₀` antipodal collapse).
7. `udg_oppositeRhombusChord_free` (`B₈`-free: `12 = 1` contradiction).
8. `udg_tripleDiamondTip_free` (`T₁₀`-free: `3 × 3` Gram determinant `1 / 4 ≠ 0`).
9. `udg_stepOneTwoCirculant_free` (`C₁₁(1, 2)`-free: 11-step diamond-shift telescoping).
10. `udg_doubleDiamondBridge_free` (`D₁₁`-free: quadratic Vieta elimination over `(e₁, f₂)`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarUnitDistanceFractionalBound

/-! ## Graph-theoretic forbidden-subgraph predicates -/

/-- `G` contains no `K₄`. -/
def K4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)

/-- `G` contains no `K_{2,3}`. -/
def K23Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ p q r₁ r₂ r₃ : V, p ≠ q → r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
    ¬ (G.Adj p r₁ ∧ G.Adj p r₂ ∧ G.Adj p r₃ ∧ G.Adj q r₁ ∧ G.Adj q r₂ ∧ G.Adj q r₃)

/-- `G` contains no 5-wheel `W₅ = K₁ + C₅`. -/
def W5Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ hub : V, ∀ rim : Fin 5 → V,
    Function.Injective rim →
    ¬ ((∀ i : Fin 5, G.Adj hub (rim i)) ∧ (∀ i : Fin 5, G.Adj (rim i) (rim (i + 1))))

/-! ## Master algebraic lemmas in `ℝ × ℝ` -/

private lemma gram3_det_zero (u v w : ℝ × ℝ) :
    let guu := u.1 ^ 2 + u.2 ^ 2
    let gvv := v.1 ^ 2 + v.2 ^ 2
    let gww := w.1 ^ 2 + w.2 ^ 2
    let guv := u.1 * v.1 + u.2 * v.2
    let guw := u.1 * w.1 + u.2 * w.2
    let gvw := v.1 * w.1 + v.2 * w.2
    guu * (gvv * gww - gvw ^ 2) -
    guv * (guv * gww - gvw * guw) +
    guw * (guv * gvw - gvv * guw) = 0 := by
  dsimp
  ring

private lemma eq_zero_of_sq_add_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- **Forbidden subgraph 1 (`K₄`-free):** No planar unit-distance graph in `ℝ × ℝ` contains `K₄`. -/
theorem udg_k4_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : K4Free G := by
  intro a b c d ⟨hab, hac, had, hbc, hbd, hcd⟩
  have h1 := hUDG.2 hab
  have h2 := hUDG.2 hac
  have h3 := hUDG.2 had
  have h4 := hUDG.2 hbc
  have h5 := hUDG.2 hbd
  have h6 := hUDG.2 hcd
  dsimp [sqDist] at h1 h2 h3 h4 h5 h6
  let u : ℝ × ℝ := ((pts b).1 - (pts a).1, (pts b).2 - (pts a).2)
  let v : ℝ × ℝ := ((pts c).1 - (pts a).1, (pts c).2 - (pts a).2)
  let w : ℝ × ℝ := ((pts d).1 - (pts a).1, (pts d).2 - (pts a).2)
  have hgram := gram3_det_zero u v w
  dsimp [u, v, w] at hgram
  have hguu : ((pts b).1 - (pts a).1) ^ 2 + ((pts b).2 - (pts a).2) ^ 2 = 1 := by linarith
  have hgvv : ((pts c).1 - (pts a).1) ^ 2 + ((pts c).2 - (pts a).2) ^ 2 = 1 := by linarith
  have hgww : ((pts d).1 - (pts a).1) ^ 2 + ((pts d).2 - (pts a).2) ^ 2 = 1 := by linarith
  have hguv : ((pts b).1 - (pts a).1) * ((pts c).1 - (pts a).1) +
      ((pts b).2 - (pts a).2) * ((pts c).2 - (pts a).2) = 1 / 2 := by linarith
  have hguw : ((pts b).1 - (pts a).1) * ((pts d).1 - (pts a).1) +
      ((pts b).2 - (pts a).2) * ((pts d).2 - (pts a).2) = 1 / 2 := by linarith
  have hgvw : ((pts c).1 - (pts a).1) * ((pts d).1 - (pts a).1) +
      ((pts c).2 - (pts a).2) * ((pts d).2 - (pts a).2) = 1 / 2 := by linarith
  rw [hguu, hgvv, hgww, hguv, hguw, hgvw] at hgram
  norm_num at hgram

/-- Auxiliary two-circle projection lemma: for `p ≠ q` in `ℝ × ℝ`, any point `x` with
`sqDist x p = 1` and `sqDist x q = 1` is uniquely recovered from its signed perpendicular
coordinate `t_x`, whose square depends only on `p` and `q`. -/
private lemma two_circle_param {p q x : ℝ × ℝ}
    (hxp : sqDist x p = 1) (hxq : sqDist x q = 1) :
    let dx := p.1 - q.1
    let dy := p.2 - q.2
    let D := dx ^ 2 + dy ^ 2
    let rx := x.1 - (p.1 + q.1) / 2
    let ry := x.2 - (p.2 + q.2) / 2
    let t := -dy * rx + dx * ry
    D * rx = -dy * t ∧ D * ry = dx * t ∧ t ^ 2 = D * (1 - D / 4) := by
  dsimp [sqDist] at hxp hxq
  dsimp
  have hdot : (p.1 - q.1) * (x.1 - (p.1 + q.1) / 2) +
      (p.2 - q.2) * (x.2 - (p.2 + q.2) / 2) = 0 := by linarith
  have hnorm : (x.1 - (p.1 + q.1) / 2) ^ 2 + (x.2 - (p.2 + q.2) / 2) ^ 2 =
      1 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / 4 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (p.1 - q.1) * hdot
  · linear_combination (p.2 - q.2) * hdot
  · have hlag :
        ((p.1 - q.1) * (x.1 - (p.1 + q.1) / 2) + (p.2 - q.2) * (x.2 - (p.2 + q.2) / 2)) ^ 2 +
        (-(p.2 - q.2) * (x.1 - (p.1 + q.1) / 2) + (p.1 - q.1) * (x.2 - (p.2 + q.2) / 2)) ^ 2 =
        ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) *
          ((x.1 - (p.1 + q.1) / 2) ^ 2 + (x.2 - (p.2 + q.2) / 2) ^ 2) := by ring
    rw [hdot, hnorm] at hlag
    linarith

/-- **Forbidden subgraph 2 (`K_{2,3}`-free):** No planar unit-distance graph in `ℝ × ℝ` contains
`K_{2,3}`. -/
theorem udg_k23_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : K23Free G := by
  intro p q r₁ r₂ r₃ hpq hr12 hr13 hr23 ⟨hp1, hp2, hp3, hq1, hq2, hq3⟩
  have hpq_pts : pts p ≠ pts q := fun h => hpq (hUDG.1 h)
  let dx := (pts p).1 - (pts q).1
  let dy := (pts p).2 - (pts q).2
  let D := dx ^ 2 + dy ^ 2
  have hD_pos : 0 < D := by
    by_contra hle
    have hzero : dx ^ 2 + dy ^ 2 = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    rcases eq_zero_of_sq_add_sq_eq_zero hzero with ⟨hdx, hdy⟩
    apply hpq_pts
    ext <;> dsimp [dx, dy] at hdx hdy <;> linarith
  have P1 := two_circle_param (hUDG.2 hp1.symm) (hUDG.2 hq1.symm)
  have P2 := two_circle_param (hUDG.2 hp2.symm) (hUDG.2 hq2.symm)
  have P3 := two_circle_param (hUDG.2 hp3.symm) (hUDG.2 hq3.symm)
  let t1 := -dy * ((pts r₁).1 - ((pts p).1 + (pts q).1) / 2) +
      dx * ((pts r₁).2 - ((pts p).2 + (pts q).2) / 2)
  let t2 := -dy * ((pts r₂).1 - ((pts p).1 + (pts q).1) / 2) +
      dx * ((pts r₂).2 - ((pts p).2 + (pts q).2) / 2)
  let t3 := -dy * ((pts r₃).1 - ((pts p).1 + (pts q).1) / 2) +
      dx * ((pts r₃).2 - ((pts p).2 + (pts q).2) / 2)
  have ht12 : t1 ≠ t2 := by
    intro hEq
    apply hr12; apply hUDG.1; ext
    · have h1 : D * ((pts r₁).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t1 := P1.1
      have h2 : D * ((pts r₂).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t2 := P2.1
      rw [hEq] at h1
      nlinarith
    · have h1 : D * ((pts r₁).2 - ((pts p).2 + (pts q).2) / 2) = dx * t1 := P1.2.1
      have h2 : D * ((pts r₂).2 - ((pts p).2 + (pts q).2) / 2) = dx * t2 := P2.2.1
      rw [hEq] at h1
      nlinarith
  have ht13 : t1 ≠ t3 := by
    intro hEq
    apply hr13; apply hUDG.1; ext
    · have h1 : D * ((pts r₁).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t1 := P1.1
      have h3 : D * ((pts r₃).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t3 := P3.1
      rw [hEq] at h1
      nlinarith
    · have h1 : D * ((pts r₁).2 - ((pts p).2 + (pts q).2) / 2) = dx * t1 := P1.2.1
      have h3 : D * ((pts r₃).2 - ((pts p).2 + (pts q).2) / 2) = dx * t3 := P3.2.1
      rw [hEq] at h1
      nlinarith
  have ht23 : t2 ≠ t3 := by
    intro hEq
    apply hr23; apply hUDG.1; ext
    · have h2 : D * ((pts r₂).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t2 := P2.1
      have h3 : D * ((pts r₃).1 - ((pts p).1 + (pts q).1) / 2) = -dy * t3 := P3.1
      rw [hEq] at h2
      nlinarith
    · have h2 : D * ((pts r₂).2 - ((pts p).2 + (pts q).2) / 2) = dx * t2 := P2.2.1
      have h3 : D * ((pts r₃).2 - ((pts p).2 + (pts q).2) / 2) = dx * t3 := P3.2.1
      rw [hEq] at h2
      nlinarith
  have hsq12 : t1 ^ 2 = t2 ^ 2 := P1.2.2.trans P2.2.2.symm
  have hsq13 : t1 ^ 2 = t3 ^ 2 := P1.2.2.trans P3.2.2.symm
  have hsum12 : t1 + t2 = 0 := by
    rcases mul_eq_zero.mp (show (t1 - t2) * (t1 + t2) = 0 by linarith) with h | h
    · exact False.elim (ht12 (sub_eq_zero.mp h))
    · exact h
  have hsum13 : t1 + t3 = 0 := by
    rcases mul_eq_zero.mp (show (t1 - t3) * (t1 + t3) = 0 by linarith) with h | h
    · exact False.elim (ht13 (sub_eq_zero.mp h))
    · exact h
  exact ht23 (by linarith)

/-- **Master Unit-Diamond Lemma:** In `ℝ × ℝ`, if `p ~ q` have unit distance and `x ≠ y` are both
at unit distance from `p` and `q`, then `x + y = p + q` and `sqDist x y = 3`. -/
theorem diamond_sum_and_sqDist {p q x y : ℝ × ℝ}
    (hpq : sqDist p q = 1)
    (hxp : sqDist x p = 1) (hxq : sqDist x q = 1)
    (hyp : sqDist y p = 1) (hyq : sqDist y q = 1)
    (hxy : x ≠ y) :
    x.1 + y.1 = p.1 + q.1 ∧ x.2 + y.2 = p.2 + q.2 ∧ sqDist x y = 3 := by
  have Px := two_circle_param hxp hxq
  have Py := two_circle_param hyp hyq
  have hD : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := hpq
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  let rx := x.1 - (p.1 + q.1) / 2
  let ry := x.2 - (p.2 + q.2) / 2
  let sx := y.1 - (p.1 + q.1) / 2
  let sy := y.2 - (p.2 + q.2) / 2
  let tx := -dy * rx + dx * ry
  let ty := -dy * sx + dx * sy
  have hrx : rx = -dy * tx := by
    have h : ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * rx = -dy * tx := Px.1
    rw [hD, one_mul] at h; exact h
  have hry : ry = dx * tx := by
    have h : ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * ry = dx * tx := Px.2.1
    rw [hD, one_mul] at h; exact h
  have hsx : sx = -dy * ty := by
    have h : ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * sx = -dy * ty := Py.1
    rw [hD, one_mul] at h; exact h
  have hsy : sy = dx * ty := by
    have h : ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * sy = dx * ty := Py.2.1
    rw [hD, one_mul] at h; exact h
  have htx2 : tx ^ 2 = 3 / 4 := by
    have h : tx ^ 2 = ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) *
        (1 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / 4) := Px.2.2
    rw [hD] at h; linarith
  have hty2 : ty ^ 2 = 3 / 4 := by
    have h : ty ^ 2 = ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) *
        (1 - ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / 4) := Py.2.2
    rw [hD] at h; linarith
  have htx_ne : tx ≠ ty := by
    intro hEq
    apply hxy
    ext
    · have : rx = sx := by rw [hrx, hsx, hEq]
      dsimp [rx, sx] at this; linarith
    · have : ry = sy := by rw [hry, hsy, hEq]
      dsimp [ry, sy] at this; linarith
  have htsum : tx + ty = 0 := by
    rcases mul_eq_zero.mp (show (tx - ty) * (tx + ty) = 0 by linarith) with h | h
    · exact False.elim (htx_ne (sub_eq_zero.mp h))
    · exact h
  have hsum1 : x.1 + y.1 = p.1 + q.1 := by
    have : rx + sx = 0 := by rw [hrx, hsx]; linear_combination -dy * htsum
    dsimp [rx, sx] at this; linarith
  have hsum2 : x.2 + y.2 = p.2 + q.2 := by
    have : ry + sy = 0 := by rw [hry, hsy]; linear_combination dx * htsum
    dsimp [ry, sy] at this; linarith
  refine ⟨hsum1, hsum2, ?_⟩
  dsimp [sqDist]
  have hxmy1 : x.1 - y.1 = 2 * rx := by dsimp [rx]; linarith
  have hxmy2 : x.2 - y.2 = 2 * ry := by dsimp [ry]; linarith
  rw [hxmy1, hxmy2, hrx, hry]
  calc (2 * (-dy * tx)) ^ 2 + (2 * (dx * tx)) ^ 2
      = 4 * (dx ^ 2 + dy ^ 2) * tx ^ 2 := by ring
    _ = 4 * 1 * (3 / 4) := by rw [hD, htx2]
    _ = 3 := by norm_num
/-! ## Consequences of `diamond_sum_and_sqDist`: `P₄`-antipodality and hub obstructions -/

/-- Helper swapping symmetry of `sqDist`. -/
private lemma sqDist_comm (p q : ℝ × ℝ) : sqDist p q = sqDist q p := by
  dsimp [sqDist]; ring

/-- **`P₄` Antipodal Lemma:** If `h` is adjacent to `a, b, c, d` with `a ~ b ~ c ~ d` and
`a ≠ c`, `b ≠ d`, then `pts a + pts d = 2 • pts h` (`a` and `d` are antipodal on the unit circle
around `h`). -/
theorem p4_antipodal {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hha : G.Adj h a) (hhb : G.Adj h b) (hhc : G.Adj h c) (hhd : G.Adj h d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) :
    (pts a).1 + (pts d).1 = 2 * (pts h).1 ∧ (pts a).2 + (pts d).2 = 2 * (pts h).2 := by
  have D1 := diamond_sum_and_sqDist (hUDG.2 hhb)
    (hUDG.2 (hha.symm)) (hUDG.2 hab) (hUDG.2 (hhc.symm)) (hUDG.2 (hbc.symm))
    (fun hEq => hac (hUDG.1 hEq))
  have D2 := diamond_sum_and_sqDist (hUDG.2 hhc)
    (hUDG.2 (hhb.symm)) (hUDG.2 hbc) (hUDG.2 (hhd.symm)) (hUDG.2 (hcd.symm))
    (fun hEq => hbd (hUDG.1 hEq))
  exact ⟨by linarith [D1.1, D2.1], by linarith [D1.2.1, D2.2.1]⟩

/-- **Forbidden subgraph 3 (`A₆` — Antipodal `P₄`-Cap):** Hub `h` with `P₄(a - b - c - d)` in
`N(h)` (`a ≠ c`, `b ≠ d`) cannot have any vertex `w ≠ h` adjacent to both `a` and `d`. -/
theorem udg_antipodalPathCap_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h a b c d w : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hwh : w ≠ h)
    (hha : G.Adj h a) (hhb : G.Adj h b) (hhc : G.Adj h c) (hhd : G.Adj h d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hwa : G.Adj w a) (hwd : G.Adj w d) : False := by
  rcases p4_antipodal hUDG hac hbd hha hhb hhc hhd hab hbc hcd with ⟨hx, hy⟩
  have h1 := hUDG.2 hha
  have h2 := hUDG.2 hwa
  have h3 := hUDG.2 hwd
  dsimp [sqDist] at h1 h2 h3
  have hdx : (pts w).1 - (pts d).1 = 2 * ((pts w).1 - (pts h).1) - ((pts w).1 - (pts a).1) := by
    linarith
  have hdy : (pts w).2 - (pts d).2 = 2 * ((pts w).2 - (pts h).2) - ((pts w).2 - (pts a).2) := by
    linarith
  have hhx : (pts h).1 - (pts a).1 = ((pts w).1 - (pts a).1) - ((pts w).1 - (pts h).1) := by ring
  have hhy : (pts h).2 - (pts a).2 = ((pts w).2 - (pts a).2) - ((pts w).2 - (pts h).2) := by ring
  rw [hdx, hdy] at h3
  rw [hhx, hhy] at h1
  have hzero : ((pts w).1 - (pts h).1) ^ 2 + ((pts w).2 - (pts h).2) ^ 2 = 0 := by linarith
  rcases eq_zero_of_sq_add_sq_eq_zero hzero with ⟨hwx, hwy⟩
  apply hwh; apply hUDG.1; ext <;> linarith

/-- **Corollary (`W₅`-free):** Every planar unit-distance graph in `ℝ × ℝ` is `W₅`-free, since
deleting one spoke of `W₅` yields `A₆`. -/
theorem udg_w5_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) : W5Free G := by
  intro hub rim hrim ⟨hspokes, hcycle⟩
  have h02 : rim 0 ≠ rim 2 := fun h => by have := hrim h; revert this; decide
  have h13 : rim 1 ≠ rim 3 := fun h => by have := hrim h; revert this; decide
  have h4h : rim 4 ≠ hub := (G.ne_of_adj (hspokes 4)).symm
  have h40 : G.Adj (rim 4) (rim 0) := by simpa using hcycle 4
  exact udg_antipodalPathCap_free hUDG h02 h13 h4h
    (hspokes 0) (hspokes 1) (hspokes 2) (hspokes 3)
    (hcycle 0) (hcycle 1) (hcycle 2) h40 (hcycle 3).symm

/-- **Forbidden subgraph 4 (`C₇` — Extended `P₄`-Rhombus Cap):** Hub `h` with `P₄(a - b - c - d)`
in `N(h)`, rhombus tip `p ≠ h` adjacent to `a, b`, and vertex `w` adjacent to `p, d` forces
`sqDist p d = 7 ≤ 4`, contradiction. -/
theorem udg_extendedRhombusCap_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h a b c d p w : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hph : p ≠ h)
    (hha : G.Adj h a) (hhb : G.Adj h b) (hhc : G.Adj h c) (hhd : G.Adj h d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hwp : G.Adj w p) (hwd : G.Adj w d) : False := by
  rcases p4_antipodal hUDG hac hbd hha hhb hhc hhd hab hbc hcd with ⟨hadx, hady⟩
  have Dp := diamond_sum_and_sqDist (hUDG.2 hab)
    (hUDG.2 hha) (hUDG.2 hhb) (hUDG.2 hpa) (hUDG.2 hpb)
    (fun hEq => hph (hUDG.1 hEq.symm))
  have h1 := hUDG.2 hha
  have h2 := hUDG.2 hhb
  have h3 := hUDG.2 hab
  have h4 := hUDG.2 hwp
  have h5 := hUDG.2 hwd
  dsimp [sqDist] at h1 h2 h3 h4 h5
  have hpd7 : ((pts p).1 - (pts d).1) ^ 2 + ((pts p).2 - (pts d).2) ^ 2 = 7 := by
    have hpx : (pts p).1 - (pts d).1 =
        2 * ((pts a).1 - (pts h).1) + ((pts b).1 - (pts h).1) := by linarith [Dp.1]
    have hpy : (pts p).2 - (pts d).2 =
        2 * ((pts a).2 - (pts h).2) + ((pts b).2 - (pts h).2) := by linarith [Dp.2.1]
    rw [hpx, hpy]
    nlinarith
  have hpd_le4 : ((pts p).1 - (pts d).1) ^ 2 + ((pts p).2 - (pts d).2) ^ 2 ≤ 4 := by
    have htri :
        2 * (((pts w).1 - (pts p).1) ^ 2 + ((pts w).2 - (pts p).2) ^ 2) +
        2 * (((pts w).1 - (pts d).1) ^ 2 + ((pts w).2 - (pts d).2) ^ 2) -
        (((pts p).1 - (pts d).1) ^ 2 + ((pts p).2 - (pts d).2) ^ 2) =
        (2 * (pts w).1 - (pts p).1 - (pts d).1) ^ 2 +
        (2 * (pts w).2 - (pts p).2 - (pts d).2) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (pts w).1 - (pts p).1 - (pts d).1),
               sq_nonneg (2 * (pts w).2 - (pts p).2 - (pts d).2)]
  linarith

/-- **Forbidden subgraph 5 (`P₇`-Wheel):** Hub `h` with a 7-vertex path
`u₀ - u₁ - u₂ - u₃ - u₄ - u₅ - u₆` in `N(h)` (`u₀ ≠ u₂`, `u₁ ≠ u₃`, `u₃ ≠ u₅`, `u₄ ≠ u₆`,
`u₀ ≠ u₆`) forces `pts u₆ = pts u₀`, contradiction. -/
theorem udg_sevenPathWheel_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h u₀ u₁ u₂ u₃ u₄ u₅ u₆ : V}
    (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃) (h35 : u₃ ≠ u₅) (h46 : u₄ ≠ u₆) (h06 : u₀ ≠ u₆)
    (hh0 : G.Adj h u₀) (hh1 : G.Adj h u₁) (hh2 : G.Adj h u₂) (hh3 : G.Adj h u₃)
    (hh4 : G.Adj h u₄) (hh5 : G.Adj h u₅) (hh6 : G.Adj h u₆)
    (he01 : G.Adj u₀ u₁) (he12 : G.Adj u₁ u₂) (he23 : G.Adj u₂ u₃)
    (he34 : G.Adj u₃ u₄) (he45 : G.Adj u₄ u₅) (he56 : G.Adj u₅ u₆) : False := by
  rcases p4_antipodal hUDG h02 h13 hh0 hh1 hh2 hh3 he01 he12 he23 with ⟨hx1, hy1⟩
  rcases p4_antipodal hUDG h35 h46 hh3 hh4 hh5 hh6 he34 he45 he56 with ⟨hx2, hy2⟩
  apply h06; apply hUDG.1; ext <;> linarith

/-- **Forbidden subgraph 6 (`B₈` — Opposite Rhombus Chord on `P₅`):** Hub `h` with
`P₅(a - b - c - d - f)` in `N(h)` and opposite rhombus tips `p ≠ h` (`p ~ a, b`) and `q ≠ h`
(`q ~ d, f`) forces `sqDist p q = 12 ≠ 1`, so `p` and `q` cannot be adjacent. -/
theorem udg_oppositeRhombusChord_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h a b c d f p q : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ f) (hph : p ≠ h) (hqh : q ≠ h)
    (hha : G.Adj h a) (hhb : G.Adj h b) (hhc : G.Adj h c) (hhd : G.Adj h d) (hhf : G.Adj h f)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hdf : G.Adj d f)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hqd : G.Adj q d) (hqf : G.Adj q f)
    (hpq : G.Adj p q) : False := by
  rcases p4_antipodal hUDG hac hbd hha hhb hhc hhd hab hbc hcd with ⟨hadx, hady⟩
  rcases p4_antipodal hUDG hbd hce hhb hhc hhd hhf hbc hcd hdf with ⟨hbfx, hbfy⟩
  have Dp := diamond_sum_and_sqDist (hUDG.2 hab)
    (hUDG.2 hha) (hUDG.2 hhb) (hUDG.2 hpa) (hUDG.2 hpb)
    (fun hEq => hph (hUDG.1 hEq.symm))
  have Dq := diamond_sum_and_sqDist (hUDG.2 hdf)
    (hUDG.2 hhd) (hUDG.2 hhf) (hUDG.2 hqd) (hUDG.2 hqf)
    (fun hEq => hqh (hUDG.1 hEq.symm))
  have hpq1 := hUDG.2 hpq
  have hhp3 := Dp.2.2
  dsimp [sqDist] at hpq1 hhp3
  have hdiffx : (pts p).1 - (pts q).1 = 2 * ((pts p).1 - (pts h).1) := by
    linarith [Dp.1, Dq.1]
  have hdiffy : (pts p).2 - (pts q).2 = 2 * ((pts p).2 - (pts h).2) := by
    linarith [Dp.2.1, Dq.2.1]
  rw [hdiffx, hdiffy] at hpq1
  nlinarith

/-- **Forbidden subgraph 7 (`T₁₀` — Triple-Diamond Tip-Triangle):** Hub `h` sharing three unit
diamonds `{h, u₀, u₁, w₀}`, `{h, u₂, u₃, w₁}`, `{h, u₄, u₅, w₂}` (`w_i ≠ h`) whose tips
`{w₀, w₁, w₂}` form a `K₃` violates the 2D `3 × 3` Gram determinant (`1 / 4 ≠ 0`). -/
theorem udg_tripleDiamondTip_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h u₀ u₁ u₂ u₃ u₄ u₅ w₀ w₁ w₂ : V}
    (hw0 : w₀ ≠ h) (hw1 : w₁ ≠ h) (hw2 : w₂ ≠ h)
    (hh0 : G.Adj h u₀) (hh1 : G.Adj h u₁) (hu01 : G.Adj u₀ u₁)
    (hw00 : G.Adj w₀ u₀) (hw01 : G.Adj w₀ u₁)
    (hh2 : G.Adj h u₂) (hh3 : G.Adj h u₃) (hu23 : G.Adj u₂ u₃)
    (hw12 : G.Adj w₁ u₂) (hw13 : G.Adj w₁ u₃)
    (hh4 : G.Adj h u₄) (hh5 : G.Adj h u₅) (hu45 : G.Adj u₄ u₅)
    (hw24 : G.Adj w₂ u₄) (hw25 : G.Adj w₂ u₅)
    (hw01e : G.Adj w₀ w₁) (hw02e : G.Adj w₀ w₂) (hw12e : G.Adj w₁ w₂) : False := by
  have D0 := (diamond_sum_and_sqDist (hUDG.2 hu01)
    (hUDG.2 hh0) (hUDG.2 hh1) (hUDG.2 hw00) (hUDG.2 hw01)
    (fun hEq => hw0 (hUDG.1 hEq.symm))).2.2
  have D1 := (diamond_sum_and_sqDist (hUDG.2 hu23)
    (hUDG.2 hh2) (hUDG.2 hh3) (hUDG.2 hw12) (hUDG.2 hw13)
    (fun hEq => hw1 (hUDG.1 hEq.symm))).2.2
  have D2 := (diamond_sum_and_sqDist (hUDG.2 hu45)
    (hUDG.2 hh4) (hUDG.2 hh5) (hUDG.2 hw24) (hUDG.2 hw25)
    (fun hEq => hw2 (hUDG.1 hEq.symm))).2.2
  have E01 := hUDG.2 hw01e
  have E02 := hUDG.2 hw02e
  have E12 := hUDG.2 hw12e
  dsimp [sqDist] at D0 D1 D2 E01 E02 E12
  let U : ℝ × ℝ := ((pts w₀).1 - (pts h).1, (pts w₀).2 - (pts h).2)
  let W1 : ℝ × ℝ := ((pts w₁).1 - (pts h).1, (pts w₁).2 - (pts h).2)
  let W2 : ℝ × ℝ := ((pts w₂).1 - (pts h).1, (pts w₂).2 - (pts h).2)
  have hgram := gram3_det_zero U W1 W2
  dsimp [U, W1, W2] at hgram
  have hguu : ((pts w₀).1 - (pts h).1) ^ 2 + ((pts w₀).2 - (pts h).2) ^ 2 = 3 := by linarith
  have hgvv : ((pts w₁).1 - (pts h).1) ^ 2 + ((pts w₁).2 - (pts h).2) ^ 2 = 3 := by linarith
  have hgww : ((pts w₂).1 - (pts h).1) ^ 2 + ((pts w₂).2 - (pts h).2) ^ 2 = 3 := by linarith
  have hguv : ((pts w₀).1 - (pts h).1) * ((pts w₁).1 - (pts h).1) +
      ((pts w₀).2 - (pts h).2) * ((pts w₁).2 - (pts h).2) = 5 / 2 := by linarith
  have hguw : ((pts w₀).1 - (pts h).1) * ((pts w₂).1 - (pts h).1) +
      ((pts w₀).2 - (pts h).2) * ((pts w₂).2 - (pts h).2) = 5 / 2 := by linarith
  have hgvw : ((pts w₁).1 - (pts h).1) * ((pts w₂).1 - (pts h).1) +
      ((pts w₁).2 - (pts h).2) * ((pts w₂).2 - (pts h).2) = 5 / 2 := by linarith
  rw [hguu, hgvv, hgww, hguv, hguw, hgvw] at hgram
  norm_num at hgram
/-- **Forbidden subgraph 8 (`C₁₁(1, 2)` — Step-1,2 Circulant on 11 Vertices):** Eleven distinct
vertices `v : Fin 11 → V` with unit edges `(v i, v (i + 1))` and `(v i, v (i + 2))` for all
`i : Fin 11` force `pts (v (i + 3)) - pts (v (i + 1)) = pts (v (i + 2)) - pts (v i)`, whose 11-step
sum telescopes to `11 • (pts (v 2) - pts (v 0)) = 0`, contradicting `v 2 ≠ v 0`. -/
theorem udg_stepOneTwoCirculant_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) (v : Fin 11 → V) (hv : Function.Injective v)
    (hstep1 : ∀ i : Fin 11, G.Adj (v i) (v (i + 1)))
    (hstep2 : ∀ i : Fin 11, G.Adj (v i) (v (i + 2))) : False := by
  have hshift : ∀ i : Fin 11,
      (pts (v i)).1 + (pts (v (i + 3))).1 = (pts (v (i + 1))).1 + (pts (v (i + 2))).1 ∧
      (pts (v i)).2 + (pts (v (i + 3))).2 = (pts (v (i + 1))).2 + (pts (v (i + 2))).2 := by
    intro i
    have hne : v i ≠ v (i + 3) := by
      intro hEq
      have hsub := congrArg (fun x : Fin 11 => x - i) (hv hEq)
      simp only [sub_self, add_sub_cancel_left] at hsub
      revert hsub; decide
    have h12 : G.Adj (v (i + 1)) (v (i + 2)) := by
      have h := hstep1 (i + 1); rwa [add_assoc] at h
    have h13 : G.Adj (v (i + 1)) (v (i + 3)) := by
      have h := hstep2 (i + 1); rwa [add_assoc] at h
    have h23 : G.Adj (v (i + 2)) (v (i + 3)) := by
      have h := hstep1 (i + 2); rwa [add_assoc] at h
    have D := diamond_sum_and_sqDist (hUDG.2 h12)
      (hUDG.2 (hstep1 i)) (hUDG.2 (hstep2 i))
      (hUDG.2 h13.symm) (hUDG.2 h23.symm)
      (fun hEq => hne (hUDG.1 hEq))
    exact ⟨D.1, D.2.1⟩
  have s0 := hshift 0; have s1 := hshift 1; have s2 := hshift 2; have s3 := hshift 3
  have s4 := hshift 4; have s5 := hshift 5; have s6 := hshift 6; have s7 := hshift 7
  have s8 := hshift 8; have s9 := hshift 9; have s10 := hshift 10
  change (pts (v 0)).1 + (pts (v 3)).1 = (pts (v 1)).1 + (pts (v 2)).1 ∧
         (pts (v 0)).2 + (pts (v 3)).2 = (pts (v 1)).2 + (pts (v 2)).2 at s0
  change (pts (v 1)).1 + (pts (v 4)).1 = (pts (v 2)).1 + (pts (v 3)).1 ∧
         (pts (v 1)).2 + (pts (v 4)).2 = (pts (v 2)).2 + (pts (v 3)).2 at s1
  change (pts (v 2)).1 + (pts (v 5)).1 = (pts (v 3)).1 + (pts (v 4)).1 ∧
         (pts (v 2)).2 + (pts (v 5)).2 = (pts (v 3)).2 + (pts (v 4)).2 at s2
  change (pts (v 3)).1 + (pts (v 6)).1 = (pts (v 4)).1 + (pts (v 5)).1 ∧
         (pts (v 3)).2 + (pts (v 6)).2 = (pts (v 4)).2 + (pts (v 5)).2 at s3
  change (pts (v 4)).1 + (pts (v 7)).1 = (pts (v 5)).1 + (pts (v 6)).1 ∧
         (pts (v 4)).2 + (pts (v 7)).2 = (pts (v 5)).2 + (pts (v 6)).2 at s4
  change (pts (v 5)).1 + (pts (v 8)).1 = (pts (v 6)).1 + (pts (v 7)).1 ∧
         (pts (v 5)).2 + (pts (v 8)).2 = (pts (v 6)).2 + (pts (v 7)).2 at s5
  change (pts (v 6)).1 + (pts (v 9)).1 = (pts (v 7)).1 + (pts (v 8)).1 ∧
         (pts (v 6)).2 + (pts (v 9)).2 = (pts (v 7)).2 + (pts (v 8)).2 at s6
  change (pts (v 7)).1 + (pts (v 10)).1 = (pts (v 8)).1 + (pts (v 9)).1 ∧
         (pts (v 7)).2 + (pts (v 10)).2 = (pts (v 8)).2 + (pts (v 9)).2 at s7
  change (pts (v 8)).1 + (pts (v 0)).1 = (pts (v 9)).1 + (pts (v 10)).1 ∧
         (pts (v 8)).2 + (pts (v 0)).2 = (pts (v 9)).2 + (pts (v 10)).2 at s8
  change (pts (v 9)).1 + (pts (v 1)).1 = (pts (v 10)).1 + (pts (v 0)).1 ∧
         (pts (v 9)).2 + (pts (v 1)).2 = (pts (v 10)).2 + (pts (v 0)).2 at s9
  change (pts (v 10)).1 + (pts (v 2)).1 = (pts (v 0)).1 + (pts (v 1)).1 ∧
         (pts (v 10)).2 + (pts (v 2)).2 = (pts (v 0)).2 + (pts (v 1)).2 at s10
  have hEqPts : pts (v 2) = pts (v 0) := by
    ext
    · linarith [s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s8.1, s9.1, s10.1]
    · linarith [s0.2, s1.2, s2.2, s3.2, s4.2, s5.2, s6.2, s7.2, s8.2, s9.2, s10.2]
  have hv20 : (2 : Fin 11) = 0 := hv (hUDG.1 hEqPts)
  revert hv20; decide

/-- **Forbidden subgraph 9 (`D₁₁` — Double-Diamond `P₄`-Bridge):** Hub `h` with
`P₄(a - b - c - d)` in `N(h)`, tip `p₇` adjacent to `b` and linked to `d` via diamond
`{d, u₉, u₁₀, p₇}`, tip `p₈` adjacent to `c` and linked to `a` via diamond `{a, u₅, u₆, p₈}`, and
unit edge `p₇ ~ p₈` has no realization in `ℝ × ℝ`. -/
theorem udg_doubleDiamondBridge_free {V : Type*} {G : SimpleGraph V} {pts : V → ℝ × ℝ}
    (hUDG : IsUnitDistanceEmbedding G pts) {h a b c d u₅ u₆ p₇ p₈ u₉ u₁₀ : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hp7d : p₇ ≠ d) (hp8a : p₈ ≠ a)
    (hha : G.Adj h a) (hhb : G.Adj h b) (hhc : G.Adj h c) (hhd : G.Adj h d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hbp7 : G.Adj b p₇) (hcp8 : G.Adj c p₈) (hp78 : G.Adj p₇ p₈)
    (hau5 : G.Adj a u₅) (hau6 : G.Adj a u₆) (hu56 : G.Adj u₅ u₆)
    (hp8u5 : G.Adj p₈ u₅) (hp8u6 : G.Adj p₈ u₆)
    (hdu9 : G.Adj d u₉) (hdu10 : G.Adj d u₁₀) (hu910 : G.Adj u₉ u₁₀)
    (hp7u9 : G.Adj p₇ u₉) (hp7u10 : G.Adj p₇ u₁₀) : False := by
  rcases p4_antipodal hUDG hac hbd hha hhb hhc hhd hab hbc hcd with ⟨hadx, hady⟩
  have Dc := diamond_sum_and_sqDist (hUDG.2 hhb)
    (hUDG.2 hha.symm) (hUDG.2 hab) (hUDG.2 hhc.symm) (hUDG.2 hbc.symm)
    (fun hEq => hac (hUDG.1 hEq))
  have D7 := (diamond_sum_and_sqDist (hUDG.2 hu910)
    (hUDG.2 hdu9) (hUDG.2 hdu10) (hUDG.2 hp7u9) (hUDG.2 hp7u10)
    (fun hEq => hp7d (hUDG.1 hEq.symm))).2.2
  have D8 := (diamond_sum_and_sqDist (hUDG.2 hu56)
    (hUDG.2 hau5) (hUDG.2 hau6) (hUDG.2 hp8u5) (hUDG.2 hp8u6)
    (fun hEq => hp8a (hUDG.1 hEq.symm))).2.2
  have Eha := hUDG.2 hha
  have Ehb := hUDG.2 hhb
  have Eab := hUDG.2 hab
  have Eb7 := hUDG.2 hbp7
  have Ec8 := hUDG.2 hcp8
  have E78 := hUDG.2 hp78
  dsimp [sqDist] at D7 D8 Eha Ehb Eab Eb7 Ec8 E78
  -- Orthogonal vectors e1 = a - h (‖e1‖² = 1) and f2 = 2(b - h) - (a - h) (‖f2‖² = 3, ⟨e1, f2⟩ = 0)
  let e1x := (pts a).1 - (pts h).1
  let e1y := (pts a).2 - (pts h).2
  let b0x := (pts b).1 - (pts h).1
  let b0y := (pts b).2 - (pts h).2
  let f2x := 2 * b0x - e1x
  let f2y := 2 * b0y - e1y
  let v7x := (pts p₇).1 - (pts h).1
  let v7y := (pts p₇).2 - (pts h).2
  let v8x := (pts p₈).1 - (pts h).1
  let v8y := (pts p₈).2 - (pts h).2
  have he1_norm : e1x ^ 2 + e1y ^ 2 = 1 := by
    dsimp [e1x, e1y]; linarith [Eha]
  have hf2_norm : f2x ^ 2 + f2y ^ 2 = 3 := by
    dsimp [f2x, f2y, b0x, b0y, e1x, e1y]; linarith
  have hef_orth : e1x * f2x + e1y * f2y = 0 := by
    dsimp [f2x, f2y, b0x, b0y, e1x, e1y]; linarith
  -- Coordinates x7 = ⟨v7, e1⟩, y7 = ⟨v7, f2⟩, x8 = ⟨v8, e1⟩, y8 = ⟨v8, f2⟩
  let x7 := v7x * e1x + v7y * e1y
  let y7 := v7x * f2x + v7y * f2y
  let x8 := v8x * e1x + v8y * e1y
  let y8 := v8x * f2x + v8y * f2y
  -- 2D Parseval identity: 3 * ‖u‖² = 3 * ⟨u, e1⟩² + ⟨u, f2⟩²
  have hparseval : ∀ ux uy : ℝ,
      3 * (ux ^ 2 + uy ^ 2) = 3 * (ux * e1x + uy * e1y) ^ 2 + (ux * f2x + uy * f2y) ^ 2 := by
    intro ux uy
    have hdet2 : (e1y * f2x - e1x * f2y) ^ 2 = 3 := by
      have hid : (e1y * f2x - e1x * f2y) ^ 2 + (e1x * f2x + e1y * f2y) ^ 2 =
          (e1x ^ 2 + e1y ^ 2) * (f2x ^ 2 + f2y ^ 2) := by ring
      rw [hef_orth, he1_norm, hf2_norm] at hid
      linarith
    have hproj : (ux * f2x + uy * f2y) ^ 2 = 3 * (ux * e1y - uy * e1x) ^ 2 := by
      have hid : ((e1x ^ 2 + e1y ^ 2) * (ux * f2x + uy * f2y)) ^ 2 =
          ((ux * e1x + uy * e1y) * (e1x * f2x + e1y * f2y) +
           (ux * e1y - uy * e1x) * (e1y * f2x - e1x * f2y)) ^ 2 := by ring
      rw [he1_norm, hef_orth] at hid
      calc (ux * f2x + uy * f2y) ^ 2
          = ((ux * e1y - uy * e1x) * (e1y * f2x - e1x * f2y)) ^ 2 := by linarith
        _ = (ux * e1y - uy * e1x) ^ 2 * (e1y * f2x - e1x * f2y) ^ 2 := by ring
        _ = 3 * (ux * e1y - uy * e1x) ^ 2 := by rw [hdet2]; ring
    have hnorm_split :
        (e1x ^ 2 + e1y ^ 2) * (ux ^ 2 + uy ^ 2) =
        (ux * e1x + uy * e1y) ^ 2 + (ux * e1y - uy * e1x) ^ 2 := by ring
    rw [he1_norm] at hnorm_split
    linarith
  -- Deduce 6 * x7^2 - 3 * x7 - 1 = 0 and y7 = 2 - 3 * x7
  have hv7_norm : v7x ^ 2 + v7y ^ 2 = 2 - 2 * x7 := by
    have hd1 : (pts d).1 - (pts p₇).1 = -(v7x + e1x) := by dsimp [v7x, e1x]; linarith
    have hd2 : (pts d).2 - (pts p₇).2 = -(v7y + e1y) := by dsimp [v7y, e1y]; linarith
    rw [hd1, hd2] at D7
    dsimp [x7]
    linarith [he1_norm, D7]
  have hy7 : y7 = 2 - 3 * x7 := by
    have hb1 : (pts b).1 - (pts p₇).1 = b0x - v7x := by dsimp [b0x, v7x]; ring
    have hb2 : (pts b).2 - (pts p₇).2 = b0y - v7y := by dsimp [b0y, v7y]; ring
    rw [hb1, hb2] at Eb7
    have hdotb : 2 * (v7x * b0x + v7y * b0y) = x7 + y7 := by
      dsimp [x7, y7, f2x, f2y]; ring
    linarith [Ehb, hv7_norm, Eb7, hdotb]
  have hq7 : 6 * x7 ^ 2 - 3 * x7 - 1 = 0 := by
    have hp7 := hparseval v7x v7y
    change 3 * (v7x ^ 2 + v7y ^ 2) = 3 * x7 ^ 2 + y7 ^ 2 at hp7
    rw [hv7_norm, hy7] at hp7
    linarith
  -- Deduce 6 * x8^2 + 3 * x8 - 1 = 0 and y8 = 2 + 3 * x8
  have hv8_norm : v8x ^ 2 + v8y ^ 2 = 2 + 2 * x8 := by
    have ha1 : (pts a).1 - (pts p₈).1 = e1x - v8x := by dsimp [v8x, e1x]; ring
    have ha2 : (pts a).2 - (pts p₈).2 = e1y - v8y := by dsimp [v8y, e1y]; ring
    rw [ha1, ha2] at D8
    dsimp [x8]
    linarith [he1_norm, D8]
  have hy8 : y8 = 2 + 3 * x8 := by
    have hc1 : (pts c).1 - (pts p₈).1 = (b0x - e1x) - v8x := by
      dsimp [b0x, e1x, v8x]; linarith [Dc.1]
    have hc2 : (pts c).2 - (pts p₈).2 = (b0y - e1y) - v8y := by
      dsimp [b0y, e1y, v8y]; linarith [Dc.2.1]
    rw [hc1, hc2] at Ec8
    have hc_norm : (b0x - e1x) ^ 2 + (b0y - e1y) ^ 2 = 1 := by
      dsimp [b0x, b0y, e1x, e1y]; linarith [Eab]
    have hdotc : 2 * (v8x * (b0x - e1x) + v8y * (b0y - e1y)) = -x8 + y8 := by
      dsimp [x8, y8, f2x, f2y]; ring
    linarith [hc_norm, hv8_norm, Ec8, hdotc]
  have hq8 : 6 * x8 ^ 2 + 3 * x8 - 1 = 0 := by
    have hp8 := hparseval v8x v8y
    change 3 * (v8x ^ 2 + v8y ^ 2) = 3 * x8 ^ 2 + y8 ^ 2 at hp8
    rw [hv8_norm, hy8] at hp8
    linarith
  -- Parseval on p7 - p8 gives 3 * ‖p7 - p8‖² = 3 * (x7 - x8)² + (y7 - y8)² = 3
  have hd78 : 3 * (x7 - x8) ^ 2 + (y7 - y8) ^ 2 = 3 := by
    have hp78_p := hparseval (v7x - v8x) (v7y - v8y)
    have h1 : (v7x - v8x) ^ 2 + (v7y - v8y) ^ 2 = 1 := by
      have hx : (pts p₇).1 - (pts p₈).1 = v7x - v8x := by dsimp [v7x, v8x]; ring
      have hy : (pts p₇).2 - (pts p₈).2 = v7y - v8y := by dsimp [v7y, v8y]; ring
      rw [← hx, ← hy]; exact E78
    have h2 : (v7x - v8x) * e1x + (v7y - v8y) * e1y = x7 - x8 := by dsimp [x7, x8]; ring
    have h3 : (v7x - v8x) * f2x + (v7y - v8y) * f2y = y7 - y8 := by dsimp [y7, y8]; ring
    rw [h1, h2, h3] at hp78_p
    linarith
  -- Vieta split: (x7 + x8) * (6 * (x7 - x8) - 3) = 0
  have hvieta : (x7 + x8) * (6 * (x7 - x8) - 3) = 0 := by
    linear_combination hq7 - hq8
  rcases mul_eq_zero.mp hvieta with hsum | hdiff
  · have hx8_eq : x8 = -x7 := by linarith
    have hy_eq : y7 - y8 = 0 := by rw [hy7, hy8, hx8_eq]; ring
    rw [hy_eq, hx8_eq] at hd78
    have hx7_sq : 4 * x7 ^ 2 = 1 := by
      have : 3 * (x7 - -x7) ^ 2 + (0 : ℝ) ^ 2 = 12 * x7 ^ 2 := by ring
      linarith
    have hx7_lin : 6 * x7 = 1 := by linear_combination 3 * hx7_sq - 2 * hq7
    have hsq_bad : (6 * x7) ^ 2 = 9 * (4 * x7 ^ 2) := by ring
    rw [hx7_lin, hx7_sq] at hsq_bad
    norm_num at hsq_bad
  · have hxm : x7 - x8 = 1 / 2 := by linarith
    have hym : y7 - y8 = -3 * (x7 + x8) := by rw [hy7, hy8]; ring
    have hsum_sq : (x7 + x8) ^ 2 = 11 / 12 := by
      have h1 : x7 + x8 = 2 * x7 - 1 / 2 := by linarith
      rw [h1]
      linear_combination (2 / 3 : ℝ) * hq7
    rw [hxm, hym] at hd78
    have h9 : 3 * ((1 : ℝ) / 2) ^ 2 + (-3 * (x7 + x8)) ^ 2 = 3 / 4 + 9 * (x7 + x8) ^ 2 := by ring
    rw [h9, hsum_sq] at hd78
    norm_num at hd78

/-- In any `K_{2,3}`-free graph on `Fin (n + 1)` with minimum degree at least `3` where vertex `0`
has neighborhood `{1, ..., d}`, every non-neighbor `w` of `0` (`d < w.val`) has at least one
neighbor `z` in `{d + 1, ..., n}` (`d < z.val`), since `w` can have at most two neighbors in
`{1, ..., d}` without forming a `K_{2,3}` with `0`. -/
theorem nonneighbor_exists_adj_gt {n d : ℕ} {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj]
    (hk23 : K23Free G) (hmin : ∀ v : Fin (n + 1), 3 ≤ G.degree v)
    (hstar : ∀ i : Fin (n + 1), i ≠ 0 → (G.Adj 0 i ↔ i.val ≤ d))
    (w : Fin (n + 1)) (hw : d < w.val) :
    ∃ z : Fin (n + 1), d < z.val ∧ G.Adj w z := by
  by_contra hnone
  have hnone' : ∀ z : Fin (n + 1), d < z.val → ¬ G.Adj w z := fun z hz hadj => hnone ⟨z, hz, hadj⟩
  have hw0 : (0 : Fin (n + 1)) ≠ w := fun h => by
    have hval := congrArg Fin.val h; dsimp at hval; omega
  have hnot0w : ¬ G.Adj 0 w := fun hadj => by
    have hle := (hstar w hw0.symm).mp hadj; omega
  have hcard : 2 < (G.neighborFinset w).card := by
    change 2 < G.degree w; have := hmin w; omega
  rcases Finset.two_lt_card.mp hcard with ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩
  rw [SimpleGraph.mem_neighborFinset] at hr₁ hr₂ hr₃
  have hle1 : r₁.val ≤ d := by
    by_contra hgt; exact hnone' r₁ (by omega) hr₁
  have hle2 : r₂.val ≤ d := by
    by_contra hgt; exact hnone' r₂ (by omega) hr₂
  have hle3 : r₃.val ≤ d := by
    by_contra hgt; exact hnone' r₃ (by omega) hr₃
  have hr1_ne0 : r₁ ≠ 0 := fun h => hnot0w (h ▸ hr₁.symm)
  have hr2_ne0 : r₂ ≠ 0 := fun h => hnot0w (h ▸ hr₂.symm)
  have hr3_ne0 : r₃ ≠ 0 := fun h => hnot0w (h ▸ hr₃.symm)
  exact hk23 0 w r₁ r₂ r₃ hw0 h12 h13 h23
    ⟨(hstar r₁ hr1_ne0).mpr hle1, (hstar r₂ hr2_ne0).mpr hle2, (hstar r₃ hr3_ne0).mpr hle3,
     hr₁, hr₂, hr₃⟩

end TruthMines.PlanarUnitDistanceFractionalBound
