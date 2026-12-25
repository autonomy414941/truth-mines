module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.RectilinearCrossingNumber.Statement

/-!
# Foundations for the Rectilinear Crossing Number of `K_n`

This module formalizes planar point configurations in general position, 4-point convex position,
the rectilinear crossing count `cr_bar(S)`, exact integer-coordinate embeddings, the 4-point
hull-edge / same-side double-counting identity, and the pairwise imbalance identity

`8 * cr_bar(S) = ∑_{p ≠ q} D(S, p, q)^2 - n * (n - 1) * (n - 2)`.
-/

@[expose] public section

namespace TruthMines.Results.RectilinearCrossingNumber

open scoped BigOperators

/-- Integer-coordinate determinant for exact kernel evaluation. -/
def intOrient (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def intPoint (p : ℤ × ℤ) : Point := ((p.1 : ℝ), (p.2 : ℝ))

lemma intPoint_injective : Function.Injective intPoint := by
  intro a b h
  simp only [intPoint, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma orient_intPoint (p q r : ℤ × ℤ) :
    orient (intPoint p) (intPoint q) (intPoint r) = (intOrient p q r : ℝ) := by
  simp only [orient, intPoint, intOrient]
  push_cast
  ring

lemma orient_self_left (p q : Point) : orient p p q = 0 := by simp [orient]
lemma orient_self_mid (p q : Point) : orient p q p = 0 := by simp only [orient]; ring
lemma orient_self_right (p q : Point) : orient p q q = 0 := by simp only [orient]; ring
lemma orient_swap_left (p q r : Point) : orient q p r = -orient p q r := by simp [orient]; ring
lemma orient_swap_right (p q r : Point) : orient p r q = -orient p q r := by simp [orient]; ring
lemma orient_cyclic (p q r : Point) : orient q r p = orient p q r := by simp [orient]; ring

lemma orient_syzygy_sum (a b c d : Point) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  simp [orient]; ring

lemma orient_syzygy_fst (a b c d : Point) :
    orient b c d * a.1 - orient a c d * b.1 + orient a b d * c.1 - orient a b c * d.1 = 0 := by
  simp [orient]; ring

lemma orient_syzygy_snd (a b c d : Point) :
    orient b c d * a.2 - orient a c d * b.2 + orient a b d * c.2 - orient a b c * d.2 = 0 := by
  simp [orient]; ring

lemma generalPosition_subset {S T : Finset Point} (hTS : T ⊆ S) (hS : GeneralPosition S) :
    GeneralPosition T :=
  fun p hp q hq r hr hpq hpr hqr => hS p (hTS hp) q (hTS hq) r (hTS hr) hpq hpr hqr

lemma mem_convexHull_triangle_of_pos_syzygy {a b c p : Point}
    (ua ub uc up : ℝ) (hua : 0 ≤ ua) (hub : 0 ≤ ub) (huc : 0 ≤ uc) (hup : 0 < up)
    (hsum : ua + ub + uc = up)
    (hfst : ua * a.1 + ub * b.1 + uc * c.1 = up * p.1)
    (hsnd : ua * a.2 + ub * b.2 + uc * c.2 = up * p.2) :
    p ∈ convexHull ℝ ({a, b, c} : Set Point) := by
  have hup0 : up ≠ 0 := ne_of_gt hup
  have h0 : 0 ≤ ua / up := div_nonneg hua hup.le
  have h1 : 0 ≤ ub / up := div_nonneg hub hup.le
  have h2 : 0 ≤ uc / up := div_nonneg huc hup.le
  have hcomb : (ua / up) • a + (ub / up) • b + (uc / up) • c = p := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · field_simp [hup0]; linarith
    · field_simp [hup0]; linarith
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set Point) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set Point) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set Point) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [← hcomb]
  have hcv : Convex ℝ (convexHull ℝ ({a, b, c} : Set Point)) := convex_convexHull ℝ _
  by_cases h01 : ua / up + ub / up = 0
  · have hua0 : ua / up = 0 := by linarith
    have hub0 : ub / up = 0 := by linarith
    have huc1 : uc / up = 1 := by
      field_simp [hup0] at h01 ⊢
      linarith
    simp [hua0, hub0, huc1, hc]
  · have h01_pos : 0 < ua / up + ub / up := lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm h01)
    have h01_ne : ua / up + ub / up ≠ 0 := ne_of_gt h01_pos
    let s := ua / up + ub / up
    have huaub_ne : ua + ub ≠ 0 := by
      intro h
      apply h01_ne
      field_simp [hup0]
      linarith
    have hab : (ua / up / s) • a + (ub / up / s) • b ∈ convexHull ℝ ({a, b, c} : Set Point) :=
      hcv ha hb (div_nonneg h0 h01_pos.le) (div_nonneg h1 h01_pos.le) (by
        dsimp [s]; field_simp [h01_ne, huaub_ne])
    have hall : s • ((ua / up / s) • a + (ub / up / s) • b) + (uc / up) • c ∈
        convexHull ℝ ({a, b, c} : Set Point) :=
      hcv hab hc h01_pos.le h2 (by dsimp [s]; field_simp [hup0]; exact hsum)
    convert hall using 1
    simp only [smul_add, smul_smul, s]
    have hca : (ua / up + ub / up) * (ua / up / (ua / up + ub / up)) = ua / up := by
      field_simp [h01_ne, huaub_ne]
    have hcb : (ua / up + ub / up) * (ub / up / (ua / up + ub / up)) = ub / up := by
      field_simp [h01_ne, huaub_ne]
    rw [hca, hcb]

lemma mem_convexHull_triangle_orient_signs {a b c p : Point}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp : p ∈ convexHull ℝ ({a, b, c} : Set Point)) :
    ∃ wa wb wc : ℝ, 0 ≤ wa ∧ 0 ≤ wb ∧ 0 ≤ wc ∧ wa + wb + wc = 1 ∧
      orient b c p = wa * orient a b c ∧
      orient a c p = -wb * orient a b c ∧
      orient a b p = wc * orient a b c := by
  have hmem : p ∈ convexHull ℝ (({a, b, c} : Finset Point) : Set Point) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using hp
  rw [Finset.convexHull_eq] at hmem
  rcases hmem with ⟨w, hw0, hw1, hwp⟩
  have hsum : w a + w b + w c = 1 := by
    have hs := hw1
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hs
    linarith
  have hcm : w a • a + w b • b + w c • c = p := by
    have h1 := hwp
    rw [Finset.centerMass, hw1, inv_one, one_smul,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at h1
    simpa [id_eq, add_assoc] using h1
  have hpx : w a * a.1 + w b * b.1 + w c * c.1 = p.1 := by
    have hx := congrArg Prod.fst hcm
    simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hx
  have hpy : w a * a.2 + w b * b.2 + w c * c.2 = p.2 := by
    have hy := congrArg Prod.snd hcm
    simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using hy
  refine ⟨w a, w b, w c, hw0 a (by simp), hw0 b (by simp), hw0 c (by simp), hsum, ?_, ?_, ?_⟩
  · have hwa : w a = 1 - w b - w c := by linarith
    simp only [orient]; rw [← hpx, ← hpy, hwa]; ring
  · have hwb : w b = 1 - w a - w c := by linarith
    simp only [orient]; rw [← hpx, ← hpy, hwb]; ring
  · have hwc : w c = 1 - w a - w b := by linarith
    simp only [orient]; rw [← hpx, ← hpy, hwc]; ring

/-- Number of points in `S \ {p, q}` strictly to the left of `p → q`. -/
noncomputable def leftCount (S : Finset Point) (p q : Point) : ℕ := by
  classical
  exact (((S.erase p).erase q).filter (fun r => 0 < orient p q r)).card

/-- Number of points in `S \ {p, q}` strictly to the right of `p → q`. -/
noncomputable def rightCount (S : Finset Point) (p q : Point) : ℕ := by
  classical
  exact (((S.erase p).erase q).filter (fun r => orient p q r < 0)).card

/-- Signed imbalance `D(S, p, q) = leftCount - rightCount`. -/
noncomputable def imbalance (S : Finset Point) (p q : Point) : ℤ :=
  (leftCount S p q : ℤ) - (rightCount S p q : ℤ)

lemma leftCount_add_rightCount {S : Finset Point} (hS : GeneralPosition S)
    {p q : Point} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    leftCount S p q + rightCount S p q = S.card - 2 := by
  classical
  let R := (S.erase p).erase q
  have hRcard : R.card = S.card - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  have hdisj : Disjoint (R.filter (fun r => 0 < orient p q r))
      (R.filter (fun r => orient p q r < 0)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    linarith
  have hunion : R.filter (fun r => 0 < orient p q r) ∪
      R.filter (fun r => orient p q r < 0) = R := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hr
      have hrS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
      have hne : orient p q r ≠ 0 := hS p hp q hq r hrS hpq hrp.symm hrq.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hr, hlt⟩
      · exact Or.inl ⟨hr, hgt⟩
  rw [leftCount, rightCount, ← Finset.card_union_of_disjoint hdisj, hunion, hRcard]

/-- Ordered pairs `(p, q)` in `Q.offDiag` whose remaining points in `Q` all lie on the same
strict side of `p → q` (either all positive or all negative). -/
noncomputable def sameSideOrderedCount (Q : Finset Point) : ℕ := by
  classical
  exact (Q.offDiag.filter (fun pq =>
    (∀ r ∈ Q, r ≠ pq.1 → r ≠ pq.2 → 0 < orient pq.1 pq.2 r) ∨
    (∀ r ∈ Q, r ≠ pq.1 → r ≠ pq.2 → orient pq.1 pq.2 r < 0))).card

private lemma mem_triangle_iff_orient_signs {a b c p : Point}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ho_abc : orient a b c ≠ 0) (ho_bcp : orient b c p ≠ 0)
    (ho_acp : orient a c p ≠ 0) (ho_abp : orient a b p ≠ 0) :
    p ∈ convexHull ℝ ({a, b, c} : Set Point) ↔
      0 < orient b c p * orient a b c ∧
      orient a c p * orient a b c < 0 ∧
      0 < orient a b p * orient a b c := by
  constructor
  · intro hp
    rcases mem_convexHull_triangle_orient_signs hab hac hbc hp with
      ⟨wa, wb, wc, hwa, hwb, hwc, _, h1, h2, h3⟩
    have hwa_pos : 0 < wa := by
      by_contra h
      have h0 : wa = 0 := by linarith
      rw [h0, zero_mul] at h1
      exact ho_bcp h1
    have hwb_pos : 0 < wb := by
      by_contra h
      have h0 : wb = 0 := by linarith
      rw [h0, neg_zero, zero_mul] at h2
      exact ho_acp h2
    have hwc_pos : 0 < wc := by
      by_contra h
      have h0 : wc = 0 := by linarith
      rw [h0, zero_mul] at h3
      exact ho_abp h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, mul_assoc]
      exact mul_pos hwa_pos (mul_self_pos.mpr ho_abc)
    · rw [h2]
      nlinarith [mul_pos hwb_pos (mul_self_pos.mpr ho_abc)]
    · rw [h3, mul_assoc]
      exact mul_pos hwc_pos (mul_self_pos.mpr ho_abc)
  · rintro ⟨h1, h2, h3⟩
    have hsyz := orient_syzygy_sum a b c p
    have hfst := orient_syzygy_fst a b c p
    have hsnd := orient_syzygy_snd a b c p
    rcases lt_or_gt_of_ne ho_abc with hneg | hpos
    · have ho1 : orient b c p < 0 := by nlinarith
      have ho2 : 0 < orient a c p := by nlinarith
      have ho3 : orient a b p < 0 := by nlinarith
      exact mem_convexHull_triangle_of_pos_syzygy (-orient b c p) (orient a c p) (-orient a b p)
        (-orient a b c) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
    · have ho1 : 0 < orient b c p := by nlinarith
      have ho2 : orient a c p < 0 := by nlinarith
      have ho3 : 0 < orient a b p := by nlinarith
      exact mem_convexHull_triangle_of_pos_syzygy (orient b c p) (-orient a c p) (orient a b p)
        (orient a b c) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)

private lemma four_sign_count_bool (b0 b1 b2 b3 : Bool)
    (hvalid : !(b0 == true && b1 == true && b2 == true && b3 == true) &&
              !(b0 == false && b1 == false && b2 == false && b3 == false)) :
    (let c (x y : Bool) : ℕ := if x != y then 1 else 0
     let threeOne : Bool :=
       (b0 == !b3 && b1 == !b3 && b2 == !b3) ||
       (b0 == !b2 && b1 == !b2 && b3 == !b2) ||
       (b0 == !b1 && b2 == !b1 && b3 == !b1) ||
       (b1 == !b0 && b2 == !b0 && b3 == !b0)
     c b0 b1 + c b0 b2 + c b0 b3 + c b1 b2 + c b1 b3 + c b2 b3 =
       if threeOne then 3 else 4) := by
  revert b0 b1 b2 b3 hvalid
  decide

private lemma opp_sign_iff_bool {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y < 0) ↔ (decide (x < 0) != decide (y < 0)) = true := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [hx', hy', not_lt.mpr (mul_pos_of_neg_of_neg hx' hy').le]
  · simp [hx', not_lt.mpr hy'.le, mul_neg_of_neg_of_pos hx' hy']
  · simp [hy', not_lt.mpr hx'.le, mul_neg_of_pos_of_neg hx' hy']
  · simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le, not_lt.mpr (mul_pos hx' hy').le]

private lemma pos_mul_neg_iff_bool {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (0 < x * (-y)) ↔ (decide (x < 0) == !decide (y < 0)) = true := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
  rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [hx', hy']; nlinarith
  · simp [hx', not_lt.mpr hy'.le]; nlinarith
  · simp [hy', not_lt.mpr hx'.le]; nlinarith
  · simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le]; nlinarith

lemma exists_four_distinct_of_card_eq_four {α : Type*} [DecidableEq α] {Q : Finset α}
    (hQ : Q.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Q = ({a, b, c, d} : Finset α) := by
  have h1 : Q.Nonempty := Finset.card_pos.mp (by omega)
  rcases h1 with ⟨a, ha⟩
  have hcard1 : (Q.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hQ]
  have h2 : (Q.erase a).Nonempty := Finset.card_pos.mp (by omega)
  rcases h2 with ⟨b, hb⟩
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hbQ : b ∈ Q := Finset.mem_of_mem_erase hb
  have hcard2 : ((Q.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hcard1]
  have h3 : ((Q.erase a).erase b).Nonempty := Finset.card_pos.mp (by omega)
  rcases h3 with ⟨c, hc⟩
  have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
  have hcQ : c ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hcard3 : (((Q.erase a).erase b).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc, hcard2]
  rcases Finset.card_eq_one.mp hcard3 with ⟨d, hd_eq⟩
  have hd : d ∈ ((Q.erase a).erase b).erase c := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
  have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
  have hdQ : d ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    by_cases hxc : x = c
    · simp [hxc]
    have hx_mem : x ∈ ((Q.erase a).erase b).erase c :=
      Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
    rw [hd_eq, Finset.mem_singleton] at hx_mem
    simp [hx_mem]
  · rw [hQ]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]

open Classical in
set_option maxHeartbeats 800000 in
lemma sameSideOrderedCount_four {Q : Finset Point} (hQ : Q.card = 4) (hgp : GeneralPosition Q) :
    sameSideOrderedCount Q = if InConvexPosition Q then 8 else 6 := by
  classical
  rcases exists_four_distinct_of_card_eq_four hQ with
    ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  let u0 := orient b c d
  let u1 := -orient a c d
  let u2 := orient a b d
  let u3 := -orient a b c
  have hu0 : u0 ≠ 0 := hgp b (by simp) c (by simp) d (by simp) hbc hbd hcd
  have hu1 : u1 ≠ 0 := neg_ne_zero.mpr (hgp a (by simp) c (by simp) d (by simp) hac had hcd)
  have hu2 : u2 ≠ 0 := hgp a (by simp) b (by simp) d (by simp) hab had hbd
  have hu3 : u3 ≠ 0 := neg_ne_zero.mpr (hgp a (by simp) b (by simp) c (by simp) hab hac hbc)
  have hsum : u0 + u1 + u2 + u3 = 0 := by
    dsimp [u0, u1, u2, u3]
    linarith [orient_syzygy_sum a b c d]
  let b0 := decide (u0 < 0)
  let b1 := decide (u1 < 0)
  let b2 := decide (u2 < 0)
  let b3 := decide (u3 < 0)
  have hvalid : !(b0 == true && b1 == true && b2 == true && b3 == true) &&
                !(b0 == false && b1 == false && b2 == false && b3 == false) = true := by
    by_contra hv
    have hcases : (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) ∨
        (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) := by
      revert hv; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · simp only [b0, b1, b2, b3, decide_eq_true_eq] at h0 h1 h2 h3; linarith
    · simp only [b0, b1, b2, b3, decide_eq_false_iff_not, not_lt] at h0 h1 h2 h3
      have : u0 > 0 := lt_of_le_of_ne h0 hu0.symm
      linarith
  have hcount := four_sign_count_bool b0 b1 b2 b3 hvalid
  -- Relate `InConvexPosition {a,b,c,d}` to `threeOne`
  have hnot_conv : (¬ InConvexPosition ({a, b, c, d} : Finset Point)) ↔
      ((b0 == !b3 && b1 == !b3 && b2 == !b3) ||
       (b0 == !b2 && b1 == !b2 && b3 == !b2) ||
       (b0 == !b1 && b2 == !b1 && b3 == !b1) ||
       (b1 == !b0 && b2 == !b0 && b3 == !b0)) = true := by
    have hd_er : ({a, b, c, d} : Finset Point).erase d = {a, b, c} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxd, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hxd
      · rintro (rfl | rfl | rfl)
        · exact ⟨had, Or.inl rfl⟩
        · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
        · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
    have hc_er : ({a, b, c, d} : Finset Point).erase c = {a, b, d} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxc, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hxc
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hac, Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
        · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have hb_er : ({a, b, c, d} : Finset Point).erase b = {a, c, d} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxb, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hxb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hab, Or.inl rfl⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have ha_er : ({a, b, c, d} : Finset Point).erase a = {b, c, d} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hxa
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have h_bcd : orient b c d = u0 := rfl
    have h_acd : orient a c d = -u1 := by dsimp [u1]; ring
    have h_abd : orient a b d = u2 := rfl
    have h_abc : orient a b c = -u3 := by dsimp [u3]; ring
    have h_bdc : orient b d c = -u0 := by rw [orient_swap_right, h_bcd]
    have h_adc : orient a d c = u1 := by rw [orient_swap_right, h_acd]; ring
    have h_cdb : orient c d b = u0 := by rw [orient_cyclic b c d, h_bcd]
    have h_adb : orient a d b = -u2 := by rw [orient_swap_right, h_abd]
    have h_acb : orient a c b = u3 := by rw [orient_swap_right, h_abc]; ring
    have h_cda : orient c d a = -u1 := by rw [orient_cyclic a c d, h_acd]
    have h_bda : orient b d a = u2 := by rw [orient_cyclic a b d, h_abd]
    have h_bca : orient b c a = -u3 := by rw [orient_cyclic a b c, h_abc]
    have hd_iff : d ∈ convexHull ℝ ({a, b, c} : Set Point) ↔
        (b0 == !b3 && b1 == !b3 && b2 == !b3) = true := by
      rw [mem_triangle_iff_orient_signs hab hac hbc (by rw [h_abc]; exact neg_ne_zero.mpr hu3)
        (by rw [h_bcd]; exact hu0) (by rw [h_acd]; exact neg_ne_zero.mpr hu1) (by rw [h_abd]; exact hu2)]
      have p0 := pos_mul_neg_iff_bool hu0 hu3
      have p1 := pos_mul_neg_iff_bool hu1 hu3
      have p2 := pos_mul_neg_iff_bool hu2 hu3
      rw [h_bcd, h_acd, h_abd, h_abc]
      simp only [Bool.and_eq_true, b0, b1, b2, b3] at p0 p1 p2 ⊢
      constructor
      · rintro ⟨hA, hB, hC⟩
        refine ⟨⟨p0.mp (by linarith), p1.mp (by linarith)⟩, p2.mp (by linarith)⟩
      · rintro ⟨⟨hA, hB⟩, hC⟩
        refine ⟨by linarith [p0.mpr hA], by linarith [p1.mpr hB], by linarith [p2.mpr hC]⟩
    have hc_iff : c ∈ convexHull ℝ ({a, b, d} : Set Point) ↔
        (b0 == !b2 && b1 == !b2 && b3 == !b2) = true := by
      rw [mem_triangle_iff_orient_signs hab had hbd (by rw [h_abd]; exact hu2)
        (by rw [h_bdc]; exact neg_ne_zero.mpr hu0) (by rw [h_adc]; exact hu1) (by rw [h_abc]; exact neg_ne_zero.mpr hu3)]
      have p0 := pos_mul_neg_iff_bool hu0 hu2
      have p1 := pos_mul_neg_iff_bool hu1 hu2
      have p3 := pos_mul_neg_iff_bool hu3 hu2
      rw [h_bdc, h_adc, h_abc, h_abd]
      simp only [Bool.and_eq_true, b0, b1, b2, b3] at p0 p1 p3 ⊢
      constructor
      · rintro ⟨hA, hB, hC⟩
        refine ⟨⟨p0.mp (by linarith), p1.mp (by linarith)⟩, p3.mp (by linarith)⟩
      · rintro ⟨⟨hA, hB⟩, hC⟩
        refine ⟨by linarith [p0.mpr hA], by linarith [p1.mpr hB], by linarith [p3.mpr hC]⟩
    have hb_iff : b ∈ convexHull ℝ ({a, c, d} : Set Point) ↔
        (b0 == !b1 && b2 == !b1 && b3 == !b1) = true := by
      rw [mem_triangle_iff_orient_signs hac had hcd (by rw [h_acd]; exact neg_ne_zero.mpr hu1)
        (by rw [h_cdb]; exact hu0) (by rw [h_adb]; exact neg_ne_zero.mpr hu2) (by rw [h_acb]; exact hu3)]
      have p0 := pos_mul_neg_iff_bool hu0 hu1
      have p2 := pos_mul_neg_iff_bool hu2 hu1
      have p3 := pos_mul_neg_iff_bool hu3 hu1
      rw [h_cdb, h_adb, h_acb, h_acd]
      simp only [Bool.and_eq_true, b0, b1, b2, b3] at p0 p2 p3 ⊢
      constructor
      · rintro ⟨hA, hB, hC⟩
        refine ⟨⟨p0.mp (by linarith), p2.mp (by linarith)⟩, p3.mp (by linarith)⟩
      · rintro ⟨⟨hA, hB⟩, hC⟩
        refine ⟨by linarith [p0.mpr hA], by linarith [p2.mpr hB], by linarith [p3.mpr hC]⟩
    have ha_iff : a ∈ convexHull ℝ ({b, c, d} : Set Point) ↔
        (b1 == !b0 && b2 == !b0 && b3 == !b0) = true := by
      rw [mem_triangle_iff_orient_signs hbc hbd hcd (by rw [h_bcd]; exact hu0)
        (by rw [h_cda]; exact neg_ne_zero.mpr hu1) (by rw [h_bda]; exact hu2) (by rw [h_bca]; exact neg_ne_zero.mpr hu3)]
      have p1 := pos_mul_neg_iff_bool hu1 hu0
      have p2 := pos_mul_neg_iff_bool hu2 hu0
      have p3 := pos_mul_neg_iff_bool hu3 hu0
      rw [h_cda, h_bda, h_bca, h_bcd]
      simp only [Bool.and_eq_true, b0, b1, b2, b3] at p1 p2 p3 ⊢
      constructor
      · rintro ⟨hA, hB, hC⟩
        refine ⟨⟨p1.mp (by linarith), p2.mp (by linarith)⟩, p3.mp (by linarith)⟩
      · rintro ⟨⟨hA, hB⟩, hC⟩
        refine ⟨by linarith [p1.mpr hA], by linarith [p2.mpr hB], by linarith [p3.mpr hC]⟩
    simp only [InConvexPosition, not_forall, Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true]
    constructor
    · rintro ⟨x, (rfl | rfl | rfl | rfl), hx⟩
      · rw [ha_er] at hx; exact Or.inr (ha_iff.mp (by simpa using hx))
      · rw [hb_er] at hx; exact Or.inl (Or.inr (hb_iff.mp (by simpa using hx)))
      · rw [hc_er] at hx; exact Or.inl (Or.inl (Or.inr (hc_iff.mp (by simpa using hx))))
      · rw [hd_er] at hx; exact Or.inl (Or.inl (Or.inl (hd_iff.mp (by simpa using hx))))
    · rintro (((h | h) | h) | h)
      · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), by rw [hd_er]; simpa using hd_iff.mpr h⟩
      · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), by rw [hc_er]; simpa using hc_iff.mpr h⟩
      · exact ⟨b, Or.inr (Or.inl rfl), by rw [hb_er]; simpa using hb_iff.mpr h⟩
      · exact ⟨a, Or.inl rfl, by rw [ha_er]; simpa using ha_iff.mpr h⟩
  let P (pq : Point × Point) : Prop :=
    (∀ r ∈ ({a, b, c, d} : Finset Point), r ≠ pq.1 → r ≠ pq.2 → 0 < orient pq.1 pq.2 r) ∨
    (∀ r ∈ ({a, b, c, d} : Finset Point), r ≠ pq.1 → r ≠ pq.2 → orient pq.1 pq.2 r < 0)
  have hoff : ({a, b, c, d} : Finset Point).offDiag =
      {(a, b), (b, a), (a, c), (c, a), (a, d), (d, a),
       (b, c), (c, b), (b, d), (d, b), (c, d), (d, c)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), (rfl | rfl | rfl | rfl), hne⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm]
  have hcard_filter : (({a, b, c, d} : Finset Point).offDiag.filter P).card =
      (if P (a, b) then 1 else 0) + (if P (b, a) then 1 else 0) +
      (if P (a, c) then 1 else 0) + (if P (c, a) then 1 else 0) +
      (if P (a, d) then 1 else 0) + (if P (d, a) then 1 else 0) +
      (if P (b, c) then 1 else 0) + (if P (c, b) then 1 else 0) +
      (if P (b, d) then 1 else 0) + (if P (d, b) then 1 else 0) +
      (if P (c, d) then 1 else 0) + (if P (d, c) then 1 else 0) := by
    rw [Finset.card_filter, hoff]
    repeat rw [Finset.sum_insert (by simp [Prod.mk.injEq, hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm])]
    rw [Finset.sum_singleton]
    ring
  have hP_symm : ∀ x y : Point, P (y, x) ↔ P (x, y) := by
    intro x y
    simp only [P]
    simp_rw [orient_swap_left y x]
    constructor <;> rintro (h | h)
    · exact Or.inr (fun r hr hr1 hr2 => by linarith [h r hr hr2 hr1])
    · exact Or.inl (fun r hr hr1 hr2 => by linarith [h r hr hr2 hr1])
    · exact Or.inr (fun r hr hr1 hr2 => by linarith [h r hr hr2 hr1])
    · exact Or.inl (fun r hr hr1 hr2 => by linarith [h r hr hr2 hr1])
  have hP_two : ∀ x y r₁ r₂ : Point, x ≠ y → x ≠ r₁ → x ≠ r₂ → y ≠ r₁ → y ≠ r₂ →
      r₁ ∈ ({a, b, c, d} : Finset Point) → r₂ ∈ ({a, b, c, d} : Finset Point) →
      (∀ z ∈ ({a, b, c, d} : Finset Point), z = x ∨ z = y ∨ z = r₁ ∨ z = r₂) →
      orient x y r₁ ≠ 0 → orient x y r₂ ≠ 0 →
      (P (x, y) ↔ (orient x y r₁ * orient x y r₂ > 0)) := by
    intro x y r₁ r₂ hxy hxr1 hxr2 hyr1 hyr2 hr1 hr2 hcov h1 h2
    have hP1 : P (x, y) ↔ ((0 < orient x y r₁ ∧ 0 < orient x y r₂) ∨ (orient x y r₁ < 0 ∧ orient x y r₂ < 0)) := by
      simp only [P]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨h r₁ hr1 hxr1.symm hyr1.symm, h r₂ hr2 hxr2.symm hyr2.symm⟩
        · exact Or.inr ⟨h r₁ hr1 hxr1.symm hyr1.symm, h r₂ hr2 hxr2.symm hyr2.symm⟩
      · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
        · exact Or.inl (fun z hz hzx hzy => by
            rcases hcov z hz with rfl | rfl | rfl | rfl
            · exact absurd rfl hzx
            · exact absurd rfl hzy
            · exact hA
            · exact hB)
        · exact Or.inr (fun z hz hzx hzy => by
            rcases hcov z hz with rfl | rfl | rfl | rfl
            · exact absurd rfl hzx
            · exact absurd rfl hzy
            · exact hA
            · exact hB)
    rw [hP1]
    constructor
    · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩) <;> nlinarith
    · intro hmul
      rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2'
      · exact Or.inr ⟨h1', h2'⟩
      · exfalso; nlinarith
      · exfalso; nlinarith
      · exact Or.inl ⟨h1', h2'⟩
  have h_bcd' : orient b c d = u0 := rfl
  have h_acd' : orient a c d = -u1 := by dsimp [u1]; ring
  have h_abd' : orient a b d = u2 := rfl
  have h_abc' : orient a b c = -u3 := by dsimp [u3]; ring
  have hPab : P (a, b) ↔ (b2 != b3) = true := by
    rw [hP_two a b c d hab hac had hbc hbd (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_abc']; exact neg_ne_zero.mpr hu3) (by rw [h_abd']; exact hu2)]
    have h := opp_sign_iff_bool hu2 hu3
    rw [h_abc', h_abd']
    simp only [b2, b3] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  have hPac : P (a, c) ↔ (b1 != b3) = true := by
    have h_acb : orient a c b = u3 := by rw [orient_swap_right, h_abc']; ring
    rw [hP_two a c b d hac hab had hbc.symm hcd (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_acb]; exact hu3) (by rw [h_acd']; exact neg_ne_zero.mpr hu1)]
    have h := opp_sign_iff_bool hu1 hu3
    rw [h_acb, h_acd']
    simp only [b1, b3] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  have hPad : P (a, d) ↔ (b1 != b2) = true := by
    have h_adb : orient a d b = -u2 := by rw [orient_swap_right, h_abd']
    have h_adc : orient a d c = u1 := by rw [orient_swap_right, h_acd']; ring
    rw [hP_two a d b c had hab hac hbd.symm hcd.symm (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_adb]; exact neg_ne_zero.mpr hu2) (by rw [h_adc]; exact hu1)]
    have h := opp_sign_iff_bool hu1 hu2
    rw [h_adb, h_adc]
    simp only [b1, b2] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  have hPbc : P (b, c) ↔ (b0 != b3) = true := by
    have h_bca : orient b c a = -u3 := by rw [orient_cyclic a b c, h_abc']
    rw [hP_two b c a d hbc hab.symm hbd hac.symm hcd (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_bca]; exact neg_ne_zero.mpr hu3) (by rw [h_bcd']; exact hu0)]
    have h := opp_sign_iff_bool hu0 hu3
    rw [h_bca, h_bcd']
    simp only [b0, b3] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  have hPbd : P (b, d) ↔ (b0 != b2) = true := by
    have h_bda : orient b d a = u2 := by rw [orient_cyclic a b d, h_abd']
    have h_bdc : orient b d c = -u0 := by rw [orient_swap_right, h_bcd']
    rw [hP_two b d a c hbd hab.symm hbc had.symm hcd.symm (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_bda]; exact hu2) (by rw [h_bdc]; exact neg_ne_zero.mpr hu0)]
    have h := opp_sign_iff_bool hu0 hu2
    rw [h_bda, h_bdc]
    simp only [b0, b2] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  have hPcd : P (c, d) ↔ (b0 != b1) = true := by
    have h_cda : orient c d a = -u1 := by rw [orient_cyclic a c d, h_acd']
    have h_cdb : orient c d b = u0 := by rw [orient_cyclic b c d, h_bcd']
    rw [hP_two c d a b hcd hac.symm hbc.symm had.symm hbd.symm (by simp) (by simp)
      (fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (by rw [h_cda]; exact neg_ne_zero.mpr hu1) (by rw [h_cdb]; exact hu0)]
    have h := opp_sign_iff_bool hu0 hu1
    rw [h_cda, h_cdb]
    simp only [b0, b1] at h ⊢
    rw [← h]; constructor <;> intro hh <;> linarith
  change (({a, b, c, d} : Finset Point).offDiag.filter P).card = _
  rw [hcard_filter]
  simp only [hP_symm]
  simp only [hPab, hPac, hPad, hPbc, hPbd, hPcd]
  by_cases hc : InConvexPosition ({a, b, c, d} : Finset Point)
  · simp only [hc, ↓reduceIte]
    have h31 : ((b0 == !b3 && b1 == !b3 && b2 == !b3) ||
       (b0 == !b2 && b1 == !b2 && b3 == !b2) ||
       (b0 == !b1 && b2 == !b1 && b3 == !b1) ||
       (b1 == !b0 && b2 == !b0 && b3 == !b0)) = false := by
      cases h : ((b0 == !b3 && b1 == !b3 && b2 == !b3) ||
       (b0 == !b2 && b1 == !b2 && b3 == !b2) ||
       (b0 == !b1 && b2 == !b1 && b3 == !b1) ||
       (b1 == !b0 && b2 == !b0 && b3 == !b0))
      · rfl
      · exfalso; exact (hnot_conv.mpr h) hc
    dsimp only at hcount
    rw [h31] at hcount
    simp only [Bool.false_eq_true, ↓reduceIte] at hcount
    omega
  · simp only [hc, ↓reduceIte]
    have h31 := hnot_conv.mp hc
    dsimp only at hcount
    rw [h31] at hcount
    simp only [↓reduceIte] at hcount
    omega


open Classical in
lemma sum_sameSideOrderedCount_eq_cr (S : Finset Point) (hgp : GeneralPosition S) :
    ∑ Q ∈ S.powersetCard 4, sameSideOrderedCount Q =
      6 * Nat.choose S.card 4 + 2 * rectilinearCrossingCount S := by
  classical
  have h1 : ∀ Q ∈ S.powersetCard 4,
      sameSideOrderedCount Q = 6 + if InConvexPosition Q then 2 else 0 := by
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    rw [sameSideOrderedCount_four hQ.2 (generalPosition_subset hQ.1 hgp)]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard]
  simp only [smul_eq_mul]
  have h2 : ∑ Q ∈ S.powersetCard 4, (if InConvexPosition Q then 2 else 0) =
      2 * rectilinearCrossingCount S := by
    rw [rectilinearCrossingCount, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => by split_ifs <;> ring)
  rw [h2]
  ring

open Classical in
lemma sum_sameSideOrderedCount_eq_sides (S : Finset Point) (_hgp : GeneralPosition S) :
    ∑ Q ∈ S.powersetCard 4, sameSideOrderedCount Q =
      ∑ pq ∈ S.offDiag, (Nat.choose (leftCount S pq.1 pq.2) 2 + Nat.choose (rightCount S pq.1 pq.2) 2) := by
  classical
  let P_L : (Σ Q : Finset Point, Point × Point) → Prop := fun x =>
    (∀ r ∈ x.1, r ≠ x.2.1 → r ≠ x.2.2 → 0 < orient x.2.1 x.2.2 r) ∨
    (∀ r ∈ x.1, r ≠ x.2.1 → r ≠ x.2.2 → orient x.2.1 x.2.2 r < 0)
  let P_R : (Σ pq : Point × Point, Finset Point) → Prop := fun y =>
    (∀ r ∈ y.2, 0 < orient y.1.1 y.1.2 r) ∨ (∀ r ∈ y.2, orient y.1.1 y.1.2 r < 0)
  have hL : ∑ Q ∈ S.powersetCard 4, sameSideOrderedCount Q =
      (((S.powersetCard 4).sigma (fun Q => Q.offDiag)).filter P_L).card := by
    rw [Finset.card_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    simp only [sameSideOrderedCount, Finset.card_filter]
  have hR_term : ∀ pq ∈ S.offDiag,
      Nat.choose (leftCount S pq.1 pq.2) 2 + Nat.choose (rightCount S pq.1 pq.2) 2 =
      ∑ T ∈ ((S.erase pq.1).erase pq.2).powersetCard 2,
        if ((∀ r ∈ T, 0 < orient pq.1 pq.2 r) ∨ (∀ r ∈ T, orient pq.1 pq.2 r < 0)) then 1 else 0 := by
    intro pq hpq
    rw [Finset.mem_offDiag] at hpq
    let A := (S.erase pq.1).erase pq.2
    let L := A.filter (fun r => 0 < orient pq.1 pq.2 r)
    let R := A.filter (fun r => orient pq.1 pq.2 r < 0)
    have hL_sub : L ⊆ A := Finset.filter_subset _ _
    have hR_sub : R ⊆ A := Finset.filter_subset _ _
    have hDisj : Disjoint (L.powersetCard 2) (R.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro T hTL hTR
      rw [Finset.mem_powersetCard] at hTL hTR
      rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨r, hr⟩
      have hrL := Finset.mem_filter.mp (hTL.1 hr)
      have hrR := Finset.mem_filter.mp (hTR.1 hr)
      linarith
    have hUnion : (L.powersetCard 2) ∪ (R.powersetCard 2) =
        (A.powersetCard 2).filter (fun T =>
          (∀ r ∈ T, 0 < orient pq.1 pq.2 r) ∨ (∀ r ∈ T, orient pq.1 pq.2 r < 0)) := by
      ext T
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro (⟨hT, hcard⟩ | ⟨hT, hcard⟩)
        · refine ⟨⟨hT.trans hL_sub, hcard⟩, Or.inl (fun r hr => ?_)⟩
          exact (Finset.mem_filter.mp (hT hr)).2
        · refine ⟨⟨hT.trans hR_sub, hcard⟩, Or.inr (fun r hr => ?_)⟩
          exact (Finset.mem_filter.mp (hT hr)).2
      · rintro ⟨⟨hT, hcard⟩, hside | hside⟩
        · left; exact ⟨fun r hr => Finset.mem_filter.mpr ⟨hT hr, hside r hr⟩, hcard⟩
        · right; exact ⟨fun r hr => Finset.mem_filter.mpr ⟨hT hr, hside r hr⟩, hcard⟩
    have hcards : (L.powersetCard 2).card + (R.powersetCard 2).card =
        ((A.powersetCard 2).filter (fun T =>
          (∀ r ∈ T, 0 < orient pq.1 pq.2 r) ∨ (∀ r ∈ T, orient pq.1 pq.2 r < 0))).card := by
      rw [← hUnion, Finset.card_union_of_disjoint hDisj]
    rw [Finset.card_powersetCard, Finset.card_powersetCard] at hcards
    dsimp only [leftCount, rightCount, L, R, A] at hcards ⊢
    rw [hcards, Finset.card_filter]
  have hR : ∑ pq ∈ S.offDiag, (Nat.choose (leftCount S pq.1 pq.2) 2 + Nat.choose (rightCount S pq.1 pq.2) 2) =
      ((S.offDiag.sigma (fun pq => ((S.erase pq.1).erase pq.2).powersetCard 2)).filter P_R).card := by
    rw [Finset.sum_congr rfl hR_term, Finset.card_filter, Finset.sum_sigma]
  rw [hL, hR]
  refine Finset.card_bij (fun x _ => ⟨x.2, (x.1.erase x.2.1).erase x.2.2⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_offDiag] at hx ⊢
    rcases hx with ⟨⟨⟨hQS, hQ4⟩, hp1, hp2, hpne⟩, hPL⟩
    refine ⟨⟨⟨hQS hp1, hQS hp2, hpne⟩, ?_, ?_⟩, ?_⟩
    · intro r hr
      simp only [Finset.mem_erase] at hr ⊢
      exact ⟨hr.1, hr.2.1, hQS hr.2.2⟩
    · have hp2' : x.2.2 ∈ x.1.erase x.2.1 := Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩
      rw [Finset.card_erase_of_mem hp2', Finset.card_erase_of_mem hp1, hQ4]
    · rcases hPL with hPL | hPL
      · exact Or.inl (fun r hr => by
          simp only [Finset.mem_erase] at hr
          exact hPL r hr.2.2 hr.2.1 hr.1)
      · exact Or.inr (fun r hr => by
          simp only [Finset.mem_erase] at hr
          exact hPL r hr.2.2 hr.2.1 hr.1)
  · rintro ⟨Q₁, pq₁⟩ hx₁ ⟨Q₂, pq₂⟩ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_offDiag] at hx₁ hx₂
    have hpq : pq₁ = pq₂ := congrArg Sigma.fst heq
    subst hpq
    have hT : (Q₁.erase pq₁.1).erase pq₁.2 = (Q₂.erase pq₁.1).erase pq₁.2 := by
      exact eq_of_heq (Sigma.ext_iff.mp heq).2
    have hQ1 : Q₁ = insert pq₁.1 (insert pq₁.2 ((Q₁.erase pq₁.1).erase pq₁.2)) := by
      have hp2' : pq₁.2 ∈ Q₁.erase pq₁.1 :=
        Finset.mem_erase.mpr ⟨hx₁.1.2.2.2.symm, hx₁.1.2.2.1⟩
      rw [Finset.insert_erase hp2', Finset.insert_erase hx₁.1.2.1]
    have hQ2 : Q₂ = insert pq₁.1 (insert pq₁.2 ((Q₂.erase pq₁.1).erase pq₁.2)) := by
      have hp2' : pq₁.2 ∈ Q₂.erase pq₁.1 :=
        Finset.mem_erase.mpr ⟨hx₂.1.2.2.2.symm, hx₂.1.2.2.1⟩
      rw [Finset.insert_erase hp2', Finset.insert_erase hx₂.1.2.1]
    have hQeq : Q₁ = Q₂ := by rw [hQ1, hQ2, hT]
    subst hQeq; rfl
  · rintro ⟨pq, T⟩ hy
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_powersetCard] at hy
    rcases hy with ⟨⟨⟨hp1, hp2, hpne⟩, hTsub, hT2⟩, hPR⟩
    let Q := insert pq.1 (insert pq.2 T)
    have hp2_not_T : pq.2 ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
    have hp1_not_T : pq.1 ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
    have hp1_not_ins : pq.1 ∉ insert pq.2 T := by
      simp [hpne, hp1_not_T]
    have hQsub : Q ⊆ S := by
      intro r hr
      simp only [Q, Finset.mem_insert] at hr
      rcases hr with rfl | rfl | hr
      · exact hp1
      · exact hp2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub hr)).2).2
    have hQ4 : Q.card = 4 := by
      dsimp [Q]
      rw [Finset.card_insert_of_notMem hp1_not_ins, Finset.card_insert_of_notMem hp2_not_T, hT2]
    refine ⟨⟨Q, pq⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_offDiag]
      refine ⟨⟨⟨hQsub, hQ4⟩, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hpne⟩, ?_⟩
      rcases hPR with hPR | hPR
      · exact Or.inl (fun r hr hr1 hr2 => by
          simp only [Q, Finset.mem_insert] at hr
          rcases hr with rfl | rfl | hr
          · exact absurd rfl hr1
          · exact absurd rfl hr2
          · exact hPR r hr)
      · exact Or.inr (fun r hr hr1 hr2 => by
          simp only [Q, Finset.mem_insert] at hr
          rcases hr with rfl | rfl | hr
          · exact absurd rfl hr1
          · exact absurd rfl hr2
          · exact hPR r hr)
    · refine Sigma.ext rfl (heq_of_eq ?_)
      ext r
      simp only [Q, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hr2, hr1, rfl | rfl | hr⟩
        · exact absurd rfl hr1
        · exact absurd rfl hr2
        · exact hr
      · intro hr
        exact ⟨fun h => hp2_not_T (h ▸ hr), fun h => hp1_not_T (h ▸ hr), Or.inr (Or.inr hr)⟩

lemma two_mul_choose_two_int (n : ℕ) :
    2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ k =>
    have hdiv : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
    zify [hdiv]
    have hmul : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1) * k : ℕ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv
    push_cast at hmul ⊢
    linarith

lemma twentyfour_mul_choose_four_int (n : ℕ) :
    24 * (Nat.choose n 4 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  have hdesc : n.descFactorial 4 = 24 * Nat.choose n 4 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose n 4, show Nat.factorial 4 = 24 by decide]
  rcases n with _ | _ | _ | _ | k
  · simp
  · decide
  · decide
  · decide
  · have h4 : (k + 4).descFactorial 4 = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
      simp [Nat.descFactorial_succ, mul_comm]
    have hz : ((k + 4) * (k + 3) * (k + 2) * (k + 1) : ℤ) = 24 * (Nat.choose (k + 4) 4 : ℤ) := by
      exact_mod_cast (h4.symm.trans hdesc)
    push_cast
    linarith

/-- Exact pairwise imbalance identity for any general-position planar point set `S`:
`8 * cr_bar(S) = sum_{(p,q) in offDiag S} D(S,p,q)^2 - n(n-1)(n-2)`. -/
theorem eight_mul_cr_eq_sum_imbalance_sq (S : Finset Point) (hgp : GeneralPosition S) :
    (8 * rectilinearCrossingCount S : ℤ) =
      ∑ pq ∈ S.offDiag, (imbalance S pq.1 pq.2) ^ 2 -
        (S.card : ℤ) * ((S.card : ℤ) - 1) * ((S.card : ℤ) - 2) := by
  have h1 := sum_sameSideOrderedCount_eq_cr S hgp
  have h2 := sum_sameSideOrderedCount_eq_sides S hgp
  have h12 : (6 * Nat.choose S.card 4 + 2 * rectilinearCrossingCount S : ℤ) =
      ∑ pq ∈ S.offDiag, ((Nat.choose (leftCount S pq.1 pq.2) 2 : ℤ) +
        (Nat.choose (rightCount S pq.1 pq.2) 2 : ℤ)) := by
    exact_mod_cast (h1.symm.trans h2)
  have h4 := congrArg (fun x : ℤ => 4 * x) h12
  simp only [Finset.mul_sum] at h4
  have hlhs : 4 * (6 * (Nat.choose S.card 4 : ℤ) + 2 * (rectilinearCrossingCount S : ℤ)) =
      (S.card : ℤ) * ((S.card : ℤ) - 1) * ((S.card : ℤ) - 2) * ((S.card : ℤ) - 3) +
        8 * (rectilinearCrossingCount S : ℤ) := by
    linarith [twentyfour_mul_choose_four_int S.card]
  have hterm : ∀ pq ∈ S.offDiag,
      4 * ((Nat.choose (leftCount S pq.1 pq.2) 2 : ℤ) +
        (Nat.choose (rightCount S pq.1 pq.2) 2 : ℤ)) =
      ((S.card : ℤ) - 2) * ((S.card : ℤ) - 4) + (imbalance S pq.1 pq.2) ^ 2 := by
    intro pq hpq
    rw [Finset.mem_offDiag] at hpq
    have hsum_lr := leftCount_add_rightCount hgp hpq.1 hpq.2.1 hpq.2.2
    have hge2 : 2 ≤ S.card := by
      have hsub : {pq.1, pq.2} ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hpq.1
        · exact hpq.2.1
      have hcard2 : ({pq.1, pq.2} : Finset Point).card = 2 :=
        Finset.card_pair hpq.2.2
      exact hcard2 ▸ Finset.card_le_card hsub
    have hz_lr : (leftCount S pq.1 pq.2 : ℤ) + (rightCount S pq.1 pq.2 : ℤ) = (S.card : ℤ) - 2 := by
      omega
    have hL2 := two_mul_choose_two_int (leftCount S pq.1 pq.2)
    have hR2 := two_mul_choose_two_int (rightCount S pq.1 pq.2)
    dsimp [imbalance]
    nlinarith
  rw [hlhs, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h4
  have hoff_card : (S.offDiag.card : ℤ) = (S.card : ℤ) * ((S.card : ℤ) - 1) := by
    rw [Finset.offDiag_card]
    cases hcard : S.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ]
        omega
      rw [this]
      push_cast
      ring
  rw [hoff_card] at h4
  linarith

end TruthMines.Results.RectilinearCrossingNumber
