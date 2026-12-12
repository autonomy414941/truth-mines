import TruthMines.PlanarHappyEndingProblem.PlanarOrientationAndCupCapChains

/-!
# Projective Hull-Root Normalization, Three-Chain Bridge, and Residual Transfer

This module proves the determinant-one projective root reduction (`ES(n) ≤ Q_n + 2`), the
eight-case Norin–Yuditsky–Schroeder three-chain bridge lemma, and the minimum-slope neighbor
residual transfer theorem (`ES(n) ≤ C_n + D_n + 2` for all `n ≥ 6`).
-/

namespace TruthMines.PlanarHappyEndingProblem

open scoped Classical

namespace OrderedPlanarConfig

/-- `cfg` contains a cap chain of exact vertex count `a`. -/
def HasNCap {N : ℕ} (cfg : OrderedPlanarConfig N) (a : ℕ) : Prop :=
  ∃ l : List (Fin N), IsCapChain cfg l ∧ l.length = a

/-- `cfg` contains a cup chain of exact vertex count `b`. -/
def HasNCup {N : ℕ} (cfg : OrderedPlanarConfig N) (b : ℕ) : Prop :=
  ∃ l : List (Fin N), IsCupChain cfg l ∧ l.length = b

end OrderedPlanarConfig

/-- `cfg` avoids `a`-caps, `b`-cups, and convex `n`-gons (counted by `M_n(a, b)`). -/
def AvoidsCapCupGon {N : ℕ} (n a b : ℕ) (cfg : OrderedPlanarConfig N) : Prop :=
  ¬ cfg.HasNCap a ∧ ¬ cfg.HasNCup b ∧ ¬ HasConvexNGon n cfg.pointFinset

/-- `cfg` belongs to the projective non-root class counted by `Q_n`: it avoids `(n - 1)`-caps
and convex `n`-gons. -/
def AvoidsCapAndGon {N : ℕ} (n a : ℕ) (cfg : OrderedPlanarConfig N) : Prop :=
  ¬ cfg.HasNCap a ∧ ¬ HasConvexNGon n cfg.pointFinset

/-- `cfg` belongs to the residual class counted by `D_n`: it avoids `(n - 2)`-caps, convex
`n`-gons, and any vertex simultaneously ending an `(n - 2)`-cup and starting an `(n - 3)`-cap. -/
def AvoidsResidualJunction {N : ℕ} (n : ℕ) (cfg : OrderedPlanarConfig N) : Prop :=
  ¬ cfg.HasNCap (n - 2) ∧
  ¬ HasConvexNGon n cfg.pointFinset ∧
  ¬ ∃ (u : Fin N) (F J : List (Fin N)),
      IsCupChain cfg F ∧ F.length = n - 2 ∧ F.getLast? = some u ∧
      IsCapChain cfg J ∧ J.length = n - 3 ∧ J.head? = some u

/-! ## Section A: Monotone Chains Produce Convex Polygons and Subconfiguration Lifting -/

lemma list_head_last_bounds_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l : List α} {a b : α},
      l.Pairwise (· < ·) → l.head? = some a → l.getLast? = some b →
      a ∈ l ∧ b ∈ l ∧ (∀ z ∈ l, a ≤ z) ∧ (∀ z ∈ l, z ≤ b)
  | [], _, _, _, hHead, _ => by simp at hHead
  | [x], a, b, _, hHead, hLast => by
    simp at hHead hLast
    subst hHead; subst hLast
    exact ⟨by simp, by simp, fun z hz => by simp at hz; rw [hz], fun z hz => by simp at hz; rw [hz]⟩
  | x :: y :: rest, a, b, hPw, hHead, hLast => by
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst hHead
    have hLastTail : (y :: rest).getLast? = some b := by
      simpa using hLast
    have hPwCons := List.pairwise_cons.mp hPw
    have ih := list_head_last_bounds_of_pairwise_lt hPwCons.2 rfl hLastTail
    refine ⟨by simp, List.mem_cons_of_mem x ih.2.1, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzT
      · exact le_refl _
      · exact le_of_lt (hPwCons.1 z hzT)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzT
      · exact le_trans (le_of_lt (hPwCons.1 y (by simp))) (ih.2.2.2 y (by simp))
      · exact ih.2.2.2 z hzT

/-- Every cup chain of length `n` in `cfg` gives `n` points of `cfg.pointFinset` in convex
position. -/
lemma hasConvexNGon_of_isCupChain {N n : ℕ} {cfg : OrderedPlanarConfig N}
    {U : List (Fin N)} (hCup : IsCupChain cfg U) (hLen : U.length = n) :
    HasConvexNGon n cfg.pointFinset := by
  classical
  cases U with
  | nil =>
    subst hLen
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty,
      inConvexPosition_of_card_le_three (generalPosition_subset (Finset.empty_subset _)
        cfg.generalPosition_pointFinset) (by simp)⟩
  | cons a tail =>
    cases tail with
    | nil =>
      simp only [List.length_singleton] at hLen
      subst hLen
      have hSub : ({cfg.pts a} : Finset Point) ⊆ cfg.pointFinset := by
        intro p hp; simp at hp; rw [hp]
        exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ a)
      exact ⟨{cfg.pts a}, hSub, Finset.card_singleton _,
        inConvexPosition_of_card_le_three
          (generalPosition_subset hSub cfg.generalPosition_pointFinset) (by simp)⟩
    | cons c rest =>
      have hNe : (a :: c :: rest) ≠ [] := List.cons_ne_nil _ _
      let b : Fin N := (a :: c :: rest).getLast hNe
      have hLast : (a :: c :: rest).getLast? = some b :=
        List.getLast?_eq_getLast_of_ne_nil hNe
      have hPw := hCup.pairwise_lt
      have hBds := list_head_last_bounds_of_pairwise_lt hPw rfl hLast
      have hab : a < b := by
        have hac : a < c := (List.pairwise_cons.mp hPw).1 c (by simp)
        exact lt_of_lt_of_le hac (hBds.2.2.2 c (by simp))
      let A : List (Fin N) := [a, b]
      have hCapA : IsCapChain cfg A := IsCapChain.pair a b hab
      have hABds := list_head_last_bounds_of_pairwise_lt hCapA.pairwise_lt
        (rfl : A.head? = some a) (rfl : A.getLast? = some b)
      have hMain := common_endpoints_cup_cap_disjoint_and_convex hab hCup hCapA
        hBds.1 hBds.2.1 hABds.1 hABds.2.1 hBds.2.2.1 hBds.2.2.2 hABds.2.2.1 hABds.2.2.2
      let T : Finset Point := ((a :: c :: rest).toFinset ∪ A.toFinset).image cfg.pts
      have hTSub : T ⊆ cfg.pointFinset := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
      have hALen : A.length = 2 := rfl
      have hTCard : T.card = n := by
        dsimp [T]
        have hc := hMain.2.1
        omega
      exact ⟨T, hTSub, hTCard, hMain.2.2⟩

/-- Every cap chain of length `n` in `cfg` gives `n` points of `cfg.pointFinset` in convex
position. -/
lemma hasConvexNGon_of_isCapChain {N n : ℕ} {cfg : OrderedPlanarConfig N}
    {A : List (Fin N)} (hCap : IsCapChain cfg A) (hLen : A.length = n) :
    HasConvexNGon n cfg.pointFinset := by
  have hCup : IsCupChain cfg.reflectVertical A :=
    (isCupChain_reflectVertical_iff cfg A).mpr hCap
  rcases hasConvexNGon_of_isCupChain hCup hLen with ⟨T', hT'Sub, hT'Card, hT'Conv⟩
  -- Pull `T'` back along `Finset.univ` via vertical reflection
  let I : Finset (Fin N) := Finset.univ.filter (fun i => cfg.reflectVertical.pts i ∈ T')
  have hImgRef : I.image cfg.reflectVertical.pts = T' := by
    ext p
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hp
      rcases Finset.mem_image.mp (hT'Sub hp) with ⟨i, _, rfl⟩
      exact ⟨i, hp, rfl⟩
  rw [← hImgRef] at hT'Card hT'Conv
  have hICard : I.card = n := by
    rwa [Finset.card_image_of_injective _ cfg.reflectVertical.pts_injective] at hT'Card
  refine ⟨I.image cfg.pts, ?_, ?_, (cfg.inConvexPosition_reflectVertical_iff I).mp hT'Conv⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
  · rw [Finset.card_image_of_injective _ cfg.pts_injective, hICard]

lemma restrictFinset_pointFinset_subset {N : ℕ} (cfg : OrderedPlanarConfig N)
    (I : Finset (Fin N)) :
    (cfg.restrictFinset I).pointFinset ⊆ cfg.pointFinset := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
  exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ _)

lemma hasConvexNGon_of_restrictFinset {N n : ℕ} {cfg : OrderedPlanarConfig N}
    {I : Finset (Fin N)} (h : HasConvexNGon n (cfg.restrictFinset I).pointFinset) :
    HasConvexNGon n cfg.pointFinset := by
  rcases h with ⟨T, hTSub, hTCard, hTConv⟩
  exact ⟨T, Finset.Subset.trans hTSub (restrictFinset_pointFinset_subset cfg I), hTCard, hTConv⟩

lemma isCupChain_map_restrictFinset {N : ℕ} {cfg : OrderedPlanarConfig N}
    {I : Finset (Fin N)} {l : List (Fin I.card)}
    (h : IsCupChain (cfg.restrictFinset I) l) :
    IsCupChain cfg (l.map (I.orderEmbOfFin rfl)) ∧
    ∀ z ∈ l.map (I.orderEmbOfFin rfl), z ∈ I := by
  constructor
  · induction h with
    | nil => exact IsCupChain.nil
    | single a => exact IsCupChain.single _
    | pair a b hab =>
      exact IsCupChain.pair _ _ ((I.orderEmbOfFin rfl).strictMono hab)
    | cons a b c rest hTurn _ ih =>
      refine IsCupChain.cons _ _ _ _ ?_ ih
      exact ⟨(I.orderEmbOfFin rfl).strictMono hTurn.1,
        (I.orderEmbOfFin rfl).strictMono hTurn.2.1, hTurn.2.2⟩
  · intro z hz
    rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
    exact Finset.orderEmbOfFin_mem I rfl r

lemma isCapChain_map_restrictFinset {N : ℕ} {cfg : OrderedPlanarConfig N}
    {I : Finset (Fin N)} {l : List (Fin I.card)}
    (h : IsCapChain (cfg.restrictFinset I) l) :
    IsCapChain cfg (l.map (I.orderEmbOfFin rfl)) ∧
    ∀ z ∈ l.map (I.orderEmbOfFin rfl), z ∈ I := by
  constructor
  · induction h with
    | nil => exact IsCapChain.nil
    | single a => exact IsCapChain.single _
    | pair a b hab =>
      exact IsCapChain.pair _ _ ((I.orderEmbOfFin rfl).strictMono hab)
    | cons a b c rest hTurn _ ih =>
      refine IsCapChain.cons _ _ _ _ ?_ ih
      exact ⟨(I.orderEmbOfFin rfl).strictMono hTurn.1,
        (I.orderEmbOfFin rfl).strictMono hTurn.2.1, hTurn.2.2⟩
  · intro z hz
    rcases List.mem_map.mp hz with ⟨r, _, rfl⟩
    exact Finset.orderEmbOfFin_mem I rfl r

/-! ## Section B: Determinant-One Projective Root Normalization (`ES(n) ≤ Q_n + 2`) -/

/-- Determinant-one projective root transformation `T_t(x, y) = ((y - t)/(x + t^2), 1/(x + t^2))`
on the positive-denominator half-plane `x + t^2 > 0`. -/
noncomputable def projRootMap (t : ℝ) (p : Point) : Point :=
  ((p.2 - t) / (p.1 + t ^ 2), 1 / (p.1 + t ^ 2))

/-- Explicit algebraic inverse of `projRootMap t` on `z.2 ≠ 0`. -/
noncomputable def projRootInv (t : ℝ) (z : Point) : Point :=
  (1 / z.2 - t ^ 2, z.1 / z.2 + t)

lemma projRootMap_snd_pos {t : ℝ} {p : Point} (hDen : 0 < p.1 + t ^ 2) :
    0 < (projRootMap t p).2 := by
  unfold projRootMap
  exact one_div_pos.mpr hDen

lemma projRootInv_projRootMap {t : ℝ} {p : Point} (hDen : 0 < p.1 + t ^ 2) :
    projRootInv t (projRootMap t p) = p := by
  have hNe : p.1 + t ^ 2 ≠ 0 := ne_of_gt hDen
  unfold projRootInv projRootMap
  ext <;> dsimp
  · field_simp [hNe]; ring
  · field_simp [hNe]; ring

lemma projRootMap_projRootInv {t : ℝ} {z : Point} (hz : z.2 ≠ 0) :
    projRootMap t (projRootInv t z) = z := by
  unfold projRootMap projRootInv
  ext <;> dsimp
  · field_simp [hz]; ring
  · field_simp [hz]; ring

lemma projRootMap_injOn {t : ℝ} {p q : Point}
    (hp : 0 < p.1 + t ^ 2) (hq : 0 < q.1 + t ^ 2)
    (hEq : projRootMap t p = projRootMap t q) : p = q := by
  have h := congrArg (projRootInv t) hEq
  rwa [projRootInv_projRootMap hp, projRootInv_projRootMap hq] at h

/-- Determinant-one orientation scaling law for `projRootMap t`. -/
lemma orient_projRootMap {t : ℝ} {p q r : Point}
    (hp : 0 < p.1 + t ^ 2) (hq : 0 < q.1 + t ^ 2) (hr : 0 < r.1 + t ^ 2) :
    orient (projRootMap t p) (projRootMap t q) (projRootMap t r) *
      ((p.1 + t ^ 2) * (q.1 + t ^ 2) * (r.1 + t ^ 2)) = orient p q r := by
  have hpNe : p.1 + t ^ 2 ≠ 0 := ne_of_gt hp
  have hqNe : q.1 + t ^ 2 ≠ 0 := ne_of_gt hq
  have hrNe : r.1 + t ^ 2 ≠ 0 := ne_of_gt hr
  unfold orient projRootMap
  dsimp
  field_simp [hpNe, hqNe, hrNe]
  ring

/-- Projective convex-combination invariance on any finite set inside `x + t^2 > 0`. -/
lemma mem_convexHull_image_projRootMap_iff {T : Finset Point} {p : Point} {t : ℝ}
    (hT : ∀ y ∈ T, 0 < y.1 + t ^ 2) (hp : 0 < p.1 + t ^ 2) :
    projRootMap t p ∈ convexHull ℝ ((T.image (projRootMap t) : Finset Point) : Set Point) ↔
      p ∈ convexHull ℝ (T : Set Point) := by
  have hInj : ∀ x ∈ T, ∀ y ∈ T, projRootMap t x = projRootMap t y → x = y :=
    fun x hx y hy hEq => projRootMap_injOn (hT x hx) (hT y hy) hEq
  have hpNe : p.1 + t ^ 2 ≠ 0 := ne_of_gt hp
  constructor
  · intro hMem
    rw [Finset.mem_convexHull'] at hMem ⊢
    rcases hMem with ⟨u, huNonneg, huSum, huComb⟩
    have huFst : ∑ y ∈ T, u (projRootMap t y) * ((y.2 - t) / (y.1 + t ^ 2)) =
        (p.2 - t) / (p.1 + t ^ 2) := by
      have h1 := congrArg Prod.fst huComb
      rw [finset_sum_smul_fst, Finset.sum_image hInj] at h1
      simpa [projRootMap] using h1
    have huSnd : ∑ y ∈ T, u (projRootMap t y) * (1 / (y.1 + t ^ 2)) =
        1 / (p.1 + t ^ 2) := by
      have h2 := congrArg Prod.snd huComb
      rw [finset_sum_smul_snd, Finset.sum_image hInj] at h2
      simpa [projRootMap] using h2
    let w : Point → ℝ := fun y =>
      u (projRootMap t y) * (p.1 + t ^ 2) / (y.1 + t ^ 2)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro y hy
      dsimp [w]
      exact div_nonneg (mul_nonneg (huNonneg _ (Finset.mem_image_of_mem _ hy)) (le_of_lt hp))
        (le_of_lt (hT y hy))
    · have hFactor : ∑ y ∈ T, w y =
          (p.1 + t ^ 2) * (∑ y ∈ T, u (projRootMap t y) * (1 / (y.1 + t ^ 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by dsimp [w]; ring)
      rw [hFactor, huSnd]
      field_simp [hpNe]
    · have hwX : ∑ y ∈ T, w y * (y.1 + t ^ 2) = p.1 + t ^ 2 := by
        have hSimp : ∑ y ∈ T, w y * (y.1 + t ^ 2) =
            (p.1 + t ^ 2) * (∑ y ∈ T, u (projRootMap t y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyNe : y.1 + t ^ 2 ≠ 0 := ne_of_gt (hT y hy)
          dsimp [w]; field_simp [hyNe]
        rw [hSimp, ← Finset.sum_image hInj, huSum, mul_one]
      have hwSumOne : ∑ y ∈ T, w y = 1 := by
        have hFactor : ∑ y ∈ T, w y =
            (p.1 + t ^ 2) * (∑ y ∈ T, u (projRootMap t y) * (1 / (y.1 + t ^ 2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by dsimp [w]; ring)
        rw [hFactor, huSnd]; field_simp [hpNe]
      have hwFst : ∑ y ∈ T, w y * y.1 = p.1 := by
        have hSplit : ∑ y ∈ T, w y * (y.1 + t ^ 2) =
            (∑ y ∈ T, w y * y.1) + t ^ 2 * (∑ y ∈ T, w y) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hSplit, hwSumOne, mul_one] at hwX
        linarith
      have hwYmT : ∑ y ∈ T, w y * (y.2 - t) = p.2 - t := by
        have hSimp : ∑ y ∈ T, w y * (y.2 - t) =
            (p.1 + t ^ 2) * (∑ y ∈ T, u (projRootMap t y) * ((y.2 - t) / (y.1 + t ^ 2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by dsimp [w]; ring)
        rw [hSimp, huFst]; field_simp [hpNe]
      have hwSnd : ∑ y ∈ T, w y * y.2 = p.2 := by
        have hSplit : ∑ y ∈ T, w y * (y.2 - t) =
            (∑ y ∈ T, w y * y.2) - t * (∑ y ∈ T, w y) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hSplit, hwSumOne, mul_one] at hwYmT
        linarith
      ext
      · rw [finset_sum_smul_fst, hwFst]
      · rw [finset_sum_smul_snd, hwSnd]
  · intro hMem
    rw [Finset.mem_convexHull'] at hMem ⊢
    rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
    have hp1 : ∑ y ∈ T, w y * y.1 = p.1 := by rw [← finset_sum_smul_fst, hwComb]
    have hp2 : ∑ y ∈ T, w y * y.2 = p.2 := by rw [← finset_sum_smul_snd, hwComb]
    let u : Point → ℝ := fun z =>
      w (projRootInv t z) * ((projRootInv t z).1 + t ^ 2) / (p.1 + t ^ 2)
    have huAt : ∀ y ∈ T, u (projRootMap t y) = w y * (y.1 + t ^ 2) / (p.1 + t ^ 2) := by
      intro y hy
      dsimp [u]
      rw [projRootInv_projRootMap (hT y hy)]
    have hDenSum : ∑ y ∈ T, w y * (y.1 + t ^ 2) = p.1 + t ^ 2 := by
      have hSplit : ∑ y ∈ T, w y * (y.1 + t ^ 2) =
          (∑ y ∈ T, w y * y.1) + t ^ 2 * (∑ y ∈ T, w y) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hSplit, hp1, hwSum, mul_one]
    refine ⟨u, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [huAt y hy]
      exact div_nonneg (mul_nonneg (hwNonneg y hy) (le_of_lt (hT y hy))) (le_of_lt hp)
    · rw [Finset.sum_image hInj]
      have hCongr : ∑ y ∈ T, u (projRootMap t y) =
          (∑ y ∈ T, w y * (y.1 + t ^ 2)) / (p.1 + t ^ 2) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun y hy => by rw [huAt y hy, div_eq_mul_inv])
      rw [hCongr, hDenSum, div_self hpNe]
    · ext
      · rw [finset_sum_smul_fst, Finset.sum_image hInj]
        have hCongr : ∑ y ∈ T, u (projRootMap t y) * (projRootMap t y).1 =
            (∑ y ∈ T, w y * (y.2 - t)) / (p.1 + t ^ 2) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyNe : y.1 + t ^ 2 ≠ 0 := ne_of_gt (hT y hy)
          rw [huAt y hy]
          unfold projRootMap; dsimp
          field_simp [hpNe, hyNe]
        have hNum : ∑ y ∈ T, w y * (y.2 - t) = p.2 - t := by
          have hSplit : ∑ y ∈ T, w y * (y.2 - t) =
              (∑ y ∈ T, w y * y.2) - t * (∑ y ∈ T, w y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hSplit, hp2, hwSum, mul_one]
        rw [hCongr, hNum]; rfl
      · rw [finset_sum_smul_snd, Finset.sum_image hInj]
        have hCongr : ∑ y ∈ T, u (projRootMap t y) * (projRootMap t y).2 =
            (∑ y ∈ T, w y) / (p.1 + t ^ 2) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul, ← div_eq_mul_inv]
          refine Finset.sum_congr rfl (fun y hy => ?_)
          have hyNe : y.1 + t ^ 2 ≠ 0 := ne_of_gt (hT y hy)
          rw [huAt y hy]
          unfold projRootMap; dsimp
          field_simp [hpNe, hyNe]
        rw [hCongr, hwSum]; rfl

lemma inConvexPosition_image_projRootMap_iff {T : Finset Point} {t : ℝ}
    (hT : ∀ y ∈ T, 0 < y.1 + t ^ 2) :
    InConvexPosition (T.image (projRootMap t)) ↔ InConvexPosition T := by
  have hInj : ∀ x ∈ T, ∀ y ∈ T, projRootMap t x = projRootMap t y → x = y :=
    fun x hx y hy hEq => projRootMap_injOn (hT x hx) (hT y hy) hEq
  rw [inConvexPosition_iff_notMem_convexHull_erase, inConvexPosition_iff_notMem_convexHull_erase]
  constructor
  · intro h p hp
    have hEraseEq :
        (T.image (projRootMap t)).erase (projRootMap t p) =
          (T.erase p).image (projRootMap t) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (hInj y hy p hp hEq), y, hy, rfl⟩
    have hNot := h (projRootMap t p) (Finset.mem_image_of_mem _ hp)
    rw [hEraseEq, mem_convexHull_image_projRootMap_iff
      (fun y hy => hT y (Finset.mem_of_mem_erase hy)) (hT p hp)] at hNot
    exact hNot
  · intro h z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hEraseEq :
        (T.image (projRootMap t)).erase (projRootMap t p) =
          (T.erase p).image (projRootMap t) := by
      ext z'; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun hEq => hyne (hInj y hy p hp hEq), y, hy, rfl⟩
    rw [hEraseEq, mem_convexHull_image_projRootMap_iff
      (fun y hy => hT y (Finset.mem_of_mem_erase hy)) (hT p hp)]
    exact h p hp

lemma inConvexPosition_image_translate_iff (T : Finset Point) (o : Point) :
    InConvexPosition (T.image (fun p => p - o)) ↔ InConvexPosition T := by
  let tr : Point → Point := fun p => p - o
  let trInv : Point → Point := fun z => z + o
  have hL : ∀ p : Point, trInv (tr p) = p := fun p => by dsimp [tr, trInv]; abel
  have hInj : Function.Injective tr := fun p q h => by
    have := congrArg trInv h; simpa [hL] using this
  have hHull : ∀ (U : Finset Point) (p : Point),
      tr p ∈ convexHull ℝ ((U.image tr : Finset Point) : Set Point) ↔
        p ∈ convexHull ℝ (U : Set Point) := by
    intro U p
    have hInjU : ∀ x ∈ U, ∀ y ∈ U, tr x = tr y → x = y := fun _ _ _ _ h => hInj h
    constructor
    · intro hMem
      rw [Finset.mem_convexHull'] at hMem ⊢
      rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
      refine ⟨fun y => w (tr y),
        fun y hy => hwNonneg (tr y) (Finset.mem_image_of_mem _ hy), ?_, ?_⟩
      · rw [← Finset.sum_image hInjU]; exact hwSum
      · have h1 := congrArg Prod.fst hwComb
        have h2 := congrArg Prod.snd hwComb
        rw [finset_sum_smul_fst, Finset.sum_image hInjU] at h1
        rw [finset_sum_smul_snd, Finset.sum_image hInjU] at h2
        simp only [tr, Prod.fst_sub, Prod.snd_sub] at h1 h2
        have hSumW : ∑ y ∈ U, w (tr y) = 1 := by rw [← Finset.sum_image hInjU]; exact hwSum
        have hF1 : ∑ y ∈ U, w (tr y) * (y.1 - o.1) =
            (∑ y ∈ U, w (tr y) * y.1) - o.1 * (∑ y ∈ U, w (tr y)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        have hF2 : ∑ y ∈ U, w (tr y) * (y.2 - o.2) =
            (∑ y ∈ U, w (tr y) * y.2) - o.2 * (∑ y ∈ U, w (tr y)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        dsimp [tr] at hF1 hF2
        rw [hF1, hSumW, mul_one] at h1
        rw [hF2, hSumW, mul_one] at h2
        ext
        · rw [finset_sum_smul_fst]; dsimp [tr]; linarith
        · rw [finset_sum_smul_snd]; dsimp [tr]; linarith
    · intro hMem
      rw [Finset.mem_convexHull'] at hMem ⊢
      rcases hMem with ⟨w, hwNonneg, hwSum, hwComb⟩
      have hp1 : ∑ y ∈ U, w y * y.1 = p.1 := by rw [← finset_sum_smul_fst, hwComb]
      have hp2 : ∑ y ∈ U, w y * y.2 = p.2 := by rw [← finset_sum_smul_snd, hwComb]
      refine ⟨fun z => w (trInv z), ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        dsimp; rw [hL]; exact hwNonneg y hy
      · rw [Finset.sum_image hInjU]; simp_rw [hL]; exact hwSum
      · ext
        · rw [finset_sum_smul_fst, Finset.sum_image hInjU]
          simp_rw [hL]
          have hSplit : ∑ y ∈ U, w y * (tr y).1 =
              (∑ y ∈ U, w y * y.1) - o.1 * (∑ y ∈ U, w y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by dsimp [tr]; ring)
          rw [hSplit, hp1, hwSum, mul_one]; rfl
        · rw [finset_sum_smul_snd, Finset.sum_image hInjU]
          simp_rw [hL]
          have hSplit : ∑ y ∈ U, w y * (tr y).2 =
              (∑ y ∈ U, w y * y.2) - o.2 * (∑ y ∈ U, w y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by dsimp [tr]; ring)
          rw [hSplit, hp2, hwSum, mul_one]; rfl
  rw [inConvexPosition_iff_notMem_convexHull_erase, inConvexPosition_iff_notMem_convexHull_erase]
  constructor
  · intro h p hp
    have hErase : (T.image tr).erase (tr p) = (T.erase p).image tr := by
      ext z; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩; exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩; exact ⟨fun hEq => hyne (hInj hEq), y, hy, rfl⟩
    have hNot := h (tr p) (Finset.mem_image_of_mem _ hp)
    rw [hErase, hHull] at hNot
    exact hNot
  · intro h z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    have hErase : (T.image tr).erase (tr p) = (T.erase p).image tr := by
      ext z'; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, y, hy, rfl⟩; exact ⟨y, ⟨fun hEq => hne (congrArg _ hEq), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩; exact ⟨fun hEq => hyne (hInj hEq), y, hy, rfl⟩
    rw [hErase, hHull]
    exact h p hp

/-- **Projective Hull-Root Reduction** (`ES(n) ≤ Q_n + 2`):
If every abscissa-ordered general-position configuration of `M` points avoiding `(n - 1)`-caps
and convex `n`-gons satisfies `M ≤ Q` (i.e., every `OrderedPlanarConfig (Q + 1)` contains an
`(n - 1)`-cap or a convex `n`-gon), then every general-position planar set of at least `Q + 2`
points contains a convex `n`-gon (`n ≥ 2`). -/
theorem projective_root_reduction {n Q : ℕ} (hn : 2 ≤ n)
    (hQ : ∀ cfg : OrderedPlanarConfig (Q + 1), ¬ AvoidsCapAndGon n (n - 1) cfg) :
    ErdosSzekeresForcing n (Q + 2) := by
  intro S0 hGPS0 hCardS0
  obtain ⟨S, hSubS, hCardS⟩ := Finset.exists_subset_card_eq hCardS0
  have hGPS : GeneralPosition S := generalPosition_subset hSubS hGPS0
  suffices hGoalS : HasConvexNGon n S by
    rcases hGoalS with ⟨T, hTS, hTC, hTConv⟩
    exact ⟨T, Finset.Subset.trans hTS hSubS, hTC, hTConv⟩
  obtain ⟨cfg0, hConvEquiv0⟩ := exists_orderedPlanarConfig_of_generalPosition S hGPS
  rw [← hConvEquiv0 n]
  let M : ℕ := Q + 1
  have hCardEq : S.card = M + 1 := hCardS
  let rootIdx : Fin S.card := ⟨0, by omega⟩
  let o : Point := cfg0.pts rootIdx
  let nonRootIdx : Fin M → Fin S.card := fun i => ⟨i.1 + 1, by omega⟩
  have hNonRootInj : Function.Injective nonRootIdx := by
    intro i j h; exact Fin.ext (by simpa [nonRootIdx] using congrArg Fin.val h)
  let qPt : Fin M → Point := fun i => cfg0.pts (nonRootIdx i) - o
  have hqPos : ∀ i : Fin M, 0 < (qPt i).1 := by
    intro i
    have hlt : rootIdx < nonRootIdx i := by
      change (0 : ℕ) < i.1 + 1; omega
    have hx := cfg0.xStrictMono hlt
    dsimp [qPt, o]; linarith
  have hqDetNe : ∀ i j : Fin M, i ≠ j →
      (qPt i).1 * (qPt j).2 - (qPt i).2 * (qPt j).1 ≠ 0 := by
    intro i j hij
    have hIdxNe : nonRootIdx i ≠ nonRootIdx j := fun h => hij (hNonRootInj h)
    have h0NeI : rootIdx ≠ nonRootIdx i := by
      intro h; have := congrArg Fin.val h; dsimp [rootIdx, nonRootIdx] at this; omega
    have h0NeJ : rootIdx ≠ nonRootIdx j := by
      intro h; have := congrArg Fin.val h; dsimp [rootIdx, nonRootIdx] at this; omega
    have hCol := cfg0.generalPosition_pointFinset
      o (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (cfg0.pts (nonRootIdx i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (cfg0.pts (nonRootIdx j)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun h => h0NeI (cfg0.pts_injective h))
      (fun h => hIdxNe (cfg0.pts_injective h))
      (fun h => h0NeJ (cfg0.pts_injective h))
    have hTr := orient_translate o o (cfg0.pts (nonRootIdx i)) (cfg0.pts (nonRootIdx j))
    rw [← hTr] at hCol
    intro hZero
    apply hCol
    unfold orient
    dsimp [qPt] at hZero
    simp only [sub_self, Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub]
    linarith
  -- Choose `t > 0` small enough that:
  -- (1) `T_t(0, 0).1 < T_t(qPt i).1` for every `i : Fin M`, and
  -- (2) whenever `det(q_i, q_j) > 0`, `T_t(qPt i).1 < T_t(qPt j).1`!
  let BoundsSet : Finset ℝ :=
    insert 1
      ((Finset.univ.image (fun i : Fin M => (2 * |(qPt i).2| + 1) / (qPt i).1)) ∪
       ((Finset.univ ×ˢ Finset.univ).biUnion (fun ij : Fin M × Fin M =>
          let det := (qPt ij.1).1 * (qPt ij.2).2 - (qPt ij.1).2 * (qPt ij.2).1
          if 0 < det then
            {(2 * (|(qPt ij.2).1 - (qPt ij.1).1| + |(qPt ij.2).2 - (qPt ij.1).2|) + 1) / det}
          else ∅)))
  have hBNonempty : BoundsSet.Nonempty := ⟨1, by simp [BoundsSet]⟩
  let Kmax : ℝ := BoundsSet.max' hBNonempty
  have hKmaxGeOne : 1 ≤ Kmax := Finset.le_max' BoundsSet 1 (by simp [BoundsSet])
  let t : ℝ := 1 / (Kmax + 1)
  have htPos : 0 < t := by dsimp [t]; positivity
  have htLeOne : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by linarith)]; linarith
  have hDenZero : 0 < ((0, 0) : Point).1 + t ^ 2 := by dsimp; positivity
  have hDenQ : ∀ i : Fin M, 0 < (qPt i).1 + t ^ 2 := fun i => by
    have := hqPos i; positivity
  have htRootLeft : ∀ i : Fin M, (projRootMap t (0, 0)).1 < (projRootMap t (qPt i)).1 := by
    intro i
    have hMemB : (2 * |(qPt i).2| + 1) / (qPt i).1 ∈ BoundsSet := by
      simp only [BoundsSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨i, Finset.mem_univ i, rfl⟩)
    have hLeK : (2 * |(qPt i).2| + 1) / (qPt i).1 ≤ Kmax := Finset.le_max' BoundsSet _ hMemB
    have hqi : 0 < (qPt i).1 := hqPos i
    have htSmall : t * (2 * |(qPt i).2| + 1) < (qPt i).1 := by
      have h1 : 2 * |(qPt i).2| + 1 ≤ Kmax * (qPt i).1 := (div_le_iff₀ hqi).mp hLeK
      have hKpos : 0 < Kmax + 1 := by linarith
      dsimp [t]
      rw [one_div_mul_eq_div, div_lt_iff₀ hKpos]
      nlinarith
    have hAbs : -|(qPt i).2| ≤ (qPt i).2 := neg_abs_le _
    have hAbsPos : 0 ≤ |(qPt i).2| := abs_nonneg _
    have ht2 : t ^ 2 ≤ t := by nlinarith
    unfold projRootMap; dsimp
    have hD0 : 0 < 0 + t ^ 2 := by positivity
    have hDi : 0 < (qPt i).1 + t ^ 2 := hDenQ i
    rw [div_lt_div_iff₀ hD0 hDi]
    -- Want `(0 - t) * ((qPt i).1 + t^2) < ((qPt i).2 - t) * t^2`, i.e. `0 < t * (qPt i).1 + t^2 * (qPt i).2`!
    -- Divide out `t > 0`: `(qPt i).1 + t * (qPt i).2 > 0` since `(qPt i).1 > t * (2|(qPt i).2| + 1) >= t * |(qPt i).2| >= -t * (qPt i).2`!
    have hCore : 0 < (qPt i).1 + t * (qPt i).2 := by nlinarith
    nlinarith
  have htOrderDet : ∀ i j : Fin M,
      0 < (qPt i).1 * (qPt j).2 - (qPt i).2 * (qPt j).1 →
      (projRootMap t (qPt i)).1 < (projRootMap t (qPt j)).1 := by
    intro i j hDetPos
    let det : ℝ := (qPt i).1 * (qPt j).2 - (qPt i).2 * (qPt j).1
    let num : ℝ := 2 * (|(qPt j).1 - (qPt i).1| + |(qPt j).2 - (qPt i).2|) + 1
    have hMemB : num / det ∈ BoundsSet := by
      simp only [BoundsSet, Finset.mem_insert, Finset.mem_union]
      refine Or.inr (Or.inr ?_)
      rw [Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, ?_⟩
      change num / det ∈ (if 0 < det then {num / det} else ∅)
      split_ifs with hCond
      · exact Finset.mem_singleton_self _
      · exact absurd hDetPos hCond
    have hLeK : num / det ≤ Kmax := Finset.le_max' BoundsSet _ hMemB
    have htSmall : t * num < det := by
      have h1 : num ≤ Kmax * det := (div_le_iff₀ hDetPos).mp hLeK
      have hKpos : 0 < Kmax + 1 := by linarith
      dsimp [t]
      rw [one_div_mul_eq_div, div_lt_iff₀ hKpos]
      have hNumPos : 0 < num := by
        dsimp [num]
        have := abs_nonneg ((qPt j).1 - (qPt i).1)
        have := abs_nonneg ((qPt j).2 - (qPt i).2)
        linarith
      nlinarith
    have hAbs1 : -|(qPt j).1 - (qPt i).1| ≤ (qPt j).1 - (qPt i).1 := neg_abs_le _
    have hAbs2 : -|(qPt j).2 - (qPt i).2| ≤ (qPt j).2 - (qPt i).2 := neg_abs_le _
    have hAbsP1 : 0 ≤ |(qPt j).1 - (qPt i).1| := abs_nonneg _
    have hAbsP2 : 0 ≤ |(qPt j).2 - (qPt i).2| := abs_nonneg _
    have ht2 : t ^ 2 ≤ t := by nlinarith
    unfold projRootMap; dsimp
    rw [div_lt_div_iff₀ (hDenQ i) (hDenQ j)]
    -- Difference `((qPt j).2 - t) * ((qPt i).1 + t^2) - ((qPt i).2 - t) * ((qPt j).1 + t^2)`
    -- `= det + t * ((qPt j).1 - (qPt i).1) + t^2 * ((qPt j).2 - (qPt i).2)`!
    have hId :
        ((qPt j).2 - t) * ((qPt i).1 + t ^ 2) - ((qPt i).2 - t) * ((qPt j).1 + t ^ 2) =
          det + t * ((qPt j).1 - (qPt i).1) + t ^ 2 * ((qPt j).2 - (qPt i).2) := by
      dsimp [det]; ring
    have hTerm1 : -t * |(qPt j).1 - (qPt i).1| ≤ t * ((qPt j).1 - (qPt i).1) := by nlinarith
    have hTerm2 : -t * |(qPt j).2 - (qPt i).2| ≤ t ^ 2 * ((qPt j).2 - (qPt i).2) := by
      have : -(t ^ 2) * |(qPt j).2 - (qPt i).2| ≤ t ^ 2 * ((qPt j).2 - (qPt i).2) := by nlinarith
      nlinarith
    dsimp [num] at htSmall
    linarith
  -- Consequence: for `i ≠ j`, `(projRootMap t (qPt i)).1 < (projRootMap t (qPt j)).1` implies
  -- `0 < det(q_i, q_j)`, hence `0 < orient (projRootMap t (0,0)) (projRootMap t (qPt i)) (projRootMap t (qPt j))`!
  have htDistinctX : ∀ i j : Fin M, i ≠ j →
      (projRootMap t (qPt i)).1 ≠ (projRootMap t (qPt j)).1 := by
    intro i j hij
    rcases lt_or_gt_of_ne (hqDetNe i j hij) with hNeg | hPos
    · have hPosSwap : 0 < (qPt j).1 * (qPt i).2 - (qPt j).2 * (qPt i).1 := by linarith
      exact ne_of_gt (htOrderDet j i hPosSwap)
    · exact ne_of_lt (htOrderDet i j hPos)
  have htRootCup : ∀ i j : Fin M,
      (projRootMap t (qPt i)).1 < (projRootMap t (qPt j)).1 →
      0 < orient (projRootMap t (0, 0)) (projRootMap t (qPt i)) (projRootMap t (qPt j)) := by
    intro i j hxLt
    have hij : i ≠ j := fun h => by rw [h] at hxLt; exact lt_irrefl _ hxLt
    have hDetPos : 0 < (qPt i).1 * (qPt j).2 - (qPt i).2 * (qPt j).1 := by
      rcases lt_or_gt_of_ne (hqDetNe i j hij) with hNeg | hPos
      · exfalso
        have hPosSwap : 0 < (qPt j).1 * (qPt i).2 - (qPt j).2 * (qPt i).1 := by linarith
        exact absurd (lt_trans hxLt (htOrderDet j i hPosSwap)) (lt_irrefl _)
      · exact hPos
    have hOrOrig : orient (0, 0) (qPt i) (qPt j) =
        (qPt i).1 * (qPt j).2 - (qPt i).2 * (qPt j).1 := by
      unfold orient; dsimp; ring
    have hScale := orient_projRootMap (t := t) hDenZero (hDenQ i) (hDenQ j)
    have hDenProd : 0 < (((0, 0) : Point).1 + t ^ 2) * ((qPt i).1 + t ^ 2) * ((qPt j).1 + t ^ 2) :=
      mul_pos (mul_pos hDenZero (hDenQ i)) (hDenQ j)
    rw [hOrOrig] at hScale
    nlinarith
  -- Assemble the full projected configuration `cfgFull : OrderedPlanarConfig (M + 1)` where
  -- index `0` is `projRootMap t (0, 0)` and indices `1 .. M` are `projRootMap t (qPt i)` sorted by `x`!
  let wMap : Fin M → Point := fun i => projRootMap t (qPt i)
  have hwInj : Function.Injective wMap := by
    intro i j hEq
    by_contra hij
    exact htDistinctX i j hij (congrArg Prod.fst hEq)
  let SNonRoot : Finset Point := Finset.univ.image wMap
  have hCardNonRoot : SNonRoot.card = M := by
    rw [Finset.card_image_of_injective _ hwInj, Finset.card_fin]
  let lePt : Point → Point → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
  let _ : DecidableRel lePt := fun p q => by dsimp [lePt]; infer_instance
  have _ : IsTrans Point lePt := ⟨fun a b c hab hbc => by
    dsimp [lePt] at hab hbc ⊢
    rcases hab with h1 | ⟨h1e, h1y⟩ <;> rcases hbc with h2 | ⟨h2e, h2y⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_trans h1y h2y⟩⟩
  have _ : Std.Antisymm lePt := ⟨fun a b hab hba => by
    dsimp [lePt] at hab hba
    rcases hab with h1 | ⟨h1e, h1y⟩ <;> rcases hba with h2 | ⟨h2e, h2y⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact Prod.ext h1e (le_antisymm h1y h2y)⟩
  have _ : Std.Total lePt := ⟨fun a b => by
    dsimp [lePt]
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a.2 b.2 with hyle | hyge
      · exact Or.inl (Or.inr ⟨heq, hyle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hyge⟩)
    · exact Or.inr (Or.inl hgt)⟩
  let Lnr : List Point := SNonRoot.sort lePt
  have hLenLnr : Lnr.length = M := by
    change (SNonRoot.sort lePt).length = M
    rw [Finset.length_sort, hCardNonRoot]
  have hNodupLnr : Lnr.Nodup := SNonRoot.sort_nodup lePt
  have hSortedLnr : Lnr.Pairwise lePt := Finset.pairwise_sort SNonRoot lePt
  let subPts : Fin M → Point := fun k => Lnr.get (k.cast hLenLnr.symm)
  have hSubMem : ∀ k : Fin M, subPts k ∈ SNonRoot := fun k =>
    (SNonRoot.mem_sort lePt).mp (List.get_mem Lnr (k.cast hLenLnr.symm))
  have hSubInj : Function.Injective subPts := fun k1 k2 hEq => by
    have hIdx := (List.Nodup.get_inj_iff hNodupLnr).mp hEq
    exact Fin.ext (by simpa using congrArg Fin.val hIdx)
  have hSubXStrict : StrictMono (fun k : Fin M => (subPts k).1) := by
    intro k1 k2 hk
    have hCastLt : k1.cast hLenLnr.symm < k2.cast hLenLnr.symm := hk
    have hRel : lePt (subPts k1) (subPts k2) := List.Pairwise.rel_get_of_lt hSortedLnr hCastLt
    rcases Finset.mem_image.mp (hSubMem k1) with ⟨i1, _, hEq1⟩
    rcases Finset.mem_image.mp (hSubMem k2) with ⟨i2, _, hEq2⟩
    have hiNe : i1 ≠ i2 := fun h => (ne_of_lt hk) (hSubInj (by rw [← hEq1, ← hEq2, h]))
    have hxNe : (subPts k1).1 ≠ (subPts k2).1 := by
      rw [← hEq1, ← hEq2]; exact htDistinctX i1 i2 hiNe
    rcases hRel with hlt | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq hxNe
  -- Translate + project image of `cfg0.pointFinset`:
  let STrans : Finset Point := cfg0.pointFinset.image (fun p => p - o)
  have hSTransPos : ∀ y ∈ STrans, 0 < y.1 + t ^ 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨idx, _, rfl⟩
    by_cases h0 : idx.1 = 0
    · have hIdx : idx = rootIdx := Fin.ext h0
      rw [hIdx]; change 0 < (o - o).1 + t ^ 2; simp; positivity
    · let j : Fin M := ⟨idx.1 - 1, by omega⟩
      have hIdx : idx = nonRootIdx j := Fin.ext (by dsimp [nonRootIdx, j]; omega)
      rw [hIdx]; exact hDenQ j
  let SProj : Finset Point := STrans.image (projRootMap t)
  have hGPSProj : GeneralPosition SProj := by
    intro a' ha' b' hb' c' hc' hab' hbc' hac'
    rcases Finset.mem_image.mp ha' with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨c1, hc1, rfl⟩
    rcases Finset.mem_image.mp ha1 with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb1 with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hc1 with ⟨c0, hc0, rfl⟩
    have hScale := orient_projRootMap (t := t)
      (hSTransPos _ ha1) (hSTransPos _ hb1) (hSTransPos _ hc1)
    rw [orient_translate] at hScale
    have hOrigNe := cfg0.generalPosition_pointFinset a0 ha0 b0 hb0 c0 hc0
      (fun h => hab' (by rw [h])) (fun h => hbc' (by rw [h])) (fun h => hac' (by rw [h]))
    intro hZero
    rw [hZero, zero_mul] at hScale
    exact hOrigNe hScale.symm
  have hSubInSProj : ∀ k : Fin M, subPts k ∈ SProj := by
    intro k
    rcases Finset.mem_image.mp (hSubMem k) with ⟨i, _, hEq⟩
    rw [← hEq]
    refine Finset.mem_image_of_mem (projRootMap t) ?_
    refine Finset.mem_image_of_mem (fun p => p - o) ?_
    exact Finset.mem_image_of_mem cfg0.pts (Finset.mem_univ (nonRootIdx i))
  let cfgSub : OrderedPlanarConfig M :=
    { pts := subPts
      xStrictMono := hSubXStrict
      genPos := fun i j k hij hjk =>
        hGPSProj _ (hSubInSProj i) _ (hSubInSProj j) _ (hSubInSProj k)
          (fun h => (ne_of_lt hij) (hSubInj h))
          (fun h => (ne_of_lt hjk) (hSubInj h))
          (fun h => (ne_of_lt (lt_trans hij hjk)) (hSubInj h)) }
  have hSubFinsetSub : cfgSub.pointFinset ⊆ SProj := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact hSubInSProj k
  -- Helper: any `HasConvexNGon n SProj` pulls back to `HasConvexNGon n cfg0.pointFinset`!
  have hPullBack : HasConvexNGon n SProj → HasConvexNGon n cfg0.pointFinset := by
    rintro ⟨T'', hT''Sub, hT''Card, hT''Conv⟩
    let T' : Finset Point := STrans.filter (fun y => projRootMap t y ∈ T'')
    have hT'Sub : T' ⊆ STrans := Finset.filter_subset _ _
    have hT'Image : T'.image (projRootMap t) = T'' := by
      ext z; simp only [T', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hz⟩, rfl⟩; exact hz
      · intro hz
        rcases Finset.mem_image.mp (hT''Sub hz) with ⟨y, hy, rfl⟩
        exact ⟨y, ⟨hy, hz⟩, rfl⟩
    have hInjST : ∀ x ∈ T', ∀ y ∈ T', projRootMap t x = projRootMap t y → x = y :=
      fun x hx y hy hEq => projRootMap_injOn (hSTransPos x (hT'Sub hx)) (hSTransPos y (hT'Sub hy)) hEq
    have hT'Card : T'.card = n := by
      have hc : (T'.image (projRootMap t)).card = T'.card := Finset.card_image_of_injOn hInjST
      rw [hT'Image] at hc; omega
    have hT'Conv : InConvexPosition T' := by
      rw [← inConvexPosition_image_projRootMap_iff (fun y hy => hSTransPos y (hT'Sub hy)), hT'Image]
      exact hT''Conv
    let T0 : Finset Point := cfg0.pointFinset.filter (fun p => p - o ∈ T')
    have hT0Image : T0.image (fun p => p - o) = T' := by
      ext y; simp only [T0, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hy
        rcases Finset.mem_image.mp (hT'Sub hy) with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, hy⟩, rfl⟩
    have hTrInj : Function.Injective (fun p : Point => p - o) := fun p1 p2 h => by
      ext
      · have := congrArg Prod.fst h; dsimp at this; linarith
      · have := congrArg Prod.snd h; dsimp at this; linarith
    refine ⟨T0, Finset.filter_subset _ _, ?_, ?_⟩
    · have hc := Finset.card_image_of_injective T0 hTrInj
      rw [hT0Image] at hc; omega
    · rw [← inConvexPosition_image_translate_iff T0 o, hT0Image]
      exact hT'Conv
  -- Apply `hQ` to the vertically reflected non-root configuration `cfgSub.reflectVertical`!
  have hNotAvoid := hQ cfgSub.reflectVertical
  unfold AvoidsCapAndGon at hNotAvoid
  by_cases hSubGon : HasConvexNGon n cfgSub.pointFinset
  · apply hPullBack
    rcases hSubGon with ⟨T, hTSub, hTCard, hTConv⟩
    exact ⟨T, Finset.Subset.trans hTSub hSubFinsetSub, hTCard, hTConv⟩
  · have hRefGon : ¬ HasConvexNGon n cfgSub.reflectVertical.pointFinset := by
      intro ⟨T', hT'Sub, hT'Card, hT'Conv⟩
      let I : Finset (Fin M) := Finset.univ.filter (fun k => cfgSub.reflectVertical.pts k ∈ T')
      have hImg : I.image cfgSub.reflectVertical.pts = T' := by
        ext z; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hz
          rcases Finset.mem_image.mp (hT'Sub hz) with ⟨k, _, rfl⟩
          exact ⟨k, hz, rfl⟩
      rw [← hImg] at hT'Card hT'Conv
      have hICard : I.card = n := by
        rwa [Finset.card_image_of_injective _ cfgSub.reflectVertical.pts_injective] at hT'Card
      apply hSubGon
      refine ⟨I.image cfgSub.pts, ?_, ?_, (cfgSub.inConvexPosition_reflectVertical_iff I).mp hT'Conv⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        exact Finset.mem_image_of_mem cfgSub.pts (Finset.mem_univ k)
      · rw [Finset.card_image_of_injective _ cfgSub.pts_injective, hICard]
    have hRefCap : cfgSub.reflectVertical.HasNCap (n - 1) := by
      by_contra hNoCap
      exact hNotAvoid ⟨hNoCap, hRefGon⟩
    rcases hRefCap with ⟨U, hUCapRef, hULen⟩
    have hUCup : IsCupChain cfgSub U := (isCapChain_reflectVertical_iff cfgSub U).mp hUCapRef
    -- Prepend the projective root `projRootMap t (0, 0)` to `U` inside `cfgFull`!
    let fullPts : Fin (M + 1) → Point :=
      Fin.cases (projRootMap t (0, 0)) subPts
    have hFullInSProj : ∀ r : Fin (M + 1), fullPts r ∈ SProj := by
      intro r
      refine Fin.cases ?_ ?_ r
      · refine Finset.mem_image_of_mem (projRootMap t) ?_
        have h0Mem : (0, 0) ∈ STrans := by
          have hoMem : o ∈ cfg0.pointFinset :=
            Finset.mem_image_of_mem cfg0.pts (Finset.mem_univ rootIdx)
          have hSub0 : o - o = (0, 0) := by ext <;> simp
          rw [← hSub0]
          exact Finset.mem_image_of_mem (fun p => p - o) hoMem
        exact h0Mem
      · intro k; exact hSubInSProj k
    have hFullXStrict : StrictMono (fun r : Fin (M + 1) => (fullPts r).1) := by
      intro r1 r2 hr
      cases r1 using Fin.cases with
      | zero =>
        cases r2 using Fin.cases with
        | zero => exact absurd hr (lt_irrefl _)
        | succ k2 =>
          rcases Finset.mem_image.mp (hSubMem k2) with ⟨i2, _, hEq2⟩
          change (projRootMap t (0, 0)).1 < (subPts k2).1
          rw [← hEq2]
          exact htRootLeft i2
      | succ k1 =>
        cases r2 using Fin.cases with
        | zero =>
          exfalso
          have := Fin.succ_pos k1
          exact absurd (lt_trans hr this) (lt_irrefl _)
        | succ k2 =>
          have hk : k1 < k2 := Fin.succ_lt_succ_iff.mp hr
          exact hSubXStrict hk
    have hFullInj : Function.Injective fullPts := fun r1 r2 hEq => by
      rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
      · have hx := hFullXStrict hlt; dsimp at hx; rw [hEq] at hx; exact absurd hx (lt_irrefl _)
      · rfl
      · have hx := hFullXStrict hgt; dsimp at hx; rw [hEq] at hx; exact absurd hx (lt_irrefl _)
    let cfgFull : OrderedPlanarConfig (M + 1) :=
      { pts := fullPts
        xStrictMono := hFullXStrict
        genPos := fun i j k hij hjk =>
          hGPSProj _ (hFullInSProj i) _ (hFullInSProj j) _ (hFullInSProj k)
            (fun h => (ne_of_lt hij) (hFullInj h))
            (fun h => (ne_of_lt hjk) (hFullInj h))
            (fun h => (ne_of_lt (lt_trans hij hjk)) (hFullInj h)) }
    let UFull : List (Fin (M + 1)) := (0 : Fin (M + 1)) :: U.map Fin.succ
    have hLenUFull : UFull.length = n := by
      simp only [UFull, List.length_cons, List.length_map, hULen]
      omega
    have hMapCup : IsCupChain cfgFull (U.map Fin.succ) := by
      have hPw : (U.map Fin.succ).Pairwise (· < ·) :=
        List.Pairwise.map Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h) hUCup.pairwise_lt
      refine isCupChain_of_pairwise_all_triples _ hPw ?_
      intro a' ha' b' hb' c' hc' hab' hbc'
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hT := hUCup.all_triples a ha b hb c hc
        (Fin.succ_lt_succ_iff.mp hab') (Fin.succ_lt_succ_iff.mp hbc')
      exact ⟨hab', hbc', hT.2.2⟩
    have hRootCupAll : ∀ k1 k2 : Fin M, k1 < k2 →
        cfgFull.CupTriple 0 k1.succ k2.succ := by
      intro k1 k2 hk
      refine ⟨Fin.succ_pos k1, Fin.succ_lt_succ_iff.mpr hk, ?_⟩
      rcases Finset.mem_image.mp (hSubMem k1) with ⟨i1, _, hEq1⟩
      rcases Finset.mem_image.mp (hSubMem k2) with ⟨i2, _, hEq2⟩
      change 0 < orient (projRootMap t (0, 0)) (subPts k1) (subPts k2)
      have hxLt : (wMap i1).1 < (wMap i2).1 := by
        rw [hEq1, hEq2]; exact hSubXStrict hk
      rw [← hEq1, ← hEq2]
      exact htRootCup i1 i2 hxLt
    have hUFullCup : IsCupChain cfgFull UFull := by
      dsimp [UFull]
      cases hEqU : U with
      | nil => exact IsCupChain.single 0
      | cons k1 rest1 =>
        cases rest1 with
        | nil =>
          simp only [List.map_cons, List.map_nil]
          exact IsCupChain.pair 0 k1.succ (Fin.succ_pos k1)
        | cons k2 rest2 =>
          rw [hEqU] at hUCup hMapCup
          have hk12 : k1 < k2 := (List.pairwise_cons.mp hUCup.pairwise_lt).1 k2 (by simp)
          simp only [List.map_cons] at hMapCup ⊢
          exact IsCupChain.cons 0 k1.succ k2.succ (rest2.map Fin.succ)
            (hRootCupAll k1 k2 hk12) hMapCup
    apply hPullBack
    rcases hasConvexNGon_of_isCupChain hUFullCup hLenUFull with ⟨T, hTSub, hTCard, hTConv⟩
    refine ⟨T, ?_, hTCard, hTConv⟩
    intro p hp
    rcases Finset.mem_image.mp (hTSub hp) with ⟨r, _, rfl⟩
    exact hFullInSProj r


/-! ## Section C: Eight-Case Three-Chain Bridge and Minimum-Slope Residual Transfer -/

lemma list_eq_append_two_of_length_ge_two {α : Type*} :
    ∀ (l : List α) {s : α}, 2 ≤ l.length → l.getLast? = some s →
      ∃ (init : List α) (f : α), l = init ++ [f, s] ∧ init.length + 2 = l.length
  | [], _, hLen, _ => by simp at hLen
  | [_], _, hLen, _ => by simp at hLen
  | [f, x], s, _, hLast => by
    simp at hLast; subst hLast
    exact ⟨[], f, rfl, rfl⟩
  | a :: b :: c :: rest, s, _, hLast => by
    have hSubLen : 2 ≤ (b :: c :: rest).length := by simp
    have hSubLast : (b :: c :: rest).getLast? = some s := by simpa using hLast
    rcases list_eq_append_two_of_length_ge_two (b :: c :: rest) hSubLen hSubLast with
      ⟨init, f, hEq, hL⟩
    refine ⟨a :: init, f, ?_, by simp at hL ⊢; omega⟩
    simp [hEq]

lemma list_eq_append_three_of_length_ge_three {α : Type*} :
    ∀ (l : List α) {t : α}, 3 ≤ l.length → l.getLast? = some t →
      ∃ (init : List α) (v u : α), l = init ++ [v, u, t] ∧ init.length + 3 = l.length
  | [], _, hLen, _ => by simp at hLen
  | [_], _, hLen, _ => by simp at hLen
  | [_, _], _, hLen, _ => by simp at hLen
  | [v, u, x], t, _, hLast => by
    simp at hLast; subst hLast
    exact ⟨[], v, u, rfl, rfl⟩
  | a :: b :: c :: d :: rest, t, _, hLast => by
    have hSubLen : 3 ≤ (b :: c :: d :: rest).length := by simp
    have hSubLast : (b :: c :: d :: rest).getLast? = some t := by simpa using hLast
    rcases list_eq_append_three_of_length_ge_three (b :: c :: d :: rest) hSubLen hSubLast with
      ⟨init, v, u, hEq, hL⟩
    refine ⟨a :: init, v, u, ?_, by simp at hL ⊢; omega⟩
    simp [hEq]

lemma sublist_append_drop_last {α : Type*} (init : List α) (v u t : α) :
    (init ++ [v, u]).Sublist (init ++ [v, u, t]) := by
  have h1 : [v, u].Sublist [v, u, t] :=
    List.Sublist.cons_cons v (List.Sublist.cons_cons u (List.nil_sublist [t]))
  exact List.Sublist.append (List.Sublist.refl init) h1

/-- **Three-Chain Bridge Lemma** (Norin–Yuditsky Claim 3.3 / Schroeder Lemma 3.1):
For `n ≥ 6`, suppose an `(n - 2)`-cup `F` ends at `s`, an `(n - 1)`-cup `P` starts at `s` and
ends at `t`, and an `(n - 2)`-cap `J` starts with `(s, q)` (`J = s :: q :: J_tail`).
If `q ≠ t`, then `cfg` contains an `(n - 1)`-cap or a convex `n`-gon. -/
theorem three_chain_bridge {N n : ℕ} (hn : 6 ≤ n) {cfg : OrderedPlanarConfig N}
    {F P J_tail : List (Fin N)} {s t q : Fin N}
    (hFCup : IsCupChain cfg F) (hFLen : F.length = n - 2) (hFLast : F.getLast? = some s)
    (hPCup : IsCupChain cfg P) (hPLen : P.length = n - 1)
    (hPHead : P.head? = some s) (hPLast : P.getLast? = some t)
    (hJCap : IsCapChain cfg (s :: q :: J_tail))
    (hJLen : (s :: q :: J_tail).length = n - 2)
    (hqtNe : q ≠ t) :
    cfg.HasNCap (n - 1) ∨ HasConvexNGon n cfg.pointFinset := by
  -- Unpack `F = F_init ++ [f, s]`
  obtain ⟨F_init, f, hFEq, hFInitLen⟩ :=
    list_eq_append_two_of_length_ge_two F (by omega) hFLast
  rw [hFEq] at hFCup
  have hFPw := hFCup.pairwise_lt
  have hfs : f < s :=
    (List.pairwise_append.mp hFPw).2.1 |> List.pairwise_cons.mp |>.1 s (by simp)
  -- Unpack `P = s :: P_rest` with `3 ≤ P_rest.length` (`n - 1 ≥ 5 ⇒ P_rest.length ≥ 4 ≥ 3`),
  -- so `P = (s :: P_mid) ++ [v, u, t]` with `s < v < u < t`!
  cases P with
  | nil => simp at hPHead
  | cons s0 P_rest =>
    simp only [List.head?_cons, Option.some.injEq] at hPHead
    subst hPHead
    have hPRestLen : 3 ≤ P_rest.length := by simp at hPLen; omega
    have hPRestLast : P_rest.getLast? = some t := by
      cases P_rest with
      | nil => simp at hPRestLen
      | cons _ _ => simpa using hPLast
    obtain ⟨P_mid, v, u, hPRestEq, hPMidLen⟩ :=
      list_eq_append_three_of_length_ge_three P_rest hPRestLen hPRestLast
    have hPEq : s0 :: P_rest = (s0 :: P_mid) ++ [v, u, t] := by simp [hPRestEq]
    have hPPw := hPCup.pairwise_lt
    rw [hPEq] at hPPw
    have hsv : s0 < v :=
      (List.pairwise_append.mp hPPw).2.2 s0 (by simp) v (by simp)
    have hvu : v < u :=
      (List.pairwise_append.mp hPPw).2.1 |> List.pairwise_cons.mp |>.1 u (by simp)
    have hut : u < t :=
      ((List.pairwise_append.mp hPPw).2.1 |> List.pairwise_cons.mp |>.2 |>
        List.pairwise_cons.mp).1 t (by simp)
    have hst : s0 < t := lt_trans hsv (lt_trans hvu hut)
    have hsu : s0 < u := lt_trans hsv hvu
    -- Unpack `J_tail = q_next :: J_rest` (since `n - 2 ≥ 4 ⇒ J_tail.length ≥ 2 ≥ 1`)
    cases J_tail with
    | nil => simp at hJLen; omega
    | cons q_next J_rest =>
      have hJPw := hJCap.pairwise_lt
      have hsq : s0 < q := (List.pairwise_cons.mp hJPw).1 q (by simp)
      have hqqn : q < q_next :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hJPw).2).1 q_next (by simp)
      have hCapSQQn : cfg.CapTriple s0 q q_next :=
        hJCap.all_triples s0 (by simp) q (by simp) q_next (by simp) hsq hqqn
      have hJSubCap : IsCapChain cfg (q :: q_next :: J_rest) :=
        hJCap.sublist (List.Sublist.cons s0 (List.Sublist.refl _))
      -- Case 1: `(f, s0, q)` is a cap -> prepend `f` to `s0 :: q :: q_next :: J_rest`!
      rcases cfg.cupTriple_or_capTriple hfs hsq with hCupFSQ | hCapFSQ
      · -- Otherwise `(f, s0, q)` is a cup -> `F ++ [q]` is an `(n - 1)`-cup!
        have hFqCup : IsCupChain cfg (F_init ++ [f, s0, q]) := hFCup.snoc hCupFSQ
        rcases lt_or_gt_of_ne hqtNe with hqtLt | htqLt
        · -- Subcase `q < t`:
          rcases cfg.cupTriple_or_capTriple hsq hqtLt with hCupSQT | hCapSQT
          · -- Case 2: `t` above `s0 q` -> `(F, q, t)` is an `n`-cup!
            have hFqtCup : IsCupChain cfg ((F_init ++ [f]) ++ [s0, q, t]) := by
              have hAssoc : F_init ++ [f, s0, q] = (F_init ++ [f]) ++ [s0, q] := by simp
              rw [hAssoc] at hFqCup
              exact hFqCup.snoc hCupSQT
            refine Or.inr (hasConvexNGon_of_isCupChain hFqtCup ?_)
            simp at hJLen ⊢; omega
          · -- Case 3: `t` below `s0 q` -> `P` (`(n-1)`-cup) and `[s0, q, t]` (`3`-cap) share `(s0, t)`!
            let A3 : List (Fin N) := [s0, q, t]
            have hCapA3 : IsCapChain cfg A3 :=
              IsCapChain.cons s0 q t [] hCapSQT (IsCapChain.pair q t hqtLt)
            have hPBds := list_head_last_bounds_of_pairwise_lt hPCup.pairwise_lt
              (rfl : (s0 :: P_rest).head? = some s0) hPLast
            have hABds := list_head_last_bounds_of_pairwise_lt hCapA3.pairwise_lt
              (rfl : A3.head? = some s0) (rfl : A3.getLast? = some t)
            have hMain := common_endpoints_cup_cap_disjoint_and_convex hst hPCup hCapA3
              hPBds.1 hPBds.2.1 hABds.1 hABds.2.1
              hPBds.2.2.1 hPBds.2.2.2 hABds.2.2.1 hABds.2.2.2
            refine Or.inr ⟨((s0 :: P_rest).toFinset ∪ A3.toFinset).image cfg.pts, ?_, ?_, hMain.2.2⟩
            · intro p hp
              rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
              exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
            · have hc := hMain.2.1
              have hA3Len : A3.length = 3 := rfl
              omega
        · -- Subcase `t < q`:
          rcases cfg.cupTriple_or_capTriple hut htqLt with hCupUTQ | hCapUTQ
          · -- Case 4: `q` above `u t` -> `P ++ [q]` is an `n`-cup!
            have hPCup' : IsCupChain cfg (((s0 :: P_mid) ++ [v]) ++ [u, t]) := by
              simpa [hPEq] using hPCup
            have hPqCup : IsCupChain cfg (((s0 :: P_mid) ++ [v]) ++ [u, t, q]) :=
              hPCup'.snoc hCupUTQ
            refine Or.inr (hasConvexNGon_of_isCupChain hPqCup ?_)
            have hPL : ((s0 :: P_mid) ++ [v, u, t]).length = n - 1 := by rw [← hPEq]; exact hPLen
            simp at hPL ⊢; omega
          · -- Otherwise `(u, t, q)` is a cap! Compare `t` against `s0 q`:
            rcases cfg.cupTriple_or_capTriple hst htqLt with hCupSTQ | hCapSTQ
            · -- Case 5: `t` below `s0 q` (`CupTriple s0 t q`, so `m(s0, q) < m(t, q)`) ->
              -- `[u, t, q, q_next, ...]` is an `(n - 1)`-cap!
              have hm1 : cfg.slope s0 q < cfg.slope t q :=
                (cfg.slope_mid_bounds_of_cupTriple hCupSTQ).2
              have hm2 : cfg.slope q q_next < cfg.slope s0 q :=
                (cfg.slope_gt_iff_capTriple hsq hqqn).mpr hCapSQQn
              have hCapTQQn : cfg.CapTriple t q q_next :=
                (cfg.slope_gt_iff_capTriple htqLt hqqn).mp (lt_trans hm2 hm1)
              have hCap1 : IsCapChain cfg (t :: q :: q_next :: J_rest) :=
                IsCapChain.cons t q q_next J_rest hCapTQQn hJSubCap
              have hCap2 : IsCapChain cfg (u :: t :: q :: q_next :: J_rest) :=
                IsCapChain.cons u t q (q_next :: J_rest) hCapUTQ hCap1
              refine Or.inl ⟨u :: t :: q :: q_next :: J_rest, hCap2, ?_⟩
              simp at hJLen ⊢; omega
            · -- Otherwise `t` is above `s0 q` (`CapTriple s0 t q`). Compare `u` against `s0 q`:
              have huq : u < q := lt_trans hut htqLt
              rcases cfg.cupTriple_or_capTriple hsu huq with hCupSUQ | hCapSUQ
              · -- `u` is below `s0 q` (`CupTriple s0 u q`, so `m(s0, q) < m(u, q)`).
                -- Compare `q` against `v u`:
                rcases cfg.cupTriple_or_capTriple hvu huq with hCupVUQ | hCapVUQ
                · -- Case 7: `q` above `v u` (`CupTriple v u q`) ->
                  -- `((P \ {t}) ++ [q])` (`(n-1)`-cup from `s0` to `q`) + `[s0, t, q]` (`3`-cap)!
                  have hPDrop : IsCupChain cfg ((s0 :: P_mid) ++ [v, u]) := by
                    have hPCupEq : IsCupChain cfg ((s0 :: P_mid) ++ [v, u, t]) := by
                      simpa [hPEq] using hPCup
                    exact hPCupEq.sublist (sublist_append_drop_last (s0 :: P_mid) v u t)
                  have hPqAlt : IsCupChain cfg ((s0 :: P_mid) ++ [v, u, q]) :=
                    hPDrop.snoc hCupVUQ
                  have hPqHead : ((s0 :: P_mid) ++ [v, u, q]).head? = some s0 := by simp
                  have hPqLast : ((s0 :: P_mid) ++ [v, u, q]).getLast? = some q := by
                    rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
                  let A3 : List (Fin N) := [s0, t, q]
                  have hCapA3 : IsCapChain cfg A3 :=
                    IsCapChain.cons s0 t q [] hCapSTQ (IsCapChain.pair t q htqLt)
                  have hPBds := list_head_last_bounds_of_pairwise_lt hPqAlt.pairwise_lt
                    hPqHead hPqLast
                  have hABds := list_head_last_bounds_of_pairwise_lt hCapA3.pairwise_lt
                    (rfl : A3.head? = some s0) (rfl : A3.getLast? = some q)
                  have hMain := common_endpoints_cup_cap_disjoint_and_convex hsq hPqAlt hCapA3
                    hPBds.1 hPBds.2.1 hABds.1 hABds.2.1
                    hPBds.2.2.1 hPBds.2.2.2 hABds.2.2.1 hABds.2.2.2
                  refine Or.inr ⟨(((s0 :: P_mid) ++ [v, u, q]).toFinset ∪ A3.toFinset).image cfg.pts,
                    ?_, ?_, hMain.2.2⟩
                  · intro p hp
                    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
                    exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
                  · have hc := hMain.2.1
                    have hPL : ((s0 :: P_mid) ++ [v, u, t]).length = n - 1 := by
                      rw [← hPEq]; exact hPLen
                    have hPqL : ((s0 :: P_mid) ++ [v, u, q]).length = n - 1 := by
                      simp at hPL ⊢; exact hPL
                    have hA3Len : A3.length = 3 := rfl
                    omega
                · -- Case 8: `q` below `v u` (`CapTriple v u q`) ->
                  -- `[v, u, q, q_next, ...]` is an `(n - 1)`-cap!
                  have hm1 : cfg.slope s0 q < cfg.slope u q :=
                    (cfg.slope_mid_bounds_of_cupTriple hCupSUQ).2
                  have hm2 : cfg.slope q q_next < cfg.slope s0 q :=
                    (cfg.slope_gt_iff_capTriple hsq hqqn).mpr hCapSQQn
                  have hCapUQQn : cfg.CapTriple u q q_next :=
                    (cfg.slope_gt_iff_capTriple huq hqqn).mp (lt_trans hm2 hm1)
                  have hCap1 : IsCapChain cfg (u :: q :: q_next :: J_rest) :=
                    IsCapChain.cons u q q_next J_rest hCapUQQn hJSubCap
                  have hCap2 : IsCapChain cfg (v :: u :: q :: q_next :: J_rest) :=
                    IsCapChain.cons v u q (q_next :: J_rest) hCapVUQ hCap1
                  refine Or.inl ⟨v :: u :: q :: q_next :: J_rest, hCap2, ?_⟩
                  simp at hJLen ⊢; omega
              · -- Case 6: `u` above `s0 q` (`CapTriple s0 u q`, so `m(s0, q) < m(s0, u)`) ->
                -- `F ++ [u, t]` is an `n`-cup!
                have hm1 : cfg.slope f s0 < cfg.slope s0 q :=
                  (cfg.slope_lt_iff_cupTriple hfs hsq).mpr hCupFSQ
                have hm2 : cfg.slope s0 q < cfg.slope s0 u :=
                  (cfg.slope_mid_bounds_of_capTriple hCapSUQ).2
                have hCupFSU : cfg.CupTriple f s0 u :=
                  (cfg.slope_lt_iff_cupTriple hfs hsu).mp (lt_trans hm1 hm2)
                have hFuCup : IsCupChain cfg ((F_init ++ [f]) ++ [s0, u]) := by
                  have h1 : IsCupChain cfg (F_init ++ [f, s0, u]) := hFCup.snoc hCupFSU
                  simpa using h1
                have hCupSUT : cfg.CupTriple s0 u t := by
                  have hPCupEq : IsCupChain cfg ((s0 :: P_mid) ++ [v, u, t]) := by
                    simpa [hPEq] using hPCup
                  exact hPCupEq.all_triples s0 (by simp) u (by simp) t (by simp) hsu hut
                have hFutCup : IsCupChain cfg ((F_init ++ [f]) ++ [s0, u, t]) :=
                  hFuCup.snoc hCupSUT
                refine Or.inr (hasConvexNGon_of_isCupChain hFutCup ?_)
                simp at hJLen ⊢; omega
      · -- Case 1: `(f, s0, q)` is a cap -> `f :: s0 :: q :: q_next :: J_rest` is an `(n - 1)`-cap!
        refine Or.inl ⟨f :: s0 :: q :: q_next :: J_rest,
          IsCapChain.cons f s0 q (q_next :: J_rest) hCapFSQ hJCap, ?_⟩
        simp at hJLen ⊢; omega

/-- Uniqueness of incident chord slopes from any vertex `x` in an `OrderedPlanarConfig`. -/
lemma slope_inj_of_ne {N : ℕ} (cfg : OrderedPlanarConfig N) {x y z : Fin N}
    (hyx : y ≠ x) (hzx : z ≠ x) (hEq : cfg.slope x y = cfg.slope x z) : y = z := by
  by_contra hyz
  have hxny : (cfg.pts y).1 - (cfg.pts x).1 ≠ 0 := by
    rcases lt_or_gt_of_ne hyx with hlt | hgt
    · exact ne_of_lt (sub_neg.mpr (cfg.xStrictMono hlt))
    · exact ne_of_gt (sub_pos.mpr (cfg.xStrictMono hgt))
  have hxnz : (cfg.pts z).1 - (cfg.pts x).1 ≠ 0 := by
    rcases lt_or_gt_of_ne hzx with hlt | hgt
    · exact ne_of_lt (sub_neg.mpr (cfg.xStrictMono hlt))
    · exact ne_of_gt (sub_pos.mpr (cfg.xStrictMono hgt))
  unfold OrderedPlanarConfig.slope at hEq
  have hCross := (div_eq_div_iff hxny hxnz).mp hEq
  have hCol : orient (cfg.pts x) (cfg.pts y) (cfg.pts z) = 0 := by
    unfold orient; linarith
  exact cfg.generalPosition_pointFinset
    (cfg.pts x) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (cfg.pts y) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (cfg.pts z) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun h => hyx.symm (cfg.pts_injective h))
    (fun h => hyz (cfg.pts_injective h))
    (fun h => hzx.symm (cfg.pts_injective h)) hCol

lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {la lb : List α}, la.Pairwise (· < ·) → lb.Pairwise (· < ·) →
      (∀ z : α, z ∈ la ↔ z ∈ lb) → la = lb
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hMem => absurd ((hMem b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, hMem => absurd ((hMem a).mp (by simp)) (by simp)
  | a :: s, b :: t, hPwA, hPwB, hMem => by
    have hA := List.pairwise_cons.mp hPwA
    have hB := List.pairwise_cons.mp hPwB
    have haInB : a ∈ b :: t := (hMem a).mp (by simp)
    have hbInA : b ∈ a :: s := (hMem b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp haInB with rfl | hat
      · rfl
      · rcases List.mem_cons.mp hbInA with rfl | hbs
        · rfl
        · exact absurd (lt_trans (hA.1 b hbs) (hB.1 a hat)) (lt_irrefl _)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_of_mem_iff hA.2 hB.2 ?_
    intro z
    constructor
    · intro hzs
      have hza : a < z := hA.1 z hzs
      rcases List.mem_cons.mp ((hMem z).mp (List.mem_cons_of_mem a hzs)) with rfl | hzt
      · exact absurd hza (lt_irrefl _)
      · exact hzt
    · intro hzt
      have hza : a < z := hB.1 z hzt
      rcases List.mem_cons.mp ((hMem z).mpr (List.mem_cons_of_mem a hzt)) with rfl | hzs
      · exact absurd hza (lt_irrefl _)
      · exact hzs

/-- Pull back a cup chain in `cfg` whose vertices all lie in `I` to `cfg.restrictFinset I`. -/
lemma pull_back_cupChain_to_restrictFinset {N : ℕ} {cfg : OrderedPlanarConfig N}
    (I : Finset (Fin N)) {l : List (Fin N)}
    (hCup : IsCupChain cfg l) (hIn : ∀ z ∈ l, z ∈ I) :
    ∃ l' : List (Fin I.card),
      IsCupChain (cfg.restrictFinset I) l' ∧
      l'.map (I.orderEmbOfFin rfl) = l := by
  -- Build `l'` by filtering `Finset.univ.sort (· ≤ ·)` on `Fin I.card` for elements mapping into `l`!
  let emb := I.orderEmbOfFin rfl
  let S_I : Finset (Fin I.card) := Finset.univ.filter (fun r => emb r ∈ l.toFinset)
  let l' : List (Fin I.card) := S_I.sort (· ≤ ·)
  have hPw' : l'.Pairwise (· < ·) := finset_sort_pairwise_lt S_I
  have hMapPw : (l'.map emb).Pairwise (· < ·) :=
    List.Pairwise.map emb (fun _ _ h => emb.strictMono h) hPw'
  have hMapEq : l'.map emb = l := by
    refine list_eq_of_pairwise_lt_of_mem_iff hMapPw hCup.pairwise_lt ?_
    intro z
    simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrS : r ∈ S_I := (S_I.mem_sort (· ≤ ·)).mp hr
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hrS).2
    · intro hzl
      have hzI : z ∈ I := hIn z hzl
      -- `I.orderEmbOfFin rfl` is surjective onto `I`!
      have hImgEmb : Finset.univ.image emb = I := by
        simp [emb]
      rw [← hImgEmb] at hzI
      rcases Finset.mem_image.mp hzI with ⟨r, _, rfl⟩
      refine ⟨r, (S_I.mem_sort (· ≤ ·)).mpr ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, List.mem_toFinset.mpr hzl⟩
  refine ⟨l', ?_, hMapEq⟩
  refine isCupChain_of_pairwise_all_triples l' hPw' ?_
  intro a ha b hb c hc hab hbc
  have haL : emb a ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem ha
  have hbL : emb b ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem hb
  have hcL : emb c ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem hc
  have hT := hCup.all_triples _ haL _ hbL _ hcL (emb.strictMono hab) (emb.strictMono hbc)
  exact ⟨hab, hbc, hT.2.2⟩

/-- Pull back a cap chain in `cfg` whose vertices all lie in `I` to `cfg.restrictFinset I`. -/
lemma pull_back_capChain_to_restrictFinset {N : ℕ} {cfg : OrderedPlanarConfig N}
    (I : Finset (Fin N)) {l : List (Fin N)}
    (hCap : IsCapChain cfg l) (hIn : ∀ z ∈ l, z ∈ I) :
    ∃ l' : List (Fin I.card),
      IsCapChain (cfg.restrictFinset I) l' ∧
      l'.map (I.orderEmbOfFin rfl) = l := by
  let emb := I.orderEmbOfFin rfl
  let S_I : Finset (Fin I.card) := Finset.univ.filter (fun r => emb r ∈ l.toFinset)
  let l' : List (Fin I.card) := S_I.sort (· ≤ ·)
  have hPw' : l'.Pairwise (· < ·) := finset_sort_pairwise_lt S_I
  have hMapPw : (l'.map emb).Pairwise (· < ·) :=
    List.Pairwise.map emb (fun _ _ h => emb.strictMono h) hPw'
  have hMapEq : l'.map emb = l := by
    refine list_eq_of_pairwise_lt_of_mem_iff hMapPw hCap.pairwise_lt ?_
    intro z
    simp only [List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrS : r ∈ S_I := (S_I.mem_sort (· ≤ ·)).mp hr
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hrS).2
    · intro hzl
      have hzI : z ∈ I := hIn z hzl
      have hImgEmb : Finset.univ.image emb = I := by
        simp [emb]
      rw [← hImgEmb] at hzI
      rcases Finset.mem_image.mp hzI with ⟨r, _, rfl⟩
      refine ⟨r, (S_I.mem_sort (· ≤ ·)).mpr ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, List.mem_toFinset.mpr hzl⟩
  refine ⟨l', ?_, hMapEq⟩
  refine isCapChain_of_pairwise_all_triples l' hPw' ?_
  intro a ha b hb c hc hab hbc
  have haL : emb a ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem ha
  have hbL : emb b ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem hb
  have hcL : emb c ∈ l := by rw [← hMapEq]; exact List.mem_map_of_mem hc
  have hT := hCap.all_triples _ haL _ hbL _ hcL (emb.strictMono hab) (emb.strictMono hbc)
  exact ⟨hab, hbc, hT.2.2⟩

/-- **Residual Transfer Theorem** (`Q_n ≤ C_n + D_n`, Schroeder Theorem 3.2):
For `n ≥ 6`, if every `OrderedPlanarConfig (C + 1)` fails `AvoidsCapCupGon n (n - 1) (n - 1)`
and every `OrderedPlanarConfig (D + 1)` fails `AvoidsResidualJunction n`, then every
`OrderedPlanarConfig (C + D + 1)` fails `AvoidsCapAndGon n (n - 1)`. -/
theorem residual_transfer_projective {n C D : ℕ} (hn : 6 ≤ n)
    (hC : ∀ cfg : OrderedPlanarConfig (C + 1), ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg)
    (hD : ∀ cfg : OrderedPlanarConfig (D + 1), ¬ AvoidsResidualJunction n cfg) :
    ∀ cfg : OrderedPlanarConfig (C + D + 1), ¬ AvoidsCapAndGon n (n - 1) cfg := by
  -- First note `C ≥ 1` (since a 1-point configuration avoids `(n-1)`-caps, `(n-1)`-cups, and `n`-gons)!
  have hCPos : 1 ≤ C := by
    by_contra hC0
    have hCEq0 : C = 0 := by omega
    subst hCEq0
    let cfg1 : OrderedPlanarConfig 1 :=
      { pts := fun _ => (0, 0)
        xStrictMono := fun i j h => by omega
        genPos := fun i j _ hij _ => by omega }
    apply hC cfg1
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨l, hCap, hLen⟩
      have hSub : l.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hc1 : l.toFinset.card ≤ 1 := le_trans (Finset.card_le_card hSub) (by simp)
      rw [List.toFinset_card_of_nodup hCap.nodup] at hc1
      omega
    · rintro ⟨l, hCup, hLen⟩
      have hc1 : l.toFinset.card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      rw [List.toFinset_card_of_nodup hCup.nodup] at hc1
      omega
    · rintro ⟨T, hTSub, hTCard, _⟩
      have hc1 : T.card ≤ 1 := le_trans (Finset.card_le_card hTSub) (by rw [cfg1.card_pointFinset])
      omega
  intro cfg ⟨hNoCap, hNoGon⟩
  let M : ℕ := C + D + 1
  have hMGe2 : 2 ≤ M := by dsimp [M]; omega
  -- Minimum-slope neighbor `pFn x ∈ Finset.univ.erase x`
  have hEraseNe : ∀ x : Fin M, (Finset.univ.erase x).Nonempty := by
    intro x
    have hc : (Finset.univ.erase x).card = M - 1 := by simp
    exact Finset.card_pos.mp (by omega)
  have hMinEx : ∀ x : Fin M, ∃ y ∈ Finset.univ.erase x,
      ∀ z ∈ Finset.univ.erase x, cfg.slope x y ≤ cfg.slope x z :=
    fun x => (Finset.univ.erase x).exists_min_image (cfg.slope x) (hEraseNe x)
  let pFn : Fin M → Fin M := fun x => Classical.choose (hMinEx x)
  have hpNe : ∀ x : Fin M, pFn x ≠ x := fun x =>
    (Finset.mem_erase.mp (Classical.choose_spec (hMinEx x)).1).1
  have hpMin : ∀ x z : Fin M, z ≠ x → z ≠ pFn x →
      cfg.slope x (pFn x) < cfg.slope x z := by
    intro x z hzx hzp
    have hLe := (Classical.choose_spec (hMinEx x)).2 z
      (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩)
    exact lt_of_le_of_ne hLe (fun hEq => hzp (slope_inj_of_ne cfg (hpNe x) hzx hEq).symm)
  let U : Finset (Fin M) := Finset.univ.filter (fun x => x < pFn x)
  let L : Finset (Fin M) := Finset.univ.filter (fun x => pFn x < x)
  have hDisjUL : Disjoint U L := by
    rw [Finset.disjoint_iff_ne]
    intro u hu l hl hEq
    subst hEq
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hl).2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hUnionUL : U ∪ L = Finset.univ := by
    ext x; simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases lt_or_gt_of_ne (hpNe x) with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
  -- `pFn` maps `U` into `L` and `L` into `U`:
  have hpUtoL : ∀ x ∈ U, pFn x ∈ L := by
    intro x hxU
    have hxy : x < pFn x := (Finset.mem_filter.mp hxU).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (hpNe (pFn x)) with hlt | hgt
    · exact hlt
    · exfalso
      let y := pFn x
      let z := pFn y
      have hyz : y < z := hgt
      have hzx : z ≠ x := ne_of_gt (lt_trans hxy hyz)
      have hzy : z ≠ y := ne_of_gt hyz
      have hm1 : cfg.slope y z < cfg.slope x y := by
        rw [cfg.slope_symm y x]
        exact hpMin y x (ne_of_lt hxy) (ne_of_lt (lt_trans hxy hyz))
      have hCapXYZ : cfg.CapTriple x y z := (cfg.slope_gt_iff_capTriple hxy hyz).mp hm1
      have hm2 : cfg.slope x z < cfg.slope x y := (cfg.slope_mid_bounds_of_capTriple hCapXYZ).2
      exact absurd (lt_trans hm2 (hpMin x z hzx hzy)) (lt_irrefl _)
  have hpLtoU : ∀ x ∈ L, pFn x ∈ U := by
    intro x hxL
    have hyx : pFn x < x := (Finset.mem_filter.mp hxL).2
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (hpNe (pFn x)) with hlt | hgt
    · exfalso
      let y := pFn x
      let z := pFn y
      have hzy : z < y := hlt
      have hzx : z ≠ x := ne_of_lt (lt_trans hzy hyx)
      have hzyNe : z ≠ y := ne_of_lt hzy
      have hm1 : cfg.slope z y < cfg.slope y x := by
        rw [cfg.slope_symm y z]
        exact hpMin y x (ne_of_gt hyx) (ne_of_gt (lt_trans hzy hyx))
      have hCupZYX : cfg.CupTriple z y x := (cfg.slope_lt_iff_cupTriple hzy hyx).mp hm1
      have hm2 : cfg.slope x z < cfg.slope x y := by
        rw [cfg.slope_symm z x, cfg.slope_symm y x]
        exact (cfg.slope_mid_bounds_of_cupTriple hCupZYX).2
      exact absurd (lt_trans hm2 (hpMin x z hzx hzyNe)) (lt_irrefl _)
    · exact hgt
  -- Rightward cap extension from any cap of length >= 2 ending at `x ∈ U`:
  have hExtendCapRight : ∀ (A : List (Fin M)) (x : Fin M),
      IsCapChain cfg A → 2 ≤ A.length → A.getLast? = some x → x ∈ U →
      IsCapChain cfg (A ++ [pFn x]) := by
    intro A x hACap hALen hALast hxU
    obtain ⟨A_init, w, hAEq, _⟩ := list_eq_append_two_of_length_ge_two A hALen hALast
    rw [hAEq] at hACap ⊢
    have hwx : w < x :=
      (List.pairwise_append.mp hACap.pairwise_lt).2.1 |> List.pairwise_cons.mp |>.1 x (by simp)
    have hxy : x < pFn x := (Finset.mem_filter.mp hxU).2
    have hwp : w ≠ pFn x := ne_of_lt (lt_trans hwx hxy)
    have hm : cfg.slope x (pFn x) < cfg.slope w x := by
      rw [cfg.slope_symm x w]
      exact hpMin x w (ne_of_lt hwx) hwp
    have hTurn : cfg.CapTriple w x (pFn x) := (cfg.slope_gt_iff_capTriple hwx hxy).mp hm
    have hAssoc : (A_init ++ [w, x]) ++ [pFn x] = A_init ++ [w, x, pFn x] := by simp
    rw [hAssoc]
    exact hACap.snoc hTurn
  -- Leftward cup extension from any cup of length >= 2 starting at `x ∈ L`:
  have hExtendCupLeft : ∀ (B : List (Fin M)) (x : Fin M),
      IsCupChain cfg B → 2 ≤ B.length → B.head? = some x → x ∈ L →
      IsCupChain cfg (pFn x :: B) := by
    intro B x hBCup hBLen hBHead hxL
    cases B with
    | nil => simp at hBHead
    | cons x0 tail =>
      simp only [List.head?_cons, Option.some.injEq] at hBHead
      subst hBHead
      cases tail with
      | nil => simp at hBLen
      | cons w rest =>
        have hxw : x0 < w := (List.pairwise_cons.mp hBCup.pairwise_lt).1 w (by simp)
        have hpx : pFn x0 < x0 := (Finset.mem_filter.mp hxL).2
        have hpw : w ≠ pFn x0 := ne_of_gt (lt_trans hpx hxw)
        have hm : cfg.slope (pFn x0) x0 < cfg.slope x0 w := by
          rw [cfg.slope_symm x0 (pFn x0)]
          exact hpMin x0 w (ne_of_gt hxw) hpw
        exact IsCupChain.cons (pFn x0) x0 w rest
          ((cfg.slope_lt_iff_cupTriple hpx hxw).mp hm) hBCup
  -- `U` contains no `(n - 2)`-cap:
  have hUNoCap : ¬ (cfg.restrictFinset U).HasNCap (n - 2) := by
    rintro ⟨A_U, hCapAU, hLenAU⟩
    have ⟨hACap, hAInU⟩ := isCapChain_map_restrictFinset hCapAU
    let A := A_U.map (U.orderEmbOfFin rfl)
    have hALen : A.length = n - 2 := by simp [A, hLenAU]
    have hANe : A ≠ [] := List.ne_nil_of_length_pos (by omega)
    let x := A.getLast hANe
    have hxLast : A.getLast? = some x := List.getLast?_eq_getLast_of_ne_nil hANe
    have hxU : x ∈ U := hAInU x (List.getLast_mem hANe)
    have hExt := hExtendCapRight A x hACap (by omega) hxLast hxU
    exact hNoCap ⟨A ++ [pFn x], hExt, by simp [hALen]; omega⟩
  -- Define junction owners `G ⊆ U`, residual `R = U \ G`, and balanced `H = L ∪ G`!
  let IsUJunction : Fin M → Prop := fun u =>
    ∃ (F J : List (Fin M)),
      (∀ z ∈ F, z ∈ U) ∧ (∀ z ∈ J, z ∈ U) ∧
      IsCupChain cfg F ∧ F.length = n - 2 ∧ F.getLast? = some u ∧
      IsCapChain cfg J ∧ J.length = n - 3 ∧ J.head? = some u
  let G : Finset (Fin M) := U.filter IsUJunction
  let R : Finset (Fin M) := U \ G
  let H : Finset (Fin M) := L ∪ G
  have hRSubU : R ⊆ U := Finset.sdiff_subset
  have hGSubU : G ⊆ U := Finset.filter_subset _ _
  have hCardPart : H.card + R.card = C + D + 1 := by
    have hDisjLG : Disjoint L G := Disjoint.mono_right hGSubU hDisjUL.symm
    have hCardH : H.card = L.card + G.card := Finset.card_union_of_disjoint hDisjLG
    have hCardU : R.card + G.card = U.card := Finset.card_sdiff_add_card_eq_card hGSubU
    have hCardAll : U.card + L.card = M := by
      rw [← Finset.card_union_of_disjoint hDisjUL, hUnionUL, Finset.card_fin]
    dsimp [M] at hCardAll
    omega
  -- Prove `R.card ≤ D` by showing every `(D + 1)`-subset of `R` would satisfy `AvoidsResidualJunction n`!
  have hRCardLe : R.card ≤ D := by
    by_contra hRGt
    have hDLeR : D + 1 ≤ R.card := by omega
    obtain ⟨R0, hR0SubR, hR0Card⟩ := Finset.exists_subset_card_eq hDLeR
    let cfgR0 : OrderedPlanarConfig (D + 1) :=
      { pts := fun i => (cfg.restrictFinset R0).pts (i.cast hR0Card.symm)
        xStrictMono := fun _ _ h => (cfg.restrictFinset R0).xStrictMono h
        genPos := fun _ _ _ h12 h23 => (cfg.restrictFinset R0).genPos _ _ _ h12 h23 }
    apply hD cfgR0
    have hR0SubU : R0 ⊆ U := Finset.Subset.trans hR0SubR hRSubU
    let embR0 : Fin (D + 1) ↪o Fin M :=
      (Fin.castOrderIso hR0Card.symm).toOrderEmbedding.trans (R0.orderEmbOfFin rfl)
    have hEmbMemR0 : ∀ i : Fin (D + 1), embR0 i ∈ R0 := fun i =>
      Finset.orderEmbOfFin_mem R0 rfl (i.cast hR0Card.symm)
    have hLiftCap : ∀ {l : List (Fin (D + 1))}, IsCapChain cfgR0 l →
        IsCapChain cfg (l.map embR0) := by
      intro l h
      induction h with
      | nil => exact IsCapChain.nil
      | single _ => exact IsCapChain.single _
      | pair _ _ hab => exact IsCapChain.pair _ _ (embR0.strictMono hab)
      | cons _ _ _ _ hTurn _ ih =>
        exact IsCapChain.cons _ _ _ _
          ⟨embR0.strictMono hTurn.1, embR0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
    have hLiftCup : ∀ {l : List (Fin (D + 1))}, IsCupChain cfgR0 l →
        IsCupChain cfg (l.map embR0) := by
      intro l h
      induction h with
      | nil => exact IsCupChain.nil
      | single _ => exact IsCupChain.single _
      | pair _ _ hab => exact IsCupChain.pair _ _ (embR0.strictMono hab)
      | cons _ _ _ _ hTurn _ ih =>
        exact IsCupChain.cons _ _ _ _
          ⟨embR0.strictMono hTurn.1, embR0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨l, hCap, hLen⟩
      have hCapM := hLiftCap hCap
      have hInU : ∀ z ∈ l.map embR0, z ∈ U := by
        intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
        exact hR0SubU (hEmbMemR0 i)
      obtain ⟨lU, hCapU, hMapU⟩ := pull_back_capChain_to_restrictFinset U hCapM hInU
      exact hUNoCap ⟨lU, hCapU, by have := congrArg List.length hMapU; simp [hLen] at this; exact this⟩
    · rintro ⟨T, hTSub, hTCard, hTConv⟩
      apply hNoGon
      refine ⟨T, ?_, hTCard, hTConv⟩
      intro p hp
      rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ (embR0 i))
    · rintro ⟨u0, F0, J0, hFCup0, hFLen0, hFLast0, hJCap0, hJLen0, hJHead0⟩
      let u := embR0 u0
      have huR : u ∈ R := hR0SubR (hEmbMemR0 u0)
      have huU : u ∈ U := hRSubU huR
      have huNotG : u ∉ G := (Finset.mem_sdiff.mp huR).2
      apply huNotG
      rw [Finset.mem_filter]
      refine ⟨huU, F0.map embR0, J0.map embR0, ?_, ?_, hLiftCup hFCup0,
        by simp [hFLen0], ?_, hLiftCap hJCap0, by simp [hJLen0], ?_⟩
      · intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hR0SubU (hEmbMemR0 i)
      · intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hR0SubU (hEmbMemR0 i)
      · rw [List.getLast?_map, hFLast0]; rfl
      · rw [List.head?_map, hJHead0]; rfl
  -- Hence `C + 1 ≤ H.card`! Choose `H0 ⊆ H` of cardinality `C + 1` and apply `hC`:
  have hHCardGe : C + 1 ≤ H.card := by omega
  obtain ⟨H0, hH0SubH, hH0Card⟩ := Finset.exists_subset_card_eq hHCardGe
  let embH0 : Fin (C + 1) ↪o Fin M :=
    (Fin.castOrderIso hH0Card.symm).toOrderEmbedding.trans (H0.orderEmbOfFin rfl)
  have hEmbMemH : ∀ i : Fin (C + 1), embH0 i ∈ H := fun i =>
    hH0SubH (Finset.orderEmbOfFin_mem H0 rfl (i.cast hH0Card.symm))
  let cfgH0 : OrderedPlanarConfig (C + 1) :=
    { pts := fun i => (cfg.restrictFinset H0).pts (i.cast hH0Card.symm)
      xStrictMono := fun _ _ h => (cfg.restrictFinset H0).xStrictMono h
      genPos := fun _ _ _ h12 h23 => (cfg.restrictFinset H0).genPos _ _ _ h12 h23 }
  have hLiftCapH : ∀ {l : List (Fin (C + 1))}, IsCapChain cfgH0 l →
      IsCapChain cfg (l.map embH0) := by
    intro l h
    induction h with
    | nil => exact IsCapChain.nil
    | single _ => exact IsCapChain.single _
    | pair _ _ hab => exact IsCapChain.pair _ _ (embH0.strictMono hab)
    | cons _ _ _ _ hTurn _ ih =>
      exact IsCapChain.cons _ _ _ _
        ⟨embH0.strictMono hTurn.1, embH0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
  have hLiftCupH : ∀ {l : List (Fin (C + 1))}, IsCupChain cfgH0 l →
      IsCupChain cfg (l.map embH0) := by
    intro l h
    induction h with
    | nil => exact IsCupChain.nil
    | single _ => exact IsCupChain.single _
    | pair _ _ hab => exact IsCupChain.pair _ _ (embH0.strictMono hab)
    | cons _ _ _ _ hTurn _ ih =>
      exact IsCupChain.cons _ _ _ _
        ⟨embH0.strictMono hTurn.1, embH0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
  have hHCupEx : cfgH0.HasNCup (n - 1) := by
    by_contra hNoCupH
    apply hC cfgH0
    refine ⟨?_, hNoCupH, ?_⟩
    · rintro ⟨l, hCap, hLen⟩
      exact hNoCap ⟨l.map embH0, hLiftCapH hCap, by simp [hLen]⟩
    · rintro ⟨T, hTSub, hTCard, hTConv⟩
      apply hNoGon
      refine ⟨T, ?_, hTCard, hTConv⟩
      intro p hp
      rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ (embH0 i))
  rcases hHCupEx with ⟨P0, hPCup0, hPLen0⟩
  let P : List (Fin M) := P0.map embH0
  have hPCup : IsCupChain cfg P := hLiftCupH hPCup0
  have hPLen : P.length = n - 1 := by simp [P, hPLen0]
  have hPInH : ∀ z ∈ P, z ∈ H := by
    intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; exact hEmbMemH i
  have hPNe : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  let s : Fin M := P.head hPNe
  let t : Fin M := P.getLast hPNe
  have hPHead : P.head? = some s := List.head?_eq_some_head hPNe
  have hPLast : P.getLast? = some t := List.getLast?_eq_getLast_of_ne_nil hPNe
  have hsH : s ∈ H := hPInH s (List.head_mem hPNe)
  have htH : t ∈ H := hPInH t (List.getLast_mem hPNe)
  -- `s ∉ L` (otherwise extending `P` leftward by `pFn s` gives an `n`-cup in `cfg`!):
  have hsNotL : s ∉ L := by
    intro hsL
    have hExt := hExtendCupLeft P s hPCup (by omega) hPHead hsL
    exact hNoGon (hasConvexNGon_of_isCupChain hExt (by simp [hPLen]; omega))
  have hsG : s ∈ G := by
    rcases Finset.mem_union.mp hsH with hsL | hsG
    · exact absurd hsL hsNotL
    · exact hsG
  -- `t ∉ G` (otherwise extending `t`'s `(n-3)`-cap in `U` rightward gives an `(n-2)`-cap starting at `t`,
  -- whose join with `P`'s final edge gives either an `n`-cup or an `(n-1)`-cap!):
  have htNotG : t ∉ G := by
    intro htG
    rcases (Finset.mem_filter.mp htG).2 with
      ⟨_, Jt, _, hJtInU, _, _, _, hJtCap, hJtLen, hJtHead⟩
    have hJtNe : Jt ≠ [] := List.ne_nil_of_length_pos (by omega)
    let wt : Fin M := Jt.getLast hJtNe
    have hwtLast : Jt.getLast? = some wt := List.getLast?_eq_getLast_of_ne_nil hJtNe
    have hwtU : wt ∈ U := hJtInU wt (List.getLast_mem hJtNe)
    have hJtExt : IsCapChain cfg (Jt ++ [pFn wt]) :=
      hExtendCapRight Jt wt hJtCap (by omega) hwtLast hwtU
    -- Note `Jt` has length `n - 3 ≥ 3 ≥ 2`, so `Jt = t :: qt :: Jt_rest`, hence `Jt ++ [pFn wt] = t :: qt :: (Jt_rest ++ [pFn wt])`!
    cases Jt with
    | nil => simp at hJtHead
    | cons t0 Jt_tail =>
      simp only [List.head?_cons, Option.some.injEq] at hJtHead
      subst hJtHead
      cases Jt_tail with
      | nil => simp at hJtLen; omega
      | cons qt Jt_rest =>
        have hqt : t < qt := (List.pairwise_cons.mp hJtCap.pairwise_lt).1 qt (by simp)
        obtain ⟨P_init, uP, hPEq, _⟩ := list_eq_append_two_of_length_ge_two P (by omega) hPLast
        rw [hPEq] at hPCup
        have huPt : uP < t :=
          (List.pairwise_append.mp hPCup.pairwise_lt).2.1 |> List.pairwise_cons.mp |>.1 t (by simp)
        rcases cfg.cupTriple_or_capTriple huPt hqt with hCupJ | hCapJ
        · have hFullCup : IsCupChain cfg (P_init ++ [uP, t, qt]) := hPCup.snoc hCupJ
          have hLP : (P_init ++ [uP, t]).length = n - 1 := by rw [← hPEq]; exact hPLen
          exact hNoGon (hasConvexNGon_of_isCupChain hFullCup (by simp at hLP ⊢; omega))
        · have hExtEq : (t :: qt :: Jt_rest) ++ [pFn wt] = t :: qt :: (Jt_rest ++ [pFn wt]) := rfl
          rw [hExtEq] at hJtExt
          have hFullCap : IsCapChain cfg (uP :: t :: qt :: (Jt_rest ++ [pFn wt])) :=
            IsCapChain.cons uP t qt (Jt_rest ++ [pFn wt]) hCapJ hJtExt
          exact hNoCap ⟨_, hFullCap, by simp at hJtLen ⊢; omega⟩
  have htL : t ∈ L := by
    rcases Finset.mem_union.mp htH with htL | htG
    · exact htL
    · exact absurd htG htNotG
  -- Unpack `s ∈ G`: `F` is an `(n - 2)`-cup in `U` ending at `s`, and `J0` is an `(n - 3)`-cap in `U` starting at `s`!
  rcases (Finset.mem_filter.mp hsG).2 with
    ⟨F, J0, _, hJ0InU, hFCup, hFLen, hFLast, hJ0Cap, hJ0Len, hJ0Head⟩
  have hJ0Ne : J0 ≠ [] := List.ne_nil_of_length_pos (by omega)
  let wJ : Fin M := J0.getLast hJ0Ne
  have hwJLast : J0.getLast? = some wJ := List.getLast?_eq_getLast_of_ne_nil hJ0Ne
  have hwJU : wJ ∈ U := hJ0InU wJ (List.getLast_mem hJ0Ne)
  have hJExt : IsCapChain cfg (J0 ++ [pFn wJ]) :=
    hExtendCapRight J0 wJ hJ0Cap (by omega) hwJLast hwJU
  cases J0 with
  | nil => simp at hJ0Head
  | cons s0 J0_tail =>
    simp only [List.head?_cons, Option.some.injEq] at hJ0Head
    subst hJ0Head
    cases J0_tail with
    | nil => simp at hJ0Len; omega
    | cons q J0_rest =>
      -- Notice `q ∈ J0`, hence `q ∈ U`, whereas `t ∈ L` and `Disjoint U L`, so `q ≠ t`!!
      have hqU : q ∈ U := hJ0InU q (by simp)
      have hqtNe : q ≠ t := by
        intro hEq; subst hEq
        exact Finset.disjoint_left.mp hDisjUL hqU htL
      have hExtEq : (s :: q :: J0_rest) ++ [pFn wJ] = s :: q :: (J0_rest ++ [pFn wJ]) := rfl
      rw [hExtEq] at hJExt
      have hJExtLen : (s :: q :: (J0_rest ++ [pFn wJ])).length = n - 2 := by
        simp at hJ0Len ⊢; omega
      rcases three_chain_bridge hn hFCup hFLen hFLast hPCup hPLen hPHead hPLast
          hJExt hJExtLen hqtNe with hCapOut | hGonOut
      · exact hNoCap hCapOut
      · exact hNoGon hGonOut

/-- **Master Additive Partition Bound** (`ES(n) ≤ C_n + D_n + 2`, `n ≥ 6`):
If every `OrderedPlanarConfig (C + 1)` fails `AvoidsCapCupGon n (n - 1) (n - 1)` and every
`OrderedPlanarConfig (D + 1)` fails `AvoidsResidualJunction n`, then every general-position
planar set of at least `C + D + 2` points contains `n` points in convex position. -/
theorem erdos_szekeres_le_balanced_add_residual_add_two {n C D : ℕ} (hn : 6 ≤ n)
    (hC : ∀ cfg : OrderedPlanarConfig (C + 1), ¬ AvoidsCapCupGon n (n - 1) (n - 1) cfg)
    (hD : ∀ cfg : OrderedPlanarConfig (D + 1), ¬ AvoidsResidualJunction n cfg) :
    ErdosSzekeresForcing n (C + D + 2) :=
  projective_root_reduction (by omega) (residual_transfer_projective hn hC hD)

/-! ## Section D: Five-Point Heptagon Residual Transversal (`D_7 ≤ M_7(5, 6) + 5`) -/

/-- **Five-Point Heptagon Residual Transversal** (Schroeder Theorem 4.3):
If every `OrderedPlanarConfig (B + 1)` fails `AvoidsCapCupGon 7 5 6` (i.e., `M_7(5, 6) ≤ B`),
then every `OrderedPlanarConfig (B + 6)` fails `AvoidsResidualJunction 7` (i.e., `D_7 ≤ B + 5`). -/
theorem heptagon_residual_five_point_transversal {B : ℕ}
    (hB : ∀ cfg : OrderedPlanarConfig (B + 1), ¬ AvoidsCapCupGon 7 5 6 cfg) :
    ∀ cfg : OrderedPlanarConfig (B + 6), ¬ AvoidsResidualJunction 7 cfg := by
  intro cfg ⟨hNoFiveCap, hNoHept, hNoJunc⟩
  let M : ℕ := B + 6
  -- Call `a` a right root if it starts no 3-cap in `cfg` (`∀ q r, a < q → q < r → CupTriple a q r`).
  let IsRightRoot : Fin M → Prop := fun a =>
    ∀ q r : Fin M, a < q → q < r → cfg.CupTriple a q r
  -- Lemma 4.1: Every endpoint of a 6-cup in `cfg` is a right root!
  have hEndpointRightRoot : ∀ (U : List (Fin M)) (s : Fin M),
      IsCupChain cfg U → U.length = 6 → U.getLast? = some s → IsRightRoot s := by
    intro U s hUCup hULen hULast q r hsq hqr
    rcases cfg.cupTriple_or_capTriple hsq hqr with hCupSQR | hCapSQR
    · exact hCupSQR
    · exfalso
      obtain ⟨U_init, u, hUEq, hUInitLen⟩ := list_eq_append_two_of_length_ge_two U (by omega) hULast
      rw [hUEq] at hUCup
      have hus : u < s :=
        (List.pairwise_append.mp hUCup.pairwise_lt).2.1 |> List.pairwise_cons.mp |>.1 s (by simp)
      rcases cfg.cupTriple_or_capTriple hus hsq with hCupUSQ | hCapUSQ
      · -- Appending `q` gives a 7-cup, hence a convex heptagon!
        have hSevenCup : IsCupChain cfg (U_init ++ [u, s, q]) := hUCup.snoc hCupUSQ
        exact hNoHept (hasConvexNGon_of_isCupChain hSevenCup (by simp at hUInitLen ⊢; omega))
      · -- Otherwise `u` ends the 5-cup `U_init ++ [u]` and starts the 4-cap `[u, s, q, r]`!
        have hFiveCup : IsCupChain cfg (U_init ++ [u]) :=
          hUCup.sublist (List.Sublist.append (List.Sublist.refl U_init)
            (List.Sublist.cons_cons u (List.nil_sublist [s])))
        have hFiveLast : (U_init ++ [u]).getLast? = some u := by simp
        have hFourCap : IsCapChain cfg [u, s, q, r] :=
          IsCapChain.cons u s q [r] hCapUSQ
            (IsCapChain.cons s q r [] hCapSQR (IsCapChain.pair q r hqr))
        exact hNoJunc ⟨u, U_init ++ [u], [u, s, q, r],
          hFiveCup, by simp; omega, hFiveLast, hFourCap, rfl, rfl⟩
  -- Lemma 4.2: If `a < b` are the first two vertices of a 6-cup and `a` is a right root,
  -- then EVERY 6-cup ending at `b` must start at `a`!
  have hAnchor : ∀ (a b : Fin M) (tail : List (Fin M)),
      IsCupChain cfg (a :: b :: tail) → (a :: b :: tail).length = 6 →
      IsRightRoot a →
      ∀ (V : List (Fin M)), IsCupChain cfg V → V.length = 6 → V.getLast? = some b →
      V.head? = some a := by
    intro a b tail hAbCup hAbLen haRoot V hVCup hVLen hVLast
    cases V with
    | nil => simp at hVLen
    | cons x V_tail =>
      simp only [List.head?_cons, Option.some.injEq]
      cases V_tail with
      | nil => simp at hVLen
      | cons y V_rest =>
        have hxy : x < y := (List.pairwise_cons.mp hVCup.pairwise_lt).1 y (by simp)
        have hVBds := list_head_last_bounds_of_pairwise_lt hVCup.pairwise_lt
          (rfl : (x :: y :: V_rest).head? = some x) hVLast
        have hyb : y ≤ b := hVBds.2.2.2 y (by simp)
        have hxb : x < b := lt_of_lt_of_le hxy hyb
        rcases lt_trichotomy x a with hxa | rfl | hax
        · exfalso
          have hab : a < b := (List.pairwise_cons.mp hAbCup.pairwise_lt).1 b (by simp)
          rcases cfg.cupTriple_or_capTriple hxa hab with hCupXAB | hCapXAB
          · -- Prepend `x` to `a :: b :: tail` -> 7-cup!
            cases tail with
            | nil => simp at hAbLen
            | cons t3 rest3 =>
              have hSeven : IsCupChain cfg (x :: a :: b :: t3 :: rest3) :=
                IsCupChain.cons x a b (t3 :: rest3) hCupXAB hAbCup
              exact hNoHept (hasConvexNGon_of_isCupChain hSeven (by simp at hAbLen ⊢; omega))
          · -- Common-endpoint 6-cup `x :: y :: V_rest` and 3-cap `[x, a, b]` -> heptagon (`6 + 3 - 2 = 7`)!
            let A3 : List (Fin M) := [x, a, b]
            have hCapA3 : IsCapChain cfg A3 :=
              IsCapChain.cons x a b [] hCapXAB (IsCapChain.pair a b hab)
            have hABds := list_head_last_bounds_of_pairwise_lt hCapA3.pairwise_lt
              (rfl : A3.head? = some x) (rfl : A3.getLast? = some b)
            have hMain := common_endpoints_cup_cap_disjoint_and_convex hxb hVCup hCapA3
              hVBds.1 hVBds.2.1 hABds.1 hABds.2.1
              hVBds.2.2.1 hVBds.2.2.2 hABds.2.2.1 hABds.2.2.2
            apply hNoHept
            refine ⟨(((x :: y :: V_rest).toFinset ∪ A3.toFinset).image cfg.pts), ?_, ?_, hMain.2.2⟩
            · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
              exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ i)
            · have hc := hMain.2.1; have hAL : A3.length = 3 := rfl; omega
        · rfl
        · exfalso
          -- `a < x < y` and `a` is a right root -> `CupTriple a x y`, so `a :: x :: y :: V_rest` is a 7-cup!
          have hSeven : IsCupChain cfg (a :: x :: y :: V_rest) :=
            IsCupChain.cons a x y V_rest (haRoot x y hax hxy) hVCup
          exact hNoHept (hasConvexNGon_of_isCupChain hSeven (by simp at hVLen ⊢; omega))
  -- Collect `E`: all endpoints of 6-cups in `cfg`!
  let E : Finset (Fin M) := Finset.univ.filter (fun s =>
    ∃ U : List (Fin M), IsCupChain cfg U ∧ U.length = 6 ∧ U.getLast? = some s)
  have hERoot : ∀ s ∈ E, IsRightRoot s := by
    intro s hsE
    rcases (Finset.mem_filter.mp hsE).2 with ⟨U, hUCup, hULen, hULast⟩
    exact hEndpointRightRoot U s hUCup hULen hULast
  let EL : List (Fin M) := E.sort (· ≤ ·)
  have hELPw : EL.Pairwise (· < ·) := finset_sort_pairwise_lt E
  have hELCup : IsCupChain cfg EL := by
    refine isCupChain_of_pairwise_all_triples EL hELPw ?_
    intro a ha b _ c _ hab hbc
    have haE : a ∈ E := (E.mem_sort (· ≤ ·)).mp ha
    exact hERoot a haE b c hab hbc
  have hECardLe6 : E.card ≤ 6 := by
    by_contra hGt6
    have hGe7 : 7 ≤ EL.length := by rw [Finset.length_sort]; omega
    have hTakeCup : IsCupChain cfg (EL.take 7) := hELCup.sublist (List.take_sublist 7 EL)
    have hTakeLen : (EL.take 7).length = 7 := List.length_take_of_le hGe7
    exact hNoHept (hasConvexNGon_of_isCupChain hTakeCup hTakeLen)
  -- Choose a deletion set `Del` of cardinality `≤ 5` hitting every 6-cup in `cfg`!
  have hExistsDel : ∃ Del : Finset (Fin M), Del.card ≤ 5 ∧
      ∀ V : List (Fin M), IsCupChain cfg V → V.length = 6 → ∃ d ∈ Del, d ∈ V := by
    by_cases hLe5 : E.card ≤ 5
    · refine ⟨E, hLe5, ?_⟩
      intro V hVCup hVLen
      have hVNe : V ≠ [] := List.ne_nil_of_length_pos (by omega)
      let s := V.getLast hVNe
      have hsE : s ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ s, V, hVCup, hVLen, List.getLast?_eq_getLast_of_ne_nil hVNe⟩
      exact ⟨s, hsE, List.getLast_mem hVNe⟩
    · have hECard6 : E.card = 6 := by omega
      have hELLen6 : EL.length = 6 := by rw [Finset.length_sort, hECard6]
      cases hEqEL : EL with
      | nil => rw [hEqEL] at hELLen6; simp at hELLen6
      | cons e1 tail1 =>
        cases tail1 with
        | nil => rw [hEqEL] at hELLen6; simp at hELLen6
        | cons e2 tail2 =>
          rw [hEqEL] at hELCup hELLen6
          have he2E : e2 ∈ E := (E.mem_sort (· ≤ ·)).mp (by change e2 ∈ EL; rw [hEqEL]; simp)
          have he1E : e1 ∈ E := (E.mem_sort (· ≤ ·)).mp (by change e1 ∈ EL; rw [hEqEL]; simp)
          have he1Ne2 : e1 ≠ e2 :=
            ne_of_lt ((List.pairwise_cons.mp hELCup.pairwise_lt).1 e2 (by simp))
          refine ⟨E.erase e2, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem he2E]; omega
          · intro V hVCup hVLen
            have hVNe : V ≠ [] := List.ne_nil_of_length_pos (by omega)
            let s := V.getLast hVNe
            have hsLast : V.getLast? = some s := List.getLast?_eq_getLast_of_ne_nil hVNe
            have hsE : s ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ s, V, hVCup, hVLen, hsLast⟩
            by_cases hs2 : s = e2
            · subst hs2
              have hHead := hAnchor e1 s tail2 hELCup hELLen6 (hERoot e1 he1E) V hVCup hVLen hsLast
              have he1InV : e1 ∈ V := List.mem_of_head? hHead
              exact ⟨e1, Finset.mem_erase.mpr ⟨he1Ne2, he1E⟩, he1InV⟩
            · exact ⟨s, Finset.mem_erase.mpr ⟨hs2, hsE⟩, List.getLast_mem hVNe⟩
  rcases hExistsDel with ⟨Del, hDelCard, hDelHit⟩
  let Keep : Finset (Fin M) := Finset.univ \ Del
  have hKeepCard : B + 1 ≤ Keep.card := by
    have hSub : Del ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_sdiff_add_card_eq_card hSub
    rw [Finset.card_fin] at hc
    dsimp [Keep, M] at hc ⊢
    omega
  obtain ⟨K0, hK0Sub, hK0Card⟩ := Finset.exists_subset_card_eq hKeepCard
  let embK0 : Fin (B + 1) ↪o Fin M :=
    (Fin.castOrderIso hK0Card.symm).toOrderEmbedding.trans (K0.orderEmbOfFin rfl)
  have hEmbNotDel : ∀ i : Fin (B + 1), embK0 i ∉ Del := by
    intro i
    have hiK : embK0 i ∈ Keep :=
      hK0Sub (Finset.orderEmbOfFin_mem K0 rfl (i.cast hK0Card.symm))
    exact (Finset.mem_sdiff.mp hiK).2
  let cfgK0 : OrderedPlanarConfig (B + 1) :=
    { pts := fun i => (cfg.restrictFinset K0).pts (i.cast hK0Card.symm)
      xStrictMono := fun _ _ h => (cfg.restrictFinset K0).xStrictMono h
      genPos := fun _ _ _ h12 h23 => (cfg.restrictFinset K0).genPos _ _ _ h12 h23 }
  apply hB cfgK0
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hCap, hLen⟩
    have hLift : IsCapChain cfg (l.map embK0) := by
      clear hLen
      induction hCap with
      | nil => exact IsCapChain.nil
      | single _ => exact IsCapChain.single _
      | pair _ _ hab => exact IsCapChain.pair _ _ (embK0.strictMono hab)
      | cons _ _ _ _ hTurn _ ih =>
        exact IsCapChain.cons _ _ _ _
          ⟨embK0.strictMono hTurn.1, embK0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
    exact hNoFiveCap ⟨l.map embK0, hLift, by simp [hLen]⟩
  · rintro ⟨l, hCup, hLen⟩
    have hLift : IsCupChain cfg (l.map embK0) := by
      clear hLen
      induction hCup with
      | nil => exact IsCupChain.nil
      | single _ => exact IsCupChain.single _
      | pair _ _ hab => exact IsCupChain.pair _ _ (embK0.strictMono hab)
      | cons _ _ _ _ hTurn _ ih =>
        exact IsCupChain.cons _ _ _ _
          ⟨embK0.strictMono hTurn.1, embK0.strictMono hTurn.2.1, hTurn.2.2⟩ ih
    obtain ⟨d, hdDel, hdMem⟩ := hDelHit (l.map embK0) hLift (by simp [hLen])
    rcases List.mem_map.mp hdMem with ⟨i, _, rfl⟩
    exact hEmbNotDel i hdDel
  · rintro ⟨T, hTSub, hTCard, hTConv⟩
    apply hNoHept
    refine ⟨T, ?_, hTCard, hTConv⟩
    intro p hp
    rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg.pts (Finset.mem_univ (embK0 i))

end TruthMines.PlanarHappyEndingProblem
