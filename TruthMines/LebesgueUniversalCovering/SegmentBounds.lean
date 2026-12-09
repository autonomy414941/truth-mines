import TruthMines.LebesgueUniversalCovering.SlantedOctagon

/-!
# Witnessed Segment Contractions and Farkas Polar-Cone Support Bounds

This module formalizes the integer-grid (`S = 10^10`) soundness layer for branch-and-bound
certificates over five contact-segment parameters `σ : Fin 5 → ℝ` (`σ j ∈ [0, S]`):
1. Pairwise diameter-`≤ 1` and half-plane linear contraction steps on `[lo_j, hi_j]` boxes.
2. Witnessed unit-disk support planes and 2-ray Farkas polar-cone upper bounds on `supportFun K`.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-- Fixed integer grid scale `S = 10^10`. -/
def gridS : ℤ := 10000000000

lemma gridS_pos : (0 : ℤ) < gridS := by decide
lemma gridS_real_pos : (0 : ℝ) < (gridS : ℝ) := by exact_mod_cast gridS_pos

/-- Floor division `⌊a / b⌋` matching Python's `a // b` for both `b > 0` and `b < 0`,
and ceiling division `⌈a / b⌉` for `b > 0`. -/
def floorDiv (a b : ℤ) : ℤ := if 0 ≤ b then a / b else (-a) / (-b)
def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

lemma mul_floorDiv_le {a b : ℤ} (hb : 0 < b) : b * floorDiv a b ≤ a := by
  unfold floorDiv
  simp [hb.le]
  have h1 := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  linarith

lemma le_mul_floorDiv_add {a b : ℤ} (hb : 0 < b) : a - b ≤ b * floorDiv a b := by
  unfold floorDiv
  simp [hb.le]
  have h1 := Int.mul_ediv_add_emod a b
  have h2 : a % b < b := Int.emod_lt_of_pos a hb
  linarith

lemma le_mul_floorDiv_of_neg {a b : ℤ} (hb : b < 0) : a ≤ b * floorDiv a b := by
  unfold floorDiv
  simp only [not_le.mpr hb, ↓reduceIte]
  have hpos : 0 < -b := by omega
  have h1 := Int.mul_ediv_add_emod (-a) (-b)
  have h2 : 0 ≤ (-a) % (-b) := Int.emod_nonneg (-a) (ne_of_gt hpos)
  linarith

lemma le_mul_ceilDiv {a b : ℤ} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h1 := Int.mul_ediv_add_emod (-a) b
  have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
  linarith

/-! ## Scaled Integer Half-Planes and Contact-Segment Semantics -/

/-- Semantics of a scaled integer half-plane `((ux, uy), h)`:
every point `p ∈ K` satisfies `ux * (S * p_0) + uy * (S * p_1) ≤ h`. -/
def ValidIntPlane (K : Set Plane) (ux uy h : ℤ) : Prop :=
  ∀ p ∈ K, (ux : ℝ) * ((gridS : ℝ) * p 0) + (uy : ℝ) * ((gridS : ℝ) * p 1) ≤ (h : ℝ)

lemma validIntPlane_iff_supportFun {K : Set Plane} (hne : K.Nonempty) (hcomp : IsCompact K)
    (ux uy h : ℤ) :
    ValidIntPlane K ux uy h ↔
      (gridS : ℝ) * supportFun K (mkPt (ux : ℝ) (uy : ℝ)) ≤ (h : ℝ) := by
  have hS := gridS_real_pos
  constructor
  · intro hv
    rw [← le_div_iff₀' hS, supportFun_le_iff hne hcomp]
    intro p hp
    rw [inner_eq_coords]; simp only [mkPt_zero, mkPt_one]
    have hpv := hv p hp
    rw [le_div_iff₀' hS]
    linarith
  · intro hsup p hp
    have hle := le_supportFun hcomp hp (mkPt (ux : ℝ) (uy : ℝ))
    rw [inner_eq_coords] at hle; simp only [mkPt_zero, mkPt_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hS.le
    linarith

/-- Dichotomy for support bisection (`s`-split): for any constant-width-`1` body `K` and integer
direction `(ux, uy)` with `ux^2 + uy^2 ≤ N^2` (`0 ≤ N`), either `(ux, uy, M)` or
`(-ux, -uy, S * N - M)` holds on `K`. -/
theorem validIntPlane_dichotomy {K : Set Plane} (hK : IsConstantWidthOne K)
    (ux uy N M : ℤ) (hN0 : 0 ≤ N) (hNsq : ux * ux + uy * uy ≤ N * N) :
    ValidIntPlane K ux uy M ∨ ValidIntPlane K (-ux) (-uy) (gridS * N - M) := by
  by_cases h1 : ValidIntPlane K ux uy M
  · exact Or.inl h1
  · right
    rw [validIntPlane_iff_supportFun hK.nonempty hK.isCompact] at h1 ⊢
    push Not at h1
    set u : Plane := mkPt (ux : ℝ) (uy : ℝ)
    have hnu : mkPt ((-ux : ℤ) : ℝ) ((-uy : ℤ) : ℝ) = -u := by
      apply mkPt_ext <;> dsimp [u] <;> push_cast <;> ring
    rw [hnu]
    have hu_le : ‖u‖ ≤ (N : ℝ) := by
      have hNR : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
      rw [← sq_le_sq₀ (norm_nonneg u) hNR, norm_sq_eq_coords]
      dsimp [u, mkPt]
      have hcast : (ux : ℝ) ^ 2 + (uy : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have : ((ux * ux + uy * uy : ℤ) : ℝ) ≤ ((N * N : ℤ) : ℝ) := by exact_mod_cast hNsq
        push_cast at this; linarith
      exact hcast
    by_cases hu0 : ‖u‖ = 0
    · have hu_eq : u = 0 := norm_eq_zero.mp hu0
      have hsup0 : supportFun K (0 : Plane) = 0 := by
        apply le_antisymm
        · rw [supportFun_le_iff hK.nonempty hK.isCompact]; intro p _; simp
        · rcases hK.nonempty with ⟨p, hp⟩
          have := le_supportFun hK.isCompact hp (0 : Plane); simpa using this
      rw [hu_eq, hsup0, mul_zero] at h1; rw [hu_eq, neg_zero, hsup0, mul_zero]
      have hSN : (0 : ℝ) ≤ (gridS : ℝ) * (N : ℝ) :=
        mul_nonneg gridS_real_pos.le (by exact_mod_cast hN0)
      push_cast; linarith
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      let uhat : Plane := (‖u‖⁻¹) • u
      have huhat_norm : ‖uhat‖ = 1 := by
        dsimp [uhat]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu0]
      have hu_smul : u = ‖u‖ • uhat := by
        dsimp [uhat]; rw [smul_smul, mul_inv_cancel₀ hu0, one_smul]
      have hnu_smul : -u = ‖u‖ • (-uhat) := by
        rw [smul_neg, ← hu_smul]
      have hsum : supportFun K u + supportFun K (-u) = ‖u‖ := by
        calc supportFun K u + supportFun K (-u)
          _ = supportFun K (‖u‖ • uhat) + supportFun K (‖u‖ • (-uhat)) := by
            rw [← hu_smul, ← hnu_smul]
          _ = ‖u‖ * (supportFun K uhat + supportFun K (-uhat)) := by
            rw [supportFun_smul hK.nonempty hK.isCompact hupos.le uhat,
                supportFun_smul hK.nonempty hK.isCompact hupos.le (-uhat), mul_add]
          _ = ‖u‖ := by rw [hK.width_one uhat huhat_norm, mul_one]
      have hSsum : (gridS : ℝ) * supportFun K u + (gridS : ℝ) * supportFun K (-u) ≤
          (gridS : ℝ) * (N : ℝ) := by
        rw [← mul_add, hsum]
        exact mul_le_mul_of_nonneg_left hu_le gridS_real_pos.le
      push_cast; linarith

/-- Specification of one rounded contact segment `m` parameterized by variable `varId : Fin 5`. -/
structure SegSpec where
  varId : Fin 5
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  deriving DecidableEq, Repr

/-- Real witness semantics for 8 contact points `w : Fin 8 → Plane` of `K` controlled by scalar
parameters `σ : Fin 5 → ℝ`: each `w m ∈ K` lies within `2 / S` in each coordinate of the linear
segment `segs[m]` at `σ (segs[m].varId) / S`. -/
def ValidContactSystem (segs : Fin 8 → SegSpec) (K : Set Plane)
    (σ : Fin 5 → ℝ) (w : Fin 8 → Plane) : Prop :=
  (∀ m : Fin 8, w m ∈ K) ∧
  (∀ m : Fin 8,
    |(gridS : ℝ) * (w m 0) - ((segs m).x + (segs m).dx * (σ (segs m).varId / (gridS : ℝ)))| ≤ 2 ∧
    |(gridS : ℝ) * (w m 1) - ((segs m).y + (segs m).dy * (σ (segs m).varId / (gridS : ℝ)))| ≤ 2)

/-- Integer box `[(lo_j, hi_j)]` for the 5 scalar parameters `σ : Fin 5 → ℝ`. -/
abbrev Box5 : Type := Fin 5 → ℤ × ℤ

def InBox5 (σ : Fin 5 → ℝ) (b : Box5) : Prop :=
  ∀ j : Fin 5, ((b j).1 : ℝ) ≤ σ j ∧ σ j ≤ ((b j).2 : ℝ)

/-! ## Soundness of Witnessed Linear Contraction Steps -/

/-- A single witnessed linear inequality source on `σ`:
- `pairDiam m k ux uy N`: diameter `≤ 1` between contact `m` and contact `k` in direction `(ux, uy)`
  with `0 ≤ N` and `ux^2 + uy^2 ≤ N^2`.
- `basePlane idx m`: `idx`-th base plane applied to contact `m`.
- `activePlane idx m`: `idx`-th active branch plane applied to contact `m`. -/
inductive RuleWitness where
  | pairDiam (m k : Fin 8) (ux uy N : ℤ)
  | basePlane (idx : Nat) (m : Fin 8)
  | activePlane (idx : Nat) (m : Fin 8)
  deriving DecidableEq, Repr

/-- Derive `(i, j, e, f, c)` for `e * σ_i + f * σ_j ≤ c` from a `RuleWitness`, returning `none` if
any side condition fails. -/
def evalRuleWitness (segs : Fin 8 → SegSpec)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (rw : RuleWitness) : Option (Fin 5 × Fin 5 × ℤ × ℤ × ℤ) :=
  match rw with
  | .pairDiam m k ux uy N =>
    if (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) then
      let sm := segs m
      let sk := segs k
      let e := ux * sm.dx + uy * sm.dy
      let f := -ux * sk.dx - uy * sk.dy
      let c := (gridS * N - ux * (sm.x - sk.x) - uy * (sm.y - sk.y) +
                4 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sk.varId, e, f, c)
    else none
  | .basePlane idx m =>
    match basePlanes[idx]? with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs m
      let e := ux * sm.dx + uy * sm.dy
      let c := (h - sm.x * ux - sm.y * uy + 2 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sm.varId, e, 0, c)
  | .activePlane idx m =>
    match activePlanes[idx]? with
    | none => none
    | some (ux, uy, h) =>
      let sm := segs m
      let e := ux * sm.dx + uy * sm.dy
      let c := (h - sm.x * ux - sm.y * uy + 2 * (Int.natAbs ux + Int.natAbs uy)) * gridS
      some (sm.varId, sm.varId, e, 0, c)

-- abs_int_cast unused
private lemma _abs_int_cast (z : ℤ) : ((Int.natAbs z : ℤ) : ℝ) = |(z : ℝ)| := by
  rcases le_or_gt 0 z with hz | hz
  · have h1 : (Int.natAbs z : ℤ) = z := Int.natAbs_of_nonneg hz
    rw [h1, abs_of_nonneg (by exact_mod_cast hz)]
  · have h1 : (Int.natAbs z : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    rw [h1, Int.cast_neg, abs_of_neg (by exact_mod_cast hz)]

private lemma mul_err_le_abs (u : ℝ) (err : ℝ) (M : ℝ) (herr : |err| ≤ M) :
    -(|u| * M) ≤ u * err ∧ u * err ≤ |u| * M := by
  have h1 : |u * err| ≤ |u| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left herr (abs_nonneg u)
  exact abs_le.mp h1

lemma evalRuleWitness_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK_diam : IsDiameterAtMostOne K)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (rw : RuleWitness) {i j : Fin 5} {e f c : ℤ}
    (heval : evalRuleWitness segs basePlanes activePlanes rw = some (i, j, e, f, c)) :
    (e : ℝ) * σ i + (f : ℝ) * σ j ≤ (c : ℝ) := by
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  have hSne : (gridS : ℝ) ≠ 0 := ne_of_gt hS
  cases rw with
  | pairDiam m k ux uy N =>
    dsimp only [evalRuleWitness] at heval
    split_ifs at heval with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hN0, hNsq⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hwm := hsys.1 m; have hwk := hsys.1 k
    have hdist : ‖w m - w k‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hK_diam (w m) hwm (w k) hwk
    let uvec : Plane := mkPt (ux : ℝ) (uy : ℝ)
    have hu_le : ‖uvec‖ ≤ (N : ℝ) := by
      have hNR : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
      rw [← sq_le_sq₀ (norm_nonneg uvec) hNR, norm_sq_eq_coords]
      change (ux : ℝ) ^ 2 + (uy : ℝ) ^ 2 ≤ (N : ℝ) ^ 2
      have : ((ux * ux + uy * uy : ℤ) : ℝ) ≤ ((N * N : ℤ) : ℝ) := by exact_mod_cast hNsq
      push_cast at this; linarith
    have hinner : (ux : ℝ) * (w m 0 - w k 0) + (uy : ℝ) * (w m 1 - w k 1) ≤ (N : ℝ) := by
      have h1 : ⟪w m - w k, uvec⟫ ≤ ‖w m - w k‖ * ‖uvec‖ := real_inner_le_norm _ _
      rw [inner_eq_coords] at h1
      change ((w m 0 - w k 0) * (ux : ℝ) + (w m 1 - w k 1) * (uy : ℝ)) ≤ ‖w m - w k‖ * ‖uvec‖ at h1
      have h2 : ‖w m - w k‖ * ‖uvec‖ ≤ 1 * (N : ℝ) :=
        mul_le_mul hdist hu_le (norm_nonneg _) zero_le_one
      linarith
    rcases hsys.2 m with ⟨hm0, hm1⟩
    rcases hsys.2 k with ⟨hk0, hk1⟩
    set em0 := (gridS : ℝ) * w m 0 - ((segs m).x + (segs m).dx * (σ (segs m).varId / (gridS : ℝ)))
    set em1 := (gridS : ℝ) * w m 1 - ((segs m).y + (segs m).dy * (σ (segs m).varId / (gridS : ℝ)))
    set ek0 := (gridS : ℝ) * w k 0 - ((segs k).x + (segs k).dx * (σ (segs k).varId / (gridS : ℝ)))
    set ek1 := (gridS : ℝ) * w k 1 - ((segs k).y + (segs k).dy * (σ (segs k).varId / (gridS : ℝ)))
    have hbm0 := (mul_err_le_abs (ux : ℝ) em0 2 hm0).1
    have hbm1 := (mul_err_le_abs (uy : ℝ) em1 2 hm1).1
    have hbk0 := (mul_err_le_abs (ux : ℝ) ek0 2 hk0).2
    have hbk1 := (mul_err_le_abs (uy : ℝ) ek1 2 hk1).2
    have hSinner : (ux : ℝ) * ((gridS : ℝ) * w m 0 - (gridS : ℝ) * w k 0) +
        (uy : ℝ) * ((gridS : ℝ) * w m 1 - (gridS : ℝ) * w k 1) ≤ (gridS : ℝ) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinner hS.le
      linarith
    have hmid : ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ)) +
        (-(ux : ℝ) * (segs k).dx - (uy : ℝ) * (segs k).dy) * (σ (segs k).varId / (gridS : ℝ)) ≤
        (gridS : ℝ) * (N : ℝ) - (ux : ℝ) * ((segs m).x - (segs k).x) -
        (uy : ℝ) * ((segs m).y - (segs k).y) + 4 * (|(ux : ℝ)| + |(uy : ℝ)|) := by
      linarith
    have hmulS := mul_le_mul_of_nonneg_left hmid hS.le
    push_cast
    have hlhs : (gridS : ℝ) *
        (((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ)) +
         (-(ux : ℝ) * (segs k).dx - (uy : ℝ) * (segs k).dy) * (σ (segs k).varId / (gridS : ℝ))) =
        ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * σ (segs m).varId +
        (-(ux : ℝ) * (segs k).dx - (uy : ℝ) * (segs k).dy) * σ (segs k).varId := by
      field_simp [hSne]
    linarith
  | basePlane idx m =>
    unfold evalRuleWitness at heval
    cases hget : basePlanes[idx]? with
    | none => simp [hget] at heval
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hmem : (ux, uy, h) ∈ basePlanes.toList := by
        rcases Array.getElem?_eq_some_iff.mp hget with ⟨hlt, heq⟩
        rw [← heq]; exact Array.getElem_mem_toList hlt
      have hv := hbase (ux, uy, h) hmem (w m) (hsys.1 m)
      rcases hsys.2 m with ⟨hm0, hm1⟩
      set em0 := (gridS : ℝ) * w m 0 - ((segs m).x + (segs m).dx * (σ (segs m).varId / (gridS : ℝ)))
      set em1 := (gridS : ℝ) * w m 1 - ((segs m).y + (segs m).dy * (σ (segs m).varId / (gridS : ℝ)))
      have hbm0 := (mul_err_le_abs (ux : ℝ) em0 2 hm0).1
      have hbm1 := (mul_err_le_abs (uy : ℝ) em1 2 hm1).1
      have hmid : ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ)) ≤
          (h : ℝ) - (segs m).x * (ux : ℝ) - (segs m).y * (uy : ℝ) +
          2 * (|(ux : ℝ)| + |(uy : ℝ)|) := by linarith
      have hmulS := mul_le_mul_of_nonneg_left hmid hS.le
      push_cast
      have hlhs : (gridS : ℝ) *
          (((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ))) =
          ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * σ (segs m).varId := by
        field_simp [hSne]
      linarith
  | activePlane idx m =>
    unfold evalRuleWitness at heval
    cases hget : activePlanes[idx]? with
    | none => simp [hget] at heval
    | some pl =>
      rcases pl with ⟨ux, uy, h⟩
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hmem : (ux, uy, h) ∈ activePlanes.toList := by
        rcases Array.getElem?_eq_some_iff.mp hget with ⟨hlt, heq⟩
        rw [← heq]; exact Array.getElem_mem_toList hlt
      have hv := hact (ux, uy, h) hmem (w m) (hsys.1 m)
      rcases hsys.2 m with ⟨hm0, hm1⟩
      set em0 := (gridS : ℝ) * w m 0 - ((segs m).x + (segs m).dx * (σ (segs m).varId / (gridS : ℝ)))
      set em1 := (gridS : ℝ) * w m 1 - ((segs m).y + (segs m).dy * (σ (segs m).varId / (gridS : ℝ)))
      have hbm0 := (mul_err_le_abs (ux : ℝ) em0 2 hm0).1
      have hbm1 := (mul_err_le_abs (uy : ℝ) em1 2 hm1).1
      have hmid : ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ)) ≤
          (h : ℝ) - (segs m).x * (ux : ℝ) - (segs m).y * (uy : ℝ) +
          2 * (|(ux : ℝ)| + |(uy : ℝ)|) := by linarith
      have hmulS := mul_le_mul_of_nonneg_left hmid hS.le
      push_cast
      have hlhs : (gridS : ℝ) *
          (((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * (σ (segs m).varId / (gridS : ℝ))) =
          ((ux : ℝ) * (segs m).dx + (uy : ℝ) * (segs m).dy) * σ (segs m).varId := by
        field_simp [hSne]
      linarith

/-- Apply one contraction rule `(i, j, e, f, c)` to box `b : Box5`, returning `some b'` or `none`
when the box is proved empty (`lo > hi`). -/
def applyOneRule (b : Box5) (r : Fin 5 × Fin 5 × ℤ × ℤ × ℤ) : Option Box5 :=
  let (i, j, e, f, c) := r
  let A := c - f * (if 0 ≤ f then (b j).1 else (b j).2)
  let b1 : Option Box5 :=
    if 0 < e then
      let nhi := min (b i).2 (ceilDiv A e)
      if (b i).1 > nhi then none else some (Function.update b i ((b i).1, nhi))
    else if e < 0 then
      let nlo := max (b i).1 (floorDiv A e)
      if nlo > (b i).2 then none else some (Function.update b i (nlo, (b i).2))
    else
      if A < 0 then none else some b
  match b1 with
  | none => none
  | some b' =>
    let B := c - e * (if 0 ≤ e then (b' i).1 else (b' i).2)
    if 0 < f then
      let nhi := min (b' j).2 (ceilDiv B f)
      if (b' j).1 > nhi then none else some (Function.update b' j ((b' j).1, nhi))
    else if f < 0 then
      let nlo := max (b' j).1 (floorDiv B f)
      if nlo > (b' j).2 then none else some (Function.update b' j (nlo, (b' j).2))
    else
      if B < 0 then none else some b'

private lemma half_step_sound {σ : Fin 5 → ℝ} {b : Box5} (hb : InBox5 σ b)
    (i : Fin 5) (e A : ℤ) (hineq : (e : ℝ) * σ i ≤ (A : ℝ)) :
    ∃ b' : Box5,
      (if 0 < e then
        let nhi := min (b i).2 (ceilDiv A e)
        if (b i).1 > nhi then none else some (Function.update b i ((b i).1, nhi))
      else if e < 0 then
        let nlo := max (b i).1 (floorDiv A e)
        if nlo > (b i).2 then none else some (Function.update b i (nlo, (b i).2))
      else
        if A < 0 then none else some b) = some b' ∧ InBox5 σ b' := by
  by_cases hepos : 0 < e
  · simp only [hepos, ↓reduceIte]
    have hceil : A ≤ e * ceilDiv A e := le_mul_ceilDiv hepos
    have hceilR : (A : ℝ) ≤ (e : ℝ) * (ceilDiv A e : ℝ) := by exact_mod_cast hceil
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos
    have hσ_le : σ i ≤ (ceilDiv A e : ℝ) := by nlinarith
    have hmin : σ i ≤ ((min (b i).2 (ceilDiv A e) : ℤ) : ℝ) := by
      rw [Int.cast_min]; exact le_min (hb i).2 hσ_le
    have hnotgt : ¬ ((b i).1 > min (b i).2 (ceilDiv A e)) := by
      intro hgt
      have hltR : ((min (b i).2 (ceilDiv A e) : ℤ) : ℝ) < ((b i).1 : ℝ) := by exact_mod_cast hgt
      linarith [(hb i).1]
    simp only [hnotgt, ↓reduceIte]
    refine ⟨_, rfl, fun k => ?_⟩
    by_cases hki : k = i
    · subst hki; rw [Function.update_self]; exact ⟨(hb k).1, hmin⟩
    · rw [Function.update_of_ne hki]; exact hb k
  · simp only [hepos, ↓reduceIte]
    by_cases heneg : e < 0
    · simp only [heneg, ↓reduceIte]
      have hfl : A ≤ e * floorDiv A e := le_mul_floorDiv_of_neg heneg
      have hflR : (A : ℝ) ≤ (e : ℝ) * (floorDiv A e : ℝ) := by exact_mod_cast hfl
      have heR : (e : ℝ) < 0 := by exact_mod_cast heneg
      have hσ_ge : (floorDiv A e : ℝ) ≤ σ i := by nlinarith
      have hmax : ((max (b i).1 (floorDiv A e) : ℤ) : ℝ) ≤ σ i := by
        rw [Int.cast_max]; exact max_le (hb i).1 hσ_ge
      have hnotgt : ¬ (max (b i).1 (floorDiv A e) > (b i).2) := by
        intro hgt
        have hltR : ((b i).2 : ℝ) < ((max (b i).1 (floorDiv A e) : ℤ) : ℝ) := by exact_mod_cast hgt
        linarith [(hb i).2]
      simp only [hnotgt, ↓reduceIte]
      refine ⟨_, rfl, fun k => ?_⟩
      by_cases hki : k = i
      · subst hki; rw [Function.update_self]; exact ⟨hmax, (hb k).2⟩
      · rw [Function.update_of_ne hki]; exact hb k
    · simp only [heneg, ↓reduceIte]
      have he0 : e = 0 := by omega
      have hnotA : ¬ (A < 0) := by
        intro hlt
        rw [he0] at hineq; simp at hineq
        have : (A : ℝ) < 0 := by exact_mod_cast hlt
        linarith
      simp only [hnotA, ↓reduceIte]
      exact ⟨b, rfl, hb⟩

lemma applyOneRule_sound {σ : Fin 5 → ℝ} {b : Box5} (hb : InBox5 σ b)
    (i j : Fin 5) (e f c : ℤ) (hineq : (e : ℝ) * σ i + (f : ℝ) * σ j ≤ (c : ℝ)) :
    ∃ b' : Box5, applyOneRule b (i, j, e, f, c) = some b' ∧ InBox5 σ b' := by
  unfold applyOneRule; dsimp only
  set A := c - f * (if 0 ≤ f then (b j).1 else (b j).2)
  have hA : (e : ℝ) * σ i ≤ (A : ℝ) := by
    have hbj := hb j; dsimp [A]; push_cast
    split_ifs with hf
    · have hfR : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      linarith [mul_le_mul_of_nonneg_left hbj.1 hfR]
    · push Not at hf
      have hfR : (f : ℝ) ≤ 0 := by exact_mod_cast hf.le
      linarith [mul_le_mul_of_nonpos_left hbj.2 hfR]
  rcases half_step_sound hb i e A hA with ⟨b1, hstep1, hb1⟩
  rw [hstep1]; dsimp only
  set B := c - e * (if 0 ≤ e then (b1 i).1 else (b1 i).2)
  have hB : (f : ℝ) * σ j ≤ (B : ℝ) := by
    have hbi := hb1 i; dsimp [B]; push_cast
    split_ifs with he
    · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      linarith [mul_le_mul_of_nonneg_left hbi.1 heR]
    · push Not at he
      have heR : (e : ℝ) ≤ 0 := by exact_mod_cast he.le
      linarith [mul_le_mul_of_nonpos_left hbi.2 heR]
  rcases half_step_sound hb1 j f B hB with ⟨b2, hstep2, hb2⟩
  exact ⟨b2, hstep2, hb2⟩

/-- Contract box `b` along a list of witnessed rules; an invalid rule witness acts as a no-op so
returning `none` rigorously certifies infeasibility. -/
def contractWithSteps (segs : Fin 8 → SegSpec)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (b : Box5) (steps : List RuleWitness) : Option Box5 :=
  match steps with
  | [] => some b
  | rw :: rest =>
    match evalRuleWitness segs basePlanes activePlanes rw with
    | none => contractWithSteps segs basePlanes activePlanes b rest
    | some r =>
      match applyOneRule b r with
      | none => none
      | some b' => contractWithSteps segs basePlanes activePlanes b' rest

theorem contractWithSteps_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK_diam : IsDiameterAtMostOne K)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (b : Box5) (hb : InBox5 σ b) (steps : List RuleWitness) :
    ∃ b' : Box5, contractWithSteps segs basePlanes activePlanes b steps = some b' ∧ InBox5 σ b' := by
  induction steps generalizing b with
  | nil => exact ⟨b, rfl, hb⟩
  | cons rw rest ih =>
    unfold contractWithSteps
    cases hev : evalRuleWitness segs basePlanes activePlanes rw with
    | none => exact ih b hb
    | some r =>
      rcases r with ⟨i, j, e, f, c⟩
      have hineq := evalRuleWitness_sound hK_diam hsys hbase hact rw hev
      rcases applyOneRule_sound hb i j e f c hineq with ⟨b1, happ, hb1⟩
      dsimp only; rw [happ]; exact ih b1 hb1

/-! ## Witnessed Unit-Disk Support Planes and Farkas 2-Ray Polar Cones -/

/-- Upper bound on `ux * (S * w_m 0) + uy * (S * w_m 1)` over parameter interval `[lo, hi]`. -/
def projSeg (sm : SegSpec) (iv : ℤ × ℤ) (ux uy : ℤ) : ℤ :=
  let p0 := sm.x + floorDiv (sm.dx * iv.1) gridS
  let p1 := sm.y + floorDiv (sm.dy * iv.1) gridS
  let q0 := sm.x + floorDiv (sm.dx * iv.2) gridS
  let q1 := sm.y + floorDiv (sm.dy * iv.2) gridS
  max (p0 * ux + p1 * uy) (q0 * ux + q1 * uy) + 3 * (Int.natAbs ux + Int.natAbs uy)

lemma projSeg_sound {segs : Fin 8 → SegSpec} {K : Set Plane}
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b) (m : Fin 8) (ux uy : ℤ) :
    (ux : ℝ) * ((gridS : ℝ) * w m 0) + (uy : ℝ) * ((gridS : ℝ) * w m 1) ≤
      (projSeg (segs m) (b (segs m).varId) ux uy : ℝ) := by
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  set sm := segs m
  set iv := b sm.varId
  rcases hb sm.varId with ⟨hlo, hhi⟩
  -- Express `σ (sm.varId)` as `(1 - t) * iv.1 + t * iv.2` with `t ∈ [0, 1]`.
  have hex_t : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ σ sm.varId = (1 - t) * (iv.1 : ℝ) + t * (iv.2 : ℝ) := by
    by_cases heq : (iv.1 : ℝ) = (iv.2 : ℝ)
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩; simp; linarith
    · have hlt : (iv.1 : ℝ) < (iv.2 : ℝ) := lt_of_le_of_ne (le_trans hlo hhi) heq
      let t := (σ sm.varId - (iv.1 : ℝ)) / ((iv.2 : ℝ) - (iv.1 : ℝ))
      have hne : (iv.2 : ℝ) - (iv.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      refine ⟨t, div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      dsimp [t]; field_simp [hne]; ring
  rcases hex_t with ⟨t, ht0, ht1, hσ_eq⟩
  set p0 : ℤ := sm.x + floorDiv (sm.dx * iv.1) gridS
  set p1 : ℤ := sm.y + floorDiv (sm.dy * iv.1) gridS
  set q0 : ℤ := sm.x + floorDiv (sm.dx * iv.2) gridS
  set q1 : ℤ := sm.y + floorDiv (sm.dy * iv.2) gridS
  -- Floor-division error at endpoints is at most `1`.
  have hfl_err : ∀ (base d val : ℤ),
      |((base : ℝ) + (d : ℝ) * ((val : ℝ) / (gridS : ℝ))) - ((base + floorDiv (d * val) gridS : ℤ) : ℝ)| ≤ 1 := by
    intro base d val
    have h1 : gridS * floorDiv (d * val) gridS ≤ d * val := mul_floorDiv_le gridS_pos
    have h2 : d * val - gridS ≤ gridS * floorDiv (d * val) gridS := le_mul_floorDiv_add gridS_pos
    have h1R : (gridS : ℝ) * (floorDiv (d * val) gridS : ℝ) ≤ (d : ℝ) * (val : ℝ) := by exact_mod_cast h1
    have h2R : (d : ℝ) * (val : ℝ) - (gridS : ℝ) ≤ (gridS : ℝ) * (floorDiv (d * val) gridS : ℝ) := by exact_mod_cast h2
    push_cast
    rw [abs_le]
    have hdiv1 : (floorDiv (d * val) gridS : ℝ) ≤ (d : ℝ) * ((val : ℝ) / (gridS : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀' hS]; exact h1R
    have hdiv2 : (d : ℝ) * ((val : ℝ) / (gridS : ℝ)) - 1 ≤ (floorDiv (d * val) gridS : ℝ) := by
      rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀' hS]; linarith
    constructor <;> linarith
  have hep0 := hfl_err sm.x sm.dx iv.1
  have hep1 := hfl_err sm.y sm.dy iv.1
  have heq0 := hfl_err sm.x sm.dx iv.2
  have heq1 := hfl_err sm.y sm.dy iv.2
  rcases hsys.2 m with ⟨hw0, hw1⟩
  have hcx : |(gridS : ℝ) * w m 0 - ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ))| ≤ 3 := by
    have hlin : (sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ)) =
        (1 - t) * ((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) +
        t * ((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) := by
      rw [hσ_eq]; ring
    have hd1 : |(sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ)) -
        ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ))| ≤ 1 := by
      rw [hlin]
      have hsub : (1 - t) * ((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) +
          t * ((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) -
          ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ)) =
          (1 - t) * (((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p0 : ℝ)) +
          t * (((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q0 : ℝ)) := by ring
      rw [hsub]
      calc |(1 - t) * _ + t * _|
        _ ≤ |(1 - t) * (((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p0 : ℝ))| +
            |t * (((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q0 : ℝ))| := abs_add_le _ _
        _ = (1 - t) * |((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p0 : ℝ)| +
            t * |((sm.x : ℝ) + (sm.dx : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q0 : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (by simpa [p0] using hep0) (by linarith))
          (mul_le_mul_of_nonneg_left (by simpa [q0] using heq0) ht0)
        _ = 1 := by ring
    calc |(gridS : ℝ) * w m 0 - ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ))|
      _ ≤ |(gridS : ℝ) * w m 0 - ((sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ)))| +
          |((sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ))) - ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ))| := by
        simpa using abs_add_le
          ((gridS : ℝ) * w m 0 - ((sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ))))
          (((sm.x : ℝ) + (sm.dx : ℝ) * (σ sm.varId / (gridS : ℝ))) - ((1 - t) * (p0 : ℝ) + t * (q0 : ℝ)))
      _ ≤ 2 + 1 := add_le_add hw0 hd1
      _ = 3 := by norm_num
  have hcy : |(gridS : ℝ) * w m 1 - ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ))| ≤ 3 := by
    have hlin : (sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ)) =
        (1 - t) * ((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) +
        t * ((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) := by
      rw [hσ_eq]; ring
    have hd1 : |(sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ)) -
        ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ))| ≤ 1 := by
      rw [hlin]
      have hsub : (1 - t) * ((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) +
          t * ((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) -
          ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ)) =
          (1 - t) * (((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p1 : ℝ)) +
          t * (((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q1 : ℝ)) := by ring
      rw [hsub]
      calc |(1 - t) * _ + t * _|
        _ ≤ |(1 - t) * (((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p1 : ℝ))| +
            |t * (((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q1 : ℝ))| := abs_add_le _ _
        _ = (1 - t) * |((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.1 : ℝ) / (gridS : ℝ))) - (p1 : ℝ)| +
            t * |((sm.y : ℝ) + (sm.dy : ℝ) * ((iv.2 : ℝ) / (gridS : ℝ))) - (q1 : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (by simpa [p1] using hep1) (by linarith))
          (mul_le_mul_of_nonneg_left (by simpa [q1] using heq1) ht0)
        _ = 1 := by ring
    calc |(gridS : ℝ) * w m 1 - ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ))|
      _ ≤ |(gridS : ℝ) * w m 1 - ((sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ)))| +
          |((sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ))) - ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ))| := by
        simpa using abs_add_le
          ((gridS : ℝ) * w m 1 - ((sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ))))
          (((sm.y : ℝ) + (sm.dy : ℝ) * (σ sm.varId / (gridS : ℝ))) - ((1 - t) * (p1 : ℝ) + t * (q1 : ℝ)))
      _ ≤ 2 + 1 := add_le_add hw1 hd1
      _ = 3 := by norm_num
  have hbx := (mul_err_le_abs (ux : ℝ) _ 3 hcx).2
  have hby := (mul_err_le_abs (uy : ℝ) _ 3 hcy).2
  set M_int : ℤ := max (p0 * ux + p1 * uy) (q0 * ux + q1 * uy)
  have hpM : (p0 : ℝ) * (ux : ℝ) + (p1 : ℝ) * (uy : ℝ) ≤ (M_int : ℝ) := by
    have h1 : ((p0 * ux + p1 * uy : ℤ) : ℝ) ≤ (M_int : ℝ) := by exact_mod_cast le_max_left _ _
    push_cast at h1; exact h1
  have hqM : (q0 : ℝ) * (ux : ℝ) + (q1 : ℝ) * (uy : ℝ) ≤ (M_int : ℝ) := by
    have h1 : ((q0 * ux + q1 * uy : ℤ) : ℝ) ≤ (M_int : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at h1; exact h1
  have hconv : (1 - t) * ((p0 : ℝ) * (ux : ℝ) + (p1 : ℝ) * (uy : ℝ)) +
      t * ((q0 : ℝ) * (ux : ℝ) + (q1 : ℝ) * (uy : ℝ)) ≤ (M_int : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hpM (by linarith : 0 ≤ 1 - t)
    have h2 := mul_le_mul_of_nonneg_left hqM ht0
    linarith
  have hfinal : (ux : ℝ) * ((gridS : ℝ) * w m 0) + (uy : ℝ) * ((gridS : ℝ) * w m 1) ≤
      (M_int : ℝ) + 3 * (|(ux : ℝ)| + |(uy : ℝ)|) := by linarith
  have hcast_goal : (projSeg (segs m) (b (segs m).varId) ux uy : ℝ) =
      (M_int : ℝ) + 3 * (|(ux : ℝ)| + |(uy : ℝ)|) := by
    dsimp [projSeg, M_int, p0, p1, q0, q1, sm, iv]; push_cast; ring
  rw [hcast_goal]; exact hfinal

/-- Witnessed source for a valid scaled integer half-plane on `K`. -/
inductive PlaneSource where
  | disk (m : Fin 8) (ux uy N : ℤ)
  | base (idx : Nat)
  | active (idx : Nat)
  deriving DecidableEq, Repr

def evalPlaneSource (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (src : PlaneSource) : Option (ℤ × ℤ × ℤ) :=
  match src with
  | .disk m ux uy N =>
    if (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) then
      some (ux, uy, N * gridS + projSeg (segs m) (b (segs m).varId) ux uy)
    else none
  | .base idx => basePlanes[idx]?
  | .active idx => activePlanes[idx]?

lemma evalPlaneSource_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK_diam : IsDiameterAtMostOne K)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (src : PlaneSource) {ux uy h : ℤ}
    (hev : evalPlaneSource segs b basePlanes activePlanes src = some (ux, uy, h)) :
    ValidIntPlane K ux uy h := by
  cases src with
  | disk m ux' uy' N =>
    dsimp only [evalPlaneSource] at hev
    split_ifs at hev with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hN0, hNsq⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hev
    rcases hev with ⟨hux_eq, huy_eq, hh_eq⟩
    subst hux_eq; subst huy_eq; subst hh_eq
    intro p hp
    have hproj := projSeg_sound hsys hb m ux' uy'
    have hdist : ‖p - w m‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hK_diam p hp (w m) (hsys.1 m)
    let uvec : Plane := mkPt (ux' : ℝ) (uy' : ℝ)
    have hu_le : ‖uvec‖ ≤ (N : ℝ) := by
      have hNR : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
      rw [← sq_le_sq₀ (norm_nonneg uvec) hNR, norm_sq_eq_coords]
      change (ux' : ℝ) ^ 2 + (uy' : ℝ) ^ 2 ≤ (N : ℝ) ^ 2
      have : ((ux' * ux' + uy' * uy' : ℤ) : ℝ) ≤ ((N * N : ℤ) : ℝ) := by exact_mod_cast hNsq
      push_cast at this; linarith
    have hinner : (ux' : ℝ) * (p 0 - w m 0) + (uy' : ℝ) * (p 1 - w m 1) ≤ (N : ℝ) := by
      have h1 : ⟪p - w m, uvec⟫ ≤ ‖p - w m‖ * ‖uvec‖ := real_inner_le_norm _ _
      rw [inner_eq_coords] at h1
      change ((p 0 - w m 0) * (ux' : ℝ) + (p 1 - w m 1) * (uy' : ℝ)) ≤ ‖p - w m‖ * ‖uvec‖ at h1
      have h2 : ‖p - w m‖ * ‖uvec‖ ≤ 1 * (N : ℝ) :=
        mul_le_mul hdist hu_le (norm_nonneg _) zero_le_one
      linarith
    have hSinner := mul_le_mul_of_nonneg_left hinner gridS_real_pos.le
    push_cast; linarith
  | base idx =>
    unfold evalPlaneSource at hev
    rcases Array.getElem?_eq_some_iff.mp hev with ⟨hlt, heq⟩
    have hmem : (ux, uy, h) ∈ basePlanes.toList := by
      rw [← heq]; exact Array.getElem_mem_toList hlt
    exact hbase (ux, uy, h) hmem
  | active idx =>
    unfold evalPlaneSource at hev
    rcases Array.getElem?_eq_some_iff.mp hev with ⟨hlt, heq⟩
    have hmem : (ux, uy, h) ∈ activePlanes.toList := by
      rw [← heq]; exact Array.getElem_mem_toList hlt
    exact hact (ux, uy, h) hmem

/-- Witness for an upper bound on `S * supportFun K n` along a rounded unit query `(vx, vy)`. -/
inductive SupportWitness where
  | directDisk (m : Fin 8)
  | polarCone (srcA srcB : PlaneSource)
  deriving DecidableEq, Repr

def evalSupportUpper (segs : Fin 8 → SegSpec) (b : Box5)
    (basePlanes activePlanes : Array (ℤ × ℤ × ℤ))
    (vx vy : ℤ) (wit : SupportWitness) : Option ℤ :=
  match wit with
  | .directDisk m =>
    some (gridS + 6 + ceilDiv (projSeg (segs m) (b (segs m).varId) vx vy) gridS)
  | .polarCone srcA srcB =>
    match evalPlaneSource segs b basePlanes activePlanes srcA,
          evalPlaneSource segs b basePlanes activePlanes srcB with
    | some (ax, ay, ha), some (bx, by_, hb) =>
      let d := ax * by_ - ay * bx
      let la := vx * by_ - vy * bx
      let lb := ax * vy - ay * vx
      if (0 < d) && (0 ≤ la) && (0 ≤ lb) then
        some (ceilDiv (la * ha + lb * hb) (d * gridS) + 6)
      else none
    | _, _ => none

/-- **Farkas Polar-Cone & Direct-Disk Support Upper-Bound Soundness**:
Assume `K` is non-empty, compact, of diameter `≤ 1`, and contained in `[-1, 1]^2` (which holds
automatically whenever `K` is inscribed in the centered regular hexagon of width `1`).
For any unit vector `n` (`‖n‖ = 1`) whose `S`-scaled coordinates are rounded to `(vx, vy)` within
`± 2`, any witness accepted by `evalSupportUpper` yields a rigorous upper bound on
`S * supportFun K n`. -/
theorem evalSupportUpper_sound
    {segs : Fin 8 → SegSpec} {K : Set Plane}
    (hne : K.Nonempty) (hcomp : IsCompact K) (hK_diam : IsDiameterAtMostOne K)
    (hK_box : ∀ p ∈ K, |p 0| ≤ 1 ∧ |p 1| ≤ 1)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {b : Box5} (hb : InBox5 σ b)
    {basePlanes activePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    {n : Plane} (hn : ‖n‖ = 1) {vx vy : ℤ}
    (hvx : |(gridS : ℝ) * n 0 - (vx : ℝ)| ≤ 2)
    (hvy : |(gridS : ℝ) * n 1 - (vy : ℝ)| ≤ 2)
    (wit : SupportWitness) {U : ℤ}
    (hev : evalSupportUpper segs b basePlanes activePlanes vx vy wit = some U) :
    (gridS : ℝ) * supportFun K n ≤ (U : ℝ) := by
  have hS : (0 : ℝ) < (gridS : ℝ) := gridS_real_pos
  rw [← le_div_iff₀' hS, supportFun_le_iff hne hcomp]
  intro p hp
  rw [le_div_iff₀' hS, inner_eq_coords]
  rcases hK_box p hp with ⟨hp0, hp1⟩
  -- Rounding error between `S * (p_0 n_0 + p_1 n_1)` and `vx * p_0 + vy * p_1` is at most `4`.
  have herr_q : (gridS : ℝ) * (p 0 * n 0 + p 1 * n 1) ≤ (vx : ℝ) * p 0 + (vy : ℝ) * p 1 + 4 := by
    have he0 := (mul_err_le_abs (p 0) ((gridS : ℝ) * n 0 - (vx : ℝ)) 2 hvx).2
    have he1 := (mul_err_le_abs (p 1) ((gridS : ℝ) * n 1 - (vy : ℝ)) 2 hvy).2
    nlinarith
  cases wit with
  | directDisk m =>
    unfold evalSupportUpper at hev
    simp only [Option.some.injEq] at hev
    subst hev
    have hproj := projSeg_sound hsys hb m vx vy
    have hdist : ‖p - w m‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hK_diam p hp (w m) (hsys.1 m)
    -- Bound `n` directly via `‖n‖ = 1`: `S * ⟪p - w m, n⟫ ≤ S`, and `|S * w m_k| ≤ S`!
    have hwm_box := hK_box (w m) (hsys.1 m)
    have hwm_err : (gridS : ℝ) * (w m 0 * n 0 + w m 1 * n 1) ≤
        ((vx : ℝ) * ((gridS : ℝ) * w m 0) + (vy : ℝ) * ((gridS : ℝ) * w m 1)) / (gridS : ℝ) + 4 := by
      have he0 := (mul_err_le_abs (w m 0) ((gridS : ℝ) * n 0 - (vx : ℝ)) 2 hvx).2
      have he1 := (mul_err_le_abs (w m 1) ((gridS : ℝ) * n 1 - (vy : ℝ)) 2 hvy).2
      have hdiv : ((vx : ℝ) * ((gridS : ℝ) * w m 0) + (vy : ℝ) * ((gridS : ℝ) * w m 1)) / (gridS : ℝ) =
          (vx : ℝ) * w m 0 + (vy : ℝ) * w m 1 := by field_simp [ne_of_gt hS]
      rw [hdiv]; nlinarith
    have hp_wm : p 0 * n 0 + p 1 * n 1 ≤ w m 0 * n 0 + w m 1 * n 1 + 1 := by
      have hcs : ⟪p - w m, n⟫ ≤ ‖p - w m‖ * ‖n‖ := real_inner_le_norm _ _
      rw [hn, mul_one, inner_eq_coords] at hcs
      simp only [PiLp.sub_apply] at hcs
      linarith
    have hceil : projSeg (segs m) (b (segs m).varId) vx vy ≤
        gridS * ceilDiv (projSeg (segs m) (b (segs m).varId) vx vy) gridS :=
      le_mul_ceilDiv gridS_pos
    have hceilR : (projSeg (segs m) (b (segs m).varId) vx vy : ℝ) / (gridS : ℝ) ≤
        (ceilDiv (projSeg (segs m) (b (segs m).varId) vx vy) gridS : ℝ) := by
      rw [div_le_iff₀' hS]; exact_mod_cast hceil
    have hproj_div : ((vx : ℝ) * ((gridS : ℝ) * w m 0) + (vy : ℝ) * ((gridS : ℝ) * w m 1)) / (gridS : ℝ) ≤
        (projSeg (segs m) (b (segs m).varId) vx vy : ℝ) / (gridS : ℝ) :=
      div_le_div_of_nonneg_right hproj hS.le
    have hmulS := mul_le_mul_of_nonneg_left hp_wm hS.le
    push_cast; linarith
  | polarCone srcA srcB =>
    unfold evalSupportUpper at hev
    cases hA : evalPlaneSource segs b basePlanes activePlanes srcA with
    | none => simp [hA] at hev
    | some pA =>
      rcases pA with ⟨ax, ay, ha⟩
      cases hB : evalPlaneSource segs b basePlanes activePlanes srcB with
      | none => simp [hA, hB] at hev
      | some pB =>
        rcases pB with ⟨bx, by_, hb_val⟩
        simp only [hA, hB] at hev
        split_ifs at hev with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨hd_pos, hla0⟩, hlb0⟩
        simp only [Option.some.injEq] at hev
        subst hev
        have hvA := evalPlaneSource_sound hK_diam hsys hb hbase hact srcA hA p hp
        have hvB := evalPlaneSource_sound hK_diam hsys hb hbase hact srcB hB p hp
        set d : ℤ := ax * by_ - ay * bx
        set la : ℤ := vx * by_ - vy * bx
        set lb : ℤ := ax * vy - ay * vx
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hlaR : (0 : ℝ) ≤ (la : ℝ) := by exact_mod_cast hla0
        have hlbR : (0 : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb0
        have hcramer : (d : ℝ) * (gridS : ℝ) * ((vx : ℝ) * p 0 + (vy : ℝ) * p 1) =
            (la : ℝ) * ((ax : ℝ) * ((gridS : ℝ) * p 0) + (ay : ℝ) * ((gridS : ℝ) * p 1)) +
            (lb : ℝ) * ((bx : ℝ) * ((gridS : ℝ) * p 0) + (by_ : ℝ) * ((gridS : ℝ) * p 1)) := by
          dsimp [d, la, lb]; push_cast; ring
        have hcomb : (d : ℝ) * (gridS : ℝ) * ((vx : ℝ) * p 0 + (vy : ℝ) * p 1) ≤
            (la : ℝ) * (ha : ℝ) + (lb : ℝ) * (hb_val : ℝ) := by
          rw [hcramer]
          exact add_le_add (mul_le_mul_of_nonneg_left hvA hlaR)
            (mul_le_mul_of_nonneg_left hvB hlbR)
        have hdS_pos : 0 < d * gridS := mul_pos hd_pos gridS_pos
        have hdSR : (0 : ℝ) < ((d * gridS : ℤ) : ℝ) := by exact_mod_cast hdS_pos
        have hceil : la * ha + lb * hb_val ≤
            (d * gridS) * ceilDiv (la * ha + lb * hb_val) (d * gridS) :=
          le_mul_ceilDiv hdS_pos
        have hceilR : ((la * ha + lb * hb_val : ℤ) : ℝ) ≤
            ((d * gridS : ℤ) : ℝ) * (ceilDiv (la * ha + lb * hb_val) (d * gridS) : ℝ) := by
          exact_mod_cast hceil
        have hvxy_le : (vx : ℝ) * p 0 + (vy : ℝ) * p 1 ≤
            (ceilDiv (la * ha + lb * hb_val) (d * gridS) : ℝ) := by
          have : ((d * gridS : ℤ) : ℝ) * ((vx : ℝ) * p 0 + (vy : ℝ) * p 1) ≤
              ((d * gridS : ℤ) : ℝ) * (ceilDiv (la * ha + lb * hb_val) (d * gridS) : ℝ) := by
            push_cast at hceilR ⊢; linarith
          exact le_of_mul_le_mul_left this hdSR
        push_cast; linarith

end TruthMines.LebesgueUniversalCovering
