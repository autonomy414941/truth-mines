/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

set_option autoImplicit false

namespace TruthMines.AdditiveEFX

/-!
# Reflective `Int` Farkas Verifier and Shared `M₁ = 4` Homogeneous Predicates

Pure `Init` reflective linear integer arithmetic certificate checker (`LExpr`, `farkas_contra`)
together with the `D`-Cleared homogeneous `Int` predicates (`WFZ`, `M4WA0PrunedZ`, `M4WA1PrunedZ`,
`M4WA1CoreZ`, `M4TsAZ`, `M4TsBZ`, `M4Bt0AZ`, `M4Bt0B3Z`) used across the `M₁ = 4` existence proof.
-/

/-! ## Reflective Linear `Int` Farkas Certificate Checker -/

inductive LExpr where
  | const (k : Int)
  | var (i : Nat)
  | add (a b : LExpr)
  | sub (a b : LExpr)
  | scale (k : Int) (a : LExpr)

def LExpr.denote (env : List Int) : LExpr → Int
  | .const k => k
  | .var i => env.getD i 0
  | .add a b => a.denote env + b.denote env
  | .sub a b => a.denote env - b.denote env
  | .scale k a => k * a.denote env

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: vecScale k xs

def vecUnit : Nat → List Int
  | 0 => [1]
  | i + 1 => 0 :: vecUnit i

def vecDenote : List Int → List Int → Int
  | [], _ => 0
  | _ :: cs, [] => 0 + vecDenote cs []
  | c :: cs, v :: vs => c * v + vecDenote cs vs

theorem vecDenote_nil_right : ∀ cs : List Int, vecDenote cs [] = 0
  | [] => rfl
  | _ :: cs => by simp [vecDenote, vecDenote_nil_right cs]

theorem vecDenote_unit : ∀ (i : Nat) (env : List Int), vecDenote (vecUnit i) env = env.getD i 0
  | 0, [] => rfl
  | 0, _ :: _ => by simp [vecUnit, vecDenote]
  | i + 1, [] => by simp [vecUnit, vecDenote_nil_right]
  | i + 1, _ :: vs => by simp [vecUnit, vecDenote, vecDenote_unit i vs]

theorem vecDenote_add : ∀ (xs ys env : List Int),
    vecDenote (vecAdd xs ys) env = vecDenote xs env + vecDenote ys env
  | [], ys, env => by simp [vecAdd, vecDenote]
  | _ :: _, [], [] => by simp [vecAdd, vecDenote_nil_right]
  | _ :: _, [], _ :: _ => by simp only [vecAdd, vecDenote]; omega
  | _ :: xs, _ :: ys, [] => by simp [vecAdd, vecDenote_nil_right]
  | _ :: xs, _ :: ys, _ :: vs => by
      simp only [vecAdd, vecDenote, vecDenote_add xs ys vs]
      rw [Int.add_mul]; omega

theorem vecDenote_scale (k : Int) : ∀ (xs env : List Int),
    vecDenote (vecScale k xs) env = k * vecDenote xs env
  | [], _ => by simp [vecScale, vecDenote]
  | _ :: _, [] => by simp [vecScale, vecDenote, vecDenote_nil_right]
  | _ :: xs, _ :: vs => by
      simp only [vecScale, vecDenote, vecDenote_scale k xs vs]
      rw [Int.mul_add, Int.mul_assoc]

def LExpr.norm : LExpr → Int × List Int
  | .const k => (k, [])
  | .var i => (0, vecUnit i)
  | .add a b =>
      let (ca, va) := a.norm
      let (cb, vb) := b.norm
      (ca + cb, vecAdd va vb)
  | .sub a b =>
      let (ca, va) := a.norm
      let (cb, vb) := b.norm
      (ca - cb, vecAdd va (vecScale (-1) vb))
  | .scale k a =>
      let (ca, va) := a.norm
      (k * ca, vecScale k va)

theorem LExpr.norm_sound (env : List Int) : ∀ e : LExpr,
    e.denote env = (e.norm).1 + vecDenote (e.norm).2 env
  | .const _ => by simp [denote, norm, vecDenote]
  | .var _ => by simp [denote, norm, vecDenote_unit]
  | .add a b => by
      simp only [denote, norm, norm_sound env a, norm_sound env b, vecDenote_add]; omega
  | .sub a b => by
      simp only [denote, norm, norm_sound env a, norm_sound env b, vecDenote_add, vecDenote_scale]
      omega
  | .scale _ a => by
      simp only [denote, norm, norm_sound env a, vecDenote_scale, Int.mul_add]

def allZero : List Int → Bool
  | [] => true
  | x :: xs => x == 0 && allZero xs

theorem vecDenote_of_allZero : ∀ {xs : List Int} (env : List Int),
    allZero xs = true → vecDenote xs env = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => by simp [vecDenote_nil_right]
  | _ :: xs, _ :: vs, h => by
      simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]; simp [vecDenote, vecDenote_of_allZero vs h.2]

def checkNeg (e : LExpr) : Bool :=
  let (c, v) := e.norm
  decide (c < 0) && allZero v

theorem farkas_contra {env : List Int} {e : LExpr}
    (h_nn : 0 ≤ e.denote env) (h_ok : checkNeg e = true := by rfl) : False := by
  unfold checkNeg at h_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h_ok
  have hs := LExpr.norm_sound env e
  rw [vecDenote_of_allZero env h_ok.2] at hs
  omega

theorem fk_le {env : List Int} (w : Nat) (a b : LExpr) (h : a.denote env ≤ b.denote env) :
    0 ≤ (LExpr.scale (w : Int) (.sub b a)).denote env := by
  simp only [LExpr.denote]; exact Int.mul_nonneg (Int.natCast_nonneg w) (by omega)

theorem fk_lt {env : List Int} (w : Nat) (a b : LExpr) (h : a.denote env < b.denote env) :
    0 ≤ (LExpr.scale (w : Int) (.sub (.sub b a) (.const 1))).denote env := by
  simp only [LExpr.denote]; exact Int.mul_nonneg (Int.natCast_nonneg w) (by omega)

theorem fk_eq {env : List Int} (w : Int) (a b : LExpr) (h : a.denote env = b.denote env) :
    0 ≤ (LExpr.scale w (.sub b a)).denote env := by
  simp only [LExpr.denote, h, Int.sub_self, Int.mul_zero]; exact Int.le_refl 0

theorem fk_add {env : List Int} {a b : LExpr} (ha : 0 ≤ a.denote env) (hb : 0 ≤ b.denote env) :
    0 ≤ (LExpr.add a b).denote env := Int.add_nonneg ha hb

/-! ## `Int` Minimum (`imin` = `min` on `ℤ` by `rfl`) and Homogeneous Water-Filling (`WFZ`) -/

abbrev imin (a b : Int) : Int := if a ≤ b then a else b

theorem imin_le_iff {a b c : Int} : imin a b ≤ c ↔ a ≤ c ∨ b ≤ c := by
  unfold imin; split <;> omega

theorem min4_le_or_z {a b c d p : Int} (h : imin (imin a b) (imin c d) ≤ p) :
    a ≤ p ∨ b ≤ p ∨ c ≤ p ∨ d ≤ p := by
  rcases imin_le_iff.mp h with h1 | h2
  · rcases imin_le_iff.mp h1 with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · rcases imin_le_iff.mp h2 with hc | hd
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))

theorem eq_min_le1_z {p a b : Int} (h : p = imin a b) : p ≤ a := by
  unfold imin at h; split at h <;> omega

theorem eq_min_le2_z {p a b : Int} (h : p = imin a b) : p ≤ b := by
  unfold imin at h; split at h <;> omega

theorem eq_min_or_z {p a b : Int} (h : p = imin a b) : p = a ∨ p = b := by
  unfold imin at h; split at h <;> omega

def IntGap (D x y : Int) : Prop := x = y ∨ x + D ≤ y ∨ y + D ≤ x

def WFZ (D : Int) (p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int) : Prop :=
  0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧
  c0 + c1 + c2 + c3 = M2D ∧
  (c0 = 0 ∨ D ≤ c0) ∧ (c1 = 0 ∨ D ≤ c1) ∧ (c2 = 0 ∨ D ≤ c2) ∧ (c3 = 0 ∨ D ≤ c3) ∧
  (D ≤ c0 → p0 + c0 - D ≤ p1 + c1 ∧ p0 + c0 - D < p2 + c2 ∧ p0 + c0 - D < p3 + c3) ∧
  (D ≤ c1 → p1 + c1 - D ≤ p0 + c0 ∧ p1 + c1 - D < p2 + c2 ∧ p1 + c1 - D < p3 + c3) ∧
  (D ≤ c2 → p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3) ∧
  (D ≤ c3 → p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2)

theorem wfz_c0_or {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    c0 = 0 ∨ (D ≤ c0 ∧ p0 + c0 - D ≤ p1 + c1 ∧ p0 + c0 - D < p2 + c2 ∧ p0 + c0 - D < p3 + c3) := by
  rcases hw.2.2.2.2.2.1 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hw.2.2.2.2.2.2.2.2.2.1 h1⟩

theorem wfz_c1_or {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    c1 = 0 ∨ (D ≤ c1 ∧ p1 + c1 - D ≤ p0 + c0 ∧ p1 + c1 - D < p2 + c2 ∧ p1 + c1 - D < p3 + c3) := by
  rcases hw.2.2.2.2.2.2.1 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hw.2.2.2.2.2.2.2.2.2.2.1 h1⟩

theorem wfz_c2_or {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    c2 = 0 ∨ (D ≤ c2 ∧ p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3) := by
  rcases hw.2.2.2.2.2.2.2.1 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hw.2.2.2.2.2.2.2.2.2.2.2.1 h1⟩

theorem wfz_c3_or {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) :
    c3 = 0 ∨ (D ≤ c3 ∧ p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2) := by
  rcases hw.2.2.2.2.2.2.2.2.1 with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hw.2.2.2.2.2.2.2.2.2.2.2.2 h1⟩

theorem wfz_b_uncond {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D)
    (hp2 : p2 ≤ D) (hp3 : p3 ≤ D) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1)
    (hp23 : p2 ≤ D + p3) (hp32 : p3 ≤ D + p2) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 := by
  have n0 := hw.1; have n1 := hw.2.1; have n2 := hw.2.2.1; have n3 := hw.2.2.2.1
  have u2 : p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 := by
    rcases wfz_c2_or hw with h0 | ⟨_, w0, w1, w3⟩ <;> omega
  have u3 : p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 := by
    rcases wfz_c3_or hw with h0 | ⟨_, w0, w1, w2⟩ <;> omega
  exact ⟨u2.1, u2.2.1, u2.2.2, u3.1, u3.2.1, u3.2.2⟩

theorem wfz_a_pos_ge {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hp2 : p2 = 0) (hp3 : p3 = 0) {k : Int} (hk : D ≤ k)
    (h01 : (0 < p0 ∧ k ≤ p1) ∨ (0 < p1 ∧ k ≤ p0)) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_b_uncond hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem wfz_w1_u0 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hp2 : p2 = 0) (hp3 : p3 = 0) (hp0 : 0 < p0) (hp1 : 3 * D ≤ p1) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_a_pos_ge hw hD hp2 hp3 (by omega) (Or.inl ⟨hp0, hp1⟩)

theorem wfz_w1_u1 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hp2 : p2 = 0) (hp3 : p3 = 0) (hp1 : 0 < p1) (hp0 : 3 * D ≤ p0) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_a_pos_ge hw hD hp2 hp3 (by omega) (Or.inr ⟨hp1, hp0⟩)

theorem wfz_w0_u0 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hp2 : p2 = 0) (hp3 : p3 = 0) (hp0 : 0 < p0) (hp1 : 4 * D ≤ p1) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_a_pos_ge hw hD hp2 hp3 (by omega) (Or.inl ⟨hp0, hp1⟩)

theorem wfz_w0_u1 {D p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hp2 : p2 = 0) (hp3 : p3 = 0) (hp1 : 0 < p1) (hp0 : 4 * D ≤ p0) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_a_pos_ge hw hD hp2 hp3 (by omega) (Or.inr ⟨hp1, hp0⟩)

theorem wfz_btA0_uncond {D b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hb2 : b2 < D) (hb32 : b3 ≤ b2) (hb3 : 0 < b3)
    (hp23 : p2 = p3) (hp3 : p3 = b3 ∨ p3 = b2) (hp12 : D ≤ p1 - p2) (hp0 : 0 < p0) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_b_uncond hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem wfz_btA1_uncond {D b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (hb2 : b2 < D) (hb32 : b3 ≤ b2) (hb3 : 0 < b3)
    (hp23 : p2 = p3) (hp3 : p3 = b3 ∨ p3 = b2) (hp02 : D ≤ p0 - p2) (hp1 : 0 < p1) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 ∧
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 :=
  wfz_b_uncond hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem wfz_tsA0_ut3 {D a3 b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (ha3 : 0 < a3) (hb32 : b3 ≤ b2) (hb3 : 0 < b3)
    (hp3 : p3 = 0) (hp2 : p2 = 2 * b2) (hp21 : p2 ≤ p1) (ha30 : a3 ≤ p0) :
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 := by
  have n0 := hw.1; have n1 := hw.2.1; have n2 := hw.2.2.1
  rcases wfz_c3_or hw with h0 | ⟨_, w0, w1, w2⟩ <;> omega

theorem wfz_tsA1_ut3 {D a3 b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (ha3 : 0 < a3) (hb32 : b3 ≤ b2) (hb3 : 0 < b3)
    (hp3 : p3 = 0) (hp2 : p2 = 2 * b2) (hp20 : p2 ≤ p0) (ha31 : a3 ≤ p1) :
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 := by
  have n0 := hw.1; have n1 := hw.2.1; have n2 := hw.2.2.1
  rcases wfz_c3_or hw with h0 | ⟨_, w0, w1, w2⟩ <;> omega

theorem wfz_tsB2_utu {D a2 b2 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (ha2 : 0 < a2) (hb32 : b3 ≤ b2) (hb3 : 0 < b3)
    (hp2 : p2 = a2) (hp3 : p3 = 0) (hp1 : 2 * b2 ≤ p1) (hp10 : p1 = p0) :
    p3 + c3 - D ≤ p0 + c0 ∧ p3 + c3 - D ≤ p1 + c1 ∧ p3 + c3 - D ≤ p2 + c2 := by
  have n0 := hw.1; have n1 := hw.2.1; have n2 := hw.2.2.1
  rcases wfz_c3_or hw with h0 | ⟨_, w0, w1, w2⟩ <;> omega

theorem wfz_tsB3_utu {D a3 b3 p0 p1 p2 p3 c0 c1 c2 c3 M2D : Int}
    (hw : WFZ D p0 p1 p2 p3 c0 c1 c2 c3 M2D) (hD : 0 < D)
    (ha3 : 0 < a3) (hb3 : 0 < b3)
    (hp3 : p3 = a3) (hp2 : p2 = 0) (hp1 : 2 * b3 ≤ p1) (hp10 : p1 = p0) :
    p2 + c2 - D ≤ p0 + c0 ∧ p2 + c2 - D ≤ p1 + c1 ∧ p2 + c2 - D ≤ p3 + c3 := by
  have n0 := hw.1; have n1 := hw.2.1; have n3 := hw.2.2.2.1
  rcases wfz_c2_or hw with h0 | ⟨_, w0, w1, w3⟩ <;> omega

def M4WA0PrunedZ (D a0 a1 a2 a3 b0 b1 b2 b3 : Int)
    (p0_0 p0_1 p0_2 p0_3 c0_0 c0_1 c0_2 c0_3 : Int) : Prop :=
  (a1 - 4 * b1 ≤ a0 - 4 * b0 ∧
   p0_0 = imin a0 (4 * b1 + a0 - 4 * b0) ∧
   p0_1 = imin (4 * b1) (a0 + 4 * b1 - a1) ∧
   p0_2 = 0 ∧ p0_3 = 0 ∧ 0 < p0_0 ∧ 4 * D ≤ p0_1 ∧
   ((c0_1 = 0 ∧ a0 + c0_0 < 3 * b0) ∨
    (D ≤ c0_0 ∧ a1 < D ∧ 4 * b1 + c0_1 < c0_0) ∨
    (c0_1 = 0 ∧ c0_2 < 3 * b2) ∨
    (D ≤ c0_0 ∧ c0_2 < a2 + c0_0 - D) ∨
    (c0_1 = 0 ∧ c0_3 < 3 * b3) ∨
    (D ≤ c0_0 ∧ c0_3 < a3 + c0_0 - D))) ∨
  (a0 - 4 * b0 ≤ a1 - 4 * b1 ∧
   p0_1 = imin a1 (4 * b0 + a1 - 4 * b1) ∧
   p0_0 = imin (4 * b0) (a1 + 4 * b0 - a0) ∧
   p0_2 = 0 ∧ p0_3 = 0 ∧ 0 < p0_1 ∧ 4 * D ≤ p0_0 ∧
   ((c0_0 = 0 ∧ a1 + c0_1 < 3 * b1) ∨
    (D ≤ c0_1 ∧ a0 < D ∧ 4 * b0 + c0_0 < c0_1) ∨
    (c0_0 = 0 ∧ c0_2 < 3 * b2) ∨
    (D ≤ c0_1 ∧ c0_2 < a2 + c0_1 - D) ∨
    (c0_0 = 0 ∧ c0_3 < 3 * b3) ∨
    (D ≤ c0_1 ∧ c0_3 < a3 + c0_1 - D)))

def M4WA1PrunedZ (D a0 a1 a2 a3 b0 b1 : Int)
    (p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 c1_2 c1_3 : Int) : Prop :=
  (a1 - 2 * b1 ≤ a0 - 2 * b0 ∧
   p1_0 = imin (a0 + b0) (3 * b1 + a0 - 2 * b0) ∧
   p1_1 = imin (3 * b1) (a0 + b0 + 3 * b1 - (a1 + b1)) ∧
   p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_0 ∧ 3 * D ≤ p1_1 ∧
   ((c1_0 = 0 ∧ 3 * b1 + c1_1 < a1) ∨
    (D ≤ c1_0 ∧ a1 < D ∧ 3 * b1 + c1_1 < b1 + c1_0) ∨
    c1_2 < a2 + c1_0 ∨
    c1_3 < a3 + c1_0)) ∨
  (a0 - 2 * b0 ≤ a1 - 2 * b1 ∧
   p1_1 = imin (a1 + b1) (3 * b0 + a1 - 2 * b1) ∧
   p1_0 = imin (3 * b0) (a1 + b1 + 3 * b0 - (a0 + b0)) ∧
   p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_1 ∧ 3 * D ≤ p1_0 ∧
   ((c1_1 = 0 ∧ 3 * b0 + c1_0 < a0) ∨
    (D ≤ c1_1 ∧ a0 < D ∧ 3 * b0 + c1_0 < b0 + c1_1) ∨
    c1_2 < a2 + c1_1 ∨
    c1_3 < a3 + c1_1))

def M4WA1CoreZ (D a0 a1 b0 b1 : Int)
    (p1_0 p1_1 p1_2 p1_3 c1_0 c1_1 : Int) : Prop :=
  (a1 - 2 * b1 ≤ a0 - 2 * b0 ∧
   p1_0 = imin (a0 + b0) (3 * b1 + a0 - 2 * b0) ∧
   p1_1 = imin (3 * b1) (a0 + b0 + 3 * b1 - (a1 + b1)) ∧
   p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_0 ∧ 3 * D ≤ p1_1 ∧
   c1_0 = 0 ∧ 3 * b1 + c1_1 < a1) ∨
  (a0 - 2 * b0 ≤ a1 - 2 * b1 ∧
   p1_1 = imin (a1 + b1) (3 * b0 + a1 - 2 * b1) ∧
   p1_0 = imin (3 * b0) (a1 + b1 + 3 * b0 - (a0 + b0)) ∧
   p1_2 = 0 ∧ p1_3 = 0 ∧ 0 < p1_1 ∧ 3 * D ≤ p1_0 ∧
   ((c1_1 = 0 ∧ 3 * b0 + c1_0 < a0) ∨
    (D ≤ c1_1 ∧ a0 < D ∧ 3 * b0 + c1_0 < b0 + c1_1)))

end TruthMines.AdditiveEFX
