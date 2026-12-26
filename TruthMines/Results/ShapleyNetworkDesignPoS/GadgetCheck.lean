module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ShapleyNetworkDesignPoS.Defs

/-!
# Certified Overlapping Length-4 Chord Gadget (`p = 4`, `m = 7`)

Pure-kernel certification (`by decide`, zero `native_decide`) of the 8-vertex, 11-macro-edge
overlapping-chord gadget (`m = 7` floor segments `(0,1), …, (6,7)` and `p = 4` length-4 chords
`(0,4), (1,5), (2,6), (3,7)`):

* Exact LP-optimal boundary vector `x0Vec` (`D0 = 21,454,830`, `α0 = 4,428,967 / 21,454,830`),
  achieving asymptotic limit `(1 + ∑ w0) / (1 - α0) = 39,745,444 / 17,025,863 ≈ 2.3344158237`.
* Strict interior rational witness `x1Vec` (`D1 = 20,000`, `α1 = 4,125 / 20,000`), achieving
  `(1 + ∑ w1) / (1 - α1) = 37,042 / 15,875 > 7 / 3` already at `ε = 1`.
* Across all 87 pairwise-proper internal profiles and all 176 pairwise-proper `(profile, external)`
  pairs, a single uniform witness per configuration certifies `≤` at `x0Vec` and `<` at `x1Vec`
  simultaneously for `h ∈ {0, 1, 2, 3}`, and monotonicity of `h / (b + h)` extends the external
  cost bound from `h = 3` to all `h ≥ 3`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open Finset

/-- Lookup of the macro-edge index `0..10` joining vertices `u, v < 8` in the `p = 4` gadget:
`0..6` are floor segments `(u, u + 1)`, and `7..10` are length-4 chords `(r, r + 4)`. -/
def edgeOfVerts (u v : Nat) : Option Nat :=
  if u + 1 == v && u < 7 then some u
  else if v + 1 == u && v < 7 then some v
  else if u + 4 == v && u < 4 then some (7 + u)
  else if v + 4 == u && v < 4 then some (7 + v)
  else none

lemma edgeOfVerts_lt {u v e : Nat} (h : edgeOfVerts u v = some e) : e < 11 := by
  unfold edgeOfVerts at h
  split_ifs at h with h1 h2 h3 h4 <;>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq] at * <;> omega

lemma edgeOfVerts_endpoints_eq {u₁ v₁ u₂ v₂ e : Nat}
    (h1 : edgeOfVerts u₁ v₁ = some e) (h2 : edgeOfVerts u₂ v₂ = some e) :
    u₁ = u₂ ∨ u₁ = v₂ := by
  unfold edgeOfVerts at h1 h2
  split_ifs at h1 with a1 a2 a3 a4 <;> simp only [Option.some.injEq] at h1 <;>
  split_ifs at h2 with b1 b2 b3 b4 <;> simp only [Option.some.injEq] at h2 <;>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at * <;> omega

/-- Sequence of macro-edges traversed by a vertex path `vp : List Nat`. -/
def edgesOfVPath : List Nat → List Nat
  | u :: v :: rest =>
    match edgeOfVerts u v with
    | some e => e :: edgesOfVPath (v :: rest)
    | none => []
  | _ => []

lemma mem_edgesOfVPath_lt {vp : List Nat} {e : Nat} (he : e ∈ edgesOfVPath vp) : e < 11 := by
  induction vp with
  | nil => cases he
  | cons u tail ih =>
    cases tail with
    | nil => cases he
    | cons v rest =>
      dsimp only [edgesOfVPath] at he
      cases h_ev : edgeOfVerts u v with
      | none => simp [h_ev] at he
      | some e₀ =>
        simp only [h_ev, List.mem_cons] at he
        rcases he with rfl | he_rest
        · exact edgeOfVerts_lt h_ev
        · exact ih he_rest

private lemma mem_edgesOfVPath_endpoints {vp : List Nat} {e : Nat}
    (he : e ∈ edgesOfVPath vp) :
    ∃ x ∈ vp, ∃ y ∈ vp, edgeOfVerts x y = some e := by
  induction vp with
  | nil => cases he
  | cons u tail ih =>
    cases tail with
    | nil => cases he
    | cons v rest =>
      dsimp only [edgesOfVPath] at he
      cases h_ev : edgeOfVerts u v with
      | none => simp [h_ev] at he
      | some e₀ =>
        simp only [h_ev, List.mem_cons] at he
        rcases he with rfl | he_rest
        · exact ⟨u, List.mem_cons_self, v, List.mem_cons_of_mem _ List.mem_cons_self, h_ev⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := ih he_rest
          exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

lemma edgesOfVPath_nodup {vp : List Nat} (hnodup : vp.Nodup) : (edgesOfVPath vp).Nodup := by
  induction vp with
  | nil => simp [edgesOfVPath]
  | cons u tail ih =>
    cases tail with
    | nil => simp [edgesOfVPath]
    | cons v rest =>
      have hcons := List.nodup_cons.mp hnodup
      dsimp only [edgesOfVPath]
      cases h_ev : edgeOfVerts u v with
      | none => simp
      | some e₀ =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hcons.2⟩
        intro hmem
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_edgesOfVPath_endpoints hmem
        rcases edgeOfVerts_endpoints_eq h_ev hxy with rfl | rfl
        · exact hcons.1 hx
        · exact hcons.1 hy

/-- Predicate that `vp : List Nat` is a non-empty chain of gadget vertices `< 8` with valid
consecutive gadget edges. -/
def IsGadgetChain : List Nat → Prop
  | [] => False
  | [u] => u < 8
  | u :: v :: rest => u < 8 ∧ (edgeOfVerts u v).isSome ∧ IsGadgetChain (v :: rest)

lemma isGadgetChain_mem_lt {vp : List Nat} (hc : IsGadgetChain vp) {x : Nat} (hx : x ∈ vp) :
    x < 8 := by
  induction vp with
  | nil => cases hc
  | cons u tail ih =>
    cases tail with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact hc
    | cons v rest =>
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact hc.1
      · exact ih hc.2.2 hx_tail

/-- Fuel-bounded DFS generating all duplicate-free vertex paths from `cur` to `dst` in the
8-vertex gadget. -/
def genVPathsAux : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, cur, dst, _ => if cur == dst then [[cur]] else []
  | fuel + 1, cur, dst, vis =>
    if cur == dst then [[cur]]
    else
      (List.range 8).flatMap fun nxt =>
        if (edgeOfVerts cur nxt).isSome && !vis.contains nxt then
          (genVPathsAux fuel nxt dst (nxt :: vis)).map (fun p => cur :: p)
        else []

def genVPaths (s t : Nat) : List (List Nat) :=
  genVPathsAux 8 s t [s]

private lemma mem_genVPathsAux {fuel : Nat} {vp : List Nat} {cur dst : Nat} {vis : List Nat}
    (hc : IsGadgetChain vp) (hnodup : vp.Nodup)
    (hhead : vp.head? = some cur) (hlast : vp.getLast? = some dst)
    (hvis : ∀ z ∈ vp.tail, z ∉ vis) (hfuel : vp.length ≤ fuel + 1) :
    vp ∈ genVPathsAux fuel cur dst vis := by
  induction fuel generalizing vp cur vis with
  | zero =>
    cases vp with
    | nil => simp at hhead
    | cons u tail =>
      cases tail with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast
        simp [genVPathsAux]
      | cons v rest =>
        simp at hfuel
  | succ fuel ih =>
    cases vp with
    | nil => simp at hhead
    | cons u tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tail with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp [genVPathsAux]
      | cons nxt rest =>
        have hnodup_u := List.nodup_cons.mp hnodup
        have hu_ne_dst : u ≠ dst := by
          intro h_eq
          subst h_eq
          have hne_nr : nxt :: rest ≠ [] := List.cons_ne_nil _ _
          have hlast_mem : (nxt :: rest).getLast hne_nr ∈ nxt :: rest := List.getLast_mem hne_nr
          have hlast_eq : (nxt :: rest).getLast hne_nr = u := by
            have hgl : (u :: nxt :: rest).getLast? = some ((nxt :: rest).getLast hne_nr) := by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne_nr]
            rw [hgl, Option.some.injEq] at hlast
            exact hlast
          rw [hlast_eq] at hlast_mem
          exact hnodup_u.1 hlast_mem
        dsimp only [genVPathsAux]
        have hbeq : (u == dst) = false := beq_false_of_ne hu_ne_dst
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [List.mem_flatMap]
        have hnxt_lt : nxt < 8 := isGadgetChain_mem_lt hc.2.2 List.mem_cons_self
        refine ⟨nxt, List.mem_range.mpr hnxt_lt, ?_⟩
        have hnxt_not_vis : nxt ∉ vis := hvis nxt List.mem_cons_self
        have hcond : ((edgeOfVerts u nxt).isSome && !vis.contains nxt) = true := by
          simp [hc.2.1, hnxt_not_vis]
        simp only [hcond, ↓reduceIte, List.mem_map]
        refine ⟨nxt :: rest, ih hc.2.2 hnodup_u.2 rfl ?_ ?_ ?_, rfl⟩
        · simpa using hlast
        · intro z hz hmem
          have hnodup_nxt := List.nodup_cons.mp hnodup_u.2
          rcases List.mem_cons.mp hmem with rfl | h_in_vis
          · exact hnodup_nxt.1 hz
          · exact hvis z (List.mem_cons_of_mem _ hz) h_in_vis
        · simp only [List.length_cons] at hfuel ⊢
          omega

/-- Completeness of `genVPaths`: every duplicate-free gadget vertex chain from `s` to `t` appears
in `genVPaths s t`. -/
theorem mem_genVPaths {vp : List Nat} {s t : Nat}
    (hc : IsGadgetChain vp) (hnodup : vp.Nodup)
    (hhead : vp.head? = some s) (hlast : vp.getLast? = some t) :
    vp ∈ genVPaths s t := by
  have hlen : vp.length ≤ 8 := by
    have hsub : vp.toFinset ⊆ Finset.range 8 := by
      intro x hx
      exact Finset.mem_range.mpr (isGadgetChain_mem_lt hc (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
    exact hcard
  have hvis : ∀ z ∈ vp.tail, z ∉ [s] := by
    cases vp with
    | nil => simp
    | cons u tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      intro z hz hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact (List.nodup_cons.mp hnodup).1 hz
  exact mem_genVPathsAux hc hnodup hhead hlast hvis (by omega)

/-- Prefix of a list up to and including the first occurrence of `target`. -/
def takeTo {α : Type*} [BEq α] (target : α) : List α → List α
  | [] => []
  | x :: xs => if x == target then [x] else x :: takeTo target xs

/-- Oriented sub-list between `u` and `w` (ordered from `u` to `w`). -/
def betweenList {α : Type*} [BEq α] (u w : α) : List α → List α
  | [] => []
  | x :: xs =>
    if x == u then takeTo w (x :: xs)
    else if x == w then (takeTo u (x :: xs)).reverse
    else betweenList u w xs

lemma takeTo_filterMap {α : Type*} [DecidableEq α] (f : α → Option Nat)
    {y : α} {w : Nat}
    (hfy : f y = some w) (hinj : ∀ z : α, f z = some w → z = y) (L : List α) :
    (takeTo y L).filterMap f = takeTo w (L.filterMap f) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    by_cases hzy : z = y
    · subst hzy
      simp [takeTo, hfy]
    · have hbeq : (z == y) = false := beq_false_of_ne hzy
      dsimp only [takeTo]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hfz : f z with
      | none =>
        simp [List.filterMap, hfz, ih]
      | some c =>
        have hcw : c ≠ w := fun h ↦ hzy (hinj z (h ▸ hfz))
        have hbeq_c : (c == w) = false := beq_false_of_ne hcw
        simp [List.filterMap, hfz, takeTo, hbeq_c, ih]

lemma betweenList_filterMap {α : Type*} [DecidableEq α] (f : α → Option Nat)
    {x y : α} {u w : Nat}
    (hfx : f x = some u) (hfy : f y = some w)
    (hinj_u : ∀ z : α, f z = some u → z = x)
    (hinj_w : ∀ z : α, f z = some w → z = y)
    (L : List α) :
    (betweenList x y L).filterMap f = betweenList u w (L.filterMap f) := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      have hstep := takeTo_filterMap f hfy hinj_w (z :: zs)
      simpa [betweenList, List.filterMap, hfx] using hstep
    · have hbeq_x : (z == x) = false := beq_false_of_ne hzx
      by_cases hzy : z = y
      · subst hzy
        have hwu : w ≠ u := fun h ↦ hzx (hinj_u z (h ▸ hfy))
        have hbeq_wu : (w == u) = false := beq_false_of_ne hwu
        have hstep := congrArg List.reverse (takeTo_filterMap f hfx hinj_u (z :: zs))
        simpa [betweenList, List.filterMap, hbeq_x, hfy, hbeq_wu] using hstep
      · have hbeq_y : (z == y) = false := beq_false_of_ne hzy
        dsimp only [betweenList]
        simp only [hbeq_x, hbeq_y, Bool.false_eq_true, ↓reduceIte]
        cases hfz : f z with
        | none =>
          simp [List.filterMap, hfz, ih]
        | some c =>
          have hcu : (c == u) = false := beq_false_of_ne fun h ↦ hzx (hinj_u z (h ▸ hfz))
          have hcw : (c == w) = false := beq_false_of_ne fun h ↦ hzy (hinj_w z (h ▸ hfz))
          simp [List.filterMap, hfz, betweenList, hcu, hcw, ih]

/-- Pairwise sub-path agreement check on two gadget vertex paths. -/
def vpathProper (vp1 vp2 : List Nat) : Bool :=
  vp1.all fun u =>
    if !vp2.contains u then true
    else vp2.all fun w =>
      if u < w && vp1.contains w then
        betweenList u w vp1 == betweenList u w vp2
      else true

lemma vpathProper_of_betweenList_eq {vp1 vp2 : List Nat}
    (h : ∀ u ∈ vp1, ∀ w ∈ vp2, u ∈ vp2 → w ∈ vp1 → betweenList u w vp1 = betweenList u w vp2) :
    vpathProper vp1 vp2 = true := by
  unfold vpathProper
  rw [List.all_eq_true]
  intro u hu1
  by_cases hu2 : vp2.contains u = true
  · simp only [hu2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
    intro w hw2
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hu2 hcond
      rw [beq_iff_eq]
      exact h u hu1 w hw2 hu2 hcond.2
    · rfl
  · have hu_not : u ∉ vp2 := fun hm ↦ hu2 (List.contains_iff_mem.mpr hm)
    simp [hu_not]

/-- Numerators of the LP-optimal boundary vector `x0` over common denominator `21,454,830`. -/
def x0Num : List Nat :=
  [1283472, 2254752, 5470640, 1571104, 3630720, 3250992, 3993150,
   4914192, 4914192, 4322640, 4139590]

/-- Numerator of `α0 = 4,428,967 / 21,454,830`. -/
def a0Num : Nat := 4428967

/-- Numerators of the strict interior witness `x1` over common denominator `20,000`. -/
def x1Num : List Nat :=
  [1198, 2102, 5099, 1463, 3385, 3032, 3721,
   4579, 4579, 4028, 3856]

/-- Numerator of `α1 = 4,125 / 20,000`. -/
def a1Num : Nat := 4125

/-- Total load on macro-edge `e` inside a gadget given internal chord-player edge lists `eprof`,
external path edge list `pext`, and external multiplicity `h`. -/
def edgeLoadIn (eprof : List (List Nat)) (pext : List Nat) (h : Nat) (e : Nat) : Nat :=
  (if e < 7 then 1 else 0) +
  (eprof.filter fun p => p.contains e).length +
  (if pext.contains e then h else 0)

/-- `840`-cleared integer path cost sum (`lcm(1, …, 8) = 840`). -/
def pathScaledSum (nums : List Nat) (eprof : List (List Nat)) (pext : List Nat) (h : Nat)
    (p : List Nat) : Nat :=
  (p.map fun e => nums.getD e 0 * (840 / edgeLoadIn eprof pext h e)).sum

/-- Simultaneous non-strict (`x0`) and strict (`x1`) direct-chord deviation witness for chord
player `r < 4`. -/
def devWitness (eprof : List (List Nat)) (pext : List Nat) (h : Nat) (r : Nat) : Bool :=
  let pr := eprof.getD r []
  if pr.contains (7 + r) then false
  else
    let lhs0 := pathScaledSum x0Num eprof pext h pr
    let rhs0 := x0Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1))
    let lhs1 := pathScaledSum x1Num eprof pext h pr
    let rhs1 := x1Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1))
    decide (lhs0 ≥ rhs0) && decide (lhs1 > rhs1)

/-- Boolean checker for a single pairwise-proper internal vertex-path profile `(vp0, vp1, vp2, vp3)`
across `h = 0`, `h ∈ {1, 2}`, and `h = 3` (where external cost alone strictly exceeds `α / 3`). -/
def checkVProfile (vp0 vp1 vp2 vp3 : List Nat) : Bool :=
  let vprof := [vp0, vp1, vp2, vp3]
  let eprof := vprof.map edgesOfVPath
  let h0_ok :=
    if eprof == [[7], [8], [9], [10]] then true
    else (List.range 4).any (devWitness eprof [] 0)
  let pe_ok :=
    ((genVPaths 0 7).filter fun vex => vprof.all (vpathProper vex)).all fun vex =>
      let ex := edgesOfVPath vex
      let h12 := [1, 2].all fun h =>
        let ext0 := h * pathScaledSum x0Num eprof ex h ex
        let ext1 := h * pathScaledSum x1Num eprof ex h ex
        let ext_ok := decide (ext0 ≥ 840 * a0Num) && decide (ext1 > 840 * a1Num)
        ext_ok || (List.range 4).any (devWitness eprof ex h)
      let ext0_3 := 3 * pathScaledSum x0Num eprof ex 3 ex
      let ext1_3 := 3 * pathScaledSum x1Num eprof ex 3 ex
      let h3 := decide (ext0_3 ≥ 840 * a0Num) && decide (ext1_3 > 840 * a1Num)
      h12 && h3
  h0_ok && pe_ok

/-- Complete finite gadget certificate over all pairwise-proper profiles and external paths. -/
def fullVGadgetCheck : Bool :=
  (genVPaths 0 4).all fun p0 =>
    ((genVPaths 1 5).filter (vpathProper p0)).all fun p1 =>
      ((genVPaths 2 6).filter fun p2 => vpathProper p0 p2 && vpathProper p1 p2).all fun p2 =>
        ((genVPaths 3 7).filter fun p3 =>
          vpathProper p0 p3 && vpathProper p1 p3 && vpathProper p2 p3).all fun p3 =>
          checkVProfile p0 p1 p2 p3

/-- Pure-kernel certification of the `p = 4` gadget linear-fractional system. -/
theorem fullVGadgetCheck_true : fullVGadgetCheck = true := by decide

/-! ## Real-Valued Convex Family `xParam ε` (`0 < ε ≤ 1`) and 1-Gadget Theorems -/

/-- LP-optimal boundary weight vector over `ℝ`. -/
noncomputable def x0Vec (e : Nat) : ℝ :=
  (x0Num.getD e 0 : ℝ) / 21454830

/-- Strict interior witness weight vector over `ℝ`. -/
noncomputable def x1Vec (e : Nat) : ℝ :=
  (x1Num.getD e 0 : ℝ) / 20000

/-- Convex combination `x(ε) = (1 - ε) x0 + ε x1` for `ε ∈ (0, 1]`. -/
noncomputable def xParam (ε : ℝ) (e : Nat) : ℝ :=
  (1 - ε) * x0Vec e + ε * x1Vec e

/-- Convex combination `α(ε) = (1 - ε) α0 + ε α1` for `ε ∈ (0, 1]`. -/
noncomputable def alphaParam (ε : ℝ) : ℝ :=
  (1 - ε) * ((a0Num : ℝ) / 21454830) + ε * ((a1Num : ℝ) / 20000)

lemma xParam_pos {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) {e : Nat} (he : e < 11) :
    0 < xParam ε e := by
  have _ := _h0; have _ := _h1
  unfold xParam x0Vec x1Vec x0Num x1Num
  interval_cases e <;> simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] <;> nlinarith

lemma xParam_nonneg {ε : ℝ} (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) (e : Nat) :
    0 ≤ xParam ε e := by
  have h1e : 0 ≤ 1 - ε := by linarith
  unfold xParam x0Vec x1Vec
  have hx0 : 0 ≤ (x0Num.getD e 0 : ℝ) / 21454830 := by positivity
  have hx1 : 0 ≤ (x1Num.getD e 0 : ℝ) / 20000 := by positivity
  nlinarith

lemma alphaParam_pos {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) :
    0 < alphaParam ε := by
  have h1e : 0 ≤ 1 - ε := by linarith
  unfold alphaParam a0Num a1Num
  nlinarith

lemma alphaParam_lt_one {ε : ℝ} (_h0 : 0 ≤ ε) (_h1 : ε ≤ 1) :
    alphaParam ε < 1 := by
  have _ := _h0; have _ := _h1
  unfold alphaParam a0Num a1Num
  nlinarith

lemma sum_floor_xParam (ε : ℝ) :
    ∑ e ∈ Finset.range 7, xParam ε e = 1 := by
  unfold xParam x0Vec x1Vec x0Num x1Num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ring

/-- Block subdivision guard for `k = 6`: `(k - 1) α(ε) = 5 α(ε) > 4 w_r(ε)` for all `r < 4`. -/
lemma chord_guard_xParam {ε : ℝ} (_h0 : 0 < ε) (_h1 : ε ≤ 1) {r : Nat} (hr : r < 4) :
    4 * xParam ε (7 + r) < 5 * alphaParam ε := by
  have _ := _h0; have _ := _h1
  unfold xParam alphaParam x0Vec x1Vec x0Num x1Num a0Num a1Num
  interval_cases r <;> simp only [Nat.reduceAdd, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] <;> nlinarith

lemma sum_chords_xParam (ε : ℝ) :
    ∑ r ∈ Finset.range 4, xParam ε (7 + r) =
      (1 - ε) * (18290614 / 21454830) + ε * (17042 / 20000) := by
  unfold xParam x0Vec x1Vec x0Num x1Num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  ring

private lemma div_840_cast_eq {m : Nat} (h1 : 1 ≤ m) (h8 : m ≤ 8) :
    ((840 / m : Nat) : ℝ) = 840 / (m : ℝ) := by
  interval_cases m <;> norm_num

private lemma edgeLoadIn_le {eprof : List (List Nat)} (hlen : eprof.length = 4)
    (pext : List Nat) (h : Nat) (e : Nat) :
    edgeLoadIn eprof pext h e ≤ 1 + 4 + h := by
  unfold edgeLoadIn
  have hfilt : (eprof.filter fun p => p.contains e).length ≤ 4 := by
    calc (eprof.filter fun p => p.contains e).length
        ≤ eprof.length := List.length_filter_le _ _
      _ = 4 := hlen
  split_ifs <;> omega

private lemma edgeLoadIn_pos_of_mem_prof {eprof : List (List Nat)} {p : List Nat}
    (hp : p ∈ eprof) {e : Nat} (he : e ∈ p) (pext : List Nat) (h : Nat) :
    1 ≤ edgeLoadIn eprof pext h e := by
  unfold edgeLoadIn
  have hmem : p ∈ eprof.filter (fun q => q.contains e) := by
    rw [List.mem_filter]
    exact ⟨hp, List.contains_iff_mem.mpr he⟩
  have hpos : 0 < (eprof.filter fun q => q.contains e).length :=
    List.length_pos_of_mem hmem
  omega

private lemma edgeLoadIn_pos_of_mem_ext {pext : List Nat} {e : Nat} (he : e ∈ pext)
    (eprof : List (List Nat)) {h : Nat} (hh : 1 ≤ h) :
    1 ≤ edgeLoadIn eprof pext h e := by
  unfold edgeLoadIn
  have hc : pext.contains e = true := List.contains_iff_mem.mpr he
  simp only [hc, ↓reduceIte]
  omega

private lemma pathScaledSum_cast_eq (nums : List Nat) {eprof : List (List Nat)}
    (hlen : eprof.length = 4) {pext : List Nat} {h : Nat} (hh : h ≤ 3)
    {p : List Nat} (hnodup : p.Nodup)
    (hpos : ∀ e ∈ p, 1 ≤ edgeLoadIn eprof pext h e) :
    ((pathScaledSum nums eprof pext h p : Nat) : ℝ) =
      840 * ∑ e ∈ p.toFinset, (nums.getD e 0 : ℝ) / (edgeLoadIn eprof pext h e : ℝ) := by
  unfold pathScaledSum
  rw [Nat.cast_list_sum, List.map_map, Finset.mul_sum]
  -- Convert `∑ e ∈ p.toFinset` to `(p.map ...).sum` using `hnodup`.
  rw [List.sum_toFinset _ hnodup]
  congr 1
  apply List.map_congr_left
  intro e he
  dsimp only [Function.comp]
  push_cast
  have h1 : 1 ≤ edgeLoadIn eprof pext h e := hpos e he
  have h8 : edgeLoadIn eprof pext h e ≤ 8 := by
    have := edgeLoadIn_le hlen pext h e
    omega
  rw [div_840_cast_eq h1 h8]
  ring

private lemma convex_strict_of_scaled {ε L0 R0 L1 R1 : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hle0 : R0 ≤ L0) (hlt1 : R1 < L1) :
    (1 - ε) * (R0 / (840 * 21454830)) + ε * (R1 / (840 * 20000)) <
      (1 - ε) * (L0 / (840 * 21454830)) + ε * (L1 / (840 * 20000)) := by
  have h1e : 0 ≤ 1 - ε := by linarith
  have hterm0 : (1 - ε) * (R0 / (840 * 21454830)) ≤ (1 - ε) * (L0 / (840 * 21454830)) := by
    apply mul_le_mul_of_nonneg_left _ h1e
    linarith
  have hterm1 : ε * (R1 / (840 * 20000)) < ε * (L1 / (840 * 20000)) := by
    apply mul_lt_mul_of_pos_left _ h0
    linarith
  linarith

private lemma checkVProfile_of_mem {vp0 vp1 vp2 vp3 : List Nat}
    (h0 : vp0 ∈ genVPaths 0 4) (h1 : vp1 ∈ genVPaths 1 5)
    (h2 : vp2 ∈ genVPaths 2 6) (h3 : vp3 ∈ genVPaths 3 7)
    (hp01 : vpathProper vp0 vp1 = true)
    (hp02 : vpathProper vp0 vp2 = true) (hp12 : vpathProper vp1 vp2 = true)
    (hp03 : vpathProper vp0 vp3 = true) (hp13 : vpathProper vp1 vp3 = true)
    (hp23 : vpathProper vp2 vp3 = true) :
    checkVProfile vp0 vp1 vp2 vp3 = true := by
  have hall := fullVGadgetCheck_true
  unfold fullVGadgetCheck at hall
  rw [List.all_eq_true] at hall
  have h_p0 := hall vp0 h0
  rw [List.all_eq_true] at h_p0
  have h_p1 := h_p0 vp1 (List.mem_filter.mpr ⟨h1, hp01⟩)
  rw [List.all_eq_true] at h_p1
  have h_p2 := h_p1 vp2 (List.mem_filter.mpr ⟨h2, by simp [hp02, hp12]⟩)
  rw [List.all_eq_true] at h_p2
  exact h_p2 vp3 (List.mem_filter.mpr ⟨h3, by simp [hp03, hp13, hp23]⟩)

private lemma devWitness_sound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {vp0 vp1 vp2 vp3 : List Nat}
    (hn0 : vp0.Nodup) (hn1 : vp1.Nodup) (hn2 : vp2.Nodup) (hn3 : vp3.Nodup)
    {pext : List Nat} {h : Nat} (hh : h ≤ 2) {r : Nat} (hr : r < 4)
    (hdev : devWitness ([vp0, vp1, vp2, vp3].map edgesOfVPath) pext h r = true) :
    let eprof := [vp0, vp1, vp2, vp3].map edgesOfVPath
    let pr := eprof.getD r []
    (7 + r) ∉ pr ∧
      xParam ε (7 + r) / ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1) <
        ∑ e ∈ pr.toFinset, xParam ε e / (edgeLoadIn eprof pext h e : ℝ) := by
  set eprof := [vp0, vp1, vp2, vp3].map edgesOfVPath
  set pr := eprof.getD r []
  have hlen : eprof.length = 4 := by simp [eprof]
  have hpr_mem_nodup : pr ∈ eprof ∧ pr.Nodup := by
    dsimp only [pr, eprof]
    interval_cases r
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup hn0⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup hn1⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup hn2⟩
    · exact ⟨by simp [List.getD], by simpa [List.getD] using edgesOfVPath_nodup hn3⟩
  unfold devWitness at hdev
  change (if pr.contains (7 + r) then false else
    decide (pathScaledSum x0Num eprof pext h pr ≥
      x0Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1))) &&
    decide (pathScaledSum x1Num eprof pext h pr >
      x1Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1)))) = true at hdev
  by_cases hcont : pr.contains (7 + r) = true
  · simp only [hcont, ↓reduceIte, Bool.false_eq_true] at hdev
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hdev
    have hnot_mem : (7 + r) ∉ pr := fun hm ↦ hcont (List.contains_iff_mem.mpr hm)
    refine ⟨hnot_mem, ?_⟩
    have hpos_pr : ∀ e ∈ pr, 1 ≤ edgeLoadIn eprof pext h e :=
      fun e he ↦ edgeLoadIn_pos_of_mem_prof hpr_mem_nodup.1 he pext h
    have hlhs0 := pathScaledSum_cast_eq x0Num hlen (by omega) hpr_mem_nodup.2 hpos_pr
    have hlhs1 := pathScaledSum_cast_eq x1Num hlen (by omega) hpr_mem_nodup.2 hpos_pr
    have hm1 : 1 ≤ edgeLoadIn eprof pext h (7 + r) + 1 := by omega
    have hm8 : edgeLoadIn eprof pext h (7 + r) + 1 ≤ 8 := by
      have := edgeLoadIn_le hlen pext h (7 + r)
      omega
    have hrhs0 :
        ((x0Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1)) : Nat) : ℝ) =
          840 * ((x0Num.getD (7 + r) 0 : ℝ) / ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1)) := by
      push_cast
      rw [div_840_cast_eq hm1 hm8]
      push_cast
      ring
    have hrhs1 :
        ((x1Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1)) : Nat) : ℝ) =
          840 * ((x1Num.getD (7 + r) 0 : ℝ) / ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1)) := by
      push_cast
      rw [div_840_cast_eq hm1 hm8]
      push_cast
      ring
    have hle0_real :
        ((x0Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1)) : Nat) : ℝ) ≤
          ((pathScaledSum x0Num eprof pext h pr : Nat) : ℝ) :=
      Nat.cast_le.mpr hdev.1
    have hlt1_real :
        ((x1Num.getD (7 + r) 0 * (840 / (edgeLoadIn eprof pext h (7 + r) + 1)) : Nat) : ℝ) <
          ((pathScaledSum x1Num eprof pext h pr : Nat) : ℝ) :=
      Nat.cast_lt.mpr hdev.2
    have hstrict := convex_strict_of_scaled hε0 hε1 hle0_real hlt1_real
    rw [hlhs0, hlhs1, hrhs0, hrhs1] at hstrict
    have hL :
        (1 - ε) * ((840 * ((x0Num.getD (7 + r) 0 : ℝ) /
            ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1))) / (840 * 21454830)) +
          ε * ((840 * ((x1Num.getD (7 + r) 0 : ℝ) /
            ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1))) / (840 * 20000)) =
        xParam ε (7 + r) / ((edgeLoadIn eprof pext h (7 + r) : ℝ) + 1) := by
      unfold xParam x0Vec x1Vec
      ring
    have hR :
        (1 - ε) * ((840 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
            (edgeLoadIn eprof pext h e : ℝ)) / (840 * 21454830)) +
          ε * ((840 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
            (edgeLoadIn eprof pext h e : ℝ)) / (840 * 20000)) =
        ∑ e ∈ pr.toFinset, xParam ε e / (edgeLoadIn eprof pext h e : ℝ) := by
      have hdiv0 :
          (1 - ε) * ((840 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (840 * 21454830)) =
            ∑ e ∈ pr.toFinset,
              (1 - ε) * ((x0Num.getD e 0 : ℝ) / 21454830) / (edgeLoadIn eprof pext h e : ℝ) := by
        rw [show (1 - ε) * ((840 * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (840 * 21454830)) =
            ((1 - ε) / 21454830) * ∑ e ∈ pr.toFinset, (x0Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ) by ring]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      have hdiv1 :
          ε * ((840 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (840 * 20000)) =
            ∑ e ∈ pr.toFinset,
              ε * ((x1Num.getD e 0 : ℝ) / 20000) / (edgeLoadIn eprof pext h e : ℝ) := by
        rw [show ε * ((840 * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ)) / (840 * 20000)) =
            (ε / 20000) * ∑ e ∈ pr.toFinset, (x1Num.getD e 0 : ℝ) /
              (edgeLoadIn eprof pext h e : ℝ) by ring]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      rw [hdiv0, hdiv1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold xParam x0Vec x1Vec
      ring
    rw [hL, hR] at hstrict
    exact hstrict

/-- **Vacuum (`h = 0`) 1-Gadget Theorem**:
For every `ε ∈ (0, 1]` and every pairwise-proper internal profile `(vp0, vp1, vp2, vp3)` in the
8-vertex gadget, either all 4 chord players take their direct chords (`eprof = [[7], [8], [9], [10]]`),
or some chord player `r < 4` does not use chord `7 + r` and strictly prefers deviating to it. -/
theorem gadget_h0_equilibrium {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {vp0 vp1 vp2 vp3 : List Nat}
    (h0 : vp0 ∈ genVPaths 0 4) (h1 : vp1 ∈ genVPaths 1 5)
    (h2 : vp2 ∈ genVPaths 2 6) (h3 : vp3 ∈ genVPaths 3 7)
    (hn0 : vp0.Nodup) (hn1 : vp1.Nodup) (hn2 : vp2.Nodup) (hn3 : vp3.Nodup)
    (hp01 : vpathProper vp0 vp1 = true)
    (hp02 : vpathProper vp0 vp2 = true) (hp12 : vpathProper vp1 vp2 = true)
    (hp03 : vpathProper vp0 vp3 = true) (hp13 : vpathProper vp1 vp3 = true)
    (hp23 : vpathProper vp2 vp3 = true) :
    let eprof := [vp0, vp1, vp2, vp3].map edgesOfVPath
    eprof = [[7], [8], [9], [10]] ∨
      ∃ r < 4,
        (7 + r) ∉ eprof.getD r [] ∧
        xParam ε (7 + r) / ((edgeLoadIn eprof [] 0 (7 + r) : ℝ) + 1) <
          ∑ e ∈ (eprof.getD r []).toFinset, xParam ε e / (edgeLoadIn eprof [] 0 e : ℝ) := by
  have hchk := checkVProfile_of_mem h0 h1 h2 h3 hp01 hp02 hp12 hp03 hp13 hp23
  unfold checkVProfile at hchk
  simp only [Bool.and_eq_true] at hchk
  have hh0 := hchk.1
  by_cases hdir : ([vp0, vp1, vp2, vp3].map edgesOfVPath == [[7], [8], [9], [10]]) = true
  · exact Or.inl (beq_iff_eq.mp hdir)
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range] at hh0
    obtain ⟨r, hr, hdev⟩ := hh0
    exact Or.inr ⟨r, hr, devWitness_sound hε0 hε1 hn0 hn1 hn2 hn3 (by omega) hr hdev⟩

/-- **External (`h ≥ 1`) 1-Gadget Theorem**:
For every `ε ∈ (0, 1]`, every `h ≥ 1`, every pairwise-proper internal profile `(vp0, vp1, vp2, vp3)`,
and every external path `vex ∈ genVPaths 0 7` proper with each `vp_r`, either some chord player
`r < 4` strictly prefers deviating to chord `7 + r`, or the external path cost strictly exceeds
`alphaParam ε / h`. -/
theorem gadget_h_pos_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : Nat} (hh_pos : 1 ≤ h)
    {vp0 vp1 vp2 vp3 vex : List Nat}
    (h0 : vp0 ∈ genVPaths 0 4) (h1 : vp1 ∈ genVPaths 1 5)
    (h2 : vp2 ∈ genVPaths 2 6) (h3 : vp3 ∈ genVPaths 3 7)
    (hex : vex ∈ genVPaths 0 7)
    (hn0 : vp0.Nodup) (hn1 : vp1.Nodup) (hn2 : vp2.Nodup) (hn3 : vp3.Nodup)
    (hnex : vex.Nodup)
    (hp01 : vpathProper vp0 vp1 = true)
    (hp02 : vpathProper vp0 vp2 = true) (hp12 : vpathProper vp1 vp2 = true)
    (hp03 : vpathProper vp0 vp3 = true) (hp13 : vpathProper vp1 vp3 = true)
    (hp23 : vpathProper vp2 vp3 = true)
    (hpe0 : vpathProper vex vp0 = true) (hpe1 : vpathProper vex vp1 = true)
    (hpe2 : vpathProper vex vp2 = true) (hpe3 : vpathProper vex vp3 = true) :
    let eprof := [vp0, vp1, vp2, vp3].map edgesOfVPath
    let ex := edgesOfVPath vex
    (∃ r < 4,
      (7 + r) ∉ eprof.getD r [] ∧
      xParam ε (7 + r) / ((edgeLoadIn eprof ex h (7 + r) : ℝ) + 1) <
        ∑ e ∈ (eprof.getD r []).toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ)) ∨
    alphaParam ε / (h : ℝ) <
      ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ) := by
  set eprof := [vp0, vp1, vp2, vp3].map edgesOfVPath
  set ex := edgesOfVPath vex
  have hlen : eprof.length = 4 := by simp [eprof]
  have hex_nodup : ex.Nodup := edgesOfVPath_nodup hnex
  have hchk := checkVProfile_of_mem h0 h1 h2 h3 hp01 hp02 hp12 hp03 hp13 hp23
  unfold checkVProfile at hchk
  simp only [Bool.and_eq_true] at hchk
  have hpe_all := hchk.2
  rw [List.all_eq_true] at hpe_all
  have hvex_filt : vex ∈ (genVPaths 0 7).filter (fun v => [vp0, vp1, vp2, vp3].all (vpathProper v)) := by
    rw [List.mem_filter]
    refine ⟨hex, ?_⟩
    simp [hpe0, hpe1, hpe2, hpe3]
  have hvex_ok := hpe_all vex hvex_filt
  simp only [Bool.and_eq_true] at hvex_ok
  -- Helper turning `h₀ * pathScaledSum ≥ 840 * a0Num` and `> 840 * a1Num` (for `1 ≤ h₀ ≤ 3`)
  -- into `alphaParam ε < (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / edgeLoadIn eprof ex h₀ e`.
  have hext_sound :
      ∀ {h₀ : Nat} (hh₀1 : 1 ≤ h₀) (hh₀3 : h₀ ≤ 3),
        840 * a0Num ≤ h₀ * pathScaledSum x0Num eprof ex h₀ ex →
        840 * a1Num < h₀ * pathScaledSum x1Num eprof ex h₀ ex →
        alphaParam ε < (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h₀ e : ℝ) := by
    intro h₀ hh₀1 hh₀3 hge0 hgt1
    have hpos_ex : ∀ e ∈ ex, 1 ≤ edgeLoadIn eprof ex h₀ e :=
      fun e he ↦ edgeLoadIn_pos_of_mem_ext he eprof hh₀1
    have hs0 := pathScaledSum_cast_eq x0Num hlen hh₀3 hex_nodup hpos_ex
    have hs1 := pathScaledSum_cast_eq x1Num hlen hh₀3 hex_nodup hpos_ex
    have hle0_r : ((840 * a0Num : Nat) : ℝ) ≤ ((h₀ * pathScaledSum x0Num eprof ex h₀ ex : Nat) : ℝ) :=
      Nat.cast_le.mpr hge0
    have hlt1_r : ((840 * a1Num : Nat) : ℝ) < ((h₀ * pathScaledSum x1Num eprof ex h₀ ex : Nat) : ℝ) :=
      Nat.cast_lt.mpr hgt1
    have hstrict := convex_strict_of_scaled hε0 hε1 hle0_r hlt1_r
    push_cast at hstrict
    rw [hs0, hs1] at hstrict
    have hL :
        (1 - ε) * ((840 * (a0Num : ℝ)) / (840 * 21454830)) +
          ε * ((840 * (a1Num : ℝ)) / (840 * 20000)) = alphaParam ε := by
      unfold alphaParam
      ring
    have hR :
        (1 - ε) * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
            (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 21454830)) +
          ε * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
            (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 20000)) =
        (h₀ : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h₀ e : ℝ) := by
      have hd0 :
          (1 - ε) * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 21454830)) =
            (h₀ : ℝ) * ∑ e ∈ ex.toFinset,
              (1 - ε) * ((x0Num.getD e 0 : ℝ) / 21454830) / (edgeLoadIn eprof ex h₀ e : ℝ) := by
        rw [show (1 - ε) * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 21454830)) =
            (h₀ : ℝ) * (((1 - ε) / 21454830) * ∑ e ∈ ex.toFinset,
              (x0Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ)) by ring]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; ring
      have hd1 :
          ε * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 20000)) =
            (h₀ : ℝ) * ∑ e ∈ ex.toFinset,
              ε * ((x1Num.getD e 0 : ℝ) / 20000) / (edgeLoadIn eprof ex h₀ e : ℝ) := by
        rw [show ε * (((h₀ : ℝ) * (840 * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ))) / (840 * 20000)) =
            (h₀ : ℝ) * ((ε / 20000) * ∑ e ∈ ex.toFinset,
              (x1Num.getD e 0 : ℝ) / (edgeLoadIn eprof ex h₀ e : ℝ)) by ring]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _; ring
      rw [hd0, hd1, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      unfold xParam x0Vec x1Vec
      ring
    rw [hL, hR] at hstrict
    exact hstrict
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
  by_cases hh2 : h ≤ 2
  · have hh_mem : h ∈ ([1, 2] : List Nat) := by
      interval_cases h <;> simp
    have hh12 := hvex_ok.1
    rw [List.all_eq_true] at hh12
    have hcase := hh12 h hh_mem
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range] at hcase
    rcases hcase with ⟨hge0, hgt1⟩ | ⟨r, hr, hdev⟩
    · right
      have hlt := hext_sound hh_pos (by omega) hge0 hgt1
      exact (div_lt_iff₀ hh_real_pos).mpr (by linarith)
    · left
      exact ⟨r, hr, devWitness_sound hε0 hε1 hn0 hn1 hn2 hn3 hh2 hr hdev⟩
  · -- `h ≥ 3`: monotonicity `3 / (b + 3) ≤ h / (b + h)` from the certified `h = 3` external bound!
    right
    have hh3_ge : 3 ≤ h := by omega
    have hh3_cert := hvex_ok.2
    simp only [decide_eq_true_eq] at hh3_cert
    have hlt3 := hext_sound (by decide) (by decide) hh3_cert.1 hh3_cert.2
    have hmono :
        (3 : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex 3 e : ℝ) ≤
          (h : ℝ) * ∑ e ∈ ex.toFinset, xParam ε e / (edgeLoadIn eprof ex h e : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have he_mem : e ∈ ex := List.mem_toFinset.mp he
      set b : Nat := (if e < 7 then 1 else 0) + (eprof.filter fun p => p.contains e).length
      have hload3 : edgeLoadIn eprof ex 3 e = b + 3 := by
        simp [edgeLoadIn, b, he_mem]
      have hloadh : edgeLoadIn eprof ex h e = b + h := by
        simp [edgeLoadIn, b, he_mem]
      rw [hload3, hloadh]
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hh_ge3_r : (3 : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh3_ge
      have hd3 : (0 : ℝ) < (b : ℝ) + 3 := by linarith
      have hdh : (0 : ℝ) < (b : ℝ) + (h : ℝ) := by linarith
      have hx_nn : 0 ≤ xParam ε e := xParam_nonneg hε0.le hε1 e
      push_cast
      have hfrac : (3 : ℝ) / ((b : ℝ) + 3) ≤ (h : ℝ) / ((b : ℝ) + (h : ℝ)) := by
        rw [div_le_div_iff₀ hd3 hdh]
        nlinarith
      calc (3 : ℝ) * (xParam ε e / ((b : ℝ) + 3))
          = xParam ε e * ((3 : ℝ) / ((b : ℝ) + 3)) := by ring
        _ ≤ xParam ε e * ((h : ℝ) / ((b : ℝ) + (h : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac hx_nn
        _ = (h : ℝ) * (xParam ε e / ((b : ℝ) + (h : ℝ))) := by ring
    exact (div_lt_iff₀ hh_real_pos).mpr (by linarith)

end TruthMines.Results.ShapleyNetworkDesignPoS
