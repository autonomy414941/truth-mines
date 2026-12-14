/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.BeltDiskQuotientAndKirbySlideInvariance

/-!
# Pillar XXII-C — Geometric Half-Edge Strand Orientations & Derived Crossing Signs

Addresses Early Draft Feedback #14 Risk 4 (geometric strand orientation & derived crossing signs):

1. **Geometric Half-Edge Strand Traversal (`vertexMatch`, `strandStep`, `StrandOrientation`)**:
   proves `(vertexMatch D)² = id` unconditionally on `Fin m × Bool`, defines half-edge strand
   traversal `strandStep D : Equiv.Perm (Fin m × Bool)`, and derives crossing signs
   `O.derivedIsPositive : Fin n → Bool` directly from strand orientations.
2. **Automatic Reidemeister I±, II, Hopf & Trefoil Sign Laws**:
   proves every `StrandOrientation` automatically forces `r1RightCurl ↦ true`, `r1LeftCurl ↦ false`,
   `r2BigonPoke ↦ opposite signs`, `hopfLinkDiagram ↦ (+, +)` or `(-, -)` (`2·lk = ±2`), and
   `trefoilKnotDiagram ↦ (+, +, +)` (`writhe = +3`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section GeometricStrandOrientation

private def findFin : {n : ℕ} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | _ + 1, p => if p 0 then some 0 else (findFin (fun i => p i.succ)).map Fin.succ

private theorem findFin_some : ∀ {n : ℕ} {p : Fin n → Bool} {i : Fin n},
    findFin p = some i → p i = true
  | 0, _, _, h => by unfold findFin at h; cases h
  | _ + 1, p, i, h => by
      unfold findFin at h; split_ifs at h with h0
      · cases h; exact h0
      · rcases Option.map_eq_some_iff.mp h with ⟨j, hj, rfl⟩
        exact @findFin_some _ (fun k => p k.succ) j hj

private theorem findFin_none {n : ℕ} : ∀ {p : Fin n → Bool},
    findFin p = none → ∀ i : Fin n, p i = false := by
  induction n with
  | zero => intro _ _ i; exact Fin.elim0 i
  | succ n ih =>
      intro p h i
      dsimp only [findFin] at h
      cases h0 : p 0
      · simp [h0] at h
        exact Fin.cases h0 (fun j => ih h j) i
      · simp [h0] at h

/-- Computable lookup of the opposite crossing dart paired with `d` in `D` (if any). -/
def crossingPartner {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d : Fin m) : Option (Fin m) :=
  match findFin (fun i : Fin n => (d == D.dartA i) || (d == D.dartB i)) with
  | none => none
  | some i => some (if d = D.dartA i then D.dartB i else D.dartA i)

theorem crossingPartner_dartA {n m : ℕ} (D : CheckerboardLinkDiagram n m) (i : Fin n) :
    crossingPartner D (D.dartA i) = some (D.dartB i) := by
  unfold crossingPartner
  cases hf : findFin (fun j : Fin n => (D.dartA i == D.dartA j) || (D.dartA i == D.dartB j)) with
  | none =>
      have hn := findFin_none hf i
      simp at hn
  | some j =>
      have hs := findFin_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      have hji : j = i := by
        by_contra hne
        have hd := D.disjoint_crossings (Ne.symm hne)
        rcases hs with h1 | h2
        · exact hd.1 h1
        · exact hd.2.1 h2
      subst hji; simp

theorem crossingPartner_dartB {n m : ℕ} (D : CheckerboardLinkDiagram n m) (i : Fin n) :
    crossingPartner D (D.dartB i) = some (D.dartA i) := by
  unfold crossingPartner
  cases hf : findFin (fun j : Fin n => (D.dartB i == D.dartA j) || (D.dartB i == D.dartB j)) with
  | none =>
      have hn := findFin_none hf i
      simp at hn
  | some j =>
      have hs := findFin_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      have hji : j = i := by
        by_contra hne
        have hd := D.disjoint_crossings (Ne.symm hne)
        rcases hs with h1 | h2
        · exact hd.2.2.1 h1
        · exact hd.2.2.2 h2
      subst hji; simp [(D.dart_ne j).symm]

theorem crossingPartner_eq_none {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d : Fin m)
    (hd : IsCrossingFreeDart D d) : crossingPartner D d = none := by
  unfold crossingPartner
  cases hf : findFin (fun j : Fin n => (d == D.dartA j) || (d == D.dartB j)) with
  | none => rfl
  | some j =>
      have hs := findFin_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with h1 | h2
      · exact ((hd j).1 h1.symm).elim
      · exact ((hd j).2 h2.symm).elim

theorem crossingPartner_symm {n m : ℕ} (D : CheckerboardLinkDiagram n m) {d d' : Fin m}
    (h : crossingPartner D d = some d') : crossingPartner D d' = some d := by
  unfold crossingPartner at h
  cases hf : findFin (fun j : Fin n => (d == D.dartA j) || (d == D.dartB j)) with
  | none => rw [hf] at h; cases h
  | some i =>
      rw [hf] at h
      have hs := findFin_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hs
      simp only [Option.some.injEq] at h
      by_cases hdA : d = D.dartA i
      · simp only [hdA, ↓reduceIte] at h; subst h; subst hdA; exact crossingPartner_dartB D i
      · have hdB : d = D.dartB i := hs.resolve_left hdA
        simp only [hdA, ↓reduceIte] at h; subst h; subst hdB; exact crossingPartner_dartA D i

/-- Reverses the two half-edges `(d, true)` (tail) and `(d, false)` (head) of dart `d`. -/
def edgeFlip {m : ℕ} (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

theorem edgeFlip_involutive {m : ℕ} : Function.Involutive (@edgeFlip m) := by
  rintro ⟨d, b⟩; cases b <;> rfl

/-- Straight-through crossing / smoothing-junction half-edge matching on `Fin m × Bool`:
around crossing `i = (a, b)`, the 4 incident half-edges in cyclic order are
`[(a, false), (P a, true), (b, false), (P b, true)]`, so straight-through link strands pair
`(a, false) ↔ (b, false)` and `(P a, true) ↔ (P b, true)`. -/
def vertexMatch {n m : ℕ} (D : CheckerboardLinkDiagram n m) : Fin m × Bool → Fin m × Bool
  | (d, false) =>
      match crossingPartner D d with
      | some d' => (d', false)
      | none => (D.basePerm d, true)
  | (e, true) =>
      let d := D.basePerm.symm e
      match crossingPartner D d with
      | some d' => (D.basePerm d', true)
      | none => (d, false)

/-- `(vertexMatch D)² = id` holds unconditionally for every `CheckerboardLinkDiagram`. -/
theorem vertexMatch_involutive {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    Function.Involutive (vertexMatch D) := by
  rintro ⟨x, b⟩
  cases b
  · dsimp [vertexMatch]
    cases hc : crossingPartner D x with
    | none => dsimp [vertexMatch]; simp [hc]
    | some d' => dsimp [vertexMatch]; rw [crossingPartner_symm D hc]
  · dsimp [vertexMatch]
    cases hc : crossingPartner D (D.basePerm.symm x) with
    | none => dsimp [vertexMatch]; simp [hc]
    | some d' =>
        have hsym := crossingPartner_symm D hc
        dsimp [vertexMatch]
        simp only [Equiv.symm_apply_apply, hsym, Equiv.apply_symm_apply]

/-- Directed half-edge strand step permutation `vertexMatch D ∘ edgeFlip` on `Fin m × Bool`. -/
def strandStep {n m : ℕ} (D : CheckerboardLinkDiagram n m) : Equiv.Perm (Fin m × Bool) where
  toFun p := vertexMatch D (edgeFlip p)
  invFun p := edgeFlip (vertexMatch D p)
  left_inv p := by dsimp; rw [vertexMatch_involutive D, edgeFlip_involutive]
  right_inv p := by dsimp; rw [edgeFlip_involutive, vertexMatch_involutive D]

theorem strandStep_true {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d : Fin m) :
    strandStep D (d, true) =
      match crossingPartner D d with
      | some d' => (d', false)
      | none => (D.basePerm d, true) := rfl

theorem strandStep_false {n m : ℕ} (D : CheckerboardLinkDiagram n m) (e : Fin m) :
    strandStep D (e, false) =
      match crossingPartner D (D.basePerm.symm e) with
      | some d' => (D.basePerm d', true)
      | none => (D.basePerm.symm e, false) := rfl

/-- Consistent geometric orientation of all link strands of `D`:
invariant along `strandStep D` and negated across `edgeFlip`. -/
structure StrandOrientation {n m : ℕ} (D : CheckerboardLinkDiagram n m) where
  orient : Fin m × Bool → Bool
  orient_step : ∀ p, orient (strandStep D p) = orient p
  orient_flip : ∀ p, orient (edgeFlip p) = !orient p

/-- Crossing sign of crossing `i` derived geometrically from a `StrandOrientation` on `D`. -/
def StrandOrientation.derivedIsPositive {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (i : Fin n) : Bool :=
  O.orient (D.dartA i, false) != O.orient (D.basePerm (D.dartA i), true)

/-- Compiles `(D, O)` into an `OrientedCheckerboardLinkDiagram` using geometrically derived signs. -/
def StrandOrientation.toOrientedDiagram {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) : OrientedCheckerboardLinkDiagram n m :=
  ⟨D, O.derivedIsPositive⟩

/-- Derived crossing sign is invariant under swapping `dartA i` and `dartB i`. -/
theorem StrandOrientation.derivedIsPositive_symm_dartAB {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (i : Fin n) :
    O.derivedIsPositive i =
      (O.orient (D.dartB i, false) != O.orient (D.basePerm (D.dartB i), true)) := by
  have h1 : strandStep D (D.dartA i, true) = (D.dartB i, false) := by
    rw [strandStep_true, crossingPartner_dartA]
  have h2 : strandStep D (D.basePerm (D.dartA i), false) = (D.basePerm (D.dartB i), true) := by
    rw [strandStep_false, Equiv.symm_apply_apply, crossingPartner_dartA]
  have ho1 : O.orient (D.dartB i, false) = !O.orient (D.dartA i, false) := by
    rw [← h1, O.orient_step]; simpa [edgeFlip] using O.orient_flip (D.dartA i, false)
  have ho2 : O.orient (D.basePerm (D.dartB i), true) = !O.orient (D.basePerm (D.dartA i), true) := by
    rw [← h2, O.orient_step]; simpa [edgeFlip] using O.orient_flip (D.basePerm (D.dartA i), true)
  dsimp [StrandOrientation.derivedIsPositive]; rw [ho1, ho2]
  cases O.orient (D.dartA i, false) <;> cases O.orient (D.basePerm (D.dartA i), true) <;> rfl

/-- **Automatic Positive Reidemeister I Sign Law**: every `StrandOrientation` on `D.r1RightCurl d₀ hd₀`
forces the curl crossing `Fin.last n` to have `derivedIsPositive = true`. -/
theorem derivedIsPositive_r1RightCurl {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀)
    (O : StrandOrientation (D.r1RightCurl d₀ hd₀)) :
    O.derivedIsPositive (Fin.last n) = true := by
  let D₁ := D.r1RightCurl d₀ hd₀
  have hA : D₁.dartA (Fin.last n) = d₀.castSucc := by simp [D₁, CheckerboardLinkDiagram.r1RightCurl]
  have hB : D₁.dartB (Fin.last n) = Fin.last m := by simp [D₁, CheckerboardLinkDiagram.r1RightCurl]
  have hPlast : D₁.basePerm (Fin.last m) = Fin.last m := by
    change liftFinPerm D.basePerm (Fin.last m) = Fin.last m; simp [liftFinPerm]
  have hPsym : D₁.basePerm.symm (Fin.last m) = Fin.last m :=
    (D₁.basePerm.symm_apply_eq).mpr hPlast.symm
  have hs1 : strandStep D₁ (d₀.castSucc, true) = (Fin.last m, false) := by
    rw [strandStep_true, ← hA, crossingPartner_dartA, hB]
  have hs2 : strandStep D₁ (Fin.last m, false) = (D₁.basePerm d₀.castSucc, true) := by
    rw [strandStep_false, hPsym, ← hB, crossingPartner_dartB, hA]
  have ho : O.orient (D₁.basePerm d₀.castSucc, true) = !O.orient (d₀.castSucc, false) := by
    rw [← hs2, O.orient_step, ← hs1, O.orient_step]
    simpa [edgeFlip] using O.orient_flip (d₀.castSucc, false)
  change (O.orient (D₁.dartA (Fin.last n), false) !=
    O.orient (D₁.basePerm (D₁.dartA (Fin.last n)), true)) = true
  rw [hA, ho]; cases O.orient (d₀.castSucc, false) <;> rfl

/-- **Automatic Negative Reidemeister I Sign Law**: every `StrandOrientation` on `D.r1LeftCurl d₀ hd₀`
forces the curl crossing `Fin.last n` to have `derivedIsPositive = false`. -/
theorem derivedIsPositive_r1LeftCurl {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀)
    (O : StrandOrientation (D.r1LeftCurl d₀ hd₀)) :
    O.derivedIsPositive (Fin.last n) = false := by
  let D₁ := D.r1LeftCurl d₀ hd₀
  have hA : D₁.dartA (Fin.last n) = d₀.castSucc := by
    simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl]
  have hB : D₁.dartB (Fin.last n) = Fin.last m := by
    simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl]
  have hPa : D₁.basePerm d₀.castSucc = Fin.last m := subdividePerm_apply_d0 D.basePerm d₀
  have hs1 : strandStep D₁ (d₀.castSucc, true) = (Fin.last m, false) := by
    rw [strandStep_true, ← hA, crossingPartner_dartA, hB]
  have ho : O.orient (Fin.last m, true) = O.orient (d₀.castSucc, false) := by
    have hfl : O.orient (Fin.last m, true) = !O.orient (Fin.last m, false) := by
      simpa [edgeFlip] using O.orient_flip (Fin.last m, false)
    rw [hfl, ← hs1, O.orient_step]
    have hfl2 : O.orient (d₀.castSucc, true) = !O.orient (d₀.castSucc, false) := by
      simpa [edgeFlip] using O.orient_flip (d₀.castSucc, false)
    rw [hfl2, Bool.not_not]
  change (O.orient (D₁.dartA (Fin.last n), false) !=
    O.orient (D₁.basePerm (D₁.dartA (Fin.last n)), true)) = false
  rw [hA, hPa, ho]; cases O.orient (d₀.castSucc, false) <;> rfl

/-- **Automatic Reidemeister II Opposite-Sign Law**: every `StrandOrientation` on
`D.r2BigonPoke a b hab ha hb` assigns opposite signs to the two bigon crossings. -/
theorem derivedIsPositive_r2BigonPoke_opposite {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (a b : Fin m) (hab : a ≠ b) (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (O : StrandOrientation (D.r2BigonPoke a b hab ha hb)) :
    O.derivedIsPositive (Fin.last (n + 1)) = !O.derivedIsPositive (Fin.last n).castSucc := by
  let D₂ := D.r2BigonPoke a b hab ha hb
  let c₁ : Fin (n + 2) := (Fin.last n).castSucc
  let c₂ : Fin (n + 2) := Fin.last (n + 1)
  let a' : Fin (m + 2) := a.castSucc.castSucc
  let b' : Fin (m + 2) := b.castSucc.castSucc
  let u : Fin (m + 2) := (Fin.last m).castSucc
  let v : Fin (m + 2) := Fin.last (m + 1)
  have hA1 : D₂.dartA c₁ = a' := by simp [D₂, c₁, a', CheckerboardLinkDiagram.r2BigonPoke]
  have hB1 : D₂.dartB c₁ = v := by simp [D₂, c₁, v, CheckerboardLinkDiagram.r2BigonPoke]
  have hA2 : D₂.dartA c₂ = b' := by simp [D₂, c₂, b', CheckerboardLinkDiagram.r2BigonPoke]
  have hB2 : D₂.dartB c₂ = u := by simp [D₂, c₂, u, CheckerboardLinkDiagram.r2BigonPoke]
  have hPb : D₂.basePerm b' = v := by
    dsimp [D₂, b', u, v, CheckerboardLinkDiagram.r2BigonPoke, subdividePerm]
    simp [liftFinPerm]
  have hPv : D₂.basePerm v = u := by
    have hv_ne_b : v ≠ b' := Ne.symm (Fin.castSucc_ne_last _)
    have hv_ne_u : v ≠ u := Ne.symm (Fin.castSucc_ne_last _)
    dsimp [D₂, b', u, v, CheckerboardLinkDiagram.r2BigonPoke, subdividePerm]
    rw [Equiv.swap_apply_of_ne_of_ne hv_ne_b hv_ne_u, Equiv.swap_apply_right]
    simp [liftFinPerm]
  have hPsym_u : D₂.basePerm.symm u = v := (D₂.basePerm.symm_apply_eq).mpr hPv.symm
  have hsA : strandStep D₂ (a', true) = (v, false) := by
    rw [strandStep_true, ← hA1, crossingPartner_dartA, hB1]
  have hsB1 : strandStep D₂ (b', true) = (u, false) := by
    rw [strandStep_true, ← hA2, crossingPartner_dartA, hB2]
  have hsB2 : strandStep D₂ (u, false) = (D₂.basePerm a', true) := by
    rw [strandStep_false, hPsym_u, ← hB1, crossingPartner_dartB, hA1]
  have hoPb : O.orient (D₂.basePerm b', true) = O.orient (a', false) := by
    rw [hPb]
    have h1 : O.orient (v, true) = !O.orient (v, false) := by simpa [edgeFlip] using O.orient_flip (v, false)
    have h2 : O.orient (a', true) = !O.orient (a', false) := by simpa [edgeFlip] using O.orient_flip (a', false)
    rw [h1, ← hsA, O.orient_step, h2, Bool.not_not]
  have hoPa : O.orient (D₂.basePerm a', true) = !O.orient (b', false) := by
    rw [← hsB2, O.orient_step, ← hsB1, O.orient_step]
    simpa [edgeFlip] using O.orient_flip (b', false)
  change (O.orient (D₂.dartA c₂, false) != O.orient (D₂.basePerm (D₂.dartA c₂), true)) =
    !(O.orient (D₂.dartA c₁, false) != O.orient (D₂.basePerm (D₂.dartA c₁), true))
  rw [hA1, hA2, hoPb, hoPa]
  cases O.orient (a', false) <;> cases O.orient (b', false) <;> rfl

/-- Helper constructing a `StrandOrientation` from a dart-tail orientation `f : Fin m → Bool`. -/
def mkStrandOrientationOfDart {n m : ℕ} (D : CheckerboardLinkDiagram n m) (f : Fin m → Bool)
    (hstep : ∀ p : Fin m × Bool,
      (if (strandStep D p).2 then f (strandStep D p).1 else !f (strandStep D p).1) =
        (if p.2 then f p.1 else !f p.1)) :
    StrandOrientation D where
  orient p := if p.2 then f p.1 else !f p.1
  orient_step := hstep
  orient_flip := by rintro ⟨d, b⟩; cases b <;> simp [edgeFlip]

/-- Undirected `k`-component coloring of the strands of `D`. -/
structure StrandComponentColoring {n m : ℕ} (D : CheckerboardLinkDiagram n m) (k : ℕ) where
  comp : Fin m → Fin k
  comp_step : ∀ p : Fin m × Bool, comp (strandStep D p).1 = comp p.1
  comp_surj : Function.Surjective comp

/-- Twice the geometrically derived linking number `2 · lk(c₁, c₂)` between distinct components `c₁, c₂`. -/
def twiceDerivedLinking {n m k : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (C : StrandComponentColoring D k) (c₁ c₂ : Fin k) : ℤ :=
  ∑ i : Fin n,
    if (C.comp (D.dartA i) = c₁ ∧ C.comp (D.basePerm (D.dartA i)) = c₂) ∨
       (C.comp (D.dartA i) = c₂ ∧ C.comp (D.basePerm (D.dartA i)) = c₁) then
      if O.derivedIsPositive i then (1 : ℤ) else -1
    else 0

/-- Every `StrandOrientation` on `hopfLinkDiagram` gives identical signs `(+, +)` or `(-, -)` to its two crossings. -/
theorem hopfLinkDiagram_derivedIsPositive_eq (O : StrandOrientation hopfLinkDiagram) :
    O.derivedIsPositive 0 = O.derivedIsPositive 1 := by
  have h0 : O.orient (0, true) = !O.orient (0, false) := by simpa [edgeFlip] using O.orient_flip (0, false)
  have h1 : O.orient (1, true) = !O.orient (1, false) := by simpa [edgeFlip] using O.orient_flip (1, false)
  dsimp [StrandOrientation.derivedIsPositive]
  have hP0 : hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 0) = 1 := by decide
  have hP1 : hopfLinkDiagram.basePerm (hopfLinkDiagram.dartA 1) = 0 := by decide
  have hA0 : hopfLinkDiagram.dartA 0 = 0 := rfl
  have hA1 : hopfLinkDiagram.dartA 1 = 1 := rfl
  rw [hP0, hP1, hA0, hA1, h0, h1]
  cases O.orient (0, false) <;> cases O.orient (1, false) <;> rfl

def hopfTwoComponents : StrandComponentColoring hopfLinkDiagram 2 where
  comp := ![0, 1, 0, 1]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩

def hopfPosStrandOrientation : StrandOrientation hopfLinkDiagram :=
  mkStrandOrientationOfDart hopfLinkDiagram ![true, true, false, false] (by decide)

def hopfNegStrandOrientation : StrandOrientation hopfLinkDiagram :=
  mkStrandOrientationOfDart hopfLinkDiagram ![true, false, false, true] (by decide)

theorem hopf_derivedLinking_pos_and_neg :
    twiceDerivedLinking hopfPosStrandOrientation hopfTwoComponents 0 1 = 2 ∧
      twiceDerivedLinking hopfNegStrandOrientation hopfTwoComponents 0 1 = -2 := by
  decide

/-- Every `StrandOrientation` on `trefoilKnotDiagram` forces all `3` crossings to be positive (`writhe = +3`). -/
theorem trefoilKnotDiagram_derivedIsPositive_all_true (O : StrandOrientation trefoilKnotDiagram) :
    (∀ i : Fin 3, O.derivedIsPositive i = true) ∧ O.toOrientedDiagram.writhe = 3 := by
  have hs0 : strandStep trefoilKnotDiagram (strandStep trefoilKnotDiagram (0, false)) = (1, false) := by decide
  have hs1 : strandStep trefoilKnotDiagram (strandStep trefoilKnotDiagram (1, false)) = (2, false) := by decide
  have hs2 : strandStep trefoilKnotDiagram (strandStep trefoilKnotDiagram (2, false)) = (0, false) := by decide
  have ho01 : O.orient (1, false) = O.orient (0, false) := by
    rw [← hs0, O.orient_step, O.orient_step]
  have ho12 : O.orient (2, false) = O.orient (1, false) := by
    rw [← hs1, O.orient_step, O.orient_step]
  have ho20 : O.orient (0, false) = O.orient (2, false) := by
    rw [← hs2, O.orient_step, O.orient_step]
  have hpos : ∀ i : Fin 3, O.derivedIsPositive i = true := by
    intro i; fin_cases i
    · have hf : O.orient (1, true) = !O.orient (1, false) := by simpa [edgeFlip] using O.orient_flip (1, false)
      change (O.orient (0, false) != O.orient (trefoilKnotDiagram.basePerm 0, true)) = true
      have hp : trefoilKnotDiagram.basePerm 0 = 1 := by decide
      rw [hp, hf, ho01]; cases O.orient (0, false) <;> rfl
    · have hf : O.orient (2, true) = !O.orient (2, false) := by simpa [edgeFlip] using O.orient_flip (2, false)
      change (O.orient (1, false) != O.orient (trefoilKnotDiagram.basePerm 1, true)) = true
      have hp : trefoilKnotDiagram.basePerm 1 = 2 := by decide
      rw [hp, hf, ho12]; cases O.orient (1, false) <;> rfl
    · have hf : O.orient (0, true) = !O.orient (0, false) := by simpa [edgeFlip] using O.orient_flip (0, false)
      change (O.orient (2, false) != O.orient (trefoilKnotDiagram.basePerm 2, true)) = true
      have hp : trefoilKnotDiagram.basePerm 2 = 0 := by decide
      rw [hp, hf, ho20]; cases O.orient (2, false) <;> rfl
  refine ⟨hpos, ?_⟩
  have heq : O.toOrientedDiagram = ⟨trefoilKnotDiagram, fun _ => true⟩ :=
    congrArg (OrientedCheckerboardLinkDiagram.mk trefoilKnotDiagram) (funext hpos)
  rw [heq]; decide

end GeometricStrandOrientation

end TruthMines.SmoothPoincare4D
