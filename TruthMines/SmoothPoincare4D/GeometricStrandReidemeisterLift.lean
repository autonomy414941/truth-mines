/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.GeometricStrandOrientationAndLinking
import TruthMines.SmoothPoincare4D.WritheNormalizedZGradedKhovanov

/-!
# Geometric `StrandOrientation` Reidemeister I± & II Lifts and `0`-Shift `ℤ`-Graded Invariance
Compact micro-module (~370 lines) constructing rule-based `StrandOrientation` characterization
(`StrandOrientation.mkOfRules`), canonical `StrandOrientation` bijections across `r1RightCurl`,
`r1LeftCurl`, and `r2BigonPoke` (covering both `(+, -)` and `(-, +)` bigons), and `0`-shift
`ℤ`-graded Reidemeister I+, I-, and II equivalences with zero manual `Bool` crossing-sign vectors.
(Reidemeister III strand-orientation transfer and the unified R1–R3 summary follow in
`GeometricStrandReidemeister3Lift.lean`.)
-/
namespace TruthMines.SmoothPoincare4D
noncomputable section
universe u

/-! ## Section 1: Rule-Based `StrandOrientation` Constructor & `subdividePerm` Evaluations -/
@[ext]
theorem StrandOrientation.ext {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    {O₁ O₂ : StrandOrientation E} (h : O₁.orient = O₂.orient) : O₁ = O₂ := by
  cases O₁; cases O₂; cases h; rfl
theorem StrandOrientation.orient_not {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    (O : StrandOrientation E) (d : Fin m) (b : Bool) :
    O.orient (d, !b) = !O.orient (d, b) :=
  O.orient_flip (d, b)
theorem StrandOrientation.orient_free {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    (O : StrandOrientation E) (d : Fin m) (hd : IsCrossingFreeDart E d) :
    O.orient (E.basePerm d, true) = O.orient (d, true) := by
  have h := O.orient_step (d, true)
  rwa [strandStep_true, crossingPartner_eq_none E d hd] at h
theorem StrandOrientation.orient_crossA {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    (O : StrandOrientation E) (i : Fin n) :
    O.orient (E.dartB i, false) = O.orient (E.dartA i, true) := by
  have h := O.orient_step (E.dartA i, true)
  rwa [strandStep_true, crossingPartner_dartA] at h
theorem StrandOrientation.orient_crossB {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    (O : StrandOrientation E) (i : Fin n) :
    O.orient (E.dartA i, false) = O.orient (E.dartB i, true) := by
  have h := O.orient_step (E.dartB i, true)
  rwa [strandStep_true, crossingPartner_dartB] at h
theorem StrandOrientation.orient_crossP {n m : ℕ} {E : CheckerboardLinkDiagram n m}
    (O : StrandOrientation E) (i : Fin n) :
    O.orient (E.basePerm (E.dartB i), true) = O.orient (E.basePerm (E.dartA i), false) := by
  have h := O.orient_step (E.basePerm (E.dartA i), false)
  rwa [strandStep_false, Equiv.symm_apply_apply, crossingPartner_dartA] at h
private theorem dart_cases {n m : ℕ} (E : CheckerboardLinkDiagram n m) (d : Fin m) :
    (∃ i : Fin n, d = E.dartA i) ∨ (∃ i : Fin n, d = E.dartB i) ∨ IsCrossingFreeDart E d := by
  by_cases hA : ∃ i : Fin n, d = E.dartA i
  · exact Or.inl hA
  · by_cases hB : ∃ i : Fin n, d = E.dartB i
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr fun i => ⟨fun h => hA ⟨i, h.symm⟩, fun h => hB ⟨i, h.symm⟩⟩)

/-- Construct a `StrandOrientation E` from half-edge negation, crossing-free `basePerm` transport,
and straight-through crossing rules at `E.dartA i` and `E.basePerm (E.dartA i)`. -/
def StrandOrientation.mkOfRules {n m : ℕ} (E : CheckerboardLinkDiagram n m)
    (orient : Fin m × Bool → Bool)
    (hflip : ∀ (d : Fin m) (b : Bool), orient (d, !b) = !orient (d, b))
    (hfree : ∀ d : Fin m, IsCrossingFreeDart E d → orient (E.basePerm d, true) = orient (d, true))
    (hcrossA : ∀ i : Fin n, orient (E.dartB i, false) = orient (E.dartA i, true))
    (hcrossP : ∀ i : Fin n,
      orient (E.basePerm (E.dartB i), true) = orient (E.basePerm (E.dartA i), false)) :
    StrandOrientation E where
  orient := orient
  orient_flip p := hflip p.1 p.2
  orient_step := by
    rintro ⟨x, dir⟩
    have hnot : ∀ d, orient (d, false) = !orient (d, true) := fun d => hflip d true
    cases dir
    · obtain ⟨d, rfl⟩ := E.basePerm.surjective x
      rw [strandStep_false, Equiv.symm_apply_apply]
      rcases dart_cases E d with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hd
      · rw [crossingPartner_dartA]; exact hcrossP i
      · rw [crossingPartner_dartB]
        have hp := hcrossP i
        rw [hnot] at hp ⊢; rw [hp, Bool.not_not]
      · rw [crossingPartner_eq_none E d hd, hnot, hnot, hfree d hd]
    · rw [strandStep_true]
      rcases dart_cases E x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hx
      · rw [crossingPartner_dartA]; exact hcrossA i
      · rw [crossingPartner_dartB]
        have ha := hcrossA i
        rw [hnot] at ha ⊢; rw [← ha, Bool.not_not]
      · rw [crossingPartner_eq_none E x hx]; exact hfree x hx
theorem subdividePerm_apply_last {m : ℕ} (π : Equiv.Perm (Fin m)) (d₀ : Fin m) :
    subdividePerm π d₀ (Fin.last m) = (π d₀).castSucc := by
  dsimp [subdividePerm]; rw [Equiv.swap_apply_right, liftFinPerm_castSucc]
theorem subdividePerm_apply_castSucc_of_ne {m : ℕ} (π : Equiv.Perm (Fin m)) {d₀ x : Fin m}
    (hx : x ≠ d₀) :
    subdividePerm π d₀ x.castSucc = (π x).castSucc := by
  dsimp [subdividePerm]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr hx) (Fin.castSucc_ne_last x),
    liftFinPerm_castSucc]
def shiftZNatCongrEquiv {R : Type u} [CommRing R]
    (C : NatCochainComplex R) {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    ZChainHomotopyEquiv (C.shiftZ n₁) (C.shiftZ n₂) :=
  hn ▸ (NatChainHomotopyEquiv.refl C).toZShift n₁

/-! ## Section 2: Canonical `StrandOrientation` Equivalences Across `r1RightCurl` & `r1LeftCurl` -/
private def r1OrientFun {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d₀ : Fin m) : Fin (m + 1) × Bool → Bool :=
  fun p => Fin.lastCases (O.orient (d₀, !p.2)) (fun x => O.orient (x, p.2)) p.1

/-- Canonical lift of `O : StrandOrientation D` across `D.r1RightCurl d₀ hd₀`. -/
def StrandOrientation.liftR1RightCurl {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    StrandOrientation (D.r1RightCurl d₀ hd₀) :=
  let D₁ := D.r1RightCurl d₀ hd₀
  StrandOrientation.mkOfRules D₁ (r1OrientFun O d₀)
    (fun d b => by refine Fin.lastCases ?_ (fun x => ?_) d <;> simp [r1OrientFun, O.orient_not])
    (fun d => Fin.lastCases
      (fun hd => False.elim ((hd (Fin.last n)).2
        (by simp [D₁, CheckerboardLinkDiagram.r1RightCurl])))
      (fun x hd => by
        have hxf : IsCrossingFreeDart D x := fun i =>
          ⟨fun h => (hd i.castSucc).1 (by simp [D₁, CheckerboardLinkDiagram.r1RightCurl, h]),
           fun h => (hd i.castSucc).2 (by simp [D₁, CheckerboardLinkDiagram.r1RightCurl, h])⟩
        simpa [D₁, CheckerboardLinkDiagram.r1RightCurl, liftFinPerm_castSucc, r1OrientFun] using
          O.orient_free x hxf) d)
    (fun k => Fin.lastCases
      (by simp [D₁, CheckerboardLinkDiagram.r1RightCurl, r1OrientFun])
      (fun i => by simp [D₁, CheckerboardLinkDiagram.r1RightCurl, r1OrientFun, O.orient_crossA i]) k)
    (fun k => Fin.lastCases
      (by
        simp only [D₁, CheckerboardLinkDiagram.r1RightCurl, Fin.lastCases_last,
          liftFinPerm_last, liftFinPerm_castSucc, r1OrientFun, Fin.lastCases_castSucc, Bool.not_true]
        rw [show O.orient (d₀, false) = !O.orient (d₀, true) from O.orient_not d₀ true,
            show O.orient (D.basePerm d₀, false) = !O.orient (D.basePerm d₀, true) from
              O.orient_not (D.basePerm d₀) true, O.orient_free d₀ hd₀])
      (fun i => by
        simpa [D₁, CheckerboardLinkDiagram.r1RightCurl, liftFinPerm_castSucc, r1OrientFun] using
          O.orient_crossP i) k)

/-- Canonical lift of `O : StrandOrientation D` across `D.r1LeftCurl d₀ hd₀`. -/
def StrandOrientation.liftR1LeftCurl {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    StrandOrientation (D.r1LeftCurl d₀ hd₀) :=
  let D₁ := D.r1LeftCurl d₀ hd₀
  StrandOrientation.mkOfRules D₁ (r1OrientFun O d₀)
    (fun d b => by refine Fin.lastCases ?_ (fun x => ?_) d <;> simp [r1OrientFun, O.orient_not])
    (fun d => Fin.lastCases
      (fun hd => False.elim ((hd (Fin.last n)).2
        (by simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl])))
      (fun x hd => by
        have hne : x ≠ d₀ := fun h => (hd (Fin.last n)).1 (by
          subst h; simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl])
        have hxf : IsCrossingFreeDart D x := fun i =>
          ⟨fun h => (hd i.castSucc).1
             (by simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl, h]),
           fun h => (hd i.castSucc).2
             (by simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl, h])⟩
        simpa [D₁, CheckerboardLinkDiagram.r1LeftCurl,
          subdividePerm_apply_castSucc_of_ne D.basePerm hne, r1OrientFun] using O.orient_free x hxf) d)
    (fun k => Fin.lastCases
      (by simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl, r1OrientFun])
      (fun i => by simp [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
        r1OrientFun, O.orient_crossA i]) k)
    (fun k => Fin.lastCases
      (by
        simpa [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
          subdividePerm_apply_last, subdividePerm_apply_d0, r1OrientFun] using O.orient_free d₀ hd₀)
      (fun i => by
        have hB := subdividePerm_apply_castSucc_of_ne D.basePerm (hd₀ i).2
        have hA := subdividePerm_apply_castSucc_of_ne D.basePerm (hd₀ i).1
        simpa [D₁, CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
          hB, hA, r1OrientFun] using O.orient_crossP i) k)

/-- Canonical `StrandOrientation` bijection across `D.r1RightCurl d₀ hd₀`. -/
def strandOrientationEquiv_r1RightCurl {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    StrandOrientation D ≃ StrandOrientation (D.r1RightCurl d₀ hd₀) where
  toFun O := O.liftR1RightCurl d₀ hd₀
  invFun O₁ :=
    StrandOrientation.mkOfRules D (fun p => O₁.orient (p.1.castSucc, p.2))
      (fun d b => O₁.orient_not d.castSucc b)
      (fun d hd => by
        by_cases h : d = d₀
        · subst h
          have hp := O₁.orient_crossP (Fin.last n)
          have ha := O₁.orient_crossA (Fin.last n)
          simp only [CheckerboardLinkDiagram.r1RightCurl, Fin.lastCases_last,
            liftFinPerm_last, liftFinPerm_castSucc] at hp ha
          rw [show O₁.orient (Fin.last m, true) = !O₁.orient (Fin.last m, false) from
                O₁.orient_not (Fin.last m) false, ha,
              show O₁.orient ((D.basePerm d).castSucc, false) =
                !O₁.orient ((D.basePerm d).castSucc, true) from
                O₁.orient_not (D.basePerm d).castSucc true] at hp
          exact Bool.not_inj hp.symm
        · have hdf : IsCrossingFreeDart (D.r1RightCurl d₀ hd₀) d.castSucc := fun k =>
            Fin.lastCases
              (by simp [CheckerboardLinkDiagram.r1RightCurl, Ne.symm h,
                (Fin.castSucc_ne_last d).symm])
              (fun i => by simp [CheckerboardLinkDiagram.r1RightCurl, (hd i).1, (hd i).2]) k
          simpa [CheckerboardLinkDiagram.r1RightCurl, liftFinPerm_castSucc] using
            O₁.orient_free d.castSucc hdf)
      (fun i => by simpa [CheckerboardLinkDiagram.r1RightCurl] using O₁.orient_crossA i.castSucc)
      (fun i => by
        simpa [CheckerboardLinkDiagram.r1RightCurl, liftFinPerm_castSucc] using
          O₁.orient_crossP i.castSucc)
  left_inv O := by
    ext ⟨d, b⟩; simp [StrandOrientation.liftR1RightCurl, StrandOrientation.mkOfRules, r1OrientFun]
  right_inv O₁ := by
    ext ⟨d, b⟩
    refine Fin.lastCases ?_ (fun x => ?_) d
    · have ha := O₁.orient_crossA (Fin.last n)
      simp only [CheckerboardLinkDiagram.r1RightCurl, Fin.lastCases_last] at ha
      cases b
      · simpa [StrandOrientation.liftR1RightCurl, StrandOrientation.mkOfRules, r1OrientFun] using ha.symm
      · rw [show O₁.orient (Fin.last m, true) = !O₁.orient (Fin.last m, false) from
              O₁.orient_not (Fin.last m) false, ha]
        rw [← O₁.orient_not d₀.castSucc true]
        simp [StrandOrientation.liftR1RightCurl, StrandOrientation.mkOfRules, r1OrientFun]
    · simp [StrandOrientation.liftR1RightCurl, StrandOrientation.mkOfRules, r1OrientFun]

/-- Canonical `StrandOrientation` bijection across `D.r1LeftCurl d₀ hd₀`. -/
def strandOrientationEquiv_r1LeftCurl {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    StrandOrientation D ≃ StrandOrientation (D.r1LeftCurl d₀ hd₀) where
  toFun O := O.liftR1LeftCurl d₀ hd₀
  invFun O₁ :=
    StrandOrientation.mkOfRules D (fun p => O₁.orient (p.1.castSucc, p.2))
      (fun d b => O₁.orient_not d.castSucc b)
      (fun d hd => by
        by_cases h : d = d₀
        · subst h
          have hp := O₁.orient_crossP (Fin.last n)
          have ha := O₁.orient_crossA (Fin.last n)
          simp only [CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
            Fin.lastCases_last, subdividePerm_apply_last, subdividePerm_apply_d0] at hp ha
          exact hp.trans ha
        · have hdf : IsCrossingFreeDart (D.r1LeftCurl d₀ hd₀) d.castSucc := fun k =>
            Fin.lastCases
              (by simp [CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
                Ne.symm h, (Fin.castSucc_ne_last d).symm])
              (fun i => by simp [CheckerboardLinkDiagram.r1LeftCurl,
                CheckerboardLinkDiagram.r1RightCurl, (hd i).1, (hd i).2]) k
          simpa [CheckerboardLinkDiagram.r1LeftCurl,
            subdividePerm_apply_castSucc_of_ne D.basePerm h] using O₁.orient_free d.castSucc hdf)
      (fun i => by
        simpa [CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl] using
          O₁.orient_crossA i.castSucc)
      (fun i => by
        have hP := O₁.orient_crossP i.castSucc
        simpa [CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
          subdividePerm_apply_castSucc_of_ne D.basePerm (hd₀ i).1,
          subdividePerm_apply_castSucc_of_ne D.basePerm (hd₀ i).2] using hP)
  left_inv O := by
    ext ⟨d, b⟩; simp [StrandOrientation.liftR1LeftCurl, StrandOrientation.mkOfRules, r1OrientFun]
  right_inv O₁ := by
    ext ⟨d, b⟩
    refine Fin.lastCases ?_ (fun x => ?_) d
    · have ha := O₁.orient_crossA (Fin.last n)
      simp only [CheckerboardLinkDiagram.r1LeftCurl, CheckerboardLinkDiagram.r1RightCurl,
        Fin.lastCases_last] at ha
      cases b
      · simpa [StrandOrientation.liftR1LeftCurl, StrandOrientation.mkOfRules, r1OrientFun] using ha.symm
      · rw [show O₁.orient (Fin.last m, true) = !O₁.orient (Fin.last m, false) from
              O₁.orient_not (Fin.last m) false, ha]
        rw [← O₁.orient_not d₀.castSucc true]
        simp [StrandOrientation.liftR1LeftCurl, StrandOrientation.mkOfRules, r1OrientFun]
    · simp [StrandOrientation.liftR1LeftCurl, StrandOrientation.mkOfRules, r1OrientFun]
theorem liftR1RightCurl_toOrientedDiagram_eq {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (O.liftR1RightCurl d₀ hd₀).toOrientedDiagram = (O.toOrientedDiagram).orientedR1Pos d₀ hd₀ := by
  dsimp [StrandOrientation.toOrientedDiagram, OrientedCheckerboardLinkDiagram.orientedR1Pos]
  congr 1; funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [snocVertex_last]; exact derivedIsPositive_r1RightCurl D d₀ hd₀ _
  · rw [snocVertex_castSucc]
    simp [StrandOrientation.derivedIsPositive, StrandOrientation.liftR1RightCurl,
      StrandOrientation.mkOfRules, r1OrientFun, CheckerboardLinkDiagram.r1RightCurl,
      liftFinPerm_castSucc]
theorem liftR1LeftCurl_toOrientedDiagram_eq {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    (O.liftR1LeftCurl d₀ hd₀).toOrientedDiagram = (O.toOrientedDiagram).orientedR1Neg d₀ hd₀ := by
  dsimp [StrandOrientation.toOrientedDiagram, OrientedCheckerboardLinkDiagram.orientedR1Neg]
  congr 1; funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [snocVertex_last]; exact derivedIsPositive_r1LeftCurl D d₀ hd₀ _
  · rw [snocVertex_castSucc]
    have hA := subdividePerm_apply_castSucc_of_ne D.basePerm (hd₀ i).1
    simp [StrandOrientation.derivedIsPositive, StrandOrientation.liftR1LeftCurl,
      StrandOrientation.mkOfRules, r1OrientFun, CheckerboardLinkDiagram.r1LeftCurl,
      CheckerboardLinkDiagram.r1RightCurl, hA]

/-! ## Section 3: Forward `StrandOrientation` Lift Across `r2BigonPoke` & R1±/R2 `ℤ`-Equivalences -/
private def r2OrientFun {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m) : Fin (m + 2) × Bool → Bool :=
  fun p => Fin.lastCases (O.orient (a, !p.2))
    (Fin.lastCases (O.orient (b, !p.2)) (fun x => O.orient (x, p.2))) p.1
private theorem r2BigonPoke_basePerm_eval {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (a b : Fin m) (hab : a ≠ b) (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    let D₂ := D.r2BigonPoke a b hab ha hb
    D₂.basePerm a.castSucc.castSucc = (D.basePerm b).castSucc.castSucc ∧
    D₂.basePerm b.castSucc.castSucc = Fin.last (m + 1) ∧
    D₂.basePerm (Fin.last m).castSucc = (D.basePerm a).castSucc.castSucc ∧
    D₂.basePerm (Fin.last (m + 1)) = (Fin.last m).castSucc ∧
    (∀ x : Fin m, x ≠ a → x ≠ b →
      D₂.basePerm x.castSucc.castSucc = (D.basePerm x).castSucc.castSucc) := by
  have hab2 : a.castSucc.castSucc ≠ b.castSucc.castSucc :=
    Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr hab)
  refine ⟨?_, ?_, ?_, ?_, fun x hxa hxb => ?_⟩
  · dsimp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [Equiv.swap_apply_of_ne_of_ne hab2 (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last a)),
      subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last a), liftFinPerm_castSucc]
    simp [Equiv.swap_apply_left]
  · dsimp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [Equiv.swap_apply_left, subdividePerm_apply_d0]
  · dsimp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [Equiv.swap_apply_right,
      subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last b), liftFinPerm_castSucc]
    simp [Equiv.swap_apply_right]
  · dsimp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm,
      subdividePerm_apply_last, liftFinPerm_last]
  · dsimp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr hxb))
        (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last x)),
      subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last x), liftFinPerm_castSucc]
    simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Canonical lift of `O : StrandOrientation D` across `D.r2BigonPoke a b hab ha hb`. -/
def StrandOrientation.liftR2BigonPoke {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    StrandOrientation (D.r2BigonPoke a b hab ha hb) :=
  let D₂ := D.r2BigonPoke a b hab ha hb
  have hP := r2BigonPoke_basePerm_eval D a b hab ha hb
  StrandOrientation.mkOfRules D₂ (r2OrientFun O a b)
    (fun d β => by
      refine Fin.lastCases ?_ (fun y => Fin.lastCases ?_ (fun x => ?_) y) d <;>
        simp [r2OrientFun, O.orient_not])
    (fun d => Fin.lastCases
      (fun hd => False.elim ((hd (Fin.last n).castSucc).2
        (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke])))
      (fun y => Fin.lastCases
        (fun hd => False.elim ((hd (Fin.last (n + 1))).2
          (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke])))
        (fun x hd => by
          have hxa : x ≠ a := fun h => (hd (Fin.last n).castSucc).1
            (by subst h; simp [D₂, CheckerboardLinkDiagram.r2BigonPoke])
          have hxb : x ≠ b := fun h => (hd (Fin.last (n + 1))).1
            (by subst h; simp [D₂, CheckerboardLinkDiagram.r2BigonPoke])
          have hxf : IsCrossingFreeDart D x := fun i =>
            ⟨fun h => (hd i.castSucc.castSucc).1
               (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke, h]),
             fun h => (hd i.castSucc.castSucc).2
               (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke, h])⟩
          have hPx : D₂.basePerm x.castSucc.castSucc = (D.basePerm x).castSucc.castSucc := hP.2.2.2.2 x hxa hxb
          simpa [hPx, r2OrientFun] using O.orient_free x hxf) y) d)
    (fun k => Fin.lastCases
      (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke, r2OrientFun])
      (fun j => Fin.lastCases
        (by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke, r2OrientFun])
        (fun i => by simp [D₂, CheckerboardLinkDiagram.r2BigonPoke, r2OrientFun, O.orient_crossA i])
        j) k)
    (fun k => Fin.lastCases
      (by
        simp only [D₂, CheckerboardLinkDiagram.r2BigonPoke, Fin.lastCases_last] at hP ⊢
        simpa [hP.2.2.1, hP.2.1, r2OrientFun] using O.orient_free a ha)
      (fun j => Fin.lastCases
        (by
          simp only [D₂, CheckerboardLinkDiagram.r2BigonPoke, Fin.lastCases_castSucc,
            Fin.lastCases_last] at hP ⊢
          rw [hP.2.2.2.1, hP.1]
          simp only [r2OrientFun, Fin.lastCases_castSucc, Fin.lastCases_last, Bool.not_true]
          rw [show O.orient (b, false) = !O.orient (b, true) from O.orient_not b true,
              show O.orient (D.basePerm b, false) = !O.orient (D.basePerm b, true) from
                O.orient_not (D.basePerm b) true, O.orient_free b hb])
        (fun i => by
          simp only [D₂, CheckerboardLinkDiagram.r2BigonPoke, Fin.lastCases_castSucc] at hP ⊢
          simpa [hP.2.2.2.2 _ (ha i).2 (hb i).2, hP.2.2.2.2 _ (ha i).1 (hb i).1,
            r2OrientFun] using O.orient_crossP i) j) k)
theorem negCount_liftR2BigonPoke {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    (O.liftR2BigonPoke a b hab ha hb).toOrientedDiagram.negCount =
      O.toOrientedDiagram.negCount + 1 := by
  let O₂ := O.liftR2BigonPoke a b hab ha hb
  have hP := r2BigonPoke_basePerm_eval D a b hab ha hb
  have hopp := derivedIsPositive_r2BigonPoke_opposite D a b hab ha hb O₂
  have hbg : ∀ i : Fin n, O₂.derivedIsPositive i.castSucc.castSucc = O.derivedIsPositive i := by
    intro i
    dsimp [StrandOrientation.derivedIsPositive]
    have hA : (D.r2BigonPoke a b hab ha hb).dartA i.castSucc.castSucc =
        (D.dartA i).castSucc.castSucc := by simp [CheckerboardLinkDiagram.r2BigonPoke]
    rw [hA, hP.2.2.2.2 _ (ha i).1 (hb i).1]
    simp [O₂, StrandOrientation.liftR2BigonPoke, StrandOrientation.mkOfRules, r2OrientFun]
  dsimp [OrientedCheckerboardLinkDiagram.negCount, StrandOrientation.toOrientedDiagram]
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  change ((∑ i : Fin n, if O₂.derivedIsPositive i.castSucc.castSucc = false then 1 else 0) +
      (if O₂.derivedIsPositive (Fin.last n).castSucc = false then 1 else 0)) +
      (if O₂.derivedIsPositive (Fin.last (n + 1)) = false then 1 else 0) =
    (∑ i : Fin n, if O.derivedIsPositive i = false then 1 else 0) + 1
  simp only [hbg, hopp]
  cases O₂.derivedIsPositive (Fin.last n).castSucc <;> simp

/-- Purely geometric `0`-shift `ℤ`-graded Reidemeister I+ equivalence from `O : StrandOrientation D`. -/
def geometricR1RightCurl_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    ZChainHomotopyEquiv
      (((O.liftR1RightCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t)
      ((O.toOrientedDiagram).toZKhovanovComplex R h t) :=
  liftR1RightCurl_toOrientedDiagram_eq O d₀ hd₀ ▸
    orientedR1Pos_zChainHomotopyEquiv R h t O.toOrientedDiagram d₀ hd₀

/-- Purely geometric `0`-shift `ℤ`-graded Reidemeister I- equivalence from `O : StrandOrientation D`. -/
def geometricR1LeftCurl_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) :
    ZChainHomotopyEquiv
      (((O.liftR1LeftCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t)
      ((O.toOrientedDiagram).toZKhovanovComplex R h t) :=
  liftR1LeftCurl_toOrientedDiagram_eq O d₀ hd₀ ▸
    orientedR1Neg_zChainHomotopyEquiv R h t O.toOrientedDiagram d₀ hd₀

/-- Purely geometric `0`-shift `ℤ`-graded Reidemeister II equivalence from `O : StrandOrientation D`
(covering both `(+, -)` and `(-, +)` bigon crossing pairs with zero manual sign input). -/
def geometricR2BigonPoke_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
    (a b : Fin m) (hab : a ≠ b) (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) :
    ZChainHomotopyEquiv
      (((O.liftR2BigonPoke a b hab ha hb).toOrientedDiagram).toZKhovanovComplex R h t)
      ((O.toOrientedDiagram).toZKhovanovComplex R h t) :=
  ((shiftZNatCongrEquiv ((D.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
      (negCount_liftR2BigonPoke O a b hab ha hb)).trans
    ((diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t D a b hab ha hb).toZShift
      (O.toOrientedDiagram.negCount + 1))).trans
    (shiftSucc_shiftZ_succ_equiv (D.toNatCochainComplex R h t) O.toOrientedDiagram.negCount)
end
end TruthMines.SmoothPoincare4D
