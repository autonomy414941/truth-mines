/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.GeometricStrandReidemeisterLift

/-!
# Geometric `StrandOrientation` Reidemeister III Transfer, Sign-Swapping Law & Unified R1–R3 Summary
Compact micro-module (~260 lines) completing Pillar XXIII-B:
1. **`strandOrientationEquiv_r3Braid`**: canonical involution bijection
   `StrandOrientation (D.r3BraidLeft a b c ...) ≃ StrandOrientation (D.r3BraidRight a b c ...)`
   across all `2³ = 8` local strand orientations by transposing the two internal braid darts
   `v = m + 1` and `w = m + 2`.
2. **Derived Crossing-Sign Permutation & Mixed-Orientation Sign-Swapping Law**:
   - `transferR3Braid_derivedIsPositive`: background crossings `i : Fin n` and `c₁` preserve their
     derived signs, while crossings `c₂` and `c₃` permute (`O_R(c₂) = O_L(c₃)`, `O_R(c₃) = O_L(c₂)`).
   - `transferR3Braid_mixed_swaps_signs`: whenever the outer strands `(a, c)` have opposite
     orientations (`O_L.orient (emb3 a, true) ≠ O_L.orient (emb3 c, true)`), `O_L(c₂) ≠ O_L(c₃)`,
     so `O_R.derivedIsPositive ≠ O_L.derivedIsPositive` as `Bool` sign vectors — strictly
     generalizing fixed-triple `(s₁, s₂, s₃)` R3 invariance while preserving `negCount` and `writhe`!
3. **Purely Geometric `0`-Shift `ℤ`-Graded Reidemeister I±, II, III Master Theorem**:
   `geometricR3Braid_zChainHomotopyEquiv` and
   `geometricStrandOrientation_reidemeister123_zGraded_invariance`.
-/
namespace TruthMines.SmoothPoincare4D
noncomputable section
universe u
private abbrev r3Emb {m : ℕ} (x : Fin m) : Fin (m + 3) := x.castSucc.castSucc.castSucc
private abbrev r3U (m : ℕ) : Fin (m + 3) := (Fin.last m).castSucc.castSucc
private abbrev r3V (m : ℕ) : Fin (m + 3) := (Fin.last (m + 1)).castSucc
private abbrev r3W (m : ℕ) : Fin (m + 3) := Fin.last (m + 2)
private abbrev r3SwapVW (m : ℕ) : Equiv.Perm (Fin (m + 3)) := Equiv.swap (r3V m) (r3W m)
private theorem r3Emb_inj {m : ℕ} : Function.Injective (r3Emb (m := m)) :=
  fun _ _ h => Fin.castSucc_inj.mp (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
private theorem r3SwapVW_emb {m : ℕ} (x : Fin m) : r3SwapVW m (r3Emb x) = r3Emb x :=
  Equiv.swap_apply_of_ne_of_ne
    (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last x.castSucc))
    (Fin.castSucc_ne_last _)
private theorem r3SwapVW_U (m : ℕ) : r3SwapVW m (r3U m) = r3U m :=
  Equiv.swap_apply_of_ne_of_ne
    (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last (Fin.last m)))
    (Fin.castSucc_ne_last _)
private theorem r3BraidLeft_basePerm_eval {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    let D₃ := D.r3BraidLeft a b c hab hac hbc ha hb hc
    D₃.basePerm (r3Emb a) = r3U m ∧
    D₃.basePerm (r3Emb b) = r3V m ∧
    D₃.basePerm (r3U m) = r3Emb (D.basePerm a) ∧
    D₃.basePerm (r3V m) = r3W m ∧
    D₃.basePerm (r3W m) = r3Emb (D.basePerm b) ∧
    (∀ x : Fin m, x ≠ a → x ≠ b → D₃.basePerm (r3Emb x) = r3Emb (D.basePerm x)) := by
  have hab3 : r3Emb a ≠ r3Emb b := fun e => hab (r3Emb_inj e)
  have haU : r3Emb a ≠ r3U m :=
    fun e => Fin.castSucc_ne_last a (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
  have hbU : r3Emb b ≠ r3U m :=
    fun e => Fin.castSucc_ne_last b (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))
  have haW : r3Emb a ≠ r3W m := Fin.castSucc_ne_last _
  have hbW : r3Emb b ≠ r3W m := Fin.castSucc_ne_last _
  have huW : r3U m ≠ r3W m := Fin.castSucc_ne_last _
  have hvU : r3V m ≠ r3U m :=
    fun e => Fin.castSucc_ne_last (Fin.last m) (Fin.castSucc_inj.mp e.symm)
  have hvW : r3V m ≠ r3W m := Fin.castSucc_ne_last _
  have hQ : ∀ x : Fin m,
      subdividePerm (subdividePerm (liftFinPerm (D.basePerm * Equiv.swap a b)) (Fin.last m))
        (Fin.last (m + 1)) (r3Emb x) = r3Emb ((D.basePerm * Equiv.swap a b) x) := fun x => by
    rw [subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last x.castSucc),
        subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last x), liftFinPerm_castSucc]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x hxa hxb => ?_⟩
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbW.symm huW.symm,
        subdividePerm_apply_last, subdividePerm_apply_last, liftFinPerm_last]
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_of_ne_of_ne hab3.symm hbW, Equiv.swap_apply_left,
        subdividePerm_apply_castSucc_of_ne _ (Fin.castSucc_ne_last (Fin.last m)),
        subdividePerm_apply_d0]
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_of_ne_of_ne haU.symm huW, Equiv.swap_apply_right, hQ b]
    simp [Equiv.swap_apply_right]
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_of_ne_of_ne
          (fun e => Fin.castSucc_ne_last a.castSucc (Fin.castSucc_inj.mp e.symm)) hvW,
        Equiv.swap_apply_of_ne_of_ne
          (fun e => Fin.castSucc_ne_last b.castSucc (Fin.castSucc_inj.mp e.symm)) hvU,
        subdividePerm_apply_d0]
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab3 haU, hQ a]
    simp [Equiv.swap_apply_left]
  · dsimp [CheckerboardLinkDiagram.r3BraidLeft]
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => hxa (r3Emb_inj e)) (Fin.castSucc_ne_last _),
        Equiv.swap_apply_of_ne_of_ne (fun e => hxb (r3Emb_inj e))
          (fun e => Fin.castSucc_ne_last x (Fin.castSucc_inj.mp (Fin.castSucc_inj.mp e))), hQ x]
    simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Canonical transfer of `StrandOrientation` from `D.r3BraidLeft a b c` to `D.r3BraidLeft c b a`
(`= D.r3BraidRight a b c`) by transposing internal braid darts `v = m + 1` and `w = m + 2`. -/
def StrandOrientation.transferR3Braid {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
    {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
    (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) :
    StrandOrientation (D.r3BraidRight a b c hab hac hbc ha hb hc) :=
  let D_L := D.r3BraidLeft a b c hab hac hbc ha hb hc
  let D_R := D.r3BraidLeft c b a hbc.symm hac.symm hab.symm hc hb ha
  have hPL := r3BraidLeft_basePerm_eval D a b c hab hac hbc ha hb hc
  have hPR := r3BraidLeft_basePerm_eval D c b a hbc.symm hac.symm hab.symm hc hb ha
  StrandOrientation.mkOfRules D_R (fun p => O.orient (r3SwapVW m p.1, p.2))
    (fun d β => O.orient_not (r3SwapVW m d) β)
    (fun d => Fin.lastCases
      (fun hd => False.elim ((hd (Fin.last (n + 1)).castSucc).2
        (by simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])))
      (fun z => Fin.lastCases
        (fun hd => False.elim ((hd (Fin.last n).castSucc.castSucc).1
          (by simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])))
        (fun y => Fin.lastCases
          (fun hd => False.elim ((hd (Fin.last (n + 2))).2
            (by simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])))
          (fun x hd => by
            have hxb : x ≠ b := fun h => (hd (Fin.last (n + 2))).1
              (by subst h; simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])
            have hxc : x ≠ c := fun h => (hd (Fin.last (n + 1)).castSucc).1
              (by subst h; simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])
            have hxa : x ≠ a := fun h => (hd (Fin.last n).castSucc.castSucc).2
              (by subst h; simp [D_R, CheckerboardLinkDiagram.r3BraidLeft])
            have hxL : IsCrossingFreeDart D_L (r3Emb x) := fun k =>
              Fin.lastCases
                (by simp [D_L, CheckerboardLinkDiagram.r3BraidLeft, hxb.symm,
                  (Fin.castSucc_ne_last x).symm])
                (fun j => Fin.lastCases
                  (by simp [D_L, CheckerboardLinkDiagram.r3BraidLeft, hxa.symm,
                    (Fin.castSucc_ne_last _).symm])
                  (fun l => Fin.lastCases
                    (by simp [D_L, CheckerboardLinkDiagram.r3BraidLeft,
                      (Fin.castSucc_ne_last x.castSucc).symm, hxc.symm])
                    (fun i => by
                      have hdi := hd i.castSucc.castSucc.castSucc
                      simpa [D_L, D_R, CheckerboardLinkDiagram.r3BraidLeft] using hdi) l) j) k
            have hPRx : D_R.basePerm (r3Emb x) = r3Emb (D.basePerm x) := hPR.2.2.2.2.2 x hxc hxb
            have hPLx : D_L.basePerm (r3Emb x) = r3Emb (D.basePerm x) := hPL.2.2.2.2.2 x hxa hxb
            have hf := O.orient_free (r3Emb x) hxL
            rw [hPLx] at hf
            simpa [hPRx, r3SwapVW_emb] using hf) y) z) d)
    (fun k => Fin.lastCases
      (by
        have h := O.orient_crossA (Fin.last (n + 2))
        simpa [D_L, D_R, CheckerboardLinkDiagram.r3BraidLeft, r3SwapVW_U, r3SwapVW_emb] using h)
      (fun j => Fin.lastCases
        (by
          have h := O.orient_crossB (Fin.last n).castSucc.castSucc
          simpa [D_L, D_R, CheckerboardLinkDiagram.r3BraidLeft, r3SwapVW_emb] using h)
        (fun l => Fin.lastCases
          (by
            have h := O.orient_crossB (Fin.last (n + 1)).castSucc
            simpa [D_L, D_R, CheckerboardLinkDiagram.r3BraidLeft, r3SwapVW_emb] using h)
          (fun i => by
            have h := O.orient_crossA i.castSucc.castSucc.castSucc
            simpa [D_L, D_R, CheckerboardLinkDiagram.r3BraidLeft, r3SwapVW_emb] using h) l) j) k)
    (fun k => Fin.lastCases
      (by
        have h := O.orient_crossP (Fin.last n).castSucc.castSucc
        have h1 : D_R.basePerm (r3U m) = r3Emb (D.basePerm c) := hPR.2.2.1
        have h2 : D_R.basePerm (r3Emb b) = r3V m := hPR.2.1
        have h3 : D_L.basePerm (r3Emb c) = r3Emb (D.basePerm c) := hPL.2.2.2.2.2 c hac.symm hbc.symm
        have h4 : D_L.basePerm (r3V m) = r3W m := hPL.2.2.2.1
        simp only [D_R, CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_last,
          Fin.lastCases_castSucc] at h ⊢
        change O.orient (r3SwapVW m (D_R.basePerm (r3U m)), true) =
          O.orient (r3SwapVW m (D_R.basePerm (r3Emb b)), false)
        change O.orient (D_L.basePerm (r3Emb c), true) = O.orient (D_L.basePerm (r3V m), false) at h
        rw [h1, h2, r3SwapVW_emb, Equiv.swap_apply_left]; rwa [h3, h4] at h)
      (fun j => Fin.lastCases
        (by
          have h := O.orient_crossP (Fin.last (n + 1)).castSucc
          have h1 : D_R.basePerm (r3W m) = r3Emb (D.basePerm b) := hPR.2.2.2.2.1
          have h2 : D_R.basePerm (r3Emb c) = r3U m := hPR.1
          have h3 : D_L.basePerm (r3W m) = r3Emb (D.basePerm b) := hPL.2.2.2.2.1
          have h4 : D_L.basePerm (r3Emb a) = r3U m := hPL.1
          simp only [D_R, CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_last,
            Fin.lastCases_castSucc] at h ⊢
          change O.orient (r3SwapVW m (D_R.basePerm (r3W m)), true) =
            O.orient (r3SwapVW m (D_R.basePerm (r3Emb c)), false)
          change O.orient (D_L.basePerm (r3W m), true) = O.orient (D_L.basePerm (r3Emb a), false) at h
          rw [h1, h2, r3SwapVW_emb, r3SwapVW_U]; rwa [h3, h4] at h)
        (fun l => Fin.lastCases
          (by
            have h := O.orient_crossP (Fin.last (n + 2))
            have h1 : D_R.basePerm (r3Emb a) = r3Emb (D.basePerm a) := hPR.2.2.2.2.2 a hac hab
            have h2 : D_R.basePerm (r3V m) = r3W m := hPR.2.2.2.1
            have h3 : D_L.basePerm (r3U m) = r3Emb (D.basePerm a) := hPL.2.2.1
            have h4 : D_L.basePerm (r3Emb b) = r3V m := hPL.2.1
            simp only [D_R, CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_last,
              Fin.lastCases_castSucc] at h ⊢
            change O.orient (r3SwapVW m (D_R.basePerm (r3Emb a)), true) =
              O.orient (r3SwapVW m (D_R.basePerm (r3V m)), false)
            change O.orient (D_L.basePerm (r3U m), true) = O.orient (D_L.basePerm (r3Emb b), false) at h
            rw [h1, h2, r3SwapVW_emb, Equiv.swap_apply_right]; rwa [h3, h4] at h)
          (fun i => by
            have h := O.orient_crossP i.castSucc.castSucc.castSucc
            have h1 : D_R.basePerm (r3Emb (D.dartB i)) = r3Emb (D.basePerm (D.dartB i)) :=
              hPR.2.2.2.2.2 _ (hc i).2 (hb i).2
            have h2 : D_R.basePerm (r3Emb (D.dartA i)) = r3Emb (D.basePerm (D.dartA i)) :=
              hPR.2.2.2.2.2 _ (hc i).1 (hb i).1
            have h3 : D_L.basePerm (r3Emb (D.dartB i)) = r3Emb (D.basePerm (D.dartB i)) :=
              hPL.2.2.2.2.2 _ (ha i).2 (hb i).2
            have h4 : D_L.basePerm (r3Emb (D.dartA i)) = r3Emb (D.basePerm (D.dartA i)) :=
              hPL.2.2.2.2.2 _ (ha i).1 (hb i).1
            simp only [D_R, CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_castSucc] at h ⊢
            change O.orient (r3SwapVW m (D_R.basePerm (r3Emb (D.dartB i))), true) =
              O.orient (r3SwapVW m (D_R.basePerm (r3Emb (D.dartA i))), false)
            change O.orient (D_L.basePerm (r3Emb (D.dartB i)), true) =
              O.orient (D_L.basePerm (r3Emb (D.dartA i)), false) at h
            rw [h1, h2, r3SwapVW_emb, r3SwapVW_emb]; rwa [h3, h4] at h) l) j) k)

/-- Canonical `StrandOrientation` bijection between `D.r3BraidLeft a b c` and `D.r3BraidRight a b c`. -/
def strandOrientationEquiv_r3Braid {n m : ℕ} (D : CheckerboardLinkDiagram n m)
    (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (hc : IsCrossingFreeDart D c) :
    StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc) ≃
      StrandOrientation (D.r3BraidRight a b c hab hac hbc ha hb hc) where
  toFun O := O.transferR3Braid
  invFun O := O.transferR3Braid (D := D) (a := c) (b := b) (c := a)
    (hab := hbc.symm) (hac := hac.symm) (hbc := hab.symm) (ha := hc) (hb := hb) (hc := ha)
  left_inv O := by
    ext ⟨d, β⟩
    change O.orient (r3SwapVW m (r3SwapVW m d), β) = O.orient (d, β)
    rw [Equiv.swap_apply_self]
  right_inv O := by
    ext ⟨d, β⟩
    change O.orient (r3SwapVW m (r3SwapVW m d), β) = O.orient (d, β)
    rw [Equiv.swap_apply_self]

/-- **Reidemeister III Derived Crossing-Sign Permutation Law**:
under `StrandOrientation.transferR3Braid`, all `n` background crossings and the first braid crossing
`c₁` keep their derived signs, while the second and third braid crossings `(c₂, c₃)` swap signs. -/
theorem transferR3Braid_derivedIsPositive {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
    {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
    (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) :
    (∀ i : Fin n,
      O.transferR3Braid.derivedIsPositive i.castSucc.castSucc.castSucc =
        O.derivedIsPositive i.castSucc.castSucc.castSucc) ∧
    O.transferR3Braid.derivedIsPositive (Fin.last n).castSucc.castSucc =
      O.derivedIsPositive (Fin.last n).castSucc.castSucc ∧
    O.transferR3Braid.derivedIsPositive (Fin.last (n + 1)).castSucc =
      O.derivedIsPositive (Fin.last (n + 2)) ∧
    O.transferR3Braid.derivedIsPositive (Fin.last (n + 2)) =
      O.derivedIsPositive (Fin.last (n + 1)).castSucc := by
  let D_L := D.r3BraidLeft a b c hab hac hbc ha hb hc
  let D_R := D.r3BraidLeft c b a hbc.symm hac.symm hab.symm hc hb ha
  have hPL := r3BraidLeft_basePerm_eval D a b c hab hac hbc ha hb hc
  have hPR := r3BraidLeft_basePerm_eval D c b a hbc.symm hac.symm hab.symm hc hb ha
  have hc23 : ∀ {a' b' c' : Fin m} {hab' : a' ≠ b'} {hac' : a' ≠ c'} {hbc' : b' ≠ c'}
      {ha' : IsCrossingFreeDart D a'} {hb' : IsCrossingFreeDart D b'} {hc' : IsCrossingFreeDart D c'}
      (O' : StrandOrientation (D.r3BraidLeft a' b' c' hab' hac' hbc' ha' hb' hc')),
      O'.transferR3Braid.derivedIsPositive (Fin.last (n + 1)).castSucc =
        O'.derivedIsPositive (Fin.last (n + 2)) := by
    intro a' b' c' hab' hac' hbc' ha' hb' hc' O'
    have hL' := r3BraidLeft_basePerm_eval D a' b' c' hab' hac' hbc' ha' hb' hc'
    have hR' := r3BraidLeft_basePerm_eval D c' b' a' hbc'.symm hac'.symm hab'.symm hc' hb' ha'
    have hDR_A : (D.r3BraidRight a' b' c' hab' hac' hbc' ha' hb' hc').dartA
        (Fin.last (n + 1)).castSucc = r3Emb c' := by
      simp [CheckerboardLinkDiagram.r3BraidRight, CheckerboardLinkDiagram.r3BraidLeft]
    have hDL_A : (D.r3BraidLeft a' b' c' hab' hac' hbc' ha' hb' hc').dartA
        (Fin.last (n + 2)) = r3Emb b' := by simp [CheckerboardLinkDiagram.r3BraidLeft]
    have hRP : (D.r3BraidRight a' b' c' hab' hac' hbc' ha' hb' hc').basePerm (r3Emb c') = r3U m :=
      hR'.1
    have hLP : (D.r3BraidLeft a' b' c' hab' hac' hbc' ha' hb' hc').basePerm (r3Emb b') = r3V m :=
      hL'.2.1
    have ha1 : O'.orient (r3Emb c', false) = O'.orient (r3V m, true) := by
      simpa [CheckerboardLinkDiagram.r3BraidLeft] using O'.orient_crossA (Fin.last n).castSucc.castSucc
    have ha3 : O'.orient (r3U m, true) = O'.orient (r3Emb b', false) := by
      have h := O'.orient_crossA (Fin.last (n + 2))
      simp only [CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_last] at h
      rw [show O'.orient (r3U m, true) = !O'.orient (r3U m, false) from O'.orient_not (r3U m) false,
          show O'.orient (r3Emb b', false) = !O'.orient (r3Emb b', true) from
            O'.orient_not (r3Emb b') true, h]
    dsimp [StrandOrientation.derivedIsPositive]
    rw [hDR_A, hRP, hDL_A, hLP]
    change (O'.orient (r3SwapVW m (r3Emb c'), false) != O'.orient (r3SwapVW m (r3U m), true)) = _
    rw [r3SwapVW_emb, r3SwapVW_U, ha1, ha3]
    cases O'.orient (r3V m, true) <;> cases O'.orient (r3Emb b', false) <;> rfl
  refine ⟨fun i => ?_, ?_, hc23 O, ?_⟩
  · have hRA : D_R.dartA i.castSucc.castSucc.castSucc = r3Emb (D.dartA i) := by
      simp [D_R, CheckerboardLinkDiagram.r3BraidLeft]
    have hLA : D_L.dartA i.castSucc.castSucc.castSucc = r3Emb (D.dartA i) := by
      simp [D_L, CheckerboardLinkDiagram.r3BraidLeft]
    have hRP : D_R.basePerm (r3Emb (D.dartA i)) = r3Emb (D.basePerm (D.dartA i)) :=
      hPR.2.2.2.2.2 _ (hc i).1 (hb i).1
    have hLP : D_L.basePerm (r3Emb (D.dartA i)) = r3Emb (D.basePerm (D.dartA i)) :=
      hPL.2.2.2.2.2 _ (ha i).1 (hb i).1
    dsimp [StrandOrientation.derivedIsPositive]
    change (O.orient (r3SwapVW m (D_R.dartA i.castSucc.castSucc.castSucc), false) !=
      O.orient (r3SwapVW m (D_R.basePerm (D_R.dartA i.castSucc.castSucc.castSucc)), true)) = _
    rw [hRA, hRP, hLA, hLP, r3SwapVW_emb, r3SwapVW_emb]
  · have hRA : D_R.dartA (Fin.last n).castSucc.castSucc = r3V m := by
      simp [D_R, CheckerboardLinkDiagram.r3BraidLeft]
    have hLA : D_L.dartA (Fin.last n).castSucc.castSucc = r3V m := by
      simp [D_L, CheckerboardLinkDiagram.r3BraidLeft]
    have hRP : D_R.basePerm (r3V m) = r3W m := hPR.2.2.2.1
    have hLP : D_L.basePerm (r3V m) = r3W m := hPL.2.2.2.1
    dsimp [StrandOrientation.derivedIsPositive]
    change (O.orient (r3SwapVW m (D_R.dartA (Fin.last n).castSucc.castSucc), false) !=
      O.orient (r3SwapVW m (D_R.basePerm (D_R.dartA (Fin.last n).castSucc.castSucc)), true)) = _
    rw [hRA, hRP, hLA, hLP, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show O.orient (r3W m, false) = !O.orient (r3W m, true) from O.orient_not (r3W m) true,
        show O.orient (r3V m, true) = !O.orient (r3V m, false) from O.orient_not (r3V m) false]
    cases O.orient (r3W m, true) <;> cases O.orient (r3V m, false) <;> rfl
  · have hsym := hc23 (O.transferR3Braid)
    have hinv : (O.transferR3Braid).transferR3Braid (D := D) (a := c) (b := b) (c := a)
        (hab := hbc.symm) (hac := hac.symm) (hbc := hab.symm)
        (ha := hc) (hb := hb) (hc := ha) = O :=
      (strandOrientationEquiv_r3Braid D a b c hab hac hbc ha hb hc).left_inv O
    rw [hinv] at hsym; exact hsym.symm

/-- **Mixed-Orientation R3 Sign-Vector Swapping Theorem**:
when the two outer braid strands `(a, c)` carry opposite strand orientations, `c₂` and `c₃` carry
opposite derived crossing signs, so `O.transferR3Braid.derivedIsPositive ≠ O.derivedIsPositive`. -/
theorem transferR3Braid_mixed_swaps_signs {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
    {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
    (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc))
    (hmix : O.orient (r3Emb a, true) ≠ O.orient (r3Emb c, true)) :
    O.derivedIsPositive (Fin.last (n + 1)).castSucc ≠ O.derivedIsPositive (Fin.last (n + 2)) ∧
    O.transferR3Braid.derivedIsPositive ≠ O.derivedIsPositive := by
  have hPL := r3BraidLeft_basePerm_eval D a b c hab hac hbc ha hb hc
  have hA2 : (D.r3BraidLeft a b c hab hac hbc ha hb hc).dartA (Fin.last (n + 1)).castSucc = r3Emb a := by
    simp [CheckerboardLinkDiagram.r3BraidLeft]
  have hA3 : (D.r3BraidLeft a b c hab hac hbc ha hb hc).dartA (Fin.last (n + 2)) = r3Emb b := by
    simp [CheckerboardLinkDiagram.r3BraidLeft]
  have hP2 : (D.r3BraidLeft a b c hab hac hbc ha hb hc).basePerm (r3Emb a) = r3U m := hPL.1
  have hP3 : (D.r3BraidLeft a b c hab hac hbc ha hb hc).basePerm (r3Emb b) = r3V m := hPL.2.1
  have hu : O.orient (r3U m, true) = !O.orient (r3Emb b, true) := by
    rw [show O.orient (r3U m, true) = !O.orient (r3U m, false) from O.orient_not (r3U m) false]
    congr 1; simpa [CheckerboardLinkDiagram.r3BraidLeft] using O.orient_crossA (Fin.last (n + 2))
  have hv : O.orient (r3V m, true) = !O.orient (r3Emb c, true) := by
    have h := O.orient_crossA (Fin.last n).castSucc.castSucc
    simp only [CheckerboardLinkDiagram.r3BraidLeft, Fin.lastCases_castSucc, Fin.lastCases_last] at h
    rw [← h]; exact O.orient_not (r3Emb c) true
  have hne : O.derivedIsPositive (Fin.last (n + 1)).castSucc ≠ O.derivedIsPositive (Fin.last (n + 2)) := by
    dsimp [StrandOrientation.derivedIsPositive]
    rw [hA2, hP2, hA3, hP3, hu, hv,
        show O.orient (r3Emb a, false) = !O.orient (r3Emb a, true) from O.orient_not (r3Emb a) true,
        show O.orient (r3Emb b, false) = !O.orient (r3Emb b, true) from O.orient_not (r3Emb b) true]
    revert hmix
    cases O.orient (r3Emb a, true) <;> cases O.orient (r3Emb b, true) <;>
      cases O.orient (r3Emb c, true) <;> decide
  refine ⟨hne, fun heq => hne ?_⟩
  have hswap := (transferR3Braid_derivedIsPositive O).2.2.1
  rw [heq] at hswap; exact hswap

/-- Despite permuting `(c₂, c₃)` on mixed strand orientations, `transferR3Braid` preserves
`negCount`, `posCount`, and `writhe` across all `2³ = 8` local strand orientations. -/
theorem negCount_and_writhe_transferR3Braid_eq {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
    {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
    (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) :
    O.transferR3Braid.toOrientedDiagram.negCount = O.toOrientedDiagram.negCount ∧
    O.transferR3Braid.toOrientedDiagram.posCount = O.toOrientedDiagram.posCount ∧
    O.transferR3Braid.toOrientedDiagram.writhe = O.toOrientedDiagram.writhe := by
  obtain ⟨hbg, hc1, hc2, hc3⟩ := transferR3Braid_derivedIsPositive O
  have hcard : ∀ target : Bool,
      (Finset.univ.filter (fun k : Fin (n + 3) =>
          O.transferR3Braid.derivedIsPositive k = target)).card =
        (Finset.univ.filter (fun k : Fin (n + 3) => O.derivedIsPositive k = target)).card := by
    intro target
    rw [Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change (((∑ i : Fin n, if O.transferR3Braid.derivedIsPositive i.castSucc.castSucc.castSucc =
                target then 1 else 0) +
              (if O.transferR3Braid.derivedIsPositive (Fin.last n).castSucc.castSucc = target
                then 1 else 0)) +
            (if O.transferR3Braid.derivedIsPositive (Fin.last (n + 1)).castSucc = target
              then 1 else 0)) +
          (if O.transferR3Braid.derivedIsPositive (Fin.last (n + 2)) = target then 1 else 0) =
        (((∑ i : Fin n, if O.derivedIsPositive i.castSucc.castSucc.castSucc = target then 1 else 0) +
            (if O.derivedIsPositive (Fin.last n).castSucc.castSucc = target then 1 else 0)) +
          (if O.derivedIsPositive (Fin.last (n + 1)).castSucc = target then 1 else 0)) +
        (if O.derivedIsPositive (Fin.last (n + 2)) = target then 1 else 0)
    simp only [hbg, hc1, hc2, hc3]; omega
  refine ⟨hcard false, hcard true, ?_⟩
  dsimp [OrientedCheckerboardLinkDiagram.writhe]
  rw [show O.transferR3Braid.toOrientedDiagram.posCount = O.toOrientedDiagram.posCount from
        hcard true,
      show O.transferR3Braid.toOrientedDiagram.negCount = O.toOrientedDiagram.negCount from
        hcard false]

/-- Purely geometric `0`-shift `ℤ`-graded Reidemeister III equivalence across all `2³ = 8` local
strand orientations (`O : StrandOrientation (D.r3BraidLeft ...)`, zero manual `Bool` sign vectors). -/
def geometricR3Braid_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
    {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
    (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) :
    ZChainHomotopyEquiv
      ((O.toOrientedDiagram).toZKhovanovComplex R h t)
      (((O.transferR3Braid).toOrientedDiagram).toZKhovanovComplex R h t) :=
  ((diagram_reidemeister3_braid_natChainHomotopyEquiv R h t D a b c hab hac hbc ha hb hc).toZShift
      O.toOrientedDiagram.negCount).trans
    (shiftZNatCongrEquiv
      ((D.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
      (negCount_and_writhe_transferR3Braid_eq O).1.symm)

/-- **Master Purely Geometric `StrandOrientation` `ℤ`-Graded Reidemeister I±, II, III Theorem**:
every `StrandOrientation` lifts/transfers canonically across R1+, R1-, R2, and R3 (including
mixed-orientation R3 braids where crossing signs permute!) and induces `0`-shift `R`-linear
cohomology isomorphisms `H^i_ℤ ≃ₗ[R] H^i_ℤ` across all integer degrees `i ∈ ℤ` with zero manually
supplied `Bool` crossing-sign vectors. -/
theorem geometricStrandOrientation_reidemeister123_zGraded_invariance
    (R : Type u) [CommRing R] (h t : R) :
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
        (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) (i : ℤ),
      Nonempty ((((O.liftR1RightCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
        (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D d₀) (i : ℤ),
      Nonempty ((((O.liftR1LeftCurl d₀ hd₀).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D)
        (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b) (i : ℤ),
      Nonempty
        ((((O.liftR2BigonPoke a b hab ha hb).toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         ((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} {D : CheckerboardLinkDiagram n m}
        {a b c : Fin m} {hab : a ≠ b} {hac : a ≠ c} {hbc : b ≠ c}
        {ha : IsCrossingFreeDart D a} {hb : IsCrossingFreeDart D b} {hc : IsCrossingFreeDart D c}
        (O : StrandOrientation (D.r3BraidLeft a b c hab hac hbc ha hb hc)) (i : ℤ),
      Nonempty
        (((O.toOrientedDiagram).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         (((O.transferR3Braid).toOrientedDiagram).toZKhovanovComplex R h t).ZH i)) :=
  ⟨fun O d₀ hd₀ i => ⟨(geometricR1RightCurl_zChainHomotopyEquiv R h t O d₀ hd₀).ZHLinearEquiv i⟩,
   fun O d₀ hd₀ i => ⟨(geometricR1LeftCurl_zChainHomotopyEquiv R h t O d₀ hd₀).ZHLinearEquiv i⟩,
   fun O a b hab ha hb i =>
     ⟨(geometricR2BigonPoke_zChainHomotopyEquiv R h t O a b hab ha hb).ZHLinearEquiv i⟩,
   fun O i => ⟨(geometricR3Braid_zChainHomotopyEquiv R h t O).ZHLinearEquiv i⟩⟩
end
end TruthMines.SmoothPoincare4D
