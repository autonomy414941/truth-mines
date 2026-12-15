import TruthMines.AndrewsCurtisConjecture.SolitarBurnsMacedonskaTower

/-!
# Twisted-Reflection / Hybrid Towers, `P₂(n) ~_{AC} P₅(n)`, and Full `Aut(F₂)`-Invariance of `P₂(n)` and `AK(n)`

This module establishes full-`ℤ` Andrews–Curtis equivalences and `MulAut (FreeGroup (Fin 2))`
invariance for the hybrid Baumslag–Solitar / twisted-reflection family `H(a, n)`, the Miller–Schupp
`P₂(n)` / `P₅(n)` series, and the Akbulut–Kirby `AK(n)` series:

1. **Twisted Baumslag–Solitar Reflection Invariance (`acEquiv_autTwistedReflectY_twistedBS`)**:
   - For all integers `a c : ℤ` and every second relator `W : FreeGroup (Fin 2)`, the orientation-
     reversing reflection `autTwistedReflectY c : (x, y) ↦ (x, y⁻¹ x⁻ᶜ)` stabilizes
     `![x^(a+c) y x⁻ᵃ y, W]` up to elementary Andrews–Curtis moves.

2. **Hybrid `Aut(F₂)` Generation (`hybridAutF2_eq_top`), Full `Aut(F₂)`-Invariance of `H(a, n)`,
   and Parametric `P₂(n) ~_{AC} P₅(n)` (`∀ n : ℤ`)**:
   - `hybridAutF2_eq_top`: Proves that
     `HybridAutF2 = Subgroup.closure ({autTransvectionX, autTwistedReflectY 1} ∪ Set.range innerAut)`
     equals `⊤ : Subgroup (MulAut (FreeGroup (Fin 2)))`.
   - `acEquiv_autF2_hybridTower`, `millerSchuppGenP2_acEquiv_millerSchuppGenP5`,
     `millerSchuppP2_acEquiv_millerSchuppP5`, `acEquiv_autF2_millerSchuppP2`,
     `acEquiv_autF2_millerSchuppP5`, `collapse_18_3_to_18_1` .. `collapse_24_4_to_24_1`:
     Proves that every presentation in `hybridTower a n = ⟨x, y | x⁻¹ y^n x = y^(n+1), x^(a+1) y x⁻ᵃ y = 1⟩`
     (`a n : ℤ`) is invariant up to `ACEquiv` under `MulAut (FreeGroup (Fin 2))` and satisfies the
     reflection dualities `a ↔ -a - 1` and `n ↔ -n - 1` (recovering Panteleev–Ushakov
     `arXiv:1609.00325` §6.3 Table 3 at `(a, n) = (3, 2)`). Specializing `a = 2` extends Carreras
     (`arXiv:2607.23611`, Theorem 2) `P₂(n) ~_{AC} P₅(n)` from `n = 2` to all `n : ℤ`, proves full
     `Aut(F₂)`-invariance of `P₂(n)` (Table-2 classes `14_1, 16_2, 18_3, 20_3, 22_4, 24_4` for
     `n = 2..7`) and `P₅(n)` (`18_1, 20_1, 22_1, 24_1` for `n = 4..7`), and yields the four
     Table-2 / Table-3 benchmark merges `18_3 ~_{AC} 18_1`, `20_3 ~_{AC} 20_1`,
     `22_4 ~_{AC} 22_1`, and `24_4 ~_{AC} 24_1`.

3. **Equivalence `akbulutKirby n ~_{AC} hybridTower 1 n` and Full `Aut(F₂)`-Invariance of `AK(n)`**:
   - `akbulutKirby_acEquiv_hybridTower_one`, `acEquiv_autF2_akbulutKirby`,
     `acEquiv_akbulutKirby_reflect`:
     Proves by integer induction on `n : ℤ` via `(y⁻¹ x y) = (x y x⁻¹)` that `akbulutKirby n` is
     `ACEquiv` to `hybridTower 1 n`, recovering full `MulAut (FreeGroup (Fin 2))`-invariance of
     `AK(n)` (Panteleev–Ushakov `arXiv:1609.00325`, Prop. 3.7 for `n > 2`, including length-13
     class `13_1 = AK(3)`) across all `n : ℤ` together with `AK(-n - 1) ~_{AC} AK(n)`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Twisted Baumslag–Solitar Reflection Invariance -/

/-- First-slot twisted Baumslag–Solitar relator `R_tw(a, c) = x^(a + c) * y * (x^a)⁻¹ * y`. -/
def twistedBSRelator (a c : ℤ) : FreeGroup (Fin 2) :=
  genX ^ (a + c) * genY * (genX ^ a)⁻¹ * genY

/-- Orientation-reversing reflection `κ_c : (x, y) ↦ (x, y⁻¹ * (x^c)⁻¹)` in `MulAut (FreeGroup (Fin 2))`. -/
def autTwistedReflectY (c : ℤ) : MulAut (FreeGroup (Fin 2)) :=
  mkMulAut
    (liftTwo genX (genY⁻¹ * (genX ^ c)⁻¹))
    (liftTwo genX ((genX ^ c)⁻¹ * genY⁻¹))
    (liftTwo_comp_id (by simp) (by
      simp only [map_mul, map_inv, map_zpow, liftTwo_genX, liftTwo_genY]
      group))
    (liftTwo_comp_id (by simp) (by
      simp only [map_mul, map_inv, map_zpow, liftTwo_genX, liftTwo_genY]
      group))

@[simp]
lemma autTwistedReflectY_genX (c : ℤ) : autTwistedReflectY c genX = genX := by
  simp [autTwistedReflectY]

@[simp]
lemma autTwistedReflectY_genY (c : ℤ) :
    autTwistedReflectY c genY = genY⁻¹ * (genX ^ c)⁻¹ := by
  simp [autTwistedReflectY]

/-- Inductive letter-by-letter action of `autTwistedReflectY c` on the second slot modulo
`twistedBSRelator a c` in slot 0. -/
lemma acEquiv_twistedReflectY_slot1_aux (a c : ℤ) :
    ∀ (L : List (Fin 2 × Bool)) (pref : FreeGroup (Fin 2)),
      ACEquiv
        ![twistedBSRelator a c, pref * ((genX ^ a)⁻¹ * FreeGroup.mk L * genX ^ a)]
        ![twistedBSRelator a c, pref * autTwistedReflectY c (FreeGroup.mk L)] := by
  intro L
  induction L with
  | nil =>
    intro pref
    have hOne : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := FreeGroup.one_eq_mk.symm
    rw [hOne, map_one]
    have hgrp : pref * ((genX ^ a)⁻¹ * (1 : FreeGroup (Fin 2)) * genX ^ a) = pref * 1 := by group
    rw [hgrp]
    exact ACEquiv.refl _
  | cons hd tl ih =>
    intro pref
    rcases hd with ⟨k, b⟩
    have hmk : FreeGroup.mk ((k, b) :: tl) = signedGen k b * FreeGroup.mk tl := by
      have hhd : signedGen k b = FreeGroup.mk [(k, b)] := by cases b <;> rfl
      rw [hhd, FreeGroup.mul_mk]; rfl
    let tailConj : FreeGroup (Fin 2) := (genX ^ a)⁻¹ * FreeGroup.mk tl * genX ^ a
    have hSplit :
        pref * ((genX ^ a)⁻¹ * FreeGroup.mk ((k, b) :: tl) * genX ^ a) =
          pref * ((genX ^ a)⁻¹ * signedGen k b * genX ^ a) * tailConj := by
      rw [hmk]; dsimp only [tailConj]; group
    rw [hSplit, hmk, map_mul]
    have hConj1 :
        ACEquiv
          ![twistedBSRelator a c, pref * ((genX ^ a)⁻¹ * signedGen k b * genX ^ a) * tailConj]
          ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen k b * genX ^ a)] :=
      acEquiv_conj_slot1 _ _ tailConj (by group)
    have hLetter :
        ACEquiv
          ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen k b * genX ^ a)]
          ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen k b)] := by
      fin_cases k
      · cases b
        · change ACEquiv
            ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen (0 : Fin 2) false * genX ^ a)]
            ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen (0 : Fin 2) false)]
          have hEq :
              tailConj * pref * ((genX ^ a)⁻¹ * signedGen (0 : Fin 2) false * genX ^ a) =
                tailConj * pref * autTwistedReflectY c (signedGen (0 : Fin 2) false) := by
            have hsg : signedGen (0 : Fin 2) false = genX⁻¹ := rfl
            rw [hsg, map_inv, autTwistedReflectY_genX]; group
          rw [hEq]; exact ACEquiv.refl _
        · change ACEquiv
            ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen (0 : Fin 2) true * genX ^ a)]
            ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen (0 : Fin 2) true)]
          have hEq :
              tailConj * pref * ((genX ^ a)⁻¹ * signedGen (0 : Fin 2) true * genX ^ a) =
                tailConj * pref * autTwistedReflectY c (signedGen (0 : Fin 2) true) := by
            have hsg : signedGen (0 : Fin 2) true = genX := rfl
            rw [hsg, autTwistedReflectY_genX]; group
          rw [hEq]; exact ACEquiv.refl _
      · cases b
        · change ACEquiv
            ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen (1 : Fin 2) false * genX ^ a)]
            ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen (1 : Fin 2) false)]
          exact acEquiv_mul_slot1 _ _ ((genX ^ a)⁻¹ * genY) (by
            have hsg : signedGen (1 : Fin 2) false = genY⁻¹ := rfl
            rw [hsg, map_inv, autTwistedReflectY_genY]
            dsimp only [twistedBSRelator]
            rw [zpow_add]
            group)
        · change ACEquiv
            ![twistedBSRelator a c, tailConj * pref * ((genX ^ a)⁻¹ * signedGen (1 : Fin 2) true * genX ^ a)]
            ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen (1 : Fin 2) true)]
          exact acEquiv_mulInv_slot1 _ _ ((genX ^ a)⁻¹) (by
            have hsg : signedGen (1 : Fin 2) true = genY := rfl
            rw [hsg, autTwistedReflectY_genY]
            dsimp only [twistedBSRelator]
            rw [zpow_add]
            group)
    have hConj2 :
        ACEquiv
          ![twistedBSRelator a c, tailConj * pref * autTwistedReflectY c (signedGen k b)]
          ![twistedBSRelator a c, (pref * autTwistedReflectY c (signedGen k b)) * tailConj] :=
      acEquiv_conj_slot1 _ _ tailConj⁻¹ (by group)
    have hNext := ih (pref * autTwistedReflectY c (signedGen k b))
    have hAssoc :
        (pref * autTwistedReflectY c (signedGen k b)) * tailConj =
          (pref * autTwistedReflectY c (signedGen k b)) *
            ((genX ^ a)⁻¹ * FreeGroup.mk tl * genX ^ a) := rfl
    rw [hAssoc] at hConj2
    have hEnd :
        (pref * autTwistedReflectY c (signedGen k b)) * autTwistedReflectY c (FreeGroup.mk tl) =
          pref * (autTwistedReflectY c (signedGen k b) * autTwistedReflectY c (FreeGroup.mk tl)) := by
      group
    rw [hEnd] at hNext
    exact hConj1.trans (hLetter.trans (hConj2.trans hNext))

/-- For all integers `a c : ℤ` and every second relator `W : FreeGroup (Fin 2)`, the orientation-
reversing reflection `autTwistedReflectY c` stabilizes `![twistedBSRelator a c, W]` up to
elementary Andrews–Curtis moves. -/
theorem acEquiv_autTwistedReflectY_twistedBS (a c : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut (autTwistedReflectY c) ![twistedBSRelator a c, W])
      ![twistedBSRelator a c, W] := by
  let L := W.toWord
  have hW : W = FreeGroup.mk L := (FreeGroup.mk_toWord (x := W)).symm
  rw [hW]
  have hStart :
      ACEquiv
        ![twistedBSRelator a c, FreeGroup.mk L]
        ![twistedBSRelator a c, (genX ^ a)⁻¹ * FreeGroup.mk L * genX ^ a] :=
    acEquiv_conj_slot1 _ _ ((genX ^ a)⁻¹) (by group)
  have hMid :
      ACEquiv
        ![twistedBSRelator a c, (genX ^ a)⁻¹ * FreeGroup.mk L * genX ^ a]
        ![twistedBSRelator a c, autTwistedReflectY c (FreeGroup.mk L)] := by
    simpa only [one_mul] using acEquiv_twistedReflectY_slot1_aux a c L 1
  have hSlot0a :
      ACEquiv
        ![twistedBSRelator a c, autTwistedReflectY c (FreeGroup.mk L)]
        ![(twistedBSRelator a c)⁻¹, autTwistedReflectY c (FreeGroup.mk L)] :=
    acEquiv_inv_slot0 _ _ rfl
  have hSlot0b :
      ACEquiv
        ![(twistedBSRelator a c)⁻¹, autTwistedReflectY c (FreeGroup.mk L)]
        ![autTwistedReflectY c (twistedBSRelator a c), autTwistedReflectY c (FreeGroup.mk L)] :=
    acEquiv_conj_slot0 _ _ (genX ^ c * genY) (by
      dsimp only [twistedBSRelator]
      simp only [map_mul, map_inv, map_zpow, autTwistedReflectY_genX, autTwistedReflectY_genY]
      rw [zpow_add]
      group)
  have hPair :
      applyAut (autTwistedReflectY c) ![twistedBSRelator a c, FreeGroup.mk L] =
        ![autTwistedReflectY c (twistedBSRelator a c), autTwistedReflectY c (FreeGroup.mk L)] :=
    applyAut_pair (autTwistedReflectY c) rfl rfl
  rw [hPair]
  exact (hStart.trans (hMid.trans (hSlot0a.trans hSlot0b))).symm

/-! ### Section 2: Hybrid `Aut(F₂)` Generation, the Hybrid Tower `H(a, n)`, and `P₂(n) ~_{AC} P₅(n)` -/

/-- The hybrid automorphism subgroup of `MulAut (FreeGroup (Fin 2))` generated by
`autTransvectionX : (x, y) ↦ (x y, y)`, the twisted orientation-reversing reflection
`autTwistedReflectY 1 : (x, y) ↦ (x, y⁻¹ x⁻¹)`, and all inner automorphisms `Inn(F₂)`. -/
def HybridAutF2 : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.closure ({autTransvectionX, autTwistedReflectY 1} ∪ Set.range innerAut)

lemma autTransvectionX_mem_hybridAutF2 : autTransvectionX ∈ HybridAutF2 :=
  Subgroup.subset_closure (Or.inl (Or.inl rfl))

lemma autTwistedReflectY_one_mem_hybridAutF2 : autTwistedReflectY 1 ∈ HybridAutF2 :=
  Subgroup.subset_closure (Or.inl (Or.inr rfl))

lemma innerAut_mem_hybridAutF2 (c : FreeGroup (Fin 2)) : innerAut c ∈ HybridAutF2 :=
  Subgroup.subset_closure (Or.inr ⟨c, rfl⟩)

lemma autInvertY_eq_hybrid_word :
    autInvertY =
      innerAut (genX ^ (2 : ℕ) * genY)⁻¹ *
        (autTwistedReflectY 1 * autTransvectionX⁻¹ * autTwistedReflectY 1 *
          autTransvectionX * autTwistedReflectY 1 * autTransvectionX) := by
  have hR_x : autTwistedReflectY 1 genX = genX := autTwistedReflectY_genX 1
  have hR_y : autTwistedReflectY 1 genY = genY⁻¹ * genX⁻¹ := by
    rw [autTwistedReflectY_genY, zpow_one]
  apply mulAut_f2_ext
  · simp only [MulAut.mul_apply, autInvertY_genX, innerAut_apply, map_mul, map_inv,
      autTransvectionX_genX, autTransvectionX_genY, autTransvectionX_inv_genX,
      autTransvectionX_inv_genY, hR_x, hR_y]
    group
  · simp only [MulAut.mul_apply, autInvertY_genY, innerAut_apply, map_mul, map_inv,
      autTransvectionX_genX, autTransvectionX_genY, autTransvectionX_inv_genX,
      autTransvectionX_inv_genY, hR_x, hR_y]
    group

lemma autSwap_eq_hybrid_word :
    autSwap =
      innerAut (genX ^ (2 : ℕ) * genY * genX)⁻¹ *
        (autTwistedReflectY 1 * autTransvectionX⁻¹ * autTransvectionX⁻¹ *
          autTwistedReflectY 1 * autTransvectionX * autTwistedReflectY 1 *
          autTransvectionX⁻¹) := by
  have hR_x : autTwistedReflectY 1 genX = genX := autTwistedReflectY_genX 1
  have hR_y : autTwistedReflectY 1 genY = genY⁻¹ * genX⁻¹ := by
    rw [autTwistedReflectY_genY, zpow_one]
  apply mulAut_f2_ext
  · simp only [MulAut.mul_apply, autSwap_genX, innerAut_apply, map_mul, map_inv,
      autTransvectionX_genX, autTransvectionX_genY, autTransvectionX_inv_genX,
      autTransvectionX_inv_genY, hR_x, hR_y]
    group
  · simp only [MulAut.mul_apply, autSwap_genY, innerAut_apply, map_mul, map_inv,
      autTransvectionX_genX, autTransvectionX_genY, autTransvectionX_inv_genX,
      autTransvectionX_inv_genY, hR_x, hR_y]
    group

theorem autInvertY_mem_hybridAutF2 : autInvertY ∈ HybridAutF2 := by
  rw [autInvertY_eq_hybrid_word]
  have hT : autTransvectionX ∈ HybridAutF2 := autTransvectionX_mem_hybridAutF2
  have hTi : autTransvectionX⁻¹ ∈ HybridAutF2 := HybridAutF2.inv_mem hT
  have hR : autTwistedReflectY 1 ∈ HybridAutF2 := autTwistedReflectY_one_mem_hybridAutF2
  exact HybridAutF2.mul_mem (innerAut_mem_hybridAutF2 _)
    (HybridAutF2.mul_mem
      (HybridAutF2.mul_mem
        (HybridAutF2.mul_mem
          (HybridAutF2.mul_mem (HybridAutF2.mul_mem hR hTi) hR) hT) hR) hT)

theorem autSwap_mem_hybridAutF2 : autSwap ∈ HybridAutF2 := by
  rw [autSwap_eq_hybrid_word]
  have hT : autTransvectionX ∈ HybridAutF2 := autTransvectionX_mem_hybridAutF2
  have hTi : autTransvectionX⁻¹ ∈ HybridAutF2 := HybridAutF2.inv_mem hT
  have hR : autTwistedReflectY 1 ∈ HybridAutF2 := autTwistedReflectY_one_mem_hybridAutF2
  exact HybridAutF2.mul_mem (innerAut_mem_hybridAutF2 _)
    (HybridAutF2.mul_mem
      (HybridAutF2.mul_mem
        (HybridAutF2.mul_mem
          (HybridAutF2.mul_mem
            (HybridAutF2.mul_mem (HybridAutF2.mul_mem hR hTi) hTi) hR) hT) hR) hTi)

/-- `autTransvectionX`, `autTwistedReflectY 1`, and `Inn(F₂)` generate the entire rank-2 free-group
automorphism group `MulAut (FreeGroup (Fin 2))`. -/
theorem hybridAutF2_eq_top : HybridAutF2 = ⊤ := by
  have hS : autSwap ∈ HybridAutF2 := autSwap_mem_hybridAutF2
  have hT : autTransvectionX ∈ HybridAutF2 := autTransvectionX_mem_hybridAutF2
  have hIY : autInvertY ∈ HybridAutF2 := autInvertY_mem_hybridAutF2
  have hTY : autTransvectionY ∈ HybridAutF2 := by
    rw [autTransvectionY_eq_conj_autSwap]
    exact HybridAutF2.mul_mem (HybridAutF2.mul_mem hS hT) hS
  have hIX : autInvertX ∈ HybridAutF2 := by
    have hEq : autInvertX = autSwap * autInvertY * autSwap := by
      apply mulAut_f2_ext <;>
        simp [MulAut.mul_apply, autSwap_genX, autSwap_genY, autInvertY_genX, autInvertY_genY,
          autInvertX_genX, autInvertX_genY]
    rw [hEq]
    exact HybridAutF2.mul_mem (HybridAutF2.mul_mem hS hIY) hS
  rw [eq_top_iff, ← nielsenAutF2_eq_top]
  dsimp only [NielsenAutF2]
  rw [Subgroup.closure_le]
  rintro φ (hGen | ⟨c, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hGen
    rcases hGen with rfl | rfl | rfl | rfl | rfl
    · exact hS
    · exact hIX
    · exact hIY
    · exact hT
    · exact hTY
  · exact innerAut_mem_hybridAutF2 c

/-- Any balanced rank-2 presentation invariant under `autTransvectionX` and `autTwistedReflectY 1`
is invariant under every `φ : MulAut (FreeGroup (Fin 2))`. -/
theorem acEquiv_autF2_of_transvectionX_and_twistedReflectY_one {P : BalancedPresentation 2}
    (hT : ACEquiv (applyAut autTransvectionX P) P)
    (hR : ACEquiv (applyAut (autTwistedReflectY 1) P) P)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ P) P := by
  have hMem : φ ∈ HybridAutF2 := by
    rw [hybridAutF2_eq_top]
    trivial
  refine acEquiv_of_mem_closure
      (S := {autTransvectionX, autTwistedReflectY 1} ∪ Set.range innerAut) ?_ hMem
  rintro ψ (hGen | ⟨c, rfl⟩)
  · rcases hGen with rfl | rfl
    · exact hT
    · exact hR
  · exact acEquiv_innerAut c P

/-- `autTwistedReflectY c` stabilizes `![W, twistedBSRelator a c]` when the twisted
Baumslag–Solitar relator lies in slot 1. -/
theorem acEquiv_autTwistedReflectY_twistedBS_slot1 (a c : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      (applyAut (autTwistedReflectY c) ![W, twistedBSRelator a c])
      ![W, twistedBSRelator a c] := by
  have hSwap0 : ACEquiv ![W, twistedBSRelator a c] ![twistedBSRelator a c, W] :=
    acEquiv_swap_pair W (twistedBSRelator a c)
  exact ACEquiv.trans (acEquiv_applyAut (autTwistedReflectY c) hSwap0)
    (ACEquiv.trans (acEquiv_autTwistedReflectY_twistedBS a c W) hSwap0.symm)

/-- The two-parameter **Hybrid Baumslag–Solitar / Twisted-BS Tower**
`H(a, n) = ⟨x, y | x⁻¹ * y^n * x * (y^(n + 1))⁻¹, x^(a + 1) * y * (x^a)⁻¹ * y⟩` (`a n : ℤ`).
Note that up to first-relator inversion and cyclic permutation, `H(3, 2)` recovers the specific
length-16 presentation `(x y³ x⁻¹ y⁻², x⁴ y x⁻³ y)` studied in Panteleev–Ushakov
(`arXiv:1609.00325`, §6.3 Table 3), while `H(1, n)` and `H(2, n)` recover `AK(n)` and `P₂(n)`. -/
def hybridTower (a n : ℤ) : BalancedPresentation 2 :=
  ![baumslagSolitarRelator n, twistedBSRelator a 1]

/-- Full `Aut(F₂)`-invariance of `hybridTower a n`:
for all integers `a n : ℤ` and every `φ : MulAut (FreeGroup (Fin 2))`,
`ACEquiv (applyAut φ (hybridTower a n)) (hybridTower a n)`. -/
theorem acEquiv_autF2_hybridTower (a n : ℤ) (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (hybridTower a n)) (hybridTower a n) :=
  acEquiv_autF2_of_transvectionX_and_twistedReflectY_one
    (acEquiv_autTransvectionX_baumslagSolitar n (twistedBSRelator a 1))
    (acEquiv_autTwistedReflectY_twistedBS_slot1 a 1 (baumslagSolitarRelator n))
    φ

/-- Left parameter reflection symmetry `H(-a - 1, n) ~_{AC} H(a, n)` (`∀ a n : ℤ`). -/
theorem acEquiv_hybridTower_reflect_left (a n : ℤ) :
    ACEquiv (hybridTower (-a - 1) n) (hybridTower a n) := by
  refine acEquiv_conj_slot1 _ _ (genX ^ (a + 1) * genY) ?_
  dsimp only [twistedBSRelator]
  have h1 : (-a - 1) + 1 = -a := by omega
  have h2 : -a - 1 = -(a + 1) := by omega
  rw [h1, zpow_neg, h2, zpow_neg, inv_inv]
  group

/-- Right parameter reflection symmetry `H(a, -n - 1) ~_{AC} H(a, n)` (`∀ a n : ℤ`). -/
theorem acEquiv_hybridTower_reflect_right (a n : ℤ) :
    ACEquiv (hybridTower a (-n - 1)) (hybridTower a n) := by
  have hAut : ACEquiv (hybridTower a (-n - 1)) (applyAut autInvertBoth (hybridTower a (-n - 1))) :=
    (acEquiv_autF2_hybridTower a (-n - 1) autInvertBoth).symm
  have hPair :
      applyAut autInvertBoth (hybridTower a (-n - 1)) =
        ![autInvertBoth (baumslagSolitarRelator (-n - 1)),
          autInvertBoth (twistedBSRelator a 1)] :=
    applyAut_pair autInvertBoth rfl rfl
  rw [hPair] at hAut
  have h0a :
      ACEquiv
        ![autInvertBoth (baumslagSolitarRelator (-n - 1)), autInvertBoth (twistedBSRelator a 1)]
        ![(autInvertBoth (baumslagSolitarRelator (-n - 1)))⁻¹,
          autInvertBoth (twistedBSRelator a 1)] :=
    acEquiv_inv_slot0 _ _ rfl
  have h0b :
      ACEquiv
        ![(autInvertBoth (baumslagSolitarRelator (-n - 1)))⁻¹,
          autInvertBoth (twistedBSRelator a 1)]
        ![baumslagSolitarRelator n, autInvertBoth (twistedBSRelator a 1)] :=
    acEquiv_conj_slot0 _ _ (genY ^ (n + 1) * genX⁻¹ * (genY ^ n)⁻¹) (by
      dsimp only [baumslagSolitarRelator]
      have hn1 : (-n - 1) + 1 = -n := by omega
      have hn2 : -n - 1 = -(n + 1) := by omega
      rw [hn1, hn2]
      simp only [map_mul, map_inv, map_zpow, autInvertBoth_genX, autInvertBoth_genY,
        zpow_neg, inv_inv]
      group)
  have h1a :
      ACEquiv
        ![baumslagSolitarRelator n, autInvertBoth (twistedBSRelator a 1)]
        ![baumslagSolitarRelator n, (autInvertBoth (twistedBSRelator a 1))⁻¹] :=
    acEquiv_inv_slot1 _ _ rfl
  have h1b :
      ACEquiv
        ![baumslagSolitarRelator n, (autInvertBoth (twistedBSRelator a 1))⁻¹]
        (hybridTower a n) :=
    acEquiv_conj_slot1 _ _ (genX ^ (a + 1)) (by
      dsimp only [twistedBSRelator]
      simp only [map_mul, map_inv, map_zpow, autInvertBoth_genX, autInvertBoth_genY]
      group)
  exact hAut.trans (h0a.trans (h0b.trans (h1a.trans h1b)))

/-- Two-parameter generalized `P₂` Miller–Schupp family `MS(n, x⁻ᵃ y⁻¹ xᵃ y⁻¹)` (`a n : ℤ`).
At `a = 2`, `millerSchuppGenP2 2 n = millerSchuppP2 n`. -/
def millerSchuppGenP2 (a n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n ((genX ^ a)⁻¹ * genY⁻¹ * genX ^ a * genY⁻¹)

/-- Two-parameter generalized `P₅` Miller–Schupp family `MS(n, y xᵃ y x⁻ᵃ)` (`a n : ℤ`).
At `a = 2`, `millerSchuppGenP5 2 n = millerSchuppP5 n`. -/
def millerSchuppGenP5 (a n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ a * genY * (genX ^ a)⁻¹)

/-- `millerSchuppGenP2 a n` is Andrews–Curtis equivalent to `hybridTower a n` (`∀ a n : ℤ`). -/
theorem millerSchuppGenP2_acEquiv_hybridTower (a n : ℤ) :
    ACEquiv (millerSchuppGenP2 a n) (hybridTower a n) := by
  have h1 :
      ACEquiv (millerSchuppGenP2 a n)
        ![baumslagSolitarRelator n, (genX⁻¹ * ((genX ^ a)⁻¹ * genY⁻¹ * genX ^ a * genY⁻¹))⁻¹] :=
    acEquiv_inv_slot1 _ _ rfl
  have h2 :
      ACEquiv
        ![baumslagSolitarRelator n, (genX⁻¹ * ((genX ^ a)⁻¹ * genY⁻¹ * genX ^ a * genY⁻¹))⁻¹]
        (hybridTower a n) :=
    acEquiv_conj_slot1 _ _ (genX ^ (a + 1)) (by
      dsimp only [twistedBSRelator]
      rw [zpow_add, zpow_one]
      group)
  exact h1.trans h2

/-- Full `MulAut (FreeGroup (Fin 2))`-invariance of `millerSchuppGenP2 a n`
for all integers `a n : ℤ`. -/
theorem acEquiv_autF2_millerSchuppGenP2 (a n : ℤ) (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (millerSchuppGenP2 a n)) (millerSchuppGenP2 a n) := by
  have hE := millerSchuppGenP2_acEquiv_hybridTower a n
  exact (acEquiv_applyAut φ hE).trans ((acEquiv_autF2_hybridTower a n φ).trans hE.symm)

/-- `millerSchuppGenP5 a n` is Andrews–Curtis equivalent to `applyAut autInvertY (millerSchuppGenP2 a n)`
for all integers `a n : ℤ`. -/
lemma millerSchuppGenP5_acEquiv_invertY_genP2 (a n : ℤ) :
    ACEquiv (millerSchuppGenP5 a n) (applyAut autInvertY (millerSchuppGenP2 a n)) := by
  let u2 := autInvertY (baumslagSolitarRelator n)
  let v5 := genX⁻¹ * (genY * genX ^ a * genY * (genX ^ a)⁻¹)
  let v2 := autInvertY (genX⁻¹ * ((genX ^ a)⁻¹ * genY⁻¹ * genX ^ a * genY⁻¹))
  have hR : applyAut autInvertY (millerSchuppGenP2 a n) = ![u2, v2] :=
    applyAut_pair autInvertY rfl rfl
  rw [hR]
  have h0a : ACEquiv (millerSchuppGenP5 a n) ![(baumslagSolitarRelator n)⁻¹, v5] :=
    acEquiv_inv_slot0 (baumslagSolitarRelator n) v5 rfl
  have h0b : ACEquiv ![(baumslagSolitarRelator n)⁻¹, v5] ![u2, v5] :=
    acEquiv_conj_slot0 _ v5 ((genY ^ (n + 1))⁻¹) (by
      dsimp only [u2, baumslagSolitarRelator]
      simp only [map_mul, map_inv, map_zpow, autInvertY_genX, autInvertY_genY, inv_zpow]
      group)
  have h1 : ACEquiv ![u2, v5] ![u2, v2] :=
    acEquiv_conj_slot1 u2 v5 ((genX ^ a)⁻¹) (by
      dsimp only [v5, v2]
      simp only [map_zpow, map_mul, map_inv, autInvertY_genX, autInvertY_genY]
      group)
  exact h0a.trans (h0b.trans h1)

/-- Two-parameter equivalence `MS(n, x⁻ᵃ y⁻¹ xᵃ y⁻¹) ~_{AC} MS(n, y xᵃ y x⁻ᵃ)`
for all integers `a n : ℤ`, generalizing `P₂(n) ~_{AC} P₅(n)` (`a = 2`) to all `a : ℤ`. -/
theorem millerSchuppGenP2_acEquiv_millerSchuppGenP5 (a n : ℤ) :
    ACEquiv (millerSchuppGenP2 a n) (millerSchuppGenP5 a n) :=
  (acEquiv_autF2_millerSchuppGenP2 a n autInvertY).symm.trans
    (millerSchuppGenP5_acEquiv_invertY_genP2 a n).symm

/-- The Miller–Schupp family `P₂(n) = MS(n, x⁻² y⁻¹ x² y⁻¹)` (`14_1` at `n = 2`,
`16_2` at `n = 3`, `18_3` at `n = 4`, `20_3` at `n = 5`, `22_4` at `n = 6`, `24_4` at `n = 7`). -/
def millerSchuppP2 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹)

/-- The dual Miller–Schupp family `P₅(n) = MS(n, y x² y x⁻²)` (`14_1` at `n = 2`,
`18_1` at `n = 4`, `20_1` at `n = 5`, `22_1` at `n = 6`, `24_1` at `n = 7`;
Carreras `arXiv:2607.23611` Theorem 2 at `n = 2`). -/
def millerSchuppP5 (n : ℤ) : BalancedPresentation 2 :=
  millerSchupp n (genY * genX ^ 2 * genY * genX⁻¹ ^ 2)

lemma millerSchuppP2_eq_genP2 (n : ℤ) : millerSchuppP2 n = millerSchuppGenP2 2 n := by
  dsimp only [millerSchuppP2, millerSchuppGenP2]
  have hw : genX⁻¹ ^ (2 : ℕ) * genY⁻¹ * genX ^ (2 : ℕ) * genY⁻¹ =
      (genX ^ (2 : ℤ))⁻¹ * genY⁻¹ * genX ^ (2 : ℤ) * genY⁻¹ := by
    change genX⁻¹ ^ (2 : ℕ) * genY⁻¹ * genX ^ (2 : ℕ) * genY⁻¹ =
      (genX ^ (2 : ℕ))⁻¹ * genY⁻¹ * genX ^ (2 : ℕ) * genY⁻¹
    group
  rw [hw]

lemma millerSchuppP5_eq_genP5 (n : ℤ) : millerSchuppP5 n = millerSchuppGenP5 2 n := by
  dsimp only [millerSchuppP5, millerSchuppGenP5]
  have hw : genY * genX ^ (2 : ℕ) * genY * genX⁻¹ ^ (2 : ℕ) =
      genY * genX ^ (2 : ℤ) * genY * (genX ^ (2 : ℤ))⁻¹ := by
    change genY * genX ^ (2 : ℕ) * genY * genX⁻¹ ^ (2 : ℕ) =
      genY * genX ^ (2 : ℕ) * genY * (genX ^ (2 : ℕ))⁻¹
    group
  rw [hw]

/-- Parametric equivalence `P₂(n) ~_{AC} P₅(n)` (`MS(n, x⁻² y⁻¹ x² y⁻¹) ~_{AC} MS(n, y x² y x⁻²)`)
for every integer `n : ℤ`, extending Carreras (`arXiv:2607.23611`, Theorem 2) from `n = 2` to all
`n : ℤ` as the `a = 2` case of `millerSchuppGenP2_acEquiv_millerSchuppGenP5`. -/
theorem millerSchuppP2_acEquiv_millerSchuppP5 (n : ℤ) :
    ACEquiv (millerSchuppP2 n) (millerSchuppP5 n) := by
  rw [millerSchuppP2_eq_genP2, millerSchuppP5_eq_genP5]
  exact millerSchuppGenP2_acEquiv_millerSchuppGenP5 2 n

/-- Full `MulAut (FreeGroup (Fin 2))`-invariance of `millerSchuppP2 n` (`∀ n : ℤ`), covering
Table-2 classes `14_1` (`n = 2`), `16_2` (`n = 3`), `18_3` (`n = 4`), `20_3` (`n = 5`),
`22_4` (`n = 6`), and `24_4` (`n = 7`). -/
theorem acEquiv_autF2_millerSchuppP2 (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (millerSchuppP2 n)) (millerSchuppP2 n) := by
  rw [millerSchuppP2_eq_genP2]
  exact acEquiv_autF2_millerSchuppGenP2 2 n φ

/-- Full `MulAut (FreeGroup (Fin 2))`-invariance of `millerSchuppP5 n` (`∀ n : ℤ`). -/
theorem acEquiv_autF2_millerSchuppP5 (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (millerSchuppP5 n)) (millerSchuppP5 n) := by
  have hP := millerSchuppP2_acEquiv_millerSchuppP5 n
  exact (acEquiv_applyAut φ hP.symm).trans ((acEquiv_autF2_millerSchuppP2 n φ).trans hP)

/-- Collapse #23 (`n = 4`): `MS(4, x⁻² y⁻¹ x² y⁻¹)` (class `18_3`) ~ `MS(4, y x² y x⁻²)` (class `18_1`). -/
theorem collapse_18_3_to_18_1 :
    ACEquiv (millerSchuppP2 4) (millerSchuppP5 4) :=
  millerSchuppP2_acEquiv_millerSchuppP5 4

/-- Collapse #24 (`n = 5`): `MS(5, x⁻² y⁻¹ x² y⁻¹)` (class `20_3`) ~ `MS(5, y x² y x⁻²)` (class `20_1`). -/
theorem collapse_20_3_to_20_1 :
    ACEquiv (millerSchuppP2 5) (millerSchuppP5 5) :=
  millerSchuppP2_acEquiv_millerSchuppP5 5

/-- Collapse #25 (`n = 6`): `MS(6, x⁻² y⁻¹ x² y⁻¹)` (class `22_4`) ~ `MS(6, y x² y x⁻²)` (class `22_1`). -/
theorem collapse_22_4_to_22_1 :
    ACEquiv (millerSchuppP2 6) (millerSchuppP5 6) :=
  millerSchuppP2_acEquiv_millerSchuppP5 6

/-- Collapse #26 (`n = 7`): `MS(7, x⁻² y⁻¹ x² y⁻¹)` (class `24_4`) ~ `MS(7, y x² y x⁻²)` (class `24_1`). -/
theorem collapse_24_4_to_24_1 :
    ACEquiv (millerSchuppP2 7) (millerSchuppP5 7) :=
  millerSchuppP2_acEquiv_millerSchuppP5 7

/-! ### Section 3: `akbulutKirby n ~_{AC} hybridTower 1 n` and Full `Aut(F₂)`-Invariance of `AK(n)` -/

/-- The Akbulut–Kirby presentation series
`AK(n) = ⟨x, y | x^n * (y^(n + 1))⁻¹, x * y * x * y⁻¹ * x⁻¹ * y⁻¹⟩` (`n : ℤ`).
At `n = 3`, `akbulutKirby 3` is `AK(3)` (length-13 benchmark class `13_1`). -/
def akbulutKirby (n : ℤ) : BalancedPresentation 2 :=
  ![genX ^ n * (genY ^ (n + 1))⁻¹, genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹]

private def akBraidRel : FreeGroup (Fin 2) :=
  genX * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹

private lemma acEquiv_akBraid_step (W : FreeGroup (Fin 2)) :
    ACEquiv
      ![(genY⁻¹ * genX * genY) * W, akBraidRel]
      ![(genX * genY * genX⁻¹) * W, akBraidRel] := by
  refine acEquiv_mulInv_slot0 _ _ (W⁻¹ * (genY⁻¹ * genX * genY)⁻¹ * genY⁻¹) ?_
  dsimp only [akBraidRel]
  group

private lemma acEquiv_akBraid_pow_nat :
    ∀ (m : ℕ) (W : FreeGroup (Fin 2)),
      ACEquiv
        ![(genY⁻¹ * genX * genY) ^ m * W, akBraidRel]
        ![(genX * genY * genX⁻¹) ^ m * W, akBraidRel]
  | 0, W => by simp [ACEquiv.refl]
  | m + 1, W => by
    have hL : (genY⁻¹ * genX * genY) ^ (m + 1) * W =
        (genY⁻¹ * genX * genY) * ((genY⁻¹ * genX * genY) ^ m * W) := by
      rw [pow_succ']; group
    rw [hL]
    have h1 := acEquiv_akBraid_step ((genY⁻¹ * genX * genY) ^ m * W)
    have h2 :
        ACEquiv
          ![(genX * genY * genX⁻¹) * ((genY⁻¹ * genX * genY) ^ m * W), akBraidRel]
          ![(genY⁻¹ * genX * genY) ^ m * (W * (genX * genY * genX⁻¹)), akBraidRel] :=
      acEquiv_conj_slot0 _ _ (genX * genY * genX⁻¹)⁻¹ (by group)
    have h3 := acEquiv_akBraid_pow_nat m (W * (genX * genY * genX⁻¹))
    have h4 :
        ACEquiv
          ![(genX * genY * genX⁻¹) ^ m * (W * (genX * genY * genX⁻¹)), akBraidRel]
          ![(genX * genY * genX⁻¹) ^ (m + 1) * W, akBraidRel] :=
      acEquiv_conj_slot0 _ _ (genX * genY * genX⁻¹) (by rw [pow_succ']; group)
    exact h1.trans (h2.trans (h3.trans h4))

private lemma acEquiv_akBraid_zpow (n : ℤ) (W : FreeGroup (Fin 2)) :
    ACEquiv
      ![(genY⁻¹ * genX * genY) ^ n * W, akBraidRel]
      ![(genX * genY * genX⁻¹) ^ n * W, akBraidRel] := by
  cases n with
  | ofNat m => simpa using acEquiv_akBraid_pow_nat m W
  | negSucc m =>
    simp only [zpow_negSucc]
    have h1 :
        ACEquiv
          ![((genY⁻¹ * genX * genY) ^ (m + 1))⁻¹ * W, akBraidRel]
          ![W⁻¹ * (genY⁻¹ * genX * genY) ^ (m + 1), akBraidRel] :=
      acEquiv_inv_slot0 _ _ (by group)
    have h2 :
        ACEquiv
          ![W⁻¹ * (genY⁻¹ * genX * genY) ^ (m + 1), akBraidRel]
          ![(genY⁻¹ * genX * genY) ^ (m + 1) * W⁻¹, akBraidRel] :=
      acEquiv_conj_slot0 _ _ W (by group)
    have h3 := acEquiv_akBraid_pow_nat (m + 1) W⁻¹
    have h4 :
        ACEquiv
          ![(genX * genY * genX⁻¹) ^ (m + 1) * W⁻¹, akBraidRel]
          ![W⁻¹ * (genX * genY * genX⁻¹) ^ (m + 1), akBraidRel] :=
      acEquiv_conj_slot0 _ _ W⁻¹ (by group)
    have h5 :
        ACEquiv
          ![W⁻¹ * (genX * genY * genX⁻¹) ^ (m + 1), akBraidRel]
          ![((genX * genY * genX⁻¹) ^ (m + 1))⁻¹ * W, akBraidRel] :=
      acEquiv_inv_slot0 _ _ (by group)
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private lemma conj_zpow_fg (c u : FreeGroup (Fin 2)) :
    ∀ k : ℤ, (c * u * c⁻¹) ^ k = c * u ^ k * c⁻¹ := by
  have hNat : ∀ m : ℕ, (c * u * c⁻¹) ^ m = c * u ^ m * c⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih]; group
  intro k
  cases k with
  | ofNat m => simp [hNat m]
  | negSucc m =>
    simp only [zpow_negSucc, hNat (m + 1)]
    group

private lemma inv_mul_zpow_mul_fg (a : FreeGroup (Fin 2)) (k : ℤ) :
    a⁻¹ * a ^ k * a = a ^ k := by
  have h1 : a ^ k * a = a ^ (k + 1) := by rw [zpow_add, zpow_one]
  calc
    a⁻¹ * a ^ k * a = a ^ (-1 : ℤ) * (a ^ k * a) := by rw [zpow_neg_one]; group
    _ = a ^ (-1 : ℤ) * a ^ (k + 1) := by rw [h1]
    _ = a ^ ((-1 : ℤ) + (k + 1)) := (zpow_add a (-1) (k + 1)).symm
    _ = a ^ k := by
      have ho : (-1 : ℤ) + (k + 1) = k := by omega
      rw [ho]

/-- For every integer `n : ℤ`, `akbulutKirby n` is Andrews–Curtis equivalent to
`hybridTower 1 n = ⟨x, y | x⁻¹ y^n x = y^(n+1), x² y x⁻¹ y = 1⟩`. -/
theorem akbulutKirby_acEquiv_hybridTower_one (n : ℤ) :
    ACEquiv (akbulutKirby n) (hybridTower 1 n) := by
  have hConj0 :
      ACEquiv (akbulutKirby n)
        ![(genY⁻¹ * genX * genY) ^ n * (genY ^ (n + 1))⁻¹, akBraidRel] :=
    acEquiv_conj_slot0 _ _ genY⁻¹ (by
      have hpow : (genY⁻¹ * genX * genY) ^ n = genY⁻¹ * genX ^ n * genY := by
        simpa [inv_inv] using conj_zpow_fg genY⁻¹ genX n
      rw [hpow]
      have hcomm : genY⁻¹ * (genY ^ (n + 1))⁻¹ * genY = (genY ^ (n + 1))⁻¹ := by
        rw [← zpow_neg, inv_mul_zpow_mul_fg]
      calc
        genY⁻¹ * (genX ^ n * (genY ^ (n + 1))⁻¹) * genY⁻¹⁻¹
            = (genY⁻¹ * genX ^ n * genY) * (genY⁻¹ * (genY ^ (n + 1))⁻¹ * genY) := by group
        _ = (genY⁻¹ * genX ^ n * genY) * (genY ^ (n + 1))⁻¹ := by rw [hcomm])
  have hBraid := acEquiv_akBraid_zpow n (genY ^ (n + 1))⁻¹
  rw [conj_zpow_fg genX genY n] at hBraid
  let φ : MulAut (FreeGroup (Fin 2)) := autInvertX * autTransvectionX⁻¹
  have hφ_x : φ genX = genX⁻¹ * genY⁻¹ := by
    simp only [φ, MulAut.mul_apply, autTransvectionX_inv_genX, map_mul, map_inv,
      autInvertX_genX, autInvertX_genY]
  have hφ_y : φ genY = genY := by
    simp only [φ, MulAut.mul_apply, autTransvectionX_inv_genY, autInvertX_genY]
  have hImg :
      applyAut φ (hybridTower 1 n) =
        ![genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹,
          genX⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * genY] :=
    applyAut_pair φ
      (by
        dsimp only [baumslagSolitarRelator]
        simp only [map_mul, map_inv, map_zpow, hφ_x, hφ_y]
        group)
      (by
        dsimp only [twistedBSRelator]
        have h11 : (1 : ℤ) + 1 = (2 : ℕ) := rfl
        rw [h11, zpow_natCast, pow_two, zpow_one]
        simp only [map_mul, map_inv, hφ_x, hφ_y]
        group)
  have hSlot0 :
      ACEquiv
        ![(genX * genY ^ n * genX⁻¹) * (genY ^ (n + 1))⁻¹, akBraidRel]
        ![genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹, akBraidRel] :=
    acEquiv_conj_slot0 _ _ genY (by
      have hcomm : genY * (genY ^ (n + 1))⁻¹ * genY⁻¹ = (genY ^ (n + 1))⁻¹ := by
        rw [← zpow_neg]
        have h1 : genY * genY ^ (-(n + 1)) = genY ^ ((1 : ℤ) + -(n + 1)) := by
          rw [zpow_add, zpow_one]
        calc
          genY * genY ^ (-(n + 1)) * genY⁻¹
              = genY ^ ((1 : ℤ) + -(n + 1)) * genY ^ (-1 : ℤ) := by
                rw [h1, zpow_neg_one]
          _ = genY ^ ((1 : ℤ) + -(n + 1) + (-1 : ℤ)) := (zpow_add _ _ _).symm
          _ = genY ^ (-(n + 1)) := by
                have ho : (1 : ℤ) + -(n + 1) + (-1 : ℤ) = -(n + 1) := by omega
                rw [ho]
      calc
        genY * ((genX * genY ^ n * genX⁻¹) * (genY ^ (n + 1))⁻¹) * genY⁻¹
            = genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ *
                (genY * (genY ^ (n + 1))⁻¹ * genY⁻¹) := by group
        _ = genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹ := by rw [hcomm])
  have hSlot1a :
      ACEquiv
        ![genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹, akBraidRel]
        ![genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹, akBraidRel⁻¹] :=
    acEquiv_inv_slot1 _ _ rfl
  have hSlot1b :
      ACEquiv
        ![genY * (genX * genY ^ n * genX⁻¹) * genY⁻¹ * (genY ^ (n + 1))⁻¹, akBraidRel⁻¹]
        (applyAut φ (hybridTower 1 n)) := by
    rw [hImg]
    exact acEquiv_conj_slot1 _ _ (genY * genX * genY)⁻¹ (by dsimp only [akBraidRel]; group)
  exact hConj0.trans (hBraid.trans (hSlot0.trans (hSlot1a.trans (hSlot1b.trans
    (acEquiv_autF2_hybridTower 1 n φ)))))

/-- Full `MulAut (FreeGroup (Fin 2))`-invariance of `akbulutKirby n` (`∀ n : ℤ`). -/
theorem acEquiv_autF2_akbulutKirby (n : ℤ) (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (akbulutKirby n)) (akbulutKirby n) := by
  have hE := akbulutKirby_acEquiv_hybridTower_one n
  exact (acEquiv_applyAut φ hE).trans ((acEquiv_autF2_hybridTower 1 n φ).trans hE.symm)

/-- Reflection duality `AK(-n - 1) ~_{AC} AK(n)` for every integer `n : ℤ`. -/
theorem acEquiv_akbulutKirby_reflect (n : ℤ) :
    ACEquiv (akbulutKirby (-n - 1)) (akbulutKirby n) :=
  (akbulutKirby_acEquiv_hybridTower_one (-n - 1)).trans
    ((acEquiv_hybridTower_reflect_right 1 n).trans (akbulutKirby_acEquiv_hybridTower_one n).symm)


end TruthMines.AndrewsCurtisConjecture
