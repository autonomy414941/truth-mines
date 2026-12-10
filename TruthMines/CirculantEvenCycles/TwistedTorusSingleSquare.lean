import TruthMines.CirculantEvenCycles.PathColoring

/-!
# Single-Square 3-ECD Colourings for Odd-Order Twisted Tori and Non-Invertible Circulants

This module proves that every twisted torus `twistedTorusGraph L d s` of odd width `L ≥ 3`,
odd depth `d ≥ 3`, and twist `s < L` admits a local 3-ecd colouring whose third colour class
is supported on the single `1 × 1` square `{(0, 0), (1, 0), (0, 1), (1, 1)}` (vertex support
of cardinality at most `4`). Transporting across `circulantFourEquivTwistedTorus` establishes
the sharp universal support-`4` bound for every connected simple non-invertible 4-regular
circulant graph `C_n(a, b)` of odd order `n ≥ 7`.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-! ### Step-bijection criterion on twisted tori with third-class support tracking -/

theorem exists_isKEcdColoring_three_twistedTorus_with_support
    {L d s : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hd : 3 ≤ d) (_hs : s < L)
    (fH fV : Fin L × Fin d → Fin 6)
    (hvalid : ∀ p, ValidFourTuple
      (fH ((horizStep L d).symm p)) (fH p)
      (fV ((vertStep L d s).symm p)) (fV p)) :
    ∃ F : Sym2 (Fin L × Fin d) → Fin 6,
      IsKEcdColoring (twistedTorusGraph L d s) 3 F ∧
      ∀ p, p ∈ classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3) ↔
        (fH ((horizStep L d).symm p)).val ≥ 4 ∨ (fH p).val ≥ 4 ∨
        (fV ((vertStep L d s).symm p)).val ≥ 4 ∨ (fV p).val ≥ 4 := by
  have hdist : ∀ p : Fin L × Fin d,
      horizStep L d p ≠ p ∧ vertStep L d s p ≠ p ∧
      horizStep L d p ≠ (horizStep L d).symm p ∧
      vertStep L d s p ≠ (vertStep L d s).symm p ∧
      horizStep L d p ≠ vertStep L d s p ∧
      horizStep L d p ≠ (vertStep L d s).symm p ∧
      (horizStep L d).symm p ≠ vertStep L d s p ∧
      (horizStep L d).symm p ≠ (vertStep L d s).symm p := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hv_snd_ne : (vertStep L d s (⟨x, hx⟩, ⟨y, hy⟩)).2.val ≠ y := by
      simp only [vertStep_apply]; split_ifs <;> dsimp only <;> omega
    have hvs_snd_ne : ((vertStep L d s).symm (⟨x, hx⟩, ⟨y, hy⟩)).2.val ≠ y := by
      simp only [vertStep_symm_apply]; split_ifs <;> dsimp only <;> omega
    have hmod_plus : (x + 1) % L = if x + 1 < L then x + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show x + 1 = L by omega, Nat.mod_self]
    have hmod_minus : (x + (L - 1)) % L = if x = 0 then L - 1 else x - 1 := by
      split_ifs with hz
      · subst hz; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show x + (L - 1) = (x - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h1 := congrArg (fun p => p.1.val) h
      simp only [horizStep_apply] at h1; rw [hmod_plus] at h1; split_ifs at h1 <;> omega
    · intro h; exact hv_snd_ne (congrArg (fun p => p.2.val) h)
    · intro h; have h1 := congrArg (fun p => p.1.val) h
      simp only [horizStep_apply, horizStep_symm_apply] at h1
      rw [hmod_plus, hmod_minus] at h1; split_ifs at h1 <;> omega
    · intro h; have h2 := congrArg (fun p => p.2.val) h
      simp only [vertStep_apply, vertStep_symm_apply] at h2
      split_ifs at h2 <;> dsimp only at h2 <;> omega
    · intro h; exact hv_snd_ne (congrArg (fun p => p.2.val) h).symm
    · intro h; exact hvs_snd_ne (congrArg (fun p => p.2.val) h).symm
    · intro h; exact hv_snd_ne (congrArg (fun p => p.2.val) h).symm
    · intro h; exact hvs_snd_ne (congrArg (fun p => p.2.val) h).symm
  have hadj : ∀ p q : Fin L × Fin d, (twistedTorusGraph L d s).Adj p q ↔
      q = horizStep L d p ∨ q = (horizStep L d).symm p ∨
      q = vertStep L d s p ∨ q = (vertStep L d s).symm p := by
    intro p q
    simp only [twistedTorusGraph]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro heq; subst heq
    rcases h with h | h | h | h
    · exact (hdist p).1 h.symm
    · exact (hdist p).1 ((congrArg (horizStep L d) h).trans (Equiv.apply_symm_apply _ _))
    · exact (hdist p).2.1 h.symm
    · exact (hdist p).2.1 ((congrArg (vertStep L d s) h).trans (Equiv.apply_symm_apply _ _))
  exact exists_isKEcdColoring_three_of_stepBijs (horizStep L d) (vertStep L d s)
    hadj hdist fH fV hvalid

theorem exists_threeEcdColoring_support_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {B : ℕ}
    (h : ∃ F : Sym2 V → Fin 6, IsKEcdColoring G 3 F ∧
      (classSupport G F (⟨2, by omega⟩ : Fin 3)).card ≤ B) :
    ∃ F : Sym2 W → Fin 6, IsKEcdColoring H 3 F ∧
      (classSupport H F (⟨2, by omega⟩ : Fin 3)).card ≤ B := by
  rcases h with ⟨F, hcol, hcard⟩
  refine ⟨fun x => F (x.map e.symm), isKEcdColoring_of_iso e hcol, ?_⟩
  rw [classSupport_of_iso e F (⟨2, by omega⟩ : Fin 3), Finset.card_map]
  exact hcard

/-! ### Horizontal reflection isomorphism `T(L, d, L - s) ≃g T(L, d, s)` -/

private def torusRevX (L : ℕ) [NeZero L] (x : Fin L) : Fin L :=
  ⟨(L - x.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩

private lemma torusRevX_invol {L : ℕ} [NeZero L] (x : Fin L) :
    torusRevX L (torusRevX L x) = x := by
  apply Fin.ext
  dsimp only [torusRevX]
  have hx : x.val < L := x.isLt
  by_cases h0 : x.val = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : L - x.val < L),
      show L - (L - x.val) = x.val by omega, Nat.mod_eq_of_lt hx]

def twistedTorusNegTwistIso {L d s : ℕ} [NeZero L] [NeZero d]
    (hL : 2 ≤ L) (hs0 : 0 < s) (hsL : s < L) :
    twistedTorusGraph L d (L - s) ≃g twistedTorusGraph L d s := by
  let φ : (Fin L × Fin d) ≃ (Fin L × Fin d) :=
    { toFun := fun p => (torusRevX L p.1, p.2)
      invFun := fun p => (torusRevX L p.1, p.2)
      left_inv := fun ⟨x, y⟩ => Prod.ext (torusRevX_invol x) rfl
      right_inv := fun ⟨x, y⟩ => Prod.ext (torusRevX_invol x) rfl }
  have hφ_inv : ∀ p, φ (φ p) = p := φ.left_inv
  have hH : ∀ p, φ (horizStep L d p) = (horizStep L d).symm (φ p) := by
    rintro ⟨⟨x, hx⟩, y⟩
    refine Prod.ext (Fin.ext ?_) rfl
    change (L - (x + 1) % L) % L = ((L - x) % L + (L - 1)) % L
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.sub_zero, Nat.mod_self, zero_add]
    · by_cases hlt : x + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : L - (x + 1) < L),
          Nat.mod_eq_of_lt (by omega : L - x < L),
          show L - x + (L - 1) = (L - (x + 1)) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L - (x + 1) < L)]
      · have hx1 : x + 1 = L := by omega
        rw [hx1, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
          show L - x = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < L),
          show 1 + (L - 1) = L by omega, Nat.mod_self]
  have hHs : ∀ p, φ ((horizStep L d).symm p) = horizStep L d (φ p) := by
    intro p
    have h := hH (φ p)
    rw [hφ_inv p] at h
    calc φ ((horizStep L d).symm p)
        = φ (φ (horizStep L d (φ p))) := by rw [h]
      _ = horizStep L d (φ p) := hφ_inv _
  have hV : ∀ p, φ (vertStep L d (L - s) p) = vertStep L d s (φ p) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    simp only [φ, vertStep_apply, Equiv.coe_fn_mk]
    split_ifs with hyd
    · rfl
    · refine Prod.ext (Fin.ext ?_) rfl
      change (L - (x + (L - s)) % L) % L = ((L - x) % L + s) % L
      by_cases hx0 : x = 0
      · subst hx0
        rw [zero_add, Nat.mod_eq_of_lt (by omega : L - s < L),
          show L - (L - s) = s by omega, Nat.sub_zero, Nat.mod_self, zero_add]
      · by_cases hxs : x < s
        · rw [Nat.mod_eq_of_lt (by omega : x + (L - s) < L),
            show L - (x + (L - s)) = s - x by omega,
            Nat.mod_eq_of_lt (by omega : s - x < L),
            Nat.mod_eq_of_lt (by omega : L - x < L),
            show L - x + s = (s - x) + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s - x < L)]
        · by_cases hxeq : x = s
          · subst hxeq
            rw [show x + (L - x) = L by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (by omega : L - x < L),
              show L - x + x = L by omega, Nat.mod_self]
          · rw [show x + (L - s) = (x - s) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x - s < L),
              show L - (x - s) = L + s - x by omega,
              Nat.mod_eq_of_lt (by omega : L + s - x < L),
              Nat.mod_eq_of_lt (by omega : L - x < L),
              show L - x + s = L + s - x by omega,
              Nat.mod_eq_of_lt (by omega : L + s - x < L)]
  have hVs : ∀ p, φ ((vertStep L d (L - s)).symm p) = (vertStep L d s).symm (φ p) := by
    intro p
    let q := (vertStep L d (L - s)).symm p
    have hq : vertStep L d s (φ q) = φ p := by
      rw [← hV q]
      dsimp only [q]
      rw [Equiv.apply_symm_apply]
    calc φ q = (vertStep L d s).symm (vertStep L d s (φ q)) := (Equiv.symm_apply_apply _ _).symm
      _ = (vertStep L d s).symm (φ p) := by rw [hq]
  refine
    { toEquiv := φ
      map_rel_iff' := ?_ }
  intro p q
  simp only [twistedTorusGraph, ne_eq, φ.injective.eq_iff]
  refine and_congr Iff.rfl ?_
  rw [← hHs p, ← hH p, ← hV p, ← hVs p]
  simp only [φ.injective.eq_iff]
  tauto

/-! ### Local concrete 4-tuple and unit-square support helpers -/

private lemma validFourTuple_decide {c₁ c₂ c₃ c₄ : Fin 6} (a₁ a₂ a₃ a₄ : Fin 6)
    (h₁ : c₁ = a₁) (h₂ : c₂ = a₂) (h₃ : c₃ = a₃) (h₄ : c₄ = a₄)
    (hv : ValidFourTuple a₁ a₂ a₃ a₄ := by unfold ValidFourTuple; decide) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  rwa [h₁, h₂, h₃, h₄]

private lemma torusSubOneMod {L x : ℕ} (hL : 2 ≤ L) (hx : x < L) :
    (x + (L - 1)) % L = if x = 0 then L - 1 else x - 1 := by
  split_ifs with hz
  · subst hz; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + (L - 1) = (x - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma torusUnitSquare_support_card_le_four {L d s : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hd : 3 ≤ d)
    (fH fV : Fin L × Fin d → Fin 6)
    (F : Sym2 (Fin L × Fin d) → Fin 6)
    (hsupp : ∀ p, p ∈ classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3) ↔
      (fH ((horizStep L d).symm p)).val ≥ 4 ∨ (fH p).val ≥ 4 ∨
      (fV ((vertStep L d s).symm p)).val ≥ 4 ∨ (fV p).val ≥ 4)
    (hfH4 : ∀ p : Fin L × Fin d, (fH p).val ≥ 4 → p.1.val = 0 ∧ (p.2.val = 0 ∨ p.2.val = 1))
    (hfV4 : ∀ p : Fin L × Fin d, (fV p).val ≥ 4 → p.2.val = 0 ∧ (p.1.val = 0 ∨ p.1.val = 1)) :
    (classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  let p00 : Fin L × Fin d := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p10 : Fin L × Fin d := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin L × Fin d := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p11 : Fin L × Fin d := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let Q : Finset (Fin L × Fin d) := {p00, p10, p01, p11}
  have hsub : classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3) ⊆ Q := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hp
    rw [hsupp] at hp
    simp only [Q, Finset.mem_insert, Finset.mem_singleton]
    have hmk : ∀ {a b : ℕ} (ha : a < L) (hb : b < d),
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ((⟨a, ha⟩, ⟨b, hb⟩) : Fin L × Fin d) = p00 ∨
        ((⟨a, ha⟩, ⟨b, hb⟩) : Fin L × Fin d) = p10 ∨
        ((⟨a, ha⟩, ⟨b, hb⟩) : Fin L × Fin d) = p01 ∨
        ((⟨a, ha⟩, ⟨b, hb⟩) : Fin L × Fin d) = p11 := by
      intro a b ha hb ha01 hb01
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hp with h | h | h | h
    · rcases hfH4 _ h with ⟨hx0, hy01⟩
      simp only [horizStep_symm_apply, torusSubOneMod (by omega) hx] at hx0 hy01
      have hx1 : x = 1 := by split_ifs at hx0 <;> omega
      exact hmk hx hy (Or.inr hx1) hy01
    · rcases hfH4 _ h with ⟨hx0, hy01⟩
      exact hmk hx hy (Or.inl hx0) hy01
    · rcases hfV4 _ h with ⟨hy0, hx01⟩
      simp only [vertStep_symm_apply] at hy0 hx01
      split_ifs at hy0 hx01 with hypos
      · dsimp only at hy0 hx01
        exact hmk hx hy hx01 (Or.inr (by omega))
      · dsimp only at hy0
        omega
    · rcases hfV4 _ h with ⟨hy0, hx01⟩
      exact hmk hx hy hx01 (Or.inl hy0)
  calc (classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3)).card
      ≤ Q.card := Finset.card_le_card hsub
    _ ≤ 4 := by
        dsimp only [Q]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp

/-! ### Construction A: Unit twist `s = 1` for arbitrary odd `L ≥ 3` and odd `d ≥ 3` -/

private def torusRowZeroFH (x : ℕ) : Fin 6 :=
  if x = 0 then 4 else if x % 2 = 1 then 0 else 2

private def torusRowZeroFV (x : ℕ) : Fin 6 :=
  if x = 0 ∨ x = 1 then 5 else 1

private def torusUnitTwistFH {L d : ℕ} (p : Fin L × Fin d) : Fin 6 :=
  if p.2.val = 0 then torusRowZeroFH p.1.val
  else if p.2.val = 1 then
    if p.1.val = 0 then 4 else if p.1.val % 2 = 1 then 3 else 2
  else
    if p.1.val = 0 then 0 else if p.1.val % 2 = 1 then 1 else 2

private def torusUnitTwistFV {L d : ℕ} (p : Fin L × Fin d) : Fin 6 :=
  if p.2.val = 0 then torusRowZeroFV p.1.val
  else if p.2.val % 2 = 1 then
    if p.1.val = 0 then 3 else if p.1.val = 1 then 2 else 0
  else
    if p.1.val = 0 then 1 else 3

theorem twistedTorus_unitTwist_hasThreeEcd_support_le_four {L d : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d) :
    ∃ F : Sym2 (Fin L × Fin d) → Fin 6,
      IsKEcdColoring (twistedTorusGraph L d 1) 3 F ∧
      (classSupport (twistedTorusGraph L d 1) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hoddL with ⟨kL, hkL⟩
  rcases hoddD with ⟨kD, hkD⟩
  have hvalid : ∀ p : Fin L × Fin d, ValidFourTuple
      (torusUnitTwistFH ((horizStep L d).symm p)) (torusUnitTwistFH p)
      (torusUnitTwistFV ((vertStep L d 1).symm p)) (torusUnitTwistFV p) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have h1mod : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hy0 : y = 0
    · subst hy0
      by_cases hx0 : x = 0
      · subst hx0
        refine validFourTuple_decide 2 4 3 5 ?_ ?_ ?_ ?_
        · simp [torusUnitTwistFH, torusRowZeroFH, horizStep_symm_apply,
            Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
            show (L - 1) % 2 = 0 by omega]
        · simp [torusUnitTwistFH, torusRowZeroFH]
        · simp [torusUnitTwistFV, vertStep_symm_apply, h1mod,
            Nat.mod_eq_of_lt (by omega : L - 1 < L),
            show d - 1 ≠ 0 by omega, show (d - 1) % 2 = 0 by omega, show L - 1 ≠ 0 by omega]
        · simp [torusUnitTwistFV, torusRowZeroFV]
      · by_cases hx1 : x = 1
        · subst hx1
          refine validFourTuple_decide 4 0 1 5 ?_ ?_ ?_ ?_
          · simp [torusUnitTwistFH, torusRowZeroFH, horizStep_symm_apply,
              show 1 + (L - 1) = L by omega]
          · simp [torusUnitTwistFH, torusRowZeroFH]
          · simp [torusUnitTwistFV, vertStep_symm_apply, h1mod,
              show 1 + (L - 1) = L by omega, show d - 1 ≠ 0 by omega,
              show (d - 1) % 2 = 0 by omega]
          · simp [torusUnitTwistFV, torusRowZeroFV]
        · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
          · refine validFourTuple_decide 0 2 3 1 ?_ ?_ ?_ ?_
            · simp [torusUnitTwistFH, torusRowZeroFH, horizStep_symm_apply,
                torusSubOneMod (by omega) hx, hx0, show x - 1 ≠ 0 by omega,
                show (x - 1) % 2 = 1 by omega]
            · simp [torusUnitTwistFH, torusRowZeroFH, hx0, hxev]
            · simp [torusUnitTwistFV, vertStep_symm_apply, h1mod,
                torusSubOneMod (by omega) hx, hx0, show d - 1 ≠ 0 by omega,
                show (d - 1) % 2 = 0 by omega, show x - 1 ≠ 0 by omega]
            · simp [torusUnitTwistFV, torusRowZeroFV, hx0, hx1]
          · refine validFourTuple_decide 2 0 3 1 ?_ ?_ ?_ ?_
            · simp [torusUnitTwistFH, torusRowZeroFH, horizStep_symm_apply,
                torusSubOneMod (by omega) hx, hx0, show x - 1 ≠ 0 by omega,
                show (x - 1) % 2 = 0 by omega]
            · simp [torusUnitTwistFH, torusRowZeroFH, hx0, hxod]
            · simp [torusUnitTwistFV, vertStep_symm_apply, h1mod,
                torusSubOneMod (by omega) hx, hx0, show d - 1 ≠ 0 by omega,
                show (d - 1) % 2 = 0 by omega, show x - 1 ≠ 0 by omega]
            · simp [torusUnitTwistFV, torusRowZeroFV, hx0, hx1]
    · by_cases hy1 : y = 1
      · subst hy1
        by_cases hx0 : x = 0
        · subst hx0
          refine validFourTuple_decide 2 4 5 3 ?_ ?_ ?_ ?_
          · simp [torusUnitTwistFH, horizStep_symm_apply,
              Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
              show (L - 1) % 2 = 0 by omega]
          · simp [torusUnitTwistFH]
          · simp [torusUnitTwistFV, torusRowZeroFV, vertStep_symm_apply]
          · simp [torusUnitTwistFV]
        · by_cases hx1 : x = 1
          · subst hx1
            refine validFourTuple_decide 4 3 5 2 ?_ ?_ ?_ ?_
            · simp [torusUnitTwistFH, horizStep_symm_apply, show 1 + (L - 1) = L by omega]
            · simp [torusUnitTwistFH]
            · simp [torusUnitTwistFV, torusRowZeroFV, vertStep_symm_apply]
            · simp [torusUnitTwistFV]
          · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
            · refine validFourTuple_decide 3 2 1 0 ?_ ?_ ?_ ?_
              · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 1 by omega]
              · simp [torusUnitTwistFH, hx0, hxev]
              · simp [torusUnitTwistFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
              · simp [torusUnitTwistFV, hx0, hx1]
            · refine validFourTuple_decide 2 3 1 0 ?_ ?_ ?_ ?_
              · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 0 by omega]
              · simp [torusUnitTwistFH, hx0, hxod]
              · simp [torusUnitTwistFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
              · simp [torusUnitTwistFV, hx0, hx1]
      · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hyev | hyod
        · by_cases hx0 : x = 0
          · subst hx0
            refine validFourTuple_decide 2 0 3 1 ?_ ?_ ?_ ?_
            · simp [torusUnitTwistFH, horizStep_symm_apply, hy0, hy1,
                Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
                show (L - 1) % 2 = 0 by omega]
            · simp [torusUnitTwistFH, hy0, hy1]
            · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega]
            · simp [torusUnitTwistFV, hy0, hyev]
          · by_cases hx1 : x = 1
            · subst hx1
              refine validFourTuple_decide 0 1 2 3 ?_ ?_ ?_ ?_
              · simp [torusUnitTwistFH, horizStep_symm_apply, hy0, hy1,
                  show 1 + (L - 1) = L by omega]
              · simp [torusUnitTwistFH, hy0, hy1]
              · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega]
              · simp [torusUnitTwistFV, hy0, hyev]
            · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
              · refine validFourTuple_decide 1 2 0 3 ?_ ?_ ?_ ?_
                · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                    hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 1 by omega]
                · simp [torusUnitTwistFH, hy0, hy1, hx0, hxev]
                · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                    show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hx0, hx1]
                · simp [torusUnitTwistFV, hy0, hyev, hx0]
              · refine validFourTuple_decide 2 1 0 3 ?_ ?_ ?_ ?_
                · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                    hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 0 by omega]
                · simp [torusUnitTwistFH, hy0, hy1, hx0, hxod]
                · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                    show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hx0, hx1]
                · simp [torusUnitTwistFV, hy0, hyev, hx0]
        · by_cases hx0 : x = 0
          · subst hx0
            refine validFourTuple_decide 2 0 1 3 ?_ ?_ ?_ ?_
            · simp [torusUnitTwistFH, horizStep_symm_apply, hy0, hy1,
                Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
                show (L - 1) % 2 = 0 by omega]
            · simp [torusUnitTwistFH, hy0, hy1]
            · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega]
            · simp [torusUnitTwistFV, hy0, hyod]
          · by_cases hx1 : x = 1
            · subst hx1
              refine validFourTuple_decide 0 1 3 2 ?_ ?_ ?_ ?_
              · simp [torusUnitTwistFH, horizStep_symm_apply, hy0, hy1,
                  show 1 + (L - 1) = L by omega]
              · simp [torusUnitTwistFH, hy0, hy1]
              · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega]
              · simp [torusUnitTwistFV, hy0, hyod]
            · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
              · refine validFourTuple_decide 1 2 3 0 ?_ ?_ ?_ ?_
                · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                    hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 1 by omega]
                · simp [torusUnitTwistFH, hy0, hy1, hx0, hxev]
                · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                    show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hx0]
                · simp [torusUnitTwistFV, hy0, hyod, hx0, hx1]
              · refine validFourTuple_decide 2 1 3 0 ?_ ?_ ?_ ?_
                · simp [torusUnitTwistFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                    hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show (x - 1) % 2 = 0 by omega]
                · simp [torusUnitTwistFH, hy0, hy1, hx0, hxod]
                · simp [torusUnitTwistFV, vertStep_symm_apply, show 0 < y by omega,
                    show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hx0]
                · simp [torusUnitTwistFV, hy0, hyod, hx0, hx1]
  rcases exists_isKEcdColoring_three_twistedTorus_with_support hL hd (by omega)
      torusUnitTwistFH torusUnitTwistFV hvalid with ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, torusUnitSquare_support_card_le_four hL hd
    torusUnitTwistFH torusUnitTwistFV F hsupp ?_ ?_⟩
  · rintro ⟨⟨x, _⟩, ⟨y, _⟩⟩ hge
    unfold torusUnitTwistFH torusRowZeroFH at hge
    split_ifs at hge <;> simp_all
  · rintro ⟨⟨x, _⟩, ⟨y, _⟩⟩ hge
    unfold torusUnitTwistFV torusRowZeroFV at hge
    split_ifs at hge <;> simp_all

/-! ### Construction B: Odd defect `z = 1` (`s = 0`) or `z = L + 1 - s` (odd `3 ≤ s < L`) -/

private def torusOddDefectFH {L d : ℕ} (z : ℕ) (p : Fin L × Fin d) : Fin 6 :=
  if p.2.val = 0 then torusRowZeroFH p.1.val
  else if p.2.val = 1 then
    if p.1.val = 0 then 4
    else if p.1.val < z then (if p.1.val % 2 = 1 then 3 else 0)
    else if p.1.val = z then 2
    else if p.1.val % 2 = 1 then 0 else 3
  else
    if p.1.val = 0 then 0
    else if p.1.val < z then (if p.1.val % 2 = 1 then 1 else 0)
    else if p.1.val = z then 2
    else if p.1.val % 2 = 1 then 0 else 1

private def torusOddDefectFV {L d : ℕ} (z : ℕ) (p : Fin L × Fin d) : Fin 6 :=
  if p.2.val = 0 then torusRowZeroFV p.1.val
  else if p.2.val % 2 = 1 then
    if p.1.val < z then 2
    else if p.1.val = z then 3
    else if p.1.val = z + 1 then 0
    else 2
  else
    if p.1.val = z then 1 else 3

private lemma torusWrapDefectEq_iff {L s x : ℕ}
    (hx : x < L) (hs : s = 0 ∨ (3 ≤ s ∧ s < L)) :
    (x + (L - s % L)) % L = (if s = 0 then 1 else L + 1 - s) ↔ x = 1 := by
  rcases hs with rfl | ⟨hs3, hsL⟩
  · simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx, ↓reduceIte]
  · have hs0 : s ≠ 0 := by omega
    simp only [hs0, ↓reduceIte, Nat.mod_eq_of_lt hsL]
    constructor
    · intro h
      by_cases hx0 : x = 0
      · subst hx0; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases hxs : x < s
        · rw [Nat.mod_eq_of_lt (by omega : x + (L - s) < L)] at h; omega
        · rw [show x + (L - s) = (x - s) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x - s < L)] at h; omega
    · rintro rfl
      rw [show 1 + (L - s) = L + 1 - s by omega]
      exact Nat.mod_eq_of_lt (by omega)

private lemma torusOddDefect_valid_rowZero {L d s z x : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hLeven : (L - 1) % 2 = 0)
    (hd : 3 ≤ d) (hdeven : (d - 1) % 2 = 0)
    (hx : x < L) (hy : 0 < d)
    (hwrap : (x + (L - s % L)) % L = z ↔ x = 1) :
    let p : Fin L × Fin d := (⟨x, hx⟩, ⟨0, hy⟩)
    ValidFourTuple
      (torusOddDefectFH z ((horizStep L d).symm p)) (torusOddDefectFH z p)
      (torusOddDefectFV z ((vertStep L d s).symm p)) (torusOddDefectFV z p) := by
  intro p
  by_cases hx0 : x = 0
  · subst hx0
    have hnw : (L - s % L) % L ≠ z := by
      intro h; have hw := hwrap.mp (by simpa only [zero_add] using h); omega
    refine validFourTuple_decide 2 4 3 5 ?_ ?_ ?_ ?_
    · simp [p, torusOddDefectFH, torusRowZeroFH, horizStep_symm_apply,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega, hLeven]
    · simp [p, torusOddDefectFH, torusRowZeroFH]
    · simp [p, torusOddDefectFV, vertStep_symm_apply, show d - 1 ≠ 0 by omega, hdeven, hnw]
    · simp [p, torusOddDefectFV, torusRowZeroFV]
  · by_cases hx1 : x = 1
    · subst hx1
      have hw : (1 + (L - s % L)) % L = z := hwrap.mpr rfl
      refine validFourTuple_decide 4 0 1 5 ?_ ?_ ?_ ?_
      · simp [p, torusOddDefectFH, torusRowZeroFH, horizStep_symm_apply,
          show 1 + (L - 1) = L by omega]
      · simp [p, torusOddDefectFH, torusRowZeroFH]
      · simp [p, torusOddDefectFV, vertStep_symm_apply, show d - 1 ≠ 0 by omega, hdeven, hw]
      · simp [p, torusOddDefectFV, torusRowZeroFV]
    · have hnw : (x + (L - s % L)) % L ≠ z := fun h => hx1 (hwrap.mp h)
      rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
      · refine validFourTuple_decide 0 2 3 1 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, torusRowZeroFH, horizStep_symm_apply,
            torusSubOneMod (by omega) hx, hx0, show x - 1 ≠ 0 by omega,
            show (x - 1) % 2 = 1 by omega]
        · simp [p, torusOddDefectFH, torusRowZeroFH, hx0, hxev]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show d - 1 ≠ 0 by omega, hdeven, hnw]
        · simp [p, torusOddDefectFV, torusRowZeroFV, hx0, hx1]
      · refine validFourTuple_decide 2 0 3 1 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, torusRowZeroFH, horizStep_symm_apply,
            torusSubOneMod (by omega) hx, hx0, show x - 1 ≠ 0 by omega,
            show (x - 1) % 2 = 0 by omega]
        · simp [p, torusOddDefectFH, torusRowZeroFH, hx0, hxod]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show d - 1 ≠ 0 by omega, hdeven, hnw]
        · simp [p, torusOddDefectFV, torusRowZeroFV, hx0, hx1]

private lemma torusOddDefect_valid_rowOne {L d s z x : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hLeven : (L - 1) % 2 = 0)
    (hz1 : 1 ≤ z) (hzL : z ≤ L - 2) (hzod : z % 2 = 1)
    (hx : x < L) (hy : 1 < d) :
    let p : Fin L × Fin d := (⟨x, hx⟩, ⟨1, hy⟩)
    ValidFourTuple
      (torusOddDefectFH z ((horizStep L d).symm p)) (torusOddDefectFH z p)
      (torusOddDefectFV z ((vertStep L d s).symm p)) (torusOddDefectFV z p) := by
  intro p
  by_cases hx0 : x = 0
  · subst hx0
    refine validFourTuple_decide 3 4 5 2 ?_ ?_ ?_ ?_
    · simp [p, torusOddDefectFH, horizStep_symm_apply,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
        show ¬ (L - 1 < z) by omega, show L - 1 ≠ z by omega, hLeven]
    · simp [p, torusOddDefectFH]
    · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply]
    · simp [p, torusOddDefectFV, show 0 < z by omega]
  · by_cases hx1 : x = 1
    · subst hx1
      by_cases hzeq1 : z = 1
      · refine validFourTuple_decide 4 2 5 3 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, hzeq1]
        · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply]
        · simp [p, torusOddDefectFV, hzeq1]
      · refine validFourTuple_decide 4 3 5 2 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, show 1 < z by omega]
        · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply]
        · simp [p, torusOddDefectFV, show 1 < z by omega]
    · by_cases hxz_lt : x < z
      · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
        · refine validFourTuple_decide 3 0 1 2 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega, show (x - 1) % 2 = 1 by omega]
          · simp [p, torusOddDefectFH, hx0, hxz_lt, hxev]
          · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
          · simp [p, torusOddDefectFV, hxz_lt]
        · refine validFourTuple_decide 0 3 1 2 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega, show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hx0, hxz_lt, hxod]
          · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
          · simp [p, torusOddDefectFV, hxz_lt]
      · by_cases hxz_eq : x = z
        · refine validFourTuple_decide 0 2 1 3 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega, show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hxz_eq, show z ≠ 0 by omega]
          · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
          · simp [p, torusOddDefectFV, hxz_eq]
        · by_cases hxz1 : x = z + 1
          · refine validFourTuple_decide 2 3 1 0 ?_ ?_ ?_ ?_
            · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                hx0, show x - 1 = z by omega, show z ≠ 0 by omega]
            · simp [p, torusOddDefectFH, hx0, hxz_lt, hxz_eq, show x % 2 = 0 by omega]
            · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
            · simp [p, torusOddDefectFV, hxz1]
          · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
            · refine validFourTuple_decide 0 3 1 2 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 1 by omega]
              · simp [p, torusOddDefectFH, hx0, hxz_lt, hxz_eq, hxev]
              · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
              · simp [p, torusOddDefectFV, hxz_lt, hxz_eq, hxz1]
            · refine validFourTuple_decide 3 0 1 2 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 0 by omega]
              · simp [p, torusOddDefectFH, hx0, hxz_lt, hxz_eq, hxod]
              · simp [p, torusOddDefectFV, torusRowZeroFV, vertStep_symm_apply, hx0, hx1]
              · simp [p, torusOddDefectFV, hxz_lt, hxz_eq, hxz1]

private lemma torusOddDefect_valid_evenRow {L d s z x y : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hLeven : (L - 1) % 2 = 0)
    (hz1 : 1 ≤ z) (hzL : z ≤ L - 2) (hzod : z % 2 = 1)
    (hx : x < L) (hy : y < d) (hy2 : 2 ≤ y) (hyev : y % 2 = 0) :
    let p : Fin L × Fin d := (⟨x, hx⟩, ⟨y, hy⟩)
    ValidFourTuple
      (torusOddDefectFH z ((horizStep L d).symm p)) (torusOddDefectFH z p)
      (torusOddDefectFV z ((vertStep L d s).symm p)) (torusOddDefectFV z p) := by
  intro p
  have hy0 : y ≠ 0 := by omega
  have hy1 : y ≠ 1 := by omega
  by_cases hx0 : x = 0
  · subst hx0
    refine validFourTuple_decide 1 0 2 3 ?_ ?_ ?_ ?_
    · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
        show ¬ (L - 1 < z) by omega, show L - 1 ≠ z by omega, hLeven]
    · simp [p, torusOddDefectFH, hy0, hy1]
    · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
        show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, show 0 < z by omega]
    · simp [p, torusOddDefectFV, hy0, hyev, show 0 ≠ z by omega]
  · by_cases hx1 : x = 1
    · subst hx1
      by_cases hzeq1 : z = 1
      · refine validFourTuple_decide 0 2 3 1 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
            show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, hy0, hy1, hzeq1]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
            show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hzeq1]
        · simp [p, torusOddDefectFV, hy0, hyev, hzeq1]
      · refine validFourTuple_decide 0 1 2 3 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
            show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, hy0, hy1, show 1 < z by omega]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
            show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, show 1 < z by omega]
        · simp [p, torusOddDefectFV, hy0, hyev, show 1 ≠ z by omega]
    · by_cases hxz_lt : x < z
      · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
        · refine validFourTuple_decide 1 0 2 3 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 1 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxev]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz_lt]
          · simp [p, torusOddDefectFV, hy0, hyev, show x ≠ z by omega]
        · refine validFourTuple_decide 0 1 2 3 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxod]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz_lt]
          · simp [p, torusOddDefectFV, hy0, hyev, show x ≠ z by omega]
      · by_cases hxz_eq : x = z
        · refine validFourTuple_decide 0 2 3 1 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hxz_eq, show z ≠ 0 by omega]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz_eq]
          · simp [p, torusOddDefectFV, hy0, hyev, hxz_eq]
        · by_cases hxz1 : x = z + 1
          · refine validFourTuple_decide 2 1 0 3 ?_ ?_ ?_ ?_
            · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                hy0, hy1, hx0, show x - 1 = z by omega, show z ≠ 0 by omega]
            · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, show x % 2 = 0 by omega]
            · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz1]
            · simp [p, torusOddDefectFV, hy0, hyev, hxz_eq]
          · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
            · refine validFourTuple_decide 0 1 2 3 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 1 by omega]
              · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, hxev]
              · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz_lt, hxz_eq, hxz1]
              · simp [p, torusOddDefectFV, hy0, hyev, hxz_eq]
            · refine validFourTuple_decide 1 0 2 3 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 0 by omega]
              · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, hxod]
              · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 1 by omega, hxz_lt, hxz_eq, hxz1]
              · simp [p, torusOddDefectFV, hy0, hyev, hxz_eq]

private lemma torusOddDefect_valid_oddRow {L d s z x y : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hLeven : (L - 1) % 2 = 0)
    (hz1 : 1 ≤ z) (hzL : z ≤ L - 2) (hzod : z % 2 = 1)
    (hx : x < L) (hy : y < d) (hy2 : 2 ≤ y) (hyod : y % 2 = 1) :
    let p : Fin L × Fin d := (⟨x, hx⟩, ⟨y, hy⟩)
    ValidFourTuple
      (torusOddDefectFH z ((horizStep L d).symm p)) (torusOddDefectFH z p)
      (torusOddDefectFV z ((vertStep L d s).symm p)) (torusOddDefectFV z p) := by
  intro p
  have hy0 : y ≠ 0 := by omega
  have hy1 : y ≠ 1 := by omega
  by_cases hx0 : x = 0
  · subst hx0
    refine validFourTuple_decide 1 0 3 2 ?_ ?_ ?_ ?_
    · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
        Nat.mod_eq_of_lt (by omega : L - 1 < L), show L - 1 ≠ 0 by omega,
        show ¬ (L - 1 < z) by omega, show L - 1 ≠ z by omega, hLeven]
    · simp [p, torusOddDefectFH, hy0, hy1]
    · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
        show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, show 0 ≠ z by omega]
    · simp [p, torusOddDefectFV, hy0, hyod, show 0 < z by omega]
  · by_cases hx1 : x = 1
    · subst hx1
      by_cases hzeq1 : z = 1
      · refine validFourTuple_decide 0 2 1 3 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
            show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, hy0, hy1, hzeq1]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
            show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hzeq1]
        · simp [p, torusOddDefectFV, hy0, hyod, hzeq1]
      · refine validFourTuple_decide 0 1 3 2 ?_ ?_ ?_ ?_
        · simp [p, torusOddDefectFH, horizStep_symm_apply, hy0, hy1,
            show 1 + (L - 1) = L by omega]
        · simp [p, torusOddDefectFH, hy0, hy1, show 1 < z by omega]
        · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
            show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, show 1 ≠ z by omega]
        · simp [p, torusOddDefectFV, hy0, hyod, show 1 < z by omega]
    · by_cases hxz_lt : x < z
      · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
        · refine validFourTuple_decide 1 0 3 2 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 1 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxev]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, show x ≠ z by omega]
          · simp [p, torusOddDefectFV, hy0, hyod, hxz_lt]
        · refine validFourTuple_decide 0 1 3 2 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxod]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, show x ≠ z by omega]
          · simp [p, torusOddDefectFV, hy0, hyod, hxz_lt]
      · by_cases hxz_eq : x = z
        · refine validFourTuple_decide 0 2 1 3 ?_ ?_ ?_ ?_
          · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
              hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show x - 1 < z by omega,
              show (x - 1) % 2 = 0 by omega]
          · simp [p, torusOddDefectFH, hy0, hy1, hxz_eq, show z ≠ 0 by omega]
          · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
              show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hxz_eq]
          · simp [p, torusOddDefectFV, hy0, hyod, hxz_eq]
        · by_cases hxz1 : x = z + 1
          · refine validFourTuple_decide 2 1 3 0 ?_ ?_ ?_ ?_
            · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                hy0, hy1, hx0, show x - 1 = z by omega, show z ≠ 0 by omega]
            · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, show x % 2 = 0 by omega]
            · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hxz_eq]
            · simp [p, torusOddDefectFV, hy0, hyod, hxz1]
          · rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hxev | hxod
            · refine validFourTuple_decide 0 1 3 2 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 1 by omega]
              · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, hxev]
              · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hxz_eq]
              · simp [p, torusOddDefectFV, hy0, hyod, hxz_lt, hxz_eq, hxz1]
            · refine validFourTuple_decide 1 0 3 2 ?_ ?_ ?_ ?_
              · simp [p, torusOddDefectFH, horizStep_symm_apply, torusSubOneMod (by omega) hx,
                  hy0, hy1, hx0, show x - 1 ≠ 0 by omega, show ¬ (x - 1 < z) by omega,
                  show x - 1 ≠ z by omega, show (x - 1) % 2 = 0 by omega]
              · simp [p, torusOddDefectFH, hy0, hy1, hx0, hxz_lt, hxz_eq, hxod]
              · simp [p, torusOddDefectFV, vertStep_symm_apply, show 0 < y by omega,
                  show y - 1 ≠ 0 by omega, show (y - 1) % 2 = 0 by omega, hxz_eq]
              · simp [p, torusOddDefectFV, hy0, hyod, hxz_lt, hxz_eq, hxz1]

theorem twistedTorus_oddDefect_hasThreeEcd_support_le_four {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs_lt : s < L) (hs : s = 0 ∨ (3 ≤ s ∧ s % 2 = 1)) :
    ∃ F : Sym2 (Fin L × Fin d) → Fin 6,
      IsKEcdColoring (twistedTorusGraph L d s) 3 F ∧
      (classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hoddL with ⟨kL, hkL⟩
  rcases hoddD with ⟨kD, hkD⟩
  let z : ℕ := if s = 0 then 1 else L + 1 - s
  have hz1 : 1 ≤ z := by
    dsimp only [z]; rcases hs with rfl | _
    · simp
    · have hs0 : s ≠ 0 := by omega
      simp only [hs0, ↓reduceIte]; omega
  have hzL : z ≤ L - 2 := by
    dsimp only [z]; rcases hs with rfl | _
    · simp; omega
    · have hs0 : s ≠ 0 := by omega
      simp only [hs0, ↓reduceIte]; omega
  have hzod : z % 2 = 1 := by
    dsimp only [z]; rcases hs with rfl | ⟨_, hsod⟩
    · simp
    · have hs0 : s ≠ 0 := by omega
      simp only [hs0, ↓reduceIte]; omega
  have hs_cases : s = 0 ∨ (3 ≤ s ∧ s < L) := by
    rcases hs with rfl | ⟨hs3, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hs3, hs_lt⟩
  have hvalid : ∀ p : Fin L × Fin d, ValidFourTuple
      (torusOddDefectFH z ((horizStep L d).symm p)) (torusOddDefectFH z p)
      (torusOddDefectFV z ((vertStep L d s).symm p)) (torusOddDefectFV z p) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    by_cases hy0 : y = 0
    · subst hy0
      exact torusOddDefect_valid_rowZero hL (by omega) hd (by omega) hx hy
        (torusWrapDefectEq_iff hx hs_cases)
    · by_cases hy1 : y = 1
      · subst hy1
        exact torusOddDefect_valid_rowOne hL (by omega) hz1 hzL hzod hx hy
      · rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hyev | hyod
        · exact torusOddDefect_valid_evenRow hL (by omega) hz1 hzL hzod hx hy (by omega) hyev
        · exact torusOddDefect_valid_oddRow hL (by omega) hz1 hzL hzod hx hy (by omega) hyod
  rcases exists_isKEcdColoring_three_twistedTorus_with_support hL hd hs_lt
      (torusOddDefectFH z) (torusOddDefectFV z) hvalid with ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, torusUnitSquare_support_card_le_four hL hd
    (torusOddDefectFH z) (torusOddDefectFV z) F hsupp ?_ ?_⟩
  · rintro ⟨⟨x, _⟩, ⟨y, _⟩⟩ hge
    dsimp only [torusOddDefectFH, torusRowZeroFH] at hge
    by_cases hy0 : y = 0
    · simp only [hy0, ↓reduceIte] at hge
      by_cases hx0 : x = 0
      · exact ⟨hx0, Or.inl hy0⟩
      · simp only [hx0, ↓reduceIte] at hge; split_ifs at hge <;> exfalso <;> omega
    · by_cases hy1 : y = 1
      · simp only [hy1, ↓reduceIte] at hge
        by_cases hx0 : x = 0
        · exact ⟨hx0, Or.inr hy1⟩
        · simp only [hx0, ↓reduceIte] at hge; split_ifs at hge <;> exfalso <;> omega
      · simp only [hy0, hy1, ↓reduceIte] at hge; split_ifs at hge <;> exfalso <;> omega
  · rintro ⟨⟨x, _⟩, ⟨y, _⟩⟩ hge
    dsimp only [torusOddDefectFV, torusRowZeroFV] at hge
    by_cases hy0 : y = 0
    · simp only [hy0, ↓reduceIte] at hge
      by_cases hx01 : x = 0 ∨ x = 1
      · exact ⟨hy0, hx01⟩
      · simp only [hx01, ↓reduceIte] at hge; exfalso; omega
    · simp only [hy0, ↓reduceIte] at hge; split_ifs at hge <;> exfalso <;> omega

/-! ### Universal support-`4` theorem for odd-order twisted tori and non-invertible circulants -/

theorem twistedTorus_odd_hasThreeEcd_support_le_four {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d) (hs_lt : s < L) :
    ∃ F : Sym2 (Fin L × Fin d) → Fin 6,
      IsKEcdColoring (twistedTorusGraph L d s) 3 F ∧
      (classSupport (twistedTorusGraph L d s) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  by_cases hs0 : s = 0
  · subst hs0
    exact twistedTorus_oddDefect_hasThreeEcd_support_le_four hoddL hL hoddD hd hs_lt (Or.inl rfl)
  · by_cases hs1 : s = 1
    · subst hs1
      exact twistedTorus_unitTwist_hasThreeEcd_support_le_four hoddL hL hoddD hd
    · rcases (by omega : s % 2 = 1 ∨ s % 2 = 0) with hsod | hsev
      · exact twistedTorus_oddDefect_hasThreeEcd_support_le_four hoddL hL hoddD hd hs_lt
          (Or.inr ⟨by omega, hsod⟩)
      · rcases hoddL with ⟨kL, hkL⟩
        have hs'_lt : L - s < L := by omega
        have hres' :
            ∃ F : Sym2 (Fin L × Fin d) → Fin 6,
              IsKEcdColoring (twistedTorusGraph L d (L - s)) 3 F ∧
              (classSupport (twistedTorusGraph L d (L - s)) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
          by_cases hs'1 : L - s = 1
          · rw [hs'1]
            exact twistedTorus_unitTwist_hasThreeEcd_support_le_four ⟨kL, hkL⟩ hL hoddD hd
          · exact twistedTorus_oddDefect_hasThreeEcd_support_le_four ⟨kL, hkL⟩ hL hoddD hd hs'_lt
              (Or.inr ⟨by omega, by omega⟩)
        exact exists_threeEcdColoring_support_le_of_iso
          (twistedTorusNegTwistIso (by omega) (by omega) hs_lt) hres'

private lemma odd_of_dvd_odd_nat {d n : ℕ} (hd : d ∣ n) (hodd : Odd n) : Odd d := by
  rcases hd with ⟨k, rfl⟩
  rcases hodd with ⟨m, hm⟩
  by_cases h : d % 2 = 1
  · exact ⟨d / 2, by omega⟩
  · have hd2 : d = 2 * (d / 2) := by omega
    have hmk : 2 * ((d / 2) * k) = 2 * m + 1 := by
      calc 2 * ((d / 2) * k) = (2 * (d / 2)) * k := by ring
        _ = d * k := by rw [← hd2]
        _ = 2 * m + 1 := hm
    omega

private lemma circulantFour_noninvertible_first_hasThreeEcd_support_le_four
    {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha0 : 0 < a) (h2a : 2 * a < n)
    (hb0 : 0 < b) (h2b : 2 * b < n) (hab_ne : a ≠ b)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) (hnotcop : ¬ Nat.Coprime a n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  set d := Nat.gcd a n
  set L := n / d
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right a n
  have hdL : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hoddD : Odd d := odd_of_dvd_odd_nat hd_dvd_n hodd
  have hoddL : Odd L := odd_of_dvd_odd_nat ⟨d, by rw [mul_comm, hdL]⟩ hodd
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n ha0
  have hd_ne1 : d ≠ 1 := hnotcop
  have hd3 : 3 ≤ d := by rcases hoddD with ⟨kd, hkd⟩; omega
  have hd_le_a : d ≤ a := Nat.le_of_dvd ha0 hd_dvd_a
  have hL3 : 3 ≤ L := by
    have hmul : d * 2 < d * L := by
      calc d * 2 = 2 * d := mul_comm d 2
        _ ≤ 2 * a := Nat.mul_le_mul_left 2 hd_le_a
        _ < n := h2a
        _ = d * L := hdL.symm
    have h2lt : 2 < L := by
      by_contra hle2
      have : d * L ≤ d * 2 := Nat.mul_le_mul_left d (by omega)
      omega
    omega
  have : NeZero d := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  have hab_zmod : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hab_ne hval
  have hab_neg_zmod : (a : ZMod n) ≠ -(b : ZMod n) := by
    intro h
    have hsum : ((a + b : ℕ) : ZMod n) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a + b < n), ZMod.val_zero] at hval
    omega
  rcases exists_twist_param hodd ha0 (by omega) hb0 (by omega) hconn with
    ⟨s, hs_lt, htwist, _⟩
  change s < L at hs_lt
  have iso := circulantFourEquivTwistedTorus (n := n) (a := a) (b := b) (s := s)
    hodd ha0 (by omega) hb0 (by omega) hab_zmod hab_neg_zmod hconn hd3 hL3 hs_lt htwist
  exact exists_threeEcdColoring_support_le_of_iso iso.symm
    (twistedTorus_odd_hasThreeEcd_support_le_four hoddL hL3 hoddD hd3 hs_lt)

/-- Every connected simple non-invertible 4-regular circulant graph `C_n(a, b)` of odd order
admits a local 3-ecd colouring whose third colour class has vertex support of cardinality at
most `4`. -/
theorem circulantFour_noninvertible_hasThreeEcd_support_le_four {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1)
    (hnoninv : ¬ (Nat.Coprime a n ∧ Nat.Coprime b n)) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  by_cases hca : Nat.Coprime a n
  · have hnotcb : ¬ Nat.Coprime b n := fun hcb => hnoninv ⟨hca, hcb⟩
    rw [circulantFour_symm n a b]
    have hconn' : Nat.gcd n (Nat.gcd b a) = 1 := by rw [Nat.gcd_comm b a]; exact hconn
    exact circulantFour_noninvertible_first_hasThreeEcd_support_le_four hodd
      (by omega) hb ha (by omega) (by omega) hconn' hnotcb
  · exact circulantFour_noninvertible_first_hasThreeEcd_support_le_four hodd
      ha (by omega) (by omega) hb (by omega) hconn hca

end TruthMines.CirculantEvenCycles
