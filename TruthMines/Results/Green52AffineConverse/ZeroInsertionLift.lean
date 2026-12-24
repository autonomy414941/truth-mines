module

public import TruthMines.Results.Green52AffineConverse.UniversalSteps

/-!
# Zero-Insertion Subspace-Tiling Lift from a Six-Bit Auxiliary Map

Given a `6`-bit auxiliary map `f : 𝔽₂^M → 𝔽₂^6` and type bit `β : 𝔽₂^6 → 𝔽₂` avoiding each
prescribed nonzero output difference and each fixed-type equality on a `d`-universal step set,
taking `s = ⌈log₂(l + 1)⌉` independent copies of `f` and inserting a zero bit into an `l`-bit
proper cubelike coloring at position `p(w) mod (l + 1)` produces a subspace-tiling additive
complement of size `2^{l + 1 + 6s}` whose missing sumset is `d`-universal.
-/

@[expose] public section

namespace TruthMines.Results.Green52AffineConverse

/-- A `6`-bit auxiliary map on `𝔽₂^dim` controlling every nonzero output difference and both
fixed-type equalities via `d`-universal step sets. -/
structure SixBitAuxiliaryMap (d : ℕ) where
  dim : ℕ
  map : BinaryCube dim → BinaryCube 6
  typeBit : BinaryCube 6 → ZMod 2
  avoid_diff : ∀ h : BinaryCube 6, h ≠ 0 →
    ∃ U : Set (BinaryCube dim), IsUniversalOn d U ∧
      ∀ x y : BinaryCube dim, map x + map y = h → x + y ∉ U
  avoid_same : ∀ b : ZMod 2,
    ∃ U : Set (BinaryCube dim), IsUniversalOn d U ∧
      ∀ x y : BinaryCube dim, map x = map y → typeBit (map x) = b → x + y ∉ U

/-- Little-endian evaluation of an `s`-bit vector in `𝔽₂^s` as a natural number `< 2^s`. -/
def bitsToNat : ∀ {s : ℕ}, BinaryCube s → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 = 0 then 0 else 1) + 2 * bitsToNat (Fin.tail f)

/-- Little-endian `s`-bit representation of a natural number in `𝔽₂^s`. -/
def natToBits : ∀ (s : ℕ), ℕ → BinaryCube s
  | 0, _ => Fin.elim0
  | s + 1, k => Fin.cons (if k % 2 = 0 then 0 else 1) (natToBits s (k / 2))

lemma bitsToNat_natToBits : ∀ {s a : ℕ}, a < 2 ^ s → bitsToNat (natToBits s a) = a
  | 0, a, ha => by
      have ha0 : a = 0 := by simpa using ha
      simp [bitsToNat, ha0]
  | s + 1, a, ha => by
      have hdiv : a / 2 < 2 ^ s := by
        rw [pow_succ'] at ha
        omega
      simp only [natToBits, bitsToNat, Fin.cons_zero, Fin.tail_cons,
        bitsToNat_natToBits hdiv]
      by_cases hmod : a % 2 = 0
      · simp [hmod]
        omega
      · have hmod1 : a % 2 = 1 := by omega
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hmod, hne]
        omega

/-- Insert `0 : ZMod 2` into an `l`-bit word at index `pos mod (l + 1)` to form an `(l + 1)`-bit
word. -/
def insertZeroAt {l : ℕ} (word : BinaryCube l) (pos : ℕ) : BinaryCube (l + 1) :=
  let q := pos % (l + 1)
  fun idx : Fin (l + 1) =>
    if hlt : idx.1 < q then
      word ⟨idx.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ (Nat.mod_lt pos (Nat.succ_pos l)))⟩
    else if hEq : idx.1 = q then
      0
    else
      word ⟨idx.1 - 1, by omega⟩

lemma insertZeroAt_self {l : ℕ} (word : BinaryCube l) (j : Fin (l + 1)) :
    insertZeroAt word j.1 j = 0 := by
  have hmod : j.1 % (l + 1) = j.1 := Nat.mod_eq_of_lt j.2
  simp [insertZeroAt, hmod]

lemma insertZeroAt_inj {l : ℕ} {w₁ w₂ : BinaryCube l} (pos : ℕ)
    (h : insertZeroAt w₁ pos = insertZeroAt w₂ pos) : w₁ = w₂ := by
  ext i
  let q := pos % (l + 1)
  have hq : q < l + 1 := Nat.mod_lt pos (Nat.succ_pos l)
  by_cases hi : i.1 < q
  · have hidx := congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    simpa [insertZeroAt, q, hi] using hidx
  · have hgt : ¬ (i.1 + 1 < q) := by omega
    have hne : i.1 + 1 ≠ q := by omega
    have hidx := congrFun h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    simpa [insertZeroAt, q, hgt, hne] using hidx

private lemma zmod2_eq_of_ne_add_one {z b : ZMod 2} (h : z ≠ b + 1) : z = b := by
  fin_cases z <;> fin_cases b <;> first | rfl | exact False.elim (h rfl)

private lemma zmod2_vec_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (h : x + y = 0) : x = y := by
  calc x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [h]
    _ = y := vec_add_cancel_left x y

/-- Given a `6`-bit auxiliary map for codimension `d`, the subspace-tiling threshold `t(d)` is
bounded by `2 ^ (l + 1 + 6 * s)` where `g = cubelikeUniversalChromatic d`, `l = ⌈log₂ g⌉`, and
`s = ⌈log₂(l + 1)⌉`. -/
theorem minUniversalSubspaceTiling_le_of_sixBitMap {d : ℕ} (M : SixBitAuxiliaryMap d) :
    let g := cubelikeUniversalChromatic d
    let l := Nat.clog 2 g
    let s := Nat.clog 2 (l + 1)
    minUniversalSubspaceTiling d ≤ 2 ^ (l + 1 + 6 * s) := by
  classical
  dsimp only
  set g := cubelikeUniversalChromatic d
  set l := Nat.clog 2 g
  set s := Nat.clog 2 (l + 1)
  have hg_mem := Nat.sInf_mem (universalChromaticSet_nonempty d)
  rcases hg_mem with ⟨n₀, D, hD_univ, c₀, hc₀⟩
  have hg_le : g ≤ 2 ^ l := Nat.le_pow_clog (by norm_num : 1 < 2) g
  have hl_le : l + 1 ≤ 2 ^ s := Nat.le_pow_clog (by norm_num : 1 < 2) (l + 1)
  let cWord (v : BinaryCube n₀) : BinaryCube l := natToBits l (c₀ v).1
  have hcWord_inj : ∀ {v₁ v₂ : BinaryCube n₀}, cWord v₁ = cWord v₂ → c₀ v₁ = c₀ v₂ := by
    intro v₁ v₂ h
    have h₁ : (c₀ v₁).1 < 2 ^ l := lt_of_lt_of_le (c₀ v₁).2 hg_le
    have h₂ : (c₀ v₂).1 < 2 ^ l := lt_of_lt_of_le (c₀ v₂).2 hg_le
    have hnat : (c₀ v₁).1 = (c₀ v₂).1 := by
      calc (c₀ v₁).1 = bitsToNat (cWord v₁) := (bitsToNat_natToBits h₁).symm
        _ = bitsToNat (cWord v₂) := congrArg bitsToNat h
        _ = (c₀ v₂).1 := bitsToNat_natToBits h₂
    exact Fin.ext hnat
  let Base := BinaryCube n₀ × (Fin s → BinaryCube M.dim)
  let Tag := BinaryCube (l + 1) × (Fin s → BinaryCube 6)
  let posBits (w : Fin s → BinaryCube M.dim) : BinaryCube s :=
    fun r => M.typeBit (M.map (w r))
  let τ (p : Base) : Tag :=
    (insertZeroAt (cWord p.1) (bitsToNat (posBits p.2)), fun r => M.map (p.2 r))
  let N := (n₀ + s * M.dim) + ((l + 1) + s * 6)
  have hfinrank : Module.finrank (ZMod 2) (Base × Tag) = N := by
    simp [Base, Tag, BinaryCube, N, Module.finrank_prod, Module.finrank_pi_fintype, Nat.mul_comm]
  let basisBT := Module.finBasisOfFinrankEq (ZMod 2) (Base × Tag) hfinrank
  let e : (Base × Tag) ≃ₗ[ZMod 2] BinaryCube N := basisBT.equivFun
  have hcardTag : Fintype.card Tag = 2 ^ (l + 1 + 6 * s) := by
    simp only [Tag, BinaryCube, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, ← pow_add]
  apply Nat.sInf_le
  rw [← hcardTag]
  refine tagMap_mem_subspaceTilingSet (d := d) e τ ?_
  rintro ⟨Δword, Δaux⟩
  by_cases haux : ∃ r : Fin s, Δaux r ≠ 0
  · rcases haux with ⟨r₀, hr₀⟩
    obtain ⟨U₀, hU₀, havoid₀⟩ := M.avoid_diff (Δaux r₀) hr₀
    let Dpi : Fin s → Set (BinaryCube M.dim) := fun i => if i = r₀ then U₀ else Set.univ
    have hDpi : ∀ i, IsUniversalOn d (Dpi i) := by
      intro i
      dsimp [Dpi]
      split_ifs
      · exact hU₀
      · exact isUniversalOn_univ d _
    refine ⟨(Set.univ : Set (BinaryCube n₀)) ×ˢ {w | ∀ i, w i ∈ Dpi i},
      isUniversalOn_prod (isUniversalOn_univ d _) (isUniversalOn_pi hDpi), ?_⟩
    rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ hτ ⟨_, hw⟩
    have hmap : M.map (w₁ r₀) + M.map (w₂ r₀) = Δaux r₀ :=
      congrFun (congrArg Prod.snd hτ) r₀
    have hmem : w₁ r₀ + w₂ r₀ ∈ U₀ := by
      have h0 : w₁ r₀ + w₂ r₀ ∈ Dpi r₀ := hw r₀
      simpa [Dpi] using h0
    exact havoid₀ (w₁ r₀) (w₂ r₀) hmap hmem
  · push Not at haux
    by_cases hword : Δword = 0
    · have hD_on : IsUniversalOn d D :=
        (isUniversalStepSet_iff_isUniversalOn d n₀ D).mp hD_univ
      refine ⟨D ×ˢ (Set.univ : Set (Fin s → BinaryCube M.dim)),
        isUniversalOn_prod hD_on (isUniversalOn_univ d _), ?_⟩
      rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ hτ ⟨hvD, _⟩
      have hmaps : ∀ r : Fin s, M.map (w₁ r) = M.map (w₂ r) := fun r =>
        zmod2_vec_eq_of_add_eq_zero ((congrFun (congrArg Prod.snd hτ) r).trans (haux r))
      have hpos : posBits w₁ = posBits w₂ := by
        ext r; simp [posBits, hmaps r]
      have hins :
          insertZeroAt (cWord v₁) (bitsToNat (posBits w₁)) =
            insertZeroAt (cWord v₂) (bitsToNat (posBits w₁)) := by
        have hfst := congrArg Prod.fst hτ
        dsimp [τ] at hfst
        rw [hpos] at hfst ⊢
        exact zmod2_vec_eq_of_add_eq_zero (hfst.trans hword)
      have hc_eq : c₀ v₁ = c₀ v₂ := hcWord_inj (insertZeroAt_inj _ hins)
      exact hc₀ v₁ v₂ hvD hc_eq
    · obtain ⟨j, hj⟩ : ∃ j : Fin (l + 1), Δword j ≠ 0 := by
        by_contra! hall
        exact hword (funext hall)
      let jBits : BinaryCube s := natToBits s j.1
      have havoid_all : ∀ r : Fin s,
          ∃ U : Set (BinaryCube M.dim), IsUniversalOn d U ∧
            ∀ x y : BinaryCube M.dim, M.map x = M.map y →
              M.typeBit (M.map x) = jBits r + 1 → x + y ∉ U :=
        fun r => M.avoid_same (jBits r + 1)
      choose Ufam hUfam_univ hUfam_avoid using havoid_all
      refine ⟨(Set.univ : Set (BinaryCube n₀)) ×ˢ {w | ∀ r, w r ∈ Ufam r},
        isUniversalOn_prod (isUniversalOn_univ d _) (isUniversalOn_pi hUfam_univ), ?_⟩
      rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ hτ ⟨_, hw⟩
      have hmaps : ∀ r : Fin s, M.map (w₁ r) = M.map (w₂ r) := fun r =>
        zmod2_vec_eq_of_add_eq_zero ((congrFun (congrArg Prod.snd hτ) r).trans (haux r))
      have hbits1 : posBits w₁ = jBits := by
        ext r
        apply zmod2_eq_of_ne_add_one
        intro hbad
        have hwr : w₁ r + w₂ r ∈ Ufam r := hw r
        exact hUfam_avoid r (w₁ r) (w₂ r) (hmaps r) hbad hwr
      have hbits2 : posBits w₂ = jBits := by
        ext r
        calc posBits w₂ r = M.typeBit (M.map (w₂ r)) := rfl
          _ = M.typeBit (M.map (w₁ r)) := by rw [hmaps r]
          _ = jBits r := congrFun hbits1 r
      have hj_lt : j.1 < 2 ^ s := lt_of_lt_of_le j.2 hl_le
      have hp1 : bitsToNat (posBits w₁) = j.1 := by
        rw [hbits1]; exact bitsToNat_natToBits hj_lt
      have hp2 : bitsToNat (posBits w₂) = j.1 := by
        rw [hbits2]; exact bitsToNat_natToBits hj_lt
      have hfst_j := congrFun (congrArg Prod.fst hτ) j
      dsimp [τ] at hfst_j
      rw [hp1, hp2] at hfst_j
      change insertZeroAt (cWord v₁) j.1 j + insertZeroAt (cWord v₂) j.1 j = Δword j at hfst_j
      rw [insertZeroAt_self, insertZeroAt_self, add_zero] at hfst_j
      exact hj hfst_j.symm

end TruthMines.Results.Green52AffineConverse
