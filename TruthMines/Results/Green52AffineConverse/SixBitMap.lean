module

public import TruthMines.Results.Green52AffineConverse.ZeroInsertionLift
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Construction of the Six-Bit Auxiliary Map from Three Balanced Sign-Table Scores

Builds `SixBitAuxiliaryMap d` on `W = (𝔽₂^3 × 𝔽₂^b)^m ≃ₗ 𝔽₂^{m(b+3)}` from three sign-table scores
`F₀, F₁, F₂ : W → ℤ`, two `d`-universal step sets `U₀, U₁ ⊆ W`, and a parity bit `q : W → 𝔽₂`
satisfying `q(x) + q(y) = i` whenever `max_j |F_j(x)| ≤ 18d`, `max_j |F_j(y)| ≤ 18d`, and
`x + y ∈ U_i`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace TruthMines.Results.Green52AffineConverse

/-- A single block `𝔽₂^3 × 𝔽₂^b` of the auxiliary space `W`. -/
abbrev AuxBlock (b : ℕ) : Type :=
  BinaryCube 3 × BinaryCube b

/-- The `m`-block auxiliary space `W = (𝔽₂^3 × 𝔽₂^b)^m`. -/
abbrev AuxSpace (m b : ℕ) : Type :=
  Fin m → AuxBlock b

/-- Three sign tables `σ j i : 𝔽₂^b → Bool` (`j : Fin 3`, `i : Fin m`). -/
abbrev SignTables (m b : ℕ) : Type :=
  Fin 3 → Fin m → BinaryCube b → Bool

/-- Signed `±1` contribution `(-1)^s · (-1)^a ∈ {-1, 1}` of table entry `s` and bit `a`. -/
def signedBit (s : Bool) (a : ZMod 2) : ℤ :=
  (if s then (-1 : ℤ) else 1) * (if a = 0 then 1 else -1)

lemma signedBit_abs_le_one (s : Bool) (a : ZMod 2) : |signedBit s a| ≤ 1 := by
  cases s <;> fin_cases a <;> decide

lemma signedBit_add (s : Bool) (a v : ZMod 2) :
    signedBit s (a + v) = (if v = 0 then (1 : ℤ) else -1) * signedBit s a := by
  cases s <;> fin_cases a <;> fin_cases v <;> decide

/-- Score `F_j(x) = ∑_{i < m} (-1)^{x_{i, j}} s_{j, i}(z_i)`. -/
def auxScore {m b : ℕ} (σ : SignTables m b) (j : Fin 3) (x : AuxSpace m b) : ℤ :=
  ∑ i : Fin m, signedBit (σ j i (x i).2) ((x i).1 j)

/-- Maximum score magnitude `M(x) = max_{j < 3} |F_j(x)|` as a natural number. -/
def maxScore {m b : ℕ} (σ : SignTables m b) (x : AuxSpace m b) : ℕ :=
  max (auxScore σ 0 x).natAbs (max (auxScore σ 1 x).natAbs (auxScore σ 2 x).natAbs)

lemma natAbs_auxScore_le_maxScore {m b : ℕ} (σ : SignTables m b) (j : Fin 3) (x : AuxSpace m b) :
    (auxScore σ j x).natAbs ≤ maxScore σ x := by
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma exists_natAbs_auxScore_gt {m b : ℕ} (σ : SignTables m b) (x : AuxSpace m b) {t : ℕ}
    (h : t < maxScore σ x) : ∃ j : Fin 3, t < (auxScore σ j x).natAbs := by
  unfold maxScore at h
  by_cases h0 : t < (auxScore σ 0 x).natAbs
  · exact ⟨0, h0⟩
  · by_cases h1 : t < (auxScore σ 1 x).natAbs
    · exact ⟨1, h1⟩
    · refine ⟨2, ?_⟩
      omega

/-- Constant 3-bit prefix flip `(v, 0)` across all `m` blocks. -/
def flipStep {m b : ℕ} (v : BinaryCube 3) : AuxSpace m b :=
  fun _ => (v, 0)

/-- Steps obtained from `flipStep v` by modifying at most `d` blocks arbitrarily. -/
def sparseEditSet (d : ℕ) {m b : ℕ} (v : BinaryCube 3) : Set (AuxSpace m b) :=
  {u : AuxSpace m b | ∃ (z : AuxSpace m b) (S : Finset (Fin m)),
    u = flipStep v + z ∧ S.card ≤ d ∧ ∀ i ∉ S, z i = 0}

/-- Every vector `y ∈ W` agrees under `L : W →ₗ 𝔽₂^d` with a vector supported on `≤ d` blocks. -/
lemma exists_sparse_block_match {m b d : ℕ}
    (L : AuxSpace m b →ₗ[ZMod 2] BinaryCube d) (y : AuxSpace m b) :
    ∃ (z : AuxSpace m b) (S : Finset (Fin m)),
      L z = L y ∧ S.card ≤ d ∧ ∀ i ∉ S, z i = 0 := by
  classical
  let singleVec (i : Fin m) : AuxSpace m b := Pi.single i (y i)
  have hy : ∑ i : Fin m, singleVec i = y := by
    ext i : 1
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [singleVec]
    · intro j _ hji
      exact Pi.single_eq_of_ne (Ne.symm hji) _
    · simp
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) (fun i : Fin m => L (singleVec i))
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hmem : L y ∈ Submodule.span (ZMod 2) (Set.range ((fun i => L (singleVec i)) ∘ a)) := by
    rw [hspan, ← hy, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  refine ⟨∑ k : κ, c k • singleVec (a k), Finset.univ.image a, ?_, ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact hc
  · have hcard : Fintype.card κ ≤ d := by
      have hle := hli.fintype_card_le_finrank
      rwa [finrank_binaryCube] at hle
    exact Finset.card_image_le.trans (by simpa using hcard)
  · intro i hi
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hik : i ≠ a k := fun h => hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)
    simp [singleVec, Pi.single_eq_of_ne hik]

lemma isUniversalOn_sparseEditSet (d : ℕ) {m b : ℕ} (v : BinaryCube 3) :
    IsUniversalOn d (sparseEditSet d (m := m) (b := b) v) := by
  intro L x
  obtain ⟨z, S, hLz, hScard, hz0⟩ := exists_sparse_block_match L (x - flipStep v)
  refine ⟨flipStep v + z, ⟨z, S, rfl, hScard, hz0⟩, ?_⟩
  rw [map_add, hLz, map_sub, add_sub_cancel]

lemma auxScore_sparseEdit_bound {m b d : ℕ} (σ : SignTables m b) (v : BinaryCube 3)
    {x y : AuxSpace m b} (hxy : x + y ∈ sparseEditSet d v) (j : Fin 3) :
    |auxScore σ j y - (if v j = 0 then (1 : ℤ) else -1) * auxScore σ j x| ≤ 2 * (d : ℤ) := by
  classical
  rcases hxy with ⟨z, S, hu, hScard, hz0⟩
  have hy_eq : y = x + (flipStep v + z) := by
    rw [← hu, vec_add_cancel_left]
  let ε : ℤ := if v j = 0 then 1 else -1
  change |auxScore σ j y - ε * auxScore σ j x| ≤ 2 * (d : ℤ)
  unfold auxScore
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_zero : ∀ i ∉ S,
      signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j) = 0 := by
    intro i hi
    have hzi : z i = 0 := hz0 i hi
    have hyi1 : (y i).1 j = (x i).1 j + v j := by
      rw [hy_eq]; simp [flipStep, hzi]
    have hyi2 : (y i).2 = (x i).2 := by
      rw [hy_eq]; simp [flipStep, hzi]
    rw [hyi1, hyi2, signedBit_add]
    dsimp [ε]
    ring
  have hsum_eq :
      (∑ i : Fin m,
        (signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j))) =
      ∑ i ∈ S,
        (signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    exact hterm_zero i hi
  rw [hsum_eq]
  have hε_abs : |ε| = 1 := by dsimp [ε]; split_ifs <;> norm_num
  calc |∑ i ∈ S,
          (signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j))|
      ≤ ∑ i ∈ S,
          |signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (2 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := signedBit_abs_le_one (σ j i (y i).2) ((y i).1 j)
        have h2 : |ε * signedBit (σ j i (x i).2) ((x i).1 j)| ≤ 1 := by
          rw [abs_mul, hε_abs, one_mul]
          exact signedBit_abs_le_one _ _
        calc |signedBit (σ j i (y i).2) ((y i).1 j) - ε * signedBit (σ j i (x i).2) ((x i).1 j)|
            ≤ |signedBit (σ j i (y i).2) ((y i).1 j)| +
                |ε * signedBit (σ j i (x i).2) ((x i).1 j)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
    _ = (S.card : ℤ) * 2 := by simp
    _ ≤ 2 * (d : ℤ) := by
        have : (S.card : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr hScard
        linarith

/-- Sign bit of an integer score, taking `0` as nonnegative (`0 : ZMod 2`). -/
def intSignBit (t : ℤ) : ZMod 2 :=
  if 0 ≤ t then 0 else 1

/-- Six-bit auxiliary output `(r₀, r₁, s₀, s₁, s₂, q_out)` on `W`. -/
def sixBitEval (d : ℕ) {m b : ℕ} (σ : SignTables m b) (q : AuxSpace m b → ZMod 2)
    (x : AuxSpace m b) : BinaryCube 6 :=
  let M := maxScore σ x
  if M ≤ 2 * d then
    ![0, 0, 0, 0, 0, q x]
  else if M ≤ 4 * d then
    ![0, 1,
      intSignBit (auxScore σ 0 x),
      intSignBit (auxScore σ 1 x),
      intSignBit (auxScore σ 2 x),
      q x]
  else
    ![1, 0,
      intSignBit (auxScore σ 0 x),
      intSignBit (auxScore σ 1 x),
      intSignBit (auxScore σ 2 x),
      0]

/-- Type bit `β(w) = 0` on region `I` (`00`) and `1` on `B ∪ O`. -/
def sixBitType (w : BinaryCube 6) : ZMod 2 :=
  if w 0 = 0 ∧ w 1 = 0 then 0 else 1
lemma sixBitEval_sign_of_gt {m b d : ℕ} (σ : SignTables m b) (q : AuxSpace m b → ZMod 2)
    {x : AuxSpace m b} (hx : 2 * d < maxScore σ x) (j : Fin 3) :
    sixBitEval d σ q x ⟨j.1 + 2, by omega⟩ = intSignBit (auxScore σ j x) := by
  have hx2 : ¬ maxScore σ x ≤ 2 * d := not_le_of_gt hx
  by_cases hx4 : maxScore σ x ≤ 4 * d <;> fin_cases j <;> simp [sixBitEval, hx2, hx4]

lemma sixBitEval_q_of_le {m b d : ℕ} (σ : SignTables m b) (q : AuxSpace m b → ZMod 2)
    {x : AuxSpace m b} (hx : maxScore σ x ≤ 4 * d) :
    sixBitEval d σ q x 5 = q x := by
  by_cases hx2 : maxScore σ x ≤ 2 * d <;> simp [sixBitEval, hx2, hx]

lemma sixBitType_eval_eq_zero_iff {m b d : ℕ} (σ : SignTables m b) (q : AuxSpace m b → ZMod 2)
    (x : AuxSpace m b) :
    sixBitType (sixBitEval d σ q x) = 0 ↔ maxScore σ x ≤ 2 * d := by
  constructor
  · intro h
    by_contra hgt
    by_cases hx4 : maxScore σ x ≤ 4 * d <;> simp [sixBitType, sixBitEval, hgt, hx4] at h
  · intro h
    simp [sixBitType, sixBitEval, h]


lemma zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma signBit_flip_contradiction {a b : ℤ} {d : ℕ} {v : ZMod 2}
    (ha : 2 * d < a.natAbs)
    (herr : |b - (if v = 0 then (1 : ℤ) else -1) * a| ≤ 2 * (d : ℤ)) :
    intSignBit a + intSignBit b = v := by
  have ha_abs : (2 : ℤ) * d < |a| := by
    have : ((2 * d : ℕ) : ℤ) < (a.natAbs : ℤ) := Nat.cast_lt.mpr ha
    simpa [Int.natCast_natAbs] using this
  rcases abs_le.mp herr with ⟨hlo, hhi⟩
  rcases zmod2_zero_or_one v with rfl | rfl
  · simp only [↓reduceIte, one_mul] at hlo hhi
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at ha_abs
      have hb0 : 0 ≤ b := by linarith
      simp [intSignBit, ha0, hb0]
    · rw [abs_of_neg ha0] at ha_abs
      have hb0 : ¬ 0 ≤ b := by linarith
      have ha0' : ¬ 0 ≤ a := not_le_of_gt ha0
      simp [intSignBit, ha0', hb0]
      exact vec_add_self 1
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, neg_mul, one_mul] at hlo hhi
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at ha_abs
      have hb0 : ¬ 0 ≤ b := by linarith
      simp [intSignBit, ha0, hb0]
    · rw [abs_of_neg ha0] at ha_abs
      have hb0 : 0 ≤ b := by linarith
      have ha0' : ¬ 0 ≤ a := not_le_of_gt ha0
      simp [intSignBit, ha0', hb0]

/-- Package `(σ, U₀, U₁, q)` on `AuxSpace m b` into a `SixBitAuxiliaryMap d`. -/
noncomputable def mkSixBitAuxiliaryMap (d m b : ℕ)
    (σ : SignTables m b)
    (U : Fin 2 → Set (AuxSpace m b))
    (q : AuxSpace m b → ZMod 2)
    (hU : ∀ i : Fin 2, IsUniversalOn d (U i))
    (hq : ∀ (i : Fin 2) (x y : AuxSpace m b),
      maxScore σ x ≤ 18 * d → maxScore σ y ≤ 18 * d → x + y ∈ U i →
      q x + q y = (if i.1 = 0 then 0 else 1)) :
    SixBitAuxiliaryMap d := by
  classical
  let dim := m * (b + 3)
  have hfinrank : Module.finrank (ZMod 2) (AuxSpace m b) = dim := by
    simp [AuxSpace, AuxBlock, BinaryCube, dim, Module.finrank_pi_fintype,
      Module.finrank_prod, Nat.add_comm]
  let e : AuxSpace m b ≃ₗ[ZMod 2] BinaryCube dim :=
    (Module.finBasisOfFinrankEq (ZMod 2) (AuxSpace m b) hfinrank).equivFun
  have liftUniv : ∀ {S : Set (AuxSpace m b)}, IsUniversalOn d S →
      IsUniversalOn d (e '' S) := by
    intro S hS L z
    obtain ⟨u, huS, hLu⟩ := hS (L.comp e.toLinearMap) (e.symm z)
    exact ⟨e u, ⟨u, huS, rfl⟩, by simpa using hLu⟩
  have memImg : ∀ {S : Set (AuxSpace m b)} {x y : BinaryCube dim},
      x + y ∈ e '' S → e.symm x + e.symm y ∈ S := by
    rintro S x y ⟨u, huS, hu_eq⟩
    have : e.symm (x + y) = u := by rw [← hu_eq, e.symm_apply_apply]
    rw [← this, map_add] at huS
    exact huS
  refine
    { dim := dim
      map := fun z => sixBitEval d σ q (e.symm z)
      typeBit := sixBitType
      avoid_diff := ?_
      avoid_same := ?_ }
  · intro h hh
    by_cases hr01 : h 0 = 0 ∧ h 1 = 1
    · let idx : Fin 2 := if h 5 = 0 then 1 else 0
      refine ⟨e '' (U idx), liftUniv (hU idx), ?_⟩
      intro z₁ z₂ hdiff hmem
      let x := e.symm z₁
      let y := e.symm z₂
      have hxyU : x + y ∈ U idx := memImg hmem
      have hf0 : (sixBitEval d σ q x + sixBitEval d σ q y) 0 = 0 :=
        (congrFun hdiff 0).trans hr01.1
      have hf1 : (sixBitEval d σ q x + sixBitEval d σ q y) 1 = 1 :=
        (congrFun hdiff 1).trans hr01.2
      have hf5 : (sixBitEval d σ q x + sixBitEval d σ q y) 5 = h 5 :=
        congrFun hdiff 5
      have hMx : maxScore σ x ≤ 4 * d := by
        by_contra hgt
        by_cases hMy : maxScore σ y ≤ 2 * d
        · simp [sixBitEval, hgt, show ¬ maxScore σ x ≤ 2 * d by omega, hMy] at hf0
        · by_cases hMy4 : maxScore σ y ≤ 4 * d
          · simp [sixBitEval, hgt, show ¬ maxScore σ x ≤ 2 * d by omega, hMy, hMy4] at hf0
          · simp [sixBitEval, hgt, show ¬ maxScore σ x ≤ 2 * d by omega, hMy, hMy4] at hf1
      have hMy : maxScore σ y ≤ 4 * d := by
        by_contra hgt
        by_cases hMx2 : maxScore σ x ≤ 2 * d
        · simp [sixBitEval, hgt, show ¬ maxScore σ y ≤ 2 * d by omega, hMx2] at hf0
        · simp [sixBitEval, hgt, show ¬ maxScore σ y ≤ 2 * d by omega, hMx2, hMx] at hf0
      have hq5 : q x + q y = h 5 := by
        by_cases hx2 : maxScore σ x ≤ 2 * d <;> by_cases hy2 : maxScore σ y ≤ 2 * d <;>
          simpa [sixBitEval, hx2, hy2, hMx, hMy] using hf5
      have hq_forbid := hq idx x y (by omega) (by omega) hxyU
      dsimp [idx] at hq_forbid
      rcases zmod2_zero_or_one (h 5) with hh5 | hh5
      · rw [hh5] at hq5
        simp only [hh5, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod,
          one_ne_zero] at hq_forbid
        exact zmod2_one_ne_zero (hq_forbid.symm.trans hq5)
      · rw [hh5] at hq5
        simp only [hh5, zmod2_one_ne_zero, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod] at hq_forbid
        exact zmod2_one_ne_zero (hq5.symm.trans hq_forbid)
    · by_cases hr10 : h 0 = 1 ∧ h 1 = 0
      · refine ⟨e '' sparseEditSet d 0, liftUniv (isUniversalOn_sparseEditSet d 0), ?_⟩
        intro z₁ z₂ hdiff hmem
        let x := e.symm z₁
        let y := e.symm z₂
        have hxy : x + y ∈ sparseEditSet d 0 := memImg hmem
        have hf0 : (sixBitEval d σ q x + sixBitEval d σ q y) 0 = 1 :=
          (congrFun hdiff 0).trans hr10.1
        have hf1 : (sixBitEval d σ q x + sixBitEval d σ q y) 1 = 0 :=
          (congrFun hdiff 1).trans hr10.2
        have hgap : (maxScore σ x ≤ 2 * d ∧ 4 * d < maxScore σ y) ∨
            (maxScore σ y ≤ 2 * d ∧ 4 * d < maxScore σ x) := by
          by_cases hx2 : maxScore σ x ≤ 2 * d <;> by_cases hx4 : maxScore σ x ≤ 4 * d <;>
            by_cases hy2 : maxScore σ y ≤ 2 * d <;> by_cases hy4 : maxScore σ y ≤ 4 * d
          all_goals
            try (exfalso; omega)
            try (simp [sixBitEval, hx2, hx4, hy2, hy4] at hf0 hf1)
          · exact Or.inl ⟨hx2, not_le.mp hy4⟩
          · exact Or.inr ⟨hy2, not_le.mp hx4⟩
        rcases hgap with ⟨hx2, hy4⟩ | ⟨hy2, hx4⟩
        · obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ y hy4
          have hx_j : (auxScore σ j x).natAbs ≤ 2 * d :=
            (natAbs_auxScore_le_maxScore σ j x).trans hx2
          have herr := auxScore_sparseEdit_bound σ 0 hxy j
          simp only [Pi.zero_apply, ↓reduceIte, one_mul] at herr
          have htri : |(auxScore σ j y : ℤ)| ≤ |auxScore σ j y - auxScore σ j x| + |auxScore σ j x| := by
            simpa using abs_add_le (auxScore σ j y - auxScore σ j x) (auxScore σ j x)
          have hy_abs : (4 : ℤ) * d < |auxScore σ j y| := by
            have : ((4 * d : ℕ) : ℤ) < ((auxScore σ j y).natAbs : ℤ) := Nat.cast_lt.mpr hj
            simpa [Int.natCast_natAbs] using this
          have hx_abs : |auxScore σ j x| ≤ (2 : ℤ) * d := by
            have : ((auxScore σ j x).natAbs : ℤ) ≤ ((2 * d : ℕ) : ℤ) := Nat.cast_le.mpr hx_j
            simpa [Int.natCast_natAbs] using this
          linarith
        · obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ x hx4
          have hy_j : (auxScore σ j y).natAbs ≤ 2 * d :=
            (natAbs_auxScore_le_maxScore σ j y).trans hy2
          have herr := auxScore_sparseEdit_bound σ 0 hxy j
          simp only [Pi.zero_apply, ↓reduceIte, one_mul] at herr
          have htri : |auxScore σ j x| ≤ |auxScore σ j y| + |auxScore σ j y - auxScore σ j x| := by
            have : auxScore σ j x = auxScore σ j y - (auxScore σ j y - auxScore σ j x) := by ring
            conv_lhs => rw [this]
            exact abs_sub _ _
          have hx_abs : (4 : ℤ) * d < |auxScore σ j x| := by
            have : ((4 * d : ℕ) : ℤ) < ((auxScore σ j x).natAbs : ℤ) := Nat.cast_lt.mpr hj
            simpa [Int.natCast_natAbs] using this
          have hy_abs : |auxScore σ j y| ≤ (2 : ℤ) * d := by
            have : ((auxScore σ j y).natAbs : ℤ) ≤ ((2 * d : ℕ) : ℤ) := Nat.cast_le.mpr hy_j
            simpa [Int.natCast_natAbs] using this
          linarith
      · by_cases hr11 : h 0 = 1 ∧ h 1 = 1
        · let v : BinaryCube 3 := fun j => h ⟨j.1 + 2, by omega⟩ + 1
          refine ⟨e '' sparseEditSet d v, liftUniv (isUniversalOn_sparseEditSet d v), ?_⟩
          intro z₁ z₂ hdiff hmem
          let x := e.symm z₁
          let y := e.symm z₂
          have hxy : x + y ∈ sparseEditSet d v := memImg hmem
          have hf0 : (sixBitEval d σ q x + sixBitEval d σ q y) 0 = 1 :=
            (congrFun hdiff 0).trans hr11.1
          have hf1 : (sixBitEval d σ q x + sixBitEval d σ q y) 1 = 1 :=
            (congrFun hdiff 1).trans hr11.2
          have hgt_both : 2 * d < maxScore σ x ∧ 2 * d < maxScore σ y := by
            by_cases hx2 : maxScore σ x ≤ 2 * d <;> by_cases hx4 : maxScore σ x ≤ 4 * d <;>
              by_cases hy2 : maxScore σ y ≤ 2 * d <;> by_cases hy4 : maxScore σ y ≤ 4 * d
            all_goals
              try (exfalso; omega)
              try (simp [sixBitEval, hx2, hx4, hy2, hy4] at hf0 hf1)
            all_goals omega
          obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ x hgt_both.1
          have hsign_eq :
              intSignBit (auxScore σ j x) + intSignBit (auxScore σ j y) =
                h ⟨j.1 + 2, by omega⟩ := by
            have hcoord : sixBitEval d σ q x ⟨j.1 + 2, by omega⟩ +
                sixBitEval d σ q y ⟨j.1 + 2, by omega⟩ = h ⟨j.1 + 2, by omega⟩ :=
              congrFun hdiff ⟨j.1 + 2, by omega⟩
            rwa [sixBitEval_sign_of_gt σ q hgt_both.1 j,
              sixBitEval_sign_of_gt σ q hgt_both.2 j] at hcoord
          have hforbid := signBit_flip_contradiction hj (auxScore_sparseEdit_bound σ v hxy j)
          rw [hsign_eq] at hforbid
          dsimp [v] at hforbid
          have : (0 : ZMod 2) = 1 := by
            calc (0 : ZMod 2) = h ⟨j.1 + 2, by omega⟩ + h ⟨j.1 + 2, by omega⟩ :=
                  (vec_add_self _).symm
              _ = h ⟨j.1 + 2, by omega⟩ + (h ⟨j.1 + 2, by omega⟩ + 1) :=
                  congrArg (h ⟨j.1 + 2, by omega⟩ + ·) hforbid
              _ = 1 := vec_add_cancel_left _ 1
          exact zmod2_one_ne_zero this.symm
        · have hr00 : h 0 = 0 ∧ h 1 = 0 := by
            rcases zmod2_zero_or_one (h 0) with h0 | h0 <;>
              rcases zmod2_zero_or_one (h 1) with h1 | h1
            · exact ⟨h0, h1⟩
            · exact False.elim (hr01 ⟨h0, h1⟩)
            · exact False.elim (hr10 ⟨h0, h1⟩)
            · exact False.elim (hr11 ⟨h0, h1⟩)
          by_cases hsigns : h 2 = 0 ∧ h 3 = 0 ∧ h 4 = 0
          · have hh5 : h 5 = 1 := by
              rcases zmod2_zero_or_one (h 5) with h5 | h5
              · exfalso
                apply hh
                ext k
                fin_cases k
                · exact hr00.1
                · exact hr00.2
                · exact hsigns.1
                · exact hsigns.2.1
                · exact hsigns.2.2
                · exact h5
              · exact h5
            refine ⟨e '' (U 0), liftUniv (hU 0), ?_⟩
            intro z₁ z₂ hdiff hmem
            let x := e.symm z₁
            let y := e.symm z₂
            have hxyU : x + y ∈ U 0 := memImg hmem
            have hf0 : (sixBitEval d σ q x + sixBitEval d σ q y) 0 = 0 :=
              (congrFun hdiff 0).trans hr00.1
            have hf1 : (sixBitEval d σ q x + sixBitEval d σ q y) 1 = 0 :=
              (congrFun hdiff 1).trans hr00.2
            have hf5 : (sixBitEval d σ q x + sixBitEval d σ q y) 5 = 1 :=
              (congrFun hdiff 5).trans hh5
            have hboth4 : maxScore σ x ≤ 4 * d ∧ maxScore σ y ≤ 4 * d ∧ q x + q y = 1 := by
              by_cases hx2 : maxScore σ x ≤ 2 * d <;> by_cases hx4 : maxScore σ x ≤ 4 * d <;>
                by_cases hy2 : maxScore σ y ≤ 2 * d <;> by_cases hy4 : maxScore σ y ≤ 4 * d
              all_goals
                try (exfalso; omega)
                try (simp [sixBitEval, hx2, hx4, hy2, hy4] at hf0 hf1 hf5)
              · exact ⟨hx4, hy4, hf5⟩
              · exact ⟨hx4, hy4, hf5⟩
            have hq0 := hq 0 x y (by omega) (by omega) hxyU
            simp [hboth4.2.2] at hq0
          · let v : BinaryCube 3 := fun j => h ⟨j.1 + 2, by omega⟩ + 1
            refine ⟨e '' sparseEditSet d v, liftUniv (isUniversalOn_sparseEditSet d v), ?_⟩
            intro z₁ z₂ hdiff hmem
            let x := e.symm z₁
            let y := e.symm z₂
            have hxy : x + y ∈ sparseEditSet d v := memImg hmem
            have hf0 : (sixBitEval d σ q x + sixBitEval d σ q y) 0 = 0 :=
              (congrFun hdiff 0).trans hr00.1
            have hf1 : (sixBitEval d σ q x + sixBitEval d σ q y) 1 = 0 :=
              (congrFun hdiff 1).trans hr00.2
            have hf2 : (sixBitEval d σ q x + sixBitEval d σ q y) 2 = h 2 := congrFun hdiff 2
            have hf3 : (sixBitEval d σ q x + sixBitEval d σ q y) 3 = h 3 := congrFun hdiff 3
            have hf4 : (sixBitEval d σ q x + sixBitEval d σ q y) 4 = h 4 := congrFun hdiff 4
            have hgt_both : 2 * d < maxScore σ x ∧ 2 * d < maxScore σ y := by
              by_cases hx2 : maxScore σ x ≤ 2 * d <;> by_cases hx4 : maxScore σ x ≤ 4 * d <;>
                by_cases hy2 : maxScore σ y ≤ 2 * d <;> by_cases hy4 : maxScore σ y ≤ 4 * d
              all_goals
                try (exfalso; omega)
                try (simp [sixBitEval, hx2, hx4, hy2, hy4] at hf0 hf1)
              · exfalso
                apply hsigns
                simp [sixBitEval, hx2, hy2] at hf2 hf3 hf4
                exact ⟨hf2.symm, hf3.symm, hf4.symm⟩
              · omega
              · omega
            obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ x hgt_both.1
            have hsign_eq :
                intSignBit (auxScore σ j x) + intSignBit (auxScore σ j y) =
                  h ⟨j.1 + 2, by omega⟩ := by
              have hcoord : sixBitEval d σ q x ⟨j.1 + 2, by omega⟩ +
                  sixBitEval d σ q y ⟨j.1 + 2, by omega⟩ = h ⟨j.1 + 2, by omega⟩ :=
                congrFun hdiff ⟨j.1 + 2, by omega⟩
              rwa [sixBitEval_sign_of_gt σ q hgt_both.1 j,
                sixBitEval_sign_of_gt σ q hgt_both.2 j] at hcoord
            have hforbid := signBit_flip_contradiction hj (auxScore_sparseEdit_bound σ v hxy j)
            rw [hsign_eq] at hforbid
            dsimp [v] at hforbid
            have : (0 : ZMod 2) = 1 := by
              calc (0 : ZMod 2) = h ⟨j.1 + 2, by omega⟩ + h ⟨j.1 + 2, by omega⟩ :=
                    (vec_add_self _).symm
                _ = h ⟨j.1 + 2, by omega⟩ + (h ⟨j.1 + 2, by omega⟩ + 1) :=
                    congrArg (h ⟨j.1 + 2, by omega⟩ + ·) hforbid
                _ = 1 := vec_add_cancel_left _ 1
            exact zmod2_one_ne_zero this.symm
  · intro bType
    rcases zmod2_zero_or_one bType with rfl | rfl
    · refine ⟨e '' (U 1), liftUniv (hU 1), ?_⟩
      intro z₁ z₂ heq htype hmem
      let x := e.symm z₁
      let y := e.symm z₂
      have hxyU : x + y ∈ U 1 := memImg hmem
      have hx2 : maxScore σ x ≤ 2 * d := (sixBitType_eval_eq_zero_iff σ q x).mp htype
      have hytype : sixBitType (sixBitEval d σ q y) = 0 := by
        change sixBitType (sixBitEval d σ q (e.symm z₂)) = 0
        rw [← heq]
        exact htype
      have hy2 : maxScore σ y ≤ 2 * d := (sixBitType_eval_eq_zero_iff σ q y).mp hytype
      have hq_eq : q x = q y := by
        have h5 : sixBitEval d σ q x 5 = sixBitEval d σ q y 5 := congrFun heq 5
        rwa [sixBitEval_q_of_le σ q (by omega : maxScore σ x ≤ 4 * d),
          sixBitEval_q_of_le σ q (by omega : maxScore σ y ≤ 4 * d)] at h5
      have hq1 := hq 1 x y (by omega) (by omega) hxyU
      rw [hq_eq, vec_add_self] at hq1
      exact zmod2_one_ne_zero hq1.symm
    · let v1 : BinaryCube 3 := fun _ => 1
      refine ⟨e '' sparseEditSet d v1, liftUniv (isUniversalOn_sparseEditSet d v1), ?_⟩
      intro z₁ z₂ heq htype hmem
      let x := e.symm z₁
      let y := e.symm z₂
      have hxy : x + y ∈ sparseEditSet d v1 := memImg hmem
      have hx_gt : 2 * d < maxScore σ x := by
        by_contra hle
        have h0 := (sixBitType_eval_eq_zero_iff σ q x).mpr (not_lt.mp hle)
        exact zmod2_one_ne_zero (htype.symm.trans h0)
      have hy_gt : 2 * d < maxScore σ y := by
        by_contra hle
        have h0 := (sixBitType_eval_eq_zero_iff σ q y).mpr (not_lt.mp hle)
        have hytype : sixBitType (sixBitEval d σ q y) = 1 := by
          change sixBitType (sixBitEval d σ q (e.symm z₂)) = 1
          rw [← heq]
          exact htype
        exact zmod2_one_ne_zero (hytype.symm.trans h0)
      obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ x hx_gt
      have hsign_same : intSignBit (auxScore σ j x) = intSignBit (auxScore σ j y) := by
        have hcoord : sixBitEval d σ q x ⟨j.1 + 2, by omega⟩ =
            sixBitEval d σ q y ⟨j.1 + 2, by omega⟩ := congrFun heq ⟨j.1 + 2, by omega⟩
        rwa [sixBitEval_sign_of_gt σ q hx_gt j,
          sixBitEval_sign_of_gt σ q hy_gt j] at hcoord
      have hforbid := signBit_flip_contradiction hj (auxScore_sparseEdit_bound σ v1 hxy j)
      rw [hsign_same, vec_add_self] at hforbid
      exact zmod2_one_ne_zero hforbid.symm

/-- Color assignment into `6` pairwise disjoint classes on `AuxSpace m b` for Problem 53:
inside `M(x) ≤ 18d` use the two `q`-classes `4, 5`; outside `M(x) ≤ 18d` at least one of the four
forms `F₀, F₁, F₂, -F₀ - F₁ - F₂` strictly exceeds `6d`, assigning classes `0, 1, 2, 3`. -/
def sixPartClass (d : ℕ) {m b : ℕ} (σ : SignTables m b) (q : AuxSpace m b → ZMod 2)
    (x : AuxSpace m b) : Fin 6 :=
  if maxScore σ x ≤ 18 * d then
    if q x = 0 then 4 else 5
  else if (6 : ℤ) * d < auxScore σ 0 x then
    0
  else if (6 : ℤ) * d < auxScore σ 1 x then
    1
  else if (6 : ℤ) * d < auxScore σ 2 x then
    2
  else
    3

lemma neg_sum_gt_six_mul_of_maxScore_gt {m b d : ℕ} (σ : SignTables m b)
    (x : AuxSpace m b) (hM : ¬ maxScore σ x ≤ 18 * d)
    (h0 : ¬ (6 : ℤ) * d < auxScore σ 0 x)
    (h1 : ¬ (6 : ℤ) * d < auxScore σ 1 x)
    (h2 : ¬ (6 : ℤ) * d < auxScore σ 2 x) :
    (6 : ℤ) * d < -(auxScore σ 0 x + auxScore σ 1 x + auxScore σ 2 x) := by
  push Not at hM h0 h1 h2
  obtain ⟨j, hj⟩ := exists_natAbs_auxScore_gt σ x hM
  have hj_abs : (18 : ℤ) * d < |auxScore σ j x| := by
    have : ((18 * d : ℕ) : ℤ) < ((auxScore σ j x).natAbs : ℤ) := Nat.cast_lt.mpr hj
    simpa [Int.natCast_natAbs] using this
  fin_cases j
  · dsimp at hj_abs
    rcases le_or_gt 0 (auxScore σ 0 x) with hp | hn
    · rw [abs_of_nonneg hp] at hj_abs; linarith
    · rw [abs_of_neg hn] at hj_abs; linarith
  · dsimp at hj_abs
    rcases le_or_gt 0 (auxScore σ 1 x) with hp | hn
    · rw [abs_of_nonneg hp] at hj_abs; linarith
    · rw [abs_of_neg hn] at hj_abs; linarith
  · dsimp at hj_abs
    rcases le_or_gt 0 (auxScore σ 2 x) with hp | hn
    · rw [abs_of_nonneg hp] at hj_abs; linarith
    · rw [abs_of_neg hn] at hj_abs; linarith

/-- From the same three-score data `(σ, U₁, q)` on `AuxSpace m b` (`d < m * (b + 3)`), construct a
`6`-part partition of `𝔽₂^{m(b+3)}` in which every missing self-sum `(A_i + A_i)ᶜ` is
`d`-universal. -/
theorem sixPartPartition_of_threeScores {d m b : ℕ}
    (hdim_gt : d < m * (b + 3))
    (σ : SignTables m b)
    (U₁ : Set (AuxSpace m b))
    (q : AuxSpace m b → ZMod 2)
    (hU₁ : IsUniversalOn d U₁)
    (hq₁ : ∀ x y : AuxSpace m b,
      maxScore σ x ≤ 18 * d → maxScore σ y ≤ 18 * d → x + y ∈ U₁ → q x + q y = 1) :
    ∃ (n : ℕ) (A : Fin 6 → Set (BinaryCube n)),
      d < n ∧
      (⋃ i, A i) = Set.univ ∧
      Pairwise (Function.onFun Disjoint A) ∧
      ∀ i : Fin 6, IsUniversalStepSet d (A i + A i)ᶜ := by
  classical
  let n := m * (b + 3)
  have hfinrank : Module.finrank (ZMod 2) (AuxSpace m b) = n := by
    simp [AuxSpace, AuxBlock, BinaryCube, n, Module.finrank_pi_fintype,
      Module.finrank_prod, Nat.add_comm]
  let e : AuxSpace m b ≃ₗ[ZMod 2] BinaryCube n :=
    (Module.finBasisOfFinrankEq (ZMod 2) (AuxSpace m b) hfinrank).equivFun
  let cls (z : BinaryCube n) : Fin 6 := sixPartClass d σ q (e.symm z)
  let A (i : Fin 6) : Set (BinaryCube n) := {z | cls z = i}
  refine ⟨n, A, hdim_gt, ?_, ?_, ?_⟩
  · ext z
    simp [A]
  · intro i j hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzi hzj
    exact hij (hzi.symm.trans hzj)
  · intro i
    rw [isUniversalStepSet_iff_isUniversalOn]
    let v1 : BinaryCube 3 := fun _ => 1
    have liftSub : ∀ {S : Set (AuxSpace m b)}, IsUniversalOn d S →
        (∀ x y : AuxSpace m b, sixPartClass d σ q x = i → sixPartClass d σ q y = i →
          x + y ∉ S) →
        IsUniversalOn d (A i + A i)ᶜ := by
      intro S hS havoid L z
      obtain ⟨u, huS, hLu⟩ := hS (L.comp e.toLinearMap) (e.symm z)
      refine ⟨e u, ?_, by simpa using hLu⟩
      intro hmem
      rcases Set.mem_add.mp hmem with ⟨z₁, hz₁, z₂, hz₂, hsum⟩
      have hu_eq : e.symm z₁ + e.symm z₂ = u := by
        rw [← map_add, hsum, e.symm_apply_apply]
      exact havoid (e.symm z₁) (e.symm z₂) hz₁ hz₂ (hu_eq ▸ huS)
    fin_cases i
    · refine liftSub (isUniversalOn_sparseEditSet d v1) ?_
      intro x y hx hy hxy
      have hx0 : (6 : ℤ) * d < auxScore σ 0 x := by
        unfold sixPartClass at hx
        split_ifs at hx <;> first | contradiction | assumption
      have hy0 : (6 : ℤ) * d < auxScore σ 0 y := by
        unfold sixPartClass at hy
        split_ifs at hy <;> first | contradiction | assumption
      have herr := auxScore_sparseEdit_bound σ v1 hxy 0
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [v1, h10, ↓reduceIte, neg_mul, one_mul] at herr
      linarith [ (abs_le.mp herr).2 ]
    · refine liftSub (isUniversalOn_sparseEditSet d v1) ?_
      intro x y hx hy hxy
      have hx1 : (6 : ℤ) * d < auxScore σ 1 x := by
        unfold sixPartClass at hx
        split_ifs at hx <;> first | contradiction | assumption
      have hy1 : (6 : ℤ) * d < auxScore σ 1 y := by
        unfold sixPartClass at hy
        split_ifs at hy <;> first | contradiction | assumption
      have herr := auxScore_sparseEdit_bound σ v1 hxy 1
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [v1, h10, ↓reduceIte, neg_mul, one_mul] at herr
      linarith [ (abs_le.mp herr).2 ]
    · refine liftSub (isUniversalOn_sparseEditSet d v1) ?_
      intro x y hx hy hxy
      have hx2 : (6 : ℤ) * d < auxScore σ 2 x := by
        unfold sixPartClass at hx
        split_ifs at hx <;> first | contradiction | assumption
      have hy2 : (6 : ℤ) * d < auxScore σ 2 y := by
        unfold sixPartClass at hy
        split_ifs at hy <;> first | contradiction | assumption
      have herr := auxScore_sparseEdit_bound σ v1 hxy 2
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [v1, h10, ↓reduceIte, neg_mul, one_mul] at herr
      linarith [ (abs_le.mp herr).2 ]
    · refine liftSub (isUniversalOn_sparseEditSet d v1) ?_
      intro x y hx hy hxy
      have hx3 : (6 : ℤ) * d < -(auxScore σ 0 x + auxScore σ 1 x + auxScore σ 2 x) := by
        have hM : ¬ maxScore σ x ≤ 18 * d := by
          intro hle; unfold sixPartClass at hx; split_ifs at hx <;> contradiction
        have h0 : ¬ (6 : ℤ) * d < auxScore σ 0 x := by
          intro hlt; simp [sixPartClass, hM, hlt] at hx
        have h1 : ¬ (6 : ℤ) * d < auxScore σ 1 x := by
          intro hlt; simp [sixPartClass, hM, h0, hlt] at hx
        have h2 : ¬ (6 : ℤ) * d < auxScore σ 2 x := by
          intro hlt; simp [sixPartClass, hM, h0, h1, hlt] at hx
        exact neg_sum_gt_six_mul_of_maxScore_gt σ x hM h0 h1 h2
      have hy3 : (6 : ℤ) * d < -(auxScore σ 0 y + auxScore σ 1 y + auxScore σ 2 y) := by
        have hM : ¬ maxScore σ y ≤ 18 * d := by
          intro hle; unfold sixPartClass at hy; split_ifs at hy <;> contradiction
        have h0 : ¬ (6 : ℤ) * d < auxScore σ 0 y := by
          intro hlt; simp [sixPartClass, hM, hlt] at hy
        have h1 : ¬ (6 : ℤ) * d < auxScore σ 1 y := by
          intro hlt; simp [sixPartClass, hM, h0, hlt] at hy
        have h2 : ¬ (6 : ℤ) * d < auxScore σ 2 y := by
          intro hlt; simp [sixPartClass, hM, h0, h1, hlt] at hy
        exact neg_sum_gt_six_mul_of_maxScore_gt σ y hM h0 h1 h2
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have he0 := auxScore_sparseEdit_bound σ v1 hxy 0
      have he1 := auxScore_sparseEdit_bound σ v1 hxy 1
      have he2 := auxScore_sparseEdit_bound σ v1 hxy 2
      simp only [v1, h10, ↓reduceIte, neg_mul, one_mul] at he0 he1 he2
      linarith [ (abs_le.mp he0).1, (abs_le.mp he1).1, (abs_le.mp he2).1 ]
    · refine liftSub hU₁ ?_
      intro x y hx hy hxy
      have hx4 : maxScore σ x ≤ 18 * d ∧ q x = 0 := by
        unfold sixPartClass at hx
        split_ifs at hx with hM hq0
        all_goals try contradiction
        exact ⟨hM, hq0⟩
      have hy4 : maxScore σ y ≤ 18 * d ∧ q y = 0 := by
        unfold sixPartClass at hy
        split_ifs at hy with hM hq0
        all_goals try contradiction
        exact ⟨hM, hq0⟩
      have hq_sum := hq₁ x y hx4.1 hy4.1 hxy
      rw [hx4.2, hy4.2] at hq_sum
      exact absurd hq_sum (by decide)
    · refine liftSub hU₁ ?_
      intro x y hx hy hxy
      have hx5 : maxScore σ x ≤ 18 * d ∧ q x ≠ 0 := by
        unfold sixPartClass at hx
        split_ifs at hx with hM hq0
        all_goals try contradiction
        exact ⟨hM, hq0⟩
      have hy5 : maxScore σ y ≤ 18 * d ∧ q y ≠ 0 := by
        unfold sixPartClass at hy
        split_ifs at hy with hM hq0
        all_goals try contradiction
        exact ⟨hM, hq0⟩
      have hqx1 : q x = 1 := (zmod2_zero_or_one (q x)).resolve_left hx5.2
      have hqy1 : q y = 1 := (zmod2_zero_or_one (q y)).resolve_left hy5.2
      have hq_sum := hq₁ x y hx5.1 hy5.1 hxy
      rw [hqx1, hqy1, vec_add_self] at hq_sum
      exact absurd hq_sum (by decide)

end TruthMines.Results.Green52AffineConverse
