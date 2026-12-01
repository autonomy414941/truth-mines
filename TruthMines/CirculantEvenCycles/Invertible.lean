import TruthMines.CirculantEvenCycles.PathColoring

/-!
# Invertible 4-Regular Circulant Graphs of Odd Order

This module proves that every connected simple 4-regular circulant graph `C_n(a, b)` of odd
order `n ≥ 7` with both generators invertible (`Nat.Coprime a n` and `Nat.Coprime b n`)
admits a 3-ecd colouring whose third colour class has vertex support of cardinality at most `8`.
This extends the 3-ecd and ecd-index-3 conclusion of Theorem 19 of Diko and Mazák
(`arXiv:2611.41240v1`) to all invertible pairs regardless of parity, with a third-class support
bound of at most `8` (and at most `4` in the same-parity case via `rectOneColoring`, matching
Theorem 19's support size). It also provides the bounded-support building block for odd-order
`4r`-regular circulants.

The proof normalizes `C_n(a, b)` by a unit rescaling and optional sign flip to `C_n(1, S)` with
`2 ≤ S < n / 2` and modular inverse `T`, then dispatches across three closed-form `O(1)`
constructions:
- `rectOneColoring` (`k = 1`, third-class support `≤ 4`),
- `rectTwoColoring` (`k = 2`, third-class support `≤ 6`),
- `twoQuadsColoring` (two 4-cycles, third-class support `≤ 8`).
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-! ### Modular arithmetic and local 4-tuple helpers -/

private lemma mul_inv_mod_cancel_left {n S T u : ℕ}
    (hST : (S * T) % n = 1) (hu : u < n) :
    (S * ((T * u) % n)) % n = u := by
  calc (S * ((T * u) % n)) % n
      = (S * (T * u)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((S * T) * u) % n := by rw [mul_assoc]
    _ = (((S * T) % n) * (u % n)) % n := Nat.mul_mod _ _ _
    _ = (1 * (u % n)) % n := by rw [hST]
    _ = u := by rw [one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]

private lemma mul_T_mod_inj {n S T u₁ u₂ : ℕ}
    (hST : (S * T) % n = 1) (hu₁ : u₁ < n) (hu₂ : u₂ < n)
    (h : (T * u₁) % n = (T * u₂) % n) : u₁ = u₂ := by
  calc u₁ = (S * ((T * u₁) % n)) % n := (mul_inv_mod_cancel_left hST hu₁).symm
    _ = (S * ((T * u₂) % n)) % n := by rw [h]
    _ = u₂ := mul_inv_mod_cancel_left hST hu₂

private lemma mul_T_mod_sub_S {n S T u : ℕ}
    (hSn : S < n) (hST : (S * T) % n = 1) :
    (T * ((u + n - S) % n)) % n =
      if (T * u) % n = 0 then n - 1 else (T * u) % n - 1 := by
  set m := (T * u) % n
  set m' := (T * ((u + n - S) % n)) % n
  have hn0 : 0 < n := by omega
  have hm_lt : m < n := Nat.mod_lt _ hn0
  have hm'_lt : m' < n := Nat.mod_lt _ hn0
  have h1 : m' = (T * (u + n - S)) % n := by
    dsimp only [m']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hsum : (m' + 1) % n = m := by
    calc (m' + 1) % n
        = ((T * (u + n - S)) % n + (S * T) % n) % n := by rw [h1, hST]
      _ = (T * (u + n - S) + S * T) % n := (Nat.add_mod _ _ _).symm
      _ = (T * (u + n - S + S)) % n := by rw [mul_comm S T, ← mul_add]
      _ = (T * (u + n)) % n := by rw [Nat.sub_add_cancel (by omega)]
      _ = (T * u + T * n) % n := by rw [mul_add]
      _ = m := Nat.add_mul_mod_self_right _ _ _
  by_cases hlt : m' + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hsum
    split_ifs with h0 <;> omega
  · have hm'_eq : m' + 1 = n := by omega
    rw [hm'_eq, Nat.mod_self] at hsum
    split_ifs with h0
    · omega
    · exact absurd hsum.symm h0

private lemma sub_one_mod {n u : ℕ} (hu : u < n) :
    (u + n - 1) % n = if u = 0 then n - 1 else u - 1 := by
  split_ifs with h
  · subst h
    simp only [zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show u + n - 1 = (u - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sub_S_mod {n S u : ℕ} (hSn : S < n) (hu : u < n) :
    (u + n - S) % n = if u < S then u + n - S else u - S := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show u + n - S = (u - S) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma inv_bounds_of_two_le {n S T : ℕ}
    (hS : 2 ≤ S) (h2S : 2 * S < n) (hT0 : 0 < T) (hTn : T < n)
    (hST : (S * T) % n = 1) :
    2 ≤ T ∧ T ≤ n - 2 := by
  have hT_ne1 : T ≠ 1 := by
    intro h
    subst h
    rw [mul_one, Nat.mod_eq_of_lt (by omega)] at hST
    omega
  have hT_ne_last : T ≠ n - 1 := by
    intro h
    have hsum : (S * T + S) % n = 0 := by
      have : S * T + S = S * n := by
        rw [h, show S * (n - 1) + S = S * (n - 1 + 1) by ring, Nat.sub_add_cancel (by omega)]
      rw [this, Nat.mul_mod_left]
    have hsum' : (S * T + S) % n = (1 + S) % n := by
      rw [Nat.add_mod, hST, Nat.add_mod_mod]
    rw [hsum', Nat.mod_eq_of_lt (by omega)] at hsum
    omega
  omega

private lemma zmod_eq_natCast_of_val_eq {n k : ℕ} [NeZero n] {v : ZMod n}
    (h : v.val = k) : v = (k : ZMod n) := by
  rw [← h, ZMod.natCast_zmod_val]

private lemma validFourTuple_even_odd_pair {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val % 2 = 0) (h2 : c₂.val % 2 = 0)
    (h3 : c₃.val % 2 = 1) (h4 : c₄.val % 2 = 1)
    (h12 : c₁.val ≠ c₂.val)
    (hpair : (c₁.val / 2 = c₃.val / 2 ∧ c₂.val / 2 = c₄.val / 2) ∨
             (c₁.val / 2 = c₄.val / 2 ∧ c₂.val / 2 = c₃.val / 2)) :
    ValidFourTuple c₁ c₂ c₃ c₄ :=
  validFourTuple_of_even_odd h1 h2 h3 h4 (fun h => h12 (congrArg Fin.val h)) hpair

private lemma validFourTuple_bulk {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val % 2 = 0) (h2 : c₂.val % 2 = 0)
    (h3 : c₃.val % 2 = 1) (h4 : c₄.val % 2 = 1)
    (hl1 : c₁.val < 4) (hl2 : c₂.val < 4) (hl3 : c₃.val < 4) (hl4 : c₄.val < 4)
    (h12 : c₁.val ≠ c₂.val) (h34 : c₃.val ≠ c₄.val) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  refine validFourTuple_even_odd_pair h1 h2 h3 h4 h12 ?_
  omega

private lemma validFourTuple_four_five_odd_even {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val = 4) (h2 : c₂.val = 5)
    (c : ℕ) (hc : c < 2)
    (h34 : (c₃.val = 2 * c + 1 ∧ c₄.val = 2 * c) ∨ (c₃.val = 2 * c ∧ c₄.val = 2 * c + 1)) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  have hc1 : c₁ = (⟨4, by decide⟩ : Fin 6) := Fin.ext h1
  have hc2 : c₂ = (⟨5, by decide⟩ : Fin 6) := Fin.ext h2
  rw [hc1, hc2]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hc3 : c₃ = (⟨1, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨0, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide
  · have hc3 : c₃ = (⟨0, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨1, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide
  · have hc3 : c₃ = (⟨3, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨2, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide
  · have hc3 : c₃ = (⟨2, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨3, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide

private lemma validFourTuple_five_zero_one_four {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val = 5) (h2 : c₂.val = 0)
    (h34 : (c₃.val = 1 ∧ c₄.val = 4) ∨ (c₃.val = 4 ∧ c₄.val = 1)) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  have hc1 : c₁ = (⟨5, by decide⟩ : Fin 6) := Fin.ext h1
  have hc2 : c₂ = (⟨0, by decide⟩ : Fin 6) := Fin.ext h2
  rw [hc1, hc2]
  rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hc3 : c₃ = (⟨1, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨4, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide
  · have hc3 : c₃ = (⟨4, by decide⟩ : Fin 6) := Fin.ext h3
    have hc4 : c₄ = (⟨1, by decide⟩ : Fin 6) := Fin.ext h4
    rw [hc3, hc4]; unfold ValidFourTuple; decide

private def isoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H :=
  h ▸ RelIso.refl G.Adj

private lemma exists_threeEcd_support_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {B : ℕ}
    (h : ∃ F : Sym2 V → Fin 6, IsKEcdColoring G 3 F ∧
      (classSupport G F (⟨2, by omega⟩ : Fin 3)).card ≤ B) :
    ∃ F : Sym2 W → Fin 6, IsKEcdColoring H 3 F ∧
      (classSupport H F (⟨2, by omega⟩ : Fin 3)).card ≤ B := by
  rcases h with ⟨F, hcol, hcard⟩
  refine ⟨fun x => F (x.map e.symm), isKEcdColoring_of_iso e hcol, ?_⟩
  rw [classSupport_of_iso e F (⟨2, by omega⟩ : Fin 3), Finset.card_map]
  exact hcard

private lemma coprime_of_mul_mod_eq_one {n a t : ℕ} (h : (a * t) % n = 1) :
    Nat.Coprime a n := by
  rw [Nat.Coprime]
  have hdvd : Nat.gcd a n ∣ 1 := by
    rw [← h]
    have h1 : Nat.gcd a n ∣ a * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a n) t
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have hdiv := Nat.div_add_mod (a * t) n
    have h3 : Nat.gcd a n ∣ n * (a * t / n) := dvd_mul_of_dvd_left h2 _
    exact (Nat.dvd_add_right h3).mp (hdiv.symm ▸ h1)
  exact Nat.dvd_one.mp hdvd

/-! ### Construction 1: `rectOneColoring` (`k = 1`, third-class support ≤ 4) -/

private def rectOneF1 (S u : ℕ) : Fin 6 :=
  if u = 0 ∨ u = S then ⟨4, by omega⟩
  else if u < S then ⟨2 * ((u - 1) % 2), by omega⟩
  else ⟨2 * ((u - (S + 1)) % 2), by omega⟩

private def rectOneFSOfM (S T m : ℕ) : Fin 6 :=
  if m = 0 ∨ m = T then ⟨5, by omega⟩
  else if m < T then ⟨2 * ((S - 1 + m) % 2) + 1, by omega⟩
  else ⟨2 * ((m - (T + 1)) % 2) + 1, by omega⟩

private lemma rectOneF1_even (S u : ℕ) : (rectOneF1 S u).val % 2 = 0 := by
  unfold rectOneF1; split_ifs <;> dsimp only <;> omega

private lemma rectOneFSOfM_odd (S T m : ℕ) : (rectOneFSOfM S T m).val % 2 = 1 := by
  unfold rectOneFSOfM; split_ifs <;> dsimp only <;> omega

private lemma rectOneF1_four {S u : ℕ} (h : u = 0 ∨ u = S) : (rectOneF1 S u).val = 4 := by
  simp only [rectOneF1, if_pos h]

private lemma rectOneF1_lo {S u : ℕ} (h0 : 0 < u) (hS : u < S) :
    (rectOneF1 S u).val = 2 * ((u - 1) % 2) := by
  simp only [rectOneF1, if_neg (by omega : ¬ (u = 0 ∨ u = S)), if_pos hS]

private lemma rectOneF1_hi {S u : ℕ} (hS : S < u) :
    (rectOneF1 S u).val = 2 * ((u - (S + 1)) % 2) := by
  simp only [rectOneF1, if_neg (by omega : ¬ (u = 0 ∨ u = S)), if_neg (by omega : ¬ (u < S))]

private lemma rectOneFSOfM_five {S T m : ℕ} (h : m = 0 ∨ m = T) :
    (rectOneFSOfM S T m).val = 5 := by
  simp only [rectOneFSOfM, if_pos h]

private lemma rectOneFSOfM_lo {S T m : ℕ} (h0 : 0 < m) (hT : m < T) :
    (rectOneFSOfM S T m).val = 2 * ((S - 1 + m) % 2) + 1 := by
  simp only [rectOneFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = T)), if_pos hT]

private lemma rectOneFSOfM_hi {S T m : ℕ} (hT : T < m) :
    (rectOneFSOfM S T m).val = 2 * ((m - (T + 1)) % 2) + 1 := by
  simp only [rectOneFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = T)), if_neg (by omega : ¬ (m < T))]

/-- Explicit `1 × 1` rectangle 3-ecd colouring of `C_n(1, S)` with third-class support at most `4`,
applicable whenever `S` and its modular inverse `T` have the same parity. -/
theorem rectOneColoring {n S T : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (hS : 2 ≤ S) (h2S : 2 * S < n)
    (hT0 : 0 < T) (hTn : T < n)
    (hST : (S * T) % n = 1) (hpar : S % 2 = T % 2) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  have ⟨hT2, hTle⟩ := inv_bounds_of_two_le hS h2S hT0 hTn hST
  let f₁ : Fin n → Fin 6 := fun v => rectOneF1 S v.val
  let fS : Fin n → Fin 6 := fun v => rectOneFSOfM S T ((T * v.val) % n)
  have hm0 : (T * 0) % n = 0 := by simp
  have hm1 : (T * 1) % n = T := by rw [mul_one, Nat.mod_eq_of_lt hTn]
  have hmS : (T * S) % n = 1 := by rw [mul_comm, hST]
  have hmS1 : (T * (S + 1)) % n = T + 1 := by
    calc (T * (S + 1)) % n
        = (S * T + T) % n := by rw [mul_add, mul_one, mul_comm T S]
      _ = ((S * T) % n + T % n) % n := Nat.add_mod _ _ _
      _ = (1 + T) % n := by rw [hST, Nat.mod_eq_of_lt hTn]
      _ = T + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  have hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v) := by
    rintro ⟨u, hu⟩
    dsimp only [f₁, fS]
    rw [sub_one_mod hu, mul_T_mod_sub_S (by omega : S < n) hST]
    set m := (T * u) % n with hm_def
    have hm_lt : m < n := Nat.mod_lt _ (NeZero.pos n)
    by_cases hu0 : u = 0
    · subst hu0
      have hm_eq : m = 0 := hm_def.trans hm0
      rw [if_pos rfl, hm_eq, if_pos rfl]
      refine validFourTuple_even_odd_pair (rectOneF1_even _ _) (rectOneF1_even _ _)
        (rectOneFSOfM_odd _ _ _) (rectOneFSOfM_odd _ _ _) ?_ (Or.inl ?_)
      · rw [rectOneF1_hi (by omega), rectOneF1_four (Or.inl rfl)]; omega
      · rw [rectOneF1_hi (by omega), rectOneF1_four (Or.inl rfl),
          rectOneFSOfM_hi (by omega), rectOneFSOfM_five (Or.inl rfl)]
        omega
    · by_cases hu1 : u = 1
      · subst hu1
        have hm_eq : m = T := hm_def.trans hm1
        rw [if_neg hu0, hm_eq, if_neg (by omega : T ≠ 0)]
        refine validFourTuple_even_odd_pair (rectOneF1_even _ _) (rectOneF1_even _ _)
          (rectOneFSOfM_odd _ _ _) (rectOneFSOfM_odd _ _ _) ?_ (Or.inr ?_)
        · rw [rectOneF1_four (Or.inl rfl), rectOneF1_lo (by omega) (by omega)]; omega
        · rw [rectOneF1_four (Or.inl rfl), rectOneF1_lo (by omega) (by omega),
            rectOneFSOfM_five (Or.inr rfl), rectOneFSOfM_lo (by omega) (by omega)]
          omega
      · by_cases huS : u = S
        · subst huS
          have hm_eq : m = 1 := hm_def.trans hmS
          rw [if_neg hu0, hm_eq, if_neg (by omega : (1 : ℕ) ≠ 0)]
          refine validFourTuple_even_odd_pair (rectOneF1_even _ _) (rectOneF1_even _ _)
            (rectOneFSOfM_odd _ _ _) (rectOneFSOfM_odd _ _ _) ?_ (Or.inr ?_)
          · rw [rectOneF1_lo (by omega) (by omega), rectOneF1_four (Or.inr rfl)]; omega
          · rw [rectOneF1_lo (by omega) (by omega), rectOneF1_four (Or.inr rfl),
              rectOneFSOfM_five (Or.inl rfl), rectOneFSOfM_lo (by omega) (by omega)]
            omega
        · by_cases huS1 : u = S + 1
          · subst huS1
            have hm_eq : m = T + 1 := hm_def.trans hmS1
            rw [if_neg hu0, hm_eq, if_neg (by omega : T + 1 ≠ 0)]
            refine validFourTuple_even_odd_pair (rectOneF1_even _ _) (rectOneF1_even _ _)
              (rectOneFSOfM_odd _ _ _) (rectOneFSOfM_odd _ _ _) ?_ (Or.inl ?_)
            · rw [rectOneF1_four (Or.inr (by omega)), rectOneF1_hi (by omega)]; omega
            · rw [rectOneF1_four (Or.inr (by omega)), rectOneF1_hi (by omega),
                rectOneFSOfM_five (Or.inr (by omega)), rectOneFSOfM_hi (by omega)]
              omega
          · -- Bulk vertex: `u ∉ {0, 1, S, S + 1}` and `m ∉ {0, 1, T, T + 1}`
            have hm_ne0 : m ≠ 0 := fun h => hu0 (mul_T_mod_inj hST hu (by omega) (h.trans hm0.symm))
            have hm_neT : m ≠ T := fun h => hu1 (mul_T_mod_inj hST hu (by omega) (h.trans hm1.symm))
            have hm_ne1 : m ≠ 1 := fun h => huS (mul_T_mod_inj hST hu (by omega) (h.trans hmS.symm))
            have hm_neT1 : m ≠ T + 1 :=
              fun h => huS1 (mul_T_mod_inj hST hu (by omega) (h.trans hmS1.symm))
            rw [if_neg hu0, if_neg hm_ne0]
            have hf1_props :
                (rectOneF1 S (u - 1)).val < 4 ∧ (rectOneF1 S u).val < 4 ∧
                (rectOneF1 S (u - 1)).val ≠ (rectOneF1 S u).val := by
              rcases (by omega : u < S ∨ S + 1 < u) with hlt | hgt
              · rw [rectOneF1_lo (by omega) (by omega), rectOneF1_lo (by omega) hlt]; omega
              · rw [rectOneF1_hi (by omega), rectOneF1_hi (by omega)]; omega
            have hfS_props :
                (rectOneFSOfM S T (m - 1)).val < 4 ∧ (rectOneFSOfM S T m).val < 4 ∧
                (rectOneFSOfM S T (m - 1)).val ≠ (rectOneFSOfM S T m).val := by
              rcases (by omega : m < T ∨ T + 1 < m) with hlt | hgt
              · rw [rectOneFSOfM_lo (by omega) (by omega), rectOneFSOfM_lo (by omega) hlt]; omega
              · rw [rectOneFSOfM_hi (by omega), rectOneFSOfM_hi (by omega)]; omega
            exact validFourTuple_bulk (rectOneF1_even _ _) (rectOneF1_even _ _)
              (rectOneFSOfM_odd _ _ _) (rectOneFSOfM_odd _ _ _)
              hf1_props.1 hf1_props.2.1 hfS_props.1 hfS_props.2.1
              hf1_props.2.2 hfS_props.2.2
  rcases exists_isKEcdColoring_three_circulantOneS hS h2S f₁ fS hvalid with ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, ?_⟩
  let suppSet : Finset (ZMod n) :=
    {((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n), (S : ZMod n), ((S + 1 : ℕ) : ZMod n)}
  have hsub : classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ⊆ suppSet := by
    intro v hv
    rw [hsupp v] at hv
    simp only [suppSet, Finset.mem_insert, Finset.mem_singleton]
    have hvlt : v.val < n := v.val_lt
    have hf1_ge4 : ∀ x : ℕ, (rectOneF1 S x).val ≥ 4 → x = 0 ∨ x = S := by
      intro x hx; unfold rectOneF1 at hx; split_ifs at hx <;> dsimp only at hx <;> omega
    have hfS_ge4 : ∀ x : ℕ, x < n → (rectOneFSOfM S T ((T * x) % n)).val ≥ 4 →
        x = 0 ∨ x = 1 := by
      intro x hx hge
      have hm_eq : (T * x) % n = 0 ∨ (T * x) % n = T := by
        unfold rectOneFSOfM at hge; split_ifs at hge <;> dsimp only at hge <;> omega
      rcases hm_eq with h0 | hT
      · left; exact mul_T_mod_inj hST hx (by omega) (h0.trans hm0.symm)
      · right; exact mul_T_mod_inj hST hx (by omega) (hT.trans hm1.symm)
    dsimp only [f₁, fS] at hv
    rcases hv with h1 | h2 | h3 | h4
    · have hp := hf1_ge4 _ h1
      rw [sub_one_mod hvlt] at hp
      split_ifs at hp with hz
      · omega
      · rcases hp with hp | hp
        · right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hf1_ge4 _ h2 with h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; right; left; exact zmod_eq_natCast_of_val_eq h
    · have hp := hfS_ge4 _ (Nat.mod_lt _ (NeZero.pos n)) h3
      rw [sub_S_mod (by omega) hvlt] at hp
      split_ifs at hp with hlt
      · omega
      · rcases hp with hp | hp
        · right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hfS_ge4 _ hvlt h4 with h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; left; exact zmod_eq_natCast_of_val_eq h
  calc (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card
      ≤ suppSet.card := Finset.card_le_card hsub
    _ ≤ 4 := by
        dsimp only [suppSet]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp

/-! ### Construction 2: `rectTwoColoring` (`k = 2`, third-class support ≤ 6) -/

private def rectTwoF1 (S u : ℕ) : Fin 6 :=
  if u = 0 ∨ u = S then ⟨4, by omega⟩
  else if u = 1 ∨ u = S + 1 then ⟨5, by omega⟩
  else if u < S then ⟨2 * ((u - 2) % 2), by omega⟩
  else ⟨2 * ((u - (S + 2)) % 2), by omega⟩

private def rectTwoBaseClass (S M m : ℕ) : ℕ :=
  if 1 ≤ m ∧ m < M then (S - 2 + m) % 2 else (m - (M + 1)) % 2

private lemma rectTwoBaseClass_lt_two (S M m : ℕ) : rectTwoBaseClass S M m < 2 := by
  unfold rectTwoBaseClass; split_ifs <;> omega

private lemma rectTwoBaseClass_lo {S M m : ℕ} (h1 : 1 ≤ m) (hM : m < M) :
    rectTwoBaseClass S M m = (S - 2 + m) % 2 := by
  simp only [rectTwoBaseClass, if_pos (And.intro h1 hM)]

private lemma rectTwoBaseClass_hi {S M m : ℕ} (hM : M ≤ m) :
    rectTwoBaseClass S M m = (m - (M + 1)) % 2 := by
  simp only [rectTwoBaseClass, if_neg (by omega : ¬ (1 ≤ m ∧ m < M))]

private def rectTwoFSOfM (S T M m : ℕ) : Fin 6 :=
  if m = 0 then ⟨5, by omega⟩
  else if m = M then ⟨4, by omega⟩
  else if m = T then ⟨2 * rectTwoBaseClass S M (T - 1),
    by have := rectTwoBaseClass_lt_two S M (T - 1); omega⟩
  else ⟨2 * rectTwoBaseClass S M m + 1,
    by have := rectTwoBaseClass_lt_two S M m; omega⟩

private lemma rectTwoF1_four {S u : ℕ} (h : u = 0 ∨ u = S) : (rectTwoF1 S u).val = 4 := by
  simp only [rectTwoF1, if_pos h]

private lemma rectTwoF1_five {S u : ℕ} (hS : 3 ≤ S) (h : u = 1 ∨ u = S + 1) :
    (rectTwoF1 S u).val = 5 := by
  simp only [rectTwoF1, if_neg (by omega : ¬ (u = 0 ∨ u = S)), if_pos h]

private lemma rectTwoF1_lo {S u : ℕ} (h2 : 2 ≤ u) (hS : u < S) :
    (rectTwoF1 S u).val = 2 * ((u - 2) % 2) := by
  simp only [rectTwoF1, if_neg (by omega : ¬ (u = 0 ∨ u = S)),
    if_neg (by omega : ¬ (u = 1 ∨ u = S + 1)), if_pos hS]

private lemma rectTwoF1_hi {S u : ℕ} (hS : S + 2 ≤ u) :
    (rectTwoF1 S u).val = 2 * ((u - (S + 2)) % 2) := by
  simp only [rectTwoF1, if_neg (by omega : ¬ (u = 0 ∨ u = S)),
    if_neg (by omega : ¬ (u = 1 ∨ u = S + 1)), if_neg (by omega : ¬ (u < S))]

private lemma rectTwoFSOfM_zero (S T M : ℕ) : (rectTwoFSOfM S T M 0).val = 5 := by
  unfold rectTwoFSOfM; rw [if_pos rfl]

private lemma rectTwoFSOfM_M {S T M : ℕ} (hM : M ≠ 0) : (rectTwoFSOfM S T M M).val = 4 := by
  unfold rectTwoFSOfM; rw [if_neg hM, if_pos rfl]

private lemma rectTwoFSOfM_T {S T M : ℕ} (hT0 : T ≠ 0) (hTM : T ≠ M) :
    (rectTwoFSOfM S T M T).val = 2 * rectTwoBaseClass S M (T - 1) := by
  unfold rectTwoFSOfM; rw [if_neg hT0, if_neg hTM, if_pos rfl]

private lemma rectTwoFSOfM_other {S T M m : ℕ} (h0 : m ≠ 0) (hM : m ≠ M) (hT : m ≠ T) :
    (rectTwoFSOfM S T M m).val = 2 * rectTwoBaseClass S M m + 1 := by
  simp only [rectTwoFSOfM, if_neg h0, if_neg hM, if_neg hT]

private lemma rectTwo_param_bounds {n S T : ℕ}
    (hodd : Odd n) (hn : 7 ≤ n)
    (hS : 3 ≤ S) (h2S : 2 * S < n)
    (hT0 : 0 < T) (hTn : T < n)
    (hST : (S * T) % n = 1) :
    3 ≤ T ∧ T ≤ n - 2 ∧ 3 ≤ (2 * T) % n ∧ (2 * T) % n ≤ n - 3 ∧
    (2 * T) % n ≠ T ∧ (2 * T) % n ≠ T - 1 ∧ (2 * T) % n ≠ T + 1 := by
  rcases hodd with ⟨kn, hkn⟩
  have ⟨hT2, hTle⟩ := inv_bounds_of_two_le (by omega) h2S hT0 hTn hST
  have hT_ne2 : T ≠ 2 := by
    intro h
    subst h
    rw [mul_comm, Nat.mod_eq_of_lt h2S] at hST
    omega
  have hT3 : 3 ≤ T := by omega
  set M := (2 * T) % n with hM_def
  have hM_lt : M < n := Nat.mod_lt _ (by omega)
  have hM_val : M = if 2 * T < n then 2 * T else 2 * T - n := by
    dsimp only [M]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (2 * T) % n = ((2 * T - n) + n) % n := by congr 1; omega
        _ = (2 * T - n) % n := Nat.add_mod_right _ _
        _ = 2 * T - n := Nat.mod_eq_of_lt (by omega)
  have hM_ne0 : M ≠ 0 := by rw [hM_val]; split_ifs <;> omega
  have hM_ne1 : M ≠ 1 := by
    intro h
    have h1 : (S * (2 * T)) % n = S := by
      calc (S * (2 * T)) % n
          = (S % n * ((2 * T) % n)) % n := Nat.mul_mod _ _ _
        _ = (S % n * 1) % n := by rw [← hM_def, h]
        _ = S := by rw [mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (S * (2 * T)) % n = 2 := by
      calc (S * (2 * T)) % n
          = (2 * (S * T)) % n := by rw [show S * (2 * T) = 2 * (S * T) by ring]
        _ = (2 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
        _ = 2 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hM_ne2 : M ≠ 2 := by rw [hM_val]; split_ifs <;> omega
  have hM_ne_n1 : M ≠ n - 1 := by
    intro h
    have h1 : (S * (2 * T) + S) % n = 0 := by
      calc (S * (2 * T) + S) % n
          = ((S * (2 * T)) % n + S % n) % n := Nat.add_mod _ _ _
        _ = ((S % n * ((2 * T) % n)) % n + S % n) % n := by rw [Nat.mul_mod S (2 * T) n]
        _ = ((S % n * (n - 1)) % n + S % n) % n := by rw [← hM_def, h]
        _ = (S % n * (n - 1) + S % n) % n := Nat.mod_add_mod _ _ _
        _ = (S % n * n) % n := by
            rw [show S % n * (n - 1) + S % n = S % n * (n - 1 + 1) by ring,
              Nat.sub_add_cancel (by omega)]
        _ = 0 := Nat.mul_mod_left _ _
    have h2 : (S * (2 * T) + S) % n = 2 + S := by
      have hS2T : (S * (2 * T)) % n = 2 := by
        calc (S * (2 * T)) % n
            = (2 * (S * T)) % n := by rw [show S * (2 * T) = 2 * (S * T) by ring]
          _ = (2 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
          _ = 2 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      calc (S * (2 * T) + S) % n
          = ((S * (2 * T)) % n + S % n) % n := Nat.add_mod _ _ _
        _ = (2 + S) % n := by rw [hS2T, Nat.mod_eq_of_lt (show S < n by omega)]
        _ = 2 + S := Nat.mod_eq_of_lt (by omega)
    omega
  have hM_ne_n2 : M ≠ n - 2 := by rw [hM_val]; split_ifs <;> omega
  refine ⟨hT3, hTle, by omega, by omega, ?_, ?_, ?_⟩ <;> (rw [hM_val]; split_ifs <;> omega)

/-- Explicit `1 × 2` rectangle 3-ecd colouring of `C_n(1, S)` with third-class support at most `6`,
applicable whenever `3 ≤ S < n / 2` and `((2 * T) % n) % 2 = (S + 1) % 2`. -/
theorem rectTwoColoring {n S T : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (hS : 3 ≤ S) (h2S : 2 * S < n)
    (hT0 : 0 < T) (hTn : T < n)
    (hST : (S * T) % n = 1) (hpar : ((2 * T) % n) % 2 = (S + 1) % 2) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 6 := by
  have ⟨hT3, hTle, hM3, hMle, hM_neT, hM_neTm1, hM_neTp1⟩ :=
    rectTwo_param_bounds hodd hn hS h2S hT0 hTn hST
  rcases hodd with ⟨kn, hkn⟩
  set M := (2 * T) % n with hM_def
  have hM_eq : M = if 2 * T < n then 2 * T else 2 * T - n := by
    dsimp only [M]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · calc (2 * T) % n = ((2 * T - n) + n) % n := by congr 1; omega
        _ = (2 * T - n) % n := Nat.add_mod_right _ _
        _ = 2 * T - n := Nat.mod_eq_of_lt (by omega)
  have hbase_T_eq : rectTwoBaseClass S M (T + 1) = rectTwoBaseClass S M (T - 1) := by
    by_cases hlt : 2 * T < n
    · rw [if_pos hlt] at hM_eq
      rw [rectTwoBaseClass_lo (by omega) (by omega), rectTwoBaseClass_lo (by omega) (by omega)]
      omega
    · rw [if_neg hlt] at hM_eq
      rw [rectTwoBaseClass_hi (by omega), rectTwoBaseClass_hi (by omega)]
      omega
  let f₁ : Fin n → Fin 6 := fun v => rectTwoF1 S v.val
  let fS : Fin n → Fin 6 := fun v => rectTwoFSOfM S T M ((T * v.val) % n)
  have hm0 : (T * 0) % n = 0 := by simp
  have hm1 : (T * 1) % n = T := by rw [mul_one, Nat.mod_eq_of_lt hTn]
  have hm2 : (T * 2) % n = M := by rw [mul_comm, ← hM_def]
  have hmS : (T * S) % n = 1 := by rw [mul_comm, hST]
  have hmS1 : (T * (S + 1)) % n = T + 1 := by
    calc (T * (S + 1)) % n
        = (S * T + T) % n := by rw [mul_add, mul_one, mul_comm T S]
      _ = ((S * T) % n + T % n) % n := Nat.add_mod _ _ _
      _ = (1 + T) % n := by rw [hST, Nat.mod_eq_of_lt hTn]
      _ = T + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  have hmS2 : (T * (S + 2)) % n = M + 1 := by
    calc (T * (S + 2)) % n
        = (S * T + 2 * T) % n := by ring_nf
      _ = ((S * T) % n + (2 * T) % n) % n := Nat.add_mod _ _ _
      _ = (1 + M) % n := by rw [hST, ← hM_def]
      _ = M + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  have hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v) := by
    rintro ⟨u, hu⟩
    dsimp only [f₁, fS]
    rw [sub_one_mod hu, mul_T_mod_sub_S (by omega : S < n) hST]
    set m := (T * u) % n with hm_def
    have hm_lt : m < n := Nat.mod_lt _ (NeZero.pos n)
    by_cases hu0 : u = 0
    · subst hu0
      have hm_eq : m = 0 := hm_def.trans hm0
      rw [if_pos rfl, hm_eq, if_pos rfl]
      have h1 : (rectTwoF1 S (n - 1)).val = 2 * ((n - 1 - (S + 2)) % 2) :=
        rectTwoF1_hi (by omega)
      have h2 : (rectTwoF1 S 0).val = 4 := rectTwoF1_four (Or.inl rfl)
      have h3 : (rectTwoFSOfM S T M (n - 1)).val = 2 * ((n - 1 - (M + 1)) % 2) + 1 := by
        rw [rectTwoFSOfM_other (by omega) (by omega) (by omega), rectTwoBaseClass_hi (by omega)]
      have h4 : (rectTwoFSOfM S T M 0).val = 5 := rectTwoFSOfM_zero S T M
      refine validFourTuple_even_odd_pair (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by omega))
    · by_cases hu1 : u = 1
      · subst hu1
        have hm_eq : m = T := hm_def.trans hm1
        rw [if_neg hu0, hm_eq, if_neg (by omega : T ≠ 0)]
        refine validFourTuple_four_five_odd_even ?_ ?_ (rectTwoBaseClass S M (T - 1))
          (rectTwoBaseClass_lt_two S M (T - 1)) (Or.inl ⟨?_, ?_⟩)
        · exact rectTwoF1_four (Or.inl rfl)
        · exact rectTwoF1_five hS (Or.inl rfl)
        · exact rectTwoFSOfM_other (by omega) (by omega) (by omega)
        · exact rectTwoFSOfM_T (by omega) (by omega)
      · by_cases hu2 : u = 2
        · subst hu2
          have hm_eq : m = M := hm_def.trans hm2
          rw [if_neg hu0, hm_eq, if_neg (by omega : M ≠ 0)]
          refine validFourTuple_five_zero_one_four ?_ ?_ (Or.inl ⟨?_, ?_⟩)
          · exact rectTwoF1_five hS (Or.inl rfl)
          · rw [rectTwoF1_lo (by omega) (by omega)]
          · rw [rectTwoFSOfM_other (by omega) (by omega) (by omega),
              rectTwoBaseClass_lo (by omega) (by omega)]
            omega
          · exact rectTwoFSOfM_M (by omega)
        · by_cases huS : u = S
          · subst u
            have hm_eq : m = 1 := hm_def.trans hmS
            rw [if_neg hu0, hm_eq, if_neg (by omega : (1 : ℕ) ≠ 0)]
            have h1 : (rectTwoF1 S (S - 1)).val = 2 * ((S - 1 - 2) % 2) :=
              rectTwoF1_lo (by omega) (by omega)
            have h2 : (rectTwoF1 S S).val = 4 := rectTwoF1_four (Or.inr rfl)
            have h3 : (rectTwoFSOfM S T M (1 - 1)).val = 5 := rectTwoFSOfM_zero S T M
            have h4 : (rectTwoFSOfM S T M 1).val = 2 * ((S - 2 + 1) % 2) + 1 := by
              rw [rectTwoFSOfM_other (by omega) (by omega) (by omega),
                rectTwoBaseClass_lo (by omega) (by omega)]
            refine validFourTuple_even_odd_pair (by omega) (by omega) (by omega) (by omega)
              (by omega) (Or.inr (by omega))
          · by_cases huS1 : u = S + 1
            · subst huS1
              have hm_eq : m = T + 1 := hm_def.trans hmS1
              rw [if_neg hu0, hm_eq, if_neg (by omega : T + 1 ≠ 0)]
              refine validFourTuple_four_five_odd_even ?_ ?_ (rectTwoBaseClass S M (T - 1))
                (rectTwoBaseClass_lt_two S M (T - 1)) (Or.inr ⟨?_, ?_⟩)
              · exact rectTwoF1_four (Or.inr (by omega))
              · exact rectTwoF1_five hS (Or.inr rfl)
              · rw [show T + 1 - 1 = T by omega]
                exact rectTwoFSOfM_T (by omega) (by omega)
              · rw [rectTwoFSOfM_other (by omega) (by omega) (by omega), hbase_T_eq]
            · by_cases huS2 : u = S + 2
              · subst huS2
                have hm_eq : m = M + 1 := hm_def.trans hmS2
                rw [if_neg hu0, hm_eq, if_neg (by omega : M + 1 ≠ 0)]
                refine validFourTuple_five_zero_one_four ?_ ?_ (Or.inr ⟨?_, ?_⟩)
                · exact rectTwoF1_five hS (Or.inr (by omega))
                · rw [rectTwoF1_hi (by omega)]; omega
                · rw [show M + 1 - 1 = M by omega]
                  exact rectTwoFSOfM_M (by omega)
                · rw [rectTwoFSOfM_other (by omega) (by omega) (by omega),
                    rectTwoBaseClass_hi (by omega)]
                  omega
              · -- Bulk vertex: `u ∉ {0, 1, 2, S, S + 1, S + 2}`
                have hm_ne0 : m ≠ 0 :=
                  fun h => hu0 (mul_T_mod_inj hST hu (by omega) (h.trans hm0.symm))
                have hm_neT : m ≠ T :=
                  fun h => hu1 (mul_T_mod_inj hST hu (by omega) (h.trans hm1.symm))
                have hm_neM : m ≠ M :=
                  fun h => hu2 (mul_T_mod_inj hST hu (by omega) (h.trans hm2.symm))
                have hm_ne1 : m ≠ 1 :=
                  fun h => huS (mul_T_mod_inj hST hu (by omega) (h.trans hmS.symm))
                have hm_neT1 : m ≠ T + 1 :=
                  fun h => huS1 (mul_T_mod_inj hST hu (by omega) (h.trans hmS1.symm))
                have hm_neM1 : m ≠ M + 1 :=
                  fun h => huS2 (mul_T_mod_inj hST hu (by omega) (h.trans hmS2.symm))
                rw [if_neg hu0, if_neg hm_ne0]
                have hf1 :
                    (rectTwoF1 S (u - 1)).val % 2 = 0 ∧ (rectTwoF1 S u).val % 2 = 0 ∧
                    (rectTwoF1 S (u - 1)).val < 4 ∧ (rectTwoF1 S u).val < 4 ∧
                    (rectTwoF1 S (u - 1)).val ≠ (rectTwoF1 S u).val := by
                  rcases (by omega : u < S ∨ S + 2 < u) with hlt | hgt
                  · rw [rectTwoF1_lo (by omega) (by omega), rectTwoF1_lo (by omega) hlt]; omega
                  · rw [rectTwoF1_hi (by omega), rectTwoF1_hi (by omega)]; omega
                have hfS :
                    (rectTwoFSOfM S T M (m - 1)).val % 2 = 1 ∧
                    (rectTwoFSOfM S T M m).val % 2 = 1 ∧
                    (rectTwoFSOfM S T M (m - 1)).val < 4 ∧
                    (rectTwoFSOfM S T M m).val < 4 ∧
                    (rectTwoFSOfM S T M (m - 1)).val ≠ (rectTwoFSOfM S T M m).val := by
                  rw [rectTwoFSOfM_other (by omega) (by omega) (by omega),
                    rectTwoFSOfM_other (by omega) (by omega) (by omega)]
                  rcases (by omega : m < M ∨ M + 1 < m) with hlt | hgt
                  · rw [rectTwoBaseClass_lo (by omega) (by omega),
                      rectTwoBaseClass_lo (by omega) hlt]
                    omega
                  · rw [rectTwoBaseClass_hi (by omega), rectTwoBaseClass_hi (by omega)]
                    omega
                exact validFourTuple_bulk hf1.1 hf1.2.1 hfS.1 hfS.2.1
                  hf1.2.2.1 hf1.2.2.2.1 hfS.2.2.1 hfS.2.2.2.1 hf1.2.2.2.2 hfS.2.2.2.2
  rcases exists_isKEcdColoring_three_circulantOneS (by omega) h2S f₁ fS hvalid with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, ?_⟩
  let suppSet : Finset (ZMod n) :=
    {((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n), ((2 : ℕ) : ZMod n),
     (S : ZMod n), ((S + 1 : ℕ) : ZMod n), ((S + 2 : ℕ) : ZMod n)}
  have hsub : classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ⊆ suppSet := by
    intro v hv
    rw [hsupp v] at hv
    simp only [suppSet, Finset.mem_insert, Finset.mem_singleton]
    have hvlt : v.val < n := v.val_lt
    have hf1_ge4 : ∀ x : ℕ, (rectTwoF1 S x).val ≥ 4 →
        x = 0 ∨ x = 1 ∨ x = S ∨ x = S + 1 := by
      intro x hx; unfold rectTwoF1 at hx; split_ifs at hx <;> dsimp only at hx <;> omega
    have hfS_ge4 : ∀ x : ℕ, x < n → (rectTwoFSOfM S T M ((T * x) % n)).val ≥ 4 →
        x = 0 ∨ x = 2 := by
      intro x hx hge
      have hm_eq : (T * x) % n = 0 ∨ (T * x) % n = M := by
        have hb1 := rectTwoBaseClass_lt_two S M (T - 1)
        have hb2 := rectTwoBaseClass_lt_two S M ((T * x) % n)
        unfold rectTwoFSOfM at hge; split_ifs at hge <;> dsimp only at hge <;> omega
      rcases hm_eq with h0 | hM
      · left; exact mul_T_mod_inj hST hx (by omega) (h0.trans hm0.symm)
      · right; exact mul_T_mod_inj hST hx (by omega) (hM.trans hm2.symm)
    dsimp only [f₁, fS] at hv
    rcases hv with h1 | h2 | h3 | h4
    · have hp := hf1_ge4 _ h1
      rw [sub_one_mod hvlt] at hp
      split_ifs at hp with hz
      · omega
      · rcases hp with hp | hp | hp | hp
        · right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hf1_ge4 _ h2 with h | h | h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; right; right; left; exact zmod_eq_natCast_of_val_eq h
    · have hp := hfS_ge4 _ (Nat.mod_lt _ (NeZero.pos n)) h3
      rw [sub_S_mod (by omega) hvlt] at hp
      split_ifs at hp with hlt
      · omega
      · rcases hp with hp | hp
        · right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hfS_ge4 _ hvlt h4 with h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; right; left; exact zmod_eq_natCast_of_val_eq h
  calc (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card
      ≤ suppSet.card := Finset.card_le_card hsub
    _ ≤ 6 := by
        dsimp only [suppSet]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp

/-! ### Construction 3: `twoQuadsColoring` (two 4-cycles, third-class support ≤ 8) -/

private def twoQuadsF1 (S v : ℕ) : Fin 6 :=
  if v = 0 ∨ v = S - 2 ∨ v = S ∨ v = 2 * S - 2 then ⟨4, by omega⟩
  else if v < S - 2 then ⟨2 * ((v - 1) % 2), by omega⟩
  else if v = S - 1 then ⟨0, by omega⟩
  else if v < 2 * S - 2 then ⟨2 * ((v - (S + 1)) % 2), by omega⟩
  else ⟨2 * ((v - (2 * S - 1)) % 2), by omega⟩

private def twoQuadsFSOfM (n u m : ℕ) : Fin 6 :=
  if m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1 then ⟨5, by omega⟩
  else if 3 * u < n then
    if m ≤ u then ⟨2 * ((m - 1) % 2) + 1, by omega⟩
    else if m ≤ 2 * u then ⟨2 * ((m - (u + 2)) % 2) + 1, by omega⟩
    else if m ≤ n - u - 1 then ⟨2 * ((m - (2 * u + 2) + 1) % 2) + 1, by omega⟩
    else ⟨2 * ((m - (n - u + 1)) % 2) + 1, by omega⟩
  else
    if m ≤ u then ⟨2 * ((m - 1) % 2) + 1, by omega⟩
    else if m ≤ n - u - 1 then ⟨2 * ((m - (u + 2)) % 2) + 1, by omega⟩
    else if m ≤ 2 * u then ⟨2 * ((m - (n - u + 1)) % 2) + 1, by omega⟩
    else ⟨2 * ((m - (2 * u + 2) + 1) % 2) + 1, by omega⟩

private lemma twoQuadsF1_even (S v : ℕ) : (twoQuadsF1 S v).val % 2 = 0 := by
  unfold twoQuadsF1; split_ifs <;> dsimp only <;> omega

private lemma twoQuadsFSOfM_odd (n u m : ℕ) : (twoQuadsFSOfM n u m).val % 2 = 1 := by
  unfold twoQuadsFSOfM; split_ifs <;> dsimp only <;> omega

private lemma twoQuadsF1_four {S v : ℕ} (h : v = 0 ∨ v = S - 2 ∨ v = S ∨ v = 2 * S - 2) :
    (twoQuadsF1 S v).val = 4 := by
  simp only [twoQuadsF1, if_pos h]

private lemma twoQuadsF1_seg1 {S v : ℕ} (hS : 5 ≤ S) (h1 : 1 ≤ v) (h2 : v < S - 2) :
    (twoQuadsF1 S v).val = 2 * ((v - 1) % 2) := by
  simp only [twoQuadsF1, if_neg (by omega : ¬ (v = 0 ∨ v = S - 2 ∨ v = S ∨ v = 2 * S - 2)),
    if_pos h2]

private lemma twoQuadsF1_Sm1 {S : ℕ} (hS : 5 ≤ S) :
    (twoQuadsF1 S (S - 1)).val = 0 := by
  unfold twoQuadsF1
  rw [if_neg (by omega : ¬ (S - 1 = 0 ∨ S - 1 = S - 2 ∨ S - 1 = S ∨ S - 1 = 2 * S - 2)),
    if_neg (by omega : ¬ (S - 1 < S - 2)), if_pos rfl]

private lemma twoQuadsF1_seg2 {S v : ℕ} (hS : 5 ≤ S) (h1 : S + 1 ≤ v) (h2 : v < 2 * S - 2) :
    (twoQuadsF1 S v).val = 2 * ((v - (S + 1)) % 2) := by
  simp only [twoQuadsF1, if_neg (by omega : ¬ (v = 0 ∨ v = S - 2 ∨ v = S ∨ v = 2 * S - 2)),
    if_neg (by omega : ¬ (v < S - 2)), if_neg (by omega : ¬ (v = S - 1)), if_pos h2]

private lemma twoQuadsF1_seg3 {S v : ℕ} (hS : 5 ≤ S) (h1 : 2 * S - 1 ≤ v) :
    (twoQuadsF1 S v).val = 2 * ((v - (2 * S - 1)) % 2) := by
  simp only [twoQuadsF1, if_neg (by omega : ¬ (v = 0 ∨ v = S - 2 ∨ v = S ∨ v = 2 * S - 2)),
    if_neg (by omega : ¬ (v < S - 2)), if_neg (by omega : ¬ (v = S - 1)),
    if_neg (by omega : ¬ (v < 2 * S - 2))]

private lemma twoQuadsFSOfM_five {n u m : ℕ}
    (h : m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1) :
    (twoQuadsFSOfM n u m).val = 5 := by
  simp only [twoQuadsFSOfM, if_pos h]

private lemma twoQuadsFSOfM_seg1 {n u m : ℕ}
    (h2u : 2 * u + 2 < n) (h1 : 1 ≤ m) (h2 : m ≤ u) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - 1) % 2) + 1 := by
  unfold twoQuadsFSOfM
  rw [if_neg (by omega)]
  split_ifs <;> rfl

private lemma twoQuadsFSOfM_lt_seg2 {n u m : ℕ}
    (h3u : 3 * u < n) (h1 : u + 2 ≤ m) (h2 : m ≤ 2 * u) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (u + 2)) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_pos h3u, if_neg (by omega : ¬ (m ≤ u)), if_pos h2]

private lemma twoQuadsFSOfM_lt_seg3 {n u m : ℕ}
    (hu : 5 ≤ u) (h3u : 3 * u < n) (h1 : 2 * u + 2 ≤ m) (h2 : m ≤ n - u - 1) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (2 * u + 2) + 1) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_pos h3u, if_neg (by omega : ¬ (m ≤ u)), if_neg (by omega : ¬ (m ≤ 2 * u)), if_pos h2]

private lemma twoQuadsFSOfM_lt_seg4 {n u m : ℕ}
    (hu : 5 ≤ u) (h3u : 3 * u < n) (h1 : n - u + 1 ≤ m) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (n - u + 1)) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_pos h3u, if_neg (by omega : ¬ (m ≤ u)), if_neg (by omega : ¬ (m ≤ 2 * u)),
    if_neg (by omega : ¬ (m ≤ n - u - 1))]

private lemma twoQuadsFSOfM_gt_seg2 {n u m : ℕ}
    (hu : 5 ≤ u) (h2u : 2 * u + 2 < n) (h3u : n < 3 * u)
    (h1 : u + 2 ≤ m) (h2 : m ≤ n - u - 1) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (u + 2)) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_neg (by omega : ¬ (3 * u < n)), if_neg (by omega : ¬ (m ≤ u)), if_pos h2]

private lemma twoQuadsFSOfM_gt_seg3 {n u m : ℕ}
    (hu : 5 ≤ u) (h2u : 2 * u + 2 < n) (h3u : n < 3 * u)
    (h1 : n - u + 1 ≤ m) (h2 : m ≤ 2 * u) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (n - u + 1)) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_neg (by omega : ¬ (3 * u < n)), if_neg (by omega : ¬ (m ≤ u)),
    if_neg (by omega : ¬ (m ≤ n - u - 1)), if_pos h2]

private lemma twoQuadsFSOfM_gt_seg4 {n u m : ℕ}
    (hu : 5 ≤ u) (h2u : 2 * u + 2 < n) (h3u : n < 3 * u)
    (h1 : 2 * u + 2 ≤ m) :
    (twoQuadsFSOfM n u m).val = 2 * ((m - (2 * u + 2) + 1) % 2) + 1 := by
  simp only [twoQuadsFSOfM, if_neg (by omega : ¬ (m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1)),
    if_neg (by omega : ¬ (3 * u < n)), if_neg (by omega : ¬ (m ≤ u)),
    if_neg (by omega : ¬ (m ≤ n - u - 1)), if_neg (by omega : ¬ (m ≤ 2 * u))]

private lemma twoQuadsFSOfM_ge_four {n u m : ℕ} (h : (twoQuadsFSOfM n u m).val ≥ 4) :
    m = 0 ∨ m = n - u ∨ m = 2 * u + 1 ∨ m = u + 1 := by
  by_contra hne
  unfold twoQuadsFSOfM at h
  rw [if_neg hne] at h
  split_ifs at h <;> dsimp only at h <;> omega

private lemma twoQuads_u_bounds {n S T : ℕ}
    (hodd : Odd n) (hS : 5 ≤ S) (h2S : 2 * S < n) (hSodd : Odd S)
    (hT0 : 0 < T) (hTn : T < n) (hST : (S * T) % n = 1)
    (hTeven : Even T) (h2T : n < 2 * T) :
    5 ≤ n - T ∧ 2 * (n - T) + 2 < n ∧ Odd (n - T) ∧
    3 * (n - T) ≠ n ∧ 3 * (n - T) ≠ n - 1 ∧ 3 * (n - T) ≠ n - 2 ∧ 3 * (n - T) ≠ n + 1 := by
  rcases hodd with ⟨kn, hkn⟩
  rcases hSodd with ⟨kS, hkS⟩
  rcases hTeven with ⟨kT, hkT⟩
  set u := n - T with hu_def
  have hu_pos : 0 < u := by omega
  have h2u_lt : 2 * u < n := by omega
  have hu_odd : Odd u := ⟨kn - kT, by omega⟩
  have ⟨_, hTle⟩ := inv_bounds_of_two_le (by omega) h2S hT0 hTn hST
  have hu_ne1 : u ≠ 1 := by omega
  have hu_ne3 : u ≠ 3 := by
    intro h
    have hT_eq : T + 3 = n := by omega
    have hsum : (S * T + 3 * S) % n = 0 := by
      have : S * T + 3 * S = S * n := by
        calc S * T + 3 * S = S * (T + 3) := by ring
          _ = S * n := by rw [hT_eq]
      rw [this, Nat.mul_mod_left]
    have hsum' : (S * T + 3 * S) % n = (1 + 3 * S) % n := by
      rw [Nat.add_mod, hST, Nat.add_mod_mod]
    rw [hsum'] at hsum
    have hlt2n : 1 + 3 * S < 2 * n := by omega
    by_cases hlt : 1 + 3 * S < n
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · rw [show 1 + 3 * S = (1 + 3 * S - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hsum
      omega
  have hu5 : 5 ≤ u := by
    rcases hu_odd with ⟨ku, hku⟩
    omega
  have h2u_ne_n1 : 2 * u ≠ n - 1 := by
    intro h
    have h2T_eq : 2 * T = n + 1 := by omega
    have h1 : (S * (2 * T)) % n = S := by
      calc (S * (2 * T)) % n
          = (S * (n + 1)) % n := by rw [h2T_eq]
        _ = (S + S * n) % n := by ring_nf
        _ = S % n := Nat.add_mul_mod_self_right _ _ _
        _ = S := Nat.mod_eq_of_lt (by omega)
    have h2 : (S * (2 * T)) % n = 2 := by
      calc (S * (2 * T)) % n
          = (2 * (S * T)) % n := by ring_nf
        _ = (2 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
        _ = 2 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have h2u2 : 2 * u + 2 < n := by omega
  have h3u_ne_n : 3 * u ≠ n := by
    intro h
    have h3T : 3 * T = 2 * n := by omega
    have h1 : (3 * (S * T)) % n = 0 := by
      calc (3 * (S * T)) % n
          = (S * (3 * T)) % n := by ring_nf
        _ = (S * (2 * n)) % n := by rw [h3T]
        _ = (2 * S * n) % n := by ring_nf
        _ = 0 := Nat.mul_mod_left _ _
    have h2 : (3 * (S * T)) % n = 3 := by
      calc (3 * (S * T)) % n
          = (3 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
        _ = 3 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have h3u_ne_n2 : 3 * u ≠ n - 2 := by
    intro h
    have h3T : 3 * T = 2 * n + 2 := by omega
    have h1 : (3 * (S * T)) % n = 2 * S := by
      calc (3 * (S * T)) % n
          = (S * (3 * T)) % n := by ring_nf
        _ = (S * (2 * n + 2)) % n := by rw [h3T]
        _ = (2 * S + 2 * S * n) % n := by ring_nf
        _ = (2 * S) % n := Nat.add_mul_mod_self_right _ _ _
        _ = 2 * S := Nat.mod_eq_of_lt h2S
    have h2 : (3 * (S * T)) % n = 3 := by
      calc (3 * (S * T)) % n
          = (3 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
        _ = 3 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hu5, h2u2, hu_odd, h3u_ne_n, ?_, h3u_ne_n2, ?_⟩ <;>
    (rcases hu_odd with ⟨ku, hku⟩; omega)

private lemma twoQuads_mod_vals {n S T u : ℕ}
    (hS : 5 ≤ S) (h2S : 2 * S < n) (hTn : T < n)
    (hST : (S * T) % n = 1) (hu_def : u = n - T) (hu5 : 5 ≤ u) (h2u2 : 2 * u + 2 < n) :
    (T * 1) % n = n - u ∧
    (T * S) % n = 1 ∧
    (T * (S - 1)) % n = u + 1 ∧
    (T * (S - 2)) % n = 2 * u + 1 ∧
    (T * (S + 1)) % n = n - u + 1 ∧
    (T * (2 * S - 2)) % n = 2 * u + 2 ∧
    (T * (2 * S - 1)) % n = u + 2 := by
  have hTu : T + u = n := by omega
  have h2ST : (2 * (S * T)) % n = 2 := by
    calc (2 * (S * T)) % n
        = (2 % n * ((S * T) % n)) % n := Nat.mul_mod _ _ _
      _ = 2 := by rw [hST, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_one, Nat.mod_eq_of_lt hTn]; omega
  · rw [mul_comm, hST]
  · have heq : T * (S - 1) + n = S * T + u := by
      have h1 : T * (S - 1) + T = S * T := by
        calc T * (S - 1) + T = T * (S - 1 + 1) := by ring
          _ = T * S := by rw [Nat.sub_add_cancel (by omega)]
          _ = S * T := mul_comm T S
      omega
    calc (T * (S - 1)) % n
        = (T * (S - 1) + n) % n := (Nat.add_mod_right _ _).symm
      _ = (S * T + u) % n := by rw [heq]
      _ = ((S * T) % n + u % n) % n := Nat.add_mod _ _ _
      _ = (1 + u) % n := by rw [hST, Nat.mod_eq_of_lt (show u < n by omega)]
      _ = u + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  · have heq : T * (S - 2) + 2 * n = S * T + 2 * u := by
      have h1 : T * (S - 2) + 2 * T = S * T := by
        calc T * (S - 2) + 2 * T = T * (S - 2 + 2) := by ring
          _ = T * S := by rw [Nat.sub_add_cancel (by omega)]
          _ = S * T := mul_comm T S
      omega
    calc (T * (S - 2)) % n
        = (T * (S - 2) + 2 * n) % n := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = (S * T + 2 * u) % n := by rw [heq]
      _ = ((S * T) % n + (2 * u) % n) % n := Nat.add_mod _ _ _
      _ = (1 + 2 * u) % n := by rw [hST, Nat.mod_eq_of_lt (show 2 * u < n by omega)]
      _ = 2 * u + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  · calc (T * (S + 1)) % n
        = (S * T + T) % n := by rw [mul_add, mul_one, mul_comm T S]
      _ = ((S * T) % n + T % n) % n := Nat.add_mod _ _ _
      _ = (1 + T) % n := by rw [hST, Nat.mod_eq_of_lt hTn]
      _ = n - u + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have heq : T * (2 * S - 2) + 2 * n = 2 * (S * T) + 2 * u := by
      have h1 : T * (2 * S - 2) + 2 * T = 2 * (S * T) := by
        calc T * (2 * S - 2) + 2 * T = T * (2 * S - 2 + 2) := by ring
          _ = T * (2 * S) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * (S * T) := by ring
      omega
    calc (T * (2 * S - 2)) % n
        = (T * (2 * S - 2) + 2 * n) % n := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = (2 * (S * T) + 2 * u) % n := by rw [heq]
      _ = ((2 * (S * T)) % n + (2 * u) % n) % n := Nat.add_mod _ _ _
      _ = (2 + 2 * u) % n := by rw [h2ST, Nat.mod_eq_of_lt (show 2 * u < n by omega)]
      _ = 2 * u + 2 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  · have heq : T * (2 * S - 1) + n = 2 * (S * T) + u := by
      have h1 : T * (2 * S - 1) + T = 2 * (S * T) := by
        calc T * (2 * S - 1) + T = T * (2 * S - 1 + 1) := by ring
          _ = T * (2 * S) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * (S * T) := by ring
      omega
    calc (T * (2 * S - 1)) % n
        = (T * (2 * S - 1) + n) % n := (Nat.add_mod_right _ _).symm
      _ = (2 * (S * T) + u) % n := by rw [heq]
      _ = ((2 * (S * T)) % n + u % n) % n := Nat.add_mod _ _ _
      _ = (2 + u) % n := by rw [h2ST, Nat.mod_eq_of_lt (show u < n by omega)]
      _ = u + 2 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]

private lemma twoQuads_f1_bulk {S v : ℕ} (hS : 5 ≤ S)
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hvSm2 : v ≠ S - 2) (hvSm1 : v ≠ S - 1)
    (hvS : v ≠ S) (hvSp1 : v ≠ S + 1) (hv2Sm2 : v ≠ 2 * S - 2) (hv2Sm1 : v ≠ 2 * S - 1) :
    (twoQuadsF1 S (v - 1)).val < 4 ∧ (twoQuadsF1 S v).val < 4 ∧
    (twoQuadsF1 S (v - 1)).val ≠ (twoQuadsF1 S v).val := by
  by_cases h1 : v < S - 2
  · rw [twoQuadsF1_seg1 hS (by omega) (by omega), twoQuadsF1_seg1 hS (by omega) h1]; omega
  · by_cases h2 : v < 2 * S - 2
    · rw [twoQuadsF1_seg2 hS (by omega) (by omega), twoQuadsF1_seg2 hS (by omega) h2]; omega
    · rw [twoQuadsF1_seg3 hS (by omega), twoQuadsF1_seg3 hS (by omega)]; omega

private lemma twoQuads_fS_bulk {n u m : ℕ}
    (hu5 : 5 ≤ u) (h2u2 : 2 * u + 2 < n)
    (h3u_ne_n : 3 * u ≠ n) (h3u_ne_n1 : 3 * u ≠ n - 1)
    (h3u_ne_n2 : 3 * u ≠ n - 2) (h3u_ne_np1 : 3 * u ≠ n + 1)
    (hm0 : m ≠ 0) (hm_nu : m ≠ n - u) (hm_2u1 : m ≠ 2 * u + 1) (hm_u1 : m ≠ u + 1)
    (hm1 : m ≠ 1) (hm_nu1 : m ≠ n - u + 1) (hm_2u2 : m ≠ 2 * u + 2) (hm_u2 : m ≠ u + 2) :
    (twoQuadsFSOfM n u (m - 1)).val < 4 ∧ (twoQuadsFSOfM n u m).val < 4 ∧
    (twoQuadsFSOfM n u (m - 1)).val ≠ (twoQuadsFSOfM n u m).val := by
  by_cases h3u : 3 * u < n
  · by_cases h1 : m ≤ u
    · rw [twoQuadsFSOfM_seg1 h2u2 (by omega) (by omega),
        twoQuadsFSOfM_seg1 h2u2 (by omega) h1]
      omega
    · by_cases h2 : m ≤ 2 * u
      · rw [twoQuadsFSOfM_lt_seg2 h3u (by omega) (by omega),
          twoQuadsFSOfM_lt_seg2 h3u (by omega) h2]
        omega
      · by_cases h3 : m ≤ n - u - 1
        · rw [twoQuadsFSOfM_lt_seg3 hu5 h3u (by omega) (by omega),
            twoQuadsFSOfM_lt_seg3 hu5 h3u (by omega) h3]
          omega
        · rw [twoQuadsFSOfM_lt_seg4 hu5 h3u (by omega),
            twoQuadsFSOfM_lt_seg4 hu5 h3u (by omega)]
          omega
  · have h3u' : n < 3 * u := by omega
    by_cases h1 : m ≤ u
    · rw [twoQuadsFSOfM_seg1 h2u2 (by omega) (by omega),
        twoQuadsFSOfM_seg1 h2u2 (by omega) h1]
      omega
    · by_cases h2 : m ≤ n - u - 1
      · rw [twoQuadsFSOfM_gt_seg2 hu5 h2u2 h3u' (by omega) (by omega),
          twoQuadsFSOfM_gt_seg2 hu5 h2u2 h3u' (by omega) h2]
        omega
      · by_cases h3 : m ≤ 2 * u
        · rw [twoQuadsFSOfM_gt_seg3 hu5 h2u2 h3u' (by omega) (by omega),
            twoQuadsFSOfM_gt_seg3 hu5 h2u2 h3u' (by omega) h3]
          omega
        · rw [twoQuadsFSOfM_gt_seg4 hu5 h2u2 h3u' (by omega),
            twoQuadsFSOfM_gt_seg4 hu5 h2u2 h3u' (by omega)]
          omega

/-- Explicit two-4-cycle 3-ecd colouring of `C_n(1, S)` with third-class support at most `8`,
covering the remaining case `5 ≤ S < n / 2` odd, `n / 2 < T < n` even. -/
theorem twoQuadsColoring {n S T : ℕ} [NeZero n]
    (hodd : Odd n) (hS : 5 ≤ S) (h2S : 2 * S < n) (hSodd : Odd S)
    (hT0 : 0 < T) (hTn : T < n) (hST : (S * T) % n = 1)
    (hTeven : Even T) (h2T : n < 2 * T) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 8 := by
  have ⟨hu5, h2u2, hu_odd, h3u_ne_n, h3u_ne_n1, h3u_ne_n2, h3u_ne_np1⟩ :=
    twoQuads_u_bounds hodd hS h2S hSodd hT0 hTn hST hTeven h2T
  rcases hodd with ⟨kn, hkn⟩
  rcases hSodd with ⟨kS, hkS⟩
  rcases hTeven with ⟨kT, hkT⟩
  set u := n - T with hu_def
  rcases hu_odd with ⟨ku, hku⟩
  let f₁ : Fin n → Fin 6 := fun v => twoQuadsF1 S v.val
  let fS : Fin n → Fin 6 := fun v => twoQuadsFSOfM n u ((T * v.val) % n)
  have hm0 : (T * 0) % n = 0 := by simp
  have ⟨hm1, hmS, hmSm1, hmSm2, hmSp1, hm2Sm2, hm2Sm1⟩ :=
    twoQuads_mod_vals hS h2S hTn hST hu_def hu5 h2u2
  have hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v) := by
    rintro ⟨v, hv⟩
    dsimp only [f₁, fS]
    rw [sub_one_mod hv, mul_T_mod_sub_S (by omega : S < n) hST]
    set m := (T * v) % n with hm_def
    have hm_lt : m < n := Nat.mod_lt _ (NeZero.pos n)
    by_cases hv0 : v = 0
    · subst hv0
      have hm_eq : m = 0 := hm_def.trans hm0
      rw [if_pos rfl, hm_eq, if_pos rfl]
      have h1 : (twoQuadsF1 S (n - 1)).val = 2 := by
        rw [twoQuadsF1_seg3 hS (by omega)]; omega
      have h2 : (twoQuadsF1 S 0).val = 4 := twoQuadsF1_four (Or.inl rfl)
      have h3 : (twoQuadsFSOfM n u (n - 1)).val = 3 := by
        rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
        · rw [twoQuadsFSOfM_lt_seg4 hu5 h3u (by omega)]; omega
        · rw [twoQuadsFSOfM_gt_seg4 hu5 h2u2 h3u (by omega)]; omega
      have h4 : (twoQuadsFSOfM n u 0).val = 5 := twoQuadsFSOfM_five (Or.inl rfl)
      exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
        (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inl (by omega))
    · by_cases hv1 : v = 1
      · subst hv1
        have hm_eq : m = n - u := hm_def.trans hm1
        rw [if_neg hv0, hm_eq, if_neg (by omega : n - u ≠ 0)]
        have h1 : (twoQuadsF1 S (1 - 1)).val = 4 := twoQuadsF1_four (Or.inl rfl)
        have h2 : (twoQuadsF1 S 1).val = 0 := by
          rw [twoQuadsF1_seg1 hS (by omega) (by omega)]
        have h3 : (twoQuadsFSOfM n u (n - u - 1)).val = 1 := by
          rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
          · rw [twoQuadsFSOfM_lt_seg3 hu5 h3u (by omega) (by omega)]; omega
          · rw [twoQuadsFSOfM_gt_seg2 hu5 h2u2 h3u (by omega) (by omega)]; omega
        have h4 : (twoQuadsFSOfM n u (n - u)).val = 5 :=
          twoQuadsFSOfM_five (Or.inr (Or.inl rfl))
        exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
          (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inr (by omega))
      · by_cases hvSm2 : v = S - 2
        · subst hvSm2
          have hm_eq : m = 2 * u + 1 := hm_def.trans hmSm2
          rw [if_neg hv0, hm_eq, if_neg (by omega : 2 * u + 1 ≠ 0)]
          have h1 : (twoQuadsF1 S (S - 2 - 1)).val = 2 := by
            rw [twoQuadsF1_seg1 hS (by omega) (by omega)]; omega
          have h2 : (twoQuadsF1 S (S - 2)).val = 4 :=
            twoQuadsF1_four (Or.inr (Or.inl rfl))
          have h3 : (twoQuadsFSOfM n u (2 * u + 1 - 1)).val = 3 := by
            rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
            · rw [twoQuadsFSOfM_lt_seg2 h3u (by omega) (by omega)]; omega
            · rw [twoQuadsFSOfM_gt_seg3 hu5 h2u2 h3u (by omega) (by omega)]; omega
          have h4 : (twoQuadsFSOfM n u (2 * u + 1)).val = 5 :=
            twoQuadsFSOfM_five (Or.inr (Or.inr (Or.inl rfl)))
          exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
            (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inl (by omega))
        · by_cases hvSm1 : v = S - 1
          · subst hvSm1
            have hm_eq : m = u + 1 := hm_def.trans hmSm1
            rw [if_neg hv0, hm_eq, if_neg (by omega : u + 1 ≠ 0)]
            have h1 : (twoQuadsF1 S (S - 1 - 1)).val = 4 :=
              twoQuadsF1_four (Or.inr (Or.inl (by omega)))
            have h2 : (twoQuadsF1 S (S - 1)).val = 0 := twoQuadsF1_Sm1 hS
            have h3 : (twoQuadsFSOfM n u (u + 1 - 1)).val = 1 := by
              rw [twoQuadsFSOfM_seg1 h2u2 (by omega) (by omega)]; omega
            have h4 : (twoQuadsFSOfM n u (u + 1)).val = 5 :=
              twoQuadsFSOfM_five (Or.inr (Or.inr (Or.inr rfl)))
            exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
              (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inr (by omega))
          · by_cases hvS : v = S
            · subst v
              have hm_eq : m = 1 := hm_def.trans hmS
              rw [if_neg hv0, hm_eq, if_neg (by omega : (1 : ℕ) ≠ 0)]
              have h1 : (twoQuadsF1 S (S - 1)).val = 0 := twoQuadsF1_Sm1 hS
              have h2 : (twoQuadsF1 S S).val = 4 :=
                twoQuadsF1_four (Or.inr (Or.inr (Or.inl rfl)))
              have h3 : (twoQuadsFSOfM n u (1 - 1)).val = 5 :=
                twoQuadsFSOfM_five (Or.inl rfl)
              have h4 : (twoQuadsFSOfM n u 1).val = 1 := by
                rw [twoQuadsFSOfM_seg1 h2u2 (by omega) (by omega)]
              exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
                (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inr (by omega))
            · by_cases hvSp1 : v = S + 1
              · subst hvSp1
                have hm_eq : m = n - u + 1 := hm_def.trans hmSp1
                rw [if_neg hv0, hm_eq, if_neg (by omega : n - u + 1 ≠ 0)]
                have h1 : (twoQuadsF1 S (S + 1 - 1)).val = 4 :=
                  twoQuadsF1_four (Or.inr (Or.inr (Or.inl (by omega))))
                have h2 : (twoQuadsF1 S (S + 1)).val = 0 := by
                  rw [twoQuadsF1_seg2 hS (by omega) (by omega)]; omega
                have h3 : (twoQuadsFSOfM n u (n - u + 1 - 1)).val = 5 :=
                  twoQuadsFSOfM_five (Or.inr (Or.inl (by omega)))
                have h4 : (twoQuadsFSOfM n u (n - u + 1)).val = 1 := by
                  rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
                  · rw [twoQuadsFSOfM_lt_seg4 hu5 h3u (by omega)]; omega
                  · rw [twoQuadsFSOfM_gt_seg3 hu5 h2u2 h3u (by omega) (by omega)]; omega
                exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
                  (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inl (by omega))
              · by_cases hv2Sm2 : v = 2 * S - 2
                · subst hv2Sm2
                  have hm_eq : m = 2 * u + 2 := hm_def.trans hm2Sm2
                  rw [if_neg hv0, hm_eq, if_neg (by omega : 2 * u + 2 ≠ 0)]
                  have h1 : (twoQuadsF1 S (2 * S - 2 - 1)).val = 2 := by
                    rw [twoQuadsF1_seg2 hS (by omega) (by omega)]; omega
                  have h2 : (twoQuadsF1 S (2 * S - 2)).val = 4 :=
                    twoQuadsF1_four (Or.inr (Or.inr (Or.inr rfl)))
                  have h3 : (twoQuadsFSOfM n u (2 * u + 2 - 1)).val = 5 :=
                    twoQuadsFSOfM_five (Or.inr (Or.inr (Or.inl (by omega))))
                  have h4 : (twoQuadsFSOfM n u (2 * u + 2)).val = 3 := by
                    rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
                    · rw [twoQuadsFSOfM_lt_seg3 hu5 h3u (by omega) (by omega)]; omega
                    · rw [twoQuadsFSOfM_gt_seg4 hu5 h2u2 h3u (by omega)]; omega
                  exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
                    (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega) (Or.inr (by omega))
                · by_cases hv2Sm1 : v = 2 * S - 1
                  · subst hv2Sm1
                    have hm_eq : m = u + 2 := hm_def.trans hm2Sm1
                    rw [if_neg hv0, hm_eq, if_neg (by omega : u + 2 ≠ 0)]
                    have h1 : (twoQuadsF1 S (2 * S - 1 - 1)).val = 4 :=
                      twoQuadsF1_four (Or.inr (Or.inr (Or.inr (by omega))))
                    have h2 : (twoQuadsF1 S (2 * S - 1)).val = 0 := by
                      rw [twoQuadsF1_seg3 hS (by omega)]; omega
                    have h3 : (twoQuadsFSOfM n u (u + 2 - 1)).val = 5 :=
                      twoQuadsFSOfM_five (Or.inr (Or.inr (Or.inr (by omega))))
                    have h4 : (twoQuadsFSOfM n u (u + 2)).val = 1 := by
                      rcases (by omega : 3 * u < n ∨ n < 3 * u) with h3u | h3u
                      · rw [twoQuadsFSOfM_lt_seg2 h3u (by omega) (by omega)]; omega
                      · rw [twoQuadsFSOfM_gt_seg2 hu5 h2u2 h3u (by omega) (by omega)]; omega
                    exact validFourTuple_even_odd_pair (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
                      (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _) (by omega)
                      (Or.inl (by omega))
                  · -- Bulk vertex: `v` avoids all 8 special vertices, `m` avoids all 8 boundaries
                    have hm_ne0 : m ≠ 0 :=
                      fun h => hv0 (mul_T_mod_inj hST hv (by omega) (h.trans hm0.symm))
                    have hm_ne_nu : m ≠ n - u :=
                      fun h => hv1 (mul_T_mod_inj hST hv (by omega) (h.trans hm1.symm))
                    have hm_ne_2u1 : m ≠ 2 * u + 1 :=
                      fun h => hvSm2 (mul_T_mod_inj hST hv (by omega) (h.trans hmSm2.symm))
                    have hm_ne_u1 : m ≠ u + 1 :=
                      fun h => hvSm1 (mul_T_mod_inj hST hv (by omega) (h.trans hmSm1.symm))
                    have hm_ne1 : m ≠ 1 :=
                      fun h => hvS (mul_T_mod_inj hST hv (by omega) (h.trans hmS.symm))
                    have hm_ne_nu1 : m ≠ n - u + 1 :=
                      fun h => hvSp1 (mul_T_mod_inj hST hv (by omega) (h.trans hmSp1.symm))
                    have hm_ne_2u2 : m ≠ 2 * u + 2 :=
                      fun h => hv2Sm2 (mul_T_mod_inj hST hv (by omega) (h.trans hm2Sm2.symm))
                    have hm_ne_u2 : m ≠ u + 2 :=
                      fun h => hv2Sm1 (mul_T_mod_inj hST hv (by omega) (h.trans hm2Sm1.symm))
                    rw [if_neg hv0, if_neg hm_ne0]
                    have hf1 := twoQuads_f1_bulk hS hv0 hv1 hvSm2 hvSm1 hvS hvSp1 hv2Sm2 hv2Sm1
                    have hfS := twoQuads_fS_bulk hu5 h2u2 h3u_ne_n h3u_ne_n1 h3u_ne_n2 h3u_ne_np1
                      hm_ne0 hm_ne_nu hm_ne_2u1 hm_ne_u1 hm_ne1 hm_ne_nu1 hm_ne_2u2 hm_ne_u2
                    exact validFourTuple_bulk (twoQuadsF1_even _ _) (twoQuadsF1_even _ _)
                      (twoQuadsFSOfM_odd _ _ _) (twoQuadsFSOfM_odd _ _ _)
                      hf1.1 hf1.2.1 hfS.1 hfS.2.1 hf1.2.2 hfS.2.2
  rcases exists_isKEcdColoring_three_circulantOneS (by omega) h2S f₁ fS hvalid with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, ?_⟩
  let suppSet : Finset (ZMod n) :=
    {((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n), ((S - 2 : ℕ) : ZMod n), ((S - 1 : ℕ) : ZMod n),
     (S : ZMod n), ((S + 1 : ℕ) : ZMod n), ((2 * S - 2 : ℕ) : ZMod n), ((2 * S - 1 : ℕ) : ZMod n)}
  have hsub : classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ⊆ suppSet := by
    intro v hv
    rw [hsupp v] at hv
    simp only [suppSet, Finset.mem_insert, Finset.mem_singleton]
    have hvlt : v.val < n := v.val_lt
    have hf1_ge4 : ∀ x : ℕ, (twoQuadsF1 S x).val ≥ 4 →
        x = 0 ∨ x = S - 2 ∨ x = S ∨ x = 2 * S - 2 := by
      intro x hx
      by_contra hne
      unfold twoQuadsF1 at hx
      rw [if_neg hne] at hx
      split_ifs at hx <;> dsimp only at hx <;> omega
    have hfS_ge4 : ∀ x : ℕ, x < n → (twoQuadsFSOfM n u ((T * x) % n)).val ≥ 4 →
        x = 0 ∨ x = 1 ∨ x = S - 2 ∨ x = S - 1 := by
      intro x hx hge
      rcases twoQuadsFSOfM_ge_four hge with h0 | h1 | h2 | h3
      · left; exact mul_T_mod_inj hST hx (by omega) (h0.trans hm0.symm)
      · right; left; exact mul_T_mod_inj hST hx (by omega) (h1.trans hm1.symm)
      · right; right; left; exact mul_T_mod_inj hST hx (by omega) (h2.trans hmSm2.symm)
      · right; right; right; exact mul_T_mod_inj hST hx (by omega) (h3.trans hmSm1.symm)
    dsimp only [f₁, fS] at hv
    rcases hv with h1 | h2 | h3 | h4
    · have hp := hf1_ge4 _ h1
      rw [sub_one_mod hvlt] at hp
      split_ifs at hp with hz
      · omega
      · rcases hp with hp | hp | hp | hp
        · right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; right; right
          exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hf1_ge4 _ h2 with h | h | h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; right; right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; right; right; right; right; left; exact zmod_eq_natCast_of_val_eq h
    · have hp := hfS_ge4 _ (Nat.mod_lt _ (NeZero.pos n)) h3
      rw [sub_S_mod (by omega) hvlt] at hp
      split_ifs at hp with hlt
      · omega
      · rcases hp with hp | hp | hp | hp
        · right; right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; left; exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; right; left
          exact zmod_eq_natCast_of_val_eq (by omega)
        · right; right; right; right; right; right; right
          exact zmod_eq_natCast_of_val_eq (by omega)
    · rcases hfS_ge4 _ hvlt h4 with h | h | h | h
      · left; exact zmod_eq_natCast_of_val_eq h
      · right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; left; exact zmod_eq_natCast_of_val_eq h
      · right; right; right; left; exact zmod_eq_natCast_of_val_eq h
  calc (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card
      ≤ suppSet.card := Finset.card_le_card hsub
    _ ≤ 8 := by
        dsimp only [suppSet]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp

/-! ### Branch dispatch and main theorems for invertible 4-regular circulants -/

/-- Every normalized invertible 4-regular circulant `C_n(1, S)` of odd order `n ≥ 7` with
`2 ≤ S < n / 2` and `Nat.Coprime S n` admits a 3-ecd colouring whose third colour class has
vertex support of cardinality at most `8`. -/
theorem circulantFour_one_S_hasThreeEcd_support_le_eight {n S : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (hS : 2 ≤ S) (h2S : 2 * S < n) (hcop : Nat.Coprime S n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 8 := by
  let uS : (ZMod n)ˣ := ZMod.unitOfCoprime S hcop
  let T : ℕ := (((uS⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hTn : T < n := ZMod.val_lt _
  have hST_zmod : (S : ZMod n) * (T : ZMod n) = 1 := by
    have hS_cast : (S : ZMod n) = (uS : ZMod n) := (ZMod.coe_unitOfCoprime S hcop).symm
    have hT_cast : (T : ZMod n) = ((uS⁻¹ : (ZMod n)ˣ) : ZMod n) := ZMod.natCast_zmod_val _
    rw [hS_cast, hT_cast, Units.mul_inv]
  have hST : (S * T) % n = 1 := by
    have hval := congrArg ZMod.val hST_zmod
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    exact hval
  have hT0 : 0 < T := by
    by_contra h
    have hTz : T = 0 := by omega
    rw [hTz, mul_zero, Nat.zero_mod] at hST
    omega
  have ⟨hT2, hTle⟩ := inv_bounds_of_two_le hS h2S hT0 hTn hST
  by_cases hpar : S % 2 = T % 2
  · rcases rectOneColoring hodd hn hS h2S hT0 hTn hST hpar with ⟨F, hcol, hcard⟩
    exact ⟨F, hcol, le_trans hcard (by omega)⟩
  · rcases (by omega : (S % 2 = 0 ∧ T % 2 = 1) ∨ (S % 2 = 1 ∧ T % 2 = 0)) with
      ⟨hSev, hTod⟩ | ⟨hSod, hTev⟩
    · -- Case `S` even, `T` odd
      by_cases hS2 : S = 2
      · -- Subcase `S = 2`: map `C_n(1, (n - 1) / 2)` onto `C_n(1, 2)` via multiplication by `2`
        rcases hodd with ⟨kn, hkn⟩
        have h2T_eq : 2 * T = n + 1 := by
          rw [hS2] at hST
          by_cases hlt : 2 * T < n
          · rw [Nat.mod_eq_of_lt hlt] at hST; omega
          · rw [show 2 * T = (2 * T - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hST
            omega
        have hn9 : 9 ≤ n := by omega
        let S' : ℕ := (n - 1) / 2
        let T' : ℕ := n - 2
        have hS'3 : 3 ≤ S' := by omega
        have h2S' : 2 * S' < n := by omega
        have hT'0 : 0 < T' := by omega
        have hT'n : T' < n := by omega
        have hS'T' : (S' * T') % n = 1 := by
          let m := S' - 1
          have hS'm : S' = m + 1 := by omega
          have hnm : n = 2 * m + 3 := by omega
          have hT'm : T' = 2 * m + 1 := by omega
          have heq : S' * T' = 1 + m * n := by
            rw [hS'm, hT'm, hnm]
            ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hpar' : ((2 * T') % n) % 2 = (S' + 1) % 2 := by
          have hM' : (2 * T') % n = n - 4 := by
            rw [show 2 * T' = (n - 4) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hM']
          omega
        have hres' := rectTwoColoring ⟨kn, hkn⟩ hn hS'3 h2S' hT'0 hT'n hS'T' hpar'
        -- Build `C_n(1, S') ≃g C_n(1, S)` by rescaling with `uS` (which equals `2 : ZMod n`).
        have heq_graph :
            circulantFourZ n ((uS : ZMod n) * ((1 : ℕ) : ZMod n))
              ((uS : ZMod n) * (S' : ZMod n)) = circulantFour n 1 S := by
          have huS_eq : (uS : ZMod n) = (S : ZMod n) := ZMod.coe_unitOfCoprime S hcop
          have h1 : (uS : ZMod n) * ((1 : ℕ) : ZMod n) = (S : ZMod n) := by
            rw [huS_eq, Nat.cast_one, mul_one]
          have h2 : (uS : ZMod n) * (S' : ZMod n) = -((1 : ℕ) : ZMod n) := by
            rw [huS_eq, hS2, ← Nat.cast_mul, show 2 * S' = n - 1 by omega,
              Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub]
          rw [h1, h2, circulantFourZ_neg_right, circulantFourZ_symm]
          rfl
        let e : circulantFour n 1 S' ≃g circulantFour n 1 S :=
          (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (S' : ZMod n) uS).trans
            (isoOfEq heq_graph)
        rcases exists_threeEcd_support_le_of_iso e hres' with ⟨F, hcol, hcard⟩
        exact ⟨F, hcol, le_trans hcard (by omega)⟩
      · have hS4 : 4 ≤ S := by omega
        rcases hodd with ⟨kn, hkn⟩
        by_cases h2T : 2 * T < n
        · -- Subcase `4 ≤ S` even, `T` odd, `2 * T < n`: apply `rectTwoColoring` to `(T, S)`
          have hT3 : 3 ≤ T := by omega
          have hTS : (T * S) % n = 1 := by rw [mul_comm, hST]
          have hpar' : ((2 * S) % n) % 2 = (T + 1) % 2 := by
            rw [Nat.mod_eq_of_lt h2S]; omega
          have hres' := rectTwoColoring ⟨kn, hkn⟩ hn hT3 h2T (by omega) (by omega) hTS hpar'
          have heq_graph :
              circulantFourZ n ((uS : ZMod n) * ((1 : ℕ) : ZMod n))
                ((uS : ZMod n) * (T : ZMod n)) = circulantFour n 1 S := by
            have huS_eq : (uS : ZMod n) = (S : ZMod n) := ZMod.coe_unitOfCoprime S hcop
            have h1 : (uS : ZMod n) * ((1 : ℕ) : ZMod n) = (S : ZMod n) := by
              rw [huS_eq, Nat.cast_one, mul_one]
            have h2 : (uS : ZMod n) * (T : ZMod n) = ((1 : ℕ) : ZMod n) := by
              rw [huS_eq, hST_zmod, Nat.cast_one]
            rw [h1, h2, circulantFourZ_symm]
            rfl
          let e : circulantFour n 1 T ≃g circulantFour n 1 S :=
            (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (T : ZMod n) uS).trans
              (isoOfEq heq_graph)
          rcases exists_threeEcd_support_le_of_iso e hres' with ⟨F, hcol, hcard⟩
          exact ⟨F, hcol, le_trans hcard (by omega)⟩
        · -- Subcase `4 ≤ S` even, `T` odd, `n < 2 * T`: `rectTwoColoring` directly on `(S, T)`
          have hpar' : ((2 * T) % n) % 2 = (S + 1) % 2 := by
            have hM : (2 * T) % n = 2 * T - n := by
              calc (2 * T) % n
                  = ((2 * T - n) + n) % n := by congr 1; omega
                _ = (2 * T - n) % n := Nat.add_mod_right _ _
                _ = 2 * T - n := Nat.mod_eq_of_lt (by omega)
            rw [hM]; omega
          rcases rectTwoColoring ⟨kn, hkn⟩ hn (by omega) h2S hT0 hTn hST hpar' with
            ⟨F, hcol, hcard⟩
          exact ⟨F, hcol, le_trans hcard (by omega)⟩
    · -- Case `S` odd, `T` even
      rcases hodd with ⟨kn, hkn⟩
      by_cases h2T : 2 * T < n
      · -- Subcase `2 * T < n`: `rectTwoColoring` directly on `(S, T)`
        have hpar' : ((2 * T) % n) % 2 = (S + 1) % 2 := by
          rw [Nat.mod_eq_of_lt h2T]; omega
        rcases rectTwoColoring ⟨kn, hkn⟩ hn (by omega) h2S hT0 hTn hST hpar' with
          ⟨F, hcol, hcard⟩
        exact ⟨F, hcol, le_trans hcard (by omega)⟩
      · -- Subcase `n < 2 * T`: prove `5 ≤ S` and apply `twoQuadsColoring`
        have h2T_gt : n < 2 * T := by omega
        have hS_ne3 : S ≠ 3 := by
          intro hS3
          subst hS3
          set u := n - T with hu_def
          have hsum : (3 * u + 1) % n = 0 := by
            have h1 : (3 * u + 3 * T) % n = 0 := by
              rw [show 3 * u + 3 * T = 3 * n by omega, Nat.mul_mod_left]
            have h2 : (3 * u + 3 * T) % n = (3 * u + 1) % n := by
              rw [Nat.add_mod, hST, Nat.mod_add_mod]
            rw [← h2]; exact h1
          have hlt2n : 3 * u + 1 < 2 * n := by omega
          by_cases hlt : 3 * u + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
          · rw [show 3 * u + 1 = (3 * u + 1 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hsum
            omega
        have hS5 : 5 ≤ S := by omega
        have hSodd : Odd S := ⟨S / 2, by omega⟩
        have hTeven : Even T := ⟨T / 2, by omega⟩
        exact twoQuadsColoring ⟨kn, hkn⟩ hS5 h2S hSodd hT0 hTn hST hTeven h2T_gt

/-- Every connected simple 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` with both
generators invertible (`Nat.Coprime a n` and `Nat.Coprime b n`) admits a 3-ecd colouring
whose third colour class has vertex support of cardinality at most `8`. -/
theorem circulantFour_invertible_hasThreeEcd_support_le_eight {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hca : Nat.Coprime a n) (hcb : Nat.Coprime b n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 8 := by
  let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a hca
  let ub : (ZMod n)ˣ := ZMod.unitOfCoprime b hcb
  let uq : (ZMod n)ˣ := ua⁻¹ * ub
  let sRaw : ℕ := (uq : ZMod n).val
  have hsRaw_lt : sRaw < n := ZMod.val_lt _
  have hua_eq : (ua : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hca
  have hub_eq : (ub : ZMod n) = (b : ZMod n) := ZMod.coe_unitOfCoprime b hcb
  have huq_mul : (ua : ZMod n) * (uq : ZMod n) = (b : ZMod n) := by
    dsimp only [uq]
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, hub_eq]
  have hsRaw_cast : (sRaw : ZMod n) = (uq : ZMod n) := ZMod.natCast_zmod_val _
  have hsRaw_ne0 : sRaw ≠ 0 := by
    intro h
    have h0 : (uq : ZMod n) = 0 := by rw [← hsRaw_cast, h, Nat.cast_zero]
    have hb0 : (b : ZMod n) = 0 := by rw [← huq_mul, h0, mul_zero]
    have hval := congrArg ZMod.val hb0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hsRaw_ne1 : sRaw ≠ 1 := by
    intro h
    have h1 : (uq : ZMod n) = 1 := by rw [← hsRaw_cast, h, Nat.cast_one]
    have hab_z : (a : ZMod n) = (b : ZMod n) := by
      rw [← huq_mul, h1, mul_one, hua_eq]
    have hval := congrArg ZMod.val hab_z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hsRaw_ne_n1 : sRaw ≠ n - 1 := by
    intro h
    have hneg : (uq : ZMod n) = -1 := by
      rw [← hsRaw_cast, h, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub,
        Nat.cast_one]
    have hsum : ((a + b : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, ← huq_mul, hneg, mul_neg, mul_one, hua_eq, add_neg_cancel]
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  rcases hodd with ⟨kn, hkn⟩
  by_cases hlt : 2 * sRaw < n
  · have hcopS : Nat.Coprime sRaw n := by
      let t : ℕ := ((uq⁻¹ : (ZMod n)ˣ) : ZMod n).val
      have hmul : (sRaw : ZMod n) * (t : ZMod n) = 1 := by
        rw [hsRaw_cast, ZMod.natCast_zmod_val, Units.mul_inv]
      have hmod : (sRaw * t) % n = 1 := by
        have hval := congrArg ZMod.val hmul
        rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
        exact hval
      exact coprime_of_mul_mod_eq_one hmod
    have hres := circulantFour_one_S_hasThreeEcd_support_le_eight ⟨kn, hkn⟩ hn
      (by omega) hlt hcopS
    have heq : circulantFourZ n ((ua : ZMod n) * ((1 : ℕ) : ZMod n))
        ((ua : ZMod n) * (sRaw : ZMod n)) = circulantFour n a b := by
      rw [Nat.cast_one, mul_one, hua_eq, hsRaw_cast, ← hua_eq, huq_mul]
      rfl
    let e : circulantFour n 1 sRaw ≃g circulantFour n a b :=
      (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (sRaw : ZMod n) ua).trans (isoOfEq heq)
    exact exists_threeEcd_support_le_of_iso e hres
  · let S : ℕ := n - sRaw
    have hS_cast : (S : ZMod n) = -(uq : ZMod n) := by
      dsimp only [S]
      rw [Nat.cast_sub (le_of_lt hsRaw_lt), ZMod.natCast_self, zero_sub, hsRaw_cast]
    have hcopS : Nat.Coprime S n := by
      let t : ℕ := (-((uq⁻¹ : (ZMod n)ˣ) : ZMod n)).val
      have hmul : (S : ZMod n) * (t : ZMod n) = 1 := by
        rw [hS_cast, ZMod.natCast_zmod_val, neg_mul_neg, Units.mul_inv]
      have hmod : (S * t) % n = 1 := by
        have hval := congrArg ZMod.val hmul
        rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
        exact hval
      exact coprime_of_mul_mod_eq_one hmod
    have hres := circulantFour_one_S_hasThreeEcd_support_le_eight ⟨kn, hkn⟩ hn
      (by omega) (by omega) hcopS
    have heq : circulantFourZ n ((ua : ZMod n) * ((1 : ℕ) : ZMod n))
        ((ua : ZMod n) * (S : ZMod n)) = circulantFour n a b := by
      rw [Nat.cast_one, mul_one, hS_cast, mul_neg, huq_mul, hua_eq, circulantFourZ_neg_right]
      rfl
    let e : circulantFour n 1 S ≃g circulantFour n a b :=
      (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (S : ZMod n) ua).trans (isoOfEq heq)
    exact exists_threeEcd_support_le_of_iso e hres

/-- Every connected simple 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` with both
generators invertible admits a 3-ecd. -/
theorem circulantFour_invertible_hasThreeEcd {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hca : Nat.Coprime a n) (hcb : Nat.Coprime b n) :
    HasKEcd (circulantFour n a b) 3 := by
  rcases circulantFour_invertible_hasThreeEcd_support_le_eight hodd hn ha hab hb hca hcb with
    ⟨F, hcol, _⟩
  exact isKEcdColoring_imp_hasKEcd hcol

end TruthMines.CirculantEvenCycles
