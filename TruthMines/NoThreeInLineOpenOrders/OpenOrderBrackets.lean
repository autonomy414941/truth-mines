import TruthMines.NoThreeInLineOpenOrders.Defs
import TruthMines.NoThreeInLineOpenOrders.WitnessSeventyFour
import TruthMines.NoThreeInLineOpenOrders.WitnessSeventySix

set_option autoImplicit false
set_option maxRecDepth 8192

/-!
# Certified Open-Order Brackets for `n = 75` and `n = 77`

Proves soundness of the pure-`Nat` bottom-up tournament radial-sort verifier (`checkAnchorsFast`)
and combines the pre-certified `148`-point and `152`-point witnesses with `dudeney_upper_two_mul`
to establish the sharpest known unconditional brackets at the two smallest unresolved orders of
Dudeney's No-Three-In-Line problem:
- `148 ≤ D(75) ≤ 150` (`dudeney_bracket_seventy_five`)
- `152 ≤ D(77) ≤ 154` (`dudeney_bracket_seventy_seven`)
-/

namespace TruthMines.NoThreeInLineOpenOrders

theorem radialLt_of_radialLtNat {p u v : ℕ × ℕ}
    (hu : p.1 ≤ u.1) (hv : p.1 ≤ v.1) (h : radialLtNat p u v = true) :
    radialLt p u v = true := by
  simp only [radialLtNat] at h
  simp only [radialLt, decide_eq_true_eq]
  by_cases hpu : Nat.ble p.2 u.2 = true <;> by_cases hpv : Nat.ble p.2 v.2 = true
  · simp only [hpu, hpv, ↓reduceIte, Nat.ble_eq] at h
    have hpu' : p.2 ≤ u.2 := Nat.ble_eq.mp hpu
    have hpv' : p.2 ≤ v.2 := Nat.ble_eq.mp hpv
    zify [hu, hv, hpu', hpv'] at h
    linarith
  · simp only [hpu, hpv, Bool.false_eq_true, ↓reduceIte] at h
  · simp only [hpu, hpv, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
    have hpu' : u.2 < p.2 := Nat.not_le.mp (fun hle => by simp [Nat.ble_eq.mpr hle] at hpu)
    have hpv' : p.2 ≤ v.2 := Nat.ble_eq.mp hpv
    zify [hu, hv, Nat.le_of_lt hpu', hpv'] at h
    linarith
  · simp only [hpu, hpv, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
    have hpu' : u.2 < p.2 := Nat.not_le.mp (fun hle => by simp [Nat.ble_eq.mpr hle] at hpu)
    have hpv' : v.2 < p.2 := Nat.not_le.mp (fun hle => by simp [Nat.ble_eq.mpr hle] at hpv)
    zify [hu, hv, Nat.le_of_lt hpu', Nat.le_of_lt hpv'] at h
    linarith

theorem isRadialSorted_of_nat (p : ℕ × ℕ) :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, p.1 ≤ x.1) →
      isRadialSortedNat p l = true →
      isRadialSorted p l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, hle, h => by
      simp only [isRadialSortedNat, isRadialSorted, Bool.and_eq_true] at h ⊢
      exact ⟨radialLt_of_radialLtNat (hle u (by simp)) (hle v (by simp)) h.1,
        isRadialSorted_of_nat p (v :: rest) (fun x hx => hle x (List.mem_cons_of_mem _ hx)) h.2⟩

theorem mem_mergeRadialNat (p : ℕ × ℕ) {z : ℕ × ℕ} :
    ∀ (fuel : ℕ) (xs ys : List (ℕ × ℕ)),
      z ∈ mergeRadialNat p fuel xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, _, _ => List.mem_append
  | _ + 1, [], _ => by simp [mergeRadialNat]
  | _ + 1, _ :: _, [] => by simp [mergeRadialNat]
  | fuel + 1, x :: xs, y :: ys => by
      dsimp only [mergeRadialNat]
      cases radialLtNat p x y
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          mem_mergeRadialNat p fuel (x :: xs) ys]
        tauto
      · simp only [↓reduceIte, List.mem_cons, mem_mergeRadialNat p fuel xs (y :: ys)]
        tauto

theorem mem_concatRuns {z : ℕ × ℕ} :
    ∀ (runs : List (List (ℕ × ℕ))), z ∈ concatRuns runs ↔ ∃ r ∈ runs, z ∈ r
  | [] => by simp [concatRuns]
  | r :: rs => by
      simp only [concatRuns, List.mem_append, List.mem_cons, mem_concatRuns rs]
      constructor
      · rintro (hr | ⟨r', hr', hz⟩)
        · exact ⟨r, Or.inl rfl, hr⟩
        · exact ⟨r', Or.inr hr', hz⟩
      · rintro ⟨r', rfl | hr', hz⟩
        · exact Or.inl hz
        · exact Or.inr ⟨r', hr', hz⟩

theorem mem_mergePairsNat (p : ℕ × ℕ) {z : ℕ × ℕ} :
    ∀ (runs : List (List (ℕ × ℕ))),
      (∃ r ∈ mergePairsNat p runs, z ∈ r) ↔ (∃ r ∈ runs, z ∈ r)
  | [] => by simp [mergePairsNat]
  | [a] => by simp [mergePairsNat]
  | a :: b :: rest => by
      simp only [mergePairsNat, List.mem_cons]
      constructor
      · rintro ⟨r, rfl | hrest, hz⟩
        · rcases (mem_mergeRadialNat p 256 a b).mp hz with ha | hb
          · exact ⟨a, Or.inl rfl, ha⟩
          · exact ⟨b, Or.inr (Or.inl rfl), hb⟩
        · rcases (mem_mergePairsNat p rest).mp ⟨r, hrest, hz⟩ with ⟨r', hr', hz'⟩
          exact ⟨r', Or.inr (Or.inr hr'), hz'⟩
      · rintro ⟨r, rfl | rfl | hrest, hz⟩
        · exact ⟨mergeRadialNat p 256 r b, Or.inl rfl, (mem_mergeRadialNat p 256 r b).mpr (Or.inl hz)⟩
        · exact ⟨mergeRadialNat p 256 a r, Or.inl rfl, (mem_mergeRadialNat p 256 a r).mpr (Or.inr hz)⟩
        · rcases (mem_mergePairsNat p rest).mpr ⟨r, hrest, hz⟩ with ⟨r', hr', hz'⟩
          exact ⟨r', Or.inr hr', hz'⟩

theorem mem_mergeAllNat (p : ℕ × ℕ) {z : ℕ × ℕ} :
    ∀ (depth : ℕ) (runs : List (List (ℕ × ℕ))),
      z ∈ mergeAllNat p depth runs ↔ ∃ r ∈ runs, z ∈ r
  | _, [] => by simp [mergeAllNat]
  | _, [a] => by simp [mergeAllNat]
  | 0, a :: b :: rest => by
      change z ∈ concatRuns (a :: b :: rest) ↔ _
      exact mem_concatRuns (a :: b :: rest)
  | depth + 1, a :: b :: rest => by
      change z ∈ mergeAllNat p depth (mergePairsNat p (a :: b :: rest)) ↔ _
      rw [mem_mergeAllNat p depth (mergePairsNat p (a :: b :: rest)), mem_mergePairsNat]

theorem mem_sortRadialFast (p : ℕ × ℕ) {z : ℕ × ℕ} (xs : List (ℕ × ℕ)) :
    z ∈ sortRadialFast p xs ↔ z ∈ xs := by
  unfold sortRadialFast
  rw [mem_mergeAllNat]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
    rw [List.mem_singleton.mp hzx]
    exact hx
  · intro hz
    exact ⟨[z], ⟨z, hz, rfl⟩, List.mem_singleton_self z⟩

theorem not_collinear_of_checkAnchorsFast :
    ∀ (coords : List (ℕ × ℕ)),
      List.Pairwise (fun a b => lexLtCoord a b = true) coords →
      checkAnchorsFast coords = true →
      ∀ {a b c : ℕ × ℕ}, a ∈ coords → b ∈ coords → c ∈ coords →
        lexLtCoord a b = true → lexLtCoord b c = true →
        ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
        ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))
  | [], _, _, _, _, _, ha, _, _, _, _ => by simp at ha
  | p :: rest, hpw, hsuf, a, b, c, ha, hb, hc, hab, hbc => by
      rw [List.pairwise_cons] at hpw
      simp only [checkAnchorsFast, Bool.and_eq_true] at hsuf
      have hac : lexLtCoord a c = true := lexLtCoord_trans hab hbc
      rcases List.mem_cons.mp ha with rfl | ha_rest
      · have hb_rest : b ∈ rest := (List.mem_cons.mp hb).resolve_left
          (fun h => (lexLtCoord_ne hab) h.symm)
        have hc_rest : c ∈ rest := (List.mem_cons.mp hc).resolve_left
          (fun h => (lexLtCoord_ne hac) h.symm)
        have hb_sr : b ∈ sortRadialFast a rest := (mem_sortRadialFast a rest).mpr hb_rest
        have hc_sr : c ∈ sortRadialFast a rest := (mem_sortRadialFast a rest).mpr hc_rest
        have hlex_sr : ∀ x ∈ sortRadialFast a rest, lexLtCoord a x = true :=
          fun x hx => hpw.1 x ((mem_sortRadialFast a rest).mp hx)
        have hle_sr : ∀ x ∈ sortRadialFast a rest, a.1 ≤ x.1 := by
          intro x hx
          have hl := hlex_sr x hx
          simp only [lexLtCoord, decide_eq_true_eq] at hl
          omega
        have hrad_pw := isRadialSorted_pairwise a (sortRadialFast a rest) hlex_sr
          (isRadialSorted_of_nat a (sortRadialFast a rest) hle_sr hsuf.1)
        rcases pairwise_rel_or_symm hrad_pw hb_sr hc_sr (lexLtCoord_ne hbc) with hrad | hrad
        · simp only [radialLt, decide_eq_true_eq] at hrad; intro hcol; nlinarith
        · simp only [radialLt, decide_eq_true_eq] at hrad; intro hcol; nlinarith
      · have hb_rest : b ∈ rest := (List.mem_cons.mp hb).resolve_left (fun h => by
          subst h
          exact (lexLtCoord_ne (lexLtCoord_trans (hpw.1 a ha_rest) hab)) rfl)
        have hc_rest : c ∈ rest := (List.mem_cons.mp hc).resolve_left (fun h => by
          subst h
          exact (lexLtCoord_ne (lexLtCoord_trans (hpw.1 a ha_rest) hac)) rfl)
        exact not_collinear_of_checkAnchorsFast rest hpw.2 hsuf.2 ha_rest hb_rest hc_rest hab hbc

/-- Fast soundness theorem combining quick coordinate checks with `checkAnchorsFast`. -/
theorem dudeney_lower_of_fast_witness {n target : ℕ} (coords : List (ℕ × ℕ))
    (hmeta : (decide (target ≤ coords.length) &&
              coords.all (fun p => decide (p.1 < n ∧ p.2 < n)) &&
              isLexSorted coords) = true)
    (hanchors : checkAnchorsFast coords = true) :
    DudeneyLowerBound n target := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmeta
  rcases hmeta with ⟨⟨htarget, hbds⟩, hlex⟩
  have hpw := isLexSorted_pairwise coords hlex
  refine ⟨finsetOfCoords n coords, ?_, ?_⟩
  · intro p hp q hq r hr hpq hpr hqr hcol
    rw [mem_finsetOfCoords coords hbds] at hp hq hr
    let cp : ℕ × ℕ := (p.1.1, p.2.1)
    let cq : ℕ × ℕ := (q.1.1, q.2.1)
    let cr : ℕ × ℕ := (r.1.1, r.2.1)
    have hcpq : cp ≠ cq := fun h => hpq (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hcpr : cp ≠ cr := fun h => hpr (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hcqr : cq ≠ cr := fun h => hqr (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))
    have hrefute : ∀ {u v w : GridPoint n},
        (u.1.1, u.2.1) ∈ coords → (v.1.1, v.2.1) ∈ coords → (w.1.1, w.2.1) ∈ coords →
        lexLtCoord (u.1.1, u.2.1) (v.1.1, v.2.1) = true →
        lexLtCoord (v.1.1, v.2.1) (w.1.1, w.2.1) = true →
        ¬CollinearPts u v w :=
      fun hu hv hw huv hvw hc =>
        not_collinear_of_checkAnchorsFast coords hpw hanchors hu hv hw huv hvw hc
    have hperms := collinearPts_all_perms hcol
    rcases lexLtCoord_total hcpq with hpq_lt | hqp_lt
    · rcases lexLtCoord_total hcqr with hqr_lt | hrq_lt
      · exact hrefute hp hq hr hpq_lt hqr_lt hcol
      · rcases lexLtCoord_total hcpr with hpr_lt | hrp_lt
        · exact hrefute hp hr hq hpr_lt hrq_lt hperms.1
        · exact hrefute hr hp hq hrp_lt hpq_lt hperms.2.2.2.1
    · rcases lexLtCoord_total hcpr with hpr_lt | hrp_lt
      · exact hrefute hq hp hr hqp_lt hpr_lt hperms.2.1
      · rcases lexLtCoord_total hcqr with hqr_lt | hrq_lt
        · exact hrefute hq hr hp hqr_lt hrp_lt hperms.2.2.1
        · exact hrefute hr hq hp hrq_lt hqp_lt hperms.2.2.2.2
  · rw [card_finsetOfCoords coords hbds hpw]
    exact htarget

/-- Certified lower bound `D(75) ≥ 148`. -/
theorem dudeney_lower_seventy_five : DudeneyLowerBound 75 148 :=
  dudeney_lower_of_fast_witness seventyFourWitnessCoords (by rfl) seventyFour_anchors_fast

/-- Certified upper bound `D(75) ≤ 150`. -/
theorem dudeney_upper_seventy_five : DudeneyUpperBound 75 150 :=
  dudeney_upper_two_mul 75

/-- Full unconditional bracket `148 ≤ D(75) ≤ 150`. -/
theorem dudeney_bracket_seventy_five :
    DudeneyLowerBound 75 148 ∧ DudeneyUpperBound 75 150 :=
  ⟨dudeney_lower_seventy_five, dudeney_upper_seventy_five⟩

/-- Certified lower bound `D(77) ≥ 152`. -/
theorem dudeney_lower_seventy_seven : DudeneyLowerBound 77 152 :=
  dudeney_lower_of_fast_witness seventySixWitnessCoords (by rfl) seventySix_anchors_fast

/-- Certified upper bound `D(77) ≤ 154`. -/
theorem dudeney_upper_seventy_seven : DudeneyUpperBound 77 154 :=
  dudeney_upper_two_mul 77

/-- Full unconditional bracket `152 ≤ D(77) ≤ 154`. -/
theorem dudeney_bracket_seventy_seven :
    DudeneyLowerBound 77 152 ∧ DudeneyUpperBound 77 154 :=
  ⟨dudeney_lower_seventy_seven, dudeney_upper_seventy_seven⟩

end TruthMines.NoThreeInLineOpenOrders
