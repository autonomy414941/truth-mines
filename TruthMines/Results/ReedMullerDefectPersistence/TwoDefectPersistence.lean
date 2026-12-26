/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ReedMullerDefectPersistence.Statement
import TruthMines.Results.ReedMullerDefectPersistence.MonomialBifurcation
import TruthMines.Results.ReedMullerDefectPersistence.ReedMullerDisjointSupport

/-!
# Universal Rank-`4` One-Defect & Rank-`6` Two-Defect Persistence and Exact `𝔽₈`-Multiplication Complexity

Proves `Claim.rankFourAndSixQuadraticDefectPersistence` (`Theorem 3AR.1`) and
`Claim.finiteFieldMultiplicationDefectPersistence` (`Corollary 3AR.1c`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.ReedMullerDefectPersistence

open scoped BigOperators

/-! ## Binary `[s, m, ≥ 3]_2` Code Length Lower Bound (`g_2(m, 3) = m + 3`) -/

lemma zmod2_three_nonzero_le_two (u v : ZMod 2) :
    (if u ≠ 0 then (1 : ℕ) else 0) +
      (if v ≠ 0 then 1 else 0) +
      (if u + v ≠ 0 then 1 else 0) ≤ 2 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v with rfl | rfl <;> decide

/-- Any `m × s` binary generator matrix (`2 ≤ m`) whose nonzero row combinations all have Hamming
weight at least `3` has at least `m + 3` columns (`g_2(m, 3) = m + 3`). -/
lemma binary_code_dist_three_bound :
    ∀ {m : ℕ}, 2 ≤ m →
      ∀ {s : ℕ} (G : Matrix (Fin m) (Fin s) (ZMod 2)),
        (∀ c : Fin m → ZMod 2, c ≠ 0 →
          3 ≤ (Finset.univ.filter fun j : Fin s => (∑ o : Fin m, c o * G o j) ≠ 0).card) →
        m + 3 ≤ s := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro s G hdist
    let c10 : Fin 2 → ZMod 2 := ![1, 0]
    let c01 : Fin 2 → ZMod 2 := ![0, 1]
    let c11 : Fin 2 → ZMod 2 := ![1, 1]
    have hc10 : c10 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hc01 : c01 ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have hc11 : c11 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hw10 := hdist c10 hc10
    have hw01 := hdist c01 hc01
    have hw11 := hdist c11 hc11
    have hcard_eq : ∀ P : Fin s → Prop, [DecidablePred P] →
        (Finset.univ.filter P).card = ∑ j : Fin s, if P j then 1 else 0 := by
      intro P _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hcard_eq] at hw10 hw01 hw11
    have hsum10 : ∀ j : Fin s, (∑ o : Fin 2, c10 o * G o j) = G 0 j := by
      intro j; simp [c10, Fin.sum_univ_two]
    have hsum01 : ∀ j : Fin s, (∑ o : Fin 2, c01 o * G o j) = G 1 j := by
      intro j; simp [c01, Fin.sum_univ_two]
    have hsum11 : ∀ j : Fin s, (∑ o : Fin 2, c11 o * G o j) = G 0 j + G 1 j := by
      intro j; simp [c11, Fin.sum_univ_two]
    simp_rw [hsum10] at hw10
    simp_rw [hsum01] at hw01
    simp_rw [hsum11] at hw11
    have htot :
        (∑ j : Fin s, if G 0 j ≠ 0 then 1 else 0) +
          (∑ j : Fin s, if G 1 j ≠ 0 then 1 else 0) +
          (∑ j : Fin s, if G 0 j + G 1 j ≠ 0 then 1 else 0) ≤ 2 * s := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc
        (∑ j : Fin s,
            ((if G 0 j ≠ 0 then 1 else 0) +
              (if G 1 j ≠ 0 then 1 else 0) +
              (if G 0 j + G 1 j ≠ 0 then 1 else 0)))
          ≤ ∑ _j : Fin s, 2 :=
            Finset.sum_le_sum fun j _ => zmod2_three_nonzero_le_two (G 0 j) (G 1 j)
        _ = 2 * s := by simp [Nat.mul_comm]
    omega
  | succ m hm ih =>
    intro s G hdist
    rcases s with _ | s'
    · exfalso
      let c0 : Fin (m + 1) → ZMod 2 := Pi.single (0 : Fin (m + 1)) (1 : ZMod 2)
      have hc0 : c0 ≠ 0 := by
        intro h
        have h1 : (1 : ZMod 2) = 0 := by simpa [c0] using congrFun h (0 : Fin (m + 1))
        exact one_ne_zero h1
      have h3 := hdist c0 hc0
      simp at h3
    · by_cases hex : ∃ o₀ : Fin (m + 1), G o₀ (Fin.last s') ≠ 0
      · rcases hex with ⟨o₀, ho₀_ne⟩
        have ho₀ : G o₀ (Fin.last s') = 1 := (zmod2_ne_zero_iff _).mp ho₀_ne
        let G' : Matrix (Fin m) (Fin s') (ZMod 2) := fun i j =>
          G (o₀.succAbove i) j.castSucc +
            G (o₀.succAbove i) (Fin.last s') * G o₀ j.castSucc
        have hG' : ∀ c' : Fin m → ZMod 2, c' ≠ 0 →
            3 ≤ (Finset.univ.filter fun j : Fin s' => (∑ i : Fin m, c' i * G' i j) ≠ 0).card := by
          intro c' hc'
          let α : ZMod 2 := ∑ i : Fin m, c' i * G (o₀.succAbove i) (Fin.last s')
          let c : Fin (m + 1) → ZMod 2 := o₀.insertNth α c'
          have hc_ne : c ≠ 0 := by
            intro h0
            apply hc'
            funext i
            have hi := congrFun h0 (o₀.succAbove i)
            simpa [c] using hi
          have hlast0 : (∑ o : Fin (m + 1), c o * G o (Fin.last s')) = 0 := by
            rw [Fin.sum_univ_succAbove _ o₀]
            simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ho₀, mul_one]
            exact zmod2_add_self α
          have hcast : ∀ j : Fin s',
              (∑ o : Fin (m + 1), c o * G o j.castSucc) = ∑ i : Fin m, c' i * G' i j := by
            intro j
            rw [Fin.sum_univ_succAbove _ o₀]
            simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, α, G']
            rw [Finset.sum_mul]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hcard_eq :
              (Finset.univ.filter fun u : Fin (s' + 1) =>
                  (∑ o : Fin (m + 1), c o * G o u) ≠ 0).card =
              (Finset.univ.filter fun j : Fin s' =>
                  (∑ i : Fin m, c' i * G' i j) ≠ 0).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc]
            simp only [hlast0, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, hcast]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          have h3 := hdist c hc_ne
          omega
        have hs' := ih G' hG'
        omega
      · push Not at hex
        let G' : Matrix (Fin m) (Fin s') (ZMod 2) := fun i j => G i.castSucc j.castSucc
        have hG' : ∀ c' : Fin m → ZMod 2, c' ≠ 0 →
            3 ≤ (Finset.univ.filter fun j : Fin s' => (∑ i : Fin m, c' i * G' i j) ≠ 0).card := by
          intro c' hc'
          let c : Fin (m + 1) → ZMod 2 := Fin.snoc c' 0
          have hc_ne : c ≠ 0 := by
            intro h0
            apply hc'
            funext i
            have hi := congrFun h0 i.castSucc
            simpa [c] using hi
          have hlast0 : (∑ o : Fin (m + 1), c o * G o (Fin.last s')) = 0 :=
            Finset.sum_eq_zero fun o _ => by rw [hex o, mul_zero]
          have hcast : ∀ j : Fin s',
              (∑ o : Fin (m + 1), c o * G o j.castSucc) = ∑ i : Fin m, c' i * G' i j := by
            intro j
            rw [Fin.sum_univ_castSucc]
            simp [c, G']
          have hcard_eq :
              (Finset.univ.filter fun u : Fin (s' + 1) =>
                  (∑ o : Fin (m + 1), c o * G o u) ≠ 0).card =
              (Finset.univ.filter fun j : Fin s' =>
                  (∑ i : Fin m, c' i * G' i j) ≠ 0).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc]
            simp only [hlast0, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, hcast]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          have h3 := hdist c hc_ne
          omega
        have hs' := ih G' hG'
        omega

/-- Any quadratic (`ΣΠΣ`) `{∧, ⊕, 1}`-DAG computing a `Fin m`-output quadratic map (`2 ≤ m`) whose
nonzero output combinations all have alternating rank at least `6` requires at least `m + 3` `AND`
gates (`¬ QMCLe F (m + 2)`). -/
lemma not_QMCLe_of_rank_ge_six {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} (hm : 2 ≤ m)
    (F : (I → ZMod 2) → (Fin m → ZMod 2))
    (hRank : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      6 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) :
    ¬ QMCLe F (m + 2) := by
  rintro ⟨C, hQuad, hle, hComp⟩
  let ℓL (r : Fin C.numGates) : AffineForm I :=
    { const := (C.leftIn r).const, lin := (C.leftIn r).inCoeff }
  let ℓR (r : Fin C.numGates) : AffineForm I :=
    { const := (C.rightIn r).const, lin := (C.rightIn r).inCoeff }
  have hgate_eq : ∀ (r : Fin C.numGates) (x : I → ZMod 2),
      C.gateVal x r = (ℓL r).eval x * (ℓR r).eval x := by
    intro r x
    rw [C.gateVal_eq]
    unfold WireComb.eval AffineForm.eval
    have hL0 : (∑ j : Fin r.1, (C.leftIn r).gateCoeff j *
        C.gateVal x ⟨j.1, Nat.lt_trans j.2 r.2⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(hQuad r j).1, zero_mul]
    have hR0 : (∑ j : Fin r.1, (C.rightIn r).gateCoeff j *
        C.gateVal x ⟨j.1, Nat.lt_trans j.2 r.2⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [(hQuad r j).2, zero_mul]
    rw [hL0, hR0, add_zero, add_zero]
  have hgate_quad : ∀ r : Fin C.numGates, IsQuadraticFn (fun x => C.gateVal x r) := by
    intro r
    have hfn : (fun x => C.gateVal x r) = fun x => (ℓL r).eval x * (ℓR r).eval x :=
      funext (hgate_eq r)
    rw [hfn]
    exact isQuadraticFn_mul_affine (ℓL r) (ℓR r)
  have hgate_alt : ∀ r : Fin C.numGates,
      altMatrix (fun x => C.gateVal x r) = wedgeForm (ℓL r).lin (ℓR r).lin := by
    intro r
    have hfn : (fun x => C.gateVal x r) = fun x => (ℓL r).eval x * (ℓR r).eval x :=
      funext (hgate_eq r)
    rw [hfn]
    exact altMatrix_mul_affine (ℓL r) (ℓR r)
  have hout_alt : ∀ o : Fin m,
      altMatrix (fun x => F x o) =
        ∑ r : Fin C.numGates, (C.outComb o).gateCoeff r • wedgeForm (ℓL r).lin (ℓR r).lin := by
    intro o
    have hFo : (fun x => F x o) = fun x => (C.outComb o).eval x (C.gateVal x) := by
      funext x; exact (hComp x o).symm
    rw [hFo]
    have hw := (wireComb_eval_altMatrix_eq_sum (C.outComb o)
      (fun r x => C.gateVal x r) hgate_quad).2
    rw [hw]
    refine Finset.sum_congr rfl fun r _ => by rw [hgate_alt r]
  let G : Matrix (Fin m) (Fin C.numGates) (ZMod 2) := fun o r => (C.outComb o).gateCoeff r
  have hG_dist : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      3 ≤ (Finset.univ.filter fun r : Fin C.numGates => (∑ o : Fin m, c o * G o r) ≠ 0).card := by
    intro c hc
    have hcomb_alt :
        altMatrix (fun x => ∑ o : Fin m, c o * F x o) =
          ∑ r : Fin C.numGates,
            (∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin := by
      rw [altMatrix_sum]
      simp_rw [altMatrix_smul, hout_alt]
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun o _ => by ring
    let S := Finset.univ.filter fun r : Fin C.numGates => (∑ o : Fin m, c o * G o r) ≠ 0
    have hsum_S :
        (∑ r : Fin C.numGates,
            (∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin) =
          ∑ r ∈ S, (∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hrS => ?_
      have hz : (∑ o : Fin m, c o * G o r) = 0 := by
        by_contra hne
        exact hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
      rw [hz, zero_smul]
    have hrk6 : 6 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank := hRank c hc
    rw [hcomb_alt, hsum_S] at hrk6
    have hrk_le :
        (∑ r ∈ S, (∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin).rank ≤
          2 * S.card := by
      calc
        (∑ r ∈ S, (∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin).rank
          ≤ ∑ r ∈ S, ((∑ o : Fin m, c o * G o r) • wedgeForm (ℓL r).lin (ℓR r).lin).rank :=
            matrix_rank_sum_le S _
        _ ≤ ∑ _r ∈ S, 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            rcases zmod2_eq_zero_or_one (∑ o : Fin m, c o * G o r) with hz | ho
            · rw [hz, zero_smul]
              simp [Matrix.rank_zero]
            · rw [ho, one_smul]
              exact rank_wedgeForm_le_two _ _
        _ = 2 * S.card := by simp [Nat.mul_comm]
    have hS3 : 3 ≤ S.card := by omega
    exact hS3
  have hm3 : m + 3 ≤ C.numGates := binary_code_dist_three_bound hm G hG_dist
  omega

/-! ## Wire Submodules, `altMatrix` Images, and Minimal-Circuit Gate Independence -/

/-- `RM(2, I)` as an `𝔽₂`-linear subspace of `(I → ZMod 2) → ZMod 2`. -/
def rm2Submodule (I : Type) : Submodule (ZMod 2) ((I → ZMod 2) → ZMod 2) where
  carrier := {f | IsQuadraticFn f}
  zero_mem' := isQuadraticFn_zero
  add_mem' := isQuadraticFn_add
  smul_mem' c _ hf := isQuadraticFn_smul c hf

@[simp]
lemma mem_rm2Submodule {I : Type} {f : (I → ZMod 2) → ZMod 2} :
    f ∈ rm2Submodule I ↔ IsQuadraticFn f := Iff.rfl

/-- `altMatrix` as an `𝔽₂`-linear map on `rm2Submodule I`. -/
def altMatrixLin (I : Type) [DecidableEq I] :
    rm2Submodule I →ₗ[ZMod 2] Matrix I I (ZMod 2) where
  toFun f := altMatrix f.1
  map_add' f g := altMatrix_add f.1 g.1
  map_smul' c f := altMatrix_smul c f.1

/-- Linear parameterization of the `k`-gate wire space of `C` (`k ≤ C.numGates`). -/
def wireParamLin {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k : ℕ} (hk : k ≤ C.numGates) :
    (ZMod 2 × (I → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] ((I → ZMod 2) → ZMod 2) where
  toFun p x :=
    ({ const := p.1, inCoeff := p.2.1, gateCoeff := p.2.2 } : WireComb I k).eval x
      (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩)
  map_add' p q := by
    funext x
    unfold WireComb.eval
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    funext x
    unfold WireComb.eval
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, mul_add, RingHom.id_apply]

/-- Submodule `V(C, k)` of Boolean functions computable as wire combinations of `1`, primary inputs
`I`, and the first `k` `AND` gates of `C`. -/
def wireSub {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k : ℕ} (hk : k ≤ C.numGates) :
    Submodule (ZMod 2) ((I → ZMod 2) → ZMod 2) :=
  LinearMap.range (wireParamLin C hk)

lemma mem_wireSub_iff {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k : ℕ}
    (hk : k ≤ C.numGates) {f : (I → ZMod 2) → ZMod 2} :
    f ∈ wireSub C hk ↔
      ∃ w : WireComb I k,
        ∀ x : I → ZMod 2,
          w.eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) = f x := by
  constructor
  · rintro ⟨⟨c, a, g⟩, rfl⟩
    exact ⟨{ const := c, inCoeff := a, gateCoeff := g }, fun _ => rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨(w.const, w.inCoeff, w.gateCoeff), funext hw⟩

lemma const_mem_wireSub {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k : ℕ}
    (hk : k ≤ C.numGates) (c : ZMod 2) :
    (fun _ : I → ZMod 2 => c) ∈ wireSub C hk := by
  rw [mem_wireSub_iff]
  refine ⟨{ const := c, inCoeff := 0, gateCoeff := 0 }, fun x => ?_⟩
  simp [WireComb.eval]

lemma affineForm_mem_wireSub {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k : ℕ}
    (hk : k ≤ C.numGates) (ℓ : AffineForm I) :
    ℓ.eval ∈ wireSub C hk := by
  rw [mem_wireSub_iff]
  refine ⟨{ const := ℓ.const, inCoeff := ℓ.lin, gateCoeff := 0 }, fun x => ?_⟩
  simp [WireComb.eval, AffineForm.eval]

lemma mem_wireSub_zero_iff_affine {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    {f : (I → ZMod 2) → ZMod 2} :
    f ∈ wireSub C (Nat.zero_le C.numGates) ↔ ∃ ℓ : AffineForm I, f = ℓ.eval := by
  rw [mem_wireSub_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨{ const := w.const, lin := w.inCoeff }, ?_⟩
    funext x
    rw [← hw x]
    simp [WireComb.eval, AffineForm.eval]
  · rintro ⟨ℓ, rfl⟩
    exact ⟨{ const := ℓ.const, inCoeff := ℓ.lin, gateCoeff := 0 }, fun x => by
      simp [WireComb.eval, AffineForm.eval]⟩

lemma wireSub_zero_le_rm2 {I O : Type} [Fintype I] (C : XorAndCircuit I O) :
    wireSub C (Nat.zero_le C.numGates) ≤ rm2Submodule I := by
  intro f hf
  rcases (mem_wireSub_zero_iff_affine C).mp hf with ⟨ℓ, rfl⟩
  exact ℓ.isQuadraticFn

lemma mem_wireSub_zero_of_altMatrix_eq_zero {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {f : (I → ZMod 2) → ZMod 2}
    (hf : IsQuadraticFn f) (halt : altMatrix f = 0) :
    f ∈ wireSub C (Nat.zero_le C.numGates) := by
  rw [mem_wireSub_zero_iff_affine]
  exact ⟨{ const := f 0, lin := fun i => f (Pi.single i 1) + f 0 },
    funext (eq_affineForm_of_altMatrix_eq_zero hf halt)⟩

lemma wireSub_mono {I O : Type} [Fintype I] (C : XorAndCircuit I O) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ C.numGates) (hk₂ : k₂ ≤ C.numGates) (hle : k₁ ≤ k₂) :
    wireSub C hk₁ ≤ wireSub C hk₂ := by
  intro f hf
  rw [mem_wireSub_iff] at hf ⊢
  rcases hf with ⟨w, hw⟩
  let w' : WireComb I k₂ :=
    (w.padGatesRight (k₂ - k₁)).castGates (by omega)
  refine ⟨w', fun x => ?_⟩
  dsimp [w']
  rw [WireComb.eval_castGates, WireComb.eval_padGatesRight]
  exact hw x

lemma gateVal_mem_wireSub_succ {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    {k : ℕ} (hk1 : k + 1 ≤ C.numGates) :
    (fun x => C.gateVal x ⟨k, hk1⟩) ∈ wireSub C hk1 := by
  rw [mem_wireSub_iff]
  refine ⟨{ const := 0, inCoeff := 0, gateCoeff := Pi.single (Fin.last k) 1 }, fun x => ?_⟩
  unfold WireComb.eval
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fintype.sum_eq_single (Fin.last k)]
  · rw [Pi.single_eq_same, one_mul]; rfl
  · intro j hj
    rw [Pi.single_eq_of_ne hj, zero_mul]

lemma leftIn_mem_wireSub {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    {k : ℕ} (hk1 : k + 1 ≤ C.numGates) :
    (fun x => (C.leftIn ⟨k, hk1⟩).eval x
      (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk1)⟩)) ∈
      wireSub C (Nat.le_of_succ_le hk1) := by
  rw [mem_wireSub_iff]
  exact ⟨C.leftIn ⟨k, hk1⟩, fun _ => rfl⟩

lemma rightIn_mem_wireSub {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    {k : ℕ} (hk1 : k + 1 ≤ C.numGates) :
    (fun x => (C.rightIn ⟨k, hk1⟩).eval x
      (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk1)⟩)) ∈
      wireSub C (Nat.le_of_succ_le hk1) := by
  rw [mem_wireSub_iff]
  exact ⟨C.rightIn ⟨k, hk1⟩, fun _ => rfl⟩

lemma mem_wireSub_succ_decomp {I O : Type} [Fintype I] (C : XorAndCircuit I O)
    {k : ℕ} (hk1 : k + 1 ≤ C.numGates) {f : (I → ZMod 2) → ZMod 2}
    (hf : f ∈ wireSub C hk1) :
    ∃ (u : (I → ZMod 2) → ZMod 2) (α : ZMod 2),
      u ∈ wireSub C (Nat.le_of_succ_le hk1) ∧
      f = u + α • (fun x => C.gateVal x ⟨k, hk1⟩) := by
  rw [mem_wireSub_iff] at hf
  rcases hf with ⟨w, hw⟩
  let w₀ : WireComb I k :=
    { const := w.const
      inCoeff := w.inCoeff
      gateCoeff := fun j => w.gateCoeff j.castSucc }
  refine ⟨fun x => w₀.eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk1)⟩),
    w.gateCoeff (Fin.last k), ?_, ?_⟩
  · rw [mem_wireSub_iff]
    exact ⟨w₀, fun _ => rfl⟩
  · funext x
    rw [← hw x]
    unfold WireComb.eval
    rw [Fin.sum_univ_castSucc]
    dsimp [w₀, Fin.last]
    ring

/-- Image of `wireSub C hk ⊓ rm2Submodule I` in `Matrix I I (ZMod 2)` under `altMatrix`. -/
def altImage {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k : ℕ} (hk : k ≤ C.numGates) :
    Submodule (ZMod 2) (Matrix I I (ZMod 2)) :=
  Submodule.map (altMatrixLin I) ((wireSub C hk).comap (rm2Submodule I).subtype)

lemma mem_altImage_iff {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k : ℕ} (hk : k ≤ C.numGates)
    {M : Matrix I I (ZMod 2)} :
    M ∈ altImage C hk ↔
      ∃ f : (I → ZMod 2) → ZMod 2,
        f ∈ wireSub C hk ∧ IsQuadraticFn f ∧ altMatrix f = M := by
  unfold altImage
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, altMatrixLin,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨f, hfQ⟩, hfw, rfl⟩
    exact ⟨f, hfw, hfQ, rfl⟩
  · rintro ⟨f, hfw, hfQ, rfl⟩
    exact ⟨⟨f, hfQ⟩, hfw, rfl⟩

lemma altImage_zero_eq_bot {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) :
    altImage C (Nat.zero_le C.numGates) = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rcases (mem_altImage_iff C _).mp hM with ⟨f, hfw, _, rfl⟩
  rcases (mem_wireSub_zero_iff_affine C).mp hfw with ⟨ℓ, rfl⟩
  rw [Submodule.mem_bot]
  exact ℓ.altMatrix_eq_zero

lemma finrank_altImage_zero {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) :
    Module.finrank (ZMod 2) (altImage C (Nat.zero_le C.numGates)) = 0 := by
  rw [altImage_zero_eq_bot, finrank_bot]

lemma altImage_mono {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ C.numGates) (hk₂ : k₂ ≤ C.numGates) (hle : k₁ ≤ k₂) :
    altImage C hk₁ ≤ altImage C hk₂ := by
  intro M hM
  rcases (mem_altImage_iff C hk₁).mp hM with ⟨f, hfw, hfQ, rfl⟩
  exact (mem_altImage_iff C hk₂).mpr ⟨f, wireSub_mono C hk₁ hk₂ hle hfw, hfQ, rfl⟩

/-- Adding one `AND` gate increases `finrank (altImage C _)` by at most `1`, and whenever it
strictly increases `altImage`, there is a witness `F_* ∈ wireSub C hk1 ⊓ rm2Submodule I` outside
`wireSub C hk` spanning the jump. -/
lemma altImage_succ_step {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k : ℕ} (hk1 : k + 1 ≤ C.numGates) :
    let hk := Nat.le_of_succ_le hk1
    (altImage C hk1 = altImage C hk ∧
      ∀ f, f ∈ wireSub C hk1 → IsQuadraticFn f → f ∈ wireSub C hk) ∨
    ∃ Fstar : (I → ZMod 2) → ZMod 2,
      Fstar ∈ wireSub C hk1 ∧
      IsQuadraticFn Fstar ∧
      Fstar ∉ wireSub C hk ∧
      altMatrix Fstar ∉ altImage C hk ∧
      (Fstar + fun x => C.gateVal x ⟨k, hk1⟩) ∈ wireSub C hk ∧
      altImage C hk1 = altImage C hk ⊔ Submodule.span (ZMod 2) {altMatrix Fstar} := by
  intro hk
  classical
  by_cases hex : ∃ Fstar, Fstar ∈ wireSub C hk1 ∧ IsQuadraticFn Fstar ∧ Fstar ∉ wireSub C hk
  · right
    rcases hex with ⟨Fstar, hFw1, hFQ, hFnw⟩
    rcases mem_wireSub_succ_decomp C hk1 hFw1 with ⟨u₀, α₀, hu₀, hF_eq⟩
    have hα₀ : α₀ = 1 := by
      rcases zmod2_eq_zero_or_one α₀ with rfl | rfl
      · exfalso
        rw [zero_smul, add_zero] at hF_eq
        exact hFnw (hF_eq ▸ hu₀)
      · rfl
    subst hα₀
    have hsum_mem : (Fstar + fun x => C.gateVal x ⟨k, hk1⟩) ∈ wireSub C hk := by
      have hEq : (Fstar + fun x => C.gateVal x ⟨k, hk1⟩) = u₀ := by
        funext x
        rw [hF_eq]
        simp only [Pi.add_apply, one_smul]
        rw [add_assoc, zmod2_add_self, add_zero]
      rw [hEq]; exact hu₀
    have halt_not_mem : altMatrix Fstar ∉ altImage C hk := by
      intro hmem
      rcases (mem_altImage_iff C hk).mp hmem with ⟨f₀, hf₀w, hf₀Q, hf₀M⟩
      have hdQ : IsQuadraticFn (Fstar + f₀) := isQuadraticFn_add hFQ hf₀Q
      have hdM : altMatrix (Fstar + f₀) = 0 := by
        rw [altMatrix_add, hf₀M]
        ext i j; exact zmod2_add_self _
      have hd0 : Fstar + f₀ ∈ wireSub C (Nat.zero_le C.numGates) :=
        mem_wireSub_zero_of_altMatrix_eq_zero C hdQ hdM
      have hdk : Fstar + f₀ ∈ wireSub C hk :=
        wireSub_mono C (Nat.zero_le _) hk (Nat.zero_le k) hd0
      have hF_in : Fstar = (Fstar + f₀) + f₀ := by
        funext x
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
      apply hFnw
      rw [hF_in]
      exact (wireSub C hk).add_mem hdk hf₀w
    refine ⟨Fstar, hFw1, hFQ, hFnw, halt_not_mem, hsum_mem, ?_⟩
    apply le_antisymm
    · intro M hM
      rcases (mem_altImage_iff C hk1).mp hM with ⟨f, hfw1, hfQ, rfl⟩
      rcases mem_wireSub_succ_decomp C hk1 hfw1 with ⟨u, α, hu, rfl⟩
      rcases zmod2_eq_zero_or_one α with rfl | rfl
      · simp only [zero_smul, add_zero] at hfQ ⊢
        exact Submodule.mem_sup_left ((mem_altImage_iff C hk).mpr ⟨u, hu, hfQ, rfl⟩)
      · simp only [one_smul] at hfQ ⊢
        have hdiff_w : (u + fun x => C.gateVal x ⟨k, hk1⟩) + Fstar ∈ wireSub C hk := by
          have hEq : (u + fun x => C.gateVal x ⟨k, hk1⟩) + Fstar = u + u₀ := by
            funext x
            rw [hF_eq]
            simp only [Pi.add_apply, one_smul]
            have hg0 : C.gateVal x ⟨k, hk1⟩ + C.gateVal x ⟨k, hk1⟩ = 0 := zmod2_add_self _
            calc
              u x + C.gateVal x ⟨k, hk1⟩ + (u₀ x + C.gateVal x ⟨k, hk1⟩)
                = u x + u₀ x + (C.gateVal x ⟨k, hk1⟩ + C.gateVal x ⟨k, hk1⟩) := by ring
              _ = u x + u₀ x := by rw [hg0, add_zero]
          rw [hEq]
          exact (wireSub C hk).add_mem hu hu₀
        have hdiff_Q : IsQuadraticFn ((u + fun x => C.gateVal x ⟨k, hk1⟩) + Fstar) :=
          isQuadraticFn_add hfQ hFQ
        have hM_decomp :
            altMatrix (u + fun x => C.gateVal x ⟨k, hk1⟩) =
              altMatrix ((u + fun x => C.gateVal x ⟨k, hk1⟩) + Fstar) + altMatrix Fstar := by
          have hfn_eq : (u + fun x => C.gateVal x ⟨k, hk1⟩) =
              ((u + fun x => C.gateVal x ⟨k, hk1⟩) + Fstar) + Fstar := by
            funext x
            simp only [Pi.add_apply]
            rw [add_assoc, zmod2_add_self, add_zero]
          conv_lhs => rw [hfn_eq]
          rw [altMatrix_add]
        rw [hM_decomp]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left ((mem_altImage_iff C hk).mpr ⟨_, hdiff_w, hdiff_Q, rfl⟩))
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · refine sup_le (altImage_mono C hk hk1 (Nat.le_succ k)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact (mem_altImage_iff C hk1).mpr ⟨Fstar, hFw1, hFQ, rfl⟩
  · left
    push Not at hex
    refine ⟨le_antisymm ?_ (altImage_mono C hk hk1 (Nat.le_succ k)), hex⟩
    intro M hM
    rcases (mem_altImage_iff C hk1).mp hM with ⟨f, hfw1, hfQ, rfl⟩
    exact (mem_altImage_iff C hk).mpr ⟨f, hex f hfw1 hfQ, hfQ, rfl⟩

lemma finrank_altImage_succ_le {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k : ℕ} (hk1 : k + 1 ≤ C.numGates) :
    Module.finrank (ZMod 2) (altImage C hk1) ≤
      Module.finrank (ZMod 2) (altImage C (Nat.le_of_succ_le hk1)) + 1 := by
  rcases altImage_succ_step C hk1 with ⟨hEq, _⟩ | ⟨Fstar, _, _, _, _, _, hEq⟩
  · rw [hEq]; omega
  · rw [hEq]
    let A0 := altImage C (Nat.le_of_succ_le hk1)
    let B0 := Submodule.span (ZMod 2) ({altMatrix Fstar} : Set (Matrix I I (ZMod 2)))
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A0 B0
    have hB0 : Module.finrank (ZMod 2) B0 ≤ 1 := by
      by_cases h0 : altMatrix Fstar = 0
      · have hbot : B0 = ⊥ := by simp [B0, h0]
        rw [hbot, finrank_bot]; omega
      · rw [show Module.finrank (ZMod 2) B0 = 1 from finrank_span_singleton h0]
    change Module.finrank (ZMod 2) ↥(A0 ⊔ B0) ≤ Module.finrank (ZMod 2) A0 + 1
    omega

lemma finrank_altImage_add_le {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) :
    ∀ (d k : ℕ) (hkd : k + d ≤ C.numGates),
      Module.finrank (ZMod 2) (altImage C hkd) ≤
        Module.finrank (ZMod 2) (altImage C (by omega : k ≤ C.numGates)) + d := by
  intro d
  induction d with
  | zero =>
    intro k hkd
    simp
  | succ d ih =>
    intro k hkd
    have hstep := finrank_altImage_succ_le C (by omega : (k + d) + 1 ≤ C.numGates)
    have hih := ih k (by omega : k + d ≤ C.numGates)
    have hEq : altImage C hkd = altImage C (by omega : (k + d) + 1 ≤ C.numGates) := rfl
    rw [hEq]
    omega

lemma finrank_altImage_le {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) {k : ℕ} (hk : k ≤ C.numGates) :
    Module.finrank (ZMod 2) (altImage C hk) ≤ k := by
  have h := finrank_altImage_add_le C k 0 (by omega)
  have h0 := finrank_altImage_zero C
  have hEq : altImage C (by omega : 0 + k ≤ C.numGates) = altImage C hk := by
    congr 1; omega
  rw [hEq] at h
  omega

/-- If `Module.finrank (ZMod 2) (altImage C le_rfl) = C.numGates`, then every gate of `C` computes
a function in `RM(2, I)` (`wireSub C hk ≤ rm2Submodule I` for all `k ≤ C.numGates`). -/
lemma all_gates_quadratic_of_finrank_altImage_eq {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O)
    (hfull : Module.finrank (ZMod 2) (altImage C (le_rfl : C.numGates ≤ C.numGates)) = C.numGates) :
    ∀ r : Fin C.numGates, IsQuadraticFn (fun x => C.gateVal x r) := by
  have hsub : ∀ (k : ℕ) (hk : k ≤ C.numGates), wireSub C hk ≤ rm2Submodule I := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact wireSub_zero_le_rm2 C
    | succ k ih =>
      intro hk1
      let hk := Nat.le_of_succ_le hk1
      have hih := ih hk
      have htail := finrank_altImage_add_le C (C.numGates - (k + 1)) (k + 1) (by omega)
      have hhead := finrank_altImage_le C hk
      have hend : altImage C (by omega : (k + 1) + (C.numGates - (k + 1)) ≤ C.numGates) =
          altImage C (le_rfl : C.numGates ≤ C.numGates) := by
        congr 1; omega
      rw [hend, hfull] at htail
      rcases altImage_succ_step C hk1 with ⟨hEq, _⟩ | ⟨Fstar, _, hFQ, _, _, hsum_mem, _⟩
      · exfalso
        rw [hEq] at htail
        omega
      · have hg_quad : IsQuadraticFn (fun x => C.gateVal x ⟨k, hk1⟩) := by
          have huQ : IsQuadraticFn (Fstar + fun x => C.gateVal x ⟨k, hk1⟩) := hih hsum_mem
          have hg_eq : (fun x => C.gateVal x ⟨k, hk1⟩) =
              Fstar + (Fstar + fun x => C.gateVal x ⟨k, hk1⟩) := by
            funext x
            simp only [Pi.add_apply]
            rw [← add_assoc, zmod2_add_self, zero_add]
          rw [hg_eq]
          exact isQuadraticFn_add hFQ huQ
        intro f hf
        rcases mem_wireSub_succ_decomp C hk1 hf with ⟨u, α, hu, rfl⟩
        exact isQuadraticFn_add (hih hu) (isQuadraticFn_smul α hg_quad)
  intro r
  exact hsub C.numGates le_rfl
    (wireSub_mono C (Nat.succ_le_of_lt r.2) le_rfl (Nat.succ_le_of_lt r.2)
      (gateVal_mem_wireSub_succ C (Nat.succ_le_of_lt r.2)))

/-- Eliminate any gate `r₀ : Fin C.numGates` of `C : XorAndCircuit I O` that already lies in the
preceding wire space `wireSub C (Nat.le_of_lt r₀.2)`. -/
lemma eliminate_redundant_gate {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) (r₀ : Fin C.numGates)
    (hred : (fun x => C.gateVal x r₀) ∈ wireSub C (Nat.le_of_lt r₀.2)) :
    ∃ C' : XorAndCircuit I O,
      C'.numGates = C.numGates - 1 ∧
      ∀ (x : I → ZMod 2) (o : O), C'.eval x o = C.eval x o := by
  rcases (mem_wireSub_iff C (Nat.le_of_lt r₀.2)).mp hred with ⟨repl, hrepl⟩
  let φ : I → ZMod 2 ⊕ (I ⊕ Unit) := fun i => Sum.inr (Sum.inl i)
  let Cpad : XorAndCircuit (I ⊕ Unit) O := C.substInputs φ
  have hr₀' : r₀.1 < Cpad.numGates := r₀.2
  let r₀pad : Fin Cpad.numGates := ⟨r₀.1, hr₀'⟩
  let zeroSub : WireComb I r₀.1 := { const := 0, inCoeff := 0, gateCoeff := 0 }
  have hPrefix : ∀ j : Fin r₀pad.1,
      (Cpad.leftIn ⟨j.1, Nat.lt_trans j.2 r₀pad.2⟩).inCoeff (Sum.inr ()) = 0 ∧
      (Cpad.rightIn ⟨j.1, Nat.lt_trans j.2 r₀pad.2⟩).inCoeff (Sum.inr ()) = 0 := by
    intro j
    constructor <;>
    · dsimp [Cpad, XorAndCircuit.substInputs, WireComb.substInputs, φ]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp
  let C' : XorAndCircuit I O := Cpad.eliminateGateAt r₀pad zeroSub repl
  refine ⟨C', rfl, fun x o => ?_⟩
  have hsub0 : ∀ prev₀ : Fin r₀pad.1 → ZMod 2, zeroSub.eval x prev₀ = 0 := by
    intro prev₀; simp [zeroSub, WireComb.eval]
  have hxy : ∀ z : ZMod 2,
      (fun i : I => Sum.elim id (Sum.elim x (fun _ : Unit => z)) (φ i)) = x := by
    intro z; funext i; rfl
  have hCollapse :
      let prev₀ : Fin r₀pad.1 → ZMod 2 := fun j =>
        Cpad.gateVal (Sum.elim x (fun _ => 0)) ⟨j.1, Nat.lt_trans j.2 r₀pad.2⟩
      Cpad.gateVal (Sum.elim x (fun _ => zeroSub.eval x prev₀)) r₀pad = repl.eval x prev₀ := by
    intro prev₀
    rw [hsub0 prev₀]
    have hg0 : Cpad.gateVal (Sum.elim x (fun _ => 0)) r₀pad = C.gateVal x r₀ := by
      have h := C.gateVal_substInputs φ (Sum.elim x (fun _ => 0)) r₀
      rw [hxy 0] at h
      exact h
    have hprev_eq : prev₀ = fun j : Fin r₀.1 => C.gateVal x ⟨j.1, Nat.lt_trans j.2 r₀.2⟩ := by
      funext j
      dsimp [prev₀]
      have h := C.gateVal_substInputs φ (Sum.elim x (fun _ => 0))
        ⟨j.1, Nat.lt_trans j.2 r₀.2⟩
      rw [hxy 0] at h
      exact h
    rw [hg0, hprev_eq]
    exact (hrepl x).symm
  have hev := Cpad.eval_eliminateGateAt r₀pad zeroSub repl hPrefix x hCollapse o
  dsimp only at hev
  rw [hsub0] at hev
  have hpad_ev : Cpad.eval (Sum.elim x (fun _ => 0)) o = C.eval x o := by
    have h := C.eval_substInputs φ (Sum.elim x (fun _ => 0)) o
    simpa [Cpad, hxy 0] using h
  exact hev.trans hpad_ev

/-- Every satisfiable upper bound `MCLe F s₀` is witnessed by a gate-minimal circuit `C`
(`C.numGates ≤ s₀`, `¬ MCLe F (C.numGates - 1)` when `1 ≤ C.numGates`, and no gate of `C` lies in
the preceding wire space). -/
lemma exists_minimal_circuit_of_MCLe {I O : Type} [Fintype I] [DecidableEq I]
    {F : (I → ZMod 2) → (O → ZMod 2)} {s₀ : ℕ} (hMC : MCLe F s₀) :
    ∃ C : XorAndCircuit I O,
      C.numGates ≤ s₀ ∧
      C.Computes F ∧
      (∀ s' < C.numGates, ¬ MCLe F s') ∧
      (∀ r₀ : Fin C.numGates, (fun x => C.gateVal x r₀) ∉ wireSub C (Nat.le_of_lt r₀.2)) := by
  classical
  have hex : ∃ s, MCLe F s := ⟨s₀, hMC⟩
  let s := Nat.find hex
  have hs_le : s ≤ s₀ := Nat.find_min' hex hMC
  rcases Nat.find_spec hex with ⟨C, hC_le, hC_comp⟩
  have hmin : ∀ s' < s, ¬ MCLe F s' := fun s' hs' => Nat.find_min hex hs'
  have hC_eq : C.numGates = s := by
    by_contra hne
    have hlt : C.numGates < s := Nat.lt_of_le_of_ne hC_le hne
    exact hmin C.numGates hlt ⟨C, le_rfl, hC_comp⟩
  refine ⟨C, hC_eq ▸ hs_le, hC_comp, fun s' hs' => hmin s' (hC_eq ▸ hs'), ?_⟩
  intro r₀ hmem
  rcases eliminate_redundant_gate C r₀ hmem with ⟨C', hC'_num, hC'_ev⟩
  have hlt : C'.numGates < s := by
    have := r₀.2
    omega
  exact hmin C'.numGates hlt ⟨C', le_rfl, fun x o => (hC'_ev x o).trans (hC_comp x o)⟩

/-! ## Gate-`0` Properties and Output `altMatrix` Subspace `T` -/

lemma gateZero_quadratic_and_wedge {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) (h1 : 1 ≤ C.numGates)
    (hnonred : (fun x => C.gateVal x ⟨0, h1⟩) ∉ wireSub C (Nat.zero_le C.numGates)) :
    let g₀ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨0, h1⟩
    let ℓL : AffineForm I := { const := (C.leftIn ⟨0, h1⟩).const, lin := (C.leftIn ⟨0, h1⟩).inCoeff }
    let ℓR : AffineForm I := { const := (C.rightIn ⟨0, h1⟩).const, lin := (C.rightIn ⟨0, h1⟩).inCoeff }
    (∀ x, g₀ x = ℓL.eval x * ℓR.eval x) ∧
    IsQuadraticFn g₀ ∧
    altMatrix g₀ = wedgeForm ℓL.lin ℓR.lin ∧
    altMatrix g₀ ≠ 0 ∧
    (altMatrix g₀).rank ≤ 2 ∧
    wireSub C h1 ≤ rm2Submodule I ∧
    altImage C h1 = Submodule.span (ZMod 2) {altMatrix g₀} ∧
    Module.finrank (ZMod 2) (altImage C h1) = 1 := by
  intro g₀ ℓL ℓR
  have hg₀_eq : ∀ x, g₀ x = ℓL.eval x * ℓR.eval x := by
    intro x
    dsimp [g₀]
    rw [C.gateVal_eq]
    simp [WireComb.eval, AffineForm.eval, ℓL, ℓR]
  have hg₀_fn : g₀ = fun x => ℓL.eval x * ℓR.eval x := funext hg₀_eq
  have hg₀_Q : IsQuadraticFn g₀ := by
    rw [hg₀_fn]; exact isQuadraticFn_mul_affine ℓL ℓR
  have hg₀_alt : altMatrix g₀ = wedgeForm ℓL.lin ℓR.lin := by
    rw [hg₀_fn]; exact altMatrix_mul_affine ℓL ℓR
  have hg₀_ne : altMatrix g₀ ≠ 0 := fun h0 =>
    hnonred (mem_wireSub_zero_of_altMatrix_eq_zero C hg₀_Q h0)
  have hg₀_rk : (altMatrix g₀).rank ≤ 2 := by
    rw [hg₀_alt]; exact rank_wedgeForm_le_two _ _
  have hw1_rm2 : wireSub C h1 ≤ rm2Submodule I := by
    intro f hf
    rcases mem_wireSub_succ_decomp C h1 hf with ⟨u, α, hu, rfl⟩
    exact isQuadraticFn_add (wireSub_zero_le_rm2 C hu) (isQuadraticFn_smul α hg₀_Q)
  have halt1 : altImage C h1 = Submodule.span (ZMod 2) {altMatrix g₀} := by
    apply le_antisymm
    · intro M hM
      rcases (mem_altImage_iff C h1).mp hM with ⟨f, hfw, _, rfl⟩
      rcases mem_wireSub_succ_decomp C h1 hfw with ⟨u, α, hu, rfl⟩
      rcases (mem_wireSub_zero_iff_affine C).mp hu with ⟨ℓu, rfl⟩
      rw [altMatrix_add, ℓu.altMatrix_eq_zero, zero_add]
      change altMatrix (fun x => α * g₀ x) ∈ _
      rw [altMatrix_smul]
      exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (mem_altImage_iff C h1).mpr ⟨g₀, gateVal_mem_wireSub_succ C h1, hg₀_Q, rfl⟩
  have hfr1 : Module.finrank (ZMod 2) (altImage C h1) = 1 := by
    rw [halt1]
    exact finrank_span_singleton hg₀_ne
  exact ⟨hg₀_eq, hg₀_Q, hg₀_alt, hg₀_ne, hg₀_rk, hw1_rm2, halt1, hfr1⟩

/-- Linear map sending `c : Fin m → ZMod 2` to `altMatrix (fun x => ∑ o, c o * F x o)`. -/
def outAltLin {I : Type} [DecidableEq I] {m : ℕ}
    (F : (I → ZMod 2) → (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] Matrix I I (ZMod 2) where
  toFun c := altMatrix (fun x => ∑ o : Fin m, c o * F x o)
  map_add' c₁ c₂ := by
    have hfn : (fun x => ∑ o : Fin m, (c₁ + c₂) o * F x o) =
        (fun x => ∑ o : Fin m, c₁ o * F x o) + (fun x => ∑ o : Fin m, c₂ o * F x o) := by
      funext x
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hfn, altMatrix_add]
  map_smul' r c := by
    have hfn : (fun x => ∑ o : Fin m, (r • c) o * F x o) =
        fun x => r * ∑ o : Fin m, c o * F x o := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hfn, altMatrix_smul, RingHom.id_apply]

lemma outAltLin_range_le_altImage {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (C : XorAndCircuit I (Fin m)) (F : (I → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsQuadraticMap F) (hComp : C.Computes F) :
    LinearMap.range (outAltLin F) ≤ altImage C (le_rfl : C.numGates ≤ C.numGates) := by
  rintro _ ⟨c, rfl⟩
  rw [mem_altImage_iff]
  refine ⟨fun x => ∑ o : Fin m, c o * F x o, ?_, ?_, rfl⟩
  · have hmem_o : ∀ o : Fin m, (fun x => F x o) ∈ wireSub C (le_rfl : C.numGates ≤ C.numGates) := by
      intro o
      rw [mem_wireSub_iff]
      exact ⟨C.outComb o, fun x => hComp x o⟩
    have hfn : (fun x => ∑ o : Fin m, c o * F x o) =
        ∑ o : Fin m, c o • (fun x => F x o) := by
      funext x; simp [Finset.sum_apply]
    rw [hfn]
    exact Submodule.sum_mem _ fun o _ => (wireSub C le_rfl).smul_mem (c o) (hmem_o o)
  · exact isQuadraticFn_sum Finset.univ _ fun o _ => isQuadraticFn_smul (c o) (hF o)

lemma finrank_outAltLin_range {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (F : (I → ZMod 2) → (Fin m → ZMod 2))
    (hRank : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      4 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) :
    Module.finrank (ZMod 2) (LinearMap.range (outAltLin F)) = m := by
  have hinj : Function.Injective (outAltLin F) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hne
    have h4 := hRank c hne
    have h0 : outAltLin F c = 0 := hc
    dsimp [outAltLin] at h0
    rw [h0, Matrix.rank_zero] at h4
    omega
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-! ## Rank-`4` One-Defect Persistence (`Theorem 3AR.1(1)`) and One-Defect Normalization (`Lemma 3AR.1'`) -/

theorem one_defect_rank_four_persistence {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 1 ≤ m) (F : (I → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsQuadraticMap F)
    (hRank : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      4 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) :
    ¬ MCLe F m ∧ (MCLe F (m + 1) ↔ QMCLe F (m + 1)) := by
  let T := LinearMap.range (outAltLin F)
  have hfrT : Module.finrank (ZMod 2) T = m := finrank_outAltLin_range F hRank
  have hcore : ∀ {s₀ : ℕ} (hMC : MCLe F s₀),
      ∃ C : XorAndCircuit I (Fin m),
        1 ≤ C.numGates ∧
        C.numGates ≤ s₀ ∧
        C.Computes F ∧
        m + 1 ≤ Module.finrank (ZMod 2) (altImage C (le_rfl : C.numGates ≤ C.numGates)) ∧
        m + 1 ≤ C.numGates := by
    intro s₀ hMC
    rcases exists_minimal_circuit_of_MCLe hMC with ⟨C, hC_le, hComp, _, hNonred⟩
    have hT_le : T ≤ altImage C (le_rfl : C.numGates ≤ C.numGates) :=
      outAltLin_range_le_altImage C F hF hComp
    have h1 : 1 ≤ C.numGates := by
      by_contra h0
      have hz : C.numGates = 0 := by omega
      have hle_fr : Module.finrank (ZMod 2) T ≤ C.numGates :=
        (Submodule.finrank_mono hT_le).trans (finrank_altImage_le C le_rfl)
      omega
    obtain ⟨_, _, _, hw₁_ne, hw₁_rk, _, _, _⟩ :=
      gateZero_quadratic_and_wedge C h1 (hNonred ⟨0, h1⟩)
    let w₁ := altMatrix (fun x => C.gateVal x ⟨0, h1⟩)
    have hw₁_mem : w₁ ∈ altImage C (le_rfl : C.numGates ≤ C.numGates) :=
      altImage_mono C h1 le_rfl h1
        ((mem_altImage_iff C h1).mpr
          ⟨fun x => C.gateVal x ⟨0, h1⟩, gateVal_mem_wireSub_succ C h1,
            (gateZero_quadratic_and_wedge C h1 (hNonred ⟨0, h1⟩)).2.1, rfl⟩)
    have hw₁_not_T : w₁ ∉ T := by
      rintro ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro h0; subst h0; simp at hc; exact hw₁_ne hc.symm
      have h4 : 4 ≤ (outAltLin F c).rank := hRank c hc_ne
      rw [hc] at h4
      have : w₁.rank ≤ 2 := hw₁_rk
      omega
    let Sw₁ := Submodule.span (ZMod 2) ({w₁} : Set (Matrix I I (ZMod 2)))
    have hinf_bot : T ⊓ Sw₁ = ⊥ := by
      rw [eq_bot_iff]
      intro M hM
      rcases hM with ⟨hMT, hMS⟩
      change M ∈ Sw₁ at hMS
      rw [Submodule.mem_span_singleton] at hMS
      rcases hMS with ⟨α, rfl⟩
      rcases zmod2_eq_zero_or_one α with rfl | rfl
      · simp
      · exfalso; apply hw₁_not_T; simpa using hMT
    have hfr_sup : Module.finrank (ZMod 2) ↥(T ⊔ Sw₁) = m + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq T Sw₁
      rw [hinf_bot, finrank_bot, add_zero, hfrT,
        show Module.finrank (ZMod 2) Sw₁ = 1 from finrank_span_singleton hw₁_ne] at h
      exact h
    have hsup_le : T ⊔ Sw₁ ≤ altImage C le_rfl :=
      sup_le hT_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem))
    have hm1_fr : m + 1 ≤ Module.finrank (ZMod 2) (altImage C le_rfl) :=
      hfr_sup ▸ Submodule.finrank_mono hsup_le
    have hm1_num : m + 1 ≤ C.numGates := hm1_fr.trans (finrank_altImage_le C le_rfl)
    exact ⟨C, h1, hC_le, hComp, hm1_fr, hm1_num⟩
  refine ⟨?_, ?_⟩
  · intro hMCm
    rcases hcore hMCm with ⟨C, _, hC_le, _, _, hm1_num⟩
    omega
  · constructor
    · intro hMCm1
      rcases hcore hMCm1 with ⟨C, _, hC_le, hComp, hm1_fr, hm1_num⟩
      have hC_eq : C.numGates = m + 1 := by omega
      have hfr_le : Module.finrank (ZMod 2) (altImage C le_rfl) ≤ C.numGates :=
        finrank_altImage_le C le_rfl
      have hfr_full : Module.finrank (ZMod 2) (altImage C le_rfl) = C.numGates := by omega
      have hgatesQ := all_gates_quadratic_of_finrank_altImage_eq C hfr_full
      rcases wire_flag_quadratic_circuit C hgatesQ with ⟨C', hC'Q, hC'num, hC'ev⟩
      exact ⟨C', hC'Q, by omega, fun x o => (hC'ev x o).trans (hComp x o)⟩
    · rintro ⟨C, _, hle, hComp⟩
      exact ⟨C, hle, hComp⟩

lemma zmod2_norm_01 (a b g σ : ZMod 2) :
    a * (b + g) + σ * g = (a + σ) * (g + b) + σ * b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one σ with rfl | rfl <;> decide

lemma zmod2_norm_10 (a b g σ : ZMod 2) :
    (a + g) * b + σ * g = (b + σ) * (g + a) + σ * a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one σ with rfl | rfl <;> decide

lemma zmod2_norm_11 (a b g σ : ZMod 2) :
    (a + g) * (b + g) + σ * g = (a + b + 1 + σ) * (g + a) + σ * a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one σ with rfl | rfl <;> decide

/-- One-Defect Feedback Normalization (`Lemma 3AR.1'`): if `A` is an `𝔽₂`-linear subspace of
`(I → ZMod 2) → ZMod 2` containing the constant `1`, and `F₁, F₂ ∈ A + ⟨g⟩` satisfy
`(fun x => F₁ x * F₂ x) + T₀ ∈ A + ⟨g⟩`, then either `(f * h) + σ • g + T₀ ∈ A` for some
`f, h ∈ A` and `σ : ZMod 2`, or `(k * (g + C₀)) + T₀ ∈ A` for some `k, C₀ ∈ A`. -/
lemma one_defect_feedback_normalization {I : Type}
    (A : Submodule (ZMod 2) ((I → ZMod 2) → ZMod 2))
    (h1A : (fun _ : I → ZMod 2 => (1 : ZMod 2)) ∈ A)
    {g F₁ F₂ T₀ : (I → ZMod 2) → ZMod 2}
    {f₁ f₂ v : (I → ZMod 2) → ZMod 2} {α β σ : ZMod 2}
    (hf₁ : f₁ ∈ A) (hf₂ : f₂ ∈ A) (hv : v ∈ A)
    (hF₁ : F₁ = f₁ + α • g) (hF₂ : F₂ = f₂ + β • g)
    (hrel : (fun x => F₁ x * F₂ x) + T₀ = v + σ • g) :
    (∃ (f h : (I → ZMod 2) → ZMod 2) (σ' : ZMod 2),
      f ∈ A ∧ h ∈ A ∧ ((fun x => f x * h x) + σ' • g + T₀) ∈ A) ∨
    (∃ k C₀ : (I → ZMod 2) → ZMod 2,
      k ∈ A ∧ C₀ ∈ A ∧ ((fun x => k x * (g x + C₀ x)) + T₀) ∈ A) := by
  have hconstA : ∀ c : ZMod 2, (fun _ : I → ZMod 2 => c) ∈ A := fun c => by
    have : (fun _ : I → ZMod 2 => c) = c • (fun _ : I → ZMod 2 => (1 : ZMod 2)) := by
      funext _; simp
    rw [this]; exact A.smul_mem c h1A
  have hpt : ∀ x, F₁ x * F₂ x + σ * g x + T₀ x = v x := by
    intro x
    have hx := congrFun hrel x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    calc
      F₁ x * F₂ x + σ * g x + T₀ x = (F₁ x * F₂ x + T₀ x) + σ * g x := by ring
      _ = (v x + σ * g x) + σ * g x := by rw [hx]
      _ = v x + (σ * g x + σ * g x) := by ring
      _ = v x := by rw [zmod2_add_self, add_zero]
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one β with rfl | rfl
  · left
    refine ⟨f₁, f₂, σ, hf₁, hf₂, ?_⟩
    have hEq : (fun x => f₁ x * f₂ x) + σ • g + T₀ = v := by
      funext x
      have hx := hpt x
      simpa [hF₁, hF₂] using hx
    rw [hEq]; exact hv
  · right
    let cσ : (I → ZMod 2) → ZMod 2 := fun _ => σ
    refine ⟨f₁ + cσ, f₂, A.add_mem hf₁ (hconstA σ), hf₂, ?_⟩
    have hEq : (fun x => (f₁ + cσ) x * (g x + f₂ x)) + T₀ = v + σ • f₂ := by
      funext x
      have hx := hpt x
      simp only [hF₁, hF₂, zero_smul, add_zero, one_smul, Pi.add_apply] at hx
      simp only [cσ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid := zmod2_norm_01 (f₁ x) (f₂ x) (g x) σ
      calc
        (f₁ x + σ) * (g x + f₂ x) + T₀ x
          = ((f₁ x + σ) * (g x + f₂ x) + σ * f₂ x + T₀ x) + σ * f₂ x := by
              have hself : σ * f₂ x + σ * f₂ x = 0 := zmod2_add_self _
              calc
                (f₁ x + σ) * (g x + f₂ x) + T₀ x
                  = (f₁ x + σ) * (g x + f₂ x) + T₀ x + (σ * f₂ x + σ * f₂ x) := by
                      rw [hself, add_zero]
                _ = ((f₁ x + σ) * (g x + f₂ x) + σ * f₂ x + T₀ x) + σ * f₂ x := by ring
        _ = (f₁ x * (f₂ x + g x) + σ * g x + T₀ x) + σ * f₂ x := by rw [← hid]
        _ = v x + σ * f₂ x := by rw [hx]
    rw [hEq]; exact A.add_mem hv (A.smul_mem σ hf₂)
  · right
    let cσ : (I → ZMod 2) → ZMod 2 := fun _ => σ
    refine ⟨f₂ + cσ, f₁, A.add_mem hf₂ (hconstA σ), hf₁, ?_⟩
    have hEq : (fun x => (f₂ + cσ) x * (g x + f₁ x)) + T₀ = v + σ • f₁ := by
      funext x
      have hx := hpt x
      simp only [hF₁, hF₂, zero_smul, add_zero, one_smul, Pi.add_apply] at hx
      simp only [cσ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid := zmod2_norm_10 (f₁ x) (f₂ x) (g x) σ
      calc
        (f₂ x + σ) * (g x + f₁ x) + T₀ x
          = ((f₂ x + σ) * (g x + f₁ x) + σ * f₁ x + T₀ x) + σ * f₁ x := by
              have hself : σ * f₁ x + σ * f₁ x = 0 := zmod2_add_self _
              calc
                (f₂ x + σ) * (g x + f₁ x) + T₀ x
                  = (f₂ x + σ) * (g x + f₁ x) + T₀ x + (σ * f₁ x + σ * f₁ x) := by
                      rw [hself, add_zero]
                _ = ((f₂ x + σ) * (g x + f₁ x) + σ * f₁ x + T₀ x) + σ * f₁ x := by ring
        _ = ((f₁ x + g x) * f₂ x + σ * g x + T₀ x) + σ * f₁ x := by rw [← hid]
        _ = v x + σ * f₁ x := by rw [hx]
    rw [hEq]; exact A.add_mem hv (A.smul_mem σ hf₁)
  · right
    let c1 : (I → ZMod 2) → ZMod 2 := fun _ => 1
    let cσ : (I → ZMod 2) → ZMod 2 := fun _ => σ
    refine ⟨f₁ + f₂ + c1 + cσ, f₁,
      A.add_mem (A.add_mem (A.add_mem hf₁ hf₂) h1A) (hconstA σ), hf₁, ?_⟩
    have hEq :
        (fun x => (f₁ + f₂ + c1 + cσ) x * (g x + f₁ x)) + T₀ =
          v + σ • f₁ := by
      funext x
      have hx := hpt x
      simp only [hF₁, hF₂, one_smul, Pi.add_apply] at hx
      simp only [c1, cσ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hid := zmod2_norm_11 (f₁ x) (f₂ x) (g x) σ
      have hself : σ * f₁ x + σ * f₁ x = 0 := zmod2_add_self _
      calc
        (f₁ x + f₂ x + 1 + σ) * (g x + f₁ x) + T₀ x
          = ((f₁ x + f₂ x + 1 + σ) * (g x + f₁ x) + σ * f₁ x + T₀ x) + σ * f₁ x := by
              calc
                (f₁ x + f₂ x + 1 + σ) * (g x + f₁ x) + T₀ x
                  = (f₁ x + f₂ x + 1 + σ) * (g x + f₁ x) + T₀ x +
                      (σ * f₁ x + σ * f₁ x) := by rw [hself, add_zero]
                _ = ((f₁ x + f₂ x + 1 + σ) * (g x + f₁ x) + σ * f₁ x + T₀ x) +
                      σ * f₁ x := by ring
        _ = ((f₁ x + g x) * (f₂ x + g x) + σ * g x + T₀ x) + σ * f₁ x := by rw [← hid]
        _ = v x + σ * f₁ x := by rw [hx]
    rw [hEq]
    exact A.add_mem hv (A.smul_mem σ hf₁)

/-! ## Cubic Seed Normal Form, Type-L1 Rank-`4` Collapse, and Type-F Slice Exclusion -/

lemma altMatrix_smul_fn {I : Type} [DecidableEq I] (c : ZMod 2) (f : (I → ZMod 2) → ZMod 2) :
    altMatrix (c • f) = c • altMatrix f :=
  altMatrix_smul c f

lemma zmod2_prod_11_clean (L₁ L₂ w : ZMod 2) :
    (L₁ + w) * (L₂ + w) = L₁ * (L₁ + L₂ + 1) + w * (L₁ + L₂ + 1) := by
  rcases zmod2_eq_zero_or_one L₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one L₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one w with rfl | rfl <;> decide

lemma zmod2_xy_mul_x (z0 z1 : ZMod 2) : (z0 * z1) * z0 = z0 * z1 := by
  rcases zmod2_eq_zero_or_one z0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;> decide

lemma zmod2_xy_mul_y (z0 z1 : ZMod 2) : (z0 * z1) * z1 = z0 * z1 := by
  rcases zmod2_eq_zero_or_one z0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z1 with rfl | rfl <;> decide

/-- Expand `(z₀ * z₁) * b.eval z` on `Fin (M + 2) → ZMod 2` using `z₀² = z₀` and `z₁² = z₁`. -/
lemma prod_z01_mul_affineForm {M : ℕ} (b : AffineForm (Fin (M + 2)))
    (z : Fin (M + 2) → ZMod 2) :
    (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * b.eval z =
      (b.const + b.lin ⟨0, by omega⟩ + b.lin ⟨1, by omega⟩) *
        (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) +
      (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
        ∑ k : Fin M, b.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩ := by
  unfold AffineForm.eval
  let e2 := finTwoAddEquiv M
  rw [← Equiv.sum_comp e2 (fun i => b.lin i * z i)]
  simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
    finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
  have hx : (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨0, by omega⟩ * z ⟨0, by omega⟩) =
      b.lin ⟨0, by omega⟩ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by
    calc
      (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨0, by omega⟩ * z ⟨0, by omega⟩)
        = b.lin ⟨0, by omega⟩ * ((z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * z ⟨0, by omega⟩) := by ring
      _ = b.lin ⟨0, by omega⟩ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by rw [zmod2_xy_mul_x]
  have hy : (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨1, by omega⟩ * z ⟨1, by omega⟩) =
      b.lin ⟨1, by omega⟩ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by
    calc
      (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨1, by omega⟩ * z ⟨1, by omega⟩)
        = b.lin ⟨1, by omega⟩ * ((z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * z ⟨1, by omega⟩) := by ring
      _ = b.lin ⟨1, by omega⟩ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by rw [zmod2_xy_mul_y]
  calc
    (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
        (b.const +
          (b.lin ⟨0, by omega⟩ * z ⟨0, by omega⟩ + b.lin ⟨1, by omega⟩ * z ⟨1, by omega⟩ +
            ∑ x : Fin M, b.lin ⟨x.1 + 2, by omega⟩ * z ⟨x.1 + 2, by omega⟩))
      = (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * b.const +
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨0, by omega⟩ * z ⟨0, by omega⟩) +
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (b.lin ⟨1, by omega⟩ * z ⟨1, by omega⟩) +
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
            ∑ x : Fin M, b.lin ⟨x.1 + 2, by omega⟩ * z ⟨x.1 + 2, by omega⟩ := by ring
    _ = (b.const + b.lin ⟨0, by omega⟩ + b.lin ⟨1, by omega⟩) *
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) +
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
            ∑ k : Fin M, b.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩ := by
          rw [hx, hy]; ring

/-- Cubic Seed Normal Form (`Step B.2`): any non-quadratic product of two wires of the form
`ℓᵢ.eval z + αᵢ * (z₀ * z₁)` on `Fin (M + 2)` expands into `a.eval z * b.eval z +
γ * (z₀ * z₁) + (z₀ * z₁) * ∑_{k < M} b.lin(k + 2) * z(k + 2)`. -/
lemma cubic_seed_normal_form {M : ℕ}
    (ℓ₁ ℓ₂ : AffineForm (Fin (M + 2))) (α₁ α₂ : ZMod 2)
    (hnotQ : ¬ IsQuadraticFn (fun z : Fin (M + 2) → ZMod 2 =>
      (ℓ₁.eval z + α₁ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
      (ℓ₂.eval z + α₂ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)))) :
    ∃ (a b : AffineForm (Fin (M + 2))) (γ : ZMod 2),
      ∀ z : Fin (M + 2) → ZMod 2,
        (ℓ₁.eval z + α₁ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
          (ℓ₂.eval z + α₂ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) =
        a.eval z * b.eval z + γ * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) +
          (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
            ∑ k : Fin M, b.lin ⟨k.1 + 2, by omega⟩ * z ⟨k.1 + 2, by omega⟩ := by
  rcases zmod2_eq_zero_or_one α₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one α₂ with rfl | rfl
  · exfalso
    apply hnotQ
    have hEq : (fun z : Fin (M + 2) → ZMod 2 =>
        (ℓ₁.eval z + 0 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
        (ℓ₂.eval z + 0 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩))) =
        fun z => ℓ₁.eval z * ℓ₂.eval z := by
      funext z; ring
    rw [hEq]; exact isQuadraticFn_mul_affine ℓ₁ ℓ₂
  · refine ⟨ℓ₂, ℓ₁, ℓ₁.const + ℓ₁.lin ⟨0, by omega⟩ + ℓ₁.lin ⟨1, by omega⟩, fun z => ?_⟩
    have hexp := prod_z01_mul_affineForm ℓ₁ z
    calc
      (ℓ₁.eval z + 0 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
          (ℓ₂.eval z + 1 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩))
        = ℓ₂.eval z * ℓ₁.eval z + (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * ℓ₁.eval z := by ring
      _ = _ := by rw [hexp]; ring
  · refine ⟨ℓ₁, ℓ₂, ℓ₂.const + ℓ₂.lin ⟨0, by omega⟩ + ℓ₂.lin ⟨1, by omega⟩, fun z => ?_⟩
    have hexp := prod_z01_mul_affineForm ℓ₂ z
    calc
      (ℓ₁.eval z + 1 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
          (ℓ₂.eval z + 0 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩))
        = ℓ₁.eval z * ℓ₂.eval z + (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * ℓ₂.eval z := by ring
      _ = _ := by rw [hexp]; ring
  · let b : AffineForm (Fin (M + 2)) :=
      { const := ℓ₁.const + ℓ₂.const + 1, lin := ℓ₁.lin + ℓ₂.lin }
    have hb_ev : ∀ z, b.eval z = ℓ₁.eval z + ℓ₂.eval z + 1 := by
      intro z
      unfold AffineForm.eval
      dsimp [b]
      simp only [add_mul, Finset.sum_add_distrib]
      ring
    refine ⟨ℓ₁, b, b.const + b.lin ⟨0, by omega⟩ + b.lin ⟨1, by omega⟩, fun z => ?_⟩
    have hexp := prod_z01_mul_affineForm b z
    have hid := zmod2_prod_11_clean (ℓ₁.eval z) (ℓ₂.eval z) (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)
    calc
      (ℓ₁.eval z + 1 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩)) *
          (ℓ₂.eval z + 1 * (z ⟨0, by omega⟩ * z ⟨1, by omega⟩))
        = (ℓ₁.eval z + z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
            (ℓ₂.eval z + z ⟨0, by omega⟩ * z ⟨1, by omega⟩) := by ring
      _ = ℓ₁.eval z * (ℓ₁.eval z + ℓ₂.eval z + 1) +
            (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * (ℓ₁.eval z + ℓ₂.eval z + 1) := hid
      _ = ℓ₁.eval z * b.eval z + (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) * b.eval z := by
            rw [← hb_ev z]
      _ = _ := by rw [hexp]; ring

lemma cubic_tail_vanish_of_isQuadraticFn {M : ℕ} (c_y : Fin M → ZMod 2)
    (hQ : IsQuadraticFn (fun z : Fin (M + 2) → ZMod 2 =>
      (z ⟨0, by omega⟩ * z ⟨1, by omega⟩) *
        ∑ k : Fin M, c_y k * z ⟨k.1 + 2, by omega⟩)) :
    ∀ k : Fin M, c_y k = 0 := by
  intro k
  let idx0 : Fin (M + 2) := ⟨0, by omega⟩
  let idx1 : Fin (M + 2) := ⟨1, by omega⟩
  let ik : Fin (M + 2) := ⟨k.1 + 2, by omega⟩
  let e0 : Fin (M + 2) → ZMod 2 := Pi.single idx0 1
  let e1 : Fin (M + 2) → ZMod 2 := Pi.single idx1 1
  let ek : Fin (M + 2) → ZMod 2 := Pi.single ik 1
  let cub : (Fin (M + 2) → ZMod 2) → ZMod 2 := fun z =>
    (z idx0 * z idx1) * ∑ t : Fin M, c_y t * z ⟨t.1 + 2, by omega⟩
  have hsd := hQ ek e0 e1
  have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
  have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
  have hk0 : ik ≠ idx0 := fin_add_two_ne_idx0 M k
  have hk1 : ik ≠ idx1 := fin_add_two_ne_idx1 M k
  have hsd0 : secondDiff cub 0 e0 e1 = 0 := by
    unfold secondDiff
    have hy0 : ∀ z : Fin (M + 2) → ZMod 2,
        (∀ t : Fin M, z ⟨t.1 + 2, by omega⟩ = 0) → cub z = 0 := by
      intro z hz
      dsimp [cub]
      have hs : (∑ t : Fin M, c_y t * z ⟨t.1 + 2, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hz t, mul_zero]
      rw [hs, mul_zero]
    have h1 : cub (0 + e0 + e1) = 0 := hy0 _ fun t => by
      dsimp [e0, e1]
      rw [Pi.single_eq_of_ne (fin_add_two_ne_idx0 M t),
        Pi.single_eq_of_ne (fin_add_two_ne_idx1 M t)]
      ring
    have h2 : cub (0 + e0) = 0 := hy0 _ fun t => by
      dsimp [e0]
      rw [Pi.single_eq_of_ne (fin_add_two_ne_idx0 M t)]
      ring
    have h3 : cub (0 + e1) = 0 := hy0 _ fun t => by
      dsimp [e1]
      rw [Pi.single_eq_of_ne (fin_add_two_ne_idx1 M t)]
      ring
    have h4 : cub 0 = 0 := hy0 _ fun _ => rfl
    rw [h1, h2, h3, h4]; ring
  have hsdk : secondDiff cub ek e0 e1 = c_y k := by
    unfold secondDiff
    have h2 : cub (ek + e0) = 0 := by
      dsimp [cub, ek, e0]
      rw [Pi.single_eq_of_ne hk1.symm, Pi.single_eq_of_ne h10, add_zero, mul_zero, zero_mul]
    have h3 : cub (ek + e1) = 0 := by
      dsimp [cub, ek, e1]
      rw [Pi.single_eq_of_ne hk0.symm, Pi.single_eq_of_ne h01, add_zero, zero_mul, zero_mul]
    have h4 : cub ek = 0 := by
      dsimp [cub, ek]
      rw [Pi.single_eq_of_ne hk0.symm, zero_mul, zero_mul]
    have h1 : cub (ek + e0 + e1) = c_y k := by
      dsimp [cub, ek, e0, e1]
      rw [Pi.single_eq_of_ne hk0.symm, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne hk1.symm, Pi.single_eq_of_ne h10, Pi.single_eq_same]
      have hsum : (∑ t : Fin M, c_y t *
          ((Pi.single ik (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩ +
            (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩ +
            (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ⟨t.1 + 2, by omega⟩)) = c_y k := by
        rw [Fintype.sum_eq_single k]
        · change c_y k * ((Pi.single ik (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ik +
            (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ik +
            (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) ik) = c_y k
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
          ring
        · intro t htk
          have htik : (⟨t.1 + 2, by omega⟩ : Fin (M + 2)) ≠ ik := by
            intro hEq; apply htk; ext; have hval : t.1 + 2 = k.1 + 2 := congrArg Fin.val hEq; omega
          rw [Pi.single_eq_of_ne htik, Pi.single_eq_of_ne (fin_add_two_ne_idx0 M t),
            Pi.single_eq_of_ne (fin_add_two_ne_idx1 M t)]
          ring
      rw [hsum]; ring
    rw [h1, h2, h3, h4]; ring
  change secondDiff cub ek e0 e1 = secondDiff cub 0 e0 e1 at hsd
  rw [hsdk, hsd0] at hsd
  exact hsd

/-- Any `2`-form `a ∧ (c₀ e₀ + c₁ e₁) + η (e₀ ∧ e₁)` over `𝔽₂` collapses to a single rank-`≤ 2`
wedge `u ∧ v`. -/
lemma plane_wedge_plus_e01_eq_wedge {J : Type}
    (a e0 e1 : J → ZMod 2) (c₀ c₁ η : ZMod 2) :
    ∃ u v : J → ZMod 2,
      wedgeForm a (c₀ • e0 + c₁ • e1) + η • wedgeForm e0 e1 = wedgeForm u v := by
  rcases zmod2_eq_zero_or_one c₀ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl
  · refine ⟨η • e0, e1, ?_⟩
    ext p q
    rcases zmod2_eq_zero_or_one η with rfl | rfl <;> simp [wedgeForm]
  · refine ⟨a + η • e0, e1, ?_⟩
    ext p q
    rcases zmod2_eq_zero_or_one η with rfl | rfl
    · simp [wedgeForm]
    · simp [wedgeForm]; ring
  · refine ⟨e0, a + η • e1, ?_⟩
    ext p q
    rcases zmod2_eq_zero_or_one η with rfl | rfl
    · simp [wedgeForm]; ring
    · simp [wedgeForm]; ring
  · refine ⟨e0 + e1, a + η • e0, ?_⟩
    ext p q
    rcases zmod2_eq_zero_or_one η with rfl | rfl
    · simp [wedgeForm]; ring
    · simp only [Matrix.add_apply, one_smul, wedgeForm, Pi.add_apply]
      have hself : e0 p * e0 q + e0 p * e0 q = 0 := zmod2_add_self _
      calc
        a p * (e0 q + e1 q) + (e0 p + e1 p) * a q + (e0 p * e1 q + e1 p * e0 q)
          = a p * (e0 q + e1 q) + (e0 p + e1 p) * a q + (e0 p * e1 q + e1 p * e0 q) +
              (e0 p * e0 q + e0 p * e0 q) := by rw [hself, add_zero]
        _ = (e0 p + e1 p) * (a q + e0 q) + (a p + e0 p) * (e0 q + e1 q) := by ring

lemma card_ge_two_of_wedgeForm_ne_zero {I : Type} [Fintype I] [DecidableEq I]
    {a b : I → ZMod 2} (hw : wedgeForm a b ≠ 0) :
    2 ≤ Fintype.card I := by
  by_contra hlt
  have hle1 : Fintype.card I ≤ 1 := by omega
  have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hle1
  apply hw
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  dsimp [wedgeForm]
  rw [mul_comm (b i), zmod2_add_self]

lemma mem_wireSub_one_form {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (h1 : 1 ≤ C.numGates)
    {u : (I → ZMod 2) → ZMod 2} (hu : u ∈ wireSub C h1) :
    ∃ (ℓ : AffineForm I) (α : ZMod 2),
      ∀ x : I → ZMod 2, u x = ℓ.eval x + α * C.gateVal x ⟨0, h1⟩ := by
  rcases mem_wireSub_succ_decomp C h1 hu with ⟨u₀, α, hu₀, rfl⟩
  rcases (mem_wireSub_zero_iff_affine C).mp hu₀ with ⟨ℓ, rfl⟩
  exact ⟨ℓ, α, fun _ => rfl⟩

/-- Subcase B.3b (Type L1): if `g₁ = L₁ * R₁` (`L₁, R₁ ∈ wireSub C h1`, `¬ IsQuadraticFn g₁`) and
`f, h ∈ wireSub C h1` satisfy `(f * h) + g₁ + Fstar ∈ wireSub C h1` with `IsQuadraticFn Fstar`,
then `(altMatrix Fstar + ε • altMatrix g₀).rank ≤ 4` for every `ε : ZMod 2`. -/
lemma type_L1_rank_le_four {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) (h2 : 2 ≤ C.numGates)
    (hNonred0 : (fun x => C.gateVal x ⟨0, by omega⟩) ∉ wireSub C (Nat.zero_le C.numGates))
    (hg₁_notQ : ¬ IsQuadraticFn (fun x => C.gateVal x ⟨1, h2⟩))
    {f h Fstar : (I → ZMod 2) → ZMod 2}
    (hf : f ∈ wireSub C (by omega : 1 ≤ C.numGates))
    (hh : h ∈ wireSub C (by omega : 1 ≤ C.numGates))
    (hFQ : IsQuadraticFn Fstar)
    (hrel : ((fun x => f x * h x) + (fun x => C.gateVal x ⟨1, h2⟩) + Fstar) ∈
      wireSub C (by omega : 1 ≤ C.numGates)) :
    ∀ ε : ZMod 2,
      (altMatrix Fstar + ε • altMatrix (fun x => C.gateVal x ⟨0, by omega⟩)).rank ≤ 4 := by
  let h1 : 1 ≤ C.numGates := by omega
  let g₀ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨0, h1⟩
  let g₁ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨1, h2⟩
  obtain ⟨hg₀_prod, hg₀_Q, hg₀_alt, hw₁_ne, _, hw1_rm2, _, _⟩ :=
    gateZero_quadratic_and_wedge C h1 hNonred0
  let ℓL₀ : AffineForm I := { const := (C.leftIn ⟨0, h1⟩).const, lin := (C.leftIn ⟨0, h1⟩).inCoeff }
  let ℓR₀ : AffineForm I := { const := (C.rightIn ⟨0, h1⟩).const, lin := (C.rightIn ⟨0, h1⟩).inCoeff }
  have hN2 : 2 ≤ Fintype.card I := card_ge_two_of_wedgeForm_ne_zero (hg₀_alt ▸ hw₁_ne)
  let N := Fintype.card I
  let M := N - 2
  have hMN : M + 2 = N := by omega
  let Φ₀ : AffEquiv (Fin (M + 2)) I :=
    (AffEquiv.ofIndexEquiv (finCongr hMN)).trans (AffEquiv.ofIndexEquiv (Fintype.equivFin I).symm)
  rcases ℓL₀.comp_affEquiv Φ₀ with ⟨ℓL₀', hℓL₀'⟩
  rcases ℓR₀.comp_affEquiv Φ₀ with ⟨ℓR₀', hℓR₀'⟩
  have hw' : wedgeForm ℓL₀'.lin ℓR₀'.lin ≠ 0 := by
    have hcomp_alt : altMatrix (g₀ ∘ Φ₀.toFun) = wedgeForm ℓL₀'.lin ℓR₀'.lin := by
      have hfn : g₀ ∘ Φ₀.toFun = fun z => ℓL₀'.eval z * ℓR₀'.eval z := by
        funext z
        change (fun x => C.gateVal x ⟨0, h1⟩) (Φ₀.toFun z) = _
        rw [hg₀_prod (Φ₀.toFun z), ← hℓL₀' z, ← hℓR₀' z]
      rw [hfn, altMatrix_mul_affine]
    intro h0
    rw [h0] at hcomp_alt
    have haff0 := eq_affineForm_of_altMatrix_eq_zero (isQuadraticFn_comp_affEquiv Φ₀ hg₀_Q) hcomp_alt
    let ℓ0 : AffineForm (Fin (M + 2)) :=
      { const := (g₀ ∘ Φ₀.toFun) 0
        lin := fun i => (g₀ ∘ Φ₀.toFun) (Pi.single i 1) + (g₀ ∘ Φ₀.toFun) 0 }
    rcases ℓ0.comp_affEquiv Φ₀.symm with ⟨ℓ0', hℓ0'⟩
    have hg₀_aff : g₀ = ℓ0'.eval := by
      funext x
      rw [hℓ0' x, ← haff0 (Φ₀.symm.toFun x)]
      dsimp [Function.comp_apply]
      rw [Φ₀.symm_toFun]
    have hM0 : altMatrix g₀ = 0 := by rw [hg₀_aff]; exact ℓ0'.altMatrix_eq_zero
    exact hw₁_ne hM0
  have hℓL₀'_ne : ℓL₀'.lin ≠ 0 := fun h0 => hw' (by rw [h0]; ext a b; simp [wedgeForm])
  have hℓR₀'_ne : ℓR₀'.lin ≠ 0 := fun h0 => hw' (by rw [h0]; ext a b; simp [wedgeForm])
  have hℓLR'_ne : ℓL₀'.lin ≠ ℓR₀'.lin := fun hEq =>
    hw' (by rw [hEq]; ext a b; simp [wedgeForm, zmod2_add_self])
  rcases exists_affEquiv_pair_coords ℓL₀' ℓR₀' hℓL₀'_ne hℓR₀'_ne hℓLR'_ne with ⟨Ψ, hΨ⟩
  let Φ : AffEquiv (Fin (M + 2)) I := Ψ.trans Φ₀
  let idx0 : Fin (M + 2) := ⟨0, by omega⟩
  let idx1 : Fin (M + 2) := ⟨1, by omega⟩
  have hg₀_Φ : ∀ z : Fin (M + 2) → ZMod 2, C.gateVal (Φ.toFun z) ⟨0, h1⟩ = z idx0 * z idx1 := by
    intro z
    dsimp [Φ]
    rw [AffEquiv.trans_toFun]
    exact (hg₀_prod (Φ₀.toFun (Ψ.toFun z))).trans
      (by rw [← hℓL₀', ← hℓR₀', (hΨ z).1, (hΨ z).2])
  have hwire1_Φ : ∀ {u : (I → ZMod 2) → ZMod 2}, u ∈ wireSub C h1 →
      ∃ (ℓ : AffineForm (Fin (M + 2))) (α : ZMod 2),
        ∀ z, u (Φ.toFun z) = ℓ.eval z + α * (z idx0 * z idx1) := by
    intro u hu
    rcases mem_wireSub_one_form C h1 hu with ⟨ℓu, α, hu_eq⟩
    rcases ℓu.comp_affEquiv Φ with ⟨ℓ, hℓ⟩
    exact ⟨ℓ, α, fun z => by rw [hu_eq (Φ.toFun z), ← hℓ z, hg₀_Φ z]⟩
  let L₁ : (I → ZMod 2) → ZMod 2 := fun x =>
    (C.leftIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
  let R₁ : (I → ZMod 2) → ZMod 2 := fun x =>
    (C.rightIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
  have hL₁_mem : L₁ ∈ wireSub C h1 := leftIn_mem_wireSub C h2
  have hR₁_mem : R₁ ∈ wireSub C h1 := rightIn_mem_wireSub C h2
  have hg₁_prod : ∀ x, g₁ x = L₁ x * R₁ x := fun x => C.gateVal_eq x ⟨1, h2⟩
  rcases hwire1_Φ hL₁_mem with ⟨ℓL₁, αL₁, hL₁_Φ⟩
  rcases hwire1_Φ hR₁_mem with ⟨ℓR₁, αR₁, hR₁_Φ⟩
  rcases hwire1_Φ hf with ⟨ℓf, αf, hf_Φ⟩
  rcases hwire1_Φ hh with ⟨ℓh, αh, hh_Φ⟩
  rcases hwire1_Φ hrel with ⟨ℓv, αv, hv_Φ⟩
  have hg₁Φ_notQ : ¬ IsQuadraticFn (fun z : Fin (M + 2) → ZMod 2 =>
      (ℓL₁.eval z + αL₁ * (z idx0 * z idx1)) * (ℓR₁.eval z + αR₁ * (z idx0 * z idx1))) := by
    intro hQ
    apply hg₁_notQ
    have hfn : g₁ = (fun z => (ℓL₁.eval z + αL₁ * (z idx0 * z idx1)) *
        (ℓR₁.eval z + αR₁ * (z idx0 * z idx1))) ∘ Φ.symm.toFun := by
      funext x
      dsimp only [Function.comp_apply]
      rw [← hL₁_Φ, ← hR₁_Φ, Φ.symm_toFun, hg₁_prod]
    change IsQuadraticFn g₁
    rw [hfn]
    exact isQuadraticFn_comp_affEquiv Φ.symm hQ
  have hsum_Q : IsQuadraticFn ((fun x => f x * h x) + g₁) := by
    have hvQ : IsQuadraticFn ((fun x => f x * h x) + g₁ + Fstar) := hw1_rm2 hrel
    have hEq : (fun x => f x * h x) + g₁ = ((fun x => f x * h x) + g₁ + Fstar) + Fstar := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    rw [hEq]; exact isQuadraticFn_add hvQ hFQ
  have hp₃_notQ : ¬ IsQuadraticFn (fun z : Fin (M + 2) → ZMod 2 =>
      (ℓf.eval z + αf * (z idx0 * z idx1)) * (ℓh.eval z + αh * (z idx0 * z idx1))) := by
    intro hQ
    have hp_I : IsQuadraticFn (fun x => f x * h x) := by
      have hfn : (fun x => f x * h x) = (fun z => (ℓf.eval z + αf * (z idx0 * z idx1)) *
          (ℓh.eval z + αh * (z idx0 * z idx1))) ∘ Φ.symm.toFun := by
        funext x; dsimp only [Function.comp_apply]
        rw [← hf_Φ, ← hh_Φ, Φ.symm_toFun]
      rw [hfn]; exact isQuadraticFn_comp_affEquiv Φ.symm hQ
    apply hg₁_notQ
    change IsQuadraticFn g₁
    have hg_eq : g₁ = (fun x => f x * h x) + ((fun x => f x * h x) + g₁) := by
      funext x; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hg_eq]; exact isQuadraticFn_add hp_I hsum_Q
  rcases cubic_seed_normal_form ℓL₁ ℓR₁ αL₁ αR₁ hg₁Φ_notQ with ⟨a₀, b₀, γ₀, hg₁_norm⟩
  rcases cubic_seed_normal_form ℓf ℓh αf αh hp₃_notQ with ⟨a₁, b₁, γ₁, hp₃_norm⟩
  let z01_form : (Fin (M + 2) → ZMod 2) → ZMod 2 := fun z => z idx0 * z idx1
  have hz01_Q : IsQuadraticFn z01_form := by
    let p0 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx0 1 }
    let p1 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx1 1 }
    have hEq : z01_form = fun z => p0.eval z * p1.eval z := by
      funext z; dsimp [z01_form, p0, p1, AffineForm.eval]
      rw [zero_add, zero_add, Fintype.sum_eq_single idx0, Fintype.sum_eq_single idx1]
      · simp
      · intro i hi; rw [Pi.single_eq_of_ne hi, zero_mul]
      · intro i hi; rw [Pi.single_eq_of_ne hi, zero_mul]
    rw [hEq]; exact isQuadraticFn_mul_affine p0 p1
  have hz01_alt : altMatrix z01_form = wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) := by
    let p0 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx0 1 }
    let p1 : AffineForm (Fin (M + 2)) := { const := 0, lin := Pi.single idx1 1 }
    have hEq : z01_form = fun z => p0.eval z * p1.eval z := by
      funext z; dsimp [z01_form, p0, p1, AffineForm.eval]
      rw [zero_add, zero_add, Fintype.sum_eq_single idx0, Fintype.sum_eq_single idx1]
      · simp
      · intro i hi; rw [Pi.single_eq_of_ne hi, zero_mul]
      · intro i hi; rw [Pi.single_eq_of_ne hi, zero_mul]
    rw [hEq]; exact altMatrix_mul_affine p0 p1
  let Qbase : (Fin (M + 2) → ZMod 2) → ZMod 2 := fun z =>
    a₀.eval z * b₀.eval z + a₁.eval z * b₁.eval z + (γ₀ + γ₁) * z01_form z
  have hQbase_Q : IsQuadraticFn Qbase :=
    isQuadraticFn_add
      (isQuadraticFn_add (isQuadraticFn_mul_affine a₀ b₀) (isQuadraticFn_mul_affine a₁ b₁))
      (isQuadraticFn_smul (γ₀ + γ₁) hz01_Q)
  let c_y : Fin M → ZMod 2 := fun k =>
    b₀.lin ⟨k.1 + 2, by omega⟩ + b₁.lin ⟨k.1 + 2, by omega⟩
  let cubTail : (Fin (M + 2) → ZMod 2) → ZMod 2 := fun z =>
    (z idx0 * z idx1) * ∑ k : Fin M, c_y k * z ⟨k.1 + 2, by omega⟩
  have hsumΦ_eq : (((fun x => f x * h x) + g₁) ∘ Φ.toFun) = Qbase + cubTail := by
    funext z
    dsimp [Function.comp_apply, Qbase, cubTail, z01_form, c_y]
    rw [hg₁_prod (Φ.toFun z), hL₁_Φ z, hR₁_Φ z, hf_Φ z, hh_Φ z, hg₁_norm z, hp₃_norm z]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hcub_Q : IsQuadraticFn cubTail := by
    have h1Q : IsQuadraticFn (((fun x => f x * h x) + g₁) ∘ Φ.toFun) :=
      isQuadraticFn_comp_affEquiv Φ hsum_Q
    have hEq : cubTail = Qbase + (((fun x => f x * h x) + g₁) ∘ Φ.toFun) := by
      rw [hsumΦ_eq]; funext z; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hEq]; exact isQuadraticFn_add hQbase_Q h1Q
  have hcy0 : ∀ k : Fin M, c_y k = 0 := cubic_tail_vanish_of_isQuadraticFn c_y hcub_Q
  have hcub0 : cubTail = 0 := by
    funext z; dsimp [cubTail]
    have hs : (∑ k : Fin M, c_y k * z ⟨k.1 + 2, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hcy0 k, zero_mul]
    rw [hs, mul_zero]
  let c₀ : ZMod 2 := b₀.lin idx0 + b₁.lin idx0
  let c₁ : ZMod 2 := b₀.lin idx1 + b₁.lin idx1
  have hb₁_decomp : b₁.lin = b₀.lin + (c₀ • Pi.single idx0 1 + c₁ • Pi.single idx1 1) := by
    have h01 : idx0 ≠ idx1 := fin_idx0_ne_idx1 M
    have h10 : idx1 ≠ idx0 := fin_idx1_ne_idx0 M
    funext p
    rcases hp : (finTwoAddEquiv M).symm p with i | k
    · have hp' : p = finTwoAddEquiv M (Sum.inl i) := (finTwoAddEquiv M).symm_apply_eq.mp hp
      subst hp'
      fin_cases i
      · change b₁.lin (finTwoAddEquiv M (Sum.inl 0)) =
          b₀.lin (finTwoAddEquiv M (Sum.inl 0)) +
            (c₀ * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 0)) +
              c₁ * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 0)))
        rw [finTwoAddEquiv_inl_zero]
        change b₁.lin idx0 = b₀.lin idx0 +
          (c₀ * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx0 +
            c₁ * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx0)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h01]
        dsimp [c₀]
        rw [mul_one, mul_zero, add_zero, ← add_assoc, zmod2_add_self, zero_add]
      · change b₁.lin (finTwoAddEquiv M (Sum.inl 1)) =
          b₀.lin (finTwoAddEquiv M (Sum.inl 1)) +
            (c₀ * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 1)) +
              c₁ * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) (finTwoAddEquiv M (Sum.inl 1)))
        rw [finTwoAddEquiv_inl_one]
        change b₁.lin idx1 = b₀.lin idx1 +
          (c₀ * (Pi.single idx0 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx1 +
            c₁ * (Pi.single idx1 (1 : ZMod 2) : Fin (M + 2) → ZMod 2) idx1)
        rw [Pi.single_eq_of_ne h10, Pi.single_eq_same]
        dsimp [c₁]
        rw [mul_zero, mul_one, zero_add, ← add_assoc, zmod2_add_self, zero_add]
    · have hp' : p = finTwoAddEquiv M (Sum.inr k) := (finTwoAddEquiv M).symm_apply_eq.mp hp
      subst hp'
      rw [finTwoAddEquiv_inr]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hk0 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx0 := fin_add_two_ne_idx0 M k
      have hk1 : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) ≠ idx1 := fin_add_two_ne_idx1 M k
      rw [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1, mul_zero, mul_zero, add_zero, add_zero]
      have hck := hcy0 k
      dsimp [c_y] at hck
      have hadd0 : ∀ u v : ZMod 2, u + v = 0 → v = u := by decide
      exact hadd0 _ _ hck
  intro ε
  have hcomb_Q : IsQuadraticFn (Fstar + ε • g₀) :=
    isQuadraticFn_add hFQ (isQuadraticFn_smul ε hg₀_Q)
  have hcomb_alt : altMatrix Fstar + ε • altMatrix g₀ = altMatrix (Fstar + ε • g₀) := by
    rw [altMatrix_add]
    congr 1
    exact (altMatrix_smul ε g₀).symm
  rw [hcomb_alt, ← rank_altMatrix_comp_affEquiv Φ hcomb_Q]
  let η : ZMod 2 := γ₀ + γ₁ + αv + ε
  have hF_Φ_eq : ((Fstar + ε • g₀) ∘ Φ.toFun) =
      ℓv.eval + (fun z => a₀.eval z * b₀.eval z + a₁.eval z * b₁.eval z + η * z01_form z) := by
    funext z
    have hsum_z := congrFun hsumΦ_eq z
    rw [hcub0] at hsum_z
    have hv_z := hv_Φ z
    dsimp [Function.comp_apply, Qbase, z01_form, η, g₀] at hsum_z hv_z ⊢
    simp only [add_zero] at hsum_z hv_z ⊢
    rw [hg₀_Φ z]
    -- In ZMod 2: hv_z says f*h + g₁ + Fstar = ℓv + αv * z01, and hsum_z says f*h + g₁ = a₀*b₀ + a₁*b₁ + (γ₀+γ₁)*z01
    have h1_z : Fstar (Φ.toFun z) =
        (f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) + ℓv.eval z +
          αv * (z idx0 * z idx1) := by
      have hs : (f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) +
          (f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) = 0 := zmod2_add_self _
      calc
        Fstar (Φ.toFun z)
          = (f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) +
              ((f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) + Fstar (Φ.toFun z)) := by
              rw [← add_assoc, hs, zero_add]
        _ = (f (Φ.toFun z) * h (Φ.toFun z) + g₁ (Φ.toFun z)) + ℓv.eval z +
              αv * (z idx0 * z idx1) := by rw [hv_z]; ring
    rw [h1_z, hsum_z]
    ring
  rw [hF_Φ_eq, altMatrix_add, ℓv.altMatrix_eq_zero, zero_add]
  have halt_sum :
      altMatrix (fun z => a₀.eval z * b₀.eval z + a₁.eval z * b₁.eval z + η * z01_form z) =
        wedgeForm a₀.lin b₀.lin + wedgeForm a₁.lin b₁.lin +
          η • wedgeForm (Pi.single idx0 1) (Pi.single idx1 1) := by
    change altMatrix (((fun z => a₀.eval z * b₀.eval z) + (fun z => a₁.eval z * b₁.eval z)) +
      (fun z => η * z01_form z)) = _
    rw [altMatrix_add, altMatrix_add, altMatrix_mul_affine, altMatrix_mul_affine,
      altMatrix_smul, hz01_alt]
  rw [halt_sum, hb₁_decomp]
  have hsplit_w :
      wedgeForm a₀.lin b₀.lin +
        wedgeForm a₁.lin (b₀.lin + (c₀ • Pi.single idx0 1 + c₁ • Pi.single idx1 1)) =
      wedgeForm (a₀.lin + a₁.lin) b₀.lin +
        wedgeForm a₁.lin (c₀ • Pi.single idx0 1 + c₁ • Pi.single idx1 1) := by
    ext p q; simp [wedgeForm]; ring
  rw [hsplit_w, add_assoc]
  rcases plane_wedge_plus_e01_eq_wedge a₁.lin (Pi.single idx0 1) (Pi.single idx1 1) c₀ c₁ η with
    ⟨u_η, v_η, hplane⟩
  rw [hplane]
  calc
    (wedgeForm (a₀.lin + a₁.lin) b₀.lin + wedgeForm u_η v_η).rank
      ≤ (wedgeForm (a₀.lin + a₁.lin) b₀.lin).rank + (wedgeForm u_η v_η).rank :=
        matrix_rank_add_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add (rank_wedgeForm_le_two _ _) (rank_wedgeForm_le_two _ _)
    _ = 4 := rfl

/-- Over `𝔽₂`, two vectors `mL, mR : Fin M → ZMod 2` satisfying `mL ∧ mR = 0` both lie in `{0, v₀}`
for a single vector `v₀ : Fin M → ZMod 2`. -/
lemma zmod2_wedge_zero_collinear {M : ℕ} (mL mR : Fin M → ZMod 2)
    (hw0 : ∀ t₁ t₂ : Fin M, mL t₁ * mR t₂ + mR t₁ * mL t₂ = 0) :
    ∃ v₀ : Fin M → ZMod 2, (mL = 0 ∨ mL = v₀) ∧ (mR = 0 ∨ mR = v₀) := by
  by_cases hmL : mL = 0
  · exact ⟨mR, Or.inl hmL, Or.inr rfl⟩
  · refine ⟨mL, Or.inr rfl, ?_⟩
    have hex : ∃ t₁ : Fin M, mL t₁ = 1 := by
      by_contra hnone
      push Not at hnone
      apply hmL
      funext t
      rcases zmod2_eq_zero_or_one (mL t) with h0 | h1
      · exact h0
      · exact absurd h1 (hnone t)
    rcases hex with ⟨t₁, ht₁⟩
    rcases zmod2_eq_zero_or_one (mR t₁) with hr0 | hr1
    · left
      funext t
      have h := hw0 t₁ t
      rw [ht₁, hr0, one_mul, zero_mul, add_zero] at h
      exact h
    · right
      funext t
      have h := hw0 t₁ t
      rw [ht₁, hr1, one_mul, one_mul] at h
      have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hadd0 _ _ h

/-- Subcase B.3c (Type F): if `g₁ = L₁ * R₁` (`L₁, R₁ ∈ wireSub C h1`, `¬ IsQuadraticFn g₁`), and
`k, C₀ ∈ wireSub C h1` satisfy `(k * (g₁ + C₀)) + Fstar ∈ wireSub C h1` with `IsQuadraticFn Fstar`
and `Fstar ∉ wireSub C h1`, then `(altMatrix Fstar + ε • altMatrix g₀).rank ≤ 4` for every `ε`. -/
lemma type_F_rank_le_four {I O : Type} [Fintype I] [DecidableEq I]
    (C : XorAndCircuit I O) (h2 : 2 ≤ C.numGates)
    (hNonred0 : (fun x => C.gateVal x ⟨0, by omega⟩) ∉ wireSub C (Nat.zero_le C.numGates))
    (hg₁_notQ : ¬ IsQuadraticFn (fun x => C.gateVal x ⟨1, h2⟩))
    {k C₀ Fstar : (I → ZMod 2) → ZMod 2}
    (hk : k ∈ wireSub C (by omega : 1 ≤ C.numGates))
    (hC₀ : C₀ ∈ wireSub C (by omega : 1 ≤ C.numGates))
    (hFQ : IsQuadraticFn Fstar)
    (hFnw1 : Fstar ∉ wireSub C (by omega : 1 ≤ C.numGates))
    (hrel : ((fun x => k x * (C.gateVal x ⟨1, h2⟩ + C₀ x)) + Fstar) ∈
      wireSub C (by omega : 1 ≤ C.numGates)) :
    ∀ ε : ZMod 2,
      (altMatrix Fstar + ε • altMatrix (fun x => C.gateVal x ⟨0, by omega⟩)).rank ≤ 4 := by
  let h1 : 1 ≤ C.numGates := by omega
  let g₀ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨0, h1⟩
  let g₁ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨1, h2⟩
  let w₁ := altMatrix g₀
  obtain ⟨_, hg₀_Q, _, hw₁_ne, hw₁_rk, hw1_rm2, _, _⟩ :=
    gateZero_quadratic_and_wedge C h1 hNonred0
  let Ftilde : (I → ZMod 2) → ZMod 2 := fun x => k x * (g₁ x + C₀ x)
  have hFt_Q : IsQuadraticFn Ftilde := by
    have hvQ : IsQuadraticFn (Ftilde + Fstar) := hw1_rm2 hrel
    have hEq : Ftilde = (Ftilde + Fstar) + Fstar := by
      funext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    rw [hEq]; exact isQuadraticFn_add hvQ hFQ
  have hFt_ne : Ftilde ≠ 0 := by
    intro h0
    apply hFnw1
    have hEq : Fstar = Ftilde + Fstar := by rw [h0, zero_add]
    rw [hEq]; exact hrel
  let kbar : (I → ZMod 2) → ZMod 2 := (fun _ => 1) + k
  have hk_Q : IsQuadraticFn k := hw1_rm2 hk
  have hkbar_Q : IsQuadraticFn kbar := isQuadraticFn_add (isQuadraticFn_const 1) hk_Q
  have hkbar_ne : kbar ≠ 0 := by
    intro h0
    have hk1 : ∀ x, k x = 1 := by
      intro x
      have hx : 1 + k x = 0 := congrFun h0 x
      have hadd0 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact hadd0 1 (k x) hx
    have hFt_eq : Ftilde = g₁ + C₀ := by
      funext x; simp [Ftilde, hk1 x]
    have hg₁_eq : g₁ = Ftilde + C₀ := by
      rw [hFt_eq]; funext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    apply hg₁_notQ
    change IsQuadraticFn g₁
    rw [hg₁_eq]; exact isQuadraticFn_add hFt_Q (hw1_rm2 hC₀)
  have hdisj : ∀ x, kbar x * Ftilde x = 0 := by
    intro x
    dsimp [kbar, Ftilde]
    rcases zmod2_eq_zero_or_one (k x) with hkx | hkx <;> simp [hkx, zmod2_add_self]
  rcases mem_wireSub_one_form C h1 hrel with ⟨ℓrel, αrel, hrel_eq⟩
  rcases mem_wireSub_one_form C h1 hk with ⟨ℓk, αk, hk_eq⟩
  have halt_rel : altMatrix Fstar = altMatrix Ftilde + αrel • w₁ := by
    have hEq : Fstar = Ftilde + ℓrel.eval + αrel • g₀ := by
      funext x
      have hx := hrel_eq x
      have hs : Ftilde x + Ftilde x = 0 := zmod2_add_self _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc
        Fstar x = Ftilde x + (Ftilde x + Fstar x) := by rw [← add_assoc, hs, zero_add]
        _ = Ftilde x + ℓrel.eval x + αrel * g₀ x := by rw [hx]; ring
    rw [hEq, altMatrix_add, altMatrix_add, ℓrel.altMatrix_eq_zero, add_zero, altMatrix_smul_fn]
  have halt_kbar : altMatrix kbar = αk • w₁ := by
    have hEq : kbar = (fun _ => 1) + ℓk.eval + αk • g₀ := by
      funext x
      simp only [kbar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk_eq x]
      ring
    rw [hEq, altMatrix_add, altMatrix_add, altMatrix_const, ℓk.altMatrix_eq_zero,
      add_zero, zero_add, altMatrix_smul_fn]
  rcases disjoint_support_rm2_classification hkbar_Q hFt_Q hkbar_ne hFt_ne hdisj with
    ⟨a, b, hFt_w⟩ | ⟨a, b, hFt_kw⟩ | ⟨hrk_kbar, _, _, M, Φ, α₀, α₁, γ₀₁, p_y, q_y,
      hp_ne, hq_ne, hpq_ne, hΦ_norm⟩
  · intro ε
    have hEq : altMatrix Fstar + ε • w₁ = wedgeForm a b + (αrel + ε) • w₁ := by
      rw [halt_rel, hFt_w, add_assoc, ← add_smul]
    rw [hEq]
    have hrk_smul : ((αrel + ε) • w₁).rank ≤ 2 := by
      rcases zmod2_eq_zero_or_one (αrel + ε) with hz | ho
      · rw [hz, zero_smul, Matrix.rank_zero]; omega
      · rw [ho, one_smul]; exact hw₁_rk
    calc
      (wedgeForm a b + (αrel + ε) • w₁).rank
        ≤ (wedgeForm a b).rank + ((αrel + ε) • w₁).rank := matrix_rank_add_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (rank_wedgeForm_le_two a b) hrk_smul
      _ = 4 := rfl
  · intro ε
    have hEq : altMatrix Fstar + ε • w₁ = wedgeForm a b + (αk + αrel + ε) • w₁ := by
      rw [halt_rel, hFt_kw, halt_kbar]
      ext i j; simp [add_mul]; ring
    rw [hEq]
    have hrk_smul : ((αk + αrel + ε) • w₁).rank ≤ 2 := by
      rcases zmod2_eq_zero_or_one (αk + αrel + ε) with hz | ho
      · rw [hz, zero_smul, Matrix.rank_zero]; omega
      · rw [ho, one_smul]; exact hw₁_rk
    calc
      (wedgeForm a b + (αk + αrel + ε) • w₁).rank
        ≤ (wedgeForm a b).rank + ((αk + αrel + ε) • w₁).rank := matrix_rank_add_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add (rank_wedgeForm_le_two a b) hrk_smul
      _ = 4 := rfl
  · exfalso
    -- Branch (iii): `(altMatrix kbar).rank = 2` forces `αk = 1`, so `g₀ ∘ Φ.toFun` differs from `z₀ * z₁` by an affine form!
    have hαk1 : αk = 1 := by
      rcases zmod2_eq_zero_or_one αk with rfl | rfl
      · rw [halt_kbar, zero_smul, Matrix.rank_zero] at hrk_kbar; omega
      · rfl
    let idx0 : Fin (M + 2) := ⟨0, by omega⟩
    let idx1 : Fin (M + 2) := ⟨1, by omega⟩
    have hg₀_diff_aff : ∃ ℓg : AffineForm (Fin (M + 2)),
        ∀ z, g₀ (Φ.toFun z) = ℓg.eval z + z idx0 * z idx1 := by
      rcases ℓk.comp_affEquiv Φ with ⟨ℓk', hℓk'⟩
      refine ⟨{ const := 1 + ℓk'.const, lin := ℓk'.lin }, fun z => ?_⟩
      have hkbar_z : kbar (Φ.toFun z) = z idx0 * z idx1 := (hΦ_norm z).1
      dsimp [kbar] at hkbar_z
      rw [hk_eq (Φ.toFun z), hαk1, one_mul, ← hℓk' z] at hkbar_z
      unfold AffineForm.eval at hkbar_z ⊢
      dsimp
      have hs : (1 + (ℓk'.const + ∑ i, ℓk'.lin i * z i)) +
          (1 + (ℓk'.const + ∑ i, ℓk'.lin i * z i)) = 0 := zmod2_add_self _
      calc
        g₀ (Φ.toFun z)
          = (1 + (ℓk'.const + ∑ i, ℓk'.lin i * z i)) +
              ((1 + (ℓk'.const + ∑ i, ℓk'.lin i * z i)) + g₀ (Φ.toFun z)) := by
              rw [← add_assoc, hs, zero_add]
        _ = (1 + (ℓk'.const + ∑ i, ℓk'.lin i * z i)) + z idx0 * z idx1 := by
              rw [← hkbar_z]; congr 1; ring
        _ = 1 + ℓk'.const + (∑ i, ℓk'.lin i * z i) + z idx0 * z idx1 := by ring
    rcases hg₀_diff_aff with ⟨ℓg, hℓg⟩
    have hwire1_Φ : ∀ {u : (I → ZMod 2) → ZMod 2}, u ∈ wireSub C h1 →
        ∃ (ℓ : AffineForm (Fin (M + 2))) (β : ZMod 2),
          ∀ z, u (Φ.toFun z) = ℓ.eval z + β * (z idx0 * z idx1) := by
      intro u hu
      rcases mem_wireSub_one_form C h1 hu with ⟨ℓu, β, hu_eq⟩
      rcases ℓu.comp_affEquiv Φ with ⟨ℓu', hℓu'⟩
      refine ⟨{ const := ℓu'.const + β * ℓg.const, lin := fun i => ℓu'.lin i + β * ℓg.lin i },
        β, fun z => ?_⟩
      have hg_z : C.gateVal (Φ.toFun z) ⟨0, h1⟩ = ℓg.eval z + z idx0 * z idx1 := hℓg z
      rw [hu_eq (Φ.toFun z), ← hℓu' z, hg_z]
      unfold AffineForm.eval
      simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      ring
    let L₁ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.leftIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
    let R₁ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.rightIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
    have hL₁_w : L₁ ∈ wireSub C h1 := leftIn_mem_wireSub C h2
    have hR₁_w : R₁ ∈ wireSub C h1 := rightIn_mem_wireSub C h2
    rcases hwire1_Φ hL₁_w with ⟨ℓL, βL, hL_Φ⟩
    rcases hwire1_Φ hR₁_w with ⟨ℓR, βR, hR_Φ⟩
    rcases hwire1_Φ hC₀ with ⟨ℓC, βC, hC_Φ⟩
    let zSlice (s : Fin 2 → ZMod 2) (y : Fin M → ZMod 2) : Fin (M + 2) → ZMod 2 :=
      Sum.elim s y ∘ (finTwoAddEquiv M).symm
    have hzSlice_0 : ∀ s y, zSlice s y idx0 = s 0 := by
      intro s y
      change Sum.elim s y ((finTwoAddEquiv M).symm ⟨0, by omega⟩) = s 0
      rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_zero M).symm]; rfl
    have hzSlice_1 : ∀ s y, zSlice s y idx1 = s 1 := by
      intro s y
      change Sum.elim s y ((finTwoAddEquiv M).symm ⟨1, by omega⟩) = s 1
      rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inl_one M).symm]; rfl
    have hzSlice_k : ∀ s y (t : Fin M), zSlice s y ⟨t.1 + 2, by omega⟩ = y t := by
      intro s y t
      change Sum.elim s y ((finTwoAddEquiv M).symm ⟨t.1 + 2, by omega⟩) = y t
      rw [(finTwoAddEquiv M).symm_apply_eq.mpr (finTwoAddEquiv_inr M t).symm]; rfl
    have haff_slice : ∀ (ℓ : AffineForm (Fin (M + 2))) (s : Fin 2 → ZMod 2) (y : Fin M → ZMod 2),
        ℓ.eval (zSlice s y) =
          (ℓ.const + ℓ.lin idx0 * s 0 + ℓ.lin idx1 * s 1) +
            ∑ t : Fin M, ℓ.lin ⟨t.1 + 2, by omega⟩ * y t := by
      intro ℓ s y
      unfold AffineForm.eval
      let e2 := finTwoAddEquiv M
      rw [← Equiv.sum_comp e2 (fun i => ℓ.lin i * zSlice s y i)]
      simp only [e2, Fintype.sum_sum_type, Fin.sum_univ_two, finTwoAddEquiv_inl_zero,
        finTwoAddEquiv_inl_one, finTwoAddEquiv_inr]
      change ℓ.const + (ℓ.lin idx0 * zSlice s y idx0 + ℓ.lin idx1 * zSlice s y idx1 +
        ∑ t : Fin M, ℓ.lin ⟨t.1 + 2, by omega⟩ * zSlice s y ⟨t.1 + 2, by omega⟩) = _
      simp only [hzSlice_0, hzSlice_1, hzSlice_k]
      ring
    let mL : Fin M → ZMod 2 := fun t => ℓL.lin ⟨t.1 + 2, by omega⟩
    let mR : Fin M → ZMod 2 := fun t => ℓR.lin ⟨t.1 + 2, by omega⟩
    let mC : Fin M → ZMod 2 := fun t => ℓC.lin ⟨t.1 + 2, by omega⟩
    let aS (s : Fin 2 → ZMod 2) : ZMod 2 := ℓL.const + ℓL.lin idx0 * s 0 + ℓL.lin idx1 * s 1
    let bS (s : Fin 2 → ZMod 2) : ZMod 2 := ℓR.const + ℓR.lin idx0 * s 0 + ℓR.lin idx1 * s 1
    let cS (s : Fin 2 → ZMod 2) : ZMod 2 := ℓC.const + ℓC.lin idx0 * s 0 + ℓC.lin idx1 * s 1
    have hslice_eq : ∀ (s : Fin 2 → ZMod 2), s 0 * s 1 = 0 → ∀ y : Fin M → ZMod 2,
        (aS s + ∑ t : Fin M, mL t * y t) * (bS s + ∑ t : Fin M, mR t * y t) +
          (cS s + ∑ t : Fin M, mC t * y t) =
        (1 + s 0) * (α₀ + ∑ t : Fin M, p_y t * y t) +
          (1 + s 1) * (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁ := by
      intro s hs0 y
      let z := zSlice s y
      have hz01 : z idx0 * z idx1 = 0 := by
        dsimp [z]; rw [hzSlice_0, hzSlice_1, hs0]
      have hk_1 : k (Φ.toFun z) = 1 := by
        have hkbar_z := (hΦ_norm z).1
        change 1 + k (Φ.toFun z) = z ⟨0, by omega⟩ * z ⟨1, by omega⟩ at hkbar_z
        change 1 + k (Φ.toFun z) = z idx0 * z idx1 at hkbar_z
        rw [hz01] at hkbar_z
        have hadd0 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact hadd0 1 _ hkbar_z
      have hFt_lhs : Ftilde (Φ.toFun z) =
          (aS s + ∑ t : Fin M, mL t * y t) * (bS s + ∑ t : Fin M, mR t * y t) +
            (cS s + ∑ t : Fin M, mC t * y t) := by
        dsimp [Ftilde, g₁]
        rw [hk_1, one_mul, C.gateVal_eq (Φ.toFun z) ⟨1, h2⟩]
        change L₁ (Φ.toFun z) * R₁ (Φ.toFun z) + C₀ (Φ.toFun z) = _
        rw [hL_Φ z, hR_Φ z, hC_Φ z, hz01, mul_zero, mul_zero, mul_zero,
          add_zero, add_zero, add_zero]
        dsimp [z]
        rw [haff_slice ℓL s y, haff_slice ℓR s y, haff_slice ℓC s y]
      have hFt_rhs : Ftilde (Φ.toFun z) =
          (1 + s 0) * (α₀ + ∑ t : Fin M, p_y t * y t) +
            (1 + s 1) * (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁ := by
        have h2_z := (hΦ_norm z).2
        change Ftilde (Φ.toFun z) =
          (1 + z idx0) * (α₀ + ∑ t : Fin M, p_y t * z ⟨t.1 + 2, by omega⟩) +
            (1 + z idx1) * (α₁ + ∑ t : Fin M, q_y t * z ⟨t.1 + 2, by omega⟩) +
            γ₀₁ * (1 + z idx0 * z idx1) at h2_z
        rw [h2_z, hz01, add_zero, mul_one]
        dsimp [z]
        simp only [hzSlice_0, hzSlice_1, hzSlice_k]
      exact hFt_lhs.symm.trans hFt_rhs
    -- Slice `s = ![0, 0]` forces `mL ∧ mR = 0`!
    have hs00 : (![0, 0] : Fin 2 → ZMod 2) 0 * (![0, 0] : Fin 2 → ZMod 2) 1 = 0 := by decide
    have hs10 : (![1, 0] : Fin 2 → ZMod 2) 0 * (![1, 0] : Fin 2 → ZMod 2) 1 = 0 := by decide
    have hs01 : (![0, 1] : Fin 2 → ZMod 2) 0 * (![0, 1] : Fin 2 → ZMod 2) 1 = 0 := by decide
    have hw_LR : ∀ t₁ t₂ : Fin M, mL t₁ * mR t₂ + mR t₁ * mL t₂ = 0 := by
      intro t₁ t₂
      let lhs00 : (Fin M → ZMod 2) → ZMod 2 := fun y =>
        (aS ![0, 0] + ∑ t : Fin M, mL t * y t) * (bS ![0, 0] + ∑ t : Fin M, mR t * y t) +
          (cS ![0, 0] + ∑ t : Fin M, mC t * y t)
      let rhs00 : (Fin M → ZMod 2) → ZMod 2 := fun y =>
        (1 + (![0, 0] : Fin 2 → ZMod 2) 0) * (α₀ + ∑ t : Fin M, p_y t * y t) +
          (1 + (![0, 0] : Fin 2 → ZMod 2) 1) * (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁
      have hfn00 : lhs00 = rhs00 := funext (hslice_eq ![0, 0] hs00)
      let ℓL_y : AffineForm (Fin M) := { const := aS ![0, 0], lin := mL }
      let ℓR_y : AffineForm (Fin M) := { const := bS ![0, 0], lin := mR }
      let ℓC_y : AffineForm (Fin M) := { const := cS ![0, 0], lin := mC }
      let ℓrhs_y : AffineForm (Fin M) :=
        { const := α₀ + α₁ + γ₀₁, lin := fun t => p_y t + q_y t }
      have hlhs_alt : altMatrix lhs00 t₁ t₂ = mL t₁ * mR t₂ + mR t₁ * mL t₂ := by
        have hEq : lhs00 = (fun y => ℓL_y.eval y * ℓR_y.eval y) + ℓC_y.eval := by
          funext y; rfl
        rw [hEq, altMatrix_add, altMatrix_mul_affine, ℓC_y.altMatrix_eq_zero, add_zero]
        rfl
      have hrhs_alt : altMatrix rhs00 t₁ t₂ = 0 := by
        have hEq : rhs00 = ℓrhs_y.eval := by
          funext y
          dsimp [rhs00, ℓrhs_y, AffineForm.eval]
          simp only [add_zero, one_mul, add_mul, Finset.sum_add_distrib]
          ring
        rw [hEq, ℓrhs_y.altMatrix_eq_zero]
        rfl
      rw [← hlhs_alt, hfn00, hrhs_alt]
    rcases zmod2_wedge_zero_collinear mL mR hw_LR with ⟨v₀, hmL_v₀, hmR_v₀⟩
    have hcomb_in_pair : ∀ c1 c2 : ZMod 2,
        (fun t : Fin M => c1 * mR t + c2 * mL t) = 0 ∨
        (fun t : Fin M => c1 * mR t + c2 * mL t) = v₀ := by
      have haux : ∀ (w₁ w₂ : Fin M → ZMod 2), (w₁ = 0 ∨ w₁ = v₀) → (w₂ = 0 ∨ w₂ = v₀) →
          ∀ c1 c2 : ZMod 2,
            (fun t : Fin M => c1 * w₂ t + c2 * w₁ t) = 0 ∨
            (fun t : Fin M => c1 * w₂ t + c2 * w₁ t) = v₀ := by
        rintro _ _ (rfl | rfl) (rfl | rfl) c1 c2
        · left; funext t; simp
        · rcases zmod2_eq_zero_or_one c1 with rfl | rfl
          · left; funext t; simp
          · right; funext t; simp
        · rcases zmod2_eq_zero_or_one c2 with rfl | rfl
          · left; funext t; simp
          · right; funext t; simp
        · rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c2 with rfl | rfl
          · left; funext t; simp
          · right; funext t; simp
          · right; funext t; simp
          · left; funext t; simpa using zmod2_add_self _
      exact haux mL mR hmL_v₀ hmR_v₀
    -- Extract linear part in `y` from slice differences `(1,0) + (0,0)` and `(0,1) + (0,0)`!
    have hextract_lin : ∀ (s : Fin 2 → ZMod 2) (hs : s 0 * s 1 = 0) (w_y : Fin M → ZMod 2)
        (c_rhs : ZMod 2),
        (∀ y : Fin M → ZMod 2,
          ((1 + s 0) * (α₀ + ∑ t : Fin M, p_y t * y t) +
            (1 + s 1) * (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁) +
          ((1 + (![0, 0] : Fin 2 → ZMod 2) 0) * (α₀ + ∑ t : Fin M, p_y t * y t) +
            (1 + (![0, 0] : Fin 2 → ZMod 2) 1) * (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁) =
          c_rhs + ∑ t : Fin M, w_y t * y t) →
        w_y = fun t => (aS s + aS ![0, 0]) * mR t + (bS s + bS ![0, 0]) * mL t := by
      intro s hs w_y c_rhs hrhs_diff
      have hdiff_y : ∀ y : Fin M → ZMod 2,
          (aS s * bS s + aS ![0, 0] * bS ![0, 0] + cS s + cS ![0, 0]) +
            ∑ t : Fin M, ((aS s + aS ![0, 0]) * mR t + (bS s + bS ![0, 0]) * mL t) * y t =
          c_rhs + ∑ t : Fin M, w_y t * y t := by
        intro y
        have h1s := hslice_eq s hs y
        have h2s := hslice_eq ![0, 0] hs00 y
        have hsum_s :
            ((aS s + ∑ t : Fin M, mL t * y t) * (bS s + ∑ t : Fin M, mR t * y t) +
              (cS s + ∑ t : Fin M, mC t * y t)) +
            ((aS ![0, 0] + ∑ t : Fin M, mL t * y t) * (bS ![0, 0] + ∑ t : Fin M, mR t * y t) +
              (cS ![0, 0] + ∑ t : Fin M, mC t * y t)) =
            (aS s * bS s + aS ![0, 0] * bS ![0, 0] + cS s + cS ![0, 0]) +
              ∑ t : Fin M, ((aS s + aS ![0, 0]) * mR t + (bS s + bS ![0, 0]) * mL t) * y t := by
          set SL := ∑ t : Fin M, mL t * y t
          set SR := ∑ t : Fin M, mR t * y t
          set SC := ∑ t : Fin M, mC t * y t
          have hLR : SL * SR + SL * SR = 0 := zmod2_add_self _
          have hCC : SC + SC = 0 := zmod2_add_self _
          have hlin : (aS s + aS ![0, 0]) * SR + (bS s + bS ![0, 0]) * SL =
              ∑ t : Fin M, ((aS s + aS ![0, 0]) * mR t + (bS s + bS ![0, 0]) * mL t) * y t := by
            dsimp [SL, SR]
            simp only [Finset.mul_sum, add_mul, mul_assoc]
            rw [← Finset.sum_add_distrib]
          calc
            ((aS s + SL) * (bS s + SR) + (cS s + SC)) +
                ((aS ![0, 0] + SL) * (bS ![0, 0] + SR) + (cS ![0, 0] + SC))
              = (aS s * bS s + aS ![0, 0] * bS ![0, 0] + cS s + cS ![0, 0]) +
                  ((aS s + aS ![0, 0]) * SR + (bS s + bS ![0, 0]) * SL) +
                  (SL * SR + SL * SR) + (SC + SC) := by ring
            _ = _ := by rw [hLR, hCC, add_zero, add_zero, hlin]
        rw [← hsum_s, h1s, h2s, hrhs_diff y]
      funext t₀
      have h_at_0 := hdiff_y 0
      have h_at_e := hdiff_y (Pi.single t₀ 1)
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h_at_0
      have hsingle_sum : ∀ f : Fin M → ZMod 2,
          (∑ t : Fin M, f t * (Pi.single t₀ (1 : ZMod 2) : Fin M → ZMod 2) t) = f t₀ := by
        intro f
        rw [Fintype.sum_eq_single t₀]
        · simp
        · intro t ht; rw [Pi.single_eq_of_ne ht, mul_zero]
      rw [hsingle_sum, hsingle_sum, h_at_0] at h_at_e
      have hc0 : c_rhs + c_rhs = 0 := zmod2_add_self _
      calc
        w_y t₀ = (c_rhs + c_rhs) + w_y t₀ := by rw [hc0, zero_add]
        _ = c_rhs + (c_rhs + w_y t₀) := by ring
        _ = c_rhs + (c_rhs + ((aS s + aS ![0, 0]) * mR t₀ + (bS s + bS ![0, 0]) * mL t₀)) := by
              rw [← h_at_e]
        _ = (c_rhs + c_rhs) + ((aS s + aS ![0, 0]) * mR t₀ + (bS s + bS ![0, 0]) * mL t₀) := by
              ring
        _ = (aS s + aS ![0, 0]) * mR t₀ + (bS s + bS ![0, 0]) * mL t₀ := by rw [hc0, zero_add]
    have hp_eq : p_y = fun t => (aS ![1, 0] + aS ![0, 0]) * mR t +
        (bS ![1, 0] + bS ![0, 0]) * mL t := by
      refine hextract_lin ![1, 0] hs10 p_y α₀ fun y => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zmod2_add_self, zero_mul,
        zero_add, add_zero, one_mul]
      set SQ := ∑ t : Fin M, q_y t * y t
      have hα₁ : α₁ + α₁ = 0 := zmod2_add_self _
      have hγ : γ₀₁ + γ₀₁ = 0 := zmod2_add_self _
      have hSQ : SQ + SQ = 0 := zmod2_add_self _
      calc
        α₁ + SQ + γ₀₁ + (α₀ + (∑ t : Fin M, p_y t * y t) + (α₁ + SQ) + γ₀₁)
          = α₀ + (∑ t : Fin M, p_y t * y t) + (α₁ + α₁) + (SQ + SQ) + (γ₀₁ + γ₀₁) := by ring
        _ = α₀ + ∑ t : Fin M, p_y t * y t := by rw [hα₁, hSQ, hγ, add_zero, add_zero, add_zero]
    have hq_eq : q_y = fun t => (aS ![0, 1] + aS ![0, 0]) * mR t +
        (bS ![0, 1] + bS ![0, 0]) * mL t := by
      refine hextract_lin ![0, 1] hs01 q_y α₁ fun y => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zmod2_add_self, zero_mul,
        add_zero, one_mul]
      set SP := ∑ t : Fin M, p_y t * y t
      have hα₀ : α₀ + α₀ = 0 := zmod2_add_self _
      have hγ : γ₀₁ + γ₀₁ = 0 := zmod2_add_self _
      have hSP : SP + SP = 0 := zmod2_add_self _
      calc
        α₀ + SP + γ₀₁ + (α₀ + SP + (α₁ + ∑ t : Fin M, q_y t * y t) + γ₀₁)
          = α₁ + (∑ t : Fin M, q_y t * y t) + (α₀ + α₀) + (SP + SP) + (γ₀₁ + γ₀₁) := by ring
        _ = α₁ + ∑ t : Fin M, q_y t * y t := by rw [hα₀, hSP, hγ, add_zero, add_zero, add_zero]
    have hp_v₀ : p_y = v₀ := by
      rcases hcomb_in_pair (aS ![1, 0] + aS ![0, 0]) (bS ![1, 0] + bS ![0, 0]) with h0 | hv
      · exact absurd (hp_eq.trans h0) hp_ne
      · exact hp_eq.trans hv
    have hq_v₀ : q_y = v₀ := by
      rcases hcomb_in_pair (aS ![0, 1] + aS ![0, 0]) (bS ![0, 1] + bS ![0, 0]) with h0 | hv
      · exact absurd (hq_eq.trans h0) hq_ne
      · exact hq_eq.trans hv
    exact hpq_ne (hp_v₀.trans hq_v₀.symm)

/-! ## Universal Rank-`6` Two-Defect Persistence (`Theorem 3AR.1(2)`) -/

theorem two_defect_rank_six_persistence {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    (hm : 2 ≤ m) (F : (I → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsQuadraticMap F)
    (hRank : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      6 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) :
    ¬ MCLe F (m + 2) := by
  intro hMC
  have hRank4 : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      4 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank :=
    fun c hc => le_trans (by decide : 4 ≤ 6) (hRank c hc)
  have hnot_QMC_m2 : ¬ QMCLe F (m + 2) := not_QMCLe_of_rank_ge_six hm F hRank
  have h1_pers := one_defect_rank_four_persistence (by omega : 1 ≤ m) F hF hRank4
  have hnot_MC_m1 : ¬ MCLe F (m + 1) := by
    intro hMC1
    rcases h1_pers.2.mp hMC1 with ⟨C', hQ', hle', hComp'⟩
    exact hnot_QMC_m2 ⟨C', hQ', by omega, hComp'⟩
  rcases exists_minimal_circuit_of_MCLe hMC with ⟨C, hC_le, hComp, _, hNonred⟩
  have hC_eq : C.numGates = m + 2 := by
    by_contra hne
    have hlt : C.numGates ≤ m + 1 := by omega
    exact hnot_MC_m1 ⟨C, hlt, hComp⟩
  have h1 : 1 ≤ C.numGates := by omega
  have h2 : 2 ≤ C.numGates := by omega
  have h3 : 3 ≤ C.numGates := by omega
  let g₀ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨0, h1⟩
  let g₁ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨1, h2⟩
  let g₂ : (I → ZMod 2) → ZMod 2 := fun x => C.gateVal x ⟨2, h3⟩
  let w₁ := altMatrix g₀
  obtain ⟨_, hg₀_Q, _, hw₁_ne, hw₁_rk, hw1_rm2, halt1_eq, hfr1⟩ :=
    gateZero_quadratic_and_wedge C h1 (hNonred ⟨0, h1⟩)
  let T := LinearMap.range (outAltLin F)
  have hfrT : Module.finrank (ZMod 2) T = m := finrank_outAltLin_range F hRank4
  have hT_le : T ≤ altImage C (le_rfl : C.numGates ≤ C.numGates) :=
    outAltLin_range_le_altImage C F hF hComp
  let Sw₁ := Submodule.span (ZMod 2) ({w₁} : Set (Matrix I I (ZMod 2)))
  have hw₁_mem_end : w₁ ∈ altImage C le_rfl :=
    altImage_mono C h1 le_rfl h1 (halt1_eq ▸ Submodule.subset_span (Set.mem_singleton w₁))
  have hw₁_not_T : w₁ ∉ T := by
    rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hw₁_ne hc.symm
    have h4 : 4 ≤ (outAltLin F c).rank := hRank4 c hc_ne
    rw [hc] at h4
    have hw1_le : w₁.rank ≤ 2 := hw₁_rk
    omega
  have hinf_bot : T ⊓ Sw₁ = ⊥ := by
    rw [eq_bot_iff]
    intro M ⟨hMT, hMS⟩
    change M ∈ Sw₁ at hMS
    rw [Submodule.mem_span_singleton] at hMS
    rcases hMS with ⟨α, rfl⟩
    rcases zmod2_eq_zero_or_one α with rfl | rfl
    · simp
    · exfalso; apply hw₁_not_T; simpa using hMT
  have hfr_sup : Module.finrank (ZMod 2) ↥(T ⊔ Sw₁) = m + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T Sw₁
    rw [hinf_bot, finrank_bot, add_zero, hfrT,
      show Module.finrank (ZMod 2) Sw₁ = 1 from finrank_span_singleton hw₁_ne] at h
    exact h
  have hsup_le : T ⊔ Sw₁ ≤ altImage C le_rfl :=
    sup_le hT_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁_mem_end))
  have hfr_end_ne_m2 : Module.finrank (ZMod 2) (altImage C le_rfl) ≠ C.numGates := by
    intro hfull
    have hgatesQ := all_gates_quadratic_of_finrank_altImage_eq C hfull
    rcases wire_flag_quadratic_circuit C hgatesQ with ⟨C', hC'Q, hC'num, hC'ev⟩
    exact hnot_QMC_m2 ⟨C', hC'Q, by omega, fun x o => (hC'ev x o).trans (hComp x o)⟩
  have hfr_end : Module.finrank (ZMod 2) (altImage C le_rfl) = m + 1 := by
    have hlow : m + 1 ≤ Module.finrank (ZMod 2) (altImage C le_rfl) :=
      hfr_sup ▸ Submodule.finrank_mono hsup_le
    have hhigh : Module.finrank (ZMod 2) (altImage C le_rfl) ≤ C.numGates :=
      finrank_altImage_le C le_rfl
    omega
  have halt_end_eq : altImage C le_rfl = T ⊔ Sw₁ :=
    (Submodule.eq_of_le_of_finrank_eq hsup_le (hfr_sup.trans hfr_end.symm)).symm
  -- Every matrix `q ∈ altImage C le_rfl \ Sw₁` admits `ε : ZMod 2` with `6 ≤ (q + ε • w₁).rank`!
  have hex_eps_rank6 : ∀ {q : Matrix I I (ZMod 2)},
      q ∈ altImage C le_rfl → q ∉ Sw₁ → ∃ ε : ZMod 2, 6 ≤ (q + ε • w₁).rank := by
    intro q hq_end hq_not_S
    rw [halt_end_eq, Submodule.mem_sup] at hq_end
    rcases hq_end with ⟨t, htT, s, hsS, rfl⟩
    have ht_ne : t ≠ 0 := by
      intro h0; subst h0; rw [zero_add] at hq_not_S; exact hq_not_S hsS
    rcases htT with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := by intro h0; subst h0; simp at ht_ne
    change s ∈ Sw₁ at hsS
    rw [Submodule.mem_span_singleton] at hsS
    rcases hsS with ⟨ε, rfl⟩
    refine ⟨ε, ?_⟩
    have hEq : outAltLin F c + ε • w₁ + ε • w₁ = outAltLin F c := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [hEq]
    exact hRank c hc_ne
  -- Step B.1: Gate `1` (`g₁`) CANNOT be in `RM(2, I)`!
  have hg₁_notQ : ¬ IsQuadraticFn g₁ := by
    intro hg₁Q
    let L₁ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.leftIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
    let R₁ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.rightIn ⟨1, h2⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h1⟩)
    have hL₁_mem : L₁ ∈ wireSub C h1 := leftIn_mem_wireSub C h2
    have hR₁_mem : R₁ ∈ wireSub C h1 := rightIn_mem_wireSub C h2
    have hprod_eq : g₁ = fun x => L₁ x * R₁ x := funext fun x => C.gateVal_eq x ⟨1, h2⟩
    have hprodQ : IsQuadraticFn (fun x => L₁ x * R₁ x) := hprod_eq ▸ hg₁Q
    rcases degree_two_product_extraction_explicit (hw1_rm2 hL₁_mem) (hw1_rm2 hR₁_mem) hprodQ with
      ⟨α, β, a, b, hprod_alt⟩
    rcases mem_wireSub_one_form C h1 hL₁_mem with ⟨ℓL₁, γL, hL₁_eq⟩
    rcases mem_wireSub_one_form C h1 hR₁_mem with ⟨ℓR₁, γR, hR₁_eq⟩
    have hL₁_alt : altMatrix L₁ = γL • w₁ := by
      have hEq : L₁ = ℓL₁.eval + γL • g₀ := funext hL₁_eq
      rw [hEq, altMatrix_add, ℓL₁.altMatrix_eq_zero, zero_add, altMatrix_smul_fn]
    have hR₁_alt : altMatrix R₁ = γR • w₁ := by
      have hEq : R₁ = ℓR₁.eval + γR • g₀ := funext hR₁_eq
      rw [hEq, altMatrix_add, ℓR₁.altMatrix_eq_zero, zero_add, altMatrix_smul_fn]
    have hg₁_mem_end : altMatrix g₁ ∈ altImage C le_rfl :=
      altImage_mono C h2 le_rfl h2
        ((mem_altImage_iff C h2).mpr ⟨g₁, gateVal_mem_wireSub_succ C h2, hg₁Q, rfl⟩)
    have hg₁_not_Sw₁ : altMatrix g₁ ∉ Sw₁ := by
      intro hmem
      change altMatrix g₁ ∈ Sw₁ at hmem
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨δ, hδ⟩
      have hd0 : g₁ + δ • g₀ ∈ wireSub C (Nat.zero_le C.numGates) := by
        refine mem_wireSub_zero_of_altMatrix_eq_zero C
          (isQuadraticFn_add hg₁Q (isQuadraticFn_smul δ hg₀_Q)) ?_
        rw [altMatrix_add, altMatrix_smul_fn]; change altMatrix g₁ + δ • w₁ = 0; rw [hδ]
        ext i j; exact zmod2_add_self _
      have hd1 : g₁ + δ • g₀ ∈ wireSub C h1 :=
        wireSub_mono C (Nat.zero_le _) h1 (Nat.zero_le 1) hd0
      have hg₁_in : g₁ = (g₁ + δ • g₀) + δ • g₀ := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      apply hNonred ⟨1, h2⟩
      change g₁ ∈ wireSub C h1
      rw [hg₁_in]
      exact (wireSub C h1).add_mem hd1 ((wireSub C h1).smul_mem δ (gateVal_mem_wireSub_succ C h1))
    rcases hex_eps_rank6 hg₁_mem_end hg₁_not_Sw₁ with ⟨ε, hrk6⟩
    have hcomb : altMatrix g₁ + ε • w₁ = wedgeForm a b + (α * γL + β * γR + ε) • w₁ := by
      rw [hprod_eq, hprod_alt, hL₁_alt, hR₁_alt]
      ext i j; simp [add_mul, mul_assoc]; ring
    rw [hcomb] at hrk6
    have hrk_smul : ((α * γL + β * γR + ε) • w₁).rank ≤ 2 := by
      rcases zmod2_eq_zero_or_one (α * γL + β * γR + ε) with hz | ho
      · rw [hz, zero_smul, Matrix.rank_zero]; omega
      · rw [ho, one_smul]; exact hw₁_rk
    have hrk_le4 : (wedgeForm a b + (α * γL + β * γR + ε) • w₁).rank ≤ 4 :=
      (matrix_rank_add_le _ _).trans (Nat.add_le_add (rank_wedgeForm_le_two a b) hrk_smul)
    omega
  -- Consequently `altImage C h2 = altImage C h1` (`finrank = 1`), and `altImage C h3` MUST jump!
  have halt2_eq : altImage C h2 = altImage C h1 := by
    rcases altImage_succ_step C h2 with ⟨hEq, _⟩ | ⟨F1, _, hF1Q, _, _, hsum1, _⟩
    · exact hEq
    · exfalso
      have huQ : IsQuadraticFn (F1 + g₁) := hw1_rm2 hsum1
      have hg₁_eq : g₁ = F1 + (F1 + g₁) := by
        funext x; simp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
      exact hg₁_notQ (hg₁_eq ▸ isQuadraticFn_add hF1Q huQ)
  have hfr2 : Module.finrank (ZMod 2) (altImage C h2) = 1 := by rw [halt2_eq, hfr1]
  -- Gate `2` (`k = 3 ≤ m + 2`) MUST increase `altImage`!
  rcases altImage_succ_step C h3 with ⟨hEq3, _⟩ |
    ⟨Fstar, hFw3, hFQ, hFnw2, halt_not_2, hsum2_mem, _⟩
  · have htail := finrank_altImage_add_le C (C.numGates - 3) 3 (by omega)
    have hend : altImage C (by omega : 3 + (C.numGates - 3) ≤ C.numGates) = altImage C le_rfl := by
      congr 1; omega
    rw [hend, hfr_end, hEq3, hfr2] at htail
    omega
  · have hFnw1 : Fstar ∉ wireSub C h1 := fun hm1 =>
      hFnw2 (wireSub_mono C h1 h2 (by decide) hm1)
    have halt_not_Sw₁ : altMatrix Fstar ∉ Sw₁ := by
      have hSw_eq : Sw₁ = altImage C h2 := by
        rw [halt2_eq, halt1_eq]
      rw [hSw_eq]; exact halt_not_2
    have halt_mem_end : altMatrix Fstar ∈ altImage C le_rfl :=
      altImage_mono C h3 le_rfl h3 ((mem_altImage_iff C h3).mpr ⟨Fstar, hFw3, hFQ, rfl⟩)
    rcases hex_eps_rank6 halt_mem_end halt_not_Sw₁ with ⟨ε₀, hrk6_eps₀⟩
    -- Express `g₂ = F₁ * F₂` (`F₁, F₂ ∈ wireSub C h2`) and `g₂ + Fstar ∈ wireSub C h2`
    let F₁ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.leftIn ⟨2, h3⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h2⟩)
    let F₂ : (I → ZMod 2) → ZMod 2 := fun x =>
      (C.rightIn ⟨2, h3⟩).eval x (fun j => C.gateVal x ⟨j.1, Nat.lt_of_lt_of_le j.2 h2⟩)
    have hF₁_mem : F₁ ∈ wireSub C h2 := leftIn_mem_wireSub C h3
    have hF₂_mem : F₂ ∈ wireSub C h2 := rightIn_mem_wireSub C h3
    rcases mem_wireSub_succ_decomp C h2 hF₁_mem with ⟨f₁, α, hf₁, hF₁_eq⟩
    rcases mem_wireSub_succ_decomp C h2 hF₂_mem with ⟨f₂, β, hf₂, hF₂_eq⟩
    rcases mem_wireSub_succ_decomp C h2 hsum2_mem with ⟨v, σ, hv, hv_eq⟩
    have hrel_g₂ : (fun x => F₁ x * F₂ x) + Fstar = v + σ • g₁ := by
      have hg₂_prod : (fun x => F₁ x * F₂ x) = g₂ :=
        funext fun x => (C.gateVal_eq x ⟨2, h3⟩).symm
      rw [hg₂_prod, add_comm]
      exact hv_eq
    have h1_in_w1 : (fun _ : I → ZMod 2 => (1 : ZMod 2)) ∈ wireSub C h1 :=
      const_mem_wireSub C h1 1
    rcases one_defect_feedback_normalization (wireSub C h1) h1_in_w1
      hf₁ hf₂ hv hF₁_eq hF₂_eq hrel_g₂ with
      ⟨f, h, σ', hf_mem, hh_mem, hL_branch⟩ | ⟨k, C₀, hk_mem, hC₀_mem, hF_branch⟩
    · rcases zmod2_eq_zero_or_one σ' with rfl | rfl
      · -- Subcase B.3a (Type L0): `(f * h) + Fstar ∈ wireSub C h1`
        simp only [zero_smul, add_zero] at hL_branch
        have hfh_Q : IsQuadraticFn (fun x => f x * h x) := by
          have hvQ : IsQuadraticFn ((fun x => f x * h x) + Fstar) := hw1_rm2 hL_branch
          have hEq : (fun x => f x * h x) = ((fun x => f x * h x) + Fstar) + Fstar := by
            funext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
          rw [hEq]; exact isQuadraticFn_add hvQ hFQ
        rcases degree_two_product_extraction_explicit (hw1_rm2 hf_mem) (hw1_rm2 hh_mem) hfh_Q with
          ⟨α', β', a, b, hfh_alt⟩
        rcases mem_wireSub_one_form C h1 hf_mem with ⟨ℓf, γf, hf_eq⟩
        rcases mem_wireSub_one_form C h1 hh_mem with ⟨ℓh, γh, hh_eq⟩
        rcases mem_wireSub_one_form C h1 hL_branch with ⟨ℓu, γu, hu_eq⟩
        have hf_alt : altMatrix f = γf • w₁ := by
          have hEq : f = ℓf.eval + γf • g₀ := funext hf_eq
          rw [hEq, altMatrix_add, ℓf.altMatrix_eq_zero, zero_add, altMatrix_smul_fn]
        have hh_alt : altMatrix h = γh • w₁ := by
          have hEq : h = ℓh.eval + γh • g₀ := funext hh_eq
          rw [hEq, altMatrix_add, ℓh.altMatrix_eq_zero, zero_add, altMatrix_smul_fn]
        have hFstar_alt : altMatrix Fstar = altMatrix (fun x => f x * h x) + γu • w₁ := by
          have hEq : Fstar = (fun x => f x * h x) + ℓu.eval + γu • g₀ := by
            funext x
            have hx := hu_eq x
            have hs : f x * h x + f x * h x = 0 := zmod2_add_self _
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
            calc
              Fstar x = f x * h x + (f x * h x + Fstar x) := by rw [← add_assoc, hs, zero_add]
              _ = f x * h x + ℓu.eval x + γu * g₀ x := by rw [hx]; ring
          rw [hEq, altMatrix_add, altMatrix_add, ℓu.altMatrix_eq_zero, add_zero, altMatrix_smul_fn]
        have hcomb : altMatrix Fstar + ε₀ • w₁ =
            wedgeForm a b + (α' * γf + β' * γh + γu + ε₀) • w₁ := by
          rw [hFstar_alt, hfh_alt, hf_alt, hh_alt]
          ext i j; simp [add_mul, mul_assoc]; ring
        rw [hcomb] at hrk6_eps₀
        have hrk_smul : ((α' * γf + β' * γh + γu + ε₀) • w₁).rank ≤ 2 := by
          rcases zmod2_eq_zero_or_one (α' * γf + β' * γh + γu + ε₀) with hz | ho
          · rw [hz, zero_smul, Matrix.rank_zero]; omega
          · rw [ho, one_smul]; exact hw₁_rk
        have hrk_le4 : (wedgeForm a b + (α' * γf + β' * γh + γu + ε₀) • w₁).rank ≤ 4 :=
          (matrix_rank_add_le _ _).trans (Nat.add_le_add (rank_wedgeForm_le_two a b) hrk_smul)
        omega
      · -- Subcase B.3b (Type L1): `(f * h) + g₁ + Fstar ∈ wireSub C h1`
        simp only [one_smul] at hL_branch
        have hrk_le4 : (altMatrix Fstar + ε₀ • w₁).rank ≤ 4 :=
          type_L1_rank_le_four C h2 (hNonred ⟨0, h1⟩) hg₁_notQ hf_mem hh_mem hFQ hL_branch ε₀
        omega
    · -- Subcase B.3c (Type F): `(k * (g₁ + C₀)) + Fstar ∈ wireSub C h1`
      have hrk_le4 : (altMatrix Fstar + ε₀ • w₁).rank ≤ 4 :=
        type_F_rank_le_four C h2 (hNonred ⟨0, h1⟩) hg₁_notQ hk_mem hC₀_mem hFQ hFnw1 hF_branch ε₀
      omega

public theorem rank_four_and_six_quadratic_defect_persistence_holds :
    Claim.rankFourAndSixQuadraticDefectPersistence :=
  ⟨fun _ _ _ _ hm F hF hRank => one_defect_rank_four_persistence hm F hF hRank,
   fun _ _ _ _ hm F hF hRank => two_defect_rank_six_persistence hm F hF hRank⟩

/-! ## Binary Extension Field Multiplication & Exact Unrestricted `𝔽₈` Complexity (`Corollary 3AR.1c`) -/

lemma galoisField_two_basis_nonempty {m : ℕ} (hm : 3 ≤ m) :
    Nonempty (Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m)) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 m)
    (GaloisField.finrank 2 (by omega))⟩

lemma char_two_add_self_alg {E : Type} [Semiring E] [Algebra (ZMod 2) E] (z : E) :
    z + z = 0 := by
  have h1 : (1 : ZMod 2) • z + (1 : ZMod 2) • z = ((1 : ZMod 2) + 1) • z :=
    (add_smul (1 : ZMod 2) 1 z).symm
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [one_smul, h2, zero_smul] at h1
  exact h1

lemma char_two_eq_of_add_eq_zero {E : Type} [Ring E] [Algebra (ZMod 2) E] {x y : E}
    (h : x + y = 0) : x = y := by
  have hy : y + y = 0 := char_two_add_self_alg y
  calc
    x = x + (y + y) := by rw [hy, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

lemma char_two_bilinear_secondDiff {E : Type} [Ring E] [Algebra (ZMod 2) E]
    (x₀ x₁ x₂ y₀ y₁ y₂ : E) :
    (x₀ + x₁ + x₂) * (y₀ + y₁ + y₂) + (x₀ + x₁) * (y₀ + y₁) +
      (x₀ + x₂) * (y₀ + y₂) + x₀ * y₀ =
    x₁ * y₂ + x₂ * y₁ := by
  have hpair : ∀ a : E, a + a = 0 := char_two_add_self_alg
  simp only [add_mul, mul_add]
  have hcancel :
      (((x₀ * y₀ + x₁ * y₀ + x₂ * y₀) + (x₀ * y₁ + x₁ * y₁ + x₂ * y₁) +
          (x₀ * y₂ + x₁ * y₂ + x₂ * y₂)) +
        ((x₀ * y₀ + x₁ * y₀) + (x₀ * y₁ + x₁ * y₁)) +
        ((x₀ * y₀ + x₂ * y₀) + (x₀ * y₂ + x₂ * y₂)) +
        x₀ * y₀) =
      (x₁ * y₂ + x₂ * y₁) +
        ((x₀ * y₀ + x₀ * y₀) + (x₀ * y₀ + x₀ * y₀) +
          (x₁ * y₀ + x₁ * y₀) + (x₂ * y₀ + x₂ * y₀) +
          (x₀ * y₁ + x₀ * y₁) + (x₁ * y₁ + x₁ * y₁) +
          (x₀ * y₂ + x₀ * y₂) + (x₂ * y₂ + x₂ * y₂)) := by
    abel
  rw [hcancel]
  simp only [hpair, add_zero]

lemma basisMulMap_quadratic_and_full_rank {m : ℕ}
    (E : Type) [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin m) (ZMod 2) E) :
    IsQuadraticMap (basisMulMap b) ∧
    ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (altMatrix (fun xy => ∑ k : Fin m, c k * basisMulMap b xy k)).rank = 2 * m := by
  let inlLin : (Fin m ⊕ Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun xy => xy ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let inrLin : (Fin m ⊕ Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun xy => xy ∘ Sum.inr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pL : (Fin m ⊕ Fin m → ZMod 2) →ₗ[ZMod 2] E :=
    b.equivFun.symm.toLinearMap.comp inlLin
  let pR : (Fin m ⊕ Fin m → ZMod 2) →ₗ[ZMod 2] E :=
    b.equivFun.symm.toLinearMap.comp inrLin
  have hpL_apply : ∀ xy : Fin m ⊕ Fin m → ZMod 2, pL xy = b.equivFun.symm (xy ∘ Sum.inl) :=
    fun _ => rfl
  have hpR_apply : ∀ xy : Fin m ⊕ Fin m → ZMod 2, pR xy = b.equivFun.symm (xy ∘ Sum.inr) :=
    fun _ => rfl
  let φLin (c : Fin m → ZMod 2) : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => ∑ k : Fin m, c k * b.equivFun z k
      map_add' := fun z₁ z₂ => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hsd_c : ∀ (c : Fin m → ZMod 2) (xy u v : Fin m ⊕ Fin m → ZMod 2),
      secondDiff (fun w => ∑ k : Fin m, c k * basisMulMap b w k) xy u v =
        φLin c (pL u * pR v + pL v * pR u) := by
    intro c xy u v
    have hev : ∀ w : Fin m ⊕ Fin m → ZMod 2,
        (∑ k : Fin m, c k * basisMulMap b w k) = φLin c (pL w * pR w) :=
      fun _ => rfl
    unfold secondDiff
    dsimp only
    rw [hev, hev, hev, hev, ← map_add, ← map_add, ← map_add]
    congr 1
    simp only [map_add]
    exact char_two_bilinear_secondDiff (pL xy) (pL u) (pL v) (pR xy) (pR u) (pR v)
  have hQMap : IsQuadraticMap (basisMulMap b) := by
    intro o xy u v
    have hEq : (fun w => basisMulMap b w o) =
        fun w => ∑ k : Fin m, (Pi.single o (1 : ZMod 2) : Fin m → ZMod 2) k * basisMulMap b w k := by
      funext w
      rw [Fintype.sum_eq_single o]
      · simp
      · intro k hko; rw [Pi.single_eq_of_ne hko, zero_mul]
    rw [hEq, hsd_c, hsd_c]
  refine ⟨hQMap, fun c hc => ?_⟩
  let fc : (Fin m ⊕ Fin m → ZMod 2) → ZMod 2 :=
    fun xy => ∑ k : Fin m, c k * basisMulMap b xy k
  let eBasis (i : Fin m) : E := b.equivFun.symm (Pi.single i 1)
  have hpL_inl : ∀ i : Fin m,
      pL (Pi.single (Sum.inl i) (1 : ZMod 2)) = eBasis i := by
    intro i
    rw [hpL_apply]
    dsimp [eBasis]
    congr 1; funext i'
    by_cases h : i' = i
    · subst h; simp
    · have hne : (Sum.inl i' : Fin m ⊕ Fin m) ≠ Sum.inl i := fun hEq => h (Sum.inl.inj hEq)
      rw [Function.comp_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
  have hpL_inr : ∀ j : Fin m,
      pL (Pi.single (Sum.inr j) (1 : ZMod 2)) = 0 := by
    intro j
    have h0 : ((Pi.single (Sum.inr j) (1 : ZMod 2) : Fin m ⊕ Fin m → ZMod 2) ∘ Sum.inl) = 0 := by
      funext i
      rw [Function.comp_apply, Pi.single_eq_of_ne Sum.inl_ne_inr]; rfl
    rw [hpL_apply, h0, map_zero]
  have hpR_inr : ∀ j : Fin m,
      pR (Pi.single (Sum.inr j) (1 : ZMod 2)) = eBasis j := by
    intro j
    rw [hpR_apply]
    dsimp [eBasis]
    congr 1; funext j'
    by_cases h : j' = j
    · subst h; simp
    · have hne : (Sum.inr j' : Fin m ⊕ Fin m) ≠ Sum.inr j := fun hEq => h (Sum.inr.inj hEq)
      rw [Function.comp_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
  have hpR_inl : ∀ i : Fin m,
      pR (Pi.single (Sum.inl i) (1 : ZMod 2)) = 0 := by
    intro i
    have h0 : ((Pi.single (Sum.inl i) (1 : ZMod 2) : Fin m ⊕ Fin m → ZMod 2) ∘ Sum.inr) = 0 := by
      funext j
      rw [Function.comp_apply, Pi.single_eq_of_ne Sum.inr_ne_inl]; rfl
    rw [hpR_apply, h0, map_zero]
  have halt_inl_inl : ∀ i j : Fin m, altMatrix fc (Sum.inl i) (Sum.inl j) = 0 := by
    intro i j; unfold altMatrix; rw [hsd_c, hpR_inl, hpR_inl, mul_zero, mul_zero, add_zero, map_zero]
  have halt_inr_inr : ∀ i j : Fin m, altMatrix fc (Sum.inr i) (Sum.inr j) = 0 := by
    intro i j; unfold altMatrix; rw [hsd_c, hpL_inr, hpL_inr, zero_mul, zero_mul, add_zero, map_zero]
  have halt_inl_inr : ∀ i j : Fin m,
      altMatrix fc (Sum.inl i) (Sum.inr j) = φLin c (eBasis i * eBasis j) := by
    intro i j; unfold altMatrix
    rw [hsd_c, hpL_inl, hpR_inr, hpL_inr, hpR_inl, zero_mul, add_zero]
  have halt_inr_inl : ∀ i j : Fin m,
      altMatrix fc (Sum.inr i) (Sum.inl j) = φLin c (eBasis j * eBasis i) := by
    intro i j; unfold altMatrix
    rw [hsd_c, hpL_inr, hpR_inl, hpL_inl, hpR_inr, zero_mul, zero_add]
  have hex_k₀ : ∃ k₀ : Fin m, c k₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hc (funext hnone)
  rcases hex_k₀ with ⟨k₀, hk₀⟩
  let z₀ : E := eBasis k₀
  have hφ_z₀ : φLin c z₀ ≠ 0 := by
    change (∑ k : Fin m, c k * b.equivFun (b.equivFun.symm (Pi.single k₀ 1)) k) ≠ 0
    rw [b.equivFun.apply_symm_apply, Fintype.sum_eq_single k₀]
    · simpa using hk₀
    · intro k hk; rw [Pi.single_eq_of_ne hk, mul_zero]
  have heBasis_span : ∀ z : E, z = ∑ i : Fin m, b.equivFun z i • eBasis i := by
    intro z
    conv_lhs => rw [← b.equivFun.symm_apply_apply z, pi_eq_sum_single (b.equivFun z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hinj : Function.Injective (altMatrix fc).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    change (altMatrix fc).mulVec w = 0 at hw
    let x : E := pL w
    let y : E := pR w
    have hx_sum : x = ∑ i : Fin m, w (Sum.inl i) • eBasis i := by
      change b.equivFun.symm (w ∘ Sum.inl) = _
      conv_lhs => rw [pi_eq_sum_single (w ∘ Sum.inl)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have hy_sum : y = ∑ j : Fin m, w (Sum.inr j) • eBasis j := by
      change b.equivFun.symm (w ∘ Sum.inr) = _
      conv_lhs => rw [pi_eq_sum_single (w ∘ Sum.inr)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have hy_orth : ∀ i : Fin m, φLin c (eBasis i * y) = 0 := by
      intro i
      have hrow := congrFun hw (Sum.inl i)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        halt_inl_inl, halt_inl_inr, zero_mul, Finset.sum_const_zero, zero_add,
        Pi.zero_apply] at hrow
      rw [hy_sum, Finset.mul_sum, map_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hrow
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    have hy_all : ∀ z : E, φLin c (z * y) = 0 := by
      intro z
      rw [heBasis_span z, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_mul_assoc, map_smul, hy_orth i, smul_zero]
    have hy0 : y = 0 := by
      by_contra hy_ne
      exact hφ_z₀ (by simpa [mul_assoc, inv_mul_cancel₀ hy_ne] using hy_all (z₀ * y⁻¹))
    have hx_orth : ∀ j : Fin m, φLin c (x * eBasis j) = 0 := by
      intro j
      have hrow := congrFun hw (Sum.inr j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        halt_inr_inl, halt_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
        Pi.zero_apply] at hrow
      rw [hx_sum, Finset.sum_mul, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hrow
      rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (w (Sum.inl i))]
    have hx_all : ∀ z : E, φLin c (x * z) = 0 := by
      intro z
      rw [heBasis_span z, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_smul_comm, map_smul, hx_orth j, smul_zero]
    have hx0 : x = 0 := by
      by_contra hx_ne
      exact hφ_z₀ (by simpa [← mul_assoc, mul_inv_cancel₀ hx_ne] using hx_all (x⁻¹ * z₀))
    have hwinl : w ∘ Sum.inl = 0 := by
      have hbx : b.equivFun x = 0 := by rw [hx0, map_zero]
      change b.equivFun (b.equivFun.symm (w ∘ Sum.inl)) = 0 at hbx
      rwa [b.equivFun.apply_symm_apply] at hbx
    have hwinr : w ∘ Sum.inr = 0 := by
      have hby : b.equivFun y = 0 := by rw [hy0, map_zero]
      change b.equivFun (b.equivFun.symm (w ∘ Sum.inr)) = 0 at hby
      rwa [b.equivFun.apply_symm_apply] at hby
    funext p
    rcases p with i | j
    · exact congrFun hwinl i
    · exact congrFun hwinr j
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- Universal `6`-gate quadratic (`ΣΠΣ`) circuit for `basisMulMap b` on any `3`-dimensional field
extension `E / 𝔽₂` and any `𝔽₂`-basis `b : Module.Basis (Fin 3) (ZMod 2) E`. -/
@[instance_reducible]
noncomputable def fintypeOfFin3Basis (E : Type) [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin 3) (ZMod 2) E) : Fintype E :=
  Fintype.ofEquiv (Fin 3 → ZMod 2) b.equivFun.symm.toEquiv

lemma basisMulMap_deg3_QMCLe_six_aux
    (E : Type) [Field E] [Algebra (ZMod 2) E] [Fintype E]
    (b : Module.Basis (Fin 3) (ZMod 2) E) :
    QMCLe (basisMulMap b) 6 := by
  classical
  have hcardE : Fintype.card E = 8 := by
    rw [← Fintype.card_congr b.equivFun.symm.toEquiv]
    simp
  have hex_α : ∃ α : E, α ≠ 0 ∧ α ≠ 1 := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset E) ⊆ ({0, 1} : Finset E) := by
      intro z _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr (hnone z hz0)
    have hle2 : Fintype.card E ≤ 2 :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le 0 ({1} : Finset E)).trans (by simp))
    omega
  rcases hex_α with ⟨α, hα0, hα1⟩
  have hcardU : Fintype.card Eˣ = 7 := by
    rw [Fintype.card_units, hcardE]
  have hα7 : α ^ 7 = 1 := by
    let u : Eˣ := Units.mk0 α hα0
    have hu : u ^ Fintype.card Eˣ = 1 := pow_card_eq_one
    rw [hcardU] at hu
    have hval := congrArg Units.val hu
    simpa [u] using hval
  let T_α : (Fin 3 → ZMod 2) →ₗ[ZMod 2] E :=
    { toFun := fun v => v 0 • (1 : E) + v 1 • α + v 2 • α ^ 2
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hT_inj : Function.Injective T_α := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    change v 0 • (1 : E) + v 1 • α + v 2 • α ^ 2 = 0 at hv
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (v 2) with h2 | h2
    · funext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hv
      rw [sq] at hv
      rcases mul_eq_zero.mp hv with h | h <;> exact absurd h hα0
    · simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hv
      exact absurd hv hα0
    · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hv
      have hfac : α * (1 + α) = 0 := by
        calc
          α * (1 + α) = α + α ^ 2 := by ring
          _ = 0 := hv
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hα0
      · exact absurd (char_two_eq_of_add_eq_zero h).symm hα1
    · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hv
      exact absurd hv one_ne_zero
    · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hv
      have hsq : (1 + α) * (1 + α) = 0 := by
        have h2α : α + α = 0 := char_two_add_self_alg α
        calc
          (1 + α) * (1 + α) = (1 + α ^ 2) + (α + α) := by ring
          _ = 0 := by rw [hv, h2α, add_zero]
      rcases mul_eq_zero.mp hsq with h | h
      · exact absurd (char_two_eq_of_add_eq_zero h).symm hα1
      · exact absurd (char_two_eq_of_add_eq_zero h).symm hα1
    · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hv
      exact absurd (char_two_eq_of_add_eq_zero hv).symm hα1
    · simp only [h0, h1, h2, one_smul] at hv
      have hcube : (1 : E) + α ^ 3 = 0 := by
        have h2α : α + α = 0 := char_two_add_self_alg α
        have h2α2 : α ^ 2 + α ^ 2 = 0 := char_two_add_self_alg (α ^ 2)
        calc
          (1 : E) + α ^ 3
            = (1 : E) + (α + α) + (α ^ 2 + α ^ 2) + α ^ 3 := by
                rw [h2α, h2α2, add_zero, add_zero]
          _ = (1 + α) * (1 + α + α ^ 2) := by ring
          _ = 0 := by rw [hv, mul_zero]
      have hα3 : α ^ 3 = 1 := (char_two_eq_of_add_eq_zero hcube).symm
      have hα_eq1 : α = 1 := by
        calc
          α = (1 : E) ^ 2 * α := by ring
          _ = (α ^ 3) ^ 2 * α := by rw [hα3]
          _ = α ^ 7 := by ring
          _ = 1 := hα7
      exact absurd hα_eq1 hα1
  have hcard3 : Fintype.card (Fin 3 → ZMod 2) = Fintype.card E := by
    rw [hcardE]; simp
  have hT_bij : Function.Bijective T_α :=
    (Fintype.bijective_iff_injective_and_card T_α).mpr ⟨hT_inj, hcard3⟩
  let e_α : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] E := LinearEquiv.ofBijective T_α hT_bij
  let P : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    e_α.symm.toLinearMap.comp b.equivFun.symm.toLinearMap
  have hP_eval : ∀ (u : Fin 3 → ZMod 2) (i : Fin 3),
      P u i = ∑ j : Fin 3, P (Pi.single j 1) i * u j := by
    intro u i
    conv_lhs => rw [pi_eq_sum_single u, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hP_basis : ∀ u : Fin 3 → ZMod 2,
      b.equivFun.symm u = P u 0 • (1 : E) + P u 1 • α + P u 2 • α ^ 2 := by
    intro u
    have h1 : e_α (P u) = b.equivFun.symm u := e_α.apply_symm_apply (b.equivFun.symm u)
    exact h1.symm
  -- 6-gate Karatsuba quadratic circuit in arbitrary basis `b`
  let mask (r : Fin 6) (i : Fin 3) : ZMod 2 :=
    match r.1, i.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
    | 3, 0 => 1 | 3, 1 => 1
    | 4, 0 => 1 | 4, 2 => 1
    | 5, 1 => 1 | 5, 2 => 1
    | _, _ => 0
  let inL (r : Fin 6) : Fin 3 ⊕ Fin 3 → ZMod 2 :=
    Sum.elim (fun j => ∑ i : Fin 3, mask r i * P (Pi.single j 1) i) (fun _ => 0)
  let inR (r : Fin 6) : Fin 3 ⊕ Fin 3 → ZMod 2 :=
    Sum.elim (fun _ => 0) (fun j => ∑ i : Fin 3, mask r i * P (Pi.single j 1) i)
  let w₀ : Fin 3 → ZMod 2 := b.equivFun 1
  let w₁ : Fin 3 → ZMod 2 := b.equivFun α
  let w₂ : Fin 3 → ZMod 2 := b.equivFun (α ^ 2)
  let w₃ : Fin 3 → ZMod 2 := b.equivFun (α ^ 3)
  let w₄ : Fin 3 → ZMod 2 := b.equivFun (α ^ 4)
  let outG (o : Fin 3) (r : Fin 6) : ZMod 2 :=
    match r.1 with
    | 0 => w₀ o + w₁ o + w₂ o
    | 1 => w₁ o + w₂ o + w₃ o
    | 2 => w₂ o + w₃ o + w₄ o
    | 3 => w₁ o
    | 4 => w₂ o
    | _ => w₃ o
  let C₆ : XorAndCircuit (Fin 3 ⊕ Fin 3) (Fin 3) :=
    { numGates := 6
      leftIn := fun r => { const := 0, inCoeff := inL r, gateCoeff := fun _ => 0 }
      rightIn := fun r => { const := 0, inCoeff := inR r, gateCoeff := fun _ => 0 }
      outComb := fun o => { const := 0, inCoeff := fun _ => 0, gateCoeff := outG o } }
  have hC₆_quad : C₆.IsQuadratic := fun _ _ => ⟨rfl, rfl⟩
  refine ⟨C₆, hC₆_quad, le_rfl, fun xy o => ?_⟩
  let X : Fin 3 → ZMod 2 := P (xy ∘ Sum.inl)
  let Y : Fin 3 → ZMod 2 := P (xy ∘ Sum.inr)
  have hgate : ∀ r : Fin 6,
      C₆.gateVal xy r =
        (∑ i : Fin 3, mask r i * X i) * (∑ i : Fin 3, mask r i * Y i) := by
    intro r
    have hr' : r.1 < C₆.numGates := r.2
    change C₆.gateVal xy ⟨r.1, hr'⟩ = _
    rw [C₆.gateVal_eq]
    dsimp [C₆, WireComb.eval, inL, inR]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    have hX : (∑ j : Fin 3, (∑ i : Fin 3, mask r i * P (Pi.single j 1) i) * xy (Sum.inl j)) =
        ∑ i : Fin 3, mask r i * X i := by
      dsimp [X]
      simp_rw [hP_eval (xy ∘ Sum.inl), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        dsimp [Function.comp_apply]; ring
    have hY : (∑ j : Fin 3, (∑ i : Fin 3, mask r i * P (Pi.single j 1) i) * xy (Sum.inr j)) =
        ∑ i : Fin 3, mask r i * Y i := by
      dsimp [Y]
      simp_rw [hP_eval (xy ∘ Sum.inr), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        dsimp [Function.comp_apply]; ring
    rw [hX, hY]
  have hmul_E :
      b.equivFun.symm (xy ∘ Sum.inl) * b.equivFun.symm (xy ∘ Sum.inr) =
        (X 0 * Y 0) • (1 : E) +
          (X 0 * Y 1 + X 1 * Y 0) • α +
          (X 0 * Y 2 + X 1 * Y 1 + X 2 * Y 0) • α ^ 2 +
          (X 1 * Y 2 + X 2 * Y 1) • α ^ 3 +
          (X 2 * Y 2) • α ^ 4 := by
    rw [hP_basis (xy ∘ Sum.inl), hP_basis (xy ∘ Sum.inr)]
    change (X 0 • (1 : E) + X 1 • α + X 2 • α ^ 2) *
        (Y 0 • (1 : E) + Y 1 • α + Y 2 • α ^ 2) = _
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have hmul_coord :
      basisMulMap b xy o =
        (X 0 * Y 0) * w₀ o +
          (X 0 * Y 1 + X 1 * Y 0) * w₁ o +
          (X 0 * Y 2 + X 1 * Y 1 + X 2 * Y 0) * w₂ o +
          (X 1 * Y 2 + X 2 * Y 1) * w₃ o +
          (X 2 * Y 2) * w₄ o := by
    unfold basisMulMap
    rw [hmul_E]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      w₀, w₁, w₂, w₃, w₄]
  unfold XorAndCircuit.eval
  dsimp [C₆, WireComb.eval]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hsum6 : ∀ f : Fin 6 → ZMod 2,
      (∑ r : Fin 6, f r) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f
    simp [Fin.sum_univ_six]
  have hsum3 : ∀ f : Fin 3 → ZMod 2,
      (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
    intro f
    simp [Fin.sum_univ_three]
  rw [hsum6]
  change outG o 0 * C₆.gateVal xy 0 + outG o 1 * C₆.gateVal xy 1 +
      outG o 2 * C₆.gateVal xy 2 + outG o 3 * C₆.gateVal xy 3 +
      outG o 4 * C₆.gateVal xy 4 + outG o 5 * C₆.gateVal xy 5 =
    basisMulMap b xy o
  rw [hgate 0, hgate 1, hgate 2, hgate 3, hgate 4, hgate 5, hmul_coord]
  simp only [hsum3]
  dsimp [mask, outG]
  simp only [one_mul, zero_mul, add_zero, zero_add]
  have h00 : (X 0 * Y 0) + (X 0 * Y 0) = 0 := zmod2_add_self _
  have h11 : (X 1 * Y 1) + (X 1 * Y 1) = 0 := zmod2_add_self _
  have h22 : (X 2 * Y 2) + (X 2 * Y 2) = 0 := zmod2_add_self _
  calc
    (w₀ o + w₁ o + w₂ o) * (X 0 * Y 0) +
        (w₁ o + w₂ o + w₃ o) * (X 1 * Y 1) +
        (w₂ o + w₃ o + w₄ o) * (X 2 * Y 2) +
        w₁ o * ((X 0 + X 1) * (Y 0 + Y 1)) +
        w₂ o * ((X 0 + X 2) * (Y 0 + Y 2)) +
        w₃ o * ((X 1 + X 2) * (Y 1 + Y 2))
      = ((X 0 * Y 0) * w₀ o +
          (X 0 * Y 1 + X 1 * Y 0) * w₁ o +
          (X 0 * Y 2 + X 1 * Y 1 + X 2 * Y 0) * w₂ o +
          (X 1 * Y 2 + X 2 * Y 1) * w₃ o +
          (X 2 * Y 2) * w₄ o) +
        w₁ o * ((X 0 * Y 0 + X 0 * Y 0) + (X 1 * Y 1 + X 1 * Y 1)) +
        w₂ o * ((X 0 * Y 0 + X 0 * Y 0) + (X 2 * Y 2 + X 2 * Y 2)) +
        w₃ o * ((X 1 * Y 1 + X 1 * Y 1) + (X 2 * Y 2 + X 2 * Y 2)) := by ring
    _ = _ := by
        rw [h00, h11, h22]
        simp

public theorem finite_field_multiplication_defect_persistence_holds :
    Claim.finiteFieldMultiplicationDefectPersistence := by
  refine ⟨?_, ?_⟩
  · intro m hm
    refine ⟨galoisField_two_basis_nonempty hm, fun E _ _ b => ?_⟩
    rcases basisMulMap_quadratic_and_full_rank E b with ⟨hQ, hRk⟩
    refine ⟨hQ, hRk, ?_⟩
    refine two_defect_rank_six_persistence (by omega : 2 ≤ m) (basisMulMap b) hQ ?_
    intro c hc
    rw [hRk c hc]
    omega
  · refine ⟨galoisField_two_basis_nonempty (by decide : 3 ≤ 3), fun E _ _ b => ?_⟩
    have hQMC6 : QMCLe (basisMulMap b) 6 := @basisMulMap_deg3_QMCLe_six_aux E _ _ (fintypeOfFin3Basis E b) b
    have hMC6 : MCLe (basisMulMap b) 6 := by
      rcases hQMC6 with ⟨C, _, hle, hComp⟩
      exact ⟨C, hle, hComp⟩
    rcases basisMulMap_quadratic_and_full_rank E b with ⟨hQ, hRk⟩
    have hnotMC5 : ¬ MCLe (basisMulMap b) 5 := by
      refine two_defect_rank_six_persistence (by decide : 2 ≤ 3) (basisMulMap b) hQ ?_
      intro c hc
      rw [hRk c hc]
    have hMC_eq6 : multComplexity (basisMulMap b) = 6 := by
      unfold multComplexity
      apply le_antisymm
      · exact Nat.sInf_le hMC6
      · refine le_csInf ⟨6, hMC6⟩ fun s hs => ?_
        by_contra hlt
        rcases hs with ⟨C, hCle, hComp⟩
        exact hnotMC5 ⟨C, by omega, hComp⟩
    exact ⟨hQMC6, hMC6, hnotMC5, hMC_eq6⟩

end TruthMines.Results.ReedMullerDefectPersistence
