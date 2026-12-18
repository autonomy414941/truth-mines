module

public import TruthMines.Martin.Cone
public import TruthMines.Martin.Recurse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cantor space packing, Martin's Cone Theorem on `X`, and Borel Turing saturation

We construct a homeomorphism `packCantor : (ℕ → Bool) ≃ₜ X` preserving Turing degree,
transfer Martin's Borel Cone Theorem to `X`, and prove directly (without Lusin–Novikov)
that the Turing-degree saturation of any Borel subset of `X` is Borel.
-/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability

namespace TruthMines.Martin

/-- Explicit enumeration of the three rows `Option Bool ≃ Fin 3`. -/
def rowToFin : Row ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some false
    | ⟨2, _⟩ => some true
  left_inv r := by cases r with | none => rfl | some b => cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit equivalence `Bool ≃ Bit` (`ZMod 2`). -/
def boolToBit : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun x := if x = 0 then false else true
  left_inv b := by cases b <;> decide
  right_inv x := by rcases bit_cases x with rfl | rfl <;> decide

/-- Homeomorphism packing three bits of `ℕ → Bool` into each column of `X = Row → ℕ → Bit`. -/
def packCantor : (ℕ → Bool) ≃ₜ X where
  toFun w r n := boolToBit (w (3 * n + (rowToFin r).val))
  invFun x k := boolToBit.symm (x (rowToFin.symm ⟨k % 3, Nat.mod_lt k (by omega)⟩) (k / 3))
  left_inv w := by
    funext k
    simp only [Equiv.apply_symm_apply, Nat.div_add_mod, Equiv.symm_apply_apply]
  right_inv x := by
    funext r n
    have hr : (rowToFin r).val < 3 := (rowToFin r).isLt
    have hmod : (3 * n + (rowToFin r).val) % 3 = (rowToFin r).val := by omega
    have hdiv : (3 * n + (rowToFin r).val) / 3 = n := by omega
    have hfin : (⟨(3 * n + (rowToFin r).val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = rowToFin r :=
      Fin.ext hmod
    dsimp only
    rw [hfin, hdiv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  continuous_toFun := by
    refine continuous_pi fun r => continuous_pi fun n => ?_
    exact continuous_of_discreteTopology.comp (continuous_apply (3 * n + (rowToFin r).val))
  continuous_invFun := by
    refine continuous_pi fun k => ?_
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (k / 3)).comp
        (continuous_apply (rowToFin.symm ⟨k % 3, Nat.mod_lt k (by omega)⟩)))

@[simp] theorem packCantor_apply (w : ℕ → Bool) (r : Row) (n : ℕ) :
    packCantor w r n = boolToBit (w (3 * n + (rowToFin r).val)) := rfl

theorem measurable_packCantor : Measurable packCantor := packCantor.continuous.measurable
theorem measurable_packCantor_symm : Measurable packCantor.symm := packCantor.symm.continuous.measurable

private def letterOfTriple (t : Bool × Bool × Bool) : Letter :=
  fun r => match r with
  | none => boolToBit t.1
  | some false => boolToBit t.2.1
  | some true => boolToBit t.2.2

private def tripleCode (u : ℕ) : Bool × Bool × Bool :=
  (if (Nat.unpair u).1 = 0 then false else true,
   if (Nat.unpair (Nat.unpair u).2).1 = 0 then false else true,
   if (Nat.unpair (Nat.unpair u).2).2 = 0 then false else true)

private theorem primrec_tripleCode : Primrec tripleCode := by
  unfold tripleCode
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const false) (Primrec.const true)
  · exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.const 0))
      (Primrec.const false) (Primrec.const true)
  · exact Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
        (Primrec.const 0))
      (Primrec.const false) (Primrec.const true)

private def extractRowBit (u : ℕ) : ℕ :=
  let l : Letter := unpack (0 : Letter) (Nat.unpair u).1
  if (Nat.unpair u).2 = 0 then (if l none = 0 then 0 else 1)
  else if (Nat.unpair u).2 = 1 then (if l (some false) = 0 then 0 else 1)
  else (if l (some true) = 0 then 0 else 1)

private theorem primrec_extractRowBit : Primrec extractRowBit := by
  unfold extractRowBit
  have hl : Primrec (fun u : ℕ => unpack (0 : Letter) (Nat.unpair u).1) :=
    (unpack_pr (0 : Letter)).comp (Primrec.fst.comp Primrec.unpair)
  have hr0 : Primrec (fun l : Letter => if l none = 0 then 0 else 1) := finite_pr _
  have hr1 : Primrec (fun l : Letter => if l (some false) = 0 then 0 else 1) := finite_pr _
  have hr2 : Primrec (fun l : Letter => if l (some true) = 0 then 0 else 1) := finite_pr _
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
    (hr0.comp hl)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))
      (hr1.comp hl)
      (hr2.comp hl))

/-- `packCantor` preserves Turing degree between `cantorOracle` and `oracle`. -/
theorem packCantor_turingEquiv (w : ℕ → Bool) :
    oracle (packCantor w) ≡ᵀ cantorOracle w := by
  constructor
  · apply RecursiveIn.iff_nat.mpr
    show Rel {cantorOracle w} (digits (packCantor w))
    have hw : Rel {cantorOracle w} (cantorBit w) := rel_cantorBit_self w
    have h0 : Rel {cantorOracle w} (fun n => cantorBit w (3 * n)) :=
      hw.comp (Rel.of_pr (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
    have h1 : Rel {cantorOracle w} (fun n => cantorBit w (3 * n + 1)) :=
      hw.comp (Rel.of_pr (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
        (Primrec.const 1)))
    have h2 : Rel {cantorOracle w} (fun n => cantorBit w (3 * n + 2)) :=
      hw.comp (Rel.of_pr (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
        (Primrec.const 2)))
    have hpr : Primrec (fun u : ℕ => pack (letterOfTriple (tripleCode u))) :=
      (finite_pr (fun t : Bool × Bool × Bool => pack (letterOfTriple t))).comp primrec_tripleCode
    have hrel : Rel {cantorOracle w}
        (fun n => pack (letterOfTriple (tripleCode
          (Nat.pair (cantorBit w (3 * n))
            (Nat.pair (cantorBit w (3 * n + 1)) (cantorBit w (3 * n + 2))))))) :=
      (Rel.of_pr hpr).comp (h0.pair (h1.pair h2))
    have heq : (fun n => pack (letterOfTriple (tripleCode
          (Nat.pair (cantorBit w (3 * n))
            (Nat.pair (cantorBit w (3 * n + 1)) (cantorBit w (3 * n + 2))))))) =
        digits (packCantor w) := by
      funext n
      simp only [digits]
      congr 1
      funext r
      cases r with
      | none =>
        simp only [col, packCantor_apply, rowToFin, letterOfTriple, tripleCode, Nat.unpair_pair,
          cantorBit, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
        cases w (3 * n) <;> rfl
      | some b =>
        cases b <;>
        · simp only [col, packCantor_apply, rowToFin, letterOfTriple, tripleCode, Nat.unpair_pair,
            cantorBit, Equiv.coe_fn_mk, Fin.val_one, Fin.val_two]
          cases w (3 * n + _) <;> rfl
    rwa [heq] at hrel
  · apply RecursiveIn.iff_nat.mpr
    show Rel {oracle (packCantor w)} (cantorBit w)
    have hx : Rel {oracle (packCantor w)} (digits (packCantor w)) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    have hdiv3 : Rel {oracle (packCantor w)} (fun k => digits (packCantor w) (k / 3)) :=
      hx.comp (Rel.of_pr (Primrec.nat_div.comp Primrec.id (Primrec.const 3)))
    have hmod3 : Rel {oracle (packCantor w)} (fun k => k % 3) :=
      Rel.of_pr (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))
    have hrel := (Rel.of_pr primrec_extractRowBit).comp (hdiv3.pair hmod3)
    have heq : (fun k => extractRowBit (Nat.pair (digits (packCantor w) (k / 3)) (k % 3))) =
        cantorBit w := by
      funext k
      simp only [extractRowBit, Nat.unpair_pair, digits, unpack_encode,
        col, packCantor_apply, cantorBit]
      have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
      have hdm : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
      interval_cases hm : k % 3
      · simp only [↓reduceIte, rowToFin, Equiv.coe_fn_mk, Fin.val_zero, add_zero]
        have hk : 3 * (k / 3) = k := by omega
        simp only [hk]; cases w k <;> decide
      · simp only [one_ne_zero, ↓reduceIte, rowToFin, Equiv.coe_fn_mk, Fin.val_one]
        have hk : 3 * (k / 3) + 1 = k := by omega
        simp only [hk]; cases w k <;> decide
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, rowToFin, Equiv.coe_fn_mk, Fin.val_two]
        have hk : 3 * (k / 3) + 2 = k := by omega
        simp only [hk]; cases w k <;> decide
    rwa [heq] at hrel

/-- Martin's Borel Cone Theorem on `X = Row → ℕ → Bit`. -/
theorem martin_borel_cone_X {B : Set X} (hB : MeasurableSet B)
    (hinv : ∀ x y : X, SameDegree x y → (x ∈ B ↔ y ∈ B)) :
    (∃ a : X, ∀ x : X, Below a x → x ∈ B) ∨
    (∃ a : X, ∀ x : X, Below a x → x ∉ B) := by
  have hB' : MeasurableSet (packCantor ⁻¹' B) := measurable_packCantor hB
  have hinv' : ∀ w₁ w₂ : ℕ → Bool, cantorOracle w₁ ≡ᵀ cantorOracle w₂ →
      (w₁ ∈ packCantor ⁻¹' B ↔ w₂ ∈ packCantor ⁻¹' B) := by
    intro w₁ w₂ heq
    have h1 := packCantor_turingEquiv w₁
    have h2 := packCantor_turingEquiv w₂
    have hsame : SameDegree (packCantor w₁) (packCantor w₂) :=
      same_iff_turing.mpr ⟨(h1.1.trans heq.1).trans h2.2, (h2.1.trans heq.2).trans h1.2⟩
    exact hinv (packCantor w₁) (packCantor w₂) hsame
  rcases martin_borel_cone hB' hinv' with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    refine ⟨packCantor a, fun x hx => ?_⟩
    have hx' : cantorOracle a ≤ᵀ cantorOracle (packCantor.symm x) := by
      have h1 := (packCantor_turingEquiv a).2
      have h2 := below_iff_turing.mp hx
      have h3 := (packCantor_turingEquiv (packCantor.symm x)).1
      rw [packCantor.apply_symm_apply] at h3
      exact (h1.trans h2).trans h3
    have hmem := ha (packCantor.symm x) hx'
    simpa [mem_preimage] using hmem
  · right
    refine ⟨packCantor a, fun x hx => ?_⟩
    have hx' : cantorOracle a ≤ᵀ cantorOracle (packCantor.symm x) := by
      have h1 := (packCantor_turingEquiv a).2
      have h2 := below_iff_turing.mp hx
      have h3 := (packCantor_turingEquiv (packCantor.symm x)).1
      rw [packCantor.apply_symm_apply] at h3
      exact (h1.trans h2).trans h3
    have hmem := ha (packCantor.symm x) hx'
    simpa [mem_preimage] using hmem

/-- Every two points of `X` have a Turing upper bound (their effective join). -/
theorem exists_upper_bound (a b : X) : ∃ z : X, Below a z ∧ Below b z := by
  let wa := packCantor.symm a
  let wb := packCantor.symm b
  let wz : ℕ → Bool := fun k => if k % 2 = 0 then wa (k / 2) else wb (k / 2)
  have hle_a : cantorOracle wa ≤ᵀ cantorOracle wz := by
    rw [cantor_le_iff]
    have hrel : Rel {cantorOracle wz} (fun m => cantorBit wz (2 * m)) :=
      (rel_cantorBit_self wz).comp
        (Rel.of_pr (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    have heq : (fun m => cantorBit wz (2 * m)) = cantorBit wa := by
      funext m
      have hev : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [cantorBit, wz, hev, hdiv]
    rwa [heq] at hrel
  have hle_b : cantorOracle wb ≤ᵀ cantorOracle wz := by
    rw [cantor_le_iff]
    have hrel : Rel {cantorOracle wz} (fun m => cantorBit wz (2 * m + 1)) :=
      (rel_cantorBit_self wz).comp
        (Rel.of_pr (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)))
    have heq : (fun m => cantorBit wz (2 * m + 1)) = cantorBit wb := by
      funext m
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [cantorBit, wz, hdiv]
    rwa [heq] at hrel
  refine ⟨packCantor wz, ?_, ?_⟩
  · rw [below_iff_turing]
    have ha := (packCantor_turingEquiv wa).1
    rw [packCantor.apply_symm_apply] at ha
    exact (ha.trans hle_a).trans (packCantor_turingEquiv wz).2
  · rw [below_iff_turing]
    have hb := (packCantor_turingEquiv wb).1
    rw [packCantor.apply_symm_apply] at hb
    exact (hb.trans hle_b).trans (packCantor_turingEquiv wz).2

/-- Evaluate a tape program `q` on `y : X` by reading each output column `i` from the
first prefix length `n` at which `q (read y n)` has length `> i` (defaulting to `0`). -/
def evalProg (q : Tape → Tape) (y : X) : X :=
  fun r i =>
    if h : ∃ n, i < (q (read y n)).length then
      (q (read y (Nat.find h))).getD i 0 r
    else 0

theorem measurable_evalProg (q : Tape → Tape) : Measurable (evalProg q) := by
  refine Measurable.of_eval fun r => Measurable.of_eval fun i => ?_
  intro s _
  have hdecomp : (fun y => evalProg q y r i) ⁻¹' s =
      ⋃ b ∈ s, {y | evalProg q y r i = b} := by
    ext y; simp
  rw [hdecomp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun b _ => ?_
  have hP : ∀ n, MeasurableSet {y : X | i < (q (read y n)).length} := fun n =>
    (measurable_of_countable (fun t : Tape => (q t).length)
      (measurableSet_lt measurable_const measurable_id)).preimage (measurable_read n)
  have hval : ∀ n, MeasurableSet {y : X | (q (read y n)).getD i 0 r = b} := fun n =>
    (measurable_of_countable (fun t : Tape => (q t).getD i 0 r)
      (measurableSet_singleton b)).preimage (measurable_read n)
  have heq : {y : X | evalProg q y r i = b} =
      (⋃ n, {y | i < (q (read y n)).length} ∩
        (⋂ m, ⋂ (_ : m < n), {y | ¬ i < (q (read y m)).length}) ∩
        {y | (q (read y n)).getD i 0 r = b}) ∪
      (if b = 0 then ⋂ n, {y | ¬ i < (q (read y n)).length} else ∅) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_iInter]
    by_cases hex : ∃ n, i < (q (read y n)).length
    · rw [evalProg, dite_eq_left hex]
      constructor
      · intro hb
        left
        exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩, hb⟩
      · rintro (⟨n, ⟨hn, hmin⟩, hb⟩ | hnone)
        · have hfn : Nat.find hex = n := by
            apply le_antisymm
            · exact Nat.find_min' hex hn
            · by_contra hlt
              exact hmin (Nat.find hex) (by omega) (Nat.find_spec hex)
          rwa [hfn]
        · split_ifs at hnone with hb0
          · simp only [mem_iInter, mem_ofPred_eq] at hnone
            rcases hex with ⟨n, hn⟩; exact (hnone n hn).elim
          · exact hnone.elim
    · rw [evalProg, dite_eq_right hex]
      push Not at hex
      constructor
      · intro hb
        right
        rw [ite_eq_left hb.symm]
        simp only [mem_iInter, mem_ofPred_eq]
        intro n hn; exact (hex n).not_gt hn
      · rintro (⟨n, ⟨hn, _⟩, _⟩ | hnone)
        · exact ((hex n).not_gt hn).elim
        · split_ifs at hnone with hb0
          · exact hb0.symm
          · exact hnone.elim
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableSet.iUnion fun n =>
      ((hP n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hP m).compl)).inter
        (hval n)
  · split_ifs
    · exact MeasurableSet.iInter fun n => (hP n).compl
    · exact MeasurableSet.empty

theorem Valid.evalProg_eq {q : Tape → Tape} {y x : X} (hq : Valid q y x) :
    evalProg q y = x := by
  funext r i
  have hex : ∃ n, i < (q (read y n)).length := by
    obtain ⟨n, hn⟩ := (hq.grows.eventually (eventually_ge_atTop (i + 1))).exists
    exact ⟨n, by omega⟩
  rw [evalProg, dite_eq_left hex]
  have hlt : i < (q (read y (Nat.find hex))).length := Nat.find_spec hex
  rw [hq.sound (Nat.find hex), read_getD x hlt]
  rfl

/-- The Turing-degree saturation of any Borel subset of `X` is Borel. -/
theorem measurableSet_turingSaturation {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {y : X | ∃ x ∈ A, SameDegree x y} := by
  have heq : {y : X | ∃ x ∈ A, SameDegree x y} =
      ⋃ (p : Program) (q : Program),
        (evalProg q.val ⁻¹' A) ∩
        {y | Valid q.val y (evalProg q.val y)} ∩
        {y | Valid p.val (evalProg q.val y) y} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, hxA, ⟨q, hq⟩, ⟨p, hp⟩⟩
      have hxe : evalProg q.val y = x := hq.evalProg_eq
      exact ⟨p, q, ⟨by rwa [hxe], by rwa [hxe]⟩, by rwa [hxe]⟩
    · rintro ⟨p, q, ⟨heA, hq⟩, hp⟩
      exact ⟨evalProg q.val y, heA, ⟨q, hq⟩, ⟨p, hp⟩⟩
  rw [heq]
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
  have hev := measurable_evalProg q.val
  exact ((hev hA).inter (measurable_valid q.val measurable_id hev)).inter
    (measurable_valid p.val hev measurable_id)

end TruthMines.Martin
