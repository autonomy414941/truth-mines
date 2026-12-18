module

public import TruthMines.Martin.Determinacy
public import TruthMines.Martin.RelativeRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Martin's Borel Cone Theorem on Cantor space `ℕ → Bool`

We deduce Martin's Borel Cone Theorem from Martin's Borel Determinacy Theorem
(`borel_determined_cantor`) using relative primitive recursion (`Rel.iterate`)
from `TruthMines.Martin.RelativeRecursion`.
-/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Computability

namespace TruthMines.Martin

/-- Indicator bit of a point in Cantor space `ℕ → Bool`. -/
def cantorBit (c : ℕ → Bool) (n : ℕ) : ℕ := if c n then 1 else 0

/-- Standard total oracle associated with `c : ℕ → Bool`. -/
def cantorOracle (c : ℕ → Bool) : ℕ →. ℕ := fun n => Part.some (cantorBit c n)

theorem cantor_le_iff {c d : ℕ → Bool} :
    cantorOracle c ≤ᵀ cantorOracle d ↔ Rel {cantorOracle d} (cantorBit c) :=
  RecursiveIn.iff_nat

theorem rel_cantorBit_self (x : ℕ → Bool) : Rel {cantorOracle x} (cantorBit x) :=
  Nat.RecursiveIn.oracle _ (Set.mem_singleton _)

/-- Primitive recursive 2-way multiplexer on paired naturals:
selects `(unpair (unpair v).2).1` if `(unpair v).1 = 0`, else `(unpair (unpair v).2).2`. -/
private def mux (v : ℕ) : ℕ :=
  if (Nat.unpair v).1 = 0 then (Nat.unpair (Nat.unpair v).2).1
  else (Nat.unpair (Nat.unpair v).2).2

private theorem primrec_mux : Primrec mux := by
  unfold mux
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

/-- Primitive recursive step that prepends a bit (`c ≠ 0`) to a coded `List Bool`. -/
private def consCode (u : ℕ) : ℕ :=
  Encodable.encode
    ((if (Nat.unpair u).1 = 0 then false else true) ::
      (Encodable.decode (α := List Bool) (Nat.unpair u).2).getD [])

private theorem primrec_consCode : Primrec consCode := by
  unfold consCode
  refine Primrec.encode.comp (Primrec.list_cons.comp ?_ ?_)
  · exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const false) (Primrec.const true)
  · exact Primrec.option_getD.comp
      (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const ([] : List Bool))

private theorem consCode_encode (b : Bool) (l : List Bool) :
    consCode (Nat.pair (if b then 1 else 0) (Encodable.encode l)) =
      Encodable.encode (b :: l) := by
  cases b <;> simp [consCode]

/-- Code a strategy `σ : List Bool → Bool` as a point of Cantor space `ℕ → Bool`. -/
def stratCode (σ : List Bool → Bool) (k : ℕ) : Bool :=
  match Encodable.decode (α := List Bool) k with
  | some l => σ l
  | none => false

@[simp] theorem stratCode_encode (σ : List Bool → Bool) (l : List Bool) :
    stratCode σ (Encodable.encode l) = σ l := by
  simp [stratCode]

/-- History of the play where Player I follows `σ` and Player II copies `x` on odd moves. -/
def playHistI (σ : List Bool → Bool) (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => (if n % 2 = 0 then σ (playHistI σ x n) else x (n / 2)) :: playHistI σ x n

/-- Infinite play where Player I follows `σ` and Player II copies `x` on odd moves. -/
def playI (σ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then σ (playHistI σ x n) else x (n / 2)

theorem takeRev_playI (σ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) :
    takeRev n (playI σ x) = playHistI σ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [takeRev_succ, ih]
    rfl

theorem playI_consistent (σ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) (hn : n % 2 = 0) :
    playI σ x n = σ (takeRev n (playI σ x)) := by
  rw [takeRev_playI, playI, ite_eq_left hn]

theorem playI_odd (σ : List Bool → Bool) (x : ℕ → Bool) (m : ℕ) :
    playI σ x (2 * m + 1) = x m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [playI, hdiv]

theorem playI_turing_ge (σ : List Bool → Bool) (x : ℕ → Bool) :
    cantorOracle x ≤ᵀ cantorOracle (playI σ x) := by
  rw [cantor_le_iff]
  have hpr : Primrec (fun m : ℕ => 2 * m + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have hrel := (rel_cantorBit_self (playI σ x)).comp (Rel.of_pr hpr)
  have heq : (fun m => cantorBit (playI σ x) (2 * m + 1)) = cantorBit x := by
    funext m; simp [cantorBit, playI_odd]
  rwa [heq] at hrel

theorem playI_turing_le (σ : List Bool → Bool) (x : ℕ → Bool)
    (h : cantorOracle (stratCode σ) ≤ᵀ cantorOracle x) :
    cantorOracle (playI σ x) ≤ᵀ cantorOracle x := by
  rw [cantor_le_iff] at h ⊢
  let O := ({cantorOracle x} : Set (ℕ →. ℕ))
  have hx : Rel O (cantorBit x) := rel_cantorBit_self x
  have hmod2 : Rel O (fun u => (Nat.unpair u).1 % 2) :=
    Rel.of_pr (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
  have hdiv2 : Rel O (fun u => (Nat.unpair u).1 / 2) :=
    Rel.of_pr (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
  have hsnd : Rel O (fun u => (Nat.unpair u).2) :=
    Rel.of_pr (Primrec.snd.comp Primrec.unpair)
  let stepBit : ℕ → ℕ := fun u =>
    mux (Nat.pair ((Nat.unpair u).1 % 2)
      (Nat.pair (cantorBit (stratCode σ) (Nat.unpair u).2) (cantorBit x ((Nat.unpair u).1 / 2))))
  have hstepBit : Rel O stepBit :=
    (Rel.of_pr primrec_mux).comp (hmod2.pair ((h.comp hsnd).pair (hx.comp hdiv2)))
  let stepCode : ℕ → ℕ := fun u => consCode (Nat.pair (stepBit u) (Nat.unpair u).2)
  have hstepCode : Rel O stepCode :=
    (Rel.of_pr primrec_consCode).comp (hstepBit.pair hsnd)
  let histCode : ℕ → ℕ :=
    fun n => n.rec (Encodable.encode ([] : List Bool)) (fun i r => stepCode (Nat.pair i r))
  have hhist : Rel O histCode := Rel.iterate hstepCode (Encodable.encode ([] : List Bool))
  have hhist_eq : ∀ n, histCode n = Encodable.encode (playHistI σ x n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show stepCode (Nat.pair n (histCode n)) = Encodable.encode (playHistI σ x (n + 1))
      rw [ih]
      simp only [stepCode, stepBit, mux, Nat.unpair_pair, playHistI, cantorBit]
      by_cases hmod : n % 2 = 0
      · simp only [hmod, ↓reduceIte, stratCode_encode]
        exact consCode_encode (σ (playHistI σ x n)) (playHistI σ x n)
      · simp only [hmod, ↓reduceIte]
        exact consCode_encode (x (n / 2)) (playHistI σ x n)
  have hplay : Rel O (fun n => stepBit (Nat.pair n (histCode n))) :=
    hstepBit.comp ((Rel.of_pr Primrec.id).pair hhist)
  have heq : (fun n => stepBit (Nat.pair n (histCode n))) = cantorBit (playI σ x) := by
    funext n
    rw [hhist_eq n]
    simp only [stepBit, mux, Nat.unpair_pair, playI, cantorBit]
    by_cases hmod : n % 2 = 0
    · simp [hmod, stratCode_encode]
    · simp [hmod]
  rwa [heq] at hplay

/-- History of the play where Player I copies `x` on even moves and Player II follows `τ`. -/
def playHistII (τ : List Bool → Bool) (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => (if n % 2 = 0 then x (n / 2) else τ (playHistII τ x n)) :: playHistII τ x n

/-- Infinite play where Player I copies `x` on even moves and Player II follows `τ`. -/
def playII (τ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then x (n / 2) else τ (playHistII τ x n)

theorem takeRev_playII (τ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) :
    takeRev n (playII τ x) = playHistII τ x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [takeRev_succ, ih]
    rfl

theorem playII_consistent (τ : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) (hn : n % 2 = 1) :
    playII τ x n = τ (takeRev n (playII τ x)) := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [takeRev_playII, playII, ite_eq_right hne]

theorem playII_even (τ : List Bool → Bool) (x : ℕ → Bool) (m : ℕ) :
    playII τ x (2 * m) = x m := by
  have hev : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [playII, hev, hdiv]

theorem playII_turing_ge (τ : List Bool → Bool) (x : ℕ → Bool) :
    cantorOracle x ≤ᵀ cantorOracle (playII τ x) := by
  rw [cantor_le_iff]
  have hpr : Primrec (fun m : ℕ => 2 * m) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hrel := (rel_cantorBit_self (playII τ x)).comp (Rel.of_pr hpr)
  have heq : (fun m => cantorBit (playII τ x) (2 * m)) = cantorBit x := by
    funext m; simp [cantorBit, playII_even]
  rwa [heq] at hrel

theorem playII_turing_le (τ : List Bool → Bool) (x : ℕ → Bool)
    (h : cantorOracle (stratCode τ) ≤ᵀ cantorOracle x) :
    cantorOracle (playII τ x) ≤ᵀ cantorOracle x := by
  rw [cantor_le_iff] at h ⊢
  let O := ({cantorOracle x} : Set (ℕ →. ℕ))
  have hx : Rel O (cantorBit x) := rel_cantorBit_self x
  have hmod2 : Rel O (fun u => (Nat.unpair u).1 % 2) :=
    Rel.of_pr (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
  have hdiv2 : Rel O (fun u => (Nat.unpair u).1 / 2) :=
    Rel.of_pr (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
  have hsnd : Rel O (fun u => (Nat.unpair u).2) :=
    Rel.of_pr (Primrec.snd.comp Primrec.unpair)
  let stepBit : ℕ → ℕ := fun u =>
    mux (Nat.pair ((Nat.unpair u).1 % 2)
      (Nat.pair (cantorBit x ((Nat.unpair u).1 / 2)) (cantorBit (stratCode τ) (Nat.unpair u).2)))
  have hstepBit : Rel O stepBit :=
    (Rel.of_pr primrec_mux).comp (hmod2.pair ((hx.comp hdiv2).pair (h.comp hsnd)))
  let stepCode : ℕ → ℕ := fun u => consCode (Nat.pair (stepBit u) (Nat.unpair u).2)
  have hstepCode : Rel O stepCode :=
    (Rel.of_pr primrec_consCode).comp (hstepBit.pair hsnd)
  let histCode : ℕ → ℕ :=
    fun n => n.rec (Encodable.encode ([] : List Bool)) (fun i r => stepCode (Nat.pair i r))
  have hhist : Rel O histCode := Rel.iterate hstepCode (Encodable.encode ([] : List Bool))
  have hhist_eq : ∀ n, histCode n = Encodable.encode (playHistII τ x n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show stepCode (Nat.pair n (histCode n)) = Encodable.encode (playHistII τ x (n + 1))
      rw [ih]
      simp only [stepCode, stepBit, mux, Nat.unpair_pair, playHistII, cantorBit]
      by_cases hmod : n % 2 = 0
      · simp only [hmod, ↓reduceIte]
        exact consCode_encode (x (n / 2)) (playHistII τ x n)
      · simp only [hmod, ↓reduceIte, stratCode_encode]
        exact consCode_encode (τ (playHistII τ x n)) (playHistII τ x n)
  have hplay : Rel O (fun n => stepBit (Nat.pair n (histCode n))) :=
    hstepBit.comp ((Rel.of_pr Primrec.id).pair hhist)
  have heq : (fun n => stepBit (Nat.pair n (histCode n))) = cantorBit (playII τ x) := by
    funext n
    rw [hhist_eq n]
    simp only [stepBit, mux, Nat.unpair_pair, playII, cantorBit]
    by_cases hmod : n % 2 = 0
    · simp [hmod]
    · simp [hmod, stratCode_encode]
  rwa [heq] at hplay

/-- Martin's Borel Cone Theorem on Cantor space `ℕ → Bool`:
every Turing-invariant Borel set either contains a Turing cone or is disjoint from one. -/
theorem martin_borel_cone {B : Set (ℕ → Bool)} (hB : MeasurableSet B)
    (hinv : ∀ x y : ℕ → Bool, cantorOracle x ≡ᵀ cantorOracle y → (x ∈ B ↔ y ∈ B)) :
    (∃ a : ℕ → Bool, ∀ x : ℕ → Bool, cantorOracle a ≤ᵀ cantorOracle x → x ∈ B) ∨
    (∃ a : ℕ → Bool, ∀ x : ℕ → Bool, cantorOracle a ≤ᵀ cantorOracle x → x ∉ B) := by
  rcases borel_determined_cantor hB with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · left
    refine ⟨stratCode σ, fun x hx => ?_⟩
    have hz : playI σ x ∈ B := hσ (playI σ x) (playI_consistent σ x)
    have heq : cantorOracle (playI σ x) ≡ᵀ cantorOracle x :=
      ⟨playI_turing_le σ x hx, playI_turing_ge σ x⟩
    exact (hinv (playI σ x) x heq).mp hz
  · right
    refine ⟨stratCode τ, fun x hx => ?_⟩
    have hz : playII τ x ∉ B := hτ (playII τ x) (playII_consistent τ x)
    have heq : cantorOracle (playII τ x) ≡ᵀ cantorOracle x :=
      ⟨playII_turing_le τ x hx, playII_turing_ge τ x⟩
    exact mt (hinv (playII τ x) x heq).mpr hz

end TruthMines.Martin
