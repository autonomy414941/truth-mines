import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! # Ternary observations with affine parity -/

namespace TruthMines.SidonAffineParity

private def odd (v : Fin 3) : ZMod 2 := (v.val : ZMod 2)

private lemma odd_one (v : Fin 3) : odd v = 1 ↔ v = 1 := by
  fin_cases v <;> decide

private lemma bits (v : Fin 3) (h : odd v ≠ 1) : v = 0 ∨ v = 2 := by
  fin_cases v
  · exact Or.inl rfl
  · exact False.elim (h (by decide))
  · exact Or.inr rfl

/-- An injection into ternary strings whose parity is affine has no more
states than there are binary strings of the same length. -/
theorem card_le_of_affine_parity
    {X : Type*} [AddCommGroup X] [Fintype X] {k : ℕ}
    (f : X → Fin k → Fin 3) (hf : Function.Injective f)
    (L : X →+ (Fin k → ZMod 2)) (a : Fin k → ZMod 2)
    (hL : ∀ x i, odd (f x i) = L x i + a i) :
    Fintype.card X ≤ 2 ^ k := by
  classical
  let S (x : X) := Finset.univ.filter fun i : Fin k => odd (f x i) = 1
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset X)
    (fun x => (S x).card) ⟨0, Finset.mem_univ _⟩
  -- Choose a representative as a function of the observed pattern, not x.
  let pat (x : X) : (S p) → ZMod 2 := fun i => odd (f x i)
  let rep (u : (S p) → ZMod 2) : X :=
    if h : ∃ x, pat x = u then Classical.choose h else 0
  have hrep (x : X) : pat (rep (pat x)) = pat x := by
    have h : ∃ y, pat y = pat x := ⟨x, rfl⟩
    change pat (if h : ∃ y, pat y = pat x then Classical.choose h else 0) = pat x
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let t (x : X) := x - rep (pat x) + p
  have ht (x : X) : S (t x) = S p := by
    apply Finset.eq_of_subset_of_card_le _ (hp _ (Finset.mem_univ _))
      |>.symm
    · intro i hi
      have hh := congrFun (hrep x) ⟨i, hi⟩
      change odd (f (rep (pat x)) i) = odd (f x i) at hh
      simp only [hL, add_left_inj] at hh
      have he : odd (f (t x) i) = odd (f p i) := by
        simp [t, hL, map_add, map_sub, ← hh]
      simpa [S, he] using hi
  let enc (x : X) (i : Fin k) : ZMod 2 :=
    if i ∈ S p then odd (f x i) else if f (t x) i = 0 then 0 else 1
  have hinj : Function.Injective enc := by
    intro x y hxy
    have hpat : pat x = pat y := by
      funext i
      have h := congrFun hxy (i : Fin k)
      simpa [enc, i.property, pat] using h
    have hft : f (t x) = f (t y) := by
      funext i
      by_cases hi : i ∈ S p
      · have hx : i ∈ S (t x) := by rwa [ht]
        have hy : i ∈ S (t y) := by rwa [ht]
        exact ((odd_one _).mp (by simpa [S] using hx)).trans
          (((odd_one _).mp (by simpa [S] using hy)).symm)
      · have hx : odd (f (t x) i) ≠ 1 := by
          intro hx
          exact hi (ht x ▸ (by simpa [S] using hx : i ∈ S (t x)))
        have hy : odd (f (t y) i) ≠ 1 := by
          intro hy
          exact hi (ht y ▸ (by simpa [S] using hy : i ∈ S (t y)))
        have h := congrFun hxy i
        rcases bits _ hx with ex | ex <;> rcases bits _ hy with ey | ey <;>
          simp [enc, hi, ex, ey] at h ⊢
    exact sub_left_injective (by simpa only [t, hpat] using add_right_cancel (hf hft))
  simpa using Fintype.card_le_of_injective enc hinj


abbrev Input (d : ℕ) := ZMod 2 × (Fin d → ZMod 2)

def lead (d : ℕ) : (Fin d → ZMod 2) →+ Input d where
  toFun x := (0, x)
  map_zero' := rfl
  map_add' _ _ := by rfl

def flip (d : ℕ) : Input d := (1, fun _ => 1)

private def pairCount (a b : ZMod 2) : Fin 3 :=
  ⟨a.val + b.val, by
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    omega⟩

private lemma odd_count (a b : ZMod 2) : odd (pairCount a b) = a + b := by
  simp [odd, pairCount, Nat.cast_add]

/-- Systematic graph Sidon property for coordinatewise integer sums. -/
def SystematicSidon {d k : ℕ} (F : Input d → Fin k → ZMod 2) : Prop :=
  ∀ x y u v : Input d,
    x.1.val + y.1.val = u.1.val + v.1.val →
    (∀ i, (x.2 i).val + (y.2 i).val = (u.2 i).val + (v.2 i).val) →
    (∀ i, (F x i).val + (F y i).val = (F u i).val + (F v i).val) →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

private lemma flip_count (a : ZMod 2) : a.val + (a + 1).val = 1 := by
  fin_cases a <;> decide

/-- The systematic length-two-minus-one bound only needs affine parity along
the full complement direction. -/
theorem systematic_length_of_affine_parity {d k : ℕ}
    (F : Input d → Fin k → ZMod 2) (h : SystematicSidon F)
    (L : (Fin d → ZMod 2) →+ (Fin k → ZMod 2)) (a : Fin k → ZMod 2)
    (ha : ∀ x i, F (lead d x) i + F (lead d x + flip d) i = L x i + a i) :
    d ≤ k := by
  let f (x : Fin d → ZMod 2) (i : Fin k) :=
    pairCount (F (lead d x) i) (F (lead d x + flip d) i)
  have hi : Function.Injective f := by
    intro x y hxy
    have hs := h (lead d x) (lead d x + flip d) (lead d y) (lead d y + flip d)
      rfl (fun i => (flip_count (x i)).trans (flip_count (y i)).symm)
      (fun i => congrArg Fin.val (congrFun hxy i))
    rcases hs with hs | hs
    · exact congrArg Prod.snd hs.1
    · have hh := congrArg Prod.fst hs.1
      change (0 : ZMod 2) = 0 + 1 at hh
      simp at hh
  have hz := card_le_of_affine_parity f hi L a (fun x i => (odd_count _ _).trans (ha x i))
  have hpow : 2 ^ d ≤ 2 ^ k := by simpa [Fintype.card_fun, ZMod.card] using hz
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow


private lemma bit_double (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- A systematic integer-Sidon code with d+1 input bits and k quadratic
parity-output bits must have k at least d. The expression c + A(x) + B(x,x)
includes every quadratic Boolean vector function. -/
theorem systematic_length_of_quadratic {d k : ℕ}
    (c : Fin k → ZMod 2)
    (A : Input d →+ (Fin k → ZMod 2))
    (B : Input d →+ (Input d →+ (Fin k → ZMod 2)))
    (h : SystematicSidon fun x => c + A x + B x x) :
    d ≤ k := by
  let D : Input d →+ (Fin k → ZMod 2) :=
    B (flip d) + {
      toFun := fun x => B x (flip d)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  apply systematic_length_of_affine_parity _ h (D.comp (lead d))
    (A (flip d) + B (flip d) (flip d))
  intro x i
  simp only [D, AddMonoidHom.comp_apply, map_add, AddMonoidHom.add_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
  calc
    _ = (c i + c i) + (A (lead d x) i + A (lead d x) i) +
        (B (lead d x) (lead d x) i + B (lead d x) (lead d x) i) +
        (B (flip d) (lead d x) i + B (lead d x) (flip d) i +
          (A (flip d) i + B (flip d) (flip d) i)) := by abel
    _ = _ := by simp only [bit_double, zero_add]

end TruthMines.SidonAffineParity
