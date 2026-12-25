module

public import Mathlib.Tactic.Ring
public import TruthMines.Results.MolsSmallOrderBounds.SignedDevelopment

/-!
# 18 columns from a 5-bit vector space

Use polynomial coordinates modulo `X^5 + X^2 + 1`. Column `i` assigns a row `r`
the high four bits of `x i * r` and the low bit of `b i * r`. For different
slopes `x i` and `x j` only one nonzero row difference can cause a collision
in the high bits. A single bit test at that difference certifies separation.

The kernel checks the property used of polynomial multiplication directly,
without needing a field instance for the 5-bit space.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds.Signed

abbrev High := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
abbrev Bits := ZMod 2 × High

def unpack (n : ℕ) : Bits :=
  (n, ↑(n / 2), ↑(n / 4), ↑(n / 8), ↑(n / 16))

def pack (u : Bits) : ℕ :=
  u.1.val + 2 * u.2.1.val + 4 * u.2.2.1.val + 8 * u.2.2.2.1.val + 16 * u.2.2.2.2.val

def product (u v : Bits) : Bits :=
  let (a,b,c,d,e) := u
  let (f,g,h,i,j) := v
  let w := b*j + c*i + d*h + e*g
  let x := c*j + d*i + e*h
  let y := d*j + e*i
  let z := e*j
  (a*f + w + z, a*g + b*f + x, a*h + b*g + c*f + w + y + z,
    a*i + b*h + c*g + d*f + x + z, a*j + b*i + c*h + d*g + e*f + y)

private lemma product_sub_left (u v r : Bits) :
    product (u - v) r = product u r - product v r := by
  ext <;> dsimp [product] <;> ring

private lemma product_sub_right (u r s : Bits) :
    product u (r - s) = product u r - product u s := by
  ext <;> dsimp [product] <;> ring

/-- The nonzero element in the kernel of the high-bit projection after
multiplication by `u ≠ 0`. The table is checked in `collision_eq`. -/
def collision (u : Bits) : Bits :=
  unpack (([0, 1, 18, 28, 9, 23, 14, 12, 22, 4, 25, 16, 7, 15, 6, 13,
           11, 24, 2, 29, 30, 26, 8, 5, 17, 10, 21, 31, 3, 19, 20, 27] : List ℕ)[pack u]?.getD 0)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
private lemma collision_eq : ∀ u r : Bits, u ≠ 0 → r ≠ 0 →
    (product u r).2 = 0 → r = collision u := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩
  revert a b c d e f g h i j
  decide +kernel

/-- The two multipliers for each column are independent. -/
structure Projection where
  slope : Fin 18 → ℕ
  mask : Fin 18 → ℕ

namespace Projection

variable (P : Projection)

def coarse (i : Fin 18) (r : Bits) : High := (product (unpack (P.slope i)) r).2

def bit (i : Fin 18) (r : Bits) : Bool :=
  decide ((product (unpack (P.mask i)) r).1 ≠ 0)

def accepts (i j : Fin 18) : Bool :=
  let u := unpack (P.slope i) - unpack (P.slope j)
  decide (u ≠ 0) && P.bit i (collision u)

theorem separates_of_accepts {i j : Fin 18} (h : P.accepts i j = true) :
    Separates P.coarse P.bit i j := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  intro r s he
  have hc : P.coarse i r - P.coarse j r = P.coarse i s - P.coarse j s :=
    congrArg Prod.fst he
  have hb : P.bit i r = P.bit i s := congrArg Prod.snd he
  by_contra hrs
  have hz : (product (unpack (P.slope i) - unpack (P.slope j)) (r - s)).2 = 0 := by
    rw [product_sub_right, product_sub_left, product_sub_left]
    exact sub_eq_zero.mpr hc
  have hcol := collision_eq _ _ h.1 (sub_ne_zero.mpr hrs) hz
  have hbit := h.2
  rw [← hcol] at hbit
  have hinj : Function.Injective (fun x : ZMod 2 => decide (x ≠ 0)) := by
    intro x y
    revert x y
    decide +kernel
  have heq : (product (unpack (P.mask i)) r).1 = (product (unpack (P.mask i)) s).1 :=
    hinj hb
  simp [bit, product_sub_right, heq] at hbit

end Projection

variable {q : ℕ} [Fact (Nat.Prime q)]

/-- Check each unordered pair once. -/
def checkPairs (accepts : Fin 18 → Fin 18 → Bool) (a : Fin 18 → ZMod q) : Bool :=
  (List.finRange 18).all fun i =>
    (List.finRange 18).all fun j =>
      if i < j then
        (accepts i j && decide ((a i ^ 2 - a j ^ 2) ^ (q / 2) = 1)) ||
        (accepts j i && decide ((a j ^ 2 - a i ^ 2) ^ (q / 2) = 1))
      else true

instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def hole : OrthogonalArray (ZMod 17 × ZMod 17) 17 18 :=
  fieldProjectiveOA (E := ZMod 17) (Equiv.refl (Fin 17)) (fun s : Fin 16 => (s.succ : Fin 17))
    (fun s => Fin.succ_ne_zero s) (Fin.succ_injective 16)

lemma hole_zero (c : Fin 18) : hole.entry (0,0) c = 0 := by
  revert c
  decide +kernel

theorem lower_bound_of_pairs {coarse : Fin 18 → Bits → High} {bit : Fin 18 → Bits → Bool}
    {accepts : Fin 18 → Fin 18 → Bool}
    (separates : ∀ {i j}, accepts i j = true → Separates coarse bit i j)
    (hq : q % 4 = 3) (a : Fin 18 → ZMod q)
    (ha : checkPairs accepts a = true) : 16 ≤ maxMOLS (16 * q + 1) := by
  let eK : High ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    simp [High, Fintype.card_prod, ZMod.card])
  refine lower_bound (m := q / 2) coarse bit a (by omega)
    ⟨q / 4, by omega⟩ eK (by decide) (by simp [Bits, High, Fintype.card_prod, ZMod.card])
    ?_ hole (0,0) hole_zero
  let edge := fun i j => (a i ^ 2 - a j ^ 2) ^ (q / 2) = 1 ∧ Separates coarse bit i j
  have ordered : ∀ i j, i < j → edge i j ∨ edge j i := by
    intro i j hij
    have h := List.all_eq_true.mp (List.all_eq_true.mp ha i (List.mem_finRange i))
      j (List.mem_finRange j)
    simp only [hij, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hs,hp⟩ | ⟨hs,hp⟩
    · exact .inl ⟨hp, separates hs⟩
    · exact .inr ⟨hp, separates hs⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered i j h
  · exact (ordered j i h).symm

theorem Projection.lower_bound_of_check (P : Projection) (hq : q % 4 = 3)
    (a : Fin 18 → ZMod q) (ha : checkPairs P.accepts a = true) :
    16 ≤ maxMOLS (16 * q + 1) :=
  lower_bound_of_pairs P.separates_of_accepts hq a ha

end TruthMines.Results.MolsSmallOrderBounds.Signed
