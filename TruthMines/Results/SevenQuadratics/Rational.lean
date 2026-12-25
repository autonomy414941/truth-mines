module

public import TruthMines.Results.SevenQuadratics.Spacing

/-!
Partition the sampled frequencies by a reduced denominator and a unit
interval for the absolute offset in units of X⁻². Both endpoints 0 and
1 are allowed when the reduced denominator is one.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {X q M B a J : ℕ}

lemma pigeon_approx (hB : 0 < B) (hX : 0 < X) (a : ℕ) :
    ∃ (q r : ℕ), 0 < q ∧ q ≤ X ∧ |(q:ℤ)*a - r*((B:ℤ)*X)| ≤ B := by
  let L := B*X
  let b := fun t : ℕ ↦ t*a % L / B
  have hb (t : ℕ) (_ : t ∈ range (X+1)) : b t ∈ range X := by
    rw [mem_range]
    exact (Nat.div_lt_iff_lt_mul hB).mpr (by
      rw [mul_comm X]; exact Nat.mod_lt _ (Nat.mul_pos hB hX))
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa only [card_range] using Nat.lt_succ_self X : #(range X) < #(range (X+1))) hb
  wlog hij' : i < j generalizing i j
  · exact this j hj i hi hij.symm he.symm (by omega)
  refine ⟨j-i,j*a/L-i*a/L,by omega,by have := mem_range.mp hj; omega,?_⟩
  have hdiv : i*a/L ≤ j*a/L := Nat.div_le_div_right (Nat.mul_le_mul_right _ hij'.le)
  rw [Int.natCast_sub hij'.le,Int.natCast_sub hdiv]
  have hid (t : ℕ) : (t:ℤ)*a = (t*a/L:ℕ) * ((B:ℤ)*X) + ↑(t*a%L) := by
    exact_mod_cast (show t*a = t*a/L * (B*X) + t*a%L by
      rw [mul_comm (t*a/L)]; exact (Nat.div_add_mod _ L).symm)
  have heq : ((j:ℤ)-i)*a - ((j*a/L:ℕ)-(i*a/L:ℕ) : ℤ)*((B:ℤ)*X) =
      (j*a%L:ℕ) - (i*a%L:ℕ) := by linear_combination hid j - hid i
  rw [heq,abs_le]
  have he' : j*a%L/B = i*a%L/B := he.symm
  have ht := Nat.div_add_mod (j*a%L) B
  rw [he'] at ht
  have := Nat.div_add_mod (i*a%L) B
  have := Nat.mod_lt (j*a%L) hB
  have := Nat.mod_lt (i*a%L) hB
  omega

lemma reduced_approx (hB : 0 < B) (hX : 0 < X) (ha : a < B*X) :
    ∃ (q r : ℕ), 0 < q ∧ q ≤ X ∧ r ≤ q ∧ r.Coprime q ∧
      |(q:ℤ)*a - r*((B:ℤ)*X)| ≤ B := by
  obtain ⟨n,m,hn,hn',hd⟩ := pigeon_approx hB hX a
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have hm : m ≤ n := by
    have h1 : (n:ℤ)*a < n*((B:ℤ)*X) := by exact_mod_cast Nat.mul_lt_mul_of_pos_left ha hn
    have h2 : (B:ℤ) ≤ B*(X:ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right B hX
    by_contra! h
    have h3 : ((n:ℤ)+1)*(B*X:ℤ) ≤ m*(B*X:ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right (B*X) h
    linarith [(abs_le.mp hd).1]
  have hgn : n/g*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgm : m/g*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  refine ⟨n/g,m/g,Nat.pos_of_mul_pos_right (by rw [hgn]; exact hn),
    (Nat.div_le_self _ _).trans hn',Nat.div_le_div_right hm,
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  have he : (g:ℤ) * ((n/g:ℕ)* (a:ℤ) - (m/g:ℕ)*((B:ℤ)*X)) =
      (n:ℤ)*a - m*((B:ℤ)*X) := by
    rw [mul_sub, ← mul_assoc,← mul_assoc (g:ℤ) (↑(m/g):ℤ),mul_comm (g:ℤ),mul_comm (g:ℤ),
      ← Nat.cast_mul (n/g) g, ← Nat.cast_mul (m/g) g,hgn,hgm]
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℤ) ≤ g by omega)) ?_
  rw [← abs_of_pos (show (0:ℤ) < g by omega),← abs_mul,he]
  exact hd

abbrev Period (M X : ℕ) := M * X * X
abbrev Sample (M X : ℕ) := ZMod (Period M X)

variable [NeZero M] [NeZero X]

def offset (k : Sample M X) (q r : ℕ) : ℤ := (q:ℤ)*k.val - r*(Period M X : ℤ)

structure Arc (k : Sample M X) (q J r : ℕ) : Prop where
  pos : 0 < q
  den : q ≤ X
  num : r ≤ q
  cop : r.Coprime q
  close : |offset k q r| ≤ (M:ℤ)*X
  lo : (M:ℤ)*q*J ≤ |offset k q r|
  hi : |offset k q r| < (M:ℤ)*q*((J:ℤ)+1)

lemma dirichlet (k : Sample M X) : ∃ q J r, Arc k q J r := by
  obtain ⟨q,r,hq,hq',hr,hc,hd⟩ := reduced_approx
    (Nat.mul_pos (NeZero.pos M) (NeZero.pos X)) (NeZero.pos X) k.val_lt
  let d := (offset k q r).natAbs
  refine ⟨q,d/(M*q),r,hq,hq',hr,hc,?_,?_,?_⟩
  · simpa only [offset, Period, Nat.cast_mul] using hd
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.mul_div_le d (M*q)
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (show d < M*q*(d/(M*q)+1) by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos M) hq)).mp (Nat.lt_succ_self _))

omit [NeZero X] in
lemma Arc.size {k : Sample M X} {r : ℕ} (h : Arc k q J r) : q*J ≤ X := by
  have hl : M * (q*J) ≤ M*X := by
    rw [← mul_assoc]; exact_mod_cast h.lo.trans h.close
  exact Nat.le_of_mul_le_mul_left hl (NeZero.pos M)

end TruthMines.Results.SevenQuadratics
