module

public import TruthMines.Results.RadoBoundedness.CubicRatioColouring

/-!
# Shared first-digit tile verification

A scale cover turns avoidance on one zero-padded digit list into a colouring.
The bit mask records the negatives of the allowed digits modulo the prime.
Both small-prime tiles and projective orbit certificates use this test.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

/-- The nonzero digits of a tile and the multipliers used to cover the units. -/
structure Tile where
  digits : List ℕ
  scales : List ℕ
  deriving Inhabited

def scale (p : ℕ) (T : Tile) {m : ℕ} (i : Fin m) : ZMod p := T.scales.getD i.val 1

def Covers (p m : ℕ) (T : Tile) : Prop :=
  (∀ i : Fin m, scale p T i ≠ 0) ∧ ∀ x : ZMod p, x ≠ 0 →
    ∃ i : Fin m, ∃ u ∈ T.digits, x = scale p T i * u

def Avoids {p : ℕ} (b c : ZMod p) (T : Tile) : Prop :=
  ∀ u ∈ 0::T.digits, ∀ v ∈ 0::T.digits, ∀ w ∈ 0::T.digits,
    (u : ZMod p) + b*v + c*w ≠ 0 ∨ (u = 0 ∧ v = 0 ∧ w = 0)

def Good {p : ℕ} (b c : ZMod p) : Prop :=
  b*c*(1+b)*(1+c)*(b+c)*(1+b+c) ≠ 0

lemma good_symm {p : ℕ} {b c : ZMod p} (h : Good b c) : Good c b := by
  intro h0; apply h; linear_combination h0

theorem good_mod {p : ℕ} [NeZero p] {b c : ZMod p} (h : Good b c) :
    (b.val * c.val * (1 + b.val) * (1 + c.val) * (b.val + c.val) * (1 + b.val + c.val)) % p ≠ 0 := by
  intro h0
  apply h
  have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h0)
  push_cast at hh
  simpa only [ZMod.natCast_zmod_val] using hh

def SafeWith (m : ℕ) {p : ℕ} (a b c : ZMod p) : Prop :=
  ∃ f : ZMod p → Fin m, ∀ i x y z,
    (x=0 ∨ f x=i) → (y=0 ∨ f y=i) → (z=0 ∨ f z=i) →
    (x≠0 ∨ y≠0 ∨ z≠0) → a*x+b*y+c*z ≠ 0

def negMaskOf (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => negMaskOf p us ||| (1 <<< ((p - u % p) % p))

private theorem testBit_negMaskOf {p : ℕ} {ds : List ℕ} {u : ℕ} (hu : u ∈ ds) :
    (negMaskOf p ds).testBit ((p - u % p) % p) = true := by
  induction ds with
  | nil => simp at hu
  | cons a ds ih =>
    simp only [negMaskOf, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hu with rfl | hmem
    · right
      rw [Nat.testBit_shiftLeft]
      simp
    · left; exact ih hmem

def checkTile (p m : ℕ) (T : Tile) : Bool :=
  T.scales.length ≤ m &&
  T.scales.all (fun s => s % p != 0) &&
  T.digits.all (fun u => u % p != 0) &&
  let cov := T.scales.flatMap fun s => T.digits.map fun u => (s * u) % p
  (List.range (p - 1)).all fun r => cov.contains (r + 1)

def safeBlockMask (p b c : ℕ) (D : List ℕ) (nmask : ℕ) : Bool :=
  D.all fun v => D.all fun w => (v == 0 && w == 0) || !nmask.testBit ((b * v + c * w) % p)

theorem zero_of_mask {p b c : ℕ} [NeZero p] {D : List ℕ}
    (hs : safeBlockMask p b c D (negMaskOf p D) = true)
    {u v w : ℕ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D)
    (eqn : (u : ZMod p) + b * v + c * w = 0) :
    (u : ZMod p) = 0 ∧ v = 0 ∧ w = 0 := by
  simp only [safeBlockMask, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hs
  rcases hs v hv w hw with ⟨rfl, rfl⟩ | hbit
  · simpa using eqn
  · have H : -(u : ZMod p) = ↑(b * v + c * w) := by
      push_cast
      linear_combination -eqn
    have hval : (p - u % p) % p = (b * v + c * w) % p := by
      simpa only [ZMod.neg_val', ZMod.val_natCast] using congrArg ZMod.val H
    have htrue := testBit_negMaskOf (p := p) hu
    rw [hval] at htrue
    exact Bool.noConfusion (htrue.symm.trans hbit)

theorem avoids_of_mask {p m b c : ℕ} [NeZero p] {T : Tile}
    (ht : checkTile p m T = true)
    (hs : safeBlockMask p b c (0 :: T.digits) (negMaskOf p (0 :: T.digits)) = true) :
    Avoids (b : ZMod p) c T := by
  simp only [checkTile, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at ht
  intro u hu v hv w hw
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨hz, rfl, rfl⟩ := zero_of_mask hs hu hv hw (not_not.mp h)
  rcases List.mem_cons.mp hu with rfl | hu'
  · exact ⟨rfl, rfl, rfl⟩
  · exact (ht.1.2 _ hu' (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hz))).elim

theorem covers_of_checkTile {p m : ℕ} (hp : p.Prime) {T : Tile}
    (hcov : checkTile p m T = true) : Covers p m T := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [checkTile, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne] at hcov
  obtain ⟨⟨⟨hlen, hsnz⟩, _hdnz⟩, hcover⟩ := hcov
  have hfind : ∀ x : ZMod p, x ≠ 0 →
      ∃ i : Fin m, ∃ u ∈ T.digits, x = (T.scales.getD i.val 1 : ZMod p) * u := by
    intro x hx
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hv => hx ((ZMod.val_eq_zero x).mp hv))
    have hlt : x.val - 1 < p - 1 := by have := x.val_lt; omega
    have hmem := List.contains_iff_mem.mp (hcover (x.val - 1) hlt)
    rw [Nat.sub_add_cancel hpos] at hmem
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hmem
    obtain ⟨u, hu', heq⟩ := List.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    refine ⟨⟨j, by omega⟩, u, hu', ?_⟩
    have hget : T.scales.getD j 1 = T.scales[j] := by simp [List.getD, hj]
    rw [hget]
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) heq
    simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  have hsc_nz : ∀ i : Fin m, (T.scales.getD i.val 1 : ZMod p) ≠ 0 := by
    intro i h0
    by_cases hi : i.val < T.scales.length
    · have hget : T.scales.getD i.val 1 = T.scales[i.val] := by simp [List.getD, hi]
      rw [hget] at h0
      exact hsnz _ (List.getElem_mem hi)
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
    · have hget : T.scales.getD i.val 1 = 1 := by simp [List.getD, hi]
      rw [hget, Nat.cast_one] at h0
      exact one_ne_zero h0
  exact ⟨hsc_nz, hfind⟩

theorem safe_of_tile {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    {T : Tile} {B C : ZMod p} (cover : Covers p m T) (ok : Avoids B C T) :
    SafeWith m (1 : ZMod p) B C := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨nz,cov⟩ := cover
  let f (x : ZMod p) : Fin m := if h : x=0 then ⟨0,hm⟩ else (cov x h).choose
  have member (i : Fin m) (x : ZMod p) (h : x=0 ∨ f x=i) :
      ∃ u ∈ 0::T.digits, x=scale p T i*u := by
    by_cases hx : x=0
    · exact ⟨0,by simp,by simp [hx]⟩
    · have hi := h.resolve_left hx
      have hx' := (cov x hx).choose_spec
      change ∃ u ∈ T.digits, x=scale p T (cov x hx).choose*u at hx'
      rw [show (cov x hx).choose=i by simpa [f,hx] using hi] at hx'
      obtain ⟨u,hu,hxu⟩ := hx'
      exact ⟨u,List.mem_cons_of_mem _ hu,hxu⟩
  refine ⟨f, ?_⟩
  intro i x y z hx hy hz hn eq
  obtain ⟨u,hu,rfl⟩ := member i x hx
  obtain ⟨v,hv,rfl⟩ := member i y hy
  obtain ⟨w,hw,rfl⟩ := member i z hz
  rcases ok u hu v hv w hw with hbad | ⟨rfl,rfl,rfl⟩
  · apply hbad
    have H : scale p T i * ((u : ZMod p) + B*v + C*w) = 0 := by linear_combination eq
    exact (mul_eq_zero.mp H).resolve_left (nz i)
  · simp at hn

/-- Normalize the three coefficients once and apply the first-digit criterion. -/
theorem avoids_of_safe {p m : ℕ} (hp : p.Prime)
    (safe : ∀ B C : ZMod p, Good B C → SafeWith m (1 : ZMod p) B C)
    {a b c : ℤ} (h : ¬(p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c m := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b/A
  let C : ZMod p := c/A
  have prod : A*(b : ZMod p)*c*(A+b)*(A+c)*(b+c)*(A+b+c) ≠ 0 := by
    intro H
    apply h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact H
  have ha : A ≠ 0 := by intro H; simp [H] at prod
  have hb : B*A=b := div_mul_cancel₀ _ ha
  have hc : C*A=c := div_mul_cancel₀ _ ha
  have good : Good B C := by
    intro H
    apply prod
    rw [←hb,←hc]
    linear_combination A^7*H
  obtain ⟨f, H⟩ := safe B C good
  apply avoidsThree_of_first_digit hp f
  intro i x y z hx hy hz hn eqn
  apply H i x y z hx hy hz hn
  rw [one_mul]
  apply (mul_eq_zero.mp (show (x + B * y + C * z) * A = 0 from ?_)).resolve_right ha
  change A * x + (b : ZMod p) * y + (c : ZMod p) * z = 0 at eqn
  rw [← hb, ← hc] at eqn
  linear_combination eqn

end TruthMines.RadoBoundedness.AuxiliaryDigitCertificate
