module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparseTrace

/-! Radix enumeration with a nonzero-digit budget. Radix three
encodes a support pair U⊆H by the digits 0,1,2; unrestricted fixed
radix words encode group assignments and measurement tuples. The
successor skips out-of-budget words without forming their integer
values. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

def digitWeight (x : ℕ) : ℕ := if x=0 then 0 else 1

def radixWeight : List ℕ → ℕ
  | [] => 0
  | x::xs => digitWeight x+radixWeight xs

def radixValue (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x+q*radixValue q xs

def radixValid (q : ℕ) (xs : List ℕ) : Prop := ∀ x∈xs,x<q

theorem radixValid_cons {q x : ℕ} {xs : List ℕ} :
    radixValid q (x::xs) ↔ x<q ∧ radixValid q xs := by
  simp [radixValid]

def radixSuccessor (q free : ℕ) : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | x::xs =>
    if x+1<q ∧ (x≠0 ∨ 0<free) then
      some ((x+1)::xs,free-(1-digitWeight x))
    else (radixSuccessor q (free+digitWeight x) xs).map fun (ys,r) => (0::ys,r)

private theorem radixValue_tail_lt {q x y : ℕ} {xs ys : List ℕ}
    (hx : x<q) (h : radixValue q xs<radixValue q ys) :
    radixValue q (x::xs)<radixValue q (y::ys) := by
  have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hh
  simp only [radixValue]
  omega

private theorem radixValue_tail_le {q x y : ℕ} {xs ys : List ℕ}
    (hy : y<q) (h : radixValue q (x::xs)≤radixValue q (y::ys)) :
    radixValue q xs≤radixValue q ys := by
  by_contra! hn
  exact (radixValue_tail_lt hy hn).not_ge h

theorem radixValue_injective {q : ℕ} {xs ys : List ℕ}
    (hx : radixValid q xs) (hy : radixValid q ys) (hl : xs.length=ys.length)
    (hv : radixValue q xs=radixValue q ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hx,hxs⟩ := radixValid_cons.mp hx
      obtain ⟨hy,hys⟩ := radixValid_cons.mp hy
      have he := le_antisymm (radixValue_tail_le hy hv.le) (radixValue_tail_le hx hv.ge)
      have hxy : x=y := by simp only [radixValue,he] at hv; omega
      rw [hxy,ih hxs hys (by simpa using hl) he]

private theorem digitWeight_le (x : ℕ) : digitWeight x≤1 := by unfold digitWeight; split <;> omega

private theorem radixSuccessor_carry_tail {q free x z : ℕ} {xs zs : List ℕ}
    (hx : x<q) (hz : z<q) (hxs : radixValid q xs) (hzs : radixValid q zs)
    (hcarry : ¬(x+1<q ∧ (x≠0 ∨ 0<free)))
    (hl : zs.length=xs.length) (hc : radixWeight (z::zs)≤radixWeight (x::xs)+free)
    (hv : radixValue q (x::xs)<radixValue q (z::zs)) :
    radixValue q xs<radixValue q zs := by
  have hle := radixValue_tail_le hz hv.le
  by_contra! hn
  have he := le_antisymm hle hn
  have htail := radixValue_injective hxs hzs hl.symm he
  subst zs
  simp only [radixValue] at hv
  have hlt : x<z := by omega
  apply hcarry
  refine ⟨by omega,?_⟩
  by_cases h : x=0
  · right
    simp [radixWeight,digitWeight,h,show z≠0 by omega] at hc
    omega
  · exact Or.inl h

/-- Complete exact order specification of the bounded radix carry. -/
theorem radixSuccessor_correct (q : ℕ) (hq : 1<q) (xs : List ℕ) (hx : radixValid q xs) (free : ℕ) :
    match radixSuccessor q free xs with
    | none => ∀ ys : List ℕ, radixValid q ys → ys.length=xs.length →
        radixWeight ys≤radixWeight xs+free → radixValue q ys≤radixValue q xs
    | some (ys,r) => radixValid q ys ∧ ys.length=xs.length ∧
        radixWeight ys+r=radixWeight xs+free ∧
        radixValue q xs<radixValue q ys ∧
        ∀ zs : List ℕ, radixValid q zs → zs.length=xs.length →
          radixWeight zs≤radixWeight xs+free → radixValue q xs<radixValue q zs →
          radixValue q ys≤radixValue q zs := by
  induction xs generalizing free with
  | nil =>
    intro ys _ hl _
    have he : ys=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    simp [he,radixValue]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := radixValid_cons.mp hx
    by_cases h : x+1<q ∧ (x≠0 ∨ 0<free)
    · simp only [radixSuccessor,ite_eq_left h]
      refine ⟨radixValid_cons.mpr ⟨h.1,hxs⟩,rfl,?_,?_,?_⟩
      · simp only [radixWeight,digitWeight,show x+1≠0 by omega,ite_false]
        rcases h.2 with hn|hp
        · simp [hn]
        · split <;> omega
      · simp [radixValue]
      · intro zs _ _ _ hv
        simp only [radixValue] at hv ⊢
        omega
    · have hh := ih hxs (free+digitWeight x)
      cases hs : radixSuccessor q (free+digitWeight x) xs with
      | none =>
        rw [hs] at hh
        simp only [radixSuccessor,ite_eq_right h,hs,Option.map_none]
        intro zs hz hl hc
        by_contra! hv
        cases zs with
        | nil => simp at hl
        | cons z zs =>
          obtain ⟨hz,hzs⟩ := radixValid_cons.mp hz
          have hlen : zs.length=xs.length := by simpa using hl
          have hlt := radixSuccessor_carry_tail hx hz hxs hzs h hlen hc hv
          have hw : radixWeight zs≤radixWeight xs+(free+digitWeight x) := by
            simp only [radixWeight] at hc; omega
          exact hlt.not_ge (hh zs hzs hlen hw)
      | some pair =>
        rcases pair with ⟨ys,r⟩
        rw [hs] at hh
        obtain ⟨hy,hl,hc,hv,hm⟩ := hh
        simp only [radixSuccessor,ite_eq_right h,hs,Option.map_some]
        refine ⟨radixValid_cons.mpr ⟨by omega,hy⟩,by simp [hl],?_,radixValue_tail_lt hx hv,?_⟩
        · simp [radixWeight,digitWeight] at hc ⊢; omega
        · intro zs hz hlen hzc hzv
          cases zs with
          | nil => simp at hlen
          | cons z zs =>
            obtain ⟨hz,hzs⟩ := radixValid_cons.mp hz
            have hlen' : zs.length=xs.length := by simpa using hlen
            have hlt := radixSuccessor_carry_tail hx hz hxs hzs h hlen' hzc hzv
            have hw : radixWeight zs≤radixWeight xs+(free+digitWeight x) := by
              simp only [radixWeight] at hzc; omega
            have hle := Nat.mul_le_mul_left q (hm zs hzs hlen' hw hlt)
            simp only [radixValue,zero_add]
            omega

theorem radixWeight_le_length (xs : List ℕ) : radixWeight xs≤xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [radixWeight,List.length_cons]
    have := digitWeight_le x
    omega

end TruthMines.Core.Complexity.SubexponentialSAT
