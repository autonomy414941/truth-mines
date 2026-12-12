module

public import TruthMines.VanDerWaerdenJacobi.PairedWindows
public import TruthMines.VanDerWaerdenSeventeen.Blocks

/-!
# Two-prime binary colourings

Take the sum modulo two of the two label bits and, for `b = 2`, the
parity of the argument. For a step nonzero at both primes the two
multiplicative shifts are independent. CRT puts the normalized starts
at a common index of the paired words. For a step nonzero at just one
prime the single-word test suffices. Finally flip the colour at zero
to allow one extra endpoint.
-/

@[expose] public section

namespace TruthMines.VanDerWaerdenJacobi

open VanDerWaerdenSeventeen

variable {p q b k u z : ℕ} {v w : ℕ → ℕ}

noncomputable def digit (p : ℕ) (v : ℕ → ℕ) (a : ℕ) :=
  (label 2 (by decide) v (a%p)).val

/-- Dilation of the entire window by the same nonzero step. The offset
`n` in the label is the discrete logarithm of the step. -/
theorem normalize {h : ℕ} (hh : 0 < h) (win : Windows p h b v k u) (g : Generator p u)
    (a d : ℕ) (hd : d%p ≠ 0) :
    ∃ x n : ℕ, ∀ i j : ℕ, j < h → (v j).testBit ((x+i)%p) →
      a+i*d ≠ 0 ∧ (label h hh v ((a+i*d)%p)).val = (j+n)%h := by
  have : Fact p.Prime := ⟨g.prime⟩
  have dn : (d : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    rw [← ZMod.val_natCast, eq, ZMod.val_zero]
  obtain ⟨n, hn⟩ := g.power _ dn
  let x : ZMod p := a / (d : ZMod p)
  refine ⟨x.val, n, ?_⟩
  intro i j hj bit
  have hits (m : ℕ) :
      (v ((j+m)%h)).testBit (((u : ZMod p)^m * (x+i)).val) := by
    induction m with
    | zero =>
      rw [pow_zero, one_mul, Nat.add_zero, Nat.mod_eq_of_lt hj, ← ZMod.natCast_zmod_val x,
        ← Nat.cast_add, ZMod.val_natCast]
      exact bit
    | succ m ih =>
      have next := win.dilate _ (Nat.mod_lt _ hh) _ (ZMod.val_lt _) ih
      rw [Nat.mod_add_mod, Nat.add_assoc] at next
      rw [pow_succ', mul_assoc, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt g.large]
      exact next
  have hit := hits n
  rw [hn, mul_add, mul_div_cancel₀ _ dn, mul_comm (d : ZMod p), ← Nat.cast_mul,
    ← Nat.cast_add, ZMod.val_natCast] at hit
  have lt := Nat.mod_lt (j+n) hh
  refine ⟨?_, label_of_bit win.unique hh lt hit⟩
  intro eq
  rw [eq, Nat.zero_mod, win.unused _ lt] at hit
  contradiction

private theorem both (left : Windows p 2 b v k u) (gp : Generator p u)
    (right : Windows q 2 b w k z) (gq : Generator q z) (co : p.Coprime q)
    (pair : Paired p q v w b k) {a d : ℕ} (dp : d%p ≠ 0) (dq : d%q ≠ 0)
    {t c : ℕ} (ht : t < b) (hc : c < 2) :
    ∃ i < k, a+i*d ≠ 0 ∧ (digit p v (a+i*d) + digit q w (a+i*d) + i*t)%2 = c := by
  obtain ⟨x, m, hp⟩ := normalize (by decide) left gp a d dp
  obtain ⟨y, n, hq⟩ := normalize (by decide) right gq a d dq
  let s := Nat.chineseRemainder co x y
  have lt : s.val < p*q := Nat.chineseRemainder_lt_mul co x y gp.prime.ne_zero gq.prime.ne_zero
  obtain ⟨i, hi, j, hj, l, hl, h₁, h₂, he⟩ :=
    pair _ lt t ht _ (Nat.mod_lt (c+m+n) (by decide : 0 < 2))
  rw [show (s.val+i)%p = (x+i)%p from s.property.1.add_right i] at h₁
  rw [show (s.val+i)%q = (y+i)%q from s.property.2.add_right i] at h₂
  obtain ⟨nz, e⟩ := hp i j hj h₁
  refine ⟨i, hi, nz, ?_⟩
  unfold digit
  rw [e, (hq i l hl h₂).2]
  omega

private theorem single (win : Windows p 2 b v k u) (gp : Generator p u)
    {a d : ℕ} (dp : d%p ≠ 0) (dq : d%q = 0)
    {t c : ℕ} (ht : t < b) (hc : c < 2) :
    ∃ i < k, a+i*d ≠ 0 ∧ (digit p v (a+i*d) + digit q w (a+i*d) + i*t)%2 = c := by
  obtain ⟨i, hi, nz, bit⟩ := win.progression gp a d dp t ht _
    (Nat.mod_lt (c+digit q w a) (by decide : 0 < 2))
  have eq : digit q w (a+i*d) = digit q w a := by
    unfold digit
    rw [Nat.add_mod, Nat.mul_mod, dq, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  refine ⟨i, hi, fun h => nz (by rw [h, Nat.zero_mod]), ?_⟩
  rw [eq, show digit p v (a+i*d) = _ from
    label_of_bit win.unique (by decide) (Nat.mod_lt _ (by decide)) bit]
  omega

private theorem twist {a d i : ℕ} (hb : b = 1 ∨ b = 2) :
    (a+i*d)%b = (a%b+i*(d%b))%2 := by
  rcases hb with rfl | rfl
  · simp [Nat.mod_one]
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod a (i*(d%2)), Nat.mul_mod_mod, Nat.add_mod_mod]

/-- Every step moving in at least one of the two prime coordinates sees
both colours, even after discarding the index zero. -/
private theorem moving (left : Windows p 2 b v k u) (gp : Generator p u)
    (right : Windows q 2 b w k z) (gq : Generator q z) (co : p.Coprime q)
    (pair : Paired p q v w b k) (hb : b = 1 ∨ b = 2)
    {a d : ℕ} (hm : ¬ (d%p = 0 ∧ d%q = 0)) {c : ℕ} (hc : c < 2) :
    ∃ i < k, a+i*d ≠ 0 ∧
      (digit p v (a+i*d) + digit q w (a+i*d) + (a+i*d)%b)%2 = c := by
  have ht := Nat.mod_lt d (by omega : 0 < b)
  have hc' := Nat.mod_lt (c+a%b) (by decide : 0 < 2)
  have hit : ∃ i < k, a+i*d ≠ 0 ∧
      (digit p v (a+i*d) + digit q w (a+i*d) + i*(d%b))%2 = (c+a%b)%2 := by
    by_cases dp : d%p = 0
    · have dq : d%q ≠ 0 := fun h => hm ⟨dp,h⟩
      obtain ⟨i, hi, nz, e⟩ := single (w := v) (a := a) right gq dq dp ht hc'
      exact ⟨i, hi, nz, by rwa [Nat.add_comm (digit p v _)]⟩
    by_cases dq : d%q = 0
    · exact single left gp dp dq ht hc'
    exact both left gp right gq co pair dp dq ht hc'
  obtain ⟨i, hi, nz, e⟩ := hit
  refine ⟨i, hi, nz, ?_⟩
  rw [twist hb]
  omega

/-- An interval of length `(k-1)bpq+1`. The two prime factors are
coprime to one another and to the optional parity factor. -/
theorem product_base (left : Windows p 2 b v k u) (gp : Generator p u)
    (right : Windows q 2 b w k z) (gq : Generator q z) (pair : Paired p q v w b k)
    (co : p.Coprime q) (tw : b.Coprime (p*q)) (hb : b = 1 ∨ b = 2) (hk : 3 ≤ k) :
    Avoids 2 ((k-1)*(b*(p*q))+1) k := by
  let n := b*(p*q)
  have hn : 0 < n := Nat.mul_pos (by omega) (Nat.mul_pos gp.prime.pos gq.prime.pos)
  let f : ℕ → Fin 2 := fun x =>
    ⟨(digit p v x + digit q w x + x%b)%2, Nat.mod_lt _ (by decide)⟩
  let g : ℕ → Fin 2 := fun x => if x = 0 then ⟨1-(f n).val, by omega⟩ else f x
  refine ⟨g, ?_⟩
  intro a d hd bound same
  change a + (k-1)*d < (k-1)*n+1 at bound
  by_cases fixed : d%p = 0 ∧ d%q = 0
  · by_cases db : d%b = 0
    · have dvd : n ∣ d := tw.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero db)
        (co.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero fixed.1)
          (Nat.dvd_of_mod_eq_zero fixed.2))
      have e : d = n := Nat.le_antisymm (Nat.le_of_mul_le_mul_left
        (by omega : (k-1)*d ≤ (k-1)*n) (by omega)) (Nat.le_of_dvd hd dvd)
      have a0 : a = 0 := by rw [e] at bound; omega
      have h := congrArg Fin.val (same 1 (by omega))
      rw [a0, e, Nat.one_mul, Nat.zero_add] at h
      simp only [g, ite_eq_right (by omega : n ≠ 0), ite_eq_left] at h
      omega
    · have parity : b = 2 := by
        rcases hb with e | e
        · rw [e, Nat.mod_one] at db
          contradiction
        exact e
      rw [parity] at db
      have stay (r : ℕ) (u : ℕ → ℕ) (h : d%r = 0) (i : ℕ) :
          digit r u (a+i*d) = digit r u a := by
        unfold digit
        rw [Nat.add_mod, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      have h := congrArg Fin.val ((same 1 (by omega)).trans (same 2 (by omega)).symm)
      simp only [g, ite_eq_right (by omega : a+1*d ≠ 0), ite_eq_right (by omega : a+2*d ≠ 0),
        f, stay p v fixed.1, stay q w fixed.2, parity] at h
      omega
  · obtain ⟨i, hi, nz, e⟩ := moving (a := a) left gp right gq co pair hb fixed
      (by omega : 1-(g a).val < 2)
    change (f (a+i*d)).val = _ at e
    have h := congrArg Fin.val (same i hi)
    rw [show g (a+i*d) = f (a+i*d) from ite_eq_right nz, e] at h
    omega

end TruthMines.VanDerWaerdenJacobi
