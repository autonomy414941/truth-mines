/-- The two independent switches on an alternating hexagon have trivial
monodromy. In each of the two three-edge subsequences the state of the
opposite switch determines the edge colour. If that subsequence is
monochromatic, and the switches close, all switch bits are zero. -/
theorem hexagon_switches
    (a₀ b₀ a₁ b₁ a₂ b₂ : Bool)
    (ca : (a₀ != a₁) = a₂)
    (cb : (b₀ != b₁) = b₂)
    (A₁ : b₀ = false)
    (A₂ : (b₀ != b₁) = false)
    (B₁ : (a₀ != a₁) = a₀)
    (B₂ : ((a₀ != a₁) != a₂) = a₀) :
    a₀ = false ∧ b₀ = false ∧ a₁ = false ∧ b₁ = false ∧
    a₂ = false ∧ b₂ = false := by
  cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;> cases a₂ <;>
    cases b₂ <;> simp_all

def hits (xs : List Bool) (b : Bool) : Nat :=
  (xs.filter (fun x => x == b)).length

theorem three_no_singleton (a b c : Bool)
    (h₀ : hits [a,b,c] false ≠ 1)
    (h₁ : hits [a,b,c] true ≠ 1) : a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [hits]

theorem hexagon_no_singleton
    (a₀ b₀ a₁ b₁ a₂ b₂ : Bool)
    (ca : (a₀ != a₁) = a₂)
    (cb : (b₀ != b₁) = b₂)
    (hA : ∀ b : Bool, hits [false,b₀,b₀ != b₁] b ≠ 1)
    (hB : ∀ b : Bool, hits [a₀,a₀ != a₁,(a₀ != a₁) != a₂] b ≠ 1) :
    a₀ = false ∧ b₀ = false ∧ a₁ = false ∧ b₁ = false ∧
    a₂ = false ∧ b₂ = false := by
  have A := three_no_singleton _ _ _ (hA false) (hA true)
  have B := three_no_singleton _ _ _ (hB false) (hB true)
  exact hexagon_switches a₀ b₀ a₁ b₁ a₂ b₂ ca cb A.1.symm
    (A.2.symm.trans A.1.symm) B.1.symm (B.2.symm.trans B.1.symm)

/-- One changed coordinate at precisely one step of a walk forbids closure. -/
theorem one_change_no_closure {α : Type} (f : Nat → α)
    (n k : Nat) (hk : k < n)
    (change : f k ≠ f (k+1))
    (fixed : ∀ i, i < n → i ≠ k → f i = f (i+1)) :
    f 0 ≠ f n := by
  have constantOn : ∀ m, m ≤ n → (∀ i, i < m → f i = f (i+1)) → f 0 = f m := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
        intro hmn hs
        exact (ih (Nat.le_trans (Nat.le_succ m) hmn)
          (fun i hi => hs i (Nat.lt_trans hi (Nat.lt_succ_self m)))).trans
          (hs m (Nat.lt_succ_self m))
  have hleft : f 0 = f k :=
    constantOn k (Nat.le_of_lt hk)
      (fun i hi => fixed i (Nat.lt_trans hi hk) (Nat.ne_of_lt hi))
  have hright : ∀ m, k+1 ≤ m → m ≤ n → f (k+1) = f m := by
    intro m
    induction m with
    | zero => intro h; exact False.elim (Nat.not_succ_le_zero k h)
    | succ m ih =>
        intro hkm hmn
        rcases Nat.lt_or_eq_of_le hkm with h | h
        · have hm := Nat.le_of_lt_succ h
          exact (ih hm (Nat.le_trans (Nat.le_succ m) hmn)).trans
            (fixed m hmn (Nat.ne_of_gt (Nat.lt_of_succ_le hm)))
        · rw [h]
  intro h
  exact change (hleft.symm.trans (h.trans (hright n hk (Nat.le_refl n)).symm))

def swapNat (i j x : Nat) (enabled : Bool) : Nat :=
  if enabled then (if x = i then j else if x = j then i else x) else x

def squareProduct (u v : Nat) (a b c d : Bool) (x : Nat) : Nat :=
  swapNat 0 1 (swapNat u v (swapNat 0 1 (swapNat u v x d) c) b) a

/-- All distinct pairs of enabled transpositions on their joint support
reduce to the intersecting or the disjoint case by renaming coordinates. -/
theorem square_transport_two_cases (overlap a b c d : Bool)
    (h₀ : squareProduct (if overlap then 1 else 2) (if overlap then 2 else 3)
      a b c d 0 = 0)
    (h₁ : squareProduct (if overlap then 1 else 2) (if overlap then 2 else 3)
      a b c d 1 = 1)
    (h₂ : squareProduct (if overlap then 1 else 2) (if overlap then 2 else 3)
      a b c d 2 = 2)
    (h₃ : squareProduct (if overlap then 1 else 2) (if overlap then 2 else 3)
      a b c d 3 = 3) : a = c ∧ b = d := by
  cases overlap <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [squareProduct, swapNat]
