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
