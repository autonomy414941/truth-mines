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
