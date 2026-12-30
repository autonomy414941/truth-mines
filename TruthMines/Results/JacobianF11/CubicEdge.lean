module

public import TruthMines.Results.JacobianF11.Parabola


/-!
# The cubic side down to the critical weight

Above (n,1-m) the top bracket vanishes. At the endpoint it can be nonzero.
Only slopes one and zero can occur strictly between the starting weight
and that endpoint.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {P Q : LaurentPolyY K} {A B D E : K} {m n : ℕ} {r s k : ℤ}

theorem parabola_at (A B D E : K) (hr : 0 < r) (hs : s < 2*r) :
    Bound r s (2*r) (parabola A B D E) ∧
      face r s (2*r) (parabola A B D E) = Polynomial.C A := by
  have h₁ : Bound r s (2*r) (C A * X ^ 2) := by
    rw [← monom_x_sq, mul_comm]; exact bound_xterm _ _ _ _
  have h₂ : Bound r s (2*r-1) (C B * X + C D + C E * Y) := by
    rw [← monom_x]
    exact (((bound_xterm r s 1 B).weaken (by omega)).add
      ((bound_C _ _ D).weaken (by omega))).add (((bound_Y _ _).scale E).weaken (by omega))
  rw [parabola, add_assoc (C A * _), add_assoc (C A * _)]
  refine ⟨h₁.add (h₂.weaken (by omega)), ?_⟩
  rw [face_add, h₂.face_zero (by omega), add_zero, ← monom_x_sq, mul_comm 2 r, face_xterm]

theorem Chart.seed (h : Chart m n P Q A B D E) :
    ∃ a b, Seed m n 1 2 P Q (Polynomial.X ^ 3) a b := by
  have eq (l : ℕ) : (1 : ℤ) * l + 2 * (↑(l * 3 : ℕ) : ℤ) = l * 7 := by omega
  refine ⟨_, _, h.idx, by decide, h.cp.tip, h.cq.tip,
    pow_ne_zero _ Polynomial.X_ne_zero,
    by rw [Polynomial.natTrailingDegree_X_pow]; decide,
    h.cp.bound.weaken (eq _).le, h.cq.bound.weaken (eq _).le, ?_, ?_, ?_⟩
  · rw [h.jac, parabola, ← monom_x_sq, ← monom_x]
    exact (((bound_xterm 1 2 2 A).add ((bound_xterm 1 2 1 B).weaken (by decide))).add
      ((bound_C _ _ D).weaken (by decide))).add ((bound_Y _ _).scale E)
  · rw [← eq m, h.cp.face_eq, ← pow_mul, mul_comm 3 m]
  rw [← eq n, h.cq.face_eq, ← pow_mul, mul_comm 3 n]

theorem Chart.shear (h : Chart m n P Q A B D E) (hk : k = -1 ∨ k = 0) (u : K) :
    ∃ B' D' : K, Chart m n (shearAut k u P) (shearAut k u Q) A B' D' E := by
  have hs : 1 * (-k) < 2 := by omega
  suffices e : ∃ B' D' : K,
      shearAut k u (parabola A B D E) = parabola A B' D' E by
    obtain ⟨B', D', he⟩ := e
    exact ⟨B', D', h.idx, h.ha, h.he, shear_poly h.hp (by omega) _,
      shear_poly h.hq (by omega) _, h.cp.shear (by decide) hs u,
      h.cq.shear (by decide) hs u, by rw [laurentBracket_shearAut, h.jac, he]⟩
  simp only [parabola, map_add, map_mul, map_pow, shearAut_C, shearAut_X, shearAut_Y]
  rcases hk with rfl | rfl
  · refine ⟨B + E*u, D, ?_⟩
    rw [neg_neg, monom_x, C_add, C_mul]
    ring
  refine ⟨B, D + E*u, ?_⟩
  rw [neg_zero, ← C_eq_monom, C_add, C_mul]
  ring

theorem Indices.slopes (h : Indices m n) (hr : 0 < r) (hlo : (1-(m : ℤ))*r < n*s) :
    0 < r + 3*s ∧ 3*r + s < ((m : ℤ) + n) * (r + 3*s) := by
  have hn : 0 < (n : ℤ) := by have := h.five; omega
  have e : (n : ℤ) = 3*m - 1 := by have := h.rel; omega
  rw [e] at hlo ⊢
  constructor
  · apply pos_of_mul_pos_right _ hn.le
    rw [e]
    linarith
  linarith

variable [CharZero K]

theorem Chart.single (h : Chart m n P Q A B D E)
    (hr : 0 < r) (hs : s < 2*r) (hlo : (1-(m : ℤ))*r < n*s)
    (hp : Bound r s (m * (r * 1 + s * 3)) P)
    (hq : Bound r s (n * (r * 1 + s * 3)) Q) :
    Single r s (r * 1 + s * 3) 3 m n P Q := by
  have e : r * 1 + s * 3 = r + 3*s := by ring
  rw [e] at hp hq ⊢
  have v : Visible r s (r + 3*s) 3 m n P Q := by
    apply visible_right hr (I := 1) (by push_cast; ring) (r₀ := 1) (s₀ := 2) (by omega) _ hp hq
    · simpa using h.cp.tip
    · simpa using h.cq.tip
    apply h.cp.bound.weaken
    push_cast; exact le_of_eq (by ring)
  obtain ⟨_, _, seed⟩ := h.seed
  obtain ⟨hd,hgap⟩ := h.idx.slopes hr hlo
  have bj := parabola_at A B D E hr hs
  rw [← h.jac] at bj
  exact v.cubic seed hr hs hd hgap bj.1 h.ha bj.2

theorem Chart.cut (h : Chart m n P Q A B D E) (hk : k = 1 ∨ k = 0)
    (cp : Corner 1 (k+1) m (m*3) P) (cq : Corner 1 (k+1) n (n*3) Q) :
    ∃ (P' Q' : LaurentPolyY K) (B' D' : K), Chart m n P' Q' A B' D' E ∧
      Corner 1 k m (m*3) P' ∧ Corner 1 k n (n*3) Q' := by
  have hm := h.idx.lower
  have hn := h.idx.five
  have b := advance (r₁ := 1) (s₁ := k) (I := 1) (J := 3) (P := P) (Q := Q)
    (m := m) (n := n) (r₀ := 1) (s₀ := k+1) (by simpa using cp) (by simpa using cq)
    (by omega) (by
      intro u v hu hv r s er es hp hq
      have hr : 0 < r := by omega
      have hlo : k*r < s := by rw [er, es]; linarith
      have hhi : s < (k+1)*r := by rw [er, es]; linarith
      have hs : 0 < s := lt_of_le_of_lt (mul_nonneg (by omega) hr.le) hlo
      refine ⟨hr.ne', no_integer_between hr hlo hhi, ?_⟩
      have hw : (1-(m : ℤ))*r < n*s := by
        exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega) hr.le)
          (mul_pos (by omega) hs)
      have hs' : s < 2*r := by rcases hk with rfl | rfl <;> linarith
      norm_num at hp hq ⊢
      simpa using h.single hr hs' hw (by simpa using hp) (by simpa using hq))
  have hs : Single 1 k (1 * 1 + k * (↑(3 : ℕ) : ℤ)) 3 m n P Q := by
    have hw : (1-(m : ℤ))*1 < n*k :=
      lt_of_lt_of_le (by omega : (1-(m : ℤ))*1 < 0) (mul_nonneg (by omega) (by omega))
    simpa only [Nat.cast_ofNat] using h.single (r := 1) (s := k) (by decide) (by omega) hw
      (by simpa only [Nat.cast_ofNat] using b.1) (by simpa only [Nat.cast_ofNat] using b.2)
  obtain ⟨t, p, q⟩ := hs.cut (k := -k) (I := 1) (by decide) (by ring) b.1 b.2
  obtain ⟨B', D', h'⟩ := h.shear (k := -k) (by omega) t
  exact ⟨_, _, _, _, h', by simpa using p, by simpa using q⟩

/-- The full critical bound for each component, including the equality line. -/
theorem Chart.critical (h : Chart m n P Q A B D E) :
    ∃ (P' Q' : LaurentPolyY K) (B' D' : K), Chart m n P' Q' A B' D' E ∧
      Bound n (1-m) (2*m) P' ∧ Bound n (1-m) (2*n) Q' := by
  obtain ⟨_, _, _, _, h₁, p₁, q₁⟩ := h.cut (k := 1) (Or.inl rfl) h.cp h.cq
  obtain ⟨P', Q', B', D', h₀, p₀, q₀⟩ := h₁.cut (k := 0) (Or.inr rfl) p₁ q₁
  have hm : 2 ≤ (m : ℤ) := by exact_mod_cast h.idx.lower
  have hn : (n : ℤ) = 3*m - 1 := by have := h.idx.rel; omega
  have b := advance (r₁ := n) (s₁ := 1-m) (I := 1) (J := 3) (P := P') (Q := Q')
    (m := m) (n := n) (r₀ := 1) (s₀ := 0) (by simpa using p₀) (by simpa using q₀)
    (by omega) (by
      intro u v hu hv r s er es hp hq
      have hr : 0 < r := by have := mul_pos hv (by omega : 0 < (n : ℤ)); omega
      have hs : s < 0 := by rw [es, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg hv (by omega)
      have hl : -1*r < s := by
        have := mul_pos hv (by omega : 0 < (n : ℤ) + (1-m))
        linarith
      have hw : (1-(m : ℤ))*r < n*s := by
        rw [er, es]
        linarith [mul_neg_of_neg_of_pos (by omega : 1-(m : ℤ) < 0) hu]
      refine ⟨hr.ne', no_integer_between hr hl (by linarith), ?_⟩
      norm_num at hp hq ⊢
      simpa using h₀.single hr (by omega) hw (by simpa using hp) (by simpa using hq))
  have he : (n : ℤ) * 1 + (1 - m) * (↑(3 : ℕ) : ℤ) = 2 := by omega
  rw [he, mul_comm (m : ℤ) 2, mul_comm (n : ℤ) 2] at b
  exact ⟨P', Q', B', D', h₀, b⟩

end
end TruthMines.JacobianF11
