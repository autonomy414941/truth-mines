module

public import TruthMines.Results.JacobianF11.Corner


/-!
# A finite first-edge argument

Separating two weights by integer linear combinations avoids passing
to real directions or picking a slope by approximation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

/-- Moving a strict inequality to a violated one in a finite family,
there is an interior parameter where all hold and at least one is tight. -/
theorem first_wall {α : Type*} (S : Finset α) (f g : α → ℤ)
    (hf : ∀ a ∈ S, f a < 0) (hg : ∃ a ∈ S, 0 < g a) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
      (∀ a ∈ S, u * f a + v * g a ≤ 0) ∧ ∃ a ∈ S, u * f a + v * g a = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hg
  | @insert a S _ ih =>
    have hf' (b) (hb : b ∈ S) := hf b (Finset.mem_insert_of_mem hb)
    have ha := hf a (Finset.mem_insert_self _ _)
    obtain ⟨u, v, hu, hv, hle, ht⟩ :
        ∃ u v : ℤ, 0 ≤ u ∧ 0 < v ∧ (∀ b ∈ S, u * f b + v * g b ≤ 0) ∧
          (u = 0 ∨ (0 < u ∧ ∃ b ∈ S, u * f b + v * g b = 0)) := by
      by_cases h : ∃ b ∈ S, 0 < g b
      · obtain ⟨u, v, hu, hv, hle, he⟩ := ih hf' h
        exact ⟨u, v, hu.le, hv, hle, Or.inr ⟨hu, he⟩⟩
      push Not at h
      exact ⟨0, 1, le_rfl, by decide, by simpa using h, Or.inl rfl⟩
    by_cases hbad : 0 < u * f a + v * g a
    · have hga : 0 < g a := by
        by_contra! e
        exact hbad.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu ha.le)
          (mul_nonpos_of_nonneg_of_nonpos hv.le e))
      refine ⟨g a, -f a, hga, neg_pos.mpr ha, ?_, a, Finset.mem_insert_self _ _, by ring⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact le_of_eq (by ring)
      apply le_of_mul_le_mul_left _ hv
      rw [mul_zero]
      have h₁ := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr ha.le) (hle b hb)
      have h₂ := mul_nonpos_of_nonneg_of_nonpos hbad.le (hf' b hb).le
      linarith
    have hle' : ∀ b ∈ insert a S, u * f b + v * g b ≤ 0 := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact le_of_not_gt hbad
      exact hle b hb
    rcases ht with rfl | ⟨hp, b, hb, he⟩
    · obtain ⟨b, hb, e⟩ := hg
      have ht' := hle' b hb
      rw [zero_mul, zero_add] at ht'
      exact False.elim ((mul_pos hv e).not_ge ht')
    exact ⟨u, v, hp, hv, hle', b, Finset.mem_insert_of_mem hb, he⟩

variable {r s A B I : ℤ} {m n N J : ℕ} {P Q : LaurentPolyY K}

private def offsets (P : LaurentPolyY K) (A : ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (P.coeff.support.erase (A,N)).image fun p => (p.1 - A, (p.2 : ℤ) - N)

private def test (r s : ℤ) (z : ℤ × ℤ) := r * z.1 + s * z.2

private theorem test_eq (r s A : ℤ) (N : ℕ) (p : ℤ × ℕ) :
    test r s (p.1 - A, (p.2 : ℤ) - N) = weight r s p - (r * A + s * N) := by
  unfold test weight
  dsimp only
  ring

private theorem corner_test (hp : Tip A N P) :
    Corner r s A N P ↔ ∀ p ∈ offsets P A N, test r s p < 0 := by
  constructor
  · intro h p ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    rw [test_eq]
    exact sub_neg.mpr (h.strict q hq hne)
  · intro h
    refine ⟨hp, fun q hq hne => ?_⟩
    have ht := h _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne,hq⟩))
    rwa [test_eq, sub_neg] at ht

private theorem bound_test :
    Bound r s (r * A + s * N) P ↔ ∀ p ∈ offsets P A N, test r s p ≤ 0 := by
  constructor
  · intro h p ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [test_eq]
    exact sub_nonpos.mpr (h _ (Finset.mem_erase.mp hq).2)
  · intro h q hq
    by_cases he : q = (A,N)
    · subst q; exact le_rfl
    have ht := h _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,hq⟩))
    rwa [test_eq, sub_nonpos] at ht

private theorem scale_test :
    Bound r s (m * (r * I + s * J)) P ↔
      ∀ p ∈ offsets P (m * I) (m * J), test r s p ≤ 0 := by
  rw [← bound_test, show r * (m * I) + s * (↑(m * J : ℕ) : ℤ) =
    m * (r * I + s * J) by push_cast; ring]

/-- A nonintegral first face cannot intervene if it always has a single root. -/
theorem advance [CharZero K] {r₀ s₀ r₁ s₁ : ℤ}
    (hp : Corner r₀ s₀ (m * I) (m * J) P) (hq : Corner r₀ s₀ (n * I) (n * J) Q)
    (hpos : 0 < m * J)
    (hstep : ∀ u v : ℤ, 0 < u → 0 < v →
      ∀ r s : ℤ, r = u * r₀ + v * r₁ → s = u * s₀ + v * s₁ →
        Bound r s (m * (r * I + s * J)) P → Bound r s (n * (r * I + s * J)) Q →
        r ≠ 0 ∧ ¬r ∣ s ∧ Single r s (r * I + s * J) J m n P Q) :
    Bound r₁ s₁ (m * (r₁ * I + s₁ * J)) P ∧ Bound r₁ s₁ (n * (r₁ * I + s₁ * J)) Q := by
  let S := offsets P (m * I) (m * J) ∪ offsets Q (n * I) (n * J)
  have cf (r s) : (Corner r s (m * I) (m * J) P ∧ Corner r s (n * I) (n * J) Q) ↔
      ∀ z ∈ S, test r s z < 0 := by
    rw [corner_test hp.tip, corner_test hq.tip]
    exact Finset.forall_mem_union.symm
  have bf (r s) : (Bound r s (m * (r * I + s * J)) P ∧
      Bound r s (n * (r * I + s * J)) Q) ↔ ∀ z ∈ S, test r s z ≤ 0 := by
    rw [scale_test, scale_test]
    exact Finset.forall_mem_union.symm
  rw [bf]
  by_contra! hn
  obtain ⟨u, v, hu, hv, hle, t, ht, he⟩ :=
    first_wall S (test r₀ s₀) (test r₁ s₁) ((cf _ _).mp ⟨hp,hq⟩) hn
  let r := u * r₀ + v * r₁
  let s := u * s₀ + v * s₁
  have htest (z) : test r s z = u * test r₀ s₀ z + v * test r₁ s₁ z := by
    unfold r s test; ring
  obtain ⟨b₁,b₂⟩ := (bf r s).mpr (fun z hz => (htest z).trans_le (hle z hz))
  obtain ⟨hr,hd,hs⟩ := hstep u v hu hv r s rfl rfl b₁ b₂
  have ht' := (cf r s).mp (hs.vertex hr hd hpos b₁ b₂) t ht
  rw [htest, he] at ht'
  exact (lt_irrefl _) ht'

end
end TruthMines.JacobianF11
