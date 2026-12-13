import TruthMines.SquarefulTriples.BrowningVanValckenborgh

/-!
# Missing conics with a prime coefficient

The label (p,1,1) has positive mass. Every represented positive triple
on this conic, however, has height at least p⁶/4. The two factors of
z²-y² cannot share the odd prime p.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Gap

def label (p : ℕ) (hp : 0 < p) : Form := ⟨p,1,1,hp,one_pos,one_pos⟩

variable {p a b y z : ℕ} {B : ℝ}

lemma plus_or_minus (hp : p.Prime) (ho : p ≠ 2) (hy : ¬p ∣ y) (hz : y < z)
    (hd : p^3 ∣ (z-y)*(z+y)) : p^3 ∣ z-y ∨ p^3 ∣ z+y := by
  by_cases h : p ∣ z+y
  · have hm : ¬p ∣ z-y := by
      intro he
      have ht : p ∣ 2*y := by
        rw [show 2*y = z+y-(z-y) by omega]
        exact Nat.dvd_sub h he
      exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((hp.dvd_mul.mp ht).resolve_right hy))
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hm).pow_left 3).dvd_of_dvd_mul_left hd)
  · exact Or.inl (((hp.coprime_iff_not_dvd.mpr h).pow_left 3).dvd_of_dvd_mul_right hd)

lemma bound (hp : p.Prime) (ho : p ≠ 2) (ha : 0 < a) (hc : a.Coprime b)
    (hd : p^3 ∣ a) (hb : y^2 = b) (he : a + b = z^2) : p^3 ≤ 2*z := by
  have hz : y < z := by nlinarith
  have hpy : ¬p ∣ y := by
    intro hy
    apply Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd,?_⟩ hc
    exact hb ▸ (hy.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have ht : (z-y)*(z+y) = a := by
    rw [Nat.sub_mul,mul_add,mul_add]
    exact Nat.sub_eq_of_eq_add (by nlinarith)
  rcases plus_or_minus hp ho hpy hz (ht.symm ▸ hd) with h|h
  · have := Nat.le_of_dvd (by omega : 0 < z-y) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < z+y) h
    omega

lemma no_points (hp : p.Prime) (ho : p ≠ 2) (hB : 2*√B < (p:ℝ)^3) :
    (label p hp.pos).fiber B = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨⟨⟨ha,_,he,hc⟩,hs,_,_⟩,hb,hk⟩ := Form.mem_fiber.mp ht
  have hx : part t.1 = p := congrArg Form.a hk
  have hy : part t.2.1 = 1 := congrArg Form.b hk
  have hz : part t.2.2 = 1 := congrArg Form.c hk
  have hd : p^3 ∣ t.1 := by
    obtain ⟨k,hk⟩ := part_dvd_root ha hs
    have hh := split t.1
    rw [hk,hx] at hh
    exact ⟨k^2,by rw [← hh]; ring⟩
  have h₁ : root t.2.1 ^ 2 = t.2.1 := by simpa [hy] using split t.2.1
  have h₂ : root t.2.2 ^ 2 = t.2.2 := by simpa [hz] using split t.2.2
  have hn := bound hp ho ha hc hd h₁ (he.trans h₂.symm)
  have hl : (root t.2.2 : ℝ) ≤ √B := by
    rw [← h₂,Nat.cast_pow] at hb
    exact Real.le_sqrt_of_sq_le hb
  exact hB.not_ge ((show (p:ℝ)^3 ≤ 2*root t.2.2 by exact_mod_cast hn).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num)))

end SquarefulTriples.Gap
