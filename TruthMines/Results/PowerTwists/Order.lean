module

public import TruthMines.Results.PowerTwists.Lower
public import TruthMines.Results.PowerTwists.Upper
public import TruthMines.Results.PowerTwists.Geometric
public import TruthMines.Results.PowerTwists.Normalize

/-!
# The order of growth for signed twists

Apply the two bounds to a monic polynomial. On returning to the
original model, scaling changes the two initial terms by fixed
factors. Passing from absolute labels to signed labels costs at
most a factor of two.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

private lemma monotone_twists (F : ℤ[X]) (m : ℕ) :
    Monotone fun D : ℝ => (#(twists F m D) : ℝ) := by
  intro D E he
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨hb,hh⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_box.mpr ((mem_box.mp hb).trans he),hh⟩

/-- Count distinct signed m-free integers d with |d| ≤ D for which
d y^m = F(x) has a rational solution with y ≠ 0. No height restriction
is placed on x or y. The genus condition is r + m + gcd(m,r) < mr. -/
theorem order_of_growth {F : ℤ[X]} {m : ℕ} (hf : (F.map (algebraMap ℤ ℚ)).Separable)
    (hm : 3 ≤ m) (hg : F.natDegree + m + m.gcd F.natDegree < m*F.natDegree) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ D : ℝ in atTop,
      c * D^exponent m F.natDegree * (log D)^logarithms m F.natDegree ≤
        (#(twists F m D):ℝ) ∧
      (#(twists F m D):ℝ) ≤ C * D^exponent m F.natDegree * (log D)^logarithms m F.natDegree := by
  have hm' : 0 < m := by omega
  have hr : 0 < F.natDegree := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hg)
  have hα := (optimum hm' hr).positive
  obtain ⟨G,hG,hg',he,A,B,ha,hb,h⟩ := normalize hm' hf hr
  have hr' : 0 < G.natDegree := he.symm ▸ hr
  have hv : G.natDegree + m + m.gcd G.natDegree < m*G.natDegree := by rwa [he]
  obtain ⟨a,b,c,M,Z,ha',hb',hc,hM,hl⟩ := lower hm' hr' hg' hG hv
  obtain ⟨C,W,hC,hu⟩ := upper (by omega : 2 ≤ m) hr' hg' hG hv
  rw [he] at hl hu
  have hl' (n : ℕ) : c * (b^n)^exponent m F.natDegree * ((n:ℝ)+1)^logarithms m F.natDegree ≤
      (#(twists F m (B*a*b^n)):ℝ) * M + Z := by
    rw [mul_assoc B]
    apply (hl n).trans
    have hh := (h (a*b^n)).2.trans (size_compare F m _).1
    gcongr
  have hu' (n : ℕ) : (#(twists F m (A⁻¹*2^n)):ℝ) ≤
      2*C * ((2:ℝ)^n)^exponent m F.natDegree * ((n:ℝ)+1)^logarithms m F.natDegree + 2*W := by
    have hh := (size_compare F m (A⁻¹*2^n)).2.trans
      (Nat.mul_le_mul_left 2 (h (A⁻¹*2^n)).1)
    rw [mul_inv_cancel_left₀ ha.ne'] at hh
    have ht := Nat.cast_le (α := ℝ) |>.mpr hh
    rw [Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith only [ht,hu n]
  obtain ⟨L,hL,h₁⟩ := extend_lower (monotone_twists F m) (mul_pos hb ha') hb' hα hc hM hl'
  obtain ⟨U,hU,h₂⟩ := extend_upper (monotone_twists F m) (inv_pos.mpr ha)
    (by norm_num : (1:ℝ) < 2) hα (by positivity) hu'
  exact ⟨L,U,hL,hU,h₁.and h₂⟩

end PowerTwists
