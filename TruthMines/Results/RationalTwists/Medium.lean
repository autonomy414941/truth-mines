module

public import TruthMines.Results.RationalTwists.Blocks
public import TruthMines.Results.RationalTwists.Sublevel

/-!
# Summing the local and real estimates

For Y ≤ y ≤ 2Y put U = X Y^(1/3). As n ≥ 6, the archimedean
restriction implies |form| ≤ 4 U^n. There are O(Y^(3+1/12))
admissible pairs of modulus and residue, each costing O(U²/Y⁴).
The resulting saving Y^(-1/4) is summable on dyadic blocks.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

def limited (F : ℤ[X]) (n : ℕ) (X : ℝ) (p : Point) (y : ℕ) :=
  0 < y ∧ y^2 ∣ (form F n p).natAbs ∧ |(form F n p : ℝ)| ≤ X^n*(y : ℝ)^2

def medium (F : ℤ[X]) (n : ℕ) (X : ℝ) (z : Point × ℕ) :=
  prim z.1 ∧ limited F n X z.1 z.2 ∧ (z.2 : ℝ)^2 ≤ X ∧ (z.2 : ℝ)^2 * ht z.1^2 ≤ X^3

private lemma scale_bound {X Y y : ℝ} (h6 : 6 ≤ n) (hx : 0 ≤ X) (hY : 1 ≤ Y)
    (hy : 0 ≤ y) (hy' : y ≤ 2*Y) :
    X^n*y^2 ≤ 4*(X*Y^(1/3:ℝ))^n := by
  have hp := zero_lt_one.trans_le hY
  have h : Y^2 ≤ (Y^(1/3:ℝ))^n := by
    rw [← rpow_mul_natCast hp.le,← rpow_two]
    have hn : (6:ℝ) ≤ n := by exact_mod_cast h6
    exact rpow_le_rpow_of_exponent_le hY (by linarith)
  calc
    _ ≤ X^n*(2*Y)^2 := by gcongr
    _ = 4*(X^n*Y^2) := by ring
    _ ≤ _ := by rw [mul_pow]; gcongr

private lemma multiply_cost {A C X Y : ℝ} (hy : 0 < Y) :
    A*Y^(3+2*(1/24:ℝ)) * (C*(X*Y^(1/3:ℝ))^2/Y^4) =
      A*C*X^2 * Y^(-(1/4:ℝ)) := by
  rw [mul_pow,← rpow_mul_natCast hy.le]
  calc
    _ = A*C*X^2*(Y^(3+2*(1/24:ℝ))*Y^((1/3:ℝ)*(↑(2:ℕ):ℝ))/Y^4) := by ring
    _ = _ := by
      rw [← rpow_add hy,← rpow_natCast Y 4,← rpow_sub hy]
      norm_num

include f in
private lemma block_bound (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
      Bound (fun z => medium F n X z ∧ Y ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2*Y)
        (C*X^2 * Y^(-(1/4:ℝ))) := by
  obtain ⟨A,hA,h⟩ := block_size f hn hu (show (0:ℝ) < 1/24 by norm_num)
  obtain ⟨C,hC,hc⟩ := sublevel hf hn hu h6
  refine ⟨A*C,by positivity,?_⟩
  intro X Y hX hY
  have hx := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  let U := X*Y^(1/3:ℝ)
  have he : X ≤ U := le_mul_of_one_le_right hx.le (one_le_rpow hY (by norm_num))
  have hu' := hx.trans_le he
  let P (z : Point × ℕ) := inBlock F n Y z ∧ (z.2 : ℝ)^2 ≤ X
  have hb : Bound P (A*Y^(3+2*(1/24:ℝ))) := (h Y hY).mono (fun _ hz => hz.1)
  let R (i z : Point × ℕ) := i.2 = z.2 ∧ congr (i.2^2) z.1 i.1 ∧
    |(form F n z.1 : ℝ)| ≤ 4*U^n ∧ ((i.2^2 : ℕ) : ℝ)*ht z.1^2 ≤ U^3
  have hg (i : Point × ℕ) (hi : P i) : Bound (R i) (C*U^2/Y^4) := by
    have hm : 0 < i.2 := Nat.cast_pos (α := ℝ) |>.mp (hy.trans_le hi.1.1)
    have hmu : ((i.2^2 : ℕ) : ℝ) ≤ U := by rw [Nat.cast_pow]; exact hi.2.trans he
    have hle : Y^4 ≤ ((i.2^2 : ℕ) : ℝ)^2 := by
      rw [Nat.cast_pow,← pow_mul]
      exact pow_le_pow_left₀ hy.le hi.1.1 4
    have hi' := hc (i.2^2) i.1 U (by positivity) hmu
    apply ((hi'.weaken (div_le_div_of_nonneg_left (by positivity) (by positivity) hle)).map
      (fun p => (p,i.2))).mono
    exact fun z hz => ⟨z.1,hz.2,Prod.ext rfl hz.1⟩
  rw [← multiply_cost hy]
  apply (hb.index (by positivity : 0 ≤ C*U^2/Y^4) hg).mono
  rintro ⟨p,y⟩ ⟨⟨hp,⟨_,hd,hb⟩,h₁,h₂⟩,h₃,h₄⟩
  have hr := residue_congr (y^2) p
  refine ⟨(residue (y^2) p,y),⟨⟨h₃,h₄,p,hp,hd,rfl⟩,h₁⟩,rfl,⟨hr.1.symm,hr.2.symm⟩,
    hb.trans (scale_bound h6 hx.le hY (Nat.cast_nonneg _) h₄),?_⟩
  rw [Nat.cast_pow]
  exact h₂.trans (pow_le_pow_left₀ hx.le he _)

include f in
theorem medium_tail (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      Bound (fun p => ∃ y : ℕ, medium F n X (p,y) ∧ T ≤ y)
        (C*X^2 * T^(-(1/4:ℝ))) := by
  obtain ⟨C,hC,h⟩ := block_bound f hf hn hu h6
  have hq : -(1/4:ℝ) < 0 := by norm_num
  refine ⟨geometric (-(1/4))*C,mul_pos (geometric_pos hq) hC,?_⟩
  intro X T hX hT
  rw [mul_assoc (geometric _)]
  apply ((Bound.dyadic (fun z : Point × ℕ => (z.2 : ℝ)) hq
    (by positivity : 0 ≤ C*X^2) hT (fun Y hY => h X Y hX (hT.trans hY))).map Prod.fst).mono
  rintro p ⟨y,hy⟩
  exact ⟨(p,y),hy,rfl⟩

end RationalTwists
