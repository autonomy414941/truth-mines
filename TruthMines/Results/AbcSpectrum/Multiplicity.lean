module

public import TruthMines.Results.AbcSpectrum.Statement
public import TruthMines.Results.CrossPolytopePacking.Translate
public import TruthMines.Core.NumberTheory.AbcCounting.PrimeWordCollisions

/-!
# Many short multiplicative relations

A forbidden primitive triple rules out just one smaller product for each
larger product. Coloring in increasing order costs at most one more color
than the number of forbidden triples, even when many pairs lead to the
same reduced fraction. The extra color goes into the spherical test.
-/

open Finset Real UniqueFactorizationMonoid TruthMines.Results.CrossPolytopePacking
  TruthMines.Core.NumberTheory.AbcCounting.PrimeWords
open scoped Classical
@[expose] public noncomputable section

namespace TruthMines.Results.AbcSpectrum

/-- Avoid every ratio from the given list on positive inputs through `K`. -/
private lemma avoid (R : Finset Triple) (K : ℕ) :
    ∃ f : ℕ → Fin (#R + 1), ∀ x y, 0 < x → 0 < y → y ≤ K →
      ∀ a b c, (a, b, c) ∈ R → b < c → x * c = y * b → f x ≠ f y := by
  induction K with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ _ hy h => False.elim (hy.not_ge h)⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    let smaller (t : Triple) := g ((k+1) * t.2.1 / t.2.2)
    have hcard : #(R.image smaller) < #(univ : Finset (Fin (#R + 1))) := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le card_image_le
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
    refine ⟨fun n => if n = k+1 then i else g n, ?_⟩
    intro x y hx hy hk a b c ht hbc he
    have hxy : x < y := Nat.lt_of_mul_lt_mul_right
      (he.trans_lt (Nat.mul_lt_mul_of_pos_left hbc hy))
    simp only [ite_eq_right (show x ≠ k+1 by omega)]
    rcases hk.eq_or_lt with rfl | hl
    · rw [ite_eq_left rfl]
      rintro rfl
      apply hi
      refine mem_image.mpr ⟨(a,b,c), ht, ?_⟩
      change g ((k+1) * b / c) = g x
      rw [← he, Nat.mul_div_cancel x (by omega : 0 < c)]
    · rw [ite_eq_right hl.ne]
      exact hg x y hx hy (Nat.le_of_lt_succ hl) a b c ht hbc he

variable {ι W : Type} [Fintype ι] [Fintype W] {s X : ℝ} {F : W → ι → ℕ}
  {p : ι → ℕ} {m : ℕ}

/-- A finite family containing every triple meeting the indicated height and
radical constraints must be large. The second and third entries of a triple
are the reduced numerator and denominator, in increasing order. -/
theorem multiplicity (h : Good s F) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hodd : ∀ i, 2 < p i)
    (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X) (R : Finset Triple)
    (hR : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      m * log 2 ≤ log c → log c ≤ 0.85172 * s * Fintype.card ι * log X →
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) →
      (a, b, c) ∈ R) :
    exp (Fintype.card ι * (log s + 1.99762)) ≤
      ((⌊Fintype.card ι * s^2⌋₊ : ℝ) + 1) * 2^m * (#R + 1) *
        exp (0.10250 * Fintype.card ι) := by
  let n := Fintype.card ι
  let V (w : W) := value p (F w)
  obtain ⟨f, hf⟩ := avoid R (univ.sup V)
  let χ (w : W) : (Fin (⌊n*s^2⌋₊ + 1) × Fin (2^m)) × Fin (#R + 1) :=
    ((⟨∑ i, F w i, Nat.lt_succ_of_le (Nat.le_floor (by
        rw [Nat.cast_sum]
        exact (sum_le_sum (fun i _ => h.bounded w i)).trans_eq (by simp [n])))⟩,
      ⟨V w % 2^m, Nat.mod_lt _ (by positivity)⟩), f (V w))
  by_contra! hsmall
  obtain ⟨x, y, hxy, he, hd⟩ := h.collide id χ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    exact hsmall.trans_le h.many)
  have e : ∑ i, F x i = ∑ i, F y i := congrArg (fun z => z.1.1.val) he
  have hm : V x ≡ V y [MOD 2^m] := by
    change V x % 2^m = V y % 2^m
    exact congrArg (fun z => z.1.2.val) he
  have eq : f (V x) = f (V y) := congrArg Prod.snd he
  simp only [id_eq] at hd
  rw [← wordDist_add, wordDist_comm_of_sum_eq e] at hd
  obtain ⟨a, b, c, ha, hb, hab, hc, hl, hu, hr, hq⟩ :=
    triple_with_ratio hp hinj hodd hX hx (h.inj.ne hxy) hm
      (B := 0.85172 * s * n) (by rw [wordDist_comm_of_sum_eq e]; unfold n; linarith)
      (by unfold n; linarith)
  have ht := hR a b c ha hb hab hc hl hu hr
  have hbc : b < c := by omega
  have hv (w : W) : 0 < V w := value_pos hp _
  have hs (w : W) : V w ≤ univ.sup V := le_sup (mem_univ w)
  rcases hq with hq | hq
  · exact hf _ _ (hv x) (hv y) (hs y) a b c ht hbc hq eq
  · exact hf _ _ (hv y) (hv x) (hs x) a b c ht hbc hq.symm eq.symm

end TruthMines.Results.AbcSpectrum
