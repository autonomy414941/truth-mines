import TruthMines.CubicSurfaces.Excess

/-! # The exponent one on an affine chart -/

open Real Finset Filter MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {ε : ℝ} {K l n : ℕ}

lemma choose_scale (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r * width r ∧
      (↑(stock (width r) (r+1)) : ℝ) ≤ (1+ε) * ↑(r * width r) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (7/ε)
  have he := (div_lt_iff₀ hε).mp hr
  have hp : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from (by positivity : 0 < (7:ℝ)/ε).trans hr)
  have hw : r+5 ≤ width r := by unfold width; omega
  refine ⟨r,Nat.mul_pos hp (by omega),?_⟩
  have hw' : (r:ℝ)+5 ≤ width r := by exact_mod_cast hw
  unfold stock
  push_cast
  linarith only [hw',mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) (width r))]

def ChartBound (F : Form) (ε C : ℝ) :=
  ∀ (B : ℕ), 0 < B → ∀ s : Finset Point, (∀ x ∈ s, Chart F B x) →
    Set.InjOn (fun x => frame x ℚ) s → (#s : ℝ) ≤ C * (B : ℝ)^(1+ε)

lemma Few.bound (hf : Few F K l n) (hk : 0 < K)
    (he : (stock l n : ℝ) ≤ (1+ε)*K) :
    ∃ C : ℝ, 0 < C ∧ ChartBound F ε C := by
  obtain ⟨X₀,h₀⟩ := eventually_atTop.1 hf
  refine ⟨3*((X₀:ℝ)+2)^stock l n,by positivity,?_⟩
  intro B hB s hs hi
  let R := (B:ℝ)^((K:ℝ)⁻¹)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hr : 1 ≤ R := one_le_rpow hb (by positivity)
  let X := X₀ + ⌈R⌉₊
  have hb' : B ≤ X^K := by
    have hh := Nat.le_ceil R
    have hX : R ≤ (X:ℝ) := hh.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
    rw [show R^K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne',← Nat.cast_pow] at hu
    exact_mod_cast hu
  have hX : (X:ℝ) ≤ ((X₀:ℝ)+2)*R := by
    unfold X
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
  have hs' (x) (hx : x ∈ s) : Chart F (X^K) x :=
    {hs x hx with small := fun i => ((hs x hx).small i).trans hb'}
  have hh : (#s : ℝ) ≤ 3 * (X:ℝ)^stock l n := by
    exact_mod_cast (h₀ X (Nat.le_add_right _ _) s hs' hi).le
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_)
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le hb
    ((inv_mul_le_iff₀ (by positivity : (0:ℝ) < K)).mpr (by rwa [mul_comm (K:ℝ)]))

theorem chart_bound (h : F.IsHomogeneous 3) (hs : Smooth F) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBound F ε C := by
  obtain ⟨r,hk,he⟩ := choose_scale hε
  exact (scales h hs r).bound hk he

end CubicSurfaces
