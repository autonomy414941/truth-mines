module
public import Scratch15.Flagship

/-!
  Arithmetic interpretation of the degree-d Fourier residues. The input
  is a pair of radial limits at each fixed degree. No exchange of the
  degree and radial limits and no finiteness hypothesis on Sha.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic Selmer
open TruthMines.Results.BirchSwinnertonDyer
open scoped Classical

namespace Projection.ConeSelmer

/-- t is the variable after rescaling by d^(1/(d-1))/(2π).
B is the normalized split Mellin quotient before taking roots. -/
def testValue (m : ℕ) (I B : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((B t)^2)^((m:ℝ)⁻¹) * t / (-I t)

theorem radial_value {m r : ℕ} (hm : m ≠ 0) {I B : ℝ → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (hC : C ≠ 0)
    (h0 : Tendsto (fun t => -I t * t^r / t) (𝓝[>] 0) (𝓝 C))
    (h1 : Tendsto (fun t => (B t)^2 * (t^r)^m) (𝓝[>] 0) (𝓝 (A^m))) :
    Tendsto (testValue m I B) (𝓝[>] 0) (𝓝 (A/C)) := by
  have ht := h1.rpow_const (p := (m:ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.pow_rpow_inv_natCast hA hm] at ht
  refine (ht.div h0 hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Pi.div_apply,testValue]
  rw [Real.mul_rpow (sq_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hm]
  rw [div_div_eq_mul_div, mul_right_comm, mul_comm (-I t), mul_right_comm]
  field_simp

variable (F : IntermediateField ℚ ℂ) [NumberField F]
  (W : WeierstrassCurve F) [W.IsElliptic]

def volume : ℝ := (Thermal.tor F W : ℝ)^2 / mordellWeilRegulator W
abbrev Classes (n : ℕ) := pointSelmerN F W n.factorial

def profile (v : ∀ n, Classes F W n → ℝ) (n : ℕ) : ℝ :=
  let : Finite (Classes F W n) := finite_pointSelmerN F W (Nat.factorial_ne_zero n)
  let := Fintype.ofFinite (Classes F W n)
  (∑ a, v n a) / Nat.card (Classes F W n)

theorem level_profile (v : ∀ n, Classes F W n → ℝ) (n : ℕ) (A : ℝ)
    (hv : ∀ a, v n a =
      if selmerProjection F W n.factorial (Nat.factorial_ne_zero n) a = 0 then A else 0) :
    profile F W v n = A * (Nat.card (pointShaN F W n.factorial):ℝ)⁻¹ := by
  let : Finite (Classes F W n) := finite_pointSelmerN F W (Nat.factorial_ne_zero n)
  let := Fintype.ofFinite (Classes F W n)
  let : Finite (pointShaN F W n.factorial) := finite_pointShaN F W (Nat.factorial_ne_zero n)
  let p := selmerProjection F W n.factorial (Nat.factorial_ne_zero n)
  have h : Nat.card p.ker * Nat.card (pointShaN F W n.factorial) = Nat.card (Classes F W n) := by
    have h' := AddSubgroup.card_mul_index p.ker
    have hp : Function.Surjective p := (pointSelmer_shortExact F W n.factorial (Nat.factorial_ne_zero n)).2.2
    rwa [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hp, AddSubgroup.card_top] at h'
  have hh : (∑ a, v n a) = Nat.card p.ker * A := by
    simp_rw [hv]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Fintype.card_subtype]
    exact Nat.card_eq_fintype_card.symm
  have hk : (Nat.card p.ker:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  dsimp only [profile]
  rw [hh, ← h, Nat.cast_mul, ← div_eq_mul_inv, mul_div_mul_left _ _ hk]

theorem profile_limit (v : ∀ n, Classes F W n → ℝ) (C : ℝ)
    (hv : ∀ᶠ n in atTop, ∀ a, v n a =
      if selmerProjection F W n.factorial (Nat.factorial_ne_zero n) a = 0 then volume F W / C else 0) :
    Tendsto (profile F W v) atTop (𝓝 (Thermal.density F W / C)) := by
  have ht := (Count.sha_inverse F W).const_mul (volume F W / C)
  rw [div_mul_eq_mul_div] at ht
  refine ht.congr' ?_
  filter_upwards [hv] with n hn
  rw [level_profile F W v n _ hn]

theorem limit_iff (v : ∀ n, Classes F W n → ℝ) {C : ℝ} (hC : C ≠ 0) (B : ℝ)
    (hB : B ≠ 0)
    (hv : ∀ᶠ n in atTop, ∀ a, v n a =
      if selmerProjection F W n.factorial (Nat.factorial_ne_zero n) a = 0 then volume F W / C else 0) :
    Tendsto (profile F W v) atTop (𝓝 B) ↔
      Finite (pointSha F W) ∧ Thermal.omega F W / (B*C) = bsdLeadingTerm F W := by
  have ht := profile_limit F W v C hv
  constructor
  · intro he
    have hm := (div_eq_iff hC).mp (tendsto_nhds_unique ht he)
    have hd : Thermal.density F W ≠ 0 := hm.symm ▸ mul_ne_zero hB hC
    have hf := (Thermal.density_ne_iff F W).mp hd
    refine ⟨hf,?_⟩
    rw [←hm,←Thermal.density_formula F W,mul_div_cancel_left₀ _ hd]
  · rintro ⟨hf,h⟩
    have hh := Thermal.density_formula F W
    rw [←h] at hh
    have he : Thermal.density F W / C = B := by
      apply (div_eq_iff hC).mpr
      have hn := (Thermal.omega_pos F W).ne'
      field_simp at hh
      exact hh
    rwa [he] at ht

def dimension (n : ℕ) := n.factorial - 1

def supportValue (n : ℕ) (a : Classes F W n) : ℝ :=
  if selmerProjection F W n.factorial (Nat.factorial_ne_zero n) a = 0 then volume F W else 0

/-- The order of limits here is essential: first t at fixed n, then n.
The analytic inputs on the two sides of the Fourier identity are explicit. -/
theorem comparison
    (v : ∀ n, Classes F W n → ℝ) (I : ℝ → ℝ)
    (B : ∀ n, Classes F W n → ℝ → ℝ)
    {A C : ℝ} (hA : A ≠ 0) (hC : C ≠ 0)
    (hI : Tendsto (fun t => -I t * t^Module.finrank ℤ W.toAffine.Point / t) (𝓝[>] 0) (𝓝 C))
    (hB : ∀ᶠ n in atTop, ∀ a, Tendsto
      (fun t => (B n a t)^2 * (t^Module.finrank ℤ W.toAffine.Point)^dimension n)
      (𝓝[>] 0) (𝓝 ((supportValue F W n a)^dimension n)))
    (hv : ∀ᶠ n in atTop, ∀ a, Tendsto (testValue (dimension n) I (B n a)) (𝓝[>] 0)
      (𝓝 (v n a))) :
    Tendsto (profile F W v) atTop (𝓝 A) ↔
      Finite (pointSha F W) ∧ Thermal.omega F W / (A*C) = bsdLeadingTerm F W := by
  apply limit_iff F W v hC A hA
  filter_upwards [hB,hv, (factorial_tendsto_atTop.eventually (eventually_ge_atTop 3))]
    with n hn h' hn'
  intro a
  have hd : dimension n ≠ 0 := Nat.sub_ne_zero_of_lt (show 1 < n.factorial from by omega)
  have hp : 0 ≤ supportValue F W n a := by
    have hr := mordellWeilRegulator_pos W
    unfold supportValue volume
    split <;> positivity
  rw [tendsto_nhds_unique (h' a) (radial_value hd hp hC hI (hn a))]
  unfold supportValue
  split <;> simp

end Projection.ConeSelmer
