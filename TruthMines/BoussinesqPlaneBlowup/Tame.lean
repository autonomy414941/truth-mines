import TruthMines.BoussinesqPlaneBlowup.OrbitNear
import TruthMines.BoussinesqPlaneBlowup.NewtonBounds
import TruthMines.BoussinesqPlaneBlowup.Directions

/-!
# Families with polynomial analytic bounds

A stage of the construction has many parameters. All of them are collected in an index `i`, and there is
one size `P i ≥ 2`. A family `f i` is *tame* if for some exponent `C`, independent of `i`, its analytic norm
at radius `P ^ (-C)` is at most `P ^ C`. Tame families are closed under sums, products and derivatives.
-/

set_option autoImplicit false

open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

/-- A family of sizes, each at least `2`. -/
structure Scale (I : Type*) where
  /-- The size. -/
  val : I → ℝ≥0
  two_le : ∀ i, 2 ≤ val i

instance {I : Type*} : CoeFun (Scale I) fun _ => I → ℝ≥0 := ⟨Scale.val⟩

variable {I : Type*} (P : Scale I)

namespace Scale

theorem one_le (i : I) : 1 ≤ P i := le_trans (by norm_num) (P.two_le i)

theorem pos (i : I) : 0 < P i := lt_of_lt_of_le one_pos (P.one_le i)

theorem pow_le {C C' : ℕ} (h : C ≤ C') (i : I) : P i ^ C ≤ P i ^ C' := pow_le_pow_right₀ (P.one_le i) h

theorem inv_pow_le {C C' : ℕ} (h : C ≤ C') (i : I) : (P i ^ C')⁻¹ ≤ (P i ^ C)⁻¹ :=
  inv_anti₀ (pow_pos (P.pos i) C) (P.pow_le h i)

theorem one_le_pow (C : ℕ) (i : I) : 1 ≤ P i ^ C := one_le_pow₀ (P.one_le i)

theorem two_mul_pow_le (C : ℕ) (i : I) : 2 * P i ^ C ≤ P i ^ (C + 1) := by
  rw [pow_succ']; gcongr; exact P.two_le i

end Scale

/-- A family of numbers bounded by a power of the size. -/
def Poly (c : I → ℝ) : Prop := ∃ C : ℕ, ∀ i, ‖c i‖₊ ≤ P i ^ C

variable {P}

namespace Poly

theorem const (c : ℝ) : Poly P fun _ => c := by
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt ‖c‖₊ (by norm_num : (1 : ℝ≥0) < 2)
  exact ⟨C, fun i => hC.le.trans (by gcongr; exact P.two_le i)⟩

theorem size : Poly P fun i => (P i : ℝ) := ⟨1, fun i => by
  rw [Real.nnnorm_of_nonneg (P i).coe_nonneg, pow_one]; exact le_rfl⟩

theorem mul {c d : I → ℝ} (hc : Poly P c) (hd : Poly P d) : Poly P fun i => c i * d i := by
  obtain ⟨C, hC⟩ := hc
  obtain ⟨D, hD⟩ := hd
  exact ⟨C + D, fun i => by rw [nnnorm_mul, pow_add]; exact mul_le_mul' (hC i) (hD i)⟩

theorem neg {c : I → ℝ} (hc : Poly P c) : Poly P fun i => -c i := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun i => by rw [nnnorm_neg]; exact hC i⟩

theorem add {c d : I → ℝ} (hc : Poly P c) (hd : Poly P d) : Poly P fun i => c i + d i := by
  obtain ⟨C, hC⟩ := hc
  obtain ⟨D, hD⟩ := hd
  refine ⟨max C D + 1, fun i => (nnnorm_add_le _ _).trans ?_⟩
  refine le_trans ?_ (P.two_mul_pow_le (max C D) i)
  rw [two_mul]
  exact add_le_add ((hC i).trans (P.pow_le (le_max_left _ _) i))
    ((hD i).trans (P.pow_le (le_max_right _ _) i))

theorem sub {c d : I → ℝ} (hc : Poly P c) (hd : Poly P d) : Poly P fun i => c i - d i := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

theorem of_le {c d : I → ℝ} (hd : Poly P d) (h : ∀ i, |c i| ≤ d i) : Poly P c := by
  obtain ⟨D, hD⟩ := hd
  refine ⟨D, fun i => le_trans ?_ (hD i)⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h i).trans (le_abs_self _)

theorem of_abs_le_one {c : I → ℝ} (h : ∀ i, |c i| ≤ 1) : Poly P c := (Poly.const 1).of_le h

theorem pow {c : I → ℝ} (hc : Poly P c) (n : ℕ) : Poly P fun i => c i ^ n := by
  induction n with
  | zero => simpa using Poly.const (P := P) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hc

end Poly

section Defs

variable (P) {B : I → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
  [∀ i, Shift (B i)]

/-- A family of smooth vectors whose analytic norms are bounded by powers of the size. -/
def Tame (f : ∀ i, B i) : Prop :=
  ∃ C : ℕ, ∀ i, IsSmooth (f i) ∧ anorm (P i ^ C)⁻¹ (f i) ≤ ((P i ^ C : ℝ≥0) : ℝ≥0∞)

end Defs

namespace Tame

variable {B B₁ B₂ B₃ : I → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
  [∀ i, Shift (B i)] [∀ i, NormedAddCommGroup (B₁ i)] [∀ i, NormedSpace ℝ (B₁ i)]
  [∀ i, Shift (B₁ i)] [∀ i, NormedAddCommGroup (B₂ i)] [∀ i, NormedSpace ℝ (B₂ i)]
  [∀ i, Shift (B₂ i)] [∀ i, NormedAddCommGroup (B₃ i)] [∀ i, NormedSpace ℝ (B₃ i)]
  [∀ i, Shift (B₃ i)] {f g : ∀ i, B i}

theorem smooth (hf : Tame P f) (i : I) : IsSmooth (f i) := (hf.choose_spec i).1

theorem bound_mono {C C' : ℕ} (h : C ≤ C') {i : I} {x : B i}
    (hx : anorm (P i ^ C)⁻¹ x ≤ ((P i ^ C : ℝ≥0) : ℝ≥0∞)) :
    anorm (P i ^ C')⁻¹ x ≤ ((P i ^ C' : ℝ≥0) : ℝ≥0∞) :=
  (anorm_mono (P.inv_pow_le h i) x).trans (hx.trans (by exact_mod_cast P.pow_le h i))

theorem eventually (hf : Tame P f) : ∃ C : ℕ, ∀ C' ≥ C, ∀ i,
    anorm (P i ^ C')⁻¹ (f i) ≤ ((P i ^ C' : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun C' h i => bound_mono h (hC i).2⟩

theorem congr (hf : Tame P f) (h : ∀ i, g i = f i) : Tame P g := by
  have : g = f := funext h
  rwa [this]

theorem zero : Tame P fun i => (0 : B i) := ⟨0, fun i => ⟨isSmooth_zero, by
  have h : anorm (P i ^ 0)⁻¹ ((0 : ℝ) • (0 : B i)) ≤ ‖(0 : ℝ)‖ₑ * anorm (P i ^ 0)⁻¹ (0 : B i) :=
    anorm_smul_le _ _ isSmooth_zero
  rw [zero_smul, enorm_zero, zero_mul] at h
  exact h.trans zero_le⟩⟩

theorem add (hf : Tame P f) (hg : Tame P g) : Tame P fun i => f i + g i := by
  obtain ⟨C, hC⟩ := hf.eventually
  obtain ⟨D, hD⟩ := hg.eventually
  refine ⟨max C D + 1, fun i => ⟨(hf.smooth i).add (hg.smooth i), ?_⟩⟩
  refine (anorm_mono (P.inv_pow_le (Nat.le_succ _) i) _).trans
    ((anorm_add_le _ (hf.smooth i) (hg.smooth i)).trans ((add_le_add
      (hC (max C D) (le_max_left _ _) i) (hD (max C D) (le_max_right _ _) i)).trans ?_))
  rw [← two_mul]
  exact_mod_cast P.two_mul_pow_le (max C D) i

theorem smul {c : I → ℝ} (hc : Poly P c) (hf : Tame P f) : Tame P fun i => c i • f i := by
  obtain ⟨C, hC⟩ := hf.eventually
  obtain ⟨D, hD⟩ := hc
  refine ⟨C + D, fun i => ⟨(hf.smooth i).smul _, ?_⟩⟩
  refine (anorm_mono (P.inv_pow_le (Nat.le_add_right C D) i) _).trans
    ((anorm_smul_le _ _ (hf.smooth i)).trans ((mul_le_mul' (?_ : _ ≤ ((P i ^ D : ℝ≥0) : ℝ≥0∞))
      (hC C le_rfl i)).trans ?_))
  · rw [enorm_eq_nnnorm]; exact_mod_cast hD i
  · rw [← ENNReal.coe_mul, ← pow_add, add_comm]

theorem const_smul (c : ℝ) (hf : Tame P f) : Tame P fun i => c • f i := hf.smul (Poly.const c)

theorem neg (hf : Tame P f) : Tame P fun i => -f i :=
  (hf.const_smul (-1)).congr fun i => by rw [neg_one_smul]

theorem sub (hf : Tame P f) (hg : Tame P g) : Tame P fun i => f i - g i :=
  (hf.add hg.neg).congr fun i => sub_eq_add_neg _ _

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ∀ i, B i} (hf : ∀ k ∈ s, Tame P (f k)) :
    Tame P fun i => ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr fun i => Finset.sum_empty
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))).congr fun i => Finset.sum_insert ha

theorem map {f : ∀ i, B₁ i} (hf : Tame P f) (L : ∀ i, B₁ i →L[ℝ] B₂ i)
    (hL : ∀ i v x, L i (shift v x) = shift v (L i x)) {D : ℕ} (hD : ∀ i, ‖L i‖₊ ≤ P i ^ D) :
    Tame P fun i => L i (f i) := by
  obtain ⟨C, hC⟩ := hf.eventually
  refine ⟨C + D, fun i => ⟨(hf.smooth i).map (L i) (hL i), ?_⟩⟩
  refine (anorm_mono (P.inv_pow_le (Nat.le_add_right C D) i) _).trans
    ((anorm_map_le _ (L i) (hL i) (hf.smooth i)).trans
      ((mul_le_mul' (?_ : _ ≤ ((P i ^ D : ℝ≥0) : ℝ≥0∞)) (hC C le_rfl i)).trans ?_))
  · rw [enorm_eq_nnnorm]; exact_mod_cast hD i
  · rw [← ENNReal.coe_mul, ← pow_add, add_comm]

theorem map_one {f : ∀ i, B₁ i} (hf : Tame P f) (L : ∀ i, B₁ i →L[ℝ] B₂ i)
    (hL : ∀ i v x, L i (shift v x) = shift v (L i x)) (h : ∀ i x, ‖L i x‖ ≤ ‖x‖) :
    Tame P fun i => L i (f i) :=
  hf.map L hL (D := 0) fun i => by
    rw [pow_zero, ← NNReal.coe_le_coe, coe_nnnorm]
    exact (L i).opNorm_le_bound zero_le_one fun x => by rw [NNReal.coe_one, one_mul]; exact h i x

theorem map₂ {f : ∀ i, B₁ i} {g : ∀ i, B₂ i} (hf : Tame P f) (hg : Tame P g)
    (L : ∀ i, B₁ i →L[ℝ] B₂ i →L[ℝ] B₃ i)
    (hL : ∀ i v x y, L i (shift v x) (shift v y) = shift v (L i x y)) {E : ℕ}
    (hE : ∀ i, ‖L i‖₊ ≤ P i ^ E) : Tame P fun i => L i (f i) (g i) := by
  obtain ⟨C, hC⟩ := hf.eventually
  obtain ⟨D, hD⟩ := hg.eventually
  refine ⟨E + C + D, fun i => ⟨(hf.smooth i).map₂ (L i) (hL i) (hg.smooth i), ?_⟩⟩
  refine (anorm_map₂_le _ (L i) (hL i) (hf.smooth i) (hg.smooth i)).trans ?_
  have h1 : anorm (P i ^ (E + C + D))⁻¹ (f i) ≤ ((P i ^ C : ℝ≥0) : ℝ≥0∞) :=
    (anorm_mono (P.inv_pow_le (by omega) i) _).trans (hC C le_rfl i)
  have h2 : anorm (P i ^ (E + C + D))⁻¹ (g i) ≤ ((P i ^ D : ℝ≥0) : ℝ≥0∞) :=
    (anorm_mono (P.inv_pow_le (by omega) i) _).trans (hD D le_rfl i)
  have h3 : ‖L i‖ₑ ≤ ((P i ^ E : ℝ≥0) : ℝ≥0∞) := by rw [enorm_eq_nnnorm]; exact_mod_cast hE i
  calc _ ≤ ((P i ^ E : ℝ≥0) : ℝ≥0∞) * ((P i ^ C : ℝ≥0) : ℝ≥0∞) * ((P i ^ D : ℝ≥0) : ℝ≥0∞) := by
        gcongr
    _ = _ := by rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← pow_add, ← pow_add]

theorem dir (hf : Tame P f) {e : I → Shifts} {D : ℕ} (hD : ∀ i, ‖e i‖₊ ≤ P i ^ D) :
    Tame P fun i => dir (e i) (f i) := by
  obtain ⟨C, hC⟩ := hf.eventually
  refine ⟨D + (C + 1) + C, fun i => ⟨(hf.smooth i).dir _, ?_⟩⟩
  have hσ : 0 < (P i ^ (C + 1))⁻¹ := inv_pos.2 (pow_pos (P.pos i) _)
  have h1 : (P i ^ (D + (C + 1) + C))⁻¹ + (P i ^ (C + 1))⁻¹ ≤ (P i ^ C)⁻¹ := by
    refine (add_le_add_left (P.inv_pow_le (by omega : C + 1 ≤ D + (C + 1) + C) i) _).trans ?_
    rw [← two_mul, pow_succ, mul_inv, mul_comm (P i ^ C)⁻¹, ← mul_assoc]
    refine mul_le_of_le_one_left' ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one (P.pos i)).2 (P.two_le i)
  refine (anorm_dir_le hσ h1 (hf.smooth i) (e i)).trans ((mul_le_mul_right (hC C le_rfl i) _).trans ?_)
  rw [← ENNReal.coe_mul, div_inv_eq_mul, pow_add _ (D + (C + 1)), pow_add _ D]
  exact_mod_cast mul_le_mul_left (mul_le_mul_left (hD i) _) _

theorem dir_ax (hf : Tame P f) (k : Fin 3) :
    Tame P fun i => BoussinesqPlaneBlowup.dir (ax k) (f i) :=
  hf.dir (D := 0) fun i => by rw [pow_zero]; exact nnnorm_ax_le k

theorem norm_le (hf : Tame P f) : ∃ C : ℕ, ∀ i, ‖f i‖₊ ≤ P i ^ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun i => ?_⟩
  have h := (enorm_le_anorm (P i ^ C)⁻¹ (f i)).trans (hC i).2
  rw [enorm_eq_nnnorm] at h
  exact_mod_cast h

theorem poly_norm (hf : Tame P f) : Poly P fun i => ‖f i‖ := by
  obtain ⟨C, hC⟩ := hf.norm_le
  exact ⟨C, fun i => by rw [nnnorm_norm]; exact hC i⟩

/-- The oscillation of a tame family on a small enough ball is as small as one likes. -/
theorem near (hf : Tame P f) (k : ℕ) : ∃ C : ℕ, ∀ C' ≥ C, ∀ i,
    BoussinesqPlaneBlowup.near (P i ^ C')⁻¹ (f i) (f i) ≤ (((P i ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hf.eventually
  refine ⟨k + 2 * C, fun C' hC' i => ?_⟩
  refine (near_mono (P.inv_pow_le hC' i) _ _).trans ?_
  have h0 := P.pos i
  refine (near_self_le (inv_pos.2 (pow_pos h0 C)) (P.inv_pow_le (by omega) i) (hf.smooth i)).trans
    ((mul_le_mul_right (hC C le_rfl i) _).trans ?_)
  rw [← ENNReal.coe_mul]
  refine ENNReal.coe_le_coe.2 (le_of_eq ?_)
  rw [div_inv_eq_mul, pow_add, two_mul, pow_add]
  field_simp

section Fields

variable {τ : I → ℝ}

theorem d0 {a : ∀ i, Jet (τ i)} (ha : Tame P a) : Tame P fun i => d0 (a i) :=
  ha.map_one (fun _ => BoussinesqPlaneBlowup.d0) (fun _ => d0_shift) fun _ => norm_d0_le

theorem d1 {a : ∀ i, Jet (τ i)} (ha : Tame P a) : Tame P fun i => d1 (a i) :=
  ha.map_one (fun _ => BoussinesqPlaneBlowup.d1) (fun _ => d1_shift) fun _ => norm_d1_le

theorem d2 {a : ∀ i, Jet (τ i)} (ha : Tame P a) : Tame P fun i => d2 (a i) :=
  ha.map_one (fun _ => BoussinesqPlaneBlowup.d2) (fun _ => d2_shift) fun _ => norm_d2_le

theorem tmul {a b : ∀ i, TF (τ i)} (ha : Tame P a) (hb : Tame P b) :
    Tame P fun i => a i ⋆ b i :=
  ha.map₂ hb (fun i => BoussinesqPlaneBlowup.tmul (τ i)) (fun _ => tmul_shift) (E := 0) fun i => by
    rw [pow_zero, ← NNReal.coe_le_coe, coe_nnnorm]; exact norm_tmul_le

theorem jmul {a b : ∀ i, Jet (τ i)} (ha : Tame P a) (hb : Tame P b) :
    Tame P fun i => jmul (τ i) (a i) (b i) :=
  ha.map₂ hb (fun i => BoussinesqPlaneBlowup.jmul (τ i)) (fun _ => jmul_shift) (E := 2) fun i => by
    have h : (4 : ℝ≥0) ≤ P i ^ 2 := by
      calc (4 : ℝ≥0) = 2 ^ 2 := by norm_num
        _ ≤ _ := by gcongr; exact P.two_le i
    exact (NNReal.coe_le_coe.1 (by rw [coe_nnnorm]; exact norm_jmul_le)).trans h

end Fields

end Tame

end TruthMines.BoussinesqPlaneBlowup
