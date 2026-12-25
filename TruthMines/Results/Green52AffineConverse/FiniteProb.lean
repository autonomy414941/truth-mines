module

public import TruthMines.Results.Green52AffineConverse.UniversalSteps
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite Uniform Probability, Product Independence, Markov Bound, and Hamming-Ball Estimate

Self-contained counting-based uniform probability `uprob` on finite types `[Fintype Ω]`,
union bounds, product independence on `(i : ι) → α i`, additive-homomorphism fiber bounds,
Markov's inequality for finite indicator sums, and the exponential Hamming-ball cardinality bound
`#{v ∈ 𝔽₂^n : wt(v) ≤ K} ≤ (4n / K)^K`.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.Green52AffineConverse

/-- Uniform probability `|{x : Ω // P x}| / |Ω|` of a predicate `P` on a finite type `Ω`. -/
noncomputable def uprob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (Fintype.card {x : Ω // P x} : ℝ) / (Fintype.card Ω : ℝ)

lemma uprob_eq_subtype_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [inst : Fintype {x : Ω // P x}] :
    uprob P = (@Fintype.card {x : Ω // P x} inst : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  convert rfl

lemma uprob_eq_filter_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uprob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [uprob_eq_subtype_div]
  congr 1
  have hcard : Fintype.card {x : Ω // P x} = (Finset.univ.filter P).card :=
    Fintype.card_ofFinset (Finset.univ.filter P) (fun x => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x))
  exact Nat.cast_inj.mpr hcard

lemma uprob_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ uprob P := by
  classical
  rw [uprob_eq_filter_div]
  positivity

lemma uprob_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) : uprob P ≤ 1 := by
  classical
  rw [uprob_eq_filter_div, div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Finset.card_le_univ (Finset.univ.filter P)

lemma uprob_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    uprob P ≤ uprob Q := by
  classical
  rw [uprob_eq_filter_div, uprob_eq_filter_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx)

lemma exists_not_of_uprob_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop}
    (h : uprob P < 1) : ∃ x : Ω, ¬ P x := by
  classical
  rw [uprob_eq_filter_div] at h
  by_contra! hall
  have hcard : (Finset.univ.filter P).card = Fintype.card Ω := by
    have : Finset.univ.filter P = Finset.univ := Finset.filter_true_of_mem (fun x _ => hall x)
    simp [this]
  rw [hcard, div_self (by positivity)] at h
  exact lt_irrefl 1 h

lemma uprob_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    uprob (fun x => P (e x)) = uprob P := by
  classical
  rw [uprob_eq_subtype_div, uprob_eq_subtype_div, Fintype.card_congr e]
  congr 1
  exact Nat.cast_inj.mpr (Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl)))

lemma uprob_exists_finset_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop) :
    uprob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, uprob (P i) := by
  classical
  simp_rw [uprob_eq_filter_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun x : Ω => ∃ i ∈ s, P i x) ⊆
      s.biUnion (fun i => Finset.univ.filter (P i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (P : ι → Ω → Prop) :
    uprob (fun x => ∃ i : ι, P i x) ≤ ∑ i : ι, uprob (P i) := by
  simpa using uprob_exists_finset_le (Finset.univ : Finset ι) P

lemma uprob_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    uprob (fun x => P x ∨ Q x) ≤ uprob P + uprob Q := by
  let B : Bool → Ω → Prop := fun b => if b then P else Q
  have h := uprob_exists_le B
  rw [Fintype.sum_bool] at h
  refine (uprob_mono ?_).trans h
  rintro x (hp | hq)
  · exact ⟨true, hp⟩
  · exact ⟨false, hq⟩

/-- Product independence on finite dependent function spaces `(i : ι) → α i`. -/
theorem uprob_forall_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : (i : ι) → α i → Prop) :
    uprob (fun f : (i : ι) → α i => ∀ i, P i (f i)) = ∏ i : ι, uprob (P i) := by
  classical
  rw [uprob_eq_subtype_div]
  simp_rw [uprob_eq_subtype_div]
  rw [Finset.prod_div_distrib, Fintype.card_pi]
  push_cast
  congr 1
  have e : {f : (i : ι) → α i // ∀ i, P i (f i)} ≃ ((i : ι) → {a : α i // P i a}) :=
    Equiv.subtypePiEquivPi
  rw [Fintype.card_congr e, Fintype.card_pi]
  push_cast
  rfl

/-- Uniform fiber bound for a surjective additive group homomorphism `L : A →+ B`. -/
lemma uprob_addHom_eq_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (L : A →+ B) (hL : Function.Surjective L) (b : B) :
    uprob (fun a : A => L a = b) ≤ 1 / (Fintype.card B : ℝ) := by
  classical
  let g := Function.surjInv hL
  have hg : ∀ y : B, L (g y) = y := Function.surjInv_eq hL
  let φ : {a : A // L a = b} × B → A := fun p => p.1.1 + g p.2
  have hφ : Function.Injective φ := by
    rintro ⟨⟨a₁, ha₁⟩, y₁⟩ ⟨⟨a₂, ha₂⟩, y₂⟩ heq
    change a₁ + g y₁ = a₂ + g y₂ at heq
    have hLy := congrArg L heq
    rw [map_add, map_add, hg, hg, ha₁, ha₂] at hLy
    have hy : y₁ = y₂ := add_left_cancel hLy
    subst hy
    have ha : a₁ = a₂ := add_right_cancel heq
    subst ha
    rfl
  have hcard := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_prod] at hcard
  rw [uprob_eq_subtype_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hcard

/-- Any `𝔽₂`-linear map `L : V →ₗ 𝔽₂^d` hits every vector `L x` in `im L` with uniform probability
at least `2^{-d}`. -/
lemma uprob_linearMap_ne_le {d : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (L : V →ₗ[ZMod 2] BinaryCube d) (x : V) :
    uprob (fun a : V => L a ≠ L x) ≤ 1 - 1 / (2 : ℝ) ^ d := by
  classical
  let g (y : BinaryCube d) : V := if h : ∃ z : V, L z = y then h.choose else 0
  have hg (a : V) : L (g (L a)) = L a := by
    have h : ∃ z : V, L z = L a := ⟨a, rfl⟩
    dsimp [g]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  let φ : V → BinaryCube d × {z : V // L z = L x} :=
    fun a => ⟨L a, ⟨a - g (L a) + x, by rw [map_add, map_sub, hg, sub_self, zero_add]⟩⟩
  have hφ : Function.Injective φ := by
    intro a₁ a₂ h
    have h1 : L a₁ = L a₂ := congrArg Prod.fst h
    have h2 : a₁ - g (L a₁) + x = a₂ - g (L a₂) + x :=
      congrArg (fun p => p.2.1) h
    rw [h1] at h2
    exact sub_left_inj.mp (add_right_cancel h2)
  have hcard := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_prod, show Fintype.card (BinaryCube d) = 2 ^ d by
    simp [BinaryCube]] at hcard
  have hlow : (Fintype.card V : ℝ) / (2 : ℝ) ^ d ≤ (Fintype.card {z : V // L z = L x} : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hcard
  rw [uprob_eq_subtype_div, div_le_iff₀ (by positivity)]
  have hcompl : Fintype.card {z : V // L z ≠ L x} =
      Fintype.card V - Fintype.card {z : V // L z = L x} := by
    simp
  rw [hcompl, Nat.cast_sub (Fintype.card_subtype_le _), sub_mul, one_mul, one_div_mul_eq_div]
  exact sub_le_sub_left hlow _

lemma one_sub_pow_mul_le_one {t : ℝ} (ht : t ≤ 1) (k : ℕ) :
    (1 - t) ^ k * (1 + (k : ℝ) * t) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine le_trans ?_ ih
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr ht) _)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) (sq_nonneg t)]

lemma one_sub_inv_pow_le_half_pow (M : ℕ) (hM : 1 ≤ M) (r : ℕ) :
    (1 - 1 / (M : ℝ)) ^ (M * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast hM
  have h1 := one_sub_pow_mul_le_one ht M
  rw [mul_one_div, div_self hM_pos.ne'] at h1
  have hbase : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr ht) _) hbase r

/-- Finite Markov inequality for indicator sums under `uprob`. -/
lemma uprob_card_filter_ge_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)] {M : ℕ} (hM : 0 < M) :
    uprob (fun ω : Ω => M ≤ (Finset.univ.filter (fun i : ι => E i ω)).card) ≤
      (∑ i : ι, uprob (E i)) / (M : ℝ) := by
  classical
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM_pos]
  simp_rw [uprob_eq_filter_div, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let Bad := Finset.univ.filter (fun ω : Ω => M ≤ (Finset.univ.filter (fun i : ι => E i ω)).card)
  have hnat : Bad.card * M ≤ ∑ i : ι, (Finset.univ.filter (E i)).card := by
    calc Bad.card * M
        = ∑ _ω ∈ Bad, M := by simp
      _ ≤ ∑ ω ∈ Bad, (Finset.univ.filter (fun i : ι => E i ω)).card :=
          Finset.sum_le_sum (fun ω hω => (Finset.mem_filter.mp hω).2)
      _ ≤ ∑ ω : Ω, (Finset.univ.filter (fun i : ι => E i ω)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ ω : Ω, ∑ i : ι, (if E i ω then 1 else 0) := by
          congr 1; ext ω; simp
      _ = ∑ i : ι, ∑ ω : Ω, (if E i ω then 1 else 0) := Finset.sum_comm
      _ = ∑ i : ι, (Finset.univ.filter (E i)).card := by
          congr 1; ext i; simp
  exact_mod_cast hnat

/-- Hamming weight `|{i < n : v i ≠ 0}|` of a binary vector `v ∈ 𝔽₂^n`. -/
def hammingWeight {n : ℕ} (v : BinaryCube n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

/-- Exponential upper bound on the size of the Hamming ball of radius `K` in `𝔽₂^n`:
for `1 ≤ K ≤ n`, `|{v ∈ 𝔽₂^n : wt(v) ≤ K}| ≤ (4n / K)^K`. -/
theorem card_hammingBall_le {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    ((Finset.univ.filter (fun v : BinaryCube n => hammingWeight v ≤ K)).card : ℝ) ≤
      (4 * (n : ℝ) / (K : ℝ)) ^ K := by
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := hK1.trans hKn
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hratio_pos : 0 < (K : ℝ) / (n : ℝ) := div_pos hK_pos hn_pos
  have hratio_le : (K : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hKn)
  have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let supp (v : BinaryCube n) : Finset (Fin n) := Finset.univ.filter (fun i => v i ≠ 0)
  have hsupp_inj : Function.Injective supp := by
    intro v₁ v₂ h
    ext i
    have hmem : (i ∈ supp v₁) ↔ (i ∈ supp v₂) := by rw [h]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hz01 (v₁ i) with h1 | h1 <;> rcases hz01 (v₂ i) with h2 | h2
    · rw [h1, h2]
    · exfalso; apply hmem.mpr (by rw [h2]; exact h10); exact h1
    · exfalso; apply hmem.mp (by rw [h1]; exact h10); exact h2
    · rw [h1, h2]
  let Ball := Finset.univ.filter (fun v : BinaryCube n => hammingWeight v ≤ K)
  let Target := (Finset.range (K + 1)).biUnion
    (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n)))
  have himg : Ball.image supp ⊆ Target := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨v, hv, rfl⟩
    have hwt : (supp v).card ≤ K := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr ⟨(supp v).card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  have hcard_nat : Ball.card ≤ ∑ k ∈ Finset.range (K + 1), n.choose k := by
    calc Ball.card = (Ball.image supp).card := (Finset.card_image_of_injective Ball hsupp_inj).symm
      _ ≤ Target.card := Finset.card_le_card himg
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (K + 1), n.choose k := by simp
  have hcard_real : (Ball.card : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), (n.choose k : ℝ) := by
    exact_mod_cast hcard_nat
  have hKn_sub : Finset.range (K + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hKn)
  have hbinom :
      (Ball.card : ℝ) * ((K : ℝ) / (n : ℝ)) ^ K ≤ 4 ^ K := by
    calc (Ball.card : ℝ) * ((K : ℝ) / (n : ℝ)) ^ K
        ≤ (∑ k ∈ Finset.range (K + 1), (n.choose k : ℝ)) * ((K : ℝ) / (n : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = ∑ k ∈ Finset.range (K + 1), (n.choose k : ℝ) * ((K : ℝ) / (n : ℝ)) ^ K :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), (n.choose k : ℝ) * ((K : ℝ) / (n : ℝ)) ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hratio_pos.le hratio_le hkK
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((K : ℝ) / (n : ℝ)) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hKn_sub (fun _ _ _ => by positivity)
      _ = ((K : ℝ) / (n : ℝ) + 1) ^ n := by
          rw [add_pow]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ (Real.exp ((K : ℝ) / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp (K : ℝ) := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
      _ = (Real.exp 1) ^ K := by
          rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 4 ^ K := by
          apply pow_le_pow_left₀ (Real.exp_nonneg 1) _ K
          linarith [Real.exp_one_lt_d9]
  have hrew : (4 * (n : ℝ) / (K : ℝ)) ^ K = 4 ^ K / ((K : ℝ) / (n : ℝ)) ^ K := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [hrew, le_div_iff₀ (pow_pos hratio_pos K)]
  exact hbinom

end TruthMines.Results.Green52AffineConverse
