module

public import TruthMines.ComplexityRankValues.Definition
public import TruthMines.ComplexityRankValues.Roe
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Decomposing uniform Roe algebras along a coordinate

The algebra `roe s` decomposes over the algebras `roe t` with `t ≤ s` such that the coordinate `i`
is bounded on the classes of `t`: the classes are cut along long intervals of the coordinate `i`.
-/

@[expose] public section

namespace TruthMines.ComplexityRankValues

/-! ### The cutoff function on `ℕ` -/

/-- The distance to the multiples of `P`. -/
def distMul (P m : ℕ) : ℕ := min (m % P) (P - m % P)

theorem distMul_succ {P : ℕ} (hP : 0 < P) (m : ℕ) :
    distMul P (m + 1) ≤ distMul P m + 1 ∧ distMul P m ≤ distMul P (m + 1) + 1 := by
  have h1 : m % P < P := Nat.mod_lt _ hP
  have h2 : (m + 1) % P = if m % P + 1 = P then 0 else m % P + 1 := by
    rw [Nat.add_mod]
    split_ifs with h
    · rcases Nat.lt_or_ge 1 P with h3 | h3
      · rw [Nat.mod_eq_of_lt h3, h, Nat.mod_self]
      · have : P = 1 := by omega
        subst this; simp [Nat.mod_one]
    · have h3 : 1 < P := by omega
      rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega)]
  unfold distMul
  rw [h2]
  split_ifs with h <;> omega

theorem distMul_add {P : ℕ} (hP : 0 < P) (m k : ℕ) :
    distMul P (m + k) ≤ distMul P m + k ∧ distMul P m ≤ distMul P (m + k) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := distMul_succ hP (m + k)
    rw [← add_assoc]; omega

/-- The cutoff function, with values in `{0, …, L}`. -/
def cutoff (L m : ℕ) : ℕ := min (distMul (6 * L) m - L) L

theorem cutoff_near {L : ℕ} (hL : 0 < L) {m m' n : ℕ} (h : m ≤ m' + n) (h' : m' ≤ m + n) :
    cutoff L m ≤ cutoff L m' + n ∧ cutoff L m' ≤ cutoff L m + n := by
  have hP : 0 < 6 * L := by omega
  unfold cutoff
  rcases Nat.le_total m m' with hm | hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := distMul_add hP m k
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := distMul_add hP m' k
    omega

theorem div_eq_of_cutoff_ne_zero {L : ℕ} {m m' n : ℕ} (hn : n ≤ L)
    (h : m ≤ m' + n) (h' : m' ≤ m + n) (hc : cutoff L m ≠ 0) : m / (6 * L) = m' / (6 * L) := by
  unfold cutoff distMul at hc
  have h1 := Nat.div_add_mod m (6 * L)
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · rw [mul_comm]; omega
  · rw [Nat.add_mul, one_mul, mul_comm (m / (6 * L))]; omega

theorem div_eq_of_cutoff_ne {L : ℕ} (hL : 0 < L) {m m' n : ℕ} (hn : n ≤ L)
    (h : m ≤ m' + n) (h' : m' ≤ m + n) (hc : cutoff L m ≠ L) :
    (m + 3 * L) / (6 * L) = (m' + 3 * L) / (6 * L) := by
  have h1 := Nat.div_add_mod m (6 * L)
  have h2 : m % (6 * L) < 6 * L := Nat.mod_lt _ (by omega)
  have hc' : m % (6 * L) < 2 * L ∨ 4 * L < m % (6 * L) := by
    unfold cutoff distMul at hc; omega
  have key : ∀ {q a : ℕ}, 6 * L * q ≤ a → a < 6 * L * q + 6 * L → a / (6 * L) = q :=
    fun {q a} h3 h4 =>
    Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h3) (by
      rw [Nat.add_mul, one_mul, mul_comm q]; exact h4)
  rcases hc' with h3 | h3
  · rw [key (q := m / (6 * L)) (a := m + 3 * L) (by omega) (by omega),
      key (q := m / (6 * L)) (a := m' + 3 * L) (by omega) (by omega)]
  · have h5 : 6 * L * (m / (6 * L) + 1) = 6 * L * (m / (6 * L)) + 6 * L := by ring
    rw [key (q := m / (6 * L) + 1) (a := m + 3 * L) (by omega) (by omega),
      key (q := m / (6 * L) + 1) (a := m' + 3 * L) (by omega) (by omega)]

/-! ### Block structures -/

variable {ι : Type}

/-- The coordinate `i` is bounded on the classes of `s`. -/
def Bd (s : Setoid (ι → ℕ)) (i : ι) : Prop := ∃ N, ∀ x y, s x y → x i ≤ y i + N

theorem Bd.mono {s t : Setoid (ι → ℕ)} (h : t ≤ s) {i : ι} (hs : Bd s i) : Bd t i := by
  obtain ⟨N, hN⟩ := hs
  exact ⟨N, fun x y hxy => hN x y (h hxy)⟩

/-- Cut the classes of `s` along the intervals `{m | (m + c) / P = q}` of the coordinate `i`. -/
def slab (s : Setoid (ι → ℕ)) (i : ι) (P c : ℕ) : Setoid (ι → ℕ) :=
  s ⊓ Setoid.ker fun x => (x i + c) / P

theorem slab_iff {s : Setoid (ι → ℕ)} {i : ι} {P c : ℕ} {x y : ι → ℕ} :
    slab s i P c x y ↔ s x y ∧ (x i + c) / P = (y i + c) / P := Iff.rfl

theorem slab_le (s : Setoid (ι → ℕ)) (i : ι) (P c : ℕ) : slab s i P c ≤ s :=
  fun {_ _} h => (slab_iff.1 h).1

theorem bd_slab (s : Setoid (ι → ℕ)) (i : ι) {P : ℕ} (hP : 0 < P) (c : ℕ) :
    Bd (slab s i P c) i := by
  refine ⟨P, fun x y h => ?_⟩
  have h1 := (slab_iff.1 h).2
  have h2 := Nat.div_add_mod (x i + c) P
  have h3 := Nat.div_add_mod (y i + c) P
  have h4 := Nat.mod_lt (x i + c) hP
  rw [← h1] at h3
  omega

/-! ### The decomposition -/

theorem diag_mul_mem {d : Op (ι → ℕ)} {f : (ι → ℕ) → ℂ}
    (hd : IsDiag d f) {s t : Setoid (ι → ℕ)} {n : ℕ}
    {a : Op (ι → ℕ)} (ha : Prop' s n a) (h : ∀ x y, f x ≠ 0 → s x y → Near n x y → t x y) :
    d * a ∈ roeAlg t := by
  refine ⟨n, fun x y hxy => ?_⟩
  rw [coef_diag_mul hd] at hxy
  obtain ⟨h1, h2⟩ := ha x y (right_ne_zero_of_mul hxy)
  exact ⟨h x y (left_ne_zero_of_mul hxy) h1 h2, h2⟩

/-- The weight function of the cutoff. -/
noncomputable def weight (L : ℕ) (i : ι) (x : ι → ℕ) : ℝ := (cutoff L (x i) : ℝ) / L

theorem weight_mem {L : ℕ} (hL : 0 < L) (i : ι) (x : ι → ℕ) :
    0 ≤ weight L i x ∧ weight L i x ≤ 1 := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨by unfold weight; positivity, ?_⟩
  rw [weight, div_le_one hLR]
  exact_mod_cast min_le_right _ _

theorem norm_weight_le {L : ℕ} (hL : 0 < L) (i : ι) (x : ι → ℕ) :
    ‖((weight L i x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_mem hL i x).1]
  exact (weight_mem hL i x).2

theorem cutoff_of_weight_ne_zero {L : ℕ} {i : ι} {x : ι → ℕ}
    (h : ((weight L i x : ℝ) : ℂ) ≠ 0) : cutoff L (x i) ≠ 0 := fun h0 => h (by
  rw [weight, h0]; simp)

theorem cutoff_of_weight_ne_one {L : ℕ} (hL : 0 < L) {i : ι} {x : ι → ℕ}
    (h : 1 - ((weight L i x : ℝ) : ℂ) ≠ 0) : cutoff L (x i) ≠ L := fun h0 => h (by
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [weight, h0, div_self hLR]; simp)

theorem norm_weight_sub_le {L : ℕ} (hL : 0 < L) (i : ι) {n : ℕ} {x y : ι → ℕ} (h : Near n x y) :
    ‖((weight L i x : ℝ) : ℂ) - ((weight L i y : ℝ) : ℂ)‖ ≤ n / L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨h1, h2⟩ := cutoff_near hL (h i).1 (h i).2
  have h1' : (cutoff L (x i) : ℝ) ≤ cutoff L (y i) + n := by exact_mod_cast h1
  have h2' : (cutoff L (y i) : ℝ) ≤ cutoff L (x i) + n := by exact_mod_cast h2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, weight, weight, ← sub_div, abs_div,
    abs_of_pos hLR]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- The positive contraction given by the weight function. -/
theorem exists_weight_op {L : ℕ} (hL : 0 < L) (i : ι) :
    ∃ H Q : Op (ι → ℕ), IsDiag H (fun x => ((weight L i x : ℝ) : ℂ)) ∧
      ‖H‖ ≤ 1 ∧ (∀ s, Q ∈ roeAlg s) ∧ H = star Q * Q := by
  obtain ⟨H, hH, hHn⟩ := exists_diag (fun x => ((weight L i x : ℝ) : ℂ)) zero_le_one
    (norm_weight_le hL i)
  obtain ⟨Q, hQ, -⟩ := exists_diag (fun x => ((√(weight L i x) : ℝ) : ℂ)) zero_le_one fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (weight_mem hL i x).2
  refine ⟨H, Q, hH, hHn, diag_mem hQ, op_ext fun x y => ?_⟩
  have hs : IsDiag (star Q) fun x => ((√(weight L i x) : ℝ) : ℂ) :=
    fun x y => by
      rw [coef_star, hQ]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [coef_diag_mul hs, hQ, hH]
  split_ifs
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (weight_mem hL i x).1]
  · simp

theorem norm_commutator_le [Fintype ι] {L : ℕ} (hL : 0 < L) (i : ι) {H b : Op (ι → ℕ)}
    (hH : IsDiag H fun x => ((weight L i x : ℝ) : ℂ))
    {s : Setoid (ι → ℕ)} {n : ℕ} (hb : Prop' s n b) {M : ℝ} (hM : ‖b‖ ≤ M) :
    ‖H * b - b * H‖ ≤ (ballCard ι n : ℝ) * (n / L * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hc : ∀ x y, coef (H * b - b * H) x y =
      (((weight L i x : ℝ) : ℂ) - ((weight L i y : ℝ) : ℂ)) * coef b x y := fun x y => by
    rw [coef_sub, coef_diag_mul hH, coef_mul_diag hH]; ring
  refine norm_le_of_sparse (sparse_near n) (by positivity) (fun x y => ?_) fun x y hxy => ?_
  · rw [hc]
    by_cases h0 : coef b x y = 0
    · rw [h0, mul_zero, norm_zero]; positivity
    · rw [norm_mul]
      gcongr
      · exact norm_weight_sub_le hL i (hb x y h0).2
      · exact (norm_coef_le _ _ _).trans hM
  · rw [hc]
    have h0 : coef b x y = 0 := by
      by_contra h0
      exact hxy (hb x y h0).2
    rw [h0, mul_zero]

theorem slab_of_weight_ne_zero {L n : ℕ} (hn : n ≤ L) {s : Setoid (ι → ℕ)} {i : ι} {x y : ι → ℕ}
    (h1 : ((weight L i x : ℝ) : ℂ) ≠ 0) (h2 : s x y) (h3 : Near n x y) : slab s i (6 * L) 0 x y :=
  slab_iff.2 ⟨h2, div_eq_of_cutoff_ne_zero hn (h3 i).1 (h3 i).2 (cutoff_of_weight_ne_zero h1)⟩

theorem slab_of_weight_ne_one {L n : ℕ} (hL : 0 < L) (hn : n ≤ L) {s : Setoid (ι → ℕ)} {i : ι}
    {x y : ι → ℕ} (h1 : 1 - ((weight L i x : ℝ) : ℂ) ≠ 0) (h2 : s x y) (h3 : Near n x y) :
    slab s i (6 * L) (3 * L) x y :=
  slab_iff.2 ⟨h2, div_eq_of_cutoff_ne hL hn (h3 i).1 (h3 i).2 (cutoff_of_weight_ne_one hL h1)⟩

/-- Everything that is needed for the decomposition, as statements about operators. -/
theorem exists_weight_data [Fintype ι] (s : Setoid (ι → ℕ)) (i : ι) (X : Finset (Op (ι → ℕ)))
    (hX : ∀ a ∈ X, a ∈ roe s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P c : ℕ) (H Q : Op (ι → ℕ)), 0 < P ∧ (∀ t, H ∈ roe t) ∧ ‖H‖ ≤ 1 ∧ (∀ t, Q ∈ roe t) ∧
      H = star Q * Q ∧ ∀ a ∈ X, ‖H * a - a * H‖ < ε ∧
        (∃ b ∈ roe (slab s i P 0), ‖H * a - b‖ < ε) ∧
        (∃ b ∈ roe (slab s i P c), ‖(1 - H) * a - b‖ < ε) ∧
        ∃ b ∈ roe (slab s i P 0 ⊓ slab s i P c), ‖H * (1 - H) * a - b‖ < ε := by
  classical
  -- approximation by operators of finite propagation
  have happ : ∀ a : Op (ι → ℕ), ∃ (b : Op (ι → ℕ)) (n : ℕ),
      a ∈ X → Prop' s n b ∧ ‖a - b‖ < ε / 8 := by
    intro a
    by_cases ha : a ∈ X
    · obtain ⟨b, ⟨n, hb⟩, hab⟩ := exists_approx (hX a ha) (show 0 < ε / 8 by positivity)
      exact ⟨b, n, fun _ => ⟨hb, hab⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose b p hbp using happ
  let n := X.sup p
  have hpn : ∀ a ∈ X, Prop' s n (b a) := fun a ha x y hxy =>
    ⟨((hbp a ha).1 x y hxy).1, ((hbp a ha).1 x y hxy).2.mono (Finset.le_sup ha)⟩
  have hab : ∀ a ∈ X, ‖a - b a‖ ≤ ε / 8 := fun a ha => (hbp a ha).2.le
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ X, ‖b a‖ ≤ M :=
    ⟨∑ a ∈ X, ‖b a‖, by positivity, fun a ha =>
      Finset.single_le_sum (f := fun a => ‖b a‖) (fun _ _ => norm_nonneg _) ha⟩
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((ballCard ι n : ℝ) * (n * M) / (ε / 4))
  let L := L₀ + n + 1
  have hL : 0 < L := by omega
  have hnL : n ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hLn : (ballCard ι n : ℝ) * (n / L * M) < ε / 4 := by
    have h1 : (L₀ : ℝ) < L := by exact_mod_cast (by omega : L₀ < L)
    have h2 := hL₀.trans h1
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : (ballCard ι n : ℝ) * (n / L * M) = (ballCard ι n : ℝ) * (n * M) / L := by ring
    rw [h3, div_lt_iff₀ hLR]
    linarith
  obtain ⟨H, Q, hH, hHn, hQ, hHQ⟩ := exists_weight_op hL i
  have hH' : IsDiag (1 - H) fun x => 1 - ((weight L i x : ℝ) : ℂ) :=
    fun x y => by rw [coef_sub, coef_one, hH]; split_ifs <;> simp
  have hHH : IsDiag (H * (1 - H)) fun x =>
      ((weight L i x : ℝ) : ℂ) * (1 - ((weight L i x : ℝ) : ℂ)) := fun x y => by
    rw [coef_diag_mul hH, hH']; split_ifs <;> simp
  have h1H : ‖1 - H‖ ≤ 2 := by
    have h1 : ‖(1 : Op (ι → ℕ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_sub_le _ _).trans (by linarith)
  have hHH2 : ‖H * (1 - H)‖ ≤ 2 := by
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg H, norm_nonneg (1 - H)]
  have near : ∀ {d : Op (ι → ℕ)}, ‖d‖ ≤ 2 → ∀ a ∈ X, ‖d * a - d * b a‖ < ε := by
    intro d hd a ha
    rw [← mul_sub]
    calc _ ≤ ‖d‖ * ‖a - b a‖ := norm_mul_le _ _
      _ ≤ 2 * (ε / 8) := by gcongr; exact hab a ha
      _ < ε := by linarith
  refine ⟨6 * L, 3 * L, H, Q, by omega, fun t => roeAlg_le t (diag_mem hH t), hHn,
    fun t => roeAlg_le t (hQ t), hHQ, fun a ha => ⟨?_, ?_, ?_, ?_⟩⟩
  · have e1 : H * a - a * H = H * (a - b a) - (a - b a) * H + (H * b a - b a * H) := by
      rw [mul_sub, sub_mul]; abel
    rw [e1]
    calc _ ≤ ‖H‖ * ‖a - b a‖ + ‖a - b a‖ * ‖H‖ + ‖H * b a - b a * H‖ :=
          (norm_add_le _ _).trans (by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
      _ ≤ 1 * (ε / 8) + ε / 8 * 1 + (ballCard ι n : ℝ) * (n / L * M) := by
          gcongr
          exacts [hab a ha, hab a ha, norm_commutator_le hL i hH (hpn a ha) (hM a ha)]
      _ < ε := by linarith
  · exact ⟨_, roeAlg_le _ (diag_mul_mem hH (hpn a ha) fun x y => slab_of_weight_ne_zero hnL),
      near (hHn.trans one_le_two) a ha⟩
  · exact ⟨_, roeAlg_le _ (diag_mul_mem hH' (hpn a ha) fun x y => slab_of_weight_ne_one hL hnL),
      near h1H a ha⟩
  · exact ⟨_, roeAlg_le _ (diag_mul_mem hHH (hpn a ha) fun x y h1 h2 h3 =>
      ⟨slab_of_weight_ne_zero hnL (left_ne_zero_of_mul h1) h2 h3,
        slab_of_weight_ne_one hL hnL (right_ne_zero_of_mul h1) h2 h3⟩), near hHH2 a ha⟩

/-- A criterion for closed subalgebras of a C⋆-algebra. -/
theorem decomposesOver_of_sub {B : Type*} [CStarAlgebra B] {𝒞 : AlgClass} (S : StarSubalgebra ℂ B)
    [IsClosed (S : Set B)]
    (h : ∀ (X : Finset ↥S) (ε : ℝ), 0 < ε → ∃ (C D E : StarSubalgebra ℂ B)
      (_ : IsClosed (C : Set B)) (_ : IsClosed (D : Set B)) (_ : IsClosed (E : Set B)) (H Q : B),
      (𝒞 ↥C ∧ 𝒞 ↥D ∧ 𝒞 ↥E) ∧ (C ≤ S ∧ D ≤ S ∧ E ≤ C ∧ E ≤ D) ∧
      (H ∈ S ∧ H ∈ E ∧ Q ∈ S ∧ H = star Q * Q ∧ ‖H‖ ≤ 1) ∧
      ∀ a ∈ X, ‖H * a - a * H‖ < ε ∧ (∃ b ∈ C, ‖H * a - b‖ < ε) ∧
        (∃ b ∈ D, ‖(1 - H) * a - b‖ < ε) ∧ ∃ b ∈ E, ‖H * (1 - H) * a - b‖ < ε) :
    DecomposesOver 𝒞 ↥S := by
  intro X ε hε
  obtain ⟨C, D, E, _, _, _, H, Q, h𝒞, ⟨hC, hD, hEC, hED⟩, ⟨hHS, hHE, hQ, hHQ, hHn⟩, hX⟩ := h X ε hε
  have hE : E ≤ S := hEC.trans hC
  have hinj : ∀ {F : StarSubalgebra ℂ B} (hF : F ≤ S), Function.Injective
      (NonUnitalStarAlgHom.ofClass (StarSubalgebra.inclusion hF) : ↥F →⋆ₙₐ[ℂ] ↥S) :=
    fun hF a b hab => Subtype.ext (congrArg (Subtype.val : ↥S → B) hab)
  refine ⟨↥C, ↥D, ↥E, inferInstance, inferInstance, inferInstance,
    .ofClass (StarSubalgebra.inclusion hC), .ofClass (StarSubalgebra.inclusion hD),
    .ofClass (StarSubalgebra.inclusion hE), ⟨H, hHS⟩, h𝒞, ⟨hinj hC, hinj hD, hinj hE⟩,
    ⟨⟨Q, hQ⟩, Subtype.ext hHQ⟩, hHn, fun a ha => ?_,
    fun e he => ⟨⟨⟨e, hEC e.2⟩, he, ?_⟩, ⟨e, hED e.2⟩, he, ?_⟩, fun e _ => ⟨⟨H, hHE⟩ * e, ?_⟩⟩
  · obtain ⟨h1, ⟨b₁, hb₁, h2⟩, ⟨b₂, hb₂, h3⟩, ⟨b₃, hb₃, h4⟩⟩ := hX a ha
    exact ⟨h1, ⟨⟨b₁, hb₁⟩, h2⟩, ⟨⟨b₂, hb₂⟩, h3⟩, ⟨⟨b₃, hb₃⟩, h4⟩⟩
  · change ‖(e : B) - e‖ < ε
    rw [sub_self, norm_zero]; exact hε
  · change ‖(e : B) - e‖ < ε
    rw [sub_self, norm_zero]; exact hε
  · change ‖H * (e : B) - H * e‖ < ε
    rw [sub_self, norm_zero]; exact hε

/-- Cutting along a coordinate decomposes the algebra. -/
theorem decomposesOver_roe [Fintype ι] {𝒞 : AlgClass.{0}} (s : Setoid (ι → ℕ)) (i : ι)
    (h𝒞 : ∀ t, t ≤ s → Bd t i → 𝒞 ↥(roe t)) : DecomposesOver 𝒞 ↥(roe s) := by
  classical
  refine decomposesOver_of_sub (roe s) fun X ε hε => ?_
  obtain ⟨P, c, H, Q, hP, hH, hHn, hQ, hHQ, hdata⟩ := exists_weight_data s i
    (X.image Subtype.val) (fun a ha => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      exact b.2) hε
  have hC : slab s i P 0 ≤ s := slab_le _ _ _ _
  have hD : slab s i P c ≤ s := slab_le _ _ _ _
  have hEC : slab s i P 0 ⊓ slab s i P c ≤ slab s i P 0 := inf_le_left
  have hED : slab s i P 0 ⊓ slab s i P c ≤ slab s i P c := inf_le_right
  exact ⟨roe (slab s i P 0), roe (slab s i P c), roe (slab s i P 0 ⊓ slab s i P c),
    inferInstance, inferInstance, inferInstance, H, Q,
    ⟨h𝒞 _ hC (bd_slab _ _ hP _), h𝒞 _ hD (bd_slab _ _ hP _),
      h𝒞 _ (hEC.trans hC) ((bd_slab _ _ hP _).mono hEC)⟩,
    ⟨roe_mono hC, roe_mono hD, roe_mono hEC, roe_mono hED⟩, ⟨hH s, hH _, hQ s, hHQ, hHn⟩,
    fun a ha => hdata a (Finset.mem_image_of_mem _ ha)⟩

end TruthMines.ComplexityRankValues
