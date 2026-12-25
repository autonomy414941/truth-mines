module

public import TruthMines.Results.TotallyRealFiniteFold.Balance

/-!
# A finite cone of totally positive integers

The vectors of conjugates of powers of expanding elements approach the
coordinate rays after normalization. A single cone on these vectors contains
every balanced positive vector. Rounding down its coefficients leaves only
finitely many possible integral remainders.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Filter Topology

private lemma almost_diagonal {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : ℝ} (hc : 1 ≤ C) (A : ι → ι → ℝ)
    (diag : ∀ i, A i i = 1)
    (off : ∀ i j, i ≠ j → |A i j| ≤ 1 / (2 * C * Fintype.card ι))
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hbal : ∀ i j, y i ≤ C * y j) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ j, y j = ∑ i, c i * A i j := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  have hc' : 0 < C := by linarith
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have err (c : ι → ℝ) : ∃ k, (∀ i, |c i| ≤ |c k|) ∧
      ∀ j, |L c j - c j| ≤ |c k| / (2 * C) := by
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun i => |c i|) Finset.univ_nonempty
    refine ⟨k, fun i => hk i (Finset.mem_univ _), fun j => ?_⟩
    have hh : L c j - c j = ∑ i, (c i * A i j - if i = j then c i else 0) := by
      simp [Finset.sum_sub_distrib, L]
    rw [hh]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ι, |c k| * (1 / (2 * C * Fintype.card ι)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i
          rw [diag, mul_one, ite_eq_left rfl, sub_self, abs_zero]
          positivity
        · rw [ite_eq_right h, sub_zero, abs_mul]
          exact mul_le_mul (hk i hi) (off i j h) (abs_nonneg _) (abs_nonneg _)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  have bound (c : ι → ℝ) (k : ι) (hk : |L c k - c k| ≤ |c k| / (2 * C)) :
      |c k| ≤ 2 * |L c k| := by
    have ha := abs_sub_abs_le_abs_sub (c k) (L c k)
    rw [abs_sub_comm] at ha
    have hm : |c k| / (2 * C) ≤ |c k| / 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    linarith
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c he
    obtain ⟨k, hk, h⟩ := err c
    have hh := bound c k (h k)
    rw [he, Pi.zero_apply, abs_zero, mul_zero] at hh
    exact funext fun i => abs_nonpos_iff.mp ((hk i).trans hh)
  obtain ⟨c, he⟩ := LinearMap.injective_iff_surjective.mp hinj y
  refine ⟨c, ?_, fun j => (congrFun he j).symm⟩
  obtain ⟨k, _, h⟩ := err c
  have hh := bound c k (h k)
  rw [he, abs_of_nonneg (hy k)] at hh
  intro j
  have hle : |c k| / (2 * C) ≤ y j := (div_le_iff₀ (by positivity)).mpr (by
    linarith [hbal k j])
  have h' := (le_abs_self _).trans ((h j).trans hle)
  rw [he] at h'
  linarith

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

private lemma thin_ray (v : InfinitePlace K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : 𝓞 K, Positive b ∧ ∀ w, v ≠ w → |ev w b / ev v b| ≤ δ := by
  obtain ⟨a, ha, ho⟩ := expanding_element v
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).eventually (gt_mem_nhds hδ)).exists
  have hp (w : InfinitePlace K) : 0 < ev w a := by
    by_cases hw : w = v
    · subst w; linarith
    · exact (ho w hw).1
  refine ⟨a ^ n, fun w => by rw [map_pow]; exact pow_pos (hp w) _, fun w hw => ?_⟩
  rw [map_pow, map_pow, abs_of_pos (div_pos (pow_pos (hp w) _) (pow_pos (hp v) _))]
  exact (div_le_self (pow_nonneg (hp w).le _) (one_le_pow₀ ha.le)).trans
    ((pow_le_pow_left₀ (hp w).le (ho w (Ne.symm hw)).2.le n).trans hn.le)

theorem balanced_cone (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    {C : ℝ} (hc : 1 ≤ C) :
    ∃ b : InfinitePlace K → 𝓞 K, (∀ i, Positive (b i)) ∧ ∀ y : 𝓞 K,
      Positive y → (∀ v w, ev v y ≤ C * ev w y) →
        ∃ c : InfinitePlace K → ℝ, (∀ i, 0 ≤ c i) ∧
          ∀ j, ev j y = ∑ i, c i * ev j (b i) := by
  have hδ : 0 < 1 / (2 * C * Fintype.card (InfinitePlace K)) := by
    have : 0 < C := by linarith
    positivity
  choose b hb hthin using fun v : InfinitePlace K => thin_ray v hδ
  refine ⟨b, hb, fun y hy hbal => ?_⟩
  obtain ⟨c, hn, he⟩ := almost_diagonal hc (fun i j => ev j (b i) / ev i (b i))
    (fun i => div_self (hb i i).ne') hthin (fun j => ev j y) hy.nonneg hbal
  refine ⟨fun i => c i / ev i (b i), fun i => div_nonneg (hn i) (hb i i).le, fun j => ?_⟩
  rw [he j]
  exact Finset.sum_congr rfl fun i _ => by ring

universe u

/-- A finite collection of totally positive integers generates, by addition,
a representative of each positive orbit under squares of units. -/
theorem integral_cone (K : Type u) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ (ι : Type u) (_ : Fintype ι) (b : ι → 𝓞 K), (∀ i, Positive (b i)) ∧
      ∀ x : 𝓞 K, Positive x → ∃ (u : (𝓞 K)ˣ) (n : ι → ℕ),
        u.val ^ 2 * x = ∑ i, (n i : 𝓞 K) * b i := by
  classical
  obtain ⟨C, hc, hbal⟩ := balance K
  obtain ⟨b, hb, hcone⟩ := balanced_cone K hc
  obtain ⟨B, _, hB⟩ := upper (fun v => ∑ i, ev v (b i))
  let S : Set (𝓞 K) := {r | Positive r ∧ ∀ v, |ev v r| ≤ B}
  have hs : S.Finite := (finite_box K B).subset fun _ h => h.2
  let : Fintype S := hs.fintype
  let w : InfinitePlace K ⊕ S → 𝓞 K := Sum.elim b Subtype.val
  refine ⟨InfinitePlace K ⊕ S, inferInstance, w, ?_, fun x hx => ?_⟩
  · rintro (i | r)
    · exact hb i
    · exact r.property.1
  obtain ⟨u, hu⟩ := hbal x hx
  let y := u.val ^ 2 * x
  obtain ⟨c, hn, he⟩ := hcone y (hx.scale u) hu
  let z := ∑ i, (⌊c i⌋₊ : 𝓞 K) * b i
  let r := y - z
  have hr (v : InfinitePlace K) : 0 ≤ ev v r ∧ ev v r ≤ B := by
    have he' : ev v r = ∑ i, (c i - ⌊c i⌋₊) * ev v (b i) := by
      simp only [r, z, map_sub, he v, map_sum, map_mul, map_natCast, sub_mul,
        Finset.sum_sub_distrib]
    rw [he']
    refine ⟨Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (Nat.floor_le (hn i))) (hb i v).le, ?_⟩
    apply le_trans _ (hB v)
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hb i v).le
      (by linarith [Nat.lt_floor_add_one (c i)])
  have hres : ∃ m : S → ℕ, (∑ i, (m i : 𝓞 K) * i.val) = r := by
    by_cases hz : r = 0
    · exact ⟨fun _ => 0, by simp [hz]⟩
    have hp : Positive r := Nonneg.positive (fun v => (hr v).1) hz
    let r' : S := ⟨r, hp, fun v => by rw [abs_of_pos (hp v)]; exact (hr v).2⟩
    exact ⟨fun i => if i = r' then 1 else 0, by simp [ite_mul, r']⟩
  obtain ⟨m, hm⟩ := hres
  refine ⟨u, Sum.elim (fun i => ⌊c i⌋₊) m, ?_⟩
  rw [Fintype.sum_sum_type]
  change y = z + ∑ i, (m i : 𝓞 K) * i.val
  rw [hm, show r = y - z from rfl, add_sub_cancel]

end TruthMines.Results.TotallyRealFiniteFold
