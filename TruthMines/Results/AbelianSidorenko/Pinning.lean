module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

@[expose] public section

/-!
# Pinning individual positions with a common observation rule

Each sample produces one observation at each position. To distinguish two
positions, first restrict **all** observations to the same set. A rigid
rainbow sample implies that some such restriction distinguishes the two
one-position distributions. Exponentiating a quadratic score turns that
distinction into a strict inequality between partition functions.
-/

open Filter Topology Finset
noncomputable section
namespace AbelianSidorenko

variable {E Ω B : Type} [Fintype E] [Fintype Ω] [DecidableEq B]

def seen (d : Ω → E → B) (x : Ω) : Finset B := univ.image (d x)

def hits (d : Ω → E → B) (S : Finset B) (b : B) (e : E) : ℝ :=
  ∑ x : Ω, if seen d x ⊆ S then (if d x e = b then 1 else 0) else 0

/-- Inverting the sum over subsets recovers the count with an exact range. -/
private lemma exact_range (d : Ω → E → B) (b : B) (i j : E)
    (h : ∀ S, hits d S b i = hits d S b j) (S : Finset B) :
    (∑ x : Ω, if seen d x = S then (if d x i = b then (1:ℝ) else 0) else 0) =
    (∑ x : Ω, if seen d x = S then (if d x j = b then (1:ℝ) else 0) else 0) := by
  let f (e : E) (T : Finset B) :=
    ∑ x : Ω, if seen d x = T then (if d x e = b then (1:ℝ) else 0) else 0
  have split (e : E) (U : Finset B) : ∑ T ∈ U.powerset, f e T = hits d U b e := by
    unfold f hits
    rw [sum_comm]
    simp [sum_ite_eq, mem_powerset]
  change f i S = f j S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hsum : ∑ T ∈ S.powerset, f i T = ∑ T ∈ S.powerset, f j T := by
      rw [split, split, h]
    rw [← add_sum_erase _ _ (mem_powerset_self S),
        ← add_sum_erase _ (f j) (mem_powerset_self S)] at hsum
    refine add_right_cancel (hsum.trans ?_)
    apply congrArg (f j S + ·)
    exact sum_congr rfl fun T hT => (ih T (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp (mem_erase.mp hT).2, (mem_erase.mp hT).1⟩)).symm

lemma distinguish (d : Ω → E → B) (x₀ : Ω) (hd : Function.Injective (d x₀))
    (hr : ∀ (x : Ω) (σ : E ≃ E), (∀ e, d x e = d x₀ (σ e)) → ∀ e, σ e = e)
    (i j : E) (hij : i ≠ j) : ∃ S b, hits d S b i ≠ hits d S b j := by
  classical
  by_contra! h
  have he := exact_range d (d x₀ i) i j (fun S => h S _) (seen d x₀)
  have heq (x : Ω) (hx : seen d x = seen d x₀) : d x j ≠ d x₀ i := by
    have hex (k : E) : ∃ l, d x k = d x₀ l := by
      have hm : d x k ∈ seen d x := mem_image_of_mem _ (mem_univ k)
      rw [hx] at hm
      obtain ⟨l,_,hl⟩ := mem_image.mp hm
      exact ⟨l,hl.symm⟩
    choose σ hσ using hex
    have sur : Function.Surjective σ := by
      intro l
      have hm : d x₀ l ∈ seen d x₀ := mem_image_of_mem _ (mem_univ l)
      rw [← hx] at hm
      obtain ⟨k,_,hk⟩ := mem_image.mp hm
      exact ⟨k,hd ((hσ k).symm.trans hk)⟩
    have hj : σ j = j := hr x (Equiv.ofBijective σ
      (Finite.surjective_iff_bijective.mp sur)) hσ j
    rw [hσ, hj]
    exact hd.ne hij.symm
  have hz : (∑ x : Ω, if seen d x = seen d x₀ then
      (if d x j = d x₀ i then (1:ℝ) else 0) else 0) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    split_ifs with h₁ h₂
    · exact (heq x h₁ h₂).elim
    all_goals rfl
  rw [hz] at he
  exact (ne_of_gt (sum_pos' (fun x _ => by split_ifs <;> norm_num)
    ⟨x₀, mem_univ _, by simp⟩)) he

/-- Sum over all samples, with role assignment σ. -/
def part (d : Ω → E → B) (w : E → B → ℝ) (σ : E → E) : ℝ :=
  ∑ x, ∏ i, w (σ i) (d x i)

omit [Fintype Ω] in
private lemma exp_gain (A : Finset Ω) (f g : Ω → ℝ)
    (h : ∑ x ∈ A, g x < ∑ x ∈ A, f x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ x ∈ A, Real.exp (t*g x) < ∑ x ∈ A, Real.exp (t*f x) := by
  have hd (v : Ω → ℝ) :
      HasDerivAt (fun t => ∑ x ∈ A, Real.exp (t*v x)) (∑ x ∈ A, v x) 0 :=
    HasDerivAt.fun_sum fun x _ => by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v x)).exp
  have hp := ((hd f).sub (hd g)).tendsto_slope_zero_right.eventually
    (lt_mem_nhds (sub_pos.mpr h))
  filter_upwards [hp, self_mem_nhdsWithin] with t ht ht'
  simp only [Pi.sub_apply, zero_add, zero_mul, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht')))

lemma one_test (d : Ω → E → B) (σ : E → E) (k : E) (S : Finset B) (b : B)
    (hne : hits d S b k ≠ hits d S b (σ k)) :
    ∃ w : E → B → ℝ, (∀ e z, 0 ≤ w e z) ∧ (∀ ρ, part d w ρ ≤ part d w id) ∧
      part d w σ < part d w id := by
  classical
  let A := univ.filter (fun x => seen d x ⊆ S)
  let m := (A.card : ℝ)
  let u := hits d S b
  let s (e : E) (z : B) := 2 * u e * m * (if z = b then 1 else 0) - (u e)^2
  let f (ρ : E → E) (x : Ω) := ∑ i, s (ρ i) (d x i)
  have hu (i : E) : ∑ x ∈ A, (if d x i = b then (1:ℝ) else 0) = u i := by
    simp only [A, sum_filter, u, hits]
  have hm : 0 < m := by
    suffices A ≠ ∅ by unfold m; exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr this)
    intro ha
    apply hne
    change u k = u (σ k)
    rw [← hu, ← hu, ha, sum_empty, sum_empty]
  have he (ρ : E → E) :
      (∑ x ∈ A, f id x) - (∑ x ∈ A, f ρ x) = ∑ i, m * (u i - u (ρ i))^2 := by
    unfold f
    rw [sum_comm, sum_comm (s := A), ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [s, id_eq, sum_sub_distrib, ← mul_sum, hu, sum_const, nsmul_eq_mul]
    dsimp [m]
    ring
  let w (t : ℝ) (e : E) (z : B) := if z ∈ S then Real.exp (t*s e z) else 0
  have hw (t : ℝ) (ρ : E → E) : part d (w t) ρ = ∑ x ∈ A, Real.exp (t*f ρ x) := by
    unfold part A
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have hi : seen d x ⊆ S ↔ ∀ i, d x i ∈ S := by simp [seen, image_subset_iff]
    by_cases h : seen d x ⊆ S
    · simp [w,hi.mp h,h,f,mul_sum,Real.exp_sum]
    · rw [ite_eq_right h]
      rw [hi] at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [w,hi])
  have better (ρ : E → E) (hρ : ∃ i, u i ≠ u (ρ i)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), part d (w t) ρ < part d (w t) id := by
    simp_rw [hw]
    apply exp_gain
    rw [← sub_pos, he]
    obtain ⟨i,hi⟩ := hρ
    exact sum_pos' (fun _ _ => by positivity)
      ⟨i, mem_univ _, mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ρ, part d (w t) ρ ≤ part d (w t) id := by
    apply eventually_all.mpr
    intro ρ
    by_cases hρ : ∃ i, u i ≠ u (ρ i)
    · exact (better ρ hρ).mono fun _ ht => ht.le
    push Not at hρ
    exact Eventually.of_forall fun t => le_of_eq (by simp [part,w,s,← hρ])
  obtain ⟨t,ht,ht'⟩ := (all.and (better σ ⟨k,hne⟩)).exists
  exact ⟨w t, fun _ _ => by unfold w; split <;> positivity, ht, ht'⟩

omit [DecidableEq B] in
lemma part_nonneg (d : Ω → E → B) {w : E → B → ℝ} (hw : ∀ e z, 0 ≤ w e z)
    (ρ : E → E) : 0 ≤ part d w ρ :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _

omit [DecidableEq B] in
lemma tensor_part {T : Type} [Fintype T] [DecidableEq T] (d : Ω → E → B)
    (w : T → E → B → ℝ) (ρ : E → E) :
    part (fun x : T → Ω => fun i t => d (x t) i)
      (fun e z => ∏ t, w t e (z t)) ρ = ∏ t, part d (w t) ρ := by
  unfold part
  rw [Fintype.prod_sum (fun t x => ∏ i, w t (ρ i) (d x i))]
  exact sum_congr rfl fun _ _ => prod_comm

abbrev Tests (E : Type) := {σ : E → E // σ ≠ id}

/-- Test each incorrect assignment on a separate coordinate. -/
lemma unique_maximum [DecidableEq E] (d : Ω → E → B) (x₀ : Ω)
    (hd : Function.Injective (d x₀))
    (hr : ∀ (x : Ω) (σ : E ≃ E), (∀ e, d x e = d x₀ (σ e)) → ∀ e, σ e = e) :
    ∃ w : E → (Tests E → B) → ℝ, (∀ e z, 0 ≤ w e z) ∧
      let Z := part (fun x : Tests E → Ω => fun i t => d (x t) i) w
      0 < Z id ∧ ∀ ρ, ρ ≠ id → Z ρ < Z id := by
  classical
  have ht (τ : Tests E) :
      ∃ w : E → B → ℝ, (∀ e z, 0 ≤ w e z) ∧ (∀ ρ, part d w ρ ≤ part d w id) ∧
        part d w τ.val < part d w id := by
    obtain ⟨k,hk⟩ : ∃ k, k ≠ τ.val k := by
      by_contra! h
      exact τ.property (funext fun k => (h k).symm)
    obtain ⟨S,b,hb⟩ := distinguish d x₀ hd hr k (τ.val k) hk
    exact one_test d τ.val k S b hb
  choose w hw hle hlt using ht
  have hp (t : Tests E) : 0 < part d (w t) id :=
    lt_of_le_of_lt (part_nonneg d (hw t) _) (hlt t)
  refine ⟨fun e z => ∏ t, w t e (z t), fun _ _ => prod_nonneg fun _ _ => hw _ _ _, ?_⟩
  dsimp only
  constructor
  · rw [tensor_part d w]
    exact prod_pos fun t _ => hp t
  intro ρ hρ
  let t : Tests E := ⟨ρ,hρ⟩
  rw [tensor_part d w, tensor_part d w, ← mul_prod_erase _ _ (mem_univ t),
      ← mul_prod_erase _ (fun j => part d (w j) id) (mem_univ t)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => part_nonneg d (hw j) ρ) (fun j _ => hle j ρ))
    (part_nonneg d (hw t) ρ)) (mul_lt_mul_of_pos_right (hlt t) (prod_pos fun j _ => hp j))

/-- Amplification only uses that the uniquely preferred assignment has a
negative coefficient. No bounds on the other coefficients are needed. -/
lemma amplify [DecidableEq E] (Z C : (E → E) → ℝ)
    (hz : ∀ ρ, 0 ≤ Z ρ) (hp : 0 < Z id)
    (hm : ∀ ρ, ρ ≠ id → Z ρ < Z id) (hc : C id < 0) :
    ∃ n : ℕ, ∑ ρ, Z ρ ^ n * C ρ < 0 := by
  let f (n : ℕ) (ρ : E → E) := (Z ρ / Z id)^n * C ρ
  have ht (ρ : E → E) : Tendsto (fun n => f n ρ) atTop (𝓝 (if ρ = id then C id else 0)) := by
    by_cases h : ρ = id
    · simp [f,h, hp.ne']
    rw [ite_eq_right h]
    simpa [f] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hz ρ) hp.le) ((div_lt_one hp).mpr (hm ρ h))).mul_const (C ρ)
  have hl : Tendsto (fun n => ∑ ρ, f n ρ) atTop (𝓝 (C id)) := by
    simpa using tendsto_finsetSum univ (fun ρ _ => ht ρ)
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hc)).exists
  refine ⟨n, ?_⟩
  have eq : ∑ ρ, f n ρ = (∑ ρ, Z ρ^n * C ρ) / Z id^n := by
    simp only [f,div_pow,div_mul_eq_mul_div,Finset.sum_div]
  rw [eq] at hn
  simpa using (div_lt_iff₀ (pow_pos hp n)).mp hn

/-- Hide the large but finite test index behind an existential. -/
theorem pin [DecidableEq E] (d : Ω → E → B) (x₀ : Ω) (hd : Function.Injective (d x₀))
    (hr : ∀ (x : Ω) (σ : E ≃ E), (∀ e, d x e = d x₀ (σ e)) → ∀ e, σ e = e)
    (C : (E → E) → ℝ) (hc : C id < 0) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (n : ℕ) (w : E → (T → B) → ℝ),
      (∀ i z, 0 ≤ w i z) ∧
      ∑ σ, part (fun x : T → Ω => fun i t => d (x t) i) w σ ^ n * C σ < 0 := by
  obtain ⟨w,hw,hp,hm⟩ := unique_maximum d x₀ hd hr
  obtain ⟨n,hn⟩ := amplify _ C (part_nonneg _ hw) hp hm hc
  exact ⟨Tests E, inferInstance, inferInstance, n, w, hw, hn⟩

end AbelianSidorenko
