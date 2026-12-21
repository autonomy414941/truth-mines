import TruthMines.AbelianSidorenko.Main
import TruthMines.AbelianSidorenko.Collisions
import Mathlib.Analysis.Convex.Mul

/-!
Sample a symmetric set in G × T. The auxiliary coordinate in T is its
own negative. Use one independent coin for each pair of opposite differences,
and exclude every difference with auxiliary coordinate zero.
-/

open OAI.SidorenkoCounterexample Finset Filter Topology
noncomputable section
namespace AbelianSidorenko

private def bit (b : Bool) : ℝ := if b then 1 else 0

private lemma independent_product {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (p : J → FiniteLaw Bool) (e : I → J) (he : Function.Injective e) :
    (FiniteLaw.independent p).mean (fun b => ∏ i, bit (b (e i))) =
      ∏ i, (p (e i)).mean bit := by
  let S := univ.image e
  let F (j : J) (b : Bool) := if j ∈ S then bit b else 1
  have ha (b : J → Bool) : (∏ i, bit (b (e i))) = ∏ j, F j (b j) := by
    rw [← prod_subset (subset_univ S) (fun j _ hj => by simp [F, hj])]
    unfold S
    rw [prod_image he.injOn]
    exact prod_congr rfl fun i _ => by simp [F, S]
  simp_rw [ha, FiniteLaw.independent_mean_product]
  rw [← prod_subset (subset_univ S) (fun j _ hj => by simp [F, hj])]
  unfold S
  rw [prod_image he.injOn]
  exact prod_congr rfl fun i _ => (p _).mean_congr fun _ => by simp [F, S]

private lemma independent_one {J : Type} [Fintype J] [DecidableEq J]
    (p : J → FiniteLaw Bool) (j : J) :
    (FiniteLaw.independent p).mean (fun b => bit (b j)) = (p j).mean bit := by
  simpa only [Fintype.prod_unique] using
    independent_product p (fun _ : Unit => j) (fun _ _ _ => Subsingleton.elim _ _)

variable {G T : Type} [AddCommGroup G] [AddCommGroup T] [DecidableEq G] [DecidableEq T]

private def reprPair (g : G) : G :=
  Classical.choose (show ∃ r, r ∈ ({g,-g} : Finset G) from ⟨g,by simp⟩)

private lemma repr_neg (g : G) : reprPair (-g) = reprPair g := by
  unfold reprPair
  have h : ({-g,- -g} : Finset G) = {g,-g} := by
    ext x
    simp [or_comm]
  congr 1
  exact funext fun _ => by rw [h]

private lemma repr_value {f : G → ℝ} (hs : ∀ g, f (-g) = f g) (g : G) :
    f (reprPair g) = f g := by
  have h : reprPair g ∈ ({g,-g} : Finset G) := Classical.choose_spec
    (show ∃ r, r ∈ ({g,-g} : Finset G) from ⟨g,by simp⟩)
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h <;> simp [h, hs]

private def key (z : G × T) : G × T := (reprPair z.1, z.2)

private def sample (b : G × T → Bool) (z : G × T) : ℝ :=
  if z.2 = 0 then 0 else bit (b (key z))

private lemma sample_nonneg (b : G × T → Bool) (z : G × T) :
    0 ≤ sample b z := by unfold sample bit; split_ifs <;> norm_num

private lemma sample_le (b : G × T → Bool) (z : G × T) :
    sample b z ≤ 1 := by unfold sample bit; split_ifs <;> norm_num

private lemma sample_symm (hT : ∀ t : T, -t = t) (b : G × T → Bool) (z : G × T) :
    sample b (-z) = sample b z := by simp [sample, key, repr_neg, hT]

variable [Fintype G] [Fintype T]

private lemma swap {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : FiniteLaw A) (f : A → B → ℝ) :
    p.mean (fun a => uniformMean (f a)) = uniformMean fun b => p.mean fun a => f a b := by
  simpa only [FiniteLaw.mean_uniform] using p.mean_swap FiniteLaw.uniform f

private lemma expected_mean (p : G × T → FiniteLaw Bool) (f : G → ℝ)
    (hp : ∀ z, (p (key z)).mean bit = f z.1) :
    (FiniteLaw.independent p).mean (fun b => uniformMean (sample b)) =
      (1 - 1 / Fintype.card T) * uniformMean f := by
  rw [swap, uniformMean_prod]
  have h (g : G) : uniformMean (fun t : T =>
      (FiniteLaw.independent p).mean fun b => sample b (g,t)) =
      f g * (1 - 1 / Fintype.card T) := by
    have e (t : T) : (FiniteLaw.independent p).mean (fun b => sample b (g,t)) =
        f g * (1 - if t = 0 then 1 else 0) := by
      by_cases ht : t = 0
      · simp [sample,ht]
      · simp only [sample, ite_eq_right ht, independent_one, hp, sub_zero, mul_one]
    simp_rw [e, uniformMean_mul, uniformMean_sub, uniformMean_const]
    simp [uniformMean]
  simp_rw [h, mul_comm (f _) _, uniformMean_mul]

private def join : Draw G × Draw T ≃ Draw (G × T) where
  toFun x := (fun i => (x.1.1 i, x.2.1 i), fun j => (x.1.2 j, x.2.2 j))
  invFun x := ((fun i => (x.1 i).1, fun j => (x.2 j).1),
               (fun i => (x.1 i).2, fun j => (x.2 j).2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma expected_product (p : G × T → FiniteLaw Bool) (f : G → ℝ)
    (hp : ∀ z, (p (key z)).mean bit = f z.1) (hf : ∀ g, 0 ≤ f g)
    (x : Draw G) (y : Draw T) :
    (FiniteLaw.independent p).mean (fun b => ∏ k, sample b (obs x k, obs y k)) ≤
      (∏ k, f (obs x k)) + collisionCount y := by
  by_cases hy : Function.Injective (obs y)
  · let e k := key (obs x k, obs y k)
    have he : Function.Injective e := fun _ _ h => hy (congrArg Prod.snd h)
    refine le_trans ?_ (le_add_of_nonneg_right (collision_nonneg y))
    calc
      _ ≤ (FiniteLaw.independent p).mean (fun b => ∏ k, bit (b (e k))) := by
        apply FiniteLaw.mean_mono
        intro b
        refine prod_le_prod₀ (fun _ _ => sample_nonneg _ _) fun k _ => ?_
        change sample b _ ≤ bit (b (key (obs x k, obs y k)))
        unfold sample bit
        split_ifs <;> norm_num
      _ = _ := by
        rw [independent_product p e he]
        exact prod_congr rfl fun k _ => hp (obs x k, obs y k)
  · refine le_trans (FiniteLaw.mean_bound _ (c := 1) fun _ =>
      prod_le_one₀ (fun _ _ => sample_nonneg _ _) (fun _ _ => sample_le _ _)) ?_
    exact (collision_one y hy).trans (le_add_of_nonneg_left (prod_nonneg fun _ _ => hf _))

private lemma expected_density (p : G × T → FiniteLaw Bool) (f : G → ℝ)
    (hp : ∀ z, (p (key z)).mean bit = f z.1) (hf : ∀ g, 0 ≤ f g) :
    (FiniteLaw.independent p).mean (fun b => density (sample b)) ≤
      density f + 66^2 / (Fintype.card T : ℝ) := by
  unfold density
  rw [swap _ (fun b x => ∏ k, sample b (obs x k)), ← uniformMean_equiv join,
    uniformMean_prod]
  refine le_trans (uniformMean_mono fun x : Draw G =>
    uniformMean_mono fun y : Draw T => expected_product p f hp hf x y) ?_
  simp_rw [uniformMean_add, uniformMean_const]
  exact add_le_add le_rfl mean_collision_le

private lemma choose_dim (μ τ : ℝ) (hgap : τ < μ^66) :
    ∃ n : ℕ, τ + 66^2 / (Fintype.card (Fin n → ZMod 2) : ℝ) <
      ((1 - 1 / (Fintype.card (Fin n → ZMod 2) : ℝ)) * μ)^66 := by
  have ht : Tendsto (fun n : ℕ => (Fintype.card (Fin n → ZMod 2) : ℝ)) atTop atTop := by
    simpa [Fintype.card_fun, ZMod.card] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  have hl := tendsto_const_nhds (x := τ) |>.add (ht.inv_tendsto_atTop.const_mul (66^2))
  have hr := ((tendsto_const_nhds (x := (1:ℝ))).sub ht.inv_tendsto_atTop).mul_const μ
  have h := (hl.eventually_lt (hr.pow 66) (by simpa using hgap)).exists
  simpa only [Pi.inv_apply, div_eq_mul_inv, one_mul] using h

/-- Rounding uses opposite pairs of differences as coin indices. No
assumption about independence for adjacent edges of the host is needed. -/
private lemma rounding (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) (hu : ∀ g, f g ≤ 1)
    (hs : ∀ g, f (-g) = f g) (hgap : density f < (uniformMean f)^66) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (_ : DecidableEq H) (S : Finset H),
      0 ∉ S ∧ (∀ x, -x ∈ S ↔ x ∈ S) ∧
      density (fun x => if x ∈ S then 1 else 0) <
        ((S.card : ℝ) / Fintype.card H)^66 := by
  obtain ⟨n,hn⟩ := choose_dim _ _ hgap
  let V := Fin n → ZMod 2
  have hv (t : V) : -t = t := by
    funext i
    exact (by decide : ∀ z : ZMod 2, -z = z) (t i)
  let p (z : G × V) := FiniteLaw.mixture (FiniteLaw.dirac true) (FiniteLaw.dirac false)
    (f z.1) (hf z.1) (hu z.1)
  have hp (z : G × V) : (p (key z)).mean bit = f z.1 := by
    simp [p, key, FiniteLaw.mean_mixture, bit, repr_value hs]
  let q := FiniteLaw.independent p
  let a (b : G × V → Bool) := uniformMean (sample b)
  have hμ : q.mean (fun b => density (sample b)) < (q.mean a)^66 := by
    unfold q a
    rw [expected_mean p f hp]
    exact (expected_density p f hp hf).trans_lt hn
  have hj : (q.mean a)^66 ≤ q.mean (fun b => (a b)^66) := by
    simpa only [FiniteLaw.mean, smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 66).map_sum_le
      (t := univ) (w := q.weight) (p := a) (fun b _ => q.nonneg b) q.total
      (fun b _ => uniformMean_nonneg (sample_nonneg b))
  have hex : ∃ b, density (sample b) < (a b)^66 := by
    by_contra! h
    exact (hμ.trans_le hj).not_ge (q.mean_mono h)
  obtain ⟨b,hb⟩ := hex
  let S := univ.filter (fun z => sample b z = 1)
  have hm (z : G × V) : z ∈ S ↔ sample b z = 1 :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have hi (z : G × V) : sample b z = if z ∈ S then 1 else 0 := by
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz, (hm _).mp hz]
    · rw [ite_eq_right hz]
      have h := mt (hm z).mpr hz
      unfold sample bit at h ⊢
      split_ifs at h ⊢ <;> simp_all only [not_true_eq_false, zero_ne_one]
  have ha : a b = (S.card : ℝ) / Fintype.card (G × V) := by
    simp_rw [a, uniformMean, hi]
    rw [← sum_filter]
    simp
  refine ⟨G × V, inferInstance, inferInstance, inferInstance, S, ?_, ?_, ?_⟩
  · rw [hm]; simp [sample]
  · intro x
    rw [hm, hm, sample_symm hv]
  · rw [ha] at hb
    exact (congrArg density (funext hi)).symm.trans_lt hb

/-- There is a finite abelian group and a symmetric subset excluding zero
whose simple Cayley graph violates the Sidorenko bound. The sum counts all
maps from the incidence graph, allowing repeated vertex labels. -/
theorem exists_abelian_cayley_counterexample :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (S : Finset G),
      0 ∉ S ∧ (∀ x, -x ∈ S ↔ x ∈ S) ∧
      (∑ x : Fin 13 → G, ∑ y : Fin 22 → G, ∏ j : Fin 22, ∏ i ∈ faces j,
        if x i - y j ∈ S then (1:ℝ) else 0) <
          (Fintype.card G : ℝ)^35 * ((S.card : ℝ) / Fintype.card G)^66 := by
  classical
  obtain ⟨A, hA, fA, w, hw, hs, hm, ht⟩ := exists_abelian_counterexample
  let L : ℝ := 1 + ∑ x, w x
  have hL : 0 < L := by unfold L; rw [hm]; positivity
  let f (x : A) := L⁻¹ * w x
  have h0 (x : A) : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr hL.le) (hw x)
  have h1 (x : A) : f x ≤ 1 := by
    rw [show f x = L⁻¹ * w x from rfl, inv_mul_le_iff₀ hL, mul_one]
    exact (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hgap : density f < (uniformMean f)^66 := by
    have hu : uniformMean w = 1 := (div_eq_one_iff_eq (by positivity)).mpr hm
    have hd : density w < 1 := by
      rw [density_eq, div_lt_iff₀ (by positivity), one_mul]
      exact ht
    have he : density f = (L⁻¹)^66 * density w := by
      unfold density f
      simp only [prod_mul_distrib, prod_const, card_univ,
        show Fintype.card ActCorner = 66 by decide, uniformMean_mul]
    rw [he, show uniformMean f = L⁻¹ * uniformMean w from uniformMean_mul _ _, hu, mul_one]
    exact mul_lt_of_lt_one_right (by positivity) hd
  obtain ⟨H, hH, fH, dH, S, hz, hsym, h⟩ := rounding f h0 h1 (fun x => by simp [f,hs]) hgap
  refine ⟨H,hH,fH,dH,S,hz,hsym,?_⟩
  rw [density_eq, div_lt_iff₀ (by positivity), mul_comm] at h
  exact h

end AbelianSidorenko
