module

public import TruthMines.Results.KalaiGraphPrisms.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Threshold rounding for the bases

Rounding coordinates and their complements together gives the half-integral
description for any graph. One copy of each coordinate suffices in the
bipartite case. We also check finiteness of the face set used in the count.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} {G : SimpleGraph V}

theorem fractionalStable_convex (G : SimpleGraph V) : Convex ℝ (fractionalStable G) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1),
      by linarith [mul_le_mul_of_nonneg_left (hx.1 i).2 ha,
        mul_le_mul_of_nonneg_left (hy.1 i).2 hb]⟩
  · intro i j hij
    change a * x i + b * y i + (a * x j + b * y j) ≤ 1
    linarith [mul_le_mul_of_nonneg_left (hx.2 hij) ha,
      mul_le_mul_of_nonneg_left (hy.2 hij) hb]

/-- A point of a unit cube is a convex combination of zero-one vectors
respecting all its weak comparisons. Peel off the smallest positive level. -/
private theorem threshold {ι : Type*} [Fintype ι] {Q : Set (ι → ℝ)}
    (hQ : Convex ℝ Q) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (h : ∀ z : ι → ℝ, (∀ i, z i = 0 ∨ z i = 1) →
      (∀ i j, r i ≤ r j → z i ≤ z j) → z ∈ Q) : r ∈ Q := by
  classical
  let mid (u : ι → ℝ) := Finset.univ.filter fun i => 0 < u i ∧ u i < 1
  have mem (u : ι → ℝ) (i : ι) : i ∈ mid u ↔ 0 < u i ∧ u i < 1 := by simp [mid]
  generalize he : (mid r).card = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases hn : (mid r).Nonempty
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ r hn
      obtain ⟨hk0, hk1⟩ := (mem r k).mp hk
      have ht : 0 < 1 - r k := by linarith
      let z (i : ι) : ℝ := if r i = 0 then 0 else 1
      let u (i : ι) := (r i - r k * z i) / (1 - r k)
      have hz (i : ι) : z i = 0 ∨ z i = 1 := by unfold z; split <;> simp
      have hzmono (i j : ι) (hij : r i ≤ r j) : z i ≤ z j := by
        unfold z
        split
        · split <;> norm_num
        · rename_i hi
          have hj : r j ≠ 0 := by intro hj; apply hi; linarith [(hr i).1]
          simp [hj]
      have hzero (i : ι) (hi : r i = 0) : u i = 0 := by simp [u, z, hi]
      have hone (i : ι) (hi : r i = 1) : u i = 1 := by
        simp [u, z, hi, div_self ht.ne']
      have hu (i : ι) : 0 ≤ u i ∧ u i ≤ 1 := by
        by_cases hi : r i = 0
        · simp [hzero i hi]
        have hki : r k ≤ r i := by
          rcases (hr i).2.eq_or_lt with heq | hlt
          · exact hk1.le.trans heq.ge
          exact hmin i ((mem r i).mpr ⟨lt_of_le_of_ne (hr i).1 (Ne.symm hi), hlt⟩)
        simp only [u, z, ite_eq_right hi, mul_one]
        exact ⟨div_nonneg (sub_nonneg.mpr hki) ht.le, (div_le_iff₀ ht).mpr (by linarith [(hr i).2])⟩
      have hmono (i j : ι) (hij : r i ≤ r j) : u i ≤ u j := by
        by_cases hi : r i = 0
        · rw [hzero i hi]
          exact (hu j).1
        have hj : r j ≠ 0 := by intro hj; apply hi; linarith [(hr i).1]
        simp only [u, z, ite_eq_right hi, ite_eq_right hj]
        exact div_le_div_of_nonneg_right (sub_le_sub hij le_rfl) ht.le
      have hs : mid u ⊂ mid r := by
        refine ⟨fun i hi => (mem r i).mpr ?_, fun hsub => ?_⟩
        · obtain ⟨h0, h1⟩ := (mem u i).mp hi
          exact ⟨(hr i).1.lt_of_ne (fun heq => h0.ne' (hzero i heq.symm)),
            (hr i).2.lt_of_ne (fun heq => h1.ne (hone i heq))⟩
        · have hz' : u k = 0 := by simp [u, z, hk0.ne']
          exact ((mem u k).mp (hsub hk)).1.ne' hz'
      have hqu : u ∈ Q :=
        ih _ (he ▸ Finset.card_lt_card hs) u hu
          (fun v hv hvm => h v hv fun i j hij => hvm i j (hmono i j hij)) rfl
      have heq : r k • z + (1 - r k) • u = r := by
        funext i
        change r k * z i + (1 - r k) * u i = r i
        unfold u
        rw [mul_div_cancel₀ _ ht.ne']
        ring
      exact heq ▸ hQ (h z hz hzmono) hqu hk0.le ht.le (by ring)
    · apply h r _ (fun _ _ hij => hij)
      intro i
      rcases (hr i).1.eq_or_lt with hi | hi
      · exact Or.inl hi.symm
      rcases (hr i).2.eq_or_lt with hi' | hi'
      · exact Or.inr hi'
      exact (hn ⟨i, (mem r i).mpr ⟨hi, hi'⟩⟩).elim

private theorem threshold_map {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (V → ℝ)) (hf : ∀ (u v : ι → ℝ) (a b : ℝ), a + b = 1 →
      f (a • u + b • v) = a • f u + b • f v)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {Q : Set (V → ℝ)}
    (h : ∀ z : ι → ℝ, (∀ i, z i = 0 ∨ z i = 1) →
      (∀ i j, r i ≤ r j → z i ≤ z j) → f z ∈ Q) : f r ∈ convexHull ℝ Q := by
  apply threshold (Q := f ⁻¹' convexHull ℝ Q) _ r hr
  · exact fun z hz hmono => subset_convexHull ℝ Q (h z hz hmono)
  intro x hx y hy a b ha hb hab
  rw [Set.mem_preimage, hf x y a b hab]
  exact convex_convexHull ℝ Q hx hy ha hb hab

variable [Fintype V]

/-- After reflecting one color class, the edge bounds are order comparisons.
Thresholding therefore gives stable sets. -/
theorem stableSetPolytope_eq_fractionalStable (hG : G.IsBipartite) :
    stableSetPolytope G = fractionalStable G := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (fractionalStable_convex G)
    intro x hx
    constructor
    · intro i
      rcases hx.1 i with h | h <;> simp [h]
    · intro i j hij
      rcases hx.2 hij with h | h
      · rcases hx.1 j with h' | h' <;> norm_num [h, h']
      · rcases hx.1 i with h' | h' <;> norm_num [h, h']
  intro x hx
  obtain ⟨c⟩ := hG
  let f (z : V → ℝ) (i : V) := if c i = 0 then z i else 1 - z i
  have hf (u v : V → ℝ) (a b : ℝ) (hab : a + b = 1) :
      f (a • u + b • v) = a • f u + b • f v := by
    funext i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split <;> linarith
  have hr (i : V) : 0 ≤ f x i ∧ f x i ≤ 1 := by
    unfold f
    split <;> constructor <;> linarith [(hx.1 i).1, (hx.1 i).2]
  have hfx : f (f x) = x := by
    funext i
    simp only [f]
    split <;> ring
  unfold stableSetPolytope
  rw [← hfx]
  apply threshold_map f hf (f x) hr
  intro z hz hmono
  constructor
  · intro i
    rcases hz i with h | h <;> unfold f <;> split <;> simp [h]
  · have step (i j : V) (hij : G.Adj i j) (hi : c i = 0) :
        f z i = 0 ∨ f z j = 0 := by
      have hj : c j ≠ 0 := fun h => c.valid hij (hi.trans h.symm)
      have hle : f x i ≤ f x j := by
        simp only [f, hi, hj, ↓reduceIte]
        linarith [hx.2 hij]
      have h := hmono i j hle
      rcases hz i with h0 | h1
      · exact Or.inl (by simp [f, hi, h0])
      right
      have hj1 : z j = 1 := le_antisymm (by rcases hz j with h' | h' <;> linarith)
        (h1.symm.le.trans h)
      simp [f, hj, hj1]
    intro i j hij
    by_cases hi : c i = 0
    · exact step i j hij hi
    have hij' := c.valid hij
    exact (step j i hij.symm (by omega)).symm

/-- Average the two copies of a vertex in the bipartite double cover. -/
private theorem half_integral (G : SimpleGraph V) :
    fractionalStable G ⊆ convexHull ℝ
      {x ∈ fractionalStable G | ∀ i, x i ∈ ({0, 1/2, 1} : Set ℝ)} := by
  intro x hx
  let r (i : V × Bool) := if i.2 then 1 - x i.1 else x i.1
  let f (z : V × Bool → ℝ) (i : V) := (z (i,false) + 1 - z (i,true)) / 2
  have hf (u v : V × Bool → ℝ) (a b : ℝ) (hab : a + b = 1) :
      f (a • u + b • v) = a • f u + b • f v := by
    funext i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hr (i : V × Bool) : 0 ≤ r i ∧ r i ≤ 1 := by
    unfold r
    split <;> constructor <;> linarith [(hx.1 i.1).1, (hx.1 i.1).2]
  have hfx : f r = x := by
    funext i
    simp [f, r]
    ring
  rw [← hfx]
  apply threshold_map f hf r hr
  intro z hz hmono
  have hhalf (i : V) : f z i ∈ ({0, 1/2, 1} : Set ℝ) := by
    rcases hz (i,false) with hi | hi <;> rcases hz (i,true) with hj | hj <;>
      norm_num [f, hi, hj]
  refine ⟨⟨?_, ?_⟩, hhalf⟩
  · intro i
    have h := hhalf i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h <;> norm_num [h]
  intro i j hij
  have h₁ := hmono (i,false) (j,true) (by simp [r]; linarith [hx.2 hij])
  have h₂ := hmono (j,false) (i,true) (by simp [r]; linarith [hx.2 hij])
  unfold f
  linarith

omit [Fintype V] in
private theorem prism_mono {A B : Set (V → ℝ)} (h : A ⊆ convexHull ℝ B) :
    twistedPrism A ⊆ twistedPrism B := by
  let P := twistedPrism B
  have hc : Convex ℝ P := convex_convexHull ℝ _
  let Q : Set (V → ℝ) := {x | ((1,x) : ℝ × (V → ℝ)) ∈ P ∧ (-1,-x) ∈ P}
  have hQ : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    constructor
    · have hxy := hc hx.1 hy.1 ha hb hab
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] using hxy
    · have hxy := hc hx.2 hy.2 ha hb hab
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_neg, mul_one,
        smul_neg, ← neg_add, hab] using hxy
  have hB : B ⊆ Q := by
    intro x hx
    constructor
    · exact subset_convexHull ℝ (layers B) (Or.inl ⟨rfl, hx⟩)
    · exact subset_convexHull ℝ (layers B) (Or.inr ⟨rfl, by simpa using hx⟩)
  have hA := h.trans (convexHull_min hB hQ)
  refine convexHull_min ?_ hc
  rintro ⟨t, x⟩ (⟨ht, hx⟩ | ⟨ht, hx⟩)
  · change t = 1 at ht
    subst t
    exact (hA hx).1
  · change t = -1 at ht
    subst t
    simpa using (hA hx).2

omit [Fintype V] in
private theorem face_eq_hull {D F : Set (ℝ × (V → ℝ))}
    (hF : IsExposed ℝ (convexHull ℝ D) F) : F = convexHull ℝ (F ∩ D) := by
  have hc := convex_convexHull ℝ D
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_left (hF.convex hc))
  let Q := {x ∈ convexHull ℝ D | x ∈ F → x ∈ convexHull ℝ (F ∩ D)}
  have hD : D ⊆ Q := fun x hx =>
    ⟨subset_convexHull ℝ D hx, fun hf => subset_convexHull ℝ _ ⟨hf, hx⟩⟩
  have hQ : Convex ℝ Q := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    refine ⟨hc hx hy ha hb hab, fun hz => ?_⟩
    rcases ha.eq_or_lt with h | ha
    · subst a
      simp only [zero_add] at hab
      subst b
      simpa using hy' (by simpa using hz)
    rcases hb.eq_or_lt with h | hb
    · subst b
      simp only [add_zero] at hab
      subst a
      simpa using hx' (by simpa using hz)
    have hxF := hF.isExtreme.left_mem_of_mem_openSegment hx hy hz
      ⟨a, b, ha, hb, hab, rfl⟩
    have hyF := hF.isExtreme.left_mem_of_mem_openSegment hy hx hz
      ⟨b, a, hb, ha, by rwa [add_comm], add_comm _ _⟩
    exact convex_convexHull ℝ _ (hx' hxF) (hy' hyF) ha.le hb.le hab
  exact fun _ hx => (convexHull_min hD hQ (hF.subset hx)).2 hx

/-- Finiteness is needed because the conclusion uses natural-valued cardinality. -/
theorem faces_finite (G : SimpleGraph V) :
    (faces (twistedPrism (fractionalStable G))).Finite := by
  let H := {x ∈ fractionalStable G | ∀ i, x i ∈ ({0, 1/2, 1} : Set ℝ)}
  have hf : H.Finite :=
    (Set.Finite.pi' (ι := V) (fun _ => show ({0, 1/2, 1} : Set ℝ).Finite by simp)).subset
      (fun _ hx => hx.2)
  have hL : (layers H).Finite := by
    refine ((hf.image (fun x => ((1 : ℝ), x))).union
      (hf.image (fun x => ((-1 : ℝ), -x)))).subset ?_
    rintro ⟨t,x⟩ (⟨ht,hx⟩ | ⟨ht,hx⟩)
    · exact Or.inl ⟨x, hx, Prod.ext ht.symm rfl⟩
    · exact Or.inr ⟨-x, hx, Prod.ext ht.symm (neg_neg x)⟩
  have he : twistedPrism (fractionalStable G) = twistedPrism H :=
    Set.Subset.antisymm (prism_mono (half_integral G))
      (prism_mono fun _ hx => subset_convexHull ℝ _ hx.1)
  rw [he]
  refine Set.Finite.of_injOn (f := fun F => F ∩ layers H)
    (fun _ _ => Set.inter_subset_right) ?_ hL.finite_subsets
  intro F hF F' hF' h
  exact (face_eq_hull hF.2).trans ((congrArg (convexHull ℝ) h).trans (face_eq_hull hF'.2).symm)

end TruthMines.Results.KalaiGraphPrisms
