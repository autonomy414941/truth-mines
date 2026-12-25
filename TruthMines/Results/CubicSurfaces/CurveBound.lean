module

public import TruthMines.Results.CubicSurfaces.OffLines
public import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian

@[expose] public section

/-! # Uniform auxiliary curve bounds and generic class extraction on cubic surfaces -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

structure Chart (F : Form) (B : ℕ) (x : Point) : Prop where
  small : Small B x
  last : x 3 ≠ 0
  zero : eval x F = 0
  regular : part F 2 x ≠ 0
  off : OffLines F x

private lemma rank {R : Type} [Field R] (f h v u : Vec R)
    (hf : f 2 ≠ 0) (hh : h 2 = 0) (hi : h 0 ≠ 0 ∨ h 1 ≠ 0)
    (hv : v 3 = 0) (hu : u 3 = 0)
    (fv : ∑ i, v i * f i = 0) (fu : ∑ i, u i * f i = 0)
    (gv : ∑ i, v i * h i = 0) (gu : ∑ i, u i * h i = 0) (i j : Fin 4) :
    v i * u j - u i * v j = 0 := by
  simp only [Fin.sum_univ_four, hv, hu, hh, mul_zero, zero_mul, add_zero] at fv fu gv gu
  have a : v 0 * u 1 - u 0 * v 1 = 0 := by
    rcases hi with h0 | h1
    · apply mul_left_cancel₀ h0
      linear_combination u 1 * gv - v 1 * gu
    · apply mul_left_cancel₀ h1
      linear_combination v 0 * gu - u 0 * gv
  have b : v 0 * u 2 - u 0 * v 2 = 0 := by
    apply mul_left_cancel₀ hf
    linear_combination v 0 * fu - u 0 * fv - f 1 * a
  have c : v 1 * u 2 - u 1 * v 2 = 0 := by
    apply mul_left_cancel₀ hf
    linear_combination v 1 * fu - u 1 * fv + f 0 * a
  rw [sub_eq_zero] at a b c ⊢
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, hv, hu, mul_zero, zero_mul] <;> first
    | exact mul_comm _ _
    | exact a
    | exact b
    | exact c
    | exact (mul_comm _ _).trans (a.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (b.symm.trans (mul_comm _ _))
    | exact (mul_comm _ _).trans (c.symm.trans (mul_comm _ _))

private lemma wedge_mod {q : ℕ} [Fact q.Prime] {x y z v u : Point} {F H : Form} {n : ℕ}
    (h : F.IsHomogeneous 3) (g : H.IsHomogeneous n)
    (hx : eval x F = 0 ∧ eval x H = 0) (hy : eval y F = 0 ∧ eval y H = 0)
    (hz : eval z F = 0 ∧ eval z H = 0) (hw : (y 3 : ZMod q) ≠ 0)
    (hw' : (z 3 : ZMod q) ≠ 0) (hf : (part F 2 x : ZMod q) ≠ 0)
    (hh : pderiv 2 H = 0) (hi : (part H 0 x : ZMod q) ≠ 0 ∨ (part H 1 x : ZMod q) ≠ 0)
    (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i)
    (hu : ∀ i, x 3 * z i - z 3 * x i = q * u i)
    (i j : Fin 4) : (q : ℤ) ∣ v i * u j - u i * v j := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have v3 : v 3 = 0 := (mul_eq_zero.mp ((hv 3).symm.trans (sub_eq_zero.mpr
    (mul_comm _ _)))).resolve_left hq
  have u3 : u 3 = 0 := (mul_eq_zero.mp ((hu 3).symm.trans (sub_eq_zero.mpr
    (mul_comm _ _)))).resolve_left hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  refine rank (fun i => (part F i x : ZMod q)) (fun i => (part H i x : ZMod q))
    (fun i => (v i : ZMod q)) (fun i => (u i : ZMod q)) hf
    (by simp [part, hh]) hi (by simp [v3]) (by simp [u3]) ?_ ?_ ?_ ?_ i j
  · simpa [jet] using jet_mod h hx.1 hy.1 hw hv
  · simpa [jet] using jet_mod h hx.1 hz.1 hw' hu
  · simpa [jet] using jet_mod g hx.2 hy.2 hw hv
  · simpa [jet] using jet_mod g hx.2 hz.2 hw' hu

private def test (F H : Form) (i : Fin 2) (x : Point) :=
  x 3 * part F 2 x * part H (ax i) x

private lemma mod_parts {F H : Form} {q : ℕ} {i : Fin 2} {x : Point}
    (hg : ¬ (q : ℤ) ∣ test F H i x) :
    (x 3 : ZMod q) ≠ 0 ∧ (part F 2 x : ZMod q) ≠ 0 ∧ (part H (ax i) x : ZMod q) ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, test, Int.cast_mul, Int.cast_mul] at hg
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hg),
    right_ne_zero_of_mul (left_ne_zero_of_mul hg), right_ne_zero_of_mul hg⟩

private lemma class_card {F H : Form} {q B : ℕ} [Fact q.Prime] {i : Fin 2}
    (h : F.IsHomogeneous 3) {n : ℕ} (g : H.IsHomogeneous n)
    (hz : pderiv 2 H = 0) (hq : 2 * B < q) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x H = 0 ∧ ¬ (q : ℤ) ∣ test F H i x)
    (hi : Set.InjOn proj s) {a : Vec (ZMod q)}
    (ha : ∀ x ∈ s, frame x (ZMod q) = a) : #s ≤ 3 := by
  apply collinear_card h (fun x hx =>
    ⟨(hs x hx).1.last, (hs x hx).1.zero, (hs x hx).1.off⟩)
  · intro x hx y hy e
    change frame x ℚ = frame y ℚ at e
    exact hi hx hy (by unfold proj; rw [e])
  intro x hx y hy z hze
  obtain ⟨cx, ex, dx⟩ := hs x hx
  obtain ⟨cy, ey, dy⟩ := hs y hy
  obtain ⟨cz, ez, dz⟩ := hs z hze
  obtain ⟨wx, fx, gx⟩ := mod_parts dx
  have wy := (mod_parts dy).1
  have wz := (mod_parts dz).1
  obtain ⟨v, hv⟩ := difference wx wy ((ha x hx).trans (ha y hy).symm)
  obtain ⟨u, hu⟩ := difference wx wz ((ha x hx).trans (ha z hze).symm)
  have hg : (part H 0 x : ZMod q) ≠ 0 ∨ (part H 1 x : ZMod q) ≠ 0 := by
    fin_cases i
    · exact Or.inl gx
    · exact Or.inr gx
  exact fun j k => minor_zero hq wx cx.small cy.small cz.small hv hu
    (wedge_mod h g ⟨cx.zero, ex⟩ ⟨cy.zero, ey⟩ ⟨cz.zero, ez⟩ wy wz fx hz hg hv hu j k)

private lemma single_prime {F : Form} {q B : ℕ} [Fact q.Prime] {i : Fin 2}
    (h : F.IsHomogeneous 3) (hq : 2 * B < q) {p : Curve}
    {v : Power → ℤ} {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      ¬ (q : ℤ) ∣ test F (cone p.totalDegree p.support v) i x)
    (hi : Set.InjOn proj s) :
    #s ≤ 9 * p.totalDegree * q := by
  have hn := plane_mod (p := p) (q := q) (i := i) (v := v) (s := s)
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1, (hs x hx).2.1, (mod_parts (hs x hx).2.2).2.2⟩)
  have ht := projection_card (s := s) (R := ZMod q) h
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1, (hs x hx).1.zero, (mod_parts (hs x hx).2.2).2.1⟩)
  rw [show 9 * p.totalDegree * q = 3 * (3 * (p.totalDegree * q)) by ring]
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (ht.trans (Nat.mul_le_mul_left 3 hn)))
  apply card_le_mul_card_image
  intro b _
  exact class_card (i := i) (a := b) h (cone_homogeneous (fun _ hm => support_deg hm))
    (cone_independent _ _ v) hq (fun x hx => hs x (mem_filter.mp hx).1)
    (hi.mono (filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2)

private def testCost (F : Form) (K d : ℕ) :=
  K + cost K (pderiv 2 F) + (1 + liftCost K d + coneCost K d)

private lemma regular_card {F : Form} {X K d : ℕ} {p : Curve} {v : Power → ℤ} {s : Finset Point}
    (h : F.IsHomogeneous 3) (hd : p.totalDegree ≤ d)
    (hX : 2 ≤ X) (hx : (d + 1) ^ 2 ≤ X) (hk : testCost F K d + 1 ≤ X)
    (hh : 4 * X ^ (K + 1) ≤ (X ^ (K + 2)).primeCounting)
    (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X ^ liftCost K d) (i : Fin 2)
    (hs : ∀ x ∈ s, Chart F (X ^ K) x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      part (cone p.totalDegree p.support v) (ax i) x ≠ 0)
    (hi : Set.InjOn proj s) :
    #s ≤ (testCost F K d + 1) * (9 * d * X ^ (K + 2)) := by
  let H := cone p.totalDegree p.support v
  obtain ⟨t, ht, hq, hc⟩ := cover hX hk hh
  let f (q : ℕ) := s.filter fun x => ¬ (q : ℤ) ∣ test F H i x
  have he : s ⊆ t.biUnion f := by
    intro x hx'
    obtain ⟨g, _, hz⟩ := hs x hx'
    have hb : (test F H i x).natAbs ≤ X ^ testCost F K d := by
      rw [test, Int.natAbs_mul, Int.natAbs_mul, testCost, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (g.small _) (eval_bound hX g.small _))
        (cone_bound hX g.small hd
          ((p.card_support_le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 2)).trans hx)
          hv i)
    obtain ⟨q, hq', he⟩ := hc _ (mul_ne_zero (mul_ne_zero g.last g.regular) hz) hb
    exact mem_biUnion.mpr ⟨q, hq', mem_filter.mpr ⟨hx', he⟩⟩
  rw [← ht]
  refine (card_le_card he).trans (card_biUnion_le_card_mul t f _ fun q hm => ?_)
  obtain ⟨hp, hl, hr⟩ := hq q hm
  let : Fact q.Prime := ⟨hp⟩
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hd) hr)
  apply single_prime (i := i) (v := v) (p := p) h hl _ (hi.mono (filter_subset _ _))
  intro x hm
  obtain ⟨hx', he⟩ := mem_filter.mp hm
  exact ⟨(hs x hx').1, (hs x hx').2.1, he⟩

/-- Uniform in *all* coefficients of the auxiliary curve, even if they vary with `X`. -/
theorem curve_bound {F : Form} (h : F.IsHomogeneous 3) (K d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
      Set.InjOn proj s → ∀ p : Curve, Prime p → p.totalDegree ≤ d →
        #(locus proj s p) ≤ X ^ (K + 3) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((d + 1) ^ 2),
    eventually_ge_atTop (testCost F K d + 1), prime_supply (K + 1),
    eventually_ge_atTop ((2 * d + 1) ^ 2 + (testCost F K d + 1) * (9 * d))]
      with X hX hx hk hh hb s hs hi p hp hd
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x) (hx : x ∈ r) := hs x (sub hx)
  obtain he | ⟨a, ha⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _
    simp [he]
  have hr' (x) (hx : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hx).2
  obtain ⟨v, hv, hv', hz⟩ := lift_relation (K := K) hp.ne_zero hX hx hd (s := r)
    (fun x hx => ⟨(hr x hx).small, (hr x hx).last, hr' x hx⟩)
  obtain ⟨i, hg⟩ := derivative_exists (cone_nonzero _ _ _ hv)
    (shadow_value (p := p) (hr a ha).last (hz a ha))
  let P (x : Point) := part (cone p.totalDegree p.support v) (ax i) x = 0
  have hb₁ : #(r.filter P) ≤ (2 * d + 1) ^ 2 := by
    refine exceptional_card hp hd hg ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx, he⟩ := mem_filter.mp h'
    exact ⟨(hr x hx).last, hr' x hx, he⟩
  have hb₂ : #(r.filter fun x => ¬ P x) ≤ (testCost F K d + 1) * (9 * d * X ^ (K + 2)) := by
    refine regular_card h hd hX hx hk hh hv' i ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx, he⟩ := mem_filter.mp h'
    exact ⟨hr x hx, hz x hx, he⟩
  change #r ≤ _
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add hb₁ hb₂).trans ?_
  have hpos : 0 < X := by omega
  rw [pow_succ' X (K + 2), ← mul_assoc (testCost F K d + 1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  rw [add_mul ((2 * d + 1) ^ 2)]
  refine Nat.add_le_add ?_ le_rfl
  exact Nat.le_mul_of_pos_right _ (by positivity)

abbrev label (F : Form) (X K : ℕ) (x : Point) : Label :=
  slopeLabel (part F 2) X K x

private def labelCost (K : ℕ) (F : Form) := max (K + cost K (pderiv 2 F)) (4 * K + 3)

private lemma label_good {F : Form} {X K : ℕ} (hX : 3 ≤ X) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F (X ^ K) x) (hi : Set.InjOn proj s) :
    Good X (labelCost K F) (label F X K) s := by
  have hpos : 0 < X := by omega
  constructor
  · intro x hx
    refine ⟨mul_ne_zero (hs x hx).last (hs x hx).regular, ?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [pow_add, show (label F X K x).guard = x 3 * part F 2 x by
      simp [label, slopeLabel, Label.guard], Int.natAbs_mul]
    exact Nat.mul_le_mul ((hs x hx).small _) (eval_bound (by omega) (hs x hx).small _)
  · intro x hx y hy hn
    rw [slopeLabel_det]
    exact ⟨slope_cross_ne hX (hs x hx).small (hs y hy).small (hs x hx).last (hs y hy).last
        (fun e => hn (hi hx hy e)),
      (slope_cross_natAbs_le (by omega) (hs x hx).small (hs y hy).small).trans
        (Nat.pow_le_pow_right hpos (le_max_right _ _))⟩

private lemma choose_lifts {F : Form} {X K : ℕ} (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F (X ^ K) x)
    (hi : Set.InjOn (fun x => frame x ℚ) s) :
    ∃ r : Finset Point, r ⊆ s ∧ Set.InjOn proj r ∧ #s ≤ 3 * #r := by
  obtain ⟨r, hr, hp, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := proj)
    (s : Set Point) (s.image proj) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨r, hr, hp, ?_⟩
  have hh (x) (hx : x ∈ s) :
      (x 3 : ℚ) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : ℚ) ≠ 0 :=
    ⟨by exact_mod_cast (hs x hx).last, (hs x hx).zero, by exact_mod_cast (hs x hx).regular⟩
  have hd := projection_card h hh
  simp only [planeImage_rat] at hd
  rw [← card_image_of_injOn hp, he, ← card_image_of_injOn hi]
  exact hd

theorem extract {F : Form} {K l n : ℕ} (h : F.IsHomogeneous 3) (hl : budget n ≤ l)
    (hk : budget n + (K + 3) ≤ stock l n) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
      Set.InjOn (fun x => frame x ℚ) s → 3 * X ^ stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ x ∈ v, Chart F (X ^ K) x) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧ Close X l (label F X K) v t := by
  filter_upwards [curve_bound h K d, prime_supply l, eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCost K F + 1)), eventually_ge_atTop (2 * (2 * d + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hd hn s hs hi hh
  obtain ⟨r, hr, hπ, hr'⟩ := choose_lifts h hs hi
  have hsize := Nat.le_of_mul_le_mul_left (hh.trans hr') (by decide)
  have gs (x) (hx : x ∈ r) := hs x (hr hx)
  have sp : Sparse proj d r (X ^ budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc r gs hπ p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hn_pos, hs_sp, ht, _, ht'⟩ :=
    iterate_sieve (label_good hX gs hπ) hπ hl hC hd hsize sp hpr ∅ hn'
  exact ⟨v, t, fun x hx => gs x (hv hx), hn_pos, hs_sp, ht, ht'⟩

end TruthMines.Results.CubicSurfaces
