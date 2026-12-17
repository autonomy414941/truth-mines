import TruthMines.CubicSurfaces.Slope

/-! # Uniform auxiliary plane-curve bounds and residue extraction for degree-`d` surfaces -/

open CubicSurfaces Finset MvPolynomial Filter
open scoped Classical
noncomputable section
namespace TruthMines.NonUniruledSurfaces

lemma euler_form {d : ℕ} {F : Form} (h : F.IsHomogeneous d) (x : Point) (hx : eval x F = 0) :
    ∑ i, x i * part F i x = 0 := by
  simpa [part, hx] using congrArg (eval x) h.sum_X_mul_pderiv

lemma euler_value_deg {L : Type} [Field L] {d : ℕ} {F : Form} (h : F.IsHomogeneous d)
    (u : Vec L) (hu : value F u = 0) :
    ∑ j, u j * value (pderiv j F) u = 0 := by
  simpa only [map_sum, map_mul, map_X, eval_X, value, show eval u
    (MvPolynomial.map (Int.castRingHom L) F) = 0 from hu, map_nsmul, smul_zero] using
    congrArg (fun p => value p u) h.sum_X_mul_pderiv

lemma line_card_deg {R : Type} [Field R] {d : ℕ} {F : Form} (h : F.IsHomogeneous d)
    {u v : Vec R} (hne : restrictLine u v F ≠ 0) {s : Finset R}
    (hs : ∀ t ∈ s, value F (along u v t) = 0) : #s ≤ d := by
  refine le_trans ?_ ((line_degree F u v).trans h.totalDegree_le)
  refine Polynomial.card_le_degree_of_subset_roots fun t ht =>
    (Polynomial.mem_roots hne).mpr ?_
  rw [Polynomial.IsRoot, line_value]
  exact hs t ht

lemma nonzero_line_deg {d : ℕ} {F : Form} {x : Point} (h : F.IsHomogeneous d)
    (hw : x 3 ≠ 0) (ho : OffLines F x) {v : Vec ℚ} (hv : v 3 = 0) (hn : v ≠ 0) :
    restrictLine (frame x ℚ) v F ≠ 0 := by
  intro he
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨c, hc⟩ := ho v fun t => by
    have hut : value F (along (frame x ℚ) v (t / x 3)) = 0 := by
      rw [← line_value, he, Polynomial.eval_zero]
    rw [show (fun i => (x i : ℚ) + t * v i) =
      fun i => (x 3 : ℚ) * along (frame x ℚ) v (t / x 3) i by
        ext i; simp only [along, frame]; field_simp]
    unfold value at hut ⊢
    rw [scale_eval (h.map _), hut, mul_zero]
  have hc' := (mul_eq_zero.mp ((hc 3).symm.trans hv)).resolve_right hx
  exact hn (funext fun i => by rw [hc, hc', zero_mul]; rfl)

lemma frame_zero_deg {d : ℕ} {F : Form} {x : Point} (h : F.IsHomogeneous d)
    (R : Type) [Field R] (he : eval x F = 0) :
    value F (frame x R) = 0 := by
  rw [value, cast_scale h, he, Int.cast_zero, mul_zero]

lemma collinear_card_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} (h : F.IsHomogeneous d)
    {s : Finset Point} (hs : ∀ x ∈ s, x 3 ≠ 0 ∧ eval x F = 0 ∧ OffLines F x)
    (hin : Set.InjOn (fun x => frame x ℚ) s)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, minor x y z i j = 0) : #s ≤ d := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let v : Vec ℚ := frame y ℚ - frame x ℚ
  have hn : v ≠ 0 := sub_ne_zero.mpr (fun e => hxy (hin hx hy e.symm))
  have hl (z) (hz : z ∈ s) : frame z ℚ 3 = 1 :=
    frame_last z ℚ (by exact_mod_cast (hs z hz).1)
  have hv : v 3 = 0 := by simp [v, hl x hx, hl y hy]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  let t (z : Point) := (frame z ℚ j - frame x ℚ j) / v j
  have ht (z) (hz : z ∈ s) : frame z ℚ = along (frame x ℚ) v (t z) := by
    ext i
    unfold t
    rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj]
    change _ = _ * (frame y ℚ i - frame x ℚ i)
    rw [mul_comm (frame z ℚ j - _)]
    exact (parallel (hs x hx).1 (hs y hy).1 (hs z hz).1 (he x hx y hy z hz i j)).symm
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    exact hin ha hb (by dsimp only; rw [ht a ha, ht b hb, hab])
  rw [← card_image_of_injOn hit]
  apply line_card_deg h (nonzero_line_deg h (hs x hx).1 (hs x hx).2.2 hv hn)
  rintro _ hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  rw [← ht z hz]
  exact frame_zero_deg h ℚ (hs z hz).2.1

lemma vertical_card_deg {R : Type} [Field R] {d : ℕ} {F : Form} (h : F.IsHomogeneous d)
    {s : Finset (Vec R)}
    (hs : ∀ u ∈ s, u 3 = 1 ∧ value F u = 0 ∧ value (pderiv 2 F) u ≠ 0)
    {b : Fin 2 → R} (hb : ∀ u ∈ s, forget u = b) : #s ≤ d := by
  obtain rfl | ⟨u, hu⟩ := s.eq_empty_or_nonempty
  · simp
  let t (v : Vec R) := v 2 - u 2
  have ht (v) (hv : v ∈ s) : along u (vertical R) (t v) = v := by
    have hg := (hb u hu).trans (hb v hv).symm
    have h0 : u 0 = v 0 := congrFun hg 0
    have h1 : u 1 = v 1 := congrFun hg 1
    ext i
    fin_cases i <;> simp [vertical, along, t, h0, h1, (hs u hu).1, (hs v hv).1]
  have hi : Set.InjOn t s := fun a ha b hb he =>
    (ht a ha).symm.trans ((congrArg (along u (vertical R)) he).trans (ht b hb))
  rw [← card_image_of_injOn hi]
  apply line_card_deg h (vertical_nonzero (hs u hu).2.2)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  rw [ht v hv]
  exact (hs v hv).2.1

theorem projection_card_deg {R : Type} [Field R] [DecidableEq R] {d : ℕ} {F : Form}
    (h : F.IsHomogeneous d) {s : Finset Point}
    (hs : ∀ x ∈ s, (x 3 : R) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : R) ≠ 0) :
    #(s.image fun x => frame x R) ≤ d * #(s.image fun x => planeImage x R) := by
  apply card_le_mul_card_image_of_maps_to (f := forget)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨x, hx, rfl⟩
  intro b _
  refine vertical_card_deg h ?_ (b := b) fun u hu => (mem_filter.mp hu).2
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨hw, hf, hd⟩ := hs x hx
  refine ⟨frame_last x R hw, frame_zero_deg h R hf, ?_⟩
  rw [part, eval_scale h.pderiv x R hw] at hd
  exact right_ne_zero_of_mul hd

private lemma tangent_rank {R : Type} [Field R] (f h v u : Vec R)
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

lemma wedge_mod_deg {q : ℕ} [Fact q.Prime] {x y z v u : Point} {F H : Form} {d n : ℕ}
    (h : F.IsHomogeneous d) (g : H.IsHomogeneous n)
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
  refine tangent_rank (fun i => (part F i x : ZMod q)) (fun i => (part H i x : ZMod q))
    (fun i => (v i : ZMod q)) (fun i => (u i : ZMod q)) hf
    (by simp [part, hh]) hi (by simp [v3]) (by simp [u3]) ?_ ?_ ?_ ?_ i j
  · simpa [jet] using jet_mod h hx.1 hy.1 hw hv
  · simpa [jet] using jet_mod h hx.1 hz.1 hw' hu
  · simpa [jet] using jet_mod g hx.2 hy.2 hw hv
  · simpa [jet] using jet_mod g hx.2 hz.2 hw' hu

lemma class_card_deg {d : ℕ} (hd : 1 ≤ d) {F H : Form} {q B : ℕ} [Fact q.Prime] {i : Fin 2}
    (h : F.IsHomogeneous d) {n : ℕ} (g : H.IsHomogeneous n)
    (hz : pderiv 2 H = 0) (hq : 2 * B < q) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x H = 0 ∧ ¬ (q : ℤ) ∣ test F H i x)
    (hi : Set.InjOn proj s) {a : Vec (ZMod q)}
    (ha : ∀ x ∈ s, frame x (ZMod q) = a) : #s ≤ d := by
  apply collinear_card_deg hd h (fun x hx =>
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
    (wedge_mod_deg h g ⟨cx.zero, ex⟩ ⟨cy.zero, ey⟩ ⟨cz.zero, ez⟩ wy wz fx hz hg hv hu j k)

lemma single_prime_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {q B : ℕ} [Fact q.Prime] {i : Fin 2}
    (h : F.IsHomogeneous d) (hq : 2 * B < q) {p : Curve}
    {v : Power → ℤ} {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F B x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      ¬ (q : ℤ) ∣ test F (cone p.totalDegree p.support v) i x)
    (hi : Set.InjOn proj s) :
    #s ≤ d ^ 2 * p.totalDegree * q := by
  have hn := plane_mod (p := p) (q := q) (i := i) (v := v) (s := s)
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1, (hs x hx).2.1, (mod_parts (hs x hx).2.2).2.2⟩)
  have ht := projection_card_deg (s := s) (R := ZMod q) h
    (fun x hx => ⟨(mod_parts (hs x hx).2.2).1, (hs x hx).1.zero, (mod_parts (hs x hx).2.2).2.1⟩)
  rw [show d ^ 2 * p.totalDegree * q = d * (d * (p.totalDegree * q)) by ring]
  refine le_trans ?_ (Nat.mul_le_mul_left d (ht.trans (Nat.mul_le_mul_left d hn)))
  apply card_le_mul_card_image
  intro b _
  exact class_card_deg (i := i) (a := b) hd h (cone_homogeneous (fun _ hm => support_deg hm))
    (cone_independent _ _ v) hq (fun x hx => hs x (mem_filter.mp hx).1)
    (hi.mono (filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2)

lemma regular_card_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {X K c : ℕ} {p : Curve}
    {v : Power → ℤ} {s : Finset Point}
    (h : F.IsHomogeneous d) (hdc : p.totalDegree ≤ c)
    (hX : 2 ≤ X) (hx : (c + 1) ^ 2 ≤ X) (hk : testCost F K c + 1 ≤ X)
    (hh : 4 * X ^ (K + 1) ≤ (X ^ (K + 2)).primeCounting)
    (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X ^ liftCost K c) (i : Fin 2)
    (hs : ∀ x ∈ s, Chart F (X ^ K) x ∧ eval x (cone p.totalDegree p.support v) = 0 ∧
      part (cone p.totalDegree p.support v) (ax i) x ≠ 0)
    (hi : Set.InjOn proj s) :
    #s ≤ (testCost F K c + 1) * (d ^ 2 * c * X ^ (K + 2)) := by
  let H := cone p.totalDegree p.support v
  obtain ⟨t, ht, hq, hc⟩ := cover hX hk hh
  let f (q : ℕ) := s.filter fun x => ¬ (q : ℤ) ∣ test F H i x
  have he : s ⊆ t.biUnion f := by
    intro x hx'
    obtain ⟨g, _, hz⟩ := hs x hx'
    have hb : (test F H i x).natAbs ≤ X ^ testCost F K c := by
      rw [test, Int.natAbs_mul, Int.natAbs_mul, testCost, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (g.small _) (eval_bound hX g.small _))
        (cone_bound hX g.small hdc ((support_size hdc).trans hx) hv i)
    obtain ⟨q, hq', he⟩ := hc _ (mul_ne_zero (mul_ne_zero g.last g.regular) hz) hb
    exact mem_biUnion.mpr ⟨q, hq', mem_filter.mpr ⟨hx', he⟩⟩
  rw [← ht]
  refine (card_le_card he).trans (card_biUnion_le_card_mul t f _ fun q hm => ?_)
  obtain ⟨hp, hl, hr⟩ := hq q hm
  let : Fact q.Prime := ⟨hp⟩
  refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left (d ^ 2) hdc) hr)
  apply single_prime_deg (i := i) (v := v) (p := p) hd h hl _ (hi.mono (filter_subset _ _))
  intro x hm
  obtain ⟨hx', he⟩ := mem_filter.mp hm
  exact ⟨(hs x hx').1, (hs x hx').2.1, he⟩

theorem curve_bound_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} (h : F.IsHomogeneous d) (K c : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
      Set.InjOn proj s → ∀ p : Curve, Prime p → p.totalDegree ≤ c →
        #(locus proj s p) ≤ X ^ (K + 3) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((c + 1) ^ 2),
    eventually_ge_atTop (testCost F K c + 1), prime_supply (K + 1),
    eventually_ge_atTop ((2 * c + 1) ^ 2 + (testCost F K c + 1) * (d ^ 2 * c))]
      with X hX hx hk hh hb s hs hi p hp hdc
  let r := locus proj s p
  have sub : r ⊆ s := locus_sub _ _ _
  have hr (x) (hx : x ∈ r) := hs x (sub hx)
  obtain he | ⟨a, ha⟩ := r.eq_empty_or_nonempty
  · change #r ≤ _
    simp [he]
  have hr' (x) (hx : x ∈ r) : eval (proj x) p = 0 := (mem_filter.mp hx).2
  obtain ⟨v, hv, hv', hz⟩ := lift_relation (K := K) hp.ne_zero hX hx hdc (s := r)
    (fun x hx => ⟨(hr x hx).small, (hr x hx).last, hr' x hx⟩)
  obtain ⟨i, hg⟩ := derivative_exists (cone_nonzero _ _ _ hv)
    (shadow_value (p := p) (hr a ha).last (hz a ha))
  let P (x : Point) := part (cone p.totalDegree p.support v) (ax i) x = 0
  have hb₁ : #(r.filter P) ≤ (2 * c + 1) ^ 2 := by
    refine exceptional_card hp hdc hg ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx, he⟩ := mem_filter.mp h'
    exact ⟨(hr x hx).last, hr' x hx, he⟩
  have hb₂ : #(r.filter fun x => ¬ P x) ≤ (testCost F K c + 1) * (d ^ 2 * c * X ^ (K + 2)) := by
    refine regular_card_deg hd h hdc hX hx hk hh hv' i ?_ (hi.mono ((filter_subset _ _).trans sub))
    intro x h'
    obtain ⟨hx, he⟩ := mem_filter.mp h'
    exact ⟨hr x hx, hz x hx, he⟩
  change #r ≤ _
  rw [← card_filter_add_card_filter_not P]
  refine (Nat.add_le_add hb₁ hb₂).trans ?_
  have hpos : 0 < X := by omega
  rw [pow_succ' X (K + 2), ← mul_assoc (testCost F K c + 1)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  rw [add_mul ((2 * c + 1) ^ 2)]
  refine Nat.add_le_add ?_ le_rfl
  exact Nat.le_mul_of_pos_right _ (by positivity)

lemma choose_lifts_deg {d : ℕ} {F : Form} {X K : ℕ} (h : F.IsHomogeneous d) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F (X ^ K) x)
    (hi : Set.InjOn (fun x => frame x ℚ) s) :
    ∃ r : Finset Point, r ⊆ s ∧ Set.InjOn proj r ∧ #s ≤ d * #r := by
  obtain ⟨r, hr, hp, he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := proj)
    (s : Set Point) (s.image proj) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨r, hr, hp, ?_⟩
  have hh (x) (hx : x ∈ s) :
      (x 3 : ℚ) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : ℚ) ≠ 0 :=
    ⟨by exact_mod_cast (hs x hx).last, (hs x hx).zero, by exact_mod_cast (hs x hx).regular⟩
  have hd := projection_card_deg h hh
  simp only [planeImage_rat] at hd
  rw [← card_image_of_injOn hp, he, ← card_image_of_injOn hi]
  exact hd

theorem extract_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {K l n : ℕ}
    (h : F.IsHomogeneous d) (hl : budget n ≤ l)
    (hk : budget n + (K + 3) ≤ stock l n) (c : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
      Set.InjOn (fun x => frame x ℚ) s → d * X ^ stock l n ≤ #s →
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ x ∈ v, Chart F (X ^ K) x) ∧
        0 < #v ∧ Sparse proj c v X ∧ #t = n ∧ Close X l (label F X K) v t := by
  filter_upwards [curve_bound_deg hd h K c, prime_supply l, eventually_ge_atTop 3,
    eventually_ge_atTop (64 * (labelCost K F + 1)), eventually_ge_atTop (2 * (2 * c + 1) ^ 2),
    eventually_ge_atTop n] with X hc hpr hX hC hdc hn s hs hi hh
  obtain ⟨r, hr, hπ, hr'⟩ := choose_lifts_deg h hs hi
  have hsize := Nat.le_of_mul_le_mul_left (hh.trans hr') (by omega)
  have gs (x) (hx : x ∈ r) := hs x (hr hx)
  have sp : Sparse proj c r (X ^ budget n) := by
    intro p hp hg
    refine le_trans (Nat.mul_le_mul_left _ (hc r gs hπ p hp hg)) ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) hk).trans hsize
  have hn' : #((∅ : Finset ℕ)) + n ≤ X ^ l := by
    simp only [card_empty, zero_add]
    exact hn.trans (Nat.le_self_pow (by have := budget_pos n; omega) X)
  obtain ⟨v, t, hv, hn_pos, hs', ht, _, ht'⟩ :=
    iterate_sieve (label_good hX gs hπ) hπ hl hC hdc hsize sp hpr ∅ hn'
  exact ⟨v, t, fun x hx => gs x (hv hx), hn_pos, hs', ht, ht'⟩

end TruthMines.NonUniruledSurfaces
