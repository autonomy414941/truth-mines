import TruthMines.NonUniruledSurfaces.CurveBound
import TruthMines.CubicSurfaces.Projective

/-! # Canonical zero-height-loss normalization and single-prime Jacobian balance for `d ≥ 4` -/

open CubicSurfaces Finset Filter MvPolynomial
open scoped Classical
noncomputable section
namespace TruthMines.NonUniruledSurfaces

section Limits

open TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
  Module KaehlerDifferential IntermediateField

def FewDeg (d : ℕ) (F : Form) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
    Set.InjOn (fun x => frame x ℚ) s → #s < d * X ^ stock l n

lemma tuple_exists_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {m K l n : ℕ}
    (h : F.IsHomogeneous d) (hl : budget n ≤ l)
    (hk : budget n + (K + 3) ≤ stock l n) (hn : ¬ FewDeg d F K l n)
    (b : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∃ w : Batch F m K l n, b ≤ w.size ∧ eval w.coord p ≠ 0 := by
  obtain ⟨c, hc_deg⟩ := subs_degree p
  have he := (extract_deg hd h hl hk c).and ((initial K hp).and
    ((eventually_ge_atTop b).and ((eventually_gt_atTop c).and (eventually_ge_atTop 3))))
  obtain ⟨X, hh, hX⟩ := ((not_eventually.mp hn).and_eventually he).exists
  push Not at hh
  obtain ⟨s, hs, hi, hcard⟩ := hh
  obtain ⟨h₁, ⟨a, ha, ha'⟩, hb, hX', hpos⟩ := hX
  obtain ⟨v, t, hv, hv', hsp, ht, hclose⟩ := h₁ s hs hi hcard
  obtain ⟨q, hq, hq', hz⟩ := simultaneous hc_deg ha' hv' hsp hX' univ
  choose u hu hu' using fun i => hz i (mem_univ i)
  let w : Batch F m K l n := ⟨X, u, t, hpos, fun i => hv _ (hu i), ht, by
    intro r hr
    obtain ⟨hr₁, hr₂, hr₃, he'⟩ := hclose r hr
    exact ⟨hr₁, hr₂, hr₃, fun i => ⟨(he' _ (hu i)).1, fun j => (he' _ (hu i)).2 _ (hu j)⟩⟩⟩
  have hw : w.coord = q := by
    funext j
    match j with
    | none => exact (hq.trans ha).symm
    | some (i, k) => exact (hu' i k).symm
  exact ⟨w, hb, hw.symm ▸ hq'⟩

theorem few_of_limits_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {m K l n : ℕ}
    (h : F.IsHomogeneous d) (hl : budget n ≤ l)
    (hk : budget n + (K + 3) ≤ stock l n)
    (lim : ∀ {ι : Type} (u : Ultrafilter ι) (w : ι → Batch F m K l n),
      Tendsto (fun i => (w i).size) u atTop →
      AlgebraicIndependent ℚ (coordinates u w) → False) : FewDeg d F K l n := by
  by_contra hn
  let ρ := {p : MvPolynomial (Slot m) ℚ // p ≠ 0}
  let κ := ℕ × Finset ρ
  let u : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in u, a ≤ i := (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ p ∈ i.2, p.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose w hw hw' using fun i : κ => tuple_exists_deg hd h hl hk hn i.1 (hg i)
  apply lim u w
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [ge (k, ∅)] with i hi
    exact hi.1.trans (hw i)
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  rw [eval_up, up, Ultrafield.mk_eq_zero] at hz
  let r : ρ := ⟨p, hp⟩
  obtain ⟨i, hi, hpi⟩ := ((ge (0, {r})).and hz).exists
  apply hw' i
  rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
  exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi

lemma slice_nonzero_deg {d : ℕ} {F : Form} (h : F.IsHomogeneous d) {x : Point}
    (hx : OffLines F x) (hw : x 3 ≠ 0) (hc : frame x ℚ 2 = 0) : slice (0 : ℚ) F ≠ 0 := by
  let v : Vec ℚ := ![1, 0, 0, 0]
  have hv : v ≠ 0 := fun he => one_ne_zero (show (1 : ℚ) = 0 from congrFun he 0)
  intro he
  apply nonzero_line_deg h hw hx (show v 3 = 0 from rfl) hv
  apply Polynomial.funext
  intro t
  have hw' : frame x ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw)
  rw [line_value, ← slice_plane _ _ (by simp [v, along, hc]) (by simp [v, along, hw']),
    he, map_zero, Polynomial.eval_zero]

lemma extension_ne_deg {d : ℕ} {F : Form} {m K l n : ℕ} {ι : Type}
    (h : F.IsHomogeneous d) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (coordinates u w)) (j : Fin m) : extension u w j ≠ 0 := by
  intro hz
  have he : ∀ᶠ i in u, frame ((w i).pts j) ℚ 2 = 0 := Ultrafield.mk_eq_zero.mp hz
  let f (k : Fin 2) : Slot m := some (j, k)
  let P := slice (0 : ℚ) F
  have hp : aeval (coordinates u w) (rename f P) = 0 := by
    rw [eval_up, up, Ultrafield.mk_eq_zero]
    filter_upwards [he] with i hi'
    have hw := (w i).chart j
    rw [eval_rename, show (w i).coord ∘ f = proj ((w i).pts j) by
      ext k; fin_cases k <;> rfl]
    have hw' : frame ((w i).pts j) ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw.last)
    exact (slice_plane F _ hi' hw').trans (frame_zero_deg h ℚ hw.zero)
  obtain ⟨i, hi'⟩ := he.exists
  have hw := (w i).chart j
  apply slice_nonzero_deg h hw.off hw.last hi'
  have hf : Function.Injective f := by intro a b e; simpa [f] using e
  apply rename_injective f hf
  rw [map_zero]
  exact algebraicIndependent_iff.mp hi _ hp

lemma regular_deg {d : ℕ} {F : Form} {m K l n : ℕ}
    (h : F.IsHomogeneous d) (w : Batch F m K l n) (i : Fin m) :
    grad F w.coord w.last i 2 ≠ 0 := by
  rw [grad, w.lift_eq, value, cast_scale h.pderiv]
  have hw : ((w.pts i) 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) (by
    exact_mod_cast (w.chart i).regular)

lemma model_deg {d : ℕ} {F : Form} {m K l n : ℕ} {ι : Type}
    (h : F.IsHomogeneous d) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (coordinates u w)) :
    Model F (basePoints (coordinates u w) (extension u w))
      (otherPoints (coordinates u w) (extension u w)) := by
  let z := coordinates u w
  let c := extension u w
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have he (j) : value F (lift (basePoints z c) (otherPoints z c) j) = 0 := by
    apply φ.injective
    rw [map_zero, map_form, show φ ∘ lift (basePoints z c) (otherPoints z c) j =
      lift z c j from funext (map_lift _ _ _ φ)]
    rw [show value F (lift z c j) = _ from (up_form u w j F).symm]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [Batch.lift_eq]
      exact frame_zero_deg h ℚ ((w i).chart j).zero)
  have hd (j) : grad F (basePoints z c) (otherPoints z c) j 2 ≠ 0 := by
    intro hz
    have hg := congrArg φ hz
    rw [map_zero, map_grad] at hg
    change value _ (lift z c j) = 0 at hg
    have hh := (up_form u w j (pderiv 2 F)).trans hg
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => regular_deg h (w i) j) hh
  refine ⟨basis_property (AlgebraicIndependent.of_comp E.val hi) (generate z c) he hd,
    he, hd, fun j hz => ?_⟩
  exact extension_ne_deg h hi j ((congrArg φ hz).trans (map_zero φ))

lemma area_eq_deg {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {d : ℕ} {F : Form} {z : Slot m → L} {c : Fin m → L}
    (s : Model F z c) (h : F.IsHomogeneous d) (i : Fin m) (a : Mode m) :
    area (pd s.basis i 0) (pd s.basis i 1) (pair z c i a) =
      localJac F z c i a / grad F z c i 2 := by
  have hn := s.basis.1.ne_zero
  cases a with
  | none =>
    simp [pair, area, logDer, pd_shear, pd_entry, localJac]
    have := s.regular i
    field_simp
  | some k =>
    rw [pair, localJac]
    apply ordinary_det _ _ _ _ _ _ _ _ _ (hn _) (hn _) (s.nz i) (s.regular i)
    · change pd _ i 0 (z (some (i, 0))) = 1
      simp [pd_entry]
    · change pd _ i 1 (z (some (i, 0))) = 0
      simp [pd_entry]
    · change pd _ i 0 (z (some (i, 1))) = 0
      simp [pd_entry]
    · change pd _ i 1 (z (some (i, 1))) = 1
      simp [pd_entry]
    · change pd _ i 0 (c i) = _
      rw [s.implicit]
      simp [pd_entry]
    · change pd _ i 1 (c i) = _
      rw [s.implicit]
      simp [pd_entry]
    · have he := euler_value_deg h _ (s.equation i)
      rw [Fin.sum_univ_four, show lift z c i 3 = 1 from rfl, one_mul] at he
      exact he

theorem determinant_deg {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {d : ℕ} {F : Form} {z : Slot m → L} {c : Fin m → L}
    (s : Model F z c) (h : F.IsHomogeneous d) (a : Mode m) :
    jac F z c a = (kaehlerBasis s.basis).det (fun j => dlog ℚ (functions z c a j)) := by
  symm
  let b := kaehlerBasis s.basis
  let A := b.toMatrix (fun j => dlog ℚ (functions z c a j))
  change A.det = _
  have h₁ (i : Fin m) (j : Fin 2) : A (some (i, j)) none = 0 := by
    rw [show A (some (i, j)) none = _ from jac_entry _ _ _ _, functions, logDer]
    simp [b, deriv_apply]
  have h₂ (i : Fin m) (j : Fin 2) (k : Fin m) (r : Fin 2) (hl : k < i) :
      A (some (i, j)) (some (k, r)) = 0 := by
    unfold A
    rw [jac_entry]
    exact s.off_block a i k hl j r
  rw [det_blocks h₁ h₂, jac]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · unfold A
    rw [jac_entry, functions, logDer]
    simp [b, deriv_apply]
  · unfold blockDet A
    simp only [jac_entry]
    exact area_eq_deg s h i a

theorem estimate_deg {ι L : Type} [Field L] [CharZero L] [Algebra.EssFiniteType ℚ L]
    {m : ℕ} [NeZero m] {d : ℕ} {F : Form} {K l n : ℕ}
    {z : Slot m → L} {c : Fin m → L} {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    {φ : L →+* Limit u} (lnk : Link u w φ z c) (h : F.IsHomogeneous d)
    (s : Model F z c) (ht : Tendsto (scale w) u atTop)
    (hc : ∀ x : L, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * scale w i) :
    ∀ᶠ i in u, Estimate (w i) := by
  let A := {a : Mode m // Valid F z c a}
  have : Nonempty A := ⟨⟨none, trivial⟩⟩
  have hm (a : A) := s.available (shear_ne s.basis) a.property
  have hcost : NegligibleFieldCost u (scale w) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => ht.eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1, fun _ => (Module.finrank_self ℚ).le⟩ ht hcost hc
    (kaehlerBasis s.basis) (fun a : A => functions z c a.val) (fun a => (hm a).1)
    (fun a => jac F z c a.val) (fun a => determinant_deg s h a.val) (fun a => (hm a).2)
    zero_lt_one
  have he := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (lnk.fval a j)
  have he' := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (lnk.jval a)
  filter_upwards [hJ, lnk.valid, he, he'] with i hJ hv he he' sel hs
  specialize hJ (fun v => ⟨sel v, hv _ (hs v)⟩)
  rw [charge_self, zero_add, one_mul] at hJ
  have hh (a) : functions (w i).coord (w i).last a = fun j =>
      (φ (functions z c a j)).rep i := funext (he a)
  simp only [income, he', hh]
  exact hJ

lemma supply_deg {d : ℕ} {F : Form} {ι : Type} {m K l n : ℕ} [NeZero m]
    (h : F.IsHomogeneous d) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop)
    (hi : AlgebraicIndependent ℚ (coordinates u w)) :
    ∀ᶠ i in u, Clean (w i) ∧ Estimate (w i) := by
  let z := coordinates u w
  let c := extension u w
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have : Algebra.EssFiniteType ℚ E := fin_generated z c
  have lnk : Link u w φ (basePoints z c) (otherPoints z c) := ⟨rfl, rfl⟩
  have s := model_deg h hi
  have he := estimate_deg lnk h s (tendsto_scale ht) (cheap ht)
  have hc : ∀ᶠ i in u, ∀ j, (w i).coord j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (hi.ne_zero j)
  have hl : ∀ᶠ i in u, ∀ j, (w i).last j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (extension_ne_deg h hi j)
  have hs : ∀ᶠ i in u, ∀ j, CubicSurfaces.shear (w i).coord j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => CubicSurfaces.shear (w i).coord j) = _
      from lnk.shearval j]
    exact (map_ne_zero_iff φ φ.injective).mpr (shear_ne s.basis j)
  filter_upwards [hc, hl, hs, he] with i a b c' e
  exact ⟨⟨a, b, c'⟩, e⟩

theorem few_of_estimate_deg {d : ℕ} (hd : 1 ≤ d) {F : Form} {m K l n : ℕ} [NeZero m]
    (h : F.IsHomogeneous d) (hl : budget n ≤ l)
    (hk : budget n + (K + 3) ≤ stock l n)
    (e : ∃ X₀, ∀ w : Batch F m K l n, X₀ ≤ w.size → Clean w → Estimate w → False) :
    FewDeg d F K l n := by
  apply few_of_limits_deg (m := m) hd h hl hk
  intro ι u w ht hi
  obtain ⟨X₀, h₀⟩ := e
  obtain ⟨i, hx, hc, he⟩ :=
    ((ht.eventually (eventually_ge_atTop X₀)).and (supply_deg h ht hi)).exists
  exact h₀ (w i) hx hc he

end Limits

section Cost

open Real TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open SquarefreeBoxes (contribution contribution_mean contribution_fin contribution_inf
  ord ord_nat step_le_ord unit_coprime int_le)

lemma normalize_unit (v : Place ℚ) {x : Point} (hw : x 3 ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ v.abv t ≤ 1 ∧
      UnitBox v (fun j => t * frame x ℚ j) ∧ ∃ i, v.abv (t * frame x ℚ i) = 1 := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => v.abv (x j)) univ_nonempty
  have hw' : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have hi' : 0 < v.abv (x i) := (v.abv.pos hw').trans_le (hi 3 (mem_univ _))
  have hi0 : (x i : ℚ) ≠ 0 := fun hh => hi'.ne' (by rw [hh, map_zero])
  have he (j) : (x 3 : ℚ) / x i * frame x ℚ j = x j / (x i : ℚ) := by
    unfold frame
    field_simp
  refine ⟨(x 3 : ℚ) / x i, div_ne_zero hw' hi0, ?_, ?_, i, ?_⟩
  · rw [map_div₀]
    exact (div_le_one hi').mpr (hi 3 (mem_univ _))
  · intro j
    dsimp only
    rw [he, map_div₀]
    exact (div_le_one hi').mpr (hi j (mem_univ _))
  · rw [he, div_self hi0, map_one]

lemma ordinary_bound_ge_four {d : ℕ} (hd : 4 ≤ d) {F : Form} {m K l n : ℕ} [NeZero m]
    {w : Batch F m K l n} (s : Clean w) (h : F.IsHomogeneous d)
    (E : Loss F) (v : Place ℚ) (i : Fin m) :
    ∃ k, grad F w.coord w.last i k ≠ 0 ∧
      -E.e v + penalty v (ordinary k (lift w.coord w.last i)) ≤
        log (v.abv (ratio k (lift w.coord w.last i) (grad F w.coord w.last i))) := by
  let u := lift w.coord w.last i
  let g := grad F w.coord w.last i
  have hn := normalize_unit v (w.chart i).last
  rw [← w.lift_eq] at hn
  obtain ⟨t, ht, ht_le, hu, hi⟩ := hn
  obtain ⟨k, hk⟩ := E.bound v _ hu hi
  change exp (-E.e v) ≤ v.abv (eval _ (MvPolynomial.map _ _)) at hk
  rw [scale_eval (h.pderiv.map _)] at hk
  change exp (-E.e v) ≤ v.abv (t ^ (d - 1) * g k) at hk
  have hpow : t ^ (d - 1) * g k = t ^ (d - 4) * (t * (t ^ 2 * g k)) := by
    rw [show d - 1 = (d - 4) + 3 by omega, pow_add]
    ring
  have hk3 : exp (-E.e v) ≤ v.abv (t * (t ^ 2 * g k)) := by
    refine hk.trans ?_
    rw [hpow, map_mul, map_pow]
    exact mul_le_of_le_one_left (v.abv.nonneg _) (pow_le_one₀ (v.abv.nonneg t) ht_le)
  have hp := (exp_pos _).trans_le hk3
  have hg : g k ≠ 0 := fun hh => hp.ne' (by rw [hh, mul_zero, mul_zero, map_zero])
  refine ⟨k, hg, ?_⟩
  let a := fun j => t * u (retained k j)
  have ha (j) : a j ≠ 0 := mul_ne_zero ht (s.lift_ne _ _)
  have hD := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  have hC : penalty v ![a 0 / a 2, a 1 / a 2] ≤ -log (v.abv (a 0 * a 1 * a 2)) :=
    triple_cost v (ha 0) (ha 1) (ha 2) (hu _) (hu _) (hu _)
  obtain ⟨h₁, h₂⟩ := rescale_ratio k u g rfl t ht v
  change -E.e v + penalty v (ordinary k u) ≤ log (v.abv (ratio k u g))
  rw [h₁, h₂, map_div₀, log_div hp.ne' (v.abv.pos hD).ne', sub_eq_add_neg]
  exact add_le_add ((le_log_iff_exp_le hp).mpr hk3) hC

lemma ordinary_sum_ge_four {d : ℕ} (hd : 4 ≤ d) {F : Form} {m K l n : ℕ} [NeZero m]
    {w : Batch F m K l n} (s : Clean w) (h : F.IsHomogeneous d)
    (E : Loss F) (v : Place ℚ) :
    ∃ a : Mode m, Valid F w.coord w.last a ∧
      -contribution w.parameter v - (m : ℝ) * E.e v +
        penalty v (functions w.coord w.last a) ≤
          ∑ i, log (v.abv (localJac F w.coord w.last i a)) := by
  choose k hk hl using ordinary_bound_ge_four hd s h E v
  refine ⟨some k, hk, ?_⟩
  have hb : ∑ i : Fin m, (-E.e v + penalty v (pair w.coord w.last i (some k))) ≤
      ∑ i, log (v.abv (localJac F w.coord w.last i (some k))) :=
    sum_le_sum fun i _ => hl i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  linarith only [hb, function_cost w v (some k)]

lemma grad_unit_deg {d : ℕ} {F : Form} {m K l n : ℕ} {w : Batch F m K l n}
    (v : FinPlace ℚ) (h : F.IsHomogeneous d) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (grad F w.coord w.last i 2) = 1 := by
  rw [grad, w.lift_eq, value, cast_scale h.pderiv, map_mul, map_pow, map_inv₀,
    (w.units v hv i).1, inv_one, one_pow, one_mul]
  exact (w.units v hv i).2

lemma special_deg {d : ℕ} {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}
    (s : Clean w) (v : FinPlace ℚ) (h : F.IsHomogeneous d)
    (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    (if i = 0 then 0 else ord v.place w.modulus) ≤
      log (v.abv (localJac F w.coord w.last i none)) := by
  have hp := v.abv.pos (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
  have hb : v.abv (CubicSurfaces.shear w.coord i * w.coord (some (i, 1))) ≤
      if i = 0 then 1 else v.abv w.modulus := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (Batch.proj_bound v hv i 1)).trans
      (Batch.shear_bound v hv i)
  rw [localJac, map_div₀, grad_unit_deg v h hv, one_div, log_inv]
  refine le_trans ?_ (neg_le_neg (log_le_log hp hb))
  split <;> simp [ord, FinPlace.place]

lemma special_sum_deg {d : ℕ} {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}
    (s : Clean w) (v : FinPlace ℚ) (h : F.IsHomogeneous d)
    (hv : v.abv w.modulus ≠ 1) :
    ((m : ℝ) - 2) * ord v.place w.modulus + penalty v.place (functions w.coord w.last none) ≤
      ∑ i, log (v.abv (localJac F w.coord w.last i none)) := by
  have hp := (penalty_le v.place (functions w.coord w.last none)).trans
    (step_le_ord v w.modulus_pos hv)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => special_deg s v h hv i)
  have he (i : Fin m) : (if i = 0 then (0 : ℝ) else ord v.place w.modulus) =
      ord v.place w.modulus - if i = 0 then ord v.place w.modulus else 0 := by
    split <;> simp
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  linarith

lemma select_ge_four {d : ℕ} (hd : 4 ≤ d) {F : Form} {m K l n : ℕ} [NeZero m]
    {w : Batch F m K l n} (s : Clean w) (h : F.IsHomogeneous d)
    (E : Loss F) (v : Place ℚ) :
    ∃ a : Mode m, Valid F w.coord w.last a ∧
      ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v -
        (m : ℝ) * E.e v + penalty v (functions w.coord w.last a) ≤
          ∑ i, log (v.abv (localJac F w.coord w.last i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc, mul_zero, zero_sub]
    exact ordinary_sum_ge_four hd s h E v
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl, contribution_fin, ord,
        show v.place.abv = v.abv from rfl, he, log_one, neg_zero]
    refine ⟨none, True.intro, ?_⟩
    have hu : 0 ≤ (m : ℝ) * E.e v.place :=
      mul_nonneg (Nat.cast_nonneg m) (E.nonneg _)
    have hp := (parameter_cost w v.place).1
    rw [show Place.fin v = v.place from rfl, contribution_fin]
    refine le_trans ?_ (special_sum_deg s v h hv)
    linarith

lemma local_ne_deg {d : ℕ} {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}
    (s : Clean w) (h : F.IsHomogeneous d) {a : Mode m}
    (ha : Valid F w.coord w.last a) (i : Fin m) :
    localJac F w.coord w.last i a ≠ 0 := by
  cases a with
  | none => exact div_ne_zero (regular_deg h w i) (mul_ne_zero (s.shear i) (s.base (some (i, 1))))
  | some k => exact ratio_ne (s.lift_ne i 0) (s.lift_ne i 1) (s.lift_ne i 2) (ha i)

lemma log_jac_deg {d : ℕ} {F : Form} {m K l n : ℕ} [NeZero m] {w : Batch F m K l n}
    (s : Clean w) (h : F.IsHomogeneous d) (v : Place ℚ) {a : Mode m}
    (ha : Valid F w.coord w.last a) :
    log (v.abv (jac F w.coord w.last a)) =
      -log (v.abv (w.coord none)) + ((∑ i, log (v.abv (localJac F w.coord w.last i a))) -
        ∑ i, log (v.abv (grad F w.coord w.last i 2))) := by
  have hn (i) (_ : i ∈ (univ : Finset (Fin m))) :=
    (v.abv.pos (div_ne_zero (local_ne_deg s h ha i) (regular_deg h w i))).ne'
  rw [jac, map_mul, map_prod, log_mul (v.abv.pos (inv_ne_zero (s.base none))).ne'
    (prod_ne_zero_iff.mpr hn), map_inv₀, log_inv, log_prod hn, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_div₀, log_div (v.abv.pos (local_ne_deg s h ha i)).ne'
    (v.abv.pos (regular_deg h w i)).ne']

def balanceGeFour {F : Form} {m K l n : ℕ} (E : Loss F) (w : Batch F m K l n) (v : Place ℚ) :=
  ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v -
    (m : ℝ) * E.e v - log (v.abv (w.coord none)) -
      ∑ i, log (v.abv (grad F w.coord w.last i 2))

lemma balanceGeFour_mean {F : Form} {m K l n : ℕ} (E : Loss F) (w : Batch F m K l n) :
    HasMean (balanceGeFour E w)
      (((m : ℝ) - 2) * log w.modulus - log w.parameter - (m : ℝ) * mean E.e) := by
  have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ) - 2)).sub
    (contribution_mean w.parameter)).sub (E.light.hasMean.const_mul (m : ℝ))).sub
      (hasMean_log (w.coord none))).sub (hasMean_sum (s := univ)
        (f := fun i v => log (v.abv (grad F w.coord w.last i 2))) (m := fun _ => 0)
        (fun _ _ => hasMean_log _))
  unfold balanceGeFour
  simpa only [abv_place, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_zero, sub_zero] using hh

theorem balance_bound_ge_four {d : ℕ} (hd : 4 ≤ d) {F : Form} {m K l n : ℕ} [NeZero m]
    {w : Batch F m K l n} (s : Clean w) (h : F.IsHomogeneous d)
    (E : Loss F) (he : Estimate w) :
    ((m : ℝ) - 2) * log w.modulus - log w.parameter - (m : ℝ) * mean E.e ≤ log w.size := by
  choose sel ha hl using select_ge_four hd s h E
  let g (v : Place ℚ) := log (v.abv (jac F w.coord w.last (sel v))) -
    penalty v (functions w.coord w.last (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (jac F w.coord w.last) sel).sub
      (finiteSupport_penalty s.functions_ne sel)
  refine ((balanceGeFour_mean E w).le hg ?_).trans (he sel ha)
  intro v
  unfold g balanceGeFour
  rw [log_jac_deg s h v (ha v)]
  linarith only [hl v]

theorem single_prime_few {d : ℕ} (hd : 4 ≤ d) {F : Form}
    (h : F.IsHomogeneous d) (hs : Smooth F) {r : ℕ} (hr : 1 ≤ r) :
    FewDeg d F (5 * r) (r + 5) 1 := by
  obtain ⟨E⟩ := hs.loss
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht.eventually (eventually_gt_atTop (12 * mean E.e)))
  have hl : budget 1 ≤ r + 5 := by simp [budget]; omega
  have hk : budget 1 + (5 * r + 3) ≤ stock (r + 5) 1 := by simp [budget, stock]; omega
  refine few_of_estimate_deg (m := 12) (by omega) h hl hk ⟨X₀, ?_⟩
  intro w hX s he
  have hh := balance_bound_ge_four hd s h E he
  rw [Batch.parameter, Nat.cast_pow, log_pow] at hh
  push_cast at hh
  have hmod := w.log_modulus
  push_cast at hmod
  have hx : 12 * mean E.e < log w.size := h₀ _ hX
  have hy : 0 ≤ log w.size := log_nonneg (by exact_mod_cast
    (show 1 ≤ w.size from le_trans (by decide) w.pos))
  nlinarith

lemma FewDeg.bound {d : ℕ} (hd : 1 ≤ d) {F : Form} {K l n : ℕ} {ε : ℝ}
    (hf : FewDeg d F K l n) (hk : 0 < K)
    (he : (stock l n : ℝ) ≤ (1 + ε) * K) :
    ∃ C : ℝ, 0 < C ∧ ChartBound F ε C := by
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1 hf
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(d : ℝ) * ((X₀ : ℝ) + 2) ^ stock l n, by positivity, ?_⟩
  intro B hB s hs hi
  let R := (B : ℝ) ^ ((K : ℝ)⁻¹)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : 1 ≤ R := one_le_rpow hb (by positivity)
  let X := X₀ + ⌈R⌉₊
  have hb' : B ≤ X ^ K := by
    have hh := Nat.le_ceil R
    have hX : R ≤ (X : ℝ) := hh.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ R) hX K
    rw [show R ^ K = B from rpow_inv_natCast_pow (Nat.cast_nonneg _) hk.ne',
      ← Nat.cast_pow] at hu
    exact_mod_cast hu
  have hX : (X : ℝ) ≤ ((X₀ : ℝ) + 2) * R := by
    unfold X
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X₀)]
  have hs' (x) (hx : x ∈ s) : Chart F (X ^ K) x :=
    {hs x hx with small := fun i => ((hs x hx).small i).trans hb'}
  have hh : (#s : ℝ) ≤ (d : ℝ) * (X : ℝ) ^ stock l n := by
    exact_mod_cast (h₀ X (Nat.le_add_right _ _) s hs' hi).le
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _)
    hd_pos.le).trans ?_)
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  rw [← rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le hb
    ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by rwa [mul_comm (K : ℝ)]))

theorem chart_bound_ge_four {d : ℕ} (hd : 4 ≤ d) {F : Form}
    (h : F.IsHomogeneous d) (hs : Smooth F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBound F ε C := by
  obtain ⟨r, hr⟩ := exists_nat_gt (7 / ε)
  have he := (div_lt_iff₀ hε).mp hr
  have hr_pos : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from (by positivity : 0 < (7 : ℝ) / ε).trans hr)
  refine (single_prime_few hd h hs hr_pos).bound (by omega) (by omega) ?_
  unfold stock
  push_cast
  linarith

end Cost

lemma exists_chart_deg {d B : ℕ} {F : Form} {x : Point}
    (h : F.IsHomogeneous d) (hs : Smooth F)
    (hx : x ≠ 0) (hb : Small B x) (he : eval x F = 0) (ho : OffLines F x) :
    ∃ e : Perm, Chart (rename e F) B (permute e x) := by
  obtain ⟨j, hj⟩ := hs.regular hx
  obtain ⟨i, hi, hij⟩ : ∃ i, x i ≠ 0 ∧ i ≠ j := by
    by_contra! hn
    have hu := euler_form h x he
    rw [sum_eq_single j (fun i _ hij => by
      have : x i = 0 := by_contra fun hh => hij (hn i hh)
      rw [this, zero_mul]) (by simp)] at hu
    apply hx
    ext i
    by_cases h' : i = j
    · exact h' ▸ (mul_eq_zero.mp hu).resolve_right hj
    exact by_contra fun hh => h' (hn i hh)
  obtain ⟨e, hi', hj'⟩ := moved i j hij
  refine ⟨e, fun k => hb _, ?_, ?_, ?_, ho.perm e⟩
  · simpa [permute, ← hi'] using hi
  · simpa [eval_rename, permute, Function.comp_def] using he
  · rw [part, ← hj', pderiv_rename e.injective, eval_rename]
    simpa [part, permute, Function.comp_def] using hj

/-- For every smooth projective surface `F = 0` of degree `d ≥ 4` in `ℙ³` over `ℚ`
(including every smooth quartic K3 surface `d = 4` and every smooth surface of general type
`d ≥ 5` in `ℙ³`), the number of rational points of height at most `B` lying off all rational
lines on the surface is bounded unconditionally by `O_{F, ε}(B^{1 + ε})`. -/
theorem offLines_upper {d : ℕ} (hd : 4 ≤ d) {F : Form}
    (h : F.IsHomogeneous d) (hs : Smooth F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Separated s →
      (∀ x ∈ s, x ≠ 0 ∧ Small B x ∧ eval x F = 0 ∧ OffLines F x) →
        (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε) := by
  choose C hC hc using fun e : Perm =>
    chart_bound_ge_four hd h.rename_isHomogeneous (hs.perm e) hε
  refine ⟨∑ e, C e, sum_pos (fun e _ => hC e) univ_nonempty, ?_⟩
  intro B hB s hi ht
  let t (e : Perm) := s.filter (fun x => Chart (rename e F) B (permute e x))
  have hu : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ht x hx
    obtain ⟨e, he⟩ := exists_chart_deg h hs h₀ h₁ h₂ h₃
    exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hx, he⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun e _ => chart_count e (hc e) hB ?_ ?_
  · exact fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  · exact fun _ hx => (mem_filter.mp hx).2

end TruthMines.NonUniruledSurfaces
