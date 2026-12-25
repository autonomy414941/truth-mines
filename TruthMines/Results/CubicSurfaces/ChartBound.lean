module

public import TruthMines.Results.CubicSurfaces.CurveBound

@[expose] public section

/-! # Multi-prime sheared Jacobian balance and affine chart bound for smooth cubic surfaces -/

open Real Finset Filter MvPolynomial IntermediateField NumberField
  Module KaehlerDifferential
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.SurfaceSieve
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section
namespace TruthMines.Results.CubicSurfaces

private abbrev Batch (F : Form) (m K l n : ℕ) :=
  SieveBatch (Chart F) (part F 2) m K l n

private def lastCubic {F : Form} {m K l n : ℕ} (w : Batch F m K l n) (i : Fin m) : ℚ :=
  frame (w.pts i) ℚ 2

private def lift {L : Type} [Field L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) : Vec L :=
  ![z (some (i, 0)), z (some (i, 1)), c i, 1]

private def grad {L : Type} [Field L] {m : ℕ} (F : Form)
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) (j : Fin 4) : L :=
  value (pderiv j F) (lift z c i)

private lemma lift_eq {F : Form} {m K l n : ℕ} (w : Batch F m K l n) (i : Fin m) :
    lift w.coord (lastCubic w) i = frame (w.pts i) ℚ := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact (frame_last _ ℚ (by exact_mod_cast (w.chart i).last)).symm

private lemma map_lift {L E : Type} [Field L] [Field E] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) (φ : L →+* E) (j : Fin 4) :
    φ (lift z c i j) = lift (φ ∘ z) (φ ∘ c) i j := by
  fin_cases j <;> simp [lift]

private lemma map_form {L E : Type} [Field L] [Field E] (F : Form) (x : Vec L) (φ : L →+* E) :
    φ (value F x) = value F (φ ∘ x) := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp => simp only [map_mul, map_X, eval_X, hp, Function.comp_apply]

private lemma map_grad {L E : Type} [Field L] [Field E] {m : ℕ} (F : Form)
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) (j : Fin 4) (φ : L →+* E) :
    φ (grad F z c i j) = grad F (φ ∘ z) (φ ∘ c) i j := by
  unfold grad
  rw [map_form, show φ ∘ lift z c i = _ from funext (map_lift z c i φ)]

private lemma up_lift {F : Form} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Fin m) (k : Fin 4) :
    up u (fun i => lift (w i).coord (lastCubic (w i)) j k) =
      lift (batchCoordinates u w) (fun r => up u fun i => lastCubic (w i) r) j k := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact map_one (up u)

private lemma up_form {F : Form} {m K l n : ℕ} {ι : Type}
    (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Fin m) (G : Form) :
    up u (fun i => value G (lift (w i).coord (lastCubic (w i)) j)) =
      value G (lift (batchCoordinates u w) (fun r => up u fun i => lastCubic (w i) r) j) := by
  unfold value
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, eval_C, Int.coe_castRingHom]
    exact map_intCast (up u) a
  | add p r hp hr =>
    simp only [map_add, ← hp, ← hr]
    exact map_add (up u) _ _
  | mul_X p k hp =>
    simp only [map_mul, map_X, eval_X, ← hp, ← up_lift]
    exact map_mul (up u) _ _

private lemma slice_plane (F : Form) (u : Vec ℚ) (hc : u 2 = 0) (hw : u 3 = 1) :
    eval ![u 0, u 1] (slice (0 : ℚ) F) = value F u := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul, map_X, eval_X]
    fin_cases j <;> simp [hc, hw]

private lemma slice_nonzero {F : Form} (h : F.IsHomogeneous 3) {x : Point} (hx : OffLines F x)
    (hw : x 3 ≠ 0) (hc : frame x ℚ 2 = 0) : slice (0 : ℚ) F ≠ 0 := by
  let v : Vec ℚ := ![1, 0, 0, 0]
  have hv : v ≠ 0 := fun he => one_ne_zero (show (1 : ℚ) = 0 from congrFun he 0)
  intro he
  apply nonzero_line h hw hx (show v 3 = 0 from rfl) hv
  apply Polynomial.funext
  intro t
  have hw' : frame x ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw)
  rw [line_value, ← slice_plane _ _ (by simp [v, along, hc]) (by simp [v, along, hw']),
    he, map_zero, Polynomial.eval_zero]

private lemma extension_ne {F : Form} {m K l n : ℕ} {ι : Type}
    (h : F.IsHomogeneous 3) {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (batchCoordinates u w)) (j : Fin m) :
    up u (fun i => lastCubic (w i) j) ≠ 0 := by
  intro hz
  have he : ∀ᶠ i in u, frame ((w i).pts j) ℚ 2 = 0 := Ultrafield.mk_eq_zero.mp hz
  let f (k : Fin 2) : Slot m := some (j, k)
  let P := slice (0 : ℚ) F
  have hp : aeval (batchCoordinates u w) (rename f P) = 0 := by
    rw [eval_up_batch, up, Ultrafield.mk_eq_zero]
    filter_upwards [he] with i hi'
    have hw := (w i).chart j
    rw [eval_rename, show (w i).coord ∘ f = proj ((w i).pts j) by
      ext k; fin_cases k <;> rfl]
    have hw' : frame ((w i).pts j) ℚ 3 = 1 := frame_last _ _ (by exact_mod_cast hw.last)
    exact (slice_plane F _ hi' hw').trans (frame_zero_deg h ℚ hw.zero)
  obtain ⟨i, hi'⟩ := he.exists
  have hw := (w i).chart j
  apply slice_nonzero h hw.off hw.last hi'
  have hf : Function.Injective f := by intro a b e; simpa [f] using e
  apply rename_injective f hf
  rw [map_zero]
  exact algebraicIndependent_iff.mp hi _ hp

private lemma vertical_root {L : Type} [Field L] [CharZero L] {F : Form}
    (u : Vec L) (t : L) (S : IntermediateField ℚ L)
    (hu : ∀ i, u i ∈ S) (he : value F (along u (vertical L) t) = 0)
    (hd : value (pderiv 2 F) (along u (vertical L) t) ≠ 0) : IsAlgebraic S t := by
  let a : Vec S := fun i => ⟨u i, hu i⟩
  let p := restrictLine a (vertical S) F
  have hp : p.map (algebraMap S L) = restrictLine u (vertical L) F := by
    have v : (algebraMap S L) ∘ vertical S = vertical L := by
      ext i; fin_cases i <;> simp [vertical]
    rw [map_line, v]
    rfl
  refine ⟨p, ?_, by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hp, line_value]; exact he⟩
  intro hz
  rw [hz, Polynomial.map_zero] at hp
  have h := line_derivative F u (vertical L)
  rw [← hp] at h
  simp [Fin.sum_univ_four, vertical] at h
  exact hd (by rw [← line_value, vertical, ← h, Polynomial.eval_zero])

private lemma basis_property {L : Type} [Field L] [CharZero L] {m : ℕ}
    {z : Slot m → L} {c : Fin m → L} {F : Form}
    (hi : AlgebraicIndependent ℚ z) (hg : generated z c = ⊤)
    (he : ∀ i, value F (lift z c i) = 0) (hd : ∀ i, grad F z c i 2 ≠ 0) :
    IsTranscendenceBasis ℚ z := by
  refine IntermediateField.tb_iff.mpr ⟨hi, top_unique ?_⟩
  rw [← hg]
  let S := adjoin ℚ (Set.range z)
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    ((subset_adjoin ℚ _).trans (show (S : Set L) ⊆ S.acl from S.le_acl)) ?_)
  rintro _ ⟨i, rfl⟩
  let u := lift z (fun _ => 0) i
  have ht : along u (vertical L) (c i) = lift z c i := by
    ext j; fin_cases j <;> simp [u, along, vertical, lift]
  apply mem_acl.mpr
  refine vertical_root (F := F) u (c i) S ?_ (by rw [ht]; exact he i)
    (by rw [ht]; exact hd i)
  have hz (j) : z j ∈ S := subset_adjoin _ _ (Set.mem_range_self _)
  intro j; fin_cases j <;> simp [u, lift, hz]

private structure Model {L : Type} [Field L] [CharZero L] {m : ℕ}
    (F : Form) (z : Slot m → L) (c : Fin m → L) : Prop where
  basis : IsTranscendenceBasis ℚ z
  equation : ∀ i, value F (lift z c i) = 0
  regular : ∀ i, grad F z c i 2 ≠ 0
  nz : ∀ i, c i ≠ 0

private lemma batch_regular {F : Form} {m K l n : ℕ} (h : F.IsHomogeneous 3)
    (w : Batch F m K l n) (i : Fin m) :
    grad F w.coord (lastCubic w) i 2 ≠ 0 := by
  rw [grad, lift_eq, value, cast_scale h.pderiv]
  have hw : ((w.pts i) 3 : ℚ) ≠ 0 := by exact_mod_cast (w.chart i).last
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw)) (by exact_mod_cast (w.chart i).regular)

private lemma grad_unit {F : Form} {m K l n : ℕ} (w : Batch F m K l n) (v : FinPlace ℚ)
    (h : F.IsHomogeneous 3) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (grad F w.coord (lastCubic w) i 2) = 1 := by
  rw [grad, lift_eq, value, cast_scale h.pderiv, map_mul, map_pow, map_inv₀,
    (w.units v hv i).1, inv_one, one_pow, one_mul]
  exact (w.units v hv i).2

private lemma model {F : Form} {m K l n : ℕ} {ι : Type} (h : F.IsHomogeneous 3)
    {u : Ultrafilter ι} {w : ι → Batch F m K l n}
    (hi : AlgebraicIndependent ℚ (batchCoordinates u w)) :
    Model F
      (basePoints (batchCoordinates u w) (fun j => up u fun i => lastCubic (w i) j))
      (otherPoints (batchCoordinates u w) (fun j => up u fun i => lastCubic (w i) j)) := by
  let z := batchCoordinates u w
  let c : Fin m → Limit u := fun j => up u fun i => lastCubic (w i) j
  let E := generated z c
  let φ : E →+* Limit u := E.val.toRingHom
  have he (j) : value F (lift (basePoints z c) (otherPoints z c) j) = 0 := by
    apply φ.injective
    rw [map_zero, map_form, show φ ∘ lift (basePoints z c) (otherPoints z c) j =
      lift z c j from funext (map_lift _ _ _ φ)]
    rw [show value F (lift z c j) = _ from (up_form u w j F).symm]
    exact Ultrafield.mk_eq_zero.mpr (.of_forall fun i => by
      rw [lift_eq]
      exact frame_zero_deg h ℚ ((w i).chart j).zero)
  have hd (j) : grad F (basePoints z c) (otherPoints z c) j 2 ≠ 0 := by
    intro hz
    have hg := congrArg φ hz
    rw [map_zero, map_grad] at hg
    change value _ (lift z c j) = 0 at hg
    have hh := (up_form u w j (pderiv 2 F)).trans hg
    exact Ultrafield.mk_ne_zero.mpr (.of_forall fun i => batch_regular h (w i) j) hh
  refine ⟨basis_property (AlgebraicIndependent.of_comp E.val hi) (generate z c) he hd,
    he, hd, fun j hz => ?_⟩
  exact extension_ne h hi j ((congrArg φ hz).trans (map_zero φ))

private lemma euler_value {L : Type} [Field L] {F : Form}
    (h : F.IsHomogeneous 3) (u : Vec L) (hu : value F u = 0) :
    ∑ j, u j * value (pderiv j F) u = 0 := by
  simpa only [map_sum, map_mul, map_X, eval_X, value, show eval u
    (MvPolynomial.map (Int.castRingHom L) F) = 0 from hu, map_nsmul, smul_zero] using
    congrArg (fun p => value p u) h.sum_X_mul_pderiv

private lemma Model.implicit {L : Type} [Field L] [CharZero L] {m : ℕ}
    {F : Form} {z : Slot m → L} {c : Fin m → L}
    (s : Model F z c) (δ : Derivation ℚ L L) (i : Fin m) :
    δ (c i) = -(δ (z (some (i, 0))) * grad F z c i 0 +
      δ (z (some (i, 1))) * grad F z c i 1) / grad F z c i 2 := by
  have he := differentiate δ (lift z c i) F
  rw [s.equation, map_zero, Fin.sum_univ_four] at he
  change 0 = δ (z (some (i, 0))) * grad F z c i 0 +
    δ (z (some (i, 1))) * grad F z c i 1 + δ (c i) * grad F z c i 2 +
    δ 1 * grad F z c i 3 at he
  rw [δ.map_one_eq_zero, zero_mul, add_zero] at he
  rw [eq_div_iff (s.regular i)]
  linear_combination -he

/-! ## Four ordinary logarithmic charts on a smooth cubic surface -/

private def ordinary {L : Type} [Field L] (k : Fin 4) (x : Vec L) : Fin 2 → L :=
  ![![x 1, x 2], ![x 2, x 0], ![x 0, x 1], ![x 0 / x 2, x 1 / x 2]] k

private def ratio {L : Type} [Field L] (k : Fin 4) (x g : Vec L) : L :=
  ![g 0 / (x 1 * x 2), g 1 / (x 2 * x 0), g 2 / (x 0 * x 1),
    -g 3 / (x 0 * x 1 * x 2)] k

private lemma ordinary_det {L : Type} [Field L] [CharZero L] {x g : Vec L}
    (D₀ D₁ : Derivation ℚ L L)
    (a₀ : D₀ (x 0) = 1) (a₁ : D₁ (x 0) = 0)
    (b₀ : D₀ (x 1) = 0) (b₁ : D₁ (x 1) = 1)
    (c₀ : D₀ (x 2) = -g 0 / g 2) (c₁ : D₁ (x 2) = -g 1 / g 2)
    (he : x 0 * g 0 + x 1 * g 1 + x 2 * g 2 + g 3 = 0)
    (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0) (hg : g 2 ≠ 0)
    (k : Fin 4) :
    area D₀ D₁ (ordinary k x) = ratio k x g / g 2 := by
  fin_cases k <;>
    simp [area, logDer, ordinary, ratio, Derivation.leibniz_div, smul_eq_mul,
      a₀, a₁, b₀, b₁, c₀, c₁]
  all_goals field_simp
  all_goals linear_combination (x 2 * g 2) * he

private lemma ordinary_const {L : Type} [Field L] [CharZero L] {x : Vec L}
    (δ : Derivation ℚ L L) (a : δ (x 0) = 0) (b : δ (x 1) = 0) (c : δ (x 2) = 0)
    (k : Fin 4) (j : Fin 2) : logDer δ (ordinary k x j) = 0 := by
  fin_cases k <;> fin_cases j <;> simp [logDer, ordinary, Derivation.leibniz_div, a, b, c]

private lemma ordinary_ne {L : Type} [Field L] {x : Vec L}
    (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0)
    (k : Fin 4) (j : Fin 2) : ordinary k x j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [ordinary, hx, hy, hc]

private lemma ratio_ne {L : Type} [Field L] {x g : Vec L}
    (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0)
    {k : Fin 4} (hg : g k ≠ 0) : ratio k x g ≠ 0 := by
  fin_cases k <;> simp_all [ratio]

private def retained (k : Fin 4) : Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![2, 0, 3], ![0, 1, 3], ![0, 1, 2]] k

private lemma rescale_ratio (k : Fin 4) (x g : Vec ℚ) (hx : x 3 = 1)
    (t : ℚ) (ht : t ≠ 0) (v : Place ℚ) :
    let a := fun j => t * x (retained k j)
    ordinary k x = ![a 0 / a 2, a 1 / a 2] ∧
    v.abv (ratio k x g) =
      v.abv (t * (t ^ 2 * g k) / (a 0 * a 1 * a 2)) := by
  dsimp only
  constructor
  · fin_cases k <;> simp [ordinary, retained, hx, ht, mul_div_mul_left]
  · have eq' (a b d u : ℚ) : t * (t ^ 2 * u) / (t * a * (t * b) * (t * d)) = u / (a * b * d) := by
      rw [show t * a * (t * b) * (t * d) = t ^ 3 * (a * b * d) by ring,
        show t * (t ^ 2 * u) = t ^ 3 * u by ring,
        mul_div_mul_left _ _ (pow_ne_zero _ ht)]
    rw [eq']
    fin_cases k <;> simp [retained, ratio, hx]

private lemma triple_cost (v : Place ℚ) {a b d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ua : v.abv a ≤ 1) (ub : v.abv b ≤ 1) (ud : v.abv d ≤ 1) :
    penalty v ![a / d, b / d] + log (v.abv (a * b * d)) ≤ 0 := by
  have hle : penalty v ![a / d, b / d] + log (v.abv (a * b * d)) ≤ arch v 0 := by
    refine penalty_add_log_denom_le v ![a / d, b / d]
      (mul_ne_zero (mul_ne_zero ha hb) hd) ?_ ?_ ?_
    · intro w rfl
      rw [exp_zero, map_mul, map_mul]
      exact (mul_le_of_le_one_right (mul_nonneg ((Place.inf w).abv.nonneg a)
        ((Place.inf w).abv.nonneg b)) ud).trans
          ((mul_le_of_le_one_right ((Place.inf w).abv.nonneg a) ub).trans ua)
    · intro w rfl
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (w.abv.nonneg a) (w.abv.nonneg b)) ud).trans
        ((mul_le_of_le_one_right (w.abv.nonneg a) ub).trans ua)
    · intro w rfl heq j
      rw [map_mul, map_mul] at heq
      have ⟨hab1, hd1⟩ := mul_eq_one_of_le_one (by positivity) (w.abv.nonneg d)
        ((mul_le_of_le_one_right (w.abv.nonneg a) ub).trans ua) ud heq
      have ⟨ha1, hb1⟩ := mul_eq_one_of_le_one (w.abv.nonneg a) (w.abv.nonneg b) ua ub hab1
      fin_cases j <;> simp [map_div₀, ha1, hb1, hd1]
  simpa [arch] using hle

private lemma ordinary_bound_cubic {F : Form} {m K l n : ℕ}
    (w : Batch F m K l n) (hbase_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hlast_ne : ∀ j : Fin m, lastCubic w j ≠ 0)
    (h : F.IsHomogeneous 3) (E : ProjectiveLoss F) (v : Place ℚ) (i : Fin m) :
    ∃ k : Fin 4, grad F w.coord (lastCubic w) i k ≠ 0 ∧
      sieveBaseline E.e 0 w.size K (w.pts i 3) v +
        penalty v (ordinary k (lift w.coord (lastCubic w) i)) ≤
          log (v.abv (ratio k (lift w.coord (lastCubic w) i)
            (grad F w.coord (lastCubic w) i))) := by
  let u := lift w.coord (lastCubic w) i
  let g := grad F w.coord (lastCubic w) i
  have hn := normalize_unit_sphere v (x := w.pts i) (w.chart i).small (d := (3 : Fin 4))
    (w.chart i).last
  change ∃ t : ℚ, t ≠ 0 ∧ log (v.abv (w.pts i 3)) - arch v (K * log w.size) ≤ log (v.abv t) ∧
    UnitBox v (fun j => t * frame (w.pts i) ℚ j) ∧
    ∃ r : Fin 4, v.abv (t * frame (w.pts i) ℚ r) = 1 at hn
  rw [← lift_eq w i] at hn
  obtain ⟨t, ht, ht', hu, hi⟩ := hn
  obtain ⟨k, hk⟩ := E.bound v _ hu hi
  change exp (-E.e v) ≤ v.abv (eval _ (MvPolynomial.map _ _)) at hk
  rw [scale_eval (h.pderiv.map _)] at hk
  change exp (-E.e v) ≤ v.abv (t ^ 2 * g k) at hk
  have hp := (exp_pos _).trans_le hk
  have hg : g k ≠ 0 := fun hh => hp.ne' (by rw [hh, mul_zero, map_zero])
  refine ⟨k, hg, ?_⟩
  have hu_ne (j : Fin 4) : u j ≠ 0 := by
    fin_cases j
    · exact hbase_ne (some (i, 0))
    · exact hbase_ne (some (i, 1))
    · exact hlast_ne i
    · exact one_ne_zero
  let a := fun j => t * u (retained k j)
  have ha (j) : a j ≠ 0 := mul_ne_zero ht (hu_ne _)
  have hD := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  have hC := triple_cost v (ha 0) (ha 1) (ha 2) (hu _) (hu _) (hu _)
  obtain ⟨h₁, h₂⟩ := rescale_ratio k u g rfl t ht v
  rw [h₁, h₂, map_div₀, log_div (v.abv.pos
    (mul_ne_zero ht (mul_ne_zero (pow_ne_zero _ ht) hg))).ne' (v.abv.pos hD).ne',
    map_mul, log_mul (v.abv.pos ht).ne' hp.ne']
  have hlog_gk : -E.e v ≤ log (v.abv (t ^ 2 * g k)) := (le_log_iff_exp_le hp).mpr hk
  have harch0 : arch v 0 = 0 := by simp [arch]
  dsimp [sieveBaseline]
  linarith

def Few (F : Form) (K l n : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (s : Finset Point), (∀ x ∈ s, Chart F (X ^ K) x) →
    Set.InjOn (fun x => frame x ℚ) s → #s < 3 * X ^ stock l n

theorem chart_few {F : Form} {m K l n : ℕ} [NeZero m]
    (h : F.IsHomogeneous 3) (hs : Smooth F)
    (hl : budget n ≤ l) (hk : budget n + (K + 3) ≤ stock l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 2 * K + 3 ≤ (m - 2 : ℝ) * n * l) : Few F K l n := by
  obtain ⟨E⟩ := ProjectiveSmooth.loss hs
  have ht_log : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, h₀⟩ := eventually_atTop.1
    (ht_log.eventually (eventually_gt_atTop ((m : ℝ) * mean E.e)))
  apply few_of_batch_limits (m := m) (K := K) (l := l) (n := n)
    (chartPred := Chart F) (guardPart := part F 2)
  · intro d hn
    refine ((not_eventually.mp hn).and_eventually (extract h hl hk d)).mono ?_
    rintro X ⟨hh, hex⟩
    push Not at hh
    obtain ⟨s, hcs, hinj, hcard⟩ := hh
    exact hex s hcs hinj hcard
  intro ι u w ht hi
  let z0 := batchCoordinates u w
  let c0 : Fin m → Limit u := fun j => up u fun i => lastCubic (w i) j
  let L := generated z0 c0
  let φ : L →+* Limit u := L.val.toRingHom
  let z := basePoints z0 c0
  let c := otherPoints z0 c0
  have sM : Model F z c := model h hi
  have hcheap := cheap_batch ht
    (fun i j => ⟨((w i).chart j).small 0, ((w i).chart j).small 1, ((w i).chart j).small 3⟩)
    (extCoord := fun i j => lastCubic (w i) j) (dExt := K) (extDenPow := 1)
    (fun i j => ⟨(w i).pts j 2, by simp [lastCubic, frame], ((w i).chart j).small 2⟩)
  let ordPairE (j : Fin m) (k : Fin 4) : Fin 2 → L := ordinary k (lift z c j)
  let ordJacE (j : Fin m) (k : Fin 4) : L := ratio k (lift z c j) (grad F z c j)
  let resDenomE (j : Fin m) : L := grad F z c j 2
  let ordValidE (j : Fin m) (k : Fin 4) : Prop := grad F z c j k ≠ 0
  let ordPairQ (i : ι) (j : Fin m) (k : Fin 4) : Fin 2 → ℚ :=
    ordinary k (lift (w i).coord (lastCubic (w i)) j)
  let ordJacQ (i : ι) (j : Fin m) (k : Fin 4) : ℚ :=
    ratio k (lift (w i).coord (lastCubic (w i)) j) (grad F (w i).coord (lastCubic (w i)) j)
  let resDenomQ (i : ι) (j : Fin m) : ℚ := grad F (w i).coord (lastCubic (w i)) j 2
  let ordValidQ (i : ι) (j : Fin m) (k : Fin 4) : Prop :=
    grad F (w i).coord (lastCubic (w i)) j k ≠ 0
  have hn_z := sM.basis.1.ne_zero
  have hliftval (j : Fin m) (k : Fin 4) :
      up u (fun i => lift (w i).coord (lastCubic (w i)) j k) = φ (lift z c j k) := by
    rw [up_lift, map_lift]
    rfl
  have hgval (j : Fin m) (k : Fin 4) :
      up u (fun i => grad F (w i).coord (lastCubic (w i)) j k) = φ (grad F z c j k) := by
    rw [map_grad]
    exact up_form u w j (pderiv k F)
  have hsup := supply_batch ht hi (fun i j => lastCubic (w i) j) hcheap sM.basis
    ordPairE ordJacE resDenomE ordValidE sM.regular
    (fun j k r => ordinary_ne (hn_z _) (hn_z _) (sM.nz j) k r)
    (fun j _ hk => ratio_ne (hn_z _) (hn_z _) (sM.nz j) hk)
    (fun j k => ordinary_det _ _
      (by change pd _ j 0 (z (some (j, 0))) = 1; rw [pd_entry]; simp)
      (by change pd _ j 1 (z (some (j, 0))) = 0; rw [pd_entry]; simp)
      (by change pd _ j 0 (z (some (j, 1))) = 0; rw [pd_entry]; simp)
      (by change pd _ j 1 (z (some (j, 1))) = 1; rw [pd_entry]; simp)
      (by change pd _ j 0 (c j) = _; rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by change pd _ j 1 (c j) = _; rw [sM.implicit, pd_entry, pd_entry]; simp)
      (by have he := euler_value h _ (sM.equation j)
          rw [Fin.sum_univ_four, show lift z c j 3 = 1 from rfl, one_mul] at he
          exact he)
      (hn_z _) (hn_z _) (sM.nz j) (sM.regular j) k)
    (fun j k hlt r s l => by
      have hk_ne := hlt.ne
      exact ordinary_const _
        (by change pd _ j r (z (some (k, 0))) = 0; rw [pd_entry]; simp [hk_ne])
        (by change pd _ j r (z (some (k, 1))) = 0; rw [pd_entry]; simp [hk_ne])
        (by change pd _ j r (c k) = 0; rw [sM.implicit, pd_entry, pd_entry]; simp [hk_ne]) l s)
    ordPairQ ordJacQ resDenomQ ordValidQ
    (fun j k r => by
      fin_cases k <;> fin_cases r <;>
        simp [ordPairQ, ordPairE, ordinary, div_eq_mul_inv, through_mul, through_inv, hliftval] <;>
          rfl)
    (fun j k => by
      fin_cases k <;>
        simp [ordJacQ, ordJacE, ratio, div_eq_mul_inv, through_mul, through_inv,
          through_neg, hliftval, hgval] <;> rfl)
    (fun j => hgval j 2)
    (by
      have he : ∀ᶠ i in u, ∀ j k, grad F z c j k = 0 →
          grad F (w i).coord (lastCubic (w i)) j k = 0 := by
        refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
        by_cases hg0 : grad F z c j k = 0
        · exact (Ultrafield.mk_eq_zero.mp ((hgval j k).trans (by rw [hg0, map_zero]))).mono
            fun _ e _ => e
        · exact .of_forall fun _ h' => (hg0 h').elim
      filter_upwards [he] with i hi_g j k hk hg0
      exact hk (hi_g j k hg0))
  have hl_ne : ∀ᶠ i in u, ∀ j : Fin m, lastCubic (w i) j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (extension_ne h hi j)
  obtain ⟨i, ⟨hXi, hl_i⟩, hc_ne, hs_ne, hest⟩ :=
    (((ht.eventually (eventually_ge_atTop X₀)).and hl_ne).and hsup).exists
  have hbal := balance_bound_batch (w i) (fun j => ((w i).chart j).last) hc_ne hs_ne
    (ordPairQ i) (ordJacQ i) (resDenomQ i) (ordValidQ i)
    (fun j => batch_regular h (w i) j)
    (fun j k r => ordinary_ne (x := lift (w i).coord (lastCubic (w i)) j)
      (hc_ne (some (j, 0))) (hc_ne (some (j, 1))) (hl_i j) k r)
    (fun j _ hk => ratio_ne (x := lift (w i).coord (lastCubic (w i)) j)
      (hc_ne (some (j, 0))) (hc_ne (some (j, 1))) (hl_i j) hk)
    E.e E.light E.nonneg 0
    (fun v hv j => grad_unit (w i) v h hv j)
    (fun v j => ordinary_bound_cubic (w i) hc_ne hl_i h E v j)
    hest
  rw [sub_zero] at hbal
  exact contradict_batch_balance (w i) hm gain (h₀ (w i).size hXi) hbal

def width (r : ℕ) := budget (r + 1) + r + 8

theorem scales {F : Form} (h : F.IsHomogeneous 3) (hs : Smooth F) (r : ℕ) :
    Few F (r * width r) (width r) (r + 1) := by
  have hl : budget (r + 1) ≤ width r := by unfold width; omega
  have hw : 1 ≤ width r := by unfold width; omega
  have hm : 2 ≤ 6 * (r + 1) := by omega
  let _ : NeZero (6 * (r + 1)) := ⟨by omega⟩
  refine chart_few (m := 6 * (r + 1)) h hs hl ?_ hm ?_
  · unfold stock width
    nlinarith
  · push_cast
    have hh : (1 : ℝ) ≤ width r := by exact_mod_cast hw
    nlinarith [show 0 ≤ (r : ℝ) * width r by positivity]

def ChartBound (F : Form) (ε C : ℝ) :=
  ∀ (B : ℕ), 0 < B → ∀ s : Finset Point, (∀ x ∈ s, Chart F B x) →
    Set.InjOn (fun x => frame x ℚ) s → (#s : ℝ) ≤ C * (B : ℝ) ^ (1 + ε)

theorem chart_bound {F : Form} {ε : ℝ} (h : F.IsHomogeneous 3) (hs : Smooth F) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ChartBound F ε C := by
  obtain ⟨r, hk, he⟩ := choose_sieve_scale (pad := 8) (by decide) hε
  change 0 < r * width r at hk
  change (↑(stock (width r) (r + 1)) : ℝ) ≤ (1 + ε) * ↑(r * width r) at he
  let P (B : ℕ) (s : Finset Point) : Prop :=
    (∀ x ∈ s, Chart F B x) ∧ Set.InjOn (fun x => frame x ℚ) s
  have hf : ∀ᶠ X : ℕ in atTop, ∀ s : Finset Point,
      P (X ^ (r * width r)) s → #s < 3 * X ^ stock (width r) (r + 1) :=
    (scales h hs r).mono fun _ hX s ⟨hcs, hinj⟩ => hX s hcs hinj
  obtain ⟨C, hC, hb⟩ := dyadic_chart_bound (by decide : 0 < 3) P
    (by
      intro _ _ hle _ hp
      exact ⟨fun x hx =>
        { hp.1 x hx with small := fun i => ((hp.1 x hx).small i).trans hle }, hp.2⟩)
    hf hk he
  exact ⟨C, hC, fun B hB s hcs hinj => hb B hB s ⟨hcs, hinj⟩⟩

end TruthMines.Results.CubicSurfaces
