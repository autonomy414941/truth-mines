module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.FanoThreefold43Manin.Torsor
public import TruthMines.Results.FanoThreefold43Manin.PeyreConstant

/-!
# Smooth Split Square Fiber Lower Bound on Principal Zariski-Open Subsets

This module establishes the thin split-fiber lower bound used in `fano43_zariski_open_peyre_excess`
for smooth Fano threefold **No. 4-3** (`X = Bl_C((ℙ¹_ℚ)³)`):

1. **Off-`E_C` rational perturbation and smooth split square fiber selection**:
   For every subset `U ⊆ X(ℚ)` containing a non-empty principal projective open
   (`ContainsNonemptyZariskiOpen U`), `exists_split_square_fiber_nonvanishing` selects an integer
   `a ≥ 1` such that `U \ E_C` meets the smooth split square fiber `S_{[a² : 1]}`
   (`[a² : 1] ∉ {[1 : 0], [0 : 1]}`) in a non-empty open locus where the specialized anticanonical
   hypersurface polynomial is nonzero.
2. **Globally injective `6`-parameter toric family on `(S_{[a² : 1]} \ E_C)(ℚ) ∩ U`**:
   `thin_split_fiber_zariski_open_lower_bound` constructs an injective family of rational points off
   the accumulating `-K_X`-lines on that single selected smooth split fiber `S_{[a² : 1]}`,
   producing eventually `≥ 2 c_U B (log B)³` (`c_U > 0`) thin points of anticanonical height `≤ B`
   inside `{ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }`.

(Companion upper bounds live in dedicated modules: `ZariskiComplement.lean` proves the
`O_U(B (log B)² (log log B)²)` bound `thinComplement_zariskiClosed_le` on `(X(ℚ) \ InThinLST) \ U`;
square fibers `IsSquare (z₀ z₁)` belong to `InThinLST` and are excluded from `openTriplesFinset B` in
`Torsor.lean`; `SmallZSlab.lean` proves the non-square fourth-power cutoff `MaxNorm2 z ≤ (log B)⁴`
in `card_small_z_openTriples_le`; and `LatticeShaving.lean` proves the folded extended non-square
cutoff `MaxNorm2 z ≤ Z_cut B` in `card_small_z_cut_folded_le`.)
-/

open Filter
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

/-! ### Section 1: Off-`E_C` Perturbation and Split Square Fiber Non-Vanishing -/

private lemma eval_aeval_poly {σ : Type*} (f : σ → Polynomial ℚ) (G : MvPolynomial σ ℚ) (t : ℚ) :
    Polynomial.eval t (MvPolynomial.aeval f G) =
      MvPolynomial.eval (fun i => Polynomial.eval t (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma exists_nat_eval_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0)
    {φ : ℕ → ℚ} (hφ : Set.InjOn φ (Set.Ici 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ Polynomial.eval (φ k) p ≠ 0 := by
  let I : Finset ℕ := Finset.Icc 1 (p.natDegree + 1)
  have hI_inj : Set.InjOn φ (I : Set ℕ) :=
    hφ.mono (fun k hk => by
      have hk' : 1 ≤ k ∧ k ≤ p.natDegree + 1 := Finset.mem_Icc.mp hk
      exact hk'.1)
  have hcard_img : (I.image φ).card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hI_inj]
    simp [I]
  have hcard_roots : p.roots.toFinset.card < (I.image φ).card := by
    rw [hcard_img]
    exact Nat.lt_succ_of_le ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  obtain ⟨q, hq_mem, hq_not_root⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_roots
  obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hq_mem
  refine ⟨k, (Finset.mem_Icc.mp hk_mem).1, ?_⟩
  intro hev0
  apply hq_not_root
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact hev0

/-- Polynomial section evaluator `Fin 20 → Polynomial ℚ` along a rational polynomial curve
`(x(t), y(t), z(t), u(t))`. -/
private def polySection20 (x y z u : Polynomial ℚ × Polynomial ℚ) (i : Fin 20) : Polynomial ℚ :=
  match i.val with
  | 0  => u.1 * x.1 * y.1 * z.1 ^ 2
  | 1  => u.1 * x.1 * y.1 * z.1 * z.2
  | 2  => u.1 * x.1 * y.1 * z.2 ^ 2
  | 3  => u.1 * x.1 * y.2 * z.1 ^ 2
  | 4  => u.1 * x.1 * y.2 * z.1 * z.2
  | 5  => u.1 * x.1 * y.2 * z.2 ^ 2
  | 6  => u.1 * x.2 * y.1 * z.1 ^ 2
  | 7  => u.1 * x.2 * y.1 * z.1 * z.2
  | 8  => u.1 * x.2 * y.1 * z.2 ^ 2
  | 9  => u.1 * x.2 * y.2 * z.1 ^ 2
  | 10 => u.1 * x.2 * y.2 * z.1 * z.2
  | 11 => u.1 * x.2 * y.2 * z.2 ^ 2
  | 12 => u.2 * x.1 * y.1 * z.1
  | 13 => u.2 * x.1 * y.1 * z.2
  | 14 => u.2 * x.1 * y.2 * z.1
  | 15 => u.2 * x.1 * y.2 * z.2
  | 16 => u.2 * x.2 * y.1 * z.1
  | 17 => u.2 * x.2 * y.1 * z.2
  | 18 => u.2 * x.2 * y.2 * z.1
  | _  => u.2 * x.2 * y.2 * z.2

private lemma eval_polySection20_eq (x y z u : Polynomial ℚ × Polynomial ℚ) (t : ℚ)
    (c : Fano43Coord)
    (hx : (x.1.eval t, x.2.eval t) = c.x)
    (hy : (y.1.eval t, y.2.eval t) = c.y)
    (hz : (z.1.eval t, z.2.eval t) = c.z)
    (hu : (u.1.eval t, u.2.eval t) = c.u)
    (i : Fin 20) :
    (polySection20 x y z u i).eval t = anticanonicalSection20 c i := by
  have hx1 : x.1.eval t = c.x.1 := congrArg Prod.fst hx
  have hx2 : x.2.eval t = c.x.2 := congrArg Prod.snd hx
  have hy1 : y.1.eval t = c.y.1 := congrArg Prod.fst hy
  have hy2 : y.2.eval t = c.y.2 := congrArg Prod.snd hy
  have hz1 : z.1.eval t = c.z.1 := congrArg Prod.fst hz
  have hz2 : z.2.eval t = c.z.2 := congrArg Prod.snd hz
  have hu1 : u.1.eval t = c.u.1 := congrArg Prod.fst hu
  have hu2 : u.2.eval t = c.u.2 := congrArg Prod.snd hu
  fin_cases i <;>
    (dsimp [polySection20, anticanonicalSection20];
     simp only [Polynomial.eval_mul, Polynomial.eval_pow,
       hx1, hx2, hy1, hy2, hz1, hz2, hu1, hu2])

/-- Every non-empty `basicProjectiveOpen G deg hG` contains a point off `{F₁(x, y) = 0}` (and in
particular off the exceptional divisor `E_C`). -/
private lemma exists_coord_F1_ne_zero {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) {P₀ : Fano43Point} (hP₀ : P₀ ∈ basicProjectiveOpen G deg hG) :
    ∃ x y z : ℚ × ℚ,
      ∃ (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hz : z ≠ (0, 0)) (hF1 : F1Rat x y ≠ 0),
        MvPolynomial.eval
          (anticanonicalSection20
            ⟨x, y, z, (F1Rat x y, F2Rat x y z), hx, hy, hz,
              fun h => hF1 (congrArg Prod.fst h), mul_comm _ _⟩) G ≠ 0 := by
  obtain ⟨c₀, rfl⟩ := Quotient.exists_rep P₀
  change MvPolynomial.eval (anticanonicalSection20 c₀) G ≠ 0 at hP₀
  by_cases hF1 : F1Rat c₀.x c₀.y ≠ 0
  · have hu1 : c₀.u.1 ≠ 0 := by
      intro h0
      have h2 : c₀.u.2 * F1Rat c₀.x c₀.y = 0 := by rw [← c₀.koszul, h0, zero_mul]
      have hu2 : c₀.u.2 = 0 := (mul_eq_zero.mp h2).resolve_right hF1
      exact c₀.hu (Prod.ext h0 hu2)
    let mu : ℚˣ := Units.mk0 (F1Rat c₀.x c₀.y / c₀.u.1) (div_ne_zero hF1 hu1)
    let c₁ : Fano43Coord :=
      ⟨c₀.x, c₀.y, c₀.z, (F1Rat c₀.x c₀.y, F2Rat c₀.x c₀.y c₀.z),
        c₀.hx, c₀.hy, c₀.hz, fun h => hF1 (congrArg Prod.fst h), mul_comm _ _⟩
    have hrel : Fano43Rel c₀ c₁ := by
      refine ⟨1, 1, 1, mu, by ext <;> simp [c₁], by ext <;> simp [c₁],
        by ext <;> simp [c₁], ?_⟩
      ext
      · dsimp [c₁, mu]; field_simp [hu1]
      · dsimp [c₁, mu]
        have hk := c₀.koszul
        field_simp [hu1]
        linarith
    exact ⟨c₀.x, c₀.y, c₀.z, c₀.hx, c₀.hy, c₀.hz, hF1,
      (eval_homogeneous_anticanonical_ne_zero_congr hG hrel).mp hP₀⟩
  · push Not at hF1
    by_cases hF2 : F2Rat c₀.x c₀.y c₀.z ≠ 0
    · have hu1 : c₀.u.1 = 0 := by
        have hk := c₀.koszul
        rw [hF1, mul_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_right hF2
      have hu2 : c₀.u.2 ≠ 0 := fun h2 => c₀.hu (Prod.ext hu1 h2)
      let mu : ℚˣ := Units.mk0 (F2Rat c₀.x c₀.y c₀.z / c₀.u.2) (div_ne_zero hF2 hu2)
      let c₀' : Fano43Coord :=
        ⟨c₀.x, c₀.y, c₀.z, (0, F2Rat c₀.x c₀.y c₀.z),
          c₀.hx, c₀.hy, c₀.hz, fun h => hF2 (congrArg Prod.snd h), by simp [hF1]⟩
      have hrel0 : Fano43Rel c₀ c₀' := by
        refine ⟨1, 1, 1, mu, by ext <;> simp [c₀'], by ext <;> simp [c₀'],
          by ext <;> simp [c₀'], ?_⟩
        ext
        · dsimp [c₀', mu]; simp [hu1]
        · dsimp [c₀', mu]; field_simp [hu2]
      have hev0 : MvPolynomial.eval (anticanonicalSection20 c₀') G ≠ 0 :=
        (eval_homogeneous_anticanonical_ne_zero_congr hG hrel0).mp hP₀
      let px : Polynomial ℚ × Polynomial ℚ := (Polynomial.C c₀.x.1, Polynomial.C c₀.x.2)
      let py : Polynomial ℚ × Polynomial ℚ :=
        (Polynomial.C c₀.y.1 - Polynomial.X * Polynomial.C c₀.x.2,
         Polynomial.C c₀.y.2 + Polynomial.X * Polynomial.C c₀.x.1)
      let pz : Polynomial ℚ × Polynomial ℚ := (Polynomial.C c₀.z.1, Polynomial.C c₀.z.2)
      let pu : Polynomial ℚ × Polynomial ℚ :=
        (px.1 * py.2 - px.2 * py.1, px.1 * py.1 * pz.2 - px.2 * py.2 * pz.1)
      let P : Polynomial ℚ := MvPolynomial.aeval (polySection20 px py pz pu) G
      have hP0 : P.eval 0 ≠ 0 := by
        rw [eval_aeval_poly]
        have hF1_raw : c₀.x.1 * c₀.y.2 - c₀.x.2 * c₀.y.1 = 0 := hF1
        have hsec : (fun i => (polySection20 px py pz pu i).eval 0) = anticanonicalSection20 c₀' := by
          ext i
          exact eval_polySection20_eq px py pz pu 0 c₀'
            (by ext <;> simp [c₀', px])
            (by ext <;> simp [c₀', py])
            (by ext <;> simp [c₀', pz])
            (by ext <;> simp [c₀', pu, px, py, pz, F2Rat, hF1_raw]) i
        rwa [hsec]
      have hP_ne : P ≠ 0 := fun h => hP0 (by simp [h])
      have hinj : Set.InjOn (fun k : ℕ => (k : ℚ)) (Set.Ici 1) :=
        fun _ _ _ _ h => Nat.cast_injective h
      obtain ⟨k, hk1, hPk⟩ := exists_nat_eval_ne_zero hP_ne hinj
      let t : ℚ := (k : ℚ)
      have ht_pos : 0 < t := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < c₀.x.1 ^ 2 + c₀.x.2 ^ 2 := by
        by_cases hx1 : c₀.x.1 = 0
        · have hx2 : c₀.x.2 ≠ 0 := fun h2 => c₀.hx (Prod.ext hx1 h2)
          positivity
        · positivity
      let yt : ℚ × ℚ := (c₀.y.1 - t * c₀.x.2, c₀.y.2 + t * c₀.x.1)
      have hF1_t : F1Rat c₀.x yt ≠ 0 := by
        have hid : F1Rat c₀.x yt = F1Rat c₀.x c₀.y + t * (c₀.x.1 ^ 2 + c₀.x.2 ^ 2) := by
          dsimp [F1Rat, yt]; ring
        rw [hid, hF1, zero_add]
        exact mul_ne_zero ht_pos.ne' hsq_pos.ne'
      have hyt_ne : yt ≠ (0, 0) := by
        intro h0; apply hF1_t; simp [F1Rat, h0]
      let c_yt : Fano43Coord :=
        ⟨c₀.x, yt, c₀.z, (F1Rat c₀.x yt, F2Rat c₀.x yt c₀.z),
          c₀.hx, hyt_ne, c₀.hz, fun h => hF1_t (congrArg Prod.fst h), mul_comm _ _⟩
      refine ⟨c₀.x, yt, c₀.z, c₀.hx, hyt_ne, c₀.hz, hF1_t, ?_⟩
      have hsec : (fun i => (polySection20 px py pz pu i).eval t) = anticanonicalSection20 c_yt := by
        ext i
        exact eval_polySection20_eq px py pz pu t c_yt
          (by ext <;> simp [c_yt, px])
          (by ext <;> (simp [c_yt, py, yt]; ring))
          (by ext <;> simp [c_yt, pz])
          (by ext <;> (simp [c_yt, pu, px, py, pz, yt, F1Rat, F2Rat]; ring)) i
      rwa [eval_aeval_poly, hsec] at hPk
    · push Not at hF2
      -- Exceptional divisor case `c₀ ∈ E_C`: normalize `(x, y, z) = ((s, r), (s, r), (s², r²))`
      let s : ℚ := c₀.x.1
      let r : ℚ := c₀.x.2
      have hsr_prop : ∃ ly lz : ℚˣ,
          c₀.y = ((ly : ℚ) * s, (ly : ℚ) * r) ∧
          c₀.z = ((lz : ℚ) * s ^ 2, (lz : ℚ) * r ^ 2) := by
        by_cases hs : s ≠ 0
        · have hy2 : c₀.y.2 = (r / s) * c₀.y.1 := by
            have h1 : s * c₀.y.2 - r * c₀.y.1 = 0 := hF1
            field_simp [hs]; linarith
          have hy1_ne : c₀.y.1 ≠ 0 := fun h0 => c₀.hy (Prod.ext h0 (by simp [hy2, h0]))
          let ly : ℚˣ := Units.mk0 (c₀.y.1 / s) (div_ne_zero hy1_ne hs)
          have hy_eq : c₀.y = ((ly : ℚ) * s, (ly : ℚ) * r) := by
            ext
            · dsimp [ly]; exact (div_mul_cancel₀ _ hs).symm
            · dsimp [ly]; rw [hy2]; field_simp [hs]
          have hz_eq0 : (ly : ℚ) * (s ^ 2 * c₀.z.2 - r ^ 2 * c₀.z.1) = 0 := by
            have h2 : F2Rat c₀.x c₀.y c₀.z = 0 := hF2
            dsimp [F2Rat] at h2
            rw [congrArg Prod.fst hy_eq, congrArg Prod.snd hy_eq] at h2
            change s * ((ly : ℚ) * s) * c₀.z.2 - r * ((ly : ℚ) * r) * c₀.z.1 = 0 at h2
            linarith
          have hz2 : c₀.z.2 = (r ^ 2 / s ^ 2) * c₀.z.1 := by
            have hsub : s ^ 2 * c₀.z.2 - r ^ 2 * c₀.z.1 = 0 :=
              (mul_eq_zero.mp hz_eq0).resolve_left (Units.ne_zero ly)
            have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
            field_simp [hs2]; linarith
          have hz1_ne : c₀.z.1 ≠ 0 := fun h0 => c₀.hz (Prod.ext h0 (by simp [hz2, h0]))
          let lz : ℚˣ := Units.mk0 (c₀.z.1 / s ^ 2) (div_ne_zero hz1_ne (pow_ne_zero 2 hs))
          have hz_eq : c₀.z = ((lz : ℚ) * s ^ 2, (lz : ℚ) * r ^ 2) := by
            ext
            · dsimp [lz]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hs)).symm
            · dsimp [lz]; rw [hz2]; field_simp [pow_ne_zero 2 hs]
          exact ⟨ly, lz, hy_eq, hz_eq⟩
        · push Not at hs
          have hr : r ≠ 0 := fun h0 => c₀.hx (Prod.ext hs h0)
          have hy1 : c₀.y.1 = 0 := by
            have h1 : s * c₀.y.2 - r * c₀.y.1 = 0 := hF1
            rw [hs, zero_mul, zero_sub, neg_eq_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left hr
          have hy2_ne : c₀.y.2 ≠ 0 := fun h0 => c₀.hy (Prod.ext hy1 h0)
          let ly : ℚˣ := Units.mk0 (c₀.y.2 / r) (div_ne_zero hy2_ne hr)
          have hy_eq : c₀.y = ((ly : ℚ) * s, (ly : ℚ) * r) := by
            ext
            · simp [hy1, hs]
            · dsimp [ly]; exact (div_mul_cancel₀ _ hr).symm
          have hz1 : c₀.z.1 = 0 := by
            have h2 : F2Rat c₀.x c₀.y c₀.z = 0 := hF2
            dsimp [F2Rat] at h2
            change s * c₀.y.1 * c₀.z.2 - r * c₀.y.2 * c₀.z.1 = 0 at h2
            rw [hs, zero_mul, zero_mul, zero_sub, neg_eq_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hr hy2_ne)
          have hz2_ne : c₀.z.2 ≠ 0 := fun h0 => c₀.hz (Prod.ext hz1 h0)
          let lz : ℚˣ := Units.mk0 (c₀.z.2 / r ^ 2) (div_ne_zero hz2_ne (pow_ne_zero 2 hr))
          have hz_eq : c₀.z = ((lz : ℚ) * s ^ 2, (lz : ℚ) * r ^ 2) := by
            ext
            · simp [hz1, hs]
            · dsimp [lz]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hr)).symm
          exact ⟨ly, lz, hy_eq, hz_eq⟩
      obtain ⟨ly, lz, hy_eq, hz_eq⟩ := hsr_prop
      let u0 : ℚ := (lz : ℚ) * c₀.u.1
      let u1 : ℚ := c₀.u.2
      have hu_norm_ne : (u0, u1) ≠ (0, 0) := by
        intro h0
        have h01 : u0 = 0 := congrArg Prod.fst h0
        have hc2 : c₀.u.2 = 0 := congrArg Prod.snd h0
        have hc1 : c₀.u.1 = 0 := (mul_eq_zero.mp h01).resolve_left (Units.ne_zero lz)
        exact c₀.hu (Prod.ext hc1 hc2)
      have hsz_ne : (s ^ 2, r ^ 2) ≠ (0, 0) := by
        intro h0
        have hs0 : s = 0 := sq_eq_zero_iff.mp (congrArg Prod.fst h0)
        have hr0 : r = 0 := sq_eq_zero_iff.mp (congrArg Prod.snd h0)
        exact c₀.hx (Prod.ext hs0 hr0)
      let c_ec : Fano43Coord :=
        ⟨(s, r), (s, r), (s ^ 2, r ^ 2), (u0, u1), c₀.hx, c₀.hx, hsz_ne, hu_norm_ne, by
          dsimp [F1Rat, F2Rat]; ring⟩
      have hrel_ec : Fano43Rel c_ec c₀ := by
        refine ⟨1, ly, lz, (ly * lz)⁻¹, by ext <;> simp [c_ec, s, r], hy_eq, hz_eq, ?_⟩
        have hly : (ly : ℚ) ≠ 0 := Units.ne_zero ly
        have hlz : (lz : ℚ) ≠ 0 := Units.ne_zero lz
        ext
        · dsimp [c_ec, u0]
          simp only [Units.val_inv_eq_inv_val, Units.val_mul]
          field_simp [hly, hlz]
        · dsimp [c_ec, u1]
          simp only [Units.val_inv_eq_inv_val, Units.val_mul]
          field_simp [hly, hlz]
      have hev_ec : MvPolynomial.eval (anticanonicalSection20 c_ec) G ≠ 0 :=
        (eval_homogeneous_anticanonical_ne_zero_congr hG hrel_ec).mpr hP₀
      -- Polynomial perturbation off `E_C` tangent to `(u0, u1)` at `t = 0`
      let Cs2 : Polynomial ℚ := Polynomial.C (s ^ 2 + r ^ 2)
      let Cs4 : Polynomial ℚ := Polynomial.C (s ^ 4 + r ^ 4)
      let pu0 : Polynomial ℚ := Polynomial.C u0 + Polynomial.X
      let pA : Polynomial ℚ := Cs4 * pu0
      let pW : Polynomial ℚ := Cs2 * (Polynomial.C u1 + Polynomial.C (r * s) * pu0)
      let px : Polynomial ℚ × Polynomial ℚ := (Polynomial.C s, Polynomial.C r)
      let py : Polynomial ℚ × Polynomial ℚ :=
        (Polynomial.C s - Polynomial.X * Polynomial.C r * pA,
         Polynomial.C r + Polynomial.X * Polynomial.C s * pA)
      let pz : Polynomial ℚ × Polynomial ℚ :=
        (Polynomial.C (s ^ 2) - Polynomial.X * Polynomial.C (r ^ 2) * pW,
         Polynomial.C (r ^ 2) + Polynomial.X * Polynomial.C (s ^ 2) * pW)
      let pu1 : Polynomial ℚ :=
        Polynomial.C u1 +
          Polynomial.X * Polynomial.C (r * s * (r ^ 2 - s ^ 2)) * pu0 *
            (Polynomial.C u1 + Polynomial.C (r * s) * pu0)
      let pu : Polynomial ℚ × Polynomial ℚ := (pu0, pu1)
      let P : Polynomial ℚ := MvPolynomial.aeval (polySection20 px py pz pu) G
      have hP0 : P.eval 0 ≠ 0 := by
        rw [eval_aeval_poly]
        have hsec : (fun i => (polySection20 px py pz pu i).eval 0) = anticanonicalSection20 c_ec := by
          ext i
          exact eval_polySection20_eq px py pz pu 0 c_ec
            (by ext <;> simp [c_ec, px])
            (by ext <;> simp [c_ec, py])
            (by ext <;> simp [c_ec, pz])
            (by ext <;> simp [c_ec, pu, pu0, pu1]) i
        rwa [hsec]
      have hP_ne : P ≠ 0 := fun h => hP0 (by simp [h])
      let φ : ℕ → ℚ := fun k => (k : ℚ) + |u0| + 1
      have hφ_inj : Set.InjOn φ (Set.Ici 1) := by
        intro k₁ _ k₂ _ h
        dsimp [φ] at h
        have hq : (k₁ : ℚ) = (k₂ : ℚ) := by linarith
        exact Nat.cast_injective hq
      obtain ⟨k, hk1, hPk⟩ := exists_nat_eval_ne_zero hP_ne hφ_inj
      let t : ℚ := φ k
      have ht_pos : 0 < t := by
        dsimp [t, φ]
        have : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
        linarith [abs_nonneg u0]
      have hut_pos : 0 < u0 + t := by
        dsimp [t, φ]
        have : -|u0| ≤ u0 := neg_abs_le u0
        have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
        linarith
      have hs2_pos : 0 < s ^ 2 + r ^ 2 := by
        by_cases hs0 : s = 0
        · have hr0 : r ≠ 0 := fun h0 => c₀.hx (Prod.ext hs0 h0)
          positivity
        · positivity
      have hs4_pos : 0 < s ^ 4 + r ^ 4 := by
        by_cases hs0 : s = 0
        · have hr0 : r ≠ 0 := fun h0 => c₀.hx (Prod.ext hs0 h0)
          positivity
        · positivity
      let xt : ℚ × ℚ := (px.1.eval t, px.2.eval t)
      let yt : ℚ × ℚ := (py.1.eval t, py.2.eval t)
      let zt : ℚ × ℚ := (pz.1.eval t, pz.2.eval t)
      let scale_t : ℚ := t * (s ^ 2 + r ^ 2) * (s ^ 4 + r ^ 4)
      have hscale_pos : 0 < scale_t := mul_pos (mul_pos ht_pos hs2_pos) hs4_pos
      have hF1_eq : F1Rat xt yt = scale_t * pu0.eval t := by
        dsimp [F1Rat, xt, yt, px, py, pA, Cs4, pu0, scale_t]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hF2_eq : F2Rat xt yt zt = scale_t * pu1.eval t := by
        dsimp [F2Rat, xt, yt, zt, px, py, pz, pA, pW, Cs2, Cs4, pu0, pu1, scale_t]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        ring
      have hpu0_eval : pu0.eval t = u0 + t := by
        dsimp [pu0]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      have hF1_ne : F1Rat xt yt ≠ 0 := by
        rw [hF1_eq, hpu0_eval]
        exact mul_ne_zero hscale_pos.ne' hut_pos.ne'
      have hxt_ne : xt ≠ (0, 0) := by
        intro h0
        have hs0 : s = 0 := by simpa [xt, px] using congrArg Prod.fst h0
        have hr0 : r = 0 := by simpa [xt, px] using congrArg Prod.snd h0
        exact c₀.hx (Prod.ext hs0 hr0)
      have hyt_ne : yt ≠ (0, 0) := fun h0 => hF1_ne (by simp [F1Rat, h0])
      have hzt_ne : zt ≠ (0, 0) := by
        intro h0
        have hz10 : zt.1 = 0 := congrArg Prod.fst h0
        have hz20 : zt.2 = 0 := congrArg Prod.snd h0
        have hid : s ^ 2 * zt.1 + r ^ 2 * zt.2 = s ^ 4 + r ^ 4 := by
          dsimp [zt, pz, pW, Cs2, pu0]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          ring
        rw [hz10, hz20, mul_zero, mul_zero, add_zero] at hid
        exact hs4_pos.ne' hid.symm
      have hput_ne : (pu0.eval t, pu1.eval t) ≠ (0, 0) := by
        intro h0
        have h1 : pu0.eval t = 0 := congrArg Prod.fst h0
        linarith [hut_pos, hpu0_eval]
      have hkosz_t : pu0.eval t * F2Rat xt yt zt = pu1.eval t * F1Rat xt yt := by
        rw [hF1_eq, hF2_eq]; ring
      let c_t : Fano43Coord := ⟨xt, yt, zt, (pu0.eval t, pu1.eval t),
        hxt_ne, hyt_ne, hzt_ne, hput_ne, hkosz_t⟩
      have hev_ct : MvPolynomial.eval (anticanonicalSection20 c_t) G ≠ 0 := by
        have hsec : (fun i => (polySection20 px py pz pu i).eval t) = anticanonicalSection20 c_t := by
          ext i
          exact eval_polySection20_eq px py pz pu t c_t rfl rfl rfl rfl i
        rwa [eval_aeval_poly, hsec] at hPk
      let c_std : Fano43Coord :=
        ⟨xt, yt, zt, (F1Rat xt yt, F2Rat xt yt zt),
          hxt_ne, hyt_ne, hzt_ne, fun h => hF1_ne (congrArg Prod.fst h), mul_comm _ _⟩
      have hrel_std : Fano43Rel c_t c_std := by
        refine ⟨1, 1, 1, Units.mk0 scale_t hscale_pos.ne',
          by ext <;> simp [c_t, c_std], by ext <;> simp [c_t, c_std],
          by ext <;> simp [c_t, c_std], ?_⟩
        ext
        · dsimp [c_t, c_std]; simp [hF1_eq]
        · dsimp [c_t, c_std]; simp [hF2_eq]
      exact ⟨xt, yt, zt, hxt_ne, hyt_ne, hzt_ne, hF1_ne,
        (eval_homogeneous_anticanonical_ne_zero_congr hG hrel_std).mp hev_ct⟩

/-- Every non-empty `basicProjectiveOpen G deg hG` meets a split square fiber `S_{[a² : 1]}`
(`a ≥ 1`) at an integer point `(x_star, y_star)` with `F₁(x_star, y_star) ≠ 0`. -/
theorem exists_split_square_fiber_nonvanishing {G : MvPolynomial (Fin 20) ℚ} {deg : ℕ}
    (hG : G.IsHomogeneous deg) {P₀ : Fano43Point} (hP₀ : P₀ ∈ basicProjectiveOpen G deg hG) :
    ∃ (a : ℕ) (x_star y_star : ℤ × ℤ),
      1 ≤ a ∧ F1Int x_star y_star ≠ 0 ∧
      MvPolynomial.eval
        (fun i : Fin 20 =>
          (intSection20 x_star y_star ((a : ℤ) ^ 2, 1)
            (F1Int x_star y_star, F2Int x_star y_star ((a : ℤ) ^ 2, 1)) i : ℚ)) G ≠ 0 := by
  obtain ⟨xr, yr, zr, hxr, hyr, hzr, hF1r, hevr⟩ := exists_coord_F1_ne_zero hG hP₀
  obtain ⟨xs, lx, hxs_can, hxr_eq⟩ := exists_canon2_of_ne_zero hxr
  obtain ⟨ys, ly, hys_can, hyr_eq⟩ := exists_canon2_of_ne_zero hyr
  let xs_q : ℚ × ℚ := ((xs.1 : ℚ), (xs.2 : ℚ))
  let ys_q : ℚ × ℚ := ((ys.1 : ℚ), (ys.2 : ℚ))
  have hF1_xs : F1Rat xs_q ys_q ≠ 0 := by
    intro h0
    apply hF1r
    rw [hxr_eq, hyr_eq]
    dsimp [F1Rat, xs_q, ys_q] at h0 ⊢
    have : (lx : ℚ) * (xs.1 : ℚ) * ((ly : ℚ) * (ys.2 : ℚ)) -
        (lx : ℚ) * (xs.2 : ℚ) * ((ly : ℚ) * (ys.1 : ℚ)) =
        (lx : ℚ) * (ly : ℚ) * ((xs.1 : ℚ) * (ys.2 : ℚ) - (xs.2 : ℚ) * (ys.1 : ℚ)) := by ring
    rw [this, h0, mul_zero]
  have hF1_int : F1Int xs ys ≠ 0 := by
    intro h0
    apply hF1_xs
    have hc := F1Int_cast xs ys
    rw [h0, Int.cast_zero] at hc
    exact hc.symm
  let c_r : Fano43Coord :=
    ⟨xr, yr, zr, (F1Rat xr yr, F2Rat xr yr zr), hxr, hyr, hzr,
      fun h => hF1r (congrArg Prod.fst h), mul_comm _ _⟩
  let c_int_xy : Fano43Coord :=
    ⟨xs_q, ys_q, zr, (F1Rat xs_q ys_q, F2Rat xs_q ys_q zr),
      hxs_can.cast_ne_zero, hys_can.cast_ne_zero, hzr,
      fun h => hF1_xs (congrArg Prod.fst h), mul_comm _ _⟩
  have hrel_xy : Fano43Rel c_int_xy c_r := by
    refine ⟨lx, ly, 1, 1, hxr_eq, hyr_eq, by ext <;> simp [c_r, c_int_xy], ?_⟩
    ext
    · dsimp [c_r, c_int_xy, xs_q, ys_q, F1Rat]
      rw [congrArg Prod.fst hxr_eq, congrArg Prod.snd hxr_eq,
        congrArg Prod.fst hyr_eq, congrArg Prod.snd hyr_eq]
      dsimp; ring
    · dsimp [c_r, c_int_xy, xs_q, ys_q, F2Rat]
      rw [congrArg Prod.fst hxr_eq, congrArg Prod.snd hxr_eq,
        congrArg Prod.fst hyr_eq, congrArg Prod.snd hyr_eq]
      dsimp; ring
  have hev_xy : MvPolynomial.eval (anticanonicalSection20 c_int_xy) G ≠ 0 :=
    (eval_homogeneous_anticanonical_ne_zero_congr hG hrel_xy).mpr hevr
  -- Ensure `z.2 ≠ 0`
  have hex_z2_ne : ∃ (zr' : ℚ × ℚ) (hz' : zr' ≠ (0, 0)), zr'.2 ≠ 0 ∧
      MvPolynomial.eval
        (anticanonicalSection20
          ⟨xs_q, ys_q, zr', (F1Rat xs_q ys_q, F2Rat xs_q ys_q zr'),
            hxs_can.cast_ne_zero, hys_can.cast_ne_zero, hz',
            fun h => hF1_xs (congrArg Prod.fst h), mul_comm _ _⟩) G ≠ 0 := by
    by_cases hz2 : zr.2 ≠ 0
    · exact ⟨zr, hzr, hz2, hev_xy⟩
    · push Not at hz2
      have hz1 : zr.1 ≠ 0 := fun h0 => hzr (Prod.ext h0 hz2)
      let px : Polynomial ℚ × Polynomial ℚ := (Polynomial.C xs_q.1, Polynomial.C xs_q.2)
      let py : Polynomial ℚ × Polynomial ℚ := (Polynomial.C ys_q.1, Polynomial.C ys_q.2)
      let pz : Polynomial ℚ × Polynomial ℚ := (Polynomial.C zr.1, Polynomial.X)
      let pu : Polynomial ℚ × Polynomial ℚ :=
        (px.1 * py.2 - px.2 * py.1, px.1 * py.1 * pz.2 - px.2 * py.2 * pz.1)
      let Pz : Polynomial ℚ := MvPolynomial.aeval (polySection20 px py pz pu) G
      have hPz0 : Pz.eval 0 ≠ 0 := by
        rw [eval_aeval_poly]
        have hsec : (fun i => (polySection20 px py pz pu i).eval 0) =
            anticanonicalSection20 c_int_xy := by
          ext i
          exact eval_polySection20_eq px py pz pu 0 c_int_xy
            (by ext <;> simp [c_int_xy, px])
            (by ext <;> simp [c_int_xy, py])
            (by ext <;> simp [c_int_xy, pz, hz2])
            (by ext <;> simp [c_int_xy, pu, px, py, pz, F1Rat, F2Rat, hz2]) i
        rwa [hsec]
      have hPz_ne : Pz ≠ 0 := fun h => hPz0 (by simp [h])
      obtain ⟨k, hk1, hPzk⟩ := exists_nat_eval_ne_zero hPz_ne
        (fun _ _ _ _ h => Nat.cast_injective h)
      let t : ℚ := (k : ℚ)
      have ht_ne : t ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzt_ne : (zr.1, t) ≠ (0, 0) := fun h => ht_ne (congrArg Prod.snd h)
      let c_zt : Fano43Coord :=
        ⟨xs_q, ys_q, (zr.1, t), (F1Rat xs_q ys_q, F2Rat xs_q ys_q (zr.1, t)),
          hxs_can.cast_ne_zero, hys_can.cast_ne_zero, hzt_ne,
          fun h => hF1_xs (congrArg Prod.fst h), mul_comm _ _⟩
      refine ⟨(zr.1, t), hzt_ne, ht_ne, ?_⟩
      have hsec : (fun i => (polySection20 px py pz pu i).eval t) =
          anticanonicalSection20 c_zt := by
        ext i
        exact eval_polySection20_eq px py pz pu t c_zt
          (by ext <;> simp [c_zt, px])
          (by ext <;> simp [c_zt, py])
          (by ext <;> simp [c_zt, pz])
          (by ext <;> simp [c_zt, pu, px, py, pz, F1Rat, F2Rat]) i
      rwa [eval_aeval_poly, hsec] at hPzk
  obtain ⟨zr', hzr', hz2_ne, hev_z'⟩ := hex_z2_ne
  -- Rescale `zr'` to `(w₀, 1)` where `w₀ = zr'.1 / zr'.2`
  let w0 : ℚ := zr'.1 / zr'.2
  have hw0_ne : (w0, (1 : ℚ)) ≠ (0, 0) := fun h => one_ne_zero (congrArg Prod.snd h)
  let c_z' : Fano43Coord :=
    ⟨xs_q, ys_q, zr', (F1Rat xs_q ys_q, F2Rat xs_q ys_q zr'),
      hxs_can.cast_ne_zero, hys_can.cast_ne_zero, hzr',
      fun h => hF1_xs (congrArg Prod.fst h), mul_comm _ _⟩
  let c_w0 : Fano43Coord :=
    ⟨xs_q, ys_q, (w0, 1), (F1Rat xs_q ys_q, F2Rat xs_q ys_q (w0, 1)),
      hxs_can.cast_ne_zero, hys_can.cast_ne_zero, hw0_ne,
      fun h => hF1_xs (congrArg Prod.fst h), mul_comm _ _⟩
  have hrel_w0 : Fano43Rel c_w0 c_z' := by
    refine ⟨1, 1, Units.mk0 zr'.2 hz2_ne, 1,
      by ext <;> simp [c_w0, c_z'], by ext <;> simp [c_w0, c_z'], ?_, ?_⟩
    · ext
      · dsimp [c_w0, c_z', w0]; exact (mul_div_cancel₀ _ hz2_ne).symm
      · dsimp [c_w0, c_z']; ring
    · ext
      · dsimp [c_w0, c_z']; ring
      · dsimp [c_w0, c_z', F2Rat, w0]; field_simp [hz2_ne]
  have hev_w0 : MvPolynomial.eval (anticanonicalSection20 c_w0) G ≠ 0 :=
    (eval_homogeneous_anticanonical_ne_zero_congr hG hrel_w0).mpr hev_z'
  -- Univariate polynomial `P_lin(w) := eval (section(xs, ys, (w, 1))) G` is nonzero since `P_lin(w₀) ≠ 0`
  let px : Polynomial ℚ × Polynomial ℚ := (Polynomial.C xs_q.1, Polynomial.C xs_q.2)
  let py : Polynomial ℚ × Polynomial ℚ := (Polynomial.C ys_q.1, Polynomial.C ys_q.2)
  let pz : Polynomial ℚ × Polynomial ℚ := (Polynomial.X, Polynomial.C 1)
  let pu : Polynomial ℚ × Polynomial ℚ :=
    (px.1 * py.2 - px.2 * py.1, px.1 * py.1 * pz.2 - px.2 * py.2 * pz.1)
  let Plin : Polynomial ℚ := MvPolynomial.aeval (polySection20 px py pz pu) G
  have hPlin_w0 : Plin.eval w0 ≠ 0 := by
    rw [eval_aeval_poly]
    have hsec : (fun i => (polySection20 px py pz pu i).eval w0) = anticanonicalSection20 c_w0 := by
      ext i
      exact eval_polySection20_eq px py pz pu w0 c_w0
        (by ext <;> simp [c_w0, px])
        (by ext <;> simp [c_w0, py])
        (by ext <;> simp [c_w0, pz])
        (by ext <;> simp [c_w0, pu, px, py, pz, F1Rat, F2Rat]) i
    rwa [hsec]
  have hPlin_ne : Plin ≠ 0 := fun h => hPlin_w0 (by simp [h])
  have hsq_inj : Set.InjOn (fun a : ℕ => ((a : ℚ) ^ 2)) (Set.Ici 1) := by
    intro a₁ _ a₂ _ h
    dsimp at h
    have hnat : a₁ ^ 2 = a₂ ^ 2 := by exact_mod_cast h
    nlinarith
  obtain ⟨a, ha1, hPa⟩ := exists_nat_eval_ne_zero hPlin_ne hsq_inj
  refine ⟨a, xs, ys, ha1, hF1_int, ?_⟩
  have ha_ne : (((a : ℤ) ^ 2 : ℤ), (1 : ℤ)) ≠ (0, 0) := fun h => one_ne_zero (congrArg Prod.snd h)
  let c_sq : Fano43Coord :=
    coordOfIntTriple xs ys ((a : ℤ) ^ 2, 1) hxs_can.ne_zero hys_can.ne_zero ha_ne
      (fun h => hF1_int h.1)
  have hsec : (fun i => (polySection20 px py pz pu i).eval ((a : ℚ) ^ 2)) =
      fun i : Fin 20 =>
        (intSection20 xs ys ((a : ℤ) ^ 2, 1)
          (F1Int xs ys, F2Int xs ys ((a : ℤ) ^ 2, 1)) i : ℚ) := by
    ext i
    rw [← anticanonicalSection20_coordOfIntTriple xs ys ((a : ℤ) ^ 2, 1)
      hxs_can.ne_zero hys_can.ne_zero ha_ne (fun h => hF1_int h.1) i]
    exact eval_polySection20_eq px py pz pu ((a : ℚ) ^ 2) c_sq
      (by ext <;> simp [c_sq, coordOfIntTriple, px, xs_q])
      (by ext <;> simp [c_sq, coordOfIntTriple, py, ys_q])
      (by ext <;> simp [c_sq, coordOfIntTriple, pz])
      (by ext <;> simp [c_sq, coordOfIntTriple, pu, px, py, pz, xs_q, ys_q, F1Int, F2Int]) i
  rwa [eval_aeval_poly, hsec] at hPa


/-! ### Section 2: Globally Injective `6`-Variable Toric Family on `S_{[a² : 1]} ∩ U` -/

private lemma card_dvd_ap_Icc_le {M p N : ℕ} (hN : 1 ≤ N) (_hp : 1 ≤ p) (hcop : Nat.Coprime p M) :
    ((Finset.Icc N (2 * N - 1)).filter fun u => p ∣ (1 + M * u)).card ≤ N / p + 1 := by
  let F := (Finset.Icc N (2 * N - 1)).filter fun u => p ∣ (1 + M * u)
  by_cases hne : F.Nonempty
  · let u0 : ℕ := F.min' hne
    have hu0_mem : u0 ∈ F := F.min'_mem hne
    obtain ⟨hu0_Icc, hu0_dvd⟩ := Finset.mem_filter.mp hu0_mem
    obtain ⟨hu0_lo, hu0_hi⟩ := Finset.mem_Icc.mp hu0_Icc
    let f : ℕ → ℕ := fun u => (u - u0) / p
    have hf_maps : ∀ u ∈ F, f u ∈ Finset.range (N / p + 1) := by
      intro u hu
      obtain ⟨hu_Icc, _⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hu_hi⟩ := Finset.mem_Icc.mp hu_Icc
      have hdiff : u - u0 < N := by omega
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hdiff.le)
    have hf_inj : Set.InjOn f (F : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hfeq
      have h1_le : u0 ≤ u₁ := F.min'_le u₁ hu₁
      have h2_le : u0 ≤ u₂ := F.min'_le u₂ hu₂
      have hd1 : p ∣ (u₁ - u0) := by
        have hsub : p ∣ (1 + M * u₁) - (1 + M * u0) :=
          Nat.dvd_sub (Finset.mem_filter.mp hu₁).2 hu0_dvd
        have heq : (1 + M * u₁) - (1 + M * u0) = M * (u₁ - u0) := by
          rw [Nat.mul_sub_left_distrib]
          have : M * u0 ≤ M * u₁ := Nat.mul_le_mul_left M h1_le
          omega
        rw [heq] at hsub
        exact hcop.dvd_of_dvd_mul_left hsub
      have hd2 : p ∣ (u₂ - u0) := by
        have hsub : p ∣ (1 + M * u₂) - (1 + M * u0) :=
          Nat.dvd_sub (Finset.mem_filter.mp hu₂).2 hu0_dvd
        have heq : (1 + M * u₂) - (1 + M * u0) = M * (u₂ - u0) := by
          rw [Nat.mul_sub_left_distrib]
          have : M * u0 ≤ M * u₂ := Nat.mul_le_mul_left M h2_le
          omega
        rw [heq] at hsub
        exact hcop.dvd_of_dvd_mul_left hsub
      have eq1 : u₁ - u0 = p * f u₁ := (Nat.mul_div_cancel' hd1).symm
      have eq2 : u₂ - u0 = p * f u₂ := (Nat.mul_div_cancel' hd2).symm
      have hdiff_eq : u₁ - u0 = u₂ - u0 := by rw [eq1, eq2, hfeq]
      omega
    calc F.card = (F.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.range (N / p + 1)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
      _ = N / p + 1 := Finset.card_range _
  · have hF_empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    dsimp [F] at hF_empty
    simp [hF_empty]

private lemma sum_inv_sq_ge_104_le (N : ℕ) :
    (∑ k ∈ Finset.Icc 104 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / 103 := by
  by_cases hN : N < 104
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = 104 + m := ⟨N - 104, by omega⟩
    have htele : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc 104 (104 + m), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
          1 / 103 - 1 / ((104 : ℝ) + (m : ℝ)) := by
      intro m
      induction m with
      | zero => simp; norm_num
      | succ m ih =>
        have hsplit : Finset.Icc 104 (104 + (m + 1)) =
            insert (104 + m + 1) (Finset.Icc 104 (104 + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        push_cast; ring
    calc (∑ k ∈ Finset.Icc 104 (104 + m), (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ ∑ k ∈ Finset.Icc 104 (104 + m), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk104 : (104 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hpos1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have hpos2 : (0 : ℝ) < (k : ℝ) := by linarith
          rw [div_sub_div _ _ hpos1.ne' hpos2.ne', one_mul, mul_one, sub_sub_cancel,
            div_le_div_iff_of_pos_left zero_lt_one (pow_pos hpos2 2) (mul_pos hpos1 hpos2)]
          nlinarith
      _ = 1 / 103 - 1 / ((104 : ℝ) + (m : ℝ)) := htele m
      _ ≤ 1 / 103 := by
          have : (0 : ℝ) ≤ 1 / ((104 : ℝ) + (m : ℝ)) := by positivity
          linarith

private lemma exists_toricPrimeProd :
    ∃ K : ℕ, 0 < K ∧ ∀ p ∈ Finset.Icc 3 103, p ∣ K := by
  refine ⟨(Finset.Icc 3 103).prod id, ?_, fun p hp => Finset.dvd_prod_of_mem id hp⟩
  refine Finset.prod_pos fun k hk => ?_
  have := (Finset.mem_Icc.mp hk).1
  dsimp; omega

private def toricPrimeProd : ℕ := exists_toricPrimeProd.choose

private lemma toricPrimeProd_pos : 0 < toricPrimeProd :=
  exists_toricPrimeProd.choose_spec.1

private lemma dvd_toricPrimeProd_of_mem {p : ℕ} (hp : p ∈ Finset.Icc 3 103) :
    p ∣ toricPrimeProd :=
  exists_toricPrimeProd.choose_spec.2 p hp

private lemma card_not_coprime_ap_le_ordered {a N₁ N₂ : ℕ} (ha : 1 ≤ a)
    (hN1 : 200 * (2 * a * toricPrimeProd) ≤ N₁) (hle : N₁ ≤ N₂) :
    ((((Finset.Icc N₁ (2 * N₁ - 1)) ×ˢ (Finset.Icc N₂ (2 * N₂ - 1))).filter fun uv =>
        ¬ Nat.Coprime (1 + (2 * a * toricPrimeProd) * uv.1)
          (1 + (2 * a * toricPrimeProd) * uv.2)).card : ℝ) ≤
      (1 / 20 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
  let M : ℕ := 2 * a * toricPrimeProd
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    have hp := toricPrimeProd_pos
    nlinarith
  have hN1_ge400 : 400 ≤ N₁ := by dsimp [M] at hM_ge2; linarith
  have hN1_pos : 1 ≤ N₁ := by omega
  have hN2_pos : 1 ≤ N₂ := by omega
  let I₁ := Finset.Icc N₁ (2 * N₁ - 1)
  let I₂ := Finset.Icc N₂ (2 * N₂ - 1)
  let Bad := (I₁ ×ˢ I₂).filter fun uv => ¬ Nat.Coprime (1 + M * uv.1) (1 + M * uv.2)
  let P_small := (Finset.Icc 104 N₁).filter (fun p => p.Prime ∧ ¬ (p ∣ M))
  let BadA := P_small.biUnion fun p =>
    (I₁.filter fun u => p ∣ (1 + M * u)) ×ˢ (I₂.filter fun v => p ∣ (1 + M * v))
  let P_big (u : ℕ) : Finset ℕ := ((1 + M * u).primeFactors).filter fun p => N₁ < p
  let BadB := I₁.biUnion fun u =>
    ({u} : Finset ℕ) ×ˢ (P_big u).biUnion (fun p => I₂.filter fun v => p ∣ (1 + M * v))
  have hsub : Bad ⊆ BadA ∪ BadB := by
    intro ⟨u, v⟩ huv
    obtain ⟨hmem, hncop⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu1, hv2⟩ := Finset.mem_product.mp hmem
    obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hp_ndvd_M : ¬ (p ∣ M) := by
      intro hpm
      have h1 : p ∣ (1 + M * u) - M * u := Nat.dvd_sub hpu (dvd_mul_of_dvd_left hpm u)
      rw [Nat.add_sub_cancel] at h1
      exact hp.not_dvd_one h1
    have hp_ge_104 : 104 ≤ p := by
      by_contra hlt
      push Not at hlt
      have hp2 := hp.two_le
      rcases eq_or_lt_of_le hp2 with rfl | hgt2
      · exact hp_ndvd_M ⟨a * toricPrimeProd, by dsimp [M]; ring⟩
      · have hmem_Icc : p ∈ Finset.Icc 3 103 := Finset.mem_Icc.mpr ⟨hgt2, by omega⟩
        have hdvdK : p ∣ toricPrimeProd := dvd_toricPrimeProd_of_mem hmem_Icc
        exact hp_ndvd_M (dvd_mul_of_dvd_right hdvdK (2 * a))
    rw [Finset.mem_union]
    by_cases hpN1 : p ≤ N₁
    · left
      refine Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge_104, hpN1⟩, hp, hp_ndvd_M⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu1, hpu⟩, Finset.mem_filter.mpr ⟨hv2, hpv⟩⟩
    · right
      push Not at hpN1
      refine Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, ?_⟩⟩
      refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hv2, hpv⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩, hpN1⟩
  have hcardA : (BadA.card : ℝ) ≤ (4 / 103 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
    have h1 : BadA.card ≤ ∑ p ∈ P_small,
        ((I₁.filter fun u => p ∣ (1 + M * u)).card *
         (I₂.filter fun v => p ∣ (1 + M * v)).card) := by
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Finset.card_product]
    calc (BadA.card : ℝ)
        ≤ ∑ p ∈ P_small,
            (((I₁.filter fun u => p ∣ (1 + M * u)).card : ℝ) *
             ((I₂.filter fun v => p ∣ (1 + M * v)).card : ℝ)) := by
          exact_mod_cast h1
      _ ≤ ∑ p ∈ P_small, (4 * (N₁ : ℝ) * (N₂ : ℝ) / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp_mem => ?_
          obtain ⟨hp_Icc, hp, hp_ndvd⟩ := Finset.mem_filter.mp hp_mem
          obtain ⟨hp104, hpN1⟩ := Finset.mem_Icc.mp hp_Icc
          have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_ndvd
          have hc1 := card_dvd_ap_Icc_le hN1_pos (by omega) hcop
          have hc2 := card_dvd_ap_Icc_le hN2_pos (by omega) hcop
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
          have hpr1 : (p : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hpN1
          have hpr2 : (p : ℝ) ≤ (N₂ : ℝ) := hpr1.trans (by exact_mod_cast hle)
          have hr1 : ((I₁.filter fun u => p ∣ (1 + M * u)).card : ℝ) ≤ 2 * (N₁ : ℝ) / (p : ℝ) := by
            have hq : ((N₁ / p + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) / (p : ℝ) + 1 := by
              push_cast
              have : ((N₁ / p : ℕ) : ℝ) ≤ (N₁ : ℝ) / (p : ℝ) := by
                rw [le_div_iff₀ hp_pos]
                exact_mod_cast Nat.div_mul_le_self N₁ p
              linarith
            have h1le : (1 : ℝ) ≤ (N₁ : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hpr1
            calc ((I₁.filter fun u => p ∣ (1 + M * u)).card : ℝ)
                ≤ ((N₁ / p + 1 : ℕ) : ℝ) := by exact_mod_cast hc1
              _ ≤ (N₁ : ℝ) / (p : ℝ) + 1 := hq
              _ ≤ 2 * (N₁ : ℝ) / (p : ℝ) := by
                  have : 2 * (N₁ : ℝ) / (p : ℝ) = (N₁ : ℝ) / (p : ℝ) + (N₁ : ℝ) / (p : ℝ) := by ring
                  linarith
          have hr2 : ((I₂.filter fun v => p ∣ (1 + M * v)).card : ℝ) ≤ 2 * (N₂ : ℝ) / (p : ℝ) := by
            have hq : ((N₂ / p + 1 : ℕ) : ℝ) ≤ (N₂ : ℝ) / (p : ℝ) + 1 := by
              push_cast
              have : ((N₂ / p : ℕ) : ℝ) ≤ (N₂ : ℝ) / (p : ℝ) := by
                rw [le_div_iff₀ hp_pos]
                exact_mod_cast Nat.div_mul_le_self N₂ p
              linarith
            have h1le : (1 : ℝ) ≤ (N₂ : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hpr2
            calc ((I₂.filter fun v => p ∣ (1 + M * v)).card : ℝ)
                ≤ ((N₂ / p + 1 : ℕ) : ℝ) := by exact_mod_cast hc2
              _ ≤ (N₂ : ℝ) / (p : ℝ) + 1 := hq
              _ ≤ 2 * (N₂ : ℝ) / (p : ℝ) := by
                  have : 2 * (N₂ : ℝ) / (p : ℝ) = (N₂ : ℝ) / (p : ℝ) + (N₂ : ℝ) / (p : ℝ) := by ring
                  linarith
          calc ((I₁.filter fun u => p ∣ (1 + M * u)).card : ℝ) *
                  ((I₂.filter fun v => p ∣ (1 + M * v)).card : ℝ)
              ≤ (2 * (N₁ : ℝ) / (p : ℝ)) * (2 * (N₂ : ℝ) / (p : ℝ)) :=
                mul_le_mul hr1 hr2 (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (N₁ : ℝ) * (N₂ : ℝ) / ((p : ℝ) ^ 2) := by ring
      _ ≤ ∑ k ∈ Finset.Icc 104 N₁, (4 * (N₁ : ℝ) * (N₂ : ℝ) / ((k : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 4 * (N₁ : ℝ) * (N₂ : ℝ) * ∑ k ∈ Finset.Icc 104 N₁, (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (4 / 103 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
          calc 4 * (N₁ : ℝ) * (N₂ : ℝ) * ∑ k ∈ Finset.Icc 104 N₁, (1 : ℝ) / ((k : ℝ) ^ 2)
              ≤ 4 * (N₁ : ℝ) * (N₂ : ℝ) * (1 / 103 : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_inv_sq_ge_104_le N₁) (by positivity)
            _ = (4 / 103 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by ring
  have hcardB : (BadB.card : ℝ) ≤ (1 / 200 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
    have hPbig_le1 : ∀ u ∈ I₁, (P_big u).card ≤ 1 := by
      intro u hu
      obtain ⟨_, hu_hi⟩ := Finset.mem_Icc.mp hu
      by_contra hgt1
      push Not at hgt1
      obtain ⟨p₁, hp₁_mem, p₂, hp₂_mem, hne⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨hp₁_pf, hp₁_gt⟩ := Finset.mem_filter.mp hp₁_mem
      obtain ⟨hp₂_pf, hp₂_gt⟩ := Finset.mem_filter.mp hp₂_mem
      obtain ⟨hp₁, hpu₁, _⟩ := Nat.mem_primeFactors.mp hp₁_pf
      obtain ⟨hp₂, hpu₂, _⟩ := Nat.mem_primeFactors.mp hp₂_pf
      have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
      have hdvd_prod : p₁ * p₂ ∣ (1 + M * u) := hcop12.mul_dvd_of_dvd_of_dvd hpu₁ hpu₂
      have hprod_le : p₁ * p₂ ≤ 1 + M * u := Nat.le_of_dvd (by omega) hdvd_prod
      have hprod_gt : (N₁ + 1) * (N₁ + 1) ≤ p₁ * p₂ := Nat.mul_le_mul hp₁_gt hp₂_gt
      have hub_lt : 1 + M * u < (N₁ + 1) * (N₁ + 1) := by
        have h1 : u < 2 * N₁ := by omega
        have h2 : M * u < 2 * M * N₁ := by
          calc M * u < M * (2 * N₁) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
            _ = 2 * M * N₁ := by ring
        have h3 : 2 * M ≤ N₁ := by dsimp [M] at hN1 ⊢; omega
        calc 1 + M * u < 1 + 2 * M * N₁ := Nat.add_lt_add_left h2 1
          _ ≤ 1 + N₁ * N₁ := Nat.add_le_add_left (Nat.mul_le_mul_right N₁ h3) 1
          _ ≤ N₁ * N₁ + 2 * N₁ + 1 := by omega
          _ = (N₁ + 1) * (N₁ + 1) := by ring
      omega
    have hBadB_nat : BadB.card ≤ 2 * N₂ := by
      calc BadB.card
          ≤ ∑ u ∈ I₁, (({u} : Finset ℕ) ×ˢ
              (P_big u).biUnion (fun p => I₂.filter fun v => p ∣ (1 + M * v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ I₁, (N₂ / N₁ + 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [Finset.card_product, Finset.card_singleton, one_mul]
            calc ((P_big u).biUnion (fun p => I₂.filter fun v => p ∣ (1 + M * v))).card
                ≤ ∑ p ∈ P_big u, (I₂.filter fun v => p ∣ (1 + M * v)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ p ∈ P_big u, (N₂ / N₁ + 1) := by
                  refine Finset.sum_le_sum fun p hp_mem => ?_
                  obtain ⟨hp_pf, hp_gt⟩ := Finset.mem_filter.mp hp_mem
                  obtain ⟨hp, hpu, _⟩ := Nat.mem_primeFactors.mp hp_pf
                  have hp_ndvd : ¬ (p ∣ M) := by
                    intro hpm
                    have h1 : p ∣ (1 + M * u) - M * u :=
                      Nat.dvd_sub hpu (dvd_mul_of_dvd_left hpm u)
                    rw [Nat.add_sub_cancel] at h1; exact hp.not_dvd_one h1
                  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_ndvd
                  have hc := card_dvd_ap_Icc_le hN2_pos (by omega) hcop
                  exact hc.trans (Nat.add_le_add_right (Nat.div_le_div_left hp_gt.le hN1_pos) 1)
              _ = (P_big u).card * (N₂ / N₁ + 1) := by simp
              _ ≤ 1 * (N₂ / N₁ + 1) := Nat.mul_le_mul_right _ (hPbig_le1 u hu)
              _ = N₂ / N₁ + 1 := one_mul _
        _ = I₁.card * (N₂ / N₁ + 1) := by simp
        _ = N₁ * (N₂ / N₁) + N₁ := by
            have hI1 : I₁.card = N₁ := by simp [I₁]; omega
            rw [hI1]; ring
        _ ≤ N₂ + N₁ := Nat.add_le_add_right (Nat.mul_div_le N₂ N₁) N₁
        _ ≤ 2 * N₂ := by omega
    have h400_r : (400 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge400
    calc (BadB.card : ℝ) ≤ 2 * (N₂ : ℝ) := by exact_mod_cast hBadB_nat
      _ = (1 / 200 : ℝ) * 400 * (N₂ : ℝ) := by ring
      _ ≤ (1 / 200 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h400_r (by norm_num)) (by positivity)
  have hcard_tot : Bad.card ≤ BadA.card + BadB.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (Bad.card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) := by exact_mod_cast hcard_tot
    _ ≤ (4 / 103 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) + (1 / 200 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) :=
        add_le_add hcardA hcardB
    _ = (4 / 103 + 1 / 200 : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) := by ring
    _ ≤ (1 / 20 : ℝ) * ((N₁ : ℝ) * (N₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1 / 20 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by ring

private lemma card_not_coprime_ap_le {a N₁ N₂ : ℕ} (ha : 1 ≤ a)
    (hN1 : 200 * (2 * a * toricPrimeProd) ≤ N₁)
    (hN2 : 200 * (2 * a * toricPrimeProd) ≤ N₂) :
    ((((Finset.Icc N₁ (2 * N₁ - 1)) ×ˢ (Finset.Icc N₂ (2 * N₂ - 1))).filter fun uv =>
        ¬ Nat.Coprime (1 + (2 * a * toricPrimeProd) * uv.1)
          (1 + (2 * a * toricPrimeProd) * uv.2)).card : ℝ) ≤
      (1 / 20 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by
  rcases le_total N₁ N₂ with hle | hle
  · exact card_not_coprime_ap_le_ordered ha hN1 hle
  · let M := 2 * a * toricPrimeProd
    let I₁ := Finset.Icc N₁ (2 * N₁ - 1)
    let I₂ := Finset.Icc N₂ (2 * N₂ - 1)
    have hbij : ((I₁ ×ˢ I₂).filter fun uv => ¬ Nat.Coprime (1 + M * uv.1) (1 + M * uv.2)).card =
        ((I₂ ×ˢ I₁).filter fun vu => ¬ Nat.Coprime (1 + M * vu.1) (1 + M * vu.2)).card := by
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        obtain ⟨hm, hnc⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩,
          fun hc => hnc hc.symm⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        cases h; rfl
      · intro ⟨v, u⟩ hvu
        obtain ⟨hm, hnc⟩ := Finset.mem_filter.mp hvu
        obtain ⟨hv, hu⟩ := Finset.mem_product.mp hm
        exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
          fun hc => hnc hc.symm⟩, rfl⟩
    rw [hbij]
    calc (((I₂ ×ˢ I₁).filter fun vu => ¬ Nat.Coprime (1 + M * vu.1) (1 + M * vu.2)).card : ℝ)
        ≤ (1 / 20 : ℝ) * (N₂ : ℝ) * (N₁ : ℝ) := card_not_coprime_ap_le_ordered ha hN2 hle
      _ = (1 / 20 : ℝ) * (N₁ : ℝ) * (N₂ : ℝ) := by ring

private lemma card_piFinset_pair_filter_le {S : Fin 6 → Finset ℕ} {i₁ i₂ : Fin 6}
    (hne : i₁ ≠ i₂) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ((Fintype.piFinset S).filter fun w => P (w i₁) (w i₂)).card =
      (((S i₁ ×ˢ S i₂).filter fun uv => P uv.1 uv.2).card) *
        ∏ l ∈ Finset.univ.filter (fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂), (S l).card := by
  let Rest := { l : Fin 6 // l ≠ i₁ ∧ l ≠ i₂ }
  let S_rest : Rest → Finset ℕ := fun l => S l.1
  let B12 := (S i₁ ×ˢ S i₂).filter fun uv => P uv.1 uv.2
  have hbij : ((Fintype.piFinset S).filter fun w => P (w i₁) (w i₂)).card =
      (B12 ×ˢ Fintype.piFinset S_rest).card := by
    refine Finset.card_bij
      (fun w _ => ((w i₁, w i₂), fun l : Rest => w l.1)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hpi, hP⟩ := Finset.mem_filter.mp hw
      rw [Fintype.mem_piFinset] at hpi
      refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun l => hpi l.1⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpi i₁, hpi i₂⟩, hP⟩
    · intro w₁ _ w₂ _ heq
      have h12 := congrArg Prod.fst heq
      have hrest := congrArg Prod.snd heq
      ext l
      by_cases hl1 : l = i₁
      · subst hl1; exact congrArg Prod.fst h12
      · by_cases hl2 : l = i₂
        · subst hl2; exact congrArg Prod.snd h12
        · exact congrFun hrest ⟨l, hl1, hl2⟩
    · rintro ⟨⟨u, v⟩, r⟩ hmem
      obtain ⟨huv, hr⟩ := Finset.mem_product.mp hmem
      dsimp at huv hr
      obtain ⟨huv_prod, hP⟩ := Finset.mem_filter.mp huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv_prod
      rw [Fintype.mem_piFinset] at hr
      let w : Fin 6 → ℕ := fun l =>
        if hl1 : l = i₁ then u
        else if hl2 : l = i₂ then v
        else r ⟨l, hl1, hl2⟩
      have hw1 : w i₁ = u := by simp [w]
      have hw2 : w i₂ = v := by simp [w, hne.symm]
      refine ⟨w, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l => ?_, ?_⟩, ?_⟩
      · by_cases hl1 : l = i₁
        · subst hl1; simpa [hw1] using hu
        · by_cases hl2 : l = i₂
          · subst hl2; simpa [hw2] using hv
          · dsimp [w]
            rw [dite_eq_right_of_eq_false (eq_false hl1), dite_eq_right_of_eq_false (eq_false hl2)]
            exact hr ⟨l, hl1, hl2⟩
      · rwa [hw1, hw2]
      · refine Prod.ext (Prod.ext hw1 hw2) (funext fun l => ?_)
        simp [w, l.2.1, l.2.2]
  rw [hbij, Finset.card_product, Fintype.card_piFinset]
  congr 1
  rw [← Finset.prod_subtype (Finset.univ.filter fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂)
    (fun _ => by simp) (fun l => (S l).card)]

private def toricPolyX0 (M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) *
    ((1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 0) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 2) +
     (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 1) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 3))

private def toricPolyX1 (a M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.C (1 / (2 * (a : ℚ))) *
    ((1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 0) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 2) -
     (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 1) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 3))

private def toricPolyY0 (M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) *
    ((1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 0) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 4) +
     (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 1) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 5))

private def toricPolyY1 (a M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.C (1 / (2 * (a : ℚ))) *
    ((1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 0) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 4) -
     (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 1) *
      (1 + MvPolynomial.C (M : ℚ) * MvPolynomial.X 5))

private def toricPolyW0 (a M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  toricPolyX0 M * toricPolyY1 a M - toricPolyX1 a M * toricPolyY0 M

private def toricPolyW1 (a M : ℕ) : MvPolynomial (Fin 6) ℚ :=
  toricPolyX0 M * toricPolyY0 M -
    toricPolyX1 a M * toricPolyY1 a M * MvPolynomial.C ((a : ℚ) ^ 2)

/-- Polynomial coordinates `(intSection20 x(α) y(α) (a², 1) (F₁, F₂))` on the `6`-variable
affine-progression toric family `e_±, r_±, t_± = 1 + M' α_l`. -/
private def toricMvPolySection20 (a M : ℕ) (i : Fin 20) : MvPolynomial (Fin 6) ℚ :=
  let x0 := toricPolyX0 M
  let x1 := toricPolyX1 a M
  let y0 := toricPolyY0 M
  let y1 := toricPolyY1 a M
  let z0 : MvPolynomial (Fin 6) ℚ := MvPolynomial.C ((a : ℚ) ^ 2)
  let w0 := toricPolyW0 a M
  let w1 := toricPolyW1 a M
  match i.val with
  | 0  => w0 * x0 * y0 * z0 ^ 2
  | 1  => w0 * x0 * y0 * z0
  | 2  => w0 * x0 * y0
  | 3  => w0 * x0 * y1 * z0 ^ 2
  | 4  => w0 * x0 * y1 * z0
  | 5  => w0 * x0 * y1
  | 6  => w0 * x1 * y0 * z0 ^ 2
  | 7  => w0 * x1 * y0 * z0
  | 8  => w0 * x1 * y0
  | 9  => w0 * x1 * y1 * z0 ^ 2
  | 10 => w0 * x1 * y1 * z0
  | 11 => w0 * x1 * y1
  | 12 => w1 * x0 * y0 * z0
  | 13 => w1 * x0 * y0
  | 14 => w1 * x0 * y1 * z0
  | 15 => w1 * x0 * y1
  | 16 => w1 * x1 * y0 * z0
  | 17 => w1 * x1 * y0
  | 18 => w1 * x1 * y1 * z0
  | _  => w1 * x1 * y1

private lemma eval_aeval_mvPoly {σ τ : Type*} (f : σ → MvPolynomial τ ℚ)
    (G : MvPolynomial σ ℚ) (v : τ → ℚ) :
    MvPolynomial.eval v (MvPolynomial.aeval f G) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X, hp]

private def toricVal (M u : ℕ) : ℕ := 1 + M * u

private def toricX (a M : ℕ) (w : Fin 6 → ℕ) : ℤ × ℤ :=
  let up : ℤ := (toricVal M (w 0) * toricVal M (w 2) : ℕ)
  let um : ℤ := (toricVal M (w 1) * toricVal M (w 3) : ℕ)
  ((up + um) / 2, (up - um) / (2 * (a : ℤ)))

private def toricY (a M : ℕ) (w : Fin 6 → ℕ) : ℤ × ℤ :=
  let vp : ℤ := (toricVal M (w 0) * toricVal M (w 4) : ℕ)
  let vm : ℤ := (toricVal M (w 1) * toricVal M (w 5) : ℕ)
  ((vp + vm) / 2, (vp - vm) / (2 * (a : ℤ)))

private lemma toricX_reconstruct {a k : ℕ} (w : Fin 6 → ℕ) :
    let M := 2 * a * k
    let up : ℤ := (toricVal M (w 0) * toricVal M (w 2) : ℕ)
    let um : ℤ := (toricVal M (w 1) * toricVal M (w 3) : ℕ)
    2 * (toricX a M w).1 = up + um ∧
      2 * (a : ℤ) * (toricX a M w).2 = up - um ∧
      (toricX a M w).1 + (a : ℤ) * (toricX a M w).2 = up ∧
      (toricX a M w).1 - (a : ℤ) * (toricX a M w).2 = um := by
  intro M up um
  have hdiv2 : (2 : ℤ) ∣ (up + um) := by
    refine ⟨1 + (a : ℤ) * (k : ℤ) * ((w 0 : ℤ) + (w 2 : ℤ) + (w 1 : ℤ) + (w 3 : ℤ)) +
      2 * (a : ℤ) ^ 2 * (k : ℤ) ^ 2 * ((w 0 : ℤ) * (w 2 : ℤ) + (w 1 : ℤ) * (w 3 : ℤ)), ?_⟩
    dsimp [up, um, toricVal, M]; ring
  have hdiv2a : (2 * (a : ℤ)) ∣ (up - um) := by
    refine ⟨(k : ℤ) * ((w 0 : ℤ) + (w 2 : ℤ) - (w 1 : ℤ) - (w 3 : ℤ)) +
      2 * (a : ℤ) * (k : ℤ) ^ 2 * ((w 0 : ℤ) * (w 2 : ℤ) - (w 1 : ℤ) * (w 3 : ℤ)), ?_⟩
    dsimp [up, um, toricVal, M]; ring
  have h1 : 2 * (toricX a M w).1 = up + um := Int.mul_ediv_cancel' hdiv2
  have h2 : 2 * (a : ℤ) * (toricX a M w).2 = up - um := Int.mul_ediv_cancel' hdiv2a
  refine ⟨h1, h2, ?_, ?_⟩ <;> linarith

private lemma toricY_reconstruct {a k : ℕ} (w : Fin 6 → ℕ) :
    let M := 2 * a * k
    let vp : ℤ := (toricVal M (w 0) * toricVal M (w 4) : ℕ)
    let vm : ℤ := (toricVal M (w 1) * toricVal M (w 5) : ℕ)
    2 * (toricY a M w).1 = vp + vm ∧
      2 * (a : ℤ) * (toricY a M w).2 = vp - vm ∧
      (toricY a M w).1 + (a : ℤ) * (toricY a M w).2 = vp ∧
      (toricY a M w).1 - (a : ℤ) * (toricY a M w).2 = vm := by
  intro M vp vm
  have hdiv2 : (2 : ℤ) ∣ (vp + vm) := by
    refine ⟨1 + (a : ℤ) * (k : ℤ) * ((w 0 : ℤ) + (w 4 : ℤ) + (w 1 : ℤ) + (w 5 : ℤ)) +
      2 * (a : ℤ) ^ 2 * (k : ℤ) ^ 2 * ((w 0 : ℤ) * (w 4 : ℤ) + (w 1 : ℤ) * (w 5 : ℤ)), ?_⟩
    dsimp [vp, vm, toricVal, M]; ring
  have hdiv2a : (2 * (a : ℤ)) ∣ (vp - vm) := by
    refine ⟨(k : ℤ) * ((w 0 : ℤ) + (w 4 : ℤ) - (w 1 : ℤ) - (w 5 : ℤ)) +
      2 * (a : ℤ) * (k : ℤ) ^ 2 * ((w 0 : ℤ) * (w 4 : ℤ) - (w 1 : ℤ) * (w 5 : ℤ)), ?_⟩
    dsimp [vp, vm, toricVal, M]; ring
  have h1 : 2 * (toricY a M w).1 = vp + vm := Int.mul_ediv_cancel' hdiv2
  have h2 : 2 * (a : ℤ) * (toricY a M w).2 = vp - vm := Int.mul_ediv_cancel' hdiv2a
  refine ⟨h1, h2, ?_, ?_⟩ <;> linarith

private def ToricGood9 (M : ℕ) (w : Fin 6 → ℕ) : Prop :=
  Nat.Coprime (toricVal M (w 0)) (toricVal M (w 1)) ∧
  Nat.Coprime (toricVal M (w 0)) (toricVal M (w 3)) ∧
  Nat.Coprime (toricVal M (w 2)) (toricVal M (w 1)) ∧
  Nat.Coprime (toricVal M (w 2)) (toricVal M (w 3)) ∧
  Nat.Coprime (toricVal M (w 0)) (toricVal M (w 5)) ∧
  Nat.Coprime (toricVal M (w 4)) (toricVal M (w 1)) ∧
  Nat.Coprime (toricVal M (w 4)) (toricVal M (w 5)) ∧
  Nat.Coprime (toricVal M (w 2)) (toricVal M (w 4)) ∧
  Nat.Coprime (toricVal M (w 3)) (toricVal M (w 5))

private instance decidableToricGood9 (M : ℕ) (w : Fin 6 → ℕ) : Decidable (ToricGood9 M w) := by
  unfold ToricGood9; infer_instance

private def toricExponents (M0 al be ga : ℕ) (l : Fin 6) : ℕ :=
  let k2 := M0 - (3 * al - be + ga)
  match l.val with
  | 0 => 2 * be
  | 1 => 2 * al
  | 2 => 2 * (al - be) + ga + 3
  | 3 => ga
  | 4 => 2 * (al - be) + k2 + 6
  | _ => k2

@[simp] private lemma toricExponents_zero (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 0 = 2 * be := rfl
@[simp] private lemma toricExponents_one (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 1 = 2 * al := rfl
@[simp] private lemma toricExponents_two (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 2 = 2 * (al - be) + ga + 3 := rfl
@[simp] private lemma toricExponents_three (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 3 = ga := rfl
@[simp] private lemma toricExponents_four (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 4 = 2 * (al - be) + (M0 - (3 * al - be + ga)) + 6 := rfl
@[simp] private lemma toricExponents_five (M0 al be ga : ℕ) :
    toricExponents M0 al be ga 5 = M0 - (3 * al - be + ga) := rfl

private lemma dyadic_exp_unique {e₁ e₂ u : ℕ}
    (h1 : 2 ^ e₁ ≤ u ∧ u < 2 * 2 ^ e₁) (h2 : 2 ^ e₂ ≤ u ∧ u < 2 * 2 ^ e₂) :
    e₁ = e₂ := by
  have hlt1 : 2 ^ e₁ < 2 ^ (e₂ + 1) := by rw [pow_succ']; exact lt_of_le_of_lt h1.1 h2.2
  have hlt2 : 2 ^ e₂ < 2 ^ (e₁ + 1) := by rw [pow_succ']; exact lt_of_le_of_lt h2.1 h1.2
  have hle1 : e₁ < e₂ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt1
  have hle2 : e₂ < e₁ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
  omega

private lemma toric_point_props {a M0 al be ga : ℕ} (ha : 1 ≤ a)
    (hbe_al : be ≤ al) (hal : al ≤ M0 / 6) (hga : ga ≤ M0 / 6)
    {w : Fin 6 → ℕ}
    (hw_box : ∀ l : Fin 6,
      w l ∈ Finset.Icc (2 ^ toricExponents M0 al be ga l)
        (2 * 2 ^ toricExponents M0 al be ga l - 1))
    (hgood : ToricGood9 (2 * a * toricPrimeProd) w) :
    let M := 2 * a * toricPrimeProd
    let x := toricX a M w
    let y := toricY a M w
    let z : ℤ × ℤ := ((a : ℤ) ^ 2, 1)
    IsCanon2 x ∧ IsCanon2 y ∧ IsCanon2 z ∧ F1Int x y ≠ 0 ∧
      chartHeightNat x y z ≤ 1572864 * a ^ 3 * M ^ 6 * 2 ^ (2 * M0) := by
  intro M x y z
  have hM_ge2 : 2 ≤ M := by
    dsimp [M]
    have hp := toricPrimeProd_pos
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * a * toricPrimeProd := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hp
  let k2 := M0 - (3 * al - be + ga)
  have hsum_le : 3 * al - be + ga ≤ M0 := by omega
  have hval_bounds : ∀ l : Fin 6,
      M * 2 ^ toricExponents M0 al be ga l < toricVal M (w l) ∧
        toricVal M (w l) ≤ 2 * M * 2 ^ toricExponents M0 al be ga l := by
    intro l
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hw_box l)
    have hpow_pos : 1 ≤ 2 ^ toricExponents M0 al be ga l := Nat.one_le_pow _ 2 (by norm_num)
    dsimp [toricVal]
    constructor
    · have : M * 2 ^ toricExponents M0 al be ga l ≤ M * w l := Nat.mul_le_mul_left M hlo
      omega
    · have h1 : w l ≤ 2 * 2 ^ toricExponents M0 al be ga l - 1 := hhi
      have h2 : M * w l ≤ M * (2 * 2 ^ toricExponents M0 al be ga l - 1) :=
        Nat.mul_le_mul_left M h1
      have h3 : M * (2 * 2 ^ toricExponents M0 al be ga l - 1) + M =
          2 * M * 2 ^ toricExponents M0 al be ga l := by
        have : 1 ≤ 2 * 2 ^ toricExponents M0 al be ga l := by omega
        calc M * (2 * 2 ^ toricExponents M0 al be ga l - 1) + M
            = M * ((2 * 2 ^ toricExponents M0 al be ga l - 1) + 1) := by ring
          _ = M * (2 * 2 ^ toricExponents M0 al be ga l) := by rw [Nat.sub_add_cancel this]
          _ = 2 * M * 2 ^ toricExponents M0 al be ga l := by ring
      omega
  obtain ⟨h0_lo, h0_hi⟩ := hval_bounds 0
  obtain ⟨h1_lo, h1_hi⟩ := hval_bounds 1
  obtain ⟨h2_lo, h2_hi⟩ := hval_bounds 2
  obtain ⟨h3_lo, h3_hi⟩ := hval_bounds 3
  obtain ⟨h4_lo, h4_hi⟩ := hval_bounds 4
  obtain ⟨h5_lo, h5_hi⟩ := hval_bounds 5
  simp only [toricExponents_zero] at h0_lo h0_hi
  simp only [toricExponents_one] at h1_lo h1_hi
  simp only [toricExponents_two] at h2_lo h2_hi
  simp only [toricExponents_three] at h3_lo h3_hi
  simp only [toricExponents_four] at h4_lo h4_hi
  simp only [toricExponents_five] at h5_lo h5_hi
  let ep := toricVal M (w 0); let em := toricVal M (w 1)
  let rp := toricVal M (w 2); let rm := toricVal M (w 3)
  let tp := toricVal M (w 4); let tm := toricVal M (w 5)
  have hexp_up : 2 * be + (2 * (al - be) + ga + 3) = 2 * al + ga + 3 := by omega
  have hexp_vp : 2 * be + (2 * (al - be) + k2 + 6) = 2 * al + k2 + 6 := by omega
  have hup_gt_um : em * rm < ep * rp := by
    have hpos : 0 < M ^ 2 * 2 ^ (2 * al + ga) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by norm_num))
    calc em * rm ≤ (2 * M * 2 ^ (2 * al)) * (2 * M * 2 ^ ga) := Nat.mul_le_mul h1_hi h3_hi
      _ = 4 * (M ^ 2 * 2 ^ (2 * al + ga)) := by rw [pow_add]; ring
      _ < 8 * (M ^ 2 * 2 ^ (2 * al + ga)) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = M ^ 2 * (2 ^ (2 * al + ga) * 2 ^ 3) := by norm_num; ring
      _ = M ^ 2 * (2 ^ (2 * be) * 2 ^ (2 * (al - be) + ga + 3)) := by
          rw [← pow_add, ← hexp_up, pow_add]
      _ = (M * 2 ^ (2 * be)) * (M * 2 ^ (2 * (al - be) + ga + 3)) := by ring
      _ < ep * rp := Nat.mul_lt_mul_of_lt_of_lt h0_lo h2_lo
  have hvp_gt_vm : em * tm < ep * tp := by
    have hpos : 0 < M ^ 2 * 2 ^ (2 * al + k2) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by norm_num))
    calc em * tm ≤ (2 * M * 2 ^ (2 * al)) * (2 * M * 2 ^ k2) := Nat.mul_le_mul h1_hi h5_hi
      _ = 4 * (M ^ 2 * 2 ^ (2 * al + k2)) := by rw [pow_add]; ring
      _ < 64 * (M ^ 2 * 2 ^ (2 * al + k2)) := Nat.mul_lt_mul_of_pos_right (by norm_num) hpos
      _ = M ^ 2 * (2 ^ (2 * al + k2) * 2 ^ 6) := by norm_num; ring
      _ = M ^ 2 * (2 ^ (2 * be) * 2 ^ (2 * (al - be) + k2 + 6)) := by
          rw [← pow_add, ← hexp_vp, pow_add]
      _ = (M * 2 ^ (2 * be)) * (M * 2 ^ (2 * (al - be) + k2 + 6)) := by ring
      _ < ep * tp := Nat.mul_lt_mul_of_lt_of_lt h0_lo h4_lo
  have hrmtp_gt : 2 * (rp * tm) < rm * tp := by
    have hex1 : 2 * (al - be) + ga + 3 + k2 = (2 * (al - be) + ga + k2) + 3 := by omega
    have hex2 : ga + (2 * (al - be) + k2 + 6) = (2 * (al - be) + ga + k2) + 6 := by omega
    calc 2 * (rp * tm)
        ≤ 2 * ((2 * M * 2 ^ (2 * (al - be) + ga + 3)) * (2 * M * 2 ^ k2)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2_hi h5_hi)
      _ = 8 * M ^ 2 * (2 ^ (2 * (al - be) + ga + 3) * 2 ^ k2) := by ring
      _ = 8 * M ^ 2 * (2 ^ (2 * (al - be) + ga + k2) * 2 ^ 3) := by
          rw [← pow_add, hex1, pow_add]
      _ = M ^ 2 * (2 ^ (2 * (al - be) + ga + k2) * 2 ^ 6) := by norm_num; ring
      _ = M ^ 2 * (2 ^ ga * 2 ^ (2 * (al - be) + k2 + 6)) := by
          rw [← pow_add, ← hex2, pow_add]
      _ = (M * 2 ^ ga) * (M * 2 ^ (2 * (al - be) + k2 + 6)) := by ring
      _ < rm * tp := Nat.mul_lt_mul_of_lt_of_lt h3_lo h4_lo
  obtain ⟨hx1_eq, hx2_eq, hx_add, hx_sub⟩ := toricX_reconstruct (a := a) (k := toricPrimeProd) w
  obtain ⟨hy1_eq, hy2_eq, hy_add, hy_sub⟩ := toricY_reconstruct (a := a) (k := toricPrimeProd) w
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hgood
  have hcop_u : Nat.Coprime (ep * rp) (em * rm) :=
    (hc1.mul_right hc2).mul_left (hc3.mul_right hc4)
  have hcop_v : Nat.Coprime (ep * tp) (em * tm) :=
    (hc1.mul_right hc5).mul_left (hc6.mul_right hc7)
  have hcan_x : IsCanon2 x := by
    refine ⟨?_, Or.inl ?_⟩
    · apply Nat.eq_one_of_dvd_one
      rw [← hcop_u]
      have hd1 : (Int.gcd x.1 x.2 : ℤ) ∣ ((ep * rp : ℕ) : ℤ) := by
        rw [← hx_add]
        exact dvd_add (Int.gcd_dvd_left x.1 x.2) (dvd_mul_of_dvd_right (Int.gcd_dvd_right x.1 x.2) _)
      have hd2 : (Int.gcd x.1 x.2 : ℤ) ∣ ((em * rm : ℕ) : ℤ) := by
        rw [← hx_sub]
        exact dvd_sub (Int.gcd_dvd_left x.1 x.2) (dvd_mul_of_dvd_right (Int.gcd_dvd_right x.1 x.2) _)
      exact Nat.dvd_gcd (Int.ofNat_dvd.mp hd1) (Int.ofNat_dvd.mp hd2)
    · have hsub_pos : (0 : ℤ) < ((ep * rp : ℕ) : ℤ) - ((em * rm : ℕ) : ℤ) := by
        have : ((em * rm : ℕ) : ℤ) < ((ep * rp : ℕ) : ℤ) := by exact_mod_cast hup_gt_um
        linarith
      have ha_pos : (0 : ℤ) < 2 * (a : ℤ) := by omega
      have hmul_pos : (0 : ℤ) < (2 * (a : ℤ)) * x.2 := by linarith [hx2_eq]
      exact pos_of_mul_pos_right hmul_pos ha_pos.le
  have hcan_y : IsCanon2 y := by
    refine ⟨?_, Or.inl ?_⟩
    · apply Nat.eq_one_of_dvd_one
      rw [← hcop_v]
      have hd1 : (Int.gcd y.1 y.2 : ℤ) ∣ ((ep * tp : ℕ) : ℤ) := by
        rw [← hy_add]
        exact dvd_add (Int.gcd_dvd_left y.1 y.2) (dvd_mul_of_dvd_right (Int.gcd_dvd_right y.1 y.2) _)
      have hd2 : (Int.gcd y.1 y.2 : ℤ) ∣ ((em * tm : ℕ) : ℤ) := by
        rw [← hy_sub]
        exact dvd_sub (Int.gcd_dvd_left y.1 y.2) (dvd_mul_of_dvd_right (Int.gcd_dvd_right y.1 y.2) _)
      exact Nat.dvd_gcd (Int.ofNat_dvd.mp hd1) (Int.ofNat_dvd.mp hd2)
    · have hsub_pos : (0 : ℤ) < ((ep * tp : ℕ) : ℤ) - ((em * tm : ℕ) : ℤ) := by
        have : ((em * tm : ℕ) : ℤ) < ((ep * tp : ℕ) : ℤ) := by exact_mod_cast hvp_gt_vm
        linarith
      have ha_pos : (0 : ℤ) < 2 * (a : ℤ) := by omega
      have hmul_pos : (0 : ℤ) < (2 * (a : ℤ)) * y.2 := by linarith [hy2_eq]
      exact pos_of_mul_pos_right hmul_pos ha_pos.le
  have hcan_z : IsCanon2 z := ⟨by simp [z], Or.inl (by simp [z])⟩
  have hF1_id : 2 * (a : ℤ) * F1Int x y =
      ((ep * em : ℕ) : ℤ) * (((rm * tp : ℕ) : ℤ) - ((rp * tm : ℕ) : ℤ)) := by
    have h4a : 4 * (a : ℤ) * F1Int x y =
        (2 * x.1) * (2 * (a : ℤ) * y.2) - (2 * (a : ℤ) * x.2) * (2 * y.1) := by
      unfold F1Int; ring
    have hrhs : (2 * x.1) * (2 * (a : ℤ) * y.2) - (2 * (a : ℤ) * x.2) * (2 * y.1) =
        2 * (((ep * em : ℕ) : ℤ) * (((rm * tp : ℕ) : ℤ) - ((rp * tm : ℕ) : ℤ))) := by
      rw [hx1_eq, hx2_eq, hy1_eq, hy2_eq]
      push_cast; ring
    linarith
  have hF2_id : 2 * F2Int x y z =
      ((ep * em : ℕ) : ℤ) * (((rp * tm : ℕ) : ℤ) + ((rm * tp : ℕ) : ℤ)) := by
    have h4a : 4 * F2Int x y z =
        (2 * x.1) * (2 * y.1) - (2 * (a : ℤ) * x.2) * (2 * (a : ℤ) * y.2) := by
      dsimp [F2Int, z]; ring
    have hrhs : (2 * x.1) * (2 * y.1) - (2 * (a : ℤ) * x.2) * (2 * (a : ℤ) * y.2) =
        2 * (((ep * em : ℕ) : ℤ) * (((rp * tm : ℕ) : ℤ) + ((rm * tp : ℕ) : ℤ))) := by
      rw [hx1_eq, hx2_eq, hy1_eq, hy2_eq]
      push_cast; ring
    linarith
  have hF1_pos : 0 < F1Int x y := by
    have hrhs_pos : (0 : ℤ) < ((ep * em : ℕ) : ℤ) * (((rm * tp : ℕ) : ℤ) - ((rp * tm : ℕ) : ℤ)) := by
      have hep_pos : (0 : ℤ) < ((ep * em : ℕ) : ℤ) := by
        have : 0 < ep * em := Nat.mul_pos (by dsimp [ep, toricVal]; omega)
          (by dsimp [em, toricVal]; omega)
        exact_mod_cast this
      have hdiff_pos : (0 : ℤ) < ((rm * tp : ℕ) : ℤ) - ((rp * tm : ℕ) : ℤ) := by
        have : ((rp * tm : ℕ) : ℤ) < ((rm * tp : ℕ) : ℤ) := by
          exact_mod_cast (by omega : rp * tm < rm * tp)
        linarith
      exact mul_pos hep_pos hdiff_pos
    have ha_pos : (0 : ℤ) < 2 * (a : ℤ) := by omega
    have hmul_pos : (0 : ℤ) < (2 * (a : ℤ)) * F1Int x y := by linarith [hF1_id]
    exact pos_of_mul_pos_right hmul_pos ha_pos.le
  have hF1_ne : F1Int x y ≠ 0 := hF1_pos.ne'
  -- Bound `chartHeightNat x y z`
  have hcop_2a : ∀ u : ℕ, Nat.Coprime (toricVal M u) (2 * a) := by
    intro u
    refine Nat.coprime_of_dvd' fun p _ h1 h2 => ?_
    have hM_dvd : 2 * a ∣ M := ⟨toricPrimeProd, rfl⟩
    have hpM : p ∣ M * u := dvd_mul_of_dvd_left (dvd_trans h2 hM_dvd) u
    have hp1 : p ∣ (1 + M * u) - M * u := Nat.dvd_sub h1 hpM
    rwa [Nat.add_sub_cancel] at hp1
  have hcop_epem_2a : Nat.Coprime (ep * em) (2 * a) :=
    (hcop_2a (w 0)).mul_left (hcop_2a (w 1))
  have hcop_epem_2 : Nat.Coprime (ep * em) 2 :=
    hcop_epem_2a.coprime_dvd_right ⟨a, rfl⟩
  have hnat_F1 : 2 * a * (F1Int x y).natAbs = (ep * em) * (rm * tp - rp * tm) := by
    have hlt : rp * tm ≤ rm * tp := by omega
    have hcast_eq : ((2 * a * (F1Int x y).natAbs : ℕ) : ℤ) =
        (((ep * em) * (rm * tp - rp * tm) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hlt] at hF1_id ⊢
      rw [abs_of_nonneg hF1_pos.le]
      linarith
    exact Int.ofNat.inj hcast_eq
  have hnat_F2 : 2 * (F2Int x y z).natAbs = (ep * em) * (rp * tm + rm * tp) := by
    have hF2_pos : 0 ≤ F2Int x y z := by
      have : (0 : ℤ) ≤ 2 * F2Int x y z := by rw [hF2_id]; positivity
      omega
    have hcast_eq : ((2 * (F2Int x y z).natAbs : ℕ) : ℤ) =
        (((ep * em) * (rp * tm + rm * tp) : ℕ) : ℤ) := by
      push_cast at hF2_id ⊢
      rw [abs_of_nonneg hF2_pos]
      linarith
    exact Int.ofNat.inj hcast_eq
  have hdvd_F1 : ep * em ∣ (F1Int x y).natAbs :=
    hcop_epem_2a.dvd_of_dvd_mul_left ⟨rm * tp - rp * tm, hnat_F1⟩
  have hdvd_F2 : ep * em ∣ (F2Int x y z).natAbs :=
    hcop_epem_2.dvd_of_dvd_mul_left ⟨rp * tm + rm * tp, hnat_F2⟩
  have hdvd_gcd : ep * em ∣ Int.gcd (F1Int x y) (F2Int x y z) :=
    Nat.dvd_gcd hdvd_F1 hdvd_F2
  have hgcd_pos : 0 < Int.gcd (F1Int x y) (F2Int x y z) :=
    Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hF1_ne)
  have he_ge : ep * em ≤ Int.gcd (F1Int x y) (F2Int x y z) :=
    Nat.le_of_dvd hgcd_pos hdvd_gcd
  have hnorm_x : MaxNorm2 x ≤ 32 * M ^ 2 * 2 ^ (2 * al + ga) := by
    have hx1_nn : 0 ≤ x.1 := by
      have : (0 : ℤ) ≤ 2 * x.1 := by rw [hx1_eq]; positivity
      omega
    have hx2_nn : 0 ≤ x.2 := hcan_x.2.elim le_of_lt (fun h => by omega)
    have hup_ub : ep * rp ≤ 32 * M ^ 2 * 2 ^ (2 * al + ga) := by
      calc ep * rp ≤ (2 * M * 2 ^ (2 * be)) * (2 * M * 2 ^ (2 * (al - be) + ga + 3)) :=
            Nat.mul_le_mul h0_hi h2_hi
        _ = 4 * M ^ 2 * (2 ^ (2 * be) * 2 ^ (2 * (al - be) + ga + 3)) := by ring
        _ = 4 * M ^ 2 * (2 ^ (2 * al + ga) * 2 ^ 3) := by rw [← pow_add, hexp_up, pow_add]
        _ = 32 * M ^ 2 * 2 ^ (2 * al + ga) := by norm_num; ring
    have hx1_le : x.1.natAbs ≤ ep * rp := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg hx1_nn]
      have : ((em * rm : ℕ) : ℤ) ≤ ((ep * rp : ℕ) : ℤ) := Int.ofNat_le.mpr hup_gt_um.le
      linarith
    have hx2_le : x.2.natAbs ≤ ep * rp := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg hx2_nn]
      have hmul : 2 * x.2 ≤ 2 * (a : ℤ) * x.2 :=
        mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ 2 * (a : ℤ)) hx2_nn
      have hnn_um : (0 : ℤ) ≤ ((em * rm : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith [hx2_eq]
    exact (max_le hx1_le hx2_le).trans hup_ub
  have hnorm_y : MaxNorm2 y ≤ 256 * M ^ 2 * 2 ^ (2 * al + k2) := by
    have hy1_nn : 0 ≤ y.1 := by
      have : (0 : ℤ) ≤ 2 * y.1 := by rw [hy1_eq]; positivity
      omega
    have hy2_nn : 0 ≤ y.2 := hcan_y.2.elim le_of_lt (fun h => by omega)
    have hvp_ub : ep * tp ≤ 256 * M ^ 2 * 2 ^ (2 * al + k2) := by
      calc ep * tp ≤ (2 * M * 2 ^ (2 * be)) * (2 * M * 2 ^ (2 * (al - be) + k2 + 6)) :=
            Nat.mul_le_mul h0_hi h4_hi
        _ = 4 * M ^ 2 * (2 ^ (2 * be) * 2 ^ (2 * (al - be) + k2 + 6)) := by ring
        _ = 4 * M ^ 2 * (2 ^ (2 * al + k2) * 2 ^ 6) := by rw [← pow_add, hexp_vp, pow_add]
        _ = 256 * M ^ 2 * 2 ^ (2 * al + k2) := by norm_num; ring
    have hy1_le : y.1.natAbs ≤ ep * tp := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg hy1_nn]
      have : ((em * tm : ℕ) : ℤ) ≤ ((ep * tp : ℕ) : ℤ) := Int.ofNat_le.mpr hvp_gt_vm.le
      linarith
    have hy2_le : y.2.natAbs ≤ ep * tp := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg hy2_nn]
      have hmul : 2 * y.2 ≤ 2 * (a : ℤ) * y.2 :=
        mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ 2 * (a : ℤ)) hy2_nn
      have hnn_vm : (0 : ℤ) ≤ ((em * tm : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith [hy2_eq]
    exact (max_le hy1_le hy2_le).trans hvp_ub
  have hnorm_z : MaxNorm2 z = a ^ 2 := by
    dsimp [MaxNorm2, z]
    have h1 : ((a : ℤ) ^ 2).natAbs = a ^ 2 := by simp [Int.natAbs_pow]
    have h2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
    rw [h1]; exact max_eq_left h2
  have hrmtp_ub : rm * tp ≤ 256 * M ^ 2 * 2 ^ (2 * (al - be) + ga + k2) := by
    have hex2 : ga + (2 * (al - be) + k2 + 6) = (2 * (al - be) + ga + k2) + 6 := by omega
    calc rm * tp ≤ (2 * M * 2 ^ ga) * (2 * M * 2 ^ (2 * (al - be) + k2 + 6)) :=
          Nat.mul_le_mul h3_hi h4_hi
      _ = 4 * M ^ 2 * (2 ^ ga * 2 ^ (2 * (al - be) + k2 + 6)) := by ring
      _ = 4 * M ^ 2 * (2 ^ (2 * (al - be) + ga + k2) * 2 ^ 6) := by rw [← pow_add, hex2, pow_add]
      _ = 256 * M ^ 2 * 2 ^ (2 * (al - be) + ga + k2) := by norm_num; ring
  have hmax_F12 : max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs ≤
      192 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2) := by
    rw [hnorm_z, max_le_iff]
    constructor
    · have h1 : 2 * a * (F1Int x y).natAbs ≤ (ep * em) * (rm * tp) := by
        rw [hnat_F1]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hmul_a : 2 * ((F1Int x y).natAbs * a ^ 2) ≤
          2 * (128 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by
        calc 2 * ((F1Int x y).natAbs * a ^ 2)
            = (2 * a * (F1Int x y).natAbs) * a := by ring
          _ ≤ ((ep * em) * (rm * tp)) * a := Nat.mul_le_mul_right a h1
          _ ≤ ((ep * em) * (256 * M ^ 2 * 2 ^ (2 * (al - be) + ga + k2))) * a :=
              Nat.mul_le_mul_right a (Nat.mul_le_mul_left _ hrmtp_ub)
          _ = 2 * (128 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by ring
      have h128 := Nat.le_of_mul_le_mul_left hmul_a (by norm_num : 0 < 2)
      calc (F1Int x y).natAbs * a ^ 2
          ≤ 128 * (a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by
            simpa [mul_assoc] using h128
        _ ≤ 192 * (a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = 192 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2) := by ring
    · have h2 : 2 * (rp * tm + rm * tp) ≤ 3 * (rm * tp) := by omega
      have h4 : 4 * (F2Int x y z).natAbs ≤
          4 * (192 * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by
        calc 4 * (F2Int x y z).natAbs
            = 2 * (2 * (F2Int x y z).natAbs) := by ring
          _ = (ep * em) * (2 * (rp * tm + rm * tp)) := by rw [hnat_F2]; ring
          _ ≤ (ep * em) * (3 * (rm * tp)) := Nat.mul_le_mul_left _ h2
          _ ≤ (ep * em) * (3 * (256 * M ^ 2 * 2 ^ (2 * (al - be) + ga + k2))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hrmtp_ub)
          _ = 4 * (192 * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by ring
      have h5 := Nat.le_of_mul_le_mul_left h4 (by norm_num : 0 < 4)
      calc (F2Int x y z).natAbs
          ≤ 1 * (192 * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) := by
            simpa only [one_mul] using h5
        _ ≤ a * (192 * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) :=
            Nat.mul_le_mul_right _ ha
        _ = 192 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2) := by ring
  refine ⟨hcan_x, hcan_y, hcan_z, hF1_ne, ?_⟩
  unfold chartHeightNat
  refine (Nat.div_le_div_left he_ge (Nat.mul_pos (by dsimp [ep, toricVal]; omega)
    (by dsimp [em, toricVal]; omega))).trans ?_
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos (by dsimp [ep, toricVal]; omega)
    (by dsimp [em, toricVal]; omega))]
  refine le_trans ?_ (Nat.le_add_right _ _)
  calc MaxNorm2 x * MaxNorm2 y * MaxNorm2 z *
          max ((F1Int x y).natAbs * MaxNorm2 z) (F2Int x y z).natAbs
      ≤ (32 * M ^ 2 * 2 ^ (2 * al + ga)) * (256 * M ^ 2 * 2 ^ (2 * al + k2)) * a ^ 2 *
          (192 * a * M ^ 2 * (ep * em) * 2 ^ (2 * (al - be) + ga + k2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnorm_x hnorm_y) hnorm_z.le) hmax_F12
    _ = 1572864 * a ^ 3 * M ^ 6 *
          (2 ^ (2 * al + ga) * 2 ^ (2 * al + k2) * 2 ^ (2 * (al - be) + ga + k2)) * (ep * em) := by
        ring
    _ = 1572864 * a ^ 3 * M ^ 6 * 2 ^ (2 * M0) * (ep * em) := by
        have hexp_tot : (2 * al + ga) + (2 * al + k2) + (2 * (al - be) + ga + k2) = 2 * M0 := by
          dsimp [k2]; omega
        rw [← pow_add, ← pow_add, hexp_tot]
    _ = (ep * em) * (1572864 * a ^ 3 * M ^ 6 * 2 ^ (2 * M0)) := by ring

private lemma toric_global_injective {a M0 al₁ be₁ ga₁ al₂ be₂ ga₂ : ℕ} (ha : 1 ≤ a)
    {w₁ w₂ : Fin 6 → ℕ}
    (hw₁ : ∀ l : Fin 6, w₁ l ∈ Finset.Icc (2 ^ toricExponents M0 al₁ be₁ ga₁ l)
      (2 * 2 ^ toricExponents M0 al₁ be₁ ga₁ l - 1))
    (hw₂ : ∀ l : Fin 6, w₂ l ∈ Finset.Icc (2 ^ toricExponents M0 al₂ be₂ ga₂ l)
      (2 * 2 ^ toricExponents M0 al₂ be₂ ga₂ l - 1))
    (hg₁ : ToricGood9 (2 * a * toricPrimeProd) w₁)
    (hg₂ : ToricGood9 (2 * a * toricPrimeProd) w₂)
    (hx_eq : toricX a (2 * a * toricPrimeProd) w₁ = toricX a (2 * a * toricPrimeProd) w₂)
    (hy_eq : toricY a (2 * a * toricPrimeProd) w₁ = toricY a (2 * a * toricPrimeProd) w₂) :
    (al₁, be₁, ga₁) = (al₂, be₂, ga₂) ∧ w₁ = w₂ := by
  let M := 2 * a * toricPrimeProd
  have hM_pos : 0 < M := Nat.mul_pos (by omega) toricPrimeProd_pos
  obtain ⟨_, _, hx1_add, hx1_sub⟩ := toricX_reconstruct (a := a) (k := toricPrimeProd) w₁
  obtain ⟨_, _, hx2_add, hx2_sub⟩ := toricX_reconstruct (a := a) (k := toricPrimeProd) w₂
  obtain ⟨_, _, hy1_add, hy1_sub⟩ := toricY_reconstruct (a := a) (k := toricPrimeProd) w₁
  obtain ⟨_, _, hy2_add, hy2_sub⟩ := toricY_reconstruct (a := a) (k := toricPrimeProd) w₂
  have hup_eq : toricVal M (w₁ 0) * toricVal M (w₁ 2) =
      toricVal M (w₂ 0) * toricVal M (w₂ 2) := by
    have hcast : ((toricVal M (w₁ 0) * toricVal M (w₁ 2) : ℕ) : ℤ) =
        ((toricVal M (w₂ 0) * toricVal M (w₂ 2) : ℕ) : ℤ) := by
      rw [← hx1_add, ← hx2_add, hx_eq]
    exact_mod_cast hcast
  have hum_eq : toricVal M (w₁ 1) * toricVal M (w₁ 3) =
      toricVal M (w₂ 1) * toricVal M (w₂ 3) := by
    have hcast : ((toricVal M (w₁ 1) * toricVal M (w₁ 3) : ℕ) : ℤ) =
        ((toricVal M (w₂ 1) * toricVal M (w₂ 3) : ℕ) : ℤ) := by
      rw [← hx1_sub, ← hx2_sub, hx_eq]
    exact_mod_cast hcast
  have hvp_eq : toricVal M (w₁ 0) * toricVal M (w₁ 4) =
      toricVal M (w₂ 0) * toricVal M (w₂ 4) := by
    have hcast : ((toricVal M (w₁ 0) * toricVal M (w₁ 4) : ℕ) : ℤ) =
        ((toricVal M (w₂ 0) * toricVal M (w₂ 4) : ℕ) : ℤ) := by
      rw [← hy1_add, ← hy2_add, hy_eq]
    exact_mod_cast hcast
  have hvm_eq : toricVal M (w₁ 1) * toricVal M (w₁ 5) =
      toricVal M (w₂ 1) * toricVal M (w₂ 5) := by
    have hcast : ((toricVal M (w₁ 1) * toricVal M (w₁ 5) : ℕ) : ℤ) =
        ((toricVal M (w₂ 1) * toricVal M (w₂ 5) : ℕ) : ℤ) := by
      rw [← hy1_sub, ← hy2_sub, hy_eq]
    exact_mod_cast hcast
  have hep_eq : toricVal M (w₁ 0) = toricVal M (w₂ 0) := by
    have hg_l : Nat.gcd (toricVal M (w₁ 0) * toricVal M (w₁ 2))
        (toricVal M (w₁ 0) * toricVal M (w₁ 4)) = toricVal M (w₁ 0) := by
      rw [Nat.gcd_mul_left, hg₁.2.2.2.2.2.2.2.1, mul_one]
    have hg_r : Nat.gcd (toricVal M (w₂ 0) * toricVal M (w₂ 2))
        (toricVal M (w₂ 0) * toricVal M (w₂ 4)) = toricVal M (w₂ 0) := by
      rw [Nat.gcd_mul_left, hg₂.2.2.2.2.2.2.2.1, mul_one]
    rw [← hg_l, ← hg_r, hup_eq, hvp_eq]
  have hem_eq : toricVal M (w₁ 1) = toricVal M (w₂ 1) := by
    have hg_l : Nat.gcd (toricVal M (w₁ 1) * toricVal M (w₁ 3))
        (toricVal M (w₁ 1) * toricVal M (w₁ 5)) = toricVal M (w₁ 1) := by
      rw [Nat.gcd_mul_left, hg₁.2.2.2.2.2.2.2.2, mul_one]
    have hg_r : Nat.gcd (toricVal M (w₂ 1) * toricVal M (w₂ 3))
        (toricVal M (w₂ 1) * toricVal M (w₂ 5)) = toricVal M (w₂ 1) := by
      rw [Nat.gcd_mul_left, hg₂.2.2.2.2.2.2.2.2, mul_one]
    rw [← hg_l, ← hg_r, hum_eq, hvm_eq]
  have hrp_eq : toricVal M (w₁ 2) = toricVal M (w₂ 2) :=
    Nat.eq_of_mul_eq_mul_left (by dsimp [toricVal]; omega) (hep_eq ▸ hup_eq)
  have hrm_eq : toricVal M (w₁ 3) = toricVal M (w₂ 3) :=
    Nat.eq_of_mul_eq_mul_left (by dsimp [toricVal]; omega) (hem_eq ▸ hum_eq)
  have htp_eq : toricVal M (w₁ 4) = toricVal M (w₂ 4) :=
    Nat.eq_of_mul_eq_mul_left (by dsimp [toricVal]; omega) (hep_eq ▸ hvp_eq)
  have htm_eq : toricVal M (w₁ 5) = toricVal M (w₂ 5) :=
    Nat.eq_of_mul_eq_mul_left (by dsimp [toricVal]; omega) (hem_eq ▸ hvm_eq)
  have hval_inj : ∀ {u v : ℕ}, toricVal M u = toricVal M v → u = v := by
    intro u v h
    dsimp [toricVal] at h
    exact Nat.eq_of_mul_eq_mul_left hM_pos (by omega)
  have hw_eq : w₁ = w₂ := by
    ext l; fin_cases l
    · exact hval_inj hep_eq
    · exact hval_inj hem_eq
    · exact hval_inj hrp_eq
    · exact hval_inj hrm_eq
    · exact hval_inj htp_eq
    · exact hval_inj htm_eq
  subst hw_eq
  have h_exp : ∀ l : Fin 6,
      toricExponents M0 al₁ be₁ ga₁ l = toricExponents M0 al₂ be₂ ga₂ l := by
    intro l
    obtain ⟨hl1, hr1⟩ := Finset.mem_Icc.mp (hw₁ l)
    obtain ⟨hl2, hr2⟩ := Finset.mem_Icc.mp (hw₂ l)
    have hp1 : 1 ≤ 2 ^ toricExponents M0 al₁ be₁ ga₁ l := Nat.one_le_pow _ 2 (by norm_num)
    have hp2 : 1 ≤ 2 ^ toricExponents M0 al₂ be₂ ga₂ l := Nat.one_le_pow _ 2 (by norm_num)
    exact dyadic_exp_unique ⟨hl1, by omega⟩ ⟨hl2, by omega⟩
  have h0 := h_exp 0; simp only [toricExponents_zero] at h0
  have h1 := h_exp 1; simp only [toricExponents_one] at h1
  have h3 := h_exp 3; simp only [toricExponents_three] at h3
  have hal_eq : al₁ = al₂ := by omega
  have hbe_eq : be₁ = be₂ := by omega
  have hga_eq : ga₁ = ga₂ := by omega
  subst hal_eq hbe_eq hga_eq
  exact ⟨rfl, rfl⟩

private lemma eval_toricMvPolySection20_of_xy {a M : ℕ} {v : Fin 6 → ℚ} {x y : ℤ × ℤ}
    (hx0 : MvPolynomial.eval v (toricPolyX0 M) = (x.1 : ℚ))
    (hx1 : MvPolynomial.eval v (toricPolyX1 a M) = (x.2 : ℚ))
    (hy0 : MvPolynomial.eval v (toricPolyY0 M) = (y.1 : ℚ))
    (hy1 : MvPolynomial.eval v (toricPolyY1 a M) = (y.2 : ℚ)) (i : Fin 20) :
    MvPolynomial.eval v (toricMvPolySection20 a M i) =
      (intSection20 x y ((a : ℤ) ^ 2, 1)
        (F1Int x y, F2Int x y ((a : ℤ) ^ 2, 1)) i : ℚ) := by
  have hw0 : MvPolynomial.eval v (toricPolyW0 a M) = (F1Int x y : ℚ) := by
    unfold toricPolyW0 F1Int
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, hx0, hx1, hy0, hy1]
    push_cast; ring
  have hw1 : MvPolynomial.eval v (toricPolyW1 a M) = (F2Int x y ((a : ℤ) ^ 2, 1) : ℚ) := by
    unfold toricPolyW1 F2Int
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C, hx0, hx1, hy0, hy1]
    push_cast; ring
  have hz0 : MvPolynomial.eval v (MvPolynomial.C ((a : ℚ) ^ 2)) = ((a : ℤ) ^ 2 : ℚ) := by
    rw [MvPolynomial.eval_C]; push_cast; rfl
  rcases i with ⟨n, hn⟩
  interval_cases n <;>
    (simp only [toricMvPolySection20, intSection20,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, hx0, hx1, hy0, hy1, hw0, hw1, hz0];
     push_cast; simp only [mul_one])

private lemma eval_toricMvPolySection20 {a : ℕ} (ha : 1 ≤ a) (w : Fin 6 → ℕ) (i : Fin 20) :
    let M := 2 * a * toricPrimeProd
    MvPolynomial.eval (fun l : Fin 6 => (w l : ℚ)) (toricMvPolySection20 a M i) =
      (intSection20 (toricX a M w) (toricY a M w) ((a : ℤ) ^ 2, 1)
        (F1Int (toricX a M w) (toricY a M w),
         F2Int (toricX a M w) (toricY a M w) ((a : ℤ) ^ 2, 1)) i : ℚ) := by
  intro M
  obtain ⟨hx1_eq, hx2_eq, _, _⟩ := toricX_reconstruct (a := a) (k := toricPrimeProd) w
  obtain ⟨hy1_eq, hy2_eq, _, _⟩ := toricY_reconstruct (a := a) (k := toricPrimeProd) w
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he1 : MvPolynomial.eval (fun l : Fin 6 => (w l : ℚ)) 1 = 1 := map_one _
  have htv : ∀ l : Fin 6, (1 : ℚ) + (M : ℚ) * (w l : ℚ) = (toricVal M (w l) : ℚ) := by
    intro l; dsimp [toricVal]; push_cast; ring
  apply eval_toricMvPolySection20_of_xy
  · unfold toricPolyX0
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, he1,
      MvPolynomial.eval_C, MvPolynomial.eval_X, htv]
    have hc : (2 : ℚ) * ((toricX a M w).1 : ℚ) =
        (toricVal M (w 0) : ℚ) * (toricVal M (w 2) : ℚ) +
          (toricVal M (w 1) : ℚ) * (toricVal M (w 3) : ℚ) := by exact_mod_cast hx1_eq
    rw [← hc, one_div, inv_mul_cancel_left₀ (by norm_num)]
  · unfold toricPolyX1
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_sub,
      he1, MvPolynomial.eval_C, MvPolynomial.eval_X, htv]
    have hc : (2 * (a : ℚ)) * ((toricX a M w).2 : ℚ) =
        (toricVal M (w 0) : ℚ) * (toricVal M (w 2) : ℚ) -
          (toricVal M (w 1) : ℚ) * (toricVal M (w 3) : ℚ) := by exact_mod_cast hx2_eq
    rw [← hc, one_div, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) ha_ne)]
  · unfold toricPolyY0
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, he1,
      MvPolynomial.eval_C, MvPolynomial.eval_X, htv]
    have hc : (2 : ℚ) * ((toricY a M w).1 : ℚ) =
        (toricVal M (w 0) : ℚ) * (toricVal M (w 4) : ℚ) +
          (toricVal M (w 1) : ℚ) * (toricVal M (w 5) : ℚ) := by exact_mod_cast hy1_eq
    rw [← hc, one_div, inv_mul_cancel_left₀ (by norm_num)]
  · unfold toricPolyY1
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_sub,
      he1, MvPolynomial.eval_C, MvPolynomial.eval_X, htv]
    have hc : (2 * (a : ℚ)) * ((toricY a M w).2 : ℚ) =
        (toricVal M (w 0) : ℚ) * (toricVal M (w 4) : ℚ) -
          (toricVal M (w 1) : ℚ) * (toricVal M (w 5) : ℚ) := by exact_mod_cast hy2_eq
    rw [← hc, one_div, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) ha_ne)]

private lemma toric_box_good_card {a i0 M0 al be ga : ℕ}
    {Q_poly : MvPolynomial (Fin 6) ℚ} (ha1 : 1 ≤ a) (hQ_ne : Q_poly ≠ 0)
    (hM_le_i0 : 200 * (2 * a * toricPrimeProd) ≤ 2 ^ i0)
    (hD_le_i0 : 20 * ((∑ l : Fin 6, Q_poly.degreeOf l) + 1) ≤ 2 ^ i0)
    (hbe0 : i0 ≤ be) (hbe_al : be ≤ al) (hal : al ≤ M0 / 6)
    (hga0 : i0 ≤ ga) (hga : ga ≤ M0 / 6) :
    let M := 2 * a * toricPrimeProd
    let S : Fin 6 → Finset ℕ := fun l =>
      Finset.Icc (2 ^ toricExponents M0 al be ga l)
        (2 * 2 ^ toricExponents M0 al be ga l - 1)
    2 ^ (2 * M0 + 8) ≤
      ((Fintype.piFinset S).filter fun w =>
        ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0).card := by
  intro M S
  have hL_ge : ∀ l : Fin 6, i0 ≤ toricExponents M0 al be ga l := by
    rintro ⟨n, hn⟩
    interval_cases n <;> (dsimp [toricExponents]; omega)
  have hS_card : ∀ l : Fin 6, (S l).card = 2 ^ toricExponents M0 al be ga l := by
    intro l
    dsimp [S]
    have hp : 1 ≤ 2 ^ toricExponents M0 al be ga l := Nat.one_le_pow _ 2 (by norm_num)
    rw [Nat.card_Icc]; omega
  have hsum_L : (∑ l : Fin 6, toricExponents M0 al be ga l) = 2 * M0 + 9 := by
    rw [Fin.sum_univ_six]
    simp only [toricExponents_zero, toricExponents_one, toricExponents_two,
      toricExponents_three, toricExponents_four, toricExponents_five]
    omega
  have hpi_card : (Fintype.piFinset S).card = 2 ^ (2 * M0 + 9) := by
    rw [Fintype.card_piFinset]
    calc (∏ l : Fin 6, (S l).card)
        = ∏ l : Fin 6, 2 ^ toricExponents M0 al be ga l :=
          Finset.prod_congr rfl fun l _ => hS_card l
      _ = 2 ^ (∑ l : Fin 6, toricExponents M0 al be ga l) := by
          rw [Fin.prod_univ_six, Fin.sum_univ_six]
          simp only [pow_add]
      _ = 2 ^ (2 * M0 + 9) := by rw [hsum_L]
  have hpair_bad : ∀ (i₁ i₂ : Fin 6), i₁ ≠ i₂ →
      (((Fintype.piFinset S).filter fun w =>
        ¬ Nat.Coprime (toricVal M (w i₁)) (toricVal M (w i₂))).card : ℝ) ≤
        (1 / 20 : ℝ) * ((Fintype.piFinset S).card : ℝ) := by
    intro i₁ i₂ hne
    rw [card_piFinset_pair_filter_le hne
      (fun u v => ¬ Nat.Coprime (toricVal M u) (toricVal M v))]
    rw [Nat.cast_mul]
    have hN1 : 200 * M ≤ 2 ^ toricExponents M0 al be ga i₁ :=
      hM_le_i0.trans (Nat.pow_le_pow_right (by norm_num) (hL_ge i₁))
    have hN2 : 200 * M ≤ 2 ^ toricExponents M0 al be ga i₂ :=
      hM_le_i0.trans (Nat.pow_le_pow_right (by norm_num) (hL_ge i₂))
    have h2d := card_not_coprime_ap_le ha1 hN1 hN2
    have hprod_split : ((Fintype.piFinset S).card : ℝ) =
        ((S i₁).card : ℝ) * ((S i₂).card : ℝ) *
          ((∏ l ∈ Finset.univ.filter (fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂), (S l).card : ℕ) : ℝ) := by
      rw [Fintype.card_piFinset]
      have huniv : (Finset.univ : Finset (Fin 6)) =
          insert i₁ (insert i₂ (Finset.univ.filter fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂)) := by
        ext l
        by_cases h1 : l = i₁
        · simp [h1]
        · by_cases h2 : l = i₂
          · simp [h2]
          · simp [h1, h2]
      conv_lhs => rw [huniv]
      rw [Finset.prod_insert (by simp [hne]), Finset.prod_insert (by simp)]
      simp only [Nat.cast_mul]; ring
    rw [hprod_split, hS_card i₁, hS_card i₂]
    have hrest_nn : (0 : ℝ) ≤
        ((∏ l ∈ Finset.univ.filter (fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂), (S l).card : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right h2d hrest_nn
    change (((S i₁ ×ˢ S i₂).filter fun uv =>
        ¬ Nat.Coprime (toricVal M uv.1) (toricVal M uv.2)).card : ℝ) *
        ((∏ l ∈ Finset.univ.filter (fun l : Fin 6 => l ≠ i₁ ∧ l ≠ i₂), (S l).card : ℕ) : ℝ) ≤ _ at hmul
    linarith
  have hsz_bad : (((Fintype.piFinset S).filter fun w =>
      MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly = 0).card : ℝ) ≤
        (1 / 20 : ℝ) * ((Fintype.piFinset S).card : ℝ) := by
    let Sq : Fin 6 → Finset ℚ := fun l => (S l).image Nat.cast
    have hSq_card : ∀ l : Fin 6, (Sq l).card = (S l).card := fun l =>
      Finset.card_image_of_injective _ Nat.cast_injective
    have hinj_pi : ((Fintype.piFinset S).filter fun w =>
        MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly = 0).card ≤
        ((Fintype.piFinset Sq).filter fun x => MvPolynomial.eval x Q_poly = 0).card := by
      let φ : (Fin 6 → ℕ) → (Fin 6 → ℚ) := fun w l => (w l : ℚ)
      have hφ_inj : Function.Injective φ := fun w₁ w₂ h =>
        funext fun l => Nat.cast_injective (congrFun h l)
      calc ((Fintype.piFinset S).filter fun w =>
              MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly = 0).card
          = (((Fintype.piFinset S).filter fun w =>
              MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly = 0).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ ((Fintype.piFinset Sq).filter fun x => MvPolynomial.eval x Q_poly = 0).card := by
            refine Finset.card_le_card (Finset.image_subset_iff.mpr fun w hw => ?_)
            obtain ⟨hpi, hz⟩ := Finset.mem_filter.mp hw
            rw [Fintype.mem_piFinset] at hpi
            exact Finset.mem_filter.mpr
              ⟨Fintype.mem_piFinset.mpr fun l => Finset.mem_image_of_mem _ (hpi l), hz⟩
    have hsz := MvPolynomial.schwartz_zippel_sum_degreeOf hQ_ne Sq
    have hprod_pos_nn : (0 : ℚ≥0) < ∏ l : Fin 6, ((Sq l).card : ℚ≥0) := by
      refine Finset.prod_pos fun l _ => ?_
      rw [hSq_card, hS_card]
      positivity
    have hsz' : (((Fintype.piFinset Sq).filter fun x =>
          MvPolynomial.eval x Q_poly = 0).card : ℚ≥0) ≤
        (∑ l : Fin 6, ((Q_poly.degreeOf l : ℚ≥0) / ((Sq l).card : ℚ≥0))) *
          ∏ l : Fin 6, ((Sq l).card : ℚ≥0) :=
      (div_le_iff₀ hprod_pos_nn).mp hsz
    let D_sum : ℕ := ∑ l : Fin 6, Q_poly.degreeOf l
    have hsum_deg_le : (∑ l : Fin 6, ((Q_poly.degreeOf l : ℚ≥0) / ((Sq l).card : ℚ≥0))) ≤
        (1 / 20 : ℚ≥0) := by
      have h2i0_pos : (0 : ℚ≥0) < ((2 ^ i0 : ℕ) : ℚ≥0) := by positivity
      calc (∑ l : Fin 6, ((Q_poly.degreeOf l : ℚ≥0) / ((Sq l).card : ℚ≥0)))
          ≤ ∑ l : Fin 6, ((Q_poly.degreeOf l : ℚ≥0) / ((2 ^ i0 : ℕ) : ℚ≥0)) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [hSq_card, hS_card]
            have hle_c : ((2 ^ i0 : ℕ) : ℚ≥0) ≤ ((2 ^ toricExponents M0 al be ga l : ℕ) : ℚ≥0) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (hL_ge l)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2i0_pos hle_c
        _ = (D_sum : ℚ≥0) / ((2 ^ i0 : ℕ) : ℚ≥0) := by
            rw [← Finset.sum_div]; dsimp [D_sum]; push_cast; rfl
        _ ≤ (1 / 20 : ℚ≥0) := by
            rw [div_le_iff₀ h2i0_pos]
            have hq : (D_sum : ℚ) ≤ (1 / 20 : ℚ) * ((2 ^ i0 : ℕ) : ℚ) := by
              have hcast : (20 : ℚ) * ((D_sum : ℚ) + 1) ≤ ((2 ^ i0 : ℕ) : ℚ) := by
                exact_mod_cast hD_le_i0
              linarith
            exact_mod_cast hq
    have hsz_real : (((Fintype.piFinset Sq).filter fun x =>
          MvPolynomial.eval x Q_poly = 0).card : ℝ) ≤
        (1 / 20 : ℝ) * ((Fintype.piFinset S).card : ℝ) := by
      have h1_sq : (((Fintype.piFinset Sq).filter fun x =>
            MvPolynomial.eval x Q_poly = 0).card : ℚ≥0) ≤
          (1 / 20 : ℚ≥0) * ∏ l : Fin 6, ((Sq l).card : ℚ≥0) :=
        hsz'.trans (mul_le_mul_of_nonneg_right hsum_deg_le hprod_pos_nn.le)
      have hprod_eq : (∏ l : Fin 6, ((Sq l).card : ℚ≥0)) = ∏ l : Fin 6, ((S l).card : ℚ≥0) :=
        Finset.prod_congr rfl fun l _ => by rw [hSq_card l]
      rw [hprod_eq] at h1_sq
      have h2 : (((Fintype.piFinset Sq).filter fun x =>
            MvPolynomial.eval x Q_poly = 0).card : ℚ) ≤
          (1 / 20 : ℚ) * ((Fintype.piFinset S).card : ℚ) := by
        rw [Fintype.card_piFinset]
        exact_mod_cast h1_sq
      have h2_nat : 20 * ((Fintype.piFinset Sq).filter fun x =>
            MvPolynomial.eval x Q_poly = 0).card ≤ (Fintype.piFinset S).card := by
        have h2q : (20 : ℚ) * (((Fintype.piFinset Sq).filter fun x =>
              MvPolynomial.eval x Q_poly = 0).card : ℚ) ≤ ((Fintype.piFinset S).card : ℚ) := by
          linarith
        exact_mod_cast h2q
      have h2_r : (20 : ℝ) * (((Fintype.piFinset Sq).filter fun x =>
            MvPolynomial.eval x Q_poly = 0).card : ℝ) ≤ ((Fintype.piFinset S).card : ℝ) := by
        exact_mod_cast h2_nat
      linarith
    exact (by exact_mod_cast hinj_pi : _ ≤ _).trans hsz_real
  let Good := (Fintype.piFinset S).filter fun w =>
    ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0
  let BadAll := (Fintype.piFinset S).filter fun w =>
    ¬ (ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0)
  have hpart : Good.card + BadAll.card = (Fintype.piFinset S).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Good, BadAll, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      · intro hw
        by_cases h : ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
  let Bad1 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 0)) (toricVal M (w 1))
  let Bad2 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 0)) (toricVal M (w 3))
  let Bad3 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 2)) (toricVal M (w 1))
  let Bad4 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 2)) (toricVal M (w 3))
  let Bad5 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 0)) (toricVal M (w 5))
  let Bad6 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 4)) (toricVal M (w 1))
  let Bad7 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 4)) (toricVal M (w 5))
  let Bad8 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 2)) (toricVal M (w 4))
  let Bad9 := (Fintype.piFinset S).filter fun w => ¬ Nat.Coprime (toricVal M (w 3)) (toricVal M (w 5))
  let BadSZ := (Fintype.piFinset S).filter fun w =>
    MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly = 0
  have hBad_sub : BadAll ⊆
      Bad1 ∪ (Bad2 ∪ (Bad3 ∪ (Bad4 ∪ (Bad5 ∪ (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ)))))))) := by
    intro w hw
    obtain ⟨hpi, hnot⟩ := Finset.mem_filter.mp hw
    simp only [Finset.mem_union, Bad1, Bad2, Bad3, Bad4, Bad5, Bad6, Bad7, Bad8, Bad9, BadSZ,
      Finset.mem_filter, hpi, true_and]
    unfold ToricGood9 at hnot
    by_contra hnone
    push Not at hnone
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, csz⟩ := hnone
    exact hnot ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, csz⟩
  have hBad_le_nat : BadAll.card ≤
      Bad1.card + Bad2.card + Bad3.card + Bad4.card + Bad5.card +
        Bad6.card + Bad7.card + Bad8.card + Bad9.card + BadSZ.card := by
    have h1 := Finset.card_le_card hBad_sub
    have u1 := Finset.card_union_le Bad1 (Bad2 ∪ (Bad3 ∪ (Bad4 ∪ (Bad5 ∪ (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ))))))))
    have u2 := Finset.card_union_le Bad2 (Bad3 ∪ (Bad4 ∪ (Bad5 ∪ (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ)))))))
    have u3 := Finset.card_union_le Bad3 (Bad4 ∪ (Bad5 ∪ (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ))))))
    have u4 := Finset.card_union_le Bad4 (Bad5 ∪ (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ)))))
    have u5 := Finset.card_union_le Bad5 (Bad6 ∪ (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ))))
    have u6 := Finset.card_union_le Bad6 (Bad7 ∪ (Bad8 ∪ (Bad9 ∪ BadSZ)))
    have u7 := Finset.card_union_le Bad7 (Bad8 ∪ (Bad9 ∪ BadSZ))
    have u8 := Finset.card_union_le Bad8 (Bad9 ∪ BadSZ)
    have u9 := Finset.card_union_le Bad9 BadSZ
    omega
  have hBad_real : (BadAll.card : ℝ) ≤ (1 / 2 : ℝ) * ((Fintype.piFinset S).card : ℝ) := by
    have b1 := hpair_bad 0 1 (by decide)
    have b2 := hpair_bad 0 3 (by decide)
    have b3 := hpair_bad 2 1 (by decide)
    have b4 := hpair_bad 2 3 (by decide)
    have b5 := hpair_bad 0 5 (by decide)
    have b6 := hpair_bad 4 1 (by decide)
    have b7 := hpair_bad 4 5 (by decide)
    have b8 := hpair_bad 2 4 (by decide)
    have b9 := hpair_bad 3 5 (by decide)
    have hcast : (BadAll.card : ℝ) ≤
        (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) + (Bad4.card : ℝ) +
          (Bad5.card : ℝ) + (Bad6.card : ℝ) + (Bad7.card : ℝ) + (Bad8.card : ℝ) +
          (Bad9.card : ℝ) + (BadSZ.card : ℝ) := by exact_mod_cast hBad_le_nat
    linarith [hsz_bad]
  have hGood_real : ((2 ^ (2 * M0 + 8) : ℕ) : ℝ) ≤ (Good.card : ℝ) := by
    have htot : (Good.card : ℝ) + (BadAll.card : ℝ) = ((2 ^ (2 * M0 + 9) : ℕ) : ℝ) := by
      rw [← hpi_card]; exact_mod_cast hpart
    have hhalf : ((2 ^ (2 * M0 + 9) : ℕ) : ℝ) = 2 * ((2 ^ (2 * M0 + 8) : ℕ) : ℝ) := by
      rw [show 2 * M0 + 9 = (2 * M0 + 8) + 1 by omega, pow_succ']; push_cast; ring
    rw [hhalf] at htot
    rw [hpi_card, hhalf] at hBad_real
    linarith
  exact_mod_cast hGood_real

/-- **Selected Smooth Split Square Fiber Lower Bound on `U ⊆ X(ℚ)`**:
On a single selected smooth split fiber `S_{[a² : 1]}` (`a ≥ 1`, off `E_C`), produces eventually
`≥ 2 c_U B (log B)³` (`c_U > 0`) thin points of bounded anticanonical height inside
`{ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }`. -/
theorem thin_split_fiber_zariski_open_lower_bound
    {U : Set Fano43Point} (hU : ContainsNonemptyZariskiOpen U) :
    ∃ c_U : ℝ, 0 < c_U ∧
      ∀ᶠ B : ℝ in atTop,
        2 * c_U * B * (Real.log B) ^ 3 ≤
          (({ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }).ncard : ℝ) := by
  obtain ⟨deg, G, hG, ⟨P₀, hP₀⟩, hsubU⟩ := hU
  obtain ⟨a, xs, ys, ha1, hF1_star, hev_star⟩ := exists_split_square_fiber_nonvanishing hG hP₀
  let M : ℕ := 2 * a * toricPrimeProd
  have hM_pos : 0 < M := Nat.mul_pos (by omega) toricPrimeProd_pos
  let Q_poly : MvPolynomial (Fin 6) ℚ := MvPolynomial.aeval (toricMvPolySection20 a M) G
  have hQ_ne : Q_poly ≠ 0 := by
    intro h0
    apply hev_star
    let α_star : Fin 6 → ℚ := fun l =>
      match l.val with
      | 0 => 0
      | 1 => 0
      | 2 => (((xs.1 : ℚ) + (a : ℚ) * (xs.2 : ℚ)) - 1) / (M : ℚ)
      | 3 => (((xs.1 : ℚ) - (a : ℚ) * (xs.2 : ℚ)) - 1) / (M : ℚ)
      | 4 => (((ys.1 : ℚ) + (a : ℚ) * (ys.2 : ℚ)) - 1) / (M : ℚ)
      | _ => (((ys.1 : ℚ) - (a : ℚ) * (ys.2 : ℚ)) - 1) / (M : ℚ)
    have hα0 : α_star 0 = 0 := rfl
    have hα1 : α_star 1 = 0 := rfl
    have hα2 : α_star 2 = (((xs.1 : ℚ) + (a : ℚ) * (xs.2 : ℚ)) - 1) / (M : ℚ) := rfl
    have hα3 : α_star 3 = (((xs.1 : ℚ) - (a : ℚ) * (xs.2 : ℚ)) - 1) / (M : ℚ) := rfl
    have hα4 : α_star 4 = (((ys.1 : ℚ) + (a : ℚ) * (ys.2 : ℚ)) - 1) / (M : ℚ) := rfl
    have hα5 : α_star 5 = (((ys.1 : ℚ) - (a : ℚ) * (ys.2 : ℚ)) - 1) / (M : ℚ) := rfl
    have hM_qne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have ha_qne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he1_star : MvPolynomial.eval α_star 1 = 1 := map_one _
    have hev0 : MvPolynomial.eval α_star Q_poly = 0 := by simp [h0]
    have hsec : (fun i => MvPolynomial.eval α_star (toricMvPolySection20 a M i)) =
        (fun i : Fin 20 =>
          (intSection20 xs ys ((a : ℤ) ^ 2, 1)
            (F1Int xs ys, F2Int xs ys ((a : ℤ) ^ 2, 1)) i : ℚ)) := by
      ext i
      apply eval_toricMvPolySection20_of_xy
      · unfold toricPolyX0
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, he1_star,
          MvPolynomial.eval_C, MvPolynomial.eval_X, hα0, hα1, hα2, hα3]
        field_simp [hM_qne]; ring
      · unfold toricPolyX1
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_sub,
          he1_star, MvPolynomial.eval_C, MvPolynomial.eval_X, hα0, hα1, hα2, hα3]
        field_simp [hM_qne, ha_qne]; ring
      · unfold toricPolyY0
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, he1_star,
          MvPolynomial.eval_C, MvPolynomial.eval_X, hα0, hα1, hα4, hα5]
        field_simp [hM_qne]; ring
      · unfold toricPolyY1
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, MvPolynomial.eval_sub,
          he1_star, MvPolynomial.eval_C, MvPolynomial.eval_X, hα0, hα1, hα4, hα5]
        field_simp [hM_qne, ha_qne]; ring
    rw [eval_aeval_mvPoly, hsec] at hev0
    exact hev0
  let D_sum : ℕ := ∑ l : Fin 6, Q_poly.degreeOf l
  obtain ⟨i0, hi0_ge24, hM_le_i0, hD_le_i0⟩ :
      ∃ i0 : ℕ, 24 ≤ i0 ∧ 200 * M ≤ 2 ^ i0 ∧ 20 * (D_sum + 1) ≤ 2 ^ i0 := by
    let N_min_req : ℕ := max (200 * M) (20 * (D_sum + 1)) + 24
    refine ⟨N_min_req, Nat.le_add_left 24 _, ?_, ?_⟩
    · exact (le_max_left _ _).trans ((Nat.le_add_right _ 24).trans Nat.lt_two_pow_self.le)
    · exact (le_max_right _ _).trans ((Nat.le_add_right _ 24).trans Nat.lt_two_pow_self.le)
  let C_H : ℕ := 1572864 * a ^ 3 * M ^ 6
  have hCH_pos : 0 < C_H := by
    dsimp [C_H]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))) (Nat.pow_pos hM_pos)
  have hbox_good_card : ∀ (M0 al be ga : ℕ),
      i0 ≤ be → be ≤ al → al ≤ M0 / 6 → i0 ≤ ga → ga ≤ M0 / 6 →
      let S : Fin 6 → Finset ℕ := fun l =>
        Finset.Icc (2 ^ toricExponents M0 al be ga l)
          (2 * 2 ^ toricExponents M0 al be ga l - 1)
      2 ^ (2 * M0 + 8) ≤
        ((Fintype.piFinset S).filter fun w =>
          ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0).card :=
    fun _ _ _ _ hbe0 hbe_al hal hga0 hga =>
      toric_box_good_card ha1 hQ_ne hM_le_i0 hD_le_i0 hbe0 hbe_al hal hga0 hga
  -- Choose `c_U` and construct the disjoint union of boxes across `(al, be, ga)` for large `B`
  let c_U : ℝ := 1 / (524288 * (C_H : ℝ) * (Real.log 2) ^ 3)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcU_pos : 0 < c_U := by
    dsimp [c_U]; positivity
  refine ⟨c_U, hcU_pos, ?_⟩
  let B_thresh : ℝ := max 16 ((C_H : ℝ) * ((2 : ℝ) ^ (24 * (i0 + 4))))
  filter_upwards [eventually_ge_atTop B_thresh] with B hB_ge
  have hB_ge16 : (16 : ℝ) ≤ B := le_trans (le_max_left _ _) hB_ge
  have hB_large : (C_H : ℝ) * ((2 : ℝ) ^ (24 * (i0 + 4))) ≤ B :=
    le_trans (le_max_right _ _) hB_ge
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  -- Define `M0 := Nat.floor (Real.log (B / C_H) / (2 * Real.log 2))`
  let r_exp : ℝ := Real.log (B / (C_H : ℝ)) / (2 * Real.log 2)
  have hr_exp_ge : (12 * (i0 + 4) : ℝ) ≤ r_exp := by
    dsimp [r_exp]
    have hdiv : ((2 : ℝ) ^ (24 * (i0 + 4))) ≤ B / (C_H : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hCH_pos)]
      linarith
    have hlog_le : Real.log ((2 : ℝ) ^ (24 * (i0 + 4))) ≤ Real.log (B / (C_H : ℝ)) :=
      Real.log_le_log (by positivity) hdiv
    rw [Real.log_pow] at hlog_le
    rw [le_div_iff₀ (by positivity)]
    push_cast at hlog_le ⊢
    linarith
  let M0 : ℕ := Nat.floor r_exp
  have hM0_ge : 12 * (i0 + 4) ≤ M0 := by
    have : ((12 * (i0 + 4) : ℕ) : ℝ) ≤ r_exp := by push_cast; exact hr_exp_ge
    exact Nat.le_floor this
  have hr_exp_nn : 0 ≤ r_exp := le_trans (by positivity) hr_exp_ge
  have h2M0_ub : ((C_H * 2 ^ (2 * M0) : ℕ) : ℝ) ≤ B := by
    have hle : (M0 : ℝ) ≤ r_exp := Nat.floor_le hr_exp_nn
    have h2 : (2 * (M0 : ℝ)) * Real.log 2 ≤ Real.log (B / (C_H : ℝ)) := by
      dsimp [r_exp] at hle
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hle
      linarith
    have hexp : Real.exp ((2 * (M0 : ℝ)) * Real.log 2) ≤ B / (C_H : ℝ) := by
      have hpos_div : 0 < B / (C_H : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hCH_pos)
      rw [← Real.exp_log hpos_div]
      exact Real.exp_le_exp.mpr h2
    have hpow_eq : Real.exp ((2 * (M0 : ℝ)) * Real.log 2) = (2 : ℝ) ^ (2 * M0) := by
      rw [show (2 * (M0 : ℝ)) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * M0)) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hpow_eq, le_div_iff₀ (Nat.cast_pos.mpr hCH_pos)] at hexp
    push_cast; linarith
  have h2M0_lb : B / (4 * (C_H : ℝ)) ≤ ((2 ^ (2 * M0) : ℕ) : ℝ) := by
    have hlt : r_exp - 1 ≤ (M0 : ℝ) := by linarith [Nat.lt_floor_add_one r_exp]
    have h1 : Real.log (B / (C_H : ℝ)) - 2 * Real.log 2 ≤ (2 * (M0 : ℝ)) * Real.log 2 := by
      dsimp [r_exp] at hlt
      have hmul := mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ 2 * Real.log 2)
      have hdiv_mul : (Real.log (B / (C_H : ℝ)) / (2 * Real.log 2)) * (2 * Real.log 2) =
          Real.log (B / (C_H : ℝ)) := div_mul_cancel₀ _ (by positivity)
      linarith
    have hlog4 : Real.log (B / (4 * (C_H : ℝ))) = Real.log (B / (C_H : ℝ)) - 2 * Real.log 2 := by
      have hpos_B : 0 < B := by linarith
      have hpos_C : (0 : ℝ) < (C_H : ℝ) := Nat.cast_pos.mpr hCH_pos
      rw [show B / (4 * (C_H : ℝ)) = (B / (C_H : ℝ)) / 4 by ring,
        Real.log_div (by positivity) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [← hlog4] at h1
    have hexp := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity),
      show (2 * (M0 : ℝ)) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 * M0)) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  -- Box index set `BoxIdx` of `(al, be, ga)` with `i0 ≤ be ≤ al ≤ M0 / 6` and `i0 ≤ ga ≤ M0 / 6`
  let K_hi : ℕ := M0 / 6
  have hK_ge : 2 * (i0 + 4) ≤ K_hi := by dsimp [K_hi]; omega
  let BoxIdx : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.Icc i0 K_hi) ×ˢ ((Finset.Icc i0 K_hi) ×ˢ (Finset.Icc i0 K_hi))).filter
      fun t => t.2.1 ≤ t.1
  let BoxGood (t : ℕ × ℕ × ℕ) : Finset (Fin 6 → ℕ) :=
    let S : Fin 6 → Finset ℕ := fun l =>
      Finset.Icc (2 ^ toricExponents M0 t.1 t.2.1 t.2.2 l)
        (2 * 2 ^ toricExponents M0 t.1 t.2.1 t.2.2 l - 1)
    (Fintype.piFinset S).filter fun w =>
      ToricGood9 M w ∧ MvPolynomial.eval (fun l => (w l : ℚ)) Q_poly ≠ 0
  let AllPairs : Finset ((ℕ × ℕ × ℕ) × (Fin 6 → ℕ)) :=
    BoxIdx.biUnion fun t => ({t} : Finset (ℕ × ℕ × ℕ)) ×ˢ BoxGood t
  have hAllPairs_card : (BoxIdx.card * 2 ^ (2 * M0 + 8)) ≤ AllPairs.card := by
    have hdisj : Set.PairwiseDisjoint (BoxIdx : Set (ℕ × ℕ × ℕ))
        (fun t => ({t} : Finset (ℕ × ℕ × ℕ)) ×ˢ BoxGood t) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have e1 : p.1 = t₁ := Finset.mem_singleton.mp (Finset.mem_product.mp hp1).1
      have e2 : p.1 = t₂ := Finset.mem_singleton.mp (Finset.mem_product.mp hp2).1
      exact hne (e1.symm.trans e2)
    rw [Finset.card_biUnion hdisj]
    calc BoxIdx.card * 2 ^ (2 * M0 + 8)
        = ∑ _t ∈ BoxIdx, 2 ^ (2 * M0 + 8) := by simp
      _ ≤ ∑ t ∈ BoxIdx, (({t} : Finset (ℕ × ℕ × ℕ)) ×ˢ BoxGood t).card := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul]
          obtain ⟨hm, hbe_al⟩ := Finset.mem_filter.mp ht
          obtain ⟨hal, hm2⟩ := Finset.mem_product.mp hm
          obtain ⟨hbe, hga⟩ := Finset.mem_product.mp hm2
          exact hbox_good_card M0 t.1 t.2.1 t.2.2
            (Finset.mem_Icc.mp hbe).1 hbe_al (Finset.mem_Icc.mp hal).2
            (Finset.mem_Icc.mp hga).1 (Finset.mem_Icc.mp hga).2
  -- Map `AllPairs.attach` injectively into `{ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }`
  let z_sq : ℤ × ℤ := ((a : ℤ) ^ 2, 1)
  have hmem_pair : ∀ p : { q // q ∈ AllPairs },
      let w := p.1.2
      IsCanon2 (toricX a M w) ∧ IsCanon2 (toricY a M w) ∧ IsCanon2 z_sq ∧
        F1Int (toricX a M w) (toricY a M w) ≠ 0 ∧
        chartHeightNat (toricX a M w) (toricY a M w) z_sq ≤ C_H * 2 ^ (2 * M0) := by
    intro ⟨⟨t, w⟩, hp⟩
    obtain ⟨t', ht', hprod⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ht_eq, hw_good⟩ := Finset.mem_product.mp hprod
    have rfl_t : t = t' := Finset.mem_singleton.mp ht_eq
    subst rfl_t
    obtain ⟨hm, hbe_al⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hal, hm2⟩ := Finset.mem_product.mp hm
    obtain ⟨_, hga⟩ := Finset.mem_product.mp hm2
    obtain ⟨hw_pi, hgood9, _⟩ := Finset.mem_filter.mp hw_good
    rw [Fintype.mem_piFinset] at hw_pi
    exact toric_point_props ha1 hbe_al (Finset.mem_Icc.mp hal).2 (Finset.mem_Icc.mp hga).2
      hw_pi hgood9
  let mkPt : { q // q ∈ AllPairs } → Fano43Point := fun p =>
    let pr := hmem_pair p
    pointOfTriple (toricX a M p.1.2) (toricY a M p.1.2) z_sq pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1
  have hmkPt_inj : Function.Injective mkPt := by
    intro p₁ p₂ heq
    have hxy := pointOfTriple_injective _ _ _ _ _ _ _ _ heq
    obtain ⟨t₁', ht₁', hp₁'⟩ := Finset.mem_biUnion.mp p₁.2
    obtain ⟨ht1_eq, hw1_good⟩ := Finset.mem_product.mp hp₁'
    have e1 : p₁.1.1 = t₁' := Finset.mem_singleton.mp ht1_eq
    obtain ⟨t₂', ht₂', hp₂'⟩ := Finset.mem_biUnion.mp p₂.2
    obtain ⟨ht2_eq, hw2_good⟩ := Finset.mem_product.mp hp₂'
    have e2 : p₂.1.1 = t₂' := Finset.mem_singleton.mp ht2_eq
    obtain ⟨hw1_pi, hg1, _⟩ := Finset.mem_filter.mp hw1_good
    obtain ⟨hw2_pi, hg2, _⟩ := Finset.mem_filter.mp hw2_good
    rw [Fintype.mem_piFinset] at hw1_pi hw2_pi
    rw [← e1] at hw1_pi; rw [← e2] at hw2_pi
    have hinj := toric_global_injective ha1 hw1_pi hw2_pi hg1 hg2 hxy.1 hxy.2.1
    exact Subtype.ext (Prod.ext
      (Prod.ext (congrArg Prod.fst hinj.1)
        (Prod.ext (congrArg (Prod.fst ∘ Prod.snd) hinj.1)
          (congrArg (Prod.snd ∘ Prod.snd) hinj.1)))
      hinj.2)
  have hmkPt_target : ∀ p : { q // q ∈ AllPairs },
      mkPt p ∈ { P ∈ zariskiOpenBoundedHeight U B | InThinLST P } := by
    intro p
    obtain ⟨t', _, hp'⟩ := Finset.mem_biUnion.mp p.2
    obtain ⟨_, hw_good⟩ := Finset.mem_product.mp hp'
    obtain ⟨_, _, hQ_nz⟩ := Finset.mem_filter.mp hw_good
    have pr := hmem_pair p
    refine ⟨⟨hsubU ?_, ?_⟩, ?_⟩
    · -- `mkPt p ∈ basicProjectiveOpen G deg hG`
      dsimp [basicProjectiveOpen, mkPt, pointOfTriple]
      have hsec : anticanonicalSection20
          (coordOfIntTriple (toricX a M p.1.2) (toricY a M p.1.2) z_sq
            pr.1.ne_zero pr.2.1.ne_zero pr.2.2.1.ne_zero (fun h => pr.2.2.2.1 h.1)) =
          fun i => MvPolynomial.eval (fun l => (p.1.2 l : ℚ)) (toricMvPolySection20 a M i) := by
        ext i
        rw [anticanonicalSection20_coordOfIntTriple, eval_toricMvPolySection20 ha1]
      rw [hsec, ← eval_aeval_mvPoly]
      exact hQ_nz
    · -- `anticanonicalHeight (mkPt p) ≤ B`
      dsimp [anticanonicalHeight, mkPt, pointOfTriple]
      rw [anticanonicalHeightNat_coordOfIntTriple pr.1.1 pr.2.1.1 pr.2.2.1.1
        pr.1.ne_zero pr.2.1.ne_zero pr.2.2.1.ne_zero (fun h => pr.2.2.2.1 h.1)]
      exact (by exact_mod_cast pr.2.2.2.2 : (chartHeightNat _ _ _ : ℝ) ≤ _).trans h2M0_ub
    · -- `InThinLST (mkPt p)`
      dsimp [InThinLST, mkPt, pointOfTriple, InThinLSTCoord, coordOfIntTriple, z_sq]
      exact Or.inr ⟨(a : ℚ), by push_cast; ring⟩
  have hfin_target : ({ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }).Finite :=
    (zariskiOpenBoundedHeight_finite U B).subset (fun _ h => h.1)
  have hncard_ge : AllPairs.card ≤ ({ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }).ncard := by
    let _ : DecidableEq Fano43Point := Classical.decEq _
    let Img : Finset Fano43Point := AllPairs.attach.image mkPt
    have hImg_card : Img.card = AllPairs.card := by
      rw [Finset.card_image_of_injective _ hmkPt_inj, Finset.card_attach]
    rw [← hImg_card, ← Set.ncard_coe_finset Img]
    refine Set.ncard_le_ncard (fun P hP => ?_) hfin_target
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
    exact hmkPt_target p
  -- Lower bound `BoxIdx.card ≥ (M0 / 12) ^ 3 / 2` and `M0 / 12 ≥ log B / (48 * log 2)`
  let L_len : ℕ := K_hi + 1 - i0
  have hBoxIdx_ge : L_len ^ 3 ≤ 2 * BoxIdx.card := by
    let Tri := ((Finset.Icc i0 K_hi) ×ˢ (Finset.Icc i0 K_hi)).filter fun ab => ab.2 ≤ ab.1
    have hBox_eq : BoxIdx.card = Tri.card * L_len := by
      have hbij : BoxIdx.card = (Tri ×ˢ Finset.Icc i0 K_hi).card := by
        refine Finset.card_bij (fun t _ => ((t.1, t.2.1), t.2.2)) ?_ ?_ ?_
        · intro ⟨al, be, ga⟩ ht
          obtain ⟨hm, hle⟩ := Finset.mem_filter.mp ht
          obtain ⟨hal, hm2⟩ := Finset.mem_product.mp hm
          obtain ⟨hbe, hga⟩ := Finset.mem_product.mp hm2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hal, hbe⟩, hle⟩, hga⟩
        · intro ⟨a1, b1, g1⟩ _ ⟨a2, b2, g2⟩ _ h
          cases h; rfl
        · rintro ⟨⟨al, be⟩, ga⟩ hmem
          obtain ⟨htri, hga⟩ := Finset.mem_product.mp hmem
          obtain ⟨hab, hle⟩ := Finset.mem_filter.mp htri
          obtain ⟨hal, hbe⟩ := Finset.mem_product.mp hab
          exact ⟨(al, be, ga), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hal, Finset.mem_product.mpr ⟨hbe, hga⟩⟩, hle⟩, rfl⟩
      rw [hbij, Finset.card_product]
      congr 1
      dsimp [L_len]; rw [Nat.card_Icc]
    have hTri_two : L_len ^ 2 ≤ 2 * Tri.card := by
      let Sq := (Finset.Icc i0 K_hi) ×ˢ (Finset.Icc i0 K_hi)
      have hSq_card : Sq.card = L_len ^ 2 := by
        rw [Finset.card_product, Nat.card_Icc]; dsimp [L_len]; ring
      let TriSwap := Sq.filter fun ab => ab.1 ≤ ab.2
      have hcov : Sq ⊆ Tri ∪ TriSwap := by
        intro ⟨u, v⟩ huv
        rw [Finset.mem_union]
        rcases le_total v u with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨huv, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨huv, h⟩)
      have hswap_eq : TriSwap.card = Tri.card := by
        refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ h; obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
          obtain ⟨hu, hv⟩ := Finset.mem_product.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hle⟩
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; cases h; rfl
        · intro ⟨u, v⟩ h; obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
          obtain ⟨hu, hv⟩ := Finset.mem_product.mp hm
          exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hle⟩, rfl⟩
      have := (Finset.card_le_card hcov).trans (Finset.card_union_le Tri TriSwap)
      rw [hSq_card, hswap_eq] at this
      omega
    calc L_len ^ 3 = L_len ^ 2 * L_len := by ring
      _ ≤ (2 * Tri.card) * L_len := Nat.mul_le_mul_right L_len hTri_two
      _ = 2 * BoxIdx.card := by rw [hBox_eq]; ring
  have hL_ge_log : Real.log B / (128 * Real.log 2) ≤ (L_len : ℝ) := by
    have h1 : (M0 : ℝ) / 16 ≤ (L_len : ℝ) := by
      have : M0 ≤ 16 * L_len := by dsimp [L_len, K_hi] at hK_ge ⊢; omega
      have hc : (M0 : ℝ) ≤ 16 * (L_len : ℝ) := by exact_mod_cast this
      linarith
    have hB_half : Real.sqrt B ≤ B / (C_H : ℝ) := by
      have hsq : (C_H : ℝ) ≤ Real.sqrt B := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
        have hpow_ge : (C_H : ℝ) ≤ (2 : ℝ) ^ (24 * (i0 + 4)) := by
          have hlog_c : C_H ≤ 1572864 * (M ^ 9) := by
            dsimp [C_H, M]
            have hp := toricPrimeProd_pos
            have ha_le_M : a ≤ 2 * a * toricPrimeProd := by
              calc a = a * (1 * 1) := by ring
                _ ≤ a * (2 * toricPrimeProd) :=
                    Nat.mul_le_mul_left a (Nat.mul_le_mul (by norm_num) hp)
                _ = 2 * a * toricPrimeProd := by ring
            have : a ^ 3 ≤ (2 * a * toricPrimeProd) ^ 3 :=
              Nat.pow_le_pow_left ha_le_M 3
            calc 1572864 * a ^ 3 * (2 * a * toricPrimeProd) ^ 6
                ≤ 1572864 * (2 * a * toricPrimeProd) ^ 3 * (2 * a * toricPrimeProd) ^ 6 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
              _ = 1572864 * (2 * a * toricPrimeProd) ^ 9 := by ring
          have h2_c : 1572864 * M ^ 9 ≤ (2 ^ i0) ^ 10 := by
            have h10 : 1572864 ≤ 2 ^ i0 := by
              calc 1572864 ≤ 2 ^ 24 := by norm_num
                _ ≤ 2 ^ i0 := Nat.pow_le_pow_right (by norm_num) hi0_ge24
            have hM_le : M ≤ 2 ^ i0 := by linarith [hM_le_i0]
            calc 1572864 * M ^ 9 ≤ (2 ^ i0) * (2 ^ i0) ^ 9 :=
                  Nat.mul_le_mul h10 (Nat.pow_le_pow_left hM_le 9)
              _ = (2 ^ i0) ^ 10 := by ring
          have hpow10 : (2 ^ i0) ^ 10 ≤ 2 ^ (24 * (i0 + 4)) := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hnat_all : C_H ≤ 2 ^ (24 * (i0 + 4)) := hlog_c.trans (h2_c.trans hpow10)
          have hcast_all : (C_H : ℝ) ≤ ((2 ^ (24 * (i0 + 4)) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hnat_all
          rwa [Nat.cast_pow, Nat.cast_ofNat] at hcast_all
        calc (C_H : ℝ) ^ 2 = (C_H : ℝ) * (C_H : ℝ) := sq _
          _ ≤ (C_H : ℝ) * ((2 : ℝ) ^ (24 * (i0 + 4))) :=
              mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
          _ ≤ B := hB_large
      rw [le_div_iff₀ (Nat.cast_pos.mpr hCH_pos)]
      calc Real.sqrt B * (C_H : ℝ) ≤ Real.sqrt B * Real.sqrt B :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg B)
        _ = B := Real.mul_self_sqrt (by linarith)
    have hr_ge_log : Real.log B / (4 * Real.log 2) ≤ r_exp := by
      dsimp [r_exp]
      have hlog_sq : (1 / 2 : ℝ) * Real.log B ≤ Real.log (B / (C_H : ℝ)) := by
        have := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hB_half
        rw [Real.log_sqrt (by linarith)] at this
        linarith
      calc Real.log B / (4 * Real.log 2)
          = ((1 / 2 : ℝ) * Real.log B) / (2 * Real.log 2) := by ring
        _ ≤ Real.log (B / (C_H : ℝ)) / (2 * Real.log 2) :=
            div_le_div_of_nonneg_right hlog_sq (by positivity)
    have hM0_ge_r : (1 / 2 : ℝ) * r_exp ≤ (M0 : ℝ) := by
      have hlt := Nat.lt_floor_add_one r_exp
      have hi0_nn : (0 : ℝ) ≤ (i0 : ℝ) := Nat.cast_nonneg _
      have : (2 : ℝ) ≤ r_exp := by linarith [hr_exp_ge]
      dsimp [M0]; linarith
    calc Real.log B / (128 * Real.log 2)
        = (1 / 16 : ℝ) * ((1 / 2 : ℝ) * (Real.log B / (4 * Real.log 2))) := by ring
      _ ≤ (1 / 16 : ℝ) * ((1 / 2 : ℝ) * r_exp) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr_ge_log (by norm_num)) (by norm_num)
      _ ≤ (M0 : ℝ) / 16 := by linarith
      _ ≤ (L_len : ℝ) := h1
  -- Final arithmetic chain
  have hpow8 : ((2 ^ (2 * M0 + 8) : ℕ) : ℝ) = 256 * ((2 ^ (2 * M0) : ℕ) : ℝ) := by
    rw [pow_add]; push_cast; ring
  have hL3 : (Real.log B) ^ 3 / (2097152 * (Real.log 2) ^ 3) ≤ ((L_len : ℝ) ^ 3) := by
    have hcube := pow_le_pow_left₀ (by positivity) hL_ge_log 3
    calc (Real.log B) ^ 3 / (2097152 * (Real.log 2) ^ 3)
        = (Real.log B / (128 * Real.log 2)) ^ 3 := by ring
      _ ≤ (L_len : ℝ) ^ 3 := hcube
  calc 2 * c_U * B * (Real.log B) ^ 3
      = 32 * (B / (4 * (C_H : ℝ))) * ((Real.log B) ^ 3 / (2097152 * (Real.log 2) ^ 3)) := by
        dsimp [c_U]; field_simp [(Nat.cast_pos.mpr hCH_pos).ne', hlog2_pos.ne']; ring
    _ ≤ 128 * ((2 ^ (2 * M0) : ℕ) : ℝ) * ((L_len : ℝ) ^ 3) := by
        have h1 := mul_le_mul h2M0_lb hL3 (by positivity) (by positivity)
        linarith [show (0 : ℝ) ≤ ((2 ^ (2 * M0) : ℕ) : ℝ) * ((L_len : ℝ) ^ 3) by positivity]
    _ ≤ 128 * ((2 ^ (2 * M0) : ℕ) : ℝ) * (2 * (BoxIdx.card : ℝ)) := by
        have hbox_r : ((L_len : ℝ) ^ 3) ≤ 2 * (BoxIdx.card : ℝ) := by exact_mod_cast hBoxIdx_ge
        exact mul_le_mul_of_nonneg_left hbox_r (by positivity)
    _ = (BoxIdx.card : ℝ) * ((2 ^ (2 * M0 + 8) : ℕ) : ℝ) := by rw [hpow8]; ring
    _ ≤ (AllPairs.card : ℝ) := by exact_mod_cast hAllPairs_card
    _ ≤ (({ P ∈ zariskiOpenBoundedHeight U B | InThinLST P }).ncard : ℝ) := by
        exact_mod_cast hncard_ge

end TruthMines.Results.FanoThreefold43Manin

end
