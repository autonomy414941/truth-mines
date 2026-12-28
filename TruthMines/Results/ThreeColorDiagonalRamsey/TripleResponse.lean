module

public import TruthMines.Results.DiagonalRamsey.Average
public import TruthMines.Results.ThreeColorDiagonalRamsey.TripleEnclosure

/-!
# Finite-power three-color response and Schur–Gram impossibility

Outside `[-1024, 1024]³`, one of the six single-layer `±1 / -0.19` column perturbations
dominates degree `18`. Inside `[-1024, 1024]³`, `TripleProfile.Valid` bounds the symmetric
degree-18 polynomial below the main move plus the all-negative perturbation. Averaging over
a large active row set `S` contradicts Schur positivity of the three scaled Gram matrices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real
open scoped Classical
open TruthMines.Results.DiagonalRamsey
open TruthMines.Results.DiagonalRamsey.Twin

/-- Product of the finite-power responses across three simultaneous column layers. -/
def allThree (H : ℕ) (x y z : ℝ) : ℝ :=
  response H x * response H y * response H z

theorem allThree_nn (H : ℕ) (x y z : ℝ) : 0 ≤ allThree H x y z :=
  mul_nonneg (mul_nonneg (response_nn H x) (response_nn H y)) (response_nn H z)

private lemma allThree_first (H : ℕ) (x : ℝ) : allThree H x 0 0 = response H x := by
  simp [allThree]

private lemma allThree_second (H : ℕ) (y : ℝ) : allThree H 0 y 0 = response H y := by
  simp [allThree]

private lemma allThree_third (H : ℕ) (z : ℝ) : allThree H 0 0 z = response H z := by
  simp [allThree]

private lemma response_compact3 {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x : ℝ} (hx : |x| ≤ 1025) : 0.999999 * exp x ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have hx' : 0 < (H : ℝ) + x := by linarith
  have hb : exp (x / (H + x)) ≤ 1 + x / H := by
    rw [← inv_inv (exp _), ← exp_neg]
    have hi : 0 < 1 + x / H := by rw [← div_self hp.ne', ← add_div]; positivity
    rw [inv_le_comm₀ (exp_pos _) hi]
    refine le_trans ?_ (add_one_le_exp _)
    rw [← div_self hp.ne', ← add_div, inv_div]
    exact le_of_eq (by field_simp; ring)
  calc 0.999999 * exp x
      ≤ exp (-0.000001) * exp x := by
        gcongr; linarith only [add_one_le_exp (-0.000001)]
    _ ≤ exp ((H : ℝ) * (x / (H + x))) := by
        rw [← exp_add, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hx']; nlinarith
    _ ≤ response H x := by
        rw [exp_nat_mul]
        exact pow_le_pow_left₀ (exp_pos _).le (hb.trans (le_max_left ..)) _

private lemma response_large3 {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {m : ℝ} (hm : 1024 ≤ m) : 1e13 * m ^ 18 ≤ response H (0.18 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 184.32 := by positivity
  let t := (0.18 * m - 184.32) / (H + 184.32)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 1024 ≤ (1 + t) ^ ((H : ℝ) / 18) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 1e13 * (1024 : ℝ) ^ 18 ≤ response H 184.32 := by
    have hc0 := Cert.plus_sound (n := 10 ^ 74) (d := 1) (x := 18432000000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc0
    refine le_trans ?_ (response_compact3 h (by norm_num))
    norm_num; linarith
  have hm' : 0 ≤ m := by linarith
  calc 1e13 * m ^ 18
      = (1e13 * (1024 : ℝ) ^ 18) * (m / 1024) ^ 18 := by ring
    _ ≤ response H 184.32 * ((1 + t) ^ ((H : ℝ) / 18)) ^ 18 :=
        mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = response H (0.18 * m) := by
        rw [← Real.rpow_mul_natCast (by positivity),
          show (H : ℝ) / 18 * ↑(18 : ℕ) = H by push_cast; ring, Real.rpow_natCast]
        unfold response
        rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
        congr 1; unfold t; field_simp; ring

private lemma poly_tail3 {P : TripleProfile} (hp : P.Valid) {x y z m : ℝ}
    (hm : 1024 ≤ m) (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) :
    P.C + P.poly x y z ≤ 7 * m ^ 18 := by
  have hc : 0 ≤ m := by linarith
  have hs : |x + y + z| ≤ 3 * m := by
    have h1 := abs_add_le (x + y) z
    have h2 := abs_add_le x y
    linarith
  have hw : |1 + (P.w : ℝ) * (x + y + z)| ≤ m := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hp.wlo]
    linarith only [mul_le_mul hp.whi hs (abs_nonneg _) (by norm_num), hm]
  have hf : |P.factor (x + y + z)| ≤ m ^ 16 := by
    unfold TripleProfile.factor
    rw [abs_mul, abs_of_nonneg hp.blo, abs_pow]
    exact (mul_le_of_le_one_left (by positivity) hp.bhi).trans
      (pow_le_pow_left₀ (abs_nonneg _) hw 16)
  have he2 : |e2 x y z| ≤ 3 * m ^ 2 := by
    unfold e2
    have h1 := abs_add_le (x * y + y * z) (z * x)
    have h2 := abs_add_le (x * y) (y * z)
    rw [abs_mul] at h1
    rw [abs_mul, abs_mul] at h2
    have hxy : |x| * |y| ≤ m ^ 2 := by rw [sq]; exact mul_le_mul hx hy (abs_nonneg _) hc
    have hyz : |y| * |z| ≤ m ^ 2 := by rw [sq]; exact mul_le_mul hy hz (abs_nonneg _) hc
    have hzx : |z| * |x| ≤ m ^ 2 := by rw [sq]; exact mul_le_mul hz hx (abs_nonneg _) hc
    linarith
  have hfe : P.factor (x + y + z) * e2 x y z ≤ 3 * m ^ 18 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show 3 * m ^ 18 = m ^ 16 * (3 * m ^ 2) by ring]
    exact mul_le_mul hf he2 (abs_nonneg _) (by positivity)
  have hlin : (P.A : ℝ) * (x + y + z) ≤ 3 * m :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hp.alo).trans
      (mul_le_of_le_one_left (by positivity) hp.ahi)
  have hpow : m ≤ m ^ 18 := le_self_pow₀ (by linarith) (by decide)
  unfold TripleProfile.poly
  linarith only [hp.chi, hm, hlin, hfe, hpow]

private lemma single_coord_dom {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x t m : ℝ}
    (hm : 1024 ≤ m) (hxm : m ≤ |x|) (hx : |t - x| ≤ 1e-9 * |x|) :
    1e13 * m ^ 18 ≤ response H t + response H (-0.19 * t) := by
  have ht : 0.18 * m ≤ 0.19 * |t| := by
    have h1 : 0.18 * |x| ≤ 0.19 * |t| := by
      linarith only [abs_abs_sub_abs_le_abs_sub t x, neg_le_abs (|t| - |x|), hx, abs_nonneg x]
    linarith
  have hbig := response_large3 h hm
  have hnn1 := response_nn H t
  have hnn2 := response_nn H (-0.19 * t)
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    have hle : 0.18 * m ≤ t := by linarith
    have hm1 := response_mono H hle
    linarith
  · rw [abs_of_nonpos ht0] at ht
    have hle : 0.18 * m ≤ -0.19 * t := by linarith
    have hm2 := response_mono H hle
    linarith

private lemma response_tail3 {P : TripleProfile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y z t u w : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|) (hz : |w - z| ≤ 1e-9 * |z|)
    (hm : 1024 ≤ max (max |x| |y|) |z|) :
    P.C + P.poly x y z ≤ tripleCombine P.z (allThree H) t u w := by
  let m := max (max |x| |y|) |z|
  have hxm : |x| ≤ m := (le_max_left |x| |y|).trans (le_max_left _ |z|)
  have hym : |y| ≤ m := (le_max_right |x| |y|).trans (le_max_left _ |z|)
  have hzm : |z| ≤ m := le_max_right _ |z|
  refine (poly_tail3 hp hm hxm hym hzm).trans ?_
  unfold tripleCombine
  simp only [allThree_first, allThree_second, allThree_third]
  have h0 := allThree_nn H t (P.z * u) (P.z * w)
  have hall := allThree_nn H (-0.19 * t) (-0.19 * u) (-0.19 * w)
  have hx1 := response_nn H t
  have hx2 := response_nn H (-0.19 * t)
  have hy1 := response_nn H u
  have hy2 := response_nn H (-0.19 * u)
  have hz1 := response_nn H w
  have hz2 := response_nn H (-0.19 * w)
  have hmp : 0 ≤ m ^ 18 := by positivity
  rcases max_cases (max |x| |y|) |z| with ⟨h1, _⟩ | ⟨h1, _⟩
  · rcases max_cases |x| |y| with ⟨h2, _⟩ | ⟨h2, _⟩
    · have hdom := single_coord_dom h hm (show m ≤ |x| by simp [m, h1, h2]) hx
      linarith
    · have hdom := single_coord_dom h hm (show m ≤ |y| by simp [m, h1, h2]) hy
      linarith
  · have hdom := single_coord_dom h hm (show m ≤ |z| by simp [m, h1]) hz
    linarith

private lemma compact_near3 {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x t : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hu : |x| ≤ 1024) {a : ℝ} (ha : |a| ≤ 1) :
    0.999996 * exp (a * x) ≤ response H (a * t) := by
  have ht : |t| ≤ 1025 := by linarith only [hx, hu, abs_sub_abs_le_abs_sub t x]
  have he : |a * t| ≤ 1025 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ht
  have hg : |a * t - a * x| ≤ 0.000002 := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
    linarith
  refine le_trans ?_ (response_compact3 h he)
  calc 0.999996 * exp (a * x)
      ≤ 0.999999 * (exp (-0.000002) * exp (a * x)) := by
        linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-0.000002)) (exp_pos (a * x)).le,
          exp_pos (a * x)]
    _ ≤ 0.999999 * exp (a * t) := by
        rw [← exp_add]
        gcongr
        linarith only [(abs_le.mp hg).1]

/-- Pointwise comparison on all of `ℝ³`. -/
theorem triple_response_bound {P : TripleProfile} (hp : P.Valid) {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y z t u w : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|) (hz : |w - z| ≤ 1e-9 * |z|) :
    P.C + P.poly x y z ≤ tripleCombine P.z (allThree H) t u w := by
  rcases le_total 1024 (max (max |x| |y|) |z|) with hm | hm
  · exact response_tail3 hp h hx hy hz hm
  obtain ⟨hxy, hlz⟩ := max_le_iff.mp hm
  obtain ⟨hlx, hly⟩ := max_le_iff.mp hxy
  refine (hp.compact hlx hly hlz).trans ?_
  have hh {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
      0.99998 * exp (a * x + b * y + c * z) ≤ allThree H (a * t) (b * u) (c * w) := by
    rw [exp_add, exp_add]
    have h1 := compact_near3 h hx hlx ha
    have h2 := compact_near3 h hy hly hb
    have h3 := compact_near3 h hz hlz hc
    have h12 := mul_le_mul h1 h2 (by positivity) (response_nn ..)
    have h123 := mul_le_mul h12 h3 (by positivity) (mul_nonneg (response_nn ..) (response_nn ..))
    refine le_trans ?_ h123
    have hpos : 0 ≤ exp (a * x) * exp (b * y) * exp (c * z) := by positivity
    have hcoef : (0.99998 : ℝ) ≤ 0.999996 * 0.999996 * 0.999996 := by norm_num
    nlinarith
  have hzp : |(P.z : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hp.zlo], hp.zhi.le⟩
  have hmain := hh (a := 1) (b := P.z) (c := P.z) (by norm_num) hzp hzp
  have hexp_m : 1 * x + (P.z : ℝ) * y + (P.z : ℝ) * z = x + (P.z : ℝ) * (y + z) := by ring
  rw [hexp_m, one_mul] at hmain
  have hneg := hh (a := -0.19) (b := -0.19) (c := -0.19) (by norm_num) (by norm_num) (by norm_num)
  have hexp_eq : -0.19 * x + -0.19 * y + -0.19 * z = -0.19 * (x + y + z) := by ring
  rw [hexp_eq] at hneg
  unfold tripleEnvelope tripleCombine
  have s1 := allThree_nn H t 0 0
  have s2 := allThree_nn H 0 u 0
  have s3 := allThree_nn H 0 0 w
  have s4 := allThree_nn H (-0.19 * t) 0 0
  have s5 := allThree_nn H 0 (-0.19 * u) 0
  have s6 := allThree_nn H 0 0 (-0.19 * w)
  linarith

/-! ## Averaging across a symmetric three-coloring -/

/-- Select the active-color orientation on edge `(v, i)` (diagonal falls into color `2`). -/
def orient3 {ι : Type} (G₀ G₁ : SimpleGraph ι) (v i : ι)
    (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  if G₀.Adj v i then f x y z
  else if G₁.Adj v i then f y z x
  else f z x y

def tripleMoveVal {ι : Type} (θ : ℝ) (G₀ G₁ : SimpleGraph ι) (v i : ι) (H : ℕ)
    (x y z : ℝ) : ℝ :=
  orient3 G₀ G₁ v i (fun a b c ↦ allThree H a (θ * b) (θ * c)) x y z

private lemma orient3_combine {ι : Type} (θ : ℝ) (G₀ G₁ : SimpleGraph ι) (v i : ι) (H : ℕ)
    (x y z : ℝ) :
    orient3 G₀ G₁ v i (tripleCombine θ (allThree H)) x y z =
      tripleMoveVal θ G₀ G₁ v i H x y z +
      1e-11 * (response H x + response H y + response H z +
               response H (-0.19 * x) + response H (-0.19 * y) + response H (-0.19 * z)) +
      1e-11 * allThree H (-0.19 * x) (-0.19 * y) (-0.19 * z) := by
  unfold tripleMoveVal orient3
  split
  · unfold tripleCombine; simp only [allThree_first, allThree_second, allThree_third]
  · split
    · unfold tripleCombine; simp only [allThree_first, allThree_second, allThree_third]; unfold allThree; ring
    · unfold tripleCombine; simp only [allThree_first, allThree_second, allThree_third]; unfold allThree; ring

private lemma sum_nb3 {ι : Type} {S : Finset ι} {G₀ G₁ G₂ : SimpleGraph ι}
    {v : ι} (hv : v ∈ S)
    (hpart : ∀ i ∈ S, v ≠ i →
      (G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ G₂.Adj v i))
    (f : ι → ℝ) :
    (∑ i ∈ nb G₀ S v, f i) + (∑ i ∈ nb G₁ S v, f i) + (∑ i ∈ nb G₂ S v, f i) + f v =
      ∑ i ∈ S, f i := by
  rw [← sum_erase_add S f hv]
  have hunion : nb G₀ S v ∪ nb G₁ S v ∪ nb G₂ S v = S.erase v := by
    ext i
    simp only [mem_union, mem_nb, mem_erase]
    constructor
    · rintro ((⟨hi, ha⟩ | ⟨hi, ha⟩) | ⟨hi, ha⟩)
      · exact ⟨fun h ↦ G₀.loopless.irrefl v (h ▸ ha), hi⟩
      · exact ⟨fun h ↦ G₁.loopless.irrefl v (h ▸ ha), hi⟩
      · exact ⟨fun h ↦ G₂.loopless.irrefl v (h ▸ ha), hi⟩
    · rintro ⟨hne, hi⟩
      rcases hpart i hi hne.symm with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
      · exact Or.inl (Or.inl ⟨hi, h0⟩)
      · exact Or.inl (Or.inr ⟨hi, h1⟩)
      · exact Or.inr ⟨hi, h2⟩
  have hd01 : Disjoint (nb G₀ S v) (nb G₁ S v) := by
    rw [disjoint_left]
    intro i h0 h1
    obtain ⟨hi, ha0⟩ := mem_nb.mp h0
    obtain ⟨_, ha1⟩ := mem_nb.mp h1
    have hne : v ≠ i := fun h ↦ G₀.loopless.irrefl v (h ▸ ha0)
    rcases hpart i hi hne with ⟨_, hn1, _⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩
    · exact hn1 ha1
    · exact hn0 ha0
    · exact hn0 ha0
  have hd012 : Disjoint (nb G₀ S v ∪ nb G₁ S v) (nb G₂ S v) := by
    rw [disjoint_left]
    intro i h01 h2
    obtain ⟨_, ha2⟩ := mem_nb.mp h2
    rcases mem_union.mp h01 with h0 | h1
    · obtain ⟨hi, ha0⟩ := mem_nb.mp h0
      have hne : v ≠ i := fun h ↦ G₀.loopless.irrefl v (h ▸ ha0)
      rcases hpart i hi hne with ⟨_, _, hn2⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩
      · exact hn2 ha2
      · exact hn0 ha0
      · exact hn0 ha0
    · obtain ⟨hi, ha1⟩ := mem_nb.mp h1
      have hne : v ≠ i := fun h ↦ G₁.loopless.irrefl v (h ▸ ha1)
      rcases hpart i hi hne with ⟨_, hn1, _⟩ | ⟨_, _, hn2⟩ | ⟨_, hn1, _⟩
      · exact hn1 ha1
      · exact hn2 ha2
      · exact hn1 ha1
  rw [← hunion, sum_union hd012, sum_union hd01]

/-- All pivot response bounds at vertex `v ∈ S` across three colors. -/
structure TripleTests {ι : Type} (θ L : ℝ) (G₀ G₁ G₂ : SimpleGraph ι) (H : ℕ)
    (S : Finset ι) (μ : ι → ℝ) (v : ι) (t u w : ι → ℝ) : Prop where
  moves :
    (∑ i ∈ nb G₀ S v, μ i * allThree H (t i) (θ * u i) (θ * w i)) +
    (∑ i ∈ nb G₁ S v, μ i * allThree H (u i) (θ * w i) (θ * t i)) +
    (∑ i ∈ nb G₂ S v, μ i * allThree H (w i) (θ * t i) (θ * u i)) ≤ L
  atom : μ v * allThree H (w v) (θ * t v) (θ * u v) ≤ 0.00001
  pos0 : ∑ i ∈ S, μ i * response H (t i) ≤ 100000
  pos1 : ∑ i ∈ S, μ i * response H (u i) ≤ 100000
  pos2 : ∑ i ∈ S, μ i * response H (w i) ≤ 100000
  neg0 : ∑ i ∈ S, μ i * response H (-0.19 * t i) ≤ 100000
  neg1 : ∑ i ∈ S, μ i * response H (-0.19 * u i) ≤ 100000
  neg2 : ∑ i ∈ S, μ i * response H (-0.19 * w i) ≤ 100000
  negAll : ∑ i ∈ S, μ i * allThree H (-0.19 * t i) (-0.19 * u i) (-0.19 * w i) ≤ 100000

/-- Keep only active rows where all three layer centering/threshold errors are small. -/
theorem good_subset3 {ι : Type} {X : Finset ι} {μ : ι → ℝ}
    (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {e₀ e₁ e₂ : ι → ℝ}
    (h0 : ∑ i ∈ X, μ i * |e₀ i| ≤ 5e-18)
    (h1 : ∑ i ∈ X, μ i * |e₁ i| ≤ 5e-18)
    (h2 : ∑ i ∈ X, μ i * |e₂ i| ≤ 5e-18) :
    ∃ S ⊆ X, 0.999999999 ≤ ∑ i ∈ S, μ i ∧
      ∀ i ∈ S, 0 < μ i ∧ |e₀ i| ≤ 0.000001 ∧ |e₁ i| ≤ 0.000001 ∧ |e₂ i| ≤ 0.000001 := by
  let S := X.filter fun i ↦ 0 < μ i ∧ |e₀ i| ≤ 0.000001 ∧ |e₁ i| ≤ 0.000001 ∧ |e₂ i| ≤ 0.000001
  refine ⟨S, filter_subset _ _, ?_, fun _ hi ↦ (mem_filter.mp hi).2⟩
  have hh : (∑ i ∈ X, μ i) * 0.000001 ≤ (∑ i ∈ S, μ i) * 0.000001 +
      (∑ i ∈ X, μ i * |e₀ i|) + (∑ i ∈ X, μ i * |e₁ i|) + ∑ i ∈ X, μ i * |e₂ i| := by
    unfold S
    rw [sum_mul, sum_mul, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have p0 := mul_nonneg (hn i) (abs_nonneg (e₀ i))
    have p1 := mul_nonneg (hn i) (abs_nonneg (e₁ i))
    have p2 := mul_nonneg (hn i) (abs_nonneg (e₂ i))
    split
    · linarith only [p0, p1, p2]
    next hm =>
      rcases (hn i).eq_or_lt with he | hp
      · simp [← he]
      by_cases a0 : |e₀ i| ≤ 0.000001
      · by_cases a1 : |e₁ i| ≤ 0.000001
        · have a2 : 0.000001 < |e₂ i| := lt_of_not_ge fun a2 ↦ hm ⟨hp, a0, a1, a2⟩
          linarith only [p0, p1, mul_lt_mul_of_pos_left a2 hp]
        · linarith only [p0, p2, mul_lt_mul_of_pos_left (lt_of_not_ge a1) hp]
      · linarith only [p1, p2, mul_lt_mul_of_pos_left (lt_of_not_ge a0) hp]
  linarith only [hh, h0, h1, h2, hw]

/-- At least one row of three scaled Gram matrices must violate `TripleTests`. -/
theorem triple_tests_impossible {ι : Type} {P : TripleProfile} {θ L : ℝ}
    (hp : P.Valid) (hθ : (P.z : ℝ) = θ) (hl : L + 0.00003 ≤ P.C)
    {G₀ G₁ G₂ : SimpleGraph ι} {S : Finset ι} {μ : ι → ℝ} {H : ℕ}
    (hpart : ∀ v ∈ S, ∀ i ∈ S, v ≠ i →
      (G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ G₁.Adj v i ∧ ¬ G₂.Adj v i) ∨
      (¬ G₀.Adj v i ∧ ¬ G₁.Adj v i ∧ G₂.Adj v i))
    {R₀ R₁ R₂ : ι → ι → ℝ} {r₀ r₁ r₂ : ι → ℝ}
    (hH : 1e36 ≤ (H : ℝ))
    (k₀ : Kernel S R₀) (k₁ : Kernel S R₁) (k₂ : Kernel S R₂)
    (hn : ∀ i, 0 ≤ μ i) (hpos : ∀ i ∈ S, 0 < μ i) (hs : 0.999999999 ≤ ∑ i ∈ S, μ i)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr₀ : ∀ i ∈ S, |r₀ i - a₀| ≤ 1e-9 * a₀)
    (hr₁ : ∀ i ∈ S, |r₁ i - a₁| ≤ 1e-9 * a₁)
    (hr₂ : ∀ i ∈ S, |r₂ i - a₂| ≤ 1e-9 * a₂)
    (ht : ∀ v ∈ S, TripleTests θ L G₀ G₁ G₂ H S μ v
      (fun i ↦ R₀ v i * r₀ i) (fun i ↦ R₁ v i * r₁ i) (fun i ↦ R₂ v i * r₂ i)) :
    False := by
  have hne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, μ i) ≠ 0 by linarith)
    exact ⟨i, hi⟩
  have hmean := P.poly_mean hp.alo hp.blo hp.wlo
    (k₀.scale ha₀.le) (k₁.scale ha₁.le) (k₂.scale ha₂.le) μ
  have he {t c : ℝ} (hc : 0 < c) (hd : |t - c| ≤ 1e-9 * c) (u : ℝ) :
      |u * t - u * c| ≤ 1e-9 * |u * c| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hc, mul_left_comm (1e-9 : ℝ)]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  apply not_lt_of_ge hmean
  refine sum_neg ?_ hne
  intro v hv
  apply mul_neg_of_pos_of_neg (hpos v hv)
  let t (i : ι) := R₀ v i * r₀ i
  let u (i : ι) := R₁ v i * r₁ i
  let w (i : ι) := R₂ v i * r₂ i
  let x (i : ι) := R₀ v i * a₀
  let y (i : ι) := R₁ v i * a₁
  let z (i : ι) := R₂ v i * a₂
  have htv := ht v hv
  have hpt : ∀ i ∈ S, (P.C : ℝ) + P.poly (x i) (y i) (z i) ≤
      orient3 G₀ G₁ v i (tripleCombine θ (allThree H)) (t i) (u i) (w i) := by
    intro i hi
    have hx_i := he ha₀ (hr₀ i hi) (R₀ v i)
    have hy_i := he ha₁ (hr₁ i hi) (R₁ v i)
    have hz_i := he ha₂ (hr₂ i hi) (R₂ v i)
    rw [← hθ]
    unfold orient3
    split
    · exact triple_response_bound hp hH hx_i hy_i hz_i
    · split
      · rw [P.poly_rot1]
        exact triple_response_bound hp hH hy_i hz_i hx_i
      · rw [P.poly_rot2]
        exact triple_response_bound hp hH hz_i hx_i hy_i
  have hsum_ineq : (∑ i ∈ S, μ i) * (P.C : ℝ) + (∑ i ∈ S, μ i * P.poly (x i) (y i) (z i)) ≤
      (∑ i ∈ S, μ i * tripleMoveVal θ G₀ G₁ v i H (t i) (u i) (w i)) +
      1e-11 * ((∑ i ∈ S, μ i * response H (t i)) + (∑ i ∈ S, μ i * response H (u i)) +
               (∑ i ∈ S, μ i * response H (w i)) + (∑ i ∈ S, μ i * response H (-0.19 * t i)) +
               (∑ i ∈ S, μ i * response H (-0.19 * u i)) + (∑ i ∈ S, μ i * response H (-0.19 * w i))) +
      1e-11 * (∑ i ∈ S, μ i * allThree H (-0.19 * t i) (-0.19 * u i) (-0.19 * w i)) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have h1 := hpt i hi
    rw [orient3_combine] at h1
    linarith only [mul_le_mul_of_nonneg_left h1 (hn i)]
  have hmain_split : ∑ i ∈ S, μ i * tripleMoveVal θ G₀ G₁ v i H (t i) (u i) (w i) =
      (∑ i ∈ nb G₀ S v, μ i * allThree H (t i) (θ * u i) (θ * w i)) +
      (∑ i ∈ nb G₁ S v, μ i * allThree H (u i) (θ * w i) (θ * t i)) +
      (∑ i ∈ nb G₂ S v, μ i * allThree H (w i) (θ * t i) (θ * u i)) +
      μ v * allThree H (w v) (θ * t v) (θ * u v) := by
    rw [← sum_nb3 hv (hpart v hv)]
    congr 1
    · congr 1
      · congr 1
        · refine sum_congr rfl fun i hi ↦ ?_
          simp [tripleMoveVal, orient3, (mem_nb.mp hi).2]
        · refine sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hiS, ha1⟩ := mem_nb.mp hi
          have hne_i : v ≠ i := fun h ↦ G₁.loopless.irrefl v (h ▸ ha1)
          have hn0 : ¬ G₀.Adj v i := by
            rcases hpart v hv i hiS hne_i with ⟨_, hn1, _⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩
            · exact (hn1 ha1).elim
            · exact hn0
            · exact hn0
          simp [tripleMoveVal, orient3, hn0, ha1]
      · refine sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hiS, ha2⟩ := mem_nb.mp hi
        have hne_i : v ≠ i := fun h ↦ G₂.loopless.irrefl v (h ▸ ha2)
        have hn01 : ¬ G₀.Adj v i ∧ ¬ G₁.Adj v i := by
          rcases hpart v hv i hiS hne_i with ⟨_, _, hn2⟩ | ⟨_, _, hn2⟩ | ⟨hn0, hn1, _⟩
          · exact (hn2 ha2).elim
          · exact (hn2 ha2).elim
          · exact ⟨hn0, hn1⟩
        simp [tripleMoveVal, orient3, hn01.1, hn01.2]
    · simp [tripleMoveVal, orient3]
  rw [hmain_split] at hsum_ineq
  linarith only [hsum_ineq, mul_le_mul_of_nonneg_right hs hp.clo, hl, hp.chi,
    htv.moves, htv.atom, htv.pos0, htv.pos1, htv.pos2,
    htv.neg0, htv.neg1, htv.neg2, htv.negAll]

end TruthMines.Results.ThreeColorDiagonalRamsey
