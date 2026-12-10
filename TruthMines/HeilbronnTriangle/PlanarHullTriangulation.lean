import TruthMines.HeilbronnTriangle.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-! # Oriented planar determinants, convex polygons, and interior-point triangulations -/

set_option autoImplicit false

namespace TruthMines.HeilbronnTriangle

/-- Oriented signed area of the triangle `(p, q, r)` in `ℝ²`. -/
noncomputable def signedArea (p q r : Plane) : ℝ :=
  ((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) / 2

theorem triangleArea_eq_abs_signedArea (p q r : Plane) :
    triangleArea p q r = |signedArea p q r| := by
  rw [triangleArea_eq_det, signedArea, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem signedArea_cycle (p q r : Plane) :
    signedArea p q r = signedArea q r p := by
  unfold signedArea; ring

theorem signedArea_swap (p q r : Plane) :
    signedArea p q r = -signedArea q p r := by
  unfold signedArea; ring

theorem signedArea_swap_right (p q r : Plane) :
    signedArea p q r = -signedArea p r q := by
  unfold signedArea; ring

theorem signedArea_self_left (p q : Plane) : signedArea p p q = 0 := by
  unfold signedArea; ring

theorem signedArea_self_mid (p q : Plane) : signedArea p q q = 0 := by
  unfold signedArea; ring

theorem signedArea_self_outer (p q : Plane) : signedArea p q p = 0 := by
  unfold signedArea; ring

theorem signedArea_translate (t p q r : Plane) :
    signedArea (p + t) (q + t) (r + t) = signedArea p q r := by
  unfold signedArea
  simp only [PiLp.add_apply]
  ring

theorem signedArea_sub (t p q r : Plane) :
    signedArea (p - t) (q - t) (r - t) = signedArea p q r := by
  unfold signedArea
  simp only [PiLp.sub_apply]
  ring

/-- Four-point planar Radon decomposition of signed triangle areas. -/
theorem signedArea_four_point (a b c p : Plane) :
    signedArea a b c = signedArea p b c + signedArea p c a + signedArea p a b := by
  unfold signedArea; ring

/-- Coordinate barycentric identity expressing any planar point `p` in an affine frame `(a, b, c)`. -/
theorem signedArea_barycentric_coord (a b c p : Plane) (i : Fin 2) :
    signedArea a b c * p i =
      signedArea p b c * a i + signedArea p c a * b i + signedArea p a b * c i := by
  fin_cases i
  · change signedArea a b c * p 0 =
      signedArea p b c * a 0 + signedArea p c a * b 0 + signedArea p a b * c 0
    unfold signedArea; ring
  · change signedArea a b c * p 1 =
      signedArea p b c * a 1 + signedArea p c a * b 1 + signedArea p a b * c 1
    unfold signedArea; ring

/-- Affine linearity of `signedArea u w` across a four-point planar barycentric combination. -/
theorem signedArea_barycentric_eval (u w a b c p : Plane) :
    signedArea a b c * signedArea u w p =
      signedArea p b c * signedArea u w a +
        signedArea p c a * signedArea u w b +
        signedArea p a b * signedArea u w c := by
  unfold signedArea; ring

/-- Five-point Grassmann-Plücker determinant identity in the plane. -/
theorem grassmann_plucker_five (o a b c d : Plane) :
    signedArea o a b * signedArea o c d -
      signedArea o a c * signedArea o b d +
      signedArea o a d * signedArea o b c = 0 := by
  unfold signedArea; ring

/-- Cyclic successor index on `Fin h`. -/
def nextIdx {h : ℕ} (hh : 0 < h) (i : Fin h) : Fin h :=
  ⟨(i.1 + 1) % h, Nat.mod_lt _ hh⟩

/-- Cyclic predecessor index on `Fin h`. -/
def prevIdx {h : ℕ} (hh : 0 < h) (i : Fin h) : Fin h :=
  ⟨(i.1 + h - 1) % h, Nat.mod_lt _ hh⟩

theorem prevIdx_nextIdx {h : ℕ} (hh : 0 < h) (i : Fin h) :
    prevIdx hh (nextIdx hh i) = i := by
  ext
  simp only [prevIdx, nextIdx]
  rcases Nat.eq_or_lt_of_le (show i.1 + 1 ≤ h by omega) with htop | hlt
  · rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : h - 1 < h)]
    omega
  · rw [Nat.mod_eq_of_lt hlt]
    have : i.1 + 1 + h - 1 = i.1 + h := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem nextIdx_prevIdx {h : ℕ} (hh : 0 < h) (i : Fin h) :
    nextIdx hh (prevIdx hh i) = i := by
  ext
  simp only [prevIdx, nextIdx]
  rcases Nat.eq_zero_or_pos i.1 with hzero | hpos
  · rw [hzero, zero_add, Nat.mod_eq_of_lt (by omega : h - 1 < h)]
    have : h - 1 + 1 = h := by omega
    rw [this, Nat.mod_self]
  · have : i.1 + h - 1 = (i.1 - 1) + h := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < h)]
    have : i.1 - 1 + 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt i.2]

theorem nextIdx_bijective {h : ℕ} (hh : 0 < h) : Function.Bijective (nextIdx hh) :=
  ⟨fun _ _ hxy => by simpa [prevIdx_nextIdx] using congrArg (prevIdx hh) hxy,
   fun y => ⟨prevIdx hh y, nextIdx_prevIdx hh y⟩⟩

/-- Counterclockwise strictly convex `h`-gon: every ordered index triple is positively oriented. -/
def IsCCWConvexPolygon {h : ℕ} (v : Fin h → Plane) : Prop :=
  ∀ i j k : Fin h, i < j → j < k → 0 < signedArea (v i) (v j) (v k)

theorem IsCCWConvexPolygon.shift {h : ℕ} (hh : 0 < h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) :
    IsCCWConvexPolygon (fun i => v (nextIdx hh i)) := by
  intro i j k hij hjk
  dsimp only
  have hi : i.1 + 1 < h := by omega
  have hj : j.1 + 1 < h := by omega
  have ni : nextIdx hh i = ⟨i.1 + 1, hi⟩ := by
    ext; simp [nextIdx, Nat.mod_eq_of_lt hi]
  have nj : nextIdx hh j = ⟨j.1 + 1, hj⟩ := by
    ext; simp [nextIdx, Nat.mod_eq_of_lt hj]
  rw [ni, nj]
  rcases Nat.eq_or_lt_of_le (show k.1 + 1 ≤ h by omega) with hktop | hklt
  · have nk : nextIdx hh k = ⟨0, hh⟩ := by
      ext; simp [nextIdx, hktop]
    rw [nk, signedArea_cycle, signedArea_cycle]
    exact hv ⟨0, hh⟩ ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩
      (Fin.mk_lt_mk.mpr (Nat.succ_pos _)) (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij))
  · have nk : nextIdx hh k = ⟨k.1 + 1, hklt⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hklt]
    rw [nk]
    exact hv ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ ⟨k.1 + 1, hklt⟩
      (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij)) (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hjk))

theorem IsCCWConvexPolygon.shiftIter {h : ℕ} (hh : 0 < h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (s : ℕ) :
    IsCCWConvexPolygon (fun i : Fin h => v ⟨(i.1 + s) % h, Nat.mod_lt _ hh⟩) := by
  induction s with
  | zero =>
    intro i j k hij hjk
    dsimp only
    have hi : (⟨(i.1 + 0) % h, Nat.mod_lt _ hh⟩ : Fin h) = i := by
      ext; simp [Nat.mod_eq_of_lt i.2]
    have hj : (⟨(j.1 + 0) % h, Nat.mod_lt _ hh⟩ : Fin h) = j := by
      ext; simp [Nat.mod_eq_of_lt j.2]
    have hk : (⟨(k.1 + 0) % h, Nat.mod_lt _ hh⟩ : Fin h) = k := by
      ext; simp [Nat.mod_eq_of_lt k.2]
    rw [hi, hj, hk]
    exact hv i j k hij hjk
  | succ s ih =>
    intro i j k hij hjk
    have hstep := ih.shift hh i j k hij hjk
    dsimp only at hstep ⊢
    have eq_idx (t : Fin h) :
        (⟨(t.1 + (s + 1)) % h, Nat.mod_lt _ hh⟩ : Fin h) =
          ⟨((nextIdx hh t).1 + s) % h, Nat.mod_lt _ hh⟩ := by
      ext
      simp only [nextIdx]
      rw [Nat.mod_add_mod]
      congr 1; omega
    rw [eq_idx i, eq_idx j, eq_idx k]
    exact hstep

theorem IsCCWConvexPolygon.injective {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) : Function.Injective v := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  have pos_of_ne (a b c : Fin h) (hab : a < b) (hbc : b < c) (heq : v a = v b ∨ v b = v c ∨ v a = v c) :
      False := by
    have hp := hv a b c hab hbc
    rcases heq with h1 | h2 | h3
    · rw [h1, signedArea_self_left] at hp; linarith
    · rw [h2, signedArea_self_mid] at hp; linarith
    · rw [h3, signedArea_self_outer] at hp; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases lt_or_gt_of_ne hkj.symm with hjk | hkj'
    · exact pos_of_ne i j k hlt hjk (Or.inl hij)
    · rcases lt_or_gt_of_ne hki.symm with hik | hki'
      · exact pos_of_ne i k j hik hkj' (Or.inr (Or.inr hij))
      · exact pos_of_ne k i j hki' hlt (Or.inr (Or.inl hij))
  · rcases lt_or_gt_of_ne hki.symm with hik | hki'
    · exact pos_of_ne j i k hgt hik (Or.inl hij.symm)
    · rcases lt_or_gt_of_ne hkj.symm with hjk | hkj'
      · exact pos_of_ne j k i hjk hki' (Or.inr (Or.inr hij.symm))
      · exact pos_of_ne k j i hkj' hgt (Or.inr (Or.inl hij.symm))

/-- Signed area of the consecutive ear centered at vertex `i`. -/
noncomputable def earArea {h : ℕ} (hh : 3 ≤ h) (v : Fin h → Plane) (i : Fin h) : ℝ :=
  signedArea (v (prevIdx (by omega) i)) (v i) (v (nextIdx (by omega) i))

theorem earArea_pos {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (i : Fin h) :
    0 < earArea hh v i := by
  have hh0 : 0 < h := by omega
  let s := i.1 + h - 1
  have hshift := hv.shiftIter hh0 s
  have hpos := hshift ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have h0 : (⟨(0 + s) % h, Nat.mod_lt _ hh0⟩ : Fin h) = prevIdx hh0 i := by
    ext; simp [prevIdx, s]
  have h1 : (⟨(1 + s) % h, Nat.mod_lt _ hh0⟩ : Fin h) = i := by
    ext
    have : 1 + s = i.1 + h := by omega
    simp [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have h2 : (⟨(2 + s) % h, Nat.mod_lt _ hh0⟩ : Fin h) = nextIdx hh0 i := by
    ext
    have : 2 + s = (i.1 + 1) + h := by omega
    simp [nextIdx, this, Nat.add_mod_right]
  simpa only [earArea, h0, h1, h2] using hpos

theorem earArea_eq_triangleArea {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (i : Fin h) :
    earArea hh v i = triangleArea (v (prevIdx (by omega) i)) (v i) (v (nextIdx (by omega) i)) := by
  rw [triangleArea_eq_abs_signedArea]
  change earArea hh v i = |earArea hh v i|
  rw [abs_of_pos (earArea_pos hh hv i)]

/-- Five-point height concavity identity over a fixed chord `(a, d)`. -/
private theorem chord_height_concave_identity (a b1 b2 b3 d : Plane) :
    signedArea b1 b2 b3 * signedArea a b2 d =
      (signedArea a b2 d - signedArea a b3 d) * signedArea a b1 b2 +
        (signedArea a b2 d - signedArea a b1 d) * signedArea a b2 b3 := by
  unfold signedArea; ring

private theorem arc_min_at_adjacent {h : ℕ} {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hkh : k < h) :
    signedArea (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) (v ⟨k, hkh⟩) ≤
        signedArea (v ⟨i, by omega⟩) (v ⟨j, by omega⟩) (v ⟨k, hkh⟩) ∨
      signedArea (v ⟨i, by omega⟩) (v ⟨k - 1, by omega⟩) (v ⟨k, hkh⟩) ≤
        signedArea (v ⟨i, by omega⟩) (v ⟨j, by omega⟩) (v ⟨k, hkh⟩) := by
  let I := Finset.Icc (i + 1) (k - 1)
  have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let f : ℕ → ℝ := fun m =>
    if hm : m < h then signedArea (v ⟨i, by omega⟩) (v ⟨m, hm⟩) (v ⟨k, hkh⟩) else 0
  obtain ⟨m, hmI, hmin⟩ := I.exists_min_image f ⟨j, hjI⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmI
  have hmh : m < h := by omega
  have hfm_le : f m ≤ f j := hmin j hjI
  rcases eq_or_lt_of_le hlo with rfl | hlt_lo
  · left
    simpa [f, hmh, show j < h by omega] using hfm_le
  · rcases eq_or_lt_of_le hhi with rfl | hlt_hi
    · right
      simpa [f, hmh, show j < h by omega] using hfm_le
    · exfalso
      have hm1I : m - 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm2I : m + 1 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle1 : f m ≤ f (m - 1) := hmin (m - 1) hm1I
      have hle2 : f m ≤ f (m + 1) := hmin (m + 1) hm2I
      have hm1h : m - 1 < h := by omega
      have hm2h : m + 1 < h := by omega
      simp only [f, hmh, hm1h, hm2h, ↓reduceDIte] at hle1 hle2
      have hturn := hv ⟨m - 1, hm1h⟩ ⟨m, hmh⟩ ⟨m + 1, hm2h⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      have hcur := hv ⟨i, by omega⟩ ⟨m, hmh⟩ ⟨k, hkh⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      have hb1 := hv ⟨i, by omega⟩ ⟨m - 1, hm1h⟩ ⟨m, hmh⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      have hb2 := hv ⟨i, by omega⟩ ⟨m, hmh⟩ ⟨m + 1, hm2h⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      have hid := chord_height_concave_identity
        (v ⟨i, by omega⟩) (v ⟨m - 1, hm1h⟩) (v ⟨m, hmh⟩) (v ⟨m + 1, hm2h⟩) (v ⟨k, hkh⟩)
      nlinarith

theorem earArea_shiftIter {h : ℕ} (hh : 3 ≤ h) (v : Fin h → Plane) (s : ℕ) (t : Fin h) :
    earArea hh (fun m => v ⟨(m.1 + s) % h, Nat.mod_lt _ (by omega)⟩) t =
      earArea hh v ⟨(t.1 + s) % h, Nat.mod_lt _ (by omega)⟩ := by
  have hh0 : 0 < h := by omega
  simp only [earArea]
  congr 1
  · congr 1; ext; simp only [prevIdx]
    have h1 : ((t.1 + h - 1) % h + s) % h = (t.1 + h - 1 + s) % h := Nat.mod_add_mod _ _ _
    have h2 : ((t.1 + s) % h + h - 1) % h = ((t.1 + s) % h + (h - 1)) % h := by
      congr 1; omega
    rw [h1, h2, Nat.mod_add_mod]
    congr 1; omega
  · congr 1; ext; simp only [nextIdx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega

/-- In any counterclockwise strictly convex `h`-gon, the minimum triangle area over all triples of
distinct vertices is attained at a consecutive ear. -/
theorem exists_earArea_le_triangleArea {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) {i j k : Fin h} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ m : Fin h, earArea hh v m ≤ triangleArea (v i) (v j) (v k) := by
  have hh0 : 0 < h := by omega
  have edge_base (u : Fin h → Plane) (hu : IsCCWConvexPolygon u) (r d : ℕ)
      (hr : r < h) (hd1 : 1 ≤ d) (hd2 : d ≤ h - 2) :
      ∃ m : Fin h, earArea hh u m ≤
        signedArea (u ⟨r, hr⟩) (u ⟨(r + 1) % h, Nat.mod_lt _ hh0⟩)
          (u ⟨(r + 1 + d) % h, Nat.mod_lt _ hh0⟩) := by
    let w : Fin h → Plane := fun t => u ⟨(t.1 + (r + 1)) % h, Nat.mod_lt _ hh0⟩
    have hw : IsCCWConvexPolygon w := hu.shiftIter hh0 (r + 1)
    have hw0 : w ⟨0, hh0⟩ = u ⟨(r + 1) % h, Nat.mod_lt _ hh0⟩ := by simp [w]
    have hwd : w ⟨d, by omega⟩ = u ⟨(r + 1 + d) % h, Nat.mod_lt _ hh0⟩ := by
      simp [w, Nat.add_comm d (r + 1)]
    have hwh : w ⟨h - 1, by omega⟩ = u ⟨r, hr⟩ := by
      have : h - 1 + (r + 1) = r + h := by omega
      simp [w, this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [← hw0, ← hwd, ← hwh, signedArea_cycle]
    rcases arc_min_at_adjacent hw (show 0 < d by omega) (show d < h - 1 by omega)
        (show h - 1 < h by omega) with hleft | hright
    · refine ⟨⟨(0 + (r + 1)) % h, Nat.mod_lt _ hh0⟩, ?_⟩
      rw [← earArea_shiftIter hh u (r + 1) ⟨0, hh0⟩]
      have he0 : earArea hh w ⟨0, hh0⟩ =
          signedArea (w ⟨0, hh0⟩) (w ⟨1, by omega⟩) (w ⟨h - 1, by omega⟩) := by
        rw [earArea, signedArea_cycle]
        have hp : prevIdx hh0 ⟨0, hh0⟩ = ⟨h - 1, by omega⟩ := by
          ext; simp [prevIdx, Nat.mod_eq_of_lt (by omega : h - 1 < h)]
        have hn : nextIdx hh0 ⟨0, hh0⟩ = ⟨1, by omega⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < h)]
        rw [hp, hn]
      linarith
    · refine ⟨⟨(h - 1 + (r + 1)) % h, Nat.mod_lt _ hh0⟩, ?_⟩
      rw [← earArea_shiftIter hh u (r + 1) ⟨h - 1, by omega⟩]
      have heh : earArea hh w ⟨h - 1, by omega⟩ =
          signedArea (w ⟨0, hh0⟩) (w ⟨h - 2, by omega⟩) (w ⟨h - 1, by omega⟩) := by
        rw [earArea, ← signedArea_cycle]
        have hp : prevIdx hh0 ⟨h - 1, by omega⟩ = ⟨h - 2, by omega⟩ := by
          ext
          have : h - 1 + h - 1 = (h - 2) + h := by omega
          simp [prevIdx, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : h - 2 < h)]
        have hn : nextIdx hh0 ⟨h - 1, by omega⟩ = ⟨0, hh0⟩ := by
          ext
          have : h - 1 + 1 = h := by omega
          simp [nextIdx, this]
        rw [hp, hn]
      have hsub : (⟨h - 1 - 1, by omega⟩ : Fin h) = ⟨h - 2, by omega⟩ := by
        ext; dsimp only; omega
      rw [hsub] at hright
      exact heh.trans_le hright
  have ordered_case (a b c : Fin h) (hab : a < b) (hbc : b < c) :
      ∃ m : Fin h, earArea hh v m ≤ triangleArea (v a) (v b) (v c) := by
    rw [triangleArea_eq_abs_signedArea, abs_of_pos (hv a b c hab hbc)]
    rcases arc_min_at_adjacent hv (show a.1 < b.1 from hab) (show b.1 < c.1 from hbc) c.2 with h1 | h2
    · obtain ⟨m, hm⟩ := edge_base v hv a.1 (c.1 - (a.1 + 1)) a.2 (by omega) (by omega)
      have ha1 : (⟨(a.1 + 1) % h, Nat.mod_lt _ hh0⟩ : Fin h) = ⟨a.1 + 1, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (by omega : a.1 + 1 < h)]
      have hc1 : (⟨(a.1 + 1 + (c.1 - (a.1 + 1))) % h, Nat.mod_lt _ hh0⟩ : Fin h) = c := by
        ext
        have : a.1 + 1 + (c.1 - (a.1 + 1)) = c.1 := by omega
        simp [this, Nat.mod_eq_of_lt c.2]
      rw [ha1, hc1] at hm
      exact ⟨m, hm.trans h1⟩
    · obtain ⟨m, hm⟩ := edge_base v hv (c.1 - 1) ((h - c.1) + a.1) (by omega) (by omega) (by omega)
      have hc1 : (⟨(c.1 - 1 + 1) % h, Nat.mod_lt _ hh0⟩ : Fin h) = c := by
        ext
        have : c.1 - 1 + 1 = c.1 := by omega
        simp [this, Nat.mod_eq_of_lt c.2]
      have ha1 : (⟨(c.1 - 1 + 1 + ((h - c.1) + a.1)) % h, Nat.mod_lt _ hh0⟩ : Fin h) = a := by
        ext
        have : c.1 - 1 + 1 + ((h - c.1) + a.1) = a.1 + h := by omega
        simp [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      rw [hc1, ha1, ← signedArea_cycle] at hm
      exact ⟨m, hm.trans h2⟩
  have area_symm_swap (p q r : Plane) : triangleArea p q r = triangleArea q p r := by
    rw [triangleArea_eq_abs_signedArea, triangleArea_eq_abs_signedArea, signedArea_swap, abs_neg]
  have area_symm_cycle (p q r : Plane) : triangleArea p q r = triangleArea q r p := by
    rw [triangleArea_eq_abs_signedArea, triangleArea_eq_abs_signedArea, signedArea_cycle]
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact ordered_case i j k hij' hjk'
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · rw [area_symm_swap, area_symm_cycle]; exact ordered_case i k j hik' hkj'
      · rw [← area_symm_cycle]; exact ordered_case k i j hki' hij'
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · rw [area_symm_swap]; exact ordered_case j i k hji' hik'
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · rw [area_symm_cycle]; exact ordered_case j k i hjk' hki'
      · rw [area_symm_cycle, area_symm_swap]; exact ordered_case k j i hkj' hji'

/-- Shoelace area of an ordered `h`-gon `v : Fin h → Plane`. -/
noncomputable def polygonArea {h : ℕ} (hh : 0 < h) (v : Fin h → Plane) : ℝ :=
  ∑ i : Fin h, (v i 0 * v (nextIdx hh i) 1 - v (nextIdx hh i) 0 * v i 1) / 2

/-- For any reference point `p`, the signed radial triangle areas `signedArea p (v i) (v (nextIdx i))`
sum identically to `polygonArea hh v`. -/
theorem sum_signedArea_eq_polygonArea {h : ℕ} (hh : 0 < h) (v : Fin h → Plane) (p : Plane) :
    (∑ i : Fin h, signedArea p (v i) (v (nextIdx hh i))) = polygonArea hh v := by
  have hdecomp : ∀ i : Fin h,
      signedArea p (v i) (v (nextIdx hh i)) =
        (v i 0 * v (nextIdx hh i) 1 - v (nextIdx hh i) 0 * v i 1) / 2 +
          ((p 0 * v i 1 - p 1 * v i 0) / 2 -
            (p 0 * v (nextIdx hh i) 1 - p 1 * v (nextIdx hh i) 0) / 2) := by
    intro i; unfold signedArea; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift :
      (∑ i : Fin h, (p 0 * v (nextIdx hh i) 1 - p 1 * v (nextIdx hh i) 0) / 2) =
        ∑ i : Fin h, (p 0 * v i 1 - p 1 * v i 0) / 2 :=
    Fintype.sum_bijective (nextIdx hh) (nextIdx_bijective hh) _ _ (fun _ => rfl)
  rw [hshift, sub_self, add_zero, polygonArea]


/-- Fan decomposition of `polygonArea` from vertex `0`. -/
theorem polygonArea_eq_fan_sum {h : ℕ} (hh : 3 ≤ h) (v : Fin h → Plane) :
    polygonArea (by omega) v =
      ∑ k ∈ Finset.Ico 1 (h - 1),
        if hk : k + 1 < h then
          signedArea (v ⟨0, by omega⟩) (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩)
        else 0 := by
  have hh0 : 0 < h := by omega
  rw [← sum_signedArea_eq_polygonArea hh0 v (v ⟨0, hh0⟩)]
  have hsplit : (∑ i : Fin h, signedArea (v ⟨0, hh0⟩) (v i) (v (nextIdx hh0 i))) =
      ∑ k ∈ Finset.range h,
        if hk : k < h then
          signedArea (v ⟨0, hh0⟩) (v ⟨k, hk⟩) (v (nextIdx hh0 ⟨k, hk⟩))
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      if hk : k < h then signedArea (v ⟨0, hh0⟩) (v ⟨k, hk⟩) (v (nextIdx hh0 ⟨k, hk⟩)) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  rw [hsplit]
  have hrange : Finset.range h = insert 0 (insert (h - 1) (Finset.Ico 1 (h - 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hz0 : (if hk : 0 < h then
      signedArea (v ⟨0, hh0⟩) (v ⟨0, hk⟩) (v (nextIdx hh0 ⟨0, hk⟩)) else 0) = 0 := by
    simp [hh0, signedArea_self_left]
  have hzh : (if hk : h - 1 < h then
      signedArea (v ⟨0, hh0⟩) (v ⟨h - 1, hk⟩) (v (nextIdx hh0 ⟨h - 1, hk⟩)) else 0) = 0 := by
    have hlt : h - 1 < h := by omega
    simp only [hlt, ↓reduceDIte]
    have hn : nextIdx hh0 ⟨h - 1, hlt⟩ = ⟨0, hh0⟩ := by
      ext
      have : h - 1 + 1 = h := by omega
      simp [nextIdx, this]
    rw [hn, signedArea_self_outer]
  rw [hz0, hzh, zero_add, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
  have hkh : k < h := by omega
  have hk1h : k + 1 < h := by omega
  simp only [hkh, hk1h, ↓reduceDIte]
  have hn : nextIdx hh0 ⟨k, hkh⟩ = ⟨k + 1, hk1h⟩ := by
    ext; simp [nextIdx, Nat.mod_eq_of_lt hk1h]
  rw [hn]

theorem polygonArea_pos {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) : 0 < polygonArea (by omega) v := by
  rw [polygonArea_eq_fan_sum hh v]
  refine Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
  have hk1h : k + 1 < h := by omega
  simp only [hk1h, ↓reduceDIte]
  exact hv ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk1h⟩
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))

theorem polygonArea_three (v : Fin 3 → Plane) :
    polygonArea (by omega) v = signedArea (v 0) (v 1) (v 2) := by
  rw [polygonArea_eq_fan_sum (by omega : 3 ≤ 3) v]
  have hIco : Finset.Ico 1 (3 - 1) = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp

/-- Every vertex of a CCW convex `h`-gon lies on the nonnegative side of every directed edge. -/
theorem edge_signedArea_nonneg {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (hv : IsCCWConvexPolygon v) (i m : Fin h) :
    0 ≤ signedArea (v i) (v (nextIdx (by omega) i)) (v m) := by
  have hh0 : 0 < h := by omega
  by_cases hmi : m = i
  · rw [hmi, signedArea_self_outer]
  · by_cases hmn : m = nextIdx hh0 i
    · rw [hmn, signedArea_self_mid]
    · let w : Fin h → Plane := fun t => v ⟨(t.1 + i.1) % h, Nat.mod_lt _ hh0⟩
      have hw : IsCCWConvexPolygon w := hv.shiftIter hh0 i.1
      let d := (m.1 + h - i.1) % h
      have hd_lt : d < h := Nat.mod_lt _ hh0
      have hwm : w ⟨d, hd_lt⟩ = v m := by
        dsimp only [w]
        congr 1; ext
        dsimp only [d]
        rw [Nat.mod_add_mod]
        have hsum : m.1 + h - i.1 + i.1 = m.1 + h := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
      have hw0 : w ⟨0, hh0⟩ = v i := by
        simp [w, Nat.mod_eq_of_lt i.2]
      have hw1 : w ⟨1, by omega⟩ = v (nextIdx hh0 i) := by
        simp [w, nextIdx, Nat.add_comm 1 i.1]
      have hd0 : d ≠ 0 := by
        intro h0
        apply hmi
        apply hv.injective hh
        rw [← hwm, ← hw0]
        congr 1; ext; exact h0
      have hd1 : d ≠ 1 := by
        intro h1
        apply hmn
        apply hv.injective hh
        rw [← hwm, ← hw1]
        congr 1; ext; exact h1
      rw [← hw0, ← hw1, ← hwm]
      exact (hw ⟨0, hh0⟩ ⟨1, by omega⟩ ⟨d, hd_lt⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))).le

/-- Any point on the nonnegative side of all edges of a CCW convex `h`-gon falls inside one of the
`h - 2` fan triangles from `v 0`. -/
theorem exists_fan_triangle_containing {h : ℕ} (hh : 3 ≤ h) {v : Fin h → Plane}
    (_hv : IsCCWConvexPolygon v) {x : Plane}
    (hx : ∀ i : Fin h, 0 ≤ signedArea (v i) (v (nextIdx (by omega) i)) x) :
    ∃ (k : ℕ) (hk : k + 1 < h), 1 ≤ k ∧
      0 ≤ signedArea x (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) ∧
      0 ≤ signedArea x (v ⟨k + 1, hk⟩) (v ⟨0, by omega⟩) ∧
      0 ≤ signedArea x (v ⟨0, by omega⟩) (v ⟨k, by omega⟩) := by
  have hh0 : 0 < h := by omega
  let g : ℕ → ℝ := fun j =>
    if hj : j < h then signedArea (v ⟨0, hh0⟩) (v ⟨j, hj⟩) x else 0
  have hg1 : 0 ≤ g 1 := by
    have h1 : 1 < h := by omega
    simp only [g, h1, ↓reduceDIte]
    have hn : nextIdx hh0 ⟨0, hh0⟩ = ⟨1, h1⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt h1]
    simpa [hn] using hx ⟨0, hh0⟩
  have hgh : g (h - 1) ≤ 0 := by
    have hlt : h - 1 < h := by omega
    simp only [g, hlt, ↓reduceDIte]
    have hn : nextIdx hh0 ⟨h - 1, hlt⟩ = ⟨0, hh0⟩ := by
      ext
      have : h - 1 + 1 = h := by omega
      simp [nextIdx, this]
    have hedge := hx ⟨h - 1, hlt⟩
    rw [hn, signedArea_swap] at hedge
    linarith
  have step : ∀ t : ℕ, 1 ≤ t → t ≤ h - 1 →
      (0 ≤ g t) ∨ ∃ k, 1 ≤ k ∧ k + 1 ≤ t ∧ 0 ≤ g k ∧ g (k + 1) ≤ 0 := by
    intro t ht1 hth
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht1 with hbase | hgt
      · left; simpa [← hbase] using hg1
      · rcases ih (by omega) (by omega) with hgt_nonneg | ⟨k, hk1, hkt, hgk, hgk1⟩
        · rcases le_total 0 (g (t + 1)) with hnext | hneg
          · left; exact hnext
          · right; exact ⟨t, by omega, le_rfl, hgt_nonneg, hneg⟩
        · right; exact ⟨k, hk1, by omega, hgk, hgk1⟩
  obtain ⟨k, hk1, hkh1, hgk, hgk1⟩ :
      ∃ k, 1 ≤ k ∧ k + 1 ≤ h - 1 ∧ 0 ≤ g k ∧ g (k + 1) ≤ 0 := by
    rcases step (h - 1) (by omega) le_rfl with hpos_end | hex
    · have hzero : g (h - 1) = 0 := le_antisymm hgh hpos_end
      rcases eq_or_lt_of_le (show 1 ≤ h - 2 by omega) with heq1 | hlt1
      · refine ⟨1, le_rfl, by omega, hg1, ?_⟩
        have : 1 + 1 = h - 1 := by omega
        rw [this, hzero]
      · rcases step (h - 2) (by omega) (by omega) with hpos_prev | ⟨k, hk1, hkt, hgk, hgk1⟩
        · refine ⟨h - 2, by omega, by omega, hpos_prev, ?_⟩
          have : h - 2 + 1 = h - 1 := by omega
          rw [this, hzero]
        · exact ⟨k, hk1, by omega, hgk, hgk1⟩
    · exact hex
  have hk_lt : k + 1 < h := by omega
  have hkh : k < h := by omega
  refine ⟨k, hk_lt, hk1, ?_, ?_, ?_⟩
  · have hn : nextIdx hh0 ⟨k, hkh⟩ = ⟨k + 1, hk_lt⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hk_lt]
    have hedge := hx ⟨k, hkh⟩
    rw [hn, ← signedArea_cycle] at hedge
    exact hedge
  · simp only [g, hk_lt, ↓reduceDIte] at hgk1
    rw [signedArea_cycle, signedArea_swap]
    linarith
  · simp only [g, hkh, ↓reduceDIte] at hgk
    rw [signedArea_cycle]
    exact hgk

/-- Strict containment of `p` in an oriented triangle `(a, b, c)` with vertices in `H`. -/
def InStrictTriangle (H : Finset Plane) (p : Plane) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H,
    0 < signedArea a b c ∧
      0 < signedArea p b c ∧ 0 < signedArea p c a ∧ 0 < signedArea p a b

private theorem sort_extreme_finset {H : Finset Plane} (hcard : 3 ≤ H.card)
    (hgen : ∀ p ∈ H, ∀ q ∈ H, ∀ r ∈ H, p ≠ q → q ≠ r → p ≠ r → signedArea p q r ≠ 0)
    (hext : ∀ p ∈ H, ¬ InStrictTriangle H p) :
    ∃ v : Fin H.card → Plane,
      IsCCWConvexPolygon v ∧ Finset.univ.image v = H := by
  classical
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨pmin, hpminH, hxmin⟩ := H.exists_min_image (fun p => p 0) hne
  let Hx := H.filter (fun p => p 0 = pmin 0)
  have hHx : Hx.Nonempty := ⟨pmin, Finset.mem_filter.mpr ⟨hpminH, rfl⟩⟩
  obtain ⟨v0, hv0Hx, hymin⟩ := Hx.exists_min_image (fun p => p 1) hHx
  obtain ⟨hv0H, hv0x⟩ := Finset.mem_filter.mp hv0Hx
  have hv0_lex : ∀ p ∈ H, p ≠ v0 →
      v0 0 < p 0 ∨ (v0 0 = p 0 ∧ v0 1 < p 1) := by
    intro p hpH hpne
    have hle0 : v0 0 ≤ p 0 := by rw [hv0x]; exact hxmin p hpH
    rcases lt_or_eq_of_le hle0 with hlt0 | heq0
    · exact Or.inl hlt0
    · right
      refine ⟨heq0, ?_⟩
      have hpHx : p ∈ Hx := Finset.mem_filter.mpr ⟨hpH, heq0.symm.trans hv0x⟩
      have hle1 : v0 1 ≤ p 1 := hymin p hpHx
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · exact hlt1
      · exfalso; apply hpne; ext i; fin_cases i
        · exact heq0.symm
        · exact heq1.symm
  let H' := H.erase v0
  have hH'card : H'.card = H.card - 1 := Finset.card_erase_of_mem hv0H
  let rel : Plane → Plane → Prop := fun p q => 0 < signedArea v0 p q
  have rel_irrefl : ∀ p, ¬ rel p p := fun p h => by
    unfold rel at h; rw [signedArea_self_mid] at h; linarith
  have rel_asymm : ∀ p q, rel p q → ¬ rel q p := fun p q hpq hqp => by
    unfold rel at hpq hqp; rw [signedArea_swap_right] at hqp; linarith
  have rel_total : ∀ p ∈ H', ∀ q ∈ H', p ≠ q → rel p q ∨ rel q p := by
    intro p hp q hq hpq
    have hpH := Finset.mem_of_mem_erase hp
    have hqH := Finset.mem_of_mem_erase hq
    have hp0 : v0 ≠ p := (Finset.ne_of_mem_erase hp).symm
    have hq0 : v0 ≠ q := (Finset.ne_of_mem_erase hq).symm
    have hnz := hgen v0 hv0H p hpH q hqH hp0 hpq hq0
    rcases lt_trichotomy 0 (signedArea v0 p q) with hpos | hzero | hneg
    · exact Or.inl hpos
    · exact False.elim (hnz hzero.symm)
    · right; unfold rel; rw [signedArea_swap_right]; linarith
  have rel_trans : ∀ p ∈ H', ∀ q ∈ H', ∀ r ∈ H', rel p q → rel q r → rel p r := by
    intro p hp q hq r hr hpq hqr
    have hpH := Finset.mem_of_mem_erase hp
    have hqH := Finset.mem_of_mem_erase hq
    have hrH := Finset.mem_of_mem_erase hr
    have hple := hv0_lex p hpH (Finset.ne_of_mem_erase hp)
    have hqle := hv0_lex q hqH (Finset.ne_of_mem_erase hq)
    have hrle := hv0_lex r hrH (Finset.ne_of_mem_erase hr)
    have hpx : 0 ≤ p 0 - v0 0 := by rcases hple with h | ⟨h, _⟩ <;> linarith
    have hqx_pos : 0 < q 0 - v0 0 := by
      rcases hqle with h | ⟨h, hy⟩
      · linarith
      · exfalso
        have hr_nonneg : 0 ≤ r 0 - v0 0 := by rcases hrle with h' | ⟨h', _⟩ <;> linarith
        unfold rel signedArea at hqr
        have hq0eq : q 0 - v0 0 = 0 := by linarith [h]
        rw [hq0eq, zero_mul, zero_sub] at hqr
        nlinarith
    have hrx : 0 ≤ r 0 - v0 0 := by rcases hrle with h | ⟨h, _⟩ <;> linarith
    have hsum_x : 0 < (p 0 - v0 0) + (r 0 - v0 0) := by
      by_contra hnot
      have hp0eq : p 0 = v0 0 := by linarith
      have hr0eq : r 0 = v0 0 := by linarith
      have hpr_ne : p ≠ r := fun heq => rel_asymm p q hpq (heq ▸ hqr)
      have hnz := hgen v0 hv0H p hpH r hrH
        (Finset.ne_of_mem_erase hp).symm hpr_ne (Finset.ne_of_mem_erase hr).symm
      apply hnz
      unfold signedArea
      rw [hp0eq, hr0eq]; ring
    have hid : (q 0 - v0 0) * signedArea v0 p r =
        (r 0 - v0 0) * signedArea v0 p q + (p 0 - v0 0) * signedArea v0 q r := by
      unfold signedArea; ring
    unfold rel at hpq hqr ⊢
    have hrhs_pos : 0 < (r 0 - v0 0) * signedArea v0 p q + (p 0 - v0 0) * signedArea v0 q r := by
      rcases eq_or_lt_of_le hpx with hpx0 | hpx_pos
      · have hrx_pos : 0 < r 0 - v0 0 := by linarith
        linarith [mul_pos hrx_pos hpq, mul_nonneg hpx hqr.le]
      · linarith [mul_nonneg hrx hpq.le, mul_pos hpx_pos hqr]
    have hprod_pos : 0 < (q 0 - v0 0) * signedArea v0 p r := by linarith [hid, hrhs_pos]
    exact pos_of_mul_pos_right hprod_pos hqx_pos.le
  let rk : H' → Fin H'.card := fun x =>
    ⟨(H'.filter (fun a => rel a x.1)).card, by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hx_in : x.1 ∈ H'.filter (fun a => rel a x.1) := by rw [heq]; exact x.2
      exact rel_irrefl x.1 (Finset.mem_filter.mp hx_in).2⟩
  have hrk_mono : ∀ x y : H', rel x.1 y.1 → rk x < rk y := by
    intro x y hxy
    simp only [rk, Fin.mk_lt_mk]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun a ha => ?_, fun heq => ?_⟩
    · obtain ⟨haH', hax⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haH', rel_trans a haH' x.1 x.2 y.1 y.2 hax hxy⟩
    · have hx_in : x.1 ∈ H'.filter (fun a => rel a x.1) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨x.2, hxy⟩
      exact rel_irrefl x.1 (Finset.mem_filter.mp hx_in).2
  have hrk_inj : Function.Injective rk := by
    intro x y hxy
    by_contra hne
    have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rcases rel_total x.1 x.2 y.1 y.2 hne_val with h1 | h2
    · exact (hrk_mono x y h1).ne hxy
    · exact (hrk_mono y x h2).ne hxy.symm
  have hrk_bij : Function.Bijective rk :=
    (Fintype.bijective_iff_injective_and_card rk).mpr ⟨hrk_inj, (Fintype.card_coe H').trans (Fintype.card_fin H'.card).symm⟩
  let w : Fin H'.card → H' := Function.surjInv hrk_bij.2
  have hw_rk : ∀ t : Fin H'.card, rk (w t) = t := Function.surjInv_eq hrk_bij.2
  have hw_ord : ∀ a b : Fin H'.card, a < b → rel (w a).1 (w b).1 := by
    intro a b hab
    have hne : (w a).1 ≠ (w b).1 := by
      intro heq
      have : w a = w b := Subtype.ext heq
      have : a = b := by rw [← hw_rk a, ← hw_rk b, this]
      exact hab.ne this
    rcases rel_total (w a).1 (w a).2 (w b).1 (w b).2 hne with h1 | h2
    · exact h1
    · have hgt := hrk_mono (w b) (w a) h2
      rw [hw_rk, hw_rk] at hgt
      exact False.elim ((lt_asymm hab hgt).elim)
  let v : Fin H.card → Plane := fun i =>
    if hi : i.1 = 0 then v0
    else (w ⟨i.1 - 1, by omega⟩).1
  refine ⟨v, ?_, ?_⟩
  · intro i j k hij hjk
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      have hk0 : k.1 ≠ 0 := by omega
      simp only [v, hi0, hj0, hk0, ↓reduceDIte]
      exact hw_ord ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    · have hj0 : j.1 ≠ 0 := by omega
      have hk0 : k.1 ≠ 0 := by omega
      simp only [v, hi0, hj0, hk0, ↓reduceDIte]
      let pi := (w ⟨i.1 - 1, by omega⟩).1
      let pj := (w ⟨j.1 - 1, by omega⟩).1
      let pk := (w ⟨k.1 - 1, by omega⟩).1
      have h0ij : 0 < signedArea v0 pi pj :=
        hw_ord ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have h0jk : 0 < signedArea v0 pj pk :=
        hw_ord ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have h0ik : 0 < signedArea v0 pi pk :=
        hw_ord ⟨i.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hpiH : pi ∈ H := Finset.mem_of_mem_erase (w ⟨i.1 - 1, by omega⟩).2
      have hpjH : pj ∈ H := Finset.mem_of_mem_erase (w ⟨j.1 - 1, by omega⟩).2
      have hpkH : pk ∈ H := Finset.mem_of_mem_erase (w ⟨k.1 - 1, by omega⟩).2
      have hij_ne : pi ≠ pj := fun h => rel_irrefl pi (h ▸ h0ij)
      have hjk_ne : pj ≠ pk := fun h => rel_irrefl pj (h ▸ h0jk)
      have hik_ne : pi ≠ pk := fun h => rel_irrefl pi (h ▸ h0ik)
      have hnz := hgen pi hpiH pj hpjH pk hpkH hij_ne hjk_ne hik_ne
      rcases lt_trichotomy 0 (signedArea pi pj pk) with hpos | hzero | hneg
      · exact hpos
      · exact False.elim (hnz hzero.symm)
      · exfalso
        apply hext pj hpjH
        refine ⟨v0, hv0H, pi, hpiH, pk, hpkH, h0ik, ?_, ?_, ?_⟩
        · rw [signedArea_swap]; linarith
        · rw [← signedArea_cycle]; exact h0jk
        · rw [signedArea_cycle]; exact h0ij
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i.1 = 0
      · simp [v, hi0, hv0H]
      · simp only [v, hi0, ↓reduceDIte]
        exact Finset.mem_of_mem_erase (w ⟨i.1 - 1, by omega⟩).2
    · intro hxH
      by_cases hxv0 : x = v0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [v, hxv0]
      · have hxH' : x ∈ H' := Finset.mem_erase.mpr ⟨hxv0, hxH⟩
        let t := rk ⟨x, hxH'⟩
        have hwt : w t = ⟨x, hxH'⟩ := hrk_inj (by rw [hw_rk])
        refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
        simp [v, hwt]

/-- Every finite planar point set `S` (`3 ≤ S.card`) whose distinct triples all determine triangles
of area at least `m > 0` admits an extreme counterclockwise convex `h`-gon `v` (`3 ≤ h ≤ S.card`)
with vertices in `S`, interior-point triangulation bound `(2 * S.card - h - 2) * m ≤ polygonArea v`,
and strict interior containment of every remaining point of `S`. -/
theorem planar_hull_decomposition {S : Finset Plane} (hcard : 3 ≤ S.card) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → m ≤ triangleArea p q r) :
    ∃ (h : ℕ) (hh : 3 ≤ h) (v : Fin h → Plane),
      h ≤ S.card ∧
      IsCCWConvexPolygon v ∧
      Finset.univ.image v ⊆ S ∧
      ((2 * S.card - h - 2 : ℕ) : ℝ) * m ≤ polygonArea (by omega) v ∧
      ∀ p ∈ S \ Finset.univ.image v, ∀ i : Fin h,
        m ≤ signedArea p (v i) (v (nextIdx (by omega) i)) := by
  classical
  have hgen : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → signedArea p q r ≠ 0 := by
    intro p hp q hq r hr hpq hqr hpr hz
    have hle := hmin p hp q hq r hr hpq hqr hpr
    rw [triangleArea_eq_abs_signedArea, hz, abs_zero] at hle
    linarith
  have extract_hull : ∀ (k : ℕ) (H : Finset Plane), H.card = k → 3 ≤ H.card → H ⊆ S →
      (∀ u w : Plane, (∀ z ∈ H, 0 ≤ signedArea u w z) → ∀ x ∈ S, 0 ≤ signedArea u w x) →
      ∃ H₀ : Finset Plane, 3 ≤ H₀.card ∧ H₀ ⊆ H ∧ (∀ p ∈ H₀, ¬ InStrictTriangle H₀ p) ∧
        (∀ u w : Plane, (∀ z ∈ H₀, 0 ≤ signedArea u w z) → ∀ x ∈ S, 0 ≤ signedArea u w x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H hHk hH3 hHS hdom
      by_cases hex : ∃ p ∈ H, InStrictTriangle H p
      · obtain ⟨p, hpH, a, haH, b, hbH, c, hcH, habc, hpbc, hpca, hpab⟩ := hex
        have hpa : p ≠ a := fun h => by subst h; rw [signedArea_self_outer] at hpca; linarith
        have hpb : p ≠ b := fun h => by subst h; rw [signedArea_self_left] at hpbc; linarith
        have hpc : p ≠ c := fun h => by subst h; rw [signedArea_self_outer] at hpbc; linarith
        have hab : a ≠ b := fun h => by subst h; rw [signedArea_self_left] at habc; linarith
        have hbc : b ≠ c := fun h => by subst h; rw [signedArea_self_mid] at habc; linarith
        have hac : a ≠ c := fun h => by subst h; rw [signedArea_self_outer] at habc; linarith
        let H' := H.erase p
        have haH' : a ∈ H' := Finset.mem_erase.mpr ⟨hpa.symm, haH⟩
        have hbH' : b ∈ H' := Finset.mem_erase.mpr ⟨hpb.symm, hbH⟩
        have hcH' : c ∈ H' := Finset.mem_erase.mpr ⟨hpc.symm, hcH⟩
        have h3sub : ({a, b, c} : Finset Plane) ⊆ H' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have h3card : ({a, b, c} : Finset Plane).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hH'3 : 3 ≤ H'.card := h3card ▸ Finset.card_le_card h3sub
        have hH'lt : H'.card < k := by rw [← hHk]; exact Finset.card_erase_lt_of_mem hpH
        have hdom' : ∀ u w : Plane,
            (∀ z ∈ H', 0 ≤ signedArea u w z) → ∀ x ∈ S, 0 ≤ signedArea u w x := by
          intro u w huw
          apply hdom u w
          intro z hzH
          by_cases hzp : z = p
          · subst hzp
            have ha0 := huw a haH'
            have hb0 := huw b hbH'
            have hc0 := huw c hcH'
            have hbary := signedArea_barycentric_eval u w a b c z
            nlinarith
          · exact huw z (Finset.mem_erase.mpr ⟨hzp, hzH⟩)
        obtain ⟨H₀, hH₀3, hH₀sub, hH₀ext, hH₀dom⟩ :=
          ih H'.card hH'lt H' rfl hH'3 ((Finset.erase_subset p H).trans hHS) hdom'
        exact ⟨H₀, hH₀3, hH₀sub.trans (Finset.erase_subset p H), hH₀ext, hH₀dom⟩
      · exact ⟨H, hH3, Finset.Subset.rfl, fun p hp h => hex ⟨p, hp, h⟩, hdom⟩
  obtain ⟨H, hH3, hHS, hHext, hHdom⟩ :=
    extract_hull S.card S rfl hcard Finset.Subset.rfl (fun _ _ h x hx => h x hx)
  have hHgen : ∀ p ∈ H, ∀ q ∈ H, ∀ r ∈ H, p ≠ q → q ≠ r → p ≠ r → signedArea p q r ≠ 0 :=
    fun p hp q hq r hr => hgen p (hHS hp) q (hHS hq) r (hHS hr)
  obtain ⟨v, hv, hv_img⟩ := sort_extreme_finset hH3 hHgen hHext
  let h := H.card
  have hh0 : 0 < h := by omega
  have hS_in_v : ∀ x ∈ S, ∀ i : Fin h, 0 ≤ signedArea (v i) (v (nextIdx hh0 i)) x := by
    intro x hxS i
    apply hHdom (v i) (v (nextIdx hh0 i)) _ x hxS
    intro z hzH
    rw [← hv_img] at hzH
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hzH
    exact edge_signedArea_nonneg hH3 hv i m
  have hS_strict : ∀ p ∈ S \ H, ∀ i : Fin h, m ≤ signedArea p (v i) (v (nextIdx hh0 i)) := by
    intro p hp i
    obtain ⟨hpS, hpnotH⟩ := Finset.mem_sdiff.mp hp
    have hmemH (idx : Fin h) : v idx ∈ H :=
      Eq.mp (congrArg (v idx ∈ ·) hv_img) (Finset.mem_image_of_mem v (Finset.mem_univ idx))
    have hviH : v i ∈ H := hmemH i
    have hvnH : v (nextIdx hh0 i) ∈ H := hmemH (nextIdx hh0 i)
    have hp1 : p ≠ v i := fun heq => hpnotH (heq ▸ hviH)
    have hp2 : p ≠ v (nextIdx hh0 i) := fun heq => hpnotH (heq ▸ hvnH)
    have h12 : v i ≠ v (nextIdx hh0 i) := by
      intro heq
      have hinj := hv.injective hH3 heq
      have : i.1 ≠ (i.1 + 1) % h := by
        rcases Nat.eq_or_lt_of_le (show i.1 + 1 ≤ h by omega) with htop | hlt
        · rw [htop, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt hlt]; omega
      exact this (congrArg Fin.val hinj)
    have hnonneg : 0 ≤ signedArea p (v i) (v (nextIdx hh0 i)) := by
      rw [signedArea_cycle]; exact hS_in_v p hpS i
    have hge := hmin p hpS (v i) (hHS hviH) (v (nextIdx hh0 i)) (hHS hvnH) hp1 h12 hp2
    rwa [triangleArea_eq_abs_signedArea, abs_of_nonneg hnonneg] at hge
  let Tri := Plane × Plane × Plane
  let triArea : Tri → ℝ := fun t => signedArea t.1 t.2.1 t.2.2
  let triValid : Finset Plane → Tri → Prop := fun T t =>
    t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧ 0 < signedArea t.1 t.2.1 t.2.2
  let triCovers : Tri → Plane → Prop := fun t x =>
    0 ≤ signedArea x t.2.1 t.2.2 ∧ 0 ≤ signedArea x t.2.2 t.1 ∧ 0 ≤ signedArea x t.1 t.2.1
  let L0 : List Tri :=
    (List.range (h - 2)).attach.map fun ⟨j, hj⟩ =>
      have hjlt : j < h - 2 := List.mem_range.mp hj
      (v ⟨0, hh0⟩, v ⟨j + 1, by omega⟩, v ⟨j + 2, by omega⟩)
  have hL0_len : L0.length = h - 2 := by simp [L0]
  have hL0_valid : ∀ t ∈ L0, triValid H t := by
    intro t ht
    simp only [L0, List.mem_map, List.mem_attach, true_and] at ht
    obtain ⟨⟨j, hj⟩, rfl⟩ := ht
    have hjlt : j < h - 2 := List.mem_range.mp hj
    have hmem (idx : Fin h) : v idx ∈ H := by
      rw [← hv_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨hmem _, hmem _, hmem _, ?_⟩
    exact hv ⟨0, hh0⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hL0_cov : ∀ x ∈ S, ∃ t ∈ L0, triCovers t x := by
    intro x hxS
    obtain ⟨k, hklt, hk1, hc1, hc2, hc3⟩ := exists_fan_triangle_containing hH3 hv (hS_in_v x hxS)
    have hkm1 : k - 1 < h - 2 := by omega
    refine ⟨(v ⟨0, hh0⟩, v ⟨(k - 1) + 1, by omega⟩, v ⟨(k - 1) + 2, by omega⟩), ?_, ?_⟩
    · simp only [L0, List.mem_map, List.mem_attach, true_and]
      exact ⟨⟨k - 1, List.mem_range.mpr hkm1⟩, rfl⟩
    · have hk_eq1 : (⟨(k - 1) + 1, by omega⟩ : Fin h) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hk_eq2 : (⟨(k - 1) + 2, by omega⟩ : Fin h) = ⟨k + 1, hklt⟩ := Fin.ext (by dsimp only; omega)
      simpa only [triCovers, hk_eq1, hk_eq2] using ⟨hc1, hc2, hc3⟩
  have hL0_sum : (L0.map triArea).sum = polygonArea hh0 v := by
    rw [polygonArea_eq_fan_sum hH3 v]
    have hIco : Finset.Ico 1 (h - 1) = (Finset.range (h - 2)).image (fun j => j + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hIco, Finset.sum_image (fun a _ b _ hab => by omega)]
    simp only [L0, List.map_map, Finset.sum_range]
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range, List.getElem_ofFn,
        Function.comp_apply, triArea]
      have hjlt : j + 1 + 1 < H.card := by simp at hj1; omega
      simp [hjlt]
  have insert_one : ∀ (T : Finset Plane) (L : List Tri) (q : Plane),
      T ⊆ S → q ∈ S → q ∉ T →
      (∀ t ∈ L, triValid T t) → (∀ x ∈ S, ∃ t ∈ L, triCovers t x) →
      ∃ L' : List Tri,
        L'.length = L.length + 2 ∧
        (∀ t ∈ L', triValid (insert q T) t) ∧
        (∀ x ∈ S, ∃ t ∈ L', triCovers t x) ∧
        (L'.map triArea).sum = (L.map triArea).sum := by
    intro T L q hTS hqS hqnotT hval hcov
    obtain ⟨t0, ht0_mem, hq_cov⟩ := hcov q hqS
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem ht0_mem
    rcases t0 with ⟨a, b, c⟩
    obtain ⟨haT, hbT, hcT, habc⟩ := hval (a, b, c) (by simp)
    obtain ⟨hqbc0, hqca0, hqab0⟩ := hq_cov
    have hab : a ≠ b := fun h => by subst h; rw [signedArea_self_left] at habc; linarith
    have hbc : b ≠ c := fun h => by subst h; rw [signedArea_self_mid] at habc; linarith
    have hac : a ≠ c := fun h => by subst h; rw [signedArea_self_outer] at habc; linarith
    have hqa : q ≠ a := fun h => hqnotT (h ▸ haT)
    have hqb : q ≠ b := fun h => hqnotT (h ▸ hbT)
    have hqc : q ≠ c := fun h => hqnotT (h ▸ hcT)
    have hqbc : 0 < signedArea q b c :=
      lt_of_le_of_ne hqbc0 (hgen q hqS b (hTS hbT) c (hTS hcT) hqb hbc hqc).symm
    have hqca : 0 < signedArea q c a :=
      lt_of_le_of_ne hqca0 (hgen q hqS c (hTS hcT) a (hTS haT) hqc hac.symm hqa).symm
    have hqab : 0 < signedArea q a b :=
      lt_of_le_of_ne hqab0 (hgen q hqS a (hTS haT) b (hTS hbT) hqa hab hqb).symm
    let L' : List Tri := L1 ++ [(q, b, c), (q, c, a), (q, a, b)] ++ L2
    refine ⟨L', by simp [L']; omega, ?_, ?_, ?_⟩
    · intro t ht
      simp only [L', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (ht1 | (rfl | rfl | rfl)) | ht2
      · obtain ⟨h1, h2, h3, h4⟩ := hval t (by simp [ht1])
        exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
          Finset.mem_insert_of_mem h3, h4⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hbT,
          Finset.mem_insert_of_mem hcT, hqbc⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hcT,
          Finset.mem_insert_of_mem haT, hqca⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem haT,
          Finset.mem_insert_of_mem hbT, hqab⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hval t (by simp [ht2])
        exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2,
          Finset.mem_insert_of_mem h3, h4⟩
    · intro x hxS
      obtain ⟨t, ht, hxc⟩ := hcov x hxS
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with ht1 | (rfl | ht2)
      · exact ⟨t, by simp [L', ht1], hxc⟩
      · obtain ⟨hxbc, hxca, hxab⟩ := hxc
        let da := signedArea q a x
        let db := signedArea q b x
        let dc := signedArea q c x
        have hrel : signedArea q b c * da + signedArea q c a * db + signedArea q a b * dc = 0 := by
          unfold da db dc signedArea; ring
        by_cases h1 : 0 ≤ db ∧ dc ≤ 0
        · refine ⟨(q, b, c), by simp [L'], hxbc, ?_, ?_⟩
          · dsimp only; rw [← signedArea_cycle, signedArea_swap_right]; linarith [h1.2]
          · dsimp only; rw [signedArea_cycle]; exact h1.1
        · by_cases h2 : 0 ≤ dc ∧ da ≤ 0
          · refine ⟨(q, c, a), by simp [L'], hxca, ?_, ?_⟩
            · dsimp only; rw [← signedArea_cycle, signedArea_swap_right]; linarith [h2.2]
            · dsimp only; rw [signedArea_cycle]; exact h2.1
          · have h3 : 0 ≤ da ∧ db ≤ 0 := by
              by_contra h3not
              rcases lt_or_ge db 0 with hdb_neg | hdb_pos
              · have hda_neg : da < 0 := by
                  by_contra hda_pos
                  exact h3not ⟨not_lt.mp hda_pos, hdb_neg.le⟩
                have hdc_neg : dc < 0 := by
                  by_contra hdc_pos
                  exact h2 ⟨not_lt.mp hdc_pos, hda_neg.le⟩
                nlinarith
              · have hdc_pos : 0 < dc := by
                  by_contra hdc_le
                  exact h1 ⟨hdb_pos, not_lt.mp hdc_le⟩
                have hda_pos : 0 < da := by
                  by_contra hda_le
                  exact h2 ⟨hdc_pos.le, not_lt.mp hda_le⟩
                nlinarith
            refine ⟨(q, a, b), by simp [L'], hxab, ?_, ?_⟩
            · dsimp only; rw [← signedArea_cycle, signedArea_swap_right]; linarith [h3.2]
            · dsimp only; rw [signedArea_cycle]; exact h3.1
      · exact ⟨t, by simp [L', ht2], hxc⟩
    · simp only [L', List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, triArea]
      have hfour := signedArea_four_point a b c q
      linarith
  have insert_all : ∀ (R : Finset Plane), Disjoint H R → R ⊆ S →
      ∃ L : List Tri,
        L.length = (h - 2) + 2 * R.card ∧
        (∀ t ∈ L, triValid (H ∪ R) t) ∧
        (∀ x ∈ S, ∃ t ∈ L, triCovers t x) ∧
        (L.map triArea).sum = polygonArea hh0 v := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _ _
      refine ⟨L0, by simp [hL0_len], ?_, hL0_cov, hL0_sum⟩
      simpa using hL0_valid
    | @insert q R hqR ih =>
      intro hdisj hRS
      have hdisj' : Disjoint H R := hdisj.mono_right (Finset.subset_insert q R)
      have hRS' : R ⊆ S := (Finset.subset_insert q R).trans hRS
      obtain ⟨L, hlen, hval, hcov, hsum⟩ := ih hdisj' hRS'
      have hqS : q ∈ S := hRS (Finset.mem_insert_self q R)
      have hqnotHR : q ∉ H ∪ R := by
        simp only [Finset.mem_union, not_or]
        refine ⟨fun hqH => Finset.disjoint_left.mp hdisj hqH (Finset.mem_insert_self q R), hqR⟩
      obtain ⟨L', hlen', hval', hcov', hsum'⟩ :=
        insert_one (H ∪ R) L q (Finset.union_subset hHS hRS') hqS hqnotHR hval hcov
      refine ⟨L', ?_, ?_, hcov', hsum'.trans hsum⟩
      · rw [hlen', hlen, Finset.card_insert_of_notMem hqR]; omega
      · intro t ht
        have hv' := hval' t ht
        have hunion : insert q (H ∪ R) = H ∪ insert q R := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_union]
          exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
            fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
            (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩
        rwa [← hunion]
  obtain ⟨L, hL_len, hL_val, _, hL_sum⟩ :=
    insert_all (S \ H) Finset.disjoint_sdiff Finset.sdiff_subset
  have hHR_eq : H ∪ (S \ H) = S := Finset.union_sdiff_of_subset hHS
  have hcard_R : (S \ H).card = S.card - h := Finset.card_sdiff_of_subset hHS
  have hHS_le : h ≤ S.card := Finset.card_le_card hHS
  have hlen_eq : L.length = 2 * S.card - h - 2 := by omega
  have htri_ge : ∀ a ∈ L.map triArea, m ≤ a := by
    intro a ha
    obtain ⟨t, htL, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1, h2, h3, hpos⟩ := hL_val t htL
    rw [hHR_eq] at h1 h2 h3
    have hne12 : t.1 ≠ t.2.1 := fun heq => by rw [heq, signedArea_self_left] at hpos; linarith
    have hne23 : t.2.1 ≠ t.2.2 := fun heq => by rw [heq, signedArea_self_mid] at hpos; linarith
    have hne13 : t.1 ≠ t.2.2 := fun heq => by rw [heq, signedArea_self_outer] at hpos; linarith
    have hge := hmin t.1 h1 t.2.1 h2 t.2.2 h3 hne12 hne23 hne13
    rwa [triangleArea_eq_abs_signedArea, abs_of_pos hpos] at hge
  have hlist_bound : ∀ l : List ℝ, (∀ a ∈ l, m ≤ a) → (l.length : ℝ) * m ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      have hx : m ≤ x := hall x List.mem_cons_self
      have hxs : (xs.length : ℝ) * m ≤ xs.sum :=
        ih (fun a ha => hall a (List.mem_cons_of_mem x ha))
      linarith
  have harea_bound : ((2 * S.card - h - 2 : ℕ) : ℝ) * m ≤ polygonArea hh0 v := by
    rw [← hL_sum, ← hlen_eq]
    have hmap_len : (L.map triArea).length = L.length := List.length_map _
    rw [← hmap_len]
    exact hlist_bound _ htri_ge
  refine ⟨h, hH3, v, hHS_le, hv, ?_, harea_bound, ?_⟩
  · rw [hv_img]; exact hHS
  · rw [hv_img]; exact hS_strict

end TruthMines.HeilbronnTriangle
