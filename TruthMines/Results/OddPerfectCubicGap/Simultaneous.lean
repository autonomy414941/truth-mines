module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Simultaneous estimates on a geometric progression

We use the common-height idea of OpenAI's arithmetic tensor geometry (Family 385)
in a finite elementary form. We put all the local tests on one progression in a
single box. A collision makes every tested difference small at the real place.
The local equations then become integral equations, to which a maximum principle
applies. A second use of the same partition compares two orders of approximation.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset

private def binOf {m : ℕ} (hm : 0 < m) (M x : ℕ) (hM : 0 < M) (hx : x < m) : Fin M :=
  ⟨M * x / m, (Nat.div_lt_iff_lt_mul hm).2
    (Nat.mul_lt_mul_of_pos_left hx (by omega))⟩

private theorem close_bins {m M x y : ℕ} (hm : 0 < m)
    (h : M * x / m = M * y / m) : M * x < M * y + m := by
  have hx := Nat.mod_add_div (M * x) m
  have hy := Nat.mod_add_div (M * y) m
  rw [h] at hx
  have := Nat.mod_lt (M * x) hm
  omega

/-- Two nearby multiples in the residue circle. The error is given by two
natural numbers to avoid negative exponents in the applications. -/
theorem close_exponents {D a L H : ℕ} (ha : 0 < a) (haD : a ≤ D)
    (hL : 0 < L) (hH : D ≤ H * a) :
    ∃ u j x y : ℕ, 0 < u ∧ u ≤ L ∧ 0 < j ∧ j ≤ L * H ∧
      u * D + y = j * a + x ∧ L * x ≤ a ∧ L * y ≤ a := by
  let f : Fin (L + 1) → Fin L := fun i =>
    binOf ha L (i.val * D % a) hL (Nat.mod_lt _ ha)
  obtain ⟨i, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have he' : L * (i.val * D % a) / a = L * (k.val * D % a) / a :=
    congrArg Fin.val he
  have hn : i.val ≠ k.val := fun h => hne (Fin.ext h)
  suffices ∀ b c : ℕ, c < b → b ≤ L →
      L * (b * D % a) / a = L * (c * D % a) / a →
      ∃ u j x y : ℕ, 0 < u ∧ u ≤ L ∧ 0 < j ∧ j ≤ L * H ∧
        u * D + y = j * a + x ∧ L * x ≤ a ∧ L * y ≤ a by
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact this k.val i.val hl (by omega) he'.symm
    · exact this i.val k.val hl (by omega) he'
  intro b c hcb hb heq
  have hd : c * D / a < b * D / a := by
    have hh := Nat.mul_le_mul_right D hcb
    rw [Nat.succ_mul] at hh
    have h1 := Nat.mod_add_div (b * D) a
    have h2 := Nat.mod_add_div (c * D) a
    have h3 := Nat.mod_lt (b * D) ha
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  have hm : b * D / a ≤ L * H := by
    apply Nat.div_le_of_le_mul
    calc
      b * D ≤ L * (H * a) := Nat.mul_le_mul hb hH
      _ = a * (L * H) := by ring
  refine ⟨b-c,b*D/a-c*D/a,b*D%a-c*D%a,c*D%a-b*D%a,
    by omega, by omega, Nat.sub_pos_of_lt hd, (Nat.sub_le _ _).trans hm, ?_, ?_, ?_⟩
  · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (_ / a), Nat.mul_comm (_ / a)]
    exact (show ∀ x y u v s t : ℕ, u+s=x → v+t=y → y ≤ x → t ≤ s →
        x-y+(v-u) = s-t+(u-v) from by
          intro x y u v s t h₁ h₂ h₃ h₄
          omega) _ _ _ _ _ _ (Nat.mod_add_div _ _) (Nat.mod_add_div _ _)
          (Nat.mul_le_mul_right _ hcb.le) (Nat.mul_le_mul_left _ hd.le)
  · rw [Nat.mul_sub]
    have := close_bins ha heq
    omega
  · rw [Nat.mul_sub]
    have := close_bins ha heq.symm
    omega

/-- Lift a short simultaneous collision in the coordinate lines of a progression. -/
private theorem short_lift {m M h : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hsize : M ^ h < m) (r : ℕ) :
    ∃ z : ℕ → ℤ, z 0 ≠ 0 ∧
      (∀ i < h, |z i| * M < (m : ℤ)) ∧
      (∀ i, z i ≡ z 0 * (r : ℤ)^i [ZMOD (m : ℤ)]) ∧
      (∀ i j, r^i ≡ r^j [MOD m] → z i = z j) := by
  let v (x : Fin m) (i : ℕ) := (x.val * r^i) % m
  let f (x : Fin m) (i : Fin h) := binOf hm M (v x i.val) hM (Nat.mod_lt _ hm)
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [Fintype.card_fun] using hsize)
  let z (i : ℕ) : ℤ := (v x i : ℤ) - v y i
  have hz : z 0 = (x.val : ℤ) - y.val := by
    simp only [z, v, pow_zero, mul_one, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [hz]
    exact sub_ne_zero.mpr (by exact_mod_cast fun h => hxy (Fin.ext h))
  · intro i hi
    have hc : M * v x i / m = M * v y i / m :=
      congrArg Fin.val (congrFun he ⟨i,hi⟩)
    have h₁ := close_bins hm hc
    have h₂ := close_bins hm hc.symm
    zify at h₁ h₂
    dsimp only [z]
    rw [← abs_of_nonneg (Int.natCast_nonneg M), ← abs_mul, abs_lt]
    constructor <;> linarith
  · intro i
    have hxy' := (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (x.val * r^i) m)).sub
      (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (y.val * r^i) m))
    rw [hz, sub_mul]
    push_cast at hxy'
    exact hxy'
  · intro i j hij
    have hx : v x i = v x j := hij.mul_left x.val
    have hy : v y i = v y j := hij.mul_left y.val
    simp only [z,hx,hy]

/-- A nonzero integer multiple cannot be strictly shorter than its modulus. -/
theorem abs_ge_modulus {n x : ℤ} (h : n ∣ x) (hne : x ≠ 0) : n ≤ |x| := by
  exact Int.le_of_dvd (abs_pos.mpr hne) (by
    rcases le_total 0 x with hx | hx
    · rwa [abs_of_nonneg hx]
    · rwa [abs_of_nonpos hx, dvd_neg])

private theorem eq_of_close {x y m : ℤ} (h : x ≡ y [ZMOD m])
    (hl : |x - y| < m) : x = y := by
  by_contra he
  exact hl.not_ge (abs_ge_modulus (Int.modEq_iff_dvd.mp h.symm) (sub_ne_zero.mpr he))

private theorem force_step {x y z S W m M : ℤ} (hS : 0 < S) (hW : 0 < W)
    (hsize : 2 * W * (S + 1) ≤ M)
    (hx : |x| * M < m) (hy : |y| ≤ |x|) (hz : |z| ≤ |x|)
    (h : W * ((S+1)*x) ≡ W * (S*y+z) [ZMOD m]) : y = x := by
  have hsmall : |W*((S+1)*x) - W*(S*y+z)| < m := by
    refine lt_of_le_of_lt ?_ hx
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos hW, abs_of_pos (show 0 < S+1 by omega)]
    have hb : |S*y+z| ≤ S*|x|+|x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hS]
      exact add_le_add (mul_le_mul_of_nonneg_left hy hS.le) hz
    linarith only [mul_le_mul_of_nonneg_left hb hW.le,
      mul_le_mul_of_nonneg_right hsize (abs_nonneg x)]
  have he := mul_left_cancel₀ hW.ne' (eq_of_close h hsmall)
  have hyy := abs_le.mp hy
  have hzz := abs_le.mp hz
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hyy hzz
    apply le_antisymm hyy.2
    exact (mul_le_mul_iff_right₀ hS).mp (by linarith)
  · rw [abs_of_nonpos hx0] at hyy hzz
    apply le_antisymm _ (by linarith)
    exact (mul_le_mul_iff_right₀ hS).mp (by linarith)

/-- Lift the weighted linear relation at a coordinate where the maximum
absolute value occurs. -/
private theorem next_eq {m M r S W D : ℕ} (hS : 0 < S) (hW : 0 < W)
    (hsize : 2 * W * (S + 1) ≤ M)
    (hR : W * (S + 1) ≡ W * (S*r + r^D) [MOD m])
    {z : ℕ → ℤ} (hz : ∀ i, z i ≡ z 0 * (r : ℤ)^i [ZMOD (m : ℤ)])
    {i : ℕ} (hs : |z i| * M < (m : ℤ)) (hn : |z (i+1)| ≤ |z i|)
    (hD : |z (i+D)| ≤ |z i|) : z (i+1) = z i := by
  apply force_step (S := S) (W := W) (by exact_mod_cast hS) (by exact_mod_cast hW)
    (by exact_mod_cast hsize) hs hn hD
  have he := Int.natCast_modEq_iff.mpr hR
  push_cast at he
  refine (((hz i).mul_left ((S : ℤ)+1)).mul_left W).trans ?_
  refine Int.ModEq.trans ?_
    (((((hz (i+1)).mul_left S).add (hz (i+D))).mul_left W).symm)
  convert he.mul_right (z 0 * (r : ℤ)^i) using 1 <;> ring

/-- If the short progression has a strictly contracting return map after
`a` steps, then the modulus fits in the box. -/
theorem contracted_box {m M r S W D a : ℕ} {C : ℤ}
    (hm : 0 < m) (ha : 0 < a) (hD : 0 < D) (hS : 0 < S) (hW : 0 < W)
    (hsize : 2 * W * (S + 1) ≤ M)
    (hR : W * (S + 1) ≡ W * (S*r + r^D) [MOD m])
    (hC : C * (r : ℤ)^a ≡ 1 [ZMOD (m : ℤ)])
    (hc : 1 < |C|) (hM : |C| + 1 ≤ M) :
    m ≤ M ^ (D+a) := by
  by_contra! hbig
  obtain ⟨z,hz0,hs,hz,-⟩ := short_lift hm (by omega) hbig r
  obtain ⟨i,hi,hmax⟩ := (range (D+a)).exists_max_image (fun j => |z j|)
    ⟨0,mem_range.mpr (by omega)⟩
  have hi' := mem_range.mp hi
  have hpos : 0 < |z i| := (abs_pos.mpr hz0).trans_le (hmax _ (mem_range.mpr (by omega)))
  have he : ∀ j < D+a, z j = z i → j < a := by
    intro j hj heq
    by_contra! hja
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hja
    have hk : k < D+a := by omega
    have hbound : |z k| ≤ |z (a+k)| := heq.symm ▸ hmax k (mem_range.mpr hk)
    have hident : C*z (a+k) ≡ z k [ZMOD (m : ℤ)] := by
      refine ((hz (a+k)).mul_left C).trans (Int.ModEq.trans ?_ (hz k).symm)
      convert hC.mul_right (z 0 * (r : ℤ)^k) using 1 <;> ring
    have hsmall : |C*z (a+k) - z k| < (m : ℤ) := by
      refine lt_of_le_of_lt ?_ (hs (a+k) hj)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [hbound, mul_le_mul_of_nonneg_right hM (abs_nonneg (z (a+k)))]
    have he' := congrArg (fun x : ℤ => |x|) (eq_of_close hident hsmall)
    rw [abs_mul] at he'
    rw [heq] at he' hbound
    linarith only [he',hbound,mul_lt_mul_of_pos_right hc hpos]
  have hi0 := he i hi' rfl
  have hstep : ∀ j, i ≤ j → j ≤ a → z j = z i := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ j _ ih =>
      intro hj
      have hh := ih (by omega)
      have hlo : |z (j+1)| ≤ |z j| := by
        rw [hh]
        exact hmax _ (mem_range.mpr (by omega))
      have hhi : |z (j+D)| ≤ |z j| := by
        rw [hh]
        exact hmax _ (mem_range.mpr (by omega))
      exact (next_eq hS hW hsize hR hz (hs j (by omega)) hlo hhi).trans hh
  exact (Nat.lt_irrefl a) (he a (by omega) (hstep a hi0.le le_rfl))

/-- If the progression closes up after `a` steps, only `a` coordinates cost
anything. The sole exceptional residue is the constant progression. -/
theorem periodic_box {p M r S W D a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hS : 0 < S) (hW : 0 < W) (hsize : 2 * W * (S + 1) ≤ M)
    (hR : W * (S + 1) ≡ W * (S*r + r^D) [MOD p])
    (hC : r^a ≡ 1 [MOD p]) (hr : ¬r ≡ 1 [MOD p]) :
    p ≤ M^a := by
  by_contra! hbig
  obtain ⟨z,hz0,hs,hz,hper⟩ := short_lift hp.pos (lt_of_lt_of_le (by positivity) hsize) hbig r
  have hzper (j : ℕ) : z j = z (j%a) := by
    refine hper _ _ ?_
    have he := (hC.pow (j/a)).mul_left (r^(j%a))
    rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at he
  obtain ⟨i,hi,hmax⟩ := (range a).exists_max_image (fun j => |z j|)
    ⟨0,mem_range.mpr ha⟩
  have hi' := mem_range.mp hi
  have hzmax (j : ℕ) : |z j| ≤ |z i| := by
    rw [hzper j]
    exact hmax _ (mem_range.mpr (Nat.mod_lt _ ha))
  have hsall (j : ℕ) : |z j| * M < (p : ℤ) := by
    rw [hzper j]
    exact hs _ (Nat.mod_lt _ ha)
  have he (j : ℕ) (hij : i ≤ j) : z j = z i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      have hn : |z (j+1)| ≤ |z j| := by rw [ih]; exact hzmax _
      have hd : |z (j+D)| ≤ |z j| := by rw [ih]; exact hzmax _
      exact (next_eq hS hW hsize hR hz (hsall j) hn hd).trans ih
  have hfirst : z 1 = z 0 := by
    have hc := (he (a+1) (by omega)).trans (he a hi'.le).symm
    rw [hper (a+1) 1 (by simpa only [pow_add,one_mul] using hC.mul_right (r^1)),
      hper a 0 (by simpa only [pow_zero] using hC)] at hc
    exact hc
  have hcong := (hz 1).symm
  rw [hfirst, pow_one] at hcong
  have hprod : (p : ℤ) ∣ z 0 * (1-(r : ℤ)) := by
    rw [mul_sub,mul_one]
    exact Int.modEq_iff_dvd.mp hcong
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hdvd | hdvd
  · have hsmall := hs 0 ha
    have hM : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M from lt_of_lt_of_le (by positivity) hsize)
    have hge := abs_ge_modulus hdvd hz0
    linarith only [hsmall,hge, mul_le_mul_of_nonneg_left hM (abs_nonneg (z 0))]
  · exact hr (Int.natCast_modEq_iff.mp (by simpa using Int.modEq_iff_dvd.mpr hdvd))

end TruthMines.Results.OddPerfectCubicGap
