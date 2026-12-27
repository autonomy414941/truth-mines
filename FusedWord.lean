module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

/-!
# Comparing a supported Wilson word with its product of increments

The list consists of the transported unit quaternion increments in
cyclic order. The old face p is the final multiplier. No increment
is required to lie in a chart.
-/

@[expose] public section
namespace FusedWord
open scoped Quaternion RealInnerProductSpace
noncomputable section

def l (a : ℍ) : ℝ := 1-a.re
def t (p a : ℍ) := l (a*p) - l p - p.re*l a
def s (L : List ℍ) := (L.map l).sum
def lin (L : List ℍ) := (L.map (fun a => a-1)).sum
def rem (L : List ℍ) := L.prod - 1 - lin L

theorem chord {a : ℍ} (ha : ‖a‖ = 1) : ‖a-1‖^2 = 2*l a := by
  rw [norm_sub_sq_real, norm_one, ha, Quaternion.inner_def]
  simp [l]
  ring

theorem chain {a : ℍ} (ha : ‖a‖ = 1) (p : ℍ) :
    ‖a*p-1‖ ≤ ‖a-1‖+‖p-1‖ := by
  rw [show a*p-1 = a-1 + a*(p-1) by noncomm_ring]
  simpa [norm_mul,ha] using norm_add_le (a-1) (a*(p-1))

theorem penalty {a : ℍ} (ha : ‖a‖ = 1) {L : List ℍ}
    (hL : ∀ b ∈ L, ‖b‖ = 1) :
    ‖a-1‖ * ‖L.prod-1‖ ≤ (L.length : ℝ)*l a + s L := by
  induction L with
  | nil => simp [s]
  | cons b L ih =>
    obtain ⟨hb,h⟩ := List.forall_mem_cons.mp hL
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      s, List.map_cons, List.sum_cons]
    refine (mul_le_mul_of_nonneg_left (chain hb _) (norm_nonneg _)).trans ?_
    change _ ≤ _ + (l b + s L)
    linarith only [ih h, chord ha, chord hb, sq_nonneg (‖a-1‖ - ‖b-1‖)]

theorem bound {L : List ℍ} (hL : ∀ a ∈ L, ‖a‖ = 1) :
    ‖rem L‖ ≤ ((L.length : ℝ)-1)*s L := by
  induction L with
  | nil => simp [rem,lin,s]
  | cons a L ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp hL
    rw [show rem (a :: L) = (a-1)*(L.prod-1) + rem L by
      simp only [rem,lin,List.prod_cons,List.map_cons,List.sum_cons]
      noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show s (a::L) = l a + s L by simp [s]]
    linarith only [ih h, penalty ha h]

theorem linear (p : ℍ) (L : List ℍ) :
    (L.map (t p)).sum = -(lin L * p).re - p.re*s L := by
  induction L with
  | nil => simp [lin,s]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [s,lin,t,l,List.map_cons,List.sum_cons,add_mul,sub_mul,one_mul,
      Quaternion.re_sub,Quaternion.re_add]
    ring

theorem lin_re (L : List ℍ) : (lin L).re = -s L := by
  induction L with
  | nil => simp [lin,s]
  | cons a L ih =>
    rw [show lin (a::L) = a-1 + lin L by simp [lin],Quaternion.re_add,ih]
    simp [s,l]
    ring

theorem identity (p : ℍ) (L : List ℍ) :
    l (L.prod*p)-l p-(L.map (t p)).sum-l L.prod =
    -l p*s L - (rem L*(p-1)).re := by
  rw [linear]
  simp only [l,rem,mul_sub,sub_mul,mul_one,one_mul,Quaternion.re_sub,show (1:ℍ).re = 1 by rfl, lin_re]
  ring

theorem support {p : ℍ} (hp : ‖p‖ = 1) {L : List ℍ}
    (hL : ∀ a ∈ L, ‖a‖ = 1) :
    |l (L.prod*p)-l p-(L.map (t p)).sum-l L.prod| ≤
      (‖p-1‖^2/2 + ((L.length : ℝ)-1)*‖p-1‖)*s L := by
  have hs : 0 ≤ s L := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    linarith only [chord (hL a ha), sq_nonneg ‖a-1‖]
  have h : |(rem L*(p-1)).re| ≤ ‖rem L‖ * ‖p-1‖ := by
    rw [← norm_mul]
    simpa [Quaternion.inner_def] using abs_real_inner_le_norm (rem L*(p-1)) 1
  rw [identity,chord hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hs,abs_of_nonneg (show 0 ≤ l p by
    linarith only [chord hp,sq_nonneg ‖p-1‖])]
  linarith only [h,mul_le_mul_of_nonneg_right (bound hL) (norm_nonneg (p-1))]

end
end FusedWord
