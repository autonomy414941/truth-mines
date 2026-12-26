module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionJet

/-!
# Evaluation commutes with the operations of the normal-jet calculus
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Values Finset Filter Set Topology

variable {R S U : Type} [Values R] [Values S] [Values U]

lemma eval_total (e : Data) (z : inside) (f : ℕ → R) (n : ℕ) :
    ev z (get e (total f n)) = ∑ i ∈ range n, ev z (get e (f i)) := by
  induction n with
  | zero => rw [total, zero_val, map_zero, sum_range_zero]
  | succ n ih => rw [total, add_val, map_add, ih, sum_range_succ]

lemma eval_scale [HMul Scalar R R] [Compatible Scalar R R] (e : Data) (z : inside)
    (n : ℕ) (x : R) : ev z (get e (Jet.timesNat n x)) = (n:ℂ)*ev z (get e x) := by
  unfold Jet.timesNat
  split
  · rename_i h
    simp [h]
  · rw [Compatible.product_val, get_scalar, Scalar.val_nat, map_mul, map_natCast]

namespace Models
variable {e : Data} {a b : Jet R} {p q : ModeJet.Profile}

lemma zero (e : Data) : Models e (0 : Jet R) 0 := by
  intro n z
  change ev z (get e (0:R)) = 0
  rw [zero_val, map_zero]

lemma cut {s : R} {f : ℝ → ℂ} (h : ∀ z : inside, ev z (get e s) = f z) :
    Models e (Jet.cut s) (ModeJet.base f) := by
  rintro (_ | n) z
  · exact h z
  · exact (zero e (R := R)) 0 z

lemma constant {s : Scalar} {c : ℂ} (h : s.val e = C c) :
    Models e (Jet.cut s) (ModeJet.base fun _ => c) :=
  cut fun z => by rw [get_scalar, h, ev_C]

lemma normal (e : Data) : Models e Jet.normal (fun n _ => if n = 1 then 1 else 0) := by
  intro n z
  by_cases h : n = 1 <;> simp [Jet.normal, h]

lemma project (ha : Models e a p) :
    Models e a.project (ModeJet.base (p 0)) := cut (ha 0)

lemma add (ha : Models e a p) (hb : Models e b q) : Models e (a+b) (p+q) := by
  intro n z
  change ev z (get e (a.atOrder n + b.atOrder n)) = p n z + q n z
  rw [add_val, map_add, ha, hb]

lemma sub (ha : Models e a p) (hb : Models e b q) : Models e (a-b) (p-q) := by
  intro n z
  change ev z (get e (a.atOrder n - b.atOrder n)) = p n z - q n z
  rw [sub_val, map_sub, ha, hb]

lemma neg (ha : Models e a p) : Models e (-a) (-p) := by
  intro n z
  change ev z (get e (-a.atOrder n)) = -p n z
  rw [neg_val, map_neg, ha]

lemma mul [HMul R S U] [Compatible R S U] [HMul Scalar U U] [Compatible Scalar U U]
    {b : Jet S} (ha : Models e a p) (hb : Models e b q) :
    Models e (a*b) (ModeJet.convolution p q) := by
  intro n z
  rcases n with _|_|n
  · change ev z (get e (a.atOrder 0 * b.atOrder 0)) = _
    rw [Compatible.product_val, map_mul, ha, hb]
    simp [ModeJet.convolution]
  · change ev z (get e (a.atOrder 0 * b.atOrder 1 + a.atOrder 1 * b.atOrder 0)) = _
    rw [add_val, Compatible.product_val, Compatible.product_val, map_add, map_mul, map_mul,
      ha, ha, hb, hb]
    simp [ModeJet.convolution, sum_range_succ]
  · change ev z (get e (total (fun j => Jet.timesNat ((n+2).choose j)
      (a.atOrder j * b.atOrder (n+2-j))) (n+3))) = _
    rw [eval_total, ModeJet.convolution]
    refine sum_congr rfl fun j _ => ?_
    rw [eval_scale, Compatible.product_val, map_mul, ha, hb, mul_assoc]

lemma sum3 {a : Fin 3 → Jet R} {p : Fin 3 → ModeJet.Profile}
    (h : ∀ i, Models e (a i) (p i)) :
    Models e (Jet.sum3 a) (fun n z => ∑ i, p i n z) := by
  intro n z
  simpa [Fin.sum_univ_succ] using! ((h 0).add ((h 1).add (h 2))) n z

lemma sum4 {a : Fin 4 → Jet R} {p : Fin 4 → ModeJet.Profile}
    (h : ∀ i, Models e (a i) (p i)) :
    Models e (Jet.sum4 a) (fun n z => ∑ i, p i n z) := by
  intro n z
  simpa [Fin.sum_univ_succ] using! ((h 0).add ((h 1).add ((h 2).add (h 3)))) n z

lemma diff [HMul Scalar R R] [Compatible Scalar R R] (ha : Models e a p)
    {κ α ω : Scalar} {k r : ℝ} {m : ℤ}
    (hk : κ.val e = C k) (hr : α.val e = C r) (hw : ω.val e = C (Complex.I*m))
    (i : Fin 4) : Models e (a.diff κ α ω i) (ModeJet.partialJet k r m p i) := by
  intro n z
  fin_cases i
  · exact ha (n+1) z
  · change ev z (get e (Jet.rateAt κ α n * a.atOrder n)) =
      ((r + n*k : ℝ) : ℂ) * p n z
    rw [Compatible.product_val, get_scalar, map_mul, ha]
    cases n <;> simp [Jet.rateAt, hk, hr]
  · have hh : p n =ᶠ[𝓝 z.val] Latitude.extend (get e (a.atOrder n)) := by
      filter_upwards [isOpen_Ioo.mem_nhds z.property] with t ht
      rw [extend_eq ht]
      exact (ha n ⟨t,ht⟩).symm
    change ev z (get e (derivZ (a.atOrder n))) = deriv (p n) z
    rw [deriv_val]
    exact ((D_at (get e (a.atOrder n)) z).congr_of_eventuallyEq hh).deriv.symm
  · change ev z (get e (ω * a.atOrder n)) = Complex.I * (m:ℂ) * p n z
    rw [Compatible.product_val, get_scalar, map_mul, ha, hw, ev_C]

end Models

end TruthMines.SubextremalKerrHorizonGluing.Expansion
