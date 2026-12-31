module

public import TruthMines.Results.BlackwellCorner.Deal

/-!
# Protocols on conditional samples

An auxiliary padding word is fixed by averaging. Both independent
messages continue to be decoded even when part of the batch consists
of padding.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage

variable {W H Z A B C D X Y : Type} [Fintype W] [Fintype H] [Fintype Z]
  {L R : Labels} {k : ℕ} {ε δ : ℝ}

theorem Batch.simulate [Nonempty Z] {a : W → A} {b : W → B}
    {x : W → X} {y : W → Y} {p : H → C} {q : H → D}
    (h : Batch p q id id L R k ε) {u : W × Z → H} (hu : Uniform u)
    {bad : W → Prop} (hb : avg (fun w ↦ ind (bad w)) ≤ δ)
    (l : Z → A → C) (r : Z → B → D) (f : A → H → X) (g : B → H → Y)
    (hl : ∀ w z, l z (a w) = p (u (w, z))) (hr : ∀ w z, r z (b w) = q (u (w, z)))
    (hf : ∀ w z, ¬bad w → f (a w) (u (w, z)) = x w)
    (hg : ∀ w z, ¬bad w → g (b w) (u (w, z)) = y w) :
    Batch a b x y L R k (ε + δ) := by
  have j : Does (left p L R) (right q L R) id id k ε :=
    Does.post h (fun a z ↦ (z.1,a.2,z.2)) (fun b z ↦ (z.1,z.2,b.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  let e : (Source W L R × Z) ≃ ((W × Z) × L.type × R.type) :=
    ⟨fun z ↦ ((z.1.1,z.2),z.1.2), fun z ↦ ((z.1.1,z.2),z.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hu' := (hu.prod (show Uniform (id : L.type × R.type → _) from fun _ ↦ rfl)).comp
    (uniform_equiv e)
  have he : avg (fun w : Source W L R ↦ ind (bad w.1)) ≤ δ := by
    rw [avg_prod]
    simpa using hb
  apply j.simulate hu' he (fun z a ↦ (l z a.1,a.2)) (fun z b ↦ (r z b.1,b.2))
    (fun a z ↦ (f a.1 z.1,z.2.2)) (fun b z ↦ (g b.1 z.1,z.2.1))
  · intro w z; exact Prod.ext (hl w.1 z) rfl
  · intro w z; exact Prod.ext (hr w.1 z) rfl
  · intro w z hw; exact Prod.ext (hf w.1 z hw) rfl
  · intro w z hw; exact Prod.ext (hg w.1 z hw) rfl

section Scaling

variable {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
  {A B C D X Y I J : ℕ → Type}
  {a : ∀ n, U n → A n} {b : ∀ n, U n → B n} {x : ∀ n, U n → X n} {y : ∀ n, U n → Y n}
  {p : ∀ n, V n → C n} {q : ∀ n, V n → D n} {i : ∀ n, V n → I n} {j : ∀ n, V n → J n}
  {c t r s : ℝ} {P : Point}

theorem Run.nonneg {L R : Stream} (h : Run a b x y L R t) : 0 ≤ t := by
  by_contra! hneg
  obtain ⟨n, hn, k, hk, _⟩ :=
    ((eventually_gt_atTop 0).and (h (t/2) (by linarith) 1 one_pos)).exists
  exact (not_lt.mpr (Nat.cast_nonneg k)) (hk.trans_lt
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (by linarith)))

def Simulates (a : ∀ n, U n → A n) (b : ∀ n, U n → B n)
    (x : ∀ n, U n → X n) (y : ∀ n, U n → Y n)
    (p : ∀ n, V n → C n) (q : ∀ n, V n → D n)
    (i : ∀ n, V n → I n) (j : ∀ n, V n → J n) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ (L R : Labels) (k : ℕ) (δ : ℝ), let m := ⌈n * c⌉₊
    Batch (p m) (q m) (i m) (j m) L R k δ → Batch (a n) (b n) (x n) (y n) L R k (δ + ε)

theorem Trade.sim (h : Trade P p q i j t r s) (hc : 0 < c)
    (hs : Simulates a b x y p q i j c) : Trade P a b x y (c*t) (c*r) (c*s) := by
  obtain ⟨w,L,R,hw,hL,hR,hm⟩ := h
  refine ⟨c*w,_,_,mul_nonneg hc.le hw,(hL.scale hc).mono (by linarith),
    (hR.scale hc).mono (by linarith),?_⟩
  intro u hu ε hε
  obtain ⟨v,hv,hr⟩ := scale_time hc hm.nonneg (s := u) (by linarith)
  filter_upwards [hr,hs _ (half_pos hε),
    (scale_tendsto hc).eventually (hm v hv _ (half_pos hε))] with n hn hj hm'
  obtain ⟨k,hk,hz⟩ := hm'
  exact ⟨k,hk.trans hn,by simpa using hj _ _ _ _ hz⟩

theorem Deal.sim (h : Deal P p q i j t r s) (hc : 0 < c)
    (hs : Simulates a b x y p q i j c) : Deal P a b x y (c*t) (c*r) (c*s) := by
  intro ε hε
  have he : c * (ε/c) = ε := mul_div_cancel₀ _ hc.ne'
  exact ((h _ (div_pos hε hc)).sim hc hs).mono (by linarith) (by linarith) (by linarith)

theorem Deal.sim_limit (h : Deal P p q i j t r s) (hc : 0 ≤ c)
    (hs : ∀ d : ℝ, c < d → Simulates a b x y p q i j d) :
    Deal P a b x y (c*t) (c*r) (c*s) := by
  apply Deal.close
  intro ε hε
  have ho : IsOpen {d : ℝ | d*t < c*t+ε ∧ c*r-ε < d*r ∧ c*s-ε < d*s} :=
    (isOpen_lt (show Continuous (fun d : ℝ ↦ d*t) by fun_prop)
      (continuous_const (y := c*t+ε))).inter
      ((isOpen_lt (continuous_const (y := c*r-ε)) (show Continuous (fun d : ℝ ↦ d*r) by fun_prop)).inter
        (isOpen_lt (continuous_const (y := c*s-ε)) (show Continuous (fun d : ℝ ↦ d*s) by fun_prop)))
  have hb : c ∈ {d : ℝ | d*t < c*t+ε ∧ c*r-ε < d*r ∧ c*s-ε < d*s} :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨d,hd,hd'⟩ := (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb) :
      ∀ᶠ d : ℝ in nhdsWithin c (Set.Ioi c), d*t < c*t+ε ∧ c*r-ε < d*r ∧ c*s-ε < d*s)).exists
  exact (h.sim (hc.trans_lt hd) (hs d hd)).mono hd'.1.le hd'.2.1.le hd'.2.2.le

end Scaling

end TruthMines.BMC.Corner
