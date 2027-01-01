module

public import TruthMines.Results.BlackwellCorner.Batch

/-!
# Charging a batch against a fixed pair of rates

A trade can spend time on an ordinary code for a multiple of the
reference pair. It reports its additional time and net payloads after
subtracting that multiple. The two payloads may be negative.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

structure Point where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def Point.cost (P : Point) := tariff P.a P.b

theorem Point.available (P : Point) : Rates P.a P.b P.cost := tariff_rates _ _

theorem Point.cost_nonneg (P : Point) : 0 ≤ P.cost := P.available.nonneg

variable {W : ℕ → Type} [∀ n, Fintype (W n)] {A B C D X Y : ℕ → Type}
  {P : Point} {a : ∀ n, W n → A n} {b : ∀ n, W n → B n}
  {c : ∀ n, W n → C n} {d : ∀ n, W n → D n}
  {x : ∀ n, W n → X n} {y : ∀ n, W n → Y n}
  {r s t r' s' t' : ℝ}

def Run (a : ∀ n, W n → A n) (b : ∀ n, W n → B n) (x : ∀ n, W n → X n)
    (y : ∀ n, W n → Y n) (L R : Stream) (t : ℝ) : Prop :=
  ∀ u : ℝ, t < u → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, (k : ℝ) ≤ n * u ∧ Batch (a n) (b n) (x n) (y n) (L n) (R n) k ε

def Trade (P : Point) (a : ∀ n, W n → A n) (b : ∀ n, W n → B n)
    (x : ∀ n, W n → X n) (y : ∀ n, W n → Y n) (t r s : ℝ) : Prop :=
  ∃ (q : ℝ) (L R : Stream), 0 ≤ q ∧ Load L (q * P.a + r) ∧ Load R (q * P.b + s) ∧
    Run a b x y L R (q * P.cost + t)

theorem Trade.mono (h : Trade P a b x y t r s) (ht : t ≤ t') (hr : r' ≤ r) (hs : s' ≤ s) :
    Trade P a b x y t' r' s' := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  exact ⟨q,L,R,hq,hL.mono (by linarith),hR.mono (by linarith),
    fun u hu ↦ hm u (by linarith)⟩

theorem Trade.of_within (h : Within a b x y t) : Trade P a b x y t 0 0 := by
  refine ⟨0,fun _ ↦ nil,fun _ ↦ nil,le_rfl,by simpa using Load.zero (fun _ ↦ nil),
    by simpa using Load.zero (fun _ ↦ nil), ?_⟩
  intro u hu ε hε
  filter_upwards [h u (by simpa using hu) ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  exact ⟨k,hk,Batch.of_does hz⟩

theorem Trade.localPair (f : ∀ n, A n → X n) (g : ∀ n, B n → Y n)
    (hf : ∀ n w, f n (a n w) = x n w) (hg : ∀ n w, g n (b n w) = y n w) :
    Trade P a b x y 0 0 0 := by
  apply of_within
  intro u hu ε hε
  filter_upwards with n
  exact ⟨0, by simpa using mul_nonneg (Nat.cast_nonneg n) hu.le,
    (does_exact (.done (f n) (g n)) (hf n) (hg n)).mono le_rfl hε.le⟩

theorem Trade.pre (h : Trade P a b x y t r s)
    (f : ∀ n, C n → A n) (g : ∀ n, D n → B n)
    (hf : ∀ n w, f n (c n w) = a n w) (hg : ∀ n w, g n (d n w) = b n w) :
    Trade P c d x y t r s := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  refine ⟨q,L,R,hq,hL,hR,?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  exact ⟨k,hk,hz.pre (f n) (g n) (hf n) (hg n)⟩

theorem Trade.post (h : Trade P a b x y t r s)
    (f : ∀ n, A n → X n → C n) (g : ∀ n, B n → Y n → D n)
    (hf : ∀ n w, f n (a n w) (x n w) = c n w)
    (hg : ∀ n w, g n (b n w) (y n w) = d n w) :
    Trade P a b c d t r s := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  refine ⟨q,L,R,hq,hL,hR,?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  exact ⟨k,hk,hz.post (f n) (g n) (hf n) (hg n)⟩

theorem Trade.pull {H : ℕ → Type} [∀ n, Fintype (H n)]
    (h : Trade P a b x y t r s) {v : ∀ n, H n → W n} (hv : ∀ n, Uniform (v n)) :
    Trade P (fun n ↦ a n ∘ v n) (fun n ↦ b n ∘ v n)
      (fun n ↦ x n ∘ v n) (fun n ↦ y n ∘ v n) t r s := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  refine ⟨q,L,R,hq,hL,hR,?_⟩
  intro u hu ε hε
  filter_upwards [hm u hu ε hε] with n hn
  obtain ⟨k,hk,hz⟩ := hn
  exact ⟨k,hk,hz.pull (hv n)⟩

theorem Trade.trans (h : Trade P a b x y t r s) (j : Trade P x y c d t' r' s') :
    Trade P a b c d (t+t') (r+r') (s+s') := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  obtain ⟨p,M,N,hp,hM,hN,hk⟩ := j
  refine ⟨q+p,_,_,add_nonneg hq hp,(hL.pair hM).mono (by linarith),
    (hR.pair hN).mono (by linarith),?_⟩
  intro u hu ε hε
  obtain ⟨v,hv,hv'⟩ := exists_between (show q*P.cost+t < u-(p*P.cost+t') by linarith)
  filter_upwards [hm v hv _ (half_pos hε), hk (u-v) (by linarith) _ (half_pos hε)] with n hn hj
  obtain ⟨k,h₁,h₂⟩ := hn
  obtain ⟨l,h₃,h₄⟩ := hj
  exact ⟨k+l,by push_cast; linarith, by simpa using h₂.trans h₄⟩

theorem Trade.parallel (h : Trade P a b x y t r s) (j : Trade P a b c d t' r' s') :
    Trade P a b (fun n ↦ both (x n) (c n)) (fun n ↦ both (y n) (d n))
      (t+t') (r+r') (s+s') := by
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h
  obtain ⟨p,M,N,hp,hM,hN,hk⟩ := j
  refine ⟨q+p,_,_,add_nonneg hq hp,(hL.pair hM).mono (by linarith),
    (hR.pair hN).mono (by linarith),?_⟩
  intro u hu ε hε
  obtain ⟨v,hv,hv'⟩ := exists_between (show q*P.cost+t < u-(p*P.cost+t') by linarith)
  filter_upwards [hm v hv _ (half_pos hε), hk (u-v) (by linarith) _ (half_pos hε)] with n hn hj
  obtain ⟨k,h₁,h₂⟩ := hn
  obtain ⟨l,h₃,h₄⟩ := hj
  exact ⟨k+l,by push_cast; linarith, by simpa using h₂.parallel h₄⟩

end TruthMines.BMC.Corner
