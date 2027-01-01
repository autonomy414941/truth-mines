module

public import TruthMines.Results.BlackwellCorner.Branches

/-!
# Conditional compression with independent payloads

For a fixed reference pair, choose a large multiple of it and fill
the unused rates with independent alphabets. The per-symbol rounding
loss can be made arbitrarily small. The binning argument uses the
average error of the original code on uniform independent inputs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω Γ X Y A B : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]
  [Fintype X] [Fintype B] {P : Point}

private theorem fill (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∃ K : Labels, u - ε ≤ size K ∧ size K < u := by
  have hp : 0 < 1 - exp (-ε) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [tendsto_exp_atTop.eventually (eventually_gt_atTop (1/(1-exp (-ε))))]
    with u hu
  let k := ⌈exp (u - ε)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (exp_pos _)
  let K : Labels := ⟨Fin k, inferInstance, Fin.pos_iff_nonempty.mp hk⟩
  have he : size K = log k := by simp [K, size, mass]
  refine ⟨K, ?_, ?_⟩
  · rw [he, le_log_iff_exp_le (Nat.cast_pos.mpr hk)]
    exact Nat.le_ceil _
  · rw [he, log_lt_iff_lt_exp (Nat.cast_pos.mpr hk)]
    apply lt_trans (Nat.ceil_lt_add_one (exp_pos _).le)
    rw [sub_eq_add_neg, exp_add]
    linarith [(div_lt_iff₀ hp).mp hu]

private theorem reserve (P : Point) (a b ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℝ) (L R : Labels), 0 < q ∧
      q * P.a - a - ε ≤ size L ∧ a + size L < q * P.a ∧
      q * P.b - b - ε ≤ size R ∧ b + size R < q * P.b := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 (fill ε hε)
  obtain ⟨q,hq⟩ := exists_gt (max 0 (max ((d+a)/P.a) ((d+b)/P.b)))
  obtain ⟨hq,h₁,h₂⟩ := (show 0 < q ∧ (d+a)/P.a < q ∧ (d+b)/P.b < q by
    simpa [max_lt_iff] using hq)
  obtain ⟨L,hL,hL'⟩ := hd (q * P.a - a) (by linarith [(div_lt_iff₀ P.ha).mp h₁])
  obtain ⟨R,hR,hR'⟩ := hd (q * P.b - b) (by linarith [(div_lt_iff₀ P.hb).mp h₂])
  exact ⟨q,L,R,hq,by linarith,by linarith,by linarith,by linarith⟩

private theorem delayed {a b q t : ℝ} (h : Rates a b t) (hq : 0 < q)
    (x : Ω → X) (y : Ω → Y) (z : Γ → A) (v : Γ → B)
    (hx : avg (surprise x y) < q*a) (hv : avg (surprise v z) < q*b) :
    Within (fun n ↦ Prod.map (block n x) (block n z)) (fun n ↦ Prod.map (block n y) (block n v))
      (fun n ↦ block n v ∘ Prod.snd) (fun n ↦ block n x ∘ Prod.fst) (q*t) := by
  intro u hu ε hε
  obtain ⟨l,hl,hl'⟩ := exists_between hx
  obtain ⟨r,hr,hr'⟩ := exists_between hv
  have hδ : 0 < ε/3 := by positivity
  have : Nonempty X := Nonempty.map x inferInstance
  have : Nonempty B := Nonempty.map v inferInstance
  filter_upwards [(h.scale hq) u hu l hl' r hr' _ hδ,
    short_lists x y hl hδ,short_lists v z hr hδ] with n hn hs ht
  obtain ⟨L,R,k,f,g,hL,hR,hk,hfg,he⟩ := hn
  obtain ⟨S,hS⟩ := hs
  obtain ⟨T,hT⟩ := ht
  obtain ⟨F,G,j,hj⟩ := bin_talk hfg (block n x) (block n v)
    (fun w ↦ S (block n y w)) (fun w ↦ T (block n z w))
  refine ⟨k,hk,k,_,_,le_rfl,j.pre (fun w ↦ (w.1,T w.2)) (fun w ↦ (S w.1,w.2)),?_⟩
  rw [loss, avg_prod]
  refine hj.trans ?_
  have h₁ := hS L.type ((le_log_iff_exp_le (mass_pos L.type)).mp hL)
  have h₂ := hT R.type ((le_log_iff_exp_le (mass_pos R.type)).mp hR)
  unfold block
  linarith

omit [Fintype X] in
theorem surprise_mark (x : Ω → X) (y : Ω → Y) (K : Labels) :
    avg (surprise (mark K.type x) (forget K.type y)) = avg (surprise x y) + size K := by
  have hc : logCount (forget K.type y) =
      logCount (Prod.map y (fun _ : K.type ↦ ())) := by
    apply logCount_equiv
    intro i j
    simp [forget, Prod.map]
  have ht : logCount (both (mark K.type x) (forget K.type y)) =
      logCount (Prod.map (both x y) id : Ω × K.type → _) := by
    apply logCount_equiv
    intro i j
    simp [forget, mark, both, Prod.map, and_assoc, and_left_comm, and_comm]
  have hk : logCount (fun _ : K.type ↦ ()) = fun _ ↦ size K := by
    funext w
    simp [logCount,count,size,mass]
  have hi : logCount (id : K.type → _) = fun _ ↦ 0 := by
    funext w
    rw [logCount, count_inj Function.injective_id]
    norm_num
  unfold surprise
  rw [hc,ht,avg_sub,avg_logCount_product,avg_logCount_product,hk,hi,avg_const,avg_const,
    avg_sub]
  ring

private def merge (Ω Γ L R : Type) (n : ℕ) :
    (Word Ω n × Word Γ n) × Word L n × Word R n ≃
      Word (Ω × L) n × Word (Γ × R) n where
  toFun w := (fun i ↦ (w.1.1 i,w.2.1 i),fun i ↦ (w.1.2 i,w.2.2 i))
  invFun v := ((Prod.fst ∘ v.1,Prod.fst ∘ v.2),Prod.snd ∘ v.1,Prod.snd ∘ v.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem compress (P : Point) (x : Ω → X) (y : Ω → Y) (z : Γ → A) (v : Γ → B) :
    Deal P (fun n ↦ Prod.map (block n x) (block n z)) (fun n ↦ Prod.map (block n y) (block n v))
      (fun n ↦ block n v ∘ Prod.snd) (fun n ↦ block n x ∘ Prod.fst) 0
      (-avg (surprise x y)) (-avg (surprise v z)) := by
  intro δ hδ
  obtain ⟨q,L,R,hq,hL,hL',hR,hR'⟩ := reserve P (avg (surprise x y)) (avg (surprise v z)) δ hδ
  have hc := delayed P.available hq (mark L.type x) (forget L.type y) (forget R.type z)
    (mark R.type v) (by rwa [surprise_mark]) (by rwa [surprise_mark])
  refine ⟨q,words L.type,words R.type,hq.le,
    (load_words _).mono (by unfold size at hL; linarith),
    (load_words _).mono (by unfold size at hR; linarith),?_⟩
  intro u hu ε hε
  filter_upwards [hc u (by linarith) ε hε] with n hn
  obtain ⟨k,hk,h⟩ := hn
  have j := h.pull (uniform_equiv (merge Ω Γ L.type R.type n))
  refine ⟨k,hk,?_⟩
  have hh := j.pre
    (c := left (Prod.map (block n x) (block n z)) (words L.type n) (words R.type n))
    (d := right (Prod.map (block n y) (block n v)) (words L.type n) (words R.type n))
    (fun w ↦ (fun i ↦ (w.1.1 i,w.2 i),w.1.2))
    (fun w ↦ (w.1.1,fun i ↦ (w.1.2 i,w.2 i))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact hh.post (fun _ w ↦ (Prod.fst ∘ w,Prod.snd ∘ w))
    (fun _ w ↦ (Prod.fst ∘ w,Prod.snd ∘ w)) (fun _ ↦ rfl) (fun _ ↦ rfl)

end TruthMines.BMC.Corner
