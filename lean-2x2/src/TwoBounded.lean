import TwoResidual
noncomputable section
namespace Two
open Orbit GlobalRM Real Filter Topology
lemma topBound {A : Game} (hb : Bounded A) :
    ∃ r s : ℝ, Tendsto (R A) atTop (𝓝 r) ∧ Tendsto (S A) atTop (𝓝 s) := by
  obtain ⟨C,hc⟩ := hb
  have hr : BddAbove (Set.range (R A)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩; exact (le_add_of_nonneg_right (lenNN _)).trans (hc i)⟩
  have hs : BddAbove (Set.range (S A)) :=
    ⟨C,by rintro _ ⟨i,rfl⟩; exact (le_add_of_nonneg_left (lenNN _)).trans (hc i)⟩
  exact ⟨_,_,tendsto_atTop_ciSup (monoR _) hr,tendsto_atTop_ciSup (monoS _) hs⟩
lemma sqCostLimit {f : ℕ → ℝ} {r : ℝ} (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun n => √(f (n+1)^2-f n^2)) atTop (𝓝 0) := by
  have e := (((hf.comp (tendsto_add_atTop_nat 1)).pow 2).sub (hf.pow 2)).sqrt
  rwa [sub_self,sqrt_zero] at e

theorem boundedStrategy {a b : ℝ} (ho : OpenPair a b) (hb : Bounded (normal a b)) :
    Tendsto (X (normal a b)) atTop (𝓝 a) ∧ Tendsto (Y (normal a b)) atTop (𝓝 b) := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  have hc : Tendsto (cost (normal a b)) atTop (𝓝 0) := by
    have e := (sqCostLimit hr).add (sqCostLimit hs)
    rwa [zero_add] at e
  obtain ⟨a₁,a₂,b₁,b₂,_⟩ := ho
  have hv := sideLimit (V a b) a ⟨a₁,a₂⟩ _ hc fun t =>
    (le_add_of_nonneg_right (sideNonneg b (-U a b (t+1)) ⟨b₁,b₂⟩)).trans (currentGap a b t)
  have hu := sideLimit (fun t => -U a b (t+1)) b ⟨b₁,b₂⟩ _ hc fun t =>
    (le_add_of_nonneg_left (sideNonneg a (V a b t) ⟨a₁,a₂⟩)).trans (currentGap a b t)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    simpa [Function.comp_def,U] using hu.neg.add_const a
  · simpa [V] using hv.add_const b

lemma nonzeroLimit {a b r s : ℝ} (hn : N (normal a b) a b)
    (hr : Tendsto (R (normal a b)) atTop (𝓝 r))
    (hs : Tendsto (S (normal a b)) atTop (𝓝 s)) : 0 < r ∧ 0 < s := by
  obtain ⟨n,h1,h2,_⟩ := hn
  exact ⟨h1.trans_le (ge_of_tendsto hr (by
    filter_upwards [eventually_ge_atTop n] with t ht;exact monoR _ ht)),
    h2.trans_le (ge_of_tendsto hs (by
    filter_upwards [eventually_ge_atTop n] with t ht;exact monoS _ ht))⟩

lemma unproject (p q : Vec) (w : ℝ) (hp : ∀ i, 0 ≤ p i)
    (he : p = upd q w) (hl : 0 < len p) (hx : 0 < mix p true) (hy : mix p true < 1)
    (i : Bool) : p i = q i+(index i-mix q true)*w := by
  have h0 := hl.trans_le (len_le p hp)
  have g : 0 < p i := by
    cases i
    · rw [(decomp p hp).2];exact mul_pos h0 (sub_pos.mpr hy)
    · rw [(decomp p hp).1];exact mul_pos h0 hx
  rw [he] at g ⊢
  exact max_eq_right (le_of_not_ge fun a => by
    rw [show upd q w i = 0 from max_eq_left a] at g; exact (lt_irrefl _) g)
lemma stops {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hx : Tendsto (X (normal a b)) atTop (𝓝 a))
    (hy : Tendsto (Y (normal a b)) atTop (𝓝 b)) :
    let A := normal a b
    ∀ᶠ t in atTop,
     (∀ i, P A (t+1) i = P A t i + (index i-X A t)*V a b t) ∧
     (∀ i, Q A (t+1) i = Q A t i + (index i-Y A t)*(-U a b (t+1))) := by
  intro A
  obtain ⟨m,r,s,_⟩ := hn
  filter_upwards [eventuallyIn hx ho.1 ho.2.1,eventuallyIn hy ho.2.2.1 ho.2.2.2.1,
    eventually_ge_atTop m] with n ix iy hm
  have hmt := hm.trans (Nat.le_succ n)
  refine ⟨unproject _ _ _ (posP A _) ?_ (r.trans_le (monoR A hmt)) ix.1 ix.2,
    unproject _ _ _ (posQ A _) ?_ (s.trans_le (monoS A hmt)) iy.1 iy.2⟩
  · rw [p_step,formulaD]; rfl
  · rw [q_step,formulaE, U,neg_sub]

lemma boundedCoord {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) :
    ∃ p₀ q₀ : ℝ, 0 < p₀ ∧ 0 < q₀ ∧ (p₀*q₀)^2 < 3 ∧
      Tendsto (p a b) atTop (𝓝 p₀) ∧ Tendsto (q a b) atTop (𝓝 q₀) ∧
      Tendsto (u a b) atTop (𝓝 0) ∧ Tendsto (v a b) atTop (𝓝 0) := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  obtain ⟨rx,ry⟩ := nonzeroLimit hn hr hs
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  have pp := Real.sqrt_pos.mpr (div_pos (cpos a) rx)
  have qp := Real.sqrt_pos.mpr (div_pos (cpos b) ry)
  have hu : Tendsto (p a b) atTop (𝓝 (√(c a/r))) :=
    ((tendsto_const_nhds (x:=c a)).div hr rx.ne').sqrt
  have hv : Tendsto (q a b) atTop (𝓝 (√(c b/s))) :=
    ((tendsto_const_nhds (x:=c b)).div hs ry.ne').sqrt
  obtain ⟨M,hm,he⟩ := coords ho hn
  have hk := le_of_tendsto ((hu.mul hv).pow 2) (he.mono fun _ hh => hh.2.2.1)
  refine ⟨_,_,pp,qp,hk.trans_lt hm,hu,hv,?_,?_⟩
  · have ht := (hx.sub_const a).div hu pp.ne'
    rwa [sub_self,zero_div] at ht
  · have ht := (hy.sub_const b).div hv qp.ne'
    rwa [sub_self,zero_div] at ht
end Two
#print axioms Two.boundedStrategy
#print axioms Two.stops
#print axioms Two.boundedCoord
