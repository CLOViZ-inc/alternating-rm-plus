import RestartLoss
noncomputable section
namespace Restart
open Real Filter Topology Finset Orbit GlobalRM
open Two (Scaled increments stolz powCont powInc powDiff partialSum sumAsymptotic)
set_option linter.unusedSectionVars false
variable [initial : Seed]

namespace Near
variable {r f F g G h H x X y Y : SeqR} {d : ℕ}
lemma half (v : Near r d f F) : Near r d (fun t => f t / 2) (fun t => F t / 2) :=
  (v.scale (1/2)).change (Eventually.of_forall fun _ => by ring) (Eventually.of_forall fun _ => by ring)
lemma ratio {a : ℝ} (v : Near r d f F) (w : Near r 0 g G)
    (hg : Tendsto g atTop (𝓝 a)) (hG : Tendsto G atTop (𝓝 a)) (ha : a ≠ 0) :
    Near r d (fun t => f t / g t) (fun t => F t / G t) :=
  (v.mul (w.inv hg hG ha)).change (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
lemma polynomial {a : ℝ} (v : Near r 0 f F) (w : Near r 0 g G) (z : Near r 0 h H)
    (hx : Near r 1 x X) (hy : Near r 1 y Y) (hf : Tendsto f atTop (𝓝 a))
    (hF : Tendsto F atTop (𝓝 a)) (ha : a^2 < 3) :
    Near r 3 (fun t => poly (f t) (g t) (h t) (x t) (y t))
        (fun t => poly (F t) (G t) (H t) (X t) (Y t)) := by
  have d := (Near.const r 3).sub v.sq
  have df := (hf.pow 2).const_sub 3
  have dF := (hF.pow 2).const_sub 3
  have na := (sub_pos.mpr ha).ne'
  have b : Near r 0 (fun t => polyA (f t) (g t) (h t)) (fun t => polyA (F t) (G t) (H t)) :=
    (((v.mul w).half.add z.half).ratio d df dF na)
  have c : Near r 0 (fun t => polyG (f t) (g t) (h t)) (fun t => polyG (F t) (G t) (H t)) :=
    ((((v.neg.mul z).add w.half).add (v.mul z).half).neg.ratio d df dF na)
  have e : Near r 0 (fun t => polyE (f t) (g t) (h t)) (fun t => polyE (F t) (G t) (H t)) :=
    ((w.half.add ((v.scale 3).mul b)).add (c.scale 3)).half
  have l : Near r 0 (fun t => polyF (f t) (g t) (h t)) (fun t => polyF (F t) (G t) (H t)) :=
    (((b.scale 3).add ((v.scale 3).mul c)).sub z.half).half
  have u := (v.mul ((b.mul hx).add (e.mul hy))).mul hx.sq
  have t := (v.mul ((l.mul hx).add (c.mul hy))).mul hy.sq
  exact (u.add t).change (Eventually.of_forall fun _ => (polyRewrite _ _ _ _ _).symm)
    (Eventually.of_forall fun _ => (polyRewrite _ _ _ _ _).symm)
end Near

def frozen (a b : ℝ) (t : ℕ) :=
  poly (k a b t) (mu a*p a b t) (mu b*q a b t) (linX a b t) (linY a b t)
def thirdStep (a b : ℝ) (t : ℕ) :=
  k a b t ^ 2 * third (k a b t) (mu a * p a b t) (mu b * q a b t) (u a b t) (v a b t)
namespace Box
variable {a b d e : ℝ}
lemma transportB (h : Box a b d e) :
    O (rad a b) 4 (fun t => inc (B a b) t + thirdStep a b t) := by
  obtain ⟨p₀,q₀,_,_,hk,hp,hq,_⟩ := boundedCoord h.op h.en h.bd
  have ks := hp.mul hq
  have g : Near (rad a b) 3 (nxt (B a b)) (frozen a b) :=
    (h.nearP.mul h.nearQ).polynomial (h.nearP.scale (mu a)) (h.nearQ.scale (mu b))
      h.nextU h.nextV (ks.comp (tendsto_add_atTop_nat 1)) ks hk
  apply g.e.congr
  filter_upwards [genuineCubic h.op h.en] with t ht
  have eq : frozen a b t - B a b t = -thirdStep a b t := by
    rw [thirdStep,← neg_mul];exact ht
  unfold nxt inc
  linarith only [eq]
end Box


lemma errZero {p q : Vec} {w : ℝ} (a : ℝ)
    (he : q = upd p w) (h : ∀ i, q i = p i + (index i-mix p true)*w) :
    err p w a = 0 := by
  have e (i : Bool) : excess p w i = 0 := by
    rw [excess, ← he,h];ring
  simp [err,projection,e]

lemma thirdRaw (a b : ℝ) (t : ℕ) (hv : V a b t = q a b t*v a b t) :
    thirdStep a b t = -(mu a/2*p a b t^2*rawX a b t*V a b t^2 +
      mu b/2*q a b t^2*rawY a b t*(-rawX a b t)^2) := by
  rw [hv]
  unfold thirdStep third rawX rawY linY linX k
  dsimp; ring

namespace Box
variable {a b d e : ℝ}
lemma noCut (h : Box a b d e) : ∀ᶠ t in atTop, cut a b t = 0 := by
  filter_upwards [stops h.op h.en h.row.lx h.col.lx] with t ht
  have hp := p_step (normal a b) t
  have hq := q_step (normal a b) t
  rw [formulaD] at hp
  rw [formulaE,← neg_sub] at hq
  rw [cut,V,U,errZero a hp ht.1,errZero b hq ht.2,zero_add]

lemma transportH (h : Box a b d e) :
    O (rad a b) 4 (fun t => inc (H a b) t - thirdStep a b t) := by
  have er := h.row.lossO h.hz h.ou h.ov
  have es := h.col.lossO h.hz h.ov h.ouNext.neg
  have fr := ((((Near.self h.nearP.b).sq.scale (mu a/2)).mul
    h.nextRawX).mul (Near.self h.ov).sq).e
  have fs := ((((Near.self h.nearQ.b).sq.scale (mu b/2)).mul
    h.nextRawY).mul h.nextRawX.neg.sq).e
  apply ((er.add es).sub (fr.add fs)).congr
  filter_upwards [h.pair,h.noCut] with t ht hc
  rw [energyStep,hc,thirdRaw _ _ _ ht.2.2.2,dx,dy,formulaD,formulaE]
  simp only [inc,L,dev,nxt,U,V,sc,p,q]
  ring

theorem fourth (h : Box a b d e) : O (rad a b) 4 (inc (J a b)) := by
  apply (h.transportH.add h.transportB).ringEq
  intro t
  unfold inc J
  ring
end Box



lemma fromGrowth {r f g : SeqR} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto g atTop (𝓝 a)) (h : ∀ᶠ t in atTop, g t * f t ^ 2 ≤ r t ^ 2) :
    O r 1 f := by
  have u := half_pos ha
  refine ⟨√((a/2)⁻¹),by positivity,?_⟩
  filter_upwards [h,(tendsto_order.1 hg).1 _ (half_lt_self ha)] with t ht he
  have q : f t^2 ≤ (a/2)⁻¹ * r t^2 :=
    (le_inv_mul_iff₀ u).mpr ((mul_le_mul_of_nonneg_right he.le (sq_nonneg _)).trans ht)
  have l := Real.sqrt_le_sqrt q
  rwa [Real.sqrt_mul (inv_nonneg.mpr u.le),sqrt_sq_eq_abs,sqrt_sq_eq_abs,← pow_one |r t|] at l

def rootInc (a b : ℝ) (t : ℕ) := √(inc (L a b) t)
lemma rootSq (a b : ℝ) (t : ℕ) : rootInc a b t^2 = inc (L a b) t :=
  sq_sqrt (sub_nonneg.mpr (Lmono _ _ (Nat.le_succ _)))

namespace Box
variable {a b d e : ℝ}
lemma control (h : Box a b d e) : O (rootInc a b) 2 (radius2 a b) := by
  let A := normal a b
  have ir (t : ℕ) := mul_nonneg (radpos a).le (sub_nonneg.mpr (Rp A t).1)
  have is' (t : ℕ) := mul_nonneg (radpos b).le (sub_nonneg.mpr (Sp A t).1)
  have hv : O (rootInc a b) 1 (V a b) := by
    apply fromGrowth (mul_pos (radpos a) (div_pos (fpos a) (add_pos h.row.pos h.row.pos)))
      (h.row.gLim.const_mul (radial a))
    filter_upwards [h.row.grow] with t g
    rw [rootSq,mul_assoc,← g]
    unfold inc L;linarith only [is' t]
  have hu' : O (rootInc a b) 1 (fun t => -U a b (t+1)) := by
    apply fromGrowth (mul_pos (radpos b) (div_pos (fpos b) (add_pos h.col.pos h.col.pos)))
      (h.col.gLim.const_mul (radial b))
    filter_upwards [h.col.grow] with t g
    rw [rootSq,mul_assoc,← g]
    unfold inc L;linarith only [ir t]
  have hu : O (rootInc a b) 1 (U a b) := by
    apply (hu'.neg.sub ((O.bd h.row.jLim).mul hv)).congr
    filter_upwards [h.row.jump] with t g
    unfold inc at g;unfold U;linarith only [g]
  have hx := hu.div h.row.scLim (sqrt_pos.mpr (div_pos (cpos _) h.row.pos)).ne'
  have hy := hv.div h.col.scLim (sqrt_pos.mpr (div_pos (cpos _) h.col.pos)).ne'
  exact hx.sq.add hy.sq

lemma localEstimate (h : Box a b d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, J a b n - J a b (n+1) ≤
      C * radius2 a b n * inc (L a b) n := by
  obtain ⟨A,ha,hi⟩ := h.fourth
  obtain ⟨B,hb,hb'⟩ := h.control
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [hi,hb'] with n u v
  rw [sq_abs,rootSq] at v
  have l := (le_abs_self _).trans v
  rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,radSq] at u
  have hr : 0 ≤ radius2 a b n := by rw [← radSq]; positivity
  have hi' := (neg_le_abs _).trans u
  unfold inc at hi'
  linarith only [hi',mul_le_mul_of_nonneg_left l (mul_nonneg ha.le hr)]
end Box

theorem lossBound {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    LocalLoss a b := by
  intro hb
  obtain ⟨d,e,h⟩ := boxOfBound ho hn hb
  exact h.localEstimate

theorem escape {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    ¬ Bounded (normal a b) := unboundedOfLocal ho hn (lossBound ho hn)

theorem growth {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b) :
    Tendsto (R (normal a b)) atTop atTop ∧ Tendsto (S (normal a b)) atTop atTop ∧
    Tendsto (L a b) atTop atTop := by
  have hh := escape ho hn
  obtain ⟨r,s⟩ := divergent _ hh
  refine ⟨r,s,(Lmono _ _).tendsto_atTop_atTop ?_⟩
  intro C
  by_contra! h
  exact hh ⟨2*C,fun n => (compare _ _ ho n).1.trans (by gcongr;exact (h n).le)⟩

end Restart
