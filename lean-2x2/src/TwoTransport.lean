import TwoBox
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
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
end Two
