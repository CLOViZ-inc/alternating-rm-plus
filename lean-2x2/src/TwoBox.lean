import TwoLoss
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
def rad (a b : ℝ) (t : ℕ) := √(radius2 a b t)
def linX (a b : ℝ) (t : ℕ) := u a b t + k a b t * v a b t
def linY (a b : ℝ) (t : ℕ) := v a b t - k a b t * linX a b t
def rawX (a b : ℝ) (t : ℕ) := p a b t * linX a b t
def rawY (a b : ℝ) (t : ℕ) := q a b t * linY a b t

structure Box (a b d e : ℝ) : Prop where
  op : OpenPair a b
  en : N (normal a b) a b
  bd : Bounded (normal a b)
  row : Move a (X (normal a b)) (R (normal a b)) (V a b) d
  col : Move b (Y (normal a b)) (S (normal a b)) (fun t => -U a b (t+1)) e

lemma boxOfBound {a b : ℝ} (ho : OpenPair a b) (hn : N (normal a b) a b)
    (hb : Bounded (normal a b)) : ∃ d e, Box a b d e := by
  obtain ⟨r,s,hr,hs⟩ := topBound hb
  obtain ⟨rx,ry⟩ := nonzeroLimit hn hr hs
  obtain ⟨hx,hy⟩ := boundedStrategy ho hb
  have h := stops ho hn hx hy
  exact ⟨r,s,ho,hn,hb,
    moveOfState (P _) (fun _ => rfl) (fun _ => rfl) (posP _) (h.mono fun _ k => k.1) rx hr hx,
    moveOfState (Q _) (fun _ => rfl) (fun _ => rfl) (posQ _) (h.mono fun _ k => k.2) ry hs hy⟩

lemma radSq (a b : ℝ) (t : ℕ) : rad a b t ^ 2 = radius2 a b t :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
lemma radO (a b : ℝ) : O (rad a b) 1 (u a b) ∧ O (rad a b) 1 (v a b) := by
  constructor <;> refine ⟨1,one_pos,Eventually.of_forall fun t => ?_⟩ <;>
    rw [one_mul,pow_one,← Real.sqrt_sq_eq_abs (rad a b t),radSq,
      ← Real.sqrt_sq_eq_abs] <;> apply Real.sqrt_le_sqrt
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

namespace Box
variable {a b d e : ℝ}
lemma hz (h : Box a b d e) : Tendsto (rad a b) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,hu,hv⟩ := boundedCoord h.op h.en h.bd
  have g := ((hu.pow 2).add (hv.pow 2)).sqrt
  norm_num at g; exact g
lemma pair (h : Box a b d e) : ∀ᶠ t in atTop, 0 < p a b t ∧ 0 < q a b t ∧
    U a b t = p a b t * u a b t ∧ V a b t = q a b t * v a b t := by
  obtain ⟨_,_,hc⟩ := coords h.op h.en
  filter_upwards [hc] with t ht
  exact ⟨ht.1,ht.2.1,(mul_div_cancel₀ _ ht.1.ne').symm,(mul_div_cancel₀ _ ht.2.1.ne').symm⟩
lemma ou (h : Box a b d e) : O (rad a b) 1 (U a b) :=
  ((O.bd h.row.scLim).mul (radO a b).1).congr (h.pair.mono fun _ e => e.2.2.1.symm)
lemma ov (h : Box a b d e) : O (rad a b) 1 (V a b) :=
  ((O.bd h.col.scLim).mul (radO a b).2).congr (h.pair.mono fun _ e => e.2.2.2.symm)
lemma ouNext (h : Box a b d e) : O (rad a b) 1 (nxt (U a b)) :=
  h.row.nextO h.ou h.ov
lemma nextRawX (h : Box a b d e) : Near (rad a b) 1 (nxt (U a b)) (rawX a b) := by
  apply ((Near.self h.ou).add ((h.row.nearJump h.hz h.ou h.ov).mul (Near.self h.ov))).change
  · filter_upwards [h.row.jump] with t ht
    simp only [U,nxt];unfold inc at ht;linarith
  · filter_upwards [h.pair] with t ht
    change U a b t + p a b t ^ 2 * V a b t = _
    rw [ht.2.2.1,ht.2.2.2,rawX,linX,k];ring
lemma nextRawY (h : Box a b d e) : Near (rad a b) 1 (nxt (V a b)) (rawY a b) := by
  apply ((Near.self h.ov).add ((h.col.nearJump h.hz h.ov h.ouNext.neg).mul h.nextRawX.neg)).change
  · filter_upwards [h.col.jump] with t ht
    simp only [V,nxt];unfold inc at ht;linarith
  · filter_upwards [h.pair] with t ht
    change V a b t + q a b t ^ 2 * -rawX a b t = _
    rw [ht.2.2.2,rawY,linY,rawX,k];ring
lemma nearP (h : Box a b d e) : Near (rad a b) 0 (nxt (p a b)) (p a b) :=
  h.row.nearSc h.hz h.ov
lemma nearQ (h : Box a b d e) : Near (rad a b) 0 (nxt (q a b)) (q a b) :=
  h.col.nearSc h.hz h.ouNext.neg
lemma nextU (h : Box a b d e) : Near (rad a b) 1 (nxt (u a b)) (linX a b) := by
  apply (h.nextRawX.mul (h.nearP.inv h.row.scNext h.row.scLim
    (sqrt_pos.mpr (div_pos (cpos _) h.row.pos)).ne')).change
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.pair] with t ht
    rw [rawX,mul_comm (p _ _ _),mul_inv_cancel_right₀ ht.1.ne']
lemma nextV (h : Box a b d e) : Near (rad a b) 1 (nxt (v a b)) (linY a b) := by
  apply (h.nextRawY.mul (h.nearQ.inv h.col.scNext h.col.scLim
    (sqrt_pos.mpr (div_pos (cpos _) h.col.pos)).ne')).change
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.pair] with t ht
    rw [rawY,mul_comm (q _ _ _),mul_inv_cancel_right₀ ht.2.1.ne']
end Box
end Two
