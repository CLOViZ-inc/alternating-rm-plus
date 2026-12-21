import TwoDriftGlobal
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology

def gCorr (a b : ℝ) (n : ℕ) :=
  let A := normal a b
  tilt b * adjust a (X A n) (R A n) (S A n) -
  tilt a * adjust b (Y A n) (S A n) (R A n)
def gEnergy (a b : ℝ) (n : ℕ) := H a b n + gCorr a b n
def margin (a b : ℝ) := min (min a (1-a)) (min b (1-b))
def spills (a b : ℝ) (n : ℕ) :=
  trim (P (normal a b) n) (V a b n) + trim (Q (normal a b) n) (-U a b (n+1))
lemma spillCost (a b : ℝ) (n : ℕ) : margin a b*spills a b n ≤ cut a b n := by
  rw [spills,mul_add,cut]
  apply add_le_add <;> apply trimCost <;> unfold margin <;> simp
lemma scaledError {R m z D E : ℝ} (hr : 0 < R) (hm : 10 ≤ m*R) (he : 0 ≤ E)
    (h : R*z ≤ 3000*D+5*E) : z ≤ 3000*(D/R) + m*E/2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc,mul_comm R 3000,mul_assoc,mul_div_cancel₀ _ hr.ne']
  linarith only [h,mul_le_mul_of_nonneg_right hm he]
lemma timesTilt {a z B : ℝ} (ha : UnitI a) (h : |z| ≤ B) : |tilt a*z| ≤ B := by
  rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (tiltSmall ha)).trans h

set_option maxHeartbeats 700000 in
lemma pairGlobal {a b x y X Y R S T W E F m : ℝ} (ha : UnitI a) (hb : UnitI b)
    (hr : 0 < R) (hs : 0 < S) (hm : 10 ≤ m*R) (hn : 10 ≤ m*S)
    (ht : T ≤ 20*W) (hw : W ≤ 20*T)
    (p : Sweep R T x X (y-b) E) (q : Sweep S W y Y (-(X-a)) F) :
    radial a*(T-R)+radial b*(W-S)-((y-b)*(X-x)+(-(X-a))*(Y-y))/2+
      tilt b*(adjust a X T W-adjust a x R S)-tilt a*(adjust b Y W T-adjust b y S R)
       ≤ 3000*((T-R+(W-S))/R)+3000*((T-R+(W-S))/S)+m*(E+F) := by
  have r : radial a*(T-R)-(y-b)*(X-x)/2-tilt a*(adjust b Y W T-adjust b y S R) ≤
      3000*((T-R+(W-S))/R)+m*(E+F)/2 := by
    apply scaledError hr hm (add_nonneg p.he q.he)
    have u := (abs_le.mp (timesTilt ha (q.adjustStep hs hr p.ht hw hb))).1
    have g := crossA ha (gapUnit q.hx hb) p.prog
    rw [neg_sq] at g
    linarith only [p.energy (a:=a) (gapUnit q.hx hb),u,g,p.ht,q.ht,p.he,q.he]
  have s : radial b*(W-S)-(-(X-a))*(Y-y)/2+tilt b*(adjust a X T W-adjust a x R S) ≤
      3000*((T-R+(W-S))/S)+m*(E+F)/2 := by
    apply scaledError hs hn (add_nonneg p.he q.he)
    have u := (abs_le.mp (timesTilt hb (p.adjustStep hr hs q.ht ht ha))).2
    have g := crossB ha hb p.hx p.hy p.prog
    linarith only [q.energy (a:=b) (by rw [abs_neg];exact gapUnit p.hy ha),u,g,p.ht,q.ht,p.he,q.he]
  linarith only [r,s]

namespace Far
variable {a b : ℝ}
lemma ha (h : Far a b) : UnitI a := ⟨h.op.1.le,h.op.2.1.le⟩
lemma hb (h : Far a b) : UnitI b := ⟨h.op.2.2.1.le,h.op.2.2.2.1.le⟩
lemma marg (h : Far a b) : 0 < margin a b :=
  lt_min (lt_min h.op.1 (sub_pos.mpr h.op.2.1)) (lt_min h.op.2.2.1 (sub_pos.mpr h.op.2.2.2.1))
lemma balanced (h : Far a b) :
    let A := normal a b
    ∀ᶠ n in atTop, 0 < R A n ∧ 0 < S A n ∧ R A n ≤ 20*S A n ∧ S A n ≤ 20*R A n ∧
      10 ≤ margin a b*R A n ∧ 10 ≤ margin a b*S A n := by
  intro A
  filter_upwards [h.valid,h.hr.eventually (eventually_ge_atTop (2*cap A)),
    h.hs.eventually (eventually_ge_atTop (2*cap A)),h.hr.eventually (eventually_ge_atTop (10/margin a b)),
    h.hs.eventually (eventually_ge_atTop (10/margin a b))] with t ht u v x y
  exact ⟨ht.1,ht.2.1,by linarith only [v,(balance A t).1],by linarith only [u,(balance A t).2],
    (div_le_iff₀' h.marg).mp x,(div_le_iff₀' h.marg).mp y⟩
lemma corrBound (h : Far a b) : ∀ᶠ n in atTop, |gCorr a b n| ≤ 4480 := by
  filter_upwards [h.balanced] with n hn
  obtain ⟨r,s,t,w,_⟩ := hn
  let A := normal a b
  have x : UnitI (X A n) := in01 (stateX A n)
  have y : UnitI (Y A n) := in01 (stateY A n)
  exact (abs_sub _ _).trans ((add_le_add
    (timesTilt h.hb (adjustBound h.ha x r.le s t)) (timesTilt h.ha (adjustBound h.hb y s.le r w))).trans
    (by norm_num))
lemma globalStep (h : Far a b) :
    let A := normal a b
    ∀ᶠ n in atTop, inc (gEnergy a b) n ≤
     3000*(inc (total A) n/R A n)+3000*(inc (total A) n/S A n) := by
  intro A
  filter_upwards [h.balanced,(tendsto_add_atTop_nat 1).eventually h.balanced] with n hn hp
  have p := p_step A n
  have q := q_step A n
  rw [show D A n = Y A n-b from formulaD a b n] at p
  rw [show E A n = -(X A (n+1)-a) by rw [neg_sub];exact formulaE a b n] at q
  have t := pairGlobal h.ha h.hb hn.1 hn.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2 hp.2.2.1 hp.2.2.2.1
    (geomSweep _ _ (X A n) (X A (n+1)) _ p (posP _ _) rfl rfl)
    (geomSweep _ _ (Y A n) (Y A (n+1)) _ q (posQ _ _) rfl rfl)
  have z := energyStep a b n
  rw [dx,dy,formulaD,formulaE] at z
  have j := spillCost a b n
  simp only [spills,V,U] at j
  simp only [inc,L] at z
  have l : inc (total A) n = R A (n+1)-R A n+(S A (n+1)-S A n) := by unfold inc total;ring
  rw [l]
  unfold inc gEnergy gCorr
  simp only [R,S,A] at t z ⊢
  linarith only [t,z,j]
end Far
end Two
