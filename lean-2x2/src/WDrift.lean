import WEnergy
noncomputable section
namespace Two.Weighted
open Orbit GlobalRM Filter Topology Real
variable {m : ℕ} {a b : ℝ}
def Cstep (m : ℕ) (b : ℝ) := J m+|leanM m b| * costM m
def Dstep (m : ℕ) (b : ℝ) := (1+4*|leanM m b|)*(m:ℝ)^2
lemma absorbM {R z C D f g d e : ℝ} (hr : 0 < R) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : C ≤ f*R) (hg : D ≤ g*R) (h : R*z ≤ C*d+D*e) : z ≤ f*d+g*e := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [h,mul_le_mul_of_nonneg_right hf hd,mul_le_mul_of_nonneg_right hg he]
set_option maxHeartbeats 650000 in
lemma pairM {x y X Y R S T W E F f g : ℝ} (hm : 0 < m) (ha : UnitI a) (hb : UnitI b)
    (hz : leanM m a = 0) (hr : 0 < R) (hs : 0 < S)
    (hf : Cstep m b ≤ f*R) (hf' : Cstep m b ≤ f*S)
    (hg : Dstep m b ≤ g*R) (hg' : Dstep m b ≤ g*S) (ht : T ≤ B m*W)
    (p : SweepM m R T x X (y-b) E) (q : SweepM m S W y Y (-(X-a)) F) :
    factorM m a*(T-R)+factorM m b*(W-S)-((y-b)*(X-x)+(-(X-a))*(Y-y))/2+
      leanM m b*(adjM m a X T W-adjM m a x R S)
       ≤ 2*f*(T-R+(W-S))+2*g*(E+F) := by
  have u := sub_nonneg.mpr p.ht
  have v := sub_nonneg.mpr q.ht
  have d := add_nonneg u v
  have e := add_nonneg p.he q.he
  have j := jNN m
  have z := abs_nonneg (leanM m b)
  have z' := sq_nonneg (m:ℝ)
  have r : factorM m a*(T-R)-(y-b)*(X-x)/2 ≤ f*(T-R+(W-S))+g*(E+F) := by
    apply absorbM hr d e hf hg
    have t := p.drift hm a (gapUnit q.hx hb)
    rw [hz] at t
    unfold Cstep Dstep
    linarith only [t,mul_nonneg j v,mul_nonneg z (mul_nonneg (costNN m) d),
      mul_nonneg z' q.he,mul_nonneg z (mul_nonneg z' e)]
  have s : factorM m b*(W-S)-(-(X-a))*(Y-y)/2+
      leanM m b*(adjM m a X T W-adjM m a x R S) ≤ f*(T-R+(W-S))+g*(E+F) := by
    apply absorbM hs d e hf' hg'
    have t := q.drift hm b (by rw [abs_neg];exact gapUnit p.hy ha)
    have l := p.shiftedM hm hr hs q.ht ht ha
    have k := mul_le_mul_of_nonneg_left l z
    rw [← abs_mul] at k
    unfold Cstep Dstep
    linarith only [t,(abs_le.mp k).2,mul_nonneg j u,mul_nonneg z' p.he,
      mul_nonneg z (mul_nonneg z' q.he)]
  linarith only [r,s]
def lossM (m : ℕ) (a : ℝ) (p : Vec) := factorM m a * rad m p - projection a p
def energyM (m : ℕ) (a b : ℝ) (n : ℕ) :=
  lossM m a (Pm m a b n)+lossM m b (Qm m a b n) + Um m a b n*Vm m a b n/2 +
    leanM m b*adjM m a (Xm m a b n) (Rm m a b n) (Sm m a b n)
lemma projM {w g : ℝ} {p q : Vec} (h : q=plusM m p w) (ha : g ≤ a) (hb : g ≤ 1-a) :
    g*trimM m p w ≤ projection a q-projection a p-(a-readM m p true)*w := by
  have u := mul_le_mul_of_nonneg_right ha (cutNN m p w true)
  have v := mul_le_mul_of_nonneg_right hb (cutNN m p w false)
  rw [h]
  simp only [projection,trimM,cutM,index,if_true,Bool.false_eq_true,if_false] at u v ⊢
  linarith only [u,v]
def zone (m : ℕ) (b f g R S : ℝ) := 0 < R ∧ 0 < S ∧ R ≤ B m*S ∧ S ≤ B m*R ∧
  Cstep m b ≤ f*R ∧ Cstep m b ≤ f*S ∧ Dstep m b ≤ g*R ∧ Dstep m b ≤ g*S
lemma zoneM {f g : ℝ} (hm : 0 < m) (ha : UnitI a) (hb : UnitI b) (h : ¬SmallM m a b)
    (hf : 0 < f) (hg : 0 < g) : ∀ᶠ n in atTop, zone m b f g (Rm m a b n) (Sm m a b n) := by
  obtain ⟨r,s⟩ := largeM hm ha hb h
  filter_upwards [r.eventually (eventually_ge_atTop 1),s.eventually (eventually_ge_atTop 1),
    r.eventually (eventually_ge_atTop (Cstep m b/f)),s.eventually (eventually_ge_atTop (Cstep m b/f)),
    r.eventually (eventually_ge_atTop (Dstep m b/g)),s.eventually (eventually_ge_atTop (Dstep m b/g))]
    with n rn sn i j k l
  obtain ⟨u,v⟩ := compareM hm ha hb n
  refine ⟨by linarith,by linarith,?_,?_,(div_le_iff₀' hf).mp i,(div_le_iff₀' hf).mp j,
    (div_le_iff₀' hg).mp k,(div_le_iff₀' hg).mp l⟩
  · unfold B;linarith only [u,mul_le_mul_of_nonneg_left sn (kNN m)]
  · unfold B;linarith only [v,mul_le_mul_of_nonneg_left rn (kNN m)]
set_option maxHeartbeats 700000 in
lemma driftM {f : ℝ} (hm : 0 < m) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hz : leanM m a = 0) (h : ¬SmallM m a b) (hf : 0 < f) :
    ∀ᶠ n in atTop, energyM m a b (n+1)-energyM m a b n ≤
      2*f*(Rm m a b (n+1)-Rm m a b n+(Sm m a b (n+1)-Sm m a b n)) := by
  have t : 0 < margin a b := lt_min (lt_min ha.1 (sub_pos.mpr ha.2)) (lt_min hb.1 (sub_pos.mpr hb.2))
  have ha' : UnitI a := ⟨ha.1.le,ha.2.le⟩
  have hb' : UnitI b := ⟨hb.1.le,hb.2.le⟩
  have u := zoneM hm ha' hb' h hf (half_pos t)
  filter_upwards [u,(tendsto_add_atTop_nat 1).eventually u] with n hn hn'
  obtain ⟨r,s,_,_,i,j,k,l⟩ := hn
  have p := stepP m a b n
  have q : Qm m a b (n+1)=plusM m (Qm m a b n) (-(Xm m a b (n+1)-a)) := by
    rw [neg_sub,stepQ]
  have z := pairM hm ha' hb' hz r s i j k l hn'.2.2.1
    (sweepM hm _ _ (Xm m a b n) (Xm m a b (n+1)) _ p (pmPos _ _ _ _) rfl rfl)
    (sweepM hm _ _ (Ym m a b n) (Ym m a b (n+1)) _ q (qmPos _ _ _ _) rfl rfl)
  have pe := projM (g:=margin a b) (a:=a) p (by simp [margin]) (by simp [margin])
  have qe := projM (g:=margin a b) (a:=b) q (by simp [margin]) (by simp [margin])
  simp only [energyM,lossM,Um,Vm,Xm,Ym,Rm,Sm] at z pe qe ⊢
  linarith only [z,pe,qe]
end Two.Weighted
