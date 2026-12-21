import TwoFactors
noncomputable section
namespace Two
open Real Orbit GlobalRM Filter Topology
def block3 (k m n x y : ℝ) :=
  AltRM.cubic (polyA k m n) (polyE k m n) (polyF k m n) (polyG k m n) x y
abbrev Lock (e d f g a : SeqR) := Jet e d f g a (con 0)
namespace Jet
variable {e d f g a F G A : SeqR}
lemma lockMul (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t*F t) (fun t => g t*G t) (fun t => a t*A t) :=
  (h.mul l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockAdd (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t+F t) (fun t => g t+G t) (fun t => a t+A t) :=
  (h.add l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockSub (h : Lock e d f g a) (l : Lock e d F G A) :
    Lock e d (fun t => f t-F t) (fun t => g t-G t) (fun t => a t-A t) :=
  (h.sub l).lead (fun _ => rfl) (fun _ => by simp [con])
lemma lockScale (h : Lock e d f g a) (c : ℝ) :
    Lock e d (fun t => c*f t) (fun t => c*g t) (fun t => c*a t) :=
  (h.scale c).lead (fun _ => rfl) (fun _ => mul_zero _)
lemma half (h : Lock e d f g a) :
    Lock e d (fun t => f t/2) (fun t => g t/2) (fun t => a t/2) :=
  (h.divC 2).lead (fun _ => rfl) (fun _ => zero_div _)
lemma lockSq (h : Lock e d f g a) :
    Lock e d (fun t => f t^2) (fun t => g t^2) (fun t => a t^2) :=
  (h.sq).lead (fun _ => rfl) (fun _ => mul_zero _)
lemma reduced (h : Lock e d f g a) (l : ∀ t, a t=A t) : Lock e d f g A :=
  h.lead l fun _ => rfl

variable {k K m M m₀ n N n₀ x X u v y Y w z : SeqR}

lemma coefs (he : Tendsto e atTop (𝓝 0))
    (hk : Lock e d k K (con 0)) (hm : Lock e d m M m₀) (hn : Lock e d n N n₀) :
    Lock e d (fun t => polyA (k t) (m t) (n t)) (fun t => polyA (K t) (M t) (N t))
      (fun t => n₀ t/6) ∧
    Lock e d (fun t => polyE (k t) (m t) (n t)) (fun t => polyE (K t) (M t) (N t)) (con 0) ∧
    Lock e d (fun t => polyF (k t) (m t) (n t)) (fun t => polyF (K t) (M t) (N t)) (con 0) ∧
    Lock e d (fun t => polyG (k t) (m t) (n t)) (fun t => polyG (K t) (M t) (N t))
      (fun t => -m₀ t/6) := by
  have den := (((cn e d 3).lockSub hk.lockSq).reduced (A:=con 3) fun _ => by norm_num [con])
  have a : Lock e d (fun t => polyA (k t) (m t) (n t)) (fun t => polyA (K t) (M t) (N t))
      (fun t => n₀ t/6) :=
    ((((hk.lockMul hm).half.lockAdd hn.half).denom den he (by norm_num))).lead
      (fun _ => by unfold con;ring) (fun _ => by simp [con])
  have negk : Lock e d (fun t => -k t) (fun t => -K t) (con 0) :=
    (hk.lockScale (-1)).change (Eventually.of_forall fun _ => neg_one_mul _)
      (Eventually.of_forall fun _ => neg_one_mul _) (Eventually.of_forall fun _ => mul_zero _)
      (Eventually.of_forall fun _ => rfl)
  have j := (((negk.lockMul hn).lockAdd hm.half).lockAdd (hk.lockMul hn).half)
  have g : Lock e d (fun t => polyG (k t) (m t) (n t)) (fun t => polyG (K t) (M t) (N t))
      (fun t => -m₀ t/6) := by
    apply ((j.lockScale (-1)).denom den he (by norm_num)).change
    · exact Eventually.of_forall fun _ => by simp [polyG,con]
    · exact Eventually.of_forall fun _ => by simp [polyG,con]
    · exact Eventually.of_forall fun _ => by unfold con;ring
    · exact Eventually.of_forall fun _ => by simp [con]
  refine ⟨a,?_,?_,g⟩
  · exact (((hm.half.lockAdd ((hk.lockScale 3).lockMul a)).lockAdd (g.lockScale 3)).half).reduced
      fun _ => by unfold con;ring
  · exact ((((a.lockScale 3).lockAdd ((hk.lockScale 3).lockMul g)).lockSub hn.half).half).reduced
      fun _ => by unfold con;ring

set_option maxHeartbeats 500000 in
lemma block (he : Tendsto e atTop (𝓝 0))
    (hk : Lock e d k K (con 0)) (hm : Lock e d m M m₀) (hn : Lock e d n N n₀)
    (hx : Jet e d x X u v) (hy : Jet e d y Y w z) :
    Jet e d (fun t => block3 (k t) (m t) (n t) (x t) (y t))
      (fun t => block3 (K t) (M t) (N t) (X t) (Y t))
      (fun t => (n₀ t*u t^3-m₀ t*w t^3)/6)
      (fun t => (n₀ t*u t^2*v t-m₀ t*w t^2*z t)/2) := by
  obtain ⟨a,b,c,g⟩ := coefs he hk hm hn
  exact ((((a.mul hx.cube).add ((b.mul hx.sq).mul hy)).add ((c.mul hx).mul hy.sq)).add (g.mul hy.cube)).lead
    (fun _ => by unfold con;ring) (fun _ => by unfold con;ring)

lemma circle (hx : Jet e d x u u w) (hy : Jet e d y w w (fun t => -u t))
    (hn : ∀ᶠ t in atTop, u t^2+w t^2=1) :
    Lock e d (fun t => x t^2+y t^2) (con 1) (con 1) := by
  have q := hx.sq.add hy.sq
  exact q.change (Eventually.of_forall fun _ => rfl) (by
    filter_upwards [hn] with t ht
    exact ht) hn (Eventually.of_forall fun _ => by unfold con;ring)
end Jet
end Two
