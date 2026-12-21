import TwoLogGrowth
noncomputable section
namespace Two
open Real Filter Topology
abbrev C0 (e f g : SeqR) := Near e 0 f g
def con (a : ℝ) : SeqR := fun _ => a
def diffQ (d f g : SeqR) (t : ℕ) := (f t-g t)/d t
structure Jet (e d f g a b : SeqR) : Prop where
  left : C0 e f a
  right : C0 e g a
  slope : C0 e (diffQ d f g) b
namespace Near
variable {e f g a b : SeqR}
lemma fix (h : C0 e f g) (hf : ∀ᶠ t in atTop, f t=a t)
    (hg : ∀ᶠ t in atTop, g t=b t) : C0 e a b := h.change hf hg
lemma both (h : C0 e f g) (hf : ∀ t, f t=a t)
    (hg : ∀ t, g t=b t) : C0 e a b := h.change (Eventually.of_forall hf) (Eventually.of_forall hg)
lemma src (h : C0 e f g) (hf : ∀ᶠ t in atTop, f t=a t) : C0 e a g :=
  h.change hf (Eventually.of_forall fun _ => rfl)
lemma dst (h : C0 e f g) (hg : ∀ t, g t=a t) : C0 e f a :=
  h.change (Eventually.of_forall fun _ => rfl) (Eventually.of_forall hg)
lemma zleft (h : C0 e f (con 0)) (v : C0 e a b) : C0 e (fun n => f n*a n) (con 0) :=
  (h.mul v).dst (fun _ => zero_mul _)
lemma zright (h : C0 e f g) (v : C0 e a (con 0)) : C0 e (fun n => f n*a n) (con 0) :=
  (h.mul v).dst (fun _ => mul_zero _)
lemma tend {z : ℝ} (h : C0 e f (con z)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z) := by
  obtain ⟨C,hc,r⟩ := h.e
  have q := (he.abs.const_mul C)
  rw [abs_zero,mul_zero] at q
  have l := q.const_sub z
  have u := q.const_add z
  rw [sub_zero] at l;rw [add_zero] at u
  simp only [con,Nat.zero_add,pow_one] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [r] with t ht;linarith only [(abs_le.mp ht).1]
  · filter_upwards [r] with t ht;linarith only [(abs_le.mp ht).2]
lemma quot {z : ℝ} (h : C0 e f g) (v : C0 e a (con z)) (he : Tendsto e atTop (𝓝 0))
    (hz : z ≠ 0) : C0 e (fun t => f t/a t) (fun t => g t/z) :=
  h.ratio v (v.tend he) tendsto_const_nhds hz
lemma byConst (h : C0 e f g) (c : ℝ) : C0 e (fun t => f t/c) (fun t => g t/c) :=
  (h.scale c⁻¹).both (fun _ => (div_eq_inv_mul _ _).symm) (fun _ => (div_eq_inv_mul _ _).symm)
lemma zOfO (he : Tendsto e atTop (𝓝 0)) (h : O e 1 f) : C0 e f (con 0) :=
  ⟨h.bounded he,O.cn _,h.ringEq fun _ => (sub_zero _).symm⟩
lemma zeroO (h : C0 e f (con 0)) : O e 1 f := h.e.ringEq fun _ => sub_zero _
end Near
namespace Jet
variable {e d f g a b F G A B : SeqR}
lemma same (h : C0 e f a) (d : SeqR) : Jet e d f f a (con 0) :=
  ⟨h,h,(Near.const e 0).both (fun t => by simp [diffQ]) (fun _ => rfl)⟩
lemma cn (e d : SeqR) (x : ℝ) : Jet e d (con x) (con x) (con x) (con 0) :=
  same (Near.const _ _) _
lemma add (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n+F n) (fun n => g n+G n) (fun n => a n+A n) (fun n => b n+B n) :=
  ⟨h.left.add i.left,h.right.add i.right,(h.slope.add i.slope).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma sub (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n-F n) (fun n => g n-G n) (fun n => a n-A n) (fun n => b n-B n) :=
  ⟨h.left.sub i.left,h.right.sub i.right,(h.slope.sub i.slope).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma mul (h : Jet e d f g a b) (i : Jet e d F G A B) :
    Jet e d (fun n => f n*F n) (fun n => g n*G n) (fun n => a n*A n)
      (fun n => b n*A n+a n*B n) :=
  ⟨h.left.mul i.left,h.right.mul i.right,
    ((h.slope.mul i.left).add (h.right.mul i.slope)).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma scale (h : Jet e d f g a b) (x : ℝ) :
    Jet e d (fun t => x*f t) (fun t => x*g t) (fun t => x*a t) (fun t => x*b t) :=
  ⟨h.left.scale x,h.right.scale x,(h.slope.scale x).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma divC (h : Jet e d f g a b) (x : ℝ) :
    Jet e d (fun t => f t/x) (fun t => g t/x) (fun t => a t/x) (fun t => b t/x) :=
  ⟨h.left.byConst x,h.right.byConst x,(h.slope.byConst x).src (Eventually.of_forall
    fun _ => by unfold diffQ;ring)⟩
lemma sq (h : Jet e d f g a b) :
    Jet e d (fun t => f t^2) (fun t => g t^2) (fun t => a t^2) (fun t => 2*a t*b t) :=
  ⟨h.left.sq,h.right.sq,(h.mul h).slope.both (fun _ => by unfold diffQ;ring) (fun _ => by ring)⟩
lemma cube (h : Jet e d f g a b) :
    Jet e d (fun t => f t^3) (fun t => g t^3) (fun t => a t^3) (fun t => 3*a t^2*b t) :=
  ⟨(h.sq.left.mul h.left).both (fun _ => by ring) (fun _ => by ring),
    (h.sq.right.mul h.right).both (fun _ => by ring) (fun _ => by ring),
    (h.sq.mul h).slope.both (fun _ => by unfold diffQ;ring) (fun _ => by ring)⟩
lemma change (h : Jet e d f g a b) (hx : ∀ᶠ t in atTop, f t=F t)
    (hy : ∀ᶠ t in atTop, g t=G t) (hu : ∀ᶠ t in atTop, a t=A t) (hv : ∀ᶠ t in atTop, b t=B t) :
    Jet e d F G A B := by
  refine ⟨h.left.change hx hu,h.right.change hy hu,h.slope.change ?_ hv⟩
  filter_upwards [hx,hy] with t u v;rw [diffQ,diffQ,u,v]
lemma lead (h : Jet e d f g a b) (hu : ∀ t, a t=A t) (hv : ∀ t, b t=B t) :
    Jet e d f g A B :=
  h.change (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall hu) (Eventually.of_forall hv)
lemma denom {z : ℝ} (h : Jet e d f g a b) (i : Jet e d F G (con z) B)
    (he : Tendsto e atTop (𝓝 0)) (hz : z ≠ 0) :
    Jet e d (fun t => f t/F t) (fun t => g t/G t) (fun t => a t/z)
      (fun t => (b t*z-a t*B t)/(z*z)) := by
  refine ⟨h.left.quot i.left he hz,h.right.quot i.right he hz,?_⟩
  apply (((h.slope.mul i.right).sub (h.right.mul i.slope)).quot (i.left.mul i.right) he
    (mul_ne_zero hz hz)).src
  filter_upwards [(i.left.tend he).eventually_ne hz,(i.right.tend he).eventually_ne hz] with t p q
  unfold diffQ
  rw [div_sub_div _ _ p q]
  ring
lemma slower {s z : SeqR} (h : Jet e d f g a b) (hs : ∀ᶠ t in atTop, d t=s t*z t)
    (hn : ∀ᶠ t in atTop, d t ≠ 0) (hx : C0 e z (con 0)) : Jet e s f g a (con 0) := by
  refine ⟨h.left,h.right,(h.slope.zright hx).src ?_⟩
  filter_upwards [hs,hn] with t ht nt
  rw [diffQ,diffQ,ht]
  rw [ht] at nt
  obtain ⟨l,r⟩ := mul_ne_zero_iff.mp nt
  field_simp;ring
end Jet
end Two
